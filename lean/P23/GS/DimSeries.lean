import P23.GS.Spec

/-!
# H_GS, Part D, step 5: the generating-function contradiction

Pure `ℝ≥0∞` analysis. For a bounded sequence `a : ℕ → ℕ` with `a 1 ≥ 1` and
`d · a m ≤ a (m+1) + Σ_{r : D r ≤ m} a (m + 1 − D r)` for all `m`, and `0 < t < 1`,
the series `S = Σ a_n tⁿ` is finite and positive and `d t S ≤ S + H S` with `H = Σ_r t^{D r}`;
this contradicts `1 + H < d t`.
-/

namespace PaperIII.P23.GS.DimSeries

open scoped ENNReal

theorem epow_natCast (t : ℝ≥0∞) (k : ℕ) : epow t (k : ℕ∞) = t ^ k := by
  simp [epow]

/-- Only finitely many `r` have `D r ≤ m` when `Σ_r t^{D r} < ∞`. -/
theorem finite_le {R : Type*} (D : R → ℕ∞) (t : ℝ≥0∞) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hH : ∑' r, epow t (D r) ≠ ⊤) (m : ℕ) : {r | D r ≤ m}.Finite := by
  refine (ENNReal.finite_const_le_of_tsum_ne_top hH (pow_ne_zero m ht0.ne')).subset ?_
  intro r hr
  simp only [Set.mem_ofPred_eq] at hr ⊢
  have hne : D r ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hr
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hk] at hr ⊢
  rw [epow_natCast]
  exact pow_le_pow_of_le_one zero_le ht1 (by exact_mod_cast hr)

/-- Casting the finite-sum inequality to an `ℝ≥0∞` inequality with a `tsum`. -/
theorem cast_bound {R : Type*} (D : R → ℕ∞) (a : ℕ → ℕ) (d m : ℕ) (F : Finset R)
    (hF : ∀ r, D r ≤ m → r ∈ F)
    (h : d * a m ≤ a (m + 1) + ∑ r ∈ F, if D r ≤ m then a (m + 1 - (D r).toNat) else 0) :
    ((d * a m : ℕ) : ℝ≥0∞) ≤ (a (m + 1) : ℝ≥0∞) +
      ∑' r, if D r ≤ m then (a (m + 1 - (D r).toNat) : ℝ≥0∞) else 0 := by
  have hsum : (∑' r, if D r ≤ m then (a (m + 1 - (D r).toNat) : ℝ≥0∞) else 0) =
      ∑ r ∈ F, if D r ≤ m then (a (m + 1 - (D r).toNat) : ℝ≥0∞) else 0 :=
    tsum_eq_sum (fun r hr => ite_eq_right (fun h' => hr (hF r h')))
  rw [hsum]
  calc ((d * a m : ℕ) : ℝ≥0∞)
      ≤ ((a (m + 1) + ∑ r ∈ F, if D r ≤ m then a (m + 1 - (D r).toNat) else 0 : ℕ) : ℝ≥0∞) :=
        Nat.mono_cast h
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl (fun r _ => ?_)
      split_ifs <;> simp

/-- The contribution of one relation `r`: `Σ_m [D r ≤ m] a (m+1−D r) t^{m+1} ≤ t^{D r} S`. -/
theorem term_le {R : Type*} (D : R → ℕ∞) (a : ℕ → ℕ) (t : ℝ≥0∞) (r : R) :
    ∑' m : ℕ, (if D r ≤ m then (a (m + 1 - (D r).toNat) : ℝ≥0∞) else 0) * t ^ (m + 1) ≤
      epow t (D r) * ∑' n, (a n : ℝ≥0∞) * t ^ n := by
  rcases eq_or_ne (D r) ⊤ with htop | hne
  · have hz : ∀ m : ℕ, ¬ D r ≤ m := fun m h => by
      rw [htop, top_le_iff] at h
      exact ENat.natCast_ne_top m h
    simp [hz]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hk, epow_natCast]
    have hpt : ∀ m : ℕ,
        (if (k : ℕ∞) ≤ m then (a (m + 1 - (k : ℕ∞).toNat) : ℝ≥0∞) else 0) * t ^ (m + 1) =
          t ^ k * Set.indicator {m : ℕ | k ≤ m}
            (fun m => (a (m + 1 - k) : ℝ≥0∞) * t ^ (m + 1 - k)) m := by
      intro m
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ENat.toNat_natCast, Nat.cast_le]
      split_ifs with hkm
      · rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega : k ≤ m + 1)]
      · rw [zero_mul, mul_zero]
    have hinj : Function.Injective (fun m : {m : ℕ | k ≤ m} => (m : ℕ) + 1 - k) := by
      intro x z hxz
      have hx : k ≤ (x : ℕ) := x.2
      have hz : k ≤ (z : ℕ) := z.2
      have h' : (x : ℕ) + 1 - k = (z : ℕ) + 1 - k := hxz
      exact Subtype.ext (by omega)
    calc ∑' m : ℕ, (if (k : ℕ∞) ≤ m then (a (m + 1 - (k : ℕ∞).toNat) : ℝ≥0∞) else 0) *
            t ^ (m + 1)
        = ∑' m : ℕ, t ^ k * Set.indicator {m : ℕ | k ≤ m}
            (fun m => (a (m + 1 - k) : ℝ≥0∞) * t ^ (m + 1 - k)) m := tsum_congr hpt
      _ ≤ t ^ k * ∑' n, (a n : ℝ≥0∞) * t ^ n := by
        rw [ENNReal.tsum_mul_left, ← tsum_subtype]
        refine mul_le_mul_right ?_ _
        exact ENNReal.tsum_comp_le_tsum_of_injective
          (f := fun m : {m : ℕ | k ≤ m} => (m : ℕ) + 1 - k) hinj (fun n => (a n : ℝ≥0∞) * t ^ n)

/-- **The generating-function contradiction**. -/
theorem series_contra {R : Type*} (D : R → ℕ∞) (a : ℕ → ℕ) (d N : ℕ) (t : ℝ≥0∞)
    (ht0 : 0 < t) (ht1 : t < 1) (ha1 : 1 ≤ a 1) (haN : ∀ n, a n ≤ N)
    (hrec : ∀ m : ℕ, ((d * a m : ℕ) : ℝ≥0∞) ≤ (a (m + 1) : ℝ≥0∞) +
      ∑' r, if D r ≤ m then (a (m + 1 - (D r).toNat) : ℝ≥0∞) else 0)
    (hGS : 1 + ∑' r, epow t (D r) < (d : ℝ≥0∞) * t) : False := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, ∑' n, (a n : ℝ≥0∞) * t ^ n = S := ⟨_, rfl⟩
  have hSfin : S ≠ ⊤ := by
    rw [← hS]
    have hle : ∑' n, (a n : ℝ≥0∞) * t ^ n ≤ ∑' n, (N : ℝ≥0∞) * t ^ n :=
      ENNReal.tsum_le_tsum (fun n => mul_le_mul_left (Nat.mono_cast (haN n)) _)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr ht1).ne')) hle
  have hSpos : S ≠ 0 := by
    have h1 : (a 1 : ℝ≥0∞) * t ^ 1 ≤ S := by
      rw [← hS]
      exact ENNReal.le_tsum (f := fun n => (a n : ℝ≥0∞) * t ^ n) 1
    have ha1' : (a 1 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : a 1 ≠ 0)
    have h2 : (0 : ℝ≥0∞) < (a 1 : ℝ≥0∞) * t ^ 1 := by
      rw [pow_one]
      exact ENNReal.mul_pos ha1' ht0.ne'
    exact (lt_of_lt_of_le h2 h1).ne'
  have hfirst : ∑' m : ℕ, (a (m + 1) : ℝ≥0∞) * t ^ (m + 1) ≤ S := by
    rw [← hS]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun m : ℕ => m + 1) (add_left_injective 1)
      (fun n => (a n : ℝ≥0∞) * t ^ n)
  have key : (d : ℝ≥0∞) * t * S ≤ (1 + ∑' r, epow t (D r)) * S := by
    calc (d : ℝ≥0∞) * t * S = ∑' m : ℕ, ((d * a m : ℕ) : ℝ≥0∞) * t ^ (m + 1) := by
          rw [← hS, ← ENNReal.tsum_mul_left]
          refine tsum_congr (fun m => ?_)
          push_cast
          ring
      _ ≤ ∑' m : ℕ, ((a (m + 1) : ℝ≥0∞) +
            ∑' r, if D r ≤ m then (a (m + 1 - (D r).toNat) : ℝ≥0∞) else 0) * t ^ (m + 1) :=
          ENNReal.tsum_le_tsum (fun m => mul_le_mul_left (hrec m) _)
      _ = ∑' m : ℕ, ((a (m + 1) : ℝ≥0∞) * t ^ (m + 1) +
            ∑' r, (if D r ≤ m then (a (m + 1 - (D r).toNat) : ℝ≥0∞) else 0) * t ^ (m + 1)) := by
          refine tsum_congr (fun m => ?_)
          rw [add_mul, ENNReal.tsum_mul_right]
      _ = ∑' m : ℕ, (a (m + 1) : ℝ≥0∞) * t ^ (m + 1) +
            ∑' r, ∑' m : ℕ, (if D r ≤ m then (a (m + 1 - (D r).toNat) : ℝ≥0∞) else 0) *
              t ^ (m + 1) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_comm]
      _ ≤ S + ∑' r, epow t (D r) * S := by
          refine add_le_add hfirst (ENNReal.tsum_le_tsum (fun r => ?_))
          rw [← hS]
          exact term_le D a t r
      _ = (1 + ∑' r, epow t (D r)) * S := by
          rw [ENNReal.tsum_mul_right, add_mul, one_mul]
  have hlt : (1 + ∑' r, epow t (D r)) * S < (d : ℝ≥0∞) * t * S :=
    ENNReal.mul_lt_mul_left hSpos hSfin hGS
  exact lt_irrefl _ (lt_of_le_of_lt key hlt)

end PaperIII.P23.GS.DimSeries
