import PaperIII.Proofs.Algebra.CorPolyring
/-!
# Corollary 6.23, first assertion (subexponential growth, main.tex l.1089–1092)

`cor_subexp_i : stmt_cor_subexp_i`. For a simple `W` of dimension `D` and `w₀ ≠ 0`,
`polygrowth_bound` with the Krylov flag of `w₀` (generators `e_ij(±r)`, `r ∈ X`; `φ = 1`) gives
`γ ≥ (L+1)²/(log₂ D)²` and `D < 2 dim P_{L+1} ≤ 2 β(L+1)`. Given `C`, put `s = √(max C 1)`,
`ε = log 2/(2s)`, take `T` with `log β(t) ≤ ε t` for `t ≥ T` and `B = max_{t ≤ T} β(t)`. If
`D ≥ max(4, 2B+1)` then `L + 1 > T`, so `log D − log 2 = log(D/2) < ε(L+1)`; with `log D ≥ 2 log 2`
this gives `L + 1 > s log₂ D`, i.e. `(L+1)²/(log₂ D)² > s² ≥ C`.
-/

namespace PaperIII

open Module L3

attribute [local instance] L3.imageEL_finite

/-- **Corollary 6.23, first assertion** (main.tex l.1089–1092). -/
theorem cor_subexp_i : stmt_cor_subexp_i := by
  intro k _ _ R _ _ X h1X hX n hn hlo C
  classical
  set C' : ℝ := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set s : ℝ := Real.sqrt C' with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hC'pos
  set l2 : ℝ := Real.log 2 with hl2
  have hl2pos : 0 < l2 := Real.log_pos (by norm_num)
  set ε : ℝ := l2 / (2 * s) with hε
  have hεpos : 0 < ε := div_pos hl2pos (by positivity)
  have hε2s : ε * (2 * s) = l2 := by
    rw [hε]
    field_simp
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hlo.def hεpos)
  set B : ℕ := (Finset.range (T + 1)).sup (fun t => algGrowth k (X : Set R) t) with hB
  refine ⟨max 4 (2 * B + 1), ?_⟩
  intro W _ _ _ _ _ hW hD0
  have hD4 : 4 ≤ finrank k W := le_trans (le_max_left _ _) hD0
  have hDB : 2 * B + 1 ≤ finrank k W := le_trans (le_max_right _ _) hD0
  have hD2 : 2 ≤ finrank k W := by omega
  have hn2 : 2 ≤ n := by omega
  have : Nontrivial W := IsSimpleModule.nontrivial R W
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hstab : ∀ a, krylov k (X : Set R) w₀ a = krylov k (X : Set R) w₀ (a + 1) →
      krylov k (X : Set R) w₀ a = ⊤ := by
    intro a ha
    refine krylov_invariant_top hX _ (fun r hr w hw => ?_) hw₀ (self_mem_krylov _ w₀ a)
    rw [ha]
    exact smul_mem_krylov hr hw
  have hTmem : ∀ (a : OffDiag n × X × Bool) (b : ℕ), ∀ w ∈ krylov k (X : Set R) w₀ b,
      Module.toModuleEnd k (S := R) W (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)) w ∈
        krylov k (X : Set R) w₀ (b + 1) := by
    intro a b w hw
    have h := smul_mem_krylov (k := k) a.2.1.2 hw
    by_cases hε : a.2.2 <;> simp [hε, h]
  obtain ⟨hlt, hγ⟩ := polygrowth_bound (k := k) (W := W) (G := imageEL k R W n)
    (I := OffDiag n × X × Bool) n hn hD2 (krylov k (X : Set R) w₀) (krylov_mono _ w₀)
    (finrank_krylov_zero _ hw₀) hstab (imageELRep k R W n) (imageELRep_transitive hn2)
    (elemFamily X) (fun a => a.1)
    (fun a => Module.toModuleEnd k (S := R) W (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)))
    (fun a => rfl) hTmem (fun _ => False) (fun _ h => h.elim) 1 (by simpa using avg_one_le)
    one_pos
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hγ
  set D := finrank k W with hDdef
  set L := sSup {a : ℕ | 2 * finrank k (krylov k (X : Set R) w₀ a) ≤ D} with hLdef
  -- `β(L+1) > D/2`, hence `L + 1 ≥ T`
  have hβ : D < 2 * algGrowth k (X : Set R) (L + 1) := by
    have := finrank_krylov_le_algGrowth (k := k) X w₀ (L + 1)
    omega
  have hT1 : T ≤ L + 1 := by
    by_contra hcon
    push Not at hcon
    have : algGrowth k (X : Set R) (L + 1) ≤ B :=
      Finset.le_sup (f := fun t => algGrowth k (X : Set R) t) (Finset.mem_range.mpr (by omega))
    omega
  have hlog := hT (L + 1) hT1
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlog
  have hL1 : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg hL1] at hlog
  have hlog' : Real.log (algGrowth k (X : Set R) (L + 1)) ≤ ε * ((L : ℝ) + 1) := by
    have := le_trans (le_abs_self _) hlog
    push_cast at this
    exact this
  have hDr : (D : ℝ) / 2 < (algGrowth k (X : Set R) (L + 1) : ℝ) := by
    have : (D : ℝ) < 2 * (algGrowth k (X : Set R) (L + 1) : ℝ) := by exact_mod_cast hβ
    linarith
  have hD4r : (4 : ℝ) ≤ D := by exact_mod_cast hD4
  have hlogD2 : Real.log ((D : ℝ) / 2) < Real.log (algGrowth k (X : Set R) (L + 1)) :=
    Real.log_lt_log (by positivity) hDr
  rw [Real.log_div (by positivity) two_ne_zero] at hlogD2
  have h4 : Real.log 4 = 2 * l2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlD : 2 * l2 ≤ Real.log D := by
    rw [← h4]
    exact Real.log_le_log (by norm_num) hD4r
  -- `log D · s < log 2 · (L + 1)`
  have h1 : (Real.log D - l2) * (2 * s) < l2 * ((L : ℝ) + 1) := by
    have h := mul_lt_mul_of_pos_right (lt_of_lt_of_le hlogD2 hlog') (by positivity : (0 : ℝ) < 2 * s)
    have he : ε * ((L : ℝ) + 1) * (2 * s) = l2 * ((L : ℝ) + 1) := by
      rw [show ε * ((L : ℝ) + 1) * (2 * s) = (ε * (2 * s)) * ((L : ℝ) + 1) by ring, hε2s]
    linarith
  have h2 : Real.log D * s ≤ (Real.log D - l2) * (2 * s) := by
    nlinarith [mul_nonneg hspos.le (by linarith : (0 : ℝ) ≤ Real.log D - 2 * l2)]
  have hu : log2 D = Real.log D / l2 := rfl
  have hupos : 0 < log2 D := by
    rw [hu]
    exact div_pos (by linarith) hl2pos
  have hsu : s * log2 D < (L : ℝ) + 1 := by
    rw [hu, mul_div_assoc', div_lt_iff₀ hl2pos]
    nlinarith
  have hsq : (s * log2 D) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsu.le 2
  have hs2 : s ^ 2 = C' := Real.sq_sqrt hC'pos.le
  rw [one_mul, le_div_iff₀ (by positivity)]
  have hCC : C * (log2 D) ^ 2 ≤ C' * (log2 D) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  calc C * (log2 D) ^ 2 ≤ C' * (log2 D) ^ 2 := hCC
    _ = (s * log2 D) ^ 2 := by rw [mul_pow, hs2]
    _ ≤ ((L : ℝ) + 1) ^ 2 := hsq

end PaperIII
