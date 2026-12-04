import PaperIII.Defs.Geometry
/-!
# §2/§3: CAT(0) facts used in Step 6 of Theorem 3.5

* Midpoints exist in geodesic spaces; geodesics in CN spaces are unique (CN inequality at the
  midpoint of `c t`, `c' t`). Hence fixed-point sets of isometries are closed and convex.
* (F1)/(F2) in the form used: if a group of isometries of a Hadamard space leaves a finite nonempty
  set `O` invariant, it has a fixed point (the unique minimiser of `z ↦ Σ_{o ∈ O} d(z,o)²`, which
  exists by completeness since minimising sequences are Cauchy by the CN inequality).
* `GdimLE` is monotone in `n`.
-/

namespace PaperIII.Sec3

open Metric Filter Topology

section CAT0

variable {X : Type*} [MetricSpace X]

theorem exists_midpoint (hX : IsGeodesicSpace X) (a b : X) :
    ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2 := by
  obtain ⟨γ, h0, h1, hγ⟩ := hX a b
  have hD := dist_nonneg (x := a) (y := b)
  refine ⟨γ (dist a b / 2), ?_, ?_⟩
  · have := hγ 0 ⟨le_rfl, hD⟩ (dist a b / 2) ⟨by linarith, by linarith⟩
    rw [h0] at this; rw [this]; rw [abs_of_nonpos (by linarith)]; ring
  · have := hγ (dist a b / 2) ⟨by linarith, by linarith⟩ (dist a b) ⟨hD, le_rfl⟩
    rw [h1] at this; rw [this]; rw [abs_of_nonpos (by linarith)]; ring

/-- Geodesics with the same endpoints agree, in a geodesic space with the CN inequality. -/
theorem geodesic_unique (hX : IsCAT0 X) {x y : X} {c c' : ℝ → X} (hc0 : c 0 = x)
    (hc1 : c (dist x y) = y)
    (hc : ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (c s) (c t) = |s - t|)
    (hc0' : c' 0 = x) (hc1' : c' (dist x y) = y)
    (hc' : ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (c' s) (c' t) = |s - t|)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (dist x y)) : c t = c' t := by
  set D := dist x y
  have hD0 : (0 : ℝ) ∈ Set.Icc 0 D := ⟨le_rfl, ht.1.trans ht.2⟩
  have hDD : D ∈ Set.Icc 0 D := ⟨ht.1.trans ht.2, le_rfl⟩
  set a := c t
  set b := c' t
  have hxa : dist x a = t := by
    rw [← hc0, hc 0 hD0 t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hxb : dist x b = t := by
    rw [← hc0', hc' 0 hD0 t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hay : dist a y = D - t := by
    rw [← hc1, hc t ht D hDD, abs_of_nonpos (by linarith [ht.2])]; ring
  have hby : dist b y = D - t := by
    rw [← hc1', hc' t ht D hDD, abs_of_nonpos (by linarith [ht.2])]; ring
  obtain ⟨m, ham, hmb⟩ := exists_midpoint hX.1 a b
  have hcnx := hX.2 a b m x ham hmb
  have hcny := hX.2 a b m y ham hmb
  by_contra hne
  have hδ : 0 < dist a b := dist_pos.mpr hne
  have hu : dist x m < t := by
    have h1 : dist x m ^ 2 < t ^ 2 := by
      have := hcnx
      rw [hxa, hxb] at this; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 ht.1 h1
  have hv : dist y m < D - t := by
    have h1 : dist y m ^ 2 < (D - t) ^ 2 := by
      have := hcny
      rw [dist_comm y a, dist_comm y b, hay, hby] at this; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith [ht.2]) h1
  have htri := dist_triangle x m y
  rw [dist_comm m y] at htri
  linarith

/-- The fixed-point set of an isometry of a CAT(0) space is convex. -/
theorem isConvexSet_fix (hX : IsCAT0 X) (g : X ≃ᵢ X) : IsConvexSet {x | g x = x} := by
  intro x hx y hy c hc0 hc1 hc t ht
  have hx' : g x = x := hx
  have hy' : g y = y := hy
  have := geodesic_unique hX hc0 hc1 hc (c' := fun s => g (c s)) (by simp [hc0, hx'])
    (by simp [hc1, hy']) (fun s hs u hu => by simp [g.dist_eq, hc s hs u hu]) ht
  exact this.symm

theorem isClosed_fix (g : X ≃ᵢ X) : IsClosed {x | g x = x} :=
  isClosed_eq g.continuous continuous_id

/-- The CN inequality summed over a finite set. -/
theorem sum_sq_midpoint_le (hX : IsCAT0 X) (O : Finset X) {a b m : X}
    (ham : dist a m = dist a b / 2) (hmb : dist m b = dist a b / 2) :
    ∑ o ∈ O, dist m o ^ 2 ≤ (∑ o ∈ O, dist a o ^ 2) / 2 + (∑ o ∈ O, dist b o ^ 2) / 2 -
      O.card * dist a b ^ 2 / 4 := by
  have h : ∀ o ∈ O, dist m o ^ 2 ≤ dist a o ^ 2 / 2 + dist b o ^ 2 / 2 - dist a b ^ 2 / 4 := by
    intro o _
    have := hX.2 a b m o ham hmb
    rw [dist_comm o m, dist_comm o a, dist_comm o b] at this
    exact this
  calc ∑ o ∈ O, dist m o ^ 2 ≤ ∑ o ∈ O, (dist a o ^ 2 / 2 + dist b o ^ 2 / 2 - dist a b ^ 2 / 4) :=
        Finset.sum_le_sum h
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div,
          Finset.sum_const, nsmul_eq_mul]
        ring

theorem act_inv_act {Γ : Type*} [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (g : Γ) (x : X) :
    ρ g (ρ g⁻¹ x) = x := by
  rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

theorem act_act_inv {Γ : Type*} [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (g : Γ) (x : X) :
    ρ g⁻¹ (ρ g x) = x := by
  rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

/-- **(F1)/(F2).** A group of isometries of a Hadamard space leaving a finite nonempty set invariant
has a fixed point. -/
theorem exists_fixed_of_finite_invariant (hX : IsHadamard X) {Γ : Type*} [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (O : Finset X) (hO : O.Nonempty) (hinv : ∀ g, ∀ o ∈ O, ρ g o ∈ O) :
    ∃ z, ∀ g, ρ g z = z := by
  have : CompleteSpace X := hX.1
  set G : X → ℝ := fun z => ∑ o ∈ O, dist z o ^ 2 with hG
  have hGc : Continuous G := continuous_finsetSum _ fun o _ =>
    (continuous_id.dist continuous_const).pow 2
  have hG0 : ∀ z, 0 ≤ G z := fun z => Finset.sum_nonneg fun o _ => sq_nonneg _
  have hcard : (1 : ℝ) ≤ O.card := by exact_mod_cast hO.card_pos
  -- invariance
  have hGinv : ∀ g z, G (ρ g z) = G z := by
    intro g z
    simp only [hG]
    refine Finset.sum_nbij' (fun o => ρ g⁻¹ o) (fun o => ρ g o) (fun o ho => hinv _ o ho)
      (fun o ho => hinv _ o ho) (fun o _ => ?_) (fun o _ => ?_) (fun o _ => ?_)
    · exact act_inv_act ρ g o
    · exact act_act_inv ρ g o
    · have : ρ g (ρ g⁻¹ o) = o := act_inv_act ρ g o
      conv_lhs => rw [← this]
      rw [(ρ g).dist_eq]
  -- the midpoint estimate
  have hmid : ∀ a b : X, ∃ m, G m ≤ G a / 2 + G b / 2 - dist a b ^ 2 / 4 := by
    intro a b
    obtain ⟨m, ham, hmb⟩ := exists_midpoint hX.2.1 a b
    refine ⟨m, (sum_sq_midpoint_le hX.2 O ham hmb).trans ?_⟩
    have : dist a b ^ 2 / 4 ≤ O.card * dist a b ^ 2 / 4 := by
      have := sq_nonneg (dist a b); nlinarith
    linarith
  obtain ⟨x₀, -⟩ := hO
  have : Nonempty X := ⟨x₀⟩
  set Gs := ⨅ z, G z with hGs
  have hbdd : BddBelow (Set.range G) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hG0 z⟩
  have hGs_le : ∀ z, Gs ≤ G z := fun z => ciInf_le hbdd z
  -- minimising sequence
  have hex : ∀ k : ℕ, ∃ z, G z < Gs + 1 / ((k : ℝ) + 1) := fun k =>
    exists_lt_of_ciInf_lt (by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith)
  choose z hz using hex
  have hdist : ∀ k l : ℕ, dist (z k) (z l) ^ 2 ≤ 2 / ((k : ℝ) + 1) + 2 / ((l : ℝ) + 1) := by
    intro k l
    obtain ⟨m, hm⟩ := hmid (z k) (z l)
    have h1 := hGs_le m
    have h2 := hz k
    have h3 := hz l
    have e1 : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
    have e2 : 2 / ((l : ℝ) + 1) = 2 * (1 / ((l : ℝ) + 1)) := by ring
    rw [e1, e2]
    linarith
  have hcauchy : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => Real.sqrt (4 / ((N : ℝ) + 1))) ?_ ?_
    · intro n m N hn hm
      rw [Real.le_sqrt dist_nonneg (by positivity)]
      refine (hdist n m).trans ?_
      have h1 : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 1))
      have h2 : 2 / ((m : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ m + 1))
      have e : 4 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 1) := by ring
      rw [e]; exact add_le_add h1 h2
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
      rw [mul_zero] at h
      have h' := (Real.continuous_sqrt.tendsto 0).comp h
      rw [Real.sqrt_zero] at h'
      refine h'.congr fun N => ?_
      simp only [Function.comp]
      congr 1; ring
  obtain ⟨zs, hzs⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hGzs : G zs ≤ Gs := by
    have h1 : Tendsto (fun k => G (z k)) atTop (𝓝 (G zs)) := (hGc.tendsto zs).comp hzs
    have h2 : Tendsto (fun k : ℕ => Gs + 1 / ((k : ℝ) + 1)) atTop (𝓝 (Gs + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => (hz k).le
  refine ⟨zs, fun g => ?_⟩
  obtain ⟨m, hm⟩ := hmid zs (ρ g zs)
  have h1 := hGs_le m
  rw [hGinv] at hm
  have h2 : dist zs (ρ g zs) ^ 2 ≤ 0 := by linarith
  have h3 : dist zs (ρ g zs) = 0 := by
    have := sq_nonneg (dist zs (ρ g zs)); nlinarith [dist_nonneg (x := zs) (y := ρ g zs)]
  exact (dist_eq_zero.mp h3).symm

end CAT0

section Gdim

variable {X : Type*} [TopologicalSpace X]

theorem coveringDimLE_mono {K : Set X} {n m : ℕ} (h : CoveringDimLE K n) (hnm : n ≤ m) :
    CoveringDimLE K m := by
  intro k U hU hK
  obtain ⟨r, W, hW, hKW, hWU, hcard⟩ := h k U hU hK
  exact ⟨r, W, hW, hKW, hWU, fun x hx => (hcard x hx).trans (by omega)⟩

theorem gdimLE_mono {n m : ℕ} (h : GdimLE X n) (hnm : n ≤ m) : GdimLE X m :=
  fun K hK => coveringDimLE_mono (h K hK) hnm

end Gdim

end PaperIII.Sec3
