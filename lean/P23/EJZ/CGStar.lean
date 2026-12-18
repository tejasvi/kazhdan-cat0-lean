import P23.EJZ.Spec

/-!
# Complete-graph theorem, part 1: the star inequality

Algebraic identities for finite families of vectors in a complex inner product space, and the
inequality `[***]` (`FORMALIZATION.md` §5):
`(1-ρ) Σ_y ‖Q_y s‖² ≤ ρ(M-2)(M Σ_y ‖b_y‖² - ‖s‖²)` for `b_y ∈ A_y`, `s = Σ_y b_y`,
`Q_y` the orthogonal projection onto `(A_y)ᗮ`.
-/

namespace PaperIII.P23.EJZ

open scoped InnerProductSpace

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [InnerProductSpace ℂ V] in
/-- Cauchy–Schwarz for a finite sum of vectors. -/
theorem cg_norm_sum_sq_le {α : Type*} (F : Finset α) (u : α → V) :
    ‖∑ z ∈ F, u z‖ ^ 2 ≤ (F.card : ℝ) * ∑ z ∈ F, ‖u z‖ ^ 2 := by
  have h1 : ‖∑ z ∈ F, u z‖ ≤ ∑ z ∈ F, ‖u z‖ := norm_sum_le _ _
  have h2 : (∑ z ∈ F, ‖u z‖) ^ 2 ≤ (F.card : ℝ) * ∑ z ∈ F, ‖u z‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

theorem cg_ofReal_norm_sq (v : V) : ((‖v‖ : ℝ) : ℂ) ^ 2 = ⟪v, v⟫_ℂ :=
  (inner_self_eq_norm_sq_to_K v).symm

variable {ι : Type*} [Fintype ι]

/-- `Σ_y ‖M b_y - s‖² = M² Σ_y ‖b_y‖² - M ‖s‖²` for `s = Σ_y b_y`, `M = |ι|`. -/
theorem cg_sum_norm_smul_sub_sq (b : ι → V) (s : V) (hs : ∑ y, b y = s) :
    ∑ y, ‖(Fintype.card ι : ℂ) • b y - s‖ ^ 2 =
      (Fintype.card ι : ℝ) ^ 2 * ∑ y, ‖b y‖ ^ 2 - (Fintype.card ι : ℝ) * ‖s‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, cg_ofReal_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_natCast,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [← Finset.mul_sum, ← sum_inner, ← inner_sum, hs]
  ring

/-- `Σ_y Σ_z ‖b_y - b_z‖² = 2M Σ_y ‖b_y‖² - 2 ‖s‖²` for `s = Σ_y b_y`, `M = |ι|`. -/
theorem cg_sum_sum_norm_sub_sq (b : ι → V) (s : V) (hs : ∑ y, b y = s) :
    ∑ y, ∑ z, ‖b y - b z‖ ^ 2 =
      2 * (Fintype.card ι : ℝ) * ∑ y, ‖b y‖ ^ 2 - 2 * ‖s‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, cg_ofReal_norm_sq]
  simp only [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp only [← Finset.mul_sum, ← sum_inner, ← inner_sum, hs]
  ring

end Algebra

section Star

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The star inequality `[***]` (parts (A), (B)). -/
theorem cg_star_ineq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Submodule ℂ V) [∀ y, (A y).HasOrthogonalProjection]
    (E : ι → ι → Submodule ℂ V)
    (hAE : ∀ y z, y ≠ z → A y ≤ E y z ∧ A z ≤ E y z)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hloc : ∀ (y : ι) (c : ι → V), (∀ z, z ≠ y → c z ∈ E y z ⊓ (A y)ᗮ) →
      ‖∑ z ∈ Finset.univ.erase y, c z‖ ^ 2 ≤
        ρ * ((Fintype.card ι : ℝ) - 1) * ∑ z ∈ Finset.univ.erase y, ‖c z‖ ^ 2)
    (b : ι → V) (hb : ∀ y, b y ∈ A y) :
    (1 - ρ) * ∑ y, ‖(A y)ᗮ.starProjection (∑ z, b z)‖ ^ 2 ≤
      ρ * ((Fintype.card ι : ℝ) - 2) *
        ((Fintype.card ι : ℝ) * ∑ y, ‖b y‖ ^ 2 - ‖∑ z, b z‖ ^ 2) := by
  have hcardF : ∀ y : ι, ((Finset.univ.erase y).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    intro y
    have h := Finset.card_erase_add_one (Finset.mem_univ y)
    rw [Finset.card_univ] at h
    have h' : ((Finset.univ.erase y).card : ℝ) + 1 = (Fintype.card ι : ℝ) := by
      exact_mod_cast h
    linarith
  have key : ∀ y : ι,
      (1 - ρ) * ‖(A y)ᗮ.starProjection (∑ z, b z)‖ ^ 2 +
          ρ * ‖(Fintype.card ι : ℂ) • b y - ∑ z, b z‖ ^ 2 ≤
        ρ * ((Fintype.card ι : ℝ) - 1) * ∑ z, ‖b y - b z‖ ^ 2 := by
    intro y
    have hQy : (A y)ᗮ.starProjection (b y) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero (hb y)
    -- (A): the local hypothesis applied to `c z = Q_y b_z`
    have hA : ‖(A y)ᗮ.starProjection (∑ z, b z)‖ ^ 2 ≤
        ρ * ((Fintype.card ι : ℝ) - 1) *
          ∑ z ∈ Finset.univ.erase y, ‖(A y)ᗮ.starProjection (b z)‖ ^ 2 := by
      have hc : ∀ z, z ≠ y → (A y)ᗮ.starProjection (b z) ∈ E y z ⊓ (A y)ᗮ := by
        intro z hzy
        refine Submodule.mem_inf.mpr ⟨?_, Submodule.starProjection_apply_mem _ _⟩
        rw [Submodule.starProjection_orthogonal_val]
        exact (E y z).sub_mem ((hAE y z (Ne.symm hzy)).2 (hb z))
          ((hAE y z (Ne.symm hzy)).1 (Submodule.starProjection_apply_mem _ _))
      have h1 := hloc y (fun z => (A y)ᗮ.starProjection (b z)) hc
      have hsum : ∑ z ∈ Finset.univ.erase y, (A y)ᗮ.starProjection (b z) =
          (A y)ᗮ.starProjection (∑ z, b z) := by
        rw [map_sum]
        exact Finset.sum_erase Finset.univ hQy
      rw [hsum] at h1
      exact h1
    -- (B): Cauchy–Schwarz for `P_y (M b_y - s) = Σ_{z ≠ y} P_y (b_y - b_z)`
    have hu : ∑ z ∈ Finset.univ.erase y, (b y - b z) =
        (Fintype.card ι : ℂ) • b y - ∑ z, b z := by
      have h0 : ∑ z ∈ Finset.univ.erase y, (b y - b z) = ∑ z, (b y - b z) :=
        Finset.sum_erase Finset.univ (sub_self (b y))
      rw [h0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul ℂ]
    have hB : ‖(A y).starProjection ((Fintype.card ι : ℂ) • b y - ∑ z, b z)‖ ^ 2 ≤
        ((Fintype.card ι : ℝ) - 1) *
          ∑ z ∈ Finset.univ.erase y, ‖(A y).starProjection (b y - b z)‖ ^ 2 := by
      rw [← hu, map_sum, ← hcardF y]
      exact cg_norm_sum_sq_le _ _
    have hpyth : ∀ x : V,
        ‖x‖ ^ 2 = ‖(A y).starProjection x‖ ^ 2 + ‖(A y)ᗮ.starProjection x‖ ^ 2 :=
      fun x => Submodule.norm_sq_eq_add_norm_sq_starProjection x (A y)
    have hQu : ‖(A y)ᗮ.starProjection ((Fintype.card ι : ℂ) • b y - ∑ z, b z)‖ =
        ‖(A y)ᗮ.starProjection (∑ z, b z)‖ := by
      rw [map_sub, map_smul, hQy, smul_zero, zero_sub, norm_neg]
    have hfull : ∑ z ∈ Finset.univ.erase y, ‖b y - b z‖ ^ 2 = ∑ z, ‖b y - b z‖ ^ 2 :=
      Finset.sum_erase Finset.univ (by simp)
    have hsplit : ∑ z, ‖b y - b z‖ ^ 2 =
        ∑ z ∈ Finset.univ.erase y, ‖(A y).starProjection (b y - b z)‖ ^ 2 +
          ∑ z ∈ Finset.univ.erase y, ‖(A y)ᗮ.starProjection (b z)‖ ^ 2 := by
      rw [← hfull, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [hpyth (b y - b z), map_sub (A y)ᗮ.starProjection, hQy, zero_sub, norm_neg]
    have hpu := hpyth ((Fintype.card ι : ℂ) • b y - ∑ z, b z)
    rw [hQu] at hpu
    rw [hsplit, hpu]
    have hρB := mul_le_mul_of_nonneg_left hB hρ0
    linarith [hA, hρB]
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => key y)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [cg_sum_norm_smul_sub_sq b _ rfl, cg_sum_sum_norm_sub_sq b _ rfl] at hsum
  linarith [hsum]

end Star

end PaperIII.P23.EJZ
