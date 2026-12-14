import PaperIII.Proofs.Codes.HadRel2
import PaperIII.Proofs.Flags.HVB
/-!
# Corollary 6.22 (bound) without named hypotheses

The frozen statement `stmt_cor_nilpotent_rel` (Cor 6.22, first assertion) has the premises
`H_BassGuivarch` and `H_VB`. `H_VB` is proved in the package (`H_VB_holds`). `H_BassGuivarch` is
formally redundant: the statement already assumes `HasGrowthDegree T m`, and the package's proof
`cor_nilpotent_rel_of_polygrowth` never uses the binder (`intro _hBG …`). The package gave no
binder-free form because that needs a copy of the proof. This file gives it: the proof below is
the package's proof of `cor_nilpotent_rel_of_polygrowth` (`Proofs/Codes/Nilpotent.lean`),
copied with the two premises removed, `H_VB` supplied by `H_VB_holds` and Theorem 6.19 by
`thm_polygrowth`.

The `example … := rfl` checks that `stmt_cor_nilpotent_rel` is definitionally
`H_BassGuivarch → H_VB.{0,0} → stmt_cor_nilpotent_P23`, i.e. that the new statement is the frozen
one with exactly these two premises removed.
-/

namespace PaperIII.P23

open Module
open scoped ENNReal

open Classical in
/-- **Corollary 6.22, bound** (main.tex l.1076–1080), with no named hypothesis
(`stmt_cor_nilpotent_rel` without `H_BassGuivarch`, `H_VB`). -/
noncomputable def stmt_cor_nilpotent_P23 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (Λ : Type) [Group Λ] [Infinite Λ] (T : Finset Λ),
    (∀ t ∈ T, t⁻¹ ∈ T) → Subgroup.closure (T : Set Λ) = ⊤ →
    (∃ H : Subgroup Λ, H.FiniteIndex ∧ Group.IsNilpotent H) →
    ∀ ζ : F, (Fintype.card F ≠ ringChar F → Subring.closure {ζ} = ⊤) →
    ∀ m : ℕ, HasGrowthDegree (fun t : T => (t : Λ)) m →
      let X : Finset (MonoidAlgebra F Λ) :=
        insert 1 (T.image (MonoidAlgebra.of F Λ)) ∪
          (if Fintype.card F = ringChar F then ∅ else {algebraMap F (MonoidAlgebra F Λ) ζ})
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n →
        ∀ (W : Type) [AddCommGroup W] [Module (MonoidAlgebra F Λ) W] [Module F W]
          [IsScalarTower F (MonoidAlgebra F Λ) W] [FiniteDimensional F W],
          IsSimpleModule (MonoidAlgebra F Λ) W → 2 ≤ finrank F W →
          ENNReal.ofReal ((max (((finrank F W : ℝ) / (2 * C)) ^ (1 / (m : ℝ)) - 1) 0) ^ 2 /
              (log2 (finrank F W)) ^ 2) ≤
            gammaHadCay.{0} (elemFamily (k := F) (W := W) (n := n) X)

example : stmt_cor_nilpotent_rel = (H_BassGuivarch → H_VB.{0, 0} → stmt_cor_nilpotent_P23) :=
  rfl

open Nilpotent in
/-- **Corollary 6.22, bound, with no named hypothesis.** The proof is the package's proof of
`cor_nilpotent_rel_of_polygrowth`, with `h := thm_polygrowth` and `hVB := H_VB_holds`. -/
theorem cor_nilpotent_P23 : stmt_cor_nilpotent_P23 := by
  have h : stmt_thm_polygrowth := thm_polygrowth
  have hVB : H_VB.{0, 0} := H_VB_holds
  intro F _ _ Λ _ _ T hT hgen _hvn ζ hζ m hgrowth X
  obtain ⟨C₁, C₂, hC₁, hC₂, hgr⟩ := hgrowth
  refine ⟨max C₂ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n hn W _ _ _ _ _ hsimple
    hdim => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : (max (((finrank F W : ℝ) / (2 * max C₂ 1)) ^ (1 / ((0 : ℕ) : ℝ)) - 1) 0) ^ 2 /
        (log2 (finrank F W)) ^ 2 = 0 := by
      rw [Nat.cast_zero, div_zero, Real.rpow_zero, sub_self, max_self]
      simp
    rw [h0, ENNReal.ofReal_zero]
    exact zero_le
  -- membership facts for `X`
  have hX1 : (1 : MonoidAlgebra F Λ) ∈ X := by
    simp [X]
  have hXT : ∀ t ∈ T, MonoidAlgebra.of F Λ t ∈ X := fun t ht => by
    simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
    exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
  have hXζ : Fintype.card F ≠ ringChar F → algebraMap F (MonoidAlgebra F Λ) ζ ∈ X := fun hp => by
    simp [X, hp]
  have hXsub : ∀ x ∈ X, x = 1 ∨ (∃ t ∈ T, MonoidAlgebra.of F Λ t = x) ∨
      x = algebraMap F (MonoidAlgebra F Λ) ζ := by
    intro x hx
    simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · split_ifs at h3 with hp
      · simp at h3
      · exact Or.inr (Or.inr (Finset.mem_singleton.1 h3))
  have hXgen := closure_X_eq_top T hT hgen ζ hζ X hXT hXζ
  have : Nontrivial W := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have := Module.finrank_zero_of_subsingleton (R := F) (M := W)
    omega
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hpoly := h F (MonoidAlgebra F Λ) X hX1 hXgen n hn W hsimple hdim w₀ hw₀
  dsimp only at hpoly
  obtain ⟨hφpos, -, hii⟩ := hpoly
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hb := hii (max C₂ 1) (m : ℝ) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmpos
    (algGrowth_bound T hgen ζ X hXsub m hC₁ hC₂ hgr)
  have hD2 : (2 : ℝ) ≤ finrank F W := by exact_mod_cast hdim
  have hlog : 0 < log2 (finrank F W) := by
    unfold log2
    exact Real.logb_pos (by norm_num) (by linarith)
  have hVBle := HadRel.gammaArc_VB_le_gammaHad hVB
    (cayArc (elemFamily (k := F) (W := W) (n := n) X)) F (Fin n → W) (by
      rw [Module.finrank_pi_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith)
  refine le_trans ?_ (hb.trans hVBle)
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hφpos (by positivity))
  exact mul_le_of_le_one_left (sq_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _))

end PaperIII.P23
