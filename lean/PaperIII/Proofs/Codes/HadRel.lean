import PaperIII.Proofs.Codes.Schur
import PaperIII.Proofs.Codes.CorProduct
import PaperIII.Proofs.Codes.BCH
import PaperIII.Proofs.Algebra.CorFF
import PaperIII.Proofs.Algebra.CorUR
import PaperIII.Statements.Rel
/-!
# The upgrades `γ_Had ≥ γ(·, 𝒱)` relative to VB (Prop 4.1)

* `gammaHad_ge_VB_rel`: under `H_VB`, `𝒱(V)` (`dim V ≥ 2`) with `d_flag` is a Hadamard space in
  `Type`, so it is one of the spaces in the supremum defining `γ_Had`.
* The `γ_Had` forms of Theorem 6.7, Corollary 6.9, Proposition 6.10 (from the bounds proved here)
  and of Corollaries 6.2, 6.3 (from the Algebra files' `cor_ff_bound`, `cor_ur_bound`).
-/

namespace PaperIII

open Module

open scoped ENNReal

namespace HadRel

/-- The generic upgrade for an arbitrary family of arcs. -/
lemma gammaArc_VB_le_gammaHad (hVB : H_VB.{0, 0}) {Vx ι : Type} (arc : ι → Vx × Vx) (k : Type)
    [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (hV : 2 ≤ finrank k V) :
    gammaArc arc (VB.dist : VB k V → VB k V → ℝ) ≤ gammaHadArc.{0} arc := by
  obtain ⟨m, hm, hHad, -⟩ := hVB k V hV
  have h : (VB.dist : VB k V → VB k V → ℝ) = @dist _ m.toDist := by
    funext x y; exact (hm x y).symm
  rw [h]
  unfold gammaHadArc
  exact le_iSup_of_le (VB k V) (le_iSup_of_le m (le_iSup_of_le hHad le_rfl))

lemma coe_lt_of_lt_of_le {x : ℝ} {a b : ℝ≥0∞} (h : ((x : ℝ) : EReal) < (a : EReal)) (hab : a ≤ b) :
    ((x : ℝ) : EReal) < (b : EReal) :=
  lt_of_lt_of_le h (EReal.coe_ennreal_le_coe_ennreal_iff.2 hab)

lemma neg_one_lt (b : ℝ≥0∞) (x : ℝ) (hx : x < 0) : ((x : ℝ) : EReal) < (b : EReal) :=
  lt_of_lt_of_le (by exact_mod_cast hx) (EReal.coe_ennreal_nonneg b)

end HadRel

open HadRel

/-- **`γ_Had ≥ γ(·, 𝒱)` relative to VB** (main.tex l.762, l.805, l.1059). -/
theorem gammaHad_ge_VB_rel : stmt_gammaHad_ge_VB_rel := by
  intro hVB
  exact ⟨fun Q _ I s k _ V _ _ _ hV => gammaArc_VB_le_gammaHad hVB (cayArc s) k V hV,
    fun A _ I s k _ V _ _ _ hV => gammaArc_VB_le_gammaHad hVB (cayArcAdd s) k V hV⟩

/-- **Theorem 6.7, `γ_Had` form, relative to VB.** -/
theorem thm_schur_had_rel : stmt_thm_schur_had_rel := by
  intro hVB F _ _ _ N C₁ C₂ C hk hS hnz
  by_cases hk1 : finrank F C₁ = 0
  · exact neg_one_lt _ _ (by rw [hk1]; norm_num)
  have h := thm_schur F N C₁ C₂ C hk hS hnz
  refine coe_lt_of_lt_of_le h (gammaArc_VB_le_gammaHad hVB (cayArcAdd (codeGens C)) F _ ?_)
  rw [Module.finrank_fin_fun]
  omega

/-- **Corollary 6.9, `γ_Had` form, relative to VB.** -/
theorem cor_product_had_rel : stmt_cor_product_had_rel := by
  intro hVB N₁ m G hG C₁ hcoord
  by_cases hm : m = 0
  · exact neg_one_lt _ _ (by rw [hm]; norm_num)
  have h := (cor_product N₁ m G hG hcoord).2.2
  refine coe_lt_of_lt_of_le h
    (gammaArc_VB_le_gammaHad hVB (cayArcAdd (codeGens (tensorCode C₁ C₁))) (ZMod 2) _ ?_)
  rw [Module.finrank_fin_fun]
  omega

/-- **Proposition 6.10, `γ_Had` form, relative to VB.** -/
theorem prop_bch_had_rel : stmt_prop_bch_had_rel := by
  intro hVB r t K _ _ hK α hα ht1 htq hred
  have h := (prop_bch r t K hK α hα ht1 htq).2.2 hred
  refine h.trans (gammaArc_VB_le_gammaHad hVB (cayArcAdd (quotCubeGens (bchCode K r t α))) K _ ?_)
  rw [Module.finrank_fin_fun]
  omega

/-- **Corollary 6.2, `γ_Had` bound, relative to VB** (from the Algebra files' `cor_ff_bound`). -/
theorem cor_ff_had_rel : stmt_cor_ff_had_rel := by
  intro hVB p _ n hn f hf hdeg
  refine (cor_ff_bound p n hn f hf hdeg).trans
    (gammaArc_VB_le_gammaHad hVB (cayArc (ffGens p n f)) (ZMod p) _ ?_)
  rw [Module.finrank_fin_fun]
  nlinarith

/-- **Corollary 6.3, `γ_Had` bound, relative to VB** (from the Algebra files' `cor_ur_bound`). -/
theorem cor_ur_had_rel : stmt_cor_ur_had_rel := by
  intro hVB p _ k hk
  refine (cor_ur_bound p k hk).trans (gammaArc_VB_le_gammaHad hVB _ (ZMod p) _ ?_)
  rw [Module.finrank_fin_fun]
  omega

end PaperIII
