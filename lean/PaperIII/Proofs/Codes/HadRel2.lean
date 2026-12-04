import PaperIII.Proofs.Codes.Nilpotent
import PaperIII.Proofs.Algebra.ThmPolygrowth
import PaperIII.Proofs.Algebra.CorUR2
/-!
# `γ_Had` forms of 6.4 and 6.19(ii), and Corollary 6.22

From the Algebra files' `cor_ur2` and `thm_polygrowth`, with the VB upgrade
`HadRel.gammaArc_VB_le_gammaHad`.
-/

namespace PaperIII

open Module

open scoped ENNReal

/-- **Corollary 6.4, `γ_Had` bound, relative to VB** (from the Algebra files' `cor_ur2`). -/
theorem cor_ur2_had_rel : stmt_cor_ur2_had_rel := by
  intro hVB p _ k hk
  refine (cor_ur2 p k hk).trans (HadRel.gammaArc_VB_le_gammaHad hVB _ (ZMod p) _ ?_)
  rw [Module.finrank_fin_fun]
  omega

/-- **Theorem 6.19(ii), `γ_Had` bound, relative to VB** (from the Algebra files'
`thm_polygrowth`). -/
theorem thm_polygrowth_had_rel : stmt_thm_polygrowth_had_rel := by
  intro hVB k _ _ R _ _ X h1 hgen n hn W _ _ _ _ _ hsimple hdim w₀ hw₀
  have h := thm_polygrowth k R X h1 hgen n hn W hsimple hdim w₀ hw₀
  dsimp only at h ⊢
  intro C m hC hm hgrowth
  refine (h.2.2 C m hC hm hgrowth).trans
    (HadRel.gammaArc_VB_le_gammaHad hVB (cayArc (elemFamily (k := k) (W := W) (n := n) X)) k
      (Fin n → W) ?_)
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith

/-- **Corollary 6.22, bound, relative to Bass–Guivarc'h and VB** (main.tex l.1076–1080), from the
the Algebra files' Theorem 6.19 (`thm_polygrowth`). The hypothesis `H_BassGuivarch` is formally
redundant: the statement already assumes `HasGrowthDegree T m`. -/
theorem cor_nilpotent_rel : stmt_cor_nilpotent_rel :=
  cor_nilpotent_rel_of_polygrowth thm_polygrowth

/-- **Corollary 6.21, `γ_Had` bound, relative to VB**, from the bound of Corollary 6.21
(`stmt_cor_polyring_bound`, the Algebra files). -/
theorem cor_polyring_had_rel_of (hpoly : stmt_cor_polyring_bound) : stmt_cor_polyring_had_rel := by
  intro hVB F _ _ m n hm hn ζ hζ 𝔪 _ hD
  have h := hpoly F m n hm hn ζ hζ 𝔪 hD
  dsimp only at h ⊢
  haveI : FiniteDimensional F (MvPolynomial (Fin m) F ⧸ 𝔪) :=
    Module.finite_of_finrank_pos (by omega)
  refine h.trans (HadRel.gammaArc_VB_le_gammaHad hVB _ F _ ?_)
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith

end PaperIII
