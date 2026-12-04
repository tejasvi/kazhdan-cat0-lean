import PaperIII.Statements.Sec2
import PaperIII.Statements.Sec4
import PaperIII.Statements.Sec5
import PaperIII.Statements.Sec6a
import PaperIII.Statements.Sec6b
import PaperIII.Proofs.Codes.Fourier
import PaperIII.Proofs.Codes.Bilinear
import PaperIII.Proofs.Codes.QCube
import PaperIII.Proofs.Codes.Product
import PaperIII.Proofs.Codes.Schur
import PaperIII.Proofs.Codes.CorProduct
import PaperIII.Proofs.Codes.BCHCosets
import PaperIII.Proofs.Codes.BCHHankel
import PaperIII.Proofs.Codes.BCHSyndrome
import PaperIII.Proofs.Codes.BCHGamma
import PaperIII.Proofs.Codes.BCH
import PaperIII.Proofs.Codes.Dichotomy
import PaperIII.Proofs.Codes.DichotomyB
import PaperIII.Proofs.Codes.Bulge
import PaperIII.Proofs.Codes.ThmDPoincare
import PaperIII.Proofs.Codes.ThmD
import PaperIII.Proofs.Codes.HadRel
import PaperIII.Proofs.Codes.Nilpotent
import PaperIII.Proofs.Codes.HadRel2
import PaperIII.Proofs.Codes.HadRel3
/-! # Proofs, group Codes (root file; the Codes proof agent adds its imports here only)

* `Codes/Fourier.lean` (L4): `γ_H` of abelian Cayley graphs from characters (`γ_H = 1/(1 − λ₂)`).
* `Codes/Bilinear.lean`: Lemma 5.4 (`lem_bilinear`).
* `Codes/QCube.lean` (L5): quotient cubes, trace duality; Lemma 6.6 (`lem_qcube`).
* `Codes/Product.lean` (L5): tensor codes, `d(C₁ ⊗ C₂) = d(C₁) d(C₂)`, `(C₁ ⊗ C₁)^* ≅ M_m`.
* `Codes/Schur.lean`: Theorem 6.7 (`thm_schur`), from the Flags files' `prop_cocycle_abelian`.
* `Codes/CorProduct.lean`: Corollary 6.9 (`cor_product`).
* `Codes/BCHCosets.lean`, `BCHHankel.lean`, `BCHSyndrome.lean`, `BCHGamma.lean`: BCH ingredients
  (cyclotomic cosets, Hankel/Schwartz–Zippel, syndrome map and redundancy, the Poincaré bound).
* `Codes/BCH.lean`: Proposition 6.10 (`prop_bch`).
* `Codes/Dichotomy.lean`: Theorem 6.11(b) relative to Cor 6.2 (`thm_dichotomy_b_of_ff`); base change
  of vector buildings; `𝔼 rank A > m − 1`; `γ(H_m, 𝒱(F_p^{2m})) > m − 1`.
* `Codes/DichotomyB.lean`: Theorem 6.11(b) (`thm_dichotomy_b`), using the Algebra files'
  `cor_ff_bound` (Corollary 6.2).
* `Codes/Bulge.lean`: Lemma 5.9 (`lem_bulge`), edge bulging into `Y × ℓ₂(E)`.
* `Codes/ThmDPoincare.lean`: Poincaré inequalities (Hilbert-valued; exponent 1 by layer cake;
  exponent p ≥ 1 by Matoušek's extrapolation).
* `Codes/ThmD.lean`: Theorem 5.3(c) (`thmD_c`), via test measures on `M_m(F_q) ⊆ M_fin(F_q)`.
* `Codes/HadRel.lean` : `gammaHad_ge_VB_rel` and the `γ_Had` forms of 6.2, 6.3, 6.7, 6.9, 6.10
  relative to `H_VB`.
* `Codes/Nilpotent.lean` : Cor 6.22 relative to Thm 6.19 (`cor_nilpotent_rel_of_polygrowth`).
* `Codes/HadRel2.lean` : `cor_ur2_had_rel` (6.4), `thm_polygrowth_had_rel` (6.19(ii)) and
  `cor_nilpotent_rel` (6.22), from the Algebra files' `cor_ur2`, `thm_polygrowth`; and
  `cor_polyring_had_rel_of`.
* `Codes/HadRel3.lean` : `cor_polyring_had_rel` (6.21), from the Algebra files'
  `cor_polyring_bound`.
-/
