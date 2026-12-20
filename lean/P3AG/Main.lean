import P3AG.AGCodes
import P3AG.AGOf

/-!
# Paper III, Corollary 6.8 (algebraic-geometry codes), assembled

* evaluation at places of degree one, the zero count, and the codes `C_L(P_1 + ⋯ + P_N, kP_0)` from `H_RR` and
  `H_GS95`: `P3AG/AGEval.lean`, `AGCodes.lean`;
* the binary codes through Lemma 6.6 and the Poincaré bounds through Theorem 6.7: `P3AG/AGOf.lean`.
-/

namespace P3AG

open PaperIII Module

/-- **Corollary 6.8** (`main.tex` l.1012–1017), relative to `H_RR` and `H_GS95`. -/
theorem cor_AG_rel : stmt_cor_AG_rel := by
  intro hRR hGS
  refine cor_AG_of_codes fun M => ?_
  obtain ⟨F, _, _, _, hcard, hchar, N, C₁, C, hMN, hsch, hprod, hdist, hdimC, hdimC₁⟩ := ag_codes hRR hGS M
  exact ⟨F, inferInstance, inferInstance, inferInstance, hchar, hcard, N, C₁, C, hMN, hsch, hprod,
    by exact_mod_cast hdist, hdimC, hdimC₁⟩

end P3AG
