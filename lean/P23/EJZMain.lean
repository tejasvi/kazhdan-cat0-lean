import P23.EJZ.Assembly
import P23.EJZ.Arr
import P23.EJZ.CG
/-!
# `H_EJZ` (paper Thm 3.2) proved

`H_EJZ`: for `d ≥ 6` and primes `p > (d − 1)²`, the group `G(K_d, F_p)` has property (T)
(EJZ10, Prop 7.4, (T) part). The proof is an elementary rewrite of EJZ10 §§4–5:
* `P23/EJZ/Heis.lean`: in a unitary representation, for the generators `x = x_i`, `y = x_j`
  (`x^p = y^p = 1`, `[x,y]` commuting with `x` and `y`), `x`-fixed and `y`-fixed vectors orthogonal
  to the `⟨x,y⟩`-fixed vectors are `1/√p`-orthogonal (EJZ10 Thm 4.4 / Prop 4.8), by averaging.
* `P23/EJZ/CGStar.lean`, `CGDual.lean`, `CG.lean`: the complete-graph criterion in subspace form
  (EJZ10 Thm 5.1 for complete graphs, Example 5.2), with a density argument in the Hilbert space
  of tuples in place of spectral theory.
* `P23/EJZ/ArrAlg.lean`, `Arr.lean`: the induction over subsets of generators (EJZ10 Cor 5.3) and
  the resulting uniform Kazhdan-type bound.
* `P23/EJZ/Assembly.lean`: property (T) with the finite set `{x_i}`; `ε = 1/√p < 1/(d−1)`.
The condition `d ≥ 6` is not used by the (T) part.
-/

namespace PaperIII.P23

theorem H_EJZ_holds : H_EJZ :=
  EJZ.H_EJZ_of_arr (EJZ.arr_of_cg (by intro V _ _ _; exact EJZ.cg_holds V))

end PaperIII.P23
