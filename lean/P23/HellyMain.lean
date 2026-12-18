import P23.Helly.Reduction
import P23.Helly.CubeKKM
import P23.Helly.Kuhn
/-!
# Discharging `H_Helly` (Paper III, Lemma 3.3)

`H_Helly`: closed convex subsets `C_1, …, C_k` of a Hadamard space of geometric dimension `≤ n`
(`GdimLE`: every compact subset has covering dimension `≤ n`) such that every subfamily of at most
`n + 1` of them has a common point, have a common point.

Proof (no simplex, no Brouwer theorem from outside Mathlib):
* `Helly.cubeSperner` (`P23/Helly/Kuhn.lean`): the cubical Sperner lemma (Kuhn's lemma) on the
  Kuhn triangulation of `[0,N]^d`, by door counting with a flip involution, by induction on `d`;
* `Helly.cubeKKMClosed_of_sperner`, `Helly.cubeKKMOpen_of_closed` (`P23/Helly/CubeKKM.lean`): the
  KKM lemma on the cube `[0,1]^d` for the staircase weights `wt`, closed and open;
* `Helly.H_Helly_of_kkm` (`P23/Helly/Reduction.lean`): for a minimal non-intersecting subfamily
  `C_0, …, C_d` (`d ≥ n + 1`) and points `p_i ∈ ⋂_{j ≠ i} C_j`, the cone map
  `G = coneMap (geodesic combinations) d p` (`P23/Helly/ConeMap.lean`) is continuous on the cube,
  and `G x ∈ C_j` whenever `wt x j = 0`; covering dimension `≤ n` of the compact `G([0,1]^d)` gives
  an open cover `V_j ⊆ X ∖ C_j` of the image of order `≤ n + 1`, whose pull-back satisfies the KKM
  condition; the KKM point lies in all `d + 1 ≥ n + 2` sets `V_j`, a contradiction.
-/

namespace PaperIII.P23

universe u

/-- **`H_Helly` holds** (Paper III, Lemma 3.3), in every universe. -/
theorem H_Helly_holds : H_Helly.{u} :=
  Helly.H_Helly_of_kkm fun d =>
    Helly.cubeKKMOpen_of_closed d (Helly.cubeKKMClosed_of_sperner d (Helly.cubeSperner d))

end PaperIII.P23
