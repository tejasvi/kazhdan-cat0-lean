import P3Tripod.INDelta
import P3Tripod.TCRed
import P3Tripod.Polar
import P3Tripod.MotzkinStraus
import P3Tripod.Circle
import P3Tripod.Dim1
import P3Tripod.OtherDim
import P3Tripod.Heps
import P3Tripod.ThmTripod

/-!
# Paper III, Section 6.9 — Tripod-free targets of low dimension, assembled

The nine statements of `P3Tripod/Spec.lean` for Paper III §6.9, proved with no extra axiom. Lemmas 6.30 and 6.31
and Theorem 6.29 are proved relative to the premises on spaces of directions that their statements list; Lemmas 6.34
and 6.35 are stated for the parts described in their docstrings:
* Eq. (8): `P3Tripod.in_delta` (`P3Tripod/INDelta.lean`).
* Lemma 6.30 (`lem:tcred`): `P3Tripod.lem_tcred` (`P3Tripod/TCRed.lean`).
* Lemma 6.31 (`lem:polar`): `P3Tripod.lem_polar` (`P3Tripod/Polar.lean`).
* Lemma 6.32 (`lem:MS`): `P3Tripod.lem_MS` (`P3Tripod/MotzkinStraus.lean`).
* Lemma 6.33 (`lem:circle`): `P3Tripod.lem_circle` (`P3Tripod/Winding.lean`, `CircleRamp.lean`, `Circle.lean`).
* Lemma 6.34 (`lem:dim1`): `P3Tripod.lem_dim1_cases` (`P3Tripod/Dim1.lean`, assembled below).
* Remark 6.36 (`rem:otherdim`): `P3Tripod.rem_otherdim` (`P3Tripod/OtherDim.lean`).
* Lemma 6.35 (`lem:Heps`): `P3Tripod.lem_Heps` (`P3Tripod/Heps.lean`).
* Theorem 6.29 (`thm:tripodfree`): `P3Tripod.thm_tripodfree` (`P3Tripod/ThmTripod.lean`, assembled below).
-/

namespace P3Tripod

universe u

/-- **Lemma 6.34** (`lem:dim1`, circle-embedding cases): arcs `[0, ℓ]` (`ℓ < 2π`) and pairs of disjoint arcs of
diameter `< π − ε` at distance `≥ π` are D-trivial. -/
theorem lem_dim1_cases : stmt_lem_dim1_cases :=
  lem_dim1_cases_of lem_circle

/-- **Theorem 6.29** (`thm:tripodfree`, (a) and (b)), relative to the premises on spaces of directions listed in
`stmt_thm_tripodfree`: `δ(X) ≤ cos⁴(ε/2)`, resp. `(1 - η/4)²`, and the Poincaré bounds. -/
theorem thm_tripodfree : stmt_thm_tripodfree.{u} :=
  thm_tripodfree_of in_delta.{u} lem_tcred.{u} lem_polar.{u} lem_MS.{u}

end P3Tripod
