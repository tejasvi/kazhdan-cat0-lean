import P3Tripod.Main

/-!
# Axioms and statement checks for all 9 results of Paper III Section 6.9
-/

#print axioms P3Tripod.in_delta
#print axioms P3Tripod.lem_tcred
#print axioms P3Tripod.lem_polar
#print axioms P3Tripod.lem_MS
#print axioms P3Tripod.lem_circle
#print axioms P3Tripod.lem_dim1_cases
#print axioms P3Tripod.rem_otherdim
#print axioms P3Tripod.lem_Heps
#print axioms P3Tripod.thm_tripodfree

universe w
example : P3Tripod.stmt_IN_delta.{w} := P3Tripod.in_delta.{w}
example : P3Tripod.stmt_lem_tcred.{w} := P3Tripod.lem_tcred.{w}
example : P3Tripod.stmt_lem_polar.{w} := P3Tripod.lem_polar.{w}
example : P3Tripod.stmt_lem_MS.{w} := P3Tripod.lem_MS.{w}
example : P3Tripod.stmt_lem_circle := P3Tripod.lem_circle
example : P3Tripod.stmt_lem_dim1_cases := P3Tripod.lem_dim1_cases
example : P3Tripod.stmt_rem_otherdim.{w} := P3Tripod.rem_otherdim.{w}
example : P3Tripod.stmt_lem_Heps.{w} := P3Tripod.lem_Heps.{w}
example : P3Tripod.stmt_thm_tripodfree.{w} := P3Tripod.thm_tripodfree.{w}
