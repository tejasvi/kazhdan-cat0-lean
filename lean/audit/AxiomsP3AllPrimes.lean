import P3AllPrimes.Main

/-!
# Axioms and statement checks for Paper III, Remark 3.21 (every prime)
-/

#print axioms P3AllPrimes.lem_phase_p
#print axioms P3AllPrimes.lem_cycle_p
#print axioms P3AllPrimes.lem_walks_p
#print axioms P3AllPrimes.prop_fpindex_p
#print axioms P3AllPrimes.rem_allprimes_rel
#print axioms P3AllPrimes.rem_allprimes
#print axioms P3AllPrimes.rem_allprimes_inst

universe w
example : P3AllPrimes.stmt_lem_phase_p := P3AllPrimes.lem_phase_p
example : P3AllPrimes.stmt_lem_cycle_p := P3AllPrimes.lem_cycle_p
example : P3AllPrimes.stmt_lem_walks_p := P3AllPrimes.lem_walks_p
example : P3AllPrimes.stmt_prop_fpindex_p := P3AllPrimes.prop_fpindex_p
example : P3AllPrimes.stmt_rem_allprimes_rel.{w} := P3AllPrimes.rem_allprimes_rel.{w}
example : P3AllPrimes.stmt_rem_allprimes.{w} := P3AllPrimes.rem_allprimes.{w}
example : P3AllPrimes.stmt_rem_allprimes_inst.{w} := P3AllPrimes.rem_allprimes_inst.{w}
