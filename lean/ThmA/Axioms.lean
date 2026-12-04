import ThmA

/-! `#print axioms` for every final theorem (run `lake env lean ThmA/Axioms.lean`). -/

-- L1 (Step 1)
#print axioms ThmA.step1_identity
#print axioms ThmA.step1_quadratic_le
#print axioms ThmA.step1_tail_le
#print axioms ThmA.step1_tail_tiny
#print axioms ThmA.step1_bound
#print axioms ThmA.step1_bound_tau
-- L2 (Step 3)
#print axioms ThmA.tuple_sum_eq
#print axioms ThmA.inner_sum_le_half
#print axioms ThmA.step3_sum_le_two_pow_mul
#print axioms ThmA.step3_weight_bound
#print axioms ThmA.hasSum_two_zpow_neg
#print axioms ThmA.tsum_two_zpow_neg
#print axioms ThmA.tsum_Ici_two_zpow_neg
#print axioms ThmA.tsum_le_of_le_two_zpow_neg
-- L3 (Lemma nilpotent)
#print axioms ThmA.map_leftComm
#print axioms ThmA.mem_center_of_commute_generators
#print axioms ThmA.leftComm_mem_center
#print axioms ThmA.nilpotent_of_leftComm_eq_one
#print axioms ThmA.finite_of_leftComm_eq_one
#print axioms ThmA.lemma_nilpotent
#print axioms ThmA.closure_finite_of_leftComm_eq_one
-- Extras (Relators.lean): Steps 1 and 3 at the level of relator sets
#print axioms ThmA.wpow_sum
#print axioms ThmA.wpow_anti
#print axioms ThmA.degree_leftComm
#print axioms ThmA.step3_weight_bound_gen
#print axioms ThmA.mem_hellyRelators
#print axioms ThmA.step3_HRn_bound
#print axioms ThmA.step1_HR0_le
#print axioms ThmA.degree_base_relators
#print axioms ThmA.step1_full
-- Extras (NilpotentConv.lean): Lemma nilpotent for any commutator convention
#print axioms ThmA.CommConv.lemma_nilpotent
#print axioms ThmA.lemma_nilpotent_convInv
#print axioms ThmA.convMathlib_leftComm
