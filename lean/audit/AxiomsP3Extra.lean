import P3Extra.Main

/-!
# Axioms and statement checks for Paper III, Lemma 2.1(iii) and Theorem 6.14(ii)
-/

#print axioms P3Extra.lem_poincare_basic_iii
#print axioms P3Extra.thm_distortion_ii_rel

universe w
example : P3Extra.stmt_lem_poincare_basic_iii.{w} := P3Extra.lem_poincare_basic_iii.{w}
example : P3Extra.stmt_thm_distortion_ii_rel := P3Extra.thm_distortion_ii_rel
