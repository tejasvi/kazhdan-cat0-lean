import P3More.Prop37Gen
import P3More.DegreeSharp

/-!
# Axioms and statement check for Paper III, Proposition 3.7 in general and Lemma 7.2(i)
-/

#print axioms P3More.prop_uniform_gen
#print axioms P3More.degree_lemma_i_sharp

universe w
example : P3More.stmt_prop_uniform_gen.{w} := P3More.prop_uniform_gen.{w}
