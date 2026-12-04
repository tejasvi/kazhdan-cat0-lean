import PaperIII.Defs.FunctionFields
/-!
# Auxiliary facts on `S`-integers, TO BE PROVED (not hypotheses)

The proofs of Theorem 6.5 and Theorem 7.1 use the following facts about the ring of `S`-integers
of a global function field. By the user's decision (2026-12-02) item 5 (finitely many ideals of
each degree) is **not** a named hypothesis: it is a statement to be proved (fallback: a named
hypothesis only if the proof is expensive, and then only with the user's approval and a cost
estimate). The two further facts below were drafted together with item 5; confirmed: to be
proved . The
hypothesis-relative statements of 6.5 and 7.1 (`Statements/Rel.lean`) do **not** take them as
arguments; their proofs will use them as proved lemmas.

Uses in the paper: main.tex l.813 ("If `ad_S < D`, then `ϱ` is injective on `L(aD_S)`: a nonzero
`h ∈ L(aD_S) ∩ 𝔭` would have a zero divisor of degree at least `D` and a pole divisor of degree
at most `ad_S`"), l.1162 and l.1185 (the same for nonzero ideals `𝔞`), l.1207 ("it is finite
because `O_S` has finitely many ideals of each degree").
-/

namespace PaperIII

open Module

/-- **(item 5) Finitely many ideals of each degree** in `O_S` (main.tex l.1207). TO BE PROVED
(e.g. from the finiteness of the number of places of each degree of a finite extension of
`F_q(t)`). -/
def stmt_OS_finite_ideals : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K],
    IsGlobalFunctionField Fq K → IsConstantField Fq K → ∀ S : Finset (Place Fq K), S.Nonempty →
      ∀ D : ℕ, {𝔞 : Ideal (sIntegers S) | 𝔞 ≠ ⊥ ∧ idealDeg S 𝔞 = D}.Finite

/-- **`O_S/𝔞` is finite-dimensional over `F_q`** for every nonzero ideal `𝔞` (implicit in
"`D = dim_{F_q} O_S/𝔞`", main.tex l.803, l.1162). TO BE PROVED. -/
def stmt_OS_quot_findim : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K],
    IsGlobalFunctionField Fq K → IsConstantField Fq K → ∀ S : Finset (Place Fq K), S.Nonempty →
      ∀ 𝔞 : Ideal (sIntegers S), 𝔞 ≠ ⊥ → FiniteDimensional Fq (QuotS S 𝔞)

/-- **Zero divisors of elements of an ideal** (main.tex l.813, l.1185): every nonzero element of a
nonzero ideal `𝔞` of `O_S` has a zero divisor outside `S` of degree at least `deg 𝔞`. TO BE PROVED
(it expresses `dim O_S/xO_S = ∑_{P ∉ S} ord_P(x) deg P` and `xO_S ⊆ 𝔞`). -/
def stmt_OS_ideal_zero_divisor : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K],
    IsGlobalFunctionField Fq K → IsConstantField Fq K → ∀ S : Finset (Place Fq K), S.Nonempty →
      ∀ 𝔞 : Ideal (sIntegers S), 𝔞 ≠ ⊥ → ∀ x ∈ 𝔞, x ≠ 0 →
        (idealDeg S 𝔞 : ℤ) ≤ ∑ᶠ (P : Place Fq K) (_ : P ∉ S), max (P.ord (x : K)) 0 * (P.deg : ℤ)

end PaperIII
