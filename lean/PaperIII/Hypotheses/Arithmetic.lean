import PaperIII.Defs.FunctionFields
import PaperIII.Defs.Misc
/-!
# Named hypotheses: Riemann–Roch dimension counts, LMR00, Lubotzky Prop 3.3.1
-/

namespace PaperIII

open Module

/-- **RR: Riemann–Roch dimension counts** (used in Thm 6.5, main.tex l.811: "By Riemann's theorem
and the bound `ℓ(E) ≤ deg E + 1` for divisors of nonnegative degree [Stichtenoth09, §1.4],
`ad_S − g + 1 ≤ ℓ_a ≤ ad_S + 1` for `a ≥ 0`"; in Lemma 7.2, l.1183: "since
`(c−1)deg v > 2g−2`, the Riemann–Roch theorem gives `dim L(cv) − dim L((c−1)v) = deg v`"; and
the degree count "a nonzero `h ∈ L(aD_S) ∩ 𝔭` would have a zero divisor of degree at least `D`
and a pole divisor of degree at most `ad_S`", l.813).

Source: H. Stichtenoth, *Algebraic function fields and codes*, 2nd ed., GTM 254, Springer 2009
[`Stichtenoth09`] (no local copy; statements FROM MEMORY. Status per the statement audit,
the statement-faithfulness audit the content of every clause below is correct; Thm 1.4.11, Def. 1.4.15,
Thm 1.4.17, Thm 1.5.15 and Thm 1.5.17 are supported by secondary sources; the numbers Lemma 1.4.8,
Prop. 1.4.9 and Cor. 1.4.12 and the exact wording of all items are UNVERIFIED):
* Prop. 1.4.9 [number UNVERIFIED]: `L(A)` is a finite-dimensional vector space over the constant
  field;
* Thm 1.4.11: all principal divisors have degree zero (`deg (x)_0 = deg (x)_∞ = [F : K(x)]`);
* Lemma 1.4.8 / Prop. 1.4.9 / Cor. 1.4.12 [numbers UNVERIFIED]: `ℓ(A) ≤ deg A + 1` if
  `deg A ≥ 0`, and `ℓ(A) = 0` if `deg A < 0`;
* Def. 1.4.15 and Thm 1.4.17 (Riemann): `g := max {deg A − ℓ(A) + 1}` exists, so
  `ℓ(A) ≥ deg A + 1 − g`;
* Thm 1.5.17: if `deg A ≥ 2g − 1` then `ℓ(A) = deg A + 1 − g`.

Lean form, for every global function field `K` with constant field `F_q`. -/
def H_RR : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K],
    IsGlobalFunctionField Fq K → IsConstantField Fq K →
    (∀ A : Divisor Fq K, FiniteDimensional Fq (Submodule.span Fq (rrSpace A))) ∧
    BddAbove (Set.range fun A : Divisor Fq K => A.deg - (ell A : ℤ) + 1) ∧
    (∀ A : Divisor Fq K, A.deg + 1 - genus Fq K ≤ (ell A : ℤ)) ∧
    (∀ A : Divisor Fq K, 0 ≤ A.deg → (ell A : ℤ) ≤ A.deg + 1) ∧
    (∀ A : Divisor Fq K, A.deg < 0 → ell A = 0) ∧
    (∀ A : Divisor Fq K, 2 * genus Fq K - 1 ≤ A.deg → (ell A : ℤ) = A.deg + 1 - genus Fq K) ∧
    ∀ x : K, x ≠ 0 → (Function.support fun P : Place Fq K => P.ord x).Finite ∧
      ∑ᶠ P : Place Fq K, P.ord x * (P.deg : ℤ) = 0

/-- **LMR00: word metric versus building distance** (used in Cor 7.5, main.tex l.1229: "the
word metric of `SL_3(F_q[t])` is bounded by a multiple of the distance in the Bruhat–Tits
building of `SL_3(F_q((1/t)))` plus a constant [LMR00, Theorem A]").

Source: A. Lubotzky, S. Mozes, M. S. Raghunathan, *The word and Riemannian metrics on lattices
of semisimple groups*, Publ. Math. IHÉS 91 (2000), 5–53 [`LMR00`], Theorem A (published version,
read online; OCR-repaired):
> Theorem A. — Let G be a semi-simple group and Γ an irreducible lattice. Then d_R restricted to
> Γ is Lipschitz equivalent to d_W provided rank G ≥ 2.

where `G = ∏ G_i(k_i)` over locally compact non-discrete fields, `d_R` is (on non-archimedean
factors) lifted from the Bruhat–Tits building, "determined up to Lipschitz equivalence (coarse)",
and `d_W` is a word metric of the finitely generated `Γ`.

**Specialised form**: `Γ = SL_3(F_q[t])`, a non-uniform lattice in `SL_3(F_q((1/t)))` (rank 2),
with any finite symmetric generating family; coarse Lipschitz equivalence of `d_W(1, γ)` and
`d(o, γo) = btDistSL3 γ`. -/
def H_LMR00 : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (I : Type) [Fintype I]
    (s : I → Matrix.SpecialLinearGroup (Fin 3) (Polynomial Fq)), IsSymmFamily s → Generates s →
    ∃ C : ℝ, 0 < C ∧ ∀ γ : Matrix.SpecialLinearGroup (Fin 3) (Polynomial Fq),
      wordDist s 1 γ ≤ C * btDistSL3 (γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) + C ∧
      btDistSL3 (γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) ≤ C * wordDist s 1 γ + C

/-- **Lubotzky Prop 3.3.1: (T) ⇒ expanders** (used at main.tex l.380, l.756, l.827, l.942,
l.1071, e.g. l.756: "Property (T) of `EL_n(R)` […] implies that the graphs `Cay(G_W,S)` form an
expander family as `W` varies [Lubotzky94, Proposition 3.3.1]").

Source: A. Lubotzky, *Discrete groups, expanding graphs and invariant measures*, Progr. Math.
125, Birkhäuser 1994 [`Lubotzky94`], Proposition 3.3.1 (verified against the book in the statement audit
auditor, the statement-faithfulness audit verbatim, OCR repaired):
> Proposition 3.3.1. Let Γ be a finitely generated Kazhdan group (e.g.: Γ = SL_n(ℤ), n ≥ 3). Let
> 𝓛 be a family of finite index normal subgroups of Γ and S a fixed finite symmetric (i.e.,
> S⁻¹ = S) set of generators for Γ. Then the family of X(Γ/N, S), the Cayley graphs of the finite
> groups Γ/N, for N ∈ 𝓛, with respect to S (considered as a set of generators of Γ/N) is a family
> of (n, k, c)-expanders for some c > 0, k = |S| and n = |Γ/N|.

In the book the Cayley graph joins `a` to `as`, and Def. 1.1.1 ((n, k, c)-expander) asks
`|∂A| ≥ c(1 − |A|/n)|A|`.

**Spectral form** (as the paper uses it, main.tex l.201: expanders have bounded
`γ_H = 1/(1−λ₂)`): the source's combinatorial expansion is equivalent for bounded degree by the
discrete Cheeger inequality (Dodziuk, Alon–Milman); the multiset `s` of the Lean form contains
the set `S` of the source. -/
def H_Lubotzky : Prop :=
  ∀ (Γ : Type) [Group Γ] (I : Type) [Fintype I] [Nonempty I] (s : I → Γ),
    IsSymmFamily s → Generates s → HasPropertyT Γ →
    ∃ C : NNReal, ∀ (N : Subgroup Γ) [N.Normal], N.FiniteIndex →
      gammaHCay (fun i => (QuotientGroup.mk (s i) : Γ ⧸ N)) ≤ (C : ENNReal)

end PaperIII
