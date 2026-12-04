import PaperIII.Defs.Misc
/-!
# Named hypotheses: Bass–Guivarc'h, Grigorchuk; and Gromov–Kondo cones (Mendel–Naor Lemma 3.9)
-/

namespace PaperIII

open Filter

universe u

/-- **Bass–Guivarc'h** (used in Cor 6.22, main.tex l.1085: "`β(a)` is the number of elements of
`Λ` of word length at most `a`, so `β(a) ≤ C(a+1)^m` by the theorem of Bass and Guivarc'h").

Sources: H. Bass, *The degree of polynomial growth of finitely generated nilpotent groups*, Proc.
LMS (3) 25 (1972) [`Bass72`]; Y. Guivarc'h, *Croissance polynomiale et périodes des fonctions
harmoniques*, Bull. SMF 101 (1973) [`Guivarch73`] (no local copies; wording FROM MEMORY,
UNVERIFIED; content confirmed by secondary sources per the statement audit, the statement-faithfulness audit for
a finitely generated nilpotent group with lower central series `Λ_k`,
`C⁻¹ a^d ≤ β(a) ≤ C a^d` for `a ≥ 1`, `d = ∑_k k · rank(Λ_k/Λ_{k+1})`; the same holds for
virtually nilpotent groups (pass to a finite-index nilpotent subgroup).

Lean form: a finitely generated virtually nilpotent group has polynomial growth of an integer
degree `d` (two-sided), for every finite generating family. The degree of polynomial growth `m`
of the paper is this `d`. (Bass's formula for `d` is not used by the paper and is not
included.) -/
def H_BassGuivarch : Prop :=
  ∀ (Λ : Type) [Group Λ] (I : Type) [Fintype I] (s : I → Λ), Generates s →
    (∃ H : Subgroup Λ, H.FiniteIndex ∧ Group.IsNilpotent H) →
    ∃ (d : ℕ) (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ a : ℕ, 1 ≤ a →
      C₁ * (a : ℝ) ^ d ≤ groupGrowth s a ∧ (groupGrowth s a : ℝ) ≤ C₂ * (a : ℝ) ^ d

/-- **Grigorchuk: subexponential growth** (used in Cor 6.23, main.tex l.1099: "`β(t)` is the
number of elements of `Λ` of word length at most `t`, which grows subexponentially
[Grigorchuk84]").

Source: R. I. Grigorchuk, *Degrees of growth of finitely generated groups and the theory of
invariant means*, Izv. Akad. Nauk SSSR Ser. Mat. 48 (1984) [`Grigorchuk84`] (no local copy;
wording FROM MEMORY, UNVERIFIED; content confirmed by secondary sources per the statement audit,
the statement-faithfulness audit the first Grigorchuk group has intermediate growth,
`exp(√n) ≼ β(n) ≼ exp(n^α)` with `α < 1`; in particular `log β(t) = o(t)`.

Lean form: `log β(t) = o(t)` for the growth function `grigGrowth`. -/
def H_Grigorchuk : Prop :=
  Asymptotics.IsLittleO atTop (fun t : ℕ => Real.log (grigGrowth t)) (fun t : ℕ => (t : ℝ))

/-- **Gromov–Kondo cones** (Mendel–Naor Lemma 3.9; used in Remark 3.9, main.tex l.383, and the
remark at l.1235; not used by any statement formalised here).

Source: M. Mendel, A. Naor, *Expanders with respect to Hadamard spaces and random graphs*, Duke
Math. J. 164 (2015), 1471–1548 [`MN15`], Lemma 3.9 (local arXiv:1306.5434v2):
> Lemma 3.9. Let F be a family of connected graphs satisfying (35), and let (U_F, d_F) be the
> metric space defined by (36) and (37). Then Cone(U_F, d_F) is a Hadamard space. Moreover, for
> every G ∈ F the metric space (Σ(G), d_{Σ(G)}) embeds into Cone(U_F, d_F) with O(1) distortion,
> namely, c_{Cone(U_F,d_F)}(Σ(G), d_{Σ(G)}) ≤ π(R_F + 1)/2. (47)

with (35) `R_F := sup_{G∈F} diam(G)/girth(G) < ∞`.

**Corrected constant.** The local v2 has a factor-2 slip in its (49); the argument gives
distortion `≤ π(R_F + 1)`. The Lean form uses
`π(R_F + 1)` and only the vertex sets (the paper's use); graphs are simple and not acyclic. -/
def H_GromovKondo : Prop :=
  ∀ (J : Type) (V : J → Type) [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j)) (R : ℝ),
    (∀ j, (G j).Connected) → (∀ j, ¬ (G j).IsAcyclic) →
    (∀ j, ((G j).diam : ℝ) ≤ R * (G j).girth) →
    ∃ (Z : Type u) (_ : MetricSpace Z), IsHadamard Z ∧ ∀ j, ∃ (f : V j → Z) (c : ℝ), 0 < c ∧
      ∀ x y : V j, c * (G j).dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ Real.pi * (R + 1) * c * (G j).dist x y

end PaperIII
