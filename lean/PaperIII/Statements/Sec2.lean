import PaperIII.Defs.Poincare
/-!
# The paper, statements of §2 (Preliminaries)

Lemma 2.1(i),(ii) (`lem:poincare-basic`, main.tex l.203–214). Part (iii) (ultralimits) is not
formalised.
-/

namespace PaperIII

open scoped ENNReal

universe u

/-- **Lemma 2.1(i)** (main.tex l.206–207). For `G = Cay(Q,S)`, `S = S⁻¹` (a multiset), an
action of `Q` on `X` preserving `d`, and `x ∈ X`: `γ(G, X) ≥ R(x)` whenever
`R(x) = 𝔼_g d(x,gx)² / 𝔼_{s ∈ S} d(x,sx)²` is defined (denominator `≠ 0`).
(The paper states it for isometric actions on metric spaces; the Lean statement allows any
`d`-preserving action on any set, which contains that case.) -/
def stmt_lem_poincare_basic_i : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (I : Type) [Finite I] [Nonempty I] (s : I → Q),
    IsSymmFamily s →
    ∀ (X : Type u) (d : X → X → ℝ) (act : Q →* Equiv.Perm X),
      (∀ g x y, d (act g x) (act g y) = d x y) →
      ∀ x : X, avg (fun i : I => d x (act (s i) x) ^ 2) ≠ 0 →
        ENNReal.ofReal (orbitRatio s (fun g => act g) d x) ≤ gammaCay s d

/-- **Lemma 2.1(ii)** (main.tex l.208). `γ(Cay(Q,S), X) ≤ |S| diam(G)²` for every metric space
`X`; `|S|` counts the multiset with multiplicity. -/
def stmt_lem_poincare_basic_ii : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (I : Type) [Finite I] [Nonempty I] (s : I → Q),
    IsSymmFamily s → Generates s →
    ∀ (X : Type u) [MetricSpace X],
      gammaCay s (fun x y : X => dist x y) ≤
        ENNReal.ofReal ((Nat.card I : ℝ) * ((cayGraph s).diam : ℝ) ^ 2)

end PaperIII
