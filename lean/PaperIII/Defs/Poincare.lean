import PaperIII.Defs.Geometry
/-!
# The paper, library L1: Poincaré constants (main.tex §2, "Poincaré constants", l.196–201)

The paper: for a finite connected regular graph `G = (V,E)`, a metric space `X` and `p > 0`,
`γ_p(G,X)` is the least `γ ∈ [0,∞]` with
`𝔼_{u,v ∈ V} d(f u, f v)^p ≤ γ 𝔼_{uv ∈ E} d(f u, f v)^p` for all `f : V → X`,
the left side over uniform ordered pairs, the right side over uniform edges (l.197–201).
Cayley graphs `Cay(Q,S)` have edges `{g, gs}`; for a multiset `S` they are regular multigraphs
and the inequality is read with multiplicities (l.728); a uniform edge is a uniform directed arc
`(g, gs)` with `g ∈ Q` and `s ∈ S` uniform (l.422).

Definitional choices.
* A graph is presented by a finite family of directed arcs `arc : ι → V × V`; the edge average is
  the uniform average over `ι`. Cayley graphs: `ι = Q × I`, `arc (g,i) = (g, g * s i)` for a
  generating family (multiset) `s : I → Q`. Simple graphs: `ι` = darts. For a symmetric `d`,
  the uniform dart is a uniform edge.
* The target is any type `X` with any function `d : X → X → ℝ` (not necessarily a metric): the
  flag distance `d_flag` is defined by a formula and its triangle inequality is part of Prop 4.1
  (named hypothesis VB).
* `γ` takes values in `ℝ≥0∞` and is `sInf {γ | ∀ f, P(f) ≤ γ * E(f)}` (the least such `γ`).
-/

namespace PaperIII

open scoped ENNReal

universe u

section General

variable {V ι X : Type*}

/-- `𝔼_{u,v} d(f u, f v)^2`, over uniform ordered pairs. -/
noncomputable def pairEnergy (d : X → X → ℝ) (f : V → X) : ℝ :=
  avg fun uv : V × V => d (f uv.1) (f uv.2) ^ 2

/-- `𝔼_{e} d(f e₁, f e₂)^2`, over a uniform arc of the family `arc`. -/
noncomputable def arcEnergy (arc : ι → V × V) (d : X → X → ℝ) (f : V → X) : ℝ :=
  avg fun e : ι => d (f (arc e).1) (f (arc e).2) ^ 2

/-- The Poincaré constant `γ(G, (X,d))` (exponent `2`) of the graph given by `arc`. -/
noncomputable def gammaArc (arc : ι → V × V) (d : X → X → ℝ) : ℝ≥0∞ :=
  sInf {γ : ℝ≥0∞ | ∀ f : V → X,
    ENNReal.ofReal (pairEnergy d f) ≤ γ * ENNReal.ofReal (arcEnergy arc d f)}

/-- The Poincaré constant `γ_p(G, (X,d))` for a real exponent `p > 0` (`d^p` is `Real.rpow`). -/
noncomputable def gammaArcP (p : ℝ) (arc : ι → V × V) (d : X → X → ℝ) : ℝ≥0∞ :=
  sInf {γ : ℝ≥0∞ | ∀ f : V → X,
    ENNReal.ofReal (avg fun uv : V × V => d (f uv.1) (f uv.2) ^ p) ≤
      γ * ENNReal.ofReal (avg fun e : ι => d (f (arc e).1) (f (arc e).2) ^ p)}

/-- The Poincaré ratio of a map `f` (exponent `2`). -/
noncomputable def poincareRatio (arc : ι → V × V) (d : X → X → ℝ) (f : V → X) : ℝ :=
  pairEnergy d f / arcEnergy arc d f

end General

section Cayley

variable {Q : Type*} [Group Q] {I : Type*}

/-- Arcs `(g, g s_i)` of the Cayley graph `Cay(Q, S)` for a generating family `s : I → Q`. -/
def cayArc (s : I → Q) : Q × I → Q × Q := fun gi => (gi.1, gi.1 * s gi.2)

/-- `γ(Cay(Q,S), (X,d))`. -/
noncomputable def gammaCay {X : Type*} (s : I → Q) (d : X → X → ℝ) : ℝ≥0∞ :=
  gammaArc (cayArc s) d

/-- The underlying simple graph of `Cay(Q,S)` (adjacency `h = g s` or `g = h s`, `g ≠ h`); used
for the graph diameter `diam(G)`. -/
def cayGraph (s : I → Q) : SimpleGraph Q :=
  SimpleGraph.fromRel fun g h => ∃ i, h = g * s i

/-- The word metric of `Cay(Q,S)`: the graph distance (`0` between different components). -/
noncomputable def wordDist (s : I → Q) (g h : Q) : ℝ := ((cayGraph s).dist g h : ℝ)

/-- `S = S⁻¹` as a multiset: an involution `σ` of the index type with `s (σ i) = (s i)⁻¹`. -/
def IsSymmFamily (s : I → Q) : Prop := ∃ σ : I ≃ I, ∀ i, s (σ i) = (s i)⁻¹

/-- `S` generates `Q`. -/
def Generates (s : I → Q) : Prop := Subgroup.closure (Set.range s) = ⊤

/-- Orbit ratio `R(x) = 𝔼_g d(x, gx)² / 𝔼_{s ∈ S} d(x, sx)²` (main.tex l.207) for an action
`act` and a function `d`. -/
noncomputable def orbitRatio {Y : Type*} (s : I → Q) (act : Q → Y → Y) (d : Y → Y → ℝ)
    (y : Y) : ℝ :=
  avg (fun g : Q => d y (act g y) ^ 2) / avg (fun i : I => d y (act (s i) y) ^ 2)

end Cayley

section AddCayley

variable {A : Type*} [AddGroup A] {I : Type*}

/-- Arcs `(a, a + s_i)` of the Cayley graph of an additive group. -/
def cayArcAdd (s : I → A) : A × I → A × A := fun ai => (ai.1, ai.1 + s ai.2)

/-- `γ(Cay(A,S), (X,d))` for an additive group `A`. -/
noncomputable def gammaCayAdd {X : Type*} (s : I → A) (d : X → X → ℝ) : ℝ≥0∞ :=
  gammaArc (cayArcAdd s) d

end AddCayley

section Graph

variable {V : Type*}

/-- Arcs of a simple graph: its darts (directed edges). -/
def graphArc (G : SimpleGraph V) : G.Dart → V × V := fun e => (e.fst, e.snd)

/-- `γ(G, (X,d))` for a simple graph `G`. -/
noncomputable def gammaGraph {X : Type*} (G : SimpleGraph V) (d : X → X → ℝ) : ℝ≥0∞ :=
  gammaArc (graphArc G) d

/-- A finite connected regular graph (the standing assumption of main.tex l.197). -/
def IsFinConnRegular [Finite V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ k : ℕ, ∀ v, (G.neighborSet v).ncard = k

end Graph

section Constants

variable {V ι : Type*}

/-- The real distance `|x - y|`. -/
def realDist (x y : ℝ) : ℝ := |x - y|

/-- `γ_H(G) = γ(G, ℝ)` (main.tex l.201). -/
noncomputable def gammaHArc (arc : ι → V × V) : ℝ≥0∞ := gammaArc arc realDist

/-- `γ_Had(G) = sup_X γ(G, X)` over all Hadamard spaces `X` (in universe `u`) (main.tex l.201). -/
noncomputable def gammaHadArc (arc : ι → V × V) : ℝ≥0∞ :=
  ⨆ (X : Type u) (m : MetricSpace X) (_ : @IsHadamard X m), gammaArc arc (@dist X m.toDist)

/-- `γ_H(Cay(Q,S))`. -/
noncomputable def gammaHCay {Q I : Type*} [Group Q] (s : I → Q) : ℝ≥0∞ := gammaHArc (cayArc s)

/-- `γ_Had(Cay(Q,S))`. -/
noncomputable def gammaHadCay {Q I : Type*} [Group Q] (s : I → Q) : ℝ≥0∞ :=
  gammaHadArc.{u} (cayArc s)

/-- `γ_H` of the Cayley graph of an additive group. -/
noncomputable def gammaHCayAdd {A I : Type*} [AddGroup A] (s : I → A) : ℝ≥0∞ :=
  gammaHArc (cayArcAdd s)

/-- `γ_Had` of the Cayley graph of an additive group. -/
noncomputable def gammaHadCayAdd {A I : Type*} [AddGroup A] (s : I → A) : ℝ≥0∞ :=
  gammaHadArc.{u} (cayArcAdd s)

end Constants

section Expanders

/-- A family of finite Cayley graphs `Cay(Q j, s j)` (each with a finite generating family
indexed by `I j`) is a **bounded-degree expander family** if the degrees `|I j|` are bounded,
the orders `|Q j|` are unbounded, every `s j` is symmetric and generating, and `γ_H` is uniformly
bounded (equivalently, a uniform spectral gap: `γ_H = 1/(1-λ₂)`, main.tex l.201). -/
def IsExpanderFamily {J : Type*} (Q : J → Type*) [∀ j, Group (Q j)]
    (I : J → Type*) (s : ∀ j, I j → Q j) : Prop :=
  (∀ j, Finite (Q j) ∧ Finite (I j) ∧ Nonempty (I j)) ∧ (∃ D : ℕ, ∀ j, Nat.card (I j) ≤ D) ∧
    (∀ N : ℕ, ∃ j, N ≤ Nat.card (Q j)) ∧
    (∀ j, IsSymmFamily (s j) ∧ Generates (s j)) ∧
    ∃ C : NNReal, ∀ j, gammaHCay (s j) ≤ (C : ℝ≥0∞)

/-- A family of Cayley graphs is a **Hadamard expander** (main.tex l.201, EMN25 §4.3) if it is a
bounded-degree family of unbounded order with `sup γ_Had < ∞`. -/
def IsHadamardExpander {J : Type*} (Q : J → Type*) [∀ j, Group (Q j)]
    (I : J → Type*) (s : ∀ j, I j → Q j) : Prop :=
  (∀ j, Finite (Q j) ∧ Finite (I j) ∧ Nonempty (I j)) ∧ (∃ D : ℕ, ∀ j, Nat.card (I j) ≤ D) ∧
    (∀ N : ℕ, ∃ j, N ≤ Nat.card (Q j)) ∧
    ∃ C : NNReal, ∀ j, gammaHadCay.{u} (s j) ≤ (C : ℝ≥0∞)

/-- **Super-expanders** (Mendel–Naor, Lafforgue): bounded-degree Cayley graphs of unbounded order
that are expanders with respect to every uniformly convex Banach space `E`, i.e.
`sup_j γ(G_j, E) < ∞` (for the norm distance). -/
def IsSuperExpanderFamily {J : Type*} (Q : J → Type*) [∀ j, Group (Q j)]
    (I : J → Type*) (s : ∀ j, I j → Q j) : Prop :=
  IsExpanderFamily Q I s ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E], ∃ C : NNReal, ∀ j, gammaCay (s j) (fun x y : E => dist x y) ≤ C

end Expanders

end PaperIII
