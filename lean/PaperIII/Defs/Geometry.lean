import PaperIII.Defs.Basic
/-!
# The paper: metric geometry needed by the statements and the named hypotheses

Definitional choices (see `lean/STATEMENTS.md`, "Definitional choices"):
* **Geodesic space.** For all `x y` there is `c : ℝ → X` with `c 0 = x`, `c (d x y) = y` and
  `d (c s) (c t) = |s - t|` for `s t ∈ [0, d x y]` (BH I.1.3; number UNVERIFIED).
* **CAT(0)** (main.tex l.175, "We follow [BH]"): a geodesic space satisfying the CN inequality of
  Bruhat–Tits at every midpoint, `d(z,m)² ≤ ½d(z,x)² + ½d(z,y)² − ¼d(x,y)²`. This is equivalent
  to the CAT(0) comparison for geodesic triangles (BH II.1.9, an exercise there; number and
  wording UNVERIFIED, mathematics standard, see the statement-faithfulness audit
* **Hadamard space** = complete CAT(0) space (main.tex l.175).
* **Geometric dimension.** `gdimLE X n` says that every compact subset of `X` has (Lebesgue)
  covering dimension `≤ n`. By Kleiner's Theorem A (main.tex l.187, fact (G1); CL10 uses this as
  its definition of geometric dimension, CL10 Introduction) this is `gdim X ≤ n` for CAT(0)
  spaces. Kleiner's inductive definition via spaces of directions (main.tex l.185) is not
  formalised.
* **Isometric actions** of a group `Γ` on a metric space `Y` are homomorphisms
  `ρ : Γ →* (Y ≃ᵢ Y)`.
-/

namespace PaperIII

open Metric

universe u v

section Metric

variable (X : Type u) [MetricSpace X]

/-- `X` is a geodesic metric space: any two points are joined by a geodesic segment. -/
def IsGeodesicSpace : Prop :=
  ∀ x y : X, ∃ c : ℝ → X, c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), dist (c s) (c t) = |s - t|

/-- The CN inequality (Bruhat–Tits) at every metric midpoint. -/
def CNInequality : Prop :=
  ∀ x y m z : X, dist x m = dist x y / 2 → dist m y = dist x y / 2 →
    dist z m ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4

/-- A CAT(0) space: a geodesic space satisfying the CN inequality (equivalent to the CAT(0)
comparison inequality for geodesic triangles, BH II.1.9 [UNVERIFIED]). -/
def IsCAT0 : Prop := IsGeodesicSpace X ∧ CNInequality X

/-- A Hadamard space: a complete CAT(0) space (main.tex l.175). -/
def IsHadamard : Prop := CompleteSpace X ∧ IsCAT0 X

variable {X}

/-- `C` is (geodesically) convex: every geodesic segment of `X` between points of `C` lies in
`C`. -/
def IsConvexSet (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ c : ℝ → X, c 0 = x → c (dist x y) = y →
    (∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (c s) (c t) = |s - t|) →
    ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), c t ∈ C

end Metric

section Dimension

variable {X : Type u} [TopologicalSpace X]

/-- Lebesgue covering dimension `≤ n` of a subset `K` (in the subspace topology): every finite
cover of `K` by open sets of `X` has a finite refinement by open sets of `X`, still covering `K`,
such that every point of `K` lies in at most `n + 1` of its members. -/
def CoveringDimLE (K : Set X) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Set X), (∀ i, IsOpen (U i)) → K ⊆ ⋃ i, U i →
    ∃ (r : ℕ) (W : Fin r → Set X), (∀ j, IsOpen (W j)) ∧ K ⊆ ⋃ j, W j ∧
      (∀ j, ∃ i, W j ⊆ U i) ∧
      ∀ x ∈ K, {j | x ∈ W j}.ncard ≤ n + 1

variable (X)

/-- `gdim X ≤ n`, via Kleiner's Theorem A (main.tex l.187, (G1)): every compact subset of `X`
has topological (covering) dimension at most `n`. -/
def GdimLE (n : ℕ) : Prop := ∀ K : Set X, IsCompact K → CoveringDimLE K n

/-- `X` has finite geometric dimension. -/
def FiniteGdim : Prop := ∃ n : ℕ, GdimLE X n

end Dimension

section Actions

variable {Γ : Type u} [Group Γ] {Y : Type v} [MetricSpace Y]

/-- The fixed-point set `Fix Γ` of an isometric action. -/
def fixSet (ρ : Γ →* (Y ≃ᵢ Y)) : Set Y := {y | ∀ g, ρ g y = y}

/-- The action has a global fixed point. -/
def HasFixedPoint (ρ : Γ →* (Y ≃ᵢ Y)) : Prop := ∃ y, ∀ g, ρ g y = y

/-- Metrically proper isometric action (main.tex l.175): `{g : d(x, gx) ≤ r}` is finite for every
`x` and `r ≥ 0`. -/
def IsMetricallyProper (ρ : Γ →* (Y ≃ᵢ Y)) : Prop :=
  ∀ (x : Y) (r : ℝ), 0 ≤ r → {g : Γ | dist x (ρ g x) ≤ r}.Finite

/-- `Γ` fixes a point in every isometric action on every nonempty Hadamard space (in universe `v`)
of finite geometric dimension. Spaces are nonempty, as everywhere in the paper.
(Change 2026-12-02, see the statement change log (FORMALIZATION.md §6): without `Nonempty Y` the empty space made
this predicate false for every group, so `stmt_thmA` was false as encoded.) -/
def FixedPointPropertyFiniteGdim (Γ : Type u) [Group Γ] : Prop :=
  ∀ (Y : Type v) [MetricSpace Y], Nonempty Y → IsHadamard Y → FiniteGdim Y →
    ∀ ρ : Γ →* (Y ≃ᵢ Y), HasFixedPoint ρ

end Actions

section Coarse

/-- A family of spaces `Z i` with distance functions `d i` embeds coarsely and uniformly into a
metric space `Y`: there are `ρ₋ ρ₊ : ℝ → ℝ` with `ρ₋ r → ∞` and maps `f i : Z i → Y` with
`ρ₋(d(a,b)) ≤ d(f a, f b) ≤ ρ₊(d(a,b))` (a coarse embedding of the disjoint union in the sense
of MS19 Def. 1.1, components at distance `+∞`). -/
def UniformlyCoarselyEmbeds {I : Type*} (Z : I → Type*) (d : ∀ i, Z i → Z i → ℝ)
    (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∃ ρm ρp : ℝ → ℝ, Filter.Tendsto ρm Filter.atTop Filter.atTop ∧
    ∀ i, ∃ f : Z i → Y, ∀ a b : Z i,
      ρm (d i a b) ≤ dist (f a) (f b) ∧ dist (f a) (f b) ≤ ρp (d i a b)

/-- The box space `⊔_j Z_j` of a countable family of finite metric spaces coarsely embeds into
`Y`. For any box-space metric (restricting to `d_j` on `Z_j`, with distances between distinct
components tending to infinity) this is equivalent to: a uniform coarse embedding of the
components whose images of distinct components are far apart, i.e. for every `R` only finitely
many pairs of distinct components come within distance `R`. -/
def BoxCoarselyEmbeds {J : Type*} (Z : J → Type*) (d : ∀ j, Z j → Z j → ℝ)
    (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∃ ρm ρp : ℝ → ℝ, Filter.Tendsto ρm Filter.atTop Filter.atTop ∧ ∃ f : ∀ j, Z j → Y,
    (∀ j (a b : Z j), ρm (d j a b) ≤ dist (f j a) (f j b) ∧ dist (f j a) (f j b) ≤ ρp (d j a b)) ∧
    ∀ R : ℝ, {p : J × J | p.1 ≠ p.2 ∧ ∃ (a : Z p.1) (b : Z p.2), dist (f p.1 a) (f p.2 b) ≤ R}.Finite

end Coarse

section Distortion

/-- Euclidean distortion `c₂(S, d) ≤ B` (an infimum, so for every `ε > 0` some map into a Hilbert
space has distortion `≤ B + ε`): a noncontracting map `h` with `‖h x − h y‖ ≤ c d(x,y)`,
`c ≤ B + ε`. -/
def EuclDistortionLE {X : Type*} (S : Set X) (d : X → X → ℝ) (B : ℝ) : Prop :=
  ∀ ε > 0, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (h : X → H) (c : ℝ), c ≤ B + ε ∧
      ∀ x ∈ S, ∀ y ∈ S, d x y ≤ ‖h x - h y‖ ∧ ‖h x - h y‖ ≤ c * d x y

end Distortion

section Cone

/-- The Euclidean cone distance (BH I.5.6 [UNVERIFIED]) on representatives `(t, u) ∈ [0,∞) × Y` of points of
the Euclidean cone `C(Y)`:
`d((t,u),(s,v))² = t² + s² − 2ts cos(min(d(u,v), π))`. The apex is the class of `(0, u)`. -/
noncomputable def coneDist {Y : Type*} [PseudoMetricSpace Y] (p q : NNReal × Y) : ℝ :=
  Real.sqrt ((p.1 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2 -
    2 * (p.1 : ℝ) * (q.1 : ℝ) * Real.cos (min (dist p.2 q.2) Real.pi))

end Cone

end PaperIII
