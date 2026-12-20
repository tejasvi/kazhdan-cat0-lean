import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Lean statements: Paper III, Section 6.9 — Tripod-free targets of low dimension
# (Theorem 6.29, Poincaré inequality (8), Lemmas 6.30–6.35, Remark 6.36; no proofs)

Paper: "A residually finite Kazhdan group with fixed points on finite-dimensional CAT(0) spaces, and vector
buildings as Hadamard targets" (Paper III; Zenodo concept 10.5281/zenodo.24755195, aiXiv 2612.01067, Hexagon
2612.00227; its Lean record is Zenodo concept 10.5281/zenodo.24797908), version 5, §6.9 (`main.tex` l.1315–1421):
* Izeki–Nayatani invariant `δ(X)` and Poincaré inequality (8) (`stmt_IN_delta`);
* Lemma 6.30 (`lem:tcred`, tangent-cone reduction), relative to the interface `TangentDirData`;
* Lemma 6.31 (`lem:polar`, polar decomposition), relative to the interface `PolarDirData`;
* Lemma 6.32 (`lem:MS`, Motzkin–Straus bound `β(w) ≤ cos²(ε/2)` under `(H_ε)`);
* Lemma 6.33 (`lem:circle`, every circle `S^1_L` of length `L ≥ 2π` is D-trivial);
* Lemma 6.34 (`lem:dim1`): the model spaces of its classification (arcs, pairs of arcs) are D-trivial; the
  classification itself ("no branching", the list of 1-dimensional `(H_ε)` spaces) is not formalized;
* Lemma 6.35 (`lem:Heps`): the `η`-tripod inequality passes to subsets, rescalings and limits of distances, and
  forces `(H_ε)` on a space whose Euclidean cone satisfies it; the cone embeddings into ultralimits are not
  formalized;
* Remark 6.36 (`rem:otherdim`, subsets of Hilbert spheres and spherical joins `Σ₁ * Σ₂` of D-trivial spaces);
* Theorem 6.29 (`thm:tripodfree`, parts (a) and (b)), relative to premises on spaces of directions that the paper
  derives from its hypotheses (see the docstring of `stmt_thm_tripodfree`).
-/

namespace P3Tripod

open Filter Topology
open scoped InnerProductSpace ENNReal

universe u v

/-! ### Finite probability measures, truncated distance, balance, `D(w)`, `β(w)`, and D-triviality -/

/-- A finitely supported probability measure on `Σ`, given by `n` points `pts : Fin n → Σ` and nonnegative weights
`wt : Fin n → ℝ` summing to `1`. -/
structure FinProb (S : Type u) where
  n : ℕ
  pts : Fin n → S
  wt : Fin n → ℝ
  wt_nonneg : ∀ j, 0 ≤ wt j
  wt_sum : ∑ j : Fin n, wt j = 1

/-- Truncated distance `d̄(x, y) = min(d(x, y), π)`. -/
noncomputable def truncDist {S : Type u} (d : S → S → ℝ) (x y : S) : ℝ :=
  min (d x y) Real.pi

/-- The balance function `B_w(v) = ∑_j w_j cos d̄(v, σ_j)` (`main.tex` l.1345). -/
noncomputable def balFn {S : Type u} (d : S → S → ℝ) (w : FinProb S) (v : S) : ℝ :=
  ∑ j : Fin w.n, w.wt j * Real.cos (truncDist d v (w.pts j))

/-- `w` is balanced on `(Σ, d)` if `B_w(v) ≤ 0` for all `v : Σ` (`main.tex` l.1345). -/
def IsBalanced {S : Type u} (d : S → S → ℝ) (w : FinProb S) : Prop :=
  ∀ v : S, balFn d w v ≤ 0

/-- Admissibility of a map `g : Fin w.n → H` into the unit sphere of a real Hilbert space: `‖g j‖ = 1` and, for
atoms of positive weight, `⟪g j, g k⟫ ≥ cos d̄(σ_j, σ_k)` (equivalently `∠(g j, g k) ≤ d̄(σ_j, σ_k)`,
`main.tex` l.1347). Only the support of `w` is constrained, as in the paper, so `D(w)` depends only on the measure
(atoms of weight `0` do not change it; when `d x x = 0`, neither do repeated points). -/
def IsAdmissible {S : Type u} (d : S → S → ℝ) (w : FinProb S)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : Fin w.n → H) : Prop :=
  (∀ j, ‖g j‖ = 1) ∧
    ∀ j k, 0 < w.wt j → 0 < w.wt k → Real.cos (truncDist d (w.pts j) (w.pts k)) ≤ ⟪g j, g k⟫_ℝ

/-- The invariant `D(w) = inf_g ‖∑_j w_j g(σ_j)‖²` over admissible maps into Euclidean space `ℝ^{w.n}`
(by Gram-matrix reduction, every Hilbert-space admissible map is realized in `ℝ^{w.n}`, `main.tex` l.1347). -/
noncomputable def dInv {S : Type u} (d : S → S → ℝ) (w : FinProb S) : ℝ :=
  sInf {r : ℝ | ∃ g : Fin w.n → EuclideanSpace ℝ (Fin w.n),
    IsAdmissible d w g ∧ r = ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2}

/-- The balance gap `β(w) = -sup_{v ∈ Σ} B_w(v)` (`main.tex` l.1347). -/
noncomputable def betaVal {S : Type u} (d : S → S → ℝ) (w : FinProb S) : ℝ :=
  -(sSup (Set.range (balFn d w)))

/-- `(Σ, d)` is D-trivial if `D(w) = 0` for every balanced finitely supported probability measure `w` on `Σ`. -/
def IsDTrivial {S : Type u} (d : S → S → ℝ) : Prop :=
  ∀ w : FinProb S, IsBalanced d w → dInv d w = 0

/-- Property `(H_ε)`: no three points are pairwise at truncated distance `≥ π - ε` (`main.tex` l.1328). -/
def HasHeps {S : Type u} (d : S → S → ℝ) (ε : ℝ) : Prop :=
  ∀ x y z : S, ¬ (Real.pi - ε ≤ truncDist d x y ∧
    Real.pi - ε ≤ truncDist d y z ∧ Real.pi - ε ≤ truncDist d z x)

/-! ### Hadamard spaces, barycentres, Izeki–Nayatani `δ(X)`, and Poincaré constants -/

/-- Geodesic metric space. -/
def IsGeodesicSpace (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ c : ℝ → X, c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), dist (c s) (c t) = |s - t|

/-- Bruhat–Tits CN inequality at metric midpoints. -/
def CNInequality (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y m z : X, dist x m = dist x y / 2 → dist m y = dist x y / 2 →
    dist z m ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4

/-- A CAT(0) space. -/
def IsCAT0 (X : Type u) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧ CNInequality X

/-- A Hadamard space: complete CAT(0) space. -/
def IsHadamard (X : Type u) [MetricSpace X] : Prop :=
  CompleteSpace X ∧ IsCAT0 X

/-- `b` is a barycentre of a finitely supported probability measure `μ` on `X`. -/
def IsBarycentre {X : Type u} [MetricSpace X] (μ : FinProb X) (b : X) : Prop :=
  ∀ y : X, ∑ j : Fin μ.n, μ.wt j * dist b (μ.pts j) ^ 2 ≤
    ∑ j : Fin μ.n, μ.wt j * dist y (μ.pts j) ^ 2

/-- Competitor map `φ : Fin μ.n → H` for `δ(μ)` at barycentre `b`: `‖φ j‖ = d(y_j, b)` and, for atoms of positive
weight, `‖φ j - φ k‖ ≤ d(y_j, y_k)` (`main.tex` l.1322: maps on `supp μ`). -/
def IsINCompetitor {X : Type u} [MetricSpace X] (μ : FinProb X) (b : X)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : Fin μ.n → H) : Prop :=
  (∀ j, ‖φ j‖ = dist (μ.pts j) b) ∧
    ∀ j k, 0 < μ.wt j → 0 < μ.wt k → ‖φ j - φ k‖ ≤ dist (μ.pts j) (μ.pts k)

/-- The Izeki–Nayatani invariant `δ(μ)` of a finitely supported probability measure `μ` with barycentre `b`
(`main.tex` l.1320–1322; `0` if `∑ μ_j d(y_j, b)² = 0`). -/
noncomputable def inDeltaMu {X : Type u} [MetricSpace X] (μ : FinProb X) (b : X) : ℝ :=
  let Z := ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2
  if Z = 0 then 0
  else sInf {r : ℝ | ∃ φ : Fin μ.n → EuclideanSpace ℝ (Fin μ.n),
    IsINCompetitor μ b φ ∧ r = ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 / Z}

/-- The Izeki–Nayatani invariant `δ(X) = sup_μ δ(μ)` of a Hadamard space `X` (`main.tex` l.1322). -/
noncomputable def inDelta (X : Type u) [MetricSpace X] : ℝ :=
  sSup {r : ℝ | ∃ (μ : FinProb X) (b : X), IsBarycentre μ b ∧ r = inDeltaMu μ b}

/-- Finite connected regular graph (same definition as Paper III). -/
def IsFinConnRegular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Nonempty V ∧ G.Connected ∧ ∃ deg : ℕ, 1 ≤ deg ∧ ∀ v : V, (Finset.univ.filter (G.Adj v)).card = deg

/-- Uniform average over a finite type. -/
noncomputable def finAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a : α, f a) / (Fintype.card α : ℝ)

/-- Graph Poincaré constant `γ(G, X)` over nonconstant maps `f : V → X` (same convention as Paper III). -/
noncomputable def gammaGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : Type u} (d : X → X → ℝ) : ℝ≥0∞ :=
  sSup {c : ℝ≥0∞ | ∃ f : V → X,
    let num := finAvg (fun uv : V × V => d (f uv.1) (f uv.2) ^ 2)
    let den := (∑ u : V, ∑ v : V, if G.Adj u v then d (f u) (f v) ^ 2 else 0) /
      ((∑ u : V, (Finset.univ.filter (G.Adj u)).card : ℕ) : ℝ)
    0 < den ∧ c = ENNReal.ofReal (num / den)}

/-- Hilbert-space Poincaré constant `γ_H(G) = γ(G, ℝ)`. -/
noncomputable def gammaH {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ≥0∞ :=
  gammaGraph G (fun x y : ℝ => |x - y|)

/-- The `η`-tripod inequality on a metric space `X` (`main.tex` eq. (9), l.1330). -/
def HasTripodIneq (X : Type u) [MetricSpace X] (η : ℝ) : Prop :=
  ∀ a₁ a₂ a₃ c : X,
    dist a₁ a₂ ^ 2 + dist a₂ a₃ ^ 2 + dist a₃ a₁ ^ 2 ≤
      (4 - η) * (dist a₁ c ^ 2 + dist a₂ c ^ 2 + dist a₃ c ^ 2)

/-- Euclidean cone distance `d_C((r, x), (s, y)) = √(r² + s² - 2rs cos d̄(x, y))` over `(Λ, d)`. -/
noncomputable def coneDist {Λ : Type u} (d : Λ → Λ → ℝ) (p q : NNReal × Λ) : ℝ :=
  Real.sqrt ((p.1 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2 -
    2 * (p.1 : ℝ) * (q.1 : ℝ) * Real.cos (truncDist d p.2 q.2))

/-- Spherical join distance on `(Σ₁, d₁) * (Σ₂, d₂)`, parametrized by `(x, y, θ)` with `θ ∈ [0, π/2]`
(`main.tex` l.1420). -/
noncomputable def joinDist {S₁ S₂ : Type u} (d₁ : S₁ → S₁ → ℝ) (d₂ : S₂ → S₂ → ℝ)
    (p q : S₁ × S₂ × Set.Icc (0 : ℝ) (Real.pi / 2)) : ℝ :=
  Real.arccos
    (Real.cos p.2.2.1 * Real.cos q.2.2.1 * Real.cos (truncDist d₁ p.1 q.1) +
     Real.sin p.2.2.1 * Real.sin q.2.2.1 * Real.cos (truncDist d₂ p.2.1 q.2.1))

/-! ### CAT(1) polar-direction interface and tangent-cone interface -/

/-- Interface for a space of directions `(S_v, d_v)` at `v : Σ` in a complete CAT(1) space `(Σ, d)`: some type
with a map `σ ↦ u(σ)` and the two properties used in Lemma 6.31 (`main.tex` l.1365–1371), taken as fields (they are
not derived here from a CAT(1) structure): (i) the first-variation inequality at a maximizer `v` of `B_w`
("Balance" paragraph of the proof); (ii) the angle comparison
`cos d̄(σ, σ') ≤ cos a cos a' + sin a sin a' cos d̄_v(u(σ), u(σ'))` for `0 < a, a' < π` and `d̄(σ, σ') < π`. In a
CAT(1) space (ii) holds: by CAT(1) comparison if `a + a' + d(σ, σ') < 2π`, and otherwise because the right side is
at least `cos(a + a') ≥ cos d(σ, σ')`. -/
structure PolarDirData {S : Type u} (d : S → S → ℝ) (v : S) where
  Dir : Type u
  dDir : Dir → Dir → ℝ
  dirOf : S → Dir
  dDir_nonneg : ∀ u₁ u₂, 0 ≤ dDir u₁ u₂
  first_var : ∀ (w : FinProb S),
    (∀ x : S, balFn d w x ≤ balFn d w v) →
    ∀ ξ : Dir,
      ∑ j : Fin w.n, w.wt j * Real.sin (truncDist d v (w.pts j)) *
        Real.cos (truncDist dDir ξ (dirOf (w.pts j))) ≤ 0
  sph_comp : ∀ σ σ' : S,
    let a := truncDist d v σ
    let a' := truncDist d v σ'
    0 < a → a < Real.pi → 0 < a' → a' < Real.pi → truncDist d σ σ' < Real.pi →
    Real.cos (truncDist d σ σ') ≤
      Real.cos a * Real.cos a' +
        Real.sin a * Real.sin a' * Real.cos (truncDist dDir (dirOf σ) (dirOf σ'))

/-- Interface for the space of directions `(S_b X, d_b)` at a point `b` of a Hadamard space `X`: some type with a
map `y ↦ σ_y` and the two properties used in Lemma 6.30 (`main.tex` l.1353–1355), taken as fields: (i) the
first-variation inequality `∑_y μ(y) d(y, b) cos d_b(ξ, σ_y) ≤ 0` at a barycentre `b`, for every direction `ξ`
(the paper's first variation formula of §2, extended to all directions by density); (ii) the cone comparison
`d_{T_b X}(Log_b x, Log_b y) ≤ d(x, y)` (eq. (4)). The record's `PaperIII` library proves related facts for
uniform measures and geodesic directions; no Lean link from them to this interface is made here. -/
structure TangentDirData {X : Type u} [MetricSpace X] (b : X) where
  Dir : Type u
  dDir : Dir → Dir → ℝ
  dirOf : X → Dir
  dDir_nonneg : ∀ ξ η, 0 ≤ dDir ξ η
  dDir_le_pi : ∀ ξ η, dDir ξ η ≤ Real.pi
  bary_first_var : ∀ (μ : FinProb X), IsBarycentre μ b → ∀ ξ : Dir,
    ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b * Real.cos (dDir ξ (dirOf (μ.pts j))) ≤ 0
  cone_comp : ∀ x y : X,
    coneDist dDir (⟨dist x b, dist_nonneg⟩, dirOf x) (⟨dist y b, dist_nonneg⟩, dirOf y) ≤ dist x y

/-! ### Statements of Section 6.9 -/

/-- **Izeki–Nayatani Poincaré bound (8)** (`main.tex` l.1323–1326): if `X` is a Hadamard space with
`δ(X) < 1`, then `γ(G, X) ≤ (2 / (1 - δ(X))) * γ_H(G)` for every finite connected regular graph `G`. -/
def stmt_IN_delta : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsHadamard X → inDelta X < 1 →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsFinConnRegular G →
      gammaGraph G (fun x y : X => dist x y) ≤
        ENNReal.ofReal (2 / (1 - inDelta X)) * gammaH G

/-- **Lemma 6.30** (`lem:tcred`, `main.tex` l.1349–1355): tangent-cone reduction at a barycentre `b`. -/
def stmt_lem_tcred : Prop :=
  ∀ (X : Type u) [MetricSpace X] (b : X) (T : TangentDirData b) (μ : FinProb X),
    IsBarycentre μ b →
    let W := ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b
    let Z := ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2
    ∀ (hW : 0 < W),
    let w : FinProb T.Dir :=
      { n := μ.n
        pts := fun j => T.dirOf (μ.pts j)
        wt := fun j => μ.wt j * dist (μ.pts j) b / W
        wt_nonneg := fun j => div_nonneg (mul_nonneg (μ.wt_nonneg j) dist_nonneg) (le_of_lt hW)
        wt_sum := by
          rw [← Finset.sum_div]
          exact div_self (ne_of_gt hW) }
    IsBalanced T.dDir w ∧
      inDeltaMu μ b ≤ (W ^ 2 / Z) * dInv T.dDir w ∧
      (W ^ 2 / Z) * dInv T.dDir w ≤ dInv T.dDir w

/-- **Lemma 6.31** (`lem:polar`, `main.tex` l.1357–1373): polar decomposition at a maximizer `v` of `B_w`. -/
def stmt_lem_polar : Prop :=
  ∀ (S : Type u) (d : S → S → ℝ),
    (∀ x, d x x = 0) → ∀ (hd0 : ∀ x y, 0 ≤ d x y), (∀ x y, d x y = d y x) →
    (∀ x y z, d x z ≤ d x y + d y z) →
    ∀ (w : FinProb S) (v : S) (P : PolarDirData d v),
      IsBalanced d w → (∀ x : S, balFn d w x ≤ balFn d w v) →
      let M := ∑ j : Fin w.n, w.wt j * Real.sin (truncDist d v (w.pts j))
      (∀ (hM : 0 < M),
        let w' : FinProb P.Dir :=
          { n := w.n
            pts := fun j => P.dirOf (w.pts j)
            wt := fun j => w.wt j * Real.sin (truncDist d v (w.pts j)) / M
            wt_nonneg := fun j => div_nonneg
              (mul_nonneg (w.wt_nonneg j) (Real.sin_nonneg_of_nonneg_of_le_pi
                (le_min (hd0 _ _) (le_of_lt Real.pi_pos)) (min_le_right _ _)))
              (le_of_lt hM)
            wt_sum := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hM) }
        IsBalanced P.dDir w' ∧ dInv d w ≤ betaVal d w ^ 2 + M ^ 2 * dInv P.dDir w') ∧
      ((M = 0 ∨ IsDTrivial P.dDir) → dInv d w ≤ betaVal d w ^ 2)

/-- **Lemma 6.32** (`lem:MS`, `main.tex` l.1375–1381): Motzkin–Straus bound `β(w) ≤ cos²(ε / 2)` under `(H_ε)`. -/
def stmt_lem_MS : Prop :=
  ∀ (S : Type u) (d : S → S → ℝ) (ε : ℝ),
    (∀ x, d x x = 0) → (∀ x y, 0 ≤ d x y) → (∀ x y, d x y = d y x) →
    0 < ε → ε < Real.pi → HasHeps d ε →
    ∀ w : FinProb S, IsBalanced d w → betaVal d w ≤ Real.cos (ε / 2) ^ 2

/-- **Lemma 6.33** (`lem:circle`, `main.tex` l.1383–1389): for `L ≥ 2π`, the circle `AddCircle L` of length `L`
is D-trivial (with an admissible map into `S¹ ⊂ ℂ` of mean `0`). -/
def stmt_lem_circle : Prop :=
  ∀ L : ℝ, 2 * Real.pi ≤ L →
    ∀ w : FinProb (AddCircle L), IsBalanced (fun x y : AddCircle L => dist x y) w →
      (∃ g : Fin w.n → ℂ, (∀ j, ‖g j‖ = 1) ∧
        (∀ j k, Real.cos (truncDist (fun x y : AddCircle L => dist x y) (w.pts j) (w.pts k)) ≤
          RCLike.re (star (g j) * g k)) ∧
        ∑ j : Fin w.n, (w.wt j : ℂ) * g j = 0) ∧
      dInv (fun x y : AddCircle L => dist x y) w = 0

/-- **Lemma 6.34** (`lem:dim1`, circle-embedding cases, `main.tex` l.1398–1401): every arc `[0, ℓ]` (`ℓ < 2π`)
and every pair of disjoint arcs of diameter `< π - ε` at distance `≥ π` are D-trivial (together with circles of
length `L ≥ 2π` from Lemma 6.33, covering all three cases of the 1-dimensional `(H_ε)` classification). -/
def stmt_lem_dim1_cases : Prop :=
  (∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < 2 * Real.pi →
    IsDTrivial (fun x y : Set.Icc (0 : ℝ) ℓ => |x.1 - y.1|)) ∧
  (∀ (ℓ₁ ℓ₂ ε : ℝ), 0 ≤ ℓ₁ → 0 ≤ ℓ₂ → 0 < ε → ℓ₁ < Real.pi - ε → ℓ₂ < Real.pi - ε →
    let dTwo : Sum (Set.Icc (0 : ℝ) ℓ₁) (Set.Icc (0 : ℝ) ℓ₂) →
               Sum (Set.Icc (0 : ℝ) ℓ₁) (Set.Icc (0 : ℝ) ℓ₂) → ℝ := fun p q =>
      match p, q with
      | .inl a, .inl b => |a.1 - b.1|
      | .inr a, .inr b => |a.1 - b.1|
      | _, _ => Real.pi
    IsDTrivial dTwo)

/-- **Remark 6.36** (`rem:otherdim`, `main.tex` l.1419–1421): subsets of a real Hilbert unit sphere (angle metric)
and spherical joins `Σ₁ * Σ₂` of D-trivial spaces are D-trivial. (With Lemma 6.33 this gives the suspensions
`S⁰ * S^1_L`, `L ≥ 2π`, of the Remark.) -/
def stmt_rem_otherdim : Prop :=
  (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (S : Set H),
    (∀ x ∈ S, ‖x‖ = 1) →
    IsDTrivial (fun x y : S => Real.arccos ⟪x.1, y.1⟫_ℝ)) ∧
  (∀ (S₁ S₂ : Type u) (d₁ : S₁ → S₁ → ℝ) (d₂ : S₂ → S₂ → ℝ),
    (∀ x, d₁ x x = 0) → (∀ x y, 0 ≤ d₁ x y) → (∀ x y, d₁ x y = d₁ y x) →
    (∀ x, d₂ x x = 0) → (∀ x y, 0 ≤ d₂ x y) → (∀ x y, d₂ x y = d₂ y x) →
    IsDTrivial d₁ → IsDTrivial d₂ → IsDTrivial (joinDist d₁ d₂))

/-- **Lemma 6.35** (`lem:Heps`, `main.tex` l.1403–1409), the steps of its proof that do not involve spaces of
directions: the `η`-tripod inequality passes to subsets, to rescalings, and to `ω`-limits of distances along bounded
sequences; and it forces `(H_ε)` on any space `(Λ, d)` whose Euclidean cone `C(Λ)` satisfies it, whenever
`cos²(ε/2) > 1 - η/4`. The embeddings of the cones over `S_b X`, `S_v(Σ^ω)` and its spaces of directions into
ultralimits of rescalings of `X` are not formalized. -/
def stmt_lem_Heps : Prop :=
  (∀ (X : Type u) [MetricSpace X] (η : ℝ), HasTripodIneq X η →
    (∀ (S : Set X), HasTripodIneq S η) ∧
    (∀ c : ℝ, 0 < c → ∀ a₁ a₂ a₃ p : X,
      (c * dist a₁ a₂) ^ 2 + (c * dist a₂ a₃) ^ 2 + (c * dist a₃ a₁) ^ 2 ≤
        (4 - η) * ((c * dist a₁ p) ^ 2 + (c * dist a₂ p) ^ 2 + (c * dist a₃ p) ^ 2))) ∧
  (∀ (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (ω : Ultrafilter ℕ) (η : ℝ),
    (∀ i, HasTripodIneq (X i) η) →
    ∀ (x : ∀ i, X i) (a₁ a₂ a₃ c : ∀ i, X i),
      (∃ C : ℝ, ∀ i, dist (a₁ i) (x i) ≤ C ∧ dist (a₂ i) (x i) ≤ C ∧
        dist (a₃ i) (x i) ≤ C ∧ dist (c i) (x i) ≤ C) →
      let limD : (∀ i, X i) → (∀ i, X i) → ℝ := fun u v => limUnder (ω : Filter ℕ) fun i => dist (u i) (v i)
      limD a₁ a₂ ^ 2 + limD a₂ a₃ ^ 2 + limD a₃ a₁ ^ 2 ≤
        (4 - η) * (limD a₁ c ^ 2 + limD a₂ c ^ 2 + limD a₃ c ^ 2)) ∧
  (∀ (Λ : Type u) (d : Λ → Λ → ℝ) (η ε : ℝ),
    (∀ x y, 0 ≤ d x y) → 0 < η → η ≤ 4 → 0 < ε → ε < Real.pi →
    1 - η / 4 < Real.cos (ε / 2) ^ 2 →
    (∀ a₁ a₂ a₃ c : NNReal × Λ,
      coneDist d a₁ a₂ ^ 2 + coneDist d a₂ a₃ ^ 2 + coneDist d a₃ a₁ ^ 2 ≤
        (4 - η) * (coneDist d a₁ c ^ 2 + coneDist d a₂ c ^ 2 + coneDist d a₃ c ^ 2)) →
    HasHeps d ε)

/-- **Theorem 6.29** (`thm:tripodfree`, `main.tex` l.1334–1341), relative to premises on spaces of directions:
the conclusions `δ(X) ≤ cos⁴(ε/2)` in (a) and `δ(X) ≤ (1 - η/4)²` in (b), with the Poincaré bounds of (8). The
paper's hypotheses `gdim X ≤ 3`, compactness of `S_b X`, `(H_ε)` on `S_v(S_b X)` and the bound on the number of
directions in (a), and the `η`-tripod inequality on `X` in (b), do not occur. Instead, for every `b : X` the
statement assumes interface data `T : TangentDirData b` whose distance is a metric, and:
(a) `(H_ε)` on `T`, and for every balanced `w` a maximizer `v` of `B_w` with polar data `P : PolarDirData` whose
space is D-trivial (in the paper: compactness of `S_b X`, Lemma 6.34 and the dimension bound);
(b) `(H_ε)` on `T` for every `ε` with `cos²(ε/2) > 1 - η/4` (in the paper: Lemma 6.35), and for every balanced `w`
and such `ε` an isometric extension of `T` (in the paper: an ultrapower of `S_b X`) with a maximizer of `B_w`
attaining `sup B_w` and D-trivial polar data (in the paper: Lemmas 6.35 and 6.34 and the dimension bound). -/
def stmt_thm_tripodfree : Prop :=
  (∀ (X : Type u) [MetricSpace X] (ε : ℝ), IsHadamard X → 0 < ε → ε < Real.pi →
    (∀ b : X, ∃ (T : TangentDirData b),
      (∀ x, T.dDir x x = 0) ∧ (∀ x y, T.dDir x y = T.dDir y x) ∧
      (∀ x y z, T.dDir x z ≤ T.dDir x y + T.dDir y z) ∧
      HasHeps T.dDir ε ∧
      ∀ w : FinProb T.Dir, IsBalanced T.dDir w →
        ∃ (v : T.Dir) (P : PolarDirData T.dDir v),
          (∀ x : T.Dir, balFn T.dDir w x ≤ balFn T.dDir w v) ∧ IsDTrivial P.dDir) →
    inDelta X ≤ Real.cos (ε / 2) ^ 4 ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsFinConnRegular G →
        gammaGraph G (fun x y : X => dist x y) ≤
          ENNReal.ofReal (2 / (1 - Real.cos (ε / 2) ^ 4)) * gammaH G) ∧
  (∀ (X : Type u) [MetricSpace X] (η : ℝ), IsHadamard X → 0 < η → η ≤ 4 →
    (∀ b : X, ∃ (T : TangentDirData b),
      (∀ x, T.dDir x x = 0) ∧ (∀ x y, T.dDir x y = T.dDir y x) ∧
      (∀ x y z, T.dDir x z ≤ T.dDir x y + T.dDir y z) ∧
      (∀ ε : ℝ, 0 < ε → ε < Real.pi → 1 - η / 4 < Real.cos (ε / 2) ^ 2 → HasHeps T.dDir ε) ∧
      ∀ w : FinProb T.Dir, IsBalanced T.dDir w →
        ∀ ε : ℝ, 0 < ε → ε < Real.pi → 1 - η / 4 < Real.cos (ε / 2) ^ 2 →
          ∃ (Sw : Type u) (dW : Sw → Sw → ℝ) (ι : T.Dir → Sw),
            (∀ x, dW x x = 0) ∧ (∀ x y, 0 ≤ dW x y) ∧ (∀ x y, dW x y = dW y x) ∧
            (∀ x y z, dW x z ≤ dW x y + dW y z) ∧
            (∀ x y, dW (ι x) (ι y) = T.dDir x y) ∧
            let w' : FinProb Sw := ⟨w.n, fun j => ι (w.pts j), w.wt, w.wt_nonneg, w.wt_sum⟩
            IsBalanced dW w' ∧
            ∃ (v : Sw) (P : PolarDirData dW v),
              (∀ x : Sw, balFn dW w' x ≤ balFn dW w' v) ∧
              balFn dW w' v = sSup (Set.range (balFn T.dDir w)) ∧
              IsDTrivial P.dDir) →
    inDelta X ≤ (1 - η / 4) ^ 2 ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsFinConnRegular G →
        gammaGraph G (fun x y : X => dist x y) ≤
          ENNReal.ofReal (2 / (1 - (1 - η / 4) ^ 2)) * gammaH G)

end P3Tripod
