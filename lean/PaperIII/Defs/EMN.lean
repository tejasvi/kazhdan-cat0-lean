import PaperIII.Defs.Geometry
/-!
# The paper: notions of §5 (questions of Eskenazis, Mendel and Naor)

* `FinMat F = M_fin(F)`: finitary matrices `ℕ × ℕ →₀ F` (`M_m(F)` sits in the upper left corner,
  main.tex l.517); `finRank` is the rank (of any large enough upper-left truncation);
  `rhoQ A B = √(2 rank(A − B))` is the metric `ϱ_q` of `E_q` (l.519).
* **Coarse embedding on average** (Def 5.1 = EMN25 Def 4.4, main.tex l.501–505), for a countable
  discrete metric space `(X, d_X)` such as `E_q`: the Borel σ-algebra is the power set (`⊤`) and
  the support of a measure is its set of atoms. Convention: the averaged inequality is required
  only for measures with finite `ω`-energy `∬ ω(d_X) dμ dμ` (when that energy is infinite, the
  paper's `σ(∬ω)` is undefined). Under this convention "embeds" is weakest, so "does not embed"
  (Theorem 5.3(c)) is strongest.
* **Metric graphs with geodesic edges** (main.tex l.597–601): vertex set `S` with the metric
  `d_K` on `S`, edges `E ⊆ S × S`; points are vertices or interior points of edges, at distance
  `t ∈ (0, ℓ_e)` from the first endpoint, `ℓ_e = d_K(a,b)`. The distance is given by the formula
  of l.597–601: `|t − t'|` on one edge, and (5.2) through endpoints otherwise.
-/

namespace PaperIII

open MeasureTheory Filter

open scoped ENNReal

section FinMat

/-- Finitary matrices over `F` (`M_fin(F) = ⋃_m M_m(F)`). -/
abbrev FinMat (F : Type*) [Zero F] := ℕ × ℕ →₀ F

/-- The rank of a finitary matrix: the rank of its upper-left `m × m` truncations for large `m`
(they increase with `m` and stabilise). -/
noncomputable def finRank {F : Type*} [Field F] (A : FinMat F) : ℕ :=
  ⨆ m : ℕ, (Matrix.of fun i j : Fin m => A ((i : ℕ), (j : ℕ))).rank

/-- `ϱ_q(A,B) = √(2 rank(A − B))` (main.tex l.519). -/
noncomputable def rhoQ {F : Type*} [Field F] (A B : FinMat F) : ℝ :=
  Real.sqrt (2 * (finRank (A - B) : ℝ))

end FinMat

section Average

/-- Definition 5.1 (EMN25 Def 4.4) for a countable discrete metric space `(X, dX)`. -/
def CoarselyEmbedsOnAverageDisc (X : Type*) (dX : X → X → ℝ) (Y : Type*) [PseudoMetricSpace Y] :
    Prop :=
  ∃ ω σ Ω : NNReal → NNReal, Monotone ω ∧ Monotone σ ∧ Monotone Ω ∧ ω 0 = 0 ∧ σ 0 = 0 ∧
    Tendsto ω atTop atTop ∧ Tendsto σ atTop atTop ∧ Tendsto Ω atTop atTop ∧
    ∀ μ : @Measure X ⊤, @IsProbabilityMeasure X ⊤ μ →
      ∃ f : X → Y,
        (∀ x y, μ {x} ≠ 0 → μ {y} ≠ 0 → dist (f x) (f y) ≤ Ω (Real.toNNReal (dX x y))) ∧
        ∀ E : NNReal,
          (@lintegral X ⊤ μ fun x => @lintegral X ⊤ μ fun y =>
              ((ω (Real.toNNReal (dX x y)) : NNReal) : ℝ≥0∞)) = (E : ℝ≥0∞) →
            ((σ E : NNReal) : ℝ≥0∞) ≤
              @lintegral X ⊤ μ fun x => @lintegral X ⊤ μ fun y => ENNReal.ofReal (dist (f x) (f y))

end Average

section MetricGraph

/-- Data of a metric graph: the metric `dS` (`= d_K` on vertices) and the edges. -/
structure MetricGraph (S : Type*) where
  dS : S → S → ℝ
  E : Set (S × S)

namespace MetricGraph

variable {S : Type*} (K : MetricGraph S)

/-- Length `ℓ_e = d_K(a,b)` of the edge `e = (a,b)`. -/
def len (e : K.E) : ℝ := K.dS e.1.1 e.1.2

/-- Points of the metric graph: vertices, and interior points of edges. -/
def Pt := S ⊕ (Σ e : K.E, Set.Ioo (0 : ℝ) (K.len e))

/-- Distance from a point of the edge `e` at position `t` to the vertex `v`, through the two
endpoints. -/
noncomputable def edgeVertDist (e : K.E) (t : ℝ) (v : S) : ℝ :=
  min (t + K.dS e.1.1 v) ((K.len e - t) + K.dS e.1.2 v)

open Classical in
/-- The distance `d_K` of the metric graph with geodesic edges (main.tex l.597–601). -/
noncomputable def dK : K.Pt → K.Pt → ℝ
  | Sum.inl a, Sum.inl b => K.dS a b
  | Sum.inl v, Sum.inr ⟨e, t⟩ => K.edgeVertDist e t v
  | Sum.inr ⟨e, t⟩, Sum.inl v => K.edgeVertDist e t v
  | Sum.inr ⟨e, t⟩, Sum.inr ⟨e', t'⟩ =>
      if e = e' then |(t : ℝ) - t'| else
        min (t + K.edgeVertDist e' t' e.1.1) ((K.len e - t) + K.edgeVertDist e' t' e.1.2)

/-- `K` is a metric graph with geodesic edges in the sense of main.tex l.597: `dS` is a metric
on `S`; edges join distinct vertices and are listed once; and `dS` is the path metric of the
graph with edge lengths `dS(a,b)` (every edge is a geodesic). -/
structure IsGeodesicEdges : Prop where
  dist_self : ∀ a, K.dS a a = 0
  eq_of_dist_eq_zero : ∀ a b, K.dS a b = 0 → a = b
  symm : ∀ a b, K.dS a b = K.dS b a
  triangle : ∀ a b c, K.dS a c ≤ K.dS a b + K.dS b c
  edge_ne : ∀ e ∈ K.E, e.1 ≠ e.2
  edge_once : ∀ a b, (a, b) ∈ K.E → (b, a) ∉ K.E
  path_metric : ∀ a b : S, ∀ ε > 0, ∃ (n : ℕ) (v : Fin (n + 1) → S), v 0 = a ∧ v (Fin.last n) = b ∧
    (∀ i : Fin n, (v i.castSucc, v i.succ) ∈ K.E ∨ (v i.succ, v i.castSucc) ∈ K.E) ∧
    ∑ i : Fin n, K.dS (v i.castSucc) (v i.succ) ≤ K.dS a b + ε

end MetricGraph

/-- The `ℓ₂`-product distance on `Y × ℓ₂(E)`. -/
noncomputable def l2ProdDist {Y : Type*} [PseudoMetricSpace Y] {E : Type*}
    (p q : Y × lp (fun _ : E => ℝ) 2) : ℝ :=
  Real.sqrt (dist p.1 q.1 ^ 2 + ‖p.2 - q.2‖ ^ 2)

end MetricGraph

end PaperIII
