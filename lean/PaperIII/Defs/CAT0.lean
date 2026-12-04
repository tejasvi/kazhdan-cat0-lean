import PaperIII.Defs.Poincare
/-!
# The paper, optional library B+ (draft): barycentres, Euclidean cones, tangent cones

Definitions for the B+ statements (`Statements/SecBplus.lean`): main.tex §2 "Barycentres and
tangent cones" (l.224–247) and §5.4 (l.663–666). Nothing is proved here.

Definitional choices (see `lean/STATEMENTS.md`, section "B+ (draft)").
* **Barycentre** (l.226). `IsBarycentre z β`: `β` minimises `y ↦ 𝔼_v d(y, z v)²`. This is the
  barycentre of the uniform measure on the finite family `z : V → X`, i.e. of the finitely
  supported probability measure `z_#(unif_V)`. The B+ statements only use such measures. In a
  Hadamard space the minimiser exists and is unique (l.226; auxiliary statement `stmt_bary`). Here
  it is a predicate, not a function, so no choice is involved.
* **Euclidean cones** (BH I.5.6; l.666). Points are representatives `(r, ξ) ∈ ℝ≥0 × Y`. All
  `(0, ξ)` represent the apex. `coneDistFn dY` is the cone distance over a base whose "angle" is
  an arbitrary function `dY`:
  `d((r,ξ),(s,η))² = r² + s² − 2rs cos(min(dY ξ η, π)) = (r−s)² + 4rs sin²(θ/2)`.
  For a metric space `Y` and `dY = dist` this is `coneDist` of `Defs/Geometry` (proved by `rfl`
  in `SanityBplus`). Distance-based statements (Poincaré constants, Lipschitz bounds) take the
  same values on representatives as on the metric quotient, so no quotient is formed.
  `conePow a` is the radial power map `P_a(r,ξ) = (r^a, ξ)` (l.666). It is used only for `a > 0`,
  where `0^a = 0`, so it respects the apex.
* **Alexandrov angle** (BH I.1.12). This is the upper angle
  `∠_b(x,y) = limsup_{s,t→0⁺} ∠̄_b(c_x(s), c_y(t))`. Here `c_x(s) = geodPt b x s` is the point of
  the geodesic `[b,x]` at distance `s` from `b`, and `∠̄` is the Euclidean comparison angle
  `compAngle`. `geodPt` is chosen by `Classical.epsilon` among the points `z` with `d(b,z) = s` and
  `d(z,x) = d(b,x) − s`. In a CAT(0) space (uniquely geodesic, `Proofs/Sec3/Geodesic.lean`,
  `geodesic_unique`) for `0 ≤ s ≤ d(b,x)` there is exactly one such point, and it lies on `[b,x]`.
  The filter only sees `0 < s < d(b,x)`.
* **Space of directions** `S_bX` (l.236, BH II.3.18). Directions are represented by points
  `x ≠ b`: in a CAT(0) space every nontrivial geodesic issuing from `b` is an initial segment of
  `[b,x]` for its endpoint `x`, which determines it. Two directions are equal iff their angle
  is `0`. `S_bX` is the completion of `(Dir b, ∠_b)`. It is realised by its Cauchy sequences
  (`DirSpace b`) with `dirDist ξ η = lim_n ∠_b(ξ_n, η_n)`. Again no quotient is formed.
* **Tangent cone** `T_bX = C(S_bX)` (l.236). `TanCone b = ℝ≥0 × DirSpace b` with
  `tanDist b = coneDistFn (dirDist b)`. The norm `|v|`, i.e. the distance to the apex, is `r` for
  `v = (r, ξ)`.
* **Poincaré constants** `γ_q(G, X)` for real `q > 0`: the existing `gammaArcP q (graphArc G) d`
  (`Defs/Poincare`). A finite connected regular graph is a `SimpleGraph` with `IsFinConnRegular`.
  Its uniform edge is its uniform dart. The constant `γ = γ_2` is `gammaGraph`, and `γ_H(G)` is
  `gammaHArc (graphArc G)`.

Junk values. Each `limsup` is of a function with values in `[0, π]` along a `NeBot` filter, so it
is a genuine limsup. `dirDist` is a genuine limit on Cauchy sequences, because Alexandrov angles
satisfy the triangle inequality (BH I.1.14). Divisions by `s t` in `compAngle` happen only at
`s, t > 0`. The radicand of `coneDistFn` is `≥ (r − s)² ≥ 0`.
-/

namespace PaperIII

open Filter Topology

universe u

section Barycentre

variable {X : Type u} [MetricSpace X] {V : Type*}

/-- `β` is a barycentre of the finite family `z : V → X`, i.e. of the finitely supported probability
measure `z_#(unif_V)`: `β` minimises `y ↦ 𝔼_v d(y, z v)²` (main.tex l.226: "the minimiser of
`z ↦ ∫ d(z,y)² dμ(y)`"). -/
def IsBarycentre (z : V → X) (β : X) : Prop :=
  ∀ y : X, avg (fun v => dist β (z v) ^ 2) ≤ avg (fun v => dist y (z v) ^ 2)

end Barycentre

section Cone

variable {Y : Type*}

/-- The Euclidean cone distance (BH I.5.6) over a base `Y` with "angle" function `dY`, on
representatives `(r, ξ) ∈ ℝ≥0 × Y`: `d((r,ξ),(s,η))² = r² + s² − 2rs cos(min(dY ξ η, π))`.
For `dY = dist` on a metric space this is `coneDist`. -/
noncomputable def coneDistFn (dY : Y → Y → ℝ) (p q : NNReal × Y) : ℝ :=
  Real.sqrt ((p.1 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2 -
    2 * (p.1 : ℝ) * (q.1 : ℝ) * Real.cos (min (dY p.2 q.2) Real.pi))

/-- The radial power map `P_a(r, ξ) = (r^a, ξ)` of a Euclidean cone (main.tex l.666), used for
`a > 0`. -/
noncomputable def conePow (a : ℝ) (p : NNReal × Y) : NNReal × Y := (p.1 ^ a, p.2)

end Cone

section TangentCone

variable {X : Type u} [MetricSpace X]

/-- The Euclidean comparison angle at the vertex with adjacent sides `s, t` and opposite side `c`
(law of cosines): `arccos((s² + t² − c²)/(2st))`. -/
noncomputable def compAngle (s t c : ℝ) : ℝ :=
  Real.arccos ((s ^ 2 + t ^ 2 - c ^ 2) / (2 * s * t))

/-- A point at distance `s` from `b` on a geodesic from `b` to `x`: some `z` with `d(b,z) = s`
and `d(z,x) = d(b,x) − s`. In a CAT(0) space with `0 ≤ s ≤ d(b,x)`, `z` exists, is unique and
is the point `c_x(s)` of the geodesic `[b,x]`. Otherwise the value is junk. -/
noncomputable def geodPt (b x : X) (s : ℝ) : X :=
  haveI : Nonempty X := ⟨b⟩
  Classical.epsilon fun z : X => dist b z = s ∧ dist z x = dist b x - s

/-- The Alexandrov (upper) angle at `b` between the geodesics `[b,x]` and `[b,y]` (BH I.1.12):
`∠_b(x,y) = limsup_{s,t → 0⁺} ∠̄_b(c_x(s), c_y(t))`. -/
noncomputable def alexAngle (b x y : X) : ℝ :=
  limsup (fun st : ℝ × ℝ => compAngle st.1 st.2 (dist (geodPt b x st.1) (geodPt b y st.2)))
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))

/-- Directions at `b`: a point `x ≠ b` stands for the direction `[x]_b` of the geodesic `[b,x]`. -/
abbrev Dir (b : X) : Type u := {x : X // x ≠ b}

/-- The space of directions `S_bX` (main.tex l.236, BH II.3.18): the completion of the directions
at `b` with the Alexandrov angle metric. It is realised by Cauchy sequences of directions. -/
abbrev DirSpace (b : X) : Type u :=
  {ξ : ℕ → Dir b // ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, alexAngle b (ξ m).1 (ξ n).1 < ε}

/-- The angle metric of `S_bX` on Cauchy sequences: `∠(ξ, η) = lim_n ∠_b(ξ_n, η_n)`. -/
noncomputable def dirDist (b : X) (ξ η : DirSpace b) : ℝ :=
  limUnder atTop fun n => alexAngle b (ξ.1 n).1 (η.1 n).1

/-- The tangent cone `T_bX`, the Euclidean cone over `S_bX` (main.tex l.236), on representatives
`(r, ξ)`. The norm `|v|` (distance to the apex) of `v = (r, ξ)` is `r`. -/
abbrev TanCone (b : X) : Type u := NNReal × DirSpace b

/-- The metric of `T_bX`: the cone distance over `(S_bX, ∠)`. -/
noncomputable def tanDist (b : X) (v w : TanCone b) : ℝ := coneDistFn (dirDist b) v w

end TangentCone

end PaperIII
