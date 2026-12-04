import PaperIII.Defs.CAT0
import PaperIII.Hypotheses.VB
/-!
# The paper, statements of the optional B+ items (DRAFT, phase 1: statements only)

Lemma 2.2 (`lem:IN`), Theorem 5.13 (`thm:F`), Lemmas 5.14–5.16 (`lem:cones`,
`lem:tangentcone`, `lem:centring`) and Theorem 6.16(b) (`thm:bridge`(b), relative to the named
hypothesis VB = Prop 4.1). There are also two auxiliary facts from §2 that the proofs need and
that pin down the new definitions of `Defs/CAT0.lean`: barycentres (l.225–232) and the tangent
limit (2.4) (l.234–238).

Conventions (see `Defs/CAT0.lean` and `lean/STATEMENTS.md`, "B+ (draft)"):
* A finite connected regular graph `G = (V, E)` is a `SimpleGraph` on a finite type `V` with
  `IsFinConnRegular G`. Edge averages are over darts (`graphArc G`).
* `γ_q(G, X)` is `gammaArcP q (graphArc G) d`, `γ(G, X)` is `gammaGraph G d`, and `γ_H(G)` is
  `gammaHArc (graphArc G)`, all in `ℝ≥0∞`.
* The tangent cone `T_bX` is `TanCone b` with the metric `tanDist b` (on representatives). The
  norm of `v = (r, ξ)` is `r`.
* Empty spaces. Where a statement mentions no point of `X`, an empty `X` makes both sides `0`.
  Points `b ∈ X` and families `z : V → X` with `V` nonempty make `X` nonempty where it matters.
-/

namespace PaperIII

open Module Filter Topology

open scoped ENNReal

universe u w

/-- **Lemma 2.2** (`lem:IN`, the Izeki–Nayatani principle; main.tex l.249–251).
"Let `X` be a Hadamard space and `K ≥ 1`. Suppose that for every `b ∈ X` there is a map
`ι_b : T_bX → H_b` into a Hilbert space with `|ι_b(v)| = |v|`, `Lip(ι_b) ≤ 1` and
`|ι_b(v) − ι_b(w)| ≥ K⁻¹ d(v,w)`. Then `γ(G,X) ≤ 2K²γ_H(G)` for every finite connected regular
graph `G`."
The Hilbert spaces `H_b` may lie in any universe `w`. -/
def stmt_lem_IN : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsHadamard X → ∀ K : ℝ, 1 ≤ K →
    (∀ b : X, ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (ι : TanCone b → H),
        (∀ v, ‖ι v‖ = (v.1 : ℝ)) ∧
        (∀ v v', ‖ι v - ι v'‖ ≤ tanDist b v v') ∧
        (∀ v v', K⁻¹ * tanDist b v v' ≤ ‖ι v - ι v'‖)) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsFinConnRegular G →
      gammaGraph G (fun x y : X => dist x y) ≤
        ENNReal.ofReal (2 * K ^ 2) * gammaHArc (graphArc G)

/-- **Theorem 5.13** (`thm:F`, extrapolation for every CAT(0) space; main.tex l.656–661).
"Let `X` be a CAT(0) space and `G` a finite connected regular graph.
(i) If `0 < q ≤ p < ∞` and `p ≥ 1`, then `γ_p(G,X) ≤ [2^{p+1} 5^{p/2} (p/q)^q γ_q(G,X)]^{p/q}`.
(ii) If `1 ≤ p ≤ q < ∞`, then `γ_p(G,X) ≤ 5^{q/2} 2^q (q/p)^q 2^{q/p−1} γ_q(G,X)`."
`X` is not assumed complete, as in the paper (the proof passes to the completion, l.666). The
power in (i) is `ℝ≥0∞`-valued `rpow` with exponent `p/q ≥ 1`. -/
def stmt_thm_F : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsFinConnRegular G →
      (∀ p q : ℝ, 0 < q → q ≤ p → 1 ≤ p →
        gammaArcP p (graphArc G) (fun x y : X => dist x y) ≤
          (ENNReal.ofReal (2 ^ (p + 1) * 5 ^ (p / 2) * (p / q) ^ q) *
            gammaArcP q (graphArc G) (fun x y : X => dist x y)) ^ (p / q)) ∧
      ∀ p q : ℝ, 1 ≤ p → p ≤ q →
        gammaArcP p (graphArc G) (fun x y : X => dist x y) ≤
          ENNReal.ofReal (5 ^ (q / 2) * 2 ^ q * (q / p) ^ q * 2 ^ (q / p - 1)) *
            gammaArcP q (graphArc G) (fun x y : X => dist x y)

/-- **Lemma 5.14** (`lem:cones`, power maps on Euclidean cones; main.tex l.668–673, with the
setting of l.666: "`P_a(r,ξ) = (r^a,ξ)` ... on the cone,
`d((r,ξ),(s,η))² = (r−s)² + 4rs sin²(θ/2)` with `θ = min(∠(ξ,η),π)`").
"Let `T` be a Euclidean cone, `y = (r,ξ)`, `y' = (s,η)` and `M = max(r,s)`.
(i) For `0 < a ≤ 1`, `d(P_a y, P_a y') ≤ √(1+4^{1−a}) d(y,y')^a ≤ √5 d(y,y')^a`.
(ii) For `β ≥ 1`, `d(P_β y, P_β y') ≤ β M^{β−1} d(y,y')`."
The base `Y` carries an arbitrary function `dY` in place of the angle metric. The proof uses only
`θ = min(dY ξ η, π)`. This covers every metric space (`coneDistFn dist = coneDist`) and the
tangent cones `T_bX = C(S_bX)` (`dY = dirDist b`). -/
def stmt_lem_cones : Prop :=
  ∀ (Y : Type u) (dY : Y → Y → ℝ) (y y' : NNReal × Y),
    (∀ a : ℝ, 0 < a → a ≤ 1 →
      coneDistFn dY (conePow a y) (conePow a y') ≤
          Real.sqrt (1 + 4 ^ (1 - a)) * coneDistFn dY y y' ^ a ∧
        Real.sqrt (1 + 4 ^ (1 - a)) * coneDistFn dY y y' ^ a ≤
          Real.sqrt 5 * coneDistFn dY y y' ^ a) ∧
    ∀ β : ℝ, 1 ≤ β →
      coneDistFn dY (conePow β y) (conePow β y') ≤
        β * (max (y.1 : ℝ) (y'.1 : ℝ)) ^ (β - 1) * coneDistFn dY y y'

/-- **Lemma 5.15** (`lem:tangentcone`; main.tex l.680–682). "For every `b ∈ X` and `q > 0`,
`γ_q(G,T_bX) ≤ γ_q(G,X)`." The setting is that of Theorem 5.13 after the reduction of l.666 ("we
may and do assume that `X` is complete"): `X` is a Hadamard space and `G` a finite connected
regular graph. -/
def stmt_lem_tangentcone : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsHadamard X → ∀ (b : X) (q : ℝ), 0 < q →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsFinConnRegular G →
      gammaArcP q (graphArc G) (tanDist b) ≤ gammaArcP q (graphArc G) (fun x y : X => dist x y)

/-- **Lemma 5.16** (`lem:centring`; main.tex l.690–692). "Let `Z` be a Hadamard space, `z_v ∈ Z`
for `v ∈ V` with barycentre `β`, and `p ≥ 1`. Then `𝔼_v d(z_v,β)^p ≤ 𝔼_{u,v} d(z_u,z_v)^p`."
`V` is a finite nonempty index set, and `β` is the barycentre of the uniform measure on the family. -/
def stmt_lem_centring : Prop :=
  ∀ (Z : Type u) [MetricSpace Z], IsHadamard Z →
    ∀ (V : Type) [Finite V] [Nonempty V] (z : V → Z) (β : Z), IsBarycentre z β →
      ∀ p : ℝ, 1 ≤ p →
        avg (fun v => dist (z v) β ^ p) ≤ avg (fun uv : V × V => dist (z uv.1) (z uv.2) ^ p)

/-- **Theorem 6.16(b) relative to VB** (`thm:bridge`(b); main.tex l.975, with the setting of
l.962). Setting (l.962): "Let `Q` be a finite group with symmetric generating set `S`, and `V` a
`k[Q]`-module of dimension `M ≥ 2` over a field `k`. For a subspace `W` put
`∂_S W = dim(W + ∑_{s∈S} sW) − dim W` ... Let `R(x)` be the orbit ratio of
Lemma 2.1(i) for `x ∈ 𝒱(V)`." Statement (l.975): "If `V` is irreducible, `1 ≤ dim W ≤ M/2` and
`∂_S W ≤ ε dim W`, then `R(x_W) ≥ 1/(2ε)`."
The proof (l.980) uses that `𝒱(V)` is a Hadamard space (Prop 4.1 = `H_VB`): the barycentre of an
orbit is a fixed point, and (2.3) applies. Encoding as in `stmt_thm_bridge_a`. "Irreducible" is
Mathlib's `Representation.IsIrreducible`. No sign condition on `ε` is imposed, as in the paper:
for `ε ≤ 0` the hypotheses force `sW ⊆ W` for all `s ∈ S`, which irreducibility excludes. -/
def stmt_thm_bridge_b_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (k : Type) [Field k] (Q : Type) [Group Q] [Finite Q] (I : Type) [Finite I] [Nonempty I]
    (s : I → Q), IsSymmFamily s → Generates s →
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k Q V), 2 ≤ finrank k V → ρ.IsIrreducible →
      ∀ (W : Submodule k V) (ε : ℝ), 1 ≤ finrank k W → 2 * finrank k W ≤ finrank k V →
        (finrank k ↥(W ⊔ ⨆ i, W.map (ρ (s i))) : ℝ) - finrank k W ≤ ε * finrank k W →
        1 / (2 * ε) ≤ orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W)

/-! ### Auxiliary facts of §2 (to be proved; not numbered items) -/

/-- **Barycentres** (main.tex l.225–229), auxiliary fact to be proved, for the uniform measure on
a finite family. "Let `X` be a Hadamard space. Every finitely supported probability measure `μ`
on `X` has a unique barycentre `b(μ)`, the minimiser of `z ↦ ∫ d(z,y)² dμ(y)`, and the
variance inequality `∫ d(z,y)² dμ(y) ≥ d(z,b(μ))² + ∫ d(b(μ),y)² dμ(y)` (`z ∈ X`) holds [...].
The barycentre is 1-Lipschitz for the Wasserstein-1 distance [...]. In particular
`d(z,b(μ)) ≤ ∫ d(z,y) dμ(y)` for every `z`." The Wasserstein-1 statement for two general
measures is not included, only its stated consequence. -/
def stmt_bary : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsHadamard X →
    ∀ (V : Type) [Finite V] [Nonempty V] (z : V → X),
      (∃! β : X, IsBarycentre z β) ∧
      ∀ β : X, IsBarycentre z β → ∀ y : X,
        dist y β ^ 2 + avg (fun v => dist β (z v) ^ 2) ≤ avg (fun v => dist y (z v) ^ 2) ∧
        dist y β ≤ avg (fun v => dist y (z v))

/-- **The tangent limit (2.4)** (main.tex l.234–238), auxiliary fact to be proved. For `x, y ≠ b`
in a Hadamard space: `∠_b(x,x) = 0`, so the constant sequence `[x]_b` is a point of `S_bX` and
`Log_b x = (d(b,x), [x]_b)` lies in `T_bX`. Moreover
`d_{T_bX}(Log_b x, Log_b y) = lim_{λ→0} λ⁻¹ d(λ[b,x], λ[b,y]) ≤ d(x,y)`, where "`λ[b,x]` [is]
the point of `[b,x]` at distance `λ d(b,x)` from `b`". The cone distance of the two `Log`s is
written over the uncompleted directions, `coneDistFn (alexAngle b)`. On constant sequences it
agrees with `tanDist b`, because then `dirDist` is the limit of a constant sequence. -/
def stmt_tangent_limit : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsHadamard X → ∀ b x y : X, x ≠ b → y ≠ b →
    alexAngle b x x = 0 ∧
    Tendsto (fun lam : ℝ => lam⁻¹ * dist (geodPt b x (lam * dist b x)) (geodPt b y (lam * dist b y)))
      (𝓝[>] 0)
      (𝓝 (coneDistFn (alexAngle b) (⟨dist b x, dist_nonneg⟩, x) (⟨dist b y, dist_nonneg⟩, y))) ∧
    coneDistFn (alexAngle b) (⟨dist b x, dist_nonneg⟩, x) (⟨dist b y, dist_nonneg⟩, y) ≤ dist x y

/-! ### Additions after the B+ faithfulness audit (the statement audit of the B+ items §7, R1–R3) -/

/-- **First variation at a barycentre** (main.tex l.240–244, via BH Cor. II.3.6), auxiliary fact
to be proved. If `β` is the barycentre of the uniform measure on `z : V → X` and `x ≠ β`, then
`∑_v d(β, z_v) cos ∠_β(x, z_v) ≤ 0` (terms with `z_v = β` vanish). With the cone formula this
gives the two inequalities the proofs of `lem:IN` and `thm:F` take from "the apex is the
barycentre of `(Log_β)_# μ`": `𝔼_{u,v} d_T(Fu,Fv)² ≥ 2 𝔼_v |Fv|²` and `𝔼_v d_T(Fu,Fv) ≥ |Fu|`
for `F = Log_β ∘ z`, without making `T_βX` a metric space. -/
def stmt_bary_first_variation : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsHadamard X →
    ∀ (V : Type) [Finite V] [Nonempty V] (z : V → X) (β : X), IsBarycentre z β →
      ∀ x : X, x ≠ β → ∑ᶠ v, dist β (z v) * Real.cos (alexAngle β x (z v)) ≤ 0

/-- **Completion** (main.tex l.666, "[BH, Chapter II.3]"), auxiliary fact to be proved: the
completion of a CAT(0) space is a Hadamard space. -/
def stmt_completion_CAT0 : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsCAT0 X → IsHadamard (UniformSpace.Completion X)

/-- **Lemma 2.2 for arbitrary finite arc families** (e.g. `cayArc s`, as used in §6); implies
`stmt_lem_IN` (the instance `arc = graphArc G`). The paper's proof uses neither regularity nor
connectivity; for an empty or disconnected family `γ_H = ⊤`. -/
def stmt_lem_IN_arc : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsHadamard X → ∀ K : ℝ, 1 ≤ K →
    (∀ b : X, ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (ι : TanCone b → H),
        (∀ v, ‖ι v‖ = (v.1 : ℝ)) ∧
        (∀ v v', ‖ι v - ι v'‖ ≤ tanDist b v v') ∧
        (∀ v v', K⁻¹ * tanDist b v v' ≤ ‖ι v - ι v'‖)) →
    ∀ (V J : Type) [Finite V] [Finite J] (arc : J → V × V),
      gammaArc arc (fun x y : X => dist x y) ≤ ENNReal.ofReal (2 * K ^ 2) * gammaHArc arc

end PaperIII
