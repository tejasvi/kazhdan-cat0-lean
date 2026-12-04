import PaperIII.Defs.Poincare
/-!
# The paper, library L2: weighted flags and the flag distance (main.tex §4, l.428–496)

**The paper's definition (l.431).** A frame `A` is a decomposition of `V` into `M = dim V` lines;
`λ : A → ℝ` with `∑ λ = 0` defines the decreasing filtration `V^{≥s} = ⊕_{λ(L) ≥ s} L`; two such
functions are equivalent if they define the same filtration; a weighted flag is an equivalence
class, and `𝒱(V)` is the set of weighted flags.

**Definitional choice.** A weighted flag is identified with the filtration it defines:
a function `x : ℝ → Submodule k V` (`x s` plays `V^{≥s}`) that is antitone, left-continuous,
equal to `⊤` for `s ≪ 0` and to `⊥` for `s ≫ 0`, and has trace zero:
`∑_s s · (dim V^{≥s} − dim V^{>s}) = 0` (this is `∑_{L ∈ A} λ(L) = 0`). Equivalent frame functions
define equal filtrations by definition of the equivalence, and over a field every such
filtration comes from a frame function (choose a basis adapted to the chain of subspaces), so
this is a bijection with the paper's `𝒱(V)`. Raw filtrations (`Filt k V`) carry no proof
obligations; `IsWFlag` is the predicate; `VB k V` is the subtype (the paper's `𝒱(V)`).

**Flag distance.** `d_flag` is *defined* by the distance formula of Lemma 4.2(i):
`d(x,y)² = ∑_{a,b} n_{ab} (λ_a − μ_b)²`, indexed here by the jump values themselves:
`n(s,t) = dim(V_x^{≥s} ∩ V_y^{≥t}) − dim(V_x^{>s} ∩ V_y^{≥t}) − dim(V_x^{≥s} ∩ V_y^{>t})
 + dim(V_x^{>s} ∩ V_y^{>t})`, which vanishes unless `s` is a jump value of `x` and `t` one of `y`
(for the jump subspaces `F_a = V^{≥λ_a}` one has `F_{a−1} = V^{>λ_a}`). That two flags have a
common adapted frame (l.440, [AB08 §§4.3, 6.5]) and that `d_flag` restricted to an apartment is
the Euclidean metric are *statements* (`stmt_vb_commonFrame`, `stmt_lem_dist_i`), not
definitions. That `d_flag` is a metric making `𝒱(V)` a Hadamard space is Prop 4.1 (hypothesis
`H_VB`).
-/

namespace PaperIII

open Module TensorProduct

universe u v w

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

variable (k V) in
/-- A raw real-indexed filtration of `V`; `x s` plays `V^{≥s}`. -/
abbrev Filt := ℝ → Submodule k V

namespace Filt

/-- `V^{>s} = ⋃_{t > s} V^{≥t}`. -/
def gt (x : Filt k V) (s : ℝ) : Submodule k V := ⨆ (t : ℝ) (_ : s < t), x t

/-- Multiplicity of the value `s`: `dim V^{≥s} − dim V^{>s}` (the number of lines `L` of an
adapted frame with `λ(L) = s`). -/
noncomputable def mult (x : Filt k V) (s : ℝ) : ℕ := finrank k (x s) - finrank k (x.gt s)

/-- `n(s,t)`, the number of lines of a common adapted frame with `x`-value `s` and `y`-value `t`
(inclusion–exclusion of intersection dimensions, Lemma 4.2(i)). -/
noncomputable def nmult (x y : Filt k V) (s t : ℝ) : ℤ :=
  (finrank k ↥(x s ⊓ y t) : ℤ) - finrank k ↥(x.gt s ⊓ y t) - finrank k ↥(x s ⊓ y.gt t) +
    finrank k ↥(x.gt s ⊓ y.gt t)

/-- Transport by a linear map: `(g x)^{≥s} = g(V^{≥s})`. For `g ∈ GL(V)` this is the action of
`GL(V)` by transport of frames (Prop 4.1). -/
def map {V' : Type w} [AddCommGroup V'] [Module k V'] (g : V →ₗ[k] V') (x : Filt k V) :
    Filt k V' := fun s => (x s).map g

end Filt

/-- `x` is a weighted flag (an element of the vector building `𝒱(V)`). -/
structure IsWFlag (x : Filt k V) : Prop where
  anti : Antitone x
  leftCont : ∀ s : ℝ, ∃ ε > 0, ∀ t : ℝ, s - ε < t → t ≤ s → x t = x s
  eventually_top : ∃ a : ℝ, ∀ s ≤ a, x s = ⊤
  eventually_bot : ∃ b : ℝ, ∀ s ≥ b, x s = ⊥
  trace_zero : ∑ᶠ s : ℝ, s * (x.mult s : ℝ) = 0

variable (k V) in
/-- The vector building `𝒱(V)`: the weighted flags of `V`. -/
def VB := {x : Filt k V // IsWFlag x}

/-- Squared flag distance, by the distance formula of Lemma 4.2(i). -/
noncomputable def flagDistSq (x y : Filt k V) : ℝ :=
  ∑ᶠ s : ℝ, ∑ᶠ t : ℝ, (x.nmult y s t : ℝ) * (s - t) ^ 2

/-- The flag distance `d_flag(x,y) = √(d_flag(x,y)²)`. -/
noncomputable def flagDist (x y : Filt k V) : ℝ := Real.sqrt (flagDistSq x y)

/-- The flag distance on `𝒱(V)`. -/
noncomputable def VB.dist (x y : VB k V) : ℝ := flagDist x.1 y.1

variable (k V) in
/-- The apex `o` of `𝒱(V)` (the class of `λ = 0`). -/
noncomputable def apex : Filt k V := fun s => if s ≤ 0 then ⊤ else ⊥

/-- `|x| = d(x, o)`. -/
noncomputable def flagNorm (x : Filt k V) : ℝ := flagDist x (apex k V)

/-- Cone scaling `t · x` (multiply all jump values by `t ≥ 0`); `0 · x = o`. -/
noncomputable def Filt.smulR (t : ℝ) (x : Filt k V) : Filt k V :=
  if t = 0 then apex k V else fun s => x (s / t)

/-- The point of the apartment of the frame `b` with frame function `λ`:
`V^{≥s} = span {b i : λ i ≥ s}`. -/
def flagOfFrame {ι : Type*} (b : Basis ι k V) (lam : ι → ℝ) : Filt k V :=
  fun s => Submodule.span k (b '' {i | s ≤ lam i})

/-- The centring constant of a level point: `c = (1/M) ∑_{a=0}^{ℓ} a (dim F_a − dim F_{a−1})`
(with `dim F_{−1} = 0`), so that `λ(L) = −level(L) + c` has `∑ λ = 0`. -/
noncomputable def levelConst (F : ℕ → Submodule k V) (ℓ : ℕ) : ℝ :=
  (∑ a ∈ Finset.range (ℓ + 1),
      (a : ℝ) * ((finrank k (F a) : ℝ) - if a = 0 then 0 else (finrank k (F (a - 1)) : ℝ))) /
    (finrank k V : ℝ)

/-- The level point `x(F_•)` of a filtration `F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_ℓ = V` (main.tex l.440): the
class of `λ(L) = −level(L) + c`, where `level(L)` is the least `a` with `L ⊆ F_a` in an adapted
frame. Hence `V^{≥s} = F_{min(ℓ, ⌊c − s⌋)}` if `s ≤ c` and `V^{≥s} = 0` otherwise. -/
noncomputable def levelPoint (F : ℕ → Submodule k V) (ℓ : ℕ) : Filt k V :=
  fun s => if levelConst F ℓ - s < 0 then ⊥ else F (min ℓ ⌊levelConst F ℓ - s⌋₊)

/-- The filtration `0 ⊆ W ⊆ V` (indices `0, 1, 2`). -/
def grassFilt (W : Submodule k V) : ℕ → Submodule k V :=
  fun a => if a = 0 then ⊥ else if a = 1 then W else ⊤

/-- The Grassmann point `x_W = x(0 ⊆ W ⊆ V)` (Cor 4.3(i)). -/
noncomputable def grassPoint (W : Submodule k V) : Filt k V := levelPoint (grassFilt W) 2

/-- The annihilator map `x ↦ x^⊥` of Cor 4.3(v): `(V^*)^{≥s} = (V^{>−s})^⊥`, so the jump
subspaces `F_a` go to `F_a^⊥` and the frame function changes sign (dual frame). -/
def Filt.perp (x : Filt k V) : Filt k (Dual k V) :=
  fun s => (x.gt (-s)).dualAnnihilator

/-- Base change `x ↦ x ⊗ k'` along a field extension (Cor 4.3(iii)). -/
noncomputable def Filt.baseChange (k' : Type*) [Field k'] [Algebra k k'] (x : Filt k V) :
    Filt k' (k' ⊗[k] V) := fun s => (x s).baseChange k'

/-- Extension of frame functions by the value `0` on a complementary line `L₀` (Cor 4.3(iv)):
`V'^{≥s} = ι(V^{≥s}) ⊕ (L₀ if s ≤ 0)`. -/
noncomputable def Filt.extendByLine {V' : Type w} [AddCommGroup V'] [Module k V'] (ι : V →ₗ[k] V')
    (L₀ : Submodule k V') (x : Filt k V) : Filt k V' :=
  fun s => (x s).map ι ⊔ (if s ≤ 0 then L₀ else ⊥)

/-- Direct sum `⊕_j y_j ∈ 𝒱(⊕_j V_j)` of points `y_j ∈ 𝒱(V_j)`, here for `V_j = V` and the
direct sum realised as `J → V` (Prop 6.24): `(⊕ y)^{≥s} = {v : ∀ j, v j ∈ y_j^{≥s}}`. -/
def Filt.pi {J : Type*} (y : J → Filt k V) : Filt k (J → V) :=
  fun s => Submodule.pi Set.univ fun j => y j s

/-- The increasing filtration `F_u = V^{≥ −u}` of Thm 6.27 (lines of level `≤ u`, level = minus
the frame value). -/
def Filt.incr (x : Filt k V) (u : ℝ) : Submodule k V := x (-u)

/-- `R_t(T) = ∫_ℝ rank(π_{u+t} ∘ T|_{F_u}) du` (main.tex l.1117), `π_v : V → V/F_v`. -/
noncomputable def updownR (x : Filt k V) (T : V →ₗ[k] V) (t : ℝ) : ℝ :=
  ∫ u : ℝ, (finrank k (LinearMap.range
    (((x.incr (u + t)).mkQ).comp (T.comp (x.incr u).subtype))) : ℝ)

/-- `U(T) = 2 ∫_0^∞ R_t(T) dt` (main.tex l.1117). -/
noncomputable def updownU (x : Filt k V) (T : V →ₗ[k] V) : ℝ :=
  2 * ∫ t in Set.Ioi (0 : ℝ), updownR x T t

/-- Radial distortion `D_rad(𝒱(V)) ≤ B` (IKN12 Def. 4.1, main.tex l.929): for every `ε > 0` a map
`ι` into a Hilbert space with `ι(t u) = t ι(u)` (`t ≥ 0`), `|ι(u)| = 1` for `|u| = 1`,
`Lip(ι) ≤ 1` and `d(x,y) ≤ (B + ε) ‖ι x − ι y‖`. -/
def RadialDistortionLE (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]
    (B : ℝ) : Prop :=
  ∀ ε > 0, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (ι : Filt k V → H),
    (∀ x : Filt k V, IsWFlag x → ∀ t : ℝ, 0 ≤ t → ι (x.smulR t) = t • ι x) ∧
    (∀ x : Filt k V, IsWFlag x → flagNorm x = 1 → ‖ι x‖ = 1) ∧
    (∀ x y : Filt k V, IsWFlag x → IsWFlag y → ‖ι x - ι y‖ ≤ flagDist x y) ∧
    (∀ x y : Filt k V, IsWFlag x → IsWFlag y → flagDist x y ≤ (B + ε) * ‖ι x - ι y‖)

/-- `V` is an `ε`-dimension expander for `(Q, S)` (main.tex l.962):
`∂_S W = dim(W + ∑_{s ∈ S} sW) − dim W ≥ ε dim W` whenever `1 ≤ dim W ≤ M/2`. -/
def IsDimExpander {Q : Type*} [Group Q] {I : Type*} (ρ : Representation k Q V) (s : I → Q)
    (ε : ℝ) : Prop :=
  ∀ W : Submodule k V, 1 ≤ finrank k W → 2 * finrank k W ≤ finrank k V →
    ε * (finrank k W : ℝ) ≤ (finrank k ↥(W ⊔ ⨆ i, W.map (ρ (s i))) : ℝ) - finrank k W

end PaperIII
