import PaperIII.Defs.Flags
/-!
# The paper, statements of §4 (Vector buildings)

* Library facts of §4.1–4.2 used everywhere (library L2): two weighted flags have a
  common adapted frame (l.440), level points are weighted flags given by `−level + c` in every
  adapted frame (l.440), and `GL(V)` acts on `𝒱(V)` preserving `d_flag` (the elementary part of
  Prop 4.1, l.434).
* Lemma 4.2 (`lem:dist`), Corollary 4.3 (`cor:grass`), Proposition 4.4 (`prop:cocycle`),
  Lemma 4.5 (`lem:shift`).
-/

namespace PaperIII

open Module

universe u v w

/-- **Common adapted frame** (main.tex l.440: "Any two filtrations have a common adapted frame
[AB08 §§4.3, 6.5]"; l.434 "Any two points lie in a common apartment"). -/
def stmt_vb_commonFrame : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (x y : Filt k V), IsWFlag x → IsWFlag y →
    ∃ (b : Basis (Fin (finrank k V)) k V) (lam mu : Fin (finrank k V) → ℝ),
      x = flagOfFrame b lam ∧ y = flagOfFrame b mu

/-- **`GL(V)` acts isometrically by transport of frames** (the elementary part of Prop 4.1,
main.tex l.434). -/
def stmt_vb_glIsometric : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (g : V ≃ₗ[k] V) (x y : Filt k V), IsWFlag x → IsWFlag y →
    IsWFlag (x.map (g : V →ₗ[k] V)) ∧
      flagDist (x.map (g : V →ₗ[k] V)) (y.map (g : V →ₗ[k] V)) = flagDist x y

/-- **Level points** (main.tex l.440). For a filtration `F_0 ⊆ ⋯ ⊆ F_ℓ = V`, `x(F_•)` is a
weighted flag, and in every frame `b` adapted to `F_•` (with `level(b_i)` the least `a` with
`b_i ∈ F_a`) it is the class of `λ(b_i) = −level(b_i) + c` with `∑ λ = 0`. -/
def stmt_vb_levelPoint : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ℓ : ℕ) (F : ℕ → Submodule k V), Monotone F → F ℓ = ⊤ →
    IsWFlag (levelPoint F ℓ) ∧
    ∀ (ι : Type) [Fintype ι] (b : Basis ι k V) (lev : ι → ℕ),
      (∀ i, lev i ≤ ℓ) → (∀ a, F a = Submodule.span k (b '' {i | lev i ≤ a})) →
      levelPoint F ℓ = flagOfFrame b (fun i => -(lev i : ℝ) + levelConst F ℓ) ∧
        ∑ i, (-(lev i : ℝ) + levelConst F ℓ) = 0

/-- **Lemma 4.2(i)** (main.tex l.444), in the form "the restriction of `d_flag` to every
apartment is the Euclidean metric of `ℝ^M_0`": for frame functions `λ, μ` (sum `0`) on a common
frame `b`, `d(x,y)² = ∑_L (λ(L) − μ(L))²`. -/
def stmt_lem_dist_i : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ι : Type) [Fintype ι] (b : Basis ι k V) (lam mu : ι → ℝ),
    ∑ i, lam i = 0 → ∑ i, mu i = 0 →
    flagDistSq (flagOfFrame b lam) (flagOfFrame b mu) = ∑ i, (lam i - mu i) ^ 2

/-- **Lemma 4.2(i), jump form** (main.tex l.444). If `x, y` have jump subspaces
`F_1 ⊊ ⋯ ⊊ F_r = V`, `G_1 ⊊ ⋯ ⊊ G_{r'} = V` with jump values `λ_1 > ⋯ > λ_r`,
`μ_1 > ⋯ > μ_{r'}` (so `V_x^{≥s} = F_a` for `λ_{a+1} < s ≤ λ_a`), and `F_0 = G_0 = 0`, then
`d(x,y)² = ∑_{a,b} n_{ab} (λ_a − μ_b)²` with
`n_{ab} = dim(F_a∩G_b) − dim(F_{a−1}∩G_b) − dim(F_a∩G_{b−1}) + dim(F_{a−1}∩G_{b−1})`.
This identifies the definition of `flagDistSq` (indexed by jump values) with the paper's
formula (indexed by jump positions). -/
def stmt_lem_dist_i_jumps : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (r r' : ℕ) (F G : ℕ → Submodule k V) (lam mu : ℕ → ℝ),
    F 0 = ⊥ → G 0 = ⊥ → F r = ⊤ → G r' = ⊤ →
    (∀ a, a < r → F a < F (a + 1)) → (∀ b, b < r' → G b < G (b + 1)) →
    (∀ a, 1 ≤ a → a < r → lam (a + 1) < lam a) → (∀ b, 1 ≤ b → b < r' → mu (b + 1) < mu b) →
    flagDistSq
        (fun s => ⨆ a ∈ Finset.Icc 1 r, if s ≤ lam a then F a else ⊥)
        (fun s => ⨆ b ∈ Finset.Icc 1 r', if s ≤ mu b then G b else ⊥) =
      ∑ a ∈ Finset.Icc 1 r, ∑ b ∈ Finset.Icc 1 r',
        (((finrank k ↥(F a ⊓ G b) : ℤ) - finrank k ↥(F (a - 1) ⊓ G b) -
            finrank k ↥(F a ⊓ G (b - 1)) + finrank k ↥(F (a - 1) ⊓ G (b - 1)) : ℤ) : ℝ) *
          (lam a - mu b) ^ 2

/-- **Lemma 4.2(ii)** (main.tex l.445–449). For filtrations `F_•, G_•` of length `ℓ` with
`dim F_a = dim G_a = m_a`:
`d(x(F_•), x(G_•))² = 2 ∑_{a,b=0}^{ℓ−1} (m_{min(a,b)} − dim(F_a ∩ G_b))`, every summand `≥ 0`. -/
def stmt_lem_dist_ii : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ℓ : ℕ) (F G : ℕ → Submodule k V), Monotone F → Monotone G → F ℓ = ⊤ → G ℓ = ⊤ →
    (∀ a, finrank k (F a) = finrank k (G a)) →
    flagDistSq (levelPoint F ℓ) (levelPoint G ℓ) =
        2 * ∑ a ∈ Finset.range ℓ, ∑ b ∈ Finset.range ℓ,
          ((finrank k (F (min a b)) : ℝ) - finrank k ↥(F a ⊓ G b)) ∧
      ∀ a b, finrank k ↥(F a ⊓ G b) ≤ finrank k (F (min a b))

/-- **Corollary 4.3(i)** (main.tex l.463): `d(x_W, x_{W'})² = 2(j − dim(W ∩ W'))` for
`j`-dimensional `W, W'`. -/
def stmt_cor_grass_i : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (W W' : Submodule k V), finrank k W = finrank k W' →
    flagDistSq (grassPoint W) (grassPoint W') = 2 * ((finrank k W : ℝ) - finrank k ↥(W ⊓ W'))

/-- **Corollary 4.3(ii)** (main.tex l.464): for graphs `Γ_T ⊆ U ⊕ U'`,
`d(x_{Γ_T}, x_{Γ_{T'}})² = 2 rank(T − T')` in `𝒱(U ⊕ U')`. -/
def stmt_cor_grass_ii : Prop :=
  ∀ (k : Type u) [Field k] (U : Type v) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (U' : Type w) [AddCommGroup U'] [Module k U'] [FiniteDimensional k U'] (T T' : U →ₗ[k] U'),
    flagDistSq (grassPoint (LinearMap.graph T)) (grassPoint (LinearMap.graph T')) =
      2 * (finrank k (LinearMap.range (T - T')) : ℝ)

/-- **Corollary 4.3(iii)** (main.tex l.465): base change `x ↦ x ⊗ k'` is an isometric embedding
`𝒱(V) → 𝒱(V ⊗ k')`. -/
def stmt_cor_grass_iii : Prop :=
  ∀ (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k']
    (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (x y : Filt k V),
    IsWFlag x → IsWFlag y →
    IsWFlag (x.baseChange k') ∧ flagDist (x.baseChange k') (y.baseChange k') = flagDist x y

/-- **Corollary 4.3(iv)** (main.tex l.466): extending frame functions by `0` on a complementary
line is an isometric embedding (stated for any injective `ι : V → V'` and any line `L₀`
complementary to its image, which contains the paper's `k^M ⊆ k^{M+1}`). -/
def stmt_cor_grass_iv : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (V' : Type w) [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (ι : V →ₗ[k] V') (L₀ : Submodule k V'), Function.Injective ι →
    IsCompl (LinearMap.range ι) L₀ → finrank k L₀ = 1 →
    ∀ x y : Filt k V, IsWFlag x → IsWFlag y →
      IsWFlag (x.extendByLine ι L₀) ∧
        flagDist (x.extendByLine ι L₀) (y.extendByLine ι L₀) = flagDist x y

/-- **Corollary 4.3(v)** (main.tex l.467): the annihilator map `x ↦ x^⊥` is an isometry
`𝒱(V) → 𝒱(V^*)`, equivariant for the contragredient action `g ↦ (g⁻¹)^*`. -/
def stmt_cor_grass_v : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
    (∀ x y : Filt k V, IsWFlag x → IsWFlag y →
      IsWFlag x.perp ∧ flagDist x.perp y.perp = flagDist x y) ∧
    (∀ y' : Filt k (Dual k V), IsWFlag y' → ∃ y : Filt k V, IsWFlag y ∧ y.perp = y') ∧
    ∀ (g : V ≃ₗ[k] V) (x : Filt k V), IsWFlag x →
      (x.map (g : V →ₗ[k] V)).perp = x.perp.map ((g.symm : V →ₗ[k] V).dualMap)

/-- **Proposition 4.4** (cocycle principle, main.tex l.478–483). `Q` finite with symmetric
generating multiset `S`, representations `ρ₁, ρ₂` on `U, U'`, `g · T = ρ₂(g) T ρ₁(g)⁻¹`, and a
cocycle `c(gh) = c(g) + g · c(h)`. Then
`γ(Cay(Q,S), 𝒱(U ⊕ U')) ≥ 𝔼_g rank c(g) / 𝔼_{s ∈ S} rank c(s)`. -/
def stmt_prop_cocycle : Prop :=
  ∀ (k : Type) [Field k] (Q : Type) [Group Q] [Finite Q] (I : Type) [Finite I] [Nonempty I]
    (s : I → Q), IsSymmFamily s → Generates s →
    ∀ (U : Type) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (U' : Type) [AddCommGroup U'] [Module k U'] [FiniteDimensional k U']
      (ρ₁ : Representation k Q U) (ρ₂ : Representation k Q U') (c : Q → (U →ₗ[k] U')),
      (∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹))) →
      ENNReal.ofReal (avg (fun g : Q => (finrank k (LinearMap.range (c g)) : ℝ)) /
          avg (fun i : I => (finrank k (LinearMap.range (c (s i))) : ℝ))) ≤
        gammaCay s (VB.dist : VB k (U × U') → VB k (U × U') → ℝ)

/-- **Proposition 4.4, abelian case** (main.tex l.483): for an abelian group (written
additively) and trivial `ρ_i`, `c` can be any additive map `A → Hom(U,U')`. -/
def stmt_prop_cocycle_abelian : Prop :=
  ∀ (k : Type) [Field k] (A : Type) [AddCommGroup A] [Finite A] (I : Type) [Finite I] [Nonempty I]
    (s : I → A), (∃ σ : I ≃ I, ∀ i, s (σ i) = -s i) → AddSubgroup.closure (Set.range s) = ⊤ →
    ∀ (U : Type) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (U' : Type) [AddCommGroup U'] [Module k U'] [FiniteDimensional k U'] (c : A →+ (U →ₗ[k] U')),
      ENNReal.ofReal (avg (fun a : A => (finrank k (LinearMap.range (c a)) : ℝ)) /
          avg (fun i : I => (finrank k (LinearMap.range (c (s i))) : ℝ))) ≤
        gammaCayAdd s (VB.dist : VB k (U × U') → VB k (U × U') → ℝ)

/-- **Lemma 4.5** (bounded shifts, main.tex l.490–492). For a filtration `F_0 ⊆ ⋯ ⊆ F_ℓ = V`
with level point `x`, `F_a = V` for `a > ℓ`, and `g ∈ GL(V)` with `gF_a ⊆ F_{a+A}` and
`g⁻¹F_a ⊆ F_{a+A}` for all `a`: `d(x, gx)² ≤ A² dim V`. -/
def stmt_lem_shift : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ℓ A : ℕ) (F : ℕ → Submodule k V), Monotone F → (∀ a, ℓ ≤ a → F a = ⊤) →
    ∀ g : V ≃ₗ[k] V,
      (∀ a, (F a).map (g : V →ₗ[k] V) ≤ F (a + A) ∧ (F a).map (g.symm : V →ₗ[k] V) ≤ F (a + A)) →
      flagDistSq (levelPoint F ℓ) ((levelPoint F ℓ).map (g : V →ₗ[k] V)) ≤
        (A : ℝ) ^ 2 * finrank k V

end PaperIII
