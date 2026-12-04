import PaperIII.Statements.Sec5
import PaperIII.Defs.Groups
/-!
# The paper, statements of §6, part 2

Theorem 6.11(b), Proposition 6.12, Theorem 6.14(i), Theorem 6.16(a), Theorem 6.19, Lemma 6.20,
the bound part of Corollary 6.21, the first assertion of Corollary 6.23, Proposition 6.24, Lemmas 6.25–6.26,
Theorem 6.27 and Corollary 6.28.
-/

namespace PaperIII

open Module

open scoped ENNReal

universe u

/-- **Theorem 6.11(b)** (main.tex l.891–894). `k` of characteristic `p > 0`, `m ≥ 2`:
`γ_H(H_m) < p/(p−1) ≤ 2` for the bilinear forms graph `H_m = Cay(M_m(F_p), R_1)`,
`γ(H_m, 𝒱(k^{2m})) > m − 1`, and the graphs `G_f` of Cor 6.2 satisfy
`γ(G_f, 𝒱(k^{nD})) ≥ (n/3)D(D+1) − 2(D−1)`. -/
def stmt_thm_dichotomy_b : Prop :=
  ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (m : ℕ), 2 ≤ m →
    gammaHCayAdd (fun R : RankOne (ZMod p) m => R.1) < ENNReal.ofReal ((p : ℝ) / ((p : ℝ) - 1)) ∧
    (p : ℝ) / ((p : ℝ) - 1) ≤ 2 ∧
    (((m : ℝ) - 1 : ℝ) : EReal) <
      ((gammaCayAdd (fun R : RankOne (ZMod p) m => R.1)
          (VB.dist : VB k (Fin (2 * m) → k) → VB k (Fin (2 * m) → k) → ℝ) : ℝ≥0∞) : EReal) ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ f : Polynomial (ZMod p), Irreducible f → 2 ≤ f.natDegree →
      ENNReal.ofReal ((n : ℝ) / 3 * f.natDegree * (f.natDegree + 1) - 2 * ((f.natDegree : ℝ) - 1)) ≤
        gammaCay (ffGens p n f)
          (VB.dist : VB k (Fin (n * f.natDegree) → k) → VB k (Fin (n * f.natDegree) → k) → ℝ)

/-- **Proposition 6.12** (main.tex l.906–908). `T = C(Y)` a Euclidean cone (points represented by
`(t, u) ∈ [0,∞) × Y`), `Φ : T → H` positively homogeneous with
`a|x−y| ≤ |Φx − Φy| ≤ b|x−y|`. Then there is `ι : T → H ⊕ ℝ` with `|ι(v)| = |v|`,
`Lip(ι) ≤ 1` and `|ι(v) − ι(w)| ≥ (a/2b)² |v − w|`. -/
def stmt_prop_pinch : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : NNReal × Y → H) (a b : ℝ), 0 ≤ a →
    (∀ (t : NNReal) (v : NNReal × Y), Φ (t * v.1, v.2) = (t : ℝ) • Φ v) →
    (∀ v w, a * coneDist v w ≤ ‖Φ v - Φ w‖ ∧ ‖Φ v - Φ w‖ ≤ b * coneDist v w) →
    ∃ ι : NNReal × Y → WithLp 2 (H × ℝ),
      (∀ v, ‖ι v‖ = (v.1 : ℝ)) ∧ (∀ v w, ‖ι v - ι w‖ ≤ coneDist v w) ∧
      ∀ v w, (a / (2 * b)) ^ 2 * coneDist v w ≤ ‖ι v - ι w‖

/-- **Theorem 6.14(i)** (main.tex l.933). For every field `k` and `n ≥ 2`,
`c₂(𝒱(kⁿ)) ≤ 2cos(π/2n) √(n(n−1)/2) < √2 n` and `D_rad(𝒱(kⁿ)) ≤ 2n`. -/
def stmt_thm_distortion_i : Prop :=
  ∀ (k : Type) [Field k] (n : ℕ), 2 ≤ n →
    EuclDistortionLE {x : Filt k (Fin n → k) | IsWFlag x} flagDist
        (2 * Real.cos (Real.pi / (2 * n)) * Real.sqrt ((n : ℝ) * (n - 1) / 2)) ∧
      2 * Real.cos (Real.pi / (2 * n)) * Real.sqrt ((n : ℝ) * (n - 1) / 2) < Real.sqrt 2 * n ∧
      RadialDistortionLE k (Fin n → k) (2 * n)

/-- **Theorem 6.16(a)** (main.tex l.974). `Q` finite with symmetric generating multiset `S`,
`V` a `k[Q]`-module of dimension `M ≥ 2`. If `V` and `V*` are `ε`-dimension expanders,
`0 < ε ≤ 1`, then `R(x_W) ≤ |S|/ε` for every subspace `0 ≠ W ≠ V`, and `R(x) ≤ 288|S|/ε²` for
every `x ∈ 𝒱(V) ∖ {o}` (`R` the orbit ratio). -/
def stmt_thm_bridge_a : Prop :=
  ∀ (k : Type) [Field k] (Q : Type) [Group Q] [Finite Q] (I : Type) [Finite I] [Nonempty I]
    (s : I → Q), IsSymmFamily s → Generates s →
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k Q V), 2 ≤ finrank k V →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → IsDimExpander ρ s ε → IsDimExpander ρ.dual s ε →
        (∀ W : Submodule k V, W ≠ ⊥ → W ≠ ⊤ →
          orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W) ≤ (Nat.card I : ℝ) / ε) ∧
        ∀ x : Filt k V, IsWFlag x → x ≠ apex k V →
          orbitRatio s (fun g x => x.map (ρ g)) flagDist x ≤ 288 * (Nat.card I : ℝ) / ε ^ 2

open Classical in
/-- **Theorem 6.19** (Krylov weighted flags, main.tex l.1018–1027). `k = F_q`, `R` a `k`-algebra,
`1 ∈ X ⊆ R` finite generating `R` as a ring, `R_{≤a}` and `β(a) = dim R_{≤a}`, `n ≥ 3`, `S` the
multiset `{e_ij(r)^{±1}}`, `W` simple with `dim_k W = D ≥ 2`, `G_W` the image of `EL_n(R)`,
`w_0 ≠ 0`, `P_a = R_{≤a} w_0`, `f(a) = dim P_a`, `X_0`, `φ`, `L = max{a : f(a) ≤ D/2}`. Then
`φ > 0`; (i) `γ(Cay(G_W,S), 𝒱(Wⁿ)) ≥ (L+1)²/(φ (log₂ D)²)`; (ii) if `β(a) ≤ C(a+1)^m` for all
`a` (`C, m > 0`), then `γ(Cay(G_W,S), 𝒱(Wⁿ)) ≥ ((D/(2C))^{1/m} − 1)_+²/(φ (log₂ D)²)`. -/
noncomputable def stmt_thm_polygrowth : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (R : Type) [Ring R] [Algebra k R] (X : Finset R),
    (1 : R) ∈ X → Subring.closure (X : Set R) = ⊤ →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (W : Type) [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W]
      [FiniteDimensional k W], IsSimpleModule R W → 2 ≤ finrank k W →
    ∀ (w₀ : W), w₀ ≠ 0 →
      let D : ℕ := finrank k W
      let P : ℕ → Submodule k W := fun a =>
        (algBall k (X : Set R) a).map ((LinearMap.toSpanSingleton R W w₀).restrictScalars k)
      let f : ℕ → ℕ := fun a => finrank k (P a)
      let X₀ : Finset R := X.filter fun r => ∀ a, ∀ w ∈ P a, r • w ∈ P a
      let φ : ℝ := ((X.card - X₀.card : ℕ) : ℝ) / X.card
      let L : ℕ := sSup {a : ℕ | 2 * f a ≤ D}
      let γ : ℝ≥0∞ := gammaCay (elemFamily (k := k) (W := W) (n := n) X)
        (VB.dist : VB k (Fin n → W) → VB k (Fin n → W) → ℝ)
      0 < φ ∧
      ENNReal.ofReal (((L : ℝ) + 1) ^ 2 / (φ * (log2 D) ^ 2)) ≤ γ ∧
      ∀ (C m : ℝ), 0 < C → 0 < m →
        (∀ a : ℕ, (algGrowth k (X : Set R) a : ℝ) ≤ C * ((a : ℝ) + 1) ^ m) →
        ENNReal.ofReal ((max (((D : ℝ) / (2 * C)) ^ (1 / m) - 1) 0) ^ 2 / (φ * (log2 D) ^ 2)) ≤ γ

/-- **Lemma 6.20** (doubling interval, main.tex l.1031–1032). `D ≥ 2`, `f : {0,…,L} → ℝ`
nondecreasing with `f(0) ≥ 1` and `f(L) ≤ D/2`: there is an interval `I = {i,…,j}` with
`|I| ≥ (L+1)/log₂ D` and `f(max I) ≤ 2 f(min I)`. -/
def stmt_lem_pigeonhole : Prop :=
  ∀ (D : ℝ) (L : ℕ) (f : ℕ → ℝ), 2 ≤ D → MonotoneOn f (Set.Iic L) → 1 ≤ f 0 → f L ≤ D / 2 →
    ∃ i j : ℕ, i ≤ j ∧ j ≤ L ∧ ((L : ℝ) + 1) / log2 D ≤ (j : ℝ) - i + 1 ∧ f j ≤ 2 * f i

/-- **Corollary 6.21, bound** (main.tex l.1062–1066). `R = F_q[x_1,…,x_m]`, `X = {1, x_l}` (plus
`ζ` with `F_q = F_p(ζ)` if `q ≠ p`), `𝔪` maximal with residue field `F_{q^D}`, `D ≥ 2`,
`S_𝔪 = {e_ij(±1), e_ij(±α_l), e_ij(±ζ)}` in `SL_n(F_{q^D})`, `n ≥ 3`:
`γ(Cay(SL_n(F_{q^D}), S_𝔪), 𝒱(Wⁿ)) ≥ ((D/2)^{1/m} − 1)_+²/(log₂ D)²` with `W = R/𝔪`. -/
def stmt_cor_polyring_bound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m n : ℕ), 1 ≤ m → 3 ≤ n →
    ∀ ζ : F, (Fintype.card F ≠ ringChar F → Subring.closure {ζ} = ⊤) →
    ∀ (𝔪 : Ideal (MvPolynomial (Fin m) F)) [𝔪.IsMaximal],
      2 ≤ finrank F (MvPolynomial (Fin m) F ⧸ 𝔪) →
      let K := MvPolynomial (Fin m) F ⧸ 𝔪
      let D : ℕ := finrank F K
      let z : ℕ := if Fintype.card F = ringChar F then 0 else 1
      let coef : Option (Fin m) ⊕ Fin z → K :=
        Sum.elim (fun o => o.elim 1 fun l => Ideal.Quotient.mk 𝔪 (MvPolynomial.X l))
          (fun _ => algebraMap F K ζ)
      ENNReal.ofReal ((max (((D : ℝ) / 2) ^ (1 / (m : ℝ)) - 1) 0) ^ 2 / (log2 D) ^ 2) ≤
        gammaCay
          (fun a : OffDiag n × (Option (Fin m) ⊕ Fin z) × Bool =>
            slElem a.1.2 ((if a.2.2 then 1 else -1) * coef a.2.1))
          (VB.dist : VB F (Fin n → K) → VB F (Fin n → K) → ℝ)

/-- **Corollary 6.23, first assertion** (main.tex l.1089–1092). In the setting of Thm 6.19, if
`log β(t) = o(t)`, then `γ(Cay(G_W,S), 𝒱(Wⁿ)) → ∞` as `dim_k W → ∞` over the finite-dimensional
simple `R`-modules `W`. -/
def stmt_cor_subexp_i : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (R : Type) [Ring R] [Algebra k R] (X : Finset R),
    (1 : R) ∈ X → Subring.closure (X : Set R) = ⊤ → ∀ n : ℕ, 3 ≤ n →
    Asymptotics.IsLittleO Filter.atTop (fun t : ℕ => Real.log (algGrowth k (X : Set R) t))
      (fun t : ℕ => (t : ℝ)) →
    ∀ C : ℝ, ∃ D₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Module R W] [Module k W]
      [IsScalarTower k R W] [FiniteDimensional k W], IsSimpleModule R W → D₀ ≤ finrank k W →
      ENNReal.ofReal C ≤ gammaCay (elemFamily (k := k) (W := W) (n := n) X)
        (VB.dist : VB k (Fin n → W) → VB k (Fin n → W) → ℝ)

/-- **Proposition 6.24** (maps = orbits, main.tex l.1107–1108). `Q` finite with symmetric
generating multiset `S`, `f : Q → 𝒱(k^M)` any map; `Q` acts on `k^M ⊗ k[Q]` (realised as
`Q → k^M`) trivially on `k^M` and by the right regular representation. Then there is
`x_f ∈ 𝒱(k^M ⊗ k[Q])` with `d(x_f, h x_f)² = ∑_g d(f(g), f(gh))²` for all `h`; the orbit ratio
of `x_f` equals the Poincaré ratio of `f`; and conversely every orbit ratio `R(x)`, `x ∈ 𝒱(V)`,
`V` a `k[Q]`-module, is the Poincaré ratio of a map `Q → 𝒱(k^M)` (so the two suprema agree). -/
def stmt_prop_maps_orbits : Prop :=
  ∀ (k : Type) [Field k] (Q : Type) [Group Q] [Finite Q] (I : Type) [Finite I] [Nonempty I]
    (s : I → Q), IsSymmFamily s → Generates s →
    (∀ (M : ℕ) (f : Q → VB k (Fin M → k)), ∃ x : Filt k (Q → Fin M → k), IsWFlag x ∧
      (∀ h : Q, flagDistSq x (x.map (rightRegAct k M h)) = ∑ᶠ g : Q, flagDistSq (f g).1 (f (g * h)).1) ∧
      orbitRatio s (fun h y => y.map (rightRegAct k M h)) flagDist x =
        poincareRatio (cayArc s) VB.dist f) ∧
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k Q V)
      (x : Filt k V), IsWFlag x →
      ∃ (M : ℕ) (f : Q → VB k (Fin M → k)),
        poincareRatio (cayArc s) VB.dist f = orbitRatio s (fun g y => y.map (ρ g)) flagDist x

/-- **Lemma 6.25** (main.tex l.1121–1122). `d(x, Tx)² = U(T) + U(T⁻¹)` for `x ∈ 𝒱(V)`,
`T ∈ GL(V)`. -/
def stmt_lem_updown : Prop :=
  ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (x : Filt k V), IsWFlag x → ∀ T : V ≃ₗ[k] V,
      flagDistSq x (x.map (T : V →ₗ[k] V)) = updownU x T + updownU x (T.symm : V →ₗ[k] V)

/-- **Lemma 6.26** (main.tex l.1129–1130). For `T ∈ GL(V)`, `j ≥ 1`, `t ≥ 0`:
`R_t(T^j) ≤ j R_{t/j}(T)`; and if `P = ∑_{j=0}^{m−1} c_j T^j` then `U(P) ≤ S_m U(T)` with
`S_m = ∑_{j=1}^{m−1} j²`. -/
def stmt_lem_powers : Prop :=
  ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (x : Filt k V), IsWFlag x → ∀ T : V ≃ₗ[k] V,
      (∀ (j : ℕ) (t : ℝ), 1 ≤ j → 0 ≤ t →
        updownR x ((T : Module.End k V) ^ j) t ≤ (j : ℝ) * updownR x T (t / j)) ∧
      ∀ (m : ℕ) (c : ℕ → k),
        updownU x (∑ j ∈ Finset.range m, c j • (T : Module.End k V) ^ j) ≤
          (∑ j ∈ Finset.range m, (j : ℝ) ^ 2) * updownU x T

/-- **Theorem 6.27** (algebra-span barrier, main.tex l.1137–1138). `T ∈ GL(V)`, `m = dim k[T]`,
`P ∈ k[T]` invertible: `d(x, Px)² ≤ S_m d(x, Tx)²` for every `x ∈ 𝒱(V)`. -/
def stmt_thm_barrier : Prop :=
  ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : V ≃ₗ[k] V) (P : Module.End k V),
    P ∈ Algebra.adjoin k {(T : Module.End k V)} → IsUnit P →
    ∀ x : Filt k V, IsWFlag x →
      flagDistSq x (x.map P) ≤
        (∑ j ∈ Finset.range (finrank k (Algebra.adjoin k {(T : Module.End k V)})), (j : ℝ) ^ 2) *
          flagDistSq x (x.map (T : V →ₗ[k] V))

/-- **Corollary 6.28** (main.tex l.1145–1149). `p ≥ 3`, `ϱ` a representation of `SL_3(F_p)` on a
finite-dimensional `V` over any field `k`, `m = dim k[ϱ(e_12(1))]`, `S = {e_ij(±1)}`: for every
`x ∈ 𝒱(V)`, `𝔼_g d(x,gx)² ≤ 2592 (m−1) m (2m−1) 𝔼_{s ∈ S} d(x,sx)²`. -/
def stmt_cor_barrier : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) V) (x : Filt k V),
      IsWFlag x →
      let m : ℕ := finrank k (Algebra.adjoin k
        {ρ (slElem (show (0 : Fin 3) ≠ 1 by decide) (1 : ZMod p))})
      avg (fun g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) => flagDistSq x (x.map (ρ g))) ≤
        2592 * ((m : ℝ) - 1) * m * (2 * m - 1) *
          avg (fun a : OffDiag 3 × Bool =>
            flagDistSq x (x.map (ρ (slElem a.1.2 (if a.2 then (1 : ZMod p) else -1)))))

end PaperIII
