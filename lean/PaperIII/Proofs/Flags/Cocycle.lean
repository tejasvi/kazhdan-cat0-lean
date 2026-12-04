import PaperIII.Proofs.Flags.Grass
import PaperIII.Proofs.Flags.Poincare
/-!
# Proposition 4.4 (cocycle principle, main.tex l.478–484)

The cocycle identity makes `ρ(g)(u,u') = (ρ₁(g)u, ρ₂(g)u' + c(g)ρ₁(g)u)` a representation with
`ρ(g)Γ_0 = Γ_{c(g)}`; by Cor 4.3(ii) the orbit of `x_{Γ_0}` has `d(x_{Γ_0}, g x_{Γ_0})² = 2 rank c(g)`;
Lemma 2.1(i) concludes. The abelian case is the case `Q = Multiplicative A`, trivial `ρ_i`.
-/

namespace PaperIII

open Module Submodule

open scoped ENNReal

namespace Flg

section GrassMap

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem grassFilt_map (e : V ≃ₗ[k] V) (W : Submodule k V) :
    (fun a => (grassFilt W a).map (e : V →ₗ[k] V)) = grassFilt (W.map (e : V →ₗ[k] V)) := by
  funext a
  rcases Nat.lt_or_ge a 2 with h | h
  · interval_cases a
    · rw [grassFilt_zero, grassFilt_zero, Submodule.map_bot]
    · rw [grassFilt_one, grassFilt_one]
  · rw [grassFilt_ge W h, grassFilt_ge _ h, Submodule.map_top, LinearEquiv.range]

theorem grassPoint_map (e : V ≃ₗ[k] V) (W : Submodule k V) :
    (grassPoint W).map (e : V →ₗ[k] V) = grassPoint (W.map (e : V →ₗ[k] V)) := by
  unfold grassPoint
  rw [levelPoint_map, grassFilt_map]

theorem isWFlag_grassPoint [FiniteDimensional k V] (W : Submodule k V) :
    IsWFlag (grassPoint W) :=
  isWFlag_levelPoint (grassFilt_mono W) (grassFilt_ge W le_rfl)

end GrassMap

section Cocycle

variable {k : Type*} [Field k] {Q : Type*} [Group Q]
  {U U' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']

/-- The affine representation `(u,u') ↦ (ρ₁(g)u, ρ₂(g)u' + c(g)ρ₁(g)u)`. -/
def cocL (ρ₁ : Representation k Q U) (ρ₂ : Representation k Q U') (c : Q → (U →ₗ[k] U'))
    (g : Q) : U × U' →ₗ[k] U × U' :=
  LinearMap.prod ((ρ₁ g).comp (LinearMap.fst k U U'))
    ((ρ₂ g).comp (LinearMap.snd k U U') + ((c g).comp (ρ₁ g)).comp (LinearMap.fst k U U'))

theorem cocL_apply (ρ₁ : Representation k Q U) (ρ₂ : Representation k Q U')
    (c : Q → (U →ₗ[k] U')) (g : Q) (p : U × U') :
    cocL ρ₁ ρ₂ c g p = (ρ₁ g p.1, ρ₂ g p.2 + c g (ρ₁ g p.1)) := rfl

theorem rep_inv_apply (ρ : Representation k Q U) (g : Q) (u : U) : ρ g⁻¹ (ρ g u) = u := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rep_apply_inv (ρ : Representation k Q U) (g : Q) (u : U) : ρ g (ρ g⁻¹ u) = u := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

variable {ρ₁ : Representation k Q U} {ρ₂ : Representation k Q U'} {c : Q → (U →ₗ[k] U')}

theorem cocL_mul (hc : ∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹))) (g h : Q) :
    cocL ρ₁ ρ₂ c (g * h) = (cocL ρ₁ ρ₂ c g).comp (cocL ρ₁ ρ₂ c h) := by
  apply LinearMap.ext
  rintro ⟨u, u'⟩
  rw [LinearMap.comp_apply, cocL_apply, cocL_apply, cocL_apply, hc]
  simp only [map_mul, Module.End.mul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    rep_inv_apply, map_add, Prod.mk.injEq, true_and]
  abel

theorem cocycle_one (hc : ∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹))) :
    c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, inv_one, map_one, map_one] at h
  have e : (1 : Module.End k U').comp ((c 1).comp (1 : Module.End k U)) = c 1 := by
    ext
    simp
  rw [e] at h
  calc c 1 = c 1 + c 1 - c 1 := by abel
    _ = c 1 - c 1 := by rw [← h]
    _ = 0 := sub_self _

theorem cocL_one (hc : ∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹))) :
    cocL ρ₁ ρ₂ c 1 = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨u, u'⟩
  simp [cocL_apply, cocycle_one hc]

/-- `cocL g` as a linear equivalence. -/
def cocE (hc : ∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹))) (g : Q) :
    (U × U') ≃ₗ[k] (U × U') :=
  LinearEquiv.ofLinearMap (cocL ρ₁ ρ₂ c g) (cocL ρ₁ ρ₂ c g⁻¹)
    (by rw [← cocL_mul hc, mul_inv_cancel, cocL_one hc])
    (by rw [← cocL_mul hc, inv_mul_cancel, cocL_one hc])

theorem cocE_coe (hc : ∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹))) (g : Q) :
    ((cocE hc g : (U × U') ≃ₗ[k] (U × U')) : U × U' →ₗ[k] U × U') = cocL ρ₁ ρ₂ c g := rfl

/-- The action of `Q` on `𝒱(U ⊕ U')` through `cocL`. -/
def cocAct (hc : ∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹))) :
    Q →* Equiv.Perm (VB k (U × U')) where
  toFun g :=
    { toFun := fun x => ⟨x.1.map (cocL ρ₁ ρ₂ c g), isWFlag_map (cocE hc g) x.2⟩
      invFun := fun x => ⟨x.1.map (cocL ρ₁ ρ₂ c g⁻¹), isWFlag_map (cocE hc g⁻¹) x.2⟩
      left_inv := fun x => Subtype.ext (by
        show (x.1.map (cocL ρ₁ ρ₂ c g)).map (cocL ρ₁ ρ₂ c g⁻¹) = x.1
        rw [map_map, ← cocL_mul hc, inv_mul_cancel, cocL_one hc, map_id])
      right_inv := fun x => Subtype.ext (by
        show (x.1.map (cocL ρ₁ ρ₂ c g⁻¹)).map (cocL ρ₁ ρ₂ c g) = x.1
        rw [map_map, ← cocL_mul hc, mul_inv_cancel, cocL_one hc, map_id]) }
  map_one' := Equiv.ext fun x => Subtype.ext (by
    show x.1.map (cocL ρ₁ ρ₂ c 1) = x.1
    rw [cocL_one hc, map_id])
  map_mul' := fun g h => Equiv.ext fun x => Subtype.ext (by
    show x.1.map (cocL ρ₁ ρ₂ c (g * h)) = (x.1.map (cocL ρ₁ ρ₂ c h)).map (cocL ρ₁ ρ₂ c g)
    rw [map_map, cocL_mul hc])

theorem cocAct_apply (hc : ∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹)))
    (g : Q) (x : VB k (U × U')) : (cocAct hc g x).1 = x.1.map (cocL ρ₁ ρ₂ c g) := rfl

theorem graph_zero_map (g : Q) :
    (LinearMap.graph (0 : U →ₗ[k] U')).map (cocL ρ₁ ρ₂ c g) = LinearMap.graph (c g) := by
  apply le_antisymm
  · rintro _ ⟨⟨u, u'⟩, hu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hu
    dsimp only at hu
    rw [LinearMap.mem_graph_iff, cocL_apply]
    simp [hu]
  · rintro ⟨v, v'⟩ hv
    rw [LinearMap.mem_graph_iff] at hv
    dsimp only at hv
    refine Submodule.mem_map.mpr ⟨(ρ₁ g⁻¹ v, 0), by rw [LinearMap.mem_graph_iff]; simp, ?_⟩
    rw [cocL_apply]
    simp [hv]

/-- **Cocycle principle**, without the (unused) symmetry and generation hypotheses. -/
theorem cocycle_bound [FiniteDimensional k U] [FiniteDimensional k U'] [Finite Q] {I : Type*}
    [Finite I] (s : I → Q) (hc : ∀ g h, c (g * h) = c g + (ρ₂ g).comp ((c h).comp (ρ₁ g⁻¹))) :
    ENNReal.ofReal (avg (fun g : Q => (finrank k (LinearMap.range (c g)) : ℝ)) /
        avg (fun i : I => (finrank k (LinearMap.range (c (s i))) : ℝ))) ≤
      gammaCay s (VB.dist : VB k (U × U') → VB k (U × U') → ℝ) := by
  cases nonempty_fintype Q
  cases nonempty_fintype I
  let act := cocAct hc
  let x₀ : VB k (U × U') := ⟨grassPoint (LinearMap.graph 0), isWFlag_grassPoint _⟩
  have hdist : ∀ g, VB.dist x₀ (act g x₀) ^ 2 = 2 * (finrank k (LinearMap.range (c g)) : ℝ) := by
    intro g
    rw [VB.dist, flagDist_sq x₀.2 (act g x₀).2]
    have e : (act g x₀).1 = grassPoint (LinearMap.graph (c g)) := by
      rw [cocAct_apply, ← cocE_coe hc g, grassPoint_map, cocE_coe hc g, graph_zero_map]
    rw [e]
    show flagDistSq (grassPoint (LinearMap.graph 0)) (grassPoint (LinearMap.graph (c g))) = _
    rw [cor_grass_ii k U U' 0 (c g), zero_sub, LinearMap.range_neg]
  have hd : ∀ g x y, VB.dist (act g x) (act g y) = VB.dist x y := fun g x y =>
    flagDist_map _ (cocE hc g).injective x.1 y.1
  by_cases h0 : avg (fun i : I => (finrank k (LinearMap.range (c (s i))) : ℝ)) = 0
  · rw [h0, div_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hden : avg (fun i => VB.dist x₀ (act (s i) x₀) ^ 2) ≠ 0 := by
      simp_rw [hdist]
      rw [avg_mul]
      exact mul_ne_zero two_ne_zero h0
    have h := ofReal_orbitRatio_le_gammaCay s VB.dist act hd x₀ hden
    unfold orbitRatio at h
    simp_rw [hdist] at h
    rw [avg_mul, avg_mul, mul_div_mul_left _ _ two_ne_zero] at h
    exact h

end Cocycle

end Flg

/-- **Proposition 4.4** (cocycle principle, main.tex l.478–483). -/
theorem prop_cocycle : stmt_prop_cocycle := by
  intro k _ Q _ _ I _ _ s _ _ U _ _ _ U' _ _ _ ρ₁ ρ₂ c hc
  exact Flg.cocycle_bound s hc

/-- **Proposition 4.4, abelian case** (main.tex l.483). -/
theorem prop_cocycle_abelian : stmt_prop_cocycle_abelian := by
  intro k _ A _ _ I _ _ s _ _ U _ _ _ U' _ _ _ c
  let ρ₁ : Representation k (Multiplicative A) U := 1
  let ρ₂ : Representation k (Multiplicative A) U' := 1
  let c' : Multiplicative A → (U →ₗ[k] U') := fun g => c (Multiplicative.toAdd g)
  have hc : ∀ g h, c' (g * h) = c' g + (ρ₂ g).comp ((c' h).comp (ρ₁ g⁻¹)) := by
    intro g h
    simp only [c', ρ₁, ρ₂, toAdd_mul, map_add, MonoidHom.one_apply]
    rfl
  exact Flg.cocycle_bound (Q := Multiplicative A) (fun i => Multiplicative.ofAdd (s i)) hc

end PaperIII
