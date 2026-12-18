import P23.GS.RelAlg

/-!
# H_GS reduction, part 3: Fox vectors (R.3, R.5, R.4 core)

For `fox i` satisfying the product rule on group elements and `q : F →* P`, the vector
`ψ_g = (ρ (fox i g))_i ∈ F_p[P]^d` is a crossed homomorphism: `ψ_{gh} = ψ_g + q(g)·ψ_h`.
Hence `{k ∈ ker q : ψ_k ∈ S}` is a normal subgroup for any submodule `S`; with MAX it contains
`ker q` (relation generation). Finally `v ↦ (ρ (fox i v))_i` maps the span of the
`of (g k) − of g` (`q k = 1`) into `S`.
-/

namespace PaperIII.P23.GS.RelAux

variable (p : ℕ) {F P : Type*} [Group F] [Group P] {d : ℕ}

/-- The product rule of `FoxSpec` on group elements. -/
def FoxProd (fox : Fin d → (MonoidAlgebra (ZMod p) F →ₗ[ZMod p] MonoidAlgebra (ZMod p) F)) :
    Prop :=
  ∀ (i : Fin d) (g h : F),
    fox i (MonoidAlgebra.of (ZMod p) F (g * h)) =
      fox i (MonoidAlgebra.of (ZMod p) F g) +
        MonoidAlgebra.of (ZMod p) F g * fox i (MonoidAlgebra.of (ZMod p) F h)

variable (fox : Fin d → (MonoidAlgebra (ZMod p) F →ₗ[ZMod p] MonoidAlgebra (ZMod p) F))

theorem fox_one (hprod : FoxProd p fox) (i : Fin d) : fox i 1 = 0 := by
  have h := hprod i 1 1
  rw [mul_one, map_one, one_mul] at h
  exact left_eq_add.mp h

/-- `ψ_g = (ρ (fox i g))_i`. -/
noncomputable def foxVec (q : F →* P) (g : F) : Fin d → MonoidAlgebra (ZMod p) P :=
  fun i => rho p q (fox i (MonoidAlgebra.of (ZMod p) F g))

theorem foxVec_apply (q : F →* P) (g : F) (i : Fin d) :
    foxVec p fox q g i = rho p q (fox i (MonoidAlgebra.of (ZMod p) F g)) := rfl

variable {fox}

theorem foxVec_mul (hprod : FoxProd p fox) (q : F →* P) (g h : F) :
    foxVec p fox q (g * h) =
      foxVec p fox q g + MonoidAlgebra.of (ZMod p) P (q g) • foxVec p fox q h := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, foxVec_apply, foxVec_apply, foxVec_apply,
    hprod i g h, map_add, map_mul, rho_of]

theorem foxVec_one (hprod : FoxProd p fox) (q : F →* P) : foxVec p fox q 1 = 0 := by
  have h := foxVec_mul p hprod q 1 1
  rw [mul_one, map_one, map_one, one_smul] at h
  exact left_eq_add.mp h

theorem foxVec_mul_of_ker (hprod : FoxProd p fox) (q : F →* P) {k : F} (hk : q k = 1) (h : F) :
    foxVec p fox q (k * h) = foxVec p fox q k + foxVec p fox q h := by
  rw [foxVec_mul p hprod q, hk, map_one, one_smul]

theorem foxVec_inv_of_ker (hprod : FoxProd p fox) (q : F →* P) {k : F} (hk : q k = 1) :
    foxVec p fox q k⁻¹ = -foxVec p fox q k := by
  have h := foxVec_mul_of_ker p hprod q hk k⁻¹
  rw [mul_inv_cancel, foxVec_one p hprod q] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem foxVec_conj (hprod : FoxProd p fox) (q : F →* P) {k : F} (hk : q k = 1) (g : F) :
    foxVec p fox q (g * k * g⁻¹) = MonoidAlgebra.of (ZMod p) P (q g) • foxVec p fox q k := by
  have h3 := foxVec_mul p hprod q g g⁻¹
  rw [mul_inv_cancel, foxVec_one p hprod q] at h3
  rw [foxVec_mul p hprod q (g * k) g⁻¹, foxVec_mul p hprod q g k, map_mul q, hk, mul_one]
  calc foxVec p fox q g + MonoidAlgebra.of (ZMod p) P (q g) • foxVec p fox q k +
        MonoidAlgebra.of (ZMod p) P (q g) • foxVec p fox q g⁻¹
      = (foxVec p fox q g + MonoidAlgebra.of (ZMod p) P (q g) • foxVec p fox q g⁻¹) +
          MonoidAlgebra.of (ZMod p) P (q g) • foxVec p fox q k := by abel
    _ = MonoidAlgebra.of (ZMod p) P (q g) • foxVec p fox q k := by rw [← h3, zero_add]

/-- `W = {k : q k = 1, ψ_k ∈ S}`. -/
def foxW (hprod : FoxProd p fox) (q : F →* P)
    (S : Submodule (MonoidAlgebra (ZMod p) P) (Fin d → MonoidAlgebra (ZMod p) P)) :
    Subgroup F where
  carrier := {x | q x = 1 ∧ foxVec p fox q x ∈ S}
  one_mem' := by
    show q 1 = 1 ∧ foxVec p fox q 1 ∈ S
    rw [foxVec_one p hprod q]
    exact ⟨map_one q, S.zero_mem⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    show q (a * b) = 1 ∧ foxVec p fox q (a * b) ∈ S
    rw [foxVec_mul_of_ker p hprod q ha1, map_mul, ha1, hb1, one_mul]
    exact ⟨rfl, S.add_mem ha2 hb2⟩
  inv_mem' := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := ha
    show q a⁻¹ = 1 ∧ foxVec p fox q a⁻¹ ∈ S
    rw [foxVec_inv_of_ker p hprod q ha1, map_inv, ha1, inv_one]
    exact ⟨rfl, S.neg_mem ha2⟩

theorem mem_foxW (hprod : FoxProd p fox) (q : F →* P)
    (S : Submodule (MonoidAlgebra (ZMod p) P) (Fin d → MonoidAlgebra (ZMod p) P)) {x : F} :
    x ∈ foxW p hprod q S ↔ q x = 1 ∧ foxVec p fox q x ∈ S := Iff.rfl

theorem foxW_normal (hprod : FoxProd p fox) (q : F →* P)
    (S : Submodule (MonoidAlgebra (ZMod p) P) (Fin d → MonoidAlgebra (ZMod p) P)) :
    (foxW p hprod q S).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [mem_foxW] at hn ⊢
  obtain ⟨hn1, hn2⟩ := hn
  rw [foxVec_conj p hprod q hn1, map_mul, map_mul, hn1, mul_one, map_inv, mul_inv_cancel]
  exact ⟨rfl, S.smul_mem _ hn2⟩

/-- `ker q → F_p[P]^d ⧸ S`, `k ↦ [ψ_k]`, as a hom to the multiplicative group. -/
noncomputable def foxHom (hprod : FoxProd p fox) (q : F →* P)
    (S : Submodule (MonoidAlgebra (ZMod p) P) (Fin d → MonoidAlgebra (ZMod p) P)) :
    q.ker →* Multiplicative ((Fin d → MonoidAlgebra (ZMod p) P) ⧸ S) where
  toFun x := Multiplicative.ofAdd (Submodule.Quotient.mk (foxVec p fox q (x : F)))
  map_one' := by
    show Multiplicative.ofAdd (Submodule.Quotient.mk (foxVec p fox q 1)) = 1
    rw [foxVec_one p hprod q, Submodule.Quotient.mk_zero, ofAdd_zero]
  map_mul' x y := by
    show Multiplicative.ofAdd (Submodule.Quotient.mk (foxVec p fox q ((x : F) * (y : F)))) =
      Multiplicative.ofAdd (Submodule.Quotient.mk (foxVec p fox q (x : F))) *
        Multiplicative.ofAdd (Submodule.Quotient.mk (foxVec p fox q (y : F)))
    rw [foxVec_mul_of_ker p hprod q (MonoidHom.mem_ker.1 x.2), Submodule.Quotient.mk_add,
      ofAdd_add]

theorem foxW_subgroupOf (hprod : FoxProd p fox) (q : F →* P)
    (S : Submodule (MonoidAlgebra (ZMod p) P) (Fin d → MonoidAlgebra (ZMod p) P)) :
    (foxW p hprod q S).subgroupOf q.ker = (foxHom p hprod q S).ker := by
  ext x
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, mem_foxW]
  show (q (x : F) = 1 ∧ foxVec p fox q (x : F) ∈ S) ↔
    Multiplicative.ofAdd (Submodule.Quotient.mk (foxVec p fox q (x : F))) = 1
  rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨MonoidHom.mem_ker.1 x.2, h⟩⟩

/-- R.5 (relation generation, from MAX): `ψ_k ∈ S` for every `k ∈ ker q`. -/
theorem foxVec_mem_of_max [Fact p.Prime] [Finite P] (hprod : FoxProd p fox) (q : F →* P)
    (Rs : Set F) (S : Submodule (MonoidAlgebra (ZMod p) P) (Fin d → MonoidAlgebra (ZMod p) P))
    (hR : ∀ r ∈ Rs, q r = 1 ∧ foxVec p fox q r ∈ S) {e : ℕ} (hK : q.ker.index = p ^ e)
    (hMAX : ∀ W : Subgroup F, W.Normal → Rs ⊆ W → (∃ n : ℕ, W.index = p ^ n) → q.ker ≤ W)
    {k : F} (hk : q k = 1) : foxVec p fox q k ∈ S := by
  have : Finite (Fin d → MonoidAlgebra (ZMod p) P) := finite_vec p P d
  have : Finite ((Fin d → MonoidAlgebra (ZMod p) P) ⧸ S) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective S)
  have hpg : IsPGroup p (Multiplicative ((Fin d → MonoidAlgebra (ZMod p) P) ⧸ S)) := by
    refine isPGroup_mult p _ (fun v => ?_)
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective S v
    have e1 : S.mkQ (p • w) = p • S.mkQ w := map_nsmul S.mkQ p w
    rw [← e1, nsmul_vec_eq_zero p P d w, map_zero]
  have hWK : foxW p hprod q S ≤ q.ker := fun x hx =>
    MonoidHom.mem_ker.2 ((mem_foxW p hprod q S).1 hx).1
  obtain ⟨n, hn⟩ := index_pow_of_ker p hWK hK hpg (foxHom p hprod q S)
    (foxW_subgroupOf p hprod q S)
  have hkW : k ∈ foxW p hprod q S :=
    hMAX _ (foxW_normal p hprod q S) (fun r hr => (mem_foxW p hprod q S).2 (hR r hr)) ⟨n, hn⟩
      (MonoidHom.mem_ker.2 hk)
  exact ((mem_foxW p hprod q S).1 hkW).2

/-- R.4 core: `v ↦ (ρ (fox i v))_i` maps `span_{F_p} {of (g k) − of g : q k = 1}` into `S` when
`ψ_k ∈ S` for all `k ∈ ker q`. -/
theorem foxRho_mem_of_span (hprod : FoxProd p fox) (q : F →* P)
    (S : Submodule (MonoidAlgebra (ZMod p) P) (Fin d → MonoidAlgebra (ZMod p) P))
    (hgen : ∀ k : F, q k = 1 → foxVec p fox q k ∈ S) {v : MonoidAlgebra (ZMod p) F}
    (hv : v ∈ Submodule.span (ZMod p) (kerGens p q)) :
    (fun i => rho p q (fox i v)) ∈ S := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, k, hk, rfl⟩ := hx
    have e : (fun i => rho p q (fox i (MonoidAlgebra.of (ZMod p) F (g * k) -
        MonoidAlgebra.of (ZMod p) F g))) =
        MonoidAlgebra.of (ZMod p) P (q g) • foxVec p fox q k := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, foxVec_apply, map_sub, hprod i g k, add_sub_cancel_left,
        map_mul, rho_of]
    rw [e]
    exact S.smul_mem _ (hgen k hk)
  | zero =>
    have e : (fun i => rho p q (fox i 0)) = 0 := by
      funext i
      simp only [map_zero, Pi.zero_apply]
    rw [e]
    exact S.zero_mem
  | add x y _ _ hx hy =>
    have e : (fun i => rho p q (fox i (x + y))) =
        (fun i => rho p q (fox i x)) + (fun i => rho p q (fox i y)) := by
      funext i
      simp only [map_add, Pi.add_apply]
    rw [e]
    exact S.add_mem hx hy
  | smul r x _ hx =>
    have e : (fun i => rho p q (fox i (r • x))) = r • (fun i => rho p q (fox i x)) := by
      funext i
      simp only [map_smul, Pi.smul_apply]
    rw [e]
    exact Submodule.smul_of_tower_mem S r hx

end PaperIII.P23.GS.RelAux
