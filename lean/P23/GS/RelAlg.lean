import P23.GS.RelBasic

/-!
# H_GS reduction, part 2: the map `ρ = mapDomain q` (R.2)

For a group hom `q : F →* P`: `ρ = mapDomain q : F_p[F] → F_p[P]` is an algebra hom with
`ρ (of g) = of (q g)`; it is onto when `q` is; `ρ(M^n) ⊆ I^n`; and (via a section of `q`) its
kernel lies in the `F_p`-span of the `of (g k) − of g` with `q k = 1`.
-/

namespace PaperIII.P23.GS.RelAux

variable (p : ℕ) {F P : Type*} [Group F] [Group P]

/-- `ρ = mapDomain q : F_p[F] →ₐ F_p[P]`. -/
noncomputable def rho (q : F →* P) :
    MonoidAlgebra (ZMod p) F →ₐ[ZMod p] MonoidAlgebra (ZMod p) P :=
  MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) q

theorem rho_of (q : F →* P) (g : F) :
    rho p q (MonoidAlgebra.of (ZMod p) F g) = MonoidAlgebra.of (ZMod p) P (q g) := by
  simp only [rho, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomain_single]

theorem rho_surjective (q : F →* P) (hq : Function.Surjective q) :
    Function.Surjective (rho p q) := by
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of y =>
    obtain ⟨g, rfl⟩ := hq y
    exact ⟨_, rho_of p q g⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | smul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ r a⟩

theorem rho_aug (q : F →* P) {x : MonoidAlgebra (ZMod p) F} (hx : x ∈ augIdeal p F) :
    rho p q x ∈ augIdeal p P := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [map_sub, map_one, rho_of]
    exact ofSubOne_mem p (q g)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- `ρ(M^n) ⊆ I^n`. -/
theorem rho_augPow (q : F →* P) :
    ∀ (n : ℕ) {x : MonoidAlgebra (ZMod p) F}, x ∈ augIdeal p F ^ n →
      rho p q x ∈ augIdeal p P ^ n
  | 0, x, hx => by
    rw [pow_zero] at hx ⊢
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
    rw [AlgHom.commutes]
    exact Submodule.mem_one.2 ⟨y, rfl⟩
  | n + 1, x, hx => by
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [map_mul]; exact Submodule.mul_mem_mul (rho_augPow q n ha) (rho_aug p q hb)
    · rw [map_add]; exact Submodule.add_mem _ ha hb

/-- The elements `of (g k) − of g` with `q k = 1`. -/
def kerGens (q : F →* P) : Set (MonoidAlgebra (ZMod p) F) :=
  {x | ∃ g k : F, q k = 1 ∧
    x = MonoidAlgebra.of (ZMod p) F (g * k) - MonoidAlgebra.of (ZMod p) F g}

theorem secLin_of (σ : P → F) (y : P) :
    MonoidAlgebra.mapDomainLinearMap (ZMod p) (ZMod p) σ (MonoidAlgebra.of (ZMod p) P y) =
      MonoidAlgebra.of (ZMod p) F (σ y) := by
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainLinearMap_single]

/-- `ker ρ ⊆ span_{F_p} {of (g k) − of g : q k = 1}`. -/
theorem mem_span_of_rho_eq_zero (q : F →* P) (hq : Function.Surjective q)
    {u : MonoidAlgebra (ZMod p) F} (hu : rho p q u = 0) :
    u ∈ Submodule.span (ZMod p) (kerGens p q) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : P → F, ∀ y, q (σ y) = y :=
    ⟨Function.surjInv hq, Function.surjInv_eq hq⟩
  have key : ∀ v : MonoidAlgebra (ZMod p) F,
      v - MonoidAlgebra.mapDomainLinearMap (ZMod p) (ZMod p) σ (rho p q v) ∈
        Submodule.span (ZMod p) (kerGens p q) := by
    intro v
    induction v using MonoidAlgebra.induction_on with
    | of g =>
      rw [rho_of, secLin_of]
      have h2 : q (g⁻¹ * σ (q g)) = 1 := by rw [map_mul, hσ, map_inv, inv_mul_cancel]
      have h3 : MonoidAlgebra.of (ZMod p) F g - MonoidAlgebra.of (ZMod p) F (σ (q g)) =
          -(MonoidAlgebra.of (ZMod p) F (g * (g⁻¹ * σ (q g))) - MonoidAlgebra.of (ZMod p) F g) := by
        rw [mul_inv_cancel_left, neg_sub]
      rw [h3]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨g, g⁻¹ * σ (q g), h2, rfl⟩)
    | add x y hx hy =>
      have e : x + y - MonoidAlgebra.mapDomainLinearMap (ZMod p) (ZMod p) σ (rho p q (x + y)) =
          (x - MonoidAlgebra.mapDomainLinearMap (ZMod p) (ZMod p) σ (rho p q x)) +
            (y - MonoidAlgebra.mapDomainLinearMap (ZMod p) (ZMod p) σ (rho p q y)) := by
        rw [map_add, map_add]; abel
      rw [e]; exact Submodule.add_mem _ hx hy
    | smul r x hx =>
      have e : r • x - MonoidAlgebra.mapDomainLinearMap (ZMod p) (ZMod p) σ (rho p q (r • x)) =
          r • (x - MonoidAlgebra.mapDomainLinearMap (ZMod p) (ZMod p) σ (rho p q x)) := by
        rw [map_smul, map_smul, smul_sub]
      rw [e]; exact Submodule.smul_mem _ r hx
  have h := key u
  rwa [hu, map_zero, sub_zero] at h

/-- `Fin d → F_p[P]` is finite for finite `P`. -/
theorem finite_vec [Fact p.Prime] (Q : Type*) [Finite Q] (d : ℕ) :
    Finite (Fin d → MonoidAlgebra (ZMod p) Q) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (Q →₀ ZMod p) :=
    Finite.of_injective (fun f : Q →₀ ZMod p => (f : Q → ZMod p)) DFunLike.coe_injective
  have : Finite (MonoidAlgebra (ZMod p) Q) :=
    Finite.of_injective _ MonoidAlgebra.coeff_injective
  infer_instance

/-- `p` kills `F_p[P]^d`. -/
theorem nsmul_vec_eq_zero (Q : Type*) (d : ℕ) (w : Fin d → MonoidAlgebra (ZMod p) Q) :
    p • w = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

end PaperIII.P23.GS.RelAux
