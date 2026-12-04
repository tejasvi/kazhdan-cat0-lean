import PaperIII.Proofs.Algebra.CoarseLift
import PaperIII.Proofs.Algebra.Diameter
/-!
# Tools for Theorem 7.1

* `mulVec_mem_coarseFlag`: matrices with entries in `ϱ(L(A D_S))` shift the §7 filtration by `A`;
* `actSL`, `slEquiv`: `SL_M(R)` acting on `R^M` over `F_q`; `flagDistSq_act`: `d(gx, hx) = d(x, g⁻¹h x)`;
* `edist_map_le`: group homomorphisms carrying generators to generators do not increase word
  distances; `edist_mul_left_one`: `d(g, h) = d(1, g⁻¹h)`;
* `finite_ideals_le`, `countable_ideals`: nonzero ideals of `O_S` of bounded degree are finitely
  many, and the nonzero ideals are countable.
-/

namespace PaperIII

namespace AuxFFProof

open Module Finset Matrix

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

/-- Matrices with entries in `ϱ(L(A D_S))` shift the filtration of the §7 level point by `A`. -/
theorem mulVec_mem_coarseFlag (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} {M : ℕ} (𝔞 : Ideal (sIntegers S)) {ℓ A a : ℕ}
    (Mx : Matrix (Fin M) (Fin M) (sIntegers S)) (hM : ∀ i j, (Mx i j : K) ∈ rrSpace (A • divS S))
    {v : Fin M → QuotS S 𝔞} (hv : v ∈ coarseFlag S M 𝔞 ℓ a) :
    (Mx.map (redS S 𝔞)) *ᵥ v ∈ coarseFlag S M 𝔞 ℓ (a + A) := by
  by_cases haA : a + A ≤ ℓ
  · rw [mem_coarseFlag haA]
    rw [mem_coarseFlag (by omega)] at hv
    intro i
    show ∑ j, (Mx.map (redS S 𝔞)) i j * v j ∈ _
    refine Submodule.sum_mem _ fun j _ => ?_
    exact mul_mem_imageRR hK hC 𝔞 (hM i j) (hv j)
  · unfold coarseFlag
    rw [if_neg haA]
    exact Submodule.mem_top

end AuxFFProof

namespace L3

open Matrix

section Act

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R] {M : ℕ}

/-- `SL_M(R)` acting on `R^M`, as `k`-linear maps. -/
noncomputable def actSL (g : Matrix.SpecialLinearGroup (Fin M) R) : (Fin M → R) →ₗ[k] (Fin M → R) :=
  (Matrix.mulVecLin (g : Matrix (Fin M) (Fin M) R)).restrictScalars k

theorem actSL_apply (g : Matrix.SpecialLinearGroup (Fin M) R) (v : Fin M → R) :
    actSL (k := k) g v = (g : Matrix (Fin M) (Fin M) R) *ᵥ v := rfl

theorem actSL_mul (g h : Matrix.SpecialLinearGroup (Fin M) R) :
    actSL (k := k) (g * h) = (actSL g).comp (actSL h) := by
  apply LinearMap.ext
  intro v
  simp [actSL_apply, Matrix.mulVec_mulVec]

/-- The action of `g` as a linear equivalence. -/
noncomputable def slEquiv (g : Matrix.SpecialLinearGroup (Fin M) R) :
    (Fin M → R) ≃ₗ[k] (Fin M → R) :=
  LinearEquiv.ofLinearMap (actSL g) (actSL g⁻¹)
    (by rw [← actSL_mul, mul_inv_cancel]; exact LinearMap.ext fun v => by simp [actSL_apply])
    (by rw [← actSL_mul, inv_mul_cancel]; exact LinearMap.ext fun v => by simp [actSL_apply])

theorem slEquiv_coe (g : Matrix.SpecialLinearGroup (Fin M) R) :
    ((slEquiv (k := k) g : (Fin M → R) ≃ₗ[k] (Fin M → R)) : (Fin M → R) →ₗ[k] (Fin M → R)) =
      actSL g := rfl

/-- `d(gx, hx) = d(x, g⁻¹h x)`. -/
theorem flagDistSq_act [FiniteDimensional k (Fin M → R)] (x : Filt k (Fin M → R))
    (g h : Matrix.SpecialLinearGroup (Fin M) R) :
    flagDistSq (x.map (actSL g)) (x.map (actSL h)) = flagDistSq x (x.map (actSL (g⁻¹ * h))) := by
  have hh : x.map (actSL h) = (x.map (actSL (g⁻¹ * h))).map (actSL g) := by
    funext t
    simp only [Filt.map, ← Submodule.map_comp, ← actSL_mul, mul_inv_cancel_left]
  rw [hh, Flg.flagDistSq_map (actSL g) (slEquiv (k := k) g).injective]

end Act

section Word

variable {G H I : Type*} [Group G] [Group H]

/-- A homomorphism carrying generators to generators does not increase word distances. -/
theorem edist_map_le (φ : G →* H) (sG : I → G) (sH : I → H) (hφ : ∀ i, φ (sG i) = sH i)
    (a b : G) : (cayGraph sH).edist (φ a) (φ b) ≤ (cayGraph sG).edist a b := by
  by_cases hr : (cayGraph sG).Reachable a b
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp]
    clear hp hr
    induction p with
    | nil => simp
    | @cons u v w huv p ih =>
      rw [SimpleGraph.Walk.length_cons]
      calc (cayGraph sH).edist (φ u) (φ w)
          ≤ (cayGraph sH).edist (φ u) (φ v) + (cayGraph sH).edist (φ v) (φ w) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + p.length := by
            refine add_le_add ?_ ih
            rw [Flg.cayGraph_adj_iff] at huv
            rcases huv.2 with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · rw [map_mul, hφ]
              exact edist_mul_gen_le sH (φ u) i
            · rw [map_mul, hφ]
              exact edist_gen_mul_le sH (φ v) i
        _ = (p.length + 1 : ℕ) := by push_cast; ring
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
    exact le_top

theorem edist_mul_left_one (s : I → G) (g h : G) :
    (cayGraph s).edist g h = (cayGraph s).edist 1 (g⁻¹ * h) := by
  have := edist_mul s g 1 (g⁻¹ * h)
  rw [mul_one, mul_inv_cancel_left] at this
  exact this

end Word

end L3

namespace AuxFFProof

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [Algebra Fq K]

/-- Nonzero ideals of `O_S` of degree `≤ D₀` are finitely many. -/
theorem finite_ideals_le (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) (D₀ : ℕ) :
    {𝔞 : Ideal (sIntegers S) | 𝔞 ≠ ⊥ ∧ idealDeg S 𝔞 ≤ D₀}.Finite := by
  have : {𝔞 : Ideal (sIntegers S) | 𝔞 ≠ ⊥ ∧ idealDeg S 𝔞 ≤ D₀} =
      ⋃ D ∈ Finset.range (D₀ + 1), {𝔞 : Ideal (sIntegers S) | 𝔞 ≠ ⊥ ∧ idealDeg S 𝔞 = D} := by
    ext 𝔞
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨idealDeg S 𝔞, by omega, h1, rfl⟩
    · rintro ⟨D, hD, h1, rfl⟩
      exact ⟨h1, by omega⟩
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun D _ =>
    OS_finite_ideals Fq K hK hC S hS D

/-- The nonzero ideals of `O_S` are countable. -/
theorem countable_ideals (hK : IsGlobalFunctionField Fq K) (hC : IsConstantField Fq K)
    {S : Finset (Place Fq K)} (hS : S.Nonempty) :
    Countable {𝔞 : Ideal (sIntegers S) // 𝔞 ≠ ⊥} := by
  have : {𝔞 : Ideal (sIntegers S) | 𝔞 ≠ ⊥} =
      ⋃ D : ℕ, {𝔞 : Ideal (sIntegers S) | 𝔞 ≠ ⊥ ∧ idealDeg S 𝔞 = D} := by
    ext 𝔞
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hc : ({𝔞 : Ideal (sIntegers S) | 𝔞 ≠ ⊥} : Set (Ideal (sIntegers S))).Countable := by
    rw [this]
    exact Set.countable_iUnion fun D => (OS_finite_ideals Fq K hK hC S hS D).countable
  exact hc.to_subtype

end AuxFFProof

end PaperIII
