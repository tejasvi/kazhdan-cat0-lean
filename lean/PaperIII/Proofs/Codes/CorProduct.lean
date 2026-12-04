import PaperIII.Proofs.Codes.Schur
/-!
# Corollary 6.9 (product codes)

(1) `(C₁ ⊗ C₁)^* ≅ M_m(F₂)` with `ev_{(a,b)} ↦ s_a s_bᵀ` (`Product.dualEquiv`);
(2) `γ_H = N₁²/(2 d₁²)` from Lemma 6.6(ii) on the index type `[N₁] × [N₁]` and
    `d(C₁ ⊗ C₁) = d₁²`;
(3) `γ(Q(C₁ ⊗ C₁), 𝒱(F₂^{2m})) > m − 1` from Theorem 6.7 with `C₁' = {(a,b) ↦ φ(a)}`,
    `C₂' = {(a,b) ↦ ψ(b)}`, `φ, ψ ∈ C₁`.
-/

namespace PaperIII

open scoped BigOperators ENNReal
open Finset Module

namespace CorProduct

variable {F : Type*} [Field F] {N₁ : ℕ}

/-- `φ ↦ ((a,b) ↦ φ(a))`. -/
def L₁ : (Fin N₁ → F) →ₗ[F] (Fin N₁ × Fin N₁ → F) where
  toFun φ := fun p => φ p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ψ ↦ ((a,b) ↦ ψ(b))`. -/
def L₂ : (Fin N₁ → F) →ₗ[F] (Fin N₁ × Fin N₁ → F) where
  toFun ψ := fun p => ψ p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma L₁_injective : Function.Injective (L₁ (F := F) (N₁ := N₁)) := by
  intro φ φ' h
  funext a
  exact congrFun h (a, a)

lemma L₂_injective : Function.Injective (L₂ (F := F) (N₁ := N₁)) := by
  intro φ φ' h
  funext a
  exact congrFun h (a, a)

end CorProduct

open CorProduct in
/-- **Corollary 6.9** (product codes, main.tex l.867–868). -/
theorem cor_product : stmt_cor_product := by
  intro N₁ m G hG C₁ hcoord s d₁ C
  refine ⟨⟨Product.dualEquiv G hG, fun P c => ?_⟩, ?_, ?_⟩
  · -- (1) the dual is `M_m(F₂)`
    rw [Product.dualEquiv_codeGens]
    have hc : (c : ZMod 2) = 1 := QCube.zmod2_eq_one_of_ne_zero c.ne_zero
    rw [hc, one_smul]
  · -- (2) `γ_H`
    have hmd : minDist (C : Set (Fin N₁ × Fin N₁ → ZMod 2)) = d₁ * d₁ :=
      Tensor.minDist_tensorCode C₁ C₁
    rw [QCube.gammaH_codeGens C 1 (by simp), hmd, Fintype.card_prod, Fintype.card_fin]
    congr 1
    push_cast
    ring
  · -- (3) Theorem 6.7
    have hrank : finrank (ZMod 2) C₁ = m := by
      rw [← hG, Matrix.rank_eq_finrank_span_row]
      rfl
    set C₁' := C₁.map (L₁ (F := ZMod 2) (N₁ := N₁)) with hC₁'
    set C₂' := C₁.map (L₂ (F := ZMod 2) (N₁ := N₁)) with hC₂'
    have hf1 : finrank (ZMod 2) C₁' = m := by
      rw [← hrank]
      exact (Submodule.equivMapOfInjective _ L₁_injective C₁).finrank_eq.symm
    have hf2 : finrank (ZMod 2) C₂' = m := by
      rw [← hrank]
      exact (Submodule.equivMapOfInjective _ L₂_injective C₁).finrank_eq.symm
    have hk : finrank (ZMod 2) C₁' ≤ finrank (ZMod 2) C₂' := by rw [hf1, hf2]
    have hS : schurSpan C₁' C₂' ≤ C := by
      rw [schurSpan, Submodule.span_le]
      rintro w ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩
      obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hφ₁
      obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.1 hφ₂
      exact Submodule.subset_span ⟨φ, hφ, ψ, hψ, rfl⟩
    have hnz : ∀ φ₁ ∈ C₁', ∀ φ₂ ∈ C₂', φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0 := by
      intro φ₁ hφ₁ φ₂ hφ₂ h1 h2
      obtain ⟨φ, -, rfl⟩ := Submodule.mem_map.1 hφ₁
      obtain ⟨ψ, -, rfl⟩ := Submodule.mem_map.1 hφ₂
      obtain ⟨a, ha⟩ : ∃ a, φ a ≠ 0 := by
        by_contra h; push Not at h; exact h1 (funext fun p => h p.1)
      obtain ⟨b, hb⟩ : ∃ b, ψ b ≠ 0 := by
        by_contra h; push Not at h; exact h2 (funext fun p => h p.2)
      intro h
      exact mul_ne_zero ha hb (congrFun h (a, b))
    have h := Schur.schur_general C₁' C₂' C hk hS hnz
    rw [hf1, hf2] at h
    rw [two_mul]
    exact h

end PaperIII
