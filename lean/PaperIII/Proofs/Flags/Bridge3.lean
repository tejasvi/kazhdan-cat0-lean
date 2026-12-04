import PaperIII.Proofs.Flags.Bridge1
import PaperIII.Proofs.Flags.Bridge2
/-!
# Theorem 6.16(a), tools for weighted flags (main.tex l.963–988)

* `Flg.exists_grid`, `Flg.grid_repr`: values of a frame function on a sorted grid
  `θ_0 < ⋯ < θ_m`, `v = θ_0 + ∑_j (θ_{j+1} − θ_j) [θ_{j+1} ≤ v]`.
* `Flg.sum_mult_flagOfFrame`: `∑ᶠ_s φ(s) mult(s) = ∑_i φ(λ_i)` (moments are frame-independent).
* `Flg.key_expander`: in an `ε`-dimension expander, for a chain of subspaces of dimensions in
  `[1, M/2]`, `(ε²/72) ∑ c_a c_b dim(F_a ∩ F_b) ≤ ∑_s ∑ c_a c_b K_{ab}(s)` with
  `K_{ab}(g) = dim(F_a ∩ F_b) − dim(F_a ∩ g F_b)`.
* `Flg.K_dual`: `K` is unchanged under `F ↦ F^⊥` and the contragredient action.
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- A sorted enumeration of a nonempty finite set of reals. -/
theorem exists_grid (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ (θ : ℕ → ℝ) (m : ℕ), (∀ a b, a ≤ m → b ≤ m → a < b → θ a < θ b) ∧
      (∀ v ∈ S, ∃ k ≤ m, θ k = v) ∧ (∀ k, θ k ∈ S) := by
  have hn : 0 < S.card := Finset.card_pos.mpr hS
  set e := S.orderEmbOfFin rfl
  refine ⟨fun k => e ⟨min k (S.card - 1), by omega⟩, S.card - 1, ?_, ?_, ?_⟩
  · intro a b ha hb hab
    apply e.strictMono
    show min a (S.card - 1) < min b (S.card - 1)
    omega
  · intro v hv
    have hv' : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
    obtain ⟨i, rfl⟩ := hv'
    refine ⟨i.1, by omega, ?_⟩
    show e ⟨min i.1 (S.card - 1), _⟩ = e i
    congr 1
    exact Fin.ext (show min i.1 (S.card - 1) = i.1 by omega)
  · intro k
    exact Finset.orderEmbOfFin_mem S rfl _

theorem grid_repr (θ : ℕ → ℝ) (m : ℕ) (hθ : ∀ a b, a ≤ m → b ≤ m → a < b → θ a < θ b)
    {v : ℝ} {k : ℕ} (hk : k ≤ m) (hv : θ k = v) :
    v = θ 0 + ∑ j ∈ range m, (θ (j + 1) - θ j) * (if θ (j + 1) ≤ v then 1 else 0) := by
  subst hv
  have h1 : ∀ j ∈ range m, (θ (j + 1) - θ j) * (if θ (j + 1) ≤ θ k then (1 : ℝ) else 0) =
      if j < k then θ (j + 1) - θ j else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjk : j < k
    · have : θ (j + 1) ≤ θ k := by
        rcases Nat.lt_or_ge (j + 1) k with h | h
        · exact (hθ _ _ (by omega) hk h).le
        · rw [show j + 1 = k by omega]
      simp [hjk, this]
    · have : ¬ θ (j + 1) ≤ θ k := not_le.mpr (hθ _ _ hk (by omega) (by omega))
      simp [hjk, this]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have e : (range m).filter (fun j => j < k) = range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.sum_range_sub (fun j => θ j)]
  ring

/-- Moments of a frame point: `∑ᶠ_s φ(s) mult(s) = ∑_i φ(λ_i)`. -/
theorem sum_mult_flagOfFrame {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam : ι → ℝ)
    (φ : ℝ → ℝ) : ∑ᶠ s : ℝ, φ s * ((flagOfFrame b lam).mult s : ℝ) = ∑ i, φ (lam i) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image lam)]
  · simp_rw [mult_flagOfFrame]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image lam)
      (g := lam) (fun i _ => Finset.mem_image_of_mem lam (Finset.mem_univ i))]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_congr rfl (g := fun _ => φ s) (fun i hi => by
      rw [(Finset.mem_filter.mp hi).2])]
    simp [mul_comm]
  · intro s hs
    rw [Function.mem_support] at hs
    by_contra hA
    apply hs
    have : (Finset.univ.filter (fun i => lam i = s)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro i _ hi
      exact hA (hi ▸ Finset.mem_image_of_mem lam (Finset.mem_univ i))
    rw [mult_flagOfFrame, this]
    simp

/-- Two frame representations of the same filtration have the same values. -/
theorem mem_image_of_frames {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : Basis ι k V)
    (b' : Basis ι' k V) (lam : ι → ℝ) (lam' : ι' → ℝ)
    (h : flagOfFrame b lam = flagOfFrame b' lam') (i : ι') :
    lam' i ∈ Finset.univ.image lam := by
  classical
  have h1 := mult_flagOfFrame b lam (lam' i)
  have h2 := mult_flagOfFrame b' lam' (lam' i)
  rw [h, h2] at h1
  have hpos : 0 < (Finset.univ.filter (fun i' => lam' i' = lam' i)).card :=
    Finset.card_pos.mpr ⟨i, by simp⟩
  rw [h1] at hpos
  obtain ⟨i', hi'⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hi'
  exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hi'.2⟩

variable [FiniteDimensional k V]

theorem rep_injective' {Q : Type*} [Group Q] {V' : Type*} [AddCommGroup V'] [Module k V']
    (ρ : Representation k Q V') (g : Q) : Function.Injective (ρ g) :=
  (repE ρ g).injective

theorem finrank_inf_map_le (F G : Submodule k V) (e : V ≃ₗ[k] V)
    (hchain : F ≤ G ∨ G ≤ F) :
    finrank k ↥(F ⊓ G.map (e : V →ₗ[k] V)) ≤ finrank k ↥(F ⊓ G) := by
  rcases hchain with h | h
  · rw [inf_eq_left.mpr h]
    exact Submodule.finrank_mono inf_le_left
  · rw [inf_eq_right.mpr h]
    calc finrank k ↥(F ⊓ G.map (e : V →ₗ[k] V)) ≤ finrank k ↥(G.map (e : V →ₗ[k] V)) :=
          Submodule.finrank_mono inf_le_right
      _ = finrank k G := LinearEquiv.finrank_map_eq e G

/-- **Key inequality** of Theorem 6.16(a) in an `ε`-dimension expander. -/
theorem key_expander {Q : Type*} [Group Q] {I : Type*} [Fintype I] (s : I → Q)
    (hsymm : IsSymmFamily s) {V' : Type*} [AddCommGroup V'] [Module k V']
    [FiniteDimensional k V'] (ρ' : Representation k Q V') (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hexp : IsDimExpander ρ' s ε) {J : Type*} (T : Finset J) (F : J → Submodule k V')
    (hchain : ∀ j ∈ T, ∀ j' ∈ T, F j ≤ F j' ∨ F j' ≤ F j)
    (hdim1 : ∀ j ∈ T, 1 ≤ finrank k (F j)) (hdim2 : ∀ j ∈ T, 2 * finrank k (F j) ≤ finrank k V')
    (w : J → ℝ) (hw : ∀ j ∈ T, 0 ≤ w j) :
    ε ^ 2 / 72 * ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * (finrank k ↥(F j ⊓ F j') : ℝ) ≤
      ∑ i, ∑ j ∈ T, ∑ j' ∈ T, w j * w j' *
        ((finrank k ↥(F j ⊓ F j') : ℝ) - finrank k ↥(F j ⊓ (F j').map (ρ' (s i)))) := by
  classical
  set P : J → J → ℝ := fun j j' => ∑ i, ((finrank k ↥(F j ⊓ F j') : ℝ) -
    finrank k ↥(F j ⊓ (F j').map (ρ' (s i)))) with hPdef
  have hRHS : ∑ i, ∑ j ∈ T, ∑ j' ∈ T, w j * w j' *
      ((finrank k ↥(F j ⊓ F j') : ℝ) - finrank k ↥(F j ⊓ (F j').map (ρ' (s i)))) =
      ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * P j j' := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j' _
    rw [hPdef, Finset.mul_sum]
  rw [hRHS]
  have hmin : ∀ j ∈ T, ∀ j' ∈ T, (finrank k ↥(F j ⊓ F j') : ℝ) =
      min (finrank k (F j) : ℝ) (finrank k (F j')) := by
    intro j hj j' hj'
    rcases hchain j hj j' hj' with h | h
    · rw [inf_eq_left.mpr h, min_eq_left]
      exact_mod_cast Submodule.finrank_mono h
    · rw [inf_eq_right.mpr h, min_eq_right]
      exact_mod_cast Submodule.finrank_mono h
  have hLHS : ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * (finrank k ↥(F j ⊓ F j') : ℝ) =
      ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * min (finrank k (F j) : ℝ) (finrank k (F j')) :=
    Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun j' hj' => by rw [hmin j hj j' hj']
  rw [hLHS]
  obtain ⟨σ, hσ⟩ := hsymm
  apply key_numeric T (fun j => (finrank k (F j) : ℝ)) w (fun j j' => F j ≤ F j') P ε hε hε1
  · intro j hj
    exact_mod_cast hdim1 j hj
  · exact hw
  · exact hchain
  · intro j hj j' hj'
    apply Finset.sum_nonneg
    intro i _
    have := finrank_inf_map_le (F j) (F j') (repE ρ' (s i)) (hchain j hj j' hj')
    rw [repE_coe] at this
    have : (finrank k ↥(F j ⊓ (F j').map (ρ' (s i))) : ℝ) ≤ finrank k ↥(F j ⊓ F j') := by
      exact_mod_cast this
    linarith
  · intro j hj j' hj' hle
    -- each term is `dim(F_{j'} + s⁻¹ F_j) − dim F_{j'}`
    have hterm : ∀ i, (finrank k ↥(F j ⊓ F j') : ℝ) - finrank k ↥(F j ⊓ (F j').map (ρ' (s i))) =
        (finrank k ↥(F j' ⊔ (F j).map (ρ' (s i)⁻¹)) : ℝ) - finrank k (F j') := by
      intro i
      have e1 : (F j ⊓ (F j').map (ρ' (s i))).map (ρ' (s i)⁻¹) =
          (F j).map (ρ' (s i)⁻¹) ⊓ F j' := by
        rw [Submodule.map_inf _ (rep_injective' ρ' _), ← Submodule.map_comp, ← Module.End.mul_eq_comp,
          ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id, Submodule.map_id]
      have e2 := finrank_map_of_injective _ (rep_injective' ρ' (s i)⁻¹)
        (F j ⊓ (F j').map (ρ' (s i)))
      rw [e1] at e2
      have e3 := Submodule.finrank_sup_add_finrank_inf_eq (F j') ((F j).map (ρ' (s i)⁻¹))
      rw [finrank_map_of_injective _ (rep_injective' ρ' _), inf_comm] at e3
      rw [inf_eq_left.mpr hle]
      have e2' : (finrank k ↥((F j).map (ρ' (s i)⁻¹) ⊓ F j') : ℝ) =
          finrank k ↥(F j ⊓ (F j').map (ρ' (s i))) := by exact_mod_cast e2
      have e3' : (finrank k ↥(F j' ⊔ (F j).map (ρ' (s i)⁻¹)) : ℝ) +
          finrank k ↥((F j).map (ρ' (s i)⁻¹) ⊓ F j') = finrank k (F j') + finrank k (F j) := by
        exact_mod_cast e3
      linarith
    simp only [hPdef]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    have hsub := finrank_sup_iSup_le (F j') (fun i => (F j).map (ρ' (s i)⁻¹))
    have hre : (⨆ i, (F j).map (ρ' (s i)⁻¹)) = ⨆ i, (F j).map (ρ' (s i)) := by
      have : ∀ i, (F j).map (ρ' (s i)⁻¹) = (F j).map (ρ' (s (σ i))) := fun i => by rw [hσ]
      simp_rw [this]
      exact Equiv.iSup_comp (g := fun i => (F j).map (ρ' (s i))) σ
    rw [hre] at hsub
    have hmono : (finrank k ↥(F j ⊔ ⨆ i, (F j).map (ρ' (s i))) : ℝ) ≤
        finrank k ↥(F j' ⊔ ⨆ i, (F j).map (ρ' (s i))) := by
      exact_mod_cast Submodule.finrank_mono (sup_le_sup_right hle _)
    have hexpj := hexp (F j) (hdim1 j hj) (hdim2 j hj)
    linarith

/-- `K` is unchanged by passing to annihilators and the contragredient action. -/
theorem K_dual {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) (F G : Submodule k V) :
    (finrank k ↥(F.dualAnnihilator ⊓ G.dualAnnihilator) : ℝ) -
        finrank k ↥(F.dualAnnihilator ⊓ G.dualAnnihilator.map (ρ.dual g)) =
      (finrank k ↥(F ⊓ G) : ℝ) - finrank k ↥(F ⊓ G.map (ρ g)) := by
  rw [← dualAnnihilator_map_rep, ← Submodule.dualAnnihilator_sup_eq,
    ← Submodule.dualAnnihilator_sup_eq, finrank_dualAnnihilator, finrank_dualAnnihilator]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq F G
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq F (G.map (ρ g))
  rw [← repE_coe ρ g, LinearEquiv.finrank_map_eq] at h2
  rw [← repE_coe ρ g]
  have h1' : (finrank k ↥(F ⊔ G) : ℝ) + finrank k ↥(F ⊓ G) = finrank k F + finrank k G := by
    exact_mod_cast h1
  have h2' : (finrank k ↥(F ⊔ G.map ((repE ρ g : V ≃ₗ[k] V) : V →ₗ[k] V)) : ℝ) +
      finrank k ↥(F ⊓ G.map ((repE ρ g : V ≃ₗ[k] V) : V →ₗ[k] V)) =
      finrank k F + finrank k G := by exact_mod_cast h2
  linarith

end Flg

end PaperIII
