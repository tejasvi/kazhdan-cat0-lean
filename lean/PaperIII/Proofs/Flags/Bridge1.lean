import PaperIII.Proofs.Flags.Cocycle
import PaperIII.Proofs.Flags.Poincare
import PaperIII.Statements.Sec6b
/-!
# Theorem 6.16(a), Grassmann points (main.tex l.983)

`d(x_W, g x_W)² = 2 δ_W(g)` with `δ_W(g) = dim W − dim(W ∩ gW) ≤ min(j, M−j)`, and
`∑_s δ_W(s) ≥ ε min(j, M−j)` by subadditivity of dimension modulo `W`, applied to `W` in `V`
(if `2j ≤ M`) or to `W^⊥` in `V*` (if `2j > M`), where `δ_{W^⊥} = δ_W`.
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- `ρ g` as a linear equivalence. -/
def repE {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id])

theorem repE_coe {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) :
    (repE ρ g : V →ₗ[k] V) = ρ g := rfl

theorem dual_eq_dualMap {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) :
    (ρ.dual g : Module.Dual k V →ₗ[k] Module.Dual k V) = (ρ g⁻¹).dualMap := rfl

/-- `(gW)^⊥ = g^* W^⊥` for the contragredient action. -/
theorem dualAnnihilator_map_rep {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q)
    (W : Submodule k V) :
    (W.map (ρ g)).dualAnnihilator = W.dualAnnihilator.map (ρ.dual g) := by
  rw [dual_eq_dualMap, ← repE_coe ρ g, dualAnnihilator_map_equiv]
  rfl

variable [FiniteDimensional k V]

/-- Subadditivity of dimension modulo `W`. -/
theorem finrank_sup_iSup_le {I : Type*} [Fintype I] (W : Submodule k V) (U : I → Submodule k V) :
    (finrank k ↥(W ⊔ ⨆ i, U i) : ℝ) - finrank k W ≤
      ∑ i, ((finrank k ↥(W ⊔ U i) : ℝ) - finrank k W) := by
  classical
  have key : ∀ T : Finset I, (finrank k ↥(W ⊔ ⨆ i ∈ T, U i) : ℝ) - finrank k W ≤
      ∑ i ∈ T, ((finrank k ↥(W ⊔ U i) : ℝ) - finrank k W) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : (⨆ i ∈ (∅ : Finset I), U i) = ⊥ := by simp
      rw [e, sup_bot_eq]
      simp
    | insert i₀ T hi₀ ih =>
      rw [Finset.sum_insert hi₀]
      have e : W ⊔ ⨆ i ∈ insert i₀ T, U i = (W ⊔ ⨆ i ∈ T, U i) ⊔ U i₀ := by
        rw [Finset.iSup_insert, sup_left_comm, sup_comm (U i₀)]
      have hWA : W ≤ W ⊔ ⨆ i ∈ T, U i := le_sup_left
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ ⨆ i ∈ T, U i) (W ⊔ U i₀)
      have h2 : (W ⊔ ⨆ i ∈ T, U i) ⊔ (W ⊔ U i₀) = (W ⊔ ⨆ i ∈ T, U i) ⊔ U i₀ := by
        rw [← sup_assoc, sup_eq_left.mpr hWA]
      have h3 : finrank k W ≤ finrank k ↥((W ⊔ ⨆ i ∈ T, U i) ⊓ (W ⊔ U i₀)) :=
        Submodule.finrank_mono (le_inf hWA le_sup_left)
      rw [h2] at h1
      rw [e]
      have h1' : (finrank k ↥((W ⊔ ⨆ i ∈ T, U i) ⊔ U i₀) : ℝ) +
          finrank k ↥((W ⊔ ⨆ i ∈ T, U i) ⊓ (W ⊔ U i₀)) =
          finrank k ↥(W ⊔ ⨆ i ∈ T, U i) + finrank k ↥(W ⊔ U i₀) := by exact_mod_cast h1
      have h3' : (finrank k W : ℝ) ≤ finrank k ↥((W ⊔ ⨆ i ∈ T, U i) ⊓ (W ⊔ U i₀)) := by
        exact_mod_cast h3
      linarith
  have h := key Finset.univ
  have e : (⨆ i ∈ (Finset.univ : Finset I), U i) = ⨆ i, U i := by simp
  rw [e] at h
  exact h

/-- `dim(W + gW) − dim W = dim W − dim(W ∩ gW)` for an automorphism `g`. -/
theorem sup_map_sub (W : Submodule k V) (e : V ≃ₗ[k] V) :
    (finrank k ↥(W ⊔ W.map (e : V →ₗ[k] V)) : ℝ) - finrank k W =
      finrank k W - finrank k ↥(W ⊓ W.map (e : V →ₗ[k] V)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (W.map (e : V →ₗ[k] V))
  rw [LinearEquiv.finrank_map_eq] at h1
  have h1' : (finrank k ↥(W ⊔ W.map (e : V →ₗ[k] V)) : ℝ) +
      finrank k ↥(W ⊓ W.map (e : V →ₗ[k] V)) = finrank k W + finrank k W := by exact_mod_cast h1
  linarith

theorem finrank_dualAnnihilator (W : Submodule k V) :
    (finrank k ↥W.dualAnnihilator : ℝ) = finrank k V - finrank k W := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h' : (finrank k W : ℝ) + finrank k ↥W.dualAnnihilator = finrank k V := by exact_mod_cast h
  linarith

/-- `δ_{W^⊥}(g) = δ_W(g)` for the contragredient action. -/
theorem delta_dual {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) (W : Submodule k V) :
    (finrank k ↥(W.dualAnnihilator ⊔ W.dualAnnihilator.map (ρ.dual g)) : ℝ) -
        finrank k ↥W.dualAnnihilator =
      finrank k W - finrank k ↥(W ⊓ W.map (ρ g)) := by
  rw [← dualAnnihilator_map_rep, ← Subspace.dualAnnihilator_inf_eq, finrank_dualAnnihilator,
    finrank_dualAnnihilator]
  ring

/-- **Theorem 6.16(a), Grassmann points.** -/
theorem bridge_grass {Q : Type*} [Group Q] [Finite Q] {I : Type*} [Finite I] [Nonempty I]
    (s : I → Q) (ρ : Representation k Q V) (ε : ℝ) (hε : 0 < ε)
    (hexp : IsDimExpander ρ s ε) (hexp' : IsDimExpander ρ.dual s ε) (W : Submodule k V)
    (hW0 : W ≠ ⊥) (hW1 : W ≠ ⊤) :
    orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W) ≤ (Nat.card I : ℝ) / ε := by
  cases nonempty_fintype Q
  cases nonempty_fintype I
  set j : ℕ := finrank k W with hj
  set M : ℕ := finrank k V with hM
  have hj1 : 1 ≤ j := by
    by_contra h
    exact hW0 (Submodule.finrank_eq_zero.mp (by omega))
  have hjM : j < M := Submodule.finrank_lt hW1
  set δ : Q → ℝ := fun g => (j : ℝ) - finrank k ↥(W ⊓ W.map (ρ g)) with hδ
  -- the displacement
  have hd : ∀ g, flagDist (grassPoint W) ((grassPoint W).map (ρ g)) ^ 2 = 2 * δ g := by
    intro g
    have e : (grassPoint W).map (ρ g) = grassPoint (W.map (ρ g)) := by
      rw [← repE_coe ρ g, grassPoint_map]
    rw [e, flagDist_sq (isWFlag_grassPoint W) (isWFlag_grassPoint _),
      cor_grass_i k V W (W.map (ρ g)) (by rw [← repE_coe ρ g, LinearEquiv.finrank_map_eq])]
  -- `δ ≤ min(j, M − j)`
  set μ : ℝ := min (j : ℝ) ((M : ℝ) - j) with hμ
  have hμpos : 0 < μ := by
    rw [hμ, lt_min_iff]
    constructor
    · exact_mod_cast hj1
    · have : (j : ℝ) < M := by exact_mod_cast hjM
      linarith
  have hδle : ∀ g, δ g ≤ μ := by
    intro g
    have h1 := sup_map_sub W (repE ρ g)
    rw [repE_coe] at h1
    have h2 : (finrank k ↥(W ⊔ W.map (ρ g)) : ℝ) ≤ M := by
      exact_mod_cast Submodule.finrank_le _
    have h3 : (0 : ℝ) ≤ finrank k ↥(W ⊓ W.map (ρ g)) := Nat.cast_nonneg _
    rw [hμ, le_min_iff]
    constructor <;> simp only [hδ] <;> linarith
  -- `∑_s δ(s) ≥ ε min(j, M − j)`
  have hsum : ε * μ ≤ ∑ i, δ (s i) := by
    rcases le_or_gt (2 * j) M with h2j | h2j
    · have hexpW := hexp W hj1 h2j
      have hsub := finrank_sup_iSup_le W (fun i => W.map (ρ (s i)))
      have hterm : ∀ i, (finrank k ↥(W ⊔ W.map (ρ (s i))) : ℝ) - finrank k W = δ (s i) := by
        intro i
        have h1 := sup_map_sub W (repE ρ (s i))
        rw [repE_coe] at h1
        rw [h1]
      simp_rw [hterm] at hsub
      have hμj : μ ≤ j := min_le_left _ _
      have : ε * μ ≤ ε * j := mul_le_mul_of_nonneg_left hμj hε.le
      linarith
    · set W' := W.dualAnnihilator
      have hW'dim : (finrank k W' : ℝ) = M - j := finrank_dualAnnihilator W
      have hW'1 : 1 ≤ finrank k W' := by
        have : (1 : ℝ) ≤ finrank k W' := by
          rw [hW'dim]
          have : (j : ℝ) + 1 ≤ M := by exact_mod_cast hjM
          linarith
        exact_mod_cast this
      have hW'2 : 2 * finrank k W' ≤ finrank k (Module.Dual k V) := by
        have : (2 : ℝ) * finrank k W' ≤ finrank k (Module.Dual k V) := by
          rw [hW'dim, Subspace.dual_finrank_eq]
          have : (M : ℝ) < 2 * j := by exact_mod_cast h2j
          linarith
        exact_mod_cast this
      have hexpW := hexp' W' hW'1 hW'2
      have hsub := finrank_sup_iSup_le W' (fun i => W'.map (ρ.dual (s i)))
      have hterm : ∀ i, (finrank k ↥(W' ⊔ W'.map (ρ.dual (s i))) : ℝ) - finrank k W' = δ (s i) :=
        fun i => delta_dual ρ (s i) W
      simp_rw [hterm] at hsub
      have hμj : μ ≤ M - j := min_le_right _ _
      have : ε * μ ≤ ε * (M - j) := mul_le_mul_of_nonneg_left hμj hε.le
      rw [hW'dim] at hexpW
      linarith
  -- the ratio
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  unfold orbitRatio
  simp_rw [hd]
  rw [Nat.card_eq_fintype_card, avg_mul, avg_mul, avg_eq_sum, avg_eq_sum]
  have hnum : (∑ g, δ g) / Fintype.card Q ≤ μ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc ∑ g, δ g ≤ ∑ _g : Q, μ := Finset.sum_le_sum fun g _ => hδle g
      _ = μ * Fintype.card Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hden : ε * μ / Fintype.card I ≤ (∑ i, δ (s i)) / Fintype.card I :=
    div_le_div_of_nonneg_right hsum hI.le
  have hdpos : 0 < ε * μ / Fintype.card I := div_pos (mul_pos hε hμpos) hI
  rw [mul_div_mul_left _ _ two_ne_zero]
  calc (∑ g, δ g) / Fintype.card Q / ((∑ i, δ (s i)) / Fintype.card I)
      ≤ μ / (ε * μ / Fintype.card I) := by
        apply div_le_div₀ hμpos.le hnum hdpos hden
    _ = (Fintype.card I : ℝ) / ε := by
        field_simp

end Flg

end PaperIII
