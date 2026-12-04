import PaperIII.Proofs.Unconditional
import PaperIII.Proofs.Bplus.Assembly
import PaperIII.Proofs.Flags.Poincare
import PaperIII.Proofs.Flags.Bridge1
import PaperIII.Statements.SecExtra
/-!
# Corollary 6.17 (`cor:bridge`)

Hadamard expanders are dimension expanders over every field (main.tex l.997–1003): if
`γ_Had(Cay(Q,S)) ≤ γ`, every irreducible `k[Q]`-module `V` of dimension `≥ 2` is a
`1/(2γ)`-dimension expander. Otherwise some `W` with `1 ≤ dim W ≤ M/2` has
`∂_S W < dim W/(2γ)`; for `ε` strictly between `∂_S W/dim W` and `1/(2γ)` (so `ε > 0`, which
also covers `∂_S W = 0`), Theorem 6.16(b) (`thm_bridge_b_rel`, unconditional by `H_VB_holds`)
gives `R(x_W) ≥ 1/(2ε) > γ`, while Lemma 2.1(i) and `γ_Had ≥ γ(·, 𝒱)` give
`R(x_W) ≤ γ(Cay(Q,S), 𝒱(V)) ≤ γ_Had ≤ γ`.
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The action of `Q` on `𝒱(V)` by transport of frames. -/
def vbRep {Q : Type*} [Group Q] (ρ : Representation k Q V) : Q →* Equiv.Perm (VB k V) where
  toFun g :=
    { toFun := fun x => ⟨x.1.map (ρ g), isWFlag_map (repE ρ g) x.2⟩
      invFun := fun x => ⟨x.1.map (ρ g⁻¹), isWFlag_map (repE ρ g⁻¹) x.2⟩
      left_inv := fun x => Subtype.ext (by
        show (x.1.map (ρ g)).map (ρ g⁻¹) = x.1
        rw [map_map, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        exact map_id x.1)
      right_inv := fun x => Subtype.ext (by
        show (x.1.map (ρ g⁻¹)).map (ρ g) = x.1
        rw [map_map, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        exact map_id x.1) }
  map_one' := Equiv.ext fun x => Subtype.ext (by
    show x.1.map (ρ 1) = x.1
    rw [map_one]
    exact map_id x.1)
  map_mul' := fun g h => Equiv.ext fun x => Subtype.ext (by
    show x.1.map (ρ (g * h)) = (x.1.map (ρ h)).map (ρ g)
    rw [map_map, map_mul, Module.End.mul_eq_comp])

theorem vbRep_dist {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) (x y : VB k V) :
    VB.dist (vbRep ρ g x) (vbRep ρ g y) = VB.dist x y :=
  flagDist_map _ (repE ρ g).injective x.1 y.1

end Flg

/-- **Corollary 6.17** (main.tex l.997–1003): Hadamard expanders are dimension expanders over
every field. -/
theorem cor_bridge : stmt_cor_bridge := by
  intro Q _ _ I _ _ s hsymm hgen γ hγ k _ V _ _ _ ρ hirr hM W hW1 hW2
  set j : ℝ := (finrank k W : ℝ) with hj
  set D : ℝ := (finrank k ↥(W ⊔ ⨆ i, W.map (ρ (s i))) : ℝ) - finrank k W with hD
  have hj1 : (1 : ℝ) ≤ j := by
    rw [hj]
    exact_mod_cast hW1
  have hD0 : 0 ≤ D := by
    have h := Submodule.finrank_mono (le_sup_left : W ≤ W ⊔ ⨆ i, W.map (ρ (s i)))
    have h' : (finrank k W : ℝ) ≤ (finrank k ↥(W ⊔ ⨆ i, W.map (ρ (s i))) : ℝ) := by
      exact_mod_cast h
    rw [hD]
    linarith
  by_contra hcon
  push Not at hcon
  -- `γ > 0`, since otherwise `1/(2γ) ≤ 0`
  have hγpos : 0 < γ := by
    by_contra hγ0
    push Not at hγ0
    have h1 : 1 / (2 * γ) ≤ 0 := by
      rcases eq_or_lt_of_le hγ0 with h | h
      · rw [h]
        simp
      · exact (div_neg_of_pos_of_neg one_pos (by linarith)).le
    nlinarith
  -- `ε` strictly between `∂W/dim W` and `1/(2γ)`
  have hDj : D / j < 1 / (2 * γ) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  set ε : ℝ := (D / j + 1 / (2 * γ)) / 2 with hε
  have hDj0 : 0 ≤ D / j := div_nonneg hD0 (by linarith)
  have hεpos : 0 < ε := by linarith
  have hεlt : ε < 1 / (2 * γ) := by linarith
  have hDle : D ≤ ε * j := by
    have h : D / j ≤ ε := by linarith
    rwa [div_le_iff₀ (by linarith)] at h
  -- Theorem 6.16(b): `R(x_W) ≥ 1/(2ε) > γ`
  have hb := thm_bridge_b_rel H_VB_holds k Q I s hsymm hgen V ρ hM hirr W ε hW1 hW2 hDle
  have hγlt : γ < 1 / (2 * ε) := by
    rw [lt_div_iff₀ (by positivity)]
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * γ)).mp hεlt
    linarith
  -- Lemma 2.1(i) on `𝒱(V)`, and `γ_Had ≥ γ(·, 𝒱(V))`
  let x0 : VB k V := ⟨grassPoint W, Flg.isWFlag_grassPoint W⟩
  have hR : orbitRatio s (fun g => Flg.vbRep ρ g) VB.dist x0 =
      orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W) := rfl
  have hden : avg (fun i : I => VB.dist x0 (Flg.vbRep ρ (s i) x0) ^ 2) ≠ 0 := by
    intro h0
    have h1 : orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W) = 0 := by
      rw [← hR]
      unfold orbitRatio
      rw [h0, div_zero]
    rw [h1] at hb
    have : 0 < 1 / (2 * ε) := by positivity
    linarith
  have hL := lem_poincare_basic_i Q I s hsymm (VB k V) VB.dist (Flg.vbRep ρ)
    (Flg.vbRep_dist ρ) x0 hden
  have hG := gammaHad_ge_VB.1 Q I s k V hM
  have hchain : ENNReal.ofReal (orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W)) ≤
      ENNReal.ofReal γ := by
    rw [← hR]
    exact hL.trans (hG.trans hγ)
  have hRle : orbitRatio s (fun g x => x.map (ρ g)) flagDist (grassPoint W) ≤ γ :=
    (ENNReal.ofReal_le_ofReal_iff hγpos.le).mp hchain
  linarith

end PaperIII
