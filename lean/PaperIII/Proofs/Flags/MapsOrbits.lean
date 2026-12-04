import PaperIII.Proofs.Flags.Poincare
import PaperIII.Proofs.Flags.Transport
import PaperIII.Statements.Sec6b
/-!
# Proposition 6.24 (maps = orbits, main.tex l.1105–1113)

* Direct sums `Filt.pi` of weighted flags: the direct sum of frame points is the frame point of
  the product basis (`Flg.pi_flagOfFrame`), hence a weighted flag, and
  `d(⊕ y_g, ⊕ z_g)² = ∑_g d(y_g, z_g)²` (`Flg.flagDistSq_pi`).
* The right regular action permutes the summands (`Flg.pi_map_rightRegAct`).
* Conversely, orbit maps are maps (transported to `k^M` by a linear isomorphism).
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

section Pi

variable {J : Type*} [Fintype J]

theorem pi_flagOfFrame {ι : J → Type*} (b : ∀ g, Basis (ι g) k V) (lam : ∀ g, ι g → ℝ) :
    Filt.pi (fun g => flagOfFrame (b g) (lam g)) =
      flagOfFrame (Pi.basis b) (fun gi => lam gi.1 gi.2) := by
  funext s
  ext v
  simp only [Filt.pi, Submodule.mem_pi, Set.mem_univ, true_implies, flagOfFrame_apply,
    Basis.mem_span_image]
  constructor
  · intro h gi hgi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Pi.basis_repr] at hgi
    exact h gi.1 (by rw [Finset.mem_coe, Finsupp.mem_support_iff]; exact hgi)
  · intro h g i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hi
    exact h (show (⟨g, i⟩ : Σ g, ι g) ∈ (↑((Pi.basis b).repr v).support : Set (Σ g, ι g)) by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Pi.basis_repr]; exact hi)

variable [FiniteDimensional k V]

theorem isWFlag_pi {y : J → Filt k V} (hy : ∀ g, IsWFlag (y g)) : IsWFlag (Filt.pi y) := by
  choose b lam mu ey _ hl _ using fun g => exists_common_frame (hy g) (hy g)
  have e : y = fun g => flagOfFrame (b g) (lam g) := funext ey
  rw [e, pi_flagOfFrame]
  apply isWFlag_flagOfFrame
  rw [Fintype.sum_sigma]
  exact Finset.sum_eq_zero fun g _ => hl g

theorem flagDistSq_pi {y z : J → Filt k V} (hy : ∀ g, IsWFlag (y g)) (hz : ∀ g, IsWFlag (z g)) :
    flagDistSq (Filt.pi y) (Filt.pi z) = ∑ g, flagDistSq (y g) (z g) := by
  choose b lam mu ey ez _ _ using fun g => exists_common_frame (hy g) (hz g)
  have e1 : y = fun g => flagOfFrame (b g) (lam g) := funext ey
  have e2 : z = fun g => flagOfFrame (b g) (mu g) := funext ez
  rw [e1, e2, pi_flagOfFrame, pi_flagOfFrame, flagDistSq_flagOfFrame, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun g _ => (flagDistSq_flagOfFrame (b g) (lam g) (mu g)).symm

end Pi

theorem pi_map_rightRegAct {Q : Type*} [Group Q] (M : ℕ) (y : Q → Filt k (Fin M → k)) (h : Q) :
    (Filt.pi y).map (rightRegAct k M h) = Filt.pi (fun g => y (g * h)) := by
  funext s
  ext w
  simp only [Filt.map, Filt.pi, Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, true_implies,
    rightRegAct]
  constructor
  · rintro ⟨v, hv, rfl⟩ g
    exact hv (g * h)
  · intro hw
    refine ⟨fun g => w (g * h⁻¹), fun g => ?_, ?_⟩
    · have h1 := hw (g * h⁻¹)
      rwa [mul_assoc, inv_mul_cancel, mul_one] at h1
    · funext g
      show w (g * h * h⁻¹) = w g
      rw [mul_assoc, mul_inv_cancel, mul_one]

/-- The representation `ρ` as an action on all filtrations by transport. -/
def repAct {Q : Type*} [Group Q] (ρ : Representation k Q V) : Q →* Equiv.Perm (Filt k V) where
  toFun g :=
    { toFun := fun y => y.map (ρ g)
      invFun := fun y => y.map (ρ g⁻¹)
      left_inv := fun y => by
        show (y.map (ρ g)).map (ρ g⁻¹) = y
        rw [map_map, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_eq_id, map_id]
      right_inv := fun y => by
        show (y.map (ρ g⁻¹)).map (ρ g) = y
        rw [map_map, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_eq_id, map_id] }
  map_one' := Equiv.ext fun y => by
    show y.map (ρ 1) = y
    rw [map_one, Module.End.one_eq_id, map_id]
  map_mul' := fun g h => Equiv.ext fun y => by
    show y.map (ρ (g * h)) = (y.map (ρ h)).map (ρ g)
    rw [map_map, map_mul, Module.End.mul_eq_comp]

theorem repAct_apply {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) (y : Filt k V) :
    repAct ρ g y = y.map (ρ g) := rfl

theorem rep_injective {Q : Type*} [Group Q] (ρ : Representation k Q V) (g : Q) :
    Function.Injective (ρ g) := by
  intro u v huv
  have := congrArg (ρ g⁻¹) huv
  rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply, Module.End.one_apply] at this

end Flg

/-- **Proposition 6.24** (maps = orbits, main.tex l.1107–1108). -/
theorem prop_maps_orbits : stmt_prop_maps_orbits := by
  intro k _ Q _ _ I _ _ s _ _
  cases nonempty_fintype Q
  cases nonempty_fintype I
  refine ⟨fun M f => ?_, fun V _ _ _ ρ x hx => ?_⟩
  · -- maps give orbits
    set x : Filt k (Q → Fin M → k) := Filt.pi (fun g => (f g).1) with hxdef
    have hfw : ∀ g, IsWFlag (f g).1 := fun g => (f g).2
    have hx : IsWFlag x := Flg.isWFlag_pi hfw
    have hmap : ∀ h, x.map (rightRegAct k M h) = Filt.pi (fun g => (f (g * h)).1) :=
      fun h => Flg.pi_map_rightRegAct M (fun g => (f g).1) h
    have hxh : ∀ h, IsWFlag (x.map (rightRegAct k M h)) := fun h => by
      rw [hmap]
      exact Flg.isWFlag_pi fun g => (f (g * h)).2
    have hdist : ∀ h, flagDistSq x (x.map (rightRegAct k M h)) =
        ∑ g, flagDistSq (f g).1 (f (g * h)).1 := fun h => by
      rw [hmap]
      exact Flg.flagDistSq_pi hfw fun g => (f (g * h)).2
    refine ⟨x, hx, fun h => by rw [hdist h, finsum_eq_sum_of_fintype], ?_⟩
    -- the ratios
    set a : Q → Q → ℝ := fun u v => flagDistSq (f u).1 (f v).1 with ha
    have hd2 : ∀ u v, VB.dist (f u) (f v) ^ 2 = a u v := fun u v => Flg.flagDist_sq (f u).2 (f v).2
    have hQ : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnum : avg (fun h => flagDist x (x.map (rightRegAct k M h)) ^ 2) =
        Fintype.card Q * pairEnergy VB.dist f := by
      simp_rw [Flg.flagDist_sq hx (hxh _), hdist]
      unfold pairEnergy
      rw [Flg.avg_eq_sum, Flg.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
      simp_rw [hd2]
      rw [Finset.sum_comm]
      have hre : ∀ g : Q, ∑ h, a g (g * h) = ∑ v, a g v := fun g =>
        Equiv.sum_comp (Equiv.mulLeft g) (fun v => a g v)
      rw [Finset.sum_congr rfl fun g _ => hre g]
      field_simp
    have hden : avg (fun i => flagDist x (x.map (rightRegAct k M (s i))) ^ 2) =
        Fintype.card Q * arcEnergy (cayArc s) VB.dist f := by
      simp_rw [Flg.flagDist_sq hx (hxh _), hdist]
      unfold arcEnergy
      rw [Flg.avg_eq_sum, Flg.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
      simp only [cayArc]
      simp_rw [hd2]
      rw [Finset.sum_comm]
      have hI : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      rfl
    unfold orbitRatio poincareRatio
    rw [Flg.avg_eq_sum, Flg.avg_eq_sum, ← Flg.avg_eq_sum, ← Flg.avg_eq_sum, hnum, hden]
    exact mul_div_mul_left _ _ hQ
  · -- orbits are maps
    let M := finrank k V
    let e : V ≃ₗ[k] (Fin M → k) := (Module.finBasis k V).equivFun
    have hxg : ∀ g, IsWFlag (x.map (ρ g)) := fun g => by
      have := Flg.isWFlag_map (LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
        (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_eq_id])
        (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_eq_id])) hx
      exact this
    let f : Q → VB k (Fin M → k) := fun g =>
      ⟨(x.map (ρ g)).map (e : V →ₗ[k] (Fin M → k)), Flg.isWFlag_map e (hxg g)⟩
    refine ⟨M, f, ?_⟩
    have hfd : ∀ u v, VB.dist (f u) (f v) = flagDist (Flg.repAct ρ u x) (Flg.repAct ρ v x) :=
      fun u v => Flg.flagDist_map _ e.injective _ _
    have hd : ∀ g y z, flagDist (Flg.repAct ρ g y) (Flg.repAct ρ g z) = flagDist y z :=
      fun g y z => Flg.flagDist_map _ (Flg.rep_injective ρ g) y z
    have hP : pairEnergy VB.dist f = pairEnergy flagDist (fun g => Flg.repAct ρ g x) := by
      unfold pairEnergy
      simp_rw [hfd]
    have hA : arcEnergy (cayArc s) VB.dist f =
        arcEnergy (cayArc s) flagDist (fun g => Flg.repAct ρ g x) := by
      unfold arcEnergy
      simp_rw [hfd]
    unfold poincareRatio orbitRatio
    rw [hP, hA, Flg.orbit_pairEnergy flagDist (Flg.repAct ρ) hd x,
      Flg.orbit_arcEnergy s flagDist (Flg.repAct ρ) hd x]
    rfl

end PaperIII
