import PaperIII.Proofs.Flags.CommonFrame
/-!
# Transport of filtrations by linear maps; `GL(V)` acts isometrically

* `Flg.nmult_map`, `Flg.flagDistSq_map`: injective linear maps preserve `n(s,t)` and `d_flag`.
* `Flg.isWFlag_map`: linear equivalences preserve weighted flags.
* `vb_glIsometric` (the elementary part of Prop 4.1).
* Symmetry and nonnegativity of `d_flag²` on weighted flags.
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {V' : Type*} [AddCommGroup V'] [Module k V']

theorem map_gt (f : V →ₗ[k] V') (x : Filt k V) (s : ℝ) :
    (x.map f).gt s = (x.gt s).map f := by
  simp only [Filt.gt, Filt.map, Submodule.map_iSup]

theorem finrank_map_of_injective (f : V →ₗ[k] V') (hf : Function.Injective f)
    (p : Submodule k V) : finrank k ↥(p.map f) = finrank k p :=
  (Submodule.equivMapOfInjective f hf p).finrank_eq.symm

theorem finrank_map_inf (f : V →ₗ[k] V') (hf : Function.Injective f) (A B : Submodule k V) :
    finrank k ↥(A.map f ⊓ B.map f) = finrank k ↥(A ⊓ B) := by
  rw [← Submodule.map_inf f hf, finrank_map_of_injective f hf]

theorem nmult_map (f : V →ₗ[k] V') (hf : Function.Injective f) (x y : Filt k V) (s t : ℝ) :
    (x.map f).nmult (y.map f) s t = x.nmult y s t := by
  unfold Filt.nmult
  rw [map_gt, map_gt]
  show ((finrank k ↥((x s).map f ⊓ (y t).map f) : ℤ) -
      finrank k ↥((x.gt s).map f ⊓ (y t).map f) - finrank k ↥((x s).map f ⊓ (y.gt t).map f) +
      finrank k ↥((x.gt s).map f ⊓ (y.gt t).map f)) = _
  rw [finrank_map_inf f hf, finrank_map_inf f hf, finrank_map_inf f hf, finrank_map_inf f hf]

theorem flagDistSq_map (f : V →ₗ[k] V') (hf : Function.Injective f) (x y : Filt k V) :
    flagDistSq (x.map f) (y.map f) = flagDistSq x y := by
  unfold flagDistSq
  simp_rw [nmult_map f hf]

theorem mult_map (f : V →ₗ[k] V') (hf : Function.Injective f) (x : Filt k V) (s : ℝ) :
    (x.map f).mult s = x.mult s := by
  unfold Filt.mult
  rw [map_gt]
  show finrank k ↥((x s).map f) - finrank k ↥((x.gt s).map f) = _
  rw [finrank_map_of_injective f hf, finrank_map_of_injective f hf]

theorem isWFlag_map (e : V ≃ₗ[k] V') {x : Filt k V} (hx : IsWFlag x) :
    IsWFlag (x.map (e : V →ₗ[k] V')) := by
  refine ⟨fun s t h => Submodule.map_mono (hx.anti h), fun s => ?_, ?_, ?_, ?_⟩
  · obtain ⟨ε, hε, h⟩ := hx.leftCont s
    refine ⟨ε, hε, fun t h1 h2 => ?_⟩
    show (x t).map (e : V →ₗ[k] V') = (x s).map (e : V →ₗ[k] V')
    rw [h t h1 h2]
  · obtain ⟨a, ha⟩ := hx.eventually_top
    refine ⟨a, fun s hs => ?_⟩
    show (x s).map (e : V →ₗ[k] V') = ⊤
    rw [ha s hs, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨c, hc⟩ := hx.eventually_bot
    refine ⟨c, fun s hs => ?_⟩
    show (x s).map (e : V →ₗ[k] V') = ⊥
    rw [hc s hs, Submodule.map_bot]
  · simp_rw [mult_map (e : V →ₗ[k] V') e.injective]
    exact hx.trace_zero

theorem flagDist_map (f : V →ₗ[k] V') (hf : Function.Injective f) (x y : Filt k V) :
    flagDist (x.map f) (y.map f) = flagDist x y := by
  unfold flagDist
  rw [flagDistSq_map f hf]

theorem map_map (f : V →ₗ[k] V) (g : V →ₗ[k] V) (x : Filt k V) :
    (x.map g).map f = x.map (f.comp g) := by
  funext s
  simp only [Filt.map, Submodule.map_comp]

theorem map_id (x : Filt k V) : x.map (LinearMap.id : V →ₗ[k] V) = x := by
  funext s
  simp only [Filt.map, Submodule.map_id]

variable [FiniteDimensional k V]

theorem flagDistSq_nonneg {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) :
    0 ≤ flagDistSq x y := by
  obtain ⟨b, lam, mu, ex, ey, -, -⟩ := exists_common_frame hx hy
  rw [ex, ey, flagDistSq_flagOfFrame]
  positivity

theorem flagDistSq_comm {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) :
    flagDistSq x y = flagDistSq y x := by
  obtain ⟨b, lam, mu, ex, ey, -, -⟩ := exists_common_frame hx hy
  rw [ex, ey, flagDistSq_flagOfFrame, flagDistSq_flagOfFrame]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem flagDist_sq {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) :
    flagDist x y ^ 2 = flagDistSq x y :=
  Real.sq_sqrt (flagDistSq_nonneg hx hy)

end Flg

/-- **`GL(V)` acts isometrically by transport of frames** (elementary part of Prop 4.1). -/
theorem vb_glIsometric : stmt_vb_glIsometric := by
  intro k _ V _ _ _ g x y hx _
  exact ⟨Flg.isWFlag_map g hx, Flg.flagDist_map _ g.injective x y⟩

end PaperIII
