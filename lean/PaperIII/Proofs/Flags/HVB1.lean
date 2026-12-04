import PaperIII.Proofs.Flags.Guards
import PaperIII.Defs.Geometry
/-!
# `𝒱(V)` is a geodesic metric space (towards `H_VB`, Prop 4.1)

`d_flag` is a metric on `𝒱(V)` (`Flg.flagDist_metric`), and two points are joined by the straight
segment of a common apartment, which is a geodesic by the distance formula (Lemma 4.2(i)).
-/

namespace PaperIII

open Module

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The metric space structure of `𝒱(V)`, with `dist = d_flag`. -/
@[instance_reducible]
noncomputable def vbMetric : MetricSpace (VB k V) where
  dist := VB.dist
  dist_self x := (flagDist_eq_zero_iff x.2 x.2).mpr rfl
  dist_comm x y := by
    show flagDist x.1 y.1 = flagDist y.1 x.1
    rw [flagDist, flagDist, flagDistSq_comm x.2 y.2]
  dist_triangle x y z := flagDist_triangle x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h := Subtype.ext ((flagDist_eq_zero_iff x.2 y.2).mp h)

attribute [local instance] vbMetric

theorem vb_dist_eq (x y : VB k V) : dist x y = VB.dist x y := rfl

theorem vb_dist_frame {x y : VB k V} {b : Basis (Fin (finrank k V)) k V}
    {lam mu : Fin (finrank k V) → ℝ} (ex : x.1 = flagOfFrame b lam)
    (ey : y.1 = flagOfFrame b mu) : dist x y = Real.sqrt (∑ i, (lam i - mu i) ^ 2) := by
  rw [vb_dist_eq, VB.dist, flagDist, ex, ey, flagDistSq_flagOfFrame]

/-- **`𝒱(V)` is a geodesic space**: the straight segment of a common apartment. -/
theorem vb_geodesic : IsGeodesicSpace (VB k V) := by
  intro x y
  obtain ⟨b, lam, mu, ex, ey, hl, hm⟩ := exists_common_frame x.2 y.2
  by_cases hD0 : dist x y = 0
  · have hxy : x = y := dist_eq_zero.mp hD0
    refine ⟨fun _ => x, rfl, hxy, ?_⟩
    intro s hs t ht
    rw [hD0] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [hs0, ht0, dist_self, sub_zero, abs_zero]
  · set D := dist x y with hD
    have hDpos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
    have hDf : D = Real.sqrt (∑ i, (lam i - mu i) ^ 2) := vb_dist_frame ex ey
    let p : ℝ → Fin (finrank k V) → ℝ := fun s i => lam i + s / D * (mu i - lam i)
    have hps : ∀ s, ∑ i, p s i = 0 := by
      intro s
      simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hl, hm]
      ring
    let c : ℝ → VB k V := fun s => ⟨flagOfFrame b (p s), isWFlag_flagOfFrame b _ (hps s)⟩
    refine ⟨c, ?_, ?_, ?_⟩
    · apply Subtype.ext
      show flagOfFrame b (p 0) = x.1
      rw [ex]
      congr 1
      funext i
      simp [p]
    · apply Subtype.ext
      show flagOfFrame b (p D) = y.1
      rw [ey]
      congr 1
      funext i
      simp only [p, div_self hD0]
      ring
    · intro s _ t _
      rw [vb_dist_frame (x := c s) (y := c t) rfl rfl]
      have e : ∑ i, (p s i - p t i) ^ 2 = ((s - t) / D) ^ 2 * ∑ i, (lam i - mu i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [p]
        ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← hDf, abs_div,
        abs_of_pos hDpos, div_mul_cancel₀ _ hDpos.ne']

end Flg

end PaperIII
