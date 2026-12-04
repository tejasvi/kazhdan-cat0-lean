import PaperIII.Proofs.CAT0.AngleTriangle
/-!
# B+ library, item 4: the first variation formula (BH II.3.6)

For `w, z ≠ b` in a CAT(0) space, `c = geodPt b w` the geodesic `[b,w]`, `θ = ∠_b(w,z)`:
* `first_variation_lower`: `d(c(t), z) ≥ d(b,z) − t cos θ` for `0 < t ≤ d(b,w)` (exact, from the
  law-of-cosines inequality);
* `first_variation_upper`: for every `ε > 0`, eventually as `t → 0⁺`,
  `d(c(t), z) ≤ d(b,z) − t (cos θ − ε)` (the inequality used for barycentres);
* `first_variation`: `(d(b,z) − d(c(t),z))/t → cos θ` as `t → 0⁺` (BH II.3.6).
-/

namespace PaperIII.CAT0

open Metric Set Filter Topology

variable {X : Type*} [MetricSpace X]

/-- First variation, lower bound (exact). -/
theorem first_variation_lower (hX : IsCAT0 X) {b w z : X} (hw : w ≠ b) (hz : z ≠ b) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (dist b w)) :
    dist b z - t * Real.cos (alexAngle b w z) ≤ dist (geodPt b w t) z := by
  have hs : 0 < dist b z := dist_pos.mpr (Ne.symm hz)
  have hzI : dist b z ∈ Icc (0 : ℝ) (dist b z) := ⟨hs.le, le_rfl⟩
  have hge := alexAngle_le_angF hX hw hz ht ⟨hs, le_rfl⟩
  unfold angF at hge
  have hzz : geodPt b z (dist b z) = z := (isGeod_geodPt hX b z).2.1
  obtain ⟨hb1, hb2⟩ := geodPt_dist_bounds hX ⟨ht.1.le, ht.2⟩ hzI
  rw [hzz] at hge hb1 hb2
  have h := le_dist_of_le_compAngle ht.1 hs hb1 hb2 (alexAngle_nonneg hX hw hz) hge
  have hc2 := Real.cos_sq_le_one (alexAngle b w z)
  have h2 : (dist b z - t * Real.cos (alexAngle b w z)) ^ 2 ≤ dist (geodPt b w t) z ^ 2 := by
    nlinarith [sq_nonneg t]
  by_contra hlt
  push_neg at hlt
  have := pow_lt_pow_left₀ hlt dist_nonneg two_ne_zero
  linarith

/-- First variation, upper bound: for every `ε > 0`, eventually
`d(c(t), z) ≤ d(b,z) − t (cos ∠_b(w,z) − ε)`. -/
theorem first_variation_upper (hX : IsCAT0 X) {b w z : X} (hw : w ≠ b) (hz : z ≠ b) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (geodPt b w t) z ≤ dist b z - t * (Real.cos (alexAngle b w z) - ε) := by
  set θ := alexAngle b w z
  set s := dist b z with hsdef
  have hs : 0 < s := dist_pos.mpr (Ne.symm hz)
  have hDw : 0 < dist b w := dist_pos.mpr (Ne.symm hw)
  set κ := Real.cos θ - ε / 2 with hκ
  set K := max (1 / ε) 2 with hK
  have hK2 : 2 ≤ K := le_max_right _ _
  have hKε : 1 ≤ K * ε := by
    have h := le_max_left (1 / ε) 2
    rw [← hK, div_le_iff₀ hε] at h; linarith
  have hKpos : 0 < K := by linarith
  have hpath : Tendsto (fun t : ℝ => (t, K * t)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
    refine Filter.Tendsto.prodMk tendsto_id ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht => mul_pos hKpos ht⟩
    have h : Tendsto (fun t : ℝ => K * t) (𝓝 0) (𝓝 (K * 0)) :=
      (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul K
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcos : Tendsto (fun t => Real.cos (angF b w z (t, K * t))) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.cos θ)) :=
    (Real.continuous_cos.tendsto θ).comp ((tendsto_angF hX hw hz).comp hpath)
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), κ < Real.cos (angF b w z (t, K * t)) :=
    hcos.eventually (lt_mem_nhds (by rw [hκ]; linarith))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 (min (dist b w) (s / K)) :=
    Ioc_mem_nhdsGT (by positivity)
  filter_upwards [hev1, hev2] with t h1 h2
  have ht0 : 0 < t := h2.1
  have htw : t ≤ dist b w := h2.2.trans (min_le_left _ _)
  have htz : K * t ≤ s := by
    have h := h2.2.trans (min_le_right _ _)
    rw [le_div_iff₀ hKpos] at h; linarith
  have hKt : 0 < K * t := mul_pos hKpos ht0
  have hZz : dist (geodPt b z (K * t)) z = s - K * t :=
    (isGeod_geodPt hX b z).dist_right ⟨hKt.le, htz⟩
  obtain ⟨hb1, hb2⟩ := geodPt_dist_bounds hX ⟨ht0.le, htw⟩ ⟨hKt.le, htz⟩
  have hlaw := cos_compAngle ht0 hKt hb1 hb2
  change κ < Real.cos (compAngle t (K * t) (dist (geodPt b w t) (geodPt b z (K * t)))) at h1
  rw [hlaw, lt_div_iff₀ (by positivity)] at h1
  set d := dist (geodPt b w t) (geodPt b z (K * t))
  have hκ1 : κ ≤ 1 := by have := Real.cos_le_one θ; rw [hκ]; linarith
  have hsq : 1 + K ^ 2 - 2 * K * κ ≤ (K - κ + ε / 2) ^ 2 := by
    nlinarith [sq_nonneg (κ - ε / 2)]
  have hd2 : d ^ 2 ≤ (t * (K - κ + ε / 2)) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
    nlinarith [h1, h3]
  have hpos : 0 ≤ t * (K - κ + ε / 2) := mul_nonneg ht0.le (by linarith)
  have hd : d ≤ t * (K - κ + ε / 2) := le_of_pow_le_pow_left₀ two_ne_zero hpos hd2
  calc dist (geodPt b w t) z ≤ d + dist (geodPt b z (K * t)) z := dist_triangle _ _ _
    _ ≤ t * (K - κ + ε / 2) + (s - K * t) := add_le_add hd hZz.le
    _ = s - t * (Real.cos θ - ε) := by rw [hκ]; ring

/-- **The first variation formula** (BH II.3.6):
`(d(b,z) − d(c(t),z))/t → cos ∠_b(w,z)` as `t → 0⁺`. -/
theorem first_variation (hX : IsCAT0 X) {b w z : X} (hw : w ≠ b) (hz : z ≠ b) :
    Tendsto (fun t => (dist b z - dist (geodPt b w t) z) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.cos (alexAngle b w z))) := by
  have hDw : 0 < dist b w := dist_pos.mpr (Ne.symm hw)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hε : 0 < (Real.cos (alexAngle b w z) - a) / 2 := by linarith
    filter_upwards [first_variation_upper hX hw hz hε, self_mem_nhdsWithin] with t h1 ht
    have ht0 : (0 : ℝ) < t := ht
    rw [lt_div_iff₀ ht0]
    nlinarith
  · filter_upwards [Ioc_mem_nhdsGT hDw] with t ht
    have h1 := first_variation_lower hX hw hz ht
    rw [div_lt_iff₀ ht.1]
    nlinarith [ht.1]

end PaperIII.CAT0
