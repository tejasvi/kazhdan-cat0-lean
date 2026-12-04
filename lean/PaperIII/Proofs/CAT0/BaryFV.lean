import PaperIII.Proofs.CAT0.Log
/-!
# B+ assembly 4: the first variation at a barycentre (main.tex l.240–244)

If `β` is the barycentre of the uniform measure on `z : V → X` (`X` CAT(0)) and `x ≠ β`, then
`∑_v d(β, z_v) cos ∠_β(x, z_v) ≤ 0`. Proof: along the geodesic `c` from `β` to `x`,
`d(c(t), z_v) ≤ d(β, z_v) − t (cos ∠_β(x,z_v) − ε)` eventually (`first_variation_upper`), and
`d(c(t), β) = t`; minimality of `β` gives `2 ∑_v d(β,z_v)(cos ∠ − ε) ≤ t E` for small `t > 0`.
-/

namespace PaperIII

namespace CAT0

open Metric Set Filter Topology

variable {X : Type*} [MetricSpace X]

theorem isBarycentre_sum_le {V : Type*} [Fintype V] [Nonempty V] {z : V → X} {β : X}
    (h : IsBarycentre z β) (y : X) : ∑ v, dist β (z v) ^ 2 ≤ ∑ v, dist y (z v) ^ 2 := by
  have h1 := h y
  unfold avg at h1
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h1
  have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  exact (div_le_div_iff_of_pos_right hpos).mp h1

/-- **First variation at a barycentre.** -/
theorem sum_dist_cos_le_zero (hX : IsCAT0 X) {V : Type*} [Fintype V] [Nonempty V] {z : V → X}
    {β : X} (hβ : IsBarycentre z β) {x : X} (hx : x ≠ β) :
    ∑ v, dist β (z v) * Real.cos (alexAngle β x (z v)) ≤ 0 := by
  classical
  set a : V → ℝ := fun v => dist β (z v) with ha
  set k : V → ℝ := fun v => Real.cos (alexAngle β x (z v)) with hk
  have hDx : 0 < dist β x := dist_pos.mpr (Ne.symm hx)
  have key : ∀ ε > 0, ∑ v, a v * (k v - ε) ≤ 0 := by
    intro ε hε
    have hev : ∀ v, ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (geodPt β x t) (z v) ^ 2 ≤
        a v ^ 2 - 2 * t * (a v * (k v - ε)) + t ^ 2 * ((k v - ε) ^ 2 + 1) := by
      intro v
      by_cases hzv : z v = β
      · filter_upwards [Ioc_mem_nhdsGT hDx] with t ht
        have hd : dist (geodPt β x t) (z v) = t := by
          rw [hzv, dist_comm]; exact (isGeod_geodPt hX β x).dist_left ⟨ht.1.le, ht.2⟩
        have ha0 : a v = 0 := by simp [ha, hzv]
        rw [hd, ha0]
        nlinarith [sq_nonneg (k v - ε), sq_nonneg t]
      · have hapos : 0 < a v := dist_pos.mpr (Ne.symm hzv)
        have h1 := first_variation_upper hX hx hzv hε
        have hlin : Tendsto (fun t : ℝ => a v - t * (k v - ε)) (𝓝[>] (0 : ℝ))
            (𝓝 (a v - 0 * (k v - ε))) :=
          tendsto_const_nhds.sub
            (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const _)
        rw [zero_mul, sub_zero] at hlin
        have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a v - t * (k v - ε) :=
          hlin.eventually (lt_mem_nhds hapos)
        filter_upwards [h1, h2] with t ht1 ht2
        have h3 := pow_le_pow_left₀ dist_nonneg ht1 2
        change dist (geodPt β x t) (z v) ^ 2 ≤ _ at h3 ⊢
        nlinarith [h3, sq_nonneg t]
    have hall := Filter.eventually_all.2 hev
    set B := ∑ v, a v * (k v - ε) with hB
    set E := ∑ v, ((k v - ε) ^ 2 + 1) with hE
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * B ≤ t * E := by
      filter_upwards [hall, self_mem_nhdsWithin] with t ht htpos
      have htpos' : (0 : ℝ) < t := htpos
      have hmin := isBarycentre_sum_le hβ (geodPt β x t)
      have hsum : ∑ v, dist (geodPt β x t) (z v) ^ 2 ≤
          ∑ v, (a v ^ 2 - 2 * t * (a v * (k v - ε)) + t ^ 2 * ((k v - ε) ^ 2 + 1)) :=
        Finset.sum_le_sum fun v _ => ht v
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← hB, ← hE] at hsum
      have h4 : ∑ v, dist β (z v) ^ 2 = ∑ v, a v ^ 2 := rfl
      have h5 : 2 * t * B ≤ t ^ 2 * E := by linarith
      have h6 : t * (2 * B) ≤ t * (t * E) := by nlinarith [h5]
      exact le_of_mul_le_mul_left h6 htpos'
    have hlim : Tendsto (fun t : ℝ => t * E) (𝓝[>] (0 : ℝ)) (𝓝 (0 * E)) :=
      ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at hlim
    have := ge_of_tendsto hlim hbound
    linarith
  by_contra hS
  push_neg at hS
  set S := ∑ v, a v * k v with hSdef
  set A := ∑ v, a v with hAdef
  have hA : 0 ≤ A := Finset.sum_nonneg fun v _ => dist_nonneg
  have hε : 0 < S / (2 * (A + 1)) := by positivity
  have h1 := key _ hε
  have e : ∑ v, a v * (k v - S / (2 * (A + 1))) = S - S / (2 * (A + 1)) * A := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← hSdef, ← hAdef]; ring
  rw [e] at h1
  have h2 : S / (2 * (A + 1)) * A < S := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end CAT0

universe u

/-- **First variation at a barycentre** (auxiliary fact, main.tex l.240–244). -/
theorem bary_first_variation : stmt_bary_first_variation.{u} := by
  intro X _ hX V _ _ z β hβ x hx
  have := Fintype.ofFinite V
  rw [finsum_eq_sum_of_fintype]
  exact CAT0.sum_dist_cos_le_zero hX.2 hβ hx

end PaperIII
