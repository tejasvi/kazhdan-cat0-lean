import Mathlib
/-!
# B+ phase 2: the real inequalities behind Lemma 5.14 (power maps on Euclidean cones)

With `A = r² + s² − 2rs c` (the squared cone distance, `c = cos θ`, `θ = min(∠, π)`), and
`u = (1 − c)/2 ∈ [0,1]`, so that `A = (r − s)² + 4rs u`:
* `cone_pow_le_of_le_one` (Lemma 5.14(i), squared): for `0 < a ≤ 1`,
  `(r^a)² + (s^a)² − 2 r^a s^a c ≤ (1 + 4^{1−a}) A^a`
  (subadditivity `|r^a − s^a| ≤ |r − s|^a`, `u ≤ u^a`, `rs u ≤ A/4`);
* `cone_pow_le_of_one_le` (Lemma 5.14(ii), squared): for `β ≥ 1` and `M = max(r,s)`,
  `(r^β)² + (s^β)² − 2 r^β s^β c ≤ (β M^{β−1})² A`
  (Bernoulli: `r^β − s^β ≤ β r^{β−1}(r − s)` for `s ≤ r`; `r^β s^β ≤ rs (M^{β−1})²`).
-/

namespace PaperIII.Bplus

/-- Subadditivity of `t ↦ t^a`, `0 ≤ a ≤ 1`: `x^a − y^a ≤ (x − y)^a` for `0 ≤ y ≤ x`. -/
lemma rpow_sub_rpow_le_rpow_sub {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y)
    (hxy : y ≤ x) : x ^ a - y ^ a ≤ (x - y) ^ a := by
  have h := NNReal.rpow_add_le_add_rpow (x - y).toNNReal y.toNNReal ha0 ha1
  have h' := NNReal.coe_le_coe.mpr h
  push_cast at h'
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hxy), Real.coe_toNNReal _ hy, sub_add_cancel] at h'
  linarith

lemma abs_rpow_sub_rpow_le {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ a - y ^ a| ≤ |x - y| ^ a := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy h ha0)), abs_of_nonneg (sub_nonneg.2 h)]
    exact rpow_sub_rpow_le_rpow_sub ha0 ha1 hy h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hx h ha0)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h)]
    exact rpow_sub_rpow_le_rpow_sub ha0 ha1 hx h

/-- **Lemma 5.14(i), squared form.** -/
theorem cone_pow_le_of_le_one {r s c a : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hc1 : c ≤ 1)
    (hc2 : -1 ≤ c) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (r ^ a) ^ 2 + (s ^ a) ^ 2 - 2 * r ^ a * s ^ a * c ≤
      (1 + 4 ^ (1 - a)) * (r ^ 2 + s ^ 2 - 2 * r * s * c) ^ a := by
  have hu0 : 0 ≤ (1 - c) / 2 := by linarith
  have hu1 : (1 - c) / 2 ≤ 1 := by linarith
  have hA : r ^ 2 + s ^ 2 - 2 * r * s * c = (r - s) ^ 2 + 4 * (r * s * ((1 - c) / 2)) := by ring
  have hL : (r ^ a) ^ 2 + (s ^ a) ^ 2 - 2 * r ^ a * s ^ a * c =
      (r ^ a - s ^ a) ^ 2 + 4 * (r ^ a * s ^ a * ((1 - c) / 2)) := by ring
  have hrs : 0 ≤ r * s * ((1 - c) / 2) := mul_nonneg (mul_nonneg hr hs) hu0
  have hA0 : 0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * c := by rw [hA]; positivity
  have hra := Real.rpow_nonneg hr a
  have hsa := Real.rpow_nonneg hs a
  -- part 1: `(r^a − s^a)² ≤ A^a`
  have p1 : (r ^ a - s ^ a) ^ 2 ≤ (r ^ 2 + s ^ 2 - 2 * r * s * c) ^ a := by
    have h1 : |r ^ a - s ^ a| ≤ |r - s| ^ a := abs_rpow_sub_rpow_le ha0.le ha1 hr hs
    have h2 : (r ^ a - s ^ a) ^ 2 ≤ (|r - s| ^ a) ^ 2 := by
      rw [← sq_abs (r ^ a - s ^ a)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [Real.rpow_pow_comm (abs_nonneg _), sq_abs] at h2
    refine h2.trans (Real.rpow_le_rpow (sq_nonneg _) ?_ ha0.le)
    rw [hA]
    linarith
  -- part 2: `4 r^a s^a u ≤ 4^{1−a} A^a`
  have p2 : 4 * (r ^ a * s ^ a * ((1 - c) / 2)) ≤
      4 ^ (1 - a) * (r ^ 2 + s ^ 2 - 2 * r * s * c) ^ a := by
    have h1 : (1 - c) / 2 ≤ ((1 - c) / 2) ^ a := Real.self_le_rpow_of_le_one hu0 hu1 ha1
    have h2 : r ^ a * s ^ a * ((1 - c) / 2) ≤ (r * s * ((1 - c) / 2)) ^ a := by
      rw [Real.mul_rpow (mul_nonneg hr hs) hu0, Real.mul_rpow hr hs]
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hra hsa)
    have h3 : (r * s * ((1 - c) / 2)) ^ a ≤ ((r ^ 2 + s ^ 2 - 2 * r * s * c) / 4) ^ a := by
      refine Real.rpow_le_rpow hrs ?_ ha0.le
      rw [hA]
      nlinarith [sq_nonneg (r - s)]
    have h4 : ((r ^ 2 + s ^ 2 - 2 * r * s * c) / 4) ^ a =
        (r ^ 2 + s ^ 2 - 2 * r * s * c) ^ a / 4 ^ a := Real.div_rpow hA0 (by norm_num) a
    have h5 : (4 : ℝ) ^ (1 - a) = 4 / 4 ^ a := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
    have h4a : (0 : ℝ) < 4 ^ a := Real.rpow_pos_of_pos (by norm_num) a
    rw [h5, div_mul_eq_mul_div, mul_div_assoc, ← h4]
    linarith
  rw [hL]
  nlinarith [p1, p2]

/-- Bernoulli's inequality in the form `x^β − y^β ≤ β x^{β−1} (x − y)` for `0 ≤ y ≤ x`, `β ≥ 1`. -/
lemma rpow_sub_rpow_le_mul {β x y : ℝ} (hβ : 1 ≤ β) (hy : 0 ≤ y) (hxy : y ≤ x) :
    x ^ β - y ^ β ≤ β * x ^ (β - 1) * (x - y) := by
  rcases (hy.trans hxy).eq_or_lt with hx0 | hx0
  · have hy0 : y = 0 := le_antisymm (hx0 ▸ hxy) hy
    rw [← hx0, hy0]
    simp
  · have hs : -1 ≤ y / x - 1 := by
      have := div_nonneg hy hx0.le
      linarith
    have hb := one_add_mul_self_le_rpow_one_add hs hβ
    rw [add_sub_cancel, Real.div_rpow hy hx0.le] at hb
    have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx0 β
    have h1 : x ^ β * (1 + β * (y / x - 1)) ≤ y ^ β := by
      have := mul_le_mul_of_nonneg_left hb hxβ.le
      rwa [mul_div_cancel₀ _ hxβ.ne'] at this
    have h2 : x ^ β * (1 + β * (y / x - 1)) = x ^ β - β * x ^ (β - 1) * (x - y) := by
      rw [Real.rpow_sub_one hx0.ne']
      field_simp
      ring
    linarith

lemma abs_rpow_sub_rpow_le_mul {β x y : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ β - y ^ β| ≤ β * max x y ^ (β - 1) * |x - y| := by
  have hβ0 : 0 ≤ β - 1 := by linarith
  rcases le_total y x with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy h (by linarith))),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact rpow_sub_rpow_le_mul hβ hy h
  · rw [max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hx h
      (by linarith))), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact rpow_sub_rpow_le_mul hβ hx h

/-- **Lemma 5.14(ii), squared form.** -/
theorem cone_pow_le_of_one_le {r s c β : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hc1 : c ≤ 1)
    (hβ : 1 ≤ β) :
    (r ^ β) ^ 2 + (s ^ β) ^ 2 - 2 * r ^ β * s ^ β * c ≤
      (β * max r s ^ (β - 1)) ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * c) := by
  have hu0 : 0 ≤ (1 - c) / 2 := by linarith
  have hA : r ^ 2 + s ^ 2 - 2 * r * s * c = (r - s) ^ 2 + 4 * (r * s * ((1 - c) / 2)) := by ring
  have hL : (r ^ β) ^ 2 + (s ^ β) ^ 2 - 2 * r ^ β * s ^ β * c =
      (r ^ β - s ^ β) ^ 2 + 4 * (r ^ β * s ^ β * ((1 - c) / 2)) := by ring
  have hM0 : 0 ≤ max r s := le_max_of_le_left hr
  have hMp : 0 ≤ max r s ^ (β - 1) := Real.rpow_nonneg hM0 _
  have hβ1 : 0 ≤ β - 1 := by linarith
  -- part 1
  have p1 : (r ^ β - s ^ β) ^ 2 ≤ (β * max r s ^ (β - 1)) ^ 2 * (r - s) ^ 2 := by
    have h := abs_rpow_sub_rpow_le_mul hβ hr hs
    rw [← sq_abs (r ^ β - s ^ β), ← sq_abs (r - s), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  -- part 2: `r^β s^β ≤ r s (M^{β−1})²`
  have hpow : ∀ x : ℝ, 0 ≤ x → x ≤ max r s → x ^ β ≤ x * max r s ^ (β - 1) := by
    intro x hx hxM
    have e : x ^ β = x ^ (1 : ℝ) * x ^ (β - 1) := by
      rw [← Real.rpow_add' hx (by linarith : (1 : ℝ) + (β - 1) ≠ 0)]
      congr 1
      ring
    rw [e, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxM hβ1) hx
  have p2 : r ^ β * s ^ β ≤ r * s * (max r s ^ (β - 1)) ^ 2 := by
    have h1 := hpow r hr (le_max_left r s)
    have h2 := hpow s hs (le_max_right r s)
    have := mul_le_mul h1 h2 (Real.rpow_nonneg hs β) (mul_nonneg hr hMp)
    nlinarith
  have hβsq : (max r s ^ (β - 1)) ^ 2 ≤ (β * max r s ^ (β - 1)) ^ 2 := by
    rw [mul_pow]
    have hb2 : (1 : ℝ) ≤ β ^ 2 := by nlinarith
    calc (max r s ^ (β - 1)) ^ 2 = 1 * (max r s ^ (β - 1)) ^ 2 := (one_mul _).symm
      _ ≤ β ^ 2 * (max r s ^ (β - 1)) ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
  have p3 : 4 * (r ^ β * s ^ β * ((1 - c) / 2)) ≤
      (β * max r s ^ (β - 1)) ^ 2 * (4 * (r * s * ((1 - c) / 2))) := by
    have h1 : r ^ β * s ^ β * ((1 - c) / 2) ≤ r * s * (max r s ^ (β - 1)) ^ 2 * ((1 - c) / 2) :=
      mul_le_mul_of_nonneg_right p2 hu0
    have h2 : r * s * (max r s ^ (β - 1)) ^ 2 * ((1 - c) / 2) ≤
        r * s * (β * max r s ^ (β - 1)) ^ 2 * ((1 - c) / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβsq (mul_nonneg hr hs)) hu0
    nlinarith
  rw [hL, hA]
  nlinarith [p1, p3]

end PaperIII.Bplus
