import PaperIII.Proofs.Sec3.Geodesic
/-!
# B+ phase 2: barycentres of finite families in CAT(0) and Hadamard spaces

For a finite family `z : V → X` put `sqSum z y = ∑_v d(y, z v)²`.
* `sqSum_midpoint_le`: the CN inequality summed over the family.
* `exists_dyadic`: for `β, y` there are points `w k` with `d(β, w k) = 2^{-k} d(β,y)` satisfying
  the CN inequality at the parameter `t = 2^{-k}` (induction from the midpoint CN inequality; no
  uniqueness of geodesics is needed).
* `exists_isMin_sqSum` (Hadamard), `isMin_sqSum_unique` (CAT(0)): existence and uniqueness of the
  minimiser (minimising sequences are Cauchy by the summed CN inequality, as in
  `Sec3.exists_fixed_of_finite_invariant`).
* `variance_sqSum`: `sqSum z β + N d(y,β)² ≤ sqSum z y` for a minimiser `β` (the variance
  inequality, via the dyadic points and `k → ∞`).
* `card_mul_dist_le_sum`: `N d(y,β) ≤ ∑_v d(y, z v)` (the consequence of the `W₁`-contraction used
  in the paper). It follows from the variance inequality and the triangle inequality: for each
  `v`, `|d(y,β) − d(y,z_v)| ≤ d(β,z_v)` gives `d(y,β)² + d(y,z_v)² − d(β,z_v)² ≤ 2 d(y,β) d(y,z_v)`.
-/

namespace PaperIII.Bplus

open Metric Filter Topology

variable {X : Type*} [MetricSpace X] {V : Type*} [Fintype V]

/-- `∑_v d(y, z v)²`. -/
noncomputable def sqSum (z : V → X) (y : X) : ℝ := ∑ v, dist y (z v) ^ 2

lemma sqSum_nonneg (z : V → X) (y : X) : 0 ≤ sqSum z y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_sqSum (z : V → X) : Continuous (sqSum z) :=
  continuous_finsetSum _ fun _ _ => (continuous_id.dist continuous_const).pow 2

/-- The CN inequality summed over a finite family. -/
lemma sqSum_midpoint_le (hX : CNInequality X) (z : V → X) {a b m : X}
    (ham : dist a m = dist a b / 2) (hmb : dist m b = dist a b / 2) :
    sqSum z m ≤ sqSum z a / 2 + sqSum z b / 2 - Fintype.card V * dist a b ^ 2 / 4 := by
  have h : ∀ v, dist m (z v) ^ 2 ≤
      dist a (z v) ^ 2 / 2 + dist b (z v) ^ 2 / 2 - dist a b ^ 2 / 4 := by
    intro v
    have := hX a b m (z v) ham hmb
    rw [dist_comm (z v) m, dist_comm (z v) a, dist_comm (z v) b] at this
    exact this
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  simp only [sqSum]
  linarith

/-- Dyadic points `w k` from `β` towards `y`, with the CN inequality at `t = 2^{-k}`. -/
lemma exists_dyadic (hX : IsCAT0 X) (β y : X) :
    ∃ w : ℕ → X, ∀ k : ℕ, dist β (w k) = (1 / 2 : ℝ) ^ k * dist β y ∧
      ∀ z : X, dist z (w k) ^ 2 ≤ (1 - (1 / 2 : ℝ) ^ k) * dist z β ^ 2 +
        (1 / 2 : ℝ) ^ k * dist z y ^ 2 - (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ k) * dist β y ^ 2 := by
  choose mid hmid1 hmid2 using fun a b : X => Sec3.exists_midpoint hX.1 a b
  let w : ℕ → X := fun k => Nat.rec (motive := fun _ => X) y (fun _ wk => mid β wk) k
  refine ⟨w, fun k => ?_⟩
  induction k with
  | zero =>
    refine ⟨by simp [w], fun z => ?_⟩
    show dist z y ^ 2 ≤ (1 - (1 / 2 : ℝ) ^ 0) * dist z β ^ 2 + (1 / 2 : ℝ) ^ 0 * dist z y ^ 2 -
      (1 / 2 : ℝ) ^ 0 * (1 - (1 / 2 : ℝ) ^ 0) * dist β y ^ 2
    simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hw : w (k + 1) = mid β (w k) := rfl
    refine ⟨?_, fun z => ?_⟩
    · rw [hw, hmid1, h1, pow_succ]
      ring
    · have hcn := hX.2 β (w k) (mid β (w k)) z (hmid1 β (w k)) (hmid2 β (w k))
      have hz := h2 z
      rw [h1] at hcn
      rw [hw, pow_succ (1 / 2 : ℝ) k]
      linarith [hcn, hz]

/-- In a Hadamard space the function `sqSum z` has a minimiser. -/
theorem exists_isMin_sqSum (hX : IsHadamard X) [Nonempty V] (z : V → X) :
    ∃ β : X, ∀ y, sqSum z β ≤ sqSum z y := by
  have : CompleteSpace X := hX.1
  have hGc : Continuous (sqSum z) := continuous_sqSum z
  have hG0 : ∀ y, 0 ≤ sqSum z y := sqSum_nonneg z
  have hcard : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmid : ∀ a b : X, ∃ m, sqSum z m ≤ sqSum z a / 2 + sqSum z b / 2 - dist a b ^ 2 / 4 := by
    intro a b
    obtain ⟨m, ham, hmb⟩ := Sec3.exists_midpoint hX.2.1 a b
    refine ⟨m, (sqSum_midpoint_le hX.2.2 z ham hmb).trans ?_⟩
    have : dist a b ^ 2 / 4 ≤ Fintype.card V * dist a b ^ 2 / 4 := by
      have := sq_nonneg (dist a b); nlinarith
    linarith
  have : Nonempty X := ⟨z (Classical.arbitrary V)⟩
  have hbdd : BddBelow (Set.range (sqSum z)) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hG0 y⟩
  have hGs_le : ∀ y, (⨅ y, sqSum z y) ≤ sqSum z y := fun y => ciInf_le hbdd y
  have hex : ∀ k : ℕ, ∃ y, sqSum z y < (⨅ y, sqSum z y) + 1 / ((k : ℝ) + 1) := fun k =>
    exists_lt_of_ciInf_lt (by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith)
  choose y hy using hex
  have hdist : ∀ k l : ℕ, dist (y k) (y l) ^ 2 ≤ 2 / ((k : ℝ) + 1) + 2 / ((l : ℝ) + 1) := by
    intro k l
    obtain ⟨m, hm⟩ := hmid (y k) (y l)
    have h1 := hGs_le m
    have h2 := hy k
    have h3 := hy l
    have e1 : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
    have e2 : 2 / ((l : ℝ) + 1) = 2 * (1 / ((l : ℝ) + 1)) := by ring
    rw [e1, e2]
    linarith
  have hcauchy : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => Real.sqrt (4 / ((N : ℝ) + 1))) ?_ ?_
    · intro n m N hn hm
      rw [Real.le_sqrt dist_nonneg (by positivity)]
      refine (hdist n m).trans ?_
      have h1 : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast (by omega : N + 1 ≤ n + 1))
      have h2 : 2 / ((m : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast (by omega : N + 1 ≤ m + 1))
      have e : 4 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 1) := by ring
      rw [e]; exact add_le_add h1 h2
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
      rw [mul_zero] at h
      have h' := (Real.continuous_sqrt.tendsto 0).comp h
      rw [Real.sqrt_zero] at h'
      refine h'.congr fun N => ?_
      simp only [Function.comp]
      congr 1; ring
  obtain ⟨ys, hys⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hGys : sqSum z ys ≤ ⨅ y, sqSum z y := by
    have h1 : Tendsto (fun k => sqSum z (y k)) atTop (𝓝 (sqSum z ys)) := (hGc.tendsto ys).comp hys
    have h2 : Tendsto (fun k : ℕ => (⨅ y, sqSum z y) + 1 / ((k : ℝ) + 1)) atTop
        (𝓝 ((⨅ y, sqSum z y) + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => (hy k).le
  exact ⟨ys, fun w => hGys.trans (hGs_le w)⟩

/-- The minimiser of `sqSum z` is unique (CAT(0)). -/
theorem isMin_sqSum_unique (hX : IsCAT0 X) [Nonempty V] (z : V → X) {a b : X}
    (ha : ∀ y, sqSum z a ≤ sqSum z y) (hb : ∀ y, sqSum z b ≤ sqSum z y) : a = b := by
  obtain ⟨m, ham, hmb⟩ := Sec3.exists_midpoint hX.1 a b
  have h := sqSum_midpoint_le hX.2 z ham hmb
  have h1 := ha m
  have h2 := ha b
  have h3 := hb a
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h4 : (Fintype.card V : ℝ) * dist a b ^ 2 ≤ 0 := by linarith
  have h5 : dist a b ^ 2 ≤ 0 := by
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  have h6 : dist a b = 0 := by
    nlinarith [dist_nonneg (x := a) (y := b), sq_nonneg (dist a b)]
  exact dist_eq_zero.mp h6

/-- **Variance inequality**: for a minimiser `β` of `sqSum z`,
`sqSum z β + N d(y,β)² ≤ sqSum z y`. -/
theorem variance_sqSum (hX : IsCAT0 X) (z : V → X) {β : X} (hβ : ∀ y, sqSum z β ≤ sqSum z y)
    (y : X) : sqSum z β + Fintype.card V * dist y β ^ 2 ≤ sqSum z y := by
  obtain ⟨w, hw⟩ := exists_dyadic hX β y
  have key : ∀ k : ℕ, (Fintype.card V : ℝ) * (1 - (1 / 2 : ℝ) ^ k) * dist β y ^ 2 ≤
      sqSum z y - sqSum z β := by
    intro k
    have ht : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have h : ∀ v, dist (w k) (z v) ^ 2 ≤ (1 - (1 / 2 : ℝ) ^ k) * dist β (z v) ^ 2 +
        (1 / 2 : ℝ) ^ k * dist y (z v) ^ 2 -
          (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ k) * dist β y ^ 2 := by
      intro v
      have := (hw k).2 (z v)
      rwa [dist_comm (z v) (w k), dist_comm (z v) β, dist_comm (z v) y] at this
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hs
    have hmin := hβ (w k)
    simp only [sqSum] at hmin ⊢
    have h2 : (1 / 2 : ℝ) ^ k * ((Fintype.card V : ℝ) * (1 - (1 / 2 : ℝ) ^ k) * dist β y ^ 2) ≤
        (1 / 2 : ℝ) ^ k * ((∑ v, dist y (z v) ^ 2) - ∑ v, dist β (z v) ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 ht
  have hlim : Tendsto (fun k : ℕ => (Fintype.card V : ℝ) * (1 - (1 / 2 : ℝ) ^ k) * dist β y ^ 2)
      atTop (𝓝 ((Fintype.card V : ℝ) * (1 - 0) * dist β y ^ 2)) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ((tendsto_const_nhds.sub h0).const_mul _).mul_const _
  have := le_of_tendsto' hlim key
  rw [dist_comm y β]
  linarith

/-- **The `W₁` consequence**: for a minimiser `β` of `sqSum z`, `N d(y,β) ≤ ∑_v d(y, z v)`. -/
theorem card_mul_dist_le_sum (hX : IsCAT0 X) (z : V → X) {β : X}
    (hβ : ∀ y, sqSum z β ≤ sqSum z y) (y : X) :
    Fintype.card V * dist y β ≤ ∑ v, dist y (z v) := by
  have hvar := variance_sqSum hX z hβ y
  rcases (dist_nonneg (x := y) (y := β)).eq_or_lt with hD | hD
  · rw [← hD, mul_zero]
    exact Finset.sum_nonneg fun v _ => dist_nonneg
  · have hv : ∀ v, dist y β ^ 2 + dist y (z v) ^ 2 - dist β (z v) ^ 2 ≤
        2 * dist y β * dist y (z v) := by
      intro v
      have t1 := dist_triangle y (z v) β
      have t2 := dist_triangle y β (z v)
      rw [dist_comm (z v) β] at t1
      nlinarith [mul_nonneg (show 0 ≤ dist β (z v) - (dist y β - dist y (z v)) by linarith)
        (show 0 ≤ dist β (z v) + (dist y β - dist y (z v)) by linarith)]
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hs
    simp only [sqSum] at hvar
    have h2 : 2 * dist y β * ((Fintype.card V : ℝ) * dist y β) ≤
        2 * dist y β * ∑ v, dist y (z v) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)

end PaperIII.Bplus
