import P3Tripod.Winding

/-!
# Circle metric, quasi-periodic clipped-angle ramp, and complex admissibility embedding

Foundational tools for Lemmas 6.33 and 6.34:
* `exists_rep_Ico0L` and `dist_addCircle_eq_min`: representation of `AddCircle L` in `[0, L)`
  and exact distance formula `dist a b = min |a - b| (L - |a - b|)`;
* `ramp L`: 1-Lipschitz continuous quasi-periodic clipped-angle ramp satisfying
  `ramp L (u + L) = ramp L u + 2π` and `cos (ramp L (x - t)) = cos (truncDist dist t x)`;
* `dInv_eq_zero_of_complex_admissible`: an admissible map into `S¹ ⊂ ℂ` of mean `0` implies
  `dInv = 0` via the isometric embedding `ℂ ↪ EuclideanSpace ℝ (Fin w.n)` (`2 ≤ w.n`).
-/

namespace P3Tripod

open scoped InnerProductSpace

namespace CircleProof

/-! ### Distance on `AddCircle L` -/

theorem addCircle_coe_sub_int_mul (L r : ℝ) (k : ℤ) :
    (((r - (k : ℝ) * L : ℝ) : AddCircle L)) = ((r : ℝ) : AddCircle L) := by
  have hzero : (((r - (r - (k : ℝ) * L) : ℝ) : AddCircle L)) = 0 := by
    rw [sub_sub_cancel]
    exact (QuotientAddGroup.eq_zero_iff ((k : ℝ) * L)).2 ⟨k, by simp [zsmul_eq_mul]⟩
  exact (sub_eq_zero.1 (by rwa [← QuotientAddGroup.mk_sub])).symm

theorem exists_rep_Ico0L {L : ℝ} (hL : 0 < L) (u : AddCircle L) :
    ∃ t : ℝ, 0 ≤ t ∧ t < L ∧ ((t : ℝ) : AddCircle L) = u := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  let k : ℤ := ⌊r / L⌋
  refine ⟨r - (k : ℝ) * L, ?_, ?_, addCircle_coe_sub_int_mul L r k⟩
  · have hk : (k : ℝ) ≤ r / L := Int.floor_le (r / L)
    have hmul := (le_div_iff₀ hL).1 hk
    linarith
  · have hk : r / L < (k : ℝ) + 1 := Int.lt_floor_add_one (r / L)
    have hmul := (div_lt_iff₀ hL).1 hk
    linarith

theorem addCircle_norm_coe_eq_abs {L y : ℝ} (hL : 0 < L) (hy : |y| ≤ L / 2) :
    ‖((y : ℝ) : AddCircle L)‖ = |y| := by
  have h1 : |y| ≤ |L| / 2 := by rwa [abs_of_pos hL]
  exact (AddCircle.norm_coe_eq_abs_iff (p := L) (x := y) hL.ne').2 h1

theorem dist_addCircle_eq_min {L a b : ℝ} (hL : 0 < L)
    (ha0 : 0 ≤ a) (haL : a < L) (hb0 : 0 ≤ b) (hbL : b < L) :
    dist ((a : ℝ) : AddCircle L) ((b : ℝ) : AddCircle L) = min |a - b| (L - |a - b|) := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  set x : ℝ := a - b
  have hx_lo : -L < x := by dsimp only [x]; linarith
  have hx_hi : x < L := by dsimp only [x]; linarith
  by_cases hhalf : |x| ≤ L / 2
  · rw [addCircle_norm_coe_eq_abs hL hhalf, min_eq_left (by linarith)]
  · push Not at hhalf
    rw [min_eq_right (by linarith)]
    rcases le_or_gt 0 x with hx0 | hx0
    · have habs : |x| = x := abs_of_nonneg hx0
      have hhalf' : L / 2 < x := by linarith
      have hcoe : ((x : ℝ) : AddCircle L) = (((x - L : ℝ) : AddCircle L)) := by
        simpa only [Int.cast_one, one_mul] using (addCircle_coe_sub_int_mul L x 1).symm
      rw [hcoe, addCircle_norm_coe_eq_abs hL (by rw [abs_le]; constructor <;> linarith),
        abs_of_neg (by linarith), habs]
      ring
    · have habs : |x| = -x := abs_of_neg hx0
      have hhalf' : x < -(L / 2) := by linarith
      have hcoe : ((x : ℝ) : AddCircle L) = (((x + L : ℝ) : AddCircle L)) := by
        have := addCircle_coe_sub_int_mul L x (-1)
        simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] using this.symm
      rw [hcoe, addCircle_norm_coe_eq_abs hL (by rw [abs_le]; constructor <;> linarith),
        abs_of_pos (by linarith), habs]
      ring

/-! ### Quasi-periodic clipped-angle ramp `ramp L` -/

/-- Continuous 1-Lipschitz quasi-periodic clipped-angle ramp on `ℝ` (`ramp L (u + L) = ramp L u + 2π`). -/
noncomputable def ramp (L u : ℝ) : ℝ :=
  let k : ℤ := ⌊u / L + 1 / 2⌋
  let r : ℝ := u - (k : ℝ) * L
  2 * Real.pi * (k : ℝ) + max (-Real.pi) (min Real.pi r)

theorem ramp_add_period {L : ℝ} (hL : 0 < L) (u : ℝ) :
    ramp L (u + L) = ramp L u + 2 * Real.pi := by
  unfold ramp
  have hdiv : (u + L) / L + 1 / 2 = (u / L + 1 / 2) + (1 : ℤ) := by
    rw [Int.cast_one, add_div, div_self hL.ne']; ring
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  have hr : u + L - ((⌊u / L + 1 / 2⌋ : ℤ) + 1) * L = u - (⌊u / L + 1 / 2⌋ : ℤ) * L := by ring
  rw [hr]
  ring

theorem ramp_sub_bounds {L : ℝ} (hL : 2 * Real.pi ≤ L) {u v : ℝ} (huv : u ≤ v) :
    0 ≤ ramp L v - ramp L u ∧ ramp L v - ramp L u ≤ v - u := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set k₁ : ℤ := ⌊u / L + 1 / 2⌋
  set k₂ : ℤ := ⌊v / L + 1 / 2⌋
  set r₁ : ℝ := u - (k₁ : ℝ) * L
  set r₂ : ℝ := v - (k₂ : ℝ) * L
  have hk_le : k₁ ≤ k₂ := Int.floor_mono (by linarith [div_le_div_of_nonneg_right huv hL_pos.le])
  have hr₁_lo : -(L / 2) ≤ r₁ := by
    have := (le_div_iff₀ hL_pos).1
      (show (k₁ : ℝ) - 1 / 2 ≤ u / L by linarith [Int.floor_le (u / L + 1 / 2)])
    dsimp only [r₁]; linarith
  have hr₁_hi : r₁ < L / 2 := by
    have := (div_lt_iff₀ hL_pos).1
      (show u / L < (k₁ : ℝ) + 1 / 2 by linarith [Int.lt_floor_add_one (u / L + 1 / 2)])
    dsimp only [r₁]; linarith
  have hr₂_lo : -(L / 2) ≤ r₂ := by
    have := (le_div_iff₀ hL_pos).1
      (show (k₂ : ℝ) - 1 / 2 ≤ v / L by linarith [Int.floor_le (v / L + 1 / 2)])
    dsimp only [r₂]; linarith
  have hr₂_hi : r₂ < L / 2 := by
    have := (div_lt_iff₀ hL_pos).1
      (show v / L < (k₂ : ℝ) + 1 / 2 by linarith [Int.lt_floor_add_one (v / L + 1 / 2)])
    dsimp only [r₂]; linarith
  let c : ℝ → ℝ := fun x => max (-Real.pi) (min Real.pi x)
  have hc_lo : ∀ x, -Real.pi ≤ c x := fun x => le_max_left _ _
  have hc_hi : ∀ x, c x ≤ Real.pi := fun x => max_le (by linarith [Real.pi_pos]) (min_le_left _ _)
  have hc_mono : ∀ a b, a ≤ b → 0 ≤ c b - c a ∧ c b - c a ≤ b - a := fun a b hab => by
    dsimp only [c]
    have hmin_le : min Real.pi a ≤ min Real.pi b := min_le_min_left _ hab
    have hmin_sub : min Real.pi b - min Real.pi a ≤ b - a := by
      simp only [min_def]; split_ifs <;> linarith
    have hmax_sub : max (-Real.pi) (min Real.pi b) - max (-Real.pi) (min Real.pi a) ≤
        min Real.pi b - min Real.pi a := by
      simp only [max_def]; split_ifs <;> linarith
    exact ⟨by linarith [max_le_max_left (-Real.pi) hmin_le], hmax_sub.trans hmin_sub⟩
  have hdiff : ramp L v - ramp L u = 2 * Real.pi * ((k₂ : ℝ) - (k₁ : ℝ)) + (c r₂ - c r₁) := by
    unfold ramp; dsimp only [k₁, k₂, r₁, r₂, c]; ring
  rw [hdiff]
  rcases eq_or_lt_of_le hk_le with hkeq | hklt
  · have hkr : (k₂ : ℝ) = (k₁ : ℝ) := by exact_mod_cast hkeq.symm
    have hrle : r₁ ≤ r₂ := by dsimp only [r₁, r₂]; rw [hkr]; linarith
    have hvu : v - u = r₂ - r₁ := by dsimp only [r₁, r₂]; rw [hkr]; ring
    rw [hkr, sub_self, mul_zero, zero_add, hvu]
    exact hc_mono r₁ r₂ hrle
  · have hk1 : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
      have : k₁ + 1 ≤ k₂ := hklt
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast this
      linarith
    constructor
    · have h1 := hc_lo r₂; have h2 := hc_hi r₁
      nlinarith [Real.pi_pos]
    · have hvu : v - u = ((k₂ : ℝ) - (k₁ : ℝ)) * L + (r₂ - r₁) := by dsimp only [r₁, r₂]; ring
      have hc_l : c r₂ + Real.pi ≤ r₂ + L / 2 := by
        have h := (hc_mono (-(L / 2)) r₂ hr₂_lo).2
        have hval : c (-(L / 2)) = -Real.pi := by
          dsimp only [c]
          rw [min_eq_right (by linarith [Real.pi_pos]), max_eq_left (by linarith)]
        rw [hval] at h; linarith
      have hc_r : Real.pi - c r₁ ≤ L / 2 - r₁ := by
        have h := (hc_mono r₁ (L / 2) hr₁_hi.le).2
        have hval : c (L / 2) = Real.pi := by
          dsimp only [c]
          rw [min_eq_left (by linarith), max_eq_right (by linarith [Real.pi_pos])]
        rw [hval] at h; linarith
      have hmid : 2 * Real.pi * ((k₂ : ℝ) - (k₁ : ℝ) - 1) ≤ ((k₂ : ℝ) - (k₁ : ℝ) - 1) * L := by
        nlinarith
      linarith

theorem continuous_ramp {L : ℝ} (hL : 2 * Real.pi ≤ L) : Continuous (ramp L) := by
  refine LipschitzWith.continuous (K := 1) fun u v => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total u v with huv | hvu
  · obtain ⟨h0, h1⟩ := ramp_sub_bounds hL huv
    rw [abs_sub_comm (ramp L u), abs_of_nonneg h0, abs_sub_comm u, abs_of_nonneg (sub_nonneg.2 huv)]
    exact h1
  · obtain ⟨h0, h1⟩ := ramp_sub_bounds hL hvu
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hvu)]
    exact h1

theorem cos_ramp_eq_cos_truncDist {L : ℝ} (hL : 2 * Real.pi ≤ L) (x t : ℝ) :
    Real.cos (ramp L (x - t)) =
      Real.cos (truncDist (fun a b : AddCircle L => dist a b)
        ((t : ℝ) : AddCircle L) ((x : ℝ) : AddCircle L)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set k : ℤ := ⌊(x - t) / L + 1 / 2⌋
  set r : ℝ := (x - t) - (k : ℝ) * L
  have hr_abs : |r| ≤ L / 2 := by
    rw [abs_le]
    have hlo := (le_div_iff₀ hL_pos).1
      (show (k : ℝ) - 1 / 2 ≤ (x - t) / L by linarith [Int.floor_le ((x - t) / L + 1 / 2)])
    have hhi := (div_lt_iff₀ hL_pos).1
      (show (x - t) / L < (k : ℝ) + 1 / 2 by linarith [Int.lt_floor_add_one ((x - t) / L + 1 / 2)])
    dsimp only [r]; constructor <;> linarith
  have hdist : dist ((t : ℝ) : AddCircle L) ((x : ℝ) : AddCircle L) = |r| := by
    rw [dist_comm, dist_eq_norm, ← QuotientAddGroup.mk_sub,
      ← addCircle_coe_sub_int_mul L (x - t) k]
    exact addCircle_norm_coe_eq_abs hL_pos hr_abs
  have hper : Real.cos (ramp L (x - t)) = Real.cos (max (-Real.pi) (min Real.pi r)) := by
    unfold ramp
    dsimp only [k, r]
    rw [add_comm, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
  rw [hper, truncDist, hdist]
  rcases le_or_gt 0 r with hr0 | hr0
  · rw [abs_of_nonneg hr0,
      max_eq_right (le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])), min_comm]
  · rw [abs_of_neg hr0, min_eq_right (by linarith [Real.pi_pos])]
    rcases le_or_gt (-Real.pi) r with hpi | hpi
    · rw [max_eq_right hpi, min_eq_left (by linarith), Real.cos_neg]
    · rw [max_eq_left hpi.le, min_eq_right (by linarith), Real.cos_neg]

/-! ### Isometric embedding `ℂ ↪ EuclideanSpace ℝ (Fin n)` for `2 ≤ n` -/

theorem dInv_eq_zero_of_complex_admissible {S : Type*} {d : S → S → ℝ} {w : FinProb S}
    (hn2 : 2 ≤ w.n) (g : Fin w.n → ℂ)
    (hnorm : ∀ j, ‖g j‖ = 1)
    (hadm : ∀ j k, Real.cos (truncDist d (w.pts j) (w.pts k)) ≤ RCLike.re (star (g j) * g k))
    (hmean : ∑ j : Fin w.n, (w.wt j : ℂ) * g j = 0) :
    dInv d w = 0 := by
  let emb : ℂ → EuclideanSpace ℝ (Fin w.n) := fun z =>
    WithLp.toLp 2 fun i : Fin w.n =>
      if i.1 = 0 then z.re else if i.1 = 1 then z.im else 0
  have hemb_inner : ∀ z₁ z₂ : ℂ, ⟪emb z₁, emb z₂⟫_ℝ = (star z₁ * z₂).re := by
    intro z₁ z₂
    rw [PiLp.inner_apply]
    let i0 : Fin w.n := ⟨0, by omega⟩
    let i1 : Fin w.n := ⟨1, by omega⟩
    have hne01 : i0 ≠ i1 := fun h => by
      have := congrArg Fin.val h; change 0 = 1 at this; omega
    have hsum : (∑ i : Fin w.n, ⟪emb z₁ i, emb z₂ i⟫_ℝ) =
        ∑ i ∈ ({i0, i1} : Finset (Fin w.n)), ⟪emb z₁ i, emb z₂ i⟫_ℝ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hi0 : i.1 ≠ 0 := fun h => hi (Finset.mem_insert.2 (Or.inl (Fin.ext h)))
      have hi1 : i.1 ≠ 1 := fun h =>
        hi (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext h))))
      dsimp only [emb]
      change ⟪(if i.1 = 0 then z₁.re else if i.1 = 1 then z₁.im else 0),
        (if i.1 = 0 then z₂.re else if i.1 = 1 then z₂.im else 0)⟫_ℝ = 0
      rw [ite_eq_right hi0, ite_eq_right hi1, inner_zero_left]
    rw [hsum, Finset.sum_pair hne01]
    dsimp only [emb, i0, i1]
    change ⟪z₁.re, z₂.re⟫_ℝ + ⟪z₁.im, z₂.im⟫_ℝ = (star z₁ * z₂).re
    simp [RCLike.inner_apply, Complex.mul_re]
    ring
  let f : Fin w.n → EuclideanSpace ℝ (Fin w.n) := fun j => emb (g j)
  have hf_adm : IsAdmissible d w f := by
    refine ⟨fun j => ?_, fun j k _ _ => ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
        hemb_inner, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        hnorm j, one_pow]
    · rw [hemb_inner]
      exact hadm j k
  have hf_mean : ∑ j : Fin w.n, w.wt j • f j = 0 := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hre0 := congrArg Complex.re hmean
    have him0 := congrArg Complex.im hmean
    rw [Complex.zero_re, Complex.re_sum] at hre0
    rw [Complex.zero_im, Complex.im_sum] at him0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him0
    change ∑ j : Fin w.n, w.wt j * (if i.1 = 0 then (g j).re else if i.1 = 1 then (g j).im else 0) = 0
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]; exact hre0
    · by_cases hi1 : i.1 = 1
      · simp only [hi1, ↓reduceIte]; exact him0
      · simp only [hi0, hi1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have h0_mem : (0 : ℝ) ∈ {r : ℝ | ∃ h : Fin w.n → EuclideanSpace ℝ (Fin w.n),
      IsAdmissible d w h ∧ r = ‖∑ j : Fin w.n, w.wt j • h j‖ ^ 2} :=
    ⟨f, hf_adm, by rw [hf_mean, norm_zero, zero_pow two_ne_zero]⟩
  have hbdd : BddBelow {r : ℝ | ∃ h : Fin w.n → EuclideanSpace ℝ (Fin w.n),
      IsAdmissible d w h ∧ r = ‖∑ j : Fin w.n, w.wt j • h j‖ ^ 2} :=
    ⟨0, fun r ⟨_, _, hEq⟩ => hEq ▸ sq_nonneg _⟩
  exact le_antisymm (csInf_le hbdd h0_mem)
    (le_csInf ⟨0, h0_mem⟩ fun r ⟨_, _, hEq⟩ => hEq ▸ sq_nonneg _)

end CircleProof

end P3Tripod
