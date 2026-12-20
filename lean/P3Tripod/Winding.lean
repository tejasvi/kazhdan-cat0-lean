import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.UniformSpace.Compact
import P3Tripod.Spec

/-!
# Elementary grid winding number for continuous periodic loops in `ℂ \ {0}`

Provides a self-contained elementary homotopy invariant `stepWind L γ N` for continuous
`L`-periodic curves `γ : [0, L] → ℂ \ {0}` (`L > 0`):
* `arg_mul_of_re_pos`: `arg (z * w) = arg z + arg w` when `0 < z.re` and `0 < w.re`;
* `homotopy_stepWind_eq`: if `H : ℝ × ℝ → ℂ` is continuous and nonvanishing on `[0, 1] × [0, L]`
  with `H (s, 0) = H (s, L)` for `s ∈ [0, 1]`, then `stepWind L (H (0, ·)) N = stepWind L (H (1, ·)) N`
  for all sufficiently large `N`;
* `stepWind_const`: constant nonvanishing loops have `stepWind = 0`;
* `stepWind_eq_of_re_div_nonneg`: if `0 ≤ (f t / p t).re` on `[0, L]`, then `stepWind L f N =
  stepWind L p N` for all sufficiently large `N`;
* `stepWind_neg_exp_lift`: for a continuous real lift `ψ : ℝ → ℝ`, `stepWind L (fun t => -exp (I * ψ t)) N
  = ψ L - ψ 0` for all sufficiently large `N`.
-/

namespace P3Tripod

open Filter Topology

namespace CircleProof

/-- Discretized winding angle `∑_{k=0}^{N-1} arg(γ((k+1)L/N) / γ(kL/N))` of a loop on `[0, L]`. -/
noncomputable def stepWind (L : ℝ) (γ : ℝ → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    Complex.arg (γ (((k + 1 : ℕ) : ℝ) * L / (N : ℝ)) / γ ((k : ℝ) * L / (N : ℝ)))

theorem abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)

theorem arg_mul_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.arg (z * w) = Complex.arg z + Complex.arg w := by
  have hz_ne : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hza : |Complex.arg z| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hz
  have hwa : |Complex.arg w| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hw
  have hsum_Ioc : Complex.arg z + Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [abs_lt] at hza hwa
    exact ⟨by linarith, by linarith⟩
  have hmul : z * w = ((‖z * w‖ : ℝ) : ℂ) *
      (Complex.cos ((Complex.arg z + Complex.arg w : ℝ) : ℂ) +
        Complex.sin ((Complex.arg z + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
    have htrig : (Complex.cos (Complex.arg z : ℂ) + Complex.sin (Complex.arg z : ℂ) * Complex.I) *
        (Complex.cos (Complex.arg w : ℂ) + Complex.sin (Complex.arg w : ℂ) * Complex.I) =
        Complex.cos ((Complex.arg z + Complex.arg w : ℝ) : ℂ) +
          Complex.sin ((Complex.arg z + Complex.arg w : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.exp_mul_I, ← Complex.exp_mul_I, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add, Complex.exp_mul_I]
    calc z * w
        = (((‖z‖ : ℝ) : ℂ) * (Complex.cos (Complex.arg z : ℂ) +
            Complex.sin (Complex.arg z : ℂ) * Complex.I)) *
          (((‖w‖ : ℝ) : ℂ) * (Complex.cos (Complex.arg w : ℂ) +
            Complex.sin (Complex.arg w : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_cos_add_sin_mul_I, Complex.norm_mul_cos_add_sin_mul_I]
      _ = (((‖z‖ : ℝ) : ℂ) * ((‖w‖ : ℝ) : ℂ)) *
          ((Complex.cos (Complex.arg z : ℂ) + Complex.sin (Complex.arg z : ℂ) * Complex.I) *
           (Complex.cos (Complex.arg w : ℂ) + Complex.sin (Complex.arg w : ℂ) * Complex.I)) := by ring
      _ = ((‖z * w‖ : ℝ) : ℂ) *
          (Complex.cos ((Complex.arg z + Complex.arg w : ℝ) : ℂ) +
            Complex.sin ((Complex.arg z + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
          rw [htrig, norm_mul, Complex.ofReal_mul]
  rw [hmul]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 (mul_ne_zero hz_ne hw_ne)) hsum_Ioc

theorem re_div_pos_of_norm_sub_lt {a b : ℂ} (ha : a ≠ 0) (h : ‖b - a‖ < ‖a‖) :
    0 < (b / a).re := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnorm : ‖(1 : ℂ) - b / a‖ < 1 := by
    have heq : (1 : ℂ) - b / a = (a - b) / a := by field_simp [ha]
    rw [heq, norm_div, norm_sub_rev, div_lt_one ha_pos]
    exact h
  have hre : ((1 : ℂ) - b / a).re ≤ ‖(1 : ℂ) - b / a‖ := Complex.re_le_norm _
  rw [Complex.sub_re, Complex.one_re] at hre
  linarith

theorem arg_square_identity {z₀₀ z₁₀ z₁₁ z₀₁ : ℂ}
    (h00 : z₀₀ ≠ 0) (h10 : z₁₀ ≠ 0) (h01 : z₀₁ ≠ 0)
    (h1 : 0 < (z₁₀ / z₀₀).re) (h2 : 0 < (z₁₁ / z₁₀).re)
    (h3 : 0 < (z₀₁ / z₀₀).re) (h4 : 0 < (z₁₁ / z₀₁).re) :
    Complex.arg (z₁₁ / z₀₁) - Complex.arg (z₁₀ / z₀₀) =
      Complex.arg (z₁₁ / z₁₀) - Complex.arg (z₀₁ / z₀₀) := by
  have hmul1 : (z₁₀ / z₀₀) * (z₁₁ / z₁₀) = z₁₁ / z₀₀ := by field_simp [h00, h10]
  have hmul2 : (z₀₁ / z₀₀) * (z₁₁ / z₀₁) = z₁₁ / z₀₀ := by field_simp [h00, h01]
  have heq1 : Complex.arg (z₁₁ / z₀₀) = Complex.arg (z₁₀ / z₀₀) + Complex.arg (z₁₁ / z₁₀) := by
    rw [← hmul1, arg_mul_of_re_pos h1 h2]
  have heq2 : Complex.arg (z₁₁ / z₀₀) = Complex.arg (z₀₁ / z₀₀) + Complex.arg (z₁₁ / z₀₁) := by
    rw [← hmul2, arg_mul_of_re_pos h3 h4]
  linarith

/-- Elementary homotopy invariance of `stepWind`: a continuous nonvanishing homotopy `H` on
`[0, 1] × [0, L]` with `H (s, 0) = H (s, L)` preserves `stepWind` for all sufficiently large `N`. -/
theorem homotopy_stepWind_eq {L : ℝ} (hL : 0 < L) (H : ℝ × ℝ → ℂ)
    (hcont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L))
    (hne : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L, H p ≠ 0)
    (hper : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = H (s, L)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      stepWind L (fun t => H (0, t)) N = stepWind L (fun t => H (1, t)) N := by
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hL.le⟩⟩
  -- Minimum of `‖H p‖` on compact `K` is strictly positive.
  obtain ⟨p₀, hp₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont.norm
  set μ : ℝ := ‖H p₀‖
  have hμ_pos : 0 < μ := norm_pos_iff.2 (hne p₀ hp₀)
  -- Uniform continuity of `H` on compact `K` yields `δ > 0` with `dist p q < δ → ‖H p - H q‖ < μ`.
  have hunif := hK_comp.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif μ hμ_pos
  let N₀ : ℕ := max 1 (Nat.floor (max 1 L / δ) + 1)
  refine ⟨N₀, le_max_left 1 _, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (le_max_left 1 _) hN
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hstep_lt : max 1 L / (N : ℝ) < δ := by
    have h1 : max 1 L / δ < (N₀ : ℝ) := by
      have hf : max 1 L / δ < ((Nat.floor (max 1 L / δ) + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le hf (by exact_mod_cast le_max_right 1 _)
    have h2 : max 1 L / δ < (N : ℝ) := lt_of_lt_of_le h1 (by exact_mod_cast hN)
    rw [div_lt_iff₀ hN_rpos]
    rw [div_lt_iff₀ hδ_pos] at h2
    linarith
  have h1_lt : 1 / (N : ℝ) < δ := lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left 1 L) hN_rpos.le) hstep_lt
  have hL_lt : L / (N : ℝ) < δ := lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_right 1 L) hN_rpos.le) hstep_lt
  let sPt : ℕ → ℝ := fun a => (a : ℝ) / (N : ℝ)
  let tPt : ℕ → ℝ := fun b => (b : ℝ) * L / (N : ℝ)
  have hsPt_mem : ∀ a ≤ N, sPt a ∈ Set.Icc (0 : ℝ) 1 := fun a ha =>
    ⟨div_nonneg (Nat.cast_nonneg a) hN_rpos.le, (div_le_one hN_rpos).2 (by exact_mod_cast ha)⟩
  have htPt_mem : ∀ b ≤ N, tPt b ∈ Set.Icc (0 : ℝ) L := fun b hb =>
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg b) hL.le) hN_rpos.le,
      by rw [div_le_iff₀ hN_rpos, mul_comm L]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hL.le⟩
  have hre_pos : ∀ p ∈ K, ∀ q ∈ K, dist p q < δ → 0 < (H q / H p).re := by
    intro p hp q hq hdist
    have h1 : ‖H q - H p‖ < μ := by simpa only [dist_eq_norm] using hδ q hq p hp (by rwa [dist_comm])
    have h2 : μ ≤ ‖H p‖ := hmin hp
    exact re_div_pos_of_norm_sub_lt (hne p hp) (lt_of_lt_of_le h1 h2)
  have hrow_eq : ∀ a < N, stepWind L (fun t => H (sPt a, t)) N =
      stepWind L (fun t => H (sPt (a + 1), t)) N := by
    intro a ha
    have hdiff_eq : stepWind L (fun t => H (sPt (a + 1), t)) N -
        stepWind L (fun t => H (sPt a, t)) N =
        ∑ b ∈ Finset.range N,
          (Complex.arg (H (sPt (a + 1), tPt (b + 1)) / H (sPt a, tPt (b + 1))) -
           Complex.arg (H (sPt (a + 1), tPt b) / H (sPt a, tPt b))) := by
      unfold stepWind
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_lt : b < N := Finset.mem_range.1 hb
      have hp00 : (sPt a, tPt b) ∈ K := ⟨hsPt_mem a (by omega), htPt_mem b (by omega)⟩
      have hp01 : (sPt (a + 1), tPt b) ∈ K := ⟨hsPt_mem (a + 1) (by omega), htPt_mem b (by omega)⟩
      have hp10 : (sPt a, tPt (b + 1)) ∈ K := ⟨hsPt_mem a (by omega), htPt_mem (b + 1) (by omega)⟩
      have hp11 : (sPt (a + 1), tPt (b + 1)) ∈ K := ⟨hsPt_mem (a + 1) (by omega), htPt_mem (b + 1) (by omega)⟩
      have hd_s : ∀ t : ℝ, dist (sPt a, t) (sPt (a + 1), t) < δ := fun t => by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have heq : sPt a - sPt (a + 1) = -(1 / (N : ℝ)) := by
          dsimp only [sPt]; push_cast; ring
        rw [heq, abs_neg, abs_of_pos (div_pos zero_lt_one hN_rpos)]
        exact h1_lt
      have hd_t : ∀ s : ℝ, dist (s, tPt b) (s, tPt (b + 1)) < δ := fun s => by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        have heq : tPt b - tPt (b + 1) = -(L / (N : ℝ)) := by
          dsimp only [tPt]; push_cast; ring
        rw [heq, abs_neg, abs_of_pos (div_pos hL hN_rpos)]
        exact hL_lt
      exact arg_square_identity (hne _ hp00) (hne _ hp10) (hne _ hp01)
        (hre_pos _ hp00 _ hp10 (hd_t _)) (hre_pos _ hp10 _ hp11 (hd_s _))
        (hre_pos _ hp00 _ hp01 (hd_s _)) (hre_pos _ hp01 _ hp11 (hd_t _))
    have htele : (∑ b ∈ Finset.range N,
        (Complex.arg (H (sPt (a + 1), tPt (b + 1)) / H (sPt a, tPt (b + 1))) -
         Complex.arg (H (sPt (a + 1), tPt b) / H (sPt a, tPt b)))) = 0 := by
      rw [Finset.sum_range_sub (fun b => Complex.arg (H (sPt (a + 1), tPt b) / H (sPt a, tPt b)))]
      have ht0 : tPt 0 = 0 := by dsimp only [tPt]; simp
      have htN : tPt N = L := by dsimp only [tPt]; field_simp [hN_rpos.ne']
      rw [ht0, htN, hper (sPt (a + 1)) (hsPt_mem (a + 1) (by omega)),
        hper (sPt a) (hsPt_mem a (by omega)), sub_self]
    linarith
  have hind : ∀ a ≤ N, stepWind L (fun t => H (sPt 0, t)) N = stepWind L (fun t => H (sPt a, t)) N := by
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih => intro ha; exact (ih (by omega)).trans (hrow_eq a (by omega))
  have hs0 : sPt 0 = 0 := by dsimp only [sPt]; simp
  have hsN : sPt N = 1 := by dsimp only [sPt]; exact div_self hN_rpos.ne'
  have hfinal := hind N le_rfl
  rwa [hs0, hsN] at hfinal

theorem stepWind_const (L : ℝ) {c : ℂ} (hc : c ≠ 0) (N : ℕ) :
    stepWind L (fun _ => c) N = 0 := by
  unfold stepWind
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [div_self hc, Complex.arg_one]

theorem stepWind_eq_of_re_div_nonneg {L : ℝ} (hL : 0 < L) {f p : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) L)) (hp_cont : ContinuousOn p (Set.Icc (0 : ℝ) L))
    (hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) L, f t ≠ 0) (hp_ne : ∀ t ∈ Set.Icc (0 : ℝ) L, p t ≠ 0)
    (hf_per : f 0 = f L) (hp_per : p 0 = p L)
    (hre : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 ≤ (f t / p t).re) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → stepWind L f N = stepWind L p N := by
  let H : ℝ × ℝ → ℂ := fun q => ((1 - q.1 : ℝ) : ℂ) * f q.2 + (q.1 : ℂ) * p q.2
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun q : ℝ × ℝ => f q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L) :=
      hf_cont.comp continuous_snd.continuousOn fun _ h => h.2
    have h3 : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have h4 : ContinuousOn (fun q : ℝ × ℝ => p q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L) :=
      hp_cont.comp continuous_snd.continuousOn fun _ h => h.2
    exact (h1.mul h2).add (h3.mul h4)
  have hH_ne : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) L, H q ≠ 0 := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩ h0
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · dsimp only [H] at h0
      simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at h0
      exact hf_ne t ht h0
    · have hdiv0 : H (s, t) / p t = 0 := by rw [h0, zero_div]
      have hdiv_eq : H (s, t) / p t = ((1 - s : ℝ) : ℂ) * (f t / p t) + (s : ℂ) := by
        dsimp only [H]
        rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ (hp_ne t ht)]
      rw [hdiv_eq] at hdiv0
      have hre0 := congrArg Complex.re hdiv0
      rw [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre0
      have hprod : 0 ≤ (1 - s) * (f t / p t).re := mul_nonneg (by linarith) (hre t ht)
      linarith
  have hH_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = H (s, L) := fun s _ => by
    dsimp only [H]; rw [hf_per, hp_per]
  obtain ⟨N₀, hN₀, hEq⟩ := homotopy_stepWind_eq hL H hH_cont hH_ne hH_per
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  have h := hEq N hN
  have hf_eq : (fun t => H (0, t)) = f := by
    ext t; dsimp only [H]; simp
  have hp_eq : (fun t => H (1, t)) = p := by
    ext t; dsimp only [H]; simp
  rwa [hf_eq, hp_eq] at h

/-- Winding angle of `t ↦ -exp (I * ψ t)` for a continuous real phase `ψ : ℝ → ℝ` equals
`ψ L - ψ 0` for all sufficiently large `N`. -/
theorem stepWind_neg_exp_lift {L : ℝ} (hL : 0 < L) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc (0 : ℝ) L)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      stepWind L (fun t => -Complex.exp (Complex.I * (ψ t : ℂ))) N = ψ L - ψ 0 := by
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hψ
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif Real.pi Real.pi_pos
  let N₀ : ℕ := max 1 (Nat.floor (L / δ) + 1)
  refine ⟨N₀, le_max_left 1 _, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (le_max_left 1 _) hN
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_lt : L / (N : ℝ) < δ := by
    have h1 : L / δ < (N₀ : ℝ) := by
      have hf : L / δ < ((Nat.floor (L / δ) + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le hf (by exact_mod_cast le_max_right 1 _)
    have h2 : L / δ < (N : ℝ) := lt_of_lt_of_le h1 (by exact_mod_cast hN)
    rw [div_lt_iff₀ hN_rpos]
    rw [div_lt_iff₀ hδ_pos] at h2
    linarith
  let tPt : ℕ → ℝ := fun k => (k : ℝ) * L / (N : ℝ)
  have htPt_mem : ∀ k ≤ N, tPt k ∈ Set.Icc (0 : ℝ) L := fun k hk =>
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg k) hL.le) hN_rpos.le,
      by rw [div_le_iff₀ hN_rpos, mul_comm L]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hL.le⟩
  unfold stepWind
  have hsum : (∑ k ∈ Finset.range N,
      Complex.arg ((-Complex.exp (Complex.I * (ψ (tPt (k + 1)) : ℂ))) /
        (-Complex.exp (Complex.I * (ψ (tPt k) : ℂ))))) =
      ∑ k ∈ Finset.range N, (ψ (tPt (k + 1)) - ψ (tPt k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < N := Finset.mem_range.1 hk
    have hdist : dist (tPt (k + 1)) (tPt k) < δ := by
      rw [Real.dist_eq]
      have heq : tPt (k + 1) - tPt k = L / (N : ℝ) := by dsimp only [tPt]; push_cast; ring
      rw [heq, abs_of_pos (div_pos hL hN_rpos)]
      exact hL_lt
    have hψ_lt : |ψ (tPt (k + 1)) - ψ (tPt k)| < Real.pi := by
      simpa only [Real.dist_eq] using
        hδ _ (htPt_mem (k + 1) (by omega)) _ (htPt_mem k (by omega)) hdist
    rw [neg_div_neg_eq, ← Complex.exp_sub, ← mul_sub, ← Complex.ofReal_sub, mul_comm Complex.I]
    rw [Complex.exp_mul_I]
    set θ : ℝ := ψ (tPt (k + 1)) - ψ (tPt k)
    have hIoc : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [abs_lt] at hψ_lt; exact ⟨hψ_lt.1, hψ_lt.2.le⟩
    have h1 : Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I =
        ((1 : ℝ) : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_one, one_mul]
    rw [h1]
    exact Complex.arg_mul_cos_add_sin_mul_I zero_lt_one hIoc
  rw [hsum, Finset.sum_range_sub (fun k => ψ (tPt k))]
  have ht0 : tPt 0 = 0 := by dsimp only [tPt]; simp
  have htN : tPt N = L := by dsimp only [tPt]; field_simp [hN_rpos.ne']
  rw [ht0, htN]

end CircleProof

end P3Tripod
