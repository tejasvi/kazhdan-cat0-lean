import PaperIII.Proofs.CAT0.Convexity
/-!
# B+ library, item 5: the completion of a CAT(0) space is CAT(0) (BH II.3, used in 5.13)

For a CAT(0) space `X` (geodesic + CN at midpoints), the metric completion
`UniformSpace.Completion X` is a Hadamard space:
* geodesics: the points `gpt x_n y_n λ` at fraction `λ` of `[x_n, y_n]` form Cauchy sequences when
  `x_n → p`, `y_n → q`, by the convexity of the metric (`dist_geod_geod`); their limits form a
  geodesic from `p` to `q`;
* CN inequality: approximate midpoints converge to the midpoints `gpt x_n y_n ½` (CN in `X`), and
  the CN inequality at those passes to the limit.
-/

namespace PaperIII.CAT0

open Metric Set Filter Topology UniformSpace

variable {X : Type*} [MetricSpace X]

theorem exists_seq_tendsto_completion (p : Completion X) :
    ∃ u : ℕ → X, Tendsto (fun n => (u n : Completion X)) atTop (𝓝 p) := by
  have h := Metric.denseRange_iff.1 (Completion.denseRange_coe (α := X))
  choose u hu using fun n : ℕ => h p (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨u, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [dist_comm]; exact (hu n).le

/-- The point at fraction `l` of the geodesic `[x,y]`. -/
noncomputable def gpt (x y : X) (l : ℝ) : X := geodPt x y (l * dist x y)

theorem gpt_mem {x y : X} {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    l * dist x y ∈ Icc (0 : ℝ) (dist x y) :=
  ⟨mul_nonneg hl.1 dist_nonneg, by nlinarith [hl.2, dist_nonneg (x := x) (y := y)]⟩

theorem dist_gpt_gpt (hX : IsCAT0 X) (x y x' y' : X) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    dist (gpt x y l) (gpt x' y' l) ≤ (1 - l) * dist x x' + l * dist y y' :=
  dist_geod_geod hX (isGeod_geodPt hX x y) (isGeod_geodPt hX x' y') hl

theorem dist_gpt_same (hX : IsCAT0 X) (x y : X) {l m : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hm : m ∈ Icc (0 : ℝ) 1) : dist (gpt x y l) (gpt x y m) = |l - m| * dist x y := by
  unfold gpt
  rw [(isGeod_geodPt hX x y).2.2 _ (gpt_mem hl) _ (gpt_mem hm), ← sub_mul, abs_mul,
    abs_of_nonneg (dist_nonneg (x := x) (y := y))]

theorem gpt_zero (hX : IsCAT0 X) (x y : X) : gpt x y 0 = x := by
  unfold gpt; rw [zero_mul]; exact (isGeod_geodPt hX x y).1

theorem gpt_one (hX : IsCAT0 X) (x y : X) : gpt x y 1 = y := by
  unfold gpt; rw [one_mul]; exact (isGeod_geodPt hX x y).2.1

theorem dist_gpt_half_left (hX : IsCAT0 X) (x y : X) :
    dist x (gpt x y (1 / 2)) = dist x y / 2 := by
  unfold gpt
  rw [(isGeod_geodPt hX x y).dist_left (gpt_mem ⟨by norm_num, by norm_num⟩)]; ring

theorem dist_gpt_half_right (hX : IsCAT0 X) (x y : X) :
    dist (gpt x y (1 / 2)) y = dist x y / 2 := by
  unfold gpt
  rw [(isGeod_geodPt hX x y).dist_right (gpt_mem ⟨by norm_num, by norm_num⟩)]; ring

theorem tendsto_dist_coe {u v : ℕ → X} {p q : Completion X}
    (hu : Tendsto (fun n => (u n : Completion X)) atTop (𝓝 p))
    (hv : Tendsto (fun n => (v n : Completion X)) atTop (𝓝 q)) :
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist p q)) := by
  have := hu.dist hv
  simpa only [Completion.dist_eq] using this

/-- The completion of a CAT(0) space is geodesic. -/
theorem completion_isGeodesic (hX : IsCAT0 X) : IsGeodesicSpace (Completion X) := by
  intro p q
  have : Nonempty (Completion X) := ⟨p⟩
  obtain ⟨u, hu⟩ := exists_seq_tendsto_completion p
  obtain ⟨v, hv⟩ := exists_seq_tendsto_completion q
  have hcu := hu.cauchySeq
  have hcv := hv.cauchySeq
  have hcl : ∀ l ∈ Icc (0 : ℝ) 1,
      CauchySeq (fun n => ((gpt (u n) (v n) l : X) : Completion X)) := by
    intro l hl
    rw [Metric.cauchySeq_iff] at hcu hcv ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcu ε hε
    obtain ⟨N₂, hN₂⟩ := hcv ε hε
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have h1 := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 := hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [Completion.dist_eq] at h1 h2 ⊢
    have h3 := dist_gpt_gpt hX (u m) (v m) (u n) (v n) hl
    have h4 : (1 - l) * dist (u m) (u n) + l * dist (v m) (v n) < ε := by
      have hl1 : 0 ≤ 1 - l := by linarith [hl.2]
      rcases hl.1.lt_or_eq with hl0 | hl0
      · nlinarith [mul_le_mul_of_nonneg_left h1.le hl1]
      · rw [← hl0]; simpa using h1
    linarith
  set γ : ℝ → Completion X := fun l =>
    limUnder atTop (fun n => ((gpt (u n) (v n) l : X) : Completion X))
  have hγ : ∀ l ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => ((gpt (u n) (v n) l : X) : Completion X)) atTop (𝓝 (γ l)) := fun l hl =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcl l hl))
  have huv := tendsto_dist_coe hu hv
  have hγdist : ∀ l ∈ Icc (0 : ℝ) 1, ∀ m ∈ Icc (0 : ℝ) 1,
      dist (γ l) (γ m) = |l - m| * dist p q := by
    intro l hl m hm
    have h1 := (hγ l hl).dist (hγ m hm)
    simp only [Completion.dist_eq, dist_gpt_same hX _ _ hl hm] at h1
    exact tendsto_nhds_unique h1 (huv.const_mul _)
  have hγ0 : γ 0 = p := by
    have h := hγ 0 ⟨le_rfl, zero_le_one⟩
    simp only [gpt_zero hX] at h
    exact tendsto_nhds_unique h hu
  have hγ1 : γ 1 = q := by
    have h := hγ 1 ⟨zero_le_one, le_rfl⟩
    simp only [gpt_one hX] at h
    exact tendsto_nhds_unique h hv
  rcases (dist_nonneg (x := p) (y := q)).lt_or_eq with hD | hD
  · refine ⟨fun t => γ (t / dist p q), ?_, ?_, ?_⟩
    · simp only [zero_div]; exact hγ0
    · simp only [div_self hD.ne']; exact hγ1
    · intro s hs t ht
      have hs' : s / dist p q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hD.le, (div_le_one hD).mpr hs.2⟩
      have ht' : t / dist p q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hD.le, (div_le_one hD).mpr ht.2⟩
      simp only
      rw [hγdist _ hs' _ ht', ← sub_div, abs_div, abs_of_pos hD, div_mul_cancel₀ _ hD.ne']
  · refine ⟨fun _ => p, rfl, (dist_eq_zero.mp hD.symm), ?_⟩
    intro s hs t ht
    rw [← hD] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp [hs0, ht0]

/-- The completion of a CAT(0) space satisfies the CN inequality. -/
theorem completion_CN (hX : IsCAT0 X) : CNInequality (Completion X) := by
  intro p q m z hpm hmq
  obtain ⟨u, hu⟩ := exists_seq_tendsto_completion p
  obtain ⟨v, hv⟩ := exists_seq_tendsto_completion q
  obtain ⟨w, hw⟩ := exists_seq_tendsto_completion m
  obtain ⟨y, hy⟩ := exists_seq_tendsto_completion z
  set μ : ℕ → X := fun n => gpt (u n) (v n) (1 / 2)
  have hcn : ∀ (e : X) (n : ℕ), dist e (μ n) ^ 2 ≤
      dist e (u n) ^ 2 / 2 + dist e (v n) ^ 2 / 2 - dist (u n) (v n) ^ 2 / 4 :=
    fun e n => hX.2 (u n) (v n) (μ n) e (dist_gpt_half_left hX _ _) (dist_gpt_half_right hX _ _)
  have tuv := tendsto_dist_coe hu hv
  have twu := tendsto_dist_coe hw hu
  have twv := tendsto_dist_coe hw hv
  have hsq : Tendsto (fun n => dist (w n) (μ n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => hcn (w n) n) ?_
    have h := (((twu.pow 2).div_const 2).add ((twv.pow 2).div_const 2)).sub
      ((tuv.pow 2).div_const 4)
    have e : dist m p ^ 2 / 2 + dist m q ^ 2 / 2 - dist p q ^ 2 / 4 = 0 := by
      rw [dist_comm m p, hpm, hmq]; ring
    rw [e] at h
    exact h
  have hd : Tendsto (fun n => dist (w n) (μ n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Function.comp_def, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] at h
    exact h
  have hμm : Tendsto (fun n => (μ n : Completion X)) atTop (𝓝 m) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg)
      (fun n => dist_triangle (μ n : Completion X) (w n : Completion X) m) ?_
    have h1 : Tendsto (fun n => dist (μ n : Completion X) (w n : Completion X)) atTop (𝓝 0) := by
      simp only [Completion.dist_eq, dist_comm (μ _) (w _)]; exact hd
    have h2 := tendsto_iff_dist_tendsto_zero.1 hw
    simpa using h1.add h2
  have tyμ := tendsto_dist_coe hy hμm
  have tyu := tendsto_dist_coe hy hu
  have tyv := tendsto_dist_coe hy hv
  exact le_of_tendsto_of_tendsto' (tyμ.pow 2)
    ((((tyu.pow 2).div_const 2).add ((tyv.pow 2).div_const 2)).sub ((tuv.pow 2).div_const 4))
    (fun n => hcn (y n) n)

/-- **The completion of a CAT(0) space is CAT(0)**, hence a Hadamard space. -/
theorem completion_isCAT0 (hX : IsCAT0 X) : IsCAT0 (Completion X) :=
  ⟨completion_isGeodesic hX, completion_CN hX⟩

theorem completion_isHadamard (hX : IsCAT0 X) : IsHadamard (Completion X) :=
  ⟨inferInstance, completion_isCAT0 hX⟩

end PaperIII.CAT0
