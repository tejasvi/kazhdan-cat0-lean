import PaperIII.Proofs.CAT0.FirstVariation
import PaperIII.Proofs.CAT0.Completion
import PaperIII.Statements.SecBplus
/-!
# B+ assemblies: the scaled tangent limit, `Log_b`, Lemma (2.4) and the completion

* `tendsto_scaled_dist`: for `x, y ≠ b` and `r, s ≥ 0`,
  `λ⁻¹ d(c_x(λr), c_y(λs)) → √(r² + s² − 2rs cos ∠_b(x,y))` as `λ → 0⁺`.
* `Log hX ξ₀ x = (d(b,x), [x]_b) ∈ T_bX` (the apex `(0, ξ₀)` for `x = b`, any `ξ₀ ∈ S_bX`),
  `Log_fst` (`|Log_b x| = d(b,x)`) and `tanDist_Log_le` (`Log_b` is 1-Lipschitz).
* `tangent_limit : stmt_tangent_limit` (main.tex (2.4)), `completion_CAT0 : stmt_completion_CAT0`.
-/

namespace PaperIII

namespace CAT0

open Metric Set Filter Topology

variable {X : Type*} [MetricSpace X]

theorem coneDistFn_eq {Y : Type*} (dY : Y → Y → ℝ) (p q : NNReal × Y) :
    coneDistFn dY p q = Real.sqrt ((p.1 : ℝ) ^ 2 + (q.1 : ℝ) ^ 2 -
      2 * (p.1 : ℝ) * (q.1 : ℝ) * Real.cos (min (dY p.2 q.2) Real.pi)) := rfl

theorem tendsto_pair_smul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun lam : ℝ => (lam * r, lam * s)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
  have key : ∀ {k : ℝ}, 0 < k → Tendsto (fun lam : ℝ => lam * k) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    intro k hk
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht => mul_pos ht hk⟩
    have h : Tendsto (fun lam : ℝ => lam * k) (𝓝 0) (𝓝 (0 * k)) :=
      (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const k
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact (key hr).prodMk (key hs)

/-- **The scaled tangent limit.** -/
theorem tendsto_scaled_dist (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun lam : ℝ => lam⁻¹ * dist (geodPt b x (lam * r)) (geodPt b y (lam * s)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (alexAngle b x y)))) := by
  have hDx : 0 < dist b x := dist_pos.mpr (Ne.symm hx)
  have hDy : 0 < dist b y := dist_pos.mpr (Ne.symm hy)
  have hcx := isGeod_geodPt hX b x
  have hcy := isGeod_geodPt hX b y
  rcases hr.lt_or_eq with hr0 | hr0
  · rcases hs.lt_or_eq with hs0 | hs0
    · -- the main case `r, s > 0`
      have hθ : Tendsto (fun lam : ℝ => angF b x y (lam * r, lam * s)) (𝓝[>] (0 : ℝ))
          (𝓝 (alexAngle b x y)) := (tendsto_angF hX hx hy).comp (tendsto_pair_smul hr0 hs0)
      have hlim : Tendsto (fun lam : ℝ =>
          Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (angF b x y (lam * r, lam * s))))
          (𝓝[>] (0 : ℝ))
          (𝓝 (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (alexAngle b x y)))) :=
        (Real.continuous_sqrt.tendsto _).comp
          (tendsto_const_nhds.sub
            (tendsto_const_nhds.mul ((Real.continuous_cos.tendsto _).comp hθ)))
      refine hlim.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min (dist b x / r) (dist b y / s) by
        positivity)] with lam hlam
      have hl0 : 0 < lam := hlam.1
      have hlr : lam * r ≤ dist b x := by
        have h := hlam.2.trans (min_le_left _ _); rw [le_div_iff₀ hr0] at h; exact h
      have hls : lam * s ≤ dist b y := by
        have h := hlam.2.trans (min_le_right _ _); rw [le_div_iff₀ hs0] at h; exact h
      have hlrp : 0 < lam * r := mul_pos hl0 hr0
      have hlsp : 0 < lam * s := mul_pos hl0 hs0
      obtain ⟨hb1, hb2⟩ := geodPt_dist_bounds hX ⟨hlrp.le, hlr⟩ ⟨hlsp.le, hls⟩
      have hcos := cos_compAngle hlrp hlsp hb1 hb2
      set d := dist (geodPt b x (lam * r)) (geodPt b y (lam * s))
      have hang : angF b x y (lam * r, lam * s) = compAngle (lam * r) (lam * s) d := rfl
      rw [hang, hcos]
      have hd2 : (lam⁻¹ * d) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s *
          (((lam * r) ^ 2 + (lam * s) ^ 2 - d ^ 2) / (2 * (lam * r) * (lam * s))) := by
        field_simp; ring
      rw [← hd2, Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hl0.le) dist_nonneg)]
    · -- `s = 0`
      subst hs0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < dist b x / r by positivity)] with lam hlam
      have hl0 : 0 < lam := hlam.1
      have hlr : lam * r ≤ dist b x := by rw [← le_div_iff₀ hr0]; exact hlam.2
      have e1 : geodPt b y (lam * 0) = b := by rw [mul_zero]; exact hcy.1
      have e2 : dist (geodPt b x (lam * r)) b = lam * r := by
        rw [dist_comm]; exact hcx.dist_left ⟨(mul_pos hl0 hr0).le, hlr⟩
      rw [e1, e2, show r ^ 2 + (0 : ℝ) ^ 2 - 2 * r * 0 * Real.cos (alexAngle b x y) = r ^ 2 by ring,
        Real.sqrt_sq hr]
      field_simp
  · -- `r = 0`
    subst hr0
    rcases hs.lt_or_eq with hs0 | hs0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < dist b y / s by positivity)] with lam hlam
      have hl0 : 0 < lam := hlam.1
      have hls : lam * s ≤ dist b y := by rw [← le_div_iff₀ hs0]; exact hlam.2
      have e1 : geodPt b x (lam * 0) = b := by rw [mul_zero]; exact hcx.1
      have e2 : dist b (geodPt b y (lam * s)) = lam * s :=
        hcy.dist_left ⟨(mul_pos hl0 hs0).le, hls⟩
      rw [e1, e2, show (0 : ℝ) ^ 2 + s ^ 2 - 2 * 0 * s * Real.cos (alexAngle b x y) = s ^ 2 by ring,
        Real.sqrt_sq hs]
      field_simp
    · subst hs0
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun lam => ?_)
      simp only [mul_zero, hcx.1, hcy.1, dist_self]
      simp

open Classical in
/-- The logarithm `Log_b x = (d(b,x), [x]_b)`; the apex `(0, ξ₀)` for `x = b`. -/
noncomputable def Log (hX : IsCAT0 X) {b : X} (ξ₀ : DirSpace b) (x : X) : TanCone b :=
  if h : x = b then (0, ξ₀) else (⟨dist b x, dist_nonneg⟩, dirConst hX ⟨x, h⟩)

/-- `|Log_b x| = d(b,x)`. -/
theorem Log_fst (hX : IsCAT0 X) {b : X} (ξ₀ : DirSpace b) (x : X) :
    ((Log hX ξ₀ x).1 : ℝ) = dist b x := by
  unfold Log
  split_ifs with h
  · subst h; simp
  · rfl

theorem tanDist_apex_left {b : X} (ξ : DirSpace b) (w : TanCone b) :
    tanDist b (0, ξ) w = (w.1 : ℝ) := by
  unfold tanDist
  rw [coneDistFn_eq]
  have e : ((0 : NNReal) : ℝ) ^ 2 + (w.1 : ℝ) ^ 2 -
      2 * ((0 : NNReal) : ℝ) * (w.1 : ℝ) * Real.cos (min (dirDist b ξ w.2) Real.pi) =
      (w.1 : ℝ) ^ 2 := by simp
  rw [e]
  exact Real.sqrt_sq (NNReal.coe_nonneg _)

theorem tanDist_apex_right {b : X} (ξ : DirSpace b) (w : TanCone b) :
    tanDist b w (0, ξ) = (w.1 : ℝ) := by
  unfold tanDist
  rw [coneDistFn_eq]
  have e : (w.1 : ℝ) ^ 2 + ((0 : NNReal) : ℝ) ^ 2 -
      2 * (w.1 : ℝ) * ((0 : NNReal) : ℝ) * Real.cos (min (dirDist b w.2 ξ) Real.pi) =
      (w.1 : ℝ) ^ 2 := by simp
  rw [e]
  exact Real.sqrt_sq (NNReal.coe_nonneg _)

/-- The cone distance of two logarithms of points `≠ b`. -/
theorem tanDist_Log_Log (hX : IsCAT0 X) {b : X} (ξ₀ : DirSpace b) {x y : X} (hx : x ≠ b)
    (hy : y ≠ b) :
    tanDist b (Log hX ξ₀ x) (Log hX ξ₀ y) = Real.sqrt (dist b x ^ 2 + dist b y ^ 2 -
      2 * dist b x * dist b y * Real.cos (alexAngle b x y)) := by
  unfold Log tanDist
  rw [dif_neg hx, dif_neg hy, coneDistFn_eq, dirDist_const hX ⟨x, hx⟩ ⟨y, hy⟩,
    min_eq_left (alexAngle_le_pi hX hx hy)]
  rfl

/-- **`Log_b` is 1-Lipschitz** (main.tex (2.4)). -/
theorem tanDist_Log_le (hX : IsCAT0 X) {b : X} (ξ₀ : DirSpace b) (x y : X) :
    tanDist b (Log hX ξ₀ x) (Log hX ξ₀ y) ≤ dist x y := by
  by_cases hx : x = b
  · have hLx : Log hX ξ₀ x = (0, ξ₀) := by unfold Log; rw [dif_pos hx]
    rw [hLx, tanDist_apex_left, Log_fst, hx]
  · by_cases hy : y = b
    · have hLy : Log hX ξ₀ y = (0, ξ₀) := by unfold Log; rw [dif_pos hy]
      rw [hLy, tanDist_apex_right, Log_fst, hy, dist_comm]
    · rw [tanDist_Log_Log hX ξ₀ hx hy]
      calc Real.sqrt (dist b x ^ 2 + dist b y ^ 2 -
            2 * dist b x * dist b y * Real.cos (alexAngle b x y))
          ≤ Real.sqrt (dist x y ^ 2) := Real.sqrt_le_sqrt (dist_sq_ge_cos hX hx hy)
        _ = dist x y := Real.sqrt_sq dist_nonneg

end CAT0

universe u

/-- **The tangent limit (2.4)** (auxiliary fact of §2). -/
theorem tangent_limit : stmt_tangent_limit.{u} := by
  intro X _ hX b x y hx hy
  have hX0 := hX.2
  have hDx : 0 ≤ dist b x := dist_nonneg
  have hDy : 0 ≤ dist b y := dist_nonneg
  have hcone : coneDistFn (alexAngle b) (⟨dist b x, dist_nonneg⟩, x) (⟨dist b y, dist_nonneg⟩, y) =
      Real.sqrt (dist b x ^ 2 + dist b y ^ 2 -
        2 * dist b x * dist b y * Real.cos (alexAngle b x y)) := by
    rw [CAT0.coneDistFn_eq, min_eq_left (CAT0.alexAngle_le_pi hX0 hx hy)]
    rfl
  refine ⟨CAT0.alexAngle_self hX0 hx, ?_, ?_⟩
  · rw [hcone]
    exact CAT0.tendsto_scaled_dist hX0 hx hy hDx hDy
  · rw [hcone]
    calc Real.sqrt (dist b x ^ 2 + dist b y ^ 2 -
          2 * dist b x * dist b y * Real.cos (alexAngle b x y))
        ≤ Real.sqrt (dist x y ^ 2) := Real.sqrt_le_sqrt (CAT0.dist_sq_ge_cos hX0 hx hy)
      _ = dist x y := Real.sqrt_sq dist_nonneg

/-- **The completion of a CAT(0) space is a Hadamard space** (auxiliary fact). -/
theorem completion_CAT0 : stmt_completion_CAT0.{u} :=
  fun _ _ hX => CAT0.completion_isHadamard hX

end PaperIII
