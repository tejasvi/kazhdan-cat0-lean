import P23.Helly.Spec
/-!
# The iterated cone map on the cube

For an abstract geodesic combination `C : CombData X` and points `p : Fin (d+1) → X`,
`coneMap C d p : (Fin d → ℝ) → X` is defined by `coneMap 0 p x = p 0` and
`coneMap (d+1) p x = comb (coneMap d (init p) (init x)) (p last) (x last)` (the last coordinate
clamped to `[0,1]`). On the cube it is continuous, and `coneMap C d p x` lies in every
`comb`-convex set containing the points `p i` with `wt x i > 0` (`coneMap_mem`).
-/

namespace PaperIII.P23.Helly

open Set Filter Topology

variable {X : Type*} [MetricSpace X] (C : CombData X)

/-- Clamp to `[0,1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The iterated cone map. -/
noncomputable def coneMap : (d : ℕ) → (Fin (d + 1) → X) → (Fin d → ℝ) → X
  | 0, p, _ => p 0
  | d + 1, p, x => C.comb (coneMap d (fun i => p i.castSucc) (fun i => x i.castSucc))
      (p (Fin.last (d + 1))) (clamp01 (x (Fin.last d)))

theorem coneMap_zero (p : Fin 1 → X) (x : Fin 0 → ℝ) : coneMap C 0 p x = p 0 := rfl

theorem coneMap_succ (d : ℕ) (p : Fin (d + 2) → X) (x : Fin (d + 1) → ℝ) :
    coneMap C (d + 1) p x = C.comb (coneMap C d (fun i => p i.castSucc) (fun i => x i.castSucc))
      (p (Fin.last (d + 1))) (clamp01 (x (Fin.last d))) := rfl

/-! ### The weights in dimension `d + 1` versus `d` -/

theorem wt_last {d : ℕ} (x : Fin (d + 1) → ℝ) : wt x (Fin.last (d + 1)) = x (Fin.last d) := by
  have h : (Fin.last (d + 1)) = (Fin.last d).succ := rfl
  rw [h]
  simp only [wt, Fin.cases_succ]
  have : Finset.Ioi (Fin.last d) = ∅ := by
    ext k; simp [Fin.le_last]
  rw [this, Finset.prod_empty, mul_one]

theorem Ioi_castSucc {d : ℕ} (j : Fin d) :
    Finset.Ioi (j.castSucc : Fin (d + 1)) =
      insert (Fin.last d) ((Finset.Ioi j).map Fin.castSuccEmb) := by
  ext k
  simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
  constructor
  · intro hk
    by_cases hl : k = Fin.last d
    · exact Or.inl hl
    · right
      refine ⟨k.castPred hl, ?_, Fin.castSucc_castPred k hl⟩
      rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred]
      exact hk
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Fin.castSucc_lt_last j
    · exact Fin.castSucc_lt_castSucc_iff.mpr hi

theorem wt_castSucc {d : ℕ} (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    wt x i.castSucc = wt (fun k => x k.castSucc) i * (1 - x (Fin.last d)) := by
  cases i using Fin.cases with
  | zero =>
    simp only [wt, Fin.castSucc_zero, Fin.cases_zero]
    rw [Fin.prod_univ_castSucc]
  | succ j =>
    have h : (j.succ : Fin (d + 1)).castSucc = (j.castSucc).succ := rfl
    rw [h]
    simp only [wt, Fin.cases_succ]
    rw [Ioi_castSucc, Finset.prod_insert, Finset.prod_map]
    · simp only [Fin.castSuccEmb_apply]
      ring
    · simp only [Finset.mem_map, Finset.mem_Ioi, Fin.castSuccEmb_apply, not_exists, not_and]
      intro k _ hk
      exact (Fin.castSucc_ne_last k) hk

theorem wt_zero_dim (x : Fin 0 → ℝ) : wt x 0 = 1 := by
  simp [wt]

/-! ### The support property -/

/-- `coneMap C d p x` lies in every `comb`-convex set containing the `p i` with `wt x i > 0`. -/
theorem coneMap_mem (d : ℕ) (p : Fin (d + 1) → X) (x : Fin d → ℝ) (hx : x ∈ unitCube d)
    (S : Set X) (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, C.comb a b t ∈ S)
    (hp : ∀ i, 0 < wt x i → p i ∈ S) : coneMap C d p x ∈ S := by
  induction d with
  | zero =>
    rw [coneMap_zero]
    exact hp 0 (by rw [wt_zero_dim]; exact one_pos)
  | succ d ih =>
    rw [coneMap_succ]
    have ht : x (Fin.last d) ∈ Icc (0 : ℝ) 1 := hx (Fin.last d) (Set.mem_univ _)
    rw [clamp01_of_mem ht]
    set t := x (Fin.last d) with htdef
    have hx' : (fun i : Fin d => x i.castSucc) ∈ unitCube d := fun i _ => hx i.castSucc trivial
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · -- t = 1
      rw [h1, C.comb_one]
      exact hp _ (by rw [wt_last, ← htdef, h1]; exact one_pos)
    · rcases eq_or_lt_of_le ht.1 with h0 | h0
      · -- t = 0
        rw [← h0, C.comb_zero]
        refine ih (fun i => p i.castSucc) _ hx' fun i hi => hp _ ?_
        rw [wt_castSucc, ← htdef, ← h0, sub_zero, mul_one]
        exact hi
      · -- 0 < t < 1
        refine hS _ ?_ _ (hp _ (by rw [wt_last]; exact h0)) t ht
        refine ih (fun i => p i.castSucc) _ hx' fun i hi => hp _ ?_
        rw [wt_castSucc, ← htdef]
        exact mul_pos hi (by linarith)

/-! ### Continuity -/

theorem dist_comb_le (a a' q : X) (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    dist (C.comb a q s) (C.comb a' q s') ≤ dist a a' + |s - s'| * dist a' q := by
  have h1 := C.dist_comb_comb a q a' q s hs
  have h2 := C.dist_comb_param a' q s s' hs hs'
  rw [dist_self, mul_zero, add_zero] at h1
  calc dist (C.comb a q s) (C.comb a' q s')
      ≤ dist (C.comb a q s) (C.comb a' q s) + dist (C.comb a' q s) (C.comb a' q s') :=
        dist_triangle _ _ _
    _ ≤ (1 - s) * dist a a' + |s - s'| * dist a' q := add_le_add h1 h2
    _ ≤ dist a a' + |s - s'| * dist a' q := by
        have : (1 - s) * dist a a' ≤ dist a a' := by
          have := dist_nonneg (x := a) (y := a')
          nlinarith [hs.1]
        linarith

/-- `coneMap C d p` is continuous on the cube. -/
theorem continuousOn_coneMap (d : ℕ) (p : Fin (d + 1) → X) :
    ContinuousOn (coneMap C d p) (unitCube d) := by
  induction d with
  | zero => exact continuousOn_const
  | succ d ih =>
    intro x₀ hx₀
    set G' := coneMap C d (fun i => p i.castSucc)
    set init : (Fin (d + 1) → ℝ) → (Fin d → ℝ) := fun x i => x i.castSucc
    have hinit : Continuous init := continuous_pi fun i => continuous_apply _
    have hmaps : MapsTo init (unitCube (d + 1)) (unitCube d) := fun x hx i _ => hx i.castSucc trivial
    have hG' : ContinuousWithinAt (fun x => G' (init x)) (unitCube (d + 1)) x₀ :=
      (ih _ (init x₀) (hmaps hx₀)).comp hinit.continuousWithinAt hmaps
    have hs : Continuous fun x : Fin (d + 1) → ℝ => clamp01 (x (Fin.last d)) :=
      continuous_clamp01.comp (continuous_apply _)
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hbound : ∀ x, dist (coneMap C (d + 1) p x) (coneMap C (d + 1) p x₀) ≤
        dist (G' (init x)) (G' (init x₀)) +
          |clamp01 (x (Fin.last d)) - clamp01 (x₀ (Fin.last d))| *
            dist (G' (init x₀)) (p (Fin.last (d + 1))) := fun x =>
      dist_comb_le C _ _ _ _ _ (clamp01_mem _) (clamp01_mem _)
    refine squeeze_zero (fun _ => dist_nonneg) hbound ?_
    have h1 : Tendsto (fun x => dist (G' (init x)) (G' (init x₀))) (𝓝[unitCube (d + 1)] x₀)
        (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.mp hG')
      exact this
    have h2 : Tendsto (fun x => |clamp01 (x (Fin.last d)) - clamp01 (x₀ (Fin.last d))| *
        dist (G' (init x₀)) (p (Fin.last (d + 1)))) (𝓝[unitCube (d + 1)] x₀) (𝓝 0) := by
      have hc : Tendsto (fun x : Fin (d + 1) → ℝ => clamp01 (x (Fin.last d)))
          (𝓝[unitCube (d + 1)] x₀) (𝓝 (clamp01 (x₀ (Fin.last d)))) :=
        hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have := ((hc.sub_const (clamp01 (x₀ (Fin.last d)))).abs).mul_const
        (dist (G' (init x₀)) (p (Fin.last (d + 1))))
      simpa using this
    simpa using h1.add h2

end PaperIII.P23.Helly
