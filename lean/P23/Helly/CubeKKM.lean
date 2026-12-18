import P23.Helly.Spec
/-!
# The KKM lemma on the cube from the cubical Sperner lemma

* `cubeKKMClosed_of_sperner`: `CubeSperner d → CubeKKMClosed d`.
* `cubeKKMOpen_of_closed`: `CubeKKMClosed d → CubeKKMOpen d`.

Both proofs use the Lebesgue number lemma on the compact cube `[0,1]^d`, so no case analysis on
empty sets is needed. For the closed lemma, if no point of the cube lies in all `F j`, the open
sets `(F j)ᶜ` cover the cube; with a Lebesgue number `δ` and `1 / N < δ`, label the grid point `u`
by some `j` with `0 < wt (u / N) j` and `u / N ∈ F j`. The boundary conditions of `CubeSperner`
hold because `wt x (i+1) = 0` when `x i = 0` and `wt x i = 0` when `x i = 1`, and a fully
labelled Kuhn cell lies in a ball of radius `δ` around its base point, which is contained in some
`(F j)ᶜ`, while a vertex labelled `j` lies in `F j`. For the open lemma, the closed sets
`closure {y | ball y δ ⊆ O j ∩ {wt · j > 0}}` (with a Lebesgue number `δ` for the cover by the
open sets `O j ∩ {wt · j > 0}`) satisfy the closed KKM hypothesis and lie inside `O j`.
-/

namespace PaperIII.P23.Helly

open Set

/-! ### The staircase weights -/

theorem wt_zero {d : ℕ} (x : Fin d → ℝ) : wt x 0 = ∏ k, (1 - x k) := rfl

theorem wt_succ {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    wt x j.succ = x j * ∏ k ∈ Finset.Ioi j, (1 - x k) := rfl

/-- `wt x (i+1) = 0` when `x i = 0`. -/
theorem wt_succ_eq_zero {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (h : x i = 0) :
    wt x i.succ = 0 := by
  rw [wt_succ, h, zero_mul]

/-- `wt x i = 0` when `x i = 1`. -/
theorem wt_castSucc_eq_zero {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (h : x i = 1) :
    wt x i.castSucc = 0 := by
  rcases Fin.eq_zero_or_eq_succ i.castSucc with h0 | ⟨j, hj⟩
  · rw [h0, wt_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
  · have hji : j < i := by
      have hv := congrArg Fin.val hj
      rw [Fin.val_castSucc, Fin.val_succ] at hv
      rw [Fin.lt_def]
      omega
    rw [hj, wt_succ, Finset.prod_eq_zero (Finset.mem_Ioi.2 hji) (by simp [h]), mul_zero]

theorem continuous_wt {d : ℕ} (j : Fin (d + 1)) : Continuous fun x : Fin d → ℝ => wt x j := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · simp only [wt_zero]
    exact continuous_finsetProd _ fun k _ => continuous_const.sub (continuous_apply k)
  · simp only [wt_succ]
    exact (continuous_apply j).mul
      (continuous_finsetProd _ fun k _ => continuous_const.sub (continuous_apply k))

theorem mem_unitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  simp only [unitCube, Set.mem_univ_pi, Set.mem_Icc]

theorem wt_nonneg {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ unitCube d) (j : Fin (d + 1)) :
    0 ≤ wt x j := by
  rw [mem_unitCube_iff] at hx
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [wt_zero]
    exact Finset.prod_nonneg fun k _ => sub_nonneg.2 (hx k).2
  · rw [wt_succ]
    exact mul_nonneg (hx j).1 (Finset.prod_nonneg fun k _ => sub_nonneg.2 (hx k).2)

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-! ### Grid points and labels -/

/-- The point `u / N` of the cube for a grid point `u`. -/
noncomputable def gridPt {d : ℕ} (N : ℕ) (u : Fin d → ℕ) : Fin d → ℝ := fun i => (u i : ℝ) / N

theorem gridPt_mem_unitCube {d N : ℕ} (hN : (0 : ℝ) < N) {u : Fin d → ℕ}
    (hu : ∀ i, u i ≤ N) : gridPt N u ∈ unitCube d :=
  mem_unitCube_iff.2 fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).2 (Nat.cast_le.2 (hu i))⟩

/-- A KKM label of the grid point `u`: some `j` with `0 < wt (u / N) j` and `u / N ∈ F j` if
there is one (an arbitrary label otherwise). -/
noncomputable def kkmLabel {d : ℕ} (F : Fin (d + 1) → Set (Fin d → ℝ)) (N : ℕ)
    (u : Fin d → ℕ) : Fin (d + 1) :=
  Classical.epsilon fun j => 0 < wt (gridPt N u) j ∧ gridPt N u ∈ F j

theorem kkmLabel_spec {d : ℕ} {F : Fin (d + 1) → Set (Fin d → ℝ)} {N : ℕ} {u : Fin d → ℕ}
    (h : ∃ j, 0 < wt (gridPt N u) j ∧ gridPt N u ∈ F j) :
    0 < wt (gridPt N u) (kkmLabel F N u) ∧ gridPt N u ∈ F (kkmLabel F N u) :=
  Classical.epsilon_spec h

theorem kuhnVertex_le_grid {d N : ℕ} {b : Fin d → ℕ} (hb : ∀ i, b i < N) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (i : Fin d) : kuhnVertex b π k i ≤ N := by
  have := hb i
  simp only [kuhnVertex]
  split_ifs <;> omega

/-- All vertices of a Kuhn cell lie within sup-distance `1 / N` of its base point (scaled). -/
theorem dist_gridPt_kuhnVertex_le {d N : ℕ} (hN : (0 : ℝ) < N) (b : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    dist (gridPt N (kuhnVertex b π k)) (gridPt N b) ≤ 1 / N := by
  rw [dist_pi_le_iff (one_div_pos.2 hN).le]
  intro i
  have key : gridPt N (kuhnVertex b π k) i - gridPt N b i =
      (if (π.symm i).val < k.val then (1 : ℝ) else 0) / N := by
    simp only [gridPt, kuhnVertex]
    push_cast
    ring
  rw [Real.dist_eq, key]
  split_ifs
  · rw [abs_of_pos (one_div_pos.2 hN)]
  · rw [zero_div, abs_zero]
    exact (one_div_pos.2 hN).le

/-! ### The KKM lemmas -/

/-- The closed KKM lemma on the cube from the cubical Sperner lemma. -/
theorem cubeKKMClosed_of_sperner (d : ℕ) (hS : CubeSperner d) : CubeKKMClosed d := by
  intro F hF hcov
  by_contra hno
  have hcov' : unitCube d ⊆ ⋃ j, (F j)ᶜ := by
    intro x hx
    by_contra hx'
    refine hno ⟨x, hx, fun j => ?_⟩
    by_contra hj
    exact hx' (Set.mem_iUnion.2 ⟨j, hj⟩)
  obtain ⟨δ, hδ, hleb⟩ :=
    lebesgue_number_lemma_of_metric (isCompact_unitCube d) (fun j => (hF j).isOpen_compl) hcov'
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (one_div_pos.2 hδ) hN
  have hN1 : 1 ≤ N := by
    have := Nat.cast_pos.1 hNpos
    omega
  have hNδ : 1 / (N : ℝ) < δ := (one_div_lt hNpos hδ).2 hN
  have hlab : ∀ u : Fin d → ℕ, (∀ i, u i ≤ N) →
      0 < wt (gridPt N u) (kkmLabel F N u) ∧ gridPt N u ∈ F (kkmLabel F N u) :=
    fun u hu => kkmLabel_spec (hcov _ (gridPt_mem_unitCube hNpos hu))
  have h1 : ∀ u : Fin d → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin d, u i = 0 →
      kkmLabel F N u ≠ i.succ := by
    intro u hu i hi heq
    have hpos := (hlab u hu).1
    have hz : gridPt N u i = 0 := by
      show (u i : ℝ) / N = 0
      rw [hi, Nat.cast_zero, zero_div]
    rw [heq, wt_succ_eq_zero (gridPt N u) i hz] at hpos
    exact lt_irrefl _ hpos
  have h2 : ∀ u : Fin d → ℕ, (∀ j, u j ≤ N) → ∀ i : Fin d, u i = N →
      kkmLabel F N u ≠ i.castSucc := by
    intro u hu i hi heq
    have hpos := (hlab u hu).1
    have hz : gridPt N u i = 1 := by
      show (u i : ℝ) / N = 1
      rw [hi]
      exact div_self hNpos.ne'
    rw [heq, wt_castSucc_eq_zero (gridPt N u) i hz] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨b, π, hb, hsurj⟩ := hS N hN1 (kkmLabel F N) h1 h2
  obtain ⟨j, hj⟩ := hleb (gridPt N b) (gridPt_mem_unitCube hNpos fun i => (hb i).le)
  obtain ⟨k, hk⟩ := hsurj j
  have hk' : kkmLabel F N (kuhnVertex b π k) = j := hk
  have hmem := (hlab (kuhnVertex b π k) (kuhnVertex_le_grid hb π k)).2
  rw [hk'] at hmem
  have hball : gridPt N (kuhnVertex b π k) ∈ Metric.ball (gridPt N b) δ :=
    Metric.mem_ball.2 (lt_of_le_of_lt (dist_gridPt_kuhnVertex_le hNpos b π k) hNδ)
  exact hj hball hmem

/-- The open KKM lemma on the cube from the closed one. -/
theorem cubeKKMOpen_of_closed (d : ℕ) (hC : CubeKKMClosed d) : CubeKKMOpen d := by
  intro O hO hcov
  have hUo : ∀ j, IsOpen (O j ∩ {x | 0 < wt x j}) := fun j =>
    (hO j).inter (isOpen_lt continuous_const (continuous_wt j))
  have hUcov : unitCube d ⊆ ⋃ j, (O j ∩ {x | 0 < wt x j}) := by
    intro x hx
    obtain ⟨j, hj1, hj2⟩ := hcov x hx
    exact Set.mem_iUnion.2 ⟨j, hj2, hj1⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_unitCube d) hUo hUcov
  have hFU : ∀ j x, x ∈ closure {y | Metric.ball y δ ⊆ O j ∩ {x | 0 < wt x j}} →
      x ∈ O j ∩ {x | 0 < wt x j} := by
    intro j x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx δ hδ
    exact hy (Metric.mem_ball.2 hxy)
  obtain ⟨x, hx, hxF⟩ := hC (fun j => closure {y | Metric.ball y δ ⊆ O j ∩ {x | 0 < wt x j}})
    (fun j => isClosed_closure) (by
      intro x hx
      obtain ⟨j, hj⟩ := hleb x hx
      exact ⟨j, (hj (Metric.mem_ball_self hδ)).2, subset_closure hj⟩)
  exact ⟨x, hx, fun j => (hFU j x (hxF j)).1⟩

end PaperIII.P23.Helly
