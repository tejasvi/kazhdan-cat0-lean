import P3Tripod.Spec
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Remark 6.36: D-triviality of Hilbert unit spheres and spherical joins

Proves `P3Tripod.rem_otherdim : P3Tripod.stmt_rem_otherdim`:
1. Every subset of the unit sphere of a real Hilbert space equipped with the angle metric
   `d(x, y) = arccos ⟪x, y⟫` is D-trivial.
2. The spherical join `Σ₁ * Σ₂` (with distance `joinDist d₁ d₂`) of two D-trivial spaces is
   D-trivial.
-/

namespace P3Tripod

open scoped InnerProductSpace

namespace OtherDimProof

universe u v

/-! ### Finite-dimensional Euclidean isometric embedding of `n` vectors -/

/-- Any `n` vectors `f : Fin n → H` in a real inner product space can be isometrically realized
(preserving all pairwise inner products) in `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_euclid_isometry {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (f : Fin n → H) :
    ∃ f' : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ j k : Fin n, ⟪f' j, f' k⟫_ℝ = ⟪f j, f k⟫_ℝ := by
  classical
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range f)
  have hfinV : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let r : ℕ := Module.finrank ℝ V
  have hr_le : r ≤ n := by
    have h1 : Module.finrank ℝ V ≤ (Finset.univ.image f).card := by
      have hset : Set.range f = ((Finset.univ.image f : Finset H) : Set H) := by
        ext x; simp
      change Module.finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ (Finset.univ.image f).card
      rw [hset]
      exact (finrank_span_le_card ((Finset.univ.image f : Finset H) : Set H)).trans
        (Finset.card_le_card fun x hx => by simpa using hx)
    exact h1.trans (Finset.card_image_le.trans (by simp))
  let b : OrthonormalBasis (Fin r) ℝ V := stdOrthonormalBasis ℝ V
  let f' : Fin n → EuclideanSpace ℝ (Fin n) := fun j =>
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i =>
      if h : i.1 < r then
        b.repr ⟨f j, Submodule.subset_span (Set.mem_range_self j)⟩ ⟨i.1, h⟩
      else 0
  refine ⟨f', fun j k => ?_⟩
  rw [PiLp.inner_apply]
  have hsub : ∀ i : Fin n,
      ⟪f' j i, f' k i⟫_ℝ =
        if h : i.1 < r then
          (b.repr ⟨f j, Submodule.subset_span (Set.mem_range_self j)⟩ ⟨i.1, h⟩) *
            (b.repr ⟨f k, Submodule.subset_span (Set.mem_range_self k)⟩ ⟨i.1, h⟩)
        else 0 := fun i => by
    dsimp only [f']
    change (if h : i.1 < r then
        b.repr ⟨f k, Submodule.subset_span (Set.mem_range_self k)⟩ ⟨i.1, h⟩ else 0) *
      (if h : i.1 < r then
        b.repr ⟨f j, Submodule.subset_span (Set.mem_range_self j)⟩ ⟨i.1, h⟩ else 0) = _
    split_ifs with h
    · exact mul_comm _ _
    · simp
  simp_rw [hsub]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < r
  have hsum_filter :
      (∑ i : Fin n, if h : i.1 < r then
          (b.repr ⟨f j, Submodule.subset_span (Set.mem_range_self j)⟩ ⟨i.1, h⟩) *
            (b.repr ⟨f k, Submodule.subset_span (Set.mem_range_self k)⟩ ⟨i.1, h⟩)
        else 0) =
      ∑ t : Fin r,
        (b.repr ⟨f j, Submodule.subset_span (Set.mem_range_self j)⟩ t) *
          (b.repr ⟨f k, Submodule.subset_span (Set.mem_range_self k)⟩ t) := by
    have h1 : (∑ i : Fin n, if h : i.1 < r then
          (b.repr ⟨f j, Submodule.subset_span (Set.mem_range_self j)⟩ ⟨i.1, h⟩) *
            (b.repr ⟨f k, Submodule.subset_span (Set.mem_range_self k)⟩ ⟨i.1, h⟩)
        else 0) =
        ∑ i ∈ S, if h : i.1 < r then
          (b.repr ⟨f j, Submodule.subset_span (Set.mem_range_self j)⟩ ⟨i.1, h⟩) *
            (b.repr ⟨f k, Submodule.subset_span (Set.mem_range_self k)⟩ ⟨i.1, h⟩)
        else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      have hnot : ¬ i.1 < r := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      rw [dite_eq_right hnot]
    rw [h1]
    refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ S) => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
    · intro t _
      refine ⟨⟨t.1, lt_of_lt_of_le t.2 hr_le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, t.2⟩,
        Fin.ext rfl⟩
    · intro i hi
      have hlt : i.1 < r := (Finset.mem_filter.1 hi).2
      rw [dite_eq_left hlt]
  rw [hsum_filter]
  have hinner := b.repr.inner_map_map
    ⟨f j, Submodule.subset_span (Set.mem_range_self j)⟩
    ⟨f k, Submodule.subset_span (Set.mem_range_self k)⟩
  rw [PiLp.inner_apply] at hinner
  simpa [mul_comm] using hinner

/-- Preservation of norms and weighted-mean squared norm under an inner-product-preserving
Euclidean realization. -/
theorem exists_euclid_admissible {S : Type u} {d : S → S → ℝ} {w : FinProb S}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : Fin w.n → H} (hg : IsAdmissible d w g) :
    ∃ g' : Fin w.n → EuclideanSpace ℝ (Fin w.n),
      IsAdmissible d w g' ∧
      ‖∑ j : Fin w.n, w.wt j • g' j‖ ^ 2 = ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2 := by
  obtain ⟨g', hinner⟩ := exists_euclid_isometry g
  refine ⟨g', ⟨fun j => ?_, fun j k hj hk => ?_⟩, ?_⟩
  · have hsq : ‖g' j‖ ^ 2 = ‖g j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner j j]
    rw [hg.1 j, one_pow] at hsq
    nlinarith [norm_nonneg (g' j)]
  · rw [hinner j k]
    exact hg.2 j k hj hk
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinner j k]

/-- Nonnegativity and lower-boundedness of the `dInv` infimum set, plus `dInv ≤ ‖∑ w_j g j‖²` for
any Hilbert-space admissible map `g`. -/
theorem dInv_nonneg {S : Type u} (d : S → S → ℝ) (w : FinProb S) : 0 ≤ dInv d w :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ => hr ▸ sq_nonneg _

theorem dInv_le_of_admissible {S : Type u} {d : S → S → ℝ} {w : FinProb S}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : Fin w.n → H} (hg : IsAdmissible d w g) :
    dInv d w ≤ ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2 := by
  obtain ⟨g', hg', hnorm⟩ := exists_euclid_admissible hg
  rw [← hnorm]
  exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ => hr ▸ sq_nonneg _⟩ ⟨g', hg', rfl⟩

/-! ### Part 1: Subsets of a real Hilbert unit sphere are D-trivial -/

theorem sphere_inner_mem_Icc {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, mul_one] at h
  exact abs_le.1 h

theorem cos_truncDist_sphere {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} (hS : ∀ x ∈ S, ‖x‖ = 1) (x y : S) :
    Real.cos (truncDist (fun a b : S => Real.arccos ⟪a.1, b.1⟫_ℝ) x y) = ⟪x.1, y.1⟫_ℝ := by
  have hle : Real.arccos ⟪x.1, y.1⟫_ℝ ≤ Real.pi := Real.arccos_le_pi _
  rw [truncDist, min_eq_left hle]
  have hmem := sphere_inner_mem_Icc (hS x.1 x.2) (hS y.1 y.2)
  exact Real.cos_arccos hmem.1 hmem.2

theorem isDTrivial_hilbert_sphere {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (hS : ∀ x ∈ S, ‖x‖ = 1) :
    IsDTrivial (fun x y : S => Real.arccos ⟪x.1, y.1⟫_ℝ) := by
  let d : S → S → ℝ := fun x y => Real.arccos ⟪x.1, y.1⟫_ℝ
  intro w hbal
  let g : Fin w.n → H := fun j => (w.pts j).1
  let m : H := ∑ j : Fin w.n, w.wt j • g j
  have hinner_m : ∀ v : S, ⟪v.1, m⟫_ℝ = balFn d w v := fun v => by
    dsimp only [m, balFn]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, cos_truncDist_sphere hS v (w.pts j)]
  have hm_sq : ‖m‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ j : Fin w.n, w.wt j • g j, m⟫_ℝ ≤ 0
    rw [sum_inner]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [inner_smul_left]
    change w.wt j * ⟪(w.pts j).1, m⟫_ℝ ≤ 0
    rw [hinner_m (w.pts j)]
    exact mul_nonpos_of_nonneg_of_nonpos (w.wt_nonneg j) (hbal (w.pts j))
  have hadm : IsAdmissible d w g :=
    ⟨fun j => hS (w.pts j).1 (w.pts j).2, fun j k _ _ => by
      rw [cos_truncDist_sphere hS (w.pts j) (w.pts k)]⟩
  have hle0 : dInv d w ≤ 0 := (dInv_le_of_admissible hadm).trans hm_sq
  exact le_antisymm hle0 (dInv_nonneg d w)

/-! ### Part 2: Spherical joins `Σ₁ * Σ₂` of D-trivial spaces are D-trivial -/

theorem join_cos_abs_le_one {S₁ S₂ : Type u} (d₁ : S₁ → S₁ → ℝ) (d₂ : S₂ → S₂ → ℝ)
    (p q : S₁ × S₂ × Set.Icc (0 : ℝ) (Real.pi / 2)) :
    |Real.cos p.2.2.1 * Real.cos q.2.2.1 * Real.cos (truncDist d₁ p.1 q.1) +
      Real.sin p.2.2.1 * Real.sin q.2.2.1 * Real.cos (truncDist d₂ p.2.1 q.2.1)| ≤ 1 := by
  have hp_c : 0 ≤ Real.cos p.2.2.1 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [p.2.2.2.1, Real.pi_pos], p.2.2.2.2⟩
  have hq_c : 0 ≤ Real.cos q.2.2.1 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [q.2.2.2.1, Real.pi_pos], q.2.2.2.2⟩
  have hp_s : 0 ≤ Real.sin p.2.2.1 :=
    Real.sin_nonneg_of_nonneg_of_le_pi p.2.2.2.1 (by linarith [p.2.2.2.2, Real.pi_pos])
  have hq_s : 0 ≤ Real.sin q.2.2.1 :=
    Real.sin_nonneg_of_nonneg_of_le_pi q.2.2.2.1 (by linarith [q.2.2.2.2, Real.pi_pos])
  have h1 : |Real.cos p.2.2.1 * Real.cos q.2.2.1 * Real.cos (truncDist d₁ p.1 q.1)| ≤
      Real.cos p.2.2.1 * Real.cos q.2.2.1 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hp_c hq_c)]
    calc Real.cos p.2.2.1 * Real.cos q.2.2.1 * |Real.cos (truncDist d₁ p.1 q.1)|
        ≤ Real.cos p.2.2.1 * Real.cos q.2.2.1 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg hp_c hq_c)
      _ = Real.cos p.2.2.1 * Real.cos q.2.2.1 := mul_one _
  have h2 : |Real.sin p.2.2.1 * Real.sin q.2.2.1 * Real.cos (truncDist d₂ p.2.1 q.2.1)| ≤
      Real.sin p.2.2.1 * Real.sin q.2.2.1 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hp_s hq_s)]
    calc Real.sin p.2.2.1 * Real.sin q.2.2.1 * |Real.cos (truncDist d₂ p.2.1 q.2.1)|
        ≤ Real.sin p.2.2.1 * Real.sin q.2.2.1 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg hp_s hq_s)
      _ = Real.sin p.2.2.1 * Real.sin q.2.2.1 := mul_one _
  have hcs : Real.cos p.2.2.1 * Real.cos q.2.2.1 + Real.sin p.2.2.1 * Real.sin q.2.2.1 =
      Real.cos (p.2.2.1 - q.2.2.1) := (Real.cos_sub p.2.2.1 q.2.2.1).symm
  calc |Real.cos p.2.2.1 * Real.cos q.2.2.1 * Real.cos (truncDist d₁ p.1 q.1) +
        Real.sin p.2.2.1 * Real.sin q.2.2.1 * Real.cos (truncDist d₂ p.2.1 q.2.1)|
      ≤ |Real.cos p.2.2.1 * Real.cos q.2.2.1 * Real.cos (truncDist d₁ p.1 q.1)| +
        |Real.sin p.2.2.1 * Real.sin q.2.2.1 * Real.cos (truncDist d₂ p.2.1 q.2.1)| := abs_add_le _ _
    _ ≤ Real.cos p.2.2.1 * Real.cos q.2.2.1 + Real.sin p.2.2.1 * Real.sin q.2.2.1 := add_le_add h1 h2
    _ = Real.cos (p.2.2.1 - q.2.2.1) := hcs
    _ ≤ 1 := Real.cos_le_one _

theorem cos_truncDist_join {S₁ S₂ : Type u} (d₁ : S₁ → S₁ → ℝ) (d₂ : S₂ → S₂ → ℝ)
    (p q : S₁ × S₂ × Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Real.cos (truncDist (joinDist d₁ d₂) p q) =
      Real.cos p.2.2.1 * Real.cos q.2.2.1 * Real.cos (truncDist d₁ p.1 q.1) +
      Real.sin p.2.2.1 * Real.sin q.2.2.1 * Real.cos (truncDist d₂ p.2.1 q.2.1) := by
  have hle : joinDist d₁ d₂ p q ≤ Real.pi := Real.arccos_le_pi _
  rw [truncDist, min_eq_left hle, joinDist]
  have habs := abs_le.1 (join_cos_abs_le_one d₁ d₂ p q)
  exact Real.cos_arccos habs.1 habs.2

/-- If `dInv d w = 0`, then for every `ε > 0` there exists an admissible map into
`EuclideanSpace ℝ (Fin w.n)` with `‖∑ w_j g j‖² < ε`. -/
theorem exists_admissible_norm_sq_lt {S : Type u} {d : S → S → ℝ} {w : FinProb S}
    (h0 : dInv d w = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Fin w.n → EuclideanSpace ℝ (Fin w.n),
      IsAdmissible d w g ∧ ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2 < ε := by
  have hne : {r : ℝ | ∃ g : Fin w.n → EuclideanSpace ℝ (Fin w.n),
      IsAdmissible d w g ∧ r = ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2}.Nonempty := by
    by_cases hn : w.n = 0
    · refine ⟨0, fun j => (hn ▸ j).elim0, ⟨fun j => (hn ▸ j).elim0, fun j => (hn ▸ j).elim0⟩, ?_⟩
      have hemp : ∀ j : Fin w.n, False := fun j => (hn ▸ j).elim0
      have : IsEmpty (Fin w.n) := ⟨hemp⟩
      simp
    · let e0 : EuclideanSpace ℝ (Fin w.n) :=
        (EuclideanSpace.equiv (Fin w.n) ℝ).symm fun i => if i.1 = 0 then 1 else 0
      have he0_norm : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          have h0_mem : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin w.n) ∈ Finset.univ := Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hn⟩]
          · simp [e0]
          · intro b _ hb
            have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
            simp [e0, this]
          · intro h; exact (h h0_mem).elim
        nlinarith [norm_nonneg e0]
      refine ⟨‖∑ j : Fin w.n, w.wt j • e0‖ ^ 2, fun _ => e0, ⟨fun _ => he0_norm, fun j k _ _ => ?_⟩, rfl⟩
      rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
      exact Real.cos_le_one _
  have hlt : dInv d w < ε := h0.symm ▸ hε
  obtain ⟨r, ⟨g, hg, rfl⟩, hrlt⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨g, hg, hrlt⟩

theorem finProb_n_pos {S : Type u} (w : FinProb S) : 0 < w.n := by
  by_contra h0
  have hn0 : w.n = 0 := by omega
  have hsum := w.wt_sum
  have hemp : ∀ j : Fin w.n, False := fun j => (hn0 ▸ j).elim0
  rw [Finset.sum_eq_zero (fun j _ => (hemp j).elim)] at hsum
  norm_num at hsum

theorem isDTrivial_join {S₁ S₂ : Type u} (d₁ : S₁ → S₁ → ℝ) (d₂ : S₂ → S₂ → ℝ)
    (hD₁ : IsDTrivial d₁) (hD₂ : IsDTrivial d₂) :
    IsDTrivial (joinDist d₁ d₂) := by
  intro w hbal
  have hn_pos : 0 < w.n := finProb_n_pos w
  let j0 : Fin w.n := ⟨0, hn_pos⟩
  let x₀ : S₁ := (w.pts j0).1
  let y₀ : S₂ := (w.pts j0).2.1
  have hθ_cos : ∀ j : Fin w.n, 0 ≤ Real.cos (w.pts j).2.2.1 := fun j =>
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(w.pts j).2.2.2.1, Real.pi_pos], (w.pts j).2.2.2.2⟩
  have hθ_sin : ∀ j : Fin w.n, 0 ≤ Real.sin (w.pts j).2.2.1 := fun j =>
    Real.sin_nonneg_of_nonneg_of_le_pi (w.pts j).2.2.2.1
      (by linarith [(w.pts j).2.2.2.2, Real.pi_pos])
  let C₁ : ℝ := ∑ j : Fin w.n, w.wt j * Real.cos (w.pts j).2.2.1
  let C₂ : ℝ := ∑ j : Fin w.n, w.wt j * Real.sin (w.pts j).2.2.1
  have hC₁_nonneg : 0 ≤ C₁ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (w.wt_nonneg j) (hθ_cos j)
  have hC₂_nonneg : 0 ≤ C₂ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (w.wt_nonneg j) (hθ_sin j)
  -- Unit vector `e0 ∈ ℝ^{w.n}` for the degenerate `C = 0` fallback.
  let e0 : EuclideanSpace ℝ (Fin w.n) :=
    (EuclideanSpace.equiv (Fin w.n) ℝ).symm fun i => if i.1 = 0 then 1 else 0
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.sum_eq_single j0]
      · simp [e0, j0]
      · intro b _ hb
        have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        simp [e0, this]
      · intro h; exact (h (Finset.mem_univ j0)).elim
    nlinarith [norm_nonneg e0]
  -- Induced balance on `S₁` and `S₂`.
  have hbal₁_raw : ∀ x : S₁,
      ∑ j : Fin w.n, (w.wt j * Real.cos (w.pts j).2.2.1) *
        Real.cos (truncDist d₁ x (w.pts j).1) ≤ 0 := fun x => by
    have h := hbal (x, y₀, ⟨0, le_rfl, by linarith [Real.pi_pos]⟩)
    unfold balFn at h
    have heq : ∀ j : Fin w.n,
        w.wt j * Real.cos (truncDist (joinDist d₁ d₂)
            (x, y₀, ⟨0, le_rfl, by linarith [Real.pi_pos]⟩) (w.pts j)) =
          (w.wt j * Real.cos (w.pts j).2.2.1) * Real.cos (truncDist d₁ x (w.pts j).1) := fun j => by
      rw [cos_truncDist_join d₁ d₂]
      simp [Real.cos_zero, Real.sin_zero]
      ring
    simpa only [heq] using h
  have hbal₂_raw : ∀ y : S₂,
      ∑ j : Fin w.n, (w.wt j * Real.sin (w.pts j).2.2.1) *
        Real.cos (truncDist d₂ y (w.pts j).2.1) ≤ 0 := fun y => by
    have h := hbal (x₀, y, ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩)
    unfold balFn at h
    have heq : ∀ j : Fin w.n,
        w.wt j * Real.cos (truncDist (joinDist d₁ d₂)
            (x₀, y, ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩) (w.pts j)) =
          (w.wt j * Real.sin (w.pts j).2.2.1) * Real.cos (truncDist d₂ y (w.pts j).2.1) := fun j => by
      rw [cos_truncDist_join d₁ d₂]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    simpa only [heq] using h
  -- Show `dInv (joinDist d₁ d₂) w ≤ δ` for every `δ > 0`.
  suffices hle_all : ∀ δ : ℝ, 0 < δ → dInv (joinDist d₁ d₂) w ≤ δ by
    refine le_antisymm ?_ (dInv_nonneg _ _)
    by_contra hpos
    push Not at hpos
    have h := hle_all (dInv (joinDist d₁ d₂) w / 2) (half_pos hpos)
    linarith
  intro δ hδ
  -- Component 1: admissible `g₁` for `(w.pts ·).1` with `‖∑ w_j cos θ_j g₁ j‖² < δ / 2`.
  have hg₁_ex : ∃ g₁ : Fin w.n → EuclideanSpace ℝ (Fin w.n),
      (∀ j, ‖g₁ j‖ = 1) ∧
      (∀ j k, 0 < w.wt j * Real.cos (w.pts j).2.2.1 → 0 < w.wt k * Real.cos (w.pts k).2.2.1 →
        Real.cos (truncDist d₁ (w.pts j).1 (w.pts k).1) ≤ ⟪g₁ j, g₁ k⟫_ℝ) ∧
      ‖∑ j : Fin w.n, (w.wt j * Real.cos (w.pts j).2.2.1) • g₁ j‖ ^ 2 < δ / 2 := by
    rcases eq_or_lt_of_le hC₁_nonneg with hC0 | hCpos
    · have hall0 : ∀ j : Fin w.n, w.wt j * Real.cos (w.pts j).2.2.1 = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (w.wt_nonneg i) (hθ_cos i)).1 hC0.symm j (Finset.mem_univ j)
      refine ⟨fun _ => e0, fun _ => he0_norm, fun j k _ _ => ?_, ?_⟩
      · rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]; exact Real.cos_le_one _
      · simp_rw [hall0, zero_smul, Finset.sum_const_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        linarith
    · let w₁ : FinProb S₁ :=
        { n := w.n
          pts := fun j => (w.pts j).1
          wt := fun j => w.wt j * Real.cos (w.pts j).2.2.1 / C₁
          wt_nonneg := fun j => div_nonneg (mul_nonneg (w.wt_nonneg j) (hθ_cos j)) hCpos.le
          wt_sum := by rw [← Finset.sum_div]; exact div_self hCpos.ne' }
      have hbal₁ : IsBalanced d₁ w₁ := fun x => by
        unfold balFn
        have h1 : (∑ j : Fin w.n, w₁.wt j * Real.cos (truncDist d₁ x (w₁.pts j))) =
            (∑ j : Fin w.n, (w.wt j * Real.cos (w.pts j).2.2.1) *
              Real.cos (truncDist d₁ x (w.pts j).1)) / C₁ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [w₁]; ring
        rw [h1]
        exact div_nonpos_of_nonpos_of_nonneg (hbal₁_raw x) hCpos.le
      have hd₁0 : dInv d₁ w₁ = 0 := hD₁ w₁ hbal₁
      obtain ⟨g₁, hg₁_adm, hg₁_lt⟩ :=
        exists_admissible_norm_sq_lt hd₁0 (show 0 < δ / (2 * C₁ ^ 2) by positivity)
      refine ⟨g₁, hg₁_adm.1, fun j k hj hk => hg₁_adm.2 j k (div_pos hj hCpos) (div_pos hk hCpos), ?_⟩
      have hvec : (∑ j : Fin w.n, (w.wt j * Real.cos (w.pts j).2.2.1) • g₁ j) =
          C₁ • ∑ j : Fin w.n, w₁.wt j • g₁ j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1
        dsimp only [w₁]
        field_simp [hCpos.ne']
      rw [hvec, norm_smul, Real.norm_of_nonneg hCpos.le, mul_pow]
      have h1 : C₁ ^ 2 * ‖∑ j : Fin w.n, w₁.wt j • g₁ j‖ ^ 2 < C₁ ^ 2 * (δ / (2 * C₁ ^ 2)) :=
        mul_lt_mul_of_pos_left hg₁_lt (sq_pos_of_pos hCpos)
      have h2 : C₁ ^ 2 * (δ / (2 * C₁ ^ 2)) = δ / 2 := by field_simp [hCpos.ne']
      linarith
  -- Component 2: admissible `g₂` for `(w.pts ·).2.1` with `‖∑ w_j sin θ_j g₂ j‖² < δ / 2`.
  have hg₂_ex : ∃ g₂ : Fin w.n → EuclideanSpace ℝ (Fin w.n),
      (∀ j, ‖g₂ j‖ = 1) ∧
      (∀ j k, 0 < w.wt j * Real.sin (w.pts j).2.2.1 → 0 < w.wt k * Real.sin (w.pts k).2.2.1 →
        Real.cos (truncDist d₂ (w.pts j).2.1 (w.pts k).2.1) ≤ ⟪g₂ j, g₂ k⟫_ℝ) ∧
      ‖∑ j : Fin w.n, (w.wt j * Real.sin (w.pts j).2.2.1) • g₂ j‖ ^ 2 < δ / 2 := by
    rcases eq_or_lt_of_le hC₂_nonneg with hC0 | hCpos
    · have hall0 : ∀ j : Fin w.n, w.wt j * Real.sin (w.pts j).2.2.1 = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (w.wt_nonneg i) (hθ_sin i)).1 hC0.symm j (Finset.mem_univ j)
      refine ⟨fun _ => e0, fun _ => he0_norm, fun j k _ _ => ?_, ?_⟩
      · rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]; exact Real.cos_le_one _
      · simp_rw [hall0, zero_smul, Finset.sum_const_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        linarith
    · let w₂ : FinProb S₂ :=
        { n := w.n
          pts := fun j => (w.pts j).2.1
          wt := fun j => w.wt j * Real.sin (w.pts j).2.2.1 / C₂
          wt_nonneg := fun j => div_nonneg (mul_nonneg (w.wt_nonneg j) (hθ_sin j)) hCpos.le
          wt_sum := by rw [← Finset.sum_div]; exact div_self hCpos.ne' }
      have hbal₂ : IsBalanced d₂ w₂ := fun y => by
        unfold balFn
        have h1 : (∑ j : Fin w.n, w₂.wt j * Real.cos (truncDist d₂ y (w₂.pts j))) =
            (∑ j : Fin w.n, (w.wt j * Real.sin (w.pts j).2.2.1) *
              Real.cos (truncDist d₂ y (w.pts j).2.1)) / C₂ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [w₂]; ring
        rw [h1]
        exact div_nonpos_of_nonpos_of_nonneg (hbal₂_raw y) hCpos.le
      have hd₂0 : dInv d₂ w₂ = 0 := hD₂ w₂ hbal₂
      obtain ⟨g₂, hg₂_adm, hg₂_lt⟩ :=
        exists_admissible_norm_sq_lt hd₂0 (show 0 < δ / (2 * C₂ ^ 2) by positivity)
      refine ⟨g₂, hg₂_adm.1, fun j k hj hk => hg₂_adm.2 j k (div_pos hj hCpos) (div_pos hk hCpos), ?_⟩
      have hvec : (∑ j : Fin w.n, (w.wt j * Real.sin (w.pts j).2.2.1) • g₂ j) =
          C₂ • ∑ j : Fin w.n, w₂.wt j • g₂ j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1
        dsimp only [w₂]
        field_simp [hCpos.ne']
      rw [hvec, norm_smul, Real.norm_of_nonneg hCpos.le, mul_pow]
      have h1 : C₂ ^ 2 * ‖∑ j : Fin w.n, w₂.wt j • g₂ j‖ ^ 2 < C₂ ^ 2 * (δ / (2 * C₂ ^ 2)) :=
        mul_lt_mul_of_pos_left hg₂_lt (sq_pos_of_pos hCpos)
      have h2 : C₂ ^ 2 * (δ / (2 * C₂ ^ 2)) = δ / 2 := by field_simp [hCpos.ne']
      linarith
  obtain ⟨g₁, hg₁_norm, hg₁_ip, hg₁_mean⟩ := hg₁_ex
  obtain ⟨g₂, hg₂_norm, hg₂_ip, hg₂_mean⟩ := hg₂_ex
  let E := EuclideanSpace ℝ (Fin w.n)
  let gAmb : Fin w.n → WithLp 2 (E × E) := fun j =>
    WithLp.toLp 2 (Real.cos (w.pts j).2.2.1 • g₁ j, Real.sin (w.pts j).2.2.1 • g₂ j)
  have hgAmb_adm : IsAdmissible (joinDist d₁ d₂) w gAmb := by
    refine ⟨fun j => ?_, fun j k hj hk => ?_⟩
    · have hsq : ‖gAmb j‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖Real.cos (w.pts j).2.2.1 • g₁ j‖ ^ 2 +
            ‖Real.sin (w.pts j).2.2.1 • g₂ j‖ ^ 2 = 1
        rw [norm_smul, norm_smul, hg₁_norm j, hg₂_norm j, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (gAmb j)]
    · rw [cos_truncDist_join d₁ d₂]
      change _ ≤ ⟪Real.cos (w.pts j).2.2.1 • g₁ j, Real.cos (w.pts k).2.2.1 • g₁ k⟫_ℝ +
          ⟪Real.sin (w.pts j).2.2.1 • g₂ j, Real.sin (w.pts k).2.2.1 • g₂ k⟫_ℝ
      rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have h1 : Real.cos (w.pts j).2.2.1 * Real.cos (w.pts k).2.2.1 *
            Real.cos (truncDist d₁ (w.pts j).1 (w.pts k).1) ≤
          Real.cos (w.pts j).2.2.1 * (Real.cos (w.pts k).2.2.1 * ⟪g₁ j, g₁ k⟫_ℝ) := by
        rw [← mul_assoc]
        rcases (hθ_cos j).eq_or_lt with hcj | hcj
        · rw [← hcj]; simp
        rcases (hθ_cos k).eq_or_lt with hck | hck
        · rw [← hck]; simp
        exact mul_le_mul_of_nonneg_left (hg₁_ip j k (mul_pos hj hcj) (mul_pos hk hck))
          (mul_nonneg (hθ_cos j) (hθ_cos k))
      have h2 : Real.sin (w.pts j).2.2.1 * Real.sin (w.pts k).2.2.1 *
            Real.cos (truncDist d₂ (w.pts j).2.1 (w.pts k).2.1) ≤
          Real.sin (w.pts j).2.2.1 * (Real.sin (w.pts k).2.2.1 * ⟪g₂ j, g₂ k⟫_ℝ) := by
        rw [← mul_assoc]
        rcases (hθ_sin j).eq_or_lt with hsj | hsj
        · rw [← hsj]; simp
        rcases (hθ_sin k).eq_or_lt with hsk | hsk
        · rw [← hsk]; simp
        exact mul_le_mul_of_nonneg_left (hg₂_ip j k (mul_pos hj hsj) (mul_pos hk hsk))
          (mul_nonneg (hθ_sin j) (hθ_sin k))
      linarith
  have hmean_eq : ‖∑ j : Fin w.n, w.wt j • gAmb j‖ ^ 2 =
      ‖∑ j : Fin w.n, (w.wt j * Real.cos (w.pts j).2.2.1) • g₁ j‖ ^ 2 +
      ‖∑ j : Fin w.n, (w.wt j * Real.sin (w.pts j).2.2.1) • g₂ j‖ ^ 2 := by
    have hsum_eq : (∑ j : Fin w.n, w.wt j • gAmb j) =
        WithLp.toLp 2
          (∑ j : Fin w.n, (w.wt j * Real.cos (w.pts j).2.2.1) • g₁ j,
           ∑ j : Fin w.n, (w.wt j * Real.sin (w.pts j).2.2.1) • g₂ j) := by
      have hfst : (∑ j : Fin w.n, w.wt j • gAmb j).fst =
          ∑ j : Fin w.n, (w.wt j * Real.cos (w.pts j).2.2.1) • g₁ j := by
        change (WithLp.fstₗ 2 ℝ E E) (∑ j : Fin w.n, w.wt j • gAmb j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        change w.wt j • (Real.cos (w.pts j).2.2.1 • g₁ j) = _
        rw [smul_smul]
      have hsnd : (∑ j : Fin w.n, w.wt j • gAmb j).snd =
          ∑ j : Fin w.n, (w.wt j * Real.sin (w.pts j).2.2.1) • g₂ j := by
        change (WithLp.sndₗ 2 ℝ E E) (∑ j : Fin w.n, w.wt j • gAmb j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        change w.wt j • (Real.sin (w.pts j).2.2.1 • g₂ j) = _
        rw [smul_smul]
      exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
    rw [hsum_eq, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  exact (dInv_le_of_admissible hgAmb_adm).trans (by linarith)

end OtherDimProof

/-! ### Remark 6.36 (`rem:otherdim`) -/

/-- Subsets of a real Hilbert unit sphere and spherical joins of D-trivial spaces are D-trivial. -/
theorem rem_otherdim : stmt_rem_otherdim :=
  ⟨fun _ _ _ _ S hS => OtherDimProof.isDTrivial_hilbert_sphere S hS,
   fun _ _ d₁ d₂ _ _ _ _ _ _ hD₁ hD₂ => OtherDimProof.isDTrivial_join d₁ d₂ hD₁ hD₂⟩

end P3Tripod
