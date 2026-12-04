import PaperIII.Proofs.CAT0.Completion
import PaperIII.Statements.SanityBplus
/-!
# ℓ²-products of pointed Hadamard spaces (EMN25 Prop. 6.4; used in §7: Thm 7.1 and Cor 7.5)

For a family of pointed metric spaces `(Y i, y i)` indexed by an arbitrary type `ι`,
`L2Prod Y y` is the set of `x` with `∑ d(x_i, y_i)² < ∞`, with `d(x,x')² = ∑ d(x_i, x'_i)²`.
* `MetricSpace (L2Prod Y y)` (Minkowski's inequality for the triangle inequality);
* `L2Prod.completeSpace`, `L2Prod.isCAT0`, `L2Prod.isHadamard`: the ℓ²-product of Hadamard
  (resp. CAT(0)) spaces is Hadamard (resp. CAT(0)); geodesics are coordinatewise, and a metric
  midpoint is a coordinatewise midpoint (the CN defects are `≥ 0` and sum to `0`);
* API: `dist_sq`, `dist_coord_le` (coordinates are 1-Lipschitz), `base`, `single i p` (the base
  point with `p` in the `i`-th coordinate), `dist_single_same`, `dist_single_base`,
  `dist_single_single`;
* `L2Pair A B`, the ℓ²-product of two spaces, `d² = d_A² + d_B²`, with `L2Pair.isHadamard`;
  e.g. `L2Pair ℝ (L2Prod Y y)` is the space `ℝ × (∏ Y_i)_{ℓ²}` of main.tex l.1213.
-/

namespace PaperIII.CAT0

open Metric Set Filter Topology

universe u v

section Minkowski

variable {ι : Type*}

theorem summable_sq_add {f g : ι → ℝ} (hfs : Summable fun i => f i ^ 2)
    (hgs : Summable fun i => g i ^ 2) : Summable fun i => (f i + g i) ^ 2 :=
  Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    (fun i => by nlinarith [sq_nonneg (f i - g i)]) ((hfs.add hgs).mul_left 2)

/-- Minkowski's inequality in `ℓ²`. -/
theorem sqrt_tsum_sq_add_le {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfs : Summable fun i => f i ^ 2) (hgs : Summable fun i => g i ^ 2) :
    Real.sqrt (∑' i, (f i + g i) ^ 2) ≤ Real.sqrt (∑' i, f i ^ 2) + Real.sqrt (∑' i, g i ^ 2) := by
  have h := Real.Lp_add_le_tsum_of_nonneg (p := 2) (by norm_num) hf hg
    (by simpa only [Real.rpow_two] using hfs) (by simpa only [Real.rpow_two] using hgs)
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h.2

end Minkowski

/-- The ℓ²-product of the pointed metric spaces `(Y i, y i)`. -/
@[ext] structure L2Prod {ι : Type u} (Y : ι → Type v) [∀ i, MetricSpace (Y i)] (y : ∀ i, Y i) where
  /-- the coordinates -/
  toFun : ∀ i, Y i
  summable : Summable fun i => dist (toFun i) (y i) ^ 2

namespace L2Prod

variable {ι : Type u} {Y : ι → Type v} [∀ i, MetricSpace (Y i)] {y : ∀ i, Y i}

theorem summable_dist (x x' : L2Prod Y y) :
    Summable fun i => dist (x.toFun i) (x'.toFun i) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    ((x.summable.add x'.summable).mul_left 2)
  have h := dist_triangle_right (x.toFun i) (x'.toFun i) (y i)
  have h2 := pow_le_pow_left₀ dist_nonneg h 2
  nlinarith [sq_nonneg (dist (x.toFun i) (y i) - dist (x'.toFun i) (y i))]

noncomputable instance : MetricSpace (L2Prod Y y) where
  dist x x' := Real.sqrt (∑' i, dist (x.toFun i) (x'.toFun i) ^ 2)
  dist_self x := by simp
  dist_comm x x' := by
    congr 1
    exact tsum_congr fun i => by rw [dist_comm]
  dist_triangle x x' x'' := by
    calc Real.sqrt (∑' i, dist (x.toFun i) (x''.toFun i) ^ 2)
        ≤ Real.sqrt (∑' i,
            (dist (x.toFun i) (x'.toFun i) + dist (x'.toFun i) (x''.toFun i)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          exact (summable_dist x x'').tsum_le_tsum
            (fun i => pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2)
            (summable_sq_add (summable_dist x x') (summable_dist x' x''))
      _ ≤ _ := sqrt_tsum_sq_add_le (fun i => dist_nonneg) (fun i => dist_nonneg)
            (summable_dist x x') (summable_dist x' x'')
  eq_of_dist_eq_zero {x x'} h := by
    have h1 : ∑' i, dist (x.toFun i) (x'.toFun i) ^ 2 = 0 := by
      rwa [Real.sqrt_eq_zero (tsum_nonneg fun i => sq_nonneg _)] at h
    have h2 := (hasSum_zero_iff_of_nonneg (fun i => sq_nonneg (dist (x.toFun i) (x'.toFun i)))).1
      (h1 ▸ (summable_dist x x').hasSum)
    ext i
    have h3 := congrFun h2 i
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff]
      at h3
    exact dist_eq_zero.mp h3

theorem dist_def (x x' : L2Prod Y y) :
    dist x x' = Real.sqrt (∑' i, dist (x.toFun i) (x'.toFun i) ^ 2) := rfl

theorem dist_sq (x x' : L2Prod Y y) : dist x x' ^ 2 = ∑' i, dist (x.toFun i) (x'.toFun i) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)

/-- Coordinates are 1-Lipschitz. -/
theorem dist_coord_le (x x' : L2Prod Y y) (i : ι) : dist (x.toFun i) (x'.toFun i) ≤ dist x x' := by
  rw [dist_def]
  apply Real.le_sqrt_of_sq_le
  exact (summable_dist x x').le_tsum i (fun j _ => sq_nonneg _)

/-- The base point. -/
def base : L2Prod Y y := ⟨y, by simp⟩

/-- The base point with `p` in the `i`-th coordinate. -/
def single [DecidableEq ι] (i : ι) (p : Y i) : L2Prod Y y :=
  ⟨Function.update y i p, summable_of_ne_finset_zero (s := {i}) fun j hj => by
    rw [Finset.mem_singleton] at hj
    rw [Function.update_of_ne hj, dist_self]; ring⟩

theorem dist_single_same [DecidableEq ι] (i : ι) (p p' : Y i) :
    dist (single (y := y) i p) (single i p') = dist p p' := by
  rw [dist_def, tsum_eq_single i fun j hj => by
    simp [single, Function.update_of_ne hj]]
  simp [single, Real.sqrt_sq dist_nonneg]

theorem dist_single_base [DecidableEq ι] (i : ι) (p : Y i) :
    dist (single (y := y) i p) base = dist p (y i) := by
  rw [dist_def, tsum_eq_single i fun j hj => by
    simp [single, base, Function.update_of_ne hj]]
  simp [single, base, Real.sqrt_sq dist_nonneg]

theorem dist_single_single [DecidableEq ι] {i j : ι} (hij : i ≠ j) (p : Y i) (p' : Y j) :
    dist (single (y := y) i p) (single j p') =
      Real.sqrt (dist p (y i) ^ 2 + dist (y j) p' ^ 2) := by
  rw [dist_def, tsum_eq_sum (s := {i, j}) fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [single, Function.update_of_ne hk.1, Function.update_of_ne hk.2]]
  rw [Finset.sum_pair hij]
  simp [single, Function.update_of_ne hij, Function.update_of_ne hij.symm]

/-- **Completeness.** -/
theorem completeSpace [∀ i, CompleteSpace (Y i)] : CompleteSpace (L2Prod Y y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcoord : ∀ i, CauchySeq (fun n => (u n).toFun i) := fun i => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => (dist_coord_le _ _ i).trans_lt (hN m hm n hn)⟩
  choose x hx using fun i => cauchySeq_tendsto_of_complete (hcoord i)
  have hbound : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s : Finset ι,
      ∑ i ∈ s, dist ((u n).toFun i) (x i) ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) ε hε
    refine ⟨N, fun n hn s => ?_⟩
    have hm : ∀ m ≥ N, ∑ i ∈ s, dist ((u n).toFun i) ((u m).toFun i) ^ 2 ≤ ε ^ 2 := by
      intro m hm
      have h1 : ∑ i ∈ s, dist ((u n).toFun i) ((u m).toFun i) ^ 2 ≤
          ∑' i, dist ((u n).toFun i) ((u m).toFun i) ^ 2 :=
        (summable_dist _ _).sum_le_tsum s (fun i _ => sq_nonneg _)
      rw [← dist_sq] at h1
      have h2 := hN n hn m hm
      nlinarith [dist_nonneg (x := u n) (y := u m)]
    have hlim : Tendsto (fun m => ∑ i ∈ s, dist ((u n).toFun i) ((u m).toFun i) ^ 2) atTop
        (𝓝 (∑ i ∈ s, dist ((u n).toFun i) (x i) ^ 2)) :=
      tendsto_finsetSum s fun i _ => (tendsto_const_nhds.dist (hx i)).pow 2
    exact le_of_tendsto hlim (eventually_atTop.2 ⟨N, hm⟩)
  obtain ⟨N₁, hN₁⟩ := hbound 1 one_pos
  have hsum_n : ∀ n ≥ N₁, Summable fun i => dist ((u n).toFun i) (x i) ^ 2 := fun n hn =>
    summable_of_sum_le (fun i => sq_nonneg _) (hN₁ n hn)
  have hxsum : Summable fun i => dist (x i) (y i) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      (((hsum_n N₁ le_rfl).add (u N₁).summable).mul_left 2)
    have h := dist_triangle_left (x i) (y i) ((u N₁).toFun i)
    have h2 := pow_le_pow_left₀ dist_nonneg h 2
    nlinarith [sq_nonneg (dist ((u N₁).toFun i) (x i) - dist ((u N₁).toFun i) (y i))]
  refine ⟨⟨x, hxsum⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hbound (ε / 2) (by positivity)
  refine ⟨max N N₁, fun n hn => ?_⟩
  have hs := hsum_n n (le_of_max_le_right hn)
  have h1 : ∑' i, dist ((u n).toFun i) (x i) ^ 2 ≤ (ε / 2) ^ 2 :=
    hs.tsum_le_of_sum_le (hN n (le_of_max_le_left hn))
  rw [dist_def]
  calc Real.sqrt (∑' i, dist ((u n).toFun i) (x i) ^ 2) ≤ Real.sqrt ((ε / 2) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = ε / 2 := Real.sqrt_sq (by positivity)
    _ < ε := by linarith

/-- The point at fraction `l ∈ [0,1]` (clamped) of the coordinatewise geodesic. -/
noncomputable def seg (hY : ∀ i, IsCAT0 (Y i)) (x x' : L2Prod Y y) (l : ℝ) : L2Prod Y y :=
  ⟨fun i => gpt (x.toFun i) (x'.toFun i) (max 0 (min l 1)), by
    have hl : max 0 (min l 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      (((summable_dist x x').add x.summable).mul_left 2)
    have h1 : dist (gpt (x.toFun i) (x'.toFun i) (max 0 (min l 1))) (x.toFun i) ≤
        dist (x.toFun i) (x'.toFun i) := by
      have := dist_gpt_same (hY i) (x.toFun i) (x'.toFun i) hl ⟨le_rfl, zero_le_one⟩
      rw [gpt_zero (hY i), sub_zero, abs_of_nonneg hl.1] at this
      rw [this]
      exact mul_le_of_le_one_left dist_nonneg hl.2
    have h2 := dist_triangle (gpt (x.toFun i) (x'.toFun i) (max 0 (min l 1))) (x.toFun i) (y i)
    have h3 := pow_le_pow_left₀ dist_nonneg (h2.trans (add_le_add h1 le_rfl)) 2
    nlinarith [sq_nonneg (dist (x.toFun i) (x'.toFun i) - dist (x.toFun i) (y i))]⟩

theorem dist_seg (hY : ∀ i, IsCAT0 (Y i)) (x x' : L2Prod Y y) {l m : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) :
    dist (seg hY x x' l) (seg hY x x' m) = |l - m| * dist x x' := by
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min t 1) = t := fun t ht => by
    rw [min_eq_left ht.2, max_eq_right ht.1]
  rw [dist_def, dist_def]
  have e : ∀ i, dist ((seg hY x x' l).toFun i) ((seg hY x x' m).toFun i) ^ 2 =
      (l - m) ^ 2 * dist (x.toFun i) (x'.toFun i) ^ 2 := by
    intro i
    show dist (gpt _ _ (max 0 (min l 1))) (gpt _ _ (max 0 (min m 1))) ^ 2 = _
    rw [hcl l hl, hcl m hm, dist_gpt_same (hY i) _ _ hl hm, mul_pow, sq_abs]
  simp only [e]
  rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem seg_zero (hY : ∀ i, IsCAT0 (Y i)) (x x' : L2Prod Y y) : seg hY x x' 0 = x := by
  ext i
  show gpt _ _ (max 0 (min 0 1)) = _
  rw [show max (0 : ℝ) (min 0 1) = 0 by norm_num, gpt_zero (hY i)]

theorem seg_one (hY : ∀ i, IsCAT0 (Y i)) (x x' : L2Prod Y y) : seg hY x x' 1 = x' := by
  ext i
  show gpt _ _ (max 0 (min 1 1)) = _
  rw [show max (0 : ℝ) (min 1 1) = 1 by norm_num, gpt_one (hY i)]

theorem isGeodesic (hY : ∀ i, IsCAT0 (Y i)) : IsGeodesicSpace (L2Prod Y y) := by
  intro p q
  rcases (dist_nonneg (x := p) (y := q)).lt_or_eq with hD | hD
  · refine ⟨fun t => seg hY p q (t / dist p q), ?_, ?_, ?_⟩
    · simp only [zero_div]; exact seg_zero hY p q
    · simp only [div_self hD.ne']; exact seg_one hY p q
    · intro s hs t ht
      have hs' : s / dist p q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hD.le, (div_le_one hD).mpr hs.2⟩
      have ht' : t / dist p q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hD.le, (div_le_one hD).mpr ht.2⟩
      simp only
      rw [dist_seg hY p q hs' ht', ← sub_div, abs_div, abs_of_pos hD, div_mul_cancel₀ _ hD.ne']
  · refine ⟨fun _ => p, rfl, dist_eq_zero.mp hD.symm, ?_⟩
    intro s hs t ht
    rw [← hD] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp [hs0, ht0]

/-- **The CN inequality**: a metric midpoint is a coordinatewise midpoint. -/
theorem cn (hY : ∀ i, IsCAT0 (Y i)) : CNInequality (L2Prod Y y) := by
  intro p q m z hpm hmq
  set μ : ∀ i, Y i := fun i => gpt (p.toFun i) (q.toFun i) (1 / 2)
  have hE : ∀ i, dist (m.toFun i) (μ i) ^ 2 ≤ dist (p.toFun i) (m.toFun i) ^ 2 / 2 +
      dist (m.toFun i) (q.toFun i) ^ 2 / 2 - dist (p.toFun i) (q.toFun i) ^ 2 / 4 := by
    intro i
    have h := (hY i).2 (p.toFun i) (q.toFun i) (μ i) (m.toFun i)
      (dist_gpt_half_left (hY i) _ _) (dist_gpt_half_right (hY i) _ _)
    rwa [dist_comm (m.toFun i) (p.toFun i)] at h
  have hsE : Summable fun i => dist (p.toFun i) (m.toFun i) ^ 2 / 2 +
      dist (m.toFun i) (q.toFun i) ^ 2 / 2 - dist (p.toFun i) (q.toFun i) ^ 2 / 4 :=
    (((summable_dist p m).div_const 2).add ((summable_dist m q).div_const 2)).sub
      ((summable_dist p q).div_const 4)
  have hsumE : ∑' i, (dist (p.toFun i) (m.toFun i) ^ 2 / 2 +
      dist (m.toFun i) (q.toFun i) ^ 2 / 2 - dist (p.toFun i) (q.toFun i) ^ 2 / 4) = 0 := by
    rw [Summable.tsum_sub (((summable_dist p m).div_const 2).add
        ((summable_dist m q).div_const 2)) ((summable_dist p q).div_const 4),
      Summable.tsum_add ((summable_dist p m).div_const 2) ((summable_dist m q).div_const 2),
      tsum_div_const, tsum_div_const, tsum_div_const, ← dist_sq, ← dist_sq, ← dist_sq, hpm, hmq]
    ring
  have hE0 : ∀ i, 0 ≤ dist (p.toFun i) (m.toFun i) ^ 2 / 2 +
      dist (m.toFun i) (q.toFun i) ^ 2 / 2 - dist (p.toFun i) (q.toFun i) ^ 2 / 4 :=
    fun i => (sq_nonneg _).trans (hE i)
  have hEz := (hasSum_zero_iff_of_nonneg hE0).1 (hsumE ▸ hsE.hasSum)
  have hmμ : ∀ i, m.toFun i = μ i := by
    intro i
    have h1 := hE i
    have h2 := congrFun hEz i
    simp only [Pi.zero_apply] at h2
    rw [h2] at h1
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := m.toFun i) (y := μ i)])
  have hcz : ∀ i, dist (z.toFun i) (m.toFun i) ^ 2 ≤ dist (z.toFun i) (p.toFun i) ^ 2 / 2 +
      dist (z.toFun i) (q.toFun i) ^ 2 / 2 - dist (p.toFun i) (q.toFun i) ^ 2 / 4 := by
    intro i
    rw [hmμ i]
    exact (hY i).2 _ _ _ _ (dist_gpt_half_left (hY i) _ _) (dist_gpt_half_right (hY i) _ _)
  rw [dist_sq z m, dist_sq z p, dist_sq z q, dist_sq p q]
  calc ∑' i, dist (z.toFun i) (m.toFun i) ^ 2
      ≤ ∑' i, (dist (z.toFun i) (p.toFun i) ^ 2 / 2 + dist (z.toFun i) (q.toFun i) ^ 2 / 2 -
          dist (p.toFun i) (q.toFun i) ^ 2 / 4) :=
        (summable_dist z m).tsum_le_tsum hcz
          ((((summable_dist z p).div_const 2).add ((summable_dist z q).div_const 2)).sub
            ((summable_dist p q).div_const 4))
    _ = (∑' i, dist (z.toFun i) (p.toFun i) ^ 2) / 2 + (∑' i, dist (z.toFun i) (q.toFun i) ^ 2) / 2
          - (∑' i, dist (p.toFun i) (q.toFun i) ^ 2) / 4 := by
        rw [Summable.tsum_sub (((summable_dist z p).div_const 2).add
            ((summable_dist z q).div_const 2)) ((summable_dist p q).div_const 4),
          Summable.tsum_add ((summable_dist z p).div_const 2) ((summable_dist z q).div_const 2),
          tsum_div_const, tsum_div_const, tsum_div_const]

theorem isCAT0 (hY : ∀ i, IsCAT0 (Y i)) : IsCAT0 (L2Prod Y y) := ⟨isGeodesic hY, cn hY⟩

/-- **The ℓ²-product of pointed Hadamard spaces is a Hadamard space** (EMN25 Prop. 6.4). -/
theorem isHadamard (hY : ∀ i, IsHadamard (Y i)) : IsHadamard (L2Prod Y y) := by
  have : ∀ i, CompleteSpace (Y i) := fun i => (hY i).1
  exact ⟨completeSpace, isCAT0 fun i => (hY i).2⟩

end L2Prod

/-- The ℓ²-product of two metric spaces: `d((a,b),(a',b'))² = d(a,a')² + d(b,b')²`. -/
@[ext] structure L2Pair (A : Type u) (B : Type v) where
  /-- first coordinate -/
  fst : A
  /-- second coordinate -/
  snd : B

namespace L2Pair

variable {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B]

/-- Minkowski's inequality in `ℝ²`. -/
theorem sqrt_add_sq_le (a a' b b' : ℝ) :
    Real.sqrt ((a + a') ^ 2 + (b + b') ^ 2) ≤
      Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (a' ^ 2 + b' ^ 2) := by
  have hS := Real.sqrt_nonneg (a ^ 2 + b ^ 2)
  have hS' := Real.sqrt_nonneg (a' ^ 2 + b' ^ 2)
  have hSS : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hSS' : Real.sqrt (a' ^ 2 + b' ^ 2) ^ 2 = a' ^ 2 + b' ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : a * a' + b * b' ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (a' ^ 2 + b' ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc a * a' + b * b' ≤ |a * a' + b * b'| := le_abs_self _
      _ = Real.sqrt ((a * a' + b * b') ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * b' - a' * b)])
  rw [show Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (a' ^ 2 + b' ^ 2) =
    Real.sqrt ((Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (a' ^ 2 + b' ^ 2)) ^ 2) from
    (Real.sqrt_sq (add_nonneg hS hS')).symm]
  exact Real.sqrt_le_sqrt (by nlinarith [hcs])

noncomputable instance : MetricSpace (L2Pair A B) where
  dist p q := Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2)
  dist_self p := by simp
  dist_comm p q := by rw [dist_comm p.fst, dist_comm p.snd]
  dist_triangle p q r := by
    have h1 : dist p.fst r.fst ^ 2 + dist p.snd r.snd ^ 2 ≤
        (dist p.fst q.fst + dist q.fst r.fst) ^ 2 + (dist p.snd q.snd + dist q.snd r.snd) ^ 2 :=
      add_le_add (pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2)
        (pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2)
    exact (Real.sqrt_le_sqrt h1).trans (sqrt_add_sq_le _ _ _ _)
  eq_of_dist_eq_zero {p q} h := by
    have h1 : dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 = 0 := by
      rwa [Real.sqrt_eq_zero (by positivity)] at h
    have ha2 : dist p.fst q.fst ^ 2 = 0 := by
      nlinarith [sq_nonneg (dist p.fst q.fst), sq_nonneg (dist p.snd q.snd)]
    have hb2 : dist p.snd q.snd ^ 2 = 0 := by
      nlinarith [sq_nonneg (dist p.fst q.fst), sq_nonneg (dist p.snd q.snd)]
    exact L2Pair.ext (dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ha2))
      (dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hb2))

theorem dist_def (p q : L2Pair A B) :
    dist p q = Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := rfl

theorem dist_sq (p q : L2Pair A B) : dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem dist_fst_le (p q : L2Pair A B) : dist p.fst q.fst ≤ dist p q :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist p.snd q.snd)])

theorem dist_snd_le (p q : L2Pair A B) : dist p.snd q.snd ≤ dist p q :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist p.fst q.fst)])

theorem completeSpace [CompleteSpace A] [CompleteSpace B] : CompleteSpace (L2Pair A B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : CauchySeq (fun n => (u n).fst) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => (dist_fst_le _ _).trans_lt (hN m hm n hn)⟩
  have h2 : CauchySeq (fun n => (u n).snd) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => (dist_snd_le _ _).trans_lt (hN m hm n hn)⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete h1
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨⟨a, b⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((((tendsto_iff_dist_tendsto_zero.1 ha).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hb).pow 2)).sqrt)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_zero] at h
  exact h

/-- The point at fraction `l ∈ [0,1]` (clamped) of the coordinatewise geodesic. -/
noncomputable def seg (p q : L2Pair A B) (l : ℝ) : L2Pair A B :=
  ⟨gpt p.fst q.fst (max 0 (min l 1)), gpt p.snd q.snd (max 0 (min l 1))⟩

theorem dist_seg (hA : IsCAT0 A) (hB : IsCAT0 B) (p q : L2Pair A B) {l m : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) :
    dist (seg p q l) (seg p q m) = |l - m| * dist p q := by
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min t 1) = t := fun t ht => by
    rw [min_eq_left ht.2, max_eq_right ht.1]
  rw [dist_def, dist_def]
  show Real.sqrt (dist (gpt _ _ (max 0 (min l 1))) (gpt _ _ (max 0 (min m 1))) ^ 2 +
    dist (gpt _ _ (max 0 (min l 1))) (gpt _ _ (max 0 (min m 1))) ^ 2) = _
  rw [hcl l hl, hcl m hm, dist_gpt_same hA _ _ hl hm, dist_gpt_same hB _ _ hl hm, mul_pow,
    mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_abs]

theorem isGeodesic (hA : IsCAT0 A) (hB : IsCAT0 B) : IsGeodesicSpace (L2Pair A B) := by
  intro p q
  rcases (dist_nonneg (x := p) (y := q)).lt_or_eq with hD | hD
  · refine ⟨fun t => seg p q (t / dist p q), ?_, ?_, ?_⟩
    · show seg p q (0 / dist p q) = p
      ext
      · show gpt _ _ (max 0 (min (0 / dist p q) 1)) = _
        rw [zero_div, show max (0 : ℝ) (min 0 1) = 0 by norm_num, gpt_zero hA]
      · show gpt _ _ (max 0 (min (0 / dist p q) 1)) = _
        rw [zero_div, show max (0 : ℝ) (min 0 1) = 0 by norm_num, gpt_zero hB]
    · show seg p q (dist p q / dist p q) = q
      ext
      · show gpt _ _ (max 0 (min (dist p q / dist p q) 1)) = _
        rw [div_self hD.ne', show max (0 : ℝ) (min 1 1) = 1 by norm_num, gpt_one hA]
      · show gpt _ _ (max 0 (min (dist p q / dist p q) 1)) = _
        rw [div_self hD.ne', show max (0 : ℝ) (min 1 1) = 1 by norm_num, gpt_one hB]
    · intro s hs t ht
      have hs' : s / dist p q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hD.le, (div_le_one hD).mpr hs.2⟩
      have ht' : t / dist p q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hD.le, (div_le_one hD).mpr ht.2⟩
      simp only
      rw [dist_seg hA hB p q hs' ht', ← sub_div, abs_div, abs_of_pos hD,
        div_mul_cancel₀ _ hD.ne']
  · refine ⟨fun _ => p, rfl, dist_eq_zero.mp hD.symm, ?_⟩
    intro s hs t ht
    rw [← hD] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp [hs0, ht0]

theorem cn (hA : IsCAT0 A) (hB : IsCAT0 B) : CNInequality (L2Pair A B) := by
  intro p q m z hpm hmq
  set μA := gpt p.fst q.fst (1 / 2)
  set μB := gpt p.snd q.snd (1 / 2)
  have hEA := hA.2 p.fst q.fst μA m.fst (dist_gpt_half_left hA _ _) (dist_gpt_half_right hA _ _)
  have hEB := hB.2 p.snd q.snd μB m.snd (dist_gpt_half_left hB _ _) (dist_gpt_half_right hB _ _)
  rw [dist_comm m.fst p.fst] at hEA
  rw [dist_comm m.snd p.snd] at hEB
  have hpm2 : dist p.fst m.fst ^ 2 + dist p.snd m.snd ^ 2 = dist p q ^ 2 / 4 := by
    rw [← dist_sq, hpm]; ring
  have hmq2 : dist m.fst q.fst ^ 2 + dist m.snd q.snd ^ 2 = dist p q ^ 2 / 4 := by
    rw [← dist_sq, hmq]; ring
  have hpq2 := dist_sq p q
  have hsq : dist m.fst μA ^ 2 + dist m.snd μB ^ 2 ≤ 0 := by linarith
  have hA0 : dist m.fst μA ^ 2 = 0 := by
    nlinarith [sq_nonneg (dist m.fst μA), sq_nonneg (dist m.snd μB)]
  have hB0 : dist m.snd μB ^ 2 = 0 := by
    nlinarith [sq_nonneg (dist m.fst μA), sq_nonneg (dist m.snd μB)]
  have hmA : m.fst = μA := dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hA0)
  have hmB : m.snd = μB := dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hB0)
  have hzA := hA.2 p.fst q.fst μA z.fst (dist_gpt_half_left hA _ _) (dist_gpt_half_right hA _ _)
  have hzB := hB.2 p.snd q.snd μB z.snd (dist_gpt_half_left hB _ _) (dist_gpt_half_right hB _ _)
  rw [dist_sq z m, dist_sq z p, dist_sq z q, dist_sq p q, hmA, hmB]
  linarith

theorem isHadamard (hA : IsHadamard A) (hB : IsHadamard B) : IsHadamard (L2Pair A B) := by
  have : CompleteSpace A := hA.1
  have : CompleteSpace B := hB.1
  exact ⟨completeSpace, isGeodesic hA.2 hB.2, cn hA.2 hB.2⟩

/-- `ℝ × (∏ Y_i)_{ℓ²}` (main.tex l.1213) is a Hadamard space. -/
theorem isHadamard_real_l2Prod {ι : Type*} {Y : ι → Type*} [∀ i, MetricSpace (Y i)]
    {y : ∀ i, Y i} (hY : ∀ i, IsHadamard (Y i)) : IsHadamard (L2Pair ℝ (L2Prod Y y)) :=
  isHadamard isHadamard_real (L2Prod.isHadamard hY)

end L2Pair

end PaperIII.CAT0
