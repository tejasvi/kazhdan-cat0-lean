import PaperIII.Proofs.Sec3.Geodesic
import PaperIII.Defs.CAT0
/-!
# B+ library, item 1: the CN inequality along whole geodesics and convexity of the metric

For a CAT(0) space in the sense of `Defs/Geometry` (geodesic, with the CN inequality at metric
midpoints):
* `le_chord_of_midpoint`: a continuous midpoint-convex function on an interval lies below its
  chord;
* `cn_geod`: the CN inequality along a whole geodesic (BH II.1.9(1), II.2.3):
  `d(z, c(λD))² ≤ (1−λ) d(z,x)² + λ d(z,y)² − λ(1−λ) d(x,y)²`;
* `dist_geod_le`: `d(z, c(λD)) ≤ (1−λ) d(z,x) + λ d(z,y)`;
* `dist_geod_geod`: convexity of the metric, `d(c(λD), c'(λD')) ≤ (1−λ) d(x,x') + λ d(y,y')`
  (BH II.2.2);
* `eq_of_between`, `geodPt_eq`, `isGeod_geodPt`: `geodPt b x` is the geodesic `[b,x]`.
-/

namespace PaperIII.CAT0

open Metric Set Filter Topology

variable {X : Type*} [MetricSpace X]

/-- `c` is a geodesic from `x` to `y`, parametrised by arc length on `[0, d(x,y)]`. -/
def IsGeod (c : ℝ → X) (x y : X) : Prop :=
  c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y), dist (c s) (c t) = |s - t|

theorem exists_isGeod (hX : IsGeodesicSpace X) (x y : X) : ∃ c : ℝ → X, IsGeod c x y := hX x y

theorem IsGeod.dist_left {c : ℝ → X} {x y : X} (hc : IsGeod c x y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (dist x y)) : dist x (c s) = s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (dist x y) := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [← hc.1, hc.2.2 0 h0 s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]

theorem IsGeod.dist_right {c : ℝ → X} {x y : X} (hc : IsGeod c x y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (dist x y)) : dist (c s) y = dist x y - s := by
  have hD : dist x y ∈ Icc (0 : ℝ) (dist x y) := ⟨hs.1.trans hs.2, le_rfl⟩
  conv_lhs => rw [← hc.2.1]
  rw [hc.2.2 s hs _ hD, abs_of_nonpos (by linarith [hs.2])]; ring

theorem IsGeod.continuousOn {c : ℝ → X} {x y : X} (hc : IsGeod c x y) :
    ContinuousOn c (Icc (0 : ℝ) (dist x y)) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
  rw [hc.2.2 s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq]

/-- The reversed geodesic. -/
theorem IsGeod.reverse {c : ℝ → X} {x y : X} (hc : IsGeod c x y) :
    IsGeod (fun s => c (dist x y - s)) y x := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sub_zero]; exact hc.2.1
  · simp only [dist_comm y x, sub_self]; exact hc.1
  · intro s hs t ht
    rw [dist_comm y x] at hs ht
    have hs' : dist x y - s ∈ Icc (0 : ℝ) (dist x y) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht' : dist x y - t ∈ Icc (0 : ℝ) (dist x y) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only
    rw [hc.2.2 _ hs' _ ht', show dist x y - s - (dist x y - t) = -(s - t) by ring, abs_neg]

/-- The restriction of a geodesic to `[0, s]` is a geodesic from `x` to `c s`. -/
theorem IsGeod.restrict {c : ℝ → X} {x y : X} (hc : IsGeod c x y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (dist x y)) : IsGeod c x (c s) := by
  have hds : dist x (c s) = s := hc.dist_left hs
  refine ⟨hc.1, by rw [hds], ?_⟩
  intro u hu v hv
  rw [hds] at hu hv
  exact hc.2.2 u ⟨hu.1, hu.2.trans hs.2⟩ v ⟨hv.1, hv.2.trans hs.2⟩

/-- A continuous midpoint-convex function on `[a, b]` lies below its chord. -/
theorem le_chord_of_midpoint {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hmid : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, g ((u + v) / 2) ≤ (g u + g v) / 2) :
    ∀ t ∈ Icc a b, g t ≤ g a + (t - a) / (b - a) * (g b - g a) := by
  intro t ht
  have hba : 0 < b - a := by linarith
  set h : ℝ → ℝ := fun u => g u - (g a + (u - a) / (b - a) * (g b - g a)) with hdef
  have hcont : ContinuousOn h (Icc a b) := by
    refine hg.sub (Continuous.continuousOn ?_)
    fun_prop
  have hmid' : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, h ((u + v) / 2) ≤ (h u + h v) / 2 := by
    intro u hu v hv
    have := hmid u hu v hv
    simp only [hdef]
    have e : ((u + v) / 2 - a) / (b - a) * (g b - g a) =
        ((u - a) / (b - a) * (g b - g a) + (v - a) / (b - a) * (g b - g a)) / 2 := by
      field_simp; ring
    rw [e]; linarith
  have ha : h a = 0 := by simp [hdef]
  have hb : h b = 0 := by simp only [hdef]; field_simp; ring
  by_contra hcon
  push_neg at hcon
  have htpos : 0 < h t := by simp only [hdef]; linarith
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hcont
  set M := h m
  have hMpos : 0 < M := lt_of_lt_of_le htpos (hmax ht)
  set S : Set ℝ := Icc a b ∩ h ⁻¹' {M} with hS
  have hSclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSne : S.Nonempty := ⟨m, hm, rfl⟩
  have hSbdd : BddBelow S := ⟨a, fun u hu => hu.1.1⟩
  have ht'S : sInf S ∈ S := hSclosed.csInf_mem hSne hSbdd
  set t' := sInf S
  have hht' : h t' = M := ht'S.2
  have ht'a : a < t' := by
    refine lt_of_le_of_ne ht'S.1.1 fun h' => ?_
    rw [← h', ha] at hht'; linarith
  have ht'b : t' < b := by
    refine lt_of_le_of_ne ht'S.1.2 fun h' => ?_
    rw [h', hb] at hht'; linarith
  set δ := min (t' - a) (b - t') with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ t' - a := min_le_left _ _
  have hδ2 : δ ≤ b - t' := min_le_right _ _
  have hu : t' - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hv : t' + δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have h1 := hmid' (t' - δ) hu (t' + δ) hv
  rw [show (t' - δ + (t' + δ)) / 2 = t' by ring, hht'] at h1
  have h2 : h (t' + δ) ≤ M := hmax hv
  have h3 : h (t' - δ) < M := by
    by_contra h'
    push_neg at h'
    have heq : h (t' - δ) = M := le_antisymm (hmax hu) h'
    have : t' ≤ t' - δ := csInf_le hSbdd ⟨hu, heq⟩
    linarith
  linarith

/-- **The CN inequality along a whole geodesic** (BH II.1.9(1)). -/
theorem cn_geod (hX : IsCAT0 X) {x y : X} {c : ℝ → X} (hc : IsGeod c x y) (z : X) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) :
    dist z (c (l * dist x y)) ^ 2 ≤
      (1 - l) * dist z x ^ 2 + l * dist z y ^ 2 - l * (1 - l) * dist x y ^ 2 := by
  rcases (dist_nonneg (x := x) (y := y)).lt_or_eq with hDpos | hD0
  · set D := dist x y with hD
    set g : ℝ → ℝ := fun t => dist z (c t) ^ 2 - t ^ 2 with hgdef
    have hdc : ContinuousOn (fun t => dist z (c t)) (Icc 0 D) :=
      continuous_dist.comp_continuousOn (continuousOn_const.prodMk hc.continuousOn)
    have hgc : ContinuousOn g (Icc 0 D) := (hdc.pow 2).sub (continuousOn_id.pow 2)
    have hmid : ∀ u ∈ Icc 0 D, ∀ v ∈ Icc 0 D, g ((u + v) / 2) ≤ (g u + g v) / 2 := by
      intro u hu v hv
      have hw : (u + v) / 2 ∈ Icc 0 D := ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
      have huv : dist (c u) (c v) = |u - v| := hc.2.2 u hu v hv
      have hum : dist (c u) (c ((u + v) / 2)) = dist (c u) (c v) / 2 := by
        rw [hc.2.2 u hu _ hw, huv, show u - (u + v) / 2 = (u - v) / 2 by ring, abs_div,
          abs_two]
      have hwv : dist (c ((u + v) / 2)) (c v) = dist (c u) (c v) / 2 := by
        rw [hc.2.2 _ hw v hv, huv, show (u + v) / 2 - v = (u - v) / 2 by ring, abs_div,
          abs_two]
      have hcn := hX.2 (c u) (c v) (c ((u + v) / 2)) z hum hwv
      rw [huv, sq_abs] at hcn
      simp only [hgdef]
      nlinarith [hcn]
    have hlD : l * D ∈ Icc 0 D :=
      ⟨mul_nonneg hl.1 hDpos.le, by nlinarith [hl.2, hDpos.le]⟩
    have hchord := le_chord_of_midpoint hDpos hgc hmid (l * D) hlD
    have hcD : c D = y := hc.2.1
    simp only [hgdef, sub_zero, zero_pow two_ne_zero, hc.1, hcD] at hchord
    rw [show l * D / D = l by field_simp] at hchord
    nlinarith [hchord]
  · have hxy : x = y := dist_eq_zero.mp hD0.symm
    subst hxy
    rw [← hD0, mul_zero, hc.1]
    ring_nf
    exact le_refl _

/-- Convexity of the distance to a point along a geodesic. -/
theorem dist_geod_le (hX : IsCAT0 X) {x y : X} {c : ℝ → X} (hc : IsGeod c x y) (z : X) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) :
    dist z (c (l * dist x y)) ≤ (1 - l) * dist z x + l * dist z y := by
  have h1 := cn_geod hX hc z hl
  have htri : |dist z x - dist z y| ≤ dist x y := by
    rw [dist_comm z x, dist_comm z y]; exact abs_dist_sub_le x y z
  have hsq : (dist z x - dist z y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have h2 : dist z (c (l * dist x y)) ^ 2 ≤ ((1 - l) * dist z x + l * dist z y) ^ 2 := by
    have hl1 : 0 ≤ l * (1 - l) := mul_nonneg hl.1 (by linarith [hl.2])
    nlinarith [h1, hsq, hl1]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (add_nonneg (mul_nonneg (by linarith [hl.2]) dist_nonneg) (mul_nonneg hl.1 dist_nonneg)) h2

/-- **Convexity of the metric, common starting point** (BH II.2.2, first step). -/
theorem dist_geod_geod_apex (hX : IsCAT0 X) {p x y : X} {c c' : ℝ → X} (hc : IsGeod c p x)
    (hc' : IsGeod c' p y) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    dist (c (l * dist p x)) (c' (l * dist p y)) ≤ l * dist x y := by
  set P := c (l * dist p x)
  have hlx : l * dist p x ∈ Icc (0 : ℝ) (dist p x) :=
    ⟨mul_nonneg hl.1 dist_nonneg, by nlinarith [hl.2, dist_nonneg (x := p) (y := x)]⟩
  have hPp : dist P p = l * dist p x := by rw [dist_comm]; exact hc.dist_left hlx
  have h1 := cn_geod hX hc' P hl
  have h2 := cn_geod hX hc y hl
  rw [hPp, dist_comm P y] at h1
  rw [dist_comm y p] at h2
  have h3 : dist P (c' (l * dist p y)) ^ 2 ≤ (l * dist x y) ^ 2 := by
    have hl1 : 0 ≤ l := hl.1
    have hl2 : 0 ≤ 1 - l := by linarith [hl.2]
    rw [dist_comm y x] at h2
    nlinarith [h1, h2, mul_nonneg hl1 hl2]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hl.1 dist_nonneg) h3

/-- **Convexity of the metric** (BH II.2.2). -/
theorem dist_geod_geod (hX : IsCAT0 X) {x y x' y' : X} {c c' : ℝ → X} (hc : IsGeod c x y)
    (hc' : IsGeod c' x' y') {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    dist (c (l * dist x y)) (c' (l * dist x' y')) ≤ (1 - l) * dist x x' + l * dist y y' := by
  obtain ⟨c'', hc''⟩ := exists_isGeod hX.1 x y'
  have hl' : 1 - l ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hl.2], by linarith [hl.1]⟩
  have h1 := dist_geod_geod_apex hX hc hc'' hl
  have h2 := dist_geod_geod_apex hX hc''.reverse hc'.reverse hl'
  have e1 : dist x y' - (1 - l) * dist y' x = l * dist x y' := by rw [dist_comm y' x]; ring
  have e2 : dist x' y' - (1 - l) * dist y' x' = l * dist x' y' := by rw [dist_comm y' x']; ring
  rw [e1, e2, dist_comm x x'] at h2
  calc dist (c (l * dist x y)) (c' (l * dist x' y'))
      ≤ dist (c (l * dist x y)) (c'' (l * dist x y')) +
          dist (c'' (l * dist x y')) (c' (l * dist x' y')) := dist_triangle _ _ _
    _ ≤ l * dist y y' + (1 - l) * dist x' x := add_le_add h1 h2
    _ = (1 - l) * dist x x' + l * dist y y' := by rw [dist_comm x' x]; ring

/-- Points between `x` and `y` at the same distance from `x` coincide. -/
theorem eq_of_between (hX : IsCAT0 X) {x y a a' : X} (ha : dist x a + dist a y = dist x y)
    (ha' : dist x a' + dist a' y = dist x y) (h : dist x a = dist x a') : a = a' := by
  by_contra hne
  have hδ : 0 < dist a a' := dist_pos.mpr hne
  obtain ⟨m, ham, hma'⟩ := Sec3.exists_midpoint hX.1 a a'
  have hcx := hX.2 a a' m x ham hma'
  have hcy := hX.2 a a' m y ham hma'
  have hay : dist y a = dist x y - dist x a := by rw [dist_comm y a]; linarith
  have hay' : dist y a' = dist x y - dist x a := by rw [dist_comm y a', h]; linarith
  rw [← h] at hcx
  rw [hay, hay'] at hcy
  have hxm : dist x m < dist x a := by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    nlinarith
  have hym : dist y m < dist x y - dist x a := by
    have h0 : 0 ≤ dist x y - dist x a := by rw [← hay]; exact dist_nonneg
    refine lt_of_pow_lt_pow_left₀ 2 h0 ?_
    nlinarith
  have htri := dist_triangle x m y
  rw [dist_comm m y] at htri
  linarith

/-- `geodPt b x s` is the point `c(s)` of the geodesic `[b,x]`. -/
theorem geodPt_eq (hX : IsCAT0 X) {b x : X} {c : ℝ → X} (hc : IsGeod c b x) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (dist b x)) : geodPt b x s = c s := by
  have hP1 : dist b (c s) = s := hc.dist_left hs
  have hP2 : dist (c s) x = dist b x - s := hc.dist_right hs
  have hspec : dist b (geodPt b x s) = s ∧ dist (geodPt b x s) x = dist b x - s := by
    unfold geodPt
    exact Classical.epsilon_spec (p := fun z : X => dist b z = s ∧ dist z x = dist b x - s)
      ⟨c s, hP1, hP2⟩
  exact eq_of_between hX (x := b) (y := x) (by rw [hspec.1, hspec.2]; ring)
    (by rw [hP1, hP2]; ring) (by rw [hspec.1, hP1])

/-- `geodPt b ·` is a geodesic from `b` to `x`. -/
theorem isGeod_geodPt (hX : IsCAT0 X) (b x : X) : IsGeod (geodPt b x) b x := by
  obtain ⟨c, hc⟩ := exists_isGeod hX.1 b x
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (dist b x) := ⟨le_rfl, dist_nonneg⟩
  have hD : dist b x ∈ Icc (0 : ℝ) (dist b x) := ⟨dist_nonneg, le_rfl⟩
  refine ⟨by rw [geodPt_eq hX hc h0, hc.1], by rw [geodPt_eq hX hc hD, hc.2.1], ?_⟩
  intro s hs t ht
  rw [geodPt_eq hX hc hs, geodPt_eq hX hc ht]
  exact hc.2.2 s hs t ht

end PaperIII.CAT0
