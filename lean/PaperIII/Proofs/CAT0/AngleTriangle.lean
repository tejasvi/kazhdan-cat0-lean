import PaperIII.Proofs.CAT0.Angle
/-!
# B+ library, item 3: the triangle inequality for Alexandrov angles (BH I.1.14); `dirDist`

* `plane_lemma`: in the Euclidean plane, the ray at angle `φ₁` from the apex of a triangle with
  sides `t₁, t₂` and apex angle `φ₁ + φ₂ < π` meets the opposite side at a point at distance
  `t ≤ max(t₁,t₂)` from the apex, splitting it into segments of lengths `L₁, L₂` given by the law
  of cosines.
* `alexAngle_le_add`: `∠_b(y,z) ≤ ∠_b(x,y) + ∠_b(x,z)` (BH I.1.14, the argument of BH via a
  comparison triangle in the plane), and `alexAngle_triangle`.
* `tendsto_dirDist`: for `∠`-Cauchy sequences of directions the angles converge, so `dirDist`
  (a `limUnder`) is a genuine limit. `dirDist` is a pseudometric (`dirDist_self`, `dirDist_comm`,
  `dirDist_triangle`), and constant sequences give `dirDist = ∠_b` (`dirDist_const`).
-/

namespace PaperIII.CAT0

open Metric Set Filter Topology

/-- **Plane lemma** for BH I.1.14. -/
theorem plane_lemma {t₁ t₂ φ₁ φ₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hφ₁ : 0 < φ₁)
    (hφ₂ : 0 < φ₂) (hπ : φ₁ + φ₂ < Real.pi) :
    ∃ t L₁ L₂ : ℝ, 0 < t ∧ t ≤ max t₁ t₂ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      L₁ ^ 2 = t ^ 2 + t₁ ^ 2 - 2 * t * t₁ * Real.cos φ₁ ∧
      L₂ ^ 2 = t ^ 2 + t₂ ^ 2 - 2 * t * t₂ * Real.cos φ₂ ∧
      (L₁ + L₂) ^ 2 = t₁ ^ 2 + t₂ ^ 2 - 2 * t₁ * t₂ * Real.cos (φ₁ + φ₂) := by
  have hα0 : 0 < φ₁ + φ₂ := by linarith
  have hsa : 0 < Real.sin (φ₁ + φ₂) := Real.sin_pos_of_pos_of_lt_pi hα0 hπ
  have hs1 : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁ (by linarith)
  have hs2 : 0 < Real.sin φ₂ := Real.sin_pos_of_pos_of_lt_pi hφ₂ (by linarith)
  have hpa := Real.sin_sq_add_cos_sq (φ₁ + φ₂)
  have hp1 := Real.sin_sq_add_cos_sq φ₁
  have hc2 : Real.cos φ₂ = Real.cos (φ₁ + φ₂) * Real.cos φ₁ + Real.sin (φ₁ + φ₂) * Real.sin φ₁ := by
    rw [show φ₂ = (φ₁ + φ₂) - φ₁ by ring, Real.cos_sub]; ring_nf
  have hs2' : Real.sin φ₂ =
      Real.sin (φ₁ + φ₂) * Real.cos φ₁ - Real.cos (φ₁ + φ₂) * Real.sin φ₁ := by
    rw [show φ₂ = (φ₁ + φ₂) - φ₁ by ring, Real.sin_sub]; ring_nf
  set ca := Real.cos (φ₁ + φ₂)
  set sa := Real.sin (φ₁ + φ₂)
  set c1 := Real.cos φ₁
  set s1 := Real.sin φ₁
  set c2 := Real.cos φ₂
  set s2 := Real.sin φ₂
  have hden : 0 < t₁ * s1 + t₂ * s2 := by positivity
  set μ := t₁ * s1 / (t₁ * s1 + t₂ * s2) with hμ
  have hμ0 : 0 < μ := div_pos (by positivity) hden
  have hμ1 : μ < 1 := by rw [hμ, div_lt_one hden]; nlinarith [mul_pos ht₂ hs2]
  have hμeq : μ * (t₁ * s1 + t₂ * s2) = t₁ * s1 := by rw [hμ]; field_simp
  set w₁ := (1 - μ) * t₁ + μ * t₂ * ca with hw₁
  set w₂ := μ * t₂ * sa with hw₂
  have hw₂pos : 0 < w₂ := by positivity
  have hcross : w₁ * s1 = w₂ * c1 := by
    rw [hw₁, hw₂]; rw [hs2'] at hμeq; linear_combination -hμeq
  set t := w₂ / s1 with ht
  have htpos : 0 < t := div_pos hw₂pos hs1
  have hw₂t : w₂ = t * s1 := by rw [ht]; field_simp
  have hw₁t : w₁ = t * c1 := by
    have h : w₁ * s1 = t * c1 * s1 := by rw [hcross, hw₂t]; ring
    exact mul_right_cancel₀ hs1.ne' h
  set Lsq := t₁ ^ 2 + t₂ ^ 2 - 2 * t₁ * t₂ * ca with hLsq
  have hLsq0 : 0 ≤ Lsq := by
    have := Real.cos_le_one (φ₁ + φ₂)
    nlinarith [sq_nonneg (t₁ - t₂), mul_pos ht₁ ht₂]
  set L := Real.sqrt Lsq
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hLL : L ^ 2 = Lsq := Real.sq_sqrt hLsq0
  -- `x' − w = μ (x' − x'')` and `w − x'' = (1−μ)(x' − x'')`
  have e1 : (t₁ - w₁) ^ 2 + w₂ ^ 2 = μ ^ 2 * Lsq := by
    rw [hw₁, hw₂, hLsq]; linear_combination (μ ^ 2 * t₂ ^ 2) * hpa
  have e1' : (t₁ - w₁) ^ 2 + w₂ ^ 2 = t ^ 2 + t₁ ^ 2 - 2 * t * t₁ * c1 := by
    rw [hw₁t, hw₂t]; linear_combination t ^ 2 * hp1
  have e2 : (w₁ - t₂ * ca) ^ 2 + (w₂ - t₂ * sa) ^ 2 = (1 - μ) ^ 2 * Lsq := by
    rw [hw₁, hw₂, hLsq]; linear_combination ((1 - μ) ^ 2 * t₂ ^ 2) * hpa
  have e2' : (w₁ - t₂ * ca) ^ 2 + (w₂ - t₂ * sa) ^ 2 = t ^ 2 + t₂ ^ 2 - 2 * t * t₂ * c2 := by
    rw [hw₁t, hw₂t, hc2]; linear_combination t ^ 2 * hp1 + t₂ ^ 2 * hpa
  refine ⟨t, μ * L, (1 - μ) * L, htpos, ?_, by positivity,
    mul_nonneg (by linarith) hL0, ?_, ?_, ?_⟩
  · have ht2 : t ^ 2 = w₁ ^ 2 + w₂ ^ 2 := by rw [hw₁t, hw₂t]; linear_combination -(t ^ 2) * hp1
    have hw : w₁ ^ 2 + w₂ ^ 2 ≤ ((1 - μ) * t₁ + μ * t₂) ^ 2 := by
      have hca := Real.cos_le_one (φ₁ + φ₂)
      have hk : 0 ≤ 2 * (1 - μ) * μ * t₁ * t₂ * (1 - ca) := by
        have : 0 ≤ 1 - μ := by linarith
        have : 0 ≤ 1 - ca := by linarith
        positivity
      have e : ((1 - μ) * t₁ + μ * t₂) ^ 2 - (w₁ ^ 2 + w₂ ^ 2) =
          2 * (1 - μ) * μ * t₁ * t₂ * (1 - ca) := by
        rw [hw₁, hw₂]; linear_combination (-(μ ^ 2 * t₂ ^ 2)) * hpa
      linarith
    have hconv : (1 - μ) * t₁ + μ * t₂ ≤ max t₁ t₂ := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left t₁ t₂) (by linarith : (0 : ℝ) ≤ 1 - μ)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right t₁ t₂) hμ0.le
      linarith
    have hE0 : 0 ≤ (1 - μ) * t₁ + μ * t₂ :=
      add_nonneg (mul_nonneg (by linarith) ht₁.le) (mul_nonneg hμ0.le ht₂.le)
    have : t ≤ (1 - μ) * t₁ + μ * t₂ :=
      le_of_pow_le_pow_left₀ two_ne_zero hE0 (by rw [ht2]; exact hw)
    linarith
  · rw [mul_pow, hLL, ← e1, e1']
  · rw [mul_pow, hLL, ← e2, e2']
  · rw [show μ * L + (1 - μ) * L = L by ring, hLL]

variable {X : Type*} [MetricSpace X]

/-- If the comparison angle is `< φ` (with `φ ≤ π`), the opposite side is shorter than in the
Euclidean triangle with apex angle `φ`. -/
theorem dist_lt_of_compAngle_lt {s t c φ : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : |s - t| ≤ c)
    (h2 : c ≤ s + t) (hφ : φ ≤ Real.pi) (h : compAngle s t c < φ) :
    c ^ 2 < s ^ 2 + t ^ 2 - 2 * s * t * Real.cos φ := by
  have hcos := cos_compAngle hs ht h1 h2
  have hlt : Real.cos φ < Real.cos (compAngle s t c) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (compAngle_nonneg _ _ _) hφ h
  rw [hcos, lt_div_iff₀ (by positivity)] at hlt
  nlinarith

/-- If the comparison angle is `≥ φ` (with `0 ≤ φ`), the opposite side is at least the Euclidean
one. -/
theorem le_dist_of_le_compAngle {s t c φ : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : |s - t| ≤ c)
    (h2 : c ≤ s + t) (hφ : 0 ≤ φ) (h : φ ≤ compAngle s t c) :
    s ^ 2 + t ^ 2 - 2 * s * t * Real.cos φ ≤ c ^ 2 := by
  have hcos := cos_compAngle hs ht h1 h2
  have hle : Real.cos (compAngle s t c) ≤ Real.cos φ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hφ (compAngle_le_pi _ _ _) h
  rw [hcos, div_le_iff₀ (by positivity)] at hle
  nlinarith

theorem geodPt_dist_bounds (hX : IsCAT0 X) {b x y : X} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (dist b x))
    (ht : t ∈ Icc (0 : ℝ) (dist b y)) :
    |s - t| ≤ dist (geodPt b x s) (geodPt b y t) ∧ dist (geodPt b x s) (geodPt b y t) ≤ s + t := by
  have h1 : dist b (geodPt b x s) = s := (isGeod_geodPt hX b x).dist_left hs
  have h2 : dist b (geodPt b y t) = t := (isGeod_geodPt hX b y).dist_left ht
  constructor
  · have h := abs_dist_sub_le (geodPt b x s) (geodPt b y t) b
    rw [dist_comm (geodPt b x s) b, dist_comm (geodPt b y t) b, h1, h2] at h
    exact h
  · calc dist (geodPt b x s) (geodPt b y t) ≤ dist (geodPt b x s) b + dist b (geodPt b y t) :=
        dist_triangle _ _ _
      _ = s + t := by rw [dist_comm, h1, h2]

/-- **BH I.1.14**: `∠_b(y,z) ≤ ∠_b(x,y) + ∠_b(x,z)`. -/
theorem alexAngle_le_add (hX : IsCAT0 X) {b x y z : X} (hx : x ≠ b) (hy : y ≠ b) (hz : z ≠ b) :
    alexAngle b y z ≤ alexAngle b x y + alexAngle b x z := by
  by_contra hcon
  push_neg at hcon
  set A := alexAngle b x y
  set A' := alexAngle b x z
  set A'' := alexAngle b y z
  set δ := (A'' - A - A') / 4 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hA0 : 0 ≤ A := alexAngle_nonneg hX hx hy
  have hA'0 : 0 ≤ A' := alexAngle_nonneg hX hx hz
  have hA''π : A'' ≤ Real.pi := alexAngle_le_pi hX hy hz
  have hDx : 0 < dist b x := dist_pos.mpr (Ne.symm hx)
  have hDy : 0 < dist b y := dist_pos.mpr (Ne.symm hy)
  have hDz : 0 < dist b z := dist_pos.mpr (Ne.symm hz)
  have h1 : ∀ᶠ st in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), angF b x y st < A + δ :=
    (tendsto_angF hX hx hy).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ st in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), angF b x z st < A' + δ :=
    (tendsto_angF hX hx hz).eventually (gt_mem_nhds (by linarith))
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp (h1.and h2)
  obtain ⟨ε₁, hε₁, hε₁U⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨ε₂, hε₂, hε₂V⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
  have hε₁' : (0 : ℝ) < ε₁ := hε₁
  have hε₂' : (0 : ℝ) < ε₂ := hε₂
  set ε := min (min ε₁ ε₂) (min (dist b x) (min (dist b y) (dist b z))) / 2 with hεdef
  have hεpos : 0 < ε := by positivity
  have hεle : ε ≤ min (min ε₁ ε₂) (min (dist b x) (min (dist b y) (dist b z))) := by
    rw [hεdef]; have : 0 < min (min ε₁ ε₂) (min (dist b x) (min (dist b y) (dist b z))) := by
      positivity
    linarith
  have hεε₁ : ε < ε₁ := by
    have : min (min ε₁ ε₂) (min (dist b x) (min (dist b y) (dist b z))) ≤ ε₁ :=
      (min_le_left _ _).trans (min_le_left _ _)
    have : 0 < min (min ε₁ ε₂) (min (dist b x) (min (dist b y) (dist b z))) := by positivity
    rw [hεdef]; linarith
  have hεε₂ : ε < ε₂ := by
    have : min (min ε₁ ε₂) (min (dist b x) (min (dist b y) (dist b z))) ≤ ε₂ :=
      (min_le_left _ _).trans (min_le_right _ _)
    have : 0 < min (min ε₁ ε₂) (min (dist b x) (min (dist b y) (dist b z))) := by positivity
    rw [hεdef]; linarith
  have hεx : ε ≤ dist b x := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεy : ε ≤ dist b y :=
    hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεz : ε ≤ dist b z :=
    hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the Euclidean triangle
  have hπ' : (A + δ) + (A' + 2 * δ) < Real.pi := by linarith
  obtain ⟨t, L₁, L₂, ht0, htle, hL₁0, hL₂0, hL₁, hL₂, hL⟩ :=
    plane_lemma hεpos hεpos (by linarith : 0 < A + δ) (by linarith : 0 < A' + 2 * δ) hπ'
  rw [max_self] at htle
  have htx : t ∈ Icc (0 : ℝ) (dist b x) := ⟨ht0.le, htle.trans hεx⟩
  have hεyI : ε ∈ Icc (0 : ℝ) (dist b y) := ⟨hεpos.le, hεy⟩
  have hεzI : ε ∈ Icc (0 : ℝ) (dist b z) := ⟨hεpos.le, hεz⟩
  -- (i) and (ii)
  have hmem : (t, ε) ∈ U ×ˢ V :=
    ⟨hε₁U ⟨ht0, lt_of_le_of_lt htle hεε₁⟩, hε₂V ⟨hεpos, hεε₂⟩⟩
  have hi := (hUV hmem).1
  have hii := (hUV hmem).2
  obtain ⟨hb1, hb2⟩ := geodPt_dist_bounds hX htx hεyI
  obtain ⟨hb3, hb4⟩ := geodPt_dist_bounds hX htx hεzI
  obtain ⟨hb5, hb6⟩ := geodPt_dist_bounds hX hεyI hεzI
  have hd1 := dist_lt_of_compAngle_lt ht0 hεpos hb1 hb2 (by linarith) hi
  have hd2 := dist_lt_of_compAngle_lt ht0 hεpos hb3 hb4 (by linarith)
    (lt_trans hii (by linarith : A' + δ < A' + 2 * δ))
  rw [← hL₁] at hd1
  rw [← hL₂] at hd2
  have hlt1 : dist (geodPt b x t) (geodPt b y ε) < L₁ := lt_of_pow_lt_pow_left₀ 2 hL₁0 hd1
  have hlt2 : dist (geodPt b x t) (geodPt b z ε) < L₂ := lt_of_pow_lt_pow_left₀ 2 hL₂0 hd2
  -- (iii)
  have hge : (A + δ) + (A' + 2 * δ) ≤ angF b y z (ε, ε) :=
    le_trans (by linarith) (alexAngle_le_angF hX hy hz ⟨hεpos, hεy⟩ ⟨hεpos, hεz⟩)
  have hd3 := le_dist_of_le_compAngle hεpos hεpos hb5 hb6 (by linarith) hge
  rw [← hL] at hd3
  have hge3 : L₁ + L₂ ≤ dist (geodPt b y ε) (geodPt b z ε) :=
    le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg hd3
  have htri := dist_triangle (geodPt b y ε) (geodPt b x t) (geodPt b z ε)
  rw [dist_comm (geodPt b y ε) (geodPt b x t)] at htri
  linarith

/-- The triangle inequality for Alexandrov angles. -/
theorem alexAngle_triangle (hX : IsCAT0 X) {b x y z : X} (hx : x ≠ b) (hy : y ≠ b) (hz : z ≠ b) :
    alexAngle b x z ≤ alexAngle b x y + alexAngle b y z := by
  have h := alexAngle_le_add hX hy hx hz
  rwa [alexAngle_symm hX hy hx] at h

theorem abs_alexAngle_sub_le (hX : IsCAT0 X) {b a a' c c' : X} (ha : a ≠ b) (ha' : a' ≠ b)
    (hc : c ≠ b) (hc' : c' ≠ b) :
    |alexAngle b a c - alexAngle b a' c'| ≤ alexAngle b a a' + alexAngle b c c' := by
  have h1 := alexAngle_triangle hX ha ha' hc
  have h2 := alexAngle_triangle hX ha' hc' hc
  have h3 := alexAngle_triangle hX ha' ha hc'
  have h4 := alexAngle_triangle hX ha hc hc'
  rw [alexAngle_symm hX hc' hc] at h2
  rw [alexAngle_symm hX ha' ha] at h3
  rw [abs_le]
  constructor <;> linarith

/-- **`dirDist` is a genuine limit.** -/
theorem tendsto_dirDist (hX : IsCAT0 X) (b : X) (ξ η : DirSpace b) :
    Tendsto (fun n => alexAngle b (ξ.1 n).1 (η.1 n).1) atTop (𝓝 (dirDist b ξ η)) := by
  have hcauchy : CauchySeq (fun n => alexAngle b (ξ.1 n).1 (η.1 n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := ξ.2 (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := η.2 (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    calc |alexAngle b (ξ.1 m).1 (η.1 m).1 - alexAngle b (ξ.1 n).1 (η.1 n).1|
        ≤ alexAngle b (ξ.1 m).1 (ξ.1 n).1 + alexAngle b (η.1 m).1 (η.1 n).1 :=
          abs_alexAngle_sub_le hX (ξ.1 m).2 (ξ.1 n).2 (η.1 m).2 (η.1 n).2
      _ < ε / 2 + ε / 2 :=
          add_lt_add (hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn))
            (hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn))
      _ = ε := by ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  unfold dirDist
  rwa [hL.limUnder_eq]

theorem dirDist_self (hX : IsCAT0 X) (b : X) (ξ : DirSpace b) : dirDist b ξ ξ = 0 := by
  refine tendsto_nhds_unique (tendsto_dirDist hX b ξ ξ) ?_
  simp only [alexAngle_self hX (ξ.1 _).2]
  exact tendsto_const_nhds

theorem dirDist_comm (hX : IsCAT0 X) (b : X) (ξ η : DirSpace b) :
    dirDist b ξ η = dirDist b η ξ := by
  refine tendsto_nhds_unique (tendsto_dirDist hX b ξ η) ?_
  have := tendsto_dirDist hX b η ξ
  refine this.congr fun n => ?_
  exact alexAngle_symm hX (η.1 n).2 (ξ.1 n).2

theorem dirDist_triangle (hX : IsCAT0 X) (b : X) (ξ η ζ : DirSpace b) :
    dirDist b ξ ζ ≤ dirDist b ξ η + dirDist b η ζ :=
  le_of_tendsto_of_tendsto (tendsto_dirDist hX b ξ ζ)
    ((tendsto_dirDist hX b ξ η).add (tendsto_dirDist hX b η ζ))
    (Eventually.of_forall fun n => alexAngle_triangle hX (ξ.1 n).2 (η.1 n).2 (ζ.1 n).2)

theorem dirDist_nonneg (hX : IsCAT0 X) (b : X) (ξ η : DirSpace b) : 0 ≤ dirDist b ξ η :=
  ge_of_tendsto (tendsto_dirDist hX b ξ η)
    (Eventually.of_forall fun n => alexAngle_nonneg hX (ξ.1 n).2 (η.1 n).2)

theorem dirDist_le_pi (hX : IsCAT0 X) (b : X) (ξ η : DirSpace b) : dirDist b ξ η ≤ Real.pi :=
  le_of_tendsto (tendsto_dirDist hX b ξ η)
    (Eventually.of_forall fun n => alexAngle_le_pi hX (ξ.1 n).2 (η.1 n).2)

/-- The constant sequence of a direction is a point of `S_bX`. -/
def dirConst (hX : IsCAT0 X) {b : X} (x : Dir b) : DirSpace b :=
  ⟨fun _ => x, fun ε hε => ⟨0, fun _ _ _ _ => by rw [alexAngle_self hX x.2]; exact hε⟩⟩

theorem dirDist_const (hX : IsCAT0 X) {b : X} (x y : Dir b) :
    dirDist b (dirConst hX x) (dirConst hX y) = alexAngle b x.1 y.1 := by
  show limUnder atTop (fun _ : ℕ => alexAngle b x.1 y.1) = alexAngle b x.1 y.1
  exact tendsto_const_nhds.limUnder_eq

end PaperIII.CAT0
