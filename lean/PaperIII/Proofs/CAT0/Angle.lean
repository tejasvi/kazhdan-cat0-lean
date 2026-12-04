import PaperIII.Proofs.CAT0.Convexity
/-!
# B+ library, item 2: monotone comparison angles (BH II.3.1) and the Alexandrov angle as a limit

In a CAT(0) space, with `c_x = geodPt b x` the geodesic `[b,x]`:
* `angF_mono_left`, `angF_mono_right`: the comparison angle `∠̄_b(c_x(s), c_y(t))` is
  nondecreasing in `s` and in `t` (BH II.3.1);
* `tendsto_angF`: hence it converges to the Alexandrov angle as `s, t → 0⁺`, and
  `alexAngle_le_angF`: the angle is the infimum of the comparison angles;
* `dist_sq_ge_cos` (law-of-cosines inequality):
  `d(x,y)² ≥ d(b,x)² + d(b,y)² − 2 d(b,x) d(b,y) cos ∠_b(x,y)`;
* `alexAngle_symm`, `alexAngle_self` (`∠_b(x,x) = 0`), `0 ≤ ∠ ≤ π`.
-/

namespace PaperIII.CAT0

open Metric Set Filter Topology

variable {X : Type*} [MetricSpace X]

/-- The comparison angle `∠̄_b(c_x(s), c_y(t))` as a function of `(s,t)`. -/
noncomputable def angF (b x y : X) (st : ℝ × ℝ) : ℝ :=
  compAngle st.1 st.2 (dist (geodPt b x st.1) (geodPt b y st.2))

theorem alexAngle_def (b x y : X) :
    alexAngle b x y = limsup (angF b x y) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := rfl

theorem compAngle_symm (s t c : ℝ) : compAngle s t c = compAngle t s c := by
  unfold compAngle; ring_nf

theorem compAngle_nonneg (s t c : ℝ) : 0 ≤ compAngle s t c := Real.arccos_nonneg _

theorem compAngle_le_pi (s t c : ℝ) : compAngle s t c ≤ Real.pi := Real.arccos_le_pi _

theorem angF_swap (b x y : X) (s t : ℝ) : angF b x y (s, t) = angF b y x (t, s) := by
  unfold angF; rw [compAngle_symm, dist_comm]

/-- The cosine of a comparison angle, when the three lengths satisfy the triangle inequality. -/
theorem cos_compAngle {s t c : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : |s - t| ≤ c) (h2 : c ≤ s + t) :
    Real.cos (compAngle s t c) = (s ^ 2 + t ^ 2 - c ^ 2) / (2 * s * t) := by
  unfold compAngle
  have hpos : 0 < 2 * s * t := by positivity
  have hc0 : 0 ≤ c := (abs_nonneg _).trans h1
  apply Real.cos_arccos
  · rw [le_div_iff₀ hpos]
    nlinarith [h2, hc0]
  · rw [div_le_iff₀ hpos]
    have := abs_le.mp h1
    have h3 : (s - t) ^ 2 ≤ c ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [h3]

/-- **BH II.3.1, the key estimate.** Along `[b,x]`, the cosine of the comparison angle against a
fixed point `Q` at distance `t` from `b` is nonincreasing. -/
theorem cosArg_anti (hX : IsCAT0 X) {b x : X} (Q : X) {t s s' : ℝ} (ht : 0 < t)
    (hQ : dist b Q = t) (hs' : 0 < s') (hss : s' ≤ s) (hs : s ≤ dist b x) :
    (s ^ 2 + t ^ 2 - dist (geodPt b x s) Q ^ 2) / (2 * s * t) ≤
      (s' ^ 2 + t ^ 2 - dist (geodPt b x s') Q ^ 2) / (2 * s' * t) := by
  have hs0 : 0 < s := lt_of_lt_of_le hs' hss
  have hc := isGeod_geodPt hX b x
  have hsI : s ∈ Icc (0 : ℝ) (dist b x) := ⟨hs0.le, hs⟩
  have hcs := hc.restrict hsI
  have hds : dist b (geodPt b x s) = s := hc.dist_left hsI
  set l := s' / s with hl
  have hl1 : l ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs'.le hs0.le, (div_le_one hs0).mpr hss⟩
  have hcn := cn_geod hX hcs Q hl1
  rw [hds, show l * s = s' from div_mul_cancel₀ s' hs0.ne', dist_comm Q b, hQ] at hcn
  set d := dist (geodPt b x s) Q
  set d' := dist (geodPt b x s') Q
  rw [dist_comm Q (geodPt b x s')] at hcn
  rw [dist_comm Q (geodPt b x s)] at hcn
  have key : s * d' ^ 2 ≤ (s - s') * t ^ 2 + s' * d ^ 2 - s * s' * (s - s') := by
    have h1 := mul_le_mul_of_nonneg_left hcn hs0.le
    have e : s * ((1 - l) * t ^ 2 + l * d ^ 2 - l * (1 - l) * s ^ 2) =
        (s - s') * t ^ 2 + s' * d ^ 2 - s * s' * (s - s') := by
      rw [hl]; field_simp
    linarith [h1, e.le, e.ge]
  have h2 : s' * (s ^ 2 + t ^ 2 - d ^ 2) ≤ s * (s' ^ 2 + t ^ 2 - d' ^ 2) := by nlinarith [key]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h2, ht]

/-- **BH II.3.1.** The comparison angle is nondecreasing in the first parameter. -/
theorem angF_mono_left (hX : IsCAT0 X) {b x y : X} {s s' t : ℝ} (hs' : 0 < s') (hss : s' ≤ s)
    (hs : s ≤ dist b x) (ht : 0 < t) (hty : t ≤ dist b y) :
    angF b x y (s', t) ≤ angF b x y (s, t) := by
  have hQ : dist b (geodPt b y t) = t := (isGeod_geodPt hX b y).dist_left ⟨ht.le, hty⟩
  unfold angF compAngle
  exact Real.arccos_le_arccos (cosArg_anti hX (geodPt b y t) ht hQ hs' hss hs)

theorem angF_mono_right (hX : IsCAT0 X) {b x y : X} {s t t' : ℝ} (hs : 0 < s)
    (hsx : s ≤ dist b x) (ht' : 0 < t') (htt : t' ≤ t) (hty : t ≤ dist b y) :
    angF b x y (s, t') ≤ angF b x y (s, t) := by
  rw [angF_swap, angF_swap b x y]
  exact angF_mono_left hX ht' htt hty hs hsx

theorem angF_mono (hX : IsCAT0 X) {b x y : X} {s s' t t' : ℝ} (hs' : 0 < s') (hss : s' ≤ s)
    (hs : s ≤ dist b x) (ht' : 0 < t') (htt : t' ≤ t) (ht : t ≤ dist b y) :
    angF b x y (s', t') ≤ angF b x y (s, t) :=
  (angF_mono_right hX hs' (hss.trans hs) ht' htt ht).trans
    (angF_mono_left hX hs' hss hs (ht'.trans_le htt) ht)

/-- The comparison angles are bounded below by their infimum, which is the limit. -/
theorem tendsto_angF_and_le (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) :
    Tendsto (angF b x y) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (alexAngle b x y)) ∧
      ∀ s ∈ Ioc (0 : ℝ) (dist b x), ∀ t ∈ Ioc (0 : ℝ) (dist b y),
        alexAngle b x y ≤ angF b x y (s, t) := by
  have hDx : 0 < dist b x := dist_pos.mpr (Ne.symm hx)
  have hDy : 0 < dist b y := dist_pos.mpr (Ne.symm hy)
  set D : Set (ℝ × ℝ) := Ioc (0 : ℝ) (dist b x) ×ˢ Ioc (0 : ℝ) (dist b y) with hD
  set L := sInf (angF b x y '' D) with hL
  have hne : (angF b x y '' D).Nonempty :=
    ⟨_, (dist b x, dist b y), ⟨⟨hDx, le_rfl⟩, ⟨hDy, le_rfl⟩⟩, rfl⟩
  have hbdd : BddBelow (angF b x y '' D) := ⟨0, by
    rintro _ ⟨st, -, rfl⟩; exact compAngle_nonneg _ _ _⟩
  have hLle : ∀ st ∈ D, L ≤ angF b x y st := fun st hst =>
    csInf_le hbdd ⟨st, hst, rfl⟩
  have hDmem : D ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) :=
    prod_mem_prod (Ioc_mem_nhdsGT hDx) (Ioc_mem_nhdsGT hDy)
  have htend : Tendsto (angF b x y) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [hDmem] with st hst using lt_of_lt_of_le ha (hLle st hst)
    · obtain ⟨_, ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne ha
      filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT hs₀.1) (Ioc_mem_nhdsGT ht₀.1)] with st hst
      exact lt_of_le_of_lt (angF_mono hX hst.1.1 hst.1.2 hs₀.2 hst.2.1 hst.2.2 ht₀.2) hlt
  have hlim : alexAngle b x y = L := htend.limsup_eq
  refine ⟨hlim ▸ htend, fun s hs t ht => hlim ▸ hLle (s, t) ⟨hs, ht⟩⟩

theorem tendsto_angF (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) :
    Tendsto (angF b x y) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (alexAngle b x y)) :=
  (tendsto_angF_and_le hX hx hy).1

/-- The Alexandrov angle is at most every comparison angle along `[b,x]`, `[b,y]`. -/
theorem alexAngle_le_angF (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) {s t : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) (dist b x)) (ht : t ∈ Ioc (0 : ℝ) (dist b y)) :
    alexAngle b x y ≤ angF b x y (s, t) :=
  (tendsto_angF_and_le hX hx hy).2 s hs t ht

theorem alexAngle_nonneg (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) :
    0 ≤ alexAngle b x y :=
  ge_of_tendsto (tendsto_angF hX hx hy) (Eventually.of_forall fun _ => compAngle_nonneg _ _ _)

theorem alexAngle_le_pi (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) :
    alexAngle b x y ≤ Real.pi :=
  le_of_tendsto (tendsto_angF hX hx hy) (Eventually.of_forall fun _ => compAngle_le_pi _ _ _)

/-- `∠_b(x,y) ≤ ∠̄_b(x,y)`. -/
theorem alexAngle_le_compAngle (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) :
    alexAngle b x y ≤ compAngle (dist b x) (dist b y) (dist x y) := by
  have hDx : 0 < dist b x := dist_pos.mpr (Ne.symm hx)
  have hDy : 0 < dist b y := dist_pos.mpr (Ne.symm hy)
  have h := alexAngle_le_angF hX hx hy ⟨hDx, le_rfl⟩ ⟨hDy, le_rfl⟩
  unfold angF at h
  rwa [(isGeod_geodPt hX b x).2.1, (isGeod_geodPt hX b y).2.1] at h

/-- **The law-of-cosines inequality**:
`d(x,y)² ≥ d(b,x)² + d(b,y)² − 2 d(b,x) d(b,y) cos ∠_b(x,y)`. -/
theorem dist_sq_ge_cos (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) :
    dist b x ^ 2 + dist b y ^ 2 - 2 * dist b x * dist b y * Real.cos (alexAngle b x y) ≤
      dist x y ^ 2 := by
  have hDx : 0 < dist b x := dist_pos.mpr (Ne.symm hx)
  have hDy : 0 < dist b y := dist_pos.mpr (Ne.symm hy)
  have h1 := alexAngle_le_compAngle hX hx hy
  have htri1 : |dist b x - dist b y| ≤ dist x y := by
    rw [dist_comm b x, dist_comm b y]; exact abs_dist_sub_le x y b
  have htri2 : dist x y ≤ dist b x + dist b y := by
    rw [dist_comm b x]; exact dist_triangle x b y
  have hcos := cos_compAngle hDx hDy htri1 htri2
  have h2 : Real.cos (compAngle (dist b x) (dist b y) (dist x y)) ≤ Real.cos (alexAngle b x y) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (alexAngle_nonneg hX hx hy) (compAngle_le_pi _ _ _) h1
  rw [hcos, div_le_iff₀ (by positivity)] at h2
  nlinarith [h2]

/-- Symmetry of the Alexandrov angle. -/
theorem alexAngle_symm (hX : IsCAT0 X) {b x y : X} (hx : x ≠ b) (hy : y ≠ b) :
    alexAngle b x y = alexAngle b y x := by
  have hDx : 0 < dist b x := dist_pos.mpr (Ne.symm hx)
  have hDy : 0 < dist b y := dist_pos.mpr (Ne.symm hy)
  have key : ∀ {u v : X}, u ≠ b → v ≠ b → alexAngle b u v ≤ alexAngle b v u := by
    intro u v hu hv
    have hDu : 0 < dist b u := dist_pos.mpr (Ne.symm hu)
    have hDv : 0 < dist b v := dist_pos.mpr (Ne.symm hv)
    refine ge_of_tendsto (tendsto_angF hX hv hu) ?_
    filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT hDv) (Ioc_mem_nhdsGT hDu)] with st hst
    rw [show st = (st.1, st.2) from rfl, ← angF_swap]
    exact alexAngle_le_angF hX hu hv hst.2 hst.1
  exact le_antisymm (key hx hy) (key hy hx)

/-- `∠_b(x,x) = 0`. -/
theorem alexAngle_self (hX : IsCAT0 X) {b x : X} (hx : x ≠ b) : alexAngle b x x = 0 := by
  have hDx : 0 < dist b x := dist_pos.mpr (Ne.symm hx)
  have hc := isGeod_geodPt hX b x
  refine tendsto_nhds_unique (tendsto_angF hX hx hx) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT hDx) (Ioc_mem_nhdsGT hDx)] with st hst
  unfold angF compAngle
  rw [hc.2.2 _ ⟨hst.1.1.le, hst.1.2⟩ _ ⟨hst.2.1.le, hst.2.2⟩, sq_abs]
  have hs := hst.1.1
  have ht := hst.2.1
  rw [show (st.1 ^ 2 + st.2 ^ 2 - (st.1 - st.2) ^ 2) / (2 * st.1 * st.2) = 1 by
    field_simp; ring, Real.arccos_one]

end PaperIII.CAT0
