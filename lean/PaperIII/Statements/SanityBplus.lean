import PaperIII.Statements.SecBplus
/-!
# Sanity checks (non-vacuity) for the B+ (draft) statements

Short, fully proved checks on the definitions of `Defs/CAT0.lean`:
1. `coneDistFn dist = coneDist` (by `rfl`): the cone distance of `lem:cones` is that of
   Prop 6.12, and `conePow 1` is the identity.
2. `ℝ` is a Hadamard space (`IsHadamard ℝ`), so the hypotheses on `X` in `lem:IN`, `thm:F`,
   `lem:tangentcone`, `lem:centring` and the auxiliary statements are satisfiable.
3. The midpoint `1` is a barycentre of the family `(0, 2)` in `ℝ`, so `IsBarycentre` (and the
   hypotheses of `lem:centring`) are satisfiable non-trivially.
4. The complete graph on two vertices is finite, connected and regular (`IsFinConnRegular`).
5. The tangent cone of `ℝ` at `0` comes out as expected. `geodPt` picks the points of the segments
   `[0, ±1]`. The angles are `∠_0(1,1) = ∠_0(−1,−1) = 0` and `∠_0(1,−1) = π`, so constant
   sequences are points of `S_0ℝ`. In `T_0ℝ`,
   `d((1,[1]),(1,[−1])) = 2 = |1 − (−1)|` and `d((1,[1]),(2,[1])) = 1 = |1 − 2|`.
6. (Audit R4a) The hypothesis of Lemma 2.2 (`stmt_lem_IN`) is satisfiable: for `X = ℝ`, every
   `b`, and `K = 1`, the map `ι_b(r, ξ) = r · side(ξ)` (the eventual side of `b` on which the
   direction sequence `ξ` lies) is an isometry `T_bℝ → ℝ` (`lemIN_hyp_real`).
7. (Audit R4b) An irreducible representation of dimension `2`: the cyclic group `⟨A⟩ ≅ ℤ/3`,
   `A = [[0,1],[1,1]]`, acting on `F_2²` (`rhoA_irreducible`), so the irreducibility hypothesis of
   `stmt_thm_bridge_b_rel` is satisfiable with `dim V ≥ 2`.
-/

namespace PaperIII

open Filter Topology

/-! ### 1. Cones -/

section Cone

variable {Y : Type*}

theorem coneDistFn_dist [PseudoMetricSpace Y] : coneDistFn (dist : Y → Y → ℝ) = coneDist := rfl

theorem conePow_one (y : NNReal × Y) : conePow 1 y = y := by
  simp [conePow]

end Cone

/-! ### 2. `ℝ` is a Hadamard space -/

theorem isGeodesicSpace_real : IsGeodesicSpace ℝ := by
  intro x y
  rcases le_total x y with hxy | hxy
  · refine ⟨fun t => x + t, by simp, ?_, ?_⟩
    · show x + dist x y = y
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      ring
    · intro s _ t _
      show dist (x + s) (x + t) = |s - t|
      rw [Real.dist_eq]
      congr 1
      ring
  · refine ⟨fun t => x - t, by simp, ?_, ?_⟩
    · show x - dist x y = y
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      ring
    · intro s _ t _
      show dist (x - s) (x - t) = |s - t|
      rw [Real.dist_eq, show x - s - (x - t) = -(s - t) by ring, abs_neg]

theorem cnInequality_real : CNInequality ℝ := by
  intro x y m z h1 h2
  simp only [Real.dist_eq] at h1 h2 ⊢
  have e1 : (x - m) ^ 2 = (x - y) ^ 2 / 4 := by
    rw [← sq_abs (x - m), h1, div_pow, sq_abs]
    norm_num
  have e2 : (m - y) ^ 2 = (x - y) ^ 2 / 4 := by
    rw [← sq_abs (m - y), h2, div_pow, sq_abs]
    norm_num
  have hm : m = (x + y) / 2 := by
    have h0 : (x + y - 2 * m) * (x - y) = 0 := by
      rw [show (x + y - 2 * m) * (x - y) = (x - m) ^ 2 - (m - y) ^ 2 by ring, e1, e2, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · have hxy : x = y := by linarith
      subst hxy
      have h3 : (x - m) ^ 2 = 0 := by rw [e1]; ring
      have h4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
      linarith
  subst hm
  simp only [sq_abs]
  apply le_of_eq
  ring

theorem isHadamard_real : IsHadamard ℝ :=
  ⟨inferInstance, isGeodesicSpace_real, cnInequality_real⟩

/-! ### 3. Barycentres -/

theorem isBarycentre_two_points : IsBarycentre (fun v : Bool => if v then (2 : ℝ) else 0) 1 := by
  intro y
  simp only [avg, finsum_eq_sum_of_fintype, Fintype.sum_bool, Nat.card_eq_fintype_card,
    Fintype.card_bool, ite_true, Real.dist_eq, sq_abs]
  simp only [Bool.false_eq_true, ite_false]
  nlinarith [sq_nonneg (y - 1)]

/-! ### 4. Graphs -/

theorem isFinConnRegular_top_two : IsFinConnRegular (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨SimpleGraph.connected_top, 1, fun v => ?_⟩
  rw [Set.ncard_eq_one]
  fin_cases v
  · exact ⟨1, by ext w; fin_cases w <;> simp⟩
  · exact ⟨0, by ext w; fin_cases w <;> simp⟩

/-! ### 5. The tangent cone of `ℝ` at `0` -/

section TangentReal

theorem geodPt_real_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : geodPt (0 : ℝ) 1 t = t := by
  have hex : ∃ z : ℝ, dist 0 z = t ∧ dist z 1 = dist (0 : ℝ) 1 - t := by
    refine ⟨t, ?_, ?_⟩
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht0]
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
      norm_num
  have h : dist 0 (geodPt (0 : ℝ) 1 t) = t ∧
      dist (geodPt (0 : ℝ) 1 t) 1 = dist (0 : ℝ) 1 - t := Classical.epsilon_spec hex
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at h
  have a1 := (abs_le.mp h.1.le).1
  have h2 : |geodPt (0 : ℝ) 1 t - 1| = 1 - t := by rw [h.2]; norm_num
  have a2 := (abs_le.mp h2.le).1
  linarith

theorem geodPt_real_neg_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    geodPt (0 : ℝ) (-1) t = -t := by
  have hex : ∃ z : ℝ, dist 0 z = t ∧ dist z (-1) = dist (0 : ℝ) (-1) - t := by
    refine ⟨-t, ?_, ?_⟩
    · rw [Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg ht0]
    · rw [Real.dist_eq, Real.dist_eq, show -t - -1 = 1 - t by ring, abs_of_nonneg (by linarith)]
      norm_num
  have h : dist 0 (geodPt (0 : ℝ) (-1) t) = t ∧
      dist (geodPt (0 : ℝ) (-1) t) (-1) = dist (0 : ℝ) (-1) - t := Classical.epsilon_spec hex
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at h
  have a1 := (abs_le.mp h.1.le).2
  have h2 : |geodPt (0 : ℝ) (-1) t - -1| = 1 - t := by rw [h.2]; norm_num
  have a2 := (abs_le.mp h2.le).2
  linarith

theorem Ioo_prod_mem :
    Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) :=
  prod_mem_prod (Ioo_mem_nhdsGT (by norm_num)) (Ioo_mem_nhdsGT (by norm_num))

theorem compAngle_same {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : compAngle s t |s - t| = 0 := by
  rw [compAngle, sq_abs]
  have : (s ^ 2 + t ^ 2 - (s - t) ^ 2) / (2 * s * t) = 1 := by
    field_simp
    ring
  rw [this, Real.arccos_one]

theorem compAngle_opp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : compAngle s t |s - -t| = Real.pi := by
  rw [compAngle, sq_abs]
  have : (s ^ 2 + t ^ 2 - (s - -t) ^ 2) / (2 * s * t) = -1 := by
    field_simp
    ring
  rw [this, Real.arccos_neg_one]

theorem alexAngle_real_one_one : alexAngle (0 : ℝ) 1 1 = 0 := by
  have hev : ∀ᶠ st : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      compAngle st.1 st.2 (dist (geodPt (0 : ℝ) 1 st.1) (geodPt (0 : ℝ) 1 st.2)) = 0 := by
    filter_upwards [Ioo_prod_mem] with st hst
    obtain ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ := hst
    rw [geodPt_real_one hs0.le hs1.le, geodPt_real_one ht0.le ht1.le, Real.dist_eq]
    exact compAngle_same hs0 ht0
  rw [alexAngle, limsup_congr hev, limsup_const]

theorem alexAngle_real_neg_one_neg_one : alexAngle (0 : ℝ) (-1) (-1) = 0 := by
  have hev : ∀ᶠ st : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      compAngle st.1 st.2 (dist (geodPt (0 : ℝ) (-1) st.1) (geodPt (0 : ℝ) (-1) st.2)) = 0 := by
    filter_upwards [Ioo_prod_mem] with st hst
    obtain ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ := hst
    rw [geodPt_real_neg_one hs0.le hs1.le, geodPt_real_neg_one ht0.le ht1.le, Real.dist_eq,
      show -st.1 - -st.2 = -(st.1 - st.2) by ring, abs_neg]
    exact compAngle_same hs0 ht0
  rw [alexAngle, limsup_congr hev, limsup_const]

theorem alexAngle_real_one_neg_one : alexAngle (0 : ℝ) 1 (-1) = Real.pi := by
  have hev : ∀ᶠ st : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      compAngle st.1 st.2 (dist (geodPt (0 : ℝ) 1 st.1) (geodPt (0 : ℝ) (-1) st.2)) =
        Real.pi := by
    filter_upwards [Ioo_prod_mem] with st hst
    obtain ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ := hst
    rw [geodPt_real_one hs0.le hs1.le, geodPt_real_neg_one ht0.le ht1.le, Real.dist_eq]
    exact compAngle_opp hs0 ht0
  rw [alexAngle, limsup_congr hev, limsup_const]

/-- The constant sequence of directions `[x]_0` in `ℝ`, a point of `S_0ℝ` when `∠_0(x,x) = 0`. -/
def dirConstReal (x : ℝ) (hx : x ≠ 0) (h : alexAngle (0 : ℝ) x x = 0) : DirSpace (0 : ℝ) :=
  ⟨fun _ => ⟨x, hx⟩, fun ε hε => ⟨0, fun _ _ _ _ => by simpa [h] using hε⟩⟩

theorem dirDist_dirConstReal {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : alexAngle (0 : ℝ) x x = 0)
    (h' : alexAngle (0 : ℝ) y y = 0) :
    dirDist (0 : ℝ) (dirConstReal x hx h) (dirConstReal y hy h') = alexAngle (0 : ℝ) x y := by
  show limUnder atTop (fun _ : ℕ => alexAngle (0 : ℝ) x y) = alexAngle (0 : ℝ) x y
  exact tendsto_const_nhds.limUnder_eq

/-- `[1]_0 ∈ S_0ℝ`. -/
noncomputable def dirPos : DirSpace (0 : ℝ) := dirConstReal 1 one_ne_zero alexAngle_real_one_one

/-- `[−1]_0 ∈ S_0ℝ`. -/
noncomputable def dirNeg : DirSpace (0 : ℝ) :=
  dirConstReal (-1) (by norm_num) alexAngle_real_neg_one_neg_one

theorem tanDist_real_opposite : tanDist (0 : ℝ) (1, dirPos) (1, dirNeg) = 2 := by
  rw [tanDist, coneDistFn, dirPos, dirNeg, dirDist_dirConstReal, alexAngle_real_one_neg_one,
    min_self, Real.cos_pi]
  rw [show ((1 : NNReal) : ℝ) ^ 2 + ((1 : NNReal) : ℝ) ^ 2 -
      2 * ((1 : NNReal) : ℝ) * ((1 : NNReal) : ℝ) * -1 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem tanDist_real_radial : tanDist (0 : ℝ) (1, dirPos) (2, dirPos) = 1 := by
  rw [tanDist, coneDistFn, dirPos, dirDist_dirConstReal, alexAngle_real_one_one,
    min_eq_left Real.pi_pos.le, Real.cos_zero]
  rw [show ((1 : NNReal) : ℝ) ^ 2 + ((2 : NNReal) : ℝ) ^ 2 -
      2 * ((1 : NNReal) : ℝ) * ((2 : NNReal) : ℝ) * 1 = 1 by norm_num]
  exact Real.sqrt_one

end TangentReal

/-! ### 6. (R4a) The hypothesis of Lemma 2.2 for `X = ℝ` -/

section R4a


/-- In `ℝ`, the point of `[b, x]` at distance `t` from `b`, for `b < x`. -/
theorem geodPt_real_lt {b x t : ℝ} (hbx : b < x) (ht0 : 0 ≤ t) (ht1 : t ≤ x - b) :
    geodPt b x t = b + t := by
  have hex : ∃ z : ℝ, dist b z = t ∧ dist z x = dist b x - t := by
    refine ⟨b + t, ?_, ?_⟩
    · rw [Real.dist_eq, show b - (b + t) = -t by ring, abs_neg, abs_of_nonneg ht0]
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
  have h : dist b (geodPt b x t) = t ∧ dist (geodPt b x t) x = dist b x - t :=
    Classical.epsilon_spec hex
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : b - x ≤ 0)] at h
  have a1 := (abs_le.mp h.1.le).1
  have a2 := (abs_le.mp h.2.le).1
  linarith

/-- In `ℝ`, the point of `[b, x]` at distance `t` from `b`, for `x < b`. -/
theorem geodPt_real_gt {b x t : ℝ} (hxb : x < b) (ht0 : 0 ≤ t) (ht1 : t ≤ b - x) :
    geodPt b x t = b - t := by
  have hex : ∃ z : ℝ, dist b z = t ∧ dist z x = dist b x - t := by
    refine ⟨b - t, ?_, ?_⟩
    · rw [Real.dist_eq, show b - (b - t) = t by ring, abs_of_nonneg ht0]
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
  have h : dist b (geodPt b x t) = t ∧ dist (geodPt b x t) x = dist b x - t :=
    Classical.epsilon_spec hex
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ b - x)] at h
  have a1 := (abs_le.mp h.1.le).2
  have a2 := (abs_le.mp h.2.le).2
  linarith

/-- The side of `b` on which `x` lies, as `±1`. -/
noncomputable def side (b x : ℝ) : ℝ := if b < x then 1 else -1

/-- In `ℝ`, `geodPt b x t = b + t·side(b,x)` for `0 ≤ t ≤ |x − b|`. -/
theorem geodPt_real {b x t : ℝ} (hx : x ≠ b) (ht0 : 0 ≤ t) (ht1 : t ≤ |x - b|) :
    geodPt b x t = b + t * side b x := by
  unfold side
  split_ifs with h
  · rw [abs_of_pos (by linarith)] at ht1
    rw [geodPt_real_lt h ht0 ht1]
    ring
  · have h' : x < b := lt_of_le_of_ne (not_lt.mp h) hx
    rw [abs_of_neg (by linarith)] at ht1
    rw [geodPt_real_gt h' ht0 (by linarith)]
    ring

theorem compAngle_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : compAngle s t (s + t) = Real.pi := by
  have h := compAngle_opp hs ht
  rwa [show s - -t = s + t by ring, abs_of_pos (by linarith)] at h

/-- In `ℝ`, `∠_b(x,y) = 0` if `x, y` lie on the same side of `b`, and `π` otherwise. -/
theorem alexAngle_real {b x y : ℝ} (hx : x ≠ b) (hy : y ≠ b) :
    alexAngle b x y = if side b x = side b y then 0 else Real.pi := by
  have hδx : 0 < |x - b| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hδy : 0 < |y - b| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hmem : Set.Ioo (0 : ℝ) (min |x - b| |y - b|) ×ˢ Set.Ioo (0 : ℝ) (min |x - b| |y - b|) ∈
      𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) :=
    prod_mem_prod (Ioo_mem_nhdsGT (lt_min hδx hδy)) (Ioo_mem_nhdsGT (lt_min hδx hδy))
  have hsx : side b x = 1 ∨ side b x = -1 := by unfold side; split_ifs <;> simp
  have hsy : side b y = 1 ∨ side b y = -1 := by unfold side; split_ifs <;> simp
  have hev : ∀ᶠ st : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      compAngle st.1 st.2 (dist (geodPt b x st.1) (geodPt b y st.2)) =
        if side b x = side b y then 0 else Real.pi := by
    filter_upwards [hmem] with st hst
    obtain ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ := hst
    rw [geodPt_real hx hs0.le ((lt_min_iff.mp hs1).1).le,
      geodPt_real hy ht0.le ((lt_min_iff.mp ht1).2).le, Real.dist_eq]
    split_ifs with h
    · rw [h, show b + st.1 * side b y - (b + st.2 * side b y) = (st.1 - st.2) * side b y by ring,
        abs_mul]
      rcases hsy with e | e <;> simp [e, compAngle_same hs0 ht0]
    · have h' : side b y = -side b x := by
        rcases hsx with e | e <;> rcases hsy with e' | e'
        · exact absurd (e.trans e'.symm) h
        · simp [e, e']
        · simp [e, e']
        · exact absurd (e.trans e'.symm) h
      rw [h', show b + st.1 * side b x - (b + st.2 * -side b x) = (st.1 + st.2) * side b x by ring,
        abs_mul]
      rcases hsx with e | e <;> simp [e, abs_of_pos (add_pos hs0 ht0), compAngle_add hs0 ht0]
  rw [alexAngle, limsup_congr hev, limsup_const]

theorem side_cases (b x : ℝ) : side b x = 1 ∨ side b x = -1 := by
  unfold side
  split_ifs <;> simp

/-- A `∠`-Cauchy sequence of directions in `ℝ` eventually stays on one side of `b`. -/
theorem dirSpace_real_side (b : ℝ) (ξ : DirSpace b) :
    ∃ N : ℕ, ∀ n ≥ N, side b (ξ.1 n).1 = side b (ξ.1 N).1 := by
  obtain ⟨N, hN⟩ := ξ.2 1 one_pos
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn N le_rfl
  rw [alexAngle_real (ξ.1 n).2 (ξ.1 N).2] at h
  split_ifs at h with hs
  · exact hs
  · exact absurd h (not_lt.mpr (by linarith [Real.pi_gt_three]))

/-- The eventual side `±1` of a direction of `ℝ` at `b`. -/
noncomputable def dirSide (b : ℝ) (ξ : DirSpace b) : ℝ :=
  side b (ξ.1 (Classical.choose (dirSpace_real_side b ξ))).1

theorem dirSide_eventually (b : ℝ) (ξ : DirSpace b) :
    ∀ᶠ n in atTop, side b (ξ.1 n).1 = dirSide b ξ :=
  eventually_atTop.mpr ⟨_, Classical.choose_spec (dirSpace_real_side b ξ)⟩

theorem dirSide_cases (b : ℝ) (ξ : DirSpace b) : dirSide b ξ = 1 ∨ dirSide b ξ = -1 :=
  side_cases _ _

theorem dirDist_real (b : ℝ) (ξ η : DirSpace b) :
    dirDist b ξ η = if dirSide b ξ = dirSide b η then 0 else Real.pi := by
  have hev : ∀ᶠ n in atTop, alexAngle b (ξ.1 n).1 (η.1 n).1 =
      if dirSide b ξ = dirSide b η then 0 else Real.pi := by
    filter_upwards [dirSide_eventually b ξ, dirSide_eventually b η] with n h1 h2
    rw [alexAngle_real (ξ.1 n).2 (η.1 n).2, h1, h2]
  show limUnder atTop (fun n => alexAngle b (ξ.1 n).1 (η.1 n).1) = _
  exact (tendsto_const_nhds.congr' (hev.mono fun n h => h.symm)).limUnder_eq

/-- `ι(r, ξ) = r · side(ξ)` is an isometry `T_bℝ → ℝ`. -/
theorem norm_iota_real_sub (b : ℝ) (v v' : TanCone b) :
    ‖(v.1 : ℝ) * dirSide b v.2 - (v'.1 : ℝ) * dirSide b v'.2‖ = tanDist b v v' := by
  have hr : (0 : ℝ) ≤ v.1 := v.1.2
  have hs : (0 : ℝ) ≤ v'.1 := v'.1.2
  rw [tanDist, coneDistFn, dirDist_real, Real.norm_eq_abs]
  split_ifs with h
  · rw [h, min_eq_left Real.pi_pos.le, Real.cos_zero, ← sub_mul, abs_mul,
      show (v.1 : ℝ) ^ 2 + (v'.1 : ℝ) ^ 2 - 2 * v.1 * v'.1 * 1 = ((v.1 : ℝ) - v'.1) ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
    rcases dirSide_cases b v'.2 with e | e <;> simp [e]
  · have h' : dirSide b v'.2 = -dirSide b v.2 := by
      rcases dirSide_cases b v.2 with e | e <;> rcases dirSide_cases b v'.2 with e' | e'
      · exact absurd (e.trans e'.symm) h
      · simp [e, e']
      · simp [e, e']
      · exact absurd (e.trans e'.symm) h
    rw [h', min_self, Real.cos_pi,
      show (v.1 : ℝ) * dirSide b v.2 - (v'.1 : ℝ) * -dirSide b v.2 =
        ((v.1 : ℝ) + v'.1) * dirSide b v.2 by ring, abs_mul,
      show (v.1 : ℝ) ^ 2 + (v'.1 : ℝ) ^ 2 - 2 * v.1 * v'.1 * -1 = ((v.1 : ℝ) + v'.1) ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
    rcases dirSide_cases b v.2 with e | e <;> simp [e]

/-- **Sanity (R4a)**: the hypothesis of Lemma 2.2 (`stmt_lem_IN`) holds for `X = ℝ` with `K = 1`:
`ι_b(r, ξ) = r · side(ξ)` is an isometry of `T_bℝ` onto `ℝ`. -/
theorem lemIN_hyp_real (b : ℝ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (ι : TanCone b → H),
      (∀ v, ‖ι v‖ = (v.1 : ℝ)) ∧ (∀ v v', ‖ι v - ι v'‖ ≤ tanDist b v v') ∧
        (∀ v v', (1 : ℝ)⁻¹ * tanDist b v v' ≤ ‖ι v - ι v'‖) := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, fun v => (v.1 : ℝ) * dirSide b v.2,
    fun v => ?_, fun v v' => (norm_iota_real_sub b v v').le, fun v v' => ?_⟩
  · rw [Real.norm_eq_abs, abs_mul, NNReal.abs_eq]
    rcases dirSide_cases b v.2 with e | e <;> simp [e]
  · rw [norm_iota_real_sub, inv_one, one_mul]

end R4a

/-! ### 7. (R4b) An irreducible representation of dimension `2` -/

section R4b

open Module


/-- `A(x, y) = (y, x + y)` on `F_2²` (the matrix `[[0,1],[1,1]]`, of order 3). -/
def matA : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v := ![v 1, v 0 + v 1]
  map_add' v w := by
    funext i
    fin_cases i <;> simp; ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp; ring

lemma matA_cube (v : Fin 2 → ZMod 2) : matA (matA (matA v)) = v := by
  revert v
  decide

/-- `A` as a unit of `End(F_2²)`. -/
def unitA : (Module.End (ZMod 2) (Fin 2 → ZMod 2))ˣ where
  val := matA
  inv := matA * matA
  val_inv := LinearMap.ext fun v => matA_cube v
  inv_val := LinearMap.ext fun v => matA_cube v

/-- The cyclic group `⟨A⟩ ≅ ℤ/3`. -/
abbrev QA : Subgroup (Module.End (ZMod 2) (Fin 2 → ZMod 2))ˣ := Subgroup.zpowers unitA

/-- Its natural representation on `F_2²`. -/
def rhoA : Representation (ZMod 2) QA (Fin 2 → ZMod 2) :=
  (Units.coeHom (Module.End (ZMod 2) (Fin 2 → ZMod 2))).comp QA.subtype

lemma rhoA_gen (v : Fin 2 → ZMod 2) : rhoA ⟨unitA, Subgroup.mem_zpowers unitA⟩ v = matA v := rfl

lemma nonzero_cases : ∀ v : Fin 2 → ZMod 2, v ≠ 0 → v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
  decide

/-- `v` and `A v` span `F_2²` for `v ≠ 0`. -/
lemma span_v_Av (W : Submodule (ZMod 2) (Fin 2 → ZMod 2)) (v : Fin 2 → ZMod 2) (hv : v ≠ 0)
    (h1 : v ∈ W) (h2 : matA v ∈ W) : W = ⊤ := by
  have key : (![1, 0] : Fin 2 → ZMod 2) ∈ W ∧ (![0, 1] : Fin 2 → ZMod 2) ∈ W := by
    rcases nonzero_cases v hv with rfl | rfl | rfl
    · have e2 : matA ![1, 0] = ![0, 1] := by decide
      rw [e2] at h2
      exact ⟨h1, h2⟩
    · have e2 : matA ![0, 1] = ![1, 1] := by decide
      rw [e2] at h2
      have e3 : (![1, 1] : Fin 2 → ZMod 2) - ![0, 1] = ![1, 0] := by decide
      have := W.sub_mem h2 h1
      rw [e3] at this
      exact ⟨this, h1⟩
    · have e2 : matA ![1, 1] = ![1, 0] := by decide
      rw [e2] at h2
      have e3 : (![1, 1] : Fin 2 → ZMod 2) - ![1, 0] = ![0, 1] := by decide
      have := W.sub_mem h1 h2
      rw [e3] at this
      exact ⟨h2, this⟩
  rw [eq_top_iff]
  intro w _
  have hw : w = w 0 • (![1, 0] : Fin 2 → ZMod 2) + w 1 • (![0, 1] : Fin 2 → ZMod 2) := by
    funext i
    fin_cases i <;> simp
  rw [hw]
  exact W.add_mem (W.smul_mem _ key.1) (W.smul_mem _ key.2)

/-- **Sanity (R4b)**: an irreducible representation of dimension `2` (`ℤ/3` on `F_2²`), so the
irreducibility hypothesis of `stmt_thm_bridge_b_rel` is satisfiable with `dim V ≥ 2`. -/
theorem rhoA_irreducible : rhoA.IsIrreducible ∧ 2 ≤ finrank (ZMod 2) (Fin 2 → ZMod 2) := by
  have hnt : Nontrivial (Subrepresentation rhoA) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have h' := congrArg Subrepresentation.toSubmodule h
    have hmem : (![1, 0] : Fin 2 → ZMod 2) ∈ (⊤ : Subrepresentation rhoA).toSubmodule :=
      Submodule.mem_top
    rw [← h'] at hmem
    have h0 : (![1, 0] : Fin 2 → ZMod 2) = 0 := hmem
    exact absurd (congrFun h0 0) (by decide)
  refine ⟨{ eq_bot_or_eq_top := fun W => ?_ }, by simp⟩
  by_cases hW : W.toSubmodule = ⊥
  · left
    exact Subrepresentation.toSubmodule_injective hW
  · right
    apply Subrepresentation.toSubmodule_injective
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact span_v_Av W.toSubmodule v hv0 hvW
      (W.apply_mem_toSubmodule ⟨unitA, Subgroup.mem_zpowers unitA⟩ hvW)

end R4b

end PaperIII
