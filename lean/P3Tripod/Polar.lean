import P3Tripod.TCRed

/-!
# Lemma 6.31: Polar decomposition on CAT(1) spaces (`P3Tripod.lem_polar`)

This file proves `P3Tripod.lem_polar : P3Tripod.stmt_lem_polar` (Paper III §6.9, Lemma 6.31):
at a global maximizer `v` of the balance function `B_w` of a balanced finitely supported
probability measure `w` on `(S, d)` equipped with `PolarDirData d v`, pushing `w` forward with
weights `w'_j = w_j sin d̄(v, σ_j) / M` produces a balanced measure `w'` on `P.Dir` (when `M > 0`)
and satisfies `D(w) ≤ β(w)² + M² D(w')`, with `D(w) ≤ β(w)²` whenever `M = 0` or `P.dDir` is
D-trivial.

The proof lifts any admissible map `h` on `P.Dir` into `ℝ^{w.n + 1}` via
`g_amb j = (cos a_j, sin a_j • h j)` (`a_j = d̄(v, σ_j)`) and transports `g_amb` back to
`EuclideanSpace ℝ (Fin w.n)` by an explicit Gram-preserving orthonormal-basis isometry.
-/

namespace P3Tripod
namespace CoreProof

open scoped InnerProductSpace

/-! ### 1. Finite-dimensional Gram realization in `EuclideanSpace ℝ (Fin n)` -/

lemma exists_euclid_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (f : Fin n → H) :
    ∃ f' : Fin n → EuclideanSpace ℝ (Fin n), ∀ j k, ⟪f' j, f' k⟫_ℝ = ⟪f j, f k⟫_ℝ := by
  let T : (Fin n → ℝ) →ₗ[ℝ] H :=
    { toFun := fun c => ∑ j : Fin n, c j • f j
      map_add' := fun c₁ c₂ => by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
  have hf_mem : ∀ j : Fin n, f j ∈ LinearMap.range T := by
    intro j
    refine ⟨fun k => if k = j then (1 : ℝ) else 0, ?_⟩
    change ∑ k : Fin n, (if k = j then (1 : ℝ) else 0) • f k = f j
    have hterm : ∀ k : Fin n, (if k = j then (1 : ℝ) else 0) • f k =
        if k = j then f k else 0 := fun k => by split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  have hfin : FiniteDimensional ℝ (LinearMap.range T) := Module.Finite.range T
  set m := Module.finrank ℝ (LinearMap.range T)
  have hrank : m ≤ n := by
    have hle := LinearMap.finrank_range_le T
    simpa [m, Module.finrank_fin_fun] using hle
  let b := stdOrthonormalBasis ℝ (LinearMap.range T)
  let embed : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun y => WithLp.toLp 2 (fun i : Fin n => if hi : i.1 < m then y ⟨i.1, hi⟩ else 0)
  have hembed_inner : ∀ x y : EuclideanSpace ℝ (Fin m), ⟪embed x, embed y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    rw [euclid_inner_eq, euclid_inner_eq]
    have hfilter : ∑ i : Fin n, embed x i * embed y i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), embed x i * embed y i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hnot : ¬ (i.1 < m) := by simpa using hi
      simp [embed, hnot]
    rw [hfilter]
    symm
    refine Finset.sum_bij (fun (i : Fin m) _ => (⟨i.1, lt_of_lt_of_le i.2 hrank⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro i _; simp [i.2]
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro j hj
      have hjm : j.1 < m := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hjm⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      simp [embed, i.2]
  let f' : Fin n → EuclideanSpace ℝ (Fin n) := fun j => embed (b.repr ⟨f j, hf_mem j⟩)
  refine ⟨f', fun j k => ?_⟩
  dsimp only [f']
  rw [hembed_inner, b.repr.inner_map_map]
  rfl

lemma norm_sum_smul_sq_eq_of_inner_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {n : ℕ} (c : Fin n → ℝ) (f₁ : Fin n → H₁) (f₂ : Fin n → H₂)
    (hinner : ∀ j k, ⟪f₁ j, f₁ k⟫_ℝ = ⟪f₂ j, f₂ k⟫_ℝ) :
    ‖∑ j : Fin n, c j • f₁ j‖ ^ 2 = ‖∑ j : Fin n, c j • f₂ j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hinner j k]

/-! ### 2. Truncated distance and spherical-lift admissibility -/

lemma truncDist_nonneg {S : Type*} {d : S → S → ℝ} (hd0 : ∀ x y, 0 ≤ d x y) (x y : S) :
    0 ≤ truncDist d x y :=
  le_min (hd0 x y) Real.pi_pos.le

lemma truncDist_le_pi {S : Type*} (d : S → S → ℝ) (x y : S) :
    truncDist d x y ≤ Real.pi :=
  min_le_right _ _

lemma truncDist_symm {S : Type*} {d : S → S → ℝ} (hdsym : ∀ x y, d x y = d y x) (x y : S) :
    truncDist d x y = truncDist d y x := by
  unfold truncDist; rw [hdsym x y]

lemma cos_le_polar_inner_of_boundary {S : Type*} {d : S → S → ℝ}
    (hd0 : ∀ x y, 0 ≤ d x y) (hdsym : ∀ x y, d x y = d y x)
    (hdtri : ∀ x y z, d x z ≤ d x y + d y z)
    (v x y : S) (r : ℝ) (hbd : truncDist d v x = 0 ∨ truncDist d v x = Real.pi) :
    Real.cos (truncDist d x y) ≤
      Real.cos (truncDist d v x) * Real.cos (truncDist d v y) +
        Real.sin (truncDist d v x) * Real.sin (truncDist d v y) * r := by
  set ax := truncDist d v x
  set ay := truncDist d v y
  set dxy := truncDist d x y
  have hay0 : 0 ≤ ay := truncDist_nonneg hd0 v y
  have haypi : ay ≤ Real.pi := truncDist_le_pi d v y
  have hdxy0 : 0 ≤ dxy := truncDist_nonneg hd0 x y
  have hdxypi : dxy ≤ Real.pi := truncDist_le_pi d x y
  rcases hbd with h0 | hpi
  · rw [h0, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, zero_mul, add_zero]
    have hdvx0 : d v x = 0 := by
      have hmin : min (d v x) Real.pi = 0 := h0
      rcases min_cases (d v x) Real.pi with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm.trans hmin
      · linarith [Real.pi_pos]
    have hle_d : d v y ≤ d x y := by
      have := hdtri v x y
      linarith
    have hay_le : ay ≤ dxy := min_le_min_right Real.pi hle_d
    exact Real.strictAntiOn_cos.antitoneOn ⟨hay0, haypi⟩ ⟨hdxy0, hdxypi⟩ hay_le
  · rw [hpi, Real.cos_pi, Real.sin_pi, zero_mul, zero_mul, add_zero]
    have hdvx_ge : Real.pi ≤ d v x := by
      have hmin : min (d v x) Real.pi = Real.pi := hpi
      exact hmin ▸ min_le_left (d v x) Real.pi
    by_cases hay_eq : ay = Real.pi
    · rw [hay_eq, Real.cos_pi]
      have : (-1 : ℝ) * (-1) = 1 := by norm_num
      rw [this]
      exact Real.cos_le_one _
    · have hay_lt : ay < Real.pi := lt_of_le_of_ne haypi hay_eq
      have hdvy_eq : d v y = ay := by
        rcases min_cases (d v y) Real.pi with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm
        · exact absurd h1 hay_eq
      by_cases hdxy_eq : dxy = Real.pi
      · rw [hdxy_eq, Real.cos_pi]
        have h1 : Real.cos ay ≤ 1 := Real.cos_le_one _
        linarith
      · have hdxy_lt : dxy < Real.pi := lt_of_le_of_ne hdxypi hdxy_eq
        have hdx_eq : d x y = dxy := by
          rcases min_cases (d x y) Real.pi with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1.symm
          · exact absurd h1 hdxy_eq
        have htri : Real.pi ≤ ay + dxy := by
          have := hdtri v y x
          rw [hdsym y x, hdvy_eq, hdx_eq] at this
          linarith
        have hpi_sub_le : Real.pi - ay ≤ dxy := by linarith
        have hpi_sub_nn : 0 ≤ Real.pi - ay := by linarith
        have hpi_sub_pi : Real.pi - ay ≤ Real.pi := by linarith
        have hanti := Real.strictAntiOn_cos.antitoneOn
          ⟨hpi_sub_nn, hpi_sub_pi⟩ ⟨hdxy0, hdxypi⟩ hpi_sub_le
        rw [Real.cos_pi_sub] at hanti
        linarith

lemma polar_lift_admissible {S : Type*} {d : S → S → ℝ}
    (hd0 : ∀ x y, 0 ≤ d x y) (hdsym : ∀ x y, d x y = d y x)
    (hdtri : ∀ x y z, d x z ≤ d x y + d y z)
    (w : FinProb S) (v : S) (P : PolarDirData d v)
    (h : Fin w.n → EuclideanSpace ℝ (Fin w.n))
    (hh_norm : ∀ j, ‖h j‖ = 1)
    (hh_cos : ∀ j k, 0 < w.wt j * Real.sin (truncDist d v (w.pts j)) →
      0 < w.wt k * Real.sin (truncDist d v (w.pts k)) →
      Real.cos (truncDist P.dDir (P.dirOf (w.pts j)) (P.dirOf (w.pts k))) ≤ ⟪h j, h k⟫_ℝ) :
    let a : Fin w.n → ℝ := fun j => truncDist d v (w.pts j)
    let g_amb : Fin w.n → EuclideanSpace ℝ (Fin (w.n + 1)) := fun j =>
      WithLp.toLp 2 (Fin.cons (Real.cos (a j)) (fun i : Fin w.n => Real.sin (a j) * h j i))
    IsAdmissible d w g_amb := by
  intro a g_amb
  have hinner : ∀ j k : Fin w.n,
      ⟪g_amb j, g_amb k⟫_ℝ =
        Real.cos (a j) * Real.cos (a k) + Real.sin (a j) * Real.sin (a k) * ⟪h j, h k⟫_ℝ := by
    intro j k
    rw [euclid_inner_eq, Fin.sum_univ_succ]
    simp only [g_amb, Fin.cons_zero, Fin.cons_succ]
    have htail : ∑ i : Fin w.n, Real.sin (a j) * h j i * (Real.sin (a k) * h k i) =
        Real.sin (a j) * Real.sin (a k) * ⟪h j, h k⟫_ℝ := by
      rw [euclid_inner_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [htail]
  have hnorm : ∀ j : Fin w.n, ‖g_amb j‖ = 1 := by
    intro j
    have hsq : ‖g_amb j‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner j j, real_inner_self_eq_norm_sq, hh_norm j]
      have hcs := Real.cos_sq_add_sin_sq (a j)
      nlinarith
    nlinarith [norm_nonneg (g_amb j)]
  refine ⟨hnorm, fun j k hwj hwk => ?_⟩
  rw [hinner j k]
  have haj0 : 0 ≤ a j := truncDist_nonneg hd0 v (w.pts j)
  have hajpi : a j ≤ Real.pi := truncDist_le_pi d v (w.pts j)
  have hak0 : 0 ≤ a k := truncDist_nonneg hd0 v (w.pts k)
  have hakpi : a k ≤ Real.pi := truncDist_le_pi d v (w.pts k)
  have hdjk_pi : truncDist d (w.pts j) (w.pts k) ≤ Real.pi := truncDist_le_pi d _ _
  by_cases hd_eq : truncDist d (w.pts j) (w.pts k) = Real.pi
  · rw [hd_eq, Real.cos_pi, ← hinner j k]
    have hcs := abs_real_inner_le_norm (g_amb j) (g_amb k)
    rw [hnorm j, hnorm k, mul_one] at hcs
    exact (abs_le.mp hcs).1
  · have hd_lt : truncDist d (w.pts j) (w.pts k) < Real.pi := lt_of_le_of_ne hdjk_pi hd_eq
    by_cases hjb : a j = 0 ∨ a j = Real.pi
    · exact cos_le_polar_inner_of_boundary hd0 hdsym hdtri v (w.pts j) (w.pts k) ⟪h j, h k⟫_ℝ hjb
    · by_cases hkb : a k = 0 ∨ a k = Real.pi
      · rw [truncDist_symm hdsym (w.pts j) (w.pts k), mul_comm (Real.cos (a j)),
          mul_comm (Real.sin (a j))]
        exact cos_le_polar_inner_of_boundary hd0 hdsym hdtri v (w.pts k) (w.pts j) ⟪h j, h k⟫_ℝ hkb
      · have haj_pos : 0 < a j := lt_of_le_of_ne haj0 (fun he => hjb (Or.inl he.symm))
        have haj_lt : a j < Real.pi := lt_of_le_of_ne hajpi (fun he => hjb (Or.inr he))
        have hak_pos : 0 < a k := lt_of_le_of_ne hak0 (fun he => hkb (Or.inl he.symm))
        have hak_lt : a k < Real.pi := lt_of_le_of_ne hakpi (fun he => hkb (Or.inr he))
        have hsph := P.sph_comp (w.pts j) (w.pts k) haj_pos haj_lt hak_pos hak_lt hd_lt
        have hsin_j : 0 ≤ Real.sin (a j) := Real.sin_nonneg_of_nonneg_of_le_pi haj0 hajpi
        have hsin_k : 0 ≤ Real.sin (a k) := Real.sin_nonneg_of_nonneg_of_le_pi hak0 hakpi
        have hcos_le := hh_cos j k (mul_pos hwj (Real.sin_pos_of_pos_of_lt_pi haj_pos haj_lt))
          (mul_pos hwk (Real.sin_pos_of_pos_of_lt_pi hak_pos hak_lt))
        nlinarith [mul_nonneg hsin_j hsin_k]

lemma betaVal_eq_neg_balFn_of_max {S : Type*} (d : S → S → ℝ) (w : FinProb S) (v : S)
    (hmax : ∀ x : S, balFn d w x ≤ balFn d w v) :
    betaVal d w = -(balFn d w v) := by
  unfold betaVal
  congr 1
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨balFn d w v, v, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hmax x
  · refine le_csSup ?_ ⟨v, rfl⟩
    refine ⟨balFn d w v, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hmax x

end CoreProof

open scoped InnerProductSpace
open CoreProof

/-- **Lemma 6.31** (`lem:polar`): polar decomposition at a global maximizer `v` of `B_w`. -/
theorem lem_polar : stmt_lem_polar := by
  intro S d _hdxx hd0 hdsym hdtri w v P _hw_bal hmax M
  have hbeta_sq : betaVal d w ^ 2 = balFn d w v ^ 2 := by
    rw [betaVal_eq_neg_balFn_of_max d w v hmax, neg_sq]
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (w.wt_nonneg j)
      (Real.sin_nonneg_of_nonneg_of_le_pi (truncDist_nonneg hd0 v (w.pts j)) (truncDist_le_pi d _ _))
  let a : Fin w.n → ℝ := fun j => truncDist d v (w.pts j)
  have hlift_bound : ∀ (h : Fin w.n → EuclideanSpace ℝ (Fin w.n)),
      (∀ j, ‖h j‖ = 1) →
      (∀ j k, 0 < w.wt j * Real.sin (a j) → 0 < w.wt k * Real.sin (a k) →
        Real.cos (truncDist P.dDir (P.dirOf (w.pts j)) (P.dirOf (w.pts k))) ≤ ⟪h j, h k⟫_ℝ) →
      dInv d w ≤ balFn d w v ^ 2 +
        ∑ i : Fin w.n, (∑ j : Fin w.n, w.wt j * Real.sin (a j) * h j i) ^ 2 := by
    intro h hh_norm hh_cos
    let g_amb : Fin w.n → EuclideanSpace ℝ (Fin (w.n + 1)) := fun j =>
      WithLp.toLp 2 (Fin.cons (Real.cos (a j)) (fun i : Fin w.n => Real.sin (a j) * h j i))
    have hadm_amb : IsAdmissible d w g_amb :=
      polar_lift_admissible hd0 hdsym hdtri w v P h hh_norm hh_cos
    obtain ⟨g, hginner⟩ := exists_euclid_isometry g_amb
    have hadm_g : IsAdmissible d w g := by
      refine ⟨fun j => ?_, fun j k hj hk => ?_⟩
      · have hsq : ‖g j‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, hginner j j, real_inner_self_eq_norm_sq, hadm_amb.1 j,
            one_pow]
        nlinarith [norm_nonneg (g j)]
      · rw [hginner j k]; exact hadm_amb.2 j k hj hk
    have hnorm_eq : ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2 =
        ‖∑ j : Fin w.n, w.wt j • g_amb j‖ ^ 2 :=
      norm_sum_smul_sq_eq_of_inner_eq w.wt g g_amb hginner
    have hamb_sq : ‖∑ j : Fin w.n, w.wt j • g_amb j‖ ^ 2 =
        balFn d w v ^ 2 +
          ∑ i : Fin w.n, (∑ j : Fin w.n, w.wt j * Real.sin (a j) * h j i) ^ 2 := by
      rw [euclid_norm_sq_eq, Fin.sum_univ_succ]
      congr 1
      · congr 1
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, g_amb, Fin.cons_zero]
        rfl
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, g_amb, Fin.cons_succ, mul_assoc]
    have hbdd : BddBelow {r : ℝ | ∃ g' : Fin w.n → EuclideanSpace ℝ (Fin w.n),
        IsAdmissible d w g' ∧ r = ‖∑ j : Fin w.n, w.wt j • g' j‖ ^ 2} := by
      refine ⟨0, ?_⟩
      rintro r ⟨_, _, rfl⟩
      exact sq_nonneg _
    calc dInv d w
        ≤ ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2 := csInf_le hbdd ⟨g, hadm_g, rfl⟩
      _ = ‖∑ j : Fin w.n, w.wt j • g_amb j‖ ^ 2 := hnorm_eq
      _ = balFn d w v ^ 2 +
            ∑ i : Fin w.n, (∑ j : Fin w.n, w.wt j * Real.sin (a j) * h j i) ^ 2 := hamb_sq
  have hpart1 : ∀ (hM : 0 < M),
      let w' : FinProb P.Dir :=
        { n := w.n
          pts := fun j => P.dirOf (w.pts j)
          wt := fun j => w.wt j * Real.sin (truncDist d v (w.pts j)) / M
          wt_nonneg := fun j => div_nonneg
            (mul_nonneg (w.wt_nonneg j) (Real.sin_nonneg_of_nonneg_of_le_pi
              (le_min (hd0 _ _) (le_of_lt Real.pi_pos)) (min_le_right _ _)))
            (le_of_lt hM)
          wt_sum := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hM) }
      IsBalanced P.dDir w' ∧ dInv d w ≤ betaVal d w ^ 2 + M ^ 2 * dInv P.dDir w' := by
    intro hM w'
    have hbal' : IsBalanced P.dDir w' := by
      intro ξ
      unfold balFn
      have hrew : ∑ j : Fin w'.n, w'.wt j * Real.cos (truncDist P.dDir ξ (w'.pts j)) =
          (∑ j : Fin w.n, w.wt j * Real.sin (truncDist d v (w.pts j)) *
            Real.cos (truncDist P.dDir ξ (P.dirOf (w.pts j)))) / M := by
        dsimp only [w']
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (P.first_var w hmax ξ) hM.le
    have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
    have hdInv_le : dInv d w ≤ betaVal d w ^ 2 + M ^ 2 * dInv P.dDir w' := by
      have hsub : (dInv d w - betaVal d w ^ 2) / M ^ 2 ≤ dInv P.dDir w' := by
        refine le_csInf (dInv_set_nonempty P.dDir w') ?_
        rintro r ⟨h, hadm, rfl⟩
        rw [div_le_iff₀' hM2_pos]
        have hlift := hlift_bound h hadm.1 fun j k hj hk => hadm.2 j k (div_pos hj hM) (div_pos hk hM)
        have htail : ∑ i : Fin w.n, (∑ j : Fin w.n, w.wt j * Real.sin (a j) * h j i) ^ 2 =
            M ^ 2 * ‖∑ j : Fin w'.n, w'.wt j • h j‖ ^ 2 := by
          rw [euclid_norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          have hcoord : ∑ j : Fin w.n, w.wt j * Real.sin (a j) * h j i =
              M * ∑ j : Fin w'.n, w'.wt j * h j i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [w', a]
            rw [← mul_assoc, mul_div_cancel₀ _ hM.ne']
          rw [hcoord, mul_pow]
        rw [htail, ← hbeta_sq] at hlift
        linarith
      have hmul := (div_le_iff₀' hM2_pos).mp hsub
      linarith
    exact ⟨hbal', hdInv_le⟩
  refine ⟨hpart1, fun hcase => ?_⟩
  have hM0_case : M = 0 → dInv d w ≤ betaVal d w ^ 2 := by
    intro hM0
    have hn : 0 < w.n := finProb_n_pos w
    let h0 : Fin w.n → EuclideanSpace ℝ (Fin w.n) := fun _ => unitVec hn
    have h0_norm : ∀ j, ‖h0 j‖ = 1 := fun _ => norm_unitVec hn
    have h0_cos : ∀ j k, 0 < w.wt j * Real.sin (a j) → 0 < w.wt k * Real.sin (a k) →
        Real.cos (truncDist P.dDir (P.dirOf (w.pts j)) (P.dirOf (w.pts k))) ≤
          ⟪h0 j, h0 k⟫_ℝ := fun _ _ _ _ => by
      dsimp only [h0]
      rw [real_inner_self_eq_norm_sq, norm_unitVec hn, one_pow]
      exact Real.cos_le_one _
    have hlift := hlift_bound h0 h0_norm h0_cos
    have hzero : ∀ j : Fin w.n, w.wt j * Real.sin (a j) = 0 := by
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin w.n)), 0 ≤ w.wt j * Real.sin (a j) := fun j _ =>
        mul_nonneg (w.wt_nonneg j)
          (Real.sin_nonneg_of_nonneg_of_le_pi (truncDist_nonneg hd0 v (w.pts j))
            (truncDist_le_pi d _ _))
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hM0 j (Finset.mem_univ j)
    have htail0 : ∑ i : Fin w.n, (∑ j : Fin w.n, w.wt j * Real.sin (a j) * h0 j i) ^ 2 = 0 := by
      simp [hzero]
    rw [htail0, add_zero, ← hbeta_sq] at hlift
    exact hlift
  rcases hcase with hM0 | htriv
  · exact hM0_case hM0
  · by_cases hM0 : M = 0
    · exact hM0_case hM0
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      obtain ⟨hbal', hle⟩ := hpart1 hM_pos
      have hd0' := htriv _ hbal'
      rw [hd0', mul_zero, add_zero] at hle
      exact hle

end P3Tripod
