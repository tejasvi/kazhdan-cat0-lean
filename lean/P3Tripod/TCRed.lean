import P3Tripod.INDelta

/-!
# Lemma 6.30: Tangent-cone reduction (`P3Tripod.lem_tcred`)

This file proves `P3Tripod.lem_tcred : P3Tripod.stmt_lem_tcred` (Paper III §6.9, Lemma 6.30):
at any barycentre `b` of a finitely supported probability measure `μ` on a metric space `X`
equipped with `TangentDirData b`, pushing `μ` forward with weights `w_j = μ_j d(y_j, b) / W`
produces a balanced probability measure `w` on `T.Dir` satisfying
`δ(μ) ≤ (W² / Z) D(w) ≤ D(w)`.
-/

namespace P3Tripod
namespace CoreProof

open scoped InnerProductSpace

lemma dInv_set_nonempty {S : Type*} (d : S → S → ℝ) (w : FinProb S) :
    {r : ℝ | ∃ g : Fin w.n → EuclideanSpace ℝ (Fin w.n),
      IsAdmissible d w g ∧ r = ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2}.Nonempty := by
  have hn : 0 < w.n := finProb_n_pos w
  let g : Fin w.n → EuclideanSpace ℝ (Fin w.n) := fun _ => unitVec hn
  have hadm : IsAdmissible d w g := by
    refine ⟨fun _ => norm_unitVec hn, fun _ _ _ _ => ?_⟩
    dsimp only [g]
    rw [real_inner_self_eq_norm_sq, norm_unitVec hn, one_pow]
    exact Real.cos_le_one _
  exact ⟨_, g, hadm, rfl⟩

lemma dInv_nonneg {S : Type*} (d : S → S → ℝ) (w : FinProb S) : 0 ≤ dInv d w := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨_, _, rfl⟩
  exact sq_nonneg _

end CoreProof

open scoped InnerProductSpace
open CoreProof

/-- **Lemma 6.30** (`lem:tcred`): tangent-cone reduction at a barycentre `b`. -/
theorem lem_tcred : stmt_lem_tcred := by
  intro X _ b T μ hb W Z hW w
  have hbal : IsBalanced T.dDir w := by
    intro ξ
    unfold balFn
    have htrunc : ∀ j : Fin μ.n,
        truncDist T.dDir ξ (T.dirOf (μ.pts j)) = T.dDir ξ (T.dirOf (μ.pts j)) := fun j =>
      min_eq_left (T.dDir_le_pi ξ (T.dirOf (μ.pts j)))
    have hrew : ∑ j : Fin w.n, w.wt j * Real.cos (truncDist T.dDir ξ (w.pts j)) =
        (∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b * Real.cos (T.dDir ξ (T.dirOf (μ.pts j)))) / W := by
      dsimp only [w]
      simp_rw [htrunc, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg (T.bary_first_var μ hb ξ) hW.le
  have hW2_le_Z : W ^ 2 ≤ Z := sum_wt_mul_sq_le μ.wt_nonneg μ.wt_sum
  have hZ_pos : 0 < Z := lt_of_lt_of_le (sq_pos_of_pos hW) hW2_le_Z
  have hWZ_pos : 0 < W ^ 2 / Z := div_pos (sq_pos_of_pos hW) hZ_pos
  have hWZ_le_one : W ^ 2 / Z ≤ 1 := (div_le_one hZ_pos).mpr hW2_le_Z
  have hle_dInv : (W ^ 2 / Z) * dInv T.dDir w ≤ dInv T.dDir w := by
    calc (W ^ 2 / Z) * dInv T.dDir w
        ≤ 1 * dInv T.dDir w := mul_le_mul_of_nonneg_right hWZ_le_one (dInv_nonneg T.dDir w)
      _ = dInv T.dDir w := one_mul _
  have hdelta_le : inDeltaMu μ b ≤ (W ^ 2 / Z) * dInv T.dDir w := by
    rw [← div_le_iff₀' hWZ_pos]
    refine le_csInf (dInv_set_nonempty T.dDir w) ?_
    rintro r ⟨g, hadm, rfl⟩
    rw [div_le_iff₀' hWZ_pos]
    let φ : Fin μ.n → EuclideanSpace ℝ (Fin μ.n) := fun j => dist (μ.pts j) b • g j
    have hcomp : IsINCompetitor μ b φ := by
      refine ⟨fun j => ?_, fun j k hj hk => ?_⟩
      · dsimp only [φ]
        rw [norm_smul, Real.norm_of_nonneg dist_nonneg, hadm.1 j, mul_one]
      · have hnorm : ∀ i, ‖φ i‖ = dist (μ.pts i) b := fun i => by
          dsimp only [φ]
          rw [norm_smul, Real.norm_of_nonneg dist_nonneg, hadm.1 i, mul_one]
        by_cases hj0 : dist (μ.pts j) b = 0
        · have hφj : φ j = 0 := by dsimp only [φ]; rw [hj0, zero_smul]
          refine le_of_eq ?_
          calc ‖φ j - φ k‖ = ‖φ k‖ := by rw [hφj, zero_sub, norm_neg]
            _ = dist (μ.pts k) b := hnorm k
            _ = dist (μ.pts j) (μ.pts k) := by rw [dist_eq_zero.mp hj0, dist_comm]
        by_cases hk0 : dist (μ.pts k) b = 0
        · have hφk : φ k = 0 := by dsimp only [φ]; rw [hk0, zero_smul]
          refine le_of_eq ?_
          calc ‖φ j - φ k‖ = ‖φ j‖ := by rw [hφk, sub_zero]
            _ = dist (μ.pts j) b := hnorm j
            _ = dist (μ.pts j) (μ.pts k) := by rw [dist_eq_zero.mp hk0]
        have hwj : 0 < w.wt j := div_pos (mul_pos hj (lt_of_le_of_ne dist_nonneg (Ne.symm hj0))) hW
        have hwk : 0 < w.wt k := div_pos (mul_pos hk (lt_of_le_of_ne dist_nonneg (Ne.symm hk0))) hW
        have hsq : ‖φ j - φ k‖ ^ 2 ≤ dist (μ.pts j) (μ.pts k) ^ 2 := by
          set tj := dist (μ.pts j) b
          set tk := dist (μ.pts k) b
          have hnormj : ‖φ j‖ = tj := by
            dsimp only [φ]
            rw [norm_smul, Real.norm_of_nonneg dist_nonneg, hadm.1 j, mul_one]
          have hnormk : ‖φ k‖ = tk := by
            dsimp only [φ]
            rw [norm_smul, Real.norm_of_nonneg dist_nonneg, hadm.1 k, mul_one]
          have hinner : ⟪φ j, φ k⟫_ℝ = tj * tk * ⟪g j, g k⟫_ℝ := by
            dsimp only [φ]
            rw [inner_smul_left, inner_smul_right]
            simp only [RCLike.conj_to_real, mul_assoc]
            rfl
          have hcos := hadm.2 j k hwj hwk
          have hexp : ‖φ j - φ k‖ ^ 2 ≤
              tj ^ 2 + tk ^ 2 -
                2 * tj * tk * Real.cos (truncDist T.dDir (T.dirOf (μ.pts j)) (T.dirOf (μ.pts k))) := by
            rw [norm_sub_sq_real, hnormj, hnormk, hinner]
            have htjtk : 0 ≤ 2 * tj * tk := by positivity
            nlinarith
          have hrad_nn : 0 ≤ tj ^ 2 + tk ^ 2 -
              2 * tj * tk * Real.cos (truncDist T.dDir (T.dirOf (μ.pts j)) (T.dirOf (μ.pts k))) :=
            le_trans (sq_nonneg _) hexp
          have hcone_sq :
              coneDist T.dDir (⟨tj, dist_nonneg⟩, T.dirOf (μ.pts j))
                (⟨tk, dist_nonneg⟩, T.dirOf (μ.pts k)) ^ 2 =
              tj ^ 2 + tk ^ 2 -
                2 * tj * tk * Real.cos (truncDist T.dDir (T.dirOf (μ.pts j)) (T.dirOf (μ.pts k))) :=
            Real.sq_sqrt hrad_nn
          have hcone := T.cone_comp (μ.pts j) (μ.pts k)
          have hcone_nn : 0 ≤ coneDist T.dDir (⟨tj, dist_nonneg⟩, T.dirOf (μ.pts j))
              (⟨tk, dist_nonneg⟩, T.dirOf (μ.pts k)) := Real.sqrt_nonneg _
          calc ‖φ j - φ k‖ ^ 2
              ≤ coneDist T.dDir (⟨tj, dist_nonneg⟩, T.dirOf (μ.pts j))
                  (⟨tk, dist_nonneg⟩, T.dirOf (μ.pts k)) ^ 2 := by rw [hcone_sq]; exact hexp
            _ ≤ dist (μ.pts j) (μ.pts k) ^ 2 := pow_le_pow_left₀ hcone_nn hcone 2
        nlinarith [norm_nonneg (φ j - φ k), dist_nonneg (x := μ.pts j) (y := μ.pts k)]
    have hsum : ∑ j : Fin μ.n, μ.wt j • φ j = W • ∑ j : Fin w.n, w.wt j • g j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [φ, w]
      rw [smul_smul, smul_smul, mul_div_cancel₀ _ hW.ne']
    have hval : ‖∑ j : Fin μ.n, μ.wt j • φ j‖ ^ 2 / Z =
        (W ^ 2 / Z) * ‖∑ j : Fin w.n, w.wt j • g j‖ ^ 2 := by
      rw [hsum, norm_smul, Real.norm_of_nonneg hW.le, mul_pow, div_mul_eq_mul_div]
    have hbdd : BddBelow {r : ℝ | ∃ ψ : Fin μ.n → EuclideanSpace ℝ (Fin μ.n),
        IsINCompetitor μ b ψ ∧ r = ‖∑ j : Fin μ.n, μ.wt j • ψ j‖ ^ 2 / Z} := by
      refine ⟨0, ?_⟩
      rintro x ⟨ψ, _, rfl⟩
      exact div_nonneg (sq_nonneg _) hZ_pos.le
    have hZ_ne : (∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2) ≠ 0 := hZ_pos.ne'
    simp only [inDeltaMu, hZ_ne, ↓reduceIte]
    rw [← hval]
    exact csInf_le hbdd ⟨φ, hcomp, rfl⟩
  exact ⟨hbal, hdelta_le, hle_dInv⟩

end P3Tripod
