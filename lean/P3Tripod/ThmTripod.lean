import P3Tripod.Spec

/-!
# Theorem 6.29 (`P3Tripod.thm_tripodfree_of`)

This file proves `P3Tripod.thm_tripodfree_of` (Paper III §6.9, Theorem 6.29 (a) and (b), relative to the premises on
spaces of directions listed in `stmt_thm_tripodfree`): `δ(X) ≤ cos⁴(ε / 2)` in part (a) and `δ(X) ≤ (1 - η / 4)²`
in part (b), via an isometric extension of the space of directions, together with the resulting Poincaré bounds,
from `stmt_IN_delta`, `stmt_lem_tcred`, `stmt_lem_polar`, and `stmt_lem_MS`.
-/

namespace P3Tripod
namespace CoreProof

universe u

open Filter Topology
open scoped ENNReal

lemma inDeltaMu_eq_zero_of_W_eq_zero {X : Type*} [MetricSpace X] (μ : FinProb X) (b : X)
    (hW0 : ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b = 0) :
    inDeltaMu μ b = 0 := by
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin μ.n)), 0 ≤ μ.wt j * dist (μ.pts j) b := fun j _ =>
    mul_nonneg (μ.wt_nonneg j) dist_nonneg
  have hterm : ∀ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2 = 0 := by
    intro j
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hW0 j (Finset.mem_univ j)
    calc μ.wt j * dist (μ.pts j) b ^ 2
        = (μ.wt j * dist (μ.pts j) b) * dist (μ.pts j) b := by ring
      _ = 0 := by rw [hj0, zero_mul]
  have hZ0 : ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ => hterm j
  unfold inDeltaMu
  simp only [hZ0, ↓reduceIte]

lemma betaVal_nonneg_of_isBalanced {S : Type*} {d : S → S → ℝ} {w : FinProb S}
    (v : S) (hbal : IsBalanced d w) : 0 ≤ betaVal d w := by
  unfold betaVal
  have hle : sSup (Set.range (balFn d w)) ≤ 0 := by
    refine csSup_le ⟨balFn d w v, v, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hbal x
  linarith

lemma dInv_eq_of_isom {S₁ S₂ : Type*} (d₁ : S₁ → S₁ → ℝ) (d₂ : S₂ → S₂ → ℝ)
    (ι : S₁ → S₂) (hisom : ∀ x y, d₂ (ι x) (ι y) = d₁ x y) (w : FinProb S₁) :
    let w' : FinProb S₂ := ⟨w.n, fun j => ι (w.pts j), w.wt, w.wt_nonneg, w.wt_sum⟩
    dInv d₁ w = dInv d₂ w' := by
  intro w'
  unfold dInv
  congr 1
  ext r
  constructor
  · rintro ⟨g, ⟨hnorm, hcos⟩, rfl⟩
    refine ⟨g, ⟨hnorm, fun j k => ?_⟩, rfl⟩
    have htr : truncDist d₂ (w'.pts j) (w'.pts k) = truncDist d₁ (w.pts j) (w.pts k) := by
      unfold truncDist; exact congrArg (min · Real.pi) (hisom (w.pts j) (w.pts k))
    rw [htr]
    exact hcos j k
  · rintro ⟨g, ⟨hnorm, hcos⟩, rfl⟩
    refine ⟨g, ⟨hnorm, fun j k => ?_⟩, rfl⟩
    have htr : truncDist d₂ (w'.pts j) (w'.pts k) = truncDist d₁ (w.pts j) (w.pts k) := by
      unfold truncDist; exact congrArg (min · Real.pi) (hisom (w.pts j) (w.pts k))
    rw [← htr]
    exact hcos j k

lemma sSup_range_balFn_eq_of_max {S : Type*} (d : S → S → ℝ) (w : FinProb S) (v : S)
    (hmax : ∀ x : S, balFn d w x ≤ balFn d w v) :
    sSup (Set.range (balFn d w)) = balFn d w v := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨balFn d w v, v, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hmax x
  · refine le_csSup ?_ ⟨v, rfl⟩
    exact ⟨balFn d w v, by rintro _ ⟨x, rfl⟩; exact hmax x⟩

lemma poincare_of_inDelta_le (hIN : stmt_IN_delta.{u})
    {X : Type u} [MetricSpace X] (hHad : IsHadamard X) {B : ℝ}
    (hδB : inDelta X ≤ B) (hBlt : B < 1)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsFinConnRegular G) :
    gammaGraph G (fun x y : X => dist x y) ≤ ENNReal.ofReal (2 / (1 - B)) * gammaH G := by
  have hδlt : inDelta X < 1 := lt_of_le_of_lt hδB hBlt
  have h1 : gammaGraph G (fun x y : X => dist x y) ≤
      ENNReal.ofReal (2 / (1 - inDelta X)) * gammaH G := hIN X hHad hδlt V G hG
  have hle_const : 2 / (1 - inDelta X) ≤ 2 / (1 - B) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hBlt) (by linarith)
  exact h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle_const) (gammaH G))

end CoreProof

universe u

open Filter Topology
open scoped ENNReal
open CoreProof

/-- **Theorem 6.29** (`thm:tripodfree`, (a) and (b)), relative to the premises on spaces of directions listed in
`stmt_thm_tripodfree`: `δ(X) ≤ cos⁴(ε/2)`, resp. `(1 - η/4)²`, and the Poincaré bounds. -/
theorem thm_tripodfree_of
    (hIN : stmt_IN_delta.{u})
    (hTC : stmt_lem_tcred.{u})
    (hPol : stmt_lem_polar.{u})
    (hMS : stmt_lem_MS.{u}) :
    stmt_thm_tripodfree.{u} := by
  constructor
  · -- Part (a)
    intro X _ ε hHad hε_pos hε_lt hT
    have hcos_pos : 0 < Real.cos (ε / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcos_lt_one : Real.cos (ε / 2) < 1 := by
      have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith : (0 : ℝ) < ε / 2)
      rwa [Real.cos_zero] at h
    have hcos4_lt_one : Real.cos (ε / 2) ^ 4 < 1 := by
      have h1 : Real.cos (ε / 2) ^ 2 < 1 := by nlinarith
      nlinarith
    have hδ_le : inDelta X ≤ Real.cos (ε / 2) ^ 4 := by
      unfold inDelta
      refine Real.sSup_le ?_ (by positivity)
      rintro r ⟨μ, b, hb, rfl⟩
      set W := ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun j _ => mul_nonneg (μ.wt_nonneg j) dist_nonneg
      by_cases hW0 : W = 0
      · rw [inDeltaMu_eq_zero_of_W_eq_zero μ b hW0]
        positivity
      · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        obtain ⟨T, hTxx, hTsym, hTtri, hTHeps, hTpol⟩ := hT b
        obtain ⟨hw_bal, hδ_le1, hle_dInv⟩ := hTC X b T μ hb hW_pos
        set w : FinProb T.Dir :=
          { n := μ.n
            pts := fun j => T.dirOf (μ.pts j)
            wt := fun j => μ.wt j * dist (μ.pts j) b / W
            wt_nonneg := fun j => div_nonneg (mul_nonneg (μ.wt_nonneg j) dist_nonneg) hW_pos.le
            wt_sum := by rw [← Finset.sum_div]; exact div_self hW_pos.ne' }
        obtain ⟨v, P, hmax, htriv⟩ := hTpol w hw_bal
        have hdInv_le : dInv T.dDir w ≤ betaVal T.dDir w ^ 2 :=
          (hPol T.Dir T.dDir hTxx T.dDir_nonneg hTsym hTtri w v P hw_bal hmax).2 (Or.inr htriv)
        have hbeta_le : betaVal T.dDir w ≤ Real.cos (ε / 2) ^ 2 :=
          hMS T.Dir T.dDir ε hTxx T.dDir_nonneg hTsym hε_pos hε_lt hTHeps w hw_bal
        have hbeta_nn : 0 ≤ betaVal T.dDir w := betaVal_nonneg_of_isBalanced v hw_bal
        have hbeta_sq : betaVal T.dDir w ^ 2 ≤ Real.cos (ε / 2) ^ 4 := by
          have := pow_le_pow_left₀ hbeta_nn hbeta_le 2
          calc betaVal T.dDir w ^ 2 ≤ (Real.cos (ε / 2) ^ 2) ^ 2 := this
            _ = Real.cos (ε / 2) ^ 4 := by ring
        exact hδ_le1.trans (hle_dInv.trans (hdInv_le.trans hbeta_sq))
    exact ⟨hδ_le, fun V _ G _ hG => poincare_of_inDelta_le hIN hHad hδ_le hcos4_lt_one V G hG⟩
  · -- Part (b): via an isometric extension
    intro X _ η hHad hη_pos hη_le hT
    have hbase_nn : 0 ≤ 1 - η / 4 := by linarith
    have hbase_lt : 1 - η / 4 < 1 := by linarith
    have hsq_lt_one : (1 - η / 4) ^ 2 < 1 := by nlinarith
    have hδ_le : inDelta X ≤ (1 - η / 4) ^ 2 := by
      unfold inDelta
      refine Real.sSup_le ?_ (sq_nonneg _)
      rintro r ⟨μ, b, hb, rfl⟩
      set W := ∑ j : Fin μ.n, μ.wt j * dist (μ.pts j) b
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun j _ => mul_nonneg (μ.wt_nonneg j) dist_nonneg
      by_cases hW0 : W = 0
      · rw [inDeltaMu_eq_zero_of_W_eq_zero μ b hW0]
        exact sq_nonneg _
      · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        obtain ⟨T, hTxx, hTsym, hTtri, hTHeps, hTultra⟩ := hT b
        obtain ⟨hw_bal, hδ_le1, hle_dInv⟩ := hTC X b T μ hb hW_pos
        set w : FinProb T.Dir :=
          { n := μ.n
            pts := fun j => T.dirOf (μ.pts j)
            wt := fun j => μ.wt j * dist (μ.pts j) b / W
            wt_nonneg := fun j => div_nonneg (mul_nonneg (μ.wt_nonneg j) dist_nonneg) hW_pos.le
            wt_sum := by rw [← Finset.sum_div]; exact div_self hW_pos.ne' }
        have hstep : ∀ δ : ℝ, 0 < δ → δ < η / 4 → inDeltaMu μ b ≤ (1 - η / 4 + δ) ^ 2 := by
          intro δ hδ_pos hδ_lt
          have ht_pos : 0 < 1 - η / 4 + δ := by linarith
          have ht_lt : 1 - η / 4 + δ < 1 := by linarith
          set c : ℝ := Real.sqrt (1 - η / 4 + δ)
          have hc_pos : 0 < c := Real.sqrt_pos.mpr ht_pos
          have hc_sq : c ^ 2 = 1 - η / 4 + δ := Real.sq_sqrt ht_pos.le
          have hc_lt_one : c < 1 := by nlinarith
          set ε : ℝ := 2 * Real.arccos c
          have harc_pos : 0 < Real.arccos c := by
            have := Real.strictAntiOn_arccos ⟨by linarith, hc_lt_one.le⟩ ⟨by norm_num, le_rfl⟩
              hc_lt_one
            rwa [Real.arccos_one] at this
          have harc_lt : Real.arccos c < Real.pi / 2 := by
            have := Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, hc_lt_one.le⟩
              hc_pos
            rwa [Real.arccos_zero] at this
          have hε_pos : 0 < ε := by linarith
          have hε_lt : ε < Real.pi := by linarith
          have hcos_half : Real.cos (ε / 2) = c := by
            have hhalf : ε / 2 = Real.arccos c := by dsimp only [ε]; ring
            rw [hhalf, Real.cos_arccos (by linarith) hc_lt_one.le]
          have hcos_sq : Real.cos (ε / 2) ^ 2 = 1 - η / 4 + δ := by rw [hcos_half, hc_sq]
          have hcos_gt : 1 - η / 4 < Real.cos (ε / 2) ^ 2 := by linarith
          have hHeps := hTHeps ε hε_pos hε_lt hcos_gt
          obtain ⟨Sw, dW, ι, hdWxx, hdW0, hdWsym, hdWtri, hisom, hw'_bal, v, P, hmax, hbal_eq,
            htriv⟩ := hTultra w hw_bal ε hε_pos hε_lt hcos_gt
          set w' : FinProb Sw := ⟨w.n, fun j => ι (w.pts j), w.wt, w.wt_nonneg, w.wt_sum⟩
          have hdInv_eq : dInv T.dDir w = dInv dW w' := dInv_eq_of_isom T.dDir dW ι hisom w
          have hdInv_le : dInv dW w' ≤ betaVal dW w' ^ 2 :=
            (hPol Sw dW hdWxx hdW0 hdWsym hdWtri w' v P hw'_bal hmax).2 (Or.inr htriv)
          have hbeta_eq : betaVal dW w' = betaVal T.dDir w := by
            unfold betaVal
            rw [sSup_range_balFn_eq_of_max dW w' v hmax, hbal_eq]
          have hbeta_le : betaVal T.dDir w ≤ 1 - η / 4 + δ := by
            rw [← hcos_sq]
            exact hMS T.Dir T.dDir ε hTxx T.dDir_nonneg hTsym hε_pos hε_lt hHeps w hw_bal
          have hbeta_nn : 0 ≤ betaVal T.dDir w := by
            rw [← hbeta_eq]
            exact betaVal_nonneg_of_isBalanced v hw'_bal
          have hbeta_sq : betaVal T.dDir w ^ 2 ≤ (1 - η / 4 + δ) ^ 2 :=
            pow_le_pow_left₀ hbeta_nn hbeta_le 2
          calc inDeltaMu μ b
              ≤ dInv T.dDir w := hδ_le1.trans hle_dInv
            _ = dInv dW w' := hdInv_eq
            _ ≤ betaVal dW w' ^ 2 := hdInv_le
            _ = betaVal T.dDir w ^ 2 := by rw [hbeta_eq]
            _ ≤ (1 - η / 4 + δ) ^ 2 := hbeta_sq
        let seq : ℕ → ℝ := fun k => (η / 4) / ((k + 2 : ℕ) : ℝ)
        have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k => by dsimp only [seq]; positivity
        have hseq_lt : ∀ k : ℕ, seq k < η / 4 := fun k => by
          dsimp only [seq]
          have h2 : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
          exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
        have hseq_tend : Tendsto seq atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt ((η / 4) / ε)
          refine ⟨N, fun k hk => ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_pos k)]
          have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have hk_gt : (η / 4) / ε < ((k + 2 : ℕ) : ℝ) :=
            lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k + 2))
          dsimp only [seq]
          rw [div_lt_iff₀ hk_pos]
          have := (div_lt_iff₀ hε).mp hk_gt
          linarith
        have hcont : ContinuousAt (fun x : ℝ => (1 - η / 4 + x) ^ 2) 0 :=
          ((continuousAt_const.add continuousAt_id).pow 2)
        have htend : Tendsto (fun k : ℕ => (1 - η / 4 + seq k) ^ 2) atTop (nhds ((1 - η / 4) ^ 2)) := by
          simpa [Function.comp_def] using hcont.tendsto.comp hseq_tend
        exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k =>
          hstep (seq k) (hseq_pos k) (hseq_lt k))
    exact ⟨hδ_le, fun V _ G _ hG => poincare_of_inDelta_le hIN hHad hδ_le hsq_lt_one V G hG⟩

end P3Tripod
