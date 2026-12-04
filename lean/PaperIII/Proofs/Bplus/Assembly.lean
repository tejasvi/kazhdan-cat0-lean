import PaperIII.Proofs.Bplus.BridgeB
import PaperIII.Proofs.Bplus.ConeIneq
import PaperIII.Proofs.Codes.ThmD
import PaperIII.Statements.SecBplus
/-!
# B+ phase 2 assemblies (a prover): `stmt_bary`, Lemma 5.16, Lemma 5.14, Theorem 6.16(b)

* `bary : stmt_bary` — existence, uniqueness, variance inequality and the `W₁` consequence
  (`Bplus.exists_isMin_sqSum`, `isMin_sqSum_unique`, `variance_sqSum`, `card_mul_dist_le_sum`);
* `lem_centring : stmt_lem_centring` — the `W₁` consequence at `y = z_u`, Jensen, average over `u`;
* `lem_cones : stmt_lem_cones` — `Bplus.cone_pow_le_of_le_one`, `cone_pow_le_of_one_le`;
* `thm_bridge_b_rel : stmt_thm_bridge_b_rel` — `Bplus.bridge_b_core` with the metric of `H_VB`.
-/

namespace PaperIII


open Bplus

/-- `IsBarycentre` in terms of `sqSum`. -/
lemma Bplus.isBarycentre_iff {X : Type*} [MetricSpace X] {V : Type*} [Fintype V] [Nonempty V]
    (z : V → X) (β : X) : IsBarycentre z β ↔ ∀ y, sqSum z β ≤ sqSum z y := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold IsBarycentre sqSum
  simp only [Fourier.avg_eq_sum]
  exact forall_congr' fun y => div_le_div_iff_of_pos_right hN

theorem bary : stmt_bary := by
  intro X _ hX V _ _ z
  cases nonempty_fintype V
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, fun β hβ y => ?_⟩
  · obtain ⟨β, hβ⟩ := exists_isMin_sqSum hX z
    refine ⟨β, (Bplus.isBarycentre_iff z β).2 hβ, fun β' hβ' => ?_⟩
    exact isMin_sqSum_unique hX.2 z ((Bplus.isBarycentre_iff z β').1 hβ') hβ
  · rw [Bplus.isBarycentre_iff] at hβ
    have hv := variance_sqSum hX.2 z hβ y
    have hl := card_mul_dist_le_sum hX.2 z hβ y
    unfold sqSum at hv
    refine ⟨?_, ?_⟩
    · rw [Fourier.avg_eq_sum, Fourier.avg_eq_sum, ← sub_nonneg]
      have e : (∑ v, dist y (z v) ^ 2) / Fintype.card V -
          (dist y β ^ 2 + (∑ v, dist β (z v) ^ 2) / Fintype.card V) =
          ((∑ v, dist y (z v) ^ 2) - ((∑ v, dist β (z v) ^ 2) +
            Fintype.card V * dist y β ^ 2)) / Fintype.card V := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (by linarith) hN.le
    · rw [Fourier.avg_eq_sum, le_div_iff₀ hN]
      linarith

theorem lem_centring : stmt_lem_centring := by
  intro Z _ hZ V _ _ z β hβ p hp
  cases nonempty_fintype V
  rw [Bplus.isBarycentre_iff] at hβ
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hu : ∀ u, dist (z u) β ^ p ≤ avg (fun v => dist (z u) (z v) ^ p) := by
    intro u
    have hl := card_mul_dist_le_sum hZ.2 z hβ (z u)
    have h1 : dist (z u) β ≤ avg (fun v => dist (z u) (z v)) := by
      rw [Fourier.avg_eq_sum, le_div_iff₀ hN]
      linarith
    have h2 := ThmD.avg_le_avg_rpow (x := fun v => dist (z u) (z v)) (fun v => dist_nonneg) hp
    have h3 := Real.rpow_le_rpow dist_nonneg (h1.trans h2) (by linarith : (0 : ℝ) ≤ p)
    rwa [← Real.rpow_mul (Fourier.avg_nonneg fun v => Real.rpow_nonneg dist_nonneg _), one_div,
      inv_mul_cancel₀ (by linarith), Real.rpow_one] at h3
  have hprod : avg (fun uv : V × V => dist (z uv.1) (z uv.2) ^ p) =
      avg (fun u => avg (fun v => dist (z u) (z v) ^ p)) := by
    simp only [Fourier.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
      ← Finset.sum_div]
    rw [div_div]
  rw [hprod]
  exact ThmD.avg_mono hu

theorem lem_cones : stmt_lem_cones := by
  intro Y dY y y'
  have hc1 : Real.cos (min (dY y.2 y'.2) Real.pi) ≤ 1 := Real.cos_le_one _
  have hc2 : -1 ≤ Real.cos (min (dY y.2 y'.2) Real.pi) := Real.neg_one_le_cos _
  have hr : (0 : ℝ) ≤ y.1 := y.1.2
  have hs : (0 : ℝ) ≤ y'.1 := y'.1.2
  have hA0 : 0 ≤ (y.1 : ℝ) ^ 2 + (y'.1 : ℝ) ^ 2 -
      2 * y.1 * y'.1 * Real.cos (min (dY y.2 y'.2) Real.pi) := by
    nlinarith [sq_nonneg ((y.1 : ℝ) - y'.1), mul_nonneg hr hs]
  refine ⟨fun a ha0 ha1 => ⟨?_, ?_⟩, fun β hβ => ?_⟩
  · simp only [coneDistFn, conePow, NNReal.coe_rpow]
    have h := cone_pow_le_of_le_one hr hs hc1 hc2 ha0 ha1
    have hsq : Real.sqrt (((y.1 : ℝ) ^ 2 + (y'.1 : ℝ) ^ 2 -
        2 * y.1 * y'.1 * Real.cos (min (dY y.2 y'.2) Real.pi)) ^ a) =
        Real.sqrt ((y.1 : ℝ) ^ 2 + (y'.1 : ℝ) ^ 2 -
          2 * y.1 * y'.1 * Real.cos (min (dY y.2 y'.2) Real.pi)) ^ a := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA0, ← Real.rpow_mul hA0,
        mul_comm a (1 / 2)]
    rw [← hsq, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    apply Real.sqrt_le_sqrt
    have : (4 : ℝ) ^ (1 - a) ≤ 4 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at this
    linarith
  · simp only [coneDistFn, conePow, NNReal.coe_rpow]
    have h := cone_pow_le_of_one_le hr hs hc1 hβ
    have hM : 0 ≤ β * (max (y.1 : ℝ) (y'.1 : ℝ)) ^ (β - 1) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_of_le_left hr) _)
    rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h

theorem thm_bridge_b_rel : stmt_thm_bridge_b_rel := by
  intro hVB k _ Q _ _ I _ _ s _ hgen V _ _ _ ρ hM hirr W ε hW1 hW2 hdel
  obtain ⟨m, hm, hHad, -⟩ := hVB k V hM
  exact bridge_b_core m hm hHad s hgen ρ hirr W ε hW1 hW2 hdel

end PaperIII
