import PaperIII.Proofs.Bplus.Assembly
import PaperIII.Proofs.Bplus.ThmFCore
import PaperIII.Proofs.Bplus.Completion
import PaperIII.Proofs.Bplus.Poincare
import PaperIII.Proofs.CAT0
/-!
# B+ phase 2: Theorem 5.13 (`thm:F`, extrapolation for every CAT(0) space)

Assembly of the analytic skeleton (`Bplus.thmF_core_i`, `thmF_core_ii`) with the CAT(0) library
of a prover (`Proofs/CAT0`):
* `log_centring`: for the barycentre `β` of `z` and `F = Log_β ∘ z`, `|F u| ≤ 𝔼_v d_T(F u, F v)`
  (first variation `CAT0.sum_dist_cos_le_zero` and the cone formula `CAT0.tanDist_Log_Log`;
  `d_T(Fu,Fv) ≥ |Fu| − |Fv| cos ∠`); this replaces "5.16 in `T_βX`" (audit §5.1);
* `thmF_hadamard_i`, `thmF_hadamard_ii`: Theorem 5.13 for Hadamard spaces (barycentre
  `Bplus.exists_isMin_sqSum`, 5.16 in `X` = `lem_centring`, `Log` 1-Lipschitz
  `CAT0.tanDist_Log_le`, 5.15 `CAT0.gammaArcP_tanDist_le`, darts of a regular graph);
* `thm_F : stmt_thm_F`: pass to the completion (`CAT0.completion_isHadamard`,
  `Bplus.gammaArcP_le_completion`, `Bplus.gammaArcP_completion_le`).
-/

namespace PaperIII

universe u

namespace Bplus

open Filter Topology

section LogCentring

variable {X : Type*} [MetricSpace X]

/-- `|F u| ≤ 𝔼_v d_T(F u, F v)` for `F = Log_β ∘ z`, `β` the barycentre of `z`. -/
theorem log_centring (hX : IsCAT0 X) {V : Type*} [Fintype V] [Nonempty V] (z : V → X) {β : X}
    (hβ : IsBarycentre z β) (ξ₀ : DirSpace β) (u : V) :
    ((CAT0.Log hX ξ₀ (z u)).1 : ℝ) ≤
      avg (fun v => tanDist β (CAT0.Log hX ξ₀ (z u)) (CAT0.Log hX ξ₀ (z v))) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [CAT0.Log_fst]
  by_cases hu : z u = β
  · rw [hu, dist_self]
    exact Fourier.avg_nonneg fun v => coneDistFn_nonneg _ _ _
  have key : ∀ v, dist β (z u) - dist β (z v) * Real.cos (alexAngle β (z u) (z v)) ≤
      tanDist β (CAT0.Log hX ξ₀ (z u)) (CAT0.Log hX ξ₀ (z v)) := by
    intro v
    by_cases hv : z v = β
    · have hL : CAT0.Log hX ξ₀ (z v) = (0, ξ₀) := by
        simp [CAT0.Log, hv]
      rw [hL, CAT0.tanDist_apex_right, CAT0.Log_fst, hv, dist_self, zero_mul, sub_zero]
    · rw [CAT0.tanDist_Log_Log hX ξ₀ hu hv]
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      have hc := Real.cos_sq_le_one (alexAngle β (z u) (z v))
      nlinarith [mul_nonneg (sq_nonneg (dist β (z v))) (sub_nonneg.2 hc)]
  have hfv := CAT0.sum_dist_cos_le_zero hX hβ hu
  rw [Fourier.avg_eq_sum, le_div_iff₀ hN]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  linarith

end LogCentring

section Graphs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_eq_of_ncard {k : ℕ} (hk : ∀ v, (G.neighborSet v).ncard = k) (v : V) :
    G.degree v = k := by
  rw [← hk v, ← G.card_neighborSet_eq_degree, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

theorem eq_of_degree_zero (hconn : G.Connected) (h0 : ∀ v, G.degree v = 0) (u v : V) :
    u = v := by
  obtain ⟨w⟩ := hconn.preconnected u v
  cases w with
  | nil => rfl
  | cons h _ =>
    have := (G.degree_pos_iff_exists_adj u).mpr ⟨_, h⟩
    rw [h0] at this
    exact absurd this (lt_irrefl 0)

theorem nonempty_dart_of_degree_pos [Nonempty V] {k : ℕ} (hk : 0 < k)
    (hdeg : ∀ v, G.degree v = k) : Nonempty G.Dart := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hdeg]; exact hk)
  exact ⟨⟨(v, w), hw⟩⟩

/-- With a subsingleton vertex set, the pair energy vanishes. -/
theorem avg_pair_eq_zero_of_subsingleton {X : Type*} [MetricSpace X] (hsub : ∀ u v : V, u = v)
    (f : V → X) {p : ℝ} (hp : 0 < p) :
    avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) = 0 := by
  rw [Fourier.avg_eq_sum]
  have : ∀ uv : V × V, dist (f uv.1) (f uv.2) ^ p = 0 := fun uv => by
    rw [hsub uv.1 uv.2, dist_self, Real.zero_rpow hp.ne']
  simp [this]

end Graphs

section Hadamard

variable {Y : Type*} [MetricSpace Y]

/-- The arc average of a nonnegative quantity is nonnegative (arc energy form). -/
theorem avg_arc_dist_rpow_nonneg {V ι : Type*} (arc : ι → V × V) (f : V → Y) (p : ℝ) :
    0 ≤ avg (fun e => dist (f (arc e).1) (f (arc e).2) ^ p) :=
  Fourier.avg_nonneg fun _ => Real.rpow_nonneg dist_nonneg _

/-- **Theorem 5.13(i) for Hadamard spaces.** -/
theorem thmF_hadamard_i (hY : IsHadamard Y) {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : IsFinConnRegular G) {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : 1 ≤ p) :
    gammaArcP p (graphArc G) (fun x y : Y => dist x y) ≤
      (ENNReal.ofReal (2 ^ (p + 1) * 5 ^ (p / 2) * (p / q) ^ q) *
        gammaArcP q (graphArc G) (fun x y : Y => dist x y)) ^ (p / q) := by
  classical
  cases nonempty_fintype V
  have hp0 : 0 < p := by linarith
  have hpq_pos : 0 < p / q := div_pos hp0 hq
  have hc1 : (1 : ℝ) ≤ 2 ^ (p + 1) * 5 ^ (p / 2) * (p / q) ^ q := by
    have h1 : (1 : ℝ) ≤ 2 ^ (p + 1) := Real.one_le_rpow (by norm_num) (by linarith)
    have h2 : (1 : ℝ) ≤ 5 ^ (p / 2) := Real.one_le_rpow (by norm_num) (by positivity)
    have h3 : (1 : ℝ) ≤ (p / q) ^ q :=
      Real.one_le_rpow (by rw [le_div_iff₀ hq]; linarith) hq.le
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hc0 : (0 : ℝ) < 2 ^ (p + 1) * 5 ^ (p / 2) * (p / q) ^ q := by linarith
  rcases hqp.lt_or_eq with hlt | heq
  swap
  · subst heq
    rw [div_self hq.ne'] at hc1 ⊢
    rw [ENNReal.rpow_one]
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc1
  by_cases htop : gammaArcP q (graphArc G) (fun x y : Y => dist x y) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0).ne', ENNReal.top_rpow_of_pos hpq_pos]
    exact le_top
  have hΓ0 : 0 ≤ (gammaArcP q (graphArc G) (fun x y : Y => dist x y)).toReal :=
    ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hc0.le,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc0.le hΓ0) hpq_pos.le]
  apply gammaArcP_le_of_forall _ _ _ (Real.rpow_nonneg (mul_nonneg hc0.le hΓ0) _)
  intro f
  obtain ⟨k, hk⟩ := hG.2
  have hdeg := degree_eq_of_ncard G hk
  have hVne : Nonempty V := hG.1.nonempty
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [avg_pair_eq_zero_of_subsingleton
      (eq_of_degree_zero G hG.1 fun v => (hdeg v).trans hk0) f hp0]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hc0.le hΓ0) _) (avg_arc_dist_rpow_nonneg _ f p)
  have hdart := nonempty_dart_of_degree_pos G hkpos hdeg
  obtain ⟨β, hβ⟩ := exists_isMin_sqSum hY f
  have hβ' : IsBarycentre f β := (isBarycentre_iff f β).2 hβ
  by_cases hconst : ∀ v, f v = β
  · have e : avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) = 0 := by
      rw [Fourier.avg_eq_sum]
      have : ∀ uv : V × V, dist (f uv.1) (f uv.2) ^ p = 0 := fun uv => by
        rw [hconst, hconst, dist_self, Real.zero_rpow hp0.ne']
      simp [this]
    rw [e]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hc0.le hΓ0) _) (avg_arc_dist_rpow_nonneg _ f p)
  push Not at hconst
  obtain ⟨v₀, hv₀⟩ := hconst
  have h515 := CAT0.gammaArcP_tanDist_le hY.2 β hq (graphArc G)
  have hfin' : gammaArcP q (graphArc G) (tanDist β) ≠ ⊤ := ne_top_of_le_ne_top htop h515
  have hΓ'Γ : (gammaArcP q (graphArc G) (tanDist β)).toReal ≤
      (gammaArcP q (graphArc G) (fun x y : Y => dist x y)).toReal :=
    ENNReal.toReal_mono htop h515
  have hmain := thmF_core_i (graphArc G) (dirDist β) f β
    (fun v => CAT0.Log hY.2 (CAT0.dirConst hY.2 ⟨f v₀, hv₀⟩) (f v))
    (fun h => avg_dart_fst G hkpos hdeg h) (fun h => avg_dart_snd G hkpos hdeg h) hq hlt hp
    ENNReal.toReal_nonneg (fun v => CAT0.Log_fst hY.2 _ (f v))
    (lem_centring Y hY V f β hβ' p hp) (fun u => log_centring hY.2 f hβ' _ u)
    (fun u v => CAT0.tanDist_Log_le hY.2 _ (f u) (f v))
    (fun g => pairP_le_of_gammaArcP (graphArc G) (tanDist β) q
      (fun _ _ => coneDistFn_nonneg _ _ _) hfin' g)
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (avg_arc_dist_rpow_nonneg _ f p))
  exact Real.rpow_le_rpow (mul_nonneg hc0.le ENNReal.toReal_nonneg)
    (mul_le_mul_of_nonneg_left hΓ'Γ hc0.le) hpq_pos.le

/-- **Theorem 5.13(ii) for Hadamard spaces.** -/
theorem thmF_hadamard_ii (hY : IsHadamard Y) {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : IsFinConnRegular G) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    gammaArcP p (graphArc G) (fun x y : Y => dist x y) ≤
      ENNReal.ofReal (5 ^ (q / 2) * 2 ^ q * (q / p) ^ q * 2 ^ (q / p - 1)) *
        gammaArcP q (graphArc G) (fun x y : Y => dist x y) := by
  classical
  cases nonempty_fintype V
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hc1 : (1 : ℝ) ≤ 5 ^ (q / 2) * 2 ^ q * (q / p) ^ q * 2 ^ (q / p - 1) := by
    have h1 : (1 : ℝ) ≤ 5 ^ (q / 2) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (1 : ℝ) ≤ 2 ^ q := Real.one_le_rpow (by norm_num) hq0.le
    have h3 : (1 : ℝ) ≤ (q / p) ^ q :=
      Real.one_le_rpow (by rw [le_div_iff₀ hp0]; linarith) hq0.le
    have h4 : (1 : ℝ) ≤ 2 ^ (q / p - 1) :=
      Real.one_le_rpow (by norm_num) (by rw [sub_nonneg, le_div_iff₀ hp0]; linarith)
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hc0 : (0 : ℝ) < 5 ^ (q / 2) * 2 ^ q * (q / p) ^ q * 2 ^ (q / p - 1) := by linarith
  rcases hpq.lt_or_eq with hlt | heq
  swap
  · subst heq
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc1
  by_cases htop : gammaArcP q (graphArc G) (fun x y : Y => dist x y) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0).ne']
    exact le_top
  have hΓ0 : 0 ≤ (gammaArcP q (graphArc G) (fun x y : Y => dist x y)).toReal :=
    ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hc0.le]
  apply gammaArcP_le_of_forall _ _ _ (mul_nonneg hc0.le hΓ0)
  intro f
  have hVne : Nonempty V := hG.1.nonempty
  obtain ⟨β, hβ⟩ := exists_isMin_sqSum hY f
  have hβ' : IsBarycentre f β := (isBarycentre_iff f β).2 hβ
  by_cases hconst : ∀ v, f v = β
  · have e : avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) = 0 := by
      rw [Fourier.avg_eq_sum]
      have : ∀ uv : V × V, dist (f uv.1) (f uv.2) ^ p = 0 := fun uv => by
        rw [hconst, hconst, dist_self, Real.zero_rpow hp0.ne']
      simp [this]
    rw [e]
    exact mul_nonneg (mul_nonneg hc0.le hΓ0) (avg_arc_dist_rpow_nonneg _ f p)
  push Not at hconst
  obtain ⟨v₀, hv₀⟩ := hconst
  have h515 := CAT0.gammaArcP_tanDist_le hY.2 β hq0 (graphArc G)
  have hfin' : gammaArcP q (graphArc G) (tanDist β) ≠ ⊤ := ne_top_of_le_ne_top htop h515
  have hΓ'Γ : (gammaArcP q (graphArc G) (tanDist β)).toReal ≤
      (gammaArcP q (graphArc G) (fun x y : Y => dist x y)).toReal :=
    ENNReal.toReal_mono htop h515
  have hmain := thmF_core_ii (graphArc G) (dirDist β) f β
    (fun v => CAT0.Log hY.2 (CAT0.dirConst hY.2 ⟨f v₀, hv₀⟩) (f v)) hp hlt
    ENNReal.toReal_nonneg (fun v => CAT0.Log_fst hY.2 _ (f v))
    (lem_centring Y hY V f β hβ' p hp) (fun u => log_centring hY.2 f hβ' _ u)
    (fun u v => CAT0.tanDist_Log_le hY.2 _ (f u) (f v))
    (fun g => pairP_le_of_gammaArcP (graphArc G) (tanDist β) q
      (fun _ _ => coneDistFn_nonneg _ _ _) hfin' g)
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (avg_arc_dist_rpow_nonneg _ f p))
  exact mul_le_mul_of_nonneg_left hΓ'Γ hc0.le

end Hadamard

end Bplus

/-- **Theorem 5.13** (`thm:F`). -/
theorem thm_F : stmt_thm_F.{u} := by
  intro X _ hX V _ G hG
  classical
  cases nonempty_fintype V
  have hXh := CAT0.completion_isHadamard hX
  have hγ : ∀ r : ℝ, 0 < r → gammaArcP r (graphArc G) (fun x y : X => dist x y) =
      gammaArcP r (graphArc G) (fun x y : UniformSpace.Completion X => dist x y) :=
    fun r hr => le_antisymm (Bplus.gammaArcP_le_completion (graphArc G) r)
      (Bplus.gammaArcP_completion_le (graphArc G) hr)
  refine ⟨fun p q hq hqp hp => ?_, fun p q hp hpq => ?_⟩
  · rw [hγ p (by linarith), hγ q hq]
    exact Bplus.thmF_hadamard_i hXh G hG hq hqp hp
  · rw [hγ p (by linarith), hγ q (by linarith)]
    exact Bplus.thmF_hadamard_ii hXh G hG hp hpq

end PaperIII
