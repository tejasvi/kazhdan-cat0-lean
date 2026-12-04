import PaperIII.Proofs.CAT0.BaryFV
import PaperIII.Proofs.CAT0.TangentCone
import PaperIII.Proofs.Bplus.Bary
import PaperIII.Proofs.Bplus.Poincare
/-!
# B+ assembly 6: Lemma 2.2 (`lem:IN`, Izeki–Nayatani principle) for arc families

For `f : V → X`, `β` the barycentre of `f`, `F = Log_β ∘ f` and `g = ι_β ∘ F` (main.tex
l.253–258):
* `𝔼_{u,v} d_T(Fu,Fv)² ≥ 2 𝔼_v |Fv|²` by the first variation at the barycentre
  (`sum_dist_cos_le_zero`) and the cone formula (`tanDist_Log_sq`), not via a metric on `T_βX`;
* `𝔼_{u,v} |gu − gv|² ≥ K⁻² 𝔼_{u,v} d_T(Fu,Fv)²`;
* `𝔼_{u,v} |gu − gv|² ≤ γ_H 𝔼_e |g e₁ − g e₂|² ≤ γ_H 𝔼_e d(f e₁, f e₂)²` (codes'
  `hilbert_poincare_gammaH`; `ι_β` and `Log_β` are 1-Lipschitz);
* `𝔼_{u,v} d(fu,fv)² ≤ 4 𝔼_v d(β, fv)²`.
-/

namespace PaperIII

namespace CAT0

open Metric Set Filter Topology

variable {X : Type*} [MetricSpace X]

theorem tanDist_Log_sq (hX : IsCAT0 X) {b : X} (ξ₀ : DirSpace b) (x y : X) :
    tanDist b (Log hX ξ₀ x) (Log hX ξ₀ y) ^ 2 =
      dist b x ^ 2 + dist b y ^ 2 - 2 * dist b x * dist b y * Real.cos (alexAngle b x y) := by
  by_cases hx : x = b
  · have hLx : Log hX ξ₀ x = (0, ξ₀) := by unfold Log; rw [dif_pos hx]
    rw [hLx, tanDist_apex_left, Log_fst, hx, dist_self]; ring
  · by_cases hy : y = b
    · have hLy : Log hX ξ₀ y = (0, ξ₀) := by unfold Log; rw [dif_pos hy]
      rw [hLy, tanDist_apex_right, Log_fst, hy, dist_self]; ring
    · rw [tanDist_Log_Log hX ξ₀ hx hy]
      apply Real.sq_sqrt
      have := Real.cos_le_one (alexAngle b x y)
      have h1 : 0 ≤ dist b x := dist_nonneg
      have h2 : 0 ≤ dist b y := dist_nonneg
      nlinarith [sq_nonneg (dist b x - dist b y), mul_nonneg h1 h2]

theorem avg_prod_fst {V : Type*} [Fintype V] (h : V → ℝ) :
    avg (fun uv : V × V => h uv.1) = avg h := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [avg_eq_sum']
  rw [avg_eq_sum', avg_eq_sum', Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [← Finset.mul_sum, Nat.cast_mul]
  field_simp

theorem avg_prod_snd {V : Type*} [Fintype V] (h : V → ℝ) :
    avg (fun uv : V × V => h uv.2) = avg h := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [avg_eq_sum']
  rw [avg_eq_sum', avg_eq_sum', Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [Nat.cast_mul]
  field_simp

theorem avg_mono' {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  rw [avg_eq_sum', avg_eq_sum']
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem avg_add' {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg_eq_sum', Finset.sum_add_distrib, add_div]

theorem avg_sub' {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg_eq_sum', Finset.sum_sub_distrib, sub_div]

theorem gammaArc_le_ofReal {V ι Y : Type*} (arc : ι → V × V) (d : Y → Y → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ f : V → Y, pairEnergy d f ≤ c * arcEnergy arc d f) :
    gammaArc arc d ≤ ENNReal.ofReal c := by
  apply sInf_le
  intro f
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h f)

universe w

/-- **The Izeki–Nayatani estimate** for one map `f`. -/
theorem IN_core (hX : IsHadamard X) {K : ℝ} (hK : 1 ≤ K)
    (hι : ∀ b : X, ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (ι : TanCone b → H),
        (∀ v, ‖ι v‖ = (v.1 : ℝ)) ∧
        (∀ v v', ‖ι v - ι v'‖ ≤ tanDist b v v') ∧
        (∀ v v', K⁻¹ * tanDist b v v' ≤ ‖ι v - ι v'‖))
    {V J : Type*} [Fintype V] [Fintype J] (arc : J → V × V) (hH : gammaHArc arc ≠ ⊤)
    (f : V → X) :
    pairEnergy (fun x y : X => dist x y) f ≤
      (2 * K ^ 2 * (gammaHArc arc).toReal) * arcEnergy arc (fun x y : X => dist x y) f := by
  classical
  set cH := (gammaHArc arc).toReal with hcHdef
  have hcH0 : 0 ≤ cH := ENNReal.toReal_nonneg
  have hK0 : 0 < K := by linarith
  have hE0 : 0 ≤ arcEnergy arc (fun x y : X => dist x y) f :=
    avg_nonneg' fun e => sq_nonneg _
  rcases isEmpty_or_nonempty V with hV | hV
  · have : pairEnergy (fun x y : X => dist x y) f = 0 := by
      unfold pairEnergy; simp [avg_eq_sum']
    rw [this]; positivity
  obtain ⟨β, hβmin⟩ := Bplus.exists_isMin_sqSum hX f
  have hβ : IsBarycentre f β := by
    intro y
    rw [avg_eq_sum', avg_eq_sum']
    exact div_le_div_of_nonneg_right (hβmin y) (Nat.cast_nonneg _)
  by_cases hall : ∀ v, f v = β
  · have : pairEnergy (fun x y : X => dist x y) f = 0 := by
      unfold pairEnergy; simp [hall, avg_eq_sum']
    rw [this]; positivity
  push_neg at hall
  obtain ⟨v₀, hv₀⟩ := hall
  have hX0 := hX.2
  set ξ₀ : DirSpace β := dirConst hX0 ⟨f v₀, hv₀⟩
  set F : V → TanCone β := fun v => Log hX0 ξ₀ (f v)
  obtain ⟨H, _, _, _, ι, hι1, hι2, hι3⟩ := hι β
  set g : V → H := fun v => ι (F v)
  set d : V → ℝ := fun v => dist β (f v)
  set A := avg (fun v => d v ^ 2)
  -- (P5) `𝔼_{u,v} d(fu,fv)² ≤ 4 A`
  have hP5 : pairEnergy (fun x y : X => dist x y) f ≤ 4 * A := by
    unfold pairEnergy
    have h1 : ∀ uv : V × V, dist (f uv.1) (f uv.2) ^ 2 ≤ 2 * d uv.1 ^ 2 + 2 * d uv.2 ^ 2 := by
      intro uv
      have htri : dist (f uv.1) (f uv.2) ≤ d uv.1 + d uv.2 := by
        simp only [d]; rw [dist_comm β (f uv.1)]; exact dist_triangle _ _ _
      have := pow_le_pow_left₀ dist_nonneg htri 2
      nlinarith [sq_nonneg (d uv.1 - d uv.2)]
    calc avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ 2)
        ≤ avg (fun uv : V × V => 2 * d uv.1 ^ 2 + 2 * d uv.2 ^ 2) := avg_mono' h1
      _ = 4 * A := by
          rw [avg_add', avg_const_mul', avg_const_mul',
            avg_prod_fst (fun v => d v ^ 2), avg_prod_snd (fun v => d v ^ 2)]
          ring
  -- (P1) `𝔼_{u,v} d_T(Fu,Fv)² ≥ 2 A`
  have hP1 : 2 * A ≤ avg (fun uv : V × V => tanDist β (F uv.1) (F uv.2) ^ 2) := by
    have e : ∀ uv : V × V, tanDist β (F uv.1) (F uv.2) ^ 2 =
        d uv.1 ^ 2 + d uv.2 ^ 2 -
          2 * (d uv.1 * d uv.2 * Real.cos (alexAngle β (f uv.1) (f uv.2))) := by
      intro uv
      rw [tanDist_Log_sq hX0 ξ₀]; ring
    simp only [e]
    rw [avg_sub', avg_add', avg_const_mul', avg_prod_fst (fun v => d v ^ 2),
      avg_prod_snd (fun v => d v ^ 2)]
    have hneg : avg (fun uv : V × V => d uv.1 * d uv.2 *
        Real.cos (alexAngle β (f uv.1) (f uv.2))) ≤ 0 := by
      rw [avg_eq_sum', Fintype.sum_prod_type]
      refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun u _ => ?_) (Nat.cast_nonneg _)
      have hfac : ∑ v, d u * d v * Real.cos (alexAngle β (f u) (f v)) =
          d u * ∑ v, d v * Real.cos (alexAngle β (f u) (f v)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; ring
      rw [hfac]
      by_cases hu : f u = β
      · simp [d, hu]
      · exact mul_nonpos_of_nonneg_of_nonpos dist_nonneg (sum_dist_cos_le_zero hX0 hβ hu)
    linarith
  -- (P2) `𝔼_{u,v} |gu − gv|² ≥ K⁻² 𝔼_{u,v} d_T²`
  have hP2 : K⁻¹ ^ 2 * avg (fun uv : V × V => tanDist β (F uv.1) (F uv.2) ^ 2) ≤
      avg (fun uv : V × V => ‖g uv.1 - g uv.2‖ ^ 2) := by
    rw [← avg_const_mul']
    refine avg_mono' fun uv => ?_
    have h := hι3 (F uv.1) (F uv.2)
    have hpos : 0 ≤ K⁻¹ * tanDist β (F uv.1) (F uv.2) :=
      mul_nonneg (inv_nonneg.mpr hK0.le)
        (le_trans (norm_nonneg _) (hι2 (F uv.1) (F uv.2)))
    have := pow_le_pow_left₀ hpos h 2
    rw [mul_pow] at this
    exact this
  -- (P3)+(P4) `𝔼_{u,v} |gu − gv|² ≤ γ_H 𝔼_e d(f e₁, f e₂)²`
  have hP3 := Bplus.hilbert_poincare_gammaH arc hH g
  have hP4 : avg (fun e : J => ‖g (arc e).1 - g (arc e).2‖ ^ 2) ≤
      arcEnergy arc (fun x y : X => dist x y) f := by
    unfold arcEnergy
    refine avg_mono' fun e => ?_
    have h1 := hι2 (F (arc e).1) (F (arc e).2)
    have h2 := tanDist_Log_le hX0 ξ₀ (f (arc e).1) (f (arc e).2)
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  -- combine
  have hK2 : K⁻¹ ^ 2 * K ^ 2 = 1 := by field_simp
  have hA : A ≤ K ^ 2 / 2 * (cH * arcEnergy arc (fun x y : X => dist x y) f) := by
    have h1 : K⁻¹ ^ 2 * (2 * A) ≤ cH * arcEnergy arc (fun x y : X => dist x y) f := by
      calc K⁻¹ ^ 2 * (2 * A) ≤ K⁻¹ ^ 2 * avg (fun uv : V × V => tanDist β (F uv.1) (F uv.2) ^ 2) :=
            mul_le_mul_of_nonneg_left hP1 (by positivity)
        _ ≤ avg (fun uv : V × V => ‖g uv.1 - g uv.2‖ ^ 2) := hP2
        _ ≤ cH * avg (fun e : J => ‖g (arc e).1 - g (arc e).2‖ ^ 2) := hP3
        _ ≤ cH * arcEnergy arc (fun x y : X => dist x y) f := mul_le_mul_of_nonneg_left hP4 hcH0
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ K ^ 2 / 2)
    have e : K ^ 2 / 2 * (K⁻¹ ^ 2 * (2 * A)) = A := by field_simp
    linarith
  calc pairEnergy (fun x y : X => dist x y) f ≤ 4 * A := hP5
    _ ≤ 4 * (K ^ 2 / 2 * (cH * arcEnergy arc (fun x y : X => dist x y) f)) := by linarith
    _ = 2 * K ^ 2 * cH * arcEnergy arc (fun x y : X => dist x y) f := by ring

end CAT0

universe u w

/-- **Lemma 2.2 for arbitrary finite arc families** (`stmt_lem_IN_arc`). -/
theorem lem_IN_arc : stmt_lem_IN_arc.{u, w} := by
  intro X _ hX K hK hι V J _ _ arc
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite J
  have hK0 : 0 < 2 * K ^ 2 := by nlinarith
  rcases eq_or_ne (gammaHArc arc) ⊤ with hH | hH
  · rw [hH, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK0).ne']
    exact le_top
  calc gammaArc arc (fun x y : X => dist x y)
      ≤ ENNReal.ofReal (2 * K ^ 2 * (gammaHArc arc).toReal) :=
        CAT0.gammaArc_le_ofReal arc _ (by positivity) fun f => CAT0.IN_core hX hK hι arc hH f
    _ = ENNReal.ofReal (2 * K ^ 2) * gammaHArc arc := by
        rw [ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_toReal hH]

/-- **Lemma 2.2** (`lem:IN`), the instance `arc = graphArc G` of `lem_IN_arc` -/
theorem lem_IN : stmt_lem_IN.{u, w} := by
  intro X _ hX K hK hι V _ G _
  have : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
  exact lem_IN_arc X hX K hK hι V G.Dart (graphArc G)

end PaperIII
