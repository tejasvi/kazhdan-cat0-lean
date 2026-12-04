import PaperIII.Proofs.CAT0.Log
/-!
# B+ assembly 5: Lemma 5.15 (`lem:tangentcone`), `γ_q(G, T_bX) ≤ γ_q(G, X)`

For a CAT(0) space `X`, `b ∈ X`, `q > 0` and any finite arc family. As in main.tex l.684–686:
a point `(r_v, ξ_v)` of `T_bX` is approximated by `(r_v, [x_{v,n}]_b)` with constant directions
(`tendsto_dirDist`), and such configurations are limits of rescaled configurations
`λ⁻¹ · c_{x_v}(λ r_v)` in `X` (`tendsto_scaled_dist`). Poincaré inequalities pass to these limits.
-/

namespace PaperIII

namespace CAT0

open Metric Set Filter Topology

variable {X : Type*} [MetricSpace X]

theorem avg_eq_sum' {α : Type*} [Fintype α] (f : α → ℝ) :
    avg f = (∑ a, f a) / (Fintype.card α : ℝ) := by
  rw [avg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

theorem avg_nonneg' {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  rw [avg_eq_sum']; exact div_nonneg (Finset.sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

theorem avg_const_mul' {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    avg (fun a => c * f a) = c * avg f := by
  simp only [avg_eq_sum', ← Finset.mul_sum, mul_div_assoc]

theorem tendsto_avg {α β : Type*} [Fintype α] {l : Filter β} {f : β → α → ℝ} {g : α → ℝ}
    (h : ∀ a, Tendsto (fun t => f t a) l (𝓝 (g a))) :
    Tendsto (fun t => avg (f t)) l (𝓝 (avg g)) := by
  simp only [avg_eq_sum']
  exact (tendsto_finsetSum _ fun a _ => h a).div_const _

/-- The Poincaré inequality with real constant `c ≥ 0` passes from `X` to configurations of the
tangent cone with constant directions. -/
theorem poincare_const_dir (hX : IsCAT0 X) (b : X) {q : ℝ} (hq : 0 < q) {V ι : Type*}
    [Fintype V] [Fintype ι] (arc : ι → V × V) {c : ℝ}
    (hreal : ∀ f : V → X, avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ q) ≤
      c * avg (fun e : ι => dist (f (arc e).1) (f (arc e).2) ^ q))
    (x : V → X) (hx : ∀ v, x v ≠ b) (r : V → ℝ) (hr : ∀ v, 0 ≤ r v) :
    avg (fun uv : V × V => Real.sqrt (r uv.1 ^ 2 + r uv.2 ^ 2 -
        2 * r uv.1 * r uv.2 * Real.cos (alexAngle b (x uv.1) (x uv.2))) ^ q) ≤
      c * avg (fun e : ι => Real.sqrt (r (arc e).1 ^ 2 + r (arc e).2 ^ 2 -
        2 * r (arc e).1 * r (arc e).2 *
          Real.cos (alexAngle b (x (arc e).1) (x (arc e).2))) ^ q) := by
  set f : ℝ → V → X := fun lam v => geodPt b (x v) (lam * r v)
  have hlim : ∀ u v, Tendsto (fun lam : ℝ => (lam⁻¹ * dist (f lam u) (f lam v)) ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (r u ^ 2 + r v ^ 2 -
        2 * r u * r v * Real.cos (alexAngle b (x u) (x v))) ^ q)) := fun u v =>
    (tendsto_scaled_dist hX (hx u) (hx v) (hr u) (hr v)).rpow_const (Or.inr hq.le)
  have hineq : ∀ lam : ℝ, 0 < lam →
      avg (fun uv : V × V => (lam⁻¹ * dist (f lam uv.1) (f lam uv.2)) ^ q) ≤
        c * avg (fun e : ι => (lam⁻¹ * dist (f lam (arc e).1) (f lam (arc e).2)) ^ q) := by
    intro lam hlam
    have hl : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam.le
    have e1 : ∀ p q' : X, (lam⁻¹ * dist p q') ^ q = lam⁻¹ ^ q * dist p q' ^ q := fun p q' =>
      Real.mul_rpow hl dist_nonneg
    simp only [e1, avg_const_mul']
    have h := hreal (f lam)
    have hpos : 0 ≤ lam⁻¹ ^ q := Real.rpow_nonneg hl q
    calc lam⁻¹ ^ q * avg (fun uv : V × V => dist (f lam uv.1) (f lam uv.2) ^ q)
        ≤ lam⁻¹ ^ q * (c * avg (fun e : ι => dist (f lam (arc e).1) (f lam (arc e).2) ^ q)) :=
          mul_le_mul_of_nonneg_left h hpos
      _ = c * (lam⁻¹ ^ q * avg (fun e : ι => dist (f lam (arc e).1) (f lam (arc e).2) ^ q)) := by
          ring
  exact le_of_tendsto_of_tendsto (tendsto_avg fun uv => hlim uv.1 uv.2)
    ((tendsto_avg fun e => hlim (arc e).1 (arc e).2).const_mul c)
    (eventually_nhdsWithin_of_forall fun lam hlam => hineq lam hlam)

/-- **Lemma 5.15** for arbitrary finite arc families. -/
theorem gammaArcP_tanDist_le (hX : IsCAT0 X) (b : X) {q : ℝ} (hq : 0 < q) {V ι : Type*}
    [Finite V] [Finite ι] (arc : ι → V × V) :
    gammaArcP q arc (tanDist b) ≤ gammaArcP q arc (fun x y : X => dist x y) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite ι
  unfold gammaArcP
  refine le_sInf fun γ hγ => ?_
  rcases eq_or_ne γ ⊤ with rfl | hγtop
  · exact le_top
  refine sInf_le ?_
  intro F
  set c := γ.toReal
  have hγc : γ = ENNReal.ofReal c := (ENNReal.ofReal_toReal hγtop).symm
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hreal : ∀ f : V → X, avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ q) ≤
      c * avg (fun e : ι => dist (f (arc e).1) (f (arc e).2) ^ q) := by
    intro f
    have h := hγ f
    simp only at h
    rw [hγc, ← ENNReal.ofReal_mul hc0] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0
      (avg_nonneg' fun e => Real.rpow_nonneg dist_nonneg q))).mp h
  suffices hF : avg (fun uv : V × V => tanDist b (F uv.1) (F uv.2) ^ q) ≤
      c * avg (fun e : ι => tanDist b (F (arc e).1) (F (arc e).2) ^ q) by
    rw [hγc, ← ENNReal.ofReal_mul hc0]
    exact ENNReal.ofReal_le_ofReal hF
  -- constant-direction approximations
  set r : V → ℝ := fun v => ((F v).1 : ℝ)
  set xn : ℕ → V → X := fun n v => ((F v).2.1 n).1
  have hxn : ∀ n v, xn n v ≠ b := fun n v => ((F v).2.1 n).2
  set φ : V → V → ℝ → ℝ := fun u v θ =>
    Real.sqrt (r u ^ 2 + r v ^ 2 - 2 * r u * r v * Real.cos (min θ Real.pi))
  have hφc : ∀ u v, Continuous (φ u v) := fun u v =>
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_id.min continuous_const))))
  have hT : ∀ u v, tanDist b (F u) (F v) = φ u v (dirDist b (F u).2 (F v).2) := fun u v => rfl
  have hTn : ∀ n u v, Real.sqrt (r u ^ 2 + r v ^ 2 -
      2 * r u * r v * Real.cos (alexAngle b (xn n u) (xn n v))) =
        φ u v (alexAngle b (xn n u) (xn n v)) := by
    intro n u v
    simp only [φ, min_eq_left (alexAngle_le_pi hX (hxn n u) (hxn n v))]
  have hconv : ∀ u v, Tendsto (fun n => φ u v (alexAngle b (xn n u) (xn n v)) ^ q) atTop
      (𝓝 (tanDist b (F u) (F v) ^ q)) := by
    intro u v
    rw [hT]
    exact (((hφc u v).tendsto _).comp (tendsto_dirDist hX b (F u).2 (F v).2)).rpow_const
      (Or.inr hq.le)
  have hn : ∀ n, avg (fun uv : V × V => φ uv.1 uv.2 (alexAngle b (xn n uv.1) (xn n uv.2)) ^ q) ≤
      c * avg (fun e : ι => φ (arc e).1 (arc e).2
        (alexAngle b (xn n (arc e).1) (xn n (arc e).2)) ^ q) := by
    intro n
    have h := poincare_const_dir hX b hq arc hreal (xn n) (hxn n) r (fun v => (F v).1.2)
    simp only [hTn] at h
    exact h
  exact le_of_tendsto_of_tendsto' (tendsto_avg fun uv => hconv uv.1 uv.2)
    ((tendsto_avg fun e => hconv (arc e).1 (arc e).2).const_mul c) hn

end CAT0

universe u

/-- **Lemma 5.15** (`lem:tangentcone`). -/
theorem lem_tangentcone : stmt_lem_tangentcone.{u} := by
  intro X _ hX b q hq V _ G _
  have : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
  exact CAT0.gammaArcP_tanDist_le hX.2 b hq (graphArc G)

end PaperIII
