import P3Extra.Spec
import PaperIII.Proofs.Codes.ThmDPoincare

/-!
# Lemma 2.1(iii): Poincaré constants under ultralimits of rescaled pointed metric spaces

Let `γ = sup_i γ(Cay(Q,s), X_i)`; there is nothing to prove if `γ = ∞`. Otherwise every `X_i` satisfies the
Poincaré inequality `P(f) ≤ γ E(f)` (the infimum defining `γ(Cay(Q,s), X_i) ≤ γ` is attained), and so does
`X_i` with its metric divided by `c_i`, since this divides both energies by `c_i²`. For a map
`f : Q → lim_ω(X_i, d_i/c_i, x_i)` choose representatives `F g` of its values (bounded sequences); each distance
`d_ω(f g, f h)` is the `ω`-limit of `d_i(F g i, F h i)/c_i`, so the energies of `f` are the `ω`-limits of the
energies of the maps `g ↦ F g i`, and the inequality `P ≤ γ E` passes to the limit.
-/

namespace P3Extra

open PaperIII PaperIII.Sec3 Filter Topology
open scoped ENNReal

universe u

namespace PoincareUltra

/-- Dividing a function `d` by `c` divides the pair energy by `c²`. -/
theorem pairEnergy_div {V X : Type*} [Fintype V] (d : X → X → ℝ) (c : ℝ) (f : V → X) :
    pairEnergy (fun y z => d y z / c) f = pairEnergy d f / c ^ 2 := by
  simp only [pairEnergy, Fourier.avg_eq_sum, div_pow, ← Finset.sum_div]
  rw [div_right_comm]

/-- Dividing a function `d` by `c` divides the edge energy by `c²`. -/
theorem arcEnergy_div {V ι X : Type*} [Fintype ι] (arc : ι → V × V) (d : X → X → ℝ) (c : ℝ)
    (f : V → X) : arcEnergy arc (fun y z => d y z / c) f = arcEnergy arc d f / c ^ 2 := by
  simp only [arcEnergy, Fourier.avg_eq_sum, div_pow, ← Finset.sum_div]
  rw [div_right_comm]

/-- If `γ(Cay(Q,s), X) ≤ C` for a real `C`, the Poincaré inequality with constant `C` holds for every map. -/
theorem pair_le_of_gammaCay_le {Q I X : Type*} [Group Q] (s : I → Q) (d : X → X → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hγ : gammaCay s d ≤ ENNReal.ofReal C) (f : Q → X) :
    pairEnergy d f ≤ C * arcEnergy (cayArc s) d f := by
  have hne : gammaCay s d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ
  have h1 := ThmD.pair_le_of_gammaArc (cayArc s) d (c := (gammaCay s d).toReal) ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hne).symm f
  have h2 : (gammaCay s d).toReal ≤ C := ENNReal.toReal_le_of_le_ofReal hC hγ
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Fourier.arcEnergy_nonneg _ _ _))

/-- The Poincaré inequality with constant `C` for `X` gives it for `X` with its metric divided by `c > 0`. -/
theorem pair_le_rescaled {Q I : Type*} [Group Q] [Fintype Q] [Fintype I] (s : I → Q) {Y : Type u}
    [MetricSpace Y] (c : {r : ℝ // 0 < r}) {C : ℝ}
    (h : ∀ f : Q → Y, pairEnergy (fun y z : Y => dist y z) f ≤ C * arcEnergy (cayArc s) (fun y z => dist y z) f)
    (f : Q → Rescaled Y c) :
    pairEnergy (fun y z : Rescaled Y c => dist y z) f ≤
      C * arcEnergy (cayArc s) (fun y z : Rescaled Y c => dist y z) f := by
  have eP : pairEnergy (fun y z : Rescaled Y c => dist y z) f =
      pairEnergy (fun y z : Y => dist y z) (fun g => (f g).val) / c.1 ^ 2 :=
    pairEnergy_div (fun y z : Y => dist y z) c.1 (fun g => (f g).val)
  have eE : arcEnergy (cayArc s) (fun y z : Rescaled Y c => dist y z) f =
      arcEnergy (cayArc s) (fun y z : Y => dist y z) (fun g => (f g).val) / c.1 ^ 2 :=
    arcEnergy_div (cayArc s) (fun y z : Y => dist y z) c.1 (fun g => (f g).val)
  rw [eP, eE, mul_div_assoc']
  exact div_le_div_of_nonneg_right (h _) (sq_nonneg _)

end PoincareUltra

open PoincareUltra

/-- **Lemma 2.1(iii)**: `γ(Cay(Q,s), lim_ω(X_i, d_i/c_i, x_i)) ≤ sup_i γ(Cay(Q,s), X_i)`. -/
theorem lem_poincare_basic_iii : stmt_lem_poincare_basic_iii.{u} := by
  intro Q _ _ I _ _ s X _ c x ω
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite I
  by_cases htop : (⨆ i, gammaCay s (fun y z : X i => dist y z)) = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨C, hC0, hΓC⟩ : ∃ C : ℝ, 0 ≤ C ∧ (⨆ i, gammaCay s (fun y z : X i => dist y z)) = ENNReal.ofReal C :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  have hi : ∀ (i : ℕ) (f : Q → Rescaled (X i) (c i)),
      pairEnergy (fun y z : Rescaled (X i) (c i) => dist y z) f ≤
        C * arcEnergy (cayArc s) (fun y z : Rescaled (X i) (c i) => dist y z) f := by
    intro i
    refine pair_le_rescaled s (c i) (pair_le_of_gammaCay_le s _ hC0 ?_)
    exact (le_iSup (fun i => gammaCay s (fun y z : X i => dist y z)) i).trans hΓC.le
  rw [hΓC]
  unfold gammaCay gammaArc
  apply sInf_le
  intro f
  let F := fun g => (SeparationQuotient.surjective_mk (f g)).choose
  have hF : ∀ g, SeparationQuotient.mk (F g) = f g := fun g =>
    (SeparationQuotient.surjective_mk (f g)).choose_spec
  have hd : ∀ g h : Q, Tendsto (fun i => dist ((F g).1 i) ((F h).1 i)) (ω : Filter ℕ)
      (𝓝 (dist (f g) (f h))) := by
    intro g h
    have e : dist (f g) (f h) = ultraDist ω (F g) (F h) := by
      rw [← hF g, ← hF h]
      exact SeparationQuotient.dist_mk (F g) (F h)
    rw [e]
    exact ultraDist_tendsto ω (F g) (F h)
  have hP : Tendsto (fun i => pairEnergy (fun y z : Rescaled (X i) (c i) => dist y z) (fun g => (F g).1 i))
      (ω : Filter ℕ) (𝓝 (pairEnergy (fun y z => dist y z) f)) := by
    simp only [pairEnergy, Fourier.avg_eq_sum]
    exact (tendsto_finsetSum _ fun uv _ => (hd uv.1 uv.2).pow 2).div_const _
  have hE : Tendsto (fun i => arcEnergy (cayArc s) (fun y z : Rescaled (X i) (c i) => dist y z)
      (fun g => (F g).1 i)) (ω : Filter ℕ) (𝓝 (arcEnergy (cayArc s) (fun y z => dist y z) f)) := by
    simp only [arcEnergy, Fourier.avg_eq_sum]
    exact (tendsto_finsetSum _ fun e _ => (hd (cayArc s e).1 (cayArc s e).2).pow 2).div_const _
  have hPE := le_of_tendsto_of_tendsto hP (hE.const_mul C)
    (Eventually.of_forall fun i => hi i (fun g => (F g).1 i))
  rw [← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal hPE

end P3Extra
