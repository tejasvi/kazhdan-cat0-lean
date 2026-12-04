import PaperIII.Proofs.Flags.HVB4
/-!
# `𝒱(V)` is proper if `k` is finite (towards `H_VB`, Prop 4.1)

Properness for finite `k`: there are finitely many frames, and a closed ball of radius `r` about
`x` lies in the union over frames `b` of the images of the compact sets
`{μ : ∑ μ = 0, |μ_i| ≤ |x| + r}` under the continuous maps `μ ↦ flagOfFrame b μ`.
-/

namespace PaperIII

open Module Submodule Finset Metric

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

attribute [local instance] vbMetric

/-- **`𝒱(V)` is proper when `k` is finite.** -/
theorem vb_proper [Finite k] : ProperSpace (VB k V) := by
  classical
  have : Finite V := Module.finite_of_finite k
  have : Finite (Basis (Fin (finrank k V)) k V) :=
    Finite.of_injective (fun b : Basis (Fin (finrank k V)) k V => (b : Fin (finrank k V) → V))
      DFunLike.coe_injective
  refine ⟨fun x r => ?_⟩
  -- the apex
  obtain ⟨b₀⟩ : Nonempty (Basis (Fin (finrank k V)) k V) := ⟨Module.finBasis k V⟩
  have hapex : IsWFlag (apex k V) := by
    rw [apex_eq_flagOfFrame b₀]
    exact isWFlag_flagOfFrame b₀ _ (by simp)
  let o : VB k V := ⟨apex k V, hapex⟩
  set R := r + dist x o with hR
  set K : Set (Fin (finrank k V) → ℝ) := closedBall 0 R ∩ {μ | ∑ i, μ i = 0} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  let F : Basis (Fin (finrank k V)) k V → (Fin (finrank k V) → ℝ) → VB k V := fun b μ =>
    if h : ∑ i, μ i = 0 then (⟨flagOfFrame b μ, isWFlag_flagOfFrame b μ h⟩ : VB k V) else x
  have hF : ∀ b μ (h : ∑ i, μ i = 0),
      F b μ = (⟨flagOfFrame b μ, isWFlag_flagOfFrame b μ h⟩ : VB k V) :=
    fun b μ h => dif_pos h
  have hFc : ∀ b, ContinuousOn (F b) K := by
    intro b
    apply LipschitzOnWith.continuousOn (K := Real.toNNReal (finrank k V))
    apply LipschitzOnWith.of_dist_le'
    intro μ hμ μ' hμ'
    have h1 : ∑ i, μ i = 0 := hμ.2
    have h2 : ∑ i, μ' i = 0 := hμ'.2
    rw [hF b μ h1, hF b μ' h2, vb_dist_frame (x := ⟨flagOfFrame b μ, _⟩) (y := ⟨flagOfFrame b μ', _⟩) rfl rfl]
    have hle : ∀ i, (μ i - μ' i) ^ 2 ≤ dist μ μ' ^ 2 := by
      intro i
      have := norm_le_pi_norm (μ - μ') i
      rw [Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at this
      have h0 : 0 ≤ |μ i - μ' i| := abs_nonneg _
      calc (μ i - μ' i) ^ 2 = |μ i - μ' i| ^ 2 := (sq_abs _).symm
        _ ≤ dist μ μ' ^ 2 := pow_le_pow_left₀ h0 this 2
    have hsum : ∑ i, (μ i - μ' i) ^ 2 ≤ ((finrank k V : ℝ) * dist μ μ') ^ 2 := by
      calc ∑ i, (μ i - μ' i) ^ 2 ≤ ∑ _i : Fin (finrank k V), dist μ μ' ^ 2 :=
            Finset.sum_le_sum fun i _ => hle i
        _ = (finrank k V : ℝ) * dist μ μ' ^ 2 := by simp
        _ ≤ ((finrank k V : ℝ) * dist μ μ') ^ 2 := by
            rcases Nat.eq_zero_or_pos (finrank k V) with h0 | hpos
            · have : (finrank k V : ℝ) = 0 := by exact_mod_cast h0
              rw [this]
              simp
            · have : (1 : ℝ) ≤ finrank k V := by exact_mod_cast hpos
              nlinarith [sq_nonneg (dist μ μ'), dist_nonneg (x := μ) (y := μ')]
    calc Real.sqrt (∑ i, (μ i - μ' i) ^ 2) ≤ Real.sqrt (((finrank k V : ℝ) * dist μ μ') ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = (finrank k V : ℝ) * dist μ μ' := Real.sqrt_sq (by positivity)
  have hU : IsCompact (⋃ b, F b '' K) := isCompact_iUnion fun b => hKc.image_of_continuousOn (hFc b)
  apply hU.of_isClosed_subset isClosed_closedBall
  intro y hy
  rw [mem_closedBall] at hy
  obtain ⟨b, μ, -, ey, -, hμ, -⟩ := exists_common_frame y.2 y.2
  rw [Set.mem_iUnion]
  refine ⟨b, μ, ⟨?_, hμ⟩, ?_⟩
  · -- `|μ_i| ≤ |y| ≤ |x| + r`
    rw [mem_closedBall, dist_zero_right]
    have hnorm : dist y o = Real.sqrt (∑ i, μ i ^ 2) := by
      rw [vb_dist_eq, VB.dist, show (o : VB k V).1 = apex k V from rfl, ey, ← flagNorm,
        flagNorm_flagOfFrame]
    have hyo : dist y o ≤ R := by
      have := dist_triangle y x o
      rw [hR]
      linarith
    apply (pi_norm_le_iff_of_nonneg (le_trans dist_nonneg hyo)).mpr
    intro i
    rw [Real.norm_eq_abs]
    calc |μ i| ≤ Real.sqrt (∑ i, μ i ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun i => μ i ^ 2) (fun i _ => sq_nonneg _)
              (Finset.mem_univ i))
      _ = dist y o := hnorm.symm
      _ ≤ R := hyo
  · rw [hF b μ hμ]
    exact Subtype.ext ey.symm

end Flg

end PaperIII
