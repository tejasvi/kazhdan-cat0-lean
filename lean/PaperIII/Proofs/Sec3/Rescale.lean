import PaperIII.Proofs.Sec3.Geodesic
import PaperIII.Statements.Sec3
/-!
# Rescaling the metric (fact (G2) and the scaling step of Prop 3.7)

`Rescaled Y c` is `Y` with the metric divided by `c > 0`. It is Hadamard if `Y` is, and has the
same topology, hence the same `GdimLE` (geometric dimension is topological via Kleiner's
Theorem A, which is how `GdimLE` is defined). Isometric actions transfer, and
`δ²` scales by `c⁻²`.
-/

namespace PaperIII.Sec3

open Metric Filter Topology

universe u

/-- `GdimLE` is invariant under homeomorphisms. -/
theorem gdimLE_of_homeomorph {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    (e : X ≃ₜ X') {n : ℕ} (h : GdimLE X n) : GdimLE X' n := by
  intro K' hK' m U' hU' hKU'
  have hK : IsCompact (e.symm '' K') := hK'.image e.symm.continuous
  obtain ⟨r, W, hW, hKW, hWU, hcard⟩ := h (e.symm '' K') hK m (fun i => e ⁻¹' U' i)
    (fun i => (hU' i).preimage e.continuous)
    (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKU' hy)
      exact Set.mem_iUnion.mpr ⟨i, by simpa using hi⟩)
  refine ⟨r, fun j => e.symm ⁻¹' W j, fun j => (hW j).preimage e.symm.continuous, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hKW ⟨y, hy, rfl⟩)
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  · intro j
    obtain ⟨i, hi⟩ := hWU j
    refine ⟨i, fun y hy => ?_⟩
    have := hi hy
    simpa using this
  · intro y hy
    exact hcard (e.symm y) ⟨y, hy, rfl⟩

/-- `Y` with the metric divided by `c > 0`. -/
@[ext] structure Rescaled (Y : Type u) (c : {r : ℝ // 0 < r}) : Type u where
  val : Y

namespace Rescaled

variable {Y : Type u} [MetricSpace Y] {c : {r : ℝ // 0 < r}}

noncomputable instance : MetricSpace (Rescaled Y c) where
  dist a b := dist a.val b.val / c.1
  dist_self a := by simp
  dist_comm a b := by rw [dist_comm]
  dist_triangle a b d := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle _ _ _) c.2.le
  eq_of_dist_eq_zero {a b} h := by
    have h' : dist a.val b.val = 0 := by
      rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h c.2.ne'
    exact Rescaled.ext (dist_eq_zero.mp h')

theorem dist_def (a b : Rescaled Y c) : dist a b = dist a.val b.val / c.1 := rfl

/-- The identity map `Y → Rescaled Y c` is a homeomorphism. -/
noncomputable def homeo : Y ≃ₜ Rescaled Y c where
  toFun y := ⟨y⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 / c.1)) fun y z => ?_).continuous
    rw [Real.coe_toNNReal _ (by have := c.2; positivity)]
    show dist y z / c.1 ≤ 1 / c.1 * dist y z
    rw [div_eq_inv_mul, one_div]
  continuous_invFun := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c.1) fun a b => ?_).continuous
    rw [Real.coe_toNNReal _ c.2.le]
    show dist a.val b.val ≤ c.1 * (dist a.val b.val / c.1)
    rw [mul_div_cancel₀ _ c.2.ne']

theorem gdimLE {n : ℕ} (h : GdimLE Y n) : GdimLE (Rescaled Y c) n :=
  gdimLE_of_homeomorph homeo h

theorem isHadamard (hY : IsHadamard Y) : IsHadamard (Rescaled Y c) := by
  have hc := c.2
  refine ⟨?_, ?_, ?_⟩
  · have : CompleteSpace Y := hY.1
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have hu' : CauchySeq (fun n => (u n).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε / c.1) (div_pos hε hc)
      refine ⟨N, fun m hm n hn => ?_⟩
      have := hN m hm n hn
      rw [dist_def, div_lt_div_iff_of_pos_right hc] at this
      exact this
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu'
    exact ⟨⟨y⟩, ((homeo (c := c)).continuous.tendsto y).comp hy⟩
  · intro a b
    obtain ⟨γ, h0, h1, hγ⟩ := hY.2.1 a.val b.val
    have hD : c.1 * dist a b = dist a.val b.val := by rw [dist_def, mul_div_cancel₀ _ hc.ne']
    refine ⟨fun t => ⟨γ (c.1 * t)⟩, ?_, ?_, ?_⟩
    · show (⟨γ (c.1 * 0)⟩ : Rescaled Y c) = a
      rw [mul_zero, h0]
    · show (⟨γ (c.1 * dist a b)⟩ : Rescaled Y c) = b
      rw [hD, h1]
    · intro s hs t ht
      have hs' : c.1 * s ∈ Set.Icc 0 (dist a.val b.val) :=
        ⟨mul_nonneg hc.le hs.1, by rw [← hD]; exact mul_le_mul_of_nonneg_left hs.2 hc.le⟩
      have ht' : c.1 * t ∈ Set.Icc 0 (dist a.val b.val) :=
        ⟨mul_nonneg hc.le ht.1, by rw [← hD]; exact mul_le_mul_of_nonneg_left ht.2 hc.le⟩
      show dist (γ (c.1 * s)) (γ (c.1 * t)) / c.1 = |s - t|
      rw [hγ _ hs' _ ht', ← mul_sub, abs_mul, abs_of_pos hc, mul_div_cancel_left₀ _ hc.ne']
  · intro x y m z hxm hmy
    rw [dist_def, dist_def] at hxm hmy
    have hxm' : dist x.val m.val = dist x.val y.val / 2 := by
      field_simp at hxm; linarith
    have hmy' : dist m.val y.val = dist x.val y.val / 2 := by
      field_simp at hmy; linarith
    have h1 := hY.2.2 x.val y.val m.val z.val hxm' hmy'
    rw [dist_def, dist_def, dist_def, dist_def, div_pow, div_pow, div_pow, div_pow]
    have e : dist z.val x.val ^ 2 / c.1 ^ 2 / 2 + dist z.val y.val ^ 2 / c.1 ^ 2 / 2 -
        dist x.val y.val ^ 2 / c.1 ^ 2 / 4 =
        (dist z.val x.val ^ 2 / 2 + dist z.val y.val ^ 2 / 2 - dist x.val y.val ^ 2 / 4) /
          c.1 ^ 2 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)

/-- Transport of an isometry. -/
noncomputable def isoMap (e : Y ≃ᵢ Y) : Rescaled Y c ≃ᵢ Rescaled Y c where
  toFun a := ⟨e a.val⟩
  invFun a := ⟨e.symm a.val⟩
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    show dist (e a.val) (e b.val) / c.1 = dist a.val b.val / c.1
    rw [e.dist_eq]

/-- Transport of an isometric action. -/
noncomputable def actHom {Γ : Type*} [Group Γ] (ρ : Γ →* (Y ≃ᵢ Y)) :
    Γ →* (Rescaled Y c ≃ᵢ Rescaled Y c) where
  toFun g := isoMap (ρ g)
  map_one' := IsometryEquiv.ext fun a => by cases a; simp [isoMap]
  map_mul' g h := IsometryEquiv.ext fun a => by
    cases a; simp [isoMap, map_mul, IsometryEquiv.mul_apply]

theorem actHom_apply {Γ : Type*} [Group Γ] (ρ : Γ →* (Y ≃ᵢ Y)) (g : Γ) (a : Rescaled Y c) :
    actHom ρ g a = ⟨ρ g a.val⟩ := rfl

theorem deltaSq_actHom {Q : Type} [Group Q] {I : Type} [Fintype I] (s : I → Q)
    (ρ : Q →* (Y ≃ᵢ Y)) (a : Rescaled Y c) :
    deltaSq s (actHom (c := c) ρ) a = deltaSq s ρ a.val / c.1 ^ 2 := by
  unfold deltaSq
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [actHom_apply, dist_def, div_pow]

end Rescaled

end PaperIII.Sec3
