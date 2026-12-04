import PaperIII.Proofs.Flags.Triangle
/-!
# Guard lemmas and the metric bundle

Guards recommended by the first proof audit:
* `d_flag` separates weighted flags, so `flagDistSq` is not degenerate;
* two distinct lines are at squared distance `2` (Cor 4.3(i)).

With `Flg.flagDist_triangle`, `d_flag` is a metric on `𝒱(V)` (the metric part of Prop 4.1):
`Flg.flagDist_metric`.
-/

namespace PaperIII

open Module

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **`d_flag` separates weighted flags** (audit guard). -/
theorem flagDistSq_eq_zero_iff {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) :
    flagDistSq x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨b, lam, mu, ex, ey, -, -⟩ := exists_common_frame hx hy
    rw [ex, ey, flagDistSq_flagOfFrame] at h
    have hi : ∀ i, lam i = mu i := by
      intro i
      have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (lam j - mu j))).mp h i
        (Finset.mem_univ i)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
      linarith
    rw [ex, ey]
    congr 1
    funext i
    exact hi i
  · rintro rfl
    obtain ⟨b, lam, -, ex, -, -, -⟩ := exists_common_frame hx hx
    rw [ex, flagDistSq_flagOfFrame]
    simp

theorem flagDist_eq_zero_iff {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) :
    flagDist x y = 0 ↔ x = y := by
  rw [flagDist, Real.sqrt_eq_zero (flagDistSq_nonneg hx hy), flagDistSq_eq_zero_iff hx hy]

/-- **Two distinct lines are at squared distance `2`** (audit guard; Cor 4.3(i)). -/
theorem grassPoint_lines_dist (W W' : Submodule k V) (hW : finrank k W = 1)
    (hW' : finrank k W' = 1) (hne : W ≠ W') :
    flagDistSq (grassPoint W) (grassPoint W') = 2 := by
  rw [cor_grass_i k V W W' (by rw [hW, hW'])]
  have hle : finrank k ↥(W ⊓ W') ≤ 1 := hW ▸ Submodule.finrank_mono inf_le_left
  have h0 : finrank k ↥(W ⊓ W') ≠ 1 := by
    intro h1
    apply hne
    have e1 : W ⊓ W' = W := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, hW])
    have e2 : W ⊓ W' = W' := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h1, hW'])
    rw [← e1, e2]
  have : finrank k ↥(W ⊓ W') = 0 := by omega
  rw [this, hW]
  norm_num

/-- **`d_flag` is a metric on `𝒱(V)`**: it vanishes exactly on the diagonal, is symmetric, and
satisfies the triangle inequality (the metric part of Prop 4.1). -/
theorem flagDist_metric {x y z : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) (hz : IsWFlag z) :
    (flagDist x y = 0 ↔ x = y) ∧ flagDist x y = flagDist y x ∧
      flagDist x z ≤ flagDist x y + flagDist y z :=
  ⟨flagDist_eq_zero_iff hx hy, by rw [flagDist, flagDist, flagDistSq_comm hx hy],
    flagDist_triangle hx hy hz⟩

end Flg

end PaperIII
