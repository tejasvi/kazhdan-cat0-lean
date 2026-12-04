import PaperIII.Proofs.Flags.Barrier28
import PaperIII.Hypotheses.VB
/-!
# Corollary 6.28 relative to the named hypothesis `H_VB` (Prop 4.1)

The proof of Corollary 6.28 uses the triangle inequality for `d_flag` (main.tex l.1153: "By the
triangle inequality and Cauchy–Schwarz"), which is part of Proposition 4.1, the named
hypothesis `H_VB`. For `dim V ≤ 1` the vector building is a point and the triangle inequality is
trivial.
-/

namespace PaperIII

open Module

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- In dimension `≤ 1` all weighted flags coincide. -/
theorem flagDist_eq_zero_of_finrank_le_one (hV : finrank k V ≤ 1) {y w : Filt k V}
    (hy : IsWFlag y) (hw : IsWFlag w) : flagDist y w = 0 := by
  obtain ⟨b, lam, mu, ey, ew, hl, hm⟩ := exists_common_frame hy hw
  have hzero : ∀ (f : Fin (finrank k V) → ℝ), ∑ i, f i = 0 → ∀ i, f i = 0 := by
    intro f hf i
    have hsub : (Finset.univ : Finset (Fin (finrank k V))) = {i} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext
      have := j.2
      have := i.2
      omega
    rw [hsub, Finset.sum_singleton] at hf
    exact hf
  unfold flagDist
  rw [ey, ew, flagDistSq_flagOfFrame]
  simp [hzero lam hl, hzero mu hm]

end Flg

/-- **Corollary 6.28** (main.tex l.1145–1149), relative to `H_VB` (Prop 4.1), which supplies the
triangle inequality for `d_flag`. -/
theorem cor_barrier_of_H_VB (hVB : H_VB.{0, 0}) : stmt_cor_barrier := by
  intro p _ _ k _ V _ _ _ ρ x hx
  apply Flg.cor_barrier_of_triangle p ρ x hx
  intro y z w hy hz hw
  by_cases hV : 2 ≤ finrank k V
  · obtain ⟨M, hM, -, -⟩ := hVB k V hV
    have e1 := hM ⟨y, hy⟩ ⟨w, hw⟩
    have e2 := hM ⟨y, hy⟩ ⟨z, hz⟩
    have e3 := hM ⟨z, hz⟩ ⟨w, hw⟩
    have h := @dist_triangle _ M.toPseudoMetricSpace ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩
    calc flagDist y w = VB.dist (⟨y, hy⟩ : VB k V) ⟨w, hw⟩ := rfl
      _ = @dist _ M.toDist ⟨y, hy⟩ ⟨w, hw⟩ := e1.symm
      _ ≤ @dist _ M.toDist ⟨y, hy⟩ ⟨z, hz⟩ + @dist _ M.toDist ⟨z, hz⟩ ⟨w, hw⟩ := h
      _ = VB.dist (⟨y, hy⟩ : VB k V) ⟨z, hz⟩ + VB.dist (⟨z, hz⟩ : VB k V) ⟨w, hw⟩ := by rw [e2, e3]
      _ = flagDist y z + flagDist z w := rfl
  · rw [Flg.flagDist_eq_zero_of_finrank_le_one (by omega) hy hw]
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end PaperIII
