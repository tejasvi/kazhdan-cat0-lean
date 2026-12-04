import PaperIII.Proofs.Flags.DLS8
/-!
# Corollary 7.5 (part 9): per-degree estimates

For a fixed irreducible `f` of degree `D ≥ 1`:
* `dist_gen_le`: `d(x, s x) ≤ √(3D)` for the generators (Lemma 4.5 with `A = 1`);
* `dist_orbit_le`: `d(gx, hx) ≤ √(3D) d_S(g, h)` (the upper bound of Theorem 7.1).
The rate `√(d_S(g,h)) ≤ √C₁ (1 + δ)`, `δ = (3D)^{-1/2} d(gx, hx)`, is assembled in `CorDLS.lean`.
-/

namespace PaperIII

namespace DLS

open Module Submodule Polynomial Matrix

variable {Fq : Type} [Field Fq] {f : Polynomial Fq}

theorem act_eq (g : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) :
    (Matrix.mulVecLin (g : Matrix (Fin 3) (Fin 3) (AdjoinRoot f))).restrictScalars Fq =
      (actE (Fq := Fq) g : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) :=
  LinearMap.ext fun v => by simp [actE_apply]

theorem rpow_neg_half {y : ℝ} (hy : 0 < y) : y ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt y := by
  rw [Real.rpow_neg hy.le, Real.sqrt_eq_rpow, one_div]
  norm_num

variable [FiniteDimensional Fq (AdjoinRoot f)]

/-- `d(x, s x)² ≤ 3D` for the generators `s` (Lemma 4.5, `A = 1`). -/
theorem distSq_gen_le (hfi : Irreducible f) (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) :
    flagDistSq (dlsLevelPoint f) ((dlsLevelPoint f).map
      (actE (Fq := Fq) (dlsGens f a) : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) ≤
        3 * f.natDegree := by
  have hD : 0 < f.natDegree := hfi.natDegree_pos
  set c := (if a.2.2 then 1 else -1) * Sum.elim
    (fun c : Fqˣ => algebraMap Fq (AdjoinRoot f) (c : Fq)) (fun _ => AdjoinRoot.root f) a.2.1
    with hc
  have hcP : c ∈ P f 1 := dlsCoef_mem_P a
  have hncP : -c ∈ P f 1 := neg_mem hcP
  have hcoe : (actE (Fq := Fq) (dlsGens f a) : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) =
      (Matrix.mulVecLin (transvection a.1.1.1 a.1.1.2 c)).restrictScalars Fq := (act_eq _).symm
  have hsymm : ((actE (Fq := Fq) (dlsGens f a)).symm :
      (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) =
      (Matrix.mulVecLin (transvection a.1.1.1 a.1.1.2 (-c))).restrictScalars Fq := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, actE_apply]
    show v = (transvection a.1.1.1 a.1.1.2 c) *ᵥ ((transvection a.1.1.1 a.1.1.2 (-c)) *ᵥ v)
    rw [Matrix.mulVec_mulVec, transvection_mul_transvection_same _ _ a.1.2, add_neg_cancel,
      transvection_zero, Matrix.one_mulVec]
  have h := lem_shift Fq (Fin 3 → AdjoinRoot f) f.natDegree 1 (F f) F_mono
    (fun b hb => F_eq_top hD (by omega)) (actE (Fq := Fq) (dlsGens f a)) (fun b => by
      rw [hcoe, hsymm]
      exact ⟨transvection_map_F_le hD a.1.2 hcP b, transvection_map_F_le hD a.1.2 hncP b⟩)
  rw [← dlsLevelPoint_eq, finrank_V hfi] at h
  push_cast at h
  linarith

theorem dist_gen_le (hfi : Irreducible f) (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) :
    flagDist (dlsLevelPoint f) ((dlsLevelPoint f).map
      (actE (Fq := Fq) (dlsGens f a) : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) ≤
        Real.sqrt (3 * f.natDegree) :=
  Real.sqrt_le_sqrt (distSq_gen_le hfi a)

/-- **The upper bound**: `d(gx, hx) ≤ √(3D) d_S(g, h)`. -/
theorem dist_orbit_le (hfi : Irreducible f) (hconn : (cayGraph (dlsGens f)).Connected)
    (g h : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) :
    flagDist ((dlsLevelPoint f).map
        (actE (Fq := Fq) g : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)))
      ((dlsLevelPoint f).map
        (actE (Fq := Fq) h : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) ≤
      Real.sqrt (3 * f.natDegree) * wordDist (dlsGens f) g h := by
  have hD : 0 < f.natDegree := hfi.natDegree_pos
  have hw : ∀ u : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f),
      IsWFlag ((dlsLevelPoint f).map
        (actE (Fq := Fq) u : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) :=
    fun u => Flg.isWFlag_map (actE (Fq := Fq) u) isWFlag_dls
  apply dist_le_mul_wordDist (dlsGens f) hconn flagDist
    (fun u => (dlsLevelPoint f).map
      (actE (Fq := Fq) u : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)))
  · intro u v w
    exact Flg.flagDist_triangle (hw u) (hw v) (hw w)
  · intro u
    exact (Flg.flagDist_eq_zero_iff (hw u) (hw u)).mpr rfl
  · intro u v
    rw [flagDist, flagDist, Flg.flagDistSq_comm (hw u) (hw v)]
  · intro u i
    rw [flagDist_orbit, inv_mul_cancel_left]
    exact dist_gen_le hfi i

end DLS

end PaperIII
