import PaperIII.Proofs.Flags.DLS5
import PaperIII.Proofs.Flags.HVB2
/-!
# Corollary 7.5 (part 6): the monomial frame of `R³`

* `basisV`: the basis `t^j e_i` (`i < 3`, `j < D`) of `R³ = (F_q[t]/(f))³` over `F_q`;
* `finrank_F_le`: `dim F_m ≤ 3(m + 1)` for `m < D` (the frame vectors with `j ≤ m` span `F_m`).
Used for the optimality computation (P4) of parts 7–8.
-/

namespace PaperIII

namespace DLS

open Module Submodule Polynomial Matrix

variable {Fq : Type} [Field Fq] {f : Polynomial Fq}

/-! ### The monomial frame of `R³` -/

/-- The basis `t^j e_i` of `R³` over `F_q`. -/
noncomputable def basisV (hf : f ≠ 0) : Basis (Fin 3 × Fin f.natDegree) Fq (Fin 3 → AdjoinRoot f) :=
  (Pi.basis fun _ : Fin 3 => AdjoinRoot.powerBasisAux hf).reindex
    (Equiv.sigmaEquivProd (Fin 3) (Fin f.natDegree))

theorem basisV_apply (hf : f ≠ 0) (i : Fin 3) (j : Fin f.natDegree) :
    basisV hf (i, j) = Pi.single i (AdjoinRoot.root f ^ (j : ℕ)) := by
  rw [basisV, Basis.reindex_apply]
  show (Pi.basis fun _ : Fin 3 => AdjoinRoot.powerBasisAux hf) ⟨i, j⟩ = _
  rw [Pi.basis_apply]
  congr 1
  rw [AdjoinRoot.powerBasisAux, Basis.mk_apply]

theorem card_le_level (D : ℕ) {m : ℕ} (hm : m < D) :
    (Finset.univ.filter fun j : Fin D => (j : ℕ) ≤ m).card = m + 1 := by
  have h := Flg.card_filter_symm_lt (Equiv.refl (Fin D)) (j := m + 1) (by omega)
  simpa [Nat.lt_succ_iff] using h

/-- `dim F_m ≤ 3(m + 1)`. -/
theorem finrank_F_le [FiniteDimensional Fq (AdjoinRoot f)] (hf : f ≠ 0) {m : ℕ}
    (hm : m < f.natDegree) :
    finrank Fq (F f m) ≤ 3 * (m + 1) := by
  classical
  have hle : F f m ≤ span Fq (basisV hf '' {ij | (ij.2 : ℕ) ≤ m}) := by
    intro v hv
    rw [mem_F_iff (by omega)] at hv
    have hv' : v = ∑ i : Fin 3, Pi.single i (v i) := (Finset.univ_sum_single v).symm
    rw [hv']
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨q, hq, hqe⟩ := (mem_P_iff m (v i)).mp (hv i)
    have hq' : AdjoinRoot.mk f q =
        ∑ j ∈ Finset.range (m + 1), q.coeff j • AdjoinRoot.root f ^ j := by
      conv_lhs => rw [q.as_sum_range' (m + 1) (by omega)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X,
        Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    have hsingle : Pi.single i (v i) =
        ∑ j ∈ Finset.range (m + 1),
          q.coeff j • (Pi.single i (AdjoinRoot.root f ^ j) : Fin 3 → AdjoinRoot f) := by
      have hsum := map_sum (LinearMap.single Fq (fun _ : Fin 3 => AdjoinRoot f) i)
        (fun j => q.coeff j • AdjoinRoot.root f ^ j) (Finset.range (m + 1))
      simp only [LinearMap.single_apply, map_smul] at hsum
      rw [← hqe, hq', hsum]
    rw [hsingle]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ?_)
    rw [Finset.mem_range] at hj
    refine ⟨(i, ⟨j, by omega⟩), ?_, ?_⟩
    · show (j : ℕ) ≤ m
      omega
    · rw [basisV_apply]
  calc finrank Fq (F f m) ≤ finrank Fq (span Fq (basisV hf '' {ij | (ij.2 : ℕ) ≤ m})) :=
        Submodule.finrank_mono hle
    _ = (Finset.univ.filter fun ij : Fin 3 × Fin f.natDegree => (ij.2 : ℕ) ≤ m).card :=
        Flg.finrank_span_image_setOf (basisV hf) _
    _ = 3 * (m + 1) := by
        have e : (Finset.univ.filter fun ij : Fin 3 × Fin f.natDegree => (ij.2 : ℕ) ≤ m) =
            (Finset.univ : Finset (Fin 3)) ×ˢ
              (Finset.univ.filter fun j : Fin f.natDegree => (j : ℕ) ≤ m) := by
          ext ij
          simp
        rw [e, Finset.card_product, card_le_level _ hm, Finset.card_univ, Fintype.card_fin]

end DLS

end PaperIII
