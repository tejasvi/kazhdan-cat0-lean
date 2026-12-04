import PaperIII.Proofs.Flags.DLS6
/-!
# Corollary 7.5 (part 7): the optimality computation for `κ = diag(t, t⁻¹, 1)`

* `distSq_kappa_le`: `d(x, κx)² ≤ 4D²`. Every summand of Lemma 4.2(ii) is `≤ 2`: for
  `a, b ≤ D − 2`, `F_a ∩ κF_b` contains the `3m + 1` frame vectors `t^j e_1` (`1 ≤ j ≤ m`),
  `t^j e_2` (`j < m`), `t^j e_3` (`j ≤ m`), `m = min(a,b)`, while `dim F_m ≤ 3(m + 1)` (the paper,
  main.tex l.1229, computes `d(x, κx)² = 2D(D − 1)` exactly; the bound suffices).
The word length `d_S(1, κ) ≥ D − 1` is in part 8.
-/

namespace PaperIII

namespace DLS

open Module Submodule Polynomial Matrix

variable {Fq : Type} [Field Fq] {f : Polynomial Fq}

theorem isUnit_root (hfi : Irreducible f) (hD2 : 2 ≤ f.natDegree) :
    IsUnit (AdjoinRoot.root f) := by
  have : Fact (Irreducible f) := ⟨hfi⟩
  rw [isUnit_iff_ne_zero]
  intro h
  have h1 : f ∣ X := by
    rw [← AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_X]
    exact h
  have := natDegree_le_of_dvd h1 X_ne_zero
  rw [natDegree_X] at this
  omega

/-- `κ = diag(t, t⁻¹, 1) ∈ SL_3(F_q[t]/(f))`. -/
noncomputable def kappa (hu : IsUnit (AdjoinRoot.root f)) :
    Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f) :=
  ⟨Matrix.diagonal ![AdjoinRoot.root f, ↑(hu.unit⁻¹), 1], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp [IsUnit.mul_val_inv]⟩

theorem kappa_single (hu : IsUnit (AdjoinRoot.root f)) (i : Fin 3) (r : AdjoinRoot f) :
    actE (Fq := Fq) (kappa hu) (Pi.single i r) =
      Pi.single i (![AdjoinRoot.root f, ↑(hu.unit⁻¹), 1] i * r) := by
  funext l
  rw [actE_apply]
  show (Matrix.diagonal ![AdjoinRoot.root f, ↑(hu.unit⁻¹), 1] *ᵥ Pi.single i r) l = _
  rw [Matrix.mulVec_diagonal]
  by_cases h : l = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

theorem F_eq_top (hD : 0 < f.natDegree) {a : ℕ} (ha : f.natDegree ≤ a + 1) : F f a = ⊤ := by
  unfold F
  split_ifs
  · rw [P_eq_top hD ha]
    ext v
    simp
  · rfl

variable [FiniteDimensional Fq (AdjoinRoot f)]

/-- `dim(F_a ∩ κF_b) ≥ 3 min(a,b) + 1` for `a, b ≤ D − 2`. -/
theorem finrank_inf_kappa_ge (hfi : Irreducible f) (hD2 : 2 ≤ f.natDegree) {a b : ℕ}
    (ha : a + 2 ≤ f.natDegree) (hb : b + 2 ≤ f.natDegree) :
    3 * min a b + 1 ≤ finrank Fq ↥(F f a ⊓ (F f b).map
      (actE (Fq := Fq) (kappa (isUnit_root hfi hD2)) :
        (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) := by
  classical
  set hu := isUnit_root hfi hD2 with hhu
  have hf0 : f ≠ 0 := hfi.ne_zero
  set m := min a b with hm
  have hma : m ≤ a := min_le_left a b
  have hmb : m ≤ b := min_le_right a b
  have hmD : m + 2 ≤ f.natDegree := by omega
  set S : Finset (Fin 3 × Fin f.natDegree) :=
    Finset.univ.filter fun ij => (ij.2 : ℕ) ≤ m with hS
  have h0D : 0 < f.natDegree := by omega
  have hmD' : m < f.natDegree := by omega
  set T := (S.erase ((0 : Fin 3), ⟨0, h0D⟩)).erase ((1 : Fin 3), ⟨m, hmD'⟩) with hT
  have hcardS : S.card = 3 * (m + 1) := by
    have e : S = (Finset.univ : Finset (Fin 3)) ×ˢ
        (Finset.univ.filter fun j : Fin f.natDegree => (j : ℕ) ≤ m) := by
      ext ij
      simp [hS]
    rw [e, Finset.card_product, card_le_level _ (by omega), Finset.card_univ, Fintype.card_fin]
  have he0 : ((0 : Fin 3), (⟨0, h0D⟩ : Fin f.natDegree)) ∈ S := by simp [hS]
  have he1 : ((1 : Fin 3), (⟨m, hmD'⟩ : Fin f.natDegree)) ∈
      S.erase ((0 : Fin 3), ⟨0, h0D⟩) := by
    rw [Finset.mem_erase]
    refine ⟨?_, by simp [hS]⟩
    intro h
    have := congrArg Prod.fst h
    simp at this
  have hcardT : T.card = 3 * m + 1 := by
    rw [hT, Finset.card_erase_of_mem he1, Finset.card_erase_of_mem he0, hcardS]
    omega
  -- every frame vector of `T` lies in `F_a ∩ κF_b`
  have hsub : span Fq (basisV hf0 '' ↑T) ≤ F f a ⊓ (F f b).map
      (actE (Fq := Fq) (kappa hu) : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) := by
    rw [span_le]
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    rw [hT, Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hij
    obtain ⟨hne1, hne0, hjS⟩ := hij
    have hjm : (j : ℕ) ≤ m := by simpa [hS] using hjS
    rw [basisV_apply]
    refine ⟨single_mem_F i (by omega), ?_⟩
    fin_cases i
    · -- `t^j e_1 = κ(t^{j−1} e_1)`, `j ≥ 1`
      have hj1 : 1 ≤ (j : ℕ) := by
        by_contra h
        exact hne0 (Prod.ext rfl (Fin.ext (by simp; omega)))
      refine ⟨Pi.single 0 (AdjoinRoot.root f ^ ((j : ℕ) - 1)),
        single_mem_F 0 (by omega), ?_⟩
      rw [LinearEquiv.coe_coe, kappa_single]
      congr 1
      simp only [Fin.isValue, Matrix.cons_val_zero]
      rw [← pow_succ']
      congr 1
      omega
    · -- `t^j e_2 = κ(t^{j+1} e_2)`, `j < m`
      have hjm' : (j : ℕ) + 1 ≤ m := by
        by_contra h
        exact hne1 (Prod.ext rfl (Fin.ext (by simp; omega)))
      refine ⟨Pi.single 1 (AdjoinRoot.root f ^ ((j : ℕ) + 1)),
        single_mem_F 1 (by omega), ?_⟩
      rw [LinearEquiv.coe_coe, kappa_single]
      congr 1
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [pow_succ', ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    · -- `t^j e_3 = κ(t^j e_3)`
      refine ⟨Pi.single 2 (AdjoinRoot.root f ^ (j : ℕ)), single_mem_F 2 (by omega), ?_⟩
      rw [LinearEquiv.coe_coe, kappa_single]
      congr 1
      simp
  calc 3 * min a b + 1 = T.card := hcardT.symm
    _ = finrank Fq (span Fq (basisV hf0 '' ↑T)) := (Flg.finrank_span_finset (basisV hf0) T).symm
    _ ≤ _ := Submodule.finrank_mono hsub

/-- **`d(x, κx)² ≤ 4D²`.** -/
theorem distSq_kappa_le (hfi : Irreducible f) (hD2 : 2 ≤ f.natDegree) :
    flagDistSq (dlsLevelPoint f) ((dlsLevelPoint f).map
      (actE (Fq := Fq) (kappa (isUnit_root hfi hD2)) :
        (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) ≤ 4 * (f.natDegree : ℝ) ^ 2 := by
  classical
  have hD : 0 < f.natDegree := by omega
  have hf0 : f ≠ 0 := hfi.ne_zero
  obtain ⟨heq, -⟩ := distSq_eq (Fq := Fq) (kappa (isUnit_root hfi hD2))
  rw [heq]
  have hs : ∀ a ∈ Finset.range f.natDegree, ∀ b ∈ Finset.range f.natDegree,
      ((finrank Fq (F f (min a b)) : ℝ) - finrank Fq ↥(F f a ⊓ (F f b).map
        (actE (Fq := Fq) (kappa (isUnit_root hfi hD2)) :
          (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)))) ≤ 2 := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    by_cases haD : a + 2 ≤ f.natDegree
    · by_cases hbD : b + 2 ≤ f.natDegree
      · have h1 := finrank_F_le (Fq := Fq) hf0 (m := min a b) (by omega)
        have h2 := finrank_inf_kappa_ge (Fq := Fq) hfi hD2 haD hbD
        have h1' : (finrank Fq (F f (min a b)) : ℝ) ≤ 3 * (min a b + 1) := by exact_mod_cast h1
        have h2' : (3 * (min a b : ℝ) + 1) ≤ finrank Fq ↥(F f a ⊓ (F f b).map
            (actE (Fq := Fq) (kappa (isUnit_root hfi hD2)) :
              (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f))) := by exact_mod_cast h2
        simp only [Nat.cast_min] at h1' h2'
        linarith
      · -- `b = D − 1`: `κF_b = ⊤`
        have hbtop : F f b = ⊤ := F_eq_top hD (by omega)
        rw [hbtop, Submodule.map_top, LinearEquiv.range, inf_top_eq, min_eq_left (by omega)]
        simp
    · -- `a = D − 1`: `F_a = ⊤`
      have hatop : F f a = ⊤ := F_eq_top hD (by omega)
      rw [hatop, top_inf_eq, min_eq_right (by omega), LinearEquiv.finrank_map_eq]
      simp
  have hsum : ∑ a ∈ Finset.range f.natDegree, ∑ b ∈ Finset.range f.natDegree,
      ((finrank Fq (F f (min a b)) : ℝ) - finrank Fq ↥(F f a ⊓ (F f b).map
        (actE (Fq := Fq) (kappa (isUnit_root hfi hD2)) :
          (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)))) ≤
      ∑ _a ∈ Finset.range f.natDegree, ∑ _b ∈ Finset.range f.natDegree, (2 : ℝ) :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hs a ha b hb
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  nlinarith

end DLS

end PaperIII
