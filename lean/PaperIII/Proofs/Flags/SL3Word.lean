import PaperIII.Defs.Groups
/-!
# Every element of `SL₃(F)` is a product of at most `10` transvections

(For Corollary 6.28; the paper uses `36` root elements via the big cell.) Gaussian elimination:
at most `4` row operations make the first column `e₀`, `2` column operations clear the first
row, and `3 + 1` operations reduce the remaining `2 × 2` block to the identity.
-/

namespace PaperIII

open Matrix

namespace Flg

variable {F : Type*} [Field F]

/-- `M` is a product of at most `L` transvections `e_ij(c)`, `i ≠ j`. -/
def IsWord (L : ℕ) (M : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∃ l : List (OffDiag 3 × F), l.length ≤ L ∧
    M = (l.map fun a => transvection a.1.1.1 a.1.1.2 a.2).prod

theorem isWord_one : IsWord 0 (1 : Matrix (Fin 3) (Fin 3) F) := ⟨[], le_rfl, rfl⟩

theorem isWord_mono {L L' : ℕ} (h : L ≤ L') {M : Matrix (Fin 3) (Fin 3) F} (hM : IsWord L M) :
    IsWord L' M := by
  obtain ⟨l, hl, rfl⟩ := hM
  exact ⟨l, le_trans hl h, rfl⟩

theorem isWord_mul {a b : ℕ} {A B : Matrix (Fin 3) (Fin 3) F} (hA : IsWord a A)
    (hB : IsWord b B) : IsWord (a + b) (A * B) := by
  obtain ⟨lA, hlA, rfl⟩ := hA
  obtain ⟨lB, hlB, rfl⟩ := hB
  refine ⟨lA ++ lB, by rw [List.length_append]; omega, ?_⟩
  rw [List.map_append, List.prod_append]

theorem isWord_transvection {i j : Fin 3} (h : i ≠ j) (c : F) :
    IsWord 1 (transvection i j c) :=
  ⟨[(⟨(i, j), h⟩, c)], le_rfl, by simp⟩

/-- Words have word inverses. -/
theorem isWord_inv {L : ℕ} {M : Matrix (Fin 3) (Fin 3) F} (hM : IsWord L M) :
    ∃ M', IsWord L M' ∧ M' * M = 1 := by
  obtain ⟨l, hl, rfl⟩ := hM
  refine ⟨(l.reverse.map fun a => transvection a.1.1.1 a.1.1.2 (-a.2)).prod,
    ⟨l.reverse.map fun a => (a.1, -a.2), by simpa using hl, by simp [Function.comp_def]⟩, ?_⟩
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (transvection _ _ (-a.2)),
      transvection_mul_transvection_same _ _ a.1.2, neg_add_cancel, transvection_zero,
      Matrix.one_mul, ih]

/-- Making the `(0,0)` entry `1` with at most two row operations. -/
theorem exists_word_one00 (M : Matrix (Fin 3) (Fin 3) F) (hcol : ∃ i, M i 0 ≠ 0) :
    ∃ E : Matrix (Fin 3) (Fin 3) F, IsWord 2 E ∧ (E * M) 0 0 = 1 := by
  by_cases h1 : M 1 0 ≠ 0
  · refine ⟨transvection 0 1 ((1 - M 0 0) / M 1 0),
      isWord_mono (by norm_num) (isWord_transvection (by decide) _), ?_⟩
    rw [transvection_mul_apply_same]
    field_simp
    ring
  · push Not at h1
    by_cases h2 : M 2 0 ≠ 0
    · refine ⟨transvection 0 2 ((1 - M 0 0) / M 2 0),
        isWord_mono (by norm_num) (isWord_transvection (by decide) _), ?_⟩
      rw [transvection_mul_apply_same]
      field_simp
      ring
    · push Not at h2
      have h0 : M 0 0 ≠ 0 := by
        obtain ⟨i, hi⟩ := hcol
        fin_cases i
        · exact hi
        · exact absurd h1 hi
        · exact absurd h2 hi
      refine ⟨transvection 0 1 ((1 - M 0 0) / M 0 0) * transvection 1 0 1,
        isWord_mul (isWord_transvection (by decide) _) (isWord_transvection (by decide) _), ?_⟩
      rw [Matrix.mul_assoc]
      simp only [transvection_mul_apply_same, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true,
        transvection_mul_apply_of_ne, h1, one_mul, zero_add]
      field_simp
      ring

/-- Clearing the first column below the pivot. -/
theorem exists_word_col (M : Matrix (Fin 3) (Fin 3) F) (hcol : ∃ i, M i 0 ≠ 0) :
    ∃ E : Matrix (Fin 3) (Fin 3) F, IsWord 4 E ∧ ∀ i, (E * M) i 0 = if i = 0 then 1 else 0 := by
  obtain ⟨E₁, hE₁, h00⟩ := exists_word_one00 M hcol
  set N := E₁ * M with hN
  refine ⟨transvection 2 0 (-N 2 0) * transvection 1 0 (-N 1 0) * E₁,
    isWord_mul (isWord_mul (isWord_transvection (by decide) _) (isWord_transvection (by decide) _))
      hE₁, fun i => ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hN]
  fin_cases i <;> simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, h00]

/-- The two column operations clearing the first row. -/
def rowOp (N : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3) (Fin 3) F :=
  N * transvection 0 1 (-N 0 1) * transvection 0 2 (-N 0 2)

/-- Clearing the first row with two column operations. -/
theorem row_clear (N : Matrix (Fin 3) (Fin 3) F) (hN : ∀ i, N i 0 = if i = 0 then 1 else 0) :
    (∀ i, rowOp N i 0 = if i = 0 then 1 else 0) ∧ (∀ j, rowOp N 0 j = if j = 0 then 1 else 0) ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → rowOp N a b = N a b := by
  unfold rowOp
  have hN0 := hN 0
  have hN1 := hN 1
  have hN2 := hN 2
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at hN0 hN1 hN2
  refine ⟨fun i => ?_, fun j => ?_, fun a b ha hb => ?_⟩
  · fin_cases i <;>
      simp [mul_transvection_apply_same, mul_transvection_apply_of_ne, hN0, hN1, hN2]
  · fin_cases j <;>
      simp [mul_transvection_apply_same, mul_transvection_apply_of_ne, hN0, hN1, hN2]
  · fin_cases a <;> fin_cases b <;>
      simp_all [mul_transvection_apply_same, mul_transvection_apply_of_ne]

/-- The determinant of a matrix of the block form `diag(1, h)`. -/
theorem det_block (P : Matrix (Fin 3) (Fin 3) F) (hc : ∀ i, P i 0 = if i = 0 then 1 else 0)
    (hr : ∀ j, P 0 j = if j = 0 then 1 else 0) :
    P.det = P 1 1 * P 2 2 - P 1 2 * P 2 1 := by
  have h00 := hc 0
  have h10 := hc 1
  have h20 := hc 2
  have h01 := hr 1
  have h02 := hr 2
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at h00 h10 h20 h01 h02
  rw [Matrix.det_fin_three, h00, h10, h20, h01, h02]
  ring

/-- Reducing the `2 × 2` block. -/
theorem block_reduce (P : Matrix (Fin 3) (Fin 3) F) (hc : ∀ i, P i 0 = if i = 0 then 1 else 0)
    (hr : ∀ j, P 0 j = if j = 0 then 1 else 0) (hdet : P.det = 1) :
    ∃ E F' : Matrix (Fin 3) (Fin 3) F, IsWord 3 E ∧ IsWord 1 F' ∧ E * P * F' = 1 := by
  have hd := det_block P hc hr
  have h00 := hc 0
  have h10 := hc 1
  have h20 := hc 2
  have h01 := hr 1
  have h02 := hr 2
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at h00 h10 h20 h01 h02
  -- step 1: make the `(1,1)` entry `1` with row operations among rows `1, 2`
  obtain ⟨E₁, hE₁, hQ⟩ : ∃ E₁ : Matrix (Fin 3) (Fin 3) F, IsWord 2 E₁ ∧
      (∀ i, (E₁ * P) i 0 = if i = 0 then 1 else 0) ∧
      (∀ j, (E₁ * P) 0 j = if j = 0 then 1 else 0) ∧ (E₁ * P) 1 1 = 1 ∧
      (E₁ * P).det = 1 := by
    by_cases h21 : P 2 1 ≠ 0
    · refine ⟨transvection 1 2 ((1 - P 1 1) / P 2 1),
        isWord_mono (by norm_num) (isWord_transvection (by decide) _), ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, h00, h10,
          h20]
      · intro j
        fin_cases j <;> simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, h00, h01,
          h02]
      · simp only [transvection_mul_apply_same]
        field_simp
        ring
      · rw [Matrix.det_mul, det_transvection_of_ne _ _ (by decide), one_mul, hdet]
    · push Not at h21
      have h11 : P 1 1 ≠ 0 := by
        intro h
        rw [h, h21] at hd
        rw [hd] at hdet
        simp at hdet
      refine ⟨transvection 1 2 ((1 - P 1 1) / P 1 1) * transvection 2 1 1,
        isWord_mul (isWord_transvection (by decide) _) (isWord_transvection (by decide) _),
        ?_, ?_, ?_, ?_⟩
      · intro i
        rw [Matrix.mul_assoc]
        fin_cases i <;> simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, h00, h10,
          h20]
      · intro j
        rw [Matrix.mul_assoc]
        fin_cases j <;> simp [transvection_mul_apply_same, transvection_mul_apply_of_ne, h00, h01,
          h02]
      · rw [Matrix.mul_assoc]
        simp only [transvection_mul_apply_same, ne_eq, Fin.isValue, Fin.reduceEq,
          not_false_eq_true, transvection_mul_apply_of_ne, h21, one_mul, zero_add]
        field_simp
        ring
      · rw [Matrix.det_mul, Matrix.det_mul, det_transvection_of_ne _ _ (by decide),
          det_transvection_of_ne _ _ (by decide), one_mul, one_mul, hdet]
  obtain ⟨hQc, hQr, hQ11, hQdet⟩ := hQ
  set Q := E₁ * P with hQdef
  -- step 2: clear `(2,1)`
  set R := transvection 2 1 (-Q 2 1) * Q with hRdef
  have hRc : ∀ i, R i 0 = if i = 0 then 1 else 0 := by
    intro i
    have q00 := hQc 0
    have q10 := hQc 1
    have q20 := hQc 2
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at q00 q10 q20
    fin_cases i <;> simp [hRdef, transvection_mul_apply_same, transvection_mul_apply_of_ne, q00,
      q10, q20]
  have hRr : ∀ j, R 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [hRdef, transvection_mul_apply_of_ne _ _ _ _ (by decide)]
    exact hQr j
  have hR11 : R 1 1 = 1 := by
    rw [hRdef, transvection_mul_apply_of_ne _ _ _ _ (by decide)]
    exact hQ11
  have hR21 : R 2 1 = 0 := by
    rw [hRdef]
    simp [transvection_mul_apply_same, hQ11]
  have hRdet : R.det = 1 := by
    rw [hRdef, Matrix.det_mul, det_transvection_of_ne _ _ (by decide), one_mul, hQdet]
  -- step 3: one column operation
  refine ⟨transvection 2 1 (-Q 2 1) * E₁, transvection 1 2 (-R 1 2),
    isWord_mul (isWord_transvection (by decide) _) hE₁, isWord_transvection (by decide) _, ?_⟩
  rw [Matrix.mul_assoc (transvection 2 1 (-Q 2 1)) E₁ P, ← hQdef, ← hRdef]
  have r00 := hRc 0
  have r10 := hRc 1
  have r20 := hRc 2
  have r01 := hRr 1
  have r02 := hRr 2
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at r00 r10 r20 r01 r02
  have hdR := det_block R hRc hRr
  rw [hRdet, hR11, hR21] at hdR
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [mul_transvection_apply_same, mul_transvection_apply_of_ne, r00, r10,
      r20, r01, r02, hR11, hR21]
  all_goals linear_combination -hdR

/-- **Every element of `SL₃(F)` is a product of at most `10` transvections.** -/
theorem sl3_isWord (M : Matrix (Fin 3) (Fin 3) F) (hM : M.det = 1) : IsWord 10 M := by
  have hcol : ∃ i, M i 0 ≠ 0 := by
    by_contra h
    push Not at h
    have : M.det = 0 := by
      rw [Matrix.det_fin_three, h 0, h 1, h 2]
      ring
    rw [this] at hM
    exact zero_ne_one hM
  obtain ⟨E₁, hE₁, hcol'⟩ := exists_word_col M hcol
  set N := E₁ * M with hN
  obtain ⟨hPc, hPr, -⟩ := row_clear N hcol'
  have hdetN : N.det = 1 := by
    obtain ⟨l, -, rfl⟩ := hE₁
    rw [hN, Matrix.det_mul, hM, mul_one]
    clear hN hcol' hPc hPr
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, det_transvection_of_ne _ _ a.1.2, one_mul,
        ih]
  set P := rowOp N with hP
  have hdetP : P.det = 1 := by
    rw [hP, rowOp, Matrix.det_mul, Matrix.det_mul, det_transvection_of_ne _ _ (by decide),
      det_transvection_of_ne _ _ (by decide), mul_one, mul_one, hdetN]
  obtain ⟨E₂, F₂, hE₂, hF₂, hEPF⟩ := block_reduce P hPc hPr hdetP
  -- `E M F = 1` with `E = E₂ E₁`, `F = t₀₁ t₀₂ F₂`
  have hE : IsWord 7 (E₂ * E₁) := isWord_mul hE₂ hE₁
  have hF : IsWord 3 (transvection 0 1 (-N 0 1) * transvection 0 2 (-N 0 2) * F₂) :=
    isWord_mul (isWord_mul (isWord_transvection (by decide) _) (isWord_transvection (by decide) _))
      hF₂
  have hEMF : E₂ * E₁ * M * (transvection 0 1 (-N 0 1) * transvection 0 2 (-N 0 2) * F₂) = 1 := by
    rw [← hEPF, hP, rowOp, hN]
    simp only [Matrix.mul_assoc]
  obtain ⟨Ei, hEi, hEiE⟩ := isWord_inv hE
  obtain ⟨Fi, hFi, hFiF⟩ := isWord_inv hF
  have hFFi : (transvection 0 1 (-N 0 1) * transvection 0 2 (-N 0 2) * F₂) * Fi = 1 :=
    mul_eq_one_comm.mp hFiF
  have : M = Ei * Fi := by
    calc M = Ei * (E₂ * E₁) * M * ((transvection 0 1 (-N 0 1) * transvection 0 2 (-N 0 2) * F₂) * Fi) := by
          rw [hEiE, hFFi, Matrix.one_mul, Matrix.mul_one]
      _ = Ei * (E₂ * E₁ * M * (transvection 0 1 (-N 0 1) * transvection 0 2 (-N 0 2) * F₂)) * Fi := by
          simp only [Matrix.mul_assoc]
      _ = Ei * Fi := by rw [hEMF, Matrix.mul_one]
  rw [this]
  exact isWord_mul hEi hFi

end Flg

end PaperIII
