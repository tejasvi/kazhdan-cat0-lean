import P3Heis.Spec
/-!
# Coordinates on the integral Heisenberg group `H₃(ℤ)`

Every element of `heis = ⟨x, y⟩ ⊆ SL_3(ℤ)` is upper unitriangular (`isUT_of_mem`: the upper
unitriangular matrices form a subgroup containing `x = 1 + E_{12}` and `y = 1 + E_{23}`). Writing
`g = [[1, a, c], [0, 1, b], [0, 0, 1]]` with `a = ca g`, `b = cb g`, `c = cc g`, the group law is
`(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')` (`ca_mul`, `cb_mul`, `cc_mul`), and an
element is determined by its coordinates (`heis_ext`).
-/

namespace P3Heis

open Matrix

namespace Coords

/-- An upper unitriangular `3 × 3` integer matrix. -/
def IsUT (g : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 2 2 = 1 ∧ g 1 0 = 0 ∧ g 2 0 = 0 ∧ g 2 1 = 0

theorem isUT_mul {g h : Matrix (Fin 3) (Fin 3) ℤ} (hg : IsUT g) (hh : IsUT h) : IsUT (g * h) := by
  obtain ⟨g00, g11, g22, g10, g20, g21⟩ := hg
  obtain ⟨h00, h11, h22, h10, h20, h21⟩ := hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_apply, Fin.sum_univ_three, g00, g11, g22, g10, g20, g21, h00, h11, h22, h10, h20,
      h21] <;> ring

theorem isUT_one : IsUT (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [one_apply]

theorem isUT_adjugate {g : Matrix (Fin 3) (Fin 3) ℤ} (hg : IsUT g) : IsUT (adjugate g) := by
  obtain ⟨g00, g11, g22, g10, g20, g21⟩ := hg
  rw [adjugate_fin_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [g00, g11, g22, g10, g20, g21]

/-- The upper unitriangular subgroup of `SL_3(ℤ)`. -/
def utSub : Subgroup (SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {g | IsUT (g : Matrix (Fin 3) (Fin 3) ℤ)}
  mul_mem' {_ _} hg hh := isUT_mul hg hh
  one_mem' := isUT_one
  inv_mem' {_} hg := isUT_adjugate hg

theorem heis_le_utSub : heis ≤ utSub := by
  rw [heis, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · show IsUT (transvection 0 1 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [transvection, one_apply]
  · show IsUT (transvection 1 2 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [transvection, one_apply]

/-- The matrix of an element of `H₃(ℤ)`. -/
def mat (g : heis) : Matrix (Fin 3) (Fin 3) ℤ :=
  ((g : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)

/-- **Every element of `H₃(ℤ)` is upper unitriangular.** -/
theorem isUT_of_mem (g : heis) : IsUT (mat g) := heis_le_utSub g.2

theorem mat_mul (g h : heis) : mat (g * h) = mat g * mat h := rfl

theorem mat_one : mat 1 = 1 := rfl

/-- The coordinate `a` (entry `(1,2)` in the paper's indexing). -/
def ca (g : heis) : ℤ := mat g 0 1

/-- The coordinate `b` (entry `(2,3)`). -/
def cb (g : heis) : ℤ := mat g 1 2

/-- The coordinate `c` (entry `(1,3)`). -/
def cc (g : heis) : ℤ := mat g 0 2

theorem ca_mul (g h : heis) : ca (g * h) = ca g + ca h := by
  obtain ⟨g00, -, -, -, -, -⟩ := isUT_of_mem g
  obtain ⟨-, h11, -, -, -, h21⟩ := isUT_of_mem h
  simp only [ca, mat_mul, mul_apply, Fin.sum_univ_three, g00, h11, h21]
  ring

theorem cb_mul (g h : heis) : cb (g * h) = cb g + cb h := by
  obtain ⟨-, g11, -, g10, -, -⟩ := isUT_of_mem g
  obtain ⟨-, -, h22, -, -, -⟩ := isUT_of_mem h
  simp only [cb, mat_mul, mul_apply, Fin.sum_univ_three, g11, g10, h22]
  ring

theorem cc_mul (g h : heis) : cc (g * h) = cc g + cc h + ca g * cb h := by
  obtain ⟨g00, -, -, -, -, -⟩ := isUT_of_mem g
  obtain ⟨-, -, h22, -, -, -⟩ := isUT_of_mem h
  simp only [cc, ca, cb, mat_mul, mul_apply, Fin.sum_univ_three, g00, h22]
  ring

theorem ca_one : ca 1 = 0 := by simp [ca, mat_one, one_apply]

theorem cb_one : cb 1 = 0 := by simp [cb, mat_one, one_apply]

theorem cc_one : cc 1 = 0 := by simp [cc, mat_one, one_apply]

theorem ca_inv (g : heis) : ca g⁻¹ = -ca g := by
  have h := ca_mul g⁻¹ g
  rw [inv_mul_cancel, ca_one] at h
  linarith

theorem cb_inv (g : heis) : cb g⁻¹ = -cb g := by
  have h := cb_mul g⁻¹ g
  rw [inv_mul_cancel, cb_one] at h
  linarith

theorem cc_inv (g : heis) : cc g⁻¹ = -cc g + ca g * cb g := by
  have h := cc_mul g⁻¹ g
  rw [inv_mul_cancel, cc_one, ca_inv] at h
  linarith

theorem mat_hx : mat hx = transvection 0 1 1 := rfl

theorem mat_hy : mat hy = transvection 1 2 1 := rfl

theorem ca_hx : ca hx = 1 := by simp [ca, mat_hx, transvection, one_apply]

theorem cb_hx : cb hx = 0 := by simp [cb, mat_hx, transvection, one_apply]

theorem cc_hx : cc hx = 0 := by simp [cc, mat_hx, transvection, one_apply]

theorem ca_hy : ca hy = 0 := by simp [ca, mat_hy, transvection, one_apply]

theorem cb_hy : cb hy = 1 := by simp [cb, mat_hy, transvection, one_apply]

theorem cc_hy : cc hy = 0 := by simp [cc, mat_hy, transvection, one_apply]

/-- An element of `H₃(ℤ)` is determined by its coordinates. -/
theorem heis_ext {g h : heis} (ha : ca g = ca h) (hb : cb g = cb h) (hc : cc g = cc h) : g = h := by
  obtain ⟨g00, g11, g22, g10, g20, g21⟩ := isUT_of_mem g
  obtain ⟨h00, h11, h22, h10, h20, h21⟩ := isUT_of_mem h
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change mat g i j = mat h i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact ha | exact hb | exact hc
    | exact g00.trans h00.symm | exact g11.trans h11.symm | exact g22.trans h22.symm
    | exact g10.trans h10.symm | exact g20.trans h20.symm | exact g21.trans h21.symm

end Coords

end P3Heis
