import P3Heis.Coords

/-!
# The integral Heisenberg group `H₃(ℤ)`: the generators `x^{±1}, y^{±1}` and the commutator `z`

With the unitriangular coordinates `(a, b, c)` of `P3Heis.Coords`: `x^{-1} = (-1, 0, 0)`, `y^{-1} = (0, -1, 0)`,
the commutator `z = [x, y] = (0, 0, 1)`, powers of elements with two vanishing coordinates, `[x^q, y^r] = z^{qr}`,
and the coordinates `(i, j, ij + m)` of `x^i y^j z^m`. The set `T = {x^{±1}, y^{±1}}` is symmetric and generates
`H₃(ℤ)`.
-/

namespace P3Heis

open PaperIII

namespace HeisGrowth

open Coords

theorem ca_hxi : ca hx⁻¹ = -1 := by rw [ca_inv, ca_hx]
theorem cb_hxi : cb hx⁻¹ = 0 := by rw [cb_inv, cb_hx, neg_zero]
theorem cc_hxi : cc hx⁻¹ = 0 := by rw [cc_inv, cc_hx, ca_hx, cb_hx]; ring
theorem ca_hyi : ca hy⁻¹ = 0 := by rw [ca_inv, ca_hy, neg_zero]
theorem cb_hyi : cb hy⁻¹ = -1 := by rw [cb_inv, cb_hy]
theorem cc_hyi : cc hy⁻¹ = 0 := by rw [cc_inv, cc_hy, ca_hy, cb_hy]; ring

/-- The commutator `z = [x, y] = x y x⁻¹ y⁻¹`, with coordinates `(0, 0, 1)`. -/
def hz : heis := hx * hy * hx⁻¹ * hy⁻¹

theorem ca_hz : ca hz = 0 := by
  simp only [hz, ca_mul, ca_hx, ca_hy, ca_hxi, ca_hyi]; ring

theorem cb_hz : cb hz = 0 := by
  simp only [hz, cb_mul, cb_hx, cb_hy, cb_hxi, cb_hyi]; ring

theorem cc_hz : cc hz = 1 := by
  simp only [hz, cc_mul, ca_mul, ca_hx, ca_hy, ca_hxi, cb_hy, cb_hxi, cb_hyi, cc_hx, cc_hy, cc_hxi,
    cc_hyi]
  ring

theorem pow_typeA {g : heis} (hB : cb g = 0) (hC : cc g = 0) (n : ℕ) :
    ca (g ^ n) = n * ca g ∧ cb (g ^ n) = 0 ∧ cc (g ^ n) = 0 := by
  induction n with
  | zero => simp [ca_one, cb_one, cc_one]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, ca_mul, h1]; push_cast; ring
    · rw [pow_succ, cb_mul, h2, hB]; ring
    · rw [pow_succ, cc_mul, h3, hC, hB]; ring

theorem pow_typeB {g : heis} (hA : ca g = 0) (hC : cc g = 0) (n : ℕ) :
    ca (g ^ n) = 0 ∧ cb (g ^ n) = n * cb g ∧ cc (g ^ n) = 0 := by
  induction n with
  | zero => simp [ca_one, cb_one, cc_one]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, ca_mul, h1, hA]; ring
    · rw [pow_succ, cb_mul, h2]; push_cast; ring
    · rw [pow_succ, cc_mul, h3, hC, h1]; ring

theorem pow_typeC {g : heis} (hA : ca g = 0) (hB : cb g = 0) (n : ℕ) :
    ca (g ^ n) = 0 ∧ cb (g ^ n) = 0 ∧ cc (g ^ n) = n * cc g := by
  induction n with
  | zero => simp [ca_one, cb_one, cc_one]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, ca_mul, h1, hA]; ring
    · rw [pow_succ, cb_mul, h2, hB]; ring
    · rw [pow_succ, cc_mul, h3, h1]; push_cast; ring

/-- `[x^q, y^r] = z^{qr}`. -/
theorem comm_pow (q r : ℕ) : hx ^ q * hy ^ r * hx⁻¹ ^ q * hy⁻¹ ^ r = hz ^ (q * r) := by
  obtain ⟨x1, x2, x3⟩ := pow_typeA cb_hx cc_hx q
  obtain ⟨u1, u2, u3⟩ := pow_typeA cb_hxi cc_hxi q
  obtain ⟨y1, y2, y3⟩ := pow_typeB ca_hy cc_hy r
  obtain ⟨v1, v2, v3⟩ := pow_typeB ca_hyi cc_hyi r
  obtain ⟨z1, z2, z3⟩ := pow_typeC ca_hz cb_hz (q * r)
  apply heis_ext
  · simp only [ca_mul, x1, u1, y1, v1, z1, ca_hx, ca_hxi]; ring
  · simp only [cb_mul, x2, u2, y2, v2, z2, cb_hy, cb_hyi]; ring
  · simp only [cc_mul, ca_mul, x1, x3, u1, u2, u3, y1, y2, y3, v2, v3, z3, ca_hx, ca_hxi, cb_hy, cb_hyi,
      cc_hz]
    push_cast; ring

/-- The coordinates of `x^i y^j z^m` are `(i, j, ij + m)`. -/
theorem coord_elem (i j m : ℕ) :
    ca (hx ^ i * hy ^ j * hz ^ m) = i ∧ cb (hx ^ i * hy ^ j * hz ^ m) = j ∧
      cc (hx ^ i * hy ^ j * hz ^ m) = i * j + m := by
  obtain ⟨x1, x2, x3⟩ := pow_typeA cb_hx cc_hx i
  obtain ⟨y1, y2, y3⟩ := pow_typeB ca_hy cc_hy j
  obtain ⟨z1, z2, z3⟩ := pow_typeC ca_hz cb_hz m
  refine ⟨?_, ?_, ?_⟩
  · simp only [ca_mul, x1, y1, z1, ca_hx]; ring
  · simp only [cb_mul, x2, y2, z2, cb_hy]; ring
  · simp only [cc_mul, ca_mul, x1, x3, y1, y2, y3, z2, z3, ca_hx, cb_hy, cc_hz]; ring

/-! ### The generating set `T` -/

theorem mem_heisT {t : heis} : t ∈ heisT ↔ t = hx ∨ t = hx⁻¹ ∨ t = hy ∨ t = hy⁻¹ := by
  simp [heisT]

theorem hx_mem : hx ∈ heisT := mem_heisT.mpr (Or.inl rfl)
theorem hxi_mem : hx⁻¹ ∈ heisT := mem_heisT.mpr (Or.inr (Or.inl rfl))
theorem hy_mem : hy ∈ heisT := mem_heisT.mpr (Or.inr (Or.inr (Or.inl rfl)))
theorem hyi_mem : hy⁻¹ ∈ heisT := mem_heisT.mpr (Or.inr (Or.inr (Or.inr rfl)))

theorem heisT_inv : ∀ t ∈ heisT, t⁻¹ ∈ heisT := by
  intro t ht
  rw [mem_heisT] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl <;> simp

theorem gen_coord {t : heis} (ht : t ∈ heisT) : |ca t| ≤ 1 ∧ |cb t| ≤ 1 ∧ cc t = 0 := by
  rcases mem_heisT.mp ht with rfl | rfl | rfl | rfl
  · rw [ca_hx, cb_hx, cc_hx]; norm_num
  · rw [ca_hxi, cb_hxi, cc_hxi]; norm_num
  · rw [ca_hy, cb_hy, cc_hy]; norm_num
  · rw [ca_hyi, cb_hyi, cc_hyi]; norm_num

theorem gen_ne_one {t : heis} (ht : t ∈ heisT) : t ≠ 1 := by
  rintro rfl
  rcases mem_heisT.mp ht with h | h | h | h
  · have := congrArg ca h; rw [ca_one, ca_hx] at this; exact absurd this (by norm_num)
  · have := congrArg ca h; rw [ca_one, ca_hxi] at this; exact absurd this (by norm_num)
  · have := congrArg cb h; rw [cb_one, cb_hy] at this; exact absurd this (by norm_num)
  · have := congrArg cb h; rw [cb_one, cb_hyi] at this; exact absurd this (by norm_num)

theorem heisT_closure : Subgroup.closure (heisT : Set heis) = ⊤ := by
  have h : Subgroup.closure
      (((↑) : heis → Matrix.SpecialLinearGroup (Fin 3) ℤ) ⁻¹' {heisX, heisY}) = ⊤ :=
    Subgroup.closure_closure_coe_preimage
  refine eq_top_iff.mpr (h.symm.le.trans (Subgroup.closure_mono ?_))
  rintro g (hg | hg)
  · exact Finset.mem_coe.mpr (mem_heisT.mpr (Or.inl (Subtype.ext hg)))
  · exact Finset.mem_coe.mpr (mem_heisT.mpr (Or.inr (Or.inr (Or.inl (Subtype.ext hg)))))

end HeisGrowth

end P3Heis
