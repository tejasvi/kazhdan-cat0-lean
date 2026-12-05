import PaperIII.Defs.Misc
/-!
# Steinberg groups and the abstract word algebra (main.tex §3.8, Theorem A′)

Definitions used by the named hypotheses of `Hypotheses/Aprime.lean` and the statements of
`Statements/Aprime.lean`.

* `eU h r`: the elementary matrix `e_ij(r) = 1 + r E_ij ∈ GL_n(B) = (M_n(B))ˣ`, `i ≠ j`, over
  an arbitrary unital ring `B` (main.tex l.443).
* `St n B`: the Steinberg group (main.tex l.438–442), the group presented by generators
  `x_ij(a)`, `a ∈ B`, `1 ≤ i ≠ j ≤ n`, and the relations
  `x_ij(a) x_ij(b) = x_ij(a+b)`, `[x_ij(a), x_lt(b)] = 1` (`j ≠ l`, `i ≠ t`),
  `[x_ij(a), x_jt(b)] = x_it(ab)` (`i, j, t` distinct), with `[X,Y] = XYX⁻¹Y⁻¹` (Mathlib's
  `⁅X, Y⁆`). Indices run over `Fin n` (`0, …, n-1` instead of `1, …, n`).
* `stPi`: the surjection `π : St_n(B) → EL_n(B) ≤ GL_n(B)`, `x_ij(a) ↦ e_ij(a)`; `stJ n B` is its
  kernel `J_n(B)`. `St.map f`: the map induced by a ring homomorphism `f`.
* Word algebra: an algebra `R` with a class map `cls : FreeMonoid X →* R` from words in the
  letters `X`; `Rge cls d` is `R_{≥d}`, `redGe cls d : R → R/R_{≥d}`, and `Delta2 cls` is `Δ₂`.
-/

namespace PaperIII

open Matrix

open scoped commutatorElement

section Elementary

variable {n : ℕ} {B : Type*} [Ring B]

theorem single_mul_single_ne' {i j : Fin n} (h : i ≠ j) (a b : B) :
    single i j a * single i j b = 0 :=
  single_mul_single_of_ne a i j i h.symm b

/-- The elementary matrix `e_ij(r) = 1 + r E_ij` (`i ≠ j`) as an element of
`GL_n(B) = (M_n(B))ˣ`, for any unital ring `B`. -/
def eU {i j : Fin n} (h : i ≠ j) (r : B) : (Matrix (Fin n) (Fin n) B)ˣ where
  val := 1 + single i j r
  inv := 1 + single i j (-r)
  val_inv := by
    have e : single i j r * single i j (-r) = 0 := single_mul_single_ne' h _ _
    calc (1 + single i j r) * (1 + single i j (-r))
        = 1 + (single i j r + single i j (-r)) + single i j r * single i j (-r) := by noncomm_ring
      _ = 1 := by rw [e, ← single_add, add_neg_cancel, single_zero, add_zero, add_zero]
  inv_val := by
    have e : single i j (-r) * single i j r = 0 := single_mul_single_ne' h _ _
    calc (1 + single i j (-r)) * (1 + single i j r)
        = 1 + (single i j (-r) + single i j r) + single i j (-r) * single i j r := by noncomm_ring
      _ = 1 := by rw [e, ← single_add, neg_add_cancel, single_zero, add_zero, add_zero]

@[simp] theorem eU_val {i j : Fin n} (h : i ≠ j) (r : B) :
    ((eU h r : (Matrix (Fin n) (Fin n) B)ˣ) : Matrix (Fin n) (Fin n) B) = 1 + single i j r := rfl

theorem eU_mul {i j : Fin n} (h : i ≠ j) (a b : B) : eU h a * eU h b = eU h (a + b) := by
  ext : 1
  simp only [Units.val_mul, eU_val]
  calc (1 + single i j a) * (1 + single i j b)
      = 1 + (single i j a + single i j b) + single i j a * single i j b := by noncomm_ring
    _ = 1 + single i j (a + b) := by rw [single_mul_single_ne' h, add_zero, ← single_add]

@[simp] theorem eU_zero {i j : Fin n} (h : i ≠ j) : eU h (0 : B) = 1 := by
  ext : 1
  simp

theorem eU_neg {i j : Fin n} (h : i ≠ j) (a : B) : eU h (-a) = (eU h a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, eU_mul, neg_add_cancel, eU_zero]

/-- `e_ij(a)` and `e_lt(b)` commute if `j ≠ l` and `i ≠ t`. -/
theorem eU_commute {i j l t : Fin n} (hij : i ≠ j) (hlt : l ≠ t) (hjl : j ≠ l) (hit : i ≠ t)
    (a b : B) : eU hij a * eU hlt b = eU hlt b * eU hij a := by
  ext : 1
  simp only [Units.val_mul, eU_val]
  have e1 : single i j a * single l t b = 0 := single_mul_single_of_ne a i j l hjl b
  have e2 : single l t b * single i j a = 0 := single_mul_single_of_ne b l t i (Ne.symm hit) a
  calc (1 + single i j a) * (1 + single l t b)
      = 1 + single i j a + single l t b + single i j a * single l t b := by noncomm_ring
    _ = 1 + single l t b + single i j a + single l t b * single i j a := by rw [e1, e2]; abel
    _ = (1 + single l t b) * (1 + single i j a) := by noncomm_ring

/-- `[e_ij(a), e_jt(b)] = e_it(ab)` for distinct `i, j, t`. -/
theorem eU_commutator {i j t : Fin n} (hij : i ≠ j) (hjt : j ≠ t) (hit : i ≠ t) (a b : B) :
    ⁅eU hij a, eU hjt b⁆ = eU hit (a * b) := by
  have key : eU hij a * eU hjt b = eU hit (a * b) * eU hjt b * eU hij a := by
    ext : 1
    simp only [Units.val_mul, eU_val]
    have e0 : single i j a * single j t b = single i t (a * b) := single_mul_single_same a i j t b
    have e1 : single i t (a * b) * single j t b = 0 :=
      single_mul_single_of_ne (a * b) i t j (Ne.symm hjt) b
    have e2 : single i t (a * b) * single i j a = 0 :=
      single_mul_single_of_ne (a * b) i t i (Ne.symm hit) a
    have e3 : single j t b * single i j a = 0 := single_mul_single_of_ne b j t i (Ne.symm hit) a
    calc (1 + single i j a) * (1 + single j t b)
        = 1 + single i j a + single j t b + single i j a * single j t b := by noncomm_ring
      _ = 1 + single i t (a * b) + single j t b + single i j a + single i t (a * b) * single j t b
          + single i t (a * b) * single i j a + single j t b * single i j a
          + single i t (a * b) * single j t b * single i j a := by
        rw [e0, e1, e2, e3, zero_mul]; abel
      _ = (1 + single i t (a * b)) * (1 + single j t b) * (1 + single i j a) := by noncomm_ring
  rw [commutatorElement_def, key]
  group

/-- `z_ij(a,c) = e_ji(c) e_ij(a) e_ji(-c)` (main.tex l.498). -/
def zU {i j : Fin n} (h : i ≠ j) (a c : B) : (Matrix (Fin n) (Fin n) B)ˣ :=
  eU h.symm c * eU h a * eU h.symm (-c)

variable (n B) in
/-- `EL_n(B,K)` (main.tex l.498): the normal closure of `{e_ij(a) : a ∈ K}` in `EL_n(B)`, i.e. the
subgroup of `GL_n(B)` generated by the conjugates `g e_ij(a) g⁻¹` with `g ∈ EL_n(B)` and `a ∈ K`.
(`EL_n(B)` is `ELn n B`, generated by the `1 + r E_ij`, `i ≠ j`.) -/
def ELrel (K : TwoSidedIdeal B) : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
  Subgroup.closure {x | ∃ g ∈ ELn n B, ∃ (i j : Fin n) (h : i ≠ j) (a : B), a ∈ K ∧
    x = g * eU h a * g⁻¹}

end Elementary

section Steinberg

variable (n : ℕ) (B : Type*) [Ring B]

/-- The relators of the Steinberg group `St_n(B)` (main.tex l.440–441), on the generators
`x_ij(a) = (⟨(i,j), i ≠ j⟩, a)`. -/
def stRels : Set (FreeGroup (OffDiag n × B)) :=
  {r | ∃ (ij : OffDiag n) (a b : B),
      r = FreeGroup.of (ij, a) * FreeGroup.of (ij, b) * (FreeGroup.of (ij, a + b))⁻¹} ∪
  {r | ∃ (ij lt : OffDiag n) (a b : B), ij.1.2 ≠ lt.1.1 ∧ ij.1.1 ≠ lt.1.2 ∧
      r = ⁅FreeGroup.of (ij, a), FreeGroup.of (lt, b)⁆} ∪
  {r | ∃ (i j t : Fin n) (hij : i ≠ j) (hjt : j ≠ t) (hit : i ≠ t) (a b : B),
      r = ⁅FreeGroup.of ((⟨(i, j), hij⟩ : OffDiag n), a), FreeGroup.of ((⟨(j, t), hjt⟩ : OffDiag n), b)⁆ *
        (FreeGroup.of ((⟨(i, t), hit⟩ : OffDiag n), a * b))⁻¹}

/-- The Steinberg group `St_n(B)` (main.tex l.438). -/
abbrev St : Type _ := PresentedGroup (stRels n B)

variable {n B}

/-- The generator `x_ij(a)` of `St_n(B)`. -/
def St.x {i j : Fin n} (h : i ≠ j) (a : B) : St n B := PresentedGroup.of ((⟨(i, j), h⟩ : OffDiag n), a)

theorem St.x_mul {i j : Fin n} (h : i ≠ j) (a b : B) : St.x h a * St.x h b = St.x h (a + b) := by
  have := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := stRels n B)
    (x := FreeGroup.of ((⟨(i, j), h⟩ : OffDiag n), a) * FreeGroup.of ((⟨(i, j), h⟩ : OffDiag n), b))
    (y := FreeGroup.of ((⟨(i, j), h⟩ : OffDiag n), a + b))
    (Or.inl (Or.inl ⟨⟨(i, j), h⟩, a, b, rfl⟩))
  rw [map_mul] at this
  exact this

@[simp] theorem St.x_zero {i j : Fin n} (h : i ≠ j) : St.x h (0 : B) = 1 := by
  have := St.x_mul h (0 : B) 0
  rw [add_zero] at this
  exact left_eq_mul.mp this.symm

theorem St.x_neg {i j : Fin n} (h : i ≠ j) (a : B) : St.x h (-a) = (St.x h a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, St.x_mul, neg_add_cancel, St.x_zero]

theorem St.x_commute {i j l t : Fin n} (hij : i ≠ j) (hlt : l ≠ t) (hjl : j ≠ l) (hit : i ≠ t)
    (a b : B) : St.x hij a * St.x hlt b = St.x hlt b * St.x hij a := by
  have := PresentedGroup.one_of_mem (rels := stRels n B)
    (x := ⁅FreeGroup.of ((⟨(i, j), hij⟩ : OffDiag n), a), FreeGroup.of ((⟨(l, t), hlt⟩ : OffDiag n), b)⁆)
    (Or.inl (Or.inr ⟨⟨(i, j), hij⟩, ⟨(l, t), hlt⟩, a, b, hjl, hit, rfl⟩))
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
  exact this

theorem St.x_commutator {i j t : Fin n} (hij : i ≠ j) (hjt : j ≠ t) (hit : i ≠ t) (a b : B) :
    ⁅St.x hij a, St.x hjt b⁆ = St.x hit (a * b) := by
  have := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := stRels n B)
    (x := ⁅FreeGroup.of ((⟨(i, j), hij⟩ : OffDiag n), a), FreeGroup.of ((⟨(j, t), hjt⟩ : OffDiag n), b)⁆)
    (y := FreeGroup.of ((⟨(i, t), hit⟩ : OffDiag n), a * b))
    (Or.inr ⟨i, j, t, hij, hjt, hit, a, b, rfl⟩)
  rw [map_commutatorElement] at this
  exact this

theorem stRels_lift_eq_one {G : Type*} [Group G] (f : OffDiag n × B → G)
    (h1 : ∀ (ij : OffDiag n) (a b : B), f (ij, a) * f (ij, b) = f (ij, a + b))
    (h2 : ∀ (ij lt : OffDiag n) (a b : B), ij.1.2 ≠ lt.1.1 → ij.1.1 ≠ lt.1.2 →
      f (ij, a) * f (lt, b) = f (lt, b) * f (ij, a))
    (h3 : ∀ (i j t : Fin n) (hij : i ≠ j) (hjt : j ≠ t) (hit : i ≠ t) (a b : B),
      ⁅f (⟨(i, j), hij⟩, a), f (⟨(j, t), hjt⟩, b)⁆ = f (⟨(i, t), hit⟩, a * b)) :
    ∀ r ∈ stRels n B, FreeGroup.lift f r = 1 := by
  rintro r ((⟨ij, a, b, rfl⟩ | ⟨ij, lt, a, b, h, h', rfl⟩) | ⟨i, j, t, hij, hjt, hit, a, b, rfl⟩)
  · simp [h1]
  · rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_mul_comm]
    exact h2 ij lt a b h h'
  · rw [map_mul, map_commutatorElement, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, h3 i j t hij hjt hit a b, mul_inv_cancel]

variable (n B)

/-- `π : St_n(B) → GL_n(B)`, `x_ij(a) ↦ e_ij(a)` (main.tex l.443). -/
def stPi : St n B →* (Matrix (Fin n) (Fin n) B)ˣ :=
  PresentedGroup.toGroup (f := fun g : OffDiag n × B => eU g.1.2 g.2)
    (stRels_lift_eq_one _ (fun _ a b => eU_mul _ a b)
      (fun _ _ a b h h' => eU_commute _ _ h h' a b)
      (fun _ _ _ hij hjt hit a b => eU_commutator hij hjt hit a b))

/-- `J_n(B) = ker π` (main.tex l.443). -/
def stJ : Subgroup (St n B) := (stPi n B).ker

variable {n B}

@[simp] theorem stPi_x {i j : Fin n} (h : i ≠ j) (a : B) : stPi n B (St.x h a) = eU h a :=
  PresentedGroup.toGroup.of _

/-- The map `St_n(B) → St_n(B')` induced by a ring homomorphism `f : B → B'`. -/
def St.map {B' : Type*} [Ring B'] (f : B →+* B') : St n B →* St n B' :=
  PresentedGroup.toGroup (f := fun g : OffDiag n × B => St.x g.1.2 (f g.2))
    (stRels_lift_eq_one _ (fun _ a b => by rw [St.x_mul, map_add])
      (fun _ _ a b h h' => St.x_commute _ _ h h' _ _)
      (fun _ _ _ hij hjt hit a b => by rw [St.x_commutator hij hjt hit, map_mul]))

@[simp] theorem St.map_x {B' : Type*} [Ring B'] (f : B →+* B') {i j : Fin n} (h : i ≠ j) (a : B) :
    St.map f (St.x h a) = St.x h (f a) :=
  PresentedGroup.toGroup.of _

theorem St.closure_x : Subgroup.closure {g : St n B | ∃ (i j : Fin n) (h : i ≠ j) (a : B),
    g = St.x h a} = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨⟨⟨⟨i, j⟩, h⟩, a⟩, rfl⟩
  exact ⟨i, j, h, a, rfl⟩

end Steinberg

section WordAlgebra

variable {R : Type*} [Ring R] {X : Type*} (cls : FreeMonoid X →* R)

/-- `R_{≥d}`: the two-sided ideal generated by the classes of words of length `≥ d`. Under (S1)
it equals `⊕_{e ≥ d} R_e`, the `F₂`-span of these classes (main.tex l.445). -/
def Rge (d : ℕ) : TwoSidedIdeal R :=
  TwoSidedIdeal.span {r | ∃ w : FreeMonoid X, d ≤ w.length ∧ cls w = r}

/-- The quotient ring `R / R_{≥d}`. -/
abbrev RmodGe (d : ℕ) : Type _ := (Rge cls d).ringCon.Quotient

/-- The quotient map `R → R / R_{≥d}`. -/
def redGe (d : ℕ) : R →+* RmodGe cls d := (Rge cls d).ringCon.mk'

/-- `Δ₂` (main.tex (S5)): the kernel of the map `Δ = St_12(R) → St_12(R/R_{≥1})` induced by
`R → R/R_{≥1}` (`R/R_{≥1} = F₂` under (S1)). -/
def Delta2 : Subgroup (St 12 R) := (St.map (redGe cls 1)).ker

end WordAlgebra

end PaperIII
