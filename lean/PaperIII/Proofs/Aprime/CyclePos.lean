import PaperIII.Defs.Aprime
/-!
# Positions along the cycle `Z_L` (main.tex l.467, l.478)

The coordinates `(i,s) ∈ Fin 12 × ℤ/L` are numbered `cidx (i,s) = 12·s + i ∈ [0, 12L)`, so that
every link raises the number by one, except the link `(11, L-1) → (0, 0)`. If the link out of
`c₀` is removed, numbering the coordinates from its head `linkNext c₀` (`chgt c₀`) makes every
other link go up by one (`chgt_linkNext`): "number the coordinates `c' = c_0, …, c_{12L-1} = c`
along `Z_L`" (main.tex l.478).
-/

set_option linter.unusedSectionVars false

namespace PaperIII.Aprime

open PaperIII

variable {L : ℕ} [NeZero L]

/-- The number of the coordinate `(i,s)` along the cycle from `(0,0)`. -/
def cidx (c : Fin 12 × ZMod L) : ℕ := 12 * c.2.val + c.1.val

theorem cidx_lt (c : Fin 12 × ZMod L) : cidx c < 12 * L := by
  have h1 := c.1.isLt
  have h2 := ZMod.val_lt c.2
  unfold cidx
  omega

theorem cidx_injective : Function.Injective (cidx (L := L)) := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  have h1 := i.isLt
  have h2 := i'.isLt
  simp only [cidx] at h
  have hi : i.val = i'.val := by omega
  have hs : s.val = s'.val := by omega
  exact Prod.ext (Fin.ext hi) (ZMod.val_injective L hs)

theorem linkNext_injective : Function.Injective (linkNext L) := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  simp only [linkNext, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hi : i = i' := add_right_cancel h1
  subst hi
  by_cases h11 : i = 11
  · simp only [h11, ↓reduceIte] at h2
    exact Prod.ext rfl (add_right_cancel h2)
  · simp only [h11, ↓reduceIte] at h2
    exact Prod.ext rfl h2

theorem zmod_val_add_one (s : ZMod L) :
    (s.val + 1 < L ∧ (s + 1).val = s.val + 1) ∨ (s.val + 1 = L ∧ (s + 1).val = 0) := by
  have hs := ZMod.val_lt s
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
  rcases Nat.lt_or_ge (s.val + 1) L with h | h
  · left
    have h1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt h]
    exact ⟨h, rfl⟩
  · right
    have he : s.val + 1 = L := by omega
    refine ⟨he, ?_⟩
    rcases Nat.lt_or_ge 1 L with h' | h'
    · rw [Nat.mod_eq_of_lt h', he, Nat.mod_self]
    · have hL1 : L = 1 := by omega
      subst hL1
      simp [Nat.mod_one]

theorem cidx_linkNext (c : Fin 12 × ZMod L) :
    cidx (linkNext L c) = cidx c + 1 ∨ (cidx c + 1 = 12 * L ∧ cidx (linkNext L c) = 0) := by
  obtain ⟨i, s⟩ := c
  have hi := i.isLt
  by_cases h11 : i = 11
  · subst h11
    have e : linkNext L ((11 : Fin 12), s) = (0, s + 1) := by simp only [linkNext, ↓reduceIte]; rfl
    rw [e]
    simp only [cidx]
    rcases zmod_val_add_one s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h2]; show 12 * (s.val + 1) + 0 = 12 * s.val + 11 + 1; ring
    · right; rw [h2]; refine ⟨?_, rfl⟩; show 12 * s.val + 11 + 1 = 12 * L; omega
  · left
    have hv : i.val ≠ 11 := fun hv => h11 (Fin.ext hv)
    have e : linkNext L (i, s) = (i + 1, s) := by simp only [linkNext, h11, ↓reduceIte]
    rw [e]
    simp only [cidx]
    have : (i + 1).val = i.val + 1 := by
      rw [Fin.val_add]; show (i.val + 1) % 12 = i.val + 1; omega
    rw [this]; ring

/-- The position along `Z_L` counted from the head of the link out of `c₀`. -/
def chgt (c₀ c : Fin 12 × ZMod L) : ℕ :=
  if cidx (linkNext L c₀) ≤ cidx c then cidx c - cidx (linkNext L c₀)
  else cidx c + 12 * L - cidx (linkNext L c₀)

/-- Every link other than the one out of `c₀` raises `chgt c₀` by one. -/
theorem chgt_linkNext (c₀ c : Fin 12 × ZMod L) (hc : c ≠ c₀) :
    chgt c₀ (linkNext L c) = chgt c₀ c + 1 := by
  have hne : cidx (linkNext L c) ≠ cidx (linkNext L c₀) := fun h =>
    hc (linkNext_injective (cidx_injective h))
  have h1 := cidx_lt c
  have h2 := cidx_lt (linkNext L c₀)
  have h3 := cidx_lt (linkNext L c)
  unfold chgt
  rcases cidx_linkNext c with h | ⟨h, h'⟩
  · rw [h] at hne ⊢
    split_ifs <;> omega
  · rw [h'] at hne ⊢
    split_ifs <;> omega

end PaperIII.Aprime
