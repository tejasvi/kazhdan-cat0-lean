import PaperIII.Proofs.Algebra.ShiftFlag
/-!
# Theorem 6.1 (the shift-flag theorem, main.tex l.731–756)

`thm_shiftflag : stmt_thm_shiftflag`: `shiftflag_core` with `G = G_W` (`imageELRep`, transitive on
`Wⁿ ∖ 0` by `imageEL_transitive`), the generators `e_ij(±r)` (`T = r·`), the fixing generators
`r ∈ X₀`, and `V' = Wⁿ`. If `φ = 0` the bound is `0` and the identity holds trivially (Lean's
`x / 0 = 0`).
-/

namespace PaperIII

open Module L3

attribute [local instance] L3.imageEL_finite

theorem avg_prod_fst' {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ) :
    avg (fun p : α × β => f p.1) = avg f := by
  rw [Flg.avg_eq_sum, Flg.avg_eq_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.mul_sum]
  have : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

open Classical in
/-- `𝔼_{(i,j), r, ±} [r ∉ X₀] = |X ∖ X₀| / |X|`. -/
theorem avg_indicator_elemFamily {R : Type*} (n : ℕ) (hn : 2 ≤ n) (X X₀ : Finset R)
    (hX₀ : X₀ ⊆ X) :
    avg (fun a : OffDiag n × X × Bool => if (a.2.1 : R) ∈ X₀ then (0 : ℝ) else 1) =
      ((X.card - X₀.card : ℕ) : ℝ) / X.card := by
  have hne : Nonempty (OffDiag n) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  rw [Flg.avg_prod_snd (α := OffDiag n) (β := X × Bool)
    (fun b : X × Bool => if (b.1 : R) ∈ X₀ then (0 : ℝ) else 1)]
  rw [avg_prod_fst' (α := X) (β := Bool) (fun r : X => if (r : R) ∈ X₀ then (0 : ℝ) else 1)]
  rw [Flg.avg_eq_sum, Fintype.card_coe,
    Finset.sum_coe_sort X (fun r => if r ∈ X₀ then (0 : ℝ) else 1)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : X.filter (fun r => r ∉ X₀) = X \ X₀ := by
    ext r
    simp
  rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hX₀]

/-- **Theorem 6.1** (shift-flag theorem, main.tex l.731–735). -/
theorem thm_shiftflag : stmt_thm_shiftflag := by
  intro k _ _ R _ _ X h1X hX n hn W _ _ _ _ _ hW hD P hPdim hPmono hshift D X₀ φ q bound
  classical
  have hn2 : 2 ≤ n := by omega
  have hX₀ : X₀ ⊆ X := Finset.filter_subset _ _
  have hφ0 : 0 ≤ φ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hD1 : (D : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  rcases hφ0.lt_or_eq with hφpos | hφz
  · refine ⟨?_, ?_⟩
    · -- the bound, from the shift-flag core
      have hmem : ∀ a : OffDiag n × X × Bool, ∀ c < finrank k W, ∀ w ∈ P c,
          Module.toModuleEnd k (S := R) W
            (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)) w ∈ P (c + 1) := by
        intro a c hc w hw
        have h := hshift (a.2.1 : R) a.2.1.2 c hc w hw
        by_cases hε : a.2.2 <;> simp [hε, h]
      have hfix : ∀ a : OffDiag n × X × Bool, (a.2.1 : R) ∈ X₀ → ∀ c ≤ finrank k W, ∀ w ∈ P c,
          Module.toModuleEnd k (S := R) W
            (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)) w ∈ P c := by
        intro a ha c hc w hw
        have h := (Finset.mem_filter.mp ha).2 c hc w hw
        by_cases hε : a.2.2 <;> simp [hε, h]
      have hcore := shiftflag_core (k := k) (W := W) (P := P) (G := imageEL k R W n)
        (I := OffDiag n × X × Bool) n hn2 hD hPdim hPmono (imageELRep k R W n)
        (imageELRep_transitive hn2) (elemFamily X) (fun a => a.1)
        (fun a => Module.toModuleEnd k (S := R) W (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)))
        (fun a => rfl) hmem (fun a => (a.2.1 : R) ∈ X₀) hfix φ
        (le_of_eq (avg_indicator_elemFamily n hn2 X X₀ hX₀)) hφpos
        (LinearEquiv.refl k (Fin n → W))
      exact hcore
    · -- the identity
      show ((n : ℝ) / 3 * ((D : ℝ) ^ 3 - D) - 2 * ((D : ℝ) - 1) ^ 2 * Real.logb q 2) /
          (2 * φ * ((D : ℝ) - 1)) = (n : ℝ) / (6 * φ) * D * (D + 1) - ((D : ℝ) - 1) * Real.logb q 2 / φ
      field_simp
      ring
  · -- `φ = 0`: the bound is `0`
    have hb : bound = 0 := by
      show ((n : ℝ) / 3 * ((D : ℝ) ^ 3 - D) - 2 * ((D : ℝ) - 1) ^ 2 * Real.logb q 2) /
          (2 * φ * ((D : ℝ) - 1)) = 0
      rw [← hφz]
      simp
    refine ⟨by rw [hb, ENNReal.ofReal_zero]; exact zero_le, ?_⟩
    rw [hb]
    show (0 : ℝ) = (n : ℝ) / (6 * φ) * D * (D + 1) - ((D : ℝ) - 1) * Real.logb q 2 / φ
    rw [← hφz]
    simp

end PaperIII
