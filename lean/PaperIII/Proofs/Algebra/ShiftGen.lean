import PaperIII.Proofs.Algebra.BlockGen
/-!
# Corollary 6.3: the generators `e_ij(±I), e_ij(±σ), e_ij(±E_11)` generate `SL_{3k}(F_p)`

* `cycShift_pow`: `σ^n = (a, b ↦ [a = b + n mod k])`;
* `shift_unit_shift`: `σ^a E_11 σ^{k−b} = E_{ab}` (main.tex l.782: `σ^a E_11 σ^{−b} = E_{1+a,1+b}`);
* `closure_shift_unit`: `I, σ, E_11` generate `M_k(F_p)` as a ring;
* `cor_ur_generates`: the generating family of Corollary 6.3 generates `SL_{3k}(F_p)`
  (the `Generates` part of `stmt_cor_ur_expansion_rel`).
-/

namespace PaperIII

namespace L3

open Matrix

section Shift

variable {F : Type*} [Field F] {k : ℕ}

theorem cycShift_pow (hk : 0 < k) (n : ℕ) :
    (cycShift k : Matrix (Fin k) (Fin k) F) ^ n =
      of fun (a b : Fin k) => if (a : ℕ) = ((b : ℕ) + n) % k then (1 : F) else 0 := by
  induction n with
  | zero =>
    ext a b
    simp only [pow_zero, one_apply, of_apply, add_zero, Nat.mod_eq_of_lt b.2]
    simp [Fin.ext_iff]
  | succ n ih =>
    ext a b
    rw [pow_succ, ih, mul_apply]
    simp only [cycShift, of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (⟨((b : ℕ) + 1) % k, Nat.mod_lt _ hk⟩ : Fin k)]
    · simp only [if_true]
      rw [Nat.mod_add_mod, show (b : ℕ) + 1 + n = b + (n + 1) by ring]
    · intro c _ hc
      rw [if_neg]
      intro h
      exact hc (Fin.ext h)
    · simp

theorem shift_unit_shift (hk : 0 < k) (a b : Fin k) :
    (cycShift k : Matrix (Fin k) (Fin k) F) ^ (a : ℕ) * unitE00 k *
      (cycShift k) ^ (k - (b : ℕ)) = single a b 1 := by
  ext x y
  rw [cycShift_pow hk, cycShift_pow hk, mul_apply]
  have h0 : (0 : ℕ) < k := hk
  rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin k)]
  · rw [mul_apply, Finset.sum_eq_single (⟨0, h0⟩ : Fin k)]
    · simp only [of_apply, unitE00, and_self, if_true, mul_one, zero_add, Nat.mod_eq_of_lt a.2,
        single_apply]
      have hy : (0 : ℕ) = ((y : ℕ) + (k - (b : ℕ))) % k ↔ y = b := by
        constructor
        · intro h
          by_contra hyb
          have hy' : (y : ℕ) ≠ b := fun e => hyb (Fin.ext e)
          rcases Nat.lt_or_gt_of_ne hy' with hlt | hgt
          · have hlt' : (y : ℕ) + (k - b) < k := by omega
            rw [Nat.mod_eq_of_lt hlt'] at h
            omega
          · have : (y : ℕ) + (k - b) = (y - b) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
            omega
        · intro h
          subst h
          have : (y : ℕ) + (k - y) = k := by omega
          rw [this, Nat.mod_self]
      by_cases hxa : x = a
      · subst hxa
        by_cases hyb : y = b
        · subst hyb
          have h0 : ((y : ℕ) + (k - (y : ℕ))) % k = 0 := (hy.mpr rfl).symm
          simp [h0]
        · have : ¬ (0 : ℕ) = ((y : ℕ) + (k - (b : ℕ))) % k := fun h => hyb (hy.mp h)
          simp [this, hyb, Ne.symm hyb]
      · have hxa' : ¬ (x : ℕ) = (a : ℕ) := fun e => hxa (Fin.ext e)
        simp [hxa', hxa, Ne.symm hxa]
    · intro c _ hc
      have hc' : ¬ ((c : ℕ) = 0) := fun e => hc (Fin.ext e)
      simp [unitE00, hc']
    · simp
  · intro c _ hc
    rw [mul_apply]
    have hc' : ¬ ((c : ℕ) = 0) := fun e => hc (Fin.ext e)
    simp [unitE00, hc']
  · simp

/-- `I, σ, E_11` generate `M_k(F_p)` as a ring. -/
theorem closure_shift_unit (p : ℕ) [Fact p.Prime] (hk : 0 < k) :
    Subring.closure ({1, cycShift k, unitE00 k} : Set (Matrix (Fin k) (Fin k) (ZMod p))) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  set R := Subring.closure ({1, cycShift k, unitE00 k} : Set (Matrix (Fin k) (Fin k) (ZMod p)))
  have hσ : cycShift k ∈ R := Subring.subset_closure (by simp)
  have hE : unitE00 k ∈ R := Subring.subset_closure (by simp)
  have hunit : ∀ a b : Fin k, single a b (1 : ZMod p) ∈ R := by
    intro a b
    rw [← shift_unit_shift hk a b]
    exact R.mul_mem (R.mul_mem (R.pow_mem hσ _) hE) (R.pow_mem hσ _)
  rw [matrix_eq_sum_single M]
  refine R.sum_mem fun a _ => R.sum_mem fun b _ => ?_
  have : ((M a b).val : ℕ) • single a b (1 : ZMod p) = single a b (M a b) := by
    rw [Matrix.smul_single, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [← this]
  exact R.nsmul_mem (hunit a b) _

/-- **Generation in Corollary 6.3.** The family `e_ij(±I), e_ij(±σ), e_ij(±E_11)` generates
`SL_{3k}(F_p)` (`k ≥ 1`). -/
theorem cor_ur_generates (p : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Generates (fun a : OffDiag 3 × Fin 3 × Bool =>
      blockElem (F := ZMod p) (k := k) a.1.2
        ((if a.2.2 then (1 : ZMod p) else -1) •
          (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) (ZMod p))
            else if a.2.1 = 1 then cycShift k else unitE00 k))) := by
  unfold Generates
  rw [eq_top_iff, ← blockGroup_eq_top (F := ZMod p) (m := 3) (k := k) le_rfl
    ({1, cycShift k, unitE00 k} : Set (Matrix (Fin k) (Fin k) (ZMod p))) (by simp)
    (closure_shift_unit p hk), blockGroup, Subgroup.closure_le]
  rintro g ⟨i, j, h, B, hB, rfl⟩
  apply Subgroup.subset_closure
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hB with rfl | rfl | rfl
  · exact ⟨(⟨(i, j), h⟩, 0, true), by simp⟩
  · exact ⟨(⟨(i, j), h⟩, 1, true), by simp⟩
  · exact ⟨(⟨(i, j), h⟩, 2, true), by simp⟩

end Shift

end L3

end PaperIII
