import PaperIII.Proofs.Algebra.CorFF
/-!
# Corollary 6.3, bound (unbounded rank, main.tex l.772–780)

`cor_ur_bound : stmt_cor_ur_bound`: `shiftflag_core` for `SL_{3k}(F_p)` (index set
`Fin 3 × Fin k`) acting on `(F_p^k)³` through `Function.curry` (transitive on nonzero vectors by
`SL_transitive`), with the standard flag `P_a = span(e_0, …, e_{a−1})` of `W = F_p^k`; the
block generators `e_ij(±I)`, `e_ij(±E_11)` fix the flag and `e_ij(±σ)` shifts it, so `φ = 1/3`.
-/

namespace PaperIII

open Module L3 Matrix

section UR

variable {F : Type*} [Field F] {m k : ℕ}

/-- The block elementary matrix acts on `(F^k)^m` by `v ↦ v + e_i (B v_j)`. -/
theorem blockElem_mulVec_curry {i j : Fin m} (h : i ≠ j) (B : Matrix (Fin k) (Fin k) F)
    (v : Fin m → Fin k → F) :
    Function.curry ((blockElem h B : Matrix (Fin m × Fin k) (Fin m × Fin k) F) *ᵥ
      Function.uncurry v) = v + Pi.single i (B *ᵥ v j) := by
  funext l a
  show ((1 + blockN i j B) *ᵥ Function.uncurry v) (l, a) =
    (v + (Pi.single i (B *ᵥ v j) : Fin m → Fin k → F)) l a
  rw [add_mulVec, one_mulVec]
  simp only [Pi.add_apply, Function.uncurry_apply_pair]
  congr 1
  simp only [mulVec, dotProduct, blockN, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Function.uncurry_apply_pair]
  by_cases hl : l = i
  · subst hl
    simp [mulVec, dotProduct]
  · simp [hl]

/-- The standard flag `P_a = span(e_0, …, e_{a−1})` of `F^k`. -/
noncomputable def stdFlag (F : Type*) [Field F] (k : ℕ) (a : ℕ) : Submodule F (Fin k → F) :=
  Submodule.span F (Set.range (fun b : Fin (min a k) =>
    (Pi.single (Fin.castLE (min_le_right a k) b) (1 : F) : Fin k → F)))

theorem single_mem_stdFlag {a : ℕ} (b : Fin k) (hb : (b : ℕ) < a) :
    (Pi.single b (1 : F) : Fin k → F) ∈ stdFlag F k a :=
  Submodule.subset_span ⟨⟨b, lt_min hb b.2⟩, by congr⟩

theorem stdFlag_mono (a : ℕ) : stdFlag F k a ≤ stdFlag F k (a + 1) :=
  Submodule.span_le.mpr (by
    rintro _ ⟨b, rfl⟩
    exact single_mem_stdFlag _ (by simp; omega))

theorem finrank_stdFlag {a : ℕ} (ha : a ≤ k) : finrank F (stdFlag F k a) = a := by
  have hli : LinearIndependent F (fun b : Fin (min a k) =>
      (Pi.single (Fin.castLE (min_le_right a k) b) (1 : F) : Fin k → F)) := by
    have h1 := (Pi.basisFun F (Fin k)).linearIndependent
    have h2 := h1.comp (Fin.castLE (min_le_right a k)) (Fin.castLE_injective _)
    convert h2 using 1
    funext b
    simp
  rw [stdFlag, finrank_span_eq_card hli, Fintype.card_fin, min_eq_left ha]

theorem map_mem_of_gen {S : Set (Fin k → F)} {Q : Submodule F (Fin k → F)}
    (T : (Fin k → F) →ₗ[F] (Fin k → F)) (hS : ∀ s ∈ S, T s ∈ Q) {w : Fin k → F}
    (hw : w ∈ Submodule.span F S) : T w ∈ Q := by
  have : (Submodule.span F S).map T ≤ Q := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hS s hs
  exact this (Submodule.mem_map_of_mem hw)

theorem cycShift_mulVec_single (hk : 0 < k) (b : Fin k) :
    (cycShift k : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single b 1 =
      Pi.single (⟨((b : ℕ) + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) 1 := by
  rw [mulVec_single_one]
  funext i
  simp only [col_apply, cycShift, of_apply, Pi.single_apply, Fin.ext_iff]

theorem unitE00_mulVec_single (b : Fin k) :
    (unitE00 k : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single b 1 =
      if (b : ℕ) = 0 then (fun i : Fin k => if (i : ℕ) = 0 then (1 : F) else 0)
      else (0 : Fin k → F) := by
  rw [mulVec_single_one]
  funext i
  by_cases hb : (b : ℕ) = 0 <;> simp [col_apply, unitE00, hb]

/-- `σ P_a ⊆ P_{a+1}`. -/
theorem cycShift_mem_stdFlag (hk : 0 < k) {a : ℕ} {w : Fin k → F} (hw : w ∈ stdFlag F k a) :
    (cycShift k : Matrix (Fin k) (Fin k) F) *ᵥ w ∈ stdFlag F k (a + 1) := by
  refine map_mem_of_gen (Matrix.mulVecLin (cycShift k)) ?_ hw
  rintro _ ⟨b, rfl⟩
  rw [Matrix.mulVecLin_apply, cycShift_mulVec_single hk]
  apply single_mem_stdFlag
  have hb := b.2
  have hb' : (b : ℕ) < k := lt_of_lt_of_le hb (min_le_right a k)
  simp only [Fin.val_castLE]
  rcases Nat.lt_or_ge ((b : ℕ) + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h]
    have : (b : ℕ) < a := lt_of_lt_of_le hb (min_le_left a k)
    omega
  · have : (b : ℕ) + 1 = k := by omega
    rw [this, Nat.mod_self]
    omega

/-- `E_11 P_a ⊆ P_a`. -/
theorem unitE00_mem_stdFlag {a : ℕ} {w : Fin k → F} (hw : w ∈ stdFlag F k a) :
    (unitE00 k : Matrix (Fin k) (Fin k) F) *ᵥ w ∈ stdFlag F k a := by
  refine map_mem_of_gen (Matrix.mulVecLin (unitE00 k)) ?_ hw
  rintro _ ⟨b, rfl⟩
  rw [Matrix.mulVecLin_apply, unitE00_mulVec_single]
  split_ifs with h0
  · have hb := b.2
    have hpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hb (min_le_right a k))
    have : (fun i : Fin k => if (i : ℕ) = 0 then (1 : F) else 0) = Pi.single ⟨0, hpos⟩ 1 := by
      funext i
      simp [Pi.single_apply, Fin.ext_iff]
    rw [this]
    apply single_mem_stdFlag
    simp only [Fin.val_castLE] at h0
    have : (b : ℕ) < a := lt_of_lt_of_le hb (min_le_left a k)
    simp only
    omega
  · exact Submodule.zero_mem _

/-- The coefficient matrix of the generator `a` of Corollary 6.3. -/
def urCoef (k : ℕ) (a : OffDiag 3 × Fin 3 × Bool) : Matrix (Fin k) (Fin k) F :=
  (if a.2.2 then (1 : F) else -1) •
    (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) F) else if a.2.1 = 1 then cycShift k
      else unitE00 k)

theorem urCoef_mulVec (a : OffDiag 3 × Fin 3 × Bool) (w : Fin k → F) :
    urCoef k a *ᵥ w = (if a.2.2 then (1 : F) else -1) •
      ((if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) F) else if a.2.1 = 1 then cycShift k
        else unitE00 k) *ᵥ w) := by
  rw [urCoef, smul_mulVec]

theorem urCoef_shift (hk : 0 < k) (a : OffDiag 3 × Fin 3 × Bool) {b : ℕ} {w : Fin k → F}
    (hw : w ∈ stdFlag F k b) : urCoef k a *ᵥ w ∈ stdFlag F k (b + 1) := by
  rw [urCoef_mulVec]
  refine Submodule.smul_mem _ _ ?_
  split_ifs with h0 h1
  · rw [one_mulVec]
    exact stdFlag_mono b hw
  · exact cycShift_mem_stdFlag hk hw
  · exact stdFlag_mono b (unitE00_mem_stdFlag hw)

theorem urCoef_fix (a : OffDiag 3 × Fin 3 × Bool) (h1 : a.2.1 ≠ 1) {b : ℕ} {w : Fin k → F}
    (hw : w ∈ stdFlag F k b) : urCoef k a *ᵥ w ∈ stdFlag F k b := by
  rw [urCoef_mulVec]
  refine Submodule.smul_mem _ _ ?_
  by_cases h0 : a.2.1 = 0
  · rw [if_pos h0, one_mulVec]
    exact hw
  · rw [if_neg h0, if_neg h1]
    exact unitE00_mem_stdFlag hw

theorem avg_indicator_ur :
    avg (fun a : OffDiag 3 × Fin 3 × Bool => if a.2.1 ≠ 1 then (0 : ℝ) else 1) = 1 / 3 := by
  have hne : Nonempty (OffDiag 3) := ⟨⟨(0, 1), by decide⟩⟩
  rw [Flg.avg_prod_snd (α := OffDiag 3) (β := Fin 3 × Bool)
    (fun b : Fin 3 × Bool => if b.1 ≠ 1 then (0 : ℝ) else 1)]
  rw [avg_prod_fst' (α := Fin 3) (β := Bool) (fun i : Fin 3 => if i ≠ 1 then (0 : ℝ) else 1)]
  rw [Flg.avg_eq_sum, Fin.sum_univ_three]
  simp

end UR

/-- **Corollary 6.3, bound** (main.tex l.772–776). -/
theorem cor_ur_bound : stmt_cor_ur_bound := by
  intro p _ k hk
  set F := ZMod p
  have hk0 : 0 < k := by omega
  have hD : finrank F (Fin k → F) = k := Module.finrank_fin_fun F
  have : Nontrivial (Fin 3 × Fin k) := by
    refine ⟨⟨(0, ⟨0, hk0⟩), (1, ⟨0, hk0⟩), ?_⟩⟩
    simp [Prod.ext_iff]
  set ρ := conjRep (SLRep (Fin 3 × Fin k) F F) (LinearEquiv.curry F F (Fin 3) (Fin k)) with hρ
  have hPdim : ∀ a ≤ finrank F (Fin k → F), finrank F (stdFlag F k a) = a := by
    intro a ha
    rw [hD] at ha
    exact finrank_stdFlag ha
  have hPmono : ∀ a < finrank F (Fin k → F), stdFlag F k a ≤ stdFlag F k (a + 1) :=
    fun a _ => stdFlag_mono a
  have htr : ∀ v w : Fin 3 → Fin k → F, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w := by
    intro v w hv hw
    set e₀ := LinearEquiv.curry F F (Fin 3) (Fin k)
    obtain ⟨g, hg⟩ := SLRep_transitive F (e₀.symm v) (e₀.symm w)
      (fun h => hv (by simpa using congrArg e₀ h)) (fun h => hw (by simpa using congrArg e₀ h))
    refine ⟨g, ?_⟩
    rw [hρ, conjRep_apply, hg, LinearEquiv.apply_symm_apply]
  have hfin : finrank F (Fin 3 → Fin k → F) = finrank F (Fin (3 * k) → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hD,
      smul_eq_mul, Module.finrank_fin_fun]
  have hcore := shiftflag_core (k := F) (W := Fin k → F) (P := stdFlag F k)
    (G := Matrix.SpecialLinearGroup (Fin 3 × Fin k) F) (I := OffDiag 3 × Fin 3 × Bool)
    3 (by norm_num) (by rw [hD]; exact hk) hPdim hPmono ρ htr
    (fun a : OffDiag 3 × Fin 3 × Bool =>
      blockElem (F := ZMod p) (k := k) a.1.2
        ((if a.2.2 then (1 : ZMod p) else -1) •
          (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) (ZMod p))
            else if a.2.1 = 1 then cycShift k else unitE00 k)))
    (fun a => a.1) (fun a => Matrix.mulVecLin (urCoef k a))
    (fun a => by
      apply LinearMap.ext
      intro v
      rw [hρ, conjRep_apply, SLRep_apply, elemMap_apply]
      simp only [LinearEquiv.coe_curry, LinearEquiv.coe_curry_symm]
      rw [blockElem_mulVec_curry, Matrix.mulVecLin_apply]
      rfl)
    (fun a b _ w hw => urCoef_shift hk0 a hw) (fun a => a.2.1 ≠ 1)
    (fun a h1 b _ w hw => urCoef_fix a h1 hw) (1 / 3) (le_of_eq avg_indicator_ur)
    (by norm_num) (LinearEquiv.ofFinrankEq _ _ hfin)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcore
  rw [hD, ZMod.card]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 2 * (1 / 3) * ((k : ℝ) - 1) := by
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    linarith
  rw [le_div_iff₀ hpos]
  push_cast
  ring_nf
  nlinarith

end PaperIII
