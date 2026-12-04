import PaperIII.Proofs.Algebra.CorUR
import PaperIII.Proofs.Algebra.BlockGen
/-!
# Corollary 6.4 (two-sided marking, main.tex l.786–800)

`cor_ur2 : stmt_cor_ur2`. The flag `P_a = span{e_b : b ∈ B(a)}` with
`B(a) = [0, ⌈a/2⌉) ∪ [k − ⌊a/2⌋, k)` (an interval around `0` in `ℤ/k`, `|B(a)| = a` for `a ≤ k`)
satisfies `σ^{±1} P_a ⊆ P_{a+2}`, while `I` and `E_00` preserve it. Generators with `σ^{±1}` move
the level point `x` of `F_a = P_a³` by `d² ≤ 2²·3k` (Lemma 4.5, `lem_shift`), the others fix it,
so `𝔼_s d(x, sx)² ≤ 6k`; the random-elements estimate is that of Theorem 6.1 (`n = 3`, `D = k`).
-/

namespace PaperIII

open Module L3 Matrix

section Ball

variable {F : Type*} [Field F] {k : ℕ}

/-- `B(a) = [0, ⌈a/2⌉) ∪ [k − ⌊a/2⌋, k)`. -/
def ballSet (k a : ℕ) : Set (Fin k) := {b | (b : ℕ) < (a + 1) / 2 ∨ k ≤ (b : ℕ) + a / 2}

theorem ballSet_mono (a : ℕ) : ballSet k a ⊆ ballSet k (a + 1) := by
  intro b hb
  simp only [ballSet, Set.mem_ofPred_eq] at hb ⊢
  omega

open Classical in
theorem card_ballSet {a : ℕ} (ha : a ≤ k) :
    (Finset.univ.filter (fun b : Fin k => b ∈ ballSet k a)).card = a := by
  have hmap : (Finset.univ.filter (fun b : Fin k => b ∈ ballSet k a)).map Fin.valEmbedding =
      Finset.range ((a + 1) / 2) ∪ Finset.Ico (k - a / 2) k := by
    ext x
    rw [Finset.mem_map, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [Finset.mem_filter] at hb
      have hb' : (b : ℕ) < (a + 1) / 2 ∨ k ≤ (b : ℕ) + a / 2 := hb.2
      have := b.2
      simp only [Fin.valEmbedding_apply]
      omega
    · intro hx
      refine ⟨⟨x, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show x < (a + 1) / 2 ∨ k ≤ x + a / 2
      omega
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_union_of_disjoint]
  · simp only [Finset.card_range, Nat.card_Ico]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hx'
    omega

variable (F k) in
/-- The flag `P_a = span{e_b : b ∈ B(a)}` of `F^k`. -/
noncomputable def ballFlag (a : ℕ) : Submodule F (Fin k → F) :=
  Submodule.span F ((fun b : Fin k => (Pi.single b (1 : F) : Fin k → F)) '' ballSet k a)

theorem ballFlag_mono (a : ℕ) : ballFlag F k a ≤ ballFlag F k (a + 1) :=
  Submodule.span_mono (Set.image_mono (ballSet_mono a))

theorem single_mem_ballFlag {a : ℕ} {b : Fin k} (hb : b ∈ ballSet k a) :
    (Pi.single b (1 : F) : Fin k → F) ∈ ballFlag F k a :=
  Submodule.subset_span ⟨b, hb, rfl⟩

theorem finrank_ballFlag {a : ℕ} (ha : a ≤ k) : finrank F (ballFlag F k a) = a := by
  classical
  have hli : LinearIndependent F (fun b : ballSet k a => (Pi.single b.1 (1 : F) : Fin k → F)) := by
    have h1 := (Pi.basisFun F (Fin k)).linearIndependent
    have h2 := h1.comp (fun b : ballSet k a => b.1) Subtype.val_injective
    convert h2 using 1
    funext b
    simp
  have hspan : ballFlag F k a = Submodule.span F (Set.range
      (fun b : ballSet k a => (Pi.single b.1 (1 : F) : Fin k → F))) := by
    rw [ballFlag, Set.image_eq_range]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_subtype, card_ballSet ha]

theorem cycShiftInv_mulVec_single (hk : 0 < k) (b : Fin k) :
    (cycShiftInv k : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single b 1 =
      Pi.single (⟨((b : ℕ) + k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) 1 := by
  rw [mulVec_single_one]
  funext i
  simp only [col_apply, cycShiftInv, of_apply, Pi.single_apply, Fin.ext_iff]
  have hi := i.2
  have hb := b.2
  have hiff : (b : ℕ) = ((i : ℕ) + 1) % k ↔ (i : ℕ) = ((b : ℕ) + k - 1) % k := by
    constructor
    · intro h
      rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at h
        rw [h, show (i : ℕ) + 1 + k - 1 = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have : (i : ℕ) + 1 = k := by omega
        rw [this, Nat.mod_self] at h
        rw [h, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        omega
    · intro h
      rcases Nat.eq_zero_or_pos (b : ℕ) with h0 | h0
      · rw [h0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)] at h
        rw [h, show k - 1 + 1 = k by omega, Nat.mod_self, h0]
      · rw [show (b : ℕ) + k - 1 = (b - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h
        rw [h, show (b : ℕ) - 1 + 1 = b by omega, Nat.mod_eq_of_lt hb]
  by_cases h1 : (b : ℕ) = ((i : ℕ) + 1) % k
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]

/-- `σ P_a ⊆ P_{a+2}`. -/
theorem cycShift_mem_ballFlag (hk : 0 < k) {a : ℕ} {w : Fin k → F} (hw : w ∈ ballFlag F k a) :
    (cycShift k : Matrix (Fin k) (Fin k) F) *ᵥ w ∈ ballFlag F k (a + 2) := by
  refine map_mem_of_gen (Matrix.mulVecLin (cycShift k)) ?_ hw
  rintro _ ⟨b, hb, rfl⟩
  rw [Matrix.mulVecLin_apply, cycShift_mulVec_single hk]
  apply single_mem_ballFlag
  simp only [ballSet, Set.mem_ofPred_eq] at hb ⊢
  have := b.2
  rcases Nat.lt_or_ge ((b : ℕ) + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have : (b : ℕ) + 1 = k := by omega
    rw [this, Nat.mod_self]
    omega

/-- `σ⁻¹ P_a ⊆ P_{a+2}`. -/
theorem cycShiftInv_mem_ballFlag (hk : 0 < k) {a : ℕ} {w : Fin k → F}
    (hw : w ∈ ballFlag F k a) :
    (cycShiftInv k : Matrix (Fin k) (Fin k) F) *ᵥ w ∈ ballFlag F k (a + 2) := by
  refine map_mem_of_gen (Matrix.mulVecLin (cycShiftInv k)) ?_ hw
  rintro _ ⟨b, hb, rfl⟩
  rw [Matrix.mulVecLin_apply, cycShiftInv_mulVec_single hk]
  apply single_mem_ballFlag
  simp only [ballSet, Set.mem_ofPred_eq] at hb ⊢
  have := b.2
  rcases Nat.eq_zero_or_pos (b : ℕ) with h0 | h0
  · rw [h0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show (b : ℕ) + k - 1 = (b - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- `E_00 P_a ⊆ P_a`. -/
theorem unitE00_mem_ballFlag {a : ℕ} {w : Fin k → F} (hw : w ∈ ballFlag F k a) :
    (unitE00 k : Matrix (Fin k) (Fin k) F) *ᵥ w ∈ ballFlag F k a := by
  refine map_mem_of_gen (Matrix.mulVecLin (unitE00 k)) ?_ hw
  rintro _ ⟨b, hb, rfl⟩
  rw [Matrix.mulVecLin_apply, unitE00_mulVec_single]
  split_ifs with h0
  · have hpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) b.2
    have : (fun i : Fin k => if (i : ℕ) = 0 then (1 : F) else 0) = Pi.single ⟨0, hpos⟩ 1 := by
      funext i
      simp [Pi.single_apply, Fin.ext_iff]
    rw [this]
    apply single_mem_ballFlag
    simp only [ballSet, Set.mem_ofPred_eq] at hb ⊢
    have := b.2
    omega
  · exact Submodule.zero_mem _

end Ball

end PaperIII

namespace PaperIII

open Module L3 Matrix

section UR2

variable {F : Type*} [Field F] {k m : ℕ}

theorem conjRep_curry_blockElem {i j : Fin m} (h : i ≠ j) (B : Matrix (Fin k) (Fin k) F) :
    conjRep (SLRep (Fin m × Fin k) F F) (LinearEquiv.curry F F (Fin m) (Fin k)) (blockElem h B) =
      elemMap i j (Matrix.mulVecLin B) := by
  apply LinearMap.ext
  intro v
  rw [conjRep_apply, SLRep_apply, elemMap_apply]
  simp only [LinearEquiv.coe_curry, LinearEquiv.coe_curry_symm]
  rw [blockElem_mulVec_curry, Matrix.mulVecLin_apply]

/-- A map `v ↦ v + e_i T(v_j)` with `T P_c ⊆ P_{c+A}` shifts the flag `F_a = P_aⁿ` by `A`. -/
theorem piFlag_map_elem_le {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {P : ℕ → Submodule F W} (hPdim : ∀ a ≤ finrank F W, finrank F (P a) = a)
    (hPmono : ∀ a < finrank F W, P a ≤ P (a + 1)) {n : ℕ} {i j : Fin n}
    (T : Module.End F W) (A : ℕ) (hT : ∀ c, ∀ w ∈ P c, T w ∈ P (c + A)) (a : ℕ) :
    (piFlag P n a).map (elemMap i j T) ≤ piFlag P n (a + A) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, mem_piFlag] at hv
  rw [elemMap_apply]
  have hle : P (min a (finrank F W)) ≤ P (min (a + A) (finrank F W)) :=
    flag_mono hPmono (by omega) (min_le_right _ _)
  refine Submodule.add_mem _ (mem_piFlag.mpr fun l => hle (hv l)) ?_
  rw [single_mem_piFlag_iff]
  have h := hT _ (v j) (hv j)
  by_cases hA : a + A ≤ finrank F W
  · rw [min_eq_left (by omega : a ≤ finrank F W)] at h
    rwa [min_eq_left hA]
  · rw [min_eq_right (by omega : finrank F W ≤ a + A), flag_top hPdim]
    exact Submodule.mem_top

/-- The coefficient matrix of the generator `a` of Corollary 6.4. -/
def ur2Coef (k : ℕ) (a : OffDiag 3 × Fin 4 × Bool) : Matrix (Fin k) (Fin k) F :=
  (if a.2.2 then (1 : F) else -1) •
    (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) F) else if a.2.1 = 1 then cycShift k
      else if a.2.1 = 2 then cycShiftInv k else unitE00 k)

theorem ur2Coef_shift (hk : 0 < k) (a : OffDiag 3 × Fin 4 × Bool) (c : F) {b : ℕ}
    {w : Fin k → F} (hw : w ∈ ballFlag F k b) :
    (c • ur2Coef k a) *ᵥ w ∈ ballFlag F k (b + 2) := by
  rw [ur2Coef, smul_smul, smul_mulVec]
  refine Submodule.smul_mem _ _ ?_
  split_ifs with h0 h1 h2
  · rw [one_mulVec]
    exact ballFlag_mono (b + 1) (ballFlag_mono b hw)
  · exact cycShift_mem_ballFlag hk hw
  · exact cycShiftInv_mem_ballFlag hk hw
  · exact ballFlag_mono (b + 1) (ballFlag_mono b (unitE00_mem_ballFlag hw))

theorem ur2Coef_fix (a : OffDiag 3 × Fin 4 × Bool) (hfix : a.2.1 = 0 ∨ a.2.1 = 3) {b : ℕ}
    {w : Fin k → F} (hw : w ∈ ballFlag F k b) : ur2Coef k a *ᵥ w ∈ ballFlag F k b := by
  rw [ur2Coef, smul_mulVec]
  refine Submodule.smul_mem _ _ ?_
  rcases hfix with h0 | h3
  · rw [if_pos h0, one_mulVec]
    exact hw
  · rw [if_neg (by rw [h3]; decide), if_neg (by rw [h3]; decide), if_neg (by rw [h3]; decide)]
    exact unitE00_mem_ballFlag hw

theorem avg_indicator_ur2 :
    avg (fun a : OffDiag 3 × Fin 4 × Bool =>
      if a.2.1 = 0 ∨ a.2.1 = 3 then (0 : ℝ) else 1) = 1 / 2 := by
  have hne : Nonempty (OffDiag 3) := ⟨⟨(0, 1), by decide⟩⟩
  rw [Flg.avg_prod_snd (α := OffDiag 3) (β := Fin 4 × Bool)
    (fun b : Fin 4 × Bool => if b.1 = 0 ∨ b.1 = 3 then (0 : ℝ) else 1)]
  rw [avg_prod_fst' (α := Fin 4) (β := Bool)
    (fun i : Fin 4 => if i = 0 ∨ i = 3 then (0 : ℝ) else 1)]
  rw [Flg.avg_eq_sum, Fin.sum_univ_four]
  simp
  norm_num

end UR2

/-- **Corollary 6.4** (two-sided marking, main.tex l.786–794). -/
theorem cor_ur2 : stmt_cor_ur2 := by
  intro p _ k hk
  set F := ZMod p
  have hk0 : 0 < k := by omega
  have hD : finrank F (Fin k → F) = k := Module.finrank_fin_fun F
  have : Nontrivial (Fin 3 × Fin k) := by
    refine ⟨⟨(0, ⟨0, hk0⟩), (1, ⟨0, hk0⟩), ?_⟩⟩
    simp [Prod.ext_iff]
  set ρ := conjRep (SLRep (Fin 3 × Fin k) F F) (LinearEquiv.curry F F (Fin 3) (Fin k)) with hρ
  have hPdim : ∀ a ≤ finrank F (Fin k → F), finrank F (ballFlag F k a) = a := by
    intro a ha
    rw [hD] at ha
    exact finrank_ballFlag ha
  have hPmono : ∀ a < finrank F (Fin k → F), ballFlag F k a ≤ ballFlag F k (a + 1) :=
    fun a _ => ballFlag_mono a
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
  set e := LinearEquiv.ofFinrankEq _ _ hfin
  set s := fun a : OffDiag 3 × Fin 4 × Bool =>
    blockElem (F := ZMod p) (k := k) a.1.2
      ((if a.2.2 then (1 : ZMod p) else -1) •
        (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) (ZMod p))
          else if a.2.1 = 1 then cycShift k
          else if a.2.1 = 2 then cycShiftInv k else unitE00 k)) with hsdef
  have hs : ∀ a, ρ (s a) = elemMap a.1.1.1 a.1.1.2 (Matrix.mulVecLin (ur2Coef k a)) :=
    fun a => conjRep_curry_blockElem a.1.2 _
  have hsinv : ∀ a, ρ (s a)⁻¹ = elemMap a.1.1.1 a.1.1.2 (Matrix.mulVecLin ((-1 : F) • ur2Coef k a)) := by
    intro a
    rw [← L3.blockElem_neg, conjRep_curry_blockElem]
    congr 2
    rw [neg_one_smul]
    rfl
  set lp := levelPoint (piFlag (ballFlag F k) 3) (finrank F (Fin k → F)) with hlpdef
  have hlp : IsWFlag lp :=
    Flg.isWFlag_levelPoint (piFlag_mono hPmono 3) (piFlag_top hPdim 3)
  set ρ' := conjRep ρ e with hρ'
  let x' : VB F (Fin (3 * k) → F) := ⟨lp.map (e : (Fin 3 → Fin k → F) →ₗ[F] _), Flg.isWFlag_map e hlp⟩
  have htransport : ∀ g, flagDistSq x'.1 (x'.1.map (ρ' g)) = flagDistSq lp (lp.map (ρ g)) := by
    intro g
    show flagDistSq (lp.map (e : (Fin 3 → Fin k → F) →ₗ[F] _))
      ((lp.map (e : (Fin 3 → Fin k → F) →ₗ[F] _)).map (ρ' g)) = _
    have hcomp : (ρ' g).comp (e : (Fin 3 → Fin k → F) →ₗ[F] (Fin (3 * k) → F)) =
        (e : (Fin 3 → Fin k → F) →ₗ[F] (Fin (3 * k) → F)).comp (ρ g) := by
      ext v
      simp [hρ', conjRep_apply]
    have : (lp.map (e : (Fin 3 → Fin k → F) →ₗ[F] (Fin (3 * k) → F))).map (ρ' g) =
        (lp.map (ρ g)).map (e : (Fin 3 → Fin k → F) →ₗ[F] (Fin (3 * k) → F)) := by
      funext t
      simp only [Filt.map, ← Submodule.map_comp, hcomp]
    rw [this, Flg.flagDistSq_map _ e.injective]
  have hkr : (k : ℝ) = finrank F (Fin k → F) := by rw [hD]
  have hkey := ofReal_div_le_gammaCay (A := (3 : ℝ) / 3 * (((finrank F (Fin k → F)) : ℝ) ^ 3 -
      finrank F (Fin k → F)) - 2 * ((finrank F (Fin k → F) : ℝ) - 1) ^ 2 *
        Real.logb (Fintype.card F) 2)
    (B := 6 * (k : ℝ)) s ρ' x' (by
      simp_rw [htransport]
      exact avg_flagDistSq_ge (P := ballFlag F k) 3 (by norm_num) (by rw [hD]; exact hk)
        hPdim hPmono ρ htr) (by
      simp_rw [htransport]
      have hgen : ∀ a, flagDistSq lp (lp.map (ρ (s a))) ≤
          12 * (k : ℝ) * (if a.2.1 = 0 ∨ a.2.1 = 3 then (0 : ℝ) else 1) := by
        intro a
        rw [← repEquiv_coe ρ (s a)]
        by_cases hf : a.2.1 = 0 ∨ a.2.1 = 3
        · rw [if_pos hf, mul_zero]
          refine (flagDistSq_elem_eq_zero a.1.2 (Matrix.mulVecLin (ur2Coef k a)) hPdim hPmono
            (fun b _ w hw => ur2Coef_fix a hf hw) _ (by rw [repEquiv_coe, hs])).le
        · rw [if_neg hf, mul_one]
          have hshift := lem_shift F (Fin 3 → Fin k → F) (finrank F (Fin k → F)) 2
            (piFlag (ballFlag F k) 3) (piFlag_mono hPmono 3)
            (fun a' ha' => by
              unfold piFlag
              rw [min_eq_right ha', flag_top hPdim, Submodule.pi_top])
            (repEquiv ρ (s a)) (fun a' => ⟨?_, ?_⟩)
          · have hV : finrank F (Fin 3 → Fin k → F) = 3 * k := by
              rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                hD, smul_eq_mul]
            rw [hV] at hshift
            push_cast at hshift
            linarith
          · rw [repEquiv_coe, hs]
            exact piFlag_map_elem_le hPdim hPmono _ 2 (fun c w hw => by
              rw [Matrix.mulVecLin_apply, ← one_smul F (ur2Coef k a)]
              exact ur2Coef_shift hk0 a 1 hw) a'
          · show (piFlag (ballFlag F k) 3 a').map (ρ (s a)⁻¹) ≤ _
            rw [hsinv]
            exact piFlag_map_elem_le hPdim hPmono _ 2 (fun c w hw => by
              rw [Matrix.mulVecLin_apply]
              exact ur2Coef_shift hk0 a (-1) hw) a'
      calc avg (fun a => flagDistSq lp (lp.map (ρ (s a))))
          ≤ avg (fun a : OffDiag 3 × Fin 4 × Bool =>
              12 * (k : ℝ) * (if a.2.1 = 0 ∨ a.2.1 = 3 then (0 : ℝ) else 1)) := avg_le_avg hgen
        _ = 12 * (k : ℝ) * avg (fun a : OffDiag 3 × Fin 4 × Bool =>
              if a.2.1 = 0 ∨ a.2.1 = 3 then (0 : ℝ) else 1) := Flg.avg_mul _ _
        _ = 6 * (k : ℝ) := by rw [avg_indicator_ur2]; ring) (by positivity)
  refine le_trans (le_of_eq ?_) hkey
  congr 1
  rw [← hkr, ZMod.card]
  ring

end PaperIII
