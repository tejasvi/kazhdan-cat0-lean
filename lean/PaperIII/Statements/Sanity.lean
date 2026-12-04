import PaperIII.Statements.Rel
/-!
# Sanity checks (non-vacuity) for the paper statements

Short, fully proved checks:
1. the hypotheses of Theorem 3.5 are satisfiable (`d = 9`, `p = 67`);
2. the apex `o` is a weighted flag (so `IsWFlag` and `𝒱(V)` are nonempty);
3. `d_flag(x, x) = 0` for every antitone filtration (the distance formula has zero diagonal);
4. the Poincaré constant of the 2-vertex Cayley graph `Cay(ℤ/2, {1})` into `ℝ` is `1/2`
   (`γ_H = 1/(1 − λ₂)` with `λ₂ = −1`), so `γ` is computed as intended;
5. the hypotheses of Corollary 6.2 are satisfiable (`p = 2`, `f = t² + t + 1`);
6. ultralimits are nonempty (the class of the base-point sequence), and the base point is at
   distance `0` from itself.
-/

namespace PaperIII

open Module

open scoped ENNReal

/-! ### 1. Theorem 3.5 -/

theorem sanity_thmA_hyps : 9 ≤ 9 ∧ Nat.Prime 67 ∧ (9 - 1) ^ 2 < 67 := by
  refine ⟨le_rfl, by norm_num, by norm_num⟩

/-! ### 2–3. Weighted flags -/

section Flags

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem apex_gt_of_neg {s : ℝ} (hs : s < 0) : (apex k V).gt s = ⊤ := by
  apply top_le_iff.mp
  have h : apex k V (s / 2) = ⊤ := by
    simp only [apex]
    rw [if_pos (by linarith)]
  calc (⊤ : Submodule k V) = apex k V (s / 2) := h.symm
    _ ≤ (apex k V).gt s := le_iSup₂_of_le (s / 2) (by linarith) le_rfl

theorem apex_gt_of_nonneg {s : ℝ} (hs : 0 ≤ s) : (apex k V).gt s = ⊥ := by
  apply le_bot_iff.mp
  apply iSup₂_le
  intro t ht
  simp only [apex]
  rw [if_neg (by linarith)]

theorem isWFlag_apex : IsWFlag (apex k V) := by
  refine ⟨?_, ?_, ⟨0, fun s hs => ?_⟩, ⟨1, fun s hs => ?_⟩, ?_⟩
  · intro a b hab
    simp only [apex]
    by_cases hb : b ≤ 0
    · rw [if_pos hb, if_pos (le_trans hab hb)]
    · rw [if_neg hb]
      exact bot_le
  · intro s
    by_cases hs : s ≤ 0
    · refine ⟨1, one_pos, fun t _ ht2 => ?_⟩
      simp only [apex]
      rw [if_pos (le_trans ht2 hs), if_pos hs]
    · push_neg at hs
      refine ⟨s, hs, fun t ht1 _ => ?_⟩
      simp only [apex]
      rw [if_neg (by linarith), if_neg (by linarith)]
  · simp only [apex]
    rw [if_pos hs]
  · simp only [apex]
    rw [if_neg (by linarith)]
  · have hz : ∀ s : ℝ, s * ((apex k V).mult s : ℝ) = 0 := by
      intro s
      rcases lt_trichotomy s 0 with h | h | h
      · have e : (apex k V).gt s = apex k V s := by
          rw [apex_gt_of_neg h]
          simp only [apex]
          rw [if_pos h.le]
        have : (apex k V).mult s = 0 := by
          unfold Filt.mult
          rw [e, Nat.sub_self]
        simp [this]
      · simp [h]
      · have e : (apex k V).gt s = apex k V s := by
          rw [apex_gt_of_nonneg h.le]
          simp only [apex]
          rw [if_neg (not_le.mpr h)]
        have : (apex k V).mult s = 0 := by
          unfold Filt.mult
          rw [e, Nat.sub_self]
        simp [this]
    simp [hz]

theorem Filt.le_gt_of_lt {x : Filt k V} {s t : ℝ} (h : s < t) : x t ≤ x.gt s :=
  le_iSup₂_of_le t h le_rfl

theorem Filt.gt_le_of_le {x : Filt k V} (hx : Antitone x) {s t : ℝ} (h : s ≤ t) :
    x.gt t ≤ x s :=
  iSup₂_le fun u hu => hx (le_of_lt (lt_of_le_of_lt h hu))

theorem Filt.gt_le_gt {x : Filt k V} {s t : ℝ} (h : s ≤ t) : x.gt t ≤ x.gt s :=
  iSup₂_le fun u hu => le_iSup₂_of_le u (lt_of_le_of_lt h hu) le_rfl

theorem Filt.nmult_self_of_lt {x : Filt k V} (hx : Antitone x) {s t : ℝ} (h : s < t) :
    x.nmult x s t = 0 := by
  have h1 : x s ⊓ x t = x t := inf_eq_right.mpr (hx h.le)
  have h2 : x.gt s ⊓ x t = x t := inf_eq_right.mpr (Filt.le_gt_of_lt h)
  have h3 : x s ⊓ x.gt t = x.gt t := inf_eq_right.mpr (Filt.gt_le_of_le hx h.le)
  have h4 : x.gt s ⊓ x.gt t = x.gt t := inf_eq_right.mpr (Filt.gt_le_gt h.le)
  unfold Filt.nmult
  rw [h1, h2, h3, h4]
  ring

theorem Filt.nmult_self_comm (x : Filt k V) (s t : ℝ) : x.nmult x s t = x.nmult x t s := by
  simp only [Filt.nmult]
  rw [inf_comm (x t) (x s), inf_comm (x.gt t) (x s), inf_comm (x t) (x.gt s),
    inf_comm (x.gt t) (x.gt s)]
  ring

/-- `d_flag(x,x) = 0` for every antitone filtration. -/
theorem flagDistSq_self {x : Filt k V} (hx : Antitone x) : flagDistSq x x = 0 := by
  have hz : ∀ s t : ℝ, (x.nmult x s t : ℝ) * (s - t) ^ 2 = 0 := by
    intro s t
    rcases lt_trichotomy s t with h | h | h
    · simp [Filt.nmult_self_of_lt hx h]
    · simp [h]
    · rw [Filt.nmult_self_comm, Filt.nmult_self_of_lt hx h]
      simp
  simp [flagDistSq, hz]

end Flags

/-! ### 4. The 2-vertex graph `Cay(ℤ/2, {1})` -/

section TwoVertex

/-- The generating family `{1}` of `ℤ/2`. -/
def twoGen : Unit → ZMod 2 := fun _ => 1

theorem pairEnergy_two (f : ZMod 2 → ℝ) :
    pairEnergy realDist f = (f 0 - f 1) ^ 2 / 2 := by
  simp only [pairEnergy, avg, realDist, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    Fintype.card_prod, ZMod.card, Fintype.sum_prod_type]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  simp only [Finset.sum_insert (show (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) by decide),
    Finset.sum_singleton, sub_self, abs_zero]
  rw [abs_sub_comm (f 1) (f 0), sq_abs]
  push_cast
  ring

theorem arcEnergy_two (f : ZMod 2 → ℝ) :
    arcEnergy (cayArcAdd twoGen) realDist f = (f 0 - f 1) ^ 2 := by
  simp only [arcEnergy, avg, realDist, cayArcAdd, twoGen, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_unit,
    Fintype.sum_prod_type]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  simp only [Finset.sum_insert (show (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) by decide),
    Finset.sum_singleton, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul, zero_add]
  rw [show (1 : ZMod 2) + 1 = 0 from rfl, abs_sub_comm (f 1) (f 0), sq_abs]
  push_cast
  ring

/-- `γ_H(Cay(ℤ/2, {1})) = 1/2`. -/
theorem gammaH_two : gammaHCayAdd twoGen = (1 / 2 : ℝ≥0∞) := by
  unfold gammaHCayAdd gammaHArc gammaArc
  apply le_antisymm
  · apply sInf_le
    intro f
    rw [pairEnergy_two, arcEnergy_two, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [ENNReal.div_eq_inv_mul, ENNReal.ofReal_ofNat, one_div]
  · apply le_sInf
    intro γ hγ
    have h := hγ (fun x : ZMod 2 => if x = 0 then (0 : ℝ) else 1)
    rw [pairEnergy_two, arcEnergy_two] at h
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hf0 : (if (0 : ZMod 2) = 0 then (0 : ℝ) else 1) = 0 := if_pos rfl
    have hf1 : (if (1 : ZMod 2) = 0 then (0 : ℝ) else 1) = 1 := if_neg h10
    simp only [ite_true, ite_false, hf0, hf1, h10, if_false] at h
    have e1 : ((0 : ℝ) - 1) ^ 2 / 2 = 1 / 2 := by norm_num
    have e2 : ((0 : ℝ) - 1) ^ 2 = 1 := by norm_num
    rw [e1, e2, ENNReal.ofReal_one, mul_one,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] at h
    exact h

end TwoVertex

/-! ### 5. Corollary 6.2 -/

open Polynomial in
theorem sanity_cor_ff_hyps :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) ∧ 2 ≤ (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    compute_degree!
  refine ⟨?_, hdeg.symm ▸ le_rfl⟩
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [hdeg]
    decide
  · intro a
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl
    · simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      decide
    · simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      decide

/-! ### 6. Ultralimits -/

section Ultra

variable {X : ℕ → Type} [∀ i, MetricSpace (X i)]

/-- The base-point sequence as a point of the pre-ultralimit. -/
def ultraBase (ω : Ultrafilter ℕ) (x : ∀ i, X i) : UltraPre ω x :=
  ⟨x, 0, fun i => by simp⟩

theorem ultralimit_nonempty (ω : Ultrafilter ℕ) (x : ∀ i, X i) : Nonempty (Ultralimit ω x) :=
  ⟨SeparationQuotient.mk (ultraBase ω x)⟩

theorem ultraDist_base (ω : Ultrafilter ℕ) (x : ∀ i, X i) :
    dist (ultraBase ω x) (ultraBase ω x) = 0 :=
  dist_self _

end Ultra

end PaperIII
