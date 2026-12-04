import PaperIII.Proofs.Flags.Transport
/-!
# Level points, Lemma 4.2(ii), Corollary 4.3(i),(ii), Lemma 4.5

* `vb_levelPoint`: level points are weighted flags, given by `−level + c` in adapted frames.
* `lem_dist_ii`: the distance formula for level points with equal dimension profiles.
* `cor_grass_i`, `cor_grass_ii`: Grassmann points and graphs.
* `lem_shift`: bounded shifts.
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The level point is the frame point of `−level + c` in an adapted frame. -/
theorem levelPoint_eq_flagOfFrame {ι : Type*} (ℓ : ℕ) (F : ℕ → Submodule k V)
    (b : Basis ι k V) (lev : ι → ℕ) (hlev : ∀ i, lev i ≤ ℓ)
    (hF : ∀ a, F a = span k (b '' {i | lev i ≤ a})) :
    levelPoint F ℓ = flagOfFrame b (fun i => -(lev i : ℝ) + levelConst F ℓ) := by
  funext s
  rw [flagOfFrame_apply]
  show (if levelConst F ℓ - s < 0 then ⊥ else F (min ℓ ⌊levelConst F ℓ - s⌋₊)) = _
  split_ifs with h
  · have he : {i | s ≤ -(lev i : ℝ) + levelConst F ℓ} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have : (0 : ℝ) ≤ lev i := Nat.cast_nonneg _
      linarith
    rw [he, Set.image_empty, span_empty]
  · push Not at h
    rw [hF]
    congr 2
    ext i
    simp only [Set.mem_ofPred_eq]
    rw [le_min_iff, Nat.le_floor_iff h]
    constructor
    · rintro ⟨_, h2⟩
      linarith
    · intro h2
      exact ⟨hlev i, by linarith⟩

theorem card_le_eq_card_le_pred_add {ι : Type*} (lev : ι → ℕ) [Fintype ι] {a : ℕ} (ha : 0 < a) :
    (Finset.univ.filter (fun i => lev i ≤ a)).card =
      (Finset.univ.filter (fun i => lev i ≤ a - 1)).card +
        (Finset.univ.filter (fun i => lev i = a)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

/-- The level point has frame-function sum `0`. -/
theorem sum_levels {ι : Type*} [Fintype ι] (ℓ : ℕ) (F : ℕ → Submodule k V)
    (b : Basis ι k V) (lev : ι → ℕ) (hlev : ∀ i, lev i ≤ ℓ)
    (hF : ∀ a, F a = span k (b '' {i | lev i ≤ a})) :
    ∑ i, (-(lev i : ℝ) + levelConst F ℓ) = 0 := by
  classical
  have hdim : ∀ a, (finrank k (F a) : ℝ) =
      ((Finset.univ.filter (fun i => lev i ≤ a)).card : ℝ) := by
    intro a
    rw [hF a, finrank_span_image_setOf]
  have hnum : ∑ a ∈ Finset.range (ℓ + 1), (a : ℝ) * ((finrank k (F a) : ℝ) -
      if a = 0 then 0 else (finrank k (F (a - 1)) : ℝ)) = ∑ i, (lev i : ℝ) := by
    have h1 : ∀ a ∈ Finset.range (ℓ + 1), (a : ℝ) * ((finrank k (F a) : ℝ) -
        if a = 0 then 0 else (finrank k (F (a - 1)) : ℝ)) =
        ∑ i ∈ Finset.univ.filter (fun i => lev i = a), (lev i : ℝ) := by
      intro a _
      rw [Finset.sum_congr rfl (g := fun _ => (a : ℝ))
        (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · simp only [show a ≠ 0 by omega, ↓reduceIte]
        rw [hdim, hdim, card_le_eq_card_le_pred_add lev ha]
        push_cast
        ring
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to
      (fun i _ => Finset.mem_range.mpr (by have := hlev i; omega)) _
  have hM : (finrank k V : ℝ) = (Fintype.card ι : ℝ) := by rw [finrank_eq_card_basis b]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_neg_distrib]
  unfold levelConst
  rw [hnum, ← hM]
  rcases eq_or_ne (finrank k V : ℝ) 0 with h0 | h0
  · have hι : Fintype.card ι = 0 := by exact_mod_cast hM ▸ h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    simp
  · field_simp
    ring

/-- Levels of an adapted basis of a chain `F_0 ⊆ ⋯ ⊆ F_ℓ = V`. -/
theorem exists_levels {ι : Type*} (b : Basis ι k V) (F : ℕ → Submodule k V) (hF : Monotone F)
    (ℓ : ℕ) (hℓ : F ℓ = ⊤) (hb : ∀ a, F a = span k (b '' {i | b i ∈ F a})) :
    ∃ lev : ι → ℕ, (∀ i, lev i ≤ ℓ) ∧ ∀ a, F a = span k (b '' {i | lev i ≤ a}) := by
  classical
  have hex : ∀ i, ∃ a, b i ∈ F a := fun i => ⟨ℓ, by rw [hℓ]; exact mem_top⟩
  refine ⟨fun i => Nat.find (hex i), fun i => Nat.find_min' (hex i) (by rw [hℓ]; exact mem_top),
    fun a => ?_⟩
  rw [hb a]
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    exact Nat.find_min' (hex i) h
  · intro h
    exact hF h (Nat.find_spec (hex i))

variable [FiniteDimensional k V]

/-- Common adapted frame of two chains, with levels. -/
theorem exists_common_levels {F G : ℕ → Submodule k V} (hF : Monotone F) (hG : Monotone G)
    {ℓ ℓ' : ℕ} (hFℓ : F ℓ = ⊤) (hGℓ : G ℓ' = ⊤) :
    ∃ (b : Basis (Fin (finrank k V)) k V) (levF levG : Fin (finrank k V) → ℕ),
      (∀ i, levF i ≤ ℓ) ∧ (∀ a, F a = span k (b '' {i | levF i ≤ a})) ∧
      (∀ i, levG i ≤ ℓ') ∧ (∀ a, G a = span k (b '' {i | levG i ≤ a})) := by
  obtain ⟨b, hb⟩ := exists_basis_adapted (Set.range F) (Set.range G)
    (isChain_range_of_monotone hF) (isChain_range_of_monotone hG)
  obtain ⟨levF, h1, h2⟩ := exists_levels b F hF ℓ hFℓ (fun a => hb (F a) (Or.inl ⟨a, rfl⟩))
  obtain ⟨levG, h3, h4⟩ := exists_levels b G hG ℓ' hGℓ (fun a => hb (G a) (Or.inr ⟨a, rfl⟩))
  exact ⟨b, levF, levG, h1, h2, h3, h4⟩

theorem isWFlag_levelPoint {F : ℕ → Submodule k V} (hF : Monotone F) {ℓ : ℕ} (hℓ : F ℓ = ⊤) :
    IsWFlag (levelPoint F ℓ) := by
  obtain ⟨b, lev, -, hlev, hFb, -, -⟩ := exists_common_levels hF hF hℓ hℓ
  rw [levelPoint_eq_flagOfFrame ℓ F b lev hlev hFb]
  exact isWFlag_flagOfFrame b _ (sum_levels ℓ F b lev hlev hFb)

omit [FiniteDimensional k V] in
theorem sum_ind_ge (α ℓ : ℕ) (h : α ≤ ℓ) :
    ∑ a ∈ Finset.range ℓ, (if α ≤ a then (1 : ℝ) else 0) = ℓ - α := by
  rw [Finset.sum_boole]
  have he : (Finset.range ℓ).filter (fun a => α ≤ a) = Finset.Ico α ℓ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [he, Nat.card_Ico, Nat.cast_sub h]

omit [FiniteDimensional k V] in
theorem sq_sub_eq_sum (α β ℓ : ℕ) (hα : α ≤ ℓ) (hβ : β ≤ ℓ) :
    ((α : ℝ) - β) ^ 2 = ∑ a ∈ Finset.range ℓ, ∑ c ∈ Finset.range ℓ,
      ((if α ≤ min a c then (1 : ℝ) else 0) + (if β ≤ min a c then 1 else 0) -
        (if α ≤ a ∧ β ≤ c then 1 else 0) - (if β ≤ a ∧ α ≤ c then 1 else 0)) := by
  have h1 : ((α : ℝ) - β) = ∑ a ∈ Finset.range ℓ,
      ((if β ≤ a then (1 : ℝ) else 0) - (if α ≤ a then 1 else 0)) := by
    rw [Finset.sum_sub_distrib, sum_ind_ge α ℓ hα, sum_ind_ge β ℓ hβ]
    ring
  rw [h1, sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  by_cases ha : α ≤ a <;> by_cases hc : α ≤ c <;> by_cases ha' : β ≤ a <;>
    by_cases hc' : β ≤ c <;> simp [ha, hc, ha', hc']

end Flg

/-- **Level points** (main.tex l.440). -/
theorem vb_levelPoint : stmt_vb_levelPoint := by
  intro k _ V _ _ _ ℓ F hF hℓ
  exact ⟨Flg.isWFlag_levelPoint hF hℓ, fun ι _ b lev hlev hFb =>
    ⟨Flg.levelPoint_eq_flagOfFrame ℓ F b lev hlev hFb, Flg.sum_levels ℓ F b lev hlev hFb⟩⟩

/-- **Lemma 4.2(ii)** (main.tex l.445–449). -/
theorem lem_dist_ii : stmt_lem_dist_ii := by
  intro k _ V _ _ _ ℓ F G hF hG hFℓ hGℓ hdim
  refine ⟨?_, ?_⟩
  · classical
    obtain ⟨b, α, β, hα, hFb, hβ, hGb⟩ := Flg.exists_common_levels hF hG hFℓ hGℓ
    have hc : levelConst F ℓ = levelConst G ℓ := by simp only [levelConst, hdim]
    rw [Flg.levelPoint_eq_flagOfFrame ℓ F b α hα hFb,
      Flg.levelPoint_eq_flagOfFrame ℓ G b β hβ hGb, Flg.flagDistSq_flagOfFrame, hc]
    have hFm : ∀ m, (finrank k (F m) : ℝ) =
        ∑ i, (if α i ≤ m then (1 : ℝ) else 0) := by
      intro m
      rw [hFb m, Flg.finrank_span_image_setOf, Finset.natCast_card_filter]
    have hGm : ∀ m, (finrank k (F m) : ℝ) =
        ∑ i, (if β i ≤ m then (1 : ℝ) else 0) := by
      intro m
      rw [hdim m, hGb m, Flg.finrank_span_image_setOf, Finset.natCast_card_filter]
    have hFG : ∀ a c, (finrank k ↥(F a ⊓ G c) : ℝ) =
        ∑ i, (if α i ≤ a ∧ β i ≤ c then (1 : ℝ) else 0) := by
      intro a c
      rw [hFb a, hGb c, Flg.span_image_inf]
      rw [show {i | α i ≤ a} ∩ {i | β i ≤ c} = {i | α i ≤ a ∧ β i ≤ c} from rfl,
        Flg.finrank_span_image_setOf, Finset.natCast_card_filter]
    -- the left side as a triple sum
    have hL : ∑ i, ((-(α i : ℝ) + levelConst G ℓ) - (-(β i : ℝ) + levelConst G ℓ)) ^ 2 =
        ∑ a ∈ Finset.range ℓ, ∑ c ∈ Finset.range ℓ, ∑ i,
          ((if β i ≤ min a c then (1 : ℝ) else 0) + (if α i ≤ min a c then 1 else 0) -
            (if β i ≤ a ∧ α i ≤ c then 1 else 0) - (if α i ≤ a ∧ β i ≤ c then 1 else 0)) := by
      have h1 : ∀ i, ((-(α i : ℝ) + levelConst G ℓ) - (-(β i : ℝ) + levelConst G ℓ)) ^ 2 =
          ∑ a ∈ Finset.range ℓ, ∑ c ∈ Finset.range ℓ,
            ((if β i ≤ min a c then (1 : ℝ) else 0) + (if α i ≤ min a c then 1 else 0) -
              (if β i ≤ a ∧ α i ≤ c then 1 else 0) - (if α i ≤ a ∧ β i ≤ c then 1 else 0)) := by
        intro i
        rw [show ((-(α i : ℝ) + levelConst G ℓ) - (-(β i : ℝ) + levelConst G ℓ)) ^ 2 =
          ((β i : ℝ) - α i) ^ 2 by ring]
        exact Flg.sq_sub_eq_sum (β i) (α i) ℓ (hβ i) (hα i)
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hL]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [← hFm]
    simp_rw [← hGm]
    simp_rw [← hFG]
    -- swap the order in the `β ≤ a ∧ α ≤ c` term
    have hswap : ∑ a ∈ Finset.range ℓ, ∑ c ∈ Finset.range ℓ,
        ∑ i, (if β i ≤ a ∧ α i ≤ c then (1 : ℝ) else 0) =
        ∑ a ∈ Finset.range ℓ, ∑ c ∈ Finset.range ℓ, (finrank k ↥(F a ⊓ G c) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hFG]
      exact Finset.sum_congr rfl fun i _ => if_congr and_comm rfl rfl
    rw [hswap]
    ring
  · intro a c
    rcases le_total a c with h | h
    · rw [min_eq_left h]
      exact Submodule.finrank_mono inf_le_left
    · rw [min_eq_right h, hdim c]
      exact Submodule.finrank_mono inf_le_right

end PaperIII
