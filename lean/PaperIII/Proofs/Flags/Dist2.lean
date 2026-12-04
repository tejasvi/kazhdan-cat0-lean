import PaperIII.Proofs.Flags.Dist1
import PaperIII.Proofs.Flags.Transport
import PaperIII.Statements.Sec6b
/-!
# The map `Φ` of Theorem 6.14(i) and its chamber formula

* `Flg.ecoef x W` is the length of the set of levels `t` with `x^{≥t} = W` (for proper nonzero
  `W`); for a weighted flag `x = ∑_a c_a ω_{F_a}` it is the gap `c_a` at `W = F_a` and `0`
  otherwise, so `Φ(x) = ∑_W ecoef x W · e_W ∈ ℓ²(subspaces)` is the map of main.tex l.940.
* On a closed chamber cone (frame values ordered by `σ`), `ecoef` is supported on the initial
  segments `W_j = span(b_{σ 0}, …, b_{σ j})`, with value `λ_{σ j} − λ_{σ (j+1)}`.
-/

namespace PaperIII

open Module Submodule MeasureTheory

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The coefficient of `x` at the subspace `W`. -/
noncomputable def ecoef (x : Filt k V) (W : Submodule k V) : ℝ :=
  if W = ⊥ ∨ W = ⊤ then 0 else (volume {t : ℝ | x t = W}).toReal

/-- The subspaces spanned by subsets of a basis. -/
noncomputable def frameSubs {n : ℕ} (b : Basis (Fin n) k V) : Finset (Submodule k V) :=
  (Finset.univ : Finset (Finset (Fin n))).image fun S : Finset (Fin n) => span k (b '' (↑S : Set (Fin n)))

theorem ecoef_eq_zero_of_notMem {n : ℕ} (b : Basis (Fin n) k V) (p : Fin n → ℝ)
    (W : Submodule k V) (hW : W ∉ frameSubs b) : ecoef (flagOfFrame b p) W = 0 := by
  classical
  unfold ecoef
  split_ifs with h
  · rfl
  · have : {t : ℝ | flagOfFrame b p t = W} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ht
      apply hW
      rw [frameSubs, Finset.mem_image]
      refine ⟨Finset.univ.filter (fun i => t ≤ p i), Finset.mem_univ _, ?_⟩
      rw [← ht, flagOfFrame_apply]
      congr 2
      ext i
      simp
    rw [this, measure_empty, ENNReal.toReal_zero]

/-! ### Chambers -/

/-- The frame values listed in the order `σ`, as a sequence. -/
noncomputable def seqOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then p (σ ⟨j, h⟩) else 0

/-- `σ` orders `p` decreasingly. -/
def IsAntiOrd {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) : Prop :=
  ∀ a b : Fin n, a ≤ b → p (σ b) ≤ p (σ a)

/-- The initial segment `{σ 0, …, σ j}`. -/
def segSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : Set (Fin n) := {i | ((σ.symm i : ℕ)) ≤ j}

/-- `W_j = span(b_{σ 0}, …, b_{σ j})`. -/
noncomputable def segSub {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    Submodule k V :=
  span k (b '' segSet σ j)

theorem mem_segSub {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) (j : ℕ) (i : Fin n) :
    b i ∈ segSub b σ j ↔ ((σ.symm i : ℕ)) ≤ j := by
  rw [segSub, b.self_mem_span_image]
  rfl

theorem finrank_segSub {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) (j : ℕ)
    (hj : j < n) : finrank k (segSub b σ j) = j + 1 := by
  classical
  rw [segSub, show segSet σ j = {i | ((σ.symm i : ℕ)) ≤ j} from rfl, finrank_span_image_setOf]
  have e : (Finset.univ.filter fun i : Fin n => ((σ.symm i : ℕ)) ≤ j) =
      (Finset.univ.filter fun l : Fin n => (l : ℕ) ≤ j).map σ.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h
      exact ⟨σ.symm i, h, by simp⟩
    · rintro ⟨l, hl, rfl⟩
      simpa using hl
  rw [e, Finset.card_map]
  have e2 : (Finset.univ.filter fun l : Fin n => (l : ℕ) ≤ j) =
      (Finset.range (j + 1)).attachFin (fun m hm => by rw [Finset.mem_range] at hm; omega) := by
    ext l
    simp [Finset.mem_attachFin, Nat.lt_succ_iff]
  rw [e2, Finset.card_attachFin, Finset.card_range]

theorem segSub_injective {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) {j j' : ℕ}
    (hj : j < n) (hj' : j' < n) (h : segSub b σ j = segSub b σ j') : j = j' := by
  have := congrArg (fun W : Submodule k V => finrank k W) h
  rw [finrank_segSub b σ j hj, finrank_segSub b σ j' hj'] at this
  omega

theorem segSub_ne_bot {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) {j : ℕ}
    (hj : j < n) : segSub b σ j ≠ ⊥ := by
  intro h
  have := finrank_segSub b σ j hj
  rw [h, finrank_bot] at this
  omega

theorem segSub_ne_top {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) {j : ℕ}
    (hj : j + 1 < n) : segSub b σ j ≠ ⊤ := by
  intro h
  have := finrank_segSub b σ j (by omega)
  rw [h, finrank_top, finrank_eq_card_basis b, Fintype.card_fin] at this
  omega

theorem seqOf_anti {n : ℕ} {σ : Equiv.Perm (Fin n)} {p : Fin n → ℝ} (hσ : IsAntiOrd σ p)
    {a c : ℕ} (hac : a ≤ c) (hc : c < n) : seqOf σ p c ≤ seqOf σ p a := by
  unfold seqOf
  rw [dif_pos hc, dif_pos (by omega)]
  exact hσ ⟨a, by omega⟩ ⟨c, hc⟩ hac

theorem seqOf_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (i : Fin n) :
    seqOf σ p (σ.symm i) = p i := by
  unfold seqOf
  rw [dif_pos (σ.symm i).2]
  simp

/-- The level sets of a frame point in a chamber. -/
theorem frame_eq_segSub_iff {n : ℕ} (b : Basis (Fin n) k V) {σ : Equiv.Perm (Fin n)}
    {p : Fin n → ℝ} (hσ : IsAntiOrd σ p) {j : ℕ} (hj : j + 1 < n) (t : ℝ) :
    flagOfFrame b p t = segSub b σ j ↔ t ≤ seqOf σ p j ∧ seqOf σ p (j + 1) < t := by
  have hspan : ∀ A B : Set (Fin n), span k (b '' A) = span k (b '' B) ↔ A = B := by
    intro A B
    constructor
    · intro h
      ext i
      rw [← b.self_mem_span_image (s := A), ← b.self_mem_span_image (s := B), h]
    · rintro rfl
      rfl
  rw [flagOfFrame_apply, segSub, hspan]
  constructor
  · intro h
    have h1 : σ ⟨j, by omega⟩ ∈ {i | t ≤ p i} := by
      rw [h]
      show ((σ.symm (σ ⟨j, by omega⟩) : ℕ)) ≤ j
      simp
    have h2 : σ ⟨j + 1, hj⟩ ∉ {i | t ≤ p i} := by
      rw [h]
      show ¬ ((σ.symm (σ ⟨j + 1, hj⟩) : ℕ)) ≤ j
      simp
    simp only [Set.mem_ofPred_eq, not_le] at h1 h2
    unfold seqOf
    rw [dif_pos (by omega), dif_pos hj]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    ext i
    simp only [Set.mem_ofPred_eq, segSet]
    rw [← seqOf_symm σ p i]
    constructor
    · intro hi
      by_contra hne
      push Not at hne
      have := seqOf_anti hσ (show j + 1 ≤ (σ.symm i : ℕ) by omega) (σ.symm i).2
      linarith
    · intro hi
      exact le_trans h1 (seqOf_anti hσ hi (by omega))

/-- Every level of a frame point in a chamber is `0`, `V` or some `W_j`. -/
theorem frame_level_cases {n : ℕ} (b : Basis (Fin n) k V) {σ : Equiv.Perm (Fin n)}
    {p : Fin n → ℝ} (hσ : IsAntiOrd σ p) (t : ℝ) :
    flagOfFrame b p t = ⊥ ∨ flagOfFrame b p t = ⊤ ∨
      ∃ j, j + 1 < n ∧ flagOfFrame b p t = segSub b σ j := by
  classical
  set A : Finset (Fin n) := Finset.univ.filter fun i => t ≤ p i with hA
  have hx : flagOfFrame b p t = span k (b '' (A : Set (Fin n))) := by
    rw [flagOfFrame_apply, hA, Finset.coe_filter]
    simp
  by_cases hA0 : A = ∅
  · left
    rw [hx, hA0, Finset.coe_empty, Set.image_empty, span_empty]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
    set j : ℕ := A.sup fun i => ((σ.symm i : ℕ)) with hjdef
    have hAseg : (A : Set (Fin n)) = segSet σ j := by
      ext i
      simp only [Finset.mem_coe, segSet, Set.mem_ofPred_eq]
      constructor
      · intro hi
        exact Finset.le_sup (f := fun i => ((σ.symm i : ℕ))) hi
      · intro hi
        obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_mem_eq_sup A ⟨i₀, hi₀⟩
          (fun i => ((σ.symm i : ℕ)))
        rw [← hjdef] at hmax
        have h1 : t ≤ p i₁ := (Finset.mem_filter.mp hi₁).2
        rw [hA, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, le_trans h1 ?_⟩
        rw [← seqOf_symm σ p i, ← seqOf_symm σ p i₁]
        exact seqOf_anti hσ (by rw [hmax] at hi; exact hi) (σ.symm i₁).2
    have hjn : j < n := by
      obtain ⟨i₁, -, hmax⟩ := Finset.exists_mem_eq_sup A ⟨i₀, hi₀⟩
        (fun i => ((σ.symm i : ℕ)))
      rw [← hjdef] at hmax
      rw [hmax]
      exact (σ.symm i₁).2
    rcases Nat.lt_or_ge (j + 1) n with h | h
    · right; right
      exact ⟨j, h, by rw [hx, hAseg]; rfl⟩
    · right; left
      rw [hx, hAseg]
      have : segSet σ j = Set.univ := by
        ext i
        simp only [segSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have := (σ.symm i).2
        omega
      rw [this, Set.image_univ, b.span_eq]

/-- **Chamber formula** for the coefficients of a frame point. -/
theorem ecoef_chamber {n : ℕ} (b : Basis (Fin n) k V) {σ : Equiv.Perm (Fin n)}
    {p : Fin n → ℝ} (hσ : IsAntiOrd σ p) (W : Submodule k V) :
    ecoef (flagOfFrame b p) W = ∑ j ∈ Finset.range (n - 1),
      if W = segSub b σ j then seqOf σ p j - seqOf σ p (j + 1) else 0 := by
  classical
  by_cases hW : ∃ j, j + 1 < n ∧ W = segSub b σ j
  · obtain ⟨j₀, hj₀, rfl⟩ := hW
    rw [Finset.sum_eq_single j₀]
    · rw [if_pos rfl]
      unfold ecoef
      rw [if_neg (by
        rintro (h | h)
        · exact segSub_ne_bot b σ (by omega) h
        · exact segSub_ne_top b σ hj₀ h)]
      have hset : {t : ℝ | flagOfFrame b p t = segSub b σ j₀} =
          Set.Ioc (seqOf σ p (j₀ + 1)) (seqOf σ p j₀) := by
        ext t
        rw [Set.mem_ofPred_eq, frame_eq_segSub_iff b hσ hj₀, Set.mem_Ioc]
        exact and_comm
      rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal]
      linarith [seqOf_anti hσ (Nat.le_succ j₀) hj₀]
    · intro j hj hne
      rw [if_neg]
      intro h
      exact hne (segSub_injective b σ (by omega) (by rw [Finset.mem_range] at hj; omega) h).symm
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · push Not at hW
    rw [Finset.sum_eq_zero]
    · unfold ecoef
      split_ifs with h
      · rfl
      · have : {t : ℝ | flagOfFrame b p t = W} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ht
          rcases frame_level_cases b hσ t with h1 | h1 | ⟨j, hj, h1⟩
          · exact h (Or.inl (ht ▸ h1))
          · exact h (Or.inr (ht ▸ h1))
          · exact hW j hj (ht ▸ h1)
        rw [this, measure_empty, ENNReal.toReal_zero]
    · intro j hj
      rw [if_neg]
      intro h
      exact hW j (by rw [Finset.mem_range] at hj; omega) h

end Flg

end PaperIII
