import PaperIII.Proofs.Flags.HVB1
/-!
# Chambers, positions and retraction weights (towards CN for `𝒱(V)`)

* `chamberC b σ`: the complete flag `C_j = span{b_i : σ⁻¹ i < j}` of a frame `b` in the order `σ`;
* `jump C p j`: the weight of the `j`-th step of `C` at `p`, the largest `s` with
  `C_j ∩ p_s ⊊ C_{j+1} ∩ p_s`; in any frame adapted to `C` it is the frame value at position `j`
  (`jump_frame`), so the retraction onto an apartment centred at `C` is intrinsic;
* `exists_positions`: a frame adapted to `C` lists its vectors along `C`;
* `tri_inf_eq_bot`, `deg_le_of_disjoint`: a coordinate subspace of such a frame meets the opposite
  coordinate subspace of `b` trivially, so its degree for points of the apartment of `b` is at most
  that of the coordinate subspace of `b` in the same position.
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The complete flag `C_j = span{b_i : σ⁻¹ i < j}` of a frame `b` in the order `σ`. -/
def chamberC {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) (j : ℕ) : Submodule k V :=
  span k (b '' {i | ((σ.symm i : Fin n) : ℕ) < j})

theorem card_filter_symm_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {j : ℕ} (hj : j ≤ n) :
    (univ.filter fun t => ((σ.symm t : Fin n) : ℕ) < j).card = j := by
  have himg : (univ.filter fun t => ((σ.symm t : Fin n) : ℕ) < j).image
      (fun t => ((σ.symm t : Fin n) : ℕ)) = range j := by
    ext j'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hj'
      exact ⟨σ ⟨j', by omega⟩, by simp [hj'], by simp⟩
  rw [← card_image_seqOf σ, himg, Finset.card_range]

theorem finrank_span_finset {ι : Type*} [Fintype ι] (b : Basis ι k V) (S : Finset ι) :
    finrank k ↥(span k (b '' ↑S)) = S.card := by
  classical
  rw [show (↑S : Set ι) = {i | i ∈ S} from rfl, finrank_span_image_setOf]
  congr 1
  ext i
  simp

theorem finrank_chamberC {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) {j : ℕ}
    (hj : j ≤ n) : finrank k ↥(chamberC b σ j) = j := by
  classical
  rw [chamberC, finrank_span_image_setOf, card_filter_symm_lt σ hj]

theorem chamberC_mono {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) :
    Monotone (chamberC b σ) := fun _ _ h =>
  span_mono (Set.image_mono fun _ (hi : _ < _) => lt_of_lt_of_le hi h)

theorem chamberC_zero {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) :
    chamberC b σ 0 = ⊥ := by
  rw [chamberC]
  have : {i : Fin n | ((σ.symm i : Fin n) : ℕ) < 0} = ∅ := by
    ext i
    simp
  rw [this, Set.image_empty, span_empty]

theorem chamberC_top {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) {j : ℕ}
    (hj : n ≤ j) : chamberC b σ j = ⊤ := by
  rw [chamberC]
  have : {i : Fin n | ((σ.symm i : Fin n) : ℕ) < j} = Set.univ := by
    ext i
    have := (σ.symm i).2
    simp only [Set.mem_univ, iff_true]
    show ((σ.symm i : Fin n) : ℕ) < j
    omega
  rw [this, Set.image_univ, b.span_eq]

theorem segSub_eq_chamberC {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    segSub b σ j = chamberC b σ (j + 1) := by
  rw [segSub, chamberC]
  congr 2
  ext i
  show ((σ.symm i : Fin n) : ℕ) ≤ j ↔ ((σ.symm i : Fin n) : ℕ) < j + 1
  omega

/-- The weight of the `j`-th step of a chain `C` at a filtration `p`. -/
noncomputable def jump (C : ℕ → Submodule k V) (p : Filt k V) (j : ℕ) : ℝ :=
  sSup {s | finrank k ↥(C j ⊓ p s) < finrank k ↥(C (j + 1) ⊓ p s)}

/-- **The retraction weights in an adapted frame.** -/
theorem jump_frame {n : ℕ} (C : ℕ → Submodule k V) (β : Basis (Fin n) k V)
    (ε : Equiv.Perm (Fin n)) (hC : ∀ j, C j = span k (β '' {i | ((ε.symm i : Fin n) : ℕ) < j}))
    (v : Fin n → ℝ) (j : Fin n) : jump C (flagOfFrame β v) j = v (ε j) := by
  classical
  have hcnt : ∀ (j' : ℕ) (s : ℝ), finrank k ↥(C j' ⊓ flagOfFrame β v s) =
      (univ.filter fun i => ((ε.symm i : Fin n) : ℕ) < j' ∧ s ≤ v i).card := by
    intro j' s
    rw [hC, flagOfFrame_apply, span_image_inf,
      show {i | ((ε.symm i : Fin n) : ℕ) < j'} ∩ {i | s ≤ v i} =
        {i | ((ε.symm i : Fin n) : ℕ) < j' ∧ s ≤ v i} from rfl, finrank_span_image_setOf]
  have hsplit : ∀ s : ℝ,
      (univ.filter fun i => ((ε.symm i : Fin n) : ℕ) < (j : ℕ) + 1 ∧ s ≤ v i).card =
        (univ.filter fun i => ((ε.symm i : Fin n) : ℕ) < (j : ℕ) ∧ s ≤ v i).card +
          (if s ≤ v (ε j) then 1 else 0) := by
    intro s
    have hU : (univ.filter fun i => ((ε.symm i : Fin n) : ℕ) < (j : ℕ) + 1 ∧ s ≤ v i) =
        (univ.filter fun i => ((ε.symm i : Fin n) : ℕ) < (j : ℕ) ∧ s ≤ v i) ∪
          (univ.filter fun i => i = ε j ∧ s ≤ v i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge ((ε.symm i : Fin n) : ℕ) j with h | h
        · exact Or.inl ⟨h, h2⟩
        · right
          refine ⟨?_, h2⟩
          have : ε.symm i = j := Fin.ext (by omega)
          rw [← this, Equiv.apply_symm_apply]
      · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨by simp, h2⟩
    have hD : Disjoint (univ.filter fun i => ((ε.symm i : Fin n) : ℕ) < (j : ℕ) ∧ s ≤ v i)
        (univ.filter fun i => i = ε j ∧ s ≤ v i) := by
      rw [Finset.disjoint_filter]
      rintro i - ⟨h1, -⟩ ⟨rfl, -⟩
      simp at h1
    rw [hU, Finset.card_union_of_disjoint hD]
    congr 1
    split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨ε j, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, -⟩
        rfl
      · rintro rfl
        exact ⟨rfl, h⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro i - ⟨rfl, h'⟩
      exact h h'
  have hset : {s | finrank k ↥(C j ⊓ flagOfFrame β v s) <
      finrank k ↥(C ((j : ℕ) + 1) ⊓ flagOfFrame β v s)} = Set.Iic (v (ε j)) := by
    ext s
    show finrank k ↥(C j ⊓ flagOfFrame β v s) <
      finrank k ↥(C ((j : ℕ) + 1) ⊓ flagOfFrame β v s) ↔ s ≤ v (ε j)
    rw [hcnt, hcnt, hsplit]
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [jump, hset, csSup_Iic]

/-- **A frame adapted to a chamber lists its vectors along the chamber.** -/
theorem exists_positions {n : ℕ} (b b' : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n))
    (hb' : ∀ j, chamberC b σ j = span k (b' '' {i | b' i ∈ chamberC b σ j})) :
    ∃ ε' : Equiv.Perm (Fin n), ∀ j, chamberC b σ j =
      span k (b' '' {i | ((ε'.symm i : Fin n) : ℕ) < j}) := by
  classical
  have hex : ∀ i : Fin n, ∃ j, b' i ∈ chamberC b σ (j + 1) := fun i =>
    ⟨n, by rw [chamberC_top b σ (by omega)]; exact Submodule.mem_top⟩
  let pos : Fin n → ℕ := fun i => Nat.find (hex i)
  have hpos : ∀ i j, b' i ∈ chamberC b σ j ↔ pos i < j := by
    intro i j
    rcases j with _ | j
    · rw [chamberC_zero, Submodule.mem_bot]
      simp only [Nat.not_lt_zero, iff_false]
      exact b'.ne_zero i
    · constructor
      · intro h
        exact Nat.lt_succ_of_le (Nat.find_min' (hex i) h)
      · intro h
        exact chamberC_mono b σ (by omega : pos i + 1 ≤ j + 1) (Nat.find_spec (hex i))
  have hcard : ∀ j ≤ n, (univ.filter fun i => pos i < j).card = j := by
    intro j hj
    have h1 := finrank_span_image_setOf b' (fun i => b' i ∈ chamberC b σ j)
    rw [← hb' j, finrank_chamberC b σ hj] at h1
    calc (univ.filter fun i => pos i < j).card
        = (univ.filter fun i => b' i ∈ chamberC b σ j).card := by
          congr 1
          ext i
          simp [hpos]
      _ = j := h1.symm
  have hlt : ∀ i, pos i < n := fun i =>
    (hpos i n).mp (by rw [chamberC_top b σ le_rfl]; exact Submodule.mem_top)
  let p' : Fin n → Fin n := fun i => ⟨pos i, hlt i⟩
  have hinj : Function.Injective p' := by
    intro i i' h
    have hii : pos i = pos i' := congrArg Fin.val h
    have hjn : pos i < n := hlt i
    have hc : (univ.filter fun i'' => pos i'' = pos i).card = 1 := by
      have e : (univ.filter fun i'' => pos i'' < pos i + 1) =
          (univ.filter fun i'' => pos i'' < pos i) ∪ (univ.filter fun i'' => pos i'' = pos i) := by
        ext i''
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      have hd : Disjoint (univ.filter fun i'' => pos i'' < pos i)
          (univ.filter fun i'' => pos i'' = pos i) := by
        rw [Finset.disjoint_filter]
        intro i'' _ h1 h2
        omega
      have := Finset.card_union_of_disjoint hd
      rw [← e, hcard (pos i + 1) (by omega), hcard (pos i) hjn.le] at this
      omega
    exact Finset.card_le_one.mp hc.le i (by simp) i' (by simp [hii])
  refine ⟨(Equiv.ofBijective p' (Finite.injective_iff_bijective.mp hinj)).symm, fun j => ?_⟩
  rw [hb' j]
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq, Equiv.symm_symm, Equiv.ofBijective_apply]
  exact hpos i j

/-- **Triangularity**: a coordinate subspace of a frame adapted to the chamber meets the
complementary coordinate subspace of `b` trivially. -/
theorem tri_inf_eq_bot {n : ℕ} (b b' : Basis (Fin n) k V) (σ ε' : Equiv.Perm (Fin n))
    (hC : ∀ j, chamberC b σ j = span k (b' '' {i | ((ε'.symm i : Fin n) : ℕ) < j}))
    (S : Finset (Fin n)) :
    span k (b' '' ↑(S.image fun i => ε' (σ.symm i))) ⊓ span k (b '' (↑S)ᶜ) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  rw [b'.mem_span_image] at hv1
  rw [b.mem_span_image] at hv2
  by_contra hne
  have hsupp : (b'.repr v).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hne (b'.repr.map_eq_zero_iff.mp h)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (b'.repr v).support
    (fun i => ((ε'.symm i : Fin n) : ℕ)) hsupp
  have hT := hv1 (Finset.mem_coe.mpr hi₀)
  rw [Finset.coe_image, Set.mem_image] at hT
  obtain ⟨i, hiS, hi⟩ := hT
  have hj₀ : ε'.symm i₀ = σ.symm i := by rw [← hi, Equiv.symm_apply_apply]
  have hzero : b.repr v i = 0 := by
    by_contra h
    exact hv2 (Finsupp.mem_support_iff.mpr h) hiS
  have hexp : b.repr v i = ∑ i', b'.repr v i' * b.repr (b' i') i := by
    conv_lhs => rw [← b'.sum_repr v]
    rw [map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hmemC : ∀ i', b' i' ∈ chamberC b σ (((ε'.symm i' : Fin n) : ℕ) + 1) := fun i' => by
    rw [hC]
    exact subset_span ⟨i', (Nat.lt_succ_self _ : ((ε'.symm i' : Fin n) : ℕ) < ((ε'.symm i' : Fin n) : ℕ) + 1), rfl⟩
  have hnotC : ∀ i', b' i' ∉ chamberC b σ ((ε'.symm i' : Fin n) : ℕ) := fun i' => by
    rw [hC, b'.self_mem_span_image]
    exact lt_irrefl (((ε'.symm i' : Fin n) : ℕ))
  have hcoordC : ∀ (u : V) (j : ℕ), u ∈ chamberC b σ j → ∀ i'',
      j ≤ ((σ.symm i'' : Fin n) : ℕ) → b.repr u i'' = 0 := by
    intro u j hu i'' hi''
    rw [chamberC, b.mem_span_image] at hu
    by_contra h
    have : ((σ.symm i'' : Fin n) : ℕ) < j := hu (Finsupp.mem_support_iff.mpr h)
    omega
  have hdiag : b.repr (b' i₀) i ≠ 0 := by
    intro h
    apply hnotC i₀
    have h1 := hmemC i₀
    rw [chamberC, b.mem_span_image] at h1 ⊢
    intro i'' hi''
    have h2 : ((σ.symm i'' : Fin n) : ℕ) < ((ε'.symm i₀ : Fin n) : ℕ) + 1 := h1 hi''
    show ((σ.symm i'' : Fin n) : ℕ) < ((ε'.symm i₀ : Fin n) : ℕ)
    rcases Nat.lt_or_ge ((σ.symm i'' : Fin n) : ℕ) ((ε'.symm i₀ : Fin n) : ℕ) with hlt | hge
    · exact hlt
    · exfalso
      have heq : σ.symm i'' = σ.symm i := by
        rw [← hj₀]
        exact Fin.ext (by omega)
      rw [σ.symm.injective heq] at hi''
      exact (Finsupp.mem_support_iff.mp hi'') h
  have hsum : ∑ i', b'.repr v i' * b.repr (b' i') i = b'.repr v i₀ * b.repr (b' i₀) i := by
    apply Finset.sum_eq_single i₀
    · intro i' _ hne'
      by_cases hc : b'.repr v i' = 0
      · rw [hc, zero_mul]
      · have hle := hmax i' (Finsupp.mem_support_iff.mpr hc)
        have hne2 : ((ε'.symm i' : Fin n) : ℕ) ≠ ((ε'.symm i₀ : Fin n) : ℕ) := by
          intro h
          exact hne' (ε'.symm.injective (Fin.ext h))
        have hpos : ((ε'.symm i' : Fin n) : ℕ) + 1 ≤ ((σ.symm i : Fin n) : ℕ) := by
          rw [← hj₀]
          omega
        rw [hcoordC (b' i') _ (hmemC i') i hpos, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  rw [hexp, hsum] at hzero
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hi₀) hdiag hzero

variable [FiniteDimensional k V]

/-- Dimension counts of a subspace meeting the opposite coordinate subspace trivially. -/
theorem finrank_inf_le_of_disjoint {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam : ι → ℝ)
    (S : Finset ι) (W' : Submodule k V) (hW' : W' ⊓ span k (b '' (↑S)ᶜ) = ⊥) (t : ℝ) :
    finrank k ↥(W' ⊓ flagOfFrame b lam t) ≤
      finrank k ↥(span k (b '' ↑S) ⊓ flagOfFrame b lam t) := by
  classical
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W' ⊓ flagOfFrame b lam t)
    (span k (b '' (↑S)ᶜ) ⊓ flagOfFrame b lam t)
  have h2 : (W' ⊓ flagOfFrame b lam t) ⊓ (span k (b '' (↑S)ᶜ) ⊓ flagOfFrame b lam t) = ⊥ := by
    rw [eq_bot_iff, ← hW']
    exact le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_right inf_le_left)
  have h3 : (W' ⊓ flagOfFrame b lam t) ⊔ (span k (b '' (↑S)ᶜ) ⊓ flagOfFrame b lam t) ≤
      flagOfFrame b lam t := sup_le inf_le_right inf_le_right
  rw [h2, finrank_bot, add_zero] at h1
  have h4 := Submodule.finrank_mono h3
  have h5 : finrank k ↥(flagOfFrame b lam t) =
      finrank k ↥(span k (b '' ↑S) ⊓ flagOfFrame b lam t) +
        finrank k ↥(span k (b '' (↑S)ᶜ) ⊓ flagOfFrame b lam t) := by
    rw [flagOfFrame_apply, span_image_inf, span_image_inf,
      show (↑S : Set ι) ∩ {i | t ≤ lam i} = {i | i ∈ S ∧ t ≤ lam i} from rfl,
      show (↑S : Set ι)ᶜ ∩ {i | t ≤ lam i} = {i | i ∉ S ∧ t ≤ lam i} from rfl,
      finrank_span_image_setOf, finrank_span_image_setOf, finrank_span_image_setOf,
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr (fun i _ (h1 : i ∈ S ∧ _) (h2 : i ∉ S ∧ _) => h2.1 h1.1))]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  omega

/-- **Degree comparison** for points of the apartment of `b`. -/
theorem deg_le_of_disjoint {θ : ℕ → ℝ} {m : ℕ} (hθ : ∀ a b, a ≤ m → b ≤ m → a < b → θ a < θ b)
    {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam : ι → ℝ) (hlam : ∀ i, ∃ l ≤ m, θ l = lam i)
    (S : Finset ι) (W' : Submodule k V) (hW' : W' ⊓ span k (b '' (↑S)ᶜ) = ⊥)
    (hdim : finrank k W' = S.card) :
    deg θ m (flagOfFrame b lam) W' ≤ deg θ m (flagOfFrame b lam) (span k (b '' ↑S)) := by
  classical
  have htop : flagOfFrame b lam (θ 0) = ⊤ := by
    rw [flagOfFrame_apply]
    have : {i | θ 0 ≤ lam i} = Set.univ := by
      ext i
      simp only [Set.mem_univ, iff_true]
      show θ 0 ≤ lam i
      obtain ⟨l, hl, e⟩ := hlam i
      rw [← e]
      rcases Nat.eq_zero_or_pos l with h | h
      · rw [h]
      · exact (hθ 0 l (Nat.zero_le _) hl h).le
    rw [this, Set.image_univ, b.span_eq]
  unfold deg
  rw [htop, inf_top_eq, inf_top_eq, hdim, finrank_span_finset]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro l hl
  rw [Finset.mem_range] at hl
  apply mul_le_mul_of_nonneg_left
  · exact_mod_cast finrank_inf_le_of_disjoint b lam S W' hW' _
  · have := hθ l (l + 1) (by omega) (by omega) (by omega)
    linarith

end Flg

end PaperIII
