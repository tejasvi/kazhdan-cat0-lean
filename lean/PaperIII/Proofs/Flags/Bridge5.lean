import PaperIII.Proofs.Flags.Bridge4
/-!
# Theorem 6.16(a), assembly (`thm_bridge_a`)

For a weighted flag `x ≠ o` with frame values on the grid `θ_0 < ⋯ < θ_m`, subspaces
`F_j = V^{≥θ_{j+1}}` and gaps `w_j`:
* `d(x, gx)² = 2 ∑_{j,j'} w_j w_{j'} K_{jj'}(g)` with `K ≥ 0`, and `d(x, gx)² ≤ 4|x|²`;
* `|x|² ≤ 2 ∑_{lo} w w dim(F_j ∩ F_{j'}) + 2 ∑_{hi} w w dim(F_j^⊥ ∩ F_{j'}^⊥)`;
* the key inequality in `V` (low part) and in `V*` (high part, `K` unchanged) gives
  `∑_s d(x, sx)² ≥ (ε²/72)|x|²`, hence `R(x) ≤ 4|x|² |S| / ((ε²/72)|x|²) = 288|S|/ε²`.
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Values of a frame of a filtration with the same multiplicities lie in the value set. -/
theorem mem_image_of_mult {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : Basis ι k V)
    (b' : Basis ι' k V) (lam : ι → ℝ) (lam' : ι' → ℝ)
    (h : ∀ s, (flagOfFrame b' lam').mult s = (flagOfFrame b lam).mult s) (i : ι') :
    lam' i ∈ Finset.univ.image lam := by
  classical
  have h1 := mult_flagOfFrame b lam (lam' i)
  have h2 := mult_flagOfFrame b' lam' (lam' i)
  rw [← h, h2] at h1
  have hpos : 0 < (Finset.univ.filter (fun i' => lam' i' = lam' i)).card :=
    Finset.card_pos.mpr ⟨i, by simp⟩
  rw [h1] at hpos
  obtain ⟨i', hi'⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hi'
  exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hi'.2⟩

/-- Keeping only the diagonal blocks of a nonnegative double sum. -/
theorem sum_sq_ge_blocks (T : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (G : ℕ → ℕ → ℝ)
    (hG : ∀ j ∈ T, ∀ j' ∈ T, 0 ≤ G j j') :
    ∑ j ∈ T.filter p, ∑ j' ∈ T.filter p, G j j' +
        ∑ j ∈ T.filter (fun j => ¬ p j), ∑ j' ∈ T.filter (fun j => ¬ p j), G j j' ≤
      ∑ j ∈ T, ∑ j' ∈ T, G j j' := by
  rw [← Finset.sum_filter_add_sum_filter_not T p (fun j => ∑ j' ∈ T, G j j')]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro j' hj' _
    exact hG j (Finset.mem_filter.mp hj).1 j' hj'
  · apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro j' hj' _
    exact hG j (Finset.mem_filter.mp hj).1 j' hj'

theorem swap_identity (T : Finset ℕ) (w : ℕ → ℝ) (A B B' : ℕ → ℕ → ℝ)
    (hB : ∀ j j', B' j j' = B j' j) :
    ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * (A j j' + A j j' - B j j' - B' j j') =
      2 * ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * (A j j' - B j j') := by
  have hswap : ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * B' j j' = ∑ j ∈ T, ∑ j' ∈ T, w j * w j' * B j j' := by
    simp_rw [hB]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  have e : ∀ j j', w j * w j' * (A j j' + A j j' - B j j' - B' j j') =
      2 * (w j * w j' * (A j j' - B j j')) + (w j * w j' * B j j' - w j * w j' * B' j j') := by
    intro j j'
    ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, hswap, sub_self, add_zero,
    Finset.mul_sum]

variable [FiniteDimensional k V]

/-- **Theorem 6.16(a), weighted flags.** -/
theorem bridge_flag {Q : Type*} [Group Q] [Finite Q] {I : Type*} [Finite I] [Nonempty I]
    (s : I → Q) (hsymm : IsSymmFamily s) (ρ : Representation k Q V) (hM : 2 ≤ finrank k V)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hexp : IsDimExpander ρ s ε)
    (hexp' : IsDimExpander ρ.dual s ε) (x : Filt k V) (hx : IsWFlag x) (hxo : x ≠ apex k V) :
    orbitRatio s (fun g x => x.map (ρ g)) flagDist x ≤ 288 * (Nat.card I : ℝ) / ε ^ 2 := by
  classical
  cases nonempty_fintype Q
  cases nonempty_fintype I
  obtain ⟨b, lam, -, hxb, -, hsum, -⟩ := exists_common_frame hx hx
  have : Nonempty (Fin (finrank k V)) := ⟨⟨0, by omega⟩⟩
  set N : ℝ := ∑ i, lam i ^ 2 with hN
  have hcard : (Fintype.card (Fin (finrank k V)) : ℝ) = finrank k V := by simp
  -- `|x|² > 0`
  have hNpos : 0 < N := by
    by_contra hle
    push Not at hle
    have hall : ∀ i, lam i = 0 := by
      intro i
      have h1 : lam i ^ 2 ≤ N :=
        Finset.single_le_sum (f := fun i => lam i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (lam i)]
    apply hxo
    rw [hxb]
    funext t
    rw [flagOfFrame_apply]
    simp only [hall]
    show span k (b '' {_i | t ≤ 0}) = if t ≤ 0 then ⊤ else ⊥
    split_ifs with ht
    · have : {_i : Fin (finrank k V) | t ≤ 0} = Set.univ := Set.eq_univ_of_forall fun _ => ht
      rw [this, Set.image_univ, b.span_eq]
    · have : {_i : Fin (finrank k V) | t ≤ 0} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => ht h
      rw [this, Set.image_empty, span_empty]
  -- the grid
  obtain ⟨θ, m, hθ, hθS, hθmem⟩ := exists_grid (Finset.univ.image lam)
    (Finset.univ_nonempty.image lam)
  have hlam : ∀ i, ∃ k ≤ m, θ k = lam i :=
    fun i => hθS _ (Finset.mem_image_of_mem lam (Finset.mem_univ i))
  set w : ℕ → ℝ := fun j => θ (j + 1) - θ j with hwdef
  have hw : ∀ j ∈ range m, 0 ≤ w j := fun j hj => by
    rw [Finset.mem_range] at hj
    exact (sub_pos.mpr (hθ j (j + 1) (by omega) (by omega) (by omega))).le
  set F : ℕ → Submodule k V := fun j => x (θ (j + 1)) with hFdef
  have hFb : ∀ j, F j = flagOfFrame b lam (θ (j + 1)) := fun j => by
    show x (θ (j + 1)) = _
    rw [hxb]
  have hchain : ∀ j j', F j ≤ F j' ∨ F j' ≤ F j := by
    intro j j'
    rcases le_total (θ (j + 1)) (θ (j' + 1)) with h | h
    · exact Or.inr (hx.anti h)
    · exact Or.inl (hx.anti h)
  have hdim1 : ∀ j ∈ range m, 1 ≤ finrank k (F j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hθmem m)
    rw [hFb, flagOfFrame_apply, finrank_span_image_setOf]
    apply Finset.card_pos.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hi]
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · exact (hθ _ _ (by omega) le_rfl h).le
    · rw [show j + 1 = m by omega]
  have hdim2 : ∀ j ∈ range m, finrank k (F j) + 1 ≤ finrank k V := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (hθmem 0)
    rw [hFb, flagOfFrame_apply, finrank_span_image_setOf]
    have hlt : (Finset.univ.filter (fun i => θ (j + 1) ≤ lam i)).card <
        (Finset.univ : Finset (Fin (finrank k V))).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨i₀, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter]
      rintro ⟨-, h⟩
      rw [hi₀] at h
      exact absurd h (not_le.mpr (hθ 0 (j + 1) (by omega) (by omega) (by omega)))
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  -- notation for the intersection dimensions
  set D : ℕ → ℕ → ℝ := fun j j' => (finrank k ↥(F j ⊓ F j') : ℝ) with hD
  set C : Q → ℕ → ℕ → ℝ := fun g j j' => (finrank k ↥(F j ⊓ (F j').map (ρ g)) : ℝ) with hC
  have hK0 : ∀ g j j', 0 ≤ D j j' - C g j j' := by
    intro g j j'
    have h := finrank_inf_map_le (F j) (F j') (repE ρ g) (hchain j j')
    rw [repE_coe] at h
    have : (finrank k ↥(F j ⊓ (F j').map (ρ g)) : ℝ) ≤ finrank k ↥(F j ⊓ F j') := by
      exact_mod_cast h
    simp only [hD, hC]
    linarith
  -- distance formula and the bound `≤ 4|x|²`
  have hdist : ∀ g, flagDistSq x (x.map (ρ g)) =
      2 * ∑ j ∈ range m, ∑ j' ∈ range m, w j * w j' * (D j j' - C g j j') ∧
      flagDistSq x (x.map (ρ g)) ≤ 4 * N := by
    intro g
    obtain ⟨b', lam', mu', ex', ey', -, -⟩ :=
      exists_common_frame hx (isWFlag_map (repE ρ g) hx)
    rw [repE_coe] at ey'
    have hmult : ∀ t, (flagOfFrame b' mu').mult t = (flagOfFrame b lam).mult t := by
      intro t
      rw [← ey', ← hxb, mult_map (ρ g) (rep_injective' ρ g)]
    have hlam' : ∀ i, ∃ k ≤ m, θ k = lam' i := fun i =>
      hθS _ (mem_image_of_mult b b' lam lam' (fun t => by rw [← ex', ← hxb]) i)
    have hmu' : ∀ i, ∃ k ≤ m, θ k = mu' i := fun i =>
      hθS _ (mem_image_of_mult b b' lam mu' hmult i)
    have hA : ∀ j, F j = flagOfFrame b' lam' (θ (j + 1)) := fun j => by
      show x (θ (j + 1)) = _
      rw [ex']
    have hB : ∀ j, (fun j => (F j).map (ρ g)) j = flagOfFrame b' mu' (θ (j + 1)) := fun j => by
      show (x (θ (j + 1))).map (ρ g) = _
      rw [← ey']
      rfl
    refine ⟨?_, ?_⟩
    · rw [ey', ex', flagDistSq_grid b' lam' mu' θ m hθ hlam' hmu' F (fun j => (F j).map (ρ g)) hA hB]
      have hFF : ∀ j j', (finrank k ↥((F j).map (ρ g) ⊓ (F j').map (ρ g)) : ℝ) =
          finrank k ↥(F j ⊓ F j') := by
        intro j j'
        rw [← repE_coe ρ g, finrank_map_inf _ (repE ρ g).injective]
      simp only [hFF]
      exact swap_identity (range m) (fun j => θ (j + 1) - θ j)
        (fun j j' => (finrank k ↥(F j ⊓ F j') : ℝ))
        (fun j j' => (finrank k ↥(F j ⊓ (F j').map (ρ g)) : ℝ))
        (fun j j' => (finrank k ↥((F j).map (ρ g) ⊓ F j') : ℝ))
        (fun j j' => by
          show (finrank k ↥((F j).map (ρ g) ⊓ F j') : ℝ) = finrank k ↥(F j' ⊓ (F j).map (ρ g))
          rw [inf_comm])
    · rw [ey', ex', flagDistSq_flagOfFrame]
      have h2 : ∑ i, lam' i ^ 2 = N := by
        rw [hN, ← sum_mult_flagOfFrame b' lam' (fun t => t ^ 2),
          ← sum_mult_flagOfFrame b lam (fun t => t ^ 2), ← ex', ← hxb]
      have h3 : ∑ i, mu' i ^ 2 = N := by
        rw [hN, ← sum_mult_flagOfFrame b' mu' (fun t => t ^ 2),
          ← sum_mult_flagOfFrame b lam (fun t => t ^ 2)]
        simp_rw [hmult]
      calc ∑ i, (lam' i - mu' i) ^ 2 ≤ ∑ i, (2 * lam' i ^ 2 + 2 * mu' i ^ 2) :=
            Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (lam' i + mu' i)]
        _ = 4 * N := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h3]
            ring
  -- the splitting of the norm
  set p : ℕ → Prop := fun j => 2 * finrank k (F j) ≤ finrank k V with hp
  set Lo := (range m).filter p
  set Hi := (range m).filter (fun j => ¬ p j)
  set Dp : ℕ → ℕ → ℝ := fun j j' =>
    (finrank k ↥((F j).dualAnnihilator ⊓ (F j').dualAnnihilator) : ℝ) with hDp
  have hnorm : N ≤ 2 * ∑ j ∈ Lo, ∑ j' ∈ Lo, w j * w j' * D j j' +
      2 * ∑ j ∈ Hi, ∑ j' ∈ Hi, w j * w j' * Dp j j' := by
    have h := norm_split b lam hsum θ m hθ hlam F hFb p
    rw [hcard] at h
    refine le_trans h (add_le_add ?_ ?_)
    · apply mul_le_mul_of_nonneg_left _ zero_le_two
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro j' hj'
      have hww : 0 ≤ w j * w j' :=
        mul_nonneg (hw j (Finset.mem_filter.mp hj).1) (hw j' (Finset.mem_filter.mp hj').1)
      apply mul_le_mul_of_nonneg_left _ hww
      have : 0 ≤ (finrank k (F j) : ℝ) * finrank k (F j') / finrank k V := by positivity
      simp only [hD]
      linarith
    · apply mul_le_mul_of_nonneg_left _ zero_le_two
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro j' hj'
      have hww : 0 ≤ w j * w j' :=
        mul_nonneg (hw j (Finset.mem_filter.mp hj).1) (hw j' (Finset.mem_filter.mp hj').1)
      apply mul_le_mul_of_nonneg_left _ hww
      -- `D − m m'/M = D^⊥ − (M − m)(M − m')/M`
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (F j) (F j')
      have h2 : (Dp j j') = finrank k V - finrank k ↥(F j ⊔ F j') := by
        simp only [hDp]
        rw [← Submodule.dualAnnihilator_sup_eq, finrank_dualAnnihilator]
      have h1' : (finrank k ↥(F j ⊔ F j') : ℝ) + finrank k ↥(F j ⊓ F j') =
          finrank k (F j) + finrank k (F j') := by exact_mod_cast h1
      have hmj : (finrank k (F j) : ℝ) ≤ finrank k V := by exact_mod_cast Submodule.finrank_le (F j)
      have hmj' : (finrank k (F j') : ℝ) ≤ finrank k V := by exact_mod_cast Submodule.finrank_le (F j')
      have hMpos : (0 : ℝ) < finrank k V := by
        have : (2 : ℝ) ≤ finrank k V := by exact_mod_cast hM
        linarith
      have hq : 0 ≤ ((finrank k V : ℝ) - finrank k (F j)) * (finrank k V - finrank k (F j')) / finrank k V :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hMpos.le
      have e : (finrank k ↥(F j ⊓ F j') : ℝ) - finrank k (F j) * finrank k (F j') / finrank k V =
          Dp j j' - ((finrank k V : ℝ) - finrank k (F j)) * (finrank k V - finrank k (F j')) /
            finrank k V := by
        rw [h2, show (finrank k ↥(F j ⊓ F j') : ℝ) =
          finrank k (F j) + finrank k (F j') - finrank k ↥(F j ⊔ F j') by linarith]
        field_simp
        ring
      linarith
  -- the key inequality, low part in `V`
  have hLo : ε ^ 2 / 72 * ∑ j ∈ Lo, ∑ j' ∈ Lo, w j * w j' * D j j' ≤
      ∑ i, ∑ j ∈ Lo, ∑ j' ∈ Lo, w j * w j' * (D j j' - C (s i) j j') :=
    key_expander s hsymm ρ ε hε hε1 hexp Lo F
      (fun j _ j' _ => hchain j j')
      (fun j hj => hdim1 j (Finset.mem_filter.mp hj).1)
      (fun j hj => (Finset.mem_filter.mp hj).2) w
      (fun j hj => hw j (Finset.mem_filter.mp hj).1)
  -- the key inequality, high part in `V*`
  have hHi : ε ^ 2 / 72 * ∑ j ∈ Hi, ∑ j' ∈ Hi, w j * w j' * Dp j j' ≤
      ∑ i, ∑ j ∈ Hi, ∑ j' ∈ Hi, w j * w j' * (D j j' - C (s i) j j') := by
    have h := key_expander s hsymm ρ.dual ε hε hε1 hexp' Hi (fun j => (F j).dualAnnihilator)
      (fun j _ j' _ => by
        rcases hchain j j' with h | h
        · exact Or.inr (Submodule.dualAnnihilator_anti h)
        · exact Or.inl (Submodule.dualAnnihilator_anti h))
      (fun j hj => by
        have h1 : (finrank k ↥(F j).dualAnnihilator : ℝ) = finrank k V - finrank k (F j) :=
          finrank_dualAnnihilator (F j)
        have h2 := hdim2 j (Finset.mem_filter.mp hj).1
        have : (1 : ℝ) ≤ finrank k ↥(F j).dualAnnihilator := by
          rw [h1]
          have : (finrank k (F j) : ℝ) + 1 ≤ finrank k V := by exact_mod_cast h2
          linarith
        exact_mod_cast this)
      (fun j hj => by
        have h1 : (finrank k ↥(F j).dualAnnihilator : ℝ) = finrank k V - finrank k (F j) :=
          finrank_dualAnnihilator (F j)
        have h2 := (Finset.mem_filter.mp hj).2
        simp only [hp, not_le] at h2
        have : (2 : ℝ) * finrank k ↥(F j).dualAnnihilator ≤ finrank k (Module.Dual k V) := by
          rw [h1, Subspace.dual_finrank_eq]
          have : (finrank k V : ℝ) < 2 * finrank k (F j) := by exact_mod_cast h2
          linarith
        exact_mod_cast this) w
      (fun j hj => hw j (Finset.mem_filter.mp hj).1)
    simp_rw [K_dual ρ] at h
    exact h
  -- the denominator
  have hden : ε ^ 2 / 72 * N ≤ ∑ i, flagDistSq x (x.map (ρ (s i))) := by
    have hsplit : ∀ i, 2 * (∑ j ∈ Lo, ∑ j' ∈ Lo, w j * w j' * (D j j' - C (s i) j j') +
        ∑ j ∈ Hi, ∑ j' ∈ Hi, w j * w j' * (D j j' - C (s i) j j')) ≤
        flagDistSq x (x.map (ρ (s i))) := by
      intro i
      rw [(hdist (s i)).1]
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      exact sum_sq_ge_blocks (range m) p _ fun j hj j' hj' =>
        mul_nonneg (mul_nonneg (hw j hj) (hw j' hj')) (hK0 _ _ _)
    calc ε ^ 2 / 72 * N
        ≤ ε ^ 2 / 72 * (2 * ∑ j ∈ Lo, ∑ j' ∈ Lo, w j * w j' * D j j' +
            2 * ∑ j ∈ Hi, ∑ j' ∈ Hi, w j * w j' * Dp j j') :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ ∑ i, 2 * (∑ j ∈ Lo, ∑ j' ∈ Lo, w j * w j' * (D j j' - C (s i) j j') +
            ∑ j ∈ Hi, ∑ j' ∈ Hi, w j * w j' * (D j j' - C (s i) j j')) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          nlinarith [hLo, hHi]
      _ ≤ ∑ i, flagDistSq x (x.map (ρ (s i))) := Finset.sum_le_sum fun i _ => hsplit i
  -- the ratio
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ∀ g, flagDist x (x.map (ρ g)) ^ 2 = flagDistSq x (x.map (ρ g)) := fun g =>
    flagDist_sq hx (isWFlag_map (repE ρ g) hx)
  unfold orbitRatio
  simp_rw [hsq]
  rw [Nat.card_eq_fintype_card, avg_eq_sum, avg_eq_sum]
  have hnum : (∑ g, flagDistSq x (x.map (ρ g))) / Fintype.card Q ≤ 4 * N := by
    rw [div_le_iff₀ hQ]
    calc ∑ g, flagDistSq x (x.map (ρ g)) ≤ ∑ _g : Q, 4 * N :=
          Finset.sum_le_sum fun g _ => (hdist g).2
      _ = 4 * N * Fintype.card Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hden' : ε ^ 2 / 72 * N / Fintype.card I ≤
      (∑ i, flagDistSq x (x.map (ρ (s i)))) / Fintype.card I :=
    div_le_div_of_nonneg_right hden hI.le
  have hdpos : 0 < ε ^ 2 / 72 * N / Fintype.card I := by positivity
  calc (∑ g, flagDistSq x (x.map (ρ g))) / Fintype.card Q /
        ((∑ i, flagDistSq x (x.map (ρ (s i)))) / Fintype.card I)
      ≤ 4 * N / (ε ^ 2 / 72 * N / Fintype.card I) :=
        div_le_div₀ (by positivity) hnum hdpos hden'
    _ = 288 * (Fintype.card I : ℝ) / ε ^ 2 := by
        field_simp
        ring

end Flg

/-- **Theorem 6.16(a)** (main.tex l.974). -/
theorem thm_bridge_a : stmt_thm_bridge_a := by
  intro k _ Q _ _ I _ _ s hsymm _ V _ _ _ ρ hM ε hε hε1 hexp hexp'
  exact ⟨fun W hW0 hW1 => Flg.bridge_grass s ρ ε hε hexp hexp' W hW0 hW1,
    fun x hx hxo => Flg.bridge_flag s hsymm ρ hM ε hε hε1 hexp hexp' x hx hxo⟩

end PaperIII
