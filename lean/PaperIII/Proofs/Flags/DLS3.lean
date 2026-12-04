import PaperIII.Proofs.Flags.DLS2
/-!
# Corollary 7.5 (part 3): lower bounds for `d(x, κx)`

By Lemma 4.2(ii), `d(x, κx)² = 2∑_{a,b<D} s(a,b)` with
`s(a,b) = dim F_{min(a,b)} − dim(F_a ∩ κF_b) ≥ 0`. With `L = ν(κ) ≥ 1`:
* (A) for `L − 1 ≤ b ≤ D − 1 − L`, the vectors `κ(t^c e_j)`, `b − L < c ≤ b`, are independent
  modulo `F_b` (the `i`-th coordinate of a combination is the reduction of `p · ∑ co_c t^c`,
  of degree in `[b+1, L+b] ⊆ [b+1, D−1]`, where `κ_ij = p` has degree `L`); so `s(b,b) ≥ L`;
* (B) for `b ≤ a ≤ L − 1`, `κ e_j ∈ κF_b ∖ F_a`; so `s(a,b) ≥ 1`.
-/

namespace PaperIII

namespace DLS

open Module Submodule Polynomial Matrix

variable {Fq : Type} [Field Fq] {f : Polynomial Fq}

/-- The `F_q`-linear action of `κ ∈ SL_3(R)` on `R³`. -/
noncomputable def actE (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) :
    (Fin 3 → AdjoinRoot f) ≃ₗ[Fq] (Fin 3 → AdjoinRoot f) :=
  (Matrix.SpecialLinearGroup.toLin' κ).restrictScalars Fq

theorem actE_apply (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f))
    (v : Fin 3 → AdjoinRoot f) : actE (Fq := Fq) κ v = (κ : Matrix (Fin 3) (Fin 3) _) *ᵥ v := rfl

theorem actE_single (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) (j : Fin 3)
    (r : AdjoinRoot f) (i : Fin 3) :
    actE (Fq := Fq) κ (Pi.single j r) i = (κ : Matrix (Fin 3) (Fin 3) _) i j * r := by
  rw [actE_apply, Matrix.mulVec, dotProduct_single]

variable [FiniteDimensional Fq (AdjoinRoot f)]

/-- **Lemma 4.2(ii) for `x` and `κx`.** -/
theorem distSq_eq (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) :
    flagDistSq (dlsLevelPoint f) ((dlsLevelPoint f).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) =
        2 * ∑ a ∈ Finset.range f.natDegree, ∑ b ∈ Finset.range f.natDegree,
          ((finrank Fq (F f (min a b)) : ℝ) -
            finrank Fq ↥(F f a ⊓ (F f b).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _))) ∧
      ∀ a b, finrank Fq ↥(F f a ⊓ (F f b).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) ≤
        finrank Fq (F f (min a b)) := by
  rw [dlsLevelPoint_eq, Flg.levelPoint_map]
  refine lem_dist_ii Fq (Fin 3 → AdjoinRoot f) f.natDegree (F f) _ F_mono
    (fun a b h => Submodule.map_mono (F_mono h)) F_top ?_ ?_
  · rw [F_top, Submodule.map_top, LinearEquiv.range]
  · intro a
    rw [LinearEquiv.finrank_map_eq]

/-- **(B)**: `s(a,b) ≥ 1` for `b ≤ a ≤ L − 1`. -/
theorem summand_B (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f))
    {L : ℕ} {i j : Fin 3} (hij : (κ : Matrix (Fin 3) (Fin 3) _) i j ∉ P f (L - 1)) {a b : ℕ}
    (hba : b ≤ a) (haL : a + 1 ≤ L) (hLD : L ≤ f.natDegree) :
    finrank Fq ↥(F f a ⊓ (F f b).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) <
      finrank Fq (F f (min a b)) := by
  rw [min_eq_right hba, ← LinearEquiv.finrank_map_eq (actE (Fq := Fq) κ) (F f b)]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_right fun h => ?_
  have hw : actE (Fq := Fq) κ (Pi.single j 1) ∈ (F f b).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _) :=
    Submodule.mem_map_of_mem (by simpa using single_mem_F (f := f) j (Nat.zero_le b))
  rw [← h] at hw
  have hwa := (mem_F_iff (f := f) (by omega) _).mp hw.1 i
  rw [actE_single, mul_one] at hwa
  exact hij (P_mono (by omega) hwa)

/-- **(A)**: `s(b,b) ≥ L` for `L − 1 ≤ b ≤ D − 1 − L`. -/
theorem summand_A (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f))
    {L : ℕ} (hL : 1 ≤ L) {i j : Fin 3} (hp : (κ : Matrix (Fin 3) (Fin 3) _) i j ∈ P f L)
    (hn : (κ : Matrix (Fin 3) (Fin 3) _) i j ∉ P f (L - 1)) {b : ℕ} (hb1 : L ≤ b + 1)
    (hb2 : L + b < f.natDegree) :
    finrank Fq ↥(F f b ⊓ (F f b).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) + L ≤
      finrank Fq (F f b) := by
  classical
  set G := (F f b).map
    (actE (Fq := Fq) κ : (Fin 3 → AdjoinRoot f) →ₗ[Fq] (Fin 3 → AdjoinRoot f)) with hG
  -- the entry `κ_ij = p` with `deg p = L`
  obtain ⟨p, hpL, hpe⟩ := (mem_P_iff L _).mp hp
  have hpL' : p.natDegree = L := by
    by_contra hne
    exact hn (hpe ▸ mk_mem_P (by omega))
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hpL'
    omega
  -- the vectors `κ(t^c e_j)`, `c = b + 1 − L + c'`
  let v : Fin L → (Fin 3 → AdjoinRoot f) := fun c =>
    actE (Fq := Fq) κ (Pi.single j (AdjoinRoot.root f ^ (b + 1 - L + (c : ℕ))))
  let Φ := Fintype.linearCombination Fq v
  have hvG : ∀ c, v c ∈ G := fun c =>
    Submodule.mem_map_of_mem (single_mem_F j (by have := c.2; omega))
  have hrange : LinearMap.range Φ ≤ G := by
    rw [Fintype.range_linearCombination, span_le]
    rintro _ ⟨c, rfl⟩
    exact hvG c
  -- the key: nonzero combinations leave `F_b`
  have key : ∀ co : Fin L → Fq, co ≠ 0 → Φ co ∉ F f b := by
    intro co hco hmem
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, co c₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hco (funext h)
    set Q : Polynomial Fq := ∑ c : Fin L, C (co c) * X ^ (b + 1 - L + (c : ℕ)) with hQ
    have hcoef : Q.coeff (b + 1 - L + (c₀ : ℕ)) = co c₀ := by
      rw [hQ, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single c₀]
      · simp
      · intro c _ hc
        rw [if_neg]
        intro h
        exact hc (Fin.ext (by omega))
      · intro h
        exact absurd (Finset.mem_univ c₀) h
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hcoef
      exact hc₀ hcoef.symm
    have hQlo : b + 1 - L ≤ Q.natDegree := by
      have := le_natDegree_of_ne_zero (p := Q) (n := b + 1 - L + (c₀ : ℕ)) (by rw [hcoef]; exact hc₀)
      omega
    have hQhi : Q.natDegree ≤ b := by
      rw [hQ]
      apply natDegree_sum_le_of_forall_le
      intro c _
      have := c.2
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
    have hdeg : (p * Q).natDegree = L + Q.natDegree := by
      rw [natDegree_mul hp0 hQ0, hpL']
    -- the `i`-th coordinate of `Φ co` is `mk (p * Q)`
    have hcoord : Φ co i = AdjoinRoot.mk f (p * Q) := by
      show (∑ c, co c • v c) i = _
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, v, actE_single]
      rw [map_mul, hpe, hQ, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
        AdjoinRoot.algebraMap_eq]
      ring
    have hi := (mem_F_iff (f := f) (by omega) _).mp hmem i
    rw [hcoord] at hi
    have := natDegree_le_of_mem_P (by omega) hi
    omega
  -- dimension count
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro co h0
    by_contra hco
    exact key co hco (by rw [h0]; exact zero_mem _)
  have hrk : finrank Fq (LinearMap.range Φ) = L := by
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker), Module.finrank_fin_fun]
  have hdisj : LinearMap.range Φ ⊓ (F f b ⊓ G) = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨⟨co, rfl⟩, hw, -⟩
    rw [Submodule.mem_bot]
    by_contra hne
    have hco : co ≠ 0 := by
      rintro rfl
      exact hne (map_zero Φ)
    exact key co hco hw
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Φ) (F f b ⊓ G)
  rw [hdisj, finrank_bot, add_zero, hrk] at h1
  have h2 : LinearMap.range Φ ⊔ (F f b ⊓ G) ≤ G := sup_le hrange inf_le_right
  have h3 := Submodule.finrank_mono h2
  have h4 : finrank Fq G = finrank Fq (F f b) := LinearEquiv.finrank_map_eq _ _
  omega

/-- **(A), summed**: `d(x, κx)² ≥ 2L(D − 2L + 1)` for `1 ≤ L = ν(κ)`, `2L ≤ D`. -/
theorem distSq_ge_A (hf : 0 < f.natDegree) (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f))
    (hL1 : 1 ≤ nu hf κ) (hL2 : 2 * nu hf κ ≤ f.natDegree) :
    2 * (nu hf κ : ℝ) * ((f.natDegree : ℝ) - 2 * nu hf κ + 1) ≤
      flagDistSq (dlsLevelPoint f) ((dlsLevelPoint f).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) := by
  classical
  set L := nu hf κ with hL
  obtain ⟨i, j, hn⟩ := exists_entry_not_mem hf κ hL1
  have hp := nu_spec hf κ i j
  obtain ⟨heq, hnn⟩ := distSq_eq (Fq := Fq) κ
  rw [heq]
  set s : ℕ → ℕ → ℝ := fun a b => (finrank Fq (F f (min a b)) : ℝ) -
    finrank Fq ↥(F f a ⊓ (F f b).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) with hs
  have hs0 : ∀ a b, 0 ≤ s a b := fun a b => by
    have := hnn a b
    simp only [hs, sub_nonneg]
    exact_mod_cast this
  have hdiag : ∑ a ∈ Finset.range f.natDegree, s a a ≤
      ∑ a ∈ Finset.range f.natDegree, ∑ b ∈ Finset.range f.natDegree, s a b :=
    Finset.sum_le_sum fun a ha => Finset.single_le_sum (f := fun b => s a b)
      (fun b _ => hs0 a b) ha
  have hsub : ∑ a ∈ Finset.Ico (L - 1) (f.natDegree - L), s a a ≤
      ∑ a ∈ Finset.range f.natDegree, s a a := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      rw [Finset.mem_Ico] at ha
      rw [Finset.mem_range]
      omega
    · intro a _ _
      exact hs0 a a
  have hterm : ∀ a ∈ Finset.Ico (L - 1) (f.natDegree - L), (L : ℝ) ≤ s a a := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have h := summand_A (Fq := Fq) κ hL1 hp hn (b := a) (by omega) (by omega)
    simp only [hs]
    rw [min_self]
    have h' : (finrank Fq ↥(F f a ⊓ (F f a).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) : ℝ) + L ≤
        finrank Fq (F f a) := by exact_mod_cast h
    linarith
  have hcount : ∑ a ∈ Finset.Ico (L - 1) (f.natDegree - L), (L : ℝ) =
      (L : ℝ) * ((f.natDegree : ℝ) - 2 * L + 1) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hL1]
    push_cast
    ring
  have := Finset.sum_le_sum hterm
  rw [hcount] at this
  linarith

/-- **(B), summed**: `d(x, κx)² ≥ L(L + 1)` for `1 ≤ L = ν(κ)`. -/
theorem distSq_ge_B (hf : 0 < f.natDegree) (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f))
    (hL1 : 1 ≤ nu hf κ) :
    (nu hf κ : ℝ) * (nu hf κ + 1) ≤
      flagDistSq (dlsLevelPoint f) ((dlsLevelPoint f).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) := by
  classical
  set L := nu hf κ with hL
  have hLD : L ≤ f.natDegree - 1 := nu_le hf κ
  obtain ⟨i, j, hn⟩ := exists_entry_not_mem hf κ hL1
  obtain ⟨heq, hnn⟩ := distSq_eq (Fq := Fq) κ
  rw [heq]
  set s : ℕ → ℕ → ℝ := fun a b => (finrank Fq (F f (min a b)) : ℝ) -
    finrank Fq ↥(F f a ⊓ (F f b).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) with hs
  have hs0 : ∀ a b, 0 ≤ s a b := fun a b => by
    have := hnn a b
    simp only [hs, sub_nonneg]
    exact_mod_cast this
  have hsub : ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range (a + 1), s a b ≤
      ∑ a ∈ Finset.range f.natDegree, ∑ b ∈ Finset.range f.natDegree, s a b := by
    calc ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range (a + 1), s a b
        ≤ ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range f.natDegree, s a b := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_range] at ha
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro b hb
            rw [Finset.mem_range] at hb ⊢
            omega
          · intro b _ _
            exact hs0 a b
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            rw [Finset.mem_range] at ha ⊢
            omega
          · intro a _ _
            exact Finset.sum_nonneg fun b _ => hs0 a b
  have hterm : ∀ a ∈ Finset.range L, ∀ b ∈ Finset.range (a + 1), (1 : ℝ) ≤ s a b := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    have h := summand_B (Fq := Fq) κ hn (a := a) (b := b) (by omega) (by omega) (by omega)
    simp only [hs]
    have h' : (finrank Fq ↥(F f a ⊓ (F f b).map (actE (Fq := Fq) κ : _ →ₗ[Fq] _)) : ℝ) + 1 ≤
        finrank Fq (F f (min a b)) := by exact_mod_cast h
    linarith
  have hcount : ∀ N : ℕ, ∑ a ∈ Finset.range N, ∑ _b ∈ Finset.range (a + 1), (1 : ℝ) =
      (N : ℝ) * (N + 1) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
  have h1 : (L : ℝ) * (L + 1) / 2 ≤ ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range (a + 1), s a b := by
    rw [← hcount L]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  linarith

end DLS

end PaperIII
