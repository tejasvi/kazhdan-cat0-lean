import PaperIII.Proofs.Codes.Bilinear
import PaperIII.Proofs.Codes.Schur
import PaperIII.Proofs.Flags.Grass
import PaperIII.Statements.Sec6b
/-!
# Theorem 6.11(b) (positive characteristic)

* `exists_isometry_baseChange`: for a field extension `K ⊆ k` and `dim_K V = dim_k W`, base change
  (Cor 4.3(iii), the Flags files' `cor_grass_iii`) followed by a linear isomorphism
  `k ⊗_K V ≅ W` is an isometric map `𝒱_K(V) → 𝒱_k(W)`; hence `γ` can only grow.
* `avg_rank_matrix_gt`: `𝔼 rank A > m − 1` for uniform `A ∈ M_m(F_q)`
  (`dim ker ≤ |ker| − 1` and `𝔼|ker A| = 1 + (q^m − 1)q^{−m}`).
* `gamma_bilinear_gt`: the cocycle principle with `c(A) = A` gives
  `γ(H_m, 𝒱(F_p^m ⊕ F_p^m)) > m − 1`.
* `thm_dichotomy_b_of_ff`: Theorem 6.11(b) from the bound of Cor 6.2 (`stmt_cor_ff_bound`).
-/

namespace PaperIII

open scoped BigOperators ENNReal Matrix
open Finset Module

namespace Dichotomy

/-! ### Base change of vector buildings -/

/-- An isometric map `𝒱_K(V) → 𝒱_k(W)` when `K ⊆ k` and `dim_K V = dim_k W`. -/
lemma exists_isometry_baseChange (K k : Type) [Field K] [Field k] [Algebra K k]
    (V W : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (h : finrank K V = finrank k W) :
    ∃ Φ : VB K V → VB k W, ∀ x y, VB.dist (Φ x) (Φ y) = VB.dist x y := by
  have e : (TensorProduct K k V) ≃ₗ[k] W :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_baseChange, h])
  refine ⟨fun x => ⟨(x.1.baseChange k).map (e : TensorProduct K k V →ₗ[k] W),
    Flg.isWFlag_map e (cor_grass_iii K k V x.1 x.1 x.2 x.2).1⟩, fun x y => ?_⟩
  show flagDist _ _ = flagDist x.1 y.1
  rw [Flg.flagDist_map _ e.injective]
  exact (cor_grass_iii K k V x.1 y.1 x.2 y.2).2

/-- `γ(G, 𝒱_K(V)) ≤ γ(G, 𝒱_k(W))` for any arc family. -/
lemma gammaArc_VB_baseChange_le {Vx ι : Type*} (arc : ι → Vx × Vx) (K k : Type) [Field K]
    [Field k] [Algebra K k] (V W : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (h : finrank K V = finrank k W) :
    gammaArc arc (VB.dist : VB K V → VB K V → ℝ) ≤ gammaArc arc (VB.dist : VB k W → VB k W → ℝ) := by
  obtain ⟨Φ, hΦ⟩ := exists_isometry_baseChange K k V W h
  exact Schur.gammaArc_mono_of_isometry arc _ _ Φ hΦ

/-! ### `𝔼 rank A > m − 1` -/

section Rank

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- `A ↦ A v`. -/
def evalAt (v : Fin m → F) : Matrix (Fin m) (Fin m) F →ₗ[F] (Fin m → F) where
  toFun A := A *ᵥ v
  map_add' A B := Matrix.add_mulVec A B v
  map_smul' c A := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma evalAt_surjective {v : Fin m → F} (hv : v ≠ 0) : Function.Surjective (evalAt v) := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  intro w
  refine ⟨Matrix.vecMulVec w (Pi.single j (v j)⁻¹), ?_⟩
  funext i
  simp only [evalAt, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro b _ hb; simp [hb]
  · simp

lemma card_evalAt_ker {v : Fin m → F} (hv : v ≠ 0) :
    Nat.card {A : Matrix (Fin m) (Fin m) F // A *ᵥ v = 0} = Fintype.card F ^ (m * m - m) := by
  have h1 := (evalAt v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (evalAt_surjective hv), finrank_top, Module.finrank_fin_fun,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1
  have h2 : Nat.card {A : Matrix (Fin m) (Fin m) F // A *ᵥ v = 0} =
      Nat.card (LinearMap.ker (evalAt v)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun A => by rw [LinearMap.mem_ker]; rfl)
  rw [h2, QCube.natCard_eq_pow_finrank F, Nat.card_eq_fintype_card]
  congr 1
  omega

lemma card_matrix : (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ) =
    (Fintype.card F : ℝ) ^ (m * m) := by
  rw [show Fintype.card (Matrix (Fin m) (Fin m) F) = Fintype.card (Fin m → Fin m → F) from rfl,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  push_cast; rfl

/-- `∑_A |ker A| = q^{m²} + (q^m − 1) q^{m² − m}`. -/
lemma sum_card_ker_matrix :
    ∑ A : Matrix (Fin m) (Fin m) F, (Nat.card (LinearMap.ker A.mulVecLin) : ℝ) =
      (Fintype.card F : ℝ) ^ (m * m) +
        ((Fintype.card F : ℝ) ^ m - 1) * (Fintype.card F : ℝ) ^ (m * m - m) := by
  classical
  have e1 : ∀ A : Matrix (Fin m) (Fin m) F, Nat.card (LinearMap.ker A.mulVecLin) =
      (Finset.univ.filter fun v : Fin m → F => A *ᵥ v = 0).card :=
    fun A => Nat.subtype_card _ fun v => by simp [LinearMap.mem_ker]
  simp_rw [e1, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have h0 : ∑ A : Matrix (Fin m) (Fin m) F, (if A *ᵥ (0 : Fin m → F) = 0 then (1 : ℝ) else 0) =
      (Fintype.card F : ℝ) ^ (m * m) := by
    simp only [Matrix.mulVec_zero, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    rw [card_matrix]
  have hne : ∀ v ∈ (Finset.univ : Finset (Fin m → F)).erase 0,
      ∑ A : Matrix (Fin m) (Fin m) F, (if A *ᵥ v = 0 then (1 : ℝ) else 0) =
        (Fintype.card F : ℝ) ^ (m * m - m) := by
    intro v hv
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
    rw [Finset.sum_boole, ← Nat.subtype_card (p := fun A : Matrix (Fin m) (Fin m) F => A *ᵥ v = 0)
      (Finset.univ.filter fun A => A *ᵥ v = 0) (fun A => by simp), card_evalAt_ker hv0]
    push_cast
    rfl
  rw [h0, Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos)]
  push_cast
  ring

/-- **`𝔼 rank A > m − 1`** for uniform `A ∈ M_m(F_q)`. -/
theorem avg_rank_matrix_gt (hm : 1 ≤ m) :
    (m : ℝ) - 1 < avg (fun A : Matrix (Fin m) (Fin m) F => (A.rank : ℝ)) := by
  classical
  set q := Fintype.card F with hq
  have hq2 : 2 ≤ q := by have := Fintype.one_lt_card (α := F); omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hpt : ∀ A : Matrix (Fin m) (Fin m) F,
      (m : ℝ) + 1 - (Nat.card (LinearMap.ker A.mulVecLin) : ℝ) ≤ (A.rank : ℝ) := by
    intro A
    have h1 := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at h1
    have h2 : Nat.card (LinearMap.ker A.mulVecLin) =
        q ^ finrank F (LinearMap.ker A.mulVecLin) := by
      rw [QCube.natCard_eq_pow_finrank F, Nat.card_eq_fintype_card]
    have h3 : finrank F (LinearMap.ker A.mulVecLin) < q ^ finrank F (LinearMap.ker A.mulVecLin) :=
      Nat.lt_pow_self (by omega)
    rw [h2]
    have h4 : (finrank F (LinearMap.ker A.mulVecLin) : ℝ) + 1 ≤
        ((q ^ finrank F (LinearMap.ker A.mulVecLin) : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : (A.rank : ℝ) + (finrank F (LinearMap.ker A.mulVecLin) : ℝ) = m := by
      exact_mod_cast h1
    linarith
  have hD : (0 : ℝ) < (q : ℝ) ^ (m * m) := by positivity
  have hcard : (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ) = (q : ℝ) ^ (m * m) := card_matrix
  rw [Fourier.avg_eq_sum, hcard, lt_div_iff₀ hD]
  have hlow : ∑ A : Matrix (Fin m) (Fin m) F,
      ((m : ℝ) + 1 - (Nat.card (LinearMap.ker A.mulVecLin) : ℝ)) ≤
      ∑ A : Matrix (Fin m) (Fin m) F, (A.rank : ℝ) := Finset.sum_le_sum fun A _ => hpt A
  rw [Finset.sum_sub_distrib, sum_card_ker_matrix, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard] at hlow
  have hpow : (q : ℝ) ^ m * (q : ℝ) ^ (m * m - m) = (q : ℝ) ^ (m * m) := by
    rw [← pow_add]
    congr 1
    have : m ≤ m * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hpos : (0 : ℝ) < (q : ℝ) ^ (m * m - m) := by positivity
  have key : ((q : ℝ) ^ m - 1) * (q : ℝ) ^ (m * m - m) < (q : ℝ) ^ (m * m) := by
    rw [← hpow]; nlinarith
  nlinarith

end Rank

/-! ### `γ(H_m, 𝒱(F_p^{2m})) > m − 1` -/

section Bilin

variable (p : ℕ) [Fact p.Prime]

lemma rank_single_ne_zero {m : ℕ} (i j : Fin m) {c : ZMod p} (hc : c ≠ 0) :
    (Matrix.single i j c).rank = 1 := by
  classical
  have : Matrix.single i j c = Matrix.vecMulVec (Pi.single i c) (Pi.single j 1) := by
    ext a b
    rw [Matrix.vecMulVec_apply]
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = j
      · subst hb; simp [Matrix.single_apply_same]
      · rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb)]; simp [hb]
    · rw [Matrix.single_apply_of_row_ne (Ne.symm ha)]; simp [ha]
  rw [this]
  refine Bilinear.rank_vecMulVec_eq_one ?_ ?_
  · intro h; exact hc (by simpa using congrFun h i)
  · intro h; exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrFun h j)

/-- **`γ(H_m, 𝒱(F_p^m ⊕ F_p^m)) > m − 1`** (cocycle principle with `c(A) = A`). -/
theorem gamma_bilinear_gt {m : ℕ} (hm : 1 ≤ m) :
    (((m : ℝ) - 1 : ℝ) : EReal) <
      ((gammaCayAdd (fun R : RankOne (ZMod p) m => R.1)
        (VB.dist : VB (ZMod p) ((Fin m → ZMod p) × (Fin m → ZMod p)) →
          VB (ZMod p) ((Fin m → ZMod p) × (Fin m → ZMod p)) → ℝ) : ℝ≥0∞) : EReal) := by
  classical
  set s : RankOne (ZMod p) m → Matrix (Fin m) (Fin m) (ZMod p) := fun R => R.1 with hs
  have : Nonempty (RankOne (ZMod p) m) :=
    ⟨⟨Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1, rank_single_ne_zero p _ _ one_ne_zero⟩⟩
  have hrneg : ∀ A : Matrix (Fin m) (Fin m) (ZMod p), (-A).rank = A.rank := by
    intro A
    unfold Matrix.rank
    rw [show (-A).mulVecLin = -A.mulVecLin from
      LinearMap.ext fun v => by
        rw [Matrix.mulVecLin_apply, LinearMap.neg_apply, Matrix.mulVecLin_apply, Matrix.neg_mulVec],
      LinearMap.range_neg]
  have hsym : ∃ σ : RankOne (ZMod p) m ≃ RankOne (ZMod p) m, ∀ i, s (σ i) = -s i :=
    ⟨⟨fun R => ⟨-R.1, by rw [hrneg]; exact R.2⟩, fun R => ⟨-R.1, by rw [hrneg]; exact R.2⟩,
      fun R => by simp, fun R => by simp⟩, fun R => rfl⟩
  have hgen : AddSubgroup.closure (Set.range s) = ⊤ := by
    rw [eq_top_iff]
    intro A _
    rw [Matrix.matrix_eq_sum_single A]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ => ?_
    by_cases hc : A i j = 0
    · rw [hc, Matrix.single_zero]; exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure ⟨⟨_, rank_single_ne_zero p i j hc⟩, rfl⟩
  let c : Matrix (Fin m) (Fin m) (ZMod p) →+ ((Fin m → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)) :=
    { toFun := Matrix.mulVecLin
      map_zero' := Matrix.mulVecLin_zero
      map_add' := Matrix.mulVecLin_add }
  have hcoc := prop_cocycle_abelian (ZMod p) (Matrix (Fin m) (Fin m) (ZMod p))
    (RankOne (ZMod p) m) s hsym hgen (Fin m → ZMod p) (Fin m → ZMod p) c
  -- the denominator is `1`
  have hden : avg (fun i : RankOne (ZMod p) m =>
      (finrank (ZMod p) (LinearMap.range (c (s i))) : ℝ)) = 1 := by
    rw [Fourier.avg_eq_sum]
    have : ∀ i : RankOne (ZMod p) m, (finrank (ZMod p) (LinearMap.range (c (s i))) : ℝ) = 1 :=
      fun i => by exact_mod_cast i.2
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  have hnum : (m : ℝ) - 1 < avg (fun A : Matrix (Fin m) (Fin m) (ZMod p) =>
      (finrank (ZMod p) (LinearMap.range (c A)) : ℝ)) :=
    avg_rank_matrix_gt (F := ZMod p) hm
  rw [hden, div_one] at hcoc
  have hnum0 : 0 ≤ avg (fun A : Matrix (Fin m) (Fin m) (ZMod p) =>
      (finrank (ZMod p) (LinearMap.range (c A)) : ℝ)) :=
    Fourier.avg_nonneg fun _ => Nat.cast_nonneg _
  calc (((m : ℝ) - 1 : ℝ) : EReal)
      < ((avg (fun A : Matrix (Fin m) (Fin m) (ZMod p) =>
          (finrank (ZMod p) (LinearMap.range (c A)) : ℝ)) : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 hnum
    _ = ((ENNReal.ofReal (avg (fun A : Matrix (Fin m) (Fin m) (ZMod p) =>
          (finrank (ZMod p) (LinearMap.range (c A)) : ℝ))) : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hnum0]
    _ ≤ _ := EReal.coe_ennreal_le_coe_ennreal_iff.2 hcoc

end Bilin

end Dichotomy

open Dichotomy in
/-- **Theorem 6.11(b)**, relative to the bound of Corollary 6.2 (`stmt_cor_ff_bound`, Algebra files). -/
theorem thm_dichotomy_b_of_ff (hff : stmt_cor_ff_bound) : stmt_thm_dichotomy_b := by
  intro k _ p _ _ m hm
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hb := lem_bilinear (ZMod p) m (by omega)
  rw [ZMod.card] at hb
  obtain ⟨-, hγ, hlt, hle⟩ := hb
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpq : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) (by linarith)
  refine ⟨?_, hle, ?_, ?_⟩
  · rw [hγ, ENNReal.ofReal_lt_ofReal_iff hpq]
    exact hlt
  · -- base change `𝒱_{F_p}(F_p^m ⊕ F_p^m) → 𝒱_k(k^{2m})`
    have h1 := gamma_bilinear_gt p (m := m) (by omega)
    have h2 := gammaArc_VB_baseChange_le (cayArcAdd fun R : RankOne (ZMod p) m => R.1)
      (ZMod p) k ((Fin m → ZMod p) × (Fin m → ZMod p)) (Fin (2 * m) → k)
      (by rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; ring)
    exact lt_of_lt_of_le h1 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h2)
  · intro n hn f hf hdeg
    have h1 := hff p n hn f hf hdeg
    have h2 := gammaArc_VB_baseChange_le (cayArc (ffGens p n f)) (ZMod p) k
      (Fin (n * f.natDegree) → ZMod p) (Fin (n * f.natDegree) → k)
      (by rw [Module.finrank_fin_fun, Module.finrank_fin_fun])
    exact h1.trans h2

end PaperIII
