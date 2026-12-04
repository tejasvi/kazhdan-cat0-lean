import PaperIII.Proofs.Flags.DLS3
import PaperIII.Proofs.Flags.Poincare
/-!
# Corollary 7.5 (part 4): the rate `d_S ≤ C(1 + δ²)`

* word metrics: maps sending generator steps to generator steps (or to equalities) do not
  increase the word metric (`dist_map_le`); so left translations and the reduction
  `SL_3(F_q[t]) → G_D` do not increase it;
* the lift lemma (Lemma 7.4 for `F_q[t]`): `κ ∈ SL_3(F_q[t]/(f))` with entries in `P_L`,
  `3L < D`, lifts entrywise to `SL_3(F_q[t])` with entries of degree `≤ L`
  (`det − 1` has degree `≤ 3L < D` and is divisible by `f`);
* `btDistSL3 ≤ 3L` for such matrices, so `d_Σ ≤ C(L + 1)` by LMR00.
-/

namespace PaperIII

namespace DLS

open Module Submodule Polynomial Matrix

/-! ### Word metrics -/

/-- A map sending each generator step to a generator step or to an equality does not increase
the graph distance. -/
theorem dist_map_le {Γ G : Type*} {I J : Type*} [Group Γ] [Group G] (σ : I → Γ) (s : J → G)
    (φ : Γ → G) (hφ : ∀ u i, φ (u * σ i) = φ u ∨ ∃ j, φ (u * σ i) = φ u * s j)
    (hσ : (cayGraph σ).Connected) (hs : (cayGraph s).Connected) (a b : Γ) :
    (cayGraph s).dist (φ a) (φ b) ≤ (cayGraph σ).dist a b := by
  obtain ⟨p, hp⟩ := hσ.exists_walk_length_eq_dist a b
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons u w v h q ih =>
    have h1 : (cayGraph s).dist (φ u) (φ w) ≤ 1 := by
      rw [Flg.cayGraph_adj_iff] at h
      rcases h with ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
      · rcases hφ u i with he | ⟨j, he⟩
        · rw [he, SimpleGraph.dist_self]
          exact zero_le_one
        · by_cases heq : φ u = φ (u * σ i)
          · rw [heq, SimpleGraph.dist_self]
            exact zero_le_one
          · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr
              ((Flg.cayGraph_adj_iff s _ _).mpr ⟨heq, Or.inl ⟨j, he⟩⟩))
      · rcases hφ w i with he | ⟨j, he⟩
        · rw [he, SimpleGraph.dist_self]
          exact zero_le_one
        · by_cases heq : φ (w * σ i) = φ w
          · rw [heq, SimpleGraph.dist_self]
            exact zero_le_one
          · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr
              ((Flg.cayGraph_adj_iff s _ _).mpr ⟨heq, Or.inr ⟨j, he⟩⟩))
    calc (cayGraph s).dist (φ u) (φ v) ≤ (cayGraph s).dist (φ u) (φ w) +
          (cayGraph s).dist (φ w) (φ v) := hs.dist_triangle
      _ ≤ 1 + q.length := add_le_add h1 ih
      _ = (SimpleGraph.Walk.cons h q).length := by
          rw [SimpleGraph.Walk.length_cons]
          ring

/-- Word length does not increase under a homomorphism mapping generators to generators. -/
theorem wordDist_map_le {Γ G : Type*} {I : Type*} [Group Γ] [Group G] (π : Γ →* G)
    (σ : I → Γ) (hσ : (cayGraph σ).Connected) (hs : (cayGraph fun i => π (σ i)).Connected)
    (a b : Γ) : wordDist (fun i => π (σ i)) (π a) (π b) ≤ wordDist σ a b := by
  unfold wordDist
  exact_mod_cast dist_map_le σ (fun i => π (σ i)) π
    (fun u i => Or.inr ⟨i, by rw [map_mul]⟩) hσ hs a b

/-- The word metric is left-invariant (one inequality). -/
theorem wordDist_mul_left_le {G I : Type*} [Group G] (s : I → G) (hs : (cayGraph s).Connected)
    (c a b : G) : wordDist s (c * a) (c * b) ≤ wordDist s a b := by
  unfold wordDist
  exact_mod_cast dist_map_le s s (fun u => c * u)
    (fun u i => Or.inr ⟨i, by rw [mul_assoc]⟩) hs hs a b

/-! ### The lift lemma -/

variable {Fq : Type} [Field Fq] {f : Polynomial Fq}

theorem natDegree_det_le (M : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) {L : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ L) : M.det.natDegree ≤ 3 * L := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
    calc (∏ i, M (σ i) i).natDegree ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin 3, L := Finset.sum_le_sum fun i _ => h _ _
      _ = 3 * L := by simp
  · rw [hs, Units.neg_smul, one_smul, natDegree_neg]
    calc (∏ i, M (σ i) i).natDegree ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin 3, L := Finset.sum_le_sum fun i _ => h _ _
      _ = 3 * L := by simp

/-- **The lift lemma** (Lemma 7.4 for `F_q[t]`). -/
theorem exists_lift (κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) {L : ℕ}
    (hL : ∀ i j, (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) i j ∈ P f L) (h3L : 3 * L < f.natDegree) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 3) (Polynomial Fq),
      (∀ i j, ((γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) i j).natDegree ≤ L) ∧
        Matrix.SpecialLinearGroup.map (AdjoinRoot.mk f) γ = κ := by
  have hex : ∀ ij : Fin 3 × Fin 3, ∃ q : Polynomial Fq, q.natDegree ≤ L ∧
      AdjoinRoot.mk f q = (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) ij.1 ij.2 :=
    fun ij => (mem_P_iff L _).mp (hL ij.1 ij.2)
  choose p hpL hpe using hex
  let M : Matrix (Fin 3) (Fin 3) (Polynomial Fq) := Matrix.of fun i j => p (i, j)
  have hmap : M.map (AdjoinRoot.mk f) = (κ : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) := by
    ext i j
    exact hpe (i, j)
  have hdet : M.det = 1 := by
    have h1 : AdjoinRoot.mk f M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
      exact κ.2
    have h2 : f ∣ M.det - 1 := by
      rw [← AdjoinRoot.mk_eq_mk, h1, map_one]
    have h3 : (M.det - 1).natDegree < f.natDegree := by
      calc (M.det - 1).natDegree ≤ max M.det.natDegree (1 : Polynomial Fq).natDegree :=
            natDegree_sub_le _ _
        _ ≤ 3 * L := by
            rw [natDegree_one]
            exact max_le (natDegree_det_le M fun i j => hpL (i, j)) (Nat.zero_le _)
        _ < f.natDegree := h3L
    have := eq_zero_of_dvd_of_natDegree_lt h2 h3
    rwa [sub_eq_zero] at this
  refine ⟨⟨M, hdet⟩, fun i j => hpL (i, j), ?_⟩
  apply Subtype.ext
  exact hmap

/-! ### The building distance of a matrix with entries of degree `≤ L` -/

theorem btDistSL3_le (M : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) {L : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ L) : btDistSL3 M ≤ 3 * L := by
  have h1 : maxEntryDeg M ≤ L := Finset.sup_le fun ij _ => h ij.1 ij.2
  have h2 : maxMinorDeg M ≤ 2 * L := by
    apply Finset.sup_le
    intro p _
    calc (M p.1.1 p.2.1 * M p.1.2 p.2.2 - M p.1.1 p.2.2 * M p.1.2 p.2.1).natDegree
        ≤ max (M p.1.1 p.2.1 * M p.1.2 p.2.2).natDegree
            (M p.1.1 p.2.2 * M p.1.2 p.2.1).natDegree := natDegree_sub_le _ _
      _ ≤ 2 * L := by
          apply max_le
          · exact le_trans natDegree_mul_le (by have := h p.1.1 p.2.1; have := h p.1.2 p.2.2; omega)
          · exact le_trans natDegree_mul_le (by have := h p.1.1 p.2.2; have := h p.1.2 p.2.1; omega)
  unfold btDistSL3
  simp only
  have ha : (maxEntryDeg M : ℝ) ≤ L := by exact_mod_cast h1
  have hb : (maxMinorDeg M : ℝ) ≤ 2 * L := by exact_mod_cast h2
  have ha0 : (0 : ℝ) ≤ maxEntryDeg M := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ maxMinorDeg M := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  rw [show (3 : ℝ) * L = Real.sqrt ((3 * L) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith

end DLS

end PaperIII
