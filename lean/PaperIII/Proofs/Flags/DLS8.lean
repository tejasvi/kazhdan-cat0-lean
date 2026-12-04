import PaperIII.Proofs.Flags.DLS7
/-!
# Corollary 7.5 (part 8): word length of `κ`, generator shifts

* `dist_le_mul_wordDist`: if `d(φu, φ(us)) ≤ C` for the generators `s` of a connected Cayley
  graph (`d` a pseudometric on the image of `φ`), then `d(φu, φv) ≤ C d_S(u, v)`;
* `exists_lift_walk`: a walk of length `w` in `Cay(G_D, S_D)` from the image of `γ` lifts to a
  product `γ s₁ ⋯ s_w` in `SL_3(F_q[t])`; entry degrees grow by at most `1` per step;
* `wordDist_kappa_ge`: `d_S(1, κ) ≥ D − 1` (the reduced representative of `t⁻¹` has degree
  `D − 1`);
* `transvection_map_F_le`: the generators shift the filtration by one, `sF_a ⊆ F_{a+1}`;
  `finrank_V`: `dim_{F_q} R³ = 3D`.
-/

namespace PaperIII

namespace DLS

open Module Submodule Polynomial Matrix

variable {Fq : Type} [Field Fq] {f : Polynomial Fq}

/-! ### Walks and metrics on orbits -/

/-- A map with bounded steps is Lipschitz for the word metric. -/
theorem dist_le_mul_wordDist {G I X : Type*} [Group G] (s : I → G) (hs : (cayGraph s).Connected)
    (d : X → X → ℝ) (φ : G → X) (htri : ∀ a b c, d (φ a) (φ c) ≤ d (φ a) (φ b) + d (φ b) (φ c))
    (hself : ∀ a, d (φ a) (φ a) = 0) (hsymm : ∀ a b, d (φ a) (φ b) = d (φ b) (φ a)) (C : ℝ)
    (hstep : ∀ u i, d (φ u) (φ (u * s i)) ≤ C) (u v : G) :
    d (φ u) (φ v) ≤ C * wordDist s u v := by
  obtain ⟨p, hp⟩ := hs.exists_walk_length_eq_dist u v
  unfold wordDist
  rw [← hp]
  clear hp
  induction p with
  | nil => simp [hself]
  | @cons a b c h q ih =>
    have h1 : d (φ a) (φ b) ≤ C := by
      rw [Flg.cayGraph_adj_iff] at h
      rcases h with ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
      · exact hstep a i
      · rw [hsymm]
        exact hstep b i
    calc d (φ a) (φ c) ≤ d (φ a) (φ b) + d (φ b) (φ c) := htri _ _ _
      _ ≤ C + C * q.length := add_le_add h1 ih
      _ = C * (SimpleGraph.Walk.cons h q).length := by
          rw [SimpleGraph.Walk.length_cons]
          push_cast
          ring

/-! ### Lifting walks -/

theorem coefPoly_natDegree (u : Fqˣ ⊕ Unit) : (coefPoly u).natDegree ≤ 1 := by
  rcases u with c | u
  · simp [coefPoly]
  · simp [coefPoly]

theorem lift_entry_natDegree (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) (k l : Fin 3) :
    ((lift a : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) k l).natDegree ≤ 1 := by
  have hc : ((if a.2.2 then (1 : Polynomial Fq) else -1) * coefPoly a.2.1).natDegree ≤ 1 := by
    split_ifs
    · rw [one_mul]
      exact coefPoly_natDegree _
    · rw [neg_one_mul, natDegree_neg]
      exact coefPoly_natDegree _
  show ((1 + Matrix.single a.1.1.1 a.1.1.2
    ((if a.2.2 then (1 : Polynomial Fq) else -1) * coefPoly a.2.1)) k l).natDegree ≤ 1
  rw [Matrix.add_apply]
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · rw [Matrix.one_apply]
    split_ifs <;> simp
  · rw [Matrix.single_apply]
    by_cases h : a.1.1.1 = k ∧ a.1.1.2 = l
    · rw [if_pos h]
      exact hc
    · rw [if_neg h, natDegree_zero]
      exact zero_le_one

theorem mul_lift_natDegree (γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) {n : ℕ}
    (hγ : ∀ i j, (γ i j).natDegree ≤ n) (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) (i j : Fin 3) :
    ((γ * (lift a : Matrix (Fin 3) (Fin 3) (Polynomial Fq))) i j).natDegree ≤ n + 1 := by
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact le_trans natDegree_mul_le (add_le_add (hγ i k) (lift_entry_natDegree a k j))

theorem dlsGens_signFlip (f : Polynomial Fq) (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) :
    dlsGens f (L3.signFlip a) = (dlsGens f a)⁻¹ := by
  rw [← map_lift, ← map_lift, lift_signFlip, map_inv]

/-- **Walks lift.** -/
theorem exists_lift_walk {u v : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)}
    (p : (cayGraph (dlsGens f)).Walk u v) (γ : Matrix.SpecialLinearGroup (Fin 3) (Polynomial Fq))
    (n : ℕ) (hγ : Matrix.SpecialLinearGroup.map (AdjoinRoot.mk f) γ = u)
    (hγd : ∀ i j, ((γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) i j).natDegree ≤ n) :
    ∃ γ' : Matrix.SpecialLinearGroup (Fin 3) (Polynomial Fq),
      Matrix.SpecialLinearGroup.map (AdjoinRoot.mk f) γ' = v ∧
        ∀ i j, ((γ' : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) i j).natDegree ≤ n + p.length := by
  induction p generalizing γ n with
  | nil => exact ⟨γ, hγ, fun i j => by simpa using hγd i j⟩
  | @cons a b c h q ih =>
    rw [Flg.cayGraph_adj_iff] at h
    obtain ⟨-, hstep⟩ := h
    have key : ∃ e, b = a * dlsGens f e := by
      rcases hstep with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, hi⟩
      · refine ⟨L3.signFlip i, ?_⟩
        rw [dlsGens_signFlip, hi, mul_inv_cancel_right]
    obtain ⟨e, he⟩ := key
    obtain ⟨γ', hγ', hγ'd⟩ := ih (γ * lift e) (n + 1) (by rw [map_mul, hγ, map_lift, he])
      (fun i j => mul_lift_natDegree _ hγd e i j)
    refine ⟨γ', hγ', fun i j => ?_⟩
    have := hγ'd i j
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- **`d_S(1, κ) ≥ D − 1`.** -/
theorem wordDist_kappa_ge (hfi : Irreducible f) (hD2 : 2 ≤ f.natDegree)
    (hconn : (cayGraph (dlsGens f)).Connected) :
    (f.natDegree : ℝ) - 1 ≤ wordDist (dlsGens f) 1 (kappa (isUnit_root hfi hD2)) := by
  set hu := isUnit_root hfi hD2 with hhu
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 (kappa hu)
  have hw : p.length + 2 ≤ f.natDegree := by
    unfold wordDist at hlt
    rw [← hp] at hlt
    have : (p.length : ℝ) + 1 < f.natDegree := by linarith
    exact_mod_cast this
  obtain ⟨γ, hγ, hγd⟩ := exists_lift_walk p 1 0 (map_one _) (fun i j => by
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Matrix.one_apply_ne h])
  -- the `(1,1)` entry of `γ` reduces to `t⁻¹`
  have h11 : AdjoinRoot.mk f ((γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) 1 1) = ↑(hu.unit⁻¹) := by
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f) =>
      (g : Matrix (Fin 3) (Fin 3) (AdjoinRoot f)) 1 1) hγ
    simpa [kappa] using this
  set q := (γ : Matrix (Fin 3) (Fin 3) (Polynomial Fq)) 1 1 with hq
  have hqd : q.natDegree ≤ p.length := by simpa using hγd 1 1
  have hdvd : f ∣ X * q - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, AdjoinRoot.mk_X, h11, map_one,
      IsUnit.mul_val_inv, sub_self]
  have hdeg : (X * q - 1).natDegree < f.natDegree := by
    calc (X * q - 1).natDegree ≤ max (X * q).natDegree (1 : Polynomial Fq).natDegree :=
          natDegree_sub_le _ _
      _ ≤ q.natDegree + 1 := by
          rw [natDegree_one]
          exact max_le (le_trans natDegree_mul_le (by rw [natDegree_X]; omega)) (Nat.zero_le _)
      _ < f.natDegree := by omega
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
  have := congrArg (fun r : Polynomial Fq => r.coeff 0) h0
  simp at this

/-! ### Generator shifts -/

theorem mem_P_mul {a b : ℕ} {r s : AdjoinRoot f} (hr : r ∈ P f a) (hs : s ∈ P f b) :
    r * s ∈ P f (a + b) := by
  obtain ⟨q₁, hq₁, rfl⟩ := (mem_P_iff a r).mp hr
  obtain ⟨q₂, hq₂, rfl⟩ := (mem_P_iff b s).mp hs
  rw [← map_mul]
  exact mk_mem_P (le_trans natDegree_mul_le (by omega))

theorem dlsCoef_mem_P (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) :
    ((if a.2.2 then 1 else -1) * Sum.elim (fun c : Fqˣ => algebraMap Fq (AdjoinRoot f) (c : Fq))
      (fun _ => AdjoinRoot.root f) a.2.1) ∈ P f 1 := by
  have e : ((if a.2.2 then 1 else -1) * Sum.elim (fun c : Fqˣ => algebraMap Fq (AdjoinRoot f) (c : Fq))
      (fun _ => AdjoinRoot.root f) a.2.1) =
      AdjoinRoot.mk f ((if a.2.2 then 1 else -1) * coefPoly a.2.1) := by
    rw [map_mul, apply_ite (AdjoinRoot.mk f), map_one, map_neg, map_one]
    congr 1
    rcases a.2.1 with c | u
    · simp [coefPoly, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
    · simp [coefPoly, AdjoinRoot.mk_X]
  rw [e]
  apply mk_mem_P
  split_ifs
  · rw [one_mul]
    exact coefPoly_natDegree _
  · rw [neg_one_mul, natDegree_neg]
    exact coefPoly_natDegree _

/-- A transvection by an element of `P_1` maps `F_b` into `F_{b+1}`. -/
theorem transvection_map_F_le (hD : 0 < f.natDegree) {i j : Fin 3} (hij : i ≠ j)
    {c : AdjoinRoot f} (hc : c ∈ P f 1) (b : ℕ) :
    (F f b).map ((Matrix.mulVecLin (transvection i j c)).restrictScalars Fq) ≤ F f (b + 1) := by
  by_cases hb : b + 2 ≤ f.natDegree
  · rintro _ ⟨v, hv0, rfl⟩
    have hv := (mem_F_iff (f := f) (a := b) (by omega) v).mp hv0
    rw [mem_F_iff (by omega)]
    intro k
    have e : (transvection i j c *ᵥ v) k = v k + (if k = i then c * v j else 0) := by
      simp only [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
      split_ifs with hk
      · subst hk
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl
          simp [Ne.symm hl]
        · simp
      · apply Finset.sum_eq_zero
        intro l _
        simp [Ne.symm hk]
    show (transvection i j c *ᵥ v) k ∈ P f (b + 1)
    rw [e]
    refine add_mem (P_mono (by omega) (hv k)) ?_
    split_ifs
    · exact (show 1 + b = b + 1 by omega) ▸ mem_P_mul hc (hv j)
    · exact zero_mem _
  · rw [F_eq_top hD (a := b + 1) (by omega)]
    exact le_top

variable [FiniteDimensional Fq (AdjoinRoot f)]

theorem finrank_V (hfi : Irreducible f) :
    finrank Fq (Fin 3 → AdjoinRoot f) = 3 * f.natDegree := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    (AdjoinRoot.powerBasis hfi.ne_zero).finrank, AdjoinRoot.powerBasis_dim, smul_eq_mul]

end DLS

end PaperIII
