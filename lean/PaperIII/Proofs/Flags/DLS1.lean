import PaperIII.Proofs.Algebra.CorFFExp
import PaperIII.Statements.Rel
/-!
# Corollary 7.5 (part 1): super-expansion of the `Cay(SL_3(F_q[t]/(f_D)), S_D)`

The lifts `e_ij(±c)` (`c ∈ F_q^×`) and `e_ij(±t)` form a symmetric generating family of
`SL_3(F_q[t])` (main.tex l.1227: "commutators produce `e_ij(ct^m)` by induction on `m`"; here via
the Algebra files' `L3.SL_poly_elemGroup_eq_top`), whose images are the generators `dlsGens`.
SuperExp then gives the super-expansion of the graphs, restricted to the `f_D` (orders `≥ q^D`).
Adapted from the Algebra files' `Proofs/Algebra/CorFFExp.lean` (Cor 6.2, `F_p`).
-/

namespace PaperIII

namespace DLS

open Matrix Polynomial

variable {Fq : Type} [Field Fq]

/-- The coefficients `c ∈ F_q^×` and `t`. -/
noncomputable def coefPoly : Fqˣ ⊕ Unit → Polynomial Fq :=
  Sum.elim (fun c => C (c : Fq)) (fun _ => X)

/-- The generators `e_ij(±c)`, `e_ij(±t)` of `SL_3(F_q[t])`, lifting `dlsGens`. -/
noncomputable def lift (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) :
    SpecialLinearGroup (Fin 3) (Polynomial Fq) :=
  slElem a.1.2 ((if a.2.2 then 1 else -1) * coefPoly a.2.1)

theorem closure_coef :
    Subring.closure (insert 1 (Set.range (coefPoly (Fq := Fq)))) = ⊤ := by
  have key : ∀ q : Polynomial Fq,
      q ∈ Subring.closure (insert 1 (Set.range (coefPoly (Fq := Fq)))) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => exact add_mem ha hb
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial]
      have hX : (X : Polynomial Fq) ∈ insert (1 : Polynomial Fq) (Set.range (coefPoly (Fq := Fq))) :=
        Set.mem_insert_of_mem _ ⟨Sum.inr (), rfl⟩
      refine mul_mem ?_ (pow_mem (Subring.subset_closure hX) k)
      by_cases hc : c = 0
      · rw [hc, map_zero]
        exact zero_mem _
      · have hC : (C c : Polynomial Fq) ∈
            insert (1 : Polynomial Fq) (Set.range (coefPoly (Fq := Fq))) :=
          Set.mem_insert_of_mem _ ⟨Sum.inl (Units.mk0 c hc), rfl⟩
        exact Subring.subset_closure hC
  exact eq_top_iff.mpr fun q _ => key q

theorem lift_signFlip (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) :
    lift (L3.signFlip a) = (lift a)⁻¹ := by
  show L3.slE a.1.2 ((if !a.2.2 then 1 else -1) * coefPoly a.2.1) =
    (L3.slE a.1.2 ((if a.2.2 then 1 else -1) * coefPoly a.2.1))⁻¹
  rw [← L3.slE_neg]
  congr 1
  cases a.2.2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    neg_mul, one_mul, neg_neg]

theorem lift_symm : IsSymmFamily (lift (Fq := Fq)) := ⟨L3.signFlip, lift_signFlip⟩

theorem lift_gen : Generates (lift (Fq := Fq)) := by
  classical
  unfold Generates
  rw [eq_top_iff, ← L3.SL_poly_elemGroup_eq_top (F := Fq) (Fin 3), L3.elemGroup,
    Subgroup.closure_le]
  rintro _ ⟨i, j, h, r, -, rfl⟩
  have hr : r ∈ Subring.closure (insert 1 (Set.range (coefPoly (Fq := Fq)))) := by
    rw [closure_coef]
    trivial
  have h1 := L3.slE_mem_elemGroup (n := Fin 3) (by simp) (insert 1 (Set.range coefPoly))
    (Set.mem_insert _ _) hr i j h
  refine (Subgroup.closure_le _).mpr ?_ h1
  rintro _ ⟨i', j', h', x, hx, rfl⟩
  rcases hx with rfl | ⟨c, rfl⟩
  · refine Subgroup.subset_closure ⟨(⟨(i', j'), h'⟩, Sum.inl 1, true), ?_⟩
    show slElem h' ((if true = true then 1 else -1) * coefPoly (Sum.inl (1 : Fqˣ))) = L3.slE h' 1
    simp only [↓reduceIte, coefPoly, Sum.elim_inl, Units.val_one, map_one, mul_one]
    rfl
  · refine Subgroup.subset_closure ⟨(⟨(i', j'), h'⟩, c, true), ?_⟩
    show slElem h' ((if true = true then 1 else -1) * coefPoly c) = L3.slE h' (coefPoly c)
    simp only [↓reduceIte, one_mul]
    rfl

theorem map_lift (f : Polynomial Fq) (a : OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) :
    SpecialLinearGroup.map (AdjoinRoot.mk f) (lift a) = dlsGens f a := by
  have hc : AdjoinRoot.mk f ((if a.2.2 then 1 else -1) * coefPoly a.2.1) =
      (if a.2.2 then 1 else -1) * Sum.elim (fun c : Fqˣ => algebraMap Fq (AdjoinRoot f) (c : Fq))
        (fun _ => AdjoinRoot.root f) a.2.1 := by
    rw [map_mul, apply_ite (AdjoinRoot.mk f), map_one, map_neg, map_one]
    congr 1
    rcases a.2.1 with c | u
    · simp [coefPoly, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
    · simp [coefPoly, AdjoinRoot.mk_X]
  apply Subtype.ext
  show (transvection a.1.1.1 a.1.1.2 ((if a.2.2 then 1 else -1) * coefPoly a.2.1)).map
      (AdjoinRoot.mk f) =
    transvection a.1.1.1 a.1.1.2 ((if a.2.2 then 1 else -1) *
      Sum.elim (fun c : Fqˣ => algebraMap Fq (AdjoinRoot f) (c : Fq))
        (fun _ => AdjoinRoot.root f) a.2.1)
  rw [← hc]
  ext x y
  simp only [transvection, Matrix.map_apply, Matrix.add_apply, one_apply, single_apply]
  split_ifs <;> simp_all

/-- `|F_q[t]/(f)| = q^{deg f}`. -/
theorem card_adjoinRoot [Fintype Fq] {f : Polynomial Fq} (hf : Irreducible f) :
    Nat.card (AdjoinRoot f) = Nat.card Fq ^ f.natDegree := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  have hfd : FiniteDimensional Fq (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite Fq
  have := Fintype.ofFinite (AdjoinRoot f)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq),
    (AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, Nat.card_eq_fintype_card]

theorem finite_adjoinRoot [Fintype Fq] {f : Polynomial Fq} (hf : Irreducible f) :
    Finite (AdjoinRoot f) := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have hfd : FiniteDimensional Fq (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  exact Module.finite_of_finite Fq

/-- Unbounded orders along the `f_D`: `|SL_3(F_q[t]/(f_D))| ≥ q^D > D`. -/
theorem unbounded [Fintype Fq] (f : ℕ → Polynomial Fq)
    (hf : ∀ D, 1 ≤ D → Irreducible (f D) ∧ (f D).natDegree = D) (N : ℕ) :
    ∃ D : {D : ℕ // 1 ≤ D}, N ≤ Nat.card (SpecialLinearGroup (Fin 3) (AdjoinRoot (f D.1))) := by
  refine ⟨⟨N + 1, by omega⟩, ?_⟩
  have hirr := (hf (N + 1) (by omega)).1
  have hdeg := (hf (N + 1) (by omega)).2
  have : Finite (AdjoinRoot (f (N + 1))) := finite_adjoinRoot hirr
  have h1 := L3.card_le_card_SL (K := AdjoinRoot (f (N + 1))) (n := 3) (by norm_num)
  have h2 := card_adjoinRoot hirr
  rw [hdeg] at h2
  have hq : 1 < Nat.card Fq := Finite.one_lt_card
  have h3 : N + 1 < Nat.card Fq ^ (N + 1) := Nat.lt_pow_self hq
  show N ≤ Nat.card (SpecialLinearGroup (Fin 3) (AdjoinRoot (f (N + 1))))
  omega

/-- **Part (P1) of Corollary 7.5**: super-expansion (SuperExp). -/
theorem superExp (hSE : H_SuperExp) [Fintype Fq] (f : ℕ → Polynomial Fq)
    (hf : ∀ D, 1 ≤ D → Irreducible (f D) ∧ (f D).natDegree = D) :
    IsSuperExpanderFamily
      (fun D : {D : ℕ // 1 ≤ D} => SpecialLinearGroup (Fin 3) (AdjoinRoot (f D.1)))
      (fun _ => OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) (fun D => dlsGens (f D.1)) := by
  classical
  obtain ⟨⟨hfin, ⟨B, hB⟩, -, hsg, ⟨C, hC⟩⟩, hE⟩ :=
    hSE Fq 3 le_rfl (OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) lift lift_symm lift_gen
  have e : ∀ D : {D : ℕ // 1 ≤ D},
      (fun a => SpecialLinearGroup.map (AdjoinRoot.mk (f D.1)) (lift a)) = dlsGens (f D.1) :=
    fun D => funext (map_lift (f D.1))
  refine ⟨⟨fun D => hfin ⟨f D.1, (hf D.1 D.2).1⟩, ⟨B, fun D => hB ⟨f D.1, (hf D.1 D.2).1⟩⟩,
    unbounded f hf, fun D => ?_, ⟨C, fun D => ?_⟩⟩, fun E _ _ _ _ => ?_⟩
  · show IsSymmFamily (dlsGens (f D.1)) ∧ Generates (dlsGens (f D.1))
    rw [← e D]
    exact hsg ⟨f D.1, (hf D.1 D.2).1⟩
  · show gammaHCay (dlsGens (f D.1)) ≤ C
    rw [← e D]
    exact hC ⟨f D.1, (hf D.1 D.2).1⟩
  · obtain ⟨C', hC'⟩ := hE E
    refine ⟨C', fun D => ?_⟩
    show gammaCay (dlsGens (f D.1)) (fun x y : E => dist x y) ≤ C'
    rw [← e D]
    exact hC' ⟨f D.1, (hf D.1 D.2).1⟩

end DLS

end PaperIII
