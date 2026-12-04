import PaperIII.Statements.SecExtra
/-!
# Sanity checks (non-vacuity) for the extra statements (draft)

Short, fully proved checks for `Statements/SecExtra.lean`:
1. **Theorem 5.3(a)**: `ϱ_q` is not degenerate. The matrix unit `E₁₁` has rank `1`, so
   `ϱ_q(E₁₁, 0) = √2`, while `ϱ_q(A, A) = 0`; hence every witness of `stmt_thmD_a` contains two
   points at distance `√2` (the conclusion is not met by a one-point space).
2. **Corollary 6.17, hypothesis on `γ_Had`**: satisfiable. For every finite group `Q`, the Cayley
   graph with respect to the family of all elements has `γ_Had ≤ 1` (its arcs and the ordered
   pairs have the same law), and this family is symmetric and generating.
3. **Corollary 6.17, conclusion**: not trivially true. No module of dimension `M ≥ 2` is an
   `ε`-dimension expander for `ε > M − 1`.
4. **Corollary 6.17, modules**: irreducible modules of dimension `≥ 2` exist; the natural
   representation of `SL₂(F₂)` on `F₂²` is irreducible (`SL₂(F₂)` is transitive on nonzero
   vectors). With 2, the hypotheses of `stmt_cor_bridge` are jointly satisfiable
   (`Q = SL₂(F₂)`, `s = id`, `γ = 1`), with conclusion `IsDimExpander ρ s (1/2)`.
-/

namespace PaperIII

open Module Submodule

open scoped ENNReal

/-! ### 1. `ϱ_q` is not degenerate -/

section Rank

variable {F : Type*} [Field F]

theorem finRank_zero : finRank (0 : FinMat F) = 0 := by
  unfold finRank
  have : ∀ m : ℕ, (Matrix.of fun i j : Fin m => (0 : FinMat F) ((i : ℕ), (j : ℕ))).rank = 0 := by
    intro m
    have h0 : (Matrix.of fun i j : Fin m => (0 : FinMat F) ((i : ℕ), (j : ℕ))) = 0 := by
      ext i j
      simp
    rw [h0, Matrix.rank_zero]
  simp only [this, ciSup_const]

theorem finRank_single : finRank (Finsupp.single ((0 : ℕ), (0 : ℕ)) (1 : F)) = 1 := by
  unfold finRank
  have hle : ∀ m : ℕ, (Matrix.of fun i j : Fin m =>
      (Finsupp.single ((0 : ℕ), (0 : ℕ)) (1 : F)) ((i : ℕ), (j : ℕ))).rank ≤ 1 := by
    intro m
    have e : (Matrix.of fun i j : Fin m =>
        (Finsupp.single ((0 : ℕ), (0 : ℕ)) (1 : F)) ((i : ℕ), (j : ℕ))) =
        Matrix.vecMulVec (fun i : Fin m => if (i : ℕ) = 0 then (1 : F) else 0)
          (fun j : Fin m => if (j : ℕ) = 0 then (1 : F) else 0) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.vecMulVec_apply, Finsupp.single_apply, Prod.mk.injEq]
      by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, eq_comm]
    rw [e]
    exact Matrix.rank_vecMulVec_le _ _
  have h1 : (Matrix.of fun i j : Fin 1 =>
      (Finsupp.single ((0 : ℕ), (0 : ℕ)) (1 : F)) ((i : ℕ), (j : ℕ))).rank = 1 := by
    have e : (Matrix.of fun i j : Fin 1 =>
        (Finsupp.single ((0 : ℕ), (0 : ℕ)) (1 : F)) ((i : ℕ), (j : ℕ))) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [e, Matrix.rank_one, Fintype.card_fin]
  apply le_antisymm
  · exact ciSup_le hle
  · exact le_ciSup_of_le ⟨1, by rintro _ ⟨m, rfl⟩; exact hle m⟩ 1 h1.ge

theorem rhoQ_single_zero : rhoQ (Finsupp.single ((0 : ℕ), (0 : ℕ)) (1 : F)) 0 = Real.sqrt 2 := by
  rw [rhoQ, sub_zero, finRank_single]
  norm_num

theorem rhoQ_self (A : FinMat F) : rhoQ A A = 0 := by
  rw [rhoQ, sub_self, finRank_zero]
  simp

/-- Every isometric image of `E_q` contains two points at distance `√2`. -/
theorem thmD_a_witness_nontrivial {X : Type*} [MetricSpace X] (f : FinMat F → X)
    (hf : ∀ A B, dist (f A) (f B) = rhoQ A B) : ∃ x y : X, dist x y = Real.sqrt 2 :=
  ⟨f (Finsupp.single ((0 : ℕ), (0 : ℕ)) 1), f 0, by rw [hf, rhoQ_single_zero]⟩

end Rank

/-! ### 2. `γ_Had` of the Cayley graph with respect to all elements -/

theorem isSymmFamily_id (Q : Type*) [Group Q] : IsSymmFamily (fun g : Q => g) :=
  ⟨Equiv.inv Q, fun _ => rfl⟩

theorem generates_id (Q : Type*) [Group Q] : Generates (fun g : Q => g) := by
  rw [Generates, Set.range_id']
  exact Subgroup.closure_univ

theorem gammaHadCay_id_le_one (Q : Type) [Group Q] [Finite Q] :
    gammaHadCay.{0} (fun g : Q => g) ≤ 1 := by
  unfold gammaHadCay gammaHadArc
  refine iSup_le fun X => iSup_le fun m => iSup_le fun _ => ?_
  apply sInf_le
  intro f
  have e : arcEnergy (cayArc fun g : Q => g) (@dist X m.toDist) f =
      pairEnergy (@dist X m.toDist) f := by
    unfold arcEnergy pairEnergy avg cayArc
    congr 1
    exact finsum_comp_equiv (Equiv.prodShear (Equiv.refl Q) fun g => Equiv.mulLeft g)
      (f := fun uv : Q × Q => @dist X m.toDist (f uv.1) (f uv.2) ^ 2)
  rw [e, one_mul]

/-! ### 3. The dimension-expansion constant is bounded -/

theorem not_isDimExpander_of_gt {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {Q : Type*} [Group Q] {I : Type*} (ρ : Representation k Q V)
    (s : I → Q) (hV : 2 ≤ finrank k V) {ε : ℝ} (hε : (finrank k V : ℝ) - 1 < ε) :
    ¬ IsDimExpander ρ s ε := by
  intro h
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (show 0 < finrank k V by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 : finrank k ↥(span k {v}) = 1 := finrank_span_singleton hv
  have h2 := h (span k {v}) (by rw [h1]) (by rw [h1]; omega)
  have h3 : finrank k ↥(span k {v} ⊔ ⨆ i, (span k {v}).map (ρ (s i))) ≤ finrank k V :=
    Submodule.finrank_le _
  have h4 : (finrank k ↥(span k {v} ⊔ ⨆ i, (span k {v}).map (ρ (s i))) : ℝ) ≤ finrank k V := by
    exact_mod_cast h3
  rw [h1] at h2
  push_cast at h2
  linarith

/-! ### 4. An irreducible module of dimension `2` -/

/-- The natural representation of `SL₂(F₂)` on `F₂²`. -/
noncomputable def sl2NatRep :
    Representation (ZMod 2) (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2) where
  toFun g := Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod 2))
  map_one' := by
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.toLin'_mul]
    rfl

theorem sl2_transitive : ∀ v w : Fin 2 → ZMod 2, v ≠ 0 → w ≠ 0 →
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2),
      (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec v = w := by
  decide

theorem sl2NatRep_irreducible : sl2NatRep.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun σ => ?_ }
  · have h' := congrArg Subrepresentation.toSubmodule h
    have hv : (Pi.single 0 1 : Fin 2 → ZMod 2) ∈ (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
      Submodule.mem_top
    have h0 : (Pi.single 0 1 : Fin 2 → ZMod 2) ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
      have : (⊥ : Subrepresentation sl2NatRep).toSubmodule = ⊥ := rfl
      rw [← this, h']
      exact hv
    rw [Submodule.mem_bot] at h0
    exact absurd (congrFun h0 0) (by decide)
  · by_cases hσ : ∃ v ∈ σ.toSubmodule, v ≠ 0
    · right
      obtain ⟨v, hvσ, hv0⟩ := hσ
      apply Subrepresentation.ext
      show σ.toSubmodule = ⊤
      rw [eq_top_iff]
      intro w _
      by_cases hw : w = 0
      · rw [hw]
        exact σ.toSubmodule.zero_mem
      · obtain ⟨g, hg⟩ := sl2_transitive v w hv0 hw
        have := σ.apply_mem_toSubmodule g hvσ
        have e : sl2NatRep g v = w := by
          show Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) v = w
          rw [Matrix.toLin'_apply, hg]
        rwa [e] at this
    · left
      push Not at hσ
      apply Subrepresentation.ext
      show σ.toSubmodule = ⊥
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      exact hσ v hv

theorem finrank_sl2Nat : finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := Module.finrank_fin_fun _

/-- **The hypotheses of `stmt_cor_bridge` are jointly satisfiable**: `Q = SL₂(F₂)`, `s = id`,
`γ = 1`, `k = F₂`, `V = F₂²` with the natural representation. -/
theorem cor_bridge_hyps_satisfiable :
    IsSymmFamily (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) => g) ∧
      Generates (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) => g) ∧
      gammaHadCay.{0} (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) => g) ≤
        ENNReal.ofReal 1 ∧
      sl2NatRep.IsIrreducible ∧ 2 ≤ finrank (ZMod 2) (Fin 2 → ZMod 2) := by
  refine ⟨isSymmFamily_id _, generates_id _, ?_, sl2NatRep_irreducible, finrank_sl2Nat.ge⟩
  rw [ENNReal.ofReal_one]
  exact gammaHadCay_id_le_one _

end PaperIII
