import PaperIII.Proofs.Algebra.CoarseThm
import PaperIII.Proofs.CAT0.L2Product
import PaperIII.Proofs.Sec3.Rescale
/-!
# Theorem 7.1 (main.tex l.1164–1170)

`thm_coarse_rel : stmt_thm_coarse_rel`:
* `ω` from `exists_omega` and `coarse_bound`, the upper bound from `coarse_upper`;
* the box space: `Z = ℝ × (∏_𝔞 (𝒱_𝔞, (MD)^{-1/2} d, x_𝔞))_{ℓ²}` (the ℓ²-product of
  `CAT0/L2Product.lean`, a Hadamard space; the vector buildings are Hadamard by `H_VB`, and
  rescaled by `Sec3.Rescaled`), `g ∈ G_𝔞 ↦ (n(𝔞)², φ_𝔞(g))` for an injection `n` of the
  (countably many) ideals into `ℕ`; components `G_𝔞` with `M · deg 𝔞 < 2` are trivial groups and
  are sent to the base point.
-/

namespace PaperIII

open Module Finset Matrix Filter

namespace AuxFFProof

/-- **Bounds give `ω`**: if bounded `δ` forces bounded `d`, there is a nondecreasing `ω → ∞`
with `ω(0) = 0` and `ω(d) ≤ δ`. -/
theorem exists_omega (R : ℝ → ℝ → Prop) (hR : ∀ d δ, R d δ → 0 ≤ δ)
    (hB : ∀ n : ℕ, ∃ B : ℝ, ∀ d δ, R d δ → δ ≤ n → d ≤ B) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ (∀ s, 0 ≤ s → 0 ≤ ω s) ∧ Tendsto ω atTop atTop ∧ ω 0 = 0 ∧
      ∀ d δ, R d δ → ω d ≤ δ := by
  classical
  choose B hB using hB
  set Bm : ℕ → ℝ := fun n => ∑ k ∈ range (n + 1), (max (B k) 0 + 1) with hBm
  have hBm_succ : ∀ n, Bm (n + 1) = Bm n + (max (B (n + 1)) 0 + 1) := fun n =>
    Finset.sum_range_succ _ _
  have hBm_mono : Monotone Bm := monotone_nat_of_le_succ fun n => by
    rw [hBm_succ]
    have := le_max_right (B (n + 1)) 0
    linarith
  have hBm_ge : ∀ n, B n ≤ Bm n := by
    intro n
    have : max (B n) 0 + 1 ≤ Bm n :=
      Finset.single_le_sum (f := fun k => max (B k) 0 + 1)
        (fun k _ => by have := le_max_right (B k) 0; linarith) (Finset.self_mem_range_succ n)
    linarith [le_max_left (B n) 0]
  have hBm_ge' : ∀ n : ℕ, (n : ℝ) ≤ Bm n := by
    intro n
    have : ∑ k ∈ range (n + 1), (1 : ℝ) ≤ Bm n :=
      Finset.sum_le_sum fun k _ => by linarith [le_max_right (B k) 0]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    push_cast at this
    linarith
  set ω : ℝ → ℝ := fun s => (((range ⌈s⌉₊).filter fun n => Bm (n + 1) < s).card : ℝ) with hω
  refine ⟨ω, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' hss'
    simp only [hω]
    exact_mod_cast Finset.card_le_card (fun n hn => by
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨lt_of_lt_of_le hn.1 (Nat.ceil_mono hss'), lt_of_lt_of_le hn.2 hss'⟩)
  · intro s _
    simp only [hω]
    positivity
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Bm ⌈b⌉₊ + 1, fun s hs => ?_⟩
    have hsub : range ⌈b⌉₊ ⊆ (range ⌈s⌉₊).filter (fun n => Bm (n + 1) < s) := by
      intro n hn
      rw [Finset.mem_range] at hn
      simp only [Finset.mem_filter, Finset.mem_range]
      have h1 : Bm (n + 1) ≤ Bm ⌈b⌉₊ := hBm_mono (by omega)
      constructor
      · have h2 := hBm_ge' (n + 1)
        push_cast at h2
        exact Nat.lt_ceil.mpr (by linarith)
      · linarith
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_range] at h3
    simp only [hω]
    calc b ≤ ⌈b⌉₊ := Nat.le_ceil b
      _ ≤ _ := by exact_mod_cast h3
  · simp [hω]
  · intro d δ hdδ
    simp only [hω]
    set Sd := (range ⌈d⌉₊).filter fun n => Bm (n + 1) < d with hSd
    rcases Finset.eq_empty_or_nonempty Sd with h0 | hne
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      exact hR d δ hdδ
    · set n₀ := Sd.max' hne
      have hn₀ : n₀ ∈ Sd := Finset.max'_mem Sd hne
      have hcard : Sd.card ≤ n₀ + 1 := by
        have : Sd ⊆ range (n₀ + 1) := fun n hn =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' Sd n hn))
        simpa using Finset.card_le_card this
      have hlt : Bm (n₀ + 1) < d := (Finset.mem_filter.mp hn₀).2
      have hδ : ((n₀ + 1 : ℕ) : ℝ) < δ := by
        by_contra hcon
        push Not at hcon
        have := hB (n₀ + 1) d δ hdδ hcon
        linarith [hBm_ge (n₀ + 1)]
      have : (Sd.card : ℝ) ≤ n₀ + 1 := by exact_mod_cast hcard
      push_cast at hδ
      linarith

theorem subsingleton_SL_of_le_one {R : Type*} [CommRing R] {M : ℕ} (hM : M ≤ 1) :
    Subsingleton (Matrix.SpecialLinearGroup (Fin M) R) := by
  constructor
  intro u v
  apply Subtype.ext
  ext p q
  have hM' : M = 1 := by have := p.2; omega
  subst hM'
  have hp : p = 0 := Subsingleton.elim _ _
  have hq : q = 0 := Subsingleton.elim _ _
  subst hp hq
  have hu := u.2
  have hv := v.2
  rw [Matrix.det_unique] at hu hv
  simp only [Fin.default_eq_zero] at hu hv
  rw [hu, hv]

end AuxFFProof

open AuxFFProof L3 in
/-- **Theorem 7.1** (main.tex l.1164–1170). -/
theorem thm_coarse_rel : stmt_thm_coarse_rel := by
  intro hRR hVB Fq _ _ K _ _ hK hC S hS M t c₁ Pol hPol GK hGK Sig hSig hΓset A hA hent
    Gam Ga gens act
  classical
  -- the membership criterion for `Γ`
  have hΓ : ∀ γ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S),
      γ ∈ Subgroup.closure (Sig : Set (Matrix.SpecialLinearGroup (Fin M) (sIntegers S))) ↔
        ∀ i, MvPolynomial.eval
          (fun ab => ((γ : Matrix (Fin M) (Fin M) (sIntegers S)) ab.1 ab.2 : K)) (Pol i) = 0 := by
    intro γ
    have h := congrArg (fun T => γ ∈ T) hΓset
    simp only [SetLike.mem_coe, Set.mem_setOf_eq] at h
    rw [h]
    show (((γ : Matrix (Fin M) (Fin M) (sIntegers S)).map (fun x => (x : K))).det = 1 ∧ _) ↔ _
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      have := RingHom.map_det (sIntegers S).subtype (γ : Matrix (Fin M) (Fin M) (sIntegers S))
      rw [γ.2, map_one] at this
      exact this.symm
  -- the relation between word distances and orbit distances
  let R : ℝ → ℝ → Prop := fun d δ => ∃ 𝔞 : Ideal (sIntegers S), 𝔞 ≠ ⊥ ∧
    ∃ g h : coarseGa S M Sig 𝔞, d = wordDist (coarseGens S M Sig 𝔞) g h ∧
      δ = ((M : ℝ) * idealDeg S 𝔞) ^ (-(1 / 2 : ℝ)) *
        flagDist ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) g.1))
          ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) h.1))
  obtain ⟨ω, hωmono, hω0, hωlim, hωzero, hωle⟩ := exists_omega R
    (by
      rintro d δ ⟨𝔞, -, g, h, -, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))
    (fun n => by
      obtain ⟨B, -, hB⟩ := coarse_bound hRR hK hC hS Pol hPol Sig hΓ n
      exact ⟨B, fun d δ ⟨𝔞, h𝔞, g, h, hd, hδ⟩ hδn => by rw [hd]; exact hB 𝔞 h𝔞 g h (hδ ▸ hδn)⟩)
  have hboth : ∀ 𝔞 : Ideal (sIntegers S), 𝔞 ≠ ⊥ → ∀ g h : coarseGa S M Sig 𝔞,
      ω (wordDist (coarseGens S M Sig 𝔞) g h) ≤ ((M : ℝ) * idealDeg S 𝔞) ^ (-(1 / 2 : ℝ)) *
          flagDist ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) g.1))
            ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) h.1)) ∧
        ((M : ℝ) * idealDeg S 𝔞) ^ (-(1 / 2 : ℝ)) *
          flagDist ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) g.1))
            ((sec7LevelPoint S M 𝔞).map (actSL (k := Fq) h.1)) ≤
          A * wordDist (coarseGens S M Sig 𝔞) g h :=
    fun 𝔞 h𝔞 g h => ⟨hωle _ _ ⟨𝔞, h𝔞, g, h, rfl, rfl⟩,
      coarse_upper hK hC hS Sig hSig hent h𝔞 g h⟩
  refine ⟨⟨ω, hωmono, hω0, hωlim, fun 𝔞 h𝔞 g h => hboth 𝔞 h𝔞 g h⟩, ?_⟩
  -- the box space
  intro T
  have hcountI := countable_ideals hK hC hS
  have hcountT : Countable T := inferInstance
  obtain ⟨nT, hnT⟩ := Countable.exists_injective_nat T
  have hfdT : ∀ j : T, FiniteDimensional Fq (QuotS S j.1.1) := fun j =>
    OS_quot_findim Fq K hK hC S hS j.1.1 j.1.2
  let J' := {j : T // 2 ≤ M * idealDeg S j.1.1}
  have hdimJ : ∀ j : J', 2 ≤ finrank Fq (Fin M → QuotS S j.1.1.1) := by
    intro j
    have : finrank Fq (Fin M → QuotS S j.1.1.1) = M * idealDeg S j.1.1.1 := by
      haveI := hfdT j.1
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      rfl
    rw [this]
    exact j.2
  have hVBj : ∀ j : J', ∃ m : MetricSpace (VB Fq (Fin M → QuotS S j.1.1.1)),
      (∀ x y : VB Fq (Fin M → QuotS S j.1.1.1), @dist _ m.toDist x y = VB.dist x y) ∧
        @IsHadamard _ m := by
    intro j
    haveI := hfdT j.1
    obtain ⟨m, hm1, hm2, -⟩ := hVB Fq (Fin M → QuotS S j.1.1.1) (hdimJ j)
    exact ⟨m, hm1, hm2⟩
  choose mJ hmJ hHadJ using hVBj
  letI instJ : ∀ j : J', MetricSpace (VB Fq (Fin M → QuotS S j.1.1.1)) := mJ
  have hMDpos : ∀ j : J', (0 : ℝ) < M * idealDeg S j.1.1.1 := by
    intro j
    have := j.2
    have : (2 : ℝ) ≤ M * idealDeg S j.1.1.1 := by exact_mod_cast this
    linarith
  let cJ : J' → {r : ℝ // 0 < r} := fun j => ⟨Real.sqrt (M * idealDeg S j.1.1.1),
    Real.sqrt_pos.mpr (hMDpos j)⟩
  let Y : J' → Type := fun j => Sec3.Rescaled (VB Fq (Fin M → QuotS S j.1.1.1)) (cJ j)
  have hlp : ∀ j : T, IsWFlag (sec7LevelPoint S M j.1.1) := fun j => by
    haveI := hfdT j
    exact isWFlag_sec7 S M j.1.1
  let y : ∀ j : J', Y j := fun j => ⟨⟨sec7LevelPoint S M j.1.1.1, hlp j.1⟩⟩
  have hYH : ∀ j : J', IsHadamard (Y j) := fun j => Sec3.Rescaled.isHadamard (hHadJ j)
  refine ⟨CAT0.L2Pair ℝ (CAT0.L2Prod Y y), inferInstance,
    CAT0.L2Pair.isHadamard_real_l2Prod hYH, ?_⟩
  -- the orbit maps
  let φ : ∀ j : J', coarseGa S M Sig j.1.1.1 → Y j := fun j g =>
    ⟨⟨(sec7LevelPoint S M j.1.1.1).map (actSL (k := Fq) g.1), by
      haveI := hfdT j.1
      exact Flg.isWFlag_map (slEquiv (k := Fq) g.1) (hlp j.1)⟩⟩
  let f : ∀ j : T, coarseGa S M Sig j.1.1 → CAT0.L2Pair ℝ (CAT0.L2Prod Y y) := fun j g =>
    ⟨(nT j : ℝ) ^ 2, if hj : 2 ≤ M * idealDeg S j.1.1 then CAT0.L2Prod.single ⟨j, hj⟩ (φ ⟨j, hj⟩ g)
      else CAT0.L2Prod.base⟩
  -- distances inside a component
  have hfdist : ∀ (j : T) (a b : coarseGa S M Sig j.1.1),
      (2 ≤ M * idealDeg S j.1.1 → dist (f j a) (f j b) = ((M : ℝ) * idealDeg S j.1.1) ^ (-(1 / 2 : ℝ)) *
        flagDist ((sec7LevelPoint S M j.1.1).map (actSL (k := Fq) a.1))
          ((sec7LevelPoint S M j.1.1).map (actSL (k := Fq) b.1))) ∧
      (¬ 2 ≤ M * idealDeg S j.1.1 → a = b ∧ dist (f j a) (f j b) = 0) := by
    intro j a b
    have hfst : dist (f j a).fst (f j b).fst = 0 := dist_self _
    constructor
    · intro hj
      rw [CAT0.L2Pair.dist_def, hfst]
      simp only [f, dif_pos hj]
      rw [CAT0.L2Prod.dist_single_same, Sec3.Rescaled.dist_def]
      have hpos := hMDpos ⟨j, hj⟩
      show Real.sqrt (0 ^ 2 + (dist ((φ ⟨j, hj⟩ a).val) ((φ ⟨j, hj⟩ b).val) /
        Real.sqrt (M * idealDeg S j.1.1)) ^ 2) = _
      rw [hmJ, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
      have hnn : 0 ≤ VB.dist (φ ⟨j, hj⟩ a).val (φ ⟨j, hj⟩ b).val /
          Real.sqrt (M * idealDeg S j.1.1) :=
        div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hnn, div_eq_inv_mul]
      rfl
    · intro hj
      -- a trivial group
      have hsub : Subsingleton (Matrix.SpecialLinearGroup (Fin M) (QuotS S j.1.1)) := by
        rcases Nat.lt_or_ge M 2 with hM | hM
        · exact subsingleton_SL_of_le_one (by omega)
        · have hD0 : idealDeg S j.1.1 = 0 := by
            by_contra hD
            have : 1 ≤ idealDeg S j.1.1 := Nat.one_le_iff_ne_zero.mpr hD
            exact hj (by nlinarith)
          have hsK : Subsingleton (QuotS S j.1.1) := by
            by_contra hns
            rw [not_subsingleton_iff_nontrivial] at hns
            have hfd := hfdT j
            have : 0 < finrank Fq (QuotS S j.1.1) := Module.finrank_pos
            have h' : finrank Fq (QuotS S j.1.1) = idealDeg S j.1.1 := rfl
            omega
          constructor
          intro u v
          apply Subtype.ext
          ext p q
          exact Subsingleton.elim _ _
      have hab : a = b := Subtype.ext (Subsingleton.elim _ _)
      refine ⟨hab, ?_⟩
      rw [hab]
      exact dist_self _
  refine ⟨ω, fun s => A * s, hωlim, f, fun j a b => ?_, fun Rad => ?_⟩
  · by_cases hj : 2 ≤ M * idealDeg S j.1.1
    · rw [(hfdist j a b).1 hj]
      exact hboth j.1.1 j.1.2 a b
    · obtain ⟨hab, hd0⟩ := (hfdist j a b).2 hj
      subst hab
      rw [hd0]
      simp only [wordDist, SimpleGraph.dist_self, Nat.cast_zero, hωzero, mul_zero, le_refl,
        and_self]
  · -- separation of the components
    have hsep : ∀ (j j' : T), j ≠ j' → ∀ (a : coarseGa S M Sig j.1.1) (b : coarseGa S M Sig j'.1.1),
        (max (nT j) (nT j') : ℝ) ≤ dist (f j a) (f j' b) := by
      intro j j' hjj' a b
      refine le_trans ?_ (CAT0.L2Pair.dist_fst_le _ _)
      show (max (nT j) (nT j') : ℝ) ≤ dist ((nT j : ℝ) ^ 2) ((nT j' : ℝ) ^ 2)
      rw [Real.dist_eq]
      have hne : nT j ≠ nT j' := fun h => hjj' (hnT h)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h' : ((nT j : ℕ) : ℝ) + 1 ≤ nT j' := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by nlinarith), max_eq_right (by exact_mod_cast h.le)]
        nlinarith
      · have h' : ((nT j' : ℕ) : ℝ) + 1 ≤ nT j := by exact_mod_cast h
        rw [abs_of_nonneg (by nlinarith), max_eq_left (by exact_mod_cast h.le)]
        nlinarith
    have hfin : {p : T × T | max (nT p.1) (nT p.2) ≤ ⌈Rad⌉₊}.Finite := by
      have : {p : T × T | max (nT p.1) (nT p.2) ≤ ⌈Rad⌉₊} ⊆
          (Prod.map nT nT) ⁻¹' (Finset.range (⌈Rad⌉₊ + 1) ×ˢ Finset.range (⌈Rad⌉₊ + 1) :
            Set (ℕ × ℕ)) := by
        intro p hp
        simp only [Set.mem_setOf_eq, max_le_iff] at hp
        simp only [Set.mem_preimage, Prod.map, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
          Finset.mem_range]
        omega
      exact Set.Finite.subset (Set.Finite.preimage
        (Set.injOn_of_injective (hnT.prodMap hnT)) (Set.toFinite _)) this
    refine hfin.subset ?_
    rintro ⟨j, j'⟩ ⟨hjj', a, b, hab⟩
    simp only [Set.mem_setOf_eq]
    have h1 := hsep j j' hjj' a b
    have h2 : (max (nT j) (nT j') : ℝ) ≤ ⌈Rad⌉₊ := le_trans (le_trans h1 hab) (Nat.le_ceil _)
    exact_mod_cast h2

end PaperIII
