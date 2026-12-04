import PaperIII.Proofs.Codes.BCHSyndrome
/-!
# The Poincaré bound for BCH quotient cubes (Proposition 6.10(c))

On `Q = F₂ⁿ / BCH` the odd-syndrome map descends to an injective `σ̄ : Q → K^t`, bijective under
redundancy `rt`. The Hankel map `ξ ↦ hank(σ̄ ξ)` is additive, so the cocycle principle (Prop 4.4,
abelian case) applies: `rank hank(σ̄(e_i)) ≤ 1` (it is `β v vᵀ`), and
`𝔼_s rank hank(s) ≥ t(1 − Pr(det = 0)) ≥ t − t²(2t−1)/q` by Schwartz–Zippel.
-/

namespace PaperIII

open scoped BigOperators ENNReal
open Finset Module

namespace BCH

section Gamma

variable {K : Type} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
variable {r : ℕ} {α : K} (t : ℕ)

/-- The syndrome map on the quotient by the BCH code. -/
noncomputable def sigmaQ :
    ((Fin (2 ^ r - 1) → ZMod 2) ⧸ bchCode K r t α) →ₗ[ZMod 2] (Fin t → K) :=
  (bchCode K r t α).liftQ (sigma r α t) (le_of_eq (bchCode_eq_ker r α t))

lemma sigmaQ_mk (c : Fin (2 ^ r - 1) → ZMod 2) :
    sigmaQ (α := α) t (Submodule.Quotient.mk c) = sigma r α t c := rfl

lemma sigmaQ_injective : Function.Injective (sigmaQ (r := r) (α := α) t) := by
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot _ _ _ (le_of_eq (bchCode_eq_ker r α t).symm)

lemma sigmaQ_bijective (hs : Function.Surjective (sigma r α t)) :
    Function.Bijective (sigmaQ (r := r) (α := α) t) :=
  ⟨sigmaQ_injective t, fun y => by
    obtain ⟨c, hc⟩ := hs y
    exact ⟨Submodule.Quotient.mk c, hc⟩⟩

lemma hank_add (s s' : Fin t → K) : hank (s + s') = hank s + hank s' := by
  ext a b
  simp [hank, synExt_add]

lemma hank_zero : hank (0 : Fin t → K) = 0 := by
  ext a b
  simp [hank, synExt_zero]

/-- The Hankel cocycle `ξ ↦ hank(σ̄ ξ)`. -/
noncomputable def hankHom :
    ((Fin (2 ^ r - 1) → ZMod 2) ⧸ bchCode K r t α) →+ ((Fin t → K) →ₗ[K] (Fin t → K)) where
  toFun ξ := Matrix.mulVecLin (hank (sigmaQ t ξ))
  map_zero' := by rw [map_zero, hank_zero, Matrix.mulVecLin_zero]
  map_add' ξ ξ' := by rw [map_add, hank_add, Matrix.mulVecLin_add]

lemma hankHom_apply (ξ : (Fin (2 ^ r - 1) → ZMod 2) ⧸ bchCode K r t α) :
    hankHom t ξ = Matrix.mulVecLin (hank (sigmaQ t ξ)) := rfl

lemma hank_sigma_single (i : Fin (2 ^ r - 1)) :
    hank (sigma r α t (Pi.single i 1)) =
      Matrix.vecMulVec (fun a : Fin t => α ^ (i : ℕ) * (α ^ (i : ℕ)) ^ (a : ℕ))
        (fun b : Fin t => (α ^ (i : ℕ)) ^ (b : ℕ)) := by
  ext a b
  rw [hank, synExt_sigma r α t _ ((a : ℕ) + b + 1) (by omega)
    (by have := a.2; have := b.2; omega), syn_single, Matrix.vecMulVec_apply]
  ring

lemma rank_hank_single_le (i : Fin (2 ^ r - 1)) :
    (hank (sigma r α t (Pi.single i 1))).rank ≤ 1 := by
  rw [hank_sigma_single]
  exact Matrix.rank_vecMulVec_le _ _

lemma rank_hank_single_pos (ht : 1 ≤ t) (hn : 0 < 2 ^ r - 1) :
    1 ≤ (hank (sigma r α t (Pi.single (⟨0, hn⟩ : Fin (2 ^ r - 1)) 1))).rank := by
  classical
  rw [Nat.one_le_iff_ne_zero, Ne, Bilinear.rank_eq_zero_iff, hank_sigma_single]
  intro h
  have := congrFun (congrFun h ⟨0, ht⟩) ⟨0, ht⟩
  simp only [Matrix.vecMulVec_apply, Matrix.zero_apply, pow_zero, mul_one] at this
  exact one_ne_zero this

/-- `𝔼_s rank hank(s) ≥ t − t²(2t−1)/q`. -/
lemma avg_rank_hank_ge [DecidableEq K] (ht : t < Fintype.card K) :
    (t : ℝ) - (t : ℝ) ^ 2 * (2 * t - 1) / (Fintype.card K : ℝ) ≤
      (∑ s : Fin t → K, ((hank s).rank : ℝ)) / (Fintype.card K : ℝ) ^ t := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hqt : (0 : ℝ) < (Fintype.card K : ℝ) ^ t := by positivity
  set Z := (Finset.univ.filter fun s : Fin t → K => (hank s).det = 0).card with hZ
  have hSZ := card_det_hank_eq_zero_le (K := K) (t := t) ht
  rw [← hZ] at hSZ
  -- pointwise `rank ≥ t·[det ≠ 0]`
  have hpt : ∀ s : Fin t → K,
      (t : ℝ) * (if (hank s).det = 0 then 0 else 1) ≤ ((hank s).rank : ℝ) := by
    intro s
    split_ifs with h
    · simp
    · have hu : IsUnit (hank s) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
      rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin, mul_one]
  have hsum : ∑ s : Fin t → K, (t : ℝ) * (if (hank s).det = 0 then 0 else 1) =
      (t : ℝ) * ((Fintype.card K : ℝ) ^ t - Z) := by
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ∑ s : Fin t → K, (if (hank s).det = 0 then (0 : ℝ) else 1) =
        ∑ s : Fin t → K, (1 - if (hank s).det = 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Finset.sum_boole, ← hZ]
    push_cast
    ring
  have hlow : (t : ℝ) * ((Fintype.card K : ℝ) ^ t - Z) ≤
      ∑ s : Fin t → K, ((hank s).rank : ℝ) := by
    rw [← hsum]
    exact Finset.sum_le_sum fun s _ => hpt s
  rw [le_div_iff₀ hqt]
  -- `Z q ≤ t(2t−1) q^t`
  have hZR : (Z : ℝ) * (Fintype.card K : ℝ) ≤ (t : ℝ) * (2 * t - 1) * (Fintype.card K : ℝ) ^ t := by
    have : ((t * (2 * t - 1) : ℕ) : ℝ) = (t : ℝ) * (2 * t - 1) := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp
      · rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact hSZ
  have key : ((t : ℝ) - (t : ℝ) ^ 2 * (2 * t - 1) / (Fintype.card K : ℝ)) *
      (Fintype.card K : ℝ) ^ t = (t : ℝ) * (Fintype.card K : ℝ) ^ t -
        (t : ℝ) * ((t : ℝ) * (2 * t - 1) * (Fintype.card K : ℝ) ^ t) / (Fintype.card K : ℝ) := by
    field_simp
  rw [key]
  have hZle : (t : ℝ) * Z ≤
      (t : ℝ) * ((t : ℝ) * (2 * t - 1) * (Fintype.card K : ℝ) ^ t) / (Fintype.card K : ℝ) := by
    rw [le_div_iff₀ hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hZR (Nat.cast_nonneg _)
  linarith

lemma neg_eq_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x := by
  rw [← neg_one_smul (ZMod 2) x, show (-1 : ZMod 2) = 1 by decide, one_smul]

/-- **The bound of Proposition 6.10(c)**, assuming that the odd-syndrome map is onto
(redundancy `rt`). -/
theorem gamma_bound (hK : Fintype.card K = 2 ^ r) (ht1 : 1 ≤ t) (htq : t < 2 ^ r)
    (hs : Function.Surjective (sigma r α t)) :
    ENNReal.ofReal ((t : ℝ) - 2 * (t : ℝ) ^ 3 / (2 : ℝ) ^ r) ≤
      gammaCayAdd (quotCubeGens (bchCode K r t α))
        (VB.dist : VB K (Fin (2 * t) → K) → VB K (Fin (2 * t) → K) → ℝ) := by
  classical
  have hr := one_le_r hK
  have hn : 0 < 2 ^ r - 1 := by
    have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  set Q := (Fin (2 ^ r - 1) → ZMod 2) ⧸ bchCode K r t α with hQ
  have : Nonempty (Fin (2 ^ r - 1)) := ⟨⟨0, hn⟩⟩
  letI : Fintype Q := Fintype.ofFinite Q
  set s := quotCubeGens (bchCode K r t α) with hs_def
  -- symmetry and generation
  have hsym : ∃ σ : Fin (2 ^ r - 1) ≃ Fin (2 ^ r - 1), ∀ i, s (σ i) = -s i :=
    ⟨Equiv.refl _, fun i => (neg_eq_self_zmod2 _).symm⟩
  have hgen : AddSubgroup.closure (Set.range s) = ⊤ := by
    rw [eq_top_iff]
    intro ξ _
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    have hc : Submodule.Quotient.mk (p := bchCode K r t α) c =
        ∑ i, c i • s i := by
      conv_lhs => rw [← Finset.univ_sum_single c]
      rw [← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Pi.single i (c i) = c i • (Pi.single i 1 : Fin (2 ^ r - 1) → ZMod 2) by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
      rfl
    rw [hc]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rcases QCube.zmod2_cases (c i) with h | h
    · rw [h, zero_smul]; exact AddSubgroup.zero_mem _
    · rw [h, one_smul]; exact AddSubgroup.subset_closure ⟨i, rfl⟩
  -- the cocycle principle
  have hcoc := prop_cocycle_abelian K Q (Fin (2 ^ r - 1)) s hsym hgen (Fin t → K) (Fin t → K)
    (hankHom t)
  have e : ((Fin t → K) × (Fin t → K)) ≃ₗ[K] (Fin (2 * t) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; ring)
  have htr := Schur.gammaCayAdd_VB_le s e
  -- numerator and denominator
  set num := avg (fun ξ : Q =>
    (finrank K (LinearMap.range (Matrix.mulVecLin (hank (sigmaQ t ξ)))) : ℝ)) with hnum_def
  set den := avg (fun i : Fin (2 ^ r - 1) =>
    (finrank K (LinearMap.range (Matrix.mulVecLin (hank (sigmaQ t (s i))))) : ℝ)) with hden_def
  have hsi : ∀ i, sigmaQ (α := α) t (s i) = sigma r α t (Pi.single i 1) := fun i => rfl
  have hden_le : den ≤ 1 := by
    rw [hden_def, Fourier.avg_eq_sum, div_le_one (by exact_mod_cast Fintype.card_pos)]
    calc ∑ i : Fin (2 ^ r - 1),
          (finrank K (LinearMap.range (Matrix.mulVecLin (hank (sigmaQ t (s i))))) : ℝ)
        ≤ ∑ _i : Fin (2 ^ r - 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hsi]
          exact_mod_cast rank_hank_single_le t i
      _ = Fintype.card (Fin (2 ^ r - 1)) := by simp
  have hden_pos : 0 < den := by
    rw [hden_def, Fourier.avg_eq_sum]
    apply div_pos _ (by exact_mod_cast Fintype.card_pos)
    have h1 : (1 : ℝ) ≤ (finrank K (LinearMap.range (Matrix.mulVecLin
        (hank (sigmaQ t (s ⟨0, hn⟩))))) : ℝ) := by
      rw [hsi]
      exact_mod_cast rank_hank_single_pos t ht1 hn
    have h2 : (finrank K (LinearMap.range (Matrix.mulVecLin
        (hank (sigmaQ t (s ⟨0, hn⟩))))) : ℝ) ≤ ∑ i : Fin (2 ^ r - 1),
          (finrank K (LinearMap.range (Matrix.mulVecLin (hank (sigmaQ t (s i))))) : ℝ) :=
      Finset.single_le_sum (f := fun i : Fin (2 ^ r - 1) =>
        (finrank K (LinearMap.range (Matrix.mulVecLin (hank (sigmaQ t (s i))))) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ _)
    linarith
  -- the numerator through the bijection `σ̄ : Q ≃ K^t`
  have hbij := sigmaQ_bijective (r := r) (α := α) t hs
  have hcardQ : Fintype.card Q = Fintype.card (Fin t → K) := Fintype.card_of_bijective hbij
  have hnum_eq : num = (∑ y : Fin t → K, ((hank y).rank : ℝ)) / (Fintype.card K : ℝ) ^ t := by
    rw [hnum_def, Fourier.avg_eq_sum, hcardQ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    congr 1
    exact Fintype.sum_bijective _ hbij _ _ fun ξ => rfl
  have hqt : t < Fintype.card K := by rw [hK]; exact htq
  have hnum_ge := avg_rank_hank_ge t hqt
  rw [← hnum_eq] at hnum_ge
  have hnum0 : 0 ≤ num := by
    rw [hnum_def]
    exact Fourier.avg_nonneg fun _ => Nat.cast_nonneg _
  have hqR : (Fintype.card K : ℝ) = (2 : ℝ) ^ r := by exact_mod_cast hK
  have hbound : (t : ℝ) - 2 * (t : ℝ) ^ 3 / (2 : ℝ) ^ r ≤ num / den := by
    refine le_trans ?_ (le_div_self hnum0 hden_pos hden_le)
    refine le_trans ?_ hnum_ge
    rw [hqR]
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have : (t : ℝ) ^ 2 * (2 * t - 1) ≤ 2 * (t : ℝ) ^ 3 := by nlinarith [sq_nonneg (t : ℝ)]
    have := div_le_div_of_nonneg_right this h2r.le
    linarith
  exact (ENNReal.ofReal_le_ofReal hbound).trans (hcoc.trans htr)

end Gamma

/-! ### Part (b): `2t ≤ 2^{r/2}` gives the coset condition -/

lemma odd_lt_of_real {r t : ℕ} (h : (2 * t : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) / 2)) {l : ℕ}
    (hl : l < t) : 2 * l + 1 < 2 ^ ((r + 1) / 2) := by
  have h1 : ((2 * l + 1 : ℕ) : ℝ) < 2 * t := by
    have : 2 * l + 1 < 2 * t := by omega
    exact_mod_cast this
  have h2 : (r : ℝ) / 2 ≤ (((r + 1) / 2 : ℕ) : ℝ) := by
    have : r ≤ 2 * ((r + 1) / 2) := by omega
    have : (r : ℝ) ≤ 2 * (((r + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h3 : (2 : ℝ) ^ ((r : ℝ) / 2) ≤ (2 : ℝ) ^ ((((r + 1) / 2 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  rw [Real.rpow_natCast] at h3
  have h4 : ((2 * l + 1 : ℕ) : ℝ) < ((2 ^ ((r + 1) / 2) : ℕ) : ℝ) := by
    push_cast at h1 h3 ⊢
    linarith
  exact_mod_cast h4

/-- Part (b): under `2t ≤ 2^{r/2}` the cosets of `1, 3, …, 2t − 1` have size `r` and are
distinct. -/
lemma cosets_of_small {r t : ℕ} (h : (2 * t : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) / 2)) :
    (∀ j ∈ (Finset.range t).image (fun i => 2 * i + 1), (cycCoset r j).card = r) ∧
      ∀ j ∈ (Finset.range t).image (fun i => 2 * i + 1),
        ∀ j' ∈ (Finset.range t).image (fun i => 2 * i + 1), j ≠ j' →
          cycCoset r j ≠ cycCoset r j' := by
  have hB : 2 * ((r + 1) / 2) ≤ r + 1 := Nat.mul_div_le _ _
  constructor
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
    exact card_cycCoset hB (odd_lt_of_real h (Finset.mem_range.1 hl)) (odd_two_mul_add_one l)
  · intro j hj j' hj' hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hj'
    exact cycCoset_ne hB (odd_lt_of_real h (Finset.mem_range.1 hl))
      (odd_lt_of_real h (Finset.mem_range.1 hl')) (odd_two_mul_add_one l)
      (odd_two_mul_add_one l') hne

end BCH

end PaperIII
