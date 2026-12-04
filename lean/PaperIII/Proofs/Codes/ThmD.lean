import PaperIII.Proofs.Codes.ThmDPoincare
import PaperIII.Proofs.Algebra.RankTail
/-!
# Theorem 5.3(c)

`E_q = (M_fin(F_q), ϱ_q)` does not coarsely embed on average into Hilbert space, nor into `L_p`,
`1 ≤ p < ∞`.

* `not_embeds_of_uniform_bound`: if every map `g : M_m(F_q) → Y` whose rank-one edges have length
  `≤ M` satisfies `𝔼_{A,B} d(gA, gB) ≤ K(M)` (uniformly in `m`), then `E_q` does not coarsely embed
  on average into `Y`. (Test measures: `μ_m` uniform on `M_m(F_q)` in the upper left corner; the
  `ω`-energy is `≥ ω(√(2m−2))/2` by Lemma 5.5, `lem_ranktail` of the Algebra files.)
* The uniform bound holds for inner product spaces (`hilbert_poincare` with `γ_H(H_m) < 2`) and for
  `L_p(ν)`, `1 ≤ p < ∞` (`poincare_p` pointwise in `ω`, then integrated).
-/

namespace PaperIII

open scoped BigOperators ENNReal
open Finset MeasureTheory Filter

namespace ThmD

/-! ### The bilinear forms graph: the real Poincaré inequality with constant `2` -/

lemma bilinear_real_poincare (F : Type) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (g : Matrix (Fin m) (Fin m) F → ℝ) :
    pairEnergy realDist g ≤
      2 * arcEnergy (cayArcAdd fun R : RankOne F m => R.1) realDist g := by
  obtain ⟨-, hγ, hlt, hle⟩ := lem_bilinear F m hm
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hc0 : 0 ≤ ((Fintype.card F : ℝ) ^ m - 1) ^ 2 /
      (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (2 * m - 1)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by positivity))
  have h1 := pair_le_of_gammaArc _ _ hc0 hγ g
  have h2 := Fourier.arcEnergy_nonneg (cayArcAdd fun R : RankOne F m => R.1) realDist g
  have h3 : ((Fintype.card F : ℝ) ^ m - 1) ^ 2 /
      (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (2 * m - 1)) ≤ 2 := by linarith
  nlinarith

/-! ### Power means -/

lemma avg_le_avg_rpow {β : Type*} [Fintype β] [Nonempty β] {x : β → ℝ} (hx : ∀ i, 0 ≤ x i)
    {r : ℝ} (hr : 1 ≤ r) : avg x ≤ (avg fun i => x i ^ r) ^ (1 / r) := by
  rcases hr.lt_or_eq with hr1 | hr1
  · have hpq := Real.HolderConjugate.conjExponent hr1
    have h := avg_mul_le_holder (a := x) (b := fun _ => (1 : ℝ)) hx (fun _ => zero_le_one) hpq
    simp only [mul_one, Real.one_rpow] at h
    have h1 : avg (fun _ : β => (1 : ℝ)) = 1 := by
      rw [Fourier.avg_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self (by exact_mod_cast Fintype.card_ne_zero)
    rw [h1, Real.one_rpow, mul_one] at h
    exact h
  · subst hr1
    simp

/-! ### `L_p`-valued maps -/

section Lp

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure Ω}

lemma lp_norm_rpow (hp : p ≠ ⊤) (h : Lp ℝ p ν) :
    ‖h‖ ^ p.toReal = ∫ ω, |(h : Ω → ℝ) ω| ^ p.toReal ∂ν := by
  have hp0 : p ≠ 0 := by
    have := (Fact.out : 1 ≤ p); intro h0; rw [h0] at this; simp at this
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 hp
    (Lp.aestronglyMeasurable h)]
  have hI : 0 ≤ ∫ ω, ‖(h : Ω → ℝ) ω‖ ^ p.toReal ∂ν :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.rpow_inv_rpow hI hr.ne']
  simp only [Real.norm_eq_abs]

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
  (s : I → A)

/-- **Poincaré inequality for `L_p(ν)`-valued maps.** -/
theorem lp_poincare (hp : p ≠ ⊤) {c : ℝ}
    (hc : ∀ g : A → ℝ, pairEnergy realDist g ≤ c * arcEnergy (cayArcAdd s) realDist g)
    (hc0 : 0 ≤ c) (g : A → Lp ℝ p ν) :
    avg (fun uv : A × A => ‖g uv.1 - g uv.2‖ ^ p.toReal) ≤
      2 ^ (p.toReal + 1) * (4 * c * p.toReal) ^ p.toReal *
        avg (fun e : A × I => ‖g e.1 - g (e.1 + s e.2)‖ ^ p.toReal) := by
  have hp1 : 1 ≤ p.toReal := by
    have h := (Fact.out : 1 ≤ p)
    have := ENNReal.toReal_mono hp h
    simpa using this
  have hp0 : p ≠ 0 := by
    have := (Fact.out : 1 ≤ p); intro h0; rw [h0] at this; simp at this
  set r := p.toReal with hr
  set K := 2 ^ (r + 1) * (4 * c * r) ^ r with hK
  have hK0 : 0 ≤ K := by positivity
  set G : A → Ω → ℝ := fun u => (g u : Ω → ℝ) with hG
  -- `‖g u − g v‖^r = ∫ |G u − G v|^r`
  have hnorm : ∀ u v : A, ‖g u - g v‖ ^ r = ∫ ω, |G u ω - G v ω| ^ r ∂ν := by
    intro u v
    rw [lp_norm_rpow hp]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g u) (g v)] with ω hω
    rw [hω, Pi.sub_apply]
  have hint : ∀ u v : A, Integrable (fun ω => |G u ω - G v ω| ^ r) ν := by
    intro u v
    have := ((Lp.memLp (g u)).sub (Lp.memLp (g v))).integrable_norm_rpow hp0 hp
    simpa [Real.norm_eq_abs] using this
  have hL : avg (fun uv : A × A => ‖g uv.1 - g uv.2‖ ^ r) =
      ∫ ω, avg (fun uv : A × A => |G uv.1 ω - G uv.2 ω| ^ r) ∂ν := by
    simp only [Fourier.avg_eq_sum, hnorm]
    rw [integral_div, integral_finsetSum _ fun uv _ => hint uv.1 uv.2]
  have hR : avg (fun e : A × I => ‖g e.1 - g (e.1 + s e.2)‖ ^ r) =
      ∫ ω, avg (fun e : A × I => |G e.1 ω - G (e.1 + s e.2) ω| ^ r) ∂ν := by
    simp only [Fourier.avg_eq_sum, hnorm]
    rw [integral_div, integral_finsetSum _ fun e _ => hint e.1 (e.1 + s e.2)]
  have hiL : Integrable (fun ω => avg (fun uv : A × A => |G uv.1 ω - G uv.2 ω| ^ r)) ν := by
    simp only [Fourier.avg_eq_sum]
    exact (integrable_finsetSum _ fun uv _ => hint uv.1 uv.2).div_const _
  have hiR : Integrable (fun ω => avg (fun e : A × I => |G e.1 ω - G (e.1 + s e.2) ω| ^ r)) ν := by
    simp only [Fourier.avg_eq_sum]
    exact (integrable_finsetSum _ fun e _ => hint e.1 (e.1 + s e.2)).div_const _
  rw [hL, hR, ← integral_const_mul]
  refine integral_mono hiL (hiR.const_mul K) fun ω => ?_
  exact poincare_p s hc hc0 hp1 (fun u => G u ω)

end Lp

/-! ### `M_m(F)` inside `M_fin(F)` -/

section Embed

variable {F : Type} [Field F]

lemma pairMap_injective (m : ℕ) :
    Function.Injective (fun ij : Fin m × Fin m => ((ij.1 : ℕ), (ij.2 : ℕ))) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- The embedding of `M_m(F)` into the upper left corner of `M_fin(F)`. -/
noncomputable def emb (m : ℕ) (A : Matrix (Fin m) (Fin m) F) : FinMat F :=
  Finsupp.mapDomain (fun ij : Fin m × Fin m => ((ij.1 : ℕ), (ij.2 : ℕ)))
    (Finsupp.equivFunOnFinite.symm fun ij : Fin m × Fin m => A ij.1 ij.2)

lemma emb_apply_lt {m : ℕ} (A : Matrix (Fin m) (Fin m) F) (i j : Fin m) :
    emb m A ((i : ℕ), (j : ℕ)) = A i j := by
  rw [emb, show ((i : ℕ), (j : ℕ)) = (fun ij : Fin m × Fin m => ((ij.1 : ℕ), (ij.2 : ℕ))) (i, j)
    from rfl, Finsupp.mapDomain_apply_of_injective (pairMap_injective m)]
  simp

lemma emb_apply_ge {m : ℕ} (A : Matrix (Fin m) (Fin m) F) {i j : ℕ} (h : ¬ (i < m ∧ j < m)) :
    emb m A (i, j) = 0 := by
  rw [emb, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨⟨a, b⟩, hab⟩
  simp only [Prod.mk.injEq] at hab
  exact h ⟨hab.1 ▸ a.2, hab.2 ▸ b.2⟩

lemma emb_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) F) : emb m (A - B) = emb m A - emb m B := by
  rw [emb, emb, emb, ← Finsupp.mapDomain_sub]
  congr 1
  ext ij
  simp

lemma emb_injective (m : ℕ) : Function.Injective (emb (F := F) m) := by
  intro A B h
  ext i j
  rw [← emb_apply_lt A i j, ← emb_apply_lt B i j, h]

/-- The truncation of `emb m A` to size `m'` is `P A Pᵀ`. -/
lemma trunc_emb {m : ℕ} (A : Matrix (Fin m) (Fin m) F) (m' : ℕ) :
    (Matrix.of fun i j : Fin m' => emb m A ((i : ℕ), (j : ℕ))) =
      (Matrix.of fun (i : Fin m') (k : Fin m) => if (i : ℕ) = k then (1 : F) else 0) * A *
        (Matrix.of fun (i : Fin m') (k : Fin m) => if (i : ℕ) = k then (1 : F) else 0).transpose := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hi : (i : ℕ) < m
  · by_cases hj : (j : ℕ) < m
    · rw [show ((i : ℕ), (j : ℕ)) = (((⟨i, hi⟩ : Fin m) : ℕ), ((⟨j, hj⟩ : Fin m) : ℕ)) from rfl,
        emb_apply_lt]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin m)]
      · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin m)]
        · simp
        · intro k _ hk
          rw [if_neg (fun h => hk (Fin.ext h.symm)), zero_mul]
        · simp
      · intro l _ hl
        rw [if_neg (fun h => hl (Fin.ext h.symm)), mul_zero]
      · simp
    · rw [emb_apply_ge A (fun h => hj h.2)]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg (fun (h : (j : ℕ) = (l : ℕ)) => hj (h ▸ l.2)), mul_zero]
  · rw [emb_apply_ge A (fun h => hi h.1)]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Finset.sum_eq_zero fun k _ => by
      rw [if_neg (fun (h : (i : ℕ) = (k : ℕ)) => hi (h ▸ k.2)), zero_mul], zero_mul]

lemma finRank_emb {m : ℕ} (A : Matrix (Fin m) (Fin m) F) : finRank (emb m A) = A.rank := by
  unfold finRank
  have hle : ∀ m', (Matrix.of fun i j : Fin m' => emb m A ((i : ℕ), (j : ℕ))).rank ≤ A.rank := by
    intro m'
    rw [trunc_emb]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  apply le_antisymm (ciSup_le hle)
  have hm : (Matrix.of fun i j : Fin m => emb m A ((i : ℕ), (j : ℕ))) = A := by
    ext i j; simp [emb_apply_lt]
  calc A.rank = (Matrix.of fun i j : Fin m => emb m A ((i : ℕ), (j : ℕ))).rank := by rw [hm]
    _ ≤ _ := le_ciSup (f := fun m' => (Matrix.of fun i j : Fin m' => emb m A ((i : ℕ), (j : ℕ))).rank)
        ⟨A.rank, by rintro _ ⟨m', rfl⟩; exact hle m'⟩ m

lemma rhoQ_emb {m : ℕ} (A B : Matrix (Fin m) (Fin m) F) :
    rhoQ (emb m A) (emb m B) = Real.sqrt (2 * ((A - B).rank : ℝ)) := by
  rw [rhoQ, ← emb_sub, finRank_emb]

end Embed

/-! ### The test measures and the contradiction -/

section Contra

variable {F : Type} [Field F] [Fintype F]

/-- The uniform probability measure on `M_m(F) ⊆ M_fin(F)` (σ-algebra `⊤`). -/
noncomputable def muU (m : ℕ) : @Measure (FinMat F) ⊤ :=
  (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ≥0∞)⁻¹ •
    ∑ A : Matrix (Fin m) (Fin m) F, @Measure.dirac (FinMat F) ⊤ (emb m A)

lemma card_mat_ne_zero (m : ℕ) : (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

lemma lintegral_muU (m : ℕ) (φ : FinMat F → ℝ≥0∞) :
    @lintegral (FinMat F) ⊤ (muU m) φ =
      (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ≥0∞)⁻¹ *
        ∑ A : Matrix (Fin m) (Fin m) F, φ (emb m A) := by
  letI : MeasurableSpace (FinMat F) := ⊤
  rw [muU, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  exact lintegral_dirac' _ measurable_from_top

lemma muU_prob (m : ℕ) : @IsProbabilityMeasure (FinMat F) ⊤ (muU m) := by
  letI : MeasurableSpace (FinMat F) := ⊤
  constructor
  rw [muU, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (card_mat_ne_zero m) (ENNReal.natCast_ne_top _)

lemma muU_singleton (m : ℕ) (A : Matrix (Fin m) (Fin m) F) : (muU m) {emb m A} ≠ 0 := by
  letI : MeasurableSpace (FinMat F) := ⊤
  rw [muU, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  refine mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ?_
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun B : Matrix (Fin m) (Fin m) F =>
    (@Measure.dirac (FinMat F) ⊤ (emb m B)) {emb m A}) (fun _ _ => bot_le) (Finset.mem_univ A)))
  simp [Measure.dirac_apply_of_mem (Set.mem_singleton (emb m A))]

/-- `ofReal 𝔼_{A,B} d = N⁻¹ ∑_A N⁻¹ ∑_B ofReal d`. -/
lemma ofReal_avg_pair (m : ℕ) (d : Matrix (Fin m) (Fin m) F → Matrix (Fin m) (Fin m) F → ℝ)
    (hd : ∀ A B, 0 ≤ d A B) :
    ENNReal.ofReal (avg fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
        d AB.1 AB.2) =
      (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ≥0∞)⁻¹ *
        ∑ A, ((Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ≥0∞)⁻¹ *
          ∑ B, ENNReal.ofReal (d A B)) := by
  have hN : (0 : ℝ) < Fintype.card (Matrix (Fin m) (Fin m) F) := by
    exact_mod_cast Fintype.card_pos
  have h1 : (avg fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F => d AB.1 AB.2) =
      (Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ)⁻¹ *
        ∑ A, ((Fintype.card (Matrix (Fin m) (Fin m) F) : ℝ)⁻¹ * ∑ B, d A B) := by
    rw [Fourier.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.mul_sum]
    push_cast
    field_simp
  rw [h1, ENNReal.ofReal_mul (inv_nonneg.2 hN.le),
    ENNReal.ofReal_sum_of_nonneg fun A _ => mul_nonneg (inv_nonneg.2 hN.le)
      (Finset.sum_nonneg fun B _ => hd A B)]
  rw [ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hN.le), ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun B _ => hd A B]

lemma rank_neg' {m : ℕ} (A : Matrix (Fin m) (Fin m) F) : (-A).rank = A.rank := by
  unfold Matrix.rank
  rw [show (-A).mulVecLin = -A.mulVecLin from
    LinearMap.ext fun v => by
      rw [Matrix.mulVecLin_apply, LinearMap.neg_apply, Matrix.mulVecLin_apply, Matrix.neg_mulVec],
    LinearMap.range_neg]

/-- **Abstract contradiction**: a uniform bound for `𝔼 d(gA, gB)` over maps with bounded rank-one
edges rules out coarse embeddings on average. -/
theorem not_embeds_of_uniform_bound {Y : Type*} [PseudoMetricSpace Y]
    (hY : ∀ M : ℝ, 0 ≤ M → ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m →
      ∀ g : Matrix (Fin m) (Fin m) F → Y,
        (∀ (A : Matrix (Fin m) (Fin m) F) (R : RankOne F m), dist (g A) (g (A + R.1)) ≤ M) →
          avg (fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
            dist (g AB.1) (g AB.2)) ≤ K) :
    ¬ CoarselyEmbedsOnAverageDisc (FinMat F) rhoQ Y := by
  classical
  rintro ⟨ω, σ, Ω, hω, hσ, -, hω0, -, hωt, hσt, -, hemb⟩
  obtain ⟨K, hK⟩ := hY (Ω (Real.toNNReal (Real.sqrt 2)) : ℝ) (NNReal.coe_nonneg _)
  -- choose `m` with `σ(ω(√(2m−2))/2) > K`
  obtain ⟨e₁, he₁⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hσt (Real.toNNReal K + 1))
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hωt (2 * e₁))
  set m : ℕ := ⌈(r₁ : ℝ) ^ 2⌉₊ + 2 with hm_def
  have hm1 : 1 ≤ m := by omega
  have hm2 : (2 : ℝ) ≤ m := by
    have : (2 : ℕ) ≤ m := by omega
    exact_mod_cast this
  have hr : r₁ ≤ Real.toNNReal (Real.sqrt (2 * ((m : ℝ) - 1))) := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    have hpos : 0 ≤ 2 * ((m : ℝ) - 1) := by linarith
    rw [Real.le_sqrt (NNReal.coe_nonneg _) hpos]
    have h1 : (r₁ : ℝ) ^ 2 ≤ (⌈(r₁ : ℝ) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (⌈(r₁ : ℝ) ^ 2⌉₊ : ℝ) + 2 := by rw [hm_def]; push_cast; ring
    rw [h2]
    nlinarith [sq_nonneg (r₁ : ℝ)]
  set ω₀ := ω (Real.toNNReal (Real.sqrt (2 * ((m : ℝ) - 1)))) with hω₀
  have hω₀big : 2 * e₁ ≤ ω₀ := hr₁ _ hr
  have hσbig : Real.toNNReal K + 1 ≤ σ (ω₀ / 2) := he₁ _ (by
    rw [le_div_iff₀ (by norm_num : (0 : NNReal) < 2)]; rw [mul_comm]; exact hω₀big)
  -- the test measure
  obtain ⟨f, hfLip, hfavg⟩ := hemb (muU m) (muU_prob m)
  set g : Matrix (Fin m) (Fin m) F → Y := fun A => f (emb m A) with hg
  have hedge : ∀ (A : Matrix (Fin m) (Fin m) F) (R : RankOne F m),
      dist (g A) (g (A + R.1)) ≤ (Ω (Real.toNNReal (Real.sqrt 2)) : ℝ) := by
    intro A R
    have := hfLip (emb m A) (emb m (A + R.1)) (muU_singleton m A) (muU_singleton m _)
    rw [rhoQ_emb, sub_add_cancel_left, rank_neg', R.2] at this
    simpa using this
  have hbound := hK m hm1 g hedge
  -- the ω-energy
  set N := Fintype.card (Matrix (Fin m) (Fin m) F) with hN_def
  set E : NNReal := (N : NNReal)⁻¹ * ∑ A : Matrix (Fin m) (Fin m) F,
    ((N : NNReal)⁻¹ * ∑ B : Matrix (Fin m) (Fin m) F,
      ω (Real.toNNReal (rhoQ (emb m A) (emb m B)))) with hE_def
  have hNne : (N : NNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hE : (@lintegral (FinMat F) ⊤ (muU m) fun x => @lintegral (FinMat F) ⊤ (muU m) fun y =>
      ((ω (Real.toNNReal (rhoQ x y)) : NNReal) : ℝ≥0∞)) = (E : ℝ≥0∞) := by
    rw [lintegral_muU]
    simp_rw [lintegral_muU]
    rw [hE_def]
    push_cast [ENNReal.coe_inv hNne]
    rfl
  have hσE := hfavg E hE
  rw [lintegral_muU] at hσE
  simp_rw [lintegral_muU] at hσE
  rw [← ofReal_avg_pair m (fun A B => dist (g A) (g B)) (fun A B => dist_nonneg)] at hσE
  have hσE' : (σ E : ℝ) ≤ K := by
    have := (ENNReal.ofReal_le_ofReal hbound)
    have h2 := hσE.trans this
    rw [← ENNReal.ofReal_coe_nnreal] at h2
    have hK0 : 0 ≤ K := le_trans (Fourier.avg_nonneg fun _ => dist_nonneg) hbound
    exact (ENNReal.ofReal_le_ofReal_iff hK0).1 h2
  -- `E ≥ ω₀/2` (Lemma 5.5)
  have hElow : ω₀ / 2 ≤ E := by
    have hrank := (lem_ranktail F).2.2 m
    rw [probRankGE] at hrank
    set Cgood := Finset.univ.filter fun C : Matrix (Fin m) (Fin m) F => m - 1 ≤ C.rank with hCg
    have hcardC : Nat.card {C : Matrix (Fin m) (Fin m) F // m - 1 ≤ C.rank} = Cgood.card :=
      Nat.subtype_card _ fun C => by simp [hCg]
    have hNq : (Nat.card F : ℝ) ^ (m * m) = (N : ℝ) := by
      rw [hN_def, Nat.card_eq_fintype_card,
        show Fintype.card (Matrix (Fin m) (Fin m) F) = Fintype.card (Fin m → Fin m → F) from rfl,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      push_cast; rfl
    rw [hcardC, hNq] at hrank
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
    -- pointwise lower bound
    have hpt : ∀ A B : Matrix (Fin m) (Fin m) F,
        (if m - 1 ≤ (A - B).rank then (ω₀ : ℝ) else 0) ≤
          (ω (Real.toNNReal (rhoQ (emb m A) (emb m B))) : ℝ) := by
      intro A B
      split_ifs with h
      · rw [hω₀, NNReal.coe_le_coe]
        apply hω
        rw [rhoQ_emb]
        apply Real.toNNReal_le_toNNReal
        apply Real.sqrt_le_sqrt
        have : ((m - 1 : ℕ) : ℝ) ≤ ((A - B).rank : ℝ) := by exact_mod_cast h
        rw [Nat.cast_sub hm1] at this
        push_cast at this
        linarith
      · exact NNReal.coe_nonneg _
    have hcount : ∀ A : Matrix (Fin m) (Fin m) F,
        ∑ B : Matrix (Fin m) (Fin m) F, (if m - 1 ≤ (A - B).rank then (ω₀ : ℝ) else 0) =
          Cgood.card * (ω₀ : ℝ) := by
      intro A
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 2
      apply Finset.card_bij (fun B _ => A - B)
      · intro B hB
        simp only [hCg, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
        exact hB
      · intro B _ B' _ h; exact sub_right_injective h
      · intro C hC
        refine ⟨A - C, ?_, by abel⟩
        simp only [hCg, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
        rw [show A - (A - C) = C by abel]; exact hC
    have hEreal : (E : ℝ) = (N : ℝ)⁻¹ * ∑ A : Matrix (Fin m) (Fin m) F,
        ((N : ℝ)⁻¹ * ∑ B : Matrix (Fin m) (Fin m) F,
          (ω (Real.toNNReal (rhoQ (emb m A) (emb m B))) : ℝ)) := by
      rw [hE_def]; push_cast; rfl
    have hlow : (N : ℝ)⁻¹ * ((Cgood.card : ℝ) * (ω₀ : ℝ)) ≤ (E : ℝ) := by
      rw [hEreal]
      calc (N : ℝ)⁻¹ * ((Cgood.card : ℝ) * (ω₀ : ℝ))
          = (N : ℝ)⁻¹ * ∑ A : Matrix (Fin m) (Fin m) F,
              ((N : ℝ)⁻¹ * ((Cgood.card : ℝ) * (ω₀ : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN_def]
            field_simp
        _ ≤ _ := by
            gcongr with A
            rw [← hcount A]
            exact Finset.sum_le_sum fun B _ => hpt A B
    rw [← NNReal.coe_le_coe, NNReal.coe_div]
    have hω₀0 : (0 : ℝ) ≤ ω₀ := NNReal.coe_nonneg _
    have : (ω₀ : ℝ) / 2 ≤ (N : ℝ)⁻¹ * ((Cgood.card : ℝ) * (ω₀ : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)] at hrank
      have h3 : (N : ℝ)⁻¹ * ((Cgood.card : ℝ) * (ω₀ : ℝ)) = (Cgood.card / N) * ω₀ := by
        field_simp
      rw [h3]
      have h4 : (1 : ℝ) / 2 ≤ Cgood.card / N := by
        rw [le_div_iff₀ hNpos]; linarith
      nlinarith
    push_cast at this ⊢
    linarith
  -- contradiction
  have h1 : σ (ω₀ / 2) ≤ σ E := hσ hElow
  have h2 : (σ (ω₀ / 2) : ℝ) ≤ K := le_trans (NNReal.coe_le_coe.2 h1) hσE'
  have h3 : ((Real.toNNReal K + 1 : NNReal) : ℝ) ≤ σ (ω₀ / 2) := NNReal.coe_le_coe.2 hσbig
  push_cast at h3
  have h4 : K ≤ (Real.toNNReal K : ℝ) := Real.le_coe_toNNReal K
  linarith

end Contra

/-! ### The two targets -/

section Targets

variable {F : Type} [Field F] [Fintype F]

lemma rankOne_nonempty {m : ℕ} (hm : 1 ≤ m) : Nonempty (RankOne F m) := by
  classical
  have he : (Pi.single (⟨0, hm⟩ : Fin m) (1 : F) : Fin m → F) ≠ 0 := by
    intro h; have := congrFun h ⟨0, hm⟩; simp at this
  exact ⟨⟨Matrix.vecMulVec _ _, Bilinear.rank_vecMulVec_eq_one he he⟩⟩

lemma avg_const' {β : Type*} [Fintype β] [Nonempty β] (c : ℝ) : avg (fun _ : β => c) = c := by
  rw [Fourier.avg_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The uniform bound for inner product spaces. -/
lemma hilbert_bound (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∀ M : ℝ, 0 ≤ M → ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ g : Matrix (Fin m) (Fin m) F → H,
      (∀ (A : Matrix (Fin m) (Fin m) F) (R : RankOne F m), dist (g A) (g (A + R.1)) ≤ M) →
        avg (fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
          dist (g AB.1) (g AB.2)) ≤ K := by
  intro M hM
  refine ⟨Real.sqrt 2 * M, fun m hm g hg => ?_⟩
  have := rankOne_nonempty (F := F) hm
  have hP := hilbert_poincare (fun R : RankOne F m => R.1) (bilinear_real_poincare F hm) g
  have harc : avg (fun e : Matrix (Fin m) (Fin m) F × RankOne F m =>
      ‖g e.1 - g (e.1 + e.2.1)‖ ^ 2) ≤ M ^ 2 := by
    calc _ ≤ avg (fun _ : Matrix (Fin m) (Fin m) F × RankOne F m => M ^ 2) := avg_mono fun e => by
          have h := hg e.1 e.2
          rw [dist_eq_norm] at h
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = M ^ 2 := avg_const' _
  have h2 : avg (fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
      ‖g AB.1 - g AB.2‖ ^ 2) ≤ 2 * M ^ 2 := hP.trans (by linarith)
  have h3 := avg_le_avg_rpow (x := fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
    ‖g AB.1 - g AB.2‖) (fun _ => norm_nonneg _) (r := 2) one_le_two
  simp only [dist_eq_norm]
  have h4 : (avg fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
      ‖g AB.1 - g AB.2‖ ^ (2 : ℝ)) ≤ 2 * M ^ 2 := by
    simpa [Real.rpow_two] using h2
  calc _ ≤ _ := h3
    _ ≤ (2 * M ^ 2) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (Fourier.avg_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) h4
          (by norm_num)
    _ = Real.sqrt 2 * M := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hM]

/-- The uniform bound for `L_p(ν)`, `1 ≤ p < ∞`. -/
lemma lp_bound {Ω : Type*} [MeasurableSpace Ω] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ν : Measure Ω) :
    ∀ M : ℝ, 0 ≤ M → ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ g : Matrix (Fin m) (Fin m) F → Lp ℝ p ν,
      (∀ (A : Matrix (Fin m) (Fin m) F) (R : RankOne F m), dist (g A) (g (A + R.1)) ≤ M) →
        avg (fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
          dist (g AB.1) (g AB.2)) ≤ K := by
  intro M hM
  have hr1 : 1 ≤ p.toReal := by
    have h := (Fact.out : 1 ≤ p)
    have := ENNReal.toReal_mono hp h
    simpa using this
  set r := p.toReal with hr
  set C := 2 ^ (r + 1) * (4 * 2 * r) ^ r with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C ^ (1 / r) * M, fun m hm g hg => ?_⟩
  have := rankOne_nonempty (F := F) hm
  have hP := lp_poincare (fun R : RankOne F m => R.1) hp (bilinear_real_poincare F hm)
    (by norm_num : (0 : ℝ) ≤ 2) g
  have harc : avg (fun e : Matrix (Fin m) (Fin m) F × RankOne F m =>
      ‖g e.1 - g (e.1 + e.2.1)‖ ^ r) ≤ M ^ r := by
    calc _ ≤ avg (fun _ : Matrix (Fin m) (Fin m) F × RankOne F m => M ^ r) := avg_mono fun e => by
          have h := hg e.1 e.2
          rw [dist_eq_norm] at h
          exact Real.rpow_le_rpow (norm_nonneg _) h (by linarith)
      _ = M ^ r := avg_const' _
  have h2 : avg (fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
      ‖g AB.1 - g AB.2‖ ^ r) ≤ C * M ^ r := hP.trans (mul_le_mul_of_nonneg_left harc hC0)
  have h3 := avg_le_avg_rpow (x := fun AB : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
    ‖g AB.1 - g AB.2‖) (fun _ => norm_nonneg _) hr1
  simp only [dist_eq_norm]
  have hr0 : r ≠ 0 := by linarith
  calc _ ≤ _ := h3
    _ ≤ (C * M ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Fourier.avg_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) h2
          (by positivity)
    _ = C ^ (1 / r) * M := by
        rw [Real.mul_rpow hC0 (Real.rpow_nonneg hM _), one_div, Real.rpow_rpow_inv hM hr0]

end Targets

end ThmD

/-- **Theorem 5.3(c)** (main.tex l.528). -/
theorem thmD_c : stmt_thmD_c := by
  intro F _ _
  exact ⟨fun H _ _ _ => ThmD.not_embeds_of_uniform_bound (ThmD.hilbert_bound H),
    fun p _ hp Ω _ ν => ThmD.not_embeds_of_uniform_bound (ThmD.lp_bound p hp ν)⟩

end PaperIII
