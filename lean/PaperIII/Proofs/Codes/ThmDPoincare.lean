import PaperIII.Proofs.Codes.Bilinear
/-!
# Poincaré inequalities for Theorem 5.3(c)

For a finite abelian Cayley graph `Cay(A, s)` with a real Poincaré constant `c`
(`∀ g : A → ℝ, P₂(g) ≤ c E₂(g)`):

* `pair_le_of_gammaArc`: the inequality holds at the value `γ_H` itself (the infimum is attained);
* `hilbert_poincare`: the same inequality for maps into a real inner product space (orthonormal
  coordinates of the span of the values);
* `poincare_one`: `𝔼|g(u) − g(v)| ≤ c 𝔼_arc|dg|` (layer cake: indicators satisfy `|·| = |·|²`);
* `poincare_p`: for real `p ≥ 1`, `𝔼|f(u) − f(v)|^p ≤ 2^{p+1}(4cp)^p 𝔼_arc|df|^p`
  (median, `g = ((f − m)⁺)^p`, mean value bound and Hölder; Matoušek's extrapolation).
-/

namespace PaperIII

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace ThmD

/-! ### Averages -/

lemma avg_sum {α ι : Type*} [Fintype α] (s : Finset ι) (h : ι → α → ℝ) :
    avg (fun x => ∑ i ∈ s, h i x) = ∑ i ∈ s, avg (h i) := by
  simp only [Fourier.avg_eq_sum]
  rw [Finset.sum_comm, Finset.sum_div]

lemma avg_mono {α : Type*} [Fintype α] {g h : α → ℝ} (hgh : ∀ x, g x ≤ h x) : avg g ≤ avg h := by
  simp only [Fourier.avg_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hgh x) (Nat.cast_nonneg _)

lemma avg_add {α : Type*} [Fintype α] (g h : α → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp only [Fourier.avg_eq_sum, Finset.sum_add_distrib, add_div]

lemma avg_const_mul {α : Type*} [Fintype α] (c : ℝ) (h : α → ℝ) :
    avg (fun x => c * h x) = c * avg h := by
  simp only [Fourier.avg_eq_sum, ← Finset.mul_sum, mul_div_assoc]

/-! ### The infimum defining `γ` is attained -/

lemma pair_le_of_gammaArc {V ι X : Type*} (arc : ι → V × V) (d : X → X → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hγ : gammaArc arc d = ENNReal.ofReal c) (f : V → X) :
    pairEnergy d f ≤ c * arcEnergy arc d f := by
  by_contra hlt
  push Not at hlt
  have hE0 := Fourier.arcEnergy_nonneg arc d f
  have hP0 := Fourier.pairEnergy_nonneg d f
  have hne : gammaArc arc d ≠ ⊤ := by rw [hγ]; exact ENNReal.ofReal_ne_top
  rcases hE0.lt_or_eq with hEpos | hE
  · have hlt' : gammaArc arc d < ENNReal.ofReal (pairEnergy d f / arcEnergy arc d f) := by
      rw [hγ, ENNReal.ofReal_lt_ofReal_iff (div_pos (by nlinarith) hEpos), lt_div_iff₀ hEpos]
      linarith
    obtain ⟨γ, hγS, hγlt⟩ := sInf_lt_iff.1 hlt'
    have h1 : ENNReal.ofReal (pairEnergy d f) ≤ γ * ENNReal.ofReal (arcEnergy arc d f) := hγS f
    have h2 : ENNReal.ofReal (arcEnergy arc d f) * γ <
        ENNReal.ofReal (arcEnergy arc d f) *
          ENNReal.ofReal (pairEnergy d f / arcEnergy arc d f) :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hEpos).ne' ENNReal.ofReal_ne_top hγlt
    rw [← ENNReal.ofReal_mul hE0, mul_div_cancel₀ _ hEpos.ne', mul_comm] at h2
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  · rw [← hE, mul_zero] at hlt
    obtain ⟨γ, hγS, -⟩ := sInf_lt_iff.1 (lt_top_iff_ne_top.2 hne)
    have h1 : ENNReal.ofReal (pairEnergy d f) ≤ γ * ENNReal.ofReal (arcEnergy arc d f) := hγS f
    rw [← hE, ENNReal.ofReal_zero, mul_zero] at h1
    exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 hlt))

/-! ### Hilbert-space valued maps -/

section Hilbert

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I] (s : I → A) {c : ℝ}

lemma pairEnergy_real (g : A → ℝ) :
    pairEnergy realDist g = avg (fun uv : A × A => (g uv.1 - g uv.2) ^ 2) := by
  simp only [pairEnergy, realDist, sq_abs]

lemma arcEnergy_real (g : A → ℝ) :
    arcEnergy (cayArcAdd s) realDist g =
      avg (fun e : A × I => (g e.1 - g (e.1 + s e.2)) ^ 2) := by
  simp only [arcEnergy, cayArcAdd, realDist, sq_abs]

/-- **Poincaré inequality for maps into an inner product space.** -/
theorem hilbert_poincare
    (hc : ∀ g : A → ℝ, pairEnergy realDist g ≤ c * arcEnergy (cayArcAdd s) realDist g)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : A → H) :
    avg (fun uv : A × A => ‖f uv.1 - f uv.2‖ ^ 2) ≤
      c * avg (fun e : A × I => ‖f e.1 - f (e.1 + s e.2)‖ ^ 2) := by
  classical
  set W := Submodule.span ℝ (Set.range f) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let b := stdOrthonormalBasis ℝ W
  let fW : A → W := fun u => ⟨f u, Submodule.subset_span ⟨u, rfl⟩⟩
  let g : Fin (Module.finrank ℝ W) → A → ℝ := fun i u => (b.repr (fW u)).ofLp i
  have key : ∀ u v : A, ‖f u - f v‖ ^ 2 = ∑ i, (g i u - g i v) ^ 2 := by
    intro u v
    have h1 : ‖f u - f v‖ = ‖fW u - fW v‖ := by
      rw [Submodule.coe_norm, Submodule.coe_sub]
    rw [h1, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, Real.norm_eq_abs, sq_abs]
    rfl
  simp_rw [key]
  rw [avg_sum, avg_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hc (g i)
  rwa [pairEnergy_real, arcEnergy_real] at this

end Hilbert

/-! ### Exponent `1`: the layer-cake argument -/

/-- `1[t < x]`. -/
noncomputable def ind (t x : ℝ) : ℝ := if t < x then 1 else 0

lemma abs_ind_sub (t a b : ℝ) :
    |ind t a - ind t b| = (Set.Ico (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) t := by
  unfold ind
  by_cases ha : t < a <;> by_cases hb : t < b
  · rw [if_pos ha, if_pos hb, sub_self, abs_zero,
      Set.indicator_of_notMem (fun h => absurd h.1 (not_le.2 (lt_min ha hb)))]
  · rw [if_pos ha, if_neg hb, sub_zero, abs_one, Set.indicator_of_mem
      (show t ∈ Set.Ico (min a b) (max a b) from
        ⟨min_le_of_right_le (not_lt.1 hb), lt_max_of_lt_left ha⟩)]
  · rw [if_neg ha, if_pos hb, zero_sub, abs_neg, abs_one, Set.indicator_of_mem
      (show t ∈ Set.Ico (min a b) (max a b) from
        ⟨min_le_of_left_le (not_lt.1 ha), lt_max_of_lt_right hb⟩)]
  · rw [if_neg ha, if_neg hb, sub_self, abs_zero,
      Set.indicator_of_notMem (fun h => absurd h.2 (not_lt.2 (max_le (not_lt.1 ha) (not_lt.1 hb))))]

lemma integrable_abs_ind_sub (a b : ℝ) : Integrable (fun t => |ind t a - ind t b|) := by
  simp_rw [abs_ind_sub]
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (by simp)

lemma integral_abs_ind_sub (a b : ℝ) : ∫ t, |ind t a - ind t b| = |a - b| := by
  simp_rw [abs_ind_sub]
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 (min_le_max)), max_sub_min_eq_abs']

lemma sq_ind_sub (t x y : ℝ) : (ind t x - ind t y) ^ 2 = |ind t x - ind t y| := by
  unfold ind
  split_ifs <;> norm_num

section Scalar

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I] (s : I → A) {c : ℝ}

/-- **Poincaré inequality with exponent `1`** (from exponent `2`, by the layer-cake formula). -/
theorem poincare_one
    (hc : ∀ g : A → ℝ, pairEnergy realDist g ≤ c * arcEnergy (cayArcAdd s) realDist g)
    (g : A → ℝ) :
    avg (fun uv : A × A => |g uv.1 - g uv.2|) ≤
      c * avg (fun e : A × I => |g e.1 - g (e.1 + s e.2)|) := by
  have hpt : ∀ t : ℝ, avg (fun uv : A × A => |ind t (g uv.1) - ind t (g uv.2)|) ≤
      c * avg (fun e : A × I => |ind t (g e.1) - ind t (g (e.1 + s e.2))|) := by
    intro t
    have := hc (fun x => ind t (g x))
    rw [pairEnergy_real, arcEnergy_real] at this
    simp_rw [sq_ind_sub] at this
    exact this
  have hL : avg (fun uv : A × A => |g uv.1 - g uv.2|) =
      ∫ t, avg (fun uv : A × A => |ind t (g uv.1) - ind t (g uv.2)|) := by
    simp only [Fourier.avg_eq_sum]
    rw [integral_div, integral_finsetSum _ (fun uv _ => integrable_abs_ind_sub _ _)]
    congr 1
    exact Finset.sum_congr rfl fun uv _ => (integral_abs_ind_sub _ _).symm
  have hR : avg (fun e : A × I => |g e.1 - g (e.1 + s e.2)|) =
      ∫ t, avg (fun e : A × I => |ind t (g e.1) - ind t (g (e.1 + s e.2))|) := by
    simp only [Fourier.avg_eq_sum]
    rw [integral_div, integral_finsetSum _ (fun e _ => integrable_abs_ind_sub _ _)]
    congr 1
    exact Finset.sum_congr rfl fun e _ => (integral_abs_ind_sub _ _).symm
  have hiL : Integrable (fun t => avg (fun uv : A × A => |ind t (g uv.1) - ind t (g uv.2)|)) := by
    simp only [Fourier.avg_eq_sum]
    exact (integrable_finsetSum _ fun uv _ => integrable_abs_ind_sub _ _).div_const _
  have hiR : Integrable (fun t =>
      avg (fun e : A × I => |ind t (g e.1) - ind t (g (e.1 + s e.2))|)) := by
    simp only [Fourier.avg_eq_sum]
    exact (integrable_finsetSum _ fun e _ => integrable_abs_ind_sub _ _).div_const _
  rw [hL, hR, ← integral_const_mul]
  exact integral_mono hiL (hiR.const_mul c) hpt

end Scalar

/-! ### Exponent `p ≥ 1`: Matoušek's extrapolation -/

lemma exists_median {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ m₀ : ℝ, 2 * (Finset.univ.filter fun u => m₀ < f u).card ≤ Fintype.card α ∧
      2 * (Finset.univ.filter fun u => f u < m₀).card ≤ Fintype.card α := by
  classical
  set T := Finset.univ.image f with hT
  have hTne : T.Nonempty := Finset.univ_nonempty.image f
  set good := T.filter fun x => Fintype.card α ≤ 2 * (Finset.univ.filter fun u => f u ≤ x).card
    with hgood_def
  have hgood : good.Nonempty := by
    refine ⟨T.max' hTne, Finset.mem_filter.2 ⟨T.max'_mem hTne, ?_⟩⟩
    have : (Finset.univ.filter fun u => f u ≤ T.max' hTne) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact T.le_max' _ (Finset.mem_image_of_mem f (Finset.mem_univ u))
    rw [this, Finset.card_univ]; omega
  set m₀ := good.min' hgood with hm₀_def
  have hm₀ : m₀ ∈ good := good.min'_mem hgood
  refine ⟨m₀, ?_, ?_⟩
  · have h1 := (Finset.mem_filter.1 hm₀).2
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u => f u ≤ m₀)
    have h3 : (Finset.univ.filter fun u => m₀ < f u) =
        Finset.univ.filter fun u => ¬ f u ≤ m₀ := by
      ext u; simp
    rw [h3]; rw [Finset.card_univ] at h2; omega
  · by_cases hne : (Finset.univ.filter fun u => f u < m₀).Nonempty
    · set B := T.filter (· < m₀) with hB
      have hBne : B.Nonempty := by
        obtain ⟨u, hu⟩ := hne
        exact ⟨f u, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f (Finset.mem_univ u),
          (Finset.mem_filter.1 hu).2⟩⟩
      set x := B.max' hBne with hx_def
      have hxB := Finset.mem_filter.1 (B.max'_mem hBne)
      have hxlt : x < m₀ := hxB.2
      have hxnot : ¬ (Fintype.card α ≤ 2 * (Finset.univ.filter fun u => f u ≤ x).card) := by
        intro h
        have : m₀ ≤ x := good.min'_le x (Finset.mem_filter.2 ⟨hxB.1, h⟩)
        linarith
      have heq : (Finset.univ.filter fun u => f u < m₀) = Finset.univ.filter fun u => f u ≤ x := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hu
          exact B.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hu⟩)
        · intro hu; linarith
      rw [heq]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]; omega

/-- `|x^p − y^p| ≤ p |x − y| (x^{p−1} + y^{p−1})` for `x, y ≥ 0`, `p ≥ 1`. -/
lemma rpow_sub_rpow_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    |x ^ p - y ^ p| ≤ p * |x - y| * (x ^ (p - 1) + y ^ (p - 1)) := by
  wlog hxy : y ≤ x generalizing x y
  · have := this hy hx (le_of_not_ge hxy)
    rw [abs_sub_comm, abs_sub_comm y x, add_comm] at this
    exact this
  have key : x ^ p - y ^ p ≤ p * x ^ (p - 1) * (x - y) := by
    rcases hx.lt_or_eq with hx0 | hx0
    · have hb := one_add_mul_self_le_rpow_one_add (s := y / x - 1)
        (by have : 0 ≤ y / x := div_nonneg hy hx0.le; linarith) hp
      rw [add_sub_cancel, Real.div_rpow hy hx0.le] at hb
      have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
      have h1 : x ^ p * (1 + p * (y / x - 1)) ≤ y ^ p := by
        have := mul_le_mul_of_nonneg_left hb hxp.le
        rwa [mul_div_cancel₀ _ hxp.ne'] at this
      have h2 : x ^ (p - 1) = x ^ p / x := Real.rpow_sub_one hx0.ne' p
      rw [h2]
      have h3 : x ^ p * (1 + p * (y / x - 1)) = x ^ p + p * (x ^ p / x) * (y - x) := by
        field_simp
      linarith
    · subst hx0
      have : y = 0 := le_antisymm hxy hy
      subst this
      simp
  have hnn : 0 ≤ x ^ p - y ^ p := sub_nonneg.2 (Real.rpow_le_rpow hy hxy (by linarith))
  rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.2 hxy)]
  have h1 : 0 ≤ y ^ (p - 1) := Real.rpow_nonneg hy _
  have h2 : 0 ≤ p * (x - y) * y ^ (p - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 hxy)) h1
  nlinarith

/-- `(a + b)^p ≤ 2^{p−1}(a^p + b^p)` for `a, b ≥ 0`, `p ≥ 1`. -/
lemma add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp
  have h := NNReal.coe_le_coe.2 this
  push_cast at h
  exact h

/-- Hölder's inequality for averages. -/
lemma avg_mul_le_holder {β : Type*} [Fintype β] [Nonempty β] {a b : β → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {p q : ℝ} (hpq : p.HolderConjugate q) :
    avg (fun i => a i * b i) ≤ (avg fun i => a i ^ p) ^ (1 / p) * (avg fun i => b i ^ q) ^ (1 / q) := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (fun i _ => ha i) (fun i _ => hb i)
  simp only [Fourier.avg_eq_sum]
  have hn : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 Fintype.card_pos
  have hsa : 0 ≤ ∑ i, a i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have hsb : 0 ≤ ∑ i, b i ^ q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hb i) _
  rw [Real.div_rpow hsa hn.le, Real.div_rpow hsb hn.le, div_mul_div_comm]
  have hnn : (Fintype.card β : ℝ) ^ (1 / p) * (Fintype.card β : ℝ) ^ (1 / q) = Fintype.card β := by
    rw [← Real.rpow_add hn, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  rw [hnn]
  exact div_le_div_of_nonneg_right h hn.le

/-- From `X ≤ K D^{1/p} X^{1−1/p}` to `X ≤ K^p D`. -/
lemma absorb {X D K p : ℝ} (hX : 0 ≤ X) (hD : 0 ≤ D) (hK : 0 ≤ K) (hp : 1 ≤ p)
    (h : X ≤ K * D ^ (1 / p) * X ^ (1 - 1 / p)) : X ≤ K ^ p * D := by
  rcases hX.lt_or_eq with hX0 | hX0
  · have h1 : X ^ (1 / p) * X ^ (1 - 1 / p) = X := by
      rw [← Real.rpow_add hX0]; simp
    have hpos : 0 < X ^ (1 - 1 / p) := Real.rpow_pos_of_pos hX0 _
    have h2' : X ^ (1 / p) * X ^ (1 - 1 / p) ≤ K * D ^ (1 / p) * X ^ (1 - 1 / p) := by
      rw [h1]; exact h
    have h2 : X ^ (1 / p) ≤ K * D ^ (1 / p) := le_of_mul_le_mul_right h2' hpos
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hX _) h2 (by linarith : (0 : ℝ) ≤ p)
    have hp0 : p ≠ 0 := by linarith
    rw [one_div, Real.rpow_inv_rpow hX hp0, Real.mul_rpow hK (Real.rpow_nonneg hD _),
      Real.rpow_inv_rpow hD hp0] at h3
    exact h3
  · rw [← hX0]
    exact mul_nonneg (Real.rpow_nonneg hK _) hD

section Extrapolation

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I] (s : I → A) {c : ℝ}

lemma avg_arc_fst [Nonempty I] (h : A → ℝ) : avg (fun e : A × I => h e.1) = avg h := by
  simp only [Fourier.avg_eq_sum, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod]
  rw [← Finset.mul_sum]
  have : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  push_cast
  field_simp

lemma avg_arc_snd [Nonempty I] (h : A → ℝ) :
    avg (fun e : A × I => h (e.1 + s e.2)) = avg h := by
  have : ∀ i, ∑ a : A, h (a + s i) = ∑ a : A, h a := fun i =>
    Fintype.sum_equiv (Equiv.addRight (s i)) _ _ fun a => rfl
  simp only [Fourier.avg_eq_sum, Fintype.sum_prod_type_right, this, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
  have : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  push_cast
  field_simp

lemma avg_prod_fst {B : Type*} [Fintype B] [Nonempty B] (h : A → ℝ) :
    avg (fun uv : A × B => h uv.1) = avg h := by
  simp only [Fourier.avg_eq_sum, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod]
  rw [← Finset.mul_sum]
  have : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  push_cast
  field_simp

lemma avg_prod_snd {B : Type*} [Fintype B] [Nonempty A] (h : B → ℝ) :
    avg (fun uv : A × B => h uv.2) = avg h := by
  simp only [Fourier.avg_eq_sum, Fintype.sum_prod_type_right, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod]
  rw [← Finset.mul_sum]
  have : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  push_cast
  field_simp

/-- One side of the extrapolation. -/
theorem side_bound [Nonempty A] [Nonempty I]
    (hc1 : ∀ g : A → ℝ, avg (fun uv : A × A => |g uv.1 - g uv.2|) ≤
      c * avg (fun e : A × I => |g e.1 - g (e.1 + s e.2)|))
    (hc0 : 0 ≤ c) {p : ℝ} (hp : 1 ≤ p) (f : A → ℝ) (m₀ : ℝ)
    (hm : 2 * (Finset.univ.filter fun u => m₀ < f u).card ≤ Fintype.card A) :
    avg (fun u => (max (f u - m₀) 0) ^ p) ≤
      (4 * c * p) ^ p * avg (fun e : A × I => |f e.1 - f (e.1 + s e.2)| ^ p) := by
  classical
  set φ : A → ℝ := fun u => max (f u - m₀) 0 with hφ
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => le_max_right _ _
  set g : A → ℝ := fun u => φ u ^ p with hg
  have hg0 : ∀ u, 0 ≤ g u := fun u => Real.rpow_nonneg (hφ0 u) _
  set X := avg g with hX
  set D := avg (fun e : A × I => |f e.1 - f (e.1 + s e.2)| ^ p) with hD
  have hX0 : 0 ≤ X := Fourier.avg_nonneg hg0
  have hD0 : 0 ≤ D := Fourier.avg_nonneg fun e => Real.rpow_nonneg (abs_nonneg _) _
  -- `g` vanishes on at least half of `A`
  set Z := Finset.univ.filter fun u => g u = 0 with hZ
  have hZcard : (Fintype.card A : ℝ) ≤ 2 * Z.card := by
    have hsub : (Finset.univ.filter fun u => ¬ m₀ < f u) ⊆ Z := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
      simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and, hg, hφ]
      rw [max_eq_right (by linarith), Real.zero_rpow (by linarith)]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u => m₀ < f u)
    rw [Finset.card_univ] at h2
    have : Fintype.card A ≤ 2 * Z.card := by omega
    exact_mod_cast this
  -- `X ≤ 2 𝔼|g(u) − g(v)|`
  have hstep1 : X ≤ 2 * avg (fun uv : A × A => |g uv.1 - g uv.2|) := by
    have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
    have hsum : (Z.card : ℝ) * ∑ u, g u ≤ ∑ uv : A × A, |g uv.1 - g uv.2| := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      calc (Z.card : ℝ) * g u = ∑ v ∈ Z, |g u - g v| := by
            rw [Finset.sum_congr rfl (fun v hv => by
              rw [(Finset.mem_filter.1 hv).2, sub_zero, abs_of_nonneg (hg0 u)]),
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v, |g u - g v| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun v _ _ => abs_nonneg _
    simp only [hX, Fourier.avg_eq_sum, Fintype.card_prod]
    push_cast
    have hsg : 0 ≤ ∑ u, g u := Finset.sum_nonneg fun u _ => hg0 u
    have hS : (Fintype.card A : ℝ) * ∑ u, g u ≤ 2 * ∑ uv : A × A, |g uv.1 - g uv.2| := by
      nlinarith
    rw [div_le_iff₀ hn]
    have : 2 * ((∑ uv : A × A, |g uv.1 - g uv.2|) /
        ((Fintype.card A : ℝ) * (Fintype.card A : ℝ))) * (Fintype.card A : ℝ) =
        2 * (∑ uv : A × A, |g uv.1 - g uv.2|) / (Fintype.card A : ℝ) := by
      field_simp
    rw [this, le_div_iff₀ hn]
    linarith
  -- `𝔼|g(u) − g(v)| ≤ c 𝔼_arc|g(a) − g(b)|`
  have hstep2 := hc1 g
  -- the mean value bound on arcs
  have hstep3 : avg (fun e : A × I => |g e.1 - g (e.1 + s e.2)|) ≤
      p * (avg (fun e : A × I => |f e.1 - f (e.1 + s e.2)| * φ e.1 ^ (p - 1)) +
        avg (fun e : A × I => |f e.1 - f (e.1 + s e.2)| * φ (e.1 + s e.2) ^ (p - 1))) := by
    rw [← avg_add, ← avg_const_mul]
    refine avg_mono fun e => ?_
    have h1 := rpow_sub_rpow_le (hφ0 e.1) (hφ0 (e.1 + s e.2)) hp
    have h2 : |φ e.1 - φ (e.1 + s e.2)| ≤ |f e.1 - f (e.1 + s e.2)| := by
      have := abs_max_sub_max_le_abs (f e.1 - m₀) (f (e.1 + s e.2) - m₀) 0
      simpa [hφ] using this
    have h3 : 0 ≤ φ e.1 ^ (p - 1) + φ (e.1 + s e.2) ^ (p - 1) :=
      add_nonneg (Real.rpow_nonneg (hφ0 _) _) (Real.rpow_nonneg (hφ0 _) _)
    calc |g e.1 - g (e.1 + s e.2)| ≤ p * |φ e.1 - φ (e.1 + s e.2)| *
          (φ e.1 ^ (p - 1) + φ (e.1 + s e.2) ^ (p - 1)) := h1
      _ ≤ p * |f e.1 - f (e.1 + s e.2)| * (φ e.1 ^ (p - 1) + φ (e.1 + s e.2) ^ (p - 1)) := by
          gcongr
      _ = p * (|f e.1 - f (e.1 + s e.2)| * φ e.1 ^ (p - 1) +
          |f e.1 - f (e.1 + s e.2)| * φ (e.1 + s e.2) ^ (p - 1)) := by ring
  -- Hölder
  have hHolder : ∀ ψ : A × I → A, (avg (fun e : A × I => φ (ψ e) ^ p) = X) →
      avg (fun e : A × I => |f e.1 - f (e.1 + s e.2)| * φ (ψ e) ^ (p - 1)) ≤
        D ^ (1 / p) * X ^ (1 - 1 / p) := by
    intro ψ hψ
    rcases hp.lt_or_eq with hp1 | hp1
    · have hpq := Real.HolderConjugate.conjExponent hp1
      have h := avg_mul_le_holder (a := fun e : A × I => |f e.1 - f (e.1 + s e.2)|)
        (b := fun e : A × I => φ (ψ e) ^ (p - 1)) (fun e => abs_nonneg _)
        (fun e => Real.rpow_nonneg (hφ0 _) _) hpq
      have hq : (p - 1) * p.conjExponent = p := by
        rw [Real.conjExponent]; field_simp
      have hb : (fun e : A × I => (φ (ψ e) ^ (p - 1)) ^ p.conjExponent) =
          fun e => φ (ψ e) ^ p := by
        funext e; rw [← Real.rpow_mul (hφ0 _), hq]
      have h1q : 1 / p.conjExponent = 1 - 1 / p := by
        have := hpq.inv_add_inv_eq_one
        rw [one_div, one_div]; linarith
      rw [hb, hψ, h1q] at h
      exact h
    · subst hp1
      simp only [sub_self, Real.rpow_zero, mul_one, div_one, Real.rpow_one]
      rw [hD]
      simp only [Real.rpow_one]
      exact le_rfl
  have hH1 := hHolder (fun e => e.1) (avg_arc_fst (I := I) g)
  have hH2 := hHolder (fun e => e.1 + s e.2) (avg_arc_snd (I := I) s g)
  -- combine
  have hcomb : X ≤ 4 * c * p * D ^ (1 / p) * X ^ (1 - 1 / p) := by
    have hp0 : 0 ≤ p := by linarith
    calc X ≤ 2 * avg (fun uv : A × A => |g uv.1 - g uv.2|) := hstep1
      _ ≤ 2 * (c * avg (fun e : A × I => |g e.1 - g (e.1 + s e.2)|)) := by linarith [hstep2]
      _ ≤ 2 * (c * (p * (D ^ (1 / p) * X ^ (1 - 1 / p) + D ^ (1 / p) * X ^ (1 - 1 / p)))) := by
          gcongr
          exact hstep3.trans (by gcongr)
      _ = 4 * c * p * D ^ (1 / p) * X ^ (1 - 1 / p) := by ring
  exact absorb hX0 hD0 (by positivity) hp hcomb

/-- **Poincaré inequality with exponent `p ≥ 1`** (Matoušek's extrapolation). -/
theorem poincare_p [Nonempty A] [Nonempty I]
    (hc : ∀ g : A → ℝ, pairEnergy realDist g ≤ c * arcEnergy (cayArcAdd s) realDist g)
    (hc0 : 0 ≤ c) {p : ℝ} (hp : 1 ≤ p) (f : A → ℝ) :
    avg (fun uv : A × A => |f uv.1 - f uv.2| ^ p) ≤
      2 ^ (p + 1) * (4 * c * p) ^ p * avg (fun e : A × I => |f e.1 - f (e.1 + s e.2)| ^ p) := by
  have hc1 := poincare_one s hc
  obtain ⟨m₀, h1, h2⟩ := exists_median f
  have hplus := side_bound s hc1 hc0 hp f m₀ h1
  have hminus := side_bound s hc1 hc0 hp (fun u => -f u) (-m₀) (by
    have : (Finset.univ.filter fun u => -m₀ < -f u) = Finset.univ.filter fun u => f u < m₀ := by
      ext u; simp
    rw [this]; exact h2)
  have hD : avg (fun e : A × I => |-f e.1 - -f (e.1 + s e.2)| ^ p) =
      avg (fun e : A × I => |f e.1 - f (e.1 + s e.2)| ^ p) := by
    congr 1; funext e; rw [show -f e.1 - -f (e.1 + s e.2) = -(f e.1 - f (e.1 + s e.2)) by ring,
      abs_neg]
  rw [hD] at hminus
  -- `|f u − m₀|^p = ((f u − m₀)⁺)^p + ((m₀ − f u)⁺)^p`
  have hsplit : ∀ u, |f u - m₀| ^ p =
      (max (f u - m₀) 0) ^ p + (max (-f u - -m₀) 0) ^ p := by
    intro u
    have hp0 : p ≠ 0 := by linarith
    rcases le_total m₀ (f u) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
        Real.zero_rpow hp0, add_zero]
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
        Real.zero_rpow hp0, zero_add]
      congr 1; ring
  -- the triangle inequality and convexity
  have hpt : ∀ uv : A × A, |f uv.1 - f uv.2| ^ p ≤
      2 ^ (p - 1) * (|f uv.1 - m₀| ^ p + |f uv.2 - m₀| ^ p) := by
    intro uv
    have htri : |f uv.1 - f uv.2| ≤ |f uv.1 - m₀| + |f uv.2 - m₀| := by
      have := abs_sub_le (f uv.1) m₀ (f uv.2)
      rwa [abs_sub_comm m₀] at this
    exact (Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)).trans
      (add_rpow_le (abs_nonneg _) (abs_nonneg _) hp)
  have hstep := avg_mono hpt
  rw [avg_const_mul, avg_add, avg_prod_fst (h := fun u => |f u - m₀| ^ p),
    avg_prod_snd (h := fun u => |f u - m₀| ^ p)] at hstep
  have hsum : avg (fun u => |f u - m₀| ^ p) =
      avg (fun u => (max (f u - m₀) 0) ^ p) + avg (fun u => (max (-f u - -m₀) 0) ^ p) := by
    rw [← avg_add]; congr 1; funext u; exact hsplit u
  rw [hsum] at hstep
  have h2p : (2 : ℝ) ^ (p + 1) = 2 ^ (p - 1) * 4 := by
    rw [show p + 1 = (p - 1) + 2 by ring, Real.rpow_add (by norm_num)]
    norm_num
  rw [h2p]
  have hpow : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  nlinarith

end Extrapolation

end ThmD

end PaperIII
