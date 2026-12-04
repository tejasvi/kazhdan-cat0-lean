import PaperIII.Statements.Sec6b
/-!
# Proposition 6.12 (pinching a radial map, main.tex l.906–913)

With `φ(u) = Φ(1,u)`, `a ≤ |φ(u)| ≤ b`, `h(u) = φ(u)/|φ(u)|` and `ε = a/2b`, the map
`ι(t,u) = t (ε h(u), √(1−ε²))` satisfies `|ι(t,u) − ι(s,u')|² = (t−s)² + ts ε²|h(u) − h(u')|²`,
while `d((t,u),(s,u'))² = (t−s)² + ts C²` with `C = d((1,u),(1,u'))`, and
`ε C ≤ |h(u) − h(u')| ≤ C/ε`.
-/

namespace PaperIII

open scoped RealInnerProductSpace

namespace Flg

variable {Y : Type*} [PseudoMetricSpace Y]

/-- `d((t,u),(s,v))² = (t−s)² + ts·(2 − 2cos θ)`. -/
theorem coneDist_sq (p q : NNReal × Y) :
    coneDist p q ^ 2 = ((p.1 : ℝ) - q.1) ^ 2 +
      (p.1 : ℝ) * q.1 * (2 - 2 * Real.cos (min (dist p.2 q.2) Real.pi)) := by
  unfold coneDist
  rw [Real.sq_sqrt]
  · ring
  · have h1 := Real.cos_le_one (min (dist p.2 q.2) Real.pi)
    have h2 : (0 : ℝ) ≤ (p.1 : ℝ) * q.1 := mul_nonneg p.1.coe_nonneg q.1.coe_nonneg
    nlinarith [sq_nonneg ((p.1 : ℝ) - q.1)]

theorem coneDist_nonneg (p q : NNReal × Y) : 0 ≤ coneDist p q := Real.sqrt_nonneg _

/-- The chordal distance squared `C² = 2 − 2cos θ`. -/
theorem coneDist_one_sq (u v : Y) :
    coneDist ((1 : NNReal), u) ((1 : NNReal), v) ^ 2 =
      2 - 2 * Real.cos (min (dist u v) Real.pi) := by
  rw [coneDist_sq]
  simp

theorem coneDist_sq' (t s : NNReal) (u v : Y) :
    coneDist (t, u) (s, v) ^ 2 =
      ((t : ℝ) - s) ^ 2 + (t : ℝ) * s * coneDist ((1 : NNReal), u) ((1 : NNReal), v) ^ 2 := by
  rw [coneDist_one_sq, coneDist_sq]

/-- `d((1,u),(σ,v)) ≥ d((1,u),(1,v))/2` for every `σ ≥ 0`. -/
theorem coneDist_one_ge (σ : NNReal) (u v : Y) :
    coneDist ((1 : NNReal), u) ((1 : NNReal), v) / 2 ≤ coneDist ((1 : NNReal), u) (σ, v) := by
  have hC := coneDist_one_sq u v
  have hD := coneDist_sq ((1 : NNReal), u) (σ, v)
  simp only [NNReal.coe_one, one_mul] at hD
  set κ := Real.cos (min (dist u v) Real.pi)
  have hκ1 : κ ≤ 1 := Real.cos_le_one _
  have hκ2 : -1 ≤ κ := Real.neg_one_le_cos _
  have hσ : (0 : ℝ) ≤ σ := σ.coe_nonneg
  have key : (coneDist ((1 : NNReal), u) ((1 : NNReal), v) / 2) ^ 2 ≤
      coneDist ((1 : NNReal), u) (σ, v) ^ 2 := by
    rw [div_pow, hC, hD]
    by_cases hκ : -1 / 2 ≤ κ
    · nlinarith [sq_nonneg ((σ : ℝ) - κ)]
    · push Not at hκ
      nlinarith
  exact (pow_le_pow_iff_left₀ (div_nonneg (coneDist_nonneg _ _) zero_le_two)
    (coneDist_nonneg _ _) two_ne_zero).mp key

end Flg

/-- **Proposition 6.12** (main.tex l.906–908). -/
theorem prop_pinch : stmt_prop_pinch := by
  intro Y _ H _ _ _ Φ a b ha hhom hbd
  let φ : Y → H := fun u => Φ (1, u)
  have hΦ : ∀ (t : NNReal) (u : Y), Φ (t, u) = (t : ℝ) • φ u := by
    intro t u
    have h := hhom t (1, u)
    simp only [mul_one] at h
    exact h
  have hn : ∀ u, a ≤ ‖φ u‖ ∧ ‖φ u‖ ≤ b := by
    intro u
    have h := hbd ((1 : NNReal), u) ((0 : NNReal), u)
    have hc : coneDist ((1 : NNReal), u) ((0 : NNReal), u) = 1 := by
      have := Flg.coneDist_sq' (1 : NNReal) 0 u u
      simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, one_pow, mul_zero, zero_mul,
        add_zero] at this
      have h0 := Flg.coneDist_nonneg ((1 : NNReal), u) ((0 : NNReal), u)
      nlinarith
    rw [hc, hΦ 0 u, NNReal.coe_zero, zero_smul, sub_zero, mul_one, mul_one] at h
    exact h
  set ε : ℝ := a / (2 * b) with hε
  let hh : Y → H := fun u => (‖φ u‖)⁻¹ • φ u
  let C : Y → Y → ℝ := fun u v => coneDist ((1 : NNReal), u) ((1 : NNReal), v)
  let ι : NNReal × Y → WithLp 2 (H × ℝ) := fun v =>
    WithLp.toLp 2 (((v.1 : ℝ) * ε) • hh v.2, (v.1 : ℝ) * Real.sqrt (1 - ε ^ 2))
  -- constants
  have hεb : ∀ u : Y, 0 ≤ ε ∧ ε ≤ 1 / 2 := by
    intro u
    obtain ⟨h1, h2⟩ := hn u
    rcases eq_or_lt_of_le (le_trans ha (le_trans h1 h2)) with hb | hb
    · rw [hε, ← hb, mul_zero, div_zero]
      norm_num
    · refine ⟨div_nonneg ha (by linarith), ?_⟩
      rw [div_le_iff₀ (by linarith)]
      linarith
  have hsq : ∀ u : Y, Real.sqrt (1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := by
    intro u
    obtain ⟨h1, h2⟩ := hεb u
    rw [Real.sq_sqrt]
    nlinarith
  have hεh : ∀ u : Y, ε ^ 2 * ‖hh u‖ ^ 2 = ε ^ 2 := by
    intro u
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [hε, ← h0, zero_div]
      ring
    · have hpos : 0 < ‖φ u‖ := lt_of_lt_of_le h0 (hn u).1
      have : ‖hh u‖ = 1 := by
        simp only [hh, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hpos.ne'
      rw [this]
      ring
  -- the key two-sided bound `ε² C ≤ ε |h u − h v| ≤ C`
  have hD : ∀ u v : Y, ε ^ 2 * C u v ≤ ε * ‖hh u - hh v‖ ∧ ε * ‖hh u - hh v‖ ≤ C u v := by
    intro u v
    have hC0 : 0 ≤ C u v := Flg.coneDist_nonneg _ _
    rcases eq_or_lt_of_le ha with h0 | h0
    · have : ε = 0 := by rw [hε, ← h0, zero_div]
      rw [this]
      simp [hC0]
    · obtain ⟨hu1, hu2⟩ := hn u
      obtain ⟨hv1, hv2⟩ := hn v
      have hpu : 0 < ‖φ u‖ := lt_of_lt_of_le h0 hu1
      have hpv : 0 < ‖φ v‖ := lt_of_lt_of_le h0 hv1
      have hb : 0 < b := lt_of_lt_of_le hpu hu2
      set σ : ℝ := ‖φ u‖ / ‖φ v‖ with hσ
      have hσ0 : 0 ≤ σ := div_nonneg (norm_nonneg _) (norm_nonneg _)
      -- `E = ‖φ u − σ φ v‖ = ‖φ u‖ ‖h u − h v‖`
      have hE : ‖φ u - σ • φ v‖ = ‖φ u‖ * ‖hh u - hh v‖ := by
        have e : φ u - σ • φ v = ‖φ u‖ • (hh u - hh v) := by
          simp only [hh, smul_sub, smul_smul, hσ, div_eq_mul_inv]
          rw [mul_inv_cancel₀ hpu.ne', one_smul]
        rw [e, norm_smul, norm_norm]
      -- upper bound `E ≤ 2 b C`
      have hEup : ‖φ u - σ • φ v‖ ≤ 2 * b * C u v := by
        have h1 : φ u - σ • φ v = (φ u - φ v) + (1 - σ) • φ v := by
          rw [sub_smul, one_smul]
          abel
        have h2 : ‖(1 - σ) • φ v‖ = |‖φ v‖ - ‖φ u‖| := by
          rw [norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg (φ v)), ← abs_mul,
            abs_of_nonneg (norm_nonneg (φ v))]
          congr 1
          rw [hσ]
          field_simp
        have h3 : |‖φ v‖ - ‖φ u‖| ≤ ‖φ u - φ v‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le _ _
        have h4 : ‖φ u - φ v‖ ≤ b * C u v := (hbd ((1 : NNReal), u) ((1 : NNReal), v)).2
        calc ‖φ u - σ • φ v‖ ≤ ‖φ u - φ v‖ + ‖(1 - σ) • φ v‖ := by
              rw [h1]
              exact norm_add_le _ _
          _ ≤ 2 * b * C u v := by
              rw [h2]
              linarith
      -- lower bound `E ≥ a C / 2`
      have hElow : a * (C u v / 2) ≤ ‖φ u - σ • φ v‖ := by
        let σ' : NNReal := ⟨σ, hσ0⟩
        have h1 : Φ (σ', v) = σ • φ v := hΦ σ' v
        have h2 : a * coneDist ((1 : NNReal), u) (σ', v) ≤ ‖Φ ((1 : NNReal), u) - Φ (σ', v)‖ :=
          (hbd _ _).1
        rw [h1] at h2
        have h3 := Flg.coneDist_one_ge σ' u v
        calc a * (C u v / 2) ≤ a * coneDist ((1 : NNReal), u) (σ', v) :=
              mul_le_mul_of_nonneg_left h3 ha
          _ ≤ ‖φ u - σ • φ v‖ := h2
      rw [hE] at hEup hElow
      have hε0 : 0 < ε := div_pos h0 (by linarith)
      constructor
      · -- `ε² C ≤ ε ‖h u − h v‖`, i.e. `ε C ≤ ‖h u − h v‖`
        have hk : a * (C u v / 2) ≤ b * ‖hh u - hh v‖ := by
          have := mul_le_mul_of_nonneg_right hu2 (norm_nonneg (hh u - hh v))
          linarith
        have hk' : ε * C u v ≤ ‖hh u - hh v‖ := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          linarith
        nlinarith
      · -- `ε ‖h u − h v‖ ≤ C`
        have hk : a * ‖hh u - hh v‖ ≤ 2 * b * C u v := by
          have := mul_le_mul_of_nonneg_right hu1 (norm_nonneg (hh u - hh v))
          linarith
        rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        linarith
  -- the norm identity
  have hdiff : ∀ v w : NNReal × Y, ‖ι v - ι w‖ ^ 2 =
      ((v.1 : ℝ) - w.1) ^ 2 + (v.1 : ℝ) * w.1 * (ε * ‖hh v.2 - hh w.2‖) ^ 2 := by
    intro v w
    have e : ι v - ι w = WithLp.toLp 2 (((v.1 : ℝ) * ε) • hh v.2 - ((w.1 : ℝ) * ε) • hh w.2,
        ((v.1 : ℝ) - w.1) * Real.sqrt (1 - ε ^ 2)) := by
      simp only [ι, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_mul]
    rw [e, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    dsimp only
    have h1 : ‖((v.1 : ℝ) * ε) • hh v.2 - ((w.1 : ℝ) * ε) • hh w.2‖ ^ 2 =
        ((v.1 : ℝ) * ε) ^ 2 * ‖hh v.2‖ ^ 2 -
          2 * ((v.1 : ℝ) * ε) * ((w.1 : ℝ) * ε) * ⟪hh v.2, hh w.2⟫ +
          ((w.1 : ℝ) * ε) ^ 2 * ‖hh w.2‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul ((v.1 : ℝ) * ε) (hh v.2), norm_smul ((w.1 : ℝ) * ε) (hh w.2),
        real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs]
      ring
    have h2 : ‖hh v.2 - hh w.2‖ ^ 2 = ‖hh v.2‖ ^ 2 - 2 * ⟪hh v.2, hh w.2⟫ + ‖hh w.2‖ ^ 2 :=
      norm_sub_sq_real _ _
    have h3 : ‖((v.1 : ℝ) - w.1) * Real.sqrt (1 - ε ^ 2)‖ ^ 2 =
        ((v.1 : ℝ) - w.1) ^ 2 * (1 - ε ^ 2) := by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, hsq v.2]
    rw [h1, h3, mul_pow ε, h2]
    have hA := hεh v.2
    have hB := hεh w.2
    linear_combination ((v.1 : ℝ) ^ 2 - v.1 * w.1) * hA + ((w.1 : ℝ) ^ 2 - v.1 * w.1) * hB
  refine ⟨ι, fun v => ?_, fun v w => ?_, fun v w => ?_⟩
  · -- `|ι v| = |v|`
    have h2 : ‖ι v‖ ^ 2 = (v.1 : ℝ) ^ 2 := by
      have e : ι v - ι ((0 : NNReal), v.2) = ι v := by
        simp [ι]
      have := hdiff v ((0 : NNReal), v.2)
      rw [e] at this
      rw [this]
      simp
    exact (pow_left_inj₀ (norm_nonneg _) v.1.coe_nonneg two_ne_zero).mp h2
  · -- `Lip(ι) ≤ 1`
    obtain ⟨-, hD2⟩ := hD v.2 w.2
    have hDn : 0 ≤ ε * ‖hh v.2 - hh w.2‖ := mul_nonneg (hεb v.2).1 (norm_nonneg _)
    have hts : (0 : ℝ) ≤ (v.1 : ℝ) * w.1 := mul_nonneg v.1.coe_nonneg w.1.coe_nonneg
    have key : ‖ι v - ι w‖ ^ 2 ≤ coneDist v w ^ 2 := by
      rw [hdiff, show coneDist v w = coneDist (v.1, v.2) (w.1, w.2) from rfl, Flg.coneDist_sq']
      have : (ε * ‖hh v.2 - hh w.2‖) ^ 2 ≤ C v.2 w.2 ^ 2 :=
        pow_le_pow_left₀ hDn hD2 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Flg.coneDist_nonneg _ _) two_ne_zero).mp key
  · -- `|ι v − ι w| ≥ ε² d(v,w)`
    obtain ⟨hD1, -⟩ := hD v.2 w.2
    obtain ⟨hε0, hε1⟩ := hεb v.2
    have hC0 : 0 ≤ C v.2 w.2 := Flg.coneDist_nonneg _ _
    have hts : (0 : ℝ) ≤ (v.1 : ℝ) * w.1 := mul_nonneg v.1.coe_nonneg w.1.coe_nonneg
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hε4 : (ε ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg ε) hε2
    have key : (ε ^ 2 * coneDist v w) ^ 2 ≤ ‖ι v - ι w‖ ^ 2 := by
      rw [hdiff, mul_pow, show coneDist v w = coneDist (v.1, v.2) (w.1, w.2) from rfl,
        Flg.coneDist_sq']
      have h1 : (ε ^ 2 * C v.2 w.2) ^ 2 ≤ (ε * ‖hh v.2 - hh w.2‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hC0) hD1 2
      have h2 : 0 ≤ ((v.1 : ℝ) - w.1) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ C v.2 w.2 ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hts h3, mul_le_mul_of_nonneg_left h1 hts]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (sq_nonneg _) (Flg.coneDist_nonneg _ _))
      (norm_nonneg _) two_ne_zero).mp key

end PaperIII
