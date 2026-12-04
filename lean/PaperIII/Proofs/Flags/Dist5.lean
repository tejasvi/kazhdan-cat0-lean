import PaperIII.Proofs.Flags.Dist4
/-!
# Theorem 6.14(i)

`c₂(𝒱(kⁿ)) ≤ 2cos(π/2n)√(n(n−1)/2) < √2 n`, by the map `√(n(n−1)/2) Φ`, and `D_rad(𝒱(kⁿ)) ≤ 2n`,
by the radial map `ι x = |x| ψ(x/|x|)` with `ψ(u) = (F(u)/√2, √(1 − |F(u)|²/2))`, `F = Φ/2`
(main.tex l.940). Written without normalising, `ι x = (Φx/(2√2), √(|x|² − ‖Φx‖²/8))`. Every
estimate is checked in a common apartment of the two points, where the cone identity
`r r' |x − y|² = r r' (r − r')² + |r' x − r y|²` (`r = |x|`, `r' = |y|`) reduces the radial
bounds to the bounds for `Φ` at the points `r' x` and `r y`.
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

/-! ### The real-variable core of the radial bound -/

/-- `w ↦ √(Q − w²/8)` is `8^{-1/2}`-Lipschitz on `w² ≤ 4Q`. -/
theorem sqrt_lip_aux {X Y u v Q : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hQ : 0 < Q) (hX2 : X ^ 2 = Q - u ^ 2 / 8) (hY2 : Y ^ 2 = Q - v ^ 2 / 8)
    (hu2 : u ^ 2 ≤ 4 * Q) (hv2 : v ^ 2 ≤ 4 * Q) : (X - Y) ^ 2 ≤ (u - v) ^ 2 / 8 := by
  have hXu : u ^ 2 ≤ 8 * X ^ 2 := by linarith
  have hYv : v ^ 2 ≤ 8 * Y ^ 2 := by linarith
  have h8 : u * v ≤ 8 * (X * Y) := by
    have h64 : (u * v) ^ 2 ≤ (8 * (X * Y)) ^ 2 := by
      have := mul_le_mul hXu hYv (sq_nonneg v) (by positivity)
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h64
  have hXp : 0 < X := by
    rcases eq_or_lt_of_le hX with h | h
    · rw [← h] at hX2
      nlinarith
    · exact h
  have hpos : 0 < (X + Y) ^ 2 := by positivity
  have e1 : (X - Y) ^ 2 * (X + Y) ^ 2 = (u - v) ^ 2 * (u + v) ^ 2 / 64 := by
    have : (X - Y) ^ 2 * (X + Y) ^ 2 = (X ^ 2 - Y ^ 2) ^ 2 := by ring
    rw [this, hX2, hY2]
    ring
  have e2 : (u + v) ^ 2 ≤ 8 * (X + Y) ^ 2 := by nlinarith
  have : (X - Y) ^ 2 * (X + Y) ^ 2 ≤ (u - v) ^ 2 / 8 * (X + Y) ^ 2 := by
    rw [e1]
    have := mul_le_mul_of_nonneg_left e2 (sq_nonneg (u - v))
    nlinarith
  exact le_of_mul_le_mul_right this hpos

/-- The radial bounds when neither point is the apex (`r r' > 0`), in real variables:
`s = √(r² − a²/8)`, `s' = √(r'² − a'²/8)`. -/
theorem radial_real_pos {N r r' a a' γ w s s' : ℝ} (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hRpos : 0 < r * r') (ha : 0 ≤ a) (ha' : 0 ≤ a') (har : a ≤ 2 * r) (har' : a' ≤ 2 * r')
    (hγ1 : γ ≤ a * a') (hs0 : 0 ≤ s) (hs0' : 0 ≤ s') (hss : s ^ 2 = r ^ 2 - a ^ 2 / 8)
    (hss' : s' ^ 2 = r' ^ 2 - a' ^ 2 / 8)
    (h1 : r' ^ 2 * a ^ 2 + r ^ 2 * a' ^ 2 - 2 * (r' * r) * γ ≤
      4 * (r' ^ 2 * r ^ 2 + r ^ 2 * r' ^ 2 - 2 * (r' * r) * w))
    (h2 : r' ^ 2 * r ^ 2 + r ^ 2 * r' ^ 2 - 2 * (r' * r) * w ≤
      N * (N - 1) / 2 * (r' ^ 2 * a ^ 2 + r ^ 2 * a' ^ 2 - 2 * (r' * r) * γ)) :
    r ^ 2 + r' ^ 2 - γ / 4 - 2 * (s * s') ≤ r ^ 2 + r' ^ 2 - 2 * w ∧
      r ^ 2 + r' ^ 2 - 2 * w ≤ 4 * N ^ 2 * (r ^ 2 + r' ^ 2 - γ / 4 - 2 * (s * s')) := by
  have hu2 : (r' * a) ^ 2 ≤ 4 * (r * r') ^ 2 :=
    calc (r' * a) ^ 2 ≤ (r' * (2 * r)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hr' ha) (mul_le_mul_of_nonneg_left har hr') 2
      _ = 4 * (r * r') ^ 2 := by ring
  have hv2 : (r * a') ^ 2 ≤ 4 * (r * r') ^ 2 :=
    calc (r * a') ^ 2 ≤ (r * (2 * r')) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hr ha') (mul_le_mul_of_nonneg_left har' hr) 2
      _ = 4 * (r * r') ^ 2 := by ring
  have hXY := sqrt_lip_aux (mul_nonneg hr' hs0) (mul_nonneg hr hs0') (mul_nonneg hr' ha)
    (mul_nonneg hr ha') (pow_pos hRpos 2) (by rw [mul_pow, hss]; ring)
    (by rw [mul_pow, hss']; ring) hu2 hv2
  have huv : (r' * a - r * a') ^ 2 ≤
      r' ^ 2 * a ^ 2 + r ^ 2 * a' ^ 2 - 2 * (r' * r) * γ := by
    have : (r' * r) * γ ≤ (r' * r) * (a * a') :=
      mul_le_mul_of_nonneg_left hγ1 (mul_nonneg hr' hr)
    linarith
  have hRI : (r * r') * (r ^ 2 + r' ^ 2 - γ / 4 - 2 * (s * s')) = (r * r') * (r - r') ^ 2 +
      (r' * s - r * s') ^ 2 + (r' ^ 2 * a ^ 2 + r ^ 2 * a' ^ 2 - 2 * (r' * r) * γ) / 8 := by
    linear_combination (-r' ^ 2) * hss + (-r ^ 2) * hss'
  have hRD : (r * r') * (r ^ 2 + r' ^ 2 - 2 * w) = (r * r') * (r - r') ^ 2 +
      (r' ^ 2 * r ^ 2 + r ^ 2 * r' ^ 2 - 2 * (r' * r) * w) := by ring
  have hM0 : 0 ≤ r' ^ 2 * a ^ 2 + r ^ 2 * a' ^ 2 - 2 * (r' * r) * γ :=
    le_trans (sq_nonneg _) huv
  constructor
  · refine le_of_mul_le_mul_left ?_ hRpos
    rw [hRI, hRD]
    linarith
  · refine le_of_mul_le_mul_left ?_ hRpos
    rw [mul_left_comm, hRI, hRD]
    have hN2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
    have t1 : 0 ≤ N * (r' ^ 2 * a ^ 2 + r ^ 2 * a' ^ 2 - 2 * (r' * r) * γ) :=
      mul_nonneg (by linarith) hM0
    have t2 : 0 ≤ (4 * N ^ 2 - 1) * ((r * r') * (r - r') ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hRpos.le (sq_nonneg _))
    have t3 : 0 ≤ N ^ 2 * (r' * s - r * s') ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith

/-- **The radial bounds in real variables.** Here `r = |x|`, `r' = |y|`, `a = ‖Φx‖`,
`a' = ‖Φy‖`, `γ = ⟪Φx, Φy⟫`, `w = ⟨x, y⟩`; `h1` and `h2` are the bounds for `Φ` at `r'x`, `ry`. -/
theorem radial_real {N r r' a a' γ w : ℝ} (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (har : a ≤ 2 * r) (har' : a' ≤ 2 * r')
    (hγ : |γ| ≤ a * a') (hw : w ^ 2 ≤ (r * r') ^ 2)
    (h1 : r' ^ 2 * a ^ 2 + r ^ 2 * a' ^ 2 - 2 * (r' * r) * γ ≤
      4 * (r' ^ 2 * r ^ 2 + r ^ 2 * r' ^ 2 - 2 * (r' * r) * w))
    (h2 : r' ^ 2 * r ^ 2 + r ^ 2 * r' ^ 2 - 2 * (r' * r) * w ≤
      N * (N - 1) / 2 * (r' ^ 2 * a ^ 2 + r ^ 2 * a' ^ 2 - 2 * (r' * r) * γ)) :
    (a ^ 2 + a' ^ 2 - 2 * γ) / 8 +
        (Real.sqrt (r ^ 2 - a ^ 2 / 8) - Real.sqrt (r' ^ 2 - a' ^ 2 / 8)) ^ 2 ≤
      r ^ 2 + r' ^ 2 - 2 * w ∧
    r ^ 2 + r' ^ 2 - 2 * w ≤ 4 * N ^ 2 * ((a ^ 2 + a' ^ 2 - 2 * γ) / 8 +
        (Real.sqrt (r ^ 2 - a ^ 2 / 8) - Real.sqrt (r' ^ 2 - a' ^ 2 / 8)) ^ 2) := by
  have hpa : 0 ≤ r ^ 2 - a ^ 2 / 8 := by
    have := pow_le_pow_left₀ ha har 2
    linarith [sq_nonneg r]
  have hpa' : 0 ≤ r' ^ 2 - a' ^ 2 / 8 := by
    have := pow_le_pow_left₀ ha' har' 2
    linarith [sq_nonneg r']
  set s := Real.sqrt (r ^ 2 - a ^ 2 / 8) with hs
  set s' := Real.sqrt (r' ^ 2 - a' ^ 2 / 8) with hs'
  have hss : s ^ 2 = r ^ 2 - a ^ 2 / 8 := Real.sq_sqrt hpa
  have hss' : s' ^ 2 = r' ^ 2 - a' ^ 2 / 8 := Real.sq_sqrt hpa'
  have hI : (a ^ 2 + a' ^ 2 - 2 * γ) / 8 + (s - s') ^ 2 =
      r ^ 2 + r' ^ 2 - γ / 4 - 2 * (s * s') := by
    linear_combination hss + hss'
  rw [hI]
  have hγ1 : γ ≤ a * a' := le_trans (le_abs_self γ) hγ
  rcases eq_or_lt_of_le (mul_nonneg hr hr') with hR0 | hRpos
  · -- one of the two points is the apex
    have hN2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
    have hw0 : w = 0 := by
      rw [← hR0] at hw
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by simpa using hw) (sq_nonneg _))
    rcases mul_eq_zero.mp hR0.symm with h0 | h0
    · have ha0 : a = 0 := by linarith
      have hγ0 : γ = 0 := by
        rw [ha0, zero_mul] at hγ
        exact abs_nonpos_iff.mp hγ
      have hs00 : s = 0 := by rw [hs, h0, ha0]; simp
      rw [hw0, hγ0, hs00, h0]
      have := mul_le_mul_of_nonneg_right hN2 (sq_nonneg r')
      have := mul_nonneg (sq_nonneg N) (sq_nonneg r')
      constructor <;> linarith
    · have ha0 : a' = 0 := by linarith
      have hγ0 : γ = 0 := by
        rw [ha0, mul_zero] at hγ
        exact abs_nonpos_iff.mp hγ
      have hs00 : s' = 0 := by rw [hs', h0, ha0]; simp
      rw [hw0, hγ0, hs00, h0]
      have := mul_le_mul_of_nonneg_right hN2 (sq_nonneg r)
      have := mul_nonneg (sq_nonneg N) (sq_nonneg r)
      constructor <;> linarith
  · exact radial_real_pos hN hr hr' hRpos ha ha' har har' hγ1 (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hss hss' h1 h2

theorem sum_lin_sq {ι : Type*} [Fintype ι] (f g : ι → ℝ) (c d : ℝ) :
    ∑ i, (c * f i - d * g i) ^ 2 =
      c ^ 2 * ∑ i, f i ^ 2 + d ^ 2 * ∑ i, g i ^ 2 - 2 * (c * d) * ∑ i, f i * g i := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cos_pi_div_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ Real.cos (Real.pi / (2 * n)) := by
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · have : 0 < Real.pi / (2 * n) := by positivity
    linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]

/-- **The strict inequality** `2cos(π/2n)√(n(n−1)/2) < √2 n`. -/
theorem distortion_strict (n : ℕ) (hn : 2 ≤ n) :
    2 * Real.cos (Real.pi / (2 * n)) * Real.sqrt ((n : ℝ) * (n - 1) / 2) < Real.sqrt 2 * n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := Real.cos_le_one (Real.pi / (2 * n))
  have hc0 := cos_pi_div_nonneg n hn
  have hS : 0 ≤ (n : ℝ) * (n - 1) / 2 := by nlinarith
  have hlhs : 0 ≤ 2 * Real.cos (Real.pi / (2 * n)) * Real.sqrt ((n : ℝ) * (n - 1) / 2) := by
    positivity
  have hrhs : 0 ≤ Real.sqrt 2 * n := by positivity
  apply (pow_lt_pow_iff_left₀ hlhs hrhs two_ne_zero).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hS, mul_pow, Real.sq_sqrt (by norm_num)]
  have hc2 : Real.cos (Real.pi / (2 * n)) ^ 2 ≤ 1 := by nlinarith
  have := mul_nonneg (sub_nonneg.mpr hc2) hS
  nlinarith

/-! ### Apartment facts -/

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The apex is the point of every apartment with frame function `0`. -/
theorem apex_eq_flagOfFrame {ι : Type*} (b : Basis ι k V) : apex k V = flagOfFrame b 0 := by
  funext t
  show (if t ≤ 0 then ⊤ else ⊥) = span k (b '' {i | t ≤ (0 : ι → ℝ) i})
  simp only [Pi.zero_apply]
  split_ifs with ht
  · have : {_i : ι | t ≤ 0} = Set.univ := Set.eq_univ_of_forall fun _ => ht
    rw [this, Set.image_univ, b.span_eq]
  · have : {_i : ι | t ≤ 0} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => ht h
    rw [this, Set.image_empty, span_empty]

/-- Cone scaling on an apartment. -/
theorem smulR_flagOfFrame {ι : Type*} (b : Basis ι k V) (p : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (flagOfFrame b p).smulR t = flagOfFrame b (t • p) := by
  unfold Filt.smulR
  split_ifs with h0
  · rw [h0, zero_smul]
    exact apex_eq_flagOfFrame b
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    funext s
    show span k (b '' {i | s / t ≤ p i}) = span k (b '' {i | s ≤ (t • p) i})
    congr 2
    ext i
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    rw [div_le_iff₀ htp, mul_comm]

theorem flagNorm_flagOfFrame {ι : Type*} [Fintype ι] (b : Basis ι k V) (p : ι → ℝ) :
    flagNorm (flagOfFrame b p) = Real.sqrt (∑ i, p i ^ 2) := by
  unfold flagNorm flagDist
  rw [apex_eq_flagOfFrame b, flagDistSq_flagOfFrame]
  simp only [Pi.zero_apply, sub_zero]

theorem isAntiOrd_smul {n : ℕ} {σ : Equiv.Perm (Fin n)} {p : Fin n → ℝ} (hσ : IsAntiOrd σ p)
    {t : ℝ} (ht : 0 ≤ t) : IsAntiOrd σ (t • p) := fun a c hac => by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hσ a c hac) ht

theorem seqOf_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (t : ℝ) (j : ℕ) :
    seqOf σ (t • p) j = t * seqOf σ p j := by
  unfold seqOf
  split_ifs <;> simp

theorem sum_smul_eq_zero {n : ℕ} {p : Fin n → ℝ} (hps : ∑ i, p i = 0) (t : ℝ) :
    ∑ i, (t • p) i = 0 := by
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hps, mul_zero]

variable [FiniteDimensional k V]

/-- `Φ` is positively homogeneous. -/
theorem Φ_smul {n : ℕ} (b : Basis (Fin n) k V) {p : Fin n → ℝ} (hps : ∑ i, p i = 0) {t : ℝ}
    (ht : 0 ≤ t) : Φ (flagOfFrame b (t • p)) = t • Φ (flagOfFrame b p) := by
  ext W
  rw [Φ_apply (isWFlag_flagOfFrame b _ (sum_smul_eq_zero hps t)), lp.coeFn_smul, Pi.smul_apply,
    Φ_apply (isWFlag_flagOfFrame b _ hps), smul_eq_mul,
    ecoef_chamber b (isAntiOrd_smul (isAntiOrd_antiSort p) ht),
    ecoef_chamber b (isAntiOrd_antiSort p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · rw [seqOf_smul, seqOf_smul]
    ring
  · simp

theorem Φ_zero_frame {n : ℕ} (b : Basis (Fin n) k V) : Φ (flagOfFrame b (0 : Fin n → ℝ)) = 0 := by
  have := Φ_smul b (p := 0) (by simp) (le_refl (0 : ℝ))
  simpa using this

theorem norm_Φ_frame_le {n : ℕ} (hn : 2 ≤ n) (b : Basis (Fin n) k V) {p : Fin n → ℝ}
    (hps : ∑ i, p i = 0) : ‖Φ (flagOfFrame b p)‖ ≤ 2 * Real.sqrt (∑ i, p i ^ 2) := by
  have h := segment_lip hn b hps (q := 0) (by simp)
  rw [Φ_zero_frame, sub_zero] at h
  simp only [Pi.zero_apply, sub_zero] at h
  have hc := Real.cos_le_one (Real.pi / (2 * n))
  have hs := Real.sqrt_nonneg (∑ i, p i ^ 2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hs]

theorem norm_Φ_sub_le {n : ℕ} (hn : 2 ≤ n) (b : Basis (Fin n) k V) {p q : Fin n → ℝ}
    (hps : ∑ i, p i = 0) (hqs : ∑ i, q i = 0) :
    ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ^ 2 ≤ 4 * ∑ i, (p i - q i) ^ 2 := by
  have h := segment_lip hn b hps hqs
  have hc := Real.cos_le_one (Real.pi / (2 * n))
  have hs := Real.sqrt_nonneg (∑ i, (p i - q i) ^ 2)
  have h' : ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ≤
      2 * Real.sqrt (∑ i, (p i - q i) ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hs]
  calc ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ^ 2
      ≤ (2 * Real.sqrt (∑ i, (p i - q i) ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
    _ = 4 * ∑ i, (p i - q i) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (p i - q i))]
      norm_num

/-! ### The map `√(N(N−1)/2) Φ` -/

/-- **`Φ` is bi-Lipschitz on `𝒱(V)`**: `d² ≤ (N(N−1)/2)‖Φx − Φy‖²` and
`‖Φx − Φy‖ ≤ 2cos(π/2N) d`, `N = dim V`. -/
theorem Φ_bilip (hn : 2 ≤ finrank k V) {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) :
    flagDist x y ^ 2 ≤ (finrank k V : ℝ) * (finrank k V - 1) / 2 * ‖Φ x - Φ y‖ ^ 2 ∧
      ‖Φ x - Φ y‖ ≤ 2 * Real.cos (Real.pi / (2 * finrank k V)) * flagDist x y := by
  obtain ⟨b, p, q, rfl, rfl, hps, hqs⟩ := exists_common_frame hx hy
  unfold flagDist
  rw [flagDistSq_flagOfFrame, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (p i - q i))]
  exact ⟨lower_bound hn b (isAntiOrd_antiSort p) (isAntiOrd_antiSort q) hps hqs,
    segment_lip hn b hps hqs⟩

/-! ### The radial map -/

/-- **The radial map** (main.tex l.940): `ι x = (Φx/(2√2), √(|x|² − ‖Φx‖²/8)) = |x| ψ(x/|x|)`. -/
noncomputable def iotaR (x : Filt k V) : WithLp 2 (EH k V × ℝ) :=
  WithLp.toLp 2 ((1 / (2 * Real.sqrt 2)) • Φ x, Real.sqrt (flagNorm x ^ 2 - ‖Φ x‖ ^ 2 / 8))

omit [FiniteDimensional k V] in
theorem norm_toLp_sq (u : EH k V) (v : ℝ) : ‖WithLp.toLp 2 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + v ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]

theorem inv_two_sqrt_two_sq : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `ι(t x) = t ι(x)`. -/
theorem iotaR_smulR {x : Filt k V} (hx : IsWFlag x) {t : ℝ} (ht : 0 ≤ t) :
    iotaR (x.smulR t) = t • iotaR x := by
  obtain ⟨b, p, -, rfl, -, hps, -⟩ := exists_common_frame hx hx
  rw [smulR_flagOfFrame b p ht]
  unfold iotaR
  have hp2 : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (p i)
  have htp2 : 0 ≤ ∑ i, (t • p) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg ((t • p) i)
  have e2 : Real.sqrt (∑ i, (t • p) i ^ 2 - ‖t • Φ (flagOfFrame b p)‖ ^ 2 / 8) =
      t * Real.sqrt (∑ i, p i ^ 2 - ‖Φ (flagOfFrame b p)‖ ^ 2 / 8) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    have e : ∑ i, (t • p) i ^ 2 - (t * ‖Φ (flagOfFrame b p)‖) ^ 2 / 8 =
        t ^ 2 * (∑ i, p i ^ 2 - ‖Φ (flagOfFrame b p)‖ ^ 2 / 8) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  rw [Φ_smul b hps ht, flagNorm_flagOfFrame, flagNorm_flagOfFrame, Real.sq_sqrt htp2,
    Real.sq_sqrt hp2, e2, ← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul,
    smul_comm t (1 / (2 * Real.sqrt 2))]

/-- `‖ι x‖ = |x|`. -/
theorem norm_iotaR (hn : 2 ≤ finrank k V) {x : Filt k V} (hx : IsWFlag x) :
    ‖iotaR x‖ = flagNorm x := by
  obtain ⟨b, p, -, rfl, -, hps, -⟩ := exists_common_frame hx hx
  have hA := norm_Φ_frame_le hn b hps
  rw [← flagNorm_flagOfFrame b p] at hA
  have hr0 : 0 ≤ flagNorm (flagOfFrame b p) := by
    rw [flagNorm_flagOfFrame]
    exact Real.sqrt_nonneg _
  have hA0 := norm_nonneg (Φ (flagOfFrame b p))
  have h2 : ‖iotaR (flagOfFrame b p)‖ ^ 2 = flagNorm (flagOfFrame b p) ^ 2 := by
    unfold iotaR
    rw [norm_toLp_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_two_sqrt_two_sq,
      Real.sq_sqrt (by nlinarith)]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_sq hr0]

/-- **The radial bounds**: `‖ιx − ιy‖ ≤ d(x,y) ≤ 2N ‖ιx − ιy‖` (squared). -/
theorem iotaR_bilip (hn : 2 ≤ finrank k V) {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) :
    ‖iotaR x - iotaR y‖ ^ 2 ≤ flagDist x y ^ 2 ∧
      flagDist x y ^ 2 ≤ 4 * (finrank k V : ℝ) ^ 2 * ‖iotaR x - iotaR y‖ ^ 2 := by
  obtain ⟨b, p, q, rfl, rfl, hps, hqs⟩ := exists_common_frame hx hy
  have hp2 : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (p i)
  have hq2 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hnp2 : flagNorm (flagOfFrame b p) ^ 2 = ∑ i, p i ^ 2 := by
    rw [flagNorm_flagOfFrame, Real.sq_sqrt hp2]
  have hnq2 : flagNorm (flagOfFrame b q) ^ 2 = ∑ i, q i ^ 2 := by
    rw [flagNorm_flagOfFrame, Real.sq_sqrt hq2]
  have hr0 : 0 ≤ flagNorm (flagOfFrame b p) := by
    rw [flagNorm_flagOfFrame]
    exact Real.sqrt_nonneg _
  have hr0' : 0 ≤ flagNorm (flagOfFrame b q) := by
    rw [flagNorm_flagOfFrame]
    exact Real.sqrt_nonneg _
  -- the `ι` side
  have hI : ‖iotaR (flagOfFrame b p) - iotaR (flagOfFrame b q)‖ ^ 2 =
      (‖Φ (flagOfFrame b p)‖ ^ 2 + ‖Φ (flagOfFrame b q)‖ ^ 2 -
          2 * inner ℝ (Φ (flagOfFrame b p)) (Φ (flagOfFrame b q))) / 8 +
        (Real.sqrt (flagNorm (flagOfFrame b p) ^ 2 - ‖Φ (flagOfFrame b p)‖ ^ 2 / 8) -
          Real.sqrt (flagNorm (flagOfFrame b q) ^ 2 - ‖Φ (flagOfFrame b q)‖ ^ 2 / 8)) ^ 2 := by
    unfold iotaR
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, norm_toLp_sq, ← smul_sub, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, inv_two_sqrt_two_sq, norm_sub_sq_real]
    ring
  -- the flag side
  have hD : flagDist (flagOfFrame b p) (flagOfFrame b q) ^ 2 =
      flagNorm (flagOfFrame b p) ^ 2 + flagNorm (flagOfFrame b q) ^ 2 -
        2 * ∑ i, p i * q i := by
    rw [hnp2, hnq2]
    unfold flagDist
    rw [flagDistSq_flagOfFrame,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (p i - q i))]
    have := sum_lin_sq p q 1 1
    simp only [one_mul, one_pow, mul_one] at this
    exact this
  -- the bounds for `Φ` at `r' x` and `r y`
  have hAr : ‖Φ (flagOfFrame b p)‖ ≤ 2 * flagNorm (flagOfFrame b p) := by
    rw [flagNorm_flagOfFrame]
    exact norm_Φ_frame_le hn b hps
  have hAr' : ‖Φ (flagOfFrame b q)‖ ≤ 2 * flagNorm (flagOfFrame b q) := by
    rw [flagNorm_flagOfFrame]
    exact norm_Φ_frame_le hn b hqs
  have hs1 := sum_smul_eq_zero hps (flagNorm (flagOfFrame b q))
  have hs2 := sum_smul_eq_zero hqs (flagNorm (flagOfFrame b p))
  have hL := norm_Φ_sub_le hn b hs1 hs2
  have hB := lower_bound hn b (isAntiOrd_antiSort _) (isAntiOrd_antiSort _) hs1 hs2
  rw [Φ_smul b hps hr0', Φ_smul b hqs hr0] at hL hB
  have hM : ‖flagNorm (flagOfFrame b q) • Φ (flagOfFrame b p) -
        flagNorm (flagOfFrame b p) • Φ (flagOfFrame b q)‖ ^ 2 =
      flagNorm (flagOfFrame b q) ^ 2 * ‖Φ (flagOfFrame b p)‖ ^ 2 +
        flagNorm (flagOfFrame b p) ^ 2 * ‖Φ (flagOfFrame b q)‖ ^ 2 -
        2 * (flagNorm (flagOfFrame b q) * flagNorm (flagOfFrame b p)) *
          inner ℝ (Φ (flagOfFrame b p)) (Φ (flagOfFrame b q)) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0, abs_of_nonneg hr0']
    ring
  have hP : ∑ i, ((flagNorm (flagOfFrame b q) • p) i - (flagNorm (flagOfFrame b p) • q) i) ^ 2 =
      flagNorm (flagOfFrame b q) ^ 2 * flagNorm (flagOfFrame b p) ^ 2 +
        flagNorm (flagOfFrame b p) ^ 2 * flagNorm (flagOfFrame b q) ^ 2 -
        2 * (flagNorm (flagOfFrame b q) * flagNorm (flagOfFrame b p)) * ∑ i, p i * q i := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [sum_lin_sq, ← hnp2, ← hnq2]
  rw [hM, hP] at hL
  rw [hM, hP] at hB
  have hw : (∑ i, p i * q i) ^ 2 ≤
      (flagNorm (flagOfFrame b p) * flagNorm (flagOfFrame b q)) ^ 2 := by
    rw [mul_pow, hnp2, hnq2]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hγ := abs_real_inner_le_norm (Φ (flagOfFrame b p)) (Φ (flagOfFrame b q))
  have hN1 : (1 : ℝ) ≤ finrank k V := by exact_mod_cast (by omega : 1 ≤ finrank k V)
  rw [hI, hD]
  exact radial_real hN1 hr0 hr0' (norm_nonneg _) (norm_nonneg _) hAr hAr' hγ hw hL hB

end Flg

/-- **Theorem 6.14(i)** (main.tex l.933). -/
theorem thm_distortion_i : stmt_thm_distortion_i := by
  intro k _ n hn
  have hN : finrank k (Fin n → k) = n := Module.finrank_fin_fun k
  have hn' : 2 ≤ finrank k (Fin n → k) := by rw [hN]; exact hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, Flg.distortion_strict n hn, ?_⟩
  · intro ε hε
    refine ⟨Flg.EH k (Fin n → k), inferInstance, inferInstance, inferInstance,
      fun x => Real.sqrt ((n : ℝ) * (n - 1) / 2) • Flg.Φ x,
      2 * Real.cos (Real.pi / (2 * n)) * Real.sqrt ((n : ℝ) * (n - 1) / 2), by linarith, ?_⟩
    intro x hx y hy
    obtain ⟨h1, h2⟩ := Flg.Φ_bilip hn' hx hy
    rw [hN] at h1 h2
    have hS : 0 ≤ (n : ℝ) * (n - 1) / 2 := by nlinarith
    have hd : 0 ≤ flagDist x y := Real.sqrt_nonneg _
    beta_reduce
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    constructor
    · apply (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).mp
      rw [mul_pow, Real.sq_sqrt hS]
      exact h1
    · have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg ((n : ℝ) * (n - 1) / 2))
      linarith
  · intro ε hε
    refine ⟨WithLp 2 (Flg.EH k (Fin n → k) × ℝ), inferInstance, inferInstance, inferInstance,
      Flg.iotaR, fun x hx t ht => Flg.iotaR_smulR hx ht, ?_, ?_, ?_⟩
    · intro x hx h1
      rw [Flg.norm_iotaR hn' hx, h1]
    · intro x y hx hy
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp
        (Flg.iotaR_bilip hn' hx hy).1
    · intro x y hx hy
      have h := (Flg.iotaR_bilip hn' hx hy).2
      rw [hN] at h
      have hd : flagDist x y ≤ 2 * n * ‖Flg.iotaR x - Flg.iotaR y‖ := by
        apply (pow_le_pow_iff_left₀ (show 0 ≤ flagDist x y from Real.sqrt_nonneg _)
          (by positivity) two_ne_zero).mp
        rw [mul_pow, mul_pow]
        linarith [h]
      have := norm_nonneg (Flg.iotaR x - Flg.iotaR y)
      nlinarith

end PaperIII
