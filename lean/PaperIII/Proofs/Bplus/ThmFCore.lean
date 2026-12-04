import PaperIII.Proofs.Bplus.ConeIneq
import PaperIII.Proofs.Codes.ThmD
import PaperIII.Defs.CAT0
/-!
# B+ phase 2: the analytic skeleton of Theorem 5.13 (main.tex l.698–720)

For an arc family with uniform marginals (the darts of a regular graph), a map `f : V → X`, a point
`b`, and a map `F : V → ℝ≥0 × S` into a Euclidean cone (cone distance `δ = coneDistFn dS`) with
`|F v| = d(b, f v)`, assume
* (centring in `X`) `𝔼_v d(f v, b)^p ≤ 𝔼_{u,v} d(f u, f v)^p`;
* (centring in the cone) `|F u| ≤ 𝔼_v δ(F u, F v)` for every `u`;
* (`F` is 1-Lipschitz) `δ(F u, F v) ≤ d(f u, f v)`;
* (the `q`-Poincaré inequality in the cone with constant `Γ`) for every `g : V → ℝ≥0 × S`.

Then, with `Π = 𝔼_{u,v} d(f u, f v)^p` and `E_p = 𝔼_e d(f e₁, f e₂)^p`:
* `thmF_core_i` (`1 ≤ p`, `0 < q < p`): `Π ≤ [2^{p+1} 5^{p/2} (p/q)^q Γ]^{p/q} E_p`;
* `thmF_core_ii` (`1 ≤ p < q`): `Π ≤ 5^{q/2} 2^q (q/p)^q 2^{q/p−1} Γ E_p`.

The proofs follow the paper: `g = P_{p/q} ∘ F`, Lemma 5.14 (`coneDistFn_conePow_le_of_le_one`,
`coneDistFn_conePow_le_of_one_le`), Hölder's inequality and the uniform marginals.
-/

namespace PaperIII.Bplus

open Finset

/-! ### Lemma 5.14 in the cone-distance form -/

section Cone

variable {Y : Type*} (dY : Y → Y → ℝ)

lemma coneDistFn_nonneg (y y' : NNReal × Y) : 0 ≤ coneDistFn dY y y' := Real.sqrt_nonneg _

lemma coneRadicand_nonneg (y y' : NNReal × Y) :
    0 ≤ (y.1 : ℝ) ^ 2 + (y'.1 : ℝ) ^ 2 - 2 * y.1 * y'.1 * Real.cos (min (dY y.2 y'.2) Real.pi) := by
  have hc1 := Real.cos_le_one (min (dY y.2 y'.2) Real.pi)
  have hr : (0 : ℝ) ≤ y.1 := y.1.2
  have hs : (0 : ℝ) ≤ y'.1 := y'.1.2
  nlinarith [sq_nonneg ((y.1 : ℝ) - y'.1), mul_nonneg hr hs]

/-- **Lemma 5.14(i)**: `d(P_a y, P_a y') ≤ √(1+4^{1−a}) d(y,y')^a` for `0 < a ≤ 1`. -/
theorem coneDistFn_conePow_le_sqrt (y y' : NNReal × Y) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    coneDistFn dY (conePow a y) (conePow a y') ≤
      Real.sqrt (1 + 4 ^ (1 - a)) * coneDistFn dY y y' ^ a := by
  have hc1 := Real.cos_le_one (min (dY y.2 y'.2) Real.pi)
  have hc2 := Real.neg_one_le_cos (min (dY y.2 y'.2) Real.pi)
  have hr : (0 : ℝ) ≤ y.1 := y.1.2
  have hs : (0 : ℝ) ≤ y'.1 := y'.1.2
  have hA0 := coneRadicand_nonneg dY y y'
  simp only [coneDistFn, conePow, NNReal.coe_rpow]
  have h := cone_pow_le_of_le_one hr hs hc1 hc2 ha0 ha1
  have hsq : Real.sqrt (((y.1 : ℝ) ^ 2 + (y'.1 : ℝ) ^ 2 -
      2 * y.1 * y'.1 * Real.cos (min (dY y.2 y'.2) Real.pi)) ^ a) =
      Real.sqrt ((y.1 : ℝ) ^ 2 + (y'.1 : ℝ) ^ 2 -
        2 * y.1 * y'.1 * Real.cos (min (dY y.2 y'.2) Real.pi)) ^ a := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA0, ← Real.rpow_mul hA0,
      mul_comm a (1 / 2)]
  rw [← hsq, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h

/-- **Lemma 5.14(i)**, with the constant `√5`. -/
theorem coneDistFn_conePow_le_of_le_one (y y' : NNReal × Y) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    coneDistFn dY (conePow a y) (conePow a y') ≤ Real.sqrt 5 * coneDistFn dY y y' ^ a := by
  refine (coneDistFn_conePow_le_sqrt dY y y' ha0 ha1).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (coneDistFn_nonneg dY y y') _)
  apply Real.sqrt_le_sqrt
  have : (4 : ℝ) ^ (1 - a) ≤ 4 ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_one] at this
  linarith

/-- **Lemma 5.14(ii)**: `d(P_β y, P_β y') ≤ β M^{β−1} d(y,y')` for `β ≥ 1`. -/
theorem coneDistFn_conePow_le_of_one_le (y y' : NNReal × Y) {β : ℝ} (hβ : 1 ≤ β) :
    coneDistFn dY (conePow β y) (conePow β y') ≤
      β * (max (y.1 : ℝ) (y'.1 : ℝ)) ^ (β - 1) * coneDistFn dY y y' := by
  have hc1 := Real.cos_le_one (min (dY y.2 y'.2) Real.pi)
  have hr : (0 : ℝ) ≤ y.1 := y.1.2
  have hs : (0 : ℝ) ≤ y'.1 := y'.1.2
  simp only [coneDistFn, conePow, NNReal.coe_rpow]
  have h := cone_pow_le_of_one_le hr hs hc1 hβ
  have hM : 0 ≤ β * (max (y.1 : ℝ) (y'.1 : ℝ)) ^ (β - 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_of_le_left hr) _)
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

lemma conePow_conePow (y : NNReal × Y) (a c : ℝ) : conePow c (conePow a y) = conePow (a * c) y := by
  simp only [conePow, NNReal.rpow_mul]

lemma conePow_one' (y : NNReal × Y) : conePow 1 y = y := by
  simp [conePow]

end Cone

/-! ### Averages -/

lemma avg_pair_iter {V : Type*} [Fintype V] (h : V → V → ℝ) :
    avg (fun uv : V × V => h uv.1 uv.2) = avg (fun u => avg (fun v => h u v)) := by
  simp only [Fourier.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div]
  rw [div_div]

lemma max_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ^ p ≤ a ^ p + b ^ p := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    linarith [Real.rpow_nonneg ha p]
  · rw [max_eq_left h]
    linarith [Real.rpow_nonneg hb p]

/-- `x ≤ c y^a` (all nonnegative) gives `x^p ≤ c^p y^{a p}`. -/
lemma rpow_le_of_le_mul_rpow {x c y a p : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hy : 0 ≤ y) (hp : 0 ≤ p)
    (h : x ≤ c * y ^ a) : x ^ p ≤ c ^ p * y ^ (a * p) := by
  have h1 := Real.rpow_le_rpow hx h hp
  rwa [Real.mul_rpow hc (Real.rpow_nonneg hy a), ← Real.rpow_mul hy] at h1

lemma avg_fst {V W : Type*} [Fintype V] [Fintype W] [Nonempty W] (h : V → ℝ) :
    avg (fun uv : V × W => h uv.1) = avg h := by
  simp only [Fourier.avg_eq_sum, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod]
  rw [← Finset.mul_sum]
  have : (0 : ℝ) < Fintype.card W := Nat.cast_pos.2 Fintype.card_pos
  push_cast
  field_simp

lemma avg_snd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] (h : W → ℝ) :
    avg (fun uv : V × W => h uv.2) = avg h := by
  simp only [Fourier.avg_eq_sum, Fintype.sum_prod_type_right, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod]
  rw [← Finset.mul_sum]
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  push_cast
  field_simp

/-! ### The common steps -/

section Skeleton

variable {X : Type*} [MetricSpace X] {V : Type*} [Fintype V] [Nonempty V]
  {S : Type*} (dS : S → S → ℝ) (f : V → X) (b : X) (F : V → NNReal × S)

/-- `A ≤ Π ≤ 2^p A` and `A ≤ B`, with `A = 𝔼|F|^p`, `Π = 𝔼 d(f,f)^p`, `B = 𝔼 δ(F,F)^p`. -/
theorem thmF_common {p : ℝ} (hp : 1 ≤ p) (hF1 : ∀ v, ((F v).1 : ℝ) = dist b (f v))
    (hcX : avg (fun v => dist (f v) b ^ p) ≤ avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p))
    (hcY : ∀ u, ((F u).1 : ℝ) ≤ avg (fun v => coneDistFn dS (F u) (F v))) :
    avg (fun v => ((F v).1 : ℝ) ^ p) ≤ avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) ∧
    avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) ≤
      2 ^ p * avg (fun v => ((F v).1 : ℝ) ^ p) ∧
    avg (fun v => ((F v).1 : ℝ) ^ p) ≤
      avg (fun uv : V × V => coneDistFn dS (F uv.1) (F uv.2) ^ p) := by
  have hp0 : 0 < p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have e1 : avg (fun v => ((F v).1 : ℝ) ^ p) = avg (fun v => dist (f v) b ^ p) := by
      congr 1
      funext v
      rw [hF1, dist_comm]
    rw [e1]
    exact hcX
  · have hpt : ∀ uv : V × V, dist (f uv.1) (f uv.2) ^ p ≤
        2 ^ (p - 1) * (((F uv.1).1 : ℝ) ^ p + ((F uv.2).1 : ℝ) ^ p) := by
      intro uv
      have htri : dist (f uv.1) (f uv.2) ≤ ((F uv.1).1 : ℝ) + (F uv.2).1 := by
        rw [hF1, hF1, dist_comm b (f uv.1)]
        exact dist_triangle _ _ _
      exact (Real.rpow_le_rpow dist_nonneg htri hp0.le).trans
        (ThmD.add_rpow_le (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hp)
    calc avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p)
        ≤ avg (fun uv : V × V => 2 ^ (p - 1) * (((F uv.1).1 : ℝ) ^ p + ((F uv.2).1 : ℝ) ^ p)) :=
          ThmD.avg_mono hpt
      _ = 2 ^ (p - 1) * (avg (fun uv : V × V => ((F uv.1).1 : ℝ) ^ p) +
            avg (fun uv : V × V => ((F uv.2).1 : ℝ) ^ p)) := by
          rw [ThmD.avg_const_mul, ThmD.avg_add]
      _ = 2 ^ p * avg (fun v => ((F v).1 : ℝ) ^ p) := by
          rw [avg_fst (fun v => ((F v).1 : ℝ) ^ p), avg_snd (fun v => ((F v).1 : ℝ) ^ p),
            Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
          ring
  · have hu : ∀ u, ((F u).1 : ℝ) ^ p ≤ avg (fun v => coneDistFn dS (F u) (F v) ^ p) := by
      intro u
      have h2 := ThmD.avg_le_avg_rpow (x := fun v => coneDistFn dS (F u) (F v))
        (fun v => coneDistFn_nonneg dS _ _) hp
      have h3 := Real.rpow_le_rpow (NNReal.coe_nonneg _) ((hcY u).trans h2) hp0.le
      rwa [← Real.rpow_mul (Fourier.avg_nonneg fun v => Real.rpow_nonneg
        (coneDistFn_nonneg dS _ _) _), one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one] at h3
    rw [avg_pair_iter (fun u v => coneDistFn dS (F u) (F v) ^ p)]
    exact ThmD.avg_mono hu

end Skeleton

/-! ### Theorem 5.13(i): `q < p` -/

section CaseI

variable {X : Type*} [MetricSpace X] {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
  [Nonempty ι] (arc : ι → V × V) {S : Type*} (dS : S → S → ℝ) (f : V → X) (b : X)
  (F : V → NNReal × S)

theorem thmF_core_i (hfst : ∀ h : V → ℝ, avg (fun e => h (arc e).1) = avg h)
    (hsnd : ∀ h : V → ℝ, avg (fun e => h (arc e).2) = avg h)
    {p q Γ : ℝ} (hq : 0 < q) (hqp : q < p) (hp : 1 ≤ p) (hΓ : 0 ≤ Γ)
    (hF1 : ∀ v, ((F v).1 : ℝ) = dist b (f v))
    (hcX : avg (fun v => dist (f v) b ^ p) ≤ avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p))
    (hcY : ∀ u, ((F u).1 : ℝ) ≤ avg (fun v => coneDistFn dS (F u) (F v)))
    (hLip : ∀ u v, coneDistFn dS (F u) (F v) ≤ dist (f u) (f v))
    (hP : ∀ g : V → NNReal × S, avg (fun uv : V × V => coneDistFn dS (g uv.1) (g uv.2) ^ q) ≤
      Γ * avg (fun e => coneDistFn dS (g (arc e).1) (g (arc e).2) ^ q)) :
    avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) ≤
      (2 ^ (p + 1) * 5 ^ (p / 2) * (p / q) ^ q * Γ) ^ (p / q) *
        avg (fun e => dist (f (arc e).1) (f (arc e).2) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hq' : q ≠ 0 := hq.ne'
  have hp' : p ≠ 0 := hp0.ne'
  have hpq0 : 0 < p - q := by linarith
  have hpq' : p - q ≠ 0 := hpq0.ne'
  have hβ1 : 1 ≤ p / q := by rw [le_div_iff₀ hq]; linarith
  have hpq_pos : 0 < p / q := div_pos hp0 hq
  obtain ⟨hAPw, hPwA, hAB⟩ := thmF_common dS f b F hp hF1 hcX hcY
  obtain ⟨Pw, hPw⟩ : ∃ x, x = avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ x, x = avg (fun v => ((F v).1 : ℝ) ^ p) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = avg (fun uv : V × V => coneDistFn dS (F uv.1) (F uv.2) ^ p) :=
    ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ x, x = avg (fun e => dist (f (arc e).1) (f (arc e).2) ^ p) := ⟨_, rfl⟩
  rw [← hPw, ← hEp]
  rw [← hPw, ← hA] at hAPw hPwA
  rw [← hA, ← hB] at hAB
  have hA0 : 0 ≤ A := hA ▸ Fourier.avg_nonneg fun v => Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hPw0 : 0 ≤ Pw := hPw ▸ Fourier.avg_nonneg fun uv => Real.rpow_nonneg dist_nonneg _
  have hEp0 : 0 ≤ Ep := hEp ▸ Fourier.avg_nonneg fun e => Real.rpow_nonneg dist_nonneg _
  -- `g = P_{p/q} ∘ F`
  obtain ⟨Pq, hPq⟩ : ∃ x, x = avg (fun uv : V × V =>
      coneDistFn dS (conePow (p / q) (F uv.1)) (conePow (p / q) (F uv.2)) ^ q) := ⟨_, rfl⟩
  obtain ⟨Eq, hEq⟩ : ∃ x, x = avg (fun e =>
      coneDistFn dS (conePow (p / q) (F (arc e).1)) (conePow (p / q) (F (arc e).2)) ^ q) :=
    ⟨_, rfl⟩
  have hS7 : Pq ≤ Γ * Eq := by
    rw [hPq, hEq]
    exact hP fun v => conePow (p / q) (F v)
  -- `B ≤ 5^{p/2} Pq` (Lemma 5.14(i) with `a = q/p`)
  have hS6 : B ≤ 5 ^ (p / 2) * Pq := by
    rw [hB, hPq, ← ThmD.avg_const_mul]
    refine ThmD.avg_mono fun uv => ?_
    have hgg : ∀ v, conePow (q / p) (conePow (p / q) (F v)) = F v := by
      intro v
      rw [conePow_conePow, show p / q * (q / p) = 1 by field_simp, conePow_one']
    have h := coneDistFn_conePow_le_of_le_one dS (conePow (p / q) (F uv.1))
      (conePow (p / q) (F uv.2)) (div_pos hq hp0) (by rw [div_le_one hp0]; linarith)
    rw [hgg, hgg] at h
    have h2 := rpow_le_of_le_mul_rpow (coneDistFn_nonneg dS _ _) (Real.sqrt_nonneg 5)
      (coneDistFn_nonneg dS _ _) hp0.le h
    rw [show q / p * p = q by field_simp] at h2
    have h5 : Real.sqrt 5 ^ p = (5 : ℝ) ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [h5] at h2
    exact h2
  -- edge bound (Lemma 5.14(ii) with `β = p/q`)
  have hS4 : ∀ e, coneDistFn dS (conePow (p / q) (F (arc e).1)) (conePow (p / q) (F (arc e).2)) ^ q
      ≤ (p / q) ^ q * ((max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ)) ^ (p - q) *
        coneDistFn dS (F (arc e).1) (F (arc e).2) ^ q) := by
    intro e
    have h := coneDistFn_conePow_le_of_one_le dS (F (arc e).1) (F (arc e).2) hβ1
    have hM0 : 0 ≤ max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ) :=
      le_max_of_le_left (NNReal.coe_nonneg _)
    have h' := Real.rpow_le_rpow (coneDistFn_nonneg dS _ _) h hq.le
    rw [Real.mul_rpow (mul_nonneg hpq_pos.le (Real.rpow_nonneg hM0 _)) (coneDistFn_nonneg dS _ _),
      Real.mul_rpow hpq_pos.le (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0,
      show (p / q - 1) * q = p - q by field_simp] at h'
    calc _ ≤ _ := h'
      _ = _ := by ring
  -- Hölder over the arcs, exponents `p/(p−q)` and `p/q`
  have hPQ : (p / (p - q)).HolderConjugate (p / q) := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by rw [lt_div_iff₀ hpq0]; linarith)]
    have h1 : p / (p - q) - 1 = q / (p - q) := by
      field_simp
      ring
    rw [h1, div_div_div_cancel_right₀ hpq']
  have hH := ThmD.avg_mul_le_holder
    (a := fun e => (max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ)) ^ (p - q))
    (b := fun e => coneDistFn dS (F (arc e).1) (F (arc e).2) ^ q)
    (fun e => Real.rpow_nonneg (le_max_of_le_left (NNReal.coe_nonneg _)) _)
    (fun e => Real.rpow_nonneg (coneDistFn_nonneg dS _ _) _) hPQ
  have ha : ∀ e, ((max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ)) ^ (p - q)) ^ (p / (p - q)) =
      (max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ)) ^ p := by
    intro e
    rw [← Real.rpow_mul (le_max_of_le_left (NNReal.coe_nonneg _))]
    congr 1
    field_simp
  have hb : ∀ e, (coneDistFn dS (F (arc e).1) (F (arc e).2) ^ q) ^ (p / q) =
      coneDistFn dS (F (arc e).1) (F (arc e).2) ^ p := by
    intro e
    rw [← Real.rpow_mul (coneDistFn_nonneg dS _ _)]
    congr 1
    field_simp
  simp only [ha, hb] at hH
  rw [show 1 / (p / (p - q)) = (p - q) / p by field_simp, show 1 / (p / q) = q / p by field_simp]
    at hH
  have hM : avg (fun e => (max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ)) ^ p) ≤ 2 * A := by
    have e1 := hfst (fun v => ((F v).1 : ℝ) ^ p)
    have e2 := hsnd (fun v => ((F v).1 : ℝ) ^ p)
    calc _ ≤ avg (fun e => ((F (arc e).1).1 : ℝ) ^ p + ((F (arc e).2).1 : ℝ) ^ p) :=
          ThmD.avg_mono fun e => max_rpow_le (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      _ = 2 * A := by rw [ThmD.avg_add, e1, e2, ← hA]; ring
  have hD : avg (fun e => coneDistFn dS (F (arc e).1) (F (arc e).2) ^ p) ≤ Ep := by
    rw [hEp]
    exact ThmD.avg_mono fun e =>
      Real.rpow_le_rpow (coneDistFn_nonneg dS _ _) (hLip _ _) hp0.le
  have hS5 : Eq ≤ (p / q) ^ q * ((2 * A) ^ ((p - q) / p) * Ep ^ (q / p)) := by
    have hpow0 := Real.rpow_nonneg hpq_pos.le q
    calc Eq ≤ avg (fun e => (p / q) ^ q *
          ((max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ)) ^ (p - q) *
            coneDistFn dS (F (arc e).1) (F (arc e).2) ^ q)) := by
          rw [hEq]
          exact ThmD.avg_mono hS4
      _ = (p / q) ^ q * avg (fun e =>
          (max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ)) ^ (p - q) *
            coneDistFn dS (F (arc e).1) (F (arc e).2) ^ q) := ThmD.avg_const_mul _ _
      _ ≤ (p / q) ^ q * ((avg fun e =>
          (max ((F (arc e).1).1 : ℝ) ((F (arc e).2).1 : ℝ)) ^ p) ^ ((p - q) / p) *
            (avg fun e => coneDistFn dS (F (arc e).1) (F (arc e).2) ^ p) ^ (q / p)) :=
          mul_le_mul_of_nonneg_left hH hpow0
      _ ≤ (p / q) ^ q * ((2 * A) ^ ((p - q) / p) * Ep ^ (q / p)) := by
          apply mul_le_mul_of_nonneg_left _ hpow0
          exact mul_le_mul
            (Real.rpow_le_rpow (Fourier.avg_nonneg fun e => Real.rpow_nonneg
              (le_max_of_le_left (NNReal.coe_nonneg _)) _) hM (div_nonneg hpq0.le hp0.le))
            (Real.rpow_le_rpow (Fourier.avg_nonneg fun e => Real.rpow_nonneg
              (coneDistFn_nonneg dS _ _) _) hD (div_nonneg hq.le hp0.le))
            (Real.rpow_nonneg (Fourier.avg_nonneg fun e => Real.rpow_nonneg
              (coneDistFn_nonneg dS _ _) _) _)
            (Real.rpow_nonneg (by linarith) _)
  -- the chain and absorption
  have h2A : (2 * A) ^ ((p - q) / p) ≤ 2 ^ ((p - q) / p) * Pw ^ ((p - q) / p) := by
    rw [← Real.mul_rpow (by norm_num) hPw0]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (div_nonneg hpq0.le hp0.le)
  have hK0 : 0 ≤ 2 ^ p * 5 ^ (p / 2) * Γ * (p / q) ^ q * 2 ^ ((p - q) / p) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hΓ)
      (Real.rpow_nonneg hpq_pos.le _)) (by positivity)
  have habs : Pw ≤ (2 ^ p * 5 ^ (p / 2) * Γ * (p / q) ^ q * 2 ^ ((p - q) / p)) *
      Ep ^ (1 / (p / q)) * Pw ^ (1 - 1 / (p / q)) := by
    rw [show 1 / (p / q) = q / p by field_simp, show 1 - q / p = (p - q) / p by field_simp]
    have h25 : (0 : ℝ) ≤ 2 ^ p * 5 ^ (p / 2) := by positivity
    calc Pw ≤ 2 ^ p * A := hPwA
      _ ≤ 2 ^ p * B := mul_le_mul_of_nonneg_left hAB (by positivity)
      _ ≤ 2 ^ p * (5 ^ (p / 2) * Pq) := mul_le_mul_of_nonneg_left hS6 (by positivity)
      _ ≤ 2 ^ p * (5 ^ (p / 2) * (Γ * Eq)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS7 (by positivity)) (by positivity)
      _ ≤ 2 ^ p * (5 ^ (p / 2) * (Γ * ((p / q) ^ q * ((2 * A) ^ ((p - q) / p) * Ep ^ (q / p))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hS5 hΓ) (by positivity)) (by positivity)
      _ ≤ 2 ^ p * (5 ^ (p / 2) * (Γ * ((p / q) ^ q *
          ((2 ^ ((p - q) / p) * Pw ^ ((p - q) / p)) * Ep ^ (q / p))))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hΓ
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hpq_pos.le _)
          exact mul_le_mul_of_nonneg_right h2A (Real.rpow_nonneg hEp0 _)
      _ = _ := by ring
  have hres := ThmD.absorb hPw0 hEp0 hK0 hβ1 habs
  refine hres.trans (mul_le_mul_of_nonneg_right ?_ hEp0)
  apply Real.rpow_le_rpow hK0 _ hpq_pos.le
  have h2 : (2 : ℝ) ^ ((p - q) / p) ≤ 2 := by
    calc (2 : ℝ) ^ ((p - q) / p) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp0]; linarith)
      _ = 2 := Real.rpow_one 2
  have h3 : (2 : ℝ) ^ (p + 1) = 2 ^ p * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h3]
  have hc0 : 0 ≤ 2 ^ p * 5 ^ (p / 2) * Γ * (p / q) ^ q :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hΓ)
      (Real.rpow_nonneg hpq_pos.le _)
  nlinarith [mul_le_mul_of_nonneg_left h2 hc0]

end CaseI

/-! ### Theorem 5.13(ii): `p < q` -/

section CaseII

variable {X : Type*} [MetricSpace X] {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
  [Nonempty ι] (arc : ι → V × V) {S : Type*} (dS : S → S → ℝ) (f : V → X) (b : X)
  (F : V → NNReal × S)

omit [Nonempty ι] in
theorem thmF_core_ii {p q Γ : ℝ} (hp : 1 ≤ p) (hpq : p < q) (hΓ : 0 ≤ Γ)
    (hF1 : ∀ v, ((F v).1 : ℝ) = dist b (f v))
    (hcX : avg (fun v => dist (f v) b ^ p) ≤ avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p))
    (hcY : ∀ u, ((F u).1 : ℝ) ≤ avg (fun v => coneDistFn dS (F u) (F v)))
    (hLip : ∀ u v, coneDistFn dS (F u) (F v) ≤ dist (f u) (f v))
    (hP : ∀ g : V → NNReal × S, avg (fun uv : V × V => coneDistFn dS (g uv.1) (g uv.2) ^ q) ≤
      Γ * avg (fun e => coneDistFn dS (g (arc e).1) (g (arc e).2) ^ q)) :
    avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) ≤
      5 ^ (q / 2) * 2 ^ q * (q / p) ^ q * 2 ^ (q / p - 1) * Γ *
        avg (fun e => dist (f (arc e).1) (f (arc e).2) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq' : q ≠ 0 := hq0.ne'
  have hp' : p ≠ 0 := hp0.ne'
  have hqp0 : 0 < q - p := by linarith
  have hqp' : q - p ≠ 0 := hqp0.ne'
  have hβ1 : 1 ≤ q / p := by rw [le_div_iff₀ hp0]; linarith
  have hqp_pos : 0 < q / p := div_pos hq0 hp0
  have hpq_pos : 0 < p / q := div_pos hp0 hq0
  obtain ⟨hAPw, hPwA, hAB⟩ := thmF_common dS f b F hp hF1 hcX hcY
  obtain ⟨Pw, hPw⟩ : ∃ x, x = avg (fun uv : V × V => dist (f uv.1) (f uv.2) ^ p) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ x, x = avg (fun v => ((F v).1 : ℝ) ^ p) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = avg (fun uv : V × V => coneDistFn dS (F uv.1) (F uv.2) ^ p) :=
    ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ x, x = avg (fun e => dist (f (arc e).1) (f (arc e).2) ^ p) := ⟨_, rfl⟩
  rw [← hPw, ← hEp]
  rw [← hPw, ← hA] at hAPw hPwA
  rw [← hA, ← hB] at hAB
  have hA0 : 0 ≤ A := hA ▸ Fourier.avg_nonneg fun v => Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hPw0 : 0 ≤ Pw := hPw ▸ Fourier.avg_nonneg fun uv => Real.rpow_nonneg dist_nonneg _
  have hEp0 : 0 ≤ Ep := hEp ▸ Fourier.avg_nonneg fun e => Real.rpow_nonneg dist_nonneg _
  obtain ⟨Pq, hPq⟩ : ∃ x, x = avg (fun uv : V × V =>
      coneDistFn dS (conePow (p / q) (F uv.1)) (conePow (p / q) (F uv.2)) ^ q) := ⟨_, rfl⟩
  obtain ⟨Eq, hEq⟩ : ∃ x, x = avg (fun e =>
      coneDistFn dS (conePow (p / q) (F (arc e).1)) (conePow (p / q) (F (arc e).2)) ^ q) :=
    ⟨_, rfl⟩
  have hPq0 : 0 ≤ Pq := hPq ▸ Fourier.avg_nonneg fun uv =>
    Real.rpow_nonneg (coneDistFn_nonneg dS _ _) _
  have hS7 : Pq ≤ Γ * Eq := by
    rw [hPq, hEq]
    exact hP fun v => conePow (p / q) (F v)
  have h5 : Real.sqrt 5 ^ q = (5 : ℝ) ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    ring_nf
  -- edges: `Eq ≤ 5^{q/2} E_p` (Lemma 5.14(i) with `a = p/q`)
  have hS4 : Eq ≤ 5 ^ (q / 2) * Ep := by
    rw [hEq, hEp, ← ThmD.avg_const_mul]
    refine ThmD.avg_mono fun e => ?_
    have h := coneDistFn_conePow_le_of_le_one dS (F (arc e).1) (F (arc e).2) hpq_pos
      (by rw [div_le_one hq0]; linarith)
    have h2 := rpow_le_of_le_mul_rpow (coneDistFn_nonneg dS _ _) (Real.sqrt_nonneg 5)
      (coneDistFn_nonneg dS _ _) hq0.le h
    rw [show p / q * q = p by field_simp, h5] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (coneDistFn_nonneg dS _ _) (hLip _ _) hp0.le) (by positivity))
  -- pairs: Lemma 5.14(ii) with `β = q/p`, and Hölder with exponents `q/(q−p)`, `q/p`
  have hgg : ∀ v, conePow (q / p) (conePow (p / q) (F v)) = F v := by
    intro v
    rw [conePow_conePow, show p / q * (q / p) = 1 by field_simp, conePow_one']
  have hpt : ∀ uv : V × V, coneDistFn dS (F uv.1) (F uv.2) ^ p ≤ (q / p) ^ p *
      ((max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ)) ^ (q - p) *
        coneDistFn dS (conePow (p / q) (F uv.1)) (conePow (p / q) (F uv.2)) ^ p) := by
    intro uv
    have h := coneDistFn_conePow_le_of_one_le dS (conePow (p / q) (F uv.1))
      (conePow (p / q) (F uv.2)) hβ1
    rw [hgg, hgg] at h
    have hM0 : 0 ≤ max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ) :=
      le_max_of_le_left (NNReal.coe_nonneg _)
    have h' := Real.rpow_le_rpow (coneDistFn_nonneg dS _ _) h hp0.le
    rw [Real.mul_rpow (mul_nonneg hqp_pos.le (Real.rpow_nonneg hM0 _)) (coneDistFn_nonneg dS _ _),
      Real.mul_rpow hqp_pos.le (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0,
      show (q / p - 1) * p = q - p by field_simp] at h'
    calc _ ≤ _ := h'
      _ = _ := by ring
  have hPQ : (q / (q - p)).HolderConjugate (q / p) := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by rw [lt_div_iff₀ hqp0]; linarith)]
    have h1 : q / (q - p) - 1 = p / (q - p) := by
      field_simp
      ring
    rw [h1, div_div_div_cancel_right₀ hqp']
  have hH := ThmD.avg_mul_le_holder
    (a := fun uv : V × V =>
      (max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ)) ^ (q - p))
    (b := fun uv : V × V =>
      coneDistFn dS (conePow (p / q) (F uv.1)) (conePow (p / q) (F uv.2)) ^ p)
    (fun uv => Real.rpow_nonneg (le_max_of_le_left (NNReal.coe_nonneg _)) _)
    (fun uv => Real.rpow_nonneg (coneDistFn_nonneg dS _ _) _) hPQ
  have ha : ∀ uv : V × V,
      ((max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ)) ^ (q - p)) ^
        (q / (q - p)) =
      (max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ)) ^ q := by
    intro uv
    rw [← Real.rpow_mul (le_max_of_le_left (NNReal.coe_nonneg _))]
    congr 1
    field_simp
  have hb : ∀ uv : V × V,
      (coneDistFn dS (conePow (p / q) (F uv.1)) (conePow (p / q) (F uv.2)) ^ p) ^ (q / p) =
      coneDistFn dS (conePow (p / q) (F uv.1)) (conePow (p / q) (F uv.2)) ^ q := by
    intro uv
    rw [← Real.rpow_mul (coneDistFn_nonneg dS _ _)]
    congr 1
    field_simp
  simp only [ha, hb] at hH
  rw [show 1 / (q / (q - p)) = (q - p) / q by field_simp, show 1 / (q / p) = p / q by field_simp]
    at hH
  have hM : avg (fun uv : V × V =>
      (max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ)) ^ q) ≤
      2 * A := by
    have hc : ∀ v, (((conePow (p / q) (F v)).1 : ℝ)) ^ q = ((F v).1 : ℝ) ^ p := by
      intro v
      show (((F v).1 ^ (p / q) : NNReal) : ℝ) ^ q = _
      rw [NNReal.coe_rpow, ← Real.rpow_mul (NNReal.coe_nonneg _), show p / q * q = p by field_simp]
    calc _ ≤ avg (fun uv : V × V => ((F uv.1).1 : ℝ) ^ p + ((F uv.2).1 : ℝ) ^ p) := by
          refine ThmD.avg_mono fun uv => ?_
          rw [← hc, ← hc]
          exact max_rpow_le (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      _ = 2 * A := by
          rw [ThmD.avg_add, avg_fst (fun v => ((F v).1 : ℝ) ^ p),
            avg_snd (fun v => ((F v).1 : ℝ) ^ p), ← hA]
          ring
  have hS5 : B ≤ (q / p) ^ p * ((2 * A) ^ ((q - p) / q) * Pq ^ (p / q)) := by
    have hpow0 := Real.rpow_nonneg hqp_pos.le p
    calc B ≤ avg (fun uv : V × V => (q / p) ^ p *
          ((max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ)) ^ (q - p) *
            coneDistFn dS (conePow (p / q) (F uv.1)) (conePow (p / q) (F uv.2)) ^ p)) := by
          rw [hB]
          exact ThmD.avg_mono hpt
      _ = (q / p) ^ p * avg (fun uv : V × V =>
          (max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ)) ^ (q - p) *
            coneDistFn dS (conePow (p / q) (F uv.1)) (conePow (p / q) (F uv.2)) ^ p) :=
          ThmD.avg_const_mul _ _
      _ ≤ (q / p) ^ p * ((avg fun uv : V × V =>
          (max (((conePow (p / q) (F uv.1)).1 : ℝ)) ((conePow (p / q) (F uv.2)).1 : ℝ)) ^ q) ^
            ((q - p) / q) * Pq ^ (p / q)) := by
          rw [hPq]
          exact mul_le_mul_of_nonneg_left hH hpow0
      _ ≤ (q / p) ^ p * ((2 * A) ^ ((q - p) / q) * Pq ^ (p / q)) := by
          apply mul_le_mul_of_nonneg_left _ hpow0
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Fourier.avg_nonneg fun uv => Real.rpow_nonneg
              (le_max_of_le_left (NNReal.coe_nonneg _)) _) hM (div_nonneg hqp0.le hq0.le))
            (Real.rpow_nonneg hPq0 _)
  -- the chain and absorption
  have h2A : (2 * A) ^ ((q - p) / q) ≤ 2 ^ ((q - p) / q) * Pw ^ ((q - p) / q) := by
    rw [← Real.mul_rpow (by norm_num) hPw0]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (div_nonneg hqp0.le hq0.le)
  have hK0 : 0 ≤ 2 ^ p * (q / p) ^ p * 2 ^ ((q - p) / q) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hqp_pos.le _)) (by positivity)
  have habs : Pw ≤ (2 ^ p * (q / p) ^ p * 2 ^ ((q - p) / q)) *
      Pq ^ (1 / (q / p)) * Pw ^ (1 - 1 / (q / p)) := by
    rw [show 1 / (q / p) = p / q by field_simp, show 1 - p / q = (q - p) / q by field_simp]
    calc Pw ≤ 2 ^ p * A := hPwA
      _ ≤ 2 ^ p * B := mul_le_mul_of_nonneg_left hAB (by positivity)
      _ ≤ 2 ^ p * ((q / p) ^ p * ((2 * A) ^ ((q - p) / q) * Pq ^ (p / q))) :=
          mul_le_mul_of_nonneg_left hS5 (by positivity)
      _ ≤ 2 ^ p * ((q / p) ^ p * ((2 ^ ((q - p) / q) * Pw ^ ((q - p) / q)) * Pq ^ (p / q))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hqp_pos.le _)
          exact mul_le_mul_of_nonneg_right h2A (Real.rpow_nonneg hPq0 _)
      _ = _ := by ring
  have hres := ThmD.absorb hPw0 hPq0 hK0 hβ1 habs
  have hKeq : (2 ^ p * (q / p) ^ p * 2 ^ ((q - p) / q)) ^ (q / p) =
      2 ^ q * (q / p) ^ q * 2 ^ (q / p - 1) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hqp_pos.le _)) (by positivity),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hqp_pos.le _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul hqp_pos.le, ← Real.rpow_mul (by norm_num)]
    congr 2
    · congr 1
      field_simp
    · congr 1
      field_simp
    · field_simp
  rw [hKeq] at hres
  calc Pw ≤ 2 ^ q * (q / p) ^ q * 2 ^ (q / p - 1) * Pq := hres
    _ ≤ 2 ^ q * (q / p) ^ q * 2 ^ (q / p - 1) * (Γ * (5 ^ (q / 2) * Ep)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg hqp_pos.le _)) (by positivity))
        exact hS7.trans (mul_le_mul_of_nonneg_left hS4 hΓ)
    _ = _ := by ring

end CaseII

/-! ### From real bounds to `γ_p`, and back -/

section GammaP

variable {V ι X : Type*} (arc : ι → V × V) (d : X → X → ℝ) (p : ℝ)

/-- A real bound for every map bounds `γ_p`. -/
theorem gammaArcP_le_of_forall {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : V → X, avg (fun uv : V × V => d (f uv.1) (f uv.2) ^ p) ≤
      C * avg (fun e => d (f (arc e).1) (f (arc e).2) ^ p)) :
    gammaArcP p arc d ≤ ENNReal.ofReal C := by
  apply sInf_le
  intro f
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h f)

/-- The `p`-Poincaré inequality holds at `γ_p` itself (the infimum is attained), if `γ_p < ∞`. -/
theorem pairP_le_of_gammaArcP (hnn : ∀ x y, 0 ≤ d x y) (hfin : gammaArcP p arc d ≠ ⊤)
    (f : V → X) :
    avg (fun uv : V × V => d (f uv.1) (f uv.2) ^ p) ≤
      (gammaArcP p arc d).toReal * avg (fun e => d (f (arc e).1) (f (arc e).2) ^ p) := by
  set P := avg (fun uv : V × V => d (f uv.1) (f uv.2) ^ p) with hP
  set E := avg (fun e => d (f (arc e).1) (f (arc e).2) ^ p) with hE
  have hP0 : 0 ≤ P := Fourier.avg_nonneg fun uv => Real.rpow_nonneg (hnn _ _) _
  have hE0 : 0 ≤ E := Fourier.avg_nonneg fun e => Real.rpow_nonneg (hnn _ _) _
  by_contra hlt
  push Not at hlt
  have hγ : gammaArcP p arc d = ENNReal.ofReal (gammaArcP p arc d).toReal :=
    (ENNReal.ofReal_toReal hfin).symm
  set c := (gammaArcP p arc d).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  rcases hE0.lt_or_eq with hEpos | hE'
  · have hlt' : gammaArcP p arc d < ENNReal.ofReal (P / E) := by
      rw [hγ, ENNReal.ofReal_lt_ofReal_iff (div_pos (by nlinarith) hEpos), lt_div_iff₀ hEpos]
      linarith
    obtain ⟨γ, hγS, hγlt⟩ := sInf_lt_iff.1 hlt'
    have h1 : ENNReal.ofReal P ≤ γ * ENNReal.ofReal E := hγS f
    have h2 : ENNReal.ofReal E * γ < ENNReal.ofReal E * ENNReal.ofReal (P / E) :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hEpos).ne' ENNReal.ofReal_ne_top hγlt
    rw [← ENNReal.ofReal_mul hE0, mul_div_cancel₀ _ hEpos.ne', mul_comm] at h2
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  · rw [← hE', mul_zero] at hlt
    obtain ⟨γ, hγS, -⟩ := sInf_lt_iff.1 (lt_top_iff_ne_top.2 hfin)
    have h1 : ENNReal.ofReal P ≤ γ * ENNReal.ofReal E := hγS f
    rw [← hE', ENNReal.ofReal_zero, mul_zero] at h1
    exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 hlt))

end GammaP

end PaperIII.Bplus
