import PaperIII.Statements.Sec5
import PaperIII.Statements.Sec6a
/-!
# Library L4: Fourier analysis on finite abelian groups

For a finite abelian group `A` (written additively) and a finite family `s : I → A`, the
Poincaré constant `γ_H(Cay(A, s)) = gammaHCayAdd s` is computed from additive characters:

* `le_gammaHCayAdd_of_char`: for one character `ψ` with `λ_ψ < 1`,
  `1/(1 − λ_ψ) ≤ γ_H`, where `λ_ψ = 𝔼_i Re ψ(s_i)` (`eig s ψ`) is the eigenvalue of the
  normalised adjacency operator at `ψ` (its real part, for a non-symmetric family);
* `gammaHCayAdd_le_of_chars`: for a family of characters `χ : J → AddChar A ℂ` satisfying the
  dual orthogonality relation `∑_j χ_j(x) = |A|·[x = 0]` and containing the trivial character
  `χ_{j₀} = 1`, if `γ (1 − λ_j) ≥ 1` for all `j ≠ j₀` then `γ_H ≤ γ` (Plancherel);
* `gammaHCayAdd_eq_of_chars`: hence `γ_H = 1/(1 − λ₂)` with `λ₂ = max_{j ≠ j₀} λ_j`
  (main.tex l.201).
-/

namespace PaperIII

open scoped BigOperators ENNReal ComplexConjugate
open Finset

namespace Fourier

/-! ### Averages as finite sums -/

lemma avg_eq_sum {α : Type*} [Fintype α] (f : α → ℝ) :
    avg f = (∑ a, f a) / (Fintype.card α : ℝ) := by
  rw [avg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

lemma avg_nonneg {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  unfold avg
  exact div_nonneg (finsum_nonneg hf) (Nat.cast_nonneg _)

/-! ### Lower and upper bounds for `γ` -/

section General

variable {V ι X : Type*}

lemma pairEnergy_nonneg (d : X → X → ℝ) (f : V → X) : 0 ≤ pairEnergy d f :=
  avg_nonneg fun _ => sq_nonneg _

lemma arcEnergy_nonneg (arc : ι → V × V) (d : X → X → ℝ) (f : V → X) :
    0 ≤ arcEnergy arc d f :=
  avg_nonneg fun _ => sq_nonneg _

/-- Two test maps `g, h`: `(P(g) + P(h)) / (E(g) + E(h)) ≤ γ`. -/
lemma le_gammaArc_two (arc : ι → V × V) (d : X → X → ℝ) (g h : V → X)
    (hpos : 0 < arcEnergy arc d g + arcEnergy arc d h) :
    ENNReal.ofReal ((pairEnergy d g + pairEnergy d h) / (arcEnergy arc d g + arcEnergy arc d h))
      ≤ gammaArc arc d := by
  apply le_sInf
  intro γ hγ
  have h1 : ENNReal.ofReal (pairEnergy d g) ≤ γ * ENNReal.ofReal (arcEnergy arc d g) := hγ g
  have h2 : ENNReal.ofReal (pairEnergy d h) ≤ γ * ENNReal.ofReal (arcEnergy arc d h) := hγ h
  have hsum : ENNReal.ofReal (pairEnergy d g + pairEnergy d h) ≤
      γ * ENNReal.ofReal (arcEnergy arc d g + arcEnergy arc d h) := by
    rw [ENNReal.ofReal_add (pairEnergy_nonneg _ _) (pairEnergy_nonneg _ _),
      ENNReal.ofReal_add (arcEnergy_nonneg _ _ _) (arcEnergy_nonneg _ _ _), mul_add]
    exact add_le_add h1 h2
  rw [ENNReal.ofReal_div_of_pos hpos]
  exact ENNReal.div_le_of_le_mul hsum

/-- If `P(f) ≤ γ E(f)` for all `f` then `γ(G, X) ≤ γ`. -/
lemma gammaArc_le_of (arc : ι → V × V) (d : X → X → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (h : ∀ f : V → X, pairEnergy d f ≤ γ * arcEnergy arc d f) :
    gammaArc arc d ≤ ENNReal.ofReal γ := by
  apply sInf_le
  intro f
  rw [← ENNReal.ofReal_mul hγ]
  exact ENNReal.ofReal_le_ofReal (h f)

/-- On a one-point vertex set every Poincaré constant vanishes. -/
lemma gammaArc_eq_zero_of_subsingleton [Subsingleton V] (arc : ι → V × V) (d : X → X → ℝ)
    (hd : ∀ x, d x x = 0) : gammaArc arc d = 0 := by
  have h := gammaArc_le_of arc d 0 le_rfl fun f => by
    have : pairEnergy d f = 0 := by
      unfold pairEnergy avg
      rw [finsum_eq_zero_of_forall_eq_zero fun uv => by
        rw [Subsingleton.elim uv.1 uv.2, hd]; ring]
      simp
    rw [this, zero_mul]
  rw [ENNReal.ofReal_zero] at h
  exact le_antisymm h bot_le

end General

/-! ### Characters -/

section Chars

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]

/-- The (real part of the) eigenvalue of the normalised adjacency operator of `Cay(A, s)` at the
character `ψ`: `λ_ψ = 𝔼_i Re ψ(s_i)`. -/
noncomputable def eig (s : I → A) (ψ : AddChar A ℂ) : ℝ :=
  (∑ i, (ψ (s i)).re) / (Fintype.card I : ℝ)

lemma normSq_char (ψ : AddChar A ℂ) (a : A) : Complex.normSq (ψ a) = 1 := by
  rw [Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow]

lemma re_char_le_one (ψ : AddChar A ℂ) (a : A) : (ψ a).re ≤ 1 := by
  have := Complex.re_le_norm (ψ a)
  rwa [AddChar.norm_apply] at this

lemma eig_le_one [Nonempty I] (s : I → A) (ψ : AddChar A ℂ) : eig s ψ ≤ 1 := by
  unfold eig
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  calc ∑ i, (ψ (s i)).re ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ => re_char_le_one ψ _
    _ = Fintype.card I := by simp

lemma eig_one [Nonempty I] (s : I → A) : eig s (1 : AddChar A ℂ) = 1 := by
  unfold eig
  simp only [AddChar.one_apply, Complex.one_re, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- Real and imaginary parts of a complex test function. -/
lemma pair_re_add_im (f : A → ℂ) :
    pairEnergy realDist (fun a => (f a).re) + pairEnergy realDist (fun a => (f a).im) =
      (∑ uv : A × A, Complex.normSq (f uv.1 - f uv.2)) / (Fintype.card (A × A) : ℝ) := by
  simp only [pairEnergy, avg_eq_sum, realDist, sq_abs, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma arc_re_add_im (s : I → A) (f : A → ℂ) :
    arcEnergy (cayArcAdd s) realDist (fun a => (f a).re) +
        arcEnergy (cayArcAdd s) realDist (fun a => (f a).im) =
      (∑ e : A × I, Complex.normSq (f e.1 - f (e.1 + s e.2))) / (Fintype.card (A × I) : ℝ) := by
  simp only [arcEnergy, cayArcAdd, avg_eq_sum, realDist, sq_abs, ← add_div,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- **Lower bound from one character**: `1/(1 − λ_ψ) ≤ γ_H(Cay(A,s))` when `λ_ψ < 1`. -/
theorem le_gammaHCayAdd_of_char [Nonempty I] (s : I → A) (ψ : AddChar A ℂ)
    (hlt : eig s ψ < 1) :
    ENNReal.ofReal (1 / (1 - eig s ψ)) ≤ gammaHCayAdd s := by
  have hψ : ψ ≠ 1 := by
    rintro rfl
    rw [eig_one] at hlt
    exact lt_irrefl _ hlt
  have hsum : ∑ a, ψ a = 0 := AddChar.sum_eq_zero_of_ne_one hψ
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  -- pair energy of `ψ` is `2`
  have hpair : (∑ uv : A × A, Complex.normSq (ψ uv.1 - ψ uv.2)) =
      2 * (Fintype.card A : ℝ) ^ 2 := by
    have e1 : ∀ uv : A × A, Complex.normSq (ψ uv.1 - ψ uv.2) =
        2 - 2 * (ψ uv.1 * conj (ψ uv.2)).re := by
      intro uv
      rw [Complex.normSq_sub, normSq_char, normSq_char]
      ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, nsmul_eq_mul, ← Finset.mul_sum, ← Complex.re_sum]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← map_sum, hsum, map_zero, mul_zero,
      Finset.sum_const_zero, Complex.zero_re]
    push_cast
    ring
  -- arc energy of `ψ` is `2 (1 − λ)`
  have harc : (∑ e : A × I, Complex.normSq (ψ e.1 - ψ (e.1 + s e.2))) =
      (Fintype.card A : ℝ) * ((Fintype.card I : ℝ) * (2 - 2 * eig s ψ)) := by
    have e1 : ∀ e : A × I, Complex.normSq (ψ e.1 - ψ (e.1 + s e.2)) =
        2 - 2 * (ψ (s e.2)).re := by
      intro e
      rw [AddChar.map_add_eq_mul, show ψ e.1 - ψ e.1 * ψ (s e.2) = ψ e.1 * (1 - ψ (s e.2)) by ring,
        Complex.normSq_mul, normSq_char, one_mul, Complex.normSq_sub, normSq_char,
        Complex.normSq_one, one_mul, Complex.conj_re]
      ring
    simp only [e1]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold eig
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hlam : 0 < 1 - eig s ψ := by linarith
  have hpos : 0 < arcEnergy (cayArcAdd s) realDist (fun a => (ψ a).re) +
      arcEnergy (cayArcAdd s) realDist (fun a => (ψ a).im) := by
    rw [arc_re_add_im, harc, Fintype.card_prod]
    push_cast
    have : (0 : ℝ) < 2 - 2 * eig s ψ := by linarith
    positivity
  have key := le_gammaArc_two (cayArcAdd s) realDist (fun a => (ψ a).re) (fun a => (ψ a).im) hpos
  rw [pair_re_add_im, arc_re_add_im, hpair, harc, Fintype.card_prod, Fintype.card_prod] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  have h1 : (Fintype.card A : ℝ) ≠ 0 := hA.ne'
  have h2 : (Fintype.card I : ℝ) ≠ 0 := hI.ne'
  have h3 : (1 - eig s ψ) ≠ 0 := hlam.ne'
  push_cast
  field_simp

/-! ### Plancherel and the upper bound -/

variable [DecidableEq A] {J : Type*} [Fintype J]

/-- Unnormalised Fourier coefficient `f̂(j) = ∑_a f(a) χ_j(−a)` of a real function. -/
noncomputable def fhat (χ : J → AddChar A ℂ) (f : A → ℝ) (j : J) : ℂ :=
  ∑ a, (f a : ℂ) * χ j (-a)

lemma conj_fhat (χ : J → AddChar A ℂ) (f : A → ℝ) (j : J) :
    conj (fhat χ f j) = ∑ b, (f b : ℂ) * χ j b := by
  simp only [fhat, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← AddChar.map_neg_eq_conj, neg_neg]

/-- The basic identity: `∑_j |f̂(j)|² χ_j(x) = |A| ∑_b f(b + x) f(b)`. -/
lemma sum_normSq_fhat_mul (χ : J → AddChar A ℂ)
    (hdual : ∀ x : A, ∑ j, χ j x = if x = 0 then (Fintype.card A : ℂ) else 0)
    (f : A → ℝ) (x : A) :
    ∑ j, fhat χ f j * conj (fhat χ f j) * χ j x =
      (Fintype.card A : ℂ) * ∑ b, (f (b + x) : ℂ) * f b := by
  have expand : ∀ j, fhat χ f j * conj (fhat χ f j) * χ j x =
      ∑ a, ∑ b, ((f a : ℂ) * f b) * χ j (-a + b + x) := by
    intro j
    rw [conj_fhat, fhat, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  simp only [expand]
  rw [Finset.sum_comm]
  have step : ∀ a, ∑ j, ∑ b, ((f a : ℂ) * f b) * χ j (-a + b + x) =
      ∑ b, ((f a : ℂ) * f b) * (if -a + b + x = 0 then (Fintype.card A : ℂ) else 0) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, hdual]
  simp only [step]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : ∀ a, (-a + b + x = 0) ↔ (b + x = a) := by
    intro a
    rw [add_assoc, neg_add_eq_zero, eq_comm]
  simp only [hc, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Real form of the basic identity. -/
lemma sum_normSq_fhat_re (χ : J → AddChar A ℂ)
    (hdual : ∀ x : A, ∑ j, χ j x = if x = 0 then (Fintype.card A : ℂ) else 0)
    (f : A → ℝ) (x : A) :
    ∑ j, Complex.normSq (fhat χ f j) * (χ j x).re =
      (Fintype.card A : ℝ) * ∑ b, f (b + x) * f b := by
  have h := congrArg Complex.re (sum_normSq_fhat_mul χ hdual f x)
  simp only [Complex.mul_conj, Complex.re_sum, Complex.re_ofReal_mul] at h
  rw [h]
  have : ((Fintype.card A : ℂ) * ∑ b, (f (b + x) : ℂ) * f b) =
      (((Fintype.card A : ℝ) * ∑ b, f (b + x) * f b : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

/-- **Upper bound (Plancherel).** -/
theorem gammaHCayAdd_le_of_chars [Nonempty I] (s : I → A) (χ : J → AddChar A ℂ) (j₀ : J)
    (hj₀ : χ j₀ = 1)
    (hdual : ∀ x : A, ∑ j, χ j x = if x = 0 then (Fintype.card A : ℂ) else 0)
    (γ : ℝ) (hγ : 0 ≤ γ) (hj : ∀ j, j ≠ j₀ → 1 ≤ γ * (1 - eig s (χ j))) :
    gammaHCayAdd s ≤ ENNReal.ofReal γ := by
  classical
  apply gammaArc_le_of _ _ γ hγ
  intro f
  set nsq : J → ℝ := fun j => Complex.normSq (fhat χ f j) with hnsq
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  -- `|A| ∑ f² = ∑_j |f̂_j|²`
  have h0 : ∑ j, nsq j = (Fintype.card A : ℝ) * ∑ b, f b ^ 2 := by
    have := sum_normSq_fhat_re χ hdual f 0
    simp only [AddChar.map_zero_eq_one, Complex.one_re, mul_one, add_zero] at this
    rw [this]
    simp only [sq]
  -- `|f̂_{j₀}|² = (∑ f)²`
  have hj0 : nsq j₀ = (∑ a, f a) ^ 2 := by
    simp only [hnsq, fhat, hj₀, AddChar.one_apply, mul_one]
    rw [← Complex.ofReal_sum, Complex.normSq_ofReal, sq]
  -- pair energy
  have hpair : pairEnergy realDist f =
      2 * (∑ j, nsq j - nsq j₀) / (Fintype.card A : ℝ) ^ 2 := by
    rw [pairEnergy, avg_eq_sum, Fintype.card_prod, Fintype.sum_prod_type]
    simp only [realDist, sq_abs]
    have e : ∑ u, ∑ v, (f u - f v) ^ 2 =
        2 * ((Fintype.card A : ℝ) * ∑ a, f a ^ 2) - 2 * (∑ a, f a) ^ 2 := by
      have a1 : ∑ u : A, ∑ _v : A, f u ^ 2 = (Fintype.card A : ℝ) * ∑ a, f a ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      have a2 : ∑ _u : A, ∑ v : A, f v ^ 2 = (Fintype.card A : ℝ) * ∑ a, f a ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have a3 : ∑ u, ∑ v, f u * f v = (∑ a, f a) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      calc ∑ u, ∑ v, (f u - f v) ^ 2
          = ∑ u, ∑ v, (f u ^ 2 + f v ^ 2 - 2 * (f u * f v)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            ring
        _ = ∑ u : A, ∑ _v : A, f u ^ 2 + ∑ _u : A, ∑ v : A, f v ^ 2 -
              2 * ∑ u, ∑ v, f u * f v := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = _ := by rw [a1, a2, a3]; ring
    rw [e, h0, hj0]
    push_cast
    ring
  -- arc energy
  have harc : arcEnergy (cayArcAdd s) realDist f =
      2 * (∑ j, nsq j * (1 - eig s (χ j))) / (Fintype.card A : ℝ) ^ 2 := by
    rw [arcEnergy, avg_eq_sum, Fintype.card_prod, Fintype.sum_prod_type_right]
    simp only [cayArcAdd, realDist, sq_abs]
    have e : ∀ i, ∑ a, (f a - f (a + s i)) ^ 2 =
        2 * ∑ a, f a ^ 2 - 2 * ∑ a, f (a + s i) * f a := by
      intro i
      have e1 : ∀ a, (f a - f (a + s i)) ^ 2 =
          f a ^ 2 + f (a + s i) ^ 2 - 2 * (f (a + s i) * f a) := by
        intro a; ring
      have shift : ∑ a, f (a + s i) ^ 2 = ∑ a, f a ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight (s i)) _ _ fun a => rfl
      simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, shift, ← Finset.mul_sum]
      ring
    simp only [e]
    have e2 : ∀ i, (Fintype.card A : ℝ) * (2 * ∑ a, f a ^ 2 - 2 * ∑ a, f (a + s i) * f a) =
        2 * ∑ j, nsq j * (1 - (χ j (s i)).re) := by
      intro i
      rw [mul_sub, ← mul_assoc, mul_comm (Fintype.card A : ℝ) 2, mul_assoc, ← h0,
        mul_left_comm, ← sum_normSq_fhat_re χ hdual f (s i)]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum, hnsq]
    have e3 : ∑ i, (2 * ∑ a, f a ^ 2 - 2 * ∑ a, f (a + s i) * f a) =
        (∑ i, 2 * ∑ j, nsq j * (1 - (χ j (s i)).re)) / (Fintype.card A : ℝ) := by
      rw [eq_div_iff hA.ne', Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, e2]
    rw [e3]
    have e4 : ∑ i, 2 * ∑ j, nsq j * (1 - (χ j (s i)).re) =
        (Fintype.card I : ℝ) * (2 * ∑ j, nsq j * (1 - eig s (χ j))) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      unfold eig
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [e4]
    push_cast
    field_simp
  rw [hpair, harc]
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  have hnn : ∀ j, 0 ≤ nsq j := fun j => Complex.normSq_nonneg _
  have hle : ∀ j, 0 ≤ 1 - eig s (χ j) := fun j => by linarith [eig_le_one s (χ j)]
  calc 2 * (∑ j, nsq j - nsq j₀)
      = 2 * ∑ j ∈ Finset.univ.erase j₀, nsq j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; ring
    _ ≤ 2 * ∑ j ∈ Finset.univ.erase j₀, γ * (nsq j * (1 - eig s (χ j))) := by
        gcongr with j hjm
        have := hj j (Finset.ne_of_mem_erase hjm)
        nlinarith [mul_nonneg (hnn j) (sub_nonneg.mpr this)]
    _ ≤ 2 * ∑ j, γ * (nsq j * (1 - eig s (χ j))) := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j₀ Finset.univ)
          (f := fun j => γ * (nsq j * (1 - eig s (χ j))))
          (fun j _ _ => mul_nonneg hγ (mul_nonneg (hnn j) (hle j)))
        linarith
    _ = γ * (2 * ∑ j, nsq j * (1 - eig s (χ j))) := by rw [← Finset.mul_sum]; ring

/-- **`γ_H = 1/(1 − λ₂)`** for an abelian Cayley graph, given a complete family of characters
(dual orthogonality) and a character `χ_{j₁}` attaining `λ₂ = max_{j ≠ j₀} λ_j < 1`. -/
theorem gammaHCayAdd_eq_of_chars [Nonempty I] (s : I → A) (χ : J → AddChar A ℂ) (j₀ : J)
    (hj₀ : χ j₀ = 1)
    (hdual : ∀ x : A, ∑ j, χ j x = if x = 0 then (Fintype.card A : ℂ) else 0)
    (j₁ : J) (hj₁ : eig s (χ j₁) < 1) (hmax : ∀ j, j ≠ j₀ → eig s (χ j) ≤ eig s (χ j₁)) :
    gammaHCayAdd s = ENNReal.ofReal (1 / (1 - eig s (χ j₁))) := by
  have hpos : 0 < 1 - eig s (χ j₁) := by linarith
  refine le_antisymm ?_ (le_gammaHCayAdd_of_char s (χ j₁) hj₁)
  refine gammaHCayAdd_le_of_chars s χ j₀ hj₀ hdual _ (by positivity) fun j hj => ?_
  have := hmax j hj
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

end Chars

end Fourier

end PaperIII
