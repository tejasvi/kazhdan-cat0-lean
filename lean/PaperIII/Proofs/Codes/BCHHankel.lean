import PaperIII.Proofs.Codes.Schur
/-!
# Hankel matrices of syndromes (algebra for Proposition 6.10(c))

For `s : Fin t → K` ("odd syndromes" `S_1, S_3, …, S_{2t−1}`), `synExt s m` extends them by
`S_{2m} = S_m²` (char 2). `hank s = (S_{a+b+1})_{a,b<t}`.

* `polyExt`: the same recursion in `K[X_0, …, X_{t−1}]`; `totalDegree (polyExt m) ≤ m`;
* `exists_det_hank_ne_zero`: `det (hank s) ≠ 0` at the syndromes of `t` distinct nonzero nodes
  (`H = Wᵀ diag(β) W`, `W` Vandermonde);
* `card_det_hank_eq_zero_le`: Schwartz–Zippel, `#{s : det hank s = 0} ≤ t(2t−1) q^{t−1}`.
-/

namespace PaperIII

open scoped BigOperators
open Finset

namespace BCH

variable {K : Type*} [Field K] {t : ℕ}

/-- `S_m` from the odd syndromes: `S_{2l+1} = s_l`, `S_{2m} = S_m²`. -/
def synExt (s : Fin t → K) (m : ℕ) : K :=
  if hm : m = 0 then 0
  else if m % 2 = 1 then (if hl : m / 2 < t then s ⟨m / 2, hl⟩ else 0)
  else synExt s (m / 2) ^ 2
termination_by m
decreasing_by omega

lemma synExt_odd (s : Fin t → K) {m : ℕ} (hm : m % 2 = 1) (hl : m / 2 < t) :
    synExt s m = s ⟨m / 2, hl⟩ := by
  rw [synExt]
  simp [hm, hl, show m ≠ 0 by omega]

lemma synExt_even (s : Fin t → K) {m : ℕ} (hm0 : m ≠ 0) (hm : m % 2 = 0) :
    synExt s m = synExt s (m / 2) ^ 2 := by
  rw [synExt]
  simp [hm0, hm]

lemma synExt_at_zero (s : Fin t → K) : synExt s 0 = 0 := by
  rw [synExt]; simp

lemma synExt_odd_out (s : Fin t → K) {m : ℕ} (hm : m % 2 = 1) (hl : ¬ m / 2 < t) :
    synExt s m = 0 := by
  rw [synExt]
  simp [hm, hl, show m ≠ 0 by omega]

/-- The polynomial version of `synExt`. -/
noncomputable def polyExt (t : ℕ) (m : ℕ) : MvPolynomial (Fin t) K :=
  if hm : m = 0 then 0
  else if m % 2 = 1 then (if hl : m / 2 < t then MvPolynomial.X ⟨m / 2, hl⟩ else 0)
  else polyExt t (m / 2) ^ 2
termination_by m
decreasing_by omega

lemma eval_polyExt (s : Fin t → K) (m : ℕ) :
    MvPolynomial.eval s (polyExt (K := K) t m) = synExt s m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [polyExt, synExt]
    by_cases hm : m = 0
    · simp [hm]
    by_cases hodd : m % 2 = 1
    · by_cases hl : m / 2 < t
      · simp [hm, hodd, hl]
      · simp [hm, hodd, hl]
    · simp only [hm, hodd, dite_false, ite_false, map_pow]
      rw [ih (m / 2) (by omega)]

lemma totalDegree_polyExt (m : ℕ) : (polyExt (K := K) t m).totalDegree ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [polyExt]
    by_cases hm : m = 0
    · simp [hm]
    by_cases hodd : m % 2 = 1
    · by_cases hl : m / 2 < t
      · simp only [hm, hodd, hl, dite_false, ite_true, dite_true]
        rw [MvPolynomial.totalDegree_X]; omega
      · simp [hm, hodd, hl]
    · simp only [hm, hodd, dite_false, ite_false]
      calc (polyExt t (m / 2) ^ 2).totalDegree ≤ 2 * (polyExt (K := K) t (m / 2)).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
        _ ≤ 2 * (m / 2) := Nat.mul_le_mul_left _ (ih (m / 2) (by omega))
        _ ≤ m := by omega

/-- `synExt` agrees with any `S` satisfying the two recursions on `[1, 2t−1]`. -/
lemma synExt_eq_of (s : Fin t → K) (S : ℕ → K) (hodd : ∀ l : Fin t, S (2 * l + 1) = s l)
    (heven : ∀ m, 1 ≤ m → 2 * m ≤ 2 * t - 1 → S (2 * m) = S m ^ 2) :
    ∀ m, 1 ≤ m → m ≤ 2 * t - 1 → synExt s m = S m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm1 hmt
    by_cases ho : m % 2 = 1
    · have hl : m / 2 < t := by omega
      rw [synExt_odd s ho hl, ← hodd ⟨m / 2, hl⟩]
      congr 1; simp; omega
    · have he : m % 2 = 0 := by omega
      rw [synExt_even s (by omega) he, ih (m / 2) (by omega) (by omega) (by omega)]
      have : m = 2 * (m / 2) := by omega
      conv_rhs => rw [this]
      rw [heven (m / 2) (by omega) (by omega)]

/-- `synExt` is additive in characteristic `2`. -/
lemma synExt_add [CharP K 2] (s s' : Fin t → K) (m : ℕ) :
    synExt (s + s') m = synExt s m + synExt s' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m = 0
    · subst hm; rw [synExt_at_zero, synExt_at_zero, synExt_at_zero, add_zero]
    by_cases hodd : m % 2 = 1
    · by_cases hl : m / 2 < t
      · rw [synExt_odd _ hodd hl, synExt_odd _ hodd hl, synExt_odd _ hodd hl, Pi.add_apply]
      · rw [synExt_odd_out _ hodd hl, synExt_odd_out _ hodd hl, synExt_odd_out _ hodd hl,
          add_zero]
    · have he : m % 2 = 0 := by omega
      rw [synExt_even _ hm he, synExt_even _ hm he, synExt_even _ hm he, ih (m / 2) (by omega),
        add_pow_char]

lemma synExt_zero (m : ℕ) : synExt (0 : Fin t → K) m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [synExt]
    by_cases hm : m = 0
    · simp [hm]
    by_cases hodd : m % 2 = 1
    · by_cases hl : m / 2 < t <;> simp [hm, hodd, hl]
    · simp only [hm, hodd, dite_false, ite_false]
      rw [ih (m / 2) (by omega)]; simp

/-- The Hankel matrix `(S_{a+b+1})_{a,b}`. -/
def hank (s : Fin t → K) : Matrix (Fin t) (Fin t) K := fun a b => synExt s (a + b + 1)

/-- The polynomial Hankel matrix. -/
noncomputable def hankP (t : ℕ) : Matrix (Fin t) (Fin t) (MvPolynomial (Fin t) K) :=
  fun a b => polyExt t (a + b + 1)

lemma eval_det_hankP (s : Fin t → K) :
    MvPolynomial.eval s (hankP (K := K) t).det = (hank s).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [hankP, hank, RingHom.mapMatrix_apply, eval_polyExt]

lemma totalDegree_det_hankP : (hankP (K := K) t).det.totalDegree ≤ t * (2 * t - 1) := by
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hε : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin t) K)).totalDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, MvPolynomial.totalDegree_neg]
  rw [hε, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, ((hankP (K := K) t) (σ i) i).totalDegree ≤ ∑ _i : Fin t, (2 * t - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (totalDegree_polyExt _).trans ?_
        have h1 := (σ i).2
        have h2 := i.2
        omega
    _ = t * (2 * t - 1) := by simp

/-! ### Nonvanishing of `det (hank s)` -/

/-- `H = Wᵀ diag(β) W` for the syndromes of nodes `β`. -/
lemma hank_eq_of_nodes [CharP K 2] (β : Fin t → K) :
    hank (fun l : Fin t => ∑ k, β k ^ (2 * (l : ℕ) + 1)) =
      (Matrix.vandermonde β).transpose * Matrix.diagonal β * Matrix.vandermonde β := by
  ext a b
  have hS : ∀ m, 1 ≤ m → m ≤ 2 * t - 1 →
      synExt (fun l : Fin t => ∑ k, β k ^ (2 * (l : ℕ) + 1)) m = ∑ k, β k ^ m := by
    apply synExt_eq_of
    · intro l; rfl
    · intro m _ _
      rw [sum_pow_char]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  rw [hank, hS _ (by omega) (by have := a.2; have := b.2; omega)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma exists_det_hank_ne_zero [Fintype K] [CharP K 2] (ht : t < Fintype.card K) :
    ∃ s : Fin t → K, (hank s).det ≠ 0 := by
  classical
  -- `t` distinct nonzero nodes
  have hcard : Fintype.card (Fin t) ≤ Fintype.card Kˣ := by
    rw [Fintype.card_fin, Fintype.card_units]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let β : Fin t → K := fun l => (f l : K)
  have hinj : Function.Injective β := fun a b h => f.injective (Units.ext h)
  refine ⟨fun l => ∑ k, β k ^ (2 * (l : ℕ) + 1), ?_⟩
  rw [hank_eq_of_nodes, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  have hV : (Matrix.vandermonde β).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  have hP : ∏ i, β i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (f i).ne_zero
  exact mul_ne_zero (mul_ne_zero hV hP) hV

/-! ### Schwartz–Zippel -/

/-- `#{s : det hank s = 0} · q ≤ t(2t−1) · q^t`. -/
lemma card_det_hank_eq_zero_le [Fintype K] [DecidableEq K] [CharP K 2]
    (ht : t < Fintype.card K) :
    ((Finset.univ.filter fun s : Fin t → K => (hank s).det = 0).card : ℝ) *
        (Fintype.card K : ℝ) ≤ (t * (2 * t - 1) : ℕ) * (Fintype.card K : ℝ) ^ t := by
  classical
  have hP : (hankP (K := K) t).det ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_det_hank_ne_zero (K := K) ht
    intro h
    apply hs
    rw [← eval_det_hankP, h, map_zero]
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hP (Finset.univ : Finset K)
  have hfilter : (Finset.univ.filter fun s : Fin t → K => (hank s).det = 0) =
      ((Fintype.piFinset fun _ => (Finset.univ : Finset K)).filter
        fun f => MvPolynomial.eval f (hankP (K := K) t).det = 0) := by
    ext s
    simp [eval_det_hankP]
  rw [hfilter]
  have hq : (0 : ℚ≥0) < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]; exact_mod_cast Fintype.card_pos
  have hdeg := totalDegree_det_hankP (K := K) (t := t)
  rw [div_le_div_iff₀ (by positivity) hq] at hSZ
  have hSZ' : (((Fintype.piFinset fun _ => (Finset.univ : Finset K)).filter
        fun f => MvPolynomial.eval f (hankP (K := K) t).det = 0).card : ℚ≥0) *
        (Fintype.card K : ℚ≥0) ≤ ((t * (2 * t - 1) : ℕ) : ℚ≥0) * (Fintype.card K : ℚ≥0) ^ t := by
    rw [Finset.card_univ] at hSZ
    refine hSZ.trans ?_
    gcongr
  exact_mod_cast hSZ'

end BCH

end PaperIII
