import PaperIII.Statements.Sec5
/-!
# Lemma 5.5 (rank tail, main.tex l.546–552)

For uniform `A ∈ M_m(F_q)` and `1 ≤ s ≤ m`, `Pr(rank A ≤ m − s) ≤ C_q q^{−s²}`, with
`C_q = ∏_{i ≥ 1} (1 − q^{−i})^{−1} ≤ 3.47`; and `Pr(rank A ≥ m − 1) > 1/2`.

Proof. Instead of counting `s`-dimensional subspaces (the paper's q-binomial), double-count the
pairs `(A, v)` with `v = (v_1, …, v_s)` linearly independent and `A v_i = 0`:
* for fixed independent `v` there are `q^{m(m−s)}` such `A` (`card_annihilator`);
* for `A` of rank `≤ m − s` there are at least `∏_{i<s} (q^s − q^i)` such `v`, the independent
  `s`-tuples of `ker A` (`card_li_in_ker_ge`, from Mathlib's `card_linearIndependent`);
* there are `∏_{i<s} (q^m − q^i) ≤ q^{ms}` independent `s`-tuples.
Hence `#{rank ≤ m − s} · ∏_{i<s}(q^s − q^i) ≤ q^{m²}`, and
`∏_{i<s}(q^s − q^i) = q^{s²} ∏_{j<s}(1 − q^{−(j+1)}) ≥ q^{s²}/C_q`.
For `C_2 ≤ 3.47`: the partial products of `∏(1 − 2^{−(i+1)})` are at least
`∏_{i<10}(1 − 2^{−(i+1)}) · (1 − 2^{−10}) ≥ 1/3.47`.
-/

namespace PaperIII

namespace L3

open Finset Module Matrix

/-! ### The constant `C_q` -/

/-- `x_i = q^{−(i+1)}`. -/
noncomputable def cqX (q : ℝ) (i : ℕ) : ℝ := (q ^ (i + 1))⁻¹

/-- The factor `(1 − q^{−(i+1)})^{−1}` of `C_q`. -/
noncomputable def cqF (q : ℝ) (i : ℕ) : ℝ := (1 - cqX q i)⁻¹

theorem Cq_eq_tprod (q : ℕ) : Cq q = ∏' i : ℕ, cqF q i := by
  unfold Cq cqF cqX
  refine tprod_congr fun i => ?_
  have : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [_root_.zpow_neg, this, zpow_natCast]

section Constant

variable {q : ℝ} (hq : 2 ≤ q)
include hq

theorem cqX_pos (i : ℕ) : 0 < cqX q i := by
  unfold cqX
  have : 0 < q := by linarith
  positivity

theorem cqX_le_half_pow (i : ℕ) : cqX q i ≤ (1 / 2) ^ (i + 1) := by
  unfold cqX
  rw [_root_.one_div_pow, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq _)

theorem cqX_le_half (i : ℕ) : cqX q i ≤ 1 / 2 := by
  refine (cqX_le_half_pow hq i).trans ?_
  calc (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := pow_one _

theorem one_le_cqF (i : ℕ) : 1 ≤ cqF q i := by
  unfold cqF
  have h1 := cqX_pos hq i
  have h2 := cqX_le_half hq i
  rw [one_le_inv₀ (by linarith)]
  linarith

theorem cqF_pos (i : ℕ) : 0 < cqF q i := lt_of_lt_of_le one_pos (one_le_cqF hq i)

theorem log_cqF_nonneg (i : ℕ) : 0 ≤ Real.log (cqF q i) := Real.log_nonneg (one_le_cqF hq i)

theorem log_cqF_le (i : ℕ) : Real.log (cqF q i) ≤ (1 / 2) ^ i := by
  have h1 := Real.log_le_sub_one_of_pos (cqF_pos hq i)
  have hx := cqX_pos hq i
  have hx2 := cqX_le_half hq i
  have hxp := cqX_le_half_pow hq i
  have hsub : cqF q i - 1 = cqX q i / (1 - cqX q i) := by
    unfold cqF
    have hne : 1 - cqX q i ≠ 0 := by linarith
    field_simp
    ring
  have hle : cqX q i / (1 - cqX q i) ≤ 2 * cqX q i := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have : 2 * (1 / 2 : ℝ) ^ (i + 1) = (1 / 2) ^ i := by
    rw [pow_succ]
    ring
  linarith

theorem summable_log_cqF : Summable fun i => Real.log (cqF q i) :=
  Summable.of_nonneg_of_le (fun i => log_cqF_nonneg hq i) (fun i => log_cqF_le hq i)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem tprod_cqF_eq : ∏' i, cqF q i = Real.exp (∑' i, Real.log (cqF q i)) :=
  (Real.hasProd_of_hasSum_log (fun i => cqF_pos hq i) (summable_log_cqF hq).hasSum).tprod_eq

theorem prod_cqF_eq_exp (s : ℕ) :
    ∏ i ∈ range s, cqF q i = Real.exp (∑ i ∈ range s, Real.log (cqF q i)) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (Real.exp_log (cqF_pos hq i)).symm

/-- Partial products are bounded by `C_q`. -/
theorem prod_cqF_le_tprod (s : ℕ) : ∏ i ∈ range s, cqF q i ≤ ∏' i, cqF q i := by
  rw [tprod_cqF_eq hq, prod_cqF_eq_exp hq]
  exact Real.exp_le_exp.mpr
    ((summable_log_cqF hq).sum_le_tsum _ (fun i _ => log_cqF_nonneg hq i))

/-- A bound on all partial products bounds `C_q`. -/
theorem tprod_cqF_le (B : ℝ) (hB : ∀ M, ∏ i ∈ range M, cqF q i ≤ B) : ∏' i, cqF q i ≤ B := by
  have hBpos : 0 < B := lt_of_lt_of_le one_pos (by simpa using hB 0)
  rw [tprod_cqF_eq hq, ← Real.exp_log hBpos]
  refine Real.exp_le_exp.mpr (Real.tsum_le_of_sum_range_le (fun i => log_cqF_nonneg hq i) ?_)
  intro M
  rw [← Real.log_prod (fun i _ => (cqF_pos hq i).ne')]
  exact Real.log_le_log (Finset.prod_pos fun i _ => cqF_pos hq i) (hB M)

theorem cqF_le_cqF_two (i : ℕ) : cqF q i ≤ cqF 2 i := by
  unfold cqF
  have h2 : cqX q i ≤ cqX 2 i := by
    unfold cqX
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq _)
  have h3 := cqX_le_half (le_refl (2 : ℝ)) i
  exact inv_anti₀ (by linarith) (by linarith)

end Constant

/-- `∏_{i ∈ [N, M)} (1 − 2^{−(i+1)}) ≥ 1 − 2^{−N} + 2^{−M}` for `N ≤ M`. -/
theorem prod_Ico_one_sub_ge (N : ℕ) :
    ∀ M, N ≤ M → 1 - (1 / 2 : ℝ) ^ N + (1 / 2) ^ M ≤ ∏ i ∈ Ico N M, (1 - cqX 2 i) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    rw [Finset.prod_Ico_succ_top hNM]
    have hx : cqX 2 M = (1 / 2) ^ (M + 1) := by
      unfold cqX
      rw [_root_.one_div_pow, one_div]
    rw [hx]
    have hN : (1 / 2 : ℝ) ^ M ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hNM
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ (M + 1) := by positivity
    have hle : (1 / 2 : ℝ) ^ (M + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsucc : (1 / 2 : ℝ) ^ (M + 1) = (1 / 2) ^ M / 2 := by rw [pow_succ]; ring
    have hP : 1 - (1 / 2 : ℝ) ^ N + (1 / 2) ^ M ≤ 1 := by linarith
    have hP0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ N + (1 / 2) ^ M := by
      have : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
      linarith
    calc 1 - (1 / 2 : ℝ) ^ N + (1 / 2) ^ (M + 1)
        ≤ (1 - (1 / 2) ^ N + (1 / 2) ^ M) * (1 - (1 / 2) ^ (M + 1)) := by
          rw [hsucc]
          nlinarith
      _ ≤ (∏ i ∈ Ico N M, (1 - cqX 2 i)) * (1 - (1 / 2) ^ (M + 1)) := by
          apply mul_le_mul_of_nonneg_right ih
          linarith

theorem one_sub_cqX_two_nonneg (i : ℕ) : 0 ≤ 1 - cqX 2 i := by
  have := cqX_le_half (le_refl (2 : ℝ)) i
  linarith

theorem one_sub_cqX_two_le_one (i : ℕ) : 1 - cqX 2 i ≤ 1 := by
  have := cqX_pos (le_refl (2 : ℝ)) i
  linarith

/-- All partial products of `∏ (1 − 2^{−(i+1)})` are at least `1/3.47`. -/
theorem prod_range_one_sub_ge (M : ℕ) : 1 / 3.47 ≤ ∏ i ∈ range M, (1 - cqX 2 i) := by
  have hsplit1 : ∏ i ∈ range (M + 10), (1 - cqX 2 i) ≤ ∏ i ∈ range M, (1 - cqX 2 i) := by
    rw [← Finset.prod_range_mul_prod_Ico _ (show M ≤ M + 10 by omega)]
    apply mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => one_sub_cqX_two_nonneg i)
    exact Finset.prod_le_one₀ (fun i _ => one_sub_cqX_two_nonneg i)
      (fun i _ => one_sub_cqX_two_le_one i)
  have hsplit2 : ∏ i ∈ range (M + 10), (1 - cqX 2 i) =
      (∏ i ∈ range 10, (1 - cqX 2 i)) * ∏ i ∈ Ico 10 (M + 10), (1 - cqX 2 i) :=
    (Finset.prod_range_mul_prod_Ico _ (by omega)).symm
  have htail := prod_Ico_one_sub_ge 10 (M + 10) (by omega)
  have h10 : ∏ i ∈ range 10, (1 - cqX 2 i) =
      10414855105976475 / 36028797018963968 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, cqX]
    norm_num
  have htail' : 1 - (1 / 2 : ℝ) ^ 10 ≤ ∏ i ∈ Ico 10 (M + 10), (1 - cqX 2 i) := by
    have : (0 : ℝ) ≤ (1 / 2) ^ (M + 10) := by positivity
    linarith
  calc (1 / 3.47 : ℝ) ≤ (10414855105976475 / 36028797018963968) * (1 - (1 / 2) ^ 10) := by
        norm_num
    _ ≤ (∏ i ∈ range 10, (1 - cqX 2 i)) * ∏ i ∈ Ico 10 (M + 10), (1 - cqX 2 i) := by
        rw [h10]
        exact mul_le_mul_of_nonneg_left htail' (by norm_num)
    _ = ∏ i ∈ range (M + 10), (1 - cqX 2 i) := hsplit2.symm
    _ ≤ ∏ i ∈ range M, (1 - cqX 2 i) := hsplit1

/-- `C_q ≤ C_2 ≤ 3.47` for `q ≥ 2`. -/
theorem tprod_cqF_le_347 {q : ℝ} (hq : 2 ≤ q) : ∏' i, cqF q i ≤ 3.47 := by
  apply tprod_cqF_le hq
  intro M
  have hpos : 0 < ∏ i ∈ range M, (1 - cqX 2 i) :=
    lt_of_lt_of_le (by norm_num) (prod_range_one_sub_ge M)
  calc ∏ i ∈ range M, cqF q i ≤ ∏ i ∈ range M, cqF 2 i :=
        Finset.prod_le_prod₀ (fun i _ => (cqF_pos hq i).le) (fun i _ => cqF_le_cqF_two hq i)
    _ = (∏ i ∈ range M, (1 - cqX 2 i))⁻¹ := by
        unfold cqF
        rw [Finset.prod_inv_distrib]
    _ ≤ 3.47 := by
        rw [inv_le_comm₀ hpos (by norm_num)]
        have := prod_range_one_sub_ge M
        rw [one_div] at this
        exact this

/-! ### Counting -/

section Counting

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `A ↦ (A v_i)_i`. -/
def evalAt {m s : ℕ} (v : Fin s → Fin m → F) :
    Matrix (Fin m) (Fin m) F →ₗ[F] (Fin s → Fin m → F) where
  toFun A i := A *ᵥ v i
  map_add' A B := by
    ext i
    simp [Matrix.add_mulVec]
  map_smul' c A := by
    ext i
    simp [Matrix.smul_mulVec]

omit [Fintype F] [DecidableEq F] in
theorem evalAt_surjective {m s : ℕ} (v : Fin s → Fin m → F) (hv : LinearIndependent F v) :
    Function.Surjective (evalAt v) := by
  intro w
  have hL : LinearMap.ker (Fintype.linearCombination F v) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination F v) hL
  refine ⟨LinearMap.toMatrix' (Fintype.linearCombination F w ∘ₗ φ), ?_⟩
  ext i : 1
  change LinearMap.toMatrix' (Fintype.linearCombination F w ∘ₗ φ) *ᵥ v i = w i
  rw [LinearMap.toMatrix'_mulVec]
  have hvi : v i = Fintype.linearCombination F v (Pi.single i 1) := by simp
  rw [hvi, LinearMap.comp_apply, ← LinearMap.comp_apply φ, hφ, LinearMap.id_apply]
  simp

omit [DecidableEq F] in
/-- The matrices killing `s` independent vectors: `q^{m(m−s)}` of them. -/
theorem card_annihilator {m s : ℕ} (hs : s ≤ m) (v : Fin s → Fin m → F)
    (hv : LinearIndependent F v) :
    Nat.card {A : Matrix (Fin m) (Fin m) F // ∀ i, A *ᵥ v i = 0} =
      Fintype.card F ^ (m * (m - s)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalAt v)
  rw [LinearMap.range_eq_top.mpr (evalAt_surjective v hv), finrank_top, Module.finrank_matrix,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_fin_fun,
    Fintype.card_fin, smul_eq_mul, Fintype.card_fin] at hrn
  simp only [Module.finrank_self, mul_one] at hrn
  have hker : finrank F (LinearMap.ker (evalAt v)) = m * (m - s) := by
    rw [Nat.mul_sub]
    have : s * m ≤ m * m := Nat.mul_le_mul_right m hs
    rw [mul_comm s m] at hrn this
    omega
  have hcongr : Nat.card {A : Matrix (Fin m) (Fin m) F // ∀ i, A *ᵥ v i = 0} =
      Nat.card (LinearMap.ker (evalAt v)) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun A => ?_
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      exact h i
    · intro h i
      exact congrFun h i
  rw [hcongr, Module.natCard_eq_pow_finrank (K := F), hker, Nat.card_eq_fintype_card]

omit [DecidableEq F] in
/-- If `rank A ≤ m − s`, then `ker A` contains at least `∏_{i<s}(q^s − q^i)` independent
`s`-tuples. -/
theorem card_li_in_ker_ge {m s : ℕ} (A : Matrix (Fin m) (Fin m) F) (hA : A.rank ≤ m - s)
    (hs : s ≤ m) :
    ∏ i : Fin s, (Fintype.card F ^ s - Fintype.card F ^ (i : ℕ)) ≤
      Nat.card {v : Fin s → Fin m → F // LinearIndependent F v ∧ ∀ i, A *ᵥ v i = 0} := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  set K := LinearMap.ker A.mulVecLin
  have hK : s ≤ finrank F K := by
    have : A.rank = finrank F (LinearMap.range A.mulVecLin) := rfl
    omega
  have hcard := card_linearIndependent (K := F) (V := K) hK
  let φ : {w : Fin s → K // LinearIndependent F w} →
      {v : Fin s → Fin m → F // LinearIndependent F v ∧ ∀ i, A *ᵥ v i = 0} :=
    fun w => ⟨fun i => (w.1 i : Fin m → F), w.2.map' K.subtype (Submodule.ker_subtype K),
      fun i => by
        rw [← Matrix.mulVecLin_apply]
        exact LinearMap.mem_ker.mp (w.1 i).2⟩
  have hφ : Function.Injective φ := by
    intro w₁ w₂ h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val h) i
  have hle := Nat.card_le_card_of_injective φ hφ
  rw [hcard] at hle
  refine le_trans ?_ hle
  apply Finset.prod_le_prod
  intro i _
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right Fintype.card_pos hK) _

open Classical in
/-- **Double counting.** `#{A : rank A ≤ m − s} · ∏_{i<s}(q^s − q^i) ≤ q^{m²}`. -/
theorem card_rank_le_mul_le {m s : ℕ} (hs : s ≤ m) :
    (univ.filter fun A : Matrix (Fin m) (Fin m) F => A.rank ≤ m - s).card *
        ∏ i : Fin s, (Fintype.card F ^ s - Fintype.card F ^ (i : ℕ)) ≤
      Fintype.card F ^ (m * m) := by
  set q := Fintype.card F with hqdef
  let r : Matrix (Fin m) (Fin m) F → (Fin s → Fin m → F) → Prop :=
    fun A v => LinearIndependent F v ∧ ∀ i, A *ᵥ v i = 0
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Matrix (Fin m) (Fin m) F)))
    (t := (univ : Finset (Fin s → Fin m → F))) r
  have hR : ∀ v : Fin s → Fin m → F, ((univ : Finset (Matrix (Fin m) (Fin m) F)).bipartiteBelow
      r v).card = if LinearIndependent F v then q ^ (m * (m - s)) else 0 := by
    intro v
    split_ifs with hv
    · rw [← card_annihilator hs v hv, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext A
      simp [Finset.bipartiteBelow, r, hv]
    · rw [Finset.card_eq_zero]
      ext A
      simp [Finset.bipartiteBelow, r, hv]
  have hLI : (univ.filter fun v : Fin s → Fin m → F => LinearIndependent F v).card =
      ∏ i : Fin s, (q ^ m - q ^ (i : ℕ)) := by
    have := card_linearIndependent (K := F) (V := Fin m → F) (k := s) (by simpa using hs)
    rw [Module.finrank_fin_fun] at this
    rw [← this, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hPm : ∏ i : Fin s, (q ^ m - q ^ (i : ℕ)) ≤ q ^ (m * s) := by
    calc ∏ i : Fin s, (q ^ m - q ^ (i : ℕ)) ≤ ∏ _i : Fin s, q ^ m :=
          Finset.prod_le_prod (fun i _ => Nat.sub_le _ _)
      _ = q ^ (m * s) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  have hRHS : ∑ v ∈ (univ : Finset (Fin s → Fin m → F)),
      ((univ : Finset (Matrix (Fin m) (Fin m) F)).bipartiteBelow r v).card ≤ q ^ (m * m) := by
    simp_rw [hR]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hLI]
    calc (∏ i : Fin s, (q ^ m - q ^ (i : ℕ))) * q ^ (m * (m - s))
        ≤ q ^ (m * s) * q ^ (m * (m - s)) := Nat.mul_le_mul_right _ hPm
      _ = q ^ (m * m) := by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hs]
  have hL : ∀ A ∈ univ.filter (fun A : Matrix (Fin m) (Fin m) F => A.rank ≤ m - s),
      ∏ i : Fin s, (q ^ s - q ^ (i : ℕ)) ≤ ((univ : Finset (Fin s → Fin m → F)).bipartiteAbove
        r A).card := by
    intro A hA
    rw [Finset.mem_filter] at hA
    have := card_li_in_ker_ge A hA.2 hs
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    convert this using 2
    ext v
    simp [Finset.bipartiteAbove, r]
  calc (univ.filter fun A : Matrix (Fin m) (Fin m) F => A.rank ≤ m - s).card *
        ∏ i : Fin s, (q ^ s - q ^ (i : ℕ))
      = ∑ A ∈ univ.filter (fun A : Matrix (Fin m) (Fin m) F => A.rank ≤ m - s),
          ∏ i : Fin s, (q ^ s - q ^ (i : ℕ)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ A ∈ univ.filter (fun A : Matrix (Fin m) (Fin m) F => A.rank ≤ m - s),
          ((univ : Finset (Fin s → Fin m → F)).bipartiteAbove r A).card :=
        Finset.sum_le_sum hL
    _ ≤ ∑ A ∈ (univ : Finset (Matrix (Fin m) (Fin m) F)),
          ((univ : Finset (Fin s → Fin m → F)).bipartiteAbove r A).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ q ^ (m * m) := by rw [hdc]; exact hRHS

/-- `∏_{i<s}(q^s − q^i) = q^{s²} ∏_{j<s}(1 − q^{−(j+1)})` (in `ℝ`). -/
theorem prod_pow_sub_eq (q : ℝ) (hq : 0 < q) (s : ℕ) :
    ∏ i : Fin s, (q ^ s - q ^ (i : ℕ)) = q ^ (s * s) * ∏ j ∈ range s, (1 - cqX q j) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ s - q ^ i) s]
  rw [← Finset.prod_range_reflect (fun j => 1 - cqX q j) s]
  have hpow : q ^ (s * s) = ∏ _j ∈ range s, q ^ s := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : s - 1 - j + 1 = s - j := by omega
  have h2 : q ^ s = q ^ (s - j) * q ^ j := by
    rw [← pow_add]
    congr 1
    omega
  simp only [cqX, h1]
  rw [h2]
  have : q ^ (s - j) ≠ 0 := pow_ne_zero _ hq.ne'
  field_simp

end Counting

end L3

open L3 Finset in
/-- **Lemma 5.5** (main.tex l.546–547). -/
theorem lem_ranktail : stmt_lem_ranktail := by
  intro F _ _
  classical
  set q := Fintype.card F with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := by linarith
  have hC : Cq q = ∏' i, cqF q i := Cq_eq_tprod q
  have hCnn : 0 ≤ Cq q := by
    rw [hC]
    exact le_trans (by norm_num) (prod_cqF_le_tprod hq2 0)
  have part1 : ∀ m s : ℕ, 1 ≤ s → s ≤ m →
      probRankLE F m (m - s) ≤ Cq q * (q : ℝ) ^ (-((s : ℤ) ^ 2)) := by
    intro m s _ hs
    have hcount := card_rank_le_mul_le (F := F) hs
    set P := ∏ j ∈ range s, (1 - cqX (q : ℝ) j) with hP
    set Pi := ∏ j ∈ range s, cqF (q : ℝ) j with hPi
    have hPs : ((∏ i : Fin s, (q ^ s - q ^ (i : ℕ)) : ℕ) : ℝ) = (q : ℝ) ^ (s * s) * P := by
      rw [Nat.cast_prod, ← prod_pow_sub_eq (q : ℝ) hqpos s]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega : (i : ℕ) ≤ s))]
      push_cast
      ring
    have hPpos : 0 < P := Finset.prod_pos fun j _ => by
      have := cqX_le_half hq2 j
      linarith
    have hinv : P * Pi = 1 := by
      rw [hP, hPi, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      unfold cqF
      have := cqX_le_half hq2 j
      exact mul_inv_cancel₀ (by linarith)
    have hPiP : P⁻¹ = Pi := inv_eq_of_mul_eq_one_right hinv
    have hpart : Pi ≤ ∏' i, cqF (q : ℝ) i := prod_cqF_le_tprod hq2 s
    unfold probRankLE
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card, ← hqdef]
    set X : ℝ := ((univ.filter fun A : Matrix (Fin m) (Fin m) F => A.rank ≤ m - s).card : ℝ)
      with hXdef
    have hX : X * ((q : ℝ) ^ (s * s) * P) ≤ (q : ℝ) ^ (m * m) := by
      rw [← hPs, hXdef]
      exact_mod_cast hcount
    have hQs : 0 < (q : ℝ) ^ (s * s) := by positivity
    have hQm : 0 < (q : ℝ) ^ (m * m) := by positivity
    have hXle : X ≤ (q : ℝ) ^ (m * m) * ((q : ℝ) ^ (s * s))⁻¹ * Pi := by
      rw [← hPiP, show (q : ℝ) ^ (m * m) * ((q : ℝ) ^ (s * s))⁻¹ * P⁻¹ =
        (q : ℝ) ^ (m * m) / ((q : ℝ) ^ (s * s) * P) by field_simp]
      rw [le_div_iff₀ (by positivity)]
      exact hX
    rw [zpow_neg, show ((s : ℤ) ^ 2) = ((s * s : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hC,
      div_le_iff₀ hQm]
    calc X ≤ (q : ℝ) ^ (m * m) * ((q : ℝ) ^ (s * s))⁻¹ * Pi := hXle
      _ ≤ (q : ℝ) ^ (m * m) * ((q : ℝ) ^ (s * s))⁻¹ * ∏' i, cqF (q : ℝ) i := by
          gcongr
      _ = (∏' i, cqF (q : ℝ) i) * ((q : ℝ) ^ (s * s))⁻¹ * (q : ℝ) ^ (m * m) := by ring
  have part2 : Cq q ≤ 3.47 := by
    rw [hC]
    exact tprod_cqF_le_347 hq2
  refine ⟨part1, part2, ?_⟩
  intro m
  have hcardM : Fintype.card (Matrix (Fin m) (Fin m) F) = q ^ (m * m) := by
    rw [Module.card_eq_pow_finrank (K := F), Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h0 : m - 1 = 0 := by omega
    rw [h0]
    unfold probRankGE
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.filter_true_of_mem (fun A _ => Nat.zero_le _), Finset.card_univ, hcardM,
      Nat.card_eq_fintype_card, ← hqdef]
    push_cast
    rw [div_self (by positivity)]
    norm_num
  · have h1 := part1 m 2 (by norm_num) hm
    have hcompl : (univ.filter fun A : Matrix (Fin m) (Fin m) F => m - 1 ≤ A.rank).card +
        (univ.filter fun A : Matrix (Fin m) (Fin m) F => A.rank ≤ m - 2).card = q ^ (m * m) := by
      rw [← hcardM, ← Finset.card_univ,
        ← Finset.card_filter_add_card_filter_not (s := univ)
          (fun A : Matrix (Fin m) (Fin m) F => m - 1 ≤ A.rank)]
      congr 2
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      omega
    have hge : probRankGE F m (m - 1) = 1 - probRankLE F m (m - 2) := by
      unfold probRankGE probRankLE
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hqdef]
      have hQ : (0 : ℝ) < (q : ℝ) ^ (m * m) := by positivity
      have hc : ((univ.filter fun A : Matrix (Fin m) (Fin m) F => m - 1 ≤ A.rank).card : ℝ) =
          (q : ℝ) ^ (m * m) -
            (univ.filter fun A : Matrix (Fin m) (Fin m) F => A.rank ≤ m - 2).card := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hcompl
        push_cast at this
        linarith
      rw [hc]
      field_simp
    have hq4 : (q : ℝ) ^ (-((2 : ℕ) : ℤ) ^ 2) ≤ 1 / 16 := by
      rw [zpow_neg, show (((2 : ℕ) : ℤ) ^ 2) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, one_div]
      apply inv_anti₀ (by norm_num)
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hq2 4
    rw [hge]
    have : Cq q * (q : ℝ) ^ (-((2 : ℕ) : ℤ) ^ 2) ≤ 3.47 * (1 / 16) := by
      apply mul_le_mul part2 hq4 (by positivity) (by norm_num)
    have h1' : probRankLE F m (m - 2) ≤ Cq q * (q : ℝ) ^ (-((2 : ℕ) : ℤ) ^ 2) := by
      simpa using h1
    have hlt : probRankLE F m (m - 2) < 1 / 2 :=
      lt_of_le_of_lt (h1'.trans this) (by norm_num)
    linarith

end PaperIII
