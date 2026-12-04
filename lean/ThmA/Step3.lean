import Mathlib

/-!
# Theorem A, Step 3: the weight of the Helly relators

Paper (`paper_arxiv/main.tex`, proof of Theorem 3.5 = `thm:A`, Step 3):

  H_{R_n}(τ₀) ≤ ∑_T ∑_{(t_1,…,t_m) ∈ T^m} τ₀^{D(t_1)+⋯+D(t_m)} = ∑_T (∑_{t∈T} τ₀^{D(t)})^m
            ≤ 2^{|Ŝ_n|} ((n+1) τ₀^{e_n})^{m_n} ≤ 2^{-n-5},

where `T` ranges over subsets of `Ŝ_n` with `|T| ≤ n+1`, every `t ∈ Ŝ_n` has `D(t) ≥ e_n`,
`(n+1) τ₀^{e_n} ≤ 1/2` and `m_n ≥ |Ŝ_n| + n + 5`; and `∑_{n ≥ 1} 2^{-n-5} = 2^{-5}`.
-/

namespace ThmA

open Finset

/-- **Tuple identity** (Step 3, middle equality):
`∑_{(t_1,…,t_m) ∈ T^m} τ^{D(t_1)+⋯+D(t_m)} = (∑_{t∈T} τ^{D(t)})^m`.
Tuples `(t_1,…,t_m) ∈ T^m` are functions `Fin m → α` with all values in `T`
(`Fintype.piFinset fun _ => T`). -/
theorem tuple_sum_eq {α : Type*} (T : Finset α) (D : α → ℕ) (τ : ℝ) (m : ℕ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin m => T), τ ^ (∑ i, D (t i))
      = (∑ t ∈ T, τ ^ D t) ^ m := by
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- Each inner sum is at most `1/2`: `∑_{t∈T} τ^{D t} ≤ |T| τ^e ≤ (n+1) τ^e ≤ 1/2`. -/
theorem inner_sum_le_half {α : Type*} (T : Finset α) (D : α → ℕ) (e n : ℕ) (τ : ℝ)
    (hD : ∀ t ∈ T, e ≤ D t) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hT : T.card ≤ n + 1)
    (he : ((n : ℝ) + 1) * τ ^ e ≤ 1 / 2) :
    ∑ t ∈ T, τ ^ D t ≤ 1 / 2 := by
  calc ∑ t ∈ T, τ ^ D t ≤ ∑ _t ∈ T, τ ^ e :=
        Finset.sum_le_sum fun t ht => pow_le_pow_of_le_one hτ0 hτ1 (hD t ht)
    _ = (T.card : ℝ) * τ ^ e := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * τ ^ e := by
        have : (T.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hT
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hτ0 e)
    _ ≤ 1 / 2 := he

/-- The middle bound of Step 3:
`∑_{T ⊆ S, |T| ≤ n+1} (∑_{t∈T} τ^{D t})^m ≤ 2^{|S|} (1/2)^m`. -/
theorem step3_sum_le_two_pow_mul {α : Type*} (S : Finset α) (D : α → ℕ) (e n m : ℕ) (τ : ℝ)
    (hD : ∀ t ∈ S, e ≤ D t) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (he : ((n : ℝ) + 1) * τ ^ e ≤ 1 / 2) :
    ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (∑ t ∈ T, τ ^ D t) ^ m
      ≤ (2 : ℝ) ^ S.card * (1 / 2) ^ m := by
  calc ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (∑ t ∈ T, τ ^ D t) ^ m
        ≤ ∑ _T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (1 / 2 : ℝ) ^ m := by
          refine Finset.sum_le_sum fun T hT => ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => pow_nonneg hτ0 _)
            (inner_sum_le_half T D e n τ (fun t ht => hD t (hT.1 ht)) hτ0 hτ1 hT.2 he) m
      _ = ((S.powerset.filter (fun T => T.card ≤ n + 1)).card : ℝ) * (1 / 2) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ S.card * (1 / 2) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (S.powerset.filter (fun T => T.card ≤ n + 1)).card ≤ S.powerset.card :=
            Finset.card_filter_le _ _
          rw [Finset.card_powerset] at h1
          exact_mod_cast h1

/-- **Target L2 (Step 3 weight bound, abstract form).** Let `S` be a finite set,
`D : α → ℕ` with `D t ≥ e` for `t ∈ S`, `0 < τ < 1` with `(n+1) τ^e ≤ 1/2`, and
`m ≥ |S| + n + 5`. Then
`∑_{T ⊆ S, |T| ≤ n+1} (∑_{t∈T} τ^{D t})^m ≤ 2^{-(n+5)}`. -/
theorem step3_weight_bound {α : Type*} (S : Finset α) (D : α → ℕ) (e n m : ℕ) (τ : ℝ)
    (hD : ∀ t ∈ S, e ≤ D t) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (he : ((n : ℝ) + 1) * τ ^ e ≤ 1 / 2) (hm : S.card + n + 5 ≤ m) :
    ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (∑ t ∈ T, τ ^ D t) ^ m
      ≤ (2 : ℝ) ^ (-((n : ℤ) + 5)) := by
  have hz : (2 : ℝ) ^ (-((n : ℤ) + 5)) = (1 / 2) ^ (n + 5) := by
    rw [show ((n : ℤ) + 5) = ((n + 5 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      one_div, inv_pow]
  rw [hz]
  calc ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (∑ t ∈ T, τ ^ D t) ^ m
        ≤ (2 : ℝ) ^ S.card * (1 / 2) ^ m :=
          step3_sum_le_two_pow_mul S D e n m τ hD hτ0.le hτ1.le he
      _ ≤ (2 : ℝ) ^ S.card * (1 / 2) ^ (S.card + (n + 5)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 2) ^ (n + 5) := by
          rw [pow_add, ← mul_assoc, ← mul_pow]
          norm_num

/-- `∑_{n ≥ 1} 2^{-(n+5)} = 1/32`, in `HasSum` form (the index `n ≥ 1` is written `k + 1`,
`k : ℕ`). -/
theorem hasSum_two_zpow_neg :
    HasSum (fun k : ℕ => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 5))) (1 / 32) := by
  have h : (fun k : ℕ => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 5)))
      = fun k : ℕ => (1 / 64 : ℝ) * (1 / 2) ^ k := by
    funext k
    rw [show (((k + 1 : ℕ) : ℤ) + 5) = ((k + 6 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_add, mul_inv, one_div (2 : ℝ), inv_pow]
    norm_num
    ring
  rw [h]
  have := (hasSum_geometric_two).mul_left (1 / 64 : ℝ)
  convert this using 1
  norm_num

/-- `∑_{n ≥ 1} 2^{-(n+5)} = 1/32` (the paper's `2^{-5}`), as a `tsum`. -/
theorem tsum_two_zpow_neg :
    ∑' k : ℕ, (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 5)) = 1 / 32 :=
  hasSum_two_zpow_neg.tsum_eq

/-- The same sum indexed by the subtype `{n : ℕ // 1 ≤ n}`. -/
theorem tsum_Ici_two_zpow_neg :
    ∑' n : {n : ℕ // 1 ≤ n}, (2 : ℝ) ^ (-((n : ℕ) + 5 : ℤ)) = 1 / 32 := by
  let e : ℕ ≃ {n : ℕ // 1 ≤ n} :=
    { toFun := fun k => ⟨k + 1, by omega⟩
      invFun := fun n => n.1 - 1
      left_inv := fun k => by simp
      right_inv := fun n => by ext; simp; omega }
  rw [← e.tsum_eq]
  simpa [e] using tsum_two_zpow_neg

/-- Consequence used in Step 3: if `0 ≤ h n ≤ 2^{-(n+5)}` for all `n ≥ 1`, then
`∑_{n≥1} h n ≤ 2^{-5} = 1/32 < 0.05` (and the series converges). -/
theorem tsum_le_of_le_two_zpow_neg (h : ℕ → ℝ) (h0 : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hle : ∀ n, 1 ≤ n → h n ≤ (2 : ℝ) ^ (-((n : ℤ) + 5))) :
    Summable (fun k : ℕ => h (k + 1)) ∧ ∑' k : ℕ, h (k + 1) ≤ 1 / 32 ∧
      ∑' k : ℕ, h (k + 1) < 1 / 20 := by
  have hle' : ∀ k : ℕ, h (k + 1) ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 5)) := fun k =>
    hle (k + 1) (by omega)
  have hs : Summable (fun k : ℕ => h (k + 1)) :=
    Summable.of_nonneg_of_le (fun k => h0 (k + 1) (by omega)) hle' hasSum_two_zpow_neg.summable
  have hle32 : ∑' k : ℕ, h (k + 1) ≤ 1 / 32 := by
    rw [← tsum_two_zpow_neg]
    exact Summable.tsum_le_tsum hle' hs hasSum_two_zpow_neg.summable
  exact ⟨hs, hle32, by linarith⟩

end ThmA
