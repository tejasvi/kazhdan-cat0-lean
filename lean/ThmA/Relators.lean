import ThmA.Step1
import ThmA.Step3
import ThmA.Nilpotent

/-!
# Steps 1 and 3 of Theorem A at the level of relator sets (extras)

The paper's degree `D : F → ℕ ∪ {∞}` comes from the Magnus embedding, which is not in Mathlib.
Here `D` is an arbitrary function `F → ℕ∞` on a group `F`; the properties of `D` that the paper
uses are explicit hypotheses of the theorems (never axioms):

* (2.1), first half: `D f + D h ≤ D ⁅f, h⁆`;
* Step 1: `D (x_i ^ p) = p` and `D [x_i, x_j, x_i] ≥ 3` (derived from (2.1), `D (f^p) = p D f` and
  `D x_i = 1` in `degree_base_relators`).

The Golod–Shafarevich weight of a finite set `R ⊆ F` is `H_R(τ) = ∑_{r ∈ R} τ^{D r}`, with
`τ^∞ = 0` (`wpow`).
-/

namespace ThmA

open Finset

open scoped commutatorElement

/-! ### `τ ^ d` for `d ∈ ℕ ∪ {∞}` -/

/-- `τ ^ d` for a degree `d ∈ ℕ∞`, with `τ ^ ∞ = 0` (the convention behind `D(1) = ∞`). -/
noncomputable def wpow (τ : ℝ) (d : ℕ∞) : ℝ := if d = ⊤ then 0 else τ ^ d.toNat

@[simp] theorem wpow_top (τ : ℝ) : wpow τ ⊤ = 0 := by simp [wpow]

@[simp] theorem wpow_coe (τ : ℝ) (n : ℕ) : wpow τ (n : ℕ∞) = τ ^ n := by simp [wpow]

theorem wpow_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (d : ℕ∞) : 0 ≤ wpow τ d := by
  unfold wpow; split_ifs
  · exact le_rfl
  · exact pow_nonneg hτ _

theorem wpow_add (τ : ℝ) (a b : ℕ∞) : wpow τ (a + b) = wpow τ a * wpow τ b := by
  induction a using ENat.recTopCoe with
  | top => simp
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => simp
    | coe b => rw [← ENat.natCast_add, wpow_coe, wpow_coe, wpow_coe, pow_add]

theorem wpow_sum {ι : Type*} (τ : ℝ) (s : Finset ι) (f : ι → ℕ∞) :
    wpow τ (∑ i ∈ s, f i) = ∏ i ∈ s, wpow τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wpow_coe τ 0
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, wpow_add, ih]

/-- `d ↦ τ^d` is antitone on `ℕ∞` for `0 ≤ τ ≤ 1`. -/
theorem wpow_anti {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {a b : ℕ∞} (hab : a ≤ b) :
    wpow τ b ≤ wpow τ a := by
  induction b using ENat.recTopCoe with
  | top => simpa using wpow_nonneg hτ0 a
  | coe b =>
    induction a using ENat.recTopCoe with
    | top => simp at hab
    | coe a =>
      rw [wpow_coe, wpow_coe]
      exact pow_le_pow_of_le_one hτ0 hτ1 (by exact_mod_cast hab)

theorem wpow_le_pow {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {e : ℕ} {d : ℕ∞} (h : (e : ℕ∞) ≤ d) :
    wpow τ d ≤ τ ^ e := by
  simpa using wpow_anti hτ0 hτ1 h

/-! ### Degrees of left-normed commutators -/

/-- Iterating (2.1): `D [t_1, …, t_m] ≥ D t_1 + ⋯ + D t_m`
(paper, Step 3: "By (2.1) such a commutator has degree at least `∑ D(t_i)`"). -/
theorem degree_leftComm {F : Type*} [Group F] (D : F → ℕ∞)
    (hD : ∀ f h : F, D f + D h ≤ D ⁅f, h⁆) :
    ∀ {k : ℕ} (t : Fin (k + 1) → F), ∑ i, D (t i) ≤ D (leftComm t)
  | 0, t => by simp
  | k + 1, t => by
      rw [Fin.sum_univ_castSucc, leftComm_succ]
      exact le_trans (add_le_add_left (degree_leftComm D hD (Fin.init t)) _) (hD _ _)

/-! ### Step 3 at the level of relators -/

/-- **Step 3, general weights.** If `0 ≤ w t ≤ c` for `t ∈ S`, `(n+1) c ≤ 1/2` and
`m ≥ |S| + n + 5`, then `∑_{T ⊆ S, |T| ≤ n+1} (∑_{t∈T} w t)^m ≤ 2^{-(n+5)}`. -/
theorem step3_weight_bound_gen {α : Type*} (S : Finset α) (w : α → ℝ) (c : ℝ) (n m : ℕ)
    (hw0 : ∀ t ∈ S, 0 ≤ w t) (hwc : ∀ t ∈ S, w t ≤ c) (hc0 : 0 ≤ c)
    (hc : ((n : ℝ) + 1) * c ≤ 1 / 2) (hm : S.card + n + 5 ≤ m) :
    ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (∑ t ∈ T, w t) ^ m
      ≤ (2 : ℝ) ^ (-((n : ℤ) + 5)) := by
  have hz : (2 : ℝ) ^ (-((n : ℤ) + 5)) = (1 / 2) ^ (n + 5) := by
    rw [show ((n : ℤ) + 5) = ((n + 5 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      one_div, inv_pow]
  rw [hz]
  have hinner : ∀ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1),
      0 ≤ ∑ t ∈ T, w t ∧ ∑ t ∈ T, w t ≤ 1 / 2 := by
    intro T hT
    rw [mem_filter, mem_powerset] at hT
    refine ⟨sum_nonneg fun t ht => hw0 t (hT.1 ht), ?_⟩
    calc ∑ t ∈ T, w t ≤ ∑ _t ∈ T, c := sum_le_sum fun t ht => hwc t (hT.1 ht)
      _ = (T.card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * c := by
          have : (T.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hT.2
          exact mul_le_mul_of_nonneg_right this hc0
      _ ≤ 1 / 2 := hc
  calc ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (∑ t ∈ T, w t) ^ m
        ≤ ∑ _T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (1 / 2 : ℝ) ^ m :=
          sum_le_sum fun T hT => pow_le_pow_left₀ (hinner T hT).1 (hinner T hT).2 m
      _ = ((S.powerset.filter (fun T => T.card ≤ n + 1)).card : ℝ) * (1 / 2) ^ m := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ S.card * (1 / 2) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (S.powerset.filter (fun T => T.card ≤ n + 1)).card ≤ S.powerset.card :=
            card_filter_le _ _
          rw [card_powerset] at h1
          exact_mod_cast h1
      _ ≤ (2 : ℝ) ^ S.card * (1 / 2) ^ (S.card + (n + 5)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 2) ^ (n + 5) := by
          rw [pow_add, ← mul_assoc, ← mul_pow]
          norm_num

/-- The Helly relators `R_n` of Step 3: all left-normed commutators `[t_1, …, t_m]`
(`m = k + 1`) with all `t_i` in a common subset `T ⊆ S` with `|T| ≤ n + 1`. -/
def hellyRelators {F : Type*} [Group F] [DecidableEq F] (S : Finset F) (n k : ℕ) : Finset F :=
  ((S.powerset.filter (fun T => T.card ≤ n + 1)).sigma
    (fun T => Fintype.piFinset (fun _ : Fin (k + 1) => T))).image (fun x => leftComm x.2)

/-- Membership in `hellyRelators`, spelled out (sanity check of the definition). -/
theorem mem_hellyRelators {F : Type*} [Group F] [DecidableEq F] (S : Finset F) (n k : ℕ)
    (r : F) :
    r ∈ hellyRelators S n k ↔
      ∃ T : Finset F, T ⊆ S ∧ T.card ≤ n + 1 ∧
        ∃ t : Fin (k + 1) → F, (∀ i, t i ∈ T) ∧ leftComm t = r := by
  simp only [hellyRelators, mem_image, mem_sigma, mem_filter, mem_powerset,
    Fintype.mem_piFinset, Sigma.exists]
  constructor
  · rintro ⟨T, t, ⟨⟨hTS, hTc⟩, ht⟩, rfl⟩
    exact ⟨T, hTS, hTc, t, ht, rfl⟩
  · rintro ⟨T, hTS, hTc, t, ht, rfl⟩
    exact ⟨T, t, ⟨⟨hTS, hTc⟩, ht⟩, rfl⟩

/-- **Step 3, full display.** For any `D : F → ℕ∞` satisfying (2.1)
`D ⁅f, h⁆ ≥ D f + D h`, a finite `S ⊆ F` with `D t ≥ e` on `S`, `0 < τ < 1`,
`(n+1) τ^e ≤ 1/2` and `m = k + 1 ≥ |S| + n + 5`:

  `H_{R_n}(τ) ≤ ∑_T ∑_{(t_i) ∈ T^m} τ^{D t_1 + ⋯ + D t_m} = ∑_T (∑_{t∈T} τ^{D t})^m ≤ 2^{-(n+5)}`. -/
theorem step3_HRn_bound {F : Type*} [Group F] [DecidableEq F] (D : F → ℕ∞)
    (hD : ∀ f h : F, D f + D h ≤ D ⁅f, h⁆) (S : Finset F) (e n k : ℕ) (τ : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hSe : ∀ t ∈ S, (e : ℕ∞) ≤ D t)
    (he : ((n : ℝ) + 1) * τ ^ e ≤ 1 / 2) (hm : S.card + n + 5 ≤ k + 1) :
    ∑ r ∈ hellyRelators S n k, wpow τ (D r) ≤ (2 : ℝ) ^ (-((n : ℤ) + 5)) := by
  have h0 : ∀ d, 0 ≤ wpow τ d := wpow_nonneg hτ0.le
  calc ∑ r ∈ hellyRelators S n k, wpow τ (D r)
        ≤ ∑ x ∈ (S.powerset.filter (fun T => T.card ≤ n + 1)).sigma
            (fun T => Fintype.piFinset (fun _ : Fin (k + 1) => T)), wpow τ (D (leftComm x.2)) :=
          sum_image_le_of_nonneg fun _ _ => h0 _
      _ = ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1),
            ∑ t ∈ Fintype.piFinset (fun _ : Fin (k + 1) => T), wpow τ (D (leftComm t)) :=
          sum_sigma _ _ _
      _ ≤ ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1),
            ∑ t ∈ Fintype.piFinset (fun _ : Fin (k + 1) => T), wpow τ (∑ i, D (t i)) :=
          sum_le_sum fun T _ => sum_le_sum fun t _ =>
            wpow_anti hτ0.le hτ1.le (degree_leftComm D hD t)
      _ = ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1),
            (∑ s ∈ T, wpow τ (D s)) ^ (k + 1) := by
          refine sum_congr rfl fun T _ => ?_
          rw [sum_pow']
          refine sum_congr rfl fun t _ => ?_
          rw [wpow_sum]
      _ ≤ (2 : ℝ) ^ (-((n : ℤ) + 5)) :=
          step3_weight_bound_gen S (fun s => wpow τ (D s)) (τ ^ e) n (k + 1)
            (fun _ _ => h0 _) (fun t ht => wpow_le_pow hτ0.le hτ1.le (hSe t ht))
            (pow_nonneg hτ0.le _) he hm

/-! ### Step 1 at the level of relators -/

/-- The base relators `R₀ = {x_i^p, [x_i, x_j, x_i] : i ≠ j}` of `G(K_d, F_p)`. -/
def baseRelators {F : Type*} [Group F] [DecidableEq F] (d p : ℕ) (x : Fin d → F) : Finset F :=
  (univ.image fun i => x i ^ p) ∪
    ((univ : Finset (Fin d)).offDiag.image fun ij => ⁅⁅x ij.1, x ij.2⁆, x ij.1⁆)

theorem sum_union_le_of_nonneg {β : Type*} [DecidableEq β] (A B : Finset β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ A ∪ B, f b ≤ ∑ b ∈ A, f b + ∑ b ∈ B, f b := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun b _ => hf b)

/-- **Step 1, first inequality.** If `D (x_i^p) = p` and `D [x_i, x_j, x_i] ≥ 3` (`i ≠ j`) and
`0 ≤ τ ≤ 1`, then `H_{R₀}(τ) ≤ d(d-1)τ³ + dτ^p`. -/
theorem step1_HR0_le {F : Type*} [Group F] [DecidableEq F] (D : F → ℕ∞) (d p : ℕ)
    (x : Fin d → F) (hp : ∀ i, D (x i ^ p) = p)
    (h3 : ∀ i j, i ≠ j → (3 : ℕ∞) ≤ D ⁅⁅x i, x j⁆, x i⁆) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∑ r ∈ baseRelators d p x, wpow τ (D r) ≤ d * (d - 1) * τ ^ 3 + d * τ ^ p := by
  have h0 : ∀ r, 0 ≤ wpow τ (D r) := fun r => wpow_nonneg hτ0 _
  have hA : ∑ r ∈ univ.image (fun i => x i ^ p), wpow τ (D r) ≤ d * τ ^ p := by
    calc ∑ r ∈ univ.image (fun i => x i ^ p), wpow τ (D r)
          ≤ ∑ i : Fin d, wpow τ (D (x i ^ p)) := sum_image_le_of_nonneg fun _ _ => h0 _
        _ = d * τ ^ p := by simp [hp]
  have hB : ∑ r ∈ (univ : Finset (Fin d)).offDiag.image (fun ij => ⁅⁅x ij.1, x ij.2⁆, x ij.1⁆),
      wpow τ (D r) ≤ d * (d - 1) * τ ^ 3 := by
    calc ∑ r ∈ (univ : Finset (Fin d)).offDiag.image (fun ij => ⁅⁅x ij.1, x ij.2⁆, x ij.1⁆),
            wpow τ (D r)
          ≤ ∑ ij ∈ (univ : Finset (Fin d)).offDiag, wpow τ (D ⁅⁅x ij.1, x ij.2⁆, x ij.1⁆) :=
            sum_image_le_of_nonneg fun _ _ => h0 _
        _ ≤ ∑ _ij ∈ (univ : Finset (Fin d)).offDiag, τ ^ 3 := by
            refine sum_le_sum fun ij hij => ?_
            rw [mem_offDiag] at hij
            exact wpow_le_pow hτ0 hτ1 (by exact_mod_cast h3 ij.1 ij.2 hij.2.2)
        _ = d * (d - 1) * τ ^ 3 := by
            rw [sum_const, nsmul_eq_mul, offDiag_card, card_univ, Fintype.card_fin]
            rcases Nat.eq_zero_or_pos d with hd | hd
            · subst hd; simp
            · rw [Nat.cast_sub (Nat.le_mul_self d)]
              push_cast
              ring
  calc ∑ r ∈ baseRelators d p x, wpow τ (D r)
        ≤ _ + _ := sum_union_le_of_nonneg _ _ _ h0
    _ ≤ d * τ ^ p + d * (d - 1) * τ ^ 3 := add_le_add hA hB
    _ = d * (d - 1) * τ ^ 3 + d * τ ^ p := by ring

/-- The degree facts of Step 1 follow from (2.1) and `D x_i = 1`:
`D (x_i^p) = p · D x_i = p` and `D [x_i, x_j, x_i] ≥ D x_i + D x_j + D x_i = 3`. -/
theorem degree_base_relators {F : Type*} [Group F] (D : F → ℕ∞) (d p : ℕ) (x : Fin d → F)
    (hcomm : ∀ f h : F, D f + D h ≤ D ⁅f, h⁆) (hpow : ∀ f : F, D (f ^ p) = p * D f)
    (hx : ∀ i, D (x i) = 1) :
    (∀ i, D (x i ^ p) = p) ∧ (∀ i j, i ≠ j → (3 : ℕ∞) ≤ D ⁅⁅x i, x j⁆, x i⁆) := by
  refine ⟨fun i => by rw [hpow, hx, mul_one], fun i j _ => ?_⟩
  calc (3 : ℕ∞) = D (x i) + D (x j) + D (x i) := by rw [hx, hx]; norm_num
    _ ≤ D ⁅x i, x j⁆ + D (x i) := add_le_add_left (hcomm _ _) _
    _ ≤ D ⁅⁅x i, x j⁆, x i⁆ := hcomm _ _

/-- **Step 1, full display.** For `d ≥ 9`, `p ≥ 65`, `τ₀ = 2/d`, and any degree function with
`D (x_i^p) = p`, `D [x_i, x_j, x_i] ≥ 3`: `1 - dτ₀ + H_{R₀}(τ₀) < -1/5`. -/
theorem step1_full {F : Type*} [Group F] [DecidableEq F] (D : F → ℕ∞) (d p : ℕ)
    (hd : 9 ≤ d) (hp65 : 65 ≤ p) (x : Fin d → F) (hp : ∀ i, D (x i ^ p) = p)
    (h3 : ∀ i j, i ≠ j → (3 : ℕ∞) ≤ D ⁅⁅x i, x j⁆, x i⁆) :
    1 - d * (2 / d : ℝ) + ∑ r ∈ baseRelators d p x, wpow (2 / d) (D r) < -1 / 5 := by
  have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ0 : (0 : ℝ) ≤ 2 / d := by positivity
  have hτ1 : (2 : ℝ) / d ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 := step1_HR0_le D d p x hp h3 (2 / d) hτ0 hτ1
  have h2 := step1_bound_tau d p hd hp65
  simp only at h2
  linarith

end ThmA
