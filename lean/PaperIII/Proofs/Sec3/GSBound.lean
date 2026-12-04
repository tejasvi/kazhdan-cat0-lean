import PaperIII.Proofs.Sec3.PSeries
import ThmA.Relators
import ThmA.Step1
/-!
# §3, Theorem 3.5, Steps 1–4: the Golod–Shafarevich condition for the relators `R`

`R = R₀ ∪ R_tor ∪ ⋃_{n ≥ 1} R_n` (main.tex l.317–333) with
* `R₀ = kmsRels d p` (the relators of `G(K_d, F_p)`), `H_{R₀}(τ₀) ≤ dτ₀^p + d²τ₀³` (Step 1; the
  paper's sharper `d(d−1)` is not needed);
* `R_tor = {f_j^{p^{j+1}}}` for a surjection `f : ℕ → F` (Step 2), `H ≤ τ₀^p/(1−τ₀)`;
* `R_n` = all left-normed commutators of length `m_n` in subsets of size `≤ n+1` of a finite set
  `Ŝ_n` of elements of degree `≥ e_n` (Step 3), `H ≤ 2^{-(n+5)}` (`ThmA.step3_weight_bound`).
With `τ₀ = 2/d`, `1 + H_R(τ₀) < 2 = dτ₀` (Step 4).
-/

namespace PaperIII.Sec3

open scoped commutatorElement ENNReal

variable (p : ℕ) {d : ℕ}

local notation "ι" => MonoidAlgebra.of (ZMod p) (FreeGroup (Fin d))

theorem epow_ofReal {τ : ℝ} (hτ : 0 ≤ τ) (e : ℕ∞) :
    epow (ENNReal.ofReal τ) e = ENNReal.ofReal (ThmA.wpow τ e) := by
  unfold epow ThmA.wpow
  split_ifs
  · simp
  · rw [ENNReal.ofReal_pow hτ]

/-- The weight of a relator `r` with `r − 1 ∈ Mᵏ` is at most `τᵏ`. -/
theorem weight_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {r : FreeGroup (Fin d)} {k : ℕ}
    (h : ι r - 1 ∈ augIdeal p (FreeGroup (Fin d)) ^ k) :
    epow (ENNReal.ofReal τ) (zDeg p r) ≤ ENNReal.ofReal (τ ^ k) := by
  rw [ENNReal.ofReal_pow hτ0]
  exact epow_zDeg_le p (ENNReal.ofReal_le_one.mpr hτ1) h

theorem tsum_range_le' {α β : Type*} (f : β → α) (w : α → ℝ≥0∞) :
    ∑' r : Set.range f, w r ≤ ∑' i, w (f i) :=
  ENNReal.tsum_le_tsum_comp_of_surjective (f := Set.rangeFactorization f)
    Set.rangeFactorization_surjective (fun r : Set.range f => w r)

/-- **Step 1.** `H_{R₀}(τ) ≤ dτ^p + d²τ³`. -/
theorem weight_kmsRels_le [Fact p.Prime] {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∑' r : kmsRels d p, epow (ENNReal.ofReal τ) (zDeg p (r : FreeGroup (Fin d))) ≤
      ENNReal.ofReal (d * τ ^ p + (d : ℝ) ^ 2 * τ ^ 3) := by
  set w : FreeGroup (Fin d) → ℝ≥0∞ := fun r => epow (ENNReal.ofReal τ) (zDeg p r) with hw
  let fA : Fin d → FreeGroup (Fin d) := fun i => FreeGroup.of i ^ p
  let fB : Fin d × Fin d → FreeGroup (Fin d) := fun ij =>
    pcomm (pcomm (FreeGroup.of ij.1) (FreeGroup.of ij.2)) (FreeGroup.of ij.1)
  have hsub : kmsRels d p ⊆ Set.range fA ∪ Set.range fB := by
    rintro r (⟨i, rfl⟩ | ⟨i, j, -, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have hA : ∀ i, w (fA i) ≤ ENNReal.ofReal (τ ^ p) := fun i =>
    weight_le p hτ0 hτ1 (by simpa using pow_prime_pow_mem p (FreeGroup.of i) 1)
  have hB : ∀ ij, w (fB ij) ≤ ENNReal.ofReal (τ ^ 3) := fun ij => by
    refine weight_le p hτ0 hτ1 ?_
    have h1 := of_sub_one_mem_augPow_one p (FreeGroup.of ij.1)
    have h2 := of_sub_one_mem_augPow_one p (FreeGroup.of ij.2)
    have h12 := pcomm_mem p (by norm_num) h1 h2
    exact pcomm_mem p (by norm_num) h12 h1
  calc ∑' r : kmsRels d p, w r
      ≤ ∑' r : ↑(Set.range fA ∪ Set.range fB), w r := ENNReal.tsum_mono_subtype w hsub
    _ ≤ ∑' r : Set.range fA, w r + ∑' r : Set.range fB, w r := ENNReal.tsum_union_le w _ _
    _ ≤ ∑' i, w (fA i) + ∑' ij, w (fB ij) := add_le_add (tsum_range_le' _ _) (tsum_range_le' _ _)
    _ ≤ ∑' _i : Fin d, ENNReal.ofReal (τ ^ p) + ∑' _ij : Fin d × Fin d, ENNReal.ofReal (τ ^ 3) :=
        add_le_add (ENNReal.tsum_le_tsum hA) (ENNReal.tsum_le_tsum hB)
    _ = ENNReal.ofReal (d * τ ^ p + (d : ℝ) ^ 2 * τ ^ 3) := by
        rw [tsum_fintype, tsum_fintype, Finset.sum_const, Finset.sum_const, Finset.card_univ,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        push_cast
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast, sq]

theorem add_le_pow_succ {q : ℕ} (hq : 2 ≤ q) : ∀ j, q + j ≤ q ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
    have h := add_le_pow_succ hq j
    have h1 : 1 ≤ q ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ q (j + 1)]
    nlinarith

/-- **Step 2.** `H_{R_tor}(τ) ≤ τ^p / (1 − τ)`. -/
theorem weight_tor_le [Fact p.Prime] {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (fe : ℕ → FreeGroup (Fin d)) :
    ∑' r : Set.range (fun j => fe j ^ (p ^ (j + 1))),
        epow (ENNReal.ofReal τ) (zDeg p (r : FreeGroup (Fin d))) ≤
      ENNReal.ofReal (τ ^ p * (1 - τ)⁻¹) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsum : Summable (fun j : ℕ => τ ^ (p + j)) := by
    simp_rw [pow_add]; exact (summable_geometric_of_lt_one hτ0 hτ1).mul_left _
  calc _ ≤ ∑' j, epow (ENNReal.ofReal τ) (zDeg p (fe j ^ (p ^ (j + 1)))) :=
        tsum_range_le' (fun j => fe j ^ (p ^ (j + 1))) (fun r => epow (ENNReal.ofReal τ) (zDeg p r))
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (τ ^ (p + j)) := ENNReal.tsum_le_tsum fun j =>
        (weight_le p hτ0 hτ1.le (pow_prime_pow_mem p (fe j) (j + 1))).trans
          (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hτ0 hτ1.le (add_le_pow_succ hp2 j)))
    _ = ENNReal.ofReal (∑' j : ℕ, τ ^ (p + j)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hτ0 _) hsum).symm
    _ = ENNReal.ofReal (τ ^ p * (1 - τ)⁻¹) := by
        simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one hτ0 hτ1]

/-- **Step 3.** `H_{R_n}(τ) ≤ 2^{-(n+5)}` for the Helly relators of a finite set `S` of elements of
degree `≥ E`. -/
theorem weight_helly_le (S : Finset (FreeGroup (Fin d))) (E n k : ℕ) (hE : E ≠ 0)
    (hS : ∀ t ∈ S, ι t - 1 ∈ augIdeal p (FreeGroup (Fin d)) ^ E) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (he : ((n : ℝ) + 1) * τ ^ E ≤ 1 / 2) (hm : S.card + n + 5 ≤ k + 1) :
    ∑' r : (ThmA.hellyRelators S n k : Set (FreeGroup (Fin d))),
        epow (ENNReal.ofReal τ) (zDeg p (r : FreeGroup (Fin d))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℤ) + 5))) := by
  rw [Finset.tsum_subtype' (ThmA.hellyRelators S n k)
    (fun r => epow (ENNReal.ofReal τ) (zDeg p r))]
  simp_rw [epow_ofReal hτ0.le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ThmA.wpow_nonneg hτ0.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ r ∈ ThmA.hellyRelators S n k, ThmA.wpow τ (zDeg p r)
      ≤ ∑ x ∈ (S.powerset.filter fun T => T.card ≤ n + 1).sigma
            (fun T => Fintype.piFinset fun _ : Fin (k + 1) => T),
          ThmA.wpow τ (zDeg p (ThmA.leftComm x.2)) :=
        Finset.sum_image_le_of_nonneg fun _ _ => ThmA.wpow_nonneg hτ0.le _
    _ = ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1),
          ∑ t ∈ Fintype.piFinset (fun _ : Fin (k + 1) => T),
            ThmA.wpow τ (zDeg p (ThmA.leftComm t)) := Finset.sum_sigma _ _ _
    _ ≤ ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1),
          ∑ _t ∈ Fintype.piFinset (fun _ : Fin (k + 1) => T), τ ^ ((k + 1) * E) := by
        refine Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun t ht => ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Fintype.mem_piFinset] at ht
        have h := leftComm_mem p hE t (fun i => hS _ (hT.1 (ht i)))
        exact ThmA.wpow_le_pow hτ0.le hτ1.le (le_zDeg p h)
    _ = ∑ T ∈ S.powerset.filter (fun T => T.card ≤ n + 1), (∑ _s ∈ T, τ ^ E) ^ (k + 1) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_const, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_pow, ← pow_mul,
          mul_comm E (k + 1)]
        push_cast; ring
    _ ≤ (2 : ℝ) ^ (-((n : ℤ) + 5)) :=
        ThmA.step3_weight_bound S (fun _ => E) E n (k + 1) τ (fun _ _ => le_rfl) hτ0 hτ1 he hm

/-- Numerics of Step 4: `dτ^p + d²τ³ + τ^p/(1−τ) + 1/32 < 1` for `τ = 2/d`, `d ≥ 9`, `p ≥ 65`. -/
theorem gs_numeric (hd : 9 ≤ d) (hp65 : 65 ≤ p) :
    (d : ℝ) * (2 / d) ^ p + (d : ℝ) ^ 2 * (2 / d) ^ 3 + (2 / d : ℝ) ^ p * (1 - 2 / (d : ℝ))⁻¹ +
      1 / 32
      < 1 := by
  have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hτ0 : (0 : ℝ) < 2 / d := by positivity
  have hτ : (2 : ℝ) / d ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd'
  have h1 : (d : ℝ) ^ 2 * (2 / d) ^ 3 = 8 / d := by field_simp; ring
  have h2 : (8 : ℝ) / d ≤ 8 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd'
  have h3 := ThmA.step1_tail_le d p hd hp65
  have h4 := ThmA.step1_tail_tiny
  have h5 : (2 / d : ℝ) ^ p ≤ d * (2 / d) ^ p :=
    le_mul_of_one_le_left (pow_nonneg hτ0.le _) (by linarith)
  have h6 : (1 - 2 / (d : ℝ))⁻¹ ≤ 9 / 7 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h7 : (2 / d : ℝ) ^ p * (1 - 2 / (d : ℝ))⁻¹ ≤ (2 / d) ^ p * (9 / 7) :=
    mul_le_mul_of_nonneg_left h6 (pow_nonneg hτ0.le _)
  nlinarith

/-- The GS condition from a bound `H_R(2/d) ≤ s < 1`. -/
theorem gsCondition_of_le {R : Set (FreeGroup (Fin d))} (hd : 9 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < 1) (hR : gsH p R (2 / d) ≤ ENNReal.ofReal s) : GSCondition p d R := by
  have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨2 / d, by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e : (d : ℝ≥0∞) * ENNReal.ofReal (2 / d) = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    congr 1; field_simp
  rw [e]
  calc 1 + gsH p R (2 / d) ≤ 1 + ENNReal.ofReal s := add_le_add le_rfl hR
    _ = ENNReal.ofReal (1 + s) := by rw [ENNReal.ofReal_add zero_le_one hs0, ENNReal.ofReal_one]
    _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)

/-- The relator set `R` of Step 4: `R₀ ∪ R_tor ∪ ⋃_j R_{j+1}`, where `R_{j+1}` is built from `S j`
with commutator length `m = |S j| + (j+1) + 5`. -/
def relsA (fe : ℕ → FreeGroup (Fin d)) (S : ℕ → Finset (FreeGroup (Fin d))) :
    Set (FreeGroup (Fin d)) :=
  kmsRels d p ∪ Set.range (fun j => fe j ^ (p ^ (j + 1))) ∪
    ⋃ j, (ThmA.hellyRelators (S j) (j + 1) ((S j).card + j + 5) : Set (FreeGroup (Fin d)))

/-- **Steps 1–4: the presentation `⟨X | R⟩` satisfies the Golod–Shafarevich condition.** -/
theorem relsA_gsCondition [Fact p.Prime] (hd : 9 ≤ d) (hpd : (d - 1) ^ 2 < p)
    (fe : ℕ → FreeGroup (Fin d)) (S : ℕ → Finset (FreeGroup (Fin d))) (E : ℕ → ℕ)
    (hE : ∀ j, E j ≠ 0) (hEτ : ∀ j, (((j + 1 : ℕ) : ℝ) + 1) * (2 / d : ℝ) ^ E j ≤ 1 / 2)
    (hS : ∀ j, ∀ t ∈ S j, ι t - 1 ∈ augIdeal p (FreeGroup (Fin d)) ^ E j) :
    GSCondition p d (relsA p fe S) := by
  have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
  have hp65 : 65 ≤ p := by
    have : 8 ≤ d - 1 := by omega
    have : 64 ≤ (d - 1) ^ 2 := by nlinarith
    omega
  set τ : ℝ := 2 / d with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by rw [hτdef, div_lt_one (by linarith)]; linarith
  set w : FreeGroup (Fin d) → ℝ≥0∞ := fun r => epow (ENNReal.ofReal τ) (zDeg p r) with hw
  set a : ℝ := d * τ ^ p + (d : ℝ) ^ 2 * τ ^ 3
  set b : ℝ := τ ^ p * (1 - τ)⁻¹
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := mul_nonneg (pow_nonneg hτ0.le _) (inv_nonneg.mpr (by linarith))
  have hH : ∀ j, ∑' r : (ThmA.hellyRelators (S j) (j + 1) ((S j).card + j + 5) :
      Set (FreeGroup (Fin d))), w r ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 1 : ℕ) : ℤ) + 5))) :=
    fun j => weight_helly_le p (S j) (E j) (j + 1) ((S j).card + j + 5) (hE j) (hS j) hτ0 hτ1
      (hEτ j) (by omega)
  have hsumH : ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 1 : ℕ) : ℤ) + 5))) =
      ENNReal.ofReal (1 / 32) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ThmA.hasSum_two_zpow_neg.summable, ThmA.tsum_two_zpow_neg]
  refine gsCondition_of_le p hd (s := a + b + 1 / 32) (by positivity) ?_ ?_
  · have := gs_numeric p hd hp65
    simpa [a, b, hτdef] using this
  show ∑' r : relsA p fe S, w r ≤ _
  calc ∑' r : relsA p fe S, w r
      ≤ ∑' r : ↑(kmsRels d p ∪ Set.range (fun j => fe j ^ (p ^ (j + 1)))), w r +
          ∑' r : ↑(⋃ j, (ThmA.hellyRelators (S j) (j + 1) ((S j).card + j + 5) :
            Set (FreeGroup (Fin d)))), w r := ENNReal.tsum_union_le w _ _
    _ ≤ (∑' r : kmsRels d p, w r + ∑' r : Set.range (fun j => fe j ^ (p ^ (j + 1))), w r) +
          ∑' j, ∑' r : (ThmA.hellyRelators (S j) (j + 1) ((S j).card + j + 5) :
            Set (FreeGroup (Fin d))), w r :=
        add_le_add (ENNReal.tsum_union_le w _ _) (ENNReal.tsum_iUnion_le_tsum w _)
    _ ≤ (ENNReal.ofReal a + ENNReal.ofReal b) + ENNReal.ofReal (1 / 32) := by
        refine add_le_add (add_le_add (weight_kmsRels_le p hτ0.le hτ1.le)
          (weight_tor_le p hτ0.le hτ1 fe)) ?_
        rw [← hsumH]; exact ENNReal.tsum_le_tsum hH
    _ = ENNReal.ofReal (a + b + 1 / 32) := by
        rw [ENNReal.ofReal_add (add_nonneg ha0 hb0) (by norm_num : (0 : ℝ) ≤ 1 / 32),
          ENNReal.ofReal_add ha0 hb0]

end PaperIII.Sec3
