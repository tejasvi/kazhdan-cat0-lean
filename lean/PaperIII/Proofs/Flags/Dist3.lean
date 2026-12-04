import PaperIII.Proofs.Flags.Dist2
/-!
# `Φ : 𝒱(V) → ℓ²(subspaces)` (Theorem 6.14(i)); chamber Lipschitz and lower bounds

* `Flg.Φ x` is the `ℓ²` vector `W ↦ ecoef x W` (finitely supported for weighted flags).
* On a closed chamber cone: `‖Φx − Φy‖ ≤ 2cos(π/2n) |x − y|` (the path-Laplacian bound).
* In any apartment: `|x − y|² ≤ (n(n−1)/2) ‖Φx − Φy‖²` (Cauchy–Schwarz over the at most
  `2(n−1)` vertices involved, with `|ω_W|² = j(n−j)/n ≤ n/4`).
-/

namespace PaperIII

open Module Submodule MeasureTheory Finset

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The Hilbert space `ℓ²(subspaces of V)`. -/
abbrev EH (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] :=
  lp (fun _ : Submodule k V => ℝ) 2

variable [FiniteDimensional k V]

theorem ecoef_finite {x : Filt k V} (hx : IsWFlag x) :
    ∃ T : Finset (Submodule k V), ∀ W ∉ T, ecoef x W = 0 := by
  obtain ⟨b, lam, -, ex, -, -, -⟩ := exists_common_frame hx hx
  exact ⟨frameSubs b, fun W hW => by rw [ex]; exact ecoef_eq_zero_of_notMem b lam W hW⟩

theorem memℓp_ecoef {x : Filt k V} (hx : IsWFlag x) : Memℓp (ecoef x) 2 := by
  obtain ⟨T, hT⟩ := ecoef_finite hx
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := T)
  intro W hW
  simp [hT W hW]

open Classical in
/-- The map `Φ` of main.tex l.940. -/
noncomputable def Φ (x : Filt k V) : EH k V :=
  if hx : IsWFlag x then ⟨ecoef x, memℓp_ecoef hx⟩ else 0

theorem Φ_apply {x : Filt k V} (hx : IsWFlag x) (W : Submodule k V) : Φ x W = ecoef x W := by
  unfold Φ
  rw [dif_pos hx]

theorem norm_Φ_sub_sq {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y)
    (T : Finset (Submodule k V)) (hT : ∀ W ∉ T, ecoef x W = 0 ∧ ecoef y W = 0) :
    ‖Φ x - Φ y‖ ^ 2 = ∑ W ∈ T, (ecoef x W - ecoef y W) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_eq_sum (s := T)]
  · apply Finset.sum_congr rfl
    intro W _
    rw [lp.coeFn_sub, Pi.sub_apply, Φ_apply hx, Φ_apply hy, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
  · intro W hW
    rw [lp.coeFn_sub, Pi.sub_apply, Φ_apply hx, Φ_apply hy, (hT W hW).1, (hT W hW).2, sub_zero,
      inner_zero_left]

omit [FiniteDimensional k V] in
/-- Sums of squares of combinations of indicators with distinct supports. -/
theorem sum_sq_indicator {α : Type*} [DecidableEq α] (T : Finset α) (f : ℕ → α) (m : ℕ)
    (hf : ∀ j < m, f j ∈ T) (hinj : ∀ j < m, ∀ j' < m, f j = f j' → j = j') (d : ℕ → ℝ) :
    ∑ W ∈ T, (∑ j ∈ range m, if W = f j then d j else 0) ^ 2 = ∑ j ∈ range m, d j ^ 2 := by
  have hval : ∀ j < m, (∑ j' ∈ range m, if f j = f j' then d j' else 0) = d j := by
    intro j hj
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro j' hj' hne
      rw [if_neg]
      intro h
      exact hne (hinj j hj j' (by rw [Finset.mem_range] at hj'; exact hj') h).symm
    · intro h
      exact absurd (Finset.mem_range.mpr hj) h
  have hsub : (range m).image f ⊆ T := by
    intro W hW
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hW
    exact hf j (Finset.mem_range.mp hj)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun j hj => by rw [hval j (Finset.mem_range.mp hj)]
    · intro j hj j' hj' h
      exact hinj j (Finset.mem_range.mp hj) j' (Finset.mem_range.mp hj') h
  · intro W _ hW
    rw [Finset.sum_eq_zero, zero_pow two_ne_zero]
    intro j hj
    rw [if_neg]
    rintro rfl
    exact hW (Finset.mem_image_of_mem f hj)

omit [FiniteDimensional k V] in
theorem segSub_mem_frameSubs {n : ℕ} (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    segSub b σ j ∈ frameSubs b := by
  classical
  rw [frameSubs, Finset.mem_image]
  refine ⟨Finset.univ.filter fun i => ((σ.symm i : ℕ)) ≤ j, Finset.mem_univ _, ?_⟩
  rw [segSub]
  congr 2
  ext i
  simp [segSet]

omit [FiniteDimensional k V] in
theorem sum_seqOf_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ) :
    ∑ j ∈ range n, seqOf σ f j ^ 2 = ∑ i, f i ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => seqOf σ f j ^ 2) n]
  rw [← Equiv.sum_comp σ (fun i => f i ^ 2)]
  apply Finset.sum_congr rfl
  intro l _
  unfold seqOf
  rw [dif_pos l.2]

/-- **Chamber Lipschitz bound**. -/
theorem chamber_lip {n : ℕ} (hn : 2 ≤ n) (b : Basis (Fin n) k V) (σ : Equiv.Perm (Fin n))
    {p q : Fin n → ℝ} (hp : IsAntiOrd σ p) (hq : IsAntiOrd σ q) (hps : ∑ i, p i = 0)
    (hqs : ∑ i, q i = 0) :
    ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ^ 2 ≤
      4 * Real.cos (Real.pi / (2 * n)) ^ 2 * ∑ i, (p i - q i) ^ 2 := by
  classical
  rw [norm_Φ_sub_sq (isWFlag_flagOfFrame b p hps) (isWFlag_flagOfFrame b q hqs) (frameSubs b)
    (fun W hW => ⟨ecoef_eq_zero_of_notMem b p W hW, ecoef_eq_zero_of_notMem b q W hW⟩)]
  have e : ∀ W, ecoef (flagOfFrame b p) W - ecoef (flagOfFrame b q) W =
      ∑ j ∈ range (n - 1), if W = segSub b σ j then
        (seqOf σ (fun i => p i - q i) j - seqOf σ (fun i => p i - q i) (j + 1)) else 0 := by
    intro W
    rw [ecoef_chamber b hp, ecoef_chamber b hq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs
    · unfold seqOf
      rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega),
        dif_pos (by omega), dif_pos (by omega)]
      ring
    · ring
  simp_rw [e]
  rw [sum_sq_indicator (frameSubs b) (segSub b σ) (n - 1)
    (fun j _ => segSub_mem_frameSubs b σ j)
    (fun j hj j' hj' h => segSub_injective b σ (by omega) (by omega) h)]
  have hpath := path_laplacian_bound n hn (seqOf σ fun i => p i - q i)
  rw [sum_seqOf_sq] at hpath
  exact hpath

/-! ### The lower bound -/

omit [FiniteDimensional k V] in
theorem abel_sum (q : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, ((j : ℝ) + 1) * (q j - q (j + 1)) = ∑ j ∈ range (m + 1), q j - (m + 1) * q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => q j) (m + 1)]
    push_cast
    ring

omit [FiniteDimensional k V] in
theorem tele_sum (q : ℕ → ℝ) (a m : ℕ) (ha : a ≤ m) :
    ∑ j ∈ range m, (if a ≤ j then q j - q (j + 1) else 0) = q a - q m := by
  induction m, ha using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero]
    · ring
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih, if_pos hm]
    ring

open Classical in
/-- The centred coordinate vector `ω_W` of a subspace in the frame `b`. -/
noncomputable def omegaW {n : ℕ} (b : Basis (Fin n) k V) (W : Submodule k V) (i : Fin n) : ℝ :=
  (if b i ∈ W then 1 else 0) - (finrank k W : ℝ) / n

omit [FiniteDimensional k V] in
/-- A frame point in a chamber is `∑_j (λ_{σ j} − λ_{σ (j+1)}) ω_{W_j}`. -/
theorem omega_repr {n : ℕ} (hn : 1 ≤ n) (b : Basis (Fin n) k V) {σ : Equiv.Perm (Fin n)}
    {p : Fin n → ℝ} (hps : ∑ i, p i = 0) (i : Fin n) :
    p i = ∑ j ∈ range (n - 1), (seqOf σ p j - seqOf σ p (j + 1)) * omegaW b (segSub b σ j) i := by
  have hω : ∀ j ∈ range (n - 1), omegaW b (segSub b σ j) i =
      (if ((σ.symm i : ℕ)) ≤ j then 1 else 0) - ((j : ℝ) + 1) / n := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold omegaW
    rw [finrank_segSub b σ j (by omega)]
    simp only [mem_segSub]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j hj => by rw [hω j hj]]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  have h1 := tele_sum (seqOf σ p) (σ.symm i) (n - 1) (by have := (σ.symm i).2; omega)
  have h2 := abel_sum (seqOf σ p) (n - 1)
  rw [show n - 1 + 1 = n by omega] at h2
  have hsum0 : ∑ j ∈ range n, seqOf σ p j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => seqOf σ p j) n, ← hps,
      ← Equiv.sum_comp σ p]
    apply Finset.sum_congr rfl
    intro l _
    unfold seqOf
    rw [dif_pos l.2]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h3 : ∑ j ∈ range (n - 1), (seqOf σ p j - seqOf σ p (j + 1)) * (((j : ℝ) + 1) / n) =
      (∑ j ∈ range (n - 1), ((j : ℝ) + 1) * (seqOf σ p j - seqOf σ p (j + 1))) / n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h3, h2, hsum0, seqOf_symm]
  have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn]
    ring
  rw [this]
  field_simp
  ring

/-- **The lower bound** `|x − y|² ≤ (n(n−1)/2) ‖Φx − Φy‖²` on an apartment. -/
theorem lower_bound {n : ℕ} (hn : 2 ≤ n) (b : Basis (Fin n) k V) {σ τ : Equiv.Perm (Fin n)}
    {p q : Fin n → ℝ} (hp : IsAntiOrd σ p) (hq : IsAntiOrd τ q) (hps : ∑ i, p i = 0)
    (hqs : ∑ i, q i = 0) :
    ∑ i, (p i - q i) ^ 2 ≤
      (n : ℝ) * (n - 1) / 2 * ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ^ 2 := by
  classical
  set 𝒲 : Finset (Submodule k V) :=
    (range (n - 1)).image (segSub b σ) ∪ (range (n - 1)).image (segSub b τ) with h𝒲
  set Δ : Submodule k V → ℝ := fun W => ecoef (flagOfFrame b p) W - ecoef (flagOfFrame b q) W
    with hΔ
  -- the combined representation
  have hcomb : ∀ (ρ : Equiv.Perm (Fin n)) (r : Fin n → ℝ), IsAntiOrd ρ r → ∑ i, r i = 0 →
      (∀ j < n - 1, segSub b ρ j ∈ 𝒲) → ∀ i,
      r i = ∑ W ∈ 𝒲, ecoef (flagOfFrame b r) W * omegaW b W i := by
    intro ρ r hr hrs hmem i
    rw [omega_repr (by omega) b hrs i]
    simp_rw [ecoef_chamber b hr, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.sum_ite_eq' 𝒲 (segSub b ρ j), if_pos (hmem j hj)]
  have hmemσ : ∀ j < n - 1, segSub b σ j ∈ 𝒲 := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  have hmemτ : ∀ j < n - 1, segSub b τ j ∈ 𝒲 := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  have hdiff : ∀ i, p i - q i = ∑ W ∈ 𝒲, Δ W * omegaW b W i := by
    intro i
    rw [hcomb σ p hp hps hmemσ i, hcomb τ q hq hqs hmemτ i, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun W _ => by simp only [hΔ]; ring
  -- `|ω_W|² ≤ n/4` for `W ∈ 𝒲`
  have hω : ∀ W ∈ 𝒲, ∑ i, omegaW b W i ^ 2 ≤ (n : ℝ) / 4 := by
    intro W hW
    have hseg : ∃ (ρ : Equiv.Perm (Fin n)) (j : ℕ), j < n - 1 ∧ W = segSub b ρ j := by
      rcases Finset.mem_union.mp hW with h | h
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        exact ⟨σ, j, Finset.mem_range.mp hj, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        exact ⟨τ, j, Finset.mem_range.mp hj, rfl⟩
    obtain ⟨ρ, j, hj, rfl⟩ := hseg
    have hcard : ∑ i : Fin n, (if b i ∈ segSub b ρ j then (1 : ℝ) else 0) = (j : ℝ) + 1 := by
      have := finrank_segSub b ρ j (by omega)
      rw [segSub, show segSet ρ j = {i | ((ρ.symm i : ℕ)) ≤ j} from rfl,
        finrank_span_image_setOf] at this
      simp only [mem_segSub]
      rw [Finset.sum_boole, this]
      push_cast
      ring
    unfold omegaW
    rw [finrank_segSub b ρ j (by omega)]
    have e : ∀ i : Fin n, ((if b i ∈ segSub b ρ j then (1 : ℝ) else 0) - ((j + 1 : ℕ) : ℝ) / n) ^ 2 =
        (if b i ∈ segSub b ρ j then (1 : ℝ) else 0) * (1 - 2 * ((j : ℝ) + 1) / n) +
          (((j : ℝ) + 1) / n) ^ 2 := by
      intro i
      split_ifs <;> push_cast <;> ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcard, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have key : ((j : ℝ) + 1) * (1 - 2 * ((j : ℝ) + 1) / n) + n * (((j : ℝ) + 1) / n) ^ 2 =
        ((j : ℝ) + 1) - ((j : ℝ) + 1) ^ 2 / n := by
      field_simp
      ring
    rw [key]
    have h2 : ((j : ℝ) + 1) - (n : ℝ) / 4 ≤ ((j : ℝ) + 1) ^ 2 / n := by
      rw [le_div_iff₀ hn0]
      nlinarith [sq_nonneg ((n : ℝ) - 2 * ((j : ℝ) + 1))]
    linarith
  -- Cauchy–Schwarz coordinatewise
  have hcard𝒲 : (𝒲.card : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have h1 : 𝒲.card ≤ (n - 1) + (n - 1) := by
      refine le_trans (Finset.card_union_le _ _) (add_le_add ?_ ?_) <;>
        exact le_trans Finset.card_image_le (by rw [Finset.card_range])
    have : ((𝒲.card : ℕ) : ℝ) ≤ ((n - 1 + (n - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  have hΔsq : ∑ W ∈ 𝒲, Δ W ^ 2 ≤ ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ^ 2 := by
    rw [norm_Φ_sub_sq (isWFlag_flagOfFrame b p hps) (isWFlag_flagOfFrame b q hqs) (frameSubs b)
      (fun W hW => ⟨ecoef_eq_zero_of_notMem b p W hW, ecoef_eq_zero_of_notMem b q W hW⟩)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro W hW
      rcases Finset.mem_union.mp hW with h | h <;>
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        exact segSub_mem_frameSubs b _ j
    · intro W _ _
      exact sq_nonneg _
  calc ∑ i, (p i - q i) ^ 2 = ∑ i, (∑ W ∈ 𝒲, Δ W * omegaW b W i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hdiff i]
    _ ≤ ∑ i, (∑ W ∈ 𝒲, Δ W ^ 2) * ∑ W ∈ 𝒲, omegaW b W i ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ W ∈ 𝒲, Δ W ^ 2) * ∑ W ∈ 𝒲, ∑ i, omegaW b W i ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (∑ W ∈ 𝒲, Δ W ^ 2) * (𝒲.card * ((n : ℝ) / 4)) := by
        apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun W _ => sq_nonneg _)
        calc ∑ W ∈ 𝒲, ∑ i, omegaW b W i ^ 2 ≤ ∑ _W ∈ 𝒲, (n : ℝ) / 4 := Finset.sum_le_sum hω
          _ = 𝒲.card * ((n : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ^ 2 * (2 * ((n : ℝ) - 1) * ((n : ℝ) / 4)) := by
        apply mul_le_mul hΔsq _ (by positivity) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hcard𝒲 (by positivity)
    _ = (n : ℝ) * (n - 1) / 2 * ‖Φ (flagOfFrame b p) - Φ (flagOfFrame b q)‖ ^ 2 := by ring

end Flg

end PaperIII
