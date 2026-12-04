import PaperIII.Proofs.Flags.Dist4
/-!
# The triangle inequality for `d_flag`, combinatorial part

* top-`k` sums `topk p k` of a frame function `p` (the sum of its `k` largest values);
* majorisation: if `a` is non-increasing and its partial sums are dominated by those of `d`,
  with equal totals, then `∑ a² ≤ ∑ a d` (Abel summation);
* the degree `deg_x(W)` of a subspace `W` for a weighted flag `x`, computed on a grid: the sum
  of the jumps of the filtration that `x` induces on `W`, from the dimensions `dim(W ∩ x_t)`.
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

/-! ### Top-`k` sums -/

/-- The sum of the `k` largest values of `p`. -/
noncomputable def topk {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, seqOf (antiSort p) p j

theorem sum_seqOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ) :
    ∑ j ∈ range n, seqOf σ f j = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => seqOf σ f j) n, ← Equiv.sum_comp σ f]
  apply Finset.sum_congr rfl
  intro j _
  unfold seqOf
  rw [dif_pos j.2]

/-- Any `k` values of a non-increasing sequence sum to at most its first `k` values. -/
theorem sum_le_sum_range_of_anti {q : ℕ → ℝ} {n : ℕ} (hq : ∀ a c, a ≤ c → c < n → q c ≤ q a)
    {J : Finset ℕ} (hJ : J ⊆ range n) : ∑ j ∈ J, q j ≤ ∑ j ∈ range J.card, q j := by
  classical
  set k := J.card with hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · have hJ0 : J = ∅ := Finset.card_eq_zero.mp h0
    rw [h0, hJ0]
    simp
  · have e1 := Finset.sum_inter_add_sum_sdiff J (range k) q
    have e2 := Finset.sum_inter_add_sum_sdiff (range k) J q
    rw [Finset.inter_comm] at e2
    have c1 := Finset.card_inter_add_card_sdiff J (range k)
    have c2 := Finset.card_inter_add_card_sdiff (range k) J
    rw [Finset.inter_comm, Finset.card_range] at c2
    have hcard : (J \ range k).card = (range k \ J).card := by omega
    have h1 : ∑ j ∈ J \ range k, q j ≤ (J \ range k).card • q (k - 1) := by
      apply Finset.sum_le_card_nsmul
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_range] at hj
      have := hJ hj.1
      rw [Finset.mem_range] at this
      exact hq (k - 1) j (by omega) this
    have h2 : (range k \ J).card • q (k - 1) ≤ ∑ j ∈ range k \ J, q j := by
      apply Finset.card_nsmul_le_sum
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_range] at hj
      have hkn : k ≤ n := by
        have := Finset.card_le_card hJ
        rwa [Finset.card_range] at this
      exact hq j (k - 1) (by omega) (by omega)
    rw [hcard] at h1
    linarith

theorem sum_eq_sum_image_seqOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (T : Finset (Fin n)) :
    ∑ t ∈ T, p t = ∑ j ∈ T.image (fun t => ((σ.symm t : Fin n) : ℕ)), seqOf σ p j := by
  rw [Finset.sum_image (fun _ _ _ _ h => σ.symm.injective (Fin.ext h))]
  exact Finset.sum_congr rfl fun t _ => (seqOf_symm σ p t).symm

theorem card_image_seqOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    (T.image (fun t => ((σ.symm t : Fin n) : ℕ))).card = T.card :=
  Finset.card_image_of_injective _ (fun _ _ h => σ.symm.injective (Fin.ext h))

/-- **Any `k` values of `p` sum to at most `topk p k`.** -/
theorem sum_le_topk {n : ℕ} (p : Fin n → ℝ) (T : Finset (Fin n)) :
    ∑ t ∈ T, p t ≤ topk p T.card := by
  rw [sum_eq_sum_image_seqOf (antiSort p), topk, ← card_image_seqOf (antiSort p) T]
  apply sum_le_sum_range_of_anti
  · intro a c hac hc
    exact seqOf_anti (isAntiOrd_antiSort p) hac hc
  · intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨t, -, rfl⟩ := hj
    exact Finset.mem_range.mpr ((antiSort p).symm t).2

/-- The `k` largest values of `p` sit at the positions `t` with `σ⁻¹ t < k`. -/
theorem topk_eq_sum {n : ℕ} (p : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    ((univ.filter fun t => (((antiSort p).symm t : Fin n) : ℕ) < k)).card = k ∧
      topk p k = ∑ t ∈ univ.filter (fun t => (((antiSort p).symm t : Fin n) : ℕ) < k), p t := by
  set σ := antiSort p
  have himg : (univ.filter fun t => ((σ.symm t : Fin n) : ℕ) < k).image
      (fun t => ((σ.symm t : Fin n) : ℕ)) = range k := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hj
      exact ⟨σ ⟨j, by omega⟩, by simp [hj], by simp⟩
  constructor
  · rw [← card_image_seqOf σ, himg, Finset.card_range]
  · rw [sum_eq_sum_image_seqOf σ, himg, topk]

/-! ### Majorisation -/

theorem abel_parts (a E : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, a j * (E (j + 1) - E j) =
      a N * E N - a 0 * E 0 - ∑ j ∈ range N, (a (j + 1) - a j) * E (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Majorisation**: `a` non-increasing, partial sums of `a` at most those of `d`, equal totals:
then `∑ a² ≤ ∑ a d`. -/
theorem majorize (a d : ℕ → ℝ) (n : ℕ) (ha : ∀ j, j + 1 < n → a (j + 1) ≤ a j)
    (hpart : ∀ k ≤ n, ∑ j ∈ range k, a j ≤ ∑ j ∈ range k, d j)
    (htot : ∑ j ∈ range n, a j = ∑ j ∈ range n, d j) :
    ∑ j ∈ range n, a j ^ 2 ≤ ∑ j ∈ range n, a j * d j := by
  set E : ℕ → ℝ := fun k => ∑ j ∈ range k, (d j - a j) with hE
  have hE0 : E 0 = 0 := by simp [hE]
  have hEn : E n = 0 := by
    simp only [hE, Finset.sum_sub_distrib, htot, sub_self]
  have hEnn : ∀ k ≤ n, 0 ≤ E k := by
    intro k hk
    simp only [hE, Finset.sum_sub_distrib]
    linarith [hpart k hk]
  have hstep : ∀ j, E (j + 1) - E j = d j - a j := by
    intro j
    simp only [hE, Finset.sum_range_succ]
    ring
  have key : ∑ j ∈ range n, a j * (d j - a j) =
      -∑ j ∈ range n, (a (j + 1) - a j) * E (j + 1) := by
    have := abel_parts a E n
    rw [hE0, hEn] at this
    rw [show ∑ j ∈ range n, a j * (d j - a j) = ∑ j ∈ range n, a j * (E (j + 1) - E j) from
      Finset.sum_congr rfl fun j _ => by rw [hstep]]
    linarith [this]
  have hterm : ∀ j ∈ range n, (a (j + 1) - a j) * E (j + 1) ≤ 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases Nat.lt_or_ge (j + 1) n with h | h
    · have h1 := ha j h
      have h2 := hEnn (j + 1) h.le
      nlinarith
    · have : j + 1 = n := by omega
      rw [this, hEn, mul_zero]
  have hsum := Finset.sum_nonpos hterm
  have e : ∑ j ∈ range n, a j * (d j - a j) =
      ∑ j ∈ range n, a j * d j - ∑ j ∈ range n, a j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-! ### The degree of a subspace -/

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The degree of `W` for `x` on the grid `θ 0 < … < θ m`: when the jumps of `x` lie on the grid,
the sum of the jumps of the filtration `W ∩ x_t` (main.tex, proof of Prop 4.1). -/
noncomputable def deg (θ : ℕ → ℝ) (m : ℕ) (x : Filt k V) (W : Submodule k V) : ℝ :=
  θ 0 * finrank k ↥(W ⊓ x (θ 0)) +
    ∑ l ∈ range m, (θ (l + 1) - θ l) * finrank k ↥(W ⊓ x (θ (l + 1)))

/-- The degree from the dimension counts of a family of grid values. -/
theorem deg_of_counts {θ : ℕ → ℝ} {m : ℕ} (hθ : ∀ a b, a ≤ m → b ≤ m → a < b → θ a < θ b)
    {x : Filt k V} {W : Submodule k V} {ι : Type*} (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, ∃ l ≤ m, θ l = a i)
    (hcnt : ∀ l ≤ m, finrank k ↥(W ⊓ x (θ l)) = (J.filter fun i => θ l ≤ a i).card) :
    deg θ m x W = ∑ i ∈ J, a i := by
  classical
  have hθ0 : ∀ i ∈ J, θ 0 ≤ a i := by
    intro i hi
    obtain ⟨l, hl, e⟩ := ha i hi
    rw [← e]
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h]
    · exact (hθ 0 l (Nat.zero_le _) hl h).le
  have hrepr : ∀ i ∈ J, a i = θ 0 + ∑ l ∈ range m,
      (θ (l + 1) - θ l) * (if θ (l + 1) ≤ a i then (1 : ℝ) else 0) := by
    intro i hi
    obtain ⟨l, hl, e⟩ := ha i hi
    exact grid_repr θ m hθ hl e
  unfold deg
  rw [hcnt 0 (Nat.zero_le _), Finset.filter_true_of_mem hθ0, Finset.sum_congr rfl hrepr,
    Finset.sum_add_distrib, Finset.sum_const, Finset.sum_comm, nsmul_eq_mul, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [hcnt (l + 1) (by rw [Finset.mem_range] at hl; omega), ← Finset.mul_sum,
    Finset.natCast_card_filter]

/-- Membership in a frame point, by the coordinates in the frame. -/
theorem mem_flagOfFrame_iff {ι : Type*} (b : Basis ι k V) (lam : ι → ℝ) {v : V}
    (hv : (b.repr v).support.Nonempty) (c : ℝ) :
    v ∈ flagOfFrame b lam c ↔ c ≤ (b.repr v).support.inf' hv lam := by
  rw [flagOfFrame_apply, b.mem_span_image, Finset.le_inf'_iff]
  constructor
  · intro h t ht
    exact h ht
  · intro h t ht
    exact h t ht

/-- The degree of a coordinate subspace of a frame: the sum of the frame values. -/
theorem deg_frame {θ : ℕ → ℝ} {m : ℕ} (hθ : ∀ a b, a ≤ m → b ≤ m → a < b → θ a < θ b)
    {ι : Type*} [Fintype ι] (b : Basis ι k V) (lam : ι → ℝ) (hlam : ∀ i, ∃ l ≤ m, θ l = lam i)
    (S : Finset ι) : deg θ m (flagOfFrame b lam) (span k (b '' ↑S)) = ∑ i ∈ S, lam i := by
  classical
  apply deg_of_counts hθ S lam (fun i _ => hlam i)
  intro l _
  rw [flagOfFrame_apply, span_image_inf,
    show (↑S : Set ι) ∩ {i | θ l ≤ lam i} = {i | i ∈ S ∧ θ l ≤ lam i} from rfl,
    finrank_span_image_setOf]
  congr 1
  ext i
  simp

end Flg

end PaperIII
