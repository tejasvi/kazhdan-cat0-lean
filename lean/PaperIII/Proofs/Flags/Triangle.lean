import PaperIII.Proofs.Flags.Triangle1
import PaperIII.Proofs.Flags.CorBarrier
/-!
# The triangle inequality for `d_flag` (part of Prop 4.1), and Cor 6.28

The elementary route.
1. **Ky Fan bound.** If `b'` is a common frame of `x, y` with values `λ, μ`, then for every
   subspace `W` of dimension `k`: `deg_x(W) − deg_y(W) ≤` the sum of the `k` largest `λ_i − μ_i`.
   Proof: take a basis `b*` adapted to `y` and to the filtration that `x` induces on `W`. The
   matrix of `b*` in `b'` is invertible, so some permutation `π` has `b*_i` involving `b'_{π i}`
   for all `i`. Then `x`-level`(b*_i) ≤ λ_{π i}` and `μ*_i ≤ μ_{π i}`, and the latter are equalities
   since both sides sum to `0`.
2. **Subadditivity.** For a coordinate subspace `W` of a common frame of `x, z`,
   `deg_x W − deg_z W = (deg_x W − deg_y W) + (deg_y W − deg_z W)`; so the top-`k` sums are
   subadditive.
3. **Majorisation** gives `|λ − ν|² ≤ ⟨λ − ν, a + b⟩` for the sorted vectors, and Cauchy–Schwarz
   finishes.
-/

namespace PaperIII

open Module Submodule Finset

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem le_of_sq_le_mul {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 ≤ A * B) : A ≤ B := by
  rcases eq_or_lt_of_le hA with h0 | hpos
  · rw [← h0]
    exact hB
  · exact le_of_mul_le_mul_left (by nlinarith : A * A ≤ A * B) hpos

/-- **The Ky Fan bound.** -/
theorem kyfan {θ : ℕ → ℝ} {m : ℕ} (hθ : ∀ a b, a ≤ m → b ≤ m → a < b → θ a < θ b)
    {x y : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y) (b' : Basis (Fin (finrank k V)) k V)
    (lam mu : Fin (finrank k V) → ℝ) (ex : x = flagOfFrame b' lam)
    (ey : y = flagOfFrame b' mu) (hmu0 : ∑ i, mu i = 0)
    (hlam : ∀ i, ∃ l ≤ m, θ l = lam i) (hmu : ∀ i, ∃ l ≤ m, θ l = mu i) (W : Submodule k V) :
    deg θ m x W - deg θ m y W ≤ topk (lam - mu) (finrank k W) := by
  classical
  -- a basis adapted to `y` and to the filtration that `x` induces on `W`
  set C₂ : Set (Submodule k V) := {U | ∃ c, U = W ⊓ x c} ∪ {W} with hC₂
  have hC₂ch : IsChain (· ≤ ·) C₂ := by
    rintro U hU U' hU' _
    rcases hU with ⟨c, rfl⟩ | hU <;> rcases hU' with ⟨c', rfl⟩ | hU'
    · rcases le_total c c' with h | h
      · exact Or.inr (inf_le_inf_left W (hx.anti h))
      · exact Or.inl (inf_le_inf_left W (hx.anti h))
    · rw [Set.mem_singleton_iff.mp hU']
      exact Or.inl inf_le_left
    · rw [Set.mem_singleton_iff.mp hU]
      exact Or.inr inf_le_left
    · rw [Set.mem_singleton_iff.mp hU, Set.mem_singleton_iff.mp hU']
      exact Or.inl le_rfl
  obtain ⟨bs, hbs⟩ := exists_basis_adapted (Set.range y) C₂
    (isChain_range_of_antitone hy.anti) hC₂ch
  have hys := eq_flagOfFrame_of_adapted hy bs (fun s => hbs (y s) (Or.inl ⟨s, rfl⟩))
  set mus : Fin (finrank k V) → ℝ := fun i => sSup {t | bs i ∈ y t} with hmus
  -- a permutation along which the change-of-basis matrix has no zero entry
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (finrank k V)), ∀ i, b'.repr (bs i) (π i) ≠ 0 := by
    have hdet : (b'.toMatrix bs).det ≠ 0 := by
      rw [← Basis.det_apply]
      exact (b'.isUnit_det bs).ne_zero
    rw [Matrix.det_apply] at hdet
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
    refine ⟨π, fun i => ?_⟩
    have hprod : ∏ i, b'.toMatrix bs (π i) i ≠ 0 := by
      intro h
      apply hπ
      rw [h, smul_zero]
    have := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    rwa [Basis.toMatrix_apply] at this
  have hsupp : ∀ i, (b'.repr (bs i)).support.Nonempty :=
    fun i => ⟨π i, Finsupp.mem_support_iff.mpr (hπ i)⟩
  set a : Fin (finrank k V) → ℝ := fun i => (b'.repr (bs i)).support.inf' (hsupp i) lam with ha
  have hmemx : ∀ i c, bs i ∈ x c ↔ c ≤ a i := by
    intro i c
    rw [ex]
    exact mem_flagOfFrame_iff b' lam (hsupp i) c
  have hal : ∀ i, a i ≤ lam (π i) :=
    fun i => Finset.inf'_le _ (Finsupp.mem_support_iff.mpr (hπ i))
  -- the `y`-values of `b*` match those of `b'` along `π`
  have hmule : ∀ i, mus i ≤ mu (π i) := by
    intro i
    have h1 : bs i ∈ y (mus i) := by
      rw [hys]
      exact subset_span ⟨i, le_refl (mus i), rfl⟩
    rw [ey, mem_flagOfFrame_iff b' mu (hsupp i)] at h1
    exact le_trans h1 (Finset.inf'_le _ (Finsupp.mem_support_iff.mpr (hπ i)))
  have hmus0 : ∑ i, mus i = 0 := by
    have := hy
    rw [hys] at this
    exact (isWFlag_flagOfFrame_iff bs mus).mp this
  have hmueq : ∀ i, mus i = mu (π i) := by
    have hs : ∑ i, (mu (π i) - mus i) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp π mu, hmu0, hmus0, sub_zero]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hmule i))).mp hs i
      (Finset.mem_univ i)
    linarith
  -- the coordinate description of `W`
  set J : Finset (Fin (finrank k V)) := univ.filter fun i => bs i ∈ W with hJ
  have hW : W = span k (bs '' {i | bs i ∈ W}) := hbs W (Or.inr (Or.inr rfl))
  have hWJ : finrank k W = J.card := by
    have h := finrank_span_image_setOf bs (fun i => bs i ∈ W)
    rw [← hW] at h
    exact h
  -- the counts for `x` and `y`
  have hcx : ∀ l ≤ m, finrank k ↥(W ⊓ x (θ l)) = (J.filter fun i => θ l ≤ a i).card := by
    intro l _
    have h := hbs (W ⊓ x (θ l)) (Or.inr (Or.inl ⟨θ l, rfl⟩))
    have h2 := finrank_span_image_setOf bs (fun i => bs i ∈ W ⊓ x (θ l))
    rw [← h] at h2
    rw [h2, hJ, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [Submodule.mem_inf, hmemx]
  have hcy : ∀ l ≤ m, finrank k ↥(W ⊓ y (θ l)) = (J.filter fun i => θ l ≤ mus i).card := by
    intro l _
    have e : W ⊓ y (θ l) = span k (bs '' ({i | bs i ∈ W} ∩ {i | θ l ≤ mus i})) := by
      rw [← span_image_inf, ← hW, hys]
      rfl
    rw [e, show {i | bs i ∈ W} ∩ {i | θ l ≤ mus i} = {i | bs i ∈ W ∧ θ l ≤ mus i} from rfl,
      finrank_span_image_setOf, hJ, Finset.filter_filter]
  have hga : ∀ i ∈ J, ∃ l ≤ m, θ l = a i := by
    intro i _
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_inf' (hsupp i) lam
    obtain ⟨l, hl, e⟩ := hlam t
    exact ⟨l, hl, by rw [e, ha]; exact ht.symm⟩
  have hgm : ∀ i ∈ J, ∃ l ≤ m, θ l = mus i := by
    intro i _
    obtain ⟨l, hl, e⟩ := hmu (π i)
    exact ⟨l, hl, by rw [e, hmueq i]⟩
  rw [deg_of_counts hθ J a hga hcx, deg_of_counts hθ J mus hgm hcy, hWJ]
  calc ∑ i ∈ J, a i - ∑ i ∈ J, mus i = ∑ i ∈ J, (a i - mus i) := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ J, (lam - mu) (π i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Pi.sub_apply, hmueq i]
        linarith [hal i]
    _ = ∑ t ∈ J.map π.toEmbedding, (lam - mu) t := by rw [Finset.sum_map]; rfl
    _ ≤ topk (lam - mu) (J.map π.toEmbedding).card := sum_le_topk _ _
    _ = topk (lam - mu) J.card := by rw [Finset.card_map]

/-- **The triangle inequality for `d_flag`** (part of Prop 4.1), by the elementary route:
Ky Fan bound, subadditivity of top-`k` sums, majorisation, Cauchy–Schwarz. -/
theorem flagDist_triangle {x y z : Filt k V} (hx : IsWFlag x) (hy : IsWFlag y)
    (hz : IsWFlag z) : flagDist x z ≤ flagDist x y + flagDist y z := by
  classical
  obtain ⟨b₁, l₁, n₁, ex₁, ez₁, hl₁, hn₁⟩ := exists_common_frame hx hz
  obtain ⟨b₂, l₂, m₂, ex₂, ey₂, hl₂, hm₂⟩ := exists_common_frame hx hy
  obtain ⟨b₃, m₃, n₃, ey₃, ez₃, hm₃, hn₃⟩ := exists_common_frame hy hz
  -- a grid carrying all frame values
  set T : Finset ℝ := insert 0 (univ.image l₁ ∪ univ.image n₁ ∪ univ.image l₂ ∪
    univ.image m₂ ∪ univ.image m₃ ∪ univ.image n₃) with hT
  obtain ⟨θ, m, hθ, hθS, -⟩ := exists_grid T (Finset.insert_nonempty _ _)
  have g1 : ∀ i, ∃ l ≤ m, θ l = l₁ i := fun i => hθS _ (by simp [hT])
  have g2 : ∀ i, ∃ l ≤ m, θ l = n₁ i := fun i => hθS _ (by simp [hT])
  have g3 : ∀ i, ∃ l ≤ m, θ l = l₂ i := fun i => hθS _ (by simp [hT])
  have g4 : ∀ i, ∃ l ≤ m, θ l = m₂ i := fun i => hθS _ (by simp [hT])
  have g5 : ∀ i, ∃ l ≤ m, θ l = m₃ i := fun i => hθS _ (by simp [hT])
  have g6 : ∀ i, ∃ l ≤ m, θ l = n₃ i := fun i => hθS _ (by simp [hT])
  -- subadditivity of the top-`k` sums
  have hkey : ∀ kk ≤ (finrank k V), topk (l₁ - n₁) kk ≤ topk (l₂ - m₂) kk + topk (m₃ - n₃) kk := by
    intro kk hkk
    obtain ⟨hcard, htop⟩ := topk_eq_sum (l₁ - n₁) hkk
    set S := univ.filter fun t => (((antiSort (l₁ - n₁)).symm t : Fin (finrank k V)) : ℕ) < kk with hS
    set W := span k (b₁ '' ↑S) with hW
    have hWk : finrank k W = kk := by
      rw [hW, show (↑S : Set (Fin (finrank k V))) = {i | i ∈ S} from rfl, finrank_span_image_setOf]
      rw [← hcard]
      congr 1
      ext i
      simp
    have h1 : deg θ m x W = ∑ t ∈ S, l₁ t := by rw [ex₁]; exact deg_frame hθ b₁ l₁ g1 S
    have h3 : deg θ m z W = ∑ t ∈ S, n₁ t := by rw [ez₁]; exact deg_frame hθ b₁ n₁ g2 S
    have k12 := kyfan hθ hx hy b₂ l₂ m₂ ex₂ ey₂ hm₂ g3 g4 W
    have k23 := kyfan hθ hy hz b₃ m₃ n₃ ey₃ ez₃ hn₃ g5 g6 W
    rw [hWk] at k12 k23
    rw [htop]
    have : ∑ t ∈ S, (l₁ - n₁) t = ∑ t ∈ S, l₁ t - ∑ t ∈ S, n₁ t := by
      rw [← Finset.sum_sub_distrib]
      rfl
    linarith
  -- majorisation
  set a : ℕ → ℝ := seqOf (antiSort (l₁ - n₁)) (l₁ - n₁) with ha
  set b : ℕ → ℝ := seqOf (antiSort (l₂ - m₂)) (l₂ - m₂) with hb
  set c : ℕ → ℝ := seqOf (antiSort (m₃ - n₃)) (m₃ - n₃) with hc
  have hsum0 : ∀ f g : Fin (finrank k V) → ℝ, ∑ i, f i = 0 → ∑ i, g i = 0 → ∑ i, (f - g) i = 0 := by
    intro f g hf hg
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hf, hg, sub_zero]
  have hmaj := majorize a (fun j => b j + c j) (finrank k V)
    (fun j hj => seqOf_anti (isAntiOrd_antiSort _) (Nat.le_succ j) hj)
    (fun kk hkk => by
      rw [Finset.sum_add_distrib]
      exact hkey kk hkk)
    (by
      rw [Finset.sum_add_distrib, ha, hb, hc, sum_seqOf, sum_seqOf, sum_seqOf,
        hsum0 _ _ hl₁ hn₁, hsum0 _ _ hl₂ hm₂, hsum0 _ _ hm₃ hn₃, add_zero])
  -- the distances
  have hd : ∀ (bb : Basis (Fin (finrank k V)) k V) (f g : Fin (finrank k V) → ℝ),
      flagDist (flagOfFrame bb f) (flagOfFrame bb g) =
        Real.sqrt (∑ j ∈ range (finrank k V), seqOf (antiSort (f - g)) (f - g) j ^ 2) := by
    intro bb f g
    rw [flagDist, flagDistSq_flagOfFrame, sum_seqOf_sq]
    rfl
  have hxz : flagDist x z = Real.sqrt (∑ j ∈ range (finrank k V), a j ^ 2) := by rw [ex₁, ez₁, hd]
  have hxy : flagDist x y = Real.sqrt (∑ j ∈ range (finrank k V), b j ^ 2) := by rw [ex₂, ey₂, hd]
  have hyz : flagDist y z = Real.sqrt (∑ j ∈ range (finrank k V), c j ^ 2) := by rw [ey₃, ez₃, hd]
  rw [hxz, hxy, hyz]
  have hA2 : Real.sqrt (∑ j ∈ range (finrank k V), a j ^ 2) ^ 2 = ∑ j ∈ range (finrank k V), a j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (a j))
  have cs1 := Real.sum_mul_le_sqrt_mul_sqrt (range (finrank k V)) a b
  have cs2 := Real.sum_mul_le_sqrt_mul_sqrt (range (finrank k V)) a c
  have hsplit : ∑ j ∈ range (finrank k V), a j * (b j + c j) =
      ∑ j ∈ range (finrank k V), a j * b j + ∑ j ∈ range (finrank k V), a j * c j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmaj' : ∑ j ∈ range (finrank k V), a j ^ 2 ≤ ∑ j ∈ range (finrank k V), a j * (b j + c j) := hmaj
  apply le_of_sq_le_mul (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [hA2, mul_add]
  linarith

end Flg

/-- **Corollary 6.28** (main.tex l.1145–1149), unconditionally: `Flg.cor_barrier_of_triangle`
with the triangle inequality `Flg.flagDist_triangle`. -/
theorem cor_barrier : stmt_cor_barrier := by
  intro p _ _ k _ V _ _ _ ρ x hx
  exact Flg.cor_barrier_of_triangle p ρ x hx fun y z w hy hz hw => Flg.flagDist_triangle hy hz hw

end PaperIII
