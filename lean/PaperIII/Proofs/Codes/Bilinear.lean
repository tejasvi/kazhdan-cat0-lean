import PaperIII.Proofs.Codes.Fourier
/-!
# Lemma 5.4 (eigenvalues of the bilinear forms graph)

`H_m = Cay(M_m(F_q), R_1)`, `R_1` the rank-one matrices. The characters of `M_m(F_q)` are
`χ_B(A) = ψ(tr BᵀA) = ψ(∑_{ij} B_ij A_ij)` for a fixed nontrivial `ψ`; they satisfy the dual
orthogonality relation, and the eigenvalue at `χ_B` is `(q^{2m−r} − 2q^m + 1)/(q^m − 1)²`,
`r = rank B` (count rank-one matrices as `u vᵀ`, `q − 1` pairs each).
-/

namespace PaperIII

open scoped BigOperators ENNReal ComplexConjugate
open Finset Matrix Module

namespace Bilinear

variable {F : Type*} [Field F] [Fintype F]

/-! ### Character sums -/

/-- A nontrivial character composed with a surjective additive map sums to zero. -/
lemma sum_char_comp_eq_zero {X : Type*} [AddCommGroup X] [Fintype X] (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1) (p : X →+ F) (hp : Function.Surjective p) : ∑ x, ψ (p x) = 0 := by
  have h : ψ.compAddMonoidHom p ≠ 1 := by
    obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
    obtain ⟨x, rfl⟩ := hp c
    exact AddChar.ne_one_iff.2 ⟨x, by simpa using hc⟩
  simpa using AddChar.sum_eq_zero_of_ne_one h

/-- `v ↦ ∑_k w_k v_k`. -/
def dotHom {κ : Type*} [Fintype κ] (w : κ → F) : (κ → F) →+ F where
  toFun v := ∑ k, w k * v k
  map_zero' := by simp
  map_add' v v' := by simp [mul_add, Finset.sum_add_distrib]

lemma dotHom_apply {κ : Type*} [Fintype κ] (w v : κ → F) : dotHom w v = ∑ k, w k * v k := rfl

lemma dotHom_surj {κ : Type*} [Fintype κ] [DecidableEq κ] {w : κ → F} (hw : w ≠ 0) :
    Function.Surjective (dotHom w) := by
  obtain ⟨k₀, hk₀⟩ : ∃ k, w k ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  intro c
  refine ⟨Pi.single k₀ (c / w k₀), ?_⟩
  rw [dotHom_apply, Finset.sum_eq_single k₀]
  · simp only [Pi.single_eq_same]; field_simp
  · intro k _ hk; simp [hk]
  · simp

lemma sum_char_dot [DecidableEq F] {κ : Type*} [Fintype κ] [DecidableEq κ] (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1)
    (w : κ → F) :
    ∑ v : κ → F, ψ (∑ k, w k * v k) =
      if w = 0 then (Fintype.card F : ℂ) ^ Fintype.card κ else 0 := by
  split_ifs with hw
  · subst hw
    simp
  · exact sum_char_comp_eq_zero ψ hψ (dotHom w) (dotHom_surj hw)

/-- The pairing `X ↦ ∑_{ij} Y_ij X_ij` on matrices. -/
def matHom {n : Type*} [Fintype n] (Y : Matrix n n F) : Matrix n n F →+ F where
  toFun X := ∑ i, ∑ j, Y i j * X i j
  map_zero' := by simp
  map_add' X X' := by simp [mul_add, Finset.sum_add_distrib]

lemma matHom_apply {n : Type*} [Fintype n] (Y X : Matrix n n F) :
    matHom Y X = ∑ i, ∑ j, Y i j * X i j := rfl

lemma matHom_surj {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n F} (hY : Y ≠ 0) :
    Function.Surjective (matHom Y) := by
  obtain ⟨k, l, hkl⟩ : ∃ k l, Y k l ≠ 0 := by
    by_contra h; push Not at h; exact hY (Matrix.ext h)
  intro c
  refine ⟨Matrix.single k l (c / Y k l), ?_⟩
  rw [matHom_apply, Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp only [Matrix.single_apply_same]; field_simp
  · intro j _ hj; simp [Matrix.single_apply_of_col_ne _ _ (Ne.symm hj)]
  · simp
  · intro i _ hi
    simp [Matrix.single_apply_of_row_ne (Ne.symm hi)]
  · simp

/-- Dual orthogonality for the characters `χ_B(X) = ψ(∑ B_ij X_ij)` of `M_n(F)`. -/
lemma sum_char_mat {n : Type*} [Fintype n] [DecidableEq n] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (X : Matrix n n F) [DecidableEq (Matrix n n F)] :
    ∑ B : Matrix n n F, ψ (∑ i, ∑ j, B i j * X i j) =
      if X = 0 then (Fintype.card (Matrix n n F) : ℂ) else 0 := by
  split_ifs with hX
  · subst hX; simp
  · have : ∀ B : Matrix n n F, ∑ i, ∑ j, B i j * X i j = matHom X B := fun B => by
      simp only [matHom_apply, mul_comm]
    simp_rw [this]
    exact sum_char_comp_eq_zero ψ hψ (matHom X) (matHom_surj hX)

/-! ### Matrices: trace pairing and rank one -/

variable {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq F]

lemma trace_transpose_mul_eq (B A : Matrix n n F) :
    Matrix.trace (B.transpose * A) = ∑ i, ∑ j, B i j * A i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma rank_eq_zero_iff (A : Matrix n n F) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold Matrix.rank at h
    rw [Submodule.finrank_eq_zero] at h
    ext i j
    have hm : A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    have := congrFun hm i
    simpa [Matrix.mulVec_single_one] using this
  · rintro rfl; exact Matrix.rank_zero

lemma vecMulVec_ne_zero {u v : n → F} (hu : u ≠ 0) (hv : v ≠ 0) : Matrix.vecMulVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  intro h
  have := congrFun (congrFun h i) j
  simp only [Matrix.vecMulVec_apply, Matrix.zero_apply] at this
  exact mul_ne_zero hi hj this

lemma rank_vecMulVec_eq_one {u v : n → F} (hu : u ≠ 0) (hv : v ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le u v)
  rw [Nat.one_le_iff_ne_zero, Ne, rank_eq_zero_iff]
  exact vecMulVec_ne_zero hu hv

lemma exists_vecMulVec_of_rank_one {R : Matrix n n F} (hR : R.rank = 1) :
    ∃ u v : n → F, u ≠ 0 ∧ v ≠ 0 ∧ R = Matrix.vecMulVec u v := by
  have hR' := hR
  unfold Matrix.rank at hR'
  obtain ⟨⟨u, hu_mem⟩, hu0, hspan⟩ := finrank_eq_one_iff'.1 hR'
  have hcol : ∀ j, ∃ c : F, c • u = R *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨c, hc⟩ := hspan ⟨R *ᵥ Pi.single j 1, LinearMap.mem_range.2 ⟨Pi.single j 1, rfl⟩⟩
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  choose v hv using hcol
  have hReq : R = Matrix.vecMulVec u v := by
    ext i j
    have := congrFun (hv j) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] at this
    rw [Matrix.vecMulVec_apply, ← this, mul_comm]
  refine ⟨u, v, ?_, ?_, hReq⟩
  · intro h; apply hu0; ext1; exact h
  · intro h
    rw [h, Matrix.vecMulVec_zero] at hReq
    rw [hReq, Matrix.rank_zero] at hR
    exact zero_ne_one hR

/-- The pairs `(u, v)` of nonzero vectors. -/
def pairsNZ : Finset ((n → F) × (n → F)) :=
  (Finset.univ.erase 0) ×ˢ (Finset.univ.erase 0)

/-- The rank-one matrices, as a finset. -/
noncomputable def rankOneFS : Finset (Matrix n n F) := by
  classical exact Finset.univ.filter fun R : Matrix n n F => R.rank = 1

lemma mem_rankOneFS {R : Matrix n n F} : R ∈ (rankOneFS : Finset (Matrix n n F)) ↔ R.rank = 1 := by
  classical
  unfold rankOneFS
  simp

lemma maps_to_rankOne :
    ∀ x ∈ (pairsNZ : Finset ((n → F) × (n → F))),
      Matrix.vecMulVec x.1 x.2 ∈ (rankOneFS : Finset (Matrix n n F)) := by
  intro x hx
  simp only [pairsNZ, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hx
  rw [mem_rankOneFS]
  exact rank_vecMulVec_eq_one hx.1 hx.2

lemma fiber_card {R : Matrix n n F} (hR : R.rank = 1) :
    ((pairsNZ : Finset ((n → F) × (n → F))).filter
      (fun x => Matrix.vecMulVec x.1 x.2 = R)).card = Fintype.card F - 1 := by
  obtain ⟨u₀, v₀, hu₀, hv₀, rfl⟩ := exists_vecMulVec_of_rank_one hR
  obtain ⟨i₀, hi₀⟩ : ∃ i, u₀ i ≠ 0 := by
    by_contra h; push Not at h; exact hu₀ (funext h)
  obtain ⟨j₀, hj₀⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra h; push Not at h; exact hv₀ (funext h)
  have himage : (pairsNZ : Finset ((n → F) × (n → F))).filter
      (fun x => Matrix.vecMulVec x.1 x.2 = Matrix.vecMulVec u₀ v₀) =
      (Finset.univ : Finset Fˣ).image (fun c : Fˣ => ((c : F) • u₀, ((c⁻¹ : Fˣ) : F) • v₀)) := by
    ext ⟨u, v⟩
    simp only [pairsNZ, Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_image, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, heq⟩
      have hcol : ∀ i k, u i * v k = u₀ i * v₀ k := fun i k => by
        have := congrFun (congrFun heq i) k
        simpa [Matrix.vecMulVec_apply] using this
      have hvj : v j₀ ≠ 0 := by
        intro h0
        have := hcol i₀ j₀
        rw [h0, mul_zero] at this
        exact mul_ne_zero hi₀ hj₀ this.symm
      have hc : v₀ j₀ / v j₀ ≠ 0 := div_ne_zero hj₀ hvj
      refine ⟨Units.mk0 _ hc, ?_, ?_⟩
      · funext i
        have := hcol i j₀
        simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this
      · funext k
        have h1 := hcol i₀ k
        have h2 := hcol i₀ j₀
        simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Pi.smul_apply, smul_eq_mul, inv_div]
        have hui : u i₀ ≠ 0 := by
          intro h0; rw [h0, zero_mul] at h2; exact mul_ne_zero hi₀ hj₀ h2.symm
        field_simp
        -- from h1, h2: v k * v₀ j₀ = v j₀ * v₀ k
        have : u i₀ * (v j₀ * v₀ k) = u i₀ * (v k * v₀ j₀) := by
          calc u i₀ * (v j₀ * v₀ k) = (u i₀ * v j₀) * v₀ k := by ring
            _ = (u₀ i₀ * v₀ j₀) * v₀ k := by rw [h2]
            _ = (u₀ i₀ * v₀ k) * v₀ j₀ := by ring
            _ = (u i₀ * v k) * v₀ j₀ := by rw [h1]
            _ = u i₀ * (v k * v₀ j₀) := by ring
        have := mul_left_cancel₀ hui this
        linear_combination this
    · rintro ⟨c, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h
        apply hu₀
        have := congrArg (fun w => ((c⁻¹ : Fˣ) : F) • w) h
        simpa [smul_smul] using this
      · intro h
        apply hv₀
        have := congrArg (fun w => (c : F) • w) h
        simpa [smul_smul] using this
      · ext i k
        simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        have : (c : F) * ((c⁻¹ : Fˣ) : F) = 1 := by simp
        linear_combination (u₀ i * v₀ k) * this
  rw [himage, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_units]
  intro c c' h
  simp only [Prod.mk.injEq] at h
  have := congrFun h.1 i₀
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact Units.ext (mul_right_cancel₀ hi₀ this)

/-- `∑_{(u,v) nonzero} g(u vᵀ) = (q − 1) ∑_{R ∈ R_1} g(R)`. -/
lemma sum_pairsNZ_eq {M : Type*} [AddCommMonoid M] (g : Matrix n n F → M) :
    ∑ x ∈ (pairsNZ : Finset ((n → F) × (n → F))), g (Matrix.vecMulVec x.1 x.2) =
      ∑ R ∈ (rankOneFS : Finset (Matrix n n F)), (Fintype.card F - 1) • g R := by
  rw [← Finset.sum_fiberwise_of_maps_to' maps_to_rankOne g]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [Finset.sum_const, fiber_card (mem_rankOneFS.1 hR)]

/-! ### The eigenvalue sums -/

lemma card_erase_zero :
    ((Finset.univ : Finset (n → F)).erase 0).card = Fintype.card F ^ Fintype.card n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun]

lemma card_pairsNZ :
    (pairsNZ : Finset ((n → F) × (n → F))).card = (Fintype.card F ^ Fintype.card n - 1) ^ 2 := by
  rw [pairsNZ, Finset.card_product, card_erase_zero, sq]

/-- `(q − 1) |R_1| = (q^m − 1)²`. -/
lemma card_rankOneFS_mul :
    (Fintype.card F - 1) * (rankOneFS : Finset (Matrix n n F)).card =
      (Fintype.card F ^ Fintype.card n - 1) ^ 2 := by
  have h := sum_pairsNZ_eq (n := n) (F := F) (M := ℕ) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← card_pairsNZ, h, mul_comm]

lemma card_ker_transpose (B : Matrix n n F) :
    ((Finset.univ : Finset (n → F)).filter (fun u => Bᵀ *ᵥ u = 0)).card =
      Fintype.card F ^ (Fintype.card n - B.rank) := by
  have h1 := (Bᵀ.mulVecLin).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : finrank F (LinearMap.range Bᵀ.mulVecLin) = B.rank := by
    rw [← Matrix.rank_transpose B]; rfl
  have h3 : Nat.card (LinearMap.ker Bᵀ.mulVecLin) =
      Fintype.card F ^ finrank F (LinearMap.ker Bᵀ.mulVecLin) := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  have h4 : ((Finset.univ : Finset (n → F)).filter (fun u => Bᵀ *ᵥ u = 0)).card =
      Nat.card (LinearMap.ker Bᵀ.mulVecLin) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by
      simp [LinearMap.mem_ker, Matrix.mulVec_transpose])
  rw [h4, h3]
  congr 1
  omega

lemma sum_all_pairs (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (B : Matrix n n F) :
    ∑ u : n → F, ∑ v : n → F, ψ (∑ i, ∑ j, B i j * (u i * v j)) =
      (Fintype.card F : ℂ) ^ (2 * Fintype.card n - B.rank) := by
  have hrw : ∀ u v : n → F, ∑ i, ∑ j, B i j * (u i * v j) = ∑ j, (Bᵀ *ᵥ u) j * v j := by
    intro u v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hrw, sum_char_dot ψ hψ]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_ker_transpose,
    nsmul_eq_mul]
  push_cast
  rw [← pow_add]
  congr 1
  have := Matrix.rank_le_card_width B
  omega

lemma sum_pairsNZ_char (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (B : Matrix n n F) :
    ∑ x ∈ (pairsNZ : Finset ((n → F) × (n → F))), ψ (∑ i, ∑ j, B i j * (x.1 i * x.2 j)) =
      (Fintype.card F : ℂ) ^ (2 * Fintype.card n - B.rank) -
        2 * (Fintype.card F : ℂ) ^ Fintype.card n + 1 := by
  rw [pairsNZ, Finset.sum_product]
  dsimp only
  have h1 : ∀ u : n → F,
      ∑ v ∈ (Finset.univ : Finset (n → F)).erase 0, ψ (∑ i, ∑ j, B i j * (u i * v j)) =
        ∑ v : n → F, ψ (∑ i, ∑ j, B i j * (u i * v j)) - 1 := by
    intro u
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_all_pairs ψ hψ B]
  simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, AddChar.map_zero_eq_one,
    Finset.sum_const, Finset.card_univ, card_erase_zero, Fintype.card_fun, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos)]
  push_cast
  ring

/-- `(q − 1) ∑_{R ∈ R_1} ψ(⟨B, R⟩) = q^{2m − r} − 2 q^m + 1`. -/
lemma sum_rankOne_char (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (B : Matrix n n F) :
    ((Fintype.card F : ℂ) - 1) *
        ∑ R ∈ (rankOneFS : Finset (Matrix n n F)), ψ (∑ i, ∑ j, B i j * R i j) =
      (Fintype.card F : ℂ) ^ (2 * Fintype.card n - B.rank) -
        2 * (Fintype.card F : ℂ) ^ Fintype.card n + 1 := by
  rw [← sum_pairsNZ_char ψ hψ B]
  have h := sum_pairsNZ_eq (n := n) (F := F) (fun R => ψ (∑ i, ∑ j, B i j * R i j))
  simp only [Matrix.vecMulVec_apply] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card F)]
  simp

end Bilinear

open Bilinear in
/-- **Lemma 5.4** (main.tex l.533–538). -/
theorem lem_bilinear : stmt_lem_bilinear := by
  intro F _ _ m hm
  classical
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set q : ℕ := Fintype.card F with hq_def
  have hq2 : 2 ≤ q := by
    have := Fintype.one_lt_card (α := F)
    omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hcardn : Fintype.card (Fin (m' + 1)) = m' + 1 := Fintype.card_fin _
  have he : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
  set FS : Finset (Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) := rankOneFS with hFS_def
  have hcard_sub : Nat.card (RankOne F (m' + 1)) = FS.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun R => mem_rankOneFS)
  have hcard_sub' : Fintype.card (RankOne F (m' + 1)) = FS.card :=
    Fintype.card_of_subtype _ (fun R => mem_rankOneFS)
  have hsum_sub : ∀ g : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F → ℂ,
      (∑ᶠ R : RankOne F (m' + 1), g R.1) = ∑ R ∈ FS, g R := by
    intro g
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype _ (fun R => mem_rankOneFS) g).symm
  -- `(q − 1)|R_1| = (q^m − 1)²`, over `ℝ` and `ℂ`
  have hcardR : ((q : ℝ) - 1) * (FS.card : ℝ) = ((q : ℝ) ^ (m' + 1) - 1) ^ 2 := by
    have h := card_rankOneFS_mul (F := F) (n := Fin (m' + 1))
    rw [hcardn] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card F),
      Nat.cast_sub (Nat.one_le_pow _ _ (Fintype.card_pos : 0 < Fintype.card F))] at h'
    push_cast at h'
    exact h'
  have hcardC : ((q : ℂ) - 1) * (FS.card : ℂ) = ((q : ℂ) ^ (m' + 1) - 1) ^ 2 := by
    have := congrArg (Complex.ofReal) hcardR
    push_cast at this
    exact this
  have hq1R : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq1C : (q : ℂ) - 1 ≠ 0 := by
    intro h
    apply hq1R
    exact_mod_cast h
  have hqmR : (q : ℝ) ^ (m' + 1) - 1 > 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) ^ (m' + 1) :=
      le_trans hqR (le_self_pow₀ (by linarith) (by omega))
    linarith
  have hFSR : (FS.card : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hcardR
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the eigenvalue
    intro ψ hψ B A
    have htr : ∀ R : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F,
        ψ (Matrix.trace (B.transpose * (A + R))) =
          ψ (Matrix.trace (B.transpose * A)) * ψ (∑ i, ∑ j, B i j * R i j) := by
      intro R
      rw [Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul, trace_transpose_mul_eq B R]
    rw [hsum_sub (fun R => ψ (Matrix.trace (B.transpose * (A + R)))), hcard_sub]
    simp_rw [htr]
    rw [← Finset.mul_sum]
    have hX := sum_rankOne_char ψ hψ B (n := Fin (m' + 1))
    rw [hcardn] at hX
    have key : (∑ R ∈ FS, ψ (∑ i, ∑ j, B i j * R i j)) / (FS.card : ℂ) =
        ((q : ℂ) ^ (2 * (m' + 1) - B.rank) - 2 * (q : ℂ) ^ (m' + 1) + 1) /
          ((q : ℂ) ^ (m' + 1) - 1) ^ 2 := by
      rw [← hX, ← hcardC, mul_div_mul_left _ _ hq1C]
    rw [mul_div_assoc, key, mul_comm]
  · -- `γ_H`
    obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
      have : 1 < Fintype.card (AddChar F ℂ) := by rw [AddChar.card_eq]; omega
      exact Fintype.exists_ne_of_one_lt_card this 1
    let χ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F →
        AddChar (Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) ℂ :=
      fun B => ψ.compAddMonoidHom (matHom B)
    have hχ : ∀ B X, χ B X = ψ (∑ i, ∑ j, B i j * X i j) := fun B X => rfl
    have hχ0 : χ 0 = 1 := by
      ext X
      rw [hχ]
      simp
    have hdual : ∀ X : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F, ∑ B, χ B X =
        if X = 0 then (Fintype.card (Matrix (Fin (m' + 1)) (Fin (m' + 1)) F) : ℂ) else 0 := by
      intro X
      simp_rw [hχ]
      exact sum_char_mat ψ hψ X
    -- the eigenvalues
    have heig : ∀ B, Fourier.eig (fun R : RankOne F (m' + 1) => R.1) (χ B) =
        ((q : ℝ) ^ (2 * (m' + 1) - B.rank) - 2 * (q : ℝ) ^ (m' + 1) + 1) /
          ((q : ℝ) ^ (m' + 1) - 1) ^ 2 := by
      intro B
      unfold Fourier.eig
      have hX := sum_rankOne_char ψ hψ B (n := Fin (m' + 1))
      rw [hcardn] at hX
      set X := ∑ R ∈ FS, ψ (∑ i, ∑ j, B i j * R i j) with hX_def
      have hsumre : ∑ R : RankOne F (m' + 1), (χ B R.1).re = X.re := by
        rw [hX_def, Complex.re_sum]
        exact (Finset.sum_subtype _ (fun R => mem_rankOneFS)
          (fun R => (ψ (∑ i, ∑ j, B i j * R i j)).re)).symm
      rw [hsumre, hcard_sub']
      have hXre : X.re * ((q : ℝ) - 1) =
          (q : ℝ) ^ (2 * (m' + 1) - B.rank) - 2 * (q : ℝ) ^ (m' + 1) + 1 := by
        have h1 : ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
        have h2 : ((q : ℂ) ^ (2 * (m' + 1) - B.rank) - 2 * (q : ℂ) ^ (m' + 1) + 1) =
            (((q : ℝ) ^ (2 * (m' + 1) - B.rank) - 2 * (q : ℝ) ^ (m' + 1) + 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, h2] at hX
        have := congrArg Complex.re hX
        rw [Complex.re_ofReal_mul, Complex.ofReal_re] at this
        rw [← this]; ring
      rw [div_eq_div_iff hFSR (by positivity), ← hcardR]
      linear_combination (FS.card : ℝ) * hXre
    -- a rank-one matrix
    set e : Fin (m' + 1) → F := Pi.single 0 1 with he_def
    have he0 : e ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [he_def] at this
    set j₁ := Matrix.vecMulVec e e with hj₁_def
    have hrank1 : j₁.rank = 1 := rank_vecMulVec_eq_one he0 he0
    have : Nonempty (RankOne F (m' + 1)) := ⟨⟨j₁, hrank1⟩⟩
    have hj₁ : Fourier.eig (fun R : RankOne F (m' + 1) => R.1) (χ j₁) < 1 := by
      rw [heig j₁, hrank1, he, div_lt_one (by positivity)]
      have : (q : ℝ) ^ (2 * m' + 1) < (q : ℝ) ^ (2 * (m' + 1)) :=
        pow_lt_pow_right₀ (by linarith) (by omega)
      have hsq : ((q : ℝ) ^ (m' + 1) - 1) ^ 2 =
          (q : ℝ) ^ (2 * (m' + 1)) - 2 * (q : ℝ) ^ (m' + 1) + 1 := by ring
      linarith
    have hmax : ∀ B, B ≠ 0 → Fourier.eig (fun R : RankOne F (m' + 1) => R.1) (χ B) ≤
        Fourier.eig (fun R : RankOne F (m' + 1) => R.1) (χ j₁) := by
      intro B hB
      rw [heig B, heig j₁, hrank1]
      have hr : 1 ≤ B.rank := by
        rw [Nat.one_le_iff_ne_zero, Ne, Bilinear.rank_eq_zero_iff]; exact hB
      have : (q : ℝ) ^ (2 * (m' + 1) - B.rank) ≤ (q : ℝ) ^ (2 * (m' + 1) - 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      gcongr
    rw [Fourier.gammaHCayAdd_eq_of_chars (fun R : RankOne F (m' + 1) => R.1) χ 0 hχ0 hdual j₁ hj₁
      hmax]
    congr 1
    rw [heig j₁, hrank1, he]
    have hden : (q : ℝ) ^ (m' + 1) - 1 ≠ 0 := hqmR.ne'
    have hden2 : ((q : ℝ) ^ (m' + 1) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have h1m : 1 - ((q : ℝ) ^ (2 * m' + 1) - 2 * (q : ℝ) ^ (m' + 1) + 1) /
        ((q : ℝ) ^ (m' + 1) - 1) ^ 2 =
        ((q : ℝ) - 1) * (q : ℝ) ^ (2 * m' + 1) / ((q : ℝ) ^ (m' + 1) - 1) ^ 2 := by
      rw [eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2]; ring
    rw [h1m, one_div_div]
  · -- `< q/(q − 1)`
    rw [he, div_lt_div_iff₀ (mul_pos (by linarith) (by positivity)) (by linarith)]
    have h1 : (q : ℝ) ^ (2 * m' + 1) * (q : ℝ) = ((q : ℝ) ^ (m' + 1)) ^ 2 := by ring
    have h2 : (0 : ℝ) < (q : ℝ) ^ (m' + 1) - 1 := hqmR
    nlinarith
  · -- `q/(q − 1) ≤ 2`
    rw [div_le_iff₀ (by linarith)]
    linarith

end PaperIII
