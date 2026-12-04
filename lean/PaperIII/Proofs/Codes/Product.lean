import PaperIII.Proofs.Codes.QCube
/-!
# Tensor (product) codes, Corollary 6.9 parts 1–2

* `Tensor.minDist_tensorCode`: `d(C₁ ⊗ C₂) = d(C₁) d(C₂)` (rows and columns of a codeword of the
  tensor code are codewords; [MS77, Ch. 18 §2]);
* for a full-row-rank generator matrix `G` of `C₁` with columns `s_a`:
  `Θ(X) = (s_aᵀ X s_b)_{a,b}` is a linear isomorphism `M_m(F) ≅ C₁ ⊗ C₁`, so
  `(C₁ ⊗ C₁)^* ≅ M_m(F)` with `ev_{(a,b)} ↦ s_a s_bᵀ` (`Product.dualEquiv`).
-/

namespace PaperIII

open scoped BigOperators ENNReal
open Finset Module

namespace Tensor

variable {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma tensorCode_slices {C₁ : Submodule F (ι → F)} {C₂ : Submodule F (κ → F)} {w : ι × κ → F}
    (hw : w ∈ tensorCode C₁ C₂) :
    (∀ b, (fun a => w (a, b)) ∈ C₁) ∧ (∀ a, (fun b => w (a, b)) ∈ C₂) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, ψ, hψ, rfl⟩ := hx
    constructor
    · intro b
      have : (fun a => φ a * ψ b) = ψ b • φ := by funext a; simp [mul_comm]
      rw [this]; exact C₁.smul_mem _ hφ
    · intro a
      have : (fun b => φ a * ψ b) = φ a • ψ := by funext b; simp
      rw [this]; exact C₂.smul_mem _ hψ
  | zero => exact ⟨fun _ => C₁.zero_mem, fun _ => C₂.zero_mem⟩
  | add x y _ _ hx hy =>
    exact ⟨fun b => C₁.add_mem (hx.1 b) (hy.1 b), fun a => C₂.add_mem (hx.2 a) (hy.2 a)⟩
  | smul c x _ hx => exact ⟨fun b => C₁.smul_mem c (hx.1 b), fun a => C₂.smul_mem c (hx.2 a)⟩

lemma minDist_le_wt {μ : Type*} [Fintype μ] {S : Set (μ → F)} {c : μ → F} (hc : c ∈ S)
    (hc0 : c ≠ 0) : minDist S ≤ QCube.wt c := by
  rw [QCube.minDist_eq_sInf_wt]
  exact Nat.sInf_le ⟨c, hc, hc0, rfl⟩

lemma minDist_eq_zero_of_forall {μ : Type*} [Fintype μ] {S : Set (μ → F)}
    (h : ∀ c ∈ S, c = 0) : minDist S = 0 := by
  rw [QCube.minDist_eq_sInf_wt]
  convert Nat.sInf_empty
  ext w
  constructor
  · rintro ⟨c, hc, hne, -⟩
    exact absurd (h c hc) hne
  · intro h; exact h.elim

lemma wt_prod_eq_sum (w : ι × κ → F) : QCube.wt w = ∑ b, QCube.wt (fun a => w (a, b)) := by
  classical
  rw [← QCube.card_filter_ne_eq_wt w]
  simp_rw [← QCube.card_filter_ne_eq_wt, Finset.card_filter]
  rw [Fintype.sum_prod_type_right]

lemma wt_mul_const [DecidableEq F] (φ : ι → F) (c : F) :
    QCube.wt (fun a => φ a * c) = if c = 0 then 0 else QCube.wt φ := by
  split_ifs with hc
  · subst hc
    simp [QCube.wt]
  · unfold QCube.wt
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp [hc])

lemma wt_pure (φ : ι → F) (ψ : κ → F) :
    QCube.wt (fun p : ι × κ => φ p.1 * ψ p.2) = QCube.wt φ * QCube.wt ψ := by
  classical
  rw [wt_prod_eq_sum]
  simp only [wt_mul_const]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  exact QCube.card_filter_ne_eq_wt ψ

lemma wt_tensor_ge {C₁ : Submodule F (ι → F)} {C₂ : Submodule F (κ → F)} {w : ι × κ → F}
    (hw : w ∈ tensorCode C₁ C₂) (hw0 : w ≠ 0) :
    minDist (C₁ : Set (ι → F)) * minDist (C₂ : Set (κ → F)) ≤ QCube.wt w := by
  classical
  obtain ⟨⟨a₀, b₀⟩, h0⟩ : ∃ p, w p ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  have hrow : (fun b => w (a₀, b)) ∈ C₂ := (tensorCode_slices hw).2 a₀
  have hrow0 : (fun b => w (a₀, b)) ≠ 0 := fun h => h0 (congrFun h b₀)
  have hB := minDist_le_wt (SetLike.mem_coe.2 hrow) hrow0
  rw [wt_prod_eq_sum]
  calc minDist (C₁ : Set (ι → F)) * minDist (C₂ : Set (κ → F))
      ≤ minDist (C₁ : Set (ι → F)) * QCube.wt (fun b => w (a₀, b)) := Nat.mul_le_mul_left _ hB
    _ = ∑ b ∈ Finset.univ.filter (fun b => w (a₀, b) ≠ 0), minDist (C₁ : Set (ι → F)) := by
        rw [Finset.sum_const, smul_eq_mul, QCube.card_filter_ne_eq_wt, mul_comm]
    _ ≤ ∑ b ∈ Finset.univ.filter (fun b => w (a₀, b) ≠ 0), QCube.wt (fun a => w (a, b)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [Finset.mem_filter] at hb
        exact minDist_le_wt (SetLike.mem_coe.2 ((tensorCode_slices hw).1 b))
          fun h => hb.2 (congrFun h a₀)
    _ ≤ ∑ b, QCube.wt (fun a => w (a, b)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- `d(C₁ ⊗ C₂) = d(C₁) d(C₂)`. -/
theorem minDist_tensorCode (C₁ : Submodule F (ι → F)) (C₂ : Submodule F (κ → F)) :
    minDist (tensorCode C₁ C₂ : Set (ι × κ → F)) =
      minDist (C₁ : Set (ι → F)) * minDist (C₂ : Set (κ → F)) := by
  classical
  by_cases h1 : C₁ = ⊥
  · have hz : minDist (C₁ : Set (ι → F)) = 0 :=
      minDist_eq_zero_of_forall fun c hc => by rw [h1] at hc; exact (Submodule.mem_bot F).1 hc
    rw [hz, zero_mul]
    refine minDist_eq_zero_of_forall fun w hw => funext fun p => ?_
    have := (tensorCode_slices hw).1 p.2
    rw [h1, Submodule.mem_bot] at this
    exact congrFun this p.1
  by_cases h2 : C₂ = ⊥
  · have hz : minDist (C₂ : Set (κ → F)) = 0 :=
      minDist_eq_zero_of_forall fun c hc => by rw [h2] at hc; exact (Submodule.mem_bot F).1 hc
    rw [hz, mul_zero]
    refine minDist_eq_zero_of_forall fun w hw => funext fun p => ?_
    have := (tensorCode_slices hw).2 p.1
    rw [h2, Submodule.mem_bot] at this
    exact congrFun this p.2
  -- codewords of minimum weight
  have hne1 : {w | ∃ c ∈ (C₁ : Set (ι → F)), c ≠ 0 ∧ QCube.wt c = w}.Nonempty := by
    obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff C₁).1 h1
    exact ⟨_, φ, hφ, hφ0, rfl⟩
  have hne2 : {w | ∃ c ∈ (C₂ : Set (κ → F)), c ≠ 0 ∧ QCube.wt c = w}.Nonempty := by
    obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff C₂).1 h2
    exact ⟨_, φ, hφ, hφ0, rfl⟩
  obtain ⟨φ₀, hφ₀, hφ₀0, hφ₀w⟩ := Nat.sInf_mem hne1
  obtain ⟨ψ₀, hψ₀, hψ₀0, hψ₀w⟩ := Nat.sInf_mem hne2
  rw [← QCube.minDist_eq_sInf_wt] at hφ₀w hψ₀w
  have hpure : (fun p : ι × κ => φ₀ p.1 * ψ₀ p.2) ∈ tensorCode C₁ C₂ :=
    Submodule.subset_span ⟨φ₀, hφ₀, ψ₀, hψ₀, rfl⟩
  have hpure0 : (fun p : ι × κ => φ₀ p.1 * ψ₀ p.2) ≠ 0 := by
    obtain ⟨a, ha⟩ : ∃ a, φ₀ a ≠ 0 := by
      by_contra h; push Not at h; exact hφ₀0 (funext h)
    obtain ⟨b, hb⟩ : ∃ b, ψ₀ b ≠ 0 := by
      by_contra h; push Not at h; exact hψ₀0 (funext h)
    intro h
    exact mul_ne_zero ha hb (congrFun h (a, b))
  apply le_antisymm
  · have := minDist_le_wt (SetLike.mem_coe.2 hpure) hpure0
    rwa [wt_pure, hφ₀w, hψ₀w] at this
  · rw [QCube.minDist_eq_sInf_wt (tensorCode C₁ C₂ : Set (ι × κ → F))]
    have hne : {w | ∃ c ∈ (tensorCode C₁ C₂ : Set (ι × κ → F)), c ≠ 0 ∧ QCube.wt c = w}.Nonempty :=
      ⟨_, _, hpure, hpure0, rfl⟩
    apply le_csInf hne
    rintro w ⟨c, hc, hc0, rfl⟩
    exact wt_tensor_ge hc hc0

end Tensor

namespace Product

variable {F : Type*} [Field F] {m N₁ : ℕ} (G : Matrix (Fin m) (Fin N₁) F)

/-- `Θ(X) = (s_aᵀ X s_b)_{a,b} = (∑_{ij} X_ij G_ia G_jb)_{a,b}`. -/
def Theta : Matrix (Fin m) (Fin m) F →ₗ[F] (Fin N₁ × Fin N₁ → F) where
  toFun X := fun p => ∑ i, ∑ j, X i j * (G i p.1 * G j p.2)
  map_add' X Y := by
    funext p
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    funext p
    simp [mul_assoc, Finset.mul_sum]

lemma Theta_apply (X : Matrix (Fin m) (Fin m) F) (p : Fin N₁ × Fin N₁) :
    Theta G X p = ∑ i, ∑ j, X i j * (G i p.1 * G j p.2) := rfl

lemma mulVecLin_transpose_injective (hG : G.rank = m) : Function.Injective G.transpose.mulVecLin := by
  have h1 := (G.transpose.mulVecLin).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have h2 : finrank F (LinearMap.range G.transpose.mulVecLin) = m := by
    have : finrank F (LinearMap.range G.transpose.mulVecLin) = G.transpose.rank := rfl
    rw [this, Matrix.rank_transpose, hG]
  have h3 : finrank F (LinearMap.ker G.transpose.mulVecLin) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h3
  exact LinearMap.ker_eq_bot.1 h3

lemma Theta_injective (hG : G.rank = m) : Function.Injective (Theta G) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  have hinj := mulVecLin_transpose_injective G hG
  have h1 : ∀ b, (fun i => ∑ j, X i j * G j b) = 0 := by
    intro b
    apply hinj
    rw [map_zero]
    funext a
    have := congrFun hX (a, b)
    rw [Theta_apply, Pi.zero_apply] at this
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply]
    rw [← this]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ext i j
  have h2 : X i = 0 := by
    apply hinj
    rw [map_zero]
    funext b
    have := congrFun (h1 b) i
    simp only [Pi.zero_apply] at this
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact congrFun h2 j

/-- The row space `C₁ = span{rows of G}`. -/
abbrev rowCode : Submodule F (Fin N₁ → F) := Submodule.span F (Set.range G)

lemma Theta_mem (X : Matrix (Fin m) (Fin m) F) :
    Theta G X ∈ tensorCode (rowCode G) (rowCode G) := by
  have : Theta G X = ∑ i, ∑ j, X i j • (fun p : Fin N₁ × Fin N₁ => G i p.1 * G j p.2) := by
    funext p
    simp [Theta_apply, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨G i, Submodule.subset_span ⟨i, rfl⟩, G j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

lemma tensor_le_range : tensorCode (rowCode G) (rowCode G) ≤ LinearMap.range (Theta G) := by
  rw [tensorCode, Submodule.span_le]
  rintro w ⟨φ, hφ, ψ, hψ, rfl⟩
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hφ
  obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hψ
  refine ⟨Matrix.vecMulVec x y, ?_⟩
  funext p
  rw [Theta_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul_sum]
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `M_m(F) ≅ C₁ ⊗ C₁`. -/
noncomputable def ThetaEquiv (hG : G.rank = m) :
    Matrix (Fin m) (Fin m) F ≃ₗ[F] tensorCode (rowCode G) (rowCode G) :=
  LinearEquiv.ofBijective ((Theta G).codRestrict _ (Theta_mem G))
    ⟨(LinearMap.injective_codRestrict_iff _).2 (Theta_injective G hG), fun w => by
      obtain ⟨X, hX⟩ := tensor_le_range G w.2
      exact ⟨X, Subtype.ext hX⟩⟩

lemma ThetaEquiv_apply (hG : G.rank = m) (X : Matrix (Fin m) (Fin m) F) :
    (ThetaEquiv G hG X : Fin N₁ × Fin N₁ → F) = Theta G X := rfl

/-- `Hom_F(M_m(F), F) ≅ M_m(F)`, `ξ ↦ (ξ(E_ij))_{ij}`. -/
noncomputable def dualMatrixEquiv : Dual F (Matrix (Fin m) (Fin m) F) ≃+ Matrix (Fin m) (Fin m) F where
  toFun ξ := fun i j => ξ (Matrix.single i j 1)
  invFun Y :=
    { toFun := fun X => ∑ i, ∑ j, Y i j * X i j
      map_add' := fun X X' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c X => by simp [Finset.mul_sum, mul_left_comm] }
  left_inv ξ := by
    ext X
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : F) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  right_inv Y := by
    ext i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [Matrix.single_apply_same]
    · intro j' _ hj'; simp [Matrix.single_apply_of_col_ne _ _ (Ne.symm hj')]
    · simp
    · intro i' _ hi'
      simp [Matrix.single_apply_of_row_ne (Ne.symm hi')]
    · simp
  map_add' ξ ξ' := by
    ext i j
    rfl

/-- `(C₁ ⊗ C₁)^* ≅ M_m(F)`. -/
noncomputable def dualEquiv (hG : G.rank = m) :
    Dual F (tensorCode (rowCode G) (rowCode G)) ≃+ Matrix (Fin m) (Fin m) F :=
  (ThetaEquiv G hG).dualMap.toAddEquiv.trans dualMatrixEquiv

lemma dualEquiv_apply (hG : G.rank = m) (ξ : Dual F (tensorCode (rowCode G) (rowCode G)))
    (i j : Fin m) : dualEquiv G hG ξ i j = ξ (ThetaEquiv G hG (Matrix.single i j 1)) := rfl

omit [Field F] in
lemma codeGens_apply' {K : Type*} [Field K] {μ : Type*} (C : Submodule K (μ → K)) (P : μ) (c : Kˣ)
    (φ : C) : codeGens C (P, c) φ = (c : K) * (φ : μ → K) P := by
  simp [codeGens, evalDual]

lemma dualEquiv_codeGens (hG : G.rank = m) (P : Fin N₁ × Fin N₁) (c : Fˣ) :
    dualEquiv G hG (codeGens (tensorCode (rowCode G) (rowCode G)) (P, c)) =
      (c : F) • Matrix.vecMulVec (fun i => G i P.1) (fun j => G j P.2) := by
  ext i j
  rw [dualEquiv_apply, codeGens_apply', ThetaEquiv_apply, Theta_apply,
    Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [Matrix.single_apply_same, Matrix.vecMulVec_apply]
  · intro j' _ hj'; simp [Matrix.single_apply_of_col_ne _ _ (Ne.symm hj')]
  · simp
  · intro i' _ hi'
    simp [Matrix.single_apply_of_row_ne (Ne.symm hi')]
  · simp

end Product

end PaperIII
