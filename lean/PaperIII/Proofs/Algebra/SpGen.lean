import PaperIII.Proofs.Algebra.RandomSubspace
/-!
# L3: symplectic transvections; `Sp_{2N}(F)` is transitive on `F^{2N} ∖ 0`

`J = [[0, −1], [1, 0]]` (Mathlib's `Matrix.J`), `Sp = {A : A J Aᵀ = J}`, `ω(u, x) = u ⬝ (J x)`.
* `spTransvMat u c = 1 + c · u (uᵀ J)` lies in `Sp` (`spTransvMat_mem`) and acts by
  `x ↦ x + c ω(u, x) u` (`spTransvMat_mulVec`);
* `Sp_transitive`: for `x, y ≠ 0`, one or two symplectic transvections map `x` to `y` (the
  random-elements step of Theorem 6.5 for `𝒢 = Sp_{2N}`, main.tex l.823);
* `SpRep`, `Sp_avg_finrank_le`: the bound `𝔼 dim(A ∩ gB) ≤ max(0, a + b − N) + log_q 2`.
-/

namespace PaperIII

namespace L3

open Matrix

section SpRing

variable {l : Type*} [Fintype l] [DecidableEq l] {F : Type*} [CommRing F]

/-- The symplectic form `ω(u, x) = u ⬝ (J x)`. -/
def omega (u x : l ⊕ l → F) : F := u ⬝ᵥ (J l F *ᵥ x)

theorem omega_self (x : l ⊕ l → F) : omega x x = 0 := by
  unfold omega J
  rw [fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Function.comp_apply, zero_mulVec, neg_mulVec, one_mulVec, Pi.zero_apply, Pi.neg_apply,
    zero_add, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  ring

theorem omega_antisymm (u x : l ⊕ l → F) : omega x u = -omega u x := by
  unfold omega
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, dotProduct_comm, neg_mulVec,
    dotProduct_neg]

theorem omega_sub_left (a b x : l ⊕ l → F) : omega (a - b) x = omega a x - omega b x := by
  unfold omega
  rw [sub_dotProduct]

/-- The symplectic transvection `1 + c · u (uᵀ J)`. -/
def spTransvMat (u : l ⊕ l → F) (c : F) : Matrix (l ⊕ l) (l ⊕ l) F :=
  1 + c • vecMulVec u (u ᵥ* J l F)

theorem spTransvMat_mulVec (u : l ⊕ l → F) (c : F) (x : l ⊕ l → F) :
    spTransvMat u c *ᵥ x = x + (c * omega u x) • u := by
  unfold spTransvMat omega
  rw [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    ← dotProduct_mulVec]

theorem J_mulVec_vecMul_J (u : l ⊕ l → F) : J l F *ᵥ (u ᵥ* J l F) = u := by
  rw [← mulVec_transpose, mulVec_mulVec, J_transpose, Matrix.mul_neg, J_squared, neg_neg,
    one_mulVec]

theorem vecMul_J_vecMul_J (u : l ⊕ l → F) : u ᵥ* J l F ᵥ* J l F = -u := by
  rw [vecMul_vecMul, J_squared, vecMul_neg, vecMul_one]

/-- Symplectic transvections are symplectic. -/
theorem spTransvMat_mem (u : l ⊕ l → F) (c : F) : spTransvMat u c ∈ symplecticGroup l F := by
  rw [SymplecticGroup.mem_iff]
  unfold spTransvMat
  rw [transpose_add, transpose_one, transpose_smul, transpose_vecMulVec]
  have h1 : vecMulVec u (u ᵥ* J l F) * J l F = -vecMulVec u u := by
    rw [vecMulVec_mul, vecMul_J_vecMul_J, ← neg_vecMulVec, neg_vecMulVec]
    ext a b
    simp [vecMulVec_apply]
  have h2 : J l F * vecMulVec (u ᵥ* J l F) u = vecMulVec u u := by
    rw [mul_vecMulVec, J_mulVec_vecMul_J]
  have h3 : vecMulVec u (u ᵥ* J l F) * J l F * vecMulVec (u ᵥ* J l F) u = 0 := by
    rw [h1, Matrix.neg_mul, vecMulVec_mul_vecMulVec, dotProduct_comm]
    have : u ⬝ᵥ (u ᵥ* J l F) = 0 := by
      rw [← mulVec_transpose, J_transpose, neg_mulVec, dotProduct_neg]
      have := omega_self u
      unfold omega at this
      rw [this, neg_zero]
    rw [dotProduct_comm, this, zero_smul]
    ext a b
    simp
  have h3' : -vecMulVec u u * vecMulVec (u ᵥ* J l F) u = 0 := by
    rw [← h1]
    exact h3
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, h1, h2, h3']
  simp

end SpRing

section Sp

variable {l : Type*} [Fintype l] [DecidableEq l] {F : Type*} [Field F]

/-- `Sp_{2N}(F)` is transitive on `F^{2N} ∖ 0`. -/
theorem Sp_transitive : ∀ v w : l ⊕ l → F, v ≠ 0 → w ≠ 0 →
    ∃ g : symplecticGroup l F, (g : Matrix (l ⊕ l) (l ⊕ l) F) *ᵥ v = w := by
  -- one transvection suffices when `ω(w, v) ≠ 0`
  have one_step : ∀ v w : l ⊕ l → F, omega w v ≠ 0 →
      ∃ g : symplecticGroup l F, (g : Matrix (l ⊕ l) (l ⊕ l) F) *ᵥ v = w := by
    intro v w hwv
    refine ⟨⟨spTransvMat (w - v) (omega w v)⁻¹, spTransvMat_mem _ _⟩, ?_⟩
    show spTransvMat (w - v) (omega w v)⁻¹ *ᵥ v = w
    rw [spTransvMat_mulVec, omega_sub_left, omega_self, sub_zero, inv_mul_cancel₀ hwv, one_smul]
    abel
  -- a vector pairing nontrivially with a given nonzero vector
  have exists_pair : ∀ v : l ⊕ l → F, v ≠ 0 → ∃ a, omega v (Pi.single a 1) ≠ 0 := by
    intro v hv
    by_contra h
    push Not at h
    apply hv
    have hvJ : v ᵥ* J l F = 0 := by
      funext a
      have := h a
      unfold omega at this
      rw [dotProduct_mulVec, dotProduct_single, mul_one] at this
      exact this
    have := vecMul_J_vecMul_J v
    rw [hvJ, zero_vecMul] at this
    exact neg_eq_zero.mp this.symm
  intro v w hv hw
  by_cases hwv : omega w v ≠ 0
  · exact one_step v w hwv
  push Not at hwv
  -- find `z` with `ω(v, z) ≠ 0` and `ω(w, z) ≠ 0`
  obtain ⟨a, ha⟩ := exists_pair v hv
  obtain ⟨b, hb⟩ := exists_pair w hw
  have hz : ∃ z, omega v z ≠ 0 ∧ omega w z ≠ 0 := by
    by_cases h1 : omega w (Pi.single a 1) ≠ 0
    · exact ⟨_, ha, h1⟩
    by_cases h2 : omega v (Pi.single b 1) ≠ 0
    · exact ⟨_, h2, hb⟩
    push Not at h1 h2
    refine ⟨Pi.single a 1 + Pi.single b 1, ?_, ?_⟩
    · unfold omega at ha h2 ⊢
      rw [mulVec_add, dotProduct_add, h2, add_zero]
      exact ha
    · unfold omega at hb h1 ⊢
      rw [mulVec_add, dotProduct_add, h1, zero_add]
      exact hb
  obtain ⟨z, hvz, hwz⟩ := hz
  obtain ⟨g₁, hg₁⟩ := one_step v z (by rw [omega_antisymm]; exact neg_ne_zero.mpr hvz)
  obtain ⟨g₂, hg₂⟩ := one_step z w hwz
  refine ⟨g₂ * g₁, ?_⟩
  show ((g₂ : Matrix (l ⊕ l) (l ⊕ l) F) * (g₁ : Matrix (l ⊕ l) (l ⊕ l) F)) *ᵥ v = w
  rw [← mulVec_mulVec, hg₁, hg₂]

variable (l F) in
/-- `Sp_{2N}(F)` acting on `F^{2N}`, viewed as a representation over a subfield `k`. -/
def SpRep (k : Type*) [Field k] [Algebra k F] :
    Representation k (symplecticGroup l F) (l ⊕ l → F) where
  toFun g := (Matrix.mulVecLin (g : Matrix (l ⊕ l) (l ⊕ l) F)).restrictScalars k
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp

theorem SpRep_apply (k : Type*) [Field k] [Algebra k F] (g : symplecticGroup l F)
    (v : l ⊕ l → F) : SpRep l F k g v = (g : Matrix (l ⊕ l) (l ⊕ l) F) *ᵥ v := rfl

attribute [local simp] SpRep_apply

/-- **Random elements of `Sp_{2N}(F)`**: `𝔼_g dim_k(A ∩ gB) ≤ max(0, a + b − dim) + log_q 2`
(`F` finite with subfield `k = F_q`, `l` nonempty). -/
theorem Sp_avg_finrank_le (k : Type*) [Field k] [Fintype k] [Algebra k F] [Fintype F]
    [Nonempty l] (A B : Submodule k (l ⊕ l → F)) :
    avg (fun g : symplecticGroup l F => (Module.finrank k ↥(A ⊓ B.map (SpRep l F k g)) : ℝ)) ≤
      max 0 ((Module.finrank k A : ℝ) + Module.finrank k B - Module.finrank k (l ⊕ l → F)) +
        Real.logb (Fintype.card k) 2 := by
  have : FiniteDimensional k F := Module.Finite.of_finite
  have : Finite (symplecticGroup l F) := Subtype.finite
  have hN : 2 ≤ Module.finrank k (l ⊕ l → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_sum]
    have h1 : 1 ≤ Module.finrank k F := Module.finrank_pos
    have h2 : 1 ≤ Fintype.card l := Fintype.card_pos
    nlinarith
  exact avg_finrank_inf_map_le (SpRep l F k) Sp_transitive A B hN

end Sp

end L3

end PaperIII
