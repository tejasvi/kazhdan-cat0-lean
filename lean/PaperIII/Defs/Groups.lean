import PaperIII.Defs.Poincare
/-!
# The paper: group-theoretic notions (main.tex §3, §6)

Definitional choices (see `lean/STATEMENTS.md`):
* `[a,b] = a⁻¹b⁻¹ab` (`pcomm`), `[a,b,c] = [[a,b],c]` (main.tex l.266). The group
  `G(K_d, F_p)` is the presented group `⟨x₁..x_d | x_i^p, [x_i,x_j,x_i] (i ≠ j)⟩` (l.280).
* **Zassenhaus degree** `D(f)` of `f` in the free group `F = F(x₁..x_d)`: the paper (l.266) uses
  the Magnus embedding `x_i ↦ 1 + u_i`; here `D(f) = sup {n : f − 1 ∈ Mⁿ}` with `M` the
  augmentation ideal of `F_p[F]` (the Zassenhaus filtration `D_n F = {f : f − 1 ∈ Mⁿ}`). The two
  agree (Ershov12 §3.1: "D(f) = n if and only if f ∈ D_n F \ D_{n+1} F"); `D(1) = ∞`.
* **Golod–Shafarevich condition** (l.272–274): `∃ τ ∈ (0,1)`, `1 − |X|τ + H_R(τ) < 0` with
  `H_R(τ) = ∑_{r ∈ R} τ^{D(r)}`, evaluated in `[0,∞]` (so a divergent `H_R(τ)` fails the
  condition) and written as `1 + H_R(τ) < |X| τ`.
* **Pro-`p` completion infinite**: `Γ` has normal subgroups of `p`-power index of unbounded index.
  (The pro-`p` completion `lim Γ/N` over normal `N` of `p`-power index is infinite iff these
  indices are unbounded.)
* **Property (T)** (BHV08 Def. 1.1.3, for discrete groups): there are a finite `Q ⊆ Γ` and
  `ε > 0` such that every unitary representation on a complex Hilbert space with a
  `(Q,ε)`-invariant unit vector has a nonzero invariant vector. Hilbert spaces range over the
  same universe as `Γ`.
* **Residually-`p`**: every `g ≠ 1` survives in a quotient by a normal subgroup of `p`-power
  index. **`p`-torsion**: every element has `p`-power order.
-/

namespace PaperIII

open scoped ENNReal

universe u

section Presentations

/-- The relators `x_i^p` and `[x_i,x_j,x_i]` (`i ≠ j`) of `G(K_d, F_p)` (main.tex l.280). -/
def kmsRels (d p : ℕ) : Set (FreeGroup (Fin d)) :=
  {r | ∃ i : Fin d, r = FreeGroup.of i ^ p} ∪
    {r | ∃ i j : Fin d, i ≠ j ∧ r = pcomm (pcomm (FreeGroup.of i) (FreeGroup.of j)) (FreeGroup.of i)}

/-- The basic Kac–Moody–Steinberg group `G(K_d, F_p)` (main.tex l.280). -/
abbrev GKd (d p : ℕ) := PresentedGroup (kmsRels d p)

/-- The generator `x_i` of `G(K_d, F_p)`. -/
def GKd.x (d p : ℕ) (i : Fin d) : GKd d p := PresentedGroup.of i

end Presentations

section Zassenhaus

variable (p : ℕ) {F : Type*} [Group F]

/-- The augmentation ideal `M ⊆ F_p[F]` (spanned by the `g − 1`), as an `F_p`-subspace. -/
noncomputable def augIdeal (F : Type*) [Group F] : Submodule (ZMod p) (MonoidAlgebra (ZMod p) F) :=
  Submodule.span (ZMod p) (Set.range fun g : F => MonoidAlgebra.of (ZMod p) F g - 1)

/-- The Zassenhaus degree `D(f) = sup {n : f − 1 ∈ Mⁿ} ∈ ℕ ∪ {∞}` (main.tex l.266). -/
noncomputable def zDeg (f : F) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : MonoidAlgebra.of (ZMod p) F f - 1 ∈ augIdeal p F ^ n), (n : ℕ∞)

/-- `τ^e` for `e ∈ ℕ ∪ {∞}`, with `τ^∞ = 0`. -/
noncomputable def epow (τ : ℝ≥0∞) (e : ℕ∞) : ℝ≥0∞ := if e = ⊤ then 0 else τ ^ e.toNat

/-- `H_R(τ) = ∑_{r ∈ R} τ^{D(r)}` in `[0,∞]`. -/
noncomputable def gsH {d : ℕ} (R : Set (FreeGroup (Fin d))) (τ : ℝ) : ℝ≥0∞ :=
  ∑' r : R, epow (ENNReal.ofReal τ) (zDeg p (r : FreeGroup (Fin d)))

/-- The Golod–Shafarevich condition for `⟨x₁..x_d | R⟩` (main.tex l.272–274). -/
def GSCondition (d : ℕ) (R : Set (FreeGroup (Fin d))) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ 1 + gsH p R τ < (d : ℝ≥0∞) * ENNReal.ofReal τ

end Zassenhaus

section Properties

variable (p : ℕ) (Γ : Type u) [Group Γ]

/-- The pro-`p` completion of `Γ` is infinite: `Γ` has normal subgroups of `p`-power index of
arbitrarily large index. -/
def ProPCompletionInfinite : Prop :=
  ∀ N : ℕ, ∃ H : Subgroup Γ, H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧ N ≤ H.index

/-- `Γ` is residually-`p`. -/
def IsResiduallyP : Prop :=
  ∀ g : Γ, g ≠ 1 → ∃ H : Subgroup Γ, H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧ g ∉ H

/-- `Γ` is a `p`-torsion group: every element has `p`-power order. -/
def IsPTorsion : Prop := ∀ g : Γ, ∃ e : ℕ, g ^ (p ^ e) = 1

/-- Kazhdan's property (T) for a discrete group (BHV08, Definition 1.1.3). -/
def HasPropertyT : Prop :=
  ∃ (Q : Finset Γ) (ε : ℝ), 0 < ε ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Γ →* (H ≃ₗᵢ[ℂ] H)),
      (∃ ξ : H, ξ ≠ 0 ∧ ∀ g ∈ Q, ‖π g ξ - ξ‖ < ε * ‖ξ‖) → ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η

end Properties

section Elementary

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]
  {W : Type*} [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W]

variable {n : ℕ}

/-- The elementary matrix `e_ij(c) ∈ SL_n(A)` (`i ≠ j`) over a commutative ring. -/
def slElem {A : Type*} [CommRing A] {i j : Fin n} (h : i ≠ j) (c : A) :
    Matrix.SpecialLinearGroup (Fin n) A :=
  ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j h c⟩

/-- Ordered pairs of distinct indices. -/
abbrev OffDiag (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≠ ij.2}

/-- The square-zero part `v ↦ e_i (r · v_j)` of the action of `e_ij(r)` on `Wⁿ`. -/
def elemNil (i j : Fin n) (r : R) : Module.End k (Fin n → W) :=
  (LinearMap.single k (fun _ : Fin n => W) i).comp
    ((Module.toModuleEnd k (S := R) W r).comp (LinearMap.proj j))

/-- The `k`-linear automorphism of `Wⁿ` induced by the elementary matrix `e_ij(r)` (`i ≠ j`):
`v ↦ v + e_i (r · v_j)`, with inverse induced by `e_ij(−r)`. -/
def elemGL {i j : Fin n} (hij : i ≠ j) (r : R) : LinearMap.GeneralLinearGroup k (Fin n → W) where
  val := 1 + elemNil i j r
  inv := 1 + elemNil i j (-r)
  val_inv := by
    ext v l x
    simp [elemNil, Pi.single_apply, hij.symm, neg_smul]
    split_ifs <;> abel
  inv_val := by
    ext v l x
    simp [elemNil, Pi.single_apply, hij.symm, neg_smul]
    split_ifs <;> abel

variable (k R W n) in
/-- `G_W`: the image of `EL_n(R)` in `GL_k(Wⁿ)`, i.e. the subgroup generated by the images of all
elementary matrices `e_ij(r)`, `i ≠ j`, `r ∈ R` (main.tex l.732). -/
def imageEL : Subgroup (LinearMap.GeneralLinearGroup k (Fin n → W)) :=
  Subgroup.closure {g | ∃ (ij : OffDiag n) (r : R), g = elemGL ij.2 r}

/-- The multiset `S = {e_ij(r)^{±1} : i ≠ j, r ∈ X}` mapped to `G_W` (with multiplicities),
indexed by `(i,j)`, `r ∈ X` and the sign (`true` ↦ `+1`); `e_ij(r)^{-1} = e_ij(−r)`. -/
def elemFamily (X : Finset R) : OffDiag n × X × Bool → imageEL k R W n :=
  fun a => ⟨elemGL a.1.2 (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)),
    Subgroup.subset_closure ⟨a.1, _, rfl⟩⟩

end Elementary

section Algebras

variable (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- `R_{≤a}`: the `k`-span of the products of at most `a` elements of `X`, the empty product
being `1` (main.tex l.1019). -/
def algBall (X : Set R) (a : ℕ) : Submodule k R :=
  ⨆ j ∈ Finset.range (a + 1), Submodule.span k X ^ j

/-- `β(a) = dim_k R_{≤a}`. -/
noncomputable def algGrowth (X : Set R) (a : ℕ) : ℕ := Module.finrank k (algBall k X a)

end Algebras

end PaperIII

namespace PaperIII

section Block

open Matrix

variable {F : Type*} [Field F] {m k : ℕ}

/-- The block matrix with `B ∈ M_k(F)` in block `(i,j)` and `0` elsewhere, on the index set
`Fin m × Fin k` (block, position in block). -/
def blockN (i j : Fin m) (B : Matrix (Fin k) (Fin k) F) : Matrix (Fin m × Fin k) (Fin m × Fin k) F :=
  Matrix.of fun p q => if p.1 = i ∧ q.1 = j then B p.2 q.2 else 0

theorem blockTriangular_one_add_blockN {i j : Fin m} (h : i < j) (B : Matrix (Fin k) (Fin k) F) :
    (1 + blockN i j B).BlockTriangular Prod.fst := by
  intro p q hqp
  have hpq : p ≠ q := by
    rintro rfl
    exact lt_irrefl _ hqp
  have hne : ¬(p.1 = i ∧ q.1 = j) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2] at hqp
    exact absurd hqp (not_lt.mpr h.le)
  simp only [Matrix.add_apply, Matrix.one_apply_ne hpq, blockN, Matrix.of_apply, zero_add, hne,
    ite_false]

theorem det_one_add_blockN_of_lt {i j : Fin m} (h : i < j) (B : Matrix (Fin k) (Fin k) F) :
    (1 + blockN i j B).det = 1 := by
  rw [(blockTriangular_one_add_blockN h B).det]
  apply Finset.prod_eq_one
  intro a _
  have hsq : (1 + blockN i j B).toSquareBlock Prod.fst a = 1 := by
    ext ⟨p, hp⟩ ⟨q, hq⟩
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.add_apply, blockN]
    have hne : ¬(p.1 = i ∧ q.1 = j) := by
      rintro ⟨h1, h2⟩
      have : i = j := by rw [← h1, ← h2, hp, hq]
      exact (ne_of_lt h) this
    simp only [hne, ite_false, add_zero]
    by_cases hpq : p = q
    · subst hpq
      simp
    · rw [Matrix.one_apply_ne hpq, Matrix.one_apply_ne]
      intro h'
      exact hpq (congrArg Subtype.val h')
  rw [hsq, Matrix.det_one]

theorem transpose_blockN (i j : Fin m) (B : Matrix (Fin k) (Fin k) F) :
    (blockN i j B)ᵀ = blockN j i Bᵀ := by
  ext p q
  simp only [Matrix.transpose_apply, blockN, Matrix.of_apply]
  by_cases h : q.1 = i ∧ p.1 = j
  · simp only [h, and_self, ite_true]
  · have h' : ¬(p.1 = j ∧ q.1 = i) := fun h' => h ⟨h'.2, h'.1⟩
    simp only [h, h', ite_false]

theorem transpose_one_add_blockN (i j : Fin m) (B : Matrix (Fin k) (Fin k) F) :
    (1 + blockN i j B)ᵀ = 1 + blockN j i Bᵀ := by
  rw [Matrix.transpose_add, Matrix.transpose_one, transpose_blockN]

theorem det_one_add_blockN {i j : Fin m} (h : i ≠ j) (B : Matrix (Fin k) (Fin k) F) :
    (1 + blockN i j B).det = 1 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact det_one_add_blockN_of_lt h' B
  · rw [← Matrix.det_transpose, transpose_one_add_blockN]
    exact det_one_add_blockN_of_lt h' Bᵀ

/-- The block elementary matrix `e_ij(B) = 1 + B` in block `(i,j)`, `i ≠ j`, as an element of
`SL_{mk}(F)` (rows and columns indexed by `Fin m × Fin k`). -/
def blockElem {i j : Fin m} (h : i ≠ j) (B : Matrix (Fin k) (Fin k) F) :
    Matrix.SpecialLinearGroup (Fin m × Fin k) F :=
  ⟨1 + blockN i j B, det_one_add_blockN h B⟩

/-- The cyclic shift `σ ∈ M_k(F)`, `e_l ↦ e_{l+1}` (indices mod `k`). -/
def cycShift (k : ℕ) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun a b => if (a : ℕ) = ((b : ℕ) + 1) % k then 1 else 0

/-- The inverse cyclic shift `σ⁻¹`, `e_l ↦ e_{l−1}` (indices mod `k`). -/
def cycShiftInv (k : ℕ) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun a b => if (b : ℕ) = ((a : ℕ) + 1) % k then 1 else 0

/-- The first matrix unit `E_11` (`E_00` when indices start at `0`). -/
def unitE00 (k : ℕ) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun a b => if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then 1 else 0

end Block

end PaperIII

namespace PaperIII

/-- The generators `e_ij(±1), e_ij(±t)` of `SL_n(F_p[t]/(f))` (Cor 6.2), indexed by `(i,j)`,
the coefficient (`0 ↦ 1`, `1 ↦ t`) and the sign (`true ↦ +`); `e_ij(c)^{-1} = e_ij(−c)`.
Here `F_p[t]/(f)` is `AdjoinRoot f` and `t` is `AdjoinRoot.root f`. -/
noncomputable def ffGens (p n : ℕ) (f : Polynomial (ZMod p)) :
    OffDiag n × Fin 2 × Bool → Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f) :=
  fun a => slElem a.1.2 ((if a.2.2 then 1 else -1) * (if a.2.1 = 0 then 1 else AdjoinRoot.root f))

/-- The right regular action on `k^M ⊗ k[Q]`, realised as `Q → k^M`: `(h · v)(g) = v(g h)`
(Prop 6.24: `h` maps the summand `V_g` onto `V_{gh⁻¹}`). -/
def rightRegAct (k : Type*) [Field k] (M : ℕ) {Q : Type*} [Group Q] (h : Q) :
    (Q → Fin M → k) →ₗ[k] (Q → Fin M → k) :=
  LinearMap.funLeft k (Fin M → k) (· * h)

end PaperIII
