import PaperIII.Defs.Flags
/-!
# The paper, libraries L3–L5: finite-field linear algebra, characters, codes (§5, §6.3)

* L3: probability that a uniform `m × m` matrix over `F_q` has rank `≤ r`; the constant
  `C_q = ∏_{i ≥ 1} (1 − q^{−i})^{−1}` (Lemma 5.5).
* L4: additive characters are Mathlib's `AddChar`; the normalised adjacency operator of an abelian
  Cayley graph is written out where needed.
* L5: codes are subspaces `C ⊆ F^ι` (functions `ι → F`); minimum distance; the dual `C* =
  Hom(C, F)` with evaluations `ev_P`; the quotient-cube generators; Schur products; tensor codes;
  narrow-sense primitive binary BCH codes.
-/

namespace PaperIII

open Module

section FinField

variable (F : Type*) [Field F]

/-- `Pr(rank A ≤ r)` for a uniform `A ∈ M_m(F)` (`F` finite). -/
noncomputable def probRankLE (m r : ℕ) : ℝ :=
  (Nat.card {A : Matrix (Fin m) (Fin m) F // A.rank ≤ r} : ℝ) / (Nat.card F : ℝ) ^ (m * m)

/-- `Pr(rank A ≥ r)` for a uniform `A ∈ M_m(F)` (`F` finite). -/
noncomputable def probRankGE (m r : ℕ) : ℝ :=
  (Nat.card {A : Matrix (Fin m) (Fin m) F // r ≤ A.rank} : ℝ) / (Nat.card F : ℝ) ^ (m * m)

/-- `C_q = ∏_{i ≥ 1} (1 − q^{−i})^{−1}` (Lemma 5.5). -/
noncomputable def Cq (q : ℕ) : ℝ := ∏' i : ℕ, (1 - (q : ℝ) ^ (-((i : ℤ) + 1)))⁻¹

end FinField

section Codes

variable {F : Type*} [Field F] {ι : Type*}

open Classical in
/-- Minimum distance of a set of words: the least Hamming weight of a nonzero element. -/
noncomputable def minDist [Fintype ι] (C : Set (ι → F)) : ℕ :=
  sInf {w | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w}

/-- `ev_P ∈ C* = Hom_F(C, F)`, `ev_P(φ) = φ(P)` (main.tex l.833). -/
def evalDual (C : Submodule F (ι → F)) (P : ι) : Dual F C :=
  (LinearMap.proj P).comp C.subtype

/-- The multiset `S_C = {c · ev_P : P ∈ [N], c ∈ F^×}` of generators of `Q(C) = Cay(C*, S_C)`
(main.tex l.833), indexed by `(P, c)`. -/
def codeGens (C : Submodule F (ι → F)) : ι × Fˣ → Dual F C :=
  fun Pc => (Pc.2 : F) • evalDual C Pc.1

/-- The Schur product `C₁ * C₂ = span {φ₁ φ₂}` (pointwise products). -/
def schurSpan (C₁ C₂ : Submodule F (ι → F)) : Submodule F (ι → F) :=
  Submodule.span F {φ | ∃ φ₁ ∈ C₁, ∃ φ₂ ∈ C₂, φ = φ₁ * φ₂}

/-- The tensor (product) code `C₁ ⊗ C₂ ⊆ F^{ι × ι'}`, spanned by the arrays `φ(a) ψ(b)`. -/
def tensorCode {ι' : Type*} (C₁ : Submodule F (ι → F)) (C₂ : Submodule F (ι' → F)) :
    Submodule F (ι × ι' → F) :=
  Submodule.span F {w | ∃ φ ∈ C₁, ∃ ψ ∈ C₂, w = fun ab => φ ab.1 * ψ ab.2}

/-- The orthogonal of a set of words for the standard dot product. -/
def dotPerp [Fintype ι] (V : Set (ι → F)) : Set (ι → F) :=
  {w | ∀ v ∈ V, ∑ i, w i * v i = 0}

/-- The generators `e_i + V` of the quotient cube `Cay(F_2^n / V, {e_i + V})`. -/
def quotCubeGens {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Fin n → (Fin n → ZMod 2) ⧸ V :=
  fun i => Submodule.Quotient.mk (Pi.single i 1)

/-- The narrow-sense primitive binary BCH code of length `n = 2^r − 1` and designed distance
`2t + 1` with respect to a primitive element `α` of `F_{2^r}`: the binary words `c` with
`∑_i c_i α^{ij} = 0` for `j = 1, …, 2t` (main.tex l.878, l.882). -/
def bchSet (K : Type*) [Field K] (r t : ℕ) (α : K) : Set (Fin (2 ^ r - 1) → ZMod 2) :=
  {c | ∀ j ∈ Finset.Icc 1 (2 * t), ∑ i : Fin (2 ^ r - 1), ((c i).val : K) * α ^ ((i : ℕ) * j) = 0}

/-- The BCH code as an `F_2`-subspace (the span of `bchSet`, which is already a subspace). -/
def bchCode (K : Type*) [Field K] (r t : ℕ) (α : K) : Submodule (ZMod 2) (Fin (2 ^ r - 1) → ZMod 2) :=
  Submodule.span (ZMod 2) (bchSet K r t α)

/-- The cyclotomic coset `{j 2^i mod n : 0 ≤ i < r}` of `j` modulo `n = 2^r − 1`. -/
def cycCoset (r j : ℕ) : Finset ℕ := (Finset.range r).image fun i => j * 2 ^ i % (2 ^ r - 1)

end Codes

end PaperIII
