import PaperIII.Defs.Codes
import PaperIII.Defs.Groups
/-!
# The paper, statements of §6 (vector buildings as Hadamard targets), part 1

Theorem 6.1, the bound parts of Corollaries 6.2 and 6.3, Corollary 6.4, Lemma 6.6,
Theorem 6.7, Corollary 6.9, Proposition 6.10, and the identity
`∑_{a,b=1}^{D−1} min(min(a,b), D − max(a,b)) = (D³ − D)/6` (main.tex l.747, l.754).

All lower bounds are stated for `γ(G, 𝒱)` with `𝒱` the explicit flag metric; the upgrade to
`γ_Had` goes through the named hypothesis `H_VB` (Prop 4.1) in `Statements/Rel.lean`.
Strict lower bounds `γ > c` are stated in `EReal`, where `ℝ≥0∞` embeds.
-/

namespace PaperIII

open Module

open scoped ENNReal

/-- **Identity** used in Thm 6.1 and Thm 6.5 (main.tex l.747, l.754):
`∑_{a,b=1}^{D−1} min(min(a,b), D − max(a,b)) = (D³ − D)/6`. -/
def stmt_identity_minsum : Prop :=
  ∀ D : ℕ, 1 ≤ D →
    6 * ∑ a ∈ Finset.Icc 1 (D - 1), ∑ b ∈ Finset.Icc 1 (D - 1), min (min a b) (D - max a b) =
      D ^ 3 - D

open Classical in
/-- **Theorem 6.1** (shift-flag theorem, main.tex l.731–735). `k = F_q`, `R` a finitely generated
`k`-algebra, `1 ∈ X ⊆ R` finite generating `R` as a ring, `n ≥ 3`,
`S = {e_ij(r)^{±1} : i ≠ j, r ∈ X}` (a multiset), `W` a simple left `R`-module with
`dim_k W = D ≥ 2`, `0 = P_0 ⊂ P_1 ⊂ ⋯ ⊂ P_D = W` a complete flag with `r P_a ⊆ P_{a+1}`
(`r ∈ X`, `a < D`), `X_0 = {r ∈ X : r P_a ⊆ P_a ∀ a}`, `φ = |X ∖ X_0|/|X|`, `G_W` the image of
`EL_n(R)` in `GL_k(Wⁿ)`. Then
`γ(Cay(G_W,S), 𝒱(Wⁿ)) ≥ ((n/3)(D³−D) − 2(D−1)² log_q 2)/(2φ(D−1))
 = (n/(6φ)) D(D+1) − (D−1) log_q 2 / φ`. -/
def stmt_thm_shiftflag : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (R : Type) [Ring R] [Algebra k R] (X : Finset R),
    (1 : R) ∈ X → Subring.closure (X : Set R) = ⊤ →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (W : Type) [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W]
      [FiniteDimensional k W], IsSimpleModule R W → 2 ≤ finrank k W →
    ∀ (P : ℕ → Submodule k W),
      (∀ a ≤ finrank k W, finrank k (P a) = a) →
      (∀ a < finrank k W, P a ≤ P (a + 1)) →
      (∀ r ∈ X, ∀ a < finrank k W, ∀ w ∈ P a, r • w ∈ P (a + 1)) →
      let D : ℕ := finrank k W
      let X₀ : Finset R := X.filter fun r => ∀ a ≤ D, ∀ w ∈ P a, r • w ∈ P a
      let φ : ℝ := ((X.card - X₀.card : ℕ) : ℝ) / X.card
      let q : ℝ := Fintype.card k
      let bound : ℝ := ((n : ℝ) / 3 * ((D : ℝ) ^ 3 - D) - 2 * ((D : ℝ) - 1) ^ 2 * Real.logb q 2) /
        (2 * φ * ((D : ℝ) - 1))
      ENNReal.ofReal bound ≤
          gammaCay (elemFamily (k := k) (W := W) (n := n) X)
            (VB.dist : VB k (Fin n → W) → VB k (Fin n → W) → ℝ) ∧
        bound = (n : ℝ) / (6 * φ) * D * (D + 1) - ((D : ℝ) - 1) * Real.logb q 2 / φ

/-- **Corollary 6.2, bound** (main.tex l.758–762). For `p` prime, `n ≥ 3`, `f ∈ F_p[t]`
irreducible of degree `D ≥ 2`, `G_f = Cay(SL_n(F_p[t]/(f)), {e_ij(1)^{±1}, e_ij(t)^{±1}})`:
`γ(G_f, 𝒱(F_p^{nD})) ≥ (n/3) D(D+1) − 2(D−1)`. -/
def stmt_cor_ff_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 3 ≤ n → ∀ f : Polynomial (ZMod p), Irreducible f →
    2 ≤ f.natDegree →
    ENNReal.ofReal ((n : ℝ) / 3 * f.natDegree * (f.natDegree + 1) - 2 * ((f.natDegree : ℝ) - 1)) ≤
      gammaCay (ffGens p n f)
        (VB.dist : VB (ZMod p) (Fin (n * f.natDegree) → ZMod p) →
          VB (ZMod p) (Fin (n * f.natDegree) → ZMod p) → ℝ)

/-- **Corollary 6.3, bound** (main.tex l.772–776). `σ ∈ M_k(F_p)` the cyclic shift, `E_11` the
first matrix unit, `G_k = Cay(SL_{3k}(F_p), {e_ij(I)^{±1}, e_ij(σ)^{±1}, e_ij(E_11)^{±1}})` with
block elementary matrices (`k ≥ 2`): `γ(G_k, 𝒱(F_p^{3k})) ≥ (3/2) k(k+1) − 3(k−1) log_p 2`. -/
def stmt_cor_ur_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ENNReal.ofReal (3 / 2 * (k : ℝ) * (k + 1) - 3 * ((k : ℝ) - 1) * Real.logb p 2) ≤
      gammaCay
        (fun a : OffDiag 3 × Fin 3 × Bool =>
          blockElem (F := ZMod p) (k := k) a.1.2
            ((if a.2.2 then (1 : ZMod p) else -1) •
              (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) (ZMod p))
                else if a.2.1 = 1 then cycShift k else unitE00 k)))
        (VB.dist : VB (ZMod p) (Fin (3 * k) → ZMod p) → VB (ZMod p) (Fin (3 * k) → ZMod p) → ℝ)

/-- **Corollary 6.4** (two-sided marking, main.tex l.786–794). With the generators
`e_ij(I)^{±1}, e_ij(σ)^{±1}, e_ij(σ⁻¹)^{±1}, e_ij(E_00)^{±1}` of `SL_{3k}(F_p)` (`k ≥ 2`):
`γ(G'_k, 𝒱(F_p^{3k})) ≥ (k³ − k − 2(k−1)² log_p 2)/(6k)`. -/
def stmt_cor_ur2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ENNReal.ofReal (((k : ℝ) ^ 3 - k - 2 * ((k : ℝ) - 1) ^ 2 * Real.logb p 2) / (6 * k)) ≤
      gammaCay
        (fun a : OffDiag 3 × Fin 4 × Bool =>
          blockElem (F := ZMod p) (k := k) a.1.2
            ((if a.2.2 then (1 : ZMod p) else -1) •
              (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) (ZMod p))
                else if a.2.1 = 1 then cycShift k
                else if a.2.1 = 2 then cycShiftInv k else unitE00 k)))
        (VB.dist : VB (ZMod p) (Fin (3 * k) → ZMod p) → VB (ZMod p) (Fin (3 * k) → ZMod p) → ℝ)

/-- **Lemma 6.6** (quotient cubes, main.tex l.833–839). `q = 2^r`, `C ⊆ F_q^N` a code of
dimension `k`, `Q(C) = Cay(C*, S_C)`, `S_C = {c ev_P}` (multiset of size `n = N(q−1)`).
(i) `Q(C)` is the quotient cube `Cay(F_2^n/V, {e_i + V})` for a subspace `V` whose dual code
`V^⊥ = {(tr(c φ(P)))_{(P,c)} : φ ∈ C}` has dimension `rk` and minimum distance `(q/2) d(C)`;
(ii) `γ_H(Q(C)) = (q−1)N/(q d(C))`. -/
def stmt_lem_qcube : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (r : ℕ),
    Fintype.card F = 2 ^ r →
    letI := ZMod.algebra F 2
    ∀ (N : ℕ) (C : Submodule F (Fin N → F)),
      (∃ (V : Submodule (ZMod 2) (Fin N × Fˣ → ZMod 2))
          (e : Dual F C ≃+ ((Fin N × Fˣ → ZMod 2) ⧸ V)),
        (∀ (P : Fin N) (c : Fˣ), e (codeGens C (P, c)) = Submodule.Quotient.mk (Pi.single (P, c) 1)) ∧
        dotPerp (V : Set (Fin N × Fˣ → ZMod 2)) =
          Set.range (fun φ : C => fun Pc : Fin N × Fˣ =>
            Algebra.trace (ZMod 2) F ((Pc.2 : F) * (φ : Fin N → F) Pc.1)) ∧
        finrank (ZMod 2) (Submodule.span (ZMod 2) (dotPerp (V : Set (Fin N × Fˣ → ZMod 2)))) =
          r * finrank F C ∧
        minDist (dotPerp (V : Set (Fin N × Fˣ → ZMod 2))) =
          2 ^ (r - 1) * minDist (C : Set (Fin N → F))) ∧
      gammaHCayAdd (codeGens C) =
        ENNReal.ofReal (((2 : ℝ) ^ r - 1) * N / ((2 : ℝ) ^ r * minDist (C : Set (Fin N → F))))

/-- **Theorem 6.7** (Schur-product criterion, main.tex l.846–848). `q = 2^r`; codes
`C_1, C_2 ⊆ F_q^N` of dimensions `k_1 ≤ k_2` with `C_1 * C_2 ⊆ C` and `φ_1 φ_2 ≠ 0` for nonzero
`φ_i ∈ C_i`: `γ(Q(C), 𝒱(F_q^{k_1+k_2})) > k_1 − 1`. -/
def stmt_thm_schur : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (N : ℕ) (C₁ C₂ C : Submodule F (Fin N → F)),
    finrank F C₁ ≤ finrank F C₂ → schurSpan C₁ C₂ ≤ C →
    (∀ φ₁ ∈ C₁, ∀ φ₂ ∈ C₂, φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0) →
    (((finrank F C₁ : ℝ) - 1 : ℝ) : EReal) <
      ((gammaCayAdd (codeGens C)
          (VB.dist : VB F (Fin (finrank F C₁ + finrank F C₂) → F) →
            VB F (Fin (finrank F C₁ + finrank F C₂) → F) → ℝ) : ℝ≥0∞) : EReal)

/-- **Corollary 6.9** (product codes, main.tex l.867–868). `C_1 ⊆ F_2^{N_1}` an `[N_1, m, d_1]`
code without zero coordinates, with generator matrix `G` (rows a basis of `C_1`) and columns
`s_1, …, s_{N_1} ∈ F_2^m`. Then `Q(C_1 ⊗ C_1) ≅ Cay(M_m(F_2), {s_a s_bᵀ})`,
`γ_H = N_1²/(2 d_1²)`, and `γ(Q(C_1 ⊗ C_1), 𝒱(F_2^{2m})) > m − 1`. -/
def stmt_cor_product : Prop :=
  ∀ (N₁ m : ℕ) (G : Matrix (Fin m) (Fin N₁) (ZMod 2)), G.rank = m →
    let C₁ : Submodule (ZMod 2) (Fin N₁ → ZMod 2) := Submodule.span (ZMod 2) (Set.range G)
    (∀ a : Fin N₁, ∃ c ∈ C₁, c a ≠ 0) →
    let s : Fin N₁ → Fin m → ZMod 2 := fun a i => G i a
    let d₁ : ℕ := minDist (C₁ : Set (Fin N₁ → ZMod 2))
    let C := tensorCode C₁ C₁
    (∃ e : Dual (ZMod 2) C ≃+ Matrix (Fin m) (Fin m) (ZMod 2),
        ∀ (P : Fin N₁ × Fin N₁) (c : (ZMod 2)ˣ),
          e (codeGens C (P, c)) = Matrix.vecMulVec (s P.1) (s P.2)) ∧
      gammaHCayAdd (codeGens C) = ENNReal.ofReal ((N₁ : ℝ) ^ 2 / (2 * (d₁ : ℝ) ^ 2)) ∧
      (((m : ℝ) - 1 : ℝ) : EReal) <
        ((gammaCayAdd (codeGens C)
            (VB.dist : VB (ZMod 2) (Fin (2 * m) → ZMod 2) → VB (ZMod 2) (Fin (2 * m) → ZMod 2) → ℝ) :
              ℝ≥0∞) : EReal)

/-- **Proposition 6.10** (BCH codes, main.tex l.877–878). `n = 2^r − 1`, `q = 2^r`, `1 ≤ t < q`,
`BCH(n, 2t+1)` the narrow-sense primitive binary BCH code (for a primitive `α ∈ F_q`).
(a) Redundancy exactly `rt` iff the cyclotomic cosets of `1, 3, …, 2t−1` mod `n` are distinct
and of size `r`; (b) this holds if `2t ≤ 2^{r/2}`; (c) under it,
`γ(Cay(F_2^n/BCH, {e_i}), 𝒱(F_q^{2t})) ≥ t − 2t³/2^r`.
"Redundancy exactly `rt`" is encoded as `dim BCH + rt = n` (no truncated subtraction; fix 1 of
the statement audit, the statement-faithfulness audit). -/
def stmt_prop_bch : Prop :=
  ∀ (r t : ℕ) (K : Type) [Field K] [Fintype K], Fintype.card K = 2 ^ r →
    ∀ α : K, IsPrimitiveRoot α (2 ^ r - 1) → 1 ≤ t → t < 2 ^ r →
    let odds : Finset ℕ := (Finset.range t).image fun i => 2 * i + 1
    (finrank (ZMod 2) (bchCode K r t α) + r * t = 2 ^ r - 1 ↔
      (∀ j ∈ odds, (cycCoset r j).card = r) ∧
      ∀ j ∈ odds, ∀ j' ∈ odds, j ≠ j' → cycCoset r j ≠ cycCoset r j') ∧
    ((2 * t : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) / 2) →
      finrank (ZMod 2) (bchCode K r t α) + r * t = 2 ^ r - 1) ∧
    (finrank (ZMod 2) (bchCode K r t α) + r * t = 2 ^ r - 1 →
      ENNReal.ofReal ((t : ℝ) - 2 * (t : ℝ) ^ 3 / (2 : ℝ) ^ r) ≤
        gammaCayAdd (quotCubeGens (bchCode K r t α))
          (VB.dist : VB K (Fin (2 * t) → K) → VB K (Fin (2 * t) → K) → ℝ))

end PaperIII
