import PaperIII.Statements.Sec3
import PaperIII.Statements.Sec6a
import PaperIII.Statements.Sec6b
import PaperIII.Hypotheses.FixedPoints
import PaperIII.Hypotheses.VB
import PaperIII.Hypotheses.Growth
import PaperIII.Hypotheses.Ultralimits
import PaperIII.Hypotheses.Arithmetic
import PaperIII.Hypotheses.PropertyT
import PaperIII.Statements.AuxFF
/-!
# Hypothesis-relative statements (all named hypotheses used here are approved)

* Theorems 3.5 (A), 3.8 (B), Corollary 3.10 (C), relative to GS, EJZ, Helly, Lytchak (G3) and
  Mimura–Sako.
* The upgrades `γ_Had ≥ γ(G, 𝒱)` through VB (Prop 4.1), in general and for the `γ_Had` claims of
  6.2, 6.3, 6.4, 6.7, 6.9, 6.10, 6.19(ii), 6.21.
* Corollary 6.22 (bound), relative to Bass–Guivarc'h and VB.
* The expansion claims of Cor 6.2 (with super-expansion and `γ_Had = Θ(log²|G_f|)`), Cor 6.3 and
  Cor 6.21, relative to EJZ_EL, Lubotzky (and SuperExp, VB).
* Theorem 6.5 (`SL_N`, `Sp_{2N}`), relative to RR, VB, LatticeT, Lubotzky; Theorem 7.1, relative
  to RR, VB; Corollary 7.5, relative to VB, LMR00, EJZ_EL, Lubotzky, SuperExp.

The facts on `S`-integers of `Statements/AuxFF.lean` (finitely many ideals of each degree, etc.)
are not arguments of these statements: they are statements to be proved, used as lemmas by the
proofs of 6.5 and 7.1.

`γ_Had` is the supremum over Hadamard spaces in `Type` (`gammaHadCay.{0}`).

Inputs that the proofs need beyond the listed hypotheses (all provable, e.g. circumcentres in
Hadamard spaces, completeness of ultralimits) are recorded in `lean/STATEMENTS.md`.
-/

namespace PaperIII

open Module

open scoped ENNReal

universe v

/-- **Theorem 3.5 (A) relative to GS, EJZ, Helly.** -/
def stmt_thmA_rel : Prop := H_GS → H_EJZ → H_Helly.{v} → stmt_thmA.{v}

/-- **Theorem 3.8 (B) relative to GS, EJZ, Helly and Lytchak (G3)**: a quotient as in Theorem A
exists, and every such quotient satisfies (i)–(iii) of Theorem B. (G3) enters through Prop 3.7
for the class `𝒞_n` (main.tex l.365). -/
def stmt_thmB_rel : Prop :=
  H_GS → H_EJZ → H_Helly.{v} → H_LytchakUltralimit.{v} → stmt_thmA.{v} ∧ stmt_thmB.{v}

/-- **Corollary 3.10 (C) relative to GS, EJZ, Helly, Mimura–Sako**: a quotient as in Theorem A
exists, and every such quotient satisfies Corollary C. -/
def stmt_corC_rel : Prop :=
  H_GS → H_EJZ → H_Helly.{v} → H_MimuraSako.{v} → stmt_thmA.{v} ∧ stmt_corC.{v}

/-- **`γ_Had ≥ γ(·, 𝒱)` relative to VB** (main.tex l.762, l.805, l.1059: "`γ_Had ≥ γ(·,𝒱(Wⁿ))`,
since `𝒱(Wⁿ)` is a Hadamard space (Proposition 4.1)"), for Cayley graphs of groups and of
additive groups. -/
def stmt_gammaHad_ge_VB_rel : Prop :=
  H_VB.{0, 0} →
    (∀ (Q : Type) [Group Q] (I : Type) (s : I → Q) (k : Type) [Field k] (V : Type)
      [AddCommGroup V] [Module k V] [FiniteDimensional k V], 2 ≤ finrank k V →
      gammaCay s (VB.dist : VB k V → VB k V → ℝ) ≤ gammaHadCay.{0} s) ∧
    ∀ (A : Type) [AddGroup A] (I : Type) (s : I → A) (k : Type) [Field k] (V : Type)
      [AddCommGroup V] [Module k V] [FiniteDimensional k V], 2 ≤ finrank k V →
      gammaCayAdd s (VB.dist : VB k V → VB k V → ℝ) ≤ gammaHadCayAdd.{0} s

/-- **Corollary 6.2, `γ_Had` bound, relative to VB**: `γ_Had(G_f) ≥ (n/3) D(D+1) − 2(D−1)`. -/
def stmt_cor_ff_had_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 3 ≤ n → ∀ f : Polynomial (ZMod p), Irreducible f →
    2 ≤ f.natDegree →
    ENNReal.ofReal ((n : ℝ) / 3 * f.natDegree * (f.natDegree + 1) - 2 * ((f.natDegree : ℝ) - 1)) ≤
      gammaHadCay.{0} (ffGens p n f)

/-- **Corollary 6.3, `γ_Had` bound, relative to VB**. -/
def stmt_cor_ur_had_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ENNReal.ofReal (3 / 2 * (k : ℝ) * (k + 1) - 3 * ((k : ℝ) - 1) * Real.logb p 2) ≤
      gammaHadCay.{0}
        (fun a : OffDiag 3 × Fin 3 × Bool =>
          blockElem (F := ZMod p) (k := k) a.1.2
            ((if a.2.2 then (1 : ZMod p) else -1) •
              (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) (ZMod p))
                else if a.2.1 = 1 then cycShift k else unitE00 k)))

/-- **Corollary 6.4, `γ_Had` bound, relative to VB**. -/
def stmt_cor_ur2_had_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ENNReal.ofReal (((k : ℝ) ^ 3 - k - 2 * ((k : ℝ) - 1) ^ 2 * Real.logb p 2) / (6 * k)) ≤
      gammaHadCay.{0}
        (fun a : OffDiag 3 × Fin 4 × Bool =>
          blockElem (F := ZMod p) (k := k) a.1.2
            ((if a.2.2 then (1 : ZMod p) else -1) •
              (if a.2.1 = 0 then (1 : Matrix (Fin k) (Fin k) (ZMod p))
                else if a.2.1 = 1 then cycShift k
                else if a.2.1 = 2 then cycShiftInv k else unitE00 k)))

/-- **Theorem 6.7, `γ_Had` bound, relative to VB**: `γ_Had(Q(C)) > k_1 − 1`. -/
def stmt_thm_schur_had_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (N : ℕ) (C₁ C₂ C : Submodule F (Fin N → F)),
    finrank F C₁ ≤ finrank F C₂ → schurSpan C₁ C₂ ≤ C →
    (∀ φ₁ ∈ C₁, ∀ φ₂ ∈ C₂, φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ * φ₂ ≠ 0) →
    (((finrank F C₁ : ℝ) - 1 : ℝ) : EReal) < ((gammaHadCayAdd.{0} (codeGens C) : ℝ≥0∞) : EReal)

/-- **Corollary 6.9, `γ_Had` bound, relative to VB**: `γ_Had(Q(C_1 ⊗ C_1)) > m − 1`. -/
def stmt_cor_product_had_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (N₁ m : ℕ) (G : Matrix (Fin m) (Fin N₁) (ZMod 2)), G.rank = m →
    let C₁ : Submodule (ZMod 2) (Fin N₁ → ZMod 2) := Submodule.span (ZMod 2) (Set.range G)
    (∀ a : Fin N₁, ∃ c ∈ C₁, c a ≠ 0) →
    (((m : ℝ) - 1 : ℝ) : EReal) <
      ((gammaHadCayAdd.{0} (codeGens (tensorCode C₁ C₁)) : ℝ≥0∞) : EReal)

/-- **Proposition 6.10, `γ_Had` bound, relative to VB**: `γ_Had(Q_{r,t}) ≥ t − 2t³/2^r` under
the redundancy hypothesis. -/
def stmt_prop_bch_had_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (r t : ℕ) (K : Type) [Field K] [Fintype K], Fintype.card K = 2 ^ r →
    ∀ α : K, IsPrimitiveRoot α (2 ^ r - 1) → 1 ≤ t → t < 2 ^ r →
    finrank (ZMod 2) (bchCode K r t α) + r * t = 2 ^ r - 1 →
      ENNReal.ofReal ((t : ℝ) - 2 * (t : ℝ) ^ 3 / (2 : ℝ) ^ r) ≤
        gammaHadCayAdd.{0} (quotCubeGens (bchCode K r t α))

open Classical in
/-- **Theorem 6.19(ii), `γ_Had` bound, relative to VB**. -/
noncomputable def stmt_thm_polygrowth_had_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (k : Type) [Field k] [Fintype k] (R : Type) [Ring R] [Algebra k R] (X : Finset R),
    (1 : R) ∈ X → Subring.closure (X : Set R) = ⊤ →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (W : Type) [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W]
      [FiniteDimensional k W], IsSimpleModule R W → 2 ≤ finrank k W →
    ∀ (w₀ : W), w₀ ≠ 0 →
      let D : ℕ := finrank k W
      let P : ℕ → Submodule k W := fun a =>
        (algBall k (X : Set R) a).map ((LinearMap.toSpanSingleton R W w₀).restrictScalars k)
      let X₀ : Finset R := X.filter fun r => ∀ a, ∀ w ∈ P a, r • w ∈ P a
      let φ : ℝ := ((X.card - X₀.card : ℕ) : ℝ) / X.card
      ∀ (C m : ℝ), 0 < C → 0 < m →
        (∀ a : ℕ, (algGrowth k (X : Set R) a : ℝ) ≤ C * ((a : ℝ) + 1) ^ m) →
        ENNReal.ofReal ((max (((D : ℝ) / (2 * C)) ^ (1 / m) - 1) 0) ^ 2 / (φ * (log2 D) ^ 2)) ≤
          gammaHadCay.{0} (elemFamily (k := k) (W := W) (n := n) X)

/-- **Corollary 6.21, `γ_Had` bound, relative to VB**. -/
def stmt_cor_polyring_had_rel : Prop :=
  H_VB.{0, 0} →
  ∀ (F : Type) [Field F] [Fintype F] (m n : ℕ), 1 ≤ m → 3 ≤ n →
    ∀ ζ : F, (Fintype.card F ≠ ringChar F → Subring.closure {ζ} = ⊤) →
    ∀ (𝔪 : Ideal (MvPolynomial (Fin m) F)) [𝔪.IsMaximal],
      2 ≤ finrank F (MvPolynomial (Fin m) F ⧸ 𝔪) →
      let K := MvPolynomial (Fin m) F ⧸ 𝔪
      let D : ℕ := finrank F K
      let z : ℕ := if Fintype.card F = ringChar F then 0 else 1
      let coef : Option (Fin m) ⊕ Fin z → K :=
        Sum.elim (fun o => o.elim 1 fun l => Ideal.Quotient.mk 𝔪 (MvPolynomial.X l))
          (fun _ => algebraMap F K ζ)
      ENNReal.ofReal ((max (((D : ℝ) / 2) ^ (1 / (m : ℝ)) - 1) 0) ^ 2 / (log2 D) ^ 2) ≤
        gammaHadCay.{0}
          (fun a : OffDiag n × (Option (Fin m) ⊕ Fin z) × Bool =>
            slElem a.1.2 ((if a.2.2 then 1 else -1) * coef a.2.1))

open Classical in
/-- **Corollary 6.22, bound, relative to Bass–Guivarc'h and VB** (main.tex l.1076–1080). `Λ` an
infinite finitely generated virtually nilpotent group with degree of polynomial growth `m`, `T`
a finite symmetric generating set, `R = F_q[Λ]` with `X = {1} ∪ T` (plus `ζ` with
`F_q = F_p(ζ)` if `q ≠ p`). There is `C` such that for `n ≥ 3` and every simple `R`-module `W`
with `2 ≤ D = dim_k W < ∞`: `γ_Had(Cay(G_W,S)) ≥ ((D/(2C))^{1/m} − 1)_+² / (log₂ D)²`. -/
noncomputable def stmt_cor_nilpotent_rel : Prop :=
  H_BassGuivarch → H_VB.{0, 0} →
  ∀ (F : Type) [Field F] [Fintype F] (Λ : Type) [Group Λ] [Infinite Λ] (T : Finset Λ),
    (∀ t ∈ T, t⁻¹ ∈ T) → Subgroup.closure (T : Set Λ) = ⊤ →
    (∃ H : Subgroup Λ, H.FiniteIndex ∧ Group.IsNilpotent H) →
    ∀ ζ : F, (Fintype.card F ≠ ringChar F → Subring.closure {ζ} = ⊤) →
    ∀ m : ℕ, HasGrowthDegree (fun t : T => (t : Λ)) m →
      let X : Finset (MonoidAlgebra F Λ) :=
        insert 1 (T.image (MonoidAlgebra.of F Λ)) ∪
          (if Fintype.card F = ringChar F then ∅ else {algebraMap F (MonoidAlgebra F Λ) ζ})
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n →
        ∀ (W : Type) [AddCommGroup W] [Module (MonoidAlgebra F Λ) W] [Module F W]
          [IsScalarTower F (MonoidAlgebra F Λ) W] [FiniteDimensional F W],
          IsSimpleModule (MonoidAlgebra F Λ) W → 2 ≤ finrank F W →
          ENNReal.ofReal ((max (((finrank F W : ℝ) / (2 * C)) ^ (1 / (m : ℝ)) - 1) 0) ^ 2 /
              (log2 (finrank F W)) ^ 2) ≤
            gammaHadCay.{0} (elemFamily (k := F) (W := W) (n := n) X)

section Arithmetic


open Filter

open scoped ENNReal

/-- **Corollary 6.2, expansion claims** (main.tex l.763): the graphs `G_f` are bounded-degree
expanders with `γ_Had(G_f) = Θ(log² |G_f|)`, and super-expanders. -/
def stmt_cor_ff_expansion_rel : Prop :=
  H_EJZ_EL → H_Lubotzky → H_SuperExp → H_VB.{0, 0} →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 3 ≤ n →
    IsExpanderFamily
        (fun f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree} =>
          Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))
        (fun _ => OffDiag n × Fin 2 × Bool) (fun f => ffGens p n f.1) ∧
    IsSuperExpanderFamily
        (fun f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree} =>
          Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))
        (fun _ => OffDiag n × Fin 2 × Bool) (fun f => ffGens p n f.1) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree},
        ENNReal.ofReal
            (c * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))) ^ 2) ≤
          gammaHadCay.{0} (ffGens p n f.1) ∧
        gammaHadCay.{0} (ffGens p n f.1) ≤
          ENNReal.ofReal
            (C * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))) ^ 2)

/-- **Corollary 6.3, expansion claim** (main.tex l.777): the `G_k`, `k ≥ 2`, form an expander
family. -/
def stmt_cor_ur_expansion_rel : Prop :=
  H_EJZ_EL → H_Lubotzky →
  ∀ (p : ℕ) [Fact p.Prime],
    IsExpanderFamily
      (fun k : {k : ℕ // 2 ≤ k} => Matrix.SpecialLinearGroup (Fin 3 × Fin k.1) (ZMod p))
      (fun _ => OffDiag 3 × Fin 3 × Bool)
      (fun k a => blockElem (F := ZMod p) (k := k.1) a.1.2
        ((if a.2.2 then (1 : ZMod p) else -1) •
          (if a.2.1 = 0 then (1 : Matrix (Fin k.1) (Fin k.1) (ZMod p))
            else if a.2.1 = 1 then cycShift k.1 else unitE00 k.1)))

/-- **Corollary 6.21, expansion claim** (main.tex l.1067): for fixed `F_q`, `m`, `n ≥ 3` and `ζ`,
the Cayley graphs `Cay(SL_n(F_{q^D}), S_𝔪)` (`𝔪` maximal, `D ≥ 2`) form a family of
bounded-degree expanders. -/
def stmt_cor_polyring_expansion_rel : Prop :=
  H_EJZ_EL → H_Lubotzky →
  ∀ (F : Type) [Field F] [Fintype F] (m n : ℕ), 1 ≤ m → 3 ≤ n →
    ∀ ζ : F, (Fintype.card F ≠ ringChar F → Subring.closure {ζ} = ⊤) →
      let z : ℕ := if Fintype.card F = ringChar F then 0 else 1
      IsExpanderFamily
        (fun 𝔪 : {𝔪 : Ideal (MvPolynomial (Fin m) F) //
            𝔪.IsMaximal ∧ 2 ≤ finrank F (MvPolynomial (Fin m) F ⧸ 𝔪)} =>
          Matrix.SpecialLinearGroup (Fin n) (MvPolynomial (Fin m) F ⧸ 𝔪.1))
        (fun _ => OffDiag n × (Option (Fin m) ⊕ Fin z) × Bool)
        (fun 𝔪 a => slElem a.1.2 ((if a.2.2 then 1 else -1) *
          Sum.elim (fun o => o.elim 1 fun l => Ideal.Quotient.mk 𝔪.1 (MvPolynomial.X l))
            (fun _ => algebraMap F (MvPolynomial (Fin m) F ⧸ 𝔪.1) ζ) a.2.1))

/-- **Theorem 6.5, `SL_N`** (main.tex l.802–807), relative to RR, VB, LatticeT ((T) of
`𝒢(O_S)`), Lubotzky (and using the to-be-proved `stmt_OS_*` of `AuxFF.lean`). `K` global function field, constant field `F_q`, genus `g`,
`S ≠ ∅` finite, `D_S`, `d_S`, `O_S`; `𝒢 = SL_N`, `N ≥ 3`, `M = N`; `Σ` a finite symmetric
generating set of `𝒢(O_S)` with entries in `L(AD_S)`, `A ≥ 1`; `𝔭` a prime of degree `D`,
`J = ⌊(D−1)/d_S⌋ + 1`, `G_𝔭 = Cay(𝒢(O_S/𝔭), Σ mod 𝔭)`. Then
`γ_Had(G_𝔭) ≥ γ(G_𝔭, 𝒱(F_q^{MD})) ≥ ((d_S/3)((J−1)³−(J−1)) − 2(g+1)(J−1)²)/(D A²)`; in
particular `γ_Had(G_𝔭) ≥ J²/(3A²) − O_{g,d_S}(J)`; the `G_𝔭` are bounded-degree expanders and
`γ_Had(G_𝔭) = Θ(log²|G_𝔭|)`. -/
def stmt_thm_allff_SL_rel : Prop :=
  H_RR → H_VB.{0, 0} → H_LatticeT → H_Lubotzky →
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K],
    IsGlobalFunctionField Fq K → IsConstantField Fq K →
    ∀ S : Finset (Place Fq K), S.Nonempty →
    ∃ Cst : ℝ, ∀ (N : ℕ), 3 ≤ N →
      ∀ (I : Type) [Fintype I] [Nonempty I]
        (σ : I → Matrix.SpecialLinearGroup (Fin N) (sIntegers S)), IsSymmFamily σ → Generates σ →
      ∀ A : ℕ, 1 ≤ A →
        (∀ i a b, (((σ i : Matrix (Fin N) (Fin N) (sIntegers S)) a b : sIntegers S) : K) ∈
          rrSpace (A • divS S)) →
        let dS : ℕ := (divS S).deg.toNat
        let g : ℝ := genus Fq K
        let gens : ∀ 𝔭 : Ideal (sIntegers S), I → Matrix.SpecialLinearGroup (Fin N) (QuotS S 𝔭) :=
          fun 𝔭 i => Matrix.SpecialLinearGroup.map (redS S 𝔭) (σ i)
        (∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
          let D : ℕ := idealDeg S 𝔭
          let J : ℕ := (D - 1) / dS + 1
          ENNReal.ofReal (((dS : ℝ) / 3 * (((J : ℝ) - 1) ^ 3 - ((J : ℝ) - 1)) -
                2 * (g + 1) * ((J : ℝ) - 1) ^ 2) / (D * (A : ℝ) ^ 2)) ≤
              gammaCay (gens 𝔭) (VB.dist : VB Fq (Fin (N * D) → Fq) → VB Fq (Fin (N * D) → Fq) → ℝ) ∧
            ENNReal.ofReal ((J : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) - Cst * J) ≤ gammaHadCay.{0} (gens 𝔭)) ∧
        IsExpanderFamily (fun 𝔭 : {𝔭 : Ideal (sIntegers S) // 𝔭.IsMaximal} =>
            Matrix.SpecialLinearGroup (Fin N) (QuotS S 𝔭.1)) (fun _ => I) (fun 𝔭 => gens 𝔭.1) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
          ENNReal.ofReal
              (c * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin N) (QuotS S 𝔭))) ^ 2) ≤
            gammaHadCay.{0} (gens 𝔭) ∧
          gammaHadCay.{0} (gens 𝔭) ≤
            ENNReal.ofReal
              (C * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin N) (QuotS S 𝔭))) ^ 2)

/-- **Theorem 6.5, `Sp_{2N}`** (main.tex l.802–807), as `stmt_thm_allff_SL_rel` with
`𝒢 = Sp_{2N}`, `N ≥ 2`, `M = 2N`. -/
def stmt_thm_allff_Sp_rel : Prop :=
  H_RR → H_VB.{0, 0} → H_LatticeT → H_Lubotzky →
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K],
    IsGlobalFunctionField Fq K → IsConstantField Fq K →
    ∀ S : Finset (Place Fq K), S.Nonempty →
    ∃ Cst : ℝ, ∀ (N : ℕ), 2 ≤ N →
      ∀ (I : Type) [Fintype I] [Nonempty I]
        (σ : I → Matrix.symplecticGroup (Fin N) (sIntegers S)), IsSymmFamily σ → Generates σ →
      ∀ A : ℕ, 1 ≤ A →
        (∀ i a b, (((σ i : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (sIntegers S)) a b :
          sIntegers S) : K) ∈ rrSpace (A • divS S)) →
        let dS : ℕ := (divS S).deg.toNat
        let g : ℝ := genus Fq K
        let gens : ∀ 𝔭 : Ideal (sIntegers S), I → Matrix.symplecticGroup (Fin N) (QuotS S 𝔭) :=
          fun 𝔭 i => spMap (redS S 𝔭) N (σ i)
        (∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
          let D : ℕ := idealDeg S 𝔭
          let J : ℕ := (D - 1) / dS + 1
          ENNReal.ofReal (((dS : ℝ) / 3 * (((J : ℝ) - 1) ^ 3 - ((J : ℝ) - 1)) -
                2 * (g + 1) * ((J : ℝ) - 1) ^ 2) / (D * (A : ℝ) ^ 2)) ≤
              gammaCay (gens 𝔭)
                (VB.dist : VB Fq (Fin (2 * N * D) → Fq) → VB Fq (Fin (2 * N * D) → Fq) → ℝ) ∧
            ENNReal.ofReal ((J : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) - Cst * J) ≤ gammaHadCay.{0} (gens 𝔭)) ∧
        IsExpanderFamily (fun 𝔭 : {𝔭 : Ideal (sIntegers S) // 𝔭.IsMaximal} =>
            Matrix.symplecticGroup (Fin N) (QuotS S 𝔭.1)) (fun _ => I) (fun 𝔭 => gens 𝔭.1) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔭 : Ideal (sIntegers S), 𝔭.IsMaximal →
          ENNReal.ofReal
              (c * Real.log (Nat.card (Matrix.symplecticGroup (Fin N) (QuotS S 𝔭))) ^ 2) ≤
            gammaHadCay.{0} (gens 𝔭) ∧
          gammaHadCay.{0} (gens 𝔭) ≤
            ENNReal.ofReal
              (C * Real.log (Nat.card (Matrix.symplecticGroup (Fin N) (QuotS S 𝔭))) ^ 2)

/-- The level point `x_𝔞` of §7 (main.tex l.1162): the level point of `F_a = P_a^M`
(`0 ≤ a ≤ ℓ`), `F_{ℓ+1} = (O_S/𝔞)^M`, `ℓ = ⌊(D−1)/d_S⌋`, in `𝒱((O_S/𝔞)^M)` over `F_q`. -/
noncomputable def sec7LevelPoint {Fq : Type} [Field Fq] {K : Type} [Field K] [Algebra Fq K]
    (S : Finset (Place Fq K)) (M : ℕ) (𝔞 : Ideal (sIntegers S)) : Filt Fq (Fin M → QuotS S 𝔞) :=
  let ℓ : ℕ := (idealDeg S 𝔞 - 1) / (divS S).deg.toNat
  levelPoint (fun a => if a ≤ ℓ then Submodule.pi Set.univ (fun _ => imageRR S 𝔞 a) else ⊤) (ℓ + 1)

/-- **Theorem 7.1** (main.tex l.1164–1170), relative to RR, VB (and using the to-be-proved
`stmt_OS_*` of `AuxFF.lean`). Setting of
§7.1: `𝐆 ⊆ SL_M` cut out by `P_1, …, P_t` with coefficients in `L(c_1 D_S)` (`𝐆(K)` a subgroup),
`Γ = 𝐆(K) ∩ SL_M(O_S)` generated by a finite symmetric `Σ` with entries in `L(AD_S)`, `A ≥ 1`;
for `𝔞 ≠ 0` of degree `D`, `G_𝔞` the image of `Γ` in `SL_M(O_S/𝔞)` with the word metric `d_Σ`,
`x_𝔞` the level point, `φ_𝔞(g) = g x_𝔞`. Then there is a nondecreasing `ω → ∞`, independent of
`𝔞`, with `ω(d_Σ(g,h)) ≤ (MD)^{−1/2} d(φ_𝔞 g, φ_𝔞 h) ≤ A d_Σ(g,h)`; consequently the box space
`⊔_𝔞 Cay(G_𝔞, Σ)`, over all nonzero ideals or any subfamily, coarsely embeds into a Hadamard
space. -/
def stmt_thm_coarse_rel : Prop :=
  H_RR → H_VB.{0, 0} →
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K],
    IsGlobalFunctionField Fq K → IsConstantField Fq K →
    ∀ S : Finset (Place Fq K), S.Nonempty →
    ∀ (M t c₁ : ℕ) (Pol : Fin t → MvPolynomial (Fin M × Fin M) K),
      (∀ i m, (Pol i).coeff m ∈ rrSpace (c₁ • divS S)) →
      let GK : Set (Matrix (Fin M) (Fin M) K) :=
        {x | x.det = 1 ∧ ∀ i, MvPolynomial.eval (fun ab => x ab.1 ab.2) (Pol i) = 0}
      (1 ∈ GK ∧ ∀ x ∈ GK, ∀ y ∈ GK, x * y ∈ GK ∧ x⁻¹ ∈ GK) →
      ∀ (Sig : Finset (Matrix.SpecialLinearGroup (Fin M) (sIntegers S))),
        (∀ γ ∈ Sig, γ⁻¹ ∈ Sig) →
        ((Subgroup.closure (Sig : Set (Matrix.SpecialLinearGroup (Fin M) (sIntegers S))) :
            Set (Matrix.SpecialLinearGroup (Fin M) (sIntegers S))) =
          {γ : Matrix.SpecialLinearGroup (Fin M) (sIntegers S) |
            (γ : Matrix (Fin M) (Fin M) (sIntegers S)).map (fun x => (x : K)) ∈ GK}) →
        ∀ A : ℕ, 1 ≤ A →
        (∀ γ ∈ Sig, ∀ a b, (((γ : Matrix (Fin M) (Fin M) (sIntegers S)) a b : sIntegers S) : K) ∈
          rrSpace (A • divS S)) →
        let Gam := Subgroup.closure (Sig : Set (Matrix.SpecialLinearGroup (Fin M) (sIntegers S)))
        let Ga : ∀ 𝔞 : Ideal (sIntegers S), Subgroup (Matrix.SpecialLinearGroup (Fin M) (QuotS S 𝔞)) :=
          fun 𝔞 => Gam.map (Matrix.SpecialLinearGroup.map (redS S 𝔞))
        let gens : ∀ 𝔞 : Ideal (sIntegers S), Sig → Ga 𝔞 :=
          fun 𝔞 γ => ⟨Matrix.SpecialLinearGroup.map (redS S 𝔞) γ,
            Subgroup.mem_map_of_mem _ (Subgroup.subset_closure γ.2)⟩
        let act : ∀ 𝔞 : Ideal (sIntegers S), Ga 𝔞 → (Fin M → QuotS S 𝔞) →ₗ[Fq] (Fin M → QuotS S 𝔞) :=
          fun 𝔞 g => (Matrix.mulVecLin ((g.1 : Matrix.SpecialLinearGroup (Fin M) (QuotS S 𝔞)) :
            Matrix (Fin M) (Fin M) (QuotS S 𝔞))).restrictScalars Fq
        (∃ ω : ℝ → ℝ, Monotone ω ∧ (∀ s, 0 ≤ s → 0 ≤ ω s) ∧ Tendsto ω atTop atTop ∧
          ∀ 𝔞 : Ideal (sIntegers S), 𝔞 ≠ ⊥ → ∀ g h : Ga 𝔞,
            ω (wordDist (gens 𝔞) g h) ≤
                ((M : ℝ) * idealDeg S 𝔞) ^ (-(1 / 2 : ℝ)) *
                  flagDist ((sec7LevelPoint S M 𝔞).map (act 𝔞 g))
                    ((sec7LevelPoint S M 𝔞).map (act 𝔞 h)) ∧
            ((M : ℝ) * idealDeg S 𝔞) ^ (-(1 / 2 : ℝ)) *
                flagDist ((sec7LevelPoint S M 𝔞).map (act 𝔞 g))
                  ((sec7LevelPoint S M 𝔞).map (act 𝔞 h)) ≤
              A * wordDist (gens 𝔞) g h) ∧
        ∀ T : Set {𝔞 : Ideal (sIntegers S) // 𝔞 ≠ ⊥},
          ∃ (Z : Type) (_ : MetricSpace Z), IsHadamard Z ∧
            BoxCoarselyEmbeds (fun 𝔞 : T => Ga 𝔞.1.1) (fun 𝔞 => wordDist (gens 𝔞.1.1)) Z

/-- The generators `e_ij(c)^{±1}` (`c ∈ F_q^×`) and `e_ij(t)^{±1}` of `SL_3(F_q[t]/(f))`
(Cor 7.5), indexed by `(i,j)`, `c` or `t`, and the sign. -/
noncomputable def dlsGens {Fq : Type} [Field Fq] (f : Polynomial Fq) :
    OffDiag 3 × (Fqˣ ⊕ Unit) × Bool → Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f) :=
  fun a => slElem a.1.2 ((if a.2.2 then 1 else -1) *
    Sum.elim (fun c : Fqˣ => algebraMap Fq (AdjoinRoot f) (c : Fq)) (fun _ => AdjoinRoot.root f) a.2.1)

/-- The orbit-map base point of Cor 7.5: the level point of `F_a = P_a³` (`0 ≤ a ≤ D−1`),
`F_D = (F_q[t]/(f))³`, where `P_a` is the image of the polynomials of degree `≤ a` (this is
`x_𝔞` of §7 for `K = F_q(t)`, `S = {∞}`, `O_S = F_q[t]`, `L(aD_S) = {deg ≤ a}`). -/
noncomputable def dlsLevelPoint {Fq : Type} [Field Fq] (f : Polynomial Fq) :
    Filt Fq (Fin 3 → AdjoinRoot f) :=
  levelPoint (fun a => if a + 1 ≤ f.natDegree then
      Submodule.pi Set.univ (fun _ =>
        Submodule.span Fq ((AdjoinRoot.mk f) '' {p : Polynomial Fq | p.natDegree ≤ a}))
    else ⊤) f.natDegree

/-- **Corollary 7.5** (main.tex l.1224–1226), relative to VB, LMR00, EJZ_EL, Lubotzky, SuperExp.
`f_D ∈ F_q[t]` irreducible of degree `D`, `S_D` the image of `{e_ij(c)^{±1}, e_ij(t)^{±1}}` in
`G_D = SL_3(F_q[t]/(f_D))`. The box space `⊔_D Cay(G_D, S_D)`, a family of super-expanders,
coarsely embeds into a Hadamard space. For the orbit maps of Theorem 7.1 one can take
`ω(s) ≥ c√s − C'` for constants `c > 0` and `C' ≥ 0`, and this is optimal for these maps.
This is the statement of the paper (v2), encoded word for word: `c√(d_S(g,h)) ≤
(3D)^{-1/2} d(g·x, h·x) + C'` for all `g, h`. (The v1 wording `ω(s) ≥ c√s` failed at `s = 1`,
since the generators `e_ij(c)` fix the level point; the proof, main.tex l.1229, gives
`Ψ(δ) ≤ B(1 + δ²)` and `ω(s) ≥ B^{-1/2}√s − 1`.) Optimality: `ω(s) ≤ C√s` along
`s = d_S(1, κ) ≥ D − 1 → ∞`. -/
def stmt_cor_dls_rel : Prop :=
  H_VB.{0, 0} → H_LMR00 → H_EJZ_EL → H_Lubotzky → H_SuperExp →
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (f : ℕ → Polynomial Fq),
    (∀ D, 1 ≤ D → Irreducible (f D) ∧ (f D).natDegree = D) →
    let act : ∀ D : ℕ, Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D)) →
        (Fin 3 → AdjoinRoot (f D)) →ₗ[Fq] (Fin 3 → AdjoinRoot (f D)) :=
      fun D g => (Matrix.mulVecLin (g : Matrix (Fin 3) (Fin 3) (AdjoinRoot (f D)))).restrictScalars Fq
    IsSuperExpanderFamily (fun D : {D : ℕ // 1 ≤ D} => Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D.1)))
        (fun _ => OffDiag 3 × (Fqˣ ⊕ Unit) × Bool) (fun D => dlsGens (f D.1)) ∧
    (∃ (Z : Type) (_ : MetricSpace Z), IsHadamard Z ∧
      BoxCoarselyEmbeds (fun D : {D : ℕ // 1 ≤ D} => Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D.1)))
        (fun D => wordDist (dlsGens (f D.1))) Z) ∧
    (∃ c C' : ℝ, 0 < c ∧ 0 ≤ C' ∧ ∀ D : ℕ, 1 ≤ D →
      ∀ g h : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D)),
        c * Real.sqrt (wordDist (dlsGens (f D)) g h) ≤
          (3 * (D : ℝ)) ^ (-(1 / 2 : ℝ)) *
            flagDist ((dlsLevelPoint (f D)).map (act D g)) ((dlsLevelPoint (f D)).map (act D h)) + C') ∧
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 2 ≤ D → ∃ κ : Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot (f D)),
      (D : ℝ) - 1 ≤ wordDist (dlsGens (f D)) 1 κ ∧
      (3 * (D : ℝ)) ^ (-(1 / 2 : ℝ)) *
          flagDist (dlsLevelPoint (f D)) ((dlsLevelPoint (f D)).map (act D κ)) ≤
        C * Real.sqrt (wordDist (dlsGens (f D)) 1 κ)

end Arithmetic

end PaperIII
