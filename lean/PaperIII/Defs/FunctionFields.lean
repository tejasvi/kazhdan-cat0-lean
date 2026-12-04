import PaperIII.Defs.Flags
/-!
# The paper: global function fields (main.tex §6.2 and §7), only as far as the statements need

Definitional choices (see `lean/STATEMENTS.md`):
* **Global function field over `F_q`** (`IsGlobalFunctionField`): `K` is a finite extension of
  `F_q(t)` for some `t ∈ K` transcendental over `F_q`; **constant field `F_q`**
  (`IsConstantField`): every element of `K` algebraic over `F_q` lies in `F_q`.
* **Places** of `K/F_q`: proper valuation subrings `O ⊊ K` containing `F_q` (Stichtenoth, numbers
  UNVERIFIED:
  Def. 1.1.4/Thm 1.1.6: places are the maximal ideals of such rings). `ord_P(x)` is the largest
  `n` with `x ∈ m_P^n` for `x ∈ O_P`, and `−ord_P(x⁻¹)` otherwise; `deg P = [O_P/m_P : F_q]`.
* **Divisors** are finitely supported `Place →₀ ℤ`; `L(A) = {x : x = 0 ∨ ∀P, ord_P(x) ≥ −A(P)}`;
  `ℓ(A) = dim_{F_q} span L(A)` (`L(A)` is already a subspace); genus `g = sup_A (deg A − ℓ(A) + 1)`
  (Stichtenoth Def. 1.4.15; finiteness of this supremum is Riemann's theorem, part of `H_RR`).
* **`S`-integers** `O_S = ⋂_{P ∉ S} O_P` for a finite set `S` of places; `D_S = ∑_{v ∈ S} v`.
-/

namespace PaperIII

open Module

section Basic

variable (Fq : Type*) [Field Fq] (K : Type*) [Field K] [Algebra Fq K]

/-- `K` is a global function field over `F_q`: a finite extension of `F_q(t)`, `t` transcendental. -/
def IsGlobalFunctionField : Prop :=
  ∃ t : K, Transcendental Fq t ∧ FiniteDimensional (IntermediateField.adjoin Fq {t}) K

/-- The constant field of `K/F_q` is `F_q`. -/
def IsConstantField : Prop :=
  ∀ x : K, IsAlgebraic Fq x → x ∈ Set.range (algebraMap Fq K)

/-- A place of `K/F_q`, given by its valuation ring. -/
structure Place where
  O : ValuationSubring K
  const_mem : ∀ c : Fq, algebraMap Fq K c ∈ O
  ne_top : O ≠ ⊤

variable {Fq K}

namespace Place

/-- `max {n : x ∈ m_P^n}` for `x ∈ O_P`. -/
noncomputable def ordNat (P : Place Fq K) (x : K) : ℕ :=
  sSup {n : ℕ | ∃ y : P.O, (y : K) = x ∧ y ∈ IsLocalRing.maximalIdeal P.O ^ n}

/-- The normalised valuation `ord_P : K^× → ℤ` (junk value at `0`). -/
noncomputable def ord (P : Place Fq K) (x : K) : ℤ :=
  open Classical in
  if x ∈ P.O then (P.ordNat x : ℤ) else -(P.ordNat x⁻¹ : ℤ)

/-- `F_q → O_P/m_P`. -/
noncomputable def toResidue (P : Place Fq K) : Fq →+* IsLocalRing.ResidueField P.O :=
  (IsLocalRing.residue P.O).comp ((algebraMap Fq K).codRestrict P.O P.const_mem)

/-- `deg P = [O_P/m_P : F_q]`. -/
noncomputable def deg (P : Place Fq K) : ℕ :=
  @Module.finrank Fq (IsLocalRing.ResidueField P.O) _ _ P.toResidue.toAlgebra.toModule

end Place

variable (Fq K) in
/-- Divisors of `K/F_q`. -/
abbrev Divisor := Place Fq K →₀ ℤ

/-- `deg A = ∑_P A(P) deg P`. -/
noncomputable def Divisor.deg (A : Divisor Fq K) : ℤ := A.sum fun P n => n * (P.deg : ℤ)

/-- The Riemann–Roch space `L(A)` (as a set; it is an `F_q`-subspace). -/
def rrSpace (A : Divisor Fq K) : Set K := {x | x = 0 ∨ ∀ P : Place Fq K, -A P ≤ P.ord x}

/-- `ℓ(A) = dim_{F_q} L(A)`. -/
noncomputable def ell (A : Divisor Fq K) : ℕ := finrank Fq (Submodule.span Fq (rrSpace A))

variable (Fq K) in
/-- The genus `g = sup_A (deg A − ℓ(A) + 1)` (Stichtenoth Def. 1.4.15). -/
noncomputable def genus : ℤ := sSup (Set.range fun A : Divisor Fq K => A.deg - (ell A : ℤ) + 1)

/-- `D_S = ∑_{v ∈ S} v`. -/
noncomputable def divS (S : Finset (Place Fq K)) : Divisor Fq K := ∑ v ∈ S, Finsupp.single v 1

/-- The ring of `S`-integers `O_S = ⋂_{P ∉ S} O_P`. -/
def sIntegers (S : Finset (Place Fq K)) : Subring K :=
  ⨅ (P : Place Fq K) (_ : P ∉ S), P.O.toSubring

theorem algebraMap_mem_sIntegers (S : Finset (Place Fq K)) (c : Fq) :
    algebraMap Fq K c ∈ sIntegers S := by
  simp only [sIntegers, Subring.mem_iInf]
  intro P _
  exact P.const_mem c

/-- `F_q → O_S`. -/
noncomputable def toSIntegers (S : Finset (Place Fq K)) : Fq →+* sIntegers S :=
  (algebraMap Fq K).codRestrict (sIntegers S) (algebraMap_mem_sIntegers S)

/-- `F_q → O_S/𝔞`. -/
noncomputable def toQuotSIntegers (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) :
    Fq →+* sIntegers S ⧸ 𝔞 :=
  (Ideal.Quotient.mk 𝔞).comp (toSIntegers S)

/-- `deg 𝔞 = dim_{F_q} O_S/𝔞`. -/
noncomputable def idealDeg (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) : ℕ :=
  @Module.finrank Fq (sIntegers S ⧸ 𝔞) _ _ (toQuotSIntegers S 𝔞).toAlgebra.toModule

/-- `O_S/𝔞` as a type with its `F_q`-algebra structure. -/
def QuotS (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) := sIntegers S ⧸ 𝔞

instance (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) : CommRing (QuotS S 𝔞) :=
  inferInstanceAs (CommRing (sIntegers S ⧸ 𝔞))

noncomputable instance (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) :
    Algebra Fq (QuotS S 𝔞) :=
  (toQuotSIntegers S 𝔞).toAlgebra

/-- Reduction `O_S → O_S/𝔞`. -/
noncomputable def redS (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) :
    sIntegers S →+* QuotS S 𝔞 :=
  Ideal.Quotient.mk 𝔞

/-- `P_a ⊆ O_S/𝔞`: the image of `L(a D_S)` (main.tex l.1162). -/
noncomputable def imageRR (S : Finset (Place Fq K)) (𝔞 : Ideal (sIntegers S)) (a : ℕ) :
    Submodule Fq (QuotS S 𝔞) :=
  Submodule.span Fq {y | ∃ x : sIntegers S, (x : K) ∈ rrSpace (a • divS S) ∧ redS S 𝔞 x = y}

end Basic

end PaperIII
