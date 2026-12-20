import P3Heis.Schrodinger
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
/-!
# Corollary 6.22, Heisenberg example: simple `F[H₃(ℤ)]`-modules of unbounded dimension

The paper's proof (`main.tex` l.1243): for a prime `ℓ ≠ char F`, the centre of `H₃(ℤ/ℓ)` acts
nontrivially on some simple module, of dimension `≥ ℓ`. Here, for a finite field `F` and `N : ℕ`: choose a prime
`ℓ ≥ N` different from `char F`, an irreducible factor `g` of the cyclotomic polynomial `Φ_ℓ` over
`F`, and `K = F[t]/(g) = F(ω)` with `ω = t` a primitive `ℓ`-th root of unity
(`exists_primitive_root_adjoin`). The Schrödinger representation of `H₃(ℤ)` on `K^{ℤ/ℓ}` for the
additive character `a ↦ ω^a` is a simple `F[H₃(ℤ)]`-module (`Schr.rho_simple`) of dimension
`[K : F] · ℓ ≥ ℓ ≥ N` over `F`.
-/

namespace P3Heis

open Polynomial

/-- **A primitive `ℓ`-th root of unity generating a finite extension**: for `ℓ` prime with `ℓ ≠ 0`
in `F`, an irreducible factor `g` of `Φ_ℓ` has the primitive `ℓ`-th root of unity `t` in
`F[t]/(g)`. -/
theorem exists_primitive_root_adjoin (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : F) ≠ 0) :
    ∃ g : Polynomial F, Irreducible g ∧ IsPrimitiveRoot (AdjoinRoot.root g) ℓ := by
  have hdeg : 0 < (cyclotomic ℓ F).natDegree := by
    rw [natDegree_cyclotomic, Nat.totient_prime Fact.out]
    have := (Fact.out : ℓ.Prime).two_le
    omega
  obtain ⟨g, hg, hdvd⟩ := exists_irreducible_of_natDegree_pos hdeg
  refine ⟨g, hg, ?_⟩
  have : Fact (Irreducible g) := ⟨hg⟩
  have : NeZero (ℓ : AdjoinRoot g) := ⟨by
    rw [← map_natCast (algebraMap F (AdjoinRoot g))]
    exact (_root_.map_ne_zero _).mpr hℓ⟩
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic ℓ (algebraMap F (AdjoinRoot g)), IsRoot, eval_map,
    ← aeval_def]
  refine aeval_eq_zero_of_dvd_aeval_eq_zero hdvd ?_
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- **Corollary 6.22, second assertion, part (b)** (`main.tex` l.1239): for a finite field `F`, the algebra `F[H₃(ℤ)]`
has finite-dimensional simple modules of arbitrarily large dimension. -/
theorem heis_simple_unbounded (F : Type) [Field F] [Fintype F] :
    ∀ N : ℕ, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (MonoidAlgebra F heis) W) (_ : Module F W)
      (_ : IsScalarTower F (MonoidAlgebra F heis) W) (_ : FiniteDimensional F W),
      IsSimpleModule (MonoidAlgebra F heis) W ∧ N ≤ Module.finrank F W := by
  intro N
  obtain ⟨ℓ, hℓN, hℓ⟩ := Nat.exists_infinite_primes (N + ringChar F + 2)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓF : (ℓ : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ ℓ := (ringChar.spec F ℓ).mp h0
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · omega
  obtain ⟨g, hg, hω⟩ := exists_primitive_root_adjoin F ℓ hℓF
  have : Fact (Irreducible g) := ⟨hg⟩
  have hfd : FiniteDimensional F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let ψ : AddChar (ZMod ℓ) (AdjoinRoot g) := AddChar.zmodChar ℓ hω.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root ℓ hω
  have hψ1 : ψ 1 = AdjoinRoot.root g := by
    rw [AddChar.zmodChar_apply, ZMod.val_one, pow_one]
  have hgen : Algebra.adjoin F {ψ 1} = ⊤ := by
    rw [hψ1]
    exact AdjoinRoot.adjoinRoot_eq_top
  have hℓK : (ℓ : AdjoinRoot g) ≠ 0 := by
    rw [← map_natCast (algebraMap F (AdjoinRoot g))]
    exact (_root_.map_ne_zero _).mpr hℓF
  refine ⟨(Schr.rho F ψ).asModule, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Schr.rho_simple F ψ hψ hgen hℓK, ?_⟩
  rw [Schr.finrank_asModule F ψ]
  have hK : 0 < Module.finrank F (AdjoinRoot g) := Module.finrank_pos
  nlinarith

end P3Heis
