import P3AG.Spec
import PaperIII.Proofs.Algebra.FFDeg

/-!
# Evaluation at places of degree one, and zeros of functions in `L(k P₀)`

For a global function field `K/F` with constant field `F`:

* `evalAt P x`: for a place `P` of degree `1` and `x ∈ O_P`, the unique constant `c ∈ F` with `x − c ∈ m_P`
  (`evalAt_spec`; the residue field `O_P/m_P` is `1`-dimensional over `F`, so it is spanned by `1`); `evalAt P` is
  additive, `F`-linear and multiplicative on `O_P` (`evalAt_add`, `evalAt_smul`, `evalAt_mul`), and `evalAt P x = 0`
  iff `x ∈ m_P` (`evalAt_eq_zero_iff`);
* `mem_O_of_rr`: functions in `L(k P₀)` lie in `O_Q` for every place `Q ≠ P₀`; `one_mem_rr`: `1 ∈ L(k P₀)`;
* `card_zeros_le`: a nonzero `f ∈ L(k P₀)` vanishes at no more than `k` places of degree `1` other than `P₀`
  (`deg P₀ = 1`): otherwise `f ∈ L(k P₀ − ∑_{Q ∈ S} Q)`, a divisor of negative degree, and `ℓ = 0` there by `H_RR`.
-/

namespace P3AG

open PaperIII PaperIII.AuxFFProof Module IsLocalRing

namespace AGCodes

variable {F : Type} [Field F] {K : Type} [Field K] [Algebra F K]

section Eval

variable (P : Place F K)

open Classical in
/-- Evaluation at a place `P`: the constant `c` with `x − c ∈ m_P` if there is one, and `0` otherwise. -/
noncomputable def evalAt (x : K) : F :=
  if h : ∃ c : F, x - algebraMap F K c ∈ P.O.nonunits then h.choose else 0

theorem const_eq_of_sub_mem {x : K} {c c' : F} (h : x - algebraMap F K c ∈ P.O.nonunits)
    (h' : x - algebraMap F K c' ∈ P.O.nonunits) : c = c' := by
  have hd : algebraMap F K (c' - c) ∈ P.O.nonunits := by
    have h2 := sub_mem h h'
    rw [map_sub]
    convert h2 using 1
    ring
  exact (sub_eq_zero.mp (eq_zero_of_const_mem_nonunits P hd)).symm

theorem evalAt_eq {x : K} {c : F} (h : x - algebraMap F K c ∈ P.O.nonunits) : evalAt P x = c := by
  have hex : ∃ c : F, x - algebraMap F K c ∈ P.O.nonunits := ⟨c, h⟩
  rw [evalAt, dite_eq_left hex]
  exact const_eq_of_sub_mem P hex.choose_spec h

/-- At a place of degree `1`, every `x ∈ O_P` is congruent to a constant modulo `m_P`. -/
theorem exists_const_sub_mem (hdeg : P.deg = 1) {x : K} (hx : x ∈ P.O) :
    ∃ c : F, x - algebraMap F K c ∈ P.O.nonunits := by
  let _ : Algebra F (ResidueField P.O) := P.toResidue.toAlgebra
  have h1 : finrank F (ResidueField P.O) = 1 := hdeg
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : ResidueField P.O) one_ne_zero).mp h1
    (residue P.O ⟨x, hx⟩)
  refine ⟨c, ?_⟩
  have hc' : residue P.O (⟨algebraMap F K c, P.const_mem c⟩ * 1) = residue P.O ⟨x, hx⟩ := by
    rw [← smul_residue P c 1, map_one]
    exact hc
  rw [mul_one] at hc'
  have hm : (⟨x, hx⟩ - ⟨algebraMap F K c, P.const_mem c⟩ : P.O) ∈ maximalIdeal P.O := by
    rw [← residue_eq_zero_iff, map_sub, hc', sub_self]
  exact ValuationSubring.coe_mem_nonunits_iff.mpr hm

variable {P}

theorem evalAt_spec (hdeg : P.deg = 1) {x : K} (hx : x ∈ P.O) :
    x - algebraMap F K (evalAt P x) ∈ P.O.nonunits := by
  obtain ⟨c, hc⟩ := exists_const_sub_mem P hdeg hx
  rw [evalAt_eq P hc]
  exact hc

theorem evalAt_add (hdeg : P.deg = 1) {x y : K} (hx : x ∈ P.O) (hy : y ∈ P.O) :
    evalAt P (x + y) = evalAt P x + evalAt P y := by
  apply evalAt_eq
  have h := add_mem (evalAt_spec hdeg hx) (evalAt_spec hdeg hy)
  rw [map_add]
  convert h using 1
  ring

theorem evalAt_smul (hdeg : P.deg = 1) (c : F) {x : K} (hx : x ∈ P.O) :
    evalAt P (c • x) = c * evalAt P x := by
  apply evalAt_eq
  have h := mul_mem_nonunits P (P.const_mem c) (evalAt_spec hdeg hx)
  rw [Algebra.smul_def, map_mul]
  convert h using 1
  ring

theorem evalAt_mul (hdeg : P.deg = 1) {x y : K} (hx : x ∈ P.O) (hy : y ∈ P.O) :
    evalAt P (x * y) = evalAt P x * evalAt P y := by
  apply evalAt_eq
  have h1 := mul_mem_nonunits P hx (evalAt_spec hdeg hy)
  have h2 := mul_mem_nonunits P (P.const_mem (evalAt P y)) (evalAt_spec hdeg hx)
  have h := add_mem h1 h2
  rw [map_mul]
  convert h using 1
  ring

theorem evalAt_one : evalAt P (1 : K) = 1 := by
  apply evalAt_eq
  rw [map_one, sub_self]
  exact zero_mem _

theorem evalAt_eq_zero_iff (hdeg : P.deg = 1) {x : K} (hx : x ∈ P.O) :
    evalAt P x = 0 ↔ x ∈ P.O.nonunits := by
  constructor
  · intro h
    have h' := evalAt_spec hdeg hx
    rwa [h, map_zero, sub_zero] at h'
  · intro h
    apply evalAt_eq
    rwa [map_zero, sub_zero]

end Eval

section Zeros

variable (hK : IsGlobalFunctionField F K) (hC : IsConstantField F K)
include hK hC

/-- Functions in `L(k P₀)` lie in `O_Q` for every place `Q ≠ P₀`. -/
theorem mem_O_of_rr {P₀ Q : Place F K} (hQ : Q ≠ P₀) {k : ℕ} {f : K}
    (hf : f ∈ rrSpace (k • divS {P₀})) : f ∈ Q.O := by
  by_cases hf0 : f = 0
  · rw [hf0]
    exact Q.O.zero_mem
  rcases hf with h | h
  · exact absurd h hf0
  apply mem_O_of_ord_nonneg Q hK hC hf0
  have h' := h Q
  simpa [divS_apply, hQ] using h'

theorem one_mem_rr (k : ℕ) (P₀ : Place F K) : (1 : K) ∈ rrSpace (k • divS {P₀}) := by
  refine Or.inr fun P => ?_
  have h := ord_algebraMap P hK hC (one_ne_zero (α := F))
  rw [map_one] at h
  rw [h]
  have h0 : (0 : Divisor F K) P ≤ divS {P₀} P := divS_nonneg {P₀} P
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h0 ⊢
  have := mul_nonneg (Nat.cast_nonneg (α := ℤ) k) h0
  linarith

omit hK hC in
theorem deg_neg (A : Divisor F K) : (-A).deg = -A.deg := by
  have h := deg_add A (-A)
  rw [add_neg_cancel] at h
  have h0 : (0 : Divisor F K).deg = 0 := by simp [Divisor.deg]
  linarith

/-- **Zeros of a function in `L(k P₀)`**: a nonzero `f ∈ L(k P₀)` vanishes at no more than `k` places of degree `1`
other than `P₀` (`deg P₀ = 1`). -/
theorem card_zeros_le [Fintype F] (hRR : H_RR) {P₀ : Place F K} (hP₀ : P₀.deg = 1)
    {S : Finset (Place F K)} (hS : P₀ ∉ S) (hSdeg : ∀ Q ∈ S, Q.deg = 1) {k : ℕ} {f : K} (hf0 : f ≠ 0)
    (hf : f ∈ rrSpace (k • divS {P₀})) (hz : ∀ Q ∈ S, f ∈ Q.O.nonunits) : S.card ≤ k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hfin, -, -, -, hneg, -, -⟩ := hRR F K hK hC
  obtain ⟨A, hA⟩ : ∃ A : Divisor F K, A = k • divS {P₀} + -divS S := ⟨_, rfl⟩
  have hsum : ∑ v ∈ S, (v.deg : ℤ) = S.card := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hSdeg v hv, Nat.cast_one]]
    simp
  have hdeg : A.deg < 0 := by
    rw [hA, deg_add, deg_neg, deg_nsmul, deg_divS_eq, deg_divS_eq, Finset.sum_singleton, hP₀, hsum]
    push_cast
    omega
  have hmem : f ∈ rrSpace A := by
    refine Or.inr fun Q => ?_
    rcases hf with h | h
    · exact absurd h hf0
    have hQ := h Q
    have e : A Q = (k • divS {P₀}) Q - divS S Q := by
      rw [hA, Finsupp.add_apply, Finsupp.neg_apply, sub_eq_add_neg]
    rw [e]
    by_cases hQS : Q ∈ S
    · have hne : Q ≠ P₀ := fun h => hS (h ▸ hQS)
      have hpos := ord_pos_of_mem_nonunits Q hK hC hf0 (hz Q hQS)
      have e1 : (k • divS {P₀}) Q = 0 := by simp [divS_apply, hne]
      rw [e1, divS_apply, ite_eq_left hQS]
      omega
    · rw [divS_apply, ite_eq_right hQS, sub_zero]
      exact hQ
  have hell : finrank F (Submodule.span F (rrSpace A)) = 0 := hneg A hdeg
  have := hfin A
  have hbot : Submodule.span F (rrSpace A) = ⊥ := Submodule.finrank_eq_zero.mp hell
  have hspan : f ∈ Submodule.span F (rrSpace A) := Submodule.subset_span hmem
  rw [hbot, Submodule.mem_bot] at hspan
  exact hf0 hspan

end Zeros

end AGCodes

end P3AG
