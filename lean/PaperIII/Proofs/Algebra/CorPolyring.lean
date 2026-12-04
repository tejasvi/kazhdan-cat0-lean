import PaperIII.Proofs.Algebra.PolyCore
import PaperIII.Proofs.Algebra.CorFF
/-!
# Corollary 6.21, bound (polynomial rings, main.tex l.1062–1074)

`cor_polyring_bound : stmt_cor_polyring_bound`: `polygrowth_bound` for `SL_n(K)`,
`K = F[x_1, …, x_m]/𝔪`, acting on `Kⁿ`, with the flag `P_a = image of the polynomials of total
degree ≤ a` (a Krylov flag of `w₀ = 1`): `x_l P_a ⊆ P_{a+1}`, scalars preserve `P_a`,
`P_a = P_{a+1}` forces `P_a = K` (an `F[x]`-invariant subspace containing `1`), and
`dim P_a ≤ (a + 1)^m`. With `φ = 1`: `γ ≥ (L+1)²/(log₂ D)²` and `(L + 2)^m > D/2`.
-/

namespace PaperIII

open Module L3 MvPolynomial

section Poly

variable {F : Type*} [Field F] {m : ℕ} (𝔪 : Ideal (MvPolynomial (Fin m) F)) [𝔪.IsMaximal]

/-- `P_a`: the image in `F[x]/𝔪` of the polynomials of total degree `≤ a`. -/
noncomputable def degPoly (a : ℕ) : Submodule F (MvPolynomial (Fin m) F ⧸ 𝔪) :=
  (restrictTotalDegree (Fin m) F a).map (Ideal.Quotient.mkₐ F 𝔪).toLinearMap

theorem mem_degPoly {a : ℕ} {w : MvPolynomial (Fin m) F ⧸ 𝔪} :
    w ∈ degPoly 𝔪 a ↔ ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ a ∧
      Ideal.Quotient.mk 𝔪 p = w := by
  simp [degPoly, mem_restrictTotalDegree]

theorem degPoly_mono : Monotone (degPoly 𝔪) := by
  intro a b hab w hw
  obtain ⟨p, hp, rfl⟩ := (mem_degPoly 𝔪).mp hw
  exact (mem_degPoly 𝔪).mpr ⟨p, hp.trans hab, rfl⟩

theorem one_mem_degPoly (a : ℕ) : (1 : MvPolynomial (Fin m) F ⧸ 𝔪) ∈ degPoly 𝔪 a :=
  (mem_degPoly 𝔪).mpr ⟨1, by simp, map_one _⟩

theorem X_mul_mem_degPoly (l : Fin m) {a : ℕ} {w : MvPolynomial (Fin m) F ⧸ 𝔪}
    (hw : w ∈ degPoly 𝔪 a) :
    Ideal.Quotient.mk 𝔪 (X l) * w ∈ degPoly 𝔪 (a + 1) := by
  obtain ⟨p, hp, rfl⟩ := (mem_degPoly 𝔪).mp hw
  refine (mem_degPoly 𝔪).mpr ⟨X l * p, ?_, by rw [map_mul]⟩
  calc (X l * p).totalDegree ≤ (X l : MvPolynomial (Fin m) F).totalDegree + p.totalDegree :=
        totalDegree_mul _ _
    _ ≤ a + 1 := by rw [totalDegree_X]; omega

theorem algebraMap_mul_mem_degPoly (c : F) {a : ℕ} {w : MvPolynomial (Fin m) F ⧸ 𝔪}
    (hw : w ∈ degPoly 𝔪 a) :
    algebraMap F (MvPolynomial (Fin m) F ⧸ 𝔪) c * w ∈ degPoly 𝔪 a := by
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ c hw

theorem degPoly_zero_le_span : degPoly 𝔪 0 ≤ Submodule.span F {1} := by
  intro w hw
  obtain ⟨p, hp, rfl⟩ := (mem_degPoly 𝔪).mp hw
  have hp0 : p.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hp0
  rw [hp0]
  have : Ideal.Quotient.mk 𝔪 (C (p.coeff 0)) =
      (p.coeff 0) • (1 : MvPolynomial (Fin m) F ⧸ 𝔪) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)

theorem finrank_degPoly_zero [FiniteDimensional F (MvPolynomial (Fin m) F ⧸ 𝔪)] :
    finrank F (degPoly 𝔪 0) = 1 := by
  apply le_antisymm
  · calc finrank F (degPoly 𝔪 0) ≤ finrank F (Submodule.span F {(1 : MvPolynomial (Fin m) F ⧸ 𝔪)}) :=
          Submodule.finrank_mono (degPoly_zero_le_span 𝔪)
      _ ≤ 1 := by
          have := finrank_span_le_card (R := F) ({1} : Set (MvPolynomial (Fin m) F ⧸ 𝔪))
          simpa using this
  · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    have := one_mem_degPoly 𝔪 0
    rw [h] at this
    exact one_ne_zero ((Submodule.mem_bot F).mp this)

theorem degPoly_stab (a : ℕ) (h : degPoly 𝔪 a = degPoly 𝔪 (a + 1)) : degPoly 𝔪 a = ⊤ := by
  have hinv : ∀ r : MvPolynomial (Fin m) F, ∀ w ∈ degPoly 𝔪 a,
      Ideal.Quotient.mk 𝔪 r * w ∈ degPoly 𝔪 a := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      intro w hw
      exact algebraMap_mul_mem_degPoly 𝔪 c hw
    | add p q hp hq =>
      intro w hw
      rw [map_add, add_mul]
      exact Submodule.add_mem _ (hp w hw) (hq w hw)
    | mul_X p l hp =>
      intro w hw
      rw [map_mul, mul_assoc]
      have h1 : Ideal.Quotient.mk 𝔪 (X l) * w ∈ degPoly 𝔪 a := by
        rw [h]
        exact X_mul_mem_degPoly 𝔪 l hw
      exact hp _ h1
  rw [eq_top_iff]
  intro w _
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
  have := hinv r 1 (one_mem_degPoly 𝔪 a)
  rwa [mul_one] at this

theorem finrank_degPoly_le [Fintype F] [FiniteDimensional F (MvPolynomial (Fin m) F ⧸ 𝔪)]
    (a : ℕ) : finrank F (degPoly 𝔪 a) ≤ (a + 1) ^ m := by
  classical
  let g : (Fin m → Fin (a + 1)) → MvPolynomial (Fin m) F ⧸ 𝔪 := fun f =>
    Ideal.Quotient.mk 𝔪 (monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))) 1)
  have hle : degPoly 𝔪 a ≤ Submodule.span F (Set.range g) := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := (mem_degPoly 𝔪).mp hw
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun v hv => ?_
    have hva : ∀ i, v i ≤ a := by
      intro i
      have h1 := le_totalDegree hv
      have h2 : v i ≤ v.sum fun _ e => e := by
        by_cases hi : i ∈ v.support
        · exact Finset.single_le_sum (f := fun j => v j) (fun _ _ => Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]
          exact Nat.zero_le _
      omega
    have hv' : v = Finsupp.equivFunOnFinite.symm (fun i => ((⟨v i, by have := hva i; omega⟩ :
        Fin (a + 1)) : ℕ)) := by
      ext i
      simp
    have hmono : (monomial v (p.coeff v) : MvPolynomial (Fin m) F) =
        p.coeff v • monomial v (1 : F) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have : Ideal.Quotient.mk 𝔪 (monomial v (p.coeff v)) =
        p.coeff v • g (fun i => ⟨v i, by have := hva i; omega⟩) := by
      simp only [g]
      rw [← hv', hmono]
      first
        | exact map_smul (Ideal.Quotient.mkₐ F 𝔪) (p.coeff v) (monomial v (1 : F))
        | rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  calc finrank F (degPoly 𝔪 a) ≤ finrank F (Submodule.span F (Set.range g)) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin m → Fin (a + 1)) := finrank_range_le_card g
    _ = (a + 1) ^ m := by simp

theorem polyCoef_mem (ζ : F) (z : ℕ) (c : Option (Fin m) ⊕ Fin z) {b : ℕ}
    {w : MvPolynomial (Fin m) F ⧸ 𝔪} (hw : w ∈ degPoly 𝔪 b) :
    (Sum.elim (fun o : Option (Fin m) => o.elim 1 fun l => Ideal.Quotient.mk 𝔪 (X l))
      (fun _ : Fin z => algebraMap F (MvPolynomial (Fin m) F ⧸ 𝔪) ζ)) c * w ∈
        degPoly 𝔪 (b + 1) := by
  have hw' := degPoly_mono 𝔪 (Nat.le_succ b) hw
  rcases c with (_ | l) | _
  · show (1 : MvPolynomial (Fin m) F ⧸ 𝔪) * w ∈ _
    rw [one_mul]
    exact hw'
  · exact X_mul_mem_degPoly 𝔪 l hw
  · exact algebraMap_mul_mem_degPoly 𝔪 ζ hw'

theorem avg_one_le {α : Type*} [Finite α] : avg (fun _ : α => (1 : ℝ)) ≤ 1 := by
  have := Fintype.ofFinite α
  rw [Flg.avg_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self_le_one _

open Matrix in
/-- **Corollary 6.21, bound**, for any family of coefficients `c` with `c P_a ⊆ P_{a+1}`. -/
theorem polyring_core [Fintype F] (hm : 1 ≤ m) (n : ℕ) (hn : 3 ≤ n) {J : Type*} [Finite J]
    (coef : J → MvPolynomial (Fin m) F ⧸ 𝔪)
    (hcoef : ∀ c b, ∀ w ∈ degPoly 𝔪 b, coef c * w ∈ degPoly 𝔪 (b + 1))
    (hD : 2 ≤ finrank F (MvPolynomial (Fin m) F ⧸ 𝔪)) :
    ENNReal.ofReal ((max (((finrank F (MvPolynomial (Fin m) F ⧸ 𝔪) : ℕ) / 2 : ℝ) ^
        (1 / (m : ℝ)) - 1) 0) ^ 2 / (log2 (finrank F (MvPolynomial (Fin m) F ⧸ 𝔪))) ^ 2) ≤
      gammaCay
        (fun a : OffDiag n × J × Bool => slElem a.1.2 ((if a.2.2 then 1 else -1) * coef a.2.1))
        (VB.dist : VB F (Fin n → MvPolynomial (Fin m) F ⧸ 𝔪) →
          VB F (Fin n → MvPolynomial (Fin m) F ⧸ 𝔪) → ℝ) := by
  classical
  have hfd : FiniteDimensional F (MvPolynomial (Fin m) F ⧸ 𝔪) :=
    Module.finite_of_finrank_pos (by omega)
  have : Finite (MvPolynomial (Fin m) F ⧸ 𝔪) := Module.finite_of_finite F
  letI : Field (MvPolynomial (Fin m) F ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hn2 : 2 ≤ n := by omega
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
  have hT : ∀ (a : OffDiag n × J × Bool) (b : ℕ), ∀ w ∈ degPoly 𝔪 b,
      LinearMap.mulLeft F ((if a.2.2 then 1 else -1) * coef a.2.1) w ∈ degPoly 𝔪 (b + 1) := by
    intro a b w hw
    rw [LinearMap.mulLeft_apply, mul_assoc]
    have h := hcoef a.2.1 b w hw
    by_cases h2 : a.2.2
    · rw [if_pos h2, one_mul]
      exact h
    · rw [if_neg h2, neg_one_mul]
      exact Submodule.neg_mem _ h
  obtain ⟨hlt, hγ⟩ := polygrowth_bound (k := F) (W := MvPolynomial (Fin m) F ⧸ 𝔪)
    (G := Matrix.SpecialLinearGroup (Fin n) (MvPolynomial (Fin m) F ⧸ 𝔪))
    (I := OffDiag n × J × Bool) n hn hD (degPoly 𝔪) (degPoly_mono 𝔪) (finrank_degPoly_zero 𝔪)
    (degPoly_stab 𝔪) (SLRep (Fin n) (MvPolynomial (Fin m) F ⧸ 𝔪) F) (SLRep_transitive F)
    (fun a => slElem a.1.2 ((if a.2.2 then 1 else -1) * coef a.2.1)) (fun a => a.1)
    (fun a => LinearMap.mulLeft F ((if a.2.2 then 1 else -1) * coef a.2.1))
    (fun a => by
      apply LinearMap.ext
      intro v
      rw [SLRep_apply, elemMap_apply]
      show Matrix.transvection a.1.1.1 a.1.1.2 ((if a.2.2 then 1 else -1) * coef a.2.1) *ᵥ v = _
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
      rfl)
    hT (fun _ => False) (fun _ h => h.elim) 1 (by simpa using avg_one_le) one_pos
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hγ
  set D := finrank F (MvPolynomial (Fin m) F ⧸ 𝔪) with hDdef
  set L := sSup {a : ℕ | 2 * finrank F (degPoly 𝔪 a) ≤ D} with hLdef
  have hDpos : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hfL : finrank F (degPoly 𝔪 (L + 1)) ≤ (L + 1 + 1) ^ m := finrank_degPoly_le 𝔪 (L + 1)
  have hbase : (D : ℝ) / 2 < ((L : ℝ) + 2) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : (D : ℝ) < 2 * (finrank F (degPoly 𝔪 (L + 1)) : ℝ) := by exact_mod_cast hlt
    have h2 : (finrank F (degPoly 𝔪 (L + 1)) : ℝ) ≤ ((L : ℝ) + 2) ^ m := by
      have : ((L + 1 + 1) ^ m : ℕ) = (((L : ℝ) + 2) ^ m) := by push_cast; ring
      rw [← this]
      exact_mod_cast hfL
    linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL2 : (0 : ℝ) ≤ (L : ℝ) + 2 := by positivity
  have ht : ((D : ℝ) / 2) ^ (1 / (m : ℝ)) < (L : ℝ) + 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : ((L : ℝ) + 2) ^ (m : ℝ) ≤ (((D : ℝ) / 2) ^ (1 / (m : ℝ))) ^ (m : ℝ) :=
      Real.rpow_le_rpow hL2 hcon hm'.le
    rw [one_div, Real.rpow_inv_rpow (by positivity) hm'.ne'] at h1
    linarith
  have hmax : max (((D : ℝ) / 2) ^ (1 / (m : ℝ)) - 1) 0 ≤ (L : ℝ) + 1 := by
    apply max_le
    · linarith
    · positivity
  have hsq : (max (((D : ℝ) / 2) ^ (1 / (m : ℝ)) - 1) 0) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have hden : (0 : ℝ) ≤ (log2 D) ^ 2 := by positivity
  rw [one_mul]
  exact div_le_div_of_nonneg_right hsq hden

end Poly

/-- **Corollary 6.21, bound** (main.tex l.1062–1066). -/
theorem cor_polyring_bound : stmt_cor_polyring_bound := by
  intro F _ _ m n hm hn ζ _ 𝔪 _ hD
  exact polyring_core 𝔪 hm n hn _ (fun c _ _ hw => polyCoef_mem 𝔪 ζ _ c hw) hD

end PaperIII
