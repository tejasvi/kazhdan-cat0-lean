import PaperIII.Proofs.Algebra.RandomSubspace
/-!
# L3: expected kernel size of a uniformly random linear map from a linear family

For a bilinear family `M : X → Hom(U, W)` of `F_q`-spaces and uniform `ξ ∈ X` (main.tex l.851,
proof of Theorem 6.7: "`𝔼_ξ |ker 𝖬(ξ)| = 1 + (q^{k₁} − 1) q^{−k₂}`"):
* `sum_card_ker_eq`: `∑_ξ |ker M(ξ)| = ∑_u |{ξ : M(ξ) u = 0}|` (double counting);
* `avg_pow_finrank_ker`: `𝔼_ξ q^{dim ker M(ξ)} = ∑_{u ∈ U} q^{−rank(ξ ↦ M(ξ) u)}`;
* `avg_finrank_ker_le_logb`: `𝔼_ξ dim ker M(ξ) ≤ log_q 𝔼_ξ q^{dim ker M(ξ)}` (Jensen).
-/

namespace PaperIII

namespace L3

open Module Finset

section RandomMap

variable {F : Type*} [Field F] [Fintype F] {X U W : Type*} [AddCommGroup X] [Module F X]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
  [FiniteDimensional F X] [FiniteDimensional F U]

/-- Double counting: `∑_ξ |ker M(ξ)| = ∑_u |ker (ξ ↦ M(ξ) u)|`. -/
theorem sum_card_ker_eq (M : X →ₗ[F] U →ₗ[F] W) [Fintype X] [Fintype U] :
    ∑ ξ : X, Nat.card (LinearMap.ker (M ξ)) = ∑ u : U, Nat.card (LinearMap.ker (M.flip u)) := by
  classical
  have h1 : ∀ ξ : X, Nat.card (LinearMap.ker (M ξ)) = ∑ u : U, if M ξ u = 0 then 1 else 0 := by
    intro ξ
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rfl
  have h2 : ∀ u : U, Nat.card (LinearMap.ker (M.flip u)) = ∑ ξ : X, if M ξ u = 0 then 1 else 0 := by
    intro u
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rfl
  simp_rw [h1, h2]
  exact Finset.sum_comm

omit [FiniteDimensional F X] [FiniteDimensional F U] in
theorem natCard_submodule_real {Y : Type*} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (S : Submodule F Y) : (Nat.card S : ℝ) = (Fintype.card F : ℝ) ^ finrank F S := by
  rw [natCard_submodule]
  push_cast
  rfl

/-- **Expected kernel size.** `𝔼_ξ q^{dim ker M(ξ)} = ∑_{u ∈ U} q^{−rank(ξ ↦ M(ξ) u)}`. -/
theorem avg_pow_finrank_ker [Fintype U] (M : X →ₗ[F] U →ₗ[F] W) :
    avg (fun ξ : X => (Fintype.card F : ℝ) ^ finrank F (LinearMap.ker (M ξ))) =
      ∑ u : U, (Fintype.card F : ℝ) ^ (-(finrank F (LinearMap.range (M.flip u)) : ℤ)) := by
  classical
  have : Finite X := Module.finite_of_finite F
  have : Fintype X := Fintype.ofFinite X
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hX : (Nat.card X : ℝ) = (Fintype.card F : ℝ) ^ finrank F X := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    push_cast
    rfl
  unfold avg
  rw [finsum_eq_sum_of_fintype]
  have hsum : ∑ ξ : X, (Fintype.card F : ℝ) ^ finrank F (LinearMap.ker (M ξ)) =
      ∑ u : U, (Fintype.card F : ℝ) ^ finrank F (LinearMap.ker (M.flip u)) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (sum_card_ker_eq M)
    push_cast at this
    rw [Finset.sum_congr rfl (fun ξ _ => natCard_submodule_real (LinearMap.ker (M ξ))),
      Finset.sum_congr rfl (fun u _ => natCard_submodule_real (LinearMap.ker (M.flip u)))] at this
    exact this
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hrn := LinearMap.finrank_range_add_finrank_ker (M.flip u)
  rw [hX, div_eq_iff (by positivity), zpow_neg, zpow_natCast, ← hrn, pow_add]
  field_simp

omit [FiniteDimensional F U] in
/-- **Jensen for kernels.** `𝔼_ξ dim ker M(ξ) ≤ log_q 𝔼_ξ q^{dim ker M(ξ)}`. -/
theorem avg_finrank_ker_le_logb (M : X →ₗ[F] U →ₗ[F] W) :
    avg (fun ξ : X => (finrank F (LinearMap.ker (M ξ)) : ℝ)) ≤
      Real.logb (Fintype.card F)
        (avg (fun ξ : X => (Fintype.card F : ℝ) ^ finrank F (LinearMap.ker (M ξ)))) := by
  have : Finite X := Module.finite_of_finite F
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have := avg_le_logb_avg_rpow (Fintype.card F : ℝ) hq
    (fun ξ : X => (finrank F (LinearMap.ker (M ξ)) : ℝ))
  simpa only [Real.rpow_natCast] using this

end RandomMap

end L3

end PaperIII
