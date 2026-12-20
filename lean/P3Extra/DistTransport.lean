import P3Extra.Spec
import PaperIII.Proofs.Flags.Grass
/-!
# Theorem 6.14(ii): monotonicity of the Euclidean distortion of vector buildings

`main.tex` l.1100: "By Corollary 4.3(iii),(iv), `c_2(𝒱(k^n)) ≥ c_2(𝒱(F_p^{3⌊n/3⌋}))`." For a field `k`
of characteristic `p` and `m ≤ n` there is a map `𝒱(F_p^m) → 𝒱(k^n)` preserving weighted flags and
the flag distance: base change `x ↦ x ⊗ k` (Corollary 4.3(iii)) followed by a linear isomorphism
`k ⊗ F_p^m ≅ k^m`, then `n − m` extensions by a complementary line (Corollary 4.3(iv)), each
followed by a linear isomorphism `k^j × k ≅ k^{j+1}`; linear isomorphisms act isometrically
(`Flg.isWFlag_map`, `Flg.flagDist_map`). Composing a distortion-`c` embedding of `𝒱(k^n)` with
such a map gives one of `𝒱(F_p^m)` (`euclDistortionLE_of_isFlagIsom`).
-/

namespace P3Extra

open PaperIII Module

namespace DistTransport

section Isom

variable {k₁ : Type} [Field k₁] {V₁ : Type} [AddCommGroup V₁] [Module k₁ V₁]
  {k₂ : Type} [Field k₂] {V₂ : Type} [AddCommGroup V₂] [Module k₂ V₂]
  {k₃ : Type} [Field k₃] {V₃ : Type} [AddCommGroup V₃] [Module k₃ V₃]

/-- `T` maps weighted flags to weighted flags and preserves the flag distance between them. -/
def IsFlagIsom (T : Filt k₁ V₁ → Filt k₂ V₂) : Prop :=
  (∀ x, IsWFlag x → IsWFlag (T x)) ∧
    ∀ x y, IsWFlag x → IsWFlag y → flagDist (T x) (T y) = flagDist x y

theorem IsFlagIsom.comp {T : Filt k₁ V₁ → Filt k₂ V₂} {T' : Filt k₂ V₂ → Filt k₃ V₃}
    (hT : IsFlagIsom T) (hT' : IsFlagIsom T') : IsFlagIsom (T' ∘ T) :=
  ⟨fun x hx => hT'.1 _ (hT.1 x hx), fun x y hx hy => by
    simp only [Function.comp_apply]
    rw [hT'.2 _ _ (hT.1 x hx) (hT.1 y hy), hT.2 x y hx hy]⟩

/-- **Transfer of Euclidean distortion** along a flag isometry `𝒱(V₁) → 𝒱(V₂)`. -/
theorem euclDistortionLE_of_isFlagIsom {T : Filt k₁ V₁ → Filt k₂ V₂} (hT : IsFlagIsom T) {B : ℝ}
    (hB : EuclDistortionLE {x : Filt k₂ V₂ | IsWFlag x} flagDist B) :
    EuclDistortionLE {x : Filt k₁ V₁ | IsWFlag x} flagDist B := by
  intro ε hε
  obtain ⟨H, i1, i2, i3, h, c, hc, hh⟩ := hB ε hε
  refine ⟨H, i1, i2, i3, h ∘ T, c, hc, fun x hx y hy => ?_⟩
  have h' := hh (T x) (hT.1 x hx) (T y) (hT.1 y hy)
  rw [hT.2 x y hx hy] at h'
  exact h'

end Isom

/-- Linear isomorphisms act isometrically on weighted flags. -/
theorem isFlagIsom_map {k : Type} [Field k] {V V' : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] (e : V ≃ₗ[k] V') :
    IsFlagIsom (Filt.map (e : V →ₗ[k] V')) :=
  ⟨fun _ hx => Flg.isWFlag_map e hx, fun x y _ _ => Flg.flagDist_map _ e.injective x y⟩

/-- One extension by a complementary line: `𝒱(k^m) → 𝒱(k^m × k) ≅ 𝒱(k^{m+1})`. -/
theorem isFlagIsom_succ (k : Type) [Field k] (m : ℕ) :
    ∃ T : Filt k (Fin m → k) → Filt k (Fin (m + 1) → k), IsFlagIsom T := by
  let ι := LinearMap.inl k (Fin m → k) k
  let L₀ := LinearMap.range (LinearMap.inr k (Fin m → k) k)
  have hι : Function.Injective ι := LinearMap.inl_injective
  have hc : IsCompl (LinearMap.range ι) L₀ := LinearMap.isCompl_range_inl_inr
  have hL₀ : finrank k L₀ = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective, finrank_self]
  have hext : IsFlagIsom (Filt.extendByLine ι L₀) :=
    ⟨fun x hx => (cor_grass_iv k _ _ ι L₀ hι hc hL₀ x x hx hx).1,
      fun x y hx hy => (cor_grass_iv k _ _ ι L₀ hι hc hL₀ x y hx hy).2⟩
  have hdim : finrank k ((Fin m → k) × k) = finrank k (Fin (m + 1) → k) := by
    simp [finrank_prod]
  exact ⟨_, hext.comp (isFlagIsom_map (LinearEquiv.ofFinrankEq _ _ hdim))⟩

/-- `𝒱(k^m) → 𝒱(k^n)` for `m ≤ n`. -/
theorem isFlagIsom_le (k : Type) [Field k] {m n : ℕ} (hmn : m ≤ n) :
    ∃ T : Filt k (Fin m → k) → Filt k (Fin n → k), IsFlagIsom T := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨id, fun x hx => hx, fun x y _ _ => rfl⟩
  | succ n _ ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := isFlagIsom_succ k n
    exact ⟨T' ∘ T, hT.comp hT'⟩

/-- Base change `𝒱(F_p^m) → 𝒱(k ⊗ F_p^m) ≅ 𝒱(k^m)` for a field `k` of characteristic `p`. -/
theorem isFlagIsom_baseChange (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (m : ℕ) :
    ∃ T : Filt (ZMod p) (Fin m → ZMod p) → Filt k (Fin m → k), IsFlagIsom T := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hbc : IsFlagIsom (fun x : Filt (ZMod p) (Fin m → ZMod p) => Filt.baseChange k x) :=
    ⟨fun x hx => (cor_grass_iii (ZMod p) k _ x x hx hx).1,
      fun x y hx hy => (cor_grass_iii (ZMod p) k _ x y hx hy).2⟩
  have hdim : finrank k (TensorProduct (ZMod p) k (Fin m → ZMod p)) = finrank k (Fin m → k) := by
    rw [finrank_baseChange, finrank_fin_fun, finrank_fin_fun]
  exact ⟨_, hbc.comp (isFlagIsom_map (LinearEquiv.ofFinrankEq _ _ hdim))⟩

/-- **`c_2(𝒱(k^n)) ≥ c_2(𝒱(F_p^m))`** for `m ≤ n` and a field `k` of characteristic `p`. -/
theorem euclDistortionLE_restrict (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    {m n : ℕ} (hmn : m ≤ n) {B : ℝ}
    (hB : EuclDistortionLE {x : Filt k (Fin n → k) | IsWFlag x} flagDist B) :
    EuclDistortionLE {x : Filt (ZMod p) (Fin m → ZMod p) | IsWFlag x} flagDist B := by
  obtain ⟨T, hT⟩ := isFlagIsom_baseChange p k m
  obtain ⟨T', hT'⟩ := isFlagIsom_le k hmn
  exact euclDistortionLE_of_isFlagIsom (hT.comp hT') hB

end DistTransport

end P3Extra
