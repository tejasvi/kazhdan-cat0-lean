import PaperIII.Proofs.Bplus.Assembly
/-!
# B+ phase 2: exported API for barycentres of finite families (`IsBarycentre`)

For a finite nonempty family `z : V → X` (any `V : Type*` with `Fintype`), in terms of the
predicate `IsBarycentre z β` of `Defs/CAT0.lean` (`β` minimises `y ↦ 𝔼_v d(y, z_v)²`):
* `exists_isBarycentre` (Hadamard): a barycentre exists;
* `isBarycentre_unique` (CAT(0)): it is unique;
* `variance_of_isBarycentre` (CAT(0)): `d(y,β)² + 𝔼_v d(β,z_v)² ≤ 𝔼_v d(y,z_v)²`;
* `dist_le_avg_of_isBarycentre` (CAT(0)): `d(y,β) ≤ 𝔼_v d(y,z_v)`;
* `pairs_var_of_isBarycentre` (CAT(0)): `2 𝔼_v d(β,z_v)² ≤ 𝔼_{u,v} d(z_u,z_v)²` (main.tex (2.3));
* `isBarycentre_fixed` (CAT(0)): the barycentre of an orbit family `z (h g) = T h (z g)` of an
  isometric action is fixed by every `T h`.

The first-order condition `∑_v d(β, z_v) cos ∠_β(x, z_v) ≤ 0` is `CAT0.sum_dist_cos_le_zero`
(a prover, `Proofs/CAT0/BaryFV.lean`). The underlying `sqSum` forms are in
`Proofs/Bplus/Bary.lean` and `Proofs/Bplus/BridgeB.lean`.
-/

namespace PaperIII.Bplus

variable {X : Type*} [MetricSpace X] {V : Type*} [Fintype V] [Nonempty V]

theorem exists_isBarycentre (hX : IsHadamard X) (z : V → X) : ∃ β, IsBarycentre z β := by
  obtain ⟨β, hβ⟩ := exists_isMin_sqSum hX z
  exact ⟨β, (isBarycentre_iff z β).2 hβ⟩

theorem isBarycentre_unique (hX : IsCAT0 X) (z : V → X) {a b : X} (ha : IsBarycentre z a)
    (hb : IsBarycentre z b) : a = b :=
  isMin_sqSum_unique hX z ((isBarycentre_iff z a).1 ha) ((isBarycentre_iff z b).1 hb)

theorem variance_of_isBarycentre (hX : IsCAT0 X) (z : V → X) {β : X} (hβ : IsBarycentre z β)
    (y : X) :
    dist y β ^ 2 + avg (fun v => dist β (z v) ^ 2) ≤ avg (fun v => dist y (z v) ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hv := variance_sqSum hX z ((isBarycentre_iff z β).1 hβ) y
  unfold sqSum at hv
  rw [Fourier.avg_eq_sum, Fourier.avg_eq_sum, ← sub_nonneg]
  have e : (∑ v, dist y (z v) ^ 2) / Fintype.card V -
      (dist y β ^ 2 + (∑ v, dist β (z v) ^ 2) / Fintype.card V) =
      ((∑ v, dist y (z v) ^ 2) - ((∑ v, dist β (z v) ^ 2) +
        Fintype.card V * dist y β ^ 2)) / Fintype.card V := by
    field_simp
    ring
  rw [e]
  exact div_nonneg (by linarith) hN.le

theorem dist_le_avg_of_isBarycentre (hX : IsCAT0 X) (z : V → X) {β : X}
    (hβ : IsBarycentre z β) (y : X) : dist y β ≤ avg (fun v => dist y (z v)) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hl := card_mul_dist_le_sum hX z ((isBarycentre_iff z β).1 hβ) y
  rw [Fourier.avg_eq_sum, le_div_iff₀ hN]
  linarith

theorem pairs_var_of_isBarycentre (hX : IsCAT0 X) (z : V → X) {β : X} (hβ : IsBarycentre z β) :
    2 * avg (fun v => dist β (z v) ^ 2) ≤ avg (fun uv : V × V => dist (z uv.1) (z uv.2) ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h := pairs_var hX z ((isBarycentre_iff z β).1 hβ)
  unfold sqSum at h
  rw [Fourier.avg_eq_sum, Fourier.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, le_div_iff₀ (mul_pos hN hN)]
  have e : 2 * ((∑ v, dist β (z v) ^ 2) / Fintype.card V) * (Fintype.card V * Fintype.card V) =
      2 * Fintype.card V * ∑ v, dist β (z v) ^ 2 := by
    field_simp
  rw [e]
  exact h

theorem isBarycentre_fixed (hX : IsCAT0 X) {Q : Type*} [Group Q] [Fintype Q] (T : Q → X → X)
    (hT : ∀ h y y', dist (T h y) (T h y') = dist y y') (z : Q → X)
    (hz : ∀ h g, z (h * g) = T h (z g)) {β : X} (hβ : IsBarycentre z β) (h : Q) : T h β = β :=
  isMin_sqSum_fixed hX T hT z hz ((isBarycentre_iff z β).1 hβ) h

end PaperIII.Bplus
