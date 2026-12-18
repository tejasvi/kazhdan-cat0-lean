import Mathlib

/-!
# Heisenberg bound (H_EJZ discharge, Part 1)

For a unitary representation `π` of a group `G` on a complex inner product space, elements
`x y : G` with `x ^ p = y ^ p = 1` (`p` prime) whose commutator `c = x⁻¹ y⁻¹ x y` commutes with `x` and `y`,
a `π x`-fixed vector `v` and a `π y`-fixed vector `w` orthogonal to all vectors fixed by both
`π x` and `π y` satisfy `‖⟪v, w⟫‖ ≤ ‖v‖ ‖w‖ / √p` (Ershov–Jaikin-Zapirain, Invent. Math. 179
(2010), Prop. 4.8; elementary averaging proof; see `FORMALIZATION.md` §5).

Proof outline (`X = π x`, `Y = π y`, `C = π c`, `A = ∑_{r : ZMod p} C ^ r`):
* `⟪A v, w⟫ = 0`, because `u = ∑_s Y ^ s (A v)` is fixed by `X` and `Y`;
* `w' = w - p⁻¹ A w` is `Y`-fixed, `A w' = 0`, `‖w'‖ ≤ ‖w‖` and `⟪v, w⟫ = ⟪v, w'⟫`;
* `X ^ t Y ^ s = Y ^ s X ^ t C ^ (t s)` gives `⟪X ^ t w', w'⟫ = 0` for `t ≠ 0` in `ZMod p`;
* hence `‖∑_t X ^ t w'‖ ^ 2 = p ‖w'‖ ^ 2` and `p ⟪v, w'⟫ = ⟪v, ∑_t X ^ t w'⟫`.
Only the orthogonality hypothesis on `w` is used.
-/

namespace PaperIII.P23.EJZ

open scoped InnerProductSpace

section ZModPow

variable {M : Type*} [Monoid M] {p : ℕ}

lemma pow_natCast_val {g : M} (hg : g ^ p = 1) (n : ℕ) : g ^ ((n : ZMod p).val) = g ^ n := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod n hg]

lemma pow_val_add [NeZero p] {g : M} (hg : g ^ p = 1) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hg, pow_add]

lemma pow_val_mul {g : M} (hg : g ^ p = 1) (a b : ZMod p) :
    g ^ (a * b).val = g ^ (a.val * b.val) := by
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ hg]

end ZModPow

section GroupLemmas

variable {G : Type*} [Group G]

lemma conj_pow_y {x y c : G} (hyx : y⁻¹ * x * y = x * c) (hcy : Commute c y) (s : ℕ) :
    (y ^ s)⁻¹ * x * y ^ s = x * c ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc (y ^ (s + 1))⁻¹ * x * y ^ (s + 1) = y⁻¹ * ((y ^ s)⁻¹ * x * y ^ s) * y := by
          simp only [pow_succ, mul_inv_rev, mul_assoc]
      _ = y⁻¹ * x * y * c ^ s := by
          rw [ih]; simp only [mul_assoc, (hcy.pow_left s).eq]
      _ = x * c ^ (s + 1) := by rw [hyx, pow_succ', mul_assoc]

/-- With `y⁻¹ x y = x c` and `c` commuting with `x` and `y`:
`x ^ t * y ^ s = y ^ s * x ^ t * c ^ (t * s)`. -/
lemma pow_mul_pow_eq {x y c : G} (hyx : y⁻¹ * x * y = x * c) (hcx : Commute c x)
    (hcy : Commute c y) (t s : ℕ) : x ^ t * y ^ s = y ^ s * x ^ t * c ^ (t * s) := by
  have h1 : ((y ^ s)⁻¹ * x * y ^ s) ^ t = (y ^ s)⁻¹ * x ^ t * y ^ s := by
    have h := conj_pow (i := t) (a := (y ^ s)⁻¹) (b := x)
    rwa [inv_inv] at h
  have h2 : (y ^ s)⁻¹ * x ^ t * y ^ s = x ^ t * c ^ (t * s) := by
    rw [← h1, conj_pow_y hyx hcy s, (hcx.symm.pow_right s).mul_pow, ← pow_mul, mul_comm s t]
  calc x ^ t * y ^ s = y ^ s * ((y ^ s)⁻¹ * x ^ t * y ^ s) := by
        simp only [mul_assoc, mul_inv_cancel_left]
    _ = y ^ s * x ^ t * c ^ (t * s) := by rw [h2, mul_assoc]

end GroupLemmas

section Avg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma mul_app (g h : V ≃ₗᵢ[ℂ] V) (u : V) : (g * h) u = g (h u) := rfl

lemma pow_apply_of_fixed {g : V ≃ₗᵢ[ℂ] V} {u : V} (h : g u = u) (n : ℕ) : (g ^ n) u = u := by
  induction n with
  | zero => rw [pow_zero, LinearIsometryEquiv.coe_one, id_eq]
  | succ n ih => rw [pow_succ, mul_app, h, ih]

variable {p : ℕ} [NeZero p]

/-- Unnormalized average `∑_{r : ZMod p} g ^ r u`. -/
noncomputable def uavg (p : ℕ) [NeZero p] (g : V ≃ₗᵢ[ℂ] V) (u : V) : V :=
  ∑ r : ZMod p, (g ^ r.val) u

lemma uavg_def (g : V ≃ₗᵢ[ℂ] V) (u : V) : uavg p g u = ∑ r : ZMod p, (g ^ r.val) u := rfl

lemma uavg_sub (g : V ≃ₗᵢ[ℂ] V) (a b : V) : uavg p g (a - b) = uavg p g a - uavg p g b := by
  simp only [uavg_def, map_sub, Finset.sum_sub_distrib]

lemma uavg_smul (g : V ≃ₗᵢ[ℂ] V) (k : ℂ) (a : V) : uavg p g (k • a) = k • uavg p g a := by
  simp only [uavg_def, LinearIsometryEquiv.map_smul, Finset.smul_sum]

lemma uavg_pow_apply {g : V ≃ₗᵢ[ℂ] V} (hg : g ^ p = 1) (k : ℕ) (u : V) :
    (g ^ k) (uavg p g u) = uavg p g u := by
  rw [uavg_def, map_sum]
  have h : ∀ r : ZMod p, (g ^ k) ((g ^ r.val) u) = (g ^ ((k : ZMod p) + r).val) u := by
    intro r
    rw [pow_val_add hg, pow_natCast_val hg, mul_app]
  rw [Finset.sum_congr rfl (fun r _ => h r)]
  exact (AddGroup.addLeft_bijective (k : ZMod p)).sum_comp (fun r : ZMod p => (g ^ r.val) u)

lemma uavg_fixed {g : V ≃ₗᵢ[ℂ] V} {u : V} (h : g u = u) : uavg p g u = (p : ℂ) • u := by
  rw [uavg_def]
  simp_rw [pow_apply_of_fixed h]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]

lemma uavg_avg {g : V ≃ₗᵢ[ℂ] V} (hg : g ^ p = 1) (u : V) :
    uavg p g (uavg p g u) = (p : ℂ) • uavg p g u := by
  rw [uavg_def g (uavg p g u)]
  simp_rw [uavg_pow_apply hg]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]

lemma uavg_inner {g : V ≃ₗᵢ[ℂ] V} (hg : g ^ p = 1) (u w : V) :
    ⟪uavg p g u, w⟫_ℂ = ⟪u, uavg p g w⟫_ℂ := by
  rw [uavg_def, uavg_def, sum_inner, inner_sum]
  have h : ∀ r : ZMod p, ⟪(g ^ r.val) u, w⟫_ℂ = ⟪u, (g ^ (-r).val) w⟫_ℂ := by
    intro r
    have hw : (g ^ r.val) ((g ^ (-r).val) w) = w := by
      rw [← mul_app, ← pow_val_add hg, add_neg_cancel, ZMod.val_zero, pow_zero,
        LinearIsometryEquiv.coe_one, id_eq]
    calc ⟪(g ^ r.val) u, w⟫_ℂ = ⟪(g ^ r.val) u, (g ^ r.val) ((g ^ (-r).val) w)⟫_ℂ := by
          rw [hw]
      _ = ⟪u, (g ^ (-r).val) w⟫_ℂ := LinearIsometryEquiv.inner_map_map _ _ _
  rw [Finset.sum_congr rfl (fun r _ => h r)]
  exact neg_bijective.sum_comp (fun r : ZMod p => ⟪u, (g ^ r.val) w⟫_ℂ)

lemma uavg_comm {g h : V ≃ₗᵢ[ℂ] V} (hgh : Commute g h) (u : V) :
    h (uavg p g u) = uavg p g (h u) := by
  rw [uavg_def, uavg_def, map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  show (h * g ^ r.val) u = (g ^ r.val * h) u
  rw [(hgh.pow_left r.val).eq]

end Avg

/-- Core form of the Heisenberg bound, for two unitaries `X`, `Y`. -/
theorem heis_core {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {p : ℕ} (hp : p.Prime) (X Y : V ≃ₗᵢ[ℂ] V) (hX : X ^ p = 1) (hY : Y ^ p = 1)
    (hcx : Commute (X⁻¹ * Y⁻¹ * X * Y) X) (hcy : Commute (X⁻¹ * Y⁻¹ * X * Y) Y)
    {v w : V} (hv : X v = v) (hw : Y w = w)
    (hw' : ∀ u, X u = u → Y u = u → ⟪u, w⟫_ℂ = 0) :
    ‖⟪v, w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ / Real.sqrt p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨c, hc_def⟩ : ∃ c, c = X⁻¹ * Y⁻¹ * X * Y := ⟨_, rfl⟩
  rw [← hc_def] at hcx hcy
  have hyx : Y⁻¹ * X * Y = X * c := by
    rw [hc_def]; simp only [mul_assoc, mul_inv_cancel_left]
  have comm : ∀ t s : ℕ, X ^ t * Y ^ s = Y ^ s * X ^ t * c ^ (t * s) :=
    pow_mul_pow_eq hyx hcx hcy
  have comm1 : ∀ s : ℕ, X * Y ^ s = Y ^ s * X * c ^ s := by
    intro s
    have h := comm 1 s
    rwa [pow_one, one_mul] at h
  have hc : c ^ p = 1 := by
    have h := comm p 1
    rw [hX] at h
    simp only [pow_one, one_mul, mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one Y).symm)
  -- Step (a): `⟪A v, w⟫ = 0`.
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = uavg p c v := ⟨_, rfl⟩
  have hXv1 : X v₁ = v₁ := by rw [hv₁, uavg_comm hcx, hv]
  have hcv1 : ∀ n : ℕ, (c ^ n) v₁ = v₁ := fun n => by rw [hv₁]; exact uavg_pow_apply hc n v
  obtain ⟨u, hu⟩ : ∃ u, u = uavg p Y v₁ := ⟨_, rfl⟩
  have hYu : Y u = u := by
    have h := uavg_pow_apply hY 1 v₁
    rw [pow_one] at h
    rw [hu]; exact h
  have hXu : X u = u := by
    rw [hu, uavg_def, map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    calc X ((Y ^ s.val) v₁) = (X * Y ^ s.val) v₁ := rfl
      _ = (Y ^ s.val * X * c ^ s.val) v₁ := by rw [comm1]
      _ = (Y ^ s.val) (X ((c ^ s.val) v₁)) := rfl
      _ = (Y ^ s.val) v₁ := by rw [hcv1, hXv1]
  have hv1w : ⟪v₁, w⟫_ℂ = 0 := by
    have h0 : ⟪u, w⟫_ℂ = 0 := hw' u hXu hYu
    have h1 : ⟪u, w⟫_ℂ = (p : ℂ) * ⟪v₁, w⟫_ℂ := by
      rw [hu, uavg_inner hY, uavg_fixed hw, inner_smul_right]
    rw [h1] at h0
    exact (mul_eq_zero.1 h0).resolve_left hp0
  -- Step (b): `w' = w - p⁻¹ A w`.
  have hvAw : ⟪v, uavg p c w⟫_ℂ = 0 := by
    rw [← uavg_inner hc, ← hv₁]; exact hv1w
  obtain ⟨w', hw'def⟩ : ∃ w', w' = w - (p : ℂ)⁻¹ • uavg p c w := ⟨_, rfl⟩
  have hvw : ⟪v, w⟫_ℂ = ⟪v, w'⟫_ℂ := by
    rw [hw'def, inner_sub_right, inner_smul_right, hvAw, mul_zero, sub_zero]
  have hYAw : Y (uavg p c w) = uavg p c w := by rw [uavg_comm hcy, hw]
  have hYw' : Y w' = w' := by
    rw [hw'def, LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_smul, hYAw, hw]
  have hAw' : uavg p c w' = 0 := by
    rw [hw'def, uavg_sub, uavg_smul, uavg_avg hc, smul_smul, inv_mul_cancel₀ hp0, one_smul,
      sub_self]
  have hw'le : ‖w'‖ ≤ ‖w‖ := by
    have horth : ⟪(p : ℂ)⁻¹ • uavg p c w, w'⟫_ℂ = 0 := by
      rw [inner_smul_left, uavg_inner hc, hAw', inner_zero_right, mul_zero]
    have hsum : (p : ℂ)⁻¹ • uavg p c w + w' = w := by rw [hw'def]; abel
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth
    rw [hsum] at h
    nlinarith [norm_nonneg w, norm_nonneg w', norm_nonneg ((p : ℂ)⁻¹ • uavg p c w)]
  -- Step (c): `⟪X ^ t w', w'⟫ = 0` for `t ≠ 0`.
  have hYw'n : ∀ n : ℕ, (Y ^ n) w' = w' := pow_apply_of_fixed hYw'
  have hstep : ∀ t : ZMod p, t ≠ 0 → ⟪(X ^ t.val) w', w'⟫_ℂ = 0 := by
    intro t ht
    have hs : ∀ s : ZMod p,
        ⟪(X ^ t.val) w', w'⟫_ℂ = ⟪(X ^ t.val) ((c ^ (t * s).val) w'), w'⟫_ℂ := by
      intro s
      calc ⟪(X ^ t.val) w', w'⟫_ℂ
          = ⟪(X ^ t.val) ((Y ^ s.val) w'), (Y ^ s.val) w'⟫_ℂ := by rw [hYw'n]
        _ = ⟪(X ^ t.val * Y ^ s.val) w', (Y ^ s.val) w'⟫_ℂ := rfl
        _ = ⟪(Y ^ s.val * X ^ t.val * c ^ (t * s).val) w', (Y ^ s.val) w'⟫_ℂ := by
            rw [comm, pow_val_mul hc]
        _ = ⟪(Y ^ s.val) ((X ^ t.val) ((c ^ (t * s).val) w')), (Y ^ s.val) w'⟫_ℂ := rfl
        _ = ⟪(X ^ t.val) ((c ^ (t * s).val) w'), w'⟫_ℂ :=
            LinearIsometryEquiv.inner_map_map _ _ _
    have hre : ∑ s : ZMod p, (c ^ (t * s).val) w' = uavg p c w' :=
      (mulLeft_bijective₀ t ht).sum_comp (fun s : ZMod p => (c ^ s.val) w')
    have hsum : (p : ℂ) * ⟪(X ^ t.val) w', w'⟫_ℂ = 0 := by
      calc (p : ℂ) * ⟪(X ^ t.val) w', w'⟫_ℂ = ∑ s : ZMod p, ⟪(X ^ t.val) w', w'⟫_ℂ := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        _ = ∑ s : ZMod p, ⟪(X ^ t.val) ((c ^ (t * s).val) w'), w'⟫_ℂ :=
            Finset.sum_congr rfl (fun s _ => hs s)
        _ = ⟪(X ^ t.val) (∑ s : ZMod p, (c ^ (t * s).val) w'), w'⟫_ℂ := by
            rw [map_sum, sum_inner]
        _ = 0 := by rw [hre, hAw', map_zero, inner_zero_left]
    exact (mul_eq_zero.1 hsum).resolve_left hp0
  -- Step (d): the `X ^ t w'` are pairwise orthogonal.
  have horth : ∀ a b : ZMod p, a ≠ b → ⟪(X ^ a.val) w', (X ^ b.val) w'⟫_ℂ = 0 := by
    intro a b hab
    have e : b + (a - b) = a := by ring
    have hXa : X ^ a.val = X ^ b.val * X ^ (a - b).val := by
      rw [← pow_val_add hX, e]
    rw [hXa, mul_app, LinearIsometryEquiv.inner_map_map]
    exact hstep _ (sub_ne_zero.2 hab)
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ t : ZMod p, (X ^ t.val) w' := ⟨_, rfl⟩
  have hSS : ⟪S, S⟫_ℂ = (p : ℂ) * ⟪w', w'⟫_ℂ := by
    rw [hSdef, sum_inner]
    have h1 : ∀ a : ZMod p,
        ⟪(X ^ a.val) w', ∑ t : ZMod p, (X ^ t.val) w'⟫_ℂ = ⟪w', w'⟫_ℂ := by
      intro a
      rw [inner_sum, Finset.sum_eq_single a (fun b _ hba => horth a b (Ne.symm hba))
        (fun h => absurd (Finset.mem_univ a) h), LinearIsometryEquiv.inner_map_map]
    rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  have hS2 : ‖S‖ ^ 2 = (p : ℝ) * ‖w'‖ ^ 2 := by
    have h := hSS
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    apply Complex.ofReal_injective
    push_cast
    exact h
  -- Step (e): `p ⟪v, w'⟫ = ⟪v, S⟫`.
  have hvS : ⟪v, S⟫_ℂ = (p : ℂ) * ⟪v, w'⟫_ℂ := by
    rw [hSdef, inner_sum]
    have h1 : ∀ t : ZMod p, ⟪v, (X ^ t.val) w'⟫_ℂ = ⟪v, w'⟫_ℂ := by
      intro t
      calc ⟪v, (X ^ t.val) w'⟫_ℂ = ⟪(X ^ t.val) v, (X ^ t.val) w'⟫_ℂ := by
            rw [pow_apply_of_fixed hv]
        _ = ⟪v, w'⟫_ℂ := LinearIsometryEquiv.inner_map_map _ _ _
    rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  -- Step (f): conclusion.
  have hr : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  have hrr : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hSn : ‖S‖ = Real.sqrt p * ‖w'‖ := by
    rw [← Real.sqrt_sq (norm_nonneg S), hS2, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have h1 : (p : ℝ) * ‖⟪v, w'⟫_ℂ‖ ≤ ‖v‖ * ‖S‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) v S
    rwa [hvS, norm_mul, Complex.norm_natCast] at h
  rw [hvw, le_div_iff₀ hr]
  refine le_of_mul_le_mul_left ?_ hr
  calc Real.sqrt p * (‖⟪v, w'⟫_ℂ‖ * Real.sqrt p) = (p : ℝ) * ‖⟪v, w'⟫_ℂ‖ := by
        linear_combination ‖⟪v, w'⟫_ℂ‖ * hrr
    _ ≤ ‖v‖ * ‖S‖ := h1
    _ = Real.sqrt p * (‖v‖ * ‖w'‖) := by rw [hSn]; ring
    _ ≤ Real.sqrt p * (‖v‖ * ‖w‖) := by gcongr

/-- **Heisenberg bound** (EJZ10 Prop. 4.8 with `ε = 1/√p`). -/
theorem heis_bound {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (π : G →* (V ≃ₗᵢ[ℂ] V)) {p : ℕ} (hp : p.Prime)
    {x y : G} (hx : x ^ p = 1) (hy : y ^ p = 1)
    (hcx : Commute (x⁻¹ * y⁻¹ * x * y) x) (hcy : Commute (x⁻¹ * y⁻¹ * x * y) y)
    {v w : V} (hv : π x v = v) (hw : π y w = w)
    (hv' : ∀ u, π x u = u → π y u = u → ⟪u, v⟫_ℂ = 0)
    (hw' : ∀ u, π x u = u → π y u = u → ⟪u, w⟫_ℂ = 0) :
    ‖⟪v, w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ / Real.sqrt p := by
  -- `hv'` belongs to the interface but is not needed: only the orthogonality `hw'` is used.
  have _hv' := hv'
  have hcx' := hcx.map π
  have hcy' := hcy.map π
  simp only [map_mul, map_inv] at hcx' hcy'
  exact heis_core hp (π x) (π y) (by rw [← map_pow, hx, map_one])
    (by rw [← map_pow, hy, map_one]) hcx' hcy' hv hw hw'

end PaperIII.P23.EJZ
