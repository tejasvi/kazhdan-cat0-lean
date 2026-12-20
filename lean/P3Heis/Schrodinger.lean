import P3Heis.Coords
import Mathlib.RepresentationTheory.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
/-!
# The Schrödinger representation of `H₃(ℤ)` over a field with a primitive additive character

Let `K` be an `F`-algebra which is a field, `ℓ ≥ 1` with `ℓ ≠ 0` in `K`, and `ψ : ℤ/ℓ → Kˣ` a
primitive additive character (`ψ(1) = ω` a primitive `ℓ`-th root of unity). The group `H₃(ℤ)` acts
on `W = K^{ℤ/ℓ}` by
`(ρ(g) v)(i) = ψ(c + a(i − b)) v(i − b)` for `g` with coordinates `(a, b, c)`
(`schrK`; a homomorphism by the group law `(a,b,c)(a',b',c') = (a+a', b+b', c+c'+ab')`). So `x` acts
diagonally by `ψ(i)`, `y` by the shift `e_i ↦ e_{i+1}`, and the commutator `z = x y x⁻¹ y⁻¹` by the
scalar `ω`.

`rho_simple`: if `ω` generates `K` as an `F`-algebra, then `W` is a simple `F[H₃(ℤ)]`-module (the
paper's proof, `main.tex` l.1243, uses that the centre of `H₃(ℤ/ℓ)` acts nontrivially on some simple
module, of dimension `≥ ℓ`). A nonzero submodule `U` is stable under `z`, i.e. under multiplication by `ω`, hence is a
`K`-subspace; the averages `Σ_a ψ(−a j) x^a u = ℓ u(j) e_j` (orthogonality of the characters
`a ↦ ψ(a t)`) put a coordinate vector `e_j` in `U`; the powers of `y` move it to every `e_i`.
`finrank_asModule`: `dim_F W = [K : F] · ℓ`.
-/

namespace P3Heis

open Coords

namespace Schr

section Operators

variable {K : Type} [Field K] {ℓ : ℕ} (ψ : AddChar (ZMod ℓ) K)

/-- The operator of the element with coordinates `(a, b, c)`:
`(v ↦ (i ↦ ψ(c + a(i − b)) v(i − b)))`. -/
def schrK (a b c : ZMod ℓ) : (ZMod ℓ → K) →ₗ[K] (ZMod ℓ → K) where
  toFun v i := ψ (c + a * (i - b)) * v (i - b)
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' t v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem schrK_apply (a b c : ZMod ℓ) (v : ZMod ℓ → K) (i : ZMod ℓ) :
    schrK ψ a b c v i = ψ (c + a * (i - b)) * v (i - b) := rfl

theorem schrK_comp (a b c a' b' c' : ZMod ℓ) (v : ZMod ℓ → K) :
    schrK ψ a b c (schrK ψ a' b' c' v) = schrK ψ (a + a') (b + b') (c + c' + a * b') v := by
  funext i
  simp only [schrK_apply]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  · ring
  · ring

theorem schrK_zero (v : ZMod ℓ → K) : schrK ψ 0 0 0 v = v := by
  funext i
  simp [schrK_apply]

end Operators

section Rep

variable (F : Type) [Field F] {K : Type} [Field K] [Algebra F K] {ℓ : ℕ}
  (ψ : AddChar (ZMod ℓ) K)

/-- The Schrödinger representation of `H₃(ℤ)` on `K^{ℤ/ℓ}`, as an `F`-linear representation. -/
def rho : Representation F heis (ZMod ℓ → K) where
  toFun g := (schrK ψ (ca g) (cb g) (cc g)).restrictScalars F
  map_one' := by
    apply LinearMap.ext
    intro v
    show schrK ψ (ca 1) (cb 1) (cc 1) v = v
    rw [ca_one, cb_one, cc_one, Int.cast_zero]
    exact schrK_zero ψ v
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    show schrK ψ (ca (g * h)) (cb (g * h)) (cc (g * h)) v =
      schrK ψ (ca g) (cb g) (cc g) (schrK ψ (ca h) (cb h) (cc h) v)
    have e1 : ((ca (g * h) : ℤ) : ZMod ℓ) = ca g + ca h := by rw [ca_mul]; push_cast; ring
    have e2 : ((cb (g * h) : ℤ) : ZMod ℓ) = cb g + cb h := by rw [cb_mul]; push_cast; ring
    have e3 : ((cc (g * h) : ℤ) : ZMod ℓ) = cc g + cc h + ca g * cb h := by
      rw [cc_mul]; push_cast; ring
    rw [e1, e2, e3, schrK_comp]

theorem rho_apply (g : heis) (v : ZMod ℓ → K) (i : ZMod ℓ) :
    rho F ψ g v i = ψ (cc g + ca g * (i - cb g)) * v (i - cb g) := rfl

/-- The commutator `z = x y x⁻¹ y⁻¹`, with coordinates `(0, 0, 1)`. -/
def hz : heis := hx * hy * hx⁻¹ * hy⁻¹

theorem ca_hz : ca hz = 0 := by
  simp [hz, ca_mul, ca_inv, ca_hx, ca_hy]

theorem cb_hz : cb hz = 0 := by
  simp [hz, cb_mul, cb_inv, cb_hx, cb_hy]

theorem cc_hz : cc hz = 1 := by
  simp [hz, ca_mul, cc_mul, ca_inv, cb_inv, cc_inv, ca_hx, cb_hx, cc_hx, ca_hy, cb_hy, cc_hy]

theorem rho_hz (v : ZMod ℓ → K) : rho F ψ hz v = ψ 1 • v := by
  funext i
  rw [rho_apply, ca_hz, cb_hz, cc_hz]
  simp

theorem coords_hx_pow (n : ℕ) : ca (hx ^ n) = n ∧ cb (hx ^ n) = 0 ∧ cc (hx ^ n) = 0 := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> simp [ca_one, cb_one, cc_one]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ, ca_mul, cb_mul, cc_mul, h1, h2, h3, ca_hx, cb_hx, cc_hx]
    exact ⟨by omega, by omega, by omega⟩

theorem coords_hy_pow (n : ℕ) : ca (hy ^ n) = 0 ∧ cb (hy ^ n) = n ∧ cc (hy ^ n) = 0 := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> simp [ca_one, cb_one, cc_one]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ, ca_mul, cb_mul, cc_mul, h1, h2, h3, ca_hy, cb_hy, cc_hy]
    exact ⟨by omega, by omega, by omega⟩

theorem rho_hx_pow (n : ℕ) (v : ZMod ℓ → K) (i : ZMod ℓ) :
    rho F ψ (hx ^ n) v i = ψ (n * i) * v i := by
  obtain ⟨h1, h2, h3⟩ := coords_hx_pow n
  rw [rho_apply, h1, h2, h3]
  simp

theorem rho_hy_pow (n : ℕ) (v : ZMod ℓ → K) (i : ZMod ℓ) :
    rho F ψ (hy ^ n) v i = v (i - n) := by
  obtain ⟨h1, h2, h3⟩ := coords_hy_pow n
  rw [rho_apply, h1, h2, h3]
  simp

end Rep

section Simple

variable {F : Type} [Field F] {K : Type} [Field K] [Algebra F K] {ℓ : ℕ}
  {ψ : AddChar (ZMod ℓ) K}

/-- Membership in a submodule `N` of `(rho F ψ).asModule`, for vectors of `K^{ℤ/ℓ}`. -/
def InN (N : Submodule (MonoidAlgebra F heis) (rho F ψ).asModule) (v : ZMod ℓ → K) : Prop :=
  (rho F ψ).asModuleEquiv.symm v ∈ N

variable {N : Submodule (MonoidAlgebra F heis) (rho F ψ).asModule}

theorem InN.act {v : ZMod ℓ → K} (hv : InN N v) (g : heis) : InN N (rho F ψ g v) := by
  unfold InN at *
  rw [Representation.asModuleEquiv_symm_map_rho]
  exact N.smul_mem _ hv

theorem InN.smulF {v : ZMod ℓ → K} (hv : InN N v) (c : F) : InN N (c • v) := by
  unfold InN at *
  rw [Representation.asModuleEquiv_symm_map_smul]
  exact N.smul_mem _ hv

theorem InN.add {v w : ZMod ℓ → K} (hv : InN N v) (hw : InN N w) : InN N (v + w) := by
  unfold InN at *
  rw [map_add]
  exact N.add_mem hv hw

theorem InN.sum {ι : Type} (s : Finset ι) {v : ι → ZMod ℓ → K} (hv : ∀ i ∈ s, InN N (v i)) :
    InN N (∑ i ∈ s, v i) := by
  unfold InN at *
  rw [map_sum]
  exact N.sum_mem hv

theorem InN.smulK (hgen : Algebra.adjoin F {ψ 1} = ⊤) {v : ZMod ℓ → K} (hv : InN N v) (k : K) :
    InN N (k • v) := by
  let S : Subalgebra F K :=
    { carrier := {k | ∀ v, InN N v → InN N (k • v)}
      mul_mem' := fun {a b} ha hb v hv => by
        rw [mul_smul]
        exact ha _ (hb v hv)
      add_mem' := fun {a b} ha hb v hv => by
        rw [add_smul]
        exact (ha v hv).add (hb v hv)
      algebraMap_mem' := fun c v hv => by
        rw [algebraMap_smul]
        exact hv.smulF c }
  have hω : ψ 1 ∈ S := fun v hv => by
    rw [← rho_hz F ψ v]
    exact hv.act hz
  have hS : S = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hgen]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hω)
  have hk : k ∈ S := by
    rw [hS]
    exact Algebra.mem_top
  exact hk v hv

/-- **A coordinate vector in every nonzero submodule.** -/
theorem InN.single [NeZero ℓ] (hψ : ψ.IsPrimitive) (hgen : Algebra.adjoin F {ψ 1} = ⊤) (hℓ : (ℓ : K) ≠ 0)
    {u : ZMod ℓ → K} (hu : InN N u) {j : ZMod ℓ} (hj : u j ≠ 0) : InN N (Pi.single j 1) := by
  classical
  let v : ZMod ℓ → K := ∑ a : ZMod ℓ, ψ (-(a * j)) • rho F ψ (hx ^ a.val) u
  have hv : InN N v :=
    InN.sum _ fun a _ => (hu.act _).smulK hgen _
  have hvi : ∀ i, v i = if i = j then (ℓ : K) * u j else 0 := by
    intro i
    have h1 : ∀ a : ZMod ℓ, ψ (-(a * j)) * (ψ ((a.val : ZMod ℓ) * i) * u i) = ψ (a * (i - j)) * u i := by
      intro a
      rw [ZMod.natCast_zmod_val, ← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rho_hx_pow, h1]
    rw [← Finset.sum_mul, AddChar.sum_mulShift (i - j) hψ, ZMod.card]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [sub_ne_zero.mpr hij, hij]
  have hc : (ℓ : K) * u j ≠ 0 := mul_ne_zero hℓ hj
  have heq : (Pi.single j 1 : ZMod ℓ → K) = ((ℓ : K) * u j)⁻¹ • v := by
    funext i
    rw [Pi.smul_apply, hvi, smul_eq_mul, Pi.single_apply]
    split_ifs
    · exact (inv_mul_cancel₀ hc).symm
    · rw [mul_zero]
  rw [heq]
  exact hv.smulK hgen _

/-- **Every nonzero submodule contains all vectors.** -/
theorem InN.all [NeZero ℓ] (hψ : ψ.IsPrimitive) (hgen : Algebra.adjoin F {ψ 1} = ⊤) (hℓ : (ℓ : K) ≠ 0)
    {u : ZMod ℓ → K} (hu : InN N u) (hu0 : u ≠ 0) (w : ZMod ℓ → K) : InN N w := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu0 (funext hcon)
  have hsj := hu.single hψ hgen hℓ hj
  have hsi : ∀ i, InN N (Pi.single i (1 : K)) := by
    intro i
    have e : (Pi.single i (1 : K) : ZMod ℓ → K) = rho F ψ (hy ^ (i - j).val) (Pi.single j 1) := by
      funext k
      rw [rho_hy_pow, ZMod.natCast_zmod_val, Pi.single_apply, Pi.single_apply]
      have hiff : k - (i - j) = j ↔ k = i :=
        ⟨fun h => by linear_combination h, fun h => by rw [h]; ring⟩
      simp only [hiff]
    rw [e]
    exact hsj.act _
  have hw : w = ∑ i, w i • (Pi.single i (1 : K) : ZMod ℓ → K) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  exact InN.sum _ fun i _ => (hsi i).smulK hgen _

variable (F ψ) in
/-- **The Schrödinger representation is a simple `F[H₃(ℤ)]`-module** when `ψ` is primitive and
`ψ(1)` generates `K` over `F`. -/
theorem rho_simple [NeZero ℓ] (hψ : ψ.IsPrimitive) (hgen : Algebra.adjoin F {ψ 1} = ⊤) (hℓ : (ℓ : K) ≠ 0) :
    IsSimpleModule (MonoidAlgebra F heis) (rho F ψ).asModule := by
  have : Nontrivial (rho F ψ).asModule := (rho F ψ).asModuleEquiv.toEquiv.nontrivial
  refine (isSimpleModule_iff _ _).mpr ⟨fun N => or_iff_not_imp_left.mpr fun hN => ?_⟩
  obtain ⟨m, hm, hm0⟩ := N.ne_bot_iff.mp hN
  have hu : InN N ((rho F ψ).asModuleEquiv m) := by
    unfold InN
    rwa [LinearEquiv.symm_apply_apply]
  have hu0 : (rho F ψ).asModuleEquiv m ≠ 0 := by
    rwa [ne_eq, LinearEquiv.map_eq_zero_iff]
  refine eq_top_iff.mpr fun m' _ => ?_
  have h := hu.all hψ hgen hℓ hu0 ((rho F ψ).asModuleEquiv m')
  unfold InN at h
  rwa [LinearEquiv.symm_apply_apply] at h

variable (F ψ) in
/-- `dim_F W = [K : F] · ℓ`. -/
theorem finrank_asModule [NeZero ℓ] [FiniteDimensional F K] :
    Module.finrank F (rho F ψ).asModule = Module.finrank F K * ℓ := by
  rw [(rho F ψ).asModuleEquiv.finrank_eq, ← Module.finrank_mul_finrank F K (ZMod ℓ → K),
    Module.finrank_fintype_fun_eq_card, ZMod.card]

end Simple

end Schr

end P3Heis
