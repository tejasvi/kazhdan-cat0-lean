import PaperIII.Defs.Groups
import ThmA.Nilpotent
/-!
# §3, Theorem 3.5: lower bounds for the Zassenhaus degree

Only lower bounds on `zDeg` are needed (the statement-faithfulness audit §5): `f − 1 ∈ Mᵏ ⇒ k ≤ zDeg f`, where `M` is the
augmentation ideal of `F_p[F]`. Here:
* `Mᵏ` is a two-sided ideal for `k ≥ 1`; `D'_k = {f : f − 1 ∈ M^{k+1}}` is a normal subgroup;
* `f − 1 ∈ M` for every `f`;
* `f − 1 ∈ Mᵃ`, `h − 1 ∈ Mᵇ` ⇒ `[f,h] − 1 ∈ M^{a+b}` (Mathlib's `⁅f,h⁆` and the paper's `pcomm`),
  the paper's (2.1), first half;
* `f^{pᵃ} − 1 = (f − 1)^{pᵃ} ∈ M^{pᵃ}` (characteristic `p`).
-/

namespace PaperIII.Sec3

open scoped commutatorElement ENNReal

variable (p : ℕ) {F : Type*} [Group F]

local notation "ι" => MonoidAlgebra.of (ZMod p) F

theorem of_sub_one_mem_augIdeal (g : F) : ι g - 1 ∈ augIdeal p F :=
  Submodule.subset_span ⟨g, rfl⟩

theorem augIdeal_mul_mem {m : MonoidAlgebra (ZMod p) F} (hm : m ∈ augIdeal p F)
    (y : MonoidAlgebra (ZMod p) F) : m * y ∈ augIdeal p F := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      have e : (ι g - 1) * ι h = (ι (g * h) - 1) - (ι h - 1) := by
        rw [map_mul]; noncomm_ring
      rw [e]
      exact Submodule.sub_mem _ (of_sub_one_mem_augIdeal p _) (of_sub_one_mem_augIdeal p _)
    | add x y hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

theorem mul_augIdeal_mem (y : MonoidAlgebra (ZMod p) F) {m : MonoidAlgebra (ZMod p) F}
    (hm : m ∈ augIdeal p F) : y * m ∈ augIdeal p F := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      have e : ι h * (ι g - 1) = (ι (h * g) - 1) - (ι h - 1) := by
        rw [map_mul]; noncomm_ring
      rw [e]
      exact Submodule.sub_mem _ (of_sub_one_mem_augIdeal p _) (of_sub_one_mem_augIdeal p _)
    | add x y hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [mul_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- `M^{k+1}` is a right ideal. -/
theorem augPow_mul_mem (k : ℕ) {x : MonoidAlgebra (ZMod p) F} (hx : x ∈ augIdeal p F ^ (k + 1))
    (y : MonoidAlgebra (ZMod p) F) : x * y ∈ augIdeal p F ^ (k + 1) := by
  rw [pow_succ] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [mul_assoc]; exact Submodule.mul_mem_mul ha (augIdeal_mul_mem p hb y)
  · rw [add_mul]; exact Submodule.add_mem _ ha hb

/-- `M^{k+1}` is a left ideal. -/
theorem mul_augPow_mem (k : ℕ) (y : MonoidAlgebra (ZMod p) F) {x : MonoidAlgebra (ZMod p) F}
    (hx : x ∈ augIdeal p F ^ (k + 1)) : y * x ∈ augIdeal p F ^ (k + 1) := by
  rw [pow_succ'] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [← mul_assoc]; exact Submodule.mul_mem_mul (mul_augIdeal_mem p y ha) hb
  · rw [mul_add]; exact Submodule.add_mem _ ha hb

theorem augPow_mul_mem' {k : ℕ} (hk : k ≠ 0) {x : MonoidAlgebra (ZMod p) F}
    (hx : x ∈ augIdeal p F ^ k) (y : MonoidAlgebra (ZMod p) F) : x * y ∈ augIdeal p F ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact augPow_mul_mem p j hx y

theorem mul_augPow_mem' {k : ℕ} (hk : k ≠ 0) (y : MonoidAlgebra (ZMod p) F)
    {x : MonoidAlgebra (ZMod p) F} (hx : x ∈ augIdeal p F ^ k) : y * x ∈ augIdeal p F ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact mul_augPow_mem p j y hx

theorem of_mul_of_inv (g : F) : ι g * ι g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem of_inv_mul_of (g : F) : ι g⁻¹ * ι g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

variable (F) in
/-- `D'_k = {f : f − 1 ∈ M^{k+1}}`, the `(k+1)`-st Zassenhaus subgroup. -/
def zSub (k : ℕ) : Subgroup F where
  carrier := {f | ι f - 1 ∈ augIdeal p F ^ (k + 1)}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, map_one, sub_self]; exact Submodule.zero_mem _
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have e : ι (a * b) - 1 = (ι a - 1) * ι b + (ι b - 1) := by rw [map_mul]; noncomm_ring
    rw [e]; exact Submodule.add_mem _ (augPow_mul_mem p k ha _) hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have e : ι a⁻¹ - 1 = -((ι a - 1) * ι a⁻¹) := by
      rw [sub_mul, of_mul_of_inv]; noncomm_ring
    rw [e]; exact Submodule.neg_mem _ (augPow_mul_mem p k ha _)

theorem mem_zSub {k : ℕ} {f : F} : f ∈ zSub p F k ↔ ι f - 1 ∈ augIdeal p F ^ (k + 1) := Iff.rfl

scoped instance zSub_normal (k : ℕ) : (zSub p F k).Normal where
  conj_mem := by
    intro a ha g
    rw [mem_zSub] at ha ⊢
    have e : ι (g * a * g⁻¹) - 1 = ι g * ((ι a - 1) * ι g⁻¹) := by
      have e2 : ι g * ((ι a - 1) * ι g⁻¹) = ι g * ι a * ι g⁻¹ - ι g * ι g⁻¹ := by noncomm_ring
      rw [e2, of_mul_of_inv, map_mul, map_mul]
    rw [e]; exact mul_augPow_mem p k _ (augPow_mul_mem p k ha _)

/-- The commutator identity behind (2.1) for Mathlib's `⁅f,h⁆ = f h f⁻¹ h⁻¹`. -/
theorem of_commutator_sub_one (f h : F) :
    ι ⁅f, h⁆ - 1 = ((ι f - 1) * (ι h - 1) - (ι h - 1) * (ι f - 1)) * (ι f⁻¹ * ι h⁻¹) := by
  have e1 : (ι f - 1) * (ι h - 1) - (ι h - 1) * (ι f - 1) = ι f * ι h - ι h * ι f := by
    noncomm_ring
  rw [e1, commutatorElement_def, map_mul, map_mul, map_mul]
  have e2 : (ι f * ι h - ι h * ι f) * (ι f⁻¹ * ι h⁻¹) =
      ι f * ι h * ι f⁻¹ * ι h⁻¹ - ι h * (ι f * ι f⁻¹) * ι h⁻¹ := by noncomm_ring
  rw [e2, of_mul_of_inv, mul_one, of_mul_of_inv]

/-- The commutator identity for the paper's `[f,h] = f⁻¹ h⁻¹ f h`. -/
theorem of_pcomm_sub_one (f h : F) :
    ι (pcomm f h) - 1 = (ι f⁻¹ * ι h⁻¹) * ((ι f - 1) * (ι h - 1) - (ι h - 1) * (ι f - 1)) := by
  have e1 : (ι f - 1) * (ι h - 1) - (ι h - 1) * (ι f - 1) = ι f * ι h - ι h * ι f := by
    noncomm_ring
  rw [e1, pcomm, map_mul, map_mul, map_mul]
  have e2 : (ι f⁻¹ * ι h⁻¹) * (ι f * ι h - ι h * ι f) =
      ι f⁻¹ * ι h⁻¹ * ι f * ι h - ι f⁻¹ * (ι h⁻¹ * ι h) * ι f := by noncomm_ring
  rw [e2, of_inv_mul_of, mul_one, of_inv_mul_of]

theorem commDiff_mem {f h : F} {a b : ℕ} (hf : ι f - 1 ∈ augIdeal p F ^ a)
    (hh : ι h - 1 ∈ augIdeal p F ^ b) :
    (ι f - 1) * (ι h - 1) - (ι h - 1) * (ι f - 1) ∈ augIdeal p F ^ (a + b) := by
  have h1 := Submodule.mul_mem_mul hf hh
  have h2 := Submodule.mul_mem_mul hh hf
  rw [← pow_add] at h1 h2
  rw [add_comm b a] at h2
  exact Submodule.sub_mem _ h1 h2

/-- (2.1) for Mathlib's commutator: `D⁅f,h⁆ ≥ D f + D h`, as membership. -/
theorem commutator_mem {f h : F} {a b : ℕ} (hab : a + b ≠ 0) (hf : ι f - 1 ∈ augIdeal p F ^ a)
    (hh : ι h - 1 ∈ augIdeal p F ^ b) : ι ⁅f, h⁆ - 1 ∈ augIdeal p F ^ (a + b) := by
  rw [of_commutator_sub_one]
  exact augPow_mul_mem' p hab (commDiff_mem p hf hh) _

/-- (2.1) for the paper's commutator `pcomm`. -/
theorem pcomm_mem {f h : F} {a b : ℕ} (hab : a + b ≠ 0) (hf : ι f - 1 ∈ augIdeal p F ^ a)
    (hh : ι h - 1 ∈ augIdeal p F ^ b) : ι (pcomm f h) - 1 ∈ augIdeal p F ^ (a + b) := by
  rw [of_pcomm_sub_one]
  exact mul_augPow_mem' p hab _ (commDiff_mem p hf hh)

theorem of_sub_one_mem_augPow_one (g : F) : ι g - 1 ∈ augIdeal p F ^ 1 := by
  rw [pow_one]; exact of_sub_one_mem_augIdeal p g

/-- Iterated (2.1): a left-normed commutator of length `k+1` of elements of degree `≥ e ≥ 1` has
degree `≥ (k+1) e`. -/
theorem leftComm_mem {e : ℕ} (he : e ≠ 0) :
    ∀ {k : ℕ} (t : Fin (k + 1) → F), (∀ i, ι (t i) - 1 ∈ augIdeal p F ^ e) →
      ι (ThmA.leftComm t) - 1 ∈ augIdeal p F ^ ((k + 1) * e)
  | 0, t, ht => by simpa using ht 0
  | k + 1, t, ht => by
    rw [ThmA.leftComm_succ]
    have h1 := leftComm_mem he (Fin.init t) (fun i => ht _)
    have h2 := ht (Fin.last (k + 1))
    have := commutator_mem p (a := (k + 1) * e) (b := e) (by positivity) h1 h2
    rwa [show (k + 1) * e + e = (k + 1 + 1) * e by ring] at this

/-- `f^{pᵃ} − 1 = (f − 1)^{pᵃ} ∈ M^{pᵃ}` in characteristic `p`. -/
theorem pow_prime_pow_mem [Fact p.Prime] (f : F) (a : ℕ) :
    ι (f ^ (p ^ a)) - 1 ∈ augIdeal p F ^ (p ^ a) := by
  have : CharP (MonoidAlgebra (ZMod p) F) p := charP_of_injective_algebraMap' (ZMod p) p
  have h := sub_pow_char_pow_of_commute p a (Commute.one_right (ι f))
  rw [one_pow, ← map_pow] at h
  rw [← h]
  exact Submodule.pow_mem_pow _ (of_sub_one_mem_augIdeal p f) _

/-- Lower bound for `zDeg`. -/
theorem le_zDeg {f : F} {k : ℕ} (h : ι f - 1 ∈ augIdeal p F ^ k) : (k : ℕ∞) ≤ zDeg p f :=
  le_iSup₂_of_le (f := fun (n : ℕ) (_ : ι f - 1 ∈ augIdeal p F ^ n) => (n : ℕ∞)) k h le_rfl

/-- `τ^D ≤ τ^k` when `D ≥ k` and `τ ≤ 1`. -/
theorem epow_le {τ : ℝ≥0∞} (hτ : τ ≤ 1) {e : ℕ∞} {k : ℕ} (h : (k : ℕ∞) ≤ e) :
    epow τ e ≤ τ ^ k := by
  unfold epow
  split_ifs with he
  · exact zero_le
  · have hk : k ≤ e.toNat := by
      lift e to ℕ using he
      simpa using h
    exact pow_le_pow_of_le_one zero_le hτ hk

/-- Membership in `Mᵏ` bounds the GS weight. -/
theorem epow_zDeg_le {τ : ℝ≥0∞} (hτ : τ ≤ 1) {f : F} {k : ℕ}
    (h : ι f - 1 ∈ augIdeal p F ^ k) : epow τ (zDeg p f) ≤ τ ^ k :=
  epow_le hτ (le_zDeg p h)

end PaperIII.Sec3
