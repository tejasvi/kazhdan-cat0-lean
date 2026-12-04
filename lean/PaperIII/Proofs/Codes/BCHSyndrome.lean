import PaperIII.Proofs.Codes.BCHHankel
import PaperIII.Proofs.Codes.BCHCosets
/-!
# The syndrome map of a BCH code (Proposition 6.10(a))

`n = 2^r − 1`, `S_m(c) = ∑_i c_i α^{im}` (`syn`), `σ(c) = (S_1, S_3, …, S_{2t−1})` (`sigma`).
For binary `c`, `S_{2m} = S_m²`, so `BCH = ker σ` (`bchCode_eq_ker`), and the redundancy is
`rt` iff `σ` is onto (`redundancy_iff`). Onto-ness is equivalent to the coset condition:
* `cosets_of_surj` (by counting): a short coset gives `α^{2^d} = α` with `0 < d < r`; equal cosets
  give `1 = 0^{2^e}`;
* `surj_of_cosets`: a functional vanishing on the image is `∑_l tr(a_l ·)` (trace duality), and
  expanding the trace gives `∑_{(l,e)} a_l^{2^e} γ_{l,e}^i = 0` for `i < n` with the `rt`
  distinct nodes `γ_{l,e} = α^{(2l+1)2^e}`; Vandermonde forces `a = 0`.
-/

namespace PaperIII

open scoped BigOperators
open Finset Module

namespace BCH

/-! ### `ZMod 2 → K`, `x ↦ x.val` -/

section Val

variable {K : Type*} [Field K] [CharP K 2]

lemma val_cast_zero : (((0 : ZMod 2).val : ℕ) : K) = 0 := by simp

lemma val_cast_one : (((1 : ZMod 2).val : ℕ) : K) = 1 := by rw [ZMod.val_one]; simp

lemma val_cast_add (x y : ZMod 2) :
    (((x + y).val : ℕ) : K) = ((x.val : ℕ) : K) + ((y.val : ℕ) : K) := by
  rcases QCube.zmod2_cases x with rfl | rfl <;> rcases QCube.zmod2_cases y with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, val_cast_zero, val_cast_one, CharTwo.add_self_eq_zero]

lemma val_cast_sq (x : ZMod 2) : (((x.val : ℕ) : K)) ^ 2 = ((x.val : ℕ) : K) := by
  rcases QCube.zmod2_cases x with rfl | rfl
  · simp
  · rw [val_cast_one, one_pow]

lemma val_cast_mul [Algebra (ZMod 2) K] (a x : ZMod 2) :
    (((a * x).val : ℕ) : K) = algebraMap (ZMod 2) K a * ((x.val : ℕ) : K) := by
  rcases QCube.zmod2_cases a with rfl | rfl
  · simp
  · simp

end Val

/-! ### Syndromes -/

section Syn

variable {K : Type*} [Field K] (r : ℕ) (α : K)

/-- `S_m(c) = ∑_i c_i α^{im}` (the expression in `bchSet`). -/
def syn (m : ℕ) (c : Fin (2 ^ r - 1) → ZMod 2) : K :=
  ∑ i, (((c i).val : ℕ) : K) * α ^ ((i : ℕ) * m)

variable [CharP K 2]

lemma syn_two_mul (m : ℕ) (c : Fin (2 ^ r - 1) → ZMod 2) :
    syn r α (2 * m) c = syn r α m c ^ 2 := by
  unfold syn
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, val_cast_sq, ← pow_mul]
  congr 2
  ring

lemma syn_two_pow_mul (d m : ℕ) (c : Fin (2 ^ r - 1) → ZMod 2) :
    syn r α (2 ^ d * m) c = syn r α m c ^ 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_comm (2 ^ d) 2, mul_assoc, syn_two_mul, ih, ← pow_mul, mul_comm]

lemma syn_congr {m m' : ℕ} (h : α ^ m = α ^ m') (c : Fin (2 ^ r - 1) → ZMod 2) :
    syn r α m c = syn r α m' c := by
  unfold syn
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (i : ℕ) m, mul_comm (i : ℕ) m', pow_mul, pow_mul, h]

lemma syn_add (m : ℕ) (c c' : Fin (2 ^ r - 1) → ZMod 2) :
    syn r α m (c + c') = syn r α m c + syn r α m c' := by
  unfold syn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, val_cast_add, add_mul]

lemma syn_single (m : ℕ) (i : Fin (2 ^ r - 1)) :
    syn r α m (Pi.single i 1) = α ^ ((i : ℕ) * m) := by
  unfold syn
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, val_cast_one, one_mul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, val_cast_zero, zero_mul]
  · simp

variable (t : ℕ) [Algebra (ZMod 2) K]

/-- The odd-syndrome map `σ(c) = (S_{2l+1}(c))_{l < t}`. -/
def sigma : (Fin (2 ^ r - 1) → ZMod 2) →ₗ[ZMod 2] (Fin t → K) where
  toFun c := fun l => syn r α (2 * (l : ℕ) + 1) c
  map_add' c c' := by
    funext l
    simp only [Pi.add_apply, syn_add]
  map_smul' a c := by
    funext l
    simp only [syn, Pi.smul_apply, smul_eq_mul, val_cast_mul, RingHom.id_apply,
      Algebra.smul_def, Finset.mul_sum, mul_assoc]

lemma sigma_apply (c : Fin (2 ^ r - 1) → ZMod 2) (l : Fin t) :
    sigma r α t c l = syn r α (2 * (l : ℕ) + 1) c := rfl

lemma synExt_sigma (c : Fin (2 ^ r - 1) → ZMod 2) :
    ∀ m, 1 ≤ m → m ≤ 2 * t - 1 → synExt (sigma r α t c) m = syn r α m c :=
  synExt_eq_of _ _ (fun l => rfl) (fun m _ _ => syn_two_mul r α m c)

lemma mem_bchSet_iff (c : Fin (2 ^ r - 1) → ZMod 2) :
    c ∈ bchSet K r t α ↔ sigma r α t c = 0 := by
  constructor
  · intro hc
    funext l
    exact hc (2 * (l : ℕ) + 1) (Finset.mem_Icc.2 ⟨by omega, by have := l.2; omega⟩)
  · intro hc j hj
    rw [Finset.mem_Icc] at hj
    show syn r α j c = 0
    have h0 : ∀ m, 1 ≤ m → m ≤ 2 * t - 1 → syn r α m c = 0 := fun m h1 h2 => by
      rw [← synExt_sigma r α t c m h1 h2, hc, synExt_zero]
    by_cases hjt : j ≤ 2 * t - 1
    · exact h0 j hj.1 hjt
    · have : j = 2 * t := by omega
      subst this
      rw [syn_two_mul, h0 t (by omega) (by omega), zero_pow two_ne_zero]

lemma bchCode_eq_ker : bchCode K r t α = LinearMap.ker (sigma r α t) := by
  have : bchSet K r t α = (LinearMap.ker (sigma r α t) : Set (Fin (2 ^ r - 1) → ZMod 2)) := by
    ext c
    rw [mem_bchSet_iff]
    simp [LinearMap.mem_ker]
  rw [bchCode, this, Submodule.span_eq]

end Syn

/-! ### Cyclotomic cosets -/

lemma pow_two_mod_period {r : ℕ} (k : ℕ) : 2 ^ k ≡ 2 ^ (k % r) [MOD 2 ^ r - 1] := by
  conv_lhs => rw [← Nat.div_add_mod k r, pow_add, pow_mul]
  have h1 : (2 ^ r) ^ (k / r) ≡ 1 ^ (k / r) [MOD 2 ^ r - 1] := (two_pow_modEq_one r).pow _
  rw [one_pow] at h1
  have := h1.mul_right (2 ^ (k % r))
  rwa [one_mul] at this

lemma mem_cycCoset_iff {r : ℕ} (hr : 1 ≤ r) (j x : ℕ) :
    x ∈ cycCoset r j ↔ ∃ k, j * 2 ^ k % (2 ^ r - 1) = x := by
  unfold cycCoset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨k, hk⟩
    refine ⟨k % r, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    rw [← hk]
    exact ((pow_two_mod_period k).mul_left j).symm

lemma cycCoset_shift {r : ℕ} (hr : 1 ≤ r) (j e : ℕ) :
    cycCoset r (j * 2 ^ e % (2 ^ r - 1)) = cycCoset r j := by
  ext x
  rw [mem_cycCoset_iff hr, mem_cycCoset_iff hr]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨e + k, ?_⟩
    rw [← hk, Nat.mod_mul_mod, pow_add, mul_assoc]
  · rintro ⟨k, hk⟩
    refine ⟨k + r * e - e, ?_⟩
    rw [← hk, Nat.mod_mul_mod, mul_assoc, ← pow_add]
    have h1 : e + (k + r * e - e) = k + r * e := by
      have : e ≤ r * e := Nat.le_mul_of_pos_left e hr
      omega
    rw [h1, pow_add, pow_mul, ← mul_assoc]
    have h2 : (2 ^ r) ^ e ≡ 1 ^ e [MOD 2 ^ r - 1] := (two_pow_modEq_one r).pow _
    rw [one_pow] at h2
    have := h2.mul_left (j * 2 ^ k)
    rwa [mul_one] at this

/-- From a collision `j 2^a ≡ j 2^b` (`a < b < r`), `j 2^{b−a} ≡ j`. -/
lemma modEq_of_collision {r j a b : ℕ} (hab : a < b) (hbr : b < r)
    (h : j * 2 ^ a % (2 ^ r - 1) = j * 2 ^ b % (2 ^ r - 1)) :
    j * 2 ^ (b - a) ≡ j [MOD 2 ^ r - 1] := by
  have h1 : j * 2 ^ a ≡ j * 2 ^ b [MOD 2 ^ r - 1] := h
  have h2 : j * 2 ^ a * 2 ^ (r - a) ≡ j * 2 ^ b * 2 ^ (r - a) [MOD 2 ^ r - 1] := h1.mul_right _
  have e1 : j * 2 ^ a * 2 ^ (r - a) = j * 2 ^ r := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have e2 : j * 2 ^ b * 2 ^ (r - a) = j * 2 ^ (b - a) * 2 ^ r := by
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
  rw [e1, e2] at h2
  have h4 : j * 2 ^ r ≡ j * 1 [MOD 2 ^ r - 1] := (two_pow_modEq_one r).mul_left _
  have h5 : j * 2 ^ (b - a) * 2 ^ r ≡ j * 2 ^ (b - a) * 1 [MOD 2 ^ r - 1] :=
    (two_pow_modEq_one r).mul_left _
  rw [mul_one] at h4 h5
  exact h5.symm.trans (h2.symm.trans h4)

/-! ### Redundancy `rt` ⟺ `σ` onto ⟺ the coset condition -/

section Main

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
variable {r : ℕ} (hK : Fintype.card K = 2 ^ r) {α : K} (hα : IsPrimitiveRoot α (2 ^ r - 1))
variable (t : ℕ)

include hK in
lemma one_le_r : 1 ≤ r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · have := Fintype.one_lt_card (α := K); rw [hK, h] at this; simp at this
  · exact h

include hK in
lemma finrank_fun_K : finrank (ZMod 2) (Fin t → K) = r * t := by
  have h1 := QCube.natCard_eq_pow_finrank (ZMod 2) (Fin t → K)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := K), hK, Nat.card_zmod, Nat.card_fin,
    ← pow_mul] at h1
  exact (Nat.pow_right_injective le_rfl h1).symm

include hK in
/-- Redundancy exactly `rt` iff the odd-syndrome map is onto. -/
lemma redundancy_iff :
    finrank (ZMod 2) (bchCode K r t α) + r * t = 2 ^ r - 1 ↔
      Function.Surjective (sigma r α t) := by
  rw [bchCode_eq_ker]
  have h := (sigma r α t).finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  have hfr := finrank_fun_K hK t
  constructor
  · intro hred
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    omega
  · intro hs
    rw [← LinearMap.range_eq_top] at hs
    rw [hs, finrank_top] at h
    omega

lemma alpha_pow_mod (hα : IsPrimitiveRoot α (2 ^ r - 1)) (a : ℕ) :
    α ^ a = α ^ (a % (2 ^ r - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod a (2 ^ r - 1), pow_add, pow_mul, hα.pow_eq_one, one_pow,
    one_mul]

lemma alpha_pow_eq (hα : IsPrimitiveRoot α (2 ^ r - 1)) {a b : ℕ}
    (h : a % (2 ^ r - 1) = b % (2 ^ r - 1)) : α ^ a = α ^ b := by
  rw [alpha_pow_mod hα a, alpha_pow_mod hα b, h]

lemma alpha_pow_eq_iff (hα : IsPrimitiveRoot α (2 ^ r - 1)) (hn : 0 < 2 ^ r - 1) {a b : ℕ} :
    α ^ a = α ^ b ↔ a % (2 ^ r - 1) = b % (2 ^ r - 1) := by
  refine ⟨fun h => hα.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) ?_, alpha_pow_eq hα⟩
  rwa [← alpha_pow_mod hα, ← alpha_pow_mod hα]

include hK hα in
/-- `σ` onto ⇒ the coset condition (by counting). -/
lemma cosets_of_surj (hs : Function.Surjective (sigma r α t)) :
    (∀ j ∈ (Finset.range t).image (fun i => 2 * i + 1), (cycCoset r j).card = r) ∧
      ∀ j ∈ (Finset.range t).image (fun i => 2 * i + 1),
        ∀ j' ∈ (Finset.range t).image (fun i => 2 * i + 1), j ≠ j' → cycCoset r j ≠ cycCoset r j' := by
  classical
  have hr := one_le_r hK
  have hn : 2 ^ r - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  have hα0 : α ≠ 0 := hα.ne_zero hn
  constructor
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_range] at hl
    by_contra hne
    have hle : (cycCoset r (2 * l + 1)).card ≤ r := by
      unfold cycCoset
      exact (Finset.card_image_le).trans (by rw [Finset.card_range])
    have hlt : (cycCoset r (2 * l + 1)).card < (Finset.range r).card := by
      rw [Finset.card_range]; omega
    obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun i => (2 * l + 1) * 2 ^ i % (2 ^ r - 1))
      (fun i hi => by
        unfold cycCoset
        exact Finset.mem_image_of_mem _ hi)
    rw [Finset.mem_range] at ha hb
    -- a collision gives `j 2^d ≡ j` with `0 < d < r`
    have key : ∀ a b, a < b → b < r →
        (2 * l + 1) * 2 ^ a % (2 ^ r - 1) = (2 * l + 1) * 2 ^ b % (2 ^ r - 1) → False := by
      intro a b hab' hbr hcol
      have hmod := modEq_of_collision hab' hbr hcol
      have hpow : α ^ (2 ^ (b - a) * (2 * l + 1)) = α ^ (2 * l + 1) := by
        apply alpha_pow_eq hα
        rw [mul_comm]; exact hmod
      obtain ⟨c, hc⟩ := hs (Pi.single ⟨l, hl⟩ α)
      have h1 : syn r α (2 * l + 1) c = α := by
        have := congrFun hc ⟨l, hl⟩
        rw [sigma_apply, Pi.single_eq_same] at this
        exact this
      have h2 := syn_two_pow_mul r α (b - a) (2 * l + 1) c
      rw [syn_congr r α hpow, h1] at h2
      -- `α^{2^d} = α` forces `2^r − 1 ∣ 2^d − 1`
      have h3 : α ^ (2 ^ (b - a) - 1) = 1 := by
        have h4 : α ^ (2 ^ (b - a) - 1) * α = α * 1 := by
          rw [mul_one, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]; exact h2.symm
        exact mul_right_cancel₀ hα0 (by rw [h4, mul_comm])
      have h5 := hα.dvd_of_pow_eq_one _ h3
      have h6 : 2 ^ (b - a) - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ (b - a) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h7 := Nat.le_of_dvd (Nat.pos_of_ne_zero h6) h5
      have h8 : 2 ^ (b - a) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact key a b h hb heq
    · exact key b a h ha heq.symm
  · intro j hj j' hj' hne heq
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hj'
    rw [Finset.mem_range] at hl hl'
    have hll : l ≠ l' := fun h => hne (by rw [h])
    have hmem : (2 * l' + 1) % (2 ^ r - 1) ∈ cycCoset r (2 * l + 1) := by
      rw [heq, mem_cycCoset_iff hr]
      exact ⟨0, by simp⟩
    obtain ⟨k, hk⟩ := (mem_cycCoset_iff hr _ _).1 hmem
    have hpow : α ^ (2 ^ k * (2 * l + 1)) = α ^ (2 * l' + 1) := by
      apply alpha_pow_eq hα
      rw [mul_comm, hk]
    obtain ⟨c, hc⟩ := hs (Pi.single ⟨l', hl'⟩ 1)
    have h1 : syn r α (2 * l' + 1) c = 1 := by
      have := congrFun hc ⟨l', hl'⟩
      rw [sigma_apply, Pi.single_eq_same] at this
      exact this
    have h0 : syn r α (2 * l + 1) c = 0 := by
      have := congrFun hc ⟨l, hl⟩
      rw [sigma_apply, Pi.single_eq_of_ne (by simp [hll])] at this
      exact this
    have h2 := syn_two_pow_mul r α k (2 * l + 1) c
    rw [syn_congr r α hpow, h1, h0, zero_pow (by positivity)] at h2
    exact one_ne_zero h2

include hK in
lemma finrank_K : finrank (ZMod 2) K = r := by
  have h1 := QCube.natCard_eq_pow_finrank (ZMod 2) K
  rw [Nat.card_eq_fintype_card (α := K), hK, Nat.card_zmod] at h1
  exact (Nat.pow_right_injective le_rfl h1).symm

include hK hα in
/-- The coset condition ⇒ `σ` onto (trace duality and Vandermonde). -/
lemma surj_of_cosets
    (hsize : ∀ j ∈ (Finset.range t).image (fun i => 2 * i + 1), (cycCoset r j).card = r)
    (hdist : ∀ j ∈ (Finset.range t).image (fun i => 2 * i + 1),
        ∀ j' ∈ (Finset.range t).image (fun i => 2 * i + 1), j ≠ j' → cycCoset r j ≠ cycCoset r j') :
    Function.Surjective (sigma r α t) := by
  classical
  have hr := one_le_r hK
  have hn : 0 < 2 ^ r - 1 := by
    have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  have hα0 : α ≠ 0 := hα.ne_zero hn.ne'
  rw [← LinearMap.range_eq_top]
  by_contra htop
  obtain ⟨L, hL0, hLker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
  -- trace duality on `K`
  have hnd := traceForm_nondegenerate (ZMod 2) K
  let a : Fin t → K := fun l => ((Algebra.traceForm (ZMod 2) K).toDual hnd).symm
    (L ∘ₗ LinearMap.single (ZMod 2) (fun _ : Fin t => K) l)
  have ha : ∀ l y, L (Pi.single l y) = Algebra.trace (ZMod 2) K (a l * y) := by
    intro l y
    have := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd)
      (L ∘ₗ LinearMap.single (ZMod 2) (fun _ : Fin t => K) l) y
    rw [Algebra.traceForm_apply] at this
    rw [this]
    rfl
  have hLy : ∀ y : Fin t → K, L y = ∑ l, Algebra.trace (ZMod 2) K (a l * y l) := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => ha l (y l)
  -- vanishing at the images of the unit vectors, with the trace expanded
  have hvan : ∀ i : Fin (2 ^ r - 1), ∑ l : Fin t, ∑ e : Fin r,
      (a l) ^ (2 ^ (e : ℕ)) * (α ^ ((2 * (l : ℕ) + 1) * 2 ^ (e : ℕ))) ^ (i : ℕ) = 0 := by
    intro i
    have h0 : L (sigma r α t (Pi.single i 1)) = 0 := hLker ⟨Pi.single i 1, rfl⟩
    rw [hLy] at h0
    have h1 := congrArg (algebraMap (ZMod 2) K) h0
    rw [map_zero, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_K hK, Nat.card_zmod, sigma_apply,
      syn_single, Finset.sum_range]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    congr 2
    ring
  -- the nodes `γ_{l,e} = α^{(2l+1)2^e}` are distinct
  let γ : Fin t × Fin r → K := fun p => α ^ ((2 * (p.1 : ℕ) + 1) * 2 ^ (p.2 : ℕ))
  let b : Fin t × Fin r → K := fun p => (a p.1) ^ (2 ^ (p.2 : ℕ))
  have hγinj : Function.Injective γ := by
    rintro ⟨l, e⟩ ⟨l', e'⟩ h
    simp only [γ] at h
    rw [alpha_pow_eq_iff hα hn] at h
    have hc : cycCoset r (2 * (l : ℕ) + 1) = cycCoset r (2 * (l' : ℕ) + 1) := by
      rw [← cycCoset_shift hr (2 * (l : ℕ) + 1) e, h, cycCoset_shift hr]
    have hjl : 2 * (l : ℕ) + 1 = 2 * (l' : ℕ) + 1 := by
      by_contra hne
      exact hdist _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)) _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 l'.2)) hne hc
    have hll : l = l' := Fin.ext (by omega)
    subst hll
    have hcard : ((Finset.range r).image
        fun i => (2 * (l : ℕ) + 1) * 2 ^ i % (2 ^ r - 1)).card = (Finset.range r).card := by
      rw [Finset.card_range]
      exact hsize _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2))
    have hee := (Finset.card_image_iff.1 hcard) (Finset.mem_coe.2 (Finset.mem_range.2 e.2))
      (Finset.mem_coe.2 (Finset.mem_range.2 e'.2)) h
    exact Prod.ext rfl (Fin.ext hee)
  -- `rt ≤ n`
  have hM : t * r ≤ 2 ^ r - 1 := by
    have := Fintype.card_le_of_injective (fun p => Units.mk0 (γ p) (pow_ne_zero _ hα0))
      (fun p q h => hγinj (congrArg Units.val h))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_units, hK] at this
    exact this
  -- Vandermonde
  let e₀ : Fin t × Fin r ≃ Fin (t * r) := finProdFinEquiv
  let v : Fin (t * r) → K := γ ∘ e₀.symm
  let w : Fin (t * r) → K := b ∘ e₀.symm
  have hv : Function.Injective v := hγinj.comp e₀.symm.injective
  have hmul : Matrix.mulVec (Matrix.vandermonde v).transpose w = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hi : (i : ℕ) < 2 ^ r - 1 := lt_of_lt_of_le i.2 hM
    rw [← hvan ⟨i, hi⟩, ← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp e₀.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [v, w, γ, b, Function.comp_apply, Equiv.apply_symm_apply]
    ring
  have hw : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero
    (by rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.2 hv) hmul
  have ha0 : ∀ l, a l = 0 := by
    intro l
    have := congrFun hw (e₀ (l, ⟨0, hr⟩))
    simpa [w, b] using this
  apply hL0
  refine LinearMap.ext fun y => ?_
  rw [hLy, LinearMap.zero_apply]
  simp [ha0]

end Main

end BCH

end PaperIII
