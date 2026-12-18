import P23.GS.Spec

/-!
# H_GS reduction, part 1: basic facts

* powers of the augmentation ideal (local copies of lemmas of `PaperIII.Proofs.Sec3.Degree` and
  `PSeries`, kept local to keep the import closure small);
* the Zassenhaus degree: `1 ≤ zDeg f`, and `n + 1 ≤ zDeg f → f − 1 ∈ M^{n+1}`;
* R.1: if the pro-`p` completion of `Γ` is finite, `Γ` has a normal subgroup `H₀` of `p`-power
  index contained in every normal subgroup of `p`-power index;
* an index computation: `W ≤ K`, `K` of `p`-power index, `K/W` embedded in a finite `p`-group
  ⇒ `W` has `p`-power index.
-/

namespace PaperIII.P23.GS.RelAux

open scoped ENNReal

section Aug

variable (p : ℕ) {F : Type*} [Group F]

local notation "ι" => MonoidAlgebra.of (ZMod p) F

theorem ofSubOne_mem (g : F) : ι g - 1 ∈ augIdeal p F :=
  Submodule.subset_span ⟨g, rfl⟩

theorem aug_mul_mem {m : MonoidAlgebra (ZMod p) F} (hm : m ∈ augIdeal p F)
    (y : MonoidAlgebra (ZMod p) F) : m * y ∈ augIdeal p F := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      have e : (ι g - 1) * ι h = (ι (g * h) - 1) - (ι h - 1) := by
        rw [map_mul]; noncomm_ring
      rw [e]
      exact Submodule.sub_mem _ (ofSubOne_mem p _) (ofSubOne_mem p _)
    | add x y hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- `M^{k+1}` is a right ideal. -/
theorem augPow_mul_mem (k : ℕ) {x : MonoidAlgebra (ZMod p) F} (hx : x ∈ augIdeal p F ^ (k + 1))
    (y : MonoidAlgebra (ZMod p) F) : x * y ∈ augIdeal p F ^ (k + 1) := by
  rw [pow_succ] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [mul_assoc]; exact Submodule.mul_mem_mul ha (aug_mul_mem p hb y)
  · rw [add_mul]; exact Submodule.add_mem _ ha hb

theorem augPow_mul_mem' {k : ℕ} (hk : k ≠ 0) {x : MonoidAlgebra (ZMod p) F}
    (hx : x ∈ augIdeal p F ^ k) (y : MonoidAlgebra (ZMod p) F) : x * y ∈ augIdeal p F ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact augPow_mul_mem p j hx y

/-- Powers of `M` decrease (for exponents `≥ 1`). -/
theorem augPow_anti {n m : ℕ} (hn : n ≠ 0) (hnm : n ≤ m) :
    augIdeal p F ^ m ≤ augIdeal p F ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add]
  intro x hx
  exact Submodule.mul_induction_on hx (fun a ha b _ => augPow_mul_mem' p hn ha b)
    (fun a b ha hb => Submodule.add_mem _ ha hb)

theorem le_zDeg {f : F} {k : ℕ} (h : ι f - 1 ∈ augIdeal p F ^ k) : (k : ℕ∞) ≤ zDeg p f :=
  le_iSup₂_of_le (f := fun (n : ℕ) (_ : ι f - 1 ∈ augIdeal p F ^ n) => (n : ℕ∞)) k h le_rfl

theorem one_le_zDeg (f : F) : 1 ≤ zDeg p f := by
  have h := le_zDeg p (f := f) (k := 1) (by rw [pow_one]; exact ofSubOne_mem p f)
  exact_mod_cast h

/-- A finite lower bound `n + 1 ≤ zDeg f` is attained: `f − 1 ∈ M^{n+1}`. -/
theorem mem_augPow_of_le_zDeg {f : F} {n : ℕ} (h : (n : ℕ∞) + 1 ≤ zDeg p f) :
    ι f - 1 ∈ augIdeal p F ^ (n + 1) := by
  by_contra hc
  have hle : zDeg p f ≤ (n : ℕ∞) := by
    unfold zDeg
    refine iSup₂_le fun m hm => ?_
    by_contra hmn
    have hmn' : n < m := by
      have h1 : (n : ℕ∞) < m := not_le.mp hmn
      exact_mod_cast h1
    exact hc (augPow_anti p (by omega : n + 1 ≠ 0) (by omega : n + 1 ≤ m) hm)
  have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
    push_cast
    exact h.trans hle
  have h3 : n + 1 ≤ n := by exact_mod_cast h2
  omega

end Aug

section Groups

/-- R.1: a largest finite `p`-quotient when the pro-`p` completion is finite. -/
theorem exists_maxPQuot (p : ℕ) (hp : p.Prime) (Γ : Type*) [Group Γ]
    (h : ¬ ProPCompletionInfinite p Γ) :
    ∃ H₀ : Subgroup Γ, H₀.Normal ∧ (∃ e : ℕ, H₀.index = p ^ e) ∧
      ∀ H : Subgroup Γ, H.Normal → (∃ e : ℕ, H.index = p ^ e) → H₀ ≤ H := by
  have hN : ∃ N : ℕ, ∀ H : Subgroup Γ, H.Normal → (∃ e : ℕ, H.index = p ^ e) → H.index < N := by
    by_contra hc
    apply h
    intro N
    by_contra hc'
    apply hc
    refine ⟨N, fun H hH he => ?_⟩
    by_contra hlt
    exact hc' ⟨H, hH, he, not_lt.1 hlt⟩
  obtain ⟨N, hN⟩ := hN
  let s : Set ℕ := {n | ∃ H : Subgroup Γ, H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧ H.index = n}
  have hne : s.Nonempty :=
    ⟨1, ⊤, inferInstance, ⟨0, by rw [Subgroup.index_top, pow_zero]⟩, Subgroup.index_top⟩
  have hbdd : BddAbove s := ⟨N, by rintro n ⟨H, hH, he, rfl⟩; exact (hN H hH he).le⟩
  obtain ⟨H₀, hH₀n, he₀, hH₀s⟩ := Nat.sSup_mem hne hbdd
  refine ⟨H₀, hH₀n, he₀, fun H hHn he => ?_⟩
  obtain ⟨e₀, he₀⟩ := he₀
  obtain ⟨e, he⟩ := he
  have := hHn
  have := hH₀n
  have h1 : (H ⊓ H₀).index = H.relIndex H₀ * H₀.index := by
    rw [← Subgroup.relIndex_mul_index (inf_le_right : H ⊓ H₀ ≤ H₀), Subgroup.inf_relIndex_right]
  have h2 : H.relIndex H₀ ∣ p ^ e := by
    rw [← he]; exact Subgroup.relIndex_dvd_index_of_normal H H₀
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1 h2
  have hmem : (H ⊓ H₀).index ∈ s :=
    ⟨H ⊓ H₀, inferInstance, ⟨a + e₀, by rw [h1, ha, he₀, pow_add]⟩, rfl⟩
  have hle : (H ⊓ H₀).index ≤ H₀.index := by
    rw [hH₀s]; exact le_csSup hbdd hmem
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  have hpe : 0 < H₀.index := by rw [he₀]; exact pow_pos hp.pos e₀
  have hr1 : H.relIndex H₀ ≤ 1 := by
    rw [h1] at hle
    exact Nat.le_of_mul_le_mul_right (by rw [one_mul]; exact hle) hpe
  have hr : H.relIndex H₀ = 1 := by omega
  exact Subgroup.relIndex_eq_one.1 hr

/-- `W ≤ K`, `K` of `p`-power index and `K/W` embedded in a finite `p`-group: `W` has `p`-power
index. -/
theorem index_pow_of_ker (p : ℕ) [Fact p.Prime] {F : Type*} [Group F] {K W : Subgroup F}
    (hWK : W ≤ K) {e : ℕ} (hK : K.index = p ^ e) {G' : Type*} [Group G'] [Finite G']
    (hG' : IsPGroup p G') (f : K →* G') (hf : W.subgroupOf K = f.ker) :
    ∃ n : ℕ, W.index = p ^ n := by
  have hinj := QuotientGroup.kerLift_injective f
  have h1 : IsPGroup p (K ⧸ f.ker) := hG'.of_injective _ hinj
  have : Finite (K ⧸ f.ker) := Finite.of_injective _ hinj
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h1
  refine ⟨n + e, ?_⟩
  rw [← Subgroup.relIndex_mul_index hWK, hK, pow_add]
  congr 1
  rw [Subgroup.relIndex, hf, Subgroup.index_eq_card]
  exact hn

/-- An additive group killed by `p` is a `p`-group (multiplicatively). -/
theorem isPGroup_mult (p : ℕ) (Q : Type*) [AddCommGroup Q] (hQ : ∀ v : Q, p • v = 0) :
    IsPGroup p (Multiplicative Q) := by
  intro g
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  exact hQ _

end Groups

end PaperIII.P23.GS.RelAux
