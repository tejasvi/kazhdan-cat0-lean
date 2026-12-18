import P23.GS.Spec

/-!
# H_GS, Part D, steps 1–4: the dimension inequality

Setting: a group `P`, `A = F_p[P]`, `I = augIdeal p P`,
`J n = Iⁿ` for `n ≥ 1` and `J 0 = ⊤` (Mathlib's `I⁰` is `F_p·1`, so we do not use it),
`y : Fin d → P` generating `P`, `φ β = Σ_i β_i (y_i − 1)` on `A^d`, and relation vectors
`ψ : R → A^d` with degrees `D : R → ℕ∞` spanning `ker φ` over `A`.

Main result `dim_ineq` (for finite `P`, `p` prime): for every `m` and every finite `F ⊇ {r | D r ≤ m}`,
`d · dim A/J m ≤ dim A/J (m+1) + Σ_{r ∈ F, D r ≤ m} dim A/J (m + 1 − D r)`.
Proof: `Φ : A^d/(J m)^d → A/J (m+1)` induced by `φ`, rank–nullity, `J (m+1) = φ((J m)^d)`
(generation), and `ker Φ ⊆ Σ_{D r ≤ m} π(A ψ_r)` (exactness), with `dim π(A ψ_r) ≤ dim A/J (m+1−D r)`.
-/

namespace PaperIII.P23.GS.DimAlg

open Module

section Ideals

variable (p : ℕ) (P : Type) [Group P]

local notation "A" => MonoidAlgebra (ZMod p) P
local notation "ι" => MonoidAlgebra.of (ZMod p) P

/-! ### The augmentation ideal and its powers (adapted from `PaperIII/Proofs/Sec3/Degree.lean`) -/

theorem of_sub_one_mem (g : P) : ι g - 1 ∈ augIdeal p P :=
  Submodule.subset_span ⟨g, rfl⟩

theorem augIdeal_mul_mem {m : A} (hm : m ∈ augIdeal p P) (y : A) : m * y ∈ augIdeal p P := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      have e : (ι g - 1) * ι h = (ι (g * h) - 1) - (ι h - 1) := by
        rw [map_mul]; noncomm_ring
      rw [e]
      exact Submodule.sub_mem _ (of_sub_one_mem p P _) (of_sub_one_mem p P _)
    | add x y hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

theorem mul_augIdeal_mem (y : A) {m : A} (hm : m ∈ augIdeal p P) : y * m ∈ augIdeal p P := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      have e : ι h * (ι g - 1) = (ι (h * g) - 1) - (ι h - 1) := by
        rw [map_mul]; noncomm_ring
      rw [e]
      exact Submodule.sub_mem _ (of_sub_one_mem p P _) (of_sub_one_mem p P _)
    | add x y hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [mul_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- `I^{k+1}` is a right ideal. -/
theorem augPow_mul_mem (k : ℕ) {x : A} (hx : x ∈ augIdeal p P ^ (k + 1)) (y : A) :
    x * y ∈ augIdeal p P ^ (k + 1) := by
  rw [pow_succ] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [mul_assoc]; exact Submodule.mul_mem_mul ha (augIdeal_mul_mem p P hb y)
  · rw [add_mul]; exact Submodule.add_mem _ ha hb

/-- `I^{k+1}` is a left ideal. -/
theorem mul_augPow_mem (k : ℕ) (y : A) {x : A} (hx : x ∈ augIdeal p P ^ (k + 1)) :
    y * x ∈ augIdeal p P ^ (k + 1) := by
  rw [pow_succ'] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [← mul_assoc]; exact Submodule.mul_mem_mul (mul_augIdeal_mem p P y ha) hb
  · rw [mul_add]; exact Submodule.add_mem _ ha hb

theorem augPow_mul_mem' {k : ℕ} (hk : k ≠ 0) {x : A} (hx : x ∈ augIdeal p P ^ k) (y : A) :
    x * y ∈ augIdeal p P ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact augPow_mul_mem p P j hx y

theorem mul_augPow_mem' {k : ℕ} (hk : k ≠ 0) (y : A) {x : A} (hx : x ∈ augIdeal p P ^ k) :
    y * x ∈ augIdeal p P ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact mul_augPow_mem p P j y hx

theorem of_inv_mul_of (g : P) : ι g⁻¹ * ι g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-- The augmentation ideal is proper (the augmentation `A → F_p` kills it but not `1`). -/
theorem augIdeal_ne_top [Fact p.Prime] : augIdeal p P ≠ ⊤ := by
  intro h
  have h1 : (1 : A) ∈ augIdeal p P := by rw [h]; exact Submodule.mem_top
  have hle : augIdeal p P ≤
      LinearMap.ker (MonoidAlgebra.lift (ZMod p) (ZMod p) P 1).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub,
      MonoidAlgebra.lift_of, MonoidHom.one_apply, map_one, sub_self]
  have h2 := hle h1
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_one] at h2
  exact one_ne_zero h2

/-! ### The filtration `J` -/

/-- `J n = Iⁿ` for `n ≥ 1`, `J 0 = ⊤`. -/
noncomputable def J (n : ℕ) : Submodule (ZMod p) A := if n = 0 then ⊤ else augIdeal p P ^ n

theorem J_zero : J p P 0 = ⊤ := ite_eq_left rfl

theorem J_of_ne {n : ℕ} (hn : n ≠ 0) : J p P n = augIdeal p P ^ n := ite_eq_right hn

theorem mem_J_zero (x : A) : x ∈ J p P 0 := by
  rw [J_zero]; exact Submodule.mem_top

theorem J_mul_mem {n : ℕ} {x : A} (hx : x ∈ J p P n) (y : A) : x * y ∈ J p P n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact mem_J_zero p P _
  · rw [J_of_ne p P hn] at hx ⊢
    exact augPow_mul_mem' p P hn hx y

theorem mul_J_mem {n : ℕ} (y : A) {x : A} (hx : x ∈ J p P n) : y * x ∈ J p P n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact mem_J_zero p P _
  · rw [J_of_ne p P hn] at hx ⊢
    exact mul_augPow_mem' p P hn y hx

theorem mul_mem_J {a b : ℕ} {x y : A} (hx : x ∈ J p P a) (hy : y ∈ J p P b) :
    x * y ∈ J p P (a + b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_add]; exact mul_J_mem p P x hy
  rcases eq_or_ne b 0 with rfl | hb
  · rw [add_zero]; exact J_mul_mem p P hx y
  have hab : a + b ≠ 0 := by omega
  rw [J_of_ne p P ha] at hx
  rw [J_of_ne p P hb] at hy
  rw [J_of_ne p P hab, pow_add]
  exact Submodule.mul_mem_mul hx hy

theorem of_sub_one_mem_J (g : P) : ι g - 1 ∈ J p P 1 := by
  rw [J_of_ne p P one_ne_zero, pow_one]; exact of_sub_one_mem p P g

theorem one_le_finrank_J_one [Fact p.Prime] [Finite P] : 1 ≤ finrank (ZMod p) (A ⧸ J p P 1) := by
  have hne : J p P 1 ≠ ⊤ := by
    rw [J_of_ne p P one_ne_zero, pow_one]; exact augIdeal_ne_top p P
  have h1 := Submodule.finrank_quotient_add_finrank (J p P 1)
  have h2 := Submodule.finrank_lt hne
  omega

/-- `(J m)^d ⊆ A^d`. -/
noncomputable abbrev Jpi (d m : ℕ) : Submodule (ZMod p) (Fin d → A) := Submodule.pi Set.univ (fun _ => J p P m)

theorem mem_Jpi {d m : ℕ} {β : Fin d → A} : β ∈ Jpi p P d m ↔ ∀ i, β i ∈ J p P m := by
  simp [Submodule.mem_pi]

/-- The hypothesis on `ψ` in terms of `J`. -/
theorem memJ_of_hψ {d : ℕ} {R : Type} (D : R → ℕ∞) (ψ : R → (Fin d → A))
    (hψ : ∀ (r : R) (n : ℕ), 1 ≤ n → (n : ℕ∞) + 1 ≤ D r → ∀ i, ψ r i ∈ augIdeal p P ^ n) :
    ∀ r (j : ℕ) i, (j : ℕ∞) + 1 ≤ D r → ψ r i ∈ J p P j := by
  intro r j i h
  rcases eq_or_ne j 0 with rfl | hj
  · exact mem_J_zero p P _
  · rw [J_of_ne p P hj]
    exact hψ r j (Nat.one_le_iff_ne_zero.mpr hj) h i

/-- `c ↦ c • v` on `A^d`, as an `F_p`-linear map. -/
noncomputable def rmul {d : ℕ} (v : Fin d → A) : A →ₗ[ZMod p] (Fin d → A) where
  toFun c := c • v
  map_add' c c' := add_smul c c' v
  map_smul' k c := smul_assoc k c v

theorem rmul_apply {d : ℕ} (v : Fin d → A) (c : A) (i : Fin d) : rmul p P v c i = c * v i := rfl

end Ideals

/-! ### Finite-dimensional linear algebra -/

section LinAlg

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem finrank_sup_le {ι : Type*} (s : Finset ι) (f : ι → Submodule k V) :
    finrank k ↥(s.sup f) ≤ ∑ i ∈ s, finrank k ↥(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_range_le_of_le_ker {W : Type*} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (N : Submodule k V) (h : N ≤ LinearMap.ker f) :
    finrank k (LinearMap.range f) ≤ finrank k (V ⧸ N) := by
  rw [← Submodule.range_liftQ N f h]
  exact LinearMap.finrank_range_le _

end LinAlg

/-! ### The map `φ` and the dimension count -/

section Count

variable (p : ℕ) {P : Type} [Group P] {d : ℕ} (y : Fin d → P)

local notation "A" => MonoidAlgebra (ZMod p) P
local notation "ι" => MonoidAlgebra.of (ZMod p) P

/-- `φ β = Σ_i β_i (y_i − 1)`. -/
noncomputable def phi : (Fin d → A) →ₗ[ZMod p] A where
  toFun β := ∑ i, β i * (ι (y i) - 1)
  map_add' β γ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c β := by
    simp only [Pi.smul_apply, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

theorem phi_apply (β : Fin d → A) : phi p y β = ∑ i, β i * (ι (y i) - 1) := rfl

theorem phi_mul (c : A) (β : Fin d → A) : phi p y (fun i => c * β i) = c * phi p y β := by
  simp only [phi_apply, Finset.mul_sum, mul_assoc]

/-- Generation: every `g − 1` lies in the range of `φ`. -/
theorem of_sub_one_mem_range (hy : Subgroup.closure (Set.range y) = ⊤) (g : P) :
    ι g - 1 ∈ LinearMap.range (phi p y) := by
  have hg : g ∈ Subgroup.closure (Set.range y) := by rw [hy]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine LinearMap.mem_range.mpr ⟨Pi.single i 1, ?_⟩
    rw [phi_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  | one => exact LinearMap.mem_range.mpr ⟨0, by rw [map_zero, map_one, sub_self]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp hx
    obtain ⟨γ, hγ⟩ := LinearMap.mem_range.mp hz
    refine LinearMap.mem_range.mpr ⟨(fun i => ι x * γ i) + β, ?_⟩
    have e : ι (x * z) - 1 = ι x * (ι z - 1) + (ι x - 1) := by
      rw [map_mul]; noncomm_ring
    rw [e, map_add, phi_mul, hγ, hβ]
  | inv x _ hx =>
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp hx
    refine LinearMap.mem_range.mpr ⟨-(fun i => ι x⁻¹ * β i), ?_⟩
    have e : ι x⁻¹ - 1 = -(ι x⁻¹ * (ι x - 1)) := by
      rw [mul_sub, of_inv_mul_of, mul_one, neg_sub]
    rw [e, map_neg, phi_mul, hβ]

/-- Generation for the filtration: `J (m+1) = φ((J m)^d)`. -/
theorem J_succ_le (hy : Subgroup.closure (Set.range y) = ⊤) (m : ℕ) {x : A}
    (hx : x ∈ J p P (m + 1)) : ∃ β : Fin d → A, (∀ i, β i ∈ J p P m) ∧ phi p y β = x := by
  have hI : ∀ b ∈ augIdeal p P, b ∈ LinearMap.range (phi p y) := fun b hb =>
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr (of_sub_one_mem_range p y hy))) hb
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_add, J_of_ne p P one_ne_zero, pow_one] at hx
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.mp (hI x hx)
    exact ⟨β, fun i => mem_J_zero p P _, hβ⟩
  · have hm1 : m + 1 ≠ 0 := by omega
    rw [J_of_ne p P hm1, pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun u v hu hv => ?_)
    · obtain ⟨γ, hγ⟩ := LinearMap.mem_range.mp (hI b hb)
      refine ⟨fun i => a * γ i, fun i => ?_, ?_⟩
      · rw [J_of_ne p P hm]; exact augPow_mul_mem' p P hm ha (γ i)
      · rw [phi_mul, hγ]
    · obtain ⟨β, hβ, rfl⟩ := hu
      obtain ⟨γ, hγ, rfl⟩ := hv
      exact ⟨β + γ, fun i => Submodule.add_mem _ (hβ i) (hγ i), map_add _ _ _⟩

theorem Jpi_le_ker (m : ℕ) : Jpi p P d m ≤ LinearMap.ker ((J p P (m + 1)).mkQ ∘ₗ phi p y) := by
  intro β hβ
  rw [mem_Jpi] at hβ
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    phi_apply]
  exact Submodule.sum_mem _ (fun i _ => mul_mem_J p P (hβ i) (of_sub_one_mem_J p P (y i)))

/-- `Φ : A^d/(J m)^d → A/J (m+1)` induced by `φ`. -/
noncomputable def Phi (m : ℕ) : ((Fin d → A) ⧸ Jpi p P d m) →ₗ[ZMod p] A ⧸ J p P (m + 1) :=
  (Jpi p P d m).liftQ ((J p P (m + 1)).mkQ ∘ₗ phi p y) (Jpi_le_ker p y m)

/-- Exactness: `ker Φ ⊆ Σ_{D r ≤ m} π(A ψ_r)`. -/
theorem ker_Phi_le {R : Type} (D : R → ℕ∞) (ψ : R → (Fin d → A))
    (hy : Subgroup.closure (Set.range y) = ⊤)
    (hψ : ∀ r (j : ℕ) i, (j : ℕ∞) + 1 ≤ D r → ψ r i ∈ J p P j)
    (hex : ∀ β : Fin d → A, ∑ i, β i * (ι (y i) - 1) = 0 → β ∈ Submodule.span A (Set.range ψ))
    (m : ℕ) (F : Finset R) (hF : ∀ r, D r ≤ m → r ∈ F) :
    LinearMap.ker (Phi p y m) ≤ (F.filter (fun r => D r ≤ m)).sup
      (fun r => LinearMap.range ((Jpi p P d m).mkQ ∘ₗ rmul p P (ψ r))) := by
  intro x hx
  obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [LinearMap.mem_ker, Phi, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨β', hβ', hφ⟩ := J_succ_le p y hy m hx
  have h0 : ∑ i, (β - β') i * (ι (y i) - 1) = 0 := by
    rw [← phi_apply, map_sub, hφ, sub_self]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hex _ h0)
  have hβ'0 : (Jpi p P d m).mkQ β' = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_Jpi]; exact hβ'
  have hxe : (Jpi p P d m).mkQ β = (Jpi p P d m).mkQ (β - β') := by
    rw [map_sub, hβ'0, sub_zero]
  rw [hxe, ← hc, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ (fun r _ => ?_)
  show (Jpi p P d m).mkQ (c r • ψ r) ∈ _
  by_cases hr : D r ≤ m
  · exact (Finset.le_sup (f := fun r => LinearMap.range ((Jpi p P d m).mkQ ∘ₗ rmul p P (ψ r)))
      (Finset.mem_filter.mpr ⟨hF r hr, hr⟩)) (LinearMap.mem_range.mpr ⟨c r, rfl⟩)
  · have hmem : c r • ψ r ∈ Jpi p P d m := by
      rw [mem_Jpi]
      intro i
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_J_mem p P (c r) (hψ r m i (ENat.natCast_add_one_le_iff.mpr (lt_of_not_ge hr)))
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem]
    exact Submodule.zero_mem _

/-- For `D r = k ≤ m`: `π(c ψ_r) = 0` whenever `c ∈ J (m + 1 − k)`. -/
theorem J_le_ker_rmul {R : Type} (D : R → ℕ∞) (ψ : R → (Fin d → A)) (hD : ∀ r, 1 ≤ D r)
    (hψ : ∀ r (j : ℕ) i, (j : ℕ∞) + 1 ≤ D r → ψ r i ∈ J p P j) (m : ℕ) (r : R)
    (hr : D r ≤ m) :
    J p P (m + 1 - (D r).toNat) ≤ LinearMap.ker ((Jpi p P d m).mkQ ∘ₗ rmul p P (ψ r)) := by
  have hne : D r ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hr
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  have hk1 : 1 ≤ k := by
    have h1 := hD r
    rw [← hk] at h1
    exact_mod_cast h1
  have hkm : k ≤ m := by
    rw [← hk] at hr
    exact_mod_cast hr
  rw [← hk, ENat.toNat_natCast]
  intro c hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_Jpi]
  intro i
  rw [rmul_apply]
  have hψi : ψ r i ∈ J p P (k - 1) :=
    hψ r (k - 1) i (by rw [← hk]; exact_mod_cast (show k - 1 + 1 ≤ k by omega))
  have h := mul_mem_J p P hc hψi
  rw [show m + 1 - k + (k - 1) = m by omega] at h
  exact h

/-- **The dimension inequality**. -/
theorem dim_ineq [Fact p.Prime] [Finite P] {R : Type} (D : R → ℕ∞) (ψ : R → (Fin d → A))
    (hy : Subgroup.closure (Set.range y) = ⊤) (hD : ∀ r, 1 ≤ D r)
    (hψ : ∀ r (j : ℕ) i, (j : ℕ∞) + 1 ≤ D r → ψ r i ∈ J p P j)
    (hex : ∀ β : Fin d → A, ∑ i, β i * (ι (y i) - 1) = 0 → β ∈ Submodule.span A (Set.range ψ))
    (m : ℕ) (F : Finset R) (hF : ∀ r, D r ≤ m → r ∈ F) :
    d * finrank (ZMod p) (A ⧸ J p P m) ≤ finrank (ZMod p) (A ⧸ J p P (m + 1)) +
      ∑ r ∈ F, if D r ≤ m then finrank (ZMod p) (A ⧸ J p P (m + 1 - (D r).toNat)) else 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Phi p y m)
  have h2 : finrank (ZMod p) ((Fin d → A) ⧸ Jpi p P d m) = d * finrank (ZMod p) (A ⧸ J p P m) := by
    have e := (Submodule.quotientPi (fun _ : Fin d => J p P m)).finrank_eq
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at e
    exact e
  have h3 : finrank (ZMod p) (LinearMap.range (Phi p y m)) ≤
      finrank (ZMod p) (A ⧸ J p P (m + 1)) := Submodule.finrank_le _
  have h4 : finrank (ZMod p) (LinearMap.ker (Phi p y m)) ≤
      ∑ r ∈ F.filter (fun r => D r ≤ m), finrank (ZMod p) (A ⧸ J p P (m + 1 - (D r).toNat)) := by
    refine (Submodule.finrank_mono (ker_Phi_le p y D ψ hy hψ hex m F hF)).trans
      ((finrank_sup_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_)))
    exact finrank_range_le_of_le_ker _ _
      (J_le_ker_rmul p D ψ hD hψ m r (Finset.mem_filter.mp hr).2)
  rw [Finset.sum_filter] at h4
  rw [h2] at h1
  rw [← h1]
  exact Nat.add_le_add h3 h4

end Count

end PaperIII.P23.GS.DimAlg
