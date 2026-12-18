import P23.EJZ.Spec
import P23.EJZ.ArrAlg

/-!
# Subspace-arrangement bound from the complete-graph theorem

`arr_of_cg`: the complete-graph theorem `CGProp` (for every complex Hilbert space) implies the
subspace-arrangement bound `ArrProp n ε` whenever `0 ≤ ε` and `ε (n - 1) < 1`
(`FORMALIZATION.md` §5). The constant is `κ = kap ε (n - 1)` (`κ = 1` for
`n = 0`), see `P23/EJZ/ArrAlg.lean`; it depends only on `n` and `ε`.
-/

namespace PaperIII.P23.EJZ

open scoped InnerProductSpace

section Arrangement

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {α : Type} [DecidableEq α]

/-- `V_J = ⨅_{j ∈ J} V_j`. -/
noncomputable def VJ (Vs : α → Submodule ℂ V) (J : Finset α) : Submodule ℂ V := ⨅ j ∈ J, Vs j

omit [DecidableEq α] in
lemma mem_VJ {Vs : α → Submodule ℂ V} {J : Finset α} {x : V} :
    x ∈ VJ Vs J ↔ ∀ j ∈ J, x ∈ Vs j := by
  simp only [VJ, Submodule.mem_iInf]

omit [DecidableEq α] in
lemma VJ_anti {Vs : α → Submodule ℂ V} {J J' : Finset α} (h : J ⊆ J') : VJ Vs J' ≤ VJ Vs J :=
  fun _ hx => mem_VJ.mpr fun j hj => mem_VJ.mp hx j (h hj)

omit [DecidableEq α] in
lemma VJ_closed {Vs : α → Submodule ℂ V} (hcl : ∀ i, IsClosed (Vs i : Set V)) (J : Finset α) :
    IsClosed (VJ Vs J : Set V) := by
  have h : (VJ Vs J : Set V) = ⋂ j, ⋂ (_ : j ∈ J), (Vs j : Set V) := by
    ext x
    simp only [SetLike.mem_coe, mem_VJ, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => hcl j

omit [DecidableEq α] in
lemma VJ_hasOP [CompleteSpace V] {Vs : α → Submodule ℂ V} (hcl : ∀ i, IsClosed (Vs i : Set V))
    (J : Finset α) : (VJ Vs J).HasOrthogonalProjection := by
  have : CompleteSpace (VJ Vs J) := (VJ_closed hcl J).completeSpace_coe
  infer_instance

omit [DecidableEq α] in
lemma VJ_singleton (Vs : α → Submodule ℂ V) (j : α) : VJ Vs {j} = Vs j := by
  simp only [VJ, Finset.iInf_singleton]

lemma VJ_pair (Vs : α → Submodule ℂ V) (i j : α) : VJ Vs {i, j} = Vs i ⊓ Vs j := by
  simp only [VJ, Finset.iInf_insert, Finset.iInf_singleton]

/-- If `K ≤ L`, `c ⟂ K` and `c ⟂ L ⊓ Kᗮ`, then `c ⟂ L`. -/
lemma mem_orth_of_mem_orth_inf {K L : Submodule ℂ V} [K.HasOrthogonalProjection] (hKL : K ≤ L)
    {c : V} (h1 : c ∈ Kᗮ) (h2 : c ∈ (L ⊓ Kᗮ)ᗮ) : c ∈ Lᗮ := by
  rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hKL, ← Submodule.inf_orthogonal]
  rw [inf_comm] at h2
  exact Submodule.mem_inf.mpr ⟨h1, h2⟩

lemma sum_sum_erase (J : Finset α) (f : α → ℝ) :
    ∑ k ∈ J, ∑ j ∈ J.erase k, f j = ((J.card : ℝ) - 1) * ∑ j ∈ J, f j := by
  have h1 : ∀ k ∈ J, ∑ j ∈ J.erase k, f j = ∑ j ∈ J, f j - f k := fun k hk =>
    Finset.sum_erase_eq_sub hk
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Statement `P(J)` of the induction with constant `s`. -/
def PJ (Vs : α → Submodule ℂ V) (J : Finset α) (s : ℝ) : Prop :=
  ∀ c : α → V, (∀ z ∈ J, c z ∈ VJ Vs (J.erase z) ⊓ (VJ Vs J)ᗮ) →
    ‖∑ z ∈ J, c z‖ ^ 2 ≤ s * ∑ z ∈ J, ‖c z‖ ^ 2

/-- Base case `|J| = 2` of `P(J)`, from the pairwise hypothesis. -/
lemma PJ_two {Vs : α → Submodule ℂ V} {ε : ℝ} (h0 : 0 ≤ ε)
    (hpair : ∀ i j, i ≠ j → ∀ v ∈ Vs i, ∀ w ∈ Vs j, v ∈ (Vs i ⊓ Vs j)ᗮ → w ∈ (Vs i ⊓ Vs j)ᗮ →
      ‖⟪v, w⟫_ℂ‖ ≤ ε * ‖v‖ * ‖w‖)
    {J : Finset α} (hJ : J.card = 2) : PJ Vs J (1 + ε) := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hJ
  intro c hc
  have hEi : ({i, j} : Finset α).erase i = {j} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hx' | hx'⟩
      · exact absurd hx' hx
      · exact hx'
    · rintro rfl
      exact ⟨Ne.symm hij, Or.inr rfl⟩
  have hEj : ({i, j} : Finset α).erase j = {i} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hx' | hx'⟩
      · exact hx'
      · exact absurd hx' hx
    · rintro rfl
      exact ⟨hij, Or.inl rfl⟩
  have hci := hc i (by simp)
  have hcj := hc j (by simp)
  rw [hEi, VJ_singleton, VJ_pair] at hci
  rw [hEj, VJ_singleton, VJ_pair] at hcj
  obtain ⟨hci1, hci2⟩ := Submodule.mem_inf.mp hci
  obtain ⟨hcj1, hcj2⟩ := Submodule.mem_inf.mp hcj
  have hin : ‖⟪c j, c i⟫_ℂ‖ ≤ ε * ‖c j‖ * ‖c i‖ := hpair i j hij (c j) hcj1 (c i) hci1 hcj2 hci2
  have hre : RCLike.re ⟪c i, c j⟫_ℂ ≤ ε * ‖c j‖ * ‖c i‖ :=
    calc RCLike.re ⟪c i, c j⟫_ℂ ≤ ‖⟪c i, c j⟫_ℂ‖ := RCLike.re_le_norm _
      _ = ‖⟪c j, c i⟫_ℂ‖ := norm_inner_symm _ _
      _ ≤ ε * ‖c j‖ * ‖c i‖ := hin
  rw [Finset.sum_pair hij, Finset.sum_pair hij, norm_add_sq (𝕜 := ℂ)]
  nlinarith [mul_nonneg h0 (sq_nonneg (‖c i‖ - ‖c j‖))]

/-- CG data `A'_y = V_{J∖y} ⊓ (V_J)ᗮ`. -/
noncomputable def cgA (Vs : α → Submodule ℂ V) (J : Finset α) (y : J) : Submodule ℂ V :=
  VJ Vs (J.erase y) ⊓ (VJ Vs J)ᗮ

/-- CG data `E'_yz = V_{J∖{y,z}} ⊓ (V_J)ᗮ`. -/
noncomputable def cgE (Vs : α → Submodule ℂ V) (J : Finset α) (y z : J) : Submodule ℂ V :=
  VJ Vs ((J.erase y).erase z) ⊓ (VJ Vs J)ᗮ

/-- Induction step `|J| = m + 3` of `P(J)`, via the complete-graph theorem on `ι = ↥J`. -/
lemma PJ_step [CompleteSpace V] (hCG : CGProp V) {Vs : α → Submodule ℂ V}
    (hcl : ∀ i, IsClosed (Vs i : Set V)) {ε : ℝ} (h0 : 0 ≤ ε) {m : ℕ} {J : Finset α}
    (hJ : J.card = m + 3) (hε : ε * ((m : ℝ) + 2) < 1)
    (ih : ∀ J' : Finset α, J'.card = m + 2 → PJ Vs J' (sig ε m)) :
    PJ Vs J (sig ε (m + 1)) := by
  intro c hc
  have : (VJ Vs J).HasOrthogonalProjection := VJ_hasOP hcl J
  have hε1 : ε * ((m : ℝ) + 1) < 1 := by nlinarith
  have hcard : Fintype.card J = m + 3 := by rw [Fintype.card_coe]; exact hJ
  have h3 : 3 ≤ Fintype.card J := by omega
  have hAcl : ∀ y, IsClosed (cgA Vs J y : Set V) := by
    intro y
    show IsClosed ((VJ Vs (J.erase y) ⊓ (VJ Vs J)ᗮ : Submodule ℂ V) : Set V)
    rw [Submodule.coe_inf]
    exact (VJ_closed hcl _).inter (Submodule.isClosed_orthogonal _)
  have hAE : ∀ y z, y ≠ z → cgA Vs J y ≤ cgE Vs J y z ∧ cgA Vs J z ≤ cgE Vs J y z := by
    intro y z _
    refine ⟨inf_le_inf_right _ (VJ_anti (Finset.erase_subset _ _)),
      inf_le_inf_right _ (VJ_anti ?_)⟩
    rw [Finset.erase_right_comm]
    exact Finset.erase_subset _ _
  have hAbot : (⨅ y, cgA Vs J y) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hJ1 : 1 < J.card := by omega
    have hxJ : x ∈ VJ Vs J := by
      rw [mem_VJ]
      intro j hj
      obtain ⟨y, hy, hyj⟩ := Finset.exists_mem_ne hJ1 j
      have h1 := (Submodule.mem_inf.mp (hx ⟨y, hy⟩)).1
      exact mem_VJ.mp h1 j (Finset.mem_erase.mpr ⟨Ne.symm hyj, hj⟩)
    obtain ⟨y0, hy0⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
    have hxJ' : x ∈ (VJ Vs J)ᗮ := (Submodule.mem_inf.mp (hx ⟨y0, hy0⟩)).2
    have hx0 : x ∈ VJ Vs J ⊓ (VJ Vs J)ᗮ := Submodule.mem_inf.mpr ⟨hxJ, hxJ'⟩
    rwa [Submodule.inf_orthogonal_eq_bot] at hx0
  have hloc : ∀ (y : J) (c' : J → V), (∀ z, z ≠ y → c' z ∈ cgE Vs J y z ⊓ (cgA Vs J y)ᗮ) →
      ‖∑ z ∈ Finset.univ.erase y, c' z‖ ^ 2 ≤
        sig ε m / ((m : ℝ) + 2) * ((Fintype.card J : ℝ) - 1) *
          ∑ z ∈ Finset.univ.erase y, ‖c' z‖ ^ 2 := by
    intro y c' hc'
    let d : α → V := fun x => if h : x ∈ J then c' ⟨x, h⟩ else 0
    have hd : ∀ z : J, d z = c' z := fun z => dite_eq_left z.2
    have hs1 : ∑ z ∈ Finset.univ.erase y, c' z = ∑ x ∈ J.erase y, d x := by
      rw [← Finset.sum_erase_attach d y, Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun z _ => (hd z).symm
    have hs2 : ∑ z ∈ Finset.univ.erase y, ‖c' z‖ ^ 2 = ∑ x ∈ J.erase y, ‖d x‖ ^ 2 := by
      rw [← Finset.sum_erase_attach (fun x => ‖d x‖ ^ 2) y, Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun z _ => by rw [hd z]
    have hcy : (J.erase y).card = m + 2 := by
      have := Finset.card_erase_of_mem y.2
      omega
    have hdmem : ∀ x ∈ J.erase y,
        d x ∈ VJ Vs ((J.erase y).erase x) ⊓ (VJ Vs (J.erase y))ᗮ := by
      intro x hx
      obtain ⟨hxy, hxJ⟩ := Finset.mem_erase.mp hx
      have hne : (⟨x, hxJ⟩ : J) ≠ y := fun h => hxy (congrArg Subtype.val h)
      obtain ⟨hE, hA⟩ := Submodule.mem_inf.mp (hc' ⟨x, hxJ⟩ hne)
      obtain ⟨hE1, hE2⟩ := Submodule.mem_inf.mp hE
      have hdx : d x = c' ⟨x, hxJ⟩ := dite_eq_left hxJ
      rw [hdx]
      exact Submodule.mem_inf.mpr
        ⟨hE1, mem_orth_of_mem_orth_inf (VJ_anti (Finset.erase_subset _ _)) hE2 hA⟩
    have hP := ih (J.erase y) hcy d hdmem
    rw [hs1, hs2, hcard]
    have e : ((m + 3 : ℕ) : ℝ) - 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [e, rho_mul]
    exact hP
  have hρ0 : 0 ≤ sig ε m / ((m : ℝ) + 2) := rho_nonneg h0 hε1
  have hρ1 : sig ε m / ((m : ℝ) + 2) < 1 := rho_lt_one h0 hε1
  have hb : ∀ y : J, c y ∈ cgA Vs J y := fun y => hc y y.2
  have key : ‖∑ y : J, c y‖ ^ 2 ≤
      sig ε m / ((m : ℝ) + 2) * ((Fintype.card J : ℝ) - 2) / (1 - sig ε m / ((m : ℝ) + 2)) *
        ∑ y : J, ‖c y‖ ^ 2 :=
    hCG (cgA Vs J) (cgE Vs J) h3 hAcl hAE hAbot _ hρ0 hρ1 hloc (fun y => c y) hb
  have e1 : ∑ y : J, c y = ∑ z ∈ J, c z := Finset.sum_coe_sort J c
  have e2 : ∑ y : J, ‖c y‖ ^ 2 = ∑ z ∈ J, ‖c z‖ ^ 2 :=
    Finset.sum_coe_sort J (fun z => ‖c z‖ ^ 2)
  have e3 : ((m + 3 : ℕ) : ℝ) - 2 = (m : ℝ) + 1 := by push_cast; ring
  rw [e1, e2, hcard, e3, rho_ratio h0 hε] at key
  exact key

/-- `P(J)` for all `|J| = m + 2` with constant `sig ε m = M ρ_M`. -/
theorem PJ_all [CompleteSpace V] (hCG : CGProp V) {Vs : α → Submodule ℂ V}
    (hcl : ∀ i, IsClosed (Vs i : Set V)) {ε : ℝ} (h0 : 0 ≤ ε)
    (hpair : ∀ i j, i ≠ j → ∀ v ∈ Vs i, ∀ w ∈ Vs j, v ∈ (Vs i ⊓ Vs j)ᗮ → w ∈ (Vs i ⊓ Vs j)ᗮ →
      ‖⟪v, w⟫_ℂ‖ ≤ ε * ‖v‖ * ‖w‖) :
    ∀ m : ℕ, ∀ J : Finset α, J.card = m + 2 → ε * ((m : ℝ) + 1) < 1 → PJ Vs J (sig ε m) := by
  intro m
  induction m with
  | zero =>
    intro J hJ _
    rw [sig_zero]
    exact PJ_two h0 hpair (by omega)
  | succ m ih =>
    intro J hJ hε
    have hε' : ε * ((m : ℝ) + 2) < 1 := by push_cast at hε; linarith
    exact PJ_step hCG hcl h0 (by omega) hε' fun J' hJ' => ih J' hJ' (by nlinarith)

/-- Kazhdan recursion `K(J)` (section 2c): for `|J| = m + 1` and `v ⟂ V_J`,
`κ_{m+1} ‖v‖² ≤ Σ_{j ∈ J} ‖v - P_j v‖²`. -/
theorem K_all [CompleteSpace V] (hCG : CGProp V) {Vs : α → Submodule ℂ V}
    (hcl : ∀ i, IsClosed (Vs i : Set V)) [∀ j, (Vs j).HasOrthogonalProjection] {ε : ℝ}
    (h0 : 0 ≤ ε)
    (hpair : ∀ i j, i ≠ j → ∀ v ∈ Vs i, ∀ w ∈ Vs j, v ∈ (Vs i ⊓ Vs j)ᗮ → w ∈ (Vs i ⊓ Vs j)ᗮ →
      ‖⟪v, w⟫_ℂ‖ ≤ ε * ‖v‖ * ‖w‖) :
    ∀ m : ℕ, ∀ J : Finset α, J.card = m + 1 → ε * (m : ℝ) < 1 →
      ∀ v ∈ (VJ Vs J)ᗮ, kap ε m * ‖v‖ ^ 2 ≤ ∑ j ∈ J, ‖v - (Vs j).starProjection v‖ ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro J hJ _ v hv
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hJ
    rw [VJ_singleton] at hv
    rw [Finset.sum_singleton, (Submodule.starProjection_apply_eq_zero_iff (Vs j)).mpr hv,
      sub_zero, kap_zero, one_mul]
  | succ m ih =>
    intro J hJ hε v hv
    have hε1 : ε * ((m : ℝ) + 1) < 1 := by push_cast at hε; exact hε
    have hεm : ε * (m : ℝ) < 1 := by nlinarith
    have hJ2 : J.card = m + 2 := by omega
    have hPJ : PJ Vs J (sig ε m) := PJ_all hCG hcl h0 hpair m J hJ2 hε1
    have hOP : ∀ J' : Finset α, (VJ Vs J').HasOrthogonalProjection := fun J' => VJ_hasOP hcl J'
    let a : α → V := fun k => (VJ Vs (J.erase k)).starProjection v
    let b : α → V := fun k => v - a k
    have hb_perp : ∀ k, b k ∈ (VJ Vs (J.erase k))ᗮ := fun k =>
      Submodule.sub_starProjection_mem_orthogonal v
    have ha_mem : ∀ k, a k ∈ VJ Vs (J.erase k) := fun k =>
      Submodule.starProjection_apply_mem _ v
    have hab : ∀ k, ⟪a k, b k⟫_ℂ = 0 := fun k =>
      (Submodule.mem_orthogonal _ _).mp (hb_perp k) (a k) (ha_mem k)
    have hv_eq : ∀ k, a k + b k = v := fun k => add_sub_cancel (a k) v
    have ha_perp : ∀ k ∈ J, a k ∈ (VJ Vs J)ᗮ := by
      intro k hk
      have h1 : b k ∈ (VJ Vs J)ᗮ :=
        Submodule.orthogonal_le (VJ_anti (Finset.erase_subset k J)) (hb_perp k)
      have h2 : a k = v - b k := (sub_sub_cancel v (a k)).symm
      rw [h2]
      exact sub_mem hv h1
    have hPa := hPJ a (fun k hk => Submodule.mem_inf.mpr ⟨ha_mem k, ha_perp k hk⟩)
    have hre : ∀ k, RCLike.re ⟪a k, v⟫_ℂ = ‖a k‖ ^ 2 := by
      intro k
      have h1 : ⟪a k, v⟫_ℂ = ⟪a k, a k⟫_ℂ + ⟪a k, b k⟫_ℂ := by
        rw [← inner_add_right, hv_eq k]
      rw [h1, hab k, add_zero, inner_self_eq_norm_sq]
    have hS : ∑ k ∈ J, ‖a k‖ ^ 2 ≤ ‖∑ k ∈ J, a k‖ * ‖v‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) (∑ k ∈ J, a k) v
      have h2 : RCLike.re ⟪∑ k ∈ J, a k, v⟫_ℂ = ∑ k ∈ J, ‖a k‖ ^ 2 := by
        rw [sum_inner, map_sum]
        exact Finset.sum_congr rfl fun k _ => hre k
      rw [← h2]
      exact (RCLike.re_le_norm _).trans h
    have hσ0 : 0 ≤ sig ε m := sig_nonneg h0 hε1
    have hSle : ∑ k ∈ J, ‖a k‖ ^ 2 ≤ sig ε m * ‖v‖ ^ 2 := by
      have hS0 : 0 ≤ ∑ k ∈ J, ‖a k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
      have h1 : (∑ k ∈ J, ‖a k‖ ^ 2) ^ 2 ≤ sig ε m * (∑ k ∈ J, ‖a k‖ ^ 2) * ‖v‖ ^ 2 := by
        have h2 : (∑ k ∈ J, ‖a k‖ ^ 2) ^ 2 ≤ (‖∑ k ∈ J, a k‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ hS0 hS 2
        have h3 := mul_le_mul_of_nonneg_right hPa (sq_nonneg ‖v‖)
        nlinarith
      rcases hS0.eq_or_lt with h | h
      · rw [← h]
        exact mul_nonneg hσ0 (sq_nonneg _)
      · nlinarith
    have hbnorm : ∀ k, ‖b k‖ ^ 2 = ‖v‖ ^ 2 - ‖a k‖ ^ 2 := by
      intro k
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (a k) (b k) (hab k)
      rw [hv_eq k] at h
      nlinarith [h]
    have hQ : ∀ k, ∀ j ∈ J.erase k,
        b k - (Vs j).starProjection (b k) = v - (Vs j).starProjection v := by
      intro k j hj
      have haj : a k ∈ Vs j := mem_VJ.mp (ha_mem k) j hj
      have hb' : b k = v - a k := rfl
      rw [hb', map_sub, Submodule.starProjection_eq_self_iff.mpr haj]
      abel
    have hK : ∀ k ∈ J,
        kap ε m * ‖b k‖ ^ 2 ≤ ∑ j ∈ J.erase k, ‖v - (Vs j).starProjection v‖ ^ 2 := by
      intro k hk
      have hc : (J.erase k).card = m + 1 := by
        have := Finset.card_erase_of_mem hk
        omega
      calc kap ε m * ‖b k‖ ^ 2
          ≤ ∑ j ∈ J.erase k, ‖b k - (Vs j).starProjection (b k)‖ ^ 2 :=
            ih (J.erase k) hc hεm (b k) (hb_perp k)
        _ = ∑ j ∈ J.erase k, ‖v - (Vs j).starProjection v‖ ^ 2 :=
            Finset.sum_congr rfl fun j hj => by rw [hQ k j hj]
    have hcardR : ((J.card : ℕ) : ℝ) = (m : ℝ) + 2 := by exact_mod_cast hJ2
    have hsumb : ∑ k ∈ J, ‖b k‖ ^ 2 = ((m : ℝ) + 2) * ‖v‖ ^ 2 - ∑ k ∈ J, ‖a k‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun k _ => hbnorm k, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hcardR]
    have hsumK : kap ε m * ∑ k ∈ J, ‖b k‖ ^ 2 ≤
        ((J.card : ℝ) - 1) * ∑ j ∈ J, ‖v - (Vs j).starProjection v‖ ^ 2 := by
      rw [Finset.mul_sum, ← sum_sum_erase]
      exact Finset.sum_le_sum hK
    rw [hcardR, hsumb] at hsumK
    have hkap0 : 0 ≤ kap ε m := (kap_pos h0 m hεm).le
    rw [kap_succ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hkap0 (sub_nonneg.mpr hSle)]

end Arrangement

theorem arr_of_cg
    (hCG : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V], CGProp V)
    (n : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h : ε * ((n : ℝ) - 1) < 1) : ArrProp n ε := by
  cases n with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro V _ _ _ Vs _ _ v hv
    have htop : (⨅ i, Vs i) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      rw [Submodule.mem_iInf]
      intro i
      exact i.elim0
    rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv
    subst hv
    simp
  | succ n =>
    have hn : ε * (n : ℝ) < 1 := by
      have h' := h
      push_cast at h'
      linarith
    refine ⟨kap ε n, kap_pos h0 n hn, ?_⟩
    intro V _ _ _ Vs hcl hpair v hv
    have hOP : ∀ j, (Vs j).HasOrthogonalProjection := fun j => by
      have : CompleteSpace (Vs j) := (hcl j).completeSpace_coe
      infer_instance
    have hVJ : VJ Vs Finset.univ = ⨅ i, Vs i := by
      simp only [VJ, Finset.mem_univ, iInf_true]
    have hK := K_all (hCG V) hcl h0 hpair n Finset.univ (by simp) hn v (by rw [hVJ]; exact hv)
    refine hK.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm]

end PaperIII.P23.EJZ
