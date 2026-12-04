import ThmA.Nilpotent

/-!
# Lemma `lem:nilpotent` for any commutator convention

The paper does not fix the convention for `[a, b]`. The lemma is proved here for any bracket
that is natural under homomorphisms and vanishes exactly on commuting pairs. This covers both
`⁅a, b⁆ = a b a⁻¹ b⁻¹` (Mathlib, `convMathlib`) and `[a, b] = a⁻¹ b⁻¹ a b` (`convInv`).
-/

namespace ThmA

universe u

open Subgroup

open scoped commutatorElement

/-- A commutator convention: a bracket on every group (in a fixed universe) that is preserved by
homomorphisms and equals `1` exactly on commuting pairs. -/
structure CommConv where
  /-- the bracket -/
  br : ∀ {G : Type u} [Group G], G → G → G
  /-- homomorphisms preserve the bracket -/
  map_br : ∀ {G G' : Type u} [Group G] [Group G'] (f : G →* G') (a b : G),
    f (br a b) = br (f a) (f b)
  /-- the bracket is trivial exactly on commuting pairs -/
  br_eq_one_iff : ∀ {G : Type u} [Group G] (a b : G), br a b = 1 ↔ a * b = b * a

namespace CommConv

variable (c : CommConv.{u})

/-- Left-normed commutator `[t 0, …, t k]` for the convention `c`. -/
def leftComm {G : Type u} [Group G] : {k : ℕ} → (Fin (k + 1) → G) → G
  | 0, t => t 0
  | k + 1, t => c.br (leftComm (Fin.init t)) (t (Fin.last (k + 1)))

/-- Left-normed commutator of a tuple of arbitrary length `m` (`1` for `m = 0`, never used). -/
def leftComm' {G : Type u} [Group G] : {m : ℕ} → (Fin m → G) → G
  | 0, _ => 1
  | _ + 1, t => c.leftComm t

theorem leftComm_snoc {G : Type u} [Group G] {k : ℕ} (t : Fin (k + 1) → G) (s : G) :
    c.leftComm (Fin.snoc t s : Fin (k + 2) → G) = c.br (c.leftComm t) s := by
  show c.br (c.leftComm (Fin.init (Fin.snoc t s : Fin (k + 2) → G)))
      ((Fin.snoc t s : Fin (k + 2) → G) (Fin.last (k + 1))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem map_leftComm {G G' : Type u} [Group G] [Group G'] (f : G →* G') :
    ∀ {k : ℕ} (t : Fin (k + 1) → G), f (c.leftComm t) = c.leftComm (f ∘ t)
  | 0, _ => rfl
  | k + 1, t => by
      show f (c.br (c.leftComm (Fin.init t)) (t (Fin.last (k + 1))))
        = c.br (c.leftComm (Fin.init (f ∘ t))) ((f ∘ t) (Fin.last (k + 1)))
      rw [c.map_br, map_leftComm f (Fin.init t)]
      rfl

theorem leftComm_mem_center {H : Type u} [Group H] {T : Set H} (hT : closure T = ⊤) {k : ℕ}
    (h : ∀ t : Fin (k + 2) → H, (∀ i, t i ∈ T) → c.leftComm t = 1)
    (t : Fin (k + 1) → H) (ht : ∀ i, t i ∈ T) : c.leftComm t ∈ center H := by
  apply mem_center_of_commute_generators hT
  intro s hs
  have := h (Fin.snoc t s) (by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hs
    · simpa using ht j)
  rw [leftComm_snoc, c.br_eq_one_iff] at this
  exact this.symm

theorem quotient_center_hyp {H : Type u} [Group H] {T : Set H} (hT : closure T = ⊤) {k : ℕ}
    (h : ∀ t : Fin (k + 2) → H, (∀ i, t i ∈ T) → c.leftComm t = 1) :
    closure (QuotientGroup.mk' (center H) '' T) = ⊤ ∧
    ∀ t' : Fin (k + 1) → H ⧸ center H, (∀ i, t' i ∈ QuotientGroup.mk' (center H) '' T) →
      c.leftComm t' = 1 := by
  have hsurj : Function.Surjective (QuotientGroup.mk' (center H)) :=
    QuotientGroup.mk'_surjective _
  refine ⟨?_, ?_⟩
  · rw [← MonoidHom.map_closure, hT, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr hsurj]
  · intro t' ht'
    choose t ht hπt using ht'
    have : t' = QuotientGroup.mk' (center H) ∘ t := funext fun i => (hπt i).symm
    rw [this, ← c.map_leftComm, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact c.leftComm_mem_center hT h t ht

theorem subsingleton_of_leftComm_zero {H : Type u} [Group H] {T : Set H} (hT : closure T = ⊤)
    (h : ∀ t : Fin 1 → H, (∀ i, t i ∈ T) → c.leftComm t = 1) : Subsingleton H := by
  have hT1 : T ⊆ {1} := fun s hs => by
    have := h (fun _ => s) (fun _ => hs)
    simpa [leftComm] using this
  have hbot : (⊤ : Subgroup H) = ⊥ := by rw [← hT]; exact closure_eq_bot_iff.mpr hT1
  exact Subgroup.subsingleton_iff.mp (subsingleton_iff_bot_eq_top.mp hbot.symm)

theorem nilpotent_of_leftComm_eq_one (k : ℕ) :
    ∀ (H : Type u) [Group H] (T : Set H), closure T = ⊤ →
      (∀ t : Fin (k + 1) → H, (∀ i, t i ∈ T) → c.leftComm t = 1) →
      Group.IsNilpotent H ∧ Group.nilpotencyClass H < k + 1 := by
  induction k with
  | zero =>
    intro H _ T hT h
    have hsub : Subsingleton H := c.subsingleton_of_leftComm_zero hT h
    have hbot : (⊥ : Subgroup H) = ⊤ :=
      subsingleton_iff_bot_eq_top.mpr (Subgroup.subsingleton_iff.mpr hsub)
    have hnil : Group.IsNilpotent H := ⟨⟨0, by rw [upperCentralSeries_zero, hbot]⟩⟩
    refine ⟨hnil, ?_⟩
    have := (Group.nilpotencyClass_zero_iff_subsingleton (G := H)).mpr hsub
    omega
  | succ k ih =>
    intro H _ T hT h
    obtain ⟨hT', h'⟩ := c.quotient_center_hyp hT h
    obtain ⟨hnilQ, hclQ⟩ := ih (H ⧸ center H) _ hT' h'
    have hker : (QuotientGroup.mk' (center H)).ker ≤ center H := by
      rw [QuotientGroup.ker_mk']
    have hnil : Group.IsNilpotent H := isNilpotent_of_ker_le_center _ hker
    refine ⟨hnil, ?_⟩
    have := Group.nilpotencyClass_le_of_ker_le_center _ hker
    omega

open scoped IsMulCommutative in
theorem finite_of_leftComm_eq_one (k : ℕ) :
    ∀ (H : Type u) [Group H] (T : Set H), closure T = ⊤ → T.Finite → IsMulTorsion H →
      (∀ t : Fin (k + 1) → H, (∀ i, t i ∈ T) → c.leftComm t = 1) → Finite H := by
  induction k with
  | zero =>
    intro H _ T hT _ _ h
    have hsub : Subsingleton H := c.subsingleton_of_leftComm_zero hT h
    infer_instance
  | succ k ih =>
    intro H _ T hT hTfin htor h
    obtain ⟨hT', h'⟩ := c.quotient_center_hyp hT h
    have hsurj : Function.Surjective (QuotientGroup.mk' (center H)) :=
      QuotientGroup.mk'_surjective _
    have hQfin : Finite (H ⧸ center H) :=
      ih (H ⧸ center H) _ hT' (hTfin.image _) (htor.of_surjective hsurj) h'
    have : (center H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : Group.FG H := Group.fg_iff.mpr ⟨T, hT, hTfin⟩
    have : Group.FG (center H) := inferInstance
    have hZfin : Finite (center H) :=
      CommGroup.finite_of_fg_isMulTorsion _ (htor.subgroup (center H))
    exact (Subgroup.finite_iff_finite_and_finiteIndex (H := center H)).mpr ⟨hZfin, inferInstance⟩

/-- **Lemma `lem:nilpotent` (both parts) for the commutator convention `c`.** -/
theorem lemma_nilpotent (H : Type u) [Group H] (T : Set H) (hT : closure T = ⊤) (m : ℕ)
    (hm : 1 ≤ m) (h : ∀ t : Fin m → H, (∀ i, t i ∈ T) → c.leftComm' t = 1) :
    (Group.IsNilpotent H ∧ Group.nilpotencyClass H < m) ∧
      (T.Finite → IsMulTorsion H → Finite H) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨c.nilpotent_of_leftComm_eq_one k H T hT h,
    fun hTfin htor => c.finite_of_leftComm_eq_one k H T hT hTfin htor h⟩

end CommConv

/-- Mathlib's convention `⁅a, b⁆ = a b a⁻¹ b⁻¹`. -/
def convMathlib : CommConv.{u} where
  br a b := ⁅a, b⁆
  map_br f a b := map_commutatorElement f a b
  br_eq_one_iff _ _ := commutatorElement_eq_one_iff_mul_comm

/-- The convention `[a, b] = a⁻¹ b⁻¹ a b`. -/
def convInv : CommConv.{u} where
  br a b := a⁻¹ * b⁻¹ * a * b
  map_br f a b := by simp only [map_mul, map_inv]
  br_eq_one_iff a b := by
    rw [show a⁻¹ * b⁻¹ * a * b = (b * a)⁻¹ * (a * b) by group, inv_mul_eq_one, eq_comm]

/-- `convMathlib.leftComm` is the `leftComm` of `Nilpotent.lean`. -/
theorem convMathlib_leftComm {G : Type u} [Group G] :
    ∀ {k : ℕ} (t : Fin (k + 1) → G), convMathlib.leftComm t = leftComm t
  | 0, _ => rfl
  | k + 1, t => by
      show ⁅convMathlib.leftComm (Fin.init t), t (Fin.last (k + 1))⁆ = _
      rw [convMathlib_leftComm (Fin.init t)]
      rfl

/-- Sanity check: with `convInv`, `[a, b, c] = [[a, b], c]` where `[x, y] = x⁻¹ y⁻¹ x y`. -/
example {G : Type u} [Group G] (a b c : G) :
    convInv.leftComm ![a, b, c] = (a⁻¹ * b⁻¹ * a * b)⁻¹ * c⁻¹ * (a⁻¹ * b⁻¹ * a * b) * c := rfl

/-- **Lemma `lem:nilpotent` with the convention `[a, b] = a⁻¹ b⁻¹ a b`.** -/
theorem lemma_nilpotent_convInv (H : Type u) [Group H] (T : Set H) (hT : closure T = ⊤)
    (m : ℕ) (hm : 1 ≤ m) (h : ∀ t : Fin m → H, (∀ i, t i ∈ T) → convInv.leftComm' t = 1) :
    (Group.IsNilpotent H ∧ Group.nilpotencyClass H < m) ∧
      (T.Finite → IsMulTorsion H → Finite H) :=
  convInv.lemma_nilpotent H T hT m hm h

end ThmA
