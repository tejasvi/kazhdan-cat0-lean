import PaperIII.Hypotheses.Aprime
/-!
# Discharging (S6) `H_P2_kernel`: kernels of reductions of Steinberg groups

`H_P2_kernel` (Paper III, main.tex (S6), cited from [OpenAIrf, proof of Lemma 6.3]): for every
ring `B : Type`, two-sided ideal `I` and `n ≥ 3`, the kernel of `St_n(B) → St_n(B/I)` is the
normal closure of the roots `x_ij(a)`, `a ∈ I`.

Proof (the Steinberg presentation; it works for every `n`): the roots with entries in `I` lie in
the kernel, which is normal. Conversely, choosing a lift `ā ↦ a` of every element of `B/I`, the
assignment `x_ij(ā) ↦ [x_ij(a)]` respects the Steinberg relations modulo the normal closure `N`
(two lifts differ by an element of `I`), so it defines `ψ : St_n(B/I) → St_n(B)/N`, and
`ψ ∘ St.map = mk`. Hence an element of the kernel maps to `1` in `St_n(B)/N`.
-/

namespace PaperIII.P23

open scoped commutatorElement

section Kernel

variable {B : Type*} [Ring B] (I : TwoSidedIdeal B) (n : ℕ)

/-- The roots `x_ij(a)` with `a ∈ I`. -/
def rootsIn : Set (St n B) :=
  {g | ∃ (i j : Fin n) (h : i ≠ j) (a : B), a ∈ I ∧ g = St.x h a}

/-- Their normal closure. -/
abbrev rootsNC : Subgroup (St n B) := Subgroup.normalClosure (rootsIn I n)

variable {I n}

theorem mk'_eq_iff (a b : B) : I.ringCon.mk' a = I.ringCon.mk' b ↔ a - b ∈ I := by
  rw [RingCon.coe_mk']
  exact (RingCon.eq _).trans (TwoSidedIdeal.rel_iff _ _ _)

theorem mk'_eq_zero_iff (a : B) : I.ringCon.mk' a = 0 ↔ a ∈ I := by
  rw [← map_zero I.ringCon.mk', mk'_eq_iff, sub_zero]

/-- A chosen lift of an element of `B/I`. -/
noncomputable def lift (b : I.ringCon.Quotient) : B := Quotient.out b

theorem mk'_lift (b : I.ringCon.Quotient) : I.ringCon.mk' (lift b) = b := by
  rw [RingCon.coe_mk']
  exact Quotient.out_eq b

/-- Roots whose entries differ by an element of `I` agree modulo `rootsNC`. -/
theorem mk_x_eq_of_sub_mem {i j : Fin n} (h : i ≠ j) {u v : B} (huv : u - v ∈ I) :
    (QuotientGroup.mk (St.x h u) : St n B ⧸ rootsNC I n) = QuotientGroup.mk (St.x h v) := by
  rw [QuotientGroup.eq]
  have e : (St.x h u)⁻¹ * St.x h v = St.x h (-(u - v)) := by
    rw [← St.x_neg, St.x_mul]; congr 1; abel
  rw [e]
  exact Subgroup.subset_normalClosure ⟨i, j, h, _, I.neg_mem huv, rfl⟩

/-- The generators of `St_n(B/I)`, sent to the classes of the roots of chosen lifts. -/
noncomputable def liftGen (g : OffDiag n × I.ringCon.Quotient) : St n B ⧸ rootsNC I n :=
  QuotientGroup.mk (St.x g.1.2 (lift g.2))

theorem liftGen_rels : ∀ r ∈ stRels n I.ringCon.Quotient, FreeGroup.lift (liftGen (I := I)) r = 1 := by
  refine stRels_lift_eq_one _ ?_ ?_ ?_
  · intro ij a b
    simp only [liftGen]
    rw [← QuotientGroup.mk_mul, St.x_mul]
    refine mk_x_eq_of_sub_mem _ ?_
    rw [← mk'_eq_iff, map_add, mk'_lift, mk'_lift, mk'_lift]
  · intro ij lt a b h h'
    simp only [liftGen]
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, St.x_commute _ _ h h']
  · intro i j t hij hjt hit a b
    simp only [liftGen]
    rw [commutatorElement_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← commutatorElement_def, St.x_commutator hij hjt hit]
    refine mk_x_eq_of_sub_mem _ ?_
    rw [← mk'_eq_iff, map_mul, mk'_lift, mk'_lift, mk'_lift]

/-- `ψ : St_n(B/I) → St_n(B)/N`. -/
noncomputable def psi : St n I.ringCon.Quotient →* St n B ⧸ rootsNC I n :=
  PresentedGroup.toGroup (liftGen_rels (I := I) (n := n))

theorem psi_comp_map :
    (psi (I := I) (n := n)).comp (St.map I.ringCon.mk') = QuotientGroup.mk' (rootsNC I n) := by
  refine PresentedGroup.ext fun x => ?_
  obtain ⟨⟨⟨i, j⟩, h⟩, a⟩ := x
  show psi (St.map I.ringCon.mk' (St.x h a)) = QuotientGroup.mk (St.x h a)
  rw [St.map_x]
  show liftGen (I := I) ((⟨(i, j), h⟩ : OffDiag n), I.ringCon.mk' a) = _
  simp only [liftGen]
  refine mk_x_eq_of_sub_mem _ ?_
  rw [← mk'_eq_iff, mk'_lift]

/-- **(S6) for one ring, ideal and rank** (every `n`). -/
theorem ker_map_eq (B : Type*) [Ring B] (I : TwoSidedIdeal B) (n : ℕ) :
    (St.map (n := n) I.ringCon.mk').ker = Subgroup.normalClosure
      {g : St n B | ∃ (i j : Fin n) (h : i ≠ j) (a : B), a ∈ I ∧ g = St.x h a} := by
  apply le_antisymm
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    have := congrArg (fun φ : St n B →* St n B ⧸ rootsNC I n => φ g) (psi_comp_map (I := I) (n := n))
    simp only [MonoidHom.comp_apply, hg, map_one, QuotientGroup.mk'_apply] at this
    exact (QuotientGroup.eq_one_iff g).mp this.symm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, j, h, a, ha, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, St.map_x, (mk'_eq_zero_iff a).mpr ha, St.x_zero]

end Kernel

/-- **`H_P2_kernel` holds** ((S6) of Paper III, main.tex l.450). -/
theorem H_P2_kernel_holds : H_P2_kernel := fun B _ I n _ => ker_map_eq B I n

end PaperIII.P23
