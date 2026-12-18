import P23.GS.Spec

/-!
# H_GS discharge, Part F: Fox calculus on `F_p[F]`, `F = FreeGroup (Fin d)`

`foxSpec_holds p d : FoxSpec p d` (statement in `P23/GS/Spec.lean`; see `FORMALIZATION.md` §5).

Construction: the group `Fox.Cr p d` of pairs `(a, g) ∈ F_p[F] × F` with
`(a, g) (b, h) = (a + g b, g h)` (the semidirect product `F_p[F] ⋊ F`);
`Fox.foxHom p i = FreeGroup.lift (x_j ↦ (δ_ij, x_j))`. Its second component is the identity, so its
first component `Fox.foxG p i` satisfies `∂_i (g h) = ∂_i g + g ∂_i h`; `Fox.fox p i` is the linear
extension. The identity `∂_i (u (h − 1)) = u ∂_i h` (all `u ∈ F_p[F]`, `h ∈ F`) gives freeness
and the filtration property (`M^{n+1} = M^n M`, and `M^n` is a right ideal for `n ≥ 1`).
-/

noncomputable section

namespace PaperIII.P23.GS

namespace Fox

/-! ### `M^{k+1}` is a right ideal (as in `PaperIII.Sec3`, `Proofs/Sec3/Degree.lean`) -/

section Aug

variable (p : ℕ) {F : Type*} [Group F]

theorem of_sub_one_mem (g : F) : MonoidAlgebra.of (ZMod p) F g - 1 ∈ augIdeal p F :=
  Submodule.subset_span ⟨g, rfl⟩

theorem aug_mul_mem {m : MonoidAlgebra (ZMod p) F} (hm : m ∈ augIdeal p F)
    (y : MonoidAlgebra (ZMod p) F) : m * y ∈ augIdeal p F := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      have e : (MonoidAlgebra.of (ZMod p) F g - 1) * MonoidAlgebra.of (ZMod p) F h =
          (MonoidAlgebra.of (ZMod p) F (g * h) - 1) - (MonoidAlgebra.of (ZMod p) F h - 1) := by
        rw [map_mul]; noncomm_ring
      rw [e]
      exact Submodule.sub_mem _ (of_sub_one_mem p _) (of_sub_one_mem p _)
    | add x y hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

theorem augPow_mul_mem (k : ℕ) {x : MonoidAlgebra (ZMod p) F} (hx : x ∈ augIdeal p F ^ (k + 1))
    (y : MonoidAlgebra (ZMod p) F) : x * y ∈ augIdeal p F ^ (k + 1) := by
  rw [pow_succ] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [mul_assoc]; exact Submodule.mul_mem_mul ha (aug_mul_mem p hb y)
  · rw [add_mul]; exact Submodule.add_mem _ ha hb

end Aug

/-! ### The group `F_p[F] ⋊ F` -/

/-- Pairs `(a, g)`, `a ∈ F_p[F]`, `g ∈ F = FreeGroup (Fin d)`, with
`(a, g) (b, h) = (a + g b, g h)`. -/
@[ext]
structure Cr (p d : ℕ) where
  /-- The `F_p[F]` component. -/
  fst : MonoidAlgebra (ZMod p) (FreeGroup (Fin d))
  /-- The `F` component. -/
  snd : FreeGroup (Fin d)

variable {p d : ℕ}

local notation "ι" => MonoidAlgebra.of (ZMod p) (FreeGroup (Fin d))

namespace Cr

instance : Mul (Cr p d) :=
  ⟨fun x y => ⟨x.fst + MonoidAlgebra.of (ZMod p) _ x.snd * y.fst, x.snd * y.snd⟩⟩

instance : One (Cr p d) := ⟨⟨0, 1⟩⟩

instance : Inv (Cr p d) :=
  ⟨fun x => ⟨-(MonoidAlgebra.of (ZMod p) _ x.snd⁻¹ * x.fst), x.snd⁻¹⟩⟩

theorem mul_fst (x y : Cr p d) : (x * y).fst = x.fst + ι x.snd * y.fst := rfl

theorem mul_snd (x y : Cr p d) : (x * y).snd = x.snd * y.snd := rfl

theorem one_fst : (1 : Cr p d).fst = 0 := rfl

theorem one_snd : (1 : Cr p d).snd = 1 := rfl

theorem inv_fst (x : Cr p d) : x⁻¹.fst = -(ι x.snd⁻¹ * x.fst) := rfl

theorem inv_snd (x : Cr p d) : x⁻¹.snd = x.snd⁻¹ := rfl

instance : Group (Cr p d) :=
  Group.ofLeftAxioms
    (fun x y z => Cr.ext
      (by simp only [mul_fst, mul_snd, map_mul, mul_add, mul_assoc, add_assoc])
      (by simp only [mul_snd, mul_assoc]))
    (fun x => Cr.ext
      (by simp only [mul_fst, one_fst, one_snd, map_one, one_mul, zero_add])
      (by simp only [mul_snd, one_snd, one_mul]))
    (fun x => Cr.ext
      (by simp only [mul_fst, inv_fst, inv_snd, neg_add_cancel, one_fst])
      (by simp only [mul_snd, inv_snd, inv_mul_cancel, one_snd]))

end Cr

/-! ### Fox derivatives on group elements -/

variable (p) in
/-- `x_j ↦ (δ_ij, x_j)`, extended to a homomorphism `F → F_p[F] ⋊ F`. -/
def foxHom (i : Fin d) : FreeGroup (Fin d) →* Cr p d :=
  FreeGroup.lift fun j => (⟨if i = j then 1 else 0, FreeGroup.of j⟩ : Cr p d)

theorem foxHom_snd (i : Fin d) (g : FreeGroup (Fin d)) : (foxHom p i g).snd = g := by
  induction g with
  | one => exact congrArg Cr.snd (map_one (foxHom p i))
  | of j => simp only [foxHom, FreeGroup.lift_apply_of]
  | inv_of j hj => rw [map_inv, Cr.inv_snd, hj]
  | mul x y hx hy => rw [map_mul, Cr.mul_snd, hx, hy]

variable (p) in
/-- The Fox derivative `∂_i g ∈ F_p[F]` of a group element `g ∈ F`. -/
def foxG (i : Fin d) (g : FreeGroup (Fin d)) : MonoidAlgebra (ZMod p) (FreeGroup (Fin d)) :=
  (foxHom p i g).fst

theorem foxG_mul (i : Fin d) (g h : FreeGroup (Fin d)) :
    foxG p i (g * h) = foxG p i g + ι g * foxG p i h := by
  unfold foxG
  rw [map_mul, Cr.mul_fst, foxHom_snd]

theorem foxG_inv (i : Fin d) (g : FreeGroup (Fin d)) :
    foxG p i g⁻¹ = -(ι g⁻¹ * foxG p i g) := by
  unfold foxG
  rw [map_inv, Cr.inv_fst, foxHom_snd]

theorem foxG_one (i : Fin d) : foxG p i 1 = 0 :=
  congrArg Cr.fst (map_one (foxHom p i))

theorem foxG_of (i j : Fin d) : foxG p i (FreeGroup.of j) = if i = j then 1 else 0 := by
  simp only [foxG, foxHom, FreeGroup.lift_apply_of]

/-! ### The fundamental formula `g − 1 = Σ_i ∂_i g (x_i − 1)` -/

theorem fund_inv (g : FreeGroup (Fin d))
    (hg : ι g - 1 = ∑ i, foxG p i g * (ι (FreeGroup.of i) - 1)) :
    ι g⁻¹ - 1 = ∑ i, foxG p i g⁻¹ * (ι (FreeGroup.of i) - 1) := by
  have e : ∑ i, foxG p i g⁻¹ * (ι (FreeGroup.of i) - 1) =
      -(ι g⁻¹ * ∑ i, foxG p i g * (ι (FreeGroup.of i) - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foxG_inv, neg_mul, mul_assoc]
  rw [e, ← hg, mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]

theorem fund_mul (g h : FreeGroup (Fin d))
    (hg : ι g - 1 = ∑ i, foxG p i g * (ι (FreeGroup.of i) - 1))
    (hh : ι h - 1 = ∑ i, foxG p i h * (ι (FreeGroup.of i) - 1)) :
    ι (g * h) - 1 = ∑ i, foxG p i (g * h) * (ι (FreeGroup.of i) - 1) := by
  have e : ∑ i, foxG p i (g * h) * (ι (FreeGroup.of i) - 1) =
      ∑ i, foxG p i g * (ι (FreeGroup.of i) - 1) +
        ι g * ∑ i, foxG p i h * (ι (FreeGroup.of i) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foxG_mul, add_mul, mul_assoc]
  rw [e, ← hg, ← hh, map_mul, mul_sub, mul_one]
  abel

theorem fund (g : FreeGroup (Fin d)) :
    ι g - 1 = ∑ i, foxG p i g * (ι (FreeGroup.of i) - 1) := by
  induction g with
  | one => simp only [map_one, sub_self, foxG_one, zero_mul, Finset.sum_const_zero]
  | of j =>
    rw [Finset.sum_eq_single j]
    · rw [foxG_of, ite_eq_left rfl, one_mul]
    · intro i _ hij
      rw [foxG_of, ite_eq_right hij, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  | inv_of j hj => exact fund_inv _ hj
  | mul x y hx hy => exact fund_mul _ _ hx hy

/-! ### The linear extension -/

variable (p) in
/-- The Fox derivative `∂_i : F_p[F] → F_p[F]`, the linear extension of `foxG p i`. -/
def fox (i : Fin d) :
    MonoidAlgebra (ZMod p) (FreeGroup (Fin d)) →ₗ[ZMod p]
      MonoidAlgebra (ZMod p) (FreeGroup (Fin d)) :=
  Finsupp.linearCombination (ZMod p) (foxG p i) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (ZMod p)).toLinearMap

theorem fox_of (i : Fin d) (g : FreeGroup (Fin d)) : fox p i (ι g) = foxG p i g := by
  change Finsupp.linearCombination (ZMod p) (foxG p i) (Finsupp.single g 1) = foxG p i g
  rw [Finsupp.linearCombination_single, one_smul]

/-- The product rule against a group element: `∂_i (u h) = ∂_i u + u ∂_i h`. -/
theorem fox_mul_of (i : Fin d) (u : MonoidAlgebra (ZMod p) (FreeGroup (Fin d)))
    (h : FreeGroup (Fin d)) : fox p i (u * ι h) = fox p i u + u * foxG p i h := by
  induction u using MonoidAlgebra.induction_on with
  | of g => rw [← map_mul (MonoidAlgebra.of (ZMod p) (FreeGroup (Fin d))), fox_of, fox_of, foxG_mul]
  | add x y hx hy =>
    rw [add_mul, add_mul, map_add, map_add, hx, hy]
    abel
  | smul r x hx =>
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hx, smul_add]

/-- `∂_i (u (h − 1)) = u ∂_i h`. -/
theorem fox_mul_sub (i : Fin d) (u : MonoidAlgebra (ZMod p) (FreeGroup (Fin d)))
    (h : FreeGroup (Fin d)) : fox p i (u * (ι h - 1)) = u * foxG p i h := by
  rw [mul_sub, mul_one, map_sub, fox_mul_of]
  abel

/-- Freeness: `∂_j (Σ_i α_i (x_i − 1)) = α_j`. -/
theorem fox_free (α : Fin d → MonoidAlgebra (ZMod p) (FreeGroup (Fin d))) (j : Fin d) :
    fox p j (∑ i, α i * (ι (FreeGroup.of i) - 1)) = α j := by
  rw [map_sum]
  simp only [fox_mul_sub, foxG_of]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, mul_one]
  · intro i _ hij
    rw [ite_eq_right (Ne.symm hij), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Filtration: `u ∈ M^{n+1}`, `n ≥ 1` ⇒ `∂_i u ∈ M^n`. -/
theorem fox_filt (n : ℕ) (hn : 1 ≤ n) (u : MonoidAlgebra (ZMod p) (FreeGroup (Fin d)))
    (hu : u ∈ augIdeal p (FreeGroup (Fin d)) ^ (n + 1)) (i : Fin d) :
    fox p i u ∈ augIdeal p (FreeGroup (Fin d)) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at hu
  refine Submodule.mul_induction_on hu (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [fox_mul_sub]
      exact augPow_mul_mem p k ha _
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
  · rw [map_add]; exact Submodule.add_mem _ hx hy

end Fox

/-- Fox calculus on `F_p[F]`, `F = FreeGroup (Fin d)`. -/
theorem foxSpec_holds (p d : ℕ) : FoxSpec p d := by
  refine ⟨Fox.fox p, ?_, ?_, ?_, ?_⟩
  · intro i g h
    simp only [Fox.fox_of]
    exact Fox.foxG_mul i g h
  · intro g
    simp only [Fox.fox_of]
    exact Fox.fund g
  · exact Fox.fox_free
  · exact Fox.fox_filt

end PaperIII.P23.GS

end
