import PaperIII.Proofs.Aprime.WordBasis
import P3AllPrimes.Spec

/-!
# Consequences of (S1) over `F_p`

For a ring `R` with `[Algebra (ZMod p) R]` and a class map `cls : FreeMonoid X →* R`:

* `spanGeP cls p d`: the `F_p`-span of the classes of words of length `≥ d`; it lies in `R_{≥d}`
  (`spanGeP_le_Rge`), and under the spanning clause of (S1) over `F_p` it is `R_{≥d}` (`mem_Rge_iff_p`);
* `x_mem_of_Rge_p`: if `x_ij(cls w) ∈ G` for every word `w` of length `≥ d`, then `x_ij(a) ∈ G` for every
  `a ∈ R_{≥d}` (additivity of `x_ij`);
* `cls_mem_ANp`: the classes of words of length `≥ N` lie in `A_N = F_p·1 ⊕ R_{≥N}`; `ANp_le_span`: under the
  spanning clause of (S1), `A_N` lies in the `F_p`-span of `{1} ∪ {cls w : |w| ≥ N}` (`BNp cls N`).

The characteristic-free consequences of (S1) (`cls_mem_Rge`, `redGe_cls`, `words_finite`, `SL_finite`,
`SL_subset_Delta2`) are those of `PaperIII.Aprime` and apply verbatim.
-/

namespace P3AllPrimes

open PaperIII PaperIII.Aprime

namespace WordBasisP

variable {R : Type} [Ring R] {X : Type} (cls : FreeMonoid X →* R) {p : ℕ} [Algebra (ZMod p) R]

variable (p) in
/-- The `F_p`-span of the classes of words of length `≥ d`. -/
def spanGeP (d : ℕ) : Submodule (ZMod p) R :=
  Submodule.span (ZMod p) {r | ∃ w : FreeMonoid X, d ≤ w.length ∧ cls w = r}

theorem cls_mem_spanGeP {d : ℕ} {w : FreeMonoid X} (hw : d ≤ w.length) : cls w ∈ spanGeP cls p d :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem spanGeP_le_Rge (d : ℕ) : ∀ a ∈ spanGeP cls p d, a ∈ Rge cls d := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact cls_mem_Rge cls hw
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def]
    exact (Rge cls d).mul_mem_left _ _ hx

/-- Under the spanning clause of (S1) over `F_p`, `R_{≥d} = span_{F_p} {cls w : |w| ≥ d}`. -/
theorem mem_Rge_iff_p (hspan : Submodule.span (ZMod p) (Set.range cls) = ⊤) {d : ℕ} {a : R} :
    a ∈ Rge cls d ↔ a ∈ spanGeP cls p d := by
  refine ⟨fun ha => ?_, spanGeP_le_Rge cls d a⟩
  have hL : ∀ {x y : R}, y ∈ spanGeP cls p d → x * y ∈ spanGeP cls p d := by
    intro x y hy
    have hx : x ∈ Submodule.span (ZMod p) (Set.range cls) := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        exact Submodule.subset_span ⟨u * w, by rw [FreeMonoid.length_mul]; omega, map_mul cls u w⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  have hR : ∀ {y x : R}, y ∈ spanGeP cls p d → y * x ∈ spanGeP cls p d := by
    intro y x hy
    have hx : x ∈ Submodule.span (ZMod p) (Set.range cls) := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        exact Submodule.subset_span ⟨w * u, by rw [FreeMonoid.length_mul]; omega, map_mul cls w u⟩
      | zero => rw [zero_mul]; exact zero_mem _
      | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
      | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add x z _ _ hx hz => rw [mul_add]; exact add_mem hx hz
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' (spanGeP cls p d : Set R) (zero_mem _)
    (fun hx hy => add_mem hx hy) (fun hx => neg_mem hx) (fun hy => hL hy) (fun hx => hR hx)
  have hle : Rge cls d ≤ I := by
    refine TwoSidedIdeal.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr (Submodule.subset_span ⟨w, hw, rfl⟩)
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hle ha)

/-- If `x_ij(cls w)` lies in a subgroup `G` for every word of length `≥ d`, then `x_ij(a) ∈ G` for every
`a ∈ R_{≥d}` (additivity of `x_ij`; under the spanning clause of (S1) over `F_p`). -/
theorem x_mem_of_Rge_p (hspan : Submodule.span (ZMod p) (Set.range cls) = ⊤) {d : ℕ}
    (G : Subgroup (St 12 R)) {i j : Fin 12} (h : i ≠ j)
    (hG : ∀ w : FreeMonoid X, d ≤ w.length → St.x h (cls w) ∈ G) {a : R} (ha : a ∈ Rge cls d) :
    St.x h a ∈ G := by
  let S : AddSubgroup R :=
    { carrier := {b | St.x h b ∈ G}
      add_mem' := fun {b c} hb hc => by
        change St.x h (b + c) ∈ G
        rw [← St.x_mul]
        exact mul_mem hb hc
      zero_mem' := by
        change St.x h 0 ∈ G
        rw [St.x_zero]
        exact one_mem _
      neg_mem' := fun {b} hb => by
        change St.x h (-b) ∈ G
        rw [St.x_neg]
        exact inv_mem hb }
  rw [mem_Rge_iff_p cls hspan] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact hG w hw
  | zero => rw [St.x_zero]; exact one_mem _
  | add x y _ _ hx hy => rw [← St.x_mul]; exact mul_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (ZMod.cast c : ℤ) • x := by
      rw [← Int.cast_smul_eq_zsmul (ZMod p), ZMod.intCast_zmod_cast]
    have hx' : x ∈ S := hx
    rw [e]
    exact zsmul_mem hx' _

variable (p) in
/-- The classes of words of length `≥ N` lie in `A_N = F_p·1 ⊕ R_{≥N}`. -/
theorem cls_mem_ANp {N : ℕ} {w : FreeMonoid X} (hw : N ≤ w.length) : cls w ∈ ANp cls p N :=
  ⟨0, by rw [map_zero, sub_zero]; exact cls_mem_Rge cls hw⟩

/-- The spanning set `{1} ∪ {cls w : |w| ≥ N}` of `A_N`. -/
def BNp (N : ℕ) : Set R :=
  {r | r = 1 ∨ ∃ u : FreeMonoid X, N ≤ u.length ∧ cls u = r}

/-- Under the spanning clause of (S1) over `F_p`, `A_N` lies in the `F_p`-span of `{1} ∪ {cls w : |w| ≥ N}`. -/
theorem ANp_le_span (hspan : Submodule.span (ZMod p) (Set.range cls) = ⊤) {N : ℕ} {a : R}
    (ha : a ∈ ANp cls p N) : a ∈ Submodule.span (ZMod p) (BNp cls N) := by
  obtain ⟨c, hc⟩ := ha
  rw [mem_Rge_iff_p cls hspan] at hc
  have h1 : a - algebraMap (ZMod p) R c ∈ Submodule.span (ZMod p) (BNp cls N) :=
    Submodule.span_mono (fun r hr => Or.inr hr) hc
  have h2 : algebraMap (ZMod p) R c ∈ Submodule.span (ZMod p) (BNp cls N) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl rfl))
  simpa using add_mem h1 h2

end WordBasisP

end P3AllPrimes
