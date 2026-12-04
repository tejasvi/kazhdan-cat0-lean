import PaperIII.Proofs.Algebra.ThmShiftflag
/-!
# Corollary 6.2, bound (function fields, main.tex l.758–769)

`cor_ff_bound : stmt_cor_ff_bound`: `shiftflag_core` for `SL_n(F)`, `F = F_p[t]/(f)` a field,
acting on `Fⁿ` (transitive on nonzero vectors by `SL_transitive`), with the degree flag
`P_a = span{1, t, …, t^{a−1}}` of `W = F` over `F_p`, the generators `e_ij(±1)` (fixing the flag)
and `e_ij(±t)` (`t P_a ⊆ P_{a+1}`), so `φ = 1/2`; transported to `F_p^{nD}` by any linear
isomorphism. Then `(n/3)D(D+1) − 2(D−1) log_p 2 ≥ (n/3)D(D+1) − 2(D−1)`.
-/

namespace PaperIII

open Module L3 Polynomial

section FF

variable {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}

/-- The degree flag `P_a = span{1, t, …, t^{a−1}}` of `F_p[t]/(f)`. -/
noncomputable def degFlag (f : Polynomial (ZMod p)) (a : ℕ) : Submodule (ZMod p) (AdjoinRoot f) :=
  Submodule.span (ZMod p) (Set.range (fun i : Fin a => AdjoinRoot.root f ^ (i : ℕ)))

theorem degFlag_mono (a : ℕ) : degFlag f a ≤ degFlag f (a + 1) :=
  Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, rfl⟩)

theorem finrank_degFlag (hf : f ≠ 0) {a : ℕ} (ha : a ≤ f.natDegree) :
    finrank (ZMod p) (degFlag f a) = a := by
  have hli : LinearIndependent (ZMod p) (fun i : Fin a => AdjoinRoot.root f ^ (i : ℕ)) := by
    have h1 := (AdjoinRoot.powerBasis hf).basis.linearIndependent
    have h2 := h1.comp (Fin.castLE (by simpa using ha)) (Fin.castLE_injective _)
    convert h2 using 1
    funext i
    simp [PowerBasis.coe_basis]
  rw [degFlag, finrank_span_eq_card hli, Fintype.card_fin]

theorem root_mul_mem_degFlag {a : ℕ} {w : AdjoinRoot f} (hw : w ∈ degFlag f a) :
    AdjoinRoot.root f * w ∈ degFlag f (a + 1) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨Fin.succ i, by simp [pow_succ']⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

/-- The coefficient of the generator `a` of Corollary 6.2. -/
noncomputable def ffCoef (f : Polynomial (ZMod p)) {n : ℕ} (a : OffDiag n × Fin 2 × Bool) :
    AdjoinRoot f :=
  (if a.2.2 then 1 else -1) * (if a.2.1 = 0 then 1 else AdjoinRoot.root f)

theorem ffCoef_mul_mem {n : ℕ} (a : OffDiag n × Fin 2 × Bool) {b : ℕ} {w : AdjoinRoot f}
    (hw : w ∈ degFlag f b) : ffCoef f a * w ∈ degFlag f (b + 1) := by
  unfold ffCoef
  have hroot := root_mul_mem_degFlag hw
  have hw' := degFlag_mono b hw
  by_cases h2 : a.2.2 <;> by_cases h1 : a.2.1 = 0 <;>
    simp [h1, h2, hroot, hw', Submodule.neg_mem, neg_mul]

theorem ffCoef_fix {n : ℕ} (a : OffDiag n × Fin 2 × Bool) (h0 : a.2.1 = 0) {b : ℕ}
    {w : AdjoinRoot f} (hw : w ∈ degFlag f b) : ffCoef f a * w ∈ degFlag f b := by
  unfold ffCoef
  by_cases h2 : a.2.2 <;> simp [h0, h2, hw, Submodule.neg_mem, neg_mul]

theorem avg_indicator_ff (n : ℕ) (hn : 2 ≤ n) :
    avg (fun a : OffDiag n × Fin 2 × Bool => if a.2.1 = 0 then (0 : ℝ) else 1) = 1 / 2 := by
  have hne : Nonempty (OffDiag n) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  rw [Flg.avg_prod_snd (α := OffDiag n) (β := Fin 2 × Bool)
    (fun b : Fin 2 × Bool => if b.1 = 0 then (0 : ℝ) else 1)]
  rw [avg_prod_fst' (α := Fin 2) (β := Bool) (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1)]
  rw [Flg.avg_eq_sum, Fin.sum_univ_two]
  simp

end FF

open Matrix in
/-- **Corollary 6.2, bound** (main.tex l.758–762). -/
theorem cor_ff_bound : stmt_cor_ff_bound := by
  intro p _ n hn f hf hdeg
  have : Fact (Irreducible f) := ⟨hf⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  have hn2 : 2 ≤ n := by omega
  have hfd : FiniteDimensional (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  have hD : finrank (ZMod p) (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim]
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
  have hPdim : ∀ a ≤ finrank (ZMod p) (AdjoinRoot f), finrank (ZMod p) (degFlag f a) = a := by
    intro a ha
    rw [hD] at ha
    exact finrank_degFlag hf0 ha
  have hPmono : ∀ a < finrank (ZMod p) (AdjoinRoot f), degFlag f a ≤ degFlag f (a + 1) :=
    fun a _ => degFlag_mono a
  have hfin : finrank (ZMod p) (Fin n → AdjoinRoot f) =
      finrank (ZMod p) (Fin (n * f.natDegree) → ZMod p) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hD,
      smul_eq_mul, Module.finrank_fin_fun]
  have hcore := shiftflag_core (k := ZMod p) (W := AdjoinRoot f) (P := degFlag f)
    (G := Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f)) (I := OffDiag n × Fin 2 × Bool)
    n hn2 (by rw [hD]; exact hdeg) hPdim hPmono (SLRep (Fin n) (AdjoinRoot f) (ZMod p))
    (SLRep_transitive (ZMod p)) (ffGens p n f) (fun a => a.1)
    (fun a => LinearMap.mulLeft (ZMod p) (ffCoef f a))
    (fun a => by
      apply LinearMap.ext
      intro v
      rw [SLRep_apply, elemMap_apply]
      show Matrix.transvection a.1.1.1 a.1.1.2 (ffCoef f a) *ᵥ v = _
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
      rfl)
    (fun a b _ w hw => ffCoef_mul_mem a hw) (fun a => a.2.1 = 0)
    (fun a h0 b _ w hw => ffCoef_fix a h0 hw) (1 / 2) (le_of_eq (avg_indicator_ff n hn2))
    (by norm_num) (LinearEquiv.ofFinrankEq _ _ hfin)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcore
  rw [hD, ZMod.card]
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hL : Real.logb p 2 ≤ 1 := by
    rw [← Real.logb_self_eq_one (b := (p : ℝ)) (by linarith)]
    exact Real.logb_le_logb_of_le (by linarith) (by norm_num) hp
  have hD2 : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hdeg
  have hpos : (0 : ℝ) < 2 * (1 / 2) * ((f.natDegree : ℝ) - 1) := by
    have : (0 : ℝ) < (f.natDegree : ℝ) - 1 := by linarith
    linarith
  rw [le_div_iff₀ hpos]
  have hsq : (0 : ℝ) ≤ ((f.natDegree : ℝ) - 1) ^ 2 := sq_nonneg _
  nlinarith

end PaperIII
