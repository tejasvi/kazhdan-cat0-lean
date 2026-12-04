import PaperIII.Proofs.Algebra.Diameter
import PaperIII.Proofs.Algebra.PolyEuclid
import PaperIII.Proofs.Algebra.CorURExp
import PaperIII.Proofs.Codes.HadRel
/-!
# Corollary 6.2, expansion claims (main.tex l.763–769)

`cor_ff_expansion_rel : stmt_cor_ff_expansion_rel`.
* The elementary matrices `e_ij(±1), e_ij(±t)` generate `SL_n(F_p[t])` (`SL_poly_elemGroup_eq_top`
  and commutators, `{1, t}` generating `F_p[t]` as a ring); their images mod `f` are the generators
  of `G_f`. SuperExp gives super-expansion of the family over all irreducible `f`, hence over those
  of degree `≥ 2` (unbounded orders from irreducible polynomials of large degree); expansion is
  part of super-expansion.
* `γ_Had(G_f) = Θ(log²|G_f|)`: the lower bound from `cor_ff_had_rel` (the Codes files, relative to VB)
  and `|G_f| ≤ p^{n²D}`; the upper bound from `γ_Had ≤ |S| diam²` (Lemma 2.1(ii), the Flags files) and
  the logarithmic diameter of expanders (`diam_le_of_gammaHCay_le`).
-/

namespace PaperIII

namespace L3

open Matrix Polynomial

section FFExp

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- The coefficients `1, t`. -/
noncomputable def ffCoefPoly (c : Fin 2) : Polynomial (ZMod p) := if c = 0 then 1 else X

/-- The generators `e_ij(±1), e_ij(±t)` of `SL_n(F_p[t])`. -/
noncomputable def ffLift (a : OffDiag n × Fin 2 × Bool) :
    SpecialLinearGroup (Fin n) (Polynomial (ZMod p)) :=
  slElem a.1.2 ((if a.2.2 then 1 else -1) * ffCoefPoly p a.2.1)

theorem closure_one_X : Subring.closure ({1, X} : Set (Polynomial (ZMod p))) = ⊤ := by
  have key : ∀ q : Polynomial (ZMod p),
      q ∈ Subring.closure ({1, X} : Set (Polynomial (ZMod p))) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => exact add_mem ha hb
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial]
      refine mul_mem ?_ (pow_mem (Subring.subset_closure (by simp)) k)
      have : C c = ((c.val : ℕ) : Polynomial (ZMod p)) := by
        rw [← map_natCast C, ZMod.natCast_zmod_val]
      rw [this]
      exact natCast_mem _ _
  exact eq_top_iff.mpr fun q _ => key q

theorem ffLift_signFlip (a : OffDiag n × Fin 2 × Bool) :
    ffLift p n (signFlip a) = (ffLift p n a)⁻¹ := by
  show slE a.1.2 ((if !a.2.2 then 1 else -1) * ffCoefPoly p a.2.1) =
    (slE a.1.2 ((if a.2.2 then 1 else -1) * ffCoefPoly p a.2.1))⁻¹
  rw [← slE_neg]
  congr 1
  cases a.2.2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    neg_mul, one_mul, neg_neg]

theorem ffLift_gen (hn : 3 ≤ n) : Generates (ffLift p n) := by
  unfold Generates
  rw [eq_top_iff, ← SL_poly_elemGroup_eq_top (F := ZMod p) (Fin n), elemGroup,
    Subgroup.closure_le]
  rintro _ ⟨i, j, h, r, -, rfl⟩
  have hr : r ∈ Subring.closure ({1, X} : Set (Polynomial (ZMod p))) := by
    rw [closure_one_X]
    trivial
  have h1 := slE_mem_elemGroup (n := Fin n) (by simpa using hn) ({1, X} : Set _) (by simp) hr i j h
  refine (Subgroup.closure_le _).mpr ?_ h1
  rintro _ ⟨i', j', h', x, hx, rfl⟩
  rcases hx with rfl | rfl
  · refine Subgroup.subset_closure ⟨(⟨(i', j'), h'⟩, 0, true), ?_⟩
    show slElem h' ((if true = true then 1 else -1) * ffCoefPoly p 0) = slE h' 1
    simp only [↓reduceIte, ffCoefPoly, mul_one]
    rfl
  · refine Subgroup.subset_closure ⟨(⟨(i', j'), h'⟩, 1, true), ?_⟩
    show slElem h' ((if true = true then 1 else -1) * ffCoefPoly p 1) = slE h' X
    simp only [↓reduceIte, ffCoefPoly, one_mul, one_ne_zero, Fin.one_eq_zero_iff]
    rfl

theorem map_ffLift (f : Polynomial (ZMod p)) (a : OffDiag n × Fin 2 × Bool) :
    SpecialLinearGroup.map (AdjoinRoot.mk f) (ffLift p n a) = ffGens p n f a := by
  have hc : AdjoinRoot.mk f ((if a.2.2 then 1 else -1) * ffCoefPoly p a.2.1) =
      (if a.2.2 then 1 else -1) * (if a.2.1 = 0 then 1 else AdjoinRoot.root f) := by
    rw [map_mul, apply_ite (AdjoinRoot.mk f), map_one, map_neg, map_one]
    congr 1
    unfold ffCoefPoly
    split_ifs <;> simp [AdjoinRoot.mk_X]
  apply Subtype.ext
  show (transvection a.1.1.1 a.1.1.2 ((if a.2.2 then 1 else -1) * ffCoefPoly p a.2.1)).map
      (AdjoinRoot.mk f) =
    transvection a.1.1.1 a.1.1.2 ((if a.2.2 then 1 else -1) *
      (if a.2.1 = 0 then 1 else AdjoinRoot.root f))
  rw [← hc]
  ext x y
  simp only [transvection, Matrix.map_apply, Matrix.add_apply, one_apply, single_apply]
  split_ifs <;> simp_all

/-- `|F_p[t]/(f)| = p^{deg f}`. -/
theorem card_adjoinRoot {f : Polynomial (ZMod p)} (hf : Irreducible f) :
    Nat.card (AdjoinRoot f) = p ^ f.natDegree := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  have hfd : FiniteDimensional (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite (AdjoinRoot f)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
    (AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim]

/-- `|SL_n(K)| ≤ |K|^{n²}`. -/
theorem card_SL_le {K : Type*} [CommRing K] [Finite K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) K) ≤ Nat.card K ^ (n * n) := by
  have h := Nat.card_le_card_of_injective
    (fun g : Matrix.SpecialLinearGroup (Fin n) K => (g : Matrix (Fin n) (Fin n) K))
    Subtype.val_injective
  have h2 : Nat.card (Matrix (Fin n) (Fin n) K) = Nat.card K ^ (n * n) := by
    show Nat.card (Fin n → Fin n → K) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
      ← pow_mul, mul_comm]
  omega

end FFExp

end L3

/-- **Restriction of a super-expander family** to a subfamily of unbounded orders. -/
theorem IsSuperExpanderFamily.restrict {J J' : Type*} {Q : J → Type*} [∀ j, Group (Q j)]
    {I : J → Type*} {s : ∀ j, I j → Q j} (h : IsSuperExpanderFamily Q I s) (ι : J' → J)
    (hunb : ∀ N : ℕ, ∃ j', N ≤ Nat.card (Q (ι j'))) :
    IsSuperExpanderFamily (fun j' => Q (ι j')) (fun j' => I (ι j')) (fun j' => s (ι j')) := by
  obtain ⟨⟨hfin, ⟨D, hD⟩, -, hsg, ⟨C, hC⟩⟩, hE⟩ := h
  refine ⟨⟨fun j' => hfin (ι j'), ⟨D, fun j' => hD (ι j')⟩, hunb, fun j' => hsg (ι j'),
    ⟨C, fun j' => hC (ι j')⟩⟩, fun E _ _ _ _ => ?_⟩
  obtain ⟨C', hC'⟩ := hE E
  exact ⟨C', fun j' => hC' (ι j')⟩

namespace L3

/-- Unbounded orders for the graphs `G_f`, `deg f ≥ 2`. -/
theorem ff_unbounded (p : ℕ) [Fact p.Prime] (n : ℕ) (hn2 : 2 ≤ n) (N : ℕ) :
    ∃ f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree},
      N ≤ Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1)) := by
  obtain ⟨f, hf, hdeg⟩ := exists_irreducible_natDegree_ge (F := ZMod p) (N + 2)
  refine ⟨⟨f, hf, by omega⟩, ?_⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  have hfin : Finite (AdjoinRoot f) := by
    have hfd : FiniteDimensional (ZMod p) (AdjoinRoot f) :=
      (AdjoinRoot.powerBasis hf.ne_zero).finite
    exact Module.finite_of_finite (ZMod p)
  have h1 := card_le_card_SL (K := AdjoinRoot f) hn2
  have h2 := card_adjoinRoot p hf
  have h3 : f.natDegree < p ^ f.natDegree := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  show N ≤ Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f))
  omega

/-- **Super-expansion of the `G_f`**, `deg f ≥ 2` (SuperExp). -/
theorem ff_superExp (hSE : H_SuperExp) (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 3 ≤ n) :
    IsSuperExpanderFamily
      (fun f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree} =>
        Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))
      (fun _ => OffDiag n × Fin 2 × Bool) (fun f => ffGens p n f.1) := by
  obtain ⟨⟨hfin, ⟨D, hD⟩, -, hsg, ⟨C, hC⟩⟩, hE⟩ := hSE (ZMod p) n hn
    (OffDiag n × Fin 2 × Bool) (ffLift p n) ⟨signFlip, ffLift_signFlip p n⟩ (ffLift_gen p n hn)
  have e : ∀ f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree},
      (fun a => Matrix.SpecialLinearGroup.map (AdjoinRoot.mk f.1) (ffLift p n a)) =
        ffGens p n f.1 := fun f => funext (map_ffLift p n f.1)
  refine ⟨⟨fun f => hfin ⟨f.1, f.2.1⟩, ⟨D, fun f => hD ⟨f.1, f.2.1⟩⟩,
    ff_unbounded p n (by omega), fun f => ?_, ⟨C, fun f => ?_⟩⟩, fun E _ _ _ _ => ?_⟩
  · show IsSymmFamily (ffGens p n f.1) ∧ Generates (ffGens p n f.1)
    rw [← e f]
    exact hsg ⟨f.1, f.2.1⟩
  · show gammaHCay (ffGens p n f.1) ≤ C
    rw [← e f]
    exact hC ⟨f.1, f.2.1⟩
  · obtain ⟨C', hC'⟩ := hE E
    refine ⟨C', fun f => ?_⟩
    show gammaCay (ffGens p n f.1) (fun x y : E => dist x y) ≤ C'
    rw [← e f]
    exact hC' ⟨f.1, f.2.1⟩

/-- `γ_Had ≤ |S| diam²` (Lemma 2.1(ii) for every Hadamard space). -/
theorem gammaHadCay_le_diam {Q I : Type} [Group Q] [Finite Q] [Finite I] [Nonempty I]
    (s : I → Q) (hs : IsSymmFamily s) (hgen : Generates s) :
    gammaHadCay.{0} s ≤ ENNReal.ofReal ((Nat.card I : ℝ) * ((cayGraph s).diam : ℝ) ^ 2) := by
  unfold gammaHadCay gammaHadArc
  refine iSup_le fun X => iSup_le fun m => iSup_le fun _ => ?_
  letI := m
  exact lem_poincare_basic_ii Q I s hs hgen X

/-- **`γ_Had(G_f) = Θ(log² |G_f|)`.** -/
theorem ff_theta (hVB : H_VB.{0, 0}) (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 3 ≤ n)
    (hsg : ∀ f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree},
      IsSymmFamily (ffGens p n f.1) ∧ Generates (ffGens p n f.1))
    (C : NNReal) (hC : ∀ f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree},
      gammaHCay (ffGens p n f.1) ≤ C) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ f : {f : Polynomial (ZMod p) // Irreducible f ∧ 2 ≤ f.natDegree},
        ENNReal.ofReal
            (c * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))) ^ 2) ≤
          gammaHadCay.{0} (ffGens p n f.1) ∧
        gammaHadCay.{0} (ffGens p n f.1) ≤
          ENNReal.ofReal
            (C * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1))) ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have hOff : Nonempty (OffDiag n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  set lam : ℝ := (2 * ((C : ℝ) + 1) + 1) / (2 * ((C : ℝ) + 1)) with hlam
  have hlam1 : 1 < lam := by
    rw [hlam, lt_div_iff₀ (by positivity)]
    linarith
  have hloglam : 0 < Real.log lam := Real.log_pos hlam1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set a : ℝ := 2 / Real.log lam + 4 / Real.log 4 with ha
  have ha0 : 0 < a := by positivity
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hI : (0 : ℝ) < Nat.card (OffDiag n × Fin 2 × Bool) := by
    have := Nat.card_pos (α := OffDiag n × Fin 2 × Bool)
    exact_mod_cast this
  refine ⟨1 / (2 * (n : ℝ) ^ 4 * Real.log p ^ 2),
    (Nat.card (OffDiag n × Fin 2 × Bool) : ℝ) * a ^ 2, by positivity, by positivity, fun f => ?_⟩
  have hfirr := f.2.1
  have hD2 := f.2.2
  set D := f.1.natDegree with hDdef
  have : Fact (Irreducible f.1) := ⟨hfirr⟩
  have hfinK : Finite (AdjoinRoot f.1) := by
    have hfd : FiniteDimensional (ZMod p) (AdjoinRoot f.1) :=
      (AdjoinRoot.powerBasis hfirr.ne_zero).finite
    exact Module.finite_of_finite (ZMod p)
  have hcardK := card_adjoinRoot p hfirr
  have hGle : (Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1)) : ℝ) ≤
      (p : ℝ) ^ (D * (n * n)) := by
    have h := card_SL_le n (K := AdjoinRoot f.1)
    rw [hcardK, ← pow_mul] at h
    exact_mod_cast h
  have hGge : (4 : ℝ) ≤ Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1)) := by
    have h1 := card_le_card_SL (K := AdjoinRoot f.1) hn2
    rw [hcardK] at h1
    have h2 : 4 ≤ p ^ D := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2
        _ ≤ p ^ D := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hD2
    exact_mod_cast h2.trans h1
  set G := (Nat.card (Matrix.SpecialLinearGroup (Fin n) (AdjoinRoot f.1)) : ℝ) with hG
  have hlogG4 : Real.log 4 ≤ Real.log G := Real.log_le_log (by norm_num) hGge
  have hlogG0 : 0 ≤ Real.log G := hlog4.le.trans hlogG4
  have hlogGle : Real.log G ≤ ((D * (n * n) : ℕ) : ℝ) * Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hGle
  constructor
  · -- lower bound
    have hlow := cor_ff_had_rel hVB p n hn f.1 hfirr hD2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlow
    have hD2r : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : Real.log G ^ 2 ≤ (((D * (n * n) : ℕ) : ℝ) * Real.log p) ^ 2 :=
      pow_le_pow_left₀ hlogG0 hlogGle 2
    have hkey : 1 / (2 * (n : ℝ) ^ 4 * Real.log p ^ 2) *
        (((D * (n * n) : ℕ) : ℝ) * Real.log p) ^ 2 = (D : ℝ) ^ 2 / 2 := by
      push_cast
      field_simp
    have hmid : (D : ℝ) ^ 2 / 2 ≤ (n : ℝ) / 3 * D * (D + 1) - 2 * ((D : ℝ) - 1) := by
      have h1 : (D : ℝ) * (D + 1) ≤ (n : ℝ) / 3 * D * (D + 1) := by
        have : (1 : ℝ) ≤ (n : ℝ) / 3 := by rw [le_div_iff₀ (by norm_num)]; linarith
        nlinarith
      nlinarith
    calc 1 / (2 * (n : ℝ) ^ 4 * Real.log p ^ 2) * Real.log G ^ 2
        ≤ 1 / (2 * (n : ℝ) ^ 4 * Real.log p ^ 2) *
            (((D * (n * n) : ℕ) : ℝ) * Real.log p) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (D : ℝ) ^ 2 / 2 := hkey
      _ ≤ _ := hmid
  · -- upper bound
    have hdiam := diam_le_of_gammaHCay_le (ffGens p n f.1) C (hC f)
    rw [← hlam] at hdiam
    have hdiam' : ((cayGraph (ffGens p n f.1)).diam : ℝ) ≤ a * Real.log G := by
      refine hdiam.trans ?_
      rw [ha]
      have h4 : 4 ≤ 4 / Real.log 4 * Real.log G := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog4]
        nlinarith
      have : 2 * (Real.log G / Real.log lam + 2) = 2 / Real.log lam * Real.log G + 4 := by
        field_simp
        ring
      rw [this]
      nlinarith
    have hd0 : (0 : ℝ) ≤ ((cayGraph (ffGens p n f.1)).diam : ℝ) := Nat.cast_nonneg _
    refine (gammaHadCay_le_diam (ffGens p n f.1) (hsg f).1 (hsg f).2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hsq : ((cayGraph (ffGens p n f.1)).diam : ℝ) ^ 2 ≤ (a * Real.log G) ^ 2 :=
      pow_le_pow_left₀ hd0 hdiam' 2
    calc (Nat.card (OffDiag n × Fin 2 × Bool) : ℝ) * ((cayGraph (ffGens p n f.1)).diam : ℝ) ^ 2
        ≤ (Nat.card (OffDiag n × Fin 2 × Bool) : ℝ) * (a * Real.log G) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = (Nat.card (OffDiag n × Fin 2 × Bool) : ℝ) * a ^ 2 * Real.log G ^ 2 := by ring

end L3

/-- **Corollary 6.2, expansion claims** (main.tex l.763). -/
theorem cor_ff_expansion_rel : stmt_cor_ff_expansion_rel := by
  intro _ _ hSE hVB p _ n hn
  have hsup := L3.ff_superExp hSE p n hn
  obtain ⟨-, -, -, hsg, ⟨C, hC⟩⟩ := hsup.1
  exact ⟨hsup.1, hsup, L3.ff_theta hVB p n hn hsg C hC⟩

end PaperIII
