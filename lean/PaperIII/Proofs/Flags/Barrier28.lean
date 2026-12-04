import PaperIII.Proofs.Flags.Powers
import PaperIII.Proofs.Flags.SL3Word
import PaperIII.Proofs.Flags.Bridge3
/-!
# Corollary 6.28, assuming the triangle inequality for `d_flag`

`cor_barrier_of_triangle`: if `d_flag` satisfies the triangle inequality on `𝒱(V)`, then the
bound of Corollary 6.28 holds. (The triangle inequality is part of Proposition 4.1, the named
hypothesis `H_VB`.) Ingredients:
* every `g ∈ SL₃(F_p)` is a product of at most `10` root elements (`Flg.sl3_isWord`);
* `d(x, gx)² ≤ L ∑ d(x, r_l x)²` along a word of length `L` (triangle inequality, isometry);
* `e_ij(c) = e_ij(1)^c ∈ k[ρ(e_ij(1))]`, so `d(x, e_ij(c)x)² ≤ S_m d(x, e_ij(1)x)²` (Thm 6.27);
* the `e_ij(1)` are conjugate, so `dim k[ρ(e_ij(1))] = m`;
* `10² · 12 · S_m ≤ 2592 (m−1) m (2m−1)`.
-/

namespace PaperIII

open Module Matrix

namespace Flg

theorem sq_add_le_succ (u v Q : ℝ) (n : ℕ) (hv : 0 ≤ v) (hQ : 0 ≤ Q) (h : v ^ 2 ≤ n * Q) :
    (u + v) ^ 2 ≤ (n + 1) * (u ^ 2 + Q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : v = 0 := by
      have : v ^ 2 ≤ 0 := by simpa using h
      nlinarith
    subst this
    nlinarith
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have key : 0 ≤ (n : ℝ) * (n * u ^ 2 - 2 * u * v + Q) := by
      nlinarith [sq_nonneg ((n : ℝ) * u - v)]
    have key' : 0 ≤ (n : ℝ) * u ^ 2 - 2 * u * v + Q := (mul_nonneg_iff_of_pos_left hn').mp key
    nlinarith

/-- `6 ∑_{j<m} j² = (m−1) m (2m−1)`. -/
theorem six_sum_sq (m : ℕ) : 6 * ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 = ((m : ℝ) - 1) * m * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

section General

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Along a word, `d(x, gx)² ≤ L ∑_l d(x, r_l x)²`. -/
theorem flagDistSq_prod_le {Q : Type*} [Group Q] (ρ : Representation k Q V) {x : Filt k V}
    (hx : IsWFlag x)
    (htri : ∀ y z w : Filt k V, IsWFlag y → IsWFlag z → IsWFlag w →
      flagDist y w ≤ flagDist y z + flagDist z w) :
    ∀ l : List Q, flagDistSq x (x.map (ρ l.prod)) ≤
      l.length * (l.map fun a => flagDistSq x (x.map (ρ a))).sum := by
  intro l
  induction l with
  | nil =>
    simp only [List.prod_nil, map_one, List.length_nil, CharP.cast_eq_zero, zero_mul]
    rw [Module.End.one_eq_id, map_id]
    obtain ⟨b, lam, -, ex, -, -, -⟩ := exists_common_frame hx hx
    rw [ex, flagDistSq_flagOfFrame]
    simp
  | cons a l ih =>
    have hwa : IsWFlag (x.map (ρ a)) := isWFlag_map (repE ρ a) hx
    have hwl : IsWFlag (x.map (ρ l.prod)) := isWFlag_map (repE ρ l.prod) hx
    have hwal : IsWFlag ((x.map (ρ l.prod)).map (ρ a)) := isWFlag_map (repE ρ a) hwl
    have e : x.map (ρ (a * l.prod)) = (x.map (ρ l.prod)).map (ρ a) := by
      rw [map_mul, Module.End.mul_eq_comp, map_map]
    have htri' := htri x (x.map (ρ a)) ((x.map (ρ l.prod)).map (ρ a)) hx hwa hwal
    rw [flagDist_map (ρ a) (rep_injective' ρ a)] at htri'
    rw [List.prod_cons, e, ← flagDist_sq hx hwal, List.length_cons, List.map_cons, List.sum_cons]
    rw [← flagDist_sq hx hwl] at ih
    rw [← flagDist_sq hx hwa]
    have hv : 0 ≤ flagDist x (x.map (ρ l.prod)) := Real.sqrt_nonneg _
    have hQ : 0 ≤ (l.map fun a => flagDistSq x (x.map (ρ a))).sum :=
      List.sum_nonneg fun t ht => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ht
        exact flagDistSq_nonneg hx (isWFlag_map (repE ρ b) hx)
    have hdist0 : 0 ≤ flagDist x ((x.map (ρ l.prod)).map (ρ a)) := Real.sqrt_nonneg _
    calc flagDist x ((x.map (ρ l.prod)).map (ρ a)) ^ 2
        ≤ (flagDist x (x.map (ρ a)) + flagDist x (x.map (ρ l.prod))) ^ 2 :=
          pow_le_pow_left₀ hdist0 htri' 2
      _ ≤ (l.length + 1) * (flagDist x (x.map (ρ a)) ^ 2 +
            (l.map fun a => flagDistSq x (x.map (ρ a))).sum) :=
          sq_add_le_succ _ _ _ _ hv hQ ih
      _ = ((l.length + 1 : ℕ) : ℝ) * (flagDist x (x.map (ρ a)) ^ 2 +
            (l.map fun a => flagDistSq x (x.map (ρ a))).sum) := by push_cast; ring

/-- `e_ij(c) = e_ij(1)^c` in `SL₃(F_p)`. -/
theorem slElem_eq_pow {p : ℕ} [Fact p.Prime] {i j : Fin 3} (h : i ≠ j) (c : ZMod p) :
    slElem h c = (slElem h (1 : ZMod p)) ^ c.val := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow]
  show transvection i j c = transvection i j 1 ^ c.val
  have key : ∀ n : ℕ, transvection i j (1 : ZMod p) ^ n = transvection i j (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, transvection_mul_transvection_same _ _ h]
      push_cast
      rfl
  rw [key, ZMod.natCast_zmod_val]

/-- `dim k[A B A⁻¹] = dim k[B]`. -/
theorem finrank_adjoin_conj (e : V ≃ₗ[k] V) (B : Module.End k V) :
    finrank k (Algebra.adjoin k {(e.conjAlgEquiv k) B}) = finrank k (Algebra.adjoin k {B}) := by
  have h := Algebra.adjoin_image k
    ((e.conjAlgEquiv k : Module.End k V ≃ₐ[k] Module.End k V) :
      Module.End k V →ₐ[k] Module.End k V) {B}
  simp only [AlgEquiv.coe_toAlgHom, Set.image_singleton] at h
  rw [h]
  exact ((Subalgebra.equivMapOfInjective _ _ (e.conjAlgEquiv k).injective).toLinearEquiv.finrank_eq).symm

/-- The root elements `e_ij(1)` of `SL₃` are all conjugate to `e_01(1)`. -/
theorem exists_conj {p : ℕ} [Fact p.Prime] {i j : Fin 3} (h : i ≠ j) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      slElem h (1 : ZMod p) * g = g * slElem (show (0 : Fin 3) ≠ 1 by decide) 1 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · exact ⟨1, by simp⟩
  · refine ⟨⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by simp [Matrix.det_fin_three]⟩, Subtype.ext ?_⟩
    show transvection (0 : Fin 3) 2 (1 : ZMod p) * !![1, 0, 0; 0, 0, -1; 0, 1, 0] = !![1, 0, 0; 0, 0, -1; 0, 1, 0] * transvection 0 1 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, transvection, Matrix.one_apply,
        Matrix.single_apply]
  · refine ⟨⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩, Subtype.ext ?_⟩
    show transvection (1 : Fin 3) 0 (1 : ZMod p) * !![0, 1, 0; 1, 0, 0; 0, 0, -1] = !![0, 1, 0; 1, 0, 0; 0, 0, -1] * transvection 0 1 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, transvection, Matrix.one_apply,
        Matrix.single_apply]
  · exact absurd rfl h
  · refine ⟨⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by simp [Matrix.det_fin_three]⟩, Subtype.ext ?_⟩
    show transvection (1 : Fin 3) 2 (1 : ZMod p) * !![0, 0, 1; 1, 0, 0; 0, 1, 0] = !![0, 0, 1; 1, 0, 0; 0, 1, 0] * transvection 0 1 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, transvection, Matrix.one_apply,
        Matrix.single_apply]
  · refine ⟨⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by simp [Matrix.det_fin_three]⟩, Subtype.ext ?_⟩
    show transvection (2 : Fin 3) 0 (1 : ZMod p) * !![0, 1, 0; 0, 0, 1; 1, 0, 0] = !![0, 1, 0; 0, 0, 1; 1, 0, 0] * transvection 0 1 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, transvection, Matrix.one_apply,
        Matrix.single_apply]
  · refine ⟨⟨!![0, 0, -1; 0, 1, 0; 1, 0, 0], by simp [Matrix.det_fin_three]⟩, Subtype.ext ?_⟩
    show transvection (2 : Fin 3) 1 (1 : ZMod p) * !![0, 0, -1; 0, 1, 0; 1, 0, 0] = !![0, 0, -1; 0, 1, 0; 1, 0, 0] * transvection 0 1 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, transvection, Matrix.one_apply,
        Matrix.single_apply]
  · exact absurd rfl h

end General

theorem coe_list_prod_slElem {p : ℕ} [Fact p.Prime] (l : List (OffDiag 3 × ZMod p)) :
    (((l.map fun a => slElem a.1.2 a.2).prod : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
      Matrix (Fin 3) (Fin 3) (ZMod p)) = (l.map fun a => transvection a.1.1.1 a.1.1.2 a.2).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, ih, List.map_cons,
      List.prod_cons]
    rfl

/-- **Corollary 6.28**, given the triangle inequality for `d_flag` on `𝒱(V)`. -/
theorem cor_barrier_of_triangle (p : ℕ) [Fact p.Prime] {k : Type} [Field k] {V : Type}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) V) (x : Filt k V)
    (hx : IsWFlag x)
    (htri : ∀ y z w : Filt k V, IsWFlag y → IsWFlag z → IsWFlag w →
      flagDist y w ≤ flagDist y z + flagDist z w) :
    avg (fun g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) => flagDistSq x (x.map (ρ g))) ≤
      2592 * ((finrank k (Algebra.adjoin k
        {ρ (slElem (show (0 : Fin 3) ≠ 1 by decide) (1 : ZMod p))}) : ℝ) - 1) *
        (finrank k (Algebra.adjoin k
          {ρ (slElem (show (0 : Fin 3) ≠ 1 by decide) (1 : ZMod p))}) : ℝ) *
        (2 * (finrank k (Algebra.adjoin k
          {ρ (slElem (show (0 : Fin 3) ≠ 1 by decide) (1 : ZMod p))}) : ℝ) - 1) *
        avg (fun a : OffDiag 3 × Bool =>
          flagDistSq x (x.map (ρ (slElem a.1.2 (if a.2 then (1 : ZMod p) else -1))))) := by
  classical
  set m : ℕ := finrank k (Algebra.adjoin k
    {ρ (slElem (show (0 : Fin 3) ≠ 1 by decide) (1 : ZMod p))}) with hm
  set Sm : ℝ := ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 with hSm
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSm6 := six_sum_sq m
  rw [← hSm] at hSm6
  set A := avg (fun a : OffDiag 3 × Bool =>
    flagDistSq x (x.map (ρ (slElem a.1.2 (if a.2 then (1 : ZMod p) else -1))))) with hA
  have hterm0 : ∀ g, 0 ≤ flagDistSq x (x.map (ρ g)) := fun g =>
    flagDistSq_nonneg hx (isWFlag_map (repE ρ g) hx)
  have hA0 : 0 ≤ A := avg_nonneg fun a => hterm0 _
  have hcardS : Fintype.card (OffDiag 3 × Bool) = 12 := by decide
  -- each root element `e_ij(1)` moves `x` by at most `12 A`
  have hroot : ∀ (i j : Fin 3) (h : i ≠ j), flagDistSq x (x.map (ρ (slElem h (1 : ZMod p)))) ≤ 12 * A := by
    intro i j h
    have hle := Finset.single_le_sum (f := fun a : OffDiag 3 × Bool =>
      flagDistSq x (x.map (ρ (slElem a.1.2 (if a.2 then (1 : ZMod p) else -1)))))
      (fun a _ => hterm0 _) (Finset.mem_univ ((⟨(i, j), h⟩ : OffDiag 3), true))
    simp only [↓reduceIte] at hle
    rw [hA, avg_eq_sum, hcardS]
    push_cast
    linarith
  -- each root element `e_ij(c)` moves `x` by at most `S_m` times `e_ij(1)`
  have hbar : ∀ (i j : Fin 3) (h : i ≠ j) (c : ZMod p),
      flagDistSq x (x.map (ρ (slElem h c))) ≤ Sm * flagDistSq x (x.map (ρ (slElem h 1))) := by
    intro i j h c
    set T := repE ρ (slElem h (1 : ZMod p))
    have hmem : ρ (slElem h c) ∈ Algebra.adjoin k {((T : V ≃ₗ[k] V) : Module.End k V)} := by
      rw [slElem_eq_pow h c, map_pow]
      exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) _
    have hunit : IsUnit (ρ (slElem h c)) := isUnit_equiv (repE ρ (slElem h c))
    have hb := thm_barrier k V T (ρ (slElem h c)) hmem hunit x hx
    obtain ⟨g, hg⟩ := exists_conj (p := p) h
    have hconj : ((T : V ≃ₗ[k] V) : Module.End k V) =
        ((repE ρ g).conjAlgEquiv k) (ρ (slElem (show (0 : Fin 3) ≠ 1 by decide) 1)) := by
      rw [LinearEquiv.conjAlgEquiv_apply]
      show ρ (slElem h 1) = ρ g ∘ₗ ρ (slElem (show (0 : Fin 3) ≠ 1 by decide) 1) ∘ₗ ρ g⁻¹
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, ← mul_assoc,
        ← hg, mul_assoc, mul_inv_cancel, mul_one]
    have hfin : finrank k (Algebra.adjoin k {((T : V ≃ₗ[k] V) : Module.End k V)}) = m := by
      rw [hconj, finrank_adjoin_conj]
    rw [hfin] at hb
    exact hb
  -- every element is a word of length at most `10`
  have hword : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      flagDistSq x (x.map (ρ g)) ≤ 1200 * Sm * A := by
    intro g
    obtain ⟨l, hl, hgl⟩ := sl3_isWord (g : Matrix (Fin 3) (Fin 3) (ZMod p)) g.2
    have hg : g = (l.map fun a => slElem a.1.2 a.2).prod := by
      apply Subtype.ext
      rw [coe_list_prod_slElem]
      exact hgl
    have h1 := flagDistSq_prod_le ρ hx htri (l.map fun a => slElem a.1.2 a.2)
    rw [← hg, List.length_map, List.map_map] at h1
    have h2 : ((l.map ((fun a => flagDistSq x (x.map (ρ a))) ∘ fun a => slElem a.1.2 a.2))).sum ≤
        l.length * (Sm * (12 * A)) := by
      have := List.sum_le_length_nsmul (l.map ((fun a => flagDistSq x (x.map (ρ a))) ∘
        fun a => slElem a.1.2 a.2)) (Sm * (12 * A)) (by
          intro t ht
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
          exact le_trans (hbar _ _ a.1.2 a.2)
            (mul_le_mul_of_nonneg_left (hroot _ _ a.1.2) hSm0))
      rwa [List.length_map, nsmul_eq_mul] at this
    have hl' : (l.length : ℝ) ≤ 10 := by exact_mod_cast hl
    have hB0 : 0 ≤ Sm * (12 * A) := by positivity
    have hsum0 : 0 ≤ ((l.map ((fun a => flagDistSq x (x.map (ρ a))) ∘
        fun a => slElem a.1.2 a.2))).sum :=
      List.sum_nonneg fun t ht => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
        exact hterm0 _
    calc flagDistSq x (x.map (ρ g)) ≤ l.length * ((l.map ((fun a => flagDistSq x (x.map (ρ a))) ∘
          fun a => slElem a.1.2 a.2))).sum := h1
      _ ≤ 10 * (10 * (Sm * (12 * A))) := by
          apply mul_le_mul hl' (le_trans h2 (mul_le_mul_of_nonneg_right hl' hB0)) hsum0
          norm_num
      _ = 1200 * Sm * A := by ring
  -- average over the group
  rw [avg_eq_sum]
  have hG : (0 : ℝ) < Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hG]
  calc ∑ g, flagDistSq x (x.map (ρ g)) ≤ ∑ _g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
        1200 * Sm * A := Finset.sum_le_sum fun g _ => hword g
    _ = 1200 * Sm * A * Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hG.le
        have : 2592 * ((m : ℝ) - 1) * m * (2 * m - 1) = 15552 * Sm := by linarith
        rw [this]
        nlinarith

end Flg

end PaperIII
