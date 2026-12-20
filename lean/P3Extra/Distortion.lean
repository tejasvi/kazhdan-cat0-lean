import P3Extra.DistExp
import P3Extra.DistTransport
import PaperIII.Proofs.Algebra.CorFF
import PaperIII.Proofs.Flags.Dist5
import PaperIII.Proofs.Bplus.Poincare
import PaperIII.Proofs.CAT0.LemIN
import PaperIII.Statements.Sanity
/-!
# Theorem 6.14(ii): the Euclidean distortion of `𝒱(k^n)` is at least `c n` (`main.tex` l.1100)

"If `𝒱(F_p^{3D})` embedded into a Hilbert space with distortion `c_2`, then
`γ(G, 𝒱(F_p^{3D})) ≤ c_2² γ_H(G)` for every `G`, so `c_2(𝒱(F_p^{3D}))² ≥ (D² − D + 2)/γ_*`. By
Corollary 4.3(iii),(iv), `c_2(𝒱(k^n)) ≥ c_2(𝒱(F_p^{3⌊n/3⌋}))`. For `n ≥ 6` we have `D = ⌊n/3⌋ ≥ 2`,
as Corollary 6.2 requires. Then `D² − D + 2 ≥ D²/2 ≥ n²/72`, which gives (ii). For `2 ≤ n ≤ 5` the
trivial bound `c_2 ≥ 1` suffices after shrinking `c`."

* `gammaCay_VB_le`: for an embedding `h` of the weighted flags into a Hilbert space with
  `d ≤ |h x − h y| ≤ c d`, `γ(Cay(Q,S), 𝒱(V)) ≤ c² γ_H(Cay(Q,S))` (the Hilbert-space Poincaré
  inequality with constant `γ_H`).
* `one_le_of_euclDistortionLE`: `c_2(𝒱(k^n)) ≥ 1` for `n ≥ 2` (two weighted flags at positive
  distance).
* `thm_distortion_ii_rel`: with `γ_*` the bound of `DistExp.ff3_gammaH_bound` (made `≥ 1`), the
  constant `c = 1/√(72 γ_*)` works for every field of positive characteristic and every `n ≥ 2`.
-/

namespace P3Extra

open PaperIII Module

namespace Distortion

/-- **Poincaré constants under a bi-Lipschitz embedding into a Hilbert space**: if
`d(x,y) ≤ |h x − h y| ≤ c d(x,y)` on the weighted flags of `V`, then
`γ(Cay(Q,S), 𝒱(V)) ≤ c² γ_H(Cay(Q,S))`. -/
theorem gammaCay_VB_le {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {Q I : Type} [Group Q] [Fintype Q] [Fintype I] (s : I → Q) (hfin : gammaHCay s ≠ ⊤)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (h : Filt k V → H) (c : ℝ)
    (hh : ∀ x ∈ {x : Filt k V | IsWFlag x}, ∀ y ∈ {x : Filt k V | IsWFlag x},
      flagDist x y ≤ ‖h x - h y‖ ∧ ‖h x - h y‖ ≤ c * flagDist x y) :
    gammaCay s (VB.dist : VB k V → VB k V → ℝ) ≤ ENNReal.ofReal (c ^ 2 * (gammaHCay s).toReal) := by
  have hpt : ∀ x y : VB k V, VB.dist x y ^ 2 ≤ ‖h x.1 - h y.1‖ ^ 2 ∧
      ‖h x.1 - h y.1‖ ^ 2 ≤ c ^ 2 * VB.dist x y ^ 2 := by
    intro x y
    obtain ⟨h1, h2⟩ := hh x.1 x.2 y.1 y.2
    have hd : 0 ≤ VB.dist x y := Real.sqrt_nonneg _
    refine ⟨pow_le_pow_left₀ hd h1 2, ?_⟩
    have h3 : ‖h x.1 - h y.1‖ ≤ |c| * VB.dist x y :=
      h2.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hd)
    calc ‖h x.1 - h y.1‖ ^ 2 ≤ (|c| * VB.dist x y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = c ^ 2 * VB.dist x y ^ 2 := by rw [mul_pow, sq_abs]
  unfold gammaCay
  refine CAT0.gammaArc_le_ofReal (cayArc s) _ (by positivity) fun f => ?_
  have hP := Bplus.hilbert_poincare_gammaH (cayArc s) hfin (fun q => h (f q).1)
  unfold pairEnergy arcEnergy
  calc avg (fun uv : Q × Q => VB.dist (f uv.1) (f uv.2) ^ 2)
      ≤ avg (fun uv : Q × Q => ‖h (f uv.1).1 - h (f uv.2).1‖ ^ 2) :=
        ThmD.avg_mono fun uv => (hpt _ _).1
    _ ≤ (gammaHArc (cayArc s)).toReal *
          avg (fun e : Q × I => ‖h (f (cayArc s e).1).1 - h (f (cayArc s e).2).1‖ ^ 2) := hP
    _ ≤ (gammaHArc (cayArc s)).toReal *
          avg (fun e : Q × I => c ^ 2 * VB.dist (f (cayArc s e).1) (f (cayArc s e).2) ^ 2) :=
        mul_le_mul_of_nonneg_left (ThmD.avg_mono fun e => (hpt _ _).2) ENNReal.toReal_nonneg
    _ = c ^ 2 * (gammaHCay s).toReal *
          avg (fun e : Q × I => VB.dist (f (cayArc s e).1) (f (cayArc s e).2) ^ 2) := by
        rw [ThmD.avg_const_mul]
        unfold gammaHCay
        ring

/-- Two weighted flags of `k^n` (`n ≥ 2`) at positive distance: a frame point and the apex. -/
theorem exists_pos_flagDist (k : Type) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : Filt k (Fin n → k), IsWFlag x ∧ IsWFlag y ∧ 0 < flagDist x y := by
  let b := Pi.basisFun k (Fin n)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let lam : Fin n → ℝ := Pi.single i0 1 - Pi.single i1 1
  have hsum : ∑ i, lam i = 0 := by simp [lam, Finset.sum_sub_distrib]
  refine ⟨flagOfFrame b lam, apex k (Fin n → k), Flg.isWFlag_flagOfFrame b lam hsum, isWFlag_apex,
    ?_⟩
  have hnorm := Flg.flagNorm_flagOfFrame b lam
  unfold flagNorm at hnorm
  rw [hnorm]
  apply Real.sqrt_pos.mpr
  have h0 : lam i0 = 1 := by simp [lam, hne]
  calc (0 : ℝ) < lam i0 ^ 2 := by rw [h0]; norm_num
    _ ≤ ∑ i, lam i ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg (lam i)) (Finset.mem_univ i0)

/-- A distortion constant is at least `1` if two points are at positive distance. -/
theorem one_le_of_embed {k V : Type} [Field k] [AddCommGroup V] [Module k V] {x y : Filt k V}
    (hx : IsWFlag x) (hy : IsWFlag y) (hxy : 0 < flagDist x y) {H : Type} [NormedAddCommGroup H]
    (h : Filt k V → H) {c : ℝ}
    (hh : ∀ x ∈ {x : Filt k V | IsWFlag x}, ∀ y ∈ {x : Filt k V | IsWFlag x},
      flagDist x y ≤ ‖h x - h y‖ ∧ ‖h x - h y‖ ≤ c * flagDist x y) : 1 ≤ c := by
  obtain ⟨h1, h2⟩ := hh x hx y hy
  have h3 : 1 * flagDist x y ≤ c * flagDist x y := by linarith
  exact le_of_mul_le_mul_right h3 hxy

/-- **The trivial bound `c_2(𝒱(k^n)) ≥ 1`** (`n ≥ 2`). -/
theorem one_le_of_euclDistortionLE (k : Type) [Field k] {n : ℕ} (hn : 2 ≤ n) {B : ℝ}
    (hB : EuclDistortionLE {x : Filt k (Fin n → k) | IsWFlag x} flagDist B) : 1 ≤ B := by
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_pos_flagDist k hn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨H, _, _, _, h, c, hc, hh⟩ := hB ε hε
  exact (one_le_of_embed hx hy hxy h hh).trans hc

/-- **The main estimate** (`n ≥ 6`): if `γ_H(G_f) ≤ C'` for the graphs of Corollary 6.2 with `n = 3`,
then `D² − D + 2 ≤ (B + ε)² C'` for `D = ⌊n/3⌋`, every `ε > 0` and every `B ≥ c_2(𝒱(k^n))`. -/
theorem main_estimate {C' : ℝ} (hC0 : 0 ≤ C')
    (hC : ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)), Irreducible f →
      gammaHCay (ffGens p 3 f) ≤ ENNReal.ofReal C')
    (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (hn : 6 ≤ n) {B : ℝ}
    (hB : EuclDistortionLE {x : Filt k (Fin n → k) | IsWFlag x} flagDist B) {ε : ℝ} (hε : 0 < ε) :
    ((n / 3 : ℕ) : ℝ) ^ 2 - (n / 3 : ℕ) + 2 ≤ (B + ε) ^ 2 * C' := by
  obtain ⟨f, hf, hdeg⟩ := DistExp.exists_irreducible_natDegree_eq p (D := n / 3) (by omega)
  have hD2 : 2 ≤ f.natDegree := by rw [hdeg]; omega
  have h3D : 3 * f.natDegree ≤ n := by rw [hdeg]; omega
  have hbound := cor_ff_bound p 3 le_rfl f hf hD2
  have hB' := DistTransport.euclDistortionLE_restrict p k h3D hB
  have : Finite (AdjoinRoot f) := DistExp.finite_adjoinRoot hf
  have : Fintype (Matrix.SpecialLinearGroup (Fin 3) (AdjoinRoot f)) := Fintype.ofFinite _
  have hγ := hC p f hf
  have hfin : gammaHCay (ffGens p 3 f) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ
  have hγC : (gammaHCay (ffGens p 3 f)).toReal ≤ C' := by
    have h1 := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hγ
    rwa [ENNReal.toReal_ofReal hC0] at h1
  obtain ⟨H, _, _, _, h, c, hc, hh⟩ := hB' ε hε
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_pos_flagDist (ZMod p) (n := 3 * f.natDegree) (by omega)
  have hc1 : 1 ≤ c := one_le_of_embed hx hy hxy h hh
  have hgam := gammaCay_VB_le (ffGens p 3 f) hfin h c hh
  have hK := (hbound.trans hgam)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hK
  rw [hdeg] at hK
  norm_num at hK
  have hcB : c ^ 2 ≤ (B + ε) ^ 2 := pow_le_pow_left₀ (by linarith) hc 2
  have hγ0 : 0 ≤ (gammaHCay (ffGens p 3 f)).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul hcB hγC hγ0 (sq_nonneg (B + ε))]

end Distortion

open Distortion in
/-- **Theorem 6.14(ii)** (`main.tex` l.1092, l.1100), relative to `H_EJZ_EL`. -/
theorem thm_distortion_ii_rel : stmt_thm_distortion_ii_rel := by
  intro hEJZ
  obtain ⟨C, hC⟩ := DistExp.ff3_gammaH_bound hEJZ
  set C' : ℝ := max (C : ℝ) 1 with hC'def
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hCC' : ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)), Irreducible f →
      gammaHCay (ffGens p 3 f) ≤ ENNReal.ofReal C' := fun p _ f hf =>
    (hC p f hf).trans (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hpos : 0 < 72 * C' := by linarith
  have hs5 : 5 ≤ Real.sqrt (72 * C') := by
    rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  refine ⟨1 / Real.sqrt (72 * C'), by positivity, fun k _ p _ _ n hn B hB => ?_⟩
  have hB1 : 1 ≤ B := one_le_of_euclDistortionLE k hn hB
  rcases lt_or_ge n 6 with h6 | h6
  · have hn5 : (n : ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
    calc 1 / Real.sqrt (72 * C') * n ≤ 1 / 5 * 5 :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) hs5) hn5 (Nat.cast_nonneg _)
            (by norm_num)
      _ = 1 := by norm_num
      _ ≤ B := hB1
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hK := main_estimate (by linarith) hCC' k p h6 hB hε
    set D : ℝ := ((n / 3 : ℕ) : ℝ) with hDdef
    have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast (by omega : 2 ≤ n / 3)
    have hnD : (n : ℝ) ≤ 3 * D + 2 := by rw [hDdef]; exact_mod_cast (by omega : n ≤ 3 * (n / 3) + 2)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hn72 : (n : ℝ) ^ 2 ≤ 72 * (D ^ 2 - D + 2) := by
      nlinarith [sq_nonneg (D - 1), mul_nonneg (sub_nonneg.mpr hnD) (by linarith : (0 : ℝ) ≤ 3 * D + 2 + n)]
    have hBε : 0 ≤ B + ε := by linarith
    have hsq : (1 / Real.sqrt (72 * C') * n) ^ 2 = (n : ℝ) ^ 2 / (72 * C') := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hpos.le]
      ring
    have hle : (1 / Real.sqrt (72 * C') * n) ^ 2 ≤ (B + ε) ^ 2 := by
      rw [hsq, div_le_iff₀ hpos]
      nlinarith [hK, hn72]
    exact (sq_le_sq₀ (by positivity) hBε).mp hle

end P3Extra
