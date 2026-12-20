import P3AllPrimes.WalksP
import PaperIII.Proofs.Aprime.FPIndex
/-!
# Proposition 3.18 (finite index) over `F_p`, main.tex l.516–526 and Remark 3.21

`m = M'`. Every `a ∈ R_{≥2m}` is an `F_p`-linear combination of classes of words `uv` with
`|u|, |v| ≥ m`, and `z_ij(bb', r) = [e_jh(rb) e_ih(b), e_hi(-b'r) e_hj(b')]` has all its factors in
`π(Λ_L)` by Lemma 3.16 over `F_p`; `z_ij(·, r)` is additive in the first argument, so `F_p`-multiples
are handled by repeated addition. With Lemma 3.17 (`H_STV`), `π(𝒦) ≤ EL_12(R, R_{≥2m}) ≤ π(Λ_L)` for
the normal closure `𝒦` of the roots with entries in `R_{≥2m}`, and `Δ/𝒦 ≅ St_12(R/R_{≥2m})` by (S6)
and (S4). The group-theoretic steps are characteristic-free.
-/

namespace P3AllPrimes

open PaperIII PaperIII.Aprime WordBasisP

namespace FPIndexP

/-- A map `f` from an additive monoid to a group with `f 0 = 1` and `f (a + b) = f a f b` sends
`n • x` into every subgroup containing `f x`. -/
theorem nsmul_mem {M G : Type*} [AddMonoid M] [Group G] (f : M → G) (hf0 : f 0 = 1)
    (hfa : ∀ a b, f (a + b) = f a * f b) (H : Subgroup G) {x : M} (hx : f x ∈ H) :
    ∀ n : ℕ, f (n • x) ∈ H
  | 0 => by rw [zero_nsmul, hf0]; exact one_mem _
  | n + 1 => by rw [succ_nsmul, hfa]; exact mul_mem (nsmul_mem f hf0 hfa H hx n) hx

/-- The same for `F_p`-multiples, `p` prime: `c • x = n • x` for a natural number `n`. -/
theorem zmod_smul_mem {p : ℕ} [Fact p.Prime] {M G : Type*} [AddCommMonoid M] [Module (ZMod p) M]
    [Group G] (f : M → G) (hf0 : f 0 = 1) (hfa : ∀ a b, f (a + b) = f a * f b) (H : Subgroup G)
    {x : M} (hx : f x ∈ H) (c : ZMod p) : f (c • x) ∈ H := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [Nat.cast_smul_eq_nsmul (ZMod p)]
  exact nsmul_mem f hf0 hfa H hx n

variable {p : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra (ZMod p) R] {X : Type}
  {cls : FreeMonoid X →* R}

/-- `z_ij(a, c) ∈ π(Λ_L)` for `a ∈ R_{≥2M'}` (main.tex l.521–525), over `F_p`. -/
theorem zU_mem_map_p (hB : H_DM_basis cls p) {L a₀ : ℕ} (hL : 1 ≤ L) (ha₀ : 1 ≤ a₀) {i j : Fin 12}
    (h : i ≠ j) {a : R} (ha : a ∈ Rge cls (2 * (24 * L ^ 2 * a₀ + 2 * L))) (c : R) :
    zU h a c ∈ (LambdaL cls L a₀).map (stPi 12 R) := by
  set m := 24 * L ^ 2 * a₀ + 2 * L with hm
  have hG : ∀ (x y : Fin 12) (hxy : x ≠ y) (t : R), t ∈ Rge cls m →
      eU hxy t ∈ (LambdaL cls L a₀).map (stPi 12 R) := fun x y hxy t ht =>
    ⟨St.x hxy t, lem_walks_p p R X cls hB L a₀ hL ha₀ x y hxy t ht, stPi_x hxy t⟩
  obtain ⟨k, hki, hkj⟩ := exists_third i j
  rw [mem_Rge_iff_p cls hB.2.2.2.1] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    let u : FreeMonoid X := FreeMonoid.ofList (w.toList.take m)
    let v : FreeMonoid X := FreeMonoid.ofList (w.toList.drop m)
    have huv : u * v = w := by
      apply FreeMonoid.toList.injective
      rw [FreeMonoid.toList_mul]
      exact List.take_append_drop m w.toList
    have hu : m ≤ u.length := by
      show m ≤ (w.toList.take m).length
      rw [List.length_take]
      have : w.toList.length = w.length := rfl
      omega
    have hv : m ≤ v.length := by
      show m ≤ (w.toList.drop m).length
      rw [List.length_drop]
      have : w.toList.length = w.length := rfl
      omega
    rw [← huv, map_mul]
    exact zU_mul_mem _ (Rge cls m) hG h hki hkj (cls_mem_Rge cls hu) (cls_mem_Rge cls hv) c
  | zero => rw [zU_zero]; exact one_mem _
  | add x y _ _ hx hy => rw [zU_add]; exact mul_mem hx hy
  | smul c' x _ hx =>
    exact zmod_smul_mem (fun b => zU h b c) (zU_zero h c) (fun b b' => zU_add h b b' c) _ hx c'

/-- `𝒦 ≤ Λ'_L` for the normal closure `𝒦` of the roots with entries in `R_{≥2M'}`, over `F_p`. -/
theorem normalClosure_le_LambdaL'_p (hSTV : H_STV) (hB : H_DM_basis cls p) {L a₀ : ℕ} (hL : 1 ≤ L)
    (ha₀ : 1 ≤ a₀) :
    Subgroup.normalClosure {g : St 12 R | ∃ (i j : Fin 12) (h : i ≠ j) (a : R),
      a ∈ Rge cls (2 * (24 * L ^ 2 * a₀ + 2 * L)) ∧ g = St.x h a} ≤ LambdaL' cls L a₀ := by
  set K := Rge cls (2 * (24 * L ^ 2 * a₀ + 2 * L))
  rw [LambdaL', ← Subgroup.map_le_iff_le_comap]
  have h1 : (Subgroup.normalClosure {g : St 12 R | ∃ (i j : Fin 12) (h : i ≠ j) (a : R),
      a ∈ K ∧ g = St.x h a}).map (stPi 12 R) ≤ ELrel 12 R K := by
    rw [Subgroup.normalClosure, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, ⟨i, j, h, a, ha, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
    refine Subgroup.subset_closure ⟨stPi 12 R g, range_stPi_le 12 R ⟨g, rfl⟩, i, j, h, a, ha, ?_⟩
    rw [map_mul, map_mul, map_inv, stPi_x]
  refine h1.trans ?_
  rw [hSTV R K 12 (by norm_num), Subgroup.closure_le]
  rintro _ ⟨i, j, h, a, c, ha, rfl⟩
  exact zU_mem_map_p hB hL ha₀ h ha c

end FPIndexP

open FPIndexP

/-- **Proposition 3.18 over `F_p`.** -/
theorem prop_fpindex_p : stmt_prop_fpindex_p := by
  intro p _ R _ _ X cls hSTV hker hB hfin hG L a₀ hL ha₀
  set m := 24 * L ^ 2 * a₀ + 2 * L with hm
  have : Group.FG (St 12 R) := fg_of_isFinitelyPresented hG.2.1
  have hS6 := hker R (Rge cls (2 * m)) 12 (by norm_num)
  have hfinQ : Finite (St 12 (RmodGe cls (2 * m))) := hfin.1 (2 * m) (by omega)
  set ψ : St 12 R →* St 12 (RmodGe cls (2 * m)) := St.map (redGe cls (2 * m)) with hψ
  have hψsurj : Function.Surjective ψ := St.map_surjective _ (RingCon.mk'_surjective _)
  have hKle := normalClosure_le_LambdaL'_p hSTV hB hL ha₀ (cls := cls)
  rw [← hm] at hKle
  have hkerle : ψ.ker ≤ LambdaL' cls L a₀ := by
    have e : ψ.ker = Subgroup.normalClosure {g : St 12 R | ∃ (i j : Fin 12) (h : i ≠ j) (a : R),
        a ∈ Rge cls (2 * m) ∧ g = St.x h a} := hS6
    rw [e]; exact hKle
  have hidx : ψ.ker.index = Nat.card (St 12 (RmodGe cls (2 * m))) := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hψsurj, Subgroup.card_top]
  have hpos : 0 < Nat.card (St 12 (RmodGe cls (2 * m))) := Nat.card_pos
  have hdvd : (LambdaL' cls L a₀).index ∣ ψ.ker.index := Subgroup.index_dvd_of_le hkerle
  rw [hidx] at hdvd
  have hfi : (LambdaL' cls L a₀).FiniteIndex := ⟨fun h0 => by
    rw [h0, zero_dvd_iff] at hdvd; omega⟩
  have hsup : LambdaL' cls L a₀ = LambdaL cls L a₀ ⊔ stJ 12 R := Subgroup.comap_map_eq _ _
  have hΛD : LambdaL cls L a₀ ≤ Delta2 cls := by
    rw [LambdaL, Subgroup.closure_le]; exact SL_subset_Delta2 cls L a₀ hL ha₀
  have hmod : LambdaL' cls L a₀ ⊓ Delta2 cls = LambdaL cls L a₀ ⊔ (stJ 12 R ⊓ Delta2 cls) := by
    rw [hsup]; exact sup_inf_of_le _ _ _ hΛD
  have : (Delta2 cls).FiniteIndex := hG.2.2.2.2.1
  refine ⟨hsup, hfinQ, hfi, Nat.le_of_dvd hpos hdvd, ?_, hmod, ?_⟩
  · have : (LambdaL cls L a₀ ⊔ stJ 12 R).FiniteIndex := hsup ▸ hfi
    obtain ⟨F, hF, hcl⟩ := exists_finset_closure_eq (LambdaL cls L a₀) (stJ 12 R)
      (SL cls L a₀) rfl
    exact ⟨F, hF, hcl.trans hsup.symm⟩
  · have : (LambdaL cls L a₀ ⊔ (stJ 12 R ⊓ Delta2 cls)).FiniteIndex := by
      rw [← hmod]; infer_instance
    obtain ⟨F, hF, hcl⟩ := exists_finset_closure_eq (LambdaL cls L a₀) (stJ 12 R ⊓ Delta2 cls)
      (SL cls L a₀) rfl
    exact ⟨F, hF, hcl.trans hmod.symm⟩

end P3AllPrimes
