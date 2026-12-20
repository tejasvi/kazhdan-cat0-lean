import P3Heis.Spec
import PaperIII.Proofs.Algebra.ExpInfra
import PaperIII.Proofs.Algebra.CorURExp
import PaperIII.Proofs.Algebra.RandomSubspace
import P23.Lubotzky

/-!
# The images `G_W` of `EL_n(R)` in `GL(Wⁿ)` form an expander family

Let `k` be a finite field, `R` a `k`-algebra generated as a ring by a finite set `X ∋ 1`, `n ≥ 3`, and `W_j` simple
`R`-modules of finite, unbounded `k`-dimension. Relative to property (T) of `EL_n(R)` (`H_EJZ_EL`), the Cayley graphs
`Cay(G_{W_j}, S)` of the images `G_{W_j} ⊆ GL_k(W_jⁿ)` of `EL_n(R)`, with `S` the elementary matrices
`e_ij(x)^{±1}`, `x ∈ X`, form a bounded-degree expander family (`isExpanderFamily_imageEL`):

* `matEndHom`: the action of `M_n(R)` on `Wⁿ`, `(A v)_i = ∑_j A_ij v_j`; on `EL_n(R)` it gives a surjection
  `elActW : EL_n(R) → G_W` sending `e_ij(r)` to the automorphism `elemGL` (`unitsMap_elU`, `elAct_range`);
* `elFam X`: the family `e_ij(x)^{±1}` in `EL_n(R)`; it is symmetric and generates `EL_n(R)` (`elFam_symm`,
  `elFam_gen`), so its image `elemFamily X` is symmetric and generates `G_W` (`elemFamily_symm_gen`);
* `card_le_card_imageEL`: `|W| ≤ |G_W|`, since `e_12(r)` moves `e_2 w₀` to `e_2 w₀ + e_1 r w₀` and `R w₀ = W`;
* the uniform bound on `γ_H` is Lubotzky's Proposition 3.3.1 for `EL_n(R)` (`L3.gammaHCay_bound_of_EL`).
-/

namespace P3Heis

open PaperIII PaperIII.L3 Module

namespace HeisOf

section Family

variable {R : Type*} [Ring R] {n : ℕ}

/-- The family `e_ij(x)^{±1}` (`i ≠ j`, `x ∈ X`) in `EL_n(R)`. -/
noncomputable def elFam (X : Finset R) (a : OffDiag n × X × Bool) : ELn n R :=
  ⟨elU a.1.2 (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)), elU_mem_ELn _ _⟩

theorem elFam_symm (X : Finset R) : IsSymmFamily (elFam (n := n) X) := by
  refine ⟨signFlip, fun a => ?_⟩
  apply Subtype.ext
  show elU a.1.2 (if !a.2.2 then (a.2.1 : R) else -(a.2.1 : R)) =
    (elU a.1.2 (if a.2.2 then (a.2.1 : R) else -(a.2.1 : R)))⁻¹
  rw [← elU_neg]
  congr 1
  cases a.2.2 <;> simp

/-- For `n ≥ 3`, `1 ∈ X` and `X` generating `R` as a ring, the family `e_ij(x)^{±1}` generates `EL_n(R)`. -/
theorem elFam_gen (hn : 3 ≤ n) (X : Finset R) (h1 : (1 : R) ∈ X)
    (hX : Subring.closure (X : Set R) = ⊤) : Generates (elFam (n := n) X) := by
  apply generates_of_closure_eq
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    exact (elFam X a).2
  · refine (ELn_eq_elGroupU hn (X : Set R) h1 hX).le.trans ?_
    rw [elGroupU, Subgroup.closure_le]
    rintro _ ⟨i, j, h, x, hx, rfl⟩
    refine Subgroup.subset_closure ⟨(⟨(i, j), h⟩, ⟨x, hx⟩, true), ?_⟩
    show elU h (if true = true then x else -x) = elU h x
    simp

end Family

section Action

variable (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R]
  (W : Type*) [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W] (n : ℕ)

/-- The action of a matrix `A ∈ M_n(R)` on `Wⁿ`: `(A v)_i = ∑_j A_ij v_j`, a `k`-linear map. -/
noncomputable def matEnd (A : Matrix (Fin n) (Fin n) R) : Module.End k (Fin n → W) where
  toFun v i := ∑ j, A i j • v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem matEnd_apply (A : Matrix (Fin n) (Fin n) R) (v : Fin n → W) (i : Fin n) :
    matEnd k W n A v i = ∑ j, A i j • v j := rfl

/-- The action of `M_n(R)` on `Wⁿ` is multiplicative. -/
noncomputable def matEndHom : Matrix (Fin n) (Fin n) R →* Module.End k (Fin n → W) where
  toFun := matEnd k W n
  map_one' := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [matEnd_apply, Matrix.one_apply, ite_smul]
  map_mul' A B := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp only [matEnd_apply, Module.End.mul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
      mul_smul]
    exact Finset.sum_comm

theorem matEndHom_apply (A : Matrix (Fin n) (Fin n) R) : matEndHom k W n A = matEnd k W n A := rfl

theorem matEnd_elem {i j : Fin n} (h : i ≠ j) (r : R) (v : Fin n → W) :
    matEnd k W n (1 + Matrix.single i j r) v = Function.update v i (v i + r • v j) := by
  funext l
  rw [matEnd_apply]
  by_cases hl : l = i
  · subst hl
    simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_smul, Finset.sum_add_distrib,
      ite_smul]
  · simp [Matrix.add_apply, Matrix.one_apply, ite_smul, hl, Ne.symm hl]

/-- `e_ij(r)` acts on `Wⁿ` as `elemGL`. -/
theorem unitsMap_elU {i j : Fin n} (h : i ≠ j) (r : R) :
    Units.map (matEndHom (R := R) k W n) (elU h r) = elemGL (k := k) (W := W) h r := by
  apply Units.ext
  refine LinearMap.ext fun v => ?_
  rw [elemGL_apply]
  exact matEnd_elem k W n h r v

variable (R) in
/-- The action of `EL_n(R)` on `Wⁿ`. -/
noncomputable def elAct : ELn n R →* LinearMap.GeneralLinearGroup k (Fin n → W) :=
  (Units.map (matEndHom (R := R) k W n)).comp (ELn n R).subtype

variable (R) in
/-- The image of `EL_n(R)` in `GL_k(Wⁿ)` is `G_W`. -/
theorem elAct_range : (elAct k R W n).range = imageEL k R W n := by
  apply le_antisymm
  · have hmap : (ELn n R).map (Units.map (matEndHom (R := R) k W n)) ≤ imageEL k R W n := by
      rw [ELn, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨u, ⟨ij, r, hu⟩, rfl⟩
      have hu' : u = elU ij.2 r := Units.ext hu
      rw [hu', unitsMap_elU]
      exact elemGL_mem_imageEL ij.2 r
    rintro _ ⟨g, rfl⟩
    exact hmap ⟨g.1, g.2, rfl⟩
  · rw [imageEL, Subgroup.closure_le]
    rintro _ ⟨ij, r, rfl⟩
    exact ⟨⟨elU ij.2 r, elU_mem_ELn ij.2 r⟩, unitsMap_elU k W n ij.2 r⟩

variable (R) in
/-- The surjection `EL_n(R) → G_W`. -/
noncomputable def elActW : ELn n R →* imageEL k R W n :=
  (elAct k R W n).codRestrict (imageEL k R W n) fun g => (elAct_range k R W n).le ⟨g, rfl⟩

variable (R) in
theorem elActW_surjective : Function.Surjective (elActW k R W n) := by
  intro y
  obtain ⟨g, hg⟩ := (elAct_range k R W n).ge y.2
  exact ⟨g, Subtype.ext hg⟩

variable (R) in
theorem elActW_elFam (X : Finset R) (a : OffDiag n × X × Bool) :
    elActW k R W n (elFam X a) = elemFamily (k := k) (W := W) X a :=
  Subtype.ext (unitsMap_elU k W n a.1.2 _)

variable {n} in
/-- The family `e_ij(x)^{±1}`, `x ∈ X`, is symmetric and generates `G_W` (`n ≥ 3`, `1 ∈ X`, `X` generating `R`). -/
theorem elemFamily_symm_gen (hn : 3 ≤ n) (X : Finset R) (h1 : (1 : R) ∈ X)
    (hX : Subring.closure (X : Set R) = ⊤) :
    IsSymmFamily (elemFamily (k := k) (W := W) (n := n) X) ∧
      Generates (elemFamily (k := k) (W := W) (n := n) X) := by
  have heq : elemFamily (k := k) (W := W) (n := n) X = ⇑(elActW k R W n) ∘ elFam X :=
    funext fun a => (elActW_elFam k R W n X a).symm
  rw [heq]
  obtain ⟨σ, hσ⟩ := elFam_symm (n := n) X
  refine ⟨⟨σ, fun a => ?_⟩, ?_⟩
  · simp only [Function.comp_apply, hσ, map_inv]
  · have hg : Subgroup.closure (Set.range (elFam (n := n) X)) = ⊤ := elFam_gen hn X h1 hX
    unfold Generates
    rw [Set.range_comp, ← MonoidHom.map_closure, hg, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top_of_surjective _ (elActW_surjective k R W n)

variable {n} in
/-- `|W| ≤ |G_W|` for a simple `R`-module `W` and `n ≥ 2`. -/
theorem card_le_card_imageEL [Finite k] [FiniteDimensional k W] [IsSimpleModule R W] (hn : 2 ≤ n) :
    Nat.card W ≤ Nat.card (imageEL k R W n) := by
  have := imageEL_finite (k := k) (R := R) (W := W) (n := n)
  have := IsSimpleModule.nontrivial R W
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  refine Nat.card_le_card_of_surjective (fun g : imageEL k R W n =>
    ((g : LinearMap.GeneralLinearGroup k (Fin n → W)) : Module.End k (Fin n → W)) (Pi.single j w₀) i) ?_
  intro w
  have hw : w ∈ Submodule.span R {w₀} := (IsSimpleModule.span_singleton_eq_top R hw₀) ▸ Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw
  refine ⟨⟨elemGL hij r, elemGL_mem_imageEL hij r⟩, ?_⟩
  show ((elemGL (k := k) hij r : LinearMap.GeneralLinearGroup k (Fin n → W)) : Module.End k (Fin n → W))
    (Pi.single j w₀) i = w
  rw [elemGL_apply]
  simp [hij, hr]

end Action

/-- **The graphs `Cay(G_{W_j}, S)` form an expander family**, relative to `H_EJZ_EL`: `k` a finite field, `R` a
`k`-algebra generated as a ring by a finite `X ∋ 1`, `n ≥ 3`, `W_j` simple `R`-modules of finite and unbounded
`k`-dimension. -/
theorem isExpanderFamily_imageEL (hEJZ : H_EJZ_EL) (k : Type) [Field k] [Finite k] {R : Type} [Ring R]
    [Algebra k R] (X : Finset R) (h1 : (1 : R) ∈ X) (hX : Subring.closure (X : Set R) = ⊤) {n : ℕ}
    (hn : 3 ≤ n) (W : ℕ → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)] [∀ j, Module k (W j)]
    [∀ j, IsScalarTower k R (W j)] [∀ j, FiniteDimensional k (W j)]
    (hs : ∀ j, IsSimpleModule R (W j)) (hunb : ∀ N : ℕ, ∃ j, N ≤ finrank k (W j)) :
    IsExpanderFamily (fun j => imageEL k R (W j) n) (fun _ => OffDiag n × X × Bool)
      (fun _j => elemFamily X) := by
  have hfin : ∀ j, Finite (imageEL k R (W j) n) := fun j => imageEL_finite
  have hne : Nonempty (OffDiag n × X × Bool) :=
    ⟨(⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩, ⟨1, h1⟩, true)⟩
  obtain ⟨C, hC⟩ := gammaHCay_bound_of_EL hEJZ PaperIII.P23.H_Lubotzky_holds X hX hn (elFam X)
    (elFam_symm X) (elFam_gen hn X h1 hX) (fun j => imageEL k R (W j) n) (fun j => elActW k R (W j) n)
    (fun j => elActW_surjective k R (W j) n)
  refine ⟨fun j => ⟨hfin j, inferInstance, hne⟩, ⟨Nat.card (OffDiag n × X × Bool), fun _ => le_rfl⟩,
    fun N => ?_, fun j => elemFamily_symm_gen k (W j) hn X h1 hX, ⟨C, fun j => ?_⟩⟩
  · obtain ⟨j, hj⟩ := hunb N
    refine ⟨j, ?_⟩
    have := hs j
    have h2 : 2 ≤ Nat.card k := Finite.one_lt_card
    calc N ≤ finrank k (W j) := hj
      _ ≤ 2 ^ finrank k (W j) := Nat.lt_two_pow_self.le
      _ ≤ Nat.card k ^ finrank k (W j) := Nat.pow_le_pow_left h2 _
      _ = Nat.card (W j) := Module.natCard_eq_pow_finrank.symm
      _ ≤ Nat.card (imageEL k R (W j) n) := card_le_card_imageEL k (W j) (by omega)
  · have heq : (fun a => elActW k R (W j) n (elFam X a)) = elemFamily (k := k) (W := W j) (n := n) X :=
      funext fun a => elActW_elFam k R (W j) n X a
    have h := hC j
    rw [heq] at h
    exact h

end HeisOf

end P3Heis
