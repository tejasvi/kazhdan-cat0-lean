import PaperIII.Defs.Groups
/-!
# L3: transitivity of elementary groups on nonzero vectors

The proof of Theorem 6.1 (main.tex l.739) and of Theorem 6.19 use that `G_W`, the image of
`EL_n(R)` in `GL_k(Wⁿ)`, is transitive on `Wⁿ ∖ 0`; Corollaries 6.2–6.4 and Theorem 6.5 use the
same for `SL_N` over a field. The paper derives this from `G_W = SL_{nm}(Δ)` (Wedderburn); here it
is proved directly from the simplicity of `W` (`R w = W` for `w ≠ 0`) by elementary moves, which
needs neither Wedderburn nor `EL = SL`.

* `reach_of_moves`: an abstract lemma. If an equivalence relation `Reach` on `ι → W` contains all
  elementary moves `v ~ update v i u` (`i ≠ j`, `v j ≠ 0`, `u` arbitrary), then any two nonzero
  vectors are related.
* `imageEL_transitive`: `G_W` is transitive on `Wⁿ ∖ 0` for a simple module `W`, `n ≥ 2`.
* `SL_transitive`: `SL_ι(F)` is transitive on `F^ι ∖ 0` for a field `F`, `|ι| ≥ 2`.
-/

namespace PaperIII

namespace L3

open Function

section Moves

variable {ι W : Type*} [DecidableEq ι] [Zero W]

/-- Any vector with `v i₀ = w₀ ≠ 0` is related to `Pi.single i₀ w₀`, by clearing the other
coordinates one at a time. -/
theorem reach_single_of_moves [Fintype ι] (Reach : (ι → W) → (ι → W) → Prop)
    (hrefl : ∀ v, Reach v v) (htrans : ∀ u v w, Reach u v → Reach v w → Reach u w)
    (hM : ∀ i j : ι, i ≠ j → ∀ v : ι → W, v j ≠ 0 → ∀ u : W, Reach v (update v i u))
    (i₀ : ι) (v : ι → W) (hv : v i₀ ≠ 0) : Reach v (Pi.single i₀ (v i₀)) := by
  -- clear the coordinates in `T` (not containing `i₀`)
  have key : ∀ T : Finset ι, i₀ ∉ T → Reach v (fun l => if l ∈ T then 0 else v l) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa using hrefl v
    | @insert a T haT ih =>
      intro hi
      have hai : a ≠ i₀ := fun h => hi (h ▸ Finset.mem_insert_self a T)
      have hiT : i₀ ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
      refine htrans _ _ _ (ih hiT) ?_
      have hstep := hM a i₀ hai (fun l => if l ∈ T then 0 else v l) (by simpa [hiT] using hv) 0
      convert hstep using 1
      ext l
      by_cases hl : l = a
      · subst hl
        simp
      · simp [hl]
  convert key (Finset.univ.erase i₀) (by simp) using 1
  ext l
  by_cases hl : l = i₀
  · subst hl
    simp
  · simp [hl]

/-- **Elementary moves give transitivity.** If an equivalence relation on `ι → W` relates `v` to
every `update v i u` whenever `i ≠ j` and `v j ≠ 0`, then it relates any two nonzero vectors
(`|ι| ≥ 2`). -/
theorem reach_of_moves [Fintype ι] [Nontrivial ι] (Reach : (ι → W) → (ι → W) → Prop)
    (hrefl : ∀ v, Reach v v) (hsymm : ∀ v w, Reach v w → Reach w v)
    (htrans : ∀ u v w, Reach u v → Reach v w → Reach u w)
    (hM : ∀ i j : ι, i ≠ j → ∀ v : ι → W, v j ≠ 0 → ∀ u : W, Reach v (update v i u)) :
    ∀ v w : ι → W, v ≠ 0 → w ≠ 0 → Reach v w := by
  intro v w hv hw
  -- a fixed index and a fixed nonzero value
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by simpa using Function.ne_iff.mp hw
  set w₀ := w i₀ with hw₀
  -- every nonzero vector is related to a vector with `i₀`-coordinate `w₀`
  have step1 : ∀ x : ι → W, x ≠ 0 → ∃ y, y i₀ = w₀ ∧ Reach x y := by
    intro x hx
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by simpa using Function.ne_iff.mp hx
    by_cases hji : j = i₀
    · subst hji
      obtain ⟨l, hl⟩ := exists_ne j
      refine ⟨update (update x l w₀) j w₀, by simp, ?_⟩
      refine htrans _ _ _ (hM l j hl x hj w₀) ?_
      exact hM j l hl.symm _ (by simpa using hi₀) w₀
    · exact ⟨update x i₀ w₀, by simp, hM i₀ j (Ne.symm hji) x hj w₀⟩
  have toSingle : ∀ x : ι → W, x ≠ 0 → Reach x (Pi.single i₀ w₀) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := step1 x hx
    have := reach_single_of_moves Reach hrefl htrans hM i₀ y (by rw [hy]; exact hi₀)
    rw [hy] at this
    exact htrans _ _ _ hxy this
  exact htrans _ _ _ (toSingle v hv) (hsymm _ _ (toSingle w hw))

end Moves

section ImageEL

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]
  {W : Type*} [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W] {n : ℕ}

/-- The action of `elemGL` on a vector: `e_ij(r) v = v + e_i (r v_j)`. -/
theorem elemGL_apply {i j : Fin n} (hij : i ≠ j) (r : R) (v : Fin n → W) :
    ((elemGL (k := k) hij r : LinearMap.GeneralLinearGroup k (Fin n → W)) :
        (Fin n → W) →ₗ[k] (Fin n → W)) v = update v i (v i + r • v j) := by
  ext l
  by_cases hl : l = i
  · subst hl
    simp [elemGL, elemNil]
  · simp [elemGL, elemNil, hl]

theorem elemGL_mem_imageEL {i j : Fin n} (hij : i ≠ j) (r : R) :
    elemGL (k := k) (W := W) hij r ∈ imageEL k R W n :=
  Subgroup.subset_closure ⟨⟨(i, j), hij⟩, r, rfl⟩

/-- `G_W` (the image of `EL_n(R)` in `GL_k(Wⁿ)`) is transitive on `Wⁿ ∖ 0` when `W` is a simple
`R`-module and `n ≥ 2` (main.tex l.739). -/
theorem imageEL_transitive [IsSimpleModule R W] (hn : 2 ≤ n) :
    ∀ v w : Fin n → W, v ≠ 0 → w ≠ 0 → ∃ g : imageEL k R W n,
      ((g : LinearMap.GeneralLinearGroup k (Fin n → W)) : (Fin n → W) →ₗ[k] (Fin n → W)) v = w := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine reach_of_moves (fun v w => ∃ g : imageEL k R W n,
      ((g : LinearMap.GeneralLinearGroup k (Fin n → W)) : (Fin n → W) →ₗ[k] (Fin n → W)) v = w)
    ?_ ?_ ?_ ?_
  · intro v
    exact ⟨1, by simp⟩
  · rintro v w ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    change ((((g⁻¹ : imageEL k R W n) : LinearMap.GeneralLinearGroup k (Fin n → W)) *
      (g : LinearMap.GeneralLinearGroup k (Fin n → W)) : LinearMap.GeneralLinearGroup k
        (Fin n → W)) : (Fin n → W) →ₗ[k] (Fin n → W)) v = v
    rw [← Subgroup.coe_mul, inv_mul_cancel]
    simp
  · rintro u v w ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    simp [Subgroup.coe_mul, Module.End.mul_apply]
  · intro i j hij v hv u
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hv (u - v i)
    refine ⟨⟨elemGL hij r, elemGL_mem_imageEL hij r⟩, ?_⟩
    rw [Subgroup.coe_mk, elemGL_apply]
    congr 1
    rw [LinearMap.toSpanSingleton_apply] at hr
    rw [hr]
    abel

end ImageEL

section SL

open Matrix

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- `SL_ι(F)` is transitive on `F^ι ∖ 0` (`F` a field, `|ι| ≥ 2`). -/
theorem SL_transitive [Nontrivial ι] :
    ∀ v w : ι → F, v ≠ 0 → w ≠ 0 →
      ∃ g : Matrix.SpecialLinearGroup ι F, (g : Matrix ι ι F) *ᵥ v = w := by
  refine reach_of_moves (fun v w => ∃ g : Matrix.SpecialLinearGroup ι F,
      (g : Matrix ι ι F) *ᵥ v = w) ?_ ?_ ?_ ?_
  · intro v
    exact ⟨1, by simp⟩
  · rintro v w ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    simp
  · rintro u v w ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
  · intro i j hij v hv u
    refine ⟨⟨Matrix.transvection i j ((u - v i) / v j),
      Matrix.det_transvection_of_ne i j hij _⟩, ?_⟩
    change Matrix.transvection i j ((u - v i) / v j) *ᵥ v = update v i u
    rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
    ext l
    by_cases hl : l = i
    · subst hl
      simp [div_mul_cancel₀ _ hv]
    · simp [hl]

end SL

end L3

end PaperIII
