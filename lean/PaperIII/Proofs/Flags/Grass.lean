import PaperIII.Proofs.Flags.Level
/-!
# Corollary 4.3 and Lemma 4.5

* `cor_grass_i`, `cor_grass_ii`: Grassmann points and graphs.
* `cor_grass_iii`: base change; `cor_grass_iv`: extension by a line; `cor_grass_v`: annihilators.
* `lem_shift`: bounded shifts.
-/

namespace PaperIII

open Module Submodule

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem grassFilt_mono (W : Submodule k V) : Monotone (grassFilt W) := by
  intro a c h
  simp only [grassFilt]
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)

variable {U U' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']

theorem prod_id_injective (T : U →ₗ[k] U') :
    Function.Injective (LinearMap.id.prod T : U →ₗ[k] U × U') := by
  intro a c h
  have := congrArg Prod.fst h
  simpa using this

theorem finrank_graph (T : U →ₗ[k] U') : finrank k ↥(LinearMap.graph T) = finrank k U := by
  rw [LinearMap.graph_eq_range_prod, LinearMap.finrank_range_of_inj (prod_id_injective T)]

theorem graph_inf_graph (T T' : U →ₗ[k] U') :
    LinearMap.graph T ⊓ LinearMap.graph T' =
      (LinearMap.ker (T - T')).map (LinearMap.id.prod T) := by
  apply le_antisymm
  · rintro ⟨u, u'⟩ hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
    rw [LinearMap.mem_graph_iff] at h1 h2
    dsimp only at h1 h2
    subst h1
    refine Submodule.mem_map.mpr ⟨u, ?_, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact h2
  · rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hw
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [LinearMap.mem_graph_iff]
      rfl
    · rw [LinearMap.mem_graph_iff]
      exact hw

theorem grassFilt_zero (W : Submodule k V) : grassFilt W 0 = ⊥ := by simp [grassFilt]

theorem grassFilt_one (W : Submodule k V) : grassFilt W 1 = W := by simp [grassFilt]

theorem grassFilt_ge (W : Submodule k V) {a : ℕ} (h : 2 ≤ a) : grassFilt W a = ⊤ := by
  simp only [grassFilt, show a ≠ 0 by omega, show a ≠ 1 by omega, ↓reduceIte]

end Flg

/-- **Corollary 4.3(i)** (main.tex l.463). -/
theorem cor_grass_i : stmt_cor_grass_i := by
  intro k _ V _ _ _ W W' hWW'
  have hdim : ∀ a, finrank k ↥(grassFilt W a) = finrank k ↥(grassFilt W' a) := by
    intro a
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a
      · rw [Flg.grassFilt_zero, Flg.grassFilt_zero]
      · rw [Flg.grassFilt_one, Flg.grassFilt_one]
        exact hWW'
    · rw [Flg.grassFilt_ge W h, Flg.grassFilt_ge W' h]
  have h := (lem_dist_ii k V 2 (grassFilt W) (grassFilt W') (Flg.grassFilt_mono W)
    (Flg.grassFilt_mono W') (Flg.grassFilt_ge W le_rfl) (Flg.grassFilt_ge W' le_rfl) hdim).1
  unfold grassPoint
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  rw [show min 0 0 = 0 from rfl, show min 0 1 = 0 from rfl, show min 1 0 = 0 from rfl,
    show min 1 1 = 1 from rfl, Flg.grassFilt_zero, Flg.grassFilt_zero, Flg.grassFilt_one,
    Flg.grassFilt_one, bot_inf_eq, bot_inf_eq, inf_bot_eq, finrank_bot]
  push_cast
  ring

/-- **Corollary 4.3(ii)** (main.tex l.464). -/
theorem cor_grass_ii : stmt_cor_grass_ii := by
  intro k _ U _ _ _ U' _ _ _ T T'
  rw [cor_grass_i k (U × U') _ _ (by rw [Flg.finrank_graph, Flg.finrank_graph]),
    Flg.finrank_graph, Flg.graph_inf_graph,
    Flg.finrank_map_of_injective _ (Flg.prod_id_injective T)]
  have h := LinearMap.finrank_range_add_finrank_ker (T - T')
  have h' : (finrank k U : ℝ) =
      (finrank k ↥(LinearMap.range (T - T')) : ℝ) + finrank k ↥(LinearMap.ker (T - T')) := by
    exact_mod_cast h.symm
  rw [h']
  ring

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem levelPoint_map (e : V ≃ₗ[k] V) (F : ℕ → Submodule k V) (ℓ : ℕ) :
    (levelPoint F ℓ).map (e : V →ₗ[k] V) =
      levelPoint (fun a => (F a).map (e : V →ₗ[k] V)) ℓ := by
  have hc : levelConst (fun a => (F a).map (e : V →ₗ[k] V)) ℓ = levelConst F ℓ := by
    simp only [levelConst, LinearEquiv.finrank_map_eq]
  funext s
  show (if levelConst F ℓ - s < 0 then ⊥ else F (min ℓ ⌊levelConst F ℓ - s⌋₊)).map
      (e : V →ₗ[k] V) = if levelConst (fun a => (F a).map (e : V →ₗ[k] V)) ℓ - s < 0 then ⊥
      else (F (min ℓ ⌊levelConst (fun a => (F a).map (e : V →ₗ[k] V)) ℓ - s⌋₊)).map
        (e : V →ₗ[k] V)
  rw [hc]
  split_ifs <;> simp

end Flg

/-- **Lemma 4.5** (bounded shifts, main.tex l.490–492). -/
theorem lem_shift : stmt_lem_shift := by
  intro k _ V _ _ _ ℓ A F hF hFℓ g hg
  set G : ℕ → Submodule k V := fun a => (F a).map (g : V →ₗ[k] V) with hGdef
  have hG : Monotone G := fun a c h => Submodule.map_mono (hF h)
  have hFℓ' : F ℓ = ⊤ := hFℓ ℓ le_rfl
  have hGℓ : G ℓ = ⊤ := by
    simp only [hGdef, hFℓ', Submodule.map_top, LinearEquiv.range]
  obtain ⟨b, α, β, hα, hFb, hβ, hGb⟩ := Flg.exists_common_levels hF hG hFℓ' hGℓ
  have hc : levelConst G ℓ = levelConst F ℓ := by
    show levelConst (fun a => (F a).map (g : V →ₗ[k] V)) ℓ = levelConst F ℓ
    simp only [levelConst, LinearEquiv.finrank_map_eq]
  have hx := Flg.levelPoint_eq_flagOfFrame ℓ F b α hα hFb
  have hgx : (levelPoint F ℓ).map (g : V →ₗ[k] V) =
      flagOfFrame b (fun i => -(β i : ℝ) + levelConst F ℓ) := by
    rw [Flg.levelPoint_map, ← hGdef, Flg.levelPoint_eq_flagOfFrame ℓ G b β hβ hGb, hc]
  rw [hgx, hx, Flg.flagDistSq_flagOfFrame]
  have memF : ∀ i a, b i ∈ F a ↔ α i ≤ a := fun i a => by
    rw [hFb a, b.self_mem_span_image]
    rfl
  have memG : ∀ i a, b i ∈ G a ↔ β i ≤ a := fun i a => by
    rw [hGb a, b.self_mem_span_image]
    rfl
  have hbound : ∀ i, ((-(α i : ℝ) + levelConst F ℓ) - (-(β i : ℝ) + levelConst F ℓ)) ^ 2 ≤
      (A : ℝ) ^ 2 := by
    intro i
    have h1 : β i ≤ α i + A := by
      rw [← memG]
      have h' : g.symm (b i) ∈ F (α i + A) :=
        (hg (α i)).2 (Submodule.mem_map.mpr ⟨b i, (memF i (α i)).mpr le_rfl, rfl⟩)
      exact Submodule.mem_map.mpr ⟨g.symm (b i), h', by simp⟩
    have h2 : α i ≤ β i + A := by
      rw [← memF]
      exact (hg (β i)).1 ((memG i (β i)).mpr le_rfl)
    have h3 : |((β i : ℝ) - α i)| ≤ A := by
      rw [abs_le]
      constructor
      · have : (α i : ℝ) ≤ β i + A := by exact_mod_cast h2
        linarith
      · have : (β i : ℝ) ≤ α i + A := by exact_mod_cast h1
        linarith
    calc ((-(α i : ℝ) + levelConst F ℓ) - (-(β i : ℝ) + levelConst F ℓ)) ^ 2
        = |(β i : ℝ) - α i| ^ 2 := by rw [sq_abs]; ring
      _ ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  calc ∑ i, ((-(α i : ℝ) + levelConst F ℓ) - (-(β i : ℝ) + levelConst F ℓ)) ^ 2
      ≤ ∑ _i : Fin (finrank k V), (A : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hbound i
    _ = (A : ℝ) ^ 2 * finrank k V := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem baseChange_flagOfFrame {ι : Type*} (k' : Type*) [Field k'] [Algebra k k']
    (b : Basis ι k V) (lam : ι → ℝ) :
    (flagOfFrame b lam).baseChange k' = flagOfFrame (b.baseChange k') lam := by
  funext s
  show (span k (b '' {i | s ≤ lam i})).baseChange k' = span k' (b.baseChange k' '' {i | s ≤ lam i})
  rw [Submodule.baseChange_span, Set.image_image]
  congr 1
  ext v
  simp

/-- The annihilator of a coordinate subspace is the complementary dual coordinate subspace. -/
theorem dualAnnihilator_span_image {ι : Type*} [DecidableEq ι] [Finite ι] (b : Basis ι k V)
    (S : Set ι) : (span k (b '' S)).dualAnnihilator = span k (b.dualBasis '' Sᶜ) := by
  ext φ
  rw [Submodule.mem_dualAnnihilator, b.dualBasis.mem_span_image]
  constructor
  · intro h i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Basis.dualBasis_repr] at hi
    intro hiS
    exact hi (h (b i) (subset_span ⟨i, hiS, rfl⟩))
  · intro h w hw
    have hle : span k (b '' S) ≤ LinearMap.ker φ := by
      rw [span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_contra hne
      have hsupp : i ∈ (↑(b.dualBasis.repr φ).support : Set ι) := by
        rw [Finset.mem_coe, Finsupp.mem_support_iff, Basis.dualBasis_repr]
        exact hne
      exact h hsupp hi
    exact hle hw

theorem perp_flagOfFrame {ι : Type*} [DecidableEq ι] [Finite ι] (b : Basis ι k V)
    (lam : ι → ℝ) : (flagOfFrame b lam).perp = flagOfFrame b.dualBasis (fun i => -lam i) := by
  funext s
  show ((flagOfFrame b lam).gt (-s)).dualAnnihilator = _
  rw [flagOfFrame_gt, dualAnnihilator_span_image, flagOfFrame_apply]
  congr 2
  ext i
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  constructor <;> intro h <;> linarith

theorem dualAnnihilator_map_equiv (g : V ≃ₗ[k] V) (W : Submodule k V) :
    (W.map (g : V →ₗ[k] V)).dualAnnihilator =
      W.dualAnnihilator.map ((g.symm : V →ₗ[k] V).dualMap) := by
  ext φ
  rw [Submodule.mem_dualAnnihilator, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨φ.comp (g : V →ₗ[k] V), ?_, ?_⟩
    · rw [Submodule.mem_dualAnnihilator]
      intro w hw
      exact h (g w) (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)
    · ext v
      simp [LinearMap.dualMap_apply]
  · rintro ⟨ψ, hψ, rfl⟩ w hw
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
    rw [Submodule.mem_dualAnnihilator] at hψ
    simp [LinearMap.dualMap_apply, hψ u hu]

end Flg

/-- **Corollary 4.3(iii)** (main.tex l.465): base change is an isometric embedding. -/
theorem cor_grass_iii : stmt_cor_grass_iii := by
  intro k _ k' _ _ V _ _ _ x y hx hy
  obtain ⟨b, lam, mu, ex, ey, hl, -⟩ := Flg.exists_common_frame hx hy
  subst ex
  subst ey
  rw [Flg.baseChange_flagOfFrame, Flg.baseChange_flagOfFrame]
  refine ⟨Flg.isWFlag_flagOfFrame _ _ hl, ?_⟩
  unfold flagDist
  rw [Flg.flagDistSq_flagOfFrame, Flg.flagDistSq_flagOfFrame]

/-- **Corollary 4.3(v)** (main.tex l.467): the annihilator map is an equivariant isometry. -/
theorem cor_grass_v : stmt_cor_grass_v := by
  intro k _ V _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨b, lam, mu, ex, ey, hl, -⟩ := Flg.exists_common_frame hx hy
    subst ex
    subst ey
    rw [Flg.perp_flagOfFrame, Flg.perp_flagOfFrame]
    refine ⟨Flg.isWFlag_flagOfFrame _ _ (by rw [Finset.sum_neg_distrib, hl, neg_zero]), ?_⟩
    unfold flagDist
    rw [Flg.flagDistSq_flagOfFrame, Flg.flagDistSq_flagOfFrame]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro y' hy'
    obtain ⟨b', lam', -, ey', -, hl', -⟩ := Flg.exists_common_frame hy' hy'
    let c := b'.dualBasis.map (Module.evalEquiv k V).symm
    have hc : c.dualBasis = b' := by
      apply Basis.eq_of_apply_eq
      intro i
      apply c.ext
      intro j
      rw [Basis.dualBasis_apply_self]
      simp only [c, Basis.map_apply, Module.apply_evalEquiv_symm_apply,
        Basis.dualBasis_apply_self]
      split_ifs <;> simp_all
    refine ⟨flagOfFrame c (fun i => -lam' i),
      Flg.isWFlag_flagOfFrame _ _ (by rw [Finset.sum_neg_distrib, hl', neg_zero]), ?_⟩
    rw [Flg.perp_flagOfFrame, hc, ey']
    simp only [neg_neg]
  · intro g x _
    funext s
    show ((x.map (g : V →ₗ[k] V)).gt (-s)).dualAnnihilator =
      ((x.gt (-s)).dualAnnihilator).map ((g.symm : V →ₗ[k] V).dualMap)
    rw [Flg.map_gt]
    exact Flg.dualAnnihilator_map_equiv g (x.gt (-s))

namespace Flg

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {V' : Type*} [AddCommGroup V'] [Module k V']

/-- The basis of `V'` made of `ι ∘ b` and a generator `e₀` of a complementary line. -/
theorem exists_basis_extend {n : ℕ} (b : Basis (Fin n) k V) (ι : V →ₗ[k] V')
    (hι : Function.Injective ι) (L₀ : Submodule k V') (hc : IsCompl (LinearMap.range ι) L₀)
    (e₀ : V') (he₀ : e₀ ≠ 0) (hL : L₀ = k ∙ e₀) :
    ∃ b' : Basis (Option (Fin n)) k V', b' none = e₀ ∧ ∀ i, b' (some i) = ι (b i) := by
  have hspan : span k (Set.range (ι ∘ b)) = LinearMap.range ι := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  have hli : LinearIndependent k (fun o => Option.casesOn' o e₀ (ι ∘ b) : Option (Fin n) → V') := by
    refine (b.linearIndependent.map' ι (LinearMap.ker_eq_bot.mpr hι)).option ?_
    rw [hspan]
    intro he
    have h2 : e₀ ∈ L₀ := by rw [hL]; exact mem_span_singleton_self e₀
    have : e₀ ∈ LinearMap.range ι ⊓ L₀ := Submodule.mem_inf.mpr ⟨he, h2⟩
    rw [hc.inf_eq_bot, mem_bot] at this
    exact he₀ this
  have hsp : ⊤ ≤ span k (Set.range (fun o => Option.casesOn' o e₀ (ι ∘ b) : Option (Fin n) → V')) := by
    rw [← hc.sup_eq_top, sup_le_iff]
    constructor
    · rw [← hspan]
      apply span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
    · rw [hL, span_singleton_le_iff_mem]
      exact subset_span ⟨none, rfl⟩
  refine ⟨Basis.mk hli hsp, ?_, fun i => ?_⟩
  · rw [Basis.mk_apply]
    rfl
  · rw [Basis.mk_apply]
    rfl

theorem extendByLine_flagOfFrame {n : ℕ} (b : Basis (Fin n) k V) (ι : V →ₗ[k] V')
    (L₀ : Submodule k V') (b' : Basis (Option (Fin n)) k V') (e₀ : V') (h0 : b' none = e₀)
    (hs : ∀ i, b' (some i) = ι (b i)) (hL : L₀ = k ∙ e₀) (lam : Fin n → ℝ) :
    (flagOfFrame b lam).extendByLine ι L₀ = flagOfFrame b' (fun o => o.elim 0 lam) := by
  funext s
  show (span k (b '' {i | s ≤ lam i})).map ι ⊔ (if s ≤ 0 then L₀ else ⊥) =
    span k (b' '' {o | s ≤ o.elim 0 lam})
  have hset : {o : Option (Fin n) | s ≤ o.elim 0 lam} =
      some '' {i | s ≤ lam i} ∪ {o | o = none ∧ s ≤ 0} := by
    ext o
    cases o <;> simp
  rw [hset, Set.image_union, span_union, Submodule.map_span, Set.image_image, Set.image_image]
  congr 1
  · congr 1
    ext v
    simp [hs]
  · split_ifs with h
    · rw [hL]
      congr 1
      ext v
      simp [h, h0, eq_comm]
    · rw [show {o : Option (Fin n) | o = none ∧ s ≤ 0} = ∅ by ext o; simp [h]]
      simp

end Flg

/-- **Corollary 4.3(iv)** (main.tex l.466): extension by `0` on a complementary line. -/
theorem cor_grass_iv : stmt_cor_grass_iv := by
  intro k _ V _ _ _ V' _ _ _ ι L₀ hι hc hL x y hx hy
  obtain ⟨b, lam, mu, ex, ey, hl, -⟩ := Flg.exists_common_frame hx hy
  have hL0 : L₀ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hL
    omega
  obtain ⟨e₀, he₀L, he₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  have hLe : L₀ = k ∙ e₀ := (Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr he₀L) (by rw [finrank_span_singleton he₀, hL])).symm
  obtain ⟨b', h0, hs⟩ := Flg.exists_basis_extend b ι hι L₀ hc e₀ he₀ hLe
  subst ex
  subst ey
  rw [Flg.extendByLine_flagOfFrame b ι L₀ b' e₀ h0 hs hLe,
    Flg.extendByLine_flagOfFrame b ι L₀ b' e₀ h0 hs hLe]
  refine ⟨Flg.isWFlag_flagOfFrame _ _ ?_, ?_⟩
  · rw [Fintype.sum_option]
    simp [hl]
  · unfold flagDist
    rw [Flg.flagDistSq_flagOfFrame, Flg.flagDistSq_flagOfFrame, Fintype.sum_option]
    simp

end PaperIII
