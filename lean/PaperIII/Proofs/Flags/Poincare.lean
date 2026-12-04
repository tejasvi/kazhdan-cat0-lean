import PaperIII.Statements.Sec2
/-!
# Lemma 2.1(i),(ii) (Poincaré constants of Cayley graphs, main.tex l.203–214)

* `Flg.ofReal_ratio_le_gammaArc`: every map with positive edge energy bounds `γ` from below.
* `Flg.orbit_pairEnergy`, `Flg.orbit_arcEnergy`: the energies of an orbit map.
* `lem_poincare_basic_i`, `lem_poincare_basic_ii`.
-/

namespace PaperIII

open scoped ENNReal

namespace Flg

theorem avg_eq_sum {α : Type*} [Fintype α] (f : α → ℝ) :
    avg f = (∑ a, f a) / Fintype.card α := by
  unfold avg
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

theorem avg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  rw [avg_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

theorem avg_prod_snd {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (f : β → ℝ) :
    avg (fun p : α × β => f p.2) = avg f := by
  rw [avg_eq_sum, avg_eq_sum, Fintype.sum_prod_type]
  simp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem avg_mul (c : ℝ) {α : Type*} [Fintype α] (f : α → ℝ) :
    avg (fun a => c * f a) = c * avg f := by
  rw [avg_eq_sum, avg_eq_sum, ← Finset.mul_sum, mul_div_assoc]

theorem avg_pair_mul {Q : Type*} [Group Q] [Fintype Q] (h : Q → ℝ) :
    avg (fun p : Q × Q => h (p.1⁻¹ * p.2)) = avg h := by
  have key : ∀ u : Q, ∑ v, h (u⁻¹ * v) = ∑ v, h v := fun u => by
    simpa using Equiv.sum_comp (Equiv.mulLeft u⁻¹) h
  rw [avg_eq_sum, avg_eq_sum, Fintype.sum_prod_type]
  simp only
  rw [Finset.sum_congr rfl fun u _ => key u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Every map with positive edge energy gives a lower bound for the Poincaré constant. -/
theorem ofReal_ratio_le_gammaArc {V ι X : Type*} (arc : ι → V × V) (d : X → X → ℝ) (f : V → X)
    (hE : 0 < arcEnergy arc d f) :
    ENNReal.ofReal (pairEnergy d f / arcEnergy arc d f) ≤ gammaArc arc d := by
  unfold gammaArc
  apply le_sInf
  intro γ hγ
  rw [ENNReal.ofReal_div_of_pos hE]
  exact ENNReal.div_le_of_le_mul (hγ f)

theorem orbit_pairEnergy {Q X : Type*} [Group Q] [Fintype Q] (d : X → X → ℝ)
    (act : Q →* Equiv.Perm X) (hd : ∀ g x y, d (act g x) (act g y) = d x y) (x : X) :
    pairEnergy d (fun g => act g x) = avg (fun g => d x (act g x) ^ 2) := by
  have key : ∀ uv : Q × Q, d (act uv.1 x) (act uv.2 x) ^ 2 =
      (fun g => d x (act g x) ^ 2) (uv.1⁻¹ * uv.2) := by
    intro uv
    simp only
    rw [← hd uv.1⁻¹ (act uv.1 x) (act uv.2 x), ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← map_mul]
  unfold pairEnergy
  rw [show (fun uv : Q × Q => d (act uv.1 x) (act uv.2 x) ^ 2) =
    fun uv => (fun g => d x (act g x) ^ 2) (uv.1⁻¹ * uv.2) from funext key]
  exact avg_pair_mul (Q := Q) (fun g => d x (act g x) ^ 2)

theorem orbit_arcEnergy {Q I X : Type*} [Group Q] [Fintype Q] [Fintype I] (s : I → Q)
    (d : X → X → ℝ) (act : Q →* Equiv.Perm X) (hd : ∀ g x y, d (act g x) (act g y) = d x y)
    (x : X) : arcEnergy (cayArc s) d (fun g => act g x) = avg (fun i => d x (act (s i) x) ^ 2) := by
  have key : ∀ gi : Q × I, d (act (cayArc s gi).1 x) (act (cayArc s gi).2 x) ^ 2 =
      (fun i => d x (act (s i) x) ^ 2) gi.2 := by
    intro gi
    simp only [cayArc]
    rw [map_mul, Equiv.Perm.mul_apply, hd]
  unfold arcEnergy
  rw [show (fun gi : Q × I => d (act (cayArc s gi).1 x) (act (cayArc s gi).2 x) ^ 2) =
    fun gi => (fun i => d x (act (s i) x) ^ 2) gi.2 from funext key]
  have : Nonempty Q := ⟨1⟩
  exact avg_prod_snd (α := Q) (β := I) (fun i => d x (act (s i) x) ^ 2)

/-- **Lemma 2.1(i)** in the generality of the Lean statement (any `d`-preserving action). -/
theorem ofReal_orbitRatio_le_gammaCay {Q X : Type*} [Group Q] [Finite Q] {I : Type*} [Finite I]
    (s : I → Q) (d : X → X → ℝ) (act : Q →* Equiv.Perm X)
    (hd : ∀ g x y, d (act g x) (act g y) = d x y) (x : X)
    (hden : avg (fun i : I => d x (act (s i) x) ^ 2) ≠ 0) :
    ENNReal.ofReal (orbitRatio s (fun g => act g) d x) ≤ gammaCay s d := by
  cases nonempty_fintype Q
  cases nonempty_fintype I
  have hE : 0 < arcEnergy (cayArc s) d (fun g => act g x) := by
    rw [orbit_arcEnergy s d act hd x]
    exact lt_of_le_of_ne (avg_nonneg fun i => sq_nonneg _) (Ne.symm hden)
  have h := ofReal_ratio_le_gammaArc (cayArc s) d (fun g => act g x) hE
  rw [orbit_pairEnergy d act hd x, orbit_arcEnergy s d act hd x] at h
  exact h

theorem cayGraph_adj_iff {Q I : Type*} [Group Q] (s : I → Q) (g h : Q) :
    (cayGraph s).Adj g h ↔ g ≠ h ∧ ((∃ i, h = g * s i) ∨ ∃ i, g = h * s i) := by
  simp only [cayGraph, SimpleGraph.fromRel_adj]

theorem cayGraph_connected {Q I : Type*} [Group Q] (s : I → Q) (hgen : Generates s) :
    (cayGraph s).Connected := by
  have hom : ∀ g : Q, ∀ a b, (cayGraph s).Reachable a b →
      (cayGraph s).Reachable (g * a) (g * b) := by
    intro g a b hab
    let φ : cayGraph s →g cayGraph s := ⟨fun x => g * x, fun {x y} hxy => by
      rw [cayGraph_adj_iff] at hxy ⊢
      obtain ⟨hne, h⟩ := hxy
      refine ⟨fun e => hne (mul_left_cancel e), ?_⟩
      rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, by rw [mul_assoc]⟩
      · exact Or.inr ⟨i, by rw [mul_assoc]⟩⟩
    exact hab.map φ
  have hreach : ∀ h : Q, (cayGraph s).Reachable 1 h := by
    intro h
    have hmem : h ∈ Subgroup.closure (Set.range s) := by
      rw [hgen]
      trivial
    induction hmem using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases h1 : (1 : Q) = s i
      · rw [← h1]
      · exact SimpleGraph.Adj.reachable
          (by rw [cayGraph_adj_iff]; exact ⟨h1, Or.inl ⟨i, by rw [one_mul]⟩⟩)
    | one => exact SimpleGraph.Reachable.refl _
    | mul x y _ _ hx hy =>
      have := hom x 1 y hy
      rw [mul_one] at this
      exact hx.trans this
    | inv x _ hx =>
      have := hom x⁻¹ 1 x hx
      rw [mul_one, inv_mul_cancel] at this
      exact this.symm
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨1, hreach⟩

/-- Edge energy along an adjacent pair of the Cayley graph. -/
theorem sum_adj_le {Q I X : Type*} [Group Q] [Fintype Q] [Fintype I] [PseudoMetricSpace X]
    (s : I → Q) (f : Q → X) {a b : Q} (hab : (cayGraph s).Adj a b) :
    ∑ u, dist (f (u * a)) (f (u * b)) ^ 2 ≤ ∑ i, ∑ u, dist (f u) (f (u * s i)) ^ 2 := by
  rw [cayGraph_adj_iff] at hab
  obtain ⟨-, h⟩ := hab
  have hsingle : ∀ i, ∑ u, dist (f u) (f (u * s i)) ^ 2 ≤
      ∑ i, ∑ u, dist (f u) (f (u * s i)) ^ 2 := fun i =>
    Finset.single_le_sum (f := fun i => ∑ u, dist (f u) (f (u * s i)) ^ 2)
      (fun i _ => Finset.sum_nonneg fun u _ => sq_nonneg _) (Finset.mem_univ i)
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have e : ∑ u, dist (f (u * a)) (f (u * (a * s i))) ^ 2 =
        ∑ u, dist (f u) (f (u * s i)) ^ 2 := by
      have := Equiv.sum_comp (Equiv.mulRight a) (fun u => dist (f u) (f (u * s i)) ^ 2)
      simp only [Equiv.coe_mulRight] at this
      rw [← this]
      exact Finset.sum_congr rfl fun u _ => by rw [mul_assoc]
    rw [e]
    exact hsingle i
  · have e : ∑ u, dist (f (u * (b * s i))) (f (u * b)) ^ 2 =
        ∑ u, dist (f u) (f (u * s i)) ^ 2 := by
      have := Equiv.sum_comp (Equiv.mulRight b) (fun u => dist (f u) (f (u * s i)) ^ 2)
      simp only [Equiv.coe_mulRight] at this
      rw [← this]
      exact Finset.sum_congr rfl fun u _ => by rw [mul_assoc, dist_comm]
    rw [e]
    exact hsingle i

/-- The key estimate of Lemma 2.1(ii): `∑_u d(f u, f(u h))² ≤ diam² ∑_{i,u} d(f u, f(u s_i))²`. -/
theorem sum_dist_mul_le {Q I X : Type*} [Group Q] [Fintype Q] [Fintype I] [PseudoMetricSpace X]
    (s : I → Q) (hgen : Generates s) (f : Q → X) (h : Q) :
    ∑ u, dist (f u) (f (u * h)) ^ 2 ≤
      ((cayGraph s).diam : ℝ) ^ 2 * ∑ i, ∑ u, dist (f u) (f (u * s i)) ^ 2 := by
  set E := ∑ i, ∑ u, dist (f u) (f (u * s i)) ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun u _ => sq_nonneg _
  have hconn := cayGraph_connected s hgen
  have hne : (cayGraph s).ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 h
  set ℓ := p.length
  have hℓ : (ℓ : ℝ) ≤ (cayGraph s).diam := by
    rw [hp]
    exact_mod_cast SimpleGraph.dist_le_diam hne
  have hpt : ∀ u, dist (f u) (f (u * h)) ^ 2 ≤
      ℓ * ∑ j ∈ Finset.range ℓ, dist (f (u * p.getVert j)) (f (u * p.getVert (j + 1))) ^ 2 := by
    intro u
    have h1 := dist_le_range_sum_dist (fun j => f (u * p.getVert j)) ℓ
    simp only [SimpleGraph.Walk.getVert_zero, mul_one, ℓ, SimpleGraph.Walk.getVert_length] at h1
    calc dist (f u) (f (u * h)) ^ 2
        ≤ (∑ j ∈ Finset.range p.length,
            dist (f (u * p.getVert j)) (f (u * p.getVert (j + 1)))) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg h1 2
      _ ≤ (Finset.range p.length).card * ∑ j ∈ Finset.range p.length,
            dist (f (u * p.getVert j)) (f (u * p.getVert (j + 1))) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = ℓ * ∑ j ∈ Finset.range ℓ,
            dist (f (u * p.getVert j)) (f (u * p.getVert (j + 1))) ^ 2 := by
          rw [Finset.card_range]
  calc ∑ u, dist (f u) (f (u * h)) ^ 2
      ≤ ∑ u, ℓ * ∑ j ∈ Finset.range ℓ,
          dist (f (u * p.getVert j)) (f (u * p.getVert (j + 1))) ^ 2 :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = ℓ * ∑ j ∈ Finset.range ℓ, ∑ u,
          dist (f (u * p.getVert j)) (f (u * p.getVert (j + 1))) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ℓ * ∑ _j ∈ Finset.range ℓ, E := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro j hj
        exact sum_adj_le s f (p.adj_getVert_succ (Finset.mem_range.mp hj))
    _ = (ℓ : ℝ) ^ 2 * E := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ ((cayGraph s).diam : ℝ) ^ 2 * E :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ 2) hE

end Flg

/-- **Lemma 2.1(i)** (main.tex l.206–207). -/
theorem lem_poincare_basic_i : stmt_lem_poincare_basic_i := by
  intro Q _ _ I _ _ s _ X d act hd x hden
  exact Flg.ofReal_orbitRatio_le_gammaCay s d act hd x hden

/-- **Lemma 2.1(ii)** (main.tex l.208). -/
theorem lem_poincare_basic_ii : stmt_lem_poincare_basic_ii := by
  intro Q _ _ I _ _ s _ hgen X _
  cases nonempty_fintype Q
  cases nonempty_fintype I
  unfold gammaCay gammaArc
  apply sInf_le
  intro f
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set E := ∑ i, ∑ u, dist (f u) (f (u * s i)) ^ 2
  set D : ℝ := ((cayGraph s).diam : ℝ)
  have hQ : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hI : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hP : pairEnergy (fun x y : X => dist x y) f ≤ D ^ 2 * E / Fintype.card Q := by
    unfold pairEnergy
    rw [Flg.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    have hre : ∀ u : Q, ∑ v, dist (f u) (f v) ^ 2 = ∑ h, dist (f u) (f (u * h)) ^ 2 := fun u =>
      (Equiv.sum_comp (Equiv.mulLeft u) (fun v => dist (f u) (f v) ^ 2)).symm
    simp only
    rw [Finset.sum_congr rfl fun u _ => hre u, Finset.sum_comm]
    have hsum : ∑ h : Q, ∑ u, dist (f u) (f (u * h)) ^ 2 ≤ ∑ _h : Q, D ^ 2 * E :=
      Finset.sum_le_sum fun h _ => Flg.sum_dist_mul_le s hgen f h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [div_le_div_iff₀ (mul_pos hQ hQ) hQ]
    nlinarith
  have hA : arcEnergy (cayArc s) (fun x y : X => dist x y) f =
      E / (Fintype.card Q * Fintype.card I) := by
    unfold arcEnergy
    rw [Flg.avg_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, Finset.sum_comm]
    rfl
  rw [hA, Nat.card_eq_fintype_card]
  calc pairEnergy (fun x y : X => dist x y) f ≤ D ^ 2 * E / Fintype.card Q := hP
    _ = (Fintype.card I : ℝ) * D ^ 2 * (E / (Fintype.card Q * Fintype.card I)) := by
      field_simp

end PaperIII
