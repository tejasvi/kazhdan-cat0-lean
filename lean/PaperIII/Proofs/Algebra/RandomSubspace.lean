import PaperIII.Proofs.Algebra.Transitivity
/-!
# L3: intersection of a subspace with a random translate of another

Let `k = F_q`, `V` a finite-dimensional `k`-space, `G` a finite group acting `k`-linearly on `V`
(a representation `ρ`), transitively on `V ∖ 0`. For subspaces `A, B` of dimensions `a, b` and
uniform `g ∈ G` (main.tex l.746, l.825, l.1053):

* `sum_card_inf_map`: `∑_g |A ∩ gB| · (|V| − 1) = |G| ((|V| − 1) + (|A| − 1)(|B| − 1))`;
* `avg_pow_finrank_inf_map`: `𝔼 q^{dim(A ∩ gB)} = 1 + (q^a − 1)(q^b − 1)/(q^N − 1)`, `N = dim V`;
* `avg_finrank_inf_map_le_logb`: `𝔼 dim(A ∩ gB) ≤ log_q (1 + (q^a − 1)(q^b − 1)/(q^N − 1))`
  (Jensen);
* `avg_finrank_inf_map_le`: for `N ≥ 2`, `𝔼 dim(A ∩ gB) ≤ max(0, a + b − N) + log_q 2`, the form
  used in the proofs of Theorems 6.1, 6.5, 6.19 and Corollary 6.4.

Instances: `imageELRep` (the representation of `G_W` on `Wⁿ`) with `imageEL_avg_finrank_le`, and
`SLRep` (`SL_ι(F)` on `F^ι`, viewed over any subfield `k`) with `SL_avg_finrank_le`.
-/

namespace PaperIII

namespace L3

open Module Finset

section Rep

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {G : Type*} [Group G] (ρ : Representation k G V)

theorem rep_inv_apply (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rep_apply_inv (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem rep_injective (g : G) : Function.Injective (ρ g) := fun v w h => by
  rw [← rep_inv_apply ρ g v, h, rep_inv_apply]

theorem mem_map_rep_iff (g : G) (B : Submodule k V) (a : V) :
    a ∈ B.map (ρ g) ↔ ρ g⁻¹ a ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    rwa [rep_inv_apply]
  · intro h
    exact ⟨_, h, rep_apply_inv ρ g a⟩

end Rep

section Counting

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [Fintype V]
  [DecidableEq V] {G : Type*} [Group G] [Fintype G] (ρ : Representation k G V)

omit [Fintype V] in
/-- For `a ≠ 0` and transitive `ρ`, the fibres of `g ↦ ρ g a` over nonzero vectors have equal
size. -/
theorem card_fiber_eq (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w) (a b b' : V)
    (hb : b ≠ 0) (hb' : b' ≠ 0) :
    (univ.filter fun g : G => ρ g a = b).card = (univ.filter fun g : G => ρ g a = b').card := by
  obtain ⟨h, hh⟩ := htr b b' hb hb'
  refine Finset.card_equiv (Equiv.mulLeft h) fun g => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, map_mul, Module.End.mul_apply]
  constructor
  · rintro rfl
    exact hh
  · intro H
    rw [← hh] at H
    exact rep_injective ρ h H

omit [Fintype V] in
/-- `∑_{b ∈ t} #{g : ρ g a = b} = c (|t| − 1)` for `0 ∈ t`, `a ≠ 0`, where `c` is the size of
the stabiliser of `a`. -/
theorem sum_card_fiber (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w) (a : V) (ha : a ≠ 0)
    (t : Finset V) (ht : (0 : V) ∈ t) :
    (∑ b ∈ t, ((univ.filter fun g : G => ρ g a = b).card : ℤ)) =
      (univ.filter fun g : G => ρ g a = a).card * ((t.card : ℤ) - 1) := by
  rw [← Finset.add_sum_erase t _ ht]
  have h0 : (univ.filter fun g : G => ρ g a = 0) = ∅ := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h
    exact ha (rep_injective ρ g (h.trans (map_zero _).symm))
  rw [h0, Finset.card_empty, Nat.cast_zero, zero_add]
  rw [Finset.sum_congr rfl (fun b hb => by
    rw [card_fiber_eq ρ htr a b a (Finset.ne_of_mem_erase hb) ha])]
  rw [Finset.sum_const, Finset.card_erase_of_mem ht, nsmul_eq_mul]
  have : 1 ≤ t.card := Finset.card_pos.mpr ⟨0, ht⟩
  push_cast [this]
  ring

open Classical in
/-- For `a ≠ 0`: `#{g : ρ g a ∈ B} · (|V| − 1) = |G| (|B| − 1)`. -/
theorem card_mem_mul (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w) (a : V) (ha : a ≠ 0)
    (B : Submodule k V) :
    ((univ.filter fun g : G => ρ g a ∈ B).card : ℤ) * ((Fintype.card V : ℤ) - 1) =
      Fintype.card G * (((univ.filter fun v : V => v ∈ B).card : ℤ) - 1) := by
  have hG : (Fintype.card G : ℤ) = (univ.filter fun g : G => ρ g a = a).card *
      ((Fintype.card V : ℤ) - 1) := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := (univ : Finset V))
      (f := fun g => ρ g a) (fun _ _ => mem_univ _)
    rw [Finset.card_univ] at this
    rw [this, Nat.cast_sum, sum_card_fiber ρ htr a ha univ (mem_univ _), Finset.card_univ]
  have hB : ((univ.filter fun g : G => ρ g a ∈ B).card : ℤ) =
      (univ.filter fun g : G => ρ g a = a).card *
        (((univ.filter fun v : V => v ∈ B).card : ℤ) - 1) := by
    have := Finset.card_eq_sum_card_fiberwise (s := univ.filter fun g : G => ρ g a ∈ B)
      (t := univ.filter fun v : V => v ∈ B) (f := fun g => ρ g a) (by
        intro g hg
        simpa using hg)
    rw [this, Nat.cast_sum,
      ← sum_card_fiber ρ htr a ha (univ.filter fun v : V => v ∈ B) (by simp)]
    refine Finset.sum_congr rfl fun b hb => ?_
    congr 2
    ext g
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hb, h⟩
  rw [hG, hB]
  ring

open Classical in
/-- **Counting lemma.** `∑_g |A ∩ gB| · (|V| − 1) = |G| ((|V| − 1) + (|A| − 1)(|B| − 1))` for a
representation transitive on `V ∖ 0`. -/
theorem sum_card_inf_map (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w)
    (A B : Submodule k V) :
    (∑ g : G, ((univ.filter fun v : V => v ∈ A ⊓ B.map (ρ g)).card : ℤ)) *
        ((Fintype.card V : ℤ) - 1) =
      Fintype.card G * (((Fintype.card V : ℤ) - 1) +
        (((univ.filter fun v : V => v ∈ A).card : ℤ) - 1) *
          (((univ.filter fun v : V => v ∈ B).card : ℤ) - 1)) := by
  -- swap the sums
  have hswap : (∑ g : G, ((univ.filter fun v : V => v ∈ A ⊓ B.map (ρ g)).card : ℤ)) =
      ∑ a ∈ univ.filter (fun v : V => v ∈ A),
        ((univ.filter fun g : G => ρ g a ∈ B).card : ℤ) := by
    have h1 : ∀ g : G, ((univ.filter fun v : V => v ∈ A ⊓ B.map (ρ g)).card : ℤ) =
        ∑ a ∈ univ.filter (fun v : V => v ∈ A), if ρ g⁻¹ a ∈ B then (1 : ℤ) else 0 := by
      intro g
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.filter_filter]
      congr 2
      ext v
      simp only [Submodule.mem_inf, mem_map_rep_iff]
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    push_cast
    exact (Equiv.sum_comp (Equiv.inv G) (fun g => if ρ g a ∈ B then (1 : ℤ) else 0))
  rw [hswap, Finset.sum_mul]
  have h0A : (0 : V) ∈ univ.filter fun v : V => v ∈ A := by simp
  rw [← Finset.add_sum_erase _ _ h0A]
  have hzero : (univ.filter fun g : G => ρ g 0 ∈ B) = univ := by
    ext g
    simp
  rw [hzero, Finset.card_univ]
  rw [Finset.sum_congr rfl fun a ha => card_mem_mul ρ htr a (Finset.ne_of_mem_erase ha) B]
  rw [Finset.sum_const, Finset.card_erase_of_mem h0A, nsmul_eq_mul]
  have : 1 ≤ (univ.filter fun v : V => v ∈ A).card := Finset.card_pos.mpr ⟨0, h0A⟩
  push_cast [this]
  ring

end Counting

section Expectation

variable {k : Type*} [Field k] [Fintype k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {G : Type*} [Group G] [Finite G] (ρ : Representation k G V)

theorem natCard_submodule (S : Submodule k V) :
    Nat.card S = Fintype.card k ^ finrank k S := by
  rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]

/-- **Expected size of a random intersection.** For `ρ` transitive on `V ∖ 0` and uniform
`g ∈ G`: `𝔼 q^{dim(A ∩ gB)} = 1 + (q^a − 1)(q^b − 1)/(q^N − 1)` (main.tex l.746). -/
theorem avg_pow_finrank_inf_map (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w)
    (A B : Submodule k V) :
    avg (fun g : G => (Fintype.card k : ℝ) ^ finrank k ↥(A ⊓ B.map (ρ g))) =
      1 + ((Fintype.card k : ℝ) ^ finrank k A - 1) * ((Fintype.card k : ℝ) ^ finrank k B - 1) /
        ((Fintype.card k : ℝ) ^ finrank k V - 1) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Finite V := Module.finite_of_finite k
  haveI : Fintype V := Fintype.ofFinite V
  have hcard : ∀ S : Submodule k V,
      ((univ.filter fun v : V => v ∈ S).card : ℝ) = (Fintype.card k : ℝ) ^ finrank k S := by
    intro S
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_submodule]
    push_cast
    rfl
  have hV : (Fintype.card V : ℝ) = (Fintype.card k : ℝ) ^ finrank k V := by
    rw [Module.card_eq_pow_finrank (K := k)]
    push_cast
    rfl
  have key := sum_card_inf_map ρ htr A B
  have key' : (∑ g : G, (Fintype.card k : ℝ) ^ finrank k ↥(A ⊓ B.map (ρ g))) *
      ((Fintype.card k : ℝ) ^ finrank k V - 1) =
      Fintype.card G * (((Fintype.card k : ℝ) ^ finrank k V - 1) +
        ((Fintype.card k : ℝ) ^ finrank k A - 1) * ((Fintype.card k : ℝ) ^ finrank k B - 1)) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) key
    simp only [Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_sub, Int.cast_one,
      Int.cast_add] at this
    rw [hV, hcard A, hcard B] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hcard]
  unfold avg
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  by_cases hN : (Fintype.card k : ℝ) ^ finrank k V - 1 = 0
  · -- `V = 0`
    have hq : (1 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.one_lt_card
    have hN0 : finrank k V = 0 := by
      by_contra h
      have : (1 : ℝ) < (Fintype.card k : ℝ) ^ finrank k V := one_lt_pow₀ hq h
      linarith
    have hA : finrank k A = 0 := Nat.eq_zero_of_le_zero (hN0 ▸ Submodule.finrank_le A)
    have hS : ∀ g, finrank k ↥(A ⊓ B.map (ρ g)) = 0 := fun g =>
      Nat.eq_zero_of_le_zero (hN0 ▸ Submodule.finrank_le _)
    simp only [hS, hA, pow_zero, sub_self, zero_mul, zero_div, add_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hGpos.ne'
  · rw [div_eq_iff hGpos.ne']
    have := key'
    field_simp
    linear_combination this

/-- **Jensen's inequality** for uniform averages: `𝔼 f ≤ log_q 𝔼 q^f` (`q > 1`). -/
theorem avg_le_logb_avg_rpow {ι : Type*} [Finite ι] [Nonempty ι] (q : ℝ) (hq : 1 < q)
    (f : ι → ℝ) : avg f ≤ Real.logb q (avg fun i => q ^ f i) := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  unfold avg
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlog : 0 < Real.log q := Real.log_pos hq
  -- Jensen for `exp`
  have hJ := (convexOn_exp).map_sum_le (t := (univ : Finset ι)) (w := fun _ => 1 / (Fintype.card ι : ℝ))
    (p := fun i => f i * Real.log q) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hexp : ∀ i, Real.exp (f i * Real.log q) = q ^ f i := fun i => by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  simp only [hexp] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
  have hpos : 0 < 1 / (Fintype.card ι : ℝ) * ∑ i, q ^ f i := by
    have : 0 < ∑ i : ι, q ^ f i :=
      Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (by linarith) _) univ_nonempty
    positivity
  have h2 := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp] at h2
  rw [Real.logb, le_div_iff₀ hlog, div_eq_mul_inv, div_eq_mul_inv]
  calc (∑ i, f i) * (↑(Fintype.card ι))⁻¹ * Real.log q =
      1 / ↑(Fintype.card ι) * ∑ i, f i * Real.log q := by
        rw [← Finset.sum_mul]; ring
    _ ≤ Real.log (1 / ↑(Fintype.card ι) * ∑ i, q ^ f i) := h2
    _ = Real.log ((∑ i, q ^ f i) * (↑(Fintype.card ι))⁻¹) := by ring_nf

/-- `𝔼 dim(A ∩ gB) ≤ log_q (1 + (q^a − 1)(q^b − 1)/(q^N − 1))`. -/
theorem avg_finrank_inf_map_le_logb (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w)
    (A B : Submodule k V) :
    avg (fun g : G => (finrank k ↥(A ⊓ B.map (ρ g)) : ℝ)) ≤
      Real.logb (Fintype.card k)
        (1 + ((Fintype.card k : ℝ) ^ finrank k A - 1) * ((Fintype.card k : ℝ) ^ finrank k B - 1) /
          ((Fintype.card k : ℝ) ^ finrank k V - 1)) := by
  have hq : (1 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.one_lt_card
  have := avg_le_logb_avg_rpow (Fintype.card k : ℝ) hq
    (fun g : G => (finrank k ↥(A ⊓ B.map (ρ g)) : ℝ))
  simp only [Real.rpow_natCast] at this
  rwa [avg_pow_finrank_inf_map ρ htr A B] at this

/-- The numerical step: for `q ≥ 2` and `N ≥ 2`,
`1 + (q^a − 1)(q^b − 1)/(q^N − 1) ≤ 2 q^{(a + b − N)₊}`. -/
theorem one_add_frac_le (q : ℝ) (hq : 2 ≤ q) (a b N : ℕ) (hN : 2 ≤ N) :
    1 + (q ^ a - 1) * (q ^ b - 1) / (q ^ N - 1) ≤ 2 * q ^ (a + b - N) := by
  have hq1 : 1 ≤ q := by linarith
  have hQ : 4 ≤ q ^ N := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2
      _ ≤ q ^ N := pow_le_pow_right₀ hq1 hN
  have hQpos : 0 < q ^ N - 1 := by linarith
  have hqa : 1 ≤ q ^ a := one_le_pow₀ hq1
  have hqb : 1 ≤ q ^ b := one_le_pow₀ hq1
  have key : 1 + (q ^ a - 1) * (q ^ b - 1) / (q ^ N - 1) =
      ((q ^ N - 1) + (q ^ a - 1) * (q ^ b - 1)) / (q ^ N - 1) := by
    field_simp
  rw [key, div_le_iff₀ hQpos]
  by_cases hab : a + b ≤ N
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero]
    have : q ^ (a + b) ≤ q ^ N := pow_le_pow_right₀ hq1 hab
    rw [pow_add] at this
    nlinarith
  · have hm1 : 1 ≤ a + b - N := by omega
    have hqm : 2 ≤ q ^ (a + b - N) := by
      calc (2 : ℝ) ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (a + b - N) := pow_le_pow_right₀ hq1 hm1
    have hsplit : q ^ a * q ^ b = q ^ N * q ^ (a + b - N) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    nlinarith

/-- **The bound used for random elements** (proofs of Theorems 6.1, 6.5, 6.19, Cor 6.4): for
`ρ` transitive on `V ∖ 0` and `dim V ≥ 2`, `𝔼 dim(A ∩ gB) ≤ max(0, a + b − N) + log_q 2`. -/
theorem avg_finrank_inf_map_le (htr : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g, ρ g v = w)
    (A B : Submodule k V) (hN : 2 ≤ finrank k V) :
    avg (fun g : G => (finrank k ↥(A ⊓ B.map (ρ g)) : ℝ)) ≤
      max 0 ((finrank k A : ℝ) + finrank k B - finrank k V) + Real.logb (Fintype.card k) 2 := by
  have hq2 : (2 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.one_lt_card
  have hq : (1 : ℝ) < Fintype.card k := by linarith
  refine (avg_finrank_inf_map_le_logb ρ htr A B).trans ?_
  have hb := one_add_frac_le (Fintype.card k) hq2 (finrank k A) (finrank k B) (finrank k V) hN
  set X := 1 + ((Fintype.card k : ℝ) ^ finrank k A - 1) * ((Fintype.card k : ℝ) ^ finrank k B - 1) /
    ((Fintype.card k : ℝ) ^ finrank k V - 1) with hX
  have hXpos : 0 < X := by
    have h1 : 0 ≤ ((Fintype.card k : ℝ) ^ finrank k A - 1) := by
      have := one_le_pow₀ (M₀ := ℝ) hq.le (n := finrank k A); linarith
    have h2 : 0 ≤ ((Fintype.card k : ℝ) ^ finrank k B - 1) := by
      have := one_le_pow₀ (M₀ := ℝ) hq.le (n := finrank k B); linarith
    have h3 : 0 ≤ ((Fintype.card k : ℝ) ^ finrank k V - 1) := by
      have := one_le_pow₀ (M₀ := ℝ) hq.le (n := finrank k V); linarith
    have : 0 ≤ ((Fintype.card k : ℝ) ^ finrank k A - 1) * ((Fintype.card k : ℝ) ^ finrank k B - 1) /
        ((Fintype.card k : ℝ) ^ finrank k V - 1) := by positivity
    linarith
  have hmax : max 0 ((finrank k A : ℝ) + finrank k B - finrank k V) =
      ((finrank k A + finrank k B - finrank k V : ℕ) : ℝ) := by
    rcases le_total (finrank k A + finrank k B) (finrank k V) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left]
      have : ((finrank k A + finrank k B : ℕ) : ℝ) ≤ finrank k V := by exact_mod_cast h
      push_cast at this
      linarith
    · rw [Nat.cast_sub h, max_eq_right]
      · push_cast; ring
      · have : (finrank k V : ℝ) ≤ ((finrank k A + finrank k B : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at this
        linarith
  rw [hmax]
  calc Real.logb (Fintype.card k) X ≤
      Real.logb (Fintype.card k) (2 * (Fintype.card k : ℝ) ^ (finrank k A + finrank k B - finrank k V)) :=
        Real.logb_le_logb_of_le hq hXpos hb
    _ = ((finrank k A + finrank k B - finrank k V : ℕ) : ℝ) + Real.logb (Fintype.card k) 2 := by
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one hq, mul_one, add_comm]

end Expectation

section Instances

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]
  {W : Type*} [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W] {n : ℕ}

variable (k R W n) in
/-- The representation of `G_W` (the image of `EL_n(R)` in `GL_k(Wⁿ)`) on `Wⁿ`. -/
def imageELRep : Representation k (imageEL k R W n) (Fin n → W) :=
  (Units.coeHom _).comp (imageEL k R W n).subtype

theorem imageELRep_apply (g : imageEL k R W n) (v : Fin n → W) :
    imageELRep k R W n g v =
      ((g : LinearMap.GeneralLinearGroup k (Fin n → W)) : (Fin n → W) →ₗ[k] (Fin n → W)) v :=
  rfl

attribute [local simp] imageELRep_apply

/-- `G_W` is finite. Not a global instance: files that need it declare it a local instance. -/
theorem imageEL_finite [Finite k] [FiniteDimensional k W] : Finite (imageEL k R W n) := by
  haveI : Finite (Fin n → W) := Module.finite_of_finite k
  haveI : Finite ((Fin n → W) →ₗ[k] (Fin n → W)) := Module.finite_of_finite k
  infer_instance

attribute [local instance] imageEL_finite

theorem imageELRep_transitive [IsSimpleModule R W] (hn : 2 ≤ n) :
    ∀ v w : Fin n → W, v ≠ 0 → w ≠ 0 → ∃ g, imageELRep k R W n g v = w :=
  imageEL_transitive hn

/-- **Random elements of `G_W`** (main.tex l.746): for a simple `R`-module `W` with
`dim_k W ≥ 1`, `n ≥ 2` and subspaces `A, B ⊆ Wⁿ`, `𝔼_{g ∈ G_W} dim(A ∩ gB) ≤
max(0, dim A + dim B − n dim W) + log_q 2`. -/
theorem imageEL_avg_finrank_le [Fintype k] [FiniteDimensional k W] [IsSimpleModule R W]
    (hn : 2 ≤ n) (hW : 1 ≤ finrank k W) (A B : Submodule k (Fin n → W)) :
    avg (fun g : imageEL k R W n =>
        (finrank k ↥(A ⊓ B.map ((g : LinearMap.GeneralLinearGroup k (Fin n → W)) :
          (Fin n → W) →ₗ[k] (Fin n → W))) : ℝ)) ≤
      max 0 ((finrank k A : ℝ) + finrank k B - finrank k (Fin n → W)) +
        Real.logb (Fintype.card k) 2 := by
  have hN : 2 ≤ finrank k (Fin n → W) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    nlinarith
  exact avg_finrank_inf_map_le (imageELRep k R W n) (imageELRep_transitive hn) A B hN

end Instances

section SLInstance

open Matrix

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

variable (ι F) in
/-- `SL_ι(F)` acting on `F^ι`, viewed as a representation over any subfield `k` of `F`. -/
def SLRep (k : Type*) [Field k] [Algebra k F] :
    Representation k (Matrix.SpecialLinearGroup ι F) (ι → F) where
  toFun g := (Matrix.mulVecLin (g : Matrix ι ι F)).restrictScalars k
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp

theorem SLRep_apply (k : Type*) [Field k] [Algebra k F]
    (g : Matrix.SpecialLinearGroup ι F) (v : ι → F) :
    SLRep ι F k g v = (g : Matrix ι ι F) *ᵥ v := rfl

attribute [local simp] SLRep_apply

theorem SLRep_transitive (k : Type*) [Field k] [Algebra k F] [Nontrivial ι] :
    ∀ v w : ι → F, v ≠ 0 → w ≠ 0 → ∃ g, SLRep ι F k g v = w :=
  SL_transitive

/-- **Random elements of `SL_ι(F)`** for a finite field `F` with subfield `k = F_q`,
`|ι| ≥ 2`: `𝔼_g dim_k(A ∩ gB) ≤ max(0, dim A + dim B − dim_k F^ι) + log_q 2`. -/
theorem SL_avg_finrank_le (k : Type*) [Field k] [Fintype k] [Algebra k F] [Fintype F]
    [Nontrivial ι] (A B : Submodule k (ι → F)) :
    avg (fun g : Matrix.SpecialLinearGroup ι F =>
        (finrank k ↥(A ⊓ B.map (SLRep ι F k g)) : ℝ)) ≤
      max 0 ((finrank k A : ℝ) + finrank k B - finrank k (ι → F)) +
        Real.logb (Fintype.card k) 2 := by
  have : FiniteDimensional k F := Module.Finite.of_finite
  have hN : 2 ≤ finrank k (ι → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h1 : 1 ≤ finrank k F := Module.finrank_pos
    have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
    nlinarith
  exact avg_finrank_inf_map_le (SLRep ι F k) (SLRep_transitive k) A B hN

end SLInstance

end L3

end PaperIII
