import P3Heis.Generators

/-!
# The integral Heisenberg group `H₃(ℤ)`: growth of degree `4`

With the coordinates `(a, b, c)` of `P3Heis.Coords`:

* Upper bound: one generator changes `a, b` by at most `1` and `c` by at most `|a|`, so an element of word
  length `≤ n` has `|a|, |b| ≤ n` and `|c| ≤ n²`; there are at most `(2n+1)²(2n²+1) ≤ 27 n⁴` such triples.
* Lower bound: with `z = [x, y]` and `z^{qr} = [x^q, y^r]`, every `x^i y^j z^m` with `i, j ≤ r` and `m ≤ r²`
  has word length `≤ 8r` (write `m = qr + t` with `q ≤ r`, `t < r`); for `r = ⌊n/8⌋` these are
  `(r+1)²(r²+1) ≥ n⁴/8192` distinct elements of the ball of radius `n`.

Also: `H₃(ℤ)` is infinite and nilpotent (the kernel of `(a, b, c) ↦ (a, b)` is central), and `T` is symmetric
and generates `H₃(ℤ)`.
-/

namespace P3Heis

open PaperIII

namespace HeisGrowth

open Coords

/-! ### Words in `T` and walks in the Cayley graph -/

/-- `g` is a product of at most `n` elements of `T`. -/
def WL (n : ℕ) (g : heis) : Prop :=
  ∃ l : List heis, (∀ t ∈ l, t ∈ heisT) ∧ l.length ≤ n ∧ l.prod = g

theorem WL.one : WL 0 1 := ⟨[], by simp, le_rfl, rfl⟩

theorem WL.gen {t : heis} (ht : t ∈ heisT) : WL 1 t := ⟨[t], by simpa using ht, le_rfl, by simp⟩

theorem WL.mono {n m : ℕ} {g : heis} (h : WL n g) (hnm : n ≤ m) : WL m g := by
  obtain ⟨l, hl, hlen, hp⟩ := h
  exact ⟨l, hl, hlen.trans hnm, hp⟩

theorem WL.mul {n m : ℕ} {g h : heis} (hg : WL n g) (hh : WL m h) : WL (n + m) (g * h) := by
  obtain ⟨l, hl, hlen, rfl⟩ := hg
  obtain ⟨l', hl', hlen', rfl⟩ := hh
  refine ⟨l ++ l', fun t ht => ?_, by rw [List.length_append]; omega, List.prod_append⟩
  rcases List.mem_append.mp ht with h | h
  exacts [hl t h, hl' t h]

theorem WL.inv {n : ℕ} {g : heis} (hg : WL n g) : WL n g⁻¹ := by
  obtain ⟨l, hl, hlen, rfl⟩ := hg
  refine ⟨(l.map fun x => x⁻¹).reverse, fun t ht => ?_, by simpa using hlen,
    (List.prod_inv_reverse l).symm⟩
  rw [List.mem_reverse, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact heisT_inv s (hl s hs)

theorem WL.pow {n : ℕ} {g : heis} (hg : WL n g) (k : ℕ) : WL (n * k) (g ^ k) := by
  induction k with
  | zero => rw [pow_zero, mul_zero]; exact WL.one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hg

theorem exists_WL (g : heis) : ∃ n, WL n g := by
  have hg : g ∈ Subgroup.closure (heisT : Set heis) := heisT_closure ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, WL.gen hx⟩
  | one => exact ⟨0, WL.one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n + m, hn.mul hm⟩
  | inv x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hn.inv⟩

theorem adj_iff {g h : heis} : (cayGraph (fun t : heisT => (t : heis))).Adj g h ↔
    g ≠ h ∧ ((∃ t : heisT, h = g * t) ∨ ∃ t : heisT, g = h * t) :=
  SimpleGraph.fromRel_adj _ g h

theorem adj_mul (g : heis) {t : heis} (ht : t ∈ heisT) :
    (cayGraph (fun s : heisT => (s : heis))).Adj g (g * t) :=
  adj_iff.mpr ⟨fun h => gen_ne_one ht (mul_left_cancel (h.symm.trans (mul_one g).symm)),
    Or.inl ⟨⟨t, ht⟩, rfl⟩⟩

theorem exists_mul_of_adj {g h : heis} (hadj : (cayGraph (fun t : heisT => (t : heis))).Adj g h) :
    ∃ t ∈ heisT, h = g * t := by
  rcases (adj_iff.mp hadj).2 with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, t.2, ht⟩
  · exact ⟨(t : heis)⁻¹, heisT_inv _ t.2, by rw [ht, mul_inv_cancel_right]⟩

theorem exists_walk (l : List heis) (hl : ∀ t ∈ l, t ∈ heisT) (g : heis) :
    ∃ p : (cayGraph (fun t : heisT => (t : heis))).Walk g (g * l.prod), p.length = l.length := by
  induction l generalizing g with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil.copy rfl (by rw [List.prod_nil, mul_one]),
      by rw [SimpleGraph.Walk.length_copy]; rfl⟩
  | cons t l ih =>
    obtain ⟨p, hp⟩ := ih (fun s hs => hl s (by simp [hs])) (g * t)
    refine ⟨(SimpleGraph.Walk.cons (adj_mul g (hl t (by simp))) p).copy rfl
      (by rw [List.prod_cons, mul_assoc]), ?_⟩
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, hp, List.length_cons]

theorem dist_le_of_WL {n : ℕ} {g : heis} (h : WL n g) :
    (cayGraph (fun t : heisT => (t : heis))).dist 1 g ≤ n := by
  obtain ⟨l, hl, hlen, rfl⟩ := h
  obtain ⟨p, hp⟩ := exists_walk l hl 1
  have := SimpleGraph.dist_le (p.copy rfl (one_mul l.prod))
  rw [SimpleGraph.Walk.length_copy, hp] at this
  omega

theorem reachable (g : heis) : (cayGraph (fun t : heisT => (t : heis))).Reachable 1 g := by
  obtain ⟨n, l, hl, -, rfl⟩ := exists_WL g
  obtain ⟨p, -⟩ := exists_walk l hl 1
  exact ⟨p.copy rfl (one_mul _)⟩

/-! ### Upper bound -/

/-- The coordinate bounds `|a|, |b| ≤ n`, `|c| ≤ n²`. -/
def Bnd (n : ℕ) (g : heis) : Prop := |ca g| ≤ n ∧ |cb g| ≤ n ∧ |cc g| ≤ (n : ℤ) ^ 2

theorem Bnd.step {n : ℕ} {g t : heis} (hg : Bnd n g) (ht : t ∈ heisT) : Bnd (n + 1) (g * t) := by
  obtain ⟨h1, h2, h3⟩ := hg
  obtain ⟨t1, t2, t3⟩ := gen_coord ht
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hm : |ca g * cb t| ≤ n := by
    rw [abs_mul]
    nlinarith [abs_nonneg (ca g), abs_nonneg (cb t)]
  refine ⟨?_, ?_, ?_⟩
  · rw [ca_mul]; push_cast; exact (abs_add_le _ _).trans (by linarith)
  · rw [cb_mul]; push_cast; exact (abs_add_le _ _).trans (by linarith)
  · rw [cc_mul, t3, add_zero]; push_cast
    calc |cc g + ca g * cb t| ≤ |cc g| + |ca g * cb t| := abs_add_le _ _
      _ ≤ (n : ℤ) ^ 2 + n := add_le_add h3 hm
      _ ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith

theorem Bnd.mono {n m : ℕ} {g : heis} (hg : Bnd n g) (h : n ≤ m) : Bnd m g := by
  have h' : (n : ℤ) ≤ m := by exact_mod_cast h
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  exact ⟨hg.1.trans h', hg.2.1.trans h', hg.2.2.trans (by nlinarith)⟩

theorem Bnd.walk {u v : heis} (p : (cayGraph (fun t : heisT => (t : heis))).Walk u v) {n : ℕ} :
    Bnd n v → Bnd (n + p.length) u := by
  induction p with
  | nil => intro hv; simpa using hv
  | cons hadj q ih =>
    intro hv
    obtain ⟨t, ht, e⟩ := exists_mul_of_adj hadj.symm
    rw [SimpleGraph.Walk.length_cons, e, ← add_assoc]
    exact (ih hv).step ht

theorem Bnd.of_dist {g : heis} {n : ℕ} (h : (cayGraph (fun t : heisT => (t : heis))).dist 1 g ≤ n) :
    Bnd n g := by
  obtain ⟨p, hp⟩ := (reachable g).exists_walk_length_eq_dist
  have h0 : Bnd 0 1 := ⟨by simp [ca_one], by simp [cb_one], by simp [cc_one]⟩
  have := Bnd.walk p.reverse h0
  rw [SimpleGraph.Walk.length_reverse, hp, zero_add] at this
  exact this.mono h

/-- The coordinate box `[-n, n]² × [-n², n²]`. -/
def box (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2))

/-- The ball of radius `n` in the word metric of `T`. -/
abbrev Ball (n : ℕ) : Type := {g : heis // (cayGraph (fun t : heisT => (t : heis))).dist 1 g ≤ n}

/-- The coordinates of an element of the ball, in the box. -/
def ballCoord (n : ℕ) (g : Ball n) : box n :=
  ⟨(ca g.1, cb g.1, cc g.1), by
    obtain ⟨h1, h2, h3⟩ := Bnd.of_dist g.2
    rw [abs_le] at h1 h2 h3
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨h1, h2, h3⟩⟩

theorem ballCoord_injective (n : ℕ) : Function.Injective (ballCoord n) := by
  intro g h e
  have e' := congrArg Subtype.val e
  simp only [ballCoord, Prod.mk.injEq] at e'
  exact Subtype.ext (heis_ext e'.1 e'.2.1 e'.2.2)

instance (n : ℕ) : Finite (Ball n) := Finite.of_injective _ (ballCoord_injective n)

theorem card_box (n : ℕ) : (box n).card = (2 * n + 1) * ((2 * n + 1) * (2 * n ^ 2 + 1)) := by
  have h0 : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
  have c1 : ((Finset.Icc (-(n : ℤ)) n).card : ℤ) = 2 * n + 1 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  have c2 : ((Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2)).card : ℤ) = 2 * n ^ 2 + 1 := by
    rw [Int.card_Icc_of_le _ _ (by linarith)]; ring
  have : ((box n).card : ℤ) = (2 * n + 1) * ((2 * n + 1) * (2 * n ^ 2 + 1)) := by
    simp only [box, Finset.card_product]
    push_cast
    rw [c1, c2]
  exact_mod_cast this

theorem card_ball_le (n : ℕ) : Nat.card (Ball n) ≤ (2 * n + 1) * ((2 * n + 1) * (2 * n ^ 2 + 1)) := by
  have h := Nat.card_le_card_of_injective (ballCoord n) (ballCoord_injective n)
  rw [Nat.card_eq_finsetCard, card_box] at h
  exact h

/-! ### Lower bound -/

/-- `(i, j, m) ↦ x^i y^j z^m`. -/
def elem (p : ℕ × ℕ × ℕ) : heis := hx ^ p.1 * hy ^ p.2.1 * hz ^ p.2.2

theorem elem_injective : Function.Injective elem := by
  rintro ⟨i, j, m⟩ ⟨i', j', m'⟩ e
  obtain ⟨a1, a2, a3⟩ := coord_elem i j m
  obtain ⟨b1, b2, b3⟩ := coord_elem i' j' m'
  have hA := congrArg ca e
  have hB := congrArg cb e
  have hC := congrArg cc e
  simp only [elem] at hA hB hC
  rw [a1, b1] at hA
  rw [a2, b2] at hB
  rw [a3, b3] at hC
  have hi : i = i' := by exact_mod_cast hA
  have hj : j = j' := by exact_mod_cast hB
  subst hi hj
  have hm : (m : ℤ) = m' := by linarith
  have hm' : m = m' := by exact_mod_cast hm
  rw [hm']

theorem WL_elem {r i j m : ℕ} (hi : i ≤ r) (hj : j ≤ r) (hm : m ≤ r ^ 2) :
    WL (8 * r) (hx ^ i * hy ^ j * hz ^ m) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    obtain rfl : m = 0 := by simpa using hm
    simpa using WL.one
  · obtain ⟨q, t, hq, ht, rfl⟩ : ∃ q t, q ≤ r ∧ t < r ∧ m = q * r + t :=
      ⟨m / r, m % r, Nat.div_le_of_le_mul (hm.trans (le_of_eq (sq r))), Nat.mod_lt _ hr,
        by rw [mul_comm]; exact (Nat.div_add_mod m r).symm⟩
    have hzm : hz ^ (q * r + t) = (hx ^ q * hy ^ r * hx⁻¹ ^ q * hy⁻¹ ^ r) *
        (hx ^ t * hy ^ 1 * hx⁻¹ ^ t * hy⁻¹ ^ 1) := by
      rw [comm_pow, comm_pow, mul_one, pow_add]
    have hX := WL.gen hx_mem
    have hY := WL.gen hy_mem
    have hXi := WL.gen hxi_mem
    have hYi := WL.gen hyi_mem
    have hA := (((hX.pow q).mul (hY.pow r)).mul (hXi.pow q)).mul (hYi.pow r)
    have hB := (((hX.pow t).mul (hY.pow 1)).mul (hXi.pow t)).mul (hYi.pow 1)
    have hw := ((hX.pow i).mul (hY.pow j)).mul (hA.mul hB)
    rw [hzm]
    exact hw.mono (by omega)

theorem card_ball_ge (n r : ℕ) (hr : 8 * r ≤ n) :
    (r + 1) * ((r + 1) * (r ^ 2 + 1)) ≤ Nat.card (Ball n) := by
  let B : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (r + 1) ×ˢ (Finset.range (r + 1) ×ˢ Finset.range (r ^ 2 + 1))
  have hB : B.card = (r + 1) * ((r + 1) * (r ^ 2 + 1)) := by
    simp only [B, Finset.card_product, Finset.card_range]
  let f : B → Ball n := fun p => ⟨elem p.1, by
    obtain ⟨⟨i, j, m⟩, hp⟩ := p
    simp only [B, Finset.mem_product, Finset.mem_range] at hp
    exact (dist_le_of_WL (WL_elem (Nat.lt_succ_iff.mp hp.1) (Nat.lt_succ_iff.mp hp.2.1)
      (Nat.lt_succ_iff.mp hp.2.2))).trans (by omega)⟩
  have hf : Function.Injective f := fun p p' e =>
    Subtype.ext (elem_injective (congrArg Subtype.val e))
  rw [← hB, ← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective f hf

/-! ### Nilpotency -/

/-- `(a, b, c) ↦ (a, b)`, a homomorphism `H₃(ℤ) → ℤ²`. -/
def abHom : heis →* Multiplicative (ℤ × ℤ) where
  toFun g := Multiplicative.ofAdd (ca g, cb g)
  map_one' := by
    show Multiplicative.ofAdd (ca 1, cb 1) = 1
    rw [ca_one, cb_one]; rfl
  map_mul' g h := by
    show Multiplicative.ofAdd (ca (g * h), cb (g * h)) =
      Multiplicative.ofAdd (ca g, cb g) * Multiplicative.ofAdd (ca h, cb h)
    rw [ca_mul, cb_mul]; rfl

open Subgroup in
theorem isNilpotent : Group.IsNilpotent heis := by
  refine isNilpotent_of_ker_le_center abHom fun g hg => ?_
  have e : Multiplicative.ofAdd (ca g, cb g) = (1 : Multiplicative (ℤ × ℤ)) := MonoidHom.mem_ker.mp hg
  have h1 : ca g = 0 ∧ cb g = 0 := by simpa using congrArg Multiplicative.toAdd e
  refine Subgroup.mem_center_iff.mpr fun h => heis_ext ?_ ?_ ?_
  · rw [ca_mul, ca_mul, add_comm]
  · rw [cb_mul, cb_mul, add_comm]
  · rw [cc_mul, cc_mul, h1.1, h1.2]; ring

end HeisGrowth

open HeisGrowth Coords

/-- `H₃(ℤ)` is infinite (the powers `x^n` have first coordinate `n`). -/
theorem heis_infinite : Infinite heis :=
  Infinite.of_injective (fun n : ℕ => hx ^ n) fun m n h => by
    have e := congrArg ca h
    simp only [(pow_typeA cb_hx cc_hx m).1, (pow_typeA cb_hx cc_hx n).1, ca_hx, mul_one] at e
    exact_mod_cast e

/-- `T = T⁻¹`. -/
theorem heisT_inv_mem : ∀ t ∈ heisT, t⁻¹ ∈ heisT := heisT_inv

/-- `T` generates `H₃(ℤ)`. -/
theorem heisT_closure_eq_top : Subgroup.closure (heisT : Set heis) = ⊤ := heisT_closure

/-- `H₃(ℤ)` is nilpotent. -/
theorem heis_isNilpotent : Group.IsNilpotent heis := HeisGrowth.isNilpotent

/-- `H₃(ℤ)` has a nilpotent subgroup of finite index (itself). -/
theorem heis_virtually_nilpotent : ∃ H : Subgroup heis, H.FiniteIndex ∧ Group.IsNilpotent H := by
  have := heis_isNilpotent
  exact ⟨⊤, inferInstance, inferInstance⟩

/-- **`H₃(ℤ)` has polynomial growth of degree `4`** with respect to `T = {x^{±1}, y^{±1}}`:
`n⁴/8192 ≤ β(n) ≤ 27 n⁴` for `n ≥ 1`. -/
theorem heis_growth : HasGrowthDegree (fun t : heisT => (t : heis)) 4 := by
  refine ⟨1 / 8192, 27, by norm_num, by norm_num, fun n hn => ⟨?_, ?_⟩⟩
  · have hlow := card_ball_ge n (n / 8) (Nat.mul_div_le n 8)
    have h8 : n ≤ 8 * (n / 8 + 1) := by omega
    show 1 / 8192 * (n : ℝ) ^ 4 ≤ (Nat.card (Ball n) : ℝ)
    have hlowR : (((n / 8 + 1) * ((n / 8 + 1) * ((n / 8) ^ 2 + 1)) : ℕ) : ℝ) ≤ Nat.card (Ball n) := by
      exact_mod_cast hlow
    have h8R : (n : ℝ) ≤ 8 * (((n / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast h8
    push_cast at hlowR
    set R : ℝ := ((n / 8 : ℕ) : ℝ)
    have hR : 0 ≤ R := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h4 : (n : ℝ) ^ 4 ≤ (8 * (R + 1)) ^ 4 := pow_le_pow_left₀ hn0 h8R 4
    have h5 : (R + 1) ^ 2 ≤ 2 * (R ^ 2 + 1) := by nlinarith [sq_nonneg (R - 1)]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (R + 1))
    nlinarith [h4, h6]
  · show (Nat.card (Ball n) : ℝ) ≤ 27 * (n : ℝ) ^ 4
    have h1 : 2 * n + 1 ≤ 3 * n := by omega
    have h2 : 2 * n ^ 2 + 1 ≤ 3 * n ^ 2 := by
      have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
      linarith
    have h3 : Nat.card (Ball n) ≤ 27 * n ^ 4 :=
      calc Nat.card (Ball n) ≤ (2 * n + 1) * ((2 * n + 1) * (2 * n ^ 2 + 1)) := card_ball_le n
        _ ≤ (3 * n) * ((3 * n) * (3 * n ^ 2)) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
        _ = 27 * n ^ 4 := by ring
    exact_mod_cast h3

end P3Heis
