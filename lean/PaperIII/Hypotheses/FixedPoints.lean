import PaperIII.Defs.Groups
/-!
# Named hypotheses for §3: GS (Thm 3.1), EJZ (Thm 3.2), Helly (Lemma 3.3), Mimura–Sako

Each `H_…` is a `Prop` used only as an explicit argument of hypothesis-relative statements
(`Statements/Rel.lean`). Verbatim source texts were taken from local copies of the sources.
-/

namespace PaperIII

open Filter

universe u

/-- **GS: Golod–Shafarevich theorem** (paper Thm 3.1, main.tex l.276–278: "If `⟨X | R⟩`
satisfies the Golod–Shafarevich condition, then the pro-`p` completion of the group
`F/⟨⟨R⟩⟩` is infinite.").

Source: M. Ershov, *Golod–Shafarevich groups: a survey*, Internat. J. Algebra Comput. 22 (2012),
1230001 [`Ershov12`], Theorem 3.1 and the Remark preceding it (local preprint, §3.1):
> Remark: It is more common to call an abstract group G Golod-Shafarevich if it has an abstract
> presentation (X, R) s.t. 1 − |X|τ + H_R(τ) < 0 for some τ ∈ (0, 1). This condition is
> certainly sufficient for G to be Golod-Shafarevich in our sense since if an abstract group G is
> given by a presentation (X, R), then its pro-p completion G_p̂ is given by the same
> presentation (X, R), considered as a pro-p presentation (see, e.g., [Lu1, Lemma 2.1]). […]
>
> Theorem 3.1 (Golod-Shafarevich). Golod-Shafarevich groups are infinite.

with (§3.1) "D(f) = deg(ι(f) − 1)" for the Magnus embedding `ι`, "H_R(t) = Σ_{r∈R} t^{D(r)}", and
"D(f) = n if and only if f ∈ D_n F \ D_{n+1} F" for the Zassenhaus filtration
`D_n G = {g : g − 1 ∈ Mⁿ}`, `M` the augmentation ideal.

Lean form: for a prime `p`, `d` generators and any set of relators `R` (countable, as `F(X)` is)
satisfying `GSCondition` (degrees `zDeg`, the Zassenhaus filtration of `F_p[F]`), the pro-`p`
completion of `PresentedGroup R` is infinite, i.e. it has normal subgroups of `p`-power index of
unbounded index (`ProPCompletionInfinite`; equivalent, see `Defs/Groups`). -/
def H_GS : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (d : ℕ) (R : Set (FreeGroup (Fin d))),
    GSCondition p d R → ProPCompletionInfinite p (PresentedGroup R)

/-- **EJZ: property (T) of `G(K_d, F_p)`** (paper Thm 3.2, main.tex l.282–284: "If `d ≥ 6` and
`p > (d−1)²` is a prime, then `G(K_d,F_p)` has property (T).").

Source: M. Ershov, A. Jaikin-Zapirain, *Property (T) for noncommutative universal lattices*,
Invent. Math. 179 (2010), 303–347 [`EJZ10`], Proposition 7.4 (local accepted manuscript, §7.3):
> Proposition 7.4. Let d ≥ 6, and let p > (d − 1)^2 be a prime. Let K_d be the complete graph on
> d vertices, and let G be the basic KMS group G(K_d, F_p). Then G is a Golod-Shafarevich group
> with respect to p and has property (T).

and, in its proof, "G = ⟨x_1, . . . , x_d | x_i^p = 1, [x_i, x_j, x_i] = 1 for any 1 ≤ i ≠ j ≤ d⟩"
with `[x,y] = x⁻¹y⁻¹xy` (EJZ10 (4.1)). Only the (T) part is assumed (as in the paper);
`G(K_d,F_p)` is `GKd d p`, property (T) is `HasPropertyT` (BHV08 Def. 1.1.3). -/
def H_EJZ : Prop :=
  ∀ (d p : ℕ), 6 ≤ d → p.Prime → (d - 1) ^ 2 < p → HasPropertyT (GKd d p)

/-- **Helly: Helly's theorem for closed convex sets in finite geometric dimension** (paper
Lemma 3.3, main.tex l.287–289: "Let `X` be a Hadamard space with `gdim X ≤ n`, and let
`C_1, …, C_k` be closed convex subsets of `X`. If every subfamily of at most `n+1` of them has a
common point, then `C_1 ∩ ⋯ ∩ C_k ≠ ∅`.").

Sources (Kleiner, Caprace–Lytchak). P.-E. Caprace, A. Lytchak, *At infinity of finite-dimensional
CAT(0) spaces*, Math. Ann. 346 (2010), 1–21 [`CL10`], Lemma 2.2 (local arXiv:0810.2895v2):
> The following statement is an immediate consequence of [Kle99, Proposition 5.3] since
> intersections of convex sets are either empty or contractible.
>
> Lemma 2.2. Let X be a CAT(0) space of geometric dimension ≤ n. Let {U_α}_{α∈A} be a finite
> family of open convex subsets of X. If for each subset B ⊂ A with at most n + 1 elements the
> intersection ⋂_{α∈B} U_α is non-empty, then ⋂_{α∈A} U_α is non-empty.

and the proof of CL10 Lemma 3.1 (balls), which the paper extends to closed convex sets using the
finite intersection property of bounded closed convex sets [LS97, Mon06]; B. Kleiner, *The local
structure of length spaces with curvature bounded above*, Math. Z. 231 (1999) [`Kleiner99`],
Proposition 5.3. The hypothesis is stated as the paper's Lemma 3.3 (complete spaces, closed
convex sets), with `gdim` via Kleiner's Theorem A (`GdimLE`). -/
def H_Helly : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsHadamard X → ∀ n : ℕ, GdimLE X n →
    ∀ (k : ℕ) (C : Fin k → Set X), (∀ i, IsClosed (C i)) → (∀ i, IsConvexSet (C i)) →
      (∀ B : Finset (Fin k), B.card ≤ n + 1 → (⋂ i ∈ B, C i).Nonempty) → (⋂ i, C i).Nonempty

/-- **Mimura–Sako** (used in Cor 3.10, main.tex l.392: "By [MS19, Theorem A(i)(1)] with the class
`𝓜` of complete CAT(0) spaces and `q = 2`, together with [MS19, Lemma 4.8] […], `Ḡ` admits an
equivariant coarse embedding into a Hadamard space `Z`, that is, a metrically proper isometric
action on `Z`.").

Source: M. Mimura, H. Sako, *Group approximation in Cayley topology and coarse geometry, Part II:
Fibred coarse embeddings*, Anal. Geom. Metr. Spaces 7 (2019), 62–108 [`MS19`] (local
arXiv:1804.10614v2), Theorem A(i)(1):
> Theorem A (Main Theorem). Let M be a non-empty class of metric spaces. Let (G_m)_{m∈N} be a
> sequence in G(k) (k ∈ N_{≥1}). (i) (1) Assume that all G_m, m ∈ N, are finite. Then, for every
> q ∈ [1, ∞), the following holds true: If ⊔_{m∈N} Cay(G_m) admits a fibred coarse embedding into
> M as a disjoint union, then ∂_Cay(G_m)_{m∈N} is uniformly a-F_q(M)-menable.

and Lemma 4.8:
> Lemma 4.8. Let CAT(0) denote the class of all complete CAT(0) spaces. Then for M = CAT(0), we
> have that UP(M) ⊆ M, FS_2(M) ⊆ M and ℓ_2(M) ⊆ M. Since F_2(M) ⊆ FS_2(M) in general, Lemma 4.8
> also implies that F_2(CAT(0)) ⊆ CAT(0).

**Specialised form** (the instance used by the paper; the Cayley-topology framework of MS19 is
not formalised): `Γ` generated by a finite family `s`, `N_k` a decreasing chain of finite-index
normal subgroups with trivial intersection (so the marked groups `(Γ/N_k, s)` converge to
`(Γ, s)` and the Cayley boundary is `{(Γ, s)}`); if the Cayley graphs `Cay(Γ/N_k, s)` coarsely
embed uniformly into a complete CAT(0) space (a coarse embedding of the disjoint union, which is
a fibred coarse embedding, MS19 Remark 3.6), then `Γ` admits an equivariant coarse embedding into
a complete CAT(0) space: an isometric action `ρ` and a point `z` with
`ρ₋(|g|) ≤ d(z, gz) ≤ ρ₊(|g|)`, `ρ₋ → ∞`. (MS19 uses right actions and right-invariant word
metrics; the specialised form uses left actions, which is equivalent via `g ↦ g⁻¹`.) -/
def H_MimuraSako : Prop :=
  ∀ (Γ : Type) [Group Γ] (I : Type) [Fintype I] (s : I → Γ), Generates s →
    ∀ (N : ℕ → Subgroup Γ) [∀ k, (N k).Normal], (∀ k, (N k).FiniteIndex) → Antitone N →
      (⨅ k, N k) = ⊥ →
      (∃ (M : Type u) (_ : MetricSpace M), IsHadamard M ∧
        UniformlyCoarselyEmbeds (fun k => Γ ⧸ N k)
          (fun k => wordDist (fun i => (QuotientGroup.mk (s i) : Γ ⧸ N k))) M) →
      ∃ (Z : Type u) (_ : MetricSpace Z), IsHadamard Z ∧
        ∃ (ρ : Γ →* (Z ≃ᵢ Z)) (z : Z) (ρm ρp : ℝ → ℝ), Tendsto ρm atTop atTop ∧
          ∀ g : Γ, ρm (wordDist s 1 g) ≤ dist z (ρ g z) ∧ dist z (ρ g z) ≤ ρp (wordDist s 1 g)

end PaperIII
