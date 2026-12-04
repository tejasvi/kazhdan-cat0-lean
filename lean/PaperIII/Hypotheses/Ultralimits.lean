import PaperIII.Defs.Ultralimit
/-!
# Named hypothesis (approved 2026-12-02 by the user): geometric dimension under ultralimits
# (Lytchak05, Lemma 11.1, as quoted in CL10 §2.1) — fact (G3) of the paper
-/

namespace PaperIII

universe u

/-- **Lytchak: geometric dimension does not increase under ultralimits** (fact (G3), main.tex
l.189: "If `(X_i,x_i)` are pointed CAT(0) spaces of geometric dimension at most `n`, then every
ultralimit `lim_ω(X_i,x_i)` has geometric dimension at most `n` [Lytchak05, Lemma 11.1], quoted in
[CL10, §2.1]"; used in Prop 3.7 for the class `𝒞_n`, l.365, hence in Theorem 3.8).

Source: A. Lytchak, *Rigidity of spherical buildings and joins*, GAFA 15 (2005), 720–752
[`Lytchak05`], Lemma 11.1 (author's post-referee preprint, pp. 25–26):
> 11.1. Ultralimits. Let ω be a fixed non-principal ultrafilter on the set of natural numbers.
> […] Let namely (X_j, x_j) be a sequence of pointed metric spaces. Then
> (X, x) = lim_ω(X_j, x_j) consists of all sequences (z_j) with uniformely bounded d(z_j, x_j),
> where z_j is a point in the space X_j. The metric on this set X is defined by the pseudo-metric
> d((z_j), (z̄_j)) = lim_ω(d(z_j, z̄_j)). […] An ultralimit (X, x) of CAT(κ) spaces (X_j, x_j) is
> a CAT(κ) space, that is geodesically complete if so are all the spaces X_j.
> […]
> Lemma 11.1. Let (X_j, x_j) be a sequence of CAT(1) spaces of dimension ≤ r. Then the
> ultralimit (X, x) = lim_ω(X_j, x_j) has also dimension at most r.
> […]
> Remark 11.2. By rescaling the spaces we see, that the last two results are true for arbitrary
> CAT(κ) spaces.

(Lytchak's Definition 2.2: "A metric space X is called CAT(1) if it is complete, π-geodesic and
each triangle with perimeter less than 2π is not thicker than the corresponding triangle in the
round sphere S²"; "dimension" is Kleiner's geometric dimension, §2.8.)

As quoted in P.-E. Caprace, A. Lytchak, *At infinity of finite-dimensional CAT(0) spaces*, Math.
Ann. 346 (2010) [`CL10`], §2.1 (local arXiv:0810.2895v2):
> Moreover, if (X_i, x_i) is a sequence of pointed CAT(κ) spaces of geometric dimension ≤ n,
> then their ultralimit lim_ω(X_i, x_i) with respect to some ultrafilter is a CAT(κ) space of
> dimension at most n, see [Lyt05b, Lemma 11.1].

Lean form: the case `κ = 0` (the paper's (G3)), for complete spaces (Lytchak's CAT(κ) spaces are
complete) and a nonprincipal ultrafilter (as in Lytchak and in the paper, l.194): the ultralimit
`Ultralimit ω x` is a CAT(0) space of geometric dimension `≤ n` (`GdimLE`, via Kleiner's
Theorem A, which Lytchak §2.8 also quotes). -/
def H_LytchakUltralimit : Prop :=
  ∀ (n : ℕ) (ω : Ultrafilter ℕ), IsNonprincipal ω →
    ∀ (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (x : ∀ i, X i),
      (∀ i, IsHadamard (X i) ∧ GdimLE (X i) n) →
      IsCAT0 (Ultralimit ω x) ∧ GdimLE (Ultralimit ω x) n

end PaperIII
