# G. N. Chebotarev (1954), "On the Problem of Resolvents" (`arXiv:2107.01006v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander J. Sutherland's English translation (`arXiv:2107.01006v2`) of
G. N. Chebotarev's 1954 paper *On the Problem of Resolvents* (*Uchenye Zapiski Kazanskogo
Gosudarstvennogo Universiteta*, 1954).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies encountered while
formalizing Alexander J. Sutherland's English translation (`arXiv:2107.01006v2`,
`main.tex`) of G. N. Chebotarev's 1954 paper *On the Problem of
Resolvents*. As noted in the Translator's Note (`main.tex:228–229`):

> *"Translator's Note: This is a translation of the original mathematics. In particular, errors in
> the text have not been fixed. The errors in question come from considering intersections in
> affine spaces instead of in projective spaces."*

Each item below cites the exact passage in `arXiv:2107.01006v2`, describes the mathematical issue
and its projective/separable formulation, and points to a compiling Lean 4 counterexample inside
`namespace Papers.arxiv_2107_01006`.

---

### 1. Homogeneous vs. Fixed-Leading-Coefficient Affine Tschirnhaus Coordinates

- **Source location**: `arXiv:2107.01006v2`, `main.tex:229, 238, 252–270, 274`.
- **Source statement**: Equations (2) (`main.tex:238`) and the proof of the unnumbered Proposition
  (`main.tex:267`) write the Tschirnhaus substitution in the affine chart
  $y = t_0 + t_1 x + \dots + t_{n-2} x^{n-2} + x^{n-1}$ with leading coefficient $t_{n-1} = 1$,
  while later (`main.tex:274`) rescaling $y$ by an $n$-th root to normalize $C_n = 1$ and
  intersecting hypersurfaces $C_1 = \dots = C_5 = 0$ whose common zeros may lie on the hyperplane
  at infinity $t_{n-1} = 0$.
- **Discrepancy & counterexample**: With $t_{n-1}$ fixed to $1$ (`affineTschirnhausPoly`), scalar
  rescaling $y \mapsto \mu y$ is unavailable and normalization to $C_n = 1$ can fail even for a
  monic separable polynomial over a characteristic-zero field: for $g(x) = x^2 - 1$ over any field
  $K$ with $\mathrm{char}\,K \neq 2$, every affine substitution $y = t_0 + x$ yields
  $y^2 - 2 t_0 y + (t_0^2 - 1) = 0$, so $C_1 = -2 t_0 = 0$ forces $C_2 = -1 \neq 1$
  (`affine_quadratic_no_normalized_resolvent` in `Papers/arxiv_2107_01006/ResolventForm.lean`).
- **Formalization**: `Defs.lean` parameterizes degree-$< n$ Tschirnhaus polynomials homogeneously on
  $K^n \setminus \{0\}$ via `tschirnhausPoly` ($y = \sum_{i=0}^{n-1} t_i x^i$), so `tschirnhausCoeffForm`
  is genuinely homogeneous of degree $k + 1$ on $K^n$ (`isHomogeneous_tschirnhausCoeffForm`) and
  closed under nonzero scalar rescaling (`tschirnhausCoeff_smul`). Correspondingly,
  `HasDirectParamResolvent` and `HasNormalizedParamResolvent` (`Defs.lean`) allow general
  Tschirnhaus-admissible transforms $T \in M[X]$ without fixing $t_{n-1} = 1$, under which
  `admitsNormalizedParamResolvent_of_admitsParamResolvent` (`ResolventForm.lean`) holds.

---

### 2. Separability and Tschirnhaus Admissibility in the Normalized-Form Proposition

- **Source location**: `arXiv:2107.01006v2`, `main.tex:250, 252–270` (Definition of $s$-parameter
  resolvent and unnumbered Proposition).
- **Source statement**: The unnumbered Proposition (`main.tex:252–255`) asserts that if the degrees
  of secondary resolvents are unrestricted, any $s$-parameter resolvent
  $g(z) = z^n + B_1 z^{n-1} + \dots + B_n = 0$ can be transformed into the normalized form
  $y^n + C_{n-s} y^s + \dots + C_{n-1} y + 1 = 0$ ($C_1 = \dots = C_{n-s-1} = 0$, $C_n = 1$).
- **Discrepancy & counterexample**: In classical resolvent theory, an $s$-parameter resolvent
  transform is tacitly required to be separable / Tschirnhaus-admissible (separating the roots of
  $f$ so that $K(x) = K(y)$). If $g$ has repeated roots (or if an inadmissible transform collapses
  distinct roots), algebraic relations among power sums obstruct simultaneously setting
  $C_1 = \dots = C_{n-s-1} = 0$ and $C_n = 1$: for the monic quartic $g(x) = x^3(x - 1)$ ($n = 4$,
  $s = 1$) over any characteristic-zero field $K$, every polynomial $T \in K[X]$ gives
  $C_1 = -(3a + b)$, $C_2 = 3a^2 + 3ab$, and $C_4 = a^3 b$ ($a = T(0)$, $b = T(1)$), so
  $C_1 = C_2 = 0$ forces $a = 0$ and hence $C_4 = 0 \neq 1$
  (`nonseparable_quartic_no_normalized_resolvent` in `Papers/arxiv_2107_01006/ResolventForm.lean`).
- **Formalization**: `HasDirectParamResolvent`, `HasNormalizedParamResolvent`,
  `AdmitsParamResolvent`, and `AdmitsNormalizedParamResolvent` (`Defs.lean`) require monic
  separable equations and `Polynomial.TschirnhausAdmissible` transforms (`HasDirectParamResolvent`
  also accepts `f.natDegree ≤ 1` directly), and the normalized-form, Wiman, and Chebotarev theorems
  make the classical characteristic-zero ground-field hypothesis (`[CharZero k]`) explicit (used
  for separability of $y^n + 1 = 0$, primitive-element extensions, polynomial depression, and
  admissibility from $C_1 = 0$), under which `admitsNormalizedParamResolvent_of_admitsParamResolvent`
  (`ResolventForm.lean`) holds in full. In Wiman's and Chebotarev's constructions for `genericPoly`,
  `tschirnhausAdmissible_and_irreducible_of_alternating` (`GenericGalois.lean`) proves that any
  nonzero homogeneous vector $t$ satisfying $C_1 = 0$ over an extension preserving the alternating
  Galois action is automatically Tschirnhaus-admissible and yields an irreducible resolvent with
  $C_n \neq 0$.

---

### 3. Affine vs. Projective Hyperplane and Plane Slices in Lemma 2.1 and Lemma 2.2

- **Source location**: `arXiv:2107.01006v2`, `main.tex:229, 307–315` (Lemma 2.1) and
  `main.tex:317–347` (Lemma 2.2).
- **Source proof steps**:
  1. In the proof of Lemma 2.1 (`main.tex:312`), two quadratic cones in $3k$-space are intersected
     with *"any two-dimensional plane that does not pass through their vertex"* to obtain a common
     generator, and with a $(3k - 1)$-dimensional affine hyperplane missing the vertex.
  2. In the proof of Lemma 2.2 (`main.tex:322`), a cubic cone in $5$-space is intersected with *"a
     four-dimensional plane that does not pass through its top"* to find a smooth/base point, and
     then (`main.tex:346`) the resulting quadratic and cubic cones $\phi_2' = 0$, $\phi_3' = 0$ in
     $3$-space are intersected with *"any two-dimensional plane not passing through their vertex"*.
- **Discrepancy & counterexamples**: While the statements of Lemma 2.1 and Lemma 2.2 (existence of a
  $k$-dimensional linear subspace in $3k$-space and a $2$-dimensional linear subspace in $5$-space)
  hold unconditionally, an arbitrarily chosen affine plane or affine hyperplane missing the vertex
  can have empty intersection with the cones when all common generators lie in the parallel linear
  subspace ("at infinity"):
  - `errata_lemma1_affine_plane_empty` (`TangentPlane.lean`): over any field $K$, the homogeneous
    quadratics $Q_1 = x_0 x_1 - x_2^2$ and $Q_2 = x_0 x_1 - 2 x_2^2$ share the nonzero generator
    $(1, 0, 0)$ but have no common zero on the affine plane $x_2 = 1$.
  - `errata_lemma2_hyperplane_slice_empty` (`TangentPlane.lean`): over any field $K$, the
    homogeneous cubic cone $P = x_4^3$ in $K^5$ vanishes identically on a $2$-dimensional linear
    subspace yet has no zero on the affine hyperplane $x_4 = 1$.
  - `errata_lemma2_affine_plane_empty` (`TangentPlane.lean`): over any field $K$, the homogeneous
    quadratic $\varphi_2 = x_0 x_1 - x_2^2$ and homogeneous cubic
    $\varphi_3 = x_0(x_0 x_1 - x_2^2) + x_2^3$ share the generator $(1, 0, 0)$ yet have no common
    zero on the affine plane $x_2 = 1$.
- **Formalization**: `Cones.lean` proves projective Bézout elimination in three homogeneous
  variables (`exists_common_zero_three_vars`) covering both the affine chart $z_2 \neq 0$ and the
  line at infinity $z_2 = 0$, and proves Lemma 2.1 (`lemma1_isAlgClosed`, `lemma1_tower`) and
  Lemma 2.2 (`lemma2_isAlgClosed`, `lemma2_tower`) directly on homogeneous linear subspaces
  (`Submodule M (Fin m → M)`) without choosing affine slices.

## Source & Attribution

- **Title**: *G.N. Chebotarev's "On the Problem of Resolvents"* (compiled title: *On the Problem of Resolvents*, English translation of G. N. Chebotarev, 1954)
- **Author(s)**: Alexander J. Sutherland (English translation; original Russian work by G. N. Chebotarev, 1954)
- **Copyright**: Copyright © 2021 Alexander J. Sutherland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.01006 (`arXiv:2107.01006v2`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2107.01006v2` (the latest arXiv version).
- **Mathematical scope**: Over an arbitrary characteristic-zero ground field $k$ (`[Field k] [CharZero k]`), this directory formalizes:
  1. The general monic degree-$n$ equation $f(x) = x^n + a_1 x^{n-1} + \dots + a_n = 0$ over $k(a_1, \dots, a_n)$ (`GenCoeffField`, `genericPoly`), its full symmetric Galois group $S_n$ (`genericPoly_hasFullSymmetricGaloisGroup`), Tschirnhaus transformations, and the homogeneity of the transformed coefficients $C_1, \dots, C_n$ of degrees $1, \dots, n$ (`isHomogeneous_tschirnhausCoeffForm`).
  2. Recursive $s$-parameter resolvent towers (`HasDirectParamResolvent`, `AdmitsParamResolvent`) and the unnumbered Proposition (`main.tex:252–270`) reducing any $s$-parameter resolvent to the normalized form $y^n + C_{n-s} y^s + \dots + C_{n-1} y + 1 = 0$ when secondary-resolvent degrees are unrestricted (`admitsNormalizedParamResolvent_of_admitsParamResolvent`).
  3. Projective Bézout elimination in three homogeneous variables (`exists_common_zero_three_vars`), Chebotarev's Lemma 2.1 on the common $k$-dimensional linear subspace of two quadratic cones in $3k$-dimensional space (`lemma1_isAlgClosed`, `lemma1_tower`), and Lemma 2.2 on a $2$-dimensional linear subspace inside a cubic cone in $5$-dimensional space (`lemma2_isAlgClosed`, `lemma2_tower`).
  4. Wiman's cited 1927 $(m - 5)$-parameter resolvent theorem for $m \ge 10$ (`wiman_admitsNormalizedParamResolvent_of_alternating`, `wiman_theorem_normalized`, `wiman_theorem`) and the resulting $15$-parameter resolvent solvability for all monic separable polynomials of degree at most $20$ (`admitsParamResolvent_fifteen_of_natDegree_le_twenty`).
  5. Chebotarev's tangent-hyperplane reduction to $T_{n-4}$, the projective $2$-plane (`finrank = 3` homogeneous subspace) inside $C_1 = C_2 = C_3 = 0$ for $n \ge 19$ (`chebotarev_plane_of_ge_nineteen`), the five-coefficient annihilation $C_1 = \dots = C_5 = 0$ over a degree-$\le 20$ tower for $n \ge 21$ (`chebotarev_five_coeff_zero_tower`), and Chebotarev's main $(n - 6)$-parameter resolvent theorem for $n \ge 21$ (`chebotarev_theorem1_normalized`, `chebotarev_theorem1`), together with a concrete specialization at $k = \mathbb{Q}$, $n = 21$ (`chebotarev_n21_rat_witness`).
- **Note on unproved concluding remark**: The single-sentence concluding remark after the proof of the main theorem (`main.tex:384`), noting without proof that iterating the method yields $(n - 7)$-parameter resolvents for $n \ge 121$, is outside the proved scope of the source text and is not formalized.
- **Statement discrepancies & projective formulation**: See `## Formalization Notes` for notes on homogeneous vs. affine intersections (flagged in the Translator's Note, `main.tex:229`) and separability/admissibility in the normalized-form reduction, paired with compiling counterexamples in `ResolventForm.lean` and `TangentPlane.lean`.

## Module & Source Correspondence

All declarations reside in `namespace Papers.arxiv_2107_01006` across the modules under `Papers/arxiv_2107_01006/`.

| Source item (`main.tex`, `arXiv:2107.01006v2`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Setup & Eqs. (1)–(2), homogeneity of $C_1, \dots, C_n$ (lines 230–248) | `Defs.lean` | `GenCoeffField`, `genericPoly`, `tschirnhausPoly`, `affineTschirnhausPoly`, `tschirnhausCoeff`, `tschirnhausCoeffForm`, `eval_tschirnhausCoeffForm`, `isHomogeneous_tschirnhausCoeffForm` |
| Definition of $s$-parameter resolvent & Eq. (3) normalized form (lines 250–255) | `Defs.lean` | `HasDirectParamResolvent`, `HasNormalizedParamResolvent`, `AdmitsParamResolvent`, `AdmitsNormalizedParamResolvent` |
| Unnumbered Proposition: reduction to normalized form Eq. (3) (lines 252–270) | `ResolventForm.lean` | `admitsNormalizedParamResolvent_of_admitsParamResolvent`, `nonseparable_quartic_no_normalized_resolvent`, `affine_quadratic_no_normalized_resolvent` |
| Cited Wiman $(m - 5)$-parameter resolvent ($m \ge 10$) & degree-$\le 20$ bound (lines 278–286, 381) | `Wiman.lean`, `Chebotarev.lean` | `wiman_four_coeff_zero_tower`, `wiman_admitsNormalizedParamResolvent_of_alternating`, `wiman_genericPoly_admitsNormalizedParamResolvent`, `wiman_theorem_normalized`, `wiman_theorem`, `admitsParamResolvent_fifteen_of_natDegree_le_twenty` |
| Polar/Taylor expansion & tangent reduction to $T_{n-4}$; plane for $n \ge 19$ (lines 291–305, 353–374) | `Defs.lean`, `TangentPlane.lean` | `cubicPolarLinear`, `cubicPolarQuad`, `eval_smul_add_cubic`, `chebotarev_plane_of_ge_nineteen` |
| Lemma 2.1: common $k$-subspace of two quadratic cones in $3k$-space (lines 307–315) | `Cones.lean` | `lemma1_isAlgClosed`, `lemma1_tower` |
| Lemma 2.2: $2$-plane in a cubic cone in $5$-space (lines 317–347) | `Cones.lean` | `lemma2_isAlgClosed`, `lemma2_tower` |
| Galois group $S_n$ of `genericPoly` & alternating action along towers (implicit in lines 230–255, 349–382) | `GenericGalois.lean` | `genericPoly_hasFullSymmetricGaloisGroup`, `HasAlternatingGaloisAction`, `hasAlternatingGaloisAction_adjoin_root`, `tschirnhausAdmissible_and_irreducible_of_alternating` |
| Theorem 2.3: general equation of degree $n \ge 21$ admits an $(n - 6)$-parameter resolvent (lines 349–382) | `TangentPlane.lean`, `Chebotarev.lean` | `chebotarev_five_coeff_zero_tower`, `chebotarev_admitsNormalizedParamResolvent_of_alternating`, `chebotarev_admitsParamResolvent_of_alternating`, `chebotarev_genericPoly_admitsNormalizedParamResolvent`, `chebotarev_genericPoly_admitsParamResolvent`, `chebotarev_theorem1_normalized`, `chebotarev_theorem1`, `chebotarev_n21_rat_witness` |
