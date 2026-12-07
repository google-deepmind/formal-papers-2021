# Isometries of Ultrametric Normed Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Javier Cabello Sánchez and José Navarro Garmendia**, *"Isometries of ultrametric normed spaces"*, `arXiv:2108.00812v1` (2021).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing **Javier Cabello Sánchez and José Navarro Garmendia**, *"Isometries of ultrametric normed spaces"* (`arXiv:2108.00812v1`, `NAIsometries.tex`), together with compiling counterexamples and amended statements in Lean 4.

---

### 1. Unequal-Radius Sphere Isometries over Discretely Valued $\mathbb{F}_2$-Residue Fields (Section 3.2, Proposition 3.4)

- **Source location**: `arXiv:2108.00812v1`, `NAIsometries.tex`, Section 3.2, Proposition 3.4 (``, lines 427–451).
- **Note**: Proposition 3.4 states that if $(X, \|\cdot\|_X)$ and $(Y, \|\cdot\|_Y)$ are ultrametric normed spaces over a nontrivially valued field $\mathbb{K}$, $r, r' > 0$ with $r S_X \neq \emptyset$ (denoting the sphere $S_X(r) = \{x \in X : \|x\|_X = r\}$), and $\tau : S_X(r) \to S_Y(r')$ is a surjective isometry, then $r' = r$ and $\tau$ extends to a surjective isometry $\widetilde{\tau} : X \to Y$. The proof (lines 435–450) implicitly treats $r'$ as equal to $r$ from its second sentence onward.
  While nontriviality of the valuation forces $\mathrm{diam}\,S_X(r) = r$ over densely valued fields and over fields with $|2| = 1$ (such as $\mathbb{Q}_p$ for $p \ge 3$), over a discretely valued field with residue field $\mathbb{F}_2$ such as $\mathbb{Q}_2$ a sphere consisting of a single open ball of radius $r$ can have strictly smaller diameter and be surjectively isometric to a sphere of a different radius $r' \neq r$ partitioned into infinitely many open balls of radius $r'$. Specifically, on the complete ultrametric Banach space $X = \mathbb{Q}_2 \times \ell^\infty(\mathbb{N}, \mathbb{Q}_2)$ over $\mathbb{Q}_2$ with weighted norm $\|(a, u)\| = \max(\frac{3}{2}|a|_2, \|u\|_\infty)$, translation by $(-1, 0)$ identifies $S_X(\frac{3}{2}) = \mathbb{Z}_2^\times \times B_{\ell^\infty}[0, 1]$ isometrically with the closed unit ball $B_X[0, 1]$, and shifting the countably/uncountably infinite open-ball decomposition of $B_X[0, 1]$ mod ${\sim_1}$ onto $S_X(1)/{\sim_1}$ yields a surjective isometry $\tau : S_X(\frac{3}{2}) \to S_X(1)$ with $r' = 1 \neq \frac{3}{2} = r$ that admits no global isometric extension $X \to X$.
- **Compiling counterexample**: `Papers.arxiv_2108_00812.tingley_unequal_radius_counterexample` on `Papers.arxiv_2108_00812.TingleyCounterexampleSpace` in [`TingleyCounterexamples.lean`](Papers/arxiv_2108_00812/TingleyCounterexamples.lean).
- **Amended statements**: In [`TingleyAndIsotropy.lean`](Papers/arxiv_2108_00812/TingleyAndIsotropy.lean):
  - `Papers.arxiv_2108_00812.tingley_extension_of_eq_radius`: for equal radii $r' = r > 0$ (including unit spheres $r = r' = 1$), every surjective isometry $\tau : S_X(r) \to S_Y(r)$ with $S_X(r) \neq \emptyset$ over a nontrivially valued ultrametric field extends to a centred surjective isometry $\widetilde{\tau} : X \to Y$.
  - `Papers.arxiv_2108_00812.tingley_extends_iff_eq_radius`: $\tau : S_X(r) \to S_Y(r')$ extends to a surjective isometry $X \to Y$ if and only if $r' = r$.
  - `Papers.arxiv_2108_00812.tingley_of_diam_eq`, `Papers.arxiv_2108_00812.tingley_of_exists_unit_sub_norm_one`, `Papers.arxiv_2108_00812.tingley_of_norm_two_eq_one`, `Papers.arxiv_2108_00812.tingley_of_denselyNormedField`, and `Papers.arxiv_2108_00812.tingley_of_nontrivial_quotient`: both $r' = r$ and centred global extendability hold automatically whenever $\mathrm{diam}\,S_X(r) = r$ and $\mathrm{diam}\,S_Y(r') = r'$ (in particular whenever $|2| = 1$, $\mathbb{K}$ is densely normed, or both open-ball sphere quotients $S_X(r)/{\sim_r}$ and $S_Y(r')/{\sim_{r'}}$ have at least two elements).

---

### 2. Linear Boundary Cases of Sphere-Localized Inversion and Translation (Section 3.3, Example 3.6)

- **Source location**: `arXiv:2108.00812v1`, `NAIsometries.tex`, Section 3.3, Example 3.6 (line 492).
- **Note**: Given $x_0 \in X$ and $r > \|x_0\|$ with $S_X(r) \neq \emptyset$, Example 3.6 defines the centred autoisometries $f(x) = -x$ on $S_X(r)$ (and $x$ outside $S_X(r)$) and $\widetilde{f}(x) = x + x_0$ on $S_X(r)$ (and $x$ outside $S_X(r)$), and remarks in line 492: *"Observe that, whenever they are distinct from the identity, $f$ and $\widetilde{f}$ are non-linear maps."*
  On two of the small finite-field spaces subsequently classified in Corollary 3.8, these maps are distinct from the identity while remaining $\mathbb{K}$-linear:
  1. On $X = \mathbb{Z}/3\mathbb{Z}$ equipped with the trivial valuation at $r = 1 > 0 = \|0\|$, every nonzero vector lies in $S_X(1)$, so $f(x) = -x$ on all of $X$, which is $\mathbb{Z}/3\mathbb{Z}$-linear and distinct from the identity.
  2. On $X = (\mathbb{Z}/2\mathbb{Z})^2$ over trivially valued $\mathbb{Z}/2\mathbb{Z}$ with the two-valued ultrametric norm $\|(a, b)\| = \max\{|a|, 2|b|\}$ (introduced in Remark 3.5), taking $x_0 = (1, 0)$ and $r = 2 > 1 = \|x_0\|$ gives $S_X(2) = \{(0, 1), (1, 1)\}$ and $\widetilde{f}(a, b) = (a + b, b)$, an invertible $\mathbb{Z}/2\mathbb{Z}$-linear shear distinct from the identity.
- **Compiling counterexamples**: `Papers.arxiv_2108_00812.zmodThree_sphereNegIsometry_counterexample` and `Papers.arxiv_2108_00812.f2WeightedSq_sphereTransIsometry_counterexample` in [`MazurUlam.lean`](Papers/arxiv_2108_00812/MazurUlam.lean).
- **Amended statements**: In [`MazurUlam.lean`](Papers/arxiv_2108_00812/MazurUlam.lean):
  - `Papers.arxiv_2108_00812.sphereNegIsometry_isLinearMap_iff` and `Papers.arxiv_2108_00812.sphereNegIsometry_not_isLinearMap`: $f$ is $\mathbb{K}$-linear if and only if either $f = \mathrm{id}_X$ or $X \setminus \{0\} \subseteq S_X(r)$.
  - `Papers.arxiv_2108_00812.sphereTransIsometry_not_isLinearMap_of_two_ne_zero` and `Papers.arxiv_2108_00812.sphereTransIsometry_not_isLinearMap_of_nontriviallyNormed`: for any $x_0 \neq 0$ and nonempty $S_X(r)$ ($r > \|x_0\|$), $\widetilde{f}$ is non-linear whenever $2 \neq 0$ in $\mathbb{K}$ or $\mathbb{K}$ is nontrivially valued.

## Source & Attribution

- **Title**: *Isometries of ultrametric normed spaces*
- **Author(s)**: Javier Cabello Sánchez, José Navarro Garmendia
- **Copyright**: Copyright © 2021 Javier Cabello Sánchez, José Navarro Garmendia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00812 (`arXiv:2108.00812`, formalized from `arXiv:2108.00812v1`); arXiv math.MG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and remarks of `arXiv:2108.00812v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no axiomatized external theorems and no conditional open-conjecture assumptions.

Ultrametric fields and ultrametric normed spaces are represented directly on Mathlib's `NormedField`, `NontriviallyNormedField`, `NormedAddCommGroup`, `NormedSpace`, `IsUltrametricDist`, `IsometryEquiv` (`≃ᵢ`), `Metric.eball`, `Metric.ball`, `Metric.closedBall`, and `Metric.sphere`, with concrete instantiations on $\mathbb{Q}_3^2$, $\mathbb{Q}_2 \times \ell^\infty(\mathbb{N}, \mathbb{Q}_2)$, $\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}$, $(\mathbb{Z}/2\mathbb{Z})^2$, and $\mathbb{F}_4$.

Two boundary statement discrepancies in Section 3.2 (Proposition 3.4) and Section 3.3 (Example 3.6) are documented in `## Formalization Notes` alongside compiling counterexamples and sharp repaired characterizations.

## Section-to-Module Mapping

| Paper section | Module | Main formalized results |
|:--- |:--- |:--- |
| §1.1 Preliminaries & §2 Fractality of isometries | [`Fractality.lean`](Papers/arxiv_2108_00812/Fractality.lean) | Ultrametric field/space characterizations (`isUltrametricDist_normedField_iff`, `ultrametricNormedSpace_axioms`, `trivialUltrametricNormedField`), subset isometries (`isometryEquivOfBijectiveNormSub`), ultrametric isosceles lemma (`norm_sub_eq_of_norm_sub_lt`), radial sphere gluing (`glueSphereIsometries`, `glueGlobalSphereIsometries`), open-ball sphere quotient and disjoint decomposition (`SphereBallQuotient`, `quotientBall`, `iUnion_quotientBall_eq_sphere`, `glueQuotientBallIsometries`), and the three-part fractal structure theorem (`fractal_ball_isometry_iff`, `existsUnique_centered_isometry_eball`, `fractal_centered_ball_isometry_iff`, `fractal_sphere_isometry_iff`). |
| §2 Example 2.4 ($\mathbb{Q}_3^2$) | [`PadicExample.lean`](Papers/arxiv_2108_00812/PadicExample.lean) | $3$-adic norm spectrum on $\mathbb{Q}_3^2$ (`padicThreeSq_norm_mem`), identity $B_X(x, 1) = B_X[x, 1/3]$ (`padicThreeSq_ball_one_eq_closedBall`), unit-sphere partition into $k = 8$ closed balls (`padicThreeSq_unitSphere_eq_iUnion_closedBall`, `padicThreeSq_card_sphereBallQuotient`), and group isomorphisms $\mathrm{Iso}_0(\mathbb{Q}_3^2) \cong \mathrm{Iso}_0(B_X[0, 1]) \cong \mathrm{Iso}_0(B_X[0, 1/3])$ (`padicThreeSq_centeredIsoMulEquivClosedUnitBall`, `padicThreeSq_centeredIsoMulEquivClosedThirdBall`). |
| §3.1 Isotropy & §3.2 Tingley's Problem | [`TingleyAndIsotropy.lean`](Papers/arxiv_2108_00812/TingleyAndIsotropy.lean) | Transitive action of centred autoisometries on spheres (`exists_sphere_isometryEquiv_apply_eq`, `exists_centered_isometryEquiv_apply_eq`), boundedness of $\mathbb{N}$ in ultrametric fields (`isUltrametricDist_iff_bddAbove_range_natCast`), equal-radius Tingley extension (`tingley_extension_of_eq_radius`), necessary-and-sufficient $r' = r$ criterion (`tingley_extends_iff_eq_radius`), and automatic $r' = r$ regimes (`tingley_of_diam_eq`, `tingley_of_norm_two_eq_one`, `tingley_of_denselyNormedField`, `tingley_of_nontrivial_quotient`). |
| §3.2 Counterexamples & Remark 3.5 | [`TingleyCounterexamples.lean`](Papers/arxiv_2108_00812/TingleyCounterexamples.lean) | Complete $2$-adic Banach counterexample $\mathbb{Q}_2 \times \ell^\infty(\mathbb{N}, \mathbb{Q}_2)$ with surjectively isometric spheres $S_X(\frac{3}{2}) \simeq_i S_X(1)$ admitting no global extension (`TingleyCounterexampleSpace`, `tingley_unequal_radius_counterexample`), and Remark 3.5's trivial-valuation examples on $(\mathbb{Z}/2\mathbb{Z})^2$ (`tingleyZModTwo_equal_radius_no_extension`, `tingleyZModTwo_unequal_radius_no_extension`). |
| §1 & §3.3 Non-existence of Mazur–Ulam theorems | [`MazurUlam.lean`](Papers/arxiv_2108_00812/MazurUlam.lean) | Sphere-localized inversion and translation autoisometries and their linearity criteria (`sphereNegIsometry`, `sphereTransIsometry`, `sphereNegIsometry_isLinearMap_iff`, `sphereTransIsometry_not_isLinearMap_of_two_ne_zero`, `sphereTransIsometry_not_isLinearMap_of_nontriviallyNormed`), finite-field 1D spaces (`finite_normedField_norm_eq_one`, `finrank_one_finite_field_trivial_norm`), and the full Mazur–Ulam classification (`mazur_ulam_classification`, `forall_centered_isometry_isLinearMap_iff`, `forall_isometry_isAffine_iff`). |
| Top-level umbrella | [`../arxiv-2108.00812.lean`](Papers/arxiv_2108_00812/) | Public re-export of all five modules under `Papers.arxiv_2108_00812`. |
