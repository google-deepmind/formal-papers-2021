# Formalization of `arXiv:2101.08654`: *Generic power series on subsets of the unit disk*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All numbered theorem, proposition, lemma, and corollary statements in
`main.tex` (`arXiv:2101.08654`, 2021-01-21) hold as stated under
the paper's standing assumptions. During formalization, the following proof-text discrepancies
were identified and repaired in the Lean proofs (with compiling counterexamples in
[`Papers/arxiv_2101_08654/Errata.lean`](Papers/arxiv_2101_08654/Errata.lean)):

1. **Exact modulus $|\tau|^M = \varepsilon_0$ in arbitrary neighborhoods of $\pm 1$
   (`main.tex`, Section 4, line 429, and Section 5, line 461)**:
   In the proofs of Theorem `thm:not_1_arguments` and Theorem `thm:all_arguments`, the source text
   writes: *"we can choose $\tau$ in any neighborhood of $-1$ (resp. $1$) so that
   $|\tau|^M = \varepsilon_0$ for some $M > 0$."* While this holds when $M > 0$ is allowed to be
   real, the remainder of each proof uses $\tau^{n + M}$, which requires $M \in \mathbb{N}$ (integer
   power shift of the series coefficients). For integer $M \ge 1$ and arbitrary open $U \subseteq D$
   with $\pm 1 \in \overline{U}$, an exact equality $|\tau|^M = \varepsilon_0$ need not hold for
   any $\tau \in U$: taking
   $$U = D \setminus \bigcup_{M = 1}^{\infty} \{z \in \mathbb{C} : |z|^M = \varepsilon_0\}$$
   (with $\varepsilon_0 = 1/2$), the set $U$ is open in $D$ and satisfies both $-1 \in \overline{U}$
   and $1 \in \overline{U}$, yet $|\tau|^M \neq 1/2$ for all $\tau \in U$ and all $M \ge 1$ (proved
   in `errata_exact_modulus_counterexample`).
   - **Resolution in formalization**: Just as Section 3 (`main.tex` line 343) uses the dyadic
     annulus $\varepsilon/5 < |\tau|^M < \varepsilon/3$, the Lean proofs choose $M \in \mathbb{N}$
     with $\varepsilon_0 / 2 < \|\tau\|^M \le \varepsilon_0$ (`TheoremNotOne.lean` and
     `TheoremAllArgs.lean`), which suffices for the scaling estimate and holds for every open
     $U \subseteq D$ accumulating at $\pm 1$.

2. **Notation slip $D_r \subseteq V$ for $D_r \subseteq P$ (`main.tex`, Section 5, line 454)**:
   In the proof of Theorem `thm:all_arguments`, line 454 writes *"Due to the choice of $V$,
   $0 \in \mathrm{int}(P)$, that is $D_r \subseteq V$ for small enough $r$"*, where $V$ is a finite
   set of at most $4$ points and $P = \mathrm{conv}(V)$. An open disk $D_r$ ($r > 0$) cannot be
   contained in a finite set $V$ (`errata_disk_not_subset_finite`). The intended containment is
   $D_r \subseteq P$.

3. **Minkowski sum identity $\sum_{i=1}^m P = V + \sum_{i=1}^{m-1} P$ (`main.tex`, Section 5,
   line 456)**:
   Line 456 claims by induction that $\sum_{i=1}^m V$ is a $\delta$-net of $\sum_{i=1}^m P$,
   *"capitalizing on the simple observation that $\sum_{i=1}^m P = V + \sum_{i=1}^{m-1} P$"*. For
   $m = 2$, $V = \{1, i, -1 - i\}$, and $P = \mathrm{conv}(V)$, we have $0 \in P + P$, whereas
   $0 \notin V + P$ (`errata_minkowski_sum_counterexample`).
   - **Resolution in formalization**: The finite approximation in `TheoremAllArgs.lean`
     (`exists_finset_sum_approx_of_zero_mem_interior`) directly approximates any element of $m P$
     by rounding the real barycentric coordinates of $z / m \in P = \mathrm{conv}(V)$ to integers
     summing to $m$, incurring error at most $2 |V| \max_{v \in V} |v|$ independent of $m$, which
     proves the $\delta$-net claim cleanly.

## Source & Attribution

- **Title**: *Generic power series on subsets of the unit disk*
- **Author(s)**: Balázs Maga, Péter Maga
- **Copyright**: Copyright © 2021 Balázs Maga, Péter Maga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08654 (`arXiv:2101.08654v3`); arXiv math.CV (2021-01-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2101.08654` in Lean 4
(`v4.36.0`, `module` system) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - **Setup & Baire Category Foundations** (Section 1): open unit disk `unitDisk` / `unitDiskOpen`, unit circle `unitCircle`, Alexandrov's theorem specialization `baireSpace_pi_of_isGδ` for $G_\delta$ coefficient sets $\Lambda \subseteq \mathbb{C}$, formal series `coeffSeries` and holomorphic evaluation `powerSeriesEval`, open mapping openness for dense images (`isOpen_image_of_dense`), finite sums $\{0, 1\}_N[\zeta]$ (`zeroOneFinSums`), $\varepsilon$-nets (`IsEpsNet`), real lines (`IsRealLine`), closed real half-planes (`IsClosedRealHalfPlane`), and origin-centered closed half-planes (`originHalfPlane`).
  - **Background Propositions & Joint Non-Vacuity** (Section 1): Kahane's theorem `prop_Kah` on the Fréchet/Baire space `TauCeti.holomorphicFunctions unitDiskOpen` (using Runge polynomial approximation and filled hulls), Breuer–Simon's natural-boundary proposition `prop_BS` (`HasConvergenceRadius 1` and `PowerSeries.HasNaturalBoundary`), and the explicit non-vacuity witness `nonVacuity_triangle_coeffSet` for $\Lambda = \{0, 1, i, -1 - i\}$.
  - **Coefficient Transformations, Minkowski Sums, and Circle Density** (Section 2): scaling and translation homeomorphisms (`coeffMulHomeomorph`, `coeffAddHomeomorph`), preservation of density and residuality (`translate_mult`, `translate_add_shrink`, `translate_add_evade`, `translate_mul_evade`, `genericity_effect_mul`, `genericity_effect_add`), the alternating `{0, 1}` counterexample `remark_ref_comment`, Minkowski sum density `dense_set_sum`, irrational and non-exceptional rational density `circle_group_ae_Z_density`, and the uniform $1$-net result `circle_group_Z_approx_density_comp` for $\zeta \in S \setminus \{1, -1\}$.
  - **Convex Surround & Norm-Reduction Geometry** (Section 2): affine/half-plane characterizations, `exists_get_around_convexHull`, `exists_get_around_angles`, `exists_reduce_absolute_value`, and bounded lacunary series `exists_small_absolute_value`.
  - **Main Dichotomy Theorems** (Sections 3–5): generic density and openness when $\overline{U}$ has a non-real point on $S$ (`thm_not_neg1_1_arguments`) and universal boundary accumulation (`corollary_universal_boundary`); the real-line characterization at $-1 \in \overline{U}$ (`thm_not_1_arguments`, `thm_not_1_arguments_iff`); and the origin-half-plane characterization at $1 \in \overline{U}$ (`thm_all_arguments`).
  - **Proof-text discrepancy counterexamples**: all numbered statements hold as stated, while three proof-text slips (`main.tex` lines 429, 454, 456, 461) are documented in `## Formalization Notes`, verified by counterexamples in [`Errata.lean`](Papers/arxiv_2101_08654/Errata.lean), and bypassed cleanly in `TheoremNotOne.lean` and `TheoremAllArgs.lean`.
- **Concluding open questions** (Section 6): Discussion of whether $f(U) = \mathbb{C}$ generically or whether quantifiers over open sets can be interchanged is informal commentary on open problems and is outside the theorem statements of the paper.

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1 (lines 66–123) | Unit disk/circle, `powerSeriesEval`, `baireSpace_pi_of_isGδ`, `IsRealLine`, `IsClosedRealHalfPlane`, `originHalfPlane`, `zeroOneFinSums`, `IsEpsNet`, `eChar` | [`Defs.lean`](Papers/arxiv_2101_08654/Defs.lean) |
| §1 (``, standing assumptions) | `BaireSpace` on `H(D)`, Kahane's density theorem `prop_Kah`, joint non-vacuity witness | [`Kahane.lean`](Papers/arxiv_2101_08654/Kahane.lean) |
| §2 (``, ``–``) | Real-line/half-plane characterizations, evasion under shifts/scalings, angular surround, norm reduction, bounded lacunary series | [`HalfPlaneGeometry.lean`](Papers/arxiv_2101_08654/HalfPlaneGeometry.lean) |
| §2 (``, ``, ``, ``, ``) | Coefficient transforms, shrinking-domain shift lemma, `{0, 1}` alternating counterexample, Minkowski sum density, density / $1$-net for $\{0, 1\}_N[\zeta]$ | [`Preliminary.lean`](Papers/arxiv_2101_08654/Preliminary.lean) |
| §1 (``), §3 (``, `corollary`) | Generic density/openness for non-real accumulation points on $S$, universal boundary cluster corollary, Breuer–Simon natural boundary `prop_BS` | [`TheoremNotOneNegOne.lean`](Papers/arxiv_2101_08654/TheoremNotOneNegOne.lean) |
| §1 & §4 (``) | Real-line evasion and non-real-line generic density/openness dichotomy at $-1 \in \overline{U}$ | [`TheoremNotOne.lean`](Papers/arxiv_2101_08654/TheoremNotOne.lean) |
| §1 & §5 (``) | Origin-half-plane evasion and generic density/openness dichotomy at $1 \in \overline{U}$ | [`TheoremAllArgs.lean`](Papers/arxiv_2101_08654/TheoremAllArgs.lean) |
| §§4–5 proof-text notes (`## Formalization Notes`) | Counterexamples for exact $\|\tau\|^M = \varepsilon_0$, $D_r \subseteq V$, and $P + P = V + P$ | [`Errata.lean`](Papers/arxiv_2101_08654/Errata.lean) |
| Umbrella re-export | Re-exports all eight modules under `Papers.arxiv_2101_08654` | [`Papers/arxiv_2101_08654.lean`](Papers/arxiv_2101_08654/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_08654'
lake exe axioms --module 'Papers.arxiv_2101_08654'
```
