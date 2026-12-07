# Formalization of `arXiv:2101.10770v1` — *New fixed-circle results related to $F_{c}$-contractive and $F_{c}$-expanding mappings on metric spaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nabil Mlaiki, Nihal Özgür, and Nihal Taş, *New
fixed-circle results related to $F_{c}$-contractive and $F_{c}$-expanding mappings on metric
spaces* (`Fixed_disc_first.tex`, `arXiv:2101.10770v1`). Every
sound definition, proposition, theorem, corollary, example, and open question in the paper is
formalized with `0` `sorry`s in `namespace Papers.arxiv_2101_10770`, while Theorem 2.10
is proved false as literally stated (`Papers.arxiv_2101_10770.not_thm23`,
`Papers.arxiv_2101_10770.thm23_counterexample`) and accompanied by sharp repaired uniqueness
theorems (`Papers.arxiv_2101_10770.sphere_subset_of_isFixedCircle_of_dist_lt_max`,
`Papers.arxiv_2101_10770.sphere_eq_of_isFixedCircle_of_subset`,
`Papers.arxiv_2101_10770.sphere_eq_of_subsingleton_of_nonempty`); see `## Formalization Notes`
below.

- **Umbrella Target**: `Papers.arxiv_2101_10770` ([`Papers/arxiv_2101_10770.lean`](Papers/arxiv_2101_10770/), all declarations strictly inside `namespace Papers.arxiv_2101_10770`).

## Source & Attribution

- **Title**: *New fixed-circle results related to $F_{c}$-contractive and $F_{c}$-expanding mappings on metric spaces*
- **Author(s)**: Nabil Mlaiki, Nihal Özgür, and Nihal Taş (listed in arXiv metadata as Nabil Mlaiki, Nihal Ozgur, Nihal Tas)
- **Source**: [https://arxiv.org/abs/2101.10770](https://arxiv.org/abs/2101.10770) ([`arXiv:2101.10770v1`](https://arxiv.org/abs/2101.10770v1), 2021-01-26)
- **Copyright**: Copyright © 2021 Nabil Mlaiki, Nihal Özgür, and Nihal Taş (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2101_10770.lean` and `Papers/arxiv_2101_10770/**/*.lean`) and accompanying `README.md` file are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, theorems, examples, and open questions were translated into Lean 4 declarations with machine-checked proofs (with the Theorem 2.10 refutation and sharp repairs documented in `## Formalization Notes` below). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Formalization Notes

- **Theorem 2.10** (`Fixed_disc_first.tex:658–678`, `arXiv:2101.10770v1`):
  In the source proof (lines 669–678), the separation inequality (2.4),
  $d(fu, fv) < \max\{d(v, fu), d(v, fv)\}$ (which is assumed only for $u \in C_{u_0, \rho}$ and
  $v \in X \setminus C_{u_0, \rho}$), is applied to $v \in C_{u_1, \mu}$ for another fixed circle
  $C_{u_1, \mu}$ without checking that $v \notin C_{u_0, \rho}$. Consequently, the argument only
  rules out points $v \in C_{u_1, \mu} \setminus C_{u_0, \rho}$ (assuming $C_{u_0, \rho} \neq
  \emptyset$), yielding the inclusion $C_{u_1, \mu} \subseteq C_{u_0, \rho}$. When
  $C_{u_0, \rho}$ and $C_{u_1, \mu}$ are both nonempty spheres of strictly positive radius
  containing multiple points, $C_{u_1, \mu}$ can be a proper subset of $C_{u_0, \rho}$ (and when
  $C_{u_0, \rho} = \emptyset$, the separation inequality holds vacuously).
  - **Disproof & non-vacuity witness:** In `Papers/arxiv_2101_10770/UniquenessAndIdentity.lean`
    (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`),
    `Papers.arxiv_2101_10770.not_thm23` disproves the literal statement of Theorem 2.10 under all
    standing and local hypotheses, `Papers.arxiv_2101_10770.thm23_hyps_nonempty` certifies
    standing-hypothesis non-vacuity, and `Papers.arxiv_2101_10770.thm23_counterexample`
    constructs the five-point Euclidean subspace $X = \{u_0, a, b_1, b_2, w\} \subset \mathbb{R}^3$
    (`Papers.arxiv_2101_10770.Thm23CounterexampleSpace`) with $u_0 = (0, 0, 0)$, $a = (3, 1, 1)$,
    $b_1 = (3, 1, -1)$, $b_2 = (3, -1, 1)$, $w = (10, 0, 0)$, and self-map `thm23CounterexampleMap`
    fixing $a, b_1, b_2$ and swapping $u_0 \leftrightarrow w$: $C_{u_0, \sqrt{11}} = \{a, b_1, b_2\}$
    is a nonempty positive-radius fixed circle satisfying the separation inequality on
    $X \setminus C_{u_0, \sqrt{11}} = \{u_0, w\}$ (since $d(fu, fv) \in \{\sqrt{11}, \sqrt{51}\} <
    10 = d(v, fv)$), while $C_{a, 2} = \{b_1, b_2\}$ is a distinct nonempty positive-radius fixed
    circle.
  - **Sharp repaired results (under `(Metric.sphere u₀ ρ).Nonempty`):**
    `Papers.arxiv_2101_10770.fixedPt_mem_sphere_of_dist_lt_max` (every fixed point lies in
    $C_{u_0, \rho}$), `Papers.arxiv_2101_10770.sphere_subset_of_isFixedCircle_of_dist_lt_max`
    ($C_{u_1, \mu} \subseteq C_{u_0, \rho}$), `Papers.arxiv_2101_10770.sphere_eq_of_isFixedCircle_of_subset`
    (equality under $C_{u_0, \rho} \subseteq C_{u_1, \mu}$), and
    `Papers.arxiv_2101_10770.sphere_eq_of_subsingleton_of_nonempty` (equality when
    $C_{u_0, \rho}$ is a singleton and $C_{u_1, \mu} \neq \emptyset$). All subsequent results in
    the paper (Example 2.11 and Example 2.12) are independent of Theorem 2.10 and are formalized
    unconditionally (zero dependent theorems or corollaries are affected).
- **Minor typographical slips in `Fixed_disc_first.tex` handled quietly:**
  - Example 2.8 (`Fixed_disc_first.tex:599`): `$u \in \{-1, 1\}$` stands for `$x \in \{-1, 1\}$`.
  - Theorem 2.15 (`Fixed_disc_first.tex:784`): `$u \in Y$` stands for `$u \in X$`.
  - Example 3.6 (`Fixed_disc_first.tex:930`): `$\mathbb{C}_{8}$` and `$u \in Y$` stand for `$f_8$`
    and `$u \in X$`.
  - Section 5, Question 5.4 (`Fixed_disc_first.tex:1256`): `"point circle"` stands
    for `"fixed circle"`.

## Shared Foundations Reused

- `PaperLib.Topology.FixedPoint.Wardowski`: Wardowski's auxiliary family $\mathcal{F}$
  (`IsWardowskiFunction`, Definition 3.1) and the canonical model functions
  `wardowskiF1`–`wardowskiF4` ($x \mapsto \ln x$, $\ln x + x$, $-1 / \sqrt{x}$, $\ln(x^2 + x)$).
- `PaperLib.Topology.FixedPoint.FixedCircle`: fixed circles (`Function.IsFixedCircle`), fixed
  discs (`Function.IsFixedDisc`), minimal non-fixed displacement radius (`fixedCircleRadius`),
  single-valued $F_c$-contractions (`IsFCircleContractionAt`, `IsFCircleContraction`, Definition
  3.2), center fixation (`apply_center`, Proposition 3.3), and the
  fixed-disc and fixed-circle theorems (`isFixedDisc_fixedCircleRadius`,
  `isFixedCircle_fixedCircleRadius`, `isFixedCircle_of_lt`, Theorem 3.4 and Remark 3.5(1)).

## Module Structure

All paper declarations below live in `namespace Papers.arxiv_2101_10770`:

| Module | Source Section (`Fixed_disc_first.tex`) | Key Lean Declarations (`Papers.arxiv_2101_10770.*`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2101_10770/Defs.lean) | Shared carriers & definitions | `AbsAddComplex`, `absAddComplex_norm_eq`, `absAddComplex_dist_eq`, `phiRadius`, `thetaRadius`, `Example27Space`, `IsFCircleExpandingAt`, `IsFCircleExpanding`, `msMin`, `msMax`, `IsMsMetric`, `msSphere`, `IsMsFixedCircle`, `MsLinearContractiveQuestion`, `MsFExpandingQuestion` |
| [`Preliminaries.lean`](Papers/arxiv_2101_10770/Preliminaries.lean) | Section 1 (lines 91–269) | `introMapF1`, `isFixedCircle_introMapF1`, `introMapF1_ne_id`, `isFixedCircle_of_dist_le_sub` (Theorem 1.1), `isFixedCircle_of_dist_le_add_sub` (Theorem 1.2), `isFixedCircle_of_dist_le_sub_of_mul` (Theorem 1.3), `isFixedCircle_of_phiRadius` (Theorem 1.4) |
| [`ContractiveCircles.lean`](Papers/arxiv_2101_10770/ContractiveCircles.lean) | Section 2 Part 1 (lines 270–650) | `le_thetaRadius`, `isFixedCircle_of_thetaRadius_le` (Theorem 2.1), `neg_mul_dist_le_sub_of_thetaRadius_le` (Remark 2.2), `exampleF1`–`exampleF3` (Examples 2.3–2.5), `isFixedCircle_of_two_mul_sub_le_thetaRadius` (Theorem 2.6), `dist_le_add_sub_two_mul_of_two_mul_sub_le_thetaRadius` (Remark 2.7), `exampleF4`–`exampleF5` (Examples 2.8–2.9) |
| [`UniquenessAndIdentity.lean`](Papers/arxiv_2101_10770/UniquenessAndIdentity.lean) | Section 2 Part 2 (lines 652–795) | `Thm23CounterexampleSpace`, `thm23CounterexampleMap`, `thm23_counterexample`, `thm23_hyps_nonempty`, `not_thm23` (Theorem 2.10 disproof), `fixedPt_mem_sphere_of_dist_lt_max`, `sphere_subset_of_isFixedCircle_of_dist_lt_max`, `sphere_eq_of_isFixedCircle_of_subset`, `sphere_eq_of_subsingleton_of_nonempty` (Theorem 2.10 repairs), `exampleF6` (Example 2.11), `exampleF7` (Example 2.12), `contractionMax_iff_eq_id`, `isFixedCircle_and_exists_contractionMax_iff_eq_id` (Theorem 2.13), `isFixedCircle_and_ne_id_of_thm21_not_cond24`, `isFixedCircle_and_ne_id_of_thm22_not_cond24` (Corollary 2.14), `contractionSub_iff_eq_id`, `isFixedCircle_and_exists_contractionSub_iff_eq_id` (Theorem 2.15), `contractionMax_iff_contractionSub`, `contractionMax_iff_contractionSub_of_isFixedCircle` (Theorem 2.16) |
| [`FcContractive.lean`](Papers/arxiv_2101_10770/FcContractive.lean) | Section 3 Part 1 (lines 796–992) | `IsWardowskiFunction`, `wardowskiF1`–`wardowskiF4` (Definition 3.1), `IsFCircleContractionAt`, `IsFCircleContraction` (Definition 3.2), `apply_center_of_isFCircleContraction` (Proposition 3.3), `isFixedCircle_of_isFCircleContraction` (Theorem 3.4), `isFixedDisc_of_isFCircleContraction` (Remark 3.5(1)), `Example31Space`, `exampleF8` (Example 3.6), `exampleF9`, `not_isFCircleContraction_exampleF9` (Example 3.7), `exampleF10`, `infinite_fixedCircles_exampleF10` (Example 3.8) |
| [`FcExpanding.lean`](Papers/arxiv_2101_10770/FcExpanding.lean) | Section 3 Part 2 (lines 994–1093) | `IsFCircleExpandingAt.isFCircleContractionAt_rightInverse`, `IsFCircleExpanding.isFixedCircle_of_surjective`, `IsFCircleExpanding.isFixedCircle_exists_and_forall_lt_of_surjective` (Theorem 3.10), `Example34Space`, `exampleF11`, `isFixedCircle_exampleF11` (Example 3.11), `Example35Space`, `exampleF12`, `not_isFixedCircle_exampleF12` (Remark 3.12) |
| [`ApplicationsAndMsMetric.lean`](Papers/arxiv_2101_10770/ApplicationsAndMsMetric.lean) | Sections 4–5 (lines 1094–1268) | `leakyRelu`, `leakyRelu_satisfies_thm21`, `isFixedCircle_leakyRelu`, `isFixedDisc_leakyRelu`, `isFixedCircle_relu`, `exampleF13`, `exampleF14`, `commonFixedCircle_exampleF13_exampleF14`, `realTripleSum`, `isMsMetric_realTripleSum`, `nonnegMax`, `isMsMetric_nonnegMax`, `not_isMsMetric_const_zero`, `not_msLinearContractiveQuestion`, `expCounterDist`, `expCounterMsMetric`, `isMsMetric_expCounterMsMetric`, `not_msFExpandingQuestion` |

## Highlights & Non-Vacuity Notes

- **Theorem 2.10 Disproof, Non-Vacuity, and Sharp Repairs**: A five-point Euclidean subspace of
  $\mathbb{R}^3$ (`Papers.arxiv_2101_10770.Thm23CounterexampleSpace`) demonstrates that all
  hypotheses of Theorem 2.10 hold (`Papers.arxiv_2101_10770.thm23_hyps_nonempty`) while both
  $C_{u_0, \sqrt{11}}$ (3 points) and the proper subsphere $C_{a, 2}$ (2 points) are nonempty
  fixed circles of positive radius (`Papers.arxiv_2101_10770.thm23_counterexample`,
  `Papers.arxiv_2101_10770.not_thm23`). The sharp repaired statements establish
  $C_{u_1, \mu} \subseteq C_{u_0, \rho}$ when $C_{u_0, \rho}$ is nonempty, and set equality
  under inclusion maximality or singleton spheres.
- **Explicit Domain & Non-Degeneracy Guards**:
  - In `Papers.arxiv_2101_10770.IsFCircleExpandingAt` (and `IsFCircleContractionAt`), the guard
    `0 < dist u₀ (f u)` keeps $F$ on its domain $(0, \infty)$, and passes to `0 < dist u₀ u` on
    every right inverse `g` in Theorem 3.10.
  - In Example 3.7 (`Papers.arxiv_2101_10770.not_isFCircleContraction_exampleF9`), the explicit
    outer-point hypothesis `∃ u : X, μ < dist u u₀` rules out the degenerate regime where
    `exampleF9 u₀ μ` reduces to `id` (`isFCircleContraction_exampleF9_of_forall_le`).
- **Resolution of Both Open $M_s$-Metric Questions**:
  - `Papers.arxiv_2101_10770.not_msLinearContractiveQuestion` refutes the linear contractive
    $M_s$-metric fixed-circle question (Question 5.4, `k = 2 > 1`) via $x \mapsto x + 1$ on
    $\mathbb{R}$ under `realTripleSum`.
  - `Papers.arxiv_2101_10770.not_msFExpandingQuestion` refutes the $F$-expanding $M_s$-metric
    fixed-circle question (Question 5.5) via $u \mapsto u + 1$ on $\mathbb{Z}$ under the
    asymmetric $M_s$-metric `expCounterMsMetric` with $F = \ln$, $t = \ln(3/2) > 0$, and $u_0 = 0$.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2101_10770
```
