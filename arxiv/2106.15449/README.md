# Formalization of *An approach to metric space valued Sobolev maps via weak* derivatives* (`arXiv:2106.15449`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All formalizable definitions, lemmas, propositions, and theorems in Paul Creutz and Nikita Evseev,
*"An approach to metric space valued Sobolev maps via weak* derivatives"* (`arXiv:2106.15449`,
`arXiv:2106.15449v1`, DOI `10.1515/agms-2023-0107`) are formalized and proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two local adjustments to the
source text are documented below:

### 1. Sign of the Weak-$*$ Derivative in Example 2.6 (Section 2.3)

- **Source location**: Example 2.6 in Section 2.3 (`main.tex`, lines 249–251 of
  `arXiv:2106.15449v1`).
- **Source statement**: For the curve $\gamma \colon [0, 1] \to L^\infty([0, 1])$ given by
  $(\gamma(t))(s) = |t - s|$, the source states that $\gamma$ is weak-$*$ differentiable at every
  $t \in [0, 1]$ with weak-$*$ derivative
  $$\gamma'(t) = -\chi_{(0,t)} + \chi_{(t,1)}.$$
- **Note**: For $s < t$, $|t - s| = t - s$ has derivative $+1$ with respect to
  $t$, whereas for $s > t$, $|t - s| = s - t$ has derivative $-1$ with respect to $t$. Hence the
  weak-$*$ derivative of $\gamma$ in $(L^1([0, 1]))^* \cong L^\infty([0, 1])$ is
  $$\gamma'(t) = +\chi_{(0,t)} - \chi_{(t,1)},$$
  which has the opposite sign from $-\chi_{(0,t)} + \chi_{(t,1)}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2106_15449.not_hasWeakStarDerivAt_absCurve_wrongSign` in
    `Papers/arxiv_2106_15449/LInftyCounterexample.lean` proves that for every $t \in (0, 1)$,
    `absCurve` ($\gamma(t)(s) = |t - s|$) does **not** admit `absCurveWrongDeriv t`
    ($-\chi_{(0,t)} + \chi_{(t,1)}$) as its weak-$*$ derivative at $t$ in $(L^1([0, 1]))^*$.
  - `Papers.arxiv_2106_15449.example_absCurve_LInfty_not_essentiallySeparablyValued` in
    `Papers/arxiv_2106_15449/LInftyCounterexample.lean` proves the amended statement for
    `absCurveDeriv t` ($+\chi_{(0,t)} - \chi_{(t,1)}$): `absCurve` is an isometry (hence
    absolutely continuous) on $[0, 1]$, is weak-$*$ differentiable at every $t \in [0, 1]$ with
    weak-$*$ derivative `absCurveDeriv t`, satisfies
    $\|\gamma'(s) - \gamma'(t)\| = 2$ for all $s \neq t$ in $[0, 1]$, and therefore $\gamma'$ is
    not essentially separably valued on $[0, 1]$.

### 2. Nontriviality Guard in Lemma 3.3 (Section 3.1)

- **Source location**: Definition 3.2 (condition (B*), lines 331–344) and Lemma 3.3 (lines
  347–354) of `main.tex` (`arXiv:2106.15449v1`).
- **Source statement**: Lemma 3.3 is stated for an arbitrary Banach space $V$, asserting that for
  any weak-$*$ upper gradient $g$ of $f \in R^{1,p}_*(\Omega; V^*)$, the metric-slope bound
  $\lim_{h \to 0} \|\tilde{f}^j(x + h e_j) - \tilde{f}^j(x)\| / |h| \le g(x)$ holds for a.e.
  $x \in \Omega$.
- **Note**: Definition 3.2 (condition (B*)) requires $|\nabla \langle v, f(x) \rangle| \le \|v\| \cdot g(x)$
  for every $v \in V$ without explicitly requiring $g \ge 0$. When $V = \{0\}$, $\|v\| = 0$ for
  all $v \in V$, so any negative function $g \in L^p(\Omega)$ (such as $g \equiv -1$ on a bounded
  domain $\Omega$) vacuously satisfies condition (B*), whereas the metric-slope left-hand side of
  Lemma 3.3 is always non-negative.
- **Formalization**: `Papers.arxiv_2106_15449.exists_aclAlong_rep_of_memReshetnyakWeakStarSobolev`
  in `Papers/arxiv_2106_15449/ReshetnyakSobolev.lean` includes the hypothesis `[Nontrivial V]`,
  under which `IsWeakStarUpperGradient.ae_nonneg` ensures $g \ge 0$ a.e. on $\Omega$. Downstream
  results Proposition 3.4 (`reshetnyakWeakStarSobolev_eq_and_seminorm_bounds`), Proposition 3.5
  (`weakStarSobolev_eq_reshetnyakWeakStarSobolev_and_seminorm_bounds`), and Theorem 3.6
  (`weakStarSobolev_eq_reshetnyakSobolev_and_seminorm_bounds`) handle the $V = \{0\}$ case
  explicitly via `subsingleton_or_nontrivial` without requiring `[Nontrivial V]`.

## Source & Attribution

- **Title**: *An approach to metric space valued Sobolev maps via weak* derivatives*
- **Author(s)**: Paul Creutz, Nikita Evseev
- **Copyright**: Copyright © 2021 Paul Creutz, Nikita Evseev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15449v1 (`arXiv:2106.15449`, `arXiv:2106.15449v1`); DOI: https://doi.org/10.1515/agms-2023-0107; De Gruyter Mathematics (Crelle / Forum Math. / Adv. Calc. Var.)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Creutz and Evseev's paper
*"An approach to metric space valued Sobolev maps via weak* derivatives"* (`arXiv:2106.15449`,
`arXiv:2106.15449v1`), proving every compiled definition, lemma, proposition, theorem, and example
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional
axioms.

All declarations live inside `namespace Papers.arxiv_2106_15449` and are built directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.Lp`, `StrongDual ℝ V`,
`lp (fun _ : ℕ ↦ ℝ) 1`, `ℓ^∞(ℕ, ℝ)`, `ℓ^∞(X, ℝ)`, `KuratowskiEmbedding.embeddingOfSubset`,
`MeasureTheory.gelfandIntegralOn`, `AbsolutelyContinuousOnInterval`, `TauCeti.metricDerivative`,
`TauCeti.HasWeakLineDerivOn`, `TauCeti.W1p`, and `TauCeti.orthogonalLineEquiv`).

## Module Structure

- [`Papers/arxiv-2106.15449.lean`](Papers/arxiv_2106_15449/) — Umbrella module re-exporting all 12 submodules.
- [`Measurability.lean`](Papers/arxiv_2106_15449/Measurability.lean) — Essential separable valuedness, weak-$*$ measurability, approximate continuity, Federer's measurability theorem, weak-$*$ Pettis measurability, and Gelfand integral existence and Bochner compatibility (Sections 2.1–2.2).
- [`WeakStarCurves.lean`](Papers/arxiv_2106_15449/WeakStarCurves.lean) — Pointwise weak-$*$ derivatives, a.e. weak-$*$ differentiability of absolutely continuous curves into duals of separable Banach spaces, Gelfand integration by parts, and metric-speed/arclength identification (Section 2.3).
- [`LInftyCounterexample.lean`](Papers/arxiv_2106_15449/LInftyCounterexample.lean) — Isometric curve $\gamma(t)(s) = |t - s|$ in $(L^1([0, 1]))^* \cong L^\infty([0, 1])$, refutation of the sign slip in the source example, and proof of the repaired non-separability statement (Section 2.3).
- [`ACL/CoordLines.lean`](Papers/arxiv_2106_15449/ACL/CoordLines.lean) — Standard coordinate-line parametrizations, `IsACLAlong` and `IsACL` predicates, and weak directional differentiability from ACL and a.e. line derivatives.
- [`ACL/Representative.lean`](Papers/arxiv_2106_15449/ACL/Representative.lean) — Coordinate-line ACL representatives of scalar Sobolev functions via compactly supported bump mollification.
- [`ACL/ConnectedConst.lean`](Papers/arxiv_2106_15449/ACL/ConnectedConst.lean) — Constancy a.e. on open connected Euclidean domains from constancy along a.e. coordinate line.
- [`SobolevDefs.lean`](Papers/arxiv_2106_15449/SobolevDefs.lean) — Bochner $L^p(\Omega; V)$ and $W^{1,p}(\Omega; V)$, weak-$*$ $L^p_*(\Omega; V^*)$ and $W^{1,p}_*(\Omega; V^*)$, and Reshetnyak–Sobolev $R^{1,p}(\Omega; V)$ and $R^{1,p}_*(\Omega; V^*)$ spaces and seminorms (Sections 1.2, 3.1, 3.2).
- [`ReshetnyakSobolev.lean`](Papers/arxiv_2106_15449/ReshetnyakSobolev.lean) — Coordinate-line ACL representatives for $R^{1,p}_*(\Omega; V^*)$ and quantitative equality $R^{1,p}_*(\Omega; V^*) = R^{1,p}(\Omega; V^*)$ (Section 3.1).
- [`WeakStarSobolev.lean`](Papers/arxiv_2106_15449/WeakStarSobolev.lean) — Quantitative equality $W^{1,p}_*(\Omega; Y^*) = R^{1,p}_*(\Omega; Y^*) = R^{1,p}(\Omega; Y^*)$ for separable Banach spaces $Y$ (Sections 1.2 and 3.2).
- [`KuratowskiCurves.lean`](Papers/arxiv_2106_15449/KuratowskiCurves.lean) — Isometric Kuratowski embeddings into $\ell^\infty(X)$ and $\ell^\infty(\mathbb{N}) \cong (\ell^1(\mathbb{N}))^*$, and non-separability of weak-$*$ derivatives along non-constant AC curves in $\kappa(X)$ (Sections 4.1–4.2).
- [`MetricSobolev.lean`](Papers/arxiv_2106_15449/MetricSobolev.lean) — Metric Reshetnyak–Sobolev space $R^{1,p}(\Omega; X)$, embedding-independence on bounded domains, dual-Banach characterization, equality $W^{1,p}_*(\Omega; X) = R^{1,p}(\Omega; X)$, and non-separable closed-subset extension (Sections 1.2 and 4.1).
- [`Triviality.lean`](Papers/arxiv_2106_15449/Triviality.lean) — Triviality theorem showing that $W^{1,p}(\Omega; X)$ defined via Bochner weak derivatives after Kuratowski embedding consists solely of a.e. constant maps on bounded connected domains, plus incompatibility with classical $W^{1,p}(\Omega; \mathbb{R})$ (Sections 1.2 and 4.2).
- `## Formalization Notes` — Statement discrepancy note and compiling Lean 4 counterexample for the Section 2.3 $L^\infty([0, 1])$ example.

## Source Correspondence

| Source Item (`main.tex`) | Lean 4 Declaration(s) (`namespace Papers.arxiv_2106_15449`) | Module |
|:--- |:--- |:--- |
| Definition 1.1 (Section 1.2, lines 63–72) | `MemBochnerLp`, `HasBochnerWeakPartialDeriv`, `MemBochnerSobolev`, `bochnerSobolevSet` | `SobolevDefs.lean` |
| Theorem 1.2 (Section 1.2, lines 77–80) | `memMetricBochnerSobolev_iff_ae_eq_const`, `metricBochnerSobolevSet_eq_ae_const` | `Triviality.lean` |
| Definition 1.3 & Equation (2) (Section 1.2, lines 83–93) | `MemWeakStarLp`, `HasWeakStarPartialDeriv`, `MemWeakStarSobolev`, `weakStarSobolevSet` | `SobolevDefs.lean` |
| Theorem 1.4 (Section 1.2, lines 97–102) | `weakStarSobolevSet_eq_reshetnyakSobolevSet` | `WeakStarSobolev.lean` |
| Theorem 2.1 (Section 2.1, lines 129–132) | `nullMeasurable_iff_ae_isApproxContinuousOnAt`, `aestronglyMeasurable_iff_ae_isApproxContinuousOnAt` | `Measurability.lean` |
| Lemma 2.2 (Section 2.1, lines 135–138) | `nullMeasurable_iff_isWeakStarMeasurableOn`, `aestronglyMeasurable_iff_isWeakStarMeasurableOn` | `Measurability.lean` |
| Lemma 2.3 (Section 2.2, lines 180–186) | `existsUnique_gelfandIntegral`, `gelfandIntegralOn_eq_bochnerIntegral_of_isWeakStarMeasurableOn` | `Measurability.lean` |
| Lemma 2.4 (Section 2.3, lines 230–237) | `ae_hasWeakStarDerivAt_weakStarDeriv`, `exists_weakStarDeriv_of_absolutelyContinuousOnInterval` | `WeakStarCurves.lean` |
| Lemma 2.5 (Section 2.3, lines 239–247) | `gelfandIntegralOn_deriv_smul_eq_neg_gelfandIntegralOn`, `gelfandIntegralOn_deriv_smul_eq_neg_gelfandIntegralOn_weakStarDeriv` | `WeakStarCurves.lean` |
| Example 2.6 (Section 2.3, lines 249–251) | `not_hasWeakStarDerivAt_absCurve_wrongSign`, `example_absCurve_LInfty_not_essentiallySeparablyValued` | `LInftyCounterexample.lean` |
| Lemma 2.7 (Section 2.3, lines 264–271) | `ae_norm_weakStarDeriv_eq_metricDerivative_and_deriv_length` | `WeakStarCurves.lean` |
| Definition 3.1 (Section 3.1, lines 314–327) | `IsWeakUpperGradient`, `MemReshetnyakSobolev`, `reshetnyakSobolevSet`, `reshetnyakSobolevSeminorm` | `SobolevDefs.lean` |
| Definition 3.2 (Section 3.1, lines 331–344) | `IsWeakStarUpperGradient`, `MemReshetnyakWeakStarSobolev`, `reshetnyakWeakStarSobolevSet`, `reshetnyakWeakStarSobolevSeminorm` | `SobolevDefs.lean` |
| Lemma 3.3 (Section 3.1, lines 347–354) | `exists_aclAlong_rep_of_memReshetnyakWeakStarSobolev` | `ReshetnyakSobolev.lean` |
| Proposition 3.4 (Section 3.1, lines 407–414) | `reshetnyakWeakStarSobolevSet_eq_reshetnyakSobolevSet`, `reshetnyakWeakStarSobolev_eq_and_seminorm_bounds` | `ReshetnyakSobolev.lean` |
| Proposition 3.5 (Section 3.2, lines 443–450) | `weakStarSobolevSet_eq_reshetnyakWeakStarSobolevSet`, `weakStarSobolev_eq_reshetnyakWeakStarSobolev_and_seminorm_bounds` | `WeakStarSobolev.lean` |
| Theorem 3.6 (Section 3.2, lines 478–485) | `weakStarSobolev_eq_reshetnyakSobolev_and_seminorm_bounds` | `WeakStarSobolev.lean` |
| Example 4.1 & $R^{1,p}(\Omega; X)$ Definition (Section 4.1, lines 492–509) | `MemMetricReshetnyakSobolev`, `kuratowskiBoundedEmbedding`, `isometry_kuratowskiBoundedEmbedding`, `memMetricReshetnyakSobolev_iff_of_isometry` | `KuratowskiCurves.lean`, `MetricSobolev.lean` |
| Theorem 4.2 (Section 4.1, lines 510–516) | `metricReshetnyakSobolevSet_eq_weakStarSobolev_preimage` | `MetricSobolev.lean` |
| Example 4.3 & $W^{1,p}_*(\Omega; X)$ Definition (Section 4.1, lines 519–529) | `ellInftyDualEquiv`, `kuratowskiDualEmbedding`, `MemMetricWeakStarSobolev`, `metricWeakStarSobolevSet_eq_metricReshetnyakSobolevSet`, `MemMetricReshetnyakSobolev.exists_ae_eq_memMetricWeakStarSobolevViaClosedSeparable` | `KuratowskiCurves.lean`, `MetricSobolev.lean` |
| Lemma 4.4 (Section 4.2, lines 532–535) | `not_isEssentiallySeparablyValuedOn_of_kuratowskiDualEmbedding`, `not_isEssentiallySeparablyValuedOn_of_seqKuratowskiDualEmbedding` | `KuratowskiCurves.lean` |
| Metric $W^{1,p}(\Omega; X)$ (Section 4.2, line 607) & $X = \mathbb{R}$ incompatibility (lines 625–627) | `MemMetricBochnerSobolev`, `metricBochnerSobolevSet`, `exists_memBochnerSobolev_real_not_memMetricBochnerSobolev` | `Triviality.lean` |
