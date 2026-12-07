# Understand Slope Limiter - Graphically (`arXiv:2102.04435`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ling Zou, *Understand Slope Limiter - Graphically* (`arXiv:2102.04435`, source dated `2021-02-08`).

## Formalization Notes

Source analyzed: Ling Zou, *Understand Slope Limiter - Graphically*, `arXiv:2102.04435` (LaTeX source dated `2021-02-08`, `slope-limiter-arxiv.tex`, strictly within compiled document scope before `\end{document}`).

### Statement Discrepancies in Eq. (32)

In Section 4 of `slope-limiter-arxiv.tex` (lines 715–722, scaling Eq. (38) of Berger, Aftosmis, and Murman (2005)), the scaled non-uniform generalized van Leer limiter formula is printed as:

$$\phi(f) = \frac{2+a+b}{2} \begin{cases} f \left[1 - \frac{a}{1+a} \left(\frac{f}{f_2}\right)^{1/a}\right], & f \le f_2, \\[6pt] (1-f) \left[1 - \frac{b}{1+b} \left(\frac{1-f}{f_2}\right)^{1/b}\right], & f > f_2, \end{cases}$$

where $f_2 = (1 + a) / (2 + a + b)$. The printed expression exhibits two typographical discrepancies, formalized verbatim via `rawPaperBergerFormula` (and the intermediate prefactor-restored variant `prefactorFixedPaperBergerFormula`) in [`Errata.lean`](Papers/arxiv_2102_04435/Errata.lean).

#### 1. Outer Scaling Factor `(2 + a + b) / 2` vs `2 + a + b`

- **Source location**: `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, lines 715–722), Eq. (32).
- **Note**: With the reference slope normalization $\phi \coloneqq s / s_R$ using $s_R = 2 \Delta_t / ((2 + a + b) \Delta x_i)$ (Eq. (29)), linear exactness requires $\phi(f_2) = 1$, and uniform specialization ($a = b = 1$) must recover the van Leer limiter $\phi(f) = 4 f (1 - f)$ (Eq. (25)). Under the printed outer factor `(2 + a + b) / 2`, `rawPaperBergerFormula 1 1 f` evaluates to $2 f (1 - f) = \frac{1}{2}\,\mathrm{vanLeer}(f)$ on $[0, 1]$, and for arbitrary $a, b > 0$ evaluates to $1 / 2$ rather than $1$ at $f = f_2$.
- **Lean counterexamples** (`Papers/arxiv_2102_04435/Errata.lean`):
  - `rawPaperBergerFormula_one_one_eq`: `rawPaperBergerFormula 1 1 f = vanLeerLimiter f / 2` for all $f \in \mathbb{R}$.
  - `rawPaperBergerFormula_one_one_half` and `rawPaperBergerFormula_one_one_half_lt_uniformHighResLower`: `rawPaperBergerFormula 1 1 (1 / 2) = 1 / 2 < uniformHighResLower (1 / 2)`.
  - `rawPaperBergerFormula_f2`: `rawPaperBergerFormula a b (nonuniformF2 a b) = 1 / 2` for every $a, b > 0$.
  - `not_isUniformHighResTVD_rawPaperBergerFormula_one_one`: `¬ IsUniformHighResTVD (rawPaperBergerFormula 1 1)`.
  - `not_isNonuniformHighResTVD_rawPaperBergerFormula`: `∀ {a b : ℝ}, 0 < a → 0 < b → ¬ IsNonuniformHighResTVD a b (rawPaperBergerFormula a b)`.

#### 2. Right-Branch Denominator `f_2` vs `1 - f_2`

- **Source location**: `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, line 719), Eq. (32), branch `f > f_2`.
- **Note**: On the right branch ($f > f_2$), the printed term `((1 - f) / f_2) ^ (1 / b)` uses denominator `f_2` instead of `1 - f_2 = (1 + b) / (2 + a + b)`. On a uniform mesh ($a = b = 1$), $f_2 = 1 - f_2 = 1 / 2$, so the typo is invisible there; whenever $a \ne b$, it creates a jump discontinuity at $f = f_2$, and for sufficiently small $a / b$ it produces strictly negative values on $[0, 1]$, violating non-uniform TVD positivity even after the outer prefactor `2 + a + b` is restored.
- **Lean counterexamples** (`Papers/arxiv_2102_04435/Errata.lean`):
  - **Jump discontinuity at $(a, b) = (1, 2)$, $f_2 = 2 / 5$**:
    `not_continuousOn_rawPaperBergerFormula_one_two` and `not_continuousOn_prefactorFixedPaperBergerFormula_one_two` prove failure of continuity on $[0, 1]$ (for `prefactorFixedPaperBergerFormula 1 2`, its value at $f_2 = 2/5$ is $1$, whereas on $(2/5, 11/25)$ it stays strictly below $4/5$).
  - **Negative TVD violation at $(a, b) = (1 / 8, 2)$, $f = 1 / 3 > 3 / 11 = f_2$**:
    `rawPaperBergerFormula_neg_counterexample` and `prefactorFixedPaperBergerFormula_neg_counterexample` prove strict negativity at $f = 1 / 3$, yielding `not_isNonuniformTVD_rawPaperBergerFormula_counterexample`, `not_isNonuniformTVD_prefactorFixedPaperBergerFormula_counterexample`, and `not_isNonuniformHighResTVD_prefactorFixedPaperBergerFormula_counterexample`.
  - **Physical-slope counterexample on strictly increasing data**:
    Using the strictly increasing non-uniform mesh `errataAsymmetricGrid` (with cell widths $\Delta x_{-1} = 1/8$, $\Delta x_0 = 1$, $\Delta x_1 = 2$ giving $a = 1/8$, $b = 2$ at cell $0$) and strictly increasing cell averages $U_{-1} = 0 < U_0 = 1 < U_1 = 3$, both `limitedSlopeNonuniform_rawPaperBergerFormula_neg` and `limitedSlopeNonuniform_prefactorFixedPaperBergerFormula_neg` produce a strictly negative reconstructed slope at cell $0$.

#### Verified Repair

In [`NonuniformMesh.lean`](Papers/arxiv_2102_04435/NonuniformMesh.lean), `repairedBergerVanLeer a b f` replaces the outer prefactor by `2 + a + b` and the right-branch denominator by `1 - nonuniformF2 a b` (extended by $0$ outside $[0, 1]$). Theorem `repairedBergerVanLeer_fixes_eq32` in [`Errata.lean`](Papers/arxiv_2102_04435/Errata.lean) verifies simultaneously for all $a, b > 0$ that `repairedBergerVanLeer a b` is continuous on $[0, 1]$, belongs to both `IsNonuniformHighResTVD a b` and `IsNonuniformTVD a b`, satisfies $\phi(f_2) = 1$, and reduces globally to `vanLeerLimiter` when $a = b = 1$.

### Routine Formalization Notes

The following standard tacit conventions in the source exposition are made explicit as hypotheses in the Lean formalization and are **not** discrepancies in the paper:

- **Non-degeneracy & CFL regimes**: Nonzero wave speed $a \ne 0$, positive cell widths $\Delta x_k > 0$, positive-advection single-cell CFL bounds $0 \le a\,\Delta t \le \Delta x_k$ for the single-cell REA formulas, and nonzero stencil denominator `diffTotal U i ≠ 0` when dividing by $s_R$ or $\Delta_t$ (while `limitedSlopeUniform` and `limitedSlopeNonuniform` return $0$ directly when $\Delta_- \Delta_+ \le 0$, including symmetric strict extrema $U_{i-1} = U_{i+1} \ne U_i$ where $\Delta_t = 0$).
- **Extension outside $[0, 1]$**: The six classical uniform limiters (Eqs. (22)–(27)) and non-uniform limiters are extended by $0$ for $f \notin [0, 1]$ per TVD rule 1.
- **Regularity for integral conservation**: Eqs. (4)–(7) supply explicit joint continuity of $u$ and $u_t$ on $[x_{i-1/2}, x_{i+1/2}] \times [t_n, t_{n+1}]$ and interval integrability of boundary fluxes to justify Leibniz differentiation under the integral sign.

## Source & Attribution

- **Title**: *Understand Slope Limiter - Graphically*
- **Author**: Ling Zou (Nuclear Science and Engineering Division, Argonne National Laboratory)
- **Copyright**: Copyright © 2021 Ling Zou, retained under the Creative Commons Attribution 4.0 International license
- **Source**: <https://arxiv.org/abs/2102.04435> (`arXiv:2102.04435v1`, source dated `2021-02-08`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this formalization are provided on an "as-is" basis without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2102_04435/`, `Papers/arxiv_2102_04435.lean`, and `README.md` are an AI-generated mathematical formalization adapted from the source preprint (not authored by Ling Zou). All definitions, statements, and proofs have been translated into Lean 4, with documented adjustments for the typographical discrepancies in printed Eq. (32) (`repairedBergerVanLeer`).
- **Non-Endorsement Notice**: No endorsement by or affiliation with Ling Zou, Argonne National Laboratory, or any copyright holder is implied.

## Scope

- **What is formalized (Sections 2–4)**:
  - **Finite Volume & REA (`FiniteVolumeREA.lean`)**: Conservative and linear 1D advection PDEs (Eqs. (1)–(2)), uniform-cell Leibniz integral conservation laws and exact conservative updates (Eqs. (3)–(7)), donor-cell upwind flux and update (Eqs. (8)–(10)), piecewise linear reconstruction with local mass conservation, and the closed-form 3-step REA step (`uniformREAStep_eq`, `uniformREAStep_eq_conservativeUpdate`).
  - **Uniform Graphical TVD (`UniformTVD.lean`)**: Neighbor differences $\Delta_-$, $\Delta_+$, $\Delta_t$ and location indicator $f = \Delta_- / \Delta_t$ (Eqs. (11)–(13)), Sweby ratio $r$ and transformations, bounding and reference slopes (Eqs. (14)–(17), Figs. 4–5), graphical edge-value equivalence for `IsUniformTVD` (Eqs. (18)–(19)), Sweby TVD equivalence, and `limitedSlopeUniform`.
  - **High-Resolution TVD & Limiters (`HighResLimiters.lean`)**: Unconditional uniform REA Harten TVD and discrete maximum principle (`hasBoundedDiscreteTV_uniformREAStep_of_isUniformTVD`, `discreteTotalVariation_uniformREAStep_le`, `uniformREAStep_mem_Icc_of_isUniformTVD`), two-smallest-slopes order-statistic characterization (`uniformHighRes_eq_two_smallest`, `limitedSlopeUniform_mem_two_smallest`), linear exactness $\phi(1/2) = 1$ (Eq. (20)), Sweby second-order TVD equivalence, symmetry (Eq. (21)), all six symmetric limiters (`superbeeLimiter`, `minmodLimiter` bridged to `minmodSlope`/`musclLeftPlus`/`musclRightMinus`, `mcLimiter`, `vanLeerLimiter`, `vanAlbadaLimiter`, `sinLimiter`, Eqs. (22)–(27), Fig. 10), and asymmetry/strict-subset separation witnesses (`asymHighResLimiter`, `not_isUniformHighResTVD_zero`).
  - **Non-Uniform Mesh & Repaired Limiter (`NonuniformMesh.lean`)**: Non-uniform cell widths, centers, and unique cell index selector (`existsUnique_isNonuniformCellIndex`), stretching ratios $a, b$ (Eq. (28)), reference and bounding slopes (Eqs. (29)–(30), Fig. 11), crossover points $f_1, f_2, f_3$ (Eq. (31)), non-uniform TVD (`IsNonuniformTVD`) and Conjecture 1 high-resolution TVD (`IsNonuniformHighResTVD`), two-smallest-slopes characterization, `nonuniformMinmodLimiter`, `nonuniformSuperbeeLimiter`, the repaired Berger–Aftosmis–Murman limiter `repairedBergerVanLeer` (continuity, $\le 1$ bound via Young's inequality, `IsNonuniformHighResTVD`, and uniform `vanLeerLimiter` reduction), and the asymmetric mesh `nonuniformTwoStepGrid`.
  - **Non-Uniform REA Stability & $C^2$ Accuracy (`NonuniformStability.lean`)**: Non-uniform piecewise linear REA step (`nonuniformREAStep_eq`), unconditional Harten TVD contraction and discrete maximum principle under local positive CFL bounds $0 \le a\,\Delta t \le \Delta x_k$ (both fixed-limiter and cellwise-family forms), affine exactness, smooth $C^2$ Taylor bounds proving $O(h_{\max}^2)$ pointwise reconstruction accuracy (`abs_nonuniformPiecewiseLinear_limitedSlopeNonuniform_sub_le` $\le \frac{5}{8} M h_{\max}^2$) unconditionally for every `IsNonuniformHighResTVD` limiter, and concrete joint non-vacuity witnesses on `nonuniformTwoStepGrid` with `repairedBergerVanLeer`.
  - **Eq. (32) Discrepancy Analysis (`Errata.lean`)**: Verbatim formalization (`rawPaperBergerFormula`) and intermediate variant (`prefactorFixedPaperBergerFormula`) together with compiling counterexamples establishing both printed typos in Eq. (32); see `## Formalization Notes`.
- **Boundaries & Open Directions**:
  - Zou's Conjecture 1 (Section 4) is supported unconditionally here by non-uniform Harten TVD and discrete maximum-principle stability, exact affine transport, and $O(h_{\max}^2)$ $C^2$ spatial reconstruction accuracy (`NonuniformStability.lean`). A complete Sweby-style necessary-and-sufficient characterization of second-order temporal truncation error on arbitrary non-uniform meshes remains an open research problem noted in Section 5 of the paper.
  - External empirical simulation examples cited in prose (Berger et al. [3] non-uniform mesh tests and Zou et al. [5] Welander natural circulation simulations) are not formalized.

## Module Overview

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`FiniteVolumeREA.lean`](Papers/arxiv_2102_04435/FiniteVolumeREA.lean) | Section 2, Subsection 2.1, Eqs. (1)–(10) | `IsConservativeAdvectionOn`, `IsLinearAdvectionOn`, `cellAverageInt_eq_conservativeUpdate`, `upwindFlux`, `uniformPiecewiseLinear`, `uniformREAStep_eq`, `reaNumericalFlux` |
| [`UniformTVD.lean`](Papers/arxiv_2102_04435/UniformTVD.lean) | Section 3, Subsection 3.1, Eqs. (11)–(19), Figs. 4–6 | `diffMinus`, `diffPlus`, `diffTotal`, `locIndicator`, `swebyRatio`, `refSlope`, `IsUniformTVD`, `isUniformTVD_edgeValues_iff`, `swebyTVD_iff_uniformTVD`, `limitedSlopeUniform` |
| [`HighResLimiters.lean`](Papers/arxiv_2102_04435/HighResLimiters.lean) | Subsection 3.2, Eqs. (20)–(27), Figs. 7–10 | `discreteTotalVariation_uniformREAStep_le`, `uniformREAStep_mem_Icc_of_isUniformTVD`, `uniformHighRes_eq_two_smallest`, `IsUniformHighResTVD`, `swebyHighRes_iff_uniformHighRes`, `superbeeLimiter`, `minmodLimiter`, `mcLimiter`, `vanLeerLimiter`, `vanAlbadaLimiter`, `sinLimiter` |
| [`NonuniformMesh.lean`](Papers/arxiv_2102_04435/NonuniformMesh.lean) | Section 4, Eqs. (28)–(32), Conjecture 1, Figs. 11–12 | `stretchLeft`, `stretchRight`, `nonuniformRefSlope`, `nonuniformF1`/`F2`/`F3`, `IsNonuniformTVD`, `IsNonuniformHighResTVD`, `nonuniformHighRes_eq_two_smallest`, `repairedBergerVanLeer`, `nonuniformTwoStepGrid` |
| [`NonuniformStability.lean`](Papers/arxiv_2102_04435/NonuniformStability.lean) | Non-uniform REA stability & $C^2$ Taylor accuracy | `nonuniformREAStep_eq`, `discreteTotalVariation_nonuniformREAStep_le`, `nonuniformREAStep_mem_Icc_of_isNonuniformTVD`, `nonuniformCellAverageInt_sub_cellCenter_le`, `abs_limitedSlopeNonuniform_sub_deriv_le`, `abs_nonuniformPiecewiseLinear_limitedSlopeNonuniform_sub_le` |
| [`Errata.lean`](Papers/arxiv_2102_04435/Errata.lean) | Section 4, Eq. (32) analysis & repair summary | `rawPaperBergerFormula`, `prefactorFixedPaperBergerFormula`, `errataAsymmetricGrid`, `not_isNonuniformHighResTVD_rawPaperBergerFormula`, `not_continuousOn_rawPaperBergerFormula_one_two`, `not_isNonuniformTVD_prefactorFixedPaperBergerFormula_counterexample`, `repairedBergerVanLeer_fixes_eq32` |
| [`../arxiv-2102.04435.lean`](Papers/arxiv_2102_04435/) | Umbrella module | Re-exports all six submodules above |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_04435'
lake exe axioms --module 'Papers.arxiv_2102_04435'
```
