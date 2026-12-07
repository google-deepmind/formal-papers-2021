# A Correctly Rounded Newton Step for the Reciprocal Square Root (`arXiv:2112.14321`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Carlos F. Borges, *A Correctly Rounded Newton Step for the Reciprocal Square Root* (`arXiv:2112.14321v1`).

## Source & Attribution

- **Title**: *A Correctly Rounded Newton Step for the Reciprocal Square Root*
- **Author(s)**: Carlos F. Borges
- **Copyright**: Copyright © 2021 Carlos F. Borges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14321 (`arXiv:2112.14321v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The open double-precision correct-rounding conjecture for Algorithm 3 (`Papers.arxiv_2112_14321.RsqrtHalleyCorrectlyRounded 53`, Subsection 2.3 and Section 3) is defined as an explicit `Prop` predicate rather than asserted as an axiom.

## Formalized Scope

- All mathematical definitions, algorithms (Algorithms 1–4), algebraic and asymptotic identities (Equations (2.1)–(2.10)), error bounds, faithful rounding theorems, and exact IEEE-754 `Binary64` witnesses from Sections 1–3 of `arXiv:2112.14321v1` are formalized inside `namespace Papers.arxiv_2112_14321`.
- The empirical Monte Carlo timing and MPFR histogram tables (Tables 1 and 2) are experimental benchmarks and are not formalized as mathematical theorems.
- Low-precision counterexamples (`p = 6` and `p = 8`) to the unqualified Halley correct-rounding conjecture, together with the counterexamples and sharp half-ULP repair for the Section 2 relative-error faithfulness statement, are formalized and documented below under `## Formalization Notes`.

## Formalization Notes

### 1. Relative-Error Bound vs. Faithful Rounding (`main.tex:151`, `arXiv:2112.14321v1`)

- **Source statement**: Following Equation (2.8) (`main.tex:151`), the paper notes that the relative-error bound
  $$\frac{|y_C - \sqrt{1/x}|}{\sqrt{1/x}} \le \mathbf{u} + O(\mathbf{u}^2)$$
  implies that $y_C$ is *faithful* and that the true value cannot be much further than halfway across the gap between the computed result and the neighboring floating-point number.
- **Observation & repair**: Near the upper endpoint of a binade $[2^e, 2^{e+1})$, $\mathbf{u} \cdot 2^{e+1} = \mathrm{ulp}_p$ equals a full unit in the last place rather than half a unit in the last place. Consequently, a precision-$p$ floating-point approximation $f \in \mathbb{F}_p$ can satisfy $|f - \sqrt{1/x}| / \sqrt{1/x} \le \mathbf{u} + 3\mathbf{u}^2$ while lying more than one full ULP away from $\sqrt{1/x}$ and failing to be a faithful rounding. The sharp sufficient condition guaranteeing faithfulness of Algorithm 2 (`rsqrtNewton`) is pre-rounding proximity within $\frac{1}{2}\mathrm{ulp}_p(\sqrt{1/x})$, proved unconditionally for every precision $p \ge 1$.
- **Formal witnesses & repair (`Papers/arxiv_2112_14321/Errata.lean` & `NewtonFaithful.lean`)**:
  - `Papers.arxiv_2112_14321.not_isFaithfulRound_of_relErr_eq_unitRoundoff`: for every $p \ge 1$, $x = 1 \in \mathbb{F}_p$ and $f = 1 - \mathbf{u}_p \in \mathbb{F}_p$ achieve relative error exactly $\mathbf{u}_p$ while $f$ is not a faithful rounding of $\sqrt{1/1} = 1$.
  - `Papers.arxiv_2112_14321.exists_relErr_le_unitRoundoff_add_sq_not_isFaithfulRound`: for every $p \ge 2$, $x = (1 + 2\mathbf{u}_p)/4 \in \mathbb{F}_p$ and $f = 2 - 4\mathbf{u}_p \in \mathbb{F}_p$ satisfy $\sqrt{1/x} \notin \mathbb{F}_p$, $|f - \sqrt{1/x}| / \sqrt{1/x} \le \mathbf{u}_p + 3\mathbf{u}_p^2$, and $|f - \sqrt{1/x}| > \mathrm{ulp}_p(\sqrt{1/x})$, yet $\neg \mathrm{IsFaithfulRound}\;p\;(\sqrt{1/x})\;f$.
  - `Papers.arxiv_2112_14321.binary64_relErr_not_isFaithfulRound`: concrete IEEE-754 `Binary64` ($p = 53$) witness on positive normal words.
  - `Papers.arxiv_2112_14321.isFaithfulRound_of_abs_sub_lt_half_ulp` & `Papers.arxiv_2112_14321.isFaithfulRound_rsqrtNewton`: sharp half-ULP criterion and direct faithfulness theorem for Algorithm 2 across all precisions $p \ge 1$.

### 2. Precision Dependence of the Halley Correct-Rounding Conjecture (`main.tex:245`, `main.tex:314`, `arXiv:2112.14321v1`)

- **Source statement**: In Subsection 2.3 (`main.tex:245`) and Section 3 (`main.tex:314`), the paper notes that Algorithm 3 (`rsqrtHalley`) appears experimentally in IEEE-754 double precision ($p = 53$) to return the correctly rounded reciprocal square root on every input, and conjectures that the algorithm always gives a correctly rounded result.
- **Observation & witnesses**: While the double-precision ($p = 53$) statement `Papers.arxiv_2112_14321.RsqrtHalleyCorrectlyRounded 53` remains open, the unqualified statement across arbitrary IEEE-754 precisions $p$ fails at low precisions:
  - `Papers.arxiv_2112_14321.not_rsqrtHalleyCorrectlyRounded_six`: at precision $p = 6$ and $x = 13/16 \in \mathbb{F}_6$, `rsqrtHalley 6 (13 / 16) = 35 / 32`, whereas the correctly rounded value is `rnSqrt 6 (16 / 13) = 9 / 8`.
  - `Papers.arxiv_2112_14321.not_rsqrtHalleyCorrectlyRounded_eight`: at precision $p = 8$ and $x = 155/256 \in \mathbb{F}_8$, `rsqrtHalley 8 (155 / 256) = 165 / 128`, whereas the correctly rounded value is `rnSqrt 8 (256 / 155) = 41 / 32`.
  - `Papers.arxiv_2112_14321.isFaithfulRound_rsqrtHalley` & `Papers.arxiv_2112_14321.binary64_rsqrtHalley_isFaithfulRound`: unconditionally prove that Algorithm 3 is faithfully rounded for all precisions $p \ge 8$ and for all positive normal `Binary64` inputs.

## Module Guide

- [`Papers/arxiv_2112_14321.lean`](Papers/arxiv_2112_14321/): Root module re-exporting the formalization.
- [`Papers/arxiv_2112_14321/NewtonStep.lean`](Papers/arxiv_2112_14321/NewtonStep.lean):
  - Algorithm 1 (`rsqrtNaive`, `flRsqrtNaive`) and relative error $\nu$ (`invSqrtRelErr`, Equation (2.1)).
  - Naive error bound $|\nu| < \frac{3}{2}\mathbf{u} + O(\mathbf{u}^2)$ (`abs_invSqrtRelErr_rsqrtNaive_lt`, `invSqrtRelErr_rsqrtNaive_excess_le`, `abs_invSqrtRelErr_flRsqrtNaive_le`, `isBigO_invSqrtRelErr_flRsqrtNaive_excess`, Equation (2.2)).
  - Exact algebraic and asymptotic identities (`mul_sq_eq_inv_one_add_sq`, `nu_eq_newtonCorrection_add`, `sqrt_inv_eq_newtonApprox_add`, `abs_rsqrtNewtonApprox_sub_sqrt_inv_le`, `isBigO_rsqrtNewtonApprox_sub_sqrt_inv`, `newton_step_newtonObjective_eq`, `newtonCorrection_eq_half_sub_residual`, Equations (2.3)–(2.7)).
  - Single-FMA Newton step relative-error analysis (`flFma_newtonStep_relErr_eq`, `abs_flFma_newtonStep_relErr_le`, `isBigO_flFma_newtonStep_excess`, Equation (2.8)).
  - Algorithm 2 (`rsqrtNewton`), exactness of Markstein residuals $\sigma$ and $\tau$ (`rsqrtNewton_sigma_eq`, `rsqrtNewton_tau_eq`), proving that $\hat{\bar{\nu}}$ is correctly rounded (`rsqrtNewton_nubar_eq`), and relative error bound (`abs_rsqrtNewton_sub_sqrt_inv_rel_le`).
- [`Papers/arxiv_2112_14321/NewtonFaithful.lean`](Papers/arxiv_2112_14321/NewtonFaithful.lean):
  - Precision-general faithful rounding of Algorithm 2 (`isFaithfulRound_rsqrtNewton` for all $p \ge 1$) and IEEE-754 `Binary64` instantiation (`binary64_rsqrtNewton_isFaithfulRound`).
  - Same-sign property (`newtonCorrection_mul_invSqrtRelErr_pos`) and strict under-compensation inequality $\bar{\nu} < \nu$ (`newtonCorrection_lt_invSqrtRelErr`, `rsqrtNewtonApprox_lt_sqrt_inv`, Equation (2.9)).
  - Exact trace and counterexample to correct rounding at $x = (1 - 2\mathbf{u}) 4^k$ (`rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq`, `rsqrtNewton_not_correctly_rounded`, `binary64_rsqrtNewton_not_correctly_rounded`).
- [`Papers/arxiv_2112_14321/Halley.lean`](Papers/arxiv_2112_14321/Halley.lean):
  - Halley's method compensation (`halleyCorrection`, `rsqrtHalleyApprox`, Equation (2.10)) and Algorithm 3 (`rsqrtHalley`).
  - Cubic remainder identity and $O(\mathbf{u}^3)$ estimate (`nu_eq_halley_cubic_rem`, `nu_eq_halleyCorrection_add`, `isBigO_nu_sub_halleyCorrection`).
  - Resolution of $x = (1 - 2\mathbf{u}) 4^k$ (`rsqrtHalley_one_sub_two_unitRoundoff_mul_four_zpow_eq`), relative-error bound (`abs_rsqrtHalley_sub_sqrt_inv_rel_le`), and faithful rounding (`isFaithfulRound_rsqrtHalley`, `binary64_rsqrtHalley_isFaithfulRound`).
  - Correct-rounding conjecture predicate `RsqrtHalleyCorrectlyRounded` and disproofs at $p = 6$ and $p = 8$ (`not_rsqrtHalleyCorrectlyRounded_six`, `not_rsqrtHalleyCorrectlyRounded_eight`).
- [`Papers/arxiv_2112_14321/SqrtFree.lean`](Papers/arxiv_2112_14321/SqrtFree.lean):
  - Generalized Halley compensation from arbitrary initial estimates (`rsqrtHalleyFromApprox`, `abs_rsqrtHalleyFromApprox_sub_sqrt_inv_rel_le`, `isFaithfulRound_rsqrtHalleyFromApprox`).
- [`Papers/arxiv_2112_14321/RcpSqrt331d.lean`](Papers/arxiv_2112_14321/RcpSqrt331d.lean):
  - Exact IEEE-754 `Binary64` formalization of Moroz et al.'s `RcpSqrt331d` (`rcpSqrt331dInitial`, `rcpSqrt331d`) and Algorithm 4 (`rcpSqrt331dHalley`), together with bit-level verification at $x = 1 - 2\mathbf{u}$ (`rcpSqrt331dHalley_one_sub_two_unitRoundoff_eq`).
- [`Papers/arxiv_2112_14321/Errata.lean`](Papers/arxiv_2112_14321/Errata.lean):
  - Counterexamples showing that relative error $\le \mathbf{u} + O(\mathbf{u}^2)$ alone does not imply faithfulness, and the sharp half-ULP repaired faithfulness criterion (`isFaithfulRound_of_abs_sub_lt_half_ulp`).
