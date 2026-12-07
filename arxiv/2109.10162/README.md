# Learning Low-Degree Functions from a Logarithmic Number of Random Queries (`arXiv:2109.10162v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *"Learning low-degree functions from a logarithmic number of
random queries"* by Alexandros Eskenazis and Paata Ivanisvili (`arXiv:2109.10162v3`).

## Formalization Notes

This document records three boundary statement discrepancies encountered while formalizing
Alexandros Eskenazis and Paata Ivanisvili, *"Learning low-degree functions from a logarithmic number
of random queries"* (`arXiv:2109.10162v3`, `BH-learning.tex`),
together with their compiling counterexamples and amended statements in Lean 4.

---

### 1. Ambient Dimension $n = 1$ in Theorem 2 and Theorem 1

- **Source location (`arXiv:2109.10162v3`)**: `BH-learning.tex`, Section 1.1, Theorem 1
  (Equation (3), lines 130–136); Section 1.2, Theorem 2 (Equation (6), lines 159–165);
  Section 2, Proof of Theorem 2 (lines 240–247).
- **Note**: In the proof of Theorem 2 (Equation (20), line 242), the authors establish that
  \[
    N = \left\lceil \frac{e^6 d (B_d^{\{\pm 1\}})^{2d}}{\varepsilon^{d+1}}
      \log\left(\frac{2}{\delta}\sum_{k=0}^d \binom{n}{k}\right) \right\rceil
  \]
  random queries suffice for every $n \ge 1$ and $1 \le d \le n$. They then bound
  $\sum_{k=0}^d \binom{n}{k} \le (e n / d)^d$ (line 246) and simplify the logarithmic factor to
  $e^8 d^2 \log(n/\delta)$ in Theorem 2 (Equation (6), line 162) and $\log(n/\delta)$ in Theorem 1
  (Equation (3), line 133).
  For $n \ge 2$ and $\delta \in (0, 1)$, $\log(n/\delta) > \log 2 > 0$ is bounded away from zero,
  so $\log\bigl(\frac{2}{\delta}\sum_{k=0}^d \binom{n}{k}\bigr) \le e^2 d \log(n/\delta)$ holds
  uniformly. When $n = 1$ (so $d = 1$), however, $\log(n/\delta) = \log(1/\delta) \to 0$ as
  $\delta \to 1^-$ while $\log\bigl(\frac{2}{\delta}\sum_{k=0}^1 \binom{1}{k}\bigr) = \log(4/\delta)
  > \log 4$. At $n = 1, d = 1, N = 1, \varepsilon = 1/8$, taking
  $\delta = \exp\bigl(-1 / (64 e^8)\bigr) \in (0, 1)$ satisfies the sample-complexity hypothesis of
  Theorem 2 with equality ($N = 1$), and taking $\delta = \exp(-1/32) \in (0, 1)$ satisfies the
  combined $\min$-sample-complexity hypothesis of Theorem 1 with equality ($N = 1$) for every real
  constant $C \in \mathbb{R}$ via the $4 d n^d / \varepsilon = 32$ branch; yet the paper's proof
  reduction (`not_log_sum_choose_reduction_at_dim_one`), the explicit learner $h_{a,b}$, and every
  deterministic $1$-query sample-to-hypothesis learner `(Fin 1 → (Fin 1 → Bool) × ℝ) → (Fin 1 →
  Bool) → ℝ` (the deterministic sample-map model of Proposition 4, line 368) fail with probability
  $1 > \delta$ on some unit-bounded degree-$\le 1$ function on $\{-1, 1\}^1$. (By contrast, if
  internal coin flips are allowed as in `BH-learning.tex` lines 126, 135, 164, a randomized
  $1$-query learner returning the observed label on the queried vertex and sampling uniformly from
  $\{-2/3, 0, 2/3\}$ on the unqueried vertex succeeds with $L_2^2 < 1/18 < 1/8$ with probability
  at least $1/3 > 1 - \exp(-1/32)$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2109_10162.not_log_sum_choose_reduction_at_dim_one`
    (`Papers/arxiv_2109_10162/LearningTheorems.lean`)
  - `Papers.arxiv_2109_10162.exists_unitBounded_degOne_queryLearner_fails_dim_one`
    (`Papers/arxiv_2109_10162/LearningTheorems.lean`)
  - `Papers.arxiv_2109_10162.exists_unitBounded_degOne_queryLearner_fails_min_exp_dim_one` and
    `Papers.arxiv_2109_10162.not_exists_const_queryLearner_cubeExpect_lt_min_exp_dim_one`
    (`Papers/arxiv_2109_10162/Errata.lean`)
- **Lean amended statements**:
  - Exact binomial-sum form valid for all $n \ge 1$ and $1 \le d \le n$:
    `Papers.arxiv_2109_10162.bhThresholdLearner_cubeExpect_lt_prob_ge_of_sum_choose`
  - Simplified $\log(n/\delta)$ form of Theorem 2 valid for all $n \ge 2$ and $1 \le d \le n$:
    `Papers.arxiv_2109_10162.bhThresholdLearner_cubeExpect_lt_prob_ge` and
    `Papers.arxiv_2109_10162.exists_queryLearner_cubeExpect_lt_of_discreteBohnenblustHilleConst`

---

### 2. Degree $d = 1$ Vanishing of $\sqrt{\log d}$ in Theorem 1

- **Source location (`arXiv:2109.10162v3`)**: `BH-learning.tex`, Section 1.1, Theorem 1
  (Equation (3), lines 130–136) and Section 2, Proof of Theorem 1 (lines 278–280).
- **Note**: In Theorem 1, the first branch of the minimum is written as
  $\frac{\exp(C d^{3/2}\sqrt{\log d})}{\varepsilon^{d+1}} \log(n/\delta)$ where $C \in (0, \infty)$
  is a large universal constant chosen so that
  $e^8 d^2 (B_d^{\{\pm 1\}})^{2d} \le \exp\bigl(C d^{3/2}\sqrt{\log d}\bigr)$ via
  $B_d^{\{\pm 1\}} \le \exp\bigl(\kappa\sqrt{d\log d}\bigr)$. At $d = 1$, however, $\log 1 = 0$, so
  $\exp\bigl(C \cdot 1^{3/2}\sqrt{\log 1}\bigr) = \exp(0) = 1$ identically for every $C \in
  \mathbb{R}$. Consequently, even for $n \ge 2$, Theorem 1 as literally written fails at $d = 1$:
  at $n = 2^{100} \ge 2$, $d = 1$, $N = 95$, $\varepsilon = 9/10 \in (0, 1)$, and
  $\delta = 1/2 \in (0, 1)$, the sample-complexity condition holds for every $C \in \mathbb{R}$
  (since $\frac{100}{81}\log(2^{101}) < 95$), yet for every deterministic $95$-query sample-map
  algorithm there exists a coordinate dictator $w_{\{i\}}$ on which the algorithm fails to achieve
  squared $L_2$-error $< 9/10$ with probability at least $1 - \delta = 1/2$ (by Parseval
  orthogonality, at most $9$ dictators per binary query-answer trace in $\{-1, 1\}^{95}$ can
  succeed, giving average success probability at most $9 \cdot 2^{95} / 2^{100} = 9/32 < 1/2$; the
  same $9/32 < 1/2$ upper bound extends to randomized algorithms by averaging over internal
  randomness). For all $2 \le d \le n$, $\sqrt{\log d} > 0$ and Theorem 1 holds with the exact
  formula as printed; across all $1 \le d \le n$ ($n \ge 2$), replacing $\log d$ by $\log(d + 1)$
  (and $4 d n^d / \varepsilon$ by $12 d n^d / \varepsilon$ to cover $\sum_{k=0}^1 \binom{n}{k} =
  n + 1 \le \frac{3}{2} n$ at $d = 1$) restores validity for every degree $d \ge 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2109_10162.exp_subexponential_factor_at_deg_one` and
    `Papers.arxiv_2109_10162.not_exists_const_bh_majorization_at_deg_one`
    (`Papers/arxiv_2109_10162/LearningTheorems.lean`)
  - `Papers.arxiv_2109_10162.exists_unitBounded_degOne_queryLearner_fails_min_exp_deg_one` and
    `Papers.arxiv_2109_10162.not_exists_const_queryLearner_cubeExpect_lt_min_exp_deg_one`
    (`Papers/arxiv_2109_10162/Errata.lean`)
- **Lean amended statements**:
  - Theorem 1 for $2 \le d \le n$ with $\exp\bigl(C d^{3/2}\sqrt{\log d}\bigr)$ and
    $4 d n^d / \varepsilon$:
    `Papers.arxiv_2109_10162.exists_const_queryLearner_cubeExpect_lt_min_exp`
  - Theorem 1 for all $1 \le d \le n$ ($n \ge 2$) with $\exp\bigl(C d^{3/2}\sqrt{\log(d + 1)}\bigr)$
    and $12 d n^d / \varepsilon$:
    `Papers.arxiv_2109_10162.exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ`
  - Standard-axiom Theorem 1 for $2 \le d \le n$ ($n \ge 2$) in terms of $B_d^{\{\pm 1\}}$:
    `Papers.arxiv_2109_10162.combinedQueryLearner_cubeExpect_lt_prob_ge` and
    `Papers.arxiv_2109_10162.exists_queryLearner_cubeExpect_lt_min_bh`

---

### 3. Small-$\ell$ Constant in the Second Inequality of Corollary 3 (Equation (28))

- **Source location (`arXiv:2109.10162v3`)**: `BH-learning.tex`, Section 3, Remark 2, Corollary 3
  (Equation (28), lines 328–346).
- **Note**: The second inequality of Corollary 3 states that for all $\ell \in \{1, \ldots,
  d\}$,
  \[
    \binom{n}{\ell}^{\frac{\ell - 1}{2\ell}} e^{\kappa\sqrt{\ell\log\ell}} \frac{d^\ell}{\ell!}
    \le n^{\frac{\ell - 1}{2}} d^\ell \ell^{-c\ell}
  \]
  for a universal constant $c \in (0, 1)$. While the two sides coincide at $\ell = 1$ (both equal
  $d$) and the inequality holds with leading constant $1$ for all sufficiently large levels
  $\ell \ge \exp\bigl(\frac{1 + \max(\kappa, 0)}{1 - c}\bigr)$, at $(n, d, \ell) = (2, 2, 2)$ the
  left-hand side equals $2 e^{\kappa\sqrt{2\log 2}}$ while the right-hand side equals
  $4\sqrt{2}\cdot 2^{-2c} < 4\sqrt{2}$. Consequently, whenever
  $\kappa \ge \frac{3\sqrt{\log 2}}{2\sqrt{2}} \approx 0.883$ (and in particular for all
  $\kappa \ge 1$), the unprefactored inequality at $(n, d, \ell) = (2, 2, 2)$ fails for every
  $c > 0$; even replacing $e^{\kappa\sqrt{2\log 2}}$ by the optimal constant
  $B_2^{\{\pm 1\}} \ge \sqrt{2}$ violates the unprefactored inequality at $(n, d, \ell) = (2, 2, 2)$
  whenever $c > 1/2$. Restoring either a large-level threshold $\ell \ge \ell_0$ or a multiplicative
  constant $C_{\kappa, c} = \exp\bigl((1 + \max(\kappa, 0)) \exp(\frac{1 + \max(\kappa, 0)}{1 - c})
  \bigr)$ makes the inequality valid across all $1 \le \ell \le d \le n$.
- **Lean counterexamples**:
  - `Papers.arxiv_2109_10162.not_cor3_second_ineq_at_two_of_kappa_ge`
    (`Papers/arxiv_2109_10162/ConcludingRemarks.lean`)
  - `Papers.arxiv_2109_10162.not_forall_cor3_second_ineq_of_one_le_kappa`
    (`Papers/arxiv_2109_10162/ConcludingRemarks.lean`)
  - `Papers.arxiv_2109_10162.not_cor3_bhConst_second_ineq_at_two_of_half_le`
    (`Papers/arxiv_2109_10162/ConcludingRemarks.lean`)
- **Lean amended statements**:
  - First inequality of Corollary 3 (both in terms of $B_\ell^{\{\pm 1\}}$ and unconditionally
    with $e^{\kappa\sqrt{\ell\log\ell}}$ under standard Lean axioms):
    `Papers.arxiv_2109_10162.sum_powersetCard_abs_fourierCoeff_le_discreteBohnenblustHilleConst_mul_factorial`
    and `Papers.arxiv_2109_10162.exists_const_sum_powersetCard_abs_fourierCoeff_le_exp_mul_factorial`
  - Repaired unprefactored ($C = 1$) bound for $\ell \ge \ell_0$:
    `Papers.arxiv_2109_10162.choose_rpow_mul_exp_mul_div_factorial_le_large_level` and
    `Papers.arxiv_2109_10162.exists_const_corollary3_large_level_l1_fourier_bound`
  - Repaired all-level bound with explicit scale constant `cor3ScaleConst κ c`:
    `Papers.arxiv_2109_10162.choose_rpow_mul_exp_mul_div_factorial_le_mul_cor3ScaleConst`,
    `Papers.arxiv_2109_10162.sum_powersetCard_abs_fourierCoeff_le_mul_cor3ScaleConst`, and
    `Papers.arxiv_2109_10162.exists_const_corollary3_level_l1_fourier_bound`

## Source & Attribution

- **Title**: *Learning low-degree functions from a logarithmic number of random queries*
- **Author(s)**: Alexandros Eskenazis, Paata Ivanisvili
- **Copyright**: Copyright © 2021 Alexandros Eskenazis, Paata Ivanisvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10162 (`arXiv:2109.10162v3`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization verifies all compiled statements and proofs of `arXiv:2109.10162v3`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Subexponential Discrete Bohnenblust–Hille Foundation**:
  `BooleanFunction.defant_mastylo_perez_bohnenblustHille`
  (`PaperLib.Analysis.BooleanFunction.SubexponentialBohnenblustHille`) proves under standard Lean
  axioms the Defant–Mastyło–Pérez bound $B_d^{\{\pm 1\}} \le \exp\bigl(\kappa\sqrt{d\log d}\bigr)$
  ($\kappa > 0$; *Math. Ann.* **374** (2019), 653–680, Theorem 1; *J. Funct. Anal.* **275** (2018),
  3115–3147, Theorem 4.2), using multilinear ray-shift interpolation and symmetric iterated Blei
  mixed-norm estimates (`PaperLib.Analysis.BooleanFunction.BohnenblustHilleInterpolation`).
- **Theorem 2 (Equation (6)), the Linial–Mansour–Nisan Low-Degree Algorithm, the combined
  $B_d^{\{\pm 1\}}$ query bound, Section 2 concentration and thresholding estimates, and Section 3
  Remarks 1, 3, and Proposition 4** are formalized directly in terms of the
  optimal dimension-free discrete Bohnenblust–Hille constant
  `BooleanFunction.discreteBohnenblustHilleConst d` ($B_d^{\{\pm 1\}}$).
- **Theorem 1 (Equation (3)), Corollary 3 (Equation (28)), and the Boolean-output
  Remark 3 corollary** combine those estimates with
  `BooleanFunction.defant_mastylo_perez_bohnenblustHille` to obtain unconditional subexponential
  bounds (`exists_const_queryLearner_cubeExpect_lt_min_exp`,
  `exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ`,
  `exists_const_sum_powersetCard_abs_fourierCoeff_le_exp_mul_factorial`,
  `exists_const_corollary3_large_level_l1_fourier_bound`,
  `exists_const_corollary3_level_l1_fourier_bound`,
  `exists_const_boolQueryLearner_cubeExpect_lt_four_mul_exp`).
- Three boundary statement discrepancies in `arXiv:2109.10162v3` ($n = 1$ in Theorems 1–2,
  $d = 1$ in Theorem 1, and small $\ell$ in the second inequality of Corollary 3) are documented in
  `## Formalization Notes` together with compiling counterexamples and sharp repaired
  theorems.

## Section-to-Module Mapping

| Source Section (`BH-learning.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 Part 1 (random query model, empirical Walsh coefficients, Hoeffding concentration, good event $G_b$, thresholded support $\mathscr{S}_a$, hypothesis $h_{a,b}$) | `Papers/arxiv_2109_10162/EmpiricalWalsh.lean` | `SampleCube`, `sampleMeasure`, `querySample`, `IsUnitBounded`, `empiricalWalshCoeff`, `integral_empiricalWalshCoeff`, `measureReal_abs_empiricalWalshCoeff_sub_gt_le`, `goodWalshEvent`, `measureReal_goodWalshEvent_ge_one_sub_delta`, `thresholdSupport`, `card_thresholdSupport_le`, `thresholdHypothesis`, `cubeExpect_thresholdHypothesis_sub_sq_le`, `cubeExpect_thresholdHypothesis_opt_sub_sq_le` |
| Section 2 Part 2 (Theorem 2 (Equation (6)), Low-Degree Algorithm, Theorem 1 (Equation (3)), $n = 1$ Theorem 2 counterexample, degree-$1$ non-vacuity witness) | `Papers/arxiv_2109_10162/LearningTheorems.lean` | `technical_rpow_add_rpow_le`, `bhThresholdLearner`, `bhThresholdLearner_cubeExpect_lt_prob_ge_of_sum_choose`, `sum_choose_le_exp_mul_div_pow`, `bhThresholdLearner_cubeExpect_lt_prob_ge`, `exists_queryLearner_cubeExpect_lt_of_discreteBohnenblustHilleConst`, `exists_unitBounded_degOne_queryLearner_fails_dim_one`, `lowDegreeLearner`, `lowDegreeLearner_cubeExpect_lt_prob_ge_four`, `combinedQueryLearner_cubeExpect_lt_prob_ge`, `exists_const_queryLearner_cubeExpect_lt_min_exp`, `exists_const_queryLearner_cubeExpect_lt_min_exp_log_succ`, `nonvacuous_bhThresholdLearner_avgCoordTwo` |
| Section 3 (Remark 1: Equations (22) & (26), Remark 2 / Corollary 3: Equation (28), Remark 3: Equation (30) Boolean sign rounding, Remark 4 / Proposition 4: Equations (31)–(34)) | `Papers/arxiv_2109_10162/ConcludingRemarks.lean` | `rademacherProj`, `harmonicExtension`, `sSup_abs_harmonicExtension_eq_norm`, `rayPoly`, `eval_zero_iterate_derivative_rayPoly_div_factorial`, `norm_rademacherProj_le_chebyshev_deriv_zero`, `norm_rademacherProj_le_factorial`, `sum_powersetCard_abs_fourierCoeff_le_discreteBohnenblustHilleConst_mul_factorial`, `exists_const_sum_powersetCard_abs_fourierCoeff_le_exp_mul_factorial`, `exists_const_corollary3_large_level_l1_fourier_bound`, `exists_const_corollary3_level_l1_fourier_bound`, `sum_powersetCard_abs_fourierCoeff_le_mul_cor3ScaleConst`, `signRound`, `cubeExpect_signRound_sub_sq_le`, `exists_const_boolQueryLearner_cubeExpect_lt_four_mul_exp`, `IsHomogeneousLinear`, `query_lower_bound_homogeneousLinear`, `query_lower_bound` |
| Boundary Counterexamples & Degree-Two Non-Vacuity | `Papers/arxiv_2109_10162/Errata.lean` | `exists_unitBounded_degOne_queryLearner_fails_min_exp_dim_one`, `not_exists_const_queryLearner_cubeExpect_lt_min_exp_dim_one`, `exists_unitBounded_degOne_queryLearner_fails_min_exp_deg_one`, `not_exists_const_queryLearner_cubeExpect_lt_min_exp_deg_one`, `muxThree`, `nonvacuous_exists_const_queryLearner_muxThree` |
