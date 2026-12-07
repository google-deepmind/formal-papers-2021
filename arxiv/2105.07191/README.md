# Bounds on Negative Binomial Approximation to Call Function (`arXiv:2105.07191`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function* (`arXiv:2105.07191`, compiled source `NBATCF.tex`).

**Scope and Axioms**: Every definition, auxiliary inequality, Stein equation identity, uniform and non-uniform bound, special case, joint non-vacuity witness, and collateralized debt obligation (CDO) pricing bound in the paper is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with one Case-1 statement repair for the CDO tranche scaling equation `(8:jjj)` documented in [Formalization Notes](#formalization-notes). All paper declarations live inside `namespace Papers.arxiv_2105_07191` and are exported via [`Papers/arxiv_2105_07191.lean`](Papers/arxiv_2105_07191/).

## Source & Attribution

- **Title**: *Bounds on Negative Binomial Approximation to Call Function*
- **Author(s)**: Amit N. Kumar
- **Copyright**: Copyright © 2021 Amit N. Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07191 (`arXiv:2105.07191v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Mathematical Contents |
| :--- | :--- |
| [`Papers.arxiv_2105_07191`](Papers/arxiv_2105_07191/) | Root export umbrella importing all nine paper modules |
| [`AppendixInequalities`](Papers/arxiv_2105_07191/AppendixInequalities.lean) | Negative binomial call expectation `nbCallExpectation`, ascending Pochhammer `ascPoch`, Lemma A.1 (`10:po1`), Lemma A.2 (`10:po2`) |
| [`SteinMethod`](Papers/arxiv_2105_07191/SteinMethod.lean) | Stein operator `nbSteinOp` (`10:so`), explicit Stein solution `nbSteinSol` (`10:sol`), Stein equation (`10:sess`), error identity (`10:mb`), Lemma 2.1 (`10:le2`), monotonicity `Δ g_z ≤ 0` |
| [`SteinNonuniformBounds`](Papers/arxiv_2105_07191/SteinNonuniformBounds.lean) | Non-uniform bound `nbNonuniformFactor` (`10:kk8`), Lemma 2.2 (`10:le3`), Remark 2.1 (`10:re1`) |
| [`LocalDependenceDefs`](Papers/arxiv_2105_07191/LocalDependenceDefs.lean) | Neighborhood structure `IsLocallyDependentFamily`, partial sums `subsetSum`/`totalSum`/`leaveASum`/`leaveBSum`, conditional unit-shift total variation `condUnitShiftTvDist`, Theorem 3.1 factors `localDepMeanFactor` and `localDepMeanVarFactor` |
| [`LocallyDependentMeanBounds`](Papers/arxiv_2105_07191/LocallyDependentMeanBounds.lean) | First-order telescoping (`10:m2`), Theorem 3.1 mean-matching bounds, covariance cancellation (`10:m3`), Corollary 3.1 (`10:cor2`, `10:ak15`), Remark 3.1(i) |
| [`LocallyDependentTvBounds`](Papers/arxiv_2105_07191/LocallyDependentTvBounds.lean) | Second-order telescoping decomposition (`10:m4`) and fiberwise conditional total variation bounds |
| [`LocallyDependentBounds`](Papers/arxiv_2105_07191/LocallyDependentBounds.lean) | Theorem 3.1 mean-and-variance-matching uniform and non-uniform bounds (`10:th1`) and concrete `Fin (n + 1) → Bool` non-vacuity witnesses |
| [`IndependentBounds`](Papers/arxiv_2105_07191/IndependentBounds.lean) | Theorem 3.2 (`10:th2`) uniform and non-uniform bounds for independent `ℕ`-valued sums under mean matching and mean-and-variance matching |
| [`SpecialCasesAndCDO`](Papers/arxiv_2105_07191/SpecialCasesAndCDO.lean) | Remarks 3.2(ii)–(iii) Bernoulli and geometric bounds (`10:ak12`, `10:lol`), Section 4 CDO pricing bounds, `(8:jjj)` counterexample & repair, joint non-vacuity witnesses |

Upstream shared infrastructure added in `PaperLib` (and reused from `TauCeti` / `Mathlib`):
- [`PaperLib.Probability.Distributions.DiscreteTotalVariation`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/DiscreteTotalVariation.lean): unit-shift total variation distance `ProbabilityTheory.unitShiftTvDist` (normalized as `ℓ¹` distance `2 d_{TV}`), fair Bernoulli two-point mixture decomposition, and the Brown–Phillips smoothness inequality `ProbabilityTheory.unitShiftTvDist_map_sum_le`.
- Reuses `TauCeti.Probability.negativeBinomialMeasure`, `ProbabilityTheory.callPayoff` / `ProbabilityTheory.callPriceMeasure`, `MeasureTheory.tvDist`, `ProbabilityTheory.geometricMeasure`, and `TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one`.

## Correspondence with `NBATCF.tex`

| Source Item (`NBATCF.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2105_07191.*`) |
| :--- | :--- |
| Call function `f_z(k)` `(10:cf)` | `ProbabilityTheory.callPayoff`, `nbCallExpectation` |
| NB law `N_{r,p}` `(10:nb)` | `TauCeti.Probability.negativeBinomialMeasure` |
| Local dependence & `V` `(10:v)` | `IsLocallyDependentFamily`, `totalSum`, `leaveASum`, `leaveBSum` |
| Unit-shift TV `𝒟(W)` & `𝒟(V \mid X)` | `ProbabilityTheory.unitShiftTvDist`, `condUnitShiftTvDistAt`, `condUnitShiftTvDist` |
| Stein operator `𝒜` `(10:so)` & `g_z` `(10:sol)` | `nbSteinOp`, `fwdDiff`, `nbSteinSol` |
| Stein equation `(10:sess)` & identity `(10:mb)` | `nbSteinOp_nbSteinSol`, `abs_integral_nbSteinOp_nbSteinSol_eq` |
| Lemma 2.1 (`10:le2`) & `Δ g_z ≤ 0` | `abs_nbSteinSol_le`, `abs_fwdDiff_nbSteinSol_le`, `fwdDiff_nbSteinSol_nonpos` |
| Lemma 2.2 (`10:le3`) & Remark 2.1 (`10:re1`, `10:kk8`) | `abs_fwdDiff_nbSteinSol_nonuniform`, `nbNonuniformFactor`, `abs_fwdDiff_nbSteinSol_le_nonuniformFactor` |
| First & second telescoping (`10:m2`, `10:m3`, `10:m4`) | `integral_nbSteinOp_eq_first_telescope`, `sum_localDepCovCoeff_eq_zero`, `second_telescope_decomp` |
| Theorem 3.1 (`10:th1`), mean matching | `uniform_bound_locallyDependent_mean`, `nonuniform_bound_locallyDependent_mean` |
| Theorem 3.1 (`10:th1`), mean & variance matching | `uniform_bound_locallyDependent_mean_var`, `nonuniform_bound_locallyDependent_mean_var`, `uniform_bound_locallyDependent_mean_var_nonvacuous` |
| Corollary 3.1 (`10:cor2`, `10:ak15`) | `uniform_bound_locallyDependent_bernoulli`, `uniform_bound_locallyDependent_bernoulli_nonvacuous` |
| Remark 3.1(i) (`𝔼[V] < Var(V)`) | `mean_lt_variance_of_nb_match` |
| Theorem 3.2 (`10:th2`), independent sums | `uniform_bound_independent_mean`, `nonuniform_bound_independent_mean`, `uniform_bound_independent_mean_var`, `nonuniform_bound_independent_mean_var` |
| Remark 3.2(ii) (`10:ak12`), Bernoulli special case | `uniform_bound_independent_bernoulli`, `bernoulli_variance_le_mean`, `bernoulli_variance_lt_mean` |
| Remark 3.2(iii) (`10:lol`), geometric special case | `uniform_bound_independent_geometric_mean`, `uniform_bound_independent_geometric_mean_var`, `uniform_bound_independent_geometric_eq_zero`, `uniform_bound_independent_geometric_mean_var_nonvacuous` |
| Section 4 CDO loss `L(T)` `(10:ak13)` | `cdoPercentageLoss` |
| Section 4 `(8:jjj)` disproof & repair | `cdo_literal_jjj_false`, `cdo_callExpectation_eq` (see [Formalization Notes](#formalization-notes)) |
| Section 4 CDO pricing error bounds | `cdo_nb_call_error_le_of_steinOp`, `cdo_nb_call_error_le_independent`, `cdo_nb_call_error_le_locallyDependent`, `cdo_nb_call_error_le_independent_nonvacuous`, `cdo_nb_call_error_le_locallyDependent_nonvacuous` |
| Lemma A.1 (`10:po1`) & Lemma A.2 (`10:po2`) | `nbCallExpectation_le_uniform`, `nbCallExpectation_le_nonuniform`, `pochhammerTailBound_one`–`pochhammerTailBound_five` |

**Unformalized literature citations and empirical tables**: Equations `(10:ak11)`, `(10:ny)`, and `(10:lll)` recall earlier Poisson-approximation comparison bounds from Neammanee–Yonghint and Yonghint et al.; Remarks 3.1(ii) and 3.2(i) are bibliographic remarks citing Röllin, Kumar et al., and Vellaisamy et al.; Tables 1–3 (`10:tab2`, `10:tab1`, Section 4 table) display numerical bound comparisons for $n \le 75$. In Remark 3.2(iii) (`NBATCF.tex:490, 501`), the display formulas carry a harmless typographical subscript $V_2$ in place of $V_3$; the formalized theorems state the geometric sum directly.

## Verification Summary

All paper modules and `PaperLib.Probability.Distributions.DiscreteTotalVariation` compile cleanly with zero `sorry`s and pass `runLinter`, `module-system`, and axiom checks strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records statement discrepancies identified while formalizing Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function* (`arXiv:2105.07191`, compiled source `NBATCF.tex`). All counterexamples, repairs, and downstream proofs below are verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. CDO Call-Expectation Scaling Identity `(8:jjj)` (`NBATCF.tex:552`, `arXiv:2105.07191`)

### Statement Discrepancy

In Section 4 (`NBATCF.tex:546-554`), for $N$ assets with constant recovery rate $R$, default indicators $\xi_i = \mathbf{1}_{\{\tau_i \le T\}}$, total default count $V_4 = \sum_{i=1}^N \xi_i$, percentage cumulative loss
\[
  L(T) = \frac{1 - R}{N} \sum_{i=1}^N \xi_i = \frac{1 - R}{N} V_4,
\]
and tranche attachment/detachment point $z^* = \frac{1 - R}{N} z > 0$, equation `(8:jjj)` (`NBATCF.tex:552`) literally writes:
\[
  \mathbb{E}[(L(T) - z^*)^+] = \frac{1 - R}{N}\mathbb{E}[(V_4 - z^*)^+],
\]
leaving $z^*$ rather than $z$ inside the right-hand call payoff (and similarly referring to $\mathbb{E}[(V_4 - z^*)^+]$ on `NBATCF.tex:554`). Because $(c x - c z)^+ = c (x - z)^+$ for $c = (1 - R)/N \ge 0$, the rescaled strike on the right-hand side must be $z$, not $z^*$: when $R < 1$ and $(1 - R)/N \ne 1$, the literal equation `(8:jjj)` does not hold.

### Formal Disproof (`Papers.arxiv_2105_07191.cdo_literal_jjj_false`)

The theorem [`Papers.arxiv_2105_07191.cdo_literal_jjj_false`](Papers/arxiv_2105_07191/SpecialCasesAndCDO.lean) proves under standard Lean axioms that the literal equality fails even when every standing and local Section 4 hypothesis holds: with the unit-mass probability space `PUnit`, $N = 2$, $R = 1/2$, $\xi_1 = \xi_2 = 1$, $z = 1$, and $z^* = \frac{1 - R}{N} z = \frac{1}{4}$, the left-hand side evaluates to $(1/2 - 1/4)^+ = 1/4$ whereas the literal right-hand side evaluates to $\frac{1}{4}(2 - 1/4)^+ = 7/16 \ne 1/4$.

### Sharp Repair and Downstream Proofs

- **Repaired scaling identity**: [`Papers.arxiv_2105_07191.cdo_callExpectation_eq`](Papers/arxiv_2105_07191/SpecialCasesAndCDO.lean) establishes the sharp identity for all $R < 1$, $N \in \mathbb{N}$, and $z \in \mathbb{R}$:
  \[
    \mathbb{E}\bigl[\bigl(L(T) - \tfrac{1 - R}{N} z\bigr)^+\bigr] = \frac{1 - R}{N}\,\mathbb{E}[(V_4 - z)^+].
  \]
- **Downstream Section 4 pricing bounds**: Using the repaired scaling identity together with `abs_integral_nbSteinOp_nbSteinSol_eq`, Remark 3.2(ii), and Corollary 3.1, all downstream Section 4 results are proved in full in [`SpecialCasesAndCDO.lean`](Papers/arxiv_2105_07191/SpecialCasesAndCDO.lean):
  - `Papers.arxiv_2105_07191.cdo_nb_call_error_le_of_steinOp`
  - `Papers.arxiv_2105_07191.cdo_nb_call_error_le_independent`
  - `Papers.arxiv_2105_07191.cdo_nb_call_error_le_locallyDependent`
- **Joint non-vacuity witnesses**: `Papers.arxiv_2105_07191.cdo_nb_call_error_le_independent_nonvacuous` and `Papers.arxiv_2105_07191.cdo_nb_call_error_le_locallyDependent_nonvacuous` instantiate all standing and local hypotheses of the independent and locally dependent CDO bounds on concrete product Bernoulli probability spaces.

### Formalization Notes (Typographical Subscripts)

- In Remark 3.2(iii) (`NBATCF.tex:490, 501`), the display formulas write $\mathscr{A} g_z(V_2)$ instead of $\mathscr{A} g_z(V_3)$, where $V_3$ is the sum of independent geometric random variables introduced on `NBATCF.tex:488` (and $V_2$ was the Bernoulli sum in Remark 3.2(ii)). The formalized theorems in `SpecialCasesAndCDO.lean` apply directly to the geometric sum $V_3$.
- In Section 4 (`NBATCF.tex:557`), equation `(10:lll)` writes $V^*$ for the locally dependent default sum $V_4$.
