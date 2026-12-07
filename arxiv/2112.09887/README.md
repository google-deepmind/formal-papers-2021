# Diffusion Approximation of Controlled Branching Processes Using Limit Theorems for Random Step Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
- **Authors**: Miguel González, Pedro Martín-Chávez, and Inés del Puerto
- **Title**: *Diffusion approximation of controlled branching processes using limit theorems for random step processes*
- **Source**: `arXiv:2112.09887v1` (published in *Stochastic Models* 39(1), 2023, pp. 232–248, DOI: `10.1080/15326349.2022.2066131`)

## Overview & Scope

This formalization proves every result of `arXiv:2112.09887` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- the controlled branching process model (`ControlledBranchingProcess`) with arbitrary within-generation control dependence (such as random immigration $\phi_n(k) = k + I_n$) and criticality hypotheses (A1)–(A2) (`IsCriticalCBP`);
- conditional mean and variance formulas (2)–(3), Proposition 2.1, and Lemma 2.1;
- the càdlàg random step processes $W_{n+1}, \mathcal{M}_{n+1} \in D([0, \infty), \mathbb{R})$ (`ProbabilityTheory.SkorokhodSpace ℝ`) and full verification of the three Ispány–Pap conditions `a)`, `b)`, and `c)` (`c.1)`–`c.3)`);
- Skorokhod C-tightness (via Doob's $L^2$ maximal inequality and Aldous's criterion) and Feller exponential-martingale / multivariate Laplace-transform limit identification;
- Appendix Theorem A.2 (strong existence, Yamada–Watanabe pathwise uniqueness, nonnegativity preservation for $c \ge 0$, and $C_c^\infty$ diffusion generator for Feller branching SDEs) and Lemma A.1 (extended continuous mapping theorem);
- the genuine `IsL2ItoProcess` drift-shift equivalence (SDE (9) $\leftrightarrow$ SDE (10) / SDE (7)), **Theorem 3.2** (for SDE (9)), and **Theorem 3.1** (for SDE (7)).

Note on proof strategy for Theorem 3.2: all three hypotheses `a)`, `b)`, and `c)` of the cited Appendix Theorem A.1 (Ispány & Pap 2010) are proved verbatim in `StepProcesses.lean` and `LindebergConvergence.lean`, and the functional convergence conclusion $\mathcal{M}_{n+1} \xrightarrow{\mathcal{D}} \mathcal{M}$ of Theorem 3.2 is proved directly from those verified conditions via Skorokhod C-tightness (`Tightness.lean`) and Feller exponential martingale / Laplace-transform uniqueness (`ExponentialMartingale.lean`) without axiomatizing the general Jacod–Shiryaev semimartingale limit theorem.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1–2 (eqs. (1), (4), hypotheses A1–A2) | `Papers/arxiv_2112_09887/Basic.lean` | `ControlledBranchingProcess`, `IsCriticalCBP`, `exists_nontrivial_criticalCBP` |
| Section 2, eqs. (2)–(3) | `Papers/arxiv_2112_09887/Moments.lean` | `condExp_genReal_succ_of_integrable`, `condExp_sq_sub_condExp_genReal_succ_of_integrable` |
| Section 2, Proposition 2.1 (eqs. (5)–(6)) | `Papers/arxiv_2112_09887/CriticalMoments.lean` | `integral_genReal_eq`, `exists_linear_bound_integral_condVar`, `isBigO_integral_genReal`, `isBigO_integral_genReal_sq`, `not_source_M1_bound_at_one` |
| Section 2, Lemma 2.1 | `Papers/arxiv_2112_09887/OffspringBounds.lean` | `integral_sum_sq_indicator_leaveOneOut_le`, `integral_sq_offDiagOffspringSum_eq` |
| Section 3, eqs. (8), (12)–(15), Conditions (i)–(ii) (`a)`, `b)`) | `Papers/arxiv_2112_09887/StepProcesses.lean` | `rescaledStepProcess`, `martingaleStepProcess`, `tendstoInMeasure_sup_condExp_martingaleStep_drift`, `tendstoInMeasure_sup_condVar_sub_integral` |
| Section 3, Condition (iii) setup & substep `c.3)` | `Papers/arxiv_2112_09887/LindebergCondition.lean` | `randomCenteredOffspringSum`, `martingaleDiff_sq_indicator_le`, `tendsto_integral_sq_centeredOffspring_indicator_zero`, `tendstoInMeasure_condExp_control_sub_sq` |
| Section 3, substeps `c.1)` & `c.2)` pointwise bounds | `Papers/arxiv_2112_09887/LindebergBounds.lean` | `lindebergDiagTerm_le`, `abs_lindebergOffDiagTerm_le`, `lindebergControlTailTerm_le` |
| Section 3, eqs. (16)–(17), Condition (iii) (`c)`) | `Papers/arxiv_2112_09887/LindebergConvergence.lean` | `tendsto_expectation_lindebergDiagTerm_sum`, `tendsto_expectation_lindebergOffDiagTerm_sum`, `tendsto_expectation_lindebergControlTailTerm_sum`, `tendstoInMeasure_lindebergCondition` |
| Section 3, C-tightness of $\mathcal{M}_{n+1}$ and $W_{n+1}$ in $D([0,\infty), \mathbb{R})$ | `Papers/arxiv_2112_09887/Tightness.lean` | `martingale_martingaleSum`, `isTightMeasureSet_martingaleStepProcess`, `isTightMeasureSet_rescaledStepProcess`, `ae_continuous_nonneg_zero_of_tendsto_rescaledStepProcess` |
| Section 3, Feller exponential martingale limit identification | `Papers/arxiv_2112_09887/ExponentialMartingale.lean` | `tendsto_integral_fellerExpMartingale_diff`, `fellerExpIdentity_of_tendsto_rescaledStepProcess`, `tendstoInDistribution_rescaledStepProcess_of_fellerExpIdentity`, `tendstoInDistribution_martingaleStepProcess_of_fellerExpIdentity` |
| Section 3 & Appendix: Theorems 3.1, 3.2, A.2 & Lemma A.1 | `Papers/arxiv_2112_09887/DiffusionLimit.lean` | `extendedContinuousMapping`, `fellerBranchingSDE_existsUnique`, `fellerBranchingSDE_ae_nonneg_and_generator`, `not_fellerBranchingSDE_ae_nonneg_of_neg_drift`, `isFellerBranchingSDE_martingale_iff`, `existsUnique_martingaleSDE`, `eq_map_psiLimit_martingaleSDE`, `theorem_3_2`, `theorem_3_2_exists`, `theorem_3_1`, `theorem_3_1_exists` |
| Root export | `Papers/arxiv_2112_09887.lean` | Re-exports all paper modules under `Papers.arxiv_2112_09887` |

## Formalization Notes

1. **Constant $M_1$ in the Proof of Proposition 2.1 (eq. (6), Section 2, `main.tex`, lines 183–186, `arXiv:2112.09887`)**:
   - **Note**: In the proof of Proposition 2.1, the source defines
     $$M_1 = 3\max\bigl\{m^{-1}\sigma^2 E[Z_0],\ C m^2 E[Z_0],\ m^2 \nu^2(0)\bigr\}, \qquad M_2 = 2\max\bigl\{m^{-1}\sigma^2 \alpha,\ m^2 C \alpha\bigr\}$$
     and states in eq. (6) that $E[\mathrm{Var}[Z_k \mid \mathcal{F}_{k-1}]] \le M_1 + M_2(k - 1)$ for $k \ge 1$. However, at $k = 1$ the left-hand side equals $m^{-1}\sigma^2 (E[Z_0] + \alpha) + m^2 E[\nu^2(Z_0)]$. When $Z_0 = 0$ almost surely and $\nu^2(0) = 0$ while $m = 1$, $\sigma^2 > 0$, and $\alpha > 0$ (all consistent with hypotheses (A1) and (A2)), the formula above yields $M_1 + M_2(1 - 1) = 0 < m^{-1}\sigma^2 \alpha = E[\mathrm{Var}[Z_1 \mid \mathcal{F}_0]]$.
   - **Formalized Counterexample & Amended Statement**: In `Papers/arxiv_2112_09887/CriticalMoments.lean`, `IsCriticalCBP.not_source_M1_bound_at_one` instantiates a genuine `Measure.infinitePi` critical controlled branching process with $Z_0 = 0$, $\nu^2(0) = 0$, $m = 1$, $\sigma^2 = 1$, and $\alpha = 1$, showing that the source's formula for $M_1$ fails at $k = 1$. Replacing the first entry of $\max$ in $M_1$ by $m^{-1}\sigma^2 (E[Z_0] + \alpha)$, `IsCriticalCBP.exists_linear_bound_integral_condVar` proves the sharp bound $E[\mathrm{Var}[Z_k \mid \mathcal{F}_{k-1}]] \le M_1 + M_2(k - 1)$ for all $k \ge 1$.

2. **Nonnegativity Hypothesis $c \ge 0$ in Theorem A.2 (Appendix, `main.tex`, lines 538–547, `arXiv:2112.09887`)**:
   - **Note**: Theorem A.2 states for real constants $a > 0$ and $b, c \in \mathbb{R}$ that the SDE $\mathrm{d}X(t) = (b X(t) + c)\,\mathrm{d}t + \sqrt{2 a X(t)^+}\,\mathrm{d}\mathcal{W}_t$ has a pathwise unique strong solution for all $x \in \mathbb{R}$, and asserts *"Moreover if $x \ge 0$, then $X(t)^{(x)} \ge 0$ almost surely for all $t \ge 0$,"* introducing the hypothesis $c \ge 0$ only in the following sentence for the diffusion generator. When $c < 0$ and $b = 0$, the deterministic path $X(t) = c t$ solves the SDE with $X(0) = 0 \ge 0$ (since $X(t)^+ = 0$ for all $t \ge 0$) yet satisfies $X(t) < 0$ for all $t > 0$.
   - **Formalized Counterexample & Amended Statement**: In `Papers/arxiv_2112_09887/DiffusionLimit.lean`, `not_fellerBranchingSDE_ae_nonneg_of_neg_drift` proves that for any $a > 0$ and $c < 0$ there is a solution starting at $0$ that fails to stay nonnegative, while `fellerBranchingSDE_ae_nonneg_and_generator` proves both almost-sure nonnegativity and the diffusion generator identity under $a > 0$, $c \ge 0$, and $x \ge 0$. In the main results (Theorems 3.1 and 3.2), $c = \alpha > 0$, so this hypothesis holds automatically.

## Source & Attribution

- **Title**: *Diffusion approximation of controlled branching processes using limit theorems for random step processes*
- **Authors / Creators**: Miguel González, Pedro Martín-Chávez, and Inés del Puerto
- **Retained Copyright Notice**: Copyright © 2021 the author(s), retained under the license.
- **Source**: [https://arxiv.org/abs/2112.09887](https://arxiv.org/abs/2112.09887) (`arXiv:2112.09887`; published in *Stochastic Models* 39(1), 2023, pp. 232–248, DOI: [https://doi.org/10.1080/15326349.2022.2066131](https://doi.org/10.1080/15326349.2022.2066131))
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2112_09887/` and `Papers/arxiv_2112_09887.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is implied.
