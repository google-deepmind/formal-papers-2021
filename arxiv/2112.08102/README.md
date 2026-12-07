# Formalization of `arXiv:2112.08102v2` (DRFit Double Regularization)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olof Zetterqvist, Rebecka Jörnsten, and Johan Jonasson, *"Robust Neural Network Classification via Double Regularization"* (`arXiv:2112.08102v2`, `main.tex`).

All theorems, repaired bounds, non-vacuity witnesses, and counterexamples in this formalization are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

> **Truthful Scope Notice**: While Proposition 1, Proposition 2, the label-independent mislabelling remark, the strict version of Proposition 3, Theorem 5(ii), multivariate collinearity, and Algorithm 1 invariants are sound and proved in full, **two key theoretical claims of Section 4 (Proposition 4 and Theorem 5 part (i) / half-line / `b*` recovery) are false as stated on concrete Gaussian models** satisfying every hypothesis of the paper. Their literal claims are refuted under standard Lean axioms rather than proved conditionally; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Robust Neural Network Classification via Double Regularization*
- **Author(s)**: Olof Zetterqvist, Rebecka Jörnsten, Johan Jonasson
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.08102 (`arXiv:2112.08102v2`); arXiv stat.ML (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Mathematical Coverage

All Lean declarations reside strictly inside `namespace Papers.arxiv_2112_08102` and are exported by [`Papers/arxiv_2112_08102.lean`](Papers/arxiv_2112_08102/).

| Module | Contents & Main Declarations | Source Reference (`main.tex`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2112_08102/Defs.lean) | `drfitFullObjective`, `IsClassWeightConstraint`, `drfitOptimalWeights`, `drfitCollapsedLoss`, `drfitAlgoWeightUpdate`, `logisticPopLogLik`, `drfitOneDimExpObj`, `drfitOneDimLogObj`, `drfitSymmOneDimExp`, `drfitGradKernel`, `drfitStationaryMoment`, `IsContaminatedBinarySetting`, `IsSymmetricUniquenessSetting`, `onesVec`, `gaussianNormalizedDir`, `multivariateCleanLogLik`, `multivariateDRFitExpObj`, `multivariateDRFitLogObj` | `175-220, 293-352, 385-398, 514-569, 603-627` |
| [`CollapsedLoss.lean`](Papers/arxiv_2112_08102/CollapsedLoss.lean) | **Prop 1** variational equivalence (`drfitFullObjective_drfitOptimalWeights`, `drfitFullObjective_sub_drfitOptimalWeights_eq_sum_klFun`, `isMinOn_drfitFullObjective_iff`), `Fin 2` witnesses, and **Algorithm 1** invariants (`drfitAlgoWeightUpdate_nonneg`, `sum_drfitAlgoWeightUpdate_batchClass`, `mean_drfitAlgoWeightUpdate_batchClass`) | Proposition 1 (`202-256`), Algorithm 1 (`603-627`) |
| [`OneDimLogistic.lean`](Papers/arxiv_2112_08102/OneDimLogistic.lean) | **Prop 2** (`prop_underestimate`, `existsUnique_pos_max_clean_logisticPopLogLik`), label-independent mislabelling (`label_independent_mislabelling_satisfies_iii_iv`), repaired **Prop 3** (`prop_overestimate_strict`, `prop_overestimate_exp_strict`, `drfitOneDimLogObj_monotoneOn_Ici`), `b = 1` even-density counterexample (`prop_overestimate_b_one_symmetric_counterexample`), and valid calculus lemmas (`hasDerivAt_drfitSymmOneDimExp`, `hasDerivAt_drfitStationaryMoment_b`, `drfitStationaryMoment_deriv_b_pos`) | Proposition 2 (`292-338`), Proposition 3 (`354-375`), Proposition 4 proof (`396-423`) |
| [`MultivariateGaussian.lean`](Papers/arxiv_2112_08102/MultivariateGaussian.lean) | **Thm 5(ii)** & remark (`thm_exactly_right_clean_mle_onesVec`, `thm_exactly_right_clean_mle`), Gaussian inner-product independence (`indepFun_inner_multivariateGaussian_of_inner_cov_eq_zero`), single-crossing lemma (`not_integral_drfitGradKernel_both_zero`), and collinearity of stationary points / global maximizers (`multivariateDRFit_stationary_collinear`, `multivariateDRFit_hasFDerivAt_zero_collinear`, `multivariateDRFit_isMaxOn_collinear`) | Theorem 5 (`514-569`), Equation (10) (`540-551`) |
| [`GaussianCounterexample1D.lean`](Papers/arxiv_2112_08102/GaussianCounterexample1D.lean) | 1D `N(30, 1)` Gaussian model (`ceμ₁s`, `ceμ₀s`, `ceμ₁`, `ceμ₀`, `ceμX`), `ce_isSymmetricUniquenessSetting`, `ce_clean_mle_eq_30`, and rigorous domination bounds `gaussian30_drfitSymmOneDimExp_part1`, `gaussian30_drfitSymmOneDimExp_part2` | `385-387, 478` |
| [`GaussianCounterexample.lean`](Papers/arxiv_2112_08102/GaussianCounterexample.lean) | 2D Gaussian lift, standing non-vacuity witness `nonvacuity_standing_hypotheses`, concrete `b = 1` Proposition 3 counterexample `exists_prop_overestimate_b_one_counterexample`, and formal disproofs `refute_prop_uniqueness` and `refute_thm_exactly_right_multivariate` | `354-357, 385-387, 514-524` |

### Out-of-Scope Empirical Sections

Section 6 (`main.tex:631-798`), Section 7 (`main.tex:803-832`), and the Appendix (`main.tex:838-856`) report neural-network training experiments and plots on MNIST and CIFAR-10 together with numerical observations (`main.tex:377, 576`) and contain no formal mathematical theorems, lemmas, or propositions.

## Verification Summary

Verified on `arXiv:2112.08102v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2112_08102
lake exe axioms --module Papers.arxiv_2112_08102
```

## Formalization Notes

This section documents mathematical discrepancies and counterexamples found when formalizing Olof Zetterqvist, Rebecka Jörnsten, and Johan Jonasson, *"Robust Neural Network Classification via Double Regularization"* (`arXiv:2112.08102v2`, compiled LaTeX source `main.tex`). All formalizations and counterexamples below are verified in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 1 Proof Identity Discrepancy (`main.tex:250, 252`)

- **Compiled source claim (`main.tex:252`, `arXiv:2112.08102v2`)**:
  In the proof of Proposition 1, the evaluated objective writes
  `-\alpha \sum_k n_k \log(\sum_{j \in C_k} e^{-\ell_j/\alpha}) + n_k \log(n_k) - n_k`
  (and line 250 has an index typo `e^{-\ell_j/\alpha}` in the outer `i \in C_k` sum).
- **Discrepancy**:
  The class-size offset term `n_k \log(n_k) - n_k` is missing the overall factor `\alpha` coming from `\alpha (\omega_i \log \omega_i - \omega_i)`.
- **Resolution**:
  Because `\alpha \sum_k (n_k \log n_k - n_k)` is still independent of `(\theta, \omega)`, the Proposition 1 statement (`main.tex:202-220`) holds unchanged. The exact identity with factor `\alpha` is proved in `Papers.arxiv_2112_08102.drfitFullObjective_drfitOptimalWeights`, and global variational equivalence is proved in `Papers.arxiv_2112_08102.isMinOn_drfitFullObjective_iff` (with non-vacuity and separation witnesses on `Fin 2` in `exists_isMinOn_drfitFullObjective_fin2` and `not_isClassWeightConstraint_zero_fin2`).

---

### 2. Proposition 3 Boundary Omission at `b = 1` (`main.tex:354-375`)

- **Compiled source claim (`main.tex:354-357`, `arXiv:2112.08102v2`)**:
  Assume `f_1(x) \ge f_1(-x)` and `f_0(x) \le f_0(-x)` whenever `x \ge 0`. Then `\hat{s}_w(b) = \infty` whenever `b \ge 1`.
- **Discrepancy**:
  At the boundary `b = 1`, the identity `\sigma(2sx) + \sigma(-2sx) = 1` makes the symmetrized first integral in `main.tex:370` independent of `s`. If both densities are even (`f_1(-x) = f_1(x)` and `f_0(-x) = f_0(x)` everywhere, which satisfies the weak hypotheses of Proposition 3), then `drfitOneDimLogObj` is constant in `s` (`(p_1 + p_0) \log(1/2)`), so every `s \in \mathbb{R}` is a global maximizer rather than `\hat{s}_w(1) = \infty`.
- **Counterexample & Sharp Repair**:
  - Counterexample: `Papers.arxiv_2112_08102.prop_overestimate_b_one_symmetric_counterexample` proves that for any `p_1, p_0` and any even probability densities `f_1, f_0`, `drfitOneDimLogObj p_1 p_0 μ_1 μ_0 1 s = (p_1 + p_0) * Real.log (1 / 2)` for all `s`, so every `s` attains `IsMaxOn`; `Papers.arxiv_2112_08102.exists_prop_overestimate_b_one_counterexample` exhibits an explicit standing-hypothesis model (`X_1^* \sim N(30, 1)`, `X_0^* \sim N(-30, 1)`, `p_1^* = p_0^* = 1/2`, `q_1 = q_0 = 1/2`) satisfying all of `IsContaminatedBinarySetting`, Proposition 3's density inequalities, and evenness with `drfitOneDimLogObj = \log(1/2)` everywhere at `b = 1`.
  - Repaired theorem: `Papers.arxiv_2112_08102.prop_overestimate_strict` (and `prop_overestimate_exp_strict`) proves that no finite global maximizer exists (`\hat{s}_w(b) = \infty`) whenever `b > 1`, or `b \ge 1` together with strict positive-measure asymmetry `\int_0^\infty (f_1(x) - f_1(-x)) dx > 0` or `\int_0^\infty (f_0(-x) - f_0(x)) dx > 0`.

---

### 3. Proposition 4 (`main.tex:385-387`)

- **Compiled source claim (`main.tex:385-387`, `arXiv:2112.08102v2`)**:
  Assume `X_0^* =_d -X_1^*`, `p_0^* = p_1^* = 1/2`, `f_1^*(x) > f_1^*(-x)` for all `x > 0`, and independent symmetric mislabelling with probability `q = 1 - p < 1/2` (plus the standing Section 4 hypotheses `main.tex:293-317`). Proposition 4 asserts that `\hat{s}_w(b)` is continuous and increasing on `[0, 1)`, `\lim_{b \uparrow 1} \hat{s}_w(b) = \infty`, and there exists `b^* > 1` (intended as `b^* \in (0, 1)`, cf. `main.tex:394, 473, 521`) such that `\hat{s}_w(b^*) = \hat{s}^*`. The text immediately following (`main.tex:478`) cites Gaussian `X_1^*` with positive mean as an instance covered by Proposition 4.
- **Why it fails**:
  1. For `b \ge 1`, under the strict density assumption `f_1^*(x) > f_1^*(-x)` (`x > 0`) and `q < 1/2`, Proposition 3 (`prop_overestimate_strict`) implies that no finite global maximizer exists at all, so the literal `b^* > 1` clause fails unconditionally.
  2. More fundamentally, even for `b \in (0, 1)` (the intended `\alpha^* > 1` regime), all standing and symmetry hypotheses are satisfied by the concrete Gaussian model `X_1^* \sim N(30, 1)`, `X_0^* \sim N(-30, 1)`, `p_1^* = p_0^* = 1/2`, `q = 1/50 < 1/2`. The clean logistic MLE is uniquely `\hat{s}^* = 30` (`Papers.arxiv_2112_08102.ce_clean_mle_eq_30`). However, because the noisy mixture `(49/50) N(30, 1) + (1/50) N(-30, 1)` is bimodal with a large positive mode near `30` and a small outlier mode near `-30`, the objective `drfitSymmOneDimExp` fails to be unimodal and its global maximizer jumps past `30` before reaching `30`:
     - For `b \in (0, 17/20]`, `drfitSymmOneDimExp` is strictly larger at `s = 3/2` than at `s = 30` (`gaussian30_drfitSymmOneDimExp_part1`).
     - For `b \in [17/20, 1)`, `drfitSymmOneDimExp` tends to `\int_0^\infty f_1(x) dx > drfitSymmOneDimExp(b, 30)` as `s \to \infty`, so there exists `s > 30` with strictly larger objective value (`gaussian30_drfitSymmOneDimExp_part2`).
     - At `b = 0`, `drfitOneDimLogObj` is identically `0`; in the `b \downarrow 0` noisy logistic limit, Proposition 2 (`prop_underestimate`) shows `30` is not a maximizer.
  3. In the source proof (`main.tex:403-413`), line `405` conflates `\frac{1}{2} M'_s(b, s)` with `\partial_s M(b, s)`, line `409` folds an odd integrand via `r(b, s, x) + r(b, s, -x)` instead of `r(b, s, x) - r(b, s, -x)`, and the resulting estimate (`main.tex:410`) does not enforce `M'_s(b, s) < 0` across all stationary points `M(b, s) = 0` in general, so uniqueness of stationary points and continuity of the global maximizer curve fail on this Gaussian mixture. (By contrast, the derivative identities for `drfitSymmOneDimExp` and `drfitStationaryMoment`, together with `\partial M / \partial b > 0` at stationary points `M(b, s) = 0` for `s > 0`, `b > 0`, `\mu_1 \neq \delta_0`, are valid and proved in `OneDimLogistic.lean`.)
- **Formal disproof and non-vacuity**:
  - Standing non-vacuity: `Papers.arxiv_2112_08102.nonvacuity_standing_hypotheses` verifies all hypotheses of `IsSymmetricUniquenessSetting` on `N(30, 1)` with `q = 1/50`.
  - Disproof: `Papers.arxiv_2112_08102.refute_prop_uniqueness` (with bounds from `GaussianCounterexample1D.lean`) proves under standard Lean axioms that all hypotheses hold, `30` is the unique clean MLE, `30` is not a global maximizer for any `b > 0`, no finite maximizer exists for `b \ge 1`, no selection `s_hat : (0, 1) \to \mathbb{R}` of global maximizers satisfies `\exists b^* \in (0, 1), s_hat(b^*) = 30`, `drfitOneDimLogObj` vanishes identically at `b = 0`, and `30` is not a maximizer of the `b \downarrow 0` noisy logistic limit.

---

### 4. Theorem 5 Part (i), Half-Line Curve, and `b^*` Recovery (`main.tex:514-524, 554-569`)

- **Compiled source claim (`main.tex:514-524`, `arXiv:2112.08102v2`)**:
  Under multivariate Gaussian covariates `X_1^* \sim N(\mathbf{1}, \Sigma)` with `X_0^* =_d -X_1^*`, `p_1^* = p_0^* = 1/2`, and label-independent mislabelling `q = 1 - p < 1/2`, Theorem 5 asserts that there exists an increasing function `\hat{c} : [0, 1) \to \mathbb{R}` with `\hat{c}(b) \to \infty` as `b \uparrow 1` such that:
  - `(i)` `\hat{s}(b) = \hat{c}(b) \bm{u}` where `\bm{u} = \Sigma^{-1}\mathbf{1} / \|\Sigma^{-1}\mathbf{1}\|_2`,
  - `(ii)` `\hat{s}^* = \Sigma^{-1}\mathbf{1}`,
  and that `\{\hat{s}(b)\}_{b \in [0, 1)}` is a half-line and `\exists b^* \in [0, 1)` with `\hat{s}(b^*) = \hat{s}^*` (repeated in the general-mean remark `main.tex:569`).
- **Sound vs. Negated Components**:
  - **Sound**: Part `(ii)` (`\hat{s}^* = \Sigma^{-1}\mathbf{1}` and general `\Sigma^{-1}\mu`, proved in `thm_exactly_right_clean_mle_onesVec` and `thm_exactly_right_clean_mle`) and collinearity of every critical point or global maximizer along `\bm{u}` (`multivariateDRFit_stationary_collinear`, `multivariateDRFit_hasFDerivAt_zero_collinear`, `multivariateDRFit_isMaxOn_collinear`) hold unconditionally.
  - **Negated**: At `main.tex:554`, the proof relies directly on Proposition 4 to claim that the 1D radial equation along `\bm{u}` has a unique solution `\hat{c}(b)` forming a continuous increasing half-line hitting `\hat{s}^*`. (Line `main.tex:554` also writes `\bm{u}^T \mathbf{1} = \mathbf{1}^T \Sigma^{-1} \mathbf{1}` without the norm factor `\|\Sigma^{-1}\mathbf{1}\|_2`.) On `EuclideanSpace ℝ (Fin 2)` with `\mu = onesVec (Fin 2)`, `\Sigma = (1/450) I_2`, and `q = 1/50`, the projection along `\bm{u}` reduces to the 1D `N(30, 1)` model, so for every `b \in (0, 1)`, `\hat{s}^* = 450 \cdot \mathbf{1}` fails to be a global maximizer of `multivariateDRFitLogObj` or `multivariateDRFitExpObj`, and no global-maximizer selection `c_hat b \cdot \bm{u}` satisfies `c_hat(b^*) \bm{u} = \hat{s}^*` for any `b^* \in (0, 1)`.
- **Formal disproof and non-vacuity**:
  - Standing non-vacuity: `Papers.arxiv_2112_08102.nonvacuity_standing_hypotheses` verifies `cov.PosDef`, `μ ≠ 0`, `μ₂s₁.map Neg.neg = μ₂s₀`, and `E[X₁*] = μ` on this 2D Gaussian model.
  - Disproof: `Papers.arxiv_2112_08102.refute_thm_exactly_right_multivariate` proves under standard Lean axioms that all Theorem 5 hypotheses hold, `ŝ* = 450 • onesVec (Fin 2)` uniquely maximizes `multivariateCleanLogLik`, yet for every `b \in (0, 1)`, `ŝ*` is not a global maximizer of `multivariateDRFitLogObj` or `multivariateDRFitExpObj`, no curve `c_hat b • u` of global maximizers attains `ŝ*` on `(0, 1)`, `multivariateDRFitLogObj` vanishes identically at `b = 0`, and the `b \downarrow 0` noisy logistic limit does not attain `ŝ*`.
- **Downstream results not formalized (depend on negated claims)**:
  No numbered downstream theorem, proposition, lemma, or corollary in `main.tex` depends strictly on Proposition 4 (via `Papers.arxiv_2112_08102.refute_prop_uniqueness`) or Theorem 5(i) (via `Papers.arxiv_2112_08102.refute_thm_exactly_right_multivariate`); the `b^*` recovery clause in the Remark at `main.tex:569` shares this counterexample (while its clean-MLE `ŝ* = \Sigma^{-1} \mu` and collinearity content are formalized in `MultivariateGaussian.lean`).
