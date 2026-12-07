# Formalization of *Optimal Binary Classification Beyond Accuracy* (`arXiv:2107.01777`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the mathematical definitions, theorems, lemmas, corollaries, and
analytical examples in Shashank Singh and Justin Khim, *Optimal Binary Classification Beyond
Accuracy* (`arXiv:2107.01777`).

## Source & Attribution

- **Title**: *Optimal Binary Classification Beyond Accuracy*
- **Author(s)**: Shashank Singh, Justin Khim
- **Copyright**: Copyright © 2021 Shashank Singh, Justin Khim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.01777 (`arXiv:2107.01777`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, lemma, corollary, example, and counterexample in `Papers/arxiv_2107_01777/` is
  proved with zero `sorry`s entirely under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture
  hypotheses.
- Formalized against the NeurIPS 2022 camera-ready LaTeX source staged in
  `arXiv:2107.01777` (`arXiv:2107.01777`, updated 2022-09-26; initial arXiv
  preprint `arXiv:2107.01777v3`, 2021-07-04).
- All declarations live inside `namespace Papers.arxiv_2107_01777` and are re-exported from the
  umbrella module `Papers/arxiv_2107_01777.lean`.
- Seven mathematical discrepancies in the compiled LaTeX source (`main.tex` and `appendix.tex`)
  were identified, disproved with explicit counterexamples, and sharply repaired; see
  [Formalization Notes](#formalization-notes).
- Figure 1 (`figs/threshold_plot.pdf`, `main.tex:348-353`) illustrates the piecewise-constant
  threshold functions `bayesClassifier` and `rtcScore`. Non-theorem empirical content —
  specifically the Python/`scikit-learn` Monte Carlo plots in `figs/stochastic_thresholding.pdf`
  and `figs/example_17.pdf` (`main.tex:582-599`) and the Kaggle credit-card fraud case study in
  Appendices E–F (`figs/f1_over_imbalance_ratio.pdf`, `figs/f1_over_k.pdf`) — is outside the
  scope of formal proof, whereas every mathematical claim in Experiments 1–2
  (`main.tex:554-579`) and the threshold-sweep optimality argument of Appendix D
  (`appendix.tex:864-907`) is formalized in `Experiments.lean`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2107_01777.lean` | Umbrella re-exporting all 14 leaf modules |
| `Papers/arxiv_2107_01777/Defs.lean` | `StochasticClassifier`, `ConfusionMatrix` (with $\ell_\infty$ metric and compactness), `IsCMM`, `confusionMatrixOf`, `rtcScore`, `rtc`, `bayesClassifier` (Definitions 1–2) |
| `Papers/arxiv_2107_01777/GeneralizedBayes.lean` | Appendix A variational lemmas (`regression_based_classifier`, `cmm_neyman_pearson_equivalence`, `exists_mem_Icc_measure_Ioo_pos`, `exists_mem_Icc_measure_Ioc_pos`, `exists_subsets_inf_gt_sup_of_essSup_gt_essInf`, `exists_rtc_opt_of_Icc`, `exists_stochastic_threshold_sol_of_opt`; Lemmas 18–22), Erratum 1 counterexample, and Theorem 3 (`generalized_bayes_optimality`, `generalized_bayes_argmax`) |
| `Papers/arxiv_2107_01777/NecessityAndAUROC.lean` | Example 4 (`stochasticity_necessary_example`) and Appendix A.1 ROC/AUROC optimality (`rocCurve`, `rocCurve_maximized_by_true_reg`, `auroc`, `auroc_maximized_by_true_reg`) |
| `Papers/arxiv_2107_01777/EstimationError.lean` | `sampleMeasure`, `empiricalConfusionMatrix`, `stochasticGrowthFunction` (Definition 23), RTC growth function (`stochasticGrowthFunction_rtc_le`, `stochasticGrowthFunction_rtc_eq`; Example 24), Erratum 2 symmetrization counterexample and repairs (`symmetrization_of_quantile`, `symmetrization_of_variance`; Lemma 25), and `estimation_error_general` (Lemma 6) |
| `Papers/arxiv_2107_01777/RelativeGuarantees.lean` | Lemma 5 (`approximation_error`), Lemma 6 (`estimation_error_rtc_event`, `estimation_error_rtc`), Tsybakov margin condition (`HasTsybakovMargin`; Definition 7), RTC range compactness (`isCompact_rtc_confusionMatrix_range`), and Corollary 8 (`cmm_error_decomposition`, `cmm_bayes_error_decomposition`, local variants) |
| `Papers/arxiv_2107_01777/CMMLipschitz.lean` | Appendix B.1 CMM Lipschitz constants and excess-risk bounds for weighted accuracy (Example 26, including Erratum 3 counterexample and sharp $L_M = 1$), recall (`recallMeasure`; Example 27), and $F_\beta$ score (`fBetaMeasure`; Example 28), plus multiplicative Chernoff lower-tail bound for empirical positive rate |
| `Papers/arxiv_2107_01777/KNNDefs.lean` | $k$-NN permutation, index set, regressor (`knnRegressor`), smooth mean (`knnSmoothMean`), Uniform Class Imbalance (`IsUniformClassImbalance`, `HasAsymptoticUCI`), `coveringNumber`, `ballShatteringCoeff`, `IsDenseCovariates`, `IsHolderReg` (Definitions 9–12, Assumptions 13–14), and combinatorics/measurability of $k$-NN index sets |
| `Papers/arxiv_2107_01777/KNNBiasVariance.lean` | Conditional Bernoulli kernel (`knnSampleMeasure`), uniform smoothing bias bound (`knn_bias_uniform_bound`), conditional Bernstein bounds (`knn_fixed_subset_bernstein`, `knn_variance_finset_union_bound`, `knn_variance_conditional_bound`), and quadratic inversion |
| `Papers/arxiv_2107_01777/KNNTieErratum.lean` | Erratum 4 counterexamples to $|\Sigma| \le S(n)$ under arbitrary tie-breaking (`erratum_knn_shattering_arbitrary_tie_breaking`) and deterministic distance-then-index tie-breaking (`erratum_knn_shattering_deterministic_tie_breaking`) |
| `Papers/arxiv_2107_01777/KNNUniformUpper.lean` | Theorem 15 finite-sample uniform error bounds (`knn_uniform_error_bound_ballRealizable`, `knn_uniform_error_bound`) and asymptotic rates (`knn_uniform_rate_small_r`, `knn_uniform_rate_large_r`) |
| `Papers/arxiv_2107_01777/BumpGrid.lean` | Unit cube `[0, 1]^d` uniform measure, smooth bump grid (`stdBump`, `bumpGrid`), Bernoulli joint laws, and KL divergence bounds (`klDiv_jointLawIID_bump_le`) |
| `Papers/arxiv_2107_01777/KNNUniformLower.lean` | Erratum 6 Fano counterexample (`tsybakov_fano_counterexample`) and repaired Fano lemma (`tsybakov_fano`; Lemma 30), plus Theorem 17 minimax lower bound (`uniform_error_lower_bound`, `uniform_error_lower_bound_real`, `uniform_error_lower_bound_nonvacuous`) |
| `Papers/arxiv_2107_01777/KNNEuclideanManifold.lean` | Euclidean open-ball VC dimension via Radon's theorem (`hasVCDimLe_openBallClass_euclidean`), shattering bound $S(n) \le 2n^{D+1}+2$, covering numbers of $[0, 1]^d$ and Lipschitz images, Erratum 5 counterexample (`erratum_implicit_manifold_covering_counterexample`), Corollary 16 (`knn_uniform_rate_euclidean_ac`), Corollary 29 (`knn_uniform_rate_implicit_manifold`), and non-vacuity witness |
| `Papers/arxiv_2107_01777/Experiments.lean` | Experiment 1 optimality, deterministic RTC ceiling, and Erratum 7 counterexample (`erratum_exp1_deterministic_classifier_exceeds_one_sixth`); Experiment 2 UCI contrast and $k$-NN inconsistency at $0$ (`exp2_eta2_knn_inconsistent_at_zero`); Appendix D $O(n \log n)$ lexicographic threshold sweep exactness (`exists_empirical_rtc_opt_among_n_plus_one_candidates`) |

## Paper-to-Lean Result Index

| Paper Result | Location | Lean Declaration (`Papers.arxiv_2107_01777.*`) |
| --- | --- | --- |
| Def. 1 (CMM) | `main.tex:295-312` | `ConfusionMatrix`, `IsCMM` |
| Def. 2 (RTC) | `main.tex:319-325` | `rtcScore`, `rtc` |
| Thm. 3 (`thm:generalized_bayes`) | `main.tex:327-330` | `generalized_bayes_optimality`, `generalized_bayes_argmax` |
| Ex. 4 (`example:stochasticity_necessary`) | `main.tex:363-368` | `stochasticity_necessary_example` |
| Lem. 5 (`lemma:approximation_error`) | `main.tex:382-387` | `approximation_error` |
| Lem. 6 (`lemma:estimation_error`) | `main.tex:393-398` | `estimation_error_rtc_event`, `estimation_error_rtc` |
| Def. 7 (Tsybakov Margin Condition) | `main.tex:404-406` | `HasTsybakovMargin` |
| Cor. 8 (`corr:CMM_error_decomposition`) | `main.tex:411-424` | `cmm_error_decomposition`, `cmm_bayes_error_decomposition` |
| Defs. 9–12 ($k$NN Regressor, UCI, $N(\epsilon)$, $S(n)$) | `main.tex:433-477` | `knnRegressor`, `IsUniformClassImbalance`, `coveringNumber`, `ballShatteringCoeff` |
| Assumps. 13–14 (Dense Covariates, Hölder) | `main.tex:481-491` | `IsDenseCovariates`, `IsHolderReg` |
| Thm. 15 (`thm:unif_convergence`) | `main.tex:494-513` | `knn_uniform_error_bound_ballRealizable`, `knn_uniform_error_bound`, `knn_uniform_rate_small_r`, `knn_uniform_rate_large_r` |
| Cor. 16 (`corrollary:euclidean_AC_uniform_rate`) | `main.tex:522-531` | `knn_uniform_rate_euclidean_ac`, `knn_uniform_rate_euclidean_ac_withDensity` |
| Thm. 17 (`theorem:UniformErrorLowerBound`) | `main.tex:535-541` | `uniform_error_lower_bound`, `uniform_error_lower_bound_real` |
| Experiments 1–2 mathematical claims | `main.tex:554-579` | `exp1_cmm_le_opt`, `exp1_stochastic_rtc_achieves_opt`, `exp1_deterministic_rtc_le_one_sixth`, `exp2_overall_imbalance_eq`, `exp2_eta1_uci`, `exp2_eta2_no_nontrivial_uci`, `exp2_eta2_knn_inconsistent_at_zero` |
| App. A Lems. 18–22 & AUROC | `appendix.tex:16-403` | `regression_based_classifier`, `cmm_neyman_pearson_equivalence`, `exists_mem_Icc_measure_Ioo_pos`, `exists_subsets_inf_gt_sup_of_essSup_gt_essInf`, `exists_rtc_opt_of_Icc`, `auroc_maximized_by_true_reg` |
| App. B Def. 23, Ex. 24, Lem. 25, Exs. 26–28 | `appendix.tex:437-602` | `stochasticGrowthFunction_rtc_eq`, `symmetrization_of_quantile`, `estimation_error_general`, `weightedAccuracy_lipschitz_one`, `recall_bayes_error_decomposition`, `fBeta_bayes_error_decomposition` |
| App. C Cor. 29 (Implicit Manifold) & Lem. 30 (Fano) | `appendix.tex:776-800` | `knn_uniform_rate_implicit_manifold`, `tsybakov_fano` |
| App. D Threshold Sweep Optimality (Alg. 1) | `appendix.tex:864-907` | `sweepConfusionMatrix_succ`, `empiricalConfusionMatrix_rtc_range_ncard_le`, `exists_empirical_rtc_opt_among_n_plus_one_candidates` |

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source of
Shashank Singh and Justin Khim, *Optimal Binary Classification Beyond Accuracy*
(`arXiv:2107.01777`, NeurIPS 2022 camera-ready revision updated 2022-09-26; initial preprint
`arXiv:2107.01777v3`, 2021-07-04; staged from `main.tex` and
`appendix.tex`). Each entry cites the exact compiled location, summarizes the counterexample proved
in Lean 4 under the paper's standing assumptions, and points to the sharp repaired theorem
formalized in `Papers/arxiv_2107_01777/`.

1. **Positive-measure open left interval (`appendix.tex:225-233`, Lemma 20, `lemma:positive_measure_interval`)**
   - **Compiled claim**: For any measure $\mu$ on $[0, 1]$ with $\mu([0, 1]) > 0$, there exists
     $z \in \mathbb{R}$ such that $\mu((z - \epsilon, z)) > 0$ for every $\epsilon > 0$.
   - **Counterexample**: For $\mu = \delta_1$ (the Dirac point mass at $1$), $\mu([0, 1]) = 1 > 0$,
     yet for every $z \in \mathbb{R}$ there exists $\epsilon > 0$ with $1 \notin (z - \epsilon, z)$
     (take $\epsilon = 1$ if $z \le 1$, and $\epsilon = (z - 1)/2$ if $z > 1$), giving
     $\mu((z - \epsilon, z)) = 0$. Formalized in
     `Papers.arxiv_2107_01777.positive_measure_interval_counterexample`
     (`Papers/arxiv_2107_01777/GeneralizedBayes.lean`).
   - **Repair**: The claim holds for symmetric open neighborhoods $(z - \epsilon, z + \epsilon)$
     (`exists_mem_Icc_measure_Ioo_pos`) and for half-open intervals $(z - \epsilon, z]$
     (`exists_mem_Icc_measure_Ioc_pos`), both proved in
     `Papers/arxiv_2107_01777/GeneralizedBayes.lean`. Theorem 3 (`thm:generalized_bayes`) holds
     unconditionally using the repaired lemma.

2. **Unconditional symmetrization inequality (`appendix.tex:467-472`, Lemma 25, `lemma:symmetrization`)**
   - **Compiled claim**: For independent identically distributed $X, X'$ and a family $\mathcal{F}$
     of functions,
     $$\mathbb{P}\!\left[\sup_{f \in \mathcal{F}} (f(X) - \mathbb{E}[f(X)]) > \epsilon\right] \le 2\,\mathbb{P}\!\left[\sup_{f \in \mathcal{F}} (f(X) - f(X')) > \epsilon/2\right]$$
     is stated without the quantile/variance side condition of Lemma 2 in Bousquet (2003).
   - **Counterexample**: For $X \sim \mathrm{Bernoulli}(3/4)$, $\mathcal{F} = \{\mathbf{1}_{\{1\}}\}$,
     and $\epsilon = 1/8$, the left-hand side equals $3/4$, whereas the right-hand side equals
     $2 \cdot (3/4)(1/4) = 3/8 < 3/4$. Formalized in
     `Papers.arxiv_2107_01777.symmetrization_counterexample`
     (`Papers/arxiv_2107_01777/EstimationError.lean`).
   - **Repair**: Under the quantile condition $\inf_{f \in \mathcal{F}} \mathbb{P}[f(X') - \mathbb{E}[f(X')] \le \epsilon/2] \ge 1/2$
     (`symmetrization_of_quantile`), or the sufficient variance condition
     $\sup_{f \in \mathcal{F}} \mathrm{Var}(f(X)) \le \epsilon^2 / 8$ (`symmetrization_of_variance`),
     the inequality holds as stated; Lemma 6 (`lemma:estimation_error`) and Corollary 8
     (`corr:CMM_error_decomposition`) follow unconditionally.

3. **Lipschitz constant of $w$-weighted accuracy (`appendix.tex:572-574`, Example 26)**
   - **Compiled claim**: For $w \in (0, 1)$, $M(C) = (1 - w)\,\mathrm{TP} + w\,\mathrm{TN}$ is stated
     to be Lipschitz continuous with respect to the $\ell_\infty$ metric on $\mathcal{C}$ with
     constant $L_M = \max\{w, 1 - w\}$.
   - **Counterexample**: For every $w \in (0, 1)$, taking $X \sim \mathrm{Uniform}(\{\mathrm{false}, \mathrm{true}\})$
     and $\eta(b) = \mathbf{1}_{\{b = \mathrm{true}\}}$ with the all-correct and all-incorrect
     classifiers gives $C_1 = (\mathrm{TN}=1/2, \mathrm{FP}=0, \mathrm{FN}=0, \mathrm{TP}=1/2)$ and
     $C_2 = (\mathrm{TN}=0, \mathrm{FP}=1/2, \mathrm{FN}=1/2, \mathrm{TP}=0)$, which satisfy
     $\|C_1 - C_2\|_\infty = 1/2$ and
     $|M(C_1) - M(C_2)| = (1 - w)(1/2) + w(1/2) = 1/2 = \|C_1 - C_2\|_\infty > \max\{w, 1 - w\} \|C_1 - C_2\|_\infty$.
     Formalized in `Papers.arxiv_2107_01777.weightedAccuracy_lipschitz_counterexample`
     (`Papers/arxiv_2107_01777/CMMLipschitz.lean`).
   - **Repair**: The sharp $\ell_\infty$ Lipschitz constant for every $w \in [0, 1]$ is
     $L_M = (1 - w) + w = 1$, proved in `weightedAccuracy_lipschitz_one` together with the
     resulting excess-risk decompositions `weightedAccuracy_error_decomposition` and
     `weightedAccuracy_bayes_error_decomposition` (`Papers/arxiv_2107_01777/CMMLipschitz.lean`).

4. **Cardinality bound $|\Sigma| \le S(n)$ on $k$NN index sets (`appendix.tex:722`, proof of Theorem 15, `thm:unif_convergence`)**
   - **Compiled claim**: Without specifying tie-breaking in the definition of $\sigma(x)$
     (`main.tex:434-446`), the proof of Theorem 15 asserts that the collection $\Sigma$ of realized
     $k$-nearest neighbor index sets satisfies $|\Sigma| \le S(n)$, where $S(n)$ is the shattering
     coefficient of open balls.
   - **Counterexamples**:
     - Under arbitrary valid tie-breaking, on the compact metric space $[0, 1]$ with $n = 7$
       duplicate sample points and $k = 3$, valid orderings realize all $\binom{7}{3} = 35$ index
       triples while $S(7) \le 29$. Formalized in
       `Papers.arxiv_2107_01777.erratum_knn_shattering_arbitrary_tie_breaking`
       (`Papers/arxiv_2107_01777/KNNTieErratum.lean`).
     - Even under deterministic distance-then-index tie-breaking with distinct sample points, on
       the explicit finite $\{0, 2, 3, 4\}$-valued metric space `KnnTieMetric 13` with $n = 26$ and
       $k = 2$, deterministic tie-breaking realizes at least $13^2 = 169$ distinct $2$-NN index sets
       while $S(26) \le 158$. Formalized in
       `Papers.arxiv_2107_01777.erratum_knn_shattering_deterministic_tie_breaking`
       (`Papers/arxiv_2107_01777/KNNTieErratum.lean`).
   - **Repair**: When $k$-NN index sets are almost surely open-ball realizable (for example, under
     continuous covariate densities in Euclidean space where distance ties have probability $0$),
     $|\Sigma| \le S(n)$ and the exact $2S(n)/\delta$ bound holds (`knn_uniform_error_bound_ballRealizable`).
     Unconditionally for every pseudometric space under deterministic distance-then-index
     tie-breaking, every $k$-NN index set is determined by a nested pair of open-ball traces, giving
     $|\Sigma| \le S(n)^2$ (`card_knnImage_le_ballShatteringCoeff_sq`) and the $2S(n)^2/\delta$
     bound (`knn_uniform_error_bound`), which preserves all asymptotic rates of Theorem 15
     (`knn_uniform_rate_small_r`, `knn_uniform_rate_large_r`).

5. **Covering number bound $N(\epsilon) \le (2/\epsilon)^d$ in Corollary 29, Implicit Manifold Case (`appendix.tex:776-782`)**
   - **Compiled claim**: For $Z$ on $[0, 1]^d$ and an arbitrary Lipschitz map $T : [0, 1]^d \to \mathbb{R}^D$
     with $X = T(Z)$, Corollary 29 states $N(\epsilon) \le (2/\epsilon)^d$ without dependence on
     the Lipschitz constant $L_T$ of $T$ (or dimension factor $\sqrt{d}$).
   - **Counterexample**: For $d = D = 1$, the $10$-Lipschitz map $T(z) = 10z$ on $[0, 1]$ has image
     $[0, 10]$; at $\epsilon = 1$, covering $[0, 10]$ by open balls of radius $1$ requires at least
     $6$ balls, whereas $(2/1)^1 = 2 < 6$. Formalized in
     `Papers.arxiv_2107_01777.erratum_implicit_manifold_covering_counterexample`
     (`Papers/arxiv_2107_01777/KNNEuclideanManifold.lean`).
   - **Repair**: For any $L_T$-Lipschitz map $T : [0, 1]^d \to \mathbb{R}^D$ and $\epsilon > 0$,
     $N(\epsilon) \le (\lfloor L_T \sqrt{d} / (2\epsilon) \rfloor + 1)^d$
     (`coveringNumber_lipschitz_image_le`), which still grows polynomially in $1/\epsilon$ with
     exponent $d$ and yields the exact stated asymptotic rate
     $O_P(((\log n)/n)^{\alpha/(2\alpha+d)} r^{(\alpha+d)/(2\alpha+d)})$ in
     `knn_uniform_rate_implicit_manifold` (`Papers/arxiv_2107_01777/KNNEuclideanManifold.lean`).

6. **Missing pairwise separation and $|T| \ge 2$ in Fano's lemma (`appendix.tex:789-800`, Lemma 30, `thm:tsybakov_fano`)**
   - **Compiled claim**: The simplified form of Tsybakov's Theorem 2.5 assumes only
     $\sup_{P \in T} D_{\mathrm{KL}}(P, P_0) \le (\log |T|)/16$ and lower-bounds the minimax risk
     at separation $\frac{1}{2} \inf_{P \in T} \rho(P, P_0)$, omitting pairwise separation among
     elements of $T$ and the cardinality condition $|T| \ge 2$.
   - **Counterexample**: On `Bool` with total-variation distance $\rho$, taking
     $P_0 = \mathrm{Bernoulli}(1/10)$ and $T = \{\mathrm{Bernoulli}(9/10 + j / (100 \cdot 2^{64})) : j < 2^{64}\}$
     satisfies $|T| = 2^{64} \ge 2$, $\sup_{P \in T} D_{\mathrm{KL}}(P, P_0) \le (\log |T|)/16$,
     and $\inf_{P \in T} \rho(P, P_0) = 4/5$, yet the single-sample estimator mapping `true` to
     $\mathrm{Bernoulli}(9/10)$ and `false` to $P_0$ has risk at most $1/10 < 1/8$ for every
     $P \in \{P_0\} \cup T$. Formalized in
     `Papers.arxiv_2107_01777.tsybakov_fano_counterexample`
     (`Papers/arxiv_2107_01777/KNNUniformLower.lean`).
   - **Repair**: Requiring $|T| \ge 2$ and pairwise $2s$-separation across $\{P_0\} \cup T$ yields
     the sharp Fano lower bound (`tsybakov_fano_exists`, `tsybakov_fano`), from which Theorem 17
     (`theorem:UniformErrorLowerBound`) follows in `uniform_error_lower_bound`
     (`Papers/arxiv_2107_01777/KNNUniformLower.lean`).

7. **Deterministic classifier ceiling in Experiment 1 (`main.tex:566`)**
   - **Compiled claim**: For $X \sim \mathrm{Uniform}([0, 1])$,
     $\eta(x) = \frac{1}{2}\mathbf{1}_{[1/3, 2/3)}(x) + \mathbf{1}_{[2/3, 1]}(x)$, and
     $M(C) = \mathrm{TP} \cdot \mathrm{TN}$, the text states that the optimal value
     $M(C) = (5/12)^2 = 25/144$ is achievable only by a stochastic classifier, whereas deterministic
     classifiers achieve at most $M(C) = 1/6 < 25/144$.
   - **Counterexample**: The deterministic (non-RTC) classifier
     $\hat Y(x) = \mathbf{1}_{[1/3, 1/2) \cup [2/3, 1]}(x)$ splits the plateau $[1/3, 2/3)$ in half
     and achieves $\mathrm{TP} = \mathrm{TN} = 5/12$, hence $M(C_{\hat Y}) = 25/144 > 1/6$.
     Formalized in `Papers.arxiv_2107_01777.erratum_exp1_deterministic_classifier_exceeds_one_sixth`
     (`Papers/arxiv_2107_01777/Experiments.lean`).
   - **Repair**: The ceiling $M(C) \le 1/6$ holds sharply over all **deterministic RTCs**
     (`exp1_deterministic_rtc_le_one_sixth`, `exp1_deterministic_rtc_achieves_one_sixth`), while the
     stochastic RTC with $(p, t) = (1/2, 1/2)$ attains the global optimum $25/144$
     (`exp1_cmm_le_opt`, `exp1_stochastic_rtc_achieves_opt`) in
     `Papers/arxiv_2107_01777/Experiments.lean`.
