# Minimization of Stochastic First-Order Oracle Complexity of Adaptive Methods for Nonconvex Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hideaki Iiduka, *"Minimization of Stochastic First-order Oracle Complexity of Adaptive Methods for Nonconvex Optimization"* (`arXiv:2112.07163v2`).

## Formalization Notes

The notes below record mathematical discrepancies between the compiled theorem/table statements and the proofs in Hideaki Iiduka, *"Minimization of Stochastic First-order Oracle Complexity of Adaptive Methods for Nonconvex Optimization"*, `arXiv:2112.07163v2` (`iiduka2021.tex`), together with compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2112_07163/ErrataCounterexamples.lean) and the sharp formulations proved in [`CriticalBatch.lean`](Papers/arxiv_2112_07163/CriticalBatch.lean) and [`BiasCorrectedPreconditioners.lean`](Papers/arxiv_2112_07163/BiasCorrectedPreconditioners.lean).

### 1. Step-Bound Inequality Direction in Theorem 3.1

- **Location**: Section 3.1 (`iiduka2021.tex`, lines 422–428) and Appendix A.2 (`iiduka2021.tex`, lines 1408–1416).
- **Note**: Theorem 3.1 states that for any step count $K_\epsilon$ satisfying $\mathrm{V}(K_\epsilon, \bm{\theta}) \leq \epsilon^2$ and $b > B/\{\epsilon^2 - (C+D)\} \geq 0$, one has $\underline{K}_\epsilon(b) \leq K_\epsilon$. However, Appendix A.2 proves the converse implication: if the upper bound satisfies $A/K + B/b + C + D \leq \epsilon^2$, then $\underline{K}_\epsilon(b) \leq K$ (which implies $\mathrm{V}(K, \bm{\theta}) \leq \epsilon^2$). Because $\mathrm{V}(K, \bm{\theta})$ can already satisfy $\mathrm{V}(K, \bm{\theta}) \leq \epsilon^2$ at a small step count $K < \underline{K}_\epsilon(b)$ while the upper bound $A/K + B/b + C + D$ still exceeds $\epsilon^2$, the inequality $\underline{K}_\epsilon(b) \leq K_\epsilon$ does not hold for arbitrary $K_\epsilon$ with $\mathrm{V}(K_\epsilon, \bm{\theta}) \leq \epsilon^2$.
- **Counterexample**: [`theorem_one_step_bound_counterexample`](Papers/arxiv_2112_07163/ErrataCounterexamples.lean) constructs the non-degenerate 1-dimensional Rademacher stochastic quadratic optimizer `witnessOptimizer` ($d = 1$, $b = 1$, $\alpha = 1/4$, $\beta = \gamma = 0$, $\mathsf{H}_k = I_1$, $\sigma^2 = 1$, $P = 1$, $H = 1$, $h_0^* = 1$) at $\bm{\theta} = (1) \in \mathcal{S}$, $\epsilon = 1$, and $K = 1$. All standing hypotheses `(S1)`–`(S3)`, `(A1)`–`(A2)`, `(L1)`–`(L2)` hold, $\mathrm{V}(1, \bm{\theta}) \leq 0 \leq 1 = \epsilon^2$, and $b = 1 > 1/7 = B/\{\epsilon^2 - (C+D)\}$, yet $\underline{K}_\epsilon(1) = 24 > 1 = K$.
- **Formalized statement**: [`theorem_one_step_iff`](Papers/arxiv_2112_07163/CriticalBatch.lean) proves the exact equivalence $A/K + B/b + C + D \leq \epsilon^2 \iff \underline{K}_\epsilon(b) \leq K$ proved in Appendix A.2, and [`theorem_one_sufficient`](Papers/arxiv_2112_07163/CriticalBatch.lean) deduces $\mathrm{V}(K, \bm{\theta}) \leq \epsilon^2$ whenever $\underline{K}_\epsilon(b) \leq K$.

### 2. Step-Bound Inequality Direction in Theorem 3.3

- **Location**: Section 3.2 (`iiduka2021.tex`, lines 527–533) and Appendix A.4 (`iiduka2021.tex`, lines 1473–1480).
- **Note**: Theorem 3.3 states that for any step count $K_{\epsilon,\delta}$ satisfying $\delta \epsilon^2 \leq \mathrm{V}(K_{\epsilon,\delta}, \bm{\theta}^*)$ and $b > F/(\delta \epsilon^2 + G) \geq 0$, one has $\overline{K}_{\epsilon,\delta}(b) \geq K_{\epsilon,\delta}$. Appendix A.4 instead proves that the lower-bound condition $E/K + F/b - G \geq \delta \epsilon^2$ is equivalent to $K \leq \overline{K}_{\epsilon,\delta}(b)$ (which guarantees $\delta \epsilon^2 \leq \mathrm{V}(K, \bm{\theta}^*)$). When $\mathrm{V}(K, \bm{\theta}^*)$ remains above $\delta \epsilon^2$ for large $K$ while the lower bound $E/K + F/b - G$ drops below $\delta \epsilon^2$, $K_{\epsilon,\delta}$ can exceed $\overline{K}_{\epsilon,\delta}(b)$.
- **Counterexample**: [`theorem_two_step_bound_counterexample`](Papers/arxiv_2112_07163/ErrataCounterexamples.lean) evaluates `witnessOptimizer` ($b = 1$, $\sigma^2 = 1$, $P = 1$, $c_1 = 1$, $c_2 = 1$, $X(\bm{\theta}^*) = 27/128$) at $\bm{\theta}^* = (0) \in \mathrm{VI}(\mathcal{S}, \nabla L)$, $\delta = 1$, $\epsilon = 3/8$, and $K = 100$. All hypotheses `(S1)`–`(S3)`, `(A1)`, `(L1)`, `(U1)`–`(U3)` hold, $\delta \epsilon^2 = 9/64 \leq 1/7 \leq \mathrm{V}(100, \bm{\theta}^*)$, and $b = 1 > 8/9 = F/(\delta \epsilon^2 + G)$, yet $\overline{K}_{\epsilon,\delta}(1) = 27 < 100 = K$.
- **Formalized statement**: [`theorem_two_step_iff`](Papers/arxiv_2112_07163/CriticalBatch.lean) proves the exact equivalence $\delta \epsilon^2 \leq E/K + F/b - G \iff K \leq \overline{K}_{\epsilon,\delta}(b)$ proved in Appendix A.4, and [`theorem_two_sufficient`](Papers/arxiv_2112_07163/CriticalBatch.lean) deduces $\delta \epsilon^2 \leq \mathrm{V}(K, \bm{\theta}^*)$ whenever $K \leq \overline{K}_{\epsilon,\delta}(b)$.

### 3. Strict Positivity and Sign Conditions on $B$ and $F$ in Theorems 3.1–3.4

- **Location**: Section 1.3 (`iiduka2021.tex`, lines 131–139), Section 3.1 (`lines 424–435, 440–455`), and Section 3.2 (`lines 529–540, 545–561`).
- **Note**:
  1. Condition `(S2)` (`line 215`) allows $\sigma^2 = 0$, which yields $B = 0$. When $B = 0$, $\underline{K}_\epsilon(b) = A/(\epsilon^2 - (C+D)) = \underline{K}_\epsilon^\star$ for all $b > 0$ (so the strict inequality $\underline{K}_\epsilon^\star < \underline{K}_\epsilon(b)$ becomes an equality), and $b_* = 0$ lies on the boundary rather than in the open interval $(B/\{\epsilon^2 - (C+D)\}, +\infty)$.
  2. Conditions `(U1)` and `(U2)` (`lines 460–462`) allow $c_1 \alpha \tilde{\gamma} < 2 c_2 \beta$ (for example, $c_1 = 0$, $c_2 = 1$, $\beta = 1/2$, $\sigma^2 > 0$), which gives $F < 0$. Then $F/(\delta \epsilon^2 + G) < 0$ (violating $F/(\delta \epsilon^2 + G) \geq 0$), $\mathrm{d}\overline{K}_{\epsilon,\delta}(b)/\mathrm{d}b = -EF/\{(\delta\epsilon^2+G)b - F\}^2 > 0$, and $\overline{K}_{\epsilon,\delta}(b)$ is strictly increasing and strictly concave with $\overline{K}_{\epsilon,\delta}(b) < \overline{K}_{\epsilon,\delta}^\star$.
- **Counterexamples**: [`theorem_one_zero_variance_equality`](Papers/arxiv_2112_07163/ErrataCounterexamples.lean) and [`theorem_two_negative_F_increasing`](Papers/arxiv_2112_07163/ErrataCounterexamples.lean) verify both boundary regimes.
- **Formalized statement**: Strict monotonicity, strict convexity, strict asymptotic inequalities, and open-domain membership of $b_*$ and $b^*$ in [`CriticalBatch.lean`](Papers/arxiv_2112_07163/CriticalBatch.lean) carry explicit `0 < B` and `0 < F` hypotheses, while non-strict forms (`theorem_one_asymp_le`, `theorem_one_antitoneOn`, `theorem_one_convexOn`, `theorem_two_asymp_le`, `theorem_two_antitoneOn`, `theorem_two_convexOn`) hold under `0 ≤ B` and `0 ≤ F`.

### 4. Bias-Correction Indexing and Monotonicity Conditions in Table 1

- **Location**: Section 2.2 (`iiduka2021.tex`, lines 276, 321–345, Table 1 ).
- **Note**:
  1. Table 1 writes the bias-corrected denominator for Adam and AdaBelief as $1 - \zeta^k$ for $k \in \mathbb{N}$ (which vanishes at $k = 0$), whereas Algorithm 1 (`line 259`) and the original Adam/AdaBelief definitions use $1 - \zeta^{k+1}$ for 0-indexed iterations $k \in \mathbb{N}$.
  2. Table 1 lists $(v_{k,i} \leq v_{k+1,i})$ for Adam and $(s_{k,i} \leq s_{k+1,i})$ for AdaBelief as sufficient for `(A1)` ($h_{k,i} \leq h_{k+1,i}$). Because $1 - \zeta^{k+1}$ strictly increases with $k$ when $\zeta \in (0, 1)$, $v_{k,i} \leq v_{k+1,i}$ alone does not imply $\bar{v}_{k,i} = v_{k,i}/(1 - \zeta^{k+1}) \leq v_{k+1,i}/(1 - \zeta^{k+2}) = \bar{v}_{k+1,i}$.
  3. Line 339 in Table 1 writes the AdaBelief recursion as $\bm{s}_k = \eta \bm{v}_{k-1} + (1 - \eta)\tilde{\bm{s}}_k$ with $\bm{v}_{k-1}$ in place of $\bm{s}_{k-1}$.
- **Counterexample**: [`table_one_adam_mono_counterexample`](Papers/arxiv_2112_07163/ErrataCounterexamples.lean) takes $\eta = 1/2$, $\zeta = 1/2$, $\bm{v}_{-1} = (1)$, and constant gradients $\bm{g}_k = (1)$, giving $v_{k,0} = 1$ for all $k$ (so $v_{0,0} \leq v_{1,0}$ holds) while $h_{0,0} = \sqrt{2} > \sqrt{4/3} = h_{1,0}$.
- **Formalized statement**: [`BiasCorrectedPreconditioners.lean`](Papers/arxiv_2112_07163/BiasCorrectedPreconditioners.lean) uses $1 - \zeta^{k+1}$ and $\bm{s}_{k-1}$, and proves `(A1)` under `ζ = 0` (`adamHDiag_mono_of_zeta_zero`, `adabeliefHDiag_mono_of_zeta_zero`) or under the exact bias-adjusted growth inequalities `v_{k,i}(1 - ζ^{k+2}) ≤ v_{k+1,i}(1 - ζ^{k+1})` and `s_{k,i}(1 - ζ^{k+2}) ≤ s_{k+1,i}(1 - ζ^{k+1})` (`adamHDiag_mono`, `adabeliefHDiag_mono`).

## Source & Attribution

- **Title**: *Minimization of Stochastic First-order Oracle Complexity of Adaptive Methods for Nonconvex Optimization*
- **Author(s)**: Hideaki Iiduka
- **Copyright**: Copyright © 2021 Hideaki Iiduka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.07163 (`arXiv:2112.07163v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, propositions, theorems, and proofs in `arXiv:2112.07163v2` (Sections 1.3, 2, 3, and Appendix A.1–A.5) are formalized in Lean 4 inside `namespace Papers.arxiv_2112_07163` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 4 and Tables 2–5 present empirical ResNet-20 / CIFAR-10 timing and accuracy benchmarks rather than mathematical statements and are outside the scope of this formalization.

Minor statement-level discrepancies between the main-text theorem displays and the Appendix proofs in `arXiv:2112.07163v2` are documented alongside compiling counterexamples and sharp amended formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2112_07163.lean`](Papers/arxiv_2112_07163/): top-level umbrella re-exporting all modules below.
- [`Defs.lean`](Papers/arxiv_2112_07163/Defs.lean): matrix-weighted inner products and norms (`weightedInner`, `weightedNormSq`), expected and empirical loss (`expectedLoss`, `empiricalLoss`), variational inequality solution set (`viSet`, bridged to `GameTheory.IsVariationalInequalitySol`), clipping and Hadamard square operators (`clip`, `hadamardSq`), Algorithm 1 (`DeepLearningOptimizer`), standing assumptions (`SatisfiesS1`, `SatisfiesS2`, `SatisfiesA1`, `SatisfiesA2`, `SatisfiesL1`, `SatisfiesL2`, `SatisfiesU1`, `SatisfiesU2`, `SatisfiesU3`), and the expected variational inequality gap `V(K, θ)` (`expectedGap`).
- [`DescentLemmas.lean`](Papers/arxiv_2112_07163/DescentLemmas.lean): one-step weighted-distance expansion (`weightedNormSq_theta_succ`), conditional-expectation unbiasedness (`integral_inner_batchGrad`), Lemma A.1 (`lemma_one`), auxiliary sums `Γ_K`, `A_K`, `B_K` (`gammaTerm`, `aTerm`, `bTerm`), Lemma A.2 (`lemma_key`), Eq. (3.1) (`expectedGap_eq_sum`), mini-batch gradient variance bound (`batchGrad_sub_gradL_norm_sq_le`, `batchGrad_norm_sq_le`), and Lemma A.3 (`lemma_bdd_momentum`, `lemma_bdd_dir`, `lemma_bdd_dir_of_init`).
- [`MainBounds.lean`](Papers/arxiv_2112_07163/MainBounds.lean): upper and lower bounds on `Γ_K`, `A_K`, and `B_K` (`gammaTerm_le`, `aTerm_le`, `bTerm_le`, `gammaTerm_ge`, `aTerm_ge`, `bTerm_ge`), Appendix Theorem A.1 (`theorem_main`, `theorem_main_of_init`), and Appendix Theorem A.2 (`theorem_main2`).
- [`CriticalBatch.lean`](Papers/arxiv_2112_07163/CriticalBatch.lean): optimizer constants (`constA`–`constG`), step-count bounds and asymptotic limits (`kLower`, `kLowerAsymp`, `kUpper`, `kUpperAsymp`), critical batch sizes `b_*` and `b^*` (`bStarLower`, `bStarUpper`), Theorem 3.1 (`theorem_one_*`), Theorem 3.2 (`theorem_one_one_*`), Theorem 3.3 (`theorem_two_*`), Theorem 3.4 (`theorem_two_one_*`), and the Section 1.3 / 3.3 fitting conditions (`bStarLower_eq_bStarUpper_iff`, `sfoMin_lower_eq_upper_iff`, `fitting_alpha_expansion`).
- [`Preconditioners.lean`](Papers/arxiv_2112_07163/Preconditioners.lean): non-bias-corrected Table 1 preconditioners—SGD and Momentum (`identityPrecondDiag`), AMSGrad (`amsgradV`, `amsgradVHat`, `amsgradHDiag`), and AMSBound (`amsboundHDiag`)—with positivity, `(A1)` monotonicity, and `(A2)` upper bounds.
- [`BiasCorrectedPreconditioners.lean`](Papers/arxiv_2112_07163/BiasCorrectedPreconditioners.lean): bias-corrected Table 1 preconditioners—Adam (`adamV`, `adamVBar`, `adamHDiag`) and AdaBelief (`adabeliefS`, `adabeliefSHat`, `adabeliefHDiag`)—with positivity, bias-adjusted `(A1)` monotonicity, and `(A2)` upper bounds.
- [`JointWitness.lean`](Papers/arxiv_2112_07163/JointWitness.lean): non-degenerate 1-dimensional Rademacher stochastic quadratic instance (`witnessOptimizer`, `σ² = 1`, `θ₀ ≠ θ⋆ = 0`, `X = 27 / 128`) jointly satisfying `(S1)`–`(S3)`, `(A1)`–`(A2)`, `(L1)`–`(L2)`, and `(U1)`–`(U3)` (`nondegenerateOptimizer_joint_satisfies`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2112_07163/ErrataCounterexamples.lean): joint satisfaction of Theorems 3.1–3.4 hypotheses (`witness_criticalBatch_joint_satisfies`) and compiling counterexamples for the compiled source discrepancies documented in `## Formalization Notes`.

## Source Correspondence

| Source Item (`iiduka2021.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1.3 & Section 3.3, Eq. (1.8) | `bStarLower_eq_bStarUpper_iff`, `sfoMin_lower_eq_upper_iff`, `fitting_alpha_expansion` |
| Section 2.1, Eqs. (2.1)–(2.3) (, ) | `expectedLoss`, `empiricalLoss`, `viSet`, `mem_viSet_iff_isVariationalInequalitySol` |
| Section 2.2, Algorithm 1 & `(S1)`–`(S3)`, `(A1)`–`(A2)` | `DeepLearningOptimizer`, `SatisfiesS1`, `SatisfiesS2`, `SatisfiesA1`, `SatisfiesA2`, `expectedGap` |
| Section 2.2, Table 1 | `identityPrecondDiag`, `amsgradHDiag`, `amsboundHDiag`, `adamHDiag`, `adabeliefHDiag` |
| Section 3, Eq. (3.1) | `DeepLearningOptimizer.expectedGap_eq_sum` |
| Section 3.1, Theorem 3.1 | `DeepLearningOptimizer.theorem_one_upper`, `theorem_one_step_iff`, `theorem_one_sufficient`, `theorem_one_asymp`, `theorem_one_antitoneOn`, `theorem_one_convexOn` |
| Section 3.1, Theorem 3.2 | `theorem_one_one_bStar_mem`, `theorem_one_one_convexOn`, `theorem_one_one_deriv`, `theorem_one_one_deriv_sign`, `theorem_one_one_min` |
| Section 3.2, Theorem 3.3 | `DeepLearningOptimizer.theorem_two_lower`, `theorem_two_step_iff`, `theorem_two_sufficient`, `theorem_two_asymp`, `theorem_two_antitoneOn`, `theorem_two_convexOn` |
| Section 3.2, Theorem 3.4 | `theorem_two_one_bStar_mem`, `theorem_two_one_convexOn`, `theorem_two_one_deriv`, `theorem_two_one_deriv_sign`, `theorem_two_one_min` |
| Appendix A.1, Lemma A.1 | `DeepLearningOptimizer.weightedNormSq_theta_succ`, `DeepLearningOptimizer.lemma_one` |
| Appendix A.1, Lemma A.2 | `DeepLearningOptimizer.gammaTerm`, `aTerm`, `bTerm`, `lemma_key` |
| Appendix A.1, Lemma A.3 | `DeepLearningOptimizer.batchGrad_norm_sq_le`, `lemma_bdd_momentum`, `lemma_bdd_dir` |
| Appendix A.1, Theorem A.1 | `DeepLearningOptimizer.gammaTerm_le`, `aTerm_le`, `bTerm_le`, `theorem_main` |
| Appendix A.1, Theorem A.2 | `DeepLearningOptimizer.gammaTerm_ge`, `aTerm_ge`, `bTerm_ge`, `theorem_main2` |
