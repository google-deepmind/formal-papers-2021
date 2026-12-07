# Privacy-Utility Trade-Offs Against Limited Adversaries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical discrepancies (each with a compiling Lean 4 counterexample
on canonical types satisfying all standing assumptions of the paper, together with a proved amended
statement) and one local hypothesis strengthening identified while formalizing the compiled LaTeX
source (`main.tex`, `arXiv:2106.14643v1`) of Xiaoming Duan, Zhe Xu, Rui Yan, and Ufuk Topcu,
*"Privacy-Utility Trade-Offs Against Limited Adversaries"*.

---

### 1. Miscomputed Prior Costs and Leakage Sign in Table 1 (Section 4.1)

#### Source Location
`arXiv:2106.14643v1`, Section 4.1, Example 1, Table 1 (`main.tex`, lines 520–580).

#### Note
For the true distribution $p_{X,Y} = \begin{pmatrix} 0.4 & 0.1 \\ 0.1 & 0.4 \end{pmatrix}$ and
channel $p_{Z|Y} = \begin{pmatrix} 0.8 & 0.2 \\ 0.2 & 0.8 \end{pmatrix}$, the true marginal
$p_X = (0.5, 0.5)$ gives $c_0 = \log 2 \approx 0.693$, $c_Z \approx 0.627$, and $L \approx 0.066$.
For the two biased adversary priors
$$
\hat{p}_{X,Y}^1 = \begin{pmatrix} 0.3 & 0.4 \\ 0.2 & 0.1 \end{pmatrix}, \qquad
\hat{p}_{X,Y}^2 = \begin{pmatrix} 0.3 & 0.1 \\ 0.5 & 0.1 \end{pmatrix},
$$
the adversary's perceived $X$-marginals are $\hat{p}_X^1 = (0.7, 0.3)$ and
$\hat{p}_X^2 = (0.4, 0.6)$. By equation (9), the actual prior inference
costs $\hat{c}_0^* = -\sum_{x} p_X(x) \log \hat{p}_X(x)$ are:
- For $\hat{p}_{X,Y}^1$:
  $$\hat{c}_0^1 = -\frac{1}{2}\log(0.7) - \frac{1}{2}\log(0.3) = -\frac{1}{2}\log\frac{21}{100} \approx 0.78032,$$
  whereas Table 1 reports $\hat{c}_0^1 = 0.693$ (the entropy $H(X)$) and $\hat{L}^1 = -0.151$
  (true $\hat{L}^1 = \hat{c}_0^1 - \hat{c}_Z^1 \approx 0.78032 - 0.84433 \approx -0.06401$).
- For $\hat{p}_{X,Y}^2$:
  $$\hat{c}_0^2 = -\frac{1}{2}\log(0.4) - \frac{1}{2}\log(0.6) = -\frac{1}{2}\log\frac{6}{25} \approx 0.71356,$$
  whereas Table 1 reports $\hat{c}_0^2 = 0.916$ and $\hat{L}^2 = +0.184 > 0$. Because
  $\hat{c}_Z^2 \approx 0.73187$, the true information leakage for $\hat{p}_{X,Y}^2$ is
  $$\hat{L}^2 = \hat{c}_0^2 - \hat{c}_Z^2 \approx -0.01831 < 0,$$
  which is negative rather than positive.

#### Lean Verification and Witness for the Intended Phenomenon
In [KnownPriorExamples.lean](Papers/arxiv_2106_14643/KnownPriorExamples.lean):
- `ex1_table1_phat1_erratum` proves that for `ex1TrueJoint` and `ex1AdPrior1`,
  `adOptPriorCostReal ex1TrueJoint ex1AdPrior1 = -(1 / 2) * Real.log (21 / 100)`,
  `(77 / 100 : ℝ) < adOptPriorCostReal ex1TrueJoint ex1AdPrior1` ($0.77 < \hat{c}_0^1$,
  refuting $0.693$), and `-(1 / 10 : ℝ) < adLeakageReal ex1TrueJoint ex1AdPrior1 ex1Channel`
  (counterexample to $-0.151$).
- `ex1_table1_phat2_erratum` proves that for `ex1TrueJoint` and `ex1AdPrior2`,
  `adOptPriorCostReal ex1TrueJoint ex1AdPrior2 = -(1 / 2) * Real.log (6 / 25)`,
  `adOptPriorCostReal ex1TrueJoint ex1AdPrior2 < (72 / 100 : ℝ)` ($\hat{c}_0^2 < 0.72$,
  refuting $0.916$), and `adLeakageReal ex1TrueJoint ex1AdPrior2 ex1Channel < 0` (refuting
  $+0.184$).
- `ex1_higher_leakage` constructs an explicit valid biased prior `ex1AdPriorHigherLeak`
  ($\begin{pmatrix} 0.10 & 0.05 \\ 0.05 & 0.80 \end{pmatrix}$, yielding
  $\hat{L} \approx 0.1472 > 0.0663 \approx L$) satisfying `Assump2c` for which
  `infoLeakage ex1TrueJoint ex1Channel < adLeakageReal ex1TrueJoint ex1AdPriorHigherLeak ex1Channel`,
  formally confirming the paper's qualitative observation that a limited adversary can incur
  strictly higher information leakage than an omniscient adversary.

---

### 2. Omitted Mixed Hessian Directions in Theorem 3 (Section 4.3 & Appendix A)

#### Source Location
`arXiv:2106.14643v1`, Section 4.3, Theorem 3 (`main.tex`, lines 658–671)
and Appendix A (`main.tex`, lines 856–936).

#### Note
Theorem 3 states that if $p_{X,Y}$ and $\hat{p}_{X,Y}$ satisfy Assumption 1 and Assumption 2(c)
and for every $x \in \mathcal{X}$ the endpoint quadratic inequalities (24)
hold at $r_x^{\mathrm{L}}$ and $r_x^{\mathrm{U}}$, then Problem 1 is a convex optimization problem
(i.e. $\hat{L}(\mathbf{M})$ is convex on the feasible simplex set).

In Appendix A, the proof decomposes $\hat{L}(\mathbf{M})$ into column-wise terms
$h_1(\mathbf{t}) = (\mathbf{a}^\top \mathbf{t}) \log\frac{\mathbf{b}^\top \mathbf{t}}{\mathbf{c}^\top \mathbf{t}}$
with $\mathbf{a} = \mathbf{P}_{x,*}$, $\mathbf{b} = \hat{\mathbf{P}}_{x,*}$,
$\mathbf{c} = \hat{\mathbf{P}}_Y$, and $\mathbf{u} = (\mathbf{c}^\top \mathbf{t})\mathbf{b} - (\mathbf{b}^\top \mathbf{t})\mathbf{c}$,
and verifies $\mathbf{v}^\top \nabla^2 h_1(\mathbf{t}) \mathbf{v} \ge 0$ in two cases:
1. $\mathbf{v} \perp \mathbf{u}$, where $\mathbf{v}^\top \nabla^2 h_1(\mathbf{t}) \mathbf{v} = 0$;
2. $\mathbf{v} = \mathbf{u}$, where (24) implies $\mathbf{u}^\top \nabla^2 h_1(\mathbf{t}) \mathbf{u} \ge 0$.

However, $\nabla^2 h_1(\mathbf{t})$ has the rank-2 symmetric form
$$
\nabla^2 h_1(\mathbf{t}) = \frac{\mathbf{u}\mathbf{w}^\top + \mathbf{w}\mathbf{u}^\top}{2(\mathbf{b}^\top\mathbf{t})^2(\mathbf{c}^\top\mathbf{t})^2},
$$
which is positive semidefinite if and only if $\mathbf{w}$ is a nonnegative scalar multiple of
$\mathbf{u}$. Checking $\mathbf{v}^\top \nabla^2 h_1(\mathbf{t}) \mathbf{v} \ge 0$ only for
$\mathbf{v} \perp \mathbf{u}$ and $\mathbf{v} = \mathbf{u}$ omits mixed directions
$\mathbf{v} = \alpha \mathbf{u} + \mathbf{z}$ with $\mathbf{z} \perp \mathbf{u}$: whenever
$\mathbf{w}$ has a nonzero component orthogonal to $\mathbf{u}$, choosing $\alpha$ small with
opposite sign to $\mathbf{z}^\top \mathbf{w}$ makes $\mathbf{v}^\top \nabla^2 h_1(\mathbf{t}) \mathbf{v} < 0$.
In fact, $\mathbf{w}$ is a multiple of $\mathbf{u}$ for all $\mathbf{t} > 0$ only when
$\mathbf{a} \in \mathrm{span}(\mathbf{b}, \mathbf{c})$. When $|\mathcal{Y}| \ge 3$ and
$\mathbf{P}_{x,*} \notin \mathrm{span}(\hat{\mathbf{P}}_{x,*}, \hat{\mathbf{P}}_Y)$, Theorem 3
fails.

#### Lean Counterexample and Amended Theorems
In [ConvexityAnalysis.lean](Papers/arxiv_2106_14643/ConvexityAnalysis.lean):
- **Counterexample (`thm3_erratum_card_Y_three`, `exists_thm3_erratum_card_Y_three`)**: On
  $\mathcal{X} = \mathrm{Fin}\,2$ and $\mathcal{Y} = \mathcal{Z} = \mathrm{Fin}\,3$, taking integer
  count matrices
  $$
  \mathbf{P} = \frac{1}{12}\begin{pmatrix} 3 & 1 & 1 \\ 1 & 4 & 2 \end{pmatrix}, \qquad
  \hat{\mathbf{P}} = \frac{1}{14}\begin{pmatrix} 4 & 2 & 1 \\ 1 & 3 & 3 \end{pmatrix},
  $$
  with valid distortion $d(y, z) = \mathbf{1}_{y \neq z}$ and tolerance $\delta = 1$, all standing
  hypotheses (`Assump1 errP`, `Assump2c errP errPhat`, and `RatioCond24 errP errPhat`) hold, and
  the two channels `errM1` and `errM2` together with their $\frac{1}{2}$-mixture are feasible, yet
  $$\frac{1}{2}\hat{L}(\mathbf{M}_1) + \frac{1}{2}\hat{L}(\mathbf{M}_2) < \hat{L}\!\left(\frac{1}{2}\mathbf{M}_1 + \frac{1}{2}\mathbf{M}_2\right).$$
- **Amended Theorems**:
  1. `adLeakage_convex_of_card_le_two`: Under `Assump1`, `Assump2c`, and `RatioCond24`, if
     $|\mathcal{Y}| \le 2$ (where $\mathrm{span}(\hat{\mathbf{P}}_{x,*}, \hat{\mathbf{P}}_Y) = \mathbb{R}^{|\mathcal{Y}|}$
     whenever $\hat{\mathbf{P}}_{x,*}$ and $\hat{\mathbf{P}}_Y$ are linearly independent), then
     $\hat{L}$ is convex on all discrete channels.
  2. `adLeakage_convex_of_mem_span`: Under `Assump1`, `Assump2c`, and `RatioCond24`, for
     arbitrary finite $|\mathcal{Y}|$, if $\mathbf{P}_{x,*} \in \mathrm{span}(\hat{\mathbf{P}}_{x,*}, \hat{\mathbf{P}}_Y)$
     for every $x \in \mathcal{X}$ (in particular when $\hat{p}_{X,Y} = p_{X,Y}$, as in Remark 2,
     proved in `infoLeakage_convex_channelMix_of_assump1`), then $\hat{L}$ is convex on all
     discrete channels.

---

### 3. Zero-Support Edge Case in the Ratio Lower Bound of Lemma 4 (Appendix B)

#### Source Location
`arXiv:2106.14643v1`, Appendix B, Lemma 4 (`main.tex`, lines 939–954).

#### Note
Lemma 4 assumes $\mathbf{u}, \mathbf{v} \in \mathbb{R}^n_{\ge 0}$ with $\mathbf{u} \neq \mathbf{0}$,
$\mathbf{v} \neq \mathbf{0}$, and $\mathbf{u}_i > 0 \implies \mathbf{v}_i > 0$, defines
$$
r^{\mathrm{L}} = \min_{i : \mathbf{u}_i > 0} \frac{\mathbf{u}_i}{\mathbf{v}_i}, \qquad
r^{\mathrm{U}} = \max_{i : \mathbf{u}_i > 0} \frac{\mathbf{u}_i}{\mathbf{v}_i},
$$
and claims that for every $\mathbf{w} \in \mathbb{R}^n_{\ge 0}$ with $\mathbf{w}^\top \mathbf{u} > 0$,
$$
r^{\mathrm{L}} \le \frac{\mathbf{w}^\top \mathbf{u}}{\mathbf{w}^\top \mathbf{v}} \le r^{\mathrm{U}}.
$$
While the upper bound $\frac{\mathbf{w}^\top \mathbf{u}}{\mathbf{w}^\top \mathbf{v}} \le r^{\mathrm{U}}$
holds unconditionally (since $\mathbf{u}_j = 0 \implies r^{\mathrm{U}} \mathbf{v}_j \mathbf{w}_j \ge 0 = \mathbf{u}_j \mathbf{w}_j$),
the lower bound $r^{\mathrm{L}} \le \frac{\mathbf{w}^\top \mathbf{u}}{\mathbf{w}^\top \mathbf{v}}$
fails whenever there is an index $j$ with $\mathbf{u}_j = 0$, $\mathbf{v}_j > 0$, and
$\mathbf{w}_j > 0$, because $r^{\mathrm{L}} > 0$ so $r^{\mathrm{L}} \mathbf{v}_j \mathbf{w}_j > 0 = \mathbf{u}_j \mathbf{w}_j$
reverses the componentwise lower-bound inequality $r^{\mathrm{L}} \mathbf{v}_j \mathbf{w}_j \le \mathbf{u}_j \mathbf{w}_j$
at index $j$. (In the paper's application to Theorem 3 under
Assumption 2(c), $\mathbf{P}_{x,y} = 0$ can occur with $\hat{\mathbf{P}}_{x,y} > 0$, so zero
entries of $\mathbf{u}$ with positive entries of $\mathbf{v}$ are permitted by Lemma 4's
hypotheses.)

#### Lean Counterexample and Amended Theorems
In [ConvexityAnalysis.lean](Papers/arxiv_2106_14643/ConvexityAnalysis.lean):
- **Counterexample (`lemma4_erratum_lower_bound`)**: For $n = 2$ with $\mathbf{u} = (1, 0)$,
  $\mathbf{v} = (1, 1)$, and $\mathbf{w} = (1, 1)$, all hypotheses of Lemma 4 hold,
  $r^{\mathrm{L}} = r^{\mathrm{U}} = 1$, and $\mathbf{w}^\top \mathbf{u} = 1 > 0$, yet
  $$\frac{\mathbf{w}^\top \mathbf{u}}{\mathbf{w}^\top \mathbf{v}} = \frac{1}{2} < 1 = r^{\mathrm{L}}.$$
- **Amended Theorems**:
  1. `ratio_upper_bound`: Proves $\frac{\mathbf{w}^\top \mathbf{u}}{\mathbf{w}^\top \mathbf{v}} \le r^{\mathrm{U}}$
     under the exact hypotheses of Lemma 4 with no additional restriction on $\mathbf{w}$.
  2. `ratio_bounds`: Proves both $r^{\mathrm{L}} \le \frac{\mathbf{w}^\top \mathbf{u}}{\mathbf{w}^\top \mathbf{v}} \le r^{\mathrm{U}}$
     under the sharp support hypothesis $\forall i,\, \mathbf{u}_i = 0 \to \mathbf{v}_i > 0 \to \mathbf{w}_i = 0$
     (which holds automatically when $\mathbf{u} > 0$, as used in `h1Fun_convexOn_pos_of_mem_span`).

---

### 4. Assumption 2(c) Strengthening in Theorem 1's KL-Difference Formula (Section 4.1)

#### Source Location
`arXiv:2106.14643v1`, Section 4.1, Theorem 1, equation (11).

#### Note
Theorem 1 states that under Assumption 1 and Assumption 2(a), the adversary's prior and posterior
inference costs satisfy equations (9)–(10) and the information leakage satisfies the KL-difference
identity $\hat{L} = \hat{c}_0^* - \hat{c}_Z = \mathcal{KL}(p_{X,Z} \| \hat{p}_X \hat{p}_Z) - \mathcal{KL}(p_{X,Z} \| \hat{p}_{X,Z})$
in equation (11). While the extended-nonnegative (`ENNReal`) cost identities (9)–(10) hold under
Assumption 2(a) alone (`adOptPriorCost_eq` and `adPostCost_eq` in [KnownPrior.lean](Papers/arxiv_2106_14643/KnownPrior.lean)),
when Assumption 2(c) fails, both KL divergences in equation (11) can simultaneously be $+\infty$,
producing the indeterminate form $\infty - \infty$. As established in Lemma 2(iii), Assumption 2(c)
is the exact necessary and sufficient condition for $\hat{c}_0^*$, $\hat{c}_Z$, and $\hat{L}$ to be
well-defined and finite under every privacy mapping. Accordingly, the real-valued KL-difference
formula `adLeakageReal_eq_klDiv_sub_klDiv` in [KnownPrior.lean](Papers/arxiv_2106_14643/KnownPrior.lean) strengthens
Assumption 2(a) to Assumption 2(c).

## Source & Attribution

- **Title**: *Privacy-Utility Trade-Offs Against Limited Adversaries*
- **Author(s)**: Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu
- **Copyright**: Copyright © 2021 Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14643 (`arXiv:2106.14643v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of Xiaoming Duan, Zhe Xu, Rui Yan, and Ufuk Topcu,
*"Privacy-Utility Trade-Offs Against Limited Adversaries"* (`arXiv:2106.14643v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

The paper analyzes privacy-utility trade-offs under log-loss inference when a service provider
(adversary) infers private information $X$ from released information $Z = p_{Z|Y}(Y)$ using a
biased statistical belief $\hat{p}_{X,Y} \neq p_{X,Y}$ (known or Dirichlet-distributed) rather than
the true joint distribution $p_{X,Y}$.

### Formalization Scope

- **Sections 2–5 and Appendices A–B (Full Theoretical Formalization)**: Every definition, standing
  assumption, lemma, theorem, optimization problem, remark, closed-form example, and algorithm
  (Assumptions 1–3, Lemmas 1–4, Theorems 1–4, Problems 1–3, Remarks 1–4, Example 1, and
  Algorithm 1) is formalized on canonical `PMF`, `DiscreteChannel`, `Matrix`, `EuclideanSpace`,
  and zero-padded Dirichlet `Measure` types.
- **Section 6 (Numerical Experiments & Census Domain)**: The external 48,842-record UCI Adult
  census CSV dataset and MATLAB/CVX solver outputs are not bundled in the `arXiv:2106.14643v1`
  source archive; accordingly, Section 6.1–6.3 are formalized by constructing the exact
  $2 \times 18 \times 47$ census erasure domain (`CensusPrivate`, `CensusPublic`,
  `CensusReleased`, `censusDistortion`) and proving the multiplicative-perturbation support
  preservation (Section 6.2) and Dirichlet expected-cost lower-bound formulas (Section 6.3)
  parametrically for arbitrary positive empirical count tables (`pmfOfCounts`), alongside exact
  closed-form verification of the benchmark $2 \times 2$ distribution in Example 1 and an
  executable CCCP algorithm (`cccpStep`, `cccpRun`).
- **Source Discrepancies & Repairs**: Three mathematical discrepancies in `arXiv:2106.14643v1`
  (numerical entries in Table 1, an omitted mixed-direction Hessian case in Theorem 3 / Appendix A,
  and a zero-support edge case in Lemma 4) together with the local Assumption 2(c) strengthening in
  Theorem 1's KL-difference leakage formula are documented in `## Formalization Notes` with
  compiling Lean counterexamples and sharp amended theorems.

---

## Module & Section Correspondence

All paper-specific declarations live in `namespace Papers.arxiv_2106_14643`.

| Module | Source Sections & Results (`arXiv:2106.14643v1`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2106_14643/Defs.lean) | **Sec. 2**, **Sec. 3** (Assumption 1), **Sec. 4.1** (Assumption 2), **Sec. 6.1** | `margX`, `margY`, `jointXYZ`, `jointXZ`, `margZ`, `condXGivenZ`, `jointMatrix`, `channelMatrix`, `jointEuclidean`, `toPMFOfSimplex`, `frobeniusDist`, `Assump1`, `Assump2a`, `Assump2b`, `Assump2c`, `priorCost`, `optPriorCost`, `adOptPriorCost`, `postCost`, `adPostCost`, `infoLeakage`, `adLeakageEReal`, `adLeakageReal`, `expectedDistortion`, `IsFeasibleMapping`, `identityChannel`, `CensusPrivate`, `CensusPublic`, `CensusReleased`, `censusDistortion`, `pmfOfCounts` |
| [KnownPrior.lean](Papers/arxiv_2106_14643/KnownPrior.lean) | **Sec. 3.2** (feasibility), **Sec. 4.1**: Lemma 1, Theorem 1 (eqs. (9)–(11)), Lemma 2, Problem 1 (eq. (20)) | `wellPosedPosterior_iff_assump2a`, `condKLDiv`, `adOptPriorCost_eq`, `adPostCost_eq`, `optPriorCost_le_adOptPriorCost`, `postCost_le_adPostCost`, `adLeakageReal_eq_klDiv_sub_klDiv`, `adOptPriorCost_ne_top_iff`, `forall_adPostCost_ne_top_iff`, `forall_isWellDefinedFiniteLeakage_iff`, `exists_adLeakageEReal_eq_bot`, `IsProblem1Optimal`, `exists_feasibleMapping`, `exists_problem1_optimal` |
| [KnownPriorExamples.lean](Papers/arxiv_2106_14643/KnownPriorExamples.lean) | **Sec. 4.1**: Remark 1, Example 1 (eq. (21), Table 1), **Sec. 6.2** (multiplicative perturbations) | `remark1ModifiedChannel`, `expectedDistortion_remark1ModifiedChannel_le`, `adLeakageEReal_remark1ModifiedChannel_eq_bot`, `infoLeakage_sub_adLeakageReal_eq`, `ex1TrueJoint_infoLeakage`, `ex1_negative_leakage`, `ex1_table1_phat1_erratum`, `ex1_table1_phat2_erratum`, `ex1_higher_leakage`, `multiplicativePerturbPMF`, `assump2c_multiplicativePerturbPMF`, `census_multiplicativePerturb_assump2c` |
| [DCDecomposition.lean](Papers/arxiv_2106_14643/DCDecomposition.lean) | **Sec. 4.2**: Theorem 2, Lemma 3 (eqs. (22)–(23)), Algorithm 1 | `dcFirstTerm`, `dcSecondTerm`, `adLeakageReal_eq_dc_sub`, `dcFirstTerm_convex_channelMix`, `dcSecondTerm_convex_channelMix`, `klSecondMatrixW`, `klSecondGradMatrix`, `hasFDerivAt_dcSecondTermMatrix`, `hasGradientAt_dcSecondTermMatrix`, `cccpSurrogate`, `adLeakageReal_le_cccpSurrogate`, `cccp_step_descent`, `exists_cccpStep`, `cccpStep`, `cccpLoop`, `cccpRun`, `cccpRun_isFeasible`, `CCCPVisitedPosDenom`, `cccpVisitedPosDenom_of_invariant`, `cccpRun_descent_of_pos`, `witness_cccpRun_descent` |
| [ConvexityAnalysis.lean](Papers/arxiv_2106_14643/ConvexityAnalysis.lean) | **Sec. 4.3**: Theorem 3 (eqs. (24)–(25)), Remark 2; **App. A**; **App. B**: Lemma 4 | `ratioLower`, `ratioUpper`, `ratio_upper_bound`, `ratio_bounds`, `lemma4_erratum_lower_bound`, `exists_ratio_eq`, `RatioCond24`, `thm3_erratum_card_Y_three`, `exists_thm3_erratum_card_Y_three`, `adLeakage_convex_of_card_le_two`, `adLeakage_convex_of_mem_span`, `witness_biased_card_le_two_convex`, `ratioCond24_self`, `infoLeakage_convex_channelMix`, `infoLeakage_convex_channelMix_of_assump1` |
| [UnknownPrior.lean](Papers/arxiv_2106_14643/UnknownPrior.lean) | **Sec. 5.1** (eq. (26)), **Sec. 5.2**: Assumption 3, Problem 2, **Sec. 5.3**: Theorem 4, Remarks 3–4, Problem 3 (DC decomposition), **Sec. 6.3** | `dirichletAdPriorMeasure`, `Assump3`, `adPostCostOnSimplex`, `integrable_adPostCostOnSimplex`, `expectedAdPostCost`, `IsProblem2Optimal`, `lowerBoundMargWeight`, `lowerBoundExpectedCost`, `general_expected_adPostCost_ge_lowerBound`, `theorem4_expectedAdPostCost_ge_lowerBound`, `remark3_tendsto_lowerBoundExpectedCost_atTop`, `lowerBoundDCFirst`, `lowerBoundDCSecond`, `neg_lowerBoundExpectedCost_eq_dc`, `convexOn_lowerBoundDCFirst`, `convexOn_lowerBoundDCSecond`, `IsProblem3Optimal`, `exists_problem3_optimal`, `census_assump3`, `census_dirichlet_lowerBound`, `witness_theorem4_pos`, `witness_degenerate_alpha_zero` |

Reusable probability infrastructure for Beta/Dirichlet logarithmic moments and zero-padded
nonnegative Dirichlet measures on the standard simplex is developed in
`PaperLib.Probability.Distributions.DirichletLogMoments`.

---
