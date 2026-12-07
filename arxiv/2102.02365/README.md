# Wind Field Reconstruction with Adaptive Random Fourier Features (`arXiv:2102.02365v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions, algorithms,
identities, generalization bounds, optimal sampling density theorem, and benchmark model properties
from Kiessling, Ström, and Tempone (`arXiv:2102.02365v1`, manuscript dated January 2021; published
in *Proceedings of the Royal Society A*, 2021-11-17), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Notice
that unamended Appendix Proposition 2(a) (`main.tex:469`) is refuted as stated due to an omitted
$\lambda(1 - K^{-1})\|\mathcal{L}f\|_{L^2(X)}^2$ off-diagonal term (formally disproved by
`Papers.arxiv_2102_02365.counterexample_unamended_proposition_a`), and is formalized in repaired
and divergence-free ($\mathcal{L}f = 0$) forms; see [Formalization Notes](#formalization-notes).

## Formalization Notes

This note records mathematical statement discrepancies identified while formalizing
`main.tex` (*Wind Field Reconstruction with Adaptive Random Fourier
Features*, Jonas Kiessling, Emanuel Ström, and Raúl Tempone, `arXiv:2102.02365v1`, January 2021) in Lean 4.

### 1. Appendix Proposition 2(a): Repeated-Frequency $L^2$ Step and Missing $\mathcal{L}f$ Bias Term

- **Compiled location**: `main.tex:469` (`main.tex:471` and proof `main.tex:508`–`523`, Appendix Proposition 2(a)).
- **Note**:
  1. Line 508 states
     $$\|\mathcal{L}\beta\|_{L^2(X)}^2 = \int_X \left\lvert \sum_{k=1}^K \bigl(\ell_1(\omega_k)\beta_{k1} + \ell_2(\omega_k)\beta_{k2}\bigr) e^{i\omega_k \cdot x} \right\rvert^2 \mathrm{d}x \le \sum_{k=1}^K r(\omega_k) \|2\pi \beta_k\|^2.$$
     Because the i.i.d. sampled frequencies $\omega_1, \dots, \omega_K \in \mathbb{Z}^2$ need not be
     pairwise distinct, off-diagonal terms $(j \neq k)$ with $\omega_j = \omega_k$ do not cancel under
     integration over $X = [0, 2\pi]^2$.
  2. For the witness amplitudes $\beta_k = \hat{f}(\omega_k)/(2\pi K \rho(\omega_k))$ in line 485,
     expanding the squared $L^2(X)$ norm of $\mathcal{L}\beta$ using orthogonality on $\mathbb{Z}^2$
     and independence across $k \neq j$ yields the exact identity
     $$\mathbb{E}\bigl[\|\mathcal{L}\beta\|_{L^2(X)}^2\bigr] = \frac{1}{K}\,\mathbb{E}_\rho\!\left[\frac{\lvert\ell_1(\omega)\hat{f}_1(\omega) + \ell_2(\omega)\hat{f}_2(\omega)\rvert^2}{\rho(\omega)^2}\right] + \left(1 - \frac{1}{K}\right)\|\mathcal{L}f\|_{L^2(X)}^2,$$
     and applying Cauchy–Schwarz to the numerator ($\lvert\ell_1(\omega)\hat{f}_1(\omega) + \ell_2(\omega)\hat{f}_2(\omega)\rvert^2 \le r(\omega)\|\hat{f}(\omega)\|^2$) gives the upper bound
     $$\mathbb{E}\bigl[\|\mathcal{L}\beta\|_{L^2(X)}^2\bigr] \le \frac{1}{K}\,\mathbb{E}_\rho\!\left[r(\omega)\,\frac{\|\hat{f}(\omega)\|^2}{\rho(\omega)^2}\right] + \left(1 - \frac{1}{K}\right)\|\mathcal{L}f\|_{L^2(X)}^2.$$
     The off-diagonal contribution $\lambda (1 - K^{-1}) \|\mathcal{L}f\|_{L^2(X)}^2$ is strictly
     positive whenever $\lambda > 0$, $K \ge 2$, and $\mathcal{L}f \neq 0$, and is omitted from the
     unamended upper bound on lines 471 and 522.
- **Formal counterexamples**:
  - `Papers.arxiv_2102_02365.counterexample_line508_repeated_frequencies` (`Papers/arxiv_2102_02365/WitnessesAndErrata.lean`):
    instantiates $K = 2$, $\omega_0 = \omega_1 = (0, 0)$, and scalar amplitudes $a_0 = a_1 = 1$,
    giving $\int_X \lvert\sum_{k=1}^2 a_k e^{i \omega_k \cdot x}\rvert^2 \mathrm{d}x = 4(2\pi)^2 > 2(2\pi)^2 = \sum_{k=1}^2 (2\pi)^2 \lvert a_k\rvert^2$.
  - `Papers.arxiv_2102_02365.counterexample_unamended_proposition_a` (`Papers/arxiv_2102_02365/WitnessesAndErrata.lean`):
    constructs concrete non-degenerate data satisfying all standing and local hypotheses of lines 440–473
    ($d = 1$, $C = 3\,000\,000$, $\lambda = 1$, $\sigma = 0$, $\mathcal{L} = \nabla \cdot$,
    $\hat{f}(\omega) = (2^{-\lvert\omega_0\rvert-\lvert\omega_1\rvert}, 0)$, Eq. (6) $\rho = \rho^* \in \mathcal{P}(C, d)$,
    $f \in W^{4d, 2}(X)$, $X = [0, 2\pi]^2$ normalized, $\varepsilon = 0$), where the expected minimum loss is bounded
    below by $(32\pi^2)^{-1}$ for all $K \ge 1$ while the unamended bound decays as $O(1/K)$,
    falsifying the unamended Proposition 2(a) inequality for every $\overline{C} \in \mathbb{R}$ and
    sufficiently large $K$.
- **Amended formalization**:
  - `Papers.arxiv_2102_02365.integral_diffOp_rffWitness_eq`,
    `Papers.arxiv_2102_02365.integral_diffOp_rffWitness_le`, and
    `Papers.arxiv_2102_02365.rff_expected_min_loss_le`
    (`Papers/arxiv_2102_02365/GeneralizationBound.lean`) prove the exact off-diagonal identity, its
    Cauchy–Schwarz upper bound, and the amended generalization bound containing
    $+\lambda(1 - K^{-1})\|\mathcal{L}f\|_{L^2(X)}^2$.
  - `Papers.arxiv_2102_02365.rff_expected_min_loss_le_of_diffOp_zero` shows that the unamended
    inequality on line 471 holds whenever $\mathcal{L}f = 0$ (for example, divergence-free velocity
    fields, instantiated in `Papers.arxiv_2102_02365.exists_joint_divFree_witness`), while
    `Papers.arxiv_2102_02365.exists_joint_prop_a_b_witness` witnesses standing non-vacuity with
    positive noise ($\sigma = 1 > 0$) jointly with Appendix Proposition 2(b)
    (`Papers.arxiv_2102_02365.rff_upperBound_minimized_at_optimal`,
    `Papers.arxiv_2102_02365.rff_upperBound_eq_optimal_iff`).
  - Downstream results not formalized: None (the repaired bound `Papers.arxiv_2102_02365.rff_expected_min_loss_le`, the $\mathcal{L}f = 0$ specialization `Papers.arxiv_2102_02365.rff_expected_min_loss_le_of_diffOp_zero`, and Appendix Proposition 2(b) `Papers.arxiv_2102_02365.rff_upperBound_minimized_at_optimal` / `Papers.arxiv_2102_02365.rff_upperBound_eq_optimal_iff` are all formalized).

### 2. Appendix Proposition 2(a): Constant $\overline{C}$, Boundary Orders, and Moment Summability

- **Compiled location**: `main.tex`, Appendix lines 458 and 513–520 (Appendix Proposition 2(a)).
- **Discrepancies and clarifications**:
  - Line 513 introduces $\sqrt{\mathbb{E}[r(\omega)^2]}$ inside the bound, while line 518 sets
    $\overline{C}/(2\pi)^2$ equal to an upper bound on $\mathbb{E}[r(\omega)^2]$ itself rather than
    its square root. The formalization defines `diffOpBoundConst L C` with the square root so that
    $\sqrt{\mathbb{E}_\rho[r(\omega)^2]} \le \overline{C}/(2\pi)^2$ (`sqrt_integral_symbolNormSq_sq_le`).
  - Line 515 defines $\gamma_m = \alpha_{m,1}/(\alpha_{m,1}+\alpha_{m,2}) \in (0, 1)$, which omits
    constant or single-variable monomials where $\alpha_{m,1} + \alpha_{m,2} = 0$, $\alpha_{m,1} = 0$,
    or $\alpha_{m,2} = 0$. Our proof avoids division by $\alpha_{m,1}+\alpha_{m,2}$ via the direct
    moment bound $u^a v^b \le 1 + u^d + v^d$ using only the order-$4d$ moment bound from
    $\mathcal{P}(C, d)$.
  - The fourth-ratio expectation $\mathbb{E}_\rho[\|\hat{f}(\omega)\|^4 / \rho(\omega)^4] = \sum_{\omega \in \mathbb{Z}^2} \|\hat{f}(\omega)\|^4 / \rho(\omega)^3$
    is made explicitly finite by requiring `Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)` in
    `rff_expected_min_loss_le`, `fourthRatioSum_ge_optimal`, and `rff_upperBound_minimized_at_optimal`
    (verified automatically at $\rho^*$ by `summable_fourthRatio_optimal`).

### 3. Section 3.1.1 & 3.1.2: Frequency Index Upper Bound Typo

- **Compiled location**: `main.tex`, lines 118 and 168.
- **Note**: In the specification of the $K$-term Fourier expansion
  $\beta(x) = \sum_{k=1}^K \beta_k e^{i \omega_k \cdot x}$, the side condition prints
  "$k = 1, 2, \dots, N$" instead of "$k = 1, 2, \dots, K$".
- **Formalization**: Formalized with the intended index domain `Fin K`.

## Source & Attribution

- **Title**: *Wind Field Reconstruction with Adaptive Random Fourier Features*
- **Author(s)**: Jonas Kiessling, Emanuel Ström, Raúl Tempone
- **Copyright**: Copyright © 2021 Jonas Kiessling, Emanuel Ström, Raúl Tempone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02365 (`arXiv:2102.02365v1`, manuscript dated January 2021); subsequently published in *Proceedings of the Royal Society A* (2021-11-17), DOI: https://doi.org/10.1098/rspa.2021.0236.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2102.02365v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

This formalization covers all formal mathematical definitions, algebraic identities, linear-system
characterizations, algorithm transition kernels, interpolation properties, generalization bounds,
and variational optimality theorems in `main.tex` under standard
Lean axioms:

- **Formalized**:
  - Section 2.3 (Quality of fit): population and conditional quality of fit ($\mathcal{Q}$,
    $\mathcal{Q}_t$), $M$-fold spatial cross-validation ($\widetilde{\mathcal{Q}}_k$), Monte Carlo
    estimate ($\widetilde{\mathcal{Q}}$ via `ProbabilityTheory.sampleMean`), fraction of unexplained
    variance ($\mathcal{E}$, Eq. (1)), coefficient of determination ($\mathcal{R}^2$), pairwise model
    difference ($\Delta\mathcal{Q}$), variance and sample-variance identities (Eqs. (2)–(3),
    `variance_mcQualityEstimate`, `variance_mcQualityDiff`, `sampleVariance_mcQualityDiff_eq` via
    `ProbabilityTheory.sampleVariance`), and zero-mean component variance identities
    (`qualityOfFit_zero_eq_sum_variance`, `coeffDetermination_eq_one_sub_var`).
  - Section 3.1.1 (Fourier series): Fourier feature model, weighted $S(2,2)$ Sobolev and
    divergence penalties, regularized empirical loss (Eqs. (4)–(5)), $L^2([0, 2\pi]^2)$ orthogonality
    (`integral_squareDomain2D_cexp_sub`, `integral_squareDomain2D_fourier_normSq`), and Remark 1's
    coupled block Hermitian linear optimality system (`empiricalLossSystem_iff_coupled`,
    `empiricalLossSystemMatrix_posSemidef` and `empiricalLossSystemMatrix_posDef` for `0 ≤ eta`,
    `existsUnique_empiricalLossMinimizer`).
  - Section 3.1.2 (Random Fourier features): expected-min inequality
    (`iInf_expectedFourierLoss_le_expectation`), Algorithm 1 discrete Metropolis–Hastings Markov
    chain on the joint state `(ω, β)` (`rffInitialState`, rounded Gaussian proposals
    `rffGaussianProposalMeasure`/`rffGaussianProposalStepPMF`/`rffGaussianProposalPMF` via
    `gaussianReal 0 1` and `PMF.pi`, `rffSingleFreqStepPMF`, `rffSweepStepPMF`,
    `rffSweepStepPMF_finOne_eq_rffSingleFreqStepPMF`, `rffSweepChainPMF`, `rffFinalStatePMF`,
    `rffGaussianChainPMF`, `rffGaussianFinalStatePMF`, `rffOutputModel`, and Gibbs Metropolis bridge
    `metropolisPMF_eq_of_negLogNorm`, decoupling `main.tex`'s overloaded `γ` into the Sobolev
    frequency-rescaling parameter `γSob` from Section 3.1.1 and the Metropolis transition exponent
    `γMet` from Algorithm 1), and theoretical hyperparameter formulas.
  - Section 3.2 (Benchmarking models): inverse distance weighting (`idwInterpolant` exact
    interpolation, $p = 0$ arithmetic mean, convex-hull / coordinate / norm bounds, and $p \to \infty$
    nearest-neighbor limit), Kriging (`krigingInterpolant` exact interpolation, zero-trend and
    Universal Kriging GLS bridge via `ProbabilityTheory.krigingMean` and
    `ProbabilityTheory.glsEstimator`, plus $L^2$ normal-equation uniqueness `krigingWeights_unique`),
    random forest over degree-$\le 3$ polynomial features ($\binom{6}{3} = 20$ monomials in
    `card_degLeThreeExponents` with `BinaryDecisionTree.AxisAlignedTree` ensemble averaging in
    `rfForestEval` and `rfPolyModel`, convex/coordinate/norm bounds), 3-hidden-layer ReLU neural
    network (`threeLayerReLUANN` / `threeLayerReLUNet` via `NeuralNetwork.ANN` and
    `NeuralNetwork.relu`) continuity and zero-bias positive homogeneity, and weighted linear model
    combination unbiasedness and convexity.
  - Appendix Proposition 2(a): constant-coefficient differential operator symbol calculus and the
    repaired generalization bound `rff_expected_min_loss_le` (including the exact off-diagonal term
    $\lambda(1 - K^{-1})\|\mathcal{L}f\|_{L^2(X)}^2$ and $\sqrt{\mathbb{E}[r(\omega)^2]}$ bound),
    together with recovery of the unamended bound when $\mathcal{L}f = 0$
    (`rff_expected_min_loss_le_of_diffOp_zero`). See [Formalization Notes](#formalization-notes) for details and
    compiling counterexamples to the unamended Appendix line 508 step and Proposition 2(a).
  - Appendix Proposition 2(b): global optimality and uniqueness of
    $\rho^*(\omega) = \|\hat{f}(\omega)\| / \sum_{\omega'} \|\hat{f}(\omega')\|$
    (`rff_upperBound_minimized_at_optimal`, `rff_upperBound_eq_optimal_iff`), convexity of
    $\mathcal{P}(C, d)$ and the fourth-ratio objective (`convex_boundedMomentDistDensitySet`,
    `convexOn_fourthRatioSum`), and non-degenerate positive-noise (`σ = 1`, `symUnitNoiseMeasure`)
    joint witnesses (`exists_joint_prop_a_b_witness`, `exists_joint_divFree_witness`).
- **Outside mathematical formalization scope**: empirical SMHI weather-station dataset preprocessing
  and `SWEREF 99 TM` projection (Section 2.1), empirical 2018 wind-data benchmark experiments,
  tables, histograms, and grid-search plots (Section 4), qualitative discussion/conclusions
  (Sections 5–6), and informal asymptotic heuristics (CLT normal approximation and literature
  scaling quotes).

## Module Structure

- `Papers/arxiv_2102_02365.lean`: top-level module re-exporting all submodules.
- `Papers/arxiv_2102_02365/Defs.lean`: vector embeddings, quality-of-fit definitions, Fourier
  feature expansions, Sobolev/divergence penalties, empirical loss, and square grid.
- `Papers/arxiv_2102_02365/EmpiricalLossSystem.lean`: variance identities, $L^2([0,2\pi]^2)$
  orthogonality, and the Hermitian positive-definite empirical loss system.
- `Papers/arxiv_2102_02365/BenchmarkModels.lean`: Algorithm 1 discrete RFF Metropolis Markov chain
  and mathematical properties of IDW, Kriging, axis-aligned random forests on degree-$\le 3$
  polynomial features, 3-hidden-layer ReLU `NeuralNetwork.ANN`s, and weighted linear combinations.
- `Papers/arxiv_2102_02365/GeneralizationBound.lean`: differential operator symbols and repaired
  Appendix Proposition 2(a) generalization bound.
- `Papers/arxiv_2102_02365/OptimalDensity.lean`: Appendix Proposition 2(b) optimal sampling density
  $\rho^*$ uniqueness and convexity of $\mathcal{P}(C, d)$ and the fourth-ratio objective.
- `Papers/arxiv_2102_02365/WitnessesAndErrata.lean`: non-degenerate joint witnesses
  (`symUnitNoiseMeasure` with $\sigma = 1 > 0$) and compiling counterexamples.
- `## Formalization Notes`: source discrepancies, counterexamples, and repaired
  statements.
