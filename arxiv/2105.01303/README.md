# Personalized Algorithm Generation: A Case Study in Learning ODE Integrators (`arXiv:2105.01303v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

*Personalized Algorithm Generation: A Case Study in Learning ODE Integrators* — Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, and Qianxiao Li (`arXiv:2105.01303v3`, *SIAM Journal on Scientific Computing*, DOI: `10.1137/21M1418629`, 2022).

### Note 1: Omitted Step-Size Factor $h$ in the First RK-NN Stage Display (`method.tex:12` vs. Proposition 3.1, `arXiv:2105.01303v3`)

1. **Compiled source location (`arXiv:2105.01303v3`)**:
   - In Section 3.1 (`NN Architectures Parameterizing RK-like Integrators`, `method.tex:12`), the stage recursion is printed as
     $$\mathbf{k}_1 = \mathbf{f}\left(\mathrm{id}(\hat{\mathbf{y}}_n)\right), \qquad \mathbf{k}_i = h \mathbf{f}\left(\hat{\mathbf{y}}_n + \sum_{j=1}^{i-1} \theta_{i-1,j} \mathbf{k}_j\right) \ (i = 2, \dots, m), \qquad \hat{\mathbf{y}}_{n+1} = \hat{\mathbf{y}}_n + \sum_{i=1}^m \theta_{ci} \mathbf{k}_i.$$
   - Proposition 3.1 (`method.tex:74–77`) states: *"For any $\boldsymbol{\theta} \in \Theta$, the NN parameterization in RK-NN (shown in Fig. 1) is consistent."*
   - In the proof of Proposition 3.1 (`method.tex:79`), in Section 4.3 (`results.tex:182`), and in Supplementary Material SM4 (`supplementary_materials.tex:115`), the authors write the intended $h$-scaled first stage $\mathbf{k}_1 = h \mathbf{f}(\hat{\mathbf{y}}_n)$. (The block schematic in Figure 1, `figures/combine_rk_meta_net.pdf`, omits scalar $h$ multiplication on all $\mathbf{k}_i$ inside the left RK-NN block and displays $h$ as an input to $I_{\hat{A}}(\mathbf{f}, \hat{\mathbf{y}}_k, h; \boldsymbol{\theta})$ on the right.)

2. **Mathematical counterexample to the literal unscaled formula**:
   Under the literal unscaled formula $\mathbf{k}_1 = \mathbf{f}(\hat{\mathbf{y}}_n)$ of `method.tex:12`, let $m \ge 1$, let $\boldsymbol{\theta} \in \Theta$, let $E$ be any nontrivial real Banach space, and let $\mathbf{f}(\mathbf{y}) = \mathbf{v}_0 \ne \mathbf{0}$ be any nonzero constant vector field ($0$-Lipschitz, with exact flow $\varphi_h(\mathbf{y}_0) = \mathbf{y}_0 + h \mathbf{v}_0$). Then $\mathbf{k}_1 = \mathbf{v}_0$ and $\mathbf{k}_i = h \mathbf{v}_0$ for $2 \le i \le m$. Because the softmax readout weights satisfy $\sum_{i=1}^m \theta_{ci} = 1$ (`method.tex:45`), the one-step update is
   $$\hat{\mathbf{y}}_1 = \mathbf{y}_0 + \theta_{c1} \mathbf{v}_0 + \sum_{i=2}^m \theta_{ci} h \mathbf{v}_0 = \mathbf{y}_0 + \bigl(\theta_{c1} + (1 - \theta_{c1}) h\bigr) \mathbf{v}_0,$$
   giving one-step local truncation defect
   $$\hat{\mathbf{y}}_1 - \varphi_h(\mathbf{y}_0) = (1 - h) \theta_{c1} \mathbf{v}_0.$$
   Since $\theta_{c1} = e^{z_1} / \sum_{j=1}^m e^{z_j} > 0$ strictly for every $\mathbf{z} \in \mathbb{R}^m$, taking $h \to 0$ yields $\|\hat{\mathbf{y}}_1 - \varphi_h(\mathbf{y}_0)\| \to \theta_{c1} \|\mathbf{v}_0\| > 0$, so the local truncation error is not $o(h)$ and consistency fails for every $\boldsymbol{\theta} \in \Theta$.

3. **Compiling Lean counterexample (`Papers/arxiv_2105_01303/Architecture.lean`, `namespace Papers.arxiv_2105_01303`)**:
   - `RKNNWeights.unscaledStageIncrements` and `RKNNWeights.unscaledStep` formalize the literal unscaled recursion of `method.tex:12`.
   - `RKNNWeights.unscaledStep_sub_flowOfLipschitz_const` proves `θ.unscaledStep (fun _ ↦ v₀) h y₀ - TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀) h y₀ = ((1 - h) * θ.readoutWeights 0) • v₀`.
   - `RKNNWeights.tendsto_unscaledStep_sub_flowOfLipschitz_const`, `RKNNWeights.not_isConsistentIntegrator_unscaledStep`, and `exists_consistent_step_and_not_unscaledStep` prove that for `[NeZero m]`, every `θ : RKNNWeights m`, and every `v₀ ≠ 0`, `¬ IsConsistentIntegrator (θ.unscaledStep (fun _ ↦ v₀)) (TauCeti.flowOfLipschitz (fun _ ↦ v₀) (LipschitzWith.const v₀))`.

4. **Formalized resolution**:
   Following `method.tex:79`, `results.tex:182`, and `supplementary_materials.tex:115`, `RKNNWeights.stageIncrements` and `RKNNWeights.step` (`Papers/arxiv_2105_01303/Defs.lean`) define the $h$-scaled stage increments $\mathbf{k}_i = h \mathbf{f}(\dots)$ for all $1 \le i \le m$, for which `RKNNWeights.isLittleO_step_sub`, `RKNNWeights.isConsistentIntegrator_step`, `RKNNWeights.hasGlobalOrderOnHorizon_step`, and `RKNNWeights.isConvergentOnHorizon_step` (`Papers/arxiv_2105_01303/Architecture.lean`) establish unconditional consistency, global order-$1$ error bounds, and horizon convergence under standard Lean axioms.

## Source & Attribution

- **Title**: *Personalized Algorithm Generation: A Case Study in Learning ODE Integrators*
- **Author(s)**: Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li
- **Copyright**: Copyright © 2021 Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01303 (`arXiv:2105.01303v3`); DOI: https://doi.org/10.1137/21M1418629; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This repository formalizes the mathematical definitions, constructions, propositions, derivations, and analytical examples of `arXiv:2105.01303v3` inside `namespace Papers.arxiv_2105_01303` completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture hypotheses. Reusable background on explicit Runge–Kutta stability barriers and asymptotic autonomous Taylor accuracy is factored into the companion `PaperLib` module [`PaperLib.NumericalAnalysis.TimeIntegration.AutonomousTaylor`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/AutonomousTaylor.lean) on top of upstream `TauCeti.Dynamics.Flow.OfLipschitz`, `TauCeti.Analysis.ODE.Regularity`, `PaperLib.Analysis.ODE.AutonomousJet`, `PaperLib.NumericalAnalysis.TimeIntegration.{RungeKutta,ExplicitHeun,PerturbedRungeKutta}`, and `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`.

Empirical neural-network training curves, Adam/L-BFGS runtime timings, wall-clock tables, and floating-point benchmark plots from Section 4 and the Supplementary Material are experimental outputs rather than mathematical claims; their analytical mathematical content (exact order-3 and order-6 specialized parameterizations, softmax range boundaries, equilibrium frontiers, finite-step MSE vs. Taylor regularization trade-offs, and dimension-independent convergence guarantees) is formalized rigorously.

## Module Inventory

| Module | Source Coverage (`arXiv:2105.01303v3`) | Key Formalized Results |
|:--- |:--- |:--- |
| [`AbstractSolvers`](Papers/arxiv_2105_01303/AbstractSolvers.lean) | §§1–2.1 (`introduction.tex`, `formulation.tex`) | Abstract operator equations `L(A(F), F) = 0`, worst-case vs. average residual order separation, non-autonomous ODE autonomization on `ℝ × E` |
| [`Formulation`](Papers/arxiv_2105_01303/Formulation.lean) | §§2.1–2.3 (`formulation.tex`) | Local/global truncation errors, physical-horizon convergence (`max_{m ≤ ⌊T/h⌋} E_{h,m}`), ERK quadrature derivation, population risk optimality & Fubini splitting |
| [`Defs`](Papers/arxiv_2105_01303/Defs.lean) | §3.1 (`method.tex`) | `RKNNWeights m` of dimension `m * (m + 1) / 2`, softmax simplex characterization and boundary spikes, induced explicit Butcher tableau `toButcherTableau` |
| [`Architecture`](Papers/arxiv_2105_01303/Architecture.lean) | §§3.1–3.3 (`method.tex`) | Unconditional Proposition 3.1 consistency and global order `1`, unscaled first-stage counterexample (`## Formalization Notes`), scaled square loss, Taylor regularizer & surrogate invariance, Algorithm 1 early-stopping descent |
| [`Oscillators`](Papers/arxiv_2105_01303/Oscillators.lean) | §4.4 & SM2 (`results.tex`, `supplementary_materials.tex`) | Van der Pol and Brusselator planar `EuclideanSpace ℝ (Fin 2)` systems, second-order scalar equivalence, unique equilibrium `(1, b/a)`, OOD equilibrium frontier, local 3rd-order Taylor accuracy |
| [`ClassicalTableaus`](Papers/arxiv_2105_01303/ClassicalTableaus.lean) | Table 1, SM3 & SM4 (`results.tex`, `supplementary_materials.tex`) | Classical RK3 tableaus `rk3Tableau1`, `rk3Tableau2`, `rk3Tableau3`, softmax non-realizability with `1/4` margin, finite-step MSE vs. Taylor trade-off (`finiteStepTunedRKNN`) |
| [`HighDimComplexity`](Papers/arxiv_2105_01303/HighDimComplexity.lean) | Remark 1 & SM5 (`method.tex`, `supplementary_materials.tex`) | Arbitrary-dimension linear (`d × d` matrix) and diagonal quadratic systems on `EuclideanSpace ℝ (Fin d)`, coordinatewise stage decoupling, `joint_benchmark_intended_domain_witness` |
| [`OutperformingRK`](Papers/arxiv_2105_01303/OutperformingRK.lean) | §§4.1 & 4.3 (`results.tex`) | Scalar linear and quadratic task families, exact 2-stage 3rd-order characterization `(2; 3/4, 1/4)`, global convergence order `3`, strict improvement over classical RK2 (`heunTableau`) |
| [`TaskGeneralization`](Papers/arxiv_2105_01303/TaskGeneralization.lean) | §4.2 & SM1 (`results.tex`, `supplementary_materials.tex`) | Cross-family generalization gap vs. universal consistency (`linearSpecializedRKNN` vs. `diagSquareOrder3RKNN`), 4-stage 6th-order RK-NN (`squareOrder6RKNN`) on scalar and `d`-dimensional diagonal quadratic ODEs |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms`.
