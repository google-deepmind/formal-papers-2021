# Adaptive Uncertainty-Weighted ADMM for Distributed Optimization (`arXiv:2109.01089v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jianping Ye, Caleb Wan, and Samy Wu Fung**, *"Adaptive
Uncertainty-Weighted ADMM for Distributed Optimization"* (`arXiv:2109.01089v3`, submitted
2021-09-02, revised 2022-04-19; manuscript `mainJANO_revised.tex`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Adaptive Uncertainty-Weighted ADMM for Distributed Optimization*
- **Author(s)**: Jianping Ye, Caleb Wan, Samy Wu Fung
- **Copyright**: Copyright © 2021 Jianping Ye, Caleb Wan, Samy Wu Fung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.01089 (`arXiv:2109.01089v3`, revised 2022-04-19); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algorithm update laws, lemmas, theorems, and convex objective models
in the compiled preprint (`arXiv:2109.01089v3`, `mainJANO_revised.tex`, Sections 1–5 and Appendix A)
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`megatheorem`s and zero open-conjecture or preprint hypotheses:

- **Reusable diagonal-metric consensus ADMM foundations**
  (`PaperLib/Optimization/AugmentedLagrangian/{ConsensusState,ConsensusStep,AdaptiveConsensus}.lean`):
  universe-polymorphic primal–dual consensus state space `State J D`, positive diagonal weighted
  norms `‖·‖_W²` and `‖·‖_{W⁻¹}²`, primal–dual metric seminorm `‖·‖_T²`, skew-symmetric variational
  operator `F(u; v; λ) = (-λ; -Bᵀ λ; u + B v)`, saddle optimality, weighted ADMM iterates,
  first-order subgradient optimality for arbitrary convex objectives `f_j` and `g` (relaxing the
  prose smoothness condition on `f_j`), one-step metric variational inequality, summability and
  vanishing of successive increments, and the $\mathcal{O}(1/i)$ ergodic variational-inequality
  bound.
- **Stopping criteria, adaptive penalty rules, and UQ weight constructions**
  (`Papers/arxiv_2109_01089/Defs.lean`): primal and dual residual norms and stopping tolerances
  (Eqs. (2.8)–(2.10)), residual-balancing RB-ADMM and safeguarded spectral AC-ADMM penalty updates
  (Section 2.1), low-rank symmetric Hessian diagonal `diag(V D Vᵀ)` (Eq. (3.2)), totalization-free
  coordinatewise affine restriction scaling `σ_{[a,b]}` (Eq. (3.3)), Algorithm 1 shrinking
  restriction intervals `[a_k, b_k]`, scalar growth sequence `c^(k)` (Eq. (4.8)), block-diagonal
  weight matrices `W^(k)` and `(W^(k))⁻¹` (Eq. (4.3)), `IsAUQWeightSeq`, and the low-rank weight
  sequence `auqWeightSeq` (Algorithm 2).
- **Weight contraction and AUQ-ADMM convergence guarantees**
  (`Papers/arxiv_2109_01089/Convergence.lean`): closed-form restriction-interval contraction
  `b_k / a_k = k⁻² (b₁ / a₁) + 1 - k⁻²` and `b_k → a₁`, **Lemma 4.1** (positivity and summability
  of `c^(k)`, Loewner positive-semidefinite matrix bounds `W^(k) ≼ (1 + c^(k)) W^(k-1)` and
  `(W^(k))⁻¹ ≼ (1 + c^(k)) (W^(k-1))⁻¹`, and induced norm growth inequalities), **Lemma A.1**
  (`‖y - y'‖_{T^(k)}² ≤ (1 + c^(k)) ‖y - y'‖_{T^(k-1)}²`), **Theorem A.1**
  (`lim_{k → ∞} ‖y^(k+1) - y^(k)‖_{T^(k)}² = 0`), and **Theorem 4.1** (the $\mathcal{O}(1/i)$
  ergodic convergence bound with finite constant
  `C = (∑_{k=1}^∞ c^(k)) (∏_{k=1}^∞ (1 + c^(k)))`).
- **Convex ML objectives and intended-domain instantiation**
  (`Papers/arxiv_2109_01089/Models.lean`): closed-form weighted-averaging `v`-update optimality for
  the Section 3.3 denoising problem, convexity of local losses and global regularizers for Section
  5.4 elastic-net regression, Section 5.5 multinomial logistic regression (on canonical
  `Finset.softmax` and `Finset.logSumExp`), and Section 5.6 smoothed soft-margin support vector
  machines (`smoothedHinge`), plus an explicit non-degenerate 2-worker, 2-feature AUQ-ADMM witness
  (`exists_nontrivial_auqADMM_witness`). Empirical GPU/PyTorch benchmark curves and weight
  visualizations on MNIST, CIFAR10, and SVHN in Section 5 are experimental evaluations rather than
  mathematical theorems and lie outside formal verification scope.

## Formalization Notes

- **Explicit hypotheses for Theorem A.1 and Theorem 4.1**: In Appendix A, Theorem A.1 invokes
  "Assumption 1" of Xu et al. [2017] without restating it in the manuscript. In the formalization
  (`tendsto_auq_step_diff_zero`, `tendsto_auqWeightSeq_step_diff_zero`, and
  `summable_auq_step_diff`), we make these standing hypotheses explicit by assuming convexity of
  `f_j` and `g` (`ConvexOn ℝ Set.univ`) and the existence of a saddle-optimal point `yStar`
  (`IsSaddleOptimal f g yStar`), without which the step-difference limit can fail (for example,
  for an unbounded linear objective `f_0(u) = u_0`, `g = 0`). Theorem 4.1
  (`auq_ergodic_convergence_rate`) likewise states these convexity and saddle-optimality
  hypotheses explicitly while relaxing smoothness of `f_j` to general subgradient optimality.
- **Constant-vector guard in `affineScale` (Eq. (3.3))**: Equation (3.3) defines the
  coordinatewise affine rescaling `σ_{[a,b]}(x) = p x + q` with
  `p = (b - a) / (max(x) - min(x))`, which divides by zero when `x` is constant. To keep the
  operator total while preserving the restriction-interval invariant `σ_{[a,b]}(x)_i ∈ [a, b]`,
  `Papers.arxiv_2109_01089.affineScale` maps constant vectors to the constant vector `a`, and
  agrees identically with Eq. (3.3) on all non-constant vectors
  (`affineScale_eq_linear_of_exists_ne`).
- **Constant-term sign/weight typo in Eq. (2.1)**: Equation (2.1) writes the completed-square
  remainder in the scaled augmented Lagrangian as `+\tfrac{1}{2}\|\lambda_j\|_{W_j}^2` rather
  than `-\tfrac{1}{2}\|\lambda_j\|_{W_j^{-1}}^2`. Because this remainder does not depend on the
  primal variables `(u, v)`, it has no effect on the ADMM updates (Eqs. (2.2)–(2.6)), which the
  formalization encodes directly via `IsConsensusADMMStep`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2109.01089v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1–§2 Consensus formulation & weighted ADMM iterates (Eqs. (1.1)–(1.2), (2.2)–(2.7)) | `PaperLib/Optimization/AugmentedLagrangian/ConsensusState.lean`, `PaperLib/Optimization/AugmentedLagrangian/ConsensusStep.lean` | `State`, `diagWeightNormSq`, `invDiagWeightNormSq`, `metricSeminormSq`, `totalObj`, `IsSaddleOptimal`, `IsConsensusADMMStep` |
| §2.1 Stopping criteria, RB-ADMM & AC-ADMM (Eqs. (2.8)–(2.10)) | `Papers/arxiv_2109_01089/Defs.lean` | `primalResidualNorm`, `dualResidualNorm`, `primalTol`, `dualTol`, `meetsStoppingCriteria`, `rbPenaltyUpdate`, `acRawPenalty`, `acPenaltyUpdate` |
| §3 Low-rank UQ weights, affine scaling & Algorithms 1–2 (Eqs. (3.2)–(3.3)) | `Papers/arxiv_2109_01089/Defs.lean`, `Papers/arxiv_2109_01089/Convergence.lean` | `lowRankApprox`, `lowRankDiag`, `affineScale`, `uqWeightDiag`, `shrinkingFactor`, `intervalLower`, `intervalUpper`, `tendsto_intervalUpper`, `auqWeightSeq` |
| §3.3 Weighted averaging denoising example | `Papers/arxiv_2109_01089/Models.lean` | `denoisingLocalLoss`, `denoisingGlobalReg`, `denoisingWeightedVUpdate`, `isMinOn_denoisingWeightedVUpdate` |
| §4 & App. A Lemma 4.1 (Eqs. (4.7)–(4.8)) | `Papers/arxiv_2109_01089/Defs.lean`, `Papers/arxiv_2109_01089/Convergence.lean` | `weightGrowthCoeff`, `weightGrowthCoeff_pos`, `summable_weightGrowthCoeff`, `IsAUQWeightSeq`, `IsAUQWeightSeq.posSemidef_weight_sub`, `IsAUQWeightSeq.posSemidef_inv_weight_sub`, `IsAUQWeightSeq.diagWeightNormSq_le`, `IsAUQWeightSeq.invDiagWeightNormSq_le` |
| App. A Lemma A.1 | `Papers/arxiv_2109_01089/Convergence.lean` | `IsAUQWeightSeq.metricSeminormSq_sub_le` |
| App. A Theorem A.1 | `PaperLib/Optimization/AugmentedLagrangian/AdaptiveConsensus.lean`, `Papers/arxiv_2109_01089/Convergence.lean` | `summable_metricSeminormSq_step_diff`, `tendsto_metricSeminormSq_step_diff_zero`, `summable_auq_step_diff`, `tendsto_auq_step_diff_zero` |
| §4 Theorem 4.1 (Eq. (4.9)) | `PaperLib/Optimization/AugmentedLagrangian/AdaptiveConsensus.lean`, `Papers/arxiv_2109_01089/Convergence.lean` | `ergodic_vi_rate`, `auqConvergenceConst`, `multipliable_one_add_weightGrowthCoeff`, `auq_ergodic_convergence_rate` |
| §5.4–§5.6 Elastic net, multinomial logistic & smoothed SVM objectives (Eqs. (5.1)–(5.3)) | `Papers/arxiv_2109_01089/Models.lean` | `leastSquaresLoss`, `elasticNetReg`, `convexOn_leastSquaresLoss`, `convexOn_elasticNetReg`, `multinomialLogisticLoss`, `convexOn_multinomialLogisticLoss`, `smoothedSVMLoss`, `convexOn_smoothedSVMLoss`, `exists_nontrivial_auqADMM_witness` |
