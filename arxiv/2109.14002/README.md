# `slimTrain` — A Stochastic Approximation Method for Training Separable Deep Neural Networks (`arXiv:2109.14002v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, architectures, and benchmark analyses
in Elizabeth Newman, Julianne Chung, Matthias Chung, and Lars Ruthotto,
*slimTrain---A Stochastic Approximation Method for Training Separable Deep Neural Networks*.

## Formalization Notes

**Paper**: Elizabeth Newman, Julianne Chung, Matthias Chung, and Lars Ruthotto,
*slimTrain---A Stochastic Approximation Method for Training Separable Deep Neural Networks*,
`arXiv:2109.14002v1` (submitted 2021-09-28; revised 2022-08-01), published in
*SIAM Journal on Scientific Computing* (2022), DOI: https://doi.org/10.1137/21M1452512.

---

### 1. Multi-Target Row-Count Scaling in Section 3.1, Equation (3.4)

- **Source location**: Section 3.1, Equation (3.4), together with the Kronecker definitions
  preceding Equation (3.2) and the standing damping positivity condition
  $\Lambda + \sum_{i=1}^{k-1} \Lambda_i > 0$.
- **Source statement**: For a mini-batch $\mathcal{T}_k$ with $n_{\mathrm{target}}$ output
  targets, Section 3.1 defines $\mathbf{A}_k(\boldsymbol{\theta}) = \mathbf{Z}_k(\boldsymbol{\theta})^\top
  \otimes \mathbf{I}_{n_{\mathrm{target}}} \in \mathbb{R}^{|\mathcal{T}_k| n_{\mathrm{target}}
  \times n_{\mathrm{out}} n_{\mathrm{target}}}$ and $\mathbf{b}_k = \mathrm{vec}(\mathbf{C}_k) \in
  \mathbb{R}^{n_{\mathrm{target}} |\mathcal{T}_k|}$. Equation (3.4) writes the sampled generalized
  cross-validation selector as
  \[
    \Lambda_k = \arg\min_{\Lambda}
      \frac{|\mathcal{T}_k|\,\|\mathbf{A}_k \mathbf{w}_k(\Lambda) - \mathbf{b}_k\|_2^2}
           {\bigl(|\mathcal{T}_k| - \mathrm{tr}(\mathbf{A}_k \mathbf{T}_k(\Lambda)
             \mathbf{A}_k^\top)\bigr)^2}.
  \]
- **Mathematical discrepancy for $n_{\mathrm{target}} \ge 2$**: When $n_{\mathrm{target}} = 1$
  (as in scalar regression such as Section 4.1), $|\mathcal{T}_k|$ equals the row dimension of
  $\mathbf{A}_k$, and the formula coincides identically with standard sampled GCV
  (`Papers.arxiv_2109_14002.literalKroneckerSGCVObj_eq_repaired_of_card_one`). However, for
  $n_{\mathrm{target}} \ge 2$, Kronecker replication across the $n_{\mathrm{target}}$ target
  channels gives $\mathbf{A}_k$ row count $|\mathcal{T}_k| n_{\mathrm{target}}$ and scales the
  influence trace by $n_{\mathrm{target}}$:
  \[
    \mathrm{tr}\bigl(\mathbf{A}_k \mathbf{T}_k(\Lambda) \mathbf{A}_k^\top\bigr)
    = n_{\mathrm{target}} \cdot
      \mathrm{tr}\bigl(\mathbf{Z}_k^\top \mathbf{T}_k^{(0)}(\Lambda) \mathbf{Z}_k\bigr)
    \in [0,\, |\mathcal{T}_k| n_{\mathrm{target}}),
  \]
  where $\mathbf{T}_k^{(0)}(\Lambda) = \bigl((\Lambda + \sum_{i < k} \Lambda_i)\mathbf{I}_{n_{\mathrm{out}}}
  + \sum_{i=k-r}^k \mathbf{Z}_i \mathbf{Z}_i^\top\bigr)^{-1}$. Subtracting this $n_{\mathrm{target}}$-replicated
  trace from unscaled $|\mathcal{T}_k|$ rather than $|\mathcal{T}_k| n_{\mathrm{target}}$ produces two
  phenomena under the paper's standing hypothesis $\Lambda + \sum_{i < k} \Lambda_i > 0$:
  1. **Interior denominator singularity and negative effective degrees of freedom**: For
     $n_{\mathrm{target}} = 2$, $|\mathcal{T}_k| = 1$, $n_{\mathrm{out}} = 1$, $\mathbf{Z}_M = 0$,
     $\mathbf{Z}_k = [2]$, $\mathbf{C}_k = [1, 0]^\top$, $\mathbf{W}_{k-1} = 0$, and prior damping
     sum $0$, at $\Lambda = 4 > 0$ one has $|\mathcal{T}_k| - \mathrm{tr}(\mathbf{A}_k
     \mathbf{T}_k(4) \mathbf{A}_k^\top) = 1 - \frac{8}{4 + 4} = 0$ while the numerator residual
     norm squared is $\|\mathbf{A}_k \mathbf{w}_k(4) - \mathbf{b}_k\|_2^2 = \frac{1}{4} > 0$, and at
     $\Lambda = 3 > 0$ one has $|\mathcal{T}_k| - \mathrm{tr}(\mathbf{A}_k \mathbf{T}_k(3)
     \mathbf{A}_k^\top) = -\frac{1}{7} < 0$
     (`Papers.arxiv_2109_14002.literalKroneckerSGCV_erratum_counterexample`).
  2. **Reversal of $\arg\min$ on strictly positive-denominator grids**: With the same matrices,
     $\mathbf{W}_{k-1} = [\frac{1}{4}, 0]^\top$, and prior cumulative damping $\Lambda_{\mathrm{prev}}
     = 1 > 0$, on the candidate set $\Lambda \in \{4, 5\}$ both the unscaled denominator
     ($\frac{1}{9} > 0$ and $\frac{1}{5} > 0$) and the full-row-count denominator ($\frac{10}{9} > 0$
     and $\frac{6}{5} > 0$) are strictly positive, yet true GCV satisfies
     $\mathcal{V}_{\mathrm{GCV}}(4) = \frac{81}{200} < \frac{121}{288} = \mathcal{V}_{\mathrm{GCV}}(5)$
     (selecting $\Lambda = 4$) while the unscaled quotient takes values $\frac{81}{4} > \frac{121}{16}$
     (selecting $\Lambda = 5$ instead)
     (`Papers.arxiv_2109_14002.literalKroneckerSGCV_argmin_reversal_counterexample`).
- **Formalization**: Replacing $|\mathcal{T}_k|$ by the full row dimension
  $|\mathcal{T}_k| n_{\mathrm{target}}$ of $\mathbf{A}_k$
  (`Papers.arxiv_2109_14002.repairedKroneckerSGCVObj`, specializing `Matrix.sGcvObj`), or
  equivalently pairing $|\mathcal{T}_k|$ with the un-replicated feature-space influence trace
  $\mathrm{tr}(\mathbf{Z}_k^\top \mathbf{T}_k^{(0)}(\Lambda) \mathbf{Z}_k)$
  (`Papers.arxiv_2109_14002.featureSGCVObj`), restores strict denominator positivity for all
  $\Lambda + \sum_{i < k} \Lambda_i > 0$ (`Papers.arxiv_2109_14002.sGcvDenom_batchKronecker_pos`).
  The two repaired objectives satisfy `featureSGCVObj = nTarget * repairedKroneckerSGCVObj`
  (`Papers.arxiv_2109_14002.featureSGCVObj_eq_card_mul_repaired`), have identical global
  minimizers (`Papers.arxiv_2109_14002.isMinOn_repairedKroneckerSGCVObj_iff_featureSGCVObj`), and
  attain simultaneous global minimizers on every nonempty compact interval $[\Lambda_{\min},
  \Lambda_{\max}]$ with $\Lambda_{\min} + \Lambda_{\mathrm{prev}} > 0$
  (`Papers.arxiv_2109_14002.exists_isMinOn_repairedKroneckerSGCVObj_Icc`).

### 2. Explicit Invertibility Guard in Section 2.1, Equation (2.7) and Appendix A

- Section 2 (Equation (2.2)) permits regularization parameters $\alpha, \lambda \ge 0$, whereas the
  closed-form stochastic linear Tikhonov solution in Equation (2.7) and Appendix A inverts
  $\boldsymbol{\Sigma}_{\mathbf{y}}(\boldsymbol{\theta}) + \boldsymbol{\mu}_{\mathbf{y}}(\boldsymbol{\theta})\boldsymbol{\mu}_{\mathbf{y}}(\boldsymbol{\theta})^\top + \lambda \mathbf{I}$
  unconditionally.
- In `StochasticLinearTikhonov.lean` (`Papers.arxiv_2109_14002.optimalLinearWeights`,
  `posDef_featureRegularizedGram`, `isUnit_featureRegularizedGram`,
  `forall_separableLSObj_le_iff_eq_optimalLinearWeights`), this implicit nonsingularity assumption is
  clarified with an explicit `0 < lam` (or `IsUnit`) invertibility guard together with `MemLp 2`
  square-integrability hypotheses.

### 3. Dimension-Consistent Transpose in Section 2.2, Equation (2.14)

- Equation (2.14) writes the mini-batch $\boldsymbol{\theta}$-derivative summand as
  $(\mathbf{W} F(\mathbf{y}, \boldsymbol{\theta})^\top - \mathbf{c})\,\mathbf{W}\,{\rm D}_{\boldsymbol{\theta}} F(\mathbf{y}, \boldsymbol{\theta})$,
  placing the transpose on $F(\mathbf{y}, \boldsymbol{\theta})$ rather than on the residual
  $(\mathbf{W} F(\mathbf{y}, \boldsymbol{\theta}) - \mathbf{c})^\top$.
- In `SeparableVarPro.lean` (`Papers.arxiv_2109_14002.batchLSGradThetaCLM`,
  `hasFDerivAt_batchLSObj_theta`, `fderiv_batchLSObj_theta_apply_eq_dotProduct`), the derivative is
  formalized in the dimensionally consistent inner-product form
  $\frac{1}{|\mathcal{T}_k|} \sum_i \bigl(\mathbf{W}^\top (\mathbf{W} F(\mathbf{y}_i, \boldsymbol{\theta}) - \mathbf{c}_i)\bigr) \cdot {\rm D}_{\boldsymbol{\theta}} F(\mathbf{y}_i, \boldsymbol{\theta})[\delta\boldsymbol{\theta}] + \alpha \langle \mathbf{L}\boldsymbol{\theta}, \mathbf{L}\delta\boldsymbol{\theta}\rangle$.
  (Algorithm 3.1, line 12 also carries a broken internal cross-reference intended to cite Equation (2.14).)

### 4. Omitted `1/2` Factor in Section 3.2, Equation (3.7)

- Unlike Equations (3.2) and (3.6), Equation (3.7) omits the leading factor $\tfrac{1}{2}$ in front
  of the squared norm; since positive scalar scaling does not change the minimizer, the `argmin` is
  unaffected.
- `SlimTrainAlgorithm.lean` formalizes the unscaled objective
  (`Papers.arxiv_2109_14002.slimTrainUnscaledTikObj`) and proves equivalence of minimizers with the
  $\tfrac{1}{2}$-scaled sampled Tikhonov objective (`isMinOn_slimTrainUnscaledTikObj_iff`).

### 5. Architecture Parameter-Count Conventions in Appendices B–C and Table 2

- **ResNet (Sections 4.1–4.2 and Appendix B)**: The reported nonlinear parameter counts for the
  `peaks` ($528$) and `CDR` ($2928$) ResNets count weight matrices only, excluding layer bias vectors
  (including biases gives $600$ and $3072$, respectively). `ResNet.lean` formalizes both conventions
  (`resnetWeightOnlyDim`, `resnetWeightDim`, `resnetWeightOnlyDim_peaks`, `resnetWeightDim_peaks`,
  `resnetWeightOnlyDim_cdr`) and keeps the step size $h$ general (accommodating the $T = 4$ vs
  $T = 5$ / $h = 5/8$ conventions between Section 4.2 and Appendix B).
- **Convolutional Autoencoder (Section 4.3, Appendix C, and Table 2)**: In Equation (4.2), the
  final decoder layer $K(\mathbf{w})$ is linear as required for separability, whereas Table 2 labels
  that layer `ConvT. + ReLU` and omits BatchNorm parameters from the reported weight totals.
  `Autoencoder.lean` formalizes the linear final operator, its exact dense reduction to
  `separableLSObj` (`autoencoderObj_eq_separableLSObj_dense`), and the MNIST parameter counts
  ($175{,}122$ nonlinear weights and $257$ linear weights:
  `convAutoencoderNonlinearWeights_mnist`, `convAutoencoderFinalWeights_mnist`).

## Source & Attribution

- **Title**: *slimTrain---A Stochastic Approximation Method for Training Separable Deep Neural Networks*
- **Author(s)**: Elizabeth Newman, Julianne Chung, Matthias Chung, Lars Ruthotto
- **Copyright**: Copyright © 2022 Elizabeth Newman, Julianne Chung, Matthias Chung, Lars Ruthotto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14002v1 (`arXiv:2109.14002v1`, submitted 2021-09-28, revised 2022-08-01); published in *SIAM Journal on Scientific Computing* (2022), DOI: https://doi.org/10.1137/21M1452512.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers Sections 1–4 and Appendices A–C of the paper,
  including separable DNN objectives, alternating minimization and block coordinate descent,
  closed-form stochastic linear Tikhonov elimination (Appendix A), variable projection (VarPro)
  chain-rule unbiasedness in stochastic approximation, sample-moment and SAA equivalences,
  inexact-`W` gradient bias bounds, Kronecker-`vec` reformulations and multi-target row decoupling,
  `sTik` one-epoch exactness vs `ADAM`, `slimTik` and `r = 0` regularized block Kaczmarz duality,
  `sGCV` multi-target scaling and compact-interval minimizer existence, Algorithm 3.1 (`slimTrain`
  with rolling feature cache, inline continuous/grid `sGCV` epochs `slimTrainSGCVEpoch` /
  `slimTrainGridSGCVEpoch`, multi-epoch loop `slimTrainSGCVMultiEpoch`, and dense/convolutional
  operator variants), SVD/spectral reuse,
  Hutchinson stochastic trace estimation, single-pass Gram sufficiency, ResNet and convolutional
  autoencoder architectures (Appendices B–C), MATLAB's `peaks` function, window
  under-/overdeterminedness classifications, $\Lambda \to +\infty$ and $\Lambda \to 0^+$ asymptotic
  regimes, and discrete convection–diffusion–reaction (CDR) PDE operator-to-observable well-posedness.
- **Empirical boundary**: Empirical training/validation loss curves, pixel heatmaps, and numerical
  experiment tables in Figures 1–10 and Table 1 are computational experiment outputs rather than
  mathematical theorems; all mathematical definitions, structural identities, parameter counts, and
  analytical claims accompanying Sections 3.3 and 4.1–4.3 are formalized.
- **Statement discrepancy note**: Section 3.1, Equation (3.4) pairs unscaled mini-batch size
  $|\mathcal{T}_k|$ with the $n_{\mathrm{target}}$-replicated Kronecker influence trace; this agrees
  for scalar targets ($n_{\mathrm{target}} = 1$) and is accompanied by compiling $n_{\mathrm{target}}
  = 2$ counterexamples and equivalent row-count / feature-trace repairs in `## Formalization Notes` and
  `ChallengesAndSGCV.lean`.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2109_14002` across the modules
under `Papers/arxiv_2109_14002/`:

| Module | Sections Covered | Key Formalized Results |
|:--- |:--- |:--- |
| `PaperLib/NumericalAnalysis/LinearAlgebra/SampledTikhonov.lean` | Shared NLA foundation (Secs. 3.1–3.2) | Memory-block `sampledTikObj` & `sampledTikStep`, normal equations & quadratic excess, `M = 0` Sherman–Morrison–Woodbury / block Kaczmarz duality, `sTikTrajectory` prefix telescoping & one-epoch exactness, windowed `slimTikTrajectory`, Woodbury `1 - H` positivity, `0 < sGcvDenom`, Kronecker `M₀ ⊗ I` & `A₀ ⊗ I` identities |
| `Papers/arxiv_2109_14002/Defs.lean` | Secs. 1, 2.1, App. A | `separableDNN`, `generalSeparableObj`, `separableLSObj`, `IsAlternatingMinStep`, `IsBlockCoordDescentStep`, monotone descent, `ProbabilityTheory.popGram`, `TauCeti.covMatrix`, `ProbabilityTheory.secondMomentMatrix`, parallel-axis & quadratic expectation–trace identity |
| `Papers/arxiv_2109_14002/KroneckerLayer.lean` | Secs. 3.1, 3.3, 4.2 | Frobenius-to-Euclidean isometry `vecEuclideanEquiv`, `sampleKroneckerMatrix`, `batchKroneckerMatrix`, population matrix-vs-vector Tikhonov equivalence, multi-target row decoupling |
| `Papers/arxiv_2109_14002/ResNet.lean` | Secs. 4.1–4.2, App. B | `ResNetWeights`, `resnetLayer`, `resnetFeature`, `resnetAugFeature`, `peaks` (`528`, `9`) & `CDR` (`2928`, `17`) counts, `h = 0` skip identity, `ContDiff` & `Real.tanh` regularity |
| `Papers/arxiv_2109_14002/Autoencoder.lean` | Secs. 3.3, 4.3, App. C | Basis-column `linearOpDesignMatrix`, `autoencoderObj`, dense reduction to `separableLSObj`, Table 2 MNIST counts (`175,122 + 257`, `257 < 32 * 784`), `bandedConvTFin2To3` witnesses |
| `Papers/arxiv_2109_14002/StochasticLinearTikhonov.lean` | Sec. 2.1, App. A | Moment–trace expansion `separableLSObj_eq_moment_trace`, `hasFDerivAt_separableLSObj_weights`, closed-form `optimalLinearWeights`, quadratic excess, joint-vs-reduced `reducedLSObj` equivalence |
| `Papers/arxiv_2109_14002/SeparableVarPro.lean` | Sec. 2.2 | VarPro chain rule `hasFDerivAt_reducedBatchObj`, vanishing implicit term in expectation, `integral_fderiv_reducedBatchObj_eq`, `batchLSObj`, `batchLSGradThetaCLM`, `integral_fderiv_batchLSObj_weights_eq`, `integral_fderiv_batchLSObj_weights_optimalLinearWeights_eq_zero`, `varProBatchDirection` |
| `Papers/arxiv_2109_14002/VarProPopulation.lean` | Sec. 2.2 | Population `(W, θ)` Fréchet differentiability via dominated convergence (`separableLSGradThetaCLM`, `hasFDerivAt_separableLSObj_uncurry`, `hasFDerivAt_separableLSObj_theta`), `integral_fderiv_batchLSObj_theta_eq`, `integral_fderiv_reducedBatchLSObj_eq_of_identDistrib`, `integral_inner_varProBatchDirection_eq_of_identDistrib`, `exists_nonzero_batch_implicit_varpro_term_fin_two` |
| `Papers/arxiv_2109_14002/ChallengesAndSGCV.lean` | Secs. 2.3, 3.1 | `uniformSampleMeasure`, `sampleMomentWeights`, VarPro SAA equivalence, `batchThetaGradBias` Frobenius bound, Kronecker `sTik` one-epoch exactness vs `ADAM`, multi-target `sGCV` counterexamples, repair & compact minimizers |
| `Papers/arxiv_2109_14002/SlimTrainAlgorithm.lean` | Secs. 3.2, 3.3 | Cached vs recomputed memory (`slimTrainCachedFeatureMemory`, `slimTrainRecomputedFeatureMemory`), `slimTrainUnscaledTikObj`, Algorithm 3.1 (`SlimTrainIterate`, `slimTrainSelectRegIcc`, `slimTrainSelectReg`, `slimTrainStep_selectRegIcc`, `slimTrainStep_selectReg`, `slimTrainStep`, `slimTrainEpoch`, `slimTrainAdaptiveEpoch`, `slimTrainSGCVEpoch`, `slimTrainGridSGCVEpoch`, `slimTrainSGCVMultiEpoch`, `slimTrainOperatorStep`), `γ = 0` full-memory exactness (`slimTrainSGCVEpoch_zero_lr_full_memory_weights`), `Fin 2` separation witness |
| `Papers/arxiv_2109_14002/ImplementationAndBenchmarks.lean` | Secs. 3.3, 4.1–4.3 | Thin-SVD & orthogonal spectral reuse, unbiased Hutchinson trace estimator (`rademacherFin2`), single-pass Gram sufficiency, `peaksFn`, under-/overdetermined window regimes, `Λ → +∞` stagnation & `Λ → 0⁺` Moore–Penrose (`tikhonovMatrix`, `pinv`) batch interpolation, discrete `cdrOperator` / `cdrState` / `cdrObservable` well-posedness |
