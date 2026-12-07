# Path Classification by Stochastic Linear Recurrent Neural Networks (`arXiv:2108.03090v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`)
of Wiebke Bartolomaeus, Youness Boutaib, Sandra Nestler, and Holger Rauhut,
*Path classification by stochastic linear recurrent neural networks* (`arXiv:2108.03090v2`).

## Formalization Notes

1. **Section 4.2 (Asymptotic scaling limit as $\alpha \to +\infty$, `arXiv:2108.03090v2`)**:
   In the limit $\lim_{\alpha \to +\infty} \widehat{R}(H_{\alpha u, \omega, \alpha b})$, if a sample
   point $(x_i, v_i)$ lies directly on the decision hyperplane ($\langle \nu_{x_i, u}, \omega\rangle + b = 0$),
   its expected loss remains $\Phi(0) = 1/2$ for all $\alpha > 0$ rather than converging to $0$.
   When $0 \le v_i(\langle \nu_{x_i, u}, \omega\rangle + b)$ for all $i \in \{1, \dots, m\}$, the
   empirical risk converges to $k / (2m)$, where $k = |\{i : \langle \nu_{x_i, u}, \omega\rangle + b = 0\}|$,
   and equals $0$ if and only if strict separation $0 < v_i(\langle \nu_{x_i, u}, \omega\rangle + b)$
   holds for all $i$.
   * **Lean formalization**: `Papers.arxiv_2108_03090.tendsto_empiricalRisk_scale_u_b_eq` (exact
     limit $k/(2m)$), `Papers.arxiv_2108_03090.tendsto_empiricalRisk_scale_u_b` (zero limit under
     strict separation), and verified counterexample
     `Papers.arxiv_2108_03090.counterexample_scale_u_b_boundary`.

2. **Section 4.3 (Theorem 4.2, `arXiv:2108.03090v2`)**:
   * **Normalization of $\omega$**: When the ERM problem is stated over arbitrary nonzero readout
     vectors $\omega \neq 0$ with $|b| \le \Theta$ (without the unit-norm constraint $\|\omega\|_2 = 1$),
     taking $\omega_k = \frac{1}{k+1} e_1 \to 0$ with $u = 0$, $b = 1$, and label $v = 1$ satisfies
     $|b| \le \Theta$ and $\|u\| \le \Lambda$ while sending the unnormalized empirical risk to $0$,
     strictly below the positive minimum $\Phi(-\Theta / \sqrt{\lambda_{\min}(A)}) > 0$ over the
     cone $\mathcal{C}_{A, \Lambda, \Theta}$ (`counterexample_kernel_cone_unnormalized`).
   * **Cone bias bound under $\|\omega\|_2 = 1$**: Under the unit-norm constraint $\|\omega\|_2 = 1$
     (as in $\mathcal{P}_{\Theta, \Lambda}$), substituting $\alpha = \omega / \sqrt{\omega^\top A \omega}$
     and $\beta = b / \sqrt{\omega^\top A \omega}$ yields
     $|\beta| = |b| \|\alpha\|_2 \le \Theta \|\alpha\|_2 \le \Theta / \sqrt{\lambda_{\min}(A)}$,
     giving $\inf_{\mathcal{C}_{A, \Lambda, \Theta}} \le \inf_{\mathcal{P}_{\Theta, \Lambda}}$ in
     general (`empiricalRisk_kernelCone_le_paramSet`). When $A$ is non-scalar positive definite,
     strict inequality $\inf_{\mathcal{C}_{A, \Lambda, \Theta}} < \inf_{\mathcal{P}_{\Theta, \Lambda}}$
     can occur even under $\|\omega\|_2 = 1$: e.g., for $W = \mathrm{diag}(1, 2)$,
     $\Sigma = \mathrm{diag}(1, \sqrt{8 / (e^2 - 1)})$, $A = \mathrm{diag}(1, 4)$,
     $T = \Theta = \Lambda = 1$, $x_0(s) = (3 - e)^{-1}(1 - 2s)$, and $v_0 = 1$, one obtains
     $\inf_{\mathcal{C}_{A, \Lambda, \Theta}} \le \Phi(-3/2) < \Phi(-2/\sqrt{3}) \le \inf_{\mathcal{P}_{\Theta, \Lambda}}$
     (`counterexample_kernel_cone_normalized_strict`). Exact equality holds when replacing
     $|\beta| \le \Theta / \sqrt{\lambda_{\min}(A)}$ by $|\beta| \le \Theta \|\alpha\|_2$
     (`empiricalRisk_exactKernelCone_eq_paramSet`) or when $A = c I_n$ is a positive scalar
     multiple of the identity (`empiricalRisk_kernelCone_eq_paramSet_of_scalar`).

## Source & Attribution

- **Title**: *Path classification by stochastic linear recurrent neural networks*
- **Author(s)**: Wiebke Bartolomaeus, Youness Boutaib, Sandra Nestler, Holger Rauhut
- **Copyright**: Copyright © 2021 Wiebke Bartolomaeus, Youness Boutaib, Sandra Nestler, Holger Rauhut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03090 (`arXiv:2108.03090v2`); DOI: https://doi.org/10.1186/s13662-022-03686-9; arXiv stat.ML (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Scope**: Formalizes all mathematical definitions, propositions, theorems, corollaries, and
  analytical gradient formulas across Sections 2–5 of `arXiv:2108.03090v2`, including the
  stochastic linear RNN SDE solution and uniqueness (`Section 2.1`, `Section 3.1`), terminal
  multivariate Gaussian distribution and closed-form expected 0-1 loss
  (`Proposition 3.4`), Rademacher generalization inequality (`Theorem 3.7`),
  uniform Rademacher generalization error bound (`Theorem 3.8`), agnostic PAC sample
  complexity via ERM (`Corollary 3.10`), whitened-coordinate margin bounds
  (`Section 4.1`), asymptotic scaling and bias-shift limits (`Section 4.2`), partial signature
  iterated-integral identity (`Remark 4.3`), information retained by stochastic linear
  RNNs (`Theorem 4.4`), signature faithfulness (`Theorem 4.5`), factorial
  series tail decay on $L^1([0, T], \mathbb{R}^r)$ (`Lemma 4.7`),
  truncated-signature ERM approximation (`Theorem 4.8`), Hilbert-space signature
  kernel cone ERM reformulation (`Theorem 4.2`), and exact loss gradients
  (`Section 5`). Empirical dataset experiments in Section 5 (Japanese Vowels and synthetic
  trigonometric polynomials) are outside the scope of the theoretical formalization.

## Module & Section Correspondence

| Source Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 & Section 3.1 (Stochastic Linear RNN SDE) | `Setup.lean` | `BinaryLabel`, `pathExtend`, `pathL2Ball`, `pathL1Ball`, `IsLinearRNNSDESolution`, `rnnState`, `isLinearRNNSDESolution_rnnState`, `indist_rnnState_of_isLinearRNNSDESolution` |
| Section 2 & Section 3.2 (`Proposition 3.4`) | `TerminalLaw.lean` | `rnnMean`, `rnnCov`, `hasLaw_rnnState_terminal`, `hasLaw_inner_rnnState_add`, `hyperplaneClassifier`, `globalClassifier`, `stochasticLoss`, `generalizationRisk`, `empiricalRisk`, `risk_decomposition`, `stochasticLoss_globalClassifier_eq` |
| Section 3.2–3.3 (`Theorem 3.7` & Contraction) | `Rademacher.lean` | `rademacher_generalization_bound`, `lipschitzWith_standardGaussianCDF`, `expect_abs_sum_rademacher_le_sqrt`, `expect_rademacher_sqrt_integral_norm_sq_le` |
| Section 3.3 (`Theorem 3.8`, `Corollary 3.10`) | `Generalization.lean` | `rnnParamSet`, `rnnHypothesisSet`, `generalization_error_bound_rnn`, `pacSampleComplexity`, `isCompact_rnnParamSet`, `exists_erm_rnn`, `agnostic_pac_learnability_rnn` |
| Section 4.1 (Whitened-Coordinate Margin Bounds) | `MarginBounds.lean` | `margin_change_of_variables`, `margin_empiricalRisk_bound`, `margin_empiricalRisk_bound_inf_sup` |
| Section 4.2 & Section 4.3 (`Remark 4.3`, `Theorem 4.4`, `Theorem 4.5`, `Lemma 4.7`, `Theorem 4.8`) | `Signature.lean` | `tendsto_empiricalRisk_scale_u_b_eq`, `tendsto_empiricalRisk_scale_u_b`, `tendsto_empiricalRisk_shift_b`, `stochasticLoss_rescale_cov`, `partialSignatureL1`, `partialSignature`, `iteratedSignature_succ_eq`, `injective_partialSignature`, `rnnMeanL1`, `rnnMeanL1_eq_tsum_partialSignatureL1`, `abs_inner_rnnMeanL1_sub_partialSum_le`, `abs_inner_rnnMean_sub_partialSum_le`, `rnn_determined_by_partialSignature`, `truncatedEmpiricalRisk`, `exists_truncated_erm_rnn`, `empiricalRisk_truncated_erm_sub_le` |
| Section 4.3 (`Theorem 4.2`) & Section 5 (Gradients) | `KernelCone.lean` | `SignatureKernelHilbert`, `signatureFeatureMap`, `paramFeatureMap`, `inner_paramFeatureMap_signatureFeatureMap`, `SignatureKernelCone`, `SignatureKernelExactCone`, `empiricalRisk_kernelCone_le_paramSet`, `empiricalRisk_exactKernelCone_eq_paramSet`, `empiricalRisk_kernelCone_eq_paramSet_of_scalar`, `singleLoss`, `hasDerivAt_singleLoss_b`, `hasFDerivAt_singleLoss_omega`, `hasDerivAt_singleLoss_omega_entry`, `hasFDerivAt_singleLoss_u`, `hasDerivAt_singleLoss_u_entry`, `counterexample_scale_u_b_boundary`, `counterexample_kernel_cone_unnormalized`, `counterexample_kernel_cone_normalized_strict`, `exists_nondegenerate_rnn_learning_witness` |
