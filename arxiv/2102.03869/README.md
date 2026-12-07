# Structured Sparsity Inducing Adaptive Optimizers for Deep Learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tristan Deleu and Yoshua Bengio, *"Structured Sparsity Inducing Adaptive
Optimizers for Deep Learning"* (`arXiv:2102.03869v2`).

## Source & Attribution

- **Title**: *Structured Sparsity Inducing Adaptive Optimizers for Deep Learning*
- **Author(s)**: Tristan Deleu, Yoshua Bengio
- **Copyright**: Copyright © 2021 Tristan Deleu, Yoshua Bengio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03869 (`arXiv:2102.03869v2`, submitted 2021-02-07, updated 2023-01-05); arXiv cs.LG, math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every theoretical definition, theorem, proposition, lemma, corollary,
algorithmic specification, and network-pruning construction from `main.tex` (`arXiv:2102.03869v2`)
and its figures (`figures/convnet-sparsity.tex`, `figures/indirect-sparsity-pruning.tex`):
- Empirical benchmark tables and training curves on VGG-16 / CIFAR-10 and BERT / SQuAD 1.1
  (Section 6.1–6.2, Tables 1–2, Figures 2–3) are experimental measurements rather than
  mathematical theorems; Section 6.3 and Appendix C.3's structural pruning and compression claims
  are formalized rigorously together with concrete network models matching
  `figures/convnet-sparsity.tex` (Figure 1) and `figures/indirect-sparsity-pruning.tex` (Figure 4, Appendix C.3).
- Every theorem and lemma is verified in Lean under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s.

## Section-to-Module Map

| Paper Section / Result | Module | Key Declarations |
| --- | --- | --- |
| Sec. 3.1–3.2: Mixed $\ell_1/\ell_2$, MCP, group MCP (Eqs. 2–4) | `Penalties` | `mixedL1L2`, `mcp`, `groupMCP`, `groupRestrict` |
| Sec. 3.3–4, App. A (Lem. 1): Weighted prox & spectral reduction | `Penalties` | `weightedProx`, `diagWeightedProx`, `weightedProx_eq_posDefSqrt_prox`, `diagWeightedProx_group_eq_sum` |
| Sec. 4 (Thm. 1), App. A.1 (Prop. 2): Weighted prox of $\ell_2$ & $\ell_1/\ell_2$ | `WeightedProxL2` | `l2WeightedSecular`, `l2WeightedTheta`, `prox_l2_comp_diag_eq`, `weightedProx_diagonal_mixedL1L2_eq_sum` |
| Sec. 4 (Prop. 1), App. A.2 (Prop. 3), C.2 (Alg. 3): $\ell_2$ approx., bounds, Newton | `WeightedProxL2` | `norm_l2WeightedApproxFormula_sub_diagWeightedProx_le`, `bounds_l2WeightedTheta`, `newtonIterL2`, `tendsto_newtonIterL2` |
| Sec. 4 (Thm. 2), App. A.3–A.4 (Prop. 4–6): Weighted prox & bounds for group MCP | `WeightedProxMCP` | `mcpWeightedSecular`, `mcpWeightedTheta`, `weightedProx_diagonal_groupMCP_eq_sum`, `norm_mcpWeightedApproxFormula_sub_diagWeightedProx_le`, `bounds_mcpWeightedTheta` |
| App. B (Def. 1): Fréchet subdifferential, Moreau–Yosida bridge, descent, active smoothness | `Subdifferential` | `frechetSubgradSet`, `frechetSubgradSet_eq_innerFrechetSubdiff`, `proxSet_eq_moreauYosidaResolvent`, `weightedProx_shift_spec`, `descent_lemma_univ`, `lipschitz_grad_mixedL1L2_on_closedBall`, `lipschitz_grad_groupMCP_on_closedBall` |
| Sec. 5 (Thm. 3), App. B, C–C.1 (Alg. 1–2, Tab. 3): Inexact ProxGen & Adam bridge | `Convergence` | `adaptiveLossStep`, `proxGenStep`, `sgdPrecond`, `adagradPrecond`, `rmspropPrecond`, `adamPrecond`, `adaptiveLossStep_adam_eq_adamStep_params`, `inexact_proxgen_convergence` |
| Sec. 5 (Cor. 1): i.i.d. mini-batch variance & $O(1/\varepsilon^4)$ complexity | `Complexity` | `batchStreamLaw`, `minibatch_variance_le`, `minibatch_variance_pi_le`, `causal_minibatch_variance_pi_le`, `inexact_proxgen_fixed_batch_complexity`, `inexact_proxgen_total_oracle_complexity` |
| Sec. 5 (Assump. 2): Structured penalty smoothness & joint non-vacuity witnesses | `ComplexityWitness` | `mixedL1L2_smooth_on_closedBall`, `groupMCP_smooth_on_closedBall`, `inexact_proxgen_mixedL1L2_approx_step`, `inexact_proxgen_groupMCP_approx_step`, `inexact_proxgen_nonvacuous_witness`, `inexact_proxgen_stochastic_nonvacuous_witness` |
| Sec. 6, App. C.3 (Fig. 1 & Fig. 4): Structured network pruning & compression | `NetworkPruning` | `Conv2dLayer`, `linearOutgoingGroups`, `convChannelGroups`, `affinePruneIndirect`, `affineCompress`, `ConvNet.pruneIndirect`, `ConvNet.compress`, `fig1ConvLayer`, `fig4ConvNet`, `figIndirectANNChain` |

## Formalization Notes

A few minor typographical and technical details in the source preprint are made explicit or
adjusted locally in the formalization while preserving the intended statements and conclusions:

- **Fréchet subdifferential definition (Definition 1, Appendix B; `Subdifferential`)**: The
  display for the Fréchet subdifferential in Appendix B writes the denominator as the vector
  $x - \bar{x}$ rather than its Euclidean norm $\|x - \bar{x}\|_2$. The formalization uses the
  standard norm denominator (`frechetSubgradSet`, shown equivalent to
  `VariationalAnalysis.innerFrechetSubdiff` and characterized via `Filter.liminf` in
  `mem_frechetSubgradSet_iff_liminf`).
- **Weighted proximal reduction (Lemma 1, Appendix A; `Penalties`)**: Lemma 1 is stated for a
  single-valued $\arg\min$; the formalization proves the exact set-valued identity
  `weightedProxSet_eq_image_posDefInvSqrt_proxSet` unconditionally for any positive-definite
  matrix $A$, and derives the point-valued identity `weightedProx_eq_posDefSqrt_prox` under a
  `Subsingleton` uniqueness hypothesis.
- **Inexact ProxGen convergence (Theorem 3, Section 5 & Appendix B; `Convergence`)**:
  `inexact_proxgen_convergence` and `inexact_proxgen_convergence_explicit` make explicit the
  regularity, initialization, and neighborhood hypotheses used in the Appendix B proof:
  $L > 0$, $0 \le \rho_0 \le 1$, continuity and lower boundedness of $h$ (`Continuous h`,
  `BddBelow (Set.range h)`), initial momentum $m_0 = (1 - \rho_0) g_0$ (corresponding to
  $m_{-1} = 0$), and an open neighborhood $U \supseteq \overline{B}(x_{t+1}^\star, \varepsilon_{t+1})$
  on which $h$ is differentiable with $L'$-Lipschitz gradient in the inexact branch. In addition,
  `nonempty_frechetSubgradSet_proxGen_iterate` establishes that $\widehat{\partial} F(x_t)$ is
  nonempty at every iterate (avoiding vacuous distance bounds), and the constant $C_3$
  (`proxGenConstC₃`) incorporates corrected Appendix B arithmetic factors (`12` in place of `4`,
  `96` in place of `32`, and a `+ 1` positivity term so that $C_3 > 0$ even when $\rho_0 = K = 0$).
- **Fixed mini-batch complexity (Corollary 1, Section 5 & Appendix B; `Complexity`)**:
  Appendix B invokes Jensen's inequality when bounding the mini-batch gradient variance; the
  formalization instead proves the exact $1/m$ variance reduction via pairwise independence
  (`IndepFun`) and step-wise causality on the i.i.d. mini-batch product measure
  `batchStreamLaw T m ν` (`minibatch_variance_le`, `causal_minibatch_variance_pi_le`). Real-valued
  expressions for $T$ and $m_t$ are formalized as natural-number ceiling lower bounds
  $\max(1, \lceil \cdot \rceil)$ for $0 < \varepsilon \le 1$, with the outer expectation over the
  mini-batch stream stated explicitly in `inexact_proxgen_fixed_batch_complexity`,
  `inexact_proxgen_fixed_batch_dist_complexity`, and `inexact_proxgen_total_oracle_complexity`.
