# Lean 4 Formalization of `arXiv:2111.01594v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastian Allmeier and Nicolas Gast, *"Mean Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!"* (`arXiv:2111.01594v1`, compiled source `draft.tex`, `\end{document}` at line 1786).

## Formalization Notes

This note documents six source formula discrepancies and bound repairs found while formalizing Sebastian Allmeier and Nicolas Gast, *"Mean Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!"* (`arXiv:2111.01594v1`, compiled source `draft.tex`). Every statement below refers strictly to compiled expressions in `draft.tex` up to `\end{document}` (`draft.tex:1786`), and items 1–5 are witnessed by compiling counterexample theorems in `Papers/arxiv_2111_01594/` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Swapped Partner-State Subscripts in the Pairwise Drift (Section 4.1, Eq. (3); Appendix B.1)

* **Source location**: `draft.tex:470` (Section 4.1, Eq. (3)) and `draft.tex:1068` (Appendix B.1), `arXiv:2111.01594v1`.
* **Printed claim**: The pairwise ($d = 2$) contribution to $f_{(k, s)}^{(n)}(\mathbf{x})$ is printed as
  $$\frac{1}{n} \sum_{s', k_1, s_1, s_1'} \Bigl(r_{k, k_1, (s', s_1') \to (s, s_1)}^{(n)} x_{(k, s')} x_{(k_1, s_1)} - r_{k, k_1, (s, s_1) \to (s', s_1')}^{(n)} x_{(k, s)} x_{(k_1, s_1')}\Bigr).$$
* **Note**: In the inflow term, the pre-transition partner state is $s_1'$ while the state occupancy factor is $x_{(k_1, s_1)}$; in the outflow term, the pre-transition partner state is $s_1$ while the occupancy factor is $x_{(k_1, s_1')}$.
* **Formalized statement**: `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise_drift_apply` (`Papers/arxiv_2111_01594/PairwiseFormulas.lean`) uses $r_{k, k_1, (s', s_1') \to (s, s_1)}^{(n)} x_{(k, s')} x_{(k_1, s_1')}$ in the inflow term and $r_{k, k_1, (s, s_1) \to (s', s_1')}^{(n)} x_{(k, s)} x_{(k_1, s_1)}$ in the outflow term.
* **Compiling counterexample**: `Papers.arxiv_2111_01594.errata_drift_counterexample` (`Papers/arxiv_2111_01594/PairwiseFormulas.lean`) uses the $2$-object `Bool` rate-bounded model `errataPairwisePop` (`isRateBounded_errataPairwisePop`) at `cfg = fun _ ↦ false` and proves `errataPairwisePop.drift (binaryState cfg) (0, true) = 1 / 2`, whereas the printed formula evaluates to `0`.

### 2. Omitted $s' \ne s$ Exclusion in Diagonal Covariance Rates $Q_{(k, s), (k, s)}$ (Appendix B.2)

* **Source location**: `draft.tex:1098` (Appendix B.2), `arXiv:2111.01594v1`.
* **Printed claim**: Although line 1095 specifies `here s ≠ s' and k ≠ k'` for the preceding display, the pairwise sum for $Q_{(k, s), (k, s)}(\mathbf{x})$ at `draft.tex:1098` sums over $s'$ alongside $k_1, s_1, s_1'$ without restricting $s' \ne s$.
* **Note**: In the defining generator sum (`draft.tex:1093`), a pairwise transition in which object $k$ remains at state $s$ ($s' = s$) contributes $(x'_{(k, s)} - x_{(k, s)})^2 = 0$, whereas the unexcluded sum in `draft.tex:1098` counts partner-only jumps ($s' = s$, $s_1' \ne s_1$) with weight $1$.
* **Formalized statement**: `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise_covTensor_diag` (`Papers/arxiv_2111_01594/PairwiseFormulas.lean`) restricts the pairwise target-state sum to `s' ∈ Finset.univ.erase s` ($s' \ne s$).
* **Compiling counterexample**: `Papers.arxiv_2111_01594.errata_covTensor_diag_partner_jump_counterexample` (`Papers/arxiv_2111_01594/PairwiseFormulas.lean`) uses the $2$-object rate-bounded partner-jump model `errataPartnerJumpPop` (`isRateBounded_errataPartnerJumpPop`) at `cfg = fun _ ↦ false`, proving `errataPartnerJumpPop.covTensor (binaryState cfg) (0, false) (0, false) = 0` while omitting $s' \ne s$ evaluates to `1`.

### 3. Sign discrepancy and Omitted Cross-Jump Terms in $Q_{(k, s), (k', s_1)}$ for $k \ne k'$ (Appendix B.2)

* **Source location**: `draft.tex:1101` (Appendix B.2), `arXiv:2111.01594v1`.
* **Printed claim**: For $k \ne k'$,
  $$Q_{(k, s), (k', s_1)}(\mathbf{x}) = \frac{1}{n} \sum_{s', s_1'} r_{k, k', (s, s_1) \to (s', s_1')} x_{(k, s)} x_{(k', s_1)} - r_{k, k', (s', s_1') \to (s, s_1)} x_{(k, s')} x_{(k', s_1')}.$$
* **Note**: Simultaneous arrivals $(s', s_1') \to (s, s_1)$ ($s' \ne s$, $s_1' \ne s_1$) yield $(x'_{(k, s)} - x_{(k, s)})(x'_{(k', s_1)} - x_{(k', s_1)}) = (+1)(+1) = +1$, so the second term has the opposite sign; additionally, the two opposing cross-jump transitions $(s, s_1') \to (s', s_1)$ and $(s', s_1) \to (s, s_1')$ contribute $-1$ each over $s' \ne s$, $s_1' \ne s_1$ and are omitted.
* **Formalized statement**: `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise_covTensor_ne` (`Papers/arxiv_2111_01594/PairwiseFormulas.lean`) gives the full four-term sum over $s' \ne s$ and $s_1' \ne s_1$.
* **Compiling counterexample**: `Papers.arxiv_2111_01594.errata_covTensor_counterexample` (`Papers/arxiv_2111_01594/PairwiseFormulas.lean`) proves on `errataPairwisePop` at `cfg = fun _ ↦ false` that `errataPairwisePop.covTensor (binaryState cfg) (0, true) (1, true) = 1 / 2`, whereas the printed formula evaluates to `-1 / 2`.

### 4. Domain Exclusions and Index Typos in the Second-Derivative Drift Display (Appendix B.2)

* **Source location**: `draft.tex:1112–1115` (Appendix B.2), `arXiv:2111.01594v1`.
* **Printed claim**: The mixed second partials $\frac{\partial^2 f_{(k, s)}}{\partial x_{(\hat{k}, \hat{s})} \partial x_{(k, s)}}$ (`draft.tex:1112`), $\frac{\partial^2 f_{(k, s)}}{\partial x_{(\hat{k}, \hat{s})} \partial x_{(k, \tilde{s})}}$ (`draft.tex:1113`), and two lines labeled $\frac{\partial^2 f_{(k, s)}}{\partial x_{(k, \hat{s})} \partial x_{(\tilde{k}, \tilde{s})}}$ (`draft.tex:1114–1115`) omit $s' \ne s$ in lines 1112 and 1115, print an unbound $s'$ for $s$ in line 1113, omit $\hat{s} \ne s$ in line 1114, and duplicate the left-hand side of line 1114 for the $\hat{s} = s$ case in line 1115 with transposed target states.
* **Amended statements**: `coordPartial2_ofPairwise_drift_self_other`, `coordPartial2_ofPairwise_drift_same_other_ne`, `coordPartial2_ofPairwise_drift_other_same_ne`, `coordPartial2_ofPairwise_drift_other_self`, `coordPartial2_ofPairwise_drift_other_other`, and `coordPartial2_ofPairwise_drift_same_same` (`Papers/arxiv_2111_01594/PairwiseFormulas.lean`).
* **Compiling counterexample**: `Papers.arxiv_2111_01594.errata_drift_hessian_partner_jump_counterexample` (`Papers/arxiv_2111_01594/PairwiseFormulas.lean`) proves on `errataPartnerJumpPop` at `cfg = fun _ ↦ false` that `coordPartial (1, false) (coordPartial (0, false) (fun y ↦ errataPartnerJumpPop.drift y (0, false))) (binaryState cfg) = 0`, whereas omitting $s' \ne s$ in `draft.tex:1112` yields `-1 / 2`.

### 5. Boundary Convention $C(\mathbf{0}, n) = 0$ vs. $C(\mathbf{0}, n) = 1$ in the Cache Partition Recurrence (Appendix C.1)

* **Source location**: `draft.tex:1145` (Appendix C.1), `arXiv:2111.01594v1`.
* **Printed claim**: Immediately after the recurrence
  $$C(\mathbf{m}, n) = C(\mathbf{m}, n - 1) + \sum_{s=1}^S (\lambda_n)^s C(\mathbf{m} - \mathbf{e}_s, n - 1),$$
  line 1145 writes: *"with the convention that $C(\mathbf{m}, n) = 0$ if $\mathbf{m} = \mathbf{0}$ or if $\sum_s m_s > n$."*
* **Note**: By definition (`draft.tex:1137`), for $\mathbf{m} = \mathbf{0}$ the unique admissible configuration is the empty cache $\mathbf{S} = \mathbf{0}$, whose weight $\prod_{k=1}^n \lambda_k^0$ is $1$, so $C(\mathbf{0}, n) = 1$ (`cacheNormConst_zero`). Setting $C(\mathbf{0}, n - 1) = 0$ makes the recurrence fail whenever $\mathbf{m}$ is a unit vector $\mathbf{e}_s$; the intended zero-summand guard applies when $m_s = 0$ before forming $\mathbf{m} - \mathbf{e}_s$ (`if 1 ≤ m j` in `cacheNormConst_succ`).
* **Compiling counterexample**: `Papers.arxiv_2111_01594.errata_cacheNormConst_zero_counterexample` (`Papers/arxiv_2111_01594/CacheModel.lean`) takes $n = 2$, $\ell = 1$, $\mathbf{m} = (1)$, and strictly positive popularities $\boldsymbol{\lambda} = (1, 2)$, proving $C(\mathbf{0}, 1) = 1 \ne 0$ and $C((1), 2) = 3$, whereas substituting $0$ for $C(\mathbf{0}, 1)$ in the recurrence evaluates to $1 \ne 3$.

### 6. Entrywise-Supremum Repair in the Taylor Remainder Bound (Lemma D.2, Appendix D.2)

* **Source location**: `draft.tex:1533–1539` (Lemma D.2, Appendix D.2), `arXiv:2111.01594v1`.
* **Printed claim**: The intermediate display in the proof of Lemma D.2 (`draft.tex:1537–1538`) places a single evaluation point $\mathbf{y}$ outside the coordinate-index sum when bounding the second- and third-order Taylor remainders.
* **Note**: The final $O(1/n)$ and $O(1/n^2)$ bounds of Lemma D.2 remain valid, but the intermediate pointwise estimate requires taking the entrywise supremum over $\mathbf{y} \in \mathrm{conv}(\mathcal{X}^{(n)})$ inside the bound.
* **Formalized statement**: `Papers.arxiv_2111_01594.HeterogeneousPopulation.taylor_remainder_r1` and `Papers.arxiv_2111_01594.HeterogeneousPopulation.taylor_remainder_r2` (`Papers/arxiv_2111_01594/MeanField.lean`) formulate the remainder bounds using the entrywise suprema `flowHessianSup` and `flowDeriv3Sup` over `simplexHull n S`, yielding the exact $O(1/n)$ and $O(1/n^2)$ bounds with explicit population-size-independent constants `taylorRemConst1` and `taylorRemConst2`.

## Source & Attribution

- **Title**: *Mean Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!*
- **Author(s)**: Sebastian Allmeier, Nicolas Gast
- **Copyright**: Copyright © 2021 Sebastian Allmeier, Nicolas Gast
- **Source**: https://arxiv.org/abs/2111.01594 (`arXiv:2111.01594v1`); arXiv cs.PF, math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2111_01594/` live strictly inside `namespace Papers.arxiv_2111_01594`, are `sorry`-free, and compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `megatheorem`s.

- **Complete mathematical coverage**: Every formalizable definition, model, theorem, lemma, application model, and asymptotic accuracy claim in `draft.tex` (Sections 3–6 and Appendices B, C.1–C.2, and D.1–D.4) is formalized in full, including explicit uniform population-size-independent error constants (`mfErrorConst`, `rmfErrorConst`, `pairCovErrorConst`, `refinementWConst`), the $C$-replica reduction for partially heterogeneous systems (Eq. (6) and Eq. (8)), the heterogeneous `RANDOM(m)` cache model and product-form stationary law, the heterogeneous vs. homogeneous two-choice load balancing models, and the Appendix C.2 covariance expansion refining Theorem 6 of Gast and Van Houdt (2015).
- **Empirical / numerical artifacts**: Experimental simulation plots, `scipy` runtime measurements (`Section 4.4`, `Section 5.1.2`, `Section 5.1.3` Table 1, `Section 5.2.2`, `Appendix C.3` Table 2), and empirical confidence-interval comparisons are non-formalizable numerical benchmarks and are left as empirical commentary, while all mathematical metrics (`cacheMethodError`, `avgQueueLength`, `queueTailFrac`, `twoChoiceHomogeneousPop`, `cacheListRequestRate`, `cacheListPopularity`) and non-degenerate witnesses are formalized.
- **Repaired source discrepancies (`## Formalization Notes`)**: Six compiled formula discrepancies and bound repairs in `draft.tex` (Section 4.1 Eq. (3) / Appendix B.1, diagonal and off-diagonal pairwise covariance rates $Q$ in Appendix B.2, second-derivative drift formulas in Appendix B.2, the $C(\mathbf{0}, n)$ convention in Appendix C.1, and the Lemma D.2 entrywise-supremum repair in Appendix D.2) are documented in [Formalization Notes](#formalization-notes), each accompanied by the amended theorem and (for items 1–5) a compiling standard-Lean-axioms counterexample theorem. Minor typographic index mismatches (`s'` for `s` at `draft.tex:1183` and `m_s = O(1/n)` for `1/m_s = O(1/n)` at `draft.tex:1162`) are also noted in [CacheCovariance.lean](Papers/arxiv_2111_01594/CacheCovariance.lean).

## Canonical Shared Carriers

The continuous-time Markov chain generator/semigroup, matrix exponential uniformization, non-autonomous ODE flow, and smooth cutoff construction reuse canonical upstream libraries directly:

- `PaperLib.Probability.InteractingParticleSystem.JumpGenerator` (`ProbabilityTheory.jumpGenerator`, `jumpSemigroup`, `jumpRateMatrix`, `IsJumpReversible`, `IsJumpInvariant`)
- `PaperLib.Probability.MarkovProcess.MatrixUniformization` (`Matrix.hasDerivAt_exp_smul`, `Matrix.isStochasticMatrix_exp_smul`, `Matrix.exp_smul_jumpRateMatrix_mulVec`)
- `PaperLib.Analysis.ODE.NonautonomousFlow` (`ODE.nonautFlow`, `ODE.nonautFlowGlobal`, `ODE.contDiff_infty_nonautFlow`, `ODE.hasDerivWithinAt_nonautFlow_initTime`, `ODE.dist_nonautFlow_self_le`)
- `Mathlib.Analysis.SpecialFunctions.SmoothTransition` (`Real.smoothTransition`)

## Module Map & Paper Correspondence

| Module | Source Coverage (`draft.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2111_01594.lean](Papers/arxiv_2111_01594/) | Barrel export | Publicly imports all 21 formalization modules |
| [StateSpace.lean](Papers/arxiv_2111_01594/StateSpace.lean) | §3.2, §4.1 | `binaryState`, `simplexHull`, `binaryState_mem_simplexHull` |
| [InteractionWeights.lean](Papers/arxiv_2111_01594/InteractionWeights.lean) | App. D.1–D.2 | `interactionWeight`, `tripleInteractionWeight`, `quadInteractionWeight`, sum/convolution bounds |
| [Model.lean](Papers/arxiv_2111_01594/Model.lean) | §3.1, §4.1–4.2, App. B.1–B.2 | `HeterogeneousPopulation`, `configRate`, `transitionProb`, `ctmcExpect`, `objectStateProb`, `drift`, `covTensor`, `thirdMomentTensor` |
| [CoordCalculus.lean](Papers/arxiv_2111_01594/CoordCalculus.lean) | §6.1–6.4, App. D | `coordPartial`, `iteratedCoordPartial`, `taylorRemainder1`, `taylorRemainder2`, `abs_taylorRemainder1_le`, `abs_taylorRemainder2_le` |
| [DriftBounds.lean](Papers/arxiv_2111_01594/DriftBounds.lean) | §4.2 Eq. (4), App. D | `IsRateBounded`, `drift_coordPartial*_le`, `abs_covTensor*_le`, `abs_thirdMomentTensor_le` |
| [PairwiseFormulas.lean](Papers/arxiv_2111_01594/PairwiseFormulas.lean) | §4.1 Eq. (3), App. B.2 | `ofPairwise_drift_apply`, `ofPairwise_covTensor_diag`, `ofPairwise_covTensor_ne`, `coordPartial2_ofPairwise_drift_*`, formalization notes counterexamples |
| [MeanFieldFlow.lean](Papers/arxiv_2111_01594/MeanFieldFlow.lean) | §4.1, §6.2, App. D.1 | `meanFieldFlow`, `meanFieldFlow_mem_simplexHull`, `meanFieldFlow_add_cutoff`, `hasDerivAt_meanFieldFlow`, variational ODEs (orders 1–4) |
| [FlowSensitivity.lean](Papers/arxiv_2111_01594/FlowSensitivity.lean) | App. D.1 Lemma D.1 (`properties_phi`) | `gronwall_le_of_le_integral`, `phiDerivConst1`–`4`, `properties_phi_a1`–`a4`, `properties_phi_b1`–`b4` |
| [CacheModel.lean](Papers/arxiv_2111_01594/CacheModel.lean) | §5.1, App. C.1 | `randomCachePop`, `isRateBounded_randomCachePop`, `cacheMethodError`, `IsCacheAdmissible`, `cacheNormConst`, `cacheStationaryDist`, `isJumpReversible_randomCachePop`, `cacheNormConst_succ`, `errata_cacheNormConst_zero_counterexample` |
| [LoadBalancing.lean](Papers/arxiv_2111_01594/LoadBalancing.lean) | §5.2 | `twoChoicePop`, `isRateBounded_twoChoicePop`, `queueTailFrac`, `twoChoicePop_drift_binaryState`, `abs_twoChoicePop_drift_sub_meanFieldDrift_le` |
| [MeanField.lean](Papers/arxiv_2111_01594/MeanField.lean) | §4.2 Thm 4.1, §6.2–6.3, App. D.2 | `generator_comparison`, `taylor_remainder_r1`, `taylor_remainder_r2`, `mfErrorConst`, `mean_field_accuracy`, `mean_field_state_fraction_accuracy` |
| [RefinementODE.lean](Papers/arxiv_2111_01594/RefinementODE.lean) | §4.3, App. B.2, App. D.3 | `refinementV`, `refinementW`, `refinementKernel`, `connection_ode_integral_form`, `abs_refinementV_le`, `abs_refinementW_le`, `abs_coordPartial*_refinementKernel_le` |
| [RefinedMeanField.lean](Papers/arxiv_2111_01594/RefinedMeanField.lean) | §4.3 Thm 4.2, §6.4, App. D.4 | `rmfErrorConst`, `refinement_bound`, `refined_mean_field_accuracy`, `refined_mean_field_state_fraction_accuracy` |
| [ReplicaReduction.lean](Papers/arxiv_2111_01594/ReplicaReduction.lean) | §4.3 Eq. (6), App. B.2 | `replicaPop`, `isRateBounded_replicaPop`, `avgReplicaVec_meanFieldFlow`, `replicaClassProb`, `replicaClassProb_meanField_accuracy` |
| [ReplicaRefinement.lean](Papers/arxiv_2111_01594/ReplicaRefinement.lean) | §4.3 Eq. (8) | `sum_replicaPop_refinementV_liftReplicaVec`, `avg_replicaPop_refinementW_liftReplicaVec`, `replicaPop_refinementV_liftReplicaVec`, `replicaClassProb_refined_accuracy` |
| [Applications.lean](Papers/arxiv_2111_01594/Applications.lean) | §4.3, §5.1–5.2 | `randomCachePop_mean_field_accuracy`, `randomCachePop_refined_mean_field_accuracy`, `twoChoicePop_mean_field_accuracy`, `twoChoicePop_refined_mean_field_accuracy`, `twoChoiceHomogeneousPop`, `twoChoice_heterogeneous_vs_homogeneous_drift_gap`, `randomCachePop_heterogeneous_example` |
| [CovarianceKernel.lean](Papers/arxiv_2111_01594/CovarianceKernel.lean) | App. C.2 | `centeredPairCov`, `refinementWKernel`, `pairCovErrorConst`, `centeredPairCov_sub_refinementW_eq` |
| [CovarianceExpansion.lean](Papers/arxiv_2111_01594/CovarianceExpansion.lean) | App. C.2 | 2-, 3-, and 4-object `interactionWeight` contraction bounds for the covariance expansion |
| [PairCovarianceBounds.lean](Papers/arxiv_2111_01594/PairCovarianceBounds.lean) | App. C.2 | `abs_coordPartial_refinementWKernel_le`, `sum_abs_coordPartial2_refinementWKernel_le`, `abs_integral_refinementWKernel_sub_le` |
| [PairCovariance.lean](Papers/arxiv_2111_01594/PairCovariance.lean) | App. C.2 | `abs_centeredPairCov_sub_refinementW_le`, `abs_centeredPairCov_sub_refinementW_diag_le`, `abs_centeredPairCov_sub_refinementW_ne_le` |
| [CacheCovariance.lean](Papers/arxiv_2111_01594/CacheCovariance.lean) | App. C.2 | `cacheReqProb`, `cacheListPopularity`, `supNorm_fin2_not_parallelogram`, `ctmcExpect_sq_weightedStateSum_sub_eq`, `randomCachePop_popularity_L2_expansion`, `randomCachePop_popularity_L2_admissible_le`, `randomCachePop_popularity_sup_L1_le`, `randomCachePop_popularity_example` |

## Verification

Run the following scoped checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2111_01594
lake exe axioms --module Papers.arxiv_2111_01594
```
