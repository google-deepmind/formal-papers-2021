# Network Consensus with Privacy: A Secret Sharing Method (`arXiv:2103.03432v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Silun Zhang, Thomas Ohlson Timoudas, and Munther Dahleh, *"Network Consensus
with Privacy: A Secret Sharing Method"* (`arXiv:2103.03432v1`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Network Consensus with Privacy: A Secret Sharing Method*
- **Author(s)**: Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh
- **Copyright**: Copyright © 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03432 (`arXiv:2103.03432v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations in `Papers/arxiv_2103_03432/*.lean` live inside `namespace Papers.arxiv_2103_03432`
and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms, megatheorems, or conjecture hypotheses.

The formalization covers Sections II–VI and Appendices A–B of `arXiv:2103.03432v1`:

- **Section II.A & Appendix A (`StochasticInvariance.lean`, `StochasticInvarianceCounterexamples.lean`)**:
  Discrete-time stochastic trajectories (Equation (1), `stochTrajectory`), radial unboundedness
  (`IsRadiallyUnbounded`), properness on closed subsets, asymptotic zero sets $\mathcal{M}$
  (`lyapunovTargetSet`), the repaired stochastic invariance principle (Lemma 1,
  `lemma_invariance_sto_system`, `lemma_invariance_sto_system_const`), simultaneous subspace
  quadratic contraction, an unconditional witness on $\mathbb{R}^2$, and three counterexamples on
  $\mathbb{R}^1$ documented under `## Formalization Notes`.
- **Sections II.B, III & IV.A/C (`VandermondeProjection.lean`, `PrivacyDegree.lean`)**: Polynomial
  secret-sharing encoding (Equations (5)–(6), `encodingPoly`, `encodeState`), rectangular
  Vandermonde matrices $\Phi_i$ of rank $p_i + 1$ (Equation (10), `vandermondeRect`),
  positive-definite Gram matrices, least-squares projection operators $T_i$ and $\overline{T}_i$
  (`projCoeffMatrix`, `projEncodedMatrix`), Lagrange interpolation recovery at $\theta = 0$
  (Equation (11), `reconstructState_encodeState`), Shamir information-theoretic fiber bijections
  (`shamir_secret_sharing_scheme`), privacy degree (Definition 2, `HasPrivacyDegree`; Remark 1),
  exact privacy degree (Definition 3, `HasExactPrivacyDegree`), Problem 1 (Equation (4),
  `SolvesPrivacyPreservingConsensus`, `SolvesPrivacyPreservingAverageConsensus`), and Lemma 5
  (`hasExactPrivacyDegree_encodeState`).
- **Section IV.B & Section V.A (`HandshakeSelection.lean`)**: Decentralized handshake channel
  selection (Algorithm 1), mutual-ping progress without deadlock, Remark 2, $\mathcal{O}(N^2)$ edge
  bounds, proper edge-coloring guarantees for $M \ge 2 d_{\max} - 1$ (Lemma 4, Equation (8),
  `isProperEdgeColoring_handshakeEdgeColoring`), permutation-invariant uniform $1 / M$ single-edge
  marginals (Lemma 8 proof, `privacy.tex:938`, `handshakeChannelDist_edge_marginal`,
  `isUniformProperChannelDist_handshakeSample`), and the infinite-horizon product probability space
  `HandshakeSampleSpace` / `handshakeSampleMeasure`.
- **Sections IV.C & V (`ChannelLaplacian.lean`, `SyncUpdate.lean`, `CommonDegreeConsensus.lean`,
  `DifferentDegreeConsensus.lean`)**: Update law (9a)–(9c) (`syncState`, `syncEncoded`),
  single-channel neighbor access (Remark 3), trajectory privacy
  (`hasExactPrivacyDegree_syncEdgeEncoding`, `reconstructState_syncEncoded`), stacked channel
  Laplacians $L^k(t)$ and $\overline{L}(t)$ (Equations (14a)–(15), (18), (19a)–(19b),
  `channelLapMatrix`, `blockChannelLapMatrix`), doubly-stochastic update matrices
  $I_N - \gamma L^k(t)$ (`one_sub_smul_channelLapMatrix_mem_doublyStochastic`; see
  `## Formalization Notes`), matching-Laplacian identity $(L^k(t))^2 = 2 L^k(t)$, Lemma 8
  expectations (Equations (16a)–(16b), `expectation_channelLapMatrix`,
  `expectation_channelLapMatrix_matrix`, `expectation_channelLapMatrix_sq`,
  `expectation_channelLapMatrix_sq_matrix`), algebraic-connectivity and Gershgorin contraction bounds
  $\overline{c} \in [\frac{d_{\max}-1}{2 d_{\max}-1}, 1)$, Proposition 9
  (`prop_r_converge_to_average`) and Theorem 6 (Equation (12), Remark 4, `thm_common_degree`:
  almost-sure privacy-preserving average consensus under common privacy degree $p = p_0 \mathbf{1}_N$),
  floor/ceiling permutation $\pi$ and orthogonal matrix $G$ (Equation (25), Example 10),
  heterogeneous block projection $G^T \Pi G$ (Equations (26)–(28)), Lemma 11
  (`channelAgentProjMatrix_mulVec_vandermondeCol_kronecker_one`,
  `channelAgentProjMatrix_mul_minProjEncodedMatrix_kronecker_one`), orthogonal decomposition
  $\overline{\mathcal{S}} = \mathcal{S} \oplus \mathcal{S}_c$, and Proposition 12
  (`prop_r_converge_diff`) and Theorem 7 (Equation (13), Remark 5, Equations (29)–(35),
  `thm_dif_degree`: almost-sure privacy-preserving consensus on $x_\infty$ under arbitrary
  $p \in \mathbb{N}^N$).
- **Appendix B, Remark 7 & Section VI (`SteadyStateAnalysis.lean`)**: Invariant low-degree
  Vandermonde moment conservation and unique steady-state derivation under Assumption 1
  (`IsConsensusPoint`, Remark 6, Equations (37)–(38), `eq_steadyState_of_consensus_fixed_and_moment`),
  concrete non-average steady-state witness ($N = 2, M = 3$), coordinate-wise $\mathbb{R}^d$ vector
  state extension (Remark 7), conventional undirected neighbor-Laplacian consensus baseline with
  $C_6$ counterexample to the literal all-vertex sum in Footnote 5 (Equation (36),
  `tendsto_conventionalConsensusRun`, `literalAllVertexConsensusRun_cycleGraph_six_diverges`), and
  the six-node benchmark network topology and parameter configurations of Figure 1 (`fig_graph.png`;
  empirical trajectory plots in Figures 2–5 are numerical simulation illustrations).

## Formalization Notes

All statements in `arXiv:2103.03432v1` (`privacy.tex`) are formalized under standard Lean axioms.
The notes below document three statements that admit direct counterexamples as printed (formalized
together with both genuine-carrier counterexamples and sharp repaired formulations, leaving all
downstream results unaffected), together with two substantive source clarifications and proof
repairs made explicit in the Section V convergence theorems:

1. **Lemma 1 (`privacy.tex:331-368`, Appendix A `privacy.tex:1450-1472`)**:
   As printed, Lemma 1 assumes only pairwise independence of $(w_t)_{t \in \mathbb{N}}$ and
   pointwise-in-$t$ radial unboundedness of measurable functions $\{V_t\}_{t \ge 0}$ on
   $\mathcal{S}$. Three standard mathematical hypotheses (matching Proposition 3.1 of W. Zhang,
   X. Lin, and B. Chen, *IEEE Transactions on Automatic Control* 62(1) (2016), 250–261) plus
   Bochner step integrability `Integrable (fun ω ↦ V (t + 1) (F x (w t ω))) μ` (guarding
   Mathlib's totalized Bochner integral) are needed for the conclusion to hold, with the three
   structural hypotheses each witnessed necessary on $\mathcal{S} = \mathbb{R}^1$ over a complete
   probability space in `StochasticInvarianceCounterexamples.lean`:
   - *Uniform lower dominance in $t$:* `Papers.arxiv_2103_03432.lemma1_counterexample_time_varying_decay`
     (with $F(x, u) = x$, $V_t(x) = (1/2)^t x_0^2$, $c = 1/2$ over $\delta_{()}$).
   - *Continuity on $\mathcal{S}$:* `Papers.arxiv_2103_03432.lemma1_counterexample_discontinuous_borel`
     (discontinuous Borel $V$ with $\mathcal{M} = \{2\}$ and $x(t)_0 = 1 - 2^{-t}$).
   - *Mutual independence of $(w_t)_{t \in \mathbb{N}}$:* `Papers.arxiv_2103_03432.lemma1_counterexample_pairwise_indep`
     (pairwise independent XOR-block Bernoulli noise $(A_k, B_k, A_k \oplus B_k)$ over the
     completed infinite-product space `pairwiseSampleMeasure`, smooth $V(x) = x_0^2$, $c = 9/10$,
     returning to $x(3k) = 1$).
   - *Repaired formulation and downstream impact:* `Papers.arxiv_2103_03432.lemma_invariance_sto_system`
     and `Papers.arxiv_2103_03432.lemma_invariance_sto_system_const` prove Lemma 1 under mutual
     independence `ProbabilityTheory.iIndepFun w μ`, Bochner step integrability, and uniform lower
     dominance by a continuous radially unbounded $W_0$ with matching zero set. Both applications in
     Section V (Propositions 9 and 12, `privacy.tex:1063,1313`) use $V(z) = z^T z$ and mutually
     independent channel selections (`Papers.arxiv_2103_03432.iIndepFun_handshakeSample`),
     satisfying all repaired hypotheses.
2. **Doubly-stochastic claim for $L^k(t)$ (`privacy.tex:921`, Eq. (15))**:
   Line 921 states that $L^k(t)$ is doubly stochastic, whereas $L^k(t)$ is a symmetric graph
   Laplacian with zero row and column sums and off-diagonal entries $-1$ on channel-$k$ edges.
   `Papers.arxiv_2103_03432.channelLapMatrix_not_mem_doublyStochastic_completeGraph_two`
   witnesses $L^0 \notin \mathrm{doublyStochastic}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ on $K_2$ with
   $M = 1$, while `Papers.arxiv_2103_03432.one_sub_smul_channelLapMatrix_mem_doublyStochastic`
   proves that the intended step matrix $I_N - \gamma L^k(t)$ is doubly stochastic for every proper
   edge coloring and $\gamma \in [0, 1]$. Downstream proofs use only row/column sums $0$ and
   $(L^k(t))^2 = 2 L^k(t)$.
3. **Conventional consensus sum in Footnote 5 (`privacy.tex:1388-1392`, Eq. (36))**:
   Equation (36) prints $\sum_{j \in \mathcal{V}} (x_j(t) - x_i(t))$ over all vertices rather than
   neighbors $j \in \mathcal{N}_i$ under $\overline{\gamma} \in (0, 1 / d_{\max})$.
   `Papers.arxiv_2103_03432.literalAllVertexConsensusRun_cycleGraph_six_diverges` proves that on
   $C_6$ ($d_{\max} = 2$) with $\overline{\gamma} = 2 / 5 \in (0, 1 / 2)$ and $x_0(i) = (-1)^i$,
   the literal all-vertex update satisfies $x_i(t) = (-7/5)^t (-1)^i$ and diverges, whereas the
   intended neighbor-sum update `Papers.arxiv_2103_03432.conventionalConsensusStep` converges to
   the initial average for every connected graph and $\overline{\gamma} \in (0, 1 / d_{\max})$
   (`Papers.arxiv_2103_03432.tendsto_conventionalConsensusRun`).
4. **Graph connectivity and full-rank hypotheses in Theorems 6–7 and Propositions 9 & 12 (`privacy.tex:860-900, 1078`)**:
   The printed statements of Theorems 6 and 7 and Propositions 9 and 12 omit the graph connectivity
   assumption `G.Connected` (which is first invoked mid-proof in Proposition 9 at `privacy.tex:1078`
   via positivity of the algebraic connectivity $\lambda_2(L) > 0$, and without which consensus fails
   on disconnected graphs), and leave implicit the full-rank Vandermonde bounds $p_0 + 1 \le M$ and
   $\forall i,\, p_i + 1 \le M$ (noted in the prose of Sections IV.A and IV.C) together with
   distinct nonzero keys $s_k$. In `CommonDegreeConsensus.lean` and `DifferentDegreeConsensus.lean`,
   `Papers.arxiv_2103_03432.prop_r_converge_to_average`, `Papers.arxiv_2103_03432.thm_common_degree`,
   `Papers.arxiv_2103_03432.prop_r_converge_diff`, and `Papers.arxiv_2103_03432.thm_dif_degree` (and
   their `_general` counterparts) include `G.Connected`, `p₀ + 1 ≤ M` / `∀ i, p i + 1 ≤ M`, and
   distinct nonzero keys explicitly.
5. **Proposition 12 contraction-factor proof repair and $a_0$-dependence of $x_\infty$ in Theorem 7 (`privacy.tex:1315-1332`, Eq. (35))**:
   In the proof of Proposition 12 (`privacy.tex:1315-1332`), dropping the heterogeneous block
   projection $G^T \Pi G$ before taking expectations yields contraction factor $1$ on the
   consensus-orthogonal subspace $\mathcal{S}_c$ (where $L^k(t)$ vanishes on $\mathbf{1}_N$).
   Retaining $G^T \Pi G$ (specifically the minimum-degree agent's projection on $\mathcal{S}_c$)
   recovers a strict uniform contraction factor `diffContractionFactor < 1` on
   $\overline{\mathcal{S}} = \mathcal{S} \oplus \mathcal{S}_c$, formalized in
   `Papers.arxiv_2103_03432.expectation_sum_sq_diffStepMatrix_le` and used to prove
   `Papers.arxiv_2103_03432.prop_r_converge_diff` in `DifferentDegreeConsensus.lean`. In Theorem 7,
   the heterogeneous steady state `Papers.arxiv_2103_03432.xInfDiff` is explicitly parameterized by
   both the initial states $x_0$ and the initial secret polynomial coefficients $a_0$, matching
   Equation (35) and Appendix B.

## Module Map

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2103_03432/StochasticInvariance.lean` | §II.A, App. A | `stochTrajectory`, `lyapunovTargetSet`, `IsRadiallyUnbounded`, `lemma_invariance_sto_system`, `ae_forall_subspace_tendsto_zero_of_linear_contraction`, `lemma_invariance_sto_system_nondegenerate_witness` |
| `Papers/arxiv_2103_03432/StochasticInvarianceCounterexamples.lean` | §II.A, App. A | `decayLyapunov`, `idStep`, `lemma1_counterexample_time_varying_decay`, `discStep`, `discLyapunov`, `lemma1_counterexample_discontinuous_borel`, `pairwiseSampleMeasure`, `pairwiseNoise`, `pairwiseStep`, `lemma1_counterexample_pairwise_indep` |
| `Papers/arxiv_2103_03432/VandermondeProjection.lean` | §IV.A, §IV.C, §V | `encodingPoly`, `encodeState`, `vandermondeRect`, `rank_vandermondeRect`, `posDef_gramVandermonde`, `projCoeffMatrix`, `projEncodedMatrix`, `least_squares_projCoeffMatrix_eq_iff` |
| `Papers/arxiv_2103_03432/PrivacyDegree.lean` | §II.B, §III, §IV.C | `reconstructState`, `reconstructState_encodeState`, `coeffFiberEquiv`, `HasPrivacyDegree`, `HasExactPrivacyDegree`, `SolvesPrivacyPreservingConsensus`, `SolvesPrivacyPreservingAverageConsensus`, `hasExactPrivacyDegree_encodeState` |
| `Papers/arxiv_2103_03432/HandshakeSelection.lean` | §IV.B, §V.A | `exists_isMutualHandshakePair`, `availChannels_nonempty`, `isProperEdgeColoring_handshakeEdgeColoring`, `handshakeChannelDist_edge_marginal`, `HandshakeSampleSpace`, `handshakeSampleMeasure`, `iIndepFun_handshakeSample`, `isUniformProperChannelDist_handshakeSample` |
| `Papers/arxiv_2103_03432/ChannelLaplacian.lean` | §IV.C, §V.A | `channelLapMatrix`, `one_sub_smul_channelLapMatrix_mem_doublyStochastic`, `channelLapMatrix_not_mem_doublyStochastic_completeGraph_two`, `channelLapMatrix_sq_of_isProperEdgeColoring`, `expectation_channelLapMatrix`, `expectation_channelLapMatrix_sq`, `blockChannelLapMatrix`, `consensusContractionFactor`, `consensusContractionFactor_ge_maxDegree_ratio` |
| `Papers/arxiv_2103_03432/SyncUpdate.lean` | §IV.C, §V.B | `intermediateEncodedStep`, `syncState`, `syncCoeff`, `syncEncoded`, `hasExactPrivacyDegree_syncEdgeEncoding`, `permMapFormula`, `permEquiv_coe_add_one_eq_permMapFormula`, `permMatrixGFlat`, `permMatrixGFlat_mulVec_example_two_three` |
| `Papers/arxiv_2103_03432/CommonDegreeConsensus.lean` | §V.A, Thm. 6, Prop. 9, Rmk. 4 & 7 | `commonStepMatrix`, `channelAvgEncoded_syncEncoded_common_eq_zero`, `commonDisagreement`, `prop_r_converge_to_average`, `thm_common_degree`, `thm_common_degree_multiDim` |
| `Papers/arxiv_2103_03432/DifferentDegreeConsensus.lean` | §V.B, Thm. 7, Lem. 11, Prop. 12 | `channelAgentProjMatrix`, `minPrivacyDegree`, `minProjEncodedMatrix`, `rBarInf`, `diffDisagreementSubspace`, `sup_zeroSum_consensusOrth_eq_diffDisagreementSubspace`, `prop_r_converge_diff`, `xInfDiff`, `thm_dif_degree` |
| `Papers/arxiv_2103_03432/SteadyStateAnalysis.lean` | App. B, Rmk. 6–7, §VI | `vandermonde_moment_syncEncoded_invariant`, `eq_steadyState_of_consensus_fixed_and_moment`, `exists_diffDegree_steadyState_ne_average`, `syncStateVec`, `conventionalConsensusRun`, `tendsto_conventionalConsensusRun`, `literalAllVertexConsensusRun_cycleGraph_six_diverges`, `fig1Graph`, `fig1CommonPrivacyDegree_admissible`, `fig1DiffPrivacyDegree_privacy_and_existence` |
