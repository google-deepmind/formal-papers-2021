# Lean 4 Formalization of `arXiv:2106.10426v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the theoretical model, unrolled neural network architectures, and convergence/necessary-condition guarantees from Yandong Shi, Hayoung Choi, Yuanming Shi, and Yong Zhou, *Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical Guarantee* (`arXiv:2106.10426v1`).

## Formalization Notes

The notes below record verified mathematical discrepancies in `LISTA.tex` (`arXiv:2106.10426v1`, Yandong Shi, Hayoung Choi, Yuanming Shi, and Yong Zhou, *Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical Guarantee*), together with Lean 4 counterexamples and amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Note 1: Lemma 1 — MSTO Row-Norm Identity (`LISTA.tex`, Section IV-B, Eq. (25), lines 754–760)

- **Source location**: `LISTA.tex`, Section IV-B, Lemma 1, Eq. (25), lines 754–760 (`arXiv:2106.10426v1`). (Note that the subsequent no-false-positive result is compiled as Lemma 2 at lines 767–775, although Appendix B's heading contains a typographical reference "Proof of Lemma 1".)
- **Source statement**: For $\psi(\tilde{\bm{X}}) = [\|\tilde{\bm{X}}[1,:]\|_2, \dots, \|\tilde{\bm{X}}[2N,:]\|_2]^T$, the paper writes
  $$\psi(\eta_\theta(\tilde{\bm{X}})) = \psi(\tilde{\bm{X}}) - \theta^k \bm{e}.$$
- **Issue**: First, $\theta^k$ has an unintended superscript $k$ in place of the scalar threshold $\theta$. Second, even after replacing $\theta^k$ by $\theta$, the equality without $\max(\cdot, 0)$ fails whenever any row satisfies $\|\tilde{\bm{X}}[i,:]\|_2 < \theta$ (in particular, on every zero row when $\theta > 0$), because $\eta_\theta(\tilde{\bm{X}})[i,:] = \bm{0}$ gives LHS entry $0$ whereas the RHS gives $\|\tilde{\bm{X}}[i,:]\|_2 - \theta < 0$.
- **Lean 4 counterexample**: `Papers.arxiv_2106_10426.erratum1_msto_rowL2Norm_sub_counterexample` (`Papers/arxiv_2106_10426/ListaGscpParams.lean`) constructs a genuine realified $1$-group-sparse signal `(X, 0) ∈ signalNoiseClass 1 1 0` and $\theta = 1 / 2 > 0$, showing that while the active row `Sum.inl 0` satisfies `(msto θ X).rowL2Norm i = X.rowL2Norm i - θ`, the inactive row `Sum.inl 1` violates the claimed equality (`0 ≠ -1 / 2`).
- **Formalization**: `Papers.arxiv_2106_10426.rowL2Norm_msto_eq_max` establishes the exact identity `(msto θ X).rowL2Norm i = max (X.rowL2Norm i - θ) 0` for all $\theta \ge 0$, and `Papers.arxiv_2106_10426.rowL2Norm_msto_eq_sub` proves `(msto θ X).rowL2Norm i = X.rowL2Norm i - θ` whenever `0 ≤ θ ≤ X.rowL2Norm i`. Downstream bounds in Section IV-B/C (Eq. (30), Theorem 2) go through identically using subdifferential / threshold properties without needing the un-clamped equality on zero rows.

### Note 2: Non-Strict Sparsity Boundary $s = (1 + 1 / \tilde{\mu}) / 2$ in Theorem 3 (`LISTA.tex`, line 898 vs. line 1504)

- **Source location**: `LISTA.tex`, Section IV-D, Theorem 3 (line 898), compared with Section IV-C (line 872) and Appendix C (line 1504) (`arXiv:2106.10426v1`). (Note that line 872 in Section IV-C explicitly conjoins $c = -\log(2\tilde{\mu} s - \tilde{\mu}) > 0$, excluding the boundary; only Theorem 3 at line 898 omits the positivity requirement.)
- **Source statement**: Theorem 3 assumes $s \le (1 + 1 / \tilde{\mu}) / 2$ and $\gamma^\tau \in (0, 2 / (1 + 2\tilde{\mu} s - \tilde{\mu}))$, and asserts that
  $$c^\tau = -\log\bigl(\gamma^\tau (2\tilde{\mu} s - \tilde{\mu}) + |1 - \gamma^\tau|\bigr)$$
  is a positive constant.
- **Issue**: At the equality case $s = (1 + 1 / \tilde{\mu}) / 2$ (with $\tilde{\mu} > 0$), one has $2\tilde{\mu} s - \tilde{\mu} = 1$, so the admissible step-size interval is $(0, 1)$, $|1 - \gamma^\tau| = 1 - \gamma^\tau$, and
  $$\gamma^\tau (2\tilde{\mu} s - \tilde{\mu}) + |1 - \gamma^\tau| = \gamma^\tau + (1 - \gamma^\tau) = 1,$$
  yielding $c^\tau = -\log 1 = 0$ identically on $(0, 1)$ rather than a positive constant. Appendix C (`LISTA.tex`, line 1504) itself uses the strict inequality $s < (1 + 1 / \tilde{\mu}) / 2$.
- **Lean 4 counterexamples**:
  - `Papers.arxiv_2106_10426.erratum2_alistaRate_zero_at_boundary` (`Papers/arxiv_2106_10426/AlistaGsParams.lean`) proves `alistaRate μ s γ = 0` for any $\mu > 0$, $(s : \mathbb{R}) = (1 + 1 / \mu) / 2$, and $\gamma \in (0, 2 / (1 + 2\mu s - \mu))$.
  - `Papers.arxiv_2106_10426.erratum2_tetrahedron_counterexample` (`Papers/arxiv_2106_10426/AlistaGs.lean`) realizes this boundary on the explicit column-normalized $3 \times 4$ regular tetrahedron dictionary `tetrahedronDict` (normalized columns, generalized mutual coherence $\tilde{\mu} = 1 / 3$), $s = 2 = (1 + 1 / \tilde{\mu}) / 2$, valid `AlistaGsGoodParameters` (`W = tetrahedronDict`), and $\gamma^\tau = 1 / 2 \in (0, 1)$, proving `alistaRate (1 / 3) 2 (1 / 2) = 0`.
- **Formalization**: `Papers.arxiv_2106_10426.thm_convergence2` (`Papers/arxiv_2106_10426/AlistaGs.lean`) enforces the strict Appendix C sparsity hypothesis `(s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2` (together with `0 < S.generalizedMutualCoherence` and `1 ≤ s`), under which `0 < alistaRate ...` holds strictly for every $\tau$ (`alistaRate_pos`) and linear convergence follows.

### Note 3: Row-Wise vs. Column-Wise Weight Norm in Eq. (31) and Section IV-C (`LISTA.tex`, lines 834, 846–847, 860, 863, 865)

- **Source location**: `LISTA.tex`, Section IV-B (Eq. (31), line 834, with $C_W = \max_{k \ge 0} \|\bm{W}^k\|_{2,1}$ at line 836) and Section IV-C (lines 846–847, 860, 863, 865) (`arXiv:2106.10426v1`).
- **Source statement**: Summing the active-row bound Eq. (30) (line 819) over $i \in \mathcal{I} = \mathrm{supp}(\psi(\tilde{\bm{X}}^\natural))$ yields the noise term $\|\tilde{\bm{Z}}\|_F \sum_{i \in \mathcal{I}} \|\bm{W}^k[:,i]\|_2$. Line 834 (Eq. (31)) writes $+\,\sigma C_W$ with $C_W = \max_{k \ge 0} \|\bm{W}^k\|_{2,1}$ (the row-wise mixed $\ell_{2,1}$ norm, line 836). Section IV-C carries $+\,\sigma C_W$ into lines 846–847 and deduces the error bound with numerator $(s + 1) C_W$ and $C = \frac{(s + 1) C_W}{1 + \tilde{\mu} - 2\tilde{\mu} s}$ in lines 860, 863, and 865.
- **Issue**: Under the paper's row-wise definition $\|\bm{W}^k\|_{2,1} = \sum_r \|\bm{W}^k[r,:]\|_2$, each individual column satisfies $\|\bm{W}^k[:,i]\|_2 \le \|\bm{W}^k\|_{2,1} \le C_W$, so summing over $|\mathcal{I}|$ active rows gives $|\mathcal{I}| \sigma C_W \le s \sigma C_W$ (producing numerator $2s C_W$ once $\theta^k$ is substituted), whereas the column-norm sum $\sum_{i \in \mathcal{I}} \|\bm{W}^k[:,i]\|_2$ can strictly exceed $\|\bm{W}^k\|_{2,1}$ (and hence $C_W$) whenever $|\mathcal{I}| \ge 2$ and $s \ge 2$. Consequently, the literal $+\,\sigma C_W$ bounds (lines 834, 846–847) and the $(s + 1) C_W$ numerator (lines 860, 863, 865) fail under `ListaGscpGoodParameters` and all Theorem 2 standing assumptions.
- **Lean 4 counterexample**: `Papers.arxiv_2106_10426.erratum3_mid2_and_noise_const_counterexample` (`Papers/arxiv_2106_10426/ListaGscp.lean`) constructs a block-diagonal column-normalized $(2 + 5) \times (2 + 5)$ dictionary `S` (`S ∈ Matrix.unitColNormSet`, $\tilde{\mu}(S) = 1 / 4$), sparsity $s = 2 < (1 + 1/\tilde{\mu})/2$, $\beta = 2000$, $\sigma = 1$, valid `ListaGscpGoodParameters (r := Fin 1) S 2000 2 1 W theta` (`C_W = weightSeqL21Sup W < 40`), and `(Xnat, Z) ∈ signalNoiseClass 2000 2 1` (`Xnat.nonzeroRowFinset.card = 2`), proving that the paper's literal $+\,\sigma C_W$ bounds fail at $k = 0$ (lines 834 and 846–847) and both the polynomial and exponential $(s + 1) C_W$ bounds fail at $k + 1 = 31$ (lines 860, 863, and 865).
- **Adjusted formulations**:
  1. **Row-wise $C_W = \sup_k \|\bm{W}^k\|_{2,1}$ (`ListaGscpGoodParameters`)**: `rowL2L1Norm_listaGSCPIter_succ_le` proves the sharp bound with `+ (Xnat.nonzeroRowFinset.card : ℝ) * σ * weightSeqL21Sup W`, `supListaGscpL21Err_succ_le` proves `+ 2 * s * σ * weightSeqL21Sup W`, and `supListaGscpL21Err_le_geom`, `listaGscpNoiseConst`, and `thm_convergence1` establish Theorem 2 with `2 * s` replacing `s + 1`.
  2. **Column-wise $C_{W,\mathrm{col}} = \sup_k \|(\bm{W}^k)^T\|_{2,1}$ (`ListaGscpGoodParametersCol`)**: measuring weight norms column-wise via `weightSeqColL21Sup W` directly bounds $\sum_{i \in \mathcal{I}} \|\bm{W}^k[:,i]\|_2 \le \|(\bm{W}^k)^T\|_{2,1}$, preserving `+ σ * weightSeqColL21Sup W` and the `(s + 1)` factor in `rowL2L1Norm_listaGSCPIter_succ_le_col`, `supListaGscpL21Err_le_geom_col`, `listaGscpColNoiseConst`, and `thm_convergence1_col`.

## Source & Attribution

- **Title**: *Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical Guarantee*
- **Author(s)**: Yandong Shi, Hayoung Choi, Yuanming Shi, Yong Zhou
- **Copyright**: Copyright © 2021 Yandong Shi, Hayoung Choi, Yuanming Shi, Yong Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10426 (`arXiv:2106.10426v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2106_10426.lean`](Papers/arxiv_2106_10426/) — root export importing all eight paper modules.
- [`Papers/arxiv_2106_10426/Model.lean`](Papers/arxiv_2106_10426/Model.lean) — complex-to-real block transformations (`realifyMat`, `Matrix.realify`), Frobenius-isometric row grouping (`matRowPiLpEquiv`, `Matrix.rowVec`), bridges to canonical `Matrix.rowL2Norm`, `Matrix.nonzeroRowFinset`, and `Matrix.rowL2L1Norm`, complex mixed $\ell_{2,1}$ norm, and the multidimensional shrinkage-thresholding operator (`msto`) defined via `Optimization.blockSoftThreshold`.
- [`Papers/arxiv_2106_10426/Networks.lean`](Papers/arxiv_2106_10426/Networks.lean) — massive access preamble signal model, complex-vs-real Group LASSO objective sandwich (`complexGroupLassoObj_le_realGroupLassoObj`, `realGroupLassoObj_realify_le`), proximal optimality of ISTA-GS (`istaGSIter_succ_isMinOn_prox`), LISTA-GS (`listaGSIter`), LISTA-GSCP (`listaGSCPIter`), ALISTA-GS (`alistaGSIter`), signal-noise sets (`signalNoiseClass`, `boundedSignalNoiseClass`), and training loss (`trainingLoss`).
- [`Papers/arxiv_2106_10426/Theorem1.lean`](Papers/arxiv_2106_10426/Theorem1.lean) — necessary conditions for LISTA-GS noiseless recovery: Theorem 1 (`thm_main1`), strengthened pointwise variant (`thm_main1_pointwise`), and non-vacuity witness (`thm_main1_nonvacuous`).
- [`Papers/arxiv_2106_10426/Coherence.lean`](Papers/arxiv_2106_10426/Coherence.lean) — canonical bridges to `PaperLib.Analysis.Matrix.MetricProjection` (`Matrix.unitColNormSet`), `PaperLib.Analysis.Matrix.SymmVec` (`Matrix.entryMaxNorm`), and `PaperLib.Optimization.Sparse.GeneralizedMutualCoherence` (`Matrix.offDiagMax`, `Matrix.IsUnitDiagQuasiInverse`, `Matrix.generalizedMutualCoherence`, `Matrix.optimalCoherenceWeights`), Chen et al. (2018) Lemma 1 generalized to arbitrary nonzero-column dictionaries (`nonempty_goodWeightSet`), PGD objective decomposition (`pgdObj_eq_card_add_offDiag`), and overcomplete dictionary witnesses.
- [`Papers/arxiv_2106_10426/ListaGscpParams.lean`](Papers/arxiv_2106_10426/ListaGscpParams.lean) — repaired Lemma 1 MSTO row-norm identity (`rowL2Norm_msto_eq_max`, `rowL2Norm_msto_eq_sub`), Note 1 counterexample (`erratum1_msto_rowL2Norm_sub_counterexample`), layer error supremum (`supListaGscpL21Err`), uniform weight bounds (`minGoodWeightMaxNorm`), Definition 2 (`ListaGscpGoodParameters`, `ListaGscpGoodParametersCol`), and parameter existence (`exists_listaGscpGoodParameters`, `exists_listaGscpGoodParametersCol`).
- [`Papers/arxiv_2106_10426/ListaGscp.lean`](Papers/arxiv_2106_10426/ListaGscp.lean) — Lemma 2 no-false-positive property (`lemma1_no_false_positives`; Appendix B heading has an author typo "Proof of Lemma 1"), Note 3 counterexample (`erratum3_mid2_and_noise_const_counterexample`), active-row and dataset recursive error bounds (Eqs. (30)–(31)), Theorem 2 (`thm_convergence1`, `thm_convergence1_col`), noiseless corollary (`thm_convergence1_noiseless`), and joint non-vacuity witness (`thm_convergence1_nonvacuous`).
- [`Papers/arxiv_2106_10426/AlistaGsParams.lean`](Papers/arxiv_2106_10426/AlistaGsParams.lean) — Definition 3 (`AlistaGsGoodParameters`), dataset supremum (`supAlistaGsL21Err`), existence of good thresholds (`exists_alistaGsGoodParameters`), ALISTA-GS contraction factor and rate (`alistaContraction`, `alistaRate`), Remark 3 step-size optimality (`remark3_optimal_step_size`), and algebraic Note 2 boundary refutation (`erratum2_alistaRate_zero_at_boundary`).
- [`Papers/arxiv_2106_10426/AlistaGs.lean`](Papers/arxiv_2106_10426/AlistaGs.lean) — Appendix C induction proof (`alistaGs_no_false_positives`, `supAlistaGsL21Err_succ_le`), Theorem 3 (`thm_convergence2`, `exists_alistaGs_convergence`), equiangular $3 \times 4$ tetrahedron counterexample for Note 2 (`erratum2_tetrahedron_counterexample`), and joint non-vacuity witness (`thm_convergence2_nonvacuous`).

## Main Results & Source Correspondence

All line numbers below refer to `LISTA.tex` (`arXiv:2106.10426v1`):

| Paper item | Source location | Lean declaration(s) |
| --- | --- | --- |
| Complex/real signal model & Group LASSO | Sections I-B, II-A–B; Eqs. (4)–(6) & Section III-A-3 Remark 1 | `realify_mul_realifyMat`, `complexGroupLassoObj_le_realGroupLassoObj`, `realGroupLassoObj_realify_le` |
| MSTO & ISTA-GS / LISTA-GS / LISTA-GSCP / ALISTA-GS | Sections II-C, III-A; Eqs. (7)–(8), (10), (13), (15) | `msto`, `istaGSIter_succ_isMinOn_prox`, `listaGSIter`, `listaGSCPIter_eq_listaGSIter`, `alistaGSIter_eq_listaGSCPIter` |
| Theorem 1 (LISTA-GS necessary conditions) | Section III-A (III-A-2), Eqs. (11)–(12) (L530–538) & Appendix A (L1158–1370) | `thm_main1`, `thm_main1_pointwise`, `thm_main1_nonvacuous` |
| Definition 1 & good weight existence | Section IV-A, Eqs. (20)–(22) (L694–715) & Section III-A-3 PGD Eq. (14) (L566–569) | `Matrix.unitColNormSet`, `Matrix.generalizedMutualCoherence`, `goodWeightSet`, `nonempty_goodWeightSet`, `pgdObj_eq_card_add_offDiag` |
| Definition 2 (LISTA-GSCP good parameters) | Section IV-A, Eq. (23) (L719–730) | `ListaGscpGoodParameters`, `ListaGscpGoodParametersCol`, `exists_listaGscpGoodParameters` |
| Lemma 1 (MSTO row-norm identity, repaired) | Section IV-B, Eq. (25) (L754–760) | `rowL2Norm_msto_eq_max`, `rowL2Norm_msto_eq_sub`, `erratum1_msto_rowL2Norm_sub_counterexample` |
| Lemma 2 (No false positives; Appendix B heading typo "Proof of Lemma 1") | Section IV-B, Eq. (26) (L767–780) & Appendix B (L1372–1417) | `lemma1_no_false_positives`, `listaGSCPIter_row_eq_zero_of_notMem_nonzeroRowFinset` |
| Theorem 2 (LISTA-GSCP convergence) | Section IV, Eq. (19) & Sections IV-A–C, Eqs. (30)–(31) (L664–677, L783–878) | `thm_convergence1`, `thm_convergence1_col`, `erratum3_mid2_and_noise_const_counterexample`, `thm_convergence1_noiseless`, `thm_convergence1_nonvacuous` |
| Definition 3 (ALISTA-GS good parameters) | Section IV-D, Eq. (35) (L884–892) | `AlistaGsGoodParameters`, `goodAlistaGsTheta`, `exists_alistaGsGoodParameters` |
| Theorem 3 (ALISTA-GS convergence) | Section IV-D (L895–909) & Appendix C (L1418–1516) | `thm_convergence2`, `exists_alistaGs_convergence`, `thm_convergence2_nonvacuous`, `erratum2_tetrahedron_counterexample` |
| Remark 3 (Optimal step size $\gamma^\tau = 1$) | Section IV-D (L914–916) | `remark3_optimal_step_size` |

## Scope

- Every theorem and lemma in `Papers/arxiv_2106_10426/` is completely proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers from `Mathlib`, `TauCeti.Analysis.Matrix.Frobenius`, `TauCeti.LinearAlgebra.Matrix.Realify`, `PaperLib.Analysis.Matrix.MetricProjection`, `PaperLib.Analysis.Matrix.SparsityNorm`, `PaperLib.Analysis.Matrix.SymmVec`, `PaperLib.LinearAlgebra.Matrix.Spark`, `PaperLib.LinearAlgebra.TensorUnfolding.MatrixSpectral`, `PaperLib.Optimization.FirstOrder.GroupSparse`, and `PaperLib.Optimization.Sparse.GeneralizedMutualCoherence`.
- Three mathematical discrepancies in `LISTA.tex` (`arXiv:2106.10426v1`) — the missing $\max(\cdot, 0)$ clamp and $\theta^k$ superscript in Lemma 1 (Eq. (25), L754–760), the non-strict sparsity inequality $s \le (1 + 1/\tilde{\mu})/2$ in Theorem 3 (L898 vs. strict L1504), and the row-wise vs. column-wise weight norm mismatch in Eq. (31) (L834) and Section IV-C (L846–847, L860, L863, L865) — are explicitly refuted by Lean counterexamples and repaired cleanly in `## Formalization Notes`.
- Section V of the paper reports empirical numerical simulation plots (NMSE / recovery performance comparisons) with no mathematical claims; those experimental figures are outside the formal scope.
