# Formalization of `arXiv:2104.11396v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Linjian Ma and Chao Yang, *"Low Rank Approximation in Simulations of
Quantum Algorithms"* (`arXiv:2104.11396v1`).

## Source & Attribution

- **Title**: *Low Rank Approximation in Simulations of Quantum Algorithms*
- **Author(s)**: Linjian Ma, Chao Yang
- **Copyright**: Copyright © 2021 Linjian Ma, Chao Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11396 (`arXiv:2104.11396v1`); arXiv cs.CE (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All declarations live inside `namespace Papers.arxiv_2104_11396` and are proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compiled mathematical
definition, algorithm formulation, lemma, proposition, theorem, and proof across Sections 2–7 and
Appendices A–B of `arXiv:2104.11396v1` is formalized and exported through `Papers.arxiv_2104_11396`.

- **Sections formalized in full**:
  - **§2–§3 (`circuit.tex`, `qsimulate.tex`)**: Multi-qubit CP decompositions, rank-1 product states,
    elementary single-qubit / SWAP / multi-controlled gates, gate-level CP-rank invariance and
    controlled-gate rank-doubling bounds, and exact rank-2 Bell-state witnesses (`Defs.lean`, `Gates.lean`).
  - **§4 (`low-rank.tex`)**: Rank-truncated simulation (Algorithm 1, Section 4.1), fidelity estimation
    (Section 4.3), direct elimination of scalar multiples (cosine collinearity,
    rank strictly decreasing under collinear pairs), CP-ALS mode matricization, Khatri–Rao / Hadamard
    Gram matrix, MTTKRP, normal equations, alternating sweep monotonicity, and exact
    CP inner-product / Frobenius-norm / fidelity identities (`Defs.lean`, `LowRank.lean`,
    `QuantumWalkBase.lean`).
  - **§5.1 (`qft.tex`)**: QFT and $\mathrm{QFT}^{-1}$ circuits (Fig. 1), unitary DFT equivalence
    under MSB-first indexing, **Theorem 5.1**, and $l$-sparse linear combinations
    (`QFT.lean`).
  - **§5.2 & Appendix A (`qft.tex`, `appendix.tex`)**: Phase estimation circuit (Fig. 2), pre-QFT
    rank-1 first-register evolution, exact grid rank-1 intermediate states, Cleve et al. modular
    amplitude tail bound `< 1/(2k - 1)`, **Theorem A.1** under both $\mathrm{QFT}^{-1}$
    and forward-QFT conventions, and $l$-eigenvector bounds (`PhaseEstimation.lean`,
    `PhaseEstimationApprox.lean`).
  - **§6 & Appendix B (`search.tex`, `appendix.tex`)**: Single- and multi-marked Grover search, Fig. 3
    circuit, invariant subspaces and CP-rank bounds ($\le 2$ and $\le a + 1$), 5-qubit two-marked
    elimination example, **Theorem B.1**, rank-2 approximate Grover
    simulation, and **Theorem B.2** with its
    concrete non-vacuity witness (`Grover.lean`, `GroverApprox.lean`).
  - **§7 (`qwalk.tex`)**: Coined 1D walk, general Szegedy quantum walk operators ($U^{(d)}, S,
    U^{(w)}, U^{(o)}, U^{(s)}$), complete graph with self-loops (§7.1, Fig. 3-based 11-gate search
    circuit and `cpRank ≤ 2`), complete bipartite graph $K_{N_1,N_2}$ (§7.2, eqs. 7.14–7.19,
    unnumbered initial state, Fig. 4 gate-by-gate circuit, 4D invariant subspace, `cpRank ≤ 4`,
    and $n_1 = 2$ witness), and cyclic / circulant graphs (§7.3, Fig. 5 shift circuits, Loke–Wang
    block diagonalization eq. 7.24, and Figs. 6–7 $K^{(b)}$ and walk circuits)
    (`QuantumWalkBase.lean`, `QuantumWalkComplete.lean`, `QuantumWalkBipartite.lean`,
    `QuantumWalkBipartiteRank.lean`, `QuantumWalkCyclic.lean`, `QuantumWalkCyclicCircuits.lean`).
- **Non-theorem prose sections**: Section 8 (`compare.tex`, asymptotic FLOP/memory table), Section 9
  (`exps.tex`, empirical Koala NumPy/CuPy simulation tables), Section 10 (`conclusion.tex`), and
  Acknowledgements (`ack.tex`) contain asymptotic cost summaries and experimental benchmarks rather
  than mathematical theorems or proofs; all asymptotic complexity claims correspond directly to the
  explicit gate counts, CP-rank bounds, and O(Rsn) / MTTKRP formulas proved in the modules above.
- **Compiled source discrepancies**: Compiled typographical, gate-count, and sign/normalization
  discrepancies in `arXiv:2104.11396v1` are verified with explicit counterexamples and proved
  repairs in Lean; see [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2104_11396.lean](Papers/arxiv_2104_11396/) — root export umbrella importing all 14 modules below.
- [Defs.lean](Papers/arxiv_2104_11396/Defs.lean) — `qubitTensorEquiv`, `pureQubitState`, `CPFactorData`, `cpEval`, `cpRank`,
  `circuitEvolution`, `simEvolution`, `stateFidelity`, `localFidelity`.
- [Gates.lean](Papers/arxiv_2104_11396/Gates.lean) — elementary $1$-qubit gates and projectors, `singleQubitGate`,
  `swapQubits`, `controlledGate`, `controlOnZeroGate`, `multiControlledGate`, and CP-rank gate laws.
- [LowRank.lean](Papers/arxiv_2104_11396/LowRank.lean) — `cpCosAngle`, `directElimination`, `modeMatricize`,
  `alsKhatriRao`, `alsObjective`, `alsGamma`, `alsMTTKRP_cpEval`, `cpAlsStep`, `cpAlsSweep`,
  `cpInnerMatrix`, `stateFidelity_cpEval`, `norm_cpEval`, and
  `cpInner_sq_ne_stateFidelity_counterexample`.
- [QFT.lean](Papers/arxiv_2104_11396/QFT.lean) — `bitVecToNat`, `bitVecEquivFin`, `qftLinearIsometry`, `qftGateList`,
  `invQftGateList`, `qftSwapGates_length`, `sum_qftStagePhaseGates_length`, `qftPreSwapGates_length`,
  `qftGateList_length`, `qft_qfttex_gateCount_witness`, `qftCircuit_output_eq`,
  `cpRank_qftCircuit_ket_eq_one` (Theorem 5.1), and $l$-sparse / inverse-QFT rank laws.
- [PhaseEstimation.lean](Papers/arxiv_2104_11396/PhaseEstimation.lean) — `qpeFirstRegPreQFT`, `qpeInputState`,
  `qpeOutputState`, exact grid rank-1 theorem `cpRank_invQftCircuit_qpe_exact_eq_one`, and shifted
  modular amplitude tail bound `sum_qpeShiftedAmplitude_tail_lt`.
- [PhaseEstimationApprox.lean](Papers/arxiv_2104_11396/PhaseEstimationApprox.lean) — `exists_lowRank_qpe_intermediate_approx`
  and `exists_lowRank_qpe_forwardQft_intermediate_approx` (Theorem A.1),
  `qpeInvQft_multiEigen_approx`, and `qpe_eq55_invQft_ne_qpeOutputState`.
- [Grover.lean](Papers/arxiv_2104_11396/Grover.lean) — `uniformSuperposition`, `groverOracle`, `groverDiffuser`, `groverIter`,
  `fig3_neg_groverDiffuser`, `grover_eq61_order_ne_eq67`, `cpRank_groverSingle_intermediate_le_two`,
  `cpRank_groverIter_le_card_succ`, 5-qubit two-marked elimination, and `thm_grover_step_rank`
  (Theorem B.1).
- [GroverApprox.lean](Papers/arxiv_2104_11396/GroverApprox.lean) — `groverBasisChange_conj_eq_rot_add_perturb`,
  `grover_eqB8_matrices_ne_eqB9`, `groverRank2Trajectory`, `thm_grover_approximate` (Theorem B.2),
  and `thm_grover_approximate_witness`.
- [QuantumWalkBase.lean](Papers/arxiv_2104_11396/QuantumWalkBase.lean) — `kronOpEval`, `cpRank_kronOpEval_le`, `leftShiftMat`,
  `rightShiftMat`, `coinedWalk1D`, `szegedyPhi`, `szegedyEdgeState`,
  `szegedySwap`, `szegedyDiffuser`, `szegedyWalk`, `szegedyOracle`, `szegedySearch`,
  `graphTransitionMatrix`, `twoRegEquivEdge`.
- [QuantumWalkComplete.lean](Papers/arxiv_2104_11396/QuantumWalkComplete.lean) — `completeLoopTransitionMat`,
  `szegedySearch_completeLoop`, `completeLoopSearchCircuit_eq_szegedySearch`,
  `completeLoop_eq61_fig3_order_ne`, `cpRank_completeLoop_iter_le_two`,
  `cpRank_completeLoop_sublayer_le_two`, and `completeLoop_witness`.
- [QuantumWalkBipartite.lean](Papers/arxiv_2104_11396/QuantumWalkBipartite.lean) — `szegedyDiffuser_completeBipartite`,
  `bipartiteUd1_add_Ud2_eq_szegedyDiffuser`, `bipartiteFig4Ud_eq_neg_szegedyDiffuser`,
  `bipartiteFig4Swap_eq_szegedySwap`, `bipartiteFig4Walk_eq_neg_szegedyWalk`,
  `bipartiteFig4Search_eq_szegedySearch`, `bipartiteOracleEq717_ne_szegedyOracle`, and
  `bipartiteOracleEq717_eq_on_oppositePart`.
- [QuantumWalkBipartiteRank.lean](Papers/arxiv_2104_11396/QuantumWalkBipartiteRank.lean) — `bipartiteInvariantSpan`,
  `bipartiteInitState`, `cpRank_bipartiteInitState_eq_two`,
  `cpRank_bipartiteFig4Search_prefix_le_four`, `bipartiteSearchSublayer_five_mul`,
  `cpRank_bipartiteSearch_iter_le_four`, and `bipartiteWalk_witness`.
- [QuantumWalkCyclic.lean](Papers/arxiv_2104_11396/QuantumWalkCyclic.lean) — `ctrlIncShift_eq_leftShiftMat`,
  `ctrlDecShift_eq_rightShiftMat`, `cyclicAvoidTransitionMat`,
  `cyclicAvoidSqrtPrintedMat_not_colStochastic`, `graphTransitionMatrix_circulantGraph`,
  `szegedyDiffuser_cyclicAvoidTransitionMat`, `lokeWangUt`, and `lokeWangUt_conj_szegedyDiffuser`.
- [QuantumWalkCyclicCircuits.lean](Papers/arxiv_2104_11396/QuantumWalkCyclicCircuits.lean) — `kbCircuit_ket_zero` (Fig. 6),
  `fig7ShiftDec_eq_ctrlRightShift`, and `fig7Walk_eq_neg_szegedyWalk` (Fig. 7).
- [Formalization Notes](#formalization-notes) — compiled source statement discrepancies, counterexamples, and repairs.

## Canonical Shared Infrastructure

Reused carriers and theorems from `Mathlib` and `PaperLib` (zero local duplicates):

- `QuantumInformation.QubitSpace`, `QuantumInformation.ket`, `QuantumInformation.IsNormalizedState`
  (`PaperLib.LinearAlgebra.QuantumInformation.{Defs,Basic}`)
- `PiTensorProduct.tensorRank`, `PiTensorProduct.HasTensorRankAtMost`
  (`PaperLib.LinearAlgebra.PiTensorProduct.SegreCone`)
- `Matrix.outerProd`, `Matrix.modeEndo`, `Matrix.multilinearContract`
  (`PaperLib.LinearAlgebra.TensorProduct.{OuterProduct,ModeProduct}`)
- `Matrix.piKhatriRao`, `Matrix.pinv`, `Matrix.dftMatrix`, `Matrix.IsColStochastic`
  (`PaperLib.LinearAlgebra.Matrix.{CrossApproximation,GeneralizedInverse,Spark}`,
  `PaperLib.LinearAlgebra.KhatriRao.Factorization`)
- `QuantumQuery.reflectUnitVec`, `QuantumQuery.phaseFlip`, `QuantumQuery.qftPhase`
  (`PaperLib.Computability.QuantumQuery.PhaseEstimation`)
- `SimpleGraph.adjMatrix`, `completeBipartiteGraph`, `SimpleGraph.circulantGraph`,
  `Matrix.circulant`, `Matrix.kronecker`, `Matrix.hadamard` (`Mathlib`)

## Formalization Notes

All counterexamples, separation witnesses, and repaired identities below are formalized in
`namespace Papers.arxiv_2104_11396` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) against `arXiv:2104.11396v1`.

### 1. Complex modulus omitted in CP local fidelity (`low-rank.tex:231-235`)

- **Source statement**: Section 4.3, Eq. (4.13) prints
  $$f_i = \left[ e^{\mathrm{T}} \left( \bigast_{j=1}^n (B^{(j)\mathrm{T}} A^{(j)\dagger}) \right) e \right]^2.$$
- **Discrepancy**: For complex factor matrices $A^{(j)}, B^{(j)} \in \mathbb{C}^{2 \times R}$, the
  entry sum $e^{\mathrm{T}} (\bigast_j B^{(j)\mathrm{T}} A^{(j)\dagger}) e = \langle \psi_A | \psi_B \rangle$
  is in $\mathbb{C}$ and need not be real, so squaring without complex modulus $|\cdot|^2$ can yield
  negative or non-real values rather than state fidelity $\mathcal{F} = |\langle \psi_A | \psi_B \rangle|^2 \in [0, 1]$.
- **Lean witness & repair (`Papers/arxiv_2104_11396/LowRank.lean`)**:
  - `Papers.arxiv_2104_11396.cpInner_sq_ne_stateFidelity_counterexample`: $1$-qubit rank-$1$
    normalized witness with $|0\rangle$ and $i|0\rangle$ giving $i^2 = -1 \ne 1 = \mathcal{F}$.
  - `Papers.arxiv_2104_11396.stateFidelity_cpEval` and
    `Papers.arxiv_2104_11396.localFidelity_eq_cpInnerMatrix`: exact modulus-squared identity
    $\mathcal{F}(\mathrm{cpEval}(A), \mathrm{cpEval}(B)) = \|\sum_{r_1, r_2} (\mathrm{cpInnerMatrix}\,A\,B)_{r_1, r_2}\|^2$.

### 2. QFT / $\mathrm{QFT}^{-1}$ Fourier kernel sign in Phase Estimation (`qft.tex:100-112`, `appendix.tex:27-32`)

- **Source statement**: `qft.tex`, Eq. (5.1) defines
  $F^{(N)}_{x,k} = N^{-1/2} \omega_N^{xk}$ with $\omega_N = e^{-2\pi i / N}$ (matching Eq. (2.3)
  $R_n = \mathrm{diag}(1, e^{-2\pi i / 2^n})$). Under this convention, `qft.tex`, Eq. (5.4)
  prepares
  $2^{-n/2} \bigotimes_{j=n-1}^0 (|0\rangle + e^{2\pi i 2^j \theta}|1\rangle)$, and Eq. (5.5)
  / `appendix.tex`, Eq. (A.3) writes the
  output of $\mathrm{QFT}^{-1}$ as
  $2^{-n} \sum_{x=0}^{2^n-1} \sum_{k=0}^{2^n-1} e^{-\frac{2\pi i k}{2^n}(x - 2^n\theta)} |x\rangle$.
- **Discrepancy**: With $F^{(N)}_{x,k} = N^{-1/2} e^{-2\pi i x k / N}$, the amplitude
  $2^{-n}\sum_k e^{-\frac{2\pi i k}{2^n}(x - 2^n\theta)}$ arises from applying the **forward**
  transform $F^{(2^n)}$ to Eq. (5.4); applying $(F^{(2^n)})^{-1} = (F^{(2^n)})^{\mathrm{H}}$ to
  Eq. (5.4) instead produces $e^{+\frac{2\pi i k}{2^n}(x + 2^n\theta)}$ (and matches Eq. (5.5)
  under $(F^{(2^n)})^{-1}$ when the pre-QFT oracle uses $U^{-1}$ / phase $-\theta$).
- **Lean witness & both-convention proofs (`PhaseEstimation.lean`, `PhaseEstimationApprox.lean`)**:
  - `Papers.arxiv_2104_11396.qpe_eq55_invQft_ne_qpeOutputState`: explicit $n = 2$,
    $\theta = 1/4$ witness separating `(qftLinearIsometry 2).symm (qpeInputState 2 (1/4))` from
    `qpeOutputState 2 (1/4)`.
  - `Papers.arxiv_2104_11396.invQft_qpeInputState_eq_sum_ket` and
    `Papers.arxiv_2104_11396.qpeOutputState_eq_sum_ket`: exact amplitude characterizations under
    both sign conventions.
  - `Papers.arxiv_2104_11396.exists_lowRank_qpe_intermediate_approx` and
    `Papers.arxiv_2104_11396.exists_lowRank_qpe_forwardQft_intermediate_approx`: full Theorem A.1
    low-rank intermediate-state approximations proved for both $\mathrm{QFT}^{-1}$
    and forward-QFT circuits.

### 3. Grover operator order, Eq. (B.2) LHS typo, and circuit $-1$ phases (`search.tex:13-16,72-88,104-107`, `appendix.tex:75-83`)

- **Source statements**:
  1. `search.tex:13-16`, Eq. (6.1) prints $U^{(g)} = U^{(o)} U^{(d)}$, whereas
     `search.tex:104-107` (Eq. (6.7)), Fig. 3 (`search.tex:72-88`),
     `appendix.tex:102-113` (Eqs. (B.5)–(B.6)), and `qwalk.tex:135-137` (Eq. (7.13)) evaluate
     $U^{(g)} = U^{(d)} U^{(o)}$ (acting on $|h\rangle$ and $|A\rangle, |B\rangle$).
  2. `appendix.tex:75-83`, Eq. (B.2) prints $U^{(g)}$ on the left-hand side
     of the phase-flip product $CU^{(y^{(1)})} \cdots CU^{(y^{(a)})}$ defining the oracle $U^{(o)}$
     in Eq. (B.3).
  3. Circuit diagrams: Fig. 3 (`search.tex:76`) explicitly annotates `-U_d`, while Fig. 4
     (`qwalk.tex:148-163`) labels its diffusion blocks $U^{(d_1)}, U^{(d_2)}$ and Fig. 7
     (`qwalk.tex:329-350`) draws $D$ as `X`–`ctrlo Z`–`X`, which implement $-U^{(d)}$ and
     $-D = -(2|0^n\rangle\langle 0^n| - I)$ (hence $-U^{(w)}$), respectively.
- **Lean witnesses & repairs (`Grover.lean`, `QuantumWalkComplete.lean`, `QuantumWalkBipartite.lean`, `QuantumWalkCyclicCircuits.lean`)**:
  - `Papers.arxiv_2104_11396.grover_eq61_order_ne_eq67` and
    `Papers.arxiv_2104_11396.completeLoop_eq61_fig3_order_ne`: $n = 2$ non-commutativity
    separations between $U^{(o)} U^{(d)}$ and $U^{(d)} U^{(o)}$.
  - `Papers.arxiv_2104_11396.groverIter` ($= U^{(d)} U^{(o)}$),
    `Papers.arxiv_2104_11396.groverOracle_eq_foldr_basisPhaseFlip`, and
    `Papers.arxiv_2104_11396.groverOracle_eq_sub_sum_pureProjector`.
  - Exact circuit-sign theorems: `Papers.arxiv_2104_11396.fig3_neg_groverDiffuser`,
    `Papers.arxiv_2104_11396.completeLoopSearchCircuit_eq_szegedySearch` (two $-1$ factors cancel),
    `Papers.arxiv_2104_11396.bipartiteFig4Ud_eq_neg_szegedyDiffuser`,
    `Papers.arxiv_2104_11396.bipartiteFig4Walk_eq_neg_szegedyWalk`,
    `Papers.arxiv_2104_11396.bipartiteFig4Search_eq_szegedySearch` (two $-1$ factors cancel in
    $U^{(o)} U^{(w)} U^{(w)}$), and `Papers.arxiv_2104_11396.fig7Walk_eq_neg_szegedyWalk`.

### 4. Squared basis-change matrices in Grover Theorem B.2 (`appendix.tex:128-148`)

- **Source statement**: `appendix.tex`, Eq. (B.8) expresses $G'$ in the
  $\{|a\rangle, |b\rangle\}$ basis using
  $$\begin{bmatrix} 1 & 1/N \\ 0 & (N-1)/N \end{bmatrix}
    \begin{bmatrix} 1 & 2/\sqrt{N} \\ -2/\sqrt{N} & 1 - 4a/N \end{bmatrix}
    \begin{bmatrix} 1 & -1/(N-1) \\ 0 & N/(N-1) \end{bmatrix}.$$
- **Discrepancy**: Because $|h\rangle = \frac{1}{\sqrt{N}}|a\rangle + \sqrt{\frac{N-1}{N}}|b\rangle$,
  the off-diagonal and lower-right entries of the basis-change matrix $P$ and $P^{-1}$ are square
  roots ($1/\sqrt{N}$, $\sqrt{(N-1)/N}$, $-1/\sqrt{N-1}$, $\sqrt{N/(N-1)}$) rather than their
  squares printed in Eq. (B.8); multiplying the printed matrices does not yield Eq. (B.9).
- **Lean witness & repair (`Papers/arxiv_2104_11396/GroverApprox.lean`)**:
  - `Papers.arxiv_2104_11396.grover_eqB8_matrices_ne_eqB9`: explicit witness at $N = 4, a = 1$.
  - `Papers.arxiv_2104_11396.groverBasisChangeMat_mul_inv` and
    `Papers.arxiv_2104_11396.groverBasisChange_conj_eq_rot_add_perturb`: exact conjugation
    $P G' P^{-1} = R + E$ matching Eq. (B.9).

### 5. Bipartite oracle projection in Eq. (7.17) (`qwalk.tex:185-187`)

- **Source statement**: `qwalk.tex:185-187` (Eq. (7.17)) prints
  $$U^{(o)} = I - 2|0\rangle\langle 0| \otimes |x^*\rangle\langle x^*| \otimes |1\rangle\langle 1| \otimes I^{\otimes n_1},$$
  restricting the second register to vertices in $V_2$ (`|1⟩⟨1| ⊗ I^{⊗ n_1}`).
- **Discrepancy**: Eq. (7.7) defines the Szegedy oracle across the
  entire second register, $I - 2 \sum_{y \in V} |x^*, y\rangle\langle x^*, y| =
  I - 2|0\rangle\langle 0| \otimes |x^*\rangle\langle x^*| \otimes I^{\otimes (n_1+1)}$, so
  Eq. (7.17) differs from Eq. (7.7) on $(V_1, V_1)$ states such as $|0, x^*\rangle|0, 0\rangle$,
  while agreeing identically on all edge states supported away from $(V_1, V_1)$ (including the
  unnumbered 4D invariant span at `qwalk.tex:228-234`).
- **Lean witness & reconciliation (`Papers/arxiv_2104_11396/QuantumWalkBipartite.lean`, `QuantumWalkBipartiteRank.lean`)**:
  - `Papers.arxiv_2104_11396.bipartiteOracleEq717_ne_szegedyOracle` (also packaged in
    `Papers.arxiv_2104_11396.bipartiteWalk_witness`): explicit separation on $|0, x^*\rangle|0, 0\rangle$.
  - `Papers.arxiv_2104_11396.bipartiteOracleEq717_eq_on_oppositePart`: exact agreement with
    `szegedyOracle` on all states supported away from $(V_1, V_1)$.
  - `Papers.arxiv_2104_11396.bipartiteOracleGate_eq_szegedyOracle`: exact circuit oracle
    agreement with `szegedyOracle`.

### 6. Circulant transition normalization and shift-gate labels (`qwalk.tex:240-262,286-293`)

- **Source statements**:
  1. `qwalk.tex:286-293`, Eq. (7.20) writes $P_{yx} = \frac{1}{\sqrt{N-a}}$
     when $(y - x) \bmod N \ge a$ and $0$ otherwise.
  2. `qwalk.tex:240-262`, Fig. 5 draws a $1$-controlled circuit labeled $R$
     and a $0$-controlled circuit labeled $L$, whereas Eq. (7.2) (`qwalk.tex:23-44`) defines
     $L$ as the $+1$ shift $(L e_x = e_{x+1})$ and $R$ as the $-1$ shift $(R e_x = e_{x-1})$.
- **Discrepancies**:
  1. The Markov transition probability is $P_{yx} = \frac{1}{N-a}$ (so that column sums equal $1$
     and $\sqrt{P_{yx}} = \frac{1}{\sqrt{N-a}}$ in Eq. (7.4) yields Eqs. (7.22)–(7.23)); $1/\sqrt{N-a}$ is
     not column-stochastic for $N - a \ne 1$.
  2. Under `bitVecToNat` MSB-first ordering, Fig. 5's $1$-controlled gate (labeled $R$) increments
     by $+1 \bmod 2^n$ (`leftShiftMat` in Eq. (7.2)), while the $0$-controlled gate (labeled $L$)
     decrements by $-1 \bmod 2^n$ (`rightShiftMat` in Eq. (7.2)); Fig. 7 uses Fig. 5's convention
     (`ctrlDecShiftCircuit` as $L$ and `ctrlIncShiftCircuit` as $R$) in implementing $L^x$ and
     $R^x = (L^x)^\dagger$.
- **Lean witnesses & repairs (`QuantumWalkCyclic.lean`, `QuantumWalkCyclicCircuits.lean`)**:
  - `Papers.arxiv_2104_11396.cyclicAvoidSqrtPrintedMat_not_colStochastic`: witness at $N = 4, a = 1$
    (column sum $\sqrt{3} \ne 1$).
  - `Papers.arxiv_2104_11396.cyclicAvoidTransitionMat`,
    `Papers.arxiv_2104_11396.isColumnStochastic_cyclicAvoidTransitionMat`,
    `Papers.arxiv_2104_11396.graphTransitionMatrix_completeLoopFreeCirculant`, and
    `Papers.arxiv_2104_11396.szegedyDiffuser_cyclicAvoidTransitionMat`.
  - `Papers.arxiv_2104_11396.ctrlIncShift_eq_leftShiftMat`,
    `Papers.arxiv_2104_11396.ctrlDecShift_eq_rightShiftMat`, and
    `Papers.arxiv_2104_11396.fig7ShiftDec_eq_ctrlRightShift`.

### 7. QFT SWAP and controlled-phase gate counts (`qft.tex:34`)

- **Source statement**: `qft.tex:34` (`arXiv:2104.11396v1`, Section 5.1) states that an $n$-qubit
  QFT circuit (Fig. 1) *"consists of $n$ 1-qubit Hadamard gates, $\lfloor N/2 \rfloor$
  SWAP gates, and $n - 1$ controlled unitary ($R_i$) gates"* (with $N = 2^n$).
- **Discrepancy**: In the $n$-qubit QFT circuit (Fig. 1), wire reversal uses
  $\lfloor n/2 \rfloor$ SWAP gates (not $\lfloor N/2 \rfloor = 2^{n-1}$), and the $n$ stages contain
  $\sum_{i=0}^{n-1} (n - 1 - i) = n(n - 1)/2$ controlled-$R_i$ gates (not $n - 1$).
- **Lean witness & exact formulas (`Papers/arxiv_2104_11396/QFT.lean`)**:
  - `Papers.arxiv_2104_11396.qft_qfttex_gateCount_witness`: at $n = 3$, proves
    `(qftSwapGates 3).length = 1 ≠ 2 ^ 3 / 2` and
    `∑ i : Fin 3, (qftStagePhaseGates 3 i).length = 3 ≠ 3 - 1`.
  - `Papers.arxiv_2104_11396.qftSwapGates_length`,
    `Papers.arxiv_2104_11396.sum_qftStagePhaseGates_length`,
    `Papers.arxiv_2104_11396.qftPreSwapGates_length`, and
    `Papers.arxiv_2104_11396.qftGateList_length`.

### 8. Non-degeneracy hypotheses for controlled-gate CP rank in Eq. (3.4) (`qsimulate.tex`)

- **Source statement**: Section 3, Eq. (3.4) states that applying a 2-qubit controlled gate $CU$
  to a rank-1 pure product state whose control-qubit factor has two nonzero amplitudes produces a
  state of CP-rank $2$.
- **Discrepancy**: If the target-qubit factor $a^{(t)}$ is an eigenvector of $U$ (i.e.,
  $U a^{(t)} = \mu a^{(t)}$ for some $\mu \in \mathbb{C}$) or if any factor vanishes, the two
  summands in Eq. (3.4) are collinear (or zero) and the resulting state collapses to CP-rank at
  most $1$ rather than $2$.
- **Lean witness & repair (`Papers/arxiv_2104_11396/Gates.lean`)**:
  - `Papers.arxiv_2104_11396.cpRank_controlledGate_pure_one_witness`: explicit eigenstate witness
    ($|+\rangle \otimes |+\rangle$ under $\mathrm{CNOT}$) whose output has CP-rank $1$.
  - `Papers.arxiv_2104_11396.cpRank_controlledGate_pure_eq_two`: proves exact CP-rank $2$ under
    the non-vanishing factor hypotheses and the non-collinearity guard
    $\forall \mu \in \mathbb{C},\; U a^{(t)} \neq \mu a^{(t)}$.

### 9. Control-on-$0$ projector vs. solid-dot diagram convention in Eq. (2.6) (`circuit.tex`)

- **Source statement**: Section 2.2, Eq. (2.6) writes the multi-controlled unitary formula using
  the control-on-$0$ projector $E_1 = |0\rangle\langle 0|$, whereas the adjacent circuit diagram
  draws solid control dots (standard control-on-$1$, projector $E_2 = |1\rangle\langle 1|$).
- **Discrepancy**: The control-on-$0$ operator printed in Eq. (2.6) and the solid-dot
  (control-on-$1$) operator depicted in the diagram are distinct unitaries in general.
- **Lean witness & reconciliation (`Papers/arxiv_2104_11396/Gates.lean`)**:
  - `Papers.arxiv_2104_11396.ccu_solid_dot_ne_eq26`: explicit witness separating the solid-dot
    (control-on-$1$) multi-controlled gate from the Eq. (2.6) formula using $E_1$. Both
    control-on-$1$ (`controlledGate`, `multiControlledGate`) and control-on-$0$
    (`controlOnZeroGate`) gates are formalized explicitly in `Gates.lean`.
