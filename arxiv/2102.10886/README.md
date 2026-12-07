# Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided Multiuser Communication (`arXiv:2102.10886v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xinrong Guan, Qingqing Wu, and Rui Zhang, *"Anchor-Assisted Channel
Estimation for Intelligent Reflecting Surface Aided Multiuser Communication"*
(`arXiv:2102.10886v4`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero `sorry`s.

## Scope

This formalization covers all mathematical models, estimators, noiseless exact-recovery theorems,
sign-ambiguity reductions, Kronecker user-grouped sensing and Vandermonde/cyclic-window rank
guarantees, perturbation error decompositions, training-overhead and feedback-complexity formulas and
analytical inequalities (Table I), and 3D node-geometry path-loss inequalities in Sections II–V
and the Appendix of `arXiv:2102.10886v4`.

- **Empirical plots boundary**: The Monte Carlo simulation curves in Section V (Figs. 5–6) are
  numerical experiments rather than mathematical theorems; their underlying analytical overhead
  formulas, 3D path-loss inequalities, perturbation error equations, and Bochner-expectation NMSE
  metric are formalized.
- **Explicit hypotheses and formalization notes**: Necessary full-rank and nonvanishing channel
  conditions that are left implicit in the preprint prose are stated explicitly as theorem
  hypotheses, and four mathematical discrepancies in `arXiv:2102.10886v4` are documented with
  amended statements and compiling Lean counterexamples in
  `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Xinrong Guan, Qingqing Wu,
and Rui Zhang, *"Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided
Multiuser Communication"*, `arXiv:2102.10886v4`
(`manuscript_SingleColumn_arxiv.tex`), together with their
compiling Lean 4 counterexamples in
[`OverheadAndSimulation.lean`](Papers/arxiv_2102_10886/OverheadAndSimulation.lean) and their amended formulations.

---

### 1. Horizontal Block Concatenation Formula in Case 2 (Eqs. (23) and (25))

- **Source location**: `arXiv:2102.10886v4`, Section III-B, Case 2, Steps 2 and 3, Eqs. (23) and (25)
  (`manuscript_SingleColumn_arxiv.tex:444-446, 508-511`).
- **Note**: Having defined the stacked Kronecker sensing matrices
  $\mathbf{B}_1 \in \mathbb{C}^{M \tau_{4,1} \times M N}$ (for the first $L - 1$ groups of $M$
  users, with $\tau_{4,1} = N$) and
  $\mathbf{B}_2 \in \mathbb{C}^{M \tau_{4,L} \times M_1 N}$ (for the last group of $M_1$ users, with
  $\tau_{4,L} = \lceil M_1 N / M \rceil$), the text writes the horizontal concatenation of estimated
  cascaded user channels as
  $$[\hat{\mathbf{H}}_{bsu_1}, \dots, \hat{\mathbf{H}}_{bsu_M}] = \mathbf{B}_1 \mathrm{diag}(\hat{\mathbf{h}}_1), \qquad [\hat{\mathbf{H}}_{bsu_{\bar K + 1}}, \dots, \hat{\mathbf{H}}_{bsu_K}] = \mathbf{B}_2 \mathrm{diag}(\hat{\mathbf{h}}_L)$$
  (after setting $\mathbf{H}_{bs} = \tilde{\mathbf{H}}_{bs}$ in $\mathbf{B}_1$ and $\mathbf{B}_2$).
  1. *Dimension mismatch*: The left-hand side has $M$ rows, whereas $\mathbf{B}_1$ has
     $M \tau_{4,1}$ rows (e.g., $M N$ rows when $\tau_{4,1} = N$); whenever $M > 0$ and
     $\tau_{4,1} > 1$, $M \neq \tau_{4,1} M$.
  2. *Entry-value mismatch*: Even when row counts coincide ($M = 2, N = 1, M_1 = 1, \tau_{4,1} = 1$)
     and $\mathbf{B}_1^H \mathbf{B}_1$ is nonsingular, $\mathbf{B}_1$ incorporates the IRS
     reflection coefficients $\mathbf{V}$ and user pilot symbols $\mathbf{X}$, so
     $\mathbf{B}_1 \mathrm{diag}(\hat{\mathbf{h}}_1)$ scales each column by the pilot/reflection
     weights rather than forming $[\tilde{\mathbf{H}}_{bs} \mathrm{diag}(\hat{\mathbf{h}}_{su_1}), \dots]$.
- **Lean counterexample**: `Papers.arxiv_2102_10886.erratum1_eq25_dim_and_value_mismatch` in
  [`OverheadAndSimulation.lean`](Papers/arxiv_2102_10886/OverheadAndSimulation.lean).
- **Formalized statement**: The horizontal concatenation whose $j$-th $M \times N$ block equals
  $\tilde{\mathbf{H}}_{bs} \mathrm{diag}(\hat{\mathbf{h}}_{su_j})$ is
  $(\mathbf{1}_{m_{\mathrm{users}}}^T \otimes \tilde{\mathbf{H}}_{bs}) \mathrm{diag}(\hat{\mathbf{h}}_l)$,
  formalized as `Papers.arxiv_2102_10886.repairedGroupCascadedMatrix` and verified in
  `Papers.arxiv_2102_10886.repairedGroupCascadedMatrix_mul_diagonal` and
  `Papers.arxiv_2102_10886.caseTwoGroupCascadedEst_exact` in
  [`SchemeOneCaseTwo.lean`](Papers/arxiv_2102_10886/SchemeOneCaseTwo.lean).

---

### 2. Unconditional Full-Column-Rank Claim for Case 2 DFT Training Matrices

- **Source location**: `arXiv:2102.10886v4`, Section III-B, Case 2, Steps 2 and 3
  (`manuscript_SingleColumn_arxiv.tex:419-443, 487-506`).
- **Note**: In Case 2 ($M < N$), the text states that choosing the rectangular DFT
  pilot matrix $\mathbf{X}_2 \in \mathbb{C}^{M \times N}$ and DFT reflection matrix
  $\mathbf{V}_1 \in \mathbb{C}^{N \times N}$ (and analogously $\mathbf{X}_3, \mathbf{V}_2$ for
  the final group) ensures $\mathrm{rank}(\mathbf{B}_1) = M N$ and
  $\mathrm{rank}(\mathbf{B}_2) = M_1 N$ so that $\mathbf{B}_1^H \mathbf{B}_1$ and
  $\mathbf{B}_2^H \mathbf{B}_2$ are invertible. Even when $\mathbf{H}_{bs}$ has all nonzero
  entries and full row rank $M$, $\mathbf{B}_1^H \mathbf{B}_1$ can be singular: for example, with
  $M = 2 < N = 3$, $K = 2$, and
  $$\mathbf{H}_{bs} = \begin{bmatrix} 1 & 1 & 1 \\ 1 & 1 & -1 \end{bmatrix}$$
  (which has all nonzero entries and full row rank $2$), the resulting $6 \times 6$ matrix
  $\mathbf{B}_1$ has a nontrivial kernel vector and $\det(\mathbf{B}_1^H \mathbf{B}_1) = 0$.
- **Lean counterexample**: `Papers.arxiv_2102_10886.erratum2_case2_dft_rank_counterexample` in
  [`OverheadAndSimulation.lean`](Papers/arxiv_2102_10886/OverheadAndSimulation.lean).
- **Formalized statement**: In [`SchemeOneCaseTwo.lean`](Papers/arxiv_2102_10886/SchemeOneCaseTwo.lean),
  `Papers.arxiv_2102_10886.caseTwoGroupCascadedEst_exact` and
  `Papers.arxiv_2102_10886.schemeOneAlgorithm1_exact` require explicit nonsingularity
  `IsUnit (Bᴴ * B).det`, and two sufficient structural rank theorems are proved for the DFT
  design: `Papers.arxiv_2102_10886.isUnit_det_groupSensingMatrix_dft_of_cyclicCols` (invertibility
  of every cyclic $M \times M$ column window of $\tilde{\mathbf{H}}_{bs}$) and
  `Papers.arxiv_2102_10886.isUnit_det_groupSensingMatrix_dft_vandermonde` (distinct uniform-linear-array
  steering phases $\tilde{H}_{bs}(m, n) = u_n^m$).

---

### 3. Strict Phase II Overhead Inequality Against the Full-Duplex Benchmark

- **Source location**: `arXiv:2102.10886v4`, Section IV-D (`Comparison of Proposed and Benchmark Schemes — Training Overhead`), line 637
  (`manuscript_SingleColumn_arxiv.tex:637`).
- **Note**: Comparing Phase II training overheads in Table I ($K + \lceil K N / M \rceil$
  for Scheme 1 vs. $K + K \lceil N / M \rceil$ for the full-duplex benchmark when $M < N$), the text
  states that the benchmark scheme has a strictly larger Phase II overhead than Scheme 1 whenever
  $M < N$ and $\mathrm{mod}(N, M) \neq 0$. When $K$ is small relative to $M$ (specifically, when
  $K (M - (N \bmod M)) < M$), $\lceil K N / M \rceil = K \lceil N / M \rceil$ so both schemes
  require the exact same number of Phase II pilot symbols; for instance, when $(M, N, K) = (3, 5, 2)$,
  we have $3 < 5$ and $5 \bmod 3 = 2 \neq 0$, yet both schemes require $2 + \lceil 10/3 \rceil = 2 + 2 \lceil 5/3 \rceil = 6$
  pilot symbols.
- **Lean counterexample**: `Papers.arxiv_2102_10886.erratum3_phaseTwo_dai_strict_ineq_counterexample`
  in [`OverheadAndSimulation.lean`](Papers/arxiv_2102_10886/OverheadAndSimulation.lean).
- **Formalized statement**: In [`OverheadAndSimulation.lean`](Papers/arxiv_2102_10886/OverheadAndSimulation.lean),
  `Papers.arxiv_2102_10886.schemeOnePhaseTwoMinOverhead_le_dai` proves the unconditional weak
  inequality for all $0 < M$, and `Papers.arxiv_2102_10886.schemeOnePhaseTwoMinOverhead_lt_dai_iff`
  establishes the sharp necessary and sufficient condition for strict inequality when $0 < M < N$:
  $$\tau_{II}^{\text{Scheme 1}} < \tau_{II}^{\text{Benchmark}} \iff \neg(M \mid N) \;\wedge\; M \le K \bigl(M - (N \bmod M)\bigr).$$
  (Note also that in Section V, `manuscript_SingleColumn_arxiv.tex:774`, the prose states that
  Scheme 2's Phase II overhead $K + N + 1$ is "on par with Scheme 1 when $K \ge M$" for $M < N$;
  `Papers.arxiv_2102_10886.schemeOnePhaseTwoMinOverhead_lt_schemeTwo_iff_of_lt` gives the exact
  boundary $\tau_{II}^{\text{Scheme 1}} < \tau_{II}^{\text{Scheme 2}} \iff K \le M$, while for
  $K \ge M + 1$ Scheme 1 strictly exceeds Scheme 2—in particular, at $K = M + 1$,
  $\lceil (M + 1)N / M \rceil = N + \lceil N / M \rceil \ge N + 2 > N + 1$, so they never tie
  when $0 < M < N$.)

---

### 4. Column Stacking Start Index in Eq. (11)

- **Source location**: `arXiv:2102.10886v4`, Section III-A, Eq. (11), line 251
  (`manuscript_SingleColumn_arxiv.tex:251`).
- **Note**: During the second sub-phase of Phase I, anchor $\mathrm{A2}$ transmits
  $\tau_2$ pilot symbols indexed by $i_2 = \tau_1 + 1, \dots, \tau_1 + \tau_2$, and the text defines
  $\tilde{\mathbf{V}}_2 = [\tilde{\mathbf{v}}_{\tau_1+1}, \dots, \tilde{\mathbf{v}}_{\tau_1+\tau_2}]$
  and $\mathbf{Z}_{b,2} = [\mathbf{z}_b^{(\tau_1+1)}, \dots, \mathbf{z}_b^{(\tau_1+\tau_2)}]$ (each
  with $\tau_2$ columns), but writes the stacked received matrix as
  $$\mathbf{Y}_{b,2} = [\mathbf{y}_b^{(\tau_1)}, \dots, \mathbf{y}_b^{(\tau_1+\tau_2)}],$$
  starting at index $\tau_1$ instead of $\tau_1 + 1$, which gives $\tau_2 + 1$ columns rather than
  $\tau_2$.
- **Lean counterexample**: `Papers.arxiv_2102_10886.erratum4_eq11_stack_index_mismatch` in
  [`OverheadAndSimulation.lean`](Papers/arxiv_2102_10886/OverheadAndSimulation.lean).
- **Formalized statement**: `Papers.arxiv_2102_10886.anchorA2BSReceived` in
  [`SchemeOnePhaseOne.lean`](Papers/arxiv_2102_10886/SchemeOnePhaseOne.lean) indexes the $\tau_2$ columns by `Fin τ₂`
  (corresponding to $i_2 = \tau_1 + 1, \dots, \tau_1 + \tau_2$), yielding the exact dimension match in
  `Papers.arxiv_2102_10886.schemeOnePhaseOneBSA2Est_exact`.

## Source & Attribution

- **Title**: Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided Multiuser
  Communication
- **Authors**: Xinrong Guan, Qingqing Wu, and Rui Zhang
- **Copyright**: Copyright © 2021 Xinrong Guan, Qingqing Wu, and Rui Zhang (retained under the
  Creative Commons Attribution 4.0 International license).
- **Source**: `arXiv:2102.10886v4` (<https://arxiv.org/abs/2102.10886>), submitted 2021-02-22,
  updated 2021-08-25 (`cs.IT`, `eess.SP`, `math.IT`); staged LaTeX source in
  `manuscript_SingleColumn_arxiv.tex` with companion figures
  `fig1_System_model.pdf`, `fig2.pdf`, `fig3.pdf`, `fig4_Simulation_setup.pdf`,
  `fig5a.pdf`–`fig5c.pdf`, and `fig6a.pdf`–`fig6d.pdf`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2102.10886.lean`
  and `Papers/arxiv-2102.10886/*.lean`) and its accompanying documentation (`README.md`,
  `## Formalization Notes`) are an AI-generated formalization adapted from the source preprint, translating and
  formalizing the mathematical statements and proofs into Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Summary

Consider a multi-antenna base station (BS) with $M$ antennas, a passive intelligent reflecting
surface (IRS) with $N$ binary on/off phase-shift elements, $K$ single-antenna users, and two
single-antenna anchor nodes $\mathrm{A1}$ and $\mathrm{A2}$ deployed near the IRS:

1. **Scheme 1 — Partial BS–IRS CSI (`Section III`)**:
   - *Phase I*: Anchors $\mathrm{A1}$ and $\mathrm{A2}$ transmit $\tau_1 + \tau_2 \ge 2(N + 1)$
     pilot symbols (minimally $\tau_1 = \tau_2 = N + 1$ using DFT reflection matrices), allowing
     the BS and $\mathrm{A2}$ to recover $H_{bsa_1}$, $H_{bsa_2}$, and $h_{a_1 s a_2}$, and hence
     the element-wise Hadamard square $H_{bs} \odot H_{bs}$ (`schemeOnePhaseOne_hadamardSquare_exact`),
     leaving a $2^N$-fold column-sign ambiguity (`bsToIRS_entry_sign_ambiguity`).
   - *Phase II*: With the IRS turned off ($\tau_3 \ge K$), the BS estimates the direct BS–user
     channels $h_{bu_k}$ (`schemeOneDirectBSEst_exact`). With the IRS turned on, Lemma 1 expresses
     all rows of $H_{bs}$ via column ratios of $H_{bsa_1}$ (`bsToIRS_eq_colRatio_mul`) to form a
     candidate matrix $\tilde{H}_{bs}$ (`candidateBSIRS`):
     - When $M \ge N$ (*Case 1*, Proposition 1), $K$ single-user slots suffice to recover
       $\tilde{h}_{su_k}$ up to the same sign vector $e \in \{\pm 1\}^N$, which cancels in
       $\tilde{H}_{bs} \mathrm{diag}(\tilde{h}_{su_k}) = H_{bsu_k}$ (`proposition1_caseOne`,
       `schemeOneCaseOne_exact`).
     - When $M < N$ (*Case 2*, Algorithm 1), users are partitioned into $L = \lceil K / M \rceil$
       groups (`userGrouping_partition`) and estimated jointly via Kronecker sensing matrices in
       $\lceil K N / M \rceil$ slots (`caseTwoTotalPilotSlots_eq`), with cyclic-window and
       Vandermonde full-column-rank guarantees (`isUnit_det_groupSensingMatrix_dft_vandermonde`)
       and end-to-end exact cascaded recovery (`schemeOneAlgorithm1_exact`).
2. **Scheme 2 — Strong Anchor-Mediated Cascaded Recovery (`Section IV`)**:
   - *Phase I*: Only $\mathrm{A1}$ transmits $\tau_1 \ge N + 1$ pilots so the BS recovers
     $H_{bsa_1}$ and $\mathrm{A2}$ recovers and feeds back $h_{a_1 s a_2}$
     (`schemeTwoPhaseOne_exact`).
   - *Phase II*: After $K$ IRS-off slots for direct BS–user links (`schemeTwoDirectBSEst_exact`),
     $\mathrm{A2}$ transmits $\tau_0 \ge N + 1$ pilots so all $K$ users simultaneously estimate
     their cascaded $\mathrm{A2}$–IRS–user channels $h_{a_2 s u_k}$ (`schemeTwoUserA2Est_exact`)
     and feed them back to the BS, which resolves
     $H_{bsu_k} = H_{bsa_1} \mathrm{diag}(h_{a_2 s u_k}) (\mathrm{diag}(h_{a_1 s a_2}))^{-1}$
     (`schemeTwoCascadedEst_exact`, `schemeTwo_dft_exact`).
3. **Complexity, Geometry & Perturbation Analysis (`Sections III-C, IV-C, IV-D, V`)**:
   - Exact overhead and feedback formulas and analytical inequalities comparing Scheme 1, Scheme 2,
     and the two literature benchmarks in Table I, 3D node coordinates in
     `EuclideanSpace ℝ (Fin 3)` proving path-loss dominance of anchor-mediated links, exact
     entrywise error decompositions under Phase I and Phase II perturbations
     (`schemeTwoPerturbedEst_sub_exact`), Bochner-expectation NMSE properties, and constructive
     intended-domain witnesses for both Case 1 and Case 2 (`witness_caseOne_nonvacuous`,
     `witness_caseTwo_nonvacuous`).

## Section-to-Module Mapping

| Source location (`manuscript_SingleColumn_arxiv.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section II (`System Model`, Fig. 1) | `Defs.lean` | `IRSReflection`, `AnchorIRSChannels`, `cascadedBSIRSUser`, `effectiveChannel_eq_cascaded_mulVec`, `effectiveChannel_off_eq_zero`, `cascadedBSIRSA1_mul_cascadedBSIRSA2`, `cascadedBSIRSA1_mul_cascadedA2IRSUser` |
| Section III-A (`Phase I`, Fig. 2, Eqs. (1)–(15)) | `SchemeOnePhaseOne.lean` | `augReflectionVec`, `augBSChannel`, `dftRectMatrix`, `lsRightInverse_dftRectMatrix`, `hadamardSquareEst`, `schemeOnePhaseOne_hadamardSquare_exact`, `principalSqrt`, `bsToIRS_entry_sign_ambiguity` |
| Section III-B (`Phase II` direct link, Lemma 1, Case 1, Proposition 1, Appendix) | `SchemeOnePhaseTwo.lean` | `directUserBSReceived`, `schemeOneDirectBSEst_exact`, `irsOnBSReduced`, `colRatio`, `bsToIRS_eq_colRatio_mul`, `candidateBSIRS`, `SignVec`, `proposition1_caseOne`, `schemeOneCaseOne_exact` |
| Section III-B (Case 2 user grouping, Kronecker sensing, Algorithm 1) | `SchemeOneCaseTwo.lean` | `numUserGroups`, `lastGroupSize`, `userGrouping_partition`, `caseTwoTotalPilotSlots_eq`, `groupSensingMatrix`, `repairedGroupCascadedMatrix`, `caseTwoGroupCascadedEst_exact`, `isUnit_det_groupSensingMatrix_dft_of_cyclicCols`, `isUnit_det_groupSensingMatrix_dft_vandermonde`, `schemeOneAlgorithm1`, `schemeOneAlgorithm1_exact` |
| Section IV-A, IV-B (Scheme 2, Fig. 3) & Section V (perturbation decomposition) | `SchemeTwo.lean` | `schemeTwoPhaseOne_exact`, `offStateBSReceived`, `schemeTwoDirectBSEst_exact`, `anchorA2UserReceived`, `schemeTwoUserA2Est_exact`, `schemeTwoCascadedEst_exact`, `schemeTwo_exact`, `schemeTwo_dft_exact`, `schemeTwoPerturbedEst_sub_exact`, `schemeTwoPerturbedEst_errorFreePhaseOne`, `schemeTwoPerturbedEst_errorFreePhaseTwo` |
| Sections III-C, IV-C, IV-D (Table I) & Section V (Fig. 4, NMSE, witnesses, formalization notes) | `OverheadAndSimulation.lean` | `schemeOnePhaseOneMinOverhead`, `schemeOnePhaseTwoMinOverhead`, `schemeTwoPhaseOneMinOverhead`, `schemeTwoPhaseTwoMinOverhead`, `schemeOnePhaseTwoMinOverhead_lt_schemeTwo_iff_of_lt`, `schemeOnePhaseTwoMinOverhead_lt_dai_iff`, `simBSLocation`, `simPathLoss_anchor_gt_bs`, `simPathLoss_a2User_gt_bsUser`, `frobeniusNormSq`, `nmse`, `witness_caseOne_nonvacuous`, `witness_caseTwo_nonvacuous`, `erratum1_eq25_dim_and_value_mismatch`–`erratum4_eq11_stack_index_mismatch` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module 'Papers.arxiv_2102_10886'`
- See `## Formalization Notes` for documented source discrepancies and compiling counterexamples.
