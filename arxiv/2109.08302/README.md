# Rack-Aware MSR Codes with Multiple Erasure Tolerance (`arXiv:2109.08302v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Rack-Aware MSR Codes with Multiple Erasure Tolerance*
- **Author(s)**: Jiaojiao Wang, Dabin Zheng, Shenghua Li
- **Copyright**: Copyright © 2021 Jiaojiao Wang, Dabin Zheng, Shenghua Li (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2109.08302 (`arXiv:2109.08302v1`, submitted 2021-09-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed as-is without representations or warranties of any kind, as described in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2109_08302.lean` and `Papers/arxiv_2109_08302/*.lean`) and companion documentation (`Papers/arxiv_2109_08302/README.md`) constitute an AI-generated formalization adapted from the `arXiv:2109.08302v1` preprint by translating its mathematical definitions, constructions, lemmas, propositions, and theorems into formally verified Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2109.08302v1` inside `namespace Papers.arxiv_2109_08302`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized megatheorems or conditional open-conjecture assumptions:

1. **Section 1 — Rack-Aware Distributed Storage Model & Repair Predicates** (`Papers/arxiv_2109_08302/RackModel.lean`):
   - Models an $(n, k, \ell)$ array code organized into $\bar{n}$ racks of size $u$ ($n = \bar{n} u$, $k = \bar{k} u + v$ with $0 \le v < u$) on canonical `TauCeti.LinearArrayCode` carriers.
   - Defines exact and linear rack-aware repair (`HasRackAwareRepair`, `HasRackAwareLinearRepair`), universally error-resilient (UER) repair tolerating up to $\bar{e}$ inaccurate helper racks (`HasRackAwareUERRepair`, `HasRackAwareUERLinearRepair`), genuine coordinate-level low-access UER repair (`HasLowAccessRackAwareUERRepair` with helper-subset-independent coordinate selection `coords` and linear rack aggregation `combine`, plus `HasLowAccessRackAwareUERProfileRepair` for variable per-rack download profiles in two-stage schemes), and optimality characterizations (`HasUEROptimalRepair`, `IsMSRRCode`).

2. **Section 1 — Rack-Aware and UER Cut-Set Bounds** (`Papers/arxiv_2109_08302/CutSetBound.lean`):
   - Proves the rack-aware cut-set bound (Equation (1), ``)
     $$\beta_u(h, \bar{d}) \ge \frac{\bar{d} h \ell}{\bar{d} - \bar{k} + 1}$$
     (`rackAware_cutSet_bound`, `rackAware_rat_cutSet_bound`, `rackAware_linear_cutSet_bound`) and its universally error-resilient generalization (Equation (2), ``)
     $$\beta_u(h, \bar{d}, \bar{e}) \ge \frac{\bar{d} h \ell}{\bar{d} - 2\bar{e} - \bar{k} + 1}$$
     for $\bar{k} + 2\bar{e} \le \bar{d} \le \bar{n} - 1$ (`rackAware_uer_cutSet_bound`, `rackAware_rat_uer_cutSet_bound`), together with optimality corollaries (`HasUEROptimalRepair.optimal_of_hasRackAwareUERRepair`, `IsMSRRCode.optimal_of_hasRackAwareRepair`).

3. **Section 2 — Block Vandermonde Invertibility, MDS UER Decoding, and Intra-Rack Recovery** (`Papers/arxiv_2109_08302/BlockVandermonde.lean`):
   - Proves **Lemma 2.2** (``): any block Vandermonde matrix formed by pairwise commuting square matrices $M_0, \dots, M_{m-1}$ with $M_i - M_j$ invertible for $i \ne j$ is invertible (`blockVandermonde`, `isUnit_blockVandermonde`, `bijective_blockVandermonde_mulVecLin`).
   - Proves the general MDS UER error-correcting decoder (`IsMDSArrayCode.exists_uer_decoder`) and the intra-rack Vandermonde linear recovery system (Equation (16), ``, `intraRackLinearRecover`, `intraRackLinearRecover_spec`).

4. **Section 2 — Explicit MSRR Array Codes and MDS Property** (`Papers/arxiv_2109_08302/ArrayCodeDefs.lean`):
   - Formalizes base-$\bar{s}$ subpacket indexing on $\ell = \bar{s}^{\bar{n}}$ (`Subpacket`, `addModS`, `subpacketUpdate`), parity-check matrices $A_i$ and $A_{i,g} = \gamma^g A_i$ (Equation (4), ``), and the parity-check array code $\mathcal{C}$ (Equation (3), ``, `msrrArrayCode`).
   - Proves **Proposition 2.1** (`isMDSArrayCode_msrrArrayCode`, `isMDSArrayCode_msrrArrayCode_of_orderOf`, `isMDSArrayCode_msrrArrayCode_of_isPrimitiveRoot`): $\mathcal{C}$ is an $(n, k)$ MDS array code.

5. **Section 2 — Auxiliary MDS Codes and UER Repair Schemes** (`Papers/arxiv_2109_08302/ArrayCodeRepair.lean`):
   - Formalizes leading principal submatrices $B_i$ of order $\ell' = \bar{s}^{\bar{n}-1}$ (Equation (13), ``, `msrrSubmatrixB`), eliminated parity-check equations (Equations (8)–(15), ``–``), and auxiliary $(\bar{n}-1, \bar{d}-2\bar{e}, \ell')$ MDS array codes $\mathcal{C}_m$ (Equation (7), ``, `msrrAuxCode`, `isMDSArrayCode_msrrAuxCode`).
   - Proves **Theorem 2.3** (``, `hasUEROptimalRepair_msrrArrayCode`, `hasUEROptimalRepair_msrrArrayCode_of_isPrimitiveRoot`) and **Remark 2.4** (`hasLowAccessRackAwareUERRepair_msrrArrayCode`): for $0 < h \le u - v$ and $\gcd(u, \bar{s}) = 1$, $\mathcal{C}$ achieves UER $(h, \bar{d})$-optimal repair with download bandwidth $\frac{\bar{d}\ell h}{\bar{s}}$ and coordinate-level access of $\frac{\ell}{\bar{s}}$ symbols per helper node ($\frac{\bar{d}u\ell}{\bar{s}}$ symbols total).
   - Proves **Theorem 2.5** (``, `hasLowAccessRackAwareUERProfileRepair_msrrArrayCode_large_failure`, `hasRackAwareUERLinearRepair_msrrArrayCode_large_failure`, `msrrLargeFailureBandwidth_lt`, `msrrLargeFailureBandwidth_ratio_lt_one_add_inv_s_bar`): for $u - v < h \le u$ (with $\bar{d} + 2 \le \bar{n}$), the two-stage coordinate-level low-access UER repair scheme tolerates up to $\bar{e}$ inaccurate helper racks with download bandwidth $\frac{\bar{d}\ell(u-v)}{\bar{s}} + \frac{(\bar{d}+1)\ell(h-u+v)}{\bar{s}} < \frac{(\bar{d}+1)\ell h}{\bar{s}}$ and ratio to the $(h, \bar{d}+1)$ UER cut-set bound strictly less than $1 + \frac{1}{\bar{s}}$.
   - Instantiates concrete non-degenerate intended-domain witnesses over `ZMod 19` (`msrrWitnessCode`, `hasUEROptimalRepair_msrrWitnessCode`, `hasLowAccessRackAwareUERRepair_msrrWitnessCode`, `msrrLargeFailureWitnessCode`, `hasLowAccessRackAwareUERProfileRepair_msrrLargeFailureWitnessCode`).

6. **Section 3 — Finite-Field Tower, Dual Trace Basis, and Subspace Decomposition** (`Papers/arxiv_2109_08302/ReedSolomonTower.lean`):
   - Constructs the finite-field tower $\mathbb{F}_q \subset F_i \subset F \subset K$ directly from the paper hypotheses (`p_i` distinct primes with $\bar{s} \mid p_i - 1$ and $p_i > u$, $\gamma \in \mathbb{F}_q$ of order $u$, $\lambda_i$ of degree $p_i$, $[K : F] = \bar{s}$, $K = F(\alpha)$), deriving `[F : F_i] = p_i`, `[K : \mathbb{F}_q] = \bar{s}\prod p_i`, evaluation-point injectivity (`rsEvalPoint_injective`), and the product shift basis (`rsTowerShiftBasis`).
   - Proves **Lemma 3.1** (``, `rsSubspaceS`, `finrank_rsSubspaceS`, `sup_rsSubspaceS_mul_pow_eq_top`, `finrank_rsSubspaceS_of_tower`, `sup_rsSubspaceS_mul_pow_eq_top_of_tower`), **Lemma 3.2** (``, `sum_trace_mul_traceDual_eq`), and finite-field tower existence in `GaloisField` (`exists_rsFieldTower`).

7. **Section 3 — Rack-Aware Reed–Solomon Codes and Auxiliary Trace MDS Codes** (`Papers/arxiv_2109_08302/ReedSolomonAux.lean`):
   - Formalizes the rack-aware Reed–Solomon code $\mathcal{C}$ (Equation (17), ``, `rackReedSolomonCode`), its Euclidean dual Generalized Reed–Solomon code $\mathcal{C}^\perp$ (Equation (18), ``, `euclideanDual_rackReedSolomonCode`), and array-code representations (`rackReedSolomonArrayCode`, `rackReedSolomonDualArrayCode`) via canonical `InformationTheory.scalarToArrayCode`.
   - Proves the trace parity-check identities (Equations (19)–(22), ``–``), MDS property of the auxiliary trace array codes $\mathcal{C}_m$ (Equation (25), ``, `rsAuxTraceCode`, `isMDSArrayCode_rsAuxTraceCode_of_tower`), and low-access dual-basis trace expansion (Equations (26)–(28), ``–``, `exists_rsLowAccessBasis`, `rsHelperTraceVec_eq_sum_dualCoord`).

8. **Section 3 — Rack-Aware Reed–Solomon UER Repair and Low-Access Schemes** (`Papers/arxiv_2109_08302/ReedSolomonRepair.lean`):
   - Proves **Theorem 3.3** (``): `exists_dualBasis_hasLowAccessRackAwareUERRepair_rackReedSolomon` (for each host rack $i^*$, there exists a dual basis giving genuine coordinate-level low-access UER repair accessing $\ell / \bar{s}$ symbols per node, independent of both failed-node and helper-rack subsets) and `hasUEROptimalRepair_rackReedSolomonArrayCode` / `hasUEROptimalRepair_rackReedSolomonDualArrayCode` (UER $(h, \bar{d})$-optimal repair in any $\mathbb{F}_q$-basis for $0 < h \le u - v$).
   - Proves **Theorem 3.4** (``): `exists_dualBasis_hasLowAccessRackAwareUERProfileRepair_rackReedSolomon_large_failure` (genuine two-stage coordinate-level low-access UER repair for $u - v < h \le u$ with $\bar{d} + 2 \le \bar{n}$, accessing $\ell / \bar{s}$ symbols per node, download bandwidth $< \frac{(\bar{d}+1)\ell h}{\bar{s}}$, and ratio $< 1 + \frac{1}{\bar{s}}$), plus arbitrary-basis linear-helper corollaries for $u - v < h \le u$ and $u - v < h \le u - 1$ (`hasRackAwareUERLinearRepair_rackReedSolomonArrayCode_large_failure`, `hasRackAwareUERLinearRepair_rackReedSolomonArrayCode_large_failure_lt_u`).
   - Instantiates non-degenerate intended-domain witnesses in `GaloisField` over `ZMod 7` (`exists_rsWitness_thm33`, `exists_rsWitness_thm34`).

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2109_08302`.

| Paper Section / Item | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 1, Storage Model & Repair Predicates | `Papers/arxiv_2109_08302/RackModel.lean` | `HasRackAwareRepair`, `HasRackAwareLinearRepair`, `HasRackAwareUERRepair`, `HasRackAwareUERLinearRepair`, `HasLowAccessRackAwareUERRepair`, `HasLowAccessRackAwareUERProfileRepair`, `HasUEROptimalRepair`, `IsMSRRCode` |
| Section 1, Eqs. (1)–(2) ``, `` | `Papers/arxiv_2109_08302/CutSetBound.lean` | `rackAware_cutSet_bound`, `rackAware_rat_cutSet_bound`, `rackAware_linear_cutSet_bound`, `rackAware_uer_cutSet_bound`, `rackAware_rat_uer_cutSet_bound` |
| Section 2, Lemma 2.2 `` & Eq. (16) `` | `Papers/arxiv_2109_08302/BlockVandermonde.lean` | `blockVandermonde`, `isUnit_blockVandermonde`, `IsMDSArrayCode.exists_uer_decoder`, `intraRackLinearRecover_spec` |
| Section 2, Eqs. (3)–(4) & Proposition 2.1 | `Papers/arxiv_2109_08302/ArrayCodeDefs.lean` | `msrrMatrixA`, `msrrMatrixAig`, `msrrArrayCode`, `isMDSArrayCode_msrrArrayCode`, `isMDSArrayCode_msrrArrayCode_of_isPrimitiveRoot` |
| Section 2, Theorem 2.3 `` & Remark 2.4 | `Papers/arxiv_2109_08302/ArrayCodeRepair.lean` | `msrrSubmatrixB`, `msrrAuxCode`, `isMDSArrayCode_msrrAuxCode`, `hasLowAccessRackAwareUERRepair_msrrArrayCode`, `hasUEROptimalRepair_msrrArrayCode` |
| Section 2, Theorem 2.5 `` | `Papers/arxiv_2109_08302/ArrayCodeRepair.lean` | `msrrLargeFailureBandwidth`, `msrrLargeFailureBandwidth_lt`, `msrrLargeFailureBandwidth_ratio_lt_one_add_inv_s_bar`, `hasLowAccessRackAwareUERProfileRepair_msrrArrayCode_large_failure`, `hasRackAwareUERLinearRepair_msrrArrayCode_large_failure` |
| Section 3, Field Tower, Lemma 3.1 `` & Lemma 3.2 `` | `Papers/arxiv_2109_08302/ReedSolomonTower.lean` | `rsSubfieldFi`, `rsSubfieldF`, `rsSubspaceS`, `finrank_rsSubspaceS_of_tower`, `sup_rsSubspaceS_mul_pow_eq_top_of_tower`, `sum_trace_mul_traceDual_eq`, `exists_rsFieldTower` |
| Section 3, Eqs. (17)–(18), (25)–(28) | `Papers/arxiv_2109_08302/ReedSolomonAux.lean` | `rsEvalPoint`, `rackReedSolomonCode`, `euclideanDual_rackReedSolomonCode`, `rackReedSolomonArrayCode`, `rackReedSolomonDualArrayCode`, `rsAuxTraceCode`, `isMDSArrayCode_rsAuxTraceCode_of_tower`, `rsHelperTraceVec_eq_sum_dualCoord` |
| Section 3, Theorem 3.3 `` | `Papers/arxiv_2109_08302/ReedSolomonRepair.lean` | `exists_dualBasis_hasLowAccessRackAwareUERRepair_rackReedSolomon`, `hasUEROptimalRepair_rackReedSolomonArrayCode`, `hasUEROptimalRepair_rackReedSolomonDualArrayCode`, `exists_rsWitness_thm33` |
| Section 3, Theorem 3.4 `` | `Papers/arxiv_2109_08302/ReedSolomonRepair.lean` | `exists_dualBasis_hasLowAccessRackAwareUERProfileRepair_rackReedSolomon_large_failure`, `hasRackAwareUERLinearRepair_rackReedSolomonArrayCode_large_failure`, `hasRackAwareUERLinearRepair_rackReedSolomonArrayCode_large_failure_lt_u`, `exists_rsWitness_thm34` |
