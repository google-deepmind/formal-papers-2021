# A New Design of Cache-aided Multiuser Private Information Retrieval with Uncoded Prefetching

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2102.01643v2` (*A New Design of Cache-aided Multiuser Private Information Retrieval with Uncoded Prefetching*). Every definition, construction, example, theorem, corollary, and information-theoretic converse bound in the paper is formalized inside `namespace Papers.arxiv_2102_01643` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

Source: Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, *A New Design of Cache-aided Multiuser Private Information Retrieval with Uncoded Prefetching*, `arXiv:2102.01643v2` (`Uncoded_MuPIR_ISIT_arXIV_v1.tex`).

All main statements in `arXiv:2102.01643v2` — Theorem 1 (``), Corollary 1 (``), Corollary 2 (``), Corollary 3 (``), Example 1 (``), and Example 2 (``) — hold as stated. Below we record two minor typographical discrepancies in intermediate display formulas observed during formalization.

---

### 1. Example 2 Displayed Decoding Formula (`Uncoded_MuPIR_ISIT_arXIV_v1.tex`, lines 359–375)

- **Location**: Section IV, Example 2 (``), Eq. (10), lines 359–374 (`arXiv:2102.01643v2`).
- **Source formula**: For $\bm{\theta} = (1, 2, 2)$, user $1$ decodes $[A_1; A_4]$ via
  $$
  \begin{bmatrix} A_1 \\ A_4 \end{bmatrix}
  = \begin{bmatrix} u_{1,1} & 1 \\ g_{1,1} & 1 \end{bmatrix}^{-1}
    \left( \mathbf{X}\begin{bmatrix} A_2 \\ A_3 \end{bmatrix}
    - \mathbf{X}'\begin{bmatrix} B_2 \\ B_3 \end{bmatrix} - \mathbf{y} \right),
  $$
  where $\mathbf{X} = [u_{1,2}, u_{1,3}; g_{1,2}, g_{1,3}]$, $\mathbf{X}' = [v_{1,2}, v_{1,3}; 0, 0]$, and $\mathbf{y} = [A_{2,2}^{[\bm{\theta}]} - g_{2,2} B_2 - g_{2,3} B_3; 0]$.
- **Observation**: Inside the parentheses on the right-hand side of Eq. (10), the downloaded answer vector $[A_1^{[\bm{\theta}]}; A_{2,1}^{[\bm{\theta}]}]$ is omitted (and over $\mathbb{F}_2$, subtracting $\mathbf{X}[A_2; A_3]$ equals adding $\mathbf{X}[A_2; A_3]$). When $A_1 = 1$ and $A_2 = A_3 = A_4 = B_1 = B_2 = B_3 = B_4 = 0$, we have $A_{2,2}^{[\bm{\theta}]} = 0$, so $\mathbf{y} = [0; 0]$ and the literal printed right-hand side evaluates to $[0; 0] \ne [1; 0] = [A_1; A_4]$ for every realization of the query coefficients.
- **Lean declarations (`Papers/arxiv_2102_01643/Examples.lean`)**:
  - Counterexample to the literal printed formula: `Papers.arxiv_2102_01643.example2_eq10_omitted_answers_counterexample`.
  - Amended formula (adding $[A_1^{[\bm{\theta}]}; A_{2,1}^{[\bm{\theta}]}]$ inside the parentheses): `Papers.arxiv_2102_01643.example2_eq10_repaired`, together with full scheme decodability `Papers.arxiv_2102_01643.example2_isDecodable`.

---

### 2. Appendix A Intermediate Secant Line (`Uncoded_MuPIR_ISIT_arXIV_v1.tex`, lines 551–585)

- **Location**: Appendix A (``), Eq. (19), lines 558–561 (`arXiv:2102.01643v2`).
- **Source formula**: Appendix A defines $\widehat{R}_t^{\mathrm{PD}}(M)$ as the line passing through $(M_t^{\mathrm{PD}}, R^{\mathrm{PD}}(M_t^{\mathrm{PD}}))$ and $(M_{t+1}^{\mathrm{PD}}, R^{\mathrm{PD}}(M_{t+1}^{\mathrm{PD}}))$ and writes in Eq. (19)
  $$
  \widehat{R}_t^{\mathrm{PD}}(M) = \frac{1 + N^{-1}}{t + 1}\left(2 K_{\mathrm{u}} - t + 1 - \frac{K_{\mathrm{u}}(K_{\mathrm{u}} + 1)}{t K} M\right).
  $$
- **Observation**: Evaluating the printed expression in Eq. (19) at $(K, K_{\mathrm{u}}, N, t) = (2, 3, 2, 1)$ gives $\widehat{R}_1^{\mathrm{PD}}(M_1^{\mathrm{PD}}) = \widehat{R}_1^{\mathrm{PD}}(2/3) = 3/2$ and $\widehat{R}_1^{\mathrm{PD}}(M_2^{\mathrm{PD}}) = \widehat{R}_1^{\mathrm{PD}}(4/3) = -3/2$, whereas $R_1^{\mathrm{PD}} = 4/3$, $R^{\mathrm{PD}}(2/3) = 5/4$ (via the lower convex envelope between $(0, 2)$ and $(4/3, 1/2)$), and $R_2^{\mathrm{PD}} = R^{\mathrm{PD}}(4/3) = 1/2$. Thus the printed algebraic expression does not pass through the stated product-design points. Corollary 1 itself ($R(M) \le R^{\mathrm{PD}}(M)$ for all $M \in [0, 2]$) holds without change: for every $s \in \{1, \dots, K_{\mathrm{u}} - 1\}$, writing $M_s^{\mathrm{PD}}$ as a convex combination of $M_s \le M_s^{\mathrm{PD}}$ and $2$ yields $R(M_s^{\mathrm{PD}}) \le R_s^{\mathrm{PD}}$ directly.
- **Lean declarations (`Papers/arxiv_2102_01643/PDComparison.lean`)**:
  - Discrepancy witness at $(K_{\mathrm{u}}, N, t) = (3, 2, 1)$: `Papers.arxiv_2102_01643.appendixA_secant_discrepancy`.
  - Complete proof of Corollary 1 ($R(M) \le R^{\mathrm{PD}}(M)$ on $[0, 2]$): `Papers.arxiv_2102_01643.proposedLoadCurve_le_productDesignLoadCurve`.

## Source & Attribution

- **Title**: *A New Design of Cache-aided Multiuser Private Information Retrieval with Uncoded Prefetching*
- **Author(s)**: Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, Giuseppe Caire
- **Copyright**: Copyright © 2021 Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01643 (`arXiv:2102.01643v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancies

- **Formalized version**: `arXiv:2102.01643v2` (`Uncoded_MuPIR_ISIT_arXIV_v1.tex`).
- **Discrepancies**: Two minor display-equation discrepancies in `arXiv:2102.01643v2` (in the displayed decoding formula Eq. (10) of Section IV, Example 2, and in the intermediate secant formula Eq. (19) in Appendix A) are documented with machine-checked counterexamples and amended formulations in `## Formalization Notes`. All main statements (Theorem 1, Corollaries 1–3, and Examples 1–2) hold without modification.

## Module Structure & Source Correspondence

| Lean Module | Source Section (`Uncoded_MuPIR_ISIT_arXIV_v1.tex`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2102_01643/Defs.lean` | Section II (Problem Formulation, Eqs. (1)–(3)) | `PrivateRetrievalScheme`, `IsUncodedPrefetching`, `HasMemoryAtMost`, `IsDecodable`, `IsPrivate`, `downloadBits`, `load`, `IsExactAchievable`, `IsAchievable`, `uniformDemandPMF` |
| `Papers/arxiv_2102_01643/LoadCurves.lean` | Section III (Eqs. (4a)–(4b)) & Appendix A (Eq. (17)) | `cornerMemory`, `cornerLoad`, `proposedLoadCurve`, `proposedLoadCurve_caratheodory`, `productDesignMemory`, `productDesignLoadPoint`, `productDesignLoadCurve` |
| `Papers/arxiv_2102_01643/ProposedScheme.lean` | Section V (``, Eqs. (11)–(16)) & Section III corner endpoints | `yMatrix`, `det_yMatrix`, `proposedScheme`, `proposedScheme_isUncodedPrefetching`, `proposedScheme_hasMemoryAtMost`, `proposedScheme_isPrivate`, `proposedScheme_isDecodable`, `proposedScheme_load_le`, `zeroCache_isExactAchievable`, `fullCache_isExactAchievable`, `naiveCorner_isExactAchievable`, `corner_isExactAchievable` |
| `Papers/arxiv_2102_01643/MemorySharing.lean` | Section III, Theorem 1 (``) | `memoryShareScheme`, `isExactAchievable_rational_convex_comb`, `proposedNode_isExactAchievable`, `theorem_1_exact_rat`, `theorem_1_achievable`, `theorem_1_achievableFor` |
| `Papers/arxiv_2102_01643/PDComparison.lean` | Section III, Corollary 1 (``) & Appendix A (``, Eqs. (17)–(23)) | `cornerMemory_le_productDesignMemory`, `proposedLoadCurve_at_productDesignMemory_le`, `proposedLoadCurve_le_productDesignLoadCurve`, `appendixA_secant_discrepancy` |
| `Papers/arxiv_2102_01643/Converses.lean` | Section III converse bounds (Tandon 2017 & YMA 2018) | `IsGeneralExactAchievableFor`, `IsGeneralAchievableFor`, `singleUser_converse_bound`, `singleUser_converse_of_isGeneralAchievableFor`, `uncoded_small_memory_caching_converse`, `uncoded_small_memory_converse_bound` |
| `Papers/arxiv_2102_01643/Optimality.lean` | Section III, Corollaries 1–3 (``, ``, ``) | `corollary_factor_two_optimal`, `corollary_factor_eight_optimal`, `cornerMemory_one_eq`, `proposedLoadCurve_small_memory_eq`, `corollary_small_memory_optimal`, `small_memory_tight_on_uniformDemand`, `cornerMemory_last_large_eq`, `proposedLoadCurve_large_memory_eq`, `corollary_large_memory_optimal`, `large_memory_tight_on_uniformDemand`, `nonvacuity_joint_scheme_witness` |
| `Papers/arxiv_2102_01643/Examples.lean` | Section IV, Example 1 (``, Eqs. (5)–(8)) & Example 2 (``, Eqs. (9)–(10)) | `example1Scheme`, `example1_eq5_eq7_eq8`, `example1_eq6_inversion`, `example1_isExactAchievable`, `example2Scheme`, `example2_eq9`, `example2_isExactAchievable`, `example2_eq10_repaired`, `example2_eq10_omitted_answers_counterexample` |
