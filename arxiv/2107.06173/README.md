# `arxiv-2107.06173`: Orthogonal and Non-Orthogonal Signal Representations Using New Transformation Matrices Having NPM Structure

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled text in `bare_jrnl.tex` (`arXiv:2107.06173v1`). Each discrepancy is witnessed by a compiling zero-`sorry` counterexample theorem and accompanied by an adjusted formulation proving all downstream results under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Boundary $L \le 2$ in CCPS$^{(2)}$ Half-Shift Antiperiodicity and DFT Formula
- **Source location**: `bare_jrnl.tex:503, 513–515` (`arXiv:2107.06173v1`, Subsections IV-A.1 and IV-A.3).
- **Statement in source**: Subsection IV-A.1 states for all even $L$ that $c_{L, k + L/2}^{(2)}(n) = (-1)^n c_{L, k}^{(2)}(n)$, and Subsection IV-A.3 states for all $L \in \mathbb{N}$ and $l \in \hat{U}_L$ that $\mathrm{DFT}[c_{L, l}^{(2)}](k)$ equals $-jL$ at $k = l$, $jL$ at $k = L - l$, and $0$ otherwise (whereas Subsection IV-A.2 line 505 explicitly specifies $L \ge 3$ for odd symmetry).
- **Mathematical note**: By the piecewise definition `` (`bare_jrnl.tex:428`), $c_{1, k}^{(2)}(n) = 1$ and $c_{2, k}^{(2)}(n) = (-1)^n$ identically in $k$. Consequently $c_{2, 1 + 2/2}^{(2)}(1) = -1 \ne (-1)^1 c_{2, 1}^{(2)}(1) = 1$, $C_{1, 1}^{(2)}(0) = 1 \ne i$, and $C_{2, 1}^{(2)}(1) = 2 \ne -2i$.
- **Lean witnesses & repair (`ConjugatePairSums.lean`)**:
  - Counterexamples: `Papers.arxiv_2107_06173.ccps2_two_shift_freq_discrepancy`, `Papers.arxiv_2107_06173.dftAnalysis_ccps2Vec_one_discrepancy`, `Papers.arxiv_2107_06173.dftAnalysis_ccps2Vec_two_discrepancy`.
  - Adjusted formulation ($L \ge 3$ and $L \in \{1, 2\}$): `Papers.arxiv_2107_06173.ccps2_add_half_period_left`, `Papers.arxiv_2107_06173.dftAnalysis_ccps2Vec`, `Papers.arxiv_2107_06173.ccps2_two_one_add_one`.

### 2. Orthogonality of CCPT$^{(1)}$ and CCPT$^{(2)}$ When $N \mid 4$
- **Source location**: `bare_jrnl.tex:598, 673, 767` (`arXiv:2107.06173v1`, Section V).
- **Statement in source**: Section V states without restricting $N$ that $\mathbf{C}$ is non-orthogonal (`bare_jrnl.tex:598`), $\langle c_{p_i, k}^{(2)}(n), c_{p_i, k}^{(2)1}(n)\rangle \ne 0$ (`bare_jrnl.tex:673`), and that $\mathbf{C}$ and $\mathbf{D}$ are non-orthogonal matrices resulting in non-orthogonal transforms CCPT$^{(1)}$ and CCPT$^{(2)}$ (`bare_jrnl.tex:767`).
- **Mathematical note**: Over $0 \le n < N$ with $p_i \mid N$ and $k \in \hat{U}_{p_i}$, both inner products $\langle c_{p_i, k}^{(1)}, c_{p_i, k}^{(1)1}\rangle$ and $\langle c_{p_i, k}^{(2)}, c_{p_i, k}^{(2)1}\rangle$ evaluate to $2 N \cos(2 \pi k / p_i)$, which vanishes on $\hat{U}_{p_i}$ precisely at $p_i = 4, k = 1$ (e.g. $c_{4,1}^{(1)} = (2, 0, -2, 0)$ and $c_{4,1}^{(1)1} = (0, 2, 0, -2)$ are orthogonal). Every divisor $p_i \mid N$ has $\hat{U}_{p_i}$ free of $(4, 1)$—equivalently, satisfies $p_i \in \{1, 2, 4\}$—if and only if $N \mid 4$, so $\mathbf{C}^T \mathbf{C}$ and $\mathbf{D}^T \mathbf{D}$ are diagonal iff $N \mid 4$ (and non-diagonal iff $\neg (N \mid 4)$).
- **Lean witnesses & repair (`NonOrthogonalNPM.lean`)**:
  - Counterexamples at $p = 4, N = 4$: `Papers.arxiv_2107_06173.sum_fin_four_ccps1_mul_shift_one`, `Papers.arxiv_2107_06173.sum_fin_four_ccps2_mul_shift_one`, `Papers.arxiv_2107_06173.isDiag_transpose_ccpt1Matrix_four_mul_self`, `Papers.arxiv_2107_06173.isDiag_transpose_ccpt2Matrix_four_mul_self`.
  - Sharp iff criteria & $N = 5$ witness: `Papers.arxiv_2107_06173.sum_fin_ccps2_mul_shift_one_ne_zero` ($p \ne 4$), `Papers.arxiv_2107_06173.isDiag_transpose_ccpt1Matrix_mul_self_iff`, `Papers.arxiv_2107_06173.isDiag_transpose_ccpt2Matrix_mul_self_iff`, `Papers.arxiv_2107_06173.not_isDiag_transpose_ccpt1Matrix_five_mul_self`, `Papers.arxiv_2107_06173.not_isDiag_transpose_ccpt2Matrix_five_mul_self`.

### 3. Column-Dependent Diagonal Normalization in $\mathbf{E}^T \mathbf{E}$
- **Source location**: `bare_jrnl.tex:815–818, 823` (`arXiv:2107.06173v1`, Section VI).
- **Statement in source**: Section VI writes $\mathbf{E}^T \mathbf{E} = 2 N M \mathbf{I}$ (`bare_jrnl.tex:815–818`) and $\boldsymbol{\beta} = \frac{1}{2 N M}\mathbf{E}^T \mathbf{x}$ (`bare_jrnl.tex:823`), where $M = 1/2$ for $p_i \in \{1, 2\}$ and $M = 1$ for $p_i \ge 3$, written notationally as if $2 N M \mathbf{I}$ were a scalar multiple of the identity.
- **Mathematical note**: Since $M = M(p_i)$ varies by divisor block $p_i$, $\mathbf{E}^T \mathbf{E}$ is diagonal with entries $2 N M(p_i)$, and is not a uniform scalar multiple $c \mathbf{I}$ whenever $N$ has both a divisor in $\{1, 2\}$ and a divisor $\ge 3$ (e.g. $N = 3$, where $p_1 = 1$ gives diagonal entry $3$ and $p_2 = 3$ gives diagonal entry $6$).
- **Lean witnesses & repair (`OrthogonalCCPT.lean`)**:
  - Counterexample at $N = 3$: `Papers.arxiv_2107_06173.not_exists_scalar_transpose_occptMatrix_mul_self_three`.
  - Sharp diagonal Gram & analysis/synthesis identities: `Papers.arxiv_2107_06173.transpose_occptMatrix_mul_self`, `Papers.arxiv_2107_06173.eq_occptMatrix_mulVec_iff`.

### 4. Algebraic OCCPT Index Range for Boundary Divisors $p_i \in \{1, 2\}$
- **Source location**: `bare_jrnl.tex:827, 835, 841, 848, 854–856` (`arXiv:2107.06173v1`, Section VI, `` and ``).
- **Statement in source**: Equations `` (`bare_jrnl.tex:827`) and `` (`bare_jrnl.tex:854–856`) sum over $p_i \mid N$ and $1 \le k \le \lfloor p_i / 2 \rfloor$ with $\gcd(k, p_i) = 1$, combining $\beta_{0, k, i} c_{p_i, k}^{(1)}(n) + \beta_{1, k, i} c_{p_i, k}^{(2)}(n)$.
- **Mathematical note**: Literally summing $1 \le k \le \lfloor p_i / 2 \rfloor$ drops the $p_i = 1$ term (where $\lfloor 1/2 \rfloor = 0 < 1$) and retains a duplicate $\beta_{1, 1, 2} c_{2, 1}^{(2)}$ term at $p_i = 2$ (where $c_{2, 1}^{(2)} = c_{2, 1}^{(1)}$; see `bare_jrnl.tex:794`, which explicitly keeps only one column when $p_i \in \{1, 2\}$ in $\mathbf{\hat{E}}_{p_i}$). At $N = 2$, the literal double sum returns $0$ for $x = (1, 1)$ and $2(-1)^n$ for $x = (1, -1)$.
- **Lean witnesses & repair (`OrthogonalCCPT.lean`)**:
  - Counterexamples at $N = 2$: `Papers.arxiv_2107_06173.occpt_literal_sum_const_two_discrepancy`, `Papers.arxiv_2107_06173.occpt_literal_sum_alt_two_discrepancy`.
  - Sharp algebraic OCCPT pair over `ccpsIndexSet p_i` (with $\beta_{1}$ restricted to $p_i \ge 3$): `Papers.arxiv_2107_06173.occptSynth_occptCoeff`, `Papers.arxiv_2107_06173.occptCoeff0_occptSynth`, `Papers.arxiv_2107_06173.occptCoeff1_occptSynth`.

### 5. Table III Real Addition Counts for $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$
- **Source location**: `bare_jrnl.tex:2006–2007` (`arXiv:2107.06173v1`, Section VIII-B, Table III ``).
- **Statement in source**: Table III reports real addition counts of $N^2 \hat{N} + N \hat{N} - N^2 - N$ for CCPT/RPT dictionaries and $4 N^2 \hat{N} + 2 N \hat{N} - 2 N^2 - 2 N$ for the Farey dictionary.
- **Mathematical note**: The Table III multiplication counts ($N^2 \hat{N} + N \hat{N}$ and $4 N^2 \hat{N} + 2 N \hat{N}$) exactly match diagonal column scaling $\mathbf{F} \mathbf{T}^{-2}$ followed by $(\mathbf{F}\mathbf{T}^{-2})\mathbf{F}^H$. However, scaling by a diagonal matrix requires zero additions, and multiplying $N \times \hat{N}$ by $\hat{N} \times N$ takes $N^2 (\hat{N} - 1)$ real additions (real $\mathbf{F}$) or $N^2 (4 \hat{N} - 2)$ real additions (complex $\mathbf{F}$: two real additions per complex product plus two per complex sum). Thus the Table III addition formulas exceed the exact counts by $N(\hat{N} - 1)$ (CCPT/RPT) and $2 N(\hat{N} - 1)$ (Farey) for all $N \ge 1, \hat{N} \ge 2$ (e.g. $1716$ vs. $1584$ and $6888$ vs. $6624$ at $N = \hat{N} = 12$).
- **Lean witnesses & repair (`NonDivisorSubspaces.lean`)**:
  - Exact counts, discrepancy theorem, and $N = \hat{N} = 12$ witness: `Papers.arxiv_2107_06173.gramMatMulRealAdds`, `Papers.arxiv_2107_06173.gramMatMulComplexAdds`, `Papers.arxiv_2107_06173.tableIII_adds_discrepancy`, `Papers.arxiv_2107_06173.tableIII_adds_discrepancy_witness_twelve`.

## Source & Attribution

- **Title**: *Orthogonal and Non-Orthogonal Signal Representations Using New Transformation Matrices Having NPM Structure*
- **Author(s)**: Shaik Basheeruddin Shah, Vijay Kumar Chakka, Arikatla Satyanarayana Reddy
- **Copyright**: Copyright © 2021 Shaik Basheeruddin Shah, Vijay Kumar Chakka, Arikatla Satyanarayana Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06173 (`arXiv:2107.06173v1`); DOI: https://doi.org/10.1109/TSP.2020.2971936; IEEE Transactions on Signal Processing, 06 February 2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2107.06173v1` (`bare_jrnl.tex`, imported via `Papers/arxiv_2107_06173.lean`, all declarations in `namespace Papers.arxiv_2107_06173`).
- **Deductive coverage**: Formalizes every compiled mathematical definition, lemma, theorem, remark, transform pair, algorithm, arithmetic operation count, table identity/discrepancy, flow graph, and analytical signal example across Sections I-B through VIII-D and the Appendices of `bare_jrnl.tex`, including:
  - Section II (`NPB`, Properties 1–2);
  - Section III (`dftMtrx`, `Rpi`, Theorem 1, `Rpi1`, Remark 1);
  - Section IV (CCPS definitions, periodicity, symmetries, DFTs, Parseval sums, Theorems 2–3, and the Appendix orthogonality proof);
  - Section V (rank-2 circulant decompositions, 1-step downshifted bases, CCPT$^{(1)}$ and CCPT$^{(2)}$ NPM pairs, and exact $N \mid 4$ orthogonality);
  - Section VI (Theorem 4, orthogonal OCCPT matrix $\mathbf{E}$ and diagonal $\mathbf{E}^T \mathbf{E}$, algebraic OCCPT pair, circular shift, circular convolution, Parseval relation, periodicity, DFT relations, and Appendix proofs);
  - Section VII (rational frequency sets $H_1(N), H_2(N)$, reinterpreted $\mathbf{\hat{E}}$, $2^v$-point DIT-FOCCPT algorithm, Figure 1 8-point flow graph, and Table I operation comparisons);
  - Section VIII (divisor period/frequency/phase estimation and $N = 54$ example, period-set dictionaries and Vandermonde full row rank, weighted minimum-norm estimation and real reduction, Table III/IV comparisons, RPT $2^k$ orthogonality criterion, $P = \{6, 8\}$ non-divisor example, and Section VIII-D CCS band-pass filter equivalence with an $N = 18$ witness).
- **Empirical evaluations**: Simulation figures and empirical SNR/ECG waveform plots (Table II and Figures 2–5 in Section VIII, constructed using noisy test signals and PhysioNet ECG-ID record 19) are empirical experiments outside formal deductive scope; all underlying mathematical identities, projections, and analytical examples are formalized.

## Source Formalization Notes

Five minor Case-1 statement discrepancies in `arXiv:2107.06173v1` are witnessed by zero-`sorry` counterexample theorems and paired with adjusted formulations in `## Formalization Notes`:
1. Boundary $L \le 2$ in CCPS$^{(2)}$ frequency half-shift antiperiodicity and DFT formula (`bare_jrnl.tex:503, 513–515`, `ConjugatePairSums.lean`).
2. CCPT$^{(1)}$ and CCPT$^{(2)}$ orthogonality boundary $N \mid 4$ (`bare_jrnl.tex:598, 673, 767`, `NonOrthogonalNPM.lean`).
3. Block-dependent diagonal normalization $2 N M(p_i)$ in $\mathbf{E}^T \mathbf{E}$ (`bare_jrnl.tex:815–818, 823`, `OrthogonalCCPT.lean`).
4. Algebraic OCCPT sum index bounds for $p_i \in \{1, 2\}$ (`bare_jrnl.tex:827, 835, 841, 848, 854–856`, `OrthogonalCCPT.lean`).
5. Table III real addition counts for $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ (`bare_jrnl.tex:2006–2007`, `NonDivisorSubspaces.lean`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2107_06173.lean` | Public barrel re-exporting all 12 formalization modules |
| `Defs.lean` | Core index sets, NPM structure, DFT/RPT/CCPS/CCPT/OCCPT/dictionary definitions |
| `NestedPeriodicDFT.lean` | Sec. II–III: NPM direct-sum theory, DFT rearrangement, circulant rank, RPT NPM, CCS splitting |
| `ConjugatePairSums.lean` | Sec. IV & App.: CCPS Euler formulas, periodicity, symmetry, DFTs, Parseval, Theorems 2–3 |
| `NonOrthogonalNPM.lean` | Sec. V: rank-2 circulant factorizations, 1-step shift bases, CCPT$^{(1)}$/CCPT$^{(2)}$ pairs, $N \mid 4$ criterion |
| `OrthogonalCCPT.lean` | Sec. VI & App.: Theorem 4, $\mathbf{E}$, OCCPT pair, circular shift/convolution, Parseval, DFT relation |
| `OCCPTReinterpretation.lean` | Sec. VII-A: $H_1(N), H_2(N)$, $\mathbf{\hat{E}}$ column permutation, frequency-domain OCCPT pair |
| `FastOCCPT.lean` | Sec. VII-B–D: $2^v$-point DIT-FOCCPT, Figure 1 8-point flow graph, Table I operation counts |
| `PeriodEstimation.lean` | Sec. VIII-A & VIII-D: divisor period/frequency/phase estimation, $N = 54$, CCS band-pass equivalence |
| `PeriodDictionaries.lean` | Sec. VIII-B: arbitrary period-set dictionaries and Farey Vandermonde full row rank ($N \le \hat{N}$) |
| `DictBasisEquiv.lean` | Sec. VIII-B: invertible $N$-independent basis changes and full row rank for all 5 dictionaries |
| `WeightedMinNormDict.lean` | Sec. VIII-B: positive-definite Gram matrix, weighted $\ell_2$ optimality, real reduction bridge |
| `NonDivisorSubspaces.lean` | Sec. VIII-B.1–C: Farey symmetry, Tables III–IV, RPT $2^k$ criterion, $P = \{6, 8\}$ non-divisor example |
