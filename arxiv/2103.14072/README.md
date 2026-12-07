# Formalization of `arXiv:2103.14072`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pavel Loučka and Petr Vašík, *"On multi-conditioned conic fitting in Geometric algebra for conics"* (`arXiv:2103.14072v1`, 2021-03-25).

All declarations live in `namespace Papers.arxiv_2103_14072` and compile with zero `sorry`s solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On multi-conditioned conic fitting in Geometric algebra for conics*
- **Author(s)**: Pavel Loučka, Petr Vašík
- **Copyright**: Copyright © 2021 Pavel Loučka, Petr Vašík (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14072v1 (`arXiv:2103.14072v1`, 2021-03-25); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Complete coverage of compiled mathematical results**: Definition 2.1, Theorems 4.1–4.3, Propositions 1–8, and the Section 2 conic-matrix inner-product extraction formulas (together with the reduced implementation matrices, corner-entry reduction, projective scaling invariance, and nested-optima monotonicity) are formalized in Lean 4 under standard Lean axioms.
- **Sharp repairs, non-degeneracy hypotheses, and counterexamples**: As documented in [Formalization Notes](#formalization-notes), the unrestricted dataset-symmetrisation claims in Propositions 5 and 8 fail when a line through the origin has smaller symmetrised GAC cost than every unit conic in the target family. Both propositions are formally refuted in their unrestricted form on a concrete seven-point conic-non-degenerate dataset (`proposition_centred_symmetrisation_counterexample`, `proposition_aligned_centred_symmetrisation_counterexample`) and proved with sharp necessary-and-sufficient spectral dominance hypotheses (`proposition_solution_centred_symmetrisation_repaired`, `proposition_solution_aligned_centred_symmetrisation_repaired`, and their `_necessity` converses). The sign swap in the Section 2 diagonal conic-matrix inner-product formulas is likewise formally refuted (`conicMatrix_diag_inner_counterexample`) and repaired (`conicMatrix_zero_zero_eq_inner`, `conicMatrix_one_one_eq_inner`). Explicit conic-non-degeneracy hypotheses (`(reduced*DataMatrix pts).PosDef`) are added to Propositions 1, 2, 3, 4, 6, and 7 to rule out exact-fit datasets where `0` is an unnormalizable null-cone eigenvalue. Joint non-vacuity of all positive-definiteness and spectral dominance hypotheses is verified on a six-point dataset (`intended_domain_non_vacuous`).
- **Numerical experiments**: Section 5 of the paper presents MATLAB implementations, synthetic datasets, and visual plots (`Q.pdf`, `Q0_Q0dir.pdf`, `Q0sym.pdf`, `QAL0_QAL0dir.pdf`, `QAL0sym.pdf`, `Qal.pdf`) without additional mathematical theorems; all algebraic identities underlying the reduced implementation matrices (`6 × 6`, `5 × 5`, `4 × 4`, and `3 × 3`) are formally proved.

## Module Structure

- [`Papers/arxiv_2103_14072.lean`](Papers/arxiv_2103_14072/): top-level export umbrella.
- [`GAC.lean`](Papers/arxiv_2103_14072/GAC.lean): Clifford algebra `GAC = Cl(5, 3)`, signature `(5, 3)` congruence, null-cone embedding `C : ℝ² → ℝ^{5,3}`, IPNS conic evaluation and conic matrix, Theorems 4.1–4.3, CRA metric submatrices, and GAC data matrix `P`.
- [`QuadraticOpt.lean`](Papers/arxiv_2103_14072/QuadraticOpt.lean): general Schur-complement decomposition, Lagrangian stationarity, indefinite-constraint eigenvalue minimization, and explicit `2 × 2` closed-form fourth-root minimization.
- [`Blocks.lean`](Papers/arxiv_2103_14072/Blocks.lean): IPNS conic subspaces, data-matrix block decompositions, reduced data matrices, and fitting operators `Pcon`, `PconAl`, `PconCentred`, and `PconAlCentred`.
- [`GeneralAndAligned.lean`](Papers/arxiv_2103_14072/GeneralAndAligned.lean): general and axes-aligned conic fitting (Propositions 1 and 2), reduced `6 × 6` and `5 × 5` implementation matrices, scaling invariance, and aligned scalar-block singularity characterization.
- [`CentredAndDirect.lean`](Papers/arxiv_2103_14072/CentredAndDirect.lean): origin-centred and axes-aligned origin-centred conic fitting (Propositions 3, 4, 6, and 7), reduced `4 × 4` and `3 × 3` implementation matrices, `Pcon` symmetry pattern and corner-entry identity, and nested-optima monotonicity.
- [`Symmetrisation.lean`](Papers/arxiv_2103_14072/Symmetrisation.lean): central dataset symmetrisation, exact block-decoupled operators, and sharp spectral equivalence and necessity for Proposition 5.
- [`SymmetrisationAligned.lean`](Papers/arxiv_2103_14072/SymmetrisationAligned.lean): four-fold central and axial symmetrisation, sharp spectral equivalence and necessity for Proposition 8, explicit seven-point counterexamples to the unrestricted symmetrisation claims, and the six-point joint intended-domain non-vacuity witness.

## Result Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2103_14072.*`) |
| --- | --- | --- |
| Definition 2.1 (GAC `𝔾_{5,3}` and embedding `C`) | `conic_fit_text_ARXIV.tex:187-189` | `GAC`, `gacMetricMatrix`, `gacMetricMatrix_signature`, `gacEmbed`, `gacEmbedClifford`, `gacEmbed_inner`, `gacEmbed_null`, `clifford_sq_eq_one_iff` |
| Section 2 conic-matrix extraction formulas | `conic_fit_text_ARXIV.tex:231-238` | `conicMatrix_zero_zero_eq_inner`, `conicMatrix_one_one_eq_inner`, `conicMatrix_two_two_eq_inner`, `conicMatrix_zero_one_eq_inner`, `conicMatrix_zero_two_eq_inner`, `conicMatrix_one_two_eq_inner`, `conicMatrix_diag_inner_counterexample` |
| Proposition 1 (General conic fitting) | `conic_fit_text_ARXIV.tex:439-449` | `proposition_solution`, `proposition_solution_of_blocks` |
| Theorem 4.1 (Axes-aligned characterization) | `conic_fit_text_ARXIV.tex:697-702` | `theorem_aligned` |
| Proposition 2 (Axes-aligned conic fitting) | `conic_fit_text_ARXIV.tex:781-791` | `proposition_solution_aligned`, `proposition_solution_aligned_of_blocks`, `proposition_solution_aligned_of_reduced` |
| Theorem 4.2 (Origin-centred characterization) | `conic_fit_text_ARXIV.tex:1023-1028` | `theorem_centred`, `isConicCentre_iff_eq_conicCentre` |
| Proposition 3 (Origin-centred conic fitting) | `conic_fit_text_ARXIV.tex:1206-1217` | `proposition_solution_centred` |
| Proposition 4 (Direct origin-centred conic fitting) | `conic_fit_text_ARXIV.tex:1255-1278` | `proposition_solution_centred_substitution` |
| Proposition 5 (Central dataset symmetrisation) | `conic_fit_text_ARXIV.tex:1347-1349` | `proposition_solution_centred_symmetrisation_repaired`, `proposition_solution_centred_symmetrisation_necessity`, `proposition_centred_symmetrisation_counterexample` |
| Theorem 4.3 (Axes-aligned origin-centred characterization) | `conic_fit_text_ARXIV.tex:1770-1775` | `theorem_aligned_centred` |
| Proposition 6 (Axes-aligned origin-centred conic fitting) | `conic_fit_text_ARXIV.tex:1840-1851` | `proposition_solution_aligned_centred` |
| Proposition 7 (Direct axes-aligned origin-centred conic fitting) | `conic_fit_text_ARXIV.tex:1879-1901` | `proposition_solution_aligned_centred_substitution` |
| Proposition 8 (Four-fold dataset symmetrisation) | `conic_fit_text_ARXIV.tex:1915-1917` | `proposition_solution_aligned_centred_symmetrisation_repaired`, `proposition_solution_aligned_centred_symmetrisation_necessity`, `proposition_aligned_centred_symmetrisation_counterexample` |

## Formalization Notes

Source: Pavel Loučka, Petr Vašík, *"On multi-conditioned conic fitting in Geometric algebra for conics"*, `arXiv:2103.14072v1` (2021-03-25, `conic_fit_text_ARXIV.tex`).

### 1. Missing Spectral Hypothesis in Proposition 5

- **Location**: `conic_fit_text_ARXIV.tex:1347-1511` (`arXiv:2103.14072v1`).
- **Discrepancy**: Proposition 5 asserts unconditionally that applying general GAC conic fitting (Proposition 1) to the centrally symmetrised dataset $\{p_i, -p_i\}_{i=1}^N$ yields the solution of the origin-centred conic fitting problem (Proposition 3). In the proof (line 1432), the two middle-block eigenvectors $v_2^*, v_3^*$ of $P_{\mathrm{con}}^{0,\mathrm{sym}}$ are discarded on the geometric ground that they do not represent origin-centred conics. However, a line through the origin $u_1 x + u_2 y = 0$ with $u_1^2 + u_2^2 = 1$ is represented in GAC by the unit IPNS vector $Q_{\mathrm{line}} = (0, 0, 0, u_1, u_2, 0, 0, 0)^T$ satisfying $Q_{\mathrm{line}}^2 = 1$, is centrally symmetric, and corresponds to an eigenvector in the middle $2 \times 2$ block $2 M_{xy} = 2 \sum_i p_i p_i^T$ of $P_{\mathrm{con}}^{0,\mathrm{sym}}$. Whenever the minimal eigenvalue of $M_{xy}$ is strictly smaller than the origin-centred optimum $\lambda_1^0 = a + \sqrt{rs}$, the minimal non-negative eigenvalue of $P_{\mathrm{con}}^{0,\mathrm{sym}}$ comes from $2 M_{xy}$ rather than from $2 P_{\mathrm{con}}^0$, so general conic fitting on the centrally symmetrised dataset returns a line through the origin instead of an origin-centred conic.
- **Formal Counterexample**: `Papers.arxiv_2103_14072.proposition_centred_symmetrisation_counterexample` (proved under standard Lean axioms on the seven-point conic-non-degenerate dataset `symCounterexamplePts` $= [(1,1), (-1,1), (0,6), (0,0), (10,0), (20,0), (30,0)]$ with positive-definite $6 \times 6$ reduced data matrix, where $Q_{\mathrm{line}} = (0,0,0,0,1,0,0,0)^T$ achieves centrally symmetrised cost $2 \sum y_i^2 = 76$, strictly less than $2\lambda_1^0 = 2(-2441062/61331 + \sqrt{313036 \cdot 79502662}/61331) \approx 83.08$).
- **Sharp Repair**: Requiring $\lambda_1^0 < u^T M_{xy} u$ for every unit vector $u \in \mathbb{R}^2$ is both sufficient (`Papers.arxiv_2103_14072.proposition_solution_centred_symmetrisation_repaired`) and necessary (`Papers.arxiv_2103_14072.proposition_solution_centred_symmetrisation_necessity`) for the equivalence.
- **Additional Proof Sign Typo (lines 1454 and 1482)**: The corner eigenvectors $v_1^*, v_4^*$ (and $v_1^0, v_2^0$) for eigenvalues $a + \sqrt{rs}$ and $a - \sqrt{rs}$ are listed with first coordinates $+\sqrt{r/s}$ and $-\sqrt{r/s}$, respectively. Because the $2 \times 2$ Schur complement is positive definite, $r, s < 0$, so $r + \sqrt{rs} \cdot (-\sqrt{r/s}) = 0$ and the signs are swapped: $a + \sqrt{rs}$ has eigenvector $(-\sqrt{r/s}, 1)^T$ and $a - \sqrt{rs}$ has eigenvector $(+\sqrt{r/s}, 1)^T$ (proved in `Papers.arxiv_2103_14072.Pcon_centralSymPts_corner_eigenvector_pos` and `Papers.arxiv_2103_14072.Pcon_centralSymPts_corner_eigenvector_neg`).

### 2. Missing Spectral Hypothesis in Proposition 8

- **Location**: `conic_fit_text_ARXIV.tex:1915-2113` (`arXiv:2103.14072v1`).
- **Discrepancy**: Proposition 8 asserts unconditionally that applying general GAC conic fitting (Proposition 1) to the four-fold symmetrised dataset $\{(\pm x_i, \pm y_i)\}_{i=1}^N$ yields the solution of the axes-aligned origin-centred conic fitting problem (Proposition 6). As in Proposition 5, the coordinate axes $x = 0$ and $y = 0$ are unit IPNS vectors in GAC corresponding to the diagonal middle-block eigenvalues $4 \sum x_i^2$ and $4 \sum y_i^2$ of $P_{\mathrm{con}}^{al,0,\mathrm{sym}}$. Whenever $\min(\sum x_i^2, \sum y_i^2) < \lambda_1^{al,0} = a' + \sqrt{r's'}$, general conic fitting on the four-fold symmetrised dataset returns a coordinate axis rather than the axes-aligned origin-centred solution.
- **Formal Counterexample**: `Papers.arxiv_2103_14072.proposition_aligned_centred_symmetrisation_counterexample` (proved under standard Lean axioms on the same seven-point dataset `symCounterexamplePts`, where $Q_{\mathrm{line}} = (0,0,0,0,1,0,0,0)^T$ achieves four-fold symmetrised cost $4 \sum y_i^2 = 152 < 4 \lambda_1^{al,0} \approx 166.16$).
- **Sharp Repair**: Requiring $\lambda_1^{al,0} < \sum x_i^2$ and $\lambda_1^{al,0} < \sum y_i^2$ is both sufficient (`Papers.arxiv_2103_14072.proposition_solution_aligned_centred_symmetrisation_repaired`) and necessary (`Papers.arxiv_2103_14072.proposition_solution_aligned_centred_symmetrisation_necessity`) for the equivalence.
- **Additional Proof Typos**:
  - At lines 1934 and 1939, the last coordinate of the embedded points $P_i^{+-}$ and $P_i^{-+}$ is written as $x_i y_i$ instead of $-x_i y_i$.
  - At lines 1948–1949 and 1967–1968, the off-diagonal middle-block entry $b^{**}$ of $P_{\mathrm{con}}^{al,0,\mathrm{sym}}$ is written as a generic symbol, whereas under four-fold symmetrisation it vanishes identically (`Papers.arxiv_2103_14072.Pcon_fullSymPts`).

### 3. Sign Swap in Section 2 Inner-Product Matrix Extraction Formulas

- **Location**: `conic_fit_text_ARXIV.tex:232-233` (`arXiv:2103.14072v1`).
- **Discrepancy**: The inner-product extraction formulas for the diagonal conic-matrix entries are printed as $q_{11} = Q_I \cdot \frac{1}{2}(n_+ - n_-)$ and $q_{22} = Q_I \cdot \frac{1}{2}(n_+ + n_-)$. With the bilinear form $B$ in eq. (4) (where $\bar{n}_+ \cdot n_+ = \bar{n}_- \cdot n_- = -1$) and the conic matrix in eq. (2) (where $q_{11} = -\frac{1}{2}(\bar{v}^+ + \bar{v}^-)$ and $q_{22} = -\frac{1}{2}(\bar{v}^+ - \bar{v}^-)$), the signs on $n_-$ are swapped: $q_{11} = Q_I \cdot \frac{1}{2}(n_+ + n_-)$ and $q_{22} = Q_I \cdot \frac{1}{2}(n_+ - n_-)$.
- **Formal Counterexample**: `Papers.arxiv_2103_14072.conicMatrix_diag_inner_counterexample` (proved under standard Lean axioms on the unit-norm axes-aligned origin-centred real ellipse `ipnsConic 0 (3 / 8) (1 / 2) 0 0 (-1)`, representing $7x^2 + y^2 = 16$ through $(0, 4)$, where $q_{11} = -7/16 \neq -1/16 = Q_I \cdot \frac{1}{2}(n_+ - n_-)$ and $q_{22} = -1/16 \neq -7/16 = Q_I \cdot \frac{1}{2}(n_+ + n_-)$).
- **Repair**: The corrected identities are proved in `Papers.arxiv_2103_14072.conicMatrix_zero_zero_eq_inner` and `Papers.arxiv_2103_14072.conicMatrix_one_one_eq_inner`.

### 4. Conic Non-Degeneracy Hypotheses in Propositions 1, 2, 3, 4, 6, and 7

- **Location**: `conic_fit_text_ARXIV.tex:439-495, 781-817, 1206-1278, 1840-1901` (`arXiv:2103.14072v1`).
- **Context**: In the source paper, Propositions 1, 2, 3, 4, 6, and 7 state the matrix-operator eigenvector and direct fourth-root solutions without explicit data non-degeneracy hypotheses in the proposition statements (mentioning only invertibility of $P_0$ or $P_0^{al}$ in the proofs). However, invertibility of $P_0$ (or $P_0^{al}$) alone is not sufficient:
  1. **Exact-fit / null-cone degeneracy**: Even when $P_0$ (or $P_0^{al}$) is positive definite, if a nonzero IPNS conic in the target family passes through every data point (for example, four points lying on the rectangular hyperbola $x^2 - y^2 = 1$), the reduced data matrix and its Schur complement are singular, so $\lambda = 0$ is the minimal non-negative eigenvalue of the fitting operator and its eigenvector can lie on the null cone $v^T B_c v = 0$ (unnormalizable to $v^T B_c v = 1$). In Propositions 4 and 7, a singular $2 \times 2$ Schur complement can additionally yield $r = 0$ or $s = 0$ (respectively $r' = 0$ or $s' = 0$), breaking the fourth-root formulas $\sqrt[4]{r/(4s)}$ and $\sqrt[4]{r'/(4s')}$.
  2. **Singularity of $P_0$ versus collinearity**: The proof remarks in Propositions 1 and 3 state that $P_0$ is invertible unless all data points lie on a single line. In fact, $P_0$ is the $2 \times 2$ Gram matrix of $(-x_i y_i, -\frac{1}{2}(x_i^2 - y_i^2))$, so $P_0$ is singular if and only if all points satisfy a nontrivial homogeneous rectangular-hyperbola asymptote relation $c_1 x y + c_2 (x^2 - y^2) = 0$ (a pair of orthogonal lines through the origin) rather than collinearity: points on $y = 1$ are collinear yet can yield positive-definite $P_0$, while non-collinear points distributed across the coordinate axes $x = 0$ and $y = 0$ satisfy $x_i y_i = 0$ identically and make $P_0$ singular.
- **Formalization**: Each fitting proposition adds the exact conic-non-degeneracy hypothesis that the corresponding reduced data matrix is positive definite—equivalently, no nonzero IPNS conic in the target family vanishes on all data points (`reducedDataMatrix_posDef_iff`, `reducedAlignedDataMatrix_posDef_iff`, `reducedCentredDataMatrix_posDef_iff`, `reducedAlignedCentredDataMatrix_posDef_iff`):
  - **Proposition 1**: `(reducedDataMatrix pts).PosDef` in `Papers.arxiv_2103_14072.proposition_solution` (with the sharper block-level form `proposition_solution_of_blocks` assuming `(dataBlockP0 pts).PosDef` and positive definiteness of the $4 \times 4$ Schur complement).
  - **Proposition 2**: `(reducedAlignedDataMatrix pts).PosDef` in `Papers.arxiv_2103_14072.proposition_solution_aligned` (and `proposition_solution_aligned_of_blocks`, `proposition_solution_aligned_of_reduced`; the exact vanishing criterion for $P_0^{al}$—all points lying on $x^2 - y^2 = 0$—is proved in `p0Al_eq_zero_iff`).
  - **Propositions 3 and 4**: `(reducedCentredDataMatrix pts).PosDef` in `Papers.arxiv_2103_14072.proposition_solution_centred` and `Papers.arxiv_2103_14072.proposition_solution_centred_substitution`, guaranteeing `(dataBlockP0 pts).PosDef`, positive definiteness of the $2 \times 2$ Schur complement, $r < 0$, $s < 0$, $a^2 < rs$, and strict positivity and normalizability of $\lambda_1^0 = a + \sqrt{rs}$.
  - **Propositions 6 and 7**: `(reducedAlignedCentredDataMatrix pts).PosDef` in `Papers.arxiv_2103_14072.proposition_solution_aligned_centred` and `Papers.arxiv_2103_14072.proposition_solution_aligned_centred_substitution`, guaranteeing $0 < P_0^{al}$, positive definiteness of the $2 \times 2$ Schur complement, $r' < 0$, $s' < 0$, and strict positivity and normalizability of $\lambda_1^{al,0} = a' + \sqrt{r's'}$.
- **Joint Non-Vacuity**: All four positive-definiteness hypotheses together with both symmetrisation spectral dominance conditions hold simultaneously on the six-point dataset `nonVacuityPts` (`Papers.arxiv_2103_14072.intended_domain_non_vacuous`).
