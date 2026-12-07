# A Determinantal Identity for the Permanent of a Rank 2 Matrix (`arXiv:2108.02528v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam W. Marcus, *"A Determinantal Identity for the Permanent of a Rank 2 Matrix"*, `arXiv:2108.02528v2` (submitted 2021-08-05).

## Formalization Notes

All main theorems, lemmas, and corollaries of Adam W. Marcus, *"A Determinantal Identity for the Permanent of a Rank 2 Matrix"* (`arXiv:2108.02528v2`, `main.tex`), are mathematically sound as stated. Two minor notational discrepancies in intermediate displayed equations are recorded below alongside their compiling real-carrier counterexamples and repairs in `Papers/arxiv_2108_02528/BlockConjecture.lean`.

### E1. Cycle Count $|\sigma|$ vs. Permutation Sign in `main.tex:67, 169–170, 205`

- **Source location**: Section 1 (`main.tex:67`), Section 2 (`main.tex:169–170`), and Section 2.1 (``, `main.tex:205`) in `arXiv:2108.02528v2`.
- **Note**: Line 169 defines $|\sigma|$ as the number of cycles in the cycle decomposition of a permutation $\sigma \in S_n$, while line 67 writes $\det[A] = \sum_{\sigma \in S_n} (-1)^{|\sigma|} \prod_{i=1}^n A(i, \sigma(i))$ and line 205 writes $p(x_1, \dots, x_n) = (-1)^{|\pi|} p(x_{\pi(1)}, \dots, x_{\pi(n)})$ as the equivalent characterization of alternating polynomials (which change sign under adjacent transpositions on `main.tex:193–195`). For $n = 3$ over $\mathbb{R}$, neither interpretation of cycle count equals the permutation sign $\mathrm{sgn}(\sigma) = (-1)^{n - c(\sigma)}$:
  1. Counting all cycles in the cycle partition of $[3]$ (including fixed points/`1`-cycles), the identity permutation $\mathrm{id} \in S_3$ has $3$ cycles, so $(-1)^{|\mathrm{id}|} = -1 \ne +1$, giving $\sum_{\sigma \in S_3} (-1)^{|\sigma|} \prod_{i=1}^3 I_3(i, \sigma(i)) = -1 \ne 1 = \det[I_3]$ and $\Delta(0, 1, 2) = 2 \ne -2 = (-1)^{|\mathrm{id}|} \Delta(0, 1, 2)$ (`Papers.arxiv_2108_02528.errata_E1_cyclePartitionCount_vandermonde`).
  2. Counting only nontrivial cycles (length at least $2$), the $3$-cycle $\pi = (1\,2\,3) \in S_3$ is an even permutation with $1$ nontrivial cycle, so $\Delta(0, 1, 2) = 2 \ne -2 = (-1)^{1} \Delta(1, 2, 0)$ (`Papers.arxiv_2108_02528.errata_E1_nontrivialCycleCount_vandermonde`).
- **Formalization**: Using the standard permutation sign `Equiv.Perm.sign` (`(-1)^{n - c(\sigma)}`), `Papers.arxiv_2108_02528.IsAlternatingPoly` matches the adjacent-transposition definition of `main.tex:191–196` (`isAlternatingPoly_iff_forall_swap_succ`) and satisfies `vandermondeProd_eq_sign_smul_comp` for all $n$.

### E2. Column-Deletion Index Shift $Q_{\vec{x}}^p$ vs. $Q_{\vec{x}}^{p-1}$ in `main.tex:495–500`

- **Source location**: Proof of Corollary 7 (``, `main.tex:495–500`) in `arXiv:2108.02528v2`.
- **Note**: For the $n \times (n + 1)$ matrix $\hat{Q}_{\vec{x}}(i, j) = x_i^{j-1}$ ($1 \le i \le n$, $1 \le j \le n + 1$), when $K \in \binom{[n+1]}{n}$ has complement $[n+1] \setminus K = \{p\}$ for $p \in [n + 1]$, `main.tex:497` writes $|\hat{Q}_{\vec{x}}|_{[n], K} = |Q_{\vec{x}}^p|$. Because column $p$ of $\hat{Q}_{\vec{x}}$ carries exponent $p - 1$, deleting column $p$ omits exponent $p - 1 \in \{0, \dots, n\}$ and yields $(Q_{\vec{x}}^{p-1})^{\mathsf{T}}$ (whose determinant is $\det[Q_{\vec{x}}^{p-1}]$) rather than $Q_{\vec{x}}^p$ (indeed for $p = n + 1$, $Q_{\vec{x}}^{n+1}$ lies outside $\{Q_{\vec{x}}^k\}_{k=0}^n$). For $n = 1$, $\vec{x} = (2) \in \mathbb{R}^1$, and $K = \{2\} \subseteq \{1, 2\}$ (complement $p = 1$), $|\hat{Q}_{\vec{x}}|_{[1], K} = 2 = \det[Q_{\vec{x}}^0] \ne 1 = \det[Q_{\vec{x}}^1]$ (`Papers.arxiv_2108_02528.errata_E2_QHatMatrix_minor_counterexample`).
- **Formalization**: In $0$-based indexing (`q : Fin (n + 1)` corresponding to $q = p - 1$), `QHatMatrix_submatrix_succAbove_eq_QMatrix_transpose` and `cauchyBinetMinor_QHatMatrix_erase_eq_det_QMatrix` establish $|\hat{Q}_{\vec{x}}|_{[n], [n+1] \setminus \{q\}} = \det[Q_{\vec{x}}^q] = e_{n-q}(\vec{x}) \Delta(\vec{x})$. Because $\binom{n}{p-1} = \binom{n}{n - (p - 1)}$, the conclusion of Corollary 7 (`main.tex:468–469`) holds without modification (`det_one_add_mul_pow`).

## Source & Attribution

- **Title**: *A Determinantal Identity for the Permanent of a Rank 2 Matrix*
- **Author(s)**: Adam W. Marcus
- **Copyright**: Copyright © 2021 Adam W. Marcus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.02528 (`arXiv:2108.02528` / `arXiv:2108.02528v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All proved results in `Papers/arxiv_2108_02528/` and its companion reusable permanent modules in `PaperLib/LinearAlgebra/Permanent/` compile with zero `sorry`s and zero custom axioms, depending solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Proved theorems, lemmas, and corollaries (`Sections 1–3`)**: Every numbered theorem, lemma, and corollary of `arXiv:2108.02528v2` — Theorem 1 (``, Carlitz–Levine), Lemma 2 (``), Theorem 3 (``, Cauchy–Binet), Lemma 4 (``), Lemma 5 (``), Corollary 6 (``), Corollary 7 (``), Corollary 8 (``), and the main result Theorem 9 (``, $(n!)^2 \det[X_n] = n^n \det[X_{n-1}]\,\mathrm{per}[X]$ for matrices of rank at most $2$) — is proved under standard Lean axioms following the preprint's mathematical arguments.
- **Open conjecture in Section 4 (`main.tex:616–629`)**: The concluding conjecture $\mathrm{per}\begin{bmatrix} T & T \\ T & T \end{bmatrix} \le \binom{2n}{n} \mathrm{per}[T]^2$ for real $n \times n$ matrices $T$ of rank at most $2$ is formalized as the canonical `Prop` predicate `Matrix.RankTwoBlockPermanentConjecture` in `PaperLib/LinearAlgebra/Permanent/RankTwoBlock.lean` and passed as an explicit hypothesis in `permanent_fromBlocks_le_of_conjecture`, alongside unconditional proofs for $\mathrm{rank}(T) \le 1$ (where equality holds in every dimension) and $n \le 2$ (via the exact $2 \times 2$ identity $6\,\mathrm{per}[T]^2 - \mathrm{per}\begin{bmatrix} T & T \\ T & T \end{bmatrix} = 2\,\det[T]^2$), plus a $3 \times 3$ rank-$3$ sharpness counterexample.
- **Motivational remark in Section 1.1 (`main.tex:121–164`)**: In Section 1.1, the eigenvalue-difference matrix $\{x - \lambda_i(A) - \lambda_j(B)\}_{i, j = 1}^n$ is formalized (`eigenvalueDiffMatrix`), proved to have rank at most $2$ (`rank_eigenvalueDiffMatrix_le_two`), and specialized into the main Hadamard-power identity (`factorial_sq_mul_det_hadamardPowNat_eigenvalueDiffMatrix`). The surrounding Haar-measure random-matrix expectation display (`main.tex:148–150`) is informal motivational background from finite free probability citing external literature rather than a proved claim of the preprint.

## Module Map

| Module | Contents & Source Correspondence (`main.tex`, `arXiv:2108.02528v2`) |
|:--- |:--- |
| `Papers/arxiv_2108_02528/Defs.lean` | Hadamard powers `hadamardPowNat` and `hadamardZPow` (`main.tex:96–100`), `vandermondeProd` and `vandermondePoly` (`main.tex:224–228`), `IsAlternatingPoly` and transposition characterizations (`main.tex:191–207`), `QMatrix`, `QMatrixPoly`, and `QHatMatrix` (`main.tex:349–357, 473–476`), and `cauchyBinetMinor` (`main.tex:280–285`). |
| `Papers/arxiv_2108_02528/Alternating.lean` | Adjacent-transposition characterization of symmetric polynomials and repeated-entry vanishing of alternating polynomials (`main.tex:185–210`), evaluation formulas for $e_k$ and $p_k$ (`main.tex:211–223`), Lemma 2 (`exists_isSymmetric_mul_vandermondePoly`, `main.tex:231–272`), and Theorem 3 (`cauchyBinetMinor_mul` and its $k = 1$ and $k = n$ specializations, `main.tex:289–307`). |
| `Papers/arxiv_2108_02528/AlternantDet.lean` | Lemma 5 (`det_QMatrixPoly` and `det_QMatrix`: $\det[Q_{\vec{x}}^k] = e_{n-k}(\vec{x})\Delta(\vec{x})$ over arbitrary commutative rings, proved via Vandermonde divisibility, homogeneity, variable-degree bounds, and the diagonal monomial coefficient, `main.tex:382–421`) and explicit $3 \times 3$ matrices/determinants at $k = 0, 1, 3$ (`main.tex:358–380`). |
| `Papers/arxiv_2108_02528/MainIdentity.lean` | Lemma 4 (`permanent_one_add_mul`, `main.tex:314–347`), Corollary 6 (`det_one_add_mul_pow_pred`, `main.tex:429–454`), Corollary 7 (`det_one_add_mul_pow_commRing` and `det_one_add_mul_pow`, `main.tex:460–503`), Corollary 8 (`factorial_sq_mul_det_pow_eq_one_add_mul`, `main.tex:507–537`), and Theorem 9 (`factorial_sq_mul_det_hadamardPowNat_vecMulVec_add`, `factorial_sq_mul_det_hadamardPowNat_of_rank_le_two`, and `factorial_sq_mul_det_hadamardPowNat_of_rank_eq_two`, proved via $4n$-variable multi-homogeneous monomial specialization, `main.tex:540–600`). |
| `Papers/arxiv_2108_02528/BlockConjecture.lean` | Theorem 1 (`det_hadamardZPow_neg_two_of_rank_le_two` and `det_hadamardZPow_neg_two_of_rank_eq_two`, `main.tex:102–108`), `eigenvalueDiffMatrix` (`main.tex:148–152`), Section 4 block-permanent conjecture interface and unconditional base cases (`main.tex:616–631`), intended-domain $3 \times 3$ real rank-$2$ non-vacuity and rank-$3$ sharpness witnesses, and counterexamples/repairs for the notation discrepancies documented in `## Formalization Notes`. |
| `PaperLib/LinearAlgebra/Permanent/CarlitzLevine.lean` | Reusable permanent row/column scaling and row-$0$ expansion, rank-at-most-$2$ outer-product decomposition, Borchardt's identity (1855), and the Carlitz–Levine theorem (1960) over infinite fields. |
| `PaperLib/LinearAlgebra/Permanent/RankTwoBlock.lean` | Canonical open conjecture `Matrix.RankTwoBlockPermanentConjecture`, Kronecker permanent bridge, rank-at-most-$1$ equality, exact $2 \times 2$ defect identity, unconditional validity for $n \le 2$, and $3 \times 3$ rank-$3$ sharpness. |
