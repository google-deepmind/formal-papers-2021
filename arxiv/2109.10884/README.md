# Simple Exponential Acceleration of the Power Iteration Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2109.10884v1` by Congzhou M Sha and Nikolay V Dokholyan.

## Formalization Notes

The notes below record mathematical statement discrepancies and pseudocode boundary notes encountered while formalizing `arXiv:2109.10884v1` (*"Simple exponential acceleration of the power iteration algorithm"*, Congzhou M Sha and Nikolay V Dokholyan, `sd_xxx21.tex`), together with the corresponding Lean counterexamples and amended theorems in `namespace Papers.arxiv_2109_10884`.

---

### 1. Stopping Criterion $|x_{k+1} - x_k| > \mathrm{tol}$ in Algorithm 1 Under Negative Dominant Eigenvalues

- **Source location**: `arXiv:2109.10884v1`, Section 1, Algorithm 1 (``, `sd_xxx21.tex`, lines 58–65).
- **Statement in source**: Algorithm 1 normalizes each iterate by a positive norm, $x_{k+1} \leftarrow (A x_k) / |A x_k|$, and loops while $|x_{k+1} - x_k| > \mathrm{tol}$ for a general diagonalizable matrix $A \in \mathbb{R}^{n \times n}$ with a unique largest-magnitude eigenvalue $\lambda_1$.
- **Note**: When the strictly dominant eigenvalue $\lambda_1$ is strictly negative ($\lambda_1 < 0$), normalizing by the positive scalar $|A x_k|$ reverses the sign of the dominant component at every iteration. Even for a real symmetric $2 \times 2$ matrix with distinct eigenvalues and a generic initial vector non-orthogonal to both eigenvectors, consecutive normalized iterates approach antipodal unit vectors $\pm v_1$ rather than a single limit vector, so $|x_{k+1} - x_k|$ converges to $2 |v_1|$ rather than $0$ and the loop does not terminate for $\mathrm{tol} < 2 |v_1|$.
- **Lean counterexample**: On the real symmetric matrix `negDomMatrix = Matrix.diagonal ![-2, 1]` with initial vector `negDomInit = ![1, 1]` (`PowerIteration.lean`):
  - `powerIterVec_negDomMatrix_eq`: $x_k = [(-1)^k, 2^{-k}]^{\mathsf{T}}$ for all $k \in \mathbb{N}$.
  - `norm_sub_powerIterVec_negDomMatrix_eq_two` and `not_exists_powerIterVec_stop_negDomMatrix`: $\|x_{k+1} - x_k\|_\infty = 2$ for every $k \in \mathbb{N}$, so no $f \in \mathbb{N}$ satisfies $\|x_{f+1} - x_f\|_\infty \le \mathrm{tol}$ whenever $\mathrm{tol} < 2$, even though `tendsto_rayleighQuotient_negDomMatrix` shows the Rayleigh quotient converges to $-2$.
- **Amended statements**:
  - `tendsto_rayleighQuotient_powerIterVec` and `tendsto_mulVec_sub_rayleigh_smul_powerIterVec` (`PowerIteration.lean`): the Rayleigh quotient and eigenpair residual converge unconditionally for every nonzero strictly dominant eigenvalue over $\mathbb{R}$ or $\mathbb{C}$.
  - `tendsto_powerIterVec_of_pos`, `tendsto_norm_sub_powerIterVec_of_pos`, and `exists_powerIterVec_stop_of_pos` (`PowerIteration.lean`): when the strictly dominant eigenvalue is a positive real scalar ($\lambda_1 > 0$), $x_k$ converges and $\|x_{f+1} - x_f\| \le \mathrm{tol}$ is achieved for every $\mathrm{tol} > 0$.
  - `tendsto_min_norm_sub_add_powerIterVec_negDomMatrix` (`PowerIteration.lean`) and `exists_maxNormSquareMat_stop_negDomMatrix` (`ExponentialAcceleration.lean`): sign-invariant vector residuals converge to $0$, and Algorithm 3's repeated squaring resolves negative real eigenvalues automatically since $\lambda_1^{2^j} > 0$ for all $j \ge 1$.

---

### 2. Loop Bound `i <= j` in Algorithm 2 (``)

- **Source location**: `arXiv:2109.10884v1`, Section 1, Algorithm 2 (``, `sd_xxx21.tex`, lines 75–83).
- **Statement in source**: Given desired power $k = 2^j$, Algorithm 2 initializes $A_0 \leftarrow A$ and $i \leftarrow 0$, executes `do` $A_{i+1} \leftarrow A_i \cdot A_i$; $i \leftarrow i + 1$ `while` $i \le j$, and states the output as $A_f = A^k$.
- **Note**: Starting from $i = 0$, continuing while $i \le j$ executes the squaring body for $i = 0, 1, \dots, j$ ($j + 1$ squarings in total), terminating at $f = j + 1$ with $A_{j+1} = A^{2^{j+1}} = (A^k)^2$ rather than $A^k = A^{2^j}$.
- **Lean counterexample**: `repeatedSquare_succ_eq_sq_pow` and `repeatedSquare_offByOne_counterexample` (`PowerIteration.lean`) verify on $A = \mathrm{diag}(2, 1)$ at $j = 1$ ($k = 2^1 = 2$) that $j = 1$ squaring yields $A_1 = A^2$, whereas executing the extra step at $i = j = 1$ produces $A_2 = A^4 \neq A^2$.
- **Formalized statement**: `repeatedSquare_eq_pow` (`PowerIteration.lean`) proves that $j$ squaring steps (`i < j`, terminating at $f = j$) satisfy `repeatedSquare A j = A ^ (2 ^ j)` for all $j \in \mathbb{N}$.

---

### 3. Matrix Stopping Criterion $|A_{i+1} - A_i| > \mathrm{tol}$ in Algorithm 3 on Complex Matrices with Non-Real Dominant Eigenvalue

- **Source location**: `arXiv:2109.10884v1`, Section 2.1, Algorithm 3 (``, `sd_xxx21.tex`, lines 97–100) and Section 3, Table 2 / Figure 1D (`sd_xxx21.tex`, lines 137, 169–190, 201).
- **Statement in source**: Algorithm 3 normalizes $A_{i+1} \leftarrow (A_i \cdot A_i) / |A_i \cdot A_i|$ by a positive real matrix norm and loops while $|A_{i+1} - A_i| > \mathrm{tol}$; Section 1 introduces power iteration on diagonalizable $A \in \mathbb{C}^{n \times n}$ and Section 3 benchmarks Algorithm 3 on complex matrices.
- **Note**: For a general diagonalizable matrix $A \in \mathbb{C}^{n \times n}$ whose strictly dominant eigenvalue $\lambda_1 = |\lambda_1| e^{i\theta}$ has non-real phase such that $e^{i 2^j \theta}$ does not stabilize (which occurs whenever $\lambda_1 / |\lambda_1|$ is not a $2^m$-th root of unity), the normalized powers $A_j = \|A^{2^j}\|^{-1} A^{2^j}$ retain the rotating phase factor $(\lambda_1 / |\lambda_1|)^{2^j}$, so $\|A_{j+1} - A_j\|$ stays bounded away from $0$ even though the projected Rayleigh quotient $(x_f^\dagger A_0 x_f) / (x_f^\dagger x_f)$ converges at a double-exponential rate to $\lambda_1$.
- **Lean counterexample**: Let $\omega = (-1 + i\sqrt{3})/2$ (`complexPhaseOmega`, $\omega^3 = 1$) and `complexPhaseMatrix = Matrix.diagonal ![2 * complexPhaseOmega, 1]` with `complexPhaseInit = ![1, 1]` (`ExponentialAcceleration.lean`):
  - `tendsto_maxExpPowerIterRayleigh_complexPhaseMatrix`: the Rayleigh quotient of Algorithm 3 converges to the strictly dominant eigenvalue $2\omega$.
  - `maxNormSquareMat_complexPhaseMatrix_eq`, `norm_sub_maxNormSquareMat_complexPhaseMatrix_eq_sqrt_three`, and `not_exists_maxNormSquareMat_stop_complexPhaseMatrix`: for every $j \ge 1$, $A_j = \mathrm{diag}(\omega^{2^j}, 2^{-2^j})$ alternates its $(0, 0)$ entry between $\omega$ and $\omega^2$, giving $\|A_{j+1} - A_j\|_\infty = \sqrt{3}$ for all $j \ge 1$ and preventing $\|A_{f+1} - A_f\|_\infty \le \mathrm{tol}$ whenever $\mathrm{tol} < \sqrt{3}$.
- **Amended statements**:
  - `tendsto_expPowerIterRayleigh` (`ExponentialAcceleration.lean`): Rayleigh quotient convergence to $d_{i_0}$ holds unconditionally over both $\mathbb{R}$ and $\mathbb{C}$ for any nonzero strictly dominant eigenvalue.
  - `tendsto_normSquareMat_of_real_ne_zero`, `tendsto_norm_sub_normSquareMat_of_real_ne_zero`, and `exists_normSquareMat_stop_of_real_ne_zero` (`ExponentialAcceleration.lean`): whenever the strictly dominant eigenvalue is a nonzero real scalar $\mu \in \mathbb{R} \setminus \{0\}$ — which holds automatically for every nonzero dominant eigenvalue of a complex Hermitian matrix — $\mu^{2^j} > 0$ for all $j \ge 1$, so $A_j$ converges and $\|A_{f+1} - A_f\| \le \mathrm{tol}$ holds for every $\mathrm{tol} > 0$.

---

### 4. Modulus vs. Signed Eigenvalue Ordering in Algorithm 4 (``) on Indefinite Self-Adjoint Matrices

- **Source location**: `arXiv:2109.10884v1`, Section 2.1, Algorithm 4 (``, `sd_xxx21.tex`, lines 105–132).
- **Statement in source**: For a self-adjoint (Hermitian) matrix $A$, Algorithm 4 repeatedly invokes `PowerIteration(A_i)`, normalizes $e_i \leftarrow v / |v|$, updates $A_{i+1} \leftarrow A_i - \lambda e_i e_i^\dagger$, and describes the output as "The largest $k$ eigenvectors and eigenvalues of $A$".
- **Note**: A general self-adjoint matrix need not be positive semidefinite and can possess negative eigenvalues of strictly larger modulus than its positive eigenvalues. Because power iteration (Algorithms 1 and 3) amplifies eigenmodes according to $|\lambda|$ rather than signed value $\lambda$, iterative rank-one deflation extracts the $k$ nonzero eigenvalues of largest *modulus* $|\lambda|$; signed and modulus orderings coincide when $A$ is positive semidefinite.
- **Lean counterexample**: On the $2 \times 2$ indefinite real symmetric matrix `indefSymmMatrix = Matrix.diagonal ![1, -2]` (`HermitianDeflation.lean`):
  - `isHermitian_indefSymmMatrix` and `not_posSemidef_indefSymmMatrix`: `indefSymmMatrix` is Hermitian and indefinite.
  - `indefSymmMatrix_signed_lt_and_norm_gt` and `unique_nonzero_eigenvalue_deflate_indefSymmMatrix`: $-2 < 1$ in signed order, whereas $|-2| > |1|$ makes $-2$ the unique strictly dominant-modulus eigenvalue extracted first, leaving $1$ as the unique nonzero eigenvalue after deflation.
- **Amended statements**:
  - `norm_deflatedDiag_lt_dominant` (`HermitianDeflation.lean`) and `hermitian_deflation_stage_convergence` (`SpectralSynthesis.lean`): for any Hermitian matrix, $m$-step deflation extracts nonzero eigenvalues in strict decreasing modulus order $|\lambda_{\mathrm{idx}(0)}| > \dots > |\lambda_{\mathrm{idx}(m-1)}|$.
  - `norm_deflatedDiag_eigenvalues_lt_dominant_of_posSemidef` (`HermitianDeflation.lean`) and `posSemidef_deflation_stage_convergence` (`SpectralSynthesis.lean`): when $A$ is positive semidefinite, all eigenvalues are nonnegative and deflation extracts the top $m$ positive eigenvalues in strict signed decreasing order.
- **Minor typographical notes made explicit in formalization**: In Algorithm 1 line 4 (`sd_xxx21.tex`, line 63), $|A x_{kz}|$ is a typographical subscript for $|A x_k|$; in Section 2.1 (`sd_xxx21.tex`, line 132), $A - \lambda_1 v_1 v_1^T$ in prose refers to the Hermitian rank-one deflation $A - \lambda_1 v_1 v_1^\dagger$ of Equation `` (`outerSelf`); and in Algorithm 4 (`sd_xxx21.tex`, lines 117–123), $k$-mode extraction is indexed over $0 \le i < k$ (`Fin k`).

## Source & Attribution

- **Title**: *Simple exponential acceleration of the power iteration algorithm*
- **Author(s)**: Congzhou M Sha, Nikolay V Dokholyan
- **Copyright**: Copyright © 2021 Congzhou M Sha, Nikolay V Dokholyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10884 (`arXiv:2109.10884v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical equations, iterative algorithms, spectral convergence theorems, norm-independence claims, Hermitian multi-eigenpair rank-one deflation steps, and arithmetic operation-count bounds in `arXiv:2109.10884v1` (`sd_xxx21.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars.

- **Empirical wall-clock benchmarks (Section 3, Tables 1–2 and Figure 1)**: Hardware runtime measurements in Python 3.8 / NumPy 1.19 on an AMD Ryzen 9 3900X CPU are empirical experiments rather than mathematical theorems; the underlying mathematical complexity claims in Sections 3–4 ($O(\lg k)$ squaring steps, convergence within $j \le 20$ squarings corresponding to $2^{20} > 10^6$ standard iterations at $n = 100$, and the $O(n^3 \lg k)$ versus $O(n^2 k)$ scalar-multiplication tradeoff) are formalized directly in `SpectralSynthesis.lean`.
- **Scalar generality**: Although Algorithms 1–4 state inputs in $\mathbb{R}^{n \times n}$ while Section 1 and Section 3 (Table 2, Figure 1C–D) analyze both $\mathbb{R}^{n \times n}$ and $\mathbb{C}^{n \times n}$, the formalization develops the spectral, Rayleigh-quotient, deflation, and repeated-squaring theory uniformly over `RCLike 𝕜` (covering both $\mathbb{R}$ and $\mathbb{C}$), with sharp real vs. complex stopping-criterion theorems and concrete counterexamples documented in `## Formalization Notes`.

## Module Architecture & Section Correspondence

| Source section (`sd_xxx21.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1, Eqs. ``–`` & unlabelled spectral expansions (lines 36–51) | Similarity diagonalization $A^k = U \Lambda^k U^{-1}$, $A^k U = U \Lambda^k$, factored expansion of $A^k(Uy)$, geometric subdominant suppression $O(\rho^k)$ | `Papers/arxiv_2109_10884/PowerIteration.lean` |
| Section 1, Algorithm 1 (``, lines 53–68) & Algorithm 2 (``, lines 69–84) | Normalized power iteration, Hermitian Rayleigh quotient, unconditional eigenvalue & eigenpair-residual convergence, positive-dominant iterate stopping, repeated matrix squaring $A_j = A^{2^j}$ | `Papers/arxiv_2109_10884/PowerIteration.lean` |
| Section 2.1, Algorithm 4 (``, lines 105–132) & Eq. `` (line 130) | Rank-one Hotelling deflation $A - \lambda e e^\dagger$, eigenvector annihilation, preservation of the orthogonal eigenvector span, unitary spectral diagonalization at every stage, modulus vs. signed ordering | `Papers/arxiv_2109_10884/HermitianDeflation.lean` |
| Section 2.1, Algorithm 3 (``, lines 87–104) & Section 2.2 (line 134) | Normalized repeated-squaring power iteration, exact vector- and matrix-norm independence of Rayleigh quotients (across $\ell_\infty$, Frobenius, $L^\infty$ operator, and $\ell_2$ norms), double-exponential $O(\rho^{2^j})$ convergence, rank-one spectral projector limit, real vs. complex stopping behavior | `Papers/arxiv_2109_10884/ExponentialAcceleration.lean` |
| Section 2.1 (Algorithm 4 + Algorithms 1/3) & Sections 3–4 (lines 137–203) | End-to-end multi-eigenpair convergence across all Hermitian and positive-semidefinite deflation stages, logarithmic step bound, scalar-multiplication crossover $nj + 1 < 2^j$ ($n = 100$ at $j = 11, 20$), asymptotic ratio limit, non-diagonal $3 \times 3$ positive-definite joint non-vacuity witness | `Papers/arxiv_2109_10884/SpectralSynthesis.lean` |
| Umbrella export | Re-exports all four paper modules | `Papers/arxiv_2109_10884.lean` |

## Highlighted Formalized Results

1. **Unconditional Rayleigh Quotient & Eigenpair Convergence (`PowerIteration`, `ExponentialAcceleration`)**:
   - `tendsto_rayleighQuotient_powerIterVec` and `tendsto_expPowerIterRayleigh`: for any diagonalizable matrix $A = U \mathrm{diag}(d) U^{-1}$ over $\mathbb{R}$ or $\mathbb{C}$ with a nonzero strictly dominant-modulus eigenvalue $d_{i_0}$ and $(U^{-1} x_0)_{i_0} \neq 0$, the Rayleigh quotients of both standard power iteration and normalized repeated squaring converge unconditionally to $d_{i_0}$, with subdominant modes suppressed by $O(\rho^{2^j})$ (`norm_inv_pow_two_pow_smul_sub_le`).
   - `expPowerIterRayleigh_norm_indep` and `rayleighQuotient_normPowerIterVec_norm_indep`: the Rayleigh quotient estimates of Algorithm 3 and Algorithm 1 are completely independent of the chosen vector-space matrix norm or vector norm whenever $A^{2^j} x_0 \neq 0$ (respectively $A^k x_0 \neq 0$).
2. **Even-Power Sign Stabilization & Stopping Termination (`ExponentialAcceleration`)**:
   - `tendsto_normSquareMat_of_real_ne_zero` and `exists_normSquareMat_stop_of_real_ne_zero`: whenever the strictly dominant eigenvalue is any nonzero real scalar $\mu \in \mathbb{R} \setminus \{0\}$ (including $\mu < 0$, where standard power iteration alternates sign and fails $\|x_{k+1} - x_k\| \le \mathrm{tol}$), evenness of $2^j$ for $j \ge 1$ ensures $\mu^{2^j} > 0$, so $A_j$ converges to the normalized rank-one spectral projector and satisfies $\|A_{f+1} - A_f\| \le \mathrm{tol}$ for every $\mathrm{tol} > 0$.
3. **Unitary Multi-Eigenpair Deflation & Complexity Crossover (`HermitianDeflation`, `SpectralSynthesis`)**:
   - `iteratedDeflate_eq_mul_diagonal_deflatedDiag`, `hermitian_deflation_stage_convergence`, and `posSemidef_deflation_stage_convergence`: multi-step rank-one deflation preserves unitary diagonalizability and extracts the top $m$ nonzero eigenmodes in strict modulus order (and signed decreasing order when positive semidefinite).
   - `pow_two_pow_le_of_log_le`, `expPowerIterScalarMuls_lt_powerIterScalarMuls_iff`, and `tendsto_expPowerIterScalarMuls_div_powerIterScalarMuls`: $j \ge \log_2(\log \varepsilon / \log \rho)$ squaring steps achieve $\rho^{2^j} \le \varepsilon$, using strictly fewer scalar multiplications than $2^j$ matrix-vector steps iff $n j + 1 < 2^j$, with asymptotic work ratio $(n^3 j + n^2) / (n^2 2^j) \to 0$.
