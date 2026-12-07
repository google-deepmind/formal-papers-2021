# Iterative Process of Order 2 Without Inverting the Derivative (`arXiv:2105.05740`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Iterative process of order 2 without inverting the derivative* by Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan Sapir, and Amir Sapir (`arXiv:2105.05740`, `math.NA`, 2021).

## Source & Attribution

- **Title**: *Iterative process of order 2 without inverting the derivative*
- **Author(s)**: Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan Sapir, Amir Sapir
- **Copyright**: Copyright © 2021 Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan Sapir, Amir Sapir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05740 (`arXiv:2105.05740v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, proposition, lemma, and theorem across Sections 1–4 and the Appendix of `arXiv:2105.05740` is formalized and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero open-conjecture hypotheses:

- **Section 1 & Section 3.1 & Appendix (Banach-space iterative process and Theorem 1)**:
  - *Cubic root and scalar majorants* ([`CubicRoot.lean`](Papers/arxiv_2105_05740/CubicRoot.lean)): Existence, uniqueness, and localization $0.477 < a < 0.478$ of the real root $a$ of $a^3 + 2a^2 + 3a - 2 = 0$, positivity of $1 - a - a^2$, radius multiplier $\frac{2 - a - a^2}{2(1 - a - a^2)} > 1$, auxiliary parameters $S, N_1, M$, recurrences and monotonicity of the majorizing sequences $\alpha_k, \beta_k, A_k, c_k, \varepsilon_k, q_k, \gamma_k, N_k$, uniform partial-sum bound $\gamma_k \le \frac{2 - a - a^2}{2(1 - a - a^2)}$, and geometric tail estimate.
  - *Process and semilocal convergence* ([`KoganProcess.lean`](Papers/arxiv_2105_05740/KoganProcess.lean)): Kogan's derivative-free-inversion iteration $x_{n+1} = x_n - U_n P(x_n)$ with $U_n = [2I - U_{n-1} P'(x_n)] U_{n-1}$, algebraic defect squaring $I - P'(x_{n+1}) U_{n+1} = (I - P'(x_{n+1}) U_n)^2$, inductive bounds on $\Vert x_k - x_{k-1} \Vert$, $\Vert P(x_k) \Vert$, $\Vert I - P'(x_k) U_{k-1} \Vert$, $\Vert U_k \Vert$, and $\Vert x_k - x_0 \Vert$, Cauchy tail bound, and Theorem 1 (`koganTheorem1`, `koganTheorem1_self`) establishing root existence in $G$, convergence, and the doubly-exponential error estimate for all $n \ge 1$.
- **Section 2.2 (Newton–Kantorovich theorem)**:
  - Unconditional formalization ([`NewtonKantorovich.lean`](Papers/arxiv_2105_05740/NewtonKantorovich.lean)) of the Newton–Kantorovich existence, convergence, and quadratic error estimate in real Banach spaces (`newtonKantorovich`, `newtonKantorovich_self`, and non-degenerate witness `newtonKantorovich_witness`) on the canonical `TauCeti.newtonStep` and `TauCeti.newtonIter` operators (`PaperLib.Optimization.SecondOrder.NewtonKantorovich`) and `ContinuousLinearMap.inverse`, proving Banach's perturbation lemma (`banachPerturbation`) and the telescoping Kantorovich domain radius $N(h_0)\eta_0 = \frac{2\eta_0}{1 + \sqrt{1 - 2h_0}}$.
- **Section 2.3 & Section 3.2 (Nonlinear systems of equations, Theorem 2, and Theorem 3)**:
  - Finite-dimensional norm bounds and specialization to systems $f_i(x_1, \dots, x_n) = 0$ ([`NonlinearSystems.lean`](Papers/arxiv_2105_05740/NonlinearSystems.lean)) using canonical `Matrix.cofactor` (`PaperLib.LinearAlgebra.Matrix.CofactorMinor`): sup-norm ($\ell^\infty$ on `Fin n → ℝ`) cofactor inverse bounds (`opNorm_piAdjugateInv_le`, `opNorm_piAdjugateInv_le_max`) and second-derivative bound (`opNorm_piFderiv2_le`) yielding Theorem 2 (`koganTheorem2`), and Euclidean-norm ($\ell^2$ on `EuclideanSpace ℝ (Fin n)`) eigenvalue and Frobenius cofactor inverse and second-derivative bounds (`opNorm_toEuclideanCLM_le_sqrt_eigenvalue`, `opNorm_euclideanAdjugateInv_le`, `opNorm_euclideanFderiv2_le`) yielding Theorem 3 (`koganTheorem3`, `koganTheorem3_of_cofactor`).
- **Section 4 (Numerical example, iterate table, witnesses, and counterexamples)**:
  - Complete formal verification ([`NumericalExample.lean`](Papers/arxiv_2105_05740/NumericalExample.lean)) of the two-dimensional system $2x_1^3 - x_2^2 - 1 = 0$, $x_1 x_2^3 - x_2 - 4 = 0$ on $D = [0, 1.3] \times [0, 1.8]$: failure of Theorem 2 at $\vec{X}^{(0)} = (1.2, 1.7)^T$ (`example_theorem2_fails`), applicability of Theorem 3 at $\vec{X}^{(0)}$ (`example_theorem3_at_x0`), Table 1 row $i = 1$ iterate verification (`example_koganIter_one_approx`), containment of the tightened disk $G_1$ of radius $0.028$ around $\vec{X}^{(1)} = (1.23488, 1.660982)^T$ inside $D$ (`example_tightened_ball_subset_domain`), root localization $\vec{X}^* \in G_1 \subset D$ via Theorem 3 (`example_theorem3_at_x1`), non-degenerate 2D system witness for Theorem 2 (`koganTheorem2_witness`), and compiling counterexamples for the four statement discrepancies recorded in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
| :--- | :--- | :--- |
| Umbrella | [`Papers/arxiv_2105_05740.lean`](Papers/arxiv_2105_05740/) | Re-exports all modules below in `namespace Papers.arxiv_2105_05740` |
| Section 3.1 & Appendix (cubic root $a$, $S, N_1, M$, majorizing sequences) | [`CubicRoot.lean`](Papers/arxiv_2105_05740/CubicRoot.lean) | `koganCubic`, `existsUnique_koganRoot`, `koganRoot`, `koganRoot_spec`, `koganRoot_gt`, `koganRoot_lt`, `koganRadiusFactor`, `one_lt_koganRadiusFactor`, `koganS`, `koganN1`, `koganM`, `koganAlpha`, `koganBeta`, `koganA`, `koganC`, `koganEps`, `koganQ`, `koganGamma`, `koganN`, `koganGamma_le_radiusFactor`, `sum_koganEps_Icc_le` |
| Section 2.2 (Newton–Kantorovich theorem, Eq. (4)) | [`NewtonKantorovich.lean`](Papers/arxiv_2105_05740/NewtonKantorovich.lean) | `nkRadius`, `nkRadius_eq_of_pos`, `nkRadius_step`, `newtonKantorovichStep`, `newtonKantorovichIter`, `banachPerturbation`, `nkSeq`, `newtonKantorovich`, `newtonKantorovich_self`, `newtonKantorovich_witness` |
| Sections 1.1, 3.1 & Appendix (Eq. (2), Theorem 1, Eqs. (12)–(14), Eqs. (31)–(33)) | [`KoganProcess.lean`](Papers/arxiv_2105_05740/KoganProcess.lean) | `koganRegion`, `koganState`, `koganIter`, `koganInvApprox`, `id_sub_fderiv_comp_koganInvApprox`, `kogan_inductive_bounds`, `kogan_norm_add_sub_le`, `koganTheorem1`, `koganTheorem1_self` |
| Sections 2.3 & 3.2 (Eqs. (7)–(11), Theorem 2, Theorem 3) | [`NonlinearSystems.lean`](Papers/arxiv_2105_05740/NonlinearSystems.lean) | `matrixCofactor`, `matrixAdjugateInv`, `piJacobian`, `piSecondPartial`, `opNorm_piAdjugateInv_le`, `opNorm_piAdjugateInv_le_max`, `opNorm_piFderiv2_le`, `KoganConvergesOn`, `koganTheorem2`, `euclideanJacobian`, `euclideanSecondPartial`, `opNorm_euclideanAdjugateInv_le`, `opNorm_toEuclideanCLM_le_sqrt_eigenvalue`, `opNorm_euclideanFderiv2_le`, `koganTheorem3`, `koganTheorem3_of_cofactor` |
| Section 4 (Eqs. (21)–(22), Table 1, numerical example, witnesses & counterexamples) | [`NumericalExample.lean`](Papers/arxiv_2105_05740/NumericalExample.lean) | `exampleF1`, `exampleF2`, `examplePi`, `exampleEuc`, `exampleDomain`, `example_theorem2_fails`, `example_theorem3_at_x0`, `example_koganIter_one_approx`, `example_tightened_ball_subset_domain`, `example_theorem3_at_x1`, `koganTheorem2_witness`, `erratum_inTheorem_eq_false`, `erratum_eq200_transposed_cofactor`, `erratum_eq202_missing_det_square`, `erratum_theorem3_initial_point_norm` |

## Formalization Notes

- **Minor typographical slips in the manuscript**:
  - In Section 3.2, Eq. (20) (`IterativeProcessWithoutInverting_-_KoganSapir.tex`, line 374) writes $\vec{X}^{(k+1)} = \vec{X}^{(k+1)} - U_k P(\vec{X}^{(k)})$ for $\vec{X}^{(k+1)} = \vec{X}^{(k)} - U_k P(\vec{X}^{(k)})$, matching Eq. (2) (line 119).
  - In Section 4, Table 1 (line 521) prints $1.1956 \cdot 10^{-1}$ for $f_2(\vec{X}^{(0)}) = 0.1956$ (given accurately as $0.1956$ in line 459), and lines 474–484 use rounded decimal approximations ($\lambda = 0.0121$, $B = 0.11$ whereas the exact largest eigenvalue of $U_0 U_0^T$ is $\approx 0.0121132 \le 0.01212$ with $B = 0.1101$; $\eta = 0.476$ for $\sqrt{0.434^2 + 0.1956^2} \approx 0.4760413$; $K < 44.1235$ for $2\sqrt{2}\cdot 15.6 \approx 44.12346$; and $r_0 = 0.115$ for $\frac{2-a-a^2}{2(1-a-a^2)}\cdot 0.11\cdot 0.476 \approx 0.115355$); in `example_theorem3_at_x0`, exact rational upper bounds ($\lambda \le 0.01212$, $B = 0.1101$, $\eta = 0.4761$, and $L_0 = 16.8$ on $[0, 1.4] \times [0, 1.9] \supset G_0$) are verified formally, and `example_koganIter_one_approx` verifies the exact first Kogan iterate against Table 1 row $i = 1$.
  - Lines 103 and 492 cross-reference Theorem 1's label instead of Figure 1's label (both compile to 1), and the figure file `squarecircles_upd_upd.eps` (line 502) is absent from the arXiv source archive, though its geometric content ($G_0 \not\subset D$ and $G_1 \subset D$) is stated explicitly in lines 489–498 and formalized in `example_tightened_ball_subset_domain`.
- **Statement discrepancies**: Four mathematical statement discrepancies identified while formalizing the manuscript (in Theorem 1, Eqs. (7) and (9), and Theorem 3) are documented below together with compiling Lean 4 counterexamples and repaired statements.

### 1. Section 3.1, Theorem 1 (Eq. (14)): Equality Sign and Missing $n \ge 1$ Restriction

- **Compiled source location**: `arXiv:2105.05740` (`IterativeProcessWithoutInverting_-_KoganSapir.tex`, Section 3.1, Theorem 1, Eq. (14), lines 301–304).
- **Source statement**: Under conditions $1^\circ$–$3^\circ$ of Theorem 1, Eq. (14) prints:
  $$\Vert x_n - x^* \Vert = \frac{h(1+h)}{2} \frac{S^{n-1}}{1 - S} (N_1 h)^{2^n - 2} B\eta.$$
- **Discrepancy**:
  1. The relation is an upper bound $\le$, not an exact equality $=$.
  2. For $n = 0$, the exponents $n - 1 = -1$ and $2^n - 2 = -1$ are negative (and at $h = 0$, $0^{-1}$ is undefined). The Appendix proof (Eqs. (31)–(33), lines 899–923) derives the upper bound for $n \ge 1$.
  - **Counterexample**: For the affine map $P(x) = x - 1$ on $\mathbb{R}$ with $x_0 = 0$, $U_0 = I$, $B = 1$, $\eta = 1$, $K = a$, and $h = a$, all hypotheses of Theorem 1 hold, yet $x_1 = 1 = x^*$ gives $\Vert x_1 - x^* \Vert = 0$, whereas the right-hand side of Eq. (14) at $n = 1$ is $\frac{a(1+a)}{2(1 - S(a))} > 0$. Formalized as `Papers.arxiv_2105_05740.erratum_inTheorem_eq_false` in [`NumericalExample.lean`](Papers/arxiv_2105_05740/NumericalExample.lean).
- **Repaired statement**: `Papers.arxiv_2105_05740.koganTheorem1` in [`KoganProcess.lean`](Papers/arxiv_2105_05740/KoganProcess.lean) states the upper bound $\Vert x_n - x^* \Vert \le \frac{h(1+h)}{2} \frac{S^{n-1}}{1 - S} (N_1 h)^{2^n - 2} B\eta$ for all $n \ge 1$.

### 2. Section 2.3, Eq. (7): Transposed Cofactor Indices in $\Vert \Gamma_0 \Vert_\infty$

- **Compiled source location**: `arXiv:2105.05740` (`IterativeProcessWithoutInverting_-_KoganSapir.tex`, Section 2.3, Eq. (7), lines 226–228).
- **Source statement**: For the $\ell^\infty$ norm $\Vert \vec{X} \Vert = \max_i \lvert x_i \rvert$ and $A_{ij}$ the $(i, j)$-cofactor of $J = \left(\frac{\partial f_i}{\partial x_j}\right)\big|_{\vec{X} = \vec{X}^{(0)}}$ with $\Delta = \det J$, Eq. (7) prints:
  $$\Vert \Gamma_0 \Vert = \Vert (P'(\vec{X}^0))^{-1} \Vert \le \max_i \frac{1}{\lvert \Delta \rvert} \sum_{j=1}^n \lvert A_{ij} \rvert.$$
- **Discrepancy**: Since $J^{-1} = \Delta^{-1} \operatorname{adj}(J)$ has entries $(J^{-1})_{ki} = A_{ik} / \Delta$, the $\ell^\infty$ operator norm of $J^{-1}$ is the maximum absolute row sum of $J^{-1}$, namely $\max_k \frac{1}{\lvert \Delta \rvert} \sum_{i=1}^n \lvert A_{ik} \rvert$ (summing over the first index of $A_{ik}$), not the maximum over $i$ of $\sum_{j=1}^n \lvert A_{ij} \rvert$. Note that Theorem 2 (`2°`, line 399) uses the double sum $\frac{1}{\lvert \Delta \rvert} \sum_{i, k = 1}^n \lvert A_{i, k} \rvert$, which dominates both row and column sums.
  - **Counterexample**: For $M = \begin{pmatrix} 1 & 3 \\ 2 & 4 \end{pmatrix}$ ($\Delta = -2 \ne 0$), $M^{-1} = \begin{pmatrix} -2 & 3/2 \\ 1 & -1/2 \end{pmatrix}$ has $\Vert M^{-1} \Vert_\infty = 7/2$, whereas $\max_i \frac{1}{\lvert \Delta \rvert} \sum_j \lvert A_{ij} \rvert = \max\left\{\frac{4 + 2}{2}, \frac{3 + 1}{2}\right\} = 3 < 7/2$. Formalized as `Papers.arxiv_2105_05740.erratum_eq200_transposed_cofactor` in [`NumericalExample.lean`](Papers/arxiv_2105_05740/NumericalExample.lean).
- **Repaired statement**: `Papers.arxiv_2105_05740.opNorm_piAdjugateInv_le_max`, `opNorm_piAdjugateInv_le`, and `koganTheorem2` in [`NonlinearSystems.lean`](Papers/arxiv_2105_05740/NonlinearSystems.lean) bound $\Vert J^{-1} \Vert_\infty$ via the sharp row-wise cofactor maximum $\max_k \frac{1}{\lvert \Delta \rvert} \sum_i \lvert A_{ik} \rvert$ and the double cofactor sum $\frac{1}{\lvert \Delta \rvert} \sum_{i, k} \lvert A_{ik} \rvert \le B$ (and `opNorm_piMulVecCLM_le` provides the row-sum bound for $J^{-1}$ directly).

### 3. Section 2.3, Eq. (9) and Theorem 3 Footnote 2: Missing Square on $\lvert \Delta \rvert$

- **Compiled source location**: `arXiv:2105.05740` (`IterativeProcessWithoutInverting_-_KoganSapir.tex`, Section 2.3, Eq. (9), lines 241–243, and Section 3.2, Theorem 3 Footnote 2, line 415).
- **Source statement**: For the Euclidean norm $\Vert \vec{X} \Vert = \sqrt{\sum_{i=1}^n x_i^2}$, Eq. (9) and the footnote to Theorem 3 (`2°`) print:
  $$\Vert \Gamma_0 \Vert \le \left( \frac{1}{\lvert \Delta \rvert} \sum_{i, k = 1}^n A_{ik}^2 \right)^{1/2}.$$
- **Discrepancy**: Because $(J^{-1})_{ki} = A_{ik} / \Delta$, the Frobenius norm of $J^{-1}$ is $\sqrt{\sum_{k, i} (A_{ik}/\Delta)^2} = \frac{1}{\lvert \Delta \rvert} \sqrt{\sum_{i, k = 1}^n A_{ik}^2}$, so the denominator inside the square root must be $\lvert \Delta \rvert^2$ rather than $\lvert \Delta \rvert$.
  - **Counterexample**: For $M = \frac{1}{2} I_2$, $\Delta = 1/4$ and $A_{11} = A_{22} = 1/2$, $A_{12} = A_{21} = 0$, so $\Vert M^{-1} \Vert_2 = \Vert 2 I_2 \Vert_2 = 2$, whereas $\sqrt{\frac{1}{\lvert \Delta \rvert} \sum_{i,k} A_{ik}^2} = \sqrt{4 \cdot (1/4 + 1/4)} = \sqrt{2} < 2$. Formalized as `Papers.arxiv_2105_05740.erratum_eq202_missing_det_square` in [`NumericalExample.lean`](Papers/arxiv_2105_05740/NumericalExample.lean).
- **Repaired statement**: `Papers.arxiv_2105_05740.opNorm_euclideanAdjugateInv_le` and `koganTheorem3_of_cofactor` in [`NonlinearSystems.lean`](Papers/arxiv_2105_05740/NonlinearSystems.lean) state the bound with $\frac{1}{\lvert \Delta \rvert} \sqrt{\sum_{i, k} A_{ik}^2} \le B$.

### 4. Section 3.2, Theorem 3 (`1°`): Initial Point Norm vs. Initial Residual Norm

- **Compiled source location**: `arXiv:2105.05740` (`IterativeProcessWithoutInverting_-_KoganSapir.tex`, Section 3.2, Theorem 3, Condition `1°`, line 414).
- **Source statement**: Condition `1°` of Theorem 3 prints:
  $$\sqrt{\sum_{i=1}^n x_i^2} \le \eta.$$
- **Discrepancy**: By specialization of Theorem 1 (`1°`: $\Vert P(x_0) \Vert \le \eta$) to the Euclidean norm on $\mathbb{R}^n$, condition `1°` must bound the Euclidean norm of the initial residual $P(\vec{X}^{(0)})$, namely $\sqrt{\sum_{i=1}^n f_i(\vec{X}^{(0)})^2} \le \eta$, rather than the norm of the initial point $\vec{X}^{(0)}$.
  - **Counterexample**: For $P(x_1, x_2) = (x_1 - 10, x_2)$ at $\vec{X}^{(0)} = (0, 0)^T$ with $B = 1$, $\eta = 1$, $L = 1/10$, and $K = 2\sqrt{2}/10$, we have $\sqrt{\sum_i (X^{(0)}_i)^2} = 0 \le 1$, $\lambda = 1$, $h = 2\sqrt{2}/10 \le a$, and $\Vert P''(x) \Vert_2 = 0 \le K$, so all printed conditions `1°`–`4°` hold, yet the unique root $\vec{X}^* = (10, 0)^T$ lies outside the ball $G$ of radius $\frac{2 - a - a^2}{2(1 - a - a^2)} B \eta \approx 2.20311 < 2.22$. Formalized as `Papers.arxiv_2105_05740.erratum_theorem3_initial_point_norm` in [`NumericalExample.lean`](Papers/arxiv_2105_05740/NumericalExample.lean).
- **Repaired statement**: `Papers.arxiv_2105_05740.koganTheorem3` and `koganTheorem3_of_cofactor` in [`NonlinearSystems.lean`](Papers/arxiv_2105_05740/NonlinearSystems.lean) require $\sqrt{\sum_{i=1}^n (P(\vec{X}^{(0)})_i)^2} \le \eta$.
