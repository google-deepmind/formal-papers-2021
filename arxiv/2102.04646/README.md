# Stability Implies Robust Convergence of a Class of Preconditioned Parallel-in-Time Iterative Algorithms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shu-Lin Wu, Tao Zhou, and Zhi Zhou**, *Stability Implies Robust Convergence of a Class of Preconditioned Parallel-in-time Iterative Algorithms* (`arXiv:2102.04646v2`, `2021-02-08`).

## Formalization Notes

All compiled-source discrepancies identified during formalization — together with exact `manuscript.tex` locations in `arXiv:2102.04646v2`, constructive Lean counterexamples on canonical carriers, and sharp amended theorems — are documented in `## Formalization Notes`.

# Source Statement Discrepancies (`arXiv:2102.04646v2`)

Factual formalization notes for **Shu-Lin Wu, Tao Zhou, and Zhi Zhou**, *Stability Implies Robust Convergence of a Class of Preconditioned Parallel-in-time Iterative Algorithms*, `arXiv:2102.04646v2` (`2021-02-08`, compiled `manuscript.tex`). Each item cites the compiled `.tex` location, explains the mathematical discrepancy, points to a compiling Lean counterexample satisfying the paper's standing assumptions, and points to the amended theorem.

---

### 1. Acoustic-Wave Spectrum Inclusion $\sigma(A) \subseteq \mathrm{i}\mathbb{R}$ vs. $\mathrm{i}\mathbb{R}^+$

- **Compiled source location (`arXiv:2102.04646v2`)**: `manuscript.tex`, Section 1, second bullet, lines 118–123 (``).
- **Note**: After reducing $u_{tt} - \Delta u = f$ to the first-order block system with $A = \begin{bmatrix} 0 & -I_x \\ -\Delta_h & 0 \end{bmatrix}$, line 123 states $\sigma(A) \subseteq \mathrm{i}\mathbb{R}^+$. Because $\lambda \in \sigma(A) \iff -\lambda^2 \in \sigma(-\Delta_h)$, every positive eigenvalue $\mu > 0$ of $-\Delta_h$ contributes the conjugate pair $\pm \mathrm{i}\sqrt{\mu} \in \sigma(A)$, so $-\mathrm{i}\sqrt{\mu}$ has negative imaginary part. The spectrum is purely imaginary ($\sigma(A) \subseteq \mathrm{i}\mathbb{R}$), which still satisfies the standing right-half-plane condition $\sigma(A) \subseteq \mathbb{C}^+ = \{z : \mathrm{Re}(z) \ge 0\}$.
- **Lean counterexample**: `Papers.arxiv_2102_04646.acousticWaveBlock_neg_imag_eigenvalue_witness` in `Papers/arxiv_2102_04646/AdvectionDiffusion.lean` (`L = 1` on `Fin 1`, showing `-Complex.I ∈ spectrum ℂ (acousticWaveMatrix 1)` with `(-Complex.I).im = -1`).
- **Formalized statement**: `Papers.arxiv_2102_04646.acousticWaveMatrix_isRightHalfPlaneSpectrum` and `Papers.arxiv_2102_04646.acousticWaveMatrix_diagonalization` in `Papers/arxiv_2102_04646/AdvectionDiffusion.lean` (`∀ λ ∈ spectrum ℂ A, λ.re = 0` and `IsRightHalfPlaneSpectrum A`).

---

### 2. Eigenvector Coordinate Transform $I_t \otimes P^{-1}$ vs. $I_t \otimes P$ and Parameter Range $0 \le \alpha < 1$ in Theorem 2.1

- **Compiled source location (`arXiv:2102.04646v2`)**: `manuscript.tex`, Section 1 (``, lines 213–217) and Section 2, Assumption 1 & Theorem 2.1 (``, ``, ``, lines 268–299).
- **Note**:
  1. Assumption 1 writes $A = P D_A P^{-1}$, so $\mathcal{R}(\Delta t A) = P \mathcal{R}(\Delta t D_A) P^{-1}$. Decoupling the error equation $\mathcal{P}_\alpha\,\mathrm{err}^{k+1} = (\mathcal{P}_\alpha - \mathcal{K})\,\mathrm{err}^k$ into scalar eigenvalue modes requires multiplying on the left by $I_t \otimes P^{-1}$ (since $(I_t \otimes P^{-1})(C(\alpha) \otimes P \mathcal{R}(\Delta t D_A) P^{-1})(I_t \otimes P) = C(\alpha) \otimes \mathcal{R}(\Delta t D_A)$). Writing $\zeta^k = (I_t \otimes P)\,\mathrm{err}^k$ conjugates instead by $P^2$ whenever $P$ is non-involutory ($P \ne P^{-1}$), coupling distinct modes and allowing $\|(I_t \otimes P)\,\mathrm{err}^{k+1}\|_\infty / \|(I_t \otimes P)\,\mathrm{err}^k\|_\infty$ to exceed $\alpha / (1 - \alpha)$ even for $k \ge 1$ and $\alpha \in (0, 1/2)$. (In the periodic advection–diffusion numerical test of Section 2, $A$ is circulant and $P$ may be chosen unitary, where $\|I_t \otimes P\| = \|I_t \otimes P^{-1}\|$; for general non-normal $A = P D_A P^{-1}$ the inverse $P^{-1}$ is essential.)
  2. Display `` does not state $0 \le \alpha < 1$ explicitly (while line 286 specializes to $\alpha \in (0, 1/2)$ for linear convergence); for $\alpha > 1$, $\alpha / (1 - \alpha) < 0$ whereas norms are non-negative.
  3. In addition, display `` restricts to $k \ge 1$; in the global $\ell^\infty$ norm over all space-time indices, the bound $\|(I_t \otimes P^{-1})\,\mathrm{err}^{k+1}\|_\infty \le \frac{\alpha}{1 - \alpha}\|(I_t \otimes P^{-1})\,\mathrm{err}^k\|_\infty$ in fact holds for every $k \ge 0$ (`k = 0` included), while $k \ge 1$ is needed only for the componentwise estimate $|\xi^{k+1}_n| \le \frac{\alpha}{1 - \alpha}|\xi^k_n|$.
- **Lean counterexamples**:
  - `Papers.arxiv_2102_04646.erratum_thm_single_P_vs_Pinv` in `Papers/arxiv_2102_04646/OneStep.lean` ($A$-stable Backward Euler, $m = 2$, $N_t = 2$, $\Delta t = 1$, $D_A = \mathrm{diag}(0, 1/9)$, $P = \begin{bmatrix} 1 & 10 \\ 0 & 1 \end{bmatrix}$, $\alpha = 1/4 \in (0, 1/2)$, where $\|(I_t \otimes P)\,\mathrm{err}^1\|_\infty = 90$ and $\|(I_t \otimes P)\,\mathrm{err}^2\|_\infty = 50610/319 > 30 = \frac{\alpha}{1 - \alpha}\|(I_t \otimes P)\,\mathrm{err}^1\|_\infty$).
  - `Papers.arxiv_2102_04646.erratum_thm_single_unbounded_alpha` in `Papers/arxiv_2102_04646/OneStep.lean` (Backward Euler at $A = 0$, $\alpha = 2$, where $\mathcal{P}_\alpha$ is invertible and $|\mathcal{R}(0)| = 1$, yet $\alpha / (1 - \alpha) = -2 < 0$).
- **Amended statements**: `Papers.arxiv_2102_04646.oneStep_precondIter_err_bound`, `Papers.arxiv_2102_04646.oneStep_rk_precondIter_err_bound`, and `Papers.arxiv_2102_04646.oneStep_rk_precondIter_err_bound_of_isAStable` in `Papers/arxiv_2102_04646/OneStep.lean`.

---

### 3. Sign in the Intermediate Head-Tail Right-Hand-Side Displays (Sections 2 & 3)

- **Compiled source location (`arXiv:2102.04646v2`)**: `manuscript.tex`, Section 2, unnumbered display at lines 324–332, and Section 3, unnumbered display at lines 603–615.
- **Note**:
  - In Section 2, $P_\alpha(z)\xi^{k+1} = (P_\alpha(z) - K(z))\xi^k$ with $P_\alpha(z) = I_t + \mathcal{R}(z) C(\alpha)$ and $K(z) = I_t + \mathcal{R}(z) C_t$ rearranges to $(I_t + \mathcal{R}(z) C_t)\xi^{k+1} = \alpha\,[\mathcal{R}(z)(\xi^k_{N_t} - \xi^{k+1}_{N_t}), 0, \dots, 0]^\top$. Lines 326–330 write $\xi^{k+1}_{N_t} - \xi^k_{N_t}$ (opposite sign), whereas the next coupled boundary condition `` ($\xi^{k+1}_0 = \alpha(\xi^{k+1}_{N_t} - \xi^k_{N_t})$ together with $\xi^{k+1}_1 + \mathcal{R}(z)\xi^{k+1}_0 = 0$) uses the consistent sign $-\alpha\mathcal{R}(z)(\xi^{k+1}_{N_t} - \xi^k_{N_t})$.
  - Analogously in Section 3, line 615 writes $P_\alpha(z) - K(z) = C_1 + z C_2$ (actually $C_1 + z C_2 = K(z)$, while $P_\alpha(z) - K(z)$ contains only the $\alpha$-weighted upper-right wrap-around entries) and lines 605–612 write $\xi^{k+1}_{N_t - j + \ell} - \xi^k_{N_t - j + \ell}$ with $+ \alpha$ instead of $-\alpha$, whereas the coupled difference system `` immediately below restores the consistent sign.
- **Lean counterexamples**: `Papers.arxiv_2102_04646.erratum_oneStep_sign_display` in `Papers/arxiv_2102_04646/OneStep.lean` and `Papers.arxiv_2102_04646.erratum_multistep_sign_display` in `Papers/arxiv_2102_04646/MultistepErrata.lean`.
- **Amended statements**: `Papers.arxiv_2102_04646.oneStep_headTail_iff` in `Papers/arxiv_2102_04646/OneStep.lean` and `Papers.arxiv_2102_04646.multistep_headTail_iff` in `Papers/arxiv_2102_04646/Multistep.lean`.

---

### 4. Omitted $\Delta t$ Factor in the Multistep Preconditioner Display ``

- **Compiled source location (`arXiv:2102.04646v2`)**: `manuscript.tex`, Section 3, ``, lines 537–539.
- **Note**: While the all-at-once matrix `` is $\mathcal{K} = B_1 \otimes I_x + \Delta t B_2 \otimes A$ and the proof of Theorem 3.1 defines the scalar preconditioner block as $P_\alpha(z) = C_1(\alpha) + z C_2(\alpha)$ with $z = \Delta t \lambda$ (line 587), display `` writes $\mathcal{P}_\alpha = C_1(\alpha) \otimes I_x + C_2(\alpha) \otimes A$, omitting $\Delta t$ before $C_2(\alpha) \otimes A$. Without $\Delta t$, $\mathcal{P}_0 \ne \mathcal{K}$ whenever $\Delta t \ne 1$ and $B_2 \otimes A \ne 0$, so the error does not contract at rate $O(\alpha)$ as $\alpha \to 0^+$.
- **Lean counterexample**: `Papers.arxiv_2102_04646.erratum_multistepPrecond_missing_dt` in `Papers/arxiv_2102_04646/MultistepErrata.lean` (BDF1 with $\Delta t = 2$, $A = 1$, $M = 2$, showing $\mathcal{P}_{\mathrm{literal}, 0} \ne \mathcal{K}$ and giving a counterexample to the $\frac{c\alpha}{1 - c\alpha}$ contraction bound for every $c \ge 1$ at $\alpha = 1/(4c)$).
- **Amended definition**: `Papers.arxiv_2102_04646.multistepPrecond` in `Papers/arxiv_2102_04646/Defs.lean` ($\mathcal{P}_\alpha = C_1(\alpha) \otimes I_x + \Delta t\,C_2(\alpha) \otimes A$).

---

### 5. Hypotheses and Coordinate Norm in Theorem 3.1 (``)

- **Compiled source location (`arXiv:2102.04646v2`)**: `manuscript.tex`, Section 1 (``, lines 225–228) and Section 3, Assumption 2, Theorem 3.1, and Remark 3.1 (``, ``, ``, lines 490–501, 562–572, 657–661).
- **Note**: Theorem 3.1 involves three distinct statement issues:
  1. **Eigenvector coordinate transform $I_t \otimes P^{-1}$ vs. $I_t \otimes P$**: As in Theorem 2.1, $A = P D_A P^{-1}$ requires $(I_t \otimes P^{-1})\,\mathrm{err}^k$ rather than $(I_t \otimes P)\,\mathrm{err}^k$. Even on $A$-stable BDF1 with $\Delta t = 1$ and $k \ge 1$, for every $c \ge 1$ there is an upper-triangular $4 \times 4$ eigenvector matrix $P$ for $A = P\,\mathrm{diag}(0, 1, 2, 3)\,P^{-1}$ and $\alpha = 1/(4(c+1)) \in (0, 1/(2c))$ where $\|(I_t \otimes P)\,\mathrm{err}^1\|_\infty = 6\alpha$ (canceling the off-diagonal amplification at step 1) while $\|(I_t \otimes P)\,\mathrm{err}^2\|_\infty > \frac{c\alpha}{1 - c\alpha}\|(I_t \otimes P)\,\mathrm{err}^1\|_\infty$.
  2. **Nonzero leading coefficient $a_0 + \Delta t \lambda b_0 \ne 0$**: Assumption 2 normalizes $a_0 = 1$ and imposes the Dahlquist root condition on $p(s; z) = \sum_{j=0}^r (a_j + z b_j)s^{r-j}$ for $z = \Delta t \lambda$, without requiring the leading coefficient $a_0 + z b_0$ of $p(\cdot; z)$ to be nonzero. When $a_0 + \Delta t \lambda b_0 = 0$, $\deg p(\cdot; z) < r$: $p(s; z)$ can still satisfy the root condition trivially and $P_\alpha(z)$ can be invertible for every $\alpha \ne 0$, yet the diagonal of $K(z) = C_1 + z C_2$ vanishes and the preconditioned error remains stationary ($\mathrm{err}^k = u_0$ for all $k \ge 0$). For instance, the normalized, consistent, zero-stable 2-step method $a = (1, -1, 0)$, $b = (-1, 2, 0)$ with $A = 1 \in \mathbb{C}^{1 \times 1}$ ($\sigma(A) = \{1\} \subset \mathbb{C}^+$) and $\Delta t = 1$ has $p(s; 1) = s$ (single simple root $0$), invertible $\mathcal{P}_\alpha$ for all $\alpha \ne 0$, and $\mathrm{err}^k = (0, 0, 1)^\top$ for every $k \ge 0$.
  3. **Dependence of $c$ on $\Delta t$ under pointwise Assumption 2**: Theorem 3.1 and Remark 3.1 state that under Assumption 2 there is a single constant $c \ge 1$ independent of both $N_t$ and $\Delta t$ (citing Gautschi's Theorem 6.3.2, which gives a constant independent of $n$ and $N_t$ for a *fixed* polynomial $p(s; 0)$). When $z = \Delta t \lambda$ varies with $\Delta t$, distinct simple unimodular roots of $p(s; \Delta t \lambda)$ can coalesce as $\Delta t$ approaches the stability boundary, causing the minimal recurrence bound $c(\Delta t)$ to blow up. Concretely, for the normalized, second-order consistent, zero-stable 2-step Leapfrog scheme $a = (1, 0, -1)$, $b = (0, 2, 0)$ applied to the skew-Hermitian acoustic-wave matrix $A = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ ($\sigma(A) = \{\pm \mathrm{i}\} \subset \mathbb{C}^+$), every $\Delta t \in (0, 1)$ satisfies $a_0 + \Delta t \lambda b_0 = 1 \ne 0$ and the strict simple-root condition on the unit circle ($s_\pm = -\mathrm{i}\Delta t \pm \sqrt{1 - \Delta t^2}$), yet as $\Delta t = \cos(\pi/(2N)) \to 1^-$ the contraction constant grows as $\Omega(N)$, giving a counterexample to any $\Delta t$-uniform $c \ge 1$. For a fixed $\Delta t$ (so $z$ ranges over the finite spectrum $\Delta t \sigma(A)$), $c \ge 1$ is uniform in the number of steps $M$, time index $n$, iteration $k$, and parameter $\alpha \in [0, 1/c)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2102_04646.erratum_thm_multi_P_vs_Pinv` in `Papers/arxiv_2102_04646/MultistepErrata.lean`
  - `Papers.arxiv_2102_04646.erratum_thm_multi_missing_lead_cond` in `Papers/arxiv_2102_04646/MultistepErrata.lean`
  - `Papers.arxiv_2102_04646.erratum_thm_multi_dt_nonuniform` in `Papers/arxiv_2102_04646/MultistepErrata.lean`
- **Amended statements**: `Papers.arxiv_2102_04646.multistep_scalar_headTail_bound`, `Papers.arxiv_2102_04646.multistep_precondIter_err_bound`, and `Papers.arxiv_2102_04646.multistep_precondIter_err_bound_of_isMultistepAStable` in `Papers/arxiv_2102_04646/Multistep.lean`.

---

### 6. Caption Typo in Figure 2.1 ("second SDIRK method" vs. First Tableau)

- **Compiled source location (`arXiv:2102.04646v2`)**: `manuscript.tex`, Section 2, line 449 and Figure 2.1 caption (``, line 455).
- **Note**: Display `` lists the conditionally stable 2nd-order tableau ($\gamma = 0.2$) first (on the left) and the unconditionally stable 3rd-order tableau ($\gamma = \frac{3 + \sqrt{3}}{6}$) second (on the right), whereas lines 449 and 455 refer to "the SDIRK method with $\gamma = 0.2$, i.e., the second method in (2.11)". This is purely a prose ordering slip; all mathematical properties of both tableaus match their parameter values $\gamma = 1/5$ (`sdirk2CondTableau`) and $\gamma = (3 + \sqrt{3})/6$ (`sdirk3UncondTableau`) in `Papers/arxiv_2102_04646/AdvectionDiffusion.lean`.

## Source & Attribution

- **Title**: *Stability Implies Robust Convergence of a Class of Preconditioned Parallel-in-time Iterative Algorithms*
- **Authors / Creators**: Shu-Lin Wu (Northeast Normal University), Tao Zhou (AMSS, Chinese Academy of Sciences), and Zhi Zhou (The Hong Kong Polytechnic University)
- **Source**: [https://arxiv.org/abs/2102.04646](https://arxiv.org/abs/2102.04646) (`arXiv:2102.04646v2`, dated `2021-02-08`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under **CC0 1.0 Universal (CC0 1.0) Public Domain Dedication** (no separate copyright notice is supplied in the compiled `.tex` manuscript).
- **Source License**: [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) — full legal code at [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Consistent with Section 4(c) of CC0 1.0 Universal, the source work is provided "as-is", without warranties or conditions of any kind, express or implied.
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv_2102_04646/`, `Papers/arxiv_2102_04646.lean`, and `README.md` are an AI-generated formalization adapted from `arXiv:2102.04646v2`, including explicit formal hypotheses, Schur–Cohn / Bernstein algebraic stability certificates for the finite-difference test problems, and documented statement repairs where noted in `## Formalization Notes`.
- **Non-Endorsement Notice**: Neither the original authors nor their institutions endorse this Lean 4 adaptation or its documentation.

## Mathematical Scope

Every declaration in `Papers.arxiv_2102_04646` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero open-conjecture hypotheses, and zero external axiomatized pillars:

1. **All-at-once space-time operators and block $\alpha$-circulant preconditioning (Sections 1 & 4)**:
   - Linear ODE semi-discretizations $y' + A y = g$ with right-half-plane spectrum $\sigma(A) \subseteq \mathbb{C}^+$ (`IsRightHalfPlaneSpectrum`), exact eigenvalue characterization for diagonalizable matrices $A = P D_A P^{-1}$, polynomial/rational functional calculus, and the general $s$-stage Runge–Kutta Kronecker stability operator $\mathcal{R}(\Delta t A) = I_m - (b^\top \otimes \Delta t A)(I_s \otimes I_m + \Theta \otimes \Delta t A)^{-1}(\mathbf{1} \otimes I_m)$ (`rkStabilityMatrix`).
   - Motivating spatial operators from Section 1: Hermitian positive semidefinite diffusion matrices (`diffusion_isRightHalfPlaneSpectrum`), Schrödinger matrices $\mathrm{i} L$ (`schrodinger_isRightHalfPlaneSpectrum`), and $2 \times 2$ block acoustic-wave reductions (`acousticWaveBlock`, `acousticWaveMatrix`, `acousticWaveMatrix_isRightHalfPlaneSpectrum`, `acousticWaveMatrix_diagonalization`).
   - Exact Euclidean condition number $\kappa_2(V^{-1} \otimes I_m) = \alpha^{1/N_t - 1}$ of the block-Fourier diagonalization factor (`blockFourierMatrixInv_kronecker_l2CondNumber`) and divergence to $+\infty$ as $\alpha \to 0^+$ (`tendsto_l2CondNumber_blockFourierMatrixInv_nhdsGT_zero`), capturing the conditioning mechanism underlying equation `(1.13)`. Floating-point machine-precision roundoff asymptotics $O(\epsilon \alpha^{-2})$ and empirical convergence plots (`Figures 2.1–3.3`) are outside exact real/complex arithmetic.
   - Section 4 parallel implementation identities: block-Fourier factorization $\mathcal{P}_\alpha = (V \otimes I_x)\,\mathrm{diag}(I_x + \lambda_n \mathcal{R}(\Delta t A))\,(V^{-1} \otimes I_x)$ (`oneStepPrecond_blockFourier_diagonalization`), equivalence of $\mathcal{P}_\alpha \Delta u^k = r^k$ with the three decoupled parallel steps `(4.1)` (`oneStepPrecond_solve_iff_blockFourier`), reduction of Step-(b) for any 2-stage Runge–Kutta method to the quadratic pencil $(a_0 I_x + a_1 \Delta t A + a_2 (\Delta t A)^2) q = D(\Delta t A) p$ (`twoStageRK_stepB_eq_quadratic`), equivalence with the doubled linear system `(4.3)` via `twoStageElimMatrix` (`twoStageRKElimination_iff`), and diagonalized complex-shift decoupling `(4.4)` (`twoStageRKElimination_diagonalized`).

2. **One-step preconditioned convergence and SDIRK advection–diffusion tests (Section 2)**:
   - Invertibility of $\mathcal{P}_\alpha = I_t \otimes I_x + C(\alpha) \otimes \mathcal{R}(\Delta t A)$ whenever $0 \le \alpha < 1$ and $\max_{\lambda \in \sigma(A)} |\mathcal{R}(\Delta t \lambda)| \le 1$ (`isUnit_oneStepPrecond_of_norm_le_one`).
   - Equivalence of the modewise error equation with the head-tail coupled recurrence (`oneStep_headTail_iff`), monotonicity $|\xi^{k+1}_{n+1}| \le |\xi^{k+1}_n|$, global error contraction
     $$\|(I_t \otimes P^{-1})\,\mathrm{err}^{k+1}\|_\infty \le \frac{\alpha}{1 - \alpha}\|(I_t \otimes P^{-1})\,\mathrm{err}^k\|_\infty \quad (k \ge 0),$$
     componentwise contraction for $k \ge 1$, and linear convergence $\mathrm{err}^k \to 0$ for $0 \le \alpha < 1/2$ (`oneStep_precondIter_err_bound`, `oneStep_rk_precondIter_err_bound`, `oneStep_rk_precondIter_err_bound_of_isAStable`).
   - Periodic 1D centered-difference advection–diffusion matrix (`advectionDiffusionMatrix`), unitary DFT diagonalization (`advectionDiffusionMatrix_diagonalization`), two-stage SDIRK family `(2.9)`–`(2.10)` with order-2 consistency (`sdirk2Tableau_isOrderTwo`), stability function (`sdirk2Tableau_stabilityFunction`), and sharp $A$-stability characterization $\gamma \ge 1/4$ (`sdirk2Tableau_isAStable_iff`), together with rigorous verification of the two benchmark tableaus `(2.11)` ($\gamma = 1/5$ and $\gamma = (3 + \sqrt{3})/6$) at $N_x = 100$, $\Delta t = 0.02$, and $\nu \in \{10^{-3}, 2 \times 10^{-4}\}$.

3. **Linear multistep preconditioned convergence and four-step advection–diffusion tests (Section 3)**:
   - Complex Hermitian Sylvester criterion (`isHermitian_posDef_iff_leadingPrincipalMinor_re_pos`) and Hermitian Schur–Cohn Bezoutian root-location theorem (`satisfiesDahlquistRootCondition_of_posDef_schurCohnMatrix`).
   - Invertibility of the multistep preconditioner $\mathcal{P}_\alpha = C_1(\alpha) \otimes I_x + \Delta t\,C_2(\alpha) \otimes A$ (`isUnit_multistepPrecond_of_rootCondition`), equivalence with the $r$-step head-tail coupled difference system (`multistep_headTail_iff`), and global error contraction
     $$\|(I_M \otimes P^{-1})\,\mathrm{err}^{k+1}\|_\infty \le \frac{c\alpha}{1 - c\alpha}\|(I_M \otimes P^{-1})\,\mathrm{err}^k\|_\infty$$
     with $c \ge 1$ independent of $M$, $n$, $k$, and $\alpha$ whenever $a_0 + \Delta t \lambda b_0 \ne 0$ and $p(s; \Delta t \lambda)$ satisfies the Dahlquist root condition for all $\lambda \in \sigma(A)$ (`multistep_precondIter_err_bound`, `multistep_precondIter_err_bound_of_isMultistepAStable`).
   - Verification of the four-step BDF4 and modified Adams–Moulton schemes `(3.15)` (`bdf4Method`, `modAMMethod`), including consistency orders 4 and 3, zero-stability, positive-definiteness of the $4 \times 4$ Schur–Cohn matrix on every nonzero discrete Fourier mode $1 \le k < 128$ at $N_x = 128$, $\Delta t = \Delta x = 1/128$, $\nu = 10^{-3}$ via exact Bernstein polynomial certificates, and resulting linear convergence (`bdf4_advectionDiffusion_128_convergence`, `modAM_advectionDiffusion_128_convergence`).

## Section-to-Module Mapping

| Manuscript Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (``): ODE system, spatial operators, all-at-once system, preconditioner, conditioning | `Papers/arxiv_2102_04646/Defs.lean`, `Papers/arxiv_2102_04646/AdvectionDiffusion.lean`, `Papers/arxiv_2102_04646/Multistep.lean` | `IsRightHalfPlaneSpectrum`, `oneStepAllAtOnce`, `oneStepPrecond`, `precondIter`, `diffusion_isRightHalfPlaneSpectrum`, `schrodinger_isRightHalfPlaneSpectrum`, `acousticWaveMatrix_isRightHalfPlaneSpectrum`, `blockFourierMatrixInv_kronecker_l2CondNumber`, `tendsto_l2CondNumber_blockFourierMatrixInv_nhdsGT_zero` |
| Section 2 (``): One-step convergence theorem | `Papers/arxiv_2102_04646/OneStep.lean` | `oneStepPrecond_scalar_isUnit`, `isUnit_oneStepPrecond_of_norm_le_one`, `oneStep_headTail_iff`, `oneStep_headTail_bound`, `oneStep_precondIter_err_bound`, `oneStep_rk_precondIter_err_bound`, `oneStep_rk_precondIter_err_bound_of_isAStable` |
| Section 2 (``–``): Advection–diffusion & two-stage SDIRK | `Papers/arxiv_2102_04646/AdvectionDiffusion.lean` | `advectionDiffusionMatrix`, `advectionDiffusionMatrix_diagonalization`, `sdirk2Tableau`, `sdirk2Tableau_isOrderTwo`, `sdirk2Tableau_stabilityFunction`, `sdirk2Tableau_isAStable_iff`, `sdirk2CondTableau_stable_advectionDiffusion_100`, `sdirk2CondTableau_unstable_advectionDiffusion_100`, `sdirk3UncondTableau_isOrderThree`, `sdirk3UncondTableau_advectionDiffusion_convergence` |
| Section 3 (``): Linear multistep convergence theorem | `Papers/arxiv_2102_04646/SchurCohn.lean`, `Papers/arxiv_2102_04646/Multistep.lean`, `Papers/arxiv_2102_04646/MultistepErrata.lean` | `isHermitian_posDef_iff_leadingPrincipalMinor_re_pos`, `satisfiesDahlquistRootCondition_of_posDef_schurCohnMatrix`, `isUnit_multistepPrecond_of_rootCondition`, `multistep_headTail_iff`, `multistep_scalar_headTail_bound`, `multistep_precondIter_err_bound`, `multistep_precondIter_err_bound_of_isMultistepAStable` |
| Section 3 (``): Four-step BDF4 & modified Adams–Moulton on advection–diffusion | `Papers/arxiv_2102_04646/MultistepExamples.lean` | `bdf4Method`, `bdf4Method_isConsistentOfOrder_four`, `bdf4Method_isZeroStable`, `bdf4_advectionDiffusion_128_rootCondition`, `bdf4_advectionDiffusion_128_convergence`, `modAMMethod`, `modAMMethod_isConsistentOfOrder_three`, `modAMMethod_isZeroStable`, `modAM_advectionDiffusion_128_rootCondition`, `modAM_advectionDiffusion_128_convergence` |
| Section 4 (``): Block-Fourier solve & 2-stage RK elimination | `Papers/arxiv_2102_04646/Defs.lean` | `rkStabilityMatrix`, `oneStepPrecond_blockFourier_diagonalization`, `oneStepPrecond_solve_iff_blockFourier`, `twoStageElimMatrix`, `twoStageRKElimination_iff`, `twoStageRKElimination_diagonalized`, `twoStageRK_stepB_eq_quadratic` |
