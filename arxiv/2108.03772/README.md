# Arbitrary Order of Convergence for Riesz Fractional Derivative via Central Difference Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pui Ho Lam, Hing Cheung So, and Cheung Fat Chan, *Arbitrary order of convergence for Riesz fractional derivative via central difference method* (`arXiv:2108.03772v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All equation, algorithm, lemma, and theorem numbers below refer to the compiled numbering of `RCDpdflatex.tex` (`arXiv:2108.03772v1`).

1. **Lagrange basis recurrence argument shift (Section 2, Eqs. (38)–(39))**
   - *Source statement*: Eq. (38) writes the stage recurrence for the symmetric integer Lagrange polynomial basis $L_j^k(x)$ on $\{-k, \dots, k\}$ in terms of $L_j^{k-1}(x - 1)$, whereas Eq. (39) and the subsequent coefficient extraction use $L_j^{k-1}(x)$.
   - *Resolution*: Formalized with the exact polynomial identity $(j^2 - k^2) L_j^k(x) = (x^2 - k^2) L_j^{k-1}(x)$ in `Papers.arxiv_2108_03772.symLagrangeBasis_last_recurrence` and `Papers.arxiv_2108_03772.symLagrangeBasis_interior_recurrence` (`Papers/arxiv_2108_03772/VandermondeFilter.lean`).

2. **Algorithm 1 row-scaling multiplier and transposed recurrence (Section 2, Algorithm 1)**
   - *Source statement*: First, the caption of Algorithm 1 states that row $n$ is scaled by $\prod_{k=1}^n k(k - \frac{1}{2})$ (whose consecutive ratio is $n(n - \frac{1}{2})$), while the pseudocode steps print $2n$ in the row-scaling factors. Second, the index updates in Algorithm 1 compute the transposed recurrence rather than the inverse matrix $\mathbf{V}^{-1}$.
   - *Counterexample*: At $N = 1$, Algorithm 1 outputs $\mathbf{V}_{\mathrm{alg1}}(1) = \begin{bmatrix} 1 & 0 \\ -2 & 1 \end{bmatrix}$ whose product with $\begin{bmatrix} 1 & 2 \\ 0 & -1 \end{bmatrix}$ is $\begin{bmatrix} 1 & 2 \\ -2 & -5 \end{bmatrix} \ne \mathbf{I}_2$ (proved in `Papers.arxiv_2108_03772.erratum_alg1_transposed_recurrence` in `Papers/arxiv_2108_03772/BenchmarksAndErrata.lean`).
   - *Resolution*: Formalized with the exact row-scaling ratio $n(n - \frac{1}{2})$ and the valid column/interior recurrences in `Papers.arxiv_2108_03772.rawAlg1Matrix` and `Papers.arxiv_2108_03772.rawAlg1Matrix_transpose_eq_evenVandermondeInv_mul_diagonal` (`Papers/arxiv_2108_03772/VandermondeFilter.lean`).

3. **Algorithm 2 reciprocal series step (Section 2, Algorithm 2 and Eq. (25))**
   - *Source statement*: Algorithm 2 computes an element-wise power of the DFT of $(\check{a}_n)$ followed by alternating $(-4)^n$ scaling rather than solving the lower-triangular Toeplitz reciprocal system $\mathbf{A}\mathbf{b} = \mathbf{e}_0$ of Eq. (25).
   - *Counterexample*: At $N_h = 2$ and $\alpha = 1$, the true series reciprocal coefficient is $b_2 = a_1^2 - a_2 = \alpha(5\alpha + 2)/5760 = 7/5760$, whereas $(-4)^2 a_2 = 16\alpha(5\alpha - 2)/5760 = 48/5760$ (proved in `Papers.arxiv_2108_03772.erratum_alg2_exponent_and_scaling` in `Papers/arxiv_2108_03772/BenchmarksAndErrata.lean`).
   - *Resolution*: Formalized via the exact Toeplitz system `Papers.arxiv_2108_03772.sincToeplitzMatrix` in `Papers.arxiv_2108_03772.sinc_rpow_mul_cosineFilterResponse_sub_one_le` (`Papers/arxiv_2108_03772/SincFilter.lean`).

4. **Lemma 1 implicit support, boundary-vanishing, and finite-partition hypotheses (Section 3, Lemma 1, Eq. (47))**
   - *Source statement*: Lemma 1 states that if $f : \mathbb{R} \to \mathbb{R}$ is $\mathrm{C}^n$, then $|\mathcal{F}\{f\}(\omega)| \le C_0 |\omega|^{-(n+2)}$ (Eq. (47)), and its proof integrates by parts on $\mathbb{R}$ dropping boundary terms at $\pm\infty$ and splitting $f^{(n)}$ into finitely many smooth subintervals, without explicitly stating compact support, decay at infinity, or a finite piecewise-$\mathrm{C}^2$ partition.
   - *Resolution*: `Papers.arxiv_2108_03772.fourier_decay_of_piecewise_smooth` (`Papers/arxiv_2108_03772/Convergence.lean`) makes these hypotheses explicit by requiring compact support $\mathrm{supp}(f) \subseteq [a, b]$ ($a < b$), boundary vanishing $f^{(k)}(a) = f^{(k)}(b) = 0$ for all $k \le n$, and an explicit finite partition $a = t_0 < t_1 < \dots < t_M = b$ on which $f^{(n)}$ is piecewise $\mathrm{C}^2$, proving Eq. (47).

5. **Theorem 1 integrability threshold for $\alpha \in [1, 2)$ and $\alpha = 1$ pole (Section 3, Theorem 1, Eqs. (51) and (54))**
   - *Source statement*: Theorem 1 assumes $f \in \mathrm{C}^N$ for all $0 < \alpha < 2$ and combines Eq. (54) ($|\tilde{e}(\omega)| \le C_1 |\omega|^{\alpha + N} h^N |\tilde{f}(\omega)|$) with Lemma 1 ($|\tilde{f}(\omega)| \le C_0 |\omega|^{-(N+2)}$) to integrate $\tilde{e}(\omega)$ over $\mathbb{R}$ and obtain Eq. (51). In addition, the normalization factor $C_\alpha = -\frac{1}{2\cos(\pi\alpha/2)}$ in Eq. (14) has a pole at $\alpha = 1$.
   - *Counterexample*: For $\alpha = 3/2 \in [1, 2)$ and $N = 2$, the majorant $\omega^{\alpha + N}(1 + \omega)^{-(N+2)} = \omega^{7/2}(1 + \omega)^{-4} \sim \omega^{-1/2}$ is not integrable on $(1, \infty)$ (proved in `Papers.arxiv_2108_03772.erratum_thm1_integrability_threshold` in `Papers/arxiv_2108_03772/BenchmarksAndErrata.lean`).
   - *Resolution*: `Papers.arxiv_2108_03772.rieszApprox_freq_error_bound` establishes the spectral error bound Eq. (54), and `Papers.arxiv_2108_03772.rieszApprox_nodal_convergence` (`Papers/arxiv_2108_03772/Convergence.lean`) proves the $O(h^N)$ interior nodal convergence bound Eq. (51) under the explicit hypotheses $\alpha \in (0, 2) \setminus \{1\}$ (excluding the $\cos(\pi\alpha/2) = 0$ pole at $\alpha = 1$), $\mathrm{supp}(f) \subseteq (0, 1)$, $f \in \mathrm{C}^2(\mathbb{R})$ (`ContDiff ℝ 2 f`), bounded $N$-th-order flat filter response, and global Fourier decay $\|\mathcal{F}\{f\}(\omega)\| \le C_f (1 + |\omega|)^{-\beta}$ with $\beta > \alpha + N + 1$ (which follows from Lemma 1 for $f \in \mathrm{C}^N$ when $0 < \alpha < 1$, and for $f \in \mathrm{C}^{N+1}$ when $1 < \alpha < 2$).

6. **Missing alternating binomial sign in Eq. (57) (Section 4, Eq. (57))**
   - *Source statement*: For $u(x) = x^q (1 - x)^q$ on $[0, 1]$, Eq. (57) omits the alternating factor $(-1)^n$ from the binomial expansion $(1 - x)^q = \sum_{n=0}^q (-1)^n \binom{q}{n} x^n$.
   - *Counterexample*: At $q = 1$, $\alpha = 1/2$, and $x = 1/2$, omitting $(-1)^n$ yields $-10 / (3\sqrt{\pi})$ instead of the exact Riesz fractional derivative $-2 / (3\sqrt{\pi})$ (proved in `Papers.arxiv_2108_03772.erratum_eq692_missing_alternating_sign` in `Papers/arxiv_2108_03772/BenchmarksAndErrata.lean`).
   - *Resolution*: Formalized for all $q \in \mathbb{N}$ and $\alpha \in (0, 2) \setminus \{1\}$ with the exact $(-1)^n$ sign in `Papers.arxiv_2108_03772.rieszDeriv_pow_one_sub_pow` (`Papers/arxiv_2108_03772/BenchmarksAndErrata.lean`).

7. **Placement of $\sqrt{\pi}$ in Eqs. (60)–(61) (Section 4, Eqs. (60)–(61))**
   - *Source statement*: In the regularized hypergeometric ${}_1\tilde{F}_2$ expansion of ${}_0 D_x^\alpha \cos(2\pi f x)$ in Eq. (61), $\sqrt{\pi}$ appears in the denominator rather than the numerator, scaling the formula by $\pi^{-1}$.
   - *Counterexample*: At $\alpha = 1/2$, $f = 1$, and $x = 1/4$, the leading $x^{-\alpha}$ term of Eq. (61) evaluates to $2 / (\pi\sqrt{\pi})$ instead of the true Riemann–Liouville leading term $(1/4)^{-1/2} / \Gamma(1/2) = 2 / \sqrt{\pi}$ (proved in `Papers.arxiv_2108_03772.erratum_eq734_cosine_series_mismatch` in `Papers/arxiv_2108_03772/BenchmarksAndErrata.lean`).

8. **Minor local sign/indexing normalizations (Section 1 Eq. (16) and Section 2 preceding Eq. (46))**
   - *Source statement*: Eq. (16) writes the right Riemann–Liouville derivative without the standard $(-1)^m$ sign factor, and the prose preceding Eq. (46) writes the Toeplitz stiffness entry index as $|n + 1 - m|$ rather than $|i - j|$ for symmetric $0$-indexed entries.
   - *Resolution*: The right Riemann–Liouville derivative uses the standard $(-1)^m \frac{\partial^m}{\partial x^m}$ convention (`riemannLiouvilleDerivRightOrder` in `PaperLib`), and the $(N_x - 2) \times (N_x - 2)$ symmetric Toeplitz matrix uses `k |i - j|` in `Papers.arxiv_2108_03772.rieszStiffnessToeplitz` (`Papers/arxiv_2108_03772/Convergence.lean`).

## Source & Attribution

- **Title**: *Arbitrary order of convergence for Riesz fractional derivative via central difference method*
- **Author(s)**: Pui Ho Lam, Hing Cheung So, Cheung Fat Chan
- **Copyright**: Copyright © 2021 Pui Ho Lam, Hing Cheung So, Cheung Fat Chan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03772 (`arXiv:2108.03772v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Scope

- **Formalized**: All mathematical definitions, algebraic derivations, recurrence algorithms, Fourier-domain and interior nodal convergence theorems, spectral rate limits, Gershgorin positivity, Toeplitz eigenvalue bounds in Sections 1–3 (`RCDpdflatex.tex`), and closed-form analytical benchmark identities in Section 4 are formalized under standard Lean axioms.
- **Not formalized**: Floating-point numerical experiments, CPU runtime benchmarks, empirical tables (`Tables 1–6`), and frequency-response plots (`Figure 1`).
- **Formalization notes**: Statement adjustments and formula discrepancies in `arXiv:2108.03772v1` are documented in `## Formalization Notes`, accompanied by compiling counterexamples in `Papers/arxiv_2108_03772/BenchmarksAndErrata.lean` and amended theorems in `VandermondeFilter.lean`, `Convergence.lean`, and `BenchmarksAndErrata.lean`.

## Module Map

- `Papers/arxiv_2108_03772.lean` — Top-level umbrella importing all paper modules.
- `Papers/arxiv_2108_03772/CentralStencil.lean` — Section 1: discrete convolution, lattice/continuous shifts, recursive integer central difference stencils $H_k$, DTFT $(1 - e^{-i\omega})^k$, continuous $k$-th central difference Fourier symbol $(i\omega\,\mathrm{sinc}(\omega h / 2))^k$, and bridge to the Ortigueira–Çelik–Duman fractional Riesz central difference kernel (`NumericalAnalysis.rieszCentralWeight`, `NumericalAnalysis.rieszCentralKernel`).
- `Papers/arxiv_2108_03772/SincFilter.lean` — Section 2 (Part 1): Maclaurin expansion of $\mathrm{sinc}(x / 2)$ and $\mathrm{sinc}(x / 2)^\alpha$, cosine pre-filter response $\tilde{G}_\alpha(x)$, lower-triangular Toeplitz linear system (Eq. (25)), and $O(|x|^{2 N_h + 2})$ flatness error bound.
- `Papers/arxiv_2108_03772/VandermondeFilter.lean` — Section 2 (Part 2) & Algorithm 1: symmetric integer Vandermonde system on $\{-N_h, \dots, N_h\}$, Lagrange basis recurrence (Eqs. (38)–(39)), even-index reflection symmetry (Eq. (33)), odd-to-even row ratio $v_{2i-1, k+j}^k = j v_{2i, k+j}^k$ (Eq. (34)), stage recurrences, reduced $(N_h + 1) \times (N_h + 1)$ solver `filterWeightsFromMoments`, and closed-form 2nd- and 4th-order weights.
- `Papers/arxiv_2108_03772/Convergence.lean` — Section 2 (Eq. (46)) & Section 3: mirrored-filtered Riesz kernel, stiffness Toeplitz matrix, discrete Riesz operator, Lemma 1 (`fourier_decay_of_piecewise_smooth`, Eq. (47)), Theorem 1 (`rieszApprox_freq_error_bound`, Eq. (54), and `rieszApprox_nodal_convergence`, Eq. (51)), spectral convergence rate limit $r(x) \to N$ (Eq. (55)), Gershgorin eigenvalue positivity, and Toeplitz eigenvalue upper bound $(\pi N_x)^\alpha$.
- `Papers/arxiv_2108_03772/BenchmarksAndErrata.lean` — Section 4 closed-form benchmarks (`rieszDeriv_pow_one_sub_pow` for Eq. (57), `fourierIntegral_indicator_cos`, `norm_fourierIntegral_indicator_cos_le`) and compiling counterexamples for the discrepancies recorded in `## Formalization Notes`.

## Supporting Reusable Modules

- `PaperLib/NumericalAnalysis/FiniteDifference/RieszKernel.lean` — Centered fractional binomial weights $w_n^{(\alpha)}$, scaled kernel $K_\alpha(n, h)$, Fourier coefficient identity `rieszCentralWeight_eq_fourierCoeff` on $[-\pi, \pi]$, $\ell^1(\mathbb{Z})$ summability, and Fourier generating series $|2\sin(\theta/2)|^\alpha$ and $|\omega\,\mathrm{sinc}(\omega h / 2)|^\alpha$.
- `PaperLib/NumericalAnalysis/FiniteDifference/RieszDerivative.lean` — Two-sided Riemann–Liouville and Riesz fractional derivatives $\mathcal{R}_{a,b}^\alpha$, linearity, reflection symmetry, power/polynomial evaluation rules, Fourier multiplier $-|\omega|^\alpha$, and quadratic midpoint benchmark.
