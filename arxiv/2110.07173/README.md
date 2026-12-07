# Adaptive Padé–Chebyshev Type Approximation of Piecewise Smooth Functions (`arXiv:2110.07173v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions,
theorems, remarks, benchmark functions, and adaptive partitioning algorithm of **S. Akansha and
S. Baskar**, *"Adaptive Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions"*
(`arXiv:2110.07173v1`).

## Formalization Notes

- **Paper**: S. Akansha, S. Baskar, *"Adaptive Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions"*, `arXiv:2110.07173v1` (https://arxiv.org/abs/2110.07173, licensed under CC BY 4.0; see `Papers/arxiv_2110_07173/README.md` for full attribution).
- **Compiled source**: `lpca_paper.tex`.

All results and counterexamples below are verified in Lean 4 under standard Lean axioms inside `namespace Papers.arxiv_2110_07173`.

---

### 1. Top-Derivative Absolute Continuity in Section 2

- **Source location**: Theorem 2.1 (`lpca_paper.tex:151–170`), equation `(2.6)` (`lpca_paper.tex:156`), and Theorem 2.2 (`lpca_paper.tex:178–209`).
- **Note**: Theorem 2.1 assumes that $f, f', \dots, f^{(k-1)}$ are absolutely continuous on $[a, b]$ and defines $V_k := \|f^{(k)}\|_T$ via equation `(2.6)`, $\|g\|_T := \int_0^\pi |g'(\mathsf{G}(\cos \theta))|\,\mathrm{d}\theta$, using the classical derivative $(f^{(k)})'$. When $f^{(k)}$ is not absolutely continuous (for example, when $f^{(k)}$ has a jump discontinuity, as noted in the remark at `lpca_paper.tex:172–174`), the classical integral `(2.6)` ignores the jump contribution, so both `(2.7)` and Theorem 2.2 fail unless $f^{(k)}$ itself is also absolutely continuous on $[a, b]$ (matching Hypothesis 1 of Theorem 3.2 at `lpca_paper.tex:547`).
- **Counterexample (`Papers/arxiv_2110_07173/Counterexamples.lean`)**: `Papers.arxiv_2110_07173.reluFun_counterexample_unrepaired_chebyshev` shows that on $[-1, 1]$ with $k = 1$, $f(x) = \max(0, x)$ (`reluFun`) is absolutely continuous on $[-1, 1]$ ($m < 1$) and satisfies $(f')'(\cos \theta) = 0$ for all $\theta \in [0, \pi] \setminus \{\pi / 2\}$, yielding $V_1 = \|f'\|_T = 0$ and $\mathbb{T}_{1, 2} = 0$, whereas $c_2(f) = \frac{2}{3\pi} > 0$ (`chebyshevCosCoeff_reluFun_two`) and $\int_{-1}^1 |f(x) - \mathsf{C}_{1, 2}[f](x)|\,\mathrm{d}x > 0$.
- **Formalized repair (`Papers/arxiv_2110_07173/ChebyshevApprox.lean`)**: `abs_chebyshevCosCoeff_comp_affineIntervalMap_le_even_odd`, `thm_coeffbound`, and `integral_abs_sub_chebIntervalApprox_le` assume `∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b`.

---

### 2. Padé Toeplitz Normality and Large-$n_q$ Asymptotics in Section 3.1

- **Source location**: Equation `(3.18)` (`lpca_paper.tex:331–337`), Theorem 3.1 (`lpca_paper.tex:379–387`), and the Remark after Theorem 3.1 (`lpca_paper.tex:455–457`).
- **Discrepancies**:
  1. *Padé Toeplitz normality*: Equation `(3.18)` and Theorem 3.1 work with the normalized (`q_0 = 1`) `[n_p / n_q]` Padé–Chebyshev approximant, divide by $q_{n_q}$ in $q^* = |q_{n_q}|^{-1} \max_{1 \le i \le n_q} |q_i|$, factor $Q_{n_q}(z)$ into $n_q$ roots ($\deg Q_{n_q} = n_q$), and assert a strict inequality `<` in `(3.21)`. Smoothness and $V_k < \infty$ alone do not guarantee nonvanishing of the Toeplitz determinants $\det A_{n_p}^{(n_q)}$ (needed for existence of a normalized Baker approximant with $q_0 = 1$) and $\det A_{n_p + 1}^{(n_q)}$ (needed for $q_{n_q} \ne 0$, $\deg Q_{n_q} = n_q$, and $V_k > 0$).
  2. *Large-$n_q$ convergence and Boutroux–Cartan exceptional set (`lpca_paper.tex:455–457`)*: The Remark after Theorem 3.1 states without extra conditions that the right-hand side of `(3.21)` tends to `0` as `n_q → ∞` and infers from `δ^{n_q} → 0` that the Boutroux–Cartan exceptional set `Γ_δ` tends to a countable set. First, convergence of `(3.21)` as `n_q → ∞` requires the quadrature order `n` and numerator degree `n_p` to grow compatibly with `n_q` (`n_p + n_q ≤ n + n_0 - k - 1`) together with a uniform bound `q^* ≤ M` on the normalized denominator ratios. Second, `δ^{n_q} → 0` does not imply `δ → 0` (nor that `Γ_δ` converges to a countable set), because taking `n_q`-th roots turns polynomial decay `n_q^{-c}` into limit `1`.
- **Counterexamples (`Papers/arxiv_2110_07173/Counterexamples.lean`, `PadeChebyshevError.lean`)**: On $[-1, 1]$ with $k = 2, n_0 = 5, n = 6, n_p = 3, n_q = 1$:
  1. `Papers.arxiv_2110_07173.not_exists_isBakerPadeApprox_eval_T_four` shows that $f_4(x) = T_4(x)$ satisfies all smoothness and $V_2 < \infty$ hypotheses, yet $\det A_3^{(1)} = 0$ and $\det A_4^{(1)} = 1$, so no normalized Baker `[3 / 1]` Padé approximant exists.
  2. `Papers.arxiv_2110_07173.eval_T_three_pade_degeneracy` shows that $f_3(x) = T_3(x)$ has $\det A_3^{(1)} = 1 \ne 0$ and unique Baker `[3 / 1]` approximant $(z^3, 1)$, but $\det A_4^{(1)} = 0$, forcing $q_1 = 0$ and $\deg Q_1 = 0 < n_q$.
  3. `Papers.arxiv_2110_07173.tendsto_pctDelta_diag_counterexample_one` (and `tendsto_pctDelta_diag_atTop_one`) shows that for $[0, 1]$, $k = 2$, $\nu = 1/2$, and diagonal degrees $n_p = n_q$ (`η(n_q) = n_q`), $\delta^{n_q} = n_q^{3/2} / (n_q - 2)^2 \to 0$ as $n_q \to \infty$, whereas $\delta = (\delta^{n_q})^{1 / n_q} \to 1$ and the Boutroux–Cartan total disk-radius bound $2e \delta \to 2e > 0$.
- **Formalized repair (`Papers/arxiv_2110_07173/PadeChebyshev.lean`, `PadeChebyshevError.lean`)**: `abs_chebComplexPartialSum_sub_pctEvalC_le`, `pct_error_estimate_fixed_nu`, `pct_error_estimate`, and `abs_chebInterval_sub_pctEvalR_lt` include `(pctAMatrix a b f n n_p n_q).det ≠ 0` and `(pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0` (from which $V_k > 0$ follows automatically via `chebTNorm_pos_of_det_succ_ne_zero`). `tendsto_pctDenRatio_rhs_atTop` and `tendsto_pct_error_estimate_atTop` prove convergence to `0` of the actual `(3.21)` bound and uniform-on-`I_{n_q}` PCT error under explicit coupled schedules and bounded `pctDenRatio ≤ M`. Joint satisfiability on `[-1, 1]` is verified in `pctWitnessFun_joint_nonvacuous_at_neg_one`.

---

### 3. Leading-Coefficient Normalization in Proposition 3.1

- **Source location**: Proposition 3.1 (equation `(3.25)`, `lpca_paper.tex:463–470`, proof at `lpca_paper.tex:488–510`).
- **Note**: Proposition 3.1 states that for the unique normalized (`q_0 = 1`, `lpca_paper.tex:309`) Padé–Chebyshev approximants of orders $[(n - j - 1) / n_q]$ and $[(n + j) / n_q]$, the denominator vectors satisfy $\mathbf{q}_{n_q}^{n - j - 1} = R_{n_q + 1} \mathbf{q}_{n_q}^{n + j}$. While $R_{n_q + 1}$ maps $\ker A_{n + j, n_q}^n$ bijectively onto $\ker A_{n - j - 1, n_q}^n$, reversing a vector with $q_0^{n + j} = 1$ yields zeroth entry $(R_{n_q + 1} \mathbf{q}_{n_q}^{n + j})_0 = q_{n_q}^{n + j}$, so restoring the normalization $q_0^{n - j - 1} = 1$ requires scaling by $(q_{n_q}^{n + j})^{-1}$.
- **Counterexample (`Papers/arxiv_2110_07173/Counterexamples.lean`)**: `Papers.arxiv_2110_07173.pctDenVec_flipCounterexampleFun_ne_flip` shows that for $f(x) = T_2(x) + 2 T_3(x)$ on $[-1, 1]$ with $n = 4, n_q = 1, j = 1$, both Toeplitz determinants $\det A_2^{(1)} = 1$ and $\det A_5^{(1)} = -2$ are nonzero, $\mathbf{q}^{[2 / 1]} = (1, -2)^T$, and $R_2 \mathbf{q}^{[5 / 1]} = (-1/2, 1)^T \ne \mathbf{q}^{[2 / 1]}$.
- **Formalized repair (`Papers/arxiv_2110_07173/PadeChebyshevFlip.lean`)**: `pct_ker_flip_iff` proves the exact unnormalized kernel bijection, while `pctDenVec_sub_eq_inv_last_smul_flip` and `pctDenVec_diag_eq_inv_last_smul_flip` prove $\mathbf{q}_{n_q}^{n - j - 1} = (q_{n_q}^{n + j})^{-1} R_{n_q + 1} \mathbf{q}_{n_q}^{n + j}$ under $\det A_{n - j - 1}^{(n_q)} \ne 0$ and $\det A_{n + j}^{(n_q)} \ne 0$.

---

### 4. Subinterval $T$-Seminorm Finiteness, Mesh Prefactor, and Asymptotic Observations in Theorem 3.2

- **Source location**: Theorem 3.2 (`lpca_paper.tex:544–659`) and Observations 1–2 (`lpca_paper.tex:662–666`).
- **Discrepancies**:
  1. *Subinterval $T$-seminorm finiteness, cell indexing, and mesh prefactor*: Theorem 3.2 assumes global finiteness $V_k := \|f^{(k)}\|_T < \infty$ on $[a, b]$ and invokes cellwise bounds involving $V_k^j := \|(f|_{I_j})^{(k)}\|_T$ (`lpca_paper.tex:586–598, 616, 656`). Because $\mathsf{G}_j(\cos \theta)$ clusters quadratically near subinterval endpoints ($x - a_j = (b_j - a_j) \sin^2(\theta / 2)$) while the global substitution $\mathsf{G}(\cos \theta)$ has nonvanishing derivative at every interior point of $(a, b)$, a function can satisfy all global hypotheses on $[a, b]$ while $V_k^j = \infty$ on a subinterval $I_j$ whose endpoint lies at an interior cusp of $f^{(k)}$. Furthermore, cellwise Theorem 3.1 requires Padé normality on all $j = 0, \dots, N - 1$ (note index-start typos $j = 1, \dots, N - 1$ at `lpca_paper.tex:552, 640`), and at `lpca_paper.tex:658` setting $K = \max(K', K'')$ to bound $K' \Delta^* (h/2)^{k+1} + K'' (2n_q^*)^{-\nu} (h/2)^{k+1-\nu}$ omits a factor of $2$ (from $u + v \le 2 \max(u, v)$) as well as $\max(1, h/2)$ when $h/2 > 1$ (`K = \max(1, h/2) K' + K''` suffices unconditionally).
  2. *Observation 1 (`lpca_paper.tex:664`)*: Observation 1 asserts that the Boutroux–Cartan exceptional set tends to a countable set as $N \to \infty$ as well as $\mathbf{n}_q \to \infty$. On uniform $N$-cell partitions with fixed $n_q \ge 1, k < \eta, \nu \in (0, 1)$, each individual cell scale decays as $H_j(N) \asymp N^{-\nu / n_q} \to 0$ as $N \to \infty$ (`tendsto_cellBoutrouxScale_uniform_atTop`), whereas the summed unit-circle radius bound over all $N$ cells grows as $N \cdot 2e H_j(N) = C N^{1 - \nu / n_q} \to +\infty$ (`tendsto_summed_uniform_boutroux_radii_atTop`, `tendsto_summed_cellBoutrouxScale_uniform_atTop`), and for fixed $N$ with $n_q \le \eta(n_q) \le c n_q$ the scale $\delta_j(n_q)$ converges to $1$ (`tendsto_cellBoutrouxScale_denDeg_atTop`) rather than $0$.
  3. *Observation 2 (`lpca_paper.tex:665`)*: Observation 2 claims an $L^1$ convergence rate at least $k$ as $N \to \infty$ directly from Theorem 3.2. Because $K$ depends on $\max_j V_k^j$ and $\max_j (V_k^j q_j^*)$, obtaining rate $O(N^{-(k+1-\nu)})$ (and hence rate $\ge k$) as $N \to \infty$ requires uniform bounds on the cellwise variation seminorms $V_k^j$ (e.g., from bounded $|(f^{(k)})'(x)| \le M_f$ on $[a, b]$), uniform cellwise Toeplitz normality across refined meshes, and a uniform bound `q_j^* ≤ M_q`.
- **Counterexamples (`Papers/arxiv_2110_07173/Counterexamples.lean`)**:
  1. For $f(x) = \frac{8}{15} \max(0, x)^{5 / 2}$ (`cuspCounterexampleFun`) on $[-1, 1]$ with $k = 2$, `absolutelyContinuousOnInterval_iteratedDeriv_cuspCounterexampleFun` and `intervalIntegrable_deriv_iteratedDeriv_two_cuspCounterexampleFun` prove that $f, f', f''$ are absolutely continuous on $[-1, 1]$ with $V_2 < \infty$, while `not_intervalIntegrable_deriv_iteratedDeriv_two_cuspSubinterval` proves that on the subinterval $[0, 1]$ of $P_2 = \{-1, 0, 1\}$, $(f'')'(\mathsf{G}_1(\cos \theta)) = \sec(\theta / 2)$ is not integrable on $(0, \pi)$.
  2. `tendsto_summed_uniform_boutroux_radii_atTop` proves exact divergence $C N^{1 - \nu / n_q} \to +\infty$ of the summed uniform Boutroux–Cartan disk radii as $N \to \infty$.
- **Formalized repair (`Papers/arxiv_2110_07173/PiecewisePadeChebyshev.lean`)**: `sum_chebIntervalApprox_l1_le`, `pipct_error_estimate_explicit` ($k \ge 1$), and `pipct_error_estimate` ($k > 1$) quantify over all `j : Fin P.n` (`0 ≤ j < P.n`) on canonical `IntervalSubdivision`, assume cellwise integrability `hint_cell` and cellwise Toeplitz normality `hA`, `hA1`, and construct `K = max 1 (P.mesh / 2) * K' + K'' > 0`. `chebyshevTNorm_le_pi_mul_bound` and `tendsto_pipct_error_estimate_uniform_atTop` establish uniform `K_N` boundedness and the $O(N^{-(k+1-\nu)}) \to 0$ convergence rate from `(f^{(k)})'` boundedness, uniform normality, and `pctDenRatio ≤ M_q`. Multi-cell joint non-vacuity ($N = 2, k = 2$) is verified on `pipctWitnessFun` in `Papers/arxiv_2110_07173/Examples.lean`.

---

### 5. Section 4 Benchmark Order-of-Accuracy Invocations of Theorem 3.2

- **Source location**: Section 4, Example 4.1 (`lpca_paper.tex:707`, Table 1) and Example 4.2 (`lpca_paper.tex:755–761`, Table 2).
- **Discrepancies**:
  1. *Example 4.1 (`lpca_paper.tex:707`)*: The text cites agreement of Table 1 on $[0.2, 1]$ with Theorem 3.2 at $k = 1$ (via Remark 3.2). On $[0.2, 1]$, `exampleDisconDegFun` has $f'(x) = -\frac{1}{2}(x - 0.4)^{-1/2}$ on $(0.4, 1]$, which is unbounded below as $x \to 0.4^+$, so $f'$ is not continuous—and therefore not absolutely continuous—on $[0.2, 1]$. Thus Hypothesis 1 of Theorem 3.2 fails at $k = 1$ on $[0.2, 1]$ (only $m = 0$ absolute continuity holds).
  2. *Example 4.2 (`lpca_paper.tex:755–761`)*: The example claims agreement of Table 2 ($N = 2, 4, 8, 16$, $n = 200$, $n_p = n_q = 20$) for $f(x) = x |x|$ on $[-1, 1]$ with Theorem 3.2 at $k = 2$. First, $f''(x) = 2 \operatorname{sgn}(x)$ jumps from $-2$ to $+2$ at $x = 0$, violating Hypothesis 1 of Theorem 3.2 for $k = 2$. Second, on every even uniform subdivision $N = 2M$ ($M \ge 1$) of $[-1, 1]$, `exampleSmoothC1Fun` restricts on every cell to the quadratic $\pm x^2$, causing all discrete Chebyshev quadrature coefficients $c_{d, n}$ with $3 \le d \le 2n - 3$ to vanish identically and forcing cellwise Toeplitz rank collapse ($\det A_{n_p}^{(n_q)} = 0$) whenever $3 \le n_p$, $1 \le n_q$, and $n_p + n_q \le 2n - 2$ (including Table 2's $n = 200, n_p = n_q = 20$). At $k = 1$, however, $f, f'$ are globally absolutely continuous on $[-1, 1]$ with $|(f')'(x)| \le 2$ everywhere, so the $k = 1$ piecewise Chebyshev $L^1$ bound applies on every strict subdivision.
- **Disproofs and valid specialization (`Papers/arxiv_2110_07173/Examples.lean`)**:
  - `not_absolutelyContinuousOnInterval_iteratedDeriv_one_exampleDisconDegFun` proves `¬ AbsolutelyContinuousOnInterval (iteratedDeriv 1 exampleDisconDegFun) (1 / 5) 1`.
  - `not_absolutelyContinuousOnInterval_iteratedDeriv_two_exampleSmoothC1Fun` proves `¬ AbsolutelyContinuousOnInterval (iteratedDeriv 2 exampleSmoothC1Fun) (-1) 1`.
  - `pctAMatrix_det_exampleSmoothC1Fun_uniform_even_eq_zero`, `pctAMatrix_det_exampleSmoothC1Fun_neg_one_zero_ten_eq_zero` ($n = 10, n_p = 3, n_q = 1$), and `pctAMatrix_det_exampleSmoothC1Fun_neg_one_zero_twoHundred_eq_zero` ($n = 200, n_p = 20, n_q = 20$) prove Toeplitz determinant collapse on even uniform partitions.
  - `sum_chebIntervalApprox_l1_le_exampleSmoothC1Fun` and `sum_chebIntervalApprox_l1_le_exampleSmoothC1Fun_uniform` instantiate the valid $k = 1$ piecewise Chebyshev $L^1$ error estimate on `exampleSmoothC1Fun`.

---

### 6. Fixed-$n$ Quadrature Blindness and $2n$-Aliasing Rank Collapse in Section 5.1

- **Source location**: Result 5.1 (equation `(5.40)`, `lpca_paper.tex:796–803`) and Subsection 5.2 (`lpca_paper.tex:837–845`).
- **Note**: Introduced as a numerical observation (`lpca_paper.tex:794`), Result 5.1 fixes an arbitrary quadrature order $n > 0$ upfront and asserts that for any $f \in L^1[-1, 1]$ (at most continuous, with an isolated singularity at $x_0 \in (-1, 1)$) and any $\epsilon > 0$, there exists $n_{p_0} > 0$ such that $|Q_{n_p}^n(z)| < \epsilon$ for all $n_p \ge n_{p_0}$ on a unit-circle neighborhood $|x_0 - \operatorname{Re}(z)| < \delta$. Because `pctSeq` depends on $f$ only at the $n$ fixed Gauss–Chebyshev nodes, an isolated singularity supported away from those $n$ nodes is invisible to the $n$-point quadrature rule; moreover, for any fixed $n \ge 1$, $2n$-anti-periodicity $c_{m + 2n, n} = -c_{m, n}$ forces $\det A_{n_p}^{(n_p)} = 0$ for all $n_p > 2n$ (`pctAMatrix_det_eq_zero_of_two_mul_lt`). In Subsection 5.2, the adaptive refinement loop also terminates immediately when no $\epsilon$-badcells remain (`lpca_paper.tex:843`), ensuring termination even when $(b - a) / 2 \ge \tau$ on a smooth input.
- **Counterexample (`Papers/arxiv_2110_07173/Counterexamples.lean`)**: For $n = 2$ and $f(x) = \max(0, x - 4 / 5)$ (`cornerAwayFromNodes`) on $[-1, 1]$, `cornerAwayFromNodes_regularity` proves $f$ is continuous, integrable on $[-1, 1]$, smooth on $(-1, 4 / 5)$ and $(4 / 5, 1)$, and non-differentiable at $x_0 = 4 / 5 \in (-1, 1)$; `pctSeq_cornerAwayFromNodes_two` proves all $n = 2$ quadrature coefficients vanish (since $\pm \sqrt{2} / 2 < 4 / 5$); and `not_exists_adaptive_condition_cornerAwayFromNodes` proves that for $\epsilon = 1 / 2$, neither a nonzero `pctDenPoly` nor a reduced normalized Baker `[n_p / n_p]` Padé approximant satisfies $|Q(z)| < 1 / 2$ near $\operatorname{Re}(z) = 4 / 5$ on $|z| = 1$ (the unique reduced normalized Baker approximant is $(0, 1)$ with $|Q(z)| = 1$ everywhere).
- **Formalized repair (`Papers/arxiv_2110_07173/AdaptivePartition.lean`)**: `exists_delta_unitCircle_norm_eval_lt_iff` proves that for any real polynomial $Q$, the unit-circle neighborhood bound $|Q(z)| < \epsilon$ for $|x_0 - \operatorname{Re}(z)| < \delta$ is equivalent to $|Q(\exp(i \arccos x_0))| < \epsilon$; `exists_delta_unitCircle_norm_eval_lt_of_isRoot` establishes this bound quantitatively whenever a complex root of $Q$ lies sufficiently close to $\exp(i \arccos x_0)$; and `pct_singularity_indicator_iff_tendsto` characterizes the asymptotic condition along any quadrature schedule $n : \mathbb{N} \to \mathbb{N}$.

## Source & Attribution

- **Title**: *Adaptive Padé–Chebyshev Type Approximation of Piecewise Smooth Functions*
- **Author(s)**: S. Akansha, S. Baskar
- **Copyright**: Copyright © 2021 S. Akansha, S. Baskar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07173 (`arXiv:2110.07173v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration in `Papers/arxiv_2110_07173/` and its supporting `PaperLib/` modules is
  proved purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s, zero external `megatheorem` axioms, and zero conditional conjecture hypotheses.
- All mathematical definitions, lemmas, propositions, theorems, remarks, analytical properties of
  the Section 4 test functions, and the Section 5 singularity indicator, $\epsilon$-badcell
  refinement loop, finite-step termination bound, degree-adaptation rule, and APiPCT $L^1$ error
  estimate from `lpca_paper.tex` are formalized inside
  `namespace Papers.arxiv_2110_07173`, building on canonical `IntervalSubdivision` and
  `PowerSeries` Toeplitz–Padé carriers in `PaperLib`. Empirical floating-point error tables,
  CPU timing curves, and pole scatter plots in Sections 4, 6, and 7 are numerical experiments
  rather than mathematical propositions.
- Six classes of statement discrepancies and applicability gaps in `arXiv:2110.07173v1`
  (top-derivative absolute continuity in Theorems 2.1–2.2; Padé normality and large-$n_q$
  asymptotic claims in Theorem 3.1; leading-coefficient normalization in Proposition 3.1;
  subinterval $T$-seminorm integrability, mesh prefactor, and Observations 1–2 in Theorem 3.2;
  Theorem 3.2 order-of-accuracy invocations in Examples 4.1–4.2; and fixed-$n$ quadrature
  blindness / $2n$-anti-periodicity rank collapse in Result 5.1) are documented in
  `## Formalization Notes` alongside concrete counterexamples proved in
  `Papers/arxiv_2110_07173/Counterexamples.lean`, `PadeChebyshevError.lean`, and `Examples.lean`.

## Module Map

### Paper Modules (`Papers/arxiv_2110_07173/`)

| Module | Source Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2110_07173.lean` | Umbrella | Public export of all modules for `arXiv:2110.07173v1`. |
| `Papers/arxiv_2110_07173/ChebyshevApprox.lean` | Section 2 | Transplanted Chebyshev quadrature partial sum `chebIntervalApprox`, upper bound $\mathbb{T}_{d,n}$ (`chebUpperBoundT`), Trefethen–Majidian decay (`thm_coeffbound`), $L^1([a, b])$ error bound (`integral_abs_sub_chebIntervalApprox_le`), and monotonicity and $\frac{2}{3}$-symmetry of $\mathbb{T}_{d,n}$. |
| `Papers/arxiv_2110_07173/PadeChebyshev.lean` | Section 3.1 | Halved-zeroth Chebyshev power series (`chebSeriesSeq`, `pctSeq`), Toeplitz matrices (`pctAMatrix`, `pctTMatrix`, `pctCMatrix`), Cramer–Toeplitz numerator/denominator polynomials (`pctNumPoly`, `pctDenPoly`), Frobenius existence, Baker uniqueness, and unit-disk truncation residual bound (`abs_chebComplexPartialSum_sub_pctEvalC_le`). |
| `Papers/arxiv_2110_07173/PadeChebyshevError.lean` | Section 3.1 | Aliased quadrature tail bound (`sum_abs_pctQuadCoeff_tail_le`), automatic $V_k > 0$ under $\det A_{n_p + 1}^{(n_q)} \ne 0$, Boutroux–Cartan PCT error estimates (`pct_error_estimate_fixed_nu`, `pct_error_estimate`, `abs_chebInterval_sub_pctEvalR_lt`), and coupled large-$n_q$ asymptotics (`tendsto_pct_error_estimate_atTop`, `tendsto_pctDelta_diag_atTop_one`). |
| `Papers/arxiv_2110_07173/PadeChebyshevFlip.lean` | Section 3.2 | Odd-multiple Chebyshev quadrature anti-symmetry (`chebQuadCoeff_odd_mul_self_eq_zero`, `chebQuadCoeff_odd_mul_add_eq`), $2n$-anti-periodicity determinant vanishing (`pctAMatrix_det_eq_zero_of_two_mul_lt`), anti-diagonal `flipMatrix`, Toeplitz kernel bijection (`pct_ker_flip_iff`), and normalized denominator flip identities (`pctDenVec_sub_eq_inv_last_smul_flip`, `pctDenVec_diag_eq_inv_last_smul_flip`). |
| `Papers/arxiv_2110_07173/PiecewisePadeChebyshev.lean` | Section 3.3 | Cell geometry helpers on canonical `IntervalSubdivision`, cellwise PiPCT and Chebyshev evaluators (`pipctEval`, `pichebEval`), global $L^1(\mathcal{I}_{\mathbf{n}_q})$ error bounds (`pipct_error_estimate_explicit`, `pipct_error_estimate`), and uniform-subdivision Boutroux–Cartan scale asymptotics and $O(N^{-(k+1-\nu)})$ convergence rate (`tendsto_pipct_error_estimate_uniform_atTop`). |
| `Papers/arxiv_2110_07173/Examples.lean` | Section 4 | Analytical jump and point-singularity properties of `exampleDisconDegFun` (`discondeg.eq`) and failure of $k = 1$ AC on $[1/5, 1]$; $C^1$ regularity, $k = 2$ AC failure, even-uniform-mesh Toeplitz determinant collapse (`pctAMatrix_det_exampleSmoothC1Fun_uniform_even_eq_zero`), and valid $k = 1$ piecewise Chebyshev $L^1$ bound (`sum_chebIntervalApprox_l1_le_exampleSmoothC1Fun`) for `exampleSmoothC1Fun` ($x |x|$, `SmoothPPC.ex`); plus multi-cell ($N = 2, k = 2$) joint non-vacuity witness `pipctWitnessFun` ($x^7$) with $\mathcal{I}_{\mathbf{n}_q} = [-1, 1]$. |
| `Papers/arxiv_2110_07173/AdaptivePartition.lean` | Section 5 | Unit-circle real-part singularity-indicator equivalence (`exists_delta_unitCircle_norm_eval_lt_iff`), pole-proximity bound (`exists_delta_unitCircle_norm_eval_lt_of_isRoot`), asymptotic indicator characterization (`pct_singularity_indicator_iff_tendsto`), $\epsilon$-badcells (`IsEpsBadCell`), cellwise bisection (`bisectCells`) on `IntervalSubdivision`, adaptive refinement termination in $\le \lfloor (b - a) / \tau \rfloor$ steps (`exists_adaptiveIter_stops_le`, `adaptivePartition`), degree adaptation (`apipctNumDeg`), and APiPCT evaluation and $L^1$ error estimate (`apipctEval`, `apipct_error_estimate`). |
| `Papers/arxiv_2110_07173/Counterexamples.lean` | Non-vacuity & Formalization notes | Single-cell joint non-vacuity witness (`pctWitnessFun = T_6 + T_7`) and the analytical and asymptotic counterexamples cited in `## Formalization Notes`. |

### Reusable `PaperLib` Prerequisites Added

- `PaperLib/Analysis/Complex/BoutrouxCartan.lean` — Boutroux–Cartan minimum-modulus lemma for
  finite complex tuples and polynomials via greedy disk extraction, interval-avoidance lemmas, and
  sharpness witnesses.
- `PaperLib/NumericalAnalysis/Approximation/ChebyshevAliasing/IntervalQuadrature.lean` — affine
  interval transplant `affineIntervalMap` / `affineIntervalInv`, discrete first-kind Chebyshev
  quadrature orthogonality, and odd-multiple aliasing symmetries.
- `PaperLib/NumericalAnalysis/Approximation/ChebyshevAliasing/FoxParker.lean` — uniform
  Chebyshev cosine series convergence, Fox–Parker alternating aliasing expansion, and $L^\infty$,
  $L^1([a, b])$, and Padé-tail reductions.
- `PaperLib/NumericalAnalysis/Approximation/ChebyshevAliasing/TrefethenDecay.lean` —
  almost-everywhere AC Chebyshev derivative recurrence, Trefethen–Majidian decay bounds,
  telescoping rational tail sums `piProd`, and combined quadrature $L^1$ / Padé-tail estimates.
