# Feedback Equivalence and Uniform Ensemble Reachability (`arXiv:2106.00658`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the Lean 4 formalization of `main.tex` (*Feedback equivalence and uniform ensemble reachability*, Michael Schönlein, `arXiv:2106.00658`; staged source without explicit version suffix), several minor typographical slips and omitted hypotheses were identified. In each case below, the intended mathematical theorem holds after a natural local repair, and we provide a compiling Lean 4 counterexample demonstrating why the literal un-repaired expression or proof step requires adjustment.

---

### 1. Theorem 2 Proof (``, `main.tex` lines 1005 & 1021)

- **Observation**: At line 1005, the proof defines parameter-dependent target eigenvalues via $\lambda_l(\theta) = (l + 1) - \gamma^{-1}(\theta)$ for $l = 1, \dots, n$ and $\gamma^{-1}(\theta) \in [0, 1]$. Adjacent arcs share endpoints: $\lambda_1(\gamma(0)) = 2 - 0 = 2 = 3 - 1 = \lambda_2(\gamma(1))$, violating the pairwise spectral disjointness hypothesis `(N2)` of Theorem A (`Dirr–Schönlein`) between $\theta_1 = \gamma(0)$ and $\theta_2 = \gamma(1)$. In addition, line 1021 writes $(A(\theta) - b(\theta) f(\theta), b(\theta))$ instead of $(A(\theta) + b(\theta) f(\theta), b(\theta))$ as stated in Theorem 2 (a sign convention flip absorbed by replacing $f$ with $-f$).
- **Formalization & Counterexample**:
  - Counterexample: `Papers.arxiv_2106_00658.thm2_proof_eigenvalue_overlap_counterexample` (`FeedbackEnsemble.lean`) verifies that for $n = 2$, the companion matrices of $\prod_{l=1}^2 (X - \lambda_l(t))$ at $t = 0$ and $t = 1$ share the eigenvalue $2 \in \mathbb{C}$.
  - Repair: `eigArc` (`FeedbackEnsemble.lean`) spaces the arcs on disjoint compact subintervals $[2j + 1,\, 2j + 3/2] \subset (0, \infty)$, proving Theorem 2 (`ackermann_ensemble_of_isJordanArc`) verbatim as stated.

---

### 2. Theorem 3 Proof (``, `main.tex` line 1077)

- **Observation**: Given Kronecker indices $\kappa = (\kappa_1, \dots, \kappa_m)$ with $\sum_{j=1}^m \kappa_j = n$ and companion matrix $\tilde{A}(\theta) = C(p_\theta)$, line 1077 defines columns of $\tilde{B}$ sequentially as $e_1, e_{\kappa_1 + 1}, e_{\kappa_1 + \kappa_2 + 1}, \dots$. Two corner cases arise:
  1. Theorem 3 does not exclude $\kappa_j = 0$ (allowed by Definition `eq:list-kronecker`), where placing a nonzero standard basis vector in column $j$ gives $\kappa_j(\tilde{A}, \tilde{B}) \ge 1 \ne 0$.
  2. Even when every $\kappa_j > 0$, placing the *last* block column at $e_{n - \kappa_m + 1}$ when $\kappa_m < \max_j \kappa_j$ causes $\tilde{A}^{\kappa_m}$ applied to that column to hit $e_n$ and wrap into the companion matrix's last row at degree $\kappa_m < \kappa_1$, creating pivots in earlier rows before column $1$ reaches them. For example, for $\kappa = (3, 1)$ ($n = 4$) and $p = (X-1)(X-2)(X-3)(X-4)$, $\tilde{B} = [e_1, e_4]$ yields $\kappa(\tilde{A}, \tilde{B}) = (2, 2) \ne (3, 1)$.
- **Formalization & Counterexamples**:
  - Counterexamples: `thm3_proof_Btilde_kappa_zero_counterexample` ($\kappa = (0, 2)$) and `thm3_proof_Btilde_order_counterexample` ($\kappa = (3, 1)$) in `FeedbackEnsemble.lean`.
  - Repair: Zero-index columns of $\tilde{B}$ are set to $0$, a maximizing column $j_{\mathrm{last}} \in \arg\max_j \kappa_j$ is placed in the final companion segment $\{n - \kappa_{j_{\mathrm{last}}}, \dots, n - 1\}$ so wrap-around occurs only at degree $\max_j \kappa_j$ after all non-maximal blocks have terminated, and Theorem 3 (`multi_uer_restrictedFeedback_of_isJordanArc`) holds verbatim for all constant Kronecker tuples summing to $n$.

---

### 3. Example 1(a) & 1(b) (``, `main.tex` lines 1236, 1248, 1337–1338)

- **Observation**:
  1. In Example 1(a) (lines 1236 and 1248), the displayed columns $A_1(\theta)^2 b_1$ and $A_1(\theta)^3 b_1$ omit the entries $-2\theta^2$ (second row of $A_1^2 b_1$, first row of $A_1^3 b_1$) and $4\theta^3$ (fourth row of $A_1^3 b_1$) coming from the $(2, 1)$ entry $2\theta^2$ of $A_1(\theta)$. Because $b_1 = e_2$ and $A_1 b_1 = e_1 - 2\theta e_4$ already span those directions, the resulting Hermite, Kronecker, and controllability indices in Example 1(a) are unchanged.
  2. In Example 1(b) (lines 1337–1338), the two cases of the piecewise formula for the Kronecker list $\kappa(A_2(\theta), B_2)$ are transposed: when $\theta^2 = 1/2$, $A_2(\theta) b_2 = e_2 = b_1$ is linearly dependent on $b_1$ so the pivots are $\{b_1, b_2, A_2 b_1, A_2^2 b_1\}$ giving $\kappa = (3, 1)$, whereas when $\theta^2 \ne 1/2$, $\{b_1, b_2, A_2 b_1, A_2 b_2\}$ has determinant $-2(\theta^2 - 1/2) \ne 0$ giving $\kappa = (2, 2)$.
- **Formalization & Counterexample**:
  - Exact columns and indices: `ex1_kalman_cols₁`, `kroneckerIndices_ex1₁`, `hermiteIndices_ex1₁`, `controllabilityIndices_ex1₁`, `ex1_kalman_cols₂`, `hermiteIndices_ex1₂`, `kroneckerIndices_ex1₂`, and `controllabilityIndices_ex1₂` (`HermiteKroneckerExample.lean`).
  - Counterexample to the swapped piecewise cases in 1(b): `ex1b_paper_formula_counterexample` (`HermiteKroneckerExample.lean`) at $\theta = 0$ and $\theta = \sqrt{1/2} \in [-1, 1]$.

---

### 4. Proposition 1 & Lemma 2(ii), (iv) (``, ``, `main.tex` lines 1383–1394, 1415–1418)

- **Observation**:
  1. Proposition 1 (lines 1383–1385) assumes $g \in C^1(\mathbf{P})$ ($\mathbf{P} = [-\theta^*, \theta^*]$, $\theta^* > 0$) is zero-free and strictly monotone, sets $k^* := \max_{\theta \in \mathbf{P}} \frac{2\theta}{g'(\theta)}$, and its proof (lines 1387–1394) concludes that for all $k > k^*$ the derivative $h_k'(\theta) := k g'(\theta) - 2\theta > 0$ makes $h_k(\theta) := k g(\theta) - \theta^2$ injective on $\mathbf{P}$. Lemma 2(iv) (line 1417) likewise asserts that any continuously differentiable, strictly monotone function $f$ on a compact interval $I$ has a Lipschitz inverse with constant $(\min_{x \in I} |f'(x)|)^{-1}$. However, strict monotonicity of a $C^1$ function does not prevent vanishing derivatives: for $g(\theta) = (\theta - 1/2)^3 + 10$ on $\mathbf{P} = [-1, 1]$, $g$ is $C^\infty$, strictly positive, and strictly increasing, yet $g'(1/2) = 0$ makes $\frac{2\theta}{g'(\theta)}$ unbounded near $\theta = 1/2$ and gives $h_k'(1/2) = -1 < 0$ for *every* $k \in \mathbb{R}$, so $h_k$ fails to be injective on $[-1, 1]$ and $(A_k, b_g)$ fails spectral disjointness `(N2)` and uniform ensemble reachability for arbitrarily large gains $k$. Similarly, $f(x) = x^3$ on $[-1, 1]$ is $C^\infty$ and strictly increasing yet $f^{-1}(y) = y^{1/3}$ is not Lipschitz on $[-1, 1]$. Conversely, requiring $\forall \theta \in \mathbf{P},\; g'(\theta) \ne 0$ implies strict monotonicity automatically on $\mathbf{P}$ by the intermediate value theorem.
  2. In Lemma 2(ii) (line 1415), $L_f > 0$ and $L_g > 0$ do not imply strict positivity $L_f M_g + L_g M_f > 0$ when $f \equiv 0$ and $g \equiv 0$ ($M_f = M_g = 0$); `lipschitz_mul_Icc` states the product bound using `NNReal` Lipschitz constants (allowing $0$) and `lipschitz_mul_Icc_pos` adds explicit non-identically-zero hypotheses when strict positivity is desired.
- **Formalization & Counterexamples**:
  - Counterexamples: `prop1_strictMono_deriv_zero_counterexample` ($g(\theta) = (\theta - 1/2)^3 + 10$ on $[-1, 1]$), `lemma2_ii_zero_counterexample` ($f = g = 0$), and `lemma2_iv_cubic_counterexample` ($x \mapsto x^3$ on $[-1, 1]$) in `HarmonicOscillator.lean`.
  - Amended statements: `harmonicOscillator_uer_of_gt`, `harmonicOscillator_uer_of_lt`, and `lipschitz_invFunOn_Icc` (`HarmonicOscillator.lean`) require non-vanishing derivative on the compact interval.

---

### 5. Proposition 2 (``, `main.tex` lines 1447–1515)

- **Observation**:
  1. **Leading prefactor $\frac{1}{g(-\theta^*)}$ vs. $M_g := \max_{\theta \in \mathbf{P}} |g(\theta)|$ (and sign of $g$)**: For $k > k^* := \max\{\frac{\theta^*}{\min_{\theta \in \mathbf{P}} |g(\theta)|},\, \max_{\theta \in \mathbf{P}} \frac{2\theta}{g'(\theta)}\}$ and $n \ge 3$, the displayed bound in Proposition 2 (line 1455, derived at lines 1477 and 1507–1512) carries the leading prefactor $\frac{1}{g(-\theta^*)}$. At line 1468, $T(\theta)^{-1} = \frac{1}{g(\theta)} \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, so $T(\theta) = g(\theta) \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ and recovering $p_n(A_k(\theta)) b_g(\theta) - f(\theta) = T(\theta)\bigl(p_n(T(\theta)^{-1} A_k(\theta) T(\theta)) T(\theta)^{-1} b_g(\theta) - T(\theta)^{-1} f(\theta)\bigr)$ multiplies the transformed Bernstein approximation error by $\|T(\theta)\|_\infty = |g(\theta)| \le M_g := \max_{\theta \in \mathbf{P}} |g(\theta)|$ rather than dividing by $g(-\theta^*)$. Two concrete failures result:
     - When $g < 0$ on $\mathbf{P}$ (permitted by Proposition 1), $\frac{1}{g(-\theta^*)} < 0$ makes the printed right-hand side strictly negative while $\|p_n(A_k) b_g - f\|_\infty \ge 0$. Taking $\theta^* = 1$, $\mathbf{P} = [-1, 1]$, $g(\theta) = \theta - 10$, $k = 3 > k^* = 2$, $n = 3$, and $f(\theta) = (1, 0)^\top$ satisfies every hypothesis while the printed right-hand side is strictly negative.
     - Even when $g > 0$ is strictly increasing on $\mathbf{P}$, taking $\theta^* = 1$, $\mathbf{P} = [-1, 1]$, $g(\theta) = 10000 + \theta > 0$, $k = 3 > k^* = 2$, $n = 3$ (polynomial degree bound $2n + 1 = 7$), and $f(\theta) = (T_8(\theta), 0)^\top$ (where $T_8$ is the degree-$8$ Chebyshev polynomial with $\|f\|_\infty = 1$ and $L_f = 3264$), the factor $\frac{1}{g(-1)} = \frac{1}{9999}$ makes the printed right-hand side strictly less than $1$, whereas for every polynomial $p \in \mathbb{R}[X]$ of degree $\le 7$, the first coordinate of $p(A_3(\theta)) b_g(\theta)$ is a polynomial in $\theta$ of degree $\le 7$ and therefore incurs uniform error $\ge 1$ against $T_8$ on $[-1, 1]$ by Chebyshev equioscillation across the $9$ alternating extrema.
  2. **Unneeded positivity of $h_k(\theta)$**: Line 1463 asserts $h_k(\theta) = k g(\theta) - \theta^2 > 0$ from $k > \theta^* / \min |g|$ (which also need not hold when $\theta^* > 1$ or $g < 0$), whereas rescaling Bernstein polynomials directly onto the compact interval $h_k(\mathbf{P})$ of length $k\, c_{g,\mathbf{P}}$ ($c_{g,\mathbf{P}} = |g(\theta^*) - g(-\theta^*)|$) requires only $h_k'(\theta) = k g'(\theta) - 2\theta > 0$, i.e., $k > \max_{\theta \in \mathbf{P}} \frac{2\theta}{g'(\theta)}$.
- **Formalization & Counterexamples**:
  - Counterexamples: `prop2_neg_g_counterexample` ($g(\theta) = \theta - 10 < 0$ at $k = 3, n = 3$), `prop2_large_pos_g_counterexample` ($g(\theta) = 10000 + \theta > 0$ with $f = (T_8, 0)^\top$ at $k = 3, n = 3$, degree $\le 7$), and `harmonicOscillator_not_uer_zero_gain` ($k = 0$) in `HarmonicOscillator.lean`.
  - Amended statements: `harmonicOscillator_bernstein_error_estimate` (for all $k > \max_{\theta \in \mathbf{P}} \frac{2\theta}{g'(\theta)}$) and `harmonicOscillator_bernstein_error_estimate_of_gt_max` (for $k > k^*$) in `HarmonicOscillator.lean` establish both the sharp pure-Lipschitz bound $M_g \frac{k\, c_{g,\mathbf{P}}}{2 m_{h'}} \bigl(\frac{M_f L_g}{m_g^2} + \frac{L_f}{m_g}\bigr) \sqrt{\frac{\log n}{n}}$ and the repaired paper bound replacing $\frac{1}{g(-\theta^*)}$ by $M_g$.

## Source & Attribution

- **Title**: *Feedback equivalence and uniform ensemble reachability*
- **Author**: Michael Schönlein
- **Venue**: *Linear Algebra and its Applications* (published August 2022), DOI: [https://doi.org/10.1016/j.laa.2022.03.026](https://doi.org/10.1016/j.laa.2022.03.026)
- **arXiv**: `arXiv:2106.00658v1` ([https://arxiv.org/abs/2106.00658](https://arxiv.org/abs/2106.00658); staged source in `main.tex` without explicit `vN` tag in `NOTICE`)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Adaptation notice**: Adapted (AI-generated Lean 4 formalization) from the source paper above. Original paper copyright (c) 2022 the author(s), provided without warranties under CC BY 4.0. Mathematical statements and proofs have been translated and formalized in Lean 4 (with minor repairs to typographical and missing-hypothesis errata documented in `## Formalization Notes`); no endorsement by the original author is implied.

## Reusable Mathematical Foundations (`PaperLib/`)

To state all results on canonical shared carriers and prove the cited external theorems from first principles, this formalization builds on the following paper-independent `PaperLib` modules:

- `PaperLib.Topology.Path.PlanarArc`: Planar Jordan arcs (`Complex.IsJordanArc`), topological characterization `K ≃ₜ unitInterval`, connected-complement proof via Tietze extension, and Mergelyan polynomial approximation on pairwise disjoint planar Jordan arcs.
- `PaperLib.Analysis.Complex.SimpleRootPaths`: Continuous eigenvalue path tracking (`exists_continuous_eigenvalues_disjoint_*`) for continuous matrix families with simple spectra over `[0, 1]` and planar Jordan arcs.
- `PaperLib.Analysis.Calculus.IntervalLipschitz`: Compact-interval Lipschitz calculus for compositions, products, reciprocals, and strict-derivative inverses, together with rescaled Bernstein polynomial quantitative `O((log d / d)^{1/2})` uniform approximation rates.
- `PaperLib.Optimization.Control.Controllability.Ackermann`: Continuous matrix inversion and moving-basis linear solves over topological fields, plus single-input Ackermann pole-placement formula and its continuity.
- `PaperLib.Optimization.Control.Controllability.KroneckerIndices`: Greedy degree-first (`kroneckerIndices`) and input-first (`hermiteIndices`) pivot extraction, basis matrices, invariance of Kronecker indices under upper-triangular input transformations, and Brunovsky block matrices (`brunovskyBlocksA`, `brunovskyBlocksB`).
- `PaperLib.Optimization.Control.EnsembleReachability.Basic`: Continuous (`L^1`/`L^p`/smooth), discrete, and polynomial forced responses and uniform ensemble reachability predicates (`IsContinuousUniformEnsembleReachable`, `IsContinuousUniformEnsembleReachableAt`, `IsDiscreteUniformEnsembleReachable`, `IsPolynomialEnsembleReachable`).
- `PaperLib.Optimization.Control.EnsembleReachability.UniformEquivalence`: Full equivalence (`TFAE`) of polynomial, discrete, fixed-horizon, and variable-horizon continuous uniform ensemble reachability on compact parameter spaces, plus necessity of pointwise controllability and spectral disjointness (`m = 1`).
- `PaperLib.Optimization.Control.EnsembleReachability.DirrSchonlein`: Complete proof of the Dirr–Schönlein uniform ensemble reachability theorem (under pointwise controllability, pairwise disjoint spectra, simple eigenvalues, and constant Hermite indices) over planar Jordan arcs and compact real intervals.

## Paper Module & Theorem Guide

| Paper Item (`main.tex`) | Module | Primary Declarations (`Papers.arxiv_2106_00658`) |
|:--- |:--- |:--- |
| Sec. 2: Full & restricted feedback groups, intertwining equations, invariance | `RestrictedFeedback.lean` | `IsFullFeedback`, `IsRestrictedFeedback`, `FullFeedback`, `RestrictedFeedback`, `FullFeedbackEquiv`, `RestrictedFeedbackEquiv`, `fullFeedbackEquiv_iff_eq`, `restrictedFeedbackEquiv_iff_eq`, `kroneckerIndices_smul_restrictedFeedback`, `isControllable_smul_fullFeedback_iff` |
| Lemma 1 (``, lines 468–474) | `RestrictedFeedback.lean` | `continuousMapInv`, `continuousCoords`, `continuous_inv_of_isJordanArc`, `continuous_solve_of_isJordanArc` |
| Theorem 1 (``, lines 493–697): Parameter-dependent Brunovsky canonical form | `Brunovsky.lean` | `brunovskyBlockA`, `brunovskyBlockB`, `restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq`, `restrictedFeedbackEquiv_brunovskyBlock_of_isJordanArc`, `restrictedFeedbackEquiv_brunovskyBlock_of_isControllable` |
| Theorem 2 (``, lines 989–1031): Single-input continuous Ackermann ensemble stabilization | `FeedbackEnsemble.lean` | `eigArc`, `ackermann_ensemble_vec_of_homeomorph_unitInterval`, `ackermann_ensemble_of_homeomorph_unitInterval`, `ackermann_ensemble_vec_of_isJordanArc`, `ackermann_ensemble_of_isJordanArc` |
| Theorem 3 (``, lines 1039–1164): Multi-input restricted feedback UER under constant Kronecker indices | `FeedbackEnsemble.lean` | `multi_uer_restrictedFeedback_of_homeomorph_unitInterval`, `multi_uer_restrictedFeedback_of_isJordanArc` |
| Sec. 4 Controllability indices & Remark 1 (lines 1168–1177): Full-feedback canonical form & UER under constant controllability indices | `ControllabilityIndices.lean` | `controllabilityIndices`, `controllabilityIndices_smul_fullFeedback`, `controllabilityIndices_eq_mergeSort_kroneckerIndices`, `controllabilityIndices_pos_of_forall_pos`, `fullFeedbackEquiv_brunovskyBlock_of_controllabilityIndices_eq_isJordanArc`, `multi_uer_fullFeedback_of_isJordanArc` |
| Example 1(a)–(b) (``, lines 1188–1342) & Remark 1 strictness witness | `HermiteKroneckerExample.lean` | `remark1_strict_extension_witness`, `ex1A₁`, `ex1B₁`, `ex1_kalman_cols₁`, `kroneckerIndices_ex1₁`, `hermiteIndices_ex1₁`, `controllabilityIndices_ex1₁`, `ex1A₂`, `ex1B₂`, `ex1_kalman_cols₂`, `hermiteIndices_ex1₂`, `kroneckerIndices_ex1₂`, `controllabilityIndices_ex1₂` |
| Proposition 1 (``, lines 1383–1394, 1408): Feedback gain criterion for harmonic oscillator UER | `HarmonicOscillator.lean` | `harmonicOscillatorA`, `harmonicOscillatorB`, `harmonicOscillator_firstOrder_iff`, `harmonicOscillator_isControllable_iff`, `harmonicOscillator_uer_of_gt`, `harmonicOscillator_uer_of_lt`, `harmonicOscillator_not_uer_zero_gain` |
| Lemma 2 (``, lines 1411–1419): Compact-interval Lipschitz rules | `HarmonicOscillator.lean` | `lipschitz_comp_Icc`, `lipschitz_mul_Icc`, `lipschitz_inv_Icc`, `lipschitz_invFunOn_Icc` |
| Proposition 2 (``, lines 1447–1515): Quantitative Bernstein polynomial control rate | `HarmonicOscillator.lean` | `harmonicOscillator_bernstein_error_estimate`, `harmonicOscillator_bernstein_error_estimate_of_gt_max` |

See `## Formalization Notes` for collegiate notes on formalization notes and pointers to the compiling Lean counterexample theorems.
