# When a System of Real Quadratic Equations Has a Solution

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alexander Barvinok** and **Mark Rudelson**, *"When a system of real quadratic equations has a solution"*, `arXiv:2106.08119v2` (October 3, 2021; *Advances in Mathematics* **403** (2022), 108391).

## Source & Attribution

- **Title**: *When a system of real quadratic equations has a solution*
- **Author(s)**: Alexander Barvinok, Mark Rudelson
- **Copyright**: Copyright © 2022 Alexander Barvinok, Mark Rudelson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.08119 (`arXiv:2106.08119v2`, `arXiv:2106.08119`); DOI: https://doi.org/10.1016/j.aim.2022.108391; *Advances in Mathematics* **403** (2022), 108391
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate lemmas, quantitative constants, semidefinite-relaxation reductions, and main theorems across Sections 1–6 of `arXiv:2106.08119v2` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems, isolated inside `namespace Papers.arxiv_2106_08119`.

*(Note on numbering in `arXiv:2106.08119v2`: `\newtheorem{theor}{Theorem}[section]` numbers theorems, lemmas, and remarks within each section, so `` compiles as Theorem 1.1, `` as Theorem 1.2, `` as Remark 1.3, `` as Theorem 2.1, `` as Theorem 2.2, `` as Lemma 3.1, ``–`` as Lemmas 4.1–4.4, and ``–`` as Lemmas 5.1–5.3. Informal expository remarks in Section 1.4 on computational complexity, asymptotic GOE heuristics, and convex-geometry literature are prose commentary rather than formal theorem statements; all algebraic semidefinite-relaxation reductions in Sections 1.2–1.4 are formalized.)*

## Mathematical Summary & Main Declarations

Given symmetric matrices $Q_1, \dots, Q_m \in \mathrm{Sym}_n(\mathbb{R})$ ($m \ge 3$) with associated quadratic forms $q_i(x) = \langle Q_i x, x \rangle$ on $\mathbb{R}^n$:

1. **Inhomogeneous Trace-Target Criterion (`` & ``)**: If $Q_1, \dots, Q_m$ are linearly independent and some (equivalently, every) Frobenius-orthonormal basis $A_1, \dots, A_m$ of $\mathrm{span}(Q_1, \dots, Q_m)$ satisfies
   $$\left\|\sum_{i=1}^m A_i^2\right\|_{\mathrm{op}} \le \frac{\eta}{m}$$
   with $\eta = 10^{-6}$ (`barvinokRudelsonEta`), then the quadratic system $q_i(x) = \mathrm{trace}(Q_i)$ ($i = 1, \dots, m$) admits a solution $x \in \mathbb{R}^n$:
   - `Papers.arxiv_2106_08119.hasQuadSolution_trace_of_exists_orthonormalBasis_le`
   - `Papers.arxiv_2106_08119.hasQuadSolution_trace_of_forall_orthonormalBasis_le`
   - `Papers.arxiv_2106_08119.exists_eta_hasQuadSolution_trace`
   - `Papers.arxiv_2106_08119.exists_eta_hasQuadSolution_trace_of_forall_orthonormalBasis`

2. **Homogeneous Non-Trivial Solution Criterion (`` & ``)**: If $\mathrm{trace}(Q_i) = 0$ for $i = 1, \dots, m$ and some (equivalently, every) Frobenius-orthonormal basis $A_1, \dots, A_m$ of $\mathrm{span}(Q_1, \dots, Q_m)$ satisfies $\left\|\sum_{i=1}^m A_i^2\right\|_{\mathrm{op}} \le \eta / m$ ($\eta = 10^{-6}$), then $q_i(x) = 0$ ($i = 1, \dots, m$) admits a non-zero solution $x \in \mathbb{R}^n \setminus \{0\}$:
   - `Papers.arxiv_2106_08119.hasNonzeroQuadSolution_of_exists_orthonormalBasis_le`
   - `Papers.arxiv_2106_08119.hasNonzeroQuadSolution_of_forall_orthonormalBasis_le`
   - `Papers.arxiv_2106_08119.exists_eta_hasNonzeroQuadSolution`
   - `Papers.arxiv_2106_08119.exists_eta_hasNonzeroQuadSolution_of_forall_orthonormalBasis`

3. **Semidefinite-Relaxation Reductions (``, ``)**: Factoring a positive-definite solution $X = T T^\top \succ 0$ of $\mathrm{trace}(Q_i X) = \alpha_i$ pulls back the system to $\widehat{Q}_i = T^\top Q_i T$ with $\mathrm{trace}(\widehat{Q}_i) = \alpha_i$:
   - `Papers.arxiv_2106_08119.hasQuadSolution_of_psd_relaxation`
   - `Papers.arxiv_2106_08119.hasQuadSolution_of_posDef_relaxation`
   - `Papers.arxiv_2106_08119.hasNonzeroQuadSolution_of_posDef_relaxation`

4. **Fourier Solvability Criteria (``, ``, ``)**: Non-vanishing of the absolutely convergent characteristic integral $\int_{\mathbb{R}^m} \det^{-1/2}(I - i \sum_{j=1}^m t_j Q_j) e^{-i \sum_{j=1}^m \alpha_j t_j}\,dt$ implies solvability via Gaussian quadratic-penalty asymptotics:
   - `Papers.arxiv_2106_08119.gaussian_quad_penalty_eq_fourier_integral`
   - `Papers.arxiv_2106_08119.hasQuadSolution_of_fourier_integral_ne_zero`
   - `Papers.arxiv_2106_08119.hasNonzeroQuadSolution_of_fourier_integral_ne_zero`

## Section-to-Module Mapping

| Source Section (`arXiv:2106.08119v2`) | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| §1.1–1.3 (``) | `Papers/arxiv_2106_08119/Defs.lean` | `quadEval`, `HasQuadSolution`, `HasNonzeroQuadSolution`, `HasPSDRelaxation`, `IsFrobeniusOrthonormalBasis`, subspace invariance of $\sum_i A_i^2$, $m = 3, n = 2$ relaxation-gap witness |
| §1.2–1.4, §3.1, §4.1 | `Papers/arxiv_2106_08119/Relaxation.lean` | Congruence pullbacks (`(1.3)`–`(1.6)`, `(1.7)`), orthonormal-basis equivalences, PSD Frobenius bound (`(4.3)`), Gaussian trace identity $\mathbb{E}\langle Qx, x\rangle = \mathrm{trace}(Q)$ |
| §2, §3.2 (``, ``) | `Papers/arxiv_2106_08119/DetInvSqrt.lean` | Principal inverse square-root determinant branch `detInvSqrt` and complex Gaussian integral formula |
| §2, §3.2–3.3 (``, ``) | `Papers/arxiv_2106_08119/FourierCriterion.lean` | Shifted Gaussian characteristic identity, Lemma 3.1 (``), Theorem 2.1 (``) |
| §2, §3.4 (``) | `Papers/arxiv_2106_08119/HomogeneousCriterion.lean` | Automatic dimension bound $2m < n$ and homogeneous Fourier criterion Theorem 2.2 (``) |
| §4.1–4.2 (``, ``, ``) | `Papers/arxiv_2106_08119/EigenvalueMoments.lean` | Symmetric 4-Schatten norm identities, `(4.1)`–`(4.2)`, `(4.4)`, cubic and quartic spherical moment bounds Lemmas 4.1–4.2 |
| §4.2 (``, ``) | `Papers/arxiv_2106_08119/EigenvalueBounds.lean` | Uniform sphere bounds Lemma 4.3 (``) and spherical 4-Schatten sub-Gaussian concentration Lemma 4.4 (``) |
| §5 (``, ``) | `Papers/arxiv_2106_08119/IntegralBounds.lean` | Radial tail bound on $(5\sqrt{m}, \infty)$ and initial-interval modulus/real-part bounds on $(0, 5\sqrt{m}]$ |
| §5 (``) | `Papers/arxiv_2106_08119/BenchmarkIntegral.lean` | Exact Gamma formula, Stirling lower bound, and Gaussian Mills-ratio tail bound for $\int_0^\infty \tau^{m-1} e^{-\tau^2/4}\,d\tau$ |
| §6 (``–``, ``) | `Papers/arxiv_2106_08119/PolarIntegral.lean` | Polar integration identity on $\mathbb{R}^m$, `barvinokRudelsonEta = 10⁻⁶`, peeling/benchmark positivity bounds, $m = 3$ traceless orthonormal witness |
| §6, §1.3 (``, ``, ``) | `Papers/arxiv_2106_08119/MainResults.lean` | Markov/peeling synthesis `(6.3)`–`(6.7)`, Theorems 1.1 & 1.2 (``, ``), Remark 1.3 (`\eta = 10^{-6}`), PSD relaxation corollaries, joint $m = 3$ witness |

## Shared Prerequisites Added in `PaperLib/`

- `PaperLib/Probability/Distributions/UniformSphereMoments.lean`: parity vanishing, exact Gamma-ratio monomial moments, and fourth/sixth-order Wick–Isserlis coordinate and inner-product moment tensors on the Euclidean unit sphere (`namespace ProbabilityTheory`).
- `PaperLib/Probability/Concentration/UniformSphereExt.lean`: Gautschi chi-mean lower bound, polar Jensen MGF comparison, and sharp $(d - 1)$ sub-Gaussian concentration on the unit sphere for positively $1$-homogeneous Lipschitz observables (`namespace ProbabilityTheory`).
