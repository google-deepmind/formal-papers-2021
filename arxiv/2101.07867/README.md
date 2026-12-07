# Approximating the Identity of Convolution with Random Mean and Random Variance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hugo Aimar and Ivana Gómez, *"Approximating the identity of convolution with random mean and random variance"*, `arXiv:2101.07867v1` (2021; published in *Journal of Mathematical Analysis and Applications*, 2022).

## Formalization Notes

Mathematical discrepancy notes and adjusted formulations encountered while formalizing Hugo Aimar and Ivana Gómez, *"Approximating the identity of convolution with random mean and random variance"*, `arXiv:2101.07867v1` (2021; published in *Journal of Mathematical Analysis and Applications*, 2022, DOI `10.1016/j.jmaa.2021.125701`), relative to `main.tex`.

Both items below occur in intermediate proof-step inequalities; every numbered proposition, theorem, and corollary statement in the source paper holds as stated. All counterexamples and amended bounds are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataExamples.lean`](Papers/arxiv_2101_07867/ErrataExamples.lean).

---

### 1. Unscaled Kernel Bound in the Proof of Theorem 3.5 (`main.tex`, line 386)

- **Location**: Theorem 3.5 (`main.tex`, line 386).
- **Source proof claim**: Under $\varphi(\rho) = \mathbf{1}_{(0, 1)}(\rho)$, $\operatorname{supp} \Pi_1 \subset [0, \alpha] \times \overline{B}(0, \beta)$, and $d\Pi_1(s, y) = \gamma(s, y)\,ds\,dy$ with $\gamma \in L^1(\mathbb{R}^+, L^\infty(\mathbb{R}^n))$, the proof first estimates $K_1(x) \le V_n \lVert \gamma \rVert_{L^1(\mathbb{R}^+, L^\infty(\mathbb{R}^n))}$ and then writes
  $$K_1(x) \le \lVert \gamma \rVert_{L^1(\mathbb{R}^+, L^\infty(\mathbb{R}^n))} \, \mathcal{X}_{(0, \alpha+\beta)}(\lvert x \rvert).$$
- **Note**:
  1. The unit-ball volume factor $V_n$ is dropped from the constant on the right-hand side.
  2. Writing $\mathcal{X}_{(0, \alpha+\beta)}(\lvert x \rvert)$ omits $x = 0$, where $\mathcal{X}_{(0, \alpha+\beta)}(\lvert 0 \rvert) = 0$ even though $K_1(0)$ can be strictly positive.
- **Lean counterexample** ([`erratum1_counterexample`](Papers/arxiv_2101_07867/ErrataExamples.lean)): Take $n = 1$, $\alpha = \beta = 1$, $\varphi = \mathbf{1}_{(0, 1)}$, and the joint probability density
  $$\gamma_1(s, y) = \frac{1}{2}\mathbf{1}_{[0, 1] \times [-1, 1]}(s, y), \qquad g_1(s) = \frac{1}{2}\mathbf{1}_{[0, 1]}(s).$$
  Then $\Pi_1 = \gamma_1\,ds\,dy$ is a probability measure with $\operatorname{supp} \Pi_1 \subseteq [0, 1] \times \overline{B}(0, 1)$ and $\int_0^\infty g_1(s)\,ds = 1/2$, while:
  - $K_1(0) \ge 1 > 0 = \frac{1}{2}\mathbf{1}_{(0, 2)}(\lvert 0 \rvert)$, and
  - at $x_0 = 1/4$ (where $0 < \lvert x_0 \rvert < 2$), $K_1(x_0) \ge 3/4 > 1/2 = \frac{1}{2}\mathbf{1}_{(0, 2)}(\lvert x_0 \rvert)$.
- **Adjusted formulation** ([`erratum1_repair`](Papers/arxiv_2101_07867/ErrataExamples.lean), proved via `averagedKernelENNReal_selfSimilar_base_bound` in [`JointDistributionBounds.lean`](Papers/arxiv_2101_07867/JointDistributionBounds.lean)): For every $n \ge 1$, $\alpha, \beta > 0$, measurable $\gamma \ge 0$ supported in $[0, \alpha] \times \overline{B}(0, \beta)$ with $\gamma(s, y) \le g(s)$ and $g \in L^1((0, \infty))$, and every $u \in \mathbb{R}^n$,
  $$K_1(u) \le V_n \left(\int_0^\infty g(s)\,ds\right) \mathbf{1}_{B(0, \alpha + \beta)}(u).$$
  This bound suffices verbatim for Theorem 3.5 (`randomMaximalOperator_le_maximalFunction_selfSimilar` and `weakTypeOneOne_randomMaximalOperator_selfSimilar_indicator`).

---

### 2. Omitted Geometric Factor in the Dyadic Series Comparison of Theorem 3.8 (`main.tex`, line 460)

- **Location**: Theorem 3.8 (`main.tex`, line 460).
- **Source proof claim**: For a bounded, nonnegative, nonincreasing profile $\varphi : \mathbb{R}^+ \to \mathbb{R}^+ \cup \{0\}$ with $\int_{\mathbb{R}^n} \lvert x \rvert^n \varphi(\lvert x \rvert)\,dx < \infty$, the proof bounds the dyadic sum by
  $$\sum_{l \ge 1} \varphi(2^{l-1}) 2^{nl} (2^l + 1)^n \le \varphi(1) 2^n 6^n + \sum_{l \ge 0} \varphi(2^{l+1}) 2^{2ln}.$$
- **Note**: Shifting $l \mapsto l + 2$ yields terms $\varphi(2^{l+1}) 2^{n(l+2)} (2^{l+2} + 1)^n \le 20^n \varphi(2^{l+1}) 2^{2ln}$ rather than $1 \cdot \varphi(2^{l+1}) 2^{2ln}$ (and the $l = 1$ term is $\varphi(1) 2^n 3^n = \varphi(1) 6^n$). Without the $20^n$ factor on the tail series, the inequality fails even in dimension $n = 1$.
- **Lean counterexamples** ([`erratum2_counterexample`](Papers/arxiv_2101_07867/ErrataExamples.lean) and [`erratum2_normalized_counterexample`](Papers/arxiv_2101_07867/ErrataExamples.lean)):
  - Take $n = 1$ and $\varphi = \mathbf{1}_{(0, 4]}$, which is measurable, nonnegative, bounded, nonincreasing on $(0, \infty)$, and has finite first moment $\int_{\mathbb{R}} \lvert x \rvert \varphi(\lvert x \rvert)\,dx < \infty$. Direct evaluation gives
    $$\sum_{k=0}^\infty \varphi(2^k) 2^{k+1}(2^{k+1}+1) = 1\cdot 2\cdot 3 + 1\cdot 4\cdot 5 + 1\cdot 8\cdot 9 = 98,$$
    whereas
    $$\varphi(1) \cdot 2^1 \cdot 6^1 + \sum_{l=0}^\infty \varphi(2^{l+1}) 2^{2l} = 12 + 1 + 4 = 17 < 98.$$
  - Taking the rescaled profile $\varphi_1 = \frac{1}{8}\mathbf{1}_{(0, 4]}$ additionally satisfies Section 2's standing normalization $\omega_1 \int_0^\infty \varphi_1(\rho)\,d\rho = 1$ (`IsNormalizedRadialProfile 1`), yielding $49/4 > 17/8$.
- **Adjusted formulation** ([`erratum2_repair`](Papers/arxiv_2101_07867/ErrataExamples.lean) and `dyadic_tail_summable_and_bound` in [`NonincreasingProfileBounds.lean`](Papers/arxiv_2101_07867/NonincreasingProfileBounds.lean)): For every $n \ge 1$ and every nonnegative nonincreasing $\varphi$ on $(0, \infty)$ with $\int_{\mathbb{R}^n} \lvert x \rvert^n \varphi(\lvert x \rvert)\,dx < \infty$, both series converge and satisfy
  $$\sum_{k=0}^\infty \varphi(2^k) 2^{n(k+1)} (2^{k+1} + 1)^n \le \varphi(1) 6^n + 20^n \sum_{l=0}^\infty \varphi(2^{l+1}) 2^{2ln} \le \varphi(1) 6^n + 20^n \int_0^\infty \rho^{2n-1} \varphi(\rho)\,d\rho < \infty.$$

---

### Minor Typographical & Presentation Notes (Statements Unaffected)

1. **Proposition 3.1(b) (`main.tex`, line 284)**: The integrand is printed as $\psi(t) = \int_{\mathbb{R}^+} \frac{1}{s^n}\psi(\frac{t}{s})\,d\nu_j(s)$, where the outer kernel for stage $j$ is $\psi_j$ and the integrand profile is $\varphi$. The formalization evaluates `K_j` directly using `φ` in `averagedKernelENNReal_eq_radial_of_mean_zero` and `averagedKernel_eq_radial_of_mean_zero`.
2. **Theorem 3.2 (`main.tex`, line 311)**: The display prints $\sup_{j \ge 0} m_j(\lvert f \rvert)(x)$ while the accompanying hypotheses (`main.tex` lines 306 and 309) specify $j \in \mathbb{Z}^+$. The formalization defines `randomMaximalOperator` over $j \ge 1$ uniformly across Section 2 and Section 3.
3. **Theorem 3.6 and Theorem 3.8 (`main.tex`, lines 391 and 427)**: Theorem 3.6 uses the open spatial ball $B(0, r_j)$ whereas Theorem 3.8 uses the closed ball $\overline{B}(0, r_j)$; both formal statements follow the exact support hypothesis in the source.

## Source & Attribution

- **Title**: *Approximating the identity of convolution with random mean and random variance*
- **Author(s)**: Hugo Aimar, Ivana Gómez
- **Copyright**: Copyright © 2021 Hugo Aimar, Ivana Gómez (arXiv preprint retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07867 (`arXiv:2101.07867v1`, submitted 2021-01-19); published in *Journal of Mathematical Analysis and Applications* (2022), DOI: https://doi.org/10.1016/j.jmaa.2021.125701
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, intermediate lemmas, propositions, theorems, and corollaries of Sections 1–3 of `main.tex`, including full Lean proofs of both cited theorems of Felipe Zó (1976, Theorem 2 via Calderón–Zygmund decomposition and Theorem 4 via Baire category).
- **Proof-step formalization notes**: The source theorem statements are true as stated. Two intermediate proof-step inequalities in `main.tex` (line 386 in the proof of Theorem 3.5 and line 460 in the proof of Theorem 3.8) omit scalar factors; both are shown not to hold as stated via counterexample and replaced by sharp amended bounds in [`ErrataExamples.lean`](Papers/arxiv_2101_07867/ErrataExamples.lean) and `## Formalization Notes`.
- **Minor notation alignment**: In Theorem 3.2 (`main.tex`, line 311), the displayed maximal operator prints `j ≥ 0` whereas the surrounding text (`main.tex` lines 306, 309) specifies `j ∈ ℤ⁺`; the formalization consistently takes the supremum over `j ≥ 1`. In Proposition 3.1(b) (`main.tex`, line 284), the radial profile is written `ψ` inside the integrand where `φ` is intended; the formalization uses `φ`.

## Canonical Carriers Reused

All definitions and theorems are stated on canonical `Mathlib` and `TauCeti` types:
- `EuclideanSpace ℝ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `MeasureTheory.Measure.toSphere`, `MeasureTheory.integral_fun_norm_addHaar`, `MeasureTheory.Measure.toSphere_real_apply_univ` (`Mathlib.MeasureTheory.Constructions.HaarToSphere`)
- `MeasureTheory.ProbabilityMeasure`, `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto` (`Mathlib.MeasureTheory.Measure.ProbabilityMeasure`)
- `BoundedContinuousFunction` (`→ᵇ`, `Mathlib.Topology.ContinuousMap.Bounded.Basic`)
- `TauCeti.maximalFunction`, `TauCeti.mul_measure_lt_maximalFunction_le`, `TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction` (`TauCeti.MeasureTheory.Integral.MaximalFunction`)
- `TauCeti.calderonZygmundCubes`, `TauCeti.calderonZygmundGood`, `TauCeti.calderonZygmundBad` (`TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition`)
- `TauCeti.dyadicCube` (`TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean`)

## Module Map

| File | Contents |
|:--- |:--- |
| [`../arxiv-2101.07867.lean`](Papers/arxiv_2101_07867/) | Top-level re-export of all paper modules |
| [`Defs.lean`](Papers/arxiv_2101_07867/Defs.lean) | Radial profiles, laws (`scaleLaw`, `meanLaw`, `jointLaw`), operators (`meanOperator`, `averagedKernel`, `randomMaximalOperator`), `IsWeakTypeOneOne`, polar/dilation APIs |
| [`PointwiseConvergence.lean`](Papers/arxiv_2101_07867/PointwiseConvergence.lean) | Proposition 2.1, Lemma 2.2, and Theorem 2.3 (pointwise convergence on `C_b(ℝⁿ)` and a.e. on `L¹(ℝⁿ)`) |
| [`MaximalKernelOperator.lean`](Papers/arxiv_2101_07867/MaximalKernelOperator.lean) | Proposition 3.1 (a)–(d) and Zó's 1976 weak type `(1, 1)` maximal convolution theorem |
| [`RandomVarianceBounds.lean`](Papers/arxiv_2101_07867/RandomVarianceBounds.lean) | Theorems 3.2 and 3.3 (random variance only, with and without self-similarity) |
| [`RandomMeanCounterexample.lean`](Papers/arxiv_2101_07867/RandomMeanCounterexample.lean) | Theorem 3.4 (Zó's 1976 Theorem 4 a.e. `limsup = ∞` divergence counterexample in `ℝ¹`) |
| [`JointDistributionBounds.lean`](Papers/arxiv_2101_07867/JointDistributionBounds.lean) | Theorems 3.5, 3.6, and Corollary 3.7 (joint density bounds via Hardy–Littlewood domination) |
| [`NonincreasingProfileBounds.lean`](Papers/arxiv_2101_07867/NonincreasingProfileBounds.lean) | Theorem 3.8 (dyadic decomposition for bounded nonincreasing finite-moment profiles) |
| [`ErrataExamples.lean`](Papers/arxiv_2101_07867/ErrataExamples.lean) | Compiling counterexamples and adjusted formulations for `main.tex` lines 386 and 460 |
| [`NonVacuity.lean`](Papers/arxiv_2101_07867/NonVacuity.lean) | Explicit continuous-space probability examples in `ℝ²` and `ℝ¹` |

## Formalization Map

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2 standing operators (`m_j`, `K_j`, `𝓜`, weak type `(1, 1)`) | `scaleLaw`, `meanLaw`, `jointLaw`, `meanOperatorENNReal`, `meanOperator`, `averagedKernelENNReal`, `averagedKernel`, `randomMaximalOperator`, `IsWeakTypeOneOne` |
| Proposition 2.1 (lines 180–186) | `meanOperator_tendsto_of_continuous_bounded` |
| Lemma 2.2 (lines 198–204) | `tendsto_scaleLaw_dirac_of_dense_Ioc`, `tendsto_jointLaw_dirac_of_tendsto_scaleLaw`, `tendsto_jointLaw_dirac_of_dense_Ioc` |
| Theorem 2.3 (lines 242–248) | `ae_tendsto_meanOperator_of_weakTypeOneOne` |
| Proposition 3.1(a)–(d) (lines 277–288) | `meanOperatorENNReal_eq_lintegral_averagedKernel`, `meanOperator_eq_integral_averagedKernel`, `averagedKernelENNReal_eq_radial_of_mean_zero`, `averagedKernel_eq_radial_of_mean_zero`, `meanOperatorENNReal_eq_lintegral_meanLaw_of_scale_zero`, `meanOperator_eq_integral_meanLaw_of_scale_zero`, `averagedKernelENNReal_selfSimilar`, `averagedKernel_selfSimilar` |
| Zó (1976) Theorem 2 (line 303) | `zo_maximalConvolution_weakTypeOneOne` |
| Theorem 3.2 (lines 308–314) | `weakTypeOneOne_randomMaximalOperator_selfSimilar` |
| Theorem 3.3 (lines 335–337) | `weakTypeOneOne_randomMaximalOperator_noSelfSimilarity` |
| Theorem 3.4 (lines 367–373) | `exists_integrable_limsup_eq_top`, `exists_integrable_meanLaw_limsup_eq_top` |
| Theorem 3.5 (lines 375–377) | `randomMaximalOperator_le_maximalFunction_selfSimilar`, `weakTypeOneOne_randomMaximalOperator_selfSimilar_indicator` |
| Theorem 3.6 (lines 390–392) | `randomMaximalOperator_le_maximalFunction_indicator`, `weakTypeOneOne_randomMaximalOperator_indicator` |
| Corollary 3.7 (lines 407–413) | `meanOperatorENNReal_le_maximalFunction_scaledIndicator`, `randomMaximalOperator_le_maximalFunction_scaledIndicator`, `weakTypeOneOne_randomMaximalOperator_scaledIndicator` |
| Theorem 3.8 (lines 426–430) | `dyadic_tail_summable_and_bound`, `randomMaximalOperator_le_maximalFunction_nonincreasing`, `weakTypeOneOne_randomMaximalOperator_nonincreasing` |
| Explicit continuous examples in `ℝ²` and `ℝ¹` | `nonvacuity_randomVariance_twoDim`, `nonvacuity_jointDistribution_twoDim`, `nonvacuity_randomMean_oneDim` |
| Formalization notes counterexamples & repairs (`main.tex` lines 386, 460) | `erratum1_counterexample`, `erratum1_repair`, `erratum2_counterexample`, `erratum2_normalized_counterexample`, `erratum2_repair` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_07867'
lake exe axioms --module 'Papers.arxiv_2101_07867'
```
