# Continuous Welch Bounds with Applications (`arXiv:2109.09296v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of K. Mahesh Krishna, *Continuous Welch bounds with Applications*,
`arXiv:2109.09296v1` (*Commun. Korean Math. Soc.* 2023; 38(3): 787–805).

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source
`CONTINUOUS.tex` (`arXiv:2109.09296v1`, K. Mahesh Krishna,
*Continuous Welch bounds with Applications*, *Commun. Korean Math. Soc.* 2023; 38(3): 787–805)
during Lean 4 formalization, together with how each statement is faithfully repaired and
verified.

### 1. Omitted Unit-Norm Hypothesis in Theorem 1.2 and Corollary 2.9

- **Location**: `CONTINUOUS.tex:145-150` (Theorem 1.2) and `CONTINUOUS.tex:330-335` (Corollary 2.9), `arXiv:2109.09296v1`.
- **Issue**: Theorem 1.2 states that for any probability measure $\mu$ on $\mathbb{C}P^{n-1}$ and any
  continuous frame $\{\tau_\alpha\}_{\alpha \in \mathbb{C}P^{n-1}}$ for a $d$-dimensional subspace
  $\mathcal{H}$,
  $$\int_{\mathbb{C}P^{n-1}} \int_{\mathbb{C}P^{n-1}} |\langle \tau_\alpha, \tau_\beta \rangle|^{2m} \, d\mu(\alpha)\, d\mu(\beta) \ge \frac{1}{\binom{d + m - 1}{m}},$$
  omitting the unit-norm hypothesis $\|\tau_\alpha\| = 1$ (which is present in Datta–Howard–Cochran
  2012 and is explicitly invoked when deducing Corollary 2.9 from Theorem 2.7 at
  `CONTINUOUS.tex:330-335`). Without $\|\tau_\alpha\| = 1$, scaling $\tau_\alpha \mapsto c\,\tau_\alpha$
  with $0 < c < 1$ preserves the continuous frame property while scaling the left-hand side by
  $c^{4m} \to 0$.
- **Formalization**: `datta_howard_cochran_projective_welch_bound` in
  `Papers/arxiv_2109_09296/DiscreteAndProjectiveWelch.lean` includes the explicit unit-norm
  hypothesis `IsNormalizedFamily τ`, and `erratum_datta_normalization_required` in
  `Papers/arxiv_2109_09296/Applications.lean` formally verifies the scaled orthonormal-basis
  counterexample on $(\{0, 1\}, \frac{1}{2}\mu_{\mathrm{count}})$ in $\mathbb{R}^2$.

### 2. Equality Condition in Higher-Order Continuous Welch Bounds (Theorems 2.7 and 2.10)

- **Location**: `CONTINUOUS.tex:293` (Theorem 2.7) and
  `CONTINUOUS.tex:343` (Theorem 2.10), `arXiv:2109.09296v1`.
- **Issue**: Theorems 2.7 and 2.10 assert that equality holds in the degree-$m$ continuous Welch
  bound if and only if $\{\tau_\alpha\}_{\alpha \in \Omega}$ is a tight continuous frame for
  $\mathcal{H}$. While this equivalence holds for $m = 1$ (Theorem 2.4, `firstOrder_continuous_welch_gram_eq_iff`),
  for $m \ge 2$ equality holds if and only if the $m$-fold symmetric tensor family
  $\{\tau_\alpha^{\otimes m}\}_{\alpha \in \Omega}$ is a tight continuous frame for
  $\operatorname{Sym}^m(\mathcal{H})$ (a continuous $m$-design). In particular, the standard
  orthonormal basis $\{e_1, e_2\}$ of $\mathbb{R}^2$ on $(\{0, 1\}, \mu_{\mathrm{count}})$ is a
  normalized Parseval (hence tight) continuous frame for $\mathbb{R}^2$, yet for $m = 2$ its
  degree-2 Gram sum is $1^4 + 0^4 + 0^4 + 1^4 = 2 > 4/3 = \mu(\Omega)^2 / \binom{2 + 2 - 1}{2}$.
- **Formalization**: `higherOrder_continuous_welch_gram_eq_iff` and
  `generalized_higherOrder_continuous_welch_gram_eq_iff` in
  `Papers/arxiv_2109_09296/ContinuousWelch.lean` state the exact necessary and sufficient condition
  `IsWeaklyMeasurableTightContinuousFrame 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α))`, and
  `erratum_higherOrder_tight_not_sufficient` in `Papers/arxiv_2109_09296/Applications.lean`
  formally verifies the $\mathbb{R}^2$ orthonormal-basis counterexample.

### 3. $2m$-Moment Integrability for Unnormalized Families in Theorem 2.10

- **Location**: `CONTINUOUS.tex:336-344` (`arXiv:2109.09296v1`).
- **Issue**: Theorem 2.10 drops the normalization $\|\tau_\alpha\| = 1$ from Theorem 2.7 and replaces
  $\mu(\Omega)^2$ on the left-hand side by $\bigl(\int_\Omega \|\tau_\alpha\|^{2m} \, d\mu(\alpha)\bigr)^2$,
  claiming the inequality holds for every continuous Bessel family $\{\tau_\alpha\}_{\alpha \in \Omega}$
  and every $m \in \mathbb{N}$. For $m = 1$, square-integrability of $\alpha \mapsto \|\tau_\alpha\|^2$
  follows automatically from the Bessel bound in finite dimensions. For $m \ge 2$, however,
  $\alpha \mapsto \langle \tau_\alpha^{\otimes m}, h \rangle$ need not lie in $L^2(\Omega, \mu)$ unless
  $\int_\Omega \|\tau_\alpha\|^{2m} \, d\mu(\alpha) < \infty$ (for example, on
  $((0, 1), \operatorname{Leb})$ in $\mathbb{R}^1$ with $\tau_\alpha = \alpha^{-1/3} e_1$,
  $\int_0^1 \|\tau_\alpha\|^2 \, d\alpha = 3 < \infty$ so $\{\tau_\alpha\}$ is a continuous Bessel
  family, whereas $\int_0^1 \|\tau_\alpha\|^4 \, d\alpha = \int_0^1 \alpha^{-4/3} \, d\alpha = \infty$
  for $m = 2$).
- **Formalization**: `generalized_higherOrder_continuous_welch_gram` in
  `Papers/arxiv_2109_09296/ContinuousWelch.lean` includes `Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ`,
  which holds automatically whenever $m = 1$ or `IsNormalizedFamily τ`, and
  `erratum_generalized_higherOrder_integrability_required` in
  `Papers/arxiv_2109_09296/Applications.lean` formally verifies the $\tau_\alpha = \alpha^{-1/3} e_1$
  counterexample on $((0, 1), \operatorname{Leb})$.

### 4. Printed Exponent $d - 1$ Instead of $r - 1$ in Theorem 2.17 (`CONTINUOUS.tex:463, 467`)

- **Location**: `CONTINUOUS.tex:463` and `CONTINUOUS.tex:467`
  (`arXiv:2109.09296v1`).
- **Issue**: Theorem 2.17 states that for a normalized continuous Bessel family $\{\tau_\alpha\}$ in
  dimension $d > 0$ with $0 < \mu(\Omega) < \infty$,
  $$\frac{1}{\mu(\Omega)} \operatorname{Re}\operatorname{tr}\bigl((\theta_\tau^* \theta_\tau)^r\bigr) \ge \left(\frac{\mu(\Omega)}{d}\right)^{d-1} \quad (r \ge 1), \qquad \frac{1}{\mu(\Omega)} \operatorname{Re}\operatorname{tr}\bigl((\theta_\tau^* \theta_\tau)^r\bigr) \le \left(\frac{\mu(\Omega)}{d}\right)^{d-1} \quad (0 < r < 1).$$
  This is a typographical slip for the exponent $r - 1$ (derived in the proof via Jensen's
  inequality applied to $t \mapsto t^r$ on the $d$ eigenvalues summing to $\operatorname{tr}(S_\tau) = \mu(\Omega)$,
  which yields $\frac{1}{d} \sum_{j=1}^d \lambda_j^r \ge (\mu(\Omega)/d)^r$ and hence
  $\mu(\Omega)^{-1} \sum_{j=1}^d \lambda_j^r \ge (\mu(\Omega)/d)^{r-1}$). Evaluating at $r = 1$ on the
  circle frame in $\mathbb{R}^2$ ($\Omega = [0, 2\pi]$, $d = 2$) gives
  $\mu(\Omega)^{-1} \operatorname{Re}\operatorname{tr}(S_\tau^1) = 1 < \pi = (\mu(\Omega)/d)^{d-1}$.
- **Formalization**: `spectral_trace_rpow_ge_of_one_le` and `spectral_trace_rpow_le_of_lt_one` in
  `Papers/arxiv_2109_09296/DualAndLpWelch.lean` state the exact exponent `r - 1`, and
  `erratum_spectral_rpow_exponent_counterexample` in `Papers/arxiv_2109_09296/Applications.lean`
  formally verifies the $r = 1$ counterexample for the printed exponent $d - 1$.

### 5. Non-Uniform Diagonal Mass Condition in Theorem 2.18 (`CONTINUOUS.tex:481-487`)

- **Location**: `CONTINUOUS.tex:481-487` (`arXiv:2109.09296v1`).
- **Issue**: Theorem 2.18 states that for $2 < p < \infty$ and any normalized continuous Bessel
  family $\{\tau_\alpha\}_{\alpha \in \Omega}$ in dimension $d$,
  $$\int_\Omega \int_\Omega |\langle \tau_\alpha, \tau_\beta \rangle|^p \, d\mu(\alpha)\, d\mu(\beta) \ge \frac{1}{(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta)^{\frac{p}{2}-1}} \left(\frac{\mu(\Omega)^2}{d} - (\mu \times \mu)(\Delta)\right)^{\frac{p}{2}} + (\mu \times \mu)(\Delta).$$
  For uniform or atomless measures, $(\mu \times \mu)(\Delta) \le \mu(\Omega)^2 / d$ holds
  automatically. However, for a general weighted atomic measure $\mu$, $(\mu \times \mu)(\Delta)$
  can exceed $\mu(\Omega)^2 / d$ (for instance, on $\{0, 1\}$ with $\mu = 10\,\delta_0 + \delta_1$ and
  the standard orthonormal basis of $\mathbb{R}^2$, $\mu(\Omega)^2 / 2 - (\mu \times \mu)(\Delta) = 121/2 - 101 = -81/2 < 0$),
  making the base of the fractional power $(\cdot)^{p/2}$ negative.
- **Formalization**: `pWelch_continuous_bound` in `Papers/arxiv_2109_09296/DualAndLpWelch.lean`
  includes the explicit nonnegativity guard `0 ≤ μ.real Set.univ ^ 2 / d - (μ.prod μ).real Δ`
  and `0 < (μ.prod μ).real Δᶜ`, and `erratum_pWelch_negative_base_counterexample` in
  `Papers/arxiv_2109_09296/Applications.lean` formally verifies the weighted atomic counterexample.

## Source & Attribution

- **Title**: *Continuous Welch bounds with Applications*
- **Author**: K. Mahesh Krishna
- **e-Print**: [`arXiv:2109.09296v1`](https://arxiv.org/abs/2109.09296) (submitted 2021-09-20; source in `CONTINUOUS.tex`)
- **Published version**: *Commun. Korean Math. Soc.* 2023; 38(3): 787–805, DOI [`10.4134/CKMS.c220200`](https://doi.org/10.4134/CKMS.c220200)
- **Original copyright**: Copyright © 2021 K. Mahesh Krishna
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)); provided without warranties (see Section 5 of the CC BY 4.0 legal code)
- **Adaptation & non-endorsement**: This directory and its paired continuous-frame library modules constitute an AI-generated Lean 4 formalization adapting the mathematical definitions, theorem statements, and proofs of the source paper. No endorsement by K. Mahesh Krishna or *Commun. Korean Math. Soc.* is implied.

## Scope

- All theorems, propositions, lemmas, corollaries, examples, and formalization notes counterexamples are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Five mathematical discrepancies identified in the compiled source `CONTINUOUS.tex` (`arXiv:2109.09296v1`) are documented with amended statements and formally verified counterexamples in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2109_09296.lean`](Papers/arxiv_2109_09296/): Root re-export module for `namespace Papers.arxiv_2109_09296`.
- [`ContinuousWelch.lean`](Papers/arxiv_2109_09296/ContinuousWelch.lean): Frame-operator trace formulas (Theorem 2.2), measure-finiteness bounds (Lemma 2.3), first-order continuous Welch bounds (Theorem 2.4), unit-circle continuous frame sharpness example (Example 2.5), symmetric tensor dimension (Theorem 2.6), higher-order continuous Welch bounds (Theorem 2.7), and generalized higher-order continuous Welch bounds (Theorem 2.10).
- [`DiscreteAndProjectiveWelch.lean`](Papers/arxiv_2109_09296/DiscreteAndProjectiveWelch.lean): Recovery of discrete higher-order and first-order Welch bounds (Theorem 1.1, Inequality (1), Corollary 2.8), discrete RMS correlation and frame potential bounds, and the Datta–Howard–Cochran projective Welch bound on $\mathbb{C}P^{n-1}$ (Theorem 1.2, Corollary 2.9).
- [`DualAndLpWelch.lean`](Papers/arxiv_2109_09296/DualAndLpWelch.lean): Canonical dual continuous frame optimality (Section 2, Inequality (7)), canonical Parseval trace identity (Theorem 2.12), dual cross-Gram dimension bound (Theorem 2.13), dual continuous Welch bounds (Theorem 2.14, Corollary 2.15), spectral trace power bounds (Theorem 2.17), and continuous $p$-Welch bounds (Theorem 2.18).
- [`Applications.lean`](Papers/arxiv_2109_09296/Applications.lean): Continuous root-mean-square correlation (Definition 3.1, Proposition 3.2), continuous frame potential (Definition 3.3, Theorem 3.4, Proposition 3.5), continuous frame correlation, Grassmannian and equiangular frames (Definitions 3.7, 3.8, 3.10, Conjecture 3.11, Theorem 3.12), and formal disproofs for the formalization notes.
- [`PackingBounds.lean`](Papers/arxiv_2109_09296/PackingBounds.lean): Gerzon's bound (Definition 2.19), traceless Hermitian rank-one embedding, Rankin's obtuse simplex lemma, and the Orthoplex/Rankin bound (Theorem 2.20(ii)).
- [`LevensteinBound.lean`](Papers/arxiv_2109_09296/LevensteinBound.lean): Second-order traceless Hermitian Welch bound and degree-4 zonal spherical harmonic positivity proving the Levenstein bound (Theorem 2.20(iii)).
- [`ExponentialPacking.lean`](Papers/arxiv_2109_09296/ExponentialPacking.lean): Isometric embedding into $\mathbb{C}^d$, disjoint projective cones, Householder unitary invariance, and polar Fubini volume calculation proving the exponential packing bound (Theorem 2.20(iv)).
- [`BukhCoxBound.lean`](Papers/arxiv_2109_09296/BukhCoxBound.lean): Naimark complement, Parseval identity, second-order traceless Hermitian Welch bound, and quartic polynomial duality proving the Bukh–Cox bound (Theorem 2.20(i)).
- Shared continuous-frame carriers and operators in `PaperLib/Analysis/ContinuousFrame/`:
  - [`Normalized.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ContinuousFrame/Normalized.lean): Weakly measurable continuous Bessel families, continuous frames, tight/Parseval/normalized continuous frames, the unit-circle frame, and equivalence bridges to `PaperLib.Analysis.ContinuousFrame.Defs`.
  - [`FrameOperator.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ContinuousFrame/FrameOperator.lean): Continuous analysis, synthesis, and frame operators, Hilbert–Schmidt trace formulas, and spectral $r$-power trace bounds.
  - [`SymmetricTensor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ContinuousFrame/SymmetricTensor.lean): Symmetric Hilbert tensor powers $\operatorname{Sym}^m(H)$ and dimension $\binom{\dim H + m - 1}{m}$.
  - [`Dual.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ContinuousFrame/Dual.lean): Dual continuous frames, canonical dual and canonical Parseval continuous frames, and $m$-fold symmetric tensor continuous Welch inequalities.

## Source Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Thm 1.1 (`CONTINUOUS.tex:125-138`) | `discrete_higherOrder_welch_max_bound`, `discrete_firstOrder_welch_max_bound` | `1 ≤ d ≤ n`, `2 ≤ n`, `m ≥ 1` (for higher-order), `τ : Fin n → EuclideanSpace ℂ (Fin d)` with `∀ j, ‖τ j‖ = 1` (inferred cleanly). | `max_{j ≠ k} \lvert⟪τ j, τ k⟫\rvert^{2m} ≥ \frac{1}{\binom{d+m-1}{m}} \frac{n - \binom{d+m-1}{m}}{n - 1}` and `m = 1` specialization `\frac{n - d}{d (n - 1)}`. | `EuclideanSpace ℂ (Fin d)`, `offDiagFinPairs`, `Nat.choose` | Deduced from continuous Welch bound on counting measure (`DiscreteAndProjectiveWelch.lean`); verified for `d = 2, n = 3` equiangular Mercedes-Benz frame. | FAITHFUL |
| Thm 1.2 (`CONTINUOUS.tex:145-150`) | `datta_howard_cochran_projective_welch_bound` | `1 ≤ d`, `1 ≤ n`, `m ≥ 1`, finite Borel measure `μ` on `Projectivization ℂ (Fin n → ℂ)` with `μ.real univ = 1`, continuous frame `τ` with `IsNormalizedFamily τ`. | `∫ α, ∫ β, ‖⟪τ α, τ β⟫_ℂ‖ ^ (2 * m) ∂μ ∂μ ≥ 1 / (d + m - 1).choose m`. | `Projectivization ℂ (Fin n → ℂ)`, `IsWeaklyMeasurableContinuousFrame`, `IsNormalizedFamily` | Includes omitted unit-norm binder `IsNormalizedFamily τ` (`## Formalization Notes` §1); non-vacuous on `d = 1`, Dirac measure at `[e₀]`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Def 2.1 (`CONTINUOUS.tex:161-175`) | `InnerProductSpace.IsContinuousBesselWith`, `IsContinuousBesselFamily`, `IsContinuousFrameWith`, `IsWeaklyMeasurableContinuousFrame`, `IsTightContinuousFrameWith`, `IsWeaklyMeasurableTightContinuousFrame`, `IsWeaklyMeasurableParsevalContinuousFrame` | Universe-polymorphic `𝕜`, `H`, `Ω` with `[RCLike 𝕜]`, `[NormedAddCommGroup H]`, `[InnerProductSpace 𝕜 H]`, `[MeasurableSpace Ω]`, `μ : Measure Ω`, `τ : Ω → H`. | Weak measurability (`∀ h, Measurable (fun ω ↦ ⟪h, τ ω⟫_𝕜)`) plus L² frame/Bessel bounds `a * ‖h‖^2 ≤ ∫ ω, ‖⟪h, τ ω⟫_𝕜‖^2 ∂μ ≤ b * ‖h‖^2`. | `MeasureTheory.Measure`, `InnerProductSpace`, `Integrable` | Canonical shared definitions in `PaperLib/Analysis/ContinuousFrame/Normalized.lean`; inhabited by `circleContinuousFrame`. | FAITHFUL |
| Thm 2.2 (`CONTINUOUS.tex:209-214`) | `trace_frameOp_eq_integral_norm_sq`, `trace_frameOp_sq_eq_integral_inner_sq` | `[FiniteDimensional 𝕜 H]`, `IsContinuousBesselFamily 𝕜 μ τ` (infers `[CompleteSpace H]`). | `trace 𝕜 H (continuousFrameOp 𝕜 μ τ) = ∫ ω, ((‖τ ω‖ ^ 2 : ℝ) : 𝕜) ∂μ` and `trace 𝕜 H (continuousFrameOp 𝕜 μ τ ^ 2) = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. | `continuousFrameOp`, `LinearMap.trace`, `MeasureTheory.integral` | Proven via Hilbert–Schmidt orthonormal-basis expansion in `FrameOperator.lean`; non-vacuous on `circleContinuousFrame` (`2π` and `2π^2`). | FAITHFUL |
| Lem 2.3 (`CONTINUOUS.tex:237-240`) | `measure_univ_le_bessel_mul_finrank`, `measure_univ_lt_top_of_isNormalizedFamily` | `[FiniteDimensional 𝕜 H]`, `IsContinuousBesselWith 𝕜 μ τ b` (and `IsNormalizedFamily τ` for finiteness). | `∫ ω, ‖τ ω‖ ^ 2 ∂μ ≤ b * finrank 𝕜 H` and `μ Set.univ < ⊤`. | `IsContinuousBesselWith`, `IsNormalizedFamily`, `Module.finrank` | Proven in `Normalized.lean` via trace of `continuousFrameOp` bounded by `b * finrank`; non-vacuous on `circleContinuousFrame`. | FAITHFUL |
| Thm 2.4 (`CONTINUOUS.tex:241-254`) | `firstOrder_continuous_welch_gram`, `firstOrder_continuous_welch_gram_eq_iff`, `firstOrder_continuous_welch_bound` | `[FiniteDimensional 𝕜 H]`, `0 < finrank 𝕜 H`, `IsContinuousBesselFamily 𝕜 μ τ`, `IsNormalizedFamily τ`, and `0 < μ.real Set.univ` (for `_eq_iff`) / `0 < (μ.prod μ).real Δᶜ` (for supremum bound). | Double integral `≥ μ.real univ ^ 2 / finrank 𝕜 H`, equality iff `IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ`, and off-diagonal supremum bound. | `IsWeaklyMeasurableTightContinuousFrame`, `offDiagInnerPowSet` | First-order (`m = 1`) continuous Welch Gram inequality, equality iff `τ` itself is tight, and off-diagonal supremum bound. | FAITHFUL |
| Ex 2.5 (`CONTINUOUS.tex:272-304`) | `circleFrame_isNormalizedContinuousFrame`, `circleFrame_double_integral_eq`, `circleFrame_sup_offDiag_gt` | Concrete circle frame `circleContinuousFrame` on `Icc (0 : ℝ) (2 * Real.pi)` in `EuclideanSpace ℝ (Fin 2)` (`m = 1`). | `IsNormalizedFamily`, `IsTightContinuousFrameWith ℝ volume circleContinuousFrame Real.pi`, double integral `= 2 * π ^ 2 = μ(Ω) ^ 2 / d`, and off-diagonal supremum strictly exceeding the first-order continuous Welch lower bound. | `circleContinuousFrame`, `IsTightContinuousFrameWith`, `offDiagInnerPowSet` | Explicit trigonometric evaluation confirming sharpness of the first-order (`m = 1`) continuous Welch Gram bound and strict inequality for the off-diagonal supremum bound. | FAITHFUL |
| Thm 2.6 (`CONTINUOUS.tex:306-311`) | `finrank_symmetricHilbertTensor_eq_choose` | `[FiniteDimensional 𝕜 H]`, `m : ℕ`. | `Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 H m) = (Module.finrank 𝕜 H + m - 1).choose m`. | `SymmetricHilbertTensor`, `Module.finrank`, `Nat.choose` | Direct formalization in `PaperLib/Analysis/ContinuousFrame/SymmetricTensor.lean`. | FAITHFUL |
| Thm 2.7 (`CONTINUOUS.tex:312-323`) | `higherOrder_continuous_welch_gram`, `higherOrder_continuous_welch_gram_eq_iff`, `higherOrder_continuous_welch_bound` | `[FiniteDimensional 𝕜 H]`, `0 < finrank 𝕜 H`, `1 ≤ m`, `IsContinuousBesselFamily 𝕜 μ τ`, `IsNormalizedFamily τ`, and `0 < (μ.prod μ).real Δᶜ` for the off-diagonal supremum bound. | Double integral `≥ μ.real univ ^ 2 / (finrank 𝕜 H + m - 1).choose m`, with equality iff `IsWeaklyMeasurableTightContinuousFrame 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α))`, and off-diagonal supremum bound. | `SymmetricHilbertTensor`, `pureSymHilbertTensor`, `offDiagInnerPowSet`, `IsWeaklyMeasurableTightContinuousFrame` | Exact equality condition `IsWeaklyMeasurableTightContinuousFrame` of `pureSymHilbertTensor` (`## Formalization Notes` §2); non-vacuous on `circleContinuousFrame` (`m = 1`). | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Cor 2.8 (`CONTINUOUS.tex:349-354`) | `discrete_welch_sum_bound`, `discrete_firstOrder_welch_sum_bound`, `discrete_higherOrder_welch_max_bound`, `discrete_firstOrder_welch_max_bound` | `1 ≤ d`, `d ≤ n`, `2 ≤ n` (for `max`), `1 ≤ m`, `τ : Fin n → EuclideanSpace ℂ (Fin d)` with `∀ j, ‖τ j‖ = 1`. | Recovers discrete sum and max Welch bounds for all `m ≥ 1` and `m = 1` from `higherOrder_continuous_welch_gram` on `Measure.count`. | `Measure.count`, `offDiagFinPairs`, `Nat.choose` | Exact discrete reduction from Theorem 2.7 matching paper's proof. | FAITHFUL |
| Cor 2.9 (`CONTINUOUS.tex:355-360`) | `datta_howard_cochran_projective_welch_bound` | `1 ≤ d`, `1 ≤ n`, `1 ≤ m`, `μ` probability measure on `Projectivization ℂ (Fin n → ℂ)`, `IsWeaklyMeasurableContinuousFrame ℂ μ τ`, `IsNormalizedFamily τ`. | `∫ α, ∫ β, ‖⟪τ α, τ β⟫_ℂ‖ ^ (2 * m) ∂μ ∂μ ≥ 1 / (d + m - 1).choose m`. | `Projectivization ℂ (Fin n → ℂ)`, `IsWeaklyMeasurableContinuousFrame`, `IsNormalizedFamily` | Deduced directly from Theorem 2.7 (`higherOrder_continuous_welch_gram`) with `μ.real univ = 1`; unit-norm hypothesis restored (`## Formalization Notes` §1). | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Thm 2.10 (`CONTINUOUS.tex:363-376`) | `generalized_higherOrder_continuous_welch_gram`, `generalized_higherOrder_continuous_welch_gram_eq_iff`, `generalized_higherOrder_continuous_welch_bound` | `[FiniteDimensional 𝕜 H]`, `0 < finrank 𝕜 H`, `[SFinite μ]`, `1 ≤ m`, `IsContinuousBesselFamily 𝕜 μ τ`, `Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ`. | Double integral `≥ (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / (finrank 𝕜 H + m - 1).choose m`, equality iff `pureSymHilbertTensor 𝕜 m ∘ τ` is tight. | `SymmetricHilbertTensor`, `pureSymHilbertTensor`, `IsWeaklyMeasurableTightContinuousFrame` | Includes `2m`-moment integrability (`## Formalization Notes` §3) and symmetric-tensor tightness equality (`## Formalization Notes` §2). | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| §2 dual frame def. (`CONTINUOUS.tex:381-388`) | `InnerProductSpace.IsDualContinuousFrame`, `canonicalDualContinuousFrame`, `canonicalParsevalContinuousFrame` | `[FiniteDimensional 𝕜 H]`, `μ : Measure Ω`, `τ ω : Ω → H`. | `IsContinuousBesselFamily 𝕜 μ τ ∧ IsContinuousBesselFamily 𝕜 μ ω ∧ ∀ h, h = ∫ α, ⟪h, ω α⟫_𝕜 • τ α ∂μ`; canonical dual `S_τ⁻¹ ∘ τ` and canonical Parseval `S_τ⁻¹ᐟ² ∘ τ`. | `continuousFrameOp`, `LinearEquiv.ofBijective`, `InnerProductSpace.PosDef.rpow` | Canonical shared definitions in `PaperLib/Analysis/ContinuousFrame/Dual.lean`. | FAITHFUL |
| §2 Inequality (7) (`CONTINUOUS.tex:389-392`) | `canonicalDual_isDualContinuousFrame`, `canonicalDual_minimizes_l2_energy` | `[FiniteDimensional 𝕜 H]`, `IsWeaklyMeasurableContinuousFrame 𝕜 μ τ`, `IsDualContinuousFrame 𝕜 μ τ ω`, `h : H`. | `IsDualContinuousFrame 𝕜 μ τ (canonicalDualContinuousFrame 𝕜 μ τ)` and `∫ α, ‖⟪h, canonicalDualContinuousFrame 𝕜 μ τ α⟫_𝕜‖ ^ 2 ∂μ ≤ ∫ α, ‖⟪h, ω α⟫_𝕜‖ ^ 2 ∂μ`. | `IsWeaklyMeasurableContinuousFrame`, `IsDualContinuousFrame`, `canonicalDualContinuousFrame` | Exact minimal-norm dual characterization; non-vacuous on `circleContinuousFrame`. | FAITHFUL |
| Thm 2.12 (`CONTINUOUS.tex:394-399`) | `trace_eq_integral_canonicalParseval` | `[FiniteDimensional 𝕜 H]`, `IsWeaklyMeasurableContinuousFrame 𝕜 μ τ`, `T : H →L[𝕜] H`. | `LinearMap.trace 𝕜 H T = ∫ α, ⟪T (canonicalParsevalContinuousFrame 𝕜 μ τ α), canonicalParsevalContinuousFrame 𝕜 μ τ α⟫_𝕜 ∂μ`. | `IsWeaklyMeasurableContinuousFrame`, `canonicalParsevalContinuousFrame`, `LinearMap.trace` | Proven in `Dual.lean` via Parseval frame trace identity on `S_τ⁻¹ᐟ² ∘ τ`. | FAITHFUL |
| Thm 2.13 (`CONTINUOUS.tex:410-415`) | `finrank_le_dual_cross_gram` | `[FiniteDimensional 𝕜 H]`, `IsDualContinuousFrame 𝕜 μ τ ω`. | `(finrank 𝕜 H : ℝ) ≤ ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. | `IsDualContinuousFrame`, `Module.finrank` | Proven via minimal-norm canonical dual inequality and Theorem 2.12. | FAITHFUL |
| Thm 2.14 / Cor 2.15 (`CONTINUOUS.tex:430-467`) | `dual_continuous_welch_bound_of_const_diag`, `dual_continuous_welch_bound` | `[FiniteDimensional 𝕜 H]`, `[SFinite μ]`, `IsDualContinuousFrame 𝕜 μ τ ω`, `0 < (μ.prod μ).real Δᶜ`, `BddAbove (offDiagDualInnerSqSet 𝕜 τ ω)` (plus constant diagonal `⟪τ α, ω α⟫_𝕜 = c` in Theorem 2.14). | Off-diagonal cross-Gram supremum lower bounded by `(finrank 𝕜 H - ∫_Δ ‖⟪τ α, ω β⟫_𝕜‖^2) / (μ.prod μ).real Δᶜ` (Corollary 2.15) and `d * (μ(Ω)^2 - d * (μ × μ)(Δ)) / (μ(Ω)^2 * (μ × μ)(Δᶜ))` (Theorem 2.14). | `IsDualContinuousFrame`, `offDiagDualInnerSqSet`, `Measure.prod` | Holds on any `SFinite` measure space (generalizing `σ`-finite). | FAITHFUL |
| Thm 2.17 (`CONTINUOUS.tex:486-496`) | `spectral_trace_rpow_ge_of_one_le`, `spectral_trace_rpow_le_of_lt_one` | `[FiniteDimensional 𝕜 H]`, `0 < finrank 𝕜 H`, `IsContinuousBesselFamily 𝕜 μ τ`, `IsNormalizedFamily τ`, `0 < μ.real Set.univ`, `1 ≤ r` (resp. `0 < r ∧ r < 1`). | `(μ.real univ)⁻¹ * Re(trace((S_τ)^r)) ≥ (μ.real univ / finrank 𝕜 H) ^ (r - 1)` for `r ≥ 1` and `≤` for `0 < r < 1`. | `continuousFrameOp`, `InnerProductSpace.PosDef.rpow`, `LinearMap.trace` | Repairs printed typo `(μ(Ω)/d)^{d-1}` to `(μ(Ω)/d)^{r-1}` with `r = 1` counterexample (`## Formalization Notes` §4). | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Thm 2.18 (`CONTINUOUS.tex:508-515`) | `pWelch_continuous_bound` | `[FiniteDimensional 𝕜 H]`, `0 < finrank 𝕜 H`, `2 < p`, `IsContinuousBesselFamily 𝕜 μ τ`, `IsNormalizedFamily τ`, `0 < (μ.prod μ).real Δᶜ`, `0 ≤ μ.real univ ^ 2 / finrank 𝕜 H - (μ.prod μ).real Δ`. | `∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ p ∂μ ∂μ ≥ (μ.prod μ).real Δᶜ ^ (1 - p / 2) * (μ.real univ ^ 2 / finrank 𝕜 H - (μ.prod μ).real Δ) ^ (p / 2) + (μ.prod μ).real Δ`. | `IsContinuousBesselFamily`, `IsNormalizedFamily`, `Real.rpow`, `Measure.prod` | Includes non-uniform diagonal nonnegativity guard with weighted atomic counterexample (`## Formalization Notes` §5). | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Def 2.19 (`CONTINUOUS.tex:547-556`) | `gerzonBound`, `gerzonBound_def`, `gerzonBound_complex`, `gerzonBound_real` | `𝕜 : Type*`, `[RCLike 𝕜]`, `d : ℕ`. | `gerzonBound 𝕜 d = d * (d + 1) / 2` when `finrank ℝ 𝕜 = 1` (`ℝ`) and `d ^ 2` when `finrank ℝ 𝕜 = 2` (`ℂ`). | `Module.finrank`, `RCLike` | Exact case-split matching Gerzon's bound `𝒵(d, 𝕜)` over `ℝ` and `ℂ`. | FAITHFUL |
| Thm 2.20(i) (`CONTINUOUS.tex:557-563`) | `bukh_cox_bound` | `[RCLike 𝕜]`, `1 ≤ d`, `d < n`, `τ : Fin n → EuclideanSpace 𝕜 (Fin d)` with `∀ j, ‖τ j‖ = 1`. | `𝒵(n - d, 𝕜) / (n * (1 + m * (n - d - 1) * √(m⁻¹ + n - d)) - 𝒵(n - d, 𝕜)) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖` for `m = finrank ℝ 𝕜 / 2`. | `gerzonBound`, `offDiagFinPairs`, `tracelessRankOne` | Proved via Naimark complement, Parseval identity, second-order traceless Hermitian Welch bound, and quartic polynomial duality. | FAITHFUL |
| Thm 2.20(ii) (`CONTINUOUS.tex:564-567`) | `orthoplex_rankin_bound` | `[RCLike 𝕜]`, `1 ≤ d`, `gerzonBound 𝕜 d < n`, `τ : Fin n → EuclideanSpace 𝕜 (Fin d)` with `∀ j, ‖τ j‖ = 1`. | `1 / √d ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`. | `gerzonBound`, `tracelessRankOne`, `rankin_obtuse_simplex_card_le` | Proved via traceless Hermitian rank-one embedding and Rankin's obtuse simplex cardinality bound. | FAITHFUL |
| Thm 2.20(iii) (`CONTINUOUS.tex:568-571`) | `levenstein_bound` | `[RCLike 𝕜]`, `1 ≤ d`, `gerzonBound 𝕜 d < n`, `τ : Fin n → EuclideanSpace 𝕜 (Fin d)` with `∀ j, ‖τ j‖ = 1`. | `(n * (m + 1) - d * (m * d + 1)) / ((n - d) * (m * d + 1)) ≤ (max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖) ^ 2` for `m = finrank ℝ 𝕜 / 2`. | `gerzonBound`, `tracelessRankOne`, `real_gegenbauer4_gram_nonneg` | Proved via second-order traceless Welch bound (`M^2 < 2/d`) and degree-4 zonal spherical harmonic positivity (`M^2 ≥ 2/d`). | FAITHFUL |
| Thm 2.20(iv) (`CONTINUOUS.tex:572-575`) | `exponential_packing_bound` | `[RCLike 𝕜]`, `2 ≤ d`, `2 ≤ n`, `τ : Fin n → EuclideanSpace 𝕜 (Fin d)` with `∀ j, ‖τ j‖ = 1`. | `1 - 2 * n ^ (-1 / (d - 1)) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`. | `offDiagFinPairs`, `Real.rpow` | Proved via isometric embedding into `ℂ^d`, disjoint projective cones, Householder unitary invariance, and polar Fubini volume calculation. | FAITHFUL |
| Def 3.1 (`CONTINUOUS.tex:594-599`) | `continuousRmsCorrelation`, `continuousRmsCorrelation_def` | `[RCLike 𝕜]`, `[NormedAddCommGroup H]`, `[InnerProductSpace 𝕜 H]`, `[MeasurableSpace Ω]`, `μ : Measure Ω`, `τ : Ω → H`. | `Real.sqrt (((μ.prod μ).real Δᶜ)⁻¹ * ∫ p in Δᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ))`. | `Measure.prod`, `Real.sqrt`, `MeasureTheory.integral` | Exact definition of `I_CRMS(τ)` on continuous frames. | FAITHFUL |
| Prop 3.2 (`CONTINUOUS.tex:601-606`) | `continuousRmsCorrelation_le_one`, `continuousRmsCorrelation_ge_welch` | `[FiniteDimensional 𝕜 H]`, `0 < finrank 𝕜 H`, `IsContinuousBesselFamily 𝕜 μ τ`, `IsNormalizedFamily τ`, `MeasurableSet Δ`. | `continuousRmsCorrelation 𝕜 μ τ ≤ 1` and `Real.sqrt (((μ.prod μ).real Δᶜ)⁻¹ * (μ.real univ ^ 2 / finrank 𝕜 H - (μ.prod μ).real Δ)) ≤ continuousRmsCorrelation 𝕜 μ τ`. | `continuousRmsCorrelation`, `firstOrder_continuous_welch_gram` | Both upper bound `1` and continuous Welch lower bound proved; non-vacuous on `circleContinuousFrame`. | FAITHFUL |
| §1 (after Thm 1.1) | `discrete_rms_correlation_ge` | `1 ≤ d`, `d ≤ n`, `2 ≤ n`, `τ : Fin n → EuclideanSpace ℂ (Fin d)` with `∀ j, ‖τ j‖ = 1`. | `Real.sqrt ((n - d : ℝ) / (d * (n - 1))) ≤ discreteRmsCorrelation τ`. | `discreteRmsCorrelation`, `discrete_firstOrder_welch_sum_bound` | Exact discrete RMS correlation specialization. | FAITHFUL |
| Def 3.3 / Thm 3.4 (`CONTINUOUS.tex:608-620`) | `continuousFramePotential`, `continuousFramePotential_eq_trace_sq`, `continuousFramePotential_eq_re_trace_sq` | `[FiniteDimensional 𝕜 H]`, `IsContinuousBesselFamily 𝕜 μ τ`. | `FP(τ) = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ = trace(S_τ ^ 2) = Re(trace(S_τ ^ 2))`. | `continuousFramePotential`, `continuousFrameOp`, `LinearMap.trace` | Exact trace characterization of continuous frame potential. | FAITHFUL |
| Prop 3.5 (`CONTINUOUS.tex:625-634`) | `continuousFramePotential_ge_welch`, `continuousFramePotential_le_measure_sq`, `measure_diag_le_continuousFramePotential` | `[FiniteDimensional 𝕜 H]`, `0 < finrank 𝕜 H`, `IsContinuousBesselFamily 𝕜 μ τ`, `IsNormalizedFamily τ`. | `μ.real univ ^ 2 / finrank 𝕜 H ≤ continuousFramePotential 𝕜 μ τ ≤ μ.real univ ^ 2` and `(μ.prod μ).real Δ ≤ continuousFramePotential 𝕜 μ τ`. | `continuousFramePotential`, `firstOrder_continuous_welch_gram` | All three continuous frame potential bounds proved. | FAITHFUL |
| §1 (after Thm 1.1) | `discrete_frame_potential_ge` | `1 ≤ d`, `d ≤ n`, `τ : Fin n → EuclideanSpace ℂ (Fin d)` with `∀ j, ‖τ j‖ = 1`. | `(n : ℝ) ^ 2 / (d : ℝ) ≤ discreteFramePotential τ`. | `discreteFramePotential`, `discrete_firstOrder_welch_sum_bound` | Exact discrete Benedetto–Fickus frame potential lower bound. | FAITHFUL |
| Defs 3.7, 3.8, 3.10 / Thm 3.12 (`CONTINUOUS.tex:642-679`) | `continuousFrameCorrelation`, `IsContinuousGrassmannianFrame`, `IsEquiangularContinuousFrame`, `continuousFrameCorrelation_ge_welch`, `continuousFrameCorrelation_eq_of_isEquiangular` | `[FiniteDimensional 𝕜 H]`, `0 < finrank 𝕜 H`, `IsWeaklyMeasurableContinuousFrame 𝕜 μ τ`, `IsNormalizedFamily τ`, `MeasurableSet Δ`, plus `IsEquiangularContinuousFrame` and `0 < (μ.prod μ) Δᶜ` for equality. | Continuous frame correlation lower bound and exact equality value `γ` for `γ`-equiangular continuous frames. | `continuousFrameCorrelation`, `IsContinuousGrassmannianFrame`, `IsEquiangularContinuousFrame` | Exact formalization of continuous Grassmannian and equiangular frame properties. | FAITHFUL |
| Conj 3.11 (`CONTINUOUS.tex:669-671`) | `ContinuousZaunerConjecture` | `(Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)`. | Canonical `Prop` stating existence of a normalized equiangular tight continuous frame in `ℂ^d` whenever `1 ≤ d` and `μ(Ω) = d ^ 2`. | `IsWeaklyMeasurableTightContinuousFrame`, `IsNormalizedFamily`, `IsEquiangularContinuousFrame` | Stated strictly as a named `Prop` definition (never an axiom). | FAITHFUL |
