# Nonlinear Fourier Transform and Probability Distributions (`arXiv:2108.10158v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pavle Saksida, *"Nonlinear Fourier transform and probability distributions"* (`arXiv:2108.10158v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The following four minor formula discrepancies appear in the compiled LaTeX source of Pavle Saksida, *"Nonlinear Fourier transform and probability distributions"* (`arXiv:2108.10158v1`, `main.tex`). Each item below is accompanied by a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2108_10158/ErrataCounterexamples.lean) and the corrected formalization in the corresponding module.

### 1. Matrix Power Placement in Eq. (1) (`main.tex:191–196`, Section 1)

- **Source statement**: In Section 1, Eq. (1) (`main.tex:192-196`) writes the integrand matrix factor as
  $$\begin{pmatrix} 0 & e^{-2\pi i l n} \\ -e^{2\pi i l n} & 0 \end{pmatrix}^d = (E(-2l, n) J)^d.$$
  Later, in Section 2, Eq. (10) (`main.tex:474-476`), the same expansion is written correctly as $E(-2l, n) \cdot J^d$.
- **Note**: Because $E(x, n) J = J E(-x, n)$ (Eq. (8)), $(E(-2l, n) J)^2 = -I$ identically, whereas $E(-2l, n) J^2 = -E(-2l, n) \neq -I$ whenever $2 l n \notin 2\mathbb{Z}$.
- **Counterexample and formalization**: `erratum1_polytopes_power_counterexample` (`ErrataCounterexamples.lean`) proves $(E(-2 \cdot \tfrac{1}{4}, 1) J)^2 \neq E(-2 \cdot \tfrac{1}{4}, 1) J^2$. The formalization uses $E(-2l, n) J^d$ in `dysonTerm_const_entry` (`Dyson.lean`).

### 2. Left Phase Factor and Tangent Scaling in $\mathcal{G}_N$ (Sections 1, 2, 4; lines 304, 354, 597, 603, 1020, 1056)

- **Source statement**: In Section 2 (`main.tex:597-605`), after defining
  $$\mathcal{G}_N{[\vec{u}]}(n) = E_\delta(1, n) R(u_{N-1}/N) \cdots E_\delta(1, n) R(u_0/N),$$
  the source rewrites $\mathcal{G}_N{[\vec{u}]}(n)$ as $\prod_{l=N-1}^0 \bigl(\cos\frac{u_l}{N} I + \sin\frac{u_l}{N} E_\delta(-2l, n) J\bigr)$, states $\mathcal{G}_N{[\vec{u}]}(n) = \mathcal{C}[\vec{u}]\,\mathcal{F}_N{[\tan(\vec{u}/N)]}(n)$, and uses the unshifted inverse discrete Fourier transform kernel $E_\delta(2l, n)$ in Proposition 1 (`main.tex:304`, `1056`) and Proposition 2 (`main.tex:354`, Eq. (22) at `1020`).
- **Note**:
  1. Telescoping $E_\delta(1, n) = E_\delta(l + 1, n) E_\delta(-l, n)$ leaves a leftmost factor $E_\delta(N, n) = \operatorname{diag}((-1)^n, (-1)^n)$ in front of the product, which also multiplies $D^d \mathcal{G}_N{[\vec{u}]}(n)$ and therefore shifts the inverse discrete Fourier transform phase in Propositions 2 and 1 from $E_\delta(2l, n)$ to $E_\delta(2l - N, n)$.
  2. Matching $I + \frac{1}{N} L_N(l, n) = I + \frac{u_l}{N} E_\delta(-2l, n) J$ with $\cos(u_l/N) I + \sin(u_l/N) E_\delta(-2l, n) J$ requires evaluating $\mathcal{F}_N$ at $N \tan(\vec{u}/N)$ rather than $\tan(\vec{u}/N)$.
- **Counterexample and formalization**: `erratum2a_discreteG_phase_counterexample` ($N = 2, \vec{u} = (0, 0)$), `erratum2b_discreteG_tan_scale_counterexample` ($N = 2, \vec{u} = (\pi/2, 0), n = 0$), and `erratum2c_dirDerivG_phase_counterexample` ($N = 2, d = 1, l = 0, \vec{u} = (1, 0)$) in `ErrataCounterexamples.lean` verify these discrepancies. The corrected identities are proved in `discreteG_eq_prod_cos_sin` and `discreteG_eq_cos_mul_discreteF_tan` (`DiscreteTransforms.lean`), `dirDerivG_eq_sum_piAntidiag`, `inv_dft_dirDerivG`, and `inv_dft_dirDerivG_simplex` (`GeneralPartitions.lean`), and `AP_eq_diffOpD_invDftDirDerivG` (`APExpression.lean`).

### 3. Inverse Discrete Fourier Transform Normalization $N^{d-1}$ vs. $N^d$ (Sections 1, 3, 4; lines 283, 303, 353, 647, 1018, 1054)

- **Source statement**: In Proposition 1 (`main.tex:303`, `1054`), Proposition 2 (`main.tex:353`, Eq. (22) at `1018`), and Proposition 3 (Eq. (15) at `main.tex:647`, previewed at `283`), the inverse discrete Fourier transform recovery formula is written with prefactor $N^d$ (or $N^d / d!$).
- **Note**: Each power series / directional derivative term already carries the factor $(1/N)^d$, and summing $\sum_{n=0}^{N-1} E_\delta(2 l_0, n) E_\delta(-2 l, n)$ contributes a factor of $N \delta_{l_0, l}$. Multiplying $(1/N)^d \cdot N$ therefore requires prefactor $N^{d-1}$ (respectively $N^{d-1} / d!$) rather than $N^d$.
- **Counterexample and formalization**: `erratum3_inverse_dft_normalization_counterexample` (`ErrataCounterexamples.lean`) shows that for $N = 2, d = 1, l = 0$ and $\vec{u} = (1, 0)$, the prefactor $N^d = 2$ yields $2 \neq 1 = AP_2(0, 1)$. The corrected $N^{d-1}$ normalization is proved in `AQ_eq_inv_dft_discreteF_const` (`AlternatingPartitions.lean`), `inv_dft_dirDerivG` and `inv_dft_dirDerivG_simplex` (`GeneralPartitions.lean`), and `AP_eq_diffOpD_invDftDirDerivG` (`APExpression.lean`).

### 4. Positivity of $l_N$ and Scaling Argument in Theorem 2 (`main.tex:253–258`, Section 1)

- **Source statement**: Theorem 2 (`main.tex:253-258`) states: *"let the sequence of integers $\{l_N\}_{N \in \mathbb{N}}$ be such that $\lambda_N < N$ and $\lim_{N \to \infty} \frac{l_N}{N} = \lambda \in [0, 1]$. Then we have $\lim_{N \to \infty} P_N(l_N; a, b) = p_\beta(\lambda; a, b)$."* (Here $\lambda_N$ is a typographical alias for $l_N$, and $P_N(\cdot; a, b)$ was defined at `main.tex:240-244` on the grid $\lambda \in \{0, \frac{1}{N}, \dots, \frac{N-1}{N}\}$, so the evaluation point is $l_N / N$.)
- **Note**: Unlike Lemma 1 (`main.tex:754`, which specifies *"a sequence of positive integers"*), Theorem 2 omits $1 \le l_N$. When $l_N = 0$, the binomial coefficient $\binom{l_N - 1}{a} = \binom{-1}{a} = 0$, so `discreteBetaPMF N a b 0` vanishes identically and converges to $0$, whereas for $a = 0, b = 1, \lambda = 0$ the Beta density limit is $p_\beta(0; 1, 2) = 2 \neq 0$.
- **Counterexample and formalization**: `erratum4_discrete_beta_zero_index_counterexample` (`ErrataCounterexamples.lean`) verifies that for every $1 \le N$, $0 \in \{0, \dots, N - 1\}$ and `discreteBetaPMF N 0 1 0 = 0 ≠ 2`. Theorem 2 is formalized with the eventual positivity and upper-bound hypothesis `∀ᶠ N in atTop, 1 ≤ l N ∧ l N < N` and evaluation at $l_N / N$ in `tendsto_discreteBetaPMF` and `tendsto_discreteBetaPMF_Ioo` (`BetaAsymptotics.lean`).

## Source & Attribution

- **Title**: *Nonlinear Fourier transform and probability distributions*
- **Author(s)**: Pavle Saksida
- **Copyright**: Copyright © 2021 Pavle Saksida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10158 (`arXiv:2108.10158v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live in `namespace Papers.arxiv_2108_10158` and are stated on canonical `Mathlib` and `TauCeti` carriers (`Matrix.specialUnitaryGroup (Fin 2) ℂ`, `ProbabilityTheory.beta`, `ProbabilityTheory.betaPDFReal`, `TauCeti.Probability.multinomialWeightReal`, `Convexity.StdSimplex`, `Finset.piAntidiag`, `MvPolynomial.pderiv`, `MeasureTheory.volume`).

The formalization covers all definitions, propositions, lemmas, theorems, and corollaries across Sections 1–4 of `arXiv:2108.10158v1`:

1. **Continuous AKNS–ZS Nonlinear Fourier Transform & Dyson Series (Sections 1–2)**:
   - Gauge transformation $G(x, n) = \operatorname{diag}(e^{-\pi i n x}, e^{\pi i n x})$, gauge-transformed coefficient matrix $L^G(x, n)$ (Eq. (4)), and $\mathcal{F}{[u]}(n) = \Phi^G(1, n) \in SU(2)$.
   - Commutation identity $E(x, n) J = J E(-x, n)$ (Eq. (8)), ordered simplices $\Delta_d(x)$ with volume $x^d / d!$, alternating-sum polytopes $\widehat{D}_d(l)$ and their coordinate projections $D_d(l)$, and the termwise Dyson simplex integrals for real and constant potentials (`dysonTerm_ofReal_entry`, `dysonTerm_const_entry`).
2. **Discretizations $\mathcal{F}_N$ and $\mathcal{G}_N$ (Section 2)**:
   - Euler-type discretization $\mathcal{F}_N{[\vec{u}]}(n)$ via its difference initial value problem, ordered matrix product, and discrete Dyson expansion (Eq. (11), Eq. (12)).
   - Exponential-splitting discretization $\mathcal{G}_N{[\vec{u}]}(n) \in SU(2)$, product formula in terms of $\cos(u_l / N)$ and $\sin(u_l / N)$, and exact relation to $\mathcal{F}_N$.
3. **Ordered Alternating Partitions with Distinct Parts & Beta Distributions (Sections 1 & 3)**:
   - Count $AQ_N(l, d)$ (Eq. (3)), expansion of $\mathcal{F}_N{[u_c]}(n)$ and inverse-DFT recovery of $AQ_N(l, d)$ (Proposition 3, Eq. (14)–(15)), Pascal-type recurrence and explicit binomial formula (Proposition 4, Eq. (16)–(17)), and the even/odd power series expansion of $\mathcal{F}_N{[u_c]}(n)$ (Corollary 1).
   - Asymptotic convergence of $\frac{d!}{N^{d-1}} AQ_N(l_N, d)$ to the Beta density (Lemma 1, Eq. (18): `tendsto_scaled_AQ_Icc` on $[0, 1]$ and `tendsto_scaled_AQ` on $(0, 1)$), the discrete Beta distribution $\operatorname{Beta}_N(a, b)$ and its convergence to $\operatorname{Beta}(a + 1, b + 1)$ with normalizing constant $c(N) = 1 + \mathcal{O}(1/N)$ (Theorem 2), and the polytope volume formula $\operatorname{Vol}(D_d(l)) = \frac{1}{d!} p_\beta(l; \cdot, \cdot)$ (Theorem 1, Eq. (2): `volume_polytopeProj_eq_Icc` for $d \ge 1, l \in [0, 1]$ and `volume_polytopeProj_eq_betaPDFReal` for $d \ge 2, l \in (0, 1)$).
4. **General Ordered Alternating Partitions & Multinomial Distribution (Sections 1 & 4)**:
   - Count $AP_N(l, d)$ of ordered alternating partitions into $d$ non-distinct parts, the alternating-sum map $\operatorname{alt} \colon \mathbb{N}^N \to \mathbb{N}$ on the $L^1$-sphere (Proposition 5), the multinomial event probability formula (Proposition 2, Eq. (22)), and the differential-operator formula for $AP_N(l, d)$ with $\mathcal{D}_d$ summing over $[0, d]^N$ (Proposition 1).

### Scope Notes & Minor Formula Discrepancies

- **Dyson series slicing & convergence (Eq. (9), Eq. (10))**: `Dyson.lean` formalizes the termwise $d$-fold simplex integrals over $\Delta_d(1)$ (`dysonTerm_ofReal_entry`, `dysonTerm_const_entry`), and `BetaAsymptotics.lean` (`volume_polytopeProj_eq_Icc`, `volume_polytopeProj_eq_betaPDFReal`) establishes the polytope volume formula $\operatorname{Vol}(D_d(l)) = \frac{1}{d!} p_\beta(l; \cdot, \cdot)$ of Theorem 1; the coarea slicing of $\Delta_d(1)$ over $l \in [0, 1]$ and `tsum` convergence of the infinite Dyson series are not assembled.
- **Theorem 1 proof strategy**: `volume_polytopeProj_eq_Icc` and `volume_polytopeProj_eq_betaPDFReal` prove the volume identity directly via unimodular increment coordinates and Euler's Beta integral rather than via the Riemann-sum limit of lattice counts inside $\widehat{D}_d(l)$, while `tendsto_scaled_AQ_Icc` and `tendsto_scaled_AQ` independently prove the discrete limit Lemma 1.
- **Formula discrepancies**: Four minor algebraic/normalization typos in `arXiv:2108.10158v1` (listed in `## Formalization Notes`) are amended in the theorem statements and accompanied by compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2108_10158/ErrataCounterexamples.lean).

## Module Map

| Source Section (`arXiv:2108.10158v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (AKNS–ZS IVP, gauge & matrices) | [`Basic.lean`](Papers/arxiv_2108_10158/Basic.lean) | `E`, `J`, `R`, `E_delta`, `E_mul_J`, `aknsMatrix`, `aknsGaugeMatrix`, `gauge_transform_aknsMatrix`, `akns_eval_one_eq_gauge`, `aknsSolution_mem_specialUnitaryGroup` |
| Sections 1–2 (Simplices, polytopes & Dyson terms) | [`Dyson.lean`](Papers/arxiv_2108_10158/Dyson.lean) | `orderedSimplex`, `polytopeHat`, `polytopeProj`, `volume_orderedSimplex`, `orderedAknsGaugeProd`, `dysonTerm`, `dysonTerm_ofReal_entry`, `dysonTerm_const_entry` |
| Section 2 (Discretizations $\mathcal{F}_N$ and $\mathcal{G}_N$) | [`DiscreteTransforms.lean`](Papers/arxiv_2108_10158/DiscreteTransforms.lean) | `discreteFRec`, `discreteF`, `discreteFRec_diff`, `discreteF_eq_prod`, `discreteF_eq_one_add_sum_powerset`, `discreteF_const`, `discreteG`, `discreteG_eq_prod_cos_sin`, `discreteG_eq_cos_mul_discreteF_tan`, `discreteG_mem_specialUnitaryGroup` |
| Section 3 (Distinct alternating partitions $AQ_N$) | [`AlternatingPartitions.lean`](Papers/arxiv_2108_10158/AlternatingPartitions.lean) | `AQ`, `discreteF_const_eq_sum_AQ`, `AQ_eq_inv_dft_discreteF_const`, `AQHat`, `AQHat_succ`, `AQHat_eq_choose`, `AQ_eq_choose_even`, `AQ_eq_choose_odd`, `generatingPoly_eq_even_add_odd` |
| Sections 1 & 3 (Beta volume & discrete Beta limit) | [`BetaAsymptotics.lean`](Papers/arxiv_2108_10158/BetaAsymptotics.lean) | `tendsto_scaled_AQ_Icc`, `tendsto_scaled_AQ`, `discreteBetaUnnorm`, `discreteBetaNormFactor`, `discreteBetaPMF`, `discreteBetaNormFactor_isBigO`, `tendsto_discreteBetaNormFactor`, `tendsto_discreteBetaPMF`, `tendsto_discreteBetaPMF_Ioo`, `volume_polytopeProj_eq_Icc`, `volume_polytopeProj_eq_betaPDFReal` |
| Sections 1 & 4 (General partitions $AP_N$ & multinomial) | [`GeneralPartitions.lean`](Papers/arxiv_2108_10158/GeneralPartitions.lean) | `alt`, `AP`, `alt_eq_of_even_zero`, `alt_replace_odd_one`, `card_piAntidiag_filter_alt_eq_AP`, `dirDerivG`, `dirDerivG_eq_sum_piAntidiag`, `inv_dft_dirDerivG`, `inv_dft_dirDerivG_simplex` |
| Sections 1 & 4 (Differential operator $\mathcal{D}_d$) | [`APExpression.lean`](Papers/arxiv_2108_10158/APExpression.lean) | `iteratedPDeriv`, `diffOpD`, `iteratedPDeriv_multinomialMonomial_eq_ite`, `iteratedPDeriv_multinomialMonomial_eval_zero_general`, `diffOpD_multinomialAltPoly`, `coordPDeriv`, `iteratedCoordPDeriv`, `diffOpDFun`, `AP_eq_diffOpD_invDftDirDerivG` |
| Formalization notes counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2108_10158/ErrataCounterexamples.lean) | `erratum1_polytopes_power_counterexample`, `erratum2a_discreteG_phase_counterexample`, `erratum2b_discreteG_tan_scale_counterexample`, `erratum2c_dirDerivG_phase_counterexample`, `erratum3_inverse_dft_normalization_counterexample`, `erratum4_discrete_beta_zero_index_counterexample` |
