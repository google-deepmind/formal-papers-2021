# Formalization of `arXiv:2106.00902`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: On the necessary and sufficient conditions for Peng's law of large numbers under sublinear expectations
- **Authors**: Xinpeng Li, Gaofeng Zong
- **Source**: `arXiv:2106.00902v2` (`https://arxiv.org/abs/2106.00902`, `main.tex`)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)

## Formalization Notes

### 1. Exponent Scaling in `Example 4.7` (`main.tex` lines 365–371)

- **Source location**: `main.tex` (`arXiv:2106.00902v2`), Section 4, `Example 4.7`, lines 365–371.
- **Note**: In `Example 4.7`, the authors define $\Omega = \mathbb{N}$, $X(j) = j$, and $\mathcal{P} = \{P_m : m \in \mathbb{N}\}$ with $P_1(\{1\}) = 1$ and, for $m \geq 2$,
  $$P_m(\{1\}) = 1 - \frac{1}{m^2}, \qquad P_m(\{km\}) = \frac{1}{m^3} \quad (k = 1, 2, \dots, m),$$
  and claim that $\lim_{n \to \infty} \mathbb{E}^{\mathcal{P}}[\psi_n(X)] = 0$ while $\lim_{\lambda \to \infty} \mathbb{E}^{\mathcal{P}}[(|X| - \lambda)^+] = \frac{1}{2} \neq 0$.
  With the polynomial atom positions $km$ and weights $1/m^3$, evaluating at $n = m^2$ ($m \geq 2$) under $P_{2m}$ gives $k(2m) \geq 2m^2 \geq m^2$ for all $k \in \{m, \dots, 2m\}$, so
  $$\mathbb{E}^{\mathcal{P}}[\psi_{m^2}(X)] \geq E_{P_{2m}}[\psi_{m^2}(X)] \geq \sum_{k=m}^{2m} \frac{1}{(2m)^3} \cdot m^2 = \frac{m + 1}{8m} \geq \frac{1}{8} \geq \frac{1}{16},$$
  and hence $\lim_{n \to \infty} \mathbb{E}^{\mathcal{P}}[\psi_n(X)] \neq 0$.
- **Lean counterexample**: [`Papers.arxiv_2106_00902.example47Orig_upperExpectation_psiCutoff_sq_ge`](Papers/arxiv_2106_00902/Examples.lean) and [`Papers.arxiv_2106_00902.not_tendsto_example47Orig_psiCutoff`](Papers/arxiv_2106_00902/Examples.lean).
- **Formalized statement**: Replacing the polynomial support/weights with dyadic atoms $2^k$ ($k = 1, \dots, M$, $M = m + 1 \geq 2$) carrying weights $P_m(\{2^k\}) = \frac{1}{2 M \cdot 2^k}$ and $P_m(\{1\}) = 1 - \sum_{k=1}^M \frac{1}{2 M \cdot 2^k}$ preserves both conclusions of `Example 4.7`:
  $$\lim_{n \to \infty} \mathbb{E}^{\mathcal{P}}[\psi_n(X)] = 0 \qquad \text{and} \qquad \lim_{\lambda \to \infty} \mathbb{E}^{\mathcal{P}}[(|X| - \lambda)^+] = \frac{1}{2} \neq 0,$$
  formalized in [`Papers.arxiv_2106_00902.tendsto_example47_upperExpectation_psiCutoff`](Papers/arxiv_2106_00902/Examples.lean) and [`Papers.arxiv_2106_00902.tendsto_example47_upperExpectation_tailExcess`](Papers/arxiv_2106_00902/Examples.lean).

### 2. Test-Function Class $C_b(\mathbb{R})$ vs. $C_{b,\mathrm{Lip}}(\mathbb{R})$ in `Theorem 4.6` (`main.tex` lines 271–295, 349–360)

- **Source location**: `main.tex` (`arXiv:2106.00902v2`), Section 4, `Definition 4.1` (lines 271–295) and `Theorem 4.6` (eq. `(4.3)`, lines 349–360).
- **Note**: `Theorem 4.6` (eq. `(4.3)`) is stated in the source preprint for all $\varphi \in C_b(\mathbb{R})$, whereas `Definition 4.1` only requires the random-variable space $\mathcal{H}$ to be closed under compositions $\varphi(X_1, \dots, X_n)$ for $\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R}^n)$. Under `Definition 4.1` alone, $\varphi(S_n / n)$ need not belong to $\mathcal{H}$ for general $\varphi \in C_b(\mathbb{R})$: on $\Omega = \mathbb{R}$ with $\mathcal{H}$ the space of globally Lipschitz functions, $\mathbb{E}[f] = f(0)$, $X_i(\omega) = \omega$, and $\varphi(x) = \min(1, \sqrt{|x|}) \in C_b(\mathbb{R})$, the sequence $\{X_i\}$ is i.i.d. and satisfies conditions `(i)`–`(iii)` of `Theorem 4.6` with $\underline{\mu} = \overline{\mu} = 0$, yet $\varphi(S_n / n) = \varphi \notin \mathcal{H}$ for every $n \geq 1$.
- **Lean counterexample**: [`Papers.arxiv_2106_00902.exists_sublinearSpace_not_mem_vars_comp_boundedContinuous`](Papers/arxiv_2106_00902/Examples.lean).
- **Formalized statements**: Both sharp forms of `Theorem 4.6` (eq. `(4.3)`) are formalized without extra tightness assumptions:
  - [`Papers.arxiv_2106_00902.tendsto_exp_comp_sum_div_iff`](Papers/arxiv_2106_00902/SublinearLLN.lean) proves the full equivalence unconditionally under `Definition 4.1` for all $\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R})$ (`IsBoundedLip`).
  - [`Papers.arxiv_2106_00902.tendsto_exp_comp_sum_div_iff_boundedContinuous`](Papers/arxiv_2106_00902/SublinearLLN.lean) proves the literal eq. `(4.3)` equivalence over all $\varphi \in C_b(\mathbb{R})$ (`ℝ →ᵇ ℝ`) under the minimal well-posedness hypothesis $\varphi(S_n / n) \in \mathcal{H}$, extending the canonical expectation identity from $C_{b,\mathrm{Lip}}(\mathbb{R})$ to $C_b(\mathbb{R})$ via [`Papers.arxiv_2106_00902.exp_comp_eq_upperExpectation_of_boundedLip_eq`](Papers/arxiv_2106_00902/CredalRepresentation.lean).

## Source & Attribution

- **Title**: *On the necessary and sufficient conditions for Peng's law of large numbers under sublinear expectations*
- **Author(s)**: Xinpeng Li, Gaofeng Zong
- **Copyright**: Copyright © 2021 Xinpeng Li, Gaofeng Zong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00902 (`arXiv:2106.00902`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, and examples in the compiled text of `arXiv:2106.00902v2` (Sections 2–4 and Section 5 proofs):

1. **Canonical kernel-generated credal model (`Section 2`)**:
   - Canonical sample space $\Omega = \mathbb{R}^{\mathbb{N}}$, coordinate random variables $X_i(\omega) = \omega_i$, partial sums $S_n = \sum_{i < n} X_i$, and natural filtration $\{\mathcal{F}_n\}_{n \in \mathbb{N}}$.
   - Kernel-generated credal families $\mathcal{P}$ constructed via the Ionescu–Tulcea trajectory measure (`Kernel.trajMeasure`, eq. `(2.1)`), including i.i.d. product realizations.
   - Two-sided conditional expectation bounds $-\mathbb{E}^{\mathcal{P}}[-\varphi(X_i)] \leq E_P[\varphi(X_i) \mid \mathcal{F}_{i-1}] \leq \mathbb{E}^{\mathcal{P}}[\varphi(X_i)]$ (`Proposition 2.1`, eq. `(2.2)`).
   - Ottaviani's maximal inequality (`Proposition 2.3`) and its shifted-block form on canonical i.i.d. credal families.
2. **Laws of large numbers on canonical space (`Section 3`)**:
   - Weak law of large numbers with moving interval $[\underline{\mu}_n, \overline{\mu}_n]$ (`Theorem 3.1`, equations `(3.1)` and `(3.2)`), proved via truncated martingale differences, Chebyshev's inequality, layer-cake second-moment estimates, and convex-compact realization of intermediate means.
   - Necessary and sufficient conditions for Peng's law of large numbers on canonical space (`Theorem 3.2`, equation `(3.3)`): convergence of $\mathbb{E}^{\mathcal{P}}[\varphi(S_n / n)]$ to $\max_{\underline{\mu} \leq \mu \leq \overline{\mu}} \varphi(\mu)$ for all $\varphi \in C_b(\mathbb{R})$ holds if and only if $n V(|X_0| \geq n) \to 0$, $\overline{\mu}_n \to \overline{\mu}$, and $\underline{\mu}_n \to \underline{\mu}$.
3. **Laws of large numbers on general sublinear expectation spaces (`Section 4`)**:
   - Peng's axiomatic sublinear expectation spaces $(\Omega, \mathcal{H}, \mathbb{E})$ over $C_{b,\mathrm{Lip}}$ (`Definition 4.1`), sublinear distributions, identical distribution (`Definition 4.2`), and sequential Peng independence (`Definition 4.3`).
   - Automatic tightness of every $X \in \mathcal{H}$ (`IsTightDist.of_mem_vars`) and the unique weakly compact, convex Borel credal representation `(4.1)` via one-point compactification, Riesz–Markov–Kakutani, and weak-dual Hahn–Banach separation.
   - Canonical reduction of finite-dimensional $C_{b,\mathrm{Lip}}$ expectations of an i.i.d. sequence on $(\Omega, \mathcal{H}, \mathbb{E})$ to `canonicalIIDLawSet` (`Proposition 4.4`) via finite-grid piecewise step kernels.
   - Smooth-ramp truncation cutoff $\psi_n(x) = \max(0, \min(n, n(|x| - (n - 1))))$, variational sup-convolution formula `(4.2)`, and indicator sandwich (`Proposition 4.5`).
   - Necessary and sufficient conditions for Peng's law of large numbers on general sublinear expectation spaces (`Theorem 4.6`, equation `(4.3)`), both unconditionally for $\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R})$ and literally for $\varphi \in C_b(\mathbb{R})$ under $\varphi(S_n / n) \in \mathcal{H}$.
   - Separating examples (`Examples 4.7` and `4.8`), including a repaired realization of `Example 4.7` alongside formal counterexamples for the literal polynomial exponents in `Example 4.7` and for implicit $C_b(\mathbb{R})$ closure under `Definition 4.1` (see `## Formalization Notes`).

## Section-to-Module Map

| Source Reference (`main.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2, eq. `(2.1)`, `Proposition 2.1` (eq. `(2.2)`) | [`Papers/arxiv_2106_00902/CanonicalSpace.lean`](Papers/arxiv_2106_00902/CanonicalSpace.lean) | `CanonicalSpace`, `canonicalRV`, `canonicalPartialSum`, `canonicalFiltration`, `canonicalLawSet`, `canonicalIIDLawSet`, `productMeasure_mem_canonicalIIDLawSet`, `condExp_canonicalRV_le_upperExpectation`, `neg_upperExpectation_neg_le_condExp_canonicalRV` |
| Section 2, `Proposition 2.3` | [`Papers/arxiv_2106_00902/Ottaviani.lean`](Papers/arxiv_2106_00902/Ottaviani.lean) | `ottaviani_inequality`, `ottaviani_inequality_sup'`, `ottaviani_inequality_iSup`, `ottaviani_inequality_shift` |
| Section 3, `Theorem 3.1` (truncated means & realization) | [`Papers/arxiv_2106_00902/CanonicalTruncMean.lean`](Papers/arxiv_2106_00902/CanonicalTruncMean.lean) | `truncRV`, `upperTruncMean`, `lowerTruncMean`, `lowerTruncMean_le_upperTruncMean`, `exists_mem_canonicalIIDLawSet_integral_truncRV_eq` |
| Section 3, `Theorem 3.1` (martingale Chebyshev & layer-cake) | [`Papers/arxiv_2106_00902/CanonicalMartingaleChebyshev.lean`](Papers/arxiv_2106_00902/CanonicalMartingaleChebyshev.lean) | `truncMartingaleDiff`, `measureReal_abs_sum_truncMartingaleDiff_div_ge_le`, `measureReal_canonicalPartialSum_ne_trunc_le`, `tendsto_div_mul_upperExpectation_truncRV_sq` |
| Section 3, `Theorem 3.1` (eqs. `(3.1)` and `(3.2)`) | [`Papers/arxiv_2106_00902/CanonicalWLLN.lean`](Papers/arxiv_2106_00902/CanonicalWLLN.lean) | `tendsto_lowerProb_canonicalPartialSum_div_mem_Icc`, `tendsto_upperExpectation_canonicalPartialSum_div_sub_max` |
| Section 3, `Theorem 3.2` (eq. `(3.3)`) | [`Papers/arxiv_2106_00902/CanonicalPengLLN.lean`](Papers/arxiv_2106_00902/CanonicalPengLLN.lean) | `tendsto_upperExpectation_canonicalPartialSum_div_iff`, `tendsto_upperExpectation_canonicalPartialSum_div_iff_boundedLip` |
| Section 4, `Definitions 4.1–4.3` | [`Papers/arxiv_2106_00902/SublinearSpace.lean`](Papers/arxiv_2106_00902/SublinearSpace.lean) | `IsBoundedLip`, `exists_isBoundedLip_approx_on_Icc`, `SublinearExpectationSpace`, `sublinearDistSpace`, `IsIdenticallyDistributed`, `IsIndepNext`, `IsIndepSeq`, `IsIIDSeq`, `IsBoundedLip.exp_snoc` |
| Section 4, eq. `(4.1)` credal representation | [`Papers/arxiv_2106_00902/CredalRepresentation.lean`](Papers/arxiv_2106_00902/CredalRepresentation.lean) | `IsTightDist`, `IsTightDist.of_mem_vars`, `IsTightDist.of_psiCutoff_tendsto`, `exp_comp_eq_upperExpectation_of_boundedLip_eq`, `exists_weaklyCompact_convex_credal_rep` |
| Section 4, `Proposition 4.5` (eq. `(4.2)`) | [`Papers/arxiv_2106_00902/TruncationCutoff.lean`](Papers/arxiv_2106_00902/TruncationCutoff.lean) | `psiCutoff`, `psiCutoff_eq_sSup`, `psiCutoff_isBoundedLip`, `indicator_le_psiCutoff_le_indicator` |
| Section 4, `Proposition 4.4`, `Theorem 4.6` (eq. `(4.3)`) | [`Papers/arxiv_2106_00902/SublinearLLN.lean`](Papers/arxiv_2106_00902/SublinearLLN.lean) | `iid_sublinear_eq_canonical_upperExpectation`, `tendsto_exp_comp_sum_div_iff`, `tendsto_exp_comp_sum_div_iff_boundedContinuous` |
| Section 4, `Examples 4.7` and `4.8` | [`Papers/arxiv_2106_00902/Examples.lean`](Papers/arxiv_2106_00902/Examples.lean) | `tendsto_example47_upperExpectation_psiCutoff`, `tendsto_example47_upperExpectation_tailExcess`, `example47Orig_upperExpectation_psiCutoff_sq_ge`, `not_tendsto_example47Orig_psiCutoff`, `example48_upperExpectation_testFun_partialSum`, `not_tendsto_example48_pengLLN`, `exists_sublinearSpace_not_mem_vars_comp_boundedContinuous` |
