# Formalization of `arXiv:2110.00638v1`: Generalized Dirichlet Integrals via Tempered Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Sign of the Formal Convention $0^{m-1}\ln(i \cdot 0)$ at $m = 1$ (Remark 2.1, Line 274)

- **Location**: Cyril Belardinelli, *A short study of generalized Dirichlet Integrals via tempered distributions*, `arXiv:2110.00638v1`, Section 2, Remark 2.1, line 274 (and the unnumbered unified formula on line 279).
- **Statement in source**: To write the unified formula
  $$I(m, n) = \frac{i^{m-n+1}}{2^n (m-1)!} \sum_{l=0}^n (-1)^l \binom{n}{l} (n - 2l)^{m-1} \ln[i(2l - n)]$$
  for all $n \ge m \ge 1$ without case distinction, line 274 defines
  $$0^{m-1} \ln(i \cdot 0) := +\infty \quad (m = 1),$$
  citing the unsigned limit $\lim_{x \to 0} x^{m-1} \ln(ix) = \infty$ ($m = 1$, line 285).
- **Note**: For $m = 1$ and even $n = 2k \ge 2$, the middle term $l = k$ ($2l = n$) has prefactor
  $$\frac{i^{2 - 2k}}{2^{2k} \cdot 0!} (-1)^k \binom{2k}{k} = -\frac{1}{2^{2k}}\binom{2k}{k} < 0$$
  (since $i^{2 - 2k} (-1)^k = -1$). Substituting $0^0 \ln(i \cdot 0) := +\infty$ into line 279 therefore yields $-\infty$, whereas $I(1, 2k) = \int_0^\infty \frac{\sin^{2k} x}{x}\,\mathrm{d}x = +\infty$ (and indeed $\lim_{x \to 0} \mathrm{Re}\ln(ix) = \lim_{x \to 0} \ln|x| = -\infty$).
- **Counterexample & repair in Lean**:
  - `remark_unified_formula_one_two_prefactor` in [Examples.lean](Papers/arxiv_2110_00638/Examples.lean) verifies at $(m, n) = (1, 2)$ that the $l = 1$ prefactor equals $-1/2$.
  - `tendsto_re_log_I_mul_atBot` in [ClosedForm.lean](Papers/arxiv_2110_00638/ClosedForm.lean) proves $\lim_{x \to 0} \mathrm{Re}\ln(ix) = -\infty$ (so the signed real-part convention $0^0 \ln(i \cdot 0) := -\infty$ restores $(-1/2)(-\infty) = +\infty$), while `improperDirichletIntegral_one_even_tendsto_atTop` in [MainTheorems.lean](Papers/arxiv_2110_00638/MainTheorems.lean) proves $\lim_{R \to \infty} \int_0^R \frac{\sin^n x}{x}\,\mathrm{d}x = +\infty$ for all even $n \ge 2$, and `dirichletClosedForm_one_eq_unified_sum` / `improperDirichletIntegral_one_odd_eq_unified_sum` verify line 279 in $\mathbb{C}$ for all odd $n$.

## Source & Attribution

- **Title**: *A short study of generalized Dirichlet Integrals via tempered distributions*
- **Author(s)**: Cyril Belardinelli
- **Copyright**: Copyright © 2021 Cyril Belardinelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00638v1 (`arXiv:2110.00638v1`, submitted 2021-10-01); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, corollaries, main theorems (`Eqs. (1.1)–(1.6)` and `Eqs. (2.1)–(2.6)`), Remark 2.1 identities (including the $m = 1$ sign correction documented in `## Formalization Notes`), Appendix A tempered-distribution Fourier transforms (`Eq. (A.1)`), Appendix B alternating binomial identities, and all 15 Example 1.1 evaluations in Cyril Belardinelli's preprint `arXiv:2110.00638v1`.

All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero new `axiom` declarations, and zero external `megatheorem` axioms.

## Module Architecture

Every declaration in this directory lives in `namespace Papers.arxiv_2110_00638` and builds on Mathlib's `SchwartzMap`, `TemperedDistribution`, `Real.eulerMascheroniConstant`, and `PaperLib` carriers (`Real.balancedHeaviside` in `PaperLib.Analysis.Complex.SokhotskiLimit`, `TemperedDistribution.heavisideReal` and `TemperedDistribution.diracDeriv1D` in `PaperLib.Analysis.Distribution.OneDimDistribution`, and `SchwartzMap.fourierPhysCLM` / `TemperedDistribution.fourierPhysCLM` in `PaperLib.Analysis.Distribution.Lizorkin`):

- [Combinatorics.lean](Papers/arxiv_2110_00638/Combinatorics.lean): Euler binomial expansion of $\sin^n x$ (`Eq. (2.4)`) and $\sin^n x \, e^{-\varepsilon x}$, Appendix B alternating binomial sum identities via iterated polynomial derivatives of $(1 - X)^n$, and $\ln(ir) = \ln|r| + i\frac{\pi}{2}\mathrm{sign}(r)$.
- [ClosedForm.lean](Papers/arxiv_2110_00638/ClosedForm.lean): Closed-form expression `dirichletClosedForm` (`Eqs. (1.3)–(1.4)`), Remark 2.1 unified summation formulas (`m ≥ 2` and `m = 1, Odd n`), two-sided punctured $x \to 0$ limiting justifications, even/odd parity forms, and reality.
- [Distributions.lean](Papers/arxiv_2110_00638/Distributions.lean): Heaviside unit step function/distribution, Cauchy principal value `pvInvDist` and Hadamard finite-part distributions `pfAbsInvDist` and `heavisideDivPowDist`, Appendix A $\varepsilon \to 0^+$ truncation limits and distributional decompositions, Dirac derivative bridge `realToFin1CLE_diracDeriv` with $x^n \delta^{(n)} = (-1)^n n!\,\delta$, and Lemma 2.1 (`iteratedDeriv_heavisideDivXDist`).
- [FourierTransform.lean](Papers/arxiv_2110_00638/FourierTransform.lean): Angular-frequency Fourier transform `paperFourierDist` (`TemperedDistribution.fourierPhysCLM ℝ ℂ`), derivative rules (`Eq. (2.2)`, `Eq. (2.3)`), Corollary 2.1 (`paperFourierDist_heavisideDivPowDist`, `Eq. (2.1)`), and the Section 1.1 scaled Dirichlet integral $\int_0^\infty \frac{\sin(kx)}{x}\,\mathrm{d}x = \frac{\pi}{2}\mathrm{sign}(k)$.
- [AppendixFourier.lean](Papers/arxiv_2110_00638/AppendixFourier.lean): Appendix A Fourier transform $\mathscr{F}[\mathrm{PV}\frac{1}{x}] = -i\pi\,\mathrm{sign}(k)$, Euler–Mascheroni integral representation for $\gamma$, and complex Frullani integral.
- [AppendixFourierTransforms.lean](Papers/arxiv_2110_00638/AppendixFourierTransforms.lean): Appendix A explicit formulas $\mathscr{F}[\frac{\Theta(x)}{x}](k) = -\gamma - \ln(ik)$ (`Eq. (1.6)`) and $\mathscr{F}[\mathrm{Pf}\frac{1}{|x|}](k) = -2\gamma - 2\ln|k|$ (`Eq. (A.1)`), regular-distribution density `fourierHeavisideDivPowRep` from Corollary 2.1 + `Eq. (1.6)`, and Section 1.1 `Eq. (1.5)` in both pointwise and distributional forms.
- [DampedDirichlet.lean](Papers/arxiv_2110_00638/DampedDirichlet.lean): Laplace-damped generalized Dirichlet integral $I_\varepsilon(m, n)$, `Eq. (2.5)` (`dampedDirichletIntegral_eq_fourierRep_sum`) and `Eq. (2.6)` (`dampedDirichletIntegral_eq_explicit_sum`), together with the $\varepsilon \to 0^+$ limit (`tendsto_dampedDirichletExplicitSum_nhdsGT_zero`).
- [MainTheorems.lean](Papers/arxiv_2110_00638/MainTheorems.lean): Definitions (`generalizedDirichletIntegral`, `HasImproperDirichletIntegral`, `improperDirichletIntegral`, `Eq. (1.1)`), absolute convergence for $n \ge m \ge 2$ (`integrableOn_sin_pow_div_pow`), non-absolute convergence for $m = 1, n \ge 1$ (`not_integrableOn_sin_pow_div_self`), classical Dirichlet integral (`Eq. (1.2)`), Main Theorem 1 (`Eq. (1.3)`), Main Theorem 2 (`Eq. (1.4)` — divergence for even $n \ge 2$ and closed form for odd $n$), and Remark 2.1 integral parity/unified identities.
- [Examples.lean](Papers/arxiv_2110_00638/Examples.lean): Verification of all 15 entries in Example 1.1 ($I(1,1)$ through $I(5,7)$, including divergence of $I(1,2)$) and the $(m, n) = (1, 2)$ prefactor witness for Remark 2.1.
