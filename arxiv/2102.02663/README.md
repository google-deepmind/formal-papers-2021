# Asymptotics of Some Integrals Involving Modified Bessel and Hyper-Bessel Functions (`arXiv:2102.02663`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. B. Paris, *"Asymptotics of some integrals involving modified Bessel and hyper-Bessel functions"* (`arXiv:2102.02663`, `math.CA`, 2021-02-03), compiled from `main.tex` (lines 1–498; post-`\end{document}` lines 499–947 excluded).

## Source & Attribution

- **Title**: *Asymptotics of some integrals involving modified Bessel and hyper-Bessel functions*
- **Author(s)**: R B Paris
- **Copyright**: Copyright © 2021 R B Paris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02663 (`arXiv:2102.02663v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers.arxiv_2102_02663` and the supporting reusable modules in `PaperLib` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external megatheorem axioms.

Every analytical result in the compiled source is formalized faithfully using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including all-orders Poincaré expansions for Theorem 1, $\hat{\mathcal{I}}_n$ for `ν > -1`, Theorem 2 via `hyperBesselCoeffA`, and the full standing domain `ν > -1` in `appendix_hyperBessel_asymp_finOne`), with twelve local statement discrepancies in the source preprint repaired under sharp hypotheses and paired with formal counterexample/disproof theorems in [Formalization Notes](#formalization-notes):

- **Convergence conditions (§1–§3)**: Sharp `IntegrableOn` characterizations `n(ν + 1/2) > 1` for $\mathcal{I}_n$ and `n(ν - 1/2) > 1` for $\mathcal{K}_n$ (refuting the printed `n`-independent `ν > -1/2` and `ν > 1/2` convergence claims at `n = 1`).
- **Section 2 series & singularity remark**: Repaired $\tau^5$ exponent on the 5th term of $x(\tau)$, repaired `1035ν^3` numerator in $A_8$, and disproof of the imaginary-axis critical-point claim $\psi_I'(\pm i j_{\nu,2}') = 0$.
- **Section 3 Puiseux & asymptotic terms**: Repaired factor `1/2` in the $x^{8/3}$ term of $\psi_K(x)$ and `-g^3/8` sign in the $\tau^2$ term of $x(\tau)$ for `ν = 2/3`, and repaired `n^{14/5}` denominator in the `B_5(6/5)` term of Eq. (3.3) for `ν = 6/5`.
- **Section 4 & Appendix**: Corrected real validity domain `x < j_{\sigma, 1}` (in place of `x < p j_{\sigma, 1}^{1/p}`), restored the omitted $\gamma_2(\cdots)$ block in $A_3$ (Eq. (4.7)) for Theorem 2 (Eq. (4.8)), refuted the `j'_{\sigma, 2}` critical-point remark for $\mathcal{J}$, and corrected the sign in `\vartheta = -m/2 - \sum_{j=1}^m \sigma_j` (together with the `x^\vartheta` factor in the normalized `{}_0F_m` leading formula) in Appendix Eqs. (A.1)–(A.2).

**Empirical tables, rational enclosures, and minor typographical notes**: Tables 1, 3, and 4 report numerical quadrature benchmark errors (`n = 20, 50, 100`) and are empirical illustrations rather than mathematical theorems. For Table 2, the formalization proves exact algebraic closed forms for $B_0(\nu),\dots,B_6(\nu)$ across `ν ∈ {2/3, 6/5, 4/3}` (including exact rationals for $k \in \{0, 1, 3, 6\}$ at `ν = 6/5` and $k \in \{0, 1, 3, 5\}$ at `ν = 4/3`) together with `StirlingGamma`-derived rigorous rational enclosure brackets (`sec3CoeffB_twoThirds_table2_bounds`, `sec3CoeffB_sixFifths_table2_bounds`, `sec3CoeffB_fourThirds_table2_bounds`): these certify explicit rational intervals (widths `0.011` at `k = 1` up to `4.334` at `k = 6` for `ν = 2/3`, `0.017`–`0.132` for `ν = 6/5`, and `0.015`–`0.066` for `ν = 4/3`) rather than matching all 10–12 decimal digits printed in Table 2. For Table 4, `table4_hyperBesselFirstZero_bounds` certifies the 4-decimal enclosure `4.5079 < j_{[1/2, 3/4], 1} < 4.5080` around `4.5079255667`. Minor typographical slips that do not alter mathematical values (`main.tex:188` missing closing `)` in the numerator of $\hat{A}_5$; `main.tex:214` `dt` written for `dx`; `main.tex:442, 445, 448` minor TeX typos `\sim,`, `{}_oF_m`, `laeding`) are silently normalized.

## Module Map

- [`Papers/arxiv_2102_02663.lean`](Papers/arxiv_2102_02663/): Root entry module importing all paper submodules.
- [`Papers/arxiv_2102_02663/Defs.lean`](Papers/arxiv_2102_02663/Defs.lean): Definitions of `mathcalI`, `mathcalIHat`, and `mathcalK`, sharp integrability characterizations on `(0, ∞)`, finite-sum fractional Watson's lemma (`watson_laplace_interval`, `watson_laplace_Ioi`), and analytic/smooth local-inverse bridges.
- [`Papers/arxiv_2102_02663/ModifiedBesselI.lean`](Papers/arxiv_2102_02663/ModifiedBesselI.lean): Section 2 integrand monotonicity, global analytic phase `psiI` and inverse `invPsiI`, exact inversion coefficients `exactSec2CoeffA` (`A_0`–`A_8`), Theorem 1 (`theorem1_mathcalI_asymptotic`, `theorem1_mathcalI_explicit`, Eq. (2.4)), `phiHat` API, and Section 2 discrepancy witnesses.
- [`Papers/arxiv_2102_02663/ModifiedBesselIHat.lean`](Papers/arxiv_2102_02663/ModifiedBesselIHat.lean): Section 2 saddle-point phase `sqrtPhiHat`, even Taylor coefficients `exactSec2HatCoeffA` ($\hat{A}_0$–$\hat{A}_5$), and all-orders / explicit 6-term expansions of $\hat{\mathcal{I}}_n$ (`hatMathcalI_asymptotic`, `hatMathcalI_explicit`, Eq. (2.5), generalized to all `ν > -1`).
- [`Papers/arxiv_2102_02663/ModifiedBesselKBasic.lean`](Papers/arxiv_2102_02663/ModifiedBesselKBasic.lean): Section 3 monotonicity (`besselK_sub_besselK_pred_pos`, `strictMonoOn_mathcalKIntegrand`), `psiK` / `invPsiK` change of variables, non-integer connection series, and kernel-reducible bivariate polynomial arithmetic over `ℚ[c, y]`.
- [`Papers/arxiv_2102_02663/ModifiedBesselKPuiseux.lean`](Papers/arxiv_2102_02663/ModifiedBesselKPuiseux.lean): Real-analytic Puiseux extension `sec3ExtIntegrand` and generic `decide`-verified Laplace asymptotic transfer (`sec3_puiseux_laplace_asymptotic`).
- [`Papers/arxiv_2102_02663/ModifiedBesselK.lean`](Papers/arxiv_2102_02663/ModifiedBesselK.lean): Section 3 expansions for `ν = 2/3` (`mathcalK_two_thirds_asymptotic`, Eq. (3.2)), `ν = 6/5` (`mathcalK_six_fifths_asymptotic`, Eq. (3.3)), and `ν = 4/3` (`mathcalK_four_thirds_asymptotic`, Eq. (3.4)), rigorous Gamma bounds and Table 2 coefficient enclosures, and Section 3 discrepancy witnesses.
- [`Papers/arxiv_2102_02663/HyperBesselPhase.lean`](Papers/arxiv_2102_02663/HyperBesselPhase.lean): Section 4 hyper-Bessel integral `mathcalJ`, Aktas–Baricz–Singh bounds (`abs_theorem4_hyperBesselFirstZero_bounds`), `m = 1` Bessel reduction, repaired `A_0`–`A_4` (`hyperBesselRepairedA`), order-shift zero inequality, and phase change-of-variables reductions (Eq. (4.5)).
- [`Papers/arxiv_2102_02663/HyperBesselIntegral.lean`](Papers/arxiv_2102_02663/HyperBesselIntegral.lean): Section 4 real-analytic inverse factor `hyperBesselInvFactor`, all-orders coefficients `hyperBesselCoeffA`, all-orders derivative expansion (`deriv_invTauJ_asymptotic`, Eq. (4.6)), and Theorem 2 (`theorem2_mathcalJ_hasPoincareExpansion` at all orders, `theorem2_mathcalJ_hasPoincareExpansion_five`, `theorem2_mathcalJ_explicit`, Eq. (4.8)).
- [`Papers/arxiv_2102_02663/HyperBesselSection4Errata.lean`](Papers/arxiv_2102_02663/HyperBesselSection4Errata.lean): Section 4 statement-discrepancy witnesses (`erratum_L360_interval_exceeds_firstZero`, `hyperBesselRepairedA_sub_printedA3`, `erratum_L372_A3_discrepancy`, `erratum_L384_critical_points_disjoint`) and Table 4 first-zero enclosure (`table4_hyperBesselFirstZero_bounds`).
- [`Papers/arxiv_2102_02663/HyperBesselAppendix.lean`](Papers/arxiv_2102_02663/HyperBesselAppendix.lean): Section 4 & Appendix large-argument hyper-Bessel asymptotics (`appendix_hyperBessel_asymp`, `appendix_normHyperBessel_asymp`), `m = 1` Hankel consistency for all `ν > -1` (`appendix_hyperBessel_asymp_finOne`), and Appendix discrepancy witnesses.

### Reusable `PaperLib` Infrastructure

- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBessel`: real/complex normalized hyper-Bessel functions `Hypergeometric.normHyperBessel`, `Hypergeometric.complexNormHyperBessel`, `Hypergeometric.hyperBessel`, step coefficients `hyperBesselMu`, series derivatives, and `m = 0, 1` reductions.
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBesselZeros`: existence, positivity, Aktas–Baricz–Singh bounds, and strict antitonicity up to the first positive zero `Hypergeometric.hyperBesselFirstZero`.
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBesselMellin`: Mellin–Barnes U-contour representation (`Hypergeometric.regularizedHyperBessel_eq_uContour`) and exponential vertical-segment suppression for `m ≥ 2`.
- `PaperLib.Analysis.SpecialFunctions.ShiftedSectorialStirling`: uniform upper-half-plane `O(1 / ‖u‖)` Stirling approximation for `Complex.Gamma (u + a)` in terms of `Complex.log u`.
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.HyperBesselAsymptotics`: saddle-point large-argument asymptotics for `hyperBessel` and `normHyperBessel` (`m ≥ 2`), `m = 1` Hankel match, and phase-sign sharpness witnesses.

## Formalization Notes

Formalization notes recording mathematical statement discrepancies in R. B. Paris, *"Asymptotics of some integrals involving modified Bessel and hyper-Bessel functions"* (`arXiv:2102.02663`, `main.tex` lines 1–498). Every item below is accompanied by a compiling counterexample/disproof theorem and (where applicable) a sharp repair in `namespace Papers.arxiv_2102_02663` proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Convergence Domain of $\mathcal{I}_n$ (`main.tex:88, 107–108`)

- **Printed statement**: Claims $\mathcal{I}_n = \int_0^\infty (e^{-x} \Gamma(1+\nu) I_\nu(x) / (x/2)^\nu)^n\,dx$ converges for all $\nu > -1/2$ (and $n > 0$), writing that the integrand is $O(x^{-\nu - 1/2})$ as $x \to \infty$ (omitting the exponent $n$).
- **Repaired statement**: Because the base integrand is raised to the $n$-th power, its large-$x$ decay is $O(x^{-n(\nu + 1/2)})$; for $\nu > -1/2$, $\mathcal{I}_n$ converges iff $n(\nu + 1/2) > 1$ (`integrableOn_mathcalI_iff` in `Defs.lean`). In particular, $\mathcal{I}_n$ diverges whenever $0 < n \le (\nu + 1/2)^{-1}$.
- **Counterexample theorem**: `Papers.arxiv_2102_02663.not_integrableOn_mathcalI_zero_one` (`Defs.lean`) proves that at $\nu = 0 > -1/2$ and $n = 1 > 0$, $(e^{-x} I_0(x))^1$ is not integrable on $(0, \infty)$. Theorem 1 (`n \to \infty`) is unaffected since $n(\nu + 1/2) > 1$ holds for large $n$.

### 2. Convergence Domain of $\mathcal{K}_n$ (`main.tex:89–93, 206–208`)

- **Printed statement**: Claims $\mathcal{K}_n = \int_0^\infty ((2 e^x / \Gamma(\nu))(x/2)^\nu K_\nu(x))^{-n}\,dx$ converges for all $\nu > 1/2$ and $n > 0$, writing that the integrand is $O(x^{\nu - 1/2})$ as $x \to \infty$.
- **Repaired statement**: Because of the negative exponent $-n$, the integrand behaves as $O(x^{-n(\nu - 1/2)})$ as $x \to +\infty$; for $\nu > 1/2$, $\mathcal{K}_n$ converges iff $n(\nu - 1/2) > 1$ (`integrableOn_mathcalK_iff` in `Defs.lean`).
- **Counterexample theorem**: `Papers.arxiv_2102_02663.not_integrableOn_mathcalK_two_thirds_one` (`Defs.lean`) proves that at $\nu = 2/3 > 1/2$ and $n = 1 > 0$, the integrand is not integrable on $(0, \infty)$. The large-$n$ expansions Eqs. (3.2)–(3.4) are unaffected.

### 3. Exponent Typo in Inversion Series $x(\tau)$ (`main.tex:125`)

- **Printed statement**: Prints both the fourth and fifth terms of $x(\tau)$ with power $\tau^4$:
  `... + (8 + 3\nu)\tau^4 / (64(1+\nu)^3(2+\nu)) + (8 + \nu)\tau^4 / (128(1+\nu)^4(2+\nu)) + ...`.
- **Repaired statement**: The fifth term is the $\tau^5$ term `(8 + \nu)\tau^5 / (128(1+\nu)^4(2+\nu))`, matching `A_4 = 5(8+\nu)/(128(1+\nu)^4(2+\nu))` in `main.tex:133` and Theorem 1 (`main.tex:146`).
- **Counterexample theorems**: `Papers.arxiv_2102_02663.iteratedDeriv_five_invPsiI_eq` and `Papers.arxiv_2102_02663.printedSec2Tau4Coeff_ne_exact` (`ModifiedBesselI.lean`) prove for all $\nu > -1/2$ that the $\tau^5$ Taylor coefficient of `invPsiI ν` at $0$ is `(8 + \nu)/(128(1+\nu)^4(2+\nu)) ≠ 0`, and that the sum of the two printed $\tau^4$ coefficients differs from the exact $\tau^4$ Taylor coefficient.

### 4. Coefficient $A_8$ Numerator (`main.tex:135`)

- **Printed statement**: Gives the $\nu^3$ term inside the numerator of $A_8$ as `+ 1025 \nu^3`:
  `A_8 = 3(6816 - 11740\nu - 4770\nu^2 + 1025\nu^3 + 119\nu^4) / (32768(1+\nu)^8(2+\nu)^2(3+\nu)(4+\nu))`.
- **Repaired statement**: The exact $\nu^3$ coefficient is `+ 1035 \nu^3` (`exactSec2CoeffA ν 8` in `ModifiedBesselI.lean`, verified by `iteratedDeriv_deriv_invPsiI_eq_exactSec2CoeffA`).
- **Counterexample theorem**: `Papers.arxiv_2102_02663.printedSec2A8_ne_exactSec2A8` (`ModifiedBesselI.lean`) proves at $\nu = 1$ that `printedSec2A8 1 ≠ exactSec2CoeffA 1 8` and `printedSec2A8 1 ≠ iteratedDeriv 8 (deriv (invPsiI 1)) 0 / 8!`.

### 5. Singularity Remark for $dx/d\tau$ on the Imaginary Axis (`main.tex:137`)

- **Printed statement**: States that `x = \pm i j'_{\nu, 2}` (where $j'_{\nu, 2}$ is the second positive zero of $J'_\nu(x)$) is the nearest point in the mapping $x \mapsto \tau$ where $dx/d\tau$ is singular.
- **Disproof on the imaginary axis**: For $g(z) = \Gamma(1+\nu) I_\nu(z)/(z/2)^\nu$ and $\psi_I(z) = z - \log g(z)$, on the entire imaginary axis $z = i y$ ($y \in \mathbb{R}$) $g(i y)$ is real and $g'(i y)$ is purely imaginary, so at every $y \in \mathbb{R}$ where $g(i y) \ne 0$, one has $\mathrm{Re}(\psi_I'(i y)) = \mathrm{Re}(1 - g'(i y)/g(i y)) = 1$, hence $\psi_I'(i y) \ne 0$. (In particular, zeros of $J'_\nu(y)$ do not produce vanishing of $\psi_I'(i y)$ or critical-point branch singularities of $dx/d\tau$ on $i\mathbb{R}$.)
- **Counterexample theorems**: `Papers.arxiv_2102_02663.not_psiI_deriv_eq_zero_on_imag`, `Papers.arxiv_2102_02663.not_local_branch_deriv_eq_zero_on_imag`, and `Papers.arxiv_2102_02663.not_psiIComplex_deriv_eq_zero_on_imag` (`ModifiedBesselI.lean`).

### 6. Missing Factor $1/2$ in $\psi_K(x)$ for $\nu = 2/3$ (`main.tex:221`)

- **Printed statement**: Prints `- g^2 (x/2)^{8/3}` in the small-$x$ expansion of $\tau = \psi_K(x)$ at $\nu = 2/3$.
- **Repaired statement**: The second-order logarithm term is `-\frac{1}{2} g^2 (x/2)^{8/3}`, proved through $x^4$ with $O(x^{13/3})$ remainder in `psiK_two_thirds_asymptotic` (`ModifiedBesselK.lean`).
- **Counterexample theorem**: `Papers.arxiv_2102_02663.printed_psiK_two_thirds_e221_false` (`ModifiedBesselK.lean`) refutes the printed formula against `psiK (2 / 3)` at order $o(x^{8/3})$ as $x \to 0^+$.

### 7. Sign Error in Inverse Series $x(\tau)$ for $\nu = 2/3$ (`main.tex:223`)

- **Printed statement**: Prints `+(g^3 / 8 - 3 / 4)\tau^2` in the Puiseux inversion $x(\tau)$ for $\nu = 2/3$.
- **Repaired statement**: The exact $\tau^2$ coefficient is `(-g^3 / 8 - 3 / 4)`, proved through $\tau^{7/3}$ with $O(\tau^{8/3})$ remainder in `invPsiK_two_thirds_asymptotic` (`ModifiedBesselK.lean`). (Table 2 and Eq. (3.2) already use the exact numerical coefficients.)
- **Counterexample theorem**: `Papers.arxiv_2102_02663.printed_invPsiK_two_thirds_e223_false` (`ModifiedBesselK.lean`) refutes the printed formula against `invPsiK (2 / 3)` at order $o(\tau^2)$ as $\tau \to 0^+$.

### 8. Exponent Typo in Eq. (3.3) for $\nu = 6/5$ (`main.tex:265`)

- **Printed statement**: Writes `B_5(6/5) \Gamma(19/5) / n^{16/5}` inside $n^{-1}\{\cdots\}$ in Eq. (3.3).
- **Repaired statement**: Integrating `B_5(6/5) \tau^{14/5}` (`main.tex:262`) against $e^{-n\tau}$ produces `B_5(6/5)\Gamma(19/5)/n^{19/5} = n^{-1} \cdot B_5(6/5)\Gamma(19/5)/n^{14/5}`, so the denominator inside $n^{-1}\{\cdots\}$ is $n^{14/5}$ (`mathcalK_six_fifths_asymptotic` in `ModifiedBesselK.lean`, proving the `O(n^{-21/5})` bound).
- **Counterexample theorem**: `Papers.arxiv_2102_02663.printed_e43_false` (`ModifiedBesselK.lean`) refutes the printed formula at order $o(n^{-19/5})$ as $n \to \infty$.

### 9. Validity Interval of $\tau^p = \psi(x)$ (`main.tex:360`)

- **Printed statement**: Claims the small-$x$ power-series expansion of $\tau^p = \psi(x) = -\log {}_0F_m(-(x/p)^p)$ is valid in $x < p (j_{\vec\sigma, 1})^{1/p}$.
- **Repaired statement**: Because the nearest real positive zero of ${}_0F_m(-(x/p)^p)$ is $j_{\vec\sigma, 1}$ (and not $p (j_{\vec\sigma, 1})^{1/p}$), the real series for $\psi(x)$ converges on $0 \le x < j_{\vec\sigma, 1}$. When $(j_{\vec\sigma, 1})^{p-1} < p^p$, the printed bound $p (j_{\vec\sigma, 1})^{1/p}$ strictly exceeds $j_{\vec\sigma, 1}$, entering values where ${}_0F_m(-(x/p)^p) < 0$.
- **Counterexample theorem**: `Papers.arxiv_2102_02663.erratum_L360_interval_exceeds_firstZero` (`HyperBesselSection4Errata.lean`) constructs `m = 1, \sigma = ![-1 / 2]` (`j_{\sigma, 1} = \pi / 2`) and exhibits `x = 2` with `j_{\sigma, 1} < 2 < 2 (j_{\sigma, 1})^{1/2}` where `normHyperBessel σ 2 < 0`.

### 10. Omitted $\gamma_2(\cdots)$ Tail Block in $A_3$ (`main.tex:372`, Eq. (4.7))

- **Printed statement**: Gives $A_3 = \frac{1}{48}\{p+1 - (p+1)(4p+3)\gamma_2 + 3(2p+1)(3p+1)\gamma_2^2 - 4p(2p+1)\gamma_2\gamma_3\}$.
- **Repaired statement**: Series inversion gives an additional term `-\gamma_2((1 + 9p + 20p^2)\gamma_2^2 - 4p(4p+1)\gamma_2\gamma_3 + 2p^2\gamma_3\gamma_4)` inside the `1/48` braces (`hyperBesselRepairedA σ 3`, matching Table 4 at `k = 3`; the algebraic difference is verified in `hyperBesselRepairedA_sub_printedA3`). `theorem2_mathcalJ_explicit` and `theorem2_mathcalJ_hasPoincareExpansion_five` (`HyperBesselIntegral.lean`) establish Eq. (4.8) with `hyperBesselRepairedA`, and `theorem2_mathcalJ_hasPoincareExpansion` establishes the all-orders Poincaré expansion via `hyperBesselCoeffA`.
- **Counterexample theorem**: `Papers.arxiv_2102_02663.erratum_L372_A3_discrepancy` (`HyperBesselSection4Errata.lean`) proves `hyperBesselPrintedA3 ≠ hyperBesselRepairedA _ 3` at both `m = 1, \sigma = ![0]` (exact difference `-161/1152`) and `m = 2, \sigma = ![1/2, 3/4]`, and shows that substituting `hyperBesselPrintedA3` into Eq. (4.8) violates the $O(n^{-(4 + 1/2)})$ remainder as $n \to \infty$.

### 11. Critical-Point & Singularity Remark for Section 4 (`main.tex:384`)

- **Printed statement**: Claims $dx/d\tau$ is nearest-singular at $x = j'_{\vec\sigma, 2}$, identified as the second positive zero of the derivative of the hyper-Bessel function interlacing between $j_{\vec\sigma, 1}$ and $j_{\vec\sigma, 2}$.
- **Disproof witness**: The phase $\psi(x) = -\log \mathcal{J}_{\vec\sigma}(x)$ is formed from the normalized hyper-Bessel function $\mathcal{J}_{\vec\sigma}(x) = {}_0F_m(-(x/(m+1))^{m+1})$, whose critical points differ from those of the unnormalized $J_{\vec\sigma}(x)$ when $\sum \sigma_j \ne 0$, and moreover $\mathcal{J}_{\vec\sigma}$ already has a logarithmic singularity (zero crossing) at $j_{\vec\sigma, 1} < j_{\vec\sigma, 2}$.
- **Counterexample theorem**: `Papers.arxiv_2102_02663.erratum_L384_critical_points_disjoint` (`HyperBesselSection4Errata.lean`) proves for `m = 1, \sigma = ![-1 / 2]` that for all $x > 0$, critical points of `normHyperBessel σ` ($\sin x = 0$) and of `hyperBessel σ` ($2x\sin x + \cos x = 0$) are disjoint, and `hyperBesselFirstZero σ < \pi` with `normHyperBessel σ \pi = -1 < 0`.

### 12. Sign of $\sum \sigma_j$ in $\vartheta$ and $x^\vartheta$ Factor in Appendix (`main.tex:328, 432` [Eq. (A.1)], `436, 446, 450` [Eq. (A.2)])

- **Printed statement**: Eq. (A.1) (`main.tex:432`) sets `\vartheta = -\frac{1}{2}m + \sum_{j=1}^m \sigma_j` (with `A_0 = (2\pi)^{-m/2} \kappa^{-1/2 - \vartheta}`), which is substituted into the cosine phase of Eq. (A.2) (`main.tex:328, 450`) and into both the amplitude $x^\vartheta$ and cosine phase of `main.tex:446` for `{}_0F_m(-(x/\kappa)^\kappa)`.
- **Repaired statement**: In the Paris–Kaminski asymptotic expansion for `{}_0F_m`, the denominator parameters $b_j = \sigma_j + 1$ enter with a minus sign, giving `\vartheta = -\frac{1}{2}m - \sum_{j=1}^m \sigma_j` (`Hypergeometric.hyperBesselAsympTheta σ`). Under this repaired $\vartheta$:
  1. `appendix_hyperBessel_asymp` (`HyperBesselAppendix.lean`) proves Eq. (A.2) (`main.tex:328, 449–452`) for all $m \ge 2$ and $\sigma_j > -1$.
  2. `appendix_normHyperBessel_asymp` proves `main.tex:446` for `{}_0F_m(-(x/\kappa)^\kappa)` with amplitude $x^\vartheta = x^{-m/2 - \sum \sigma_j}$.
  3. `appendix_hyperBessel_asymp_finOne` recovers the classical Bessel $J_\nu(x)$ leading behavior (`main.tex:454–455`) across the full standing domain $\nu > -1$.
- **Counterexample theorems**: `Papers.arxiv_2102_02663.erratum_L432_L450_theta_sign` (`HyperBesselAppendix.lean`) refutes the printed `\vartheta = -m/2 + \sum \sigma_j` cosine phase in Eq. (A.2) at `m = 1, \sigma = ![1]` and `m = 2, \sigma = ![1, 0]`; `Papers.arxiv_2102_02663.erratum_L446_normHyperBessel_scale` refutes the printed `main.tex:446` asymptotic at `m = 2, \sigma = ![1, 0]` relative to both the true scale $x^{-2} e^{x\cos(\pi/3)}$ and the printed scale $x^{\vartheta_{\mathrm{printed}}} e^{x\cos(\pi/3)} = e^{x\cos(\pi/3)}$.
