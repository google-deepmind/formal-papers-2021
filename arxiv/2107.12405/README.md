# Moonshine at Landau–Ginzburg Points (`arXiv:2107.12405v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrei Căldăraru, Yunfan He, and Shengyuan Huang,
*Moonshine at Landau-Ginzburg points* (`arXiv:2107.12405v1`, 2021; published in *Proceedings of the
American Mathematical Society*, DOI: `https://doi.org/10.1090/proc/16667`).

## Formalization Notes

All items below refer to the compiled source `main.tex` (`arXiv:2107.12405v1`).

### 1. Odd-order sign in the Cayley–Zagier expansion and hexagonal series at $\tau_* = e^{\pi i/3}$

- **Source location**: `main.tex` (`arXiv:2107.12405v1`), Section 1.3 (lines 99–100, Cayley–Zagier modular-derivative expansion), Section 1.4 (lines 115–117), and Conjecture 1.6(a) (lines 154–157).
- **Note**: For the uniformizing map $S(\tau) = (\tau - \tau_*)/(\tau - \bar{\tau}_*)$ with inverse $S^{-1}(w) = (\tau_* - \bar{\tau}_* w)/(1 - w)$, the derivative at $w = 0$ is $(S^{-1})'(0) = \tau_* - \bar{\tau}_* = 2 i \operatorname{Im}\tau_*$. Under Zagier's normalized Maass raising operator $\partial = \frac{1}{2\pi i}\frac{d}{d\tau} - \frac{k}{4\pi \operatorname{Im}\tau}$, the Taylor expansion of $j(S^{-1}(w))$ around $w = 0$ carries $(-4\pi \operatorname{Im}\tau_*)^n$ rather than $(4\pi \operatorname{Im}\tau_*)^n$. At $\tau_* = e^{\pi i/3}$, this flips the signs of odd-order terms in $w$, giving $j(s^{-1}(w)) = -13824 w^3 - 39744 w^6 - \frac{1920024}{35} w^9 - \cdots$. Because $h(t)/g(t) = t - \frac{1}{6} t^4 + \cdots$ is not odd in $t$, substituting $+h(t)/g(t)$ around $\tau_* = e^{\pi i/3}$ yields $j(s^{-1}(h(t)/g(t))) = -13824 t^3 - 32832 t^6 - \cdots$ (whereas $j(s^{-1}(-h(-t)/g(-t))) = 27(-t)^3\bigl(\frac{8 + t^3}{1 - t^3}\bigr)^3 = -13824 t^3 - 46656 t^6 - \cdots$).
- **Compiling Lean counterexamples** (`Papers/arxiv_2107_12405/ChowlaSelberg.lean`):
  - `Papers.arxiv_2107_12405.zagier_cubic_sign_counterexample`: at $\tau_* = e^{\pi i/3}$ (`tauHex`), the $w^3$ Taylor coefficient of $j \circ S^{-1}$ at $0$ equals $-(4\pi \operatorname{Im}\tau_*)^3 \partial^3 j(\tau_*)/3! \ne 0$, opposite in sign to the printed $(4\pi \operatorname{Im}\tau_*)^3 \partial^3 j(\tau_*)/3!$.
  - `Papers.arxiv_2107_12405.iteratedDeriv_three_j_rescaledInvHex_zero`: the third Taylor coefficient of $w \mapsto j(s^{-1}(w))$ at $w = 0$ around `tauHex` equals $-13824$ (rather than $+13824$).
  - `Papers.arxiv_2107_12405.j_rescaledInvHex_ne_hesseJ_quarter`: at the genuine complex parameter $t = 1/4$ (where $\lVert h(1/4)/g(1/4)\rVert < \text{scaleHex}$ by `norm_hHex_div_gHex_quarter_lt`), $j(s^{-1}(h(1/4)/g(1/4))) \ne 27 (1/4)^3\bigl(\frac{8 - (1/4)^3}{1 + (1/4)^3}\bigr)^3$.
- **Amended statements** (`Papers/arxiv_2107_12405/ChowlaSelberg.lean`, `Papers/arxiv_2107_12405/HexagonalMoonshine.lean`):
  - Around `tauHex` ($e^{\pi i/3}$) with $w \mapsto -w$: `hexagonal_moonshine_ball`, `hexagonal_moonshine_real`, and `j_rescaledInvHex_neg_hHex_div_gHex_of_preconnected` prove $j(s^{-1}(-h(t)/g(t))) = 27 t^3\bigl(\frac{8 - t^3}{1 + t^3}\bigr)^3$.
  - Around the $\mathrm{SL}_2(\mathbb{Z})$-equivalent hexagonal point `tauHexAlt` ($1/2 + i\sqrt{3}/6 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \cdot e^{\pi i/3}$) with its rescaled uniformizer `rescaledInvHexAlt`: `iteratedDeriv_three_j_rescaledInvHexAlt_zero`, `hexagonal_moonshine_ball_alt`, `hexagonal_moonshine_hesseCurve`, and `hexagonal_moonshine_iteratedDeriv` prove the displayed $+13824 w^3$ cubic coefficient and $j((s^{\text{alt}})^{-1}(h(t)/g(t))) = 27 t^3\bigl(\frac{8 - t^3}{1 + t^3}\bigr)^3 = j_{\text{Hesse}}(-t)$.

### 2. Linear versus quadratic $t$ powers in the Conjecture 1.6(b) rational numerator

- **Source location**: `main.tex` (`arXiv:2107.12405v1`), Conjecture 1.6(b), line 164.
- **Note**: Line 164 prints $(192 + 256 t)\bigl(\frac{3 + 4 t}{1 - 4 t^2}\bigr)^2$, whereas the series expansion printed immediately below on line 165 ($1728 + 20736 t^2 + 147456 t^4 + 851968 t^6 + 4456448 t^8 + \cdots$) and the parity of $g(t)$ (even) and $h(t)$ (odd) around $\tau_* = i$ require $t^2$ in the numerator factors: $(192 + 256 t^2)\bigl(\frac{3 + 4 t^2}{1 - 4 t^2}\bigr)^2$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2107_12405/ChowlaSelberg.lean`):
  - `Papers.arxiv_2107_12405.deriv_literalRhsSq_zero` and `Papers.arxiv_2107_12405.deriv_j_rescaledInvSq_ratio_zero`: the literal expression `literalRhsSq t = (192 + 256 t) ((3 + 4 t) / (1 - 4 t^2))^2` has first derivative $6912 \ne 0$ at $t = 0$, whereas $t \mapsto j(s^{-1}(h(t)/g(t)))$ is even and has first derivative $0$ at $t = 0$.
  - `Papers.arxiv_2107_12405.literalRhsSq_not_eq_j_rescaledInvSq`: there exists $t \in \{1/8, -1/8\}$ (with $\lVert h(t)/g(t)\rVert < \text{scaleSq}$ by `norm_hSq_div_gSq_eighth_lt`) at which $j(s^{-1}(h(t)/g(t))) \ne (192 + 256 t)((3 + 4 t)/(1 - 4 t^2))^2$.
- **Amended statements** (`Papers/arxiv_2107_12405/SquareMoonshine.lean`, `Papers/arxiv_2107_12405/SeriesCoefficients.lean`):
  - `square_moonshine_ball`, `square_moonshine_real`, `square_moonshine_iteratedDeriv`, and `quarticJSeries_coeffs` prove $j(s^{-1}(h(t)/g(t))) = (192 + 256 t^2)\bigl(\frac{3 + 4 t^2}{1 - 4 t^2}\bigr)^2 = 1728 + 20736 t^2 + 147456 t^4 + 851968 t^6 + 4456448 t^8 + \cdots$.

## Source & Attribution

- **Title**: *Moonshine at Landau-Ginzburg points*
- **Author(s)**: Andrei Caldararu, Yunfan He, Shengyuan Huang
- **Copyright**: Copyright © 2021 Andrei Caldararu, Yunfan He, Shengyuan Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.12405 (`arXiv:2107.12405v1`, 2021); published version in *Proceedings of the American Mathematical Society* (DOI: https://doi.org/10.1090/proc/16667)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Both parts of Conjecture 1.6 of `arXiv:2107.12405v1`—formulated in the paper as a conjecture supported by mirror-symmetry heuristics and computer verification up to $t^{24}$—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) as theorems on explicit open complex discs, on real intervals, and at all orders in formal Taylor and power-series expansions, together with integrality of all Taylor coefficients (Section 1.7), Chowla–Selberg special values (Section 1.4), unique rational elliptic-expansion coefficients, the Section 2.2 $E_2$ divisor-sum generating series, and the Section 2.5–2.8 mirror-symmetry flat-coordinate derivation.
- **Formalization notes**: Two minor notation/sign discrepancies in the compiled source `main.tex` (`arXiv:2107.12405v1`) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1.3–1.5 & Section 2.5 | [`Papers/arxiv_2107_12405/Foundations.lean`](Papers/arxiv_2107_12405/Foundations.lean) | `tauHex`, `tauSq`, `tauHexAlt`, `cayleyMap`, `cayleyInv`, `omegaHex`, `omegaSq`, `rescaledMapHex`, `rescaledMapSq`, `zagierDeriv`, `hasSum_j_cayleyInv`, `gHex`, `hHex`, `gSq`, `hSq`, `hesseJ`, `quarticJ` |
| Supporting Gauss ODE & hypergeometric identities | [`Papers/arxiv_2107_12405/HypergeometricTransform.lean`](Papers/arxiv_2107_12405/HypergeometricTransform.lean) | `analytic_eq_of_gaussODE_c_one`, `ordinaryHypergeometric_fricke_sq`, `ordinaryHypergeometric_fricke_hex`, `wronskian_sqF1_sqF2`, `wronskian_hexF1_hexF2` |
| Supporting modular boundary-ray analysis | [`Papers/arxiv_2107_12405/ModularRays.lean`](Papers/arxiv_2107_12405/ModularRays.lean) | `sqRay`, `hexRay`, `jSqRay`, `jHexRay`, `strictMonoOn_jSqRay`, `strictAntiOn_jHexRay`, `exists_gt_E₄SqRay_eq_ordinaryHypergeometric`, `exists_gt_E₄HexRay_eq_ordinaryHypergeometric` |
| Section 1.4 & Conjecture 1.6 counterexamples | [`Papers/arxiv_2107_12405/ChowlaSelberg.lean`](Papers/arxiv_2107_12405/ChowlaSelberg.lean) | `E₆_tauSq_eq_zero`, `E₄_tauSq_eq_omegaSq`, `E₄_tauHex_eq_zero`, `E₆_tauHex_eq_omegaHex`, `iteratedDeriv_three_j_rescaledInvHex_zero`, `iteratedDeriv_three_j_rescaledInvHexAlt_zero`, `zagier_cubic_sign_counterexample`, `j_rescaledInvHex_ne_hesseJ_quarter`, `literalRhsSq_not_eq_j_rescaledInvSq` |
| Conjecture 1.6(b) & Section 1.7 (integrality notes) | [`Papers/arxiv_2107_12405/SquareMoonshine.lean`](Papers/arxiv_2107_12405/SquareMoonshine.lean) | `jSqParam`, `jSqRay_sqYMinus_div_sqYPlus`, `square_moonshine_ball`, `square_moonshine_real`, `square_moonshine_iteratedDeriv`, `square_moonshine_iteratedDeriv_int` |
| Conjecture 1.6(a) & Sections 2.6, 2.8 | [`Papers/arxiv_2107_12405/HexagonalMoonshine.lean`](Papers/arxiv_2107_12405/HexagonalMoonshine.lean) | `jHexParam`, `jHexRay_hexY_ratio`, `hexagonal_moonshine_ball`, `hexagonal_moonshine_ball_alt`, `hexagonal_moonshine_hesseCurve`, `hexagonal_moonshine_real`, `hexagonal_moonshine_iteratedDeriv`, `hexagonal_moonshine_iteratedDeriv_int`, `mirror_symmetry_hexagonal_derivation`, `mirror_symmetry_hexagonal_derivation_alt` |
| Section 1.4, Conjecture 1.6 & Section 2.2 ($E_2$ series) | [`Papers/arxiv_2107_12405/SeriesCoefficients.lean`](Papers/arxiv_2107_12405/SeriesCoefficients.lean) | `hesseJSeries`, `quarticJSeries`, `exists_int_hesseJSeries_coeff`, `exists_int_quarticJSeries_coeff`, `hesseJSeries_coeffs`, `quarticJSeries_coeffs`, `hexElliptic_coeffs_unique`, `sqElliptic_coeffs_unique`, `divisor_sum_eq_sigma_one`, `neg_inv_24_mul_E2_eq_tsum` |
