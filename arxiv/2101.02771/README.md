# Strong Multiplicity One for the Selberg Class (`arXiv:2101.02771`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Michael Farmer, *Strong multiplicity one for the Selberg class* (`arXiv:2101.02771`, DOI `10.1112/mtk.12093`).

- **Integer-order specialization ($\mu \in \mathbb{N}_{\ge 3}$)**: In Section 2, the paper introduces $\mu \ge 3$ as a real parameter while writing the integer binomial coefficient $\binom{2\mu}{\mu}$ in the normalization of $g_\mu$. In Lemma 2.1 (`norm_archimedeanTerm_sub_le`) and Lemma 3.1 (`norm_intervalIntegral_archimedeanTerm_sub_le`), we specialize to $\mu : \mathbb{N}$ with $3 \le \mu$, which aligns with the binomial normalization, enables Neumann's integer-order Bessel bound (`Real.abs_besselJ_int_le_one`), and suffices for the contradiction in Theorem 1.1 (`μ = ⌊(W / 2) * Real.log ρ⌋₊`).
- **Explicit domain bounds and standing hypotheses in Lemmas 2.1 and 3.1**: Both `norm_archimedeanTerm_sub_le` and `norm_intervalIntegral_archimedeanTerm_sub_le` make explicit the parameter regime ("For our choice of $\mu$ and $L$") via $4 \le T$, $t \in [T, 2T]$, $4 \le L$, $2\mu \le L T$, and $\mu^{1/4} \le L T / 2$. Lemma 3.1 additionally makes explicit the standing hypotheses $2 \le m$ (from $m$ being a prime power with $c(m) \ne 0$) and `F.degree = G.degree` (discharged unconditionally by `degree_eq_of_thin_prime_agree`).

## Source & Attribution

- **Title**: *Strong multiplicity one for the Selberg class*
- **Author(s)**: Michael Farmer
- **Copyright**: Copyright © 2021 Michael Farmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02771 (`arXiv:2101.02771v2`); DOI: https://doi.org/10.1112/mtk.12093; Mathematika
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes all compiled definitions, intermediate lemmas, and main results of Michael Farmer, *Strong multiplicity one for the Selberg class* (`arXiv:2101.02771`), proved **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems.

- All Selberg-class objects are stated on the shared canonical carriers `SelbergClass.SelbergLFunction` and `SelbergClass.IsSelbergClass` from `PaperLib.NumberTheory.SelbergClass.Basic`, reusing the Weil explicit formula (`PaperLib.NumberTheory.SelbergClass.ExplicitFormula`), logarithmic-derivative continuation (`PaperLib.NumberTheory.SelbergClass.LogDerivative`), horizontal log-derivative estimates (`PaperLib.NumberTheory.SelbergClass.HorizontalLogDeriv`), bilateral Fourier transform infrastructure (`PaperLib.NumberTheory.SelbergClass.BilateralFourier`), zero-density asymptotics (`PaperLib.NumberTheory.SelbergClass.ZeroDensity`), Bessel/Stirling/digamma/Dirichlet-moment primitives from `Mathlib`, `TauCeti`, and `PaperLib`, and Dirichlet-series injectivity (`Mathlib.NumberTheory.LSeries.Injectivity`).
- The degree equality $d_F = d_G$ cited in Section 3 (`line 306`, after Soundararajan 2004) is proved directly under standard Lean axioms in `degree_eq_of_thin_prime_agree` using the explicit-formula estimates already established in this formalization, rather than via an external citation.
- In `SelbergClass.SelbergLFunction`, the structural gamma parameters $(Q_F, \lambda_j, \mu_j)$ are only determined up to the Legendre duplication formula and `coeff 0` is unconstrained by the Selberg axioms; accordingly, `strong_multiplicity_one` establishes complete analytical and arithmetic agreement ($a_F(n) = a_G(n)$ for all $n \ge 1$, $b_F = b_G$, $m_F = m_G$, $d_F = d_G$, $F(s) = G(s)$ on $\mathrm{Re}(s) > 1$, and global equality of the desingularized entire functions $(s - 1)^{m_F} F(s) = (s - 1)^{m_G} G(s)$ on $\mathbb{C}$), and `funVal_eq_of_continuousAt_of_thin_prime_agree` gives pointwise equality $F(s) = G(s)$ at every common continuity point $s \in \mathbb{C}$.
- Joint satisfiability of all main-theorem hypotheses is witnessed on `SelbergLFunction.riemannZeta` with non-empty thin prime set `{2}` in `strong_multiplicity_one_hypotheses_nonvacuous`.

## Module Map

### Paper Modules (`Papers.arxiv_2101_02771`)

- `Papers/arxiv-2101.02771.lean`: public export umbrella importing all 11 modules below.
- `Papers/arxiv-2101.02771/Defs.lean`: thin prime sets (`IsThinPrimeSet`), critical-line zero multisets (`zeroOrdinateMultiset`, `multisetSymmDiff`), hypothesis regimes (`HasZeroCoincidenceBound`, `HasPrimeSquareMeanBound`), parameter wrappers (`rhoBound`, `auxGrowth`), Bessel kernel (`farmerKernel`, `farmerFourier`, `farmerKernelNorm`, `farmerConstC`, `farmerErrorE`), and explicit-formula terms (`archimedeanTerm`, `dirichletTerm`, `zeroSumTerm`).
- `Papers/arxiv-2101.02771/Kernel.lean`: support, parity, nonnegativity, $C^2(\mathbb{R})$ regularity, Fourier transform and inversion, uniform bound, Stirling normalization bounds, and $O(C_\mu |t|^{-\mu})$ decay for $g_\mu$ and $h_\mu$.
- `Papers/arxiv-2101.02771/DigammaBounds.lean`: vertical-line digamma and trigamma bounds (`exists_norm_digamma_sub_log_le`, `exists_norm_polygamma_one_le`) and shifted kernel integral estimates.
- `Papers/arxiv-2101.02771/EulerProductBounds.lean`: unconditional (`eq. (2)`) and conditional (`A_\varepsilon(x)`) prime-square mean estimates together with Euler-product identities for $b_F(p)$, $b_F(p^2)$, and $b_F(p^k)$.
- `Papers/arxiv-2101.02771/ZeroAgreement.lean`: holomorphy of $L(\Lambda_F - \Lambda_G, s)$ on $\mathrm{Re}(s) > 1/2$ (`eq. (3)`) and equality of pole orders and off-line zero multiplicities.
- `Papers/arxiv-2101.02771/Archimedean.lean`: single-point archimedean estimate Lemma 2.1 (`norm_archimedeanTerm_sub_le`) and integrated oscillatory difference bound Lemma 3.1 (`norm_intervalIntegral_archimedeanTerm_sub_le`).
- `Papers/arxiv-2101.02771/DirichletEstimates.lean`: pointwise decomposition (`norm_mul_dirichletTerm_sub_le`), $L^2$ mean-value estimate (`intervalIntegral_norm_mul_dirichletTerm_sub_sq_le`), and oscillatory isolation (`norm_intervalIntegral_mul_dirichletTerm_sub_le`) for $D_F - D_G$.
- `Papers/arxiv-2101.02771/ExplicitDifference.lean`: pole-order equality (`poleOrder_eq_of_thin_prime_agree`), off-line $\xi$-zero multiplicity equality (`analyticOrderNatAt_xiFunction_eq_of_re_ne_half`), shifted explicit-formula difference identity (`zeroSumTerm_sub_eq`), and continuity lemmas.
- `Papers/arxiv-2101.02771/ZeroSumBounds.lean`: symmetric-difference zero counts (`exists_diffZeroCount_le_mul_rhoBound`), bad-set $\mathcal{L}(W)$ measure estimate (`volume_real_badZeroSet_le`), and good-set $L^1$ tail bound (`exists_integral_goodSet_zeroSumTerm_sub_le`).
- `Papers/arxiv-2101.02771/DegreeEquality.lean`: direct unconditional proof of degree equality (`degree_eq_of_thin_prime_agree`).
- `Papers/arxiv-2101.02771/MainTheorem.lean`: contradiction argument (`vonMangoldtDiff_eq_zero`), Theorem 1.1 (`strong_multiplicity_one`, `coeff_prime_eq_iff_logDerivCoeff_eq`, `funVal_eq_of_continuousAt_of_thin_prime_agree`), and joint non-vacuity (`strong_multiplicity_one_hypotheses_nonvacuous`).

### Supporting `PaperLib` Modules

- `PaperLib/NumberTheory/SelbergClass/BilateralFourier.lean`: bilateral Fourier transform and integrability infrastructure for Selberg-class explicit formulas.
- `PaperLib/NumberTheory/SelbergClass/ExplicitFormula.lean`: Weil explicit formula for $C^2$ compactly supported test functions (`IsSelbergClass.weilExplicitFormula`).
- `PaperLib/NumberTheory/SelbergClass/HorizontalLogDeriv.lean`: horizontal logarithmic-derivative bounds for $\xi_F$ (`IsSelbergClass.exists_norm_logDeriv_xiFunction_le_log_sq`).
- `PaperLib/NumberTheory/SelbergClass/LogDerivative.lean`: $L$-series representation and functional reflection for $\xi_F'/\xi_F$.
- `PaperLib/NumberTheory/SelbergClass/ZeroDensity.lean`: band and box zero-counting asymptotics (`exists_zeroCount_band_le_log`, `exists_zeroCount_box_le_mul_log`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1.1, Definition 1.1: Selberg class $\mathcal{S}$ | `SelbergClass.SelbergLFunction`, `SelbergClass.IsSelbergClass` |
| Section 1.3: zero multiset $Z_F(T)$ and $\triangle$ | `zeroOrdinateMultiset`, `multisetSymmDiff` |
| Section 1.3, eq. (1): thin prime set $E$ | `IsThinPrimeSet` |
| Section 1.3, eq. (i): hypothesis (i) | `HasZeroCoincidenceBound` |
| Section 1.3, eq. (ii): hypothesis (ii) | `HasPrimeSquareMeanBound` |
| Section 1.3, Theorem 1.1: strong multiplicity one | `strong_multiplicity_one`, `coeff_prime_eq_iff_logDerivCoeff_eq`, `funVal_eq_of_continuousAt_of_thin_prime_agree` |
| Section 1.3 & Section 2: $\rho(T)$, $A_\varepsilon(x)$ | `rhoBound`, `auxGrowth` |
| Section 2, eq. (2): unconditional prime-square mean bound | `exists_primeSquareMeanSum_le_exp`, `exists_primeSquareMeanSum_le_auxGrowth` |
| Section 2, eq. (3): continuation of $-F'/F + G'/G$ to $\mathrm{Re}(s) > 1/2$ | `differentiableOn_LSeries_vonMangoldtDiff`, `poleOrder_eq_of_thin_prime_agree`, `analyticOrderNatAt_xiFunction_eq_of_re_ne_half` |
| Section 2, eq. (4): zero-count asymptotic | `exists_zeroCount_band_le_log`, `exists_zeroCount_box_le_mul_log` |
| Section 2, eq. (5)–(6): kernel $g_\mu$, $h_\mu$, $C_\mu$, bounds | `farmerKernel`, `farmerFourier`, `farmerConstC`, `contDiff_farmerKernel`, `fourierIntegral_farmerKernel`, `abs_farmerFourier_le_const_mul_rpow`, `exists_bounds_farmerKernelNorm` |
| Section 2, eq. (7)–(8): Weil and shifted explicit formulas | `IsSelbergClass.weilExplicitFormula`, `archimedeanTerm`, `dirichletTerm`, `zeroSumTerm`, `zeroSumTerm_sub_eq` |
| Section 2 & Section 4, Lemma 2.1, eq. (9), eq. (18)–(22) | `norm_archimedeanTerm_sub_le` |
| Section 3, eq. (11): estimates for $D_F - D_G$ | `logDerivCoeff_prime_sq_eq`, `norm_mul_dirichletTerm_sub_le`, `intervalIntegral_norm_mul_dirichletTerm_sub_sq_le` |
| Section 3, eq. (12): bad set $\mathcal{L}(W)$ and good-set zero sum | `badZeroSet`, `volume_real_badZeroSet_le`, `exists_integral_goodSet_zeroSumTerm_sub_le` |
| Section 3: degree equality $d_F = d_G$ | `degree_eq_of_thin_prime_agree` |
| Section 3 & Section 4, Lemma 3.1 | `norm_intervalIntegral_archimedeanTerm_sub_le` |
| Section 3, eq. (16): oscillatory isolation | `norm_intervalIntegral_mul_dirichletTerm_sub_le` |
| Section 3, eq. (13)–(17): contradiction proving $\Lambda_F(m) = \Lambda_G(m)$ | `vonMangoldtDiff_eq_zero` |
| Joint non-vacuity of Theorem 1.1 hypotheses | `strong_multiplicity_one_hypotheses_nonvacuous` |
