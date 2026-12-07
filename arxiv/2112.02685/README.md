# Formalization of `arXiv:2112.02685`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> M. Bogoya, S. M. Grudsky, M. Mazza, and S. Serra-Capizzano,
> *On the extreme eigenvalues and asymptotic conditioning of a class of Toeplitz matrix-sequences arising from fractional problems*,
> `arXiv:2112.02685` (2021).

All definitions, lemmas, theorems, and exact Fourier identities from Sections 1–4 of `Fractional1L.tex` are formalized inside `namespace Papers.arxiv_2112_02685` using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or sorry placeholders.

## Formalization Notes

Source: M. Bogoya, S. M. Grudsky, M. Mazza, and S. Serra-Capizzano, *On the extreme eigenvalues and asymptotic conditioning of a class of Toeplitz matrix-sequences arising from fractional problems* (`arXiv:2112.02685`, `Fractional1L.tex`).

## Source & Attribution

- **Title**: *On the extreme eigenvalues and asymptotic conditioning of a class of Toeplitz matrix-sequences arising from fractional problems*
- **Author(s)**: M. Bogoya, S. M. Grudsky, M. Mazza, S. Serra-Capizzano
- **Copyright**: Copyright © 2021 M. Bogoya, S. M. Grudsky, M. Mazza, S. Serra-Capizzano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02685 (`arXiv:2112.02685v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2112_02685.lean` — Top-level umbrella module exporting all submodules below.
- `Papers/arxiv_2112_02685/Defs.lean` — Step size `h = 1 / n` (`stepSize`), power symbols `g_j(θ) = |θ|^{2 - jh}` (`gSymbol`), quadratic reference symbol `η(θ) = θ^2` (`etaSymbol`), combined generating functions (`symbolFn`, `tildeSymbolFn`, `hatSymbolFn`), Toeplitz matrix-sequences (`calT`, `tildeCalT`, `hatCalT`), localized remainder symbols and matrices (`psiSymbol`, `remainderMatrix`, `remainderMatrixReal`), and averaged matrices (`matMnq`, `matMn`), built on `Matrix.toeplitz1D`.
- `Papers/arxiv_2112_02685/Preliminaries.lean` — Section 2 (`sec:preliminaries`) linear positive operator (LPO) theory for `Matrix.toeplitz1D`: linearity, Hermiticity for a.e. real-valued symbols, real symmetry for real-valued even symbols, positivity, strong positivity, monotonicity, strict monotonicity, quadratic-form integral representation, Parseval–Cauchy–Schwarz minimum-eigenvalue lower bound, and Loewner-order spectral and `l2CondNumber` comparison lemmas.
- `Papers/arxiv_2112_02685/Reduction.lean` — Section 3 reduction theorems: Theorem 3.1 (`eq:tildeT`), Theorem 3.2 (`th:reduction-bis`), the combined reduction between `calT` and `hatCalT`, and a concrete non-vacuity witness (`nonvacuity_reduction_example`) for `n = 2` with non-constant weights and non-even symbols.
- `Papers/arxiv_2112_02685/ExtremeEigenvalues.lean` — Section 3 extreme-eigenvalue analysis: comparison between `T_n(η)` and the 1D discrete Dirichlet Laplacian yielding `h^2 ≤ λ_min(T_n(η)) ≤ (π^4 / 4) h^2`, Lemma 3.1 (`lm:Rnj`), Lemma 3.2 (`lm:Mnq`), Theorem 3.3 (`theorem_Mn`), and the two-sided asymptotic order `(1 - 1 / π) h ≤ λ_min(T_n(\hat{F}_n)) ≤ (π^4 / 4 + 1 / (2 π)) h`.
- `Papers/arxiv_2112_02685/FourierIdentities.lean` — Section 4 exact Fourier coefficient identities: linearity for `a_k(\hat{F}_n)`, cosine integral and generalized hypergeometric `${}_1 H_2` series representation via `Real.hypergeometric1F2` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo`) for `a_k(g_j)`, and exact closed-form Fourier coefficients for `η(θ) = θ^2`.

## Theorem Correspondence

| Source Reference (`Fractional1L.tex`) | Lean Declaration (`Papers.arxiv_2112_02685`) |
| --- | --- |
| Section 2, Linearity (L127) | `toeplitz1D_linearComb`, `toeplitz1D_add`, `toeplitz1D_smul`, `toeplitz1D_sum` |
| Section 2, Hermiticity & Real Symmetry (L122–123) | `isHermitian_toeplitz1D_of_ae_real`, `isSymm_toeplitz1D_of_ae_even`, `toeplitz1D_eq_map_re_of_ae_real_of_ae_even` |
| Section 2, Positivity & Strong Positivity (L128–130) | `posSemidef_toeplitz1D_of_ae_nonneg`, `posDef_toeplitz1D_of_ae_nonneg_not_ae_zero` |
| Section 2, Monotonicity & Strict Monotonicity (L132) | `toeplitz1D_le_toeplitz1D_of_ae_le`, `posDef_toeplitz1D_sub_of_ae_le_not_ae_eq` |
| Section 2, Spectral Condition Number (L141) | `l2CondNumber_eq_maxEigenvalue_div_minEigenvalue` |
| Theorem 3.1 (`eq:tildeT`, L149–168) | `theorem_reduction_calT_tildeCalT` |
| Theorem 3.2 (`th:reduction-bis`, L193–212) | `theorem_reduction_tildeCalT_hatCalT` |
| Lemma 3.1 (`lm:Rnj`, L218–227) | `lemma_Rnj`, `lemma_Rnj_Ioc` |
| Lemma 3.2 (`lm:Mnq`, L254–264) | `lemma_Mnq` |
| Theorem 3.3 (L284–289) | `theorem_Mn`, `minEigenvalue_toeplitz1D_hatSymbolFn_asymp` |
| Section 4, Fourier coefficients of `\hat{F}_n`, `g_j`, `η` (L298–313) | `fourierCoeff1D_hatSymbolFn`, `fourierCoeff1D_gSymbol_eq_cos_integral`, `fourierCoeff1D_gSymbol_eq_hypergeom1F2`, `fourierCoeff1D_etaSymbol` |

## Scope Notes

- All formal theorems, lemmas, and exact analytic identities in Sections 2–4 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The heuristic Avram–Parter quantile discussion, numerical Tables 1–2, and Figure 1 in Section 4 (`Fractional1L.tex:314–380`), as well as the prose-only Conclusions in Section 5 (`Fractional1L.tex:383–391`), are informal numerical and heuristic illustrations rather than formal theorems and are not formalized.
- No formalization notes were identified in the formal statements of the paper (see `## Formalization Notes`).
