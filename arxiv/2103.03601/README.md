# Formalization of `arXiv:2103.03601v1`: Strong Asymptotic Analysis of First-Kind Orthogonal Trigonometric Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Strong Asymptotic Analysis of the first kind Orthogonal Trigonometric Polynomial*
- **Author(s)**: Huili Han, Hua Liu, Yufeng Wang
- **Copyright**: Copyright © 2021 Huili Han, Hua Liu, Yufeng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03601 (`arXiv:2103.03601`); arXiv math.CV (2021), pinned to `arXiv:2103.03601v1` (2021-03-05)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Sections 1–4 of Huili Han, Hua Liu, and Yufeng Wang, *The Strong Asymptotic Analysis of the first kind Orthogonal Trigonometric Polynomial* (`arXiv:2103.03601v1`, `main.tex`), from the Gram–Schmidt construction of first- and second-kind orthogonal trigonometric polynomials (OTPs), through their Fokas–Its–Kitaev periodic matrix Riemann–Hilbert characterization (Theorem 2.1), the Szegő logarithmic factorization and Deift–Zhou steepest descent transformations `Y ↦ F ↦ S ↦ R` (Lemmas 3.1–3.3), and the constructive Aptekarev-type small-norm estimate (Lemma 4.1 and Theorem 4.2), to the uniform strong Szegő asymptotics of the first-kind monic OTPs `ϖ_{2n}` on the outer regions `{r < Im z}` and `{Im z < -r}` and on interior horizontal strips `{|Im z| ≤ s}` (including `ℝ`, decaying exponentially whenever `s < 2(r - ε)`), verified on a non-constant weight `w(z) = 2 + cos z`.

All proofs compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero megatheorems and zero open-conjecture axioms.

Several printed equations and signs in `arXiv:2103.03601v1` contain algebraic, normalization, or contour-bound discrepancies; each such discrepancy is refuted on genuine instances under standard Lean axioms and repaired with full downstream proofs in the corresponding modules and documented in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2103_03601`)

Umbrella module: [`Papers/arxiv-2103.03601.lean`](Papers/arxiv_2103_03601/).

1. [`TrigSpaces.lean`](Papers/arxiv_2103_03601/TrigSpaces.lean): Periodic weights (`IsPeriodicWeight`), weighted `L²` inner product (`otpInner`, `otpNormSq`), ordered trigonometric bases (`trigBasisFun`, `trigBasisFunComplex`), real/complex trigonometric polynomial spaces (`trigPolySpaceReal`, `trigPolySpaceComplex`), linear independence, `finrank`, coefficient extraction, complexification, and finiteness of real roots (Section 1 `(1.1)`–`(1.4)`, `(1.7)`–`(1.8)`, Section 2 `(2.9)`–`(2.10)`).
2. [`Defs.lean`](Papers/arxiv_2103_03601/Defs.lean): Gram–Schmidt orthogonalization (`trigGramSchmidt`), first- and second-kind orthonormal and monic OTPs (`firstKindOTP`, `firstKindMonicOTP`, `secondKindOTP`, `secondKindMonicOTP`), orthogonality and converse uniqueness (`(1.5)`–`(1.6)`, `(1.9)`–`(1.11)`), strip domains (`rectStrip`, `upperHalfStrip`, `lowerHalfStrip`, `fullStrip`), analytic periodic weights (`IsAnalyticPeriodicWeight`, `(1.12)`–`(1.13)`), concrete witnesses (`w = 1`, `w(z) = 2 + cos z`), and the `(1.9)` refutation (`firstKindLeadingCoeff_one_sq_ne_one`).
3. [`PeriodicCauchyOp.lean`](Papers/arxiv_2103_03601/PeriodicCauchyOp.lean): Weighted `2π`-periodic Cauchy-type integral operator `otpCauchyOp` (`(2.8)`), Fourier series expansions (`(2.20)`), vertical `±∞ i` asymptotics, analytic continuation across `ℝ`, Fourier peel-off identities, and exponential/trigonometric orthogonality bridges (`(2.16)`–`(2.34)`).
4. [`ScalarRHP.lean`](Papers/arxiv_2103_03601/ScalarRHP.lean): Matrix OTP Riemann–Hilbert problem `IsMatrixOTPProblem` (`(2.1)`–`(2.3)`), scalar decomposition (`IsScalarRHP11`, `IsScalarRHP12`, `IsScalarRHP21`, `IsScalarRHP22`, `(2.4)`–`(2.7)`), equivalence `isMatrixOTPProblem_iff_scalar`, and column-wise RHP reductions.
5. [`CharacterizeRHP.lean`](Papers/arxiv_2103_03601/CharacterizeRHP.lean): Fokas–Its–Kitaev theorem (Theorem 2.1: `otpRHPLowerScale`, `otpRHPSolution`, `isMatrixOTPProblem_otpRHPSolution`, `eq_otpRHPSolution_of_isMatrixOTPProblem`, `existsUnique_isMatrixOTPProblem`), `w = 1, n = 2` witness, and `(2.12)` / `n = 1` erratum refutations (`otpRHPLowerScale_one_two_ne_printed`, `not_isMatrixOTPProblem_printed_scale_one_two`, `not_isMatrixOTPProblem_otpRHPSolution_one_one`).
6. [`SzegoFunction.lean`](Papers/arxiv_2103_03601/SzegoFunction.lean): Holomorphic periodic weight logarithm `analyticWeightLog`, Szegő integral `szegoGamma` (`(3.2)`), Szegő constant `szegoConst` (`(3.5)`), outer factors `szegoDPlus`/`szegoDMinus` (`(3.4)`–`(3.6)`), analytic strip extensions `szegoDExtPlus`/`szegoDExtMinus` (`(3.8)`–`(3.10)`), and witnesses for `w = 1`, `w = 2`, and `w(z) = 2 + cos z`.
7. [`ModelRHP.lean`](Papers/arxiv_2103_03601/ModelRHP.lean): Neighborhood and annular strips (`omegaStrip`, `annularStrip`), sup norm `stripSupNorm`, model `2π`-periodic RHP `IsModelPeriodicRHP` (`(3.35)`), analytic extensions across `{|Im z| = r}`, cusp limits, and exact contour-limit formula `modelRHPLimitK_eq` (`k = (1/2)(A - I)`, repairing Lemma 4.1).
8. [`SteepestDescentF.lean`](Papers/arxiv_2103_03601/SteepestDescentF.lean): First Deift–Zhou transformation `Y ↦ F` (`otpTransformU`, `otpTransformF`, `otpFJump`, `IsSteepestFProblem`, Lemma 3.1 `(3.11)`–`(3.14)`) and refutation of the `(3.11)` `(1/2)` coefficient (`not_printed_U_asymptotic_one`).
9. [`SteepestDescentS.lean`](Papers/arxiv_2103_03601/SteepestDescentS.lean): UDL jump factorization `otpFJump_eq_mul` (`(3.15)`), constant model matrix `otpModelConstM`/`otpModelConstMInv`, second transformation `F ↦ S` (`otpTransformV`, `otpTransformS`, `IsSteepestSProblem`, Lemma 3.2 `(3.15)`–`(3.25)`), and `(3.15)`/`(3.24)` erratum refutations (`not_printed_factorization_two`, `not_printed_S_jump_one`).
10. [`SteepestDescentR.lean`](Papers/arxiv_2103_03601/SteepestDescentR.lean): Constant outer parametrix `otpParametrixM` (`IsParametrixMProblem`, `(3.26)`–`(3.27)`), model jump `otpModelJumpG`, third transformation `S ↦ R` (`otpTransformR`, `otpCanonModelSol`, Lemma 3.3 `(3.31)`–`(3.37)`), and `(3.26)`–`(3.27)`/`(3.35)`–`(3.36)` erratum refutations (`not_printed_parametrixM_two`, `not_printed_modelJumpG_one`).
11. [`AptekarevEstimate.lean`](Papers/arxiv_2103_03601/AptekarevEstimate.lean): Cauchy integral representation `modelRHP_cauchy_rep` (`(4.13)`), repaired constructive Aptekarev small-norm estimate (Theorem 4.2: `aptekarev_modelRHP_bound`, `aptekarev_modelRHP_bound_lt`), and genuine-carrier refutations of the literal printed Lemma 4.1 (`not_lemma_4_1_as_printed`) and Theorem 4.2 (`not_theorem_4_2_as_printed_le`, `not_theorem_4_2_as_printed`).
12. [`StrongAsymptotics.lean`](Papers/arxiv_2103_03601/StrongAsymptotics.lean): Non-degeneracy (`stripSupNorm_otpModelJumpG_sub_one_pos`) and exponential decay (`exists_const_stripSupNorm_otpModelJumpG_sub_one_le`, `tendsto_stripSupNorm_otpModelJumpG_sub_one`) of `‖G_n - I‖_{Ω_ε}`, specialization of Theorem 4.2 (`strong_asymptotics_otpCanonModelSol`), exact recovery of `ϖ_{2n}` across `{r < Im z}`, `{Im z < -r}`, and `{|Im z| < r}` (`firstKindMonicOTP_eq_of_im_gt`, `firstKindMonicOTP_eq_of_im_lt_neg`, `firstKindMonicOTP_eq_of_abs_im_lt`), uniform strong Szegő asymptotics (`strong_asymptotics_firstKindMonicOTP_outer_upper`, `strong_asymptotics_firstKindMonicOTP_outer_lower`, `strong_asymptotics_firstKindMonicOTP_strip`, `strong_asymptotics_firstKindMonicOTP_real`), and the joint non-vacuity witness on `w(z) = 2 + cos z` (`nonvacuity_strong_asymptotics_two_add_cos`).

### Shared Reusable Infrastructure (`PaperLib/`)

- `PaperLib.Analysis.Complex.PeriodicCauchy.Basic` ([`Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/PeriodicCauchy/Basic.lean)): Half-cotangent kernel `Complex.cotHalfKernel`, periodic Cauchy transforms (`Complex.periodicCauchyTransform`, `Complex.periodicLineCauchyTransform`), strip-boundary Cauchy integrals (`Complex.stripBoundaryIntegral`, `Complex.stripBoundaryCauchy`), Fourier expansions, holomorphy, and `±∞ i` limits.
- `PaperLib.Analysis.Complex.PeriodicCauchy.RHP` ([`RHP.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/PeriodicCauchy/RHP.lean)): Periodic Painlevé gluing, periodic Liouville rigidity, half-plane maximum modulus, growth-controlled trigonometric polynomial characterization, horizontal contour deformation, analytic extension across `ℝ`, analytic Sokhotski–Plemelj jump, and uniform off-contour strip bounds.

## Formalization Notes

This document records verified discrepancies in Huili Han, Hua Liu, and Yufeng Wang, *The Strong Asymptotic Analysis of the first kind Orthogonal Trigonometric Polynomial* (`arXiv:2103.03601v1`, 2021-03-05, `main.tex`). Each discrepancy below is explicitly refuted on genuine mathematical instances in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with its repaired formulation and downstream proofs; in particular, Lemma 4.1's printed identity `k = -(1/2) I` is unrepairably false and replaced by `k = (1/2)(A - I)`, while Theorem 4.2 is repaired by subtracting `I` instead of `(1/2) I` without weakening its asymptotic rate.

### 1. Trigonometric Polynomial Spaces, Second-Kind Degree Threshold, and Orthonormality Relation

- **Location**: `Eq. (1.5)`–`(1.8)` (`main.tex:224-240`), `Eq. (1.9)` (`main.tex:248`), `Eq. (1.13)` (`main.tex:274`), and `Eq. (2.9)`–`(2.10)` (`main.tex:361-366`), `arXiv:2103.03601v1`.
- **Printed statements**:
  1. `Eq. (1.7)`–`(1.8)` and `(2.9)`–`(2.10)` start the index at `k = 0` inside `\sum^{n-1}_{k=0}(a_k \cos kx + b_k \sin kx)` and `\sum^n_{k=0}(a_k \cos kx + b_k \sin kx)` while simultaneously adding `+ a_0` outside the sum (duplicating `a_0`); `Eq. (1.5)`–`(1.6)` omit `n ≥ 1` (for `n = 0`, `\sin 0 = 0`, so there is no non-degenerate `sin(0·x)` second-kind term).
  2. `Eq. (1.9)` (`main.tex:248`) writes `\alpha_n^2 = \langle \omega_{2n}, \omega_{2n} \rangle = 1`.
  3. `Eq. (1.13)` (`main.tex:274`) prints `(0.2\pi)` for `(0, 2\pi)`.
- **Actual behavior**: `\omega_{2n}` is normalized to `\langle \omega_{2n}, \omega_{2n} \rangle = 1`, whereas the leading coefficient `\alpha_n > 0` satisfies `\alpha_n^2 \langle \varpi_{2n}, \varpi_{2n} \rangle = 1` (not `\alpha_n^2 = 1`). For the constant weight `w ≡ 1` and any `n ≥ 1`, `\omega_{2n}(x) = \pi^{-1/2} \cos(nx)` has `\alpha_n^2 = \pi^{-1} \neq 1`.
- **Lean disproof & repairs**:
  - Disproof: `Papers.arxiv_2103_03601.firstKindLeadingCoeff_one_sq_ne_one` (`Defs.lean`).
  - Repairs: `Papers.arxiv_2103_03601.trigPolySpaceReal` and `trigPolySpaceComplex` (`TrigSpaces.lean`), `otpNormSq_firstKindOTP`, `firstKindLeadingCoeff_sq_mul_otpNormSq_monic`, `rectStrip`, and explicit `1 ≤ n` assumptions where `sin(nx)` appears (`Defs.lean`).

### 2. Theorem 2.1 Lower-Row Scaling `a_n`, Index Bound `n ≥ 2`, and Entry Label `(2.35)`

- **Location**: `Theorem 2.1` (`main.tex:370`), `Eq. (2.11)`–`(2.12)` (`main.tex:373-384`), `Eq. (2.18)` (`main.tex:417`), and `Eq. (2.35)` (`main.tex:548`), `arXiv:2103.03601v1`.
- **Printed statements**:
  1. `Eq. (2.12)` writes `a_n = 2\pi i / \beta_{n-1}^2`.
  2. `Theorem 2.1` omits the hypothesis `n ≥ 2`.
  3. `Eq. (2.35)` prints `Y_{2,1}(z) = a_n e^{-inz} \mathcal{C}_w[\varpi_{2n-1}](z)` instead of `Y_{2,2}(z)` (and `(2.18)` prints `t_n` instead of `t_{2n}`).
- **Actual behavior**: Since the monic polynomial `\varpi_{2n-1} = \omega_{2n-1} / \beta_{n-1}` satisfies `\langle \varpi_{2n-1}, \varpi_{2n-1} \rangle = \beta_{n-1}^{-2}`, the integral `\int_0^{2\pi} a_n \varpi_{2n-1}(\tau) \sin((n-1)\tau) w(\tau) d\tau = 2\pi i` in `(2.33)` requires `a_n = 2\pi i \beta_{n-1}^2` (not `2\pi i / \beta_{n-1}^2`). For `w ≡ 1` and `n = 2`, the true scale factor is `a_2 = 2 i`, whereas `2\pi i / \beta_1^2 = 2\pi^2 i`, violating the matrix RHP `(2.1)`. Moreover, for `n = 1`, `2n - 2 = 0` so `\varpi_1` reduces to `\varpi_0 = 1` with no `\sin((n-1)x)` term, and `e^{iz} Y_{2,2}(z) = i/2 \neq 1` on `{0 < Im z}`.
- **Lean disproofs & repairs**:
  - Disproofs: `Papers.arxiv_2103_03601.otpRHPLowerScale_one_two_ne_printed`, `Papers.arxiv_2103_03601.not_isMatrixOTPProblem_printed_scale_one_two`, and `Papers.arxiv_2103_03601.not_isMatrixOTPProblem_otpRHPSolution_one_one` (`CharacterizeRHP.lean`).
  - Repairs: `Papers.arxiv_2103_03601.otpRHPLowerScale` (`2 * π * I * β_{n-1}^2`) and `isMatrixOTPProblem_otpRHPSolution` / `existsUnique_isMatrixOTPProblem` for `2 ≤ n` (`CharacterizeRHP.lean`).

### 3. First Steepest-Descent Multiplier `U(z)` and Jump `(3.13)`

- **Location**: `Eq. (3.11)` (`main.tex:631-647`) and `Lemma 3.1` / `Eq. (3.13)` (`main.tex:653-665`), `arXiv:2103.03601v1`.
- **Printed statements**:
  1. `Eq. (3.11)` sets the `(1, 1)` entry of `\mathbf{U}(z)` to `\frac{1}{2} e^{\pm i n z} \mathfrak{D}^\pm(z)`.
  2. `Eq. (3.13)` displays `2 e^{ix}` in the `(1, 2)` entry of the inner matrix before multiplying by `e^{2C}`.
- **Actual behavior**: Since `\cos(nz) \sim \frac{1}{2} e^{\mp i n z}` and `\mathfrak{D}^\pm(z) \to 1` as `Im z \to \pm\infty`, cancelling `\cos(nz)` to normalize `F_{1,1}(z) = Y_{1,1}(z) U_{1,1}(z) \to 1` requires `U_{1,1}(z) = 2 e^{\pm i n z} \mathfrak{D}^\pm(z)`. Using `\frac{1}{2}` yields `(Y(it) U_{\text{printed}}(it))_{1,1} \to \frac{1}{4} \neq 1` for `w ≡ 1, n = 2`. Correspondingly, the `(1, 2)` entry inside `J_F(x) = e^{2C} [[...]]` is `\frac{1}{2} e^{ix}`, not `2 e^{ix}`.
- **Lean disproof & repairs**:
  - Disproof: `Papers.arxiv_2103_03601.not_printed_U_asymptotic_one` (`SteepestDescentF.lean`).
  - Repairs: `Papers.arxiv_2103_03601.otpTransformU`, `otpFJump`, and `isSteepestFProblem_otpTransformF` (`SteepestDescentF.lean`).

### 4. UDL Factorization `(3.15)` and Second-Transform Jump `(3.24)`

- **Location**: `Eq. (3.15)`–`(3.16)` (`main.tex:676-721`), `Eq. (3.21)` (`main.tex:741-759`), and `Lemma 3.2` / `Eq. (3.23)`–`(3.24)` (`main.tex:767-799`), `arXiv:2103.03601v1`.
- **Printed statements**:
  1. `Eq. (3.15)` omits the factor `e^{2C}` and writes `(1/2, 2, -1/2)` in the triangular/antidiagonal factorization instead of `(2, (1/2) e^{2C}, -2 e^{-2C})`.
  2. `Eq. (3.21)` and `(3.24)` propagate the inverted `1/2` vs `2` coefficients in the triangular factors on `L_r` and `L_{-r}`, and `Eq. (3.24)` (`main.tex:786-791`) writes `[[0, 2], [-1/2, 0]]^{-1} e^{-2C}` on `[0, 2\pi]` (in addition to `z - \to -\infty i` in `(3.23)` at `main.tex:773`).
- **Actual behavior**: For `w ≡ 2` (`C = (1/2) \log 2 ≠ 0`) at `x = 0`, the printed product in `(3.15)` has `(2, 1)` entry `-3/8 ≠ 0`. With the repaired `J_F` from Section 3.1, the exact factorization is `J_F = L_- \cdot (e^{ix} M_+) \cdot L_+`, where both outer factors `L_\pm = [[1, 0], [2 e^{\pm i(2n-1)x} [\mathfrak{D}^\pm(x)]^2 / w(x), 1]]` are lower-triangular and `M_+ = [[0, (1/2) e^{2C}], [-2 e^{-2C}, 0]]`; on `[0, 2\pi]` the jump matrix of `\mathbf{S}` is `M_+` (not `[[0, 2], [-1/2, 0]]^{-1} e^{-2C}`).
- **Lean disproofs & repairs**:
  - Disproofs: `Papers.arxiv_2103_03601.not_printed_factorization_two` and `Papers.arxiv_2103_03601.not_printed_S_jump_one` (`SteepestDescentS.lean`).
  - Repairs: `Papers.arxiv_2103_03601.otpModelConstM`, `otpFJump_eq_mul`, `otpTransformV`, and `isSteepestSProblem_otpTransformS` (`SteepestDescentS.lean`).

### 5. Outer Parametrix `(3.26)`–`(3.27)` and Model Jump `(3.35)`–`(3.36)`

- **Location**: `Eq. (3.26)`–`(3.27)` (`main.tex:810-848`), `Eq. (3.33)` (`main.tex:891`), and `Lemma 3.3` / `Eq. (3.35)`–`(3.36)` (`main.tex:944-975`), `arXiv:2103.03601v1`.
- **Printed statements**:
  1. `Eq. (3.26)`–`(3.27)` define `M_+(z) = [[0, 2], [-1/2, 0]] e^{2C}` on `{Im z > 0}`, and `Eq. (3.35)` prints its inverse `e^{-2C} [[0, -2], [1/2, 0]]`.
  2. `Eq. (3.36)` prints `G_{1,2}(t) = -2 e^{i(2n-1)t} [\mathfrak{D}^+(t)]^2 / w(t)` on `L_r` and `G_{2,1}(t) = -(1/2) e^{-i(2n-1)t} [\mathfrak{D}^-(t)]^2 / w(t)` on `L_{-r}^-`.
- **Actual behavior**: The true outer parametrix limit is `M_+ = [[0, (1/2) e^{2C}], [-2 e^{-2C}, 0]]` with inverse `M_+^{-1} = [[0, -(1/2) e^{2C}], [2 e^{-2C}, 0]]`. Conjugating the repaired `L_r` jump `[[1, 0], [-2 e^{i(2n-1)t} (\mathfrak{D}^+)^2 / w, 1]]` by `M_+` gives `G(t) = [[1, (1/2) e^{4C} e^{i(2n-1)t} (\mathfrak{D}^+(t))^2 / w(t)], [0, 1]]` on `L_r`, and on `L_{-r}^-` (`Im t < 0`, where `M(t) = I`), `G(t) = [[1, 0], [2 e^{-i(2n-1)t} (\mathfrak{D}^-(t))^2 / w(t), 1]]`.
- **Lean disproofs & repairs**:
  - Disproofs: `Papers.arxiv_2103_03601.not_printed_parametrixM_two` and `Papers.arxiv_2103_03601.not_printed_modelJumpG_one` (`SteepestDescentR.lean`).
  - Repairs: `Papers.arxiv_2103_03601.otpParametrixM`, `isParametrixMProblem_otpParametrixM`, `otpModelJumpG`, `isModelPeriodicRHP_otpTransformR`, and `isModelPeriodicRHP_otpCanonModelSol` (`SteepestDescentR.lean`).

### 6. Lemma 4.1 Limit Matrix `k` (`(4.1)`, `(4.3)`, and unnumbered display after `(4.4)`)

- **Location**: `Lemma 4.1` (`main.tex:986-1049`), `Eq. (4.1)` (`main.tex:990`), `Eq. (4.3)` (`main.tex:1015`), and the unnumbered `L_r` integral display after `Eq. (4.4)` (`main.tex:1037-1047`), `arXiv:2103.03601v1`.
- **Printed statement**: Claims `\mathbf{k} = \frac{1}{4\pi} \int_{\Gamma_\sharp} \mathbf{R}^-(\tau)(\mathbf{G}(\tau) - \mathbf{I}) d\tau = -\frac{1}{2} \mathbf{I}` unconditionally for any solution of the model RHP `(3.35)` with `(3.36)`.
- **Actual behavior**:
  1. Because `L_{-r} = [2\pi - ir, -ir]` is oriented right-to-left (`\int_0^{2\pi} \cdots (-dx)`), `\frac{1}{4\pi} \int_{L_{-r}} \mathbf{R}^-(\tau) d\tau = -\frac{1}{2} \mathbf{I}`, not `+\frac{1}{2} \mathbf{I}` (`(4.3)`).
  2. When `\mathbf{R}(z) = e^{-iz} \mathbf{M}_+^{-1} + \mathbf{A} + o(1)` as `z \to +\infty i` (with `\mathbf{A} = \mathbf{W}(+\infty i)` in `(4.6)`), the `e^{-iz} \mathbf{M}_+^{-1}` term integrates to `0` over `[0, 2\pi]` and `\frac{1}{4\pi} \int_{L_r} \mathbf{R}^-(\tau) d\tau = -\frac{1}{2} \mathbf{A}` (omitted in the unnumbered `L_r` integral display after `(4.4)` at `main.tex:1037-1047`).
  3. Consequently `\mathbf{k} = \frac{1}{2}(\mathbf{A} - \mathbf{I})`. For `w \equiv 1` (`\rho = 1`, `r = 1/2`, `\varepsilon = 1/4`) and sufficiently large `n \ge 2`, the `(3.36)` model problem `(otpModelJumpG, otpCanonModelSol)` has `\|\mathbf{A} - \mathbf{I}\| \le 1/4`, so `\|\mathbf{k}\| = \frac{1}{2}\|\mathbf{A} - \mathbf{I}\| \le 1/8 < 1/2` and `\mathbf{k} \ne -\frac{1}{2}\mathbf{I}`.
- **Lean disproof & repair**:
  - Disproof: `Papers.arxiv_2103_03601.not_lemma_4_1_as_printed` (`AptekarevEstimate.lean`).
  - Repair: `Papers.arxiv_2103_03601.modelRHPLimitK_eq` (`ModelRHP.lean`).

### 7. Theorem 4.2 Normalization Shift and Step `(4.19)`

- **Location**: `Theorem 4.2` (`main.tex:1054-1214`), `Eq. (4.5)` (`main.tex:1057-1064`), `Eq. (4.11)` (`main.tex:1117`), and `Eq. (4.19)` (`main.tex:1185-1186`), `arXiv:2103.03601v1`.
- **Printed statements**:
  1. `Theorem 4.2` (`(4.5)` at `main.tex:1057-1064`) and `(4.11)` (`main.tex:1117`) subtract `\frac{1}{2} \mathbf{I}` instead of `\mathbf{I}`.
  2. Proof step `(4.19)` (`main.tex:1185-1186`) asserts `\|\mathbf{R}^-\|_{\Gamma_\sharp} \ge \|\mathbf{R}^-\|_{\Gamma_\sharp^\varepsilon}` by the maximum principle.
- **Actual behavior**:
  1. From `Lemma 4.1` repaired (`\mathbf{k} = \frac{1}{2}(\mathbf{A} - \mathbf{I})`), the entire function `\mathbf{W} - \mathbf{H}` equals `\mathbf{I} + \mathbf{k} = \frac{1}{2}(\mathbf{A} + \mathbf{I})`, so `\mathbf{W}(z) - \mathbf{I} = \mathbf{k} + \mathbf{H}(z)` has norm `O(\|\mathbf{G} - \mathbf{I}\|_{\Omega_\varepsilon})`. For `w \equiv 1` (`\rho = 1`, `r = 1/2`, `\varepsilon = 1/4`) and sufficiently large `n \ge 2`, `0 < \|\mathbf{G}_n - \mathbf{I}\|_{\Omega_\varepsilon} < \delta` and `\mathbf{R}_n(0) - \mathbf{M}_+^{-1}` lies within `1/4` of `\mathbf{I}` (distance `> 1/4 > \eta \|\mathbf{G}_n - \mathbf{I}\|_{\Omega_\varepsilon}` from `\frac{1}{2}\mathbf{I}`), refuting the `\frac{1}{2}\mathbf{I}` shift in both `\le` and `<` forms. The repaired theorem proves `\le` unconditionally (`aptekarev_modelRHP_bound`) and strict `<` whenever `0 < \|\mathbf{G} - \mathbf{I}\|_{\Omega_\varepsilon}` (`aptekarev_modelRHP_bound_lt`), which holds for every `(3.36)` jump `otpModelJumpG`.
  2. Step `(4.19)` cannot hold for `\mathbf{R}^-` directly on the upper contour `\mathrm{Im}\, z = r + \varepsilon/2`, because `\mathbf{R}_{\mathrm{out}}(z)` behaves like `e^{-iz} \mathbf{M}_+^{-1}` and grows with `Im z` in `{Im z > r}` (`\|e^{-iz}\| = e^{\mathrm{Im}\, z}`); applying the maximum modulus principle instead to `e^{iz} \mathbf{R}_{\mathrm{out}}(z)` bounds `\|\mathbf{R}^-\|_{\Gamma_\sharp^\varepsilon}` by `e^{\varepsilon/2} \|\mathbf{R}^-\|_{\Gamma_\sharp}`, yielding an explicit constructive constant `\eta` (`(1 + 3 C_\varepsilon e^{\varepsilon/2}) \cdot 4 d_0`).
- **Lean disproofs & repairs**:
  - Disproofs: `Papers.arxiv_2103_03601.not_theorem_4_2_as_printed_le` and `Papers.arxiv_2103_03601.not_theorem_4_2_as_printed` (`AptekarevEstimate.lean`).
  - Repairs: `Papers.arxiv_2103_03601.aptekarev_modelRHP_bound` (`≤` form), `Papers.arxiv_2103_03601.aptekarev_modelRHP_bound_lt` (`<` form when `0 < ‖G - 1‖_{Ω_ε}`), `Papers.arxiv_2103_03601.stripSupNorm_otpModelJumpG_sub_one_pos`, and `Papers.arxiv_2103_03601.strong_asymptotics_otpCanonModelSol` (`AptekarevEstimate.lean`, `StrongAsymptotics.lean`).
