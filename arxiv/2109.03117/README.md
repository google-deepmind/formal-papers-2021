# An Online Bin-Packing Problem with an Underlying Ternary Structure (`arXiv:2109.03117v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 (`v4.36.0`, `module` system) of the enumerative, kernel-method,
and explicit walk-probability results in Sections 2–3 of:

> Helmut Prodinger, *An online bin-packing problem with an underlying ternary structure*,
> `arXiv:2109.03117v1` (submitted 2021-09-07), `main.tex`.

(Section 1 is expository motivation and background.)

## Formalization Notes

All items below concern compiled text in `main.tex`
(`arXiv:2109.03117v1`, submitted 2021-09-07).

### 1. Missing Factor $\frac{2}{3}$ (and $x^k$) in the Expansion of $\frac{1}{1 - t}$ (Section 2)

1. **Exact source location**:
   - `main.tex`, Section 2, lines 223–226 (and line 220):
     > *A similar computation leads to*
     > $$\frac{1}{1 - t} = \sum_{k \ge 0} \frac{1}{2k + 1} \binom{3k}{k} \frac{2^{2k+1}}{3^{3k+1}}.$$
     > *From this we infer that $U \sim \frac{2}{3}$, or $u \sim \frac{2}{3} z$...*
     (Line 220 also writes $t = \sum_{k \ge 1} \frac{1}{k}\binom{3k-2}{k-1}\frac{2^{2k}}{3^{3k}}$
     without $x^k$.)

2. **Mathematical explanation**:
   Since $t(0) = 0$ (`x = \frac{27}{4} t(1 - t)^2`), the formal series $(1 - t(x))^{-1}$ has
   constant term $1$. On the right-hand side of line 224 (once the variable power $x^k$ is
   restored), the $k = 0$ term equals $\frac{2}{3} \neq 1$. As indicated by the immediate follow-up
   on line 226 ($U \sim \frac{2}{3}$), the series on the right-hand side of line 224 is in fact
   the bad root $U_1(x) = \frac{2}{3(1 - t(x))}$, not $\frac{1}{1 - t(x)}$.

3. **Compiling Lean counterexample** (`Papers/arxiv_2109_03117/CubicKernel.lean`):
   - `Papers.arxiv_2109_03117.coeff_zero_inv_one_sub_cubicParam_ne_two_thirds`: proves
     `PowerSeries.coeff 0 ((1 - cubicParam)⁻¹) ≠ (2 / 3 : ℚ)` (the constant coefficient is `1`).

4. **Sharp amended statements in Lean** (`CubicKernel.lean`, `FirstModel.lean`):
   - `Papers.arxiv_2109_03117.coeff_inv_one_sub_cubicParam` gives the exact coefficients of
     `(1 - cubicParam)⁻¹`.
   - `Papers.arxiv_2109_03117.coeff_two_thirds_inv_one_sub_cubicParam` and
     `Papers.arxiv_2109_03117.cubicBadRoot_eq_mk_sum` prove the series expansion for
     `cubicBadRoot = (2 / 3 : ℚ) • (1 - cubicParam)⁻¹` (with `X ^ k`), while
     `Papers.arxiv_2109_03117.cubicParam_eq_mk_sum` supplies `X ^ k` for `cubicParam`.

### 2. Index, Prefactor, Alternating Sign, and Sum Sign in the First-Model Coefficient Formula (Section 2)

1. **Exact source locations**:
   - `main.tex`, Section 2, Theorem 1, lines 331–335 (and derivation
     steps at lines 284, 303, 307–309):
     > *Reading off coefficients of $z^N u^j$, where $N = \frac{n + j}{3}$ leads to*
     > $$[z^N u^j] F(u, z) = \Big(\frac{4}{27}\Big)^N (-1)^{N-j} \sum_{0 \le k \le j/2} \binom{j-k}{k}\binom{k-2N-2}{N-j+k} - 3\Big(\frac{4}{27}\Big)^N (-1)^{N-j} \sum_{0 \le k \le (j-1)/2} \binom{j-1-k}{k}\binom{k-2N-1}{N-j+k}.$$

2. **Mathematical explanation**:
   There are four intertwined statement discrepancies relative to the true walk probabilities
   $[z^n u^j] F(u, z) = \mathbb{P}_n(\text{boxes } j)$ (`n = 3N - j`):
   - **(a) Index $z^N$ vs. $z^n = z^{3N - j}$ (lines 331, 333)**: Line 289 extracts $[z^n u^j] F(u)$
     with $N = \frac{n + j}{3}$ (so $n = 3N - j$), whereas lines 331 and 333 write $z^N u^j$. At
     $N = 1, j = 0$, $[z^1 u^0] F(u, z) = [z^1] f_0(z) = 0$ because $3 \nmid 1 + 0$, whereas the
     right-hand side evaluates to $\frac{16}{27} = [z^3] f_0(z) \neq 0$.
   - **(b) Missing factor $(3/2)^j$ (lines 298–309, 333–334)**: The factor $(3/2)^j$ present on
     line 290 is dropped when writing Steps 1 and 2 (lines 298–309) and is missing from both terms
     of lines 333–334.
   - **(c) Omitted $(-1)^k$ inside both sums and sign $-3$ vs. $+3$ (lines 303, 309, 333–334)**:
     In Step 1 (lines 298–303), substituting $(t - 1)^m = (-1)^m (1 - t)^m$ into
     $[t^{N - j + k}](-1)^k (t - 1)^{k - 2N - 2}$ yields
     $(-1)^k (-1)^{k - 2N - 2} (-1)^{N - j + k} = (-1)^{N - j + k}$, so $(-1)^k$ remains inside
     the sum over $k$. In Step 2 (lines 306–309), the second sum carries a minus sign from line 291
     and an exponent $k - 2N - 1$ of opposite parity to $k$, producing
     $-3 (-1)^k (-1)^{k - 2N - 1} (-1)^{N - j + k} = +3 (-1)^{N - j + k}$; thus the second term
     enters with $+3$ rather than $-3$. Already at $N = 1, j = 1$ ($n = 2$), the true walk
     probability is $[z^2] f_1(z) = \frac{8}{9}$, whereas the printed formula gives $-\frac{8}{27}$.
     At $N = 2, j = 2$ ($n = 4$), the true probability is $\frac{4}{9}$, whereas restoring
     $(3/2)^2$ and $+3$ while still omitting $(-1)^k$ gives $-\frac{4}{81}$.
   - **(d) Upper bound $k \le m/2$ at $m = 0$ (line 284; cf. lines 307–309)**: Line 284 writes
     $0 \le k \le m/2$ (and lines 307–309 write $0 \le k \le j/2$) in the second sum rather than
     $0 \le k \le (m - 1)/2$ (already corrected in Theorem 1 at lines 329 and 334). Under the
     standard negative-upper-index convention $\binom{-1}{0} = 1$, the $m = 0, k = 0$ summand on
     line 284 contributes a nonzero series with constant term $3 \neq 0$.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2109_03117/FirstModel.lean`):
   - `Papers.arxiv_2109_03117.firstTheorem_printed_z_pow_N_counterexample`: proves
     `firstWalkProb (1 / 3) (2 / 3) 1 (.boxes 0) = 0` while the right-hand expression at
     `N = 1, j = 0` equals `16 / 27`.
   - `Papers.arxiv_2109_03117.firstTheorem_printed_formula_counterexample`: proves
     `firstWalkProb (1 / 3) (2 / 3) 2 (.boxes 1) = 8 / 9` while the printed expression at
     `N = 1, j = 1` equals `-8 / 27`.
   - `Papers.arxiv_2109_03117.firstTheorem_printed_altSign_counterexample`: proves
     `firstWalkProb (1 / 3) (2 / 3) 4 (.boxes 2) = 4 / 9` while the variant with `(3 / 2) ^ 2`
     and `+ 3` but without `(-1) ^ k` equals `-4 / 81`.
   - `Papers.arxiv_2109_03117.firstBivariate_second_sum_bound_m_zero_counterexample`: proves
     that at `m = 0` the `0 ≤ k ≤ m / 2` bound on line 284 differs from `coeff 0 firstRescaled` by
     a term with constant coefficient `3 ≠ 0`.

4. **Sharp amended statements in Lean** (`Papers/arxiv_2109_03117/FirstModel.lean`):
   - `Papers.arxiv_2109_03117.coeff_firstRescaled_eq_sum` and
     `Papers.arxiv_2109_03117.X_pow_mul_firstStateSeries_eq` prove the `[U^m]` and
     `z^m f_m(z)` representations for all `m : ℕ` with the sharp `k < (m + 1) / 2` bound.
   - `Papers.arxiv_2109_03117.coeff_coeff_firstRescaled_eq_sum`,
     `Papers.arxiv_2109_03117.firstWalkProb_boxes_three_mul_sub_eq_sum`, and
     `Papers.arxiv_2109_03117.firstWalkProb_boxes_eq_sum` prove the exact repaired
     formula with `(3 / 2) ^ j`, `(-1) ^ k`, `+ 3`, and `n = 3 * N - j` for all `N, j : ℕ`.

### 3. Shifted Modulo-3 Exponents for $[z^{3N+2}] g_\beta$ and $[z^{3N+1}] g_1$ (Section 3)

1. **Exact source locations**:
   - `main.tex`, Section 3, line 477 and Theorem 2, line 505:
     $$[z^{3N+1}] g_\beta = \frac{1}{3}[z^{3N}] g_1 = \sum_{i=0}^N \frac{2^{2i}}{3^{2N+i+1}} \binom{2N+1+i}{i}.$$

2. **Mathematical explanation**:
   As noted in Section 3 (line 362), after $n$ steps in the dual model the chain can reach state
   `boxes i` only when $n \equiv i \pmod{3}$, and from $g_\beta = \frac{1}{3} z g_1$ (line 414)
   state `beta` is reachable only when $n \equiv 2 \pmod{3}$. Consequently, for every $N \ge 0$,
   $[z^{3N+1}] g_\beta = 0$ and $\frac{1}{3}[z^{3N}] g_1 = 0$, whereas the right-hand sum is
   strictly positive (equal to $\frac{1}{3} \neq 0$ at $N = 0$). Writing $g_1 = \frac{27 t(1-t)}{z^2(1-3t)(4-3t)}$
   (line 437) introduces a factor $t / z^2 = \frac{4}{27} z + \dots$, shifting the exponents by
   $+1$: the right-hand sum equals $[z^{3N+2}] g_\beta = \frac{1}{3}[z^{3N+1}] g_1$.

3. **Compiling Lean counterexample** (`Papers/arxiv_2109_03117/DualModel.lean`):
   - `Papers.arxiv_2109_03117.dualBeta_printed_index_counterexample`: proves for all
     `N : ℕ` that `dualWalkProb (2 / 3) (1 / 3) (3 * N + 1) .beta = 0` and
     `(1 / 3) * dualWalkProb (2 / 3) (1 / 3) (3 * N) (.boxes 1) = 0`, while the right-hand sum
     is strictly positive (`= 1 / 3 ≠ 0` at `N = 0`).

4. **Sharp amended statements in Lean** (`Papers/arxiv_2109_03117/DualModel.lean`):
   - `Papers.arxiv_2109_03117.dualWalkProb_beta_three_mul_add_two_eq`,
     `Papers.arxiv_2109_03117.one_third_mul_dualWalkProb_boxes_one_three_mul_add_one`,
     `Papers.arxiv_2109_03117.dualWalkProb_boxes_one_three_mul_add_one`, and
     `Papers.arxiv_2109_03117.dualWalkProb_beta_three_mul_add_two` (along with the full
     series identities `dualStateSeries_one_eq_mk` and `dualBeta_eq_mk`).

## Source & Attribution

- **Title**: *An online bin-packing problem with an underlying ternary structure*
- **Author / Creator**: Helmut Prodinger
- **Copyright**: Copyright © 2021 Helmut Prodinger (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2109.03117](https://arxiv.org/abs/2109.03117)
  (`arXiv:2109.03117v1`, 2021-09-07; source `main.tex`)
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2109_03117/`,
  together with `README.md`, constitute an
  AI-generated Lean 4 formalization adapted from the source preprint (licensed under Apache-2.0).
  Where statements in the source preprint contain index, sign, or constant-factor discrepancies,
  both compiling counterexamples and repaired statements are documented in `## Formalization Notes`.
- **No Endorsement**: No endorsement of this formalization or adaptation by the original author is
  implied.

## Canonical Carriers

Built directly on `Mathlib` (`PMF`, `PowerSeries`, `LaurentSeries`, `Polynomial.dickson`,
`AdjoinRoot`, `Ring.choose`), `TauCeti` (`PowerSeries.rescale`, `PowerSeries.expand`, geometric
series), and `PaperLib` (`PowerSeries.lagrangeSeries`, `PowerSeries.lagrangeHermiteSeries`,
`PowerSeries.posSqrt`, `Pell.dicksonBinomCoeff`).

## Module Architecture

| Module | Lines | Scope (`main.tex`) |
|:--- | ---: |:--- |
| `Papers/arxiv_2109_03117/CubicKernel.lean` | 995 | Girard–Waring identities via Dickson polynomials, `oneSubPow` `(1 - X)^m`, Lagrange-inversion series `cubicParam` (`t(x)`) and `cubicHermite_coeff`, quadratic field `SqrtThreeField` (`ℚ(√3)`), discriminant root `cubicDiscSqrt`, conjugate roots `cubicSigma`, `cubicTau`, rational root `cubicBadRoot`, cubic kernel factorizations, and continuous outer-series evaluation `evalOuter`. |
| `Papers/arxiv_2109_03117/BinPackingWalks.lean` | 999 | Shared `BinPackingState` (`boxes i`, `beta`), finite-step Markov walk probabilities & `PMF`s (`firstWalkProb`, `firstStatePMF`, `dualWalkProb`, `dualStatePMF`), Chapman–Kolmogorov recurrences, mod-`3` reachability invariants, univariate/bivariate generating series, variable rescalings (`x = z^3`, `u = z U`, `V = u z`), and bivariate/rescaled kernel equations. |
| `Papers/arxiv_2109_03117/FirstModel.lean` | 1277 | Section 2 kernel-method solution: `x`-adic evaluation `evalXAdic`, closed form for `firstZeroSeriesX` and `firstRescaled` / `firstBivariate`, partial fractions over `ℚ(√3)⸨s⸩`, Girard–Waring `[U^m]` extraction, Hermite–Lagrange `[x^N U^j]` and walk-probability formulas (`intBinom`), `firstBeta`, and Section 2 formalization notes counterexamples. |
| `Papers/arxiv_2109_03117/DualModel.lean` | 992 | Section 3 kernel-method solution: `evalOuter` evaluation at `cubicSigma` and `cubicTau`, closed forms for `dualZeroSeriesX`, `dualOneShiftSeriesX`, `dualRescaled`, and `dualBivariate`, `[V^j]` and `[u^j]` formulas for `1 ≤ j`, explicit walk-probability formulas (`boxes j`, `boxes 0`, `boxes 1`, `beta`), full series expansions, and the Section 3 formalization note counterexample. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2 state diagram & Markov transition rules (lines 115–166) | `BinPackingWalks.lean` | `BinPackingState`, `binPackingStateEquivOptionNat`, `FirstArrival`, `stepFirst`, `arrivalProbFirst`, `firstPathDest`, `firstPathWeight`, `firstWalkProb`, `sum_firstWalkProb_eq_one`, `firstStatePMF` |
| Section 2 recursions for $f_0, f_\beta, f_1, f_i$ (lines 167–173) | `BinPackingWalks.lean` | `firstWalkProb_succ_boxes_zero`, `firstWalkProb_succ_beta`, `firstWalkProb_succ_boxes_one`, `firstWalkProb_succ_boxes_add_two`, `firstSeries_zero_eq`, `firstBetaSeries_eq`, `firstSeries_one_eq_of_add_eq_one`, `firstSeries_add_two_eq`, `firstStateSeries_zero_eq`, `firstBeta_eq`, `firstStateSeries_one_eq`, `firstStateSeries_one_eq'`, `firstStateSeries_add_two_eq` |
| Section 2 bivariate series $F(u, z)$, mod-`3` invariant, $u = zU$, $x = z^3$, kernel equation (lines 174–185) | `BinPackingWalks.lean` | `firstWalkProb_boxes_eq_zero_of_not_dvd`, `firstWalkProb_beta_eq_zero_of_mod_ne_one`, `firstBivariate`, `firstZeroSeriesX`, `firstRescaled`, `expand_firstZeroSeriesX`, `expand_coeff_firstRescaled`, `rescale_firstBivariate_eq_map_expand`, `firstRescaled_coeff_eq_zero_of_two_mul_lt`, `firstBivariate_kernel_eq`, `firstRescaled_kernel_eq` |
| Section 2 cubic parameter $x = \frac{27}{4}t(1-t)^2$, roots $U_1, U_2, U_3$, $\sigma, \tau, W$, kernel factorization (lines 188–200, 318–323) | `CubicKernel.lean` | `SqrtThreeField`, `sqrtThree`, `cubicParam`, `cubicParam_defining_eq`, `cubicParamS`, `cubicParamS_defining_eq`, `cubicDiscSqrt`, `cubicDiscSqrt_sq`, `cubicSigma`, `cubicTau`, `cubicBadRoot`, `one_sub_sigma_mul_one_sub_tau`, `firstKernel_factorization_rat`, `firstKernel_factorization_sqrtThree` |
| Section 2 kernel evaluation at $U_1$, $f_0 = \frac{1}{(1-t)(1-3t)}$, numerator division, factored $F(u)$ (lines 201–208, 228–232, Theorem 1 lines 314–323) | `FirstModel.lean` | `xAdicBoundedSubring`, `evalXAdic`, `two_mul_one_sub_three_cubicParam_mul_firstZeroSeriesX`, `firstZeroSeriesX_eq`, `firstStateSeries_zero_eq_expand`, `firstKernel_numerator_eq`, `firstRescaled_mul_quad_eq`, `firstRescaled_eq_mul_inv`, `firstRescaled_map_expand_eq`, `rescale_firstBivariate_eq_mul_inv`, `rescale_firstBivariate_map_expand_eq` |
| Section 2 coefficient extraction for $t(x)$ and $U_1(x)$ (lines 209–226; see `## Formalization Notes` §1 for line 224) | `CubicKernel.lean`, `FirstModel.lean` | `coeff_cubicParam_of_pos`, `coeff_cubicParam_eq_sub`, `coeff_inv_one_sub_cubicParam`, `coeff_two_thirds_inv_one_sub_cubicParam`, `coeff_zero_inv_one_sub_cubicParam_ne_two_thirds`, `coeff_cubicParam_eq_sub_int`, `cubicParam_eq_mk_sum`, `cubicBadRoot_eq_mk_sum` |
| Section 2 partial fractions of $\frac{1}{(1-\sigma U)(1-\tau U)}$ (lines 233–240) | `FirstModel.lean` | `two_mul_cubicDiscSqrt_mul_invOfUnit_sigma_tau`, `partialFraction_laurentSeries`, `partialFraction_laurentSeries_mid`, `partialFraction_laurentSeries_sym` |
| Section 2 Girard–Waring identities and $[U^m]$ expansion of $F(u, z)$ (lines 241–285, Theorem 1 lines 324–330; see `## Formalization Notes` §2d for line 284) | `CubicKernel.lean`, `FirstModel.lean` | `dickson_two_eq_sum`, `girardWaring_add_pow`, `girardWaring_add_pow_field`, `girardWaring_geomSum₂`, `girardWaring_sub_div`, `half_add_pow_cubicSigma_cubicTau`, `asym_geomSum_cubicSigma_cubicTau`, `coeff_asym_laurentSeries`, `coeff_invOfUnit_sigma_tau`, `coeff_inv_one_sub_sigma_mul_tau`, `coeff_invOfUnit_quad_rat`, `coeff_firstRescaled_eq_sum`, `X_pow_mul_firstStateSeries_eq`, `firstBivariate_second_sum_bound_m_zero_counterexample` |
| Section 2 Hermite–Lagrange inversion & explicit $[z^n u^j] F(u, z)$ (lines 286–310, Theorem 1 lines 331–335; see `## Formalization Notes` §2) | `CubicKernel.lean`, `FirstModel.lean` | `oneSubPow`, `cubicHermite_coeff`, `intBinom`, `coeff_coeff_firstRescaled_eq_sum`, `firstWalkProb_boxes_three_mul_sub_eq_sum`, `firstWalkProb_boxes_eq_sum`, `firstTheorem_printed_z_pow_N_counterexample`, `firstTheorem_printed_formula_counterexample`, `firstTheorem_printed_altSign_counterexample` |
| Section 2 special state $f_\beta(z)$ (Theorem 1 lines 336–350) | `FirstModel.lean` | `firstWalkProb_beta_three_mul_add_one`, `firstBeta_eq_mk` |
| Section 3 dual state diagram, Markov walk, mod-`3` invariant, recursions, $G(u, z)$, $V = u z$, kernel equation (lines 357–430) | `BinPackingWalks.lean` | `DualArrival`, `stepDual`, `arrivalProbDual`, `dualPathDest`, `dualPathWeight`, `dualWalkProb`, `sum_dualWalkProb_eq_one`, `dualStatePMF`, `dualWalkProb_boxes_eq_zero_of_mod_ne`, `dualWalkProb_beta_eq_zero_of_mod_ne_two`, `dualSeries_zero_eq_of_add_eq_one`, `dualBetaSeries_eq`, `dualSeries_one_eq_of_add_eq_one`, `dualSeries_add_two_eq`, `dualBivariate`, `dualZeroSeriesX`, `dualOneShiftSeriesX`, `dualRescaled`, `dualBivariate_eq_rescale_map_expand`, `dualBivariate_kernel_eq`, `dualRescaled_kernel_eq` |
| Section 3 dual denominator factorization, evaluation at $\sigma, \tau$, $g_0, g_1$, numerator division, $G(u)$ closed form (lines 431–451, Theorem 2 lines 483–487) | `CubicKernel.lean`, `DualModel.lean` | `dualKernel_factorization_sqrtThree`, `evalOuter`, `dualZeroSeriesX_eq`, `dualOneShiftSeriesX_eq`, `dualStateSeries_zero_eq_expand`, `X_sq_mul_dualStateSeries_one_eq_expand`, `dualKernel_numerator_eq`, `dualKernel_quadFactor_sqrtThree`, `dualKernel_numerator_sqrtThree`, `dualKernel_factorization_rat`, `dualRescaled_mul_one_sub_badRoot`, `dualRescaled_eq`, `dualRescaled_eq_mul_mk`, `dualBivariate_mul_one_sub_badRoot`, `dualBivariate_eq` |
| Section 3 $[V^j] G(u)$ and $[u^j] G(u)$ for $j \ge 1$ (lines 452–460, Theorem 2 lines 489–497) | `DualModel.lean` | `coeff_zero_dualRescaled`, `coeff_dualRescaled_of_pos`, `dualStateSeries_of_pos`, `coeff_dualBivariate_of_pos` |
| Section 3 explicit $[z^{j+3N} u^j] G(u, z)$ and $g_0$ (lines 461–474, Theorem 2 lines 498–504) | `DualModel.lean` | `coeff_coeff_dualRescaled_of_pos`, `dualWalkProb_boxes_of_pos`, `coeff_dualZeroSeriesX_eq`, `dualWalkProb_boxes_zero`, `dualStateSeries_zero_eq_mk`, `dualStateSeries_zero_eq_expand_mk` |
| Section 3 special states $g_\beta, g_1$ (lines 475–478, Theorem 2 lines 505–506; see `## Formalization Notes` §3) | `DualModel.lean` | `dualWalkProb_boxes_one_three_mul_add_one`, `dualWalkProb_beta_three_mul_add_two_eq`, `one_third_mul_dualWalkProb_boxes_one_three_mul_add_one`, `dualWalkProb_beta_three_mul_add_two`, `dualStateSeries_one_eq_mk`, `dualStateSeries_one_eq_expand_mk`, `dualBeta_eq_mk`, `dualBeta_eq_expand_mk`, `dualBeta_printed_index_counterexample` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2109_03117
```
