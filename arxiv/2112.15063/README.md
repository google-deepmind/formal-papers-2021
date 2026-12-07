# Formalization of *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Isochronicity in 1 DOF*
- **Author(s)**: Dmitry Treschev
- **Copyright**: Copyright © 2022 Dmitry Treschev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15063 (`arXiv:2112.15063v1`); DOI: https://doi.org/10.1134/s1560354722020010; *Regular and Chaotic Dynamics*, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of D. Treschev's paper
*Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All mathematical definitions, lemmas,
propositions, Theorem 1, Corollary 2.1 (Equation `(2.6)`), Steps 1–8 of the proof,
Examples 1–2, a non-vacuous polynomial witness (`shearPullbackHam`), and genuine counterexamples
and sharp repairs for errata in `arXiv:2112.15063v1` are formalized inside
`namespace Papers.arxiv_2112_15063`.

Informal survey and numerical commentary in §1.3 Comments 1–3 (e.g., numerical evidence of
divergence in Example 1 and references to billiard literature in Example 3) make no theorem claims
in the source paper.

Verified errata in `arXiv:2112.15063v1` (together with compiling counterexamples and sharp repairs)
are documented in [Formalization Notes](#formalization-notes).

## Module Index

- [`Papers/arxiv_2112_15063.lean`](Papers/arxiv_2112_15063/): root umbrella importing all 20 modules below.
- [`IsochronousFlow.lean`](Papers/arxiv_2112_15063/IsochronousFlow.lean): §1.1 planar Hamiltonian vector fields on `ℝ × ℝ` via `TauCeti.stdSymplecticForm`, `IsIsochronousWithPeriod`, cutoff/Lipschitz bridge, and §1.3 Example 2 period-1 obstruction (`not_isIsochronousWithPeriod_one_of_elfimov_hyp`).
- [`WallisAbel.lean`](Papers/arxiv_2112_15063/WallisAbel.lean): §1.3 Example 2 Wallis–Beta power-series bounds and Gevrey-1 Abel integral inversion.
- [`Elfimov.lean`](Papers/arxiv_2112_15063/Elfimov.lean): §1.3 Example 2 Proposition 1.1 existence for period `π` and `π`-rescaled period `1`.
- [`PoissonLieSeries.lean`](Papers/arxiv_2112_15063/PoissonLieSeries.lean): §1.2 complex coordinates `(z, z̄)`, `H_2 = 2π z z̄`, Poisson Lie algebra, `sigmaSum`, `isochronicityCoeff`, `IsochronicityConditions`, and §1.3 Example 1 uniqueness (`existsUnique_radialSeries_isIsochronous`).
- [`LieOperatorDefs.lean`](Papers/arxiv_2112_15063/LieOperatorDefs.lean): §2.2–§3 formal operators, eigenvalues, iterated integrals `PhiFunc`, prepartition sets, `shiftedTupleSet`, `WComponent`, `WOp`, `sigmaHat`, and `pCoeff`.
- [`PolarSeriesAnalyticity.lean`](Papers/arxiv_2112_15063/PolarSeriesAnalyticity.lean): §1.2 polar level radius `polarRadius`, `polarActionArea`, reality symmetry `conj_coeff_eq_swap_of_real_series`, `sigmaSum_im_eq_zero`, and real-analyticity.
- [`ComplexPolarArea.lean`](Papers/arxiv_2112_15063/ComplexPolarArea.lean): §1.2 holomorphic implicit lift and Lagrange–Bürmann residue coefficients.
- [`PolarAreaSeries.lean`](Papers/arxiv_2112_15063/PolarAreaSeries.lean): §1.2 convergent power-series expansion `polar_action_area_series` of `polarActionArea`.
- [`ActionAreaIsochrony.lean`](Papers/arxiv_2112_15063/ActionAreaIsochrony.lean): §1.2 analytic equivalence `isIsochronousWithPeriod_one_iff_isochronicityConditions`.
- [`ResonantExponentialCore.lean`](Papers/arxiv_2112_15063/ResonantExponentialCore.lean): §2.2–§2.3 Step 1 resonance operator expansion and analytic properties of `PhiFunc`.
- [`ResonantExponentialDeriv.lean`](Papers/arxiv_2112_15063/ResonantExponentialDeriv.lean): §2.3 Step 2 (`WOp_eq_sum_phiHatMu`, `PhiFunc_eq_sum_div`) and Step 3 partial-derivative infrastructure.
- [`ResonantIntervals.lean`](Papers/arxiv_2112_15063/ResonantIntervals.lean): §2.4 Step 3 friendly interval sets (Proposition 2.2) and iterated-derivative formula (Proposition 2.3).
- [`PrepartitionSymmetrization.lean`](Papers/arxiv_2112_15063/PrepartitionSymmetrization.lean): §2.5–§2.6 Steps 4–5 (`psiHatMu_eq_sum_prepartition` / Proposition 2.4) and Step 5 `(2.13)` erratum counterexample.
- [`JetDyson.lean`](Papers/arxiv_2112_15063/JetDyson.lean): §2.6 finite-degree jet matrix operators and Dyson expansion `jetDysonSum_one_eq_exp`.
- [`BirkhoffNormalForm.lean`](Papers/arxiv_2112_15063/BirkhoffNormalForm.lean): §2.6 Birkhoff normal-form reduction (`exists_birkhoff_tower`, `exp_adJet_foldr_eq_one`).
- [`JetLaurentResidue.lean`](Papers/arxiv_2112_15063/JetLaurentResidue.lean): §2.6 bivariate Laurent-series residue extraction on finite jets.
- [`RadialPeriodInverse.lean`](Papers/arxiv_2112_15063/RadialPeriodInverse.lean): §2.6 radial period inversion (`radial_inv_coeff_eq_neg_pCoeff`), `GPolySeries`, and `jetDysonSum_one_eq_exp_G`.
- [`OperatorFactorization.lean`](Papers/arxiv_2112_15063/OperatorFactorization.lean): §2.7–§2.8 Steps 6–7 (`WBlock`, `wCoeffPair`, `wCoeff`, `WSubComponent`, `sum_wCoeff_eq`, `WComponent_eq_sum_pCoeff`).
- [`IsochronicityEquivalence.lean`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean): §2.1 & §3 Step 8 (`WOp_eq_zero_iff_isochronicityConditions`, `WOp_eq_zero_iff_forall_exp_adJet_eq_one`), plus §2.7–§2.8 errata counterexamples.
- [`MainTheorem.lean`](Papers/arxiv_2112_15063/MainTheorem.lean): synthesis of Theorem 1 (`isIsochronousWithPeriod_one_equivalences`), Example 1 reality/uniqueness, Example 2 Elfimov synthesis, `shearPullbackHam` non-vacuity witness, and `cubicErratumHam` `(1.7)` counterexample.

## Formalization Notes

### Source Paper Errata (`arXiv:2112.15063v1`)

This file documents mathematical discrepancies identified in the compiled text of D. Treschev,
*Isochronicity in 1 DOF*, `arXiv:2112.15063v1` (`main.tex`),
together with Lean 4 counterexamples and sharp repairs proved in `Papers/arxiv_2112_15063/`.

### 1. §1.2 Equation `(1.7)` (lines 226–230) and §2.8 (`p_d`, lines 740–742): Summation Upper Limit `d` vs `2d` and Omitted `(-1)^{s-1}` Sign

- **Compiled claim (`arXiv:2112.15063v1`, Theorem 1 & §2.8):**
  Equation `(1.7)` writes the necessary and sufficient isochronicity system as
  $$\sum_{s=1}^{d} \frac{(-1)^{s-1} (d+s)!}{s!(d+1)!} \Sigma_s^d = 0 \qquad (d = 1, 2, \ldots),$$
  with upper limit `s = d`, and §2.8 (lines 740–742) defines
  $$p_d = \sum_{s=1}^{d} \frac{(d+s)!}{s!(d+1)!} \widehat\Sigma_s^{d\cdot\mathbf{1}},$$
  likewise summing to `d` and omitting the alternating sign `(-1)^{s-1}`.
- **Counterexamples:**
  1. [`cubicErratumHam_counterexample`](Papers/arxiv_2112_15063/MainTheorem.lean): for the real-analytic cubic Hamiltonian
     $$H(x, y) = \pi(x^2 + y^2) + \frac{x^3 - 3 x y^2}{\sqrt{2}} = 2\pi z\bar{z} + z^3 + \bar{z}^3$$
     (`cubicErratumHam`, `cubicAntiDiagCoeff`), degree arithmetic forces `3s = 2(d + s)` (`s = 2d`),
     so `\Sigma_s^d = 0` for every `1 \le s \le d` and all `d \ge 1`. Thus every printed `(1.7)`
     equation holds identically for all `d \ge 1`, yet `\Sigma_2^1 = 2(2\pi)^{-2} \ne 0`,
     `¬ IsochronicityConditions cubicAntiDiagCoeff`, and `¬ IsIsochronousWithPeriod cubicErratumHam 1`.
  2. [`pCoeff_ne_printed_half_upper`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean): for `cubicAntiDiagCoeff`,
     `pCoeff cubicAntiDiagCoeff 1 = -3 (2\pi)^{-2} \ne 0`, while the `s \le 1` truncation vanishes.
  3. [`pCoeff_ne_printed_unsigned`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean): for `quarticDiagCoeff`
     (`2\pi z\bar{z} + z^2\bar{z}^2`) at `d = 2`, omitting `(-1)^{s-1}` flips `p_2` from
     `-2(2\pi)^{-2}` to `+2(2\pi)^{-2}`.
- **Sharp repair:** Consistent with Remark 1.1 (lines 214–221, establishing
  `1 \le k \le 2d`), `IsochronicityConditions` and `pCoeff` sum over `1 \le s \le 2d` with
  `isochronicityCoeff d s = (-1)^{s-1} (d+s)! / (s! (d+1)!)`, under which
  `isIsochronousWithPeriod_one_equivalences` (`MainTheorem.lean`) and
  `WOp_eq_zero_iff_isochronicityConditions` (`IsochronicityEquivalence.lean`) hold.

### 2. §1.3 Example 2 (Elfimov, lines 269–278): Period `π` vs `1` (Omitted `π` Normalization Factor)

- **Compiled claim (`arXiv:2112.15063v1`, §1.3 Example 2, Proposition 1.1):**
  For `H(x, y) = \varphi(y^2) f(x^2)` with `\varphi(0) = f(0) = 1` and `\varphi'(0) = f'(0) = 1`,
  for any real-analytic `f` there exists real-analytic `\varphi` such that the Hamiltonian system
  is isochronous (implicitly with period `1`, matching the paper's `H_2 = \pi(x^2 + y^2)` convention).
- **Counterexample:** [`not_isIsochronousWithPeriod_one_of_elfimov_hyp`](Papers/arxiv_2112_15063/IsochronousFlow.lean)
  proves that no `C^2` Hamiltonian `H(x, y) = \varphi(y^2) f(x^2)` satisfying `\varphi(0) = f(0) = 1`
  and `\varphi'(0) = f'(0) = 1` is locally isochronous with period `1`, because its quadratic part
  at the origin is `1 + x^2 + y^2`, whose linearized rotation has period `\pi \ne 1`.
- **Sharp repair:** [`exists_analyticAt_elfimov_isIsochronousWithPeriod_pi`](Papers/arxiv_2112_15063/Elfimov.lean) proves
  local isochronicity of `H(x, y) = \varphi(y^2) f(x^2)` with exact period `\pi`, and
  [`exists_analyticAt_elfimov_rescaled_isIsochronousWithPeriod_one`](Papers/arxiv_2112_15063/Elfimov.lean) (unified in
  [`elfimov_period_pi_and_rescaled_one`](Papers/arxiv_2112_15063/MainTheorem.lean)) proves period-`1` local
  isochronicity for the `\pi`-rescaled Hamiltonian `H(x, y) = \pi \varphi(y^2) f(x^2)`.

### 3. §2.6 Step 5 (Equations `(2.13)` and `(2.15)`, lines 591, 611–642): Sign of `\# K` in `d_{K,\mathbf{b}}`

- **Compiled claim (`arXiv:2112.15063v1`, §2.6 lines 591, 611–618, Proposition 2.4, Equation `(2.15)`):**
  Equation `(2.13)` (line 618) and line 591 define `d_{K,\mathbf{b}}` via the shifted
  sum `\langle \mathbf{b} \rangle_K := \sum_{j \in K} (\beta^{(j)} - \mathbf{1}) = (d_{K,\mathbf{b}} + \# K)\cdot \mathbf{1}`
  and take
  $$\alpha_{K,L,\mathbf{b}} = \frac{(-1)^{\# K - 1} d_{K,\mathbf{b}}!}{(d_{K,\mathbf{b}} - \# K - \# L + 1)!(2\pi)^{\# K + \# L - 1}}.$$
  Because `\sum_{j \in K} \beta^{(j)} = \langle \mathbf{b} \rangle_K + \# K \cdot \mathbf{1}`,
  the numerator `(d_{K,\mathbf{b}})!` requires `d_{K,\mathbf{b}}` to equal the unshifted coordinate sum
  `\sum_{j \in K} \beta^{(j)}_1` (so `\langle \mathbf{b} \rangle_K = (d_{K,\mathbf{b}} - \# K)\cdot \mathbf{1}`),
  rather than `\langle \mathbf{b} \rangle_K = (d_{K,\mathbf{b}} + \# K)\cdot \mathbf{1}` (which shifts
  `d_{K,\mathbf{b}}` downward by `2\# K`).
- **Counterexample:** [`psiHatMu_pair_five_zero_ne_printed`](Papers/arxiv_2112_15063/PrepartitionSymmetrization.lean) evaluates
  `psiHatMu ![(5, 0), (0, 5)] (mu (2, 1))`: for `K = {0, 1}` (`#K = 2`) and `L = ∅`,
  `\langle \mathbf{b} \rangle_K = (5 - 1, 0 - 1) + (0 - 1, 5 - 1) = (3, 3)` (`d = 3`,
  `\sum_{j \in K} \beta^{(j)} = (5, 5)`), giving `(-5 / (2\pi)) • adHam (mu (4, 4)) (mu (2, 1))`,
  whereas solving the printed equation `\langle \mathbf{b} \rangle_K = (d_{K,\mathbf{b}} + 2)\cdot \mathbf{1} = (3, 3)`
  gives `d_{K,\mathbf{b}} = 1` and `-1 / (2\pi)` instead of `-5 / (2\pi)`.
- **Sharp repair:** [`alphaBlock`](Papers/arxiv_2112_15063/LieOperatorDefs.lean) sets `d = \langle \mathbf{b} \rangle_{K,1}`
  and uses the falling factorial `(d + \# K)_{\# K + \# L - 1}` (matching `\sum_{j \in K} \beta^{(j)} = (d + \# K)\cdot \mathbf{1}`),
  under which [`psiHatMu_eq_sum_prepartition`](Papers/arxiv_2112_15063/PrepartitionSymmetrization.lean) holds unconditionally.

### 4. §2.7 Step 6 (Equation `(2.18)`, lines 706–721): Missing `(1 / n!)` Factor and Upper Bound `|b| / 2` vs `|b|`

- **Compiled claim (`arXiv:2112.15063v1`, §2.7, display preceding `(2.18)` and Equation `(2.18)`):**
  The display on line 709 and Equation `(2.18)` write `W^b = \sum_{1 \le n \le \kappa \le |b|/2} W^b_{n,\kappa}`
  with `W^b_{n,\kappa}` omitting the factor `1 / n!`, where `|b| = b_1 + b_2`.
- **Counterexamples:**
  1. [`WComponent_diag_two_two_ne_printed`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean): for `quarticDiagCoeff`
     (`z^2\bar{z}^2`) and `b = (2, 2)`, `WComponent quarticDiagCoeff (2, 2) (mu (1, 0)) = (-2) • mu (3, 2)`,
     whereas omitting `(1 / 2!)` from `WSubComponent quarticDiagCoeff (2, 2) 2 2` yields
     `(-4) • mu (3, 2) \ne (-2) • mu (3, 2)`.
  2. [`WComponent_diag_one_one_ne_half_bound`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean): for `cubicAntiDiagCoeff`
     (`z^3 + \bar{z}^3`) and `b = (1, 1)` (`|b| / 2 = 1`), the printed sum over
     `1 \le n \le \kappa \le |b| / 2 = 1` vanishes identically on `mu (1, 0)`, whereas
     `WComponent cubicAntiDiagCoeff (1, 1) (mu (1, 0)) \ne 0` (nonzero contribution occurs at `\kappa = 2 \le |b|`).
- **Sharp repair:** `WSubComponent` includes `((Nat.factorial n : ℂ)⁻¹)` and
  `WComponent_eq_sum_WSubComponent` (`OperatorFactorization.lean`) sums over `1 \le n \le \kappa \le |b|`.

### 5. §2.8 Step 7 (Proposition 2.6, lines 744–758): Omitted `(1 / n!)` Factor and Omitted `\sigma_j = 0` Boundary Case

- **Compiled claim (`arXiv:2112.15063v1`, §2.8 Proposition 2.6):**
  The resummation formula for `\sum_{\kappa \ge 1} W^b_{n,\kappa}` omits `1 / n!` and restricts
  the summation indices to `d_1, \ldots, d_n, \sigma_1, \ldots, \sigma_n \ge 1`.
- **Counterexamples:**
  1. [`WComponent_diag_two_two_ne_printed`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean): omitting `1 / n!` fails at
     `n = 2`, `b = (2, 2)` for `quarticDiagCoeff`.
  2. [`WComponent_diag_one_one_ne_pos_sigma`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean): for `quarticDiagCoeff`,
     `b = (1, 1)`, and `n = 1`, restricting to `1 \le \sigma \le d + 1` drops the `\sigma = 0`
     diagonal term `2\pi p_1 • adHam(mu (2, 2))` and gives `0`, whereas
     `WComponent quarticDiagCoeff (1, 1) (mu (1, 0)) = (2i) • mu (2, 1) \ne 0`.
- **Sharp repair:** `sum_wCoeff_eq` and `sum_WSubComponent_eq` (`OperatorFactorization.lean`)
  retain `((Nat.factorial n : ℂ)⁻¹)` and sum over `0 \le \sigma_j \le d_j + 1`, yielding
  `WComponent_eq_sum_pCoeff` and the Step 8 equivalence `WOp_eq_zero_iff_isochronicityConditions`.

### 6. §2.7–§3 (lines 671, 673, 686, 700, 726, 746, 766): Multidegree Shifts `b ∈ ℤ_+^2` vs `ℤ × ℤ`

- **Compiled claim (`arXiv:2112.15063v1`, §2.7–§3, lines 671, 673, 686, 700, 726, 746, 766):**
  The homogeneous expansion `\bW = \sum_{b \in \mZ_+^2} \bW^b` (line 671), Proposition 2.5 /
  Equation `(2.16)` (line 686), Equation `(2.17)` (`\bW^b_{\{A', A''\}}`, line 700),
  `\widehat\Sigma^b_\kappa` (line 726), Proposition 2.6 (line 746, evaluating
  `\widehat\Sigma_{\sigma_j}^{b_j - d_j \cdot \one}` at line 751), and `\bW^b = 0` (Equation `(3.1)`,
  line 766) restrict the multidegree shift `b` to the nonnegative quadrant `\mZ_+^2`. However,
  each monomial `\beta^{(j)} \in (\mZ_+^2)_*` satisfies only `\beta^{(j)} - \one \in \mZ^2` with
  `\beta^{(j)}_1 + \beta^{(j)}_2 \ge 3`, so shifted multidegrees `b = \langle \bb \rangle` and
  shifted sums `b_j - d_j \cdot \one` can have a negative coordinate (as low as `-\kappa` in a
  single component while `b_1 + b_2 \ge \kappa > 0`).
- **Counterexamples:** [`WComponent_neg_coord_ne_zero`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean) proves for
  the real-analytic cubic Hamiltonian `cubicErratumHam` (`H = 2\pi z\bar{z} + z^3 + \bar{z}^3`,
  `cubicAntiDiagCoeff`) that:
  1. at `b = (-1, 5) \notin \mZ_+^2`, `WComponent cubicAntiDiagCoeff (-1, 5) (mu (1, 0)) =
     (-18 i / (2\pi)^3) • mu (0, 5) \ne 0`;
  2. `MvPowerSeries.coeff (toFinsupp (0, 5)) (WOp cubicAntiDiagCoeff (mu (1, 0))) \ne 0`, whereas
     for every `b \in \mZ_+^2` (`0 \le b_1, b_2`), `MvPowerSeries.coeff (toFinsupp (0, 5))
     (WComponent cubicAntiDiagCoeff b (mu (1, 0))) = 0`, contradicting
     `\bW = \sum_{b \in \mZ_+^2} \bW^b` (line 671); and
  3. `sigmaHat cubicAntiDiagCoeff (-1, 2) 1 = (2\pi)^{-1} \ne 0` at `(-1, 2) \notin \mZ_+^2`
     (the shifted sum `(0, 3) - (1, 1)` appearing in `b_j - d_j \cdot \one` in line 751).
- **Sharp repair:** [`WComponent`](Papers/arxiv_2112_15063/LieOperatorDefs.lean), [`sigmaHat`](Papers/arxiv_2112_15063/LieOperatorDefs.lean),
  [`WComponent_eq_sum_prepartition_blocks`](Papers/arxiv_2112_15063/OperatorFactorization.lean),
  [`WComponent_eq_sum_WSubComponent`](Papers/arxiv_2112_15063/OperatorFactorization.lean),
  [`WComponent_eq_sum_pCoeff`](Papers/arxiv_2112_15063/OperatorFactorization.lean), and
  [`WOp_eq_zero_iff_forall_WComponent_eq_zero`](Papers/arxiv_2112_15063/IsochronicityEquivalence.lean) quantify `b` over all
  `ℤ × ℤ` (supported on `{b : ℤ × ℤ | 0 < b.1 + b.2}` with `-(d₁ + d₂) ≤ b_i`).
