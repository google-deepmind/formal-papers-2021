# Formalization of `arXiv:2110.06168v1`: Unified Theory for Time-Varying ARMA Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
*"A unified theory for ARMA models with varying coefficients: One solution fits all"*
(`TimeVarying_Sept21.tex`, `arXiv:2110.06168v1`).

All declarations are in `namespace Papers.arxiv_2110_06168`, compile with zero `sorry`s, and
depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero external literature axioms and zero conjecture axioms.

## Source & Attribution

- **Title**: *A unified theory for ARMA models with varying coefficients: One solution fits all*
- **Author(s)**: M. Karanasos, A. Paraskevopoulos, T. Magdalinos, A. Canepa
- **Copyright**: Copyright © 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, A. Canepa
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.06168 (`arXiv:2110.06168v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Mathematical scope**: Formalizes all mathematical definitions, constructions, lemmas,
  propositions, theorems, corollaries, Figure 1 (`commutative diagram`), and analytical examples in
  Sections 2–9 of `TimeVarying_Sept21.tex` (lines 162–1588). Minor discrepancies and missing
  hypotheses encountered in `arXiv:2110.06168v1` are witnessed by explicit counterexamples on
  genuine carriers and paired with sharp repaired theorems (detailed under
  [`## Formalization Notes`](#formalization-notes)).
- **Empirical application, prose, and omitted appendices**:
  - Section 10 (*Inflation Data*, lines 1589–1908) is an empirical econometric application to U.S.
    GDP deflator data (1963Q4–2018Q1) with unit-root/structural-break tables and Mathematica plots
    (Figures 2–3: `InflationPersistence-eps-converted-to.pdf`,
    `InflationVariance-eps-converted-to.pdf`, `InflationPersistenceFO-eps-converted-to.pdf`, and
    `MeanInflationFO-eps-converted-to.pdf`) evaluating the Section 9 DAB-AR(2; 2) persistence
    formulas formalized in `Examples.lean`.
  - Section 11 (*Conclusions and Future Work*, lines 1909–1960) is prose summary and discussion.
  - As noted in the preprint title footnote (line 55) and Section 8.3 (line 1432, referencing an
    omitted Appendix section on time-varying ARMA polynomials), the paper's appendices are omitted
    from `TimeVarying_Sept21.tex` before `\end{document}` (line 2299); full Lean proofs of all
    stated propositions and theorems are supplied directly.
- **Canonical shared carriers**: Reuses Mathlib measure/probability/Hilbert-space/matrix/Kronecker
  and polynomial infrastructure together with five domain modules from `PaperLib`:
  - `PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical` (`Polynomial.gegenbauerPoly`)
  - `PaperLib.Probability.Moments.ConditionalCovariance` (`condCov`, `condVar`)
  - `PaperLib.Probability.Process.DownwardCondExp` (`tendsto_eLpNorm_two_condExp_antitone`,
    `tendsto_integral_abs_condExp_antitone_of_trivial`)
  - `PaperLib.Statistics.TimeSeries.ARMAFilter` (`ProbabilityTheory.backShift`,
    `armaTransferSeries`)
  - `PaperLib.Statistics.TimeSeries.WhiteNoise` (`IsWhiteNoise`)

## Module Map

| Module | Source sections (`TimeVarying_Sept21.tex`) | Key contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2110_06168.lean`](Papers/arxiv_2110_06168/) | All | Root export importing all 17 leaf modules |
| [`Hessenberg.lean`](Papers/arxiv_2110_06168/Hessenberg.lean) | Sec. 2.2, 3.1–3.3, 6.1, 7.1 | Principal & MA Hessenbergians, Widom Toeplitz formula, fundamental solutions, `arma_explicit_rep`, companion matrix products |
| [`Gegenbauer.lean`](Papers/arxiv_2110_06168/Gegenbauer.lean) | Sec. 3.4 | Gegenbauer recurrence, generating function (`\|z\| < 1`), boundary divergence (`\|z\| = 1`), banded Hessenbergian determinants |
| [`SkewPolynomials.lean`](Papers/arxiv_2110_06168/SkewPolynomials.lean) | Sec. 8.1 | `TimeVaryingLagOp R` skew power series ring, `skewPolySubring`, monic inversion, $\ell^1$ Fubini associativity |
| [`TimeInvariantStability.lean`](Papers/arxiv_2110_06168/TimeInvariantStability.lean) | Sec. 4.1 | Time-invariant characteristic-root stability equivalence (`tendsto_principalDet_const_iff_norm_lt_one`, `tendsto_principalDet_const_real_iff_norm_lt_one`) for arbitrary root multiplicities |
| [`WoldDecomposition.lean`](Papers/arxiv_2110_06168/WoldDecomposition.lean) | Sec. 2.1, 4.1, 5.1 | `IsInnovationProcess`, `SolvesTVARMA`, `IsAsymptoticallyStableL2`, deterministic/stochastic stability (Thm. 2), Wold–Cramér existence & uniqueness (Thms. 3–4, Cor. 2) |
| [`Moments.lean`](Papers/arxiv_2110_06168/Moments.lean) | Sec. 4.1, 5.2–5.3 | Unconditional moments & Fig. 1 diagram (Prop. 3), repaired autocovariance summability (Prop. 4), counterexamples for Thm. 2(ii) & Prop. 4, ARMA(1,1) witness |
| [`Invertibility.lean`](Papers/arxiv_2110_06168/Invertibility.lean) | Sec. 6.1 | `HasAbsSummableMAGreen`, repaired invertibility under $L^2$-boundedness (Thm. 5), uniform corollary, counterexample without $L^2$-boundedness |
| [`Forecasting.lean`](Papers/arxiv_2110_06168/Forecasting.lean) | Sec. 6.2–6.3 | Infinite/finite optimal linear forecasts (Props. 5–6), remote-past limits, Hallin MSE asymmetry, forward asymptotic efficiency (Prop. 7, Cor. 3) |
| [`PolynomialOperators.lean`](Papers/arxiv_2110_06168/PolynomialOperators.lean) | Sec. 8.2–8.3 | Skew operators `xiOp`, `xiPartOp`, `xiHomOp`, `xiWoldOp`, `xiMAOp`, `prop_poly_innovation_decomp`, `theorem_general_polynomial_rep`, `theorem_wold_polynomials` |
| [`Examples.lean`](Papers/arxiv_2110_06168/Examples.lean) | Sec. 3.4, 4.2, 5.3, 9 | Gegenbauer Hessenbergian bridge; two-regime, periodic, modular periodic, exponential AR(1) examples; DAB-AR(2; 2) (Cor. 5, Prop. 12) & persistence |
| [`RandomCoeffARCore.lean`](Papers/arxiv_2110_06168/RandomCoeffARCore.lean) | Sec. 7.2 | Spectral norm `spectralNorm`, `revCompanionProd`, deterministic chain, i.i.d. perpetuity symmetries, Erhardsson annulus–stopping-time lemma |
| [`RandomCoeffAR.lean`](Papers/arxiv_2110_06168/RandomCoeffAR.lean) | Sec. 7.2 | `CondRC`, a.s. bridge to `‖C_{t,s}‖ → 0`, `SolvesRCARVec`, repaired RC-AR($p$) equivalences (`theorem_rcar_equiv`, `theorem_rcar_one_equiv`) |
| [`RandomCoeffARExamples.lean`](Papers/arxiv_2110_06168/RandomCoeffARExamples.lean) | Sec. 7.2 | Omitted-drift counterexample, left-vs-right product counterexample ($p = 2$), non-vacuous RC-AR(1) witness (`rcar_concrete_witness`) |
| [`GeneralizedRCAR.lean`](Papers/arxiv_2110_06168/GeneralizedRCAR.lean) | Sec. 7.3 | Cases I–IV, `grc_mean_eq` (Prop. 8), Kronecker covariances (`grc_autocovariance`, Thm. 7), GRC-AR(2) (Cor. 4), order-2 remark counterexamples & witness |
| [`DoubleStochasticAR.lean`](Papers/arxiv_2110_06168/DoubleStochasticAR.lean) | Sec. 7.4 | `SolvesDSARCoeffs`, first/second-order stoch. Green summability, DS-AR($p$) Wold–Cramér & stationary theorems (Thms. 8–9) |
| [`DoubleStochasticMoments.lean`](Papers/arxiv_2110_06168/DoubleStochasticMoments.lean) | Sec. 7.4 | Repaired DS-AR($p$) unconditional moments & variance (Prop. 9), conditional prediction, error & variance (Prop. 10), remote-past limits |
| [`DoubleStochasticExamples.lean`](Papers/arxiv_2110_06168/DoubleStochasticExamples.lean) | Sec. 7.4 | Literal v1 Props. 9–10 variance counterexamples, joint DS-AR(1) non-vacuity witness (`dsar_joint_nonvacuity_witness`) |

## Formalization Notes

Every minor mathematical discrepancy, missing hypothesis, or typographical detail identified in
`TimeVarying_Sept21.tex` (`arXiv:2110.06168v1`) during
formalization is witnessed by an explicit `0`-`sorry` counterexample theorem under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) and paired with a sharp repaired theorem in
`namespace Papers.arxiv_2110_06168`.

1. **Gegenbauer Power Series Boundary Divergence (Section 3.4)**:
   - **Source location**: Example 2 (`TimeVarying_Sept21.tex:455–457`, `arXiv:2110.06168v1`).
   - **Preprint statement**: States $(1 - 2\phi z + z^2)^{-d} = \sum_{j=0}^{\infty} c_j z^j$ for
     $|z| \le 1$, $|\phi| \le 1$, and $0 < d < 1/2$.
   - **Note**: On the boundary $|z| = 1$, when $(\phi, z) = (1, 1)$ (or $(-1, -1)$),
     $1 - 2\phi z + z^2 = 0$, so $(1 - 2\phi z + z^2)^{-d}$ is singular for $d > 0$ and the series
     diverges because $c_j^{(d)}(1) \ge 2d / j$ for all $j \ge 1$.
   - **Lean formalization (`Gegenbauer.lean`)**: Divergence/sharpness witnessed by
     `not_summable_gegenbauerCoeff_one_at_one`, `gegenbauerCoeff_one_ge_div`, and
     `gegenbauer_boundary_sharpness_witness`; sharp repair proved in
     `hasSum_gegenbauerCoeff_mul_pow` and `gegenbauer_example_generating_and_bound` for $|z| < 1$
     and $|\phi| \le 1$ (with uniform bound $|c_j^{(d)}(\phi)| \le 1$ for $0 < d < 1/2$).

2. **Stochastic $L^2$ Asymptotic Stability Requires Decoupling (Section 4.1)**:
   - **Source location**: Theorem 2(ii) (`TimeVarying_Sept21.tex:519`, `arXiv:2110.06168v1`).
   - **Preprint statement**: Claims that for stochastic AR coefficients with
     $\sup_t \mathbb{E}[\phi_m^2(t)] < \infty$, any $L^2$-bounded solution $y_t$ is asymptotically
     stable in $L^2$ if $\xi(t, s) \xrightarrow{L^2} 0$ as $s \to -\infty$.
   - **Note**: Without an independence or moment-factorization condition decoupling future
     coefficients $\{\phi_m(u) : u > s\}$ from past initial values $\{y_{s+1-m}\}$ (and cross
     terms), $\xi(t, s) \xrightarrow{L^2} 0$ alone does not force $\xi(t, s)\,y_s \xrightarrow{L^2} 0$.
   - **Lean formalization (`Moments.lean`, `WoldDecomposition.lean`)**: Counterexample
     `exists_stoch_ar_not_asymptoticallyStableL2`; sharp repairs `theorem_asymptotic_stability_stoch`
     and `theorem_asymptotic_stability_stoch_of_iIndepFun`.

3. **Two-Regime Smooth Transition Exponent (Section 4.2)**:
   - **Source location**: Example 3 (`TimeVarying_Sept21.tex:536–538`, `arXiv:2110.06168v1`).
   - **Preprint statement**: For $t \ge t_2 > t_1 \ge s$, prints
     $\xi(t, s) = \phi_1^{t_1 - s + 1} \bigl(\prod_{r=t_1+1}^{t_2-1} \phi(r)\bigr) \phi_2^{t - t_2 + 1}$.
   - **Note**: The $\mathrm{AR}(1)$ principal determinant $\xi(t, s) = \prod_{r=s+1}^{t} \phi(r)$
     spans $\{s+1, \dots, t\}$; thus the pre-break block $\{s+1, \dots, t_1\}$ has $t_1 - s$
     factors, not $t_1 - s + 1$ (off by one).
   - **Lean formalization (`Examples.lean`)**: Counterexample `twoRegime_exponent_counterexample`
     (`1 / 3 ≠ 1 / 6`); sharp repair `principalDet_arOne_twoRegime`.

4. **Autocovariance Absolute Summability Requires a Forward Bound (Section 5.3)**:
   - **Source location**: Proposition 4 discussion (`TimeVarying_Sept21.tex:700–702`,
     `arXiv:2110.06168v1`).
   - **Preprint statement**: Claims that backward absolute summability
     $\sum_{r=-\infty}^t |\xi(t, r)| < \infty$ for all $t$ implies
     $\sum_{\ell=0}^\infty |\gamma_t(\ell)| < \infty$ for all $t$.
   - **Note**: In $\gamma_t(\ell) = \sum_{r=-\infty}^{t-\ell} \xi_q(t, r)\,\xi_q(t-\ell, r)\,\sigma^2(r)$,
     backward summability at each fixed $t$ does not bound $\xi_q(t - \ell, r)$ uniformly as
     $\ell \to \infty$ (hence $t - \ell \to -\infty$).
   - **Lean formalization (`Moments.lean`)**: Counterexample
     `not_summable_abs_cov_of_hasAbsSummableGreen`; sharp repairs
     `summable_abs_cov_woldCramerProcess_of_forward_bound`,
     `summable_abs_cov_woldCramerProcess_of_forward_tsum_bound`, and
     `summable_abs_cov_woldCramerProcess_const` (with witness `altARMA11_woldCramer_witness`).

5. **Modular Periodic AR(1) Variance Sum Missing Square (Section 5.3)**:
   - **Source location**: Example 5 (`TimeVarying_Sept21.tex:746–754`, `arXiv:2110.06168v1`).
   - **Preprint statement**: Displays
     $\sum_{r=-\infty}^t \xi^2(t, r) = \frac{1}{1-\beta^2}\sum_{r=t-n+1}^t \prod_{j=0}^{t-r-1-n[(t-r)/n]} \beta_{t-j-n[(t-j)/n]}$
     (lines 751–753), omitting the exponent `^ 2` on the inner remainder product (and typesetting
     the subscript `t - j - n[(t-j)/n]` at lines 747 and 753 as `\beta_{t-j} - n[\frac{t-j}{n}]`).
   - **Lean formalization (`Examples.lean`)**: Counterexample
     `periodicMod_missing_square_counterexample` (`4 / 3 ≠ 8 / 5` for `n = 2`, `β₀ = β₁ = 1/2`);
     sharp repairs `tsum_sq_principalDet_periodicMod` and `tsum_sq_principalDet_periodicMod_Icc`.

6. **Exponential AR(1) Exponents and Missing $\lambda^{1/T}$ Factor (Section 5.3)**:
   - **Source location**: Example 6 (`TimeVarying_Sept21.tex:776, 778, 785–788`,
     `arXiv:2110.06168v1`).
   - **Notes**:
     1. Line 776 (and line 787): for $r \in \{1, \dots, T-1\}$, prints
        $\lambda^{-((T+1)/2 + r(r-1)/(2T))}$ instead of $\lambda^{-((T-1)/2 + r(r+1)/(2T))}$.
     2. Line 778: for $r \le 0$, prints $\xi(t, r) = \phi^{1-r}\xi(t, 1)$, omitting the factor
        $\lambda^{1/T}$ from $\phi(1) = \phi\lambda^{1/T}$ (consequently line 785 writes
        $\xi^2(t, 1)/(1 - \phi^2)$ rather than $\xi^2(t, 0)/(1 - \phi^2)$).
   - **Lean formalization (`Examples.lean`)**: Counterexamples `expAr_mid_exponent_counterexample`
     (`4 ≠ 2`) and `expAr_nonpos_factor_counterexample` (`4 ≠ 2`); sharp repairs
     `principalDet_expAr_mid`, `principalDet_expAr_mid_alt`, `principalDet_expAr_nonpos`,
     `principalDet_expAr_nonpos_eq_one`, and `tsum_sq_principalDet_expAr`.

7. **MA Principal Matrix Sign Typo & Invertibility $L^2$-Boundedness (Section 6.1)**:
   - **Source location**: MA principal matrix display (`TimeVarying_Sept21.tex:825`) and Theorem 5
     (`TimeVarying_Sept21.tex:851–857`, `arXiv:2110.06168v1`).
   - **Notes**:
     1. Line 825 (typo): subdiagonal entry $(t - s - 1, t - s - q + 1)$ of $\mathbf{\Theta}(t, s)$
        prints $\theta_{q-1}(t-1)$ without its leading minus sign (`-θ_{q-1}(t-1)` in
        `maPrincipalMatrix` in `Hessenberg.lean`).
     2. Lines 851–857 (Theorem 5): pointwise backward summability $\sum_{r=-\infty}^t |\xi(t, r)| < \infty$
        and $\sum_{r=-\infty}^t |\vartheta(t, r)| < \infty$ do not imply $\sup_{r \le t} \|y_r\|_{L^2} < \infty$,
        allowing $\sum_{r=-\infty}^t \|\vartheta_p(t, r)\, y_r\|_{L^2}$ to diverge unless $y$ is
        $L^2$-bounded (e.g., via the uniform absolute summability condition).
   - **Lean formalization (`Invertibility.lean`)**: Counterexample
     `not_summable_invertibility_of_hasAbsSummableGreen`; sharp repairs `theorem_invertibility`
     (under explicit $L^2$-boundedness of $y$) and `corollary_invertibility_of_uniform` (under
     `HasUniformAbsSummableGreen`).

8. **Companion Product Entry Index Typo (Section 7.1)**:
   - **Source location**: Displayed matrix $\mathbf{C}_{t, s}$ (`TimeVarying_Sept21.tex:1016`,
     `arXiv:2110.06168v1`).
   - **Note**: Entry $(2, 1)$ prints $\xi^{(1)}(t-1, s-1)$ instead of $\xi^{(1)}(t-1, s)$ (whereas
     line 1024 explicitly specifies $(n+1, m)$-entry $\xi^{(m)}(t-n, s)$). Verified in
     `companionProd_apply_eq_fundamentalSol` (`Hessenberg.lean`).

9. **RC-AR($p$) Theorem 6 Drift Omission and Left-vs-Right Matrix Product (Section 7.2)**:
   - **Source location**: Theorem 6 (`TimeVarying_Sept21.tex:1038–1052`, `arXiv:2110.06168v1`).
   - **Notes**:
     1. *Omitted drift in `(ii)–(v)`*: Line 1030 allows i.i.d. random drift $\phi_{0, t}$ in
        $\boldsymbol{\phi}_t^\ast = (\phi_{0t}, \boldsymbol{\phi}_t')$, so the state-space forcing
        vector is $\boldsymbol{\beta}_r = \phi_{0, r}\mathbf{e}_0 + \boldsymbol{\varepsilon}_r$;
        writing $\mathbf{C}_{r-1,s}\boldsymbol{\varepsilon}_r$ in `(ii)–(v)` without the drift fails
        equivalence with convergence in distribution `(i)` even for $p = 1$.
     2. *Left vs. right product order for $p \ge 2$*: Unrolling
        $\mathbf{y}_t = \mathbf{\Phi}_t \mathbf{y}_{t-1} + \boldsymbol{\beta}_t$ produces the
        left-multiplied product $\mathbf{C}_{t,r} = \mathbf{\Phi}_t \cdots \mathbf{\Phi}_{r+1}$,
        whereas the associated i.i.d. perpetuity sum in `(ii)–(v)` requires the reverse
        (right-multiplied) product $\tilde{\mathbf{C}}_{r-1, s} = \mathbf{\Phi}_{s+1}\cdots \mathbf{\Phi}_{r-1}$.
        For $p \ge 2$, the left and right products induce different finite-time laws and limiting
        perpetuity distributions (for $p = 1$ they coincide).
   - **Lean formalization (`RandomCoeffAR.lean`, `RandomCoeffARExamples.lean`)**: Counterexamples
     `rcar_omitted_drift_counterexample` and `rcar_left_vs_right_product_counterexample`
     (alongside witness `rcar_concrete_witness`); sharp repairs `theorem_rcar_left_equiv_four`,
     `theorem_rcar_equiv_of_iid_joint`, `theorem_rcar_equiv`, and `theorem_rcar_one_equiv`.

10. **GRC-AR($p$) Order-2 Remark Equivalence Fails for $p \ge 2$ and GRC-AR(2) Guard (Section 7.3)**:
    - **Source location**: Remark following Theorem 7 (`TimeVarying_Sept21.tex:1149`) and
      Corollary 4 (`TimeVarying_Sept21.tex:1151–1186`, `arXiv:2110.06168v1`).
    - **Preprint statement**: Remarks that Condition 2 ($|\sum_{m=1}^p \phi_m| < 1$) is
      equivalent to $\lim_{\ell \to \infty} \xi_\ell^{(1)} = 0$, and states Corollary 4 under
      $1 - \frac{2\bar{\phi}_{12}\phi_1}{1 - \phi_2} > \bar{\phi}_{11} + \bar{\phi}_{22}$.
    - **Note**: For $p = 1$, the equivalence holds (`grcMeanCond_one_iff_tendsto`), and for all
      $p$, $\xi_\ell^{(1)} \to 0 \implies \gamma(\ell) \to 0$. For $p \ge 2$, both directions of the
      equivalence between Condition 2 and $\xi_\ell^{(1)} \to 0$ fail. In Corollary 4, positivity
      of $D = (1 - \phi_2^2)(1 - \bar{\phi}_{11} - \bar{\phi}_{22}) - 2\bar{\phi}_{12}\phi_1(1 + \phi_2)$
      also uses $|\phi_2| < 1$, which is implied by Condition 3
      ($\rho(\mathbb{E}[\mathbf{\Phi}_t^{\otimes 2}]) < 1$, proved in
      `grcAr2_abs_phi2_lt_one_of_spectralRadiusLtOne`) and made explicit in `grcAr2_autocovariance`.
    - **Lean formalization (`GeneralizedRCAR.lean`)**: Counterexamples
      `grc_remark_counterexample_cond_not_tendsto` ($(\phi_1, \phi_2) = (-3/2, 1)$: Condition 2
      holds yet $|\xi_\ell^{(1)}| \to \infty$) and `grc_remark_counterexample_tendsto_not_cond`
      ($(\phi_1, \phi_2) = (-7/5, -12/25)$: $\xi_\ell^{(1)} \to 0$ yet $|\phi_1 + \phi_2| = 47/25 > 1$),
      corollary `grcAr2_autocovariance`, and joint witness `grcWitness_satisfies_main_theorems`.

11. **DS-AR($p$) Summability, Stationarity, Variance Cross-Covariances, and Remote-Past Limits (Section 7.4)**:
    - **Source location**: Theorems 8–9 (`TimeVarying_Sept21.tex:1218–1233`), Proposition 9
      (`TimeVarying_Sept21.tex:1250`), and Proposition 10
      (`TimeVarying_Sept21.tex:1266, 1272, 1286, 1289`, `arXiv:2110.06168v1`).
    - **Notes**:
      1. *Summability and joint stationarity (Theorems 8–9, Proposition 9)*: When $\phi_0 = 0$, the
         paper's second-order summability condition `HasSecondOrderSummableStochGreen` alone yields
         the exact equivalence and variance formula (`theorem_dsar_wold_repr_zero_drift`,
         `theorem_dsar_stationary_wold_zero_drift`, `prop_dsar_variance_zero_drift`). When
         $\phi_0 \ne 0$, $L^2(\mu)$ convergence of the random-Green drift series
         $\phi_0 \sum_{n=0}^{\infty} \xi(t, t - n)$ is formalized under the stronger $L^2$-norm
         summability condition `HasL2AbsSummableStochGreen` (and Theorem 9 assumes joint strict
         stationarity `IsStrictlyStationaryPair` of $(\phi, \varepsilon)$).
      2. Line 1250 (Proposition 9): prints
         $\mathrm{Var}(y_t) = \phi_0^2 \sum_{r=-\infty}^t \mathrm{Var}(\xi(t, r)) + \sigma_\varepsilon^2 \sum_{r=-\infty}^t \mathbb{E}[\xi^2(t, r)]$,
         omitting pairwise covariances $2\sum_{r < u} \mathrm{Cov}(\xi(t, r), \xi(t, u))$ when
         $\phi_0 \ne 0$ and the random Green functions $\{\xi(t, r)\}$ are correlated.
      3. Line 1286 (Proposition 10): prints
         $\mathrm{Var}(y_t \mid \mathcal{K}_s) = \phi_0^2 \sum_{r=s+1}^t \mathrm{Var}(\xi(t, r) \mid \mathcal{K}_s) + \sigma_\varepsilon^2 \sum_{r=s+1}^t \mathbb{E}[\xi^2(t, r) \mid \mathcal{K}_s] + \sum_{m=1}^p \mathrm{Var}(\xi^{(m)}(t, s) \mid \mathcal{K}_s) y_{s+1-m}^2$,
         omitting both within-group conditional covariances and cross-covariances between $\xi(t, r)$
         and $\xi^{(m)}(t, s)\,y_{s+1-m}$ when $\phi_0 \ne 0$.
      4. Lines 1272 and 1289 (Proposition 10 remote-past limits): formalized in
         `tendsto_dsar_opt_pred_and_cond_mse_atBot` for any observation $\sigma$-algebra family
         `mFs s` dominated by a monotone past filtration `mHist s` with $\mu$-trivial remote-past
         tail $\sigma$-algebra $\bigcap_s \mathcal{H}_s$ (encompassing genuinely autocorrelated
         DS-AR($p$) coefficients), establishing $L^2(\mu)$ convergence of $\mathbb{E}[y_t \mid \mathcal{F}_s]$
         to $\mathbb{E}[y_t]$ and $L^1(\mu)$ convergence of the conditional variance random variable
         $\mathrm{Var}(y_t \mid \mathcal{F}_s)$ (and its expectation) to $\mathrm{Var}(y_t)$.
      5. Line 1266 (minor notation typo): writes $i = 1, \dots, m$ for $m = 1, \dots, p$ and
         $\phi_{i, s+1}$ for $\phi_{i, s-1}$ in the lag observation block
         $\{\phi_{i,s}, \phi_{i,s-1}, \dots, \phi_{i,s+1-p_i}\}$.
    - **Lean formalization (`DoubleStochasticAR.lean`, `DoubleStochasticMoments.lean`,
      `DoubleStochasticExamples.lean`)**: Counterexamples
      `prop_dsar_variance_literal_v1_counterexample` and
      `prop_dsar_cond_variance_literal_v1_counterexample` (alongside joint autocorrelated DS-AR(1)
      witness `dsar_joint_nonvacuity_witness`); sharp repairs `prop_dsar_variance`,
      `prop_dsar_variance_zero_drift`, `prop_dsar_variance_of_uncorrelated`, `prop_dsar_cond_variance`,
      `prop_dsar_cond_pred_obs`, `prop_dsar_cond_variance_one_step_arOne`, and
      `tendsto_dsar_opt_pred_and_cond_mse_atBot`.

12. **Time-Varying Polynomial Remark Typo and Omitted Appendix Reference (Section 8.2)**:
    - **Source location**: Remark 8 (`TimeVarying_Sept21.tex:1375–1378`) and Section 8.3
      (`TimeVarying_Sept21.tex:1432`, `arXiv:2110.06168v1`).
    - **Notes**:
      1. Line 1378: prose states the second sum in $\Xi_{t, q}^{(1)}(B)$ equals $1 - \Theta_t(B)$
         instead of $\Theta_t(B) - 1$; the displayed identity $\Xi_{t, q}^{(1)}(B) = \Theta_t(B)$ is
         exact (`xiMAOp_one` in `PolynomialOperators.lean`).
      2. Line 1432: references an Appendix section on time-varying ARMA polynomials, which is
         omitted from the compiled preprint (`\end{document}` at line 2299). Direct proofs of
         Theorems 10 and 11 (`theorem_general_polynomial_rep`, `theorem_wold_polynomials`) are
         provided in `PolynomialOperators.lean`.

13. **DAB-AR(2; 2) Regime-2 Boundary Coefficient and Variance Formula (Section 9)**:
    - **Source location**: Corollary 5 (`TimeVarying_Sept21.tex:1502`) and Proposition 12
      (`TimeVarying_Sept21.tex:1523–1535, 1549`, including Eq. (55) at `TimeVarying_Sept21.tex:1526`,
      `arXiv:2110.06168v1`).
    - **Notes**:
      1. Line 1502 (Corollary 5): when $t_2 < t_1$, the lag-2 coefficient at $r = t_2 + 1 \le t_1$ is
         regime 2's $\phi_{2, 2}$, whereas line 1502 prints $\phi_{2, 1}$ (and writes $\varepsilon_r$
         without the regime volatility factor $\sigma(r)$ that appears in the DAB-AR(2; 2) model
         equation and Proposition 12).
      2. Lines 1526, 1532–1535 (Proposition 12 / Eq. (55)): inherits $\phi_{2, 1}$ in place of
         $\phi_{2, 2}$ inside $C_{t_1 + l}$ (for one break $t_1 = t_2$, $\phi_{2, 1}$ is valid);
         line 1549 also omits the closing square bracket in $[(1 - \phi_{2, 3})^2 - \phi_{1, 3}^2]$.
    - **Lean formalization (`Examples.lean`)**: Counterexamples `dabAr2_explicit_rep_counterexample`
      and `dabAr2_variance_counterexample` (on `Fin 4 → Bool`, where $\mathrm{Var}(y_1) = 1 \ne 17 / 16$);
      sharp repairs `dabAr2_explicit_rep`, `dabAr2_explicit_rep_oneBreak`, `dabAr2VarC`,
      `dabAr2_variance`, `dabAr2_variance_oneBreak`, and `dabAr2_variance_zeroBreak`.
