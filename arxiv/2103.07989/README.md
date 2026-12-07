# Formalization of `arXiv:2103.07989v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Dmitrii Rachinskii and Samiha Rouf, *"Dynamics of SIR model with heterogeneous response to intervention policy"*, `arXiv:2103.07989v1` (`2021-03-14`, `Paper_copy.tex`), inside `namespace Papers.arxiv_2103_07989`.

## Source & Attribution

- **Title**: *Dynamics of SIR model with heterogeneous response to intervention policy*
- **Author(s)**: Dmitrii Rachinskii, Samiha Rouf
- **Copyright**: Copyright © 2021 Dmitrii Rachinskii, Samiha Rouf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07989 (`arXiv:2103.07989`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage (`arXiv:2103.07989v1`)**:
  - **Sections 2.1–2.3 (`SwitchedModel.lean`)**: base and normalized SIR vector fields, time-rescaling equivalence, positive invariance and global well-posedness on `closedPosQuadrant`, `openPosQuadrant`, and `sirSimplex`, global asymptotic stability of `(0, 1)` for `0 ≤ R₀ < 1`, saddle instability of `(0, 1)` and global stability of `endemicEq` for `1 < R₀`, stable-focus criterion `ρ * R₀² < 4 * (R₀ - 1)`, non-ideal relay operators, two-threshold switched SIR system, Proposition 1 (equilibrium classification and bistability), and numerical parameter benchmark (`paper_benchmark_params_witness`).
  - **Sections 3.1–3.3 & Appendix 6.1 (`Preisach/Relay.lean`, `Preisach/Operators.lean`, `Preisach/Solutions.lean`, `Preisach/Semiflow.lean`)**: Preisach half-plane and triangle `Π`, positive bounded probability densities (`IsPreisachDensity`), `uniformPreisachDensity`, `truncatedGaussianDensity`, compatible initial states (`IsCompatibleInit`), finite-jump property on compact intervals, continuous/discrete/general-measure Preisach operators, exact `L¹(Π)` Lipschitz stability (`preisachOp_lipschitz`), metric phase space `U ⊂ ℝ² × L¹(Π; ℝ)` (`PreisachPhasePoint`), positive invariance, Grönwall bound, Picard–Lindelöf global existence and uniqueness, continuous dynamical semiflow `Φ : ℝ≥0 × U → U`, equilibria, and periodic solutions.
  - **Section 3.3 & Appendix 6.2 (`Preisach/Envelopes.lean`, `EndemicContinuum.lean`)**: upper, lower, and interpolated reproduction envelopes (`R̂⁰`, `R̂¹`, `R̂^θ`), Fubini iterated integrals, Lipschitz continuity, strict monotonicity on `[0, 1]`, upper-envelope characterization (Eq. (50)), uniqueness of the infection-free equilibrium `E_*`, and Proposition 2 (`proposition_two`, showing that endemic equilibria form a non-degenerate closed segment strictly inside `openSegment ℝ E_{int} E_{nat}`).
  - **Section 3.4, Section 4 & Appendix 6.3 (`DiracLimit.lean`)**: weak probability-measure formulation of Preisach densities, uniform concentration of envelopes, endpoint limits, Proposition 3 (`proposition_three`, `proposition_three_nhds_zero`) classifying the Dirac limit of the endemic segment across all three parameter regimes, and unconditional realization on the truncated Gaussian density family (`truncatedGaussianDensity_proposition_three_regimes`).
  - **Section 3.5 & Appendix 6.4 (`EnvelopeODE.lean`, `Heteroclinic.lean`, `NodeRegime.lean`, `TrappingDomain.lean`, `TrappingMerging.lean`, `SingularComparison.lean`, `InfectionPeak.lean`)**: reduced upper-envelope planar ODE, global asymptotic stability of `E₀`, focus/node predicates (`IsEnvelopeFocus`, `IsEnvelopeNode`) and witnesses, unstable heteroclinic orbit `Γ₀`, uniqueness up to time shift, focus peak `M₀`, perturbed trajectories `Γ_ε` and `M_ε → M₀`, lifting to `IsPreisachSIRSolution`, early-epidemic reachability, trapping domain `Q_ε` invariance, first-hit arc merging, singular phase-plane comparison on `[ε, i₀]`, Proposition 4 (`proposition_four`, `proposition_four_nhds`), repaired monotone-node peak convergence under a linear barrier (`node_monotone_peak_convergence`, `node_monotone_peak_convergence_nhds`), and unconditional realization on `uniformPreisachDensity` (`uniform_node_peak_convergence`).
- **Scope notes**:
  - Numerical trajectory simulations and plot illustrations in Sections 4–5 are empirical examples outside the paper's proved analytical statements; the analytical truncated Gaussian density family, benchmark parameters, and node-regime uniform density case are verified formally.
  - Seven source discrepancies discovered during formalization (including counterexamples and repaired formulations) are documented in [Formalization Notes](#formalization-notes).

## Module Layout

| Module | Paper Section(s) | Key Formalized Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2103_07989.lean`](Papers/arxiv_2103_07989/) | Root export | Re-exports all 15 submodules |
| [`SwitchedModel.lean`](Papers/arxiv_2103_07989/SwitchedModel.lean) | §2.1–§2.3, §3.1 | `baseSIRField`, `normSIRField`, `relayOp`, `switchedR0`, `proposition_one`, `paper_benchmark_params_witness`, `exists_counterexample_r0_lt_one_saddle_typo` |
| [`Preisach/Relay.lean`](Papers/arxiv_2103_07989/Preisach/Relay.lean) | §3.1–§3.2, §4, §6.1 | `preisachTriangle`, `IsPreisachDensity`, `uniformPreisachDensity`, `truncatedGaussianDensity`, `IsCompatibleInit`, `preisachState` |
| [`Preisach/Operators.lean`](Papers/arxiv_2103_07989/Preisach/Operators.lean) | §3.2–§3.3, §6.1 | `measurePreisachOp`, `discretePreisachOp`, `preisachOp`, `preisachOp_lipschitz`, `exists_counterexample_unscaled_preisach_lipschitz` |
| [`Preisach/Solutions.lean`](Papers/arxiv_2103_07989/Preisach/Solutions.lean) | §3.2–§3.3, §6.1 | `PreisachPhasePoint`, `IsPreisachSIRSolution`, `sirSimplex_invariant`, `preisachSIR_gronwall_bound`, `existsUnique_preisachSIRSolution` |
| [`Preisach/Semiflow.lean`](Papers/arxiv_2103_07989/Preisach/Semiflow.lean) | §3.2–§3.3, §6.1 | `preisachSemiflow`, `preisachSemiflow_continuous`, `IsPreisachEquilibrium`, `IsPreisachPeriodicSolution` |
| [`Preisach/Envelopes.lean`](Papers/arxiv_2103_07989/Preisach/Envelopes.lean) | §3.3, §3.5, §6.2 | `upperEnvelopeR0`, `lowerEnvelopeR0`, `thetaEnvelopeR0`, `envelopeR0_strict_bounds_on_Ioo` |
| [`EndemicContinuum.lean`](Papers/arxiv_2103_07989/EndemicContinuum.lean) | §3.3, §6.2, §6.4 | `preisachOp_eq_upperEnvelopeR0_iff`, `isPreisachEquilibrium_infectionFree_unique`, `endemicContinuumEq`, `proposition_two` |
| [`DiracLimit.lean`](Papers/arxiv_2103_07989/DiracLimit.lean) | §3.4, §4, §6.3 | `preisachProbMeasure`, `proposition_three`, `truncatedGaussianDensity_proposition_three_regimes`, `exists_counterexample_diracLimit_case3_le_typo` |
| [`EnvelopeODE.lean`](Papers/arxiv_2103_07989/EnvelopeODE.lean) | §3.5, §6.4 | `envelopeSIRField`, `IsEnvelopeFocus`, `IsEnvelopeNode`, `endemicContinuumEq_zero_isGloballyAsymptoticallyStableIn_openPosQuadrant`, `exists_nullcline_crossing_of_isEnvelopeFocus` |
| [`Heteroclinic.lean`](Papers/arxiv_2103_07989/Heteroclinic.lean) | §3.5, §6.4 | `heteroclinicOrbit`, `heteroclinicPeak`, `perturbedPeak`, `tendsto_perturbedPeak`, `heteroclinicOrbit_isPreisachSIRSolutionOn_to_peak`, `heteroclinicOrbit_postPeak_hysteresis_gap` |
| [`NodeRegime.lean`](Papers/arxiv_2103_07989/NodeRegime.lean) | §3.5, §6.4 | `preisach_reaches_level_before_susceptible_drop`, `exists_counterexample_prop4_zero_initial_infection`, `exists_counterexample_node_peak_overshoot`, `preisach_linear_barrier_upper_bound`, `uniform_node_barrier_bound` |
| [`TrappingDomain.lean`](Papers/arxiv_2103_07989/TrappingDomain.lean) | §6.4 | `trappingDomain`, `envelopePreisachDeterminant`, `trappingDomain_invariant`, `trappingDomain_fst_le_peakI` |
| [`TrappingMerging.lean`](Papers/arxiv_2103_07989/TrappingMerging.lean) | §6.4 | `first_hit_eq_perturbedPeak`, `first_hit_arc_merges`, `first_hit_peakI_eq_perturbedPeak` |
| [`SingularComparison.lean`](Papers/arxiv_2103_07989/SingularComparison.lean) | §6.4 | `sirPhaseSlope_sub_eq`, `exists_counterexample_printed_singular_b`, `preisach_singular_comparison_at_i0`, `preisach_singular_comparison_uniform` |
| [`InfectionPeak.lean`](Papers/arxiv_2103_07989/InfectionPeak.lean) | §3.5, §6.4 | `proposition_four`, `proposition_four_nhds`, `node_monotone_peak_convergence`, `node_monotone_peak_convergence_nhds`, `uniform_node_peak_convergence` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2103_07989
lake exe axioms --module Papers.arxiv_2103_07989
```

## Formalization Notes

This note documents source typos, omitted hypotheses, and missing prefactors encountered in `Paper_copy.tex` (`arXiv:2103.07989v1`, 2021-03-14) during formalization, together with the corresponding counterexample theorems and repaired formulations verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Saddle Condition Typo (`R₀ < 1` vs. `R₀ > 1`)

- **Location**: Section 2.1, `Paper_copy.tex` line 169.
- **Printed statement**: *"if `R_0 < 1`, then the infection free equilibrium is a saddle."*
- **Issue**: This is a typographical reversal of `R_0 > 1`. When `0 ≤ R₀ < 1`, the infection-free equilibrium `E_* = (0, 1)` is locally and globally asymptotically stable in the nonnegative quadrant `{(I, S) | 0 ≤ I ∧ 0 ≤ S}`, and the endemic equilibrium formula `((1 - 1 / R₀) ρ, 1 / R₀)` lies outside the nonnegative quadrant.
- **Formalized counterexample & theorems** (`SwitchedModel.lean`):
  - `exists_counterexample_r0_lt_one_saddle_typo`: witnesses `R₀ = 1 / 2`, `ρ = 1 / 2` where `E_*` is globally asymptotically stable in `closedPosQuadrant` and `endemicEq R₀ ρ ∉ closedPosQuadrant`.
  - `infectionFreeEq_isLocallyAsymptoticallyStable_of_lt_one`, `infectionFreeEq_isGloballyAsymptoticallyStableIn_closedPosQuadrant`, `infectionFreeEq_saddle_of_one_lt`: establish the exact `R₀ < 1` stability and `1 < R₀` saddle behavior.

### 2. Unscaled Lipschitz Constant in Appendix 6.1

- **Location**: Appendix 6.1, Eqs. (26)–(27) (`Paper_copy.tex` lines 830–836).
- **Printed statement**: Defines `K := max_{0 ≤ α₁ < α₂ ≤ 1} q(α)` and writes the Lipschitz constant for the Preisach output without the amplitude factor `R₀^{nat} - R₀^{int}` (nor the factor `2` on the uniform input norm).
- **Issue**: Because `𝓡[r₀; I](t) = R₀^{nat} - (R₀^{nat} - R₀^{int}) ∫_Π q(α) r_α(t) dα`, the exact output Lipschitz bound is `(R₀^{nat} - R₀^{int}) · (sup_Π q) · (‖r₀₁ - r₀₂‖_{L¹(Π)} + 2 ‖I₁ - I₂‖_{C([0, t])})`. Omitting `R₀^{nat} - R₀^{int}` violates the inequality whenever `R₀^{nat} - R₀^{int} > 1`.
- **Formalized counterexample & theorem** (`Preisach/Operators.lean`):
  - `exists_counterexample_unscaled_preisach_lipschitz`: witnesses `R₀^{nat} = 11`, `R₀^{int} = 2`, uniform density `q ≡ 2`, and constant inputs `I₁ = I₂ ≡ 1 / 2` at `t = 0`, giving output difference `9 / 2 > 1 / 2`.
  - `preisachOp_lipschitz`: proves the exact bound with `(R₀^{nat} - R₀^{int}) * preisachSup q` and factor `2`.

### 3. Inequality Reversal in Case 3 of the Dirac Limit

- **Location**: Appendix 6.3, Case 3 of Eqs. (45)–(46) (`Paper_copy.tex` lines 1025 and 1034; contrast line 994).
- **Printed statement**: States `I_{int} ≤ ρ(1 - 1 / R₀^{nat})` and `I_{nat} ≤ ρ(1 - 1 / R₀^{nat})` as the third regime where both endpoint equilibria `I^*_0` and `I^*_1` converge to `I^*_{nat} = ρ(1 - 1 / R₀^{nat})`.
- **Issue**: Line 994 earlier in the same argument has `≥`, which was inadvertently flipped to `≤` in lines 1025 and 1034. By the exact endpoint formulas `I^*_0 → max(I^*_{int}, min(I^*_{nat}, I_{int}))` and `I^*_1 → max(I^*_{int}, min(I^*_{nat}, I_{nat}))`, when `I_{nat} < I_{int} ≤ I^*_{nat} = ρ(1 - 1 / R₀^{nat})`, both limits never equal `I^*_{nat}` simultaneously: if `I_{int} ≤ I^*_{int}` both converge to `I^*_{int}`, while if `I^*_{int} < I_{int} ≤ I^*_{nat}` then `I^*_0 → I_{int}` and `I^*_1 → max(I^*_{int}, I_{nat}) < I^*_{nat}`. Case 3 (`I^*_0 → I^*_{nat}` and `I^*_1 → I^*_{nat}`) requires `ρ(1 - 1 / R₀^{nat}) ≤ I_{nat}`.
- **Formalized counterexample & theorems** (`DiracLimit.lean`):
  - `exists_counterexample_diracLimit_case3_le_typo`: witnesses `R₀^{nat} = 3`, `R₀^{int} = 2`, `ρ = 1 / 2`, `I_{nat} = 1 / 10`, `I_{int} = 1 / 5` with `truncatedGaussianDensity`, where `I_{nat} < I_{int} ≤ ρ(1 - 1 / R₀^{nat}) = 1 / 3` holds, yet neither `I^*_0(σ)` nor `I^*_1(σ)` converges to `1 / 3` as `σ → 0⁺` (both converge to `I^*_{int} = 1 / 4`).
  - `proposition_three`, `proposition_three_nhds_zero`, `truncatedGaussianDensity_proposition_three_regimes`: verify all three regimes with the repaired conditions.

### 4. Missing Strict Positivity `I(0) > 0` in Section 3.5 (Proposition 4)

- **Location**: Section 3.5, Proposition 4 (`Paper_copy.tex` line 653; contrast Appendix 6.4, line 1227).
- **Printed statement**: Formulates Proposition 4 in terms of a neighborhood of `E_* = (0, 1)` in `{I ≥ 0, S ≥ 0, I + S ≤ 1}` without explicitly stating `I(0) > 0` in the main-text statement (though Appendix 6.4 line 1227 imposes `I(0) > 0`).
- **Issue**: Along the invariant boundary `I(0) = 0`, any compatible initial state gives `I(t) = 0` identically for all `t ≥ 0` and `S(t) = 1 - (1 - S(0)) e^{-ρ t}`, so `sup_{t > 0} I(t) = 0 < I^*_0 ≤ I^0_M`.
- **Formalized counterexample & theorem** (`NodeRegime.lean`, `InfectionPeak.lean`):
  - `exists_counterexample_prop4_zero_initial_infection`: proves `I(t) = 0` for all `t ≥ 0` on the `I(0) = 0` boundary.
  - `proposition_four`, `proposition_four_nhds`: formalize Proposition 4 on the punctured domain `{p : ℝ × ℝ | 0 < p.1 ∧ p.1 + p.2 ≤ 1}` (`initialNearInfectionFreeSet ε`).

### 5. Post-Peak Hysteresis Gap on the Heteroclinic Orbit `Γ₀`

- **Location**: Section 3.5 (`Paper_copy.tex` line 670; contrast Appendix 6.4, lines 1187–1194).
- **Printed statement**: Refers to the unstable heteroclinic orbit `Γ₀` of the upper-envelope ODE Eq. (47) as a trajectory of the full Preisach SIR model.
- **Issue**: Because `R₀(t) = R̂⁰(I(t))` relies on `I` being nondecreasing (Eq. (50)), `Γ₀` lifts to an exact solution of the coupled SIR–Preisach system on `(-∞, t^0_M]` (up to the focus peak `t^0_M`) and globally whenever `I` is nondecreasing along `Γ₀`. Once `I` decreases strictly after `t^0_M` in the focus regime, hysteretic memory causes `R₀(t) < R̂⁰(I(t))` strictly, so `Γ₀` no longer satisfies the coupled SIR–Preisach system past `t^0_M`.
- **Formalized theorems** (`Heteroclinic.lean`):
  - `heteroclinicOrbit_postPeak_hysteresis_gap`: proves strict post-peak decrease past `t^0_M` and strict inequality `preisachOp ... < upperEnvelopeR0 ...` for all `t > t^0_M` with `t₀ ≤ t^0_M`.
  - `heteroclinicOrbit_isPreisachSIRSolutionOn_to_peak`, `heteroclinicOrbit_isPreisachSIRSolution_of_monotone`: establish exact lifting up to `t^0_M` and globally under monotonicity of `I`.

### 6. Node-Regime Peak Non-Overshoot Requires Barrier Control

- **Location**: Section 3.5, lines 673–678 of `Paper_copy.tex`.
- **Printed statement**: Remarks that when `E₀` is a stable node of the upper-envelope ODE Eq. (47), trajectories starting near `E_*` approach `E₀` monotonically without exceeding `I^*_0`, yielding `sup_{t > 0} I(t) → I^*_0`.
- **Issue**: The local Jacobian classification `IsEnvelopeNode` (`tr < 0`, `det > 0`, `tr² - 4 det > 0`) at `E₀` does not prevent `Γ₀` or nearby Preisach trajectories from overshooting `I^*_0`. Even with a continuous piecewise-linear positive bounded probability density `q` having `IsEnvelopeNode`, a localized peak in `q` near `I^*_0` can satisfy the local node trace/determinant inequalities at `E₀` while leaving `R̂⁰(I)` close to `R₀^{nat}` on `[0, I^*_0 - δ]`, forcing both `Γ₀` and all nearby trajectories past `2 I^*_0`.
- **Formalized counterexample, repaired theorem & concrete witness** (`NodeRegime.lean`, `InfectionPeak.lean`):
  - `exists_counterexample_node_peak_overshoot`: constructs `nodeOvershootDensity` at `R₀^{nat} = 3`, `R₀^{int} = 2`, `ρ = 1 / 20`, proves `IsPreisachDensity nodeOvershootDensity` and `IsEnvelopeNode`, and proves every nearby Preisach solution, forward envelope ODE solution, and two-sided unstable manifold from `E_*` reaches `I = 3 / 50 = 2 I^*_0 > E₀.1`.
  - `node_monotone_peak_convergence`, `node_monotone_peak_convergence_nhds`: prove the full positive monotone-node conclusion (monotonicity of `Γ₀`, global non-overshoot `I(t) ≤ E₀.1`, and uniform convergence `sup_{t > 0} I(t) → E₀.1`) under the global linear-barrier hypothesis `m > 1 / ρ` (`hbar`).
  - `uniform_node_barrier_bound`, `uniform_node_peak_convergence`: verify this barrier condition unconditionally for `uniformPreisachDensity` at `R₀^{nat} = 5 / 4`, `R₀^{int} = 9 / 8`, `ρ = 9 / 10`.

### 7. Omitted Denominator in Singular Comparison Equations (`b(I)` and `d|ΔS|/dI`)

- **Location**: Appendix 6.4, unlabelled displayed equations for `b(I)` and `d|ΔS|/dI` (`Paper_copy.tex` lines 1277 and 1281).
- **Printed statement**: Prints `b(I) = S_Γ (R_C - R_Γ) (1 - (1 - S_Γ) ρ / I)` and asserts the bound `|b(I)| ≤ |R_C - R_Γ| / I`.
- **Issue**: Subtracting the exact phase-plane slopes `(-R_k S_k + ρ(1 - S_k) / I) / (R_k S_k - 1)` yields the factor `1 / ((R_C S_C - 1)(R_Γ S_Γ - 1))` in `b(I)`. In regimes where `0 < R_k S_k - 1 < 1` and `I ≪ ρ(1 - S_Γ)` (for example, `R₀^{nat} = 2`, `R₀^{int} = 3 / 2`, `ρ = 9 / 10`, `S₁ = S₂ = 7 / 10`, `I = 10⁻⁴`), this small denominator amplifies the `1 / I` term so that the true `|b(I)|` strictly exceeds `|R_C - R_Γ| / I`. Replacing the missing denominator with the uniform lower bound `(R₀^{int} s₀ - 1)² > 0` restores the `O(ε log(i₀ / ε))` phase-plane estimate with `B = (R₀^{nat} - R₀^{int}) (sup_Π q) / (R₀^{int} s₀ - 1)²`.
- **Formalized counterexample & theorems** (`SingularComparison.lean`):
  - `exists_counterexample_printed_singular_b`: witnesses `R₀^{nat} = 2`, `R₀^{int} = 3 / 2`, `ρ = 9 / 10`, `uniformPreisachDensity`, `I = 1 / 10000`, `S₁ = S₂ = 7 / 10` satisfying all constraints Eqs. (59)–(61) with `b_{true} ≠ b_{printed}` and `|b_{true}| > |R₁ - R₂| / I`.
  - `sirPhaseSlope_sub_eq`, `abs_singularCompTermB_le`, `preisach_singular_comparison_at_i0`, `preisach_singular_comparison_uniform`: establish the corrected identity and uniform `O(ε log(i₀ / ε))` singular comparison theorem.
