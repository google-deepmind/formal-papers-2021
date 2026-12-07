# Convex Optimization via Inertial Algorithms with Vanishing Tikhonov Regularization (`arXiv:2104.11987v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of every compiled mathematical definition, lemma, theorem, corollary, remark, and
proximal calculus identity in Hedy Attouch and Szilárd Csaba László, *Convex optimization via
inertial algorithms with vanishing Tikhonov regularization: fast convergence to the minimum norm
solution* (`arXiv:2104.11987v1`), in the `Papers.arxiv_2104_11987` namespace.

## Source & Attribution

- **Title**: *Convex optimization via inertial algorithms with vanishing Tikhonov regularization: fast convergence to the minimum norm solution*
- **Authors**: Hedy Attouch and Szilárd Csaba László
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the Creative Commons CC0 1.0 Universal Public Domain Dedication (`2021`).
- **Source**: https://arxiv.org/abs/2104.11987 (`arXiv:2104.11987v1`, `main.tex`, submitted April 24, 2021)
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication — https://creativecommons.org/publicdomain/zero/1.0/ (legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided "as-is" without warranties of any kind (see Section 4(b) of the CC0 1.0 Universal legal code, https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2104_11987/` (together with `README.md`) are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2104.11987v1`. No endorsement by or affiliation with the original authors is implied.

## Scope & Foundations

- **Carrier generality**: Every theorem is formulated and proved on an arbitrary complete real Hilbert space `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) without any finite-dimensionality restriction (`[FiniteDimensional ℝ H]`), reusing canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PaperLib.Analysis.Variational.TikhonovViscosity` for Tikhonov objectives, viscosity curves, and minimum-norm minimizers; `PaperLib.Analysis.Variational.MoreauDecomposition` for Hilbert proximal operators and Moreau envelopes; `TauCeti` weak-topology compactness, radial ball retractions, subdifferentials, and Moreau–Yosida resolvents).
- **Namespace isolation**: All paper declarations live strictly inside `namespace Papers.arxiv_2104_11987`.
- **Compiled TeX scope**: Covers Sections 1–5 of `main.tex` in full (Section 6 in the `.tex` source is enclosed in an inactive `\if ... \fi` block and excluded from compilation). All abstract hypothesis bundles are jointly verified on concrete non-strongly-convex smooth and non-smooth objectives on the infinite-dimensional Hilbert space `ℓ²(ℕ; ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`).

## Mathematical Overview & Module Mapping

| Module | Lines | Mathematical Scope |
| :--- | ---: | :--- |
| [`Foundations.lean`](Papers/arxiv_2104_11987/Foundations.lean) | 1,046 | Global minimizer set `argminSet`, canonical minimum-norm minimizer `minNormMinimizer` (`VariationalAnalysis.minNormMinimizer`, `x* = proj_S(0)`), Hilbert weak-to-strong convergence criteria (`tendsto_minNormMinimizer_of_tendsto_val_of_norm_le_seq`, `tendsto_minNormMinimizer_of_tendsto_val_of_norm_le`), canonical Tikhonov objective `tikhonovObj` (`VariationalAnalysis.tikhonovObjective`) and curve `tikhonovMinimizer` (`VariationalAnalysis.viscosityPoint`, `‖x_ε‖ ≤ ‖x*‖` and `x_ε → x*` as `ε → 0⁺`), classical ODE predicates `IsHeavyBallSol` and `IsTrigsSol`, Polyak heavy-ball `O(e^{-√μ t})` exponential convergence (Theorem 1, `strong_conv_heavyBall_exp_rate`, `strong_conv_heavyBall_exp_rate_exists`, `strong_conv_heavyBall_exp_rate_ciInf`), Gronwall integrating-factor inequalities, and continuous-time sphere-crossing oscillation lemmas. |
| [`CauchyProblem.lean`](Papers/arxiv_2104_11987/CauchyProblem.lean) | 998 | First-order Hamiltonian Cauchy formulation `IsTrigsCauchySol`, mechanical energy `trigsEnergy`, dissipation identity `hasDerivWithinAt_trigsEnergy`, uniform velocity bounds, local/global Grönwall uniqueness, and global existence and uniqueness on `[t₀, +∞)` (Theorem 4, `trigs_cauchy_well_posed`) via `TauCeti.radialRetraction` ball truncation, Picard–Lindelöf local existence, and energy-bootstrap trapping. |
| [`GeneralRates.lean`](Papers/arxiv_2104_11987/GeneralRates.lean) | 1,455 | Controlled decay condition `(CD)_K` (Definition 1, `IsAdmissibleCDParam`, `HasControlledDecay`), integrating factor `trigsFactor` (`𝔐(t)`), Remark 1 lower bound `trigs_controlled_decay_lower_bound`, general Lyapunov energy and value convergence rate (Theorem 5, `trigs_general_value_rate`), divergence `𝔐(t) → +∞` and asymptotic minimization under `ε^{3/2} ∈ L¹(t₀, +∞)` (Corollary 1, `trigs_general_factor_tendsto_atTop`, `trigs_general_value_tendsto_min`), `O(1 / t^2)` rate for `ε(t) = c / t^2` with `α > 3` (Theorem 6, `trigs_inv_sq_value_rate`), and `O(1 / t^r)` / `O(1 / t^{3r/2 - 1})` rates for `ε(t) = 1 / t^r` (Theorem 7, `trigs_inv_rpow_value_rate_sharp`, `trigs_inv_rpow_value_rate`). |
| [`CriticalCase.lean`](Papers/arxiv_2104_11987/CriticalCase.lean) | 995 | Critical-case dynamic `IsCriticalTrigsSol` (`ε(t) = c / t^2`, damping `α / t`), `O(log t / t^2)` value rate at `α = 3`, `O(1 / t^2)` value rate, trajectory boundedness, and `O(1 / t)` velocity decay for `α > 3` (Theorem 8, `critical_trigs_convergence_rate`), and critical-case strong convergence (`IsCoboundedUnder`, `liminf_{t → +∞} ‖x(t) - x*‖ = 0`, explicit convergent time sequence, and norm convergence to `x*` in interior/exterior ball regimes, Theorem 9, `critical_trigs_strong_convergence`). |
| [`GeneralStrong.lean`](Papers/arxiv_2104_11987/GeneralStrong.lean) | 611 | Shifted Lyapunov energy `trigsShiftedEnergy`, general `(CD)_K` strong convergence to the minimum-norm minimizer `x*` (Theorem 10, `trigs_general_strong_convergence`), and specialization to subcritical power-law schedules `ε(t) = 1 / t^r` for `2 / 3 < r < 2` (Theorem 11, `trigs_inv_rpow_strong_convergence`). |
| [`DiscreteProximal.lean`](Papers/arxiv_2104_11987/DiscreteProximal.lean) | 1,253 | Implicit temporal discretization `(IPATRE)` (`IsIpatreSeq`), equivalence with `TauCeti.moreauYosidaResolvent` (`isIpatreSeq_iff_mem_moreauYosidaResolvent`), global existence and uniqueness (`existsUnique_isIpatreSeq`), discrete Lyapunov energy `ipatreEnergy`, fast `o(k^{-2s})` value, `o(k^{-s})` step/gradient, and weighted-series convergence for `α > 3` and `s ∈ [1/2, 1)` (Theorem 12, `ipatre_convergence_rates`), and Remark 4 extension `o(k^{-2s})` for all `s ∈ (0, 1)` (`ipatre_value_rate_Ioo`). |
| [`DiscreteStrong.lean`](Papers/arxiv_2104_11987/DiscreteStrong.lean) | 566 | Discrete shifted Tikhonov Lyapunov analysis at `r = 1` and strong convergence of `(IPATRE)` iterates to the minimum-norm minimizer `x*` (`IsCoboundedUnder`, `liminf_{k → ∞} ‖x_k - x*‖ = 0`, unconditional strictly monotone convergent subsequence, and `x_k → x*` strongly in interior/exterior ball regimes, Theorem 13, `ipatre_strong_convergence`). |
| [`NonsmoothProximal.lean`](Papers/arxiv_2104_11987/NonsmoothProximal.lean) | 800 | Hilbert-space proximal mapping `hilbertProx` (`TauCeti.proximalMap`) and Moreau envelope `moreauEnv` (`TauCeti.moreauEnvelope`) delegated to `PaperLib.Analysis.Variational.MoreauDecomposition` for proper convex lower semicontinuous `φ : H → EReal`; proximal calculus identities (1)–(3) (`moreauEnv_eq_prox_add`, `hasGradientAt_moreauEnv`, `hilbertProx_moreauEnv`), `λ⁻¹`-Lipschitz gradient, preservation of infimum and minimizers, relaxed inertial proximal algorithm `(IPATRE-NS)` (`IsIpatreNsSeq`), well-posedness (`existsUnique_isIpatreNsSeq`), equivalence with `(IPATRE)` on `moreauEnv φ λ` (`isIpatreNsSeq_iff_ipatre_moreauEnv`), and Hilbert-norm shrinkage/Huber benchmarks. |
| [`ModelResults.lean`](Papers/arxiv_2104_11987/ModelResults.lean) | 899 | Cauchy-to-trajectory bridges (`IsTrigsCauchySol.isTrigsSol`, `critical_trigs_cauchy_well_posed`, `inv_rpow_trigs_cauchy_well_posed`, `heavyBall_cauchy_well_posed`), Section 1.2 model theorems (Theorems 2–3, `critical_trigs_model`, `inv_rpow_trigs_model`), desired-state Tikhonov shift `‖x - x_d‖^2` (`closestMinimizer`, `critical_trigs_desired_state_model`, `inv_rpow_trigs_desired_state_model`), and Section 5.3 `(IPATRE-NS)` convergence theorem (Theorem 14, `ipatre_ns_convergence_of_isMinOn`, `ipatre_ns_convergence`, `ipatre_ns_value_rate_Ioo`). |
| [`Witnesses.lean`](Papers/arxiv_2104_11987/Witnesses.lean) | 700 | Infinite-dimensional `ℓ²(ℕ; ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`) non-strongly-convex joint witnesses verifying all continuous and discrete hypothesis bundles simultaneously (`not_finiteDimensional_lp_nat`, `lp_smooth_model_joint_witness`, `lp_nonsmooth_ipatre_ns_joint_witness`, `lp_heavyBall_and_desired_state_witness`, `lp_critical_alpha_three_and_general_cd_witness`). |
| **Total** | **9,323** | |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`, `arXiv:2104.11987v1`) | Module | Primary Lean Declarations (`Papers.arxiv_2104_11987.*`) |
| :--- | :--- | :--- |
| Sec. 1, Standing Problem (1) & `x* = proj_S(0)` (L188–192, L347–358) | `Foundations.lean` | `argminSet`, `isClosed_argminSet`, `convex_argminSet`, `existsUnique_minNormMinimizer`, `minNormMinimizer` |
| Sec. 1, Theorem 1 & Eq. (2) (L197–209) | `Foundations.lean`, `ModelResults.lean` | `IsHeavyBallSol`, `existsUnique_isMinOn_of_strongConvexOn_hilbert`, `strong_conv_heavyBall_exp_rate`, `strong_conv_heavyBall_exp_rate_exists`, `strong_conv_heavyBall_exp_rate_ciInf`, `heavyBall_cauchy_well_posed` |
| Sec. 1.2.1, Theorem 2 & Eq. (7) (L280–299) | `ModelResults.lean` | `critical_trigs_model` |
| Sec. 1.2.2, Theorem 3 & interior/exterior remark (L305–316) | `ModelResults.lean` | `inv_rpow_trigs_model` |
| Sec. 1.2.2, Desired-state Tikhonov extension `‖x - x_d‖^2` (L322–324) | `ModelResults.lean` | `closestMinimizer`, `existsUnique_closestMinimizer`, `critical_trigs_desired_state_model`, `inv_rpow_trigs_desired_state_model` |
| Sec. 2.1, Theorem 4 & Cauchy problem (L363–397) | `CauchyProblem.lean`, `ModelResults.lean` | `IsTrigsCauchySol`, `trigsEnergy`, `hasDerivWithinAt_trigsEnergy`, `trigs_energy_antitoneOn_Ici`, `trigs_cauchy_uniqueOn`, `trigs_cauchy_exists`, `trigs_cauchy_well_posed`, `critical_trigs_cauchy_well_posed`, `inv_rpow_trigs_cauchy_well_posed` |
| Sec. 2.2, Definition 1 `(CD)_K` (L406–409) | `GeneralRates.lean` | `IsAdmissibleCDParam`, `exists_isAdmissibleCDParam`, `HasControlledDecay` |
| Sec. 2.2, Theorem 5 (L413–584) | `GeneralRates.lean` | `trigsMu`, `trigsFactor`, `trigsLyapunov`, `trigs_lyapunov_deriv_le`, `trigs_general_energy_rate`, `trigs_general_value_rate` |
| Sec. 2.2, Remark 1 (L586–597) | `GeneralRates.lean` | `trigs_controlled_decay_lower_bound` |
| Sec. 2.2, Corollary 1 (L601–629) | `GeneralRates.lean` | `trigsFactor_eq`, `trigs_general_factor_tendsto_atTop`, `trigs_general_value_tendsto_min` |
| Sec. 2.3.1, Theorem 6 (L664–674) | `GeneralRates.lean` | `trigs_inv_sq_value_rate` |
| Sec. 2.3.2, Theorem 7 (L715–725) | `GeneralRates.lean` | `hasControlledDecay_inv_rpow`, `trigs_inv_rpow_value_rate_sharp`, `trigs_inv_rpow_value_rate` |
| Sec. 3.1, Theorem 8 (L757–893) | `CriticalCase.lean` | `IsCriticalTrigsSol`, `isCriticalTrigsSol_iff_isTrigsSol`, `critical_trigs_rate_alpha_eq_three`, `critical_trigs_rate_alpha_gt_three`, `critical_trigs_derivWithin_rate_alpha_gt_three`, `critical_trigs_convergence_rate` |
| Sec. 3.2, Theorem 9 (L897–1048) | `Foundations.lean`, `CriticalCase.lean` | `norm_tikhonovMinimizer_le`, `tendsto_tikhonovMinimizer_nhdsWithin_zero`, `tikhonovObj_sub_ge_excess`, `critical_trigs_strong_convergence` |
| Sec. 4, Theorem 10 (L1058–1157) | `GeneralStrong.lean` | `trigsShiftedEnergy`, `trigs_shifted_energy_deriv_le`, `tendsto_zero_of_hasControlledDecay_of_integrableOn`, `trigs_general_tendsto_of_eventually_ge_norm`, `trigs_general_tendsto_of_eventually_le_norm`, `trigs_general_strong_convergence` |
| Sec. 4.1, Theorem 11 (L1169–1180) | `GeneralStrong.lean` | `isTrigsSol_inv_rpow_iff`, `integrableOn_inv_rpow_three_halves`, `tendsto_inv_sqrt_mul_exp_integral_inv_rpow`, `trigs_inv_rpow_strong_convergence` |
| Sec. 5.1, `(IPATRE)`, Theorem 12 & Remark 4 (`s ∈ (0, 1)`) (L1198–1476) | `DiscreteProximal.lean` | `IsIpatreSeq`, `isIpatreSeq_iff_mem_moreauYosidaResolvent`, `existsUnique_isIpatreSeq`, `ipatreEnergy`, `ipatre_convergence_rates`, `ipatre_value_rate_Ioo` |
| Sec. 5.2, Theorem 13 (L1480–1576) | `DiscreteStrong.lean` | `ipatre_strong_convergence` |
| Sec. 5.3, Moreau envelope & proximal calculus (1)–(3) (L1579–1619) | `NonsmoothProximal.lean` | `hilbertProx`, `moreauEnv`, `moreauEnv_eq_prox_add`, `hasGradientAt_moreauEnv`, `lipschitzWith_grad_moreauEnv`, `convexOn_moreauEnv`, `argminSet_moreauEnv`, `iInf_moreauEnv_eq`, `hilbertProx_moreauEnv`, `IsIpatreNsSeq`, `existsUnique_isIpatreNsSeq`, `isIpatreNsSeq_iff_ipatre_moreauEnv` |
| Sec. 5.3, Theorem 14 (`(IPATRE-NS)` convergence) (L1621–1641) | `ModelResults.lean` | `minNormMinimizerEReal`, `isMinOn_minNormMinimizerEReal`, `ipatre_ns_convergence_of_isMinOn`, `ipatre_ns_convergence`, `ipatre_ns_value_rate_Ioo` |

## Formalization Notes

None.
