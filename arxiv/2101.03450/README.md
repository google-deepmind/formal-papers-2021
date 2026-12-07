# Asymptotic Interplay of States and Adapted Coupling Gains in the Lohe Hermitian Sphere Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Junhyeok Byeon, Seung-Yeal Ha, and Hansol Park, *"Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere model"*, `arXiv:2101.03450v1` (`main.tex`).

All items below concern formal statement hypotheses or equation cross-references in the compiled source `main.tex` of `arXiv:2101.03450v1`. Each discrepancy is accompanied by a machine-checked counterexample on the canonical carrier `EuclideanSpace ℂ (Fin (d + 1))` satisfying all standing assumptions of the paper (`Ωᴴ = -Ω`, positive damping and adaptation parameters, unit-norm initial states, and positive initial coupling gains) in `Papers/arxiv_2101_03450/Counterexamples.lean`, together with the corresponding amended statement under standard Lean axioms.

---

### 1. Lemma 2.1(2) (``, `main.tex` lines 248–274): Symmetry of the Coupling Laws on the Hermitian Unit Sphere

- **Source statement**: Lemma 2.1 assumes nonnegativity of the coupling laws $\Gamma_0(z, \tilde z) \ge 0$ and $\Gamma_1(z, \tilde z) \ge 0$ on $\mathbb{HS}^d$, and part (2) asserts that initial coupling-gain symmetry $\kappa_{ij}^0 = \kappa_{ji}^0$, $\lambda_{ij}^0 = \lambda_{ji}^0$ implies $\kappa_{ij}(t) = \kappa_{ji}(t)$ and $\lambda_{ij}(t) = \lambda_{ji}(t)$ for all $t > 0$.
- **Note**: The proof of part (2) (`main.tex` line 284) explicitly invokes symmetry of $\Gamma_0$ and $\Gamma_1$ under argument exchange $i \leftrightarrow j$, which is not listed among the hypotheses of Lemma 2.1 (though satisfied by both prototype laws in `(1.7)`). Without $\Gamma_k(u, v) = \Gamma_k(v, u)$ on $\mathbb{HS}^d$, an asymmetric nonnegative coupling law such as $\Gamma_0(u, v) = \Gamma_1(u, v) = \|u - e_1\|^2$ on stationary antipodal unit states $z_1(t) \equiv e_1$, $z_2(t) \equiv -e_1$ drives symmetric positive initial gains $\kappa_{ij}^0 = \lambda_{ij}^0 = 1$ to distinct values $\kappa_{12}(t) \neq \kappa_{21}(t)$ and $\lambda_{12}(t) \neq \lambda_{21}(t)$ for every $t > 0$.
- **Counterexample**: `Papers.arxiv_2101_03450.counterexample_lemma2_1_symm_without_law_symm` (`Papers/arxiv_2101_03450/Counterexamples.lean`).
- **Formalized statement**: `Papers.arxiv_2101_03450.lhs_symmetry_of_init_symm` (`Papers/arxiv_2101_03450/BasicProperties.lean`), adding the sphere-restricted symmetry hypotheses `∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → Γ₀ u v = Γ₀ v u` and `∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → Γ₁ u v = Γ₁ v u` (verified unconditionally for `antiHebbianLaw` and `hebbianLaw` in `Defs.lean`).

---

### 2. Lemma 2.3 (``, `main.tex` lines 333–355): Unitary Flow Invariance of the Coupling Laws in Solution Splitting

- **Source statement**: Lemma 2.3 states that any solution $(Z, K, \Lambda)$ of `(1.2)` (`\eqref{A-1}`) with common skew-Hermitian generator $\Omega$ decomposes as $z_j(t) = e^{\Omega t} w_j(t)$, where $(W, K, \Lambda)$ solves the zero-frequency nonlinear flow `(2.5)` (`\eqref{B-1-1}`).
- **Note**: The proof (`main.tex` lines 339–355) checks the state evolution equation for $w_j = e^{-\Omega t} z_j$ using unitarity $(e^{\Omega t})^\dagger = (e^{\Omega t})^{-1}$, which preserves Hermitian inner products $\langle z_j, z_k \rangle = \langle w_j, w_k \rangle$. However, the adaptive gain equations in `(1.2)` evaluate $\Gamma_0(z_j, z_k)$ and $\Gamma_1(z_j, z_k)$, whereas `(2.5)` evaluates $\Gamma_0(w_j, w_k)$ and $\Gamma_1(w_j, w_k)$. Identifying the two requires unitary invariance $\Gamma_m(e^{\Omega t} u, e^{\Omega t} v) = \Gamma_m(u, v)$ on $\mathbb{HS}^d$ for $m \in \{0, 1\}$. For a non-unitarily-invariant nonnegative symmetric law such as $\Gamma_0(u, v) = (\mathrm{Re}\, u_1)^2 + (\mathrm{Re}\, v_1)^2$ under nontrivial skew-Hermitian rotation $\Omega$, neither pullback nor pushforward preserves the coupled ODE system, and no solution $(W', K', \Lambda')$ of `(2.5)` with the same initial data satisfies $z_j(t) = e^{\Omega t} w'_j(t)$ for all $t > 0$ (even if $K'$ and $\Lambda'$ are allowed to differ from $K$ and $\Lambda$).
- **Counterexample**: `Papers.arxiv_2101_03450.counterexample_lemma2_3_splitting_without_unitary_inv` (`Papers/arxiv_2101_03450/Counterexamples.lean`).
- **Formalized statement**: `Papers.arxiv_2101_03450.lhs_solution_splitting` and `Papers.arxiv_2101_03450.isLHSSol_of_isNonlinearFlowSol` (`Papers/arxiv_2101_03450/BasicProperties.lean`), adding sphere-restricted invariance of $\Gamma_0$ and $\Gamma_1$ under `NormedSpace.exp (t • Ω)` (verified for `antiHebbianLaw` and `hebbianLaw` in `antiHebbianLaw_exp_skewHermitian` and `hebbianLaw_exp_skewHermitian`).

---

### 3. Proposition 5.1 (``, `main.tex` lines 1961–1985): Equation Cross-Reference `\eqref{E-2}` vs. `\eqref{NE-5}`

- **Source statement**: Subsection 5.2 (*Hebbian coupling law*, `main.tex` line 1950) introduces the perturbed Hebbian system `(5.22)` (`\eqref{NE-5}`, `main.tex` lines 1952–1958). Immediately below, Proposition 5.1 (`main.tex` line 1973) writes *"let $(Z, K, \tilde{\Lambda})$ be a solution to `\eqref{E-2}`"*, where `\eqref{E-2}` resolves to the anti-Hebbian system `(5.2)` from Subsection 5.1.
- **Note**: Both the proof of Proposition 5.1 (`main.tex` line 2048, which writes $\dot{\kappa}_{ij} = -\gamma \kappa_{ij} + \mu - \mu \mathcal{D}_{ij}$) and the proof of Theorem 3.4 (`main.tex` line 2119) apply Proposition 5.1 to the Hebbian system `(5.22)` (`\eqref{NE-5}`). For the literal anti-Hebbian system `(5.2)` (`\eqref{E-2}`), all hypotheses of Proposition 5.1—including the parameter bounds `(5.23)`, initial bounds `(5.24)`, and the uniform a priori upper bound `(5.25)`—can be satisfied simultaneously by a non-aggregated global classical trajectory for which exponential decay $\mathcal{D}(Z(t)) \le D_2 e^{-D_3 t}$ fails: integrable decay of $\mathcal{D}(Z(t))$ under the anti-Hebbian gain law forces $\kappa_{12} \in L^1([0, \infty))$, which in turn bounds $\mathcal{D}(Z(t))$ strictly away from zero for all $t \ge 0$.
- **Counterexample**: `Papers.arxiv_2101_03450.counterexample_prop5_1_antiHebbian_no_exp_decay` (`Papers/arxiv_2101_03450/Counterexamples.lean`).
- **Formalized statement**: `Papers.arxiv_2101_03450.asympSL_hebbian_stateDiamSqHalf_le_exp` / `asympSL_hebbian_diameter_exp_decay_of_bdd` (`Papers/arxiv_2101_03450/AsympSLHebbian.lean`), stated for solutions of the Hebbian system `(5.22)` (`IsAsympSLSol γ μ hebbianLaw (fun _ _ ↦ 0) z κ lamTilde`).

## Source & Attribution

- **Title**: *Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere model*
- **Author(s)**: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park
- **Copyright**: Copyright © 2021 Junhyeok Byeon, Seung-Yeal Ha, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03450 (`arXiv:2101.03450v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This Lean 4 formalization covers the definitions, model reductions, ODE comparison lemmas, Lyapunov estimates, global well-posedness, and emergent-aggregation theorems in `main.tex` (`arXiv:2101.03450v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.

Three statement discrepancies identified in `arXiv:2101.03450v1`—the omitted coupling-law symmetry hypothesis in Lemma 2.1(2), the omitted unitary-flow invariance hypothesis in Lemma 2.3, and the cross-reference `\eqref{E-2}` instead of `\eqref{NE-5}` in Proposition 5.1—are amended in `BasicProperties.lean` and `AsympSLHebbian.lean` and documented with genuine-carrier counterexamples on `EuclideanSpace ℂ (Fin 2)` in `## Formalization Notes` and [`Counterexamples.lean`](Papers/arxiv_2101_03450/Counterexamples.lean). In addition, `StuartLandauRealification.lean` proves skew-symmetry of the block-realified frequency matrix directly from `Ωᴴ = -Ω` (noting that `main.tex:625` writes `Re(Ω)` symmetric whereas skew-Hermiticity yields `Re(Ω)ᵀ = -Re(Ω)` and `Im(Ω)ᵀ = Im(Ω)`).

---

## Canonical Carriers & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2101_03450` on standard `Mathlib` and `TauCeti` carriers:

- **Complex and real state spaces**: `EuclideanSpace ℂ (Fin (d + 1))` (hermitian unit sphere `‖z‖ = 1`), `EuclideanSpace ℝ (Fin (d + 1))`, `EuclideanSpace ℝ (Fin 2)` (`d = 1` Kuramoto reduction), `EuclideanSpace ℂ (Fin 1)` (`d = 0` Kuramoto reductions), and `EuclideanSpace ℝ (Fin (d + 1) ⊕ Fin (d + 1))` (Section 2.3 realification).
- **Frequency matrix and agent index**: `Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ` with skew-Hermiticity `Ωᴴ = -Ω` acting via `Matrix.toLpLin 2 2 Ω`, indexed over `Fin N` with `[NeZero N]`.
- **Upstream ODE and matrix infrastructure**: `TauCeti.Analysis.ODE.ScalarComparison` (`TauCeti.le_mul_exp_integral_of_deriv_le_mul`, `TauCeti.eq_zero_on_interval_of_deriv_le_mul`), `TauCeti.Analysis.ODE.GlobalSolution` (`ODE.globalSolution`, `ODE.hasDerivAt_globalSolution`), and `TauCeti.Analysis.Matrix.Normed`.

---

## Module Map

- Umbrella: [`Papers/arxiv_2101_03450.lean`](Papers/arxiv_2101_03450/) (`Papers.arxiv_2101_03450`)
- [`Defs.lean`](Papers/arxiv_2101_03450/Defs.lean): RHS maps (`lhsStateRHS`, `slStateRHS`, `asympSLStateRHS`, `nonlinearFlowStateRHS`), coupling laws (`antiHebbianLaw`, `hebbianLaw`), classical solution predicates (`IsLHSSol`, `IsSLSol`, `IsAsympSLSol`, `IsNonlinearFlowSol`), functionals (`hPair`, `rePair`, `imPair`, `lyapunovL`, `pairDistSqHalf`, `stateDiamSqHalf`), `CompleteAggregation` (`D1.1`), and algebraic identities.
- [`ODETools.lean`](Papers/arxiv_2101_03450/ODETools.lean): comparison bounds (`linear_ode_eq_exp`, `linear_ode_lower_exp`, `linear_ode_const_upper`, `linear_ode_const_lower`, `ode_le_mul_exp_neg_integral`), Barbalat's lemma (`barbalat_lemma`, `L4.4`), damped ODE convergence (`damped_ode_bound`, `damped_ode_tendsto_zero`, `L4.5`), and `finset_sup_riccati_le_exp`.
- [`BasicProperties.lean`](Papers/arxiv_2101_03450/BasicProperties.lean): Lemma 2.1 (`lhs_positivity_of_init_pos`, repaired `lhs_symmetry_of_init_symm`), Lemma 2.2 (`lhs_norm_sq_const`, `lhs_norm_eq_one`), unitary invariance (`antiHebbianLaw_exp_skewHermitian`, `hebbianLaw_exp_skewHermitian`), amended Lemma 2.3 (`lhs_solution_splitting`, `isLHSSol_of_isNonlinearFlowSol`), and derivative API for `rePair` and `pairDistSqHalf`.
- [`Existence.lean`](Papers/arxiv_2101_03450/Existence.lean): global classical existence for `IsAsympSLSol` and `IsSLSol` under bounded coupling laws (`exists_isAsympSLSol_of_bdd_law`, `exists_isSLSol_of_bdd_law`) and instantiations for `antiHebbianLaw` and `hebbianLaw`.
- [`SubsystemsAndRealLS.lean`](Papers/arxiv_2101_03450/SubsystemsAndRealLS.lean): Subsystems A and B (`IsSubsystemASol`, `IsSubsystemBSol`), Lemma 2.4 (`subsystemA_real_propagated`), and reduction to the real Lohe sphere model (`IsRealLoheSphereSol`, `isRealLoheSphereSol_of_isSubsystemASol`).
- [`KuramotoReductions.lean`](Papers/arxiv_2101_03450/KuramotoReductions.lean): Kuramoto-AC model (`IsKuramotoACSol`, `kuramotoCouplingFromDist`) and the three bidirectional reductions in Section 2.2 (`isRealLoheSphereSol_kuramoto_iff`, `isSubsystemASol_kuramoto_iff`, `isSubsystemBSol_kuramoto_iff`).
- [`StuartLandauRealification.lean`](Papers/arxiv_2101_03450/StuartLandauRealification.lean): Section 2.3 generalized Stuart–Landau polar decomposition (`IsStuartLandauSol`, `stuartLandau_polar_radius_hasDerivAt`, `stuartLandau_polar_phase_hasDerivAt`, `stuartLandau_unit_phase_rhs_eq_lhsStateRHS`) and `ℂ^{d+1} → ℝ^{2(d+1)}` realification (`realifyVec`, `realifyMatrix`, `realifyMatrix_transpose_of_skewHermitian`, `hasDerivAt_realifyVec_of_lhsStateRHS_sl`).
- [`SLAntiHebbian.lean`](Papers/arxiv_2101_03450/SLAntiHebbian.lean): Lemma 4.1 (`lhs_sl_gain_pair_propagated`, `isSLSol_of_isLHSSol_sl_pair`), Lemma 4.2 (`hasDerivAt_lyapunovL_sl_antiHebbian`), Lemma 4.3 (`sl_antiHebbian_rePair_pos_and_lyapunovL_antitone`, `sl_antiHebbian_lyapunovL_le_init`), Theorem 3.1 (`sl_antiHebbian_complete_aggregation`), and non-degenerate witness (`exists_sl_antiHebbian_witness`).
- [`SLHebbian.lean`](Papers/arxiv_2101_03450/SLHebbian.lean): Proposition 4.1 (`sl_hebbian_stateDiamSqHalf_le_exp`, `sl_hebbian_diameter_exp_decay_of_bdd`), Theorem 3.2 (`sl_hebbian_diameter_exp_decay`), and non-degenerate witness (`exists_sl_hebbian_witness`).
- [`AsympSLAntiHebbian.lean`](Papers/arxiv_2101_03450/AsympSLAntiHebbian.lean): Lemma 5.1 (`asympSL_kappa_mul_ge_lamTilde`, `abs_lamTilde_le_mul_kappa`), Lemma 5.2 (`hasDerivAt_lyapunovL_asympSL_antiHebbian`), Lemma 5.3 (`asympSL_antiHebbian_lamTilde_uniform`, `asympSL_antiHebbian_lyapunovL_deriv_le`), Lemma 5.4 (`asympSL_antiHebbian_lyapunovL_antitone`), Lemma 5.5 (`asympSL_antiHebbian_rePair_gt_two_max`), Theorem 3.3 (`asympSL_antiHebbian_complete_aggregation`), and non-degenerate witness (`exists_asympSL_antiHebbian_witness`).
- [`AsympSLHebbian.lean`](Papers/arxiv_2101_03450/AsympSLHebbian.lean): amended Proposition 5.1 (`asympSL_hebbian_stateDiamSqHalf_le_exp`, `asympSL_hebbian_diameter_exp_decay_of_bdd`), Theorem 3.4 (`asympSL_hebbian_diameter_exp_decay`), and non-degenerate witness (`exists_asympSL_hebbian_witness`).
- [`Counterexamples.lean`](Papers/arxiv_2101_03450/Counterexamples.lean): explicit counterexamples on `EuclideanSpace ℂ (Fin 2)` for the unmodified statements of Lemma 2.1(2), Lemma 2.3, and Proposition 5.1.

---

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2101_03450.*`) | Notes |
|:--- |:--- |:--- |
| Definition 1.1 (`D1.1`) | `CompleteAggregation` (`Defs.lean`) | Asymptotic pairwise diameter decay |
| Lemma 2.1(1)–(2) (`L2.1`) | `lhs_positivity_of_init_pos`, `lhs_symmetry_of_init_symm`, `counterexample_lemma2_1_symm_without_law_symm` | Part (2) adds unit-sphere symmetry of `Γ₀, Γ₁`; see `## Formalization Notes` |
| Lemma 2.2 (`L2.2`) | `lhs_norm_sq_const`, `lhs_norm_eq_one` | Unit-modulus conservation |
| Lemma 2.3 (`L2.3`) | `lhs_solution_splitting`, `isLHSSol_of_isNonlinearFlowSol`, `counterexample_lemma2_3_splitting_without_unitary_inv` | Adds `exp (t • Ω)`-invariance of `Γ₀, Γ₁`; proved for prototype laws; see `## Formalization Notes` |
| Section 2.1–2.2 Subsystems A/B (`B-2`, `B-3`, `B-3-0`) | `IsSubsystemASol`, `IsSubsystemBSol`, `isSubsystemASol_of_isLHSSol`, `isSubsystemBSol_of_isLHSSol`, `isSubsystemBSol_hasDerivAt_freeFlow_of_im_eq_zero` | Real states reduce Subsystem B to linear free flow |
| Lemma 2.4 (`L2.4`) | `subsystemA_real_propagated` | Drops unnecessary `κ` symmetry |
| Section 2.2 Real LS & Kuramoto (`B-4`, `B-6`–`B-8`) | `isRealLoheSphereSol_of_isSubsystemASol`, `isRealLoheSphereSol_kuramoto_iff`, `isSubsystemASol_kuramoto_iff`, `isSubsystemBSol_kuramoto_iff` | Bidirectional reductions |
| Section 2.3 SL & Realification (`B-9`–`B-16`) | `stuartLandau_polar_radius_hasDerivAt`, `stuartLandau_polar_phase_hasDerivAt`, `stuartLandau_unit_phase_rhs_eq_lhsStateRHS`, `realifyMatrix_transpose_of_skewHermitian`, `hasDerivAt_realifyVec_of_lhsStateRHS_sl` | Polar decomposition and `ℂ^{d+1} → ℝ^{2(d+1)}` embedding |
| Lemma 4.1 (`L4.1`) | `lhs_sl_gain_pair_propagated`, `isSLSol_of_isLHSSol_sl_pair` | Stuart–Landau gain-pair propagation |
| Lemma 4.2 (`L4.2`) | `hasDerivAt_lyapunovL_sl_antiHebbian` | Exact dissipation identity |
| Lemma 4.3 (`L4.3`) | `sl_antiHebbian_rePair_pos_and_lyapunovL_antitone`, `sl_antiHebbian_lyapunovL_le_init` | Positivity and Lyapunov monotonicity |
| Lemma 4.4 (`L4.4`) | `barbalat_lemma` | Barbalat's lemma on `[0, ∞)` |
| Lemma 4.5 (`L4.5`) | `damped_ode_bound`, `damped_ode_tendsto_zero` | HKLN damped ODE convergence |
| Theorem 3.1 (`T3.1`) | `sl_antiHebbian_complete_aggregation`, `exists_sl_antiHebbian_witness` | SL anti-Hebbian aggregation + witness |
| Proposition 4.1 (`P4.1`) | `sl_hebbian_stateDiamSqHalf_le_exp`, `sl_hebbian_diameter_exp_decay_of_bdd` | Conditional exponential diameter decay |
| Theorem 3.2 (`T3.2`) | `sl_hebbian_diameter_exp_decay`, `exists_sl_hebbian_witness` | SL Hebbian exponential decay + witness |
| Lemma 5.1 (`L5.1`) | `asympSL_kappa_mul_ge_lamTilde`, `abs_lamTilde_le_mul_kappa` | Generalizes `L5.1` to `0 ≤ c` |
| Lemma 5.2 (`L5.2`) | `hasDerivAt_lyapunovL_asympSL_antiHebbian` | Perturbed Lyapunov derivative |
| Lemma 5.3 (`L5.3`) | `asympSL_antiHebbian_lamTilde_uniform`, `asympSL_antiHebbian_lyapunovL_deriv_le` | Uniform `λ̃` and dissipation inequality |
| Lemma 5.4 (`L5.4`) | `asympSL_antiHebbian_lyapunovL_antitone` | Perturbed Lyapunov monotonicity |
| Lemma 5.5 (`L5.5`) | `asympSL_antiHebbian_rePair_gt_two_max` | Uniform lower bound `R_{ij}(t) > max (2|λ̃⁰|/κ⁰)` |
| Theorem 3.3 (`T3.3`) | `asympSL_antiHebbian_complete_aggregation`, `exists_asympSL_antiHebbian_witness` | Asymptotically SL anti-Hebbian aggregation + witness |
| Proposition 5.1 (`P5.1`) | `asympSL_hebbian_stateDiamSqHalf_le_exp`, `asympSL_hebbian_diameter_exp_decay_of_bdd`, `counterexample_prop5_1_antiHebbian_no_exp_decay` | Stated for `hebbianLaw` (`\eqref{NE-5}`); see `## Formalization Notes` |
| Theorem 3.4 (`T3.4`) | `asympSL_hebbian_diameter_exp_decay`, `exists_asympSL_hebbian_witness` | Asymptotically SL Hebbian exponential decay + witness |

---

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_03450'
lake exe axioms --module 'Papers.arxiv_2101_03450'
```
