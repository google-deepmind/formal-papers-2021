# Formalization of `arXiv:2112.00073`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael K.-H. Kiessling, Eric Ling, and A. Shadi Tahvildar-Zadeh, *On the discrete Dirac spectrum of a point electron in the zero-gravity Kerr–Newman spacetime*, proving all mathematical results of Sections 2–4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, including sharp repairs and genuine-carrier counterexamples for six verified discrepancies in the source preprint.

## Source & Attribution

- **Title**: *On the discrete Dirac spectrum of a point electron in the zero-gravity Kerr–Newman spacetime*
- **Author(s)**: Michael K.-H. Kiessling, Eric Ling, A. Shadi Tahvildar-Zadeh
- **Copyright**: Copyright © 2022 Michael K.-H. Kiessling, Eric Ling, A. Shadi Tahvildar-Zadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.00073 (`arXiv:2112.00073v1`); DOI: https://doi.org/10.1063/5.0084471; Journal of Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Analytical Scope**: Covers all compiled definitions, constructions, lemmas, propositions, theorems, and corollaries of Sections 2–4 in `Draft3.tex`, including Chandrasekhar separation, the Prüfer ODE transformation, abstract finite-cylinder saddle-manifold and winding-number theory, the `Θ`- and `Ω`-cylinder analyses, `C¹` derivative bounds via the Banach implicit function theorem and variation of constants, the contraction fixed-point proof of Theorems 3.28 and 2.1, the hydrogenic `a → 0` spectral limit and quantum-number dictionary, and Table 1.
- **Non-theorem Sections**: Section 1 (`Draft3.tex:336`) is the introduction; Section 5 (`Draft3.tex:3152`, `fig:comparison`–`fig:exciteda`) consists of numerical plots generated externally and is not verified numerically in Lean; Section 6 (`Draft3.tex:3259`) is Summary and Outlook; Appendix A (`Draft3.tex:3309`) collects errata for an earlier paper (`[KTZzGKNDa]`).
- **Source Discrepancies**: Six repairable discrepancies in `Draft3.tex` are resolved via sharp repairs in the main development and documented with compiling genuine-carrier counterexamples in [Formalization Notes](#formalization-notes) and [`Papers/arxiv-2112.00073/ErrataCounterexamples.lean`](Papers/arxiv_2112_00073/ErrataCounterexamples.lean):
  1. Unweighted angular inner product `dθ` rather than `sin θ dθ` for symmetry of `T_ang` (`Draft3.tex:647`, Section 2.3).
  2. Non-degeneracy side condition `a * E ≠ κ ∨ λ ≠ 0` in Lemma 3.7 (`Draft3.tex:1599`, Section 3.5), while Assumption `(e)` still holds unconditionally (`thetaFlow_isHeteroclinic`).
  3. Sharp threshold `-1/2 + κ` replacing `-1/2 + κ - a` for `κ < 0` in Sections 3.6–3.10 (`Draft3.tex:1729, 1895, 2007, 2332, 2882, 2898, 2908`), preserving Theorems 3.28 and 2.1 in full.
  4. Spectroscopic label `2d_{3/2}` (`ℓ = 2, k = 2 = n`) rather than `2s_{3/2}` in two rows of Table 1 (`Draft3.tex:3102–3103`, Section 4).
  5. Angular Prüfer prefactor `+2 sgn(N)` replacing `-2 sgn(N)` for `κ < 0` in eq. `(4.6)` (`Draft3.tex:2960–2962`, Section 4).
  6. Single-energy compact containment `[π/2 - 2π(N + 1), π/2]` (`λ < 0`) and `[-π/2 - 2π N, -π/2]` (`λ > 0`) replacing Proposition 3.23's unsatisfiable global `∀ E ∈ (0, 1), w_E ≤ N` assumption and off-by-`2π` box `[π/2 - 2π N, π/2]` (`Draft3.tex:2568–2577`, Section 3.9).

## Module Map

Root import module: [`Papers/arxiv-2112.00073.lean`](Papers/arxiv_2112_00073/).

### Section 2: Dirac Separation, Prüfer System, and Bound-State Criterion

- [`DiracEquations.lean`](Papers/arxiv_2112_00073/DiracEquations.lean): physical parameter domain (`aMax`, `gammaMin`, `IsHalfInt`), zGKN electromagnetic potential `fourPotentialAKN`, separated Dirac operator residuals (`TRadResidual`, `HRadResidual`, `TAngResidual`, `diracSeparatedResidual`), and exact equivalence with the Prüfer ODE system `(2.23)`–`(2.26)`.
- [`DiracBoundStates.lean`](Papers/arxiv_2112_00073/DiracBoundStates.lean): cylinder reparameterizations (`thetaOfTau`, `xiOfTau`), equivalences `pruferTheta_iff_dynsysTh` and `pruferOm_iff_dynsysOm`, `IsSeparatedBoundState`, `L²` equivalences (`memLp_two_rad_uv_iff`, `memLp_two_ang_S12_iff`), and radial exponential `L²` decay (`memLp_of_tendsto_rad_saddles`).
- [`BoundStateEquivalence.lean`](Papers/arxiv_2112_00073/BoundStateEquivalence.lean): `L²` exclusion of source/sink node orbits (`ang_S_not_memLp_of_tendsto_nMinus`, `ang_S_not_memLp_of_tendsto_nPlus`, `rad_R_not_memLp_of_tendsto_nMinusOm`, `rad_R_not_memLp_of_tendsto_nPlusOm`) and the exact characterization `isSeparatedBoundState_iff_saddlesConnectors`.

### Section 3.1–3.3: Abstract Finite-Cylinder Dynamical Systems

- [`AsymptoticManifolds.lean`](Papers/arxiv_2112_00073/AsymptoticManifolds.lean): existence of 1D unstable and stable asymptotic orbits (`exists_unstable_orbit_of_deriv_neg`, `exists_stable_orbit_of_deriv_pos`) via Lyapunov–Perron contractions on `BoundedContinuousFunction`.
- [`CylinderFlows.lean`](Papers/arxiv_2112_00073/CylinderFlows.lean): `CylinderVectorField`, assumptions `(a)`–`(e)`, continuity and monotonicity of boundary equilibria, construction of `unstableSaddleOrbit` / `stableSaddleOrbit`, and DCT ODE limit stability (`orbit_of_tendsto_ode`).
- [`CylinderWinding.lean`](Papers/arxiv_2112_00073/CylinderWinding.lean): uniqueness of saddle orbits (`isUniqueUnstableSaddle_of_hasCylinderEquilibria`, `isUniqueStableSaddle_of_hasCylinderEquilibria`), `windingNumber` (Def. 3.2), `prop_eq_k` (Prop. 3.1), and barrier equivalences.
- [`CylinderMonotonicity.lean`](Papers/arxiv_2112_00073/CylinderMonotonicity.lean): differential-inequality barriers and parameter monotonicity (Lemma 3.3, `windingNumber_monotoneOn`).
- [`CylinderContinuity.lean`](Papers/arxiv_2112_00073/CylinderContinuity.lean): continuous dependence of saddle-orbit evaluations on the bifurcation parameter (`continuousOn_unstableSaddleOrbit_eval`, `continuousOn_stableSaddleOrbit_eval`).
- [`CylinderConnectors.lean`](Papers/arxiv_2112_00073/CylinderConnectors.lean): signed area integral (`signedArea`), continuity by dominated convergence (`continuousOn_signedArea`), and existence of connectors (`prop_saddles_conn`, Prop. 3.4).
- [`NullclineCriteria.lean`](Papers/arxiv_2112_00073/NullclineCriteria.lean): nullclines `nullclineSet` (`Γ`), `nullclineHorizSet` (`𝒜`), `nullclineVertSet` (`ℬ`), and verification criterion for `(e)` (`thm_verification_of_e`, Thm. 3.5).

### Section 3.4–3.9: Angular (`Θ`) and Radial (`Ω`) Cylinder Analyses

- [`ThetaNullclines.lean`](Papers/arxiv_2112_00073/ThetaNullclines.lean): `thetaFlow`, boundary equilibria (`Prop. 3.6`), and nullcline bound `≤ 64` under `a * E ≠ κ ∨ lam ≠ 0` (`Lem. 3.7`, Section 3.4–3.5).
- [`ThetaHeteroclinic.lean`](Papers/arxiv_2112_00073/ThetaHeteroclinic.lean): unconditional proof of Assumption `(e)` (`thetaFlow_isHeteroclinic`), handling both generic parameters and the degenerate line `a * E = κ ∧ λ = 0`.
- [`ThetaConnectors.lean`](Papers/arxiv_2112_00073/ThetaConnectors.lean): uniqueness (`Prop. 3.8`, Section 3.6), `E = 1` linear solutions (`Prop. 3.9`), nonnegative-winding barriers (`Props. 3.10–3.11` with repaired `κ < 0` bound), and `exists_unique_theta_connector_nonneg` (`Thm. 3.12`, Section 3.6.1).
- [`ThetaConnectorsNeg.lean`](Papers/arxiv_2112_00073/ThetaConnectorsNeg.lean): negative-winding barriers (`Props. 3.13–3.14`), `exists_unique_theta_connector_neg` (`Thm. 3.15`, Section 3.6.2), and canonical selector `thetaConnectorLam`.
- [`OmegaNullclines.lean`](Papers/arxiv_2112_00073/OmegaNullclines.lean): `omegaFlow` (Section 3.7), boundary equilibria (`Prop. 3.16`), nullcline finiteness `≤ 64` (`Lem. 3.17`), `omegaFlow_isHeteroclinic`, and `E = 1` negativity (`Prop. 3.18`, Section 3.8).
- [`OmegaBarriers.lean`](Papers/arxiv_2112_00073/OmegaBarriers.lean): repaired `IsNegLamOmegaRegime` / `IsPosLamOmegaRegime`, uniqueness (`Prop. 3.19`), horizontal barriers (`Prop. 3.20`), and small-energy winding (`Prop. 3.21`, Section 3.9).
- [`OmegaConnectors.lean`](Papers/arxiv_2112_00073/OmegaConnectors.lean): repaired single-energy compact orbit bounds (`omega_orbit_in_compact_of_winding_le_{neg,pos}`, `Prop. 3.23`), `E → 1⁻` limit orbit (`Prop. 3.24`), unbounded winding (`Prop. 3.22`), `exists_unique_omega_connector_{neg,pos}` (`Thm. 3.25`, Section 3.9), and selector `omegaConnectorEnergy`.

### Section 3.10 & Section 2.6: `C¹` Bounds, Contraction, and Main Theorem

- [`ParametricSaddleTail.lean`](Papers/arxiv_2112_00073/ParametricSaddleTail.lean): local `C¹` parameterization of 1D unstable saddle tails via the Banach-space implicit function theorem.
- [`ParametricSaddleSmoothness.lean`](Papers/arxiv_2112_00073/ParametricSaddleSmoothness.lean): global `C¹` dependence and variation-of-constants integral formulas (`unstable_manifold_c1_variational`, `stable_manifold_c1_variational`).
- [`SaddleManifoldDeriv.lean`](Papers/arxiv_2112_00073/SaddleManifoldDeriv.lean): derivative bounds `|λ_N'(E)| < a` (`Prop. 3.26`, `thetaConnectorLam_contDiffAt_deriv`) and `|E_N'(λ)| < 1/a` (`Prop. 3.27`, `omegaConnectorEnergy_contDiffAt_deriv`).
- [`MainTheorem.lean`](Papers/arxiv_2112_00073/MainTheorem.lean): spectral intervals (`thetaInterval1`, `thetaInterval2Repaired`, `thetaInterval3`, `thetaInterval4`), fixed-point iteration (`iteration_thm_neg`, `iteration_thm_pos`, `Thm. 3.28`), bispinor Dirac solution reconstruction (`chandrasekharPsi_solves_diracSeparated_of_boundState`), discrete spectrum theorem (`main_thm_nonneg`, `main_thm_neg`, `main_thm`, `Thm. 2.1`), and joint non-vacuity witness (`main_thm_joint_nonvacuity_witness`).

### Section 4 & Discrepancy Counterexamples

- [`HydrogenicSpectra.lean`](Papers/arxiv_2112_00073/HydrogenicSpectra.lean): `a → 0` spherical/Minkowski operators (`faOperatorOp`, `fhOperatorOp`), angular Jacobi eigenfunctions, Sommerfeld energy formula (`sommerfeldEnergy`), and spectroscopic quantum-number dictionary.
- [`HydrogenicDictionary.lean`](Papers/arxiv_2112_00073/HydrogenicDictionary.lean): terminating confluent hypergeometric polynomials (`confluentPoly`), Gordon radial eigenfunctions `(4.13)`–`(4.20)`, radial Prüfer endpoints, and exact denominator root count `zeros_of_omega_denom` (`Prop. 4.1`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2112_00073/ErrataCounterexamples.lean): compiling genuine-carrier counterexamples and sharp repairs for all six verified discrepancies under standard Lean axioms.

## Formalization Notes

All six verified discrepancies in `Draft3.tex` (`arXiv:2112.00073`, *On the discrete Dirac spectrum of a point electron in the zero-gravity Kerr–Newman spacetime*, Kiessling, Ling, and Tahvildar-Zadeh, 2022) are **repairable discrepancies**. Every discrepancy is accompanied by a compiling genuine-carrier counterexample and sharp repair proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv-2112.00073/ErrataCounterexamples.lean`](Papers/arxiv_2112_00073/ErrataCounterexamples.lean) and the corresponding repaired modules, leaving Theorem 2.1 (`main_thm`) and Theorem 3.28 (`iteration_thm_neg`, `iteration_thm_pos`) intact in full.

---

### 1. Weight Measure for Formal Symmetry of `T_ang` (`Draft3.tex:647`, Section 2.3)

- **Location & Claim**: `Draft3.tex:647` (`arXiv:2112.00073`, following the Section 2.3 heading) writes the angular Hilbert space as $(L^2((0, \pi), \sin\theta\, d\theta))^2$ and asserts formal symmetry of `T_ang` there.
- **Discrepancy**: In the $\sin\theta\, d\theta$-weighted inner product, integration by parts on the derivative off-diagonal terms produces a nonzero weight commutator: taking smooth compactly supported spinors $(S_1, S_2) = (b, 0)$ and $(W_1, W_2) = (0, b)$ inside $(0, \pi)$ gives $\langle T_{\mathrm{ang}} S, W \rangle_{\sin\theta\, d\theta} - \langle S, T_{\mathrm{ang}} W \rangle_{\sin\theta\, d\theta} = \int_0^\pi b(\theta)^2 \cos\theta\, d\theta > 0$ when $b$ is supported in $(0, \pi/2)$, so `T_ang` is not formally symmetric on $(C_c^\infty((0, \pi)))^2$ with respect to $\sin\theta\, d\theta$. After absorbing the metric/spinor factor into $\hat{\Psi} = \mathfrak{D}^{-1} \Psi$, `T_ang` is instead symmetric on the unweighted space $(L^2((0, \pi), d\theta))^2$, which also matches the asymptotic boundary exponents $S(\theta) \asymp \theta^{\pm |\kappa|}$ for $|\kappa| \ge 1/2$.
- **Lean Counterexample & Repair**:
  - `erratum_tang_not_symmetric_sin_weight` (`ErrataCounterexamples.lean`): constructs smooth compactly supported spinors in $(0, \pi)$ violating $\langle T_{\mathrm{ang}} S, W \rangle_{\sin\theta\, d\theta} = \langle S, T_{\mathrm{ang}} W \rangle_{\sin\theta\, d\theta}$ for all $E, \kappa, a, m \in \mathbb{R}$.
  - `tang_symmetric_unweighted` (`ErrataCounterexamples.lean`) and `IsSeparatedBoundState` / `memLp_two_ang_S12_iff` (`DiracBoundStates.lean`): prove exact formal symmetry of `T_ang` in unweighted $(L^2((0, \pi), d\theta))^2$ and carry out all $L^2$ node-exclusion and bound-state proofs on `volume.restrict (Set.Ioo 0 Real.pi)`.

---

### 2. Degenerate Nullcline Circle in Lemma 3.7 (`Draft3.tex:1599`, Section 3.5)

- **Location & Claim**: `Draft3.tex:1599` (`arXiv:2112.00073`, Section 3.5, Lemma 3.7) states unconditionally that $\mathcal{A} \cup \mathcal{B}$ contains at most $64$ points for all $a > 0$, $E \in [0, 1]$, $\kappa \in \mathbb{Z} + 1/2$, and $\lambda \in \mathbb{R}$.
- **Discrepancy**: When $a E = \kappa$ and $\lambda = 0$ (for instance $a = 1/2, E = 1, \kappa = 1/2, \lambda = 0$, all within the stated hypotheses), $\cos(\pi/2) = 0$ makes both $g_0(\pi/2, \Theta)$ and $\partial_\Theta g_0(\pi/2, \Theta)$ vanish identically in $\Theta$, so the entire circle $\{\pi/2\} \times S^1$ lies in the vertical-tangent nullcline $\mathcal{B}$. Thus $\mathcal{A} \cup \mathcal{B}$ is infinite rather than of cardinality $\le 64$.
- **Lean Counterexample & Repair**:
  - `erratum_lemma_3_7_infinite_nullclines` (`ErrataCounterexamples.lean`): proves at $a = 1/2, E = 1, \kappa = 1/2, \lambda = 0$ that $\{\pi/2\} \times S^1 \subseteq \mathcal{B}$, $\mathcal{A} \cup \mathcal{B}$ is infinite, and $\mathcal{A} \cup \mathcal{B}$ contains a `Finset` of cardinality $\ge 65$.
  - **Repair**: `thetaFlow_nullclineHoriz_union_vert_ncard_le` and `thetaFlow_nullclineHoriz_union_vert_finite` (`ThetaNullclines.lean`) establish $\mathrm{ncard}(\mathcal{A} \cup \mathcal{B}) \le 64$ and finiteness under the sharp non-degeneracy hypothesis `a * E ≠ κ ∨ lam ≠ 0`. Furthermore, `thetaFlow_isHeteroclinic` (`ThetaHeteroclinic.lean`) proves Assumption `(e)` **unconditionally** for all $a > 0$, $E \in [0, 1]$, and $\kappa \ne 0$, handling the degenerate point `(a * E = κ ∧ lam = 0)` directly via explicit factorization and trapping on $\frac{\pi}{2}\mathbb{Z}$.

---

### 3. Threshold Endpoint `-1/2 + κ - a` for `κ < 0` in Sections 3.6–3.10 (`Draft3.tex:1729, 1895, 2007, 2332, 2882, 2898, 2908`)

- **Location & Claim**: `Draft3.tex` (`arXiv:2112.00073`) asserts for $\kappa < 0$ (with $a > 0$ and $E \in [0, 1]$) that:
  - Proposition 3.10 (`Draft3.tex:1729`, Section 3.6.1): $w_{-\lambda} \le 0$ for $\lambda > -1/2 + \kappa - a$.
  - Theorem 3.12 (`Draft3.tex:1895`, Section 3.6.1) and summary eq. at `Draft3.tex:2007` (Section 3.7): for $N \ge 0$, $\lambda_N(E) \in [-(2N+1)(1/2 - \kappa) - 2a,\ -1/2 + \kappa - a]$ (i.e. $1/2 - \kappa + a \le -\lambda_N(E)$).
  - Section 3.9 admissibility (`Draft3.tex:2332`) and Section 3.10 Theorem 3.28 (`Draft3.tex:2882, 2898, 2908`): the $\kappa < 0$, $N_\Theta \ge 0$ interval $I_2$ has right endpoint $-1/2 + \kappa - a$.
- **Discrepancy**: For $\kappa < 0$, the boundary saddle equilibria are $s^-(\lambda) = \pi$ at $\theta = 0$ and $s^+(\lambda) = 0$ at $\theta = \pi$, so the linear comparison barrier is $\Theta(\tau) = \pi - \theta(\tau)$ rather than $\theta(\tau) - \pi$. Along $\Theta = \pi - \theta$, the general identity is
  $$g_\lambda(\theta, \pi - \theta) - (-\sin\theta) = 2a\sin\theta(\cos^2\theta + E\sin^2\theta) + 2(\lambda + \tfrac{1}{2} - \kappa)\sin\theta.$$
  Substituting $\lambda_0 = -1/2 + \kappa - a$ gives $-2a(1 - E)\sin^3\theta < 0$ for $\theta \in (0, \pi)$ and $E \in [0, 1)$. Consequently, for every $a > 0$, $E \in [0, 1)$, and $\kappa < 0$, the unstable saddle orbit satisfies $\Theta^-_{\lambda_0}(\tau) < \pi - \theta(\tau)$ for all $\tau \in \mathbb{R}$, so $\lim_{\tau \to +\infty} \Theta^-_{\lambda_0}(\tau) < 0 = s^+$, $w_{-\lambda_0} \ge 1$, and therefore $-1/2 + \kappa - a < \lambda_0(E)$. In particular, $\lambda_0(E)$ lies strictly outside the claimed interval $I_2 = [-(1/2 - \kappa) - 2a,\ -1/2 + \kappa - a]$, falsifying Prop. 3.10, Thm. 3.12, and the $I_2$ endpoint of Thm. 3.28 (while Prop. 3.27's $\lambda \le -1/2 + \kappa - a$ assumption simply restricts to a true subset of the sharp $\Omega$-regime).
- **Lean Counterexamples & Sharp Repair**:
  - `erratum_kappa_neg_winding_at_threshold`, `erratum_thm_3_12_counterexample`, `erratum_prop_3_10_counterexample`, and `erratum_thm_3_28_I2_counterexample` (`ErrataCounterexamples.lean`): prove the literal negation uniformly for all $a > 0, E \in [0, 1), \kappa < 0$ as well as concretely at the physical parameter point $a = 1/8, \gamma = -1/4, \kappa = -1/2$.
  - **Repair**: For every $\lambda > -1/2 + \kappa$, both terms in $g_\lambda(\theta, \pi - \theta) - (-\sin\theta) = 2a\sin\theta(\cos^2\theta + E\sin^2\theta) + 2(\lambda + 1/2 - \kappa)\sin\theta$ are positive on $(0, \pi)$, yielding the sharp upper endpoint `-1/2 + κ`. `ThetaConnectors.lean` (`theta_winding_le_zero_neg`, `exists_unique_theta_connector_nonneg`), `ThetaConnectorsNeg.lean` (`thetaConnectorLam_bounds_nonneg`), `OmegaBarriers.lean` (`IsNegLamOmegaRegime` requiring `lam ≤ -1/2 + κ` for `κ < 0`), `SaddleManifoldDeriv.lean`, and `MainTheorem.lean` (`thetaInterval2Repaired`, `iteration_thm_neg`, `main_thm_nonneg`, `main_thm`) prove every downstream result in full using `-1/2 + κ`.

---

### 4. Spectroscopic Assignment of Two Rows in Table 1 (`Draft3.tex:3102–3103`, Section 4)

- **Location & Claim**: `Draft3.tex:3102–3103` (`arXiv:2112.00073`, Section 4, Table 1) assigns spectroscopic label $2s_{3/2}$ to the two quantum-number tuples `(N_Ω = 0, N_Θ = -2, κ = ±1/2)` and `(N_Ω = 0, N_Θ = -1, κ = ±3/2)`.
- **Discrepancy**: By the paper's own hydrogenic quantum-number dictionary `(4.21)`–`(4.26)`, both tuples have $j = 3/2$, $k = 2$, $n = 2$, and orbital angular momentum $\ell = 2$ (a $d$-orbital, $2d_{3/2}$, rather than an $s$-orbital $\ell = 0$), and satisfy $k = n = 2$ (exceeding $n - 1$).
- **Lean Counterexample & Repair**:
  - `erratum_table1_two_d_three_halves` (`ErrataCounterexamples.lean`) proves `q.ell = 2`, `q.j = 3 / 2`, `q.k = 2`, `q.n = 2`, `q.ell ≠ 0`, and `¬ (q.k ≤ q.n - 1)` for both rows under `hydrogenicNumbers`.
  - `hydrogenicNumbers_2d_half` and `hydrogenicNumbers_2d_three_halves` (`HydrogenicSpectra.lean`) record the corrected $2d_{3/2}$ assignments alongside all remaining Table 1 entries.

---

### 5. Sign of the Angular Prüfer Formula for `κ < 0` (`Draft3.tex:2960–2962`)

- **Location & Claim**: `Draft3.tex:2960–2962` (`arXiv:2112.00073`, Section 4) writes for $\kappa > 0$:
  $$\Theta_{N,\kappa}(\theta) = -2\,\mathrm{sgn}(N)\tan^{-1}\!\left(\frac{P_{|N|-1}^{|\kappa|+1/2, |\kappa|-1/2}(\cos\theta)}{P_{|N|-1}^{|\kappa|-1/2, |\kappa|+1/2}(\cos\theta)} \tan\frac{\theta}{2}\right),$$
  and then asserts immediately below that for $\kappa < 0$ *"the formula is the same except one switches the numerator and denominator"*, keeping the $-2\,\mathrm{sgn}(N)$ prefactor.
- **Discrepancy**: For $\kappa > 0$, $\vec{S}_{N,\kappa} = (S_1, S_2)$ has $S_1 < 0$ near $\theta = 0^+$ so $S_2/S_1 = -\mathrm{sgn}(N)(P_2/P_1)\tan(\theta/2)$. Under the spinor symmetry $i\sigma_2 \vec{S} = (S_2, -S_1)$ for $-\kappa < 0$, the minus sign on $S_1$ is canceled in $-S_1$, giving $S_2/S_1 = +\mathrm{sgn}(N)(P_1/P_2)/\tan(\theta/2)$. Retaining $-2\,\mathrm{sgn}(N)$ negates the angle: at $(N = 1, \kappa = -1/2, \theta = \pi/2)$ it gives $-\pi/2 \ne \pi/2 = 2\tan^{-1}(S_2/S_1)$, fails the angular Prüfer ODE `(2.25)` (`dΘ/dθ = +1 ≠ -3`), and tends to $-\pi \ne \pi = \Theta_{1,\kappa}(0)$ as $\theta \to 0^+$.
- **Lean Counterexample & Repair**:
  - `erratum_angular_prufer_sign_neg_kappa` (`ErrataCounterexamples.lean`): proves the literal inequality against `2 * arctan(S₂ / S₁)` for all $N \ne 0$, $\kappa < 0$, $\theta \in (0, \pi)$ with $S_1, S_2 \ne 0$, proves the $\theta \to 0^+$ limit mismatch for all $N > 0$, $\kappa < 0$, and instantiates the ODE failure and boundary mismatch at $N = 1, \kappa = -1/2, \theta = \pi/2$.
  - **Repair**: `angularPruferPrincipal` (`HydrogenicSpectra.lean`) uses `+2 * (Int.sign N : ℝ)` for $\kappa < 0$, with `angularPruferPrincipal_eq_two_arctan_ratio` proved uniformly for all $\kappa \ne 0$ and `tendsto_angularPruferPrincipal_zero_of_neg` verifying the $\theta \to 0^+$ limit $(+\mathrm{sgn}(N))\pi$.

---

### 6. Compact Containment Box and Global Winding Hypothesis in Proposition 3.23 (`Draft3.tex:2568–2577`, Section 3.9)

- **Location & Claim**: `Draft3.tex:2568–2577` (`arXiv:2112.00073`, Section 3.9, Proposition 3.23) assumes in both bullets that $w_E \le N$ holds for all $E \in (0, 1)$, and for $\lambda < 0$, $N \ge 0$ concludes that the unstable manifold image lies in $[-\frac{\pi}{2}, \frac{\pi}{2}] \times [\frac{\pi}{2} - 2\pi N, \frac{\pi}{2}]$ for all $E \in (0, 1)$.
- **Discrepancy**: Two distinct issues arise here:
  1. **Unsatisfiable global premise**: By Proposition 3.22 (`omega_winding_ge_succ_neg`, `omega_winding_ge_succ_pos`), for every admissible parameter tuple `(a, γ, κ, λ)` and every $N$, there exists $E'' \in (0, 1)$ with $w_{E''} \ge N + 1$, so the global assumption $\forall E \in (0, 1), w_E \le N$ is never satisfied; it serves in `Draft3.tex` solely as a contradiction assumption leading to Proposition 3.24 and the proof of Proposition 3.22.
  2. **Off-by-$2\pi$ lower bound for $\lambda < 0$**: Even for a single energy $E \in (0, 1)$ satisfying $w_E \le N$, the right-boundary saddle equilibrium is $s^+(E) = -\arccos E \in (-\frac{\pi}{2}, 0)$, so a connector orbit with $w_E = N$ converges as $\tau \to +\infty$ to $s^+(E) - 2\pi N = -\arccos E - 2\pi N < \frac{\pi}{2} - 2\pi N$ and leaves $[\frac{\pi}{2} - 2\pi N, \frac{\pi}{2}]$ (at $N = 0$, the claimed interval collapses to the singleton $\{\frac{\pi}{2}\}$ while Proposition 3.20 forces $\Omega_E(\tau) < \frac{\pi}{2}$ everywhere). The sharp horizontal barrier forcing $w_E \ge N + 1$ when crossed is instead $\Omega = \frac{\pi}{2} - 2\pi(N + 1) < s^+(E) - 2\pi N$.
- **Lean Counterexample & Repair**:
  - `erratum_prop_3_23_compact_containment` (`ErrataCounterexamples.lean`): proves across all admissible `(a, γ, κ, λ)` that `∀ E ∈ (0, 1), w_E ≤ N` is false, proves for every `N : ℕ` and every admissible `λ < 0` tuple that `E = omegaConnectorEnergy a γ κ lam N ∈ (0, 1)` satisfies `w_E = N ≤ N` yet escapes `[π/2 - 2π N, π/2]` while remaining in `[π/2 - 2π(N + 1), π/2]`, and instantiates the `N = 0` disjointness (`Ω_{E₀}(τ) < π/2` for all `τ`) at `a = 1/8, γ = -1/4, κ = -1/2, λ = -5/4` (satisfying both the literal `Draft3.tex:2007` bound `λ ≤ -1/2 + κ - a` and the repaired bound `λ ≤ -1/2 + κ`).
  - **Repair**: `omega_orbit_in_compact_of_winding_le_neg` (`[π/2 - 2π(N + 1), π/2]`) and `omega_orbit_in_compact_of_winding_le_pos` (`[-π/2 - 2π N, -π/2]`) in `OmegaConnectors.lean` state the sharp single-energy containment for any $E \in (0, 1)$ with $w_E \le N$ (non-vacuity witnessed by `omegaConnectorEnergy_orbit_in_compact_{neg,pos}`), while `omega_limit_orbit_at_one` (`Prop. 3.24`) and `omega_winding_ge_succ_{neg,pos}` (`Prop. 3.22`) run the contradiction proof directly without vacuous public theorems.
