# Enhanced Dissipation and Transition Threshold for the Poiseuille Flow in a Periodic Strip

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Augusto Del Zotto, *Enhanced Dissipation and Transition Threshold for the Poiseuille Flow in a Periodic Strip* (`arXiv:2108.11602`).

All declarations live in `namespace Papers.arxiv_2108_11602`, exported via `Papers/arxiv_2108_11602.lean`.

## Scope & Summary

Every compiled definition, proposition, lemma, remark, and theorem of `2_3_threshold_.tex` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` Hilbert-space and $C_0$-semigroup carriers (`AddCircle (2 * Real.pi) × ℝ`, `Lp ℝ 2 volume`, `Lp ℂ 2 volume`, `TauCeti.Semigroups.ContractionSemigroup`, `bochnerPlancherelEquivReal`, `PaperLib.Analysis.Semigroups.Duhamel`), together with explicit non-vacuity witnesses and formal counterexamples plus sharp repairs for four localized source discrepancies documented in [Formalization Notes](#formalization-notes):

1. Missing factor of $\nu$ in Equation `(14)` of Theorem 2.1 (repaired to $-\gamma \nu^2 t^3 \|\partial_x \omega\|^2$, matching `(18)` and `(30)`).
2. Young-inequality coefficient $\alpha - 4\beta$ vs. $\alpha - 16\beta$ in Equation `(33)` for $I_4$.
3. Missing factor $1/3$ in Equation `(36)` for $I_5$.
4. Failure of the 1D $L^2$ Poincaré inequality $\|u_s\|_{L^2} \le C \|\omega_s\|_{L^2}$ and absence of an $L^2$/$L^\infty$ Biot–Savart shear velocity from vorticity $\omega_{\mathrm{in}} \in L^2$ alone on the unbounded strip $\mathbb{T} \times \mathbb{R}$ in Equations `(64)` and `(76)` (repaired both by global Picard existence and IVT Reynolds-stress bootstrap from initial data $(u_{s,0}, \omega_0)$ and by the classical-to-mild PDE bridge).

For the nonlinear transition threshold (Theorems 4.1 and 1.2), the formalization establishes both:

- **Global-in-time existence, uniqueness, and enhanced dissipation from small initial data** (`exists_global_poiseuille_solution`, `unique_global_poiseuille_solution`, `eqOn_Ici_of_totalDuhamel`, `theorem_4_1`, `theorem_1_2`, `theorem_4_1_meanZero`): given $\nu \in (0, 1)$, initial vorticity $\omega_0 \in L^2$, and initial shear velocity $u_{s,0} \in H^1$ with $\partial_y u_{s,0} = -\mathbb{P}_0 \omega_0$ and $\|u_{s,0}\|_{L^2} + \|\omega_0\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$ (or $\|\omega_0\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$ alone when $\mathbb{P}_0 \omega_0 = 0$ and $u_{s,0} = 0$), local Picard contraction, gluing, and the IVT Reynolds-stress bootstrap construct a unique global mild-energy solution $(\omega, u_s)$ satisfying `IsPoiseuilleMildEnergySolution`, `SatisfiesShearReynoldsEnergy`, and exponential enhanced dissipation $\|\mathbb{P}_{\neq} \omega(t)\|_{L^2} \le C_1 e^{-c_1 \sqrt{\nu} t} \|\mathbb{P}_{\neq} \omega_0\|_{L^2}$.
- **Classical-to-mild bridge and a priori threshold bounds** (`IsPoiseuilleL2Regularity`, `eq_duhamelMild_of_classical`, `isPoiseuilleMildEnergySolution_of_classical`, `apriori_enhancedDissipation_of_reynolds_stress`, `uniform_shear_of_reynolds_stress`, `theorem_4_1_classical`, `theorem_1_2_classical`).
- **Explicit non-vacuity witnesses**: pure-shear classical & mild solution (`exists_nontrivial_transitionThreshold_solution`), regular classical solution witness (`exists_nontrivial_isPoiseuilleL2Regularity`), and a genuinely **non-shear** global nonlinear solution witness (`exists_nontrivial_nonShear_transitionThreshold_solution` with $\mathbb{P}_{\neq} \omega_0 \ne 0$, $\mathbb{P}_0 \omega_0 \ne 0$, and $u_{s,0} \ne 0$).

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2108_11602.lean` | Umbrella re-exporting all 26 leaf modules |
| `Papers/arxiv_2108_11602/StripDefs.lean` | Periodic strip $\mathbb{T} \times \mathbb{R}$, 2D differential operators, `(1)`, `(2)`, `(3)`, shear/non-shear decomposition `(50)`, `(4)`, `(10)` |
| `Papers/arxiv_2108_11602/ModeOperators.lean` | 1D Fourier–Plancherel mode Sobolev spaces, $\Delta_j$, $\Delta_j^{-1}$, mode Biot–Savart bounds `(46)`, `(47)`, and classical $C^1$/$C^2$ bridges |
| `Papers/arxiv_2108_11602/StripFourier.lean` | Real Hilbert space `StripL2`, horizontal mode extraction `stripModeCLM`, Parseval identities, `projZeroL2`, `projNonzeroL2`, `projModeL2` |
| `Papers/arxiv_2108_11602/ModeGraphBounds.lean` | Weighted-derivative interpolation, weak resolvent $y^2$-moment bootstrap, dissipativity, and graph-norm separation bounds |
| `Papers/arxiv_2108_11602/ModeSemigroup.lean` | Exact mode generator `modePoiseuillePMap`, Lumer–Phillips contraction semigroup `modePoiseuilleSemigroup`, horizontal heat decay `(41)`, `domainPow 2` orbit differentiability |
| `Papers/arxiv_2108_11602/HypocoercivityAlgebra.lean` | Parameter conditions `(12)`, mode functional `(11)`, static Proposition 2.3 identities `(22)`–`(25)`, $I_1$–$I_5$ decomposition, commutator `(34)` & `(35)`, repaired static Theorem 2.1 |
| `Papers/arxiv_2108_11602/StripSobolev.lean` | Strip $H^1$ space, non-shear Biot–Savart velocity `stripVelNonzeroX`/`Y`, band $L^\infty$ bounds, 1D shear Agmon inequality, classical $C^1$/$C^2$ bridges |
| `Papers/arxiv_2108_11602/ErrataCounterexamples.lean` | Formal counterexamples on genuine `ModeL2`, `StripL2`, and smooth $C^\infty$/$C^2 \cap L^2$ carriers for all four source discrepancies (`erratum_thmHypo_*`, `erratum_I4_*`, `erratum_I5_*`, `erratum_poincare_shear_counterexample`, `erratum_vorticity_velocity_nonunique`, `erratum_biotSavart_no_bounded_shear_velocity`) |
| `Papers/arxiv_2108_11602/ModeHypocoercivity.lean` | Time-dependent mode hypocoercivity along `modePoiseuilleSemigroup` orbits, polynomial decay `(19)`, stream bound `(21)`, dyadic iteration in the proof of Theorem 2.2 |
| `Papers/arxiv_2108_11602/DuhamelMinkowski.lean` | $\min$-kernel time-integral bounds, harmonic and $k^{-3/2}$ cutoff series in Lemma 3.1, $L^1_t$ and $L^2_t$ triangular Minkowski integral inequalities, `stripPairLinfty` Bochner bound |
| `Papers/arxiv_2108_11602/StripSemigroup.lean` | Global strip contraction $C_0$-semigroup `poiseuilleSemigroup`, projection commutation, contraction and horizontal heat decay |
| `Papers/arxiv_2108_11602/StripEnergyBridge.lean` | All-$L^2$ strip energy dissipation identity `(40)`, instantaneous horizontal $H^1_x$ smoothing, classical linearized IVP uniqueness bridge |
| `Papers/arxiv_2108_11602/StripHypocoercivity.lean` | Strip hypocoercivity functional `(11)`, Proposition 2.3, repaired Theorem 2.1, Theorem 2.2, and Theorem 1.1 |
| `Papers/arxiv_2108_11602/LinearEstimates.lean` | Lemma 3.1 (`(37)`, `(38)`, `(39)`), Remark 3.2, mild Duhamel operator `duhamelMild`, Section 4 inhomogeneous estimates `(56)`, `(57)`, `(58)` |
| `Papers/arxiv_2108_11602/NonlinearBridge.lean` | Pointwise $L^\infty \cdot L^2$ advection operators, classical-to-`StripL2` nonlinear forcing and enstrophy bridges, explicit nonzero classical global pure-shear Gaussian heat solution |
| `Papers/arxiv_2108_11602/DuhamelEnergy.lean` | Sharp energy identity and $L^2_t H^1$ a priori estimates for `duhamelMild` via modewise Plancherel decomposition |
| `Papers/arxiv_2108_11602/AdvectionIdentities.lean` | Global $H^1$-to-$L^\infty$ Biot–Savart interpolation, advection skew-symmetry, weak Reynolds-stress identity $\mathbb{P}_0(\tilde{u}\cdot\nabla\omega) = -\partial_y^2 \mathbb{P}_0(\tilde{u}_1\tilde{u}_2)$, and Lipschitz forcing bounds |
| `Papers/arxiv_2108_11602/ShearHeatDuhamel.lean` | Zero-mode 1D heat semigroup `modeHeatOp`, Reynolds-stress Duhamel operator `shearVelDuhamel`, $L^2_t \to L^\infty_t L^2$ and $H^1$ estimates, and continuity |
| `Papers/arxiv_2108_11602/TransitionThreshold.lean` | Mild-energy solution predicate `IsPoiseuilleMildEnergySolution`, `SatisfiesShearReynoldsEnergy`, `functionalA`/`functionalB`, shifted bootstrap estimates, `uniform_shear_of_reynolds_stress`, `apriori_enhancedDissipation_of_reynolds_stress`, and pure-shear witness |
| `Papers/arxiv_2108_11602/TotalDuhamelBridge.lean` | Zero-mode antiderivative uniqueness, $L^2_{\mathrm{loc}}$ Reynolds-stress regularity, equivalence `shearVelDuhamel_eq_of_totalDuhamel`, and derivation of `IsPoiseuilleMildEnergySolution` + `SatisfiesShearReynoldsEnergy` |
| `Papers/arxiv_2108_11602/ClassicalMildBridge.lean` | Classical regularity predicate `IsPoiseuilleL2Regularity`, `eq_duhamelMild_of_classical`, `isPoiseuilleMildEnergySolution_of_classical`, and classical threshold theorems `theorem_4_1_classical`, `theorem_1_2_classical` |
| `Papers/arxiv_2108_11602/ClassicalMildWitness.lean` | Explicit nonzero classical global solution witness `exists_nontrivial_isPoiseuilleL2Regularity` for `IsPoiseuilleL2Regularity` and `theorem_4_1_classical` |
| `Papers/arxiv_2108_11602/NonlinearLocalBounds.lean` | Local-in-time mild-energy predicate `IsLocalPoiseuilleSolution`, invariance of $\partial_y u_s = -\mathbb{P}_0 \omega$, and $L^2_t$/$L^1_t$ Picard step bounds |
| `Papers/arxiv_2108_11602/NonlinearContraction.lean` | Metric `picardDiffEnergy`, Reynolds-stress and nonlinear forcing Lipschitz bounds, and one-step contraction estimate `picard_contraction_le` |
| `Papers/arxiv_2108_11602/NonlinearPicard.lean` | Explicit step threshold `localStepBound`, local existence `exists_local_poiseuille_solution` via Picard iteration, shear a priori estimate, and local uniqueness `eqOn_of_isLocalPoiseuilleSolution` |
| `Papers/arxiv_2108_11602/NonlinearExistence.lean` | Local IVT bootstrap `shear_bounds_of_local_init`, gluing `isLocalPoiseuilleSolution_glue`, global existence `exists_global_poiseuille_solution`, global uniqueness `unique_global_poiseuille_solution` / `eqOn_Ici_of_totalDuhamel`, `theorem_4_1`, `theorem_1_2`, `theorem_4_1_meanZero`, and non-shear witness `exists_nontrivial_nonShear_transitionThreshold_solution` |

## Paper-to-Lean Correspondence

| Paper Result (`2_3_threshold_.tex`) | Lean Declaration (`Papers.arxiv_2108_11602.*`) |
|---|---|
| 2D Navier–Stokes `(1)`, `(2)`, `(3)` | `IsNavierStokes2DSolution`, `IsVorticityStreamSolution`, `IsPoiseuillePerturbationSolution`, `isVorticityStreamSolution_add_poiseuille_iff` |
| Shear / non-shear equations `(50)` | `IsPoiseuillePerturbationSolution.shear_vorticity_eq`, `IsPoiseuillePerturbationSolution.nonShear_vorticity_eq` |
| Theorem 1.1, Equation `(5)` | `theorem_1_1` |
| Theorem 1.2 (repaired per Note 4) | `theorem_1_2`, `theorem_1_2_classical`, `apriori_enhancedDissipation_of_reynolds_stress` |
| Theorem 2.1, Equations `(12)`–`(14)` (repaired per Notes 1–3) | `theorem_2_1_coercivity`, `theorem_2_1_deriv_repaired`, `theorem_2_1_repaired` |
| Theorem 2.2, Equations `(15)`–`(17)` | `norm_poiseuilleSemigroup_projModeL2_le_enhanced_exp`, `norm_poiseuilleSemigroup_projNonzeroL2_le_enhanced_exp`, `norm_stripVelNonzero_projModeL2_poiseuilleSemigroup_sq_le`, `theorem_2_2` |
| Proposition 2.3, Equations `(22)`–`(25)` | `proposition_2_3_energy`, `proposition_2_3_grad`, `proposition_2_3_cross`, `proposition_2_3_weight_stream` |
| Lemma 3.1, Equations `(37)`–`(39)` | `lemma_3_1_primastima`, `lemma_3_1_secondastima`, `lemma_3_1_terzastima`, `lemma_3_1` |
| Remark 3.2 | `remark_3_2_harmonic_diverges` |
| Section 4 inhomogeneous Duhamel estimates `(56)`, `(57)`, `(58)` | `duhamelMild_dx_L1_le`, `duhamelMild_streamGrad_L2_Linfty_le`, `duhamelMild_ineq_nonlinear` |
| Mild Duhamel energy, Reynolds stress & classical-to-mild bridge | `duhamelMild_energy_le`, `shearVelDuhamel`, `shearVelDuhamel_eq_of_totalDuhamel`, `isPoiseuilleMildEnergySolution_and_reynolds_of_totalDuhamel`, `IsPoiseuilleL2Regularity`, `eq_duhamelMild_of_classical`, `isPoiseuilleMildEnergySolution_of_classical` |
| Local & global existence/uniqueness for `(3)` | `IsLocalPoiseuilleSolution`, `exists_local_poiseuille_solution`, `eqOn_of_isLocalPoiseuilleSolution`, `shear_bounds_of_local_init`, `isLocalPoiseuilleSolution_glue`, `exists_global_poiseuille_solution`, `unique_global_poiseuille_solution`, `eqOn_Ici_of_totalDuhamel` |
| Theorem 4.1 (repaired per Note 4) | `theorem_4_1`, `theorem_4_1_meanZero`, `theorem_4_1_classical`, `uniform_shear_of_reynolds_stress` |
| Non-vacuity witnesses (pure-shear, classical $L^2$-regular, non-shear) | `exists_nontrivial_transitionThreshold_solution`, `exists_nontrivial_isPoiseuilleL2Regularity`, `exists_nontrivial_nonShear_transitionThreshold_solution` |
| Source discrepancy counterexamples | `erratum_thmHypo_exponent_counterexample_forall`, `erratum_thmHypo_strip_counterexample`, `erratum_I4_strip_counterexample`, `erratum_I5_strip_counterexample`, `erratum_poincare_shear_counterexample`, `erratum_vorticity_velocity_nonunique`, `erratum_biotSavart_no_bounded_shear_velocity` |

## Source & Attribution

- **Title**: *Enhanced Dissipation and Transition Threshold for the Poiseuille Flow in a Periodic Strip*
- **Author(s)**: Augusto Del Zotto
- **Copyright**: Copyright © 2023 Augusto Del Zotto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.11602 (`arXiv:2108.11602v1`); DOI: https://doi.org/10.1137/21m1444011; SIAM Journal on Mathematical Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and included [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Augusto Del Zotto, *Enhanced Dissipation and Transition Threshold for the Poiseuille Flow in a Periodic Strip* (`arXiv:2108.11602`, `2_3_threshold_.tex`).

Four localized discrepancies were identified in the compiled LaTeX source. Each discrepancy has a formal counterexample on genuine function spaces (`ModeL2`, `StripL2`, and smooth $C^\infty$/$C^2 \cap L^2(\mathbb{T} \times \mathbb{R})$ fields) under standard Lean axioms in `Papers/arxiv_2108_11602/ErrataCounterexamples.lean` together with a sharp repair that preserves all downstream estimates and main theorems.

### 1. Missing factor of $\nu$ in Theorem 2.1 (Equation `(14)`, `arXiv:2108.11602`)

- **Compiled statement**: Equation `(14)` in Theorem 2.1 states
  $$\Phi'(t) \le -\gamma \nu t^3 \|\partial_x \omega\|^2 \qquad \text{for all } t \ge 0.$$
- **Discrepancy**: In the proof of Theorem 2.1, the term $I_1$ in Equation `(30)` carries $-\gamma \nu^2 t^3 \|\partial_x \omega\|^2$ (and the proof of Theorem 2.2 uses $-\gamma \nu^2 k^2 t^3 \|e^{\mathcal{L}_\nu t} g_k\|^2$ in Equation `(18)`). For every $\varepsilon \in (0, 1/36)$ and $\nu \in (0, 4/9)$, the literal $\nu$ bound `(14)` fails strictly at sufficiently large $t > 0$ when evaluated on the static algebraic derivative expression (`stripHypoDerivRHS` / `modeHypoDerivRHS`, as used in the pointwise proof of Theorem 2.1) at the fixed first-mode Gaussian state $\omega(x, y) = 2 \cos(x) e^{-y^2/2}$ (rather than along a semigroup orbit $e^{\mathcal{L}_\nu t} g$). Note also that the literal $\nu$ bound in `(14)` would yield a faster-than-$\nu^{1/2}$ decay rate and thus contradicts the sharp $\nu^{1/2}$ enhanced dissipation rate for semigroup orbits at small $\nu$.
- **Formal counterexamples**:
  - `Papers.arxiv_2108_11602.erratum_thmHypo_exponent_counterexample_forall` (all $\varepsilon \in (0, 1/36)$, $\nu \in (0, 4/9)$ on `modeGaussian`)
  - `Papers.arxiv_2108_11602.erratum_thmHypo_exponent_counterexample` ($\varepsilon = 1/40$, $\nu = 1/4$)
  - `Papers.arxiv_2108_11602.erratum_thmHypo_strip_counterexample` (smooth $C^\infty \cap L^2(\mathbb{T} \times \mathbb{R})$ lift `stripGaussian`)
- **Sharp repair**: Replacing $-\gamma \nu t^3 \|\partial_x \omega\|^2$ with $-\gamma \nu^2 t^3 \|\partial_x \omega\|^2$ holds for all $\varepsilon \in (0, 1/36)$, $\nu > 0$, $t \ge 0$, and matches `(18)` and `(30)` identically; formalized in `Papers.arxiv_2108_11602.theorem_2_1_deriv_repaired` and `Papers.arxiv_2108_11602.theorem_2_1_repaired` (`StripHypocoercivity.lean`), from which Theorems 2.2 and 1.1 follow verbatim.

### 2. Coefficient $\alpha - 4\beta$ vs. $\alpha - 16\beta$ in the bound on $I_4$ (Equation `(33)`, `arXiv:2108.11602`)

- **Compiled statement**: Equation `(33)` in the proof of Theorem 2.1 bounds the cross term $+4\beta \nu t \langle y \partial_x \omega, \partial_y \omega \rangle$ in $I_4$ by claiming
  $$I_4 \le -\frac{\nu}{2}(\alpha - 4\beta)\|\nabla \omega\|^2 - \frac{\beta}{2}\nu t^2 \|y \partial_x \omega\|^2 - 2\beta \nu t^2 \|\partial_{xy} \psi\|^2 < 0.$$
- **Discrepancy**: Applying Young's inequality to absorb $4\beta \nu t |\langle y \partial_x \omega, \partial_y \omega \rangle|$ into $\frac{\beta}{2}\nu t^2 \|y \partial_x \omega\|^2$ yields
  $$4\beta \nu t |\langle y \partial_x \omega, \partial_y \omega \rangle| \le \frac{\beta}{2}\nu t^2 \|y \partial_x \omega\|^2 + 8\beta \nu \|\partial_y \omega\|^2,$$
  which leaves $-\frac{\nu}{2}(\alpha - 16\beta)\|\nabla \omega\|^2$, not $-\frac{\nu}{2}(\alpha - 4\beta)\|\nabla \omega\|^2$. The literal $\alpha - 4\beta$ inequality `(33)` fails strictly on the chirped Gaussian mode $g(y) = e^{-y^2/2} e^{3 i y^2/2}$ at $\varepsilon = 1/40$, $\nu = 1/4$, $t = 4$.
- **Formal counterexample**:
  - `Papers.arxiv_2108_11602.erratum_I4_strip_counterexample` (both `modeChirpedGaussian` and smooth $C^\infty \cap L^2(\mathbb{T} \times \mathbb{R})$ lift `stripChirpedGaussian`)
- **Sharp repair**: Since $\alpha = \varepsilon^2$, $\beta = \varepsilon^3$, and $0 < \varepsilon < 1/36 < 1/16$, we have $\alpha - 16\beta = \varepsilon^2(1 - 16\varepsilon) > 0$, so the repaired inequality $I_4 \le -\frac{\nu}{2}(\alpha - 16\beta)\|\nabla \omega\|^2 - \frac{\beta}{2}\nu t^2 \|y \partial_x \omega\|^2 - 2\beta \nu t^2 \|\partial_{xy} \psi\|^2 \le 0$ holds with strict negativity for nonzero states (`Papers.arxiv_2108_11602.modeHypoTermI4_le_repaired` in `HypocoercivityAlgebra.lean`).

### 3. Missing factor $1/3$ in the bound on $I_5$ (Equation `(36)`, `arXiv:2108.11602`)

- **Compiled statement**: From $\|\nabla \partial_x \psi\|^2 \le \|y \partial_x \omega\|^2 + 3\|\partial_{xy} \psi\|^2$ in Equation `(35)`, Equation `(36)` asserts
  $$I_5 \le -\left(2\beta - \frac{9}{2}\gamma\right) \nu t^2 \left[\|y \partial_x \omega\|^2 + 2\|\nabla \partial_x \psi\|^2\right] \le 0.$$
- **Discrepancy**: Comparing $A + 2B$ against $A + 2C$ when $C \le A + 3B$ gives $A + 2C \le 3A + 6B = 3(A + 2B)$, so $-(A + 2B) \le -\frac{1}{3}(A + 2C)$ rather than $-(A + 2C)$. Thus the correct upper bound on $I_5$ has an extra factor of $1/3$:
  $$I_5 \le -\frac{1}{3}\left(2\beta - \frac{9}{2}\gamma\right) \nu t^2 \left[\|y \partial_x \omega\|^2 + 2\|\nabla \partial_x \psi\|^2\right] \le 0.$$
  The literal inequality `(36)` without $1/3$ fails strictly on the first-mode Gaussian at $\varepsilon = 1/100$, $\nu = 1/4$, $t = 1$.
- **Formal counterexample**:
  - `Papers.arxiv_2108_11602.erratum_I5_strip_counterexample` (both `modeGaussian` and smooth $C^\infty \cap L^2(\mathbb{T} \times \mathbb{R})$ lift `stripGaussian`)
- **Sharp repair**: Because $9\gamma < 4\beta$, the repaired factor $-\frac{1}{3}(2\beta - \frac{9}{2}\gamma)$ remains strictly negative, preserving $I_5 \le 0$ and the full Theorem 2.1 estimate (`Papers.arxiv_2108_11602.modeHypoTermI5_le_repaired` in `HypocoercivityAlgebra.lean`).

### 4. Failure of the 1D $L^2$ Poincaré inequality and unboundedness of Biot–Savart shear velocities on $\mathbb{T} \times \mathbb{R}$ (Theorems 1.2 and 4.1, Equations `(64)` and `(76)`, `arXiv:2108.11602`)

- **Compiled statement**: In Theorems 1.2 and 4.1, only initial vorticity smallness $\|\omega_{in}\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$ is stated explicitly, and in the proof Equations `(64)` and `(76)` estimate the shear velocity $u_s = \mathbb{P}_0 u$ by
  $$\|u_s(\tau + s)\|_{L^\infty}^2 \le C \|u_s(\tau + s)\|_{L^2} \|\omega_s(\tau + s)\|_{L^2} \le C \|\omega_s(\tau + s)\|_{L^2}^2 \le C \|\omega_{in}\|_{L^2}^2.$$
- **Discrepancy**: While the first step (1D shear Agmon inequality $\|u_s\|_{L^\infty}^2 \le (2\pi)^{-1} \|u_s\|_{L^2} \|\omega_s\|_{L^2}$, formalized in `Papers.arxiv_2108_11602.eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero`) is exact, the remainder fails on the unbounded strip $\mathbb{T} \times \mathbb{R}$ in three distinct ways:
  1. **No $L^2$ Poincaré inequality for shear velocities**: On the rescaled smooth $L^2(\mathbb{T} \times \mathbb{R})$ shear family $\psi_R(x, y) = -R e^{-(y/R)^2/2}$ ($R > 0$), we have $\|u_{R,1}\|_{L^2}^2 / \|\omega_R\|_{L^2}^2 = \frac{2}{3} R^2 \to \infty$ and $\|u_{R,1}\|_{L^\infty}^2 / \|\omega_R\|_{L^2}^2 \gtrsim R \to \infty$ as $R \to \infty$.
  2. **Non-uniqueness of shear velocity from $\omega$**: The vorticity system `(3)` alone does not determine $u_s$ uniquely from $\omega$: adding any constant shear stream $\psi(t, x, y) = -c y$ gives an exact solution with $\omega = 0$ and $\|u_s\|_{L^\infty} = |c|$.
  3. **No $L^2$ or $L^\infty$ shear velocity from $\omega_{\mathrm{in}} \in L^2$ alone**: Even for smooth pure-shear initial vorticity $\omega_\delta(x, y) = \delta (1 + y^2)^{-1/2} \in C^2 \cap L^2(\mathbb{T} \times \mathbb{R})$ ($\delta \ne 0$), every $C^1$ antiderivative $u_0(y)$ satisfying $u_0'(y) = -\omega_\delta(0, y)$ grows logarithmically ($\gtrsim |\delta| \log |y|$) and is neither bounded ($L^\infty$) nor $L^2(\mathbb{R})$, and no $u_s \in H^1(\mathbb{T} \times \mathbb{R})$ satisfies $\partial_y u_s = -\omega_\delta$.
- **Formal counterexamples**:
  - `Papers.arxiv_2108_11602.erratum_poincare_shear_counterexample` (arbitrarily large ratios $\|u_s\|_{L^2}^2 / \|\omega_s\|_{L^2}^2 > C$ and $\|u_s\|_{L^\infty}^2 / \|\omega_s\|_{L^2}^2 > C$ for every $C > 0$)
  - `Papers.arxiv_2108_11602.erratum_vorticity_velocity_nonunique` (exact zero-vorticity solution with arbitrary constant shear velocity $(c, 0)$)
  - `Papers.arxiv_2108_11602.erratum_biotSavart_no_bounded_shear_velocity` (smooth $L^2$ shear vorticity $\omega_\delta$ admitting no bounded or $L^2$ shear velocity $u_s$)
- **Sharp repairs**: The formalization provides complete global existence, uniqueness, classical bridges, and non-vacuity witnesses preserving the exact threshold scaling $(1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$ and enhanced dissipation rate $\nu^{1/2}$:
  1. **Global Picard existence and threshold theorems from initial $(u_{s,0}, \omega_0)$** (`exists_global_poiseuille_solution`, `unique_global_poiseuille_solution`, `eqOn_Ici_of_totalDuhamel`, `theorem_4_1`, `theorem_1_2`): under $u_{s,0} \in H^1(\mathbb{T} \times \mathbb{R})$ with $\partial_y u_{s,0} = -\mathbb{P}_0 \omega_0$ and initial smallness $\|u_{s,0}\|_{L^2} + \|\omega_0\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$, Picard continuation constructs a unique global solution satisfying `IsPoiseuilleMildEnergySolution`, `SatisfiesShearReynoldsEnergy` (with sharp constant $(2\nu)^{-1}$ in $\|u_s(t)\|_{L^2}^2 \le \|u_s(0)\|_{L^2}^2 + (2\nu)^{-1} \int_0^t \|\tilde{u}(\tau)\|_{L^\infty}^2 \|\tilde{\omega}(\tau)\|_{L^2}^2\,d\tau$), and enhanced dissipation via the IVT Reynolds-stress bootstrap (`shear_bounds_of_local_init`). When the initial shear vorticity vanishes ($\mathbb{P}_0 \omega_0 = 0$) and $u_{s,0} = 0$, `theorem_4_1_meanZero` recovers the theorem verbatim under $\|\omega_0\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$ alone.
  2. **A priori and classical-PDE threshold theorems** (`uniform_shear_of_reynolds_stress`, `apriori_enhancedDissipation_of_reynolds_stress`, `IsPoiseuilleL2Regularity`, `eq_duhamelMild_of_classical`, `isPoiseuilleMildEnergySolution_of_classical`, `theorem_4_1_classical`, `theorem_1_2_classical`): deduce the same global shear bootstrap and enhanced dissipation for any global classical `IsPoiseuillePerturbationSolution` satisfying `IsPoiseuilleL2Regularity` (or any global `IsPoiseuilleMildEnergySolution` + `SatisfiesShearReynoldsEnergy`) under $\|u_{s,0}\|_{L^2} + \|\omega_0\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$.
  3. **Non-vacuity witnesses**: `exists_nontrivial_transitionThreshold_solution` (pure-shear classical & mild solution), `exists_nontrivial_isPoiseuilleL2Regularity` (classical `IsPoiseuilleL2Regularity` witness), and `exists_nontrivial_nonShear_transitionThreshold_solution` (genuinely non-shear global solution with $\mathbb{P}_{\neq} \omega_0 \ne 0$, $\mathbb{P}_0 \omega_0 \ne 0$, and $u_{s,0} \ne 0$).
