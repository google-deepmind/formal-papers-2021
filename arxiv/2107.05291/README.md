# A Stochastic Gauss-Newton Algorithm for Regularized Semi-Discrete Optimal Transport (`arXiv:2107.05291`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *A stochastic Gauss-Newton algorithm for
regularized semi-discrete optimal transport* by Bernard Bercu, Jérémie Bigot, Sébastien Gadat,
and Emilia Siviero (`arXiv:2107.05291`, compiled source `StoGN_OTreg-revision.tex`).

## Scope

* **Axioms**: Every theorem, proposition, lemma, corollary, and counterexample in
  `Papers.arxiv_2107_05291` is proved with zero `sorry`s under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems.
* **Coverage**: All compiled mathematical definitions, propositions, lemmas, theorems, and
  corollaries in `StoGN_OTreg-revision.tex` are formalized faithfully on canonical `Mathlib`,
  `TauCeti`, and `PaperLib` carriers:
  * Primal entropic optimal transport (`def:primal`, `TauCeti.entropicTransportCost`) and
    semi-dual equivalence `W_ε(μ, ν) = -H_ε(v*)` (`primalOTCost_eq_neg_HEps_minimizer`).
  * Gradient/Hessian calculus, convexity, coercivity, and unique minimizer `v* ∈ ⟨v_J⟩^⊥`
    (Section 5).
  * Sherman–Morrison–Woodbury lemma (`lem:SMW`), SGN fast recursive inverse, and SN pseudoinverse
    recursion (`prop:rec_inv_Sn`, Appendix A.2).
  * Generalized self-concordance, local convexity (`lem:LocalConvexity`), Lipschitz continuity of
    `G_ε` (`lem:LipGv`), and repaired keystone property (`prop:keystone`, `\eqref{ineq:eiglower}`).
  * Almost sure convergence of `V̂_n`, `S̄_n`, and `Ŵ_n` (Theorem `theo:asconvVn`, Corollary
    `cor:convWnas`).
  * Almost sure convergence rates for `V̂_n`, `S̄_n`, and the projected inverse `P_J S̄_n⁻¹ P_J`
    (Theorem `theo:asrates`).
  * Asymptotic normality of `V̂_n` and `Ŵ_n`, Lyapunov equation `\eqref{eq:Lyap}`, and stability
    condition `\eqref{eq:stabcond}` (Theorem `theo:anVn`, Section 3.3).
  * Kurdyka–Łojasiewicz inequality (`prop:KL`), Lyapunov norm bound (`prop:boundu`), conditional
    Lyapunov contraction (`prop:Phip`), repaired `\eqref{eq:UBmax2}`, and non-asymptotic rates
    for `V̂_n`, `S̄_n`, and `Ŵ_n` (Theorem `theo:rates-nonasymp`, Sections 3.4 & 6.4) under the
    repaired Lyapunov initialization integrability condition `E[Φ(G_*^{1/2} V₀)] < ∞` (which holds
    for any deterministic or a.e.-bounded `V₀` by `integrable_lyapPhi_of_norm_le`).
  * Verified source discrepancies: eleven compiling genuine-domain counterexample theorems
    (covering all seven discrepancy sections, paired with sharp repaired statements used across all
    downstream proofs) are proved under standard Lean axioms in `Errata.lean` and `ErrataRates.lean`
    and documented in [Formalization Notes](#formalization-notes).
* **Numerical experiments**: Section 4.3 (`sec:num`, Figures 1–12) consists purely of empirical
  simulations and plots comparing Sinkhorn, SGD, SN, SGN, and ADAM and contains no formal
  mathematical theorems.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv_2107_05291.lean`](Papers/arxiv_2107_05291/) | Root umbrella re-exporting all 21 modules below |
| [`Defs.lean`](Papers/arxiv_2107_05291/Defs.lean) | Core definitions: `primalOTCost` (`def:primal`), `hEps`/`HEps` (`\eqref{Defh}`, `\eqref{DefH}`), `vJ`, `vJOrth`, `projJ`, `sgnV`/`sgnS`/`sgnSBar`/`sgnW`, `snS`/`snH`, `gradCov`, `gammaMatrix`, `sgnAsympCov`, `hTilde`, `lyapPhi` |
| [`ObjectiveCalculus.lean`](Papers/arxiv_2107_05291/ObjectiveCalculus.lean) | Section 5.1–5.2: `hasGradientAt_hEps`, `hasFDerivAt_gradhEps`, `hasGradientAt_HEps`, `hasFDerivAt_gradHEps`, `rank_hessHEps`, `strictConvexOn_HEps_vJOrth`, `existsUnique_minimizer_HEps_vJOrth`, `HEps_sub_min_le`, `primalOTCost_eq_neg_HEps_minimizer` |
| [`MatrixRecursions.lean`](Papers/arxiv_2107_05291/MatrixRecursions.lean) | Section 4.1 & Appendix A.2: Moore–Penrose pseudoinverse identities, `smw_formula` (`lem:SMW`), `sgnSHalf_inv_eq`, `sgnS_succ_inv_eq`, `snH_succ_covariancePseudoInverse_eq` and repaired `snH_succ_covariancePseudoInverse_eq_sub` (`prop:rec_inv_Sn`) |
| [`RegMatrixBounds.lean`](Papers/arxiv_2107_05291/RegMatrixBounds.lean) | Section 6.2 & Appendix B: exact `sgnRegMatrix_mul_J`, integral bounds, `eigMax_sgnS_inv_le_sharp`/`eigMax_sgnS_inv_le`, `eigMin_sgnS_inv_ge_sharp`/`eigMin_sgnS_inv_ge`, `frobenius_norm_inv_smul_sgnRegMatrix_le` |
| [`SelfConcordance.lean`](Papers/arxiv_2107_05291/SelfConcordance.lean) | Section 5.3, Section 6.1, & Appendix A.1: generalized self-concordance, `localStrongConvexity_HEps` (`lem:LocalConvexity`), repaired `norm_gradHEps_sub_hessHEps_le`, `gradCov_sub_loewner_le` (`lem:LipGv`), repaired `gradCov_le_hessHEps_of_max_nu_le` and `one_le_orthLambdaMin_gammaMatrix_at_minimizer` (`prop:keystone`) |
| [`StochasticAdaptedness.lean`](Papers/arxiv_2107_05291/StochasticAdaptedness.lean) | Section 6.2: measurability, conditional disintegration `condExp_comp_of_indep`, adaptedness of `sgnV`/`sgnS`, `L¹` integrability, `isAlmostSupermartingale_HEps_sgnV` |
| [`AlmostSureConvergence.lean`](Papers/arxiv_2107_05291/AlmostSureConvergence.lean) | Section 3.1 & 6.2: `sgn_almostSureConvergence` (`theo:asconvVn`), `ae_tendsto_sgnW_of_integrable` & `ae_tendsto_sgnW` (`cor:convWnas`) |
| [`ProjectedInverse.lean`](Papers/arxiv_2107_05291/ProjectedInverse.lean) | Section 6.3: Schur resolvent identity `proj_inv_sub_pinv_eq`, pathwise martingale concentration `ae_norm_sum_range_euclidean_le_sqrt_mul_log`, `frobenius_norm_schurProjMat_sub_gradCov_le`, `ae_tendsto_proj_sgnSBar_inv` |
| [`AlmostSureIterateRate.lean`](Papers/arxiv_2107_05291/AlmostSureIterateRate.lean) | Section 6.3: iterate rate `‖V̂_n - v*‖² = O(log n / n)` a.s. (`\eqref{eq:asrateVn}`) |
| [`AlmostSureRates.lean`](Papers/arxiv_2107_05291/AlmostSureRates.lean) | Section 3.2 & 6.3: `sgn_almostSureRates_of_half_lt_gamma` and `sgn_almostSureRates` (`theo:asrates`, `\eqref{eq:asrateVn}`, `\eqref{eq:asrateSnSGN}`, repaired projected `\eqref{eq:asrateinvSnSGN}`) |
| [`AsymptoticSpectral.lean`](Papers/arxiv_2107_05291/AsymptoticSpectral.lean) | Section 6.3–6.4: spectral bounds, matrix product contractions, Lyapunov equation `lyapunov_sgnAsympCov`, stability `half_projJ_le_gammaMatrix` |
| [`AsymptoticLinearization.lean`](Papers/arxiv_2107_05291/AsymptoticLinearization.lean) | Section 6.3: linearized SGN recursion and remainder control |
| [`AsymptoticPerturbation.lean`](Papers/arxiv_2107_05291/AsymptoticPerturbation.lean) | Section 6.3: Slutsky perturbation reduction to the principal martingale array |
| [`AsymptoticNormalityV.lean`](Papers/arxiv_2107_05291/AsymptoticNormalityV.lean) | Section 3.3 & 6.3: martingale Lindeberg CLT for `√n (V̂_n - v*)` (`\eqref{eq:anVn}`) |
| [`AsymptoticNormality.lean`](Papers/arxiv_2107_05291/AsymptoticNormality.lean) | Section 3.3 & 6.3: `tendstoInDistribution_sqrt_mul_sgnW_sub` (`\eqref{eq:anWn}`), `sgn_asymptoticNormality_of_half_lt_gamma`, `sgn_asymptoticNormality` (`theo:anVn`), `sgn_lyapunov_equation` (`\eqref{eq:Lyap}`), `sgn_stability_condition` (`\eqref{eq:stabcond}`) |
| [`KLInequality.lean`](Papers/arxiv_2107_05291/KLInequality.lean) | Section 6.4.1: `hTilde` calculus, local strong convexity, `kl_inequality_of_one_le_gamma` and `kl_inequality_general` (`prop:KL`) |
| [`LyapunovStep.lean`](Papers/arxiv_2107_05291/LyapunovStep.lean) | Section 6.4.2–6.4.3 & Appendix B: `lyapPhi` gradient/Hessian bounds, `norm_sub_uStar_sq_le_lyapPhi` (`prop:boundu`), `integrable_lyapPhi_of_norm_le`, `condExp_lyapPhi_sgnV_succ_le_proj` & `condExp_lyapPhi_sgnV_succ_le` (`prop:Phip`) |
| [`NonAsymptoticPreconditioner.lean`](Papers/arxiv_2107_05291/NonAsymptoticPreconditioner.lean) | Section 6.4.3: discrete recursions (`rpow_recursion_bound`), preliminary iterate rate, `sgnSigmaBar_mse_rate`, and `sgnSBar_mse_rate` (`\eqref{eq:nonasymp1}` part 2) |
| [`NonAsymptoticRates.lean`](Papers/arxiv_2107_05291/NonAsymptoticRates.lean) | Section 3.4 & 6.4.3: repaired `\eqref{eq:UBmax2}` (`exists_integral_eigMax_proj_sgnSBar_inv_sq_le`), `integral_lyapPhi_sgnV_le_rpow` (`\eqref{eq:ratephifast}`), `sgnV_mse_rate` (`\eqref{eq:nonasymp1}` part 1), `sgn_nonAsymptoticRates_basic` (`\eqref{eq:nonasymp1}`–`\eqref{eq:nonasymp2}`), `sgn_nonAsymptoticRates` (`theo:rates-nonasymp`) |
| [`Errata.lean`](Papers/arxiv_2107_05291/Errata.lean) | Compiling genuine-domain counterexamples for Sections 1–5 of [Formalization Notes](#formalization-notes) |
| [`ErrataRates.lean`](Papers/arxiv_2107_05291/ErrataRates.lean) | Compiling genuine-domain counterexamples for Sections 6–7 of [Formalization Notes](#formalization-notes) (`counterexample_nonAsymptoticRates_L2_init`, `counterexample_KL_choicem`) |

## Source & Attribution

- **Title**: *A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
- **Author(s)**: Bernard Bercu, Jérémie Bigot, Sébastien Gadat, Emilia Siviero
- **Copyright**: Copyright © 2021 Bernard Bercu, Jérémie Bigot, Sébastien Gadat, Emilia Siviero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05291 (`arXiv:2107.05291v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Bernard Bercu, Jérémie Bigot, Sébastien Gadat, Emilia Siviero,
*A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*,
`arXiv:2107.05291` (compiled source `StoGN_OTreg-revision.tex`).

Every discrepancy below was verified on the literal compiled source under all standing
assumptions of the paper. Every statement-level discrepancy (Sections 1–7.1) is accompanied by a
compiling, genuine-domain counterexample proved under standard Lean axioms in
`Papers/arxiv_2107_05291/Errata.lean` or `Papers/arxiv_2107_05291/ErrataRates.lean`, together with
the sharp repaired statement proved in the main formalization (Section 7.2 additionally notes two
minor arithmetic typos in intermediate proof lines that do not affect any theorem statement). All
downstream theorems (Theorems `theo:asconvVn`, `theo:asrates`, `theo:anVn`, `theo:rates-nonasymp`,
and Corollary `cor:convWnas`) are proved in full on the sharp repaired statements/hypotheses.

---

### 1. Hessian Lower Bound `\eqref{eq:boundlambdamin}`, Keystone Proposition `prop:keystone` (`\eqref{eq:condeps}`–`\eqref{ineqGH}`), and Uniform-Weight Remark

* **Source location**: `StoGN_OTreg-revision.tex:428-448` (`prop:keystone`, `\eqref{eq:condeps}`,
  `\eqref{ineqGH}`, `\eqref{ineq:eiglower}`, and the remark on uniform weights at line 442),
  `StoGN_OTreg-revision.tex:1081` (`\eqref{eq:boundlambdamin}`).
* **Discrepancy**:
  1. `\eqref{eq:boundlambdamin}` asserts
     $\lambda_{\min}^{\langle \mathbf{v}_J \rangle^\perp}(\nabla^2 H_\varepsilon(v^*)) \ge \min(\nu)/\varepsilon$,
     dropping the nonnegative off-diagonal term $-\mathbb{E}[\pi(X, v^*) \pi(X, v^*)^T]$ from
     $\nabla^2 H_\varepsilon(v^*) = \varepsilon^{-1}(\mathrm{diag}(\nu) - \mathbb{E}[\pi(X, v^*)\pi(X, v^*)^T])$
     (which subtracts a positive semidefinite matrix, so dropping it gives an upper bound rather
     than a lower bound).
  2. Proposition `prop:keystone` uses `\eqref{eq:boundlambdamin}` to claim that
     $\varepsilon \le \min(\nu)/(\max(\nu) - \min(\nu))$ implies
     $G_\varepsilon(v^*) \le \nabla^2 H_\varepsilon(v^*)$ and
     $1 \le \lambda_{\min}^{\langle \mathbf{v}_J \rangle^\perp}(\Gamma_\varepsilon(v^*))$,
     and line 442 remarks that uniform weights $\nu_j = 1/J$ require no restriction on $\varepsilon$.
     In reality, at $v^*$ one has the exact identity
     $G_\varepsilon(v^*) = \mathbb{E}[\pi\pi^T] - \nu\nu^T$ and
     $\nabla^2 H_\varepsilon(v^*) = \varepsilon^{-1}(\mathrm{diag}(\nu) - \mathbb{E}[\pi\pi^T])$,
     so $G_\varepsilon(v^*) \le \nabla^2 H_\varepsilon(v^*)$ holds iff
     $(1 + \varepsilon)\mathbb{E}[\pi\pi^T] \le \mathrm{diag}(\nu) + \varepsilon \nu\nu^T$,
     which fails even for uniform $\nu$ when the off-diagonal cost is large enough relative to
     $\varepsilon$.
* **Formalized counterexamples**:
  * `Papers.arxiv_2107_05291.counterexample_boundlambdamin_and_keystone`: explicit 2-point
    distribution with $\nu = (1/3, 2/3)$, $\varepsilon = 1 \le \min(\nu)/(\max(\nu) - \min(\nu)) = 1$,
    $c \ge 0$ integrable, unique minimizer $v^* = 0 \in \langle \mathbf{v}_2 \rangle^\perp$,
    and $\lambda_{\min}^\perp(G_\varepsilon(v^*)) = 1/4 > 0$, yet
    $\lambda_{\min}^\perp(\nabla^2 H_\varepsilon(v^*)) = 7/36 < 1/3 = \min(\nu)/\varepsilon$,
    $G_\varepsilon(v^*) \not\le \nabla^2 H_\varepsilon(v^*)$, and
    $\lambda_{\min}^\perp(\Gamma_\varepsilon(v^*)) = 7/9 < 1$.
  * `Papers.arxiv_2107_05291.counterexample_keystone_uniform`: explicit 2-point distribution
    with uniform weights $\nu = (1/2, 1/2)$, $\varepsilon = 1$, and $c(x, j) = \mathbf{1}_{x \ne j}\log 9$
    satisfying all standing assumptions yet violating $G_\varepsilon(v^*) \le \nabla^2 H_\varepsilon(v^*)$
    and $1 \le \lambda_{\min}^\perp(\Gamma_\varepsilon(v^*))$.
* **Sharp repair**:
  * `Papers.arxiv_2107_05291.gradCov_le_hessHEps_of_max_nu_le` and
    `Papers.arxiv_2107_05291.one_le_orthLambdaMin_gammaMatrix_at_minimizer`:
    under $\max(\nu) \le (1 + \varepsilon)\lambda_{\min}^\perp(\nabla^2 H_\varepsilon(v^*))$
    (and likewise under `\eqref{eq:condeps}` whenever `\eqref{eq:boundlambdamin}` holds,
    `Papers.arxiv_2107_05291.gradCov_le_hessHEps_of_condeps`), one obtains
    $G_\varepsilon(v^*) \le \nabla^2 H_\varepsilon(v^*)$ and
    $1 \le \lambda_{\min}^\perp(\Gamma_\varepsilon(v^*))$.
  * Theorems `theo:asconvVn`, `cor:convWnas`, and `theo:rates-nonasymp` do not require
    `prop:keystone` at all; Theorems `theo:asrates` and `theo:anVn` are proved both under the
    sharp spectral threshold $1/2 < \lambda_{\min}^\perp(\Gamma_\varepsilon(v^*))$
    (`sgn_almostSureRates_of_half_lt_gamma`, `sgn_asymptoticNormality_of_half_lt_gamma`) and
    under the repaired keystone condition `max(ν) ≤ (1 + ε) orthLambdaMin (∇² H_ε(v*))`
    (`sgn_almostSureRates`, `sgn_asymptoticNormality`).

---

### 2. Unprojected Inverse Bounds `\eqref{eq:asrateinvSnSGN}` and `\eqref{eq:UBmax2}`

* **Source location**: `StoGN_OTreg-revision.tex:501-503` (`\eqref{eq:asrateinvSnSGN}` in Theorem
  `theo:asrates`), `StoGN_OTreg-revision.tex:2018-2034` (`\eqref{eq:UBmax2}` in the proof of
  Theorem `theo:rates-nonasymp`).
* **Discrepancy**:
  Because every stochastic gradient satisfies $\langle \nabla_v h_\varepsilon(x, v), \mathbf{v}_J \rangle = 0$,
  the quadratic form along the null direction $\mathbf{v}_J$ of $G_\varepsilon(v^*)$ comes
  solely from the regularization term:
  $\mathbf{v}_J^T \overline{S}_n \mathbf{v}_J = n^{-1} + n^{-1}\mathbf{v}_J^T R_n \mathbf{v}_J = O(n^{-\beta})$.
  By the Cauchy–Schwarz inequality for $\overline{S}_n > 0$,
  $\mathbf{v}_J^T \overline{S}_n^{-1} \mathbf{v}_J \ge (\mathbf{v}_J^T \overline{S}_n \mathbf{v}_J)^{-1} \ge c n^\beta \to +\infty$
  deterministically. Consequently:
  1. $\lambda_{\max}(\overline{S}_n^{-1}) \to +\infty$ everywhere and
     $\mathbb{E}[\lambda_{\max}(\overline{S}_n^{-1})^2] \to +\infty$, refuting `\eqref{eq:UBmax2}`.
  2. Since $G_\varepsilon^-(v^*)\mathbf{v}_J = 0$,
     $\|\overline{S}_n^{-1} - G_\varepsilon^-(v^*)\|_F \ge \mathbf{v}_J^T \overline{S}_n^{-1} \mathbf{v}_J \to +\infty$,
     refuting the unprojected inverse rate `\eqref{eq:asrateinvSnSGN}`.
  The error in the proof is the unprojected resolvent identity
  $\overline{S}_n^{-1} - G_*^- = G_*^-(G_* - \overline{S}_n)\overline{S}_n^{-1}$, which fails
  along $\mathbf{v}_J$ because $G_*^- G_* = P_J \ne I_J$.
* **Formalized counterexamples**:
  * `Papers.arxiv_2107_05291.counterexample_UBmax2`
  * `Papers.arxiv_2107_05291.counterexample_asrateinvSnSGN`
  * `Papers.arxiv_2107_05291.counterexample_asrateinvSnSGN_and_UBmax2_iid` (explicit joint
    satisfiability witness on the i.i.d. product space $\Omega = \mathbb{N} \to \mathrm{Fin}\,2$,
    including `V₀ ω ∈ vJOrth 2` and `MemLp V₀ 2 μProb`).
* **Sharp repair**:
  Because every SGN step projects onto $\langle \mathbf{v}_J \rangle^\perp$ and multiplies
  gradients lying in $\langle \mathbf{v}_J \rangle^\perp$, only the projected inverse
  $P_J \overline{S}_n^{-1} P_J$ enters the algorithm. Using the exact Schur-complement resolvent
  identity `Papers.arxiv_2107_05291.proj_inv_sub_pinv_eq`:
  * `Papers.arxiv_2107_05291.ae_frobenius_norm_proj_sgnSBar_inv_sub_le_of_half_lt_gamma` and
    `Papers.arxiv_2107_05291.sgn_almostSureRates` prove
    $\|P_J \overline{S}_n^{-1} P_J - G_\varepsilon^-(v^*)\|_F = \mathcal{O}(n^{-\beta})$ a.s.
  * `Papers.arxiv_2107_05291.exists_integral_eigMax_proj_sgnSBar_inv_sq_le` proves
    $\sup_{n \ge 1} \mathbb{E}[\lambda_{\max}(P_J \overline{S}_n^{-1} P_J)^2] < \infty$, which
    yields the exact claimed non-asymptotic rates of Theorem `theo:rates-nonasymp`
    (`Papers.arxiv_2107_05291.sgn_nonAsymptoticRates`).

---

### 3. Gradient Linearization Constant in `\eqref{eq:lingrad1}`

* **Source location**: `StoGN_OTreg-revision.tex:1115-1116` (`\eqref{eq:lingrad1}`).
* **Discrepancy**:
  Equation `\eqref{eq:lingrad1}` states
  $\|\nabla H_\varepsilon(v) - \nabla^2 H_\varepsilon(v^*)(v - v^*)\| \le 2 s_\varepsilon \|v - v^*\|^2$
  with $s_\varepsilon = \sqrt{2}/\varepsilon$ (order $\varepsilon^{-1}$). Differentiating
  $\nabla^2 H_\varepsilon$ introduces a second factor of $\varepsilon^{-1}$ from the third
  derivative of $h_\varepsilon$, so the sharp Lipschitz constant of $\nabla^2 H_\varepsilon$ scales
  as $\varepsilon^{-2}$ rather than $\varepsilon^{-1}$.
* **Formalized counterexample**:
  * `Papers.arxiv_2107_05291.counterexample_lingrad1`: scaling $c = \tfrac{1}{200} c_0$,
    $\varepsilon = \tfrac{1}{200}$, $v = \tfrac{1}{200} w_0$ satisfies all standing assumptions
    and $G_\varepsilon(v^*) \le \nabla^2 H_\varepsilon(v^*)$ while violating
    $\|\nabla H_\varepsilon(v) - \nabla^2 H_\varepsilon(v^*)(v - v^*)\| \le (2\sqrt{2}/\varepsilon)\|v - v^*\|^2$.
* **Sharp repair**:
  * `Papers.arxiv_2107_05291.norm_gradHEps_sub_hessHEps_le` and
    `Papers.arxiv_2107_05291.norm_gradHEps_sub_hessHEps_le_of_eq_zero` establish the sharp
    order-$\varepsilon^{-2}$ bound
    $\|\nabla H_\varepsilon(v) - \nabla^2 H_\varepsilon(v^*)(v - v^*)\| \le (\sqrt{2}/\varepsilon^2)\|v - v^*\|^2$,
    which suffices for all downstream convergence-rate and CLT proofs.

---

### 4. Missing Projection in Stochastic Newton Recursion `\eqref{eq:rec_inv_Sn2}`

* **Source location**: `StoGN_OTreg-revision.tex:2215-2216` (`\eqref{eq:rec_inv_Sn2}` in
  Proposition `prop:rec_inv_Sn`).
* **Discrepancy**:
  While `\eqref{eq:rec_inv_Sn}` is exact (`Papers.arxiv_2107_05291.snH_succ_covariancePseudoInverse_eq`),
  the second formula `\eqref{eq:rec_inv_Sn2}` omits the orthogonal projections $P_J \cdot P_J$
  around $\varepsilon\,\mathrm{diag}(\pi_n^{-1})$ inside the inverted matrix
  $\mathbb{H}_{n-1}^- + \varepsilon\,\mathrm{diag}(\pi_n^{-1})$. Without those projections,
  $\mathbb{H}_{n-1}^- \mathbf{v}_J = 0$ whereas $\mathrm{diag}(\pi_n^{-1}) \mathbf{v}_J$ has a
  nontrivial component in $\langle \mathbf{v}_J \rangle^\perp$, creating a spurious Schur-complement
  coupling that changes the matrix on $\langle \mathbf{v}_J \rangle^\perp$.
* **Formalized counterexample**:
  * `Papers.arxiv_2107_05291.counterexample_rec_inv_Sn2`: at $J = 2$, $n = 1$, $\varepsilon = 1$,
    the unprojected formula yields $(2/3) P_2 \ne (9/13) P_2 = \mathbb{H}_1^-$.
* **Sharp repair**:
  * `Papers.arxiv_2107_05291.snH_succ_covariancePseudoInverse_eq_sub` proves the exact projected
    recursion on $\langle \mathbf{v}_J \rangle^\perp$ with
    $\bigl(\mathbb{H}_{n-1}^- + \varepsilon P_J \mathrm{diag}(\pi_n^{-1}) P_J\bigr)^-$.

---

### 5. Regularization Matrix Decomposition `\eqref{eq:DecRn}` and Sharp Spectral Lower Bound `\eqref{eq:boundlambda_SnSGN_min}`

* **Source location**: `StoGN_OTreg-revision.tex:1264-1267` (`\eqref{eq:DecRn}`),
  `StoGN_OTreg-revision.tex:2356-2357` (`\eqref{eq:boundlambda_SnSGN_min}`).
* **Discrepancy**:
  1. In `\eqref{eq:DecRn}`, the index $\lfloor k / J \rfloor$ shifts by $1$ at multiples of $J$:
     for $k = mJ$ (the last element of block $m$, with $\ell_k = J$),
     $1 + \lfloor k / J \rfloor = m + 1$, whereas for $k = (m - 1)J + j$ with $1 \le j < J$,
     $1 + \lfloor k / J \rfloor = m$. Thus $R_{pJ}$ is not a scalar multiple of $\mathrm{diag}(\nu)$:
     its $J$-th diagonal entry uses $(m + 1)^{-\beta}$ instead of $m^{-\beta}$.
  2. In `\eqref{eq:boundlambda_SnSGN_min}`, the first inequality both omits the $+1$ shift from
     the integral bound $\sum_{m=1}^{p+1} m^{-\beta} \le (1-\beta)^{-1}((n/J + 1)^{1-\beta} - \beta)$
     (writing $(n/J)^{1-\beta}$ in the denominator) and drops the $(1 - \beta)$ factor in the
     numerator; this fails for small $n$ and large $\gamma$, although the second inequality
     $\lambda_{\min}(S_n^{-1}) \ge (1 + (4 + 2\gamma\max(\nu)) n)^{-1}$ remains true for all $n \ge 1$.
* **Formalized counterexamples**:
  * `Papers.arxiv_2107_05291.counterexample_DecRn`: at $J = 2, p = 1, n = 2, \beta = 1/4$,
    the $(1, 1)$ entry of $R_2$ is strictly smaller than the formula in `\eqref{eq:DecRn}` since
    $2^{-1/4} < 1$.
  * `Papers.arxiv_2107_05291.counterexample_boundlambda_SnSGN_min`: at
    $J = 2, n = 4, \gamma = 1000, \beta = 2/5$, the first inequality of
    `\eqref{eq:boundlambda_SnSGN_min}` fails.
* **Sharp repair**:
  * `Papers.arxiv_2107_05291.sgnRegMatrix_mul_J` proves the exact entrywise formula for $R_{pJ}$,
    `Papers.arxiv_2107_05291.eigMin_sgnS_inv_ge_sharp` proves the sharp lower bound with
    numerator $(1 - \beta)$ and $(n / J + 1)^{1-\beta}$, and
    `Papers.arxiv_2107_05291.eigMin_sgnS_inv_ge` proves the exact second inequality of
    `\eqref{eq:boundlambda_SnSGN_min}`.

---

### 6. Missing Exponential-Moment Condition on Initial Iterate $\widehat{V}_0$ in Proposition `prop:Phip` and Theorem `theo:rates-nonasymp`

* **Source location**: `StoGN_OTreg-revision.tex:408` (standing assumption
  $\widehat{V}_0 \in L^2 \cap \langle \mathbf{v}_J \rangle^\perp$),
  `StoGN_OTreg-revision.tex:599-617` (Theorem `theo:rates-nonasymp`, `\eqref{eq:nonasymp1}`),
  `StoGN_OTreg-revision.tex:1892-1896` (Proposition `prop:Phip`, `\eqref{eq:Phipi}`),
  `StoGN_OTreg-revision.tex:1909-1912` (`\eqref{eq:ratephifast}`).
* **Discrepancy**:
  The paper assumes only that the random initial point $\widehat{V}_0$ is square-integrable
  (`MemLp V₀ 2 μProb`), yet Proposition `prop:Phip` takes the conditional expectation of
  $\Phi(\widehat{U}_n) = \widetilde{H}_\varepsilon(\widehat{U}_n)\exp(\widetilde{H}_\varepsilon(\widehat{U}_n))$
  (which grows exponentially in $\|\widehat{V}_0\|$), and Theorem `theo:rates-nonasymp` claims
  $\mathbb{E}[\|\widehat{V}_n - v^*\|^2] \le c_\varepsilon / n^{1 - \alpha}$ for all $n \ge 1$.
  Because every SGN update satisfies $\|\nabla h_\varepsilon\| \le 2$ and
  $\lambda_{\max}(S_k^{-1}) \le 1$, deterministically
  $\|\widehat{V}_n(\omega) - \widehat{V}_0(\omega)\| \le 2 n^2$ for $\alpha \in (0, 1/2)$.
  For a heavy-tailed square-integrable initialization $\widehat{V}_0 \in L^2 \cap \langle \mathbf{v}_J \rangle^\perp$,
  the event $\{\|\widehat{V}_0\| \ge 4 n^2\}$ keeps $\|\widehat{V}_n - v^*\| \ge \tfrac{1}{2}\|\widehat{V}_0\|$,
  yielding $\mathbb{E}[\Phi(G_*^{1/2}\widehat{V}_0)] = +\infty$ and
  $\mathbb{E}[\|\widehat{V}_n - v^*\|^2] = \Omega((\log(n + 2))^{-2})$, refuting both
  integrability in `prop:Phip` and literal `\eqref{eq:nonasymp1}` in Theorem `theo:rates-nonasymp`.
* **Formalized counterexample**:
  * `Papers.arxiv_2107_05291.counterexample_nonAsymptoticRates_L2_init` (in `ErrataRates.lean`):
    on the i.i.d. product space $\Omega = \mathbb{N} \times (\mathbb{N} \to \mathrm{Fin}\,2)$ with
    filtration $\mathcal{F}$, $\mu = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1$,
    $\nu = (1/2, 1/2)$, $c(x, j) = \mathbf{1}_{x \ne j}\log 2$, $\varepsilon = 1$, $v^* = 0$,
    $\alpha = 1/4$, $\beta = 1/16$, $\gamma = 1$, and independent $\widehat{V}_0 \in L^2 \cap \langle \mathbf{v}_2 \rangle^\perp$
    assigning mass $q_m = ((m+1)(m+2) 4^{m+1})^{-1}$ to $2^{m+1}(1, -1)$, all standing and local
    hypotheses of Theorem `theo:rates-nonasymp` hold (including `MemLp V₀ 2 μProb`,
    `0 < orthLambdaMin G_*`, and `G_* ≤ H_*`), while both
    `¬ Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar) (G_*^{1/2} (V₀ ω))) μProb` and
    `¬ ∃ c_ε > 0, ∀ n ≥ 1, ∫ ω, ‖V̂_n(ω) - v*‖² ∂μProb ≤ c_ε / n^(1 - α)` hold.
* **Sharp repair**:
  * Adding the natural Lyapunov integrability hypothesis
    `hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar) ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb`
    (which holds automatically for any deterministic or a.e.-bounded initialization by
    `Papers.arxiv_2107_05291.integrable_lyapPhi_of_norm_le`) yields full proofs of Proposition
    `prop:Phip` (`condExp_lyapPhi_sgnV_succ_le`, `condExp_lyapPhi_sgnV_succ_le_of_one_le_gamma`)
    and Theorem `theo:rates-nonasymp` (`sgn_nonAsymptoticRates_basic`, `sgn_nonAsymptoticRates`).

---

### 7. Explicit KL Constant `\eqref{eq:choicem}` and Minor Proof-Step Arithmetic Constants in Section 6.4

* **Source location**: `StoGN_OTreg-revision.tex:1800-1809` (`prop:KL`, `\eqref{eq:choicem}`),
  `StoGN_OTreg-revision.tex:1986-1987` and `StoGN_OTreg-revision.tex:2088`.
* **Discrepancy**:
  1. The explicit formula `\eqref{eq:choicem}`
     ($m_\varepsilon = \varepsilon \lambda_{\min}^\perp(G_\varepsilon(v^*))\min(1, \varepsilon/4)$)
     in Proposition `prop:KL` depends on the unproved Hessian lower bound `\eqref{eq:boundlambdamin}`
     via `prop:keystone`. Under `\eqref{eq:condeps}` alone (including uniform weights
     $\nu = (1/2, 1/2)$), `\eqref{eq:choicem}` fails.
  2. Two minor arithmetic constants appear in intermediate proof lines without affecting any
     theorem statement: at `StoGN_OTreg-revision.tex:1987`, $2 \times 4^2 + 2 \times 4 = 40$ is
     written for $2\|\nabla h_\varepsilon \nabla h_\varepsilon^T\|_F^2 + 2\|\overline{\Sigma}_n\|_F^2$
     instead of $2 \times 4^2 + 2 \times 4^2 = 64$, and at line 2088, $4\mathbb{E}[\|\hat{V}_{k-1}-v^*\|^2]$
     is written instead of $2 \cdot (2\|\hat{V}_{k-1}-v^*\|)^2 = 8\mathbb{E}[\|\hat{V}_{k-1}-v^*\|^2]$.
* **Formalized counterexample**:
  * `Papers.arxiv_2107_05291.counterexample_KL_choicem` (in `ErrataRates.lean`): on the 2-point
    uniform-weight model $\nu = (1/2, 1/2)$, $\varepsilon = 4$, $c(x, j) = \mathbf{1}_{x \ne j}\cdot 4\log 9$,
    $v^* = 0$, all standing assumptions and uniform-weight `\eqref{eq:condeps}` hold with
    $m_\varepsilon = \varepsilon \lambda_{\min}^\perp(G_*) \min(1, \varepsilon/4) = 32/25$, whereas
    at $u = G_*^{1/2}(4\log 2, -4\log 2) \in \langle \mathbf{v}_2 \rangle^\perp \setminus \{u^*\}$
    one has $\|\nabla \widetilde{H}_\varepsilon(u)\|^2 + \|\nabla \widetilde{H}_\varepsilon(u)\|^2/\widetilde{H}_\varepsilon(u) < 1/2 < 32/25$.
* **Sharp repair**:
  * The qualitative existence statement of Proposition `prop:KL`
    (`Papers.arxiv_2107_05291.kl_inequality_general`) holds unconditionally under
    $\lambda_{\min}^\perp(G_\varepsilon(v^*)) > 0$, and the explicit-constant version
    (`Papers.arxiv_2107_05291.kl_inequality_of_one_le_gamma` and
    `Papers.arxiv_2107_05291.kl_inequality_at_minimizer`) holds whenever
    $1 \le \lambda_{\min}^\perp(\Gamma_\varepsilon(v^*))$ (in particular under the repaired keystone
    condition $\max(\nu) \le (1 + \varepsilon)\lambda_{\min}^\perp(\nabla^2 H_\varepsilon(v^*))$).
  * `NonAsymptoticPreconditioner.lean` and `NonAsymptoticRates.lean` use the exact intermediate
    constants `64` and `8` without altering any theorem statement.
