# Formalization of `arXiv:2102.00768v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mohamed Ali Hamza and Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat Equation*, proving all compiled results of the paper — including Theorem 1 (existence of a similarity-variable Lyapunov functional), Theorem 2 (sharp Type I blow-up rate and absence of Type II blow-up), all intermediate Section 2–3 lemmas, propositions, and corollaries, the ODE comparison lower bound (Remark 1.2), and all Appendix A–C estimates — under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms.

## Formalization Notes

Source: Mohamed Ali Hamza and Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat Equation*, `arXiv:2102.00768v2` (`main.tex`, published in *Archive for Rational Mechanics and Analysis*, 2022, DOI `10.1007/s00205-022-01760-w`).

All counterexample and repair theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Leading constant $\kappa_a$ in the ODE blow-up asymptotic (Eq. (1.9), `main.tex:370`)

- **Compiled statement (`main.tex:369-371`)**: For the solution $v_T$ of the associated ODE $v_T'(t) = |v_T(t)|^{p-1} v_T(t) \log^a(v_T^2(t) + 2)$ with $v_T(T) = \infty$, Eq. (1.9) prints
  $$v_T(t) \sim \kappa_a \psi_T(t) \quad \text{as } t \to T, \qquad \kappa_a = \left(\frac{2^a}{(p - 1)^{1 - a}}\right)^{\frac{1}{p - 1}}.$$
- **Note**: Integrating $v^{-p} \log^{-a}(2 + v^2) \sim 2^{-a} v^{-p} (\log v)^{-a}$ from $v_T(t)$ to $+\infty$ gives $\frac{2^{-a}}{p - 1} v_T(t)^{-(p - 1)} (\log v_T(t))^{-a} \sim T - t$. Since $\log v_T(t) \sim \frac{1}{p - 1}(-\log(T - t))$, solving for $v_T(t)$ yields $2^{-a}$ rather than $2^a$ in the numerator. For every $p > 1$, $a \ne 0$, and $T > 0$, the ratio of $v_T(t)$ to the printed expression converges to $2^{-2a/(p-1)} \ne 1$.
- **Formal counterexamples**:
  - `Papers.arxiv_2102_00768.not_tendsto_odeBlowUpSol_div_printed_odeKappa` (all $p > 1$, $a \ne 0$, $T > 0$);
  - `Papers.arxiv_2102_00768.not_tendsto_odeBlowUpSol_div_printed_odeKappa_two_one` (concrete instance $p = 2, a = 1, T = 1$).
- **Formal repair**: `Papers.arxiv_2102_00768.odeKappa` defines $\kappa_a = \big(2^{-a} / (p - 1)^{1 - a}\big)^{1/(p - 1)}$, and `Papers.arxiv_2102_00768.tendsto_odeBlowUpSol_div_odeKappa_mul_odeRatePsi` proves $v_T(t) / (\kappa_a \psi_T(t)) \to 1$ as $t \to T^-$.

### 2. Vanishing and sign of the second-order expansion coefficient (Lemma B.1, Eq. (B.3), `main.tex:2930`)

- **Compiled statement (`main.tex:2924-2933`)**: Lemma B.1 states, without restricting $a \in \mathbb{R}$,
  $$F_2(u) \sim \frac{C u f(u)}{\log^2(2 + u^2)} \quad \text{as } |u| \to \infty.$$
- **Note**: Integrating by parts twice yields
  $$\lim_{|u| \to \infty} \frac{F_2(u)}{u f(u) / \log^2(2 + u^2)} = \frac{4 a (a - 1)}{(p + 1)^3}.$$
  At $a = 0$, $F_2(u) = 0$ identically for all $u \in \mathbb{R}$; at $a = 1$, the ratio converges to $0$ rather than a nonzero constant; and on $a \in (0, 1)$, the limiting coefficient $4 a (a - 1) / (p + 1)^3$ is strictly negative rather than positive.
- **Formal witnesses**:
  - `Papers.arxiv_2102_00768.potentialSecondCorr_eq_zero_of_a_eq_zero` ($F_2(u) = 0$ for all $u$ when $a = 0$);
  - `Papers.arxiv_2102_00768.tendsto_potentialSecondCorr_div_eq_zero_of_a_eq_one` (ratio tends to $0$ when $a = 1$).
- **Formal repair**: `Papers.arxiv_2102_00768.tendsto_potentialSecondCorr_div` proves the exact limit $4 a (a - 1) / (p + 1)^3$ for all $p > 1, a \in \mathbb{R}$, and `Papers.arxiv_2102_00768.exists_abs_potentialSecondCorr_le` establishes the uniform upper bound $|F_2(u)| \le K (1 + u f(u) / \log^2(2 + u^2))$ used throughout Sections 2–3.

### 3. Unscaled first- and second-order correction inequalities (Lemma B.2, Eqs. (B.5)–(B.6), `main.tex:2959-2960`)

- **Compiled statement (`main.tex:2954-2960`)**: Lemma B.2 states that for all $s \ge 1$ and $z \in \mathbb{R}$,
  $$F_1(\phi(s) z) \le C + C \frac{\phi(s) z}{s} f(\phi(s) z), \qquad F_2(\phi(s) z) \le C + C \frac{\phi(s) z}{s^2} f(\phi(s) z).$$
- **Note**: When $a < 0$, $F_1(u) = -\frac{2a}{(p+1)^2} |u|^{p+1} \log^{a-1}(2 + u^2)$ is positive and tends to $+\infty$ as $u \to +\infty$. Choosing $u$ sufficiently large so that $F_1(u) > C + 1$ and then taking $s \ge 1$ large enough (with $z = u / \phi(s)$) forces $\frac{u}{s} f(u) < 1/C$, contradicting the printed unscaled inequality Eq. (B.5) (and analogously for Eq. (B.6) whenever $a(a - 1) > 0$).
- **Formal counterexample**: `Papers.arxiv_2102_00768.not_unscaled_potentialFirstCorr_bound_of_neg` disproves the printed unscaled inequality Eq. (B.5) for every $p > 1$ and $a < 0$.
- **Formal repair**: Every application in Sections 2–3 multiplies $F_1(\phi(s) z)$ and $F_2(\phi(s) z)$ by the similarity prefactor $e^{-(p+1)s/(p-1)} s^{2a/(p-1)}$. The scaled inequalities
  $$e^{-\frac{(p+1)s}{p-1}} s^{\frac{2a}{p-1}} |F_1(\phi(s) z)| \le C e^{-s} + \frac{C}{s^{a+1}} |z|^{p+1} \log^a(2 + \phi(s)^2 z^2)$$
  and its $O(s^{-(a+2)})$ analogue for $F_2$ hold for all $p > 1$, $a \in \mathbb{R}$, $s \ge 1$, and $z \in \mathbb{R}$, and are proved in `Papers.arxiv_2102_00768.exists_scaled_potentialFirstCorr_bound` and `Papers.arxiv_2102_00768.exists_scaled_potentialSecondCorr_bound`.

### 4. Cazenave–Lions space–time interpolation hypotheses and homogeneity (Appendix A, Lemma A.1, `main.tex:2815-2822`)

- **Compiled statement (`main.tex:2815-2822`)**: For $1 < \alpha, \beta, \gamma, \delta < \infty$ and $\lambda < \lambda_0 = \frac{(\alpha + \gamma')\beta\delta}{\gamma'\beta + \alpha\delta} = \frac{(\alpha(\gamma - 1) + \gamma)\beta\delta}{\gamma\beta + \alpha(\gamma - 1)\delta}$ (where $\gamma' = \gamma / (\gamma - 1)$), Lemma A.1 omits the ordering assumption $\delta \le \beta$ and prints the un-normalized right-hand side
  $$\sup_{\tau \in [t_0, t_0 + 1]} \|v(\tau)\|_{L^\lambda(\mathbf{B}_R)} \le C \int_{t_0}^{t_0 + 1} \big(\|v(\tau)\|_{L^\beta(\mathbf{B}_R)}^\alpha + \|\partial_\tau v(\tau)\|_{L^\delta(\mathbf{B}_R)}^\gamma\big)\,d\tau.$$
- **Discrepancies**:
  1. **Homogeneity**: For constant functions $v(\tau, x) = c > 0$ ($\partial_\tau v = 0$), the left-hand side scales linearly as $c$ while the printed right-hand side scales as $C c^\alpha = o(c)$ as $c \to 0^+$ whenever $\alpha > 1$.
  2. **Exponent ordering**: Whenever $\beta < \delta$, one has $\beta < \lambda_0$, and for every $\lambda \in (\beta, \lambda_0)$ a time-independent singular profile $v(\tau, x) = x^{-r}$ ($\partial_\tau v = 0$) satisfies all space–time integrability hypotheses yet fails to lie in $L^\lambda$.
- **Formal counterexamples**:
  - `MeasureTheory.not_cazenaveLions_without_add_one` (counterexample to the printed un-normalized RHS for all $\alpha > 1$);
  - `MeasureTheory.not_cazenaveLions_of_lt_delta` (counterexample to the claim without $\delta \le \beta$ for all $1 < \alpha, \beta, \gamma, \delta$ with $\beta < \delta$ and every $\lambda \in (\beta, \lambda_0)$).
- **Formal repairs**: In `PaperLib/Analysis/Sobolev/SpaceTimeInterp.lean`, `MeasureTheory.exists_cazenaveLions_bound` and `MeasureTheory.continuousOn_toLp_of_cazenaveLions` prove the sharp homogeneous estimate with roots $1/\alpha$ and $1/\gamma$ (and $L^\lambda$ continuity in time) under $\delta \le \beta$, `MeasureTheory.exists_cazenaveLions_integral_add_one_bound` proves the non-homogeneous `+ 1` integral form, and `MeasureTheory.exists_cazenaveLions_bound_ball` specializes to Euclidean balls $\mathbf{B}_R$ (where every application in the paper has $\delta = 2 < \beta = p + 1 - \varepsilon/2$).

### 5. Positive interior time-buffer threshold across Sections 2–3

- **Context**: In `main.tex`, Section 2–3 intermediate estimates are stated for $s \ge \max(-\log T, S)$ (including $t = 0$ when $S \le -\log T$). However, initial data $u_0 \in L^\infty(\mathbb{R}^N)$ need not belong to $H^1$, and Giga–Matsui–Sasayama parabolic maximal regularity requires a positive interior time buffer past $t = 0$.
- **Formalization**: Section 2–3 intermediate results use the shifted threshold $s \ge \max(1 - \log T, S)$ or $s \ge \max(c_0 - \log T, S)$ with $c_0 \ge 1$. In the headline theorems (`exists_lyapunovFunctional_t1` for Theorem 1 and `exists_blowUp_rate_upper_bound` for Theorem 2), this buffer is fully absorbed into $t_1 \in [0, T)$ and $t_2 \in [t_1, T)$, matching the paper's statements verbatim.

### 6. Initial-data dependence of $C$ in Corollary 3 (Eq. (2.40)) and Corollary 4 (Eq. (3.26))

- **Context**: In Corollary 3 (Eq. (2.40)) and Corollary 4 (Eq. (3.26)), the constant multiplying $s^{(b+1)/2} \sqrt{\int (\partial_s w)^2 \rho\,dy}$ (respectively $\sqrt{\int (\partial_s w)^2 \rho\,dy}$) is printed as a universal $C$, whereas applying Cauchy–Schwarz to $\int w (\partial_s w) \rho\,dy$ introduces a factor $\sqrt{K_7}$ that depends on the initial data $u$.
- **Formalization**: `exists_global_similarity_energy_bounds` (Corollary 3) and `exists_lyapunov_global_similarity_bounds` (Corollary 4) quantify $C > 0$ inside $\forall T\, u$ alongside $K > 0$, preserving the exact mathematical inequality.

### 7. Symbol typo in Lemma 3.4 (`main.tex:2547`)

- **Context**: In Lemma 3.4 (`main.tex:2547`), the printed display repeats the symbol $N_{m_0}$ from Proposition 2.4 where Corollary 4 requires the universal lower bound on the Section 3 Lyapunov functional $L(w(s), s) \ge -M_{10}$.
- **Formalization**: Both $-1 \le N_{m_0}(w(s), s) \le K$ and $|H_{m_0}(w(s), s)| \le K s^b$ are exposed in `exists_global_similarity_energy_bounds` (`GlobalEnergyCorollary.lean`, as well as Proposition 2.4 in `DampedFunctional.lean`), while `exists_lyapunovFunctional_lower_bound` (`LyapunovFunctional.lean`) proves the intended universal lower bound $L(w(s), s) \ge -M_{10}$.

### 8. Classical $C^{2,1}$ regularity in Lemma A.2 (Eq. (A.5))

- **Context**: Lemma A.2 states an interior parabolic De Giorgi $L^\infty$ local boundedness estimate (Eq. (A.5)). In `PaperLib/Analysis/NonlinearParabolicRegularity/InteriorDeGiorgi/LocalBoundedness.lean`, `PDE.exists_interior_parabolic_linfty_bound_Ioi` proves this estimate for classical $C^{2,1}$ drift solutions (`PDE.IsClassicalParabolicDriftSolOnIoi`) rather than general weak $L^\infty L^2 \cap L^2 H^1$ solutions. This matches the smooth similarity solutions $w_{x_0, T}$ to which Lemma A.2 is applied in Theorem 2.

## Source & Attribution

- **Title**: *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat Equation*
- **Author(s)**: Mohamed Ali Hamza, Hatem Zaag
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.00768 (`arXiv:2102.00768v2`); DOI: https://doi.org/10.1007/s00205-022-01760-w; Archive for Rational Mechanics and Analysis (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Equation and parameter regime**: $\partial_t u = \Delta u + |u|^{p-1} u \log^a(2 + u^2)$ on $\mathbb{R}^N \times [0, T)$ for every spatial dimension $N \in \mathbb{N}$, real logarithmic exponent $a \in \mathbb{R}$, and Sobolev-subcritical power exponent $p > 1$ (with $p < (N + 2)/(N - 2)$ when $N \ge 3$).
- **Joint non-vacuity**: `Papers.arxiv_2102_00768.exists_isSemilinearHeatBlowUpSol` constructs an explicit finite-time blow-up solution `homogeneousBlowUpSol` satisfying `IsSemilinearHeatBlowUpSol N p a T u` for every $N \in \mathbb{N}$, Sobolev-subcritical $p$, $a \in \mathbb{R}$, and $T > 0$.
- **Unformalized prose remark**: Remark 1.3 (`main.tex:838-850`) is a prose discussion of future perturbed equations and carries no formal claim.

## Main Results (`namespace Papers.arxiv_2102_00768`)

| Paper item (`main.tex`) | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1 | `exists_lyapunovFunctional_t1`, `exists_lyapunovFunctional_deriv_le` | `BlowUpRate.lean`, `LyapunovFunctional.lean` |
| Theorem 2 (Eq. (1.20)) | `exists_blowUp_rate_upper_bound`, `exists_lyapunovFunctional_and_blowUp_rate` | `BlowUpRate.lean` |
| Type I / not Type II (Eqs. (1.11)–(1.12)) | `isTypeIBlowUp_of_isSemilinearHeatBlowUpSol`, `not_isTypeIIBlowUp_of_isSemilinearHeatBlowUpSol` | `BlowUpRate.lean`, `Defs.lean` |
| Remark 1.2 lower bound (`main.tex:812-819`) & Eq. (1.9) | `odeBlowUpSol_le_eLpNorm_of_isSemilinearHeatBlowUpSol`, `tendsto_odeBlowUpSol_div_odeKappa_mul_odeRatePsi` | `ODEBlowUp.lean` |
| Proposition 2.1 & Remark 2.1 | `exists_ball_h1_poly_bound`, `exists_ball_sobolev_poly_bound` | `GMSBootstrap.lean` |
| Lemma 2.2 & Lemma 2.3 | `exists_deriv_naturalEnergy_le`, `exists_deriv_quadraticFunctional_le` | `LocalEnergyDeriv.lean` |
| Proposition 2.4 | `exists_dampedFunctional_lyapunov` | `DampedFunctional.lean` |
| Proposition 2.5 | `exists_similarity_lp_slab_bounds` | `GMSBootstrap.lean` |
| Corollary 3 (Eq. (2.40)) | `exists_global_similarity_energy_bounds` | `GlobalEnergyCorollary.lean` |
| Proposition 2.6 & Appendix C | `exists_localEnergy_bound` | `LocalEnergy.lean` |
| Lemma 2.7 & Lemma 2.8 | `exists_ball_lp_le_grad_add_pow`, `exists_ball_grad_sq_le_mul_deriv` | `LocalEnergy.lean` |
| Lemma 2.9 | `exists_cutoff_nonlinear_sublinear_grad_bound` | `GMSBootstrap.lean` |
| Lemmas 3.1–3.4 | `exists_gaussianWeight_rpow_poly_bound`, `exists_gaussianWeight_log_nonlinearity_bound`, `exists_deriv_naturalEnergy_improved_le`, `exists_lyapunovFunctional_lower_bound` | `LyapunovFunctional.lean` |
| Corollary 4 (Eq. (3.26)) & Proposition 3.5 | `exists_lyapunov_global_similarity_bounds`, `exists_similarity_lp_slab_unif_bounds` | `BlowUpRate.lean` |
| Appendix A (Lemma A.1, Lemma A.2, Eq. (A.5)) | `MeasureTheory.exists_cazenaveLions_bound`, `MeasureTheory.continuousOn_toLp_of_cazenaveLions`, `MeasureTheory.exists_cazenaveLions_integral_add_one_bound`, `MeasureTheory.exists_cazenaveLions_bound_ball`, `PDE.exists_interior_parabolic_linfty_bound_Ioi` | `PaperLib` |
| Appendix B (Lemma B.1, Eq. (B.3), Lemma B.2, Eqs. (B.5)–(B.6)) | `tendsto_integral_rpow_log_div`, `tendsto_potential_div`, `tendsto_potentialSecondCorr_div`, `exists_scaled_potential_equiv_bounds`, `exists_scaled_nonlinearity_upper` | `ElementaryLemmas.lean` |

## Paper Modules

- `Papers/arxiv-2102.00768.lean` — root umbrella exporting all 16 paper modules.
- `Papers/arxiv-2102.00768/Defs.lean` — core definitions, regularity of $f$, scaling identities, solution predicate, Type I/II predicates, and energy/Lyapunov functionals.
- `Papers/arxiv-2102.00768/ElementaryLemmas.lean` — Appendix B asymptotics, scaled pointwise bounds, and formalization notes witnesses (Eq. (B.3), unscaled Eq. (B.5)).
- `Papers/arxiv-2102.00768/ODEBlowUp.lean` — ODE blow-up solution $v_T$, repaired asymptotics and Eq. (1.9) counterexample, homogeneous blow-up witness, and Remark 1.2 comparison bound.
- `Papers/arxiv-2102.00768/SimilarityPDE.lean` — Gaussian calculus, superlinear ODE blow-up horizon, $C^3$ bootstrap, similarity PDE, and compact-subslab derivative bounds.
- `Papers/arxiv-2102.00768/WeightedIdentities.lean` — parametric differentiation and weighted PDE identities.
- `Papers/arxiv-2102.00768/LocalEnergyDeriv.lean` — derivatives of $E$, $J$, $\mathcal{E}_\psi$, Lemma 2.2, and Lemma 2.3.
- `Papers/arxiv-2102.00768/DampedFunctional.lean` — Proposition 2.4 (`N_{m_0}` Lyapunov monotonicity and lower bound).
- `Papers/arxiv-2102.00768/GlobalSimilarityBounds.lean` — parameterized $\gamma \ge 0$ global energy/dissipation engine.
- `Papers/arxiv-2102.00768/GlobalEnergyCorollary.lean` — Section 3.3 dissipation engine and Corollary 3 (`-1 ≤ N_{m_0} ≤ K`, `|H_{m_0}| ≤ K s^b`, and `HasGlobalSimilarityBounds`).
- `Papers/arxiv-2102.00768/CutoffSobolev.lean` — smooth radial cutoffs, Gagliardo–Nirenberg and ball Sobolev embeddings, $\mathbb{Z}^N$ Gaussian covering, and Cazenave–Lions similarity bridge.
- `Papers/arxiv-2102.00768/LocalEnergyBase.lean`, `Papers/arxiv-2102.00768/LocalEnergy.lean` — Appendix C localized energy estimate, Proposition 2.6, Lemma 2.7, and Lemma 2.8.
- `Papers/arxiv-2102.00768/GMSExponents.lean`, `Papers/arxiv-2102.00768/GMSBootstrap.lean` — Giga–Matsui–Sasayama mixed-$L^p$ bootstrap, Proposition 2.5, Lemma 2.9, Proposition 2.1, and Remark 2.1.
- `Papers/arxiv-2102.00768/LyapunovFunctional.lean` — Lemmas 3.1–3.4 and differential/slab dissipation of $L$.
- `Papers/arxiv-2102.00768/BlowUpRate.lean` — verbatim Theorem 1, Corollary 4, Proposition 3.5, uniform similarity $L^\infty$ bound, Theorem 2, and Type I / not Type II classification.

## Supporting Reusable Library Modules (`PaperLib`)

- `PaperLib/Analysis/Sobolev/SpaceTimeInterp.lean` — Cazenave–Lions (1984) space-time interpolation inequality (Lemma A.1).
- `PaperLib/Analysis/NonlinearParabolicRegularity/SemilinearHeatBootstrap.lean` — whole-space $C^3$ parabolic bootstrap and mixed-derivative commutation for semilinear heat equations.
- `PaperLib/Analysis/NonlinearParabolicRegularity/InteriorDeGiorgi/{CylinderCutoff,Caccioppoli,BaseEnergy,LocalBoundedness}.lean` — interior parabolic De Giorgi $L^\infty$ local boundedness theorem (Lemma A.2, Eq. (A.5)).
- `PaperLib/Analysis/NonlinearParabolicRegularity/HeatMaximalMixedLp/{Defs,Currying,ResolventBounds,LowerRange,UpperRange,MaximalRegularity}.lean` — localized mixed-norm $L^m_t(L^r_x)$ parabolic maximal regularity for the whole-space heat equation.
