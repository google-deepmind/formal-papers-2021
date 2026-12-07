# Classifying Minimum Energy States for Interacting Particles: Spherical Shells

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cameron Davies, Tongseok Lim, and Robert J. McCann, *Classifying minimum energy states for interacting particles: spherical shells* (`arXiv:2107.11718v2`, *SIAM J. Appl. Math.*, DOI: `10.1137/21m1455309`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source of Cameron Davies, Tongseok Lim, and Robert J. McCann, *Classifying minimum energy states for interacting particles: spherical shells* (`arXiv:2107.11718v2`, DOI: `https://doi.org/10.1137/21m1455309`, `main.tex`), together with the corresponding compiling counterexamples and amended statements in `Papers/arxiv_2107_11718/`.

---

### 1. Normalization Constant in Lopes's Fourier Energy Identity (Proposition A.1, Eq. (A.4))

* **Source location**: Appendix A, Proposition A.1 (Eq. (A.4), `main.tex`, lines 1107–1116), under the $2\pi$ Fourier convention $\hat{\rho}(\xi) = \int_{\mathbb{R}^n} e^{-2\pi i \xi \cdot x}\,d\rho(x)$ of Eq. (A.1) (line 1091).
* **Note**: Line 1115 defines the prefactor in
  $$F_\alpha(\rho) = \iint_{\mathbb{R}^n \times \mathbb{R}^n} |x - y|^\alpha\,d\rho(x)\,d\rho(y) = C(\alpha)\int_{\mathbb{R}^n} |\xi|^{-\alpha - n}|\hat{\rho}(\xi)|^2\,d\xi$$
  as $C(\alpha) := 2^{\alpha + n/2} \frac{\Gamma((\alpha + n)/2)}{\Gamma(-\alpha/2)}$ (`paperLopesConstant`). That prefactor is the unitary distributional Fourier-transform coefficient of $|x|^\alpha$ alone rather than the energy constant (which under the unnormalized $e^{-i \xi \cdot x}$ convention is $2^\alpha \pi^{-n/2} \frac{\Gamma((\alpha + n)/2)}{\Gamma(-\alpha/2)}$); under Eq. (A.1) ($e^{-2\pi i \xi \cdot x}$), the exact constant is
  $$C(\alpha) = \pi^{-\alpha - n/2} \frac{\Gamma((\alpha + n)/2)}{\Gamma(-\alpha/2)} \quad (\text{`lopesConstant`}).$$
  Because $\pi^{-\alpha - n/2}$ and $2^{\alpha + n/2}$ are both strictly positive, the sign of $C(\alpha)$ and all convexity consequences in Corollaries A.2–A.3 are unaffected.
* **Counterexample**: For $n = 1$, $\alpha = 1 \in (0, 2)$, $\mu = \frac{1}{2}(\delta_{-e_0} + \delta_{e_0}) \in \mathcal{P}_0(\mathbb{R}) \cap \mathcal{P}_c(\mathbb{R})$, and $\nu = \delta_0 \in \mathcal{P}_0(\mathbb{R}) \cap \mathcal{P}_c(\mathbb{R})$, one has $F_1(\mu - \nu) = -1 \ne 0$, whereas replacing $\pi^{-3/2}$ by $2^{3/2}$ multiplies the nonzero right-hand side by $(2\pi)^{3/2} \ne 1$. Formalized in `Papers.arxiv_2107_11718.not_lopes_formula_paperConstant` ([`LopesFourier.lean`](Papers/arxiv_2107_11718/LopesFourier.lean)).
* **Formalized statement**: `Papers.arxiv_2107_11718.lopes_formula` ([`LopesFourier.lean`](Papers/arxiv_2107_11718/LopesFourier.lean)) proves the identity with `lopesConstant n α` for all $n \ge 1$, $\alpha \in (0, 2) \cup (2, 4)$, and $\mu, \nu \in \mathcal{P}_0(\mathbb{R}^n) \cap \mathcal{P}_c(\mathbb{R}^n)$.

---

### 2. Endpoint Integrability of $g_2(1)$ and $G_2(1)$ (Remark 3.2)

* **Source location**: Section 3, Remark 3.2 (`main.tex`, lines 722–725), discussing Eqs. (3.1) and (3.2) at $\alpha = 2$.
* **Note**: Lines 723–724 state parenthetically that at $r = 1 = n - 1$ (i.e. $\alpha = 2$, $n = 2$, $r = 1$), the spherical integrals $g_2(r)$ (Eq. (3.1)) and $G_2(r)$ (Eq. (3.2)) "no longer converge absolutely". On the unit circle $\mathbb{S}^1$, for $y = (\cos\theta, \sin\theta) \ne e_1$, one has $|e_1 - y|^2 = 2(1 - y_1)$ and $1 - y_1^2 = (1 - y_1)(1 + y_1)$, so the singularities cancel identically off the null set $\{e_1\}$:
  $$(1 - y_1)|e_1 - y|^{-2} = \frac{1}{2}, \qquad |e_1 - y|^{-4}(1 - y_1)(1 - y_1^2) = \frac{1 + y_1}{4}.$$
  Both integrands are therefore bounded $\sigma_1$-almost everywhere and absolutely integrable for every $n \ge 2$ and $r \in \mathbb{R}$, with $g_2(1) = 1/2 > 0$ and $G_2(1) = 1/4 > 0$.
* **Counterexample & exact evaluation**: `Papers.arxiv_2107_11718.integrable_sphIntG_integrand`, `Papers.arxiv_2107_11718.integrable_sphIntCapG_integrand`, `Papers.arxiv_2107_11718.sphIntG_two_one`, and `Papers.arxiv_2107_11718.sphIntCapG_two_one` ([`SphericalIntegrals.lean`](Papers/arxiv_2107_11718/SphericalIntegrals.lean)) prove Lebesgue integrability for all $n \ge 2$, $\alpha \ge 2$, $r \in \mathbb{R}$ (including $n = 2, \alpha = 2, r = 1$) and evaluate `sphIntG n 2 1 = 1 / 2` and `sphIntCapG n 2 1 = 1 / 4`.
* **Formalized statement**: `Papers.arxiv_2107_11718.sphIntG_two_nonneg`, `Papers.arxiv_2107_11718.sphIntCapG_two_nonneg`, `Papers.arxiv_2107_11718.sphIntG_two_eq_zero_iff_ne_zero`, and `Papers.arxiv_2107_11718.sphIntCapG_two_eq_zero_iff_ne_zero` ([`SphericalIntegralsPositivity.lean`](Papers/arxiv_2107_11718/SphericalIntegralsPositivity.lean)) establish nonnegativity for all $n \ge 2$ and $r \ge 0$ without excluding $(n, r) = (2, 1)$, with vanishing for $r \ne 0$ if and only if $n = 2$ and $|r| < 1$.

---

### 3. Odd-Integer Regularity of Radial Potentials (Theorem 2.2)

* **Source location**: Section 2, Theorem 2.2 (`main.tex`, lines 608–610) and its proof in Section 3 (lines 843, 860–863).
* **Note**: Theorem 2.2 asserts that for every $(n, \alpha, \beta)$ satisfying Eq. (2.3) and every $\mu \in \mathcal{P}_c^{ss}(\mathbb{R}^n)$, the radial profile $f_\mu(r) = (W_{\alpha,\beta} * \mu)(r e_1)$ belongs to $C^{\lfloor \alpha \rfloor, \alpha - \lfloor \alpha \rfloor}_{\mathrm{loc}}(\mathbb{R})$. When $\alpha = m \ge 3$ is an odd integer (such as $(n, \alpha, \beta) = (2, 3, 2)$ or $(1, 5, 2)$ in Eq. (2.3)), $\lfloor \alpha \rfloor = m$ and $\alpha - \lfloor \alpha \rfloor = 0$, which asserts $f_\mu \in C^m(\mathbb{R})$. However, for $\mu = \delta_0 \in \mathcal{P}_c^{ss}(\mathbb{R}^n)$,
  $$f_{\delta_0}(r) = \frac{|r|^m}{m} - \frac{r^2}{2}$$
  has $(m - 1)$-th derivative $(m - 1)!\,|r| - 1$ for $m = 3$ and $(m - 1)!\,|r|$ for odd $m \ge 5$ (Lipschitz, i.e. $C^{m-1, 1}$, but not $C^m$ at $r = 0$), because $f_{\delta_0}^{(m)}(r)$ jumps from $-(m - 1)!$ on $(-\infty, 0)$ to $+(m - 1)!$ on $(0, \infty)$.
* **Counterexamples**:
  * `Papers.arxiv_2107_11718.not_contDiffAt_three_radialProfile_dirac_zero_fin_two` ([`RadialPotentialHolder.lean`](Papers/arxiv_2107_11718/RadialPotentialHolder.lean)) proves that at $(n, \alpha, \beta) = (2, 3, 2)$, $\delta_0 \in \mathcal{P}_c^{ss}(\mathbb{R}^2)$ satisfies $f_{\delta_0}'''(r) = 2$ for $r > 0$ and $f_{\delta_0}'''(r) = -2$ for $r < 0$, so `¬ ContDiffAt ℝ 3 (radialProfile 3 2 (Measure.dirac 0) e₀) 0`.
  * `Papers.arxiv_2107_11718.not_contDiffAt_five_radialProfile_dirac_zero_fin_one` ([`RadialPotentialHolder.lean`](Papers/arxiv_2107_11718/RadialPotentialHolder.lean)) proves the analogous jump $\pm 24$ at $(n, \alpha, \beta) = (1, 5, 2)$, so `¬ ContDiffAt ℝ 5 (radialProfile 5 2 (Measure.dirac 0) e₀) 0`.
* **Amended statements**:
  * Unconditionally for all $\alpha > 2$ (including odd integers, where $\lceil \alpha \rceil - 1 = \alpha - 1$ and $\alpha - (\lceil \alpha \rceil - 1) = 1$): $f_\mu \in C^{\lceil \alpha \rceil - 1, \alpha - (\lceil \alpha \rceil - 1)}_{\mathrm{loc}}(\mathbb{R})$, proved in `Papers.arxiv_2107_11718.radialProfile_contDiff_ceil_sub_one` and `Papers.arxiv_2107_11718.radialProfile_holderOnWith_ceil_sub_one` ([`RadialPotentialHolder.lean`](Papers/arxiv_2107_11718/RadialPotentialHolder.lean)).
  * Whenever $\alpha$ is not an odd integer, $\lceil \alpha \rceil - 1 = \lfloor \alpha \rfloor$ (except at even integers $\alpha = 2k$, where $|x|^{2k} = \|x\|^{2k}$ is smooth and $f_\mu \in C^\infty$), so $f_\mu \in C^{\lfloor \alpha \rfloor, \alpha - \lfloor \alpha \rfloor}_{\mathrm{loc}}(\mathbb{R})$ holds verbatim; proved in `Papers.arxiv_2107_11718.radialProfile_contDiff_floor_of_not_odd` and `Papers.arxiv_2107_11718.radialProfile_holderOnWith_floor_of_not_odd` ([`RadialPotentialHolder.lean`](Papers/arxiv_2107_11718/RadialPotentialHolder.lean)).

---

### 4. Missing Factor of $1/2$ in the Shell Radius Formula (Corollary 2.3)

* **Source location**: Section 2, Corollary 2.3(b) (`main.tex`, line 634) and its derivation in Section 3 (lines 918–925).
* **Note**: Line 918 writes the scaling relation for $f_{\sigma_R}(r) = (W_{\alpha, 2} * \sigma_R)(r e_1)$ as
  $$f_{\sigma_R}(r) = R^\alpha f_{\sigma_1}\!\left(\frac{r}{R}\right) + (R^\alpha - R^2)\!\left(\frac{r^2}{R^2} + 1\right),$$
  omitting the prefactor $\frac{1}{2}$ from $W_2(x) = \frac{1}{2}|x|^2$ (Eq. (1.2)). Differentiating at $r = R$ then yields $r_* = \bigl(\frac{2}{f'_{\sigma_1}(1) + 2}\bigr)^{1/(\alpha - 2)}$ (`paperShellRadius`) on lines 634 and 925. Because $(W_2 * \sigma_R)(r e_1) = \frac{1}{2}(r^2 + R^2)$, the exact scaling identity is
  $$f_{\sigma_R}(r) = R^\alpha f_{\sigma_1}\!\left(\frac{r}{R}\right) + \frac{1}{2}(R^\alpha - R^2)\!\left(\frac{r^2}{R^2} + 1\right),$$
  so $0 = f'_{\sigma_R}(R) = R^{\alpha - 1}(f'_{\sigma_1}(1) + 1) - R$, giving the true minimizing shell radius
  $$r_* = \left(\frac{1}{f'_{\sigma_1}(1) + 1}\right)^{\frac{1}{\alpha - 2}} \quad (\text{`optimalShellRadius`}),$$
  which agrees with the Euler Gamma steady-state radius $R_{\alpha, 2}$ in Eq. (1.6) (lines 551–553). Since $f'_{\sigma_1}(1) > 0$ for all $n \ge 1$ and $\alpha > 2$, one has $\frac{1}{f'_{\sigma_1}(1) + 1} < \frac{2}{f'_{\sigma_1}(1) + 2}$, so `optimalShellRadius n α < paperShellRadius n α` strictly throughout Eq. (2.3).
* **Counterexamples**: `Papers.arxiv_2107_11718.optimalShellRadius_lt_paperShellRadius`, `Papers.arxiv_2107_11718.not_isWInftyLocalMinimizer_map_add_paperShellRadius`, `Papers.arxiv_2107_11718.not_isGlobalMinimizer_prob_map_add_paperShellRadius`, `Papers.arxiv_2107_11718.not_isWInftyLocalMinimizer_ss_paperShellRadius`, and the concrete $(n, \alpha, \beta) = (2, 3, 2)$ witness `Papers.arxiv_2107_11718.paperShellRadius_counterexample_three_two_fin_two` ([`ShellMinimizers.lean`](Papers/arxiv_2107_11718/ShellMinimizers.lean)) prove that no translate of $\sigma_{\mathrm{paperShellRadius}}$ is a $d_\infty$-local or global minimizer.
* **Amended statements**: `Papers.arxiv_2107_11718.radialProfile_sphericalShell_eq` ([`RadialPotential.lean`](Papers/arxiv_2107_11718/RadialPotential.lean)) proves the exact scaling law with $\frac{1}{2}$, `Papers.arxiv_2107_11718.optimalShellRadius_eq_steadyStateShellRadius` ([`ShellMinimizers.lean`](Papers/arxiv_2107_11718/ShellMinimizers.lean)) reconciles `optimalShellRadius n α` with $R_{\alpha, 2}$ from Eq. (1.6), and all parts of Corollary 2.3 are proved for `optimalShellRadius n α` in [`ShellMinimizers.lean`](Papers/arxiv_2107_11718/ShellMinimizers.lean), [`OneDimFrontier.lean`](Papers/arxiv_2107_11718/OneDimFrontier.lean), and [`MainTheorems.lean`](Papers/arxiv_2107_11718/MainTheorems.lean).

---

### 5. Non-Compactness of Closed $d_\alpha$-Bounded Sets and Non-Coercivity (Corollary 4.4 Proof)

* **Source location**: Section 4, proof of Corollary 4.4 (`main.tex`, lines 1061–1064).
* **Note**: To apply Lemma 4.3, lines 1061–1064 state that Ambrosio–Gigli (2013, Theorem 2.7) asserts closed and $d_2$-bounded subsets of $\mathcal{P}_2(\mathbb{R}^n)$ are $d_2$-compact, deduce $d_\alpha$-compactness of closed $d_\alpha$-bounded subsets of $\mathcal{P}_\alpha(\mathbb{R}^n)$ for all $\alpha \in [1, \infty)$, and conclude that $E = \mathcal{E}_{W_{\alpha,\beta}}$ is coercive on $(\mathcal{P}_{\alpha,0}(\mathbb{R}^n), d_\alpha)$ (meaning all sublevel sets $E^{-1}((-\infty, h])$ are $d_\alpha$-compact). In fact, Ambrosio–Gigli (2013, Theorem 2.7) characterizes $d_p$-precompactness via tightness plus *uniform integrability* of $|x|^p$; mere $d_\alpha$-boundedness allows $O(R^{-\alpha})$ mass to escape to distance $R$, losing $\alpha$-moment in the narrow limit. Consequently, closed $d_\alpha$-bounded subsets fail to be $d_\alpha$-compact and $\mathcal{E}_{W_{\alpha,\beta}}$ is not coercive on $(\mathcal{P}_{\alpha,0}(\mathbb{R}^n), d_\alpha)$ for any $n \ge 1$, $\alpha \ge 1$, and $0 < \beta \le \alpha$.
* **Counterexamples**: Using the centered spike sequence
  $$\mu_k = \left(1 - (k + 2)^{-\alpha}\right)\delta_0 + \frac{(k + 2)^{-\alpha}}{2}\left(\delta_{-(k+2)e_1} + \delta_{(k+2)e_1}\right) \in \mathcal{P}_{\alpha,0}(\mathbb{R}^n),$$
  which satisfies $d_\alpha(\mu_k, \delta_0) = 1$ and $\mathcal{E}_{W_{\alpha,\beta}}(\mu_k) \le 2^\alpha / \alpha$ for all $k$ while converging narrowly to $\delta_0$, [`WassersteinStability.lean`](Papers/arxiv_2107_11718/WassersteinStability.lean) proves:
  * `Papers.arxiv_2107_11718.exists_isClosed_isBounded_not_isCompact_wassersteinSpace` and `Papers.arxiv_2107_11718.exists_isClosed_isBounded_not_isCompact_centeredWassersteinSpace` (closed $d_\alpha$-bounded subsets are not $d_\alpha$-compact for $n \ge 1$, $\alpha \ge 1$);
  * `Papers.arxiv_2107_11718.not_isCoercive_energyOnCentered` ($\mathcal{E}_{W_{\alpha,\beta}}$ is not $d_\alpha$-coercive on $\mathcal{P}_{\alpha,0}(\mathbb{R}^n)$ for $n \ge 1$, $\alpha \ge 1$, $0 < \beta \le \alpha$).
* **Amended proof of Corollary 4.4 & Remark 4.5**: The conclusions of Corollary 4.4 and Remark 4.5 hold unchanged without coercivity of arbitrary sublevel sets because *minimizing sequences* `(μ_k)` for $\mathcal{E}_{W_{\alpha,\beta}}$ on $\mathcal{P}_{\alpha,0}(\mathbb{R}^n)$ cannot lose mass or $\alpha$-moments at infinity (by Proposition 2.1 and $\alpha > \beta$ radial growth / concentration of global minimizers) and therefore admit $d_\alpha$-convergent subsequences (`Papers.arxiv_2107_11718.exists_subseq_tendsto_of_tendsto_argminSet_energyOnCentered`, `Papers.arxiv_2107_11718.isCompact_argminSet_energyOnCentered`), yielding the energy-level sandwich (`Papers.arxiv_2107_11718.exists_thickening_argminSet_energyOnCentered_subset`) and uniform $d_\alpha$-Lyapunov stability (`Papers.arxiv_2107_11718.lyapunov_stability_energyOnCentered`, `Papers.arxiv_2107_11718.lyapunov_stability_energyOnCentered_of_dissipative` in [`WassersteinStability.lean`](Papers/arxiv_2107_11718/WassersteinStability.lean)).

---

### Minor Editorial Note

* In the prose preceding Theorem 2.4 (`main.tex`, line 663, and abstract line 463), the quartic-quadratic endpoint is written with transposed coordinates as $(\alpha, \beta) = (2, 4)$ instead of $(\alpha, \beta) = (4, 2)$ (correctly written as $\beta = 2, \alpha = 4$ inside Theorem 2.4(ii), line 677, and line 505).

## Source & Attribution

- **Title**: *Classifying Minimum Energy States for Interacting Particles: Spherical Shells*
- **Author(s)**: Cameron Davies, Tongseok Lim, Robert J. McCann
- **Copyright**: © 2022 by the authors. The authors thank Dejan Slepcev and an anonymous referee (retained from `main.tex` under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11718 (`arXiv:2107.11718v2`); DOI: https://doi.org/10.1137/21m1455309; *SIAM Journal on Applied Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2107_11718.lean`, `Papers/arxiv_2107_11718/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `main.tex`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized content**: Every definition, proposition, lemma, theorem, corollary, remark, example, and proof in Sections 1–4 and Appendix A of `main.tex` (`arXiv:2107.11718v2`) is formalized in Lean 4 inside `namespace Papers.arxiv_2107_11718`.
* **Canonical carriers**: Stated directly on `EuclideanSpace ℝ (Fin n)`, `MeasureTheory.Measure`, `TauCeti.interactionEnergy`, `TauCeti.wassersteinEDist`, `TauCeti.WassersteinSpace`, `TauCeti.HasFiniteMoment`, `TauCeti.Probability.uniformSphereMeasure`, `TauCeti.orthogonalGroupMeasure`, and `PaperLib.MeasureTheory.OptimalTransport.MomentConvergence`.
* **Formalization notes & statement discrepancies**: Five discrepancies in `main.tex` (the Fourier prefactor in Eq. (A.4), absolute integrability of $g_2(1)$ and $G_2(1)$ in Remark 3.2, odd-integer Hölder regularity at $r = 0$ in Theorem 2.2, a missing factor of $1/2$ in the shell radius formula of Corollary 2.3(b), and non-coercivity of $\mathcal{E}_{W_{\alpha,\beta}}$ on $(\mathcal{P}_{\alpha,0}(\mathbb{R}^n), d_\alpha)$ in the proof of Corollary 4.4) are documented in `## Formalization Notes` alongside compiling counterexamples and amended statements.

## Module Overview (`namespace Papers.arxiv_2107_11718`)

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv_2107_11718.lean`](Papers/arxiv_2107_11718/) | Top-level export | Re-exports all 23 modules of `Papers.arxiv_2107_11718` |
| [`Defs.lean`](Papers/arxiv_2107_11718/Defs.lean) | §1–§2, §4 (Eqs. (1.1)–(1.3), (2.2), (4.3)) | `powerKernel`, `interactionKernel`, `radialPotential`, `zeroRadius`, `zeroRadius_lt_exp_inv`, `interactionEnergy`, `potentialConv`, `radialProfile`, `IsCentered`, `HasCompactSupportMeasure`, `IsSphericallySymmetric`, `HasFiniteAlphaMomentCentered` |
| [`ShellDisintegration.lean`](Papers/arxiv_2107_11718/ShellDisintegration.lean) | §1–§3 (Eqs. (1.6), (2.5)) | `sphericalShell`, `map_orthogonalGroup_apply_eq_sphericalShell`, `integral_eq_integral_sphericalShell_of_isSphericallySymmetric`, `steadyStateShellRadius`, `IsUnitRegularSimplexSet`, `IsUnitSimplexUniform`, `IsGlobalMinimizer`, `IsWInftyLocalMinimizer` |
| [`DefsWitnesses.lean`](Papers/arxiv_2107_11718/DefsWitnesses.lean) | §1–§2 (non-vacuity) | `equilateralTriangleFinTwo`, `isUnitSimplexUniform_equilateralTriangleFinTwo`, `not_hasCompactSupportMeasure_geometricDirac_fin_two`, `exists_isCentered_not_hasFiniteAlphaMomentCentered_two_fin_two` |
| [`PotentialRegularity.lean`](Papers/arxiv_2107_11718/PotentialRegularity.lean) | §2 (Proposition 2.1, Eq. (2.1)) | `contDiff_potentialConv_interactionKernel`, `IsGlobalMinimizer.isMinOn_potentialConv`, `IsGlobalMinimizer.measure_isMinOn_potentialConv`, `IsGlobalMinimizer.hasCompactSupportMeasure`, `IsGlobalMinimizer.norm_sub_le_zeroRadius`, `IsGlobalMinimizer.norm_sub_lt_exp_inv` |
| [`Existence.lean`](Papers/arxiv_2107_11718/Existence.lean) | §2 & §3 (Proposition 2.1, $d_\infty$-local Euler–Lagrange) | `exists_isGlobalMinimizer_interactionKernel`, `exists_centered_isGlobalMinimizer_interactionKernel`, `IsWInftyLocalMinimizer.isLocalMin_potentialConv`, `IsWInftyLocalMinimizer.ae_fderiv_potentialConv_eq_zero` |
| [`SphericalIntegrals.lean`](Papers/arxiv_2107_11718/SphericalIntegrals.lean) | §3 (Lemma 3.1, Eqs. (3.1)–(3.2), Remark 3.2) | `sphIntG`, `sphIntCapG`, `integrable_sphIntG_integrand`, `integrable_sphIntCapG_integrand`, `continuous_sphIntG`, `continuous_sphIntCapG`, `sphIntG_two_two_of_abs_lt_one`, `sphIntCapG_two_two_of_abs_lt_one`, `sphIntG_two_one`, `sphIntCapG_two_one` |
| [`SphericalIntegralsPositivity.lean`](Papers/arxiv_2107_11718/SphericalIntegralsPositivity.lean) | §3 (Lemma 3.1, Remark 3.2) | `sphIntG_two_nonneg`, `sphIntCapG_two_nonneg`, `sphIntG_two_eq_zero_iff_ne_zero`, `sphIntCapG_two_eq_zero_iff_ne_zero`, `sphIntG_pos`, `sphIntCapG_pos` |
| [`RadialPotentialHolder.lean`](Papers/arxiv_2107_11718/RadialPotentialHolder.lean) | §2 & §3 (Theorem 2.2, Eqs. (2.3), (3.12)–(3.14)) | `InMainRange`, `deriv_radialProfile_eq`, `iteratedDeriv_two_radialProfile_eq`, `radialProfile_contDiff_ceil_sub_one`, `radialProfile_holderOnWith_ceil_sub_one`, `radialProfile_contDiff_floor_of_not_odd`, `radialProfile_holderOnWith_floor_of_not_odd`, `not_contDiffAt_three_radialProfile_dirac_zero_fin_two`, `not_contDiffAt_five_radialProfile_dirac_zero_fin_one` |
| [`RadialPotential.lean`](Papers/arxiv_2107_11718/RadialPotential.lean) | §2 & §3 (Theorem 2.2, Eq. (3.16)) | `radialProfile_sphericalShell_eq`, `contDiffOn_three_radialProfile_ne_zero`, `iteratedDeriv_three_radialProfile_pos`, `exists_inflectionRadius_radialProfile`, `strictConvexOn_univ_radialProfile_of_deriv2_nonneg`, `exists_unique_pos_deriv_radialProfile_eq_zero_of_deriv2_neg` |
| [`LopesFourierPrep.lean`](Papers/arxiv_2107_11718/LopesFourierPrep.lean) | Appendix A (Eqs. (A.1), (A.4)) | `measureFourierTransform`, `signedFourierDiff`, `lopesConstant`, `paperLopesConstant`, `lopes_hkern_swap` |
| [`LopesFourier.lean`](Papers/arxiv_2107_11718/LopesFourier.lean) | Appendix A (Proposition A.1) | `integrable_lopesFourierIntegrand`, `lopes_formula`, `not_lopes_formula_paperConstant` |
| [`LopesConvexity.lean`](Papers/arxiv_2107_11718/LopesConvexity.lean) | Appendix A (Corollaries A.2–A.3) | `interactionEnergy_powerKernel_strictConvex`, `interactionEnergy_powerKernel_strictConcave`, `interactionEnergy_powerKernel_two_affine`, `interactionEnergy_powerKernel_four_convex`, `interactionEnergy_interactionKernel_strictConvex`, `exists_eq_map_add_of_isGlobalMinimizer_prob_interactionKernel`, `isSphericallySymmetric_centered_of_isWInftyLocalMinimizer` |
| [`DiscreteRingApproximation.lean`](Papers/arxiv_2107_11718/DiscreteRingApproximation.lean) | §4 (Eq. (4.1)) | `discreteRing`, `IsSteadyState`, `wassersteinEDist_top_discreteRing_sphericalShell_le`, `tendsto_integral_discreteRing_one` |
| [`DiscreteRings.lean`](Papers/arxiv_2107_11718/DiscreteRings.lean) | §4 (Example 4.1, Remark 4.2) | `exists_pos_isSteadyState_sphericalShell_fin_two`, `exists_discreteRing_isSteadyState_near_sphericalShell`, `not_isWInftyLocalMinimizer_discreteRing`, `not_isGlobalMinimizer_discreteRing`, `exists_discreteRing_isSteadyState_near_globalMinimizer` |
| [`Lyapunov.lean`](Papers/arxiv_2107_11718/Lyapunov.lean) | §4 (Lemma 4.3, Eq. (4.2)) | `IsCoercive`, `argminSet`, `IsCoercive.isCompact_argminSet`, `IsCoercive.exists_thickening_argminSet_subset`, `IsCoercive.exists_infDist_argminSet_subset`, `IsCoercive.lyapunov_stability` |
| [`CenteredWasserstein.lean`](Papers/arxiv_2107_11718/CenteredWasserstein.lean) | §4 (Eq. (4.3), Corollary 4.4) | `CenteredWassersteinSpace`, `energyOnCentered`, `continuous_energyOnCentered`, `isBounded_sublevel_energyOnCentered` |
| [`WassersteinStability.lean`](Papers/arxiv_2107_11718/WassersteinStability.lean) | §4 (Corollary 4.4, Remark 4.5) | `exists_isClosed_isBounded_not_isCompact_wassersteinSpace`, `not_isCoercive_energyOnCentered`, `exists_subseq_tendsto_of_tendsto_argminSet_energyOnCentered`, `isCompact_argminSet_energyOnCentered`, `exists_thickening_argminSet_energyOnCentered_subset`, `lyapunov_stability_energyOnCentered`, `lyapunov_stability_energyOnCentered_of_dissipative` |
| [`OneDimOptimizers.lean`](Papers/arxiv_2107_11718/OneDimOptimizers.lean) | §3 (Remark 3.3(ii)–(iii)) | `sphericalShell_one_eq_half_dirac`, `IsStrictWInftyLocalMinimizer`, `not_isWInftyLocalMinimizer_ss_sphericalShell_half_of_Ioo_two_three`, `not_isGlobalMinimizer_sphericalShell_half_of_Ioo_two_three`, `isStrictWInftyLocalMinimizer_centered_sphericalShell_half_twoPointFour_twoPointOne`, `not_isGlobalMinimizer_sphericalShell_half_twoPointFour_twoPointOne` |
| [`QuarticEndpoint.lean`](Papers/arxiv_2107_11718/QuarticEndpoint.lean) | §2 (Theorem 2.4(ii), Eq. (2.6)) | `centeredUnitSimplexMeasure`, `HasUniformSecondMomentTensor`, `isGlobalMinimizer_centered_four_two_iff`, `exists_centeredUnitSimplex_and_sphericalShell_four_two_min`, `exists_non_shell_isGlobalMinimizer_centered_four_two` |
| [`SimplexFrontier.lean`](Papers/arxiv_2107_11718/SimplexFrontier.lean) | §2 (Theorem 2.4(iii)) | `interactionKernel_gt_four_ge`, `interactionKernel_gt_four_eq_iff`, `isGlobalMinimizer_gt_four_two_iff_isUnitSimplexUniform`, `isGlobalMinimizer_centered_gt_four_two_iff_isUnitSimplexUniform` |
| [`ShellMinimizers.lean`](Papers/arxiv_2107_11718/ShellMinimizers.lean) | §2 & §3 (Corollary 2.3(a)–(c),(e), Theorem 2.4(i)) | `optimalShellRadius`, `optimalShellRadius_eq_steadyStateShellRadius`, `paperShellRadius`, `exists_shell_dirac_of_ae_fderiv_eq_zero`, `isWInftyLocalMinimizer_compactSupport_iff_exists_translate_sphericalShell`, `isGlobalMinimizer_prob_iff_exists_translate_sphericalShell`, `isGlobalMinimizer_centered_iff_eq_sphericalShell_of_two_le`, `not_isWInftyLocalMinimizer_map_add_paperShellRadius`, `exists_discreteRing_isSteadyState_near_optimalShell_fin_two` |
| [`OneDimFrontier.lean`](Papers/arxiv_2107_11718/OneDimFrontier.lean) | §2 & §3 (Corollary 2.3(c)–(e), Remark 3.3(i)) | `isWInftyLocalMinimizer_ss_fin_one_iff`, `isGlobalMinimizer_centered_fin_one_iff_eq_sphericalShell_half`, `isGlobalMinimizer_prob_fin_one_iff_exists_translate_sphericalShell_half`, `isGlobalMinimizer_prob_three_two_fin_one_iff_exists_translate_sphericalShell_half`, `isStrictWInftyLocalMinimizer_centered_sphericalShell_half_iff_three_le` |
| [`MainTheorems.lean`](Papers/arxiv_2107_11718/MainTheorems.lean) | §2 (Theorem 2.2, Corollary 2.3(c), Theorem 2.4) | `radialPotential_single_inflection_classification`, `isGlobalMinimizer_prob_iff_exists_translate_sphericalShell_main`, `isGlobalMinimizer_prob_four_two_iff`, `frontier_beta_two_classification` |
