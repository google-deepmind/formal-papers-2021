# Quantitative Signal Subspace Imaging for Synthetic Aperture Radar (`arXiv:2112.12270`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled LaTeX source (`KimTsogka2021-arxiv.tex`, `arXiv:2112.12270`) and the Lean 4 formalization in `Papers.arxiv_2112_12270`. Each item is accompanied by a compiling counterexample witness and the sharp statement or exact expression proved in the formalization.

1. **Multi-target regularized pseudoinverse diagonal (Eq. (10), `KimTsogka2021-arxiv.tex`, lines 439–445)**
   - **Source text**: For $P$ point targets, the regularized pseudoinverse is written as
     $$\Sigma_n^+ = \frac{1}{\sigma_1}\,\mathrm{diag}\!\left(1, \frac{\sigma_2}{\sigma_1}, \dots, \frac{\sigma_P}{\sigma_1}, \frac{1}{\epsilon}, \dots, \frac{1}{\epsilon}\right).$$
   - **Note**: Distributing the prefactor $1/\sigma_1$ yields $\sigma_k/\sigma_1^2$ instead of $1/\sigma_k$ for $2 \le k \le P$ (the single-target case $P = 1$ agrees identically, and Section 7.2 lines 1336–1338 describes the thresholding rule replacing $\sigma_n$ by $\epsilon \sigma_1$ on the noise subspace).
   - **Counterexample and exact definition**: For $P = 2$ and $\sigma = (2, 1)$ (or $M = 3$, $\sigma = (2, 1, 0)$, $\epsilon = 1/10$), $(1/\sigma_0)(\sigma_1/\sigma_0) = 1/4 \ne 1 = 1/\sigma_1$.
     - `PronySAR.sigma_plus_typo_counterexample` (`Papers/arxiv_2112_12270/PronySAR.lean`): shows $(2^{-1} \cdot (1/2)) \cdot 1 = 1/4$ while `regSingularDiagInv ε 2 ![2, 1] 1 * 1 = 1`.
     - `SubspaceExtrema.sigma_plus_twoTarget_counterexample` (`Papers/arxiv_2112_12270/SubspaceExtrema.lean`): checks the $M = 3$, $\epsilon = 1/10$ witness on both signal and noise indices.
     - `PronySAR.regSingularDiagInv` defines the exact diagonal $1/\sigma_k$ for $k < P$ and $1/(\epsilon \sigma_0)$ for $P \le k$.

2. **Global maximum locus of $1/F_\epsilon(\boldsymbol{y})$ (Theorem 5.1, `KimTsogka2021-arxiv.tex`, lines 556–558 and 609–614)**
   - **Source text**: Theorem 5.1 states that $1/F_\epsilon(\boldsymbol{y})$ attains a maximum of $|\rho_0|$ at $\boldsymbol{y} = \boldsymbol{y}_0$, asserting $|\boldsymbol{x}_n - \boldsymbol{y}_0|^2 / |\boldsymbol{x}_n - \boldsymbol{y}|^2 \le 1$ in the proof (line 611).
   - **Note**: In Eq. (15) (lines 589–594), $F_\epsilon(\boldsymbol{y})$ contains the factor $|\boldsymbol{x}_n - \boldsymbol{y}_0|^2 / |\boldsymbol{x}_n - \boldsymbol{y}|^2$, which is $\ge 1$ when $|\boldsymbol{x}_n - \boldsymbol{y}| \le |\boldsymbol{x}_n - \boldsymbol{y}_0|$ and $< 1$ when $\boldsymbol{y}$ is farther from the flight path than $\boldsymbol{y}_0$. Consequently, $1/F_\epsilon(\boldsymbol{y}) \le |\rho_0|$ holds on the closed sensor-ball intersection $\{y \mid \forall n,\; x_n \ne y \land \|x_n - y\| \le \|x_n - y_0\|\}$ (and attains $|\rho_0|$ at $y_0$), whereas search points strictly farther from all sensors than $y_0$ can yield $1/F_\epsilon(y) > |\rho_0|$ (for instance, when $\epsilon = 1$, $F_1(y) = |\rho_0|^{-1} \cdot N^{-1} \sum_n \|x_n - y_0\|^2 / \|x_n - y\|^2$).
    - **Counterexample and sharp result**:
      - `SubspaceExtrema.thmResolution_global_maximum_counterexample` (`Papers/arxiv_2112_12270/SubspaceExtrema.lean`): on the GOTCHA geometry ($R = 3550$, $H = 7300$, $a = 130$, $M = 20$, $N = 32$) with $y_0 = (0, 0, 0)$, $\epsilon = 1$, and $\rho_0 = 3.4\mathrm{i}$, at $y_{\mathrm{far}} = (0, -1, 0)$ every sensor satisfies $\|x_n - y_0\| < \|x_n - y_{\mathrm{far}}\|$ and $\|\rho_0\| < 1/\|F_1(y_{\mathrm{far}})\|$, while at $y_{\mathrm{near}} = (0, 1, 0)$ every sensor satisfies $\|x_n - y_{\mathrm{near}}\| < \|x_n - y_0\|$ and $1/\|F_1(y_{\mathrm{near}})\| < \|\rho_0\|$.
      - `SubspaceExtrema.inv_imagingFunctionalFOfData_le_norm` and `SubspaceExtrema.inv_imagingFunctionalFOfData_lt_norm` prove the exact upper bound and strict local/near-field peak on $\{y \mid \forall n,\; x_n \ne y \land \|x_n - y\| \le \|x_n - y_0\|\}$.

3. **Squared distance ratio notation (`KimTsogka2021-arxiv.tex`, line 646)**
   - **Source text**: Equation on line 646 displays
     $$\frac{|\boldsymbol{x}_n - \boldsymbol{y}_0|}{|\boldsymbol{x}_n - \boldsymbol{y}|} = \frac{(x_n - x_0)^2 + (L\sin\theta - y_0)^2 + (L\cos\theta)^2}{(x_n - x)^2 + (L\sin\theta - y)^2 + (L\cos\theta)^2} = 1 + O(L^{-1}).$$
   - **Note**: The left-hand side omits the squares on $|\boldsymbol{x}_n - \boldsymbol{y}_0|$ and $|\boldsymbol{x}_n - \boldsymbol{y}|$ (whereas the right-hand side and Eq. (15) contain the squared norms).
   - **Formalization**: `FresnelGeometry.linearFlightPos_sq_dist_ratio_bound` and `FresnelGeometry.linearFlightPos_sq_dist_ratio_isBigO` (`Papers/arxiv_2112_12270/FresnelGeometry.lean`) establish the $1 + O(L^{-1})$ estimate for the squared ratio $\|x_n - y_0\|^2 / \|x_n - y\|^2$.

4. **Fresnel travel-time expansion, look-angle projections, and FWHM leading constants (Eq. (18), Theorem 5.1, `KimTsogka2021-arxiv.tex`, lines 663–668, 697–706, 726–740)**
   - **Source text**: Eq. (18) writes $\Delta\tau_n = (|\boldsymbol{x}_n - \boldsymbol{y}| - |\boldsymbol{x}_n - \boldsymbol{y}_0|)/c = \cos\theta\,(y - y_0)/c + \dots$ (omitting the round-trip factor $2$ from line 603 and writing $\cos\theta$ for $-\sin\theta = -R/L$ and $\sin^2\theta$ for $\cos^2\theta = H^2/L^2$, and line 726 writes $\cos\theta = R/L$ despite lines 538–539 defining $\sin\theta = R/L$ and $\cos\theta = H/L$). This yields asymptotic FWHM constants $6/\pi$ (cross-range) and $\sqrt{3}/\pi$ (range).
   - **Note**: Including the round-trip factor $2$ in $\Delta\tau_n = 2(\|\boldsymbol{x}_n - \boldsymbol{y}\| - \|\boldsymbol{x}_n - \boldsymbol{y}_0\|)/c$ and using the exact look-angle geometry $\sin\theta = R/L$, $\cos\theta = H/L$ halves both leading constants:
     - Cross-range FWHM leading constant: $3/\pi$ rather than $6/\pi$.
     - Range FWHM leading constant: $\sqrt{3}/(2\pi)$ rather than $\sqrt{3}/\pi$.
     - The scaling rates $O(\sqrt{\epsilon}(c/B)(L/a))$ and $O(\sqrt{\epsilon}(c/B)(L/R))$ remain unchanged.
   - **Counterexample and exact results**:
     - `Resolution.fresnel_L663_L665_L726_erratum_witness` (`Papers/arxiv_2112_12270/Resolution.lean`): on the GOTCHA geometry ($R = 3550$, $H = 7300$, $c = 3\times 10^8$), proves $H/L \ne R/L$, establishes the exact derivative $-2(R/L)/c$ of $t \mapsto 2(\|x_{\mathrm{center}} - t e_y\| - \|x_{\mathrm{center}}\|)/c$ at $t = 0$, distinguishes it from $(H/L)/c$ and $(R/L)/c$, and verifies $3/\pi \ne 6/\pi$ and $\sqrt{3}/(2\pi) \ne \sqrt{3}/\pi$.
     - `FresnelGeometry.fresnelTravelTimeApprox` and `FresnelGeometry.linearFlightPos_fresnel_bound` formalize the exact quadratic expansion with remainder $O(L^{-2})$.
     - `LinearResolution.crossRange_fwhm_leading_const` and `LinearResolution.range_fwhm_leading_const` (`Papers/arxiv_2112_12270/LinearResolution.lean`) prove convergence to $3/\pi$ and $\sqrt{3}/(2\pi)$ respectively, alongside `crossRange_fwhm_isBigO` and `range_fwhm_isBigO`.

5. **Aperture step denominator in the cross-range variance derivation (`KimTsogka2021-arxiv.tex`, line 677)**
   - **Source text**: Line 677 writes $x_n = -a/2 + a(n-1)/(N+1)$ directly before displaying $N^{-1}\sum_{n=1}^N (x_n - x_0)^2 = \frac{a^2}{12}\frac{N+1}{N-1} + x_0^2$.
   - **Note**: Line 536 defines $x_n = -a/2 + a(n-1)/(N-1)$, and the closed-form variance identity holds for the $N-1$ step denominator rather than $N+1$.
   - **Counterexample and exact identity**:
     - `Resolution.linearFlightPos_L677_typo_counterexample` (`Papers/arxiv_2112_12270/Resolution.lean`): for $a = 1$, $N = 2$, $x_0 = 0$, the $(N + 1)$ formula gives average squared deviation $5/36$, whereas `linearFlightPos` with $(N - 1)$ gives $1/4 = (1/12)(3/1)$ matching `Resolution.aperture_x_variance`.

6. **Linear Taylor coefficient of the squared inverse local denominator (Theorem 6.1, `KimTsogka2021-arxiv.tex`, lines 905–912)**
   - **Source text**: Lines 906–911 write
     $$\left[1 + \alpha(1-\epsilon)\left(\frac{1}{N}\sum_{n=1}^N (\Delta T_n + \delta\eta_n)^2\right)\right]^{-2} = I_0^2 - \delta\alpha(1-\epsilon)I_0^3\left(\sum_{n=1}^N \Delta T_n \eta_n\right) + O(\delta^2).$$
   - **Note**: Differentiating $q(\delta)^{-2}$ with $q(\delta) = 1 + \alpha(1-\epsilon) N^{-1} \sum_n (\Delta T_n + \delta\eta_n)^2$ at $\delta = 0$ gives $-2 I_0^3 \cdot 2\alpha(1-\epsilon) N^{-1}\sum_n \Delta T_n \eta_n = -4\alpha(1-\epsilon) I_0^3 (N^{-1}\sum_{n=1}^N \Delta T_n \eta_n)$, so the source text omits the factor $4/N$ in the linear term. Because $\mathbb{E}[\eta_n] = 0$, the linear term still integrates to zero and the $O(\sigma^2/\epsilon)$ second-moment and variance conclusions of Theorem 6.1 remain valid.
   - **Counterexample and exact derivative**:
     - `RandomTravelTime.thmRandom_secondMoment_hasDerivAt_zero` (`Papers/arxiv_2112_12270/RandomTravelTime.lean`) proves the exact derivative $-4\alpha(1-\epsilon)I_0^3(N^{-1}\sum_n \Delta T_n \eta_n)$ at $\delta = 0$.
     - `RandomTravelTime.thmRandom_taylor_coeff_erratum_witness` exhibits standing parameters $N = 3 \ge 2$, $\alpha = 1$, $\epsilon = 1/2 \in (0, 1)$, $\Delta T = [1, 0, 0]$, $\eta = [1, 0, 0]$ ($I_0 = 6/7$), where the true derivative is $-144/343$ while the source formula yields $-108/343$.

7. **Half-maximum equation notation in the FWHM derivations (Theorem 5.1, `KimTsogka2021-arxiv.tex`, lines 692 and 724)**
   - **Source text**: Lines 692 and 724 write $1/F_\epsilon(x_0 + \Delta x^\ast, y_0) = 1/(2|\rho_0|)$ and $1/F_\epsilon(x_0, y_0 + \Delta y^\ast) = 1/(2|\rho_0|)$.
   - **Note**: Since the peak of $1/F_\epsilon$ at $(x_0, y_0)$ equals $|\rho_0|$, the half-maximum level is $|\rho_0|/2$ (equivalently $F_\epsilon = 2/|\rho_0|$), and the subsequent algebra on lines 693–700 and 725–733 uses $F_\epsilon = 2/|\rho_0|$ rather than $2|\rho_0|$.
   - **Formalization**: `Resolution.sliceFWHM` and `Resolution.sliceFWHM_spec` (`Papers/arxiv_2112_12270/Resolution.lean`), together with `LinearResolution.crossRange_fwhm_spec` and `LinearResolution.range_fwhm_spec`, formalize the half-maximum crossing at $2/\|\rho_0\| \le F_\epsilon$ ($1/F_\epsilon = \|\rho_0\|/2$).

## Source & Attribution

- **Title**: *High-resolution, quantitative signal subspace imaging for synthetic aperture radar*
- **Author(s)**: Arnold D. Kim, Chrysoula Tsogka
- **Copyright**: Copyright © 2021 Arnold D. Kim, Chrysoula Tsogka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12270 (`arXiv:2112.12270v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, constructions, and theorems of Kim and Tsogka (`arXiv:2112.12270`) completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms:

- **Prony data rearrangement and Born subspace factorization (§§2–4)**: uniform frequency grids, the SAR measurement matrix (Eq. (1)), per-location Hankel Prony blocks (Eqs. (2), (6)), outer-product factorizations for single and multiple non-interacting point targets (Eqs. (7), (8)), block-diagonal SVD structure and regularized pseudoinverse (Eqs. (9), (10)), and the imaging functionals `F_ε` (Eq. (12)) and `R_ε` (Eq. (14)).
- **Complex reflectivity recovery (Theorem 5.2) and two-stage imaging**: exact single-target subspace decomposition (Eqs. (15), (16)), recovery `1 / F_ε(y₀) = |ρ₀|` and `1 / R_ε(y₀) = ρ₀` (under independent regularization parameters `ε₁, ε₂`), and explicit multi-target pseudoinverse witnesses.
- **Resolution analysis for a linear flight path (Theorem 5.1, §5)**: exact equispaced Dirichlet kernel formula, closed-form aperture variance, non-asymptotic and asymptotic directional slice FWHM estimates, corrected Fresnel travel-time expansion (Eq. (18)) and `O(L⁻¹)` squared distance-ratio bounds, cross-range resolution `Δx* = O(√ε (c/B) (L/a))` and range resolution `Δy* = O(√ε (c/B) (L/R))` with exact leading constants `3 / π` and `√3 / (2 π)`, and local/near-field maximum vs. far-field counterexample on `1 / F_ε`.
- **Random travel-time stability and random media (§§6–7)**: non-asymptotic and `O(σ² / ε)` expectation and variance bounds (Theorem 6.1, Corollary 6.1.1) for both the stretched local quadratic functional and the exact trigonometric Born Prony-SVD functional `1 / F_ε`, random-medium Green's function (Eq. (21)) and ray-integral travel-time perturbation model (Eqs. (22), (24), (25)), end-to-end ray-media Prony-SVD stability (`bornPerturbed_rayMedia_stability`), and GOTCHA parameter joint non-vacuity and two-stage recovery witnesses.

For statement and constant discrepancies identified against the compiled LaTeX source (and their compiling Lean witnesses), see `## Formalization Notes`. Experimental numerical plots and empirical least-squares curve fits from Section 7 are outside the formal theorem scope; the GOTCHA parameter configuration and exact theoretical formulas are verified via dedicated witness theorems.

## Modules

All declarations in `Papers/arxiv_2112_12270/` reside strictly inside `namespace Papers.arxiv_2112_12270`.

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2112_12270.lean](Papers/arxiv_2112_12270/) | Top-level umbrella module exporting the formalization |
| [PronySAR.lean](Papers/arxiv_2112_12270/PronySAR.lean) | SAR data matrix, Prony Hankel blocks, Born outer products, SVD pseudoinverse, `F_ε`/`R_ε`, and Theorem 5.2 |
| [RandomTravelTime.lean](Papers/arxiv_2112_12270/RandomTravelTime.lean) | Travel-time perturbation model, local quadratic `O(σ² / ε)` stability (Theorem 6.1), Dirichlet Taylor expansion, and Corollary 6.1.1 |
| [RandomMedia.lean](Papers/arxiv_2112_12270/RandomMedia.lean) | Exact trigonometric stability, random-medium Green's function Prony-SVD bridges, ray-integral model (Eq. (22)), and end-to-end stability (`bornPerturbed_rayMedia_stability`) |
| [Benchmarks.lean](Papers/arxiv_2112_12270/Benchmarks.lean) | GOTCHA geometry checks, flat-media scaling witness, discrete travel-time noise model, and joint non-vacuity witnesses (§7) |
| [Resolution.lean](Papers/arxiv_2112_12270/Resolution.lean) | Equispaced Dirichlet kernel ratio, linear flight path variance, unified directional slice FWHM specification, and Fresnel discrepancy witness |
| [FresnelGeometry.lean](Papers/arxiv_2112_12270/FresnelGeometry.lean) | Corrected Fresnel travel-time expansion, `O(L⁻¹)` squared distance-ratio estimates, and slice error dominator limits |
| [LinearResolution.lean](Papers/arxiv_2112_12270/LinearResolution.lean) | Cross-range and range non-asymptotic/asymptotic FWHM bounds and corrected leading constants `3 / π` and `√3 / (2 π)` (Theorem 5.1) |
| [SubspaceExtrema.lean](Papers/arxiv_2112_12270/SubspaceExtrema.lean) | Single-target maximum and strict-peak bounds for `1 / F_ε`, GOTCHA global-maximum counterexample, two-stage recovery, and two-target pseudoinverse witness |
