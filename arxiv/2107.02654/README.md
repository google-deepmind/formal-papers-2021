# Formalization of `arXiv:2107.02654v3` (`SplittingHMC_New.tex`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and labels below refer to the compiled source `SplittingHMC_New.tex` (`arXiv:2107.02654v3`), excluding commented-out draft passages.

### 1. Index Limit and Expectation Scaling for Multi-Step Gaussian Energy Error (Section 3.1)

* **Source locations (`arXiv:2107.02654v3`)**: Eq. (3.8) (line 346), Theorem 3.2 (lines 358–367), and Theorem 3.3 (lines 420–424).
* **Note**:
  1. Eq. (3.8) writes $\Delta_2^{(N)} := H(\mathbf{Y}_N) - H(\mathbf{Y}_0) = \sum_{n=0}^N \Delta_2^{(n,h)}$, whereas the telescoping sum has $N$ steps indexed $n = 0, \dots, N - 1$.
  2. Theorems 3.2 and 3.3 state $\mathbb{E}(\Delta_2^{(N)}) = \frac{N}{2} \left(\sigma + \frac{1}{\sigma}\right)^2 \mathrm{e}_h^2$ (iff $\mathrm{e}_h = 0$) and $\mathbb{E}(\Delta_2^{(N)}) = N \sin^2(h_{\chi_h}) \rho(h)$. The proof treats $\mathbf{Y}_n$ for every $n$ as having zero-mean uncorrelated covariance $\mathcal{D}_2$ (`\mathbb{E}(Q_n^2) = \alpha^2`, `\mathbb{E}(P_n^2) = \beta^2`, `\mathbb{E}(Q_n P_n) = 0`), which holds at $n = 0$ (hence the stated formulas hold at $N = 1$ and $N = 0$), but does not remain invariant for $n \ge 1$ when $\mathrm{e}_h \ne 0$.
  3. By exact Chebyshev polynomial powers $\mathcal{M}_2^N$ (`linearMap2_pow`), the exact $N$-step expectation over $\mathcal{N}(0, \alpha^2) \otimes \mathcal{N}(0, \beta^2)$ for all $N \ge 0$ is
     $$\mathbb{E}(\Delta_2^{(N)}) = \frac{1}{2} \left(U_{N-1}(\mathrm{p}_h)\right)^2 \left(\sigma + \frac{1}{\sigma}\right)^2 \mathrm{e}_h^2,$$
     and when $\lvert \mathrm{p}_h \rvert < 1$ this equals $\sin^2(N h_{\chi_h})\,\rho(h)$ (matching Blanes et al., Proposition 4.3, with $\sin^2(N h_{\chi_h})$ inside $\sin^2$ rather than multiplying by $N$). Moreover, when $N \ge 2$ and $U_{N-1}(\mathrm{p}_h) = 0$, one can have $\mathbb{E}(\Delta_2^{(N)}) = 0$ even with $\mathrm{e}_h \ne 0$.
  4. In Theorem 3.3 (line 421), the stability assumption is written $\lvert \mathcal{M}_2^{(h,\sigma)} \rvert < 1$, whereas the proof (line 429) uses $\lvert \mathrm{p}_h \rvert < 1$ (which is equivalent to complex-conjugate unit-modulus eigenvalues since $\det \mathcal{M}_2 = 1$).
* **Lean counterexamples and repairs (`LinearMaps.lean`)**:
  * Counterexamples at $N = 2$ with $\alpha = \beta = 1$, $\mathrm{p}_h = 1/2$, $\mathrm{q}_h = 7/8$, $\mathrm{e}_h = 1/8$ (velocity Störmer–Verlet at $h = 1$, $\det = 1$, $U_1(1/2) = 1$, actual expectation $1/32$ vs. $1/16$): `Papers.arxiv_2107_02654.expectation_energyErrorN_linear_counterexample` and `Papers.arxiv_2107_02654.expectation2_linear_counterexample`.
  * Vanishing $N = 2$ expectation with $\mathrm{e}_h = 3/4 \ne 0$ at $\mathrm{p}_h = 0$: `Papers.arxiv_2107_02654.expectation_energyErrorN_zero_with_e_ne_zero`.
  * Sharp amended statements: `Papers.arxiv_2107_02654.expectation_energyErrorStep`, `Papers.arxiv_2107_02654.expectation_energyErrorN`, `Papers.arxiv_2107_02654.expectation_energyErrorN_eq_zero_iff`, `Papers.arxiv_2107_02654.expectation2_energyErrorStep`, and `Papers.arxiv_2107_02654.expectation2_energyErrorN`.

### 2. Typographical Signs and Exponents in Multivariate / `nSP2S` Algebra (Sections 3.2, 4.1, 4.2)

* **Source locations (`arXiv:2107.02654v3`)**: Eq. (3.17) (lines 585–592), Section 4.1 (lines 663, 668), and Section 4.2 (lines 688, 701, 728).
* **Statement discrepancies**:
  1. In Eq. (3.17) (lines 587–590), the diagonal blocks of $\mathcal{E}_{2d}^{(h)} = (\mathcal{K}_{2d}^{(h)})^T \mathcal{K}_{2d}^{(h)} - \mathcal{D}_{2d}^{-1}$ print $D_\alpha$ and $D_\beta$ without inverse exponents; the exact identity uses $D_\alpha^{-1}$ and $D_\beta^{-1}$ (`energyErrorMatrixMulti_eq_of_E_eq_zero`). When $\mathrm{P}_h^2 + \mathrm{Q}_h^2 = I_d$, both yield $0_{2d \times 2d}$.
  2. Section 4.2 (line 701) swaps $\sigma^2$ and $1$ in the polynomial coefficients of $\mathrm{q}_h$ compared to $\sigma = \beta / \alpha$ and Section 4.3 (line 851). The exact coefficient matching $\mathcal{M}_2^{(h, \sigma)}$ and the unit-determinant relation ($\det \mathcal{M}_2 = 1$) is `nsp2sQ` from Section 4.3 (`Splitting.lean`); the Section 4.2 expression differs at $\sigma = 3/2, b = 1/5, h_\sigma = 1/6$ (`Papers.arxiv_2107_02654.nsp2sQ_sec42_discrepancy`).
  3. Section 4.1 (line 663) writes $h_\sigma \le 2$ alongside $\mathrm{p}_h^2 - 1 < 0$; strict inequality $\mathrm{p}_h^2 - 1 < 0$ requires $0 < h_\sigma < 2$ (`sv_stable`, since at $h_\sigma = 2$, $\mathrm{p}_h = -1$).
  4. Lines 668 and 728 rewrite $\frac{N}{32} h_\sigma^6$ as $T^* (h_\sigma / 2)^5$, omitting the factor $(\alpha \beta)^{-1}$ when $\alpha \beta \ne 1$ (since $T^* = N h = N \alpha \beta h_\sigma$). The exact coefficient is `(1 / 2) * (σ + σ⁻¹)^2 * svE hσ σ ^ 2 = (1 / 32) * hσ ^ 6` (`svE_expectation_factor`).
  5. Section 4.2 (line 688) mentions $b = 0, 1/2$ as reducing to velocity and position Störmer–Verlet in that order; for the `nSP2S` splitting (`nsp2sUni`) starting with $\varphi^{[\mathbf{Q}]}_{bh}$, $b = 0$ yields position Störmer–Verlet (`nsp2sUni_zero`) and $b = 1/2$ yields velocity Störmer–Verlet (`nsp2sUni_half`).

### 3. Upper Boundary `b = 1/4` in Theorems 4.2, 4.3, and 4.4 (Sections 4.2–4.3)

* **Source locations (`arXiv:2107.02654v3`)**: Theorem 4.2 (lines 762–779), Theorem 4.3 (lines 782–797), and Theorem 4.4 (lines 832–857).
* **Note**: The theorems include the upper endpoint $b = 1/4$, asserting both exact energy preservation and the strict stability condition Eq. (4.7) ($h_b < \min\{\sqrt{2/b}, \sqrt{2/(1/2-b)}\}$, i.e., $\mathrm{p}_{h_b}^2 - 1 < 0$). At $b = 1/4$, one has equality $h_{1/4} = \sqrt{8} = \min\{\sqrt{2/b}, \sqrt{2/(1/2-b)}\}$, $\mathrm{p}_{h_{1/4}} = -1$ (so $\mathrm{p}_{h_{1/4}}^2 - 1 = 0$), and $\mathcal{M} = -I$. Thus $b = 1/4$ remains energy-preserving and Lyapunov-bounded (period $2$), while strict $\mathrm{p}_{h_b}^2 - 1 < 0$ holds on the half-open interval $\frac{3-\sqrt{5}}{4} < b < \frac{1}{4}$.
* **Lean verification (`Splitting.lean`)**: `Papers.arxiv_2107_02654.thm_Th2_energy_preserving`, `Papers.arxiv_2107_02654.thm_Th2_strict_stability`, `Papers.arxiv_2107_02654.thm_Th2_boundary_quarter`, and `Papers.arxiv_2107_02654.thm_multi_nsp2sTilde`.

### 4. Covariance Hypothesis in Theorem 5.1 (Section 5)

* **Source location (`arXiv:2107.02654v3`)**: Theorem 5.1 (lines 911–916).
* **Note**: The theorem states that the unrescaled splitting method (`nsp2sMulti`) with $h = h_b$ preserves $H(\mathbf{Q}, \mathbf{P}) = \frac{1}{2}\mathbf{P}^T D_\beta^{-1}\mathbf{P} + \frac{1}{2}\mathbf{Q}^T D_\beta^{-1}\mathbf{Q}$ whenever $U(\mathbf{Q}) = \frac{1}{2}\mathbf{Q}^T D_\beta^{-1}\mathbf{Q}$, arguing that $\Sigma = D_\beta^{1/2} D_\beta^{-1/2} = I_d$ makes the unrescaled splitting reduce to the rescaled multivariate splitting (`nsp2sTildeMulti`). However, the unrescaled splitting advances via $D_\beta^{-1}\mathbf{P}$ and $-D_\beta^{-1}\mathbf{Q}$, whereas the rescaled splitting with $\Sigma = I_d$ advances via $\mathbf{P}$ and $-\mathbf{Q}$. Consequently, the two coincide with $h = h_b$ when $D_\beta = I_d$ (the unit-covariance setting noted on line 917 and used in Sections 6.3–6.5), or for isotropic $D_\beta = c^2 I_d$ ($c \ne 0$) under the scaled step size $h = c^2 h_b$. When $D_\beta = 4 I_1 \ne I_1$, unscaled $h = h_b$ does not preserve $H$.
* **Lean counterexample and repairs (`GenericAndModels.lean`)**:
  * Counterexample ($d = 1$, $\alpha = \beta = 2$, $b = 1/5 \in (b_{\min}, b_{\max}]$, $h = h_{1/5} = \sqrt{5/3}$, $q_0 = 1$, $p_0 = 0$): `Papers.arxiv_2107_02654.thm_multi_generic_new_counterexample`.
  * Sharp positive theorems: `Papers.arxiv_2107_02654.thm_multi_generic_unit` ($D_\beta = I_d$, $h = h_b$) and `Papers.arxiv_2107_02654.thm_multi_generic_isotropic` ($D_\beta = c^2 I_d$, $h = c^2 h_b$).

### 5. Stability-Optimal Parameter $b_{\mathrm{stab}}$ and Logistic-Regression Scaling (Sections 5.1 and 6.5)

* **Source locations (`arXiv:2107.02654v3`)**: Section 5.1 item 3 (line 935) and Section 6.5 (line 1230).
* **Statement discrepancies**:
  1. Item 3 of Section 5.1 lists $b_{\mathrm{stab}} \approx 0.2008$ ($h_{b_{\mathrm{stab}}} \approx 1.3432$) as solving $\mathrm{p}_{h_b}^2 = 0$. The unique root of $\mathrm{p}_{h_b} = 0$ in $(b_{\min}, b_{\max}]$ lies in $(0.2039, 0.2040)$ (`bStab_spec`, `bStab_unique`, corresponding to $h_{b_{\mathrm{stab}}} \approx 1.5254$), whereas at $b = 0.2008$ one has $\mathrm{p}_{h_{0.2008}} > 0.19 \ne 0$ (`nsp2sP_paper_2008_ne_zero`).
  2. Section 6.5 (line 1230) writes that setting $\sigma = 1$ in $U(\mathbf{Q}) = \frac{1}{2}\mathbf{Q}^T\mathbf{Q} + \sum_{k=1}^n \log(1 + \exp(\sigma \mathbf{x}_k^T \mathbf{Q})) - \sigma \mathbf{Q}^T X^T \mathbf{Y}$ gives the same potential on the scaled dataset $\tilde{X} = X / \sigma$. Because $\sigma$ multiplies $X$, equivalence requires $\tilde{X} = \sigma X$ (`logRegPotentialScaled_eq_smul_one`), whereas $\tilde{X} = X / \sigma$ differs (`logRegPotentialScaled_div_sigma_counterexample`).

## Source & Attribution

- **Title**: Novel energy-preserving splitting integration for Hamiltonian Monte Carlo method
- **Authors**: Fasma Diele, Carmela Marangi, Cristiano Tamborrino, Cristina Tarantino
- **Copyright**: Copyright © 2021 the author(s), retained under the Creative Commons Attribution 4.0 International License
- **Source**: [https://arxiv.org/abs/2107.02654](https://arxiv.org/abs/2107.02654) (`arXiv:2107.02654v3`, primary compiled source `SplittingHMC_New.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material and this adapted formalization are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2107_02654.lean`, `LinearMaps.lean`, `Splitting.lean`, `GenericAndModels.lean`) and accompanying documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs were translated into Lean 4 using canonical `Mathlib` and `PaperLib` carriers, with explicit statement adjustments and counterexamples documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical results in Sections 2–5 and the analytical model transformations in Section 6 of `arXiv:2107.02654v3` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Covered**: Univariate and multivariate Gaussian Hamiltonian dynamics and exact periodic flows; parametrization of volume-preserving and momentum-flip reversible `2 × 2` and `2d × 2d` linear integrators; eigenvalue stability criteria; single-step and exact Chebyshev `N`-step expected energy error over `𝓝(0, α²) ⊗ 𝓝(0, β²)`; shadow-Hamiltonian expectations; velocity and position Störmer–Verlet splittings; the one-parameter `nSP2S` splitting family, energy-error polynomial `R(b, h)`, step-size curve `h_b`, stability and exact energy preservation for univariate and rescaled multivariate Gaussian targets; Metropolis acceptance rate `= 1`; generic-target step-size specialization; classical parameter choices (`b_max`, `b_BCS`, `b_stab`, `b_ML`) and adaptive `b`-reduction invariants; and exact coordinate/gradient reductions for the `S_{95}` bivariate Gaussian, Log-Gaussian Cox point-process model, and Bayesian logistic regression.
- **Outside mathematical scope (not formalized)**: Empirical Monte Carlo trajectory experiments, effective sample size (ESS) timings, plots (Figures 1–7), and external empirical datasets (*Ailanthus altissima* spatial points and UCI classification datasets) in Section 6.

## Section-to-Module Mapping

| Paper section / result | Lean module | Key declarations (`Papers.arxiv_2107_02654.*`) |
|:--- |:--- |:--- |
| Section 2: HMC dynamics, unit oscillator period, momentum-flip reversibility | [`LinearMaps.lean`](Papers/arxiv_2107_02654/LinearMaps.lean), [`GenericAndModels.lean`](Papers/arxiv_2107_02654/GenericAndModels.lean) | `univariateExactFlow_periodic_unit`, `IsMomentumFlipReversible2`, `metropolisAcceptProb`, `metropolisAcceptProb_eq_one_iff` |
| Section 3.1 (Theorems 3.1–3.3): univariate linear maps & expectations | [`LinearMaps.lean`](Papers/arxiv_2107_02654/LinearMaps.lean) | `univariateHamiltonian`, `univariateExactFlow`, `linearMap2`, `energyErrorMatrix2`, `univariate_energy_preserving_of_e_eq_zero`, `linearMap2_pow`, `expectation_energyErrorStep`, `expectation_energyErrorN`, `expectation2_energyErrorStep`, `expectation2_energyErrorN` |
| Section 3.2: multivariate Gaussian Hamiltonian & symplectic/reversible maps | [`Splitting.lean`](Papers/arxiv_2107_02654/Splitting.lean) | `multivariateHamiltonian`, `massBlockDiag`, `multiLinearMap`, `multiLinearMap_mem_symplecticGroup`, `det_multiLinearMap`, `multiLinearMap_reversible`, `energyErrorMatrixMulti`, `multi_energy_preserving_of_E_eq_zero` |
| Section 4.1: velocity & position Störmer–Verlet splitting | [`Splitting.lean`](Papers/arxiv_2107_02654/Splitting.lean) | `phiQUni`, `phiPUni`, `stormerVerletUni`, `stormerVerletUni_eq_splittingStep`, `svMatrix`, `svMatrix_eq_tildeM`, `sv_stable`, `svE_expectation_factor`, `sv_not_energy_preserving` |
| Section 4.2 (Theorems 4.1–4.3): `nSP2S` family, `R(b, h)`, `h_b`, stability & energy preservation | [`Splitting.lean`](Papers/arxiv_2107_02654/Splitting.lean) | `nsp2sWeights`, `nsp2sUni`, `isSymplecticFDerivAt_nsp2sUni`, `nsp2sUni_neg_self`, `energyPolyR`, `thm_Th1_energy_preserving`, `stepSizeHb`, `thm_Th2_energy_preserving`, `thm_Th2_strict_stability`, `nsp2sTildeUni`, `thm_corollary_tilde_energy_preserving` |
| Section 4.3 (Theorem 4.4): multivariate rescaled `nSP2S` | [`Splitting.lean`](Papers/arxiv_2107_02654/Splitting.lean) | `nsp2sTildeMulti`, `nsp2sMulti`, `nsp2sTildeMulti_eq_mulVec`, `thm_multi_nsp2sTilde` |
| Section 5 (Theorem 5.1, Section 5.1, Algorithm 3): generic step size & adaptive `b` | [`GenericAndModels.lean`](Papers/arxiv_2107_02654/GenericAndModels.lean) | `thm_multi_generic_unit`, `thm_multi_generic_isotropic`, `bBCS`, `bStab`, `bML`, `leadingErrorObj_bML_lt`, `adaptiveFactorSeq`, `adaptive_b_invariant`, `tendsto_adaptiveParamB_of_rejections` |
| Section 6.1, 6.3–6.5: `S_{95}` bivariate Gaussian, Log-Gaussian Cox, Bayesian logistic regression | [`GenericAndModels.lean`](Papers/arxiv_2107_02654/GenericAndModels.lean) | `bivCov95`, `bivEigVec_diag_bivCov95`, `bivCov95_nsp2sTilde_energy_preserving`, `lgcPotentialOrig_eq_perturbed`, `hasFDerivAt_lgcPerturbation`, `logReg_logLikelihood_eq`, `logRegPotentialScaled_eq_smul_one`, `hasFDerivAt_logRegPerturbation` |
| Umbrella export | [`../arxiv_2107_02654.lean`](Papers/arxiv_2107_02654/) | Re-exports `LinearMaps`, `Splitting`, `GenericAndModels` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2107_02654
lake exe module-system PaperLib Papers
```
