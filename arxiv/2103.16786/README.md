# Robust Beamforming Design for Covert Communications (`arXiv:2103.16786v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled TeX source `Robust_covert.tex` (`arXiv:2103.16786v1`, Shuai Ma et al.).

### 1. Unnormalized Orthogonal Projector in Zero-Forcing Beamforming (Section III-B)

- **Source location**: `Robust_covert.tex`, Section III-B, lines 767–774.
- **Compiled statement**: With $\mathbf{H}_{w,c} \triangleq [\mathbf{h}_w, \mathbf{h}_c] \in \mathbb{C}^{N \times 2}$, the source defines
  $$\Pi_{w,c}^\perp \triangleq \mathbf{I} - \frac{\mathbf{H}_{w,c}\mathbf{H}_{w,c}^H}{\|\mathbf{H}_{w,c}\|^2}$$
  and substitutes $\mathbf{w}_b = \sqrt{P_{\mathrm{total}} - P_c}\,\frac{\Pi_{w,c}^\perp \mathbf{h}_b}{\|\Pi_{w,c}^\perp \mathbf{h}_b\|}$ as a zero-forcing beamformer satisfying $\mathbf{h}_w^H \mathbf{w}_b = 0$ and $\mathbf{h}_c^H \mathbf{w}_b = 0$.
- **Note**: For a two-column matrix $\mathbf{H}_{w,c}$, the orthogonal projector onto $(\mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\})^\perp$ is $\mathbf{I} - \mathbf{H}_{w,c}(\mathbf{H}_{w,c}^H \mathbf{H}_{w,c})^{-1}\mathbf{H}_{w,c}^H$ (when $\mathbf{h}_w, \mathbf{h}_c$ are linearly independent; more generally $\mathbf{I} - \mathbf{H}_{w,c}\mathbf{H}_{w,c}^\dagger$). Dividing instead by any scalar matrix norm squared $\|\mathbf{H}_{w,c}\|^2$ (such as the Frobenius norm squared $\|\mathbf{H}_{w,c}\|_F^2 = \|\mathbf{h}_w\|^2 + \|\mathbf{h}_c\|^2$) leaves nonzero components along $\mathbf{h}_w$ and $\mathbf{h}_c$:
  - Even for orthonormal columns $\mathbf{h}_w = (1,0,0)^T$, $\mathbf{h}_c = (0,1,0)^T$, and $\mathbf{h}_b = (1,1,1)^T$ on $N = 3$ antennas, $\|\mathbf{H}_{w,c}\|_F^2 = 2 \ne 1$, giving $\Pi_{w,c}^{\mathrm{paper}} \mathbf{h}_b = (\frac{1}{2}, \frac{1}{2}, 1)^T$, which violates both $\mathbf{h}_w^H \mathbf{w}_b = 0$ and $\mathbf{h}_c^H \mathbf{w}_b = 0$.
  - More generally, when $\|\mathbf{h}_w\| \ne \|\mathbf{h}_c\|$ (e.g. $\mathbf{h}_w = (1,0,0)^T$, $\mathbf{h}_c = (0,2,0)^T$), **no** scalar constant $c \in \mathbb{R}$ makes $(\mathbf{I} - c\,\mathbf{H}_{w,c}\mathbf{H}_{w,c}^H)\mathbf{h}_b$ orthogonal to both $\mathbf{h}_w$ and $\mathbf{h}_c$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2103_16786.paper_zf_projector_counterexample` (`Papers/arxiv_2103_16786/ZeroForcing.lean`)
  - `Papers.arxiv_2103_16786.paper_zf_projector_scalar_norm_counterexample` (`Papers/arxiv_2103_16786/ZeroForcing.lean`)
- **Formal repair**: Replaced `paperRawProj` with the exact orthogonal projection `zfOrthProj` (`Submodule.starProjection` onto $(\mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\})^\perp$), proving exact orthogonality (`channelInner_left_zfOrthProj`, `channelInner_right_zfOrthProj`), global optimality of `zfOptBeamformer` for Bob's ZF subproblem (`Robust_covert.tex:746-752`, `channelGain_le_zfOptBeamformer`), and asymptotic multiplexing gain $1$ (`zf_multiplexing_gain`).

### 2. Omitted Slater Strict-Feasibility Condition in Complex $\mathcal{S}$-Procedure (Section IV-A, Lemma 2)

- **Source location**: `Robust_covert.tex`, Section IV-A, Lemma 2, lines 883–899.
- **Compiled statement**: For quadratic forms $f_m(\mathbf{x}) = \mathbf{x}^H \mathbf{A}_m \mathbf{x} + 2\mathrm{Re}\{\mathbf{b}_m^H \mathbf{x}\} + c_m$ ($m \in \{1, 2\}$) with Hermitian $\mathbf{A}_m$, Lemma 2 asserts unconditionally that $(f_1(\mathbf{x}) \le 0 \implies f_2(\mathbf{x}) \le 0) \iff \exists \eta \ge 0,\; \eta \begin{bmatrix} \mathbf{A}_1 & \mathbf{b}_1 \\ \mathbf{b}_1^H & c_1 \end{bmatrix} - \begin{bmatrix} \mathbf{A}_2 & \mathbf{b}_2 \\ \mathbf{b}_2^H & c_2 \end{bmatrix} \succeq \mathbf{0}$.
- **Note**: The forward implication requires Slater's strict feasibility hypothesis $\exists \mathbf{x}_0 \in \mathbb{C}^N,\; f_1(\mathbf{x}_0) < 0$. Without strict feasibility, the implication $f_1(\mathbf{x}) \le 0 \implies f_2(\mathbf{x}) \le 0$ can hold while no $\eta \ge 0$ satisfies the $(N+1) \times (N+1)$ LMI, even for $N = 1$ with Hermitian matrices $\mathbf{A}_1, \mathbf{A}_2$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2103_16786.sProcedure_missing_slater_counterexample` (`Papers/arxiv_2103_16786/RobustWCSI.lean`)
- **Formal repair**: Included explicit strict feasibility `(hSlater : ∃ x₀, Matrix.complexInhomogQuad A₁ b₁ c₁ x₀ < 0)` in `sProcedure_complex_iff`, and proved unconditional LMI sufficiency separately in `sProcedure_lmi_implies`. In the paper's ellipsoidal robust LMI constraints (`Robust_covert.tex:905-916`), strict feasibility holds automatically at $\Delta\mathbf{h}_w = \mathbf{0}$ because $v_w > 0$ (`Robust_covert.tex:526`).

### 3. Minor Notation and Tacit-Assumption Notes

- **Omitted $\mathrm{Re}\{\cdot\}$ in cross terms (`Robust_covert.tex:850-853`)**: The display equations write $2\Delta\mathbf{h}_w^H \widehat{\mathbf{W}}_1 \hat{\mathbf{h}}_w$ and $2\Delta\mathbf{h}_w^H \widetilde{\mathbf{W}}_1 \hat{\mathbf{h}}_w$ without $\mathrm{Re}\{\cdot\}$; because $\widehat{\mathbf{W}}_1$ and $\widetilde{\mathbf{W}}_1$ are Hermitian, the cross term in $(\hat{\mathbf{h}}_w + \Delta\mathbf{h}_w)^H \mathbf{M} (\hat{\mathbf{h}}_w + \Delta\mathbf{h}_w)$ equals $\Delta\mathbf{h}_w^H \mathbf{M} \hat{\mathbf{h}}_w + \hat{\mathbf{h}}_w^H \mathbf{M} \Delta\mathbf{h}_w = 2\mathrm{Re}\{\Delta\mathbf{h}_w^H \mathbf{M} \hat{\mathbf{h}}_w\}$ (`quadFormTrace_add_eq_complexInhomogQuad`).
- **Tacit $\lambda_1 > \lambda_0$ assumption in Section IV-C (`Robust_covert.tex:997-1023`)**: Dividing through by $(\lambda_1 - \lambda_0)/(\lambda_0 \lambda_1)$ in the log-likelihood ratio equivalence and writing $P(\mathcal{D}_1 \mid \mathcal{H}_0) = (\lambda_1/\lambda_0)^{-\lambda_1/(\lambda_1-\lambda_0)}$ assumes $\lambda_1 > \lambda_0$ (made explicit as `hlt : lam0 < lam1` in `WillieDetection.lean`).
- **Domain & extended-real formulation of Lemma 1 (`Robust_covert.tex:603-610`, Appendix A `Robust_covert.tex:1272-1332`)**: Because the supremum over an empty feasible set equals $-\infty$ in extended reals (whereas Mathlib's `ConcaveOn ℝ` requires a real-valued codomain where `sSup ∅ = 0`), `PerfectWCSI.lean` proves both real-valued concavity on the convex feasible SINR threshold set (`convex_perfectSdrFeasibleSet`, `concaveOn_lemma1Obj`) and extended-real Jensen concavity on $[0, \infty)$ (`lemma1ExtendedObj_jensen` in `EReal`).

## Source & Attribution

- **Title**: *Robust Beamforming Design for Covert Communications*
- **Author(s)**: Shuai Ma, Yunqi Zhang, Hang Li, Songtao Lu, Naofal Al-Dhahir, Sha Zhang, Shiyin Li
- **Copyright**: Copyright © 2021 Shuai Ma, Yunqi Zhang, Hang Li, Songtao Lu, Naofal Al-Dhahir, Sha Zhang, Shiyin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16786 (`arXiv:2103.16786v1`); arXiv cs.IT / math.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical formulations, theorems, lemmas, algorithm invariants, and analytic bounds of `arXiv:2103.16786v1` (`Robust_covert.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Formalized mathematical scope:
- **Section II (System Model)**: Achievable rates at Carol and Bob, Willie's circularly symmetric complex Gaussian distributions $\mathcal{CN}(0, \lambda_0)$ and $\mathcal{CN}(0, \lambda_1)$, exact KL divergence formulas, Pinsker's inequality covertness bounds, total variation lower bounds, and ellipsoidal CSI uncertainty sets.
- **Section III & Appendix A (Perfect WCSI)**: Zero-KL covert beamforming equivalence, SINR epigraph reformulation and optimality equivalence, semidefinite relaxation (SDR) lifting and rank-one reconstruction, feasibility set convexity and concavity of $g(r_b)$ (Lemma 1 and Appendix A), and Algorithm 1 bisection bracket preservation and geometric convergence.
- **Section III-B (Zero-Forcing Design)**: Joint zero-forcing feasibility, decoupled cover SDR and Bob SOCP reformulations, $N \ge 3$ antenna necessity/sufficiency, repaired orthogonal projector onto $(\mathrm{span}\{\mathbf{h}_w, \mathbf{h}_c\})^\perp$, Cauchy-Schwarz optimality of the closed-form ZF beamformer, high-SNR multiplexing gain limit equal to $1$, and counterexamples to the source's scalar-norm projector expression (see `## Formalization Notes`).
- **Sections IV-A, IV-B & V-B (Imperfect WCSI & KL Asymmetry)**: Uniqueness and monotonicity of Gaussian KL sublevel roots $\bar{a}(\varepsilon) \le 1 \le \bar{b}(\varepsilon)$, strict interval nesting and strict forward/reverse KL asymmetry in the $\lambda_1 > \lambda_0$ regime, complex $\mathcal{S}$-procedure (Lemma 2 with explicit Slater strict-feasibility condition plus missing-Slater counterexample; see `## Formalization Notes`), exact LMI reformulations over ellipsoidal uncertainty, conservative SDR covertness soundness, reverse-KL LMI equivalence, and Algorithm 2 bisection convergence.
- **Section IV-C (Ideal Detection Performance of Willie)**: Equivalence between Willie's likelihood-ratio test and energy threshold $|y_w|^2 > \phi^*$ (explicitly under the tacit $\lambda_1 > \lambda_0$ regime), Neyman-Pearson optimality over all measurable decision regions, exponential energy CDFs, closed-form false alarm and missed detection probabilities, exact identity $\xi^* = 1 - V_T(p_0, p_1)$, and covertness lower bounds.

Outside scope: numerical Monte-Carlo simulation plots, MATLAB runtime benchmarks (Section V, Tables/Figures), and numerical solver runtime heuristics (CVX interior-point iteration counts and Gaussian randomization sampling heuristics).

## Module Map

| Module | Source Correspondence | Key Declarations |
|:--- |:--- |:--- |
| `SystemModel.lean` | Section II (`Robust_covert.tex:384-526`), Section III-A (`Robust_covert.tex:575-580`) | `rateCarolH0`, `rateCarolH1`, `rateBob`, `willieMeasure`, `toReal_klDiv_willieMeasure_eq`, `covertness_of_klDiv_le`, `ellipsoidalUncertaintySet`, `exists_vec_outerSelf_of_posSemidef_rank_one` |
| `PerfectWCSI.lean` | Section III-A, Lemma 1, Algorithm 1, Appendix A (`Robust_covert.tex:530-655, 1272-1332`) | `IsPerfectCovertFeasible`, `isPerfectCovert_optimal_iff_epigraph`, `IsPerfectSdrFeasible`, `concaveOn_lemma1Obj`, `lemma1ExtendedObj_jensen`, `bisectionRun_sdr_contains_feasible`, `exists_perfectCovertAndSdrFeasible_witness` |
| `ZeroForcing.lean` | Section III-B (`Robust_covert.tex:664-785`) | `IsZeroForcingFeasible`, `isZFBobSocpFeasible_optimality_iff`, `zfOrthSubmodule_eq_bot_of_card_le_two`, `zfOrthProj`, `channelGain_le_zfOptBeamformer`, `zf_multiplexing_gain`, `paper_zf_projector_counterexample`, `exists_zeroForcing_witness` |
| `KLSublevel.lean` | Sections IV-A, IV-B, V-B (`Robust_covert.tex:823-832, 973-980, 1237-1241`) | `klLowerRoot`, `klUpperRoot`, `klDivReal_le_iff_ratio_mem_Icc`, `klDivReal_rev_le_iff_inv_roots`, `klDivReal_lt_rev_of_lt`, `klUpperRoot_inv_lt_klLowerRoot` |
| `RobustWCSI.lean` | Sections IV-A, IV-B, Lemma 2, Algorithm 2 (`Robust_covert.tex:801-980`) | `sProcedure_complex_iff`, `sProcedure_missing_slater_counterexample`, `robustLowerLMI_iff`, `robustUpperLMI_iff`, `robustSdrFeasible_klDiv_le`, `robustRankOne_covert_guarantee`, `reverseKL_lmi_iff`, `bisectionRun_robustSdr_contains_feasible`, `exists_robustSdrFeasible_witness` |
| `WillieDetection.lean` | Section IV-C (`Robust_covert.tex:982-1028`) | `willieOptimalThreshold`, `willieLikelihoodRatio_gt_one_iff`, `willieMeasure_real_energy_le_eq`, `willieMeasure_falseAlarm_eq`, `willieMeasure_missedDetection_eq`, `willieMinDetectionErrorProb_le_detectionErrorProb`, `willieMinDetectionErrorProb_eq_one_sub_totalVarDist`, `exists_joint_covert_beamforming_witness` |

## Canonical Foundations Reused

- Complex Euclidean spaces and orthogonal projections: `EuclideanSpace ℂ (Fin N)` and `Submodule.starProjection` (`Mathlib`).
- Positive semidefinite matrices and rank-one outer products: `Matrix (Fin N) (Fin N) ℂ`, `Matrix.PosSemidef`, `Matrix.vecMulVec` (`Mathlib`).
- Complex Gaussian KL divergence, Pinsker's inequality, and total variation: `ProbabilityTheory.gaussianReal`, `InformationTheory.klDiv`, `MeasureTheory.tvDist`, `toReal_klDiv_pi_gaussianReal` (`PaperLib.InformationTheory.KullbackLeibler.Gaussian`), `TauCeti.two_mul_sq_measureReal_sub_le_klDiv`, `etvDist_le_two_mul_iff` (`TauCeti`).
- Complex inhomogeneous $\mathcal{S}$-lemma: `Matrix.complexInhomogQuad`, `Matrix.complexHomogQuadMatrix`, `Matrix.complex_sLemma_inhomog_lmi_iff`, `Matrix.exists_complex_sLemma_inhomog_slater_sharpness_fin_one` (`PaperLib.Optimization.Conic.ComplexSLemma`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_16786'
lake exe axioms --module 'Papers.arxiv_2103_16786'
```
