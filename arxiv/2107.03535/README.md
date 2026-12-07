# Formalization of `arXiv:2107.03535`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Jacek Gondzio, Matti Lassas, Salla-Maaria Latva-Äijö, Samuli Siltanen, and Filippo Zanetti,
*Material-separating regularizer for multi-energy X-ray tomography*
(main.tex).

**Umbrella target**: `Papers.arxiv_2107_03535` ([`Papers/arxiv_2107_03535.lean`](Papers/arxiv_2107_03535/)),
namespace `Papers.arxiv_2107_03535`.

## Formalization Notes

Where a source statement omits standing assumptions required for validity, the formalization
documents the exact source location, mathematical counterexample, a machine-checked Lean 4
counterexample in [`WitnessesAndDisproofs.lean`](Papers/arxiv_2107_03535/WitnessesAndDisproofs.lean), and the
amended Lean theorem(s) with explicit hypotheses.

---

### Note 1: Missing coercivity lower bound and positivity in Theorem 2.1

1. **Source location**: `main.tex`, lines `414–420`
   (Theorem 2.1), lines `478` and `513` in the proof, and Equation (9)
   (`line 335`) vs. discrete Equation (6) (`line 167`) / `L` (`line 550`).
2. **Counterexample & mathematical issue**:
   - **Coercivity / lower-bound gap**: Theorem 2.1 (`line 415`) assumes only
     $\alpha > \beta$ (whereas the earlier continuous problem Equation (7),
     `line 328`, specifies $\alpha > \beta > 0$). Allowing $\beta \le -2\alpha$ (or even $\alpha \le 0$
     when $\beta < \alpha$) breaks coercivity and convexity:
     - Since $\mathcal{S}(g) = \int_\Omega g_1(x) g_2(x)\,dx$ (`line 335`) omits the factor of `2`
       present in the discrete formula $\mathcal{S}(\mathbf{g}) = 2\langle \mathbf{g}^{(1)}, \mathbf{g}^{(2)}\rangle$
       (`line 167`), Cauchy–Schwarz and AM–GM give
       $|\mathcal{S}(g)| \le \frac{1}{2}\|g\|_{L^2(\Omega)^2}^2$ (`abs_contSepS_le_half_norm_sq`),
       so $Q(g) \ge (\alpha - |\beta|/2)\|g\|^2$ (`contQuadFormQ_ge`).
     - When $\beta < -2\alpha$ (e.g. $\alpha = 1, \beta = -3, A = 0, m = 0$), taking equal
       components $g_t = t(f_1, f_1) \in L^2_+(\Omega)^2$ with $f_1 = \mathbf{1}_{[0,1)^2}$ yields
       $F(g_t) = Q(g_t) = (2\alpha + \beta)t^2 = -t^2 \to -\infty$ as $t \to \infty$, so $F$ is
       unbounded below and has **no minimizer**.
     - When $\beta = -2\alpha$ (e.g. $\alpha = 1, \beta = -2, A = 0, m = 0$), $Q(g) = \|g_1 - g_2\|^2$,
       so every $(t f_1, t f_1)$ with $t \ge 0$ minimizes $F$, violating **uniqueness** of $g^*$.
   - **Incorrect strong positivity inequality in the proof**: lines `478`, `483`, and `513` claim
     $Q_N(g) \ge (\alpha - \beta)\|g\|_Y^2$ and $Q(g) \ge (\alpha - \beta)\|g\|_Y^2$. Because
     $\mathcal{S}(g) = \int_\Omega g_1 g_2\,dx$ lacks the discrete factor of `2`, this already fails
     on $\Omega = [0,1)^2$, $A = 0$, $g = (\mathbf{1}_\Omega, \mathbf{1}_\Omega)$ for $\alpha = 1,
     \beta = -1$ (where $Q(g) = 2\alpha + \beta = 1 < 4 = (\alpha - \beta)\|g\|_Y^2$), and in fact
     even when $0 < \beta < \alpha$ with $A = 0$ one has $Q(g) = (2\alpha + \beta)\|u\|^2$ for
     $g = (u, u)$ while for $\beta > 0$ on nonnegative vectors $g \in L^2_+(\Omega)^2$, $\mathcal{S}(g) \ge 0$
     so $Q(g) \ge \alpha\|g\|^2$ holds only on $L^2_+(\Omega)^2$ (`contQuadFormQ_ge` gives the
     unrestricted sharp bound $Q(g) \ge (\alpha - |\beta|/2)\|g\|_Y^2$ on all of $Y = L^2(\Omega)^2$,
     matching the Legendre property hypothesis on $Y$).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2107_03535.disproof_erratum1_thm_discretecont`
   (`WitnessesAndDisproofs.lean`, lines `786–871`) on `Ω = unitSquare`
   with `A0 = 0`, `m = 0`: proves `¬ ∃ g, IsMinOn (contObjF A0 0 1 (-3)) Set.univ g`,
   `¬ ∃! g, IsMinOn (contObjF A0 0 1 (-2)) Set.univ g`, and
   `∃ g ∈ nonnegL2PairCone Ω, contQuadFormQ A0 1 (-1) g < (1 - (-1)) * ‖g‖ ^ 2`.
4. **Sharp amended Lean theorems** (`ContinuousConvergence.lean`):
   - `Papers.arxiv_2107_03535.discreteCont_tendsto_minimizers` (lines `1050–1079`) under the sharp
     coercivity range `-2 * α < β` and `β < 2 * α` (which forces `0 < α`);
   - `Papers.arxiv_2107_03535.discreteCont_tendsto_minimizers_of_abs_lt` (lines `1082–1099`) under
     `-α < β ∧ β < α`;
   - `Papers.arxiv_2107_03535.discreteCont_tendsto_minimizers_of_pos_lt` (lines `1102–1119`) under
     `0 < β ∧ β < α`.

---

### Note 2: Missing lower bound `-\alpha \le \beta` and PD hypotheses in Lemma 3.2 and Lemma 3.3

1. **Source location**: `main.tex`, line `607` (Lemma 3.2,
   proof lines `610–613`) and lines `702–711` (Lemma 3.3, stating $M = Q_1 + Q_2 + G^{-1}S$
   and $P$ are symmetric positive definite).
2. **Counterexample & mathematical issue**:
   - **Missing $-\alpha \le \beta$**: The regularization matrix $K = \begin{bmatrix}\alpha & \beta\\ \beta & \alpha\end{bmatrix}$
     has eigenvalues $\alpha + \beta$ and $\alpha - \beta$ (`eigenvalues_regKernelK`), so $K$ is
     positive semidefinite if and only if $-\alpha \le \beta \le \alpha$. For $\alpha = 1, \beta = -2$
     (which satisfies $\alpha \ge \beta$) and $A^L = A^H = 0, m = 0$, the all-ones vector
     $\mathbf{1} \in \mathbb{R}_+^2$ satisfies $\mathbf{1}^T Q \mathbf{1} = -2 < 0$, so $Q$ is
     not positive semidefinite, both the QP objective (`qpObjective`) and variational functional
     (`ipVariationalFunctional`) fail to be convex on $\mathbb{R}_+^{2N^2}$, and for $g = s = \mathbf{1}$,
     neither $M = Q + G^{-1}S$ nor $P$ (with $\rho_L = \rho_H = 0$) is positive definite.
   - **Missing $\rho_L, \rho_H \ge 0$ and $g, s > 0$ in Lemma 3.3 (`lines 702–711`)**:
     Even when $0 \le \beta \le \alpha$ and $g, s > 0$, negative diagonal estimates (e.g.
     $c_{11}=1, c_{12}=c_{21}=c_{22}=0, \alpha=1, \beta=0, \rho_L=-10, \rho_H=0, g=s=\mathbf{1}$)
     yield $e_0^T P e_0 = -8 < 0$; similarly, dropping $g, s > 0$ (e.g. $s = -10, g = 1$ with
     $\rho_L = \rho_H = 0, A^L = A^H = 0$) yields $e_0^T M e_0 = e_0^T P e_0 = -9 < 0$. (Positivity
     $g, s > 0$ is assumed earlier on line `630`, but omitted from the lemma statement.)
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2107_03535.disproof_erratum2_lemmaconvex_and_pd`
   (`WitnessesAndDisproofs.lean`, lines `879–996`), proving all three
   failure cases with explicit `Fin 2 × Fin 1` counterexamples.
4. **Sharp amended Lean theorems** (`SpectralBounds.lean`):
   - `Papers.arxiv_2107_03535.posSemidef_regKernelK_iff` (`↔ -α ≤ β ∧ β ≤ α`, lines `434–445`) and
     `Papers.arxiv_2107_03535.posDef_regKernelK_iff` (`↔ -α < β ∧ β < α`, lines `448–473`);
   - `Papers.arxiv_2107_03535.posSemidef_qpMatrixQ`, `convexOn_qpObjective`,
     `convexOn_univ_qpObjective`, `convexOn_ipVariationalFunctional`,
     `convexOn_univ_ipVariationalFunctional` under `-α ≤ β ∧ β ≤ α` (lines `510–640`);
   - `Papers.arxiv_2107_03535.posDef_qpMatrixQ`, `existsUnique_isMinOn_qpObjective`,
     `existsUnique_isMinOn_ipVariationalFunctional` under `-α < β ∧ β < α` (lines `553–755`);
   - `Papers.arxiv_2107_03535.posDef_normalEqMatrix`, `isUnit_normalEqMatrix` under `-α ≤ β ∧ β ≤ α`
     and `0 < g, s` (lines `817–830`);
   - `Papers.arxiv_2107_03535.posDef_preconditionerMatrix`, `isUnit_preconditionerMatrix`,
     `schurComplement_preconditionerMatrix_pos`, `preconditionerMatrix_mulVec_iff_schur_solve` under
     `-α ≤ β ∧ β ≤ α`, `0 ≤ ρL`, `0 ≤ ρH`, and `0 < g, s` (lines `833–914`).

---

### Note 3: Missing signs, norm bounds on `\rho`, and strict denominator positivity in Lemma 3.4 and Lemma 3.5

1. **Source location**: `main.tex`, lines `717–751`
   (Lemma 3.4) and lines `758–780` (Lemma 3.5, for $A^L \neq A^H$).
2. **Counterexample & mathematical issue**:
   Three implicit hypotheses from the surrounding prose are omitted from both spectral-bound lemma
   statements:
   - **$0 \le \beta$ (lower-bound failure for $\beta < 0$)**: The Rayleigh bound
     $v^T (K \otimes I) v \in [\alpha - \beta, \alpha + \beta]$ (`line 738`) requires $0 \le \beta$.
     For $\alpha = 2, \beta = -1, c_{11}=c_{22}=1, c_{12}=c_{21}=0, A^L=A^H=1, \rho_L=\rho_H=1,
     g=s=\mathbf{1}$, we have $M = P$ so $1 \in \mathrm{spec}(P^{-1}M)$, whereas both claimed lower
     bounds evaluate to $(2 - (-1)) / (1 + 2 - 1) = 3/2 > 1$.
   - **$0 \le \rho \le \|A\|^2$ (upper-bound failure for $\rho > \|A\|^2$)**: Line `749` relies on
     $\rho$ being the mean eigenvalue of $A^T A$ (`≤ \sigma_{\max}^2(A) = \|A\|^2`) so that
     $\sigma_{\max}^2(A)\Lambda_F + \alpha + \beta \ge \rho \lambda_F + \alpha - \beta$ in the ratio
     monotonicity lemma (`line 748`), but this upper bound on $\rho$ (respectively $\rho_L \le \|A^L\|^2$,
     $\rho_H \le \|A^H\|^2$) is absent from the lemma statements. For $\alpha = 2, \beta = 1, A = 0,
     \rho = 10, g = \mathbf{1}, s = 10 \cdot \mathbf{1}, c_{11}=c_{22}=1, c_{12}=c_{21}=0$, the
     eigenvalue $11/21 \in \mathrm{spec}(P^{-1}M)$ strictly exceeds the claimed upper bound $3/11$.
   - **Strict denominator positivity $0 < \rho\lambda_F + \alpha - \beta$ (resp. $0 < \lambda_\rho + \alpha - \beta$)**:
     When $\det(c_{ij}) = 0$ (hence $\lambda_F = \lambda_\rho = 0$) and $\alpha = \beta$ (allowed by
     $\alpha \ge \beta$ on line `614`), the denominators $\rho\lambda_F + \alpha - \beta$ and
     $\lambda_\rho + \alpha - \beta$ equal $0$. For $c_{11}=1, c_{12}=c_{21}=c_{22}=0, A=1, \alpha=\beta=1,
     \rho=1, g=s=\mathbf{1}$, $M = P$ has eigenvalue $1 \in \mathrm{spec}(P^{-1}M)$, while the upper
     bound divides by $0$ (algebraically undefined; $0$ in Lean's totalized division).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2107_03535.disproof_erratum3_spectral_bounds`
   (`WitnessesAndDisproofs.lean`, lines `1009–1189`), establishing all
   three failures for both the identical-geometry and non-identical-geometry formulas.
4. **Sharp amended Lean theorems** (`SpectralBounds.lean`):
   - `Papers.arxiv_2107_03535.trace_transpose_mul_div_card_le_opNorm_sq` (lines `981–990`) proving
     the paper's mean-eigenvalue estimate satisfies $0 \le \operatorname{tr}(A^T A)/N^2 \le \|A\|^2$;
   - `Papers.arxiv_2107_03535.lemma_bound_eigenpair` (lines `1202–1230`) and
     `Papers.arxiv_2107_03535.lemma_bound_spectrum` (lines `1236–1251`) under `[Nonempty ιN]`,
     `0 ≤ β`, `β ≤ α`, `0 ≤ ρ`, `ρ ≤ ‖A‖ ^ 2`, `0 < ρ * λ_F + α - β`, and `0 < g, s`;
   - `Papers.arxiv_2107_03535.spectralBound_nonidentical_eigenpair` (lines `1409–1448`) and
     `Papers.arxiv_2107_03535.spectralBound_nonidentical_spectrum` (lines `1454–1474`) under
     `[Nonempty ιN]`, `0 ≤ β`, `β ≤ α`, `0 ≤ ρL ≤ ‖AL‖ ^ 2`, `0 ≤ ρH ≤ ‖AH‖ ^ 2`,
     `0 < λ_ρ + α - β`, and `0 < g, s`.

---

### Note 4: Missing splitting / symmetry hypothesis over `\mathbb{R}` in Lemma 3.1

1. **Source location**: `main.tex`, lines `600–603` (Lemma 3.1).
2. **Counterexample & mathematical issue**:
   Over the real field $\mathbb{R}$, a square matrix $T$ need not have real eigenvalues even when
   $T \otimes T$ has real eigenvalues arising as products of conjugate complex eigenvalues. For the
   real rotation matrix $T = \begin{bmatrix}0 & -1\\ 1 & 0\end{bmatrix}$, $\mathrm{spec}_\mathbb{R}(T) = \emptyset$,
   whereas $1 \in \mathrm{spec}_\mathbb{R}(T \otimes T)$ (with eigenvector $(1, 0, 0, 1)^T$).
   (The statement holds unconditionally over algebraically closed fields such as $\mathbb{C}$, whenever
   the characteristic polynomials of $T$ and $Z$ split, or for real symmetric matrices such as
   $F, F_L, F_H, K, A^T A, I$ used throughout Section 3.)
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2107_03535.disproof_erratum4_kroneig_real`
   (`WitnessesAndDisproofs.lean`, lines `1194–1227`), proving
   `spectrum ℝ T = ∅` and `(1 : ℝ) ∈ spectrum ℝ (T ⊗ₖ T)`.
4. **Sharp amended Lean theorems** (`SpectralBounds.lean`):
   - `Papers.arxiv_2107_03535.spectrum_kronecker_iff_of_splits` (`T.charpoly.Splits`, `Z.charpoly.Splits`,
     lines `134–149`);
   - `Papers.arxiv_2107_03535.spectrum_kronecker_iff_isAlgClosed` (`[IsAlgClosed K]`, lines `153–158`);
   - `Papers.arxiv_2107_03535.spectrum_kronecker_real_iff` (`T.IsSymm`, `Z.IsSymm` over `ℝ`,
     lines `177–187`).

---

### Minor Notational Observation (No Repair Hypothesis Required)

- In Equation (10) (`main.tex`, line `362`), the
  constraint set is written $Y \cap \mathcal{P}_N^2$ by minor oversight, whereas the preceding and
  subsequent text (lines `359`, `369`, `395–399`) states that $\widetilde{\mathbf{g}}_{\alpha,\beta}$
  is constrained to nonnegative vectors ($L^2_+(\Omega)^2 \cap \mathcal{P}_N^2$). The formalization
  `existsUnique_isMinOn_subspace` (`ContinuousConvergence.lean`, lines `564–589`) uses
  `nonnegL2PairCone Ω ∩ dualApproxSubspace ... N`, matching Equation (4),
  Equation (7), and lines `395–399`.

## Source & Attribution

- **Title**: *Material-separating regularizer for multi-energy X-ray tomography*
- **Author(s)**: Jacek Gondzio, Matti Lassas, Salla-Maaria Latva-Äijö, Samuli Siltanen, Filippo Zanetti
- **Copyright**: Copyright © 2021 Jacek Gondzio, Matti Lassas, Salla-Maaria Latva-Äijö, Samuli Siltanen, Filippo Zanetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.03535 (`arXiv:2107.03535v1`); DOI: https://doi.org/10.1088/1361-6420/ac4427; Inverse Problems 38.2 (2022): 025013
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Scope & Source Correspondence | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2107_03535.lean`](Papers/arxiv_2107_03535/) | Umbrella `module` re-exporting all submodules | Exports `Papers.arxiv_2107_03535.*` |
| [`DiscreteModel.lean`](Papers/arxiv_2107_03535/DiscreteModel.lean) | Sec. 1 & 3 intro: forward system (Equations (1)–(3)), penalties (Equations (5)–(6)), pointwise separation, QP equivalence (Equations (16)–(19)) | `attenuationMatrix`, `unifiedMeasurementEq`, `unifiedMeasurementEq_fin`, `tikhonovPenalty`, `materialSepPenalty`, `isMinOn_materialSepPenalty_iff_of_mem_nonnegCone`, `qpMatrixQ1`, `qpMatrixQ2`, `qpMatrixQ`, `qpMatrixQ_eq_kronecker`, `isMinOn_ipVariationalFunctional_iff_isMinOn_qpObjective` |
| [`InteriorPoint.lean`](Papers/arxiv_2107_03535/InteriorPoint.lean) | Subsec. 3.1–3.2: barrier Lagrangian (Equation (20)), KKT central path, Newton vs. normal equations (Equations (21)–(22)), neighborhood (Equation (23)), stopping test (Equation (24)), block preconditioner (Equation (25)), Schur solver | `barrierLagrangian`, `hasGradientAt_barrierLagrangian`, `IsCentralPathPoint`, `isCentralPathPoint_iff_gradient_eq_zero`, `newtonSystem_iff_normalEquations`, `ipmNeighborhood`, `nonempty_ipmNeighborhood`, `ipmStopCriterion`, `preconditionerMatrix`, `diagBlockMatrix_mulVec_iff_schur_solve` |
| [`JTVAndMetrics.lean`](Papers/arxiv_2107_03535/JTVAndMetrics.lean) | Sec. 4–5: column-major `pixelEquiv`, `L_H` / `L_V` invertibility, discrete & smoothed JTV (Equation (31)), JTV minimizer existence, relative `L²` error, geometric mean error, white-pixel ratio (`nnz / N²`), threshold segmentation | `pixelEquiv`, `horizDiffMatrix`, `vertDiffMatrix`, `isUnit_horizDiffMatrix`, `isUnit_vertDiffMatrix`, `discreteJTV`, `smoothDiscreteJTV`, `contDiff_smoothDiscreteJTV`, `tendsto_smoothDiscreteJTV`, `exists_isMinOn_jtvVariationalFunctional`, `relL2Error`, `geomMeanError`, `nnzCount`, `whitePixelRatio`, `thresholdSegment` |
| [`SpectralBounds.lean`](Papers/arxiv_2107_03535/SpectralBounds.lean) | Sec. 3: Kronecker spectrum (Lemma 3.1), QP convexity & unique minimizer (Lemma 3.2), SPD of `M`, `P` & Schur positivity (Lemma 3.3), ratio monotonicity, identical-geometry (Lemma 3.4) & non-identical-geometry (Lemma 3.5) spectral bounds | `spectrum_kronecker_iff_of_splits`, `spectrum_kronecker_iff_isAlgClosed`, `spectrum_kronecker_real_iff`, `posSemidef_qpMatrixQ`, `posDef_qpMatrixQ`, `existsUnique_isMinOn_ipVariationalFunctional`, `posDef_normalEqMatrix`, `posDef_preconditionerMatrix`, `schurComplement_preconditionerMatrix_pos`, `lemma_bound_eigenpair`, `lemma_bound_spectrum`, `spectralBound_nonidentical_eigenpair`, `spectralBound_nonidentical_spectrum` |
| [`ContinuousDiscretization.lean`](Papers/arxiv_2107_03535/ContinuousDiscretization.lean) | Sec. 2: $L^2(\Omega)^2$, $L^2_+(\Omega)^2$, indicator, $R, S$, bounded planar Radon operator (`PaperLib.Analysis.RadonTransform.RealPlanar`), pixel projector `P_N` & `P_N → I` | `L2Omega`, `DualEnergySpace`, `nonnegL2PairCone`, `indicatorNonnegL2PairCone`, `contRegR`, `contSepS`, `abs_contSepS_le_half_norm_sq`, `realRadonL2CLM`, `dualEnergyRadonCLM`, `pixelBasisFun`, `pixelProj`, `dualPixelProj`, `pixelProj_tendsto`, `dualPixelProj_tendsto` |
| [`ContinuousConvergence.lean`](Papers/arxiv_2107_03535/ContinuousConvergence.lean) | Sec. 2 (Equation (10), Theorem 2.1): `H, H_N, Q, Q_N, F, F_N`, unique minimizers, Mosco/`Γ`-convergence, equicoercivity, Legendre property, strong convergence `‖g*_N - g*‖ → 0` | `contQuadFormBilin`, `contQuadFormQ_ge`, `isWeakSeqLowerSemicontinuous_contObjF`, `existsUnique_isMinOn_subspace`, `existsUnique_isMinOn_contObjF`, `approxMinimizer_eq_subspaceMinimizer`, `tendstoMosco_approxObjF`, `tendstoGamma_approxObjF`, `isUniformNormCoercive_approxObjF`, `tendsto_toWeakSpace_approxMinimizers`, `discreteCont_tendsto_minimizers` |
| [`WitnessesAndDisproofs.lean`](Papers/arxiv_2107_03535/WitnessesAndDisproofs.lean) | Joint intended-domain witnesses (NIST Table 1 & infinite-dim `[0, 1)²` Radon limit) and compiling formalization-note counterexamples | `nistAL`, `nistAH`, `witness_nist_table1_joint`, `unitSquare`, `dyadicPixel`, `not_finiteDimensional_dualEnergySpace_unitSquare`, `realRadonL2CLM_indicator_unitSquare_ne_zero`, `witness_continuum_convergence_unitSquare`, `disproof_erratum1_thm_discretecont`, `disproof_erratum2_lemmaconvex_and_pd`, `disproof_erratum3_spectral_bounds`, `disproof_erratum4_kroneig_real` |

## Layer 1–3 Reuse (`Mathlib`, `TauCeti`, `PaperLib`)

- **Mathlib**: Euclidean/Hilbert spaces (`PiLp 2`, `Lp ℝ 2`), finite matrices & Kronecker products,
  spectral theory & `PosSemidef`/`PosDef`, convex analysis, Lebesgue measure and Bochner integration.
- **TauCeti**: Matrix eigenspace bounds (`TauCeti.LinearAlgebra.Eigenspace.Matrix`) and weak topology
  / Banach–Alaoglu tools (`TauCeti.Topology.Algebra.Module.WeakSpace`,
  `TauCeti.Analysis.Normed.Module.WeakSpace.Bounded`, `TauCeti.Analysis.Convex.Midpoint`).
- **PaperLib**: Planar Radon transform (`PaperLib.Analysis.RadonTransform.RealPlanar`),
  variational direct method (`PaperLib.Analysis.Variational.DirectMethod`), Mosco &
  $\Gamma$-convergence (`PaperLib.Analysis.Variational.MoscoConvergence`), Kronecker charpoly
  splitting (`PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits`), and symmetric spectral
  helpers (`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`).

## Intended-Domain Joint Non-Vacuity Witnesses

Both finite-dimensional and infinite-dimensional sides of the paper are verified simultaneously
non-vacuous on non-degenerate objects from the paper's domain (`WitnessesAndDisproofs.lean`):

1. **NIST Table 1 Discrete/IPM Witness (`witness_nist_table1_joint`)**: Uses the paper's actual Table 1
   PVC/iodine attenuation values `(c₁₁, c₁₂, c₂₁, c₂₂) = (1.491, 8.561, 0.456, 12.32)`,
   `(α, β) = (500, 250)`, `γ = 1/5`, `tol = 10⁻⁸`, and distinct `3 × 4` geometry matrices
   `nistAL ≠ nistAH` on a `2 × 2` pixel grid, jointly witnessing central-path KKT optimality,
   `ipmNeighborhood`, `ipmStopCriterion`, SPD of `M` and `P`, Schur complement positivity, unique
   minimization, identical and non-identical spectral bounds (`(1 : ℝ) ∈ spectrum ℝ (P⁻¹ * M)` and
   `(1 : ℝ) ∈ spectrum ℝ (Pid⁻¹ * Mid)`), JTV minimizer existence, and strictly positive quality
   metrics (`relL2Error`, `geomMeanError`, `whitePixelRatio`).
2. **Infinite-Dimensional `[0, 1)²` Continuum Radon Witness (`witness_continuum_convergence_unitSquare`)**:
   Certifies `¬ FiniteDimensional ℝ (DualEnergySpace unitSquare)`, applies the genuinely nonzero
   dual-energy planar Radon operator `dualEnergyRadonCLM` with NIST parameters on `unitSquare = [0, 1)²`
   and `m = A (1_{[0,1)²}, 0) ≠ 0`, `α = 500`, `β = 250`, using shrinking dyadic pixel partitions
   `dyadicPixel N`, producing a nonzero unique continuum minimizer `g* ≠ 0` and strongly convergent
   discretized minimizers `‖g*_N - g*‖ → 0`.
