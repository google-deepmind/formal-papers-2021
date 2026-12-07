# Periodic Solutions from Lie Symmetries for the Generalized Chen–Lee–Liu Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andronikos Paliathanasis, *Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu equation*, `arXiv:2109.02060v1` (`Eur. Phys. J. Plus 136, 934 (2021)`).

## Formalization Notes

All citations below refer to compiled LaTeX in `draftCCL.tex` (`arXiv:2109.02060v1`, Andronikos Paliathanasis, *Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu equation*). Every discrepancy is accompanied by a compiling Lean counterexample on genuine mathematical carriers and an amended theorem under `namespace Papers.arxiv_2109_02060`.

### 1. Madelung Transformation Ansatz (Section 1, Eqs. (1)–(3))

- **Source statement**: Writes the Madelung transformation for Eq. (1) as $q(t,x) = \rho(t,x)\exp(i\int u(t,x')\,dx')$, using a linear amplitude $\rho$ and a purely spatial phase integral.
- **Note**: Substituting $q = \sqrt{\rho}\exp(i\theta)$ ($\rho > 0$) into $i q_t + \frac{1}{2} q_{xx} - |q|^2 q + i\delta |q|^2 q_x = 0$ with $\theta_x = u$ yields the Madelung continuity equation Eq. (2) and the Bernoulli phase equation $\theta_t + \frac{1}{2}u^2 + \rho + \delta\rho u + Q(\rho) = 0$, whose $x$-derivative is the momentum equation Eq. (3). Using linear amplitude $\rho$ or omitting the time evolution of $\theta$ violates Eq. (1).
- **Counterexample & repair (`Equations.lean`)**: `madelung_linear_amplitude_counterexample` shows that for every $\delta \in \mathbb{R}$, the constant state $(\rho, u) = (2, 0)$ with phase $\theta(t, x) = -2t$ satisfies `IsMadelungSolution` and $q_{\sqrt{}} = \sqrt{\rho} e^{i\theta}$ satisfies `IsGCLLSolution`, whereas both $q_{\mathrm{lin}} = \rho e^{i\theta}$ and $q_0 = \rho e^{i\cdot 0}$ fail `IsGCLLSolution`. The exact sufficient conditions are proved in `isGCLLSolution_of_madelung_phase` and `isMadelungSolution_of_madelung_phase`.

### 2. Scaling-Galilean Symmetry Generator $X_3$ (Section 2, Eq. (7))

- **Source statement**: Prints the third infinitesimal symmetry generator of Eqs. (2)–(3) in Eq. (7) as
  $$X_3 = 2t\partial_t + (\delta x - t)\partial_x - \rho\partial_\rho - (1 + u\delta)\partial_u.$$
- **Note**: Under the finite 1-parameter scaling-Galilean point transformation on graphs $(t, x, \rho, u) \mapsto (\lambda^2 t, \lambda x + (\lambda - \lambda^2)t/\delta, \lambda^{-1}\rho, -1/\delta + \lambda^{-1}(u + 1/\delta))$ ($\delta \neq 0$, $\lambda > 0$)—whose induced pullback on solution functions is `scaleRho` $\tilde{\rho}(t, x) = \lambda\,\rho(\lambda^2 t, \lambda x + (\lambda - \lambda^2)t/\delta)$ and `scaleU` $\tilde{u}(t, x) = -1/\delta + \lambda\,(u(\lambda^2 t, \lambda x + (\lambda - \lambda^2)t/\delta) + 1/\delta)$—differentiating the point transformation at $\lambda = 1$ gives $Y_3 = 2t\partial_t + (x - t/\delta)\partial_x - \rho\partial_\rho - (u + 1/\delta)\partial_u$, or in polynomial form $X_{3,\mathrm{true}} = \delta Y_3 = 2\delta t\partial_t + (\delta x - t)\partial_x - \delta\rho\partial_\rho - (1 + \delta u)\partial_u$. When $\delta \neq 1$, omitting $\delta$ on $2t\partial_t$ and $-\rho\partial_\rho$ breaks first-prolongation invariance of the continuity equation Eq. (2).
- **Counterexample & repair (`Equations.lean`)**: `prolongation1_paper_X3_continuity_ne_zero` verifies that at $\delta = 2$ and $(\rho, u, \rho_t, \rho_x, u_x) = (1, 0, -3, 1, 1)$, the continuity residual $\Delta_1 = 0$ while $\mathrm{pr}^{(1)}(X_3)(\Delta_1) = -4 \neq 0$. Exact first-prolongation invariance for $Y_3$ and $X_{3,\mathrm{true}}$ is proved in `prolongation1_Y3_continuity` and `prolongation1_X3True_continuity`, and finite group invariance of the full Madelung system is proved in `isMadelungSolution_scale`.

### 3. Commutator Table 1 (Section 2)

- **Source statement**: Table 1 prints $[X_1, X_3] = 2X_1 - X_2$, $[X_2, X_3] = X_2$, $[X_3, X_1] = -2X_1 + X_2$, and $[X_3, X_2] = -2X_2$.
- **Note**: For the symmetry generators $X_1 = \partial_t$, $X_2 = \partial_x$, and $X_{3,\mathrm{true}}$, the true vector-field brackets carry $\delta$: $[X_1, X_{3,\mathrm{true}}] = 2\delta X_1 - X_2$ and $[X_2, X_{3,\mathrm{true}}] = \delta X_2$. Furthermore, even at $\delta = 1$, $[X_2, X_3] = X_2$ and $[X_3, X_2] = -2X_2$ violate Lie bracket skew-symmetry $[X_3, X_2] = -[X_2, X_3]$.
- **Counterexample & repair (`LieSymmetries.lean`)**: `SymmetryAlgebra.table1_skew_symmetry_discrepancy` proves that in any real Lie algebra, $[y, z] = y$ and $[z, y] = -2y$ force $y = 0$. The exact commutators and vector-field realization on $\mathbb{R}^4$ are proved in `SymmetryAlgebra.lie_X1_X3`, `lie_X2_X3`, `lie_X3_X1`, `lie_X3_X2`, and `fderiv_vecFieldBracket_toVecField`.

### 4. Mubarakzyanov Classification $A_{3,2}$ vs $A_{3,5}^{1/2}$ (Section 2)

- **Source statement**: Identifies the 3-dimensional symmetry Lie algebra as $A_{3,2}$ in the Morozov–Mubarakzyanov classification.
- **Note**: For every $\delta \neq 0$, the change of basis $e_1 = X_2$, $e_2 = \delta X_1 - X_2$, $e_3 = \delta^{-1} X_{3,\mathrm{true}}$ satisfies $[e_1, e_2] = 0$, $[e_1, e_3] = e_1$, and $[e_2, e_3] = 2 e_2$, which is the solvable Lie algebra $A_{3,5}^{1/2}$ with diagonalizable $\mathrm{ad}(e_3)$ eigenvalues $(1, 2)$, whereas $A_{3,2}$ has a non-diagonalizable Jordan block with repeated eigenvalue $1$.
- **Counterexample & repair (`LieSymmetries.lean`)**: `SymmetryAlgebra.isEmpty_lieEquiv_jordanSolvable3` proves that for every $\delta \neq 0$, there is no real Lie algebra isomorphism between `SymmetryAlgebra δ` and `LieAlgebra.JordanSolvable3 ℝ` ($A_{3,2}$), while `lie_e1_e2`, `lie_e1_e3`, and `lie_e2_e3` establish the $A_{3,5}^{1/2}$ structure constants.

### 5. Adjoint Table 2 Sign Convention vs Eq. (36) (Section 2; Appendix B)

- **Source statement**: Appendix B, Eq. (36) defines $\mathrm{Ad}(\exp(\varepsilon X_i))X_j = X_j - \varepsilon [X_i, X_j] + \frac{1}{2}\varepsilon^2[X_i,[X_i,X_j]] + \cdots$, while Table 2 lists $\mathrm{Ad}(\exp(\varepsilon X_1))X_3 = 2\varepsilon\delta X_1 - \varepsilon X_2 + X_3$, $\mathrm{Ad}(\exp(\varepsilon X_2))X_3 = \varepsilon\delta X_2 + X_3$, $\mathrm{Ad}(\exp(\varepsilon X_3))X_1 = e^{-2\delta\varepsilon} X_1 - \frac{e^{-\delta\varepsilon}(e^{-\delta\varepsilon}-1)}{\delta} X_2$, and $\mathrm{Ad}(\exp(\varepsilon X_3))X_2 = e^{-\delta\varepsilon} X_2$.
- **Note**: The formulas in Table 2 are the exponentials $\exp(+\varepsilon\,\mathrm{ad}(X_i))(X_j)$ with derivative $+[X_i, X_j]$ at $\varepsilon = 0$, opposite in sign to the $-\varepsilon [X_i, X_j]$ convention written in Eq. (36).
- **Counterexample & repair (`LieSymmetries.lean`)**: `SymmetryAlgebra.hasDerivAt_adExp1_c1`, `hasDerivAt_adExp1_c2`, `hasDerivAt_adExp2_c2`, `hasDerivAt_adExp3_c1`, and `hasDerivAt_adExp3_c2` prove the exact derivatives $+\llbracket X_i, \mathrm{adExp}_i(\varepsilon)(y)\rrbracket$ for all $\varepsilon \in \mathbb{R}$, and `isAutSubgroup_innerAutSubgroup` proves they generate the inner automorphism group.

### 6. One-Dimensional Optimal System (Section 2, Eq. (8))

- **Source statement**: Eq. (8) lists $\{X_1\}$, $\{X_2\}$, $\{X_1 + \alpha X_2\}$, and $\{X_3\}$ as the one-dimensional optimal system.
- **Note**: While every nonzero element of `SymmetryAlgebra δ` ($\delta \neq 0$) is inner-conjugate to a scalar multiple of an element in $\{X_1, X_2, X_3\} \cup \{X_1 + \alpha X_2 \mid \alpha \in \mathbb{R}\}$, the continuous family $\{X_1 + \alpha X_2\}$ is not minimal: $\mathrm{adExp}_3$ maps every $X_1 + \alpha X_2$ with $1 + \alpha\delta > 0$ onto a positive multiple of $X_1$, and every $X_1 + \alpha X_2$ with $1 + \alpha\delta < 0$ onto a positive multiple of $X_1 - 2\delta^{-1} X_2$. The exact Ovsiannikov optimal one-dimensional system has 5 representatives: $\{X_2, X_1 - \delta^{-1} X_2, X_1, X_1 - 2\delta^{-1} X_2, X_3\}$.
- **Counterexample & repair (`LieSymmetries.lean`)**: `SymmetryAlgebra.paperOptimalFamily_not_optimal` disproves optimality of `{X_1, X_2, X_3} ∪ {X_1 + α X_2}`, `adExp3_conj_X1_add_smul_X2_pos` and `adExp3_conj_X1_add_smul_X2_neg` exhibit the exact orbit collapses, and `isOptimalOneDimSystem_symmetryAlgebra` proves optimality of the 5-element set.

### 7. Static Reduction Eqs. (13)–(15) and $C_2$ (Subsubsection 2.1.1)

- **Source statements**:
  1. Eq. (13) prints $u = -\frac{1}{2}\delta \rho^2 + \frac{c_1}{\rho}$, and the text after Eq. (14) defines $C_2 = \frac{c_2}{2} - \delta c_1$.
  2. Eq. (15) prints $\frac{1}{2}(\varrho_x)^2 - \frac{\delta}{8}\varrho^6 - \frac{1}{4}\varrho^4 + \frac{1}{2}\left(\frac{c_2}{2} - \delta c_1\right)\varrho^2 + \frac{c_1^2}{2\varrho^2} = c_3$.
- **Discrepancies**:
  1. Dividing Eq. (11) ($\rho u + \frac{1}{2}\delta\rho^2 = c_1$) by $\rho$ yields $u = -\frac{1}{2}\delta\rho + \frac{c_1}{\rho}$ (linear in $\rho$, not $\rho^2$), and clearing $-2\varrho$ in Eq. (12) gives $C_2 = 2c_2 - \delta c_1$ rather than $c_2/2 - \delta c_1$.
  2. Multiplying Eq. (14) ($\varrho_{xx} + \frac{3}{4}\delta^2\varrho^5 - 2\varrho^3 + C_2\varrho - c_1^2/\varrho^3 = 0$) by $\varrho_x$ and integrating gives $\frac{1}{2}\varrho_x^2 + \frac{\delta^2}{8}\varrho^6 - \frac{1}{2}\varrho^4 + \frac{1}{2}C_2\varrho^2 + \frac{c_1^2}{2\varrho^2} = c_3$; the printed expression has $-\frac{\delta}{8}\varrho^6 - \frac{1}{4}\varrho^4$ and the wrong $C_2$.
- **Counterexamples & repairs (`SimilarityReductions.lean`)**: `paper_gc08_static_reduction_discrepancy` refutes Eq. (13) and `C_2 = c_2/2 - δ c_1`, `paper_gc10_quadrature_discrepancy` proves the printed Eq. (15) derivative is $-7/2 \neq 0$ along a solution of Eq. (14), `hasDerivAt_staticQuadratureInvariant` proves exact conservation of `staticQuadratureInvariant`, and `isMadelungSolution_static_of_ode` establishes the exact PDE-to-ODE reduction.

### 8. Stationary Typo & Traveling-Wave Eqs. (18)–(19) and $\bar{C}_2$ (Subsubsections 2.1.2–2.1.3)

- **Source statements**:
  1. Subsubsection 2.1.2 writes the $X_2$-reduced solution as $u(t,x) = u_0,\; \rho(t,x) = u_0$.
  2. Eq. (18) writes $\varrho_{zz} + 2(\alpha - \delta\varrho^2)\rho u - u^2\varrho - \varrho^3 + c_2\varrho = 0$, and the text after Eq. (19) writes $\bar{C}_2 = c_2 - \alpha - \delta c_1$.
- **Discrepancies**:
  1. In Subsubsection 2.1.2, $\rho(t,x) = \rho_0 > 0$ is an independent constant from $u_0$.
  2. Multiplying the integrated traveling-wave momentum equation $-\alpha u + \frac{1}{2}u^2 + \rho + \delta\rho u + Q = c_2$ by $-2\varrho$ (with $\rho = \varrho^2$ and $Q = -\varrho_{zz}/(2\varrho)$) yields $\varrho_{zz} + 2(\alpha - \delta\varrho^2)\varrho u - u^2\varrho - 2\varrho^3 + 2 c_2\varrho = 0$ (the printed equation has $\rho u$ in place of $\varrho u$ and $-\varrho^3 + c_2\varrho$ in place of $-2\varrho^3 + 2c_2\varrho$). Eliminating $u$ via Eq. (17) gives Eq. (19) with $\bar{C}_2 = 2c_2 + \alpha^2 - \delta c_1$, not $c_2 - \alpha - \delta c_1$.
- **Counterexamples & repairs (`SimilarityReductions.lean`)**: `isMadelungSolution_spatiallyHomogeneous_iff` characterizes arbitrary constant $(\rho_0, u_0)$ with $\rho_0 > 0$. `paper_gc13_travelingWave_discrepancy` refutes both printed Eq. (18) and $\bar{C}_2 = c_2 - \alpha - \delta c_1$ on an exact solution of Eq. (17) and the integrated momentum equation, and `isMadelungSolution_travelingWave_of_ode` proves the exact reduction with $\bar{C}_2 = 2 c_2 + \alpha^2 - \delta c_1$.

### 9. Scaling-Galilean Reduction Eqs. (23)–(25) (Subsubsection 2.1.4)

- **Source statements**: Prints Eq. (23) as $2 R U - \sigma R + \delta R^2 = c_1$, Eq. (24) as $R_{\sigma\sigma} - U^2 R + (\sigma - 2\delta R^2)U R + c_2 R = 0$, and Eq. (25) as
  $$R_{\sigma\sigma} + \frac{3}{4}\delta^2 R^5 - 2(1 + \alpha\delta)R^3 + \left(C_2 + \frac{\sigma^2}{4}\right)R - \frac{c_1^2}{R^3} = 0,\qquad C_2 = \frac{c_2}{2} - \delta c_1.$$
- **Discrepancies**: Substituting Eq. (22) ($u = -1/\delta + t^{-1/2} U(\sigma)$, $\rho = t^{-1/2} R(\sigma)^2$, $\sigma = x/\sqrt{t} + \sqrt{t}/\delta$) into Eqs. (2)–(3) yields $(2 U - \sigma)R^2 + \delta R^4 = c_1$ (hence $U = \frac{\sigma}{2} - \frac{1}{2}\delta R^2 + \frac{c_1}{2 R^2}$) and $R_{\sigma\sigma} - U^2 R + (\sigma - 2\delta R^2)U R + 2 c_2 R = 0$, eliminating $U$ into
  $$R_{\sigma\sigma} + \frac{3}{4}\delta^2 R^5 - \delta\sigma R^3 + \left(C_2 + \frac{\sigma^2}{4}\right)R - \frac{c_1^2}{4 R^3} = 0,\qquad C_2 = 2c_2 - \frac{1}{2}\delta c_1.$$
  Eq. (25) contains the leftover traveling-wave term $-2(1+\alpha\delta)R^3$ in place of $-\delta\sigma R^3$, drops the $1/4$ factor in $c_1^2/(4R^3)$, and uses $C_2 = c_2/2 - \delta c_1$.
- **Counterexample & repair (`ScalingReduction.lean`)**: `paper_gc1_scaling_reduction_discrepancy` exhibits counterexamples refuting both Eq. (23) and printed Eq. (25), while `isMadelungSolution_scaling_of_ode` proves that every nowhere-vanishing solution of `scalingReducedODEResidual` produces an exact solution of `IsMadelungSolution`.

### 10. ARS $\varrho_2$, PDE Leading Coefficients, and Section 3 Series Display (Subsubsections 2.1.1, 2.1.3 & Section 3)

- **Source statements**:
  1. Subsubsections 2.1.1 (following Eq. (16)) and 2.1.3 (Eq. (21)) print $\varrho_2 = -\frac{(-1)^{1/4}(9 A^2 - 8 \bar{C}_2 \delta)}{24\delta^{5/2}}$ ($A = 1$ static, where Subsubsection 2.1.1 also prints $\bar{C}_2$ for $C_2$, and $A = 1 + \alpha\delta$ traveling-wave).
  2. Section 3 (*Singularity analysis*) prints $\rho_0 = -\frac{1}{\delta^2}\phi_x^2$ and $u_0 = -\frac{1}{4}\phi_x^2$.
  3. Section 3 (Eqs. (27)–(28)) displays $\rho = \rho_0 \phi^{-1} + \rho_1 + \rho_2 \phi + \rho_3 \phi^3 + \dots$ and $u = u_0 \phi^{-1} + u_1 + u_2 \phi + u_3 \phi^3 + \dots$, skipping $\phi^2$, while stating resonances $\{-1, 2, 2, 3\}$ and that $\rho_2, \rho_3, u_2$ are arbitrary.
- **Discrepancies**:
  1. Expanding Eqs. (14) / (19) at order $x^{1/2}$ gives $\varrho_2 = -\frac{9 A^2 - 8 \bar{C}_2 \delta^2}{24\delta^2}\varrho_0$, with $\delta^2$ rather than $\delta$ multiplying $\bar{C}_2$.
  2. Leading-order balance yields $u_0 = -\frac{1}{2}\delta\rho_0$ and $\delta^2\rho_0^2 = -\phi_x^2$, i.e., $(\rho_0, u_0) = (\pm \frac{i}{\delta}\phi_x, \mp \frac{i}{2}\phi_x)$; the printed expressions $-\phi_x^2/\delta^2$ and $-\phi_x^2/4$ are $\rho_0^2$ and $u_0^2$.
  3. Under resonances $\{-1, 2, 2, 3\}$ and leading exponent $-1$, the arbitrary functions enter at $\phi^{-1+2} = \phi^1$ ($\rho_2, u_2$) and $\phi^{-1+3} = \phi^2$ ($\rho_3$, with $u_3$ determined by $\rho_3$); the printed displays in Eqs. (27)–(28) omit $\phi^2$ and write $\phi^3$ on $\rho_3, u_3$.
- **Counterexamples & repairs (`PainleveODE.lean`, `PainlevePDE.lean`)**: `paper_rho2_coeff_discrepancy` refutes the $9A^2 - 8C\delta$ formula (repaired in `coeff_two_eq_of_reducedODEOp` and `existsUnique_painleveSeries`); `paper_pde_leading_coeffs_discrepancy` refutes $-\phi_x^2/\delta^2$ and $-\phi_x^2/4$ (repaired in `pde_leading_coeffs_branches_iff`); and `coeff_two_pdeE1Op`, `coeff_two_pdeE2Op`, `coeff_three_pdeE1Op_iff`, and `coeff_three_pdeE2Op` establish the exact Kruskal `PowerSeries ℂ` recursions at orders $0, 1, 2, 3$, proving that `coeff 2 R`, `coeff 2 U`, and `coeff 3 R` are arbitrary while `coeff 3 U = pdeU3 ...` is uniquely fixed.

## Source & Attribution

- **Title**: *Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu equation*
- **Author(s)**: Andronikos Paliathanasis
- **Copyright**: Copyright © 2021 Andronikos Paliathanasis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02060 (`arXiv:2109.02060v1`); DOI: https://doi.org/10.1140/epjp/s13360-021-01945-4; Eur. Phys. J. Plus 136, 934 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2109_02060`.

- **Covered analytical theory**: The generalized Chen–Lee–Liu (gCLL) evolution equation Eq. (1), the Madelung hydrodynamic system Eqs. (2)–(3) with the Bohm quantum potential, the exact Madelung transformation, finite 1-parameter Lie point symmetry transformations and first-prolongation invariance, the 3-dimensional Lie symmetry algebra and its Ovsiannikov one-dimensional optimal system, all four Lie similarity reductions (`X_1`, `X_2`, `X_1 + α X_2`, `X_3`) together with quadrature first integrals and the small-amplitude Ermakov–Pinney limit (including the Ermakov–Lewis invariant, Pinney nonlinear superposition via `PaperLib.Analysis.ODE.Ermakov`, and explicit periodic solutions), the all-orders Ablowitz–Ramani–Segur (ARS) Painlevé series for the reduced ODEs, and the WTC–Kruskal Painlevé test for the Madelung PDE system.
- **Numerical figures (Section 2)**: Figures 1–4 (`plot1.eps`, `plot2.eps`, `plot3a.eps`, `plot3.eps`) in `draftCCL.tex` display numerical phase portraits and trajectories illustrating periodic behavior of Eqs. (14), (19), and (25); the analytical reduced ODEs, quadrature invariants, Ermakov–Pinney reduction, and periodic profile solutions underlying these plots are proved symbolically.

## Module Structure & Source Correspondence

| Module | Source section (`draftCCL.tex`, `arXiv:2109.02060v1`) | Main mathematical contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2109_02060/Equations.lean` | Section 1 (Eqs. (1)–(3)), Section 2 (Eq. (7)) | `IsGCLLSolution`, `quantumPotential`, `IsMadelungSolution`, Madelung phase transformation (`isGCLLSolution_of_madelung_phase`, `isMadelungSolution_of_madelung_phase`), finite symmetry groups (`isMadelungSolution_timeTranslate`, `isMadelungSolution_spaceTranslate`, `isMadelungSolution_scale`), first-prolongation invariance (`prolongation1_Y3_continuity`, `prolongation1_X3True_continuity`), and plane-wave solutions (`isGCLLSolution_planeWave`). |
| `Papers/arxiv_2109_02060/LieSymmetries.lean` | Section 2 (Eq. (8), Tables 1–2), Appendices A–B (Eqs. (29)–(36)) | `SymmetryAlgebra`, vector-field bracket on `ℝ⁴` (`fderiv_vecFieldBracket_toVecField`), classification as `A_{3,5}^{1/2}` and non-isomorphism with `A_{3,2}` (`isEmpty_lieEquiv_jordanSolvable3`), inner automorphisms (`adExp1`, `adExp2`, `adExp3`, `innerAutSubgroup`), and exact 5-element optimal system (`optimalOneDimSystem`, `isOptimalOneDimSystem_symmetryAlgebra`). |
| `Papers/arxiv_2109_02060/SimilarityReductions.lean` | Subsubsections 2.1.1–2.1.3 (Eqs. (9)–(15), (17)–(19)) | Static reduction (`isMadelungSolution_static_of_ode`, `hasDerivAt_staticQuadratureInvariant`, `isMadelungSolution_static_nonempty`), spatially homogeneous reduction (`isMadelungSolution_spatiallyHomogeneous_iff`), traveling-wave reduction (`isMadelungSolution_travelingWave_of_ode`, `hasDerivAt_travelingWaveQuadratureInvariant`, `isMadelungSolution_travelingWave_nonempty`), and discrepancy theorems for Eqs. (13)/`C_2`, (15), and (18)/`\bar{C}_2`. |
| `Papers/arxiv_2109_02060/ScalingReduction.lean` | Subsubsection 2.1.4 (Eqs. (22)–(25)) | Similarity variable and ansatz (`scalingSimVar`, `scalingAnsatzRho`, `scalingAnsatzU`), finite scaling invariance (`scalingSimVar_scale`, `scaleRho_scalingAnsatzRho`, `scaleU_scalingAnsatzU`), exact PDE-to-ODE reduction (`isMadelungSolution_scaling_of_ode`), non-vacuity witnesses, and discrepancy witness for Eqs. (23) and (25). |
| `Papers/arxiv_2109_02060/ErmakovPinney.lean` | Subsubsection 2.1.4 (Eq. (26)) | Small-`R` Ermakov–Pinney limit (`ermakovPinneyResidual`, `scalingReducedODEResidual_eq_ermakovPinney_add`), Ermakov–Lewis invariant (`hasDerivAt_ermakovLewisInvariant`, `hasDerivAt_ermakovLewisInvariant_eq_zero`), Pinney nonlinear superposition (`isErmakovSolOn_pinneySuperposition`, `ermakovPinneyResidual_pinneySuperposition`, `ermakovPinney_pinneySuperposition`), and explicit periodic profiles (`ermakovPinney_periodicProfile`, `ermakovLewisInvariant_periodicErmakovPinneyProfile_eq`). |
| `Papers/arxiv_2109_02060/PainleveODE.lean` | Subsubsections 2.1.1 & 2.1.3 (Eqs. (16), (20)–(21)), Appendix C | ARS singularity analysis in `PowerSeries ℂ` for Eqs. (14) and (19): leading-order balance (`ars_leading_order_iff`), resonances `S ∈ {-1, 3}` (`resonancePoly_eq_zero_iff`), order-3 compatibility (`coeff_three_reducedODEOp_eq_zero`), and all-orders series existence and uniqueness (`existsUnique_painleveSeries`). |
| `Papers/arxiv_2109_02060/PainlevePDE.lean` | Section 3 (Eqs. (27)–(28)), Appendix C | WTC–Kruskal Painlevé test for Eqs. (2)–(3): unique exponents `(-1, -1)`, two-branch leading coefficients (`pde_leading_coeffs_branches_iff`), `2 × 2` resonance matrix with indices `{-1, 2, 2, 3}` (`det_pdeResonanceMatrix_eq_zero_iff`), kernel dimensions at `s = 2, 3`, invertibility for `n ≥ 4`, and order `0, 1, 2, 3` compatibility (`coeff_zero_pdeE1Op`–`coeff_three_pdeE2Op`). |
