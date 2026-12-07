# Stability for Constrained Minimax Optimization (`arXiv:2111.05680v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stability for Constrained Minimax Optimization*
- **Author(s)**: Yu-Hong Dai, Liwei Zhang
- **Copyright**: Copyright © 2021 Yu-Hong Dai, Liwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05680 (`arXiv:2111.05680v1`, 2021-11-10); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Root module**: [`Papers/arxiv_2111_05680.lean`](Papers/arxiv_2111_05680/) (`namespace Papers.arxiv_2111_05680`)
- **Axiom basis**: Verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, and theorems in Sections 1–4 of `arXiv:2111.05680v1` for finite-dimensional constrained minimax optimization problems

$$\min_{x \in \Phi} \max_{y \in Y(x)} f(x, y), \qquad \Phi = \{x \mid H(x) = 0,\; G(x) \le 0\}, \quad Y(x) = \{y \mid h(x, y) = 0,\; g(x, y) \le 0\},$$

reusing canonical nonlinear programming (`PaperLib.Optimization.NonlinearProgramming.*`) and finite-dimensional variational analysis (`PaperLib.Optimization.VariationalAnalysis.*`) carriers and theorems. Five discrepancies identified in the source text are documented with formal counterexamples in [Formalization Notes](#formalization-notes), and the main theorems use the sharp repaired hypotheses and matrix signs.

## Section-to-Module Mapping

| Source Section / Labels | Module | Main Formalized Results |
| :--- | :--- | :--- |
| Sec. 1–2 ((1.1), Definition 1.1, Definition 2.1) | [`Defs.lean`](Papers/arxiv_2111_05680/Defs.lean) | `ConstrainedMinimax`, `IsLocalMinimax`, `lowerProgram`/`upperProgram`, `HasLowerKKT`, `HasLowerLICQ`, `HasLowerStrictCompl`, `lowerCriticalCone`, `HasLowerSSOSC`, `HasLowerJUC` |
| Sec. 2–3 ((2.5), (2.8), (2.11), (2.14), Definition 3.1) | [`UpperDefs.lean`](Papers/arxiv_2111_05680/UpperDefs.lean) | `HasUpperKKT`, `HasFullKKT`, `HasUpperLICQ`, `HasUpperMFCQ`, `upperCriticalCone`, `upperMultiplierSet`, `kktMatrix`, `crossBlock`, `schurReducedHessian`, `HasUpperJUC` |
| Sec. 3–4 ((3.1), Definition 3.2, (4.2), Definition 4.1, Definition 4.2) | [`KojimaDefs.lean`](Papers/arxiv_2111_05680/KojimaDefs.lean) | `posPart`, `negPart`, `PrimalDual`, `ConstrainedMinimax.kojimaMap`, `ConstrainedMinimax.genEqMap`, `kktCone`, `kktNormalCone`, `IsLocalC2Perturbation`, `IsStronglyRegular`, `IsLocalLipschitzHomeoAt`, `HasPropertyA` |
| Sec. 2 (Lemma 2.1) | [`ImplicitLower.lean`](Papers/arxiv_2111_05680/ImplicitLower.lean) | `exists_lowerJUC_trajectory` (`C^2 \to C^1`), `exists_lowerJUC_trajectory_contDiffTwo` (`C^3 \to C^2`), `lowerHessianY` continuity |
| Sec. 2 (Lemma 2.2) | [`LowerQuadraticGrowth.lean`](Papers/arxiv_2111_05680/LowerQuadraticGrowth.lean) | `exists_uniform_lower_quadratic_growth`, `exists_nhds_valueFunction_le_of_isLocalMinimax`, `isUnit_kktMatrix`, `det_kktMatrix_ne_zero`, `eventually_isUnit_kktMatrix` |
| Sec. 2 (Proposition 2.1, (2.6), (2.7)) | [`ValueFunction.lean`](Papers/arxiv_2111_05680/ValueFunction.lean) | `hasFDerivAt_valueFunction`, `contDiffAt_valueFunction`, `hessianMatrix_valueFunction_eq`, `hessianMatrix_upperLagrangian_valueFunction_eq` |
| Sec. 2 (Theorem 2.2, (2.17)) | [`SufficientOptimality.lean`](Papers/arxiv_2111_05680/SufficientOptimality.lean) | `localMinimax_and_quadraticGrowth_of_upperSSOSC` |
| Sec. 2 (Theorem 2.1, (2.13)) | [`OptimalityConditions.lean`](Papers/arxiv_2111_05680/OptimalityConditions.lean) | `secondOrderNecessary_lower_of_isLocalMinimax_hasLowerLICQ`, `upperMultiplierSet_nonempty_compact_convex`, `secondOrderNecessary_upper_of_isLocalMinimax_hasUpperMFCQ` |
| Sec. 3–4 ((3.11), (4.4), `(d) \implies (c)`) | [`KojimaGenEq.lean`](Papers/arxiv_2111_05680/KojimaGenEq.lean) | `flipUpperIneq`, `kojimaMap_eq_iff_mem_genEq_add_kktNormalCone`, `contDiffAt_genEqMap`, `isLocalLipschitzHomeoAt_kojimaMap_of_isStronglyRegular` |
| Sec. 4 (`(c) \iff (d)` of Theorem 4.1) | [`StrongRegularityEquiv.lean`](Papers/arxiv_2111_05680/StrongRegularityEquiv.lean) | `posDirDeriv`, `kojimaDirDeriv`, `isStronglyRegular_of_isLocalLipschitzHomeoAt_kojimaMap`, `isLocalLipschitzHomeoAt_kojimaMap_iff_isStronglyRegular` |
| Sec. 4 ((4.17), branch calculus) | [`KojimaCalculus.lean`](Papers/arxiv_2111_05680/KojimaCalculus.lean) | `affineSpan_upperCriticalCone_eq`, `ConstrainedMinimax.HasUpperJUC.hasPropertyA`, `genEqLinear`, `kojimaLinear`, `kojimaSmooth`, `hasFDerivAt_kojimaSmooth` |
| Sec. 3–4 (Lemma 3.1) | [`KojimaLinearization.lean`](Papers/arxiv_2111_05680/KojimaLinearization.lean) | `injective_kojimaLinear`, `hasStrictFDerivAt_and_isInvertible_kojimaMap_of_hasUpperJUC` |
| Sec. 4 ((4.13), (4.14), Lemma 4.1) | [`ClarkeKojima.lean`](Papers/arxiv_2111_05680/ClarkeKojima.lean) | `bouligandJacobian_kojimaMap_eq`, `clarkeJacobian_kojimaMap_eq`, `hasMaximalRankClarkeJacobian_kojimaMap_of_hasPropertyA` |
| Sec. 3 (perturbation continuity) | [`PerturbationDerivs.lean`](Papers/arxiv_2111_05680/PerturbationDerivs.lean) | `contAt_pert_lower_derivs`, `contAt_pert_upper_derivs`, `pert_eventually_hasLowerJUC`, `pert_schurReducedHessian_continuousAt` |
| Sec. 3 (Theorem 3.1, Part I) | [`KojimaBranch.lean`](Papers/arxiv_2111_05680/KojimaBranch.lean) | `exists_c1_kkt_branch` (`C^1` implicit primal-dual KKT branch, local uniqueness, active-set invariance) |
| Sec. 3 (Theorem 3.1) | [`JacobianStability.lean`](Papers/arxiv_2111_05680/JacobianStability.lean) | `exists_c1_stability_of_hasUpperJUC` (persistence of `HasUpperJUC`, `IsLocalMinimax`, active sets, local uniqueness) |
| Sec. 4 (Theorem 4.1, non-vacuity witnesses) | [`StrongRegularity.lean`](Papers/arxiv_2111_05680/StrongRegularity.lean) | `locallyLipschitzAt_kojimaMap`, `isLocalLipschitzHomeoAt_kojimaMap_of_hasMaximalRankClarkeJacobian`, `strong_regularity_characterization`, `strongRegularity_of_hasUpperJUC`, `witness_stability_hasUpperJUC_c2Perturbation`, `witness_propertyA_without_upperStrictCompl` |
| Errata 1–2 (Definition 2.1, Lemma 2.1) | [`ErrataLower.lean`](Papers/arxiv_2111_05680/ErrataLower.lean) | `erratum_defJac_literal`, `erratum_lemImp_not_C2` |
| Errata 3 ((2.8)) | [`ErrataCrossBlock.lean`](Papers/arxiv_2111_05680/ErrataCrossBlock.lean) | `ConstrainedMinimax.crossBlockLiteral`, `erratum_Nx_sign_transpose` |
| Errata 4–5 (Theorem 4.1, (4.8)) | [`ErrataStability.lean`](Papers/arxiv_2111_05680/ErrataStability.lean) | `erratum_thsR_twice_diff_only`, `erratum_LGeKKT_omits_base_H` |
| Umbrella barrel | [`arxiv_2111_05680.lean`](Papers/arxiv_2111_05680/) | Public re-export of all 20 leaf modules |

## Upstream Mathematical Libraries Used

- **Mathlib**: Fréchet/implicit `ContDiff` calculus, Schur complements, finite-dimensional inner product spaces, compactness/convexity.
- **TauCeti**: Product Fréchet and second-derivative symmetry lemmas (`TauCeti.Analysis.Calculus.*`).
- **PaperLib**:
  - `PaperLib.Optimization.NonlinearProgramming.{KarushKuhnTucker,MFCQ,SecondOrder,SecondOrderNecessity,Sensitivity}`
  - `PaperLib.Optimization.VariationalAnalysis.{ClarkeJacobian,ClarkeInverse,NormalCone}`

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2111_05680
lake exe module-system Papers.arxiv_2111_05680
```

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2111.05680v1`, Yu-Hong Dai & Liwei Zhang, *"Stability for Constrained Minimax Optimization"*, 2021-11-10). Five discrepancies in literal compiled statements are documented below, each accompanied by a compiling Euclidean counterexample in positive dimensions and the sharp repaired statement used in the main formalization.

---

### 1. Lower-level critical cone sign and nonzero direction in Definition 2.1 (and Theorem 2.1)

- **Source location**: Section 2, Definition 2.1 (`main.tex` lines 167, 173); also Theorem 2.1 (`main.tex` lines 468–475, where (2.12) has `0 \ge \lambda^*` and (2.13) uses `\le 0`).
- **Discrepancy**: Because the lower-level problem at fixed $x^*$ is $\max_{y \in Y(x^*)} f(x^*, y)$, a feasible direction $d_y$ satisfying $J_y h(x^*, y^*) d_y = 0$ and $J_y g_\alpha(x^*, y^*) d_y \le 0$ cannot strictly improve the linear approximation of $f(x^*, \cdot)$ precisely when $\nabla_y f(x^*, y^*)^\top d_y \le 0$ is *excluded* or reversed: specifically, the critical cone for maximization requires $0 \le \nabla_y f(x^*, y^*)^\top d_y$ (equivalently $\nabla_y (-f)(x^*, y^*)^\top d_y \le 0$), whereas line 173 writes $\nabla_y f(x^*, y^*)^\top d_y \le 0$. In addition, the strict second-order condition $\langle d_y, \nabla^2_{yy} L\, d_y \rangle < 0$ in Definition 2.1 (`main.tex` line 167) applies only to nonzero vectors $d_y \ne 0$, since at $d_y = 0 \in C_{x^*}(y^*)$ the quadratic form vanishes identically (whereas Theorem 2.1 (`main.tex` line 475, equation (2.13)) uses the non-strict $\le 0$, and equation (2.12) (`main.tex` lines 468–470) has a `0 \ge \lambda^*` sign typo for `0 \le \lambda^*`).
- **Counterexample**: [`erratum_defJac_literal`](Papers/arxiv_2111_05680/ErrataLower.lean#L196-L314) in [`ErrataLower.lean`](Papers/arxiv_2111_05680/ErrataLower.lean) constructs a $C^\infty$ constrained minimax problem of dimensions $(n, m, n_1, n_2, m_1, m_2) = (2, 3, 1, 1, 1, 1)$ satisfying `IsLocalMinimax`, `HasLowerJUC`, and `HasUpperJUC`, and proves that `(0 : E3) ∈ lowerCriticalConeLiteral` violates `< 0`, `lowerCriticalConeLiteral ≠ lowerCriticalCone`, and a nonzero vector `d ∈ lowerCriticalConeLiteral` satisfies `¬ (∇²_{yy} L(d, d) < 0)`.
- **Sharp formulation**: [`ConstrainedMinimax.lowerCriticalCone`](Papers/arxiv_2111_05680/Defs.lean) uses `0 ≤ fderiv ℝ (P.obj x) y d`, and [`ConstrainedMinimax.HasLowerSSOSC`](Papers/arxiv_2111_05680/Defs.lean) quantifies over `d ∈ P.lowerCriticalCone x y` with `d ≠ 0`.

---

### 2. Regularity order of the implicit lower-level trajectory in Lemma 2.1

- **Source location**: Section 2, Lemma 2.1 (`main.tex` line 183).
- **Discrepancy**: Lemma 2.1 assumes $f, h, g$ are twice continuously differentiable ($C^2$) and concludes that the local lower-level KKT solution mapping $x \mapsto (y(x), \mu(x), \lambda(x))$ is $C^2$. However, the implicit equation system for the lower-level KKT conditions uses $\nabla_y f$, $\nabla_y h$, and $\nabla_y g$, which are only $C^1$ when $f, h, g$ are $C^2$. Applying the implicit function theorem therefore guarantees $C^1$ regularity of $(y, \mu, \lambda)$, while $C^2$ regularity of the trajectory requires $C^3$ data.
- **Counterexample**: [`erratum_lemImp_not_C2`](Papers/arxiv_2111_05680/ErrataLower.lean#L428-L610) in [`ErrataLower.lean`](Papers/arxiv_2111_05680/ErrataLower.lean) exhibits a $C^2$ constrained minimax problem of dimensions $(1, 2, 1, 1, 1, 1)$ (using $\phi_3(t) = t^2 |t| / 6 \in C^2$) satisfying `IsLocalMinimax`, `HasLowerJUC`, and `HasUpperJUC`, and proves that every continuous local lower KKT trajectory `(y, \mu, \lambda)` is $C^1$ at $x^*$ with `fderiv ℝ y x* e₀ = e₀` yet is neither twice differentiable nor $C^2$ at $x^*$.
- **Sharp formulation**: [`exists_lowerJUC_trajectory`](Papers/arxiv_2111_05680/ImplicitLower.lean) proves $C^1$ regularity under $C^2$ data, and [`exists_lowerJUC_trajectory_contDiffTwo`](Papers/arxiv_2111_05680/ImplicitLower.lean) proves $C^2$ regularity under $C^3$ data.

---

### 3. Cross-derivative block sign and transpose in (2.8)

- **Source location**: Section 2, (2.8) (`main.tex` lines 231–238), used in Proposition 2.1 (lines 226–227), Theorem 2.1 (line 486), Theorem 2.2 (line 503), and Definition 4.2 (line 1007).
- **Discrepancy**: Equation (2.5) defines the active lower-level KKT matrix $K_\alpha(x)$ with off-diagonal constraint rows/columns involving $-J_y g_\alpha(x, y)$ (matching $L(x, y, \mu, \lambda) = f + \mu^\top h - \lambda^\top g$). Differentiating the active KKT stationarity system with respect to $x$ yields the right-hand block $\widetilde{N}_\alpha(x)$ whose top block is $\nabla^2_{yx} L$ (the transpose of `crossHessian`, since the first block row indexes $y \in \mathbb{R}^m$ and the columns index $x \in \mathbb{R}^n$) and whose bottom inequality block is $-J_x g_\alpha(x, y)$. The literal definition in (2.8) writes $\nabla^2_{xy} L$ and $+J_x g_\alpha$.
- **Counterexample**: [`erratum_Nx_sign_transpose`](Papers/arxiv_2111_05680/ErrataCrossBlock.lean#L88-L416) in [`ErrataCrossBlock.lean`](Papers/arxiv_2111_05680/ErrataCrossBlock.lean) exhibits a $C^\infty$ constrained minimax problem of dimensions $(2, 2, 1, 1, 1, 1)$ satisfying `IsLocalMinimax`, `HasLowerJUC`, and `HasUpperJUC`, proving that the value function Hessian `hessianMatrix φ x*` equals `P.schurReducedHessian` built from `crossBlock`, whereas the Schur complement formed with [`ConstrainedMinimax.crossBlockLiteral`](Papers/arxiv_2111_05680/ErrataCrossBlock.lean#L42-L51) disagrees in both the `(0, 0)` and `(0, 1)` entries.
- **Sharp formulation**: [`ConstrainedMinimax.crossBlock`](Papers/arxiv_2111_05680/UpperDefs.lean) uses `(P.crossHessian x y μ lam)ᵀ` and `-jacobianMatrix (fun x' (j : A) ↦ P.lowerIneq j.1 x' y) x`, with which [`hessianMatrix_valueFunction_eq`](Papers/arxiv_2111_05680/ValueFunction.lean) holds identically.

---

### 4. Twice continuous differentiability ($C^2$) vs mere twice differentiability in Theorem 4.1

- **Source location**: Section 4, Theorem 4.1 (`main.tex` line 1289).
- **Discrepancy**: The opening statement of Theorem 4.1 (`main.tex` line 1289) requires $f, h, g$ to be twice differentiable and $H, G$ to be twice continuously differentiable ($C^2$) around $(x^*, y^*)$, rather than assuming $C^2$ regularity for all five maps $f, H, G, h, g$. Without continuity of the second derivatives of $f, h, g$, the Kojima map $F$ can remain locally Lipschitz and strictly differentiable at $z^*$ (so Property A `(a)` and strong regularity `(d)` both hold), while oscillating second derivatives force singular matrices into $\partial_B F(z^*) \subseteq \partial_C F(z^*)$ and destroy local injectivity of $F$ near $z^*$ (causing both `(b)` and `(c)` to fail).
- **Counterexample**: [`erratum_thsR_twice_diff_only`](Papers/arxiv_2111_05680/ErrataStability.lean#L691-L776) in [`ErrataStability.lean`](Papers/arxiv_2111_05680/ErrataStability.lean) builds a `(2, 2, 1, 1, 1, 1)` problem with $C^\infty$ upper constraints $H, G$ and everywhere twice differentiable $f, h, g$ (via $t^4 \sin(1/t)$) satisfying `IsLocalMinimax`, `HasFullKKT`, `HasLowerJUC`, `HasUpperJUC`, `HasPropertyA`, `IsStronglyRegular`, and `LocallyLipschitzAt P.kojimaMap zStar`, while proving both `¬ HasMaximalRankClarkeJacobian P.kojimaMap zStar` and `¬ IsLocalLipschitzHomeoAt P.kojimaMap zStar`.
- **Sharp formulation**: [`strong_regularity_characterization`](Papers/arxiv_2111_05680/StrongRegularity.lean) (along with [`hasMaximalRankClarkeJacobian_kojimaMap_of_hasPropertyA`](Papers/arxiv_2111_05680/ClarkeKojima.lean) and [`isLocalLipschitzHomeoAt_kojimaMap_iff_isStronglyRegular`](Papers/arxiv_2111_05680/StrongRegularityEquiv.lean)) assumes `ContDiffAt ℝ 2` ($C^2$) at `(x*, y*)`.

---

### 5. Base value term $\mathcal{H}(z^*)$ in the linearized generalized equation (4.8)

- **Source location**: Section 4, Definition 4.1 and (4.8) (`main.tex` lines 975–988).
- **Discrepancy**: The linearized generalized equation (4.8) at a solution $z^*$ is written as $\eta \in \mathcal{J}\mathcal{H}(z^*)(z - z^*) + N_{\mathcal{K}}(z)$, omitting the base value $\mathcal{H}(z^*)$. By (4.2) (`genEqMap`), the inequality components of $\mathcal{H}(z^*)$ equal $(-G_i(x^*), -g_j(x^*, y^*))$. Whenever an inequality constraint is strictly inactive at $(x^*, y^*)$—for example $G_i(x^*) < 0$ with multiplier $v^*_i = 0$—the corresponding inequality component of $\mathcal{H}(z^*)$ equals $(-G_i(x^*), -g_j(x^*, y^*)) \ne 0$ (strictly positive on inactive indices), whereas $N_{\mathbb{R}_+}(v_i) = \{0\}$ for $v_i > 0$ and $(-\infty, 0]$ at $v_i = 0$ (so $N_{\mathbb{R}_+}(v_i) \subseteq (-\infty, 0]$ for all $v_i \ge 0$). Consequently, when $\mathcal{J}G_i(x^*) = 0$ (e.g., $G_i(x) \equiv -1$), perturbations $\eta$ with a positive coordinate $\eta_{v, i} > 0$ cannot lie in $\mathcal{J}\mathcal{H}(z^*)(z - z^*) + N_{\mathcal{K}}(z)$ unless the offset $\mathcal{H}(z^*)$ is included, even for an affine problem that is strongly regular in the standard Robinson sense (Definition 4.1 with $\mathcal{H}(z^*)$).
- **Counterexample**: [`erratum_LGeKKT_omits_base_H`](Papers/arxiv_2111_05680/ErrataStability.lean#L785-L880) in [`ErrataStability.lean`](Papers/arxiv_2111_05680/ErrataStability.lean) constructs a $C^\infty$ quadratic minimax problem of dimensions $(2, 2, 1, 1, 1, 1)$ with strictly inactive inequality constraints satisfying `IsLocalMinimax`, `HasFullKKT`, `HasUpperJUC`, `HasPropertyA`, `IsStronglyRegular`, and `IsLocalLipschitzHomeoAt P.kojimaMap zStar`, and proves that for every $\delta > 0$ there is $\eta \in \overline{B}(0, \delta)$ with no solution $z$ to `η ∈ fderiv ℝ P.genEqMap z'_Star (z - z'_Star) +ᵥ kktNormalCone z`.
- **Sharp formulation**: [`ConstrainedMinimax.IsStronglyRegular`](Papers/arxiv_2111_05680/KojimaDefs.lean) formalizes Robinson strong regularity using `P.genEqMap zStar + fderiv ℝ P.genEqMap zStar (z - zStar) +ᵥ kktNormalCone z`.
