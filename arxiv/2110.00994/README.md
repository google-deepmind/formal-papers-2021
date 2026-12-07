# Formalization of `arXiv:2110.00994v2`: *A convex dual formulation for a large class of non-convex models in variational optimization*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Fabio Silva Botelho, *"A convex dual formulation for a large class of non-convex models in variational optimization"* (`arXiv:2110.00994v2`). All theorems, counterexamples, and refutations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Note on Refuted Source Claims**: Two key claims in `arXiv:2110.00994v2` — the unconditioned Section 1 convexity claim for $J^*$ (`main.tex:179-180`, together with the boundary-mode second-variation sign claim `main.tex:169, 176`) and the unconditioned Theorem 2.1 global minimization and $E_h^+$ convexity claims (`main.tex:187-196, 224`) — are **false** as stated (when $0 \notin A_h^+$, or for `main.tex:169, 176` at $\hat{u} \in A_h^+ \setminus (A_h^+)^0$; see [Formalization Notes](#formalization-notes)). Accordingly, the unconditioned forms are refuted by public zero-`sorry` disproof theorems on $B(0, 1) \subset \mathbb{R}^3$, while all sound definitions, upstream lemmas, sharp repaired theorems under $0 \in A_h^+$, and nonzero non-vacuity witnesses are formalized in full.

## Source & Attribution

- **Title**: *A convex dual formulation for a large class of non-convex models in variational optimization*
- **Author(s)**: Fabio Silva Botelho
- **Copyright**: Copyright © 2022 Fabio Silva Botelho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00994 (`arXiv:2110.00994v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Canonical Carriers

Let $\Omega \subset \mathbb{R}^3$ be an open, bounded, connected set with a Lipschitz boundary (`Papers.arxiv_2110_00994.IsRegularDomain`, built on `MeasureTheory.IsBoundedLipschitzDomain` and `IsConnected`), and let $U_h \subseteq W_0^{1,2}(\Omega)$ be a finite-dimensional FEM/FD subspace with $\gamma\nabla^2 + K > \mathbf{0}$ (`Papers.arxiv_2110_00994.HasPosDefQuadF`). The primal and dual spaces use canonical Sobolev and Lebesgue carriers:

- **Ambient Euclidean space**: `Papers.arxiv_2110_00994.Euclidean3 := EuclideanSpace ℝ (Fin 3)`
- **Primal Sobolev space** $U = W_0^{1,2}(\Omega)$: `Papers.arxiv_2110_00994.PrimalSpace Omega := TauCeti.W1p0 (volume : Measure Euclidean3) Omega 2`
- **Dual space** $Y = Y^* = L^2(\Omega)$: `Papers.arxiv_2110_00994.DualSpace Omega := MeasureTheory.Lp ℝ 2 (domainMeasure Omega)`
- **3D Sobolev embedding** $W_0^{1,2}(\Omega) \hookrightarrow L^6(\Omega) \subseteq L^4(\Omega)$: `Papers.arxiv_2110_00994.memLp_primalValue_six`, `Papers.arxiv_2110_00994.memLp_primalValue_four`, and `Papers.arxiv_2110_00994.memLp_primalValue_sq_two`

For parameters $\alpha, \beta, \gamma, K > 0$ and forcing $f \in L^2(\Omega)$, `arXiv:2110.00994v2` studies the Ginzburg–Landau primal functional
$$J(u) = \frac{\gamma}{2}\int_\Omega \nabla u \cdot \nabla u\,dx + \frac{\alpha}{2}\int_\Omega (u^2 - \beta)^2\,dx - \langle u, f\rangle_{L^2}$$
on $U_h$ via the difference-of-convex decomposition $J(u) = -F(u) + G(u)$, where
$$G(u) = \frac{\alpha}{2}\int_\Omega (u^2 - \beta)^2\,dx + \frac{K}{2}\int_\Omega u^2\,dx, \qquad F(u) = -\frac{\gamma}{2}\int_\Omega \nabla u \cdot \nabla u\,dx + \frac{K}{2}\int_\Omega u^2\,dx + \langle u, f\rangle_{L^2},$$
with polar conjugates $G^*(v_1^*) = \sup_{u \in A_h^+} \{\langle u, v_1^*\rangle_{L^2} - G(u)\}$, $F^*(v_1^*) = \sup_{u \in U_h} \{\langle u, v_1^*\rangle_{L^2} - F(u)\}$, and dual functional $J^*(v_1^*) = F^*(v_1^*) - G^*(v_1^*)$ on $Y^* = L^2(\Omega)$.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2110_00994/Defs.lean` | Canonical $U = W_0^{1,2}(\Omega)$ and $Y = Y^* = L^2(\Omega)$ carriers, subspace $U_h$, primal/dual functionals ($J$, $G$, $F$, $\delta J$, $\delta^2 J$, $A_h^+$, $(A_h^+)^0$, $C_h^+$, $E_h^+$, $G^*$, $F^*$, $J^*$, $G_2$), `HasPosDefQuadF`, `IsQuadFResolvent`, `IsDualCriticalPoint`, and `primalJ_eq_neg_quadF_add_primalG`. |
| `Papers/arxiv_2110_00994/PolarDuality.lean` | Section 1 Sobolev embeddings (`memLp_primalValue_six`, `memLp_primalValue_four`), `quadFBilin` algebra, and Gateaux derivatives of $F$, $J$, $G$, and $\delta J$ (`hasDerivAt_quadF`, `hasDerivAt_primalJ`, `hasDerivAt_primalG`, `hasDerivAt_firstVarJ`). |
| `Papers/arxiv_2110_00994/DualConvexity.lean` | Galerkin resolvent $(\gamma\nabla^2 + K)^{-1}$ on $U_h$ (`quadFResolvent`), `conjugateFStar_eq_of_isQuadFResolvent`, `hasDerivAt_conjugateFStar`, `convexOn_conjugateFStar`, and `primalG_strong_convex_diff` / `conjugateGStar_hasDerivAt_of_strongConvex`. |
| `Papers/arxiv_2110_00994/DualAttainment.lean` | Closedness of $A_h^+$ (`isClosed_stabilitySetAPlusSub`), coercivity/attainment of $G^*(v_1^*)$ (`exists_isMax_conjugateGStar`), and uniqueness of attaining maximizers at dual critical points (`conjugateGStar_attained_of_hasDerivAt`). |
| `Papers/arxiv_2110_00994/DualInfimalConv.lean` | Infimal-convolution Bregman formula (`dualJStar_eq_sInf_bregman_add_primalJ`), strong duality (`sInf_range_dualJStar_eq_sInf_primalJ_on_APlus`), `bddBelow_range_primalJ`, and sharp convexity repairs under $0 \in A_h^+$ (`mem_stabilitySetAPlusSub_of_zero_mem`, `convexOn_primalJ_of_zero_mem`, `convex_admissibleEPlusSub_of_zero_mem`, `convexOn_dualJStar_of_zero_mem`). |
| `Papers/arxiv_2110_00994/ShellPoincare.lean` | 3D Sobolev–Poincaré inequality (`integral_primalValue_sq_le_poincareConstant_mul_gradient_sq`) and strict origin stability $0 \in (A_h^+)^0$ for $2\alpha\beta C_P(\Omega) < \gamma$ (`zero_mem_stabilitySetAPlusInteriorSub_of_gt_poincareConstant`). |
| `Papers/arxiv_2110_00994/RadialBump.lean` | Smooth radial plateau bump (`exists_fixed_radialBump_ballDomain`) and four disjoint congruent off-center bumps (`exists_four_disjoint_congruent_bumps_ballDomain`) on $B(0, 1) \subset \mathbb{R}^3$. |
| `Papers/arxiv_2110_00994/MainTheorem.lean` | Sound critical-point identities (`conjugateGStar_attained_at_u0_of_isDualCriticalPoint`, `zero_duality_gap_of_isDualCriticalPoint`, `firstVarG_eq_inner_of_isDualCriticalPoint`, `firstVarJ_eq_zero_of_isDualCriticalPoint`), sharp repaired Theorem 2.1 under $0 \in A_h^+$ (`main_duality_principle`), and nonzero non-vacuity (`nonvacuous_main_duality_principle_on_ball3`). |
| `Papers/arxiv_2110_00994/ErrataBasics.lean` | Failure of $0 \in A_h^+$ unconditionally (`exists_beta_not_zero_mem_stabilitySetAPlusSub`), non-convexity of $E_h^+$ (`errata_not_convex_admissibleEPlusSub_without_zero_mem`), non-convexity of $J$ (`errata_not_convexOn_primalJ_without_zero_mem`), and non-strawman boundary-mode sign failure of `main.tex:169, 176` (`errata_secondVarJ_sub_hessian_mul_neg`). |
| `Papers/arxiv_2110_00994/ErrataDualNonconvexity.lean` | Refutation of unconditioned Section 1 convexity of $J^*$ on $Y^*$ without $0 \in A_h^+$ (`errata_not_convexOn_dualJStar_without_zero_mem`). |
| `Papers/arxiv_2110_00994/ErrataCounterexamples.lean` | Refutation of unconditioned Theorem 2.1 global minimization without $0 \in A_h^+$ (`errata_main_duality_principle_false_without_zero_mem`). |
| `Papers/arxiv_2110_00994.lean` | Top-level umbrella exporting all 11 modules. |

## Formalization Notes

- **Paper**: Fabio Silva Botelho, *"A convex dual formulation for a large class of non-convex models in variational optimization"*, `arXiv:2110.00994v2` (2022).
- **Source file**: `main.tex`

### 1. Non-Convexity of $J^*$ on $Y^*$ without $0 \in A_h^+$ (`main.tex:179-180`, plus sign claim `main.tex:169, 176` and Section 1 Lagrange-Multiplier Disposition `main.tex:94-165`)

- **Location in Compiled Source**: `main.tex`, Section 1, lines 94--180.
- **Mathematical Discrepancies**:
  1. At `main.tex:179-180`, Section 1 asserts that $\frac{\partial^2 J^*(v_1^*)}{\partial (v_1^*)^2} \ge \mathbf{0}$ for all $v_1^* \in Y^*$ and hence $J^*$ is globally convex on $Y^* = L^2(\Omega)$, without assuming $0 \in A_h^+$. However, by Bregman/infimal-convolution representation, $J^*(v_1^*) = \inf_{u \in A_h^+} \left\{\frac{1}{2} \langle (\gamma\nabla^2 + K)(u_{\mathrm{res}} - u), u_{\mathrm{res}} - u \rangle + J(u)\right\}$. Whenever $A_h^+$ is nonempty and $0 \notin A_h^+$, every $u \in A_h^+$ is bounded away from $0$ (`uMax ≠ 0` attaining $G^*(0)$), and by evenness $-u_{\max} \in A_h^+$ also attains $G^*(0)$. Thus $G^*(\pm t w) - G^*(0) \ge t \|w\|_{L^2}^2$ has an upward V-kink of slope $\|w\|_{L^2}^2 > 0$ at $v_1^* = 0$ (where $w = u_{\max} \ne 0$), while the quadratic term $F^*(\pm t w)$ has only an $O(t^2)$ second difference. Consequently, for sufficiently small $t > 0$,
     $$\frac{1}{2} J^*(t w) + \frac{1}{2} J^*(-t w) < J^*(0)$$
     at forcing $f \ne 0$, and $J^*$ fails to be globally convex on $Y^*$ (`¬ ConvexOn ℝ Set.univ (dualJStar γ α β K g Uh)`) for *every* forcing $g \in L^2(\Omega)$.
  2. Furthermore, at `main.tex:169` and `main.tex:176`, when $\hat{\lambda}^2 \hat{u} = \mathbf{0}$, the paper writes $\frac{\partial^2 J^*(v_1^*)}{\partial (v_1^*)^2} = \frac{\delta^2 J(\hat{u}) - 6\alpha\hat{\lambda}^2}{(\gamma\nabla^2 + K)(6\alpha\hat{u}^2 - 2\alpha\beta - 6\alpha\hat{\lambda}^2 + K)} \ge 0$, asserting $\delta^2 J(\hat{u}) - 6\alpha\hat{\lambda}^2 \ge \mathbf{0}$ whenever $\hat{\lambda}^2\hat{u} = 0$. At an interior stability point $\hat{u} \in (A_h^+)^0$, the constraint equation $\delta^2 J(\hat{u})[\hat{\lambda}] = 0$ (`main.tex:141`) forces $\hat{\lambda} = 0$, so the inequality reduces trivially to $\delta^2 J(\hat{u}) \ge 0$. However, at a boundary stability point $\hat{u} = 0 \in A_h^+ \setminus (A_h^+)^0$ attaining $G^*(0)$ on a 1-bump subspace $U_h = \mathrm{span}\{u\}$, choosing $\beta = a / (2b)$ yields a nontrivial multiplier $\hat{\lambda} = u \ne 0$ satisfying all $G_2$-stationarity conditions (`main.tex:108-149`: $\delta^2 J(\hat{u})[\hat{\lambda}] = 0$, $\partial G_2/\partial\lambda = \mathbf{0}$ and $\partial G_2/\partial u = \mathbf{0}$ on $U_h$, $\hat{\lambda}^2\hat{u} = 0$ a.e.) as well as $2\alpha\beta < K$, `HasPosDefQuadF γ K Uh`, and positive denominator factor $6\alpha\hat{u}^2 - 2\alpha\beta - 6\alpha\hat{\lambda}^2 + K > 0$ a.e., yet $\langle \delta^2 J(\hat{u})\hat{\lambda}, \hat{\lambda}\rangle - 6\alpha\int_\Omega \hat{\lambda}^4\,dx = -6\alpha\int_\Omega u^4\,dx < 0$.
  3. **Disposition of `main.tex:94-165`**: `Papers.arxiv_2110_00994.lagrangianG2` ([Defs.lean](Papers/arxiv_2110_00994/Defs.lean)) formalizes the augmented functional $G_2(v_1^*, u, \lambda)$ (`main.tex:100-103`). Because the heuristic Lagrange-multiplier / pointwise second-variation calculation in `main.tex:104-165` runs directly into the boundary-mode failure (`main.tex:169, 176`) and omits the origin stability condition $0 \in A_h^+$ needed at `main.tex:179-180`, the Lean formalization proves global attainment of $G^*$ and the sharp convexity of $J^*$ under $0 \in A_h^+$ directly via finite-dimensional coercivity ([DualAttainment.lean](Papers/arxiv_2110_00994/DualAttainment.lean)) and Bregman infimal convolution ([DualInfimalConv.lean](Papers/arxiv_2110_00994/DualInfimalConv.lean)).
- **Lean 4 Disproofs & Sharp Repair**:
  - `Papers.arxiv_2110_00994.errata_not_convexOn_dualJStar_without_zero_mem` ([ErrataDualNonconvexity.lean](Papers/arxiv_2110_00994/ErrataDualNonconvexity.lean)) exhibits an explicit 1-bump subspace $U_h \subset W_0^{1,2}(B(0, 1))$ with $\gamma, \alpha, \beta, K > 0$, $2\alpha\beta < K$, $\gamma\nabla^2 + K > \mathbf{0}$, $A_h^+$ nonempty, $0 \notin A_h^+$, $f \ne 0$, $v_1^* \ne 0$, strict midpoint failure at $f$, and $\forall g : \text{DualSpace }\Omega,\, \neg\text{ConvexOn }\mathbb{R}\text{ Set.univ }(J^*(g))$.
  - `Papers.arxiv_2110_00994.errata_secondVarJ_sub_hessian_mul_neg` ([ErrataBasics.lean](Papers/arxiv_2110_00994/ErrataBasics.lean)) refutes the sign claim `main.tex:169, 176` at a $G_2$-stationary boundary mode $\hat{u} = 0 \in A_h^+ \setminus (A_h^+)^0$.
  - Sharp repair: `Papers.arxiv_2110_00994.convexOn_dualJStar_of_zero_mem` ([DualInfimalConv.lean](Papers/arxiv_2110_00994/DualInfimalConv.lean)) proves global convexity of $J^*$ on $L^2(\Omega)$ under `(0 : Uh) ∈ stabilitySetAPlusSub γ α β Uh`.

### 2. Non-Convexity of $E_h^+$ and Failure of Theorem 2.1 Global Minimization without $0 \in A_h^+$ (`main.tex:187-196, 224`)

- **Location in Compiled Source**: `main.tex`, Section 2, Theorem 2.1 (`main.tex:187-196`) and proof (`main.tex:202-203, 224-226`).
- **Mathematical Discrepancies**:
  1. At `main.tex:224`, the proof claims that $E^+$ is convex (citing Botelho 2020) and hence $\delta J(u_0) = \mathbf{0}$ yields $J(u_0) = \min_{u \in E^+} J(u)$. Without $0 \in A_h^+$, $A_h^+$ can contain two sign-consistent modes $u_+ = M(e_0 + e_1)$ and $u_- = M(-e_0 + e_1)$ in $C_h^+$ while excluding their midpoint $M e_1 \notin A_h^+$, so $E_h^+ = A_h^+ \cap C_h^+$ is **not convex** (and $J$ itself is non-convex on $U_h$).
  2. At `main.tex:187-196`, Theorem 2.1 asserts without assuming $0 \in A_h^+$ that any dual critical point $\hat{v}_1^* \in Y^*$ with $u_0 \in E^+ \cap (A^+)^0$ satisfies $J(u_0) = \inf_{u \in E^+} J(u) = \inf_{v_1^* \in Y^*} J^*(v_1^*) = J^*(\hat{v}_1^*)$. Without $0 \in A_h^+$, there exists a 2-dimensional subspace $U_h = \mathrm{span}\{u_0, u_1\} \subset W_0^{1,2}(B(0, 1))$ spanned by linear combinations $u_0 = e_0 + 2e_1$ and $u_1 = -\frac{3}{2}e_0 + \frac{3}{2}e_1 + e_2$ of three disjoint congruent smooth radial bumps $e_0, e_1, e_2$, with $\gamma, \alpha, \beta, K > 0$, $2\alpha\beta < K$, $\gamma\nabla^2 + K > \mathbf{0}$, $0 \notin A_h^+$, $f \ne 0$, $\hat{v}_1^* \ne 0$, `IsDualCriticalPoint γ α β K f Uh v1Hat u0`, and two distinct strictly stable feasible points $u_0, u_1 \in E_h^+ \cap (A_h^+)^0$ such that
     $$\inf_{u \in E_h^+} J(u) \le J(u_1) < J(u_0) \quad \text{and} \quad \inf_{v_1^* \in Y^*} J^*(v_1^*) \le J(u_1) < J(u_0),$$
     with both infima finite and bounded below (`BddBelow`). Meanwhile, the local stationarity and zero-gap identities $\delta J(u_0) = \mathbf{0}$ and $J(u_0) = J^*(\hat{v}_1^*)$ remain sound whenever $u_0 \in (A_h^+)^0$ and $A_h^+$ is nonempty.
- **Lean 4 Disproofs & Sharp Repair**:
  - `Papers.arxiv_2110_00994.errata_not_convex_admissibleEPlusSub_without_zero_mem`, `Papers.arxiv_2110_00994.errata_not_convexOn_primalJ_without_zero_mem`, and `Papers.arxiv_2110_00994.exists_beta_not_zero_mem_stabilitySetAPlusSub` ([ErrataBasics.lean](Papers/arxiv_2110_00994/ErrataBasics.lean)).
  - `Papers.arxiv_2110_00994.errata_main_duality_principle_false_without_zero_mem` ([ErrataCounterexamples.lean](Papers/arxiv_2110_00994/ErrataCounterexamples.lean)).
  - Sharp repairs under $0 \in A_h^+$: `Papers.arxiv_2110_00994.mem_stabilitySetAPlusSub_of_zero_mem`, `Papers.arxiv_2110_00994.convexOn_primalJ_of_zero_mem`, `Papers.arxiv_2110_00994.convex_admissibleEPlusSub_of_zero_mem` ([DualInfimalConv.lean](Papers/arxiv_2110_00994/DualInfimalConv.lean)), `Papers.arxiv_2110_00994.main_duality_principle`, and `Papers.arxiv_2110_00994.nonvacuous_main_duality_principle_on_ball3` ([MainTheorem.lean](Papers/arxiv_2110_00994/MainTheorem.lean)), supported by `Papers.arxiv_2110_00994.zero_mem_stabilitySetAPlusInteriorSub_of_gt_poincareConstant` ([ShellPoincare.lean](Papers/arxiv_2110_00994/ShellPoincare.lean)).

### 3. Minor Notational Typos in Theorem 2.1 (`main.tex:187-199`)

- `main.tex:187` writes $\hat{v}^* \in Y^*$ and $\delta J^*(\hat{v}^*) = \mathbf{0}$, whereas `main.tex:188` and the proof write $\hat{v}_1^*$;
- `main.tex:194` writes $J_1^*(\hat{v}_1^*)$ where `main.tex:92, 222, 231` define and use $J^*(\hat{v}_1^*)$;
- `main.tex:199` writes $G_1^*(\hat{v}_1^*)$ where `main.tex:82` defines $G^*(\hat{v}_1^*)$.
- In Lean 4, `IsDualCriticalPoint` ([Defs.lean](Papers/arxiv_2110_00994/Defs.lean)) and `main_duality_principle` ([MainTheorem.lean](Papers/arxiv_2110_00994/MainTheorem.lean)) consistently use `v1Hat : DualSpace Omega`, `dualJStar`, and `conjugateGStar`.

**Downstream results not formalized (depend on the unconditioned Section 1 claims (`main.tex:169, 176, 179-180`) and the unconditioned §2 result (`main.tex:187-196, 224`))**: None — no compiled claims follow `main.tex:187-196` in `arXiv:2110.00994v2`.

Theorem 2.1 is the final theorem of `arXiv:2110.00994v2`; its unconditioned global-minimization form without $0 \in A_h^+$ is omitted rather than conditionally wrapped, while all sound components (`conjugateGStar_attained_at_u0_of_isDualCriticalPoint`, `zero_duality_gap_of_isDualCriticalPoint`, `firstVarG_eq_inner_of_isDualCriticalPoint`, `firstVarJ_eq_zero_of_isDualCriticalPoint`) and the sharp repaired theorems under $0 \in A_h^+$ are proved in full.
