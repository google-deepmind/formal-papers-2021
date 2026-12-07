# Boundary Homogenization of a Class of Obstacle Problems (`arXiv:2104.06877v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the variational setup, sound well-posedness results, **formal refutation
of the central corrector lemma (`Proposition \ref{prop}`, `main.tex:338-355`)**, and auxiliary
statement discrepancy counterexamples for Jingzhi Li, Hongyu Liu, Lan Tang, and Jiangwen Wang,
*"Boundary homogenization of a class of obstacle problems"* (`arXiv:2104.06877v1`).

**Scope and Formalization Status**: All definitions, sound variational existence theorems
(`existsUnique_microMinimizer`, `existsUnique_homogenizedMinimizer`,
`existsUnique_interiorMicroMinimizer`), the standing-hypothesis non-vacuity theorem
(`standingHypotheses_nonvacuous_annulus3`), the zero-`sorry` refutation of `Proposition \ref{prop}`
(`Papers.arxiv_2104_06877.refute_proposition_prop_witness`,
`Papers.arxiv_2104_06877.refute_proposition_prop_annulus3`), six statement-discrepancy
counterexamples, and one quantitative domain-volume observation
(`cutoff_l2_norm_domain_factor_annulus3`) are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero imported megatheorems or conjecture axioms. Strictly
dependent downstream claims relying on the refuted `Proposition \ref{prop}` (`Lemma \ref{le2}`,
`Lemma \ref{le3}`, `Theorem \ref{thm}`, `Lemma \ref{le41}`, `Lemma \ref{le42}`) are omitted
rather than wrapped conditionally; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Boundary homogenization of a class of obstacle problems*
- **Author(s)**: Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen Wang
- **Copyright**: Copyright © 2021 Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06877 (`arXiv:2104.06877v1`, 2021-04-14); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Content

### Entrypoint and Leaf Modules

* `Papers/arxiv_2104_06877.lean`: Top-level barrel module re-exporting all seven leaves below.
* `Papers/arxiv_2104_06877/EnergyAndObstacle.lean`:
  - Smooth $W^{1,2}(D)$ restriction (`sobolevOfContDiff`), perforated radii and sets
    (`perforatedRadius`, `interiorPerforationSet`, `boundaryPerforationSet`), density
    $\mu_\epsilon$ (`perforationDensity`, `perforationDensity_def`), and ball-packing cardinality
    bound (`card_separatedCenters_le`).
  - Riemannian metric tensor $g = (\det(\gamma^T \gamma))^{1/(n-2)}(\gamma^T \gamma)^{-1}$
    (`metricTensorOfEllipticField`, `det_metricTensorOfEllipticField_rpow_smul_inv`).
  - Admissible sets $K_\epsilon, \widetilde{K}$ (`obstacleAdmissibleSet`,
    `homogenizedAdmissibleSet`), functionals $J, J_\mu$ with $c_n = 1$ (`microEnergy`,
    `homogenizedEnergy`), continuity, strict convexity, norm coercivity, and unique existence of
    microscopic and homogenized minimizers (`existsUnique_microMinimizer`,
    `existsUnique_homogenizedMinimizer`).
* `Papers/arxiv_2104_06877/InteriorObstacleAndSplitting.lean`:
  - Boundary-trace positivity lemmas on open sets meeting $\partial D$, symmetric bilinear form
    splitting (`symMatrixBilin`, `symMatrixEnergy_shifted_split`), and unique minimizer existence
    over the interior obstacle set $K^{\mathrm{int}}_\epsilon$ (`interiorObstacleAdmissibleSet`,
    `existsUnique_interiorMicroMinimizer`).
* `Papers/arxiv_2104_06877/Refutation.lean`:
  - Non-vacuity witness `standingHypotheses_nonvacuous_annulus3` on the 3D shell `annulusDomain3`,
    Weyl rigidity (`weaklyHarmonic_eq_const_of_eq_on_nonempty_open`), formal refutations
    `refute_proposition_prop_annulus3` and `refute_proposition_prop_witness`, and proof of jump
    discontinuity of the Section 3 cell formula `` (`erratum_osf1_discontinuous`).
* `Papers/arxiv_2104_06877/HalfBallAndPoincare.lean`:
  - Quantitative half-ball intersection volume estimate on `annulusDomain3`
    (`ball_inter_annulus3_volume_bound`), rectangle/box volume formulas, and 1D/3D open-box
    Poincaré inequalities (`interval_sq_sub_le_mul_integral_deriv_sq`, `box3_poincare_sq`).
* `Papers/arxiv_2104_06877/SphericalCapGrid.lean`:
  - Smooth spherical cap parameterization (`capHeight`, `capChart`), volume-preserving shear
    `capShear`, positive surface density `limitDensity` (`integral_limitDensity_eq` $= \pi/18$),
    and separated grid super-slabs (`gridCenter3`, `superSlab`, `integral_set_sum_superSlab_le`).
* `Papers/arxiv_2104_06877/DensityMeasureLimit.lean`:
  - Strong $(W^{1,2}(D))^*$ and $H^{-1}(D)$ convergence `denseDualSeq m → limitSurfaceDual`
    (`denseDualSeq_sub_limitSurfaceDual_norm_tendsto`, `denseDualSeq_hminus1_tendsto`), smooth
    nonnegative cutoff sequence `denseCutoffW1p m ∈ K^{int}_m ∩ K_m` with `u_m ⇀ 0`
    (`tendsto_toWeakSpace_denseCutoffW1p`), and summary theorem `compatibleDensePerforationLimit`.
* `Papers/arxiv_2104_06877/ErrataCounterexamples.lean`:
  - Formalized statement-discrepancy counterexamples on `annulusDomain3` for
    `erratum_le3_omits_obstacle`, compatible dense witness `erratum_le3_unshifted_negPart`,
    `erratum_cutoff_not_in_w1p0`, `erratum_pr5_requires_nonneg_testFun`, and
    `erratum_boundaryObstacle_not_subset_interiorObstacle`, together with the quantitative
    domain-volume observation `cutoff_l2_norm_domain_factor_annulus3`.

## Canonical Shared Infrastructure

Reuses `Mathlib`, `TauCeti`, and `PaperLib` modules directly (`PaperLib.Analysis.PDE.BoundedSobolev`, `PaperLib.Analysis.PDE.EllipticObstacle`, `PaperLib.Analysis.PDE.HolderDomains`, `PaperLib.Analysis.EllipticBoundarySystems.*`, `PaperLib.Analysis.Variational.DirectMethod`, `PaperLib.Analysis.Sobolev.Stampacchia.*`, `TauCeti.Analysis.InnerProductSpace.Harmonic.{Weyl,Analytic}`, `TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic`, `TauCeti.Analysis.Sobolev.*`).

## Formalization Notes

### Mathematical Discrepancies and Refutation Notes (`arXiv:2104.06877v1`)

This document records the formalized mathematical discrepancies and refutation findings for
Jingzhi Li, Hongyu Liu, Lan Tang, and Jiangwen Wang, *"Boundary homogenization of a class of
obstacle problems"*, `arXiv:2104.06877v1` (`main.tex`, 2021-04-14).
All refutations and counterexamples below are formally proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on the bounded preconnected $C^{1,\alpha}$ spherical
shell $D = B_2(0) \setminus \overline{B_1(0)} \subseteq \mathbb{R}^3$ (`annulusDomain3`) with
$\Gamma = S_2(0)$, $\Sigma = S_1(0)$, and elliptic coefficient field $\gamma \equiv I$.

### 1. Formal Refutation of `Proposition \ref{prop}` (`main.tex:338-355`)

* **Source claim**: `Proposition \ref{prop}` (`main.tex:338-355`)
  asserts that under the standing assumptions (`Prob1`, `(a1)`, `(a2)`, `eq:lo1`, `eq:df1`, and
  $H^{-1}(D)$ convergence $\mu_\epsilon\, dx \to \mu\, dS_x$), there exists a corrector sequence
  $\omega_\epsilon \in H^1(D)$ satisfying simultaneously:
  - `(pr1)`: $\omega_\epsilon = 1$ on $T_\epsilon = \left(\bigcup_k B_{r_{\epsilon,k}}(x_{\epsilon,k})\right) \cap D$ (`main.tex:341`),
  - `(pr2)`: $\nabla \cdot (\gamma^T \gamma \nabla \omega_\epsilon) = 0$ in all of $D$ (`main.tex:342`),
  - `(pr3)`: $\|\omega_\epsilon\|_{L^\infty(D)} \le C$ (`main.tex:343`),
  - `(pr4)`: $\omega_\epsilon \rightharpoonup 0$ in $H^1(D)$ (`main.tex:344`), and
  - `(pr5)`: the asymptotic lower-bound/equality pairing (`main.tex:352-354`).
* **Formal refutation**: Literally false as stated under all standing and local hypotheses of the
  paper. On any connected open domain $D \subseteq \mathbb{R}^3$ with $\gamma \equiv I$, condition
  `(pr2)` expresses that $\omega_\epsilon \in W^{1,2}(D)$ is weakly harmonic throughout all of
  $D$. By Weyl's lemma, real analyticity of harmonic functions, and unique continuation on
  connected open sets, condition `(pr1)` ($\omega_\epsilon = 1$ a.e. on the nonempty open set
  $T_\epsilon \subseteq D$) forces $\omega_\epsilon = 1$ identically in $W^{1,2}(D)$,
  contradicting `(pr4)` ($\omega_\epsilon \rightharpoonup 0$ in $W^{1,2}(D)$).
* **Formalized Lean theorems (`Papers/arxiv_2104_06877/Refutation.lean`)**:
  - `Papers.arxiv_2104_06877.standingHypotheses_nonvacuous_annulus3`: jointly inhabits every
    standing hypothesis in Section 1 (`Prob1` with $\alpha = 3/4 \in (1/2, 1)$, preconnectedness,
    strictly positive outer and inner surface measures on $\Gamma$ and $\Sigma$, `(a1)`, `(a2)`,
    `eq:lo1`, `eq:df1`, $H^{-1}(D)$ and $(W^{1,2}(D))^*$ dual convergence $\mu_\epsilon\, dx \to 0$,
    and nonempty admissible sets $K_\epsilon$ and $K^{\mathrm{int}}_\epsilon$).
  - `Papers.arxiv_2104_06877.weaklyHarmonic_eq_const_of_eq_on_nonempty_open`: Weyl-rigidity on
    `annulusDomain3`.
  - `Papers.arxiv_2104_06877.refute_proposition_prop_annulus3`: refutes `(pr1)`, `(pr2)`, and
    `(pr4)` jointly for arbitrary scales $\epsilon_m > 0$, nonempty index sets $\iota_m$, centers
    $x_{m,k} \in \Sigma$, and coefficients $\tilde{r}_{m,k} > 0$.
  - `Papers.arxiv_2104_06877.refute_proposition_prop_witness`: full existential disproof witness
    under all standing hypotheses.
* **Mathematical context and downstream dependence**: In classical perforated-domain homogenization
  (Cioranescu–Murat, Yang), `Proposition \ref{prop}` admits a standard repaired PDE domain in
  which `(pr2)` is restricted to $\nabla \cdot (\gamma^T \gamma \nabla \omega_\epsilon) = 0$ on
  $D \setminus \overline{T_\epsilon}$ (not across all of $D$), while the distributional divergence
  on $D$ carries a nonzero capacity measure supported on $\partial T_\epsilon \cap D$. However, the
  paper's downstream lemmas and proofs as written rely directly on the literal global PDE and the
  unnormalized cell construction:
  - In the proof of `Lemma \ref{le3}` (`main.tex:452-455`), the authors integrate by parts over the
    entire domain $D$ against $\omega_\theta^\epsilon \widetilde{\phi}^2$ and explicitly invoke
    global harmonicity $\nabla \cdot (\gamma^T \gamma \nabla \omega_\epsilon) = 0$ on $D$ (without
    the boundary/capacity contribution on $\partial T_\epsilon \cap D$ that arises under the
    repaired domain $D \setminus \overline{T_\epsilon}$), alongside the unshifted negative-part
    decomposition (`main.tex:375-382`) and $\omega_\theta^\epsilon \in H_0^1(D)$ (`main.tex:452`).
  - In Sections 3–4, the cell ansatz `` (`main.tex:518-525`) is used directly in
    `Lemma \ref{le41}` (`main.tex:618-701`) and `Lemma \ref{le42}` (`main.tex:703-795`), while
    `Lemma \ref{le2}` (`main.tex:359-366`) and `Theorem \ref{thm}` (`main.tex:312-317, 473-488`)
    invoke `Proposition \ref{prop}` (including `(pr5)` without $\phi \ge 0$ and the replacement of
    $K_\epsilon$ by $K^{\mathrm{int}}_\epsilon$).
* **Downstream results omitted (strictly depend on `Proposition \ref{prop}` / ``)**:
  - `Lemma \ref{le2}` (`main.tex:359-366`),
  - `Lemma \ref{le3}` (`main.tex:369-467`),
  - `Theorem \ref{thm}` (`main.tex:312-317`, proof sketch `main.tex:473-488`),
  - `Lemma \ref{le41}` (`main.tex:618-701`),
  - `Lemma \ref{le42}` (`main.tex:703-795`).

### 2. Discontinuity of the Section 3 Ansatz `` (`main.tex:518-525`)

* **Source claim**: `` (`main.tex:518-525`) defines the local corrector cell by
  $$\omega_{\epsilon,k}(x) = \frac{\Phi_g(x, x_{\epsilon,k}) - \epsilon^{2-n}}{r_{\epsilon,k}^{2-n} - \epsilon^{2-n}} \quad \text{for } r_{\epsilon,k} < d_g(x, x_{\epsilon,k}) < \epsilon,$$
  and $0$ outside $B_\epsilon(x_{\epsilon,k})$, implicitly relying on $\Phi_g(x, x_{\epsilon,k}) -
  \epsilon^{2-n}$ vanishing to leading order on $\partial B_\epsilon(x_{\epsilon,k})$ so that
  $\omega_{\epsilon,k} \in H^1(D)$.
* **Statement discrepancy**: Under the Green's function equation $-\Delta_g \Phi_g = \delta(x - y)$
  (`main.tex:502`), the leading singularity of $\Phi_g$ has normalization constant $C_1(x) \neq 1$
  (for $\gamma \equiv I$ in $n = 3$, the Newtonian fundamental solution is $\Phi(x,y) = (4\pi \|x -
  y\|)^{-1}$, so at $\|x - p_0\| = \epsilon = 1/2$ one has $\Phi(x, p_0) = (2\pi)^{-1} \neq 2 =
  \epsilon^{-1}$). Consequently, `osf1Euclid3` exhibits a jump discontinuity across the interior
  sphere $\partial B_\epsilon(p_0) \cap D$ and agrees a.e. on $D$ with no continuous function
  (hence does not lie in $H^1(D)$ without normalizing by $C_1$ or multiplying by the surface
  value).
* **Formalized Lean theorem**: `Papers.arxiv_2104_06877.erratum_osf1_discontinuous`
  (`Papers/arxiv_2104_06877/Refutation.lean`).

### 3. Additional Statement Discrepancies in Sections 1–2

1. **Test function sign in `(pr5)` (`Proposition \ref{prop}`, `main.tex:352-353`)**:
   The inequality `(pr5)` is stated for every $\phi \in C^\infty(\overline{D})$ with $\phi|_\Gamma =
   0$, omitting the sign hypothesis $\phi \ge 0$. For $v_m = v \equiv 1$ and any smooth $\phi$ with
   $\phi|_\Gamma = 0$ and $\phi|_\Sigma < 0$ (e.g. $\phi(x) = \|x\|^2 - 4$ on `annulusDomain3`),
   the bulk integral vanishes while $-\int_\Sigma v \phi \mu\, dS > 0$.
   * **Formalized Lean theorem**: `Papers.arxiv_2104_06877.erratum_pr5_requires_nonneg_testFun`
     (`Papers/arxiv_2104_06877/ErrataCounterexamples.lean`).

2. **Undefined constant $c_n$ in `Theorem \ref{thm}` (`main.tex:315` vs `main.tex:246, 372, 481`)**:
   In the statement of `Theorem \ref{thm}` (`main.tex:315`), the homogenized energy $J_\mu(v)$ is
   written with an undefined constant $c_n$, whereas the abstract (`main.tex:246`), `Lemma \ref{le3}`
   (`main.tex:372`), and Step (ii) of `Theorem \ref{thm}` (`main.tex:481`) use $c_n = 1$. In
   `Papers/arxiv_2104_06877/EnergyAndObstacle.lean`, `homogenizedEnergy` fixes $c_n = 1$.

3. **Boundary vs. interior obstacle set (`main.tex:288, 477, 484`)**:
   The microscopic variational problem `` (`main.tex:288`) optimizes over the
   boundary obstacle set $K_\epsilon = \{v \in H^1(D) : v|_\Gamma = \psi,\; v|_{S_\epsilon} \ge
   \varphi\}$, whereas Step (i) of `Theorem \ref{thm}` (`main.tex:477`) and the corrector arguments
   replace the constraint on $S_\epsilon$ by $v \ge \varphi$ on $T_\epsilon$
   (`interiorObstacleAdmissibleSet`). In general, $K_\epsilon \not\subseteq K^{\mathrm{int}}_\epsilon$.
   * **Formalized Lean theorem**:
     `Papers.arxiv_2104_06877.erratum_boundaryObstacle_not_subset_interiorObstacle`
     (`Papers/arxiv_2104_06877/ErrataCounterexamples.lean`).

4. **Omitted obstacle hypothesis in `Lemma \ref{le3}` (`main.tex:370-372`)**:
   `Lemma \ref{le3}` states the modified lower semicontinuity inequality for arbitrary sequences
   $u^\epsilon \rightharpoonup \widetilde{u}$ in $H^1(D)$ without assuming $u^\epsilon|_\Gamma = \psi$
   or $u^\epsilon \ge \varphi$ on $T_\epsilon$; for $u^\epsilon \equiv 0$, $\varphi \equiv 1$, and
   $\mu \equiv 1$, $\liminf J(u^\epsilon) = 0 < J_\mu(0)$.
   * **Formalized Lean theorem**: `Papers.arxiv_2104_06877.erratum_le3_omits_obstacle`
     (`Papers/arxiv_2104_06877/ErrataCounterexamples.lean`).

5. **Unshifted negative-part decomposition in `Lemma \ref{le3}` (`main.tex:375-382`)**:
   The proof decomposes $u^\epsilon = u^\epsilon_+ - u^\epsilon_-$ and asserts
   $\liminf \int_D |\gamma \nabla u^\epsilon_-|^2 dx \ge \int_D |\gamma \nabla \widetilde{u}_-|^2 dx
   + \int_\Sigma (\widetilde{u} - \varphi)_-^2 \mu\, dS_x$. Even under all standing assumptions
   (`Prob1` with $\alpha = 3/4$, `(a1)`, `(a2)` with $\psi \equiv 0$, $\varphi \equiv 1$,
   `eq:lo1`, `eq:df1` with $\widetilde{C}_1 = -1$ and $\widetilde{C}_{i+1} = 0$ on the dense
   spherical-cap grid `gridCenter3` at scale $\epsilon_m = 1/(12(m+2))$ and radius
   $r_{m,k} = \epsilon_m^2$, plus strong $(W^{1,2}(D))^*$ and $H^{-1}(D)$ convergence
   `denseMuEps m → limitDensity dS_x` with nontrivial $0 \le \mu \le 2\pi/9 \le 1$ and
   $\int_\Sigma \mu\, dS_x = \pi/18 > 0$), the smooth nonnegative cutoff sequence
   $u_m = \mathrm{denseCutoffW1p}\, m \in K^{\mathrm{int}}_m \cap K_m$ satisfies
   $u_m \rightharpoonup \widetilde{u} = 0$ in $W^{1,2}(D)$ and $(u_m)_- = \widetilde{u}_- = 0$,
   so $\liminf \int_D |\gamma \nabla (u_m)_-|^2 dx = 0 < \pi/18 =
   \int_D |\gamma \nabla \widetilde{u}_-|^2 dx + \int_\Sigma (\widetilde{u} - \varphi)_-^2 \mu\, dS_x$.
   (The intended decomposition shifts by a smooth extension of $\varphi$, i.e. $u^\epsilon - \varphi$.)
   * **Formalized Lean theorem**: `Papers.arxiv_2104_06877.erratum_le3_unshifted_negPart`
     (`Papers/arxiv_2104_06877/ErrataCounterexamples.lean`, building on `compatibleDensePerforationLimit`
     in `Papers/arxiv_2104_06877/DensityMeasureLimit.lean`).

6. **Dirichlet trace of truncated corrector $\omega_\theta^\epsilon = (\theta - \omega_\epsilon)_+$ (`main.tex:452`)**:
   For $\theta > 0$, `main.tex:452` asserts $\omega_\theta^\epsilon \in H_0^1(D)$ and
   $\omega_\theta^\epsilon \rightharpoonup \theta$ in $H_0^1(D)$, whereas neither $\theta > 0$ nor
   $(\theta - \omega_\epsilon)_+$ vanishes on $\Gamma$ when $\omega_\epsilon \in H^1(D, \Gamma)$.
   * **Formalized Lean theorem**: `Papers.arxiv_2104_06877.erratum_cutoff_not_in_w1p0`
     (`Papers/arxiv_2104_06877/ErrataCounterexamples.lean`).

### 4. Minor Expositional Remark (Section 2)

* **Limit $L^2(D)$ norm normalization (`main.tex:461`)**:
  In the proof of `Lemma \ref{le3}`, `main.tex:461` writes $\lim_{\epsilon \to 0} (\int_D
  |\omega_\theta^\epsilon|^2\, dx)^{1/2} = \theta$ for constant $\theta > 0$, omitting the
  domain-volume factor $|D|^{1/2}$ (since $\omega_\theta^\epsilon \to \theta$ in $L^2(D)$ gives
  $\|\theta\|_{L^2(D)} = \theta |D|^{1/2}$; on `annulusDomain3`, $|D| = 28\pi/3 > 1$, so
  $\|\theta\|_{L^2(D)} > \theta$, as recorded quantitatively by
  `Papers.arxiv_2104_06877.cutoff_l2_norm_domain_factor_annulus3` in
  `Papers/arxiv_2104_06877/ErrataCounterexamples.lean`). Because `main.tex:459-463` immediately
  absorbs all domain-dependent factors into the generic positive constant $C$ (`main.tex:323`),
  this omission is a minor expositional slip rather than a substantive mathematical flaw in that
  step.
