# Formalization of *Riemannian Perspective on Matrix Factorization*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization target: Kwangjun Ahn and Felipe Suarez, *Riemannian Perspective on Matrix
Factorization*, `arXiv:2102.00937v1` (`2021-02-01`). All references below are to compiled
source text in `main.tex` prior to `\end{document}` (numbering
follows the shared theorem/corollary counter and shared proposition/lemma counter in
`00notation.tex`).

### 1. Section 2.2, Proof of Lemma 2 (`eq. (2.7)` and auxiliary `Claim`, lines 228–232, 254–257)

- **Note**: In the proof of Lemma 2 (`lem:geodesic_convexity`), equation `(2.7)`
  (lines 228–232) characterizes $\cos\theta_r([X], [U])$ by minimizing
  $|\langle x, u \rangle|$ jointly over unit vectors $x \in \mathrm{col}([X])$ and
  $u \in \mathrm{col}([U])$, rather than the max-min characterization
  $\min_{\|x\|_2 = 1,\, x \in \mathrm{col}([X])} \max_{\|u\|_2 = 1,\, u \in \mathrm{col}([U])}
  |\langle x, u \rangle| = \min_{\|x\|_2 = 1,\, x \in \mathrm{col}([X])} \|U^\top x\|_2$
  (for $r \ge 2$, any two $r$-dimensional subspaces contain orthogonal unit vectors, making the
  joint minimum $0$). Subsequently, the auxiliary `Claim` (lines 254–257) asserts that
  $\langle u, x \rangle \cdot \langle u, y \rangle > 0$ for unit $u \in \mathrm{col}([U])$,
  $x \in \mathrm{col}([X])$, and $y \in \mathrm{col}([Y])$ when
  $[X], [Y] \in \mathcal{N}_{[U]}(\phi)$. Both intermediate statements fail for $r \ge 2$ even on
  $\mathcal{N}_{[U]}(\pi / 6) \subset \mathcal{N}_{[U]}(\pi / 4)$, although Lemma 2 itself holds.
- **Lean witnesses**: `exists_not_abs_inner_ge_cos_of_mem_geodesicBall` and
  `exists_not_claim_pos_of_mem_geodesicBall` in `Papers/arxiv-2102.00937/GeodesicBalls.lean`
  (on $\mathrm{Gr}(4, 2)$ at $\phi = \pi / 6$).
- **Amended formalization**: Lemma 2 (`geodesicBall_isGeodesicallyConvex` in
  `Papers/arxiv-2102.00937/GeodesicConvexity.lean`) is proved unconditionally for all $m, r$ and
  $\phi \in [0, \pi / 4)$ via the subspace contraction characterization
  `mem_geodesicBall_iff_forall_colSubspace`, the affine-chart spectral-norm identity
  `spectralNorm_affineChart_eq_tan`, and the affine-chart geodesic ODE maximum obstruction
  `affineChart_ode_and_contradiction`.

### 2. Section 4.1, Theorem 1 norm upper bound and Corollary 2 backward implication (lines 420, 440–444)

- **Note**: Theorem 1 (`thm:gradient`) proves the identity
  $\mathrm{grad}\, f_{\mathrm{full}}(X_{\mathrm{p}}) =
  -\Delta_{\mathrm{p}} \sin(\Theta)\,\Xi\,\cos(\Theta)$ and states the Frobenius norm bounds
  $\frac{\sigma_{\min}^4}{4}\|\sin(2\Theta)\|_F^2 \le \|\mathrm{grad}\, f_{\mathrm{full}}([X])\|_F^2
  \le \frac{\sigma_{\max}^4}{4}\|\sin(2\Theta)\|_F^2$, from which Corollary 2
  (`cor:criticalpoints`) states that $[X]$ is a critical point if and only if
  $\theta_i \in \{0, \pi / 2\}$ for all $i \in [r]$. Because $\Xi = Q^\top \Sigma^2 Q$ need not
  commute with $\sin(\Theta)$ and $\cos(\Theta)$ when $r \ge 2$ and $\sigma_{\min} < \sigma_{\max}$,
  the squared Frobenius norm expands as
  $\|\mathrm{grad}\, f_{\mathrm{full}}(X_{\mathrm{p}})\|_F^2 =
  \sum_{i,j} \cos^2(\theta_i)\sin^2(\theta_j)\Xi_{i,j}^2$.
  When $\theta_i = 0$, $\theta_j = \pi / 2$, and $\Xi_{i,j} \ne 0$, the off-diagonal term is
  strictly positive while $\sin(2\Theta) = 0$, falsifying both the upper bound of Theorem 1 and
  the backward ($\Leftarrow$) implication of Corollary 2.
- **Lean witness**: `exists_norm_sq_grassmannGrad_fFull_gt_upper` in
  `Papers/arxiv-2102.00937/RiemannianLandscape.lean` constructs a rank-2 ground truth on
  $\mathrm{Gr}(4, 2)$ with descending singular values $\sigma = (2, 1)$ and a point
  $X \in \mathrm{St}(4, 2)$ whose principal angles to $[U]$ lie in $\{0, \pi / 2\}$
  ($\sin(2\Theta) = 0$) yet $\|\mathrm{grad}\, f_{\mathrm{full}}(X)\|_F^2 > 0$.
- **Amended statements**: `norm_sq_grassmannGrad_fFull_eq`,
  `norm_sq_grassmannGrad_fFull_ge_lower` (unconditional lower bound),
  `norm_sq_grassmannGrad_fFull_eq_of_const_sigma` (exact equality when singular values coincide),
  `grassmannGrad_fFull_eq_zero_imp` (the $\Rightarrow$ direction for every rank-$r$ ground truth),
  and `grassmannGrad_fFull_eq_zero_iff_sin_xi_cos`
  ($\mathrm{grad}\, f_{\mathrm{full}}(X_{\mathrm{p}}) = 0 \iff \sin(\Theta)\,\Xi\,\cos(\Theta) = 0$)
  in `Papers/arxiv-2102.00937/RiemannianLandscape.lean`.

### 3. Section 4.2, Corollary 4 part 1 (line 512)

- **Note**: Part 1 of Corollary 4 (`cor:landscape`) asserts that if $\theta_i \in [0, \pi / 4]$
  for all $i \in [r]$, then $\mathrm{hess}\, f_{\mathrm{full}}([X])[\Delta, \Delta] \ge 0$ for all
  $\Delta \in T_{[X]}\mathrm{Gr}(m, r)$. The proof (lines 519–523) decomposes $\Delta$ as
  $\bar{\Delta}\sin(\Phi)$ without the right orthogonal factor $V_\Delta \in \mathrm{O}(r)$,
  treating $\Delta^\top \Delta$ as diagonal. For $r \ge 2$ with $\sigma_{\min} < \sigma_{\max}$, a
  rank-1 tangent vector can pair $\sin^2(\theta_j)$ with $\sigma_{\max}^2$ and $\cos^2(\theta_i)$
  with $\sigma_{\min}^2$, yielding negative Hessian curvature inside $\mathcal{N}_{[U]}(\pi / 4)$
  whenever $\tan\phi > \sigma_{\min} / \sigma_{\max}$.
- **Lean witness**: `exists_neg_grassmannHess_fFull_inside_pi_div_four` in
  `Papers/arxiv-2102.00937/StrongConvexitySaddles.lean` constructs a rank-2 ground truth on
  $\mathrm{Gr}(4, 2)$ with descending singular values $\Sigma = \mathrm{diag}(10, 1)$, a point
  $[X] \in \mathcal{N}_{[U]}(\pi / 6) \subset \mathcal{N}_{[U]}(\pi / 4)$, and a tangent direction
  $\Delta \in T_X \mathrm{Gr}(4, 2)$ satisfying
  $\mathrm{hess}\, f_{\mathrm{full}}(X)[\Delta, \Delta] = -97 / 4 < 0$.
- **Amended statements**: `grassmannHess_fFull_ge_of_kappa_le` (lower bound
  $(\sigma_{\min}^2 \cos^2\phi - \sigma_{\max}^2 \sin^2\phi)\|\Delta\|_F^2$ on
  $\mathcal{N}_{[U]}(\phi)$) and `grassmannHess_fFull_nonneg_of_const_sigma` (non-negativity on
  $\mathcal{N}_{[U]}(\pi / 4)$ when singular values coincide, in particular for $r = 1$) in
  `Papers/arxiv-2102.00937/StrongConvexitySaddles.lean`.

### 4. Section 4.2, Corollary 5 (lines 555–568)

- **Note**: Corollary 5 (`cor:strongconvex`, lines 560–568) states that for
  $\phi \in [0, \pi / 4)$, $f_{\mathrm{full}}$ is $\mu$-strongly geodesically convex on
  $\mathcal{N}_{[U]}(\phi)$ with $\mu := \sigma_{\min}(\cos^2\phi - \sin^2\phi)$, displaying
  $f([Y]) \ge f([X]) + \langle \mathrm{grad}\, f(X), (I_m - X X^\top) Y \rangle +
  \frac{\mu}{2}\mathsf{d}_{\mathsf{arc}}([X], [Y])^2$ (line 563, with alternative linear term
  $\langle \mathrm{grad}\, f(X_{\mathrm{p}}), \Delta_{\mathrm{p}}\sin(\Theta) \rangle$), and
  geodesically convex on $\mathcal{N}_{[U]}(\pi / 4)$. Three issues arise:
  1. The factor $\sigma_{\min}$ in $\mu := \sigma_{\min}(\cos^2\phi - \sin^2\phi)$ (line 565) omits
     the square present in $\Xi_{i,i} \in [\sigma_{\min}^2, \sigma_{\max}^2]$.
  2. The matrix $(I_m - X X^\top) Y$ depends on the Stiefel representative $Y \in [Y]$ (changing
     sign under $Y \mapsto -Y$), and $\Delta_{\mathrm{p}}\sin(\Theta)$ differs from the intrinsic
     initial geodesic velocity $G_{\mathrm{p}}'(0) = \Delta_{\mathrm{p}}\Theta$.
  3. For $r \ge 2$ with $\sigma_{\min} < \sigma_{\max}$, negative Hessian curvature inside
     $\mathcal{N}_{[U]}(\pi / 4)$ violates even ordinary $0$-geodesic convexity beyond
     $\arctan(\sigma_{\min} / \sigma_{\max})$.
- **Lean witnesses**: `exists_not_strongconvex_missing_square_and_rep` in
  `Papers/arxiv-2102.00937/SaddlesAndPartial.lean` ($m = n = 2$, $r = 1$, $\sigma = 1 / 10$,
  $\phi = \pi / 8$) and `exists_not_geodesic_convex_inside_pi_div_four` in
  `Papers/arxiv-2102.00937/StrongConvexitySaddles.lean` ($\mathrm{Gr}(4, 2)$,
  $\Sigma = \mathrm{diag}(10, 1)$, showing $f_{\mathrm{full}}$ at the shortest-geodesic midpoint
  strictly exceeds the midpoint average of the endpoint values inside
  $\mathcal{N}_{[U]}(\pi / 4)$).
- **Amended statements**: `fFull_stronglyGeodesicallyConvex_of_kappa` (with
  $\mu = \sigma_{\min}^2 \cos^2\phi - \sigma_{\max}^2 \sin^2\phi > 0$ under
  $\sigma_{\max}\sin\phi < \sigma_{\min}\cos\phi$, initial geodesic velocity
  $G_{\mathrm{p}}'(0) = \Delta_{\mathrm{p}}\Theta$, and squared arc distance
  $\mathrm{dist}_{\mathrm{a}}(p, q)^2$) and `fFull_geodesicallyConvex_pi_div_four_of_iso` (for
  equal singular values at $\phi = \pi / 4$) in
  `Papers/arxiv-2102.00937/StrongConvexitySaddles.lean`.

### 5. Section 4.2, Corollary 6 (lines 579–588)

- **Note**: Corollary 6 (`cor:escaping`) states that at any critical point $[X]$ of
  $f_{\mathrm{full}}$, $D = U_{\mathrm{p}} \sin(\Theta)$ satisfies
  $\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[D, D] = -\mathrm{Tr}(\sin^2(\Theta)\,\Xi) < 0$.
  When $[X] = [U]$ (the global minimizer, which is a critical point with $\theta_i = 0$ for all
  $i$), $D = 0$ and $\mathrm{hess}\, f_{\mathrm{full}}(X_{\mathrm{p}})[D, D] = 0$, so strict
  negativity requires $[X] \ne [U]$ (at least one $\theta_{i_0} = \pi / 2$).
- **Lean witness**: `exists_eq_zero_grassmannHess_fFull_at_global_min` in
  `Papers/arxiv-2102.00937/SaddlesAndPartial.lean`.
- **Formalized statement**: `escapingDirection_criticalPoint` in
  `Papers/arxiv-2102.00937/SaddlesAndPartial.lean`.

## Source & Attribution

- **Title**: *Riemannian Perspective on Matrix Factorization*
- **Author(s)**: Kwangjun Ahn, Felipe Suarez
- **Copyright**: Copyright © 2021 Kwangjun Ahn, Felipe Suarez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00937 (`arXiv:2102.00937v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, propositions, lemmas, theorems,
corollaries, remarks, and counterexamples/examples of `arXiv:2102.00937v1` (`2021-02-01`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized in full**: Sections 1.2–2 (`Gr(m, r)` quotient and projector model, bridge
  `equivGrassmannian` to `Grassmannian ℝ r (EuclideanSpace ℝ (Fin m))`, intrinsic `grassmannGrad`
  and `grassmannHess` along `geodesicLift`, principal angles, Proposition 1,
  `GeodesicAlignment`, `arcDist`/`chordalDist`/`projDist`, Lemma 2 geodesic convexity of
  $\mathcal{N}_{[U]}(\phi)$ for $\phi \in [0, \pi / 4)$, Remark 2 $\pi / 4$ limiting geodesic
  and $3\pi / 8$ counterexample), Section 3 (full-observation objective `gFull` and `fFull`,
  `GroundTruthSVD`, `PrincipalAlignment`, weighted projection distance identity), Section 4
  (Riemannian gradient and Hessian identities, Theorem 1, Corollary 2, Theorem 3, Corollary 4,
  Corollary 5, and Corollary 6, including amended statements and Lean counterexamples where
  stated hypotheses require refinement), and Sections 5.1–5.2 (partial-observation objective
  `gPartial`/`fPartial` and Example 1 discontinuity).
- **Outside scope**: Empirical plots and numerical simulation figures in Section 5.1.
- **Discrepancies documented**: Five discrepancies in compiled `main.tex` (`arXiv:2102.00937v1`)
  are recorded with Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Source Section | Module | Main Declarations |
|---|---|---|
| Section 1.2, 2.1 | [Grassmannian.lean](Papers/arxiv_2102_00937/Grassmannian.lean) | `maskMatrix`, `maskedInner`, `maskedNorm`, `sigmaMin`, `sigmaMax`, `StiefelElem`, `GrassmannQuot`, `projMat`, `equivGrassmannian`, `tangentSubspace`, `geodesicLift`, `grassmannGrad`, `grassmannHess` |
| Section 2.2 | [DistancesGeodesics.lean](Papers/arxiv_2102_00937/DistancesGeodesics.lean) | `principalAngle`, `exists_principalAlignment_repr` (Proposition 1), `arcDist`, `chordalDist`, `projDist`, `GeodesicAlignment`, `shortestGeodesic` |
| Section 2.2 | [GeodesicBalls.lean](Papers/arxiv_2102_00937/GeodesicBalls.lean) | `geodesicBall`, `mem_geodesicBall_iff_forall_colSubspace`, `continuousOn_shortestGeodesic`, `spectralNorm_affineChart_eq_tan`, Lemma 2 proof-claim counterexamples |
| Section 2.2 | [AffineChartODE.lean](Papers/arxiv_2102_00937/AffineChartODE.lean) | `affineChart_ode_and_contradiction` |
| Section 2.2 | [GeodesicConvexity.lean](Papers/arxiv_2102_00937/GeodesicConvexity.lean) | `geodesicBall_isGeodesicallyConvex` (Lemma 2), `exists_shortestGeodesic_subset_geodesicBall_pi_div_four` and `exists_not_geodesicallyConvex_three_pi_div_eight` (Remark 2) |
| Section 3, 5.1–5.2 | [Formulation.lean](Papers/arxiv_2102_00937/Formulation.lean) | `gFull`, `fFull`, `GroundTruthSVD`, `PrincipalAlignment`, `fFull_eq_half_trace_sin_sq_mul_xi`, `gPartial`, `fPartial`, `example_partial_discontinuity` (Example 1) |
| Section 4.1–4.2 | [RiemannianLandscape.lean](Papers/arxiv_2102_00937/RiemannianLandscape.lean) | `grassmannGrad_fFull`, `inner_grassmannGrad_fFull_eq_masked`, `grassmannHess_fFull`, `grassmannHess_fFull_eq_masked`, `grassmannGrad_fFull_principalAlignment`, `norm_sq_grassmannGrad_fFull_ge_lower`, `norm_sq_grassmannGrad_fFull_eq_of_const_sigma`, `exists_norm_sq_grassmannGrad_fFull_gt_upper`, `grassmannGrad_fFull_eq_zero_imp`, `grassmannGrad_fFull_eq_zero_iff_sin_xi_cos`, `grassmannHess_fFull_principalAlignment` |
| Section 4.2 | [StrongConvexitySaddles.lean](Papers/arxiv_2102_00937/StrongConvexitySaddles.lean) | `grassmannHess_fFull_ge_of_kappa_le`, `grassmannHess_fFull_nonneg_of_const_sigma`, `exists_neg_grassmannHess_fFull_inside_pi_div_four`, `exists_neg_grassmannHess_fFull_of_gt_pi_div_four`, `fFull_stronglyGeodesicallyConvex_of_kappa`, `fFull_geodesicallyConvex_pi_div_four_of_iso`, `exists_not_geodesic_convex_inside_pi_div_four` |
| Section 4.2 | [SaddlesAndPartial.lean](Papers/arxiv_2102_00937/SaddlesAndPartial.lean) | `escapingDirection_criticalPoint`, `exists_eq_zero_grassmannHess_fFull_at_global_min`, `exists_not_strongconvex_missing_square_and_rep` |
| Umbrella | [../arxiv-2102.00937.lean](Papers/arxiv_2102_00937/) | Re-exports all modules of the formalization |
