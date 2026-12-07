# On Properties of a Regular Simplex Inscribed into a Ball

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikhail Nevskii, *On Properties of a Regular Simplex Inscribed into a Ball* (`arXiv:2105.07700v1`, staged source dated May 17, 2021; published in *Modeling and Analysis of Information Systems* 28:2 (2021), 186–197).

## Formalization Notes

### 1. Odd-Dimension Closed Form for the Volume Ratio $K_{2m+1}$ (Section 3)

- **Source location**: `main.tex` (`arXiv:2105.07700v1`, dated May 17, 2021), Section 3, display formula on line 514 following $\operatorname{vol}(E) = K_n \operatorname{vol}(S)$.
- **Note**: Substituting $n = 2m + 1$ into the paper's exact preceding formulas
  $$\varkappa_{2m+1} = \frac{2(m!)(4\pi)^m}{(2m+1)!}, \qquad \sigma_n = \frac{\sqrt{n+1}}{n!}\left(\frac{n+1}{n}\right)^{n/2},$$
  yields
  $$K_{2m+1} = \frac{\varkappa_{2m+1}}{\sigma_{2m+1}} = \frac{2(m!)(4\pi)^m}{\sqrt{2m+2}\left(\frac{2m+2}{2m+1}\right)^{m + \frac{1}{2}}} = \frac{2^m}{\sqrt{m+1}}\left(2 - \frac{1}{m+1}\right)^{m + \frac{1}{2}} \pi^m m!.$$
  In the display equation on line 514 of `main.tex`, the factor $\frac{1}{\sqrt{2(m+1)}}$ coming from $\sqrt{n+1} = \sqrt{2m+2}$ in $\sigma_{2m+1}$ was inadvertently omitted, printing
  $$K_{2m+1} = 2^{m + \frac{1}{2}}\left(2 - \frac{1}{m+1}\right)^{m + \frac{1}{2}} \pi^m m!.$$
- **Counterexample**: For $m = 0$ ($n = 1$), $B_1 = [-1, 1]$ has length $\varkappa_1 = 2$ and an inscribed regular $1$-simplex $S = [-1, 1]$ has length $\sigma_1 = 2$, so $K_1 = \varkappa_1 / \sigma_1 = 1$, whereas the printed expression evaluates to $2^{1/2}(2 - 1)^{1/2}\pi^0 0! = \sqrt{2} \neq 1$. This is proved in `Papers.arxiv_2105_07700.volRatioK_two_mul_add_one_source_counterexample` in [`VolumeConstants.lean`](Papers/arxiv_2105_07700/VolumeConstants.lean).
- **Formalized statement**: For every $m \in \mathbb{N}$,
  $$K_{2m+1} = \frac{2^m}{\sqrt{m+1}}\left(2 - \frac{1}{m+1}\right)^{m + \frac{1}{2}} \pi^m m!,$$
  proved in `Papers.arxiv_2105_07700.volRatioK_two_mul_add_one` in [`VolumeConstants.lean`](Papers/arxiv_2105_07700/VolumeConstants.lean) and used in [`LegendreEstimate.lean`](Papers/arxiv_2105_07700/LegendreEstimate.lean).

## Source & Attribution

- **Title**: *On Properties of a Regular Simplex Inscribed into a Ball*
- **Author(s)**: Mikhail Nevskii
- **Copyright**: Copyright © 2021 Mikhail Nevskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07700v1 (`arXiv:2105.07700v1`); DOI: https://doi.org/10.18255/1818-1015-2021-2-186-197; Modeling and Analysis of Information Systems, 28:2 (2021), pp. 186-197 (In Russian)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, theorems (Theorems 1–5), and corollaries (Corollaries 1–3) of Sections 1–4 of `main.tex` are formalized inside `namespace Papers.arxiv_2105_07700` across the modules under [`Papers/arxiv_2105_07700/`](Papers/arxiv_2105_07700/).
- Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- One minor typographical factor in the Section 3 display formula for the odd-dimensional volume ratio $K_{2m+1}$ is documented with a counterexample and amended identity in `## Formalization Notes`.

## Conditional Hypotheses

- Open conjectures `(H1)` and `(H2)` posed in Section 4 are formalized as explicit `Prop` definitions (`ConjectureH1`, `ConjectureH2`) in [`ExtremalRegular.lean`](Papers/arxiv_2105_07700/ExtremalRegular.lean) and passed as explicit hypotheses where assumed by the paper (`theorem_5_minimal_norm_of_conjectureH1` and `minimalProjectorNorm_closedBall_of_conjectureH1`).

## Section-to-Module Mapping

| Source Section | Main Results | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Section 1 | Euclidean balls $B_n$, regular simplices inscribed in spheres, canonical regular simplex constructions, vertex matrix $\mathbf{S}$, basic Lagrange polynomials $\lambda_j$, linear interpolation projectors $P : C(\Omega) \to \Pi_1(\mathbb{R}^n)$, $\psi(t)$, $a(n)$, $k(n)$ | [`Basic.lean`](Papers/arxiv_2105_07700/Basic.lean) | `unitBall`, `IsRegularInscribedSimplex`, `nevskiiRegSimplex`, `unitBallRegSimplex`, `vertexMatrix`, `lagrangePoly`, `interpProjector`, `psi`, `aIndex`, `kIndex` |
| Section 1 & Section 3 (Lemma 1, Theorem 3) | Lebesgue function $\lambda(x) = \sum \lvert \lambda_j(x) \rvert$, $\|P\|_\Omega = \max_{x \in \Omega} \lambda(x)$, $\|P\|_{B_n}$ for regular inscribed simplices, Lemma 1 (affine equivalence of simplices), Theorem 3 (affine invariance of $\|P\|_\Omega$), exact regular-simplex norm | [`ProjectorNorm.lean`](Papers/arxiv_2105_07700/ProjectorNorm.lean) | `lebesgueFun`, `opNorm_interpProjector_eq_sSup`, `opNorm_interpProjector_ball`, `existsUnique_affineEquiv_simplex`, `opNorm_interpProjector_map_affineEquiv`, `opNorm_interpProjector_regularSimplex` |
| Section 2 (Theorems 1–2) | Theorem 1 (boundary ray-intersection points maximizing $\lambda(x)$ on $B_n$ for a regular inscribed simplex) and Theorem 2 (maximal-length segment $[g, h]$ in $S$ parallel to $h - g$, with facet-endpoint equality characterization) | [`MaxPoints.lean`](Papers/arxiv_2105_07700/MaxPoints.lean) | `faceCentroid`, `complFaceCentroid`, `raySpherePoint`, `theorem_1_max_points_of_lambda`, `theorem_2_max_length_segment` |
| Section 3 | Minimal-volume circumscribed ellipsoid $E$ of a nondegenerate $n$-simplex $S$, uniqueness, barycentric center, regularity characterization ($E = B_n \iff S$ regular), and minimum-volume optimality | [`MinimalEllipsoid.lean`](Papers/arxiv_2105_07700/MinimalEllipsoid.lean) | `IsEllipsoid`, `minimalEllipsoidAff`, `minimalEllipsoid`, `minimalEllipsoid_center_eq_centroid`, `minimalEllipsoid_eq_closedBall_of_isRegularInscribedSimplex`, `minimalEllipsoid_volume_le_and_unique` |
| Section 3 (Corollary 1) | Ball volume $\varkappa_n$, regular simplex volume $\sigma_n$, universal volume ratio $K_n = \varkappa_n / \sigma_n = \operatorname{vol}(E)/\operatorname{vol}(S)$, even/odd closed forms, Corollary 1 ($\|P\|_E = \|P'\|_{B_n}$), and boundary maximum points on $E$ | [`VolumeConstants.lean`](Papers/arxiv_2105_07700/VolumeConstants.lean) | `kappa`, `sigma`, `volRatioK`, `volRatioK_two_mul`, `volRatioK_two_mul_add_one`, `volume_minimalEllipsoid_eq_volRatioK_mul`, `corollary_1_norm_minimalEllipsoid`, `remark_max_points_minimalEllipsoid` |
| Section 3 | Standardized Legendre polynomial $\chi_n(t) = \frac{1}{2^n n!}[(t^2-1)^n]^{(n)}$, monotonicity on $[1, \infty)$, and inverse $\chi_n^{-1}$ | [`LegendrePolytope.lean`](Papers/arxiv_2105_07700/LegendrePolytope.lean) | `stdLegendrePoly`, `stdLegendre`, `stdLegendrePoly_eq_legendre`, `stdLegendre_strictMonoOn`, `legendreInv`, `stdLegendre_legendreInv` |
| Section 3 | Central binomial estimate $\chi_n(t) \le \frac{1}{2^n}\binom{2n}{n} t^n$ and asymptotic ratio bound $\frac{1}{2^n}\binom{2n}{n}(C\sqrt{n})^n < K_n$ for $C = \frac{\sqrt[3]{\pi}}{\sqrt{12e}\sqrt[6]{3}}$ | [`LegendreEstimate.lean`](Papers/arxiv_2105_07700/LegendreEstimate.lean) | `stdLegendre_le_centralBinom_mul_pow`, `nevskiiConst`, `centralBinom_mul_nevskiiConst_lt_volRatioK` |
| Section 3 | Barycentric $L^1$-ball volume formula $\operatorname{vol}(\{x \in \mathbb{R}^n : \sum \lvert \lambda_j(x) \rvert \le t\}) = \chi_n(t)\operatorname{vol}(S)$ for any nondegenerate $n$-simplex $S$ and $t \ge 1$ | [`BarycentricBallVolume.lean`](Papers/arxiv_2105_07700/BarycentricBallVolume.lean) | `barycentricL1Ball`, `stdBaryCoord`, `volume_barycentricL1Ball_eq_stdLegendre_mul` |
| Section 3, Eq. (11) | Lower bound $\|P\|_{B_n} \ge \chi_n^{-1}(K_n) > C\sqrt{n}$ | [`LegendreLowerBound.lean`](Papers/arxiv_2105_07700/LegendreLowerBound.lean) | `opNorm_interpProjector_ball_ge_legendreInv` |
| Section 3, Corollary 2 | Universal lower bound $\|P\|_E \ge \chi_n^{-1}(K_n) > C\sqrt{n}$ for any ellipsoid $E$ | [`LegendreLowerBound.lean`](Papers/arxiv_2105_07700/LegendreLowerBound.lean) | `nevskiiConst_pos`, `corollary_2_ellipsoid_lower_bound` |
| Section 4 (Theorems 4–5, Corollary 3) | Conjectures `(H1)` and `(H2)`, Theorem 4 (`(H1)` for $m = 1$), minimal projector norm $\theta_n(B_n)$, Theorem 5 ($\theta_n(B_n) = \|P'\|_{B_n}$ under `(H1)` at $m = k(n)$), Corollary 3 ($\theta_n(B_n) = \|P'\|_{B_n}$ for $1 \le n \le 4$), and arbitrary-ball invariance | [`ExtremalRegular.lean`](Papers/arxiv_2105_07700/ExtremalRegular.lean) | `ConjectureH1`, `ConjectureH2`, `theorem_4_conjectureH1_one`, `minimalProjectorNorm`, `theorem_5_minimal_norm_of_conjectureH1`, `corollary_3_minimal_norm_le_four`, `minimalProjectorNorm_closedBall_le_four` |
