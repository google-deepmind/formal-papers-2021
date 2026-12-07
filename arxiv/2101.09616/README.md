# Mathematics of Stable Tensegrity Structures (`arXiv:2101.09616v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical mechanics, geometry, convexity, form-finding, and three-rod stability analysis in *Mathematics of Stable Tensegrity Structures* (`arXiv:2101.09616v4`).

## Formalization Notes

The notes below record compiled-source formula and sign discrepancies noted during the Lean 4 formalization of Ajay B. Harish, Shubham Deshpande, and Stephanie R. Andress (with metadata author record also listing Vijay Nandurdikar), *Mathematics of Stable Tensegrity Structures*, `arXiv:2101.09616v4` (https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337). Each item below cites the compiled TeX source location in `arXiv:2101.09616v4`, explains the mathematical discrepancy on the paper's intended Euclidean domain, and references both a compiling Lean counterexample satisfying the paper's standing assumptions and the repaired Lean theorem.

---

### 1. Pairwise-Distance Formula vs. Biggest-Triangle Area Selection (§2.2)

- **Source location**: `Section2/section2.tex`, lines 110–113 (Eq. (14) on line 112), `arXiv:2101.09616v4`.
- **Source statement**: To choose three non-collinear joints forming the biggest triangle for the $9 \times 12$ coordinate-dropping matrix $[A \mid B \mid C]$, Eq. (14) selects $0 \le i < j < k < N$ such that $\|(p_j - p_i)\|$ is greatest.
- **Mathematical note**: Because $\|p_j - p_i\|$ depends only on $(i, j)$ and not on $p_k$, maximizing $\|p_j - p_i\|$ over ordered triples $0 \le i < j < k < N$ can uniquely select a collinear triple $\{p_i, p_j, p_k\}$ even when the full $N$-point configuration in $\mathbb{R}^3$ is non-collinear, causing every $9 \times 9$ minor of $[A \mid B \mid C]$ to have determinant $0$.
- **Lean counterexample**: `Papers.arxiv_2101_09616.pairDistCounterexampleConfig` and `Papers.arxiv_2101_09616.unique_max_pairDist_collinear_triple` (together with `exists_triangleNineMatrix_det_ne_zero_iff_not_collinear`) in `Papers/arxiv_2101_09616/ConstraintSelection.lean` construct a non-collinear four-point configuration in $\mathbb{R}^3$ on which $(1, 2, 3)$ strictly maximizes $\|P_j - P_i\|$ over all $0 \le i < j < k < 4$ while $\{P_1, P_2, P_3\}$ is collinear.
- **Amended Lean statement**: Maximizing the squared triangle area (`Papers.arxiv_2101_09616.triangleSqArea`) over $0 \le i < j < k < N$ always selects a non-collinear triple whenever the configuration is non-collinear (`exists_max_triangleSqArea_noncollinear`), guaranteeing an invertible $9 \times 9$ minor and a rank-$3N$ global Jacobian (`exists_triangleNineMatrix_det_ne_zero_iff_not_collinear`, `rank_shapeJacobianMatrix_triangleConstraintVec_eq_iff`).

---

### 2. Entry $(3, 2)$ Sign in the $9 \times 3$ Rotation Restriction Block $[B]$ (§2.2)

- **Source location**: `Section2/section2.tex`, lines 133–143 (matrix $[B]$ in Eq. (16)), `arXiv:2101.09616v4`.
- **Source statement**: Each $3 \times 3$ joint block of $[B]$ is printed with rows $(0, z_m, y_m)$, $(z_m, 0, -x_m)$, and $(-y_m, x_m, 0)$ (having $+x_m$ in entry $(3, 2)$, whereas the $y$-axis rotation generator $\mathbf{r}_4$ in Eq. (7) on line 48 and the derivative of the $y$-axis rotation matrix in Eq. (9) on lines 73–75 have $(z_m, 0, -x_m)^T$).
- **Mathematical note**: With $+x_m$ instead of $-x_m$ in entry $(3, 2)$ of each block, the second column $(z_m, 0, +x_m)^T$ represents a symmetric hyperbolic shear in the $(x, z)$-plane rather than a skew-symmetric rotation about the $y$-axis, so the printed $9 \times 12$ block matrix can have a non-zero $9 \times 9$ minor determinant even on a collinear triple where the true rigid-body modes are rank-deficient.
- **Lean counterexample**: `Papers.arxiv_2101_09616.printedTriangleRotBlock_collinear_det_ne_zero` in `Papers/arxiv_2101_09616/ConstraintSelection.lean` verifies on the collinear triple $((0,0,0), (1,1,1), (2,2,2))$ in $\mathbb{R}^3$ that `printedTriangleNineMatrix` has determinant $2 \ne 0$, whereas every `triangleNineMatrix` built from the skew-symmetric rotation generators has determinant $0$.
- **Amended Lean statement**: `Papers.arxiv_2101_09616.singleJointRotBlock`, `Papers.arxiv_2101_09616.triangleRotBlock`, and `Papers.arxiv_2101_09616.exists_triangleNineMatrix_det_ne_zero_iff_not_collinear` in `Papers/arxiv_2101_09616/ConstraintSelection.lean`.

---

### 3. Sign of Rod Self-Stress Coefficients $\rho_r$ Relative to Rod Compression $c_r$ (§4.2)

- **Source location**: `Section4a/section4a.tex`, lines 63 (``, Eq. (30)), 91 (Eq. (35)), and 100 (Eq. (37)), `arXiv:2101.09616v4`.
- **Source statement**: With $\mathbf{v}_{i,j} = p_j - p_i$ (line 6), compressive rod force $\mathbf{r}_{2r} = \tilde{c}_r \mathbf{v}_{2r,2r+1}$ where $\tilde{c}_r = c_r / \|\mathbf{v}_{2r,2r+1}\|$ (line 16), tensile string force $\mathbf{t}_{ij} = \tilde{t}_{ij} \mathbf{v}_{i,j}$ (line 22), vertex static equilibrium $\mathbf{r}_i = \sum_{j \in \mathcal{S}_i} \mathbf{t}_{ij}$ (line 26), and $[C_{i,j}]\delta\mathbf{p} = \mathbf{v}_{i,j} \cdot (\delta\mathbf{p}_j - \delta\mathbf{p}_i)$ (line 52), Eqs. (35) and (37) on lines 91 and 100 write $\rho_r = c_r / \|\mathbf{v}_{2r,2r+1}\|$ and $c_r = \gamma \rho_r \|\mathbf{v}_{2r,2r+1}\|$ for the rod weights in $\sum_r \rho_r [C_{2r,2r+1}] + \sum_{\{i,j\} \in \mathcal{S}} a_{i,j} [C_{i,j}] = \mathbf{0}$.
- **Mathematical note**: Evaluating $\sum_r \rho_r [C_{2r,2r+1}] + \sum_{\{i,j\} \in \mathcal{S}} a_{i,j} [C_{i,j}] = \mathbf{0}$ on localized displacements at endpoint $2r$ yields $(-\rho_r) \mathbf{v}_{2r,2r+1} = \sum_{j \in \mathcal{S}_{2r}} a_{2r,j} \mathbf{v}_{2r,j}$. Under positive string tensions ($a_{i,j} > 0$) balanced by rod compression ($c_r > 0$), the covector weight satisfies $\rho_r = -\tilde{c}_r = -c_r / \|\mathbf{v}_{2r,2r+1}\| < 0$ and the normalized compressive rod force is $c_r = -\gamma \rho_r \|\mathbf{v}_{2r,2r+1}\| > 0$.
- **Lean counterexample**: `Papers.arxiv_2101_09616.threeRodTenString_rod_selfStress_neg` in `Papers/arxiv_2101_09616/LinearizationStability.lean` proves on the 3-rod, 10-string tensegrity in $\mathbb{R}^3$ that every self-stress $(\rho, a)$ with $a_k > 0$ satisfies $\rho_0 < 0$, $\rho_1 < 0$, and $\rho_2 < 0$, while $c_r = (-\rho_r)\|\mathbf{v}_{2r,2r+1}\| > 0$ balances positive string tensions in static equilibrium.
- **Amended Lean statement**: `Papers.arxiv_2101_09616.isInStaticEquilibrium_iff_selfStressCovector_eq_zero` (`MechanicsEquilibrium.lean`), `Papers.arxiv_2101_09616.normalizedRodForce`, and `Papers.arxiv_2101_09616.isInStaticEquilibrium_normalizedForces` (`LinearizationStability.lean`).

---

### 4. Dodecahedron Face-Edge Binomial Count (§5)

- **Source location**: `Section5/section5.tex`, line 8 (accompanying Figure 4), `arXiv:2101.09616v4`.
- **Source statement**: For the $10$-rod regular dodecahedron requiring $5(n - 1) = 45$ strings — with $30$ face edges, $60$ face diagonals, and $90$ interior connections — line 8 states that allowing only the $30$ face edges for strings already yields $53$ trillion ways, allowing face edges and diagonals yields $10^{26}$ options, and allowing all connections yields $6 \times 10^{42}$ options.
- **Mathematical note**: Since there are $30$ face edges and $45$ distinct strings are required ($30 < 45$), $\binom{30}{45} = 0$; the count $53$ trillion arises instead from choosing $45$ strings out of a $60$-element pool such as the $60$ face diagonals, $\binom{60}{45} = 53{,}194{,}089{,}192{,}720 \approx 5.32 \times 10^{13}$ (while $\binom{90}{45} \approx 1.04 \times 10^{26}$ and $\binom{180}{45} \approx 6.24 \times 10^{42}$ match the next two stated orders of magnitude).
- **Lean counterexample & amended statements**: `Papers.arxiv_2101_09616.dodecahedron_face_edges_choose_zero` ($\binom{30}{45} = 0$), `Papers.arxiv_2101_09616.dodecahedron_sixty_choose_fortyfive`, `Papers.arxiv_2101_09616.dodecahedron_ninety_choose_fortyfive`, and `Papers.arxiv_2101_09616.dodecahedron_all_choose_fortyfive_bounds` in `Papers/arxiv_2101_09616/FormFinding.lean`.

---

### 5. Affine Shift in the Centroid-to-Projection Ray Intersection Formula (§5)

- **Source location**: `Section5/section5.tex`, lines 91–94 (Eq. (44) on line 93), `arXiv:2101.09616v4`.
- **Source statement**: Along the ray $Q = \{q + t \mathbf{r} \mid t \in \mathbb{R}\}$ from the simplex centroid $q = (m, \dots, m)$ ($m = 1 / (L + 1)$) in direction $\mathbf{r} = \varepsilon - q$, Eq. (44) writes the intersection with the coordinate hyperplane $\lambda_\ell = 0$ as $\rho = q + q + t_\ell \mathbf{r} = \left(\frac{m}{m - \varepsilon_\ell}\right)\mathbf{r}$.
- **Mathematical note**: For any point $\varepsilon$ in the affine hyperplane $\sum_{k=0}^L \varepsilon_k = 1$, $\mathbf{r} = \varepsilon - q$ has coordinate sum $0$; thus $\left(\frac{m}{m - \varepsilon_\ell}\right)\mathbf{r}$ has coordinate sum $0 \ne 1$ and $q + q + t_\ell \mathbf{r}$ has coordinate sum $2 \ne 1$, so neither lies on $\sum_{k=0}^L \lambda_k = 1$. The ray intersection point on $Q$ where $\lambda_\ell = 0$ is $\rho = q + t_\ell \mathbf{r}$ with parameter $t_\ell = \frac{m}{m - \varepsilon_\ell}$.
- **Lean counterexample**: `Papers.arxiv_2101_09616.printedRayFormula_sum_eq_zero` in `Papers/arxiv_2101_09616/FormFinding.lean`.
- **Amended Lean statement**: `Papers.arxiv_2101_09616.centroidRay`, `Papers.arxiv_2101_09616.rayExitParam`, `Papers.arxiv_2101_09616.centroidRay_rayExitParam_mem_and_apply_eq_zero`, and `Papers.arxiv_2101_09616.rayExitParam_min_properties` in `Papers/arxiv_2101_09616/FormFinding.lean`.

---

### 6. Phase Sign in the Squared Distance Between $q_0$ and $p_1$ (§6.1)

- **Source location**: `Section6/section6.tex`, lines 41–44 (Eq. (49) on line 43), `arXiv:2101.09616v4`.
- **Source statement**: For $q_0 = (\cos\theta, \sin\theta, h)$ and $p_1 = (-1/2, \sqrt{3}/2, 0)$, Eq. (49) writes $(\cos\theta + 1/2)^2 + (\sin\theta - \sqrt{3}/2)^2 + h^2 = 2 - 2\cos(\theta + 2\pi/3) + h^2$.
- **Mathematical note**: Expanding the left-hand side gives $2 + \cos\theta - \sqrt{3}\sin\theta + h^2 = 2 - 2\cos(\theta - 2\pi/3) + h^2$ (the opposite-chirality "blue" curve of Subsection 6.2), whereas $2 - 2\cos(\theta + 2\pi/3) + h^2$ (the "green" curve) is the common squared length of the three actual lateral cables $(p_0, q_1)$, $(p_1, q_2)$, and $(p_2, q_0)$ listed for the 9-segrity on line 34 (for $(p_2, q_0)$ with $p_2 = (-1/2, -\sqrt{3}/2, 0)$, the coordinate sum is $(\cos\theta + 1/2)^2 + (\sin\theta + \sqrt{3}/2)^2 + h^2$).
- **Lean counterexample**: `Papers.arxiv_2101_09616.sqDist_top0_base1_seven_pi_div_six_ne_greenCableSqLen` (and `blueCableSqLen_eq_greenCableSqLen_iff`) in `Papers/arxiv_2101_09616/NineSegrity.lean` proves that at $\theta = 7\pi/6$, $\|q_0 - p_1\|^2 = 2 + h^2 \ne 2 - \sqrt{3} + h^2$, and the two expressions agree if and only if $\sin\theta = 0$.
- **Amended Lean statement**: `Papers.arxiv_2101_09616.coord_top0_base1_eq_blueCableSqLen`, `Papers.arxiv_2101_09616.sqDist_nineSegrity_lateral_green`, and `Papers.arxiv_2101_09616.sqDist_top0_base2_coord_eq_greenCableSqLen` in `Papers/arxiv_2101_09616/NineSegrity.lean`.

---

### 7. Sign of the Rod-1 $z$-Coordinates in the 10-Segrity Coordinate Table (§6.3)

- **Source location**: `Section6/section6.tex`, lines 118–132 (Eqs. (53)–(54), specifically lines 121 and 129, alongside punctuation `(-2,0.5.0)` for `(-2, 0.5, 0)` on line 130), `arXiv:2101.09616v4`.
- **Source statement**: The displayed endpoint table for the stabilized 3-rod, 10-string tensegrity lists $p_0 = (0.5, 0, -2)$, $p_1 = (0, -2, 0.5)$, $p_2 = (2, 0.5, 0)$ and $q_0 = (0.5, 0, 2)$, $q_1 = (0, 2, 0.5)$, $q_2 = (-2, 0.5, 0)$, with string pairs $(p_0, p_1)$, $(p_0, p_2)$, $(p_0, q_1)$, $(p_1, q_0)$, $(p_1, p_2)$, $(p_1, q_2)$, $(q_0, p_2)$, $(q_0, q_2)$, $(q_1, p_2)$, and $(q_1, q_2)$.
- **Mathematical note**: Under the literal $z = +0.5$ coordinates on rod 1 ($p_1 = (0, -2, 0.5)$ and $q_1 = (0, 2, 0.5)$), all six endpoints are distinct and non-collinear and all three rods have exact length $4$, but all three strings incident to $q_1$ — $(p_0, q_1)$, $(q_1, p_2)$, and $(q_1, q_2)$ — attach to vertices with $z$-coordinates $-2$, $0$, and $0$ strictly below $z = +0.5$, while rod 1 is horizontal in $z$ ($q_1 - p_1 = (0, 4, 0)$). Consequently, displacing $q_1$ vertically downward along $(0, 0, -1)$ while holding the other five vertices fixed preserves all three rod lengths to first order and strictly decreases the lengths of all three strings incident to $q_1$, so the literal $z = +0.5$ configuration admits no positive string self-stress and fails linearization stability. Reflecting the rod-1 offset to $z = -0.5$ ($p_1 = (0, -2, -0.5)$ and $q_1 = (0, 2, -0.5)$, matching the cyclic orthogonal-rod offset of Figure 14) preserves all three $4$-unit rod lengths and yields full rank $18$, strictly positive self-stress tensions on all $10$ strings, and fixed-base rigidity.
- **Lean counterexample**: `Papers.arxiv_2101_09616.printedTenSegrityConfig`, `Papers.arxiv_2101_09616.printedTenSegrityQ1DownFlex`, `Papers.arxiv_2101_09616.printedTenSegrity_not_hasPositiveStringSelfStress`, and `Papers.arxiv_2101_09616.printedTenSegrity_not_isLinearizationStable` in `Papers/arxiv_2101_09616/TenSegrity.lean`.
- **Amended Lean statement**: `Papers.arxiv_2101_09616.threeRodTenStringConfig` and `Papers.arxiv_2101_09616.isLinearizationStable_threeRodTenString` in `Papers/arxiv_2101_09616/LinearizationStability.lean`, together with `Papers.arxiv_2101_09616.edgeModulus_threeRodTenString_rod` and `Papers.arxiv_2101_09616.threeRodTenString_fixedBase_admissible_iff_eq_zero` in `Papers/arxiv_2101_09616/TenSegrity.lean`.

## Source & Attribution

- **Title**: *Mathematics of stable tensegrity structures* (compiled preprint title: *Mathematics of Stable Tensegrity Structures*)
- **Author(s)**: Ajay B. Harish, Vijay Nandurdikar, Shubham Deshpande, Stephanie Andress (compiled preprint frontmatter lists Ajay B. Harish, Shubham Deshpande, and Stephanie R. Andress)
- **Copyright**: Copyright © 2021 Ajay B. Harish, Vijay Nandurdikar, Shubham Deshpande, Stephanie Andress (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09616 (`arXiv:2101.09616v4`); DOI: https://doi.org/10.46298/jtcam.7337; *Journal of Theoretical, Computational and Applied Mechanics* (May 6, 2023) `jtcam:7337`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2101.09616v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific definitions, structures, theorems, and instances reside inside `namespace Papers.arxiv_2101_09616`.
- **Mathematical coverage**: Every analytical definition, algebraic and geometric identity, linear-algebraic rank and determinant criterion, Stiemke convex-cone theorem, combinatorial enumeration, simplex ray-projection form-finding step, and three-rod 9-segrity versus 10-segrity stability theorem across Sections 1–6 of `arXiv:2101.09616v1` is formalized on canonical Euclidean spaces (`EuclideanSpace ℝ (Fin d)` and `Fin N → EuclideanSpace ℝ (Fin 3)`).
- **Empirical / narrative exclusions**: Commercial finite-element numerical modal simulations reported in Subsections 6.3.1–6.3.2 (`Section6/section6.tex`, L142–324, Figures 15–19, computed with Abaqus `B32` Timoshenko beam elements) and qualitative literature-survey and future-outlook prose in Sections 1 and 7 are empirical or narrative material outside analytical formalization; the analytical unconstrained 6-mode rigid-body characterization and fixed-base rigidity/flexibility theorems underlying Subsections 6.3.1–6.3.2 are proved in `TenSegrity.lean`.
- **Statement discrepancies**: Seven formula and sign discrepancies in `arXiv:2101.09616v4` — each verified by a compiling Lean counterexample on genuine Euclidean configurations satisfying the paper's standing assumptions alongside its sharp amended theorem — are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2101.09616v4`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| §1 (Eq. 1, Table 1) & §2, §2.1 | `Papers/arxiv_2101_09616/ShapeCoordinates.lean` | Member force density $q_k = f_k / \ell_k$; Table 1 $5(n - 1)$ string-deficiency counts; $N$-joint Euclidean configurations, rod/cable/anchorage constraints, and 4-point kite vs. 3-collinear benchmark; infinitesimal motions and skew-symmetry; rigid-body generators $\mathbf{r}_0, \dots, \mathbf{r}_5$ and non-collinearity independence; nonlinear 3D Euler rigid-body operator $R_{(r_0, \dots, r_5)}$ and derivatives at $0$; unique $3N$-tuple shape-coordinate decomposition. |
| §2.2 & §2.3 | `Papers/arxiv_2101_09616/ConstraintSelection.lean` | Standard joint-axis basis vectors; fixed-pair Jacobian singularity when discarding all six coordinates of two joints; biggest-triangle squared-area selection (`triangleSqArea`) vs. pairwise-distance counterexample; $9 \times 12$ triangle restriction $[A \mid B \mid C]$ and $\binom{6}{3} = 20$ minor test; $|\det|$-preserving $3N \times 3N$ Jacobian lift; mixed linear equality/inequality cones and Stiemke spanning convexity equivalence (`IsSpanningConvex`). |
| §3 & §3.1 | `Papers/arxiv_2101_09616/BeadModels.lean` | Single-bead rigid-cable geometry in $\mathbb{R}^d$; planar $1$-, $2$-, $3$-, and $4$-cable analysis, unique negative tension ratios $a_0, a_1 < 0$, ray-scaling invariance, and $4$-cable tightening-induced slackness; $4$-cable 3D trapping; plane-confined $3$-cable reduction to 2D disks and unique trapping at $(0, 0, 0)$ for the $Z = 0$ system; spherical-stick tangent-plane and nonlinear trapping; strict convexity, unique global minimizer, positive equilibrium tensions, and Lipschitz structural stability of stretched elastic cable energy $E(P)$. |
| §4 & §4.1 | `Papers/arxiv_2101_09616/MechanicsEquilibrium.lean` | $n$-rod, $2n$-endpoint 3D tensegrity geometry; member vectors $\mathbf{v}_{i,j}$, lengths $m_{i,j}$, and unit directions $\hat{\mathbf{v}}_{i,j}$; compressive rod and tensile string force vectors and densities; exact equivalence between vertex force balance $\mathbf{r}_i = \sum_{j \in \mathcal{S}_i} \mathbf{t}_{i,j}$ and covector self-stress vanishing; normalized and unnormalized edge covectors $[\hat{C}_{i,j}]$, $[C_{i,j}]$ and rigid-body centroid-translation / axis-turn gauge covectors. |
| §4.2 | `Papers/arxiv_2101_09616/LinearizationStability.lean` | Linearization stability criterion (a)–(b) (`HasFullConstraintRank`, `HasPositiveStringSelfStress`, `IsLinearizationStable`); Stiemke equivalence with absence of non-trivial admissible displacements on non-collinear configurations; rank bound $\sigma \ge 5n - 6$, instability at the basis threshold $6 + n + \sigma = 6n$, and minimum string count $\sigma \ge 5(n - 1)$; 1D self-stress uniqueness, existence & uniqueness of Gauss-elimination multipliers, and negative multiplier criterion $b_k < 0$ at $\sigma = 5(n - 1)$; Euclidean stress normalization $\gamma$ and static equilibrium of normalized member forces; 3-rod, 10-string intended-domain witness. |
| §5 | `Papers/arxiv_2101_09616/FormFinding.lean` | $2n(n - 1)$ unordered distinct-rod candidate string pairs and $10$-rod regular dodecahedron counts ($45$ strings, $180$ candidates, exact binomial counts and bounds); mutual orthogonality and joint $(n + 6)$ linear independence of rod Riesz vectors and rigid-body modes; unit $L$-simplex $\Delta_L$, normalized self-stress affine subspace, and face-zero omission; unique nearest-point centroid projection $\varepsilon$, ray-exit parameter $t_\ell = m / (m - \varepsilon_\ell)$ minimized at most negative $\varepsilon_\ell$, single-negative safe drop in $\Sigma$, and multi-negative branching completeness. |
| §6, §6.1 & §6.2 (cylinder unrolling) | `Papers/arxiv_2101_09616/NineSegrity.lean` | Unit-cylinder 3-rod, 9-string geometry (`nineSegrityConfig`, `nineSegrityPairs`), equilateral side length $\sqrt{3}$, and 4-unit rod height $h(\theta, 4)$; rod and green/blue lateral cable squared lengths; partial derivatives and tangency classification ($\theta \in \{\pi/6, 7\pi/6\}$ and $\{5\pi/6, 11\pi/6\}$ on $[0, 2\pi)$); second-order cylinder isolation at $P$ ($\theta = 7\pi/6$) vs. quadratic collapse at $Q$ ($\theta = \pi/6$); $\sqrt{\delta}$ swinging-interval width $(2/\sqrt{\sqrt{3}})\sqrt{\delta}$; directional monotonicity on all four cylinder sectors. |
| §6.2 & §6.3 (3D 18-DOF comparison) | `Papers/arxiv_2101_09616/TenSegrity.lean` | Full 18-DOF 3D equilibrium angle classification of the 9-segrity ($\theta = 7\pi/6$ uniquely on $[0, 2\pi)$ for $h \ne 0$); explicit fixed-base swinging flex at $\theta = 7\pi/6$; impossibility of achieving `IsLinearizationStable` by adding any 10th cable (with forced zero tension in the 10th cable whenever full rank holds) or three opposite-chirality blue cables; disproof of stability for the literal $z = +1/2$ rod-1 coordinate table; 4-unit rod lengths, unconstrained rigid-mode exactness, and fixed-base rigidity of the stabilized $z = -1/2$ 10-segrity (`threeRodTenStringConfig`). |
| Umbrella | `Papers/arxiv_2101_09616.lean` | Re-exports all eight modules above. |

## Highlighted Theorems

- **Shape Jacobian & Biggest-Triangle Lift** (`ShapeCoordinates.lean`, `ConstraintSelection.lean`): `linearIndependent_shapeBasisVec_tfae`, `existsUnique_position_shapeCoords_of_rank_eq`, `exists_triangleNineMatrix_det_ne_zero_iff_not_collinear`, `abs_det_shapeJacobianMatrix_triangleConstraintVec`, `mixedConstraintCone_eq_singleton_zero_iff_isSpanningConvex`.
- **Bead Trapping & Stretched Elastic Energy** (`BeadModels.lean`): `existsUnique_planar_force_decomp`, `planar_three_cable_neg_coeffs_iff_beadLinearCone_eq_zero`, `four_cables_in_3d_trapping`, `section3PlaneExampleFramework_traps_origin`, `strictConvexOn_elasticEnergy`, `hookeanEquilibrium_perturbation_bound`.
- **Linearization Stability & $5(n - 1)$ String Bound** (`MechanicsEquilibrium.lean`, `LinearizationStability.lean`): `isInStaticEquilibrium_iff_selfStressCovector_eq_zero`, `forall_mem_trivialFlexSubmodule_iff_isLinearizationStable`, `not_hasPositiveStringSelfStress_of_card_eq_six_mul`, `five_mul_pred_le_strings_of_isLinearizationStable`, `selfStress_unique_up_to_scalar`, `exists_string_gaussElimination_of_hasFullConstraintRank`, `hasPositiveStringSelfStress_iff_gaussMultipliers_neg`, `isInStaticEquilibrium_normalizedForces`.
- **Simplex Ray-Projection Form-Finding** (`FormFinding.lean`): `card_candidateStringSym2`, `linearIndependent_rodAndRigidFamily_iff`, `existsUnique_nearest_in_affineSubspace`, `rayExitParam_min_properties`, `selfStress_safeDrop_iff`, `selfStress_branching_iff`.
- **9-Segrity vs. Stabilized 10-Segrity** (`NineSegrity.lean`, `TenSegrity.lean`): `isolated_feasible_at_P`, `swinging_interval_width_and_sqrt_amplification`, `nineSegrity_hasPositiveStringSelfStress_iff_Ico`, `nineSegrity_add_tenth_cable_not_isLinearizationStable`, `nineSegrity_add_tenth_cable_zero_tension_or_rank_deficient`, `isLinearizationStable_threeRodTenString`, `threeRodTenString_fixedBase_admissible_iff_eq_zero`.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_09616'
lake exe axioms --module 'Papers.arxiv_2101_09616'
```
