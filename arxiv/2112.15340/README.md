# Modelling Virus Contact Mechanics under Atomic Force Imaging Conditions

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All source locations below refer to the compiled LaTeX source of `arXiv:2112.15340v4`
(`PWDT.tex` inputting `ApplAnMs.tex`).

### 1. Subdiagonal sign and row dimension of the displayed bending matrix $\Theta$

- **Source location**: `arXiv:2112.15340v4`, Section 4, `ApplAnMs.tex`,
  lines 161--182.
- **Note**: On line 163, the total linearized bending energy is defined as the sum over the
  $n - 1$ free vertices $i = 2, \dots, n$:
  $$J_b(\bm{U}) = \frac{\kappa C^2}{2} \sum_{i=2}^{n} \left|\overrightarrow{P_{i-1} P_i} \cdot \vec{u}_{i+1} + (\overrightarrow{P_i P_{i+1}} - \overrightarrow{P_{i-1} P_i}) \cdot \vec{u}_i - \overrightarrow{P_i P_{i+1}} \cdot \vec{u}_{i-1}\right|^2.$$
  Immediately afterwards (lines 166--182), the text introduces $\Theta$ as an $n \times (2n - 2)$
  matrix (though the displayed block matrix has $n - 1$ rows, indexed by $i = 2, \dots, n$, its
  subdiagonal entries in rows $i = 3, \dots, n$ are printed with a plus sign
  $+\overrightarrow{P_i P_{i+1}}^T$ rather than $-\overrightarrow{P_i P_{i+1}}^T$, and the
  penultimate row omits the subdiagonal entry $-\overrightarrow{P_{n-1} P_n}^T$ in column
  $n - 3$), and asserts $J_b(\bm{U}) = \frac{\kappa C^2}{2} \bm{U}^T \Theta^T \Theta \bm{U}$.
  With the printed positive subdiagonal blocks $+\overrightarrow{P_i P_{i+1}}^T$, the matrix
  quadratic form does not match the bending energy sum $J_b(\bm{U})$.
- **Counterexample (Lean)**:
  `Papers.arxiv_2112_15340.printedBendingMatrix_discrepancy_counterexample` (and row-count check
  `Papers.arxiv_2112_15340.bendingMatrix_rowCard_ne`) in `Papers/arxiv_2112_15340/Energy.lean`.
  On the undeformed regular triangle ($n = 3$, $\ell = 1$, $\kappa = 1$), taking the displacement
  $\vec{u}_2 = (1, 0)^T$ and $\vec{u}_3 = (0, 1)^T$ gives row $i = 3$ value
  $-\frac{\sqrt{3}}{2} - \frac{1}{2}$ in the bending energy sum versus
  $-\frac{\sqrt{3}}{2} + \frac{1}{2}$ in the literal printed matrix $\Theta_{\mathrm{lit}}$,
  whose squares differ by $2 \sqrt{3} \ne 0$.
- **Amended statement (Lean)**: Defining $\Theta$ as the $(n - 1) \times (2n - 2)$ matrix
  `Papers.arxiv_2112_15340.bendingMatrix` with diagonal block
  $(\overrightarrow{P_i P_{i+1}} - \overrightarrow{P_{i-1} P_i})^T$, superdiagonal block
  $+\overrightarrow{P_{i-1} P_i}^T$, and subdiagonal block $-\overrightarrow{P_i P_{i+1}}^T$
  for $2 \le i \le n$ restores the exact identity
  $J_b(\bm{U}) = \frac{\kappa C^2}{2} \bm{U}^T \Theta^T \Theta \bm{U}$
  (`Papers.arxiv_2112_15340.bendingEnergy_eq_matrix_form`), while preserving positive-semidefiniteness
  of $\Theta^T \Theta$ (`Papers.arxiv_2112_15340.posSemidef_bendingGram`) and all downstream
  well-posedness results.

### 2. Sign of $\cos \alpha_i$ in the cross-product expansion of $\sin(\alpha_i - \alpha_i')$

- **Source location**: `arXiv:2112.15340v4`, Section 4, `ApplAnMs.tex`,
  lines 120--128.
- **Note**: Letting $\alpha_i = \widehat{P_{i-1} P_i P_{i+1}}$ denote the interior vertex
  angle at $P_i$, lines 122--126 expand $\sin(\alpha_i - \alpha_i') = \sin \alpha_i \cos \alpha_i'
  - \cos \alpha_i \sin \alpha_i'$ by substituting
  $\cos \alpha_i = \frac{\overrightarrow{P_{i-1} P_i} \cdot \overrightarrow{P_i P_{i+1}}}
  {|\overrightarrow{P_i P_{i+1}}| |\overrightarrow{P_{i-1} P_i}|}$ (and analogously for
  $\cos \alpha_i'$). Because the two interior rays emanating from vertex $P_i$ are
  $\overrightarrow{P_i P_{i-1}} = -\overrightarrow{P_{i-1} P_i}$ and $\overrightarrow{P_i P_{i+1}}$,
  the cosine of $\alpha_i$ carries an opposite sign,
  $\cos \alpha_i = -\frac{\overrightarrow{P_{i-1} P_i} \cdot \overrightarrow{P_i P_{i+1}}}
  {|\overrightarrow{P_i P_{i+1}}| |\overrightarrow{P_{i-1} P_i}|}$, which reverses the overall sign
  of the right-hand side of lines 123--126. (Since the bending energy $J_b$ squares the linearized
  angle variation, this overall sign does not affect $J_b$ or any equilibrium equation.)
- **Counterexample (Lean)**: `Papers.arxiv_2112_15340.cos_vertexAngle_sign_counterexample` and
  `Papers.arxiv_2112_15340.sin_vertexAngle_sub_sign_counterexample` in
  `Papers/arxiv_2112_15340/Geometry.lean`.
  On the unit regular triangle ($n = 3$, $\ell = 1$) at vertex $P_1$, the interior angle is
  $\alpha_1 = \pi / 3$ with $\cos \alpha_1 = 1 / 2$, whereas the unnegated directed-edge quotient
  $\frac{\overrightarrow{P_3 P_1} \cdot \overrightarrow{P_1 P_2}}
  {|\overrightarrow{P_1 P_2}| |\overrightarrow{P_3 P_1}|}$ equals $\cos(2 \pi / 3) = -1 / 2 \ne 1 / 2$;
  displacing $P_2$ horizontally by $(1, 0)$ yields $\sin(\alpha_1 - \alpha_1') < 0$ whereas the
  unnegated right-hand side of lines 123--126 evaluates to a strictly positive quantity.
- **Amended statement (Lean)**: `Papers.arxiv_2112_15340.cos_vertexAngle` and
  `Papers.arxiv_2112_15340.sin_vertexAngle_sub_deformed` in `Papers/arxiv_2112_15340/Geometry.lean`
  record the exact identities with the minus sign included.

## Source & Attribution

- **Title**: Modelling Virus Contact Mechanics under Atomic Force Imaging Conditions
- **Author(s)**: Paolo Piersanti, Kristen White, Bogdan Dragnea, Roger Temam
- **Copyright**: Copyright © 2021 Paolo Piersanti, Kristen White, Bogdan Dragnea, Roger Temam
- **Source**: [https://arxiv.org/abs/2112.15340v4](https://arxiv.org/abs/2112.15340v4) (`arXiv:2112.15340v4`; published version DOI: `10.1080/00036811.2022.2044027`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties; see Section 5 of the CC BY 4.0 legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2112_15340/*.lean` and `README.md`) is an AI-generated adapted work translating the mathematical definitions, analytical claims, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization verifies the analytical theory of the discrete planar contact mechanics model
in Sections 3, 4, and 6 of `arXiv:2112.15340v4` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms and no unproved conjectures.
Sections 1--2 (biological motivation and empirical AFM imaging overview) and the
numerical primal-dual active-set simulations, plots, and circle-fitting tables in Sections 5--6
are outside the analytical theorem scope and are not simulated in Lean beyond the underlying
variational formulation and the regular-decagon equilibrium witness:

- **Geometric reference configuration (Section 3 and Section 4)**: the undeformed convex regular
  $n$-gon ($n \ge 3$, edge length $\ell > 0$) with counter-clockwise vertices $P_1, \dots, P_n$
  in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) resting on the flat rigid substrate $\{y = 0\}$
  at the unique fixed contact vertex $P_1 = (0, 0)$, its positive regularity, strict positive
  convexity, simplicity, interior angles $\alpha_i = \widehat{P_{i-1} P_i P_{i+1}}$, exact
  single-vertex bending energy $\frac{\kappa}{2} |\alpha_i - \alpha_i'|^2$ and cross-product
  formula for $\sin(\alpha_i - \alpha_i')$, edge-vector updates under displacement, and
  index-independence of the bending normalization constant $C = \sin(2 \pi / n) / \ell^2$.
- **Stretching and bending energies and stiffness matrices (Section 4)**: the Euclidean
  displacement space $\mathbb{R}^{2n-2}$ (`EuclideanSpace ℝ (Fin (n - 1) × Fin 2)`), the Hookean
  stretching energy $J_s(U) = \frac{k}{2} U^T \Sigma^T \Sigma U$, positive-definiteness and strict
  eigenvalue positivity of $\Sigma^T \Sigma$, the linearized bending energy
  $J_b(U) = \frac{\kappa C^2}{2} U^T \Theta^T \Theta U$, positive-semidefiniteness and eigenvalue
  nonnegativity of $\Theta^T \Theta$, positive-definiteness of the total stiffness matrix
  $A = k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta$, and strict convexity of the total elastic
  energy $J = J_s + J_b$.
- **Constrained energy minimization and variational inequalities (Section 4)**: the
  non-penetration admissible set $\mathcal{U} \subseteq \mathbb{R}^{2n-2}$ (nonempty via
  $0 \in \mathcal{U}$, closed, and convex), equivalence between minimizing
  $V \mapsto J(V) - F^T V$ over $\mathcal{U}$ (`IsEnergyMinimizer` / `IsMinOn` / `IsGLB`) and
  solving the variational inequality
  $((k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta) U) \cdot (V - U) \ge F \cdot (V - U)$
  for all $V \in \mathcal{U}$, and existence and uniqueness of the equilibrium for arbitrary
  body forces $F \in \mathbb{R}^{2n-2}$.
- **Irreversible-adhesion sliding relaxation (Section 6) and decagon witness (Section 5)**:
  well-posedness of the unloaded ($F = 0$) energy-minimization / variational-inequality problem
  over the adhesion-constrained set $\mathcal{U}_{\mathrm{adh}}(I)$ in which previously contacted
  vertices remain pinned on $\{y = 0\}$ while free to slide horizontally, together with a concrete
  nontrivial equilibrium witness for the regular decagon ($n = 10$, $\ell = 1$, $k = \kappa = 1$,
  uniform downward load $f = 0.25$).

## Section-to-Module Mapping

| Source section (`arXiv:2112.15340v4`) | Lean module | Main declarations (in `namespace Papers.arxiv_2112_15340`) |
|:--- |:--- |:--- |
| Section 3 (Geometrical preliminaries), Section 4 (geometric setup) | `Papers/arxiv_2112_15340/Geometry.lean` | `regularPolygon`, `regularPolygon_zero`, `regularPolygon_y_pos_of_ne_zero`, `regularPolygon_isPosRegular`, `regularPolygon_isStrictlyPosConvex`, `regularPolygon_isSimple`, `regularPolygon_edgeLength_eq`, `vertexAngle`, `vertexAngle_regularPolygon_eq`, `exactVertexBendingEnergy`, `sin_vertexAngle_sub_deformed`, `cos_vertexAngle_sign_counterexample`, `sin_vertexAngle_sub_sign_counterexample`, `deformedEdgeVec_eq`, `deformed_edge_inner_sub_eq`, `bendingConst_eq_vertex_formula` |
| Section 4 (elastic energies & matrices) | `Papers/arxiv_2112_15340/Energy.lean` | `DispSpace`, `finrank_dispSpace`, `stretchingEnergy`, `stretchingMatrix`, `stretchingEnergy_eq_matrix_form`, `posDef_stretchingGram`, `eigenvalues_stretchingGram_pos`, `bendingEnergy`, `bendingMatrix`, `bendingEnergy_eq_matrix_form`, `posSemidef_bendingGram`, `eigenvalues_bendingGram_nonneg`, `totalEnergyMatrix`, `totalEnergy_eq_add`, `posDef_totalEnergyMatrix`, `strictConvexOn_totalEnergy`, `printedBendingMatrix_discrepancy_counterexample`, `bendingMatrix_rowCard_ne` |
| Section 4 (minimization & VI), Sections 5–6 (numerical experiments & adhesion relaxation) | `Papers/arxiv_2112_15340/Equilibrium.lean` | `admissibleSet`, `zero_mem_admissibleSet`, `nonempty_admissibleSet`, `isClosed_admissibleSet`, `convex_admissibleSet`, `isEnergyMinimizer_iff_mem_and_isMinOn`, `isGLB_image_totalPotential_of_isEnergyMinimizer`, `isEnergyMinimizer_iff_isVariationalSol`, `existsUnique_isEnergyMinimizer_admissibleSet`, `existsUnique_isVariationalSol_admissibleSet`, `adhesionAdmissibleSet`, `existsUnique_adhesion_equilibrium`, `decagon_equilibrium_existsUnique_and_nontrivial` |
