# Best-Approximation Error for Parametric Quantum Circuits (`arXiv:2107.07378`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lena Funcke, Tobias Hartung, Karl Jansen, Stefan Kühn, Manuel Schneider,
and Paolo Stornati, *"Best-approximation error for parametric quantum circuits"*
(`arXiv:2107.07378`), covering Sections 2–13 (Eqs. (1)–(64)) from
`main.tex` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Figures 1 and 2 of the source paper are empirical numerical
convergence plots (scrambled Sobol' point experiments) and are not formalized as theorems.

## Source & Attribution

- **Title**: *Best-approximation error for parametric quantum circuits*
- **Author(s)**: Lena Funcke, Tobias Hartung, Karl Jansen, Stefan Kühn, Manuel Schneider, Paolo Stornati
- **Copyright**: Copyright © 2021 the author(s) (proceedings header notes © 2021 IEEE)
- **Source**: https://arxiv.org/abs/2107.07378 (`arXiv:2107.07378v1`); DOI: https://doi.org/10.1109/ICWS53863.2021.00096
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2107_07378` and are re-exported by
`Papers/arxiv_2107_07378.lean`. The formalization builds directly on canonical upstream carriers
from `CslibFrontier` (`Cslib.Quantum.Qubits`, `Gate`, `unitaryEquiv`, `place`, `ket`,
`measureProb`, `prodState`, `pauliX`, `pauliZ`), `TauCeti` (`TauCeti.complexToRealEuclidean`,
`TauCeti.roundSphereVolume`, `MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`),
and `Mathlib` (`Matrix.gram`, `LinearMap.normDet`, `InnerProductGeometry.angle`, `NormedSpace.exp`,
`Matrix.rank_transpose_mul_self`, `convexHull`, `Metric.infDist`).

| Module | Paper Sections / Equations | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Core carriers (§§2–5, 12) | `zeroState`, `ket0`, `ket1`, `pauliY`, `rotGateMat`, `rotGate`, `rotX`, `rotY`, `rotZ`, `stateToReal`, `deaGramMatrix`, `OrthodromicSphere`, `blochVector`, `blochCoord`, `blochSpherePoint`, `blochKet`, `completeEllipticE` |
| `DimensionalExpressivity.lean` | §2, Eqs. (1)–(4) | `deaGramMatrix_isUnit_iff_linearIndependent`, `deaGramMatrix_snoc_isUnit_iff`, `RotationCircuit`, `RotationCircuit.hasDerivAt_coord`, `RotationCircuit.deaGramMatrix_deriv_eq`, `hadamardTestState_eq`, `hadamardTest_ancilla_zero_prob` |
| `InductiveMMEC.lean` | §3, Eqs. (5)–(8); §7, Eq. (28) | `singleQubitMMEC_surjective`, `singleQubitMMEC_dea_minimal_witness`, `inductiveStepCircuit_eq`, `inductiveStepCircuit_surjective`, `mmecParamCount`, `mmec_surjective`, `controlled_singleQubit_zyz_decomp`, `phaseAugmentedCircuit_eq`, `repairedPhaseFreeStep_eq`, `repairedPhaseFreeStep_projectively_surjective` |
| `BestApproximation.lean` | §4, Eqs. (9)–(14); §8, Eq. (32) | `distToImage`, `bestApproxError`, `bestApproxError_eq_zero_iff_dense`, `distToImage_eq_zero_iff`, `bestApproxError_pos_of_not_surjective`, `epsDense_sandwich`, `voronoiRegion`, `voronoiVertexEstimate`, `voronoiVertexEstimate_eq_allVertices_min`, `voronoi_sup_eq_vertexEstimate_euclidean`, `voronoi_sup_eq_vertexEstimate_sphere` |
| `BlochExamples.lean` | §§5–7, Eqs. (15)–(28) | `fullBlochCircuit_eq_phase_blochKet`, `fullBlochSphereMap_surjective`, `bestApproxError_fullBlochSphereMap`, `greatCircleCircuit_eq`, `realBasisState`, `distToImage_greatCircleSphereMap`, `bestApproxError_greatCircleSphereMap`, `greatCircle_voronoi_lune_max_eq_pi_div_two`, `greatCircle_equidistant_gaps`, `bestApproxError_ge_pi_div_two_of_range_subset_proper_submodule`, `sup_infDist_ge_pi_div_two_of_finrank_span_lt` |
| `EfficientMapping.lean` | §§8–9, Eqs. (29)–(44) | `sampleMatrix`, `sampleGramMatrix`, `sampleGramMatrix_apply`, `rank_sampleGramMatrix_eq_rank_sampleMatrix`, `sample_rank_deficit_error_ge_pi_div_two`, `hadamardTest_shot_variance_bound`, `section8_complexity_scaling_bounds`, `seqEmbed`, `seqEmbed_invariant`, `seqEmbed_gram_isometry`, `seqEmbed_dim_eq_finrank_span`, `seqEmbed_basis_addition_iff`, `seqEmbedSphere_dist_eq`, `seqEmbed_step_one`, `seqEmbed_step_two`, `seqEmbed_step_three_dep`, `seqEmbed_step_three_indep` |
| `ScalingAndVolume.lean` | §§10–13, Eqs. (45)–(64) | `hypersphericalCoord`, `hypersphericalCoord_surjective`, `optimalScaling`, `optimalScaling_three`, `sqrt_three_mul_pi_bounds`, `codimOneParam`, `sum_sin_pi_mul_div`, `greedyPathLength_eq`, `volumeEstimateV1_eq`, `volumeEstimateV2_eq`, `paramSpaceSpiral_length_eq`, `tendsto_volumeEstimateV1_div_V2`, `tendsto_alpha_mul_volumeEstimateV1`, `pullbackMetric`, `hausdorffMeasure_image_eq_lintegral_sqrt_det_metric`, `blochSpiralCurve`, `deriv_blochSpiralCurve_norm_sq`, `blochSpiralCurve_arclength`, `blochSpiral_volume_bound_eq`, `equatorial_spiral_perturbation_instability`, `energyCost`, `energyCost_im_eq_zero`, `energyCost_lipschitz_on_unit_sphere`, `voronoi_multistart_selection` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2107.07378`), five
localized discrepancies between literal formulas or hypotheses and the surrounding derivations were
identified. In each case, both a compiling counterexample to the literal formulation and the
repaired theorem are proved under standard Lean axioms.

1. **Phase-free inductive step diagram vs. Eq. (8) (Section 3, `main.tex:200-204` vs. `main.tex:208-209`, `arXiv:2107.07378`):**
   In the Qcircuit diagram for the phase-free inductive step, the gate $R_Z(\theta_2)$ on the
   bottom $Q$-qubit register is drawn uncontrolled before the controlled $C_Q(\theta')$ block.
   Because $R_Z(\theta_2)$ acts on $|0\rangle^{\otimes Q}$ by the scalar factor $e^{-i\theta_2/2}$,
   the literal diagram multiplies both tensor branches by $e^{-i\theta_2/2}$ rather than placing
   the relative phase only on the $|0\rangle \otimes C_Q(\theta')$ branch (`Papers.arxiv_2107_07378.literalDiagramPhaseFreeStep_eq`,
   separated from Eq. (8) at $\theta_1 = 0, \theta_2 = 2\pi$ in
   `Papers.arxiv_2107_07378.literalDiagramPhaseFreeStep_ne_eq8`). Controlling the entire
   phase-augmented block $\tilde{C}_Q(\theta_2, \theta')$ (including $R_Z(\theta_2)$) on the top
   qubit recovers Eq. (8) identically and is projectively surjective onto all normalized
   $(Q+1)$-qubit states (`Papers.arxiv_2107_07378.repairedPhaseFreeStep_eq`,
   `Papers.arxiv_2107_07378.repairedPhaseFreeStep_projectively_surjective`).

2. **Spherical Voronoi vertex reduction requires the closed-hemisphere condition (Section 4, Eq. (14), `main.tex:248`, and Sections 7–8, `main.tex:336,372`, `arXiv:2107.07378`):**
   On the unit sphere $S^{D-1}$ with orthodromic distance $d(x, y) = \arccos\langle x, y\rangle$,
   full sample rank $\mathrm{rank}(\Sigma_N) = D$ alone does not ensure that
   $\sup_{x \in S^{D-1}} \inf_{y \in \mathcal{D}} d(x, y)$ is attained at a proper spherical
   Voronoi vertex. For the full-rank 4-point open-hemisphere set
   $\mathcal{D} = \{(\pm\frac{3}{5}, 0, \frac{4}{5}), (0, \pm\frac{5}{13}, \frac{12}{13})\} \subset S^2$,
   every proper spherical Voronoi vertex satisfies $\inf_{y \in \mathcal{D}} d(v, y) \le
   \arccos(-20/\sqrt{689})$, strictly less than the distance $\arccos(-4/5)$ of the south pole
   $(0, 0, -1)$ lying in the interior of a Voronoi edge
   (`Papers.arxiv_2107_07378.sphericalVoronoi_openHemisphere_counterexample`). The vertex
   reduction holds unconditionally for Euclidean convex-polytope cells
   (`Papers.arxiv_2107_07378.voronoi_sup_eq_vertexEstimate_euclidean`) and on
   `OrthodromicSphere E` whenever $0 \in \mathrm{conv}(\mathcal{D})$ (no empty open hemisphere)
   and each Voronoi cell lies in the nonnegative cone spanned by its vertices
   (`Papers.arxiv_2107_07378.voronoi_sup_eq_vertexEstimate_sphere`, witnessed non-degenerately
   in `Papers.arxiv_2107_07378.voronoi_sup_eq_vertexEstimate_sphere_witness`).

3. **Sharp density threshold $\varepsilon \le \pi / 2$ for the great-circle Voronoi lune formula (Section 6, `main.tex:308` vs. Eqs. (23), (25)–(27), `main.tex:312-329`, `arXiv:2107.07378`):**
   On the Bloch great circle (perimeter $2\pi$, poles at distance $\pi/2$), assuming only
   $\varepsilon < \pi$ permits a circular gap strictly exceeding $\pi$ whose midpoint lies farther
   than $\pi/2$ from the adjacent sample points. For $\theta = (0, \pi/4, \pi/2)$, the sample set
   is $(4\pi/5)$-dense with $4\pi/5 < \pi$, yet the wraparound midpoint $C(5\pi/4)$ has distance
   $3\pi/4 > \pi/2$ from $C(0)$ (`Papers.arxiv_2107_07378.greatCircle_epsDense_gt_pi_div_two_counterexample`).
   When all circular gaps are at most $\pi$ (equivalently $\varepsilon \le \pi/2$, including
   $k \ge 3$ equidistant samples), every 4-point Voronoi lune vertex set achieves exact maximum
   $\pi/2$ (`Papers.arxiv_2107_07378.greatCircle_voronoi_lune_max_eq_pi_div_two`,
   `Papers.arxiv_2107_07378.greatCircle_equidistant_gaps`).

4. **Parameter-space spiral length vs. spherical arclength (Section 11, Eq. (51), `main.tex:520-524`, `arXiv:2107.07378`):**
   Eq. (51) evaluates $\ell_2 = \int_0^1 \|\gamma'(t)\|\,dt = \sqrt{\pi^2 + 4\pi^2 n^2}$ using
   the flat Euclidean norm on parameter coordinates $\gamma(t) = (\pi t, 2\pi n t) \in \mathbb{R}^2$
   (`Papers.arxiv_2107_07378.paramSpaceSpiral_length_eq`), which gives the exact asymptotic
   ratio $\lim_{\alpha \to 0^+} V_1 / V_2 = 2/\pi$ in Eq. (53)
   (`Papers.arxiv_2107_07378.tendsto_volumeEstimateV1_div_V2`). By contrast, the induced
   spherical arclength on $S^2$ includes the $\sin^2(\pi t)$ metric factor and equals
   $2E(-4n^2)$, which is strictly smaller than $\sqrt{\pi^2 + 4\pi^2 n^2}$ for every $n \ge 1$
   (`Papers.arxiv_2107_07378.sphericalSpiralLength_eq_and_lt_paramSpace`).

5. **Bloch-sphere spiral phase factor and $\theta \bmod \pi$ parametrization (Section 12, Eq. (57), `main.tex:555-556,570-575`, repeated in Section 13, `main.tex:608-610`, `arXiv:2107.07378`):**
   Evaluating $R_Z(n\theta) R_Y(\theta)|0\rangle$ yields relative phase $e^{in\theta}$ rather than
   $e^{2in\theta}$ (separated at $n = 1, \theta = \pi/2$ in
   `Papers.arxiv_2107_07378.literalSpiralCircuit_phase_counterexample`); the relative phase
   $e^{2in\theta}$, metric determinant $\det g(\theta) = 1 + 4n^2 \sin^2\theta$ (Eq. (58)), and
   volume $4E(-4n^2)$ (Eq. (59)) correspond to $R_Z(2n\theta) R_Y(\theta)|0\rangle$
   (`Papers.arxiv_2107_07378.repairedSpiralCircuit`). In addition, replacing $\theta$ by
   $\theta \bmod \pi$ in lines 556 and 570–575 changes the sign of the Bloch $z$-coordinate
   $\cos\theta$ on $(\pi, 2\pi)$ (e.g., at $\theta = 5\pi/4$ in
   `Papers.arxiv_2107_07378.modPi_disagreement_counterexample`), whereas the smooth Bloch curve
   $\gamma_n(\theta) = (\sin\theta\cos(2n\theta), \sin\theta\sin(2n\theta), \cos\theta)$ on
   $\mathbb{R}/2\pi\mathbb{Z}$ matches $R_Z(2n\theta) R_Y(\theta)|0\rangle$ globally and yields
   Eqs. (58)–(61) exactly (`Papers.arxiv_2107_07378.deriv_blochSpiralCurve_norm_sq`,
   `Papers.arxiv_2107_07378.blochSpiralCurve_arclength`,
   `Papers.arxiv_2107_07378.blochSpiral_volume_bound_eq`).
