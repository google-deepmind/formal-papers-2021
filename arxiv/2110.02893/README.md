# Formalization of `arXiv:2110.02893`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Henk, Stefan Kuhlmann, and Robert Weismantel,
*On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases* (`arXiv:2110.02893v1`, 2021; *SIAM Journal on Discrete Mathematics* 36(3), 1895–1911, 2022).

## Source & Attribution

- **Title**: *On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases*
- **Author(s)**: Martin Henk, Stefan Kuhlmann, Robert Weismantel
- **Copyright**: Copyright © 2021–2022 Martin Henk, Stefan Kuhlmann, Robert Weismantel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02893 (`arXiv:2110.02893v1`, 2021); DOI: https://doi.org/10.1137/21m145416x; *SIAM Journal on Discrete Mathematics* 36(3), 1895–1911 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, proposition, lemma, theorem, corollary, example, and formalization-note
  witness in `hilbert_paper.tex` (`arXiv:2110.02893v1`) is
  formalized in `Papers/arxiv_2110_02893/` and the five supporting `PaperLib/` modules under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
  no megatheorem axioms.
- **Cited Background Theorems Proved Directly**: All cited external results used by the paper—
  Klopsch–Lev (2009) Theorems 2.1 and 2.5 on generating diameters of finite abelian groups,
  Sissokho (2021) on minimal solutions to linear Diophantine systems, and Veselov–Chirkov (2009)
  Theorem 2 on extreme points of bimodular vertex cones—are proved directly in `PaperLib/`
  under standard Lean axioms.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Optimization.StrongHilbertBasisConjecture` (`PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight`) — Strong Hilbert Basis Conjecture (`hilbert_paper.tex:167–171`). Passed as an explicit hypothesis in `Papers.arxiv_2110_02893.facetWidthPyramid_le_sub_two_of_strongHBC` and `Papers.arxiv_2110_02893.fullDimStrongHilbertBasisConjecture_imp_strongHilbertBasisConjecture`.
  - `Optimization.FullDimStrongHilbertBasisConjecture` (`PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight`) — Full-Dimensional Strong Hilbert Basis Conjecture (`hilbert_paper.tex:740–743`). Passed as an explicit hypothesis in `Papers.arxiv_2110_02893.fullDimStrongHilbertBasisConjecture_imp_strongHilbertBasisConjecture`.
  - `Optimization.WeakHilbertBasisConjecture` (`PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight`) — Weak Hilbert Basis Conjecture (`hilbert_paper.tex:539–542`). Passed as an explicit hypothesis in `Papers.arxiv_2110_02893.facetWidthPyramid_le_sub_two_of_weakHBC` and `Papers.arxiv_2110_02893.weakHilbertBasisConjecture_rat_of_weak`.

## Formalization Notes

Four repairable statement or proof discrepancies in `hilbert_paper.tex` (`arXiv:2110.02893v1`) were identified and resolved with formalized counterexamples and sharp repairs under standard Lean axioms:

1. **Full-dimensionality hypothesis in Theorem 1.2 and Corollary 1.8 (`hilbert_paper.tex:185–211`, `arXiv:2110.02893v1`)**:
   Theorem 1.2 (and consequently Corollary 1.8) assumes $P = P(A, a, b, b_a)$ is a lattice-free $\Delta$-modular pyramid with $\operatorname{rank}(A) = n$, $A v = b$, $-a \in \operatorname{int}(C(A)^*) \cap \mathbb{Z}^n$, and $b_a > a^T v$, without requiring $\operatorname{int}(C(A)) \neq \emptyset$ (equivalently, full-dimensionality of $P$). When $C(A)$ is lower-dimensional, $P$ can remain bounded and lattice-free while $C(A) \cap \Lambda$ fails to generate $\Lambda/\mathbb{Z}^n$, allowing $w^a(P)$ to exceed both bound (4) and $\Delta - 2$ (bound (5)). `Papers.arxiv_2110_02893.nonFullDim_pyramid_counterexample` (`Papers/arxiv_2110_02893/PyramidTightness.lean`) formalizes a $3 \times 2$ bimodular counterexample ($A = \bigl(\begin{smallmatrix} 2 & 0 \\ -2 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$, $b = (1, -1, 0)^T$, $v = (1/2, 0)^T$, $a = (0, -1)^T$, $b_a = 10$) with $w^a(P) = 10 > 0 = \Delta - 2$. Adding `(interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty` yields the sharp repaired theorems (`facetWidthPyramid_le`, `facetWidthPyramid_le_of_isLatticeBasis`, `facetWidthPyramid_le_sub_two_of_coneSatisfiesSHC`, `facetWidthPyramid_le_sub_two_of_strongHBC`, `facetWidthPyramid_le_sub_two_of_weakHBC` for Theorem 1.2 in `Papers/arxiv_2110_02893/Pyramids.lean`, and `facetWidthPyramid_le_sub_two_of_cor1_7`, `facetWidthPyramid_le_sub_two_of_prime_maxFullColMinor`, `facetWidthPyramid_le_sub_two_of_minors_half_maxFullColMinor` for Corollary 1.8 in `Papers/arxiv_2110_02893/Synthesis.lean`).
2. **Boundary case $G = \mathbb{Z}/2\mathbb{Z}$ in the tightness family $S^G$ (`hilbert_paper.tex:575–630`, `arXiv:2110.02893v1`)**:
   For an invariant decomposition $G \cong \mathbb{Z}/s_1\mathbb{Z} \oplus \dots \oplus \mathbb{Z}/s_N\mathbb{Z}$ ($s_i \ge 2$, $N \ge 1$), the construction defines $S^G$ as an $N$-dimensional simplex pyramid corresponding to Theorem 1.2. At $G = \mathbb{Z}/2\mathbb{Z}$ ($N = 1$, $s_1 = 2$), the top right-hand side is $b_a = s_1 - 1 = 1 = (-2)(-1/2) = a^T v$, violating the strict inequality $b_a > a^T v$ (`hilbert_paper.tex:197`) and collapsing $S^{\mathbb{Z}/2\mathbb{Z}}$ to the $0$-dimensional singleton $\{-1/2\}$ (`Papers.arxiv_2110_02893.tightnessPyramid_zmod2_degenerate` in `Papers/arxiv_2110_02893/PyramidTightness.lean`). Excluding $G \cong \mathbb{Z}/2\mathbb{Z}$ (requiring $|G| = \prod_i s_i \ge 3$) yields a genuine full-dimensional lattice-free simplex pyramid (`tightnessPyramid_isFullDimPyramid`, `tightnessPyramid_isLatticeFree`), while the width equality $w^a(S^G) = \operatorname{diam}(G) - 1$ (`tightnessPyramid_singleWidth_eq`) holds for all nontrivial finite abelian groups including $\mathbb{Z}/2\mathbb{Z}$.
3. **Ray-scaling inequality in the proof of Proposition 3.1 (`hilbert_paper.tex:813` and `818–826`, `arXiv:2110.02893v1`)**:
   In the proof of Proposition 3.1, it is claimed that an active $(n-1)$-row submatrix $A_{J,\cdot}$ maximizing $\gcd(A_{J,\cdot})$ on a face ray can always be chosen with $I \subseteq J$, giving $r = (0, |\det H|\tilde{r}) \in R(A)$. In fact, another active $(n-1)$-row submatrix not containing $I$ can achieve a strictly larger $(n-1)\times(n-1)$ minor gcd (`Papers.arxiv_2110_02893.prop3_1_scaling_counterexample` in `Papers/arxiv_2110_02893/Prop31Counterexample.lean`, where $|\det H| = 2$, $s_{\mathrm{tail}} = 1$, and $s_{\mathrm{full}} = 3$). Replacing the equality $s_{\mathrm{full}} = |\det H| s_{\mathrm{tail}}$ with the unconditional lower bound $|\det H| s_{\mathrm{tail}} \le s_{\mathrm{full}}$ (`Papers.arxiv_2110_02893.exists_fullDim_face_projection` in `Papers/arxiv_2110_02893/FullDimReduction.lean`) shrinks the conic coefficients in the convex combination with $0$ and establishes Proposition 3.1 (`fullDimStrongHilbertBasisConjecture_imp_strongHilbertBasisConjecture`) verbatim.
4. **Distinct-rays hypothesis $r^1 \neq r^2$ in Lemma 3.3 (`hilbert_paper.tex:873–886`, `arXiv:2110.02893v1`)**:
   Lemma 3.3 states that if $h = \lambda_1 r^1 + \lambda_2 r^2$ is a Hilbert basis element with $\lambda_1, \lambda_2 > 0$ and $r^1, r^2 \in R(A)$, then $\lambda_i \ge 1/\|A r^i\|_\infty \ge 1/\Delta$, while the proof (`hilbert_paper.tex:885`) derives a contradiction from $r^1 = r^2$. Without $r^1 \neq r^2$, a trivial Hilbert basis element can be written as two equal positive multiples of the same normalized generator with arbitrarily small $\lambda_1$ (`Papers.arxiv_2110_02893.lemma3_3_equal_rays_counterexample` in `Papers/arxiv_2110_02893/BimodularLemmas.lean`, with $A = \operatorname{diag}(2, 1)$ and $h = (0, 1)^T = \frac{1}{4}(0, 2)^T + \frac{1}{4}(0, 2)^T$). Adding $r^1 \neq r^2$ gives the sharp statement (`Papers.arxiv_2110_02893.two_ray_coeff_ge_inv_norm`) used in Theorem 1.5.

## Module Architecture

All paper-specific declarations live in `namespace Papers.arxiv_2110_02893` under
`Papers/arxiv_2110_02893/`.

### Paper Modules (`Papers/arxiv_2110_02893/`)

| Module | Contents |
|---|---|
| `Defs.lean` | Polyhedra, lattice-free polyhedra, directional/lattice/facet width, `rhsLattice`, `rowIntLattice`, `dualLattice`, lattice bases and determinant, pyramids, spindles, and trivial/nontrivial Hilbert basis elements. |
| `WidthAndLatticeDet.lean` | Proposition 1.9 (`w^\mathcal{F}(P) \le \Delta w(P)`) and Corollary 1.10 (`\Delta = 1 \implies w(P) = w^\mathcal{F}(P)`). |
| `DimDependentSimplex.lean` | Dimension-dependent interior-lattice-free unimodular simplex family (Section 1, eq. (10)). |
| `LatticeDetAndDualBound.lean` | Lemma 2.2 (`\det(\Lambda) = 1/\gcd(A)` and `|\Lambda/\mathbb{Z}^n| = \gcd(A)`), Lemma 2.3 (dual cone bound `-a^T h \le \mathcal{H}\cdot \Delta(a)`), and rational reduction of the Weak Hilbert Basis Conjecture. |
| `SpindleAndAdjugate.lean` | Spindle full-dimensionality criterion (`\dim S(h) = n \iff h \in \operatorname{int}(C(A))`), face localization of Hilbert basis elements, and adjugate representation of normalized generators (eq. (22)). |
| `FullDimReduction.lean` | Face projection with repaired scaling bound `|\det H| s_{\mathrm{tail}} \le s_{\mathrm{full}}` and Proposition 3.1 (reduction of (SHC) to the full-dimensional case). |
| `Prop31Counterexample.lean` | Formalized `4 × 3` counterexample (`prop3_1_scaling_counterexample`) to the exact scaling equality in the proof of Proposition 3.1. |
| `UnimodularRayInvariance.lean` | `GL(n, ℤ)`-invariance of primitive/normalized ray generators, ray scaling factors, Hilbert bases, and (SHC). |
| `SimplicialAndTransform.lean` | Proposition 1.6 ((SHC) closure under `A ↦ AB` and reduction to `\gcd(A) = 1`) and Corollary 1.7 ((SHC) and face-dimension bound `k \le \Delta` for simplicial cones). |
| `FewRowsAndExamples.lean` | Equivalence of Strong and Weak (SHC) on simplicial cones, Theorem 1.1(1) ((SHC) for `m \le n + 1`), and Appendix A.1 (`6 × 4` maximal-scaling necessity example). |
| `Pyramids.lean` | Theorem 1.2 (pyramid facet width bounds (4) and (5) under (SHC) and Weak HBC) and `\gcd(A) \ge 2` for lattice-free pyramids. |
| `PyramidTightness.lean` | Counterexample (`nonFullDim_pyramid_counterexample`) showing full-dimensionality is needed in Theorem 1.2, degeneracy witness `tightnessPyramid_zmod2_degenerate`, and tightness family `S^G` attaining equality in (4). |
| `SimplexGeometry.lean` | Simplex pyramid geometry, vertex parametrization, facet widths, and Hilbert basis of `C(A)` with respect to `A⁻¹ ℤⁿ`. |
| `SimplexWidth.lean` | Corollary 1.3 (`w^\mathcal{F}(P) < \operatorname{diam}(\Lambda/\mathbb{Z}^n) \le \delta - 1`), Lemma 2.4 (invariant-factor diameter bound), and Theorem 1.4 (`w(P) < \lfloor \delta / 2 \rfloor`). |
| `BimodularLemmas.lean` | Lemma 3.2 (upper bound on conic coefficients), `\Delta = 1` triviality and (SHC), `\Delta \in \{2, 3\}` primitivity, repaired Lemma 3.3 + counterexample `lemma3_3_equal_rays_counterexample`, and Lemma 3.4 (unique-vertex integer hull characterization). |
| `BimodularCones.lean` | Vertex-edge adjacency in bimodular spindles, Theorem 1.5 (`h = \frac{1}{2} r^i + \frac{1}{2} r^j` for nontrivial Hilbert basis elements of bimodular cones), and (SHC) for `\Delta(A) \le 2`. |
| `Synthesis.lean` | Theorem 1.1 (combined (SHC) cases), Corollary 1.8 (unconditional pyramid bound (5) for prime `\Delta(A)` or minors in `\{0, \pm \Delta(A)/2, \pm \Delta(A)\}`), 2D (SHC), normalized vs. primitive height inequality, and joint non-vacuity witnesses. |

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib.GroupTheory.FiniteAbelian.GeneratingDiameter` — Generating diameter `\operatorname{diam}(G)`, `\phi_j(G)`, and proofs of Klopsch–Lev (2009) Theorems 2.1 and 2.5.
- `PaperLib.Optimization.IntegerProgramming.DiophantineMinimalHeight` — Proof of Sissokho (2021) on minimal nonnegative integer solutions to homogeneous linear systems.
- `PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight` — Canonical definitions and API for `Matrix.nonnegCone`, `Matrix.coneDual`, `Matrix.colMinorGcd`, `Matrix.maxFullColMinor`, primitive/normalized ray generators, `Optimization.coneHilbertBasis`, `Optimization.hilbertBasisHeight`, and (SHC)/(WHC) predicates.
- `PaperLib.Optimization.IntegerProgramming.VertexCone` — Vertex cones `Matrix.vertexCone`, subdeterminant-boundedness `Matrix.IsSubdetBounded`, and polytope edges `Optimization.IsPolytopeEdge`.
- `PaperLib.Optimization.IntegerProgramming.BimodularVertexCone` — Proof of Veselov–Chirkov (2009) Theorem 2 on extreme points of integer hulls of bimodular vertex cones.

## Paper-to-Lean Correspondence

| Paper Result (`hilbert_paper.tex`) | Lean Declaration (`Papers.arxiv_2110_02893.*`) |
|---|---|
| Theorem 1.1 | `coneSatisfiesSHC_of_theorem1_1`, `coneSatisfiesSHC_of_card_le_add_one`, `coneSatisfiesSHC_of_minors_in_zero_k_two_k` |
| Theorem 1.2 | `facetWidthPyramid_le`, `facetWidthPyramid_le_of_isLatticeBasis`, `facetWidthPyramid_le_sub_two_of_coneSatisfiesSHC`, `facetWidthPyramid_le_sub_two_of_strongHBC`, `facetWidthPyramid_le_sub_two_of_weakHBC` |
| Corollary 1.3 | `facetWidth_simplex_lt_genDiam`, `facetWidth_simplex_lt_genDiamWith` |
| Theorem 1.4 | `latticeWidth_simplex_lt_nat_div_two`, `latticeWidth_simplex_lt_half_det` |
| Theorem 1.5 | `bimodular_nontrivial_hilbert_eq_half_add_half`, `coneSatisfiesSHC_of_maxFullColMinor_eq_two`, `coneSatisfiesSHC_of_maxFullColMinor_le_two` |
| Proposition 1.6 | `coneSatisfiesSHC_mul_right`, `strongHilbertBasisConjecture_iff_colMinorGcd_eq_one` |
| Corollary 1.7 | `coneSatisfiesSHC_simplicial`, `finrank_span_spindle_le_natAbs_det_of_simplicial` |
| Corollary 1.8 | `facetWidthPyramid_le_sub_two_of_cor1_7`, `facetWidthPyramid_le_sub_two_of_prime_maxFullColMinor`, `facetWidthPyramid_le_sub_two_of_minors_half_maxFullColMinor` |
| Proposition 1.9 | `facetWidth_le_maxFullColMinor_mul_latticeWidth` |
| Corollary 1.10 | `latticeWidth_eq_facetWidth_of_maxFullColMinor_eq_one` |
| Example (10) | `dimDependentSimplex_interior_latticeFree`, `dimDependentSimplexMatrix_maxFullColMinor`, `dimDependentSimplex_latticeWidth_eq_facetWidth_eq` |
| Height comparison & 2D (SHC) remarks | `hilbertBasisHeight_normalized_le_primitive`, `coneSatisfiesSHC_fin_two` |
| Lemma 2.2 | `latticeDet_eq_inv_colMinorGcd_of_isLatticeBasis`, `natCard_quotient_rhsLattice` |
| Lemma 2.3 | `neg_dotProduct_le_hilbertBasisHeight_mul_maxFullColMinor` |
| Tightness family `S^G` | `tightnessPyramid_isFullDimPyramid`, `tightnessPyramid_isLatticeFree`, `tightnessPyramid_singleWidth_eq` |
| Lemma 2.4 | `genDiam_le_floor_div_pow_add`, `genDiam_le_half_of_two_le_length_invariantFactors` |
| Proposition 3.1 | `fullDimStrongHilbertBasisConjecture_imp_strongHilbertBasisConjecture`, `exists_fullDim_face_projection` |
| Lemma 3.2 | `hilbert_coeff_le_inv_gcd_sub_inv_norm`, `isTrivialHilbertElem_of_maxFullColMinor_eq_one`, `intVecGcd_eq_one_of_pos_coeff_maxFullColMinor_le_three` |
| Lemma 3.3 | `two_ray_coeff_ge_inv_norm` |
| Lemma 3.4 | `integerHull_eq_vadd_of_extremePoints_eq_singleton` |
| Appendix A.1 | `appendixScalingExampleElem_mem_coneHilbertBasis`, `appendixScalingExampleRay_scale_and_norm`, `appendixScalingExampleElem_mem_convexHull`, `appendixScalingExampleElem_notMem_convexHull_unscaled` |
| Formalization note witnesses | `nonFullDim_pyramid_counterexample`, `tightnessPyramid_zmod2_degenerate`, `prop3_1_scaling_counterexample`, `lemma3_3_equal_rays_counterexample` |
| Joint non-vacuity witnesses | `nonvacuity_theorem1_4_bimodular`, `nonvacuity_cor1_7_prime_pyramid` |
