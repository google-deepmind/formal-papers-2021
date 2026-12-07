# Formalization of `arXiv:2110.12326v1`: *Prescribing discrete Gaussian curvature on polyhedral surfaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Xu Xu and Chao Zheng (*Calc. Var. Partial Differential Equations* **61** (2022),
  no. 3, Paper No. 80)
- **Source**: `main.tex` (`arXiv:2110.12326v1`)
- **Lean package**: `Papers.arxiv_2110_12326` (`Papers/arxiv_2110_12326/`)
- **Formalization notes**: `## Formalization Notes`

## Formalization Notes

Source paper: Xu Xu and Chao Zheng, *Prescribing discrete Gaussian curvature on polyhedral surfaces*,
`arXiv:2110.12326v1` (`main.tex`).

Three statements in `main.tex` require mathematical repairs documented in the Formalization Notes
below. None of the three affects the validity of the main theorem (Theorem 1.7): each repair matches
the exact geometric or sign regime under which the lemma or cell decomposition is invoked in
Sections 3–4.

---

### Note 1 — Theorem 2.4

1. **Source location**: `main.tex`, Section 2, Theorem 2.4
   (lines 590–595, specifically line 594):
   > *"Let*
   > *$$J=\{\mathcal{T}\mid \mathcal{A}_\mathcal{T}\ \text{has nonempty interior in}\ \mathbb{R}^V\}.$$*
   > *Then $J$ is a finite set, $\mathbb{R}^V=\cup_{\mathcal{T}_i\in J}\mathcal{A}_{\mathcal{T}_i}$
   > and $\mathcal{A}_{\mathcal{T}_i}$ is real analytically diffeomorphic to a closed convex polytope
   > in $\mathbb{R}^V$."*
2. **Mathematical explanation of the counterexample**: In standard convex geometry, a *polytope* in
   $\mathbb{R}^V$ is the convex hull of a finite set of points and is therefore compact (in contrast
   to an unbounded *polyhedron* or *polyhedral cone*). However, scaling all conformal factors by a
   uniform additive shift $u \mapsto u + c\mathbf{1}$ ($c \in \mathbb{R}$) scales every Euclidean
   edge length by $e^c > 0$, preserving all triangle inequalities, interior angles, and geodesic
   Delaunay edge conditions. Consequently, every nonempty Delaunay cell
   $\mathcal{A}_{\mathcal{T}_i} \subseteq \mathbb{R}^V$ contains an entire affine line
   $\{u_0 + c\mathbf{1} \mid c \in \mathbb{R}\}$ (with $V$ nonempty), hence is unbounded and
   non-compact in $\mathbb{R}^V$, and cannot be homeomorphic (let alone real-analytically
   diffeomorphic) to any compact subset $P \subseteq \mathbb{R}^V$. In Gu–Luo–Sun–Wu's actual theorem
   (*J. Differential Geom.* **109** (2018), Theorem 4.1), the map $u \mapsto z = e^{-u}$ into
   Penner coordinates $(\mathbb{R}_{>0})^V$ carries each nonempty Delaunay cell onto the positive
   orthant slice of a closed convex **polyhedral cone** cut out by homogeneous linear Delaunay
   inequalities.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2110_12326.tetra_glsw_cell_not_compact_polytope_counterexample`
     (`Papers/arxiv_2110_12326/AlphaCurvature.lean`): unconditional concrete `[Nontrivial]`
     (`4`-vertex) surface counterexample on the canonical regular tetrahedral equilateral polyhedral
     surface (`tetraRibbonGraph`), proving `Nonempty (GeodesicTriangulation g)` and that every cell
     `cell j` (`0 < k`, `⋃ j, cell j = Set.univ`) in its Gu–Luo–Sun–Wu Delaunay cell cover is a
     closed, path-connected Penner polyhedral cone with nonempty interior that satisfies
     `¬ IsCompact (cell j)` and admits **no** homeomorphism `cell j ≃ₜ P` to any compact set `P`.
   - `Papers.arxiv_2110_12326.glsw_cell_not_compact_polytope_of_surface`
     (`Papers/arxiv_2110_12326/AlphaCurvature.lean`): proves the same refutation for **every**
     triangulable compact, Hausdorff, connected marked polyhedral surface `(S, embed, g)` of finite
     CW type (`[Nonempty V]`).
   - Standard Lean axioms Penner-cone and shift-invariance counterexamples:
     `Papers.arxiv_2110_12326.isPennerPolyhedralCone_univ_fin2_not_compact_polytope` and
     `Papers.arxiv_2110_12326.erratum_glsw_cell_not_compact_polytope`
     (`Papers/arxiv_2110_12326/AlphaCurvature.lean`), built on
     `DiscreteConformal.isPennerPolyhedralCone_univ`,
     `DiscreteConformal.not_isCompact_of_nonempty_add_const`, and
     `DiscreteConformal.isEmpty_homeomorph_compact_of_nonempty_add_const`
     (`PaperLib/Geometry/DiscreteConformal/DiscreteConformality.lean`).
4. **Sharp amended theorem**:
   - `PaperLib.DiscreteConformal.glsw_discrete_uniformization`
     (`PaperLib/Geometry/Discrete/DiscreteConformal/DiscreteUniformization.lean`) and
     `Papers.arxiv_2110_12326.isPennerPolyhedralCone_not_compact_polytope`
     (`Papers/arxiv_2110_12326/AlphaCurvature.lean`): model each Delaunay cell via
     `DiscreteConformal.IsPennerPolyhedralCone` (image under `pennerHomeomorph.symm` of the
     intersection of finitely many closed homogeneous linear half-spaces in $(\mathbb{R}_{>0})^V$),
     preserving closedness, path-connectedness, shift invariance, and real-analytic compatibility
     while giving a counterexample to compact polytope homeomorphism for every nonempty cell.

---

### Note 2 — Proposition 3.1

1. **Source location**: `main.tex`, Section 3, lines 636–647 and
   Proposition 3.1 (lines 652–675):
   > *"Suppose $(S, V, d)$ is a marked surface with a PL metric $d$, $\alpha \in \mathbb{R}$ is a
   > non-zero constant and $\overline{R}$ is a given function defined on $V$. Set*
   > $$\mathcal{A} = \{u \in \mathbb{R}^V \mid 0 > \sum_{i \in V} \overline{R}_i e^{\alpha u_i}
   >   \ge 2\pi\chi(S),\ \overline{R} \le 0,\ \overline{R} \not\equiv 0\},$$
   > $$\mathcal{B} = \{u \in \mathbb{R}^V \mid 0 < \sum_{i \in V} \overline{R}_i e^{\alpha u_i}
   >   \le 2\pi\chi(S),\ \overline{R} > 0\},$$
   > $$\mathcal{C} = \{u \in \mathbb{R}^V \mid \sum_{i \in V} \overline{R}_i e^{\alpha u_i}
   >   \le 2\pi\chi(S) < 0,\ \overline{R} \le 0,\ \overline{R} \not\equiv 0\}.$$
   > *Proposition 3.1: The sets $\mathcal{A}, \mathcal{B}$ and $\mathcal{C}$ are unbounded closed
   > subsets of $\mathbb{R}^V$."*
2. **Mathematical explanation of the counterexample**: Closedness of $\mathcal{A}$, $\mathcal{B}$,
   and $\mathcal{C}$ holds unconditionally: when the side conditions ($\chi(S) < 0$,
   $\overline{R} \le 0$, $\overline{R} \not\equiv 0$ for $\mathcal{A}$ and $\mathcal{C}$;
   $\chi(S) > 0$, $\overline{R} > 0$ for $\mathcal{B}$) hold, each set reduces to a closed superlevel
   or sublevel set of the continuous map $u \mapsto \sum_{i \in V} \overline{R}_i e^{\alpha u_i}$,
   and otherwise it reduces to $\emptyset$, which is closed. However, lines 636–637 impose **no**
   sign restrictions on $\chi(S)$ or $\overline{R}$. Whenever a surface $(S, V, d)$ and function
   $\overline{R} : V \to \mathbb{R}$ fail the corresponding Euler-characteristic or curvature sign
   conditions:
   - On any marked polyhedral surface with $\chi(S) \ge 0$ (e.g., $\chi(S) = 2 > 0$), both
     $0 > \sum \overline{R}_i e^{\alpha u_i} \ge 2\pi\chi(S)$ and $2\pi\chi(S) < 0$ are impossible,
     so $\mathcal{A} = \emptyset$ and $\mathcal{C} = \emptyset$, both of which are **bounded**
     (`Bornology.IsBounded ∅`).
   - On any marked polyhedral surface with $\chi(S) \le 0$ (e.g., $\chi(S) = -2 < 0$),
     $0 < \sum \overline{R}_i e^{\alpha u_i} \le 2\pi\chi(S)$ is impossible, so
     $\mathcal{B} = \emptyset$, which is **bounded** (`Bornology.IsBounded ∅`).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2110_12326/ConstraintVariational.lean`):
   - `Papers.arxiv_2110_12326.isBounded_constraintSetA_tetra_counterexample`: on the canonical
     $4$-vertex regular tetrahedral equilateral polyhedral surface (`tetraRibbonGraph`,
     `[Nontrivial V]`, $\chi = 2 > 0$) with $\overline{R} \equiv -1$, proves `constraintSetA = ∅`
     and `Bornology.IsBounded constraintSetA` for every $\alpha \in \mathbb{R}$ (in particular every
     $\alpha \neq 0$).
   - `Papers.arxiv_2110_12326.isBounded_constraintSetC_tetra_counterexample`: on the same $4$-vertex
     regular tetrahedral equilateral polyhedral surface (`tetraRibbonGraph`, `[Nontrivial V]`,
     $\chi = 2 > 0$) with $\overline{R} \equiv -1$, proves `constraintSetC = ∅` and
     `Bornology.IsBounded constraintSetC` for every $\alpha \in \mathbb{R}$ (in particular every
     $\alpha \neq 0$).
   - `Papers.arxiv_2110_12326.isBounded_constraintSetB_genusTwo_counterexample`: on the canonical
     multi-vertex genus-$2$ equilateral polyhedral surface (`genusTwoTriRibbonGraph`,
     `[Nontrivial V]`, $\chi = -2 < 0$) with $\overline{R} \equiv 1$, proves `constraintSetB = ∅`
     and `Bornology.IsBounded constraintSetB` for every $\alpha \in \mathbb{R}$ (in particular every
     $\alpha \neq 0$).
4. **Sharp amended theorems** (`Papers/arxiv_2110_12326/ConstraintVariational.lean`):
   - Unconditional closedness (zero extra hypotheses):
     `Papers.arxiv_2110_12326.isClosed_constraintSetA`,
     `Papers.arxiv_2110_12326.isClosed_constraintSetB`,
     `Papers.arxiv_2110_12326.isClosed_constraintSetC`, and
     `Papers.arxiv_2110_12326.isClosed_constraintBoundary`.
   - Sharp nonemptiness and unboundedness under the exact non-vacuity regime hypotheses (for any
     $\alpha \neq 0$):
     - `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetA`: under `eulerChar S < 0`,
       `α ≠ 0`, `∀ i, Rbar i ≤ 0`, and `∃ i, Rbar i ≠ 0`.
     - `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetB`: under `[Nonempty V]`,
       `0 < eulerChar S`, `α ≠ 0`, and `∀ i, 0 < Rbar i`.
     - `Papers.arxiv_2110_12326.nonempty_and_not_isBounded_constraintSetC`: under `eulerChar S < 0`,
       `α ≠ 0`, `∀ i, Rbar i ≤ 0`, and `∃ i, Rbar i ≠ 0`.

---

### Note 3 — Theorem 4.1

1. **Source location**: `main.tex`, Section 4, Theorem 4.1
   (lines 757–761):
   > *"Let $A\subseteq \mathbb{R}^m$ be a closed set and $f: A\rightarrow \mathbb{R}$ be a continuous
   > function. If every unbounded sequence $\{u_n\}_{n\in \mathbb{N}}$ in $A$ has a subsequence
   > $\{x_{n_k}\}_{k\in \mathbb{N}}$ such that $\lim_{k\rightarrow +\infty} f(x_{n_k})=+\infty$,
   > then $f$ attains a minimum in $A$."*
2. **Mathematical explanation of the counterexample**: The statement omits the hypothesis
   $A \neq \emptyset$. Take $m = 2$, $A = \emptyset \subseteq \mathbb{R}^2$, and $f = 0$. Then $A$
   is closed in $\mathbb{R}^2$, $f$ is continuous on $A$, and every sequence $u: \mathbb{N} \to
   \mathbb{R}^2$ with $\forall n, u_n \in \emptyset$ vacuously admits a subsequence along which
   $f(u_{n_k}) \to +\infty$, yet there is no $x_0 \in A$ minimizing $f$ on $A$. (Even when $A$ is
   further assumed unbounded as in the paper's applications, nonemptiness follows from unboundedness,
   which is why Theorem 1.7 is unaffected once Note 2's nonemptiness in the compatible regimes is
   established.)
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2110_12326.not_exists_isMinOn_empty_counterexample`
     (`Papers/arxiv_2110_12326/ConstraintVariational.lean`): proves on `Fin 2 → ℝ`
     (`[Nontrivial (Fin 2 → ℝ)]`) with `A = (∅ : Set (Fin 2 → ℝ))` and `f = fun _ ↦ (0 : ℝ)` that
     `IsClosed A`, `ContinuousOn f A`, and the exact subsequential-coercivity hypothesis all hold,
     while `¬ ∃ x₀ ∈ A, IsMinOn f A x₀`.
4. **Sharp amended theorem**:
   - `Papers.arxiv_2110_12326.exists_isMinOn_of_subseq_tendsto_atTop`
     (`Papers/arxiv_2110_12326/ConstraintVariational.lean`): proves that for any proper pseudometric
     space `E` (`[PseudoMetricSpace E] [ProperSpace E]`, generalizing `ℝ^m`), closed **nonempty**
     subset `A : Set E` (`hne : A.Nonempty`), and continuous `f : E → ℝ` (`ContinuousOn f A`) whose
     unbounded sequences in `A` admit subsequences tending to `+∞`, there exists `x₀ ∈ A` such that
     `IsMinOn f A x₀`. Accompanied by the `[Nontrivial]` non-vacuity witness
     `Papers.arxiv_2110_12326.exists_isMinOn_quad_halfspace_fin_two`.

---

### Minor Harmless Notation Slips (No Theorem Repair Needed)

For completeness, `main.tex` also contains four minor typographical slips that do not require
repair hypotheses:

- **Lines 209 and 258–260**: write $\chi(M)$ instead of $\chi(S)$ for the Euler characteristic of
  the compact surface $S$.
- **Lines 475–479 (proof of Proposition 2.2)**: an intermediate cancellation line writes $3\ln R(t)$
  in place of the circumradius logarithm term that immediately cancels when differentiating.
- **Lines 519 and 529 (Section 2, Remark 3)**: write $h(u_i, u_j, u_j)$ for the three-argument
  building block $h(u_i, u_j, u_k)$ (`DiscreteConformal.bpsVertexScalingBlock`).
- **Line 758 (Theorem 4.1)**: writes $\{x_{n_k}\}_{k\in\mathbb{N}}$ for a
  subsequence of $\{u_n\}_{n\in\mathbb{N}}$.

## Source & Attribution

- **Title**: *Prescribing discrete Gaussian curvature on polyhedral surfaces*
- **Author(s)**: Xu Xu, Chao Zheng
- **Copyright**: Copyright © 2021 Xu Xu, Chao Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12326v1 (`arXiv:2110.12326v1`); Calc. Var. Partial Differential Equations 61 (2022), no. 3, Paper No. 80, 17 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system)
formalization of Xu and Zheng's discrete Kazdan–Warner theorem for prescribing combinatorial
$\alpha$-curvature $R_{\alpha, i}(d') = K_i(d') / L_i^\alpha$ ($L_i = e^{u_i}$) within a Gu–Luo–Sun–Wu
discrete conformal class $\mathcal{D}(d)$ on any compact, Hausdorff, connected marked polyhedral
surface $(S, V, d)$ admitting a geodesic triangulation.

General reusable prerequisites are provided in `PaperLib` under
`PaperLib.Geometry.DiscreteConformal` and `PaperLib.Geometry.Discrete.DiscreteConformal`:

- **Euclidean vertex-scaling triangles & Milnor–Lobachevsky energies**
  (`PaperLib/Geometry/DiscreteConformal/EuclideanTriangle.lean`, `EuclideanTriangleEnergy.lean`):
  contractibility and simple connectivity of $\Omega(\overline{l})$, cotangent angle-variation
  Jacobian, Luo and Bobenko–Pinkall–Springborn triangle potentials, Fréchet gradient $-\Theta$,
  uniform shift law $-\pi t$, and constant difference between BPS and Luo potentials.
- **Marked polyhedral surfaces, geodesic Delaunay triangulations & Kouřimská asymptotics**
  (`PaperLib/Geometry/DiscreteConformal/PolyhedralSurface.lean`, `EquilateralPolyhedralSurface.lean`,
  `PolyhedralSurfaceEnergy.lean`, `DelaunayAsymptotics.lean`): intrinsic marked Euclidean polyhedral
  metrics, orientation-preserving marked isometries, Delaunay triangulations, discrete Gauss–Bonnet,
  assembled cotangent surface Hessian, equilateral polyhedral surface models across
  $\chi \in \{2, 0, -2\}$, and Kouřimská's spoke-Laplacian Delaunay angle and face-energy
  asymptotics.
- **Gu–Luo–Sun–Wu discrete conformality & uniformization**
  (`PaperLib/Geometry/DiscreteConformal/DiscreteConformality.lean`,
  `PaperLib/Geometry/Discrete/DiscreteConformal/DiscreteUniformization.lean`,
  `PaperLib/Geometry/Discrete/DiscreteConformal/DiscreteUniformizationCorollaries.lean`):
  multi-step Delaunay discrete conformality (`DiscreteConformal.IsDiscreteConformal`), Penner
  positive-orthant polyhedral cones (`DiscreteConformal.IsPennerPolyhedralCone`), the Gu–Luo–Sun–Wu
  Euclidean discrete uniformization theorem (`PaperLib.DiscreteConformal.glsw_discrete_uniformization`,
  *Gu, Luo, Sun, Wu, J. Differential Geom.* **109** (2018), 223–256), its variational and
  scale-uniqueness corollaries (`PaperLib.DiscreteConformal.glsw_discrete_uniformization_variational`),
  and global Kouřimská subsequence energy decomposition and curvature realization
  (`PaperLib.DiscreteConformal.subsequence_kourimska_energy_decomposition`,
  `PaperLib.DiscreteConformal.exists_vertexCurvature_eq_of_kourimska`).

Paper-specific definitions, variational constraint reductions, coercivity arguments, formalization
notes counterexamples, and all four regimes of Theorem 1.7 live in four modules under
`namespace Papers.arxiv_2110_12326`:

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_2110_12326/AlphaCurvature.lean` | 737 | Secs. 1–2 & Sec. 3 eqs. (15)–(17): Theorem 1.4, `alphaCurvature`, scaling/Gauss–Bonnet/Kazdan–Warner sign laws, BPS surface energy, Note 1 refutation & repair, `constraintSetA`/`B`/`C`, `[Nontrivial]` witnesses |
| `Papers/arxiv_2110_12326/ConstraintVariational.lean` | 1010 | Sec. 3 & Sec. 4.1: `constraintBoundary`, Prop. 3.1 closedness + Note 2 counterexamples & sharp unboundedness, Lemma 3.2, Lagrange multiplier & Theorem 3.3 retraction criticality, Note 3 counterexample & repaired `ProperSpace` Theorem 4.1 |
| `Papers/arxiv_2110_12326/AsymptoticCoercivity.lean` | 1019 | Sec. 4.2 & Sec. 1 Rem. 2: `SatisfiesKourimskaConvention`, Lemmas 4.4–4.5, Theorem 4.2 asymptotic coercivity on $\mathcal{A}, \mathcal{B}, \mathcal{C}$, and $\alpha \overline{R} \le 0$ uniqueness |
| `Papers/arxiv_2110_12326/MainTheorem.lean` | 853 | Canonical `glswMetricAt` & `glswEnergy` API, variational engine `exists_alphaCurvature_of_pennerCover`, full Theorem 1.7 Cases (1)–(4), constant $\alpha$-curvature, and `[Nontrivial]` multi-vertex witnesses |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declarations | Module |
|:--- |:--- |:--- |
| Sec. 1.2 prose & Eq. (1) (polyhedral surface & curvature $K_i$) | `DiscreteConformal.PolyhedralMetric`, `DiscreteConformal.GeodesicTriangulation.vertexCurvature` | `PaperLib.Geometry.DiscreteConformal.PolyhedralSurface` |
| Eq. (2) ($\sum K_i = 2\pi\chi(S)$) | `DiscreteConformal.GeodesicTriangulation.sum_vertexCurvature_eq_two_pi_mul_eulerChar`, `DiscreteConformal.GeodesicTriangulation.sum_scaledCurvature_eq_two_pi_mul_eulerChar` | `PaperLib.Geometry.DiscreteConformal.PolyhedralSurfaceEnergy` |
| Defs. 1.2–1.3 | `DiscreteConformal.IsDelaunayVertexStep`, `DiscreteConformal.IsDiscreteConformal` | `PaperLib.Geometry.DiscreteConformal.DiscreteConformality` |
| Thm. 1.4 | `Papers.arxiv_2110_12326.exists_isDiscreteConformal_prescribed_gaussianCurvature`, `Papers.arxiv_2110_12326.exists_glswMetricAt_vertexCurvature`, `Papers.arxiv_2110_12326.eq_add_const_of_glswMetricAt_vertexCurvature_eq` | `AlphaCurvature.lean`, `MainTheorem.lean` |
| Def. 1.5 & Rem. 1 | `Papers.arxiv_2110_12326.alphaCurvature`, `alphaCurvature_scale`, `alphaCurvature_add_log`, `alphaCurvature_scale_add_log`, `alphaCurvature_one_add_log` | `AlphaCurvature.lean` |
| Sec. 1.2 inline $\alpha$-Gauss–Bonnet, Eq. (3) & Kazdan–Warner `(a)`–`(c)` | `Papers.arxiv_2110_12326.sum_alphaCurvature_mul_exp`, `sum_prescribed_alphaCurvature_mul_exp`, `kazdanWarner_sign_pos_of_eulerChar_pos`, `kazdanWarner_sign_change_of_eulerChar_zero`, `kazdanWarner_sign_neg_of_eulerChar_neg` | `AlphaCurvature.lean` |
| Thm. 1.7 (Cases (1)–(4)) | `Papers.arxiv_2110_12326.exists_alphaCurvature_of_pennerCover` (standard Lean axioms only), `existsUnique_alphaCurvature_pos_eulerChar`, `isMarkedIsometric_of_alphaCurvature_pos_eulerChar`, `exists_alphaCurvature_neg_eulerChar`, `existsUnique_alphaCurvature_neg_eulerChar_of_pos`, `exists_alphaCurvature_zero_eulerChar`, `exists_alphaCurvature_zero_alpha`, `exists_prescribed_alphaCurvature_main_theorem`, `exists_isDiscreteConformal_prescribed_alphaCurvature` | `MainTheorem.lean` |
| Sec. 1 Rem. 2 (constant $\overline{R}$ & $\alpha\overline{R} \le 0$ uniqueness) | `Papers.arxiv_2110_12326.exists_constant_alphaCurvature`, `eq_add_const_of_alphaCurvature_eq_of_nonpos`, `eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg`, `isMarkedIsometric_scale_of_alphaCurvature_eq_of_nonpos`, `isMarkedIsometric_of_alphaCurvature_eq_of_nonpos_of_exists_neg`, `glsw_alphaCurvature_uniqueness` | `AsymptoticCoercivity.lean`, `MainTheorem.lean` |
| Lem. 2.1 & Prop. 2.2 | `DiscreteConformal.simplyConnectedSpace_vertexScalingAdmissible`, `euclidTriJacobian_isSymm`, `euclidTriJacobian_posSemidef`, `hasFDerivAt_luoTriangleEnergy`, `luoTriangleEnergy_add_const`, `luoTriangleEnergy_eq_neg_integral_along_path` | `PaperLib.Geometry.DiscreteConformal.EuclideanTriangle`, `EuclideanTriangleEnergy` |
| Eq. (8) & Sec. 2 Rem. 3 (BPS vs. Luo energy) | `Papers.arxiv_2110_12326.bpsFaceEnergy`, `bpsSurfaceEnergy`, `bpsSurfaceEnergy_sub_luoSurfaceEnergy_eq_const`, `hasFDerivAt_bpsSurfaceEnergy`, `bpsSurfaceEnergy_add_const` | `AlphaCurvature.lean` |
| Thms. 2.3–2.5, Rem. 5 & Eq. (14) | `PaperLib.DiscreteConformal.glsw_discrete_uniformization`, `PaperLib.DiscreteConformal.glsw_discrete_uniformization_variational`, `Papers.arxiv_2110_12326.erratum_glsw_cell_not_compact_polytope`, `isPennerPolyhedralCone_not_compact_polytope`, `isPennerPolyhedralCone_univ_fin2_not_compact_polytope`, `glsw_cell_not_compact_polytope_of_surface`, `tetra_glsw_cell_not_compact_polytope_counterexample`, `glswMetricAt`, `glswEnergy`, `contDiff_glswEnergy`, `strictConvexOn_glswEnergy`, `hasFDerivAt_glswEnergy`, `glswEnergy_add_const` | `PaperLib.Geometry.Discrete.DiscreteConformal.DiscreteUniformization`, `AlphaCurvature.lean`, `MainTheorem.lean` |
| Eqs. (15)–(17) & Prop. 3.1 | `Papers.arxiv_2110_12326.constraintSetA`, `constraintSetB`, `constraintSetC`, `constraintBoundary`, `isClosed_constraintSetA`/`B`/`C`, `isBounded_constraintSetA_tetra_counterexample`, `isBounded_constraintSetB_genusTwo_counterexample`, `isBounded_constraintSetC_tetra_counterexample`, `nonempty_and_not_isBounded_constraintSetA`/`B`/`C` | `AlphaCurvature.lean`, `ConstraintVariational.lean` |
| Lem. 3.2, Lagrange claim & Thm. 3.3 | `Papers.arxiv_2110_12326.mem_constraintBoundary_of_isMinOn_constraintSetA`/`B`/`C`, `lagrange_multiplier_eq_neg_inv`, `exists_lagrange_multiplier_iff_realize`, `realize_of_isMinOn_constraintSetA`/`B`/`C`, `alphaCurvature_eq_of_isMinOn_constraintSetA`/`B`/`C`, `glsw_inequality_constraints_theorem` | `ConstraintVariational.lean` |
| Thm. 4.1 | `Papers.arxiv_2110_12326.not_exists_isMinOn_empty_counterexample`, `exists_isMinOn_of_subseq_tendsto_atTop`, `exists_isMinOn_quad_halfspace_fin_two` | `ConstraintVariational.lean` |
| Conv. 4.3, Lems. 4.4–4.5 & Thm. 4.2 | `Papers.arxiv_2110_12326.SatisfiesKourimskaConvention`, `subsequence_satisfiesKourimskaConvention_of_not_isBounded`, `kourimska_triangle_two_convergent`, `kourimska_energy_decomposition`, `tendsto_energy_atTop_of_convention_constraintSetA`/`B`/`C`, `exists_subseq_energy_tendsto_atTop_constraintSetA`/`B`/`C`, `exists_subseq_energy_tendsto_atTop_of_pennerCover`, `glsw_exists_subseq_energy_tendsto_atTop` | `AsymptoticCoercivity.lean` |
