# A Characterization of Centrally Symmetric Convex Bodies in Terms of Visual Cones

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. Morales-Amaya, J. Jerónimo-Castro, and D. J. Verdusco-Hernández,
*A characterization of centrally symmetric convex bodies in terms of visual cones*
(`arXiv:2108.01732v1`, `conos_simetricos.tex`).

## Source & Attribution

- **Title**: *A characterization of centrally symmetric convex bodies in terms of visual cones*
- **Author(s)**: E. Morales-Amaya, J. Jerónimo-Castro, D. J. Verdusco-Hernández
- **Copyright**: Copyright © 2021 E. Morales-Amaya, J. Jerónimo-Castro, D. J. Verdusco-Hernández
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01732 (`arXiv:2108.01732v1`); DOI:
  https://doi.org/10.1515/advgeom-2022-0006; De Gruyter
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint, translating statements
  and proofs into Lean 4 and incorporating the explicit repairs and counterexamples documented
  under `## Formalization Notes` below. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Scope & Overview

All formalizations in `Papers.arxiv_2108_01732` and its supporting library module
`PaperLib.Geometry.Convex.InverseHomothety` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external
megatheorems.

- **Main Theorem (`Theorem 1`, ``, Eq. ``)**: Formalized under the
  distinct-partner condition $y \ne x$ in `theorem_one_areConcentricSymmetric` and as an exact
  characterization in `theorem_one_iff_areConcentricSymmetric`: for a strictly convex body
  $K \subset \mathbb{R}^n$ ($n \ge 3$) lying in the Jordan–Brouwer interior
  `TauCeti.filledHull L \ L` of an embedded $(n - 1)$-sphere $L$, every $x \in L$ admits a
  distinct $y \in L$ and translation vector $p$ with $C_y = p + C_x$ if and only if $K$ and $L$
  are concentric and centrally symmetric.
- **Conjecture 1 (`conos_simetricos.tex:240`)**: Formalized as the open predicate
  `Convex.ParallelSupportSectionHomothetyConjecture` in
  `PaperLib/Geometry/Convex/InverseHomothety.lean`. Its necessity direction
  (`conjecture_one_necessary_of_areConcentricSymmetric`) and joint non-vacuity on concentric
  centrally symmetric Euclidean bodies (`conjecture_one_joint_nonvacuous_euclidean`) are proved;
  the full sufficiency conjecture remains open in the literature and is not assumed in the proof
  of Theorem 1.
- **Dimension sharpness & non-smooth intended domain**: `remark_two_planar_orthoptic_counterexample`
  constructs an asymmetric strictly convex planar body $K \subset \mathbb{R}^2$ and its
  $\pi/2$-orthoptic curve $L$ where all support double-cones are pairwise congruent and every
  point has a distinct translated partner yet $K$ is not centrally symmetric;
  `joint_nonvacuous_nonSmooth_lens_3d` shows that all hypotheses and conclusions of Theorem 1 hold
  jointly for the non-smooth strictly convex 3D lens `lensBody3D` enclosed by `Metric.sphere 0 3`.
- **Formalization scope & repairs**: Six literal statement or proof-step issues in
  `arXiv:2108.01732v1` (the tacit distinctness $y \ne x$ in Theorem 1 and Lemma 2, the opposite
  parallel-hyperplane condition $\Gamma_i \ne \Pi_i$ in Lemma 3, the double-cone full-line
  condition in Lemma 4, and the ridge-point and disjoint-segment steps in the proofs of Lemmas 7
  and 8) are repaired in the main proofs and documented with compiling standard-Lean-axiom
  counterexamples under `## Formalization Notes` below.

## Formalization Notes

Every item below compares the compiled LaTeX source (`conos_simetricos.tex`,
`arXiv:2108.01732v1`) with its Lean 4 formalization and links a compiling standard-Lean-axioms
counterexample to the proved repair.

### 1. Theorem 1 requires distinctness $y \ne x$ (`conos_simetricos.tex:132–138`)

- **Compiled source**: Theorem 1 (``, Eq. ``,
  `conos_simetricos.tex:132–138`, `arXiv:2108.01732v1`; also abstract lines 98 and 128).
- **Observation**: The literal statement asks only that for each $x \in L$ there exist $y \in L$ and
  $p \in \mathbb{R}^n$ with $C_y = p + C_x$, without explicitly stating $y \ne x$ (equivalently
  $p \ne 0$). Without $y \ne x$, every strictly convex body $K$ enclosed by an embedded sphere $L$
  satisfies the condition trivially via $y = x$ and $p = 0$.
- **Lean counterexample**: `Papers.arxiv_2108_01732.not_unrepaired_theorem_one`
  (`Papers/arxiv_2108_01732/MainTheorem.lean`), using the non-symmetric strictly convex body
  $K = \overline{B}_2(0) \cap \overline{B}_3((2, 0, 0)) \subset \mathbb{R}^3$ enclosed by
  $L = 3\mathbb{S}^2$.
- **Proved repair**: `Papers.arxiv_2108_01732.theorem_one_areConcentricSymmetric` and
  `Papers.arxiv_2108_01732.theorem_one_iff_areConcentricSymmetric`
  (`Papers/arxiv_2108_01732/MainTheorem.lean`), including `y ≠ x`.

### 2. Lemma 2 requires distinctness $y \ne x$ (`conos_simetricos.tex:153–159`)

- **Compiled source**: Lemma 2 (``, Eq. ``,
  `conos_simetricos.tex:153–159`, `arXiv:2108.01732v1`).
- **Observation**: Lemma 2 states that $\Lambda = C_x \cap C_y$ is an embedded $(n - 2)$-sphere
  whenever $y \in L$ satisfies (\ref{apretada}), without explicitly stating $y \ne x$. For $y = x$
  and $p = 0$, the intersection $C_x \cap C_y = C_x$ is an unbounded double cone rather than a
  compact embedded $(n - 2)$-sphere.
- **Lean counterexample**: `Papers.arxiv_2108_01732.not_unrepaired_lemma_two`
  (`Papers/arxiv_2108_01732/GrazeRigidity.lean`), using $K = \overline{B}_1(0) \subset
  \mathbb{R}^3$, $L = 2\mathbb{S}^2$, $x = y = (2, 0, 0)$, and $p = 0$.
- **Proved repair**: `Papers.arxiv_2108_01732.lemma_two_cone_inter_embedded_sphere`
  (`Papers/arxiv_2108_01732/GrazeRigidity.lean`), including `y ≠ x`.

### 3. Lemma 3 requires opposite parallel hyperplanes $\Gamma_i \ne \Pi_i$ (`conos_simetricos.tex:166–206`)

- **Compiled source**: Lemma 3 (``, `conos_simetricos.tex:166–206`,
  `arXiv:2108.01732v1`).
- **Observations**:
  1. The statement assumes only that each supporting hyperplane $\Gamma_i$ ($i = 1, 2$) is parallel
     to $\Pi_i$, omitting $\Gamma_i \ne \Pi_i$ (that $\Gamma_i$ is the opposite parallel
     supporting hyperplane). If $\Gamma_1 = \Pi_1$ and $\Gamma_2 \ne \Pi_2$, then $l_1 = k_1$
     while $l_2 \ne k_2$, so $[k_1, k_2]$ and $[l_1, l_2]$ are generally not parallel.
  2. At `conos_simetricos.tex:167`, the statement asks that $\Pi_1 \cap \Pi_2$ not be a supporting
     $(n - 2)$-plane of $L$, whereas line 177 selects a second point $\bar{x} \in \Pi_1 \cap \Pi_2
     \cap L$ with $\bar{x} \ne x$ (which holds whenever $\Pi_1 \cap \Pi_2$ meets the enclosure
     $\mathrm{filledHull}(L) \setminus L$).
  3. At `conos_simetricos.tex:199–205`, the translation vector $q$ appears in
     $[q + \mathrm{aff}\{x, k_1, k_2\}] \cap [q + \mathrm{aff}\{\bar{x}, k_1, k_2\}]$ where the
     first term should carry $p$ from (\ref{vivaldi}).
- **Lean counterexample**: `Papers.arxiv_2108_01732.not_unrepaired_lemma_three`
  (`Papers/arxiv_2108_01732/ParallelChordLemma.lean`), taking $K = \overline{B}_1(0) \subset
  \mathbb{R}^3$, $L = 2\mathbb{S}^2$, distinct planes $P_1 \ne P_2$ whose intersection passes
  through $\mathrm{filledHull}(L) \setminus L$ and meets $L$ at two distinct points $x, \bar{x}$,
  with $G_1 = P_1$ and $G_2 \ne P_2$.
- **Proved repair**: `Papers.arxiv_2108_01732.lemma_three_parallel_chords_of_second_point` and
  `Papers.arxiv_2108_01732.lemma_three_parallel_chords_of_inter_enclosure`
  (`Papers/arxiv_2108_01732/ParallelChordLemma.lean`), requiring `G₁ ≠ P₁`, `G₂ ≠ P₂`, and either
  a second point `xbar ∈ P₁ ∩ P₂` or nonempty intersection with `filledHull L \ L`, proved directly
  via opposite-nappe contact scaling.

### 4. Lemma 4 requires the double-cone full-line condition on $\mathrm{bd}\,C$ (`conos_simetricos.tex:209–216`)

- **Compiled source**: Lemma 4 (``, Eq. ``, `conos_simetricos.tex:209–216`,
  `arXiv:2108.01732v1`).
- **Observation**: Lemma 4 states its hypotheses for a "convex cone $C \subset \mathbb{R}^n$ with
  apex at the origin $O$" rather than explicitly stating the double-cone full-line condition
  $\mathrm{lin}\{u\} \subset \mathrm{bd}\,C$ (consistent with line 106, where double cones are
  abbreviated as "cones", and Lemma 5 where Lemma 4 is applied to a support double-cone). For a
  pointed single-nappe convex cone $C$, no unit vector $u \in \mathbb{S}^{n-1}$ satisfies
  $\mathrm{lin}\{u\} \subset \mathrm{bd}\,C$, so the generator-uniqueness and parallel-chord
  hypotheses hold vacuously for non-homothetic embedded $(n - 2)$-spheres $\Delta_1, \Delta_2
  \subset \mathrm{bd}\,C$.
- **Lean counterexample**: `Papers.arxiv_2108_01732.not_unrepaired_lemma_four`
  (`Papers/arxiv_2108_01732/ChordHomothety.lean`), taking the pointed single-nappe convex cone
  $C = \{z \in \mathbb{R}^3 \mid \sqrt{z_0^2 + z_1^2} \le z_2\}$ and two non-homothetic embedded
  circles $\Delta_1, \Delta_2 \subset \mathrm{bd}\,C$.
- **Proved repair**: `Papers.arxiv_2108_01732.exists_smul_eq_of_parallel_chords`
  (`Papers/arxiv_2108_01732/ChordHomothety.lean`), assuming every boundary generator line lies in
  $\mathrm{bd}\,C$ (without requiring $C$ to be convex) and concluding $\Delta_2 = r \cdot \Delta_1$
  for some $r \ne 0$.

### 5. Lemma 7 proof step on non-smooth strictly convex bodies (`conos_simetricos.tex:253–257`)

- **Compiled source**: Lemma 7 (``, `conos_simetricos.tex:253–257`,
  `arXiv:2108.01732v1`).
- **Observations**:
  1. As in Theorem 1 and Lemma 2, the statement assumes $y \ne x$ and $\bar{y} \ne \bar{x}$ tacitly.
  2. The proof at `conos_simetricos.tex:257` infers from $\Omega_x \cap \Omega_{\bar{x}}$ having
     more than one point ($k_1 \ne k_2$) that there exist supporting hyperplanes $\Pi_1, \Pi_2$ of
     $K$ through $k_1, k_2$ containing both $x$ and $\bar{x}$. For non-smooth strictly convex bodies
     with ridge points on $\mathrm{bd}\,K$, supporting hyperplanes at $k_1, k_2$ need not be
     unique, so $x$ and $\bar{x}$ can share two distinct graze points while admitting no common
     supporting hyperplane of $K$.
- **Lean counterexample**:
  `Papers.arxiv_2108_01732.not_common_supportingHyperplane_of_nontrivial_graze_inter`
  (`Papers/arxiv_2108_01732/GrazeCounterexamples.lean`), using the non-smooth strictly convex 3D
  lens `lensBody3D` enclosed by $L = 3\mathbb{S}^2$ (which satisfies all hypotheses of Theorem 1
  and unit-ratio graze inverse homothety at $x$): $x = (1, 0, \sqrt{8})$ and
  $\bar{x} = (1, 0, -\sqrt{8})$ share the two ridge graze points $(\sqrt{2}, \pm 1, 0)$, yet their
  midpoint $(1, 0, 0)$ lies in $\mathrm{int}(\mathtt{lensBody3D})$, ruling out any supporting
  hyperplane of `lensBody3D` containing both $x$ and $\bar{x}$.
- **Proved repair**: `Papers.arxiv_2108_01732.lemma_seven_common_hyperplanes` and
  `Papers.arxiv_2108_01732.lemma_seven_of_disjoint_affineSpan`
  (`Papers/arxiv_2108_01732/MainTheorem.lean`), assuming common supporting hyperplanes directly or
  deriving them when the affine line $\mathrm{aff}\{x, \bar{x}\}$ is disjoint from $K$ via
  `exists_two_graze_of_disjoint_affineSpan_pair`.

### 6. Lemma 8 proof step on non-convex enclosing spheres (`conos_simetricos.tex:261–267`)

- **Compiled source**: Lemma 8 (``, `conos_simetricos.tex:261–267`,
  `arXiv:2108.01732v1`).
- **Observation**: The statement `unitRatioLocus K L = L` holds in full generality (with $y \ne x$),
  and is proved unconditionally in `lemma_eight_unitRatioLocus_eq`. However, the source proof at
  `conos_simetricos.tex:267` defines $L_u = \{z \in L \mid [u, z] \cap K = \emptyset\}$ and claims
  that any $a \in L_u \setminus \{u\}$ satisfies $\Omega_a \cap \Omega_u \ne \emptyset$. Because
  $L$ is only a topological sphere embedding rather than a convex surface, $[u, a] \cap K =
  \emptyset$ does not imply $\mathrm{aff}\{u, a\} \cap K = \emptyset$; the line through $u$ and
  $a$ can still pierce $\mathrm{int}\,K$, leaving $\Omega_a$ and $\Omega_u$ disjoint.
- **Lean counterexample**: `Papers.arxiv_2108_01732.not_graze_inter_nonempty_of_disjoint_segment`
  (`Papers/arxiv_2108_01732/GrazeCounterexamples.lean`), taking $K = \overline{B}_1(0) \subset
  \mathbb{R}^3$ and a centrally symmetric star-shaped embedded $2$-sphere $L$ enclosing $K$
  (satisfying the standing opposite-cone hypothesis of Theorem 1), with distinct points
  $u = (0, 0, 2) \in \mathtt{unitRatioLocus}\;K\;L$ and
  $a = (\frac{11}{40}, 0, \frac{11\sqrt{15}}{40}) \in L$ satisfying $[u, a] \cap K = \emptyset$
  yet $\Omega_a \cap \Omega_u = \emptyset$.
- **Proved repair**: `Papers.arxiv_2108_01732.lemma_eight_unitRatioLocus_eq`
  (`Papers/arxiv_2108_01732/MainTheorem.lean`), using a point $a \in L$ produced by
  `exists_mem_ne_disjoint_affineSpan_of_enclosure` whose secant line $\mathrm{aff}\{u, a\}$ is
  disjoint from $K$, and propagating openness on $L$ along the open neighborhood
  $\{w \in L \mid w \ne a \land \mathrm{Disjoint}(\mathrm{aff}\{a, w\})\,K\}$.

## Module Map

- **`Papers/arxiv_2108_01732.lean`**: Umbrella module re-exporting all ten submodules below.
- **`Papers/arxiv_2108_01732/ChordHomothety.lean`**: `IsEmbeddedSphereOfDim` API, Lemma 1
  (``), Lemma 4 (``, repaired as `exists_smul_eq_of_parallel_chords`),
  `not_unrepaired_lemma_four`, and Conjecture 1 necessity and non-vacuity.
- **`Papers/arxiv_2108_01732/EnclosureSupport.lean`**: Jordan–Brouwer enclosure
  `TauCeti.filledHull L \ L` API, `IsStrictlyConvexBody`, and existence of supporting hyperplanes
  through exterior rays and disjoint affine lines.
- **`Papers/arxiv_2108_01732/SupportDoubleCone.lean`**: `forwardVisualCone`, `solidDoubleCone`,
  `supportDoubleCone`, `graze`, translation/reflection equivariance, conical apex uniqueness
  (`eq_sub_of_supportDoubleCone_eq_vadd`), cone injectivity, and opposite-nappe separation.
- **`Papers/arxiv_2108_01732/SupportContact.lean`**: Continuous support contact point map
  `contactPoint`, local hyperplane-intersection proximity bound, disjoint secants, and pairs of
  common grazing contact points.
- **`Papers/arxiv_2108_01732/PlanarCounterexample.lean`**: Remark 2 planar orthoptic
  counterexample (`remark_two_planar_orthoptic_counterexample`, $n = 2$) and non-smooth 3D lens
  witness (`lensBody3D`, `joint_nonvacuous_nonSmooth_lens_3d`).
- **`Papers/arxiv_2108_01732/ConeHomeomorph.lean`**: `dualVisualCone`, sphere section
  homeomorphisms for pointed closed convex cones, and opposite-nappe normal duality.
- **`Papers/arxiv_2108_01732/GrazeRigidity.lean`**: Sphere homeomorphism of `graze K x`,
  repaired Lemma 2 (``, Eq. ``), `not_unrepaired_lemma_two`, partner
  continuity, and continuity of `Metric.diam (graze K x)` along $L$.
- **`Papers/arxiv_2108_01732/ParallelChordLemma.lean`**: Repaired Lemma 3 (``),
  `not_unrepaired_lemma_three`, Lemma 5 (``), and Remark 1 deduction on parallel
  supporting hyperplane sections.
- **`Papers/arxiv_2108_01732/MainTheorem.lean`**: Lemma 6 (``, Eq.
  ``), Lemma 7 (``), `unitRatioLocus` ($N$), Appendix existence
  (`exists_mem_unitRatioLocus_of_appendix`, ``–``), Lemma 8
  (``), Theorem 1 (``, Eq. ``), biconditional
  characterization, and `not_unrepaired_theorem_one`.
- **`Papers/arxiv_2108_01732/GrazeCounterexamples.lean`**: Proof-step counterexamples
  `not_common_supportingHyperplane_of_nontrivial_graze_inter` (Lemma 7 proof) and
  `not_graze_inter_nonempty_of_disjoint_segment` (Lemma 8 proof).

### Upstream Reusable Carrier Library

- **`PaperLib/Geometry/Convex/InverseHomothety.lean`**: General definitions and API for
  `Convex.IsSymmetricAbout`, `Convex.AreConcentricSymmetric`, `Convex.IsInverseHomotheticWith`,
  `Convex.IsInverseHomotheticSet`, `Convex.ParallelSupportSectionHomothetyConjecture`, and
  concentric-symmetry necessity.
