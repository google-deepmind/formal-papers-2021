# Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Aryaman Gupta and Simon Rubinstein-Salzedo,
*Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$* (`arXiv:2102.03953v1`, 2021-02-07).

## Scope & Verification

Every original definition, construction, intermediate lemma, and theorem proved in the compiled
source (`main.tex`, `arXiv:2102.03953v1`) is formalized and verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external
axioms or `sorry`s.

- **Background literature citations**: Theorems `` (Nielsen 1992) and ``
  (Meyerson 1980) appear in Section 1 strictly as historical motivation and are not used in any
  proof in the paper; accordingly, they are not separately formalized here.
- **Source discrepancies & repairs**: Three localized statement/proof-step discrepancies in
  `arXiv:2102.03953v1` (Lemma `` for obtuse angles, Definition 5.1's vector
  normalization, and the `s₂ ∈ (0, ε)` branch choice in the proof of Lemma ``)
  are documented in `## Formalization Notes`, accompanied by compiling counterexamples in
  `ErrataSection4.lean` and `Errata.lean` and adjusted formulations establishing the paper's main theorems
  (``, ``, ``) in full generality.

## Canonical Carriers

All definitions and theorems are stated strictly inside `namespace Papers.arxiv_2102_03953` on
shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Ambient Euclidean space: `EuclideanSpace ℝ (Fin n)`
- Jordan curves: `TauCeti.IsJordanCurve` (`TauCeti.Topology.JordanCurve.Interval`)
- Triangles and similarity: `Affine.Triangle` (`Mathlib.Geometry.Euclidean.Triangle`),
  `Affine.Simplex.Equilateral` (`Mathlib.Analysis.Normed.Affine.Simplex`),
  `EuclideanGeometry.modelEquilateralTriangle`
  (`PaperLib.Geometry.Euclidean.EquilateralTriangle`),
  `Similar` (`Mathlib.Topology.MetricSpace.Similarity`)
- Rotations and Householder frames: `Matrix.specialOrthogonalGroup (Fin n) ℝ`,
  `Matrix.householder` (`PaperLib.NumericalAnalysis.LinearAlgebra.Householder`)
- Unoriented angles: `EuclideanGeometry.angle` (`∠`) and `InnerProductGeometry.angle`
- Winding numbers and circle degree: `Circle.angleChange` and `Circle.degree`
  (`TauCeti.Topology.Circle.Degree`)

## Module Map

| Module | Paper Coverage | Key Declarations (`Papers.arxiv_2102_03953.*`) |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2102_03953/Basic.lean) | §1 notation, §4 Lemmas ``, ``, maps `P` and `a_n` | `cyclicArc`, `two_le_of_jordanParam`, `lastCoord`, `compressMap`, `thetaLimsup`, `thetaPrimeLiminf`, `exists_eps_thetaSup_lt_lt_thetaPrimeInf`, `exists_pos_le_norm_sub_of_disjoint_isCompact` |
| [`TriangleLocus.lean`](Papers/arxiv_2102_03953/TriangleLocus.lean) | §1 `tri(o, p)`, §4 interior/exterior, winding number `η_p` | `triLocus`, `triSphere`, `triHyperplane`, `triInterior`, `triExterior`, `similar_of_mem_triLocus`, `windingNumberAt`, `not_freeHomotopic_const_of_windingNumberAt_ne_zero` |
| [`LocallyMonotone.lean`](Papers/arxiv_2102_03953/LocallyMonotone.lean) | §5 Definition 5.1 (repaired), `C¹` sufficiency, 2D/3D curves | `axisProj`, `IsStronglyLocallyMonotoneAt`, `IsStronglyLocallyMonotoneCurveAt`, `isStronglyLocallyMonotoneAt_of_contDiffAt`, `unitCircleParam`, `twistedCircle3D`, `affineSpan_range_twistedCircle3D` |
| [`FrameHomotopy.lean`](Papers/arxiv_2102_03953/FrameHomotopy.lean) | §2 (`S^{n-2}_can`, `I_t`, Lemma ``), §3 (Lemma ``) | `canonicalSphere`, `canonicalSphereCompl`, `exists_continuousOn_SO_lift_Ioo`, `scaledIsometry`, `compressMap_scaledIsometry_eq`, `homotopic_transformedLoop`, `exists_transformedLoop_nullhomotopic` |
| [`CompressedWinding.lean`](Papers/arxiv_2102_03953/CompressedWinding.lean) | §4 Lemmas ``–`` and Lemma `` | `exists_dmin_closedBall_inter_subset_cyclicArc`, `exists_t2_triSphere_subset_sphere`, `triInterior_subset_closedBall`, `inter_triHyperplane_subset_triExterior`, `compressMap_scaledIsometry_eps_second_pos_of_le_pi_div_two`, `compressMap_scaledIsometry_eps_pos_or_gt_one`, `windingNumberAt_compressedNearArc_neg`, `windingNumberAt_compressedFarArc_neg`, `not_freeHomotopic_const_compress_transformedLoop`, `exists_transformedLoop_not_nullhomotopic` |
| [`InscribedTriangle.lean`](Papers/arxiv_2102_03953/InscribedTriangle.lean) | §1/§4 Theorem ``, Theorem ``, 2D/3D/corner witnesses | `exists_mem_triSphere_of_angle_between`, `exists_inscribed_similar_triangle`, `exists_inscribed_similar_points`, `exists_inscribed_similar_triangle_of_exists_vertex`, `thetaLimsup_eq_zero_of_hasDerivAt`, `thetaPrimeLiminf_eq_pi_of_hasDerivAt`, `exists_inscribed_similar_triangle_of_hasDerivAt`, `IsDifferentiableCurveAt.exists_inscribed_similar_triangle`, `exists_inscribed_similar_triangle_unitCircle`, `exists_inscribed_similar_triangle_twistedCircle3D`, `exists_inscribed_obtuseTriangle_obtuseCornerParam` |
| [`Equilateral.lean`](Papers/arxiv_2102_03953/Equilateral.lean) | §5 ratio paths/loops, Lemmas ``–``, Theorem `` | `ratioPath`, `ratioLoop`, `homotopic_ratioPath`, `nullhomotopic_ratioLoop`, `exists_ratioPath_first_nonpos`, `exists_ratioPath_disjoint_negQuadrant`, `not_nullhomotopic_ratioLoop`, `exists_inscribed_equilateral_of_stronglyLocallyMonotone`, `IsStronglyLocallyMonotoneCurveAt.exists_inscribed_equilateral`, `exists_inscribed_equilateral_unitCircle`, `exists_inscribed_equilateral_twistedCircle3D` |
| [`Errata.lean`](Papers/arxiv_2102_03953/Errata.lean) | §5 formalization notes counterexamples (Definition 5.1 & Lemma `` branch) | `literalAxisProj`, `coneTriangleParam`, `isLiterallyStronglyLocallyMonotoneAt_coneTriangleParam`, `not_exists_inscribed_equilateral_coneTriangleParam`, `not_isLiterallyStronglyLocallyMonotoneAt_unitCircleParam`, `exists_s2_in_Ioo_eps_refuting_lemma_positivequads_branch` |
| [`ErrataSection4.lean`](Papers/arxiv_2102_03953/ErrataSection4.lean) | §4 formalization note counterexample (Lemma `` for obtuse vertex angles) | `obtuseCornerParam`, `isJordanCurve_obtuseCornerParam`, `obtuseCornerParam_compressMap_eq`, `lemma_above_obtuse_counterexample` |

The top-level umbrella module is [`Papers/arxiv_2102_03953.lean`](Papers/arxiv_2102_03953/).

## Formalization Notes

The notes below record three statement or proof-step discrepancies identified in the compiled LaTeX
source (`main.tex`, `arXiv:2102.03953v1`, 2021-02-07) of Aryaman
Gupta and Simon Rubinstein-Salzedo, *Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$*,
together with compiling counterexamples and adjusted formulations verified under standard Lean axioms.

---

### 1. Section 4, Lemma `` (`main.tex`, lines 356–362): obtuse vertex angles

#### Compiled statement and proof step

Lemma `` states:

> $a_{2} \circ P \circ \gamma'_{t_{2}}(\varepsilon) > 0$.

Its proof argues that if $a_{2} \circ P \circ \gamma'_{t_{2}}(\varepsilon) \leq 0$, then
$\|o - \gamma'_{t_{2}}(\varepsilon)\| < \|o - u\|$, forcing $\gamma(\varepsilon)$ into the
interior of $B(o, d_{\min})$ and contradicting Lemma ``.

#### Note

Under the cylindrical compression formula (`compressMap_scaledIsometry_eq` in `FrameHomotopy.lean`),

$$a_{2}\bigl(P(I_{t_{2}}(x))\bigr) = \frac{\|x - o\|\cos\angle(\gamma(t_{2}), o, x) - d_{\min}\cos\theta_{v}}{d_{\min}\sin\theta_{v}}.$$

When $\theta_{v} \in (0, \pi/2]$ (acute or right triangles), $\cos\theta_{v} \geq 0$ and
$0 \leq \alpha = \angle(\gamma(t_{2}), o, \gamma(\varepsilon)) < \theta_{v}$ imply
$\cos\alpha > \cos\theta_{v} \geq 0$, so $\|x - o\| > d_{\min}$ forces
$a_{2}(P(I_{t_{2}}(\gamma(\varepsilon)))) > 0$ verbatim.

When $\theta_{v} \in (\pi/2, \pi)$ (obtuse triangles), however, the angle
$\alpha = \angle(\gamma(t_{2}), o, \gamma(\varepsilon))$ can lie in $(\pi/2, \theta_{v})$, where
$\cos\alpha < 0$. Then increasing $\|\gamma(\varepsilon) - o\|$ beyond $d_{\min}$ makes
$a_{2}(P(I_{t_{2}}(\gamma(\varepsilon))))$ negative rather than forcing $\gamma(\varepsilon)$ into
$B(o, d_{\min})$. Note that the global hypothesis of Section 4 (simultaneously assuming
$\limsup \Theta_{\delta} < \theta_{v} < \liminf \Theta'_{\delta}$ and that $\gamma$ avoids
$S_{t}$ for *every* $t \in (0, 1)$) is vacuous by Theorem ``; under all local
hypotheses actually entering Lemma `` (including disjointness from $S_{t_{2}}$), the
statement fails for obtuse $\theta_{v}$.

#### Counterexample (`Papers.arxiv_2102_03953.ErrataSection4`)

For the piecewise-affine planar quadrilateral `obtuseCornerParam` with vertices
$(0, 0) \to (1, 0) \to (-1, 10) \to (-1, -1) \to (0, 0)$, vertex angle $\theta = 2\pi/3$,
$r = 1$, $\varepsilon = 1/4$, $d_{\min} = 1/2 = \frac{1}{2}\inf(\{o\}, J \setminus N)$, and
$t_{2} = 1/16 \in (0, \varepsilon)$:

- `isJordanCurve_obtuseCornerParam`: `obtuseCornerParam '' [0, 1]` is a planar Jordan curve;
- `thetaLimsup_obtuseCornerParam`, `thetaPrimeLiminf_obtuseCornerParam`:
  $\limsup \Theta_{\delta} = 0 < 2\pi/3 < 3\pi/4 = \liminf \Theta'_{\delta}$;
- `thetaSup_obtuseCornerParam_lt`, `lt_thetaPrimeInf_obtuseCornerParam`:
  $\sup \Theta_{1/4} < 2\pi/3 < \inf \Theta'_{1/4}$;
- `infDist_obtuseCornerParam_compl`, `obtuseCornerParam_closedBall_inter_subset`,
  `obtuseCornerParam_t2_sphere`, `obtuseCornerParam_disjoint_triSphere_t2`:
  $d_{\min} = 1/2$, $J \cap B(o, d_{\min}) \subseteq N$, $S_{t_{2}} \subseteq \partial B(o, d_{\min})$,
  and $J \cap S_{t_{2}} = \varnothing$;
- `obtuseCornerParam_compressMap_eq` and `lemma_above_obtuse_counterexample`: for every
  $A \in \mathrm{SO}(2)$ aligning $\gamma(t_{2}) - o$ with $e_{2}$,
  $P(I_{t_{2}}(\gamma(1/4))) = (40/\sqrt{3}, -\sqrt{3})$, so $a_{2} = -\sqrt{3} < 0$ while
  $\|\gamma(1/4) - o\| = \sqrt{101} > 1/2 = d_{\min}$ and $a_{1} = 40/\sqrt{3} > 1$.

#### Adjusted formulation (`Papers.arxiv_2102_03953.CompressedWinding`)

- For acute/right angles $\theta \in (0, \pi/2]$, Lemma `` holds verbatim
  (`compressMap_scaledIsometry_eps_second_pos_of_le_pi_div_two`).
- For all $\theta \in (0, \pi)$, `compressMap_scaledIsometry_eps_pos_or_gt_one` proves
  $a_{2}(P(I_{t_{2}}(\gamma(\varepsilon)))) > 0 \lor a_{1}(P(I_{t_{2}}(\gamma(\varepsilon)))) > 1$
  (and symmetrically `compressMap_scaledIsometry_one_sub_eps_neg_or_gt_one` proves
  $a_{2} < 0 \lor a_{1} > 1$ at $1 - \varepsilon$). This suffices to establish Lemmas
  ``, ``, ``, and `` and Theorems
  `` and `` for all acute, right, and obtuse triangles.

---

### 2. Section 5, Definition 5.1 (`main.tex`, lines 407–411): vector normalization in $a_{p}(t)$

#### Compiled statement

Definition 5.1 defines, for $o \in J$ and $p \in J \setminus \{o\}$,

$$a_{p}(t) = \frac{\overrightarrow{o\gamma(t)}}{\|o\gamma(t)\|} \cdot \overrightarrow{op},$$

and says that $J$ is *strongly locally monotone* at $o$ if there is $\varepsilon > 0$ such that
$a_{p}|_{(1 - \varepsilon, \varepsilon)}$ is monotone for every
$p \in \gamma((1 - \varepsilon, \varepsilon)) \setminus \{o\}$.

#### Note

The printed formula normalizes the moving vector $\gamma(t) - o$ rather than the fixed axis vector
$p - o$. Under the literal formula on the punctured cyclic neighborhood
$(-\varepsilon, \varepsilon) \setminus \{0\}$ (`literalAxisProj`,
`IsLiterallyStronglyLocallyMonotoneAt` in `Errata.lean`):

1. **Theorem `` fails for the literal condition**: the planar triangular Jordan
   curve `coneTriangleParam` with vertices $(0, 0), (1, 0), (1, 1/2)$ has constant unit direction
   on each side of $(0, 0)$, so `literalAxisProj` is two-piece constant and therefore monotone or
   antitone on $(-1/3, 1/3) \setminus \{0\}$ (`isLiterallyStronglyLocallyMonotoneAt_coneTriangleParam`,
   `isLiterallyStronglyLocallyMonotoneCurveAt_coneTriangleParam`). Yet no equilateral triangle with
   vertex $(0, 0)$ can be inscribed in `coneTriangleParam`, because its angle at $(0, 0)$ is
   $\arctan(1/2) < \pi/3$ (`not_exists_inscribed_equilateral_points_coneTriangleParam`,
   `not_exists_inscribed_equilateral_coneTriangleParam`).
2. **Smooth curves fail the literal condition**: on the smooth unit circle `unitCircleParam`, for
   every $\varepsilon \in (0, 1/2)$ and $p = \gamma(\varepsilon/2)$, the literal function attains a
   strict interior maximum $\|p - o\|$ at $u = \varepsilon/2 \in (0, \varepsilon)$ and is neither
   monotone nor antitone (`exists_not_isMonotoneOrAntitoneOn_literalAxisProj_unitCircleParam`,
   `not_isLiterallyStronglyLocallyMonotoneAt_unitCircleParam`).

#### Adjusted formulation (`Papers.arxiv_2102_03953.LocallyMonotone`, `Equilateral`)

As used in the proof of Lemma `` (`main.tex`, lines 489–500) and Figure
``, the intended orthogonal projection onto the fixed axis $\overrightarrow{op}$ is

$$a_{p}(t) = \left\langle \gamma(t) - o,\; \frac{p - o}{\|p - o\|}\right\rangle$$

(`axisProj`, `IsStronglyLocallyMonotoneAt`, `IsStronglyLocallyMonotoneCurveAt`). Under this
definition, every $C^{1}$ regular point is strongly locally monotone
(`isStronglyLocallyMonotoneAt_of_contDiffAt`), `coneTriangleParam` is excluded
(`not_isStronglyLocallyMonotoneAt_coneTriangleParam`), `unitCircleParam` and `twistedCircle3D`
satisfy the condition (`unitCircleParam_repaired_vs_literal`,
`isStronglyLocallyMonotoneAt_twistedCircle3D`), and Theorem `` holds
(`exists_inscribed_equilateral_of_stronglyLocallyMonotone`,
`IsStronglyLocallyMonotoneCurveAt.exists_inscribed_equilateral`).

---

### 3. Section 5, Lemma `` proof (`main.tex`, lines 484–501): interval choice for $s_{2}$

#### Compiled proof step

At the start of the proof of Lemma `` (`main.tex`, line 484), the text chooses
$s_{2} \in (0, \varepsilon)$ with $\|\gamma(s_{2}) - o\| = d := \inf(\{o\}, J \setminus U)/3$ and
asserts $J \setminus U \subset \gamma|_{[0, s_{2}]}$, followed by the three-piece decomposition of
$\gamma \circ \phi_{s_{2}}$ over $[0, \varepsilon/s_{2}]$,
$[\varepsilon/s_{2}, (1 - \varepsilon)/s_{2}]$, and $[(1 - \varepsilon)/s_{2}, 1]$ in order to
conclude $R_{s_{2}} \cap (\mathbb{R}_{<0} \times \mathbb{R}_{<0}) = \varnothing$.

#### Note

For $s_{2} \in (0, \varepsilon)$, we have $[0, s_{2}] \subset [0, \varepsilon)$, so
$\gamma|_{[0, s_{2}]}$ is disjoint from $J \setminus U = \gamma([\varepsilon, 1 - \varepsilon])$
(and $\varepsilon/s_{2} > 1$). Moreover, along the short arc $[0, s_{2}]$, intermediate points can
simultaneously lie closer than $d$ to both $o$ and $\gamma(s_{2})$, placing $R_{s_{2}}(t)$ in
$\mathbb{R}_{<0} \times \mathbb{R}_{<0}$.

#### Counterexample (`Papers.arxiv_2102_03953.Errata`)

On the smooth planar unit circle `unitCircleParam`, for every $\varepsilon \in (0, 1/2)$ and every
$s_{2} \in (0, \varepsilon)$ (including the unique $s_{2} \in (0, \varepsilon)$ with
$\|\gamma(s_{2}) - o\| = d$):

- `unitCircleParam_not_subset_image_Icc_of_lt`:
  $J \setminus U \not\subseteq \gamma([0, s_{2}])$;
- `unitCircleParam_ratioPath_mem_negQuadrant_of_mem_Ioo_half` and
  `exists_s2_in_Ioo_eps_refuting_lemma_positivequads_branch`: at $t = 1/2$,
  $R_{s_{2}}(1/2) \in \mathbb{R}_{<0} \times \mathbb{R}_{<0}$.

#### Adjusted formulation (`Papers.arxiv_2102_03953.Equilateral`)

Choosing $s_{2} \in (1 - \varepsilon, 1)$ with $\|\gamma(s_{2}) - o\| = d$ (on the complementary
branch of $U$ approaching $\gamma(1) = o$) ensures $0 < \varepsilon < 1 - \varepsilon < s_{2} < 1$,
so $J \setminus U = \gamma([\varepsilon, 1 - \varepsilon]) \subset \gamma([0, s_{2}])$ and the
three-piece decomposition $[0, \varepsilon/s_{2}] \cup [\varepsilon/s_{2}, (1-\varepsilon)/s_{2}]
\cup [(1-\varepsilon)/s_{2}, 1]$ validates the proof of Lemma `` verbatim
(`exists_ratioPath_disjoint_negQuadrant`).

## Source & Attribution

- **Title**: *Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$*
- **Author(s)**: Aryaman Gupta, Simon Rubinstein-Salzedo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.03953 (`arXiv:2102.03953v1`); arXiv math.MG (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
