# The Mazur–Ulam Property for Uniform Algebras (`arXiv:2107.01515`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Osamu Hatori, *The Mazur–Ulam property for uniform algebras*
(`arXiv:2107.01515v1`, Studia Mathematica, 2022, DOI: `10.4064/sm210703-11-9`).

Every compiled definition, lemma, proposition, theorem, corollary, and example in
`main.tex` is formalized in Lean 4 with zero `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a formal
counterexample and sharp Choquet-restricted repair for the literal condition `(r)` assertion in
Example 5.3 (see `## Formalization Notes` below).

## Source & Attribution

- **Title:** The Mazur–Ulam property for uniform algebras
- **Author:** Osamu Hatori
- **Source:** https://arxiv.org/abs/2107.01515 (`arXiv:2107.01515`, Studia Mathematica 2022, DOI: https://doi.org/10.4064/sm210703-11-9)
- **Copyright:** Original paper copyright © 2022 Osamu Hatori.
- **License:** Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (CC BY 4.0 Section 5).
- **Modifications:** AI-generated Lean 4 formalization translating and formally proving the mathematical definitions, statements, and proofs of the source paper in Lean 4, with a sharp Choquet-restricted repair for Example 5.3 documented below. No endorsement by the original author is implied.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2107_01515` and are
re-exported by `Papers/arxiv_2107_01515.lean`. General reusable unit-sphere maximal convex subset
theory (Cheng–Dong–Tanaka face preservation, antipodal duality, and extreme dual functional
representation) is placed in `PaperLib/Analysis/Normed/UnitSphereFaces.lean`.

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2107_01515/Defs.lean` | `HasComplexMazurUlamProperty`, `homogeneousExtension`, complex/real face slices `F_{q,\lambda}`, extreme dual sets `Q`, equivalence `\sim`, representative sets `P`, `SatisfiesHausdorffCondition`, distance slices `M_{p,\alpha}`, and condition `(r)` (literal and Choquet-restricted). |
| `Papers/arxiv_2107_01515/SphericalFaces.lean` | Equivalence relation `\sim` (Lemma 2.2), existence and norming property of representative sets `P`, coordinate bijection `I_B` (Lemma 2.5, Definition 2.6), and induced face map `\Psi = (\phi, \tau)` (Definition 2.7, equations (2)–(4), and real-space simplifications). |
| `Papers/arxiv_2107_01515/UniformAlgebra.lean` | Arens–Kelley extreme-dual characterization and representative set `P = \{\delta_x : x \in \mathrm{Ch}(A)\}` (Example 2.4), and non-empty face intersections plus Hausdorff distance condition (Example 3.2). |
| `Papers/arxiv_2107_01515/UniformAlgebraMSet.lean` | Full proof of `M_{\delta_x, \alpha} = F_{\delta_x, \alpha}` for every Choquet boundary point `x \in \mathrm{Ch}(A)` and `|\alpha| \le 1` (used in Theorem 4.5). |
| `Papers/arxiv_2107_01515/ComplexMazurUlam.lean` | Hausdorff distance identities (Lemma 3.1), invariance of `\phi` and `\tau` decomposition (Lemma 3.3), complex `M_{p,\alpha}` transport and inclusion (Lemma 4.2, Lemma 4.3), sufficient condition for the complex Mazur–Ulam property (Proposition 4.4), the main theorem for uniform algebras (Theorem 4.5), and an unconditional non-vacuity witness on `C(\mathrm{Bool}, \mathbb{C})`. |
| `Papers/arxiv_2107_01515/RealSpaces.lean` | Real Arens–Kelley theory, Choquet boundary representative sets for subspaces `E \subseteq C_0(Y, \mathbb{R})`, proof of `M_{\delta_y, \alpha} = F_{\delta_y, \alpha}` under both Choquet-restricted and literal condition `(r)`, and verification of condition `(r)` for `C_0(Y, \mathbb{R})`. |
| `Papers/arxiv_2107_01515/RealExamples.lean` | Analysis of Example 5.3 (isometric identification with `C([1,2], \mathbb{R})`, `\mathrm{Ch}(E) = [1, 2]`, disproof of literal condition `(r)` at `y = 1`, proof of Choquet-restricted condition `(r)`), Stone–Čech identification `\ell^\infty(\Gamma, \mathbb{R}) \simeq C(\beta\Gamma, \mathbb{R})`, and real Gelfand identification `L^\infty(\Omega, \Sigma, \mu, \mathbb{R}) \simeq C(X, \mathbb{R})`. |
| `Papers/arxiv_2107_01515/RealMazurUlam.lean` | Real `M_{p,\alpha}` transport and inclusion (Lemma 4.2, Lemma 4.3), real Mazur–Ulam criterion (Proposition 5.1), Corollary 5.4 (under both Choquet-restricted and literal condition `(r)`, plus `C_0(Y, \mathbb{R})` and `C(X, \mathbb{R})`), and the Mazur–Ulam property for Example 5.3, `c_0(\Gamma, \mathbb{R})`, `\ell^\infty(\Gamma, \mathbb{R})` (Example 5.5), and `L^\infty(\Omega, \Sigma, \mu, \mathbb{R})` (Example 5.6), plus an unconditional non-vacuity witness on `C_0(\mathrm{Bool}, \mathbb{R})`. |
| `Papers/arxiv_2107_01515.lean` | Top-level umbrella module re-exporting all eight paper modules. |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| Section 1 (`main.tex:219-221`) | `HasComplexMazurUlamProperty`, `hasComplexMazurUlamProperty_of_hasMazurUlamProperty` |
| Section 2 (`main.tex:247-255`) | `homogeneousExtension`, `norm_homogeneousExtension`, `homogeneousExtension_bijective` |
| Definition 2.1 (`main.tex:264-266`) | `complexFaceEquiv`, `realFaceEquiv` |
| Lemma 2.2 (`main.tex:272-274`) | `complexFaceEquiv_equivalence`, `realFaceEquiv_equivalence` |
| Definition 2.3 (`main.tex:280-286`) | `IsComplexRepSet`, `IsRealRepSet`, `exists_isComplexRepSet`, `exists_isRealRepSet`, `norming_of_isComplexRepSet`, `norming_of_isRealRepSet` |
| Example 2.4 (`main.tex:289-293`) | `uniformAlgebra_complexExtremeDuals_eq`, `uniformAlgebra_isComplexRepSet` |
| Lemma 2.5 (`main.tex:299-301`) | `existsUnique_complexFaceAt`, `existsUnique_realFaceAt`, `complexFaceAt_mem_maximalConvexSphereSubsets`, `realFaceAt_mem_maximalConvexSphereSubsets` |
| Definition 2.6 (`main.tex:313-321`) | `complexFaceAt`, `realFaceAt`, `complexFaceCoords`, `realFaceCoords`, `complexFaceCoords_bijective`, `realFaceCoords_bijective` |
| Definition 2.7 & eqs. (2)–(4) (`main.tex:331-388`) | `complexPsi`, `complexPhi`, `complexTau`, `sphereImage_complexFaceAt`, `complexPhi_neg`, `complexTau_neg`, `complexPhi_apply_isometry`, and real counterparts `realPsi`, `realPhi`, `realTau`, `realPhi_indep`, `realTau_eq_mul_one`, `realPhi_apply_isometry_of_abs_eq_one` |
| Lemma 3.1 (`main.tex:453-496`) | `hausdorffDist_complexFaceAt_same`, `hausdorffDist_complexFaceAt_of_inter_nonempty`, `SatisfiesHausdorffCondition`, `satisfiesHausdorffCondition_iff_repSet` |
| Example 3.2 (`main.tex:499-502`) | `uniformAlgebra_complexFaceAt_inter_nonempty`, `uniformAlgebra_satisfiesHausdorffCondition` |
| Lemma 3.3 (`main.tex:508-535`) | `complexPhi_indep_of_hausdorffCondition`, `complexPosReps`, `complexNegReps`, `disjoint_complexPosReps_complexNegReps`, `complexPosReps_union_complexNegReps_eq_univ`, `complexTau_eq_mul_of_mem_posReps`, `complexTau_eq_conj_mul_of_mem_negReps` |
| Definition 4.1 (`main.tex:629-638`) | `complexMSet`, `realMSet` |
| Lemma 4.2 (`main.tex:641-656`, `669-706`) | `sphereImage_realMSet`, `sphereImage_complexMSet_of_mem_posReps`, `sphereImage_complexMSet_of_mem_negReps`, `complexPhi_apply_of_mem_complexMSet_zero` |
| Lemma 4.3 (`main.tex:715-721`) | `complexMSet_subset_faceAt`, `realMSet_subset_faceAt` |
| Proposition 4.4 (`main.tex:744-758`) | `hasComplexMazurUlamProperty_of_hausdorff_and_mSet` |
| Theorem 4.5 (`main.tex:864-866`) | `uniformAlgebra_complexMSet_eq`, `uniformAlgebra_hasComplexMazurUlamProperty` |
| Proposition 5.1 (`main.tex:890-900`) | `exists_linearIsometryEquiv_homogeneousExtension_of_realMSet_eq`, `hasMazurUlamProperty_of_realMSet_eq` |
| Definition 5.2 (Condition `(r)`, `main.tex:938-942`) | `subspaceSeparatesPoints`, `choquetBoundarySubspace`, `SatisfiesConditionR`, `SatisfiesChoquetConditionR` |
| Example 5.3 (`main.tex:953-959`) | `zeroAtInfty_satisfiesConditionR`, `hatoriExampleSubspace`, `choquetBoundary_hatoriExampleSubspace`, `hatoriExampleSubspace_not_satisfiesConditionR`, `hatoriExampleSubspace_satisfiesChoquetConditionR`, `hatoriExampleSubspace_hasMazurUlamProperty` |
| Corollary 5.4 (`main.tex:965-968`) | `subspace_hasMazurUlamProperty_of_choquetConditionR`, `subspace_hasMazurUlamProperty_of_conditionR`, `zeroAtInfty_hasMazurUlamProperty`, `continuousMap_compact_hasMazurUlamProperty` |
| Example 5.5 (`main.tex:1074-1077`) | `ellInfty_equiv_continuous`, `ellInfty_hasMazurUlamProperty`, `c0_hasMazurUlamProperty` |
| Example 5.6 (`main.tex:1083-1086`) | `lpInfty_real_equiv_continuous`, `lpInfty_real_hasMazurUlamProperty` |

## Formalization Notes

- **Lemma 4.2 (`main.tex:641-656`, `arXiv:2107.01515`)**:
  The printed statement of Lemma 4.2 (`main.tex:642`) writes `(p, \alpha) \in P_1 \times \mathbb{T}`,
  whereas its proof and subsequent application in Proposition 4.4 use `\alpha \in \overline{\mathbb{D}}`
  (all scalars with `|\alpha| \le 1`). In the real case, `T(M_{p,\alpha}) = M_{\phi(p), \alpha\tau(p,1)}`
  holds for all `\alpha \in \mathbb{R}` (`Papers.arxiv_2107_01515.sphereImage_realMSet`). In the complex
  case, because `M_{p,0}` uses the convention `0/|0| = 1`, the identity `T(M_{p,0}) = M_{\phi(p), 0}`
  can fail when `\tau(p,1) \notin \{\pm 1\}`; accordingly, the formalization proves exact `M_{p,\alpha}`
  transport for all `\alpha \ne 0` (`Papers.arxiv_2107_01515.sphereImage_complexMSet_of_mem_posReps` and
  `Papers.arxiv_2107_01515.sphereImage_complexMSet_of_mem_negReps`) and handles `\alpha = 0` separately
  via `Papers.arxiv_2107_01515.complexPhi_apply_of_mem_complexMSet_zero`, which yields Proposition 4.4
  without loss of strength.

- **Example 5.3 (`main.tex:953-959`, `arXiv:2107.01515`)**:
  The paper defines condition `(r)` (`main.tex:941`) by requiring that for every
  `y \in \mathrm{Ch}(E)`, neighborhood `V` of `y`, and `\varepsilon > 0`, there exists `u \in E`
  with `0 \le u \le 1 = u(y)` on `Y` and `0 \le u \le \varepsilon` on `Y \setminus V`.
  In Example 5.3 (`main.tex:954-959`), the paper considers
  `E = \{f \in C_0((0, 2], \mathbb{R}) : \exists a \in \mathbb{R},\; f(t) = a t \text{ on } (0, 1]\}`
  with `\mathrm{Ch}(E) = [1, 2]`, and asserts that `E` satisfies literal condition `(r)`.
  However, literal condition `(r)` fails at `y = 1 \in \mathrm{Ch}(E)`: any `u \in E` with
  `u(1) = 1` must satisfy `u(t) = t` for all `t \in (0, 1]`, so for the neighborhood
  `V = \{t \in (0, 2] : 1/2 < t < 3/2\} = (1/2, 3/2)` of `1` and `\varepsilon = 1/4`, the point
  `z = 1/2 \in (0, 2] \setminus V` has `u(1/2) = 1/2 > 1/4 = \varepsilon`.
  - **Counterexample theorem:** `Papers.arxiv_2107_01515.hatoriExampleSubspace_not_satisfiesConditionR`
    proves `\neg SatisfiesConditionR hatoriExampleSubspace` under standard Lean axioms.
  - **Sharp repair:** Restricting the smallness requirement from `Y \setminus V` to
    `\mathrm{Ch}(E) \setminus V` (`Papers.arxiv_2107_01515.SatisfiesChoquetConditionR`) is
    strictly weaker than literal condition `(r)` (`SatisfiesConditionR.toChoquet`), is satisfied
    by `hatoriExampleSubspace` (`Papers.arxiv_2107_01515.hatoriExampleSubspace_satisfiesChoquetConditionR`),
    and suffices for the full proof of Corollary 5.4
    (`Papers.arxiv_2107_01515.subspace_hasMazurUlamProperty_of_choquetConditionR`) and hence for
    `Papers.arxiv_2107_01515.hatoriExampleSubspace_hasMazurUlamProperty`. Both the literal
    condition-`(r)` statement (`subspace_hasMazurUlamProperty_of_conditionR`) and the sharpened
    Choquet-restricted version are formally proved.
