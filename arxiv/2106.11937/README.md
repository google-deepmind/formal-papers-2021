# Formalization of `arXiv:2106.11937v2` in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2106.11937v2`)

This section documents mathematical discrepancies identified in the LaTeX source (`Jiayinkakeya.tex`, `arXiv:2106.11937v2`) during formalization in Lean 4, together with compiling counterexamples and repaired statements.

---

### 1. Openness of the Slice Parameter Set `L(E_i, c)` in the Proof of Claim I

- **Source location**: `Jiayinkakeya.tex` (`arXiv:2106.11937v2`), Section 3, Step 1, Proof of Claim I (lines 488–513).
- **Statement in source**: Given a $G_\delta$ Kakeya set $E = \bigcap_{i \in \mathbb{N}} E_i \subset \mathbb{H}$ with each $E_i \subset \mathbb{H}$ open and $c \in \mathbb{R}$, the proof asserts:
  > *"We assert $L(E_i, c)$ is open for any $c \in \mathbb{R}$ and $i \in \mathbb{N}$."*
- **Mathematical discrepancy**: Because $l^\varepsilon_{(a,b,d)} = \{(s, b s + a, -\frac{a s}{2} + d) \mid s \in (\varepsilon, \varepsilon + \frac{1}{\sqrt{b^2+1}})\}$ is an **open** segment rather than a compact closed segment, its endpoints can lie on the boundary $\partial E_i$ outside $E_i$. Perturbing $\varepsilon$ slightly can therefore push part of $l^{\varepsilon'}_{(a,b,d)}$ outside $E_i$, so $L(E_i, c)$ need not be open in $\mathbb{R}^4$.
- **Counterexamples (`Papers.arxiv_2106_11937.not_isOpen_segParamsSlice_of_isOpen` and `Papers.arxiv_2106_11937.not_forall_isOpen_segParamsSlice` in `Papers/arxiv_2106_11937/Step1Claims.lean`)**: Let
  $$U = \{(x, y, t) \in \mathbb{H} \mid x > 0\}.$$
  Then $U$ is open (hence $G_\delta$) in $(\mathbb{H}, d_{\mathbb{H}})$ and is a Kakeya set in $\mathbb{H}$: for every origin-centered horizontal unit segment $I$, translating by $q = (1, 0, 0)$ places $q I$ inside $\{x > 1/2\} \subset U$. Taking $c = 1/2$ and $(a, b, d, \varepsilon) = (0, 0, 0, 0)$, the segment $l^0_{(0,0,0)} = \{(s, 0, 0) \mid s \in (0, 1)\} \subset U$ meets $\{x = 1/2\}$ at $(1/2, 0, 0)$, so $(0, 0, 0, 0) \in L(U, 1/2)$. However, for every $\varepsilon' < 0$, the point $(\varepsilon' + \min(-\varepsilon'/2, 1/2), 0, 0) \in l^{\varepsilon'}_{(0,0,0)}$ has nonpositive $x$-coordinate, so $(0, 0, 0, \varepsilon') \notin L(U, 1/2)$. Thus $L(U, 1/2)$ is not open in $\mathbb{R}^4$.
- **Repaired statements (`Papers.arxiv_2106_11937.isGδ_segParamsSlice_of_isOpen` and `Papers.arxiv_2106_11937.claim_I_isGδ_segParamsSlice` in `Papers/arxiv_2106_11937/Step1Claims.lean`)**: Claim I itself remains completely valid without changing any hypotheses or downstream steps. Reparametrizing $l^\varepsilon_{(a,b,d)}$ over $u \in (0, 1)$, exhausting $(0, 1)$ by the countable family of compact subintervals $[\frac{1}{n+3}, 1 - \frac{1}{n+3}]$ ($n \in \mathbb{N}$), and applying the generalized tube lemma shows that for every open set $U \subset \mathbb{H}$ and $c \in \mathbb{R}$, $L(U, c)$ is a $G_\delta$ set in $\mathbb{R}^4$. Taking the countable intersection over $i \in \mathbb{N}$ therefore still establishes that $L(E, c) = \bigcap_{i \in \mathbb{N}} L(E_i, c)$ is a $G_\delta$ set in $\mathbb{R}^4$.

## Source & Attribution

- **Title**: *On the dimension of Kakeya sets in the first Heisenberg group*
- **Author(s)**: Jiayin Liu
- **Copyright**: Copyright © 2021 Jiayin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11937 (`arXiv:2106.11937v2`, 2021); DOI: https://doi.org/10.1090/proc/15914; *Proceedings of the American Mathematical Society* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

---

## Scope

- **Section 1 & Section 2 (`Defs.lean`, `HorizontalSegments.lean`, `Sharpness.lean`, `EuclideanKakeya.lean`, `PaperLib/MeasureTheory/Geometric/EilenbergCoarea.lean`)**:
  - `Definition 1.1`: Kakeya sets in $\mathbb{H}^n$ (`IsOriginUnitSegment`, `IsKakeyaSetN` on `CRHeisenberg n`) and in $\mathbb{H}$ (`IsOriginHorizUnitSegment`, `IsKakeyaSet` on `TauCeti.HeisenbergGroup.WithKoranyiMetric`), together with the isometric equivalence `crHeisenbergOneIsometryEquiv : CRHeisenberg 1 ≃ᵢ WithKoranyiMetric` and `isKakeyaSet_iff_crHeisenbergOne`.
  - Eq. (2.1) and Eq. (2.2): symmetric-coordinate Heisenberg group law `(x, y, t) * (x', y', t')`, Korányi norm `koranyiNorm`, and left-invariant Korányi metric `d_ℍ`.
  - Ambient Korányi Hausdorff dimension $\dim_{\mathcal{H}}^{\mathbb{H}}(\mathbb{H}) = 4$ (`dimH_univ_crHeisenbergOne`, `dimH_univ_heis1`), sharpness of `Theorem 1.2` via the $\{xoy\}$-plane `xoyPlane = {w | coordT w = 0}` (`isKakeyaSet_xoyPlane`, `dimH_xoyPlane : dimH xoyPlane = 3`), failure of the orthogonal $\{xoy\}$-projection to be Korányi-Lipschitz (`not_lipschitzWith_xoyPlaneProj_koranyi`), and the Section 1 Euclidean Hausdorff dimension remark (`dimH_eq_two_of_isEuclideanKakeyaSet`, `two_le_euclidDimH_of_isKakeyaSet`, `euclidDimH_xoyPlane`).
  - Eq. (2.3), `Lemma 2.1`, `Remark 2.2`, and Eq. (2.7)–Eq. (2.8): horizontal lines `horizLineCurve`, origin-centered segments `horizUnitSeg`, left-translated lines and open unit segments `paramLine` / `paramSeg`, unit Korányi diameter (`diam_paramSeg`), unit Korányi total variation (`eVariationOn_paramLineCurve`), unit 1-dimensional Korányi Hausdorff measure (`hausdorffMeasure_one_paramSeg`), $x$-projection diameter `> 1 / 2` (`one_half_lt_diam_xProj_paramSeg`), left-invariant horizontal frame tangent calculation (`hasDerivAt_paramLineCurve`), and parameter spaces `segParams` (`L(A)`) and `segParamsSlice` (`L(A, c)`).
  - `Theorem 2.4`: Eilenberg–Harrold upper-integral coarea inequality (`eilenberg_harrold_upperLIntegral_le_of_lipschitzWith`, `thm_2_4_eilenberg_harrold_coarea`), $G_\delta$ Hausdorff-dimension envelope (`exists_isGδ_superset_dimH_eq`), and slice dimension lower bound (`add_one_le_dimH_of_ae_slice_le`).
- **Section 3 geometric, analytic, and measure-theoretic reductions & main theorem (`Step1Claims.lean`, `MainTheorem.lean`, `PaperLib/MeasureTheory/Geometric/RestrictedProjection.lean`)**:
  - `Step 1, Claim I`: $G_\delta$ regularity of `L(E, c)` (`claim_I_isGδ_segParamsSlice`), together with a counterexample (`not_isOpen_segParamsSlice_of_isOpen`, `not_forall_isOpen_segParamsSlice`) to the intermediate assertion that `L(E_i, c)` is open and a repaired compact-subinterval proof (`isGδ_segParamsSlice_of_isOpen`); see `## Formalization Notes`.
  - `Step 1, Claim II`: existence of $c_0 \in \mathbb{R}$ with $\mathcal{H}^1_{\mathbb{R}}(\pi_{123}(L(E, c_0))) > 0$ (`claim_II_exists_hausdorffMeasure_proj123_pos`).
  - `Step 1, Claim III`: Davies' analytic compact-subset extraction yielding a compact subset $B \subset \pi_{123}(L(E, c_0))$ with $\mathcal{H}^1_{\mathbb{R}}(B) > 0$ (hence $\dim_{\mathcal{H}}^{\mathbb{R}}(B) \ge 1$) contained in $\pi_{123}(L(E, c))$ across $[c_0 - 1/4, c_0]$ or $[c_0, c_0 + 1/4]$ (`claim_III_exists_compact_subset`, `exists_compact_segParamsSlice_interval`).
  - `Step 2` (Eq. (3.13), Eq. (3.14), Eq. (3.16)) & `Step 3` (Eq. (3.17)): duality principle (`dualSliceSet`, `translatedDualSliceSet`, `vertAxisProj_translatedDualSliceSet_eq`), orthogonal cone rotation `coneRot : ℝ³ ≃ₗᵢ[ℝ] ℝ³` mapping $C_1 = \{x^2 = -2yz\}$ to $C_2 = \{x^2 + y^2 = z^2\}$, smooth angle change of variables `coneAngle` preserving Lebesgue null sets (`ae_coneAngle_Icc`), $t$-axis Korányi snowflaking $\dim_{\mathcal{H}}^{\mathbb{H}}(\{(0,0,t) \mid t \in S\}) = 2\dim_{\mathcal{H}}^{\mathbb{R}}(S)$ (`dimH_vertAxis_image`), slice dimension bound (`two_mul_dimH_lineOrthoProj_le_dimH_slice`), and infinite Hausdorff measure on slices and slabs (`hausdorffMeasure_slice_eq_top`, `hausdorffMeasure_slab_eq_top`).
  - `Theorem 2.3` (`thm_2_3_marstrand_restricted_projection`, applying the Käenmäki–Orponen–Venieri restricted projection theorem in $\mathbb{R}^3$ proved unconditionally in `PaperLib/MeasureTheory/Geometric/RestrictedProjection.lean`, alongside base cases for `∅`, singletons, vertical lines, $\mathbb{R}^3$, and sharpness witnesses) and the main Kakeya dimension lower bound `Theorem 1.2` (`three_le_dimH_of_isKakeyaSet`, `thm_1_2_kakeya_dimH`, `three_le_dimH_of_isKakeyaSetN_one`, `thm_1_2_kakeya_dimH_crHeisenbergOne`).
- **Open problems**:
  - `Problem 1.3` (Section 1, lines 323–325: whether a Kakeya set $E \subset \mathbb{H}$ can satisfy $\mathcal{H}^3_{\mathbb{H}}(E) = 0$) is posed as an open question in the source paper without proof or claim and is intentionally omitted from the Lean declarations.

---

## Axioms

All declarations in `Papers.arxiv_2106_11937` — including `thm_2_3_marstrand_restricted_projection` (backed by the complete proof of the Käenmäki–Orponen–Venieri restricted projection theorem via $\ell^2(L^6(\mathbb{R}^3))$ light-cone decoupling in `PaperLib/MeasureTheory/Geometric/RestrictedProjection.lean`) and `thm_1_2_kakeya_dimH` — rely solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external theorem axioms.

---

## Module Map

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2106_11937/Defs.lean` | §1 (`Def. 1.1`), §2 (Eq. (2.1), Eq. (2.2)) | Symmetric Heisenberg coordinates, Korányi norm/metric, `CRHeisenberg 1 ≃ᵢ WithKoranyiMetric`, and Kakeya set definitions |
| `Papers/arxiv_2106_11937/HorizontalSegments.lean` | §2 (Eq. (2.3), `Lem. 2.1`, `Rem. 2.2`, Eq. (2.7), Eq. (2.8)) | Horizontal lines and unit segments, Korányi diameter/variation/`μH[1]` identities, horizontal frame tangent check, and parameter sets `L(A)`, `L(A, c)` |
| `Papers/arxiv_2106_11937/Step1Claims.lean` | §3 Step 1 (`Claim I`, `Claim II`, `Claim III`) | Counterexample and $G_\delta$ repair for `L(E_i, c)`, rational slice exhaustion (`Claim II`), and Davies analytic compact-subset persistence (`Claim III`) |
| `Papers/arxiv_2106_11937/Sharpness.lean` | §1 (`Thm. 1.2` sharpness, non-Lipschitz remark) | Ambient Korányi dimension `4`, `{xoy}`-plane Kakeya witness of exact Korányi dimension `3`, and failure of `{xoy}`-projection to be Korányi-Lipschitz |
| `Papers/arxiv_2106_11937/EuclideanKakeya.lean` | §1 (planar & Euclidean Kakeya dimension remarks) | Self-contained proof of planar Euclidean Kakeya (`dimH = 2`) under standard Lean axioms and sharp Euclidean dimension `2` of Heisenberg Kakeya sets |
| `Papers/arxiv_2106_11937/MainTheorem.lean` | §1 (`Thm. 1.2`), §2 (`Thm. 2.3`, `Thm. 2.4`), §3 Steps 2 & 3 | Duality principle, orthogonal cone rotation, $t$-axis dimension doubling, Eilenberg–Harrold coarea assembly, and proof of `Theorem 1.2` |
| `## Formalization Notes` | §3 Step 1 (`Claim I` proof) | Discrepancy note, counterexamples, and $G_\delta$ repair for openness of `L(E_i, c)` |
| `PaperLib/MeasureTheory/Geometric/EilenbergCoarea.lean` | Reusable geometric measure theory (`Thm. 2.4`, $G_\delta$ envelope) | Upper Lebesgue integral, $G_\delta$ Hausdorff-dimension envelope, exact-constant-1 Eilenberg–Harrold coarea inequality, and slice dimension bound |
| `PaperLib/MeasureTheory/Geometric/RestrictedProjection.lean` | Reusable geometric measure theory (`Thm. 2.3`) | Restricted orthogonal projections along the light cone in $\mathbb{R}^3$, unconditional base/sharpness witnesses, and complete proof of the Käenmäki–Orponen–Venieri (`IMRN` 2023) theorem under standard Lean axioms |
