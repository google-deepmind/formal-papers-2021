# Formalization of arXiv:2104.11973v1 — *Distortion in the group of circle homeomorphisms*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Juliusz Banecki and Tomasz Szarek, *Distortion in the group of circle homeomorphisms*
  ([arXiv:2104.11973](https://arxiv.org/abs/2104.11973), `arXiv:2104.11973v1`; published in
  *Ergodic Theory and Dynamical Systems*, 2022, DOI
  [10.1017/etds.2022.3](https://doi.org/10.1017/etds.2022.3))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv_2104_11973.lean` (`Papers.arxiv_2104_11973`)
- **Upstream `PaperLib` Modules Used**:
  - `PaperLib.GroupTheory.GeometricGroupTheory.Distortion`
  - `PaperLib.Dynamics.Circle.PiecewiseAffineGroup`
  - `PaperLib.Dynamics.Circle.SmoothRounding`
  - `PaperLib.Topology.Instances.AddCircle`

## Source & Attribution

- **Title**: *Distortion in the group of circle homeomorphisms*
- **Author(s)**: Juliusz Banecki, Tomasz Szarek
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.11973 (`arXiv:2104.11973v1`); arXiv math.DS (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **Geometric Group Theory Foundations (`PaperLib.GroupTheory.GeometricGroupTheory.Distortion`)**:
   - Uses Gromov's asymptotic word translation length `Group.wordTranslationLength`, element
     distortion predicates (`Group.IsDistortedElement`, `Group.IsDistortedIn`,
     `Group.IsInfiniteOrderDistorted`), Fekete convergence (`Group.tendsto_wordTranslationLength`),
     logarithmic vanishing criteria (`Group.isDistortedElement_of_zpow_mul_le_log`), finitely
     generated subgroup characterizations (`Group.isDistortedElement_iff_exists_fg_subgroup`), and
     real-character obstructions (`Group.not_isDistortedElement_of_hom_multiplicative_real`).
2. **Circle Homeomorphism & Diffeomorphism Groups (`PiecewiseAffineGroup`, `SmoothRounding`)**:
   - Uses `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$) with its canonical PL manifold structure
     (`Dynamics.paffPosCircleSubgroup` for $\mathrm{PAff}_+(\mathbf{S}^1)$ and
     `Dynamics.circleRotHomeo`) and smooth circle diffeomorphisms
     (`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞` for $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$,
     `Dynamics.orientationPreservingDiffSubgroup`, `Dynamics.circleRotDiffeo`, and symmetric
     bump-function rounding `Dynamics.smoothPiecewiseLinearCircleDiffeomorph`).
3. **Unified Proof Across $\mathrm{PAff}_+(\mathbf{S}^1)$ and $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ (`Defs.lean`, `Lemma1.lean`, `Lemma2.lean`, `MainTheorem.lean`)**:
   - Defines `Papers.arxiv_2104_11973.IsInterpolatingCircleSubgroup`, instantiated for both
     `Dynamics.paffPosCircleSubgroup` and `Papers.arxiv_2104_11973.smoothPosHomeoSubgroup`
     (isomorphic to `Dynamics.orientationPreservingDiffSubgroup`), enabling a unified formalization
     of Lemma 1 (``), Lemma 2 (``), and the Main Theorem.
   - Identifies and refutes the literal $n = 1$ boundary condition in Lemma 1 via compiling
     counterexamples (`Papers.arxiv_2104_11973.not_wordDist_conj_le_mul_log_at_one`,
     `Papers.arxiv_2104_11973.lemma1_counterexample_paffPos`,
     `Papers.arxiv_2104_11973.lemma1_counterexample_rot_paffPos`,
     `Papers.arxiv_2104_11973.lemma1_counterexample_diff`,
     `Papers.arxiv_2104_11973.lemma1_counterexample_rot_diff`,
     `Papers.arxiv_2104_11973.not_lemma1_literal_paffPos`,
     `Papers.arxiv_2104_11973.not_lemma1_literal_diff`), and proves the sharp repaired bounds
     for $|n| \ge 2$ and $|n| \ge 1$.
   - Establishes infinite-order distortion of all irrational rotations in
     $\mathrm{PAff}_+(\mathbf{S}^1)$, $\mathrm{Diff}_+^\infty(\mathbb{R}/\mathbb{Z})$, and
     $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$, together with Gromov word-metric limit forms
     and $\sqrt{2}$ positive/negative separation witnesses.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2104.11973v1`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1 (lines 168–177, word metric & distortion) | `Distortion.lean`, `MainTheorem.lean` | `Group.wordTranslationLength`, `Group.IsDistortedElement`, `Papers.arxiv_2104_11973.exists_fg_subgroup_tendsto_wordDist_div_zero_paffPos`, `Papers.arxiv_2104_11973.exists_fg_subgroup_tendsto_wordDist_div_zero_diff` |
| Sec. 1 (lines 187–188, $G$, $G_{\mathrm{triv}}$, $\mathrm{T}$) | `PiecewiseAffineGroup.lean`, `SmoothRounding.lean`, `Defs.lean` | `Dynamics.paffPosCircleSubgroup`, `TauCeti.Diff`, `Papers.arxiv_2104_11973.IsTrivialOnOpenHomeo`, `Papers.arxiv_2104_11973.circleHomeoTrivSet`, `Papers.arxiv_2104_11973.circleHomeoRotSet`, `Papers.arxiv_2104_11973.IsTrivialOnOpenDiffeo`, `Papers.arxiv_2104_11973.smoothCircleTrivSet`, `Papers.arxiv_2104_11973.smoothCircleRotSet`, `Papers.arxiv_2104_11973.IsInterpolatingCircleSubgroup` |
| Sec. 2 (lines 203–208 & 246–268, Lemma 1 ``) | `Lemma1.lean` | `Papers.arxiv_2104_11973.lemma1_counterexample_paffPos`, `Papers.arxiv_2104_11973.lemma1_counterexample_rot_paffPos`, `Papers.arxiv_2104_11973.lemma1_counterexample_diff`, `Papers.arxiv_2104_11973.lemma1_counterexample_rot_diff`, `Papers.arxiv_2104_11973.conj_eq_conj_of_eqOn_compl`, `Papers.arxiv_2104_11973.lemma1_zpow_of_isInterpolatingCircleSubgroup`, `Papers.arxiv_2104_11973.lemma1_paffPos`, `Papers.arxiv_2104_11973.lemma1_fg_paffPos`, `Papers.arxiv_2104_11973.lemma1_diff`, `Papers.arxiv_2104_11973.lemma1_fg_diff` |
| Sec. 2 (lines 213–221 & 270–346, Lemma 2 ``) | `Lemma2.lean` | `Papers.arxiv_2104_11973.alternatingWordProd`, `Papers.arxiv_2104_11973.alternatingWordExpSum`, `Papers.arxiv_2104_11973.lemma2_spec`, `Papers.arxiv_2104_11973.lemma2_of_isInterpolatingCircleSubgroup`, `Papers.arxiv_2104_11973.lemma2_paffPos`, `Papers.arxiv_2104_11973.lemma2_orientationPreservingDiffSubgroup`, `Papers.arxiv_2104_11973.lemma2_diff` |
| Sec. 1–2 (lines 194–196 & 225–243, Main Theorem & ``) | `MainTheorem.lean` | `Papers.arxiv_2104_11973.prod_conj_partialSum_eq_prod_mul_zpow_neg_sum`, `Papers.arxiv_2104_11973.alternatingWord_conj_eq_zpow_sub`, `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_paffPosRotHomeo_of_irrational`, `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleRotDiffeo_of_irrational`, `Papers.arxiv_2104_11973.irrational_rotations_distorted`, `Papers.arxiv_2104_11973.not_isDistortedIn_zpowers_paffPosRotHomeo_sqrt_two`, `Papers.arxiv_2104_11973.not_isDistortedIn_zpowers_circleRotDiffeo_sqrt_two` |

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2104_11973.lean` | 125 |
| `Papers/arxiv_2104_11973/Defs.lean` | 670 |
| `Papers/arxiv_2104_11973/Lemma1.lean` | 1,254 |
| `Papers/arxiv_2104_11973/Lemma2.lean` | 975 |
| `Papers/arxiv_2104_11973/MainTheorem.lean` | 644 |
| **Total** | **3,668** |

## Formalization Notes

All statements in `main.tex` (`arXiv:2104.11973v1`) hold verbatim
with one minor Case-1 boundary adjustment in Lemma 1 (``):

1. **Literal $n = 1$ boundary condition in Lemma 1 (`main.tex:203-208`, `arXiv:2104.11973v1`)**:
   - **Source statement**: Lemma 1 (``) states
     $$
       d_{\mathcal G}(T_\alpha^n g T_\alpha^{-n}, \mathrm{id}) \le C \log n \quad\text{for all } n \ge 1.
     $$
   - **Mathematical explanation**: At $n = 1$, $\log 1 = 0$, so $C \log 1 = 0$ for every $C > 0$.
     However, for any group $H$, any generating subset $S \subseteq H$, and any element
     $g \in H$ with $g \neq \mathrm{id}$ and $t g t^{-1} \in \langle S \rangle$, the conjugate
     $t g t^{-1}$ is also non-identity, so $d_S(t g t^{-1}, \mathrm{id}) \ge 1 > 0 = C \log 1$.
     Because both $G_{\mathrm{triv}}$ and $\mathrm{T}$ contain non-identity elements in
     $\mathrm{PAff}_+(\mathbf{S}^1)$ and $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$, the
     universal quantifier "for all $n \ge 1$" fails whenever $g \neq \mathrm{id}$.
   - **Compiling standard-Lean-axioms counterexamples** (`Papers/arxiv_2104_11973/Lemma1.lean`):
     - `Papers.arxiv_2104_11973.not_wordDist_conj_le_mul_log_at_one`: general group refutation
       at $n = 1$ whenever $g \neq 1$ and $t g t^{-1} \in \langle S \rangle$.
     - `Papers.arxiv_2104_11973.lemma1_counterexample_paffPos` and
       `Papers.arxiv_2104_11973.lemma1_counterexample_rot_paffPos`: concrete locally trivial
       ($g \in G_{\mathrm{triv}}$) and half-turn ($T_{1/2} \in \mathrm{T}$) witnesses in
       `Dynamics.paffPosCircleSubgroup`.
     - `Papers.arxiv_2104_11973.lemma1_counterexample_diff` and
       `Papers.arxiv_2104_11973.lemma1_counterexample_rot_diff`: concrete locally trivial and
       half-turn witnesses in `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`.
     - `Papers.arxiv_2104_11973.not_lemma1_literal_paffPos` and
       `Papers.arxiv_2104_11973.not_lemma1_literal_diff`: direct negations of the literal
       universal $n \ge 1$ statement in $\mathrm{PAff}_+(\mathbf{S}^1)$ and
       $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$.
   - **Sharp repaired theorems** (`Papers/arxiv_2104_11973/Lemma1.lean`): Both the sharp
     $C \log |n|$ bound for $|n| \ge 2$ and the full-range bound $C (\log |n| + 1)$ for all
     $|n| \ge 1$ hold unconditionally (for all $\alpha \in \mathbb{R}/\mathbb{Z}$, all
     $g \in G_{\mathrm{triv}} \cup \mathrm{T}$, and both $n \in \mathbb{Z}$ and $n \in \mathbb{N}$):
     - `Papers.arxiv_2104_11973.lemma1_zpow_of_isInterpolatingCircleSubgroup`,
       `Papers.arxiv_2104_11973.lemma1_of_isInterpolatingCircleSubgroup`
     - `Papers.arxiv_2104_11973.lemma1_zpow_paffPos`,
       `Papers.arxiv_2104_11973.lemma1_paffPos`,
       `Papers.arxiv_2104_11973.lemma1_fg_paffPos`
     - `Papers.arxiv_2104_11973.lemma1_zpow_orientationPreservingDiffSubgroup`,
       `Papers.arxiv_2104_11973.lemma1_orientationPreservingDiffSubgroup`
     - `Papers.arxiv_2104_11973.lemma1_zpow_diff`,
       `Papers.arxiv_2104_11973.lemma1_diff`,
       `Papers.arxiv_2104_11973.lemma1_fg_diff`

2. **Proof-internal adjustments**:
   - In the proof of Lemma 1 (`main.tex:250`), the induction
     writes $h_0 = h$ whereas $h_0 = \mathrm{id}$ is needed so that $h_1 = T_\alpha h_0$ agrees
     with $T_\alpha$ on $[0, a]$; `Lemma1.lean` initializes `hSeq G m h θ₀ 0 = 1`.
   - In the proof of the Main Theorem (`main.tex:230-241`), the
     Lemma 2 construction gives $m = k - \sum_j k_j = 2 - 8 = -6 < 0$ and partial sums
     $s_j = k_1 + \cdots + k_j$ that may be zero or negative; `MainTheorem.lean` invokes
     `Group.isDistortedElement_of_zpow_mul_le_log` (using $m \neq 0$ via $|m| > 0$) and handles
     $s_j = 0$ directly while applying `lemma1_zpow_of_isInterpolatingCircleSubgroup` for $s_j \neq 0$.

The Main Theorem (`main.tex:194-196`) and Lemma 2
(`main.tex:213-220`, ``) hold verbatim as stated
and are proved in full from the repaired Lemma 1.
