# An Alternative Approach to Sharp $L^1$ Estimates for the Dyadic Maximal Operator

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eleftherios N. Nikolidakis and Andreas G. Tolias, *An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator* (`arXiv:2104.03585v2`, `math.CA`, 2021/2022).

## Formalization Notes

### 1. Boundary Parameter Condition $M_1 = f > M_2 \ge 0$ in Theorem 1.1, Proposition 3.1, and Proposition 3.2

- **Compiled Source Location (`arXiv:2104.03585v2`)**:
  - `main.tex`, Section 1, Theorem 1.1 (line 160): *"For all real variables $f,M_1,M_2$ with $M_1\ge f>M_2\ge 0$ the following holds:"*
  - `main.tex`, Section 2, definition of $\mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)$ (line 283): *"Let us fix some notation. For $M_1\ge f > M_2\ge 0$, we set"*
  - `main.tex`, Section 3, definition of $\mathcal{A}(M_1, f, M_2)$ (line 312), Proposition 3.1 (lines 339–340), and Proposition 3.2: *"Fix $M_1\ge f>M_2\ge 0$"* and *"The quantity $\sup\{I_g:\; g\in\mathcal{A}(M_1,f,M_2)\}$ is equal to $f+(f-M_2)\log(\frac{M_1-M_2}{f-M_2})$."*

- **Note**:
  When $M_1 = f > M_2 \ge 0$, the threshold parameter $c = (f - M_2)/(M_1 - M_2)$ equals $1$, so the candidate extremal step function $g_0 = M_1 \mathbf{1}_{[0, c]} + M_2 \mathbf{1}_{(c, 1]}$ takes the constant value $g_0(t) = M_1 = f$ on all of $[0, 1]$ and fails the boundary condition $g_0(1) = M_2 < f$. Moreover, any decreasing function $g : [0, 1] \to [0, \infty)$ satisfying $g(0) = f$ and $\int_0^1 g(t)\,dt = f$ must satisfy $g(t) \le g(0) = f$ everywhere and $\int_0^1 (f - g(t))\,dt = 0$, hence $g(t) = f$ throughout $[0, 1)$, which contradicts left-continuity at $t = 1$ when $g(1) = M_2 < f$. Consequently, both $\mathcal{A}(f, f, M_2)$ and $\mathcal{C}_{X,\mathcal{T}}(f, f, M_2)$ are **empty** whenever $M_1 = f > M_2 \ge 0$, so the supremum over $\mathcal{C}_{X,\mathcal{T}}(f, f, M_2)$ is $\sup \emptyset$ (in $\mathbb{R}$, `sSup ∅ = 0`) rather than $f + (f - M_2)\log\!\left(\frac{M_1 - M_2}{f - M_2}\right) = f > 0$, and the universal convergence claim in Proposition 3.2 is vacuous in that boundary case. (The remaining boundary regime $M_1 = f = M_2 \ge 0$ is valid and yields constant functions $\phi = f$ a.e. with supremum $f$.)

- **Lean Counterexample (`Papers/arxiv_2104_03585/ExamplesAndErrata.lean`)**:
  - `Papers.arxiv_2104_03585.hardyAdmissibleClass_eq_empty_of_eq_left`: proves `HardyAdmissibleClass f f M₂ = ∅` for every $M_2 < f$.
  - `Papers.arxiv_2104_03585.admissibleClassWithEssInf_eq_empty_of_eq_left`: proves `AdmissibleClassWithEssInf μ f f M₂ = ∅` on every probability space $(X, \mathcal{A}, \mu)$ whenever $0 \le M_2 < f$.
  - `Papers.arxiv_2104_03585.unitInterval_boundary_counterexample`: instantiates both emptiness results on $([0, 1], \lambda|_{[0, 1]})$ with $M_1 = f = 2 > M_2 = 1$.

- **Sharp Amended Statements**:
  - `Papers.arxiv_2104_03585.sSup_hardyIntegral_eq` (`Papers/arxiv_2104_03585/HardyExtremal.lean`): states Proposition 3.1 under the strict inequality $M_1 > f > M_2 \ge 0$ (`hM₁ : f < M₁`, `hf : M₂ < f`, `hM₂ : 0 ≤ M₂`).
  - `Papers.arxiv_2104_03585.tendsto_ae_and_L1_of_tendsto_hardyIntegral` (`Papers/arxiv_2104_03585/HardyExtremal.lean`): states Proposition 3.2 under the same strict inequality $M_1 > f > M_2 \ge 0$.
  - `Papers.arxiv_2104_03585.sSup_integral_dyadicTreeMaximal_withEssInf_eq` (`Papers/arxiv_2104_03585/MainTheorem1.lean`): states Theorem 1.1 under the strict inequality $M_1 > f > M_2 \ge 0$.
  - `Papers.arxiv_2104_03585.sSup_integral_dyadicTreeMaximal_withEssInf_eq_of_eq` (`Papers/arxiv_2104_03585/MainTheorem1.lean`): proves the complementary degenerate case $M_1 = f = M_2 \ge 0$, where the supremum equals $f$.

### 2. Left-Continuity Hypothesis in Theorem 2.4 (Symmetrization Principle)

- **Compiled Source Location (`arXiv:2104.03585v2`)**:
  - `main.tex`, Section 2, Theorem 2.4 (lines 274–281) and definition of $\phi^*$ (line 256).

- **Note**:
  Theorem 2.4 is stated for *"decreasing $g : (0, 1] \to \mathbb{R}^+$"*, whereas line 256 defines the decreasing rearrangement $\phi^*$ as the unique decreasing and **left-continuous** function on $(0, 1]$ equimeasurable to $\phi$. Because $\phi^*$ is always left-continuous on $(0, 1]$, any decreasing function $g$ that is not left-continuous yields an empty admissible set $\{\phi : \phi^* = g\}$, making the supremum vacuous. The formalization (`Papers.arxiv_2104_03585.symmetrization_principle` and `Papers.arxiv_2104_03585.symmetrization_principle_real` in `Papers/arxiv_2104_03585/Symmetrization.lean`) explicitly includes the required left-continuity hypothesis `hg_left` on $g$ over $(0, 1]$.

### 3. Disjointification and Null-Overlap Exclusion in the Section 4 Tree-Truncation Remark

- **Compiled Source Location (`arXiv:2104.03585v2`)**:
  - `main.tex`, Section 4, Eq. (15) and the unnumbered tree-truncation Remark (lines 597–619).

- **Note**:
  Definition 2.1 allows each generation $\mathcal{T}_{(n)}$ of a measurable tree $\mathcal{T}$ to be a countably infinite family of almost pairwise disjoint sets whose pairwise intersections have measure zero rather than being strictly empty. On points lying in pairwise overlaps of $\mathcal{T}_{(n)}$, the naive indicator sum $\phi_n = \sum_{I \in \mathcal{T}_{(n)}} \mathrm{Av}_I(\phi)\chi_I$ can diverge and attainment of the maximal average in Eq. (15) can fail. In `Papers/arxiv_2104_03585/TreeTruncation.lean`, `treeTrunc` disjointifies the level-$n$ cover by assigning each point a single representative cell, and `treeTrunc_properties` proves attainment of Eq. (15) and pointwise monotone convergence $\mathcal{M}_{\mathcal{T}}\phi_n \uparrow \mathcal{M}_{\mathcal{T}}\phi$ off the measure-zero overlap set `treeOverlapNull T` (which yields dominated integral convergence in `Papers/arxiv_2104_03585/MainTheorem2.lean`).

### 4. Minor Typographical Notes in Section 2 and Section 4 (`arXiv:2104.03585v2`)

- **Lemma 2.3 (lines 267–270)**: The source statement writes *$(\mathcal{M}_{\mathcal{T}}f)^*(t)\le \frac{1}{t}\int_0^t\phi^*(u)\,du$*, where $f$ is a typographical slip for $\phi$; formalized faithfully as `leftDecreasingRearrangement_dyadicTreeMaximal_le` for all integrable measurable $\phi : X \to [0, \infty)$ without boundedness restrictions.
- **Corollary 4.4 proof (line 850)**: The proof text writes *"while in the case that $0<k\le \frac{f-M_2}{M_1-M_2}$"* for the second branch $\frac{f - M_2}{M_1 - M_2} < k \le 1$; the statement (`main.tex` lines 822–833) and formalization (`sSup_setIntegral_dyadicTreeMaximal_withEssInf_local_eq`) handle both branches exactingly, including the endpoint $k = 0$ (where the supremum is $0 = 0 \cdot M_1$).

## Source & Attribution

- **Title**: *An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator*
- **Author(s)**: Eleftherios N. Nikolidakis, Andreas G. Tolias
- **Copyright**: Copyright © 2021 Eleftherios N. Nikolidakis, Andreas G. Tolias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03585 (`arXiv:2104.03585v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 1–4 of `arXiv:2104.03585v2`, proving all definitions, intermediate lemmas, propositions, theorems, remarks, and corollaries of the paper inside `namespace Papers.arxiv_2104_03585` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Measurable Trees and the Dyadic Maximal Operator (Section 2)**:
   - Measurable tree structures $\mathcal{T}$ on atomless probability spaces $(X, \mathcal{A}, \mu)$, level decompositions $\mathcal{T}_n$, subtree restriction $\mathcal{T}_I$ with normalized conditional probability measure $\mu_I$, the dyadic maximal operator $\mathcal{M}_{\mathcal{T}}\phi$, and Melas's subfamily volume lemma (Lemma 2.2, `MeasurableTree.exists_aeDisjoint_subfamily_measure_eq`).
   - Decreasing rearrangement $\phi^*$ on $(0, 1]$, equimeasurability, Nikolidakis's maximal rearrangement inequality for arbitrary integrable $\phi \ge 0$ (Lemma 2.3, `leftDecreasingRearrangement_dyadicTreeMaximal_le`), and the Nikolidakis–Melas symmetrization principle (Theorem 2.4): proved unconditionally in $\mathbb{R}_{\ge 0}\infty$ without boundedness assumptions (`symmetrization_principle`) and in Bochner-integral form for integrable $g$ and integrable right-hand side (`symmetrization_principle_real`), via greedy level-by-level tree shell partitions (`TreeShellPartition`) and scale-preserving pullbacks from dyadic filtrations on atomless probability spaces.

2. **Extremal Problem for the Hardy Operator (Section 3)**:
   - The Hardy admissible class $\mathcal{A}(M_1, f, M_2)$ and functional $I_g = \int_0^1 t^{-1}\int_0^t g(u)\,du\,dt = \int_0^1 g(t)(-\log t)\,dt$.
   - The two-step extremal function $g_0 = M_1 \mathbf{1}_{[0, c]} + M_2 \mathbf{1}_{(c, 1]}$ with $c = (f - M_2)/(M_1 - M_2)$, exact variational identity for $I_{g_0} - I_g$, sharp upper bound and unique attainment (Proposition 3.1, `sSup_hardyIntegral_eq` and `eq_extremalStepFun_of_hardyIntegral_eq`), and near-extremal stability in both almost-everywhere and $L^1$ sense (Proposition 3.2, `tendsto_ae_and_L1_of_tendsto_hardyIntegral`).

3. **Sharp Global $L^1$ Estimate (Theorem 1.1, Sections 1–3)**:
   - For every measurable tree $\mathcal{T}$ on an atomless probability space $(X, \mathcal{A}, \mu)$ and all $M_1 > f > M_2 \ge 0$,
     $$\sup\left\{\int_X \mathcal{M}_{\mathcal{T}}\phi\,d\mu : \phi \in \mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)\right\} = f + (f - M_2)\log\!\left(\frac{M_1 - M_2}{f - M_2}\right)$$
     (`sSup_integral_dyadicTreeMaximal_withEssInf_eq`). The degenerate constant case $M_1 = f = M_2 \ge 0$ is proved separately in `sSup_integral_dyadicTreeMaximal_withEssInf_eq_of_eq`, and the boundary case $M_1 = f > M_2 \ge 0$ (where the admissible classes are empty) is documented in `## Formalization Notes`.

4. **Sharp Local $L^1$ Estimate (Theorem 1.2, Sections 1 and 4)**:
   - Monotone level crossing (Lemma 4.1, `exists_crossing_of_monotone`), superlevel integral bound (Lemma 4.2, `setLIntegral_le_of_subset_superlevel` and its Bochner specialization `setIntegral_le_of_subset_superlevel`), entropy-ratio inequalities, finite-generation tree truncations $\phi_n$ (`treeTrunc`), subtree conditional measure reductions (`SubtreeMaximal`), and the sharp local estimate (`sSup_setIntegral_dyadicTreeMaximal_eq`): for all $0 < f \le M$ and $k \in (0, 1]$,
     $$\sup\left\{\int_K \mathcal{M}_{\mathcal{T}}\phi\,d\mu : \phi \in \mathcal{C}_{X,\mathcal{T}}(M, f),\; \mu(K) = k\right\} = \begin{cases} k M & \text{if } 0 < k \le \frac{f}{M}, \\ f + f\log\!\left(\frac{M k}{f}\right) & \text{if } \frac{f}{M} < k \le 1. \end{cases}$$

5. **Zero Essential Infimum Remark and Local Corollary (Remark 4.3 and Corollary 4.4, Section 4)**:
   - For $0 < f < M$ and $0 < k \le 1$, imposing $\mathrm{ess\,inf}_X \phi = 0$ leaves the supremum in Theorem 1.2 unchanged (`sSup_setIntegral_dyadicTreeMaximal_essInf_zero_eq`).
   - By shifting $\phi \mapsto \phi - M_2$, for all $0 \le M_2 < f < M_1$ and $0 \le k \le 1$,
     $$\sup\left\{\int_K \mathcal{M}_{\mathcal{T}}\phi\,d\mu : \phi \in \mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2),\; \mu(K) = k\right\} = \begin{cases} k M_1 & \text{if } 0 \le k \le \frac{f - M_2}{M_1 - M_2}, \\ f - M_2(1 - k) + (f - M_2)\log\!\left(\frac{(M_1 - M_2)k}{f - M_2}\right) & \text{if } \frac{f - M_2}{M_1 - M_2} < k \le 1 \end{cases}$$
     (`sSup_setIntegral_dyadicTreeMaximal_withEssInf_local_eq`).

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2104_03585/Trees.lean` | Section 2 (Definition 2.1, Lemma 2.2) | `MeasurableTree`, `treeLevel`, `dyadicTreeMaximal`, `dyadicTreeMaximalReal`, `subtreeMeasure`, `MeasurableTree.restrict`, `MeasurableTree.exists_aeDisjoint_subfamily_measure_eq` |
| `Papers/arxiv_2104_03585/HardyExtremal.lean` | Section 3 (Proposition 3.1, Proposition 3.2) | `HardyAdmissibleClass`, `hardyIntegral`, `extremalStepFun`, `hardyIntegral_eq_integral_neg_log`, `sSup_hardyIntegral_eq`, `eq_extremalStepFun_of_hardyIntegral_eq`, `tendsto_ae_and_L1_of_tendsto_hardyIntegral` |
| `Papers/arxiv_2104_03585/Rearrangement.lean` | Section 2 (Lemma 2.3 & Theorem 2.4 upper bound) | `leftDecreasingRearrangement`, `equimeasurable_leftDecreasingRearrangement`, `integral_leftDecreasingRearrangement_eq`, `leftDecreasingRearrangement_dyadicTreeMaximal_le`, `symmetrization_principle_le`, `symmetrization_principle_real_le` |
| `Papers/arxiv_2104_03585/AtomlessRealization.lean` | Section 2 | `DyadicFiltration`, `exists_dyadicFiltration`, `dyadicUniformRV`, `atomPullback` |
| `Papers/arxiv_2104_03585/TreeShellPartition.lean` | Section 2 | `TreeShellPartition`, `exists_treeShellPartition` |
| `Papers/arxiv_2104_03585/Symmetrization.lean` | Section 2 (Theorem 2.4) | `exists_dyadicRealization_at_scale`, `symmetrization_principle`, `symmetrization_principle_real` |
| `Papers/arxiv_2104_03585/MainTheorem1.lean` | Sections 1–3 (Theorem 1.1) | `AdmissibleClassWithEssInf`, `AdmissibleClass`, `sSup_integral_dyadicTreeMaximal_withEssInf_eq`, `sSup_integral_dyadicTreeMaximal_withEssInf_eq_of_eq` |
| `Papers/arxiv_2104_03585/TreeTruncation.lean` | Section 4 (Lemma 4.1, Lemma 4.2, Eq. (15)) | `exists_crossing_of_monotone`, `setLIntegral_le_of_subset_superlevel`, `setLIntegral_ofReal_le_of_subset_superlevel`, `setIntegral_le_of_subset_superlevel`, `tsum_mul_log_div_le`, `treeTrunc`, `treeTrunc_properties` |
| `Papers/arxiv_2104_03585/SubtreeMaximal.lean` | Section 4 | `setIntegral_subtreeMeasure_of_nonneg`, `subtree_maximal_setIntegral_le`, `family_maximal_setIntegral_le` |
| `Papers/arxiv_2104_03585/MainTheorem2.lean` | Sections 1, 4 (Theorem 1.2) | `sSup_setIntegral_dyadicTreeMaximal_eq` |
| `Papers/arxiv_2104_03585/RemarkAndCorollary.lean` | Section 4 (Remark 4.3, Corollary 4.4) | `sSup_setIntegral_dyadicTreeMaximal_essInf_zero_eq`, `sSup_setIntegral_dyadicTreeMaximal_withEssInf_local_eq` |
| `Papers/arxiv_2104_03585/ExamplesAndErrata.lean` | Validation & Formalization notes | `unitIntervalMeasure`, `classicalDyadicTree`, `classicalDyadicTree_nonvacuous_sharp_values`, `hardyAdmissibleClass_eq_empty_of_eq_left`, `admissibleClassWithEssInf_eq_empty_of_eq_left`, `unitInterval_boundary_counterexample` |
