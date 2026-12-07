# Rough Cauchy Sequences in a Cone Metric Space (`arXiv:2107.11343v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rahul Mondal, *"Rough Cauchy sequences in a cone metric space"*
(`arXiv:2107.11343v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record one omitted standing hypothesis in `arXiv:2107.11343v1` (Rahul Mondal,
*"Rough Cauchy sequences in a cone metric space"*, 2021-07-23), together with its machine-checked
counterexample on $\ell^2(\mathbb{N})$ and amended statement.

### 1. Solid-Cone Condition `(interior P).Nonempty` in Section 2 (p. 3) and Theorem 3.5 (p. 4)

- **Source location (`arXiv:2107.11343v1`)**:
  - `main.tex`, Section 2, line 93 (p. 3): *"Let $(X, d)$ be a cone metric space with normal cone
    $P$ and normal constant $k$. Then from [3] we can say for every $\epsilon > 0$, we can choose
    $c \in E$ with $c \in \mathrm{int}\,P$ and $k \|c\| < \epsilon$..."*
  - `main.tex`, Section 3, Theorem 3.5, lines 147–153 (p. 4): *"Let $(X, d)$ be a cone metric
    space with normal cone $P$ and normal constant $k$. If a sequence $\{x_n\}$ in $(X, d)$ is
    $r$-Cauchy and also converges to $x$ in $X$ then the sequence $\{d(x_n, x) - r\}$ converges to
    $0$ in $E$, provided that $\{d(x_n, x) - r\}$ is a sequence in $P$."*
- **Mathematical explanation**:
  In Huang and Zhang, *"Cone metric spaces and fixed point theorems of contractive mappings"*, J.
  Math. Anal. Appl. 332 (2007), 1468–1476 (p. 1469), the solid-cone condition
  $\mathrm{int}\,P \neq \emptyset$ is stated as a separate standing assumption after defining a
  cone in a real Banach space. In `arXiv:2107.11343v1`, Definition 2.2 (lines 66–70) and the
  standing convention in Definition 2.3 (lines 75–80) define a cone $P \subseteq E$ by closedness,
  $P \neq \emptyset$, $P \neq \{0\}$, closure under nonnegative linear combinations, and
  pointedness $P \cap (-P) = \{0\}$, without assuming $\mathrm{int}\,P \neq \emptyset$.

  Theorems 3.1, 3.2, 3.3 (where the explicit hypothesis $0 \ll_P r$ already places
  $r \in \mathrm{int}\,P$), and 3.4 hold without assuming $\mathrm{int}\,P \neq \emptyset$. By
  contrast, in an infinite-dimensional real Banach space, a closed pointed normal cone satisfying
  Definition 2.2 can have empty interior. Specifically, on the real Hilbert space
  $E = X = \ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`), the coordinatewise nonnegative cone
  $P_{\ell^2} = \{u \in \ell^2(\mathbb{N}) : \forall i \in \mathbb{N},\; u_i \ge 0\}$ is closed,
  nonempty, distinct from $\{0\}$, pointed, normal with constant $k = 1$, and symmetrically normal
  with constant $k = 1$, and $d_{\ell^2}(u, v)_i = |u_i - v_i|$ defines a cone metric on
  $\ell^2(\mathbb{N})$, yet $\mathrm{int}\,P_{\ell^2} = \emptyset$. Consequently:
  1. No $c \in \mathrm{int}\,P_{\ell^2}$ with $k \|c\| < \epsilon$ exists for $\epsilon = 1$.
  2. At the admissible rough radius $r = 0$ (`IsRoughRadius posConeLpTwo 0`), the constant standard
     basis sequence $x_n = e_0 = (1, 0, 0, \dots)$ is $0$-Cauchy and converges to $0$ in
     $(\ell^2(\mathbb{N}), d_{\ell^2})$ (since universal quantification over
     $c \in \mathrm{int}\,P_{\ell^2} = \emptyset$ holds vacuously), and
     $d_{\ell^2}(x_n, 0) - 0 = e_0 \in P_{\ell^2}$ for all $n \in \mathbb{N}$, whereas
     $\|d_{\ell^2}(x_n, 0) - 0\|_2 = \|e_0\|_2 = 1 \not\to 0$ in $\ell^2(\mathbb{N})$.
  (Note also that over any solid normal cone, the hypotheses of Theorem 3.5 force $r \in P$ and
  $-r \in P$, hence $r = 0$, as formalized in
  `Papers.arxiv_2107_11343.eq_zero_of_isRoughCauchySeq_of_convergesTo_of_sub_mem`.)
- **Lean counterexamples**:
  - `Papers.arxiv_2107_11343.not_exists_mem_interior_mul_norm_lt_posConeLpTwo`
    (`Papers/arxiv_2107_11343/Examples.lean`)
  - `Papers.arxiv_2107_11343.counterexample_tendsto_sub_zero_posConeLpTwo`
    (`Papers/arxiv_2107_11343/Examples.lean`)
- **Amended Lean statements**:
  - `ConeMetric.exists_mem_interior_mul_norm_lt`
    (`PaperLib/Topology/MetricSpace/ConeMetricSpace/Basic.lean`), adding `(hsolid : (interior P).Nonempty)`.
  - `Papers.arxiv_2107_11343.tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo`
    (`Papers/arxiv_2107_11343/RoughCauchy.lean`), adding `(hsolid : (interior P).Nonempty)` and
    instantiated non-vacuously on $C([0, 1], \mathbb{R})$ in
    `Papers.arxiv_2107_11343.benchmark_tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo`
    (`Papers/arxiv_2107_11343/Examples.lean`).

## Source & Attribution

- **Title**: Rough Cauchy sequences in a cone metric space
- **Author**: Rahul Mondal
- **Copyright**: Copyright © 2021 Rahul Mondal (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2107.11343 (formalized version: `arXiv:2107.11343v1`,
  2021-07-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind as set
  forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2107_11343/*.lean`) and
  companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:2107.11343v1`, translating its definitions, statements, and proofs into machine-checked
  Lean 4 code. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary properties, remarks, and theorems of
`arXiv:2107.11343v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero additional axioms:

- **Section 2 (Preliminaries)**: Phu $r$-convergence and $r$-Cauchy sequences in seminormed groups
  (Definition 2.1), Huang–Zhang cones in real normed and Banach spaces (Definition 2.2), induced
  partial order $\le_P$, strict order $<_P$, and strict interior order $\ll_P$, normal and
  symmetrically normal cones, cone metric spaces (Definition 2.3), cone sequential convergence
  (Definition 2.4), interior scaling and additive absorption, connectedness of real normed spaces,
  irreflexivity $0 \notin \mathrm{int}(P)$, open-ball perturbation around interior points,
  existence of arbitrarily small-norm interior elements in solid cones, and rough convergence in
  cone metric spaces (Definition 2.5).
- **Section 3 ($r$-Cauchy Sequences in a Cone Metric Space)**: Cauchy sequences (Definition 3.1),
  $r$-Cauchy sequences (Definition 3.2) and coincidence at $r = 0$ with Cauchyness, Theorem 3.1
  ($(r / 2)$-convergent implies $r$-Cauchy), cone-bounded sequences and Theorem 3.2 (bounded
  implies $r$-Cauchy for an admissible rough radius), condition $(*)$ and Theorem 3.3
  ($(r / (2 k^2))$-Cauchy pairs with $0 \ll_P r$ have $\|r\|$-Cauchy distance sequences in $E$),
  Theorem 3.4 (invariance of $r$-Cauchyness under $d(x_n, y_n) \to 0$), and Theorem 3.5
  (convergence of $d(x_n, x) - r \to 0$ in $E$ over solid normal cones, with explicit hypothesis
  `(interior P).Nonempty` documented in `## Formalization Notes`).
- **Infinite-Dimensional Banach-Space Benchmarks**: Concrete verification of all hypotheses of
  Theorems 3.1–3.5 on the infinite-dimensional real Banach space $C([0, 1], \mathbb{R})$ with
  pointwise nonnegative cone and modulus cone metric, alongside non-solid normal cone
  counterexamples on $\ell^2(\mathbb{N})$.

## Module Mapping

| Source section (`arXiv:2107.11343v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2, Definition 2.1 | `PaperLib/Topology/MetricSpace/ConeMetricSpace/Basic.lean` | `NormedRough.RoughConvergesTo`, `NormedRough.IsRoughConvergent`, `NormedRough.IsRoughCauchySeq` |
| Section 2, Definition 2.2 & cone orderings | `PaperLib/Topology/MetricSpace/ConeMetricSpace/Basic.lean` | `ConeMetric.IsCone`, `ConeMetric.coneLe`, `ConeMetric.coneLt`, `ConeMetric.coneLl`, `ConeMetric.IsNormalConeWith`, `ConeMetric.IsSymmetricNormalWith` |
| Section 2, Definitions 2.3–2.4 & preliminary facts | `PaperLib/Topology/MetricSpace/ConeMetricSpace/Basic.lean` | `ConeMetric.IsConeMetric`, `ConeMetric.ConvergesTo`, `ConeMetric.smul_mem_interior_of_pos`, `ConeMetric.add_mem_interior_of_mem_left`, `ConeMetric.connectedSpace_normedSpace`, `ConeMetric.IsCone.zero_notMem_interior`, `ConeMetric.exists_norm_lt_imp_sub_mem_interior`, `ConeMetric.exists_mem_interior_mul_norm_lt` |
| Section 2, Definition 2.5 | `Papers/arxiv_2107_11343/RoughCauchy.lean` | `Papers.arxiv_2107_11343.IsRoughRadius`, `Papers.arxiv_2107_11343.RoughConvergesTo`, `Papers.arxiv_2107_11343.IsRoughConvergent` |
| Section 3, Definitions 3.1–3.2 & Remark | `PaperLib/Topology/MetricSpace/ConeMetricSpace/Basic.lean`, `Papers/arxiv_2107_11343/RoughCauchy.lean` | `ConeMetric.IsCauchySeq`, `Papers.arxiv_2107_11343.IsRoughCauchySeq`, `Papers.arxiv_2107_11343.isRoughCauchySeq_zero_iff` |
| Section 3, Theorems 3.1–3.5 | `Papers/arxiv_2107_11343/RoughCauchy.lean` | `Papers.arxiv_2107_11343.isRoughCauchySeq_of_half_isRoughConvergent`, `Papers.arxiv_2107_11343.exists_isRoughCauchySeq_of_isBoundedSeq`, `Papers.arxiv_2107_11343.isRoughCauchySeq_dist_of_isRoughCauchySeq`, `Papers.arxiv_2107_11343.isRoughCauchySeq_iff_of_tendsto_zero`, `Papers.arxiv_2107_11343.tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo` |
| Banach-space models & solidness analysis | `PaperLib/Topology/MetricSpace/ConeMetricSpace/Instances.lean`, `Papers/arxiv_2107_11343/Examples.lean` | `ConeMetric.isConeMetric_absSubContinuousMap`, `Papers.arxiv_2107_11343.benchmark_isRoughCauchySeq_dist_of_isRoughCauchySeq`, `Papers.arxiv_2107_11343.not_exists_mem_interior_mul_norm_lt_posConeLpTwo`, `Papers.arxiv_2107_11343.counterexample_tendsto_sub_zero_posConeLpTwo` |
