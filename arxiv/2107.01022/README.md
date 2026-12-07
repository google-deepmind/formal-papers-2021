# My Last Fixed Point Theorem (`arXiv:2107.01022v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lech Pasicki, *"My last fixed point theorem"* (`arXiv:2107.01022v3`,
MSC 54H25).

## Source & Attribution

- **Title**: *My last fixed point theorem*
- **Author(s)**: Lech Pasicki
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.01022 (`arXiv:2107.01022v3`); arXiv math.GM (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, contractive conditions, intermediate convergence steps, the
main fixed-point theorem, and the Banach contraction corollary of `arXiv:2107.01022v3`. All
theorems—including the orbit $0$-Cauchy and $0$-convergence theorem cited from Pasicki
(*Topology Appl.* 282 (2020), Theorem 6.6)—are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `PaperLib.Topology.MetricSpace.FeltMetric` (`PaperLib/Topology/MetricSpace/FeltMetric.lean`):
  General theory of felt metric spaces (`Metric.FeltMetricSpace`), open-ball topologies
  (`Metric.FeltMetricSpace.ballTopologicalSpace`), $0$-Cauchy sequences
  (`Metric.IsZeroCauchySeq`), $0$-completeness (`Metric.ZeroCompleteSpace`), $0$-continuity
  (`Metric.ZeroContinuousAt`, `Metric.ZeroContinuous`), the canonical bridge from `MetricSpace`,
  and a non-metric $0$-complete felt metric witness on $\mathbb{R}$.
- `Papers.arxiv_2107_01022.Main` (`Papers/arxiv_2107_01022/Main.lean`):
  Pasicki's contractive conditions `(2)` and `(3)`, their equivalence, nonexpansiveness at positive
  felt distance, $0$-Cauchy and $0$-convergence of asymptotically regular Picard iterates,
  Pasicki's fixed-point theorem, the Banach contraction corollary, and concrete non-degenerate
  witnesses on $\mathbb{R}$.
- `Papers.arxiv_2107_01022` (`Papers/arxiv_2107_01022.lean`):
  Root export module.

## Main Declarations

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1: felt metric, ball topology, $0$-completeness, $0$-continuity | `Metric.FeltMetricSpace`, `Metric.FeltMetricSpace.ballTopologicalSpace`, `Metric.IsZeroCauchySeq`, `Metric.ZeroCompleteSpace`, `Metric.ZeroContinuousAt`, `Metric.ZeroContinuous` |
| Equation `(2)` | `Papers.arxiv_2107_01022.PasickiCond2` |
| Equation `(3)` | `Papers.arxiv_2107_01022.PasickiCond3` |
| Equivalence of `(2)` and `(3)` & nonexpansiveness | `Papers.arxiv_2107_01022.pasickiCond2_iff_pasickiCond3`, `Papers.arxiv_2107_01022.feltDist_le_of_pasickiCond3`, `Papers.arxiv_2107_01022.feltDist_le_of_pasickiCond2` |
| Orbit $0$-convergence (`[p40, Theorem 6.6]`) | `Papers.arxiv_2107_01022.isZeroCauchySeq_iterate_of_pasickiCond3`, `Papers.arxiv_2107_01022.exists_tendsto_feltDist_zero_of_pasickiCond3` |
| Equation `(4)` | `Papers.arxiv_2107_01022.tendsto_abs_feltDist_iterate_sub_zero` |
| Theorem 2: Pasicki's fixed-point theorem | `Papers.arxiv_2107_01022.pasicki_fixed_point`, `Papers.arxiv_2107_01022.pasicki_fixed_point_of_cond2`, `Papers.arxiv_2107_01022.pasicki_fixed_point_of_cond3` |
| Concluding remark: Banach contraction corollary | `Papers.arxiv_2107_01022.pasickiCond3_of_contraction`, `Papers.arxiv_2107_01022.banach_fixed_point_feltMetric_iterate`, `Papers.arxiv_2107_01022.banach_fixed_point_feltMetric` |
