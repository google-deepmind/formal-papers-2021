# Formalization of `arXiv:2110.07015`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below document two statement discrepancies observed while formalizing the compiled source `main.tex` (Hui Ouyang, *Weak and Strong Convergence of Generalized Proximal Point Algorithms with Relaxed Parameters*, `arXiv:2110.07015`, manuscript dated March 27, 2022; arXiv publication date 2021-10-13). Both discrepancies occur in Example 4.6 (``), and both are accompanied by compiling Lean counterexamples and proved amended statements in `Papers/arxiv_2110_07015/StrongConvergenceExamples.lean`.

### 1. Example 4.6(1): Stepsize `c_k = k` at `k = 0` (`main.tex:1917`)

- **Compiled source statement** (`main.tex:1917`, `` item (1)):
  Sets $(\forall k \in \mathbb{N})\; \alpha_k = \frac{1}{k+3}$, $\beta_k = \frac{1}{k+2}$, $\gamma_k = \frac{k}{k+2}$, $\delta_k \equiv 1$, $c_k = k$, and $\|e_k\| \le \frac{1}{(k+2)^2}$, and invokes Theorem 4.4(i) to conclude $x_k \to P_{\mathrm{zer}\,A} u$.
- **Note**:
  Section 1 (`main.tex:211`) defines $\mathbb{N} = \{0, 1, 2, \dots\}$, and `main.tex:233` requires the stepsize sequence to satisfy $(\forall k \in \mathbb{N})\; c_k \in \mathbb{R}_{++}$, i.e., $c_k > 0$. Setting $c_k = k$ yields $c_0 = 0 \notin \mathbb{R}_{++}$, outside the standing stepsize domain of the algorithm and Theorem 4.4(i).
- **Lean verification of the failure**:
  `Papers.arxiv_2110_07015.not_pos_stepsize_example1_verbatim` proves `¬ (∀ k : ℕ, (0 : ℝ) < (k : ℝ))`.
- **Amended statements**:
  Both shifted indexing ($c_k = k + 1$ for all $k \in \mathbb{N}$) and replacing $c_0$ with any positive value ($c_k > 0$ for all $k \in \mathbb{N}$ and $c_k = k$ for $k \ge 1$) restore $c_k \in \mathbb{R}_{++}$ and $c_k \to \infty$, yielding $x_k \to P_{\mathrm{zer}\,A} u$ by Theorem 4.4(i). These are proved in `Papers.arxiv_2110_07015.tendsto_nearestPointProj_zeroSet_example1` and `Papers.arxiv_2110_07015.tendsto_nearestPointProj_zeroSet_example1_tail`.

### 2. Example 4.6(3): Choice `β_k = γ_k = k / (2(k+2))` (`main.tex:1919`)

- **Compiled source statement** (`main.tex:1919`, `` item (3)):
  Sets $(\forall k \in \mathbb{N})\; \alpha_k = \frac{1}{k+3}$, $\beta_k = \gamma_k = \frac{k}{2(k+2)}$, $\delta_k \equiv 1$, $c_k \equiv c \in \mathbb{R}_{++}$, and $\|e_k\| \le \frac{1}{(k+2)^2}$, and invokes Theorem 4.5(iii) (``) to conclude $x_k \to P_{\mathrm{zer}\,A} u$.
- **Note**:
  With $\beta_k = \gamma_k = \frac{k}{2(k+2)}$, we have $1 - \beta_k - \gamma_k = \frac{2}{k+2}$ and
  $$1 - \alpha_k - \beta_k - \gamma_k = \frac{2}{k+2} - \frac{1}{k+3} = \frac{k+4}{(k+2)(k+3)} \ge \frac{1}{k+2}.$$
  Consequently, $\sum_{k=0}^\infty |1 - \alpha_k - \beta_k - \gamma_k| = \infty$ and
  $$\frac{1 - \alpha_k - \beta_k - \gamma_k}{1 - \beta_k - \gamma_k} = \frac{k+4}{2(k+3)} \longrightarrow \frac{1}{2} \neq 0,$$
  so both the summability and ratio-convergence hypotheses of Theorem 4.5(iii) fail. Moreover, the conclusion $x_k \to P_{\mathrm{zer}\,A} u$ itself fails under these parameters.
- **Lean counterexamples**:
  In `Papers/arxiv_2110_07015/StrongConvergenceExamples.lean`:
  - `Papers.arxiv_2110_07015.not_summable_psi_example3_verbatim` proves `¬ Summable (fun k ↦ |1 - α k - β k - γ k|)`.
  - `Papers.arxiv_2110_07015.tendsto_ratio_example3_verbatim` proves `(1 - α k - β k - γ k) / (1 - β k - γ k) → 1 / 2`.
  - `Papers.arxiv_2110_07015.counterexample_example3_verbatim` instantiates the canonical real Hilbert space $H = \mathbb{R}$ (`[Nontrivial ℝ]`), the maximally monotone operator $A = \mathrm{ofFun}\,0$ ($\mathrm{zer}\,A = \mathbb{R} \neq \varnothing$), $c_k \equiv 1 \in \mathbb{R}_{++}$, $u = 1$, $x_0 = 1$, $e_k \equiv 0$, and the verbatim parameters of Example 4.6(3). Here $P_{\mathrm{zer}\,A} u = 1$, whereas $x_1 = \frac{1}{3}$ and $x_{k+1} = \frac{1}{k+3} + \frac{k}{k+2} x_k \le \frac{1}{2}$ for every $k \ge 1$, so $x_k \not\to P_{\mathrm{zer}\,A} u$.
- **Formalized statement**:
  Replacing $\beta_k = \gamma_k = \frac{k}{2(k+2)}$ by $\beta_k = \gamma_k = \frac{k+1}{2(k+2)}$ (as in Example 4.6(2) on the preceding line) gives $1 - \beta_k - \gamma_k = \frac{1}{k+2}$, $1 - \alpha_k - \beta_k - \gamma_k = \frac{1}{(k+2)(k+3)}$, and $\frac{1 - \alpha_k - \beta_k - \gamma_k}{1 - \beta_k - \gamma_k} = \frac{1}{k+3} \to 0$, while keeping $\alpha_k + \beta_k + \gamma_k = 1 - \frac{1}{(k+2)(k+3)} \neq 1$, $\beta_k + \gamma_k = \frac{k+1}{k+2} \neq 1$, and $\beta_k + \gamma_k + \delta_k = \frac{2k+3}{k+2} \neq 1$ (preserving `main.tex:1908–1912`). Strong convergence $x_k \to P_{\mathrm{zer}\,A} u$ holds by Theorem 4.5(iii) and is proved in `Papers.arxiv_2110_07015.tendsto_nearestPointProj_zeroSet_example3`.

## Source & Attribution

- **Title**: *Weak and Strong Convergence of Generalized Proximal Point Algorithms with Relaxed Parameters*
- **Author(s)**: Hui Ouyang
- **Copyright**: Copyright © 2021 Hui Ouyang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07015 (`arXiv:2110.07015v2`, manuscript dated March 27, 2022; arXiv publication date 2021-10-13); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization of the compiled LaTeX source (`main.tex`, manuscript dated March 27, 2022), isolated inside `namespace Papers.arxiv_2110_07015`. All definitions, preliminaries, propositions, theorems, examples, and literature-comparison remarks in Sections 2–4 are proved **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Two statement discrepancies in Example 4.6(1) and Example 4.6(3) (``) are documented with compiling Lean counterexamples and proved amended formulations in `## Formalization Notes` and [`Papers/arxiv_2110_07015/StrongConvergenceExamples.lean`](Papers/arxiv_2110_07015/StrongConvergenceExamples.lean).

## Canonical Upstream Carriers

All definitions and theorems are stated directly on shared canonical types from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Maximally monotone operators and resolvents**: `MonotoneOperator.IsMaximalMonotone`, `MonotoneOperator.zeroSet`, `MonotoneOperator.resolvent`, `MonotoneOperator.yosidaApprox`, `MonotoneOperator.opAdd`, `MonotoneOperator.ofFun`, `MonotoneOperator.indicatorEReal`, and Minty's theorem / resolvent identities from `PaperLib.Optimization.MonotoneOperator.{MaximalMonotone,Yosida,ResolventCalculus,Perturbation,JointResolvent}`.
- **Projections and normal cones**: `Metric.nearestPointProj`, `VariationalAnalysis.convexNormalCone`, `VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj`, and `VariationalAnalysis.mem_convexNormalCone_iff_proj_eq` from `PaperLib.Optimization.VariationalAnalysis.HilbertClarke`.
- **Firmly nonexpansive operators and recurrences**: `IsFirmlyNonexpansive`, `IsFejerMonotone`, and `XuRecurrence` results from `PaperLib.Analysis.FormalizedPaper.{FirmlyNonexpansive,FejerMonotone,XuRecurrence}`.
- **Weak topology on Hilbert spaces**: `WeakSpace ℝ H`, `toWeakSpace ℝ H`, and weak sequential compactness / boundedness from `TauCeti.Topology.Algebra.Module.WeakSpace` and `TauCeti.Analysis.Normed.Module.WeakSpace.{Bounded,SeqCompact}`.
- **Subdifferentials**: `TauCeti.subdifferential` and maximal monotonicity of `opAdd` perturbations with indicator functions of closed balls.

## Section-to-Module Mapping

| Source section & labels (`main.tex`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 2: Limits of sequences (`fact:sequence:sk`, `lemma:alphabetaleq`, `prop:tkleq`, `fact:sequence:ukvk`, `fact:SequenceConverg`, `fact:x+y`) | [`Sequences.lean`](Papers/arxiv_2110_07015/Sequences.lean) | `xu_2002_lem2_5`, `sum_prod_mul_le_one_sub_prod`, `seq_rec_bounded_of_*`, `seq_rec_tendsto_zero_of_*`, `suzuki_2005_lem2_2`, `tendsto_liminf_of_le_add_summable`, `norm_add_sq_le_*` |
| Section 2: Resolvents, weak cluster points & Opial (`defn:ResolventApproxi`, `fact:resolvent`, `fact:ineqJIden`, `fact:ineqTIden`, `fact:ineqJ`, `prop:less1weakcluster`, `prop:weakclusterCBAR`, `prop:ykJckykto0`, `fact:weakconveRockEcks`, `prop:weakcluster:Pu`) | [`ResolventAndCluster.lean`](Papers/arxiv_2110_07015/ResolventAndCluster.lean) | `weakSeqClusterPts`, `reflectedResolvent`, `zeroSet_ofFun_yosidaApprox`, `resolvent_id_relation`, `norm_reflectedResolvent_sub_le`, `norm_resolvent_sub_le_two_mul`, `tendsto_toWeakSpace_of_weakSeqClusterPts_subset`, `limsup_inner_nearestPointProj_zeroSet_le_zero`, Opial criteria |
| Section 2: Closed-ball operator truncation (`prop:AAtilde`, `prop:tildeAzerA`) | [`BallTruncation.lean`](Papers/arxiv_2110_07015/BallTruncation.lean) | `subdifferential_indicatorEReal_closedBall`, `isMaximalMonotone_opAdd_closedBall`, `nonempty_zeroSet_opAdd_closedBall`, `resolvent_opAdd_closedBall_eq`, `exists_opAdd_closedBall_prop` |
| Section 3: GPPA iteration & boundedness (`eq:xk+1`, `leamma:xkTk`, `lemma:xk+1-p`, `prop:xkbounded`, `prop:xkboundedalphak`) | [`AlgorithmAndBoundedness.lean`](Papers/arxiv_2110_07015/AlgorithmAndBoundedness.lean) | `gppaIter`, `gppaIter_succ_reflectedResolvent`, `norm_gppaIter_succ_sub_le`, `norm_gppaIter_succ_sub_sq_le_*`, `isBounded_range_gppaIter`, `isBounded_range_gppaIter_of_pos` |
| Section 3: Asymptotic regularity (`prop:Jckboundedweakcluster`, `prop:Rockafellar`, `prop:xk-Jckto0`) | [`AsymptoticRegularity.lean`](Papers/arxiv_2110_07015/AsymptoticRegularity.lean) | `isBounded_resolvent_gppaIter`, `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_tendsto`, `_of_summable`, `_of_liminf_pos` |
| Section 3: Xu–Wang-type asymptotic regularity (`prop:weakclustersXY`) | [`AsymptoticRegularityXY.lean`](Papers/arxiv_2110_07015/AsymptoticRegularityXY.lean) | `isBounded_resolvent_gppaIter_of_limsup_abs_lt_one`, `tendsto_gppaIter_sub_resolvent_zero_of_limsup`, `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_limsup` |
| Section 3: Variation-based asymptotic regularity (`prop:weakclustersxkJck`, `prop:xk+1xkJckto0`) | [`AsymptoticRegularityVariation.lean`](Papers/arxiv_2110_07015/AsymptoticRegularityVariation.lean) | `tendsto_gppaIter_sub_resolvent_zero_of_var`, `_of_step_var`, `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_var`, `_of_step_var` |
| Section 3: Boundedness equivalences (`Theorem:ZerBounded`, `theorem:ZerBoundedIFF`) | [`BoundednessEquiv.lean`](Papers/arxiv_2110_07015/BoundednessEquiv.lean) | `zeroSet_nonempty_iff_isBounded_gppaIter`, `isBounded_gppaIter_of_relaxed`, `zeroSet_nonempty_iff_isBounded_gppaIter_of_relaxed` |
| Section 4: Weak convergence (`theorem:WeakConverg`, `remark:WeakConvergence` (1)–(5)) | [`WeakConvergence.lean`](Papers/arxiv_2110_07015/WeakConvergence.lean) | `tendsto_toWeakSpace_gppaIter`, `_rockafellar`, `_xu2002`, `_yaonoor2008`, `_ecksteinBertsekas1992`, `_marinoXu2004` |
| Section 4: Strong convergence (`prop:StrongConver`, `theorem:StrongConvergence`, `theorem:StrongConvergence:YS`) | [`StrongConvergence.lean`](Papers/arxiv_2110_07015/StrongConvergence.lean) | `tendsto_nearestPointProj_zeroSet_of_isBounded`, `tendsto_nearestPointProj_zeroSet`, `tendsto_nearestPointProj_zeroSet_ys` |
| Section 4: Specific instances & literature comparisons (`example:SpecificInstances` (1)–(3), `reamark:StrongConvergence` (1)–(5)) | [`StrongConvergenceExamples.lean`](Papers/arxiv_2110_07015/StrongConvergenceExamples.lean) | `tendsto_nearestPointProj_zeroSet_example1` (`_tail`, `not_pos_stepsize_example1_verbatim`), `_example2`, `_example3` (and verbatim counterexamples), `_xu2002`, `_yaonoor2008`, `_wang2011`, `_boikanyoMorosanu2010`, `_marinoXu2004`, `_yaoShahzad2012` |
