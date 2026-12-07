# Formalization of *Compactness with ideals* (`arXiv:2107.00050v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manoranjan Singha and Sima Roy, *Compactness with ideals* (`arXiv:2107.00050v1`, submitted 2021-06-30; compiled source in `main.tex`).

## Formalization Notes

Notes on two statements in Manoranjan Singha and Sima Roy, *Compactness with ideals* (`arXiv:2107.00050v1`, submitted 2021-06-30, `main.tex`), where additional hypotheses are needed for the full stated equivalences to hold. Each item below is accompanied by a verified counterexample formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2107_00050`.

### 1. Coordinatewise $\mathcal{I}^*$-convergence in infinite products (Theorem 2.25)

- **Compiled source statement** (`main.tex`, Theorem 2.25):
  > A sequence $(x_n)_{n\in\mathbb{N}}$ in product space $X = \prod_{\lambda\in\Lambda} X_\lambda$ $\mathcal{I}^*$-converges to $x \in X$ if and only if $\pi_\lambda(x_n) \to_{\mathcal{I}^*} \pi_\lambda(x)$, $\lambda \in \Lambda$.
- **Note**:
  - The forward (projection) direction holds for arbitrary index sets $\Lambda$ and arbitrary ideals (`CompactnessBasic.lean`: `TendstoStar.eval_pi`), and the full equivalence holds when $\Lambda$ is finite (`tendstoStar_pi_iff_of_finite`) or when $\mathcal{I} = \mathcal{I}_0 = \mathrm{cofinal}\,\mathbb{N}$ (`tendstoStar_cofinal_pi_iff`).
  - For infinite index sets $\Lambda$, coordinatewise $\mathcal{I}^*$-convergence does not in general imply product $\mathcal{I}^*$-convergence. Note that for *every* admissible ideal $\mathcal{I}$ on $\mathbb{N}$, the dual filter $\mathcal{F}(\mathcal{I})$ contains $\mathbb{N} \setminus \{n\}$ for all $n \in \mathbb{N}$ and is therefore never closed under countable intersections ($\bigcap_{n \in \mathbb{N}} (\mathbb{N} \setminus \{n\}) = \emptyset \notin \mathcal{F}(\mathcal{I})$). For countable $\Lambda$, combining coordinatewise witnesses $M_\lambda \in \mathcal{F}(\mathcal{I})$ into a single $M \in \mathcal{F}(\mathcal{I})$ on which every coordinate converges requires a pseudo-intersection (the $\mathrm{AP}$ property of $\mathcal{I}$, i.e., $\mathcal{F}(\mathcal{I})$ being a $P$-filter: every countable family in $\mathcal{F}(\mathcal{I})$ admits $M \in \mathcal{F}(\mathcal{I})$ with $M \setminus M_\lambda$ finite for all $\lambda$); for uncountable $\Lambda$, even the $\mathrm{AP}$ property does not suffice in general.
  - Note also that the $\mathrm{AP}$ property is distinct from shrinking condition (A): for example, `finiteBlockIdeal Δ` satisfies shrinking condition (A) (Example 3.2) yet lacks the $\mathrm{AP}$ property and still refutes Theorem 2.25 via the same block-indicator sequence (since every $M \in \mathcal{F}(\mathrm{finiteBlockIdeal}\,\Delta)$ contains all but finitely many blocks $\Delta_j$ in full).
- **Formalized counterexample** (`BlockIdealsAndDensity.lean`):
  - `erratum_product_tendstoStar_counterexample` and `not_tendstoStar_pi_of_forall_coord_natUnpair`: For any infinite partition $\Delta = (\Delta_j)_{j \in \mathbb{N}}$ of $\mathbb{N}$ (explicitly instantiated at `natUnpairPartition`), the infinite-block ideal $\mathcal{I}_1 = \mathrm{infiniteBlockIdeal}\,\Delta$ is admissible, every coordinate $j \in \mathbb{N}$ of the indicator sequence $s_n(j) = \mathbf{1}_{n \in \Delta_j}$ (`blockIndicatorSeq Δ`) $\mathcal{I}_1^*$-converges to $\mathrm{false}$ via the co-ideal set $\mathbb{N} \setminus \Delta_j \in \mathcal{F}(\mathcal{I}_1)$, yet $(s_n)$ fails to $\mathcal{I}_1^*$-converge to the constant $\mathrm{false}$ sequence in $\mathbb{N} \to \mathrm{Bool}$.

### 2. Factor nonemptiness in finite products (Theorem 2.26)

- **Compiled source statement** (`main.tex`, Theorem 2.26):
  > A finite product of topological spaces is $\mathcal{I}$-compact ($\mathcal{I}^*$-compact) if and only if every factor is $\mathcal{I}$-compact (resp. $\mathcal{I}^*$-compact).
- **Note**:
  - The forward direction (a finite product of $\mathcal{I}$-compact or $\mathcal{I}^*$-compact spaces is $\mathcal{I}$-compact resp. $\mathcal{I}^*$-compact) holds without extra assumptions (`ProductsAndShrinking.lean`: `ICompactSpace.prod`, `ICompactSpace.pi_finite`, `IStarCompactSpace.prod`, `IStarCompactSpace.pi_finite`).
  - As in the classical Tychonoff product equivalence, deducing compactness of every factor from compactness of the product requires every factor to be nonempty so that coordinate projections are surjective (`iCompactSpace_prod_iff`, `iCompactSpace_pi_finite_iff`, `iStarCompactSpace_prod_iff`, `iStarCompactSpace_pi_finite_iff`). When any factor is empty, the product space is empty and therefore vacuously $\mathcal{I}$-compact and $\mathcal{I}^*$-compact regardless of whether the remaining factors are compact.
- **Formalized counterexample** (`ProductsAndShrinking.lean`):
  - `erratum_finite_prod_empty_factor_counterexample`: For every admissible ideal `I` on `Set ℕ`, the product `Empty × ℝ` is both `I`-compact and `I`-star compact (`ICompactSpace I (Empty × ℝ)` and `IStarCompactSpace I (Empty × ℝ)`), while the second factor `ℝ` is neither (`¬ ICompactSpace I ℝ` and `¬ IStarCompactSpace I ℝ`).

## Source & Attribution

- **Title**: *Compactness with ideals*
- **Author(s)**: Manoranjan Singha, Sima Roy
- **Copyright**: Copyright © 2021 Manoranjan Singha, Sima Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00050 (`arXiv:2107.00050v1`); arXiv math.GN (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every definition, theorem, corollary, proposition, note, example, and the metric-space implication/separation diagram (Figure 1) present in the compiled body of `main.tex` (up to `\end{document}`), strictly isolated inside `namespace Papers.arxiv_2107_00050` and exported via [`Papers/arxiv_2107_00050.lean`](Papers/arxiv_2107_00050/).
- **Discrepancies**: Two statement-level scope refinements (Theorem 2.25 for infinite products of $\mathcal{I}^*$-convergent sequences and Theorem 2.26 for empty factors in finite products) are documented with compiling Lean counterexamples in `## Formalization Notes`.

## Shared Library Carriers Reused

- Ideal convergence, cofinal ideals, $D$-admissibility, and trace ideals (`Order.Ideal.toFilter`, `Order.Ideal.cofinal`, `Order.Ideal.IsDAdmissible`, `Order.Ideal.IsNontrivial`, `Order.Ideal.trace`): `PaperLib.Order.IdealConvergence`
- Čech closure operators and induced topologies (`TopologicalSpace.IsCechClosureOp`, `TopologicalSpace.cechClosureTopology`): `PaperLib.Topology.Sets.CechClosure`
- Limit point compactness and `Set ℕ → Bool` sequential non-compactness (`LimitPointCompactSpace`, `TopologicalSpace.not_seqCompactSpace_set_nat_bool`): `PaperLib.Topology.Compactness.LimitPointCompact`
- Equidistribution modulo $1$ (`Real.IsEquidistributedModOne`): `PaperLib.NumberTheory.Equidistribution.Basic`
- Asymptotic natural density (`ProbabilityTheory.HasAsymptoticDensity`): `PaperLib.Probability.Exchangeability.AsymptoticDensity`

## Module Inventory

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2107_00050/Defs.lean`](Papers/arxiv_2107_00050/Defs.lean) | Admissible ideals (`IsAdmissible`), subsequence domains (`IsSubseqDomain`), thin/nonthin sets (`IsThin`, `IsNonthin`), trace-ideal nontriviality, $\mathcal{I}^*$-convergence (`TendstoStar`), shrinking conditions (A) and (B) (`HasShrinkingCondA`, `HasShrinkingCondB`). |
| [`Papers/arxiv_2107_00050/CompactnessDefs.lean`](Papers/arxiv_2107_00050/CompactnessDefs.lean) | $\mathcal{I}$-closure (`iClosure`), $\mathcal{I}^*$-closure (`iStarClosure`), Čech closure topologies (`iTopology`, `iStarTopology`), $\mathcal{I}$-compactness and $\mathcal{I}^*$-compactness (`ICompactSpace`, `IsICompact`, `IStarCompactSpace`, `IsIStarCompact`) + homeomorphism transfer. |
| [`Papers/arxiv_2107_00050/ClosureTopologies.lean`](Papers/arxiv_2107_00050/ClosureTopologies.lean) | Closure inclusion chain, first-countable equality of closures and topologies, refinement and $T_2$ permanence, limit point compactness equivalence, Baire-class non-idempotence of `iClosure` on `ℝ → ℝ`, strict refinement on `[1, ω₁]`. |
| [`Papers/arxiv_2107_00050/CompactnessBasic.lean`](Papers/arxiv_2107_00050/CompactnessBasic.lean) | Closed-subset permanence, $\mathcal{I}^* \implies \mathcal{I}$, first-countable sequential compactness, free-ultrafilter witness on `Set ℕ → Bool`, metric compactness / total boundedness / Lebesgue numbers, continuous images, product convergence (Theorem 2.24, Theorem 2.25 positive/finite/cofinal cases). |
| [`Papers/arxiv_2107_00050/ProductsAndShrinking.lean`](Papers/arxiv_2107_00050/ProductsAndShrinking.lean) | Finite products (Theorem 2.26 + empty-factor counterexample), countable products under (B)/(A) (Theorem 3.6, Corollary 3.7, Theorem 3.9), first-countable $\mathcal{I} \iff \mathcal{I}^*$ under (A), metric compactness $\iff \mathcal{I}$-compactness under (B) (Theorem 3.11). |
| [`Papers/arxiv_2107_00050/TraceCharacterizations.lean`](Papers/arxiv_2107_00050/TraceCharacterizations.lean) | Universe-polymorphic (`Type u`) Stone–Čech maximal-trace characterization (`iCompactSpace_stoneCech_nat_iff`, `forall_compactSpace_imp_iCompactSpace_iff`) and Mrówka–Isbell $\Psi$-space cofinite-trace characterization (`forall_iCompactSpace_imp_iStarCompactSpace_iff`). |
| [`Papers/arxiv_2107_00050/BlockIdealsAndDensity.lean`](Papers/arxiv_2107_00050/BlockIdealsAndDensity.lean) | `IsInfiniteNatPartition`, `natUnpairPartition`, `finiteBlockIdeal` (witnessing condition (A)), `infiniteBlockIdeal` $\mathcal{I}_1$ (witnessing condition (B) and failing (A)), `asymptoticDensityZero` $\mathcal{I}_d$ (failing both (A) and (B)), Theorem 2.25 counterexample (`blockIndicatorSeq`). |
| [`Papers/arxiv_2107_00050/UnitIntervalExamples.lean`](Papers/arxiv_2107_00050/UnitIntervalExamples.lean) | `[0, 1]` is $\mathcal{I}_1$-compact but not $\mathcal{I}_1^*$-compact (`unitIntervalBlockSeq`); `[0, 1]` is compact but not $\mathcal{I}_d$-compact (`fareyGridSeq` and Fridy's thinness lemma via equidistribution modulo $1$). |
| [`Papers/arxiv_2107_00050/ProductExamples.lean`](Papers/arxiv_2107_00050/ProductExamples.lean) | `ℕ → Bool` fails $\mathcal{I}_d$-compactness (`densityProductWitnessSeq`, `dyadicBitCode`), is $\mathcal{I}_1$-compact yet fails $\mathcal{I}_1^*$-compactness (`blockProductWitnessSeq`), and Figure 1 metric-space implications/separations. |

## Source Correspondence

| Source Location (`main.tex`) | Formalized Declarations (`Papers.arxiv_2107_00050.*`) |
|:--- |:--- |
| Section 1: admissible ideals, $\mathcal{I}$- and $\mathcal{I}^*$-convergence | `IsAdmissible`, `IsAdmissible.tendsto_toFilter_of_tendsto_atTop`, `TendstoStar`, `tendstoStar_nat_iff`, `TendstoStar.tendsto_toFilter_nat` |
| Definition 2.1, Note 2.2: subsequence domains, thin/nonthin sets, trace ideals | `IsSubseqDomain`, `IsThin`, `IsNonthin`, `isNontrivial_trace_iff`, `IsAdmissible.trace_of_notMem` |
| Definition 2.3 & Properties I–III: $\mathcal{I}$-closure and $\mathcal{I}^*$-closure | `iClosure`, `isCechClosureOp_iClosure`, `iStarClosure`, `isCechClosureOp_iStarClosure` |
| Note 2.4: Baire classes on $\mathbb{R}^\mathbb{R}$ | `continuousRealFuns`, `ratIndicatorReal`, `ratIndicatorReal_mem_iClosure_iClosure_continuousRealFuns`, `ratIndicatorReal_notMem_iClosure_continuousRealFuns`, `iClosure_cofinal_not_idempotent_realFuns` |
| Definition 2.5: induced topologies $\tau_\mathcal{I}, \tau_{\mathcal{I}^*}$ | `iTopology`, `isClosed_iTopology_iff`, `iStarTopology`, `isClosed_iStarTopology_iff` |
| Theorem 2.6: closure inclusions and first-countable equality | `iStarClosure_subset_iClosure`, `iClosure_subset_closure`, `subset_iStarClosure_subset_iClosure_subset_closure`, `closure_eq_iStarClosure_of_firstCountable`, `closure_eq_iClosure_of_firstCountable`, `iClosure_eq_iStarClosure_of_firstCountable` |
| Theorem 2.7, Notes 2.8–2.10: topology refinement, limit point compactness, $T_2$ permanence | `iTopology_le`, `iStarTopology_le_iTopology`, `iStarTopology_le`, `iTopology_eq_of_firstCountable`, `iStarTopology_eq_of_firstCountable`, `limitPointCompactSpace_iTopology_iff`, `limitPointCompactSpace_iff_exists_admissible_iTopology`, `t2Space_iTopology`, `t2Space_iStarTopology` |
| Example 2.11: strict refinement on $[1, \omega_1]$ | `ClosedFirstUncountableInterval`, `halfOpenFirstUncountableInterval`, `isClosed_iTopology_halfOpenFirstUncountableInterval`, `not_isClosed_halfOpenFirstUncountableInterval`, `iTopology_lt_closedFirstUncountableInterval`, `iStarTopology_lt_closedFirstUncountableInterval` |
| Definitions 2.12–2.13: $\mathcal{I}$- and $\mathcal{I}^*$-compactness | `ICompactSpace`, `IsICompact`, `IStarCompactSpace`, `IsIStarCompact` |
| Theorems 2.14–2.16: closed subsets and $\mathcal{I}^* \implies \mathcal{I}$ | `isICompact_of_isClosed`, `iCompactSpace_subtype_of_isClosed`, `isIStarCompact_of_isClosed`, `iStarCompactSpace_subtype_of_isClosed`, `IsIStarCompact.isICompact`, `IStarCompactSpace.iCompactSpace` |
| Example 2.17: $[0, 1]$ with $\mathcal{I}_1$ | `IsInfiniteNatPartition`, `infiniteBlockIdeal`, `iCompactSpace_infiniteBlockIdeal_unitInterval`, `unitIntervalBlockSeq`, `not_iStarCompactSpace_infiniteBlockIdeal_unitInterval` |
| Theorem 2.18, Note 2.19: first-countable sequential compactness and free-ultrafilter witness | `ICompactSpace.seqCompactSpace_of_firstCountable`, `isAdmissible_toIdeal_ultrafilter`, `iCompactSpace_of_compactSpace_ultrafilter`, `exists_admissible_iCompactSpace_not_seqCompactSpace` |
| Example 2.20: $[0, 1]$ with $\mathcal{I}_d$ | `asymptoticDensityZero`, `mem_asymptoticDensityZero_of_isEquidistributedModOne_tendsto`, `fareyGridSeq`, `isEquidistributedModOne_fareyGridSeq`, `not_iCompactSpace_asymptoticDensityZero_unitInterval` |
| Note 2.21, Figure 1: metric-space compactness implications and separations | `metricSpace_compactness_implications_fig1`, `metricSpace_compactness_separations_fig1`, `exists_metricSpace_compactness_separations` |
| Note 2.22, Theorem 2.23: metric properties and continuous images | `ICompactSpace.compactSpace_of_metric`, `ICompactSpace.totallyBounded_univ_of_metric`, `ICompactSpace.exists_lebesgue_number_of_metric`, `IStarCompactSpace.compactSpace_of_metric`, `IStarCompactSpace.totallyBounded_univ_of_metric`, `IStarCompactSpace.exists_lebesgue_number_of_metric`, `IsICompact.image`, `ICompactSpace.range`, `ICompactSpace.of_surjective`, `IsIStarCompact.image`, `IStarCompactSpace.range`, `IStarCompactSpace.of_surjective` |
| Theorems 2.24–2.25: product $\mathcal{I}$- and $\mathcal{I}^*$-convergence | `tendsto_pi_iff`, `TendstoStar.eval_pi`, `tendstoStar_pi_iff_of_finite`, `tendstoStar_cofinal_nat_iff`, `tendstoStar_cofinal_pi_iff`, `erratum_product_tendstoStar_counterexample` |
| Theorem 2.26: finite products of $\mathcal{I}$- and $\mathcal{I}^*$-compact spaces | `ICompactSpace.prod`, `ICompactSpace.pi_finite`, `iCompactSpace_prod_iff`, `iCompactSpace_pi_finite_iff`, `IStarCompactSpace.prod`, `IStarCompactSpace.pi_finite`, `iStarCompactSpace_prod_iff`, `iStarCompactSpace_pi_finite_iff`, `erratum_finite_prod_empty_factor_counterexample` |
| Definitions 3.1 & 3.3, Examples 3.2, 3.4, 3.5: shrinking conditions (A) and (B) | `HasShrinkingCondA`, `HasShrinkingCondB`, `finiteBlockIdeal`, `IsInfiniteNatPartition.hasShrinkingCondA_finiteBlockIdeal`, `IsInfiniteNatPartition.hasShrinkingCondB_infiniteBlockIdeal`, `not_hasShrinkingCondB_asymptoticDensityZero`, `not_hasShrinkingCondA_asymptoticDensityZero` |
| Theorem 3.6, Corollary 3.7, Example 3.8: countable products of $\mathcal{I}$-compact spaces | `ICompactSpace.pi_nat_of_hasShrinkingCondB`, `ICompactSpace.pi_countable_of_hasShrinkingCondB`, `ICompactSpace.pi_nat_of_hasShrinkingCondA`, `ICompactSpace.pi_countable_of_hasShrinkingCondA`, `densityProductWitnessSeq`, `not_iCompactSpace_asymptoticDensityZero_pi_bool` |
| Theorem 3.9, Example 3.10: countable products of $\mathcal{I}^*$-compact spaces | `IStarCompactSpace.pi_nat_of_hasShrinkingCondA`, `IStarCompactSpace.pi_countable_of_hasShrinkingCondA`, `IsInfiniteNatPartition.not_hasShrinkingCondA_infiniteBlockIdeal`, `blockProductWitnessSeq`, `iCompactSpace_infiniteBlockIdeal_pi_bool`, `not_iStarCompactSpace_infiniteBlockIdeal_pi_bool` |
| Theorem 3.11: equivalences under shrinking conditions (A) and (B) | `ICompactSpace.iStarCompactSpace_of_hasShrinkingCondA`, `iCompactSpace_iff_iStarCompactSpace_of_hasShrinkingCondA`, `ICompactSpace.of_compactSpace_metric_of_hasShrinkingCondB`, `compactSpace_iff_iCompactSpace_metric_of_hasShrinkingCondB` |
| Note 3.12: Stone–Čech and cofinite-trace characterizations | `iCompactSpace_of_compactSpace_of_exists_isMaximal_trace`, `iCompactSpace_stoneCech_nat_iff`, `forall_compactSpace_imp_iCompactSpace_iff`, `iStarCompactSpace_of_iCompactSpace_of_exists_trace_eq_cofinal`, `forall_iCompactSpace_imp_iStarCompactSpace_iff` |
