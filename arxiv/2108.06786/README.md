# Stable Sets of Contracts in Two-Sided Markets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Vladimir I. Danilov and Gleb A. Koshevoy**, *Stable sets of contracts in two-sided markets* (`arXiv:2108.06786`).

## Formalization Notes

The following two minor statement discrepancies were noted in the compiled LaTeX source (`main.tex`) of Vladimir I. Danilov and Gleb A. Koshevoy, *Stable sets of contracts in two-sided markets* (`arXiv:2108.06786`, 2021-08-15). Neither affects the main existence, lattice, comparative-statics, or duality theorems of the paper.

### 1. Lower Bound in the Closure Equivalence-Class Characterization

- **Source location**: `arXiv:2108.06786`, Section 3.3 (`main.tex`, lines 300–304).
- **Note**: For a Plott function $G$ and $X \subseteq C$, the text states that $G(Y) = G(X)$ is equivalent to $X \subseteq Y \subseteq G^*(X)$. The implication from $X \subseteq Y \subseteq G^*(X)$ to $G(Y) = G(X)$ holds (`ChoiceFunction.IsPlott.apply_eq_of_subset_closureSet`), as does the equivalence whenever $G(X) = X$ (`ChoiceFunction.IsPlott.apply_eq_iff_of_apply_eq_self`). However, in general $G(Y) = G(X)$ only requires $G(X) \subseteq Y \subseteq G^*(X)$: whenever $G(X) \subsetneq X$, the subset $Y = G(X)$ satisfies $G(Y) = G(G(X)) = G(X)$ by idempotency while $X \nsubseteq Y$.
- **Lean witness**: `exists_plott_apply_eq_not_subset` (`Papers/arxiv_2108_06786/PlottFunctions.lean`) constructs a single-valued Plott function on `Bool` (`maxChoice (· < ·)`) with $X = \mathrm{univ}$ and $Y = \{\mathrm{true}\}$ satisfying $G(Y) = G(X)$ and $Y \subseteq G^*(X)$ while $X \nsubseteq Y$; `example1Firm_closure_interval_counterexample` (`Papers/arxiv_2108_06786/MarketStability.lean`) exhibits the same phenomenon inside the paper's six-contract Example 1 market (`example1Firm`) with $X = \{c_{0,20}, c_{10,10}\}$ and $Y = \{c_{0,20}\}$.
- **Formalized statement**: `ChoiceFunction.IsPlott.apply_eq_iff_subset_closureSet` (`Papers/arxiv_2108_06786/PlottFunctions.lean`) proves the sharp equivalence
  $$G(Y) = G(X) \iff G(X) \subseteq Y \subseteq G^*(X).$$

### 2. Preservation of Full Stability Versus Individual Rationality Under $F \le F'$

- **Source location**: `arXiv:2108.06786`, Section 7 (`main.tex`, line 545).
- **Note**: In the comparative-statics discussion where the $F$-agent's choice function is weakened to $F' \ge F$ (meaning $F(X) \subseteq F'(X)$ for all $X \subseteq C$), the remark on line 545 states that if $S \subseteq C$ is stable for $(F, G)$, then $S$ remains stable for $(F', G)$. While individual rationality (`S1`) is indeed preserved (`F' S = S ∧ G S = S`), the no-blocking condition (`S2`) can fail: weakening $F$ to $F'$ enlarges $F'(S \cup \{c\})$, which can turn a contract $c \notin S$ accepted by $G$ (and previously rejected by $F$) into a blocking pair for $(F', G)$.
- **Lean witness**: `exists_not_isStableSet_of_le` (`Papers/arxiv_2108_06786/SequentialImprovement.lean`) constructs single-valued Plott functions $F, G$ on `Bool` (`F = maxChoice (· < ·)`, `G = maxChoice (fun x y ↦ y < x)`), the Plott weakening $F' = \top \ge F$, and the $(F, G)$-stable set $S = \{\mathrm{true}\}$ blocked by $\mathrm{false}$ under $(F', G)$; `not_isStableSet_top_example1Worker` (`Papers/arxiv_2108_06786/SequentialImprovement.lean`) gives an analogous witness on the six-contract Example 1 market (`Example1Contract`).
- **Amended / clarified statements**: `isIndividuallyRational_of_le_of_isStableSet` proves that individual rationality (`S1`) is preserved for all choice functions with $F \le F'$, while `isSemiStablePair_closureSet_of_le` and `exists_isStableSet_blairLE_of_le` formalize the subsequent comparative-statics theorem (`main.tex` lines 548–558), which does not depend on the line 545 remark.

## Source & Attribution

- **Title**: *Stable sets of contracts in two-sided markets*
- **Author(s)**: Vladimir I. Danilov, Gleb A. Koshevoy
- **Copyright**: Copyright © 2021 Vladimir I. Danilov, Gleb A. Koshevoy (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2108.06786](https://arxiv.org/abs/2108.06786) (`arXiv:2108.06786v1`); arXiv math.CO (2021), submitted `2021-08-15`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproven conjecture hypotheses. The formalization covers every mathematical section and appendix of `arXiv:2108.06786` in full generality over arbitrary (possibly infinite) contract sets:

- **Choice functions & Plott theory (`PlottFunctions`)**: pointwise `CompleteLattice` on choice functions `G : Set C → Set C`, path independence (`IsPlott`), heredity and outcast (including single-element outcast and finite equivalence), the Aizerman–Malishevski equivalence, closure under arbitrary unions of Plott functions, Noetherian linear orders (`IsNoetherianOrder`), sharpness of the Noetherian condition for `maxChoice`, Zermelo existence, the bijection `singleValuedPlottEquivNoetherian` with single-valued Plott functions, the Danilov–Koshevoy–Savaglio union representation theorem for nonempty-valued Plott functions via Zorn's lemma, the closure operator $G^*$, inversion formula, nil-set $\mathrm{Nil}(G)$, and transitivity and arbitrary-union stability of the Blair hyper-preorder $\preceq_G$.
- **Bilateral markets, polarization, semi-stable pairs & Zorn existence (`MarketStability`)**: two-agent stability (`S1`, `S2`), multi-agent bilateral contract markets (`IsMultiAgentStable`) and equivalence with two aggregated Plott functions (`aggregateWorkers`, `aggregateFirms`), the six-contract utility-maximization example (`Example1Contract`) with its exact classification of the three singleton stable sets, the non-hereditary two-contract example (`example2Worker`, `example2Firm`) with no stable set, the closure characterization `S2'`, antisymmetry and polarization of interests on `StableSet F G`, Fleiner's stable pairs, the poset of semi-stable pairs `SemiStablePair F G`, the Gale–Shapley improvement map $\Phi$, chain-completeness via arbitrary union–intersection, and Zorn existence of maximal semi-stable pairs and stable sets.
- **Transfinite Gale–Shapley process, complete lattice & comparative statics (`SequentialImprovement`)**: the transfinite improvement sequence $P_\alpha$, cardinal stabilization strictly before `(Order.succ #(C ⊕ C)).ord`, second-component stabilization criterion, the steady stable pair $\Phi_\infty(P_0)$ and limit stable set $\sigma(Y_0, Z_0)$, minimality of $\sigma(Y_0, Z_0)$ among stable sets dominating $Y_0$, extremal Gale–Shapley stable sets, the full `CompleteLattice (StableSet F G)` ordered by $\preceq_G$, and comparative statics under choice weakening $F \le F'$.
- **Lehmann hyper-orders (`LehmannHyperOrders`)**: the strict hyper-relation $\prec_G$, essential and insignificant sets, unique recovery of $G$ from $\prec_G$, axioms `L0–L5` (`IsLehmannHyperOrder`), transitivity (`IsLehmannHyperOrder.trans`), qualitative-measure stability of insignificant sets under arbitrary unions, the negligible set $D$, lower operator $L(A)$, choice reconstruction $T_\prec(A) = A \setminus L(A)$, and the canonical mutual-inverse bijection `plottEquivLehmannHyperOrder` between Plott functions and Lehmann hyper-orders.

## Section-to-Module Mapping

| Paper Section (`arXiv:2108.06786`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2108_06786.lean`](Papers/arxiv_2108_06786/) | Re-exports all four modules below |
| §3 Plott functions (§3.1–§3.4, ``, ``, ``, ``, ``) | [`PlottFunctions.lean`](Papers/arxiv_2108_06786/PlottFunctions.lean) | `ChoiceFunction`, `ChoiceFunction.IsPlott`, `isPlott_iff_isHereditary_and_isOutcast`, `isPlott_maxChoice_iff_isNoetherianOrder`, `singleValuedPlottEquivNoetherian`, `ChoiceFunction.IsPlott.eq_iSup_maxChoice_of_isNonemptyValued`, `ChoiceFunction.IsPlott.closureOperator`, `ChoiceFunction.IsPlott.blairLE_trans`, `ChoiceFunction.IsPlott.iUnion_blairLE` |
| §2 Markets & Examples, §4 Properties (``, ``), §5 Stable/semi-stable pairs (``, ``, ``, ``, ``) | [`MarketStability.lean`](Papers/arxiv_2108_06786/MarketStability.lean) | `IsStableSet`, `isMultiAgentStable_iff_isStableSet`, `isPlott_aggregateFirms`, `isStableSet_example1_iff`, `not_isStableSet_example2`, `hasNoBlockingContract_iff_closureSet_union_eq_univ`, `stableSetPartialOrder`, `blairLE_iff_blairLE_swap_of_isStableSet`, `IsStablePair`, `SemiStablePair`, `improvePair`, `isStablePair_of_isMax`, `isSemiStablePair_iUnion_iInter`, `exists_isStableSet` |
| §6 Sequential improvement (``) & §7 Consequences | [`SequentialImprovement.lean`](Papers/arxiv_2108_06786/SequentialImprovement.lean) | `transfinitePair`, `exists_improvePair_transfinitePair_eq`, `improvePair_succ_eq_of_snd_eq`, `steadyPair`, `limitStableSet`, `limitStableSet_blairLE_of_fst_blairLE`, `isLeast_limitStable`, `stableSetCompleteLattice`, `exists_isStableSet_blairLE_of_le` |
| Appendix: Lehmann hyper-orders (Prop A1, Lemma A1, Lemma A2, Prop A3) | [`LehmannHyperOrders.lean`](Papers/arxiv_2108_06786/LehmannHyperOrders.lean) | `ChoiceFunction.lehmannLT`, `IsLehmannHyperOrder`, `ChoiceFunction.IsPlott.isLehmannHyperOrder_lehmannLT`, `IsLehmannHyperOrder.trans`, `lehmannLower`, `IsLehmannHyperOrder.lehmannLower_subset_of_subset_union`, `choiceOfLehmann`, `plottEquivLehmannHyperOrder` |

See `## Formalization Notes` for two minor statement discrepancies noted during formalization of `arXiv:2108.06786`.
