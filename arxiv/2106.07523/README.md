# Formalization of *Dependency in DAG models with Hidden Variables* (`arXiv:2106.07523v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robin J. Evans, *"Dependency in DAG models with Hidden Variables"*,
`arXiv:2106.07523v1` (published in *Proceedings of the 37th Conference on Uncertainty in Artificial
Intelligence*, PMLR 161:813–822, 2021).

## Source & Attribution

- **Title**: *Dependency in DAG models with Hidden Variables*
- **Author(s)**: Robin J. Evans
- **Copyright**: Copyright © 2021 Robin J. Evans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07523 (`arXiv:2106.07523v1`); arXiv `math.ST`; published
  in *Proceedings of the 37th Conference on Uncertainty in Artificial Intelligence* (UAI 2021),
  PMLR 161:813–822 (2021).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are
  an AI-generated mathematical formalization adapted from `arXiv:2106.07523v1`. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems,
corollaries, Algorithm 7.1 (correctness, inclusion minimality, and `O(|V|)` runtime bound), and
concrete graphical examples of `arXiv:2106.07523v1`, entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 4 nested Markov equivalence (`AridMarkovBridge.lean`, `NestedPairwiseIndep.lean`)**:
   Section 4 (`Proposition 4.4`, `Theorem 4.5`, and `Corollary 4.6`) uses the nested Markov
   equivalence between an acyclic directed mixed graph `G` and its maximal arid projection
   `G.aridProjection` (`isNestedMarkov_aridProjection_iff` in
   `PaperLib/Statistics/Causal/NestedAridEquivalence.lean`, proved under standard Lean axioms).
   From this bridge, `AridMarkovBridge` and `NestedPairwiseIndep` prove discrete
   marginal-to-nested Markov soundness and pairwise independence on arbitrary finite state spaces
   `α : V → Type w` whenever `v` and `w` are not adjacent in `G.aridProjection`.
2. **Main pairwise dependency characterizations under standard Lean axioms (`MainTheorem.lean`)**:
   All results of Sections 2, 3, 5, 6, 7, 8, 9, and Appendices A–D—including the sufficiency
   constructions via binary XOR, uniform `ZMod m`, finite uniform alphabets, Cantor space
   (`ℕ → Bool`), and Chentsov stochastic-kernel transfer (`PerfectCorrelation`, `DirectedCorrelation`,
   `DirectedBivariate`), together with direct measure-theoretic interventional fixing necessity on
   general standard Borel spaces (`SubgraphFixing`, `FixingNecessity`)—are proved under standard
   Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without using `AridMarkovBridge` or
   `NestedPairwiseIndep` in their proof terms. In particular, `MainTheorem` establishes the
   biconditional equivalence between MArG adjacency `G.aridProjection.Adj v w` (equivalently dense
   connectivity `G.DenselyConnected v w`) and pairwise realizability independently of mutually
   independent remaining variables across:
   - fair-coin binary variables (`realizesEqualIndep_bool_iff_aridProjection_adj`),
   - discrete uniform `ZMod m` variables for `2 ≤ m`
     (`realizesEqualIndep_zmod_iff_aridProjection_adj`) and arbitrary finite nonempty discrete
     alphabets `α` with `2 ≤ Fintype.card α` (`realizesEqualIndep_fintype_iff_aridProjection_adj`),
   - Cantor space and atomless standard Borel probability spaces
     (`realizesEqualIndep_cantor_iff_aridProjection_adj`,
     `realizesEqualIndep_mod0_cantor_iff_aridProjection_adj`), and
   - arbitrary bivariate distributions on nontrivial standard Borel spaces including uncountable
     intermediate spaces and `ℝ × ℝ` (`forall_realizesBivariateIndep_iff_aridProjection_adj`,
     `forall_realizesBivariateIndep_of_uncountable_iff_aridProjection_adj`,
     `forall_realizesBivariateIndep_real_iff_aridProjection_adj`, and correlated non-product witness
     `exists_nonproduct_realizesBivariateIndep_iff_aridProjection_adj`).

## Formalization Notes

Three minor statement/diagram discrepancies in `arXiv:2106.07523v1` were identified and resolved
collegially in the Lean formalization; none affect the main theorems of the paper:

1. **Appendix A, Lemma A.1 (``, `uai2021_final.tex:2040-2056`)**:
   Given variables $X_1, \ldots, X_k$ on a tree $\mathcal{T}$ over $\{1, \ldots, k\}$ where each
   $X_i$ is the modulo-2 sum of a predecessor subset $S_i \subseteq \{1, \ldots, i-1\}$ and
   independent $\mathrm{Bernoulli}(1/2)$ edge variables incident to $i$, the first $k - 1$
   variables are always mutually independent $\mathrm{Bernoulli}(1/2)$ random variables
   (`TreeXor.iIndepFun_treePredSeq_init`). However, summing all $k$ structural equations modulo 2
   yields $\sum_{j=1}^k (1 + |\{i : j \in S_i\}|) X_j \equiv 0 \pmod 2$, so the unrestricted sum
   $\sum_{i=1}^k X_i \equiv 0 \pmod 2$ need not hold when some vertex has odd out-degree in $S$.
   `TreeXor.counterexample_lemma_sumtozero2` records a two-vertex counterexample ($k = 2$,
   $S_1 = \emptyset$, $S_2 = \{1\}$, giving $X_1 + X_2 \equiv H_{12} \not\equiv 0 \pmod 2$),
   while `TreeXor.fold_evenOutDegSet_treePredSeq`,
   `TreeXor.forall_fold_univ_treePredSeq_iff_evenOutDegSet_eq_univ`, and
   `TreeXor.evenOutDegSet_eq_of_convergingForest` establish the sharp parity law over
   `evenOutDegSet S` and confirm that it reduces to the sink set $B$ for every converging forest
   (covering all applications in Sections 6–8).
2. **Appendix B.2, Maximal Arid Projection Example (``, `uai2021_final.tex:2333`)**:
   Line 2333 writes $\langle d \rangle_{\mathcal{G}} = \{b, d\}$ and
   $\mathrm{pa}_{\mathcal{G}}(\langle d \rangle_{\mathcal{G}}) = \{a, b, c\}$ for Figure 8(a).
   Because Figure 8(a) contains the bidirected path $c \leftrightarrow b \leftrightarrow d$ together
   with directed arcs $b \to d$ and $c \to d$, vertex $c$ remains both bidirected-connected to $d$
   and a directed ancestor of $d$ inside $\{b, c, d\}$, so the actual reachable closure is
   $\langle d \rangle_{\mathcal{G}} = \{b, c, d\}$. The parent set $\{a, b, c\}$ and the resulting
   maximal arid projection $\mathcal{G}^{\dagger}$ in Figure 8(b) are unchanged and verified in
   `GraphicalExamples.figAridProj_properties`.
3. **Appendix C.2, Post-Fixing Diagram (``(b), `uai2021_final.tex:2552`)**:
   In Figure 9(b), depicting the CADMG obtained from Figure 9(a) by fixing $a$ and $c$, line 2552
   draws a directed arc $a \to b$ (`\draw[->, very thick, color=blue] (1) -- (2);`). Under the
   graph-fixing operator $\phi_{\{a, c\}}(\mathcal{G})$ (which removes edges with arrowheads into
   fixed vertices), fixing $a$ and $c$ removes $a \leftrightarrow b$ and $b \to c$ without
   introducing $a \to b$, leaving $c \to d$ and $b \leftrightarrow d$. This exact fixed graph,
   the absence of dense connectivity (`¬ DenselyConnected 0 3`), the pairwise nested constraint
   `HasNestedConstraint 0 3`, and `¬ RealizesEqualIndep vermaSourceADMG Bool fairCoinBit 0 3`
   are verified in `GraphicalExamples.figVerma_properties`.

## Reusable `PaperLib` Foundations

| Module | Contents |
| :--- | :--- |
| `PaperLib.Probability.Kernel.Chentsov` | Measure-theoretic stochastic-kernel representation on standard Borel spaces (`exists_measurable_transfer`). |
| `PaperLib.Statistics.Causal.MixedGraph` | Mixed graphs, ADMGs, canonical DAGs, districts, relative vertex fixing (`fixSet`, `IsFixableIn`, `IsReachableSet`), and latent projections (`latentProjection`). |
| `PaperLib.Statistics.Causal.StructuralMarkov` | Nonparametric structural causal models (`StructuralMechanism`, `IsStructuralMarkov`) on finite DAGs. |
| `PaperLib.Statistics.Causal.AridProjection` | Alternating district-ancestor closures (`closure`, `vertexClosure`), arid and maximal mixed graphs, `DenselyConnected`, and maximal arid projections (`aridProjection`). |
| `PaperLib.Statistics.Causal.NestedMarkov` | Conditional ADMGs, interventional Markov kernels (`FixingKernel`), reachable kernels, and discrete `IsNestedMarkov`. |
| `PaperLib.Statistics.Causal.PairwiseNestedConstraints` | Pairwise fixing witness sets (`pairWitnessSet`), Markov blankets in maximal arid graphs, and pairwise conditional independence from `IsNestedMarkov`. |
| `PaperLib.Statistics.Causal.NestedAridEquivalence` | Nested Markov equivalence between an ADMG and its maximal arid projection (`isNestedMarkov_aridProjection_iff`, proved under standard Lean axioms) plus base cases. |

## Paper Module Structure (`Papers/arxiv_2106_07523/`)

| Module | Paper Coverage |
| :--- | :--- |
| `TreeXor.lean` | Appendix A Lemma A.1 (``): tree-cut XOR / `ZMod m` bijections, corrected `evenOutDegSet` parity law, and counterexample to unconstrained Lemma A.1. |
| `ConvergingForests.lean` | Section 5 Proposition 5.2 (``) and Appendix D.1: converging forests, shortest-path/topological spanning forests, and minimal closure tree subgraphs. |
| `AlmostEncapsulated.lean` | Section 5 Proposition 5.3 (``) and Corollaries 5.5–5.6 (``, ``): almost-encapsulated subsets and the Key Tree Lemma. |
| `MinimalAlgo.lean` | Section 7 Algorithm 7.1 (``): directional tree-district hulls, bridge edges, correctness, and inclusion minimality in both `if` and `else` branches. |
| `LinearMinimality.lean` | Section 7 Proposition 7.2: 4-phase frontier-BFS execution of Algorithm 7.1 and worst-case linear `10 * |V| + 2` step bound. |
| `MarginalModel.lean` | Section 3.1 ADMG marginal models (`InMarginalModel`) and recursive observed + latent exogenous mechanisms (`evalLatent`, `inMarginalModel_iff_exists_mechanism`). |
| `SubgraphExtension.lean` | Spanning-subgraph monotonicity (`InMarginalModel.mono`) and induced-subgraph product extension (`InMarginalModel.of_induce_prod_indep`). |
| `PairwiseRealization.lean` | Pairwise realization predicates `RealizesBivariateIndep` and `RealizesEqualIndep` with symmetry, monotonicity, and induced-subgraph lifting. |
| `AridDenseSubgraph.lean` | Section 6 Definition 6.1 (``): dense-connectivity subgraph witnesses (`denseSubgraphSet`, `denseSubgraph`) bridging MArG adjacency to closure connectivity. |
| `AridMarkovBridge.lean` | Section 4 Proposition 4.4, Theorem 4.5, and Corollary 4.6: discrete marginal-to-nested Markov soundness, MArG nested Markov equivalence, and binary nested independence. |
| `NestedPairwiseIndep.lean` | Section 4 Corollary 4.6 (``, lines 629–635): general finite-alphabet nested Markov and marginal-model pairwise independence under non-adjacency in `G.aridProjection`. |
| `PerfectCorrelation.lean` | Section 6 Proposition 6.3 (``) and Remark 6.5: bidirected-connected closure realization over `ZMod m`, `Bool`, `ℕ → Bool`, and standard Borel spaces (with Algorithm 7.1 minimality). |
| `DirectedCorrelation.lean` | Section 6 Proposition 6.2 (``): equal-variable realization when `w ∈ parentSet (vertexClosure v)` over `ZMod m`, `Bool`, and `ℕ → Bool`. |
| `DirectedBivariate.lean` | Section 6 Proposition 6.2 (``) and Section 6.1 (``): arbitrary bivariate realization via Chentsov transfer when `w ∈ parentSet (vertexClosure v)`. |
| `SubgraphFixing.lean` | Standard-Borel interventional clamping and subgraph fixing invariance (`ExistsClampedExtension`, `existsClampedExtension_induce_of_isReachableSet`). |
| `FixingNecessity.lean` | Standard-Borel fixing necessity (`not_realizesEqualIndep_of_not_aridProjection_adj`, `eq_fst_prod_snd_of_not_aridProjection_adj`): pairwise independence whenever `¬ G.aridProjection.Adj v w`. |
| `MainTheorem.lean` | Section 6 Theorem 6.4 (``), Remark 6.5, and Section 6.1 (``): full biconditional characterizations across `Bool`, `ZMod m`, `ℕ → Bool`, atomless standard Borel spaces, and `ℝ × ℝ`. |
| `GraphicalExamples.lean` | Examples and figures ``, ``, ``, ``, ``, ``, and ``. |
| `ReductionExamples.lean` | Reduction and XOR examples `` / ``, ``, and ``. |
| `MultivariateExamples.lean` | Section 9.1 three-way equality counterexample `` (impossibility in `InMarginalModel` vs. realizability in the MArG projection) and Appendix D.2 `(2k + 2)`-vertex `3 ^ k - 1` family ``. |
