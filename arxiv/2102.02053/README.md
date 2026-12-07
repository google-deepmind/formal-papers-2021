# Selectors and Orderings of Coarse Spaces

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Igor Protasov, *Selectors and orderings of coarse spaces*
(`arXiv:2102.02053v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: Selectors and orderings of coarse spaces
- **Author**: Igor Protasov
- **Source**: <https://arxiv.org/abs/2102.02053> (`arXiv:2102.02053v3`, math.GN, 2 February 2021)
- **Copyright / Dedication**: Public domain dedication (CC0 1.0 Universal), per the arXiv
  submission license (`Papers/arxiv_2102_02053/formalization.yaml`)
- **Source Paper License**: CC0 1.0 Universal (`https://creativecommons.org/publicdomain/zero/1.0/`,
  legal code at `https://creativecommons.org/publicdomain/zero/1.0/legalcode`)
- **Disclaimer of Warranties**: The underlying preprint is offered as-is and without warranties
  of any kind (see Section 4(b) of CC0 1.0 Universal at
  `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2102_02053.lean`,
  `Papers/arxiv_2102_02053/*.lean`, and `README.md`) is an AI-generated adaptation translating
  and formalizing the mathematical definitions, theorems, and proofs of the source preprint in
  Lean 4, including repaired formulations and counterexamples for Section 3 statement nuances
  documented under `## Formalization Notes` below. No endorsement by or affiliation with the
  original author is implied.

## Scope

Every theorem, proposition, and characterization in the compiled body of
`main.tex` (`arXiv:2102.02053v3`, lines 44–708) is formalized in
Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or
custom axioms:

- **Section 1**: Hyperballeans $(\exp X, \exp \mathcal{E})$, $\mathcal{F}$-selectors
  ($2$-selectors, bornologous selectors, global selectors), coarse bases, discrete coarse spaces
  $X_{\mathcal{B}}$, coarse equivalence via large asymorphic subspaces, and Theorem 1
  (characterizing $2$-selectors on nonempty discrete coarse spaces $X_{\mathcal{B}}$ via interval
  bases).
- **Section 2**: Compatible linear orderings, Proposition 1 (stability characterization of
  $2$-selectors), Proposition 2 (minimum $2$-selector and boundedness of closed intervals),
  Proposition 3 (global selector from a compatible well-order), Proposition 4 (persistence of
  $2$-selectors to associated discrete spaces), and Proposition 5 (descent along coarse embeddings
  and invariance under coarse equivalence). Open Questions 1–4 are left unformalized as open
  questions.
- **Section 3**: Cellular and ordinal coarse spaces, equivalence with $\mathrm{asdim} = 0$,
  cellularity of discrete and ultrametric coarse spaces, existence of a well-ordered cellular base,
  macrocubes $(\kappa^{<\gamma}, \mathcal{K}_\gamma)$ with colexicographic compatible
  well-ordering, injective coarse embeddings of cellular ordinal spaces into macrocubes,
  Theorem 2, Theorem 3, finitary coarse spaces $(G, \mathcal{E}_G)$ of groups, Theorem 4 (no
  $2$-selectors for uncountable groups), cellularity iff local finiteness, and Theorem 5 (global
  selectors for countable locally finite groups), together with compiling counterexamples and sharp
  repairs for the Section 3 nuances documented under `## Formalization Notes`. Open Question 5 is
  left unformalized as an open question.
- **Section 4**: Locally finite and finitary entourages and coarse spaces, universal spaces
  $(\mathbb{N}, \Lambda)$ and $(\mathbb{N}, \mathcal{F})$, Theorem 6 (global selector on
  $(\mathbb{N}, \Lambda)$), and Theorem 7 (no $2$-selector on $(\mathbb{N}, \mathcal{F})$ via
  infinite tournament Ramsey coloring).

## Module Structure and Source Correspondence

| Module | Source section | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2102_02053.lean` | Umbrella | Re-exports all six submodules |
| `Papers/arxiv_2102_02053/Hyperballean.lean` | Section 1 | `Hyperballean`, `expRel`, `IsSelector`, `IsGlobalSelector`, `IsBase`, `IsDiscreteCoarse`, `IsAsymorphism`, `isCoarselyEquivalent_iff_exists_large_isAsymorphism` |
| `Papers/arxiv_2102_02053/Orderings.lean` | Section 1 (Thm 1) & Section 2 (Props 1–5) | `admitsTwoSelector_ofBornology_iff_exists_interval_isBase`, `IsCompatibleOrder`, `prop1_isSelector_pairFamily_iff`, `IsCompatibleOrder.isSelector_minTwoSelectorFun`, `IsCompatibleOrder.isBounded_Icc`, `IsCompatibleOrder.isGlobalSelector_wellOrderMinSelector`, `AdmitsTwoSelector.ofBornology_toBornology`, `IsCoarselyEquivalent.admitsGlobalSelector_iff` |
| `Papers/arxiv_2102_02053/CellularCoarse.lean` | Section 3 (lines 436–453) | `IsCellularEntourage`, `IsCellularCoarse`, `IsOrdinalCoarse`, `isCellularCoarse_iff_asymptoticDim_eq_zero`, `IsDiscreteCoarse.isCellularCoarse`, `isCellularCoarse_ofPseudoMetricSpace_of_isUltrametricDist`, `isOrdinalCoarse_iff_exists_linear_isBase`, `exists_wellOrdered_cellular_isBase`, `not_isCellularCoarse_ofPseudoMetricSpace_real` |
| `Papers/arxiv_2102_02053/Macrocube.lean` | Section 3 (lines 458–517) | `Macrocube`, `macrocubeCoarse`, `isCellularCoarse_macrocubeCoarse`, `isOrdinalCoarse_macrocubeCoarse`, `isCompatibleOrder_macrocubeCoarse`, `exists_isCoarseEmbedding_macrocube`, `thm2_exists_compatible_wellOrder_of_cellular_ordinal`, `thm3_admitsGlobalSelector_of_cellular_ordinal`, `not_isConnected_macrocubeLitCoarse_two_two`, `not_exists_isCoarseEmbedding_macrocube_self_cardinal` |
| `Papers/arxiv_2102_02053/GroupSpaces.lean` | Section 3 (lines 526–564) | `finitaryGroupCoarse`, `toBornology_finitaryGroupCoarse_eq_bot`, `thm4_not_admitsTwoSelector_finitaryGroupCoarse_of_uncountable`, `isCellularCoarse_finitaryGroupCoarse_iff_isLocallyFinite`, `isOrdinalCoarse_finitaryGroupCoarse_of_countable`, `thm5_admitsGlobalSelector_finitaryGroupCoarse_of_countable_locallyFinite` |
| `Papers/arxiv_2102_02053/UniversalSpaces.lean` | Section 4 (Thms 6–7) | `IsLocallyFiniteEntourage`, `IsFinitaryEntourage`, `universalLocallyFinite`, `universalFinitary`, `isCompatibleOrder_universalLocallyFinite_nat`, `thm6_admitsGlobalSelector_universalLocallyFinite_nat`, `exists_strictMono_monochromatic_of_tournament`, `thm7_not_admitsTwoSelector_universalFinitary_nat` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2102.02053v3`), three
Section 3 statement/proof discrepancies and two minor notational slips were identified and
addressed with compiling standard-Lean-axioms counterexamples and sharp repairs (all numbered
theorems and propositions remain proved in full generality):

1. **Linearly ordered bases and cellularity (`main.tex:450`, `arXiv:2102.02053v3`)**:
   - *Source statement*: Lines 447–451 define a coarse space $(X, \mathcal{E})$ to be *ordinal* if
     $\mathcal{E}$ has a base well-ordered by inclusion, and add: *"We note that if $\mathcal{E}$ has a
     base linearly ordered by inclusion then $(X, \mathcal{E})$ is cellular."*
   - *Counterexample*: Every metric coarse space admits the countable well-ordered base
     $\{E_n : n \in \mathbb{N}\}$ with $E_n = \{(x, y) : d(x, y) \le n\}$. Taking
     $(X, \mathcal{E}) = (\mathbb{R}, \mathrm{ofPseudoMetricSpace}\ \mathbb{R})$ satisfies all
     standing hypotheses and has a well-ordered base
     (`Papers.arxiv_2102_02053.isOrdinalCoarse_ofPseudoMetricSpace_real`), yet is not cellular
     since $\mathrm{asdim}(\mathbb{R}) = 1 \neq 0$
     (`Papers.arxiv_2102_02053.not_isCellularCoarse_ofPseudoMetricSpace_real`).
   - *Sharp repair*: Having a linearly ordered base characterizes *ordinal* coarse spaces
     (`Papers.arxiv_2102_02053.isOrdinalCoarse_iff_exists_linear_isBase`), while a connected
     space with a linearly ordered base of *cellular* entourages is both cellular and ordinal
     (`Papers.arxiv_2102_02053.isCellularCoarse_and_isOrdinalCoarse_of_exists_linear_cellular_isBase`,
     and `Papers.arxiv_2102_02053.exists_wellOrdered_cellular_isBase`).

2. **Quantifier direction in macrocube entourages $K_\alpha$ and colexicographic comparison (`main.tex:465-482`, `arXiv:2102.02053v3`)**:
   - *Source statement*: Lines 465–471 write
     $K_\alpha = \{((x_\alpha)_{\alpha < \gamma}, (y_\alpha)_{\alpha < \gamma}) : x_\beta = y_\beta \text{ for each } \beta \le \alpha\}$
     (with a typographical $\mathcal{K}_\gamma$ base written $\{K_\gamma : \alpha < \gamma\}$ on line 469)
     and lines 476–482 define $\prec$ using only $\max x = \max\{\alpha : x_\alpha \neq 0\}$ and $x_{\max x}$.
   - *Counterexample*: With literal $\beta \le \alpha$, $K_\alpha^{\mathrm{lit}} \subseteq K_0^{\mathrm{lit}}$
     decreases with $\alpha$, so $(2^{<2}, \mathcal{K}_2^{\mathrm{lit}})$ is disconnected
     (`Papers.arxiv_2102_02053.not_isConnected_macrocubeLitCoarse_two_two`) and incompatible with
     $\preceq$ (`Papers.arxiv_2102_02053.not_isCompatibleOrder_macrocubeLitCoarse_two_two`). Moreover,
     comparing only $\max x$ and $x_{\max x}$ leaves distinct elements such as $(0, 1)$ and $(1, 1)$ in
     $2^{<2}$ tied when $\gamma \ge 2, \kappa \ge 2$.
   - *Sharp repair*: Using $\alpha < \beta$ in `Papers.arxiv_2102_02053.macrocubeEntourage` (fixing
     coordinates strictly above $\alpha$, matching [1]) and the standard colexicographic comparison at
     the largest differing coordinate (`Papers.arxiv_2102_02053.macrocube_lt_iff`) yields a
     connected, cellular, ordinal coarse space
     (`Papers.arxiv_2102_02053.isConnected_macrocubeCoarse`,
     `Papers.arxiv_2102_02053.isCellularCoarse_macrocubeCoarse`,
     `Papers.arxiv_2102_02053.isOrdinalCoarse_macrocubeCoarse`) equipped with a compatible
     well-order (`Papers.arxiv_2102_02053.instWellFoundedLTMacrocube`,
     `Papers.arxiv_2102_02053.isCompatibleOrder_macrocubeCoarse`) for all cardinals $\kappa, \gamma$.

3. **Cofinality of the target macrocube in the Theorem 2 embedding proof (`main.tex:493-494`, `arXiv:2102.02053v3`)**:
   - *Source statement*: In the proof of Theorem 2 (`main.tex:493-494`),
     the text puts $\kappa = |X|$ and cites [1, Lemma 5.1] for an asymorphic embedding
     $f : (X, \mathcal{E}) \to (\kappa^{<\kappa}, \mathcal{K}_\kappa)$.
   - *Counterexample*: For $X = \mathbb{N} \times \omega_1$ (`Papers.arxiv_2102_02053.CountableBaseSpace`)
     with cellular base $E_n = \{((a, \xi), (b, \eta)) : (a \le n \land b \le n) \lor (a, \xi) = (b, \eta)\}$,
     the space is cellular (`Papers.arxiv_2102_02053.isCellularCoarse_countableBaseSpaceCoarse`) and
     ordinal (`Papers.arxiv_2102_02053.isOrdinalCoarse_countableBaseSpaceCoarse`) of cardinality
     $\aleph_1$ (`Papers.arxiv_2102_02053.mk_countableBaseSpace_eq_aleph_one`), yet by regularity
     of $\omega_1$ no coarse embedding into $\aleph_1^{<\aleph_1}$ exists
     (`Papers.arxiv_2102_02053.not_exists_isCoarseEmbedding_macrocube_self_cardinal`).
   - *Sharp repair*: Setting the coordinate length to $\gamma = \mathrm{cof}(\mathcal{B})$ (with
     $\gamma = 1$ for nonempty finite $X$ and $\gamma = 0$ for empty $X$) gives an injective coarse
     embedding into $(\kappa^{<\gamma}, \mathcal{K}_\gamma)$
     (`Papers.arxiv_2102_02053.exists_isCoarseEmbedding_macrocube`,
     `Papers.arxiv_2102_02053.isAsymorphism_rangeFactorization_of_isCoarseEmbedding`), proving
     Theorem 2 (`Papers.arxiv_2102_02053.thm2_exists_compatible_wellOrder_of_cellular_ordinal`) and
     Theorem 3 (`Papers.arxiv_2102_02053.thm3_admitsGlobalSelector_of_cellular_ordinal`)
     unconditionally.

4. **Notation in Sections 1 and 4 (`main.tex:158,611`)**:
   - Line 158 writes $\mathcal{F} \in [X]^2$ for $\mathcal{F} = [X]^2$, and line 611 writes
     $[S_\omega]^\omega$ for the family $[S_\omega]^{<\omega}$ of finite subsets of $S_\omega$
     containing $\mathrm{id}$ (`Papers.arxiv_2102_02053.isBase_universalFinitary_perm`).
     In Theorem 1 (`main.tex:175-182`,
     `Papers.arxiv_2102_02053.admitsTwoSelector_ofBornology_iff_exists_interval_isBase`),
     the tacit standing nonemptiness hypothesis on $X$ is made explicit via `[Nonempty X]` so that
     $\{[a, b] : a, b \in X, a \le b\}$ covers $\emptyset \in \mathcal{B}$.

## Verification

Checked cleanly against Lean `v4.36.0`:
- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2102_02053'`
