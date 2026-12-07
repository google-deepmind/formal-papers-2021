# Binary Sequences with a Cesàro Limit (`arXiv:2107.01020`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan M. Keith and Greg Markowsky, *"Binary sequences with a Cesàro limit"* (`arXiv:2107.01020`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Jonathan M. Keith and Greg Markowsky, *"Binary sequences with a Cesàro limit"* (`arXiv:2107.01020`, `main.tex`).

All theorems in the paper are mathematically sound and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor boundary and notation points in the compiled text are recorded below for precision:

1. **Nonempty chain hypothesis in Lemma `sup_and_inf` (`main.tex:724-731`)**:
   - *Statement discrepancy*: Lemma `sup_and_inf` considers an arbitrary chain $\mathcal{S} \subseteq \mathcal{P}(\mathbb{N})$ without explicitly requiring $\mathcal{S} \neq \emptyset$ (although the proof begins by selecting an element $A \in \mathcal{S}$). On the empty chain $\mathcal{S} = \emptyset$, $\bigcap \emptyset = \mathbb{N}$ has $\nu^-(\mathbb{N}) = 1$, whereas $\{d_\nu(A, \bigcap \emptyset) : A \in \emptyset\} = \emptyset$ has $[0, 1]$-infimum $1 \neq 0$ (and $\mathbb{R}$'s totalized `sInf ∅` evaluates to $0$).
   - *Formalization*: `sup_and_inf_one`, `sup_and_inf_two`, `sup_and_inf_one_iff`, and `sup_and_inf_two_iff` in `Papers/arxiv_2107_01020/NullModification.lean` include the explicit hypothesis `hSne : S.Nonempty`, and `sup_and_inf_empty_counterexample` records the empty-chain behavior.

2. **Non-strict bound in the concluding remark of Corollary `uniformconvergencesequence` (`main.tex:448`)**:
   - *Statement discrepancy*: Condition (2) of Corollary `uniformconvergencesequence` states that for every $\varepsilon > 0$ there exists $N_\varepsilon$ such that $|\nu_N(B_k) - \nu(B_k)| < \varepsilon$ for all $N \ge N_\epsilon$ and all $k$, and the final sentence writes $|\nu_N(B) - \nu(B)| < \epsilon$ for all $N \ge N_\epsilon$. Passing to the limit $k \to \infty$ (where $\nu_N(B_k) = \nu_N(B)$ for large $k$ and $\nu(B_k) \to \nu(B)$) yields the non-strict bound $|\nu_N(B) - \nu(B)| \le \varepsilon$ for that same threshold $N_\varepsilon$ (while applying Condition (2) with $\varepsilon / 2$ yields $< \varepsilon$ from $N_{\varepsilon / 2}$ onward).
   - *Formalization*: `uniformconvergencesequence_moreover` in `Papers/arxiv_2107_01020/UniformChains.lean` assumes countable additivity (`hadd`) together with the uniform-convergence threshold `Nε` and proves the sharp non-strict inequality $|\nu_N(\bigcup_k A_k) - \nu(\bigcup_k A_k)| \le \varepsilon$ for all $N \ge N_\varepsilon$.

## Source & Attribution

- **Title**: *Binary sequences with a Ces\`aro limit*
- **Author(s)**: Jonathan M. Keith, Greg Markowsky
- **Copyright**: Copyright © 2021 Jonathan M. Keith, Greg Markowsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.01020 (`arXiv:2107.01020v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers all definitions, constructions, examples, lemmas, propositions, theorems, and corollaries in `main.tex` (`arXiv:2107.01020`):

- **Cesàro limits on $\mathcal{P}(\mathbb{N})$ (Section 2)**: partial averages $\nu_N(A)$, upper and lower Cesàro limits $\nu^+(A)$ and $\nu^-(A)$, the family $\mathcal{F}$ of sets with a Cesàro limit $\nu(A) \in [0, 1]$, and the null ideal $\mathcal{N} = \{A \in \mathcal{F} \mid \nu(A) = 0\}$. Includes non-countable additivity of $\nu$, residue-class and rational limit realizations, the greedy inductive construction realizing every $s \in [0, 1]$, alternating-block sets showing $\mathcal{F}$ is not closed under finite intersections, run-length gap bounds $P_A, Q_A = o(N)$ (`useful_lemma`) and their $o(N^{1-\varepsilon})$ sharpness, the ten structural properties of $\mathcal{F}$ (`calFproperties`), and the dyadic-odd example.
- **Uniform convergence of chains in $\mathcal{F}$ (Section 3)**: closure properties of $\mathcal{T}_\cup$, $\mathcal{T}_\cap$, and $\mathcal{T}_*$ (`basicfacts`), equivalence of chain continuity, existence of a dense chain extension in $[0, 1]$ (via van der Corput dyadic interpolation), and uniform convergence of $\nu_N$ (`uniformconvergence`), the pairwise disjoint sequence specialization (`uniformconvergencesequence`), and the maximal chain characterization (`maximal_chains`).
- **Boolean algebras and Halmos's monotone class theorem (Section 4)**: general ambient $\sigma$-complete Boolean subalgebras and ambient monotone classes (`BsubA_is_monotone`, `monotone_for_Boolean`), supported by the general Boolean-algebra development in `PaperLib/Order/BooleanAlgebra/MonotoneClass.lean`.
- **Null modification of chains (Section 5)**: the sequential null-modification algorithm (`algo:nullmod`, `nullmodification`), chain continuity criteria in the $d_\nu$ pseudo-metric (`sup_and_inf`), countable order-dense subsets (`countable_subset`), one-sided null modification of countable chains and disjoint sequences (`nullmodification_oneside`, `nullmodification_sequence`), and two-sided null modification of arbitrary chains in $\mathcal{F}$ (`nullmodification_thm`).
- **Quotient space $[\mathcal{F}] \subseteq \mathcal{P}(\mathbb{N}) / \mathcal{N}$ (Section 6)**: invariance of $\nu^+$ and $\nu^-$ under null symmetric difference (`dance`), algebraic and order properties of $[\mathcal{F}]$ (`quotient_properties`), disjoint representative lifting and sequential completeness (`calF_quotient_complete`), monotone-class structure and countable additivity of $\nu$ on $[\mathcal{F}]$ (`countableadditivity`), and ambient $\sigma$-complete Boolean subalgebras generated inside $[\mathcal{F}]$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib/Order/BooleanAlgebra/MonotoneClass.lean` | Section 4 (general theory) | `BooleanAlgebra.IsSigmaCompleteSubalgebra`, `BooleanAlgebra.IsMonotoneClass`, `BooleanAlgebra.monotoneClosureSubalgebra`, `BooleanAlgebra.isLeast_monotoneClosureSubalgebra` |
| `Papers/arxiv_2107_01020/Basic.lean` | Sections 2, 3, 5 | `partialAvg`, `upperCesaro`, `lowerCesaro`, `cesaroFamily`, `cesaroLimit`, `nullSets`, `nextOneGap`, `nextZeroGap`, `chainUnionClosure`, `chainInterClosure`, `chainClosure`, `basicfacts_isChain`, `basicfacts_closed`, `cesaroDist` |
| `Papers/arxiv_2107_01020/CesaroLimits.lean` | Section 2 | `cesaroLimit_not_countably_additive`, `exists_cesaroLimit_eq`, `exists_not_mem_cesaroFamily_pair_inter`, `useful_lemma_one`, `useful_lemma_two`, `useful_lemma_one_sharp`, `calFproperties_1`–`calFproperties_10`, `iUnion_dyadicOddSet_mem_cesaroFamily` |
| `Papers/arxiv_2107_01020/DyadicChain.lean` | Section 3 (helper) | `bitRev`, `vanDerCorput`, `interpSet`, `exists_dense_chain_extension` |
| `Papers/arxiv_2107_01020/UniformChains.lean` | Section 3 | `UniformChainClosed`, `HasDenseChainExtension`, `UniformCesaroConv`, `uniformconvergence`, `uniformconvergence_moreover`, `uniformconvergencesequence`, `uniformconvergencesequence_moreover`, `maximal_chains` |
| `Papers/arxiv_2107_01020/NullModification.lean` | Section 5 (Part 1) | `nullModPrefix`, `nullMod`, `nullModRemoved`, `nullmodification`, `sup_and_inf_one`, `sup_and_inf_two`, `sup_and_inf_one_iff`, `sup_and_inf_two_iff`, `countable_subset_real`, `countable_subset_linearOrder` |
| `Papers/arxiv_2107_01020/NullModificationCountable.lean` | Section 5 (Part 2) | `chainIoc`, `IsLeftEndpoint`, `countable_leftEndpoints`, `nullmodification_oneside`, `nullmodification_sequence` |
| `Papers/arxiv_2107_01020/QuotientProperties.lean` | Sections 4, 6 (Part 1) | `BsubA_is_monotone`, `monotone_for_Boolean`, `nullIdeal`, `CesaroQuotient`, `dance`, `QuotientDisjoint`, `quotient_properties_1`–`quotient_properties_7` |
| `Papers/arxiv_2107_01020/ChainNullModification.lean` | Section 5 (Part 3) | `nullmodification_thm` |
| `Papers/arxiv_2107_01020/QuotientComplete.lean` | Section 6 (Part 2) | `calF_quotient_complete`, `quotientCesaroFamily_isMonotoneClass`, `countableadditivity`, `quotient_monotoneClosureSubalgebra` |
| `Papers/arxiv_2107_01020.lean` | Umbrella export | Re-exports all `Papers.arxiv_2107_01020.*` modules |

## Verification

Build the formalization and verify its axiom footprint under standard Lean axioms:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2107_01020'
```
