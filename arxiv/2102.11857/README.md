# Bounded Conjugacy Classes, Commutators, and Approximate Subgroups (`arXiv:2102.11857`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled TeX source `main.tex` (`arXiv:2102.11857v1`, also cited as `arXiv:2102.11857`; Pavel Shumyatsky, *Bounded conjugacy classes, commutators, and approximate subgroups*, Quarterly Journal of Mathematics, 2021, DOI `10.1093/qmath/haab049`).

### Statement Discrepancy: Section 4, Lemma 4.3 (``, `main.tex:138`)

### Original statement

In Section 4 of `main.tex` (`main.tex:136–142`), with:
- $A \subseteq G$ a $K$-approximate subgroup such that $|[g, a]^G| \le n$ for all $g \in G$ and $a \in A$,
- $E \subseteq G$ of minimal cardinality $|E| = K$ with $AA \subseteq EA$ and $[G, E] \le Z(H)$,
- $X = \{[g, a]^h : g, h \in G,\ a \in A\}$ and $H = \langle X \rangle = [G, \langle A \rangle]$,
- $h_0 \in G$ and $a_0 \in A$ maximizing $|[h_0, a_0]^H| = m$ with $[h_0, a_0]^H = \{[h_0, a_0]^{h_i} : 1 \le i \le m\}$ and $l_X(h_i) \le m - 1$,
- $V = C_G(\langle h_1, \dots, h_m \rangle)$, $V_0 = \bigcap_{g \in G} V^g$ (normal core of $V$), and $S = [H, [G, a_0]]$,

the paper states (``, line 139):
$$[H, [G, V_0 \cap \langle A \rangle]] \le S.$$

### Mathematical reason for the discrepancy

For $b \in V_0 \cap \langle A \rangle$ and $g \in G$, the proof in `main.tex` (line 141) expands $[g, a_0 b] = [g, b][g, a_0]^b$ (or $[g, b a_0]$ under left commutator conventions) and invokes `` in $H$ to deduce $[H, [g, b]] \le [H, [g, a_0]] \le S$. However, `` requires $|[g, a_0]^H| = m$ and $[g, a_0]^H = \{[g, a_0]^{h_i} : 1 \le i \le m\}$. When $g \in h_0 V_0$, writing $g = h_0 v$ with $v \in V_0$ gives $[h_0 v, a_0] = [v, a_0]^{h_0}[h_0, a_0]$, where $[v, a_0]^{h_0} \in V_0 \le V = C_G(h_1, \dots, h_m)$ forces $[h_0 v, a_0]^H$ to have size $m$ and be covered by $h_1, \dots, h_m$. For $g$ outside the coset $h_0 V_0$, $|[g, a_0]^H|$ can be strictly smaller than $m$ or have conjugacy class covered by elements outside $C_G(V_0)$, and the literal inclusion $[H, [G, V_0 \cap \langle A \rangle]] \le S$ fails.

### Formalized counterexample (`Papers.arxiv_2102_11857.Errata`)

An explicit finite 2-group `CounterexampleGroup` of order $2^{16} = 65536$ refuting `` under all Section 4 hypotheses is constructed and verified under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2102_11857/Errata.lean):
- `A` (`counterexampleA`) is an elementary abelian subgroup of order $8$ ($K = 1$, $E = \{1\}$, $[G, \langle E \rangle] = \perp \le Z(H)$, minimal covering number confirmed by `Papers.arxiv_2102_11857.not_covBySMul_zero_counterexampleA`),
- every commutator $[g, a]$ ($g \in G$, $a \in A$) has $|[g, a]^G| \le 64$,
- `h₀` (`counterexampleH0`) and `a₀` (`counterexampleA0`) attain the maximum $|[h_0, a_0]^H| = m = 4$ with short-word cover `counterexampleCovers` ($l_X(h_i) \le 1 \le m - 1$) and uniform bound $|[g, b]^H| \le 4$ for all $g \in G$ and $b \in \langle A \rangle$, verified under both conjugation conventions (`h i * c * (h i)⁻¹` and `(h i)⁻¹ * c * h i`) and both commutator conventions (`⁅g, a⁆` and `g⁻¹ * a⁻¹ * g * a`),
- yet $[H, [G, V_0 \cap \langle A \rangle]] \not\le S$ (`Papers.arxiv_2102_11857.lemma_two_counterexample` and `Papers.arxiv_2102_11857.exists_lemma_two_counterexample`), while `[H, H]` is nontrivial (`Papers.arxiv_2102_11857.counterexample_commutator_H_ne_bot`).

### Verified sharp replacements & completion of ``

Two sharp replacements for `` are proved under standard Lean axioms in [`LemmaTwo.lean`](Papers/arxiv_2102_11857/LemmaTwo.lean):
1. **Subgroup-restricted form (`commutator_commutator_normalCore_inf_closure_le`)**: replacing $G$ in the inner commutator by $V_0$ yields $[H, [V_0, V_0 \cap \langle A \rangle]] \le S$ via the valid comparison between $h_0$ and $h_0 v$ ($v \in V_0$).
2. **Coset-refined global form (`Papers.arxiv_2102_11857.exists_normal_commutator_inf_closure_le`)**: refining $V_0$ across a finite left transversal of $V_0$ in $G$ (at most $|G : V_0| \le (n^{(n-1)n})!$ cosets, using a $V_0 \cap \langle A \rangle$-class maximizer in each coset together with `` and `[G, E] \le Z(H)`) produces a normal subgroup $W \le V_0$ of finite index at most `cosetRefinedIndexBound n` and a normal subgroup $S_*$ ($S \le S_* \le H$) of finite order at most `cosetRefinedOrderBound n` such that
   $$[H, [G, W \cap \langle A \rangle]] \le S_*.$$

Using `Papers.arxiv_2102_11857.exists_normal_commutator_inf_closure_le`, Theorem 1.2 (``, `main.tex:63`) is proved unconditionally under standard Lean axioms in [`Main2.lean`](Papers/arxiv_2102_11857/Main2.lean) (`finite_and_card_commutator_commutator_top_closure_le` and `finite_and_card_commutator_closure_inv_mul_le`, with an adjusted explicit $(K, n)$-bound `approxCommutatorSubgroupBound K n`), with zero omitted claims.

### Minor Typographical Notes

- `main.tex`, line 136: `S=[[H,[G,a_0]]` contains an extra opening bracket; the formalized definition uses $S = [H, [G, a_0]]$.
- `main.tex`, line 117: `X` (the union of $G$-conjugacy classes of $[g, a]$ for $g \in G$, $a \in A$) is noted to be symmetric; formally $[g, a]^{-1} = [g, a^{-1}]^a \in X$ since $A = A^{-1}$ (`commutatorConjSet_symm` in [`LemmaOneThree.lean`](Papers/arxiv_2102_11857/LemmaOneThree.lean)).

## Source & Attribution

- **Title**: *Bounded conjugacy classes, commutators, and approximate subgroups*
- **Author(s)**: Pavel Shumyatsky
- **Copyright**: Copyright © 2021 Pavel Shumyatsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.11857 (`arXiv:2102.11857`); DOI: https://doi.org/10.1093/qmath/haab049; Quarterly Journal of Mathematics (Rank #217)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

This formalization covers all definitions, lemmas, and main theorems of `main.tex` (`arXiv:2102.11857v1`, also cited as `arXiv:2102.11857`, Sections 1–4). Every declaration is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms.

- **Main theorems & non-degenerate witnesses**: Both Theorem `` (bounded commutator subgroup of $\langle A^G \rangle$) and Theorem `` (bounded commutator subgroup of $[G, A]$) are proved in full generality with explicit $(K, n)$-dependent bounds as well as uniform existential bounds across all groups $G$, together with unconditional non-degenerate witness theorems (`main1_nondegenerate_witness` and `main2_nondegenerate_witness`) on non-abelian groups with proper ($K = 2$) approximate subgroups and nontrivial commutator subgroups.
- **Intermediate statement discrepancy (``)**: As documented in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2102_11857/Errata.lean), the literal statement of `` (`[H, [G, V_0 \cap \langle A \rangle]] \le S` in `main.tex:138`, `arXiv:2102.11857v1`) does not hold in general; an explicit finite 2-group counterexample of order $2^{16} = 65536$ satisfying all standing hypotheses of Section 4 is verified in Lean (`Papers.arxiv_2102_11857.lemma_two_counterexample` and `Papers.arxiv_2102_11857.exists_lemma_two_counterexample`). Two sharp replacements—the subgroup-restricted bound $[H, [V_0, V_0 \cap \langle A \rangle]] \le S$ and a coset-refined normal bound $[H, [G, W \cap \langle A \rangle]] \le S_*$—are proved in [`LemmaTwo.lean`](Papers/arxiv_2102_11857/LemmaTwo.lean) and used to prove `` unconditionally under standard Lean axioms.

## Module Map

Root import module: [`Papers/arxiv_2102_11857.lean`](Papers/arxiv_2102_11857/). All declarations lie strictly inside `namespace Papers.arxiv_2102_11857`.

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`GroupHelpers.lean`](Papers/arxiv_2102_11857/GroupHelpers.lean) | Supporting identities (`[G, X] = [G, \langle X \rangle]`, class/index relations) | `conjClass_finite_iff_centralizer_finiteIndex`, `conjClass_commutatorElement_conj_iff`, `commutator_top_closure_eq_closure`, `commutator_top_closure_eq_closure_inv_mul`, `exists_finset_subset_covBySMul_subgroup`, `finite_iSup_normal_and_card_pow_le` |
| [`Preliminaries.lean`](Papers/arxiv_2102_11857/Preliminaries.lean) | Section 2: ``, ``, ``, `` | `exists_mem_rightCoset_setWordLength_le`, `exists_mem_leftCoset_setWordLength_le`, `centralizer_finiteIndex_and_index_le_of_setWordLength_le`, `exists_centralizer_index_le`, `commutatorNormalClosureBound`, `finite_and_card_normalClosure_commutator_le`, `exists_card_normalClosure_commutator_le`, `commutator_top_zpowers_le_of_conj_cover`, `commutator_top_zpowers_le_of_inv_conj_cover` |
| [`Main1.lean`](Papers/arxiv_2102_11857/Main1.lean) | Section 1 & Section 3: `` | `approxNormalClosureCommutatorBound`, `exists_minimal_covBySMul_sq`, `finite_and_card_commutator_normalClosure_le_of_covBySMul`, `finite_and_card_commutator_normalClosure_le`, `exists_card_commutator_normalClosure_le`, `main1_nondegenerate_witness` |
| [`LemmaOneThree.lean`](Papers/arxiv_2102_11857/LemmaOneThree.lean) | Section 4: ``, `` | `singleCommutatorBound`, `finite_and_card_commutator_commutator_top_zpowers_le`, `exists_card_commutator_commutator_top_zpowers_le`, `closure_subset_closure_mul_self`, `conjClass_commutator_closure_finite_and_ncard_le` |
| [`LemmaTwo.lean`](Papers/arxiv_2102_11857/LemmaTwo.lean) | Section 4: repaired `` | `commutator_zpowers_commutatorElement_le_of_mem_normalCore`, `commutator_commutator_normalCore_inf_closure_le`, `cosetRefinedIndexBound`, `cosetRefinedOrderBound`, `exists_normal_commutator_inf_closure_le` |
| [`Main2.lean`](Papers/arxiv_2102_11857/Main2.lean) | Section 1 & Section 4: `` | `approxCommutatorSubgroupBound`, `finite_and_card_commutator_commutator_top_closure_le_of_covBySMul`, `finite_and_card_commutator_commutator_top_closure_le`, `finite_and_card_commutator_closure_inv_mul_le`, `exists_card_commutator_commutator_top_closure_le`, `exists_card_commutator_closure_inv_mul_le`, `main2_nondegenerate_witness` |
| [`Errata.lean`](Papers/arxiv_2102_11857/Errata.lean) | Section 4: counterexample to literal `` | `CounterexampleGroup`, `counterexampleGroup_card`, `counterexampleA`, `counterexampleCovers`, `lemma_two_counterexample`, `exists_lemma_two_counterexample`, `not_covBySMul_zero_counterexampleA`, `counterexample_commutator_H_ne_bot` |

## Shared Foundations Reused

- Approximate subgroups: `Mathlib.Combinatorics.Additive.ApproximateSubgroup` (`IsApproximateSubgroup`, `CovBySMul`).
- Conjugacy classes, commutators, and normal-core index bounds: `Mathlib.GroupTheory.Commutator.Basic`, `Mathlib.GroupTheory.IndexNormal`, `TauCeti.Algebra.Group.Conj`, `TauCeti.GroupTheory.Commutator`.
- Word metric and Schur's central-quotient bound: `PaperLib.GroupTheory.GeometricGroupTheory.WordMetric`, `PaperLib.GroupTheory.QuotientGroup.CentralQuotient`.

## Build Verification

```bash
lake build
```
