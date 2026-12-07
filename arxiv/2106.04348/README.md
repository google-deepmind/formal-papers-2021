# Quasi-Stirling Permutations on Multisets (`arXiv:2106.04348v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sherry H. F. Yan, Lihong Yang, Yunwei Huang, and Xue Zhu, *Quasi-Stirling
Permutations on Multisets* (`arXiv:2106.04348v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quasi-Stirling Permutations on Multisets*
- **Author(s)**: Sherry H. F. Yan, Lihong Yang, Yunwei Huang, Xue Zhu
- **Copyright**: Copyright © 2021 Sherry H. F. Yan, Lihong Yang, Yunwei Huang, Xue Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04348 (`arXiv:2106.04348v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- Every theorem, corollary, lemma, observation, bijection, and key display identity in Sections 1–4
  of `stirling-bi-arxiv.tex` (`arXiv:2106.04348v1`) is formalized and
  proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  no external axioms or `sorry`s.
- Multiset permutations use canonical `Multiset.permutations`
  (`PaperLib.Combinatorics.Enumerative.StirlingPermutation`), compositions use Mathlib's
  `Composition`, and ordered rooted labeled trees use canonical `OrderedTree` together with the
  reusable Dewey-address and label-multiset API
  (`PaperLib.Combinatorics.RecursiveTree.OrderedTree`,
  `PaperLib.Combinatorics.RecursiveTree.DeweyAddress`).
- All four illustrative figure PDFs (`1.pdf`–`4.pdf`) in `arXiv:2106.04348` were
  inspected alongside the TeX prose, and concrete verified Lean theorems are included for:
  - Figure 1 (`fig1Tree_benchmark` on $\{1, 2, 3^2, 4, 5^3, 6, 7^2\}$ with image $27475633515$,
    $\mathrm{casc} = 6$, $\mathrm{cdes} = 5$, $\mathrm{eleaf} = 1$),
  - Figure 2 / Subcase 1.1 (`fig2Subcase11_benchmark` on $\{1, 2, 3^2, 4^2, 5^3, 6, 7^2, 8\}$ under
    $\psi_5$, plus unit example `exampleSubcase11_spec`),
  - Figure 3 / Subcase 1.2 (`fig3Subcase12_benchmark` on $\{1, 2, 3^2, 4^2, 5^3, 6, 7^2\}$ under
    $\psi_5$, plus unit example `exampleSubcase12_spec`),
  - Figure 4 / Case 2 (`fig4Case2_benchmark` on $\{1, 2, 3^2, 4, 5^3, 6, 7^2\}$ under $\psi_5$,
    plus unit example `exampleCase2_spec`), and
  - the Section 3 worked example (`chiEquiv_workedExample` at $n = 9, m = 3$, $\pi = 46995289173$,
    $\sigma = 7816293(11)$).

## Formalization Notes

Source checked: `stirling-bi-arxiv.tex` (`arXiv:2106.04348v1`,
submitted 2021-06-08).

1. **Distinctness clause $\pi_i \ne \pi_j$ in the prose definition of quasi-Stirling permutations**
   (`stirling-bi-arxiv.tex:79–80` and `:102–103`, `arXiv:2106.04348v1`):
   - Both passages define a permutation $\pi$ of a multiset to be quasi-Stirling if "there does not
     exist four indices $i < j < k < \ell$ such that $\pi_i = \pi_k$ and $\pi_j = \pi_\ell$",
     omitting the distinctness clause $\pi_i \ne \pi_j$ from the alternating-pattern avoidance
     definition (avoiding $1212$ and $2121$). Without $\pi_i \ne \pi_j$, four occurrences of the
     same letter are also excluded, forcing every letter to have multiplicity at most $3$
     (`Papers.arxiv_2106_04348.isUnamendedQuasiStirling_iff_isQuasiStirling_and_forall_count_le_three`
     in `Papers/arxiv_2106_04348/Defs.lean`).
   - **Verified counterexample**: For $n = 2$ and $K = 5$, $\mathcal{M} = \{1^3, 2^2\}$ and
     $\mathcal{M}' = \{1^{K-n+1}, 2\} = \{1^4, 2\}$ satisfy all standing hypotheses of Theorem 1.1
     (``) and Theorem 1.2 (``), yet under `IsUnamendedQuasiStirling`,
     $\mathcal{M}$ admits $5$ valid words while $\mathcal{M}'$ admits none
     (`Papers.arxiv_2106_04348.unamendedQuasiStirlingPerms_counterexample` in
     `Papers/arxiv_2106_04348/Defs.lean`).
   - **Repaired formulation**: Including the intended condition $\pi_i \ne \pi_j$
     (`Papers.arxiv_2106_04348.IsQuasiStirling`), all theorems, lemmas, and corollaries in
     Sections 1–4 hold as stated.

2. **Threshold $k_j > 2$ in the iterative proof prose of Theorem 2.4 (``)**
   (`stirling-bi-arxiv.tex:399`, `arXiv:2106.04348v1`):
   - After checking "$k_i = 1$ for all $2 \le i \le n$", the proof writes "find the largest integer
     $j$ with $j \ge 2$ such that $k_j > 2$" (and similarly "$k'_\ell > 2$"), whereas Theorem 2.3
     (``) applies whenever $k_j > 1$ (i.e. $k_j \ge 2$). When all multiplicities for
     $i \ge 2$ are at most $2$ and at least one equals $2$, the halting condition fails while no
     $j \ge 2$ satisfies $k_j > 2$.
   - **Verified counterexample**: For $n = 2$ and $\mathcal{M} = \{1, 2^2\}$ ($k = (1, 2)$), all
     multiplicities are positive and $k_2 \ne 1$, yet no $j \ge 2$ satisfies $k_j > 2$
     (`Papers.arxiv_2106_04348.psiFull_gt_two_counterexample` in
     `Papers/arxiv_2106_04348/MainResults.lean`).
   - **Repaired formulation**: Selecting the largest $j \ge 2$ with $k_j \ge 2$ (matching Theorem
     2.3) strictly decreases $\sum_{i=1}^n (i - 1)(k_i - 1)$ by $1$ at each step and constructs the
     bijection $\Psi$ (`Papers.arxiv_2106_04348.psiFullEquiv` in
     `Papers/arxiv_2106_04348/TreePsi.lean`).

## Section-to-Module Map

| Paper section / result | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 1: definitions, statistics, polynomials, $\widetilde{A}(t,u;z)$; Section 2: Observation 2.5 (``) | `Papers/arxiv_2106_04348/Defs.lean` | `multisetOfCounts`, `multisetOfComp`, `IsQuasiStirling`, `quasiStirlingPerms`, `asc`, `des`, `plat`, `des_eq_iff_existsUnique_concatWithOnes`, `card_filter_des_eq_lowerMultiset`, `partialPerms`, `exc`, `quasiStirlingPoly`, `tildeA` |
| Section 2: cyclic statistics, Yan-Zhu trees $\mathcal{T}_{\mathcal{M}}$ on canonical `OrderedTree` | `Papers/arxiv_2106_04348/TreeDefs.lean` | `IsTreeDescendant`, `seqCdes`, `seqCasc`, `cdes`, `casc`, `eleaf`, `treeFirst`, `treeLast`, `IsYanZhuTree`, `YanZhuTree` |
| Section 2: bijection $\phi$, Theorems 2.1 (``) & 2.2 (``), Figure 1 benchmark | `Papers/arxiv_2106_04348/TreePhi.lean` | `treeToPerm`, `permToTree`, `phiEquiv`, `phiEquiv_cdes_first_last`, `phiEquiv_stats`, `fig1Tree_benchmark` |
| Section 2: tree editing, involution & closure of $\psi_j$, Theorems 2.3 (``) & 2.4 (``), Figures 2–4 benchmarks | `Papers/arxiv_2106_04348/TreeEdit.lean`, `TreePsiStep.lean`, `TreePsi.lean` | `modifyAt`, `psiStep`, `isYanZhuTree_psiStep`, `psiStep_invol`, `psiStepEquiv`, `psiStepCountsEquiv`, `psiFullEquiv`, `psiFullEquiv_stats`, `fig2Subcase11_benchmark`, `fig3Subcase12_benchmark`, `fig4Case2_benchmark` |
| Section 3: standard disjoint path-cycle notation, Eq. (3.1) (``), Lemmas 3.1 (``) & 3.2 (``) | `Papers/arxiv_2106_04348/PathCycle.lean`, `PathCycleBijections.lean` | `PathCycleDecomp`, `stdPathCycleDecomp`, `exc_eq_sum_asc_sub_one`, `chiEquiv`, `asc_eq_exc_chiEquiv_add_one`, `chiEquiv_workedExample`, `deltaEquiv`, `des_eq_exc_deltaEquiv_add_one`, `deltaFilterEquiv` |
| Section 4: ordered permutation partitions $\mathcal{P}_{m,n}$, Eqs. (4.1)–(4.3), Lemma 4.1 (``) | `Papers/arxiv_2106_04348/PermPartition.lean` | `orderedPermPartitions`, `partitionPoly_eq_factorial_mul_coeff`, `partitionAtPoly_eq`, `partitionAtPoly_first_eq`, `zetaEquiv`, `quasiStirlingPoly_lowerMultiset_eq` |
| Section 1: Theorems 1.1 (``), 1.2 (``), 1.3 (``), Corollaries 1.4 (``), 1.5 (``), Eq. (1.3) (``) | `Papers/arxiv_2106_04348/MainResults.lean` | `bigPhiEquiv`, `bigPhiEquiv_stats`, `compBijection`, `compBijection_stats`, `desExcEquiv`, `desExcFilterEquiv`, `card_filter_des_eq_n`, `quasiStirlingPoly_eq_factorial_div_mul_coeff`, `quasiStirlingPoly_uniform_eq` |
| Root export | `Papers/arxiv_2106_04348.lean` | Public re-export of all modules above |

## Building & Checking

```bash
lake build PaperLib.Combinatorics.RecursiveTree.DeweyAddress
lake exe runLinter --no-build PaperLib.Combinatorics.RecursiveTree.DeweyAddress
lake env .lake/build/bin/module-system 'Papers.arxiv_2106_04348' PaperLib.Combinatorics.RecursiveTree.DeweyAddress
```
