# On the Algebraic Structures of the Space of Interval-Valued Intuitionistic Fuzzy Numbers (`arXiv:2112.03026v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı, and Peide Liu, *"On the algebraic structures of the space of interval-valued intuitionistic fuzzy numbers"* (`arXiv:2112.03026v1`), proved in Lean with standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the algebraic structures of the space of interval-valued intuitionistic fuzzy numbers*
- **Authors**: Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı, and Peide Liu
- **Copyright**: Copyright © 2021 Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı, and Peide Liu (retained under CC BY 4.0)
- **Source**: `arXiv:2112.03026v1` ([`https://arxiv.org/abs/2112.03026`](https://arxiv.org/abs/2112.03026))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind, express or implied, as set forth in Section 5 of the CC BY 4.0 license ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2112_03026.lean` and `Papers/arxiv_2112_03026/*.lean`) and companion documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from `arXiv:2112.03026v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The space $\tilde{\Theta}$ of interval-valued intuitionistic fuzzy numbers (IVIFNs) consists of pairs of closed subintervals $\alpha = \langle [\mu_\alpha^L, \mu_\alpha^R], [\nu_\alpha^L, \nu_\alpha^R]\rangle$ of $[0, 1]$ satisfying $\mu_\alpha^R + \nu_\alpha^R \le 1$. Classical ranking methods based solely on the score function $S(\alpha)$ and accuracy function $H(\alpha)$ define a total preorder that fails antisymmetry on distinct IVIFNs with equal $(S, H)$.

This formalization covers all definitions, lemmas, theorems, and remarks in Sections 2–4 of `arXiv:2112.03026v1`:

1. **Lattice-theoretic preliminaries and compact lexicographic completeness (Section 2.1)**:
   - Pairwise suprema/infima, lattices, bounded lattices, complete lattices, and complete chains (`Order.IsCompleteLattice`, `Order.IsCompleteChain`).
   - Birkhoff's three-way completeness equivalence (`Order.completeLattice_tfae`) and `CompleteLattice` / `CompleteLinearOrder` constructors (`Order.completeLatticeOfExistsIsLUB`, `Order.completeLatticeOfExistsIsGLB`, `Order.completeLinearOrderOfExistsIsLUB`).
   - Existence of lexicographic minima and suprema for subsets of compact sets in $\mathbb{R}^n$ (`Order.exists_isLeast_lex_of_isCompact`, `Order.exists_isLUB_lex_of_isCompact`, `Order.exists_isLUB_of_continuous_lex`).

2. **IVIFNs, IVIFSs, score/accuracy, Xu's preorder, and admissible orders (Sections 2.2 & 3)**:
   - Canonical representation `Fuzzy.IVIFN` of $\tilde{\Theta}$ and `Fuzzy.IVIFS X := X → Fuzzy.IVIFN`, indeterminacy interval $[\pi_\alpha^L, \pi_\alpha^R]$, reduction to traditional IFSs (`Fuzzy.IVIFN.IsIFS`), and compact Hausdorff topology (`CompactSpace Fuzzy.IVIFN`, `T2Space Fuzzy.IVIFN`).
   - Score function $S(\alpha) \in [-1, 1]$ (`Fuzzy.IVIFN.score`), accuracy function $H(\alpha) \in [0, 1]$ (`Fuzzy.IVIFN.accuracy`), Xu's total preorder `Fuzzy.IVIFN.leXu`, and an explicit counterexample to antisymmetry (`Fuzzy.IVIFN.exists_score_eq_accuracy_eq_ne`).
   - Inclusion partial order $\subseteq$ (`Fuzzy.IVIFN.Subset`) and admissible total orders (`Fuzzy.IVIFN.IsAdmissibleOrder`).

3. **Algebraic structure of $(\tilde{\Theta}, \le_{\mathrm{HZX}})$ (Section 3)**:
   - Three entropy functions $E_1, E_2, E_3$ (`Fuzzy.IVIFN.entropy1`, `Fuzzy.IVIFN.entropy2`, `Fuzzy.IVIFN.entropy3`) and the complementarity identity $E_1(\alpha) + H(\alpha) = 1$.
   - The HZX order $\le_{\mathrm{HZX}}$ (`Fuzzy.IVIFN.leHZX`) comparing $(S, H, E_2, E_3)$ lexicographically, proved to be a total order (`Fuzzy.IVIFN.isLinearOrder_leHZX`) with minimum $\langle [0,0],[1,1]\rangle$ and maximum $\langle [1,1],[0,0]\rangle$ (Remark 2).
   - Completeness of $(\tilde{\Theta}, \le_{\mathrm{HZX}})$ as a complete chain (`Fuzzy.IVIFNHZX.instCompleteLinearOrder`, `Fuzzy.IVIFNHZX.isCompleteChain`) and admissibility of $\le_{\mathrm{HZX}}$ (`Fuzzy.IVIFN.isAdmissibleOrder_leHZX`).
   - The level-cut decomposition theorem (`Fuzzy.IVIFS.decomposition_hzx`) and Zadeh's extension mapping (`Fuzzy.IVIFS.zadehExtensionHZX`) for IVIFSs (Remark 3).

4. **Algebraic structure of $(\tilde{\Theta}, \le_{\mathrm{WLW}})$ (Section 4)**:
   - Membership uncertainty index $T(\alpha) = (\mu_\alpha^R - \mu_\alpha^L) - (\nu_\alpha^R - \nu_\alpha^L)$ (`Fuzzy.IVIFN.memUncertainty`) and hesitation uncertainty index $G(\alpha) = (\mu_\alpha^R - \mu_\alpha^L) + (\nu_\alpha^R - \nu_\alpha^L)$ (`Fuzzy.IVIFN.hesitationUncertainty`).
   - The WLW order $\le_{\mathrm{WLW}}$ (`Fuzzy.IVIFN.leWLW`) comparing $(S, H, T, G)$ lexicographically, proved to be a transitive total order (`Fuzzy.IVIFN.isLinearOrder_leWLW`), admissible (`Fuzzy.IVIFN.isAdmissibleOrder_leWLW`), and a complete chain (`Fuzzy.IVIFNWLW.instCompleteLinearOrder`, `Fuzzy.IVIFNWLW.isCompleteChain`).

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2112_03026.Preliminaries` | Section 2.1 | `Order.IsCompleteLattice`, `Order.IsCompleteChain`, `Order.completeLattice_tfae`, `Order.completeLinearOrderOfExistsIsLUB`, `Order.exists_isLUB_of_continuous_lex` |
| `Papers.arxiv_2112_03026.IVIFN` | Section 2.2 & Section 3 | `Fuzzy.IVIFN`, `Fuzzy.IVIFS`, `Fuzzy.IVIFN.score`, `Fuzzy.IVIFN.accuracy`, `Fuzzy.IVIFN.leXu`, `Fuzzy.IVIFN.exists_score_eq_accuracy_eq_ne`, `Fuzzy.IVIFN.Subset`, `Fuzzy.IVIFN.IsAdmissibleOrder` |
| `Papers.arxiv_2112_03026.HZXOrder` | Section 3 | `Fuzzy.IVIFN.entropy1`, `entropy2`, `entropy3`, `Fuzzy.IVIFN.leHZX`, `Fuzzy.IVIFN.isLinearOrder_leHZX`, `Fuzzy.IVIFNHZX.isCompleteChain`, `Fuzzy.IVIFN.isAdmissibleOrder_leHZX`, `Fuzzy.IVIFS.decomposition_hzx`, `Fuzzy.IVIFS.zadehExtensionHZX` |
| `Papers.arxiv_2112_03026.WLWOrder` | Section 4 | `Fuzzy.IVIFN.memUncertainty`, `Fuzzy.IVIFN.hesitationUncertainty`, `Fuzzy.IVIFN.leWLW`, `Fuzzy.IVIFN.isLinearOrder_leWLW`, `Fuzzy.IVIFNWLW.isCompleteChain` |
| `Papers.arxiv_2112_03026` | Umbrella | Re-exports all modules above |

## Building

```bash
lake build
```
