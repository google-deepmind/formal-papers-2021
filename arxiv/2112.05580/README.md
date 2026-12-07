# Tolerances on Posets (`arXiv:2112.05580`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ivan Chajda and Helmut Länger**, *"Tolerances on posets"*, `arXiv:2112.05580v1` (`arXiv:2112.05580`, 2021).

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered when formalizing Ivan Chajda and Helmut Länger, *"Tolerances on posets"*, `arXiv:2112.05580v1` (`main.tex`), together with their Lean 4 counterexamples and amended statements.

---

### 1. Theorem 11 (`main.tex`, lines 327–338; cf. Definition on lines 102–103)

- **Source location**: `arXiv:2112.05580v1`, `main.tex`, lines 102–103 and Theorem 11 (lines 327–338).
- **Compiled statement**: For every relatively complemented poset $\mathbf{P} = (P, \leq)$ — defined on lines 102–103 by requiring that for all $x, y \in P$ with $x \leq y$, the interval poset $([x, y], \leq)$ is complemented — one has $\mathrm{Tol}\,\mathbf{P} = \mathrm{Con}\,\mathbf{P}$.
- **Mathematical note**: In the proof of Theorem 11 (`main.tex`, lines 332–336), given $d \leq b \leq e$ with $(d, b), (b, e) \in T$, a complement $f$ of $b$ in $([d, e], \leq)$ is chosen and conditions (1) and (2) of a tolerance on $\mathbf{P}$ are applied to $(f, e) = (d \vee f, b \vee f)$ and $(d, e) = (f \wedge b, e \wedge e)$. However, $f$ being a complement of $b$ in the subposet $([d, e], \leq)$ only ensures that $e$ is the least upper bound and $d$ is the greatest lower bound of $\{b, f\}$ *within $[d, e]$*; in a general poset $\mathbf{P}$, $\{b, f\}$ can have incomparable upper bounds above $[d, e]$ or incomparable lower bounds below $[d, e]$, so $b \vee f$ and $f \wedge b$ need not exist in $\mathbf{P}$.
- **Formal counterexample (`Papers/arxiv_2112_05580/ExamplesBasic.lean`)**:
  Consider the 6-element poset `CrownThreePoset` with elements $\{d_0, d_1, m_0, m_1, e_0, e_1\}$ ordered by $d_i < m_j < e_k$ for all $i, j, k \in \{0, 1\}$. Every closed interval $([x, y], \leq)$ with $x \leq y$ is a 1-, 2-, or 4-element Boolean lattice, so `CrownThreePoset` satisfies the paper's definition `isRelativelyComplemented` (`isRelativelyComplemented_crownThreePoset`). Nevertheless, the relation
  $$T = \{d_0, m_0\}^2 \cup \{m_0, e_0\}^2 \cup \Delta_P$$
  (`crownThreeNonConTol`) belongs to $\mathrm{Tol}\,\mathbf{P}$ (`crownThreeNonConTol_mem_tol`) because binary joins and meets in `CrownThreePoset` exist only for comparable pairs, while $(d_0, m_0), (m_0, e_0) \in T$ and $(d_0, e_0) \notin T$, so $T \notin \mathrm{Con}\,\mathbf{P}$ (`crownThreeNonConTol_notMem_con`, `tol_ne_con_crownThreePoset`, `exists_isRelativelyComplemented_tol_ne_con`).
- **Amended statement (`Papers/arxiv_2112_05580/Defs.lean`)**:
  When relative complements in every interval $[d, e]$ ($d \leq e$) satisfy $\sup_P \{b, f\} = e$ and $\inf_P \{b, f\} = d$ in the ambient poset $\mathbf{P}$ (`isAmbientRelativelyComplemented P`), the proof in `main.tex` goes through verbatim to yield $\mathrm{Tol}\,\mathbf{P} = \mathrm{Con}\,\mathbf{P}$ (`tol_eq_con_of_isAmbientRelativelyComplemented`). In particular, every relatively complemented lattice satisfies `isAmbientRelativelyComplemented` and hence $\mathrm{Tol}\,\mathbf{L} = \mathrm{Con}\,\mathbf{L}$ (`tol_eq_con_of_lattice_isRelativelyComplemented`).

---

### 2. Example 13 (`main.tex`, lines 396–471; Figures 5–6)

- **Source location**: `arXiv:2112.05580v1`, `main.tex`, Example 13, lines 422–433 (Figures 5–6).
- **Compiled statement**: For the 4-element crown poset $\mathbf{P} = \{a, b, c, d\}$ with $a, b < c, d$ (Figure 5), lines 422–432 list eight congruences $C_1, \dots, C_8$, including $C_6 = \{a, c\}^2 \cup \{b, d\}^2$ and $C_7 = \{a, d\}^2 \cup \{b, c\}^2$, with $(\mathrm{Con}\,\mathbf{P}, \subseteq)$ drawn on eight elements in Figure 6.
- **Mathematical note**: Neither $C_6$ nor $C_7$ satisfies condition (1) (or condition (2)) of a poset tolerance on $\mathbf{P}$:
  - For $C_6$: $(a, c) \in C_6$ and $(d, b) \in C_6$. Since $a < d$ and $b < c$ in $\mathbf{P}$, the joins $a \vee d = d$ and $c \vee b = c$ exist in $\mathbf{P}$, so condition (1) requires $(d, c) \in C_6$, which does not hold.
  - Symmetrically, for $C_7$: $(a, d) \in C_7$ and $(c, b) \in C_7$ have existing joins $a \vee c = c$ and $d \vee b = d$ in $\mathbf{P}$, whereas $(c, d) \notin C_7$.
- **Formal counterexample and repaired classification (`Papers/arxiv_2112_05580/ExamplesBasic.lean`)**:
  The disproofs `fig5C6_notMem_tol`, `fig5C6_notMem_con`, `fig5C7_notMem_tol`, and `fig5C7_notMem_con` verify $C_6, C_7 \notin \mathrm{Tol}\,\mathbf{P}$ (and hence $C_6, C_7 \notin \mathrm{Con}\,\mathbf{P}$). The theorems `tol_fig5Poset_eq`, `con_fig5Poset_eq`, and `con_eq_tol_fig5Poset` establish that $\mathbf{P}$ has exactly six tolerances and congruences, namely $\mathrm{Con}\,\mathbf{P} = \mathrm{Tol}\,\mathbf{P} = \{C_1, C_2, C_3, C_4, C_5, C_8\}$, together with `isRelativelyComplemented_fig5Poset` and `not_isBiDirected_fig5Poset`.

## Source & Attribution

- **Title**: *Tolerances on posets*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2021 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05580 (`arXiv:2112.05580`, version `arXiv:2112.05580v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, corollary, lemma, remark, and Hasse-diagram example in `arXiv:2112.05580v1` — including G. Czédli's quotient-lattice theorem cited as Theorem 6 — is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2112_05580`, with no external axiom assumptions or unformalized sections.

Two statement discrepancies identified during formalization (Theorem 11 for non-lattice relatively complemented posets and the congruence list in Example 13) are recorded alongside formal counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Overview

| Module | Mathematical Content (`main.tex` correspondence) |
|:--- |:--- |
| `Papers/arxiv_2112_05580/Defs.lean` | Lattice tolerances and congruences (`isLatticeTolerance`, `isLatticeCongruence`, connection to `LatticeCon`), poset tolerances and congruences (`posetToleranceConds`, `isTolerance`, `tol`, `isCongruence`, `con`), blocks (`isBlock`, `blocks`, Zorn's lemma covering properties), lattice-vs-poset tolerance equivalence (`isTolerance_iff_isLatticeTolerance`), Proposition 1 (`icc_prod_subset_of_mem`, `block_eq_icc_of_isLeast_isGreatest`), Theorem 2 (`block_isBiDirected_and_ordConnected`), Corollary 3 (`block_eq_icc_of_wellFounded`, `block_eq_icc_of_finite`), complemented and relatively complemented posets, and amended Theorem 11 (`tol_eq_con_of_isAmbientRelativelyComplemented`, `tol_eq_con_of_lattice_isRelativelyComplemented`). |
| `Papers/arxiv_2112_05580/QuotientPoset.lean` | Block ordering `blockLe` ($\sqsubseteq$), Remark 10 (`blockLe_icc_iff`), Theorem 8 (`QuotientPoset` and `instPartialOrderQuotientPoset`), Theorem 6 (`existsUnique_sup_block`, `existsUnique_inf_block`, `QuotientLattice`, `instLatticeQuotientLattice`), and Theorem 7 (`QuotientLattice.le_iff_blockLe`, five-way equivalence `QuotientLattice.le_tfae`, and `quotientLatticeOrderIsoQuotientPoset`). |
| `Papers/arxiv_2112_05580/QuotientIsomorphism.lean` | Grygiel–Radelecki tolerance ordering `tolLe` (reflexivity, antisymmetry, and subset inclusion), quotient relation `quotientRel` ($T/S$), Lemma 14 (`isRelRefl_and_isRelSymm_quotientRel`), Theorem 15 (`quotientRel_mem_tol`, `card_quotientPoset_le_iteratedQuotient`), and Theorem 17 (`iteratedQuotientOrderHom`, `exists_bijective_orderHom_iteratedQuotient`). |
| `Papers/arxiv_2112_05580/ExamplesBasic.lean` | Concrete finite posets (`Fig1Poset`, `Fig2Poset`, `Fig4Poset`, `Fig5Poset`, `CrownThreePoset`), Example 4 (intersection of tolerances failing directedness), Example 5 (`(tol P, ⊆)` and `(con P, ⊆)` failing to be lattices), Theorem 11 counterexample (`tol_ne_con_crownThreePoset`), Example 12 (10-element relatively complemented non-lattice), and Example 13 (crown poset congruences and disproof of $C_6, C_7$). |
| `Papers/arxiv_2112_05580/ExamplesQuotients.lean` | Example 9 (quotient chains of Figure 3), non-congruence lattice quotient witness (`fin3QuotientLatticeOrderIsoFin2`), Example 16 (Figures 7–8, iterated quotient order isomorphism $(\mathbf{P}/S)/(T/S) \cong \mathbf{P}/T$), and Example 18 (Figures 9–10, congruence counterexample showing that no bijective order-preserving map exists from $\mathbf{P}/T$ to $(\mathbf{P}/S)/(T/S)$). |
| `Papers/arxiv_2112_05580.lean` | Top-level umbrella module re-exporting all modules above. |
