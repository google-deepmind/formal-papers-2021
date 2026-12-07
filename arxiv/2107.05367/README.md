# Conditions Forcing the Existence of Relative Complements in Lattices and Posets (`arXiv:2107.05367v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the paper *"Conditions forcing the existence of relative complements in lattices and posets"* by Ivan Chajda and Helmut Länger (`arXiv:2107.05367v1`).

## Source & Attribution

- **Title**: *Conditions forcing the existence of relative complements in lattices and posets*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2021 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05367 (`arXiv:2107.05367v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and concrete Hasse-diagram examples across Sections 1–3 of `arXiv:2107.05367v1` under standard Lean axioms, using general order-theoretic infrastructure from `PaperLib.Order.RelativeComplement.Basic` and `PaperLib.Order.RelativeComplement.Forcing`:

- **Section 1 (Introduction)**: distributive and modular triples in lattices and posets (`Order.IsLatticeDistribTriple`, `Order.IsLatticeModularTriple`, `Order.IsDistribTriple`, `Order.IsModularTriple`), relative complement sets `R(a, b, x)` (`Order.relComplSet`), order-convexity of `R(a, b, x)` (`relComplSet_convex`), unbounded poset complements (`Order.IsPosetCompl`, `posetCompl_iff_bounded_compl`), uniqueness of complements under distributive triples (`lemma1_unique_complement`), and relative complementation in bounded modular lattices (`modular_lattice_relCompl`, `complemented_modular_lattice_relatively_complemented`).
- **Section 2 (Relative complements in lattices)**: necessary and sufficient conditions for `e = (a ⊔ y) ⊓ b` and `f = a ⊔ (y ⊓ b)` to belong to `R(a, b, x)` (`th1_relCompl_iff`), the modular-triple characterization when `y` is a complement of `x` (`th4_relCompl_iff_modular_triples`), the collapse `e = f` and modular-triple criterion when `(a, y, b)` is modular (`th3_relCompl_iff_of_modular_triple`, `remark_modular_triples_of_three`, `remark_modular_lattice_modular_triples`), and the four concrete lattice constructions (`Fig2Lattice`, `Fig3Lattice`, `Fig4Lattice`, `Fig5Lattice`).
- **Section 3 (Relative complements in posets)**: uniqueness of complements in distributive posets and via poset distributive triples (`prop_distributive_poset_unique_complement`, `lemma_poset_unique_complement_of_distrib_triples`), cone-extremum forcing theorems (`prop1_poset_relCompl`, `isGreatest_cone_iff`, `isLeast_cone_iff`, `th5_poset_relCompl_iff`), poset modular-triple criteria (`th8_poset_relCompl_iff_modular_triples`, `th7_isLeast_of_isGreatest`, `th7_poset_relCompl_iff_of_modular_triple`, `prop_modular_poset_relCompl`, `th9_poset_relCompl_iff_of_modular_triple_compl`, `th9_poset_relCompl_iff_of_modular_triple_compl'`), and the 12-element non-lattice poset `Fig6Poset`.

## Formalization Notes

### 1. Section 1, Fig. 1: Non-modular complemented lattice that is not relatively complemented

- **Compiled source location**: `main.tex:80–115`, Section 1 (*Introduction*), Fig. 1 (`arXiv:2107.05367v1`).
- **Mathematical observation**: Section 1 states that modularity is sufficient but not necessary for a complemented lattice to be relatively complemented, and writes: *"An example of such a non-modular lattice is depicted in Fig. 1."* While the 8-element lattice $\{0, a, b, c, d, e, f, 1\}$ depicted in Fig. 1 is indeed bounded, non-modular, and complemented, it is **not** relatively complemented:
  - The interval $[0, f] = \{0, d, f\}$ is a 3-element chain, so the interior element $d \in [0, f]$ has no relative complement in $[0, f]$ ($R(0, f, d) = \emptyset$).
  - Symmetrically, the interval $[0, e] = \{0, a, e\}$ is a 3-element chain, so the interior element $a \in [0, e]$ has no relative complement in $[0, e]$ ($R(0, e, a) = \emptyset$).
- **Formalized counterexample (`Papers/arxiv_2107_05367/LatticeExamples.lean`)**:
  - `Papers.arxiv_2107_05367.Fig1Lattice` constructs the exact 8-element lattice of Fig. 1 with verified `Lattice` and `BoundedOrder` instances.
  - `Papers.arxiv_2107_05367.fig1_not_isModularLattice` proves `¬ IsModularLattice Fig1Lattice`.
  - `Papers.arxiv_2107_05367.fig1_complementedLattice` proves `ComplementedLattice Fig1Lattice`.
  - `Papers.arxiv_2107_05367.fig1_relComplSet_d_empty` and `Papers.arxiv_2107_05367.fig1_relComplSet_a_empty` prove `relComplSet ⊥ .f .d = ∅` and `relComplSet ⊥ .e .a = ∅`.
  - `Papers.arxiv_2107_05367.fig1_not_relativelyComplemented` proves `¬ Order.IsRelativelyComplemented Fig1Lattice`.
- **Repaired example (`Papers/arxiv_2107_05367/LatticeExamples.lean`)**:
  - The general existence statement in Section 1 (*"There exist non-modular complemented lattices where every interval is also complemented, i.e. the lattice is relatively complemented"*) holds and is witnessed by `Papers.arxiv_2107_05367.NonModularRelComplLattice`, the 9-element lattice obtained by adjoining an element $g$ with $0 < g < 1$ incomparable to all six non-extremal elements of the 8-element Boolean lattice $\mathbf{2}^3$.
  - `Papers.arxiv_2107_05367.repaired_not_isModularLattice`, `Papers.arxiv_2107_05367.repaired_complementedLattice`, and `Papers.arxiv_2107_05367.repaired_relativelyComplemented` verify that `NonModularRelComplLattice` is non-modular, complemented, and relatively complemented.

### 2. Minor typographical and notational notes (`main.tex`, `arXiv:2107.05367v1`)

1. **Section 2, Fig. 5 (`main.tex:387`)**: In the Hasse diagram of Fig. 5, the vertex at coordinates $(7, 13)$ representing $b \vee d = x \vee y$ is printed with a duplicate label $e$ (matching $g$ in Fig. 2 and distinct from $e = (a \vee y) \wedge b$ at $(7, 9)$). In `Papers.arxiv_2107_05367.Fig5Lattice`, this join vertex is named `Fig5Lattice.g`.
2. **Section 3, poset statements and proof (`main.tex:458, 509, 611, 641`)**: In the first Lemma of Section 3 and the last two Theorems of Section 3, elements of the poset $\mathbf{P} = (P, \le)$ are printed as $x \in L$ and $a, b \in L$ instead of $P$; in the proof of Theorem `\ref{th5}` (`main.tex:509`), $L(c, f) = L(a)$ is printed for $L(x, f) = L(a)$.
3. **Section 3, final Theorem, condition (ii) (`main.tex:644` vs. `main.tex:660`)**: The statement of the final Theorem of Section 3 prints $L(U(a, L(y, b)), x) = LU(a, L(a, b, x))$, whereas its proof (`main.tex:660`) derives $LU(a, L(y, b, x)) = L(a)$. Because $a \le x \le b$ and $y$ is a poset complement of $x$, both $LU(a, L(a, b, x))$ and $LU(a, L(y, b, x))$ equal $L(a)$; both formulations are proved in `Papers.arxiv_2107_05367.th9_poset_relCompl_iff_of_modular_triple_compl` and `Papers.arxiv_2107_05367.th9_poset_relCompl_iff_of_modular_triple_compl'`.

## Module Organization

| Source Section | Lean Module | Main Declarations (`Papers.arxiv_2107_05367`) |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2107_05367.lean` | Re-exports all four paper modules |
| Sections 1 & 2 (theorems) | `Papers/arxiv_2107_05367/Lattices.lean` | `lemma1_unique_complement`, `modular_lattice_relCompl`, `complemented_modular_lattice_relatively_complemented`, `th1_relCompl_iff`, `th4_relCompl_iff_modular_triples`, `th3_relCompl_iff_of_modular_triple`, `remark_modular_triples_of_three`, `remark_modular_lattice_modular_triples` |
| Sections 1 & 3 (theorems) | `Papers/arxiv_2107_05367/Posets.lean` | `relComplSet_convex`, `posetCompl_iff_bounded_compl`, `prop_distributive_poset_unique_complement`, `lemma_poset_unique_complement_of_distrib_triples`, `prop1_poset_relCompl`, `isGreatest_cone_iff`, `isLeast_cone_iff`, `th5_poset_relCompl_iff`, `th8_poset_relCompl_iff_modular_triples`, `th7_isLeast_of_isGreatest`, `th7_poset_relCompl_iff_of_modular_triple`, `prop_modular_poset_relCompl`, `th9_poset_relCompl_iff_of_modular_triple_compl`, `th9_poset_relCompl_iff_of_modular_triple_compl'` |
| Section 1 (Fig. 1 & repair) & Section 2 (Figs. 2–3) | `Papers/arxiv_2107_05367/LatticeExamples.lean` | `Fig1Lattice`, `NonModularRelComplLattice`, `Fig2Lattice`, `Fig3Lattice`, `th3_modularM_fin_three_witness` |
| Section 2 (Figs. 4–5) & Section 3 (Fig. 6) | `Papers/arxiv_2107_05367/PosetExamples.lean` | `Fig4Lattice`, `Fig5Lattice`, `Fig6Poset`, `poset_theorems_nonvacuity_witness` |
