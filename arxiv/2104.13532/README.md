# Atom-Generated Planar Lattices (`arXiv:2104.13532v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Grätzer, *Atom-generated planar lattices*, `arXiv:2104.13532v1` (2021).

## Source & Attribution

- **Title**: *Atom-generated planar lattices*
- **Author(s)**: G. Grätzer
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.13532 (`arXiv:2104.13532v1`); arXiv math.RA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, corollary, and theorem in `atomgen.tex` (`arXiv:2104.13532v1`) is formalized in `namespace Papers.arxiv_2104_13532` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or conditional hypotheses. Minor typographical discrepancies in the prose and displayed formulas of Section 4 are documented in [Formalization Notes](#formalization-notes) alongside formal counterexamples and repaired statements.

Planar order diagrams (`Order.PlanarOrderDiagram`, `Order.IsPlanarOrder`), left and right boundary chains (`Order.leftBoundary`, `Order.rightBoundary`), sublattice closures (`Order.sublatticeClosure`), and Kelly–Rival / Czédli left-right ordering (`Order.LeftOf`, `Order.czedli_leftRight_lt_sup`) are imported from `PaperLib.Order.PlanarLattice.{Defs,Basic,LeftRight}`.

## Module Map & Source Correspondence

| Module | Contents & Key Declarations (`namespace Papers.arxiv_2104_13532`) | Source Reference (`atomgen.tex`) |
| :--- | :--- | :--- |
| [`SmallAGP.lean`](Papers/arxiv_2104_13532/SmallAGP.lean) | Straight-line diagrams from injective 2-realizers (`planarDiagramOfTwoRealizer`); atom-generated lattices (`atoms`, `IsAtomGenerated`) and canonical left-to-right atom enumeration (`atomEnum`, `leftOf_atomEnum_iff`); Left-Right Inequality (`leftRight_inequality`); 2-atom characterization (`agp_two_atoms_orderIso_bool_prod`); 3-atom unit-join lemma (`agp_three_atoms_sup_eq_top`); four-model classification of 3-atom AGP planar lattices (`ThreeAtomModel`, `threeAtomPlanarDiagram`, `agp_three_atoms_classification`). | Sections 1–2 (``, ``, ``, ``, ``) |
| [`BoundaryChains.lean`](Papers/arxiv_2104_13532/BoundaryChains.lean) | Atom index intervals (`atomIndexSet`, `ordConnected_atomIndexSet`, `atomIndexSet_mono`, `atomIndexSet_inf`); upper and interval atom sublattices (`upperAtomSublattice`, `intervalAtomSublattice`); decomposition `L = J_k ∪ M_k` (`prefixAtomIdeal_union_upperAtomSet_eq_univ`); explicit left and right boundary chains (`leftBoundaryAtomChain_eq_leftBoundary`, `rightBoundaryAtomChain_eq_rightBoundary`, `leftBoundaryAtomChain_spec`); `n + 1` boundary cardinality bound (`card_leftBoundary_le_card_atoms_succ`, `card_rightBoundary_le_card_atoms_succ`, `card_boundaries_le_card_atoms_succ`). | Section 1 Theorem 1 (``) & Section 3 (``, ``, ``, ``, ``, ``) |
| [`LargeAGPOrder.lean`](Papers/arxiv_2104_13532/LargeAGPOrder.lean) | Carrier `AGPElem m extra` (`6 * m + 17 + extra` elements, `4 + extra` atoms) with 6-element shells (`alpha`, `beta`, `gamma`, `delta`, `eps`, `phi`); injective 2-realizer `(agpL1, agpL2)`; bounded lattice instances; Section 4 shell inequalities and join/meet identities; atom-generation (`sublattice_closure_atoms_eq_top`); Section 4 discrepancy lemmas (`four_atom_nonjoin_min_card`, `phi_ne_gamma_inf_d1`, `top_ne_meet_of_lt_top`, `not_atomGenerated_of_delta_lt_phi`). | Section 4 (``, `\eqref{E:11}`, `\eqref{E:12}`) |
| [`LargeAGPPlanar.lean`](Papers/arxiv_2104_13532/LargeAGPPlanar.lean) | Base 11-element 4-atom AGP planar lattice `BaseK1` ($\mathsf{K}_1$, `baseK1PlanarDiagram`, `baseK1_join_of_atoms_iff`); order and meet-subsemilattice embeddings `embedK1 : BaseK1 → AGPElem 0 0` and `embedShell`; planar diagrams `agpPlanarDiagram` and inductive 4-atom family `AGPK n` ($\mathsf{K}_n$, `natCard_agpK`); Theorem 2 (`exists_planar_agp_lattice`, `exists_planar_agp_lattice_nat`); boundary-size sharpness (`card_boundaries_agpElem_zero`). | Section 1 Theorem 2 (``) & Section 4 (``, ``, ``, ``) |

## Formalization Notes

Sections 1–3 and both main theorems (`` and ``) of G. Grätzer, *Atom-generated planar lattices*, `arXiv:2104.13532v1` (`atomgen.tex`), hold as stated. In the concrete inductive construction of Section 4 (``), the prose and displayed equations `\eqref{E:11}`–`\eqref{E:12}` contain four minor typographical slips; none affect Theorem 2 (``).

1. **Element count of the base lattice $\mathsf{K}_1$ (`atomgen.tex:331`)**
   - **Source text**: Line 331 refers to $\mathsf{K}_1$ as *"the ten-element lattice of Figure 2"*, noting on lines 334–337 that all elements except $b_1 = (a_1 \vee a_2) \wedge (a_2 \vee a_3)$ and $b_2 = (a_2 \vee a_3) \wedge (a_3 \vee a_4)$ are joins of atoms.
   - **Discrepancy & formal verification**: Counting $\bot = 0$, the four atoms $a_1, a_2, a_3, a_4$, the three adjacent joins $d_1 = a_1 \vee a_2$, $c = a_2 \vee a_3$, $d_2 = a_3 \vee a_4$, the top element $i = a_1 \vee a_2 \vee a_3 \vee a_4$, and the two meets $b_1, b_2$ yields $11$ distinct elements rather than $10$. Theorem `Papers.arxiv_2104_13532.four_atom_nonjoin_min_card` (`LargeAGPOrder.lean`) proves that any finite bounded lattice with four distinct atoms generating $\top$ in which $(a_1 \vee a_2) \wedge (a_2 \vee a_3)$ and $(a_2 \vee a_3) \wedge (a_3 \vee a_4)$ are not joins of nonempty subsets of $\{a_1, a_2, a_3, a_4\}$ has `11 ≤ Nat.card L`. On the concrete 4-atom AGP planar lattice `BaseK1` (`LargeAGPPlanar.lean`), `natCard_baseK1` and `natCard_baseK1_ne_ten` verify `Nat.card BaseK1 = 11 ≠ 10` (`eleven_le_natCard_baseK1`).

2. **Order relation for $\delta_1$ in `\eqref{E:11}` (`atomgen.tex:358`)**
   - **Source text**: Line 358 displays $\delta_1 < \varphi_1$ (`\gd_1 < \gf_1`) among the order relations for the six elements $\alpha_1, \beta_1, \gamma_1, \delta_1, \varepsilon_1, \varphi_1$ added to $\mathsf{K}_1$ to form $\mathsf{K}_2$.
   - **Discrepancy & formal verification**: Theorem `Papers.arxiv_2104_13532.not_atomGenerated_of_delta_lt_phi` (`LargeAGPOrder.lean`) proves that if a bounded lattice consists of the $16$ elements $S = \{\bot, a_1, a_2, a_3, a_4, b_1, b_2, d_1, c, d_2, \alpha_1, \beta_1, \gamma_1, \varepsilon_1, \varphi_1, \top\}$ together with a distinct element $\delta_1 \notin S$ satisfying $\delta_1 < \varphi_1$, then $S$ is already a proper sublattice containing all four atoms, so $\delta_1$ is not generated by the atoms. In the symmetric 6-element shell (`AGPElem m extra`), $\delta_1 = \varepsilon_1 \vee \varphi_1$ lies on the central axis with $c < \delta_1 < \gamma_1$ and $\varepsilon_1, \varphi_1 < \delta_1$ (`c_lt_delta_lt_gamma`, `eps_lt_delta_and_phi_lt_delta`, and `not_delta_lt_phi_agpElem`).

3. **Right-hand meet formula for $\varphi_1$ in `\eqref{E:12}` (`atomgen.tex:362`)**
   - **Source text**: Line 362 writes $\varphi_1 = \gamma_1 \wedge d_1$ (`\gf_1 = \gg_1 \mm d_1`) next to $\varepsilon_1 = d_1 \wedge \gamma_1$.
   - **Discrepancy & formal verification**: Since $a_3 \le b_2 < \varphi_1$ (`\eqref{E:11}`) whereas $a_3 \not\le d_1$, $\varphi_1$ cannot lie below $d_1$. Theorem `Papers.arxiv_2104_13532.phi_ne_gamma_inf_d1` (`LargeAGPOrder.lean`) proves $\varphi_1 \ne \gamma_1 \wedge d_1$ in general and `phi_ne_gamma_inf_d1_agpElem` refutes it on `AGPElem m extra`; the symmetric identity is $\varphi_1 = \gamma_1 \wedge d_2$ (`phi_last_eq_gamma_inf_d2`).

4. **Final meet equation in `\eqref{E:12}` (`atomgen.tex:363`)**
   - **Source text**: Line 363 writes $1 = \varepsilon_1 \wedge \varphi_1$ (`1 = \ge_1 \mm \gf_1`), while line 360 lists $\gamma_1 = \alpha_1 \wedge \beta_1$ twice.
   - **Discrepancy & formal verification**: Because $\varepsilon_1 < d_1 < \alpha_1 < i = 1$ (`\eqref{E:11}`), $\varepsilon_1 \wedge \varphi_1 \le \varepsilon_1 < 1$. Theorem `Papers.arxiv_2104_13532.top_ne_meet_of_lt_top` and `top_ne_eps_inf_phi_agpElem` (`LargeAGPOrder.lean`) prove $\top \ne \varepsilon_1 \wedge \varphi_1$; in `AGPElem m extra`, $\varepsilon_1 \wedge \varphi_1 = \bot$ (`eps_inf_phi_eq_bot`), $\delta_1 = \varepsilon_1 \vee \varphi_1$ (`delta_eq_eps_sup_phi`), and $\alpha_1 \vee \beta_1 = \top$ (`alpha_last_sup_beta_last_eq_top`).
