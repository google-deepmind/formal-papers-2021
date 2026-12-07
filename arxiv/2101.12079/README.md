# Formalization of `arXiv:2101.12079v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sheffer operation in relational systems** by Ivan Chajda and Helmut Länger.

## Formalization Notes

This file documents three statement and proof discrepancies identified in the compiled source
`main.tex` (`arXiv:2101.12079v1`), together with compiling
counterexamples, explicit negated literal statements, and the amended statements proved in
`Papers/arxiv_2101_12079/`.

---

### 1. Parenthesization of Equation `(\ref{equ8})` in Transitivity Characterization

- **Source location**: `main.tex` (`arXiv:2101.12079v1`),
  Section 4, Equation `(\ref{equ8})` (line 338), compared with the proof in lines 348–349 and
  line 355.
- **Note**: Equation `(\ref{equ8})` is printed as
  $$x\mid (((x\mid y)\mid (x\mid y))\mid z)\mid (((x\mid y)\mid (x\mid y))\mid z) \approx ((x\mid y)\mid (x\mid y))\mid z,$$
  without outer parentheses grouping the two trailing occurrences of $w := ((x \mid y) \mid (x \mid y)) \mid z$. Under standard left-associative binary operator precedence, the printed expression parses as $(x \mid w) \mid w \approx w$, whereas the proof on lines 348–349 and line 355 uses the right-associated grouping $x \mid (w \mid w) \approx w$ (which abbreviates $x \mid (((x \mid y)' \mid z)') \approx (x \mid y)' \mid z$).
  On the two-element Boolean algebra $(\{\mathrm{false}, \mathrm{true}\}, \mid)$ with Sheffer NAND operation $x \mid y := \neg x \lor \neg y$ (whose induced relation is the transitive lattice order $\le$), the left-associated identity $(x \mid w) \mid w = w$ fails at $x = y = z = \mathrm{false}$ (where $w = (\mathrm{true} \mid \mathrm{true}) \mid \mathrm{false} = \mathrm{true}$, $x \mid w = \mathrm{true}$, $(x \mid w) \mid w = \mathrm{false} \ne \mathrm{true}$), whereas the right-associated identity $x \mid (w \mid w) = w$ holds identically.
- **Formal counterexample**:
  - `Papers.arxiv_2101_12079.boolNand_isAssigned_le`, `Papers.arxiv_2101_12079.boolNand_fails_left_assoc_equ8`,
    and `Papers.arxiv_2101_12079.literal_equ8_iff_transitive_false` (`Papers/arxiv_2101_12079/Errata.lean`),
    together with `Papers.arxiv_2101_12079.boolNand_satisfies_right_assoc_equ8`.
- **Formalized statement**:
  - `Papers.arxiv_2101_12079.transitive_iff_sheffer_eq` (`Papers/arxiv_2101_12079/Properties.lean`) characterizes
    transitivity of $R$ via the right-associated identity $x \mid (w \mid w) = w$.

---

### 2. Omitted Reflexivity Hypothesis in the Twist-Product Embedding Theorem (`Theorem \ref{th5}`)

- **Source location**: `main.tex` (`arXiv:2101.12079v1`),
  Section 5, `Theorem \ref{th5}` (lines 513–519) and its proof (lines 524 and 533).
- **Note**: Section 2 (lines 165–174) defines a *directed* relational system $(A, R)$ solely by $U(x, y) \ne \emptyset$ and $L(x, y) \ne \emptyset$ for all $x, y \in A$, reserving reflexivity (`(\ref{equ4})`) for a *directed relational system with involution*. `Theorem \ref{th5}` assumes only that $\mathbf{A} = (A, R)$ is a relational system (and directed in part `(i)`), omitting `Reflexive R` (and `R a a` in part `(ii)`). However, line 524 invokes $(a, a), (b, b) \in R$ to establish reflexivity of $S$, and line 533 relies on $(a, a) \in R$ for $(b, c) \in R \iff ((b, a), (c, a)) \in S$.
  Without reflexivity of $R$:
  1. On the directed non-reflexive system $(\mathrm{Fin}\ 3, \ne)$, the twist-product relation $S$ is not reflexive at $(0, 0)$ (`0 ≠ 0` is false), and $x \mapsto (x, 0)$ is not a strong homomorphism or relational embedding because $0 \ne 1$ holds while $((0, 0), (1, 0)) \in S$ fails.
  2. The same failures occur on the directed transitive non-reflexive system $(\mathbb{Z}, <)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2101_12079.fin3_ne_isRelDirected`, `Papers.arxiv_2101_12079.fin3_ne_twistRel_not_reflexive`,
    `Papers.arxiv_2101_12079.fin3_ne_twistAnchor_not_strongHom`, `Papers.arxiv_2101_12079.fin3_ne_twistAnchor_not_relEmbedding`,
    and `Papers.arxiv_2101_12079.literal_th5_false` (`Papers/arxiv_2101_12079/Errata.lean`).
  - `Papers.arxiv_2101_12079.int_lt_isRelDirected`, `Papers.arxiv_2101_12079.int_lt_twistRel_not_reflexive`,
    `Papers.arxiv_2101_12079.int_lt_twistAnchor_not_strongHom`, and
    `Papers.arxiv_2101_12079.int_lt_twistAnchor_not_relEmbedding` (`Papers/arxiv_2101_12079/Errata.lean`).
- **Amended and partial positive statements**:
  - `Papers.arxiv_2101_12079.twistProduct` and `Papers.arxiv_2101_12079.twistEmbedding` (`Papers/arxiv_2101_12079/TwistKleene.lean`)
    make reflexivity `∀ x : A, R x x` (respectively `R a a`) explicit.
  - `Papers.arxiv_2101_12079.twistProduct_directed_and_involution_of_directed` (`Papers/arxiv_2101_12079/Errata.lean`)
    proves that directedness of $(A, R)$ alone suffices for $(A^2, S)$ to be directed and for
    $(x, y)^* = (y, x)$ to be an antitone involution on $(A^2, S)$.

---

### 3. Omitted Reflexivity Hypothesis and Incomplete Directedness Proof in the Kleene Embedding Theorem

- **Source location**: `main.tex` (`arXiv:2101.12079v1`),
  Section 5, Kleene twist-product theorem (lines 602–608) and its proof (lines 613 and 619).
- **Note**:
  1. As in `Theorem \ref{th5}`, the theorem assumes only that $\mathbf{A} = (A, R)$ is directed (and that $R$ is transitive in part `(i)`), omitting `Reflexive R` (and `R a a`). On the directed transitive non-reflexive system $(\mathbb{Z}, <)$, $(0, 0) \in P_0(\mathbb{Z})$, yet $T((0, 0), (0, 0))$ fails (so $(P_0(\mathbb{Z}), T, {}^*)$ is not reflexive and hence not a directed relational system with involution under Section 2's definition), and $0 < 1$ holds while $((0, 0), (1, 0)) \notin T$.
  2. In addition, line 613 cites `Theorem \ref{th5}` to conclude that $(P_a(\mathbf{A}), T, {}^*)$ is directed, which shows $U_S((b, c), (d, e)) \ne \emptyset$ in the ambient twist-product $A^2$ rather than $U_S((b, c), (d, e)) \cap P_a(\mathbf{A}) \ne \emptyset$. Directedness inside $P_a(\mathbf{A})$ does hold using directedness and transitivity of $R$: choosing $w_1 \in U(b, d)$, $u \in U(w_1, a)$, $w_2 \in L(c, e)$, and $v \in L(w_2, a)$ ensures $(u, v) \in P_a(\mathbf{A}) \cap U_S((b, c), (d, e))$.
- **Formal counterexamples**:
  - `Papers.arxiv_2101_12079.int_lt_paTwistRel_not_reflexive`,
    `Papers.arxiv_2101_12079.int_lt_paAnchor_not_strongHom`,
    `Papers.arxiv_2101_12079.int_lt_paAnchor_not_relEmbedding`, and
    `Papers.arxiv_2101_12079.literal_kleene_embedding_false` (`Papers/arxiv_2101_12079/Errata.lean`).
- **Amended and partial positive statements**:
  - `Papers.arxiv_2101_12079.paKleeneRelSystem`, `Papers.arxiv_2101_12079.paKleeneRelSystem_isKleene`, and `Papers.arxiv_2101_12079.paTwistEmbedding`
    (`Papers/arxiv_2101_12079/KleeneSystems.lean`) add `∀ x : A, R x x` (respectively `R a a`) and
    prove directedness directly inside $P_a(\mathbf{A})$.
  - `Papers.arxiv_2101_12079.paKleene_directed_involution_kleene_of_directed_trans`
    (`Papers/arxiv_2101_12079/Errata.lean`) proves that directedness and transitivity alone suffice
    for $(P_a(\mathbf{A}), T)$ to be nonempty and directed and to carry a Kleene involution.

## Source & Attribution

- **Title**: Sheffer operation in relational systems
- **Authors**: Ivan Chajda, Helmut Länger
- **Source**: [arXiv:2101.12079](https://arxiv.org/abs/2101.12079) (`arXiv:2101.12079v1`, `main.tex`; `SOURCE_LICENSE.txt` records `arXiv ID: 2101.12079`, `Journal: arXiv math.RA (2021)`, `Publication Date: 2021-01-28`)
- **Copyright**: Copyright © 2021 Ivan Chajda, Helmut Länger (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2101_12079.lean` and `Papers/arxiv_2101_12079/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this adapted work or its maintainers.

## Scope

This formalization covers all formal definitions, lemmas, theorems, remarks, and concrete examples in `arXiv:2101.12079v1` (`main.tex`): Sheffer groupoids and involution-lattice Sheffer operations (Section 2), the bidirectional representation correspondence between Sheffer groupoids and directed relational systems with involution (Section 3), Sheffer characterizations of symmetry, antisymmetry, transitivity, boundedness, and complementedness together with congruence distributivity of weak-commutativity Sheffer varieties (Section 4), relational/Sheffer homomorphisms, kernel congruences, and twist-product embeddings (Section 5), and Kleene relational systems, distributive Kleene posets, and $P_a(\mathbf{A})$ Kleene twist embeddings (Section 5). All declarations reside in `namespace Papers.arxiv_2101_12079`.

Every declaration in `Papers.arxiv_2101_12079` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. Three statement and proof discrepancies in the compiled source (missing outer parentheses in Equation `(\ref{equ8})` of Section 4, and omitted reflexivity hypotheses plus a missing directedness argument inside $P_a(\mathbf{A})$ in Section 5) are amended in the main modules and documented with compiling counterexamples, explicit negated literal statements, and unamended partial positive theorems in [Formalization Notes](#formalization-notes).

## Module and Source Map

All declarations below reside in `namespace Papers.arxiv_2101_12079`:

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (``, ``, ``, ``, ``–``) | `Papers/arxiv_2101_12079/Basic.lean` | `ShefferGroupoid`, `Ex1`, `involutionLatticeShefferJoin_groupoid`, `involutionLatticeShefferMeet_groupoid`, `booleanAlgebraShefferJoin_groupoid`, `sheffer_ax1_not_implies_ax2`, `sheffer_ax2_not_implies_ax1`, `upperCone`, `lowerCone`, `IsRelDirected`, `IsRelAntitone`, `IsRelInvolution`, `lowerCone_eq_image_upperCone`, `DirectedRelSystemWithInv` |
| Section 3 (``, ``, ``, ``) | `Papers/arxiv_2101_12079/Representation.lean` | `invOfSheffer`, `relOfSheffer`, `inducedRelSystem`, `ex1_inducedRelSystem_rel_iff`, `ex1_inducedRelSystem_inv`, `IsAssignedShefferOp`, `assignedOp`, `isAssignedShefferOp_iff`, `isAssignedShefferOp_lowerCone_iff`, `assignedGroupoid`, `inducedRelSystem_of_isAssigned`, `inducedRelSystem_assignedGroupoid_eq`, `assignedOp_eq_of_stroke_eq_self`, `ex1_upperCone_a_b`, `ex1_assigned_ne_stroke` |
| Section 4 (``, ``, ``, ``, ``) | `Papers/arxiv_2101_12079/Properties.lean` | `symmetric_iff_sheffer_eq`, `fin4CycleRelSystem`, `antisymmetric_iff_sheffer`, `antisymmetric_of_comm`, `transitive_iff_sheffer_eq`, `IsBoundedRelSystem`, `IsComplementedRelSystem`, `IsComplementedRelSystem.lowerCone_inv_eq_singleton`, `isBoundedRelSystem_iff_sheffer`, `isComplementedRelSystem_iff_sheffer`, `bool_isComplementedRelSystem`, `shefferLanguage`, `shefferDistVariety`, `isCongruenceDistributiveClass_shefferDistVariety`, `shefferGroupoid_mem_shefferDistVariety_of_comm`, `ex1_not_mem_shefferDistVariety` |
| Section 5, homomorphisms & twist-products (``, ``) | `Papers/arxiv_2101_12079/TwistKleene.lean` | `IsStrongRelHom`, `IsRelInvHom`, `IsShefferHom`, `shefferHom_isRelInvHom`, `boundedCanonicalStroke`, `boundedCanonicalStroke_isAssigned`, `strongRelInvHom_to_shefferHom_of_bounded`, `kerShefferCongruence`, `exists_assigned_shefferHom_of_surjective_ker`, `exists_assigned_shefferHom_of_kerCongruence`, `prodBoolPreorderRelSystem`, `twistRel`, `twistInv`, `twistRel_upperCone`, `twistProduct`, `twistEmbedding`, `twistStroke_isAssigned`, `twistStroke_shefferGroupoid` |
| Section 5, Kleene relational systems & $P_a(\mathbf{A})$ | `Papers/arxiv_2101_12079/KleeneSystems.lean` | `RelSet`, `IsKleeneRelSystem`, `IsKleenePoset`, `kleenePoset_isKleeneRelSystem`, `kleeneLattice_isKleeneRelSystem`, `kleeneLattice_isKleenePoset`, `NonLatticeKleenePoset`, `deMorganDiamond_not_isKleenePoset`, `paSubset`, `paKleeneRelSystem`, `paKleeneRelSystem_isKleene`, `paTwistEmbedding`, `paSubsystemEmbedding`, `pa_isSubsystem_twist` |
| Sections 4–5 source discrepancy witnesses | `Papers/arxiv_2101_12079/Errata.lean` | `boolNand_fails_left_assoc_equ8`, `boolNand_satisfies_right_assoc_equ8`, `literal_equ8_iff_transitive_false`, `fin3_ne_twistRel_not_reflexive`, `fin3_ne_twistAnchor_not_strongHom`, `fin3_ne_twistAnchor_not_relEmbedding`, `int_lt_twistRel_not_reflexive`, `int_lt_twistAnchor_not_strongHom`, `int_lt_twistAnchor_not_relEmbedding`, `int_lt_paTwistRel_not_reflexive`, `int_lt_paAnchor_not_strongHom`, `int_lt_paAnchor_not_relEmbedding`, `literal_th5_false`, `literal_kleene_embedding_false`, `twistProduct_directed_and_involution_of_directed`, `paKleene_directed_involution_kleene_of_directed_trans` |

## Verification

- Build: `lake build`
- Lint & axiom audit: `lake exe runLinter --no-build`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2101_12079'`
