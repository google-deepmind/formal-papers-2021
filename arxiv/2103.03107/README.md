# Comment to: "Generalized hyperideals in locally associative left almost semihypergroups" (`arXiv:2103.03107v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Niovi Kehayopulu's note *Comment to: "Generalized hyperideals in locally associative left almost semihypergroups"* (`arXiv:2103.03107v1`, submitted 2021-03-03; compiled source `main.tex`, lines 36–313 ending at `\end{document}`).

## Source & Attribution

- **Title**: *Comment to: "Generalized hyperideals in locally associative left almost semihypergroups"*
- **Author(s)**: Niovi Kehayopulu
- **Copyright**: Copyright © 2021 Niovi Kehayopulu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03107 (`arXiv:2103.03107v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, structural comparisons, setwise power non-associativity results for arbitrary $n \ge 3$, singleton-embedding characterizations, and finite table counterexamples in `arXiv:2103.03107v1`, built over `Mathlib` and the reusable library module `PaperLib.Algebra.Hyperstructure.LeftAlmostHyperstructure.Basic`. Every paper-specific definition, carrier, theorem, and local instance is placed inside `namespace Papers.arxiv_2103_03107`.

Bibliographic remarks comparing theorem numbers and citation lists across external preprints (`main.tex`, lines 216–257 and 270–278) are prose commentary on external publications and are not formalized.

## Module Overview

| Module | Source correspondence (`main.tex`, `arXiv:2103.03107v1`) | Key formalized content |
| :--- | :--- | :--- |
| [`PaperLib.Algebra.Hyperstructure.LeftAlmostHyperstructure.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Hyperstructure/LeftAlmostHyperstructure/Basic.lean) | Reusable foundations (lines 61–106, 142–167) | `LeftAlmostGroupoid` (mediality, identity rigidity, `DiffMagma`, `LeftZeroMagma`), `Hyperop.NonemptySubset` ($\mathcal{P}^*(H)$), `LeftAlmostHypergroupoid`, setwise lifting equivalence, `FreeMagma.evalConst`, and `Hyperop.ParityShift6` |
| [`GroupoidsAndPowers.lean`](Papers/arxiv_2103_03107/GroupoidsAndPowers.lean) | Lines 49–106, 142–167, 210–278 | Variety separation between $\mathcal{LA}$-groupoids and semigroups, commutative-semigroup and identity bridges, ordered semigroup associativity vs. `AffineOrderedMagma`, `NilpotentFourMagma`, induced subset product `subsetMul`, setwise $\mathcal{LA}$-hypergroupoid and mediality bridges, mutual independence of `IsLine86Hyperop`, arbitrary-$n \ge 3$ power non-associativity (`leftPow`, `rightPow`, `leftAssocTree`, `rightCubeLeftTree`), singleton embedding homomorphism, and strict joint non-vacuity |
| [`Counterexamples.lean`](Papers/arxiv_2103_03107/Counterexamples.lean) | Lines 109–140, 169–209 | Explicit finite hypergroupoids `Table1Elem` ($5 \times 5$) and `Table2Elem` ($4 \times 4$), step-by-step setwise product calculations, refutations of `Hyperop.IsLeftInversive` and line-86 variants, and positive multivalued witness |
| [`Papers/arxiv-2103.03107.lean`](Papers/arxiv_2103_03107/) | Full note umbrella | Top-level umbrella re-exporting all formalization modules |

## Formalization Notes

Two statement discrepancies identified in the compiled LaTeX source of Niovi Kehayopulu, *Comment to: "Generalized hyperideals in locally associative left almost semihypergroups"* (`arXiv:2103.03107v1`, submitted 2021-03-03; `main.tex`, lines 36–313 ending at `\end{document}`) are documented below together with explicit Lean 4 counterexamples on canonical carriers and the exact mathematical theorems proved in the formalization:

1. Variable mismatch in the quoted $\mathcal{LA}$-semihypergroup identity $(x \circ y) \circ z = (z \circ y) \circ z$ (`main.tex`, lines 85–87 vs. lines 134–136 and 163–165).
2. Singleton-embedding inclusion direction between $\mathcal{LA}$-groupoids and $\mathcal{LA}$-hypergroupoids (`main.tex`, lines 258–260).

---

### 1. Variable mismatch in the quoted $\mathcal{LA}$-semihypergroup identity

- **Source location**: `main.tex` (`arXiv:2103.03107v1`), lines 85–87 (contrasted with lines 134–136 and 163–165).
- **Source statement**: At lines 85–87, the defining equation of an $\mathcal{LA}$-semihypergroup quoted from [5] is printed as
  $$(x \circ y) \circ z = (z \circ y) \circ z \quad \text{for all } x, y, z \in H,$$
  with $z$ appearing twice on the right-hand side, whereas lines 134–136 write $(x \circ y) \circ z = (z \circ y) \circ x$ and the corrected definition at lines 163–165 states
  $$(a \circ b) * \{c\} = (c \circ b) * \{a\} \quad \text{for all } a, b, c \in H.$$
- **Discrepancy**: Even after resolving the outer operation $\circ$ to the induced subset product $*$, the identity $(x \circ y) * \{z\} = (z \circ y) * \{z\}$ (`Papers.arxiv_2103_03107.IsLine86Hyperop`) is logically independent of the left inversive hyperoperation law $(a \circ b) * \{c\} = (c \circ b) * \{a\}$ (`Hyperop.IsLeftInversive`). On the singleton hypergroupoid induced by `Hyperop.DiffMagma (Fin 3)` (with $x \cdot y = y - x$ and $x \circ y = \{y - x\}$), `Hyperop.IsLeftInversive` holds identically, whereas at $(x, y, z) = (1, 0, 0)$ we have $(1 \circ 0) * \{0\} = \{1\} \ne \{0\} = (0 \circ 0) * \{0\}$. Conversely, on `Bool` with right-zero singleton hyperoperation $x \circ y = \{y\}$, `IsLine86Hyperop` holds identically while `Hyperop.IsLeftInversive` fails at $(a, b, c) = (\mathrm{false}, \mathrm{false}, \mathrm{true})$.
- **Lean counterexamples and verification** ([`GroupoidsAndPowers.lean`](Papers/arxiv_2103_03107/GroupoidsAndPowers.lean), [`Counterexamples.lean`](Papers/arxiv_2103_03107/Counterexamples.lean)):
  - `Papers.arxiv_2103_03107.exists_leftInversive_not_line86`: proves that the singleton hypergroupoid on `Hyperop.DiffMagma (Fin 3)` satisfies `Hyperop.IsLeftInversive` while failing `Papers.arxiv_2103_03107.IsLine86Hyperop`.
  - `Papers.arxiv_2103_03107.exists_line86_not_leftInversive`: proves that the right-zero singleton hyperoperation on `Bool` satisfies `Papers.arxiv_2103_03107.IsLine86Hyperop` while failing `Hyperop.IsLeftInversive`.
  - `Papers.arxiv_2103_03107.table1_not_isLeftInversive`, `Papers.arxiv_2103_03107.table1_not_line86`, `Papers.arxiv_2103_03107.table2_not_isLeftInversive`, and `Papers.arxiv_2103_03107.table2_not_line86`: prove that both candidate tables fail both `Hyperop.IsLeftInversive` and `Papers.arxiv_2103_03107.IsLine86Hyperop`.
  - `Papers.arxiv_2103_03107.laHypergroupoid_iff_setwise` and `Papers.arxiv_2103_03107.laHypergroupoid_iff_set`: establish the repaired equivalence between `Hyperop.IsLeftInversive` and the setwise left inversive law on $\mathcal{P}^*(H)$ and $\mathcal{P}(H)$.

---

### 2. Embedding direction between $\mathcal{LA}$-groupoids and $\mathcal{LA}$-hypergroupoids

- **Source location**: `main.tex` (`arXiv:2103.03107v1`), lines 258–260.
- **Source statement**: *"As far as the fourth section (Conclusions) is concerned, it is obvious that an $\mathcal{LA}$-groupoid is not $\mathcal{LA}$-hypergroupoid in general (no Reference to this was needed). From this the authors conclude that the results of their paper generalize the results of $\mathcal{LA}$-groupoids."*
- **Discrepancy**: As explained in the abstract (`main.tex`, lines 49–54) and the text (`main.tex`, lines 94–101), a single-valued binary operation $\cdot : S \times S \to S$ is not literally a hyperoperation $\circ : S \times S \to \mathcal{P}^*(S)$ without passing to singletons $x \circ y := \{x \cdot y\}$ and the induced subset product $*$. Under this canonical singleton identification, however, the inclusion goes in the opposite direction: **every** $\mathcal{LA}$-groupoid $(S, \cdot)$ induces an $\mathcal{LA}$-hypergroupoid $(S, x \mapsto y \mapsto \{x \cdot y\})$ (with $x \mapsto \{x\}$ an injective magma homomorphism into $(\mathcal{P}^*(S), *)$), whereas conversely an $\mathcal{LA}$-hypergroupoid $(H, \circ)$ need not arise from any binary operation via singletons (which is why $\mathcal{LA}$-hypergroupoids generalize $\mathcal{LA}$-groupoids).
- **Lean witnesses and verified theorems** ([`GroupoidsAndPowers.lean`](Papers/arxiv_2103_03107/GroupoidsAndPowers.lean)):
  - `Papers.arxiv_2103_03107.singleton_isLAHypergroupoid_iff`, `Papers.arxiv_2103_03107.laGroupoid_induces_laHypergroupoid`, `Papers.arxiv_2103_03107.singleton_magma_hom`, `Papers.arxiv_2103_03107.forall_laGroupoid_singleton_isLeftInversive`, and `Papers.arxiv_2103_03107.not_exists_laGroupoid_not_singletonLAHypergroupoid`: prove that $(S, x \mapsto y \mapsto \{x \cdot y\})$ is an $\mathcal{LA}$-hypergroupoid if and only if $(S, \cdot)$ is an $\mathcal{LA}$-groupoid, so no `LeftAlmostGroupoid` can fail the left inversive law under singleton embedding.
  - `Papers.arxiv_2103_03107.exists_laHypergroupoid_not_singleton`: exhibits a nontrivial finite `LeftAlmostHypergroupoid` (`Hyperop.ParityShift6`, in which every hyperproduct has two distinct elements) whose hyperoperation is not of the form `Hyperop.singletonHop mul` for any binary multiplication `mul : H → H → H`.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2103_03107'
```
