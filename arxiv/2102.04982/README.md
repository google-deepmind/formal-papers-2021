# Negotiation Sets: A General Framework (`arXiv:2102.04982`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), of Tomasz Witczak's preprint *"Negotiation sets: a general framework"*
(`arXiv:2102.04982`, submitted `2021-02-09`).

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Tomasz Witczak's
preprint *"Negotiation sets: a general framework"* (`arXiv:2102.04982`, submitted `2021-02-09`,
compiled source `main.tex`).

### 1. Empty Index Set ($J = \emptyset$) in Generalized Minimalization and Multi-Agent Theorems

- **Source location**: `main.tex` (`arXiv:2102.04982`), Section 2.1:
  Definition of generalized minimalization (lines 146–158), the order-comparison lemma (lines
  166–186), and the multi-agent De Morgan theorem (``, lines 196–242).
- **Note**: The source states "$X$ is a non-empty universe, $J$ is an arbitrary set" and
  defines $\odot_{j \in J} A_j = [\bigcap_{j \in J} A_j^1, \bigcup_{j \in J} A_j^2]$ without
  requiring $J \neq \emptyset$. Under standard set-theoretic conventions on a non-empty universe $X$,
  when $J = \emptyset$ we have $\bigcap_{j \in \emptyset} A_j^1 = X$ and
  $\bigcup_{j \in \emptyset} A_j^2 = \emptyset$:
  1. The pair $[\bigcap_{j \in \emptyset} A_j^1, \bigcup_{j \in \emptyset} A_j^2] = [X, \emptyset]$
     does not satisfy $A^1 \subseteq A^2$, so $\odot_{j \in \emptyset} A_j$ is not a negotiation set.
  2. In part (1) of the order-comparison lemma, taking $B = [\emptyset, \emptyset]$ gives
     $A_j \subseteq B$ vacuously for all $j \in \emptyset$, while
     $\bigcap_{j \in \emptyset} A_j^1 = X \not\subseteq \emptyset = B^1$.
  3. In part (2) of the order-comparison lemma, taking $B = [X, X]$ gives $B \subseteq A_j$
     vacuously for all $j \in \emptyset$, whereas
     $\oplus_{j \in \emptyset} A_j = [\emptyset \cap X, X] = [\emptyset, X]$, so
     $B^1 = X \not\subseteq \emptyset = (\oplus_{j \in \emptyset} A_j)^1$.
  4. All four componentwise inclusions in Theorem `` reduce to $X \subseteq \emptyset$
     when $J = \emptyset$, and their proofs (lines 180, 182, 233, 235, 237, 239) implicitly use
     $\bigcap_{j \in J} S_j \subseteq \bigcup_{j \in J} S_j$ or witness extraction from $J$.
- **Lean counterexamples**: Proved in [Basic.lean](Papers/arxiv_2102_04982/Basic.lean) and
  [ExamplesAndErrata.lean](Papers/arxiv_2102_04982/ExamplesAndErrata.lean) on `NegotiationSet Bool` (with `Nonempty Bool`)
  and `J = Empty`:
  - `Papers.arxiv_2102_04982.rawIMinimalizationPair_not_subset_of_isEmpty` and
    `Papers.arxiv_2102_04982.emptyIndex_rawMinimalization_fails`
  - `Papers.arxiv_2102_04982.emptyIndex_lemma25_part1_fails` and
    `Papers.arxiv_2102_04982.emptyIndex_lemma25_part2_fails`
  - `Papers.arxiv_2102_04982.emptyIndex_theorem27_part1_fails` through
    `Papers.arxiv_2102_04982.emptyIndex_theorem27_part4_fails`
- **Amended formalization**: Adding the sharp hypothesis `[Nonempty J]` restores well-definedness
  of `Papers.arxiv_2102_04982.iMinimalization` and validates both the order-comparison lemma
  (`Papers.arxiv_2102_04982.iMinimalization_subset_iUnion_subset`,
  `Papers.arxiv_2102_04982.subset_iInter_subset_iRelativeMaximalization`) and all four parts of
  Theorem `` (`Papers.arxiv_2102_04982.deMorgan_iMinimalization_iRelativeMaximalization`).

### 2. Necessity Ranges in the Three-Agent Car-Trip Example

- **Source location**: `main.tex` (`arXiv:2102.04982`), Section 2.1,
  three-agent car-trip example (lines 254–277, specifically lines 270 and 274).
- **Note**: On the 11-element universe $X = \{a, b, c, d, e, f, g, h, i, k, l\}$ with
  $A = [\{a, d\}, \{a, d, f, g, h\}]$, $B = [\{a, b, d\}, \{a, b, d, f, i, l\}]$, and
  $C = [\{a, h\}, \{a, d, h, k\}]$, the source writes:
  - $(A \oplus B) \oplus C = [\{a, d\}, \{a, d, f\}] \oplus C = [\{a\}, \{a, d\}]$ (line 270), and
  - $(B \oplus C) \odot A = [\{a\}, \{a, d\}] \odot A = [\{a\}, \{a, d, f, g, h\}]$ (line 274).

  However, $d$ lies in $A^1$, $B^1$, and $C^2$, so $d \in (A^1 \cup B^1 \cup C^1) \cap (A^2 \cap B^2 \cap C^2)$
  and $d \in (B^1 \cup C^1) \cap (B^2 \cap C^2)$. Consequently:
  - $(A \oplus B) \oplus C = [\{a, d\}, \{a, d\}]$,
  - $B \oplus C = [\{a, d\}, \{a, d\}]$, and
  - $(B \oplus C) \odot A = [\{a, d\}, \{a, d, f, g, h\}]$.
- **Lean counterexamples**: Proved on the 11-element inductive type `Papers.arxiv_2102_04982.TripItem`
  in [ExamplesAndErrata.lean](Papers/arxiv_2102_04982/ExamplesAndErrata.lean):
  - `Papers.arxiv_2102_04982.trip_oplus_assoc_ne_paper`
  - `Papers.arxiv_2102_04982.trip_B_oplus_C_ne_paper`
  - `Papers.arxiv_2102_04982.trip_coalition_ne_paper`
- **Amended formalization**: The exact values are proved in [ExamplesAndErrata.lean](Papers/arxiv_2102_04982/ExamplesAndErrata.lean)
  as `Papers.arxiv_2102_04982.trip_oplus_assoc_corrected`,
  `Papers.arxiv_2102_04982.trip_B_oplus_C_corrected`, and
  `Papers.arxiv_2102_04982.trip_coalition_corrected`.

## Source & Attribution

- **Title**: *Negotiation sets: a general framework*
- **Author(s)**: Tomasz Witczak
- **Copyright**: Copyright © 2021 Tomasz Witczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04982 (`arXiv:2102.04982v1`, submitted `2021-02-09`); arXiv `math.LO` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, worked examples, and conflict-resolution
constructions in Sections 2 and 3 of `main.tex` are formalized without
`sorry` or additional axioms:

- **Section 1 (Introduction)**: Informal motivation comparing orthopairs (intuitionistic sets) and
  double sets (negotiation sets); contains no formal theorem statements.
- **Section 2.1 (Basic definitions, order bounds, De Morgan laws & examples)**:
  - Negotiation sets $[A^1, A^2]$ with $A^1 \subseteq A^2 \subseteq X$, componentwise inclusion
    $\subseteq$, weaker componentwise inclusions $\subseteq^1$ and $\subseteq^2$, complement $-A$,
    difference $A \setminus B$, binary and indexed unions and intersections, generalized and binary
    minimalization ($\odot$) and relative maximalization ($\oplus$).
  - Order comparison lemma relating $\odot$, $\bigcup$, $\bigcap$, and $\oplus$, and the four-part
    weak De Morgan theorem (``), proved under the sharp nonemptiness condition
    `[Nonempty J]` on the index type (see `## Formalization Notes` regarding $J = \emptyset$).
  - Worked examples: the 7-element strictness counterexample for the weak De Morgan inclusions,
    the 11-element car-trip negotiation example (with corrected necessity ranges for
    $(A \oplus B) \oplus C$, $B \oplus C$, and $(B \oplus C) \odot A$), and the infinite-universe
    example on $\mathbb{C}$ with $\mathbb{N}$, $\mathbb{Z}$, and $\mathbb{R}$.
- **Section 2.2 (Algebraic properties & distinguished elements)**:
  - Positive algebraic properties (``): idempotence, commutativity, $\oplus\odot$-absorption,
    and associativity for $\odot$ and $\oplus$.
  - Negative algebraic properties (``): failure of both distributive laws and
    $\odot\oplus$-absorption, proved universally for every nonempty universe $X$ as well as via the
    paper's explicit multi-element counterexamples.
  - Distinguished negotiation sets and points (``, ``, ``):
    $\emptyset_N$, $X_N$, the half-empty set $X_P = [\emptyset, X]$, and negotiation points
    $x_{0.5}$ and $x_1$.
- **Section 3 (Contradictions and relationships)**:
  - Strong ($\lightning$) and weak ($\wr$) contradiction relations and the class $\mathbf{Disc}$ of
    consistent negotiation sets admitted to discussion.
  - Closure of $\mathbf{Disc}$ under binary (and nonempty indexed) relative maximalization $\oplus$,
    absence of weak conflicts involving necessities under minimalization $\odot$, and the strong
    conflict counterexample (``) showing $\mathbf{Disc}$ is not closed under $\odot$.
  - Formalization of the Section 3 conflict-resolution operators via an inherent strict preference
    order on objects and via agent priority, plus strict partial order and non-totality of
    necessity-cardinality comparison on finite universes.
- **Section 4 (Further studies)**: Informal discussion of open directions with no formal statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2102_04982.lean](Papers/arxiv_2102_04982/) | Umbrella module re-exporting all formalization modules |
| [Papers/arxiv_2102_04982/Basic.lean](Papers/arxiv_2102_04982/Basic.lean) | `NegotiationSet`, `⊆`, `⊆¹`, `⊆²`, `-`, `\`, lattice operations, `⊙`, `⊕`, order bounds, and weak De Morgan theorems |
| [Papers/arxiv_2102_04982/Algebra.lean](Papers/arxiv_2102_04982/Algebra.lean) | Positive algebraic laws, universal non-distributivity/non-absorption refutations, `emptyN`, `univN`, `halfEmpty`, and negotiation points |
| [Papers/arxiv_2102_04982/Contradictions.lean](Papers/arxiv_2102_04982/Contradictions.lean) | `IsDisc` / `disc`, closure under `⊕`, weak consistency under `⊙`, strong-conflict counterexample, conflict-resolution operators, and cardinality order |
| [Papers/arxiv_2102_04982/ExamplesAndErrata.lean](Papers/arxiv_2102_04982/ExamplesAndErrata.lean) | 7-element De Morgan example, 11-element car-trip example, $\mathbb{C}$ example, finite counterexamples, and `Empty`-index counterexamples |
| `## Formalization Notes` | Statement discrepancies and formalization notes with Lean counterexamples |
| [Papers/arxiv_2102_04982/formalization.yaml](formalization.yaml) | Package provenance, license, and verification metadata (`v0.4`) |
