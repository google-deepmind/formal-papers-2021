# Numerical Semigroups with Concentration Two (`arXiv:2103.16723v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José C. Rosales, Manuel B. Branco, and Márcio A. Traesel, *"Numerical
semigroups with concentration two"* (`arXiv:2103.16723v1`), proved in Lean with standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom or external axioms.

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing José C. Rosales,
Manuel B. Branco, and Márcio A. Traesel, *"Numerical semigroups with concentration two"*,
`arXiv:2103.16723v1` (`arXiv:2103.16723`, 2021-03-30, https://arxiv.org/abs/2103.16723). Each item
cites the exact compiled location in `main.tex`, exhibits a compiling Lean 4 witness or
counterexample on canonical `AddSubmonoid ℕ` numerical semigroups satisfying every standing and
local assumption of the paper, and points to the sharp amended theorem proved in Lean with
standard Lean axioms.

---

### 1. Proposition 24 (`main.tex` lines 440–442) — Typographical Slip `F(T)` for `F(S)`

- **Compiled source statement (`arXiv:2103.16723v1`, `main.tex` lines 440–442)**:
  For $m \in \mathbb{N} \setminus \{0, 1\}$, Proposition 24 states that the set of sons of a vertex
  $S$ in $G(\overline{\mathsf{EC}_2[m]})$ equals
  $$\{S \setminus \{x\} \mid x \in \mathrm{msg}(S),\; \mathrm{F}(T) + 2 \leq x \leq 2m - 1\}.$$
- **Note**:
  The symbol $T$ is unbound in Proposition 24; comparing with Proposition 8 (line 233)
  and the proof of Proposition 8 (lines 236–240), $\mathrm{F}(T)$ is a typographical slip for
  $\mathrm{F}(S)$. If $T$ were read as the candidate son $T = S \setminus \{x\}$, then
  $\mathrm{F}(T) = x$, so $\mathrm{F}(T) + 2 \leq x$ would never hold and every vertex would have
  an empty children set, contradicting Example 25 (lines 444–471).
- **Compiling Lean witness**:
  `Papers.arxiv_2103_16723.prop_twentyfour_typo_witness` in
  `Papers/arxiv_2103_16723/ElementaryTree.lean` verifies on the root
  $S = \langle 4, 5, 6, 7 \rangle \in \overline{\mathsf{EC}_2[4]}$ and its child
  $T = \langle 4, 6, 7, 9 \rangle = S \setminus \{5\} \in \overline{\mathsf{EC}_2[4]}$ from
  Example 25 that $5 \in \mathrm{msg}(S)$ satisfies $\mathrm{F}(S) + 2 \leq 5$ (`3 + 2 ≤ 5`) while
  failing $\mathrm{F}(T) + 2 \leq 5$ (`¬ (5 + 2 ≤ 5)`).
- **Amended Lean characterization**:
  `Papers.arxiv_2103_16723.mem_childrenSet_elemConcLeTwoTreeDigraph_iff` and
  `Papers.arxiv_2103_16723.coe_childrenSet_elemConcLeTwoTreeDigraph` in
  `Papers/arxiv_2103_16723/ElementaryTree.lean` prove the exact characterization with
  `S.1.numericalFrobenius + 2 ≤ (x : ℤ)`.

---

### 2. Lemma 27 (`main.tex` lines 495–497) — Missing Lower Bound $\mathrm{m}(S) \leq x + 2$

- **Compiled source statement (`arXiv:2103.16723v1`, `main.tex` lines 495–497)**:
  *"Let $S$ be a numerical semigroup with concentration $2$, $x \in \mathbb{N} \setminus S$,
  $x \neq \mathrm{F}(S)$ and $S \cup \{x\}$ is a numerical semigroup, then $S \cup \{x\}$ is a
  numerical semigroup with concentration $2$ and Frobenius number $\mathrm{F}(S)$."*
- **Note**:
  While adjoining a special gap $x \neq \mathrm{F}(S)$ always produces a numerical semigroup with
  Frobenius number $\mathrm{F}(S)$, it preserves concentration $2$ if and only if
  $\mathrm{m}(S) \leq x + 2$. Whenever $x + 2 < \mathrm{m}(S)$, $x$ becomes the least positive
  element of $S \cup \{x\}$ and the next element of $S \cup \{x\}$ above $x$ is $\mathrm{m}(S)$, so
  $\mathrm{next}_{S \cup \{x\}}(x) - x = \mathrm{m}(S) - x \geq 3$ and
  $\mathsf{C}(S \cup \{x\}) \geq 3$. (Proposition 28 and Theorem 29 remain unaffected because
  Lemma 27 is only invoked there at $x = \alpha(S)$ for non-irreducible $S \in \mathsf{C}_2(F)$,
  where $\mathrm{m}(S) - 1 \leq \alpha(S)$ holds unconditionally by
  `Papers.arxiv_2103_16723.sub_one_le_alphaGap_of_mem_concTwoFixedFrob`.)
- **Compiling Lean counterexample**:
  `Papers.arxiv_2103_16723.lemma_twentyseven_counterexample` in
  `Papers/arxiv_2103_16723/Frobenius.lean` exhibits
  $S = \langle 6, 8, 9, 10, 11, 13 \rangle = \{0, 6\} \cup \{8, 9, \ldots\}$ and $x = 3$, proving
  that $S$ is a numerical semigroup with $\mathsf{C}(S) = 2$ and $\mathrm{F}(S) = 7$, $3 \notin S$
  is a special gap ($S \cup \{3\}$ is a numerical semigroup) with $3 \neq \mathrm{F}(S)$, yet
  $\mathsf{C}(S \cup \{3\}) = 3 \neq 2$.
- **Sharp repaired Lean characterization**:
  `Papers.arxiv_2103_16723.insertSpecialGap_mem_concTwoFixedFrob_iff` in
  `Papers/arxiv_2103_16723/Frobenius.lean` proves that for $2 \leq F$,
  $S \in \mathsf{C}_2(F)$, $x \in \mathrm{SG}(S)$ (`x ∈ S.specialGaps`, i.e., $x$ is a special gap
  of $S$), and $x \neq \mathrm{F}(S)$, one has
  $S \cup \{x\} \in \mathsf{C}_2(F) \iff \mathrm{m}(S) \leq x + 2$.

---

### 3. Proposition 30 (`main.tex` lines 549–557) — Root Convention for $\alpha(T)$ and Half-Line Collapse at $x = \mathrm{m}(T)$

- **Compiled source statement (`arXiv:2103.16723v1`, `main.tex` lines 549–557)**:
  Line 549 defines $\alpha(S) = +\infty$ when $S$ is irreducible, and Proposition 30 (lines 551–556)
  states that for $F \in \mathbb{N} \setminus \{0, 1\}$ and $\Delta \in \mathcal{I}(\mathsf{C}_2(F))$,
  the set of sons of a vertex $T$ in $G([\Delta])$ equals
  $$\{T \setminus \{x\} \mid x \in \mathrm{msg}(T),\; \tfrac{F}{2} < x < F,\; \alpha(T) < x
    \text{ and } (\{x - 1, x + 1\} \subseteq T \text{ or } x = \mathrm{m}(T))\}.$$
- **Note**:
  Two boundary conditions require adjustment so the formula matches the actual children of $T$ in
  $G([\Delta])$ (and the tree computed in Example 31 on lines 564–607):
  1. For the irreducible root $T = \Delta$, the convention $\alpha(\Delta) = +\infty$ on line 549
     makes $\alpha(\Delta) < x$ false for every $x \in \mathbb{N}$, which would leave the root with
     no sons (whereas $-\infty$, i.e., imposing no $\alpha(T)$ lower bound when $T$ is irreducible,
     is intended and used in Example 31).
  2. In the branch $x = \mathrm{m}(T)$, if $T = \{0, m\} \cup \{F + 1, F + 2, \ldots\}$ with
     $\frac{F}{2} < m < F$ and $\alpha(T) < m$, erasing $x = m = \mathrm{m}(T)$ yields the
     half-line semigroup $T \setminus \{m\} = \{0, F + 1, F + 2, \ldots\} = \triangle(F + 1)$, which
     has concentration $1$ rather than $2$ and therefore does not belong to $\mathsf{C}_2(F)$ or
     $[\Delta]$ (in Example 31, line 592, $T = \langle 8, 10, 11, 12, 13, 14, 15, 17 \rangle$ is
     accordingly drawn as a leaf even though $x = 8$ satisfies all printed conditions).
- **Compiling Lean counterexamples**:
  In `Papers/arxiv_2103_16723/FrobeniusTree.lean`:
  - `Papers.arxiv_2103_16723.prop_thirty_irred_counterexample` shows that for
    $\Delta = \langle 5, 6, 7, 8 \rangle \in \mathcal{I}(\mathsf{C}_2(9))$, $\Delta$ is irreducible
    (`frobCompGaps Δ = ∅`) while $\Delta \setminus \{5\} = \langle 6, 7, 8, 10, 11 \rangle$ is a
    genuine child of $\Delta$ in $G([\Delta])$.
  - `Papers.arxiv_2103_16723.prop_thirty_delta_counterexample_five` ($F = 5$,
    $T = \langle 4, 6, 7, 9 \rangle \in \mathsf{C}_2(5)$, $\alpha(T) = 3 < 4 = \mathrm{m}(T)$) and
    `Papers.arxiv_2103_16723.prop_thirty_delta_counterexample_nine` ($F = 9$,
    $T = \langle 8, 10, 11, 12, 13, 14, 15, 17 \rangle \in \mathsf{C}_2(9)$ from Example 31,
    $\alpha(T) = 7 < 8 = \mathrm{m}(T)$) prove that every printed condition holds at
    $x = \mathrm{m}(T)$ while $T \setminus \{x\} = \triangle(F + 1)$ (`deltaSemigroup F`) has
    concentration $1 \neq 2$.
- **Sharp repaired Lean characterization**:
  `Papers.arxiv_2103_16723.mem_childrenSet_frobClassTreeDigraph_iff` and
  `Papers.arxiv_2103_16723.coe_childrenSet_frobClassTreeDigraph` in
  `Papers/arxiv_2103_16723/FrobeniusTree.lean` establish the exact children characterization by
  replacing $\alpha(T) < x$ with `IsIrreducibleNumerical T.1 ∨ alphaGap T.1 < x` and requiring
  `T.1.eraseMinGen x ≠ deltaSemigroup F`.

## Source & Attribution

- **Title**: *Numerical semigroups with concentration two*
- **Author(s)**: José C. Rosales, Manuel B. Branco (M. B. Branco), Márcio A. Traesel
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.16723 (`arXiv:2103.16723v1` / `arXiv:2103.16723`, submitted 2021-03-30); arXiv math.AC (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, proposition, theorem, corollary, algorithmic procedure, and
concrete example across Sections 1–5 of `arXiv:2103.16723v1` is formalized on canonical additive
submonoids `S : AddSubmonoid ℕ` (`S.IsNumericalSemigroup`) inside
`namespace Papers.arxiv_2103_16723`:

- **Concentration and fixed-multiplicity trees (Sections 1–2)**: `nextIn`,
  `numericalConcentration`, half-line semigroups `halfLineSemigroup` and `IsHalfLineNumerical`, the
  four-way equivalence characterizing concentration $2$ via gaps above $\mathrm{m}(S)$, nonzero
  elements, and minimal generators (`numericalConcentration_eq_two_tfae`), fixed-multiplicity
  families $\mathsf{C}_2[m]$ and $\overline{\mathsf{C}_2[m]}$, iterated Frobenius insertion, the
  rooted tree $G(\overline{\mathsf{C}_2[m]})$ (`concLeTwoTreeDigraph`), its minimal-generator
  erasure children, and Examples 2 and 9.
- **Genus distribution and fixed-genus algorithm (Section 3)**: minimum genus $\mathrm{g}(S) \geq m$
  and the genus-$m$ layer of $\mathsf{C}_2[m]$, over-semigroup finiteness, the parity dichotomy
  ($\mathsf{C}_2[m]$ is finite iff $m$ is odd), realized genera $\{m, m + 1, \ldots\}$ for even $m$
  and $\{m, \ldots, m + h(G(\overline{\mathsf{C}_2[m]})) - 1\}$ for odd $m$, the breadth-first
  fixed-genus algorithm (`algConcLeTwoByGenus`), and Example 16 (`m = 4`, `g = 5`).
- **Wilf's conjecture and elementary concentration-two trees (Section 4)**: proofs in Lean with
  standard Lean axioms that Wilf's conjecture holds for all elementary numerical semigroups
  ($\mathrm{F}(S) < 2\mathrm{m}(S)$), all numerical semigroups of embedding dimension
  $\mathrm{e}(S) \in \{2, 3\}$, and all numerical semigroups of concentration $2$
  (`wilfConjectureFor_of_numericalConcentration_eq_two`) via the left-element bound
  $\mathrm{n}(S) \geq \frac{m}{2} + 2$ when $\mathrm{F}(S) > 2m$; subset parametrization of
  elementary numerical semigroups, the rooted tree $G(\overline{\mathsf{EC}_2[m]})$
  (`elemConcLeTwoTreeDigraph`), and Example 25 (`m = 4`).
- **Fixed Frobenius number, irreducibility partition, and class trees (Sections 1 and 5)**:
  irreducible, symmetric, and pseudo-symmetric numerical semigroups, Proposition 26
  characterizations via $\alpha(S)$, fixed-Frobenius families $\mathsf{C}_2(F)$ and
  $\mathcal{I}(\mathsf{C}_2(F))$, sharp preservation of concentration $2$ under special-gap
  insertion, iterated $\alpha$-insertion to the associated irreducible semigroup $\mathcal{V}(S)$,
  the quotient partition $\mathsf{C}_2(F) / {\sim}$, the rooted class tree $G([\Delta])$
  (`frobClassTreeDigraph`) and breadth-first enumeration (`algFrobClassStep`), and Example 31
  ($F = 9$, $\Delta = \langle 5, 6, 7, 8 \rangle$).

The two open enumeration/height questions posed without conjectured formulas at the ends of
Sections 3 and 4 (`main.tex` lines 352–356 and 473–477, asking for closed expressions for
$|\mathsf{C}_2[m]|$, $h(G(\overline{\mathsf{C}_2[m]}))$ for odd $m$, $|\mathsf{EC}_2[m]|$, and
$h(G(\overline{\mathsf{EC}_2[m]}))$) are open problems rather than theorem statements. Three
statement discrepancies in Proposition 24, Lemma 27, and Proposition 30 are documented with
compiling Lean witnesses and sharp repaired characterizations in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Source items | Lean module |
|:--- |:--- |:--- |
| Umbrella | Re-exports all paper modules | `Papers/arxiv_2103_16723.lean` |
| Sections 1–2 | Definitions, Prop. 1, Ex. 2, Prop. 3, Lemma 4, Prop. 5, Thm. 6, Lemma 7, Prop. 8, Ex. 9 | `Papers/arxiv_2103_16723/Concentration.lean` |
| Section 3 | Prop. 10, Lemma 11, Prop. 12, Cor. 13, Prop. 14, Alg. 15, Ex. 16 | `Papers/arxiv_2103_16723/GenusAlgorithm.lean` |
| Section 4, part 1 | Elementary semigroups, Lemmas 17–19, Thm. 20 (Wilf's conjecture) | `Papers/arxiv_2103_16723/Wilf.lean` |
| Section 4, part 2 | Lemmas 21–23, Prop. 24, Ex. 25 | `Papers/arxiv_2103_16723/ElementaryTree.lean` |
| Sections 1 & 5 | Irreducibility, symmetry, pseudo-symmetry, $\alpha(S)$, Prop. 26 | `Papers/arxiv_2103_16723/Irreducible.lean` |
| Sections 1 & 5 | $\mathsf{C}_2(F)$, $\mathcal{I}(\mathsf{C}_2(F))$, Lemma 27, Prop. 28, Thm. 29 | `Papers/arxiv_2103_16723/Frobenius.lean` |
| Section 5 | Prop. 30, class/whole-set enumeration, Ex. 31 | `Papers/arxiv_2103_16723/FrobeniusTree.lean` |
