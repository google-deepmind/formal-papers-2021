# Nearly Associative and Nearly Hom-Associative Algebras and Bialgebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Mafoya Landry Dassoundo and Sergei Silvestrov,
*Nearly associative and nearly Hom-associative algebras and bialgebras* (`arXiv:2101.12377v1` /
`arXiv:2101.12377`).

## Formalization Notes

The notes below record statement discrepancies and typographical notes encountered while formalizing
Mafoya Landry Dassoundo and Sergei Silvestrov, *Nearly associative and nearly Hom-associative
algebras and bialgebras*, `arXiv:2101.12377v1` (`main.tex`, submitted
2021-01-28). Throughout the paper (`main.tex`, lines 608–610), algebras and modules are vector
spaces over a field $\mathbb{K}$ of characteristic $0$; every counterexample below is constructed on
finite-dimensional vector spaces over an arbitrary field of characteristic $0$ (and over arbitrary
fields when characteristic $0$ is not needed).

---

### 1. Three-Dimensional Diagonal Multiplication Tables in Section 2

- **Source location**: `arXiv:2101.12377v1`, `main.tex`, Section 2, Example 2.3 (lines 629–654).
- **Note**: Example 2.3 presents three multiplication tables on a 3-dimensional vector space
  $A$ with basis $\{e_1, e_2, e_3\}$ satisfying $e_i \cdot e_j = 0$ for all $i \neq j$:
  1. $e_1 \cdot e_1 = e_2 + e_3$, $e_2 \cdot e_2 = e_1 + e_2 - e_3$, $e_3 \cdot e_3 = -e_1 + e_2$;
  2. $e_1 \cdot e_1 = e_2 - e_3$, $e_2 \cdot e_2 = e_2 + e_3$, $e_3 \cdot e_3 = e_1 - e_2 + e_3$;
  3. $e_2 \cdot e_2 = e_1 + e_3$, $e_1 \cdot e_1 = e_1 + e_2 + e_3$, $e_3 \cdot e_3 = e_1 + e_2$.

  Whenever $e_i \cdot e_j = 0$ for $i \neq j$, evaluating $x \cdot (y \cdot z) = (z \cdot x) \cdot y$
  at $(x, y, z) = (e_1, e_2, e_1)$ gives $e_1 \cdot (e_2 \cdot e_1) = 0$ on the left-hand side,
  whereas $(e_1 \cdot e_1) \cdot e_2$ equals $e_2 \cdot e_2 = e_1 + e_2 - e_3 \neq 0$ in the first
  table, $e_2 \cdot e_2 = e_2 + e_3 \neq 0$ in the second table, and
  $e_2 \cdot e_2 = e_1 + e_3 \neq 0$ in the third table.
- **Lean counterexamples**: `not_isNearlyAssociative_threeDimTable1`,
  `not_isNearlyAssociative_threeDimTable2`, and `not_isNearlyAssociative_threeDimTable3` in
  `Papers/arxiv_2101_12377/Basic.lean`.
- **Amended characterization and valid witness**: `isNearlyAssociative_iff_of_basis_mul_eq_zero`
  and `DiagonalThreeDimAlg.isNearlyAssociative_iff` prove that a basis-diagonal algebra with
  $e_i \cdot e_j = 0$ ($i \neq j$) is nearly associative if and only if
  $(e_i \cdot e_i) \cdot e_j = 0$ and $e_j \cdot (e_i \cdot e_i) = 0$ for all $i \neq j$;
  `validThreeDimExample` (`instIsNearlyAssociativeValidThreeDimExample`) provides a 3-dimensional
  diagonal nearly associative algebra with nonzero multiplication.

---

### 2. Dual Bimodule Equivalences and Coadjoint Action in Section 4

- **Source location**: `arXiv:2101.12377v1`, `main.tex`, Section 4, Proposition 4.8 (lines
  1457–1512) and Remark 4.9 (lines 1513–1518).
- **Note**: For a bimodule $(l, r, V)$ of a nearly associative algebra $(A, \cdot)$, Proposition 4.8
  states the equivalence of:
  - `(i)` $(r^*, l^*, V^*)$ is a bimodule of $(A, \cdot)$,
  - `(ii)` $l(x) r(y) = r(y) l(x)$ for all $x, y \in A$, and
  - `(iii)` $(l^*, r^*, V^*)$ is a bimodule of $(A, \cdot)$,

  and Remark 4.9 concludes that $(L_\cdot^*, R_\cdot^*, A^*)$ and $(R_\cdot^*, L_\cdot^*, A^*)$ are
  both bimodules of $(A, \cdot)$ if and only if $L$ and $R$ commute. Because dualization reverses
  operator composition ($(f \circ g)^* = g^* \circ f^*$), `(ii)` and `(iii)` are indeed equivalent,
  whereas `(i)` holds if and only if $l(y) r(x) = r(y \cdot x)$ and $r(y) l(x) = l(x \cdot y)$ for
  all $x, y \in A$. Specializing to the regular bimodule $(L_\cdot, R_\cdot, A)$,
  $(L_\cdot^*, R_\cdot^*, A^*)$ is a bimodule iff $L_\cdot$ and $R_\cdot$ commute (i.e., $A$ is
  associative), whereas the coadjoint action $(R_\cdot^*, L_\cdot^*, A^*)$ is a bimodule iff
  $(A, \cdot)$ is right-commutative: $(x \cdot y) \cdot z = (x \cdot z) \cdot y$ for all
  $x, y, z \in A$.
- **Lean counterexamples**:
  - `exists_dual_bimodule_counterexample` (`Papers/arxiv_2101_12377/Bimodules.lean`): the
    3-dimensional nilpotent Heisenberg algebra `HeisenbergThreeAlg K` acting on $K^4$ is a bimodule
    satisfying `(ii)` $l(x) r(y) = r(y) l(x)$ and `(iii)` `IsNearlyBimodule (dualAct l) (dualAct r)`,
    while `(i)` `IsNearlyBimodule (dualAct r) (dualAct l)` fails.
  - `exists_coadjoint_commuting_mulOp_counterexample` (`Papers/arxiv_2101_12377/Bimodules.lean`): on
    the 7-dimensional augmentation ideal `ExteriorAugThreeAlg K` of $\Lambda(K^3)$ over any
    characteristic-zero field $K$, $L_\cdot$ and $R_\cdot$ commute (the algebra is associative), yet
    $(R_\cdot^*, L_\cdot^*, A^*)$ is not a bimodule because
    $(e_1 \wedge e_2) \wedge e_3 \neq (e_1 \wedge e_3) \wedge e_2$.
- **Amended statements**: `isNearlyBimodule_dual_left_right_iff` (`(ii) ↔ (iii)`),
  `isNearlyBimodule_dual_right_left_iff` (sharp criterion for `(i)`),
  `isNearlyBimodule_dual_regular_iff`, `isNearlyBimodule_coadjoint_iff`, and
  `isNearlyBimodule_coadjoint_of_mul_comm` (`Papers/arxiv_2101_12377/Bimodules.lean`).

---

### 3. Sign and Dual-Equation Conditions in the Primal-Dual Matched-Pair Criterion (Section 4)

- **Source location**: `arXiv:2101.12377v1`, `main.tex`, Section 4, Proposition 4.13 (equations
  (14a)–(14c), lines 1619–1791).
- **Note**: For nearly associative algebras $(A, \cdot)$ and $(A^*, \circ)$ with commuting
  $L_\cdot$ and $R_\cdot$, Proposition 4.13 characterizes when
  $(A, A^*, R_\cdot^*, L_\cdot^*, R_\circ^*, L_\circ^*)$ is a matched pair by equations (14a)–(14c):
  1. In equation (14a) (line 1629), substituting $l_A = R_\cdot^*$, $r_A = L_\cdot^*$,
     $l_B = R_\circ^*$, and $r_B = L_\circ^*$ into $+ y \cdot (r_B(a) x)$ from equation (11a)
     (line 1529) yields $+ y \cdot (L_\circ^*(a) x)$ rather than $- y \cdot (L_\circ^*(a) x)$
     (consistent with line 1666 of the proof).
  2. Dualizing equations (11e) and (11f) yields equations (14c) and (14b), respectively, whereas
     dualizing equation (11d) yields the fourth primal compatibility identity
     $(R_\circ^*(a) x) \cdot y + R_\circ^*(L_\cdot^*(x) a) y - (R_\circ^*(a) y) \cdot x -
     R_\circ^*(L_\cdot^*(y) a) x = 0$, and both $(R_\cdot^*, L_\cdot^*, A^*)$ and
     $(R_\circ^*, L_\circ^*, A)$ must satisfy the bimodule axioms. When both $(A, \cdot)$ and
     $(A^*, \circ)$ are commutative, the bimodule conditions and fourth primal equation hold
     automatically.
- **Lean counterexample**: `exists_dual_matchedPair_sign_counterexample`
  (`Papers/arxiv_2101_12377/MatchedPairs.lean`) constructs a 2-dimensional commutative associative
  algebra `DualSignTwoAlg K` (`(x₀, x₁) · (y₀, y₁) = (0, x₁ y₁)`) and a commutative associative
  dual-numbers product $\mu$ on its dual space over any characteristic-zero field $K$ such that
  $(A, A^*, R_\cdot^*, L_\cdot^*, R_\circ^*, L_\circ^*)$ is a matched pair, while the unamended
  expression in equation (14a) with $- y \cdot (L_\circ^*(a) x)$ evaluates to $(0, -2) \neq 0$.
- **Amended statements**: `isNearlyMatchedPair_dual_iff` (general reflexive case) and
  `isNearlyMatchedPair_dual_comm_iff` (commutative case) in
  `Papers/arxiv_2101_12377/MatchedPairs.lean`.

---

### 4. Coalgebra, Dual-Coalgebra, and Bialgebra Characterizations in Section 5

- **Source location**: `arXiv:2101.12377v1`, `main.tex`, Section 5, Theorem 5.7 (equations
  (17a)–(17b), lines 1894–2033), Remark 5.8 (lines 2034–2051), Definition 5.9 (lines 2052–2062),
  and Theorem 5.10 (lines 2063–2082).
- **Note**: Pairing equations (17a) and (17b) against tensor functionals shows that (17a) is
  unconditionally equivalent to the first primal equation (with $+ y \cdot (L_\circ^*(a) x)$,
  matching line 1951 of the proof) and (17b) is unconditionally equivalent to equations (14b) and
  (14c). However, in the non-commutative case:
  1. Commuting $L_\cdot, R_\cdot$ and nearly associativity of $(A^*, \circ)$ do not imply that
     $(R_\cdot^*, L_\cdot^*, A^*)$ and $(R_\circ^*, L_\circ^*, A)$ are bimodules.
  2. Even when both coadjoint actions are bimodules, equations (17a) and (17b) for
     $\Delta : A \to A \otimes A$ do not imply (17a) for the dual coalgebra map
     $\gamma : A^* \to A^* \otimes A^*$ in Remark 5.8 (lines 2042–2043, which corresponds to
     equation (11d), whereas (17b) for $\Delta$ and $\gamma$ are unconditionally equivalent), nor do
     they imply that a nearly associative bialgebra forms a matched pair or standard Manin triple in
     Theorem 5.10. When both $(A, \cdot)$ and $(A^*, \circ)$ are commutative, all equivalences hold
     unconditionally.
- **Lean counterexamples**:
  - `exists_coalgebra_matchedPair_counterexample` (`Papers/arxiv_2101_12377/Bialgebras.lean`):
    equips the 5-dimensional zero-product algebra `ZeroFiveAlg K` (where $L_\cdot = R_\cdot = 0$
    commute) with $\Delta : A \to A \otimes A$ dual to `FiveDimNonAssocAlg K` over any field $K$;
    $(A^*, \circ)$ is nearly associative and $\Delta$ satisfies equations (17a) and (17b), yet
    $(R_\circ^*, L_\circ^*, A)$ is not a bimodule and
    $(A, A^*, R_\cdot^*, L_\cdot^*, R_\circ^*, L_\circ^*)$ is not a matched pair.
  - `exists_dualComul_bialgebra_counterexample` (`Papers/arxiv_2101_12377/Bialgebras.lean`):
    constructs the 4-dimensional 2-step nilpotent non-commutative associative algebra
    `FourDimDualCoalgAlg K` ($e_2 \cdot e_1 = e_0$, so $L_\cdot$ and $R_\cdot$ commute) and
    coalgebra map $\Delta$ inducing the 2-step nilpotent associative dual algebra
    ($a_0 \circ a_0 = a_2$, $a_0 \circ a_1 = a_3$) over any field $K$, where both
    $(R_\cdot^*, L_\cdot^*, A^*)$ and $(R_\circ^*, L_\circ^*, A)$ are bimodules and $\Delta$
    satisfies equations (17a) and (17b) (`IsNearlyAssocBialgebra Δ`), yet the dual map $\gamma$
    (`dualComulOfPrimalMul (dualMulOfComul Δ)`) fails (17a), refuting Remark 5.8's unamended
    equivalence as well as `(iii) → (ii)` and `(iii) → (i)` in Theorem 5.10.
- **Amended statements**: `satisfiesCoalgebraEq1_iff_primal`, `satisfiesCoalgebraEq2_iff_primal`,
  `isNearlyMatchedPair_of_comul_iff`, `isNearlyMatchedPair_of_comul_comm_iff`,
  `satisfiesCoalgebraEq1_dualComul_iff`, `satisfiesCoalgebraEq2_dualComul_iff`,
  `satisfiesCoalgebraEqs_and_dualEq1_iff_primal`, `satisfiesCoalgebraEqs_iff_dualComul_of_comm`,
  `standardManinTriple_tfae`, and `standardManinTriple_tfae_of_comm` in
  `Papers/arxiv_2101_12377/Bialgebras.lean`.

---

### 5. Split-Extension Characterization of Nearly Hom-Associative Bimodules in Section 7

- **Source location**: `arXiv:2101.12377v1`, `main.tex`, Section 7, Proposition 7.5 (lines
  2477–2489).
- **Note**: A bimodule $(l, r, V, \varphi)$ of a nearly Hom-associative algebra
  $(A, \ast, \alpha)$ is defined in lines 2457–2476 by twist-intertwining (33a)
  ($\varphi \circ l(x) = l(\alpha(x)) \circ \varphi$ and
  $\varphi \circ r(x) = r(\alpha(x)) \circ \varphi$) together with the three action identities
  (33b)–(33d). Proposition 7.5 states that $(l, r, V, \varphi)$ is a bimodule of
  $(A, \ast, \alpha)$ if and only if the split extension $(A \oplus V, \star, \alpha \oplus \varphi)$
  is nearly Hom-associative. Expanding
  $(\alpha \oplus \varphi)(x + u) \star ((y + v) \star (z + w)) = ((z + w) \star (x + u)) \star
  (\alpha \oplus \varphi)(y + v)$ shows that nearly Hom-associativity of $A \oplus V$ is equivalent
  to equations (33b)–(33d) alone, because $\varphi$ is never applied to $l(x) v$ or $r(y) u$ in that
  identity; twist-intertwining (33a) is an independent condition.
- **Lean counterexample**: `semidirect_counterexample_not_bimodule`
  (`Papers/arxiv_2101_12377/HomAlgebras.lean`) takes $A = \mathbb{K}$ with $\mu = 0$ and
  $\alpha = 0$ acting on $V = \mathbb{K}$ via $l(c) v = c v$, $r = 0$, and $\varphi = \mathrm{id}$
  over any characteristic-zero field $\mathbb{K}$: `semidirectHomAlg` is nearly Hom-associative,
  whereas $\varphi(l(1) 1) = 1 \neq 0 = l(\alpha(1))(\varphi(1))$, so `IsNearlyHomBimodule` fails.
- **Amended statements**: `HomAlg.isNearlyHomAssociative_semidirect_iff` and
  `HomAlg.isNearlyHomBimodule_iff_semidirect` in `Papers/arxiv_2101_12377/HomAlgebras.lean`.

---

### Minor Typographical Notes in Displayed Formulas

The following clerical slips in `arXiv:2101.12377v1` are unambiguous from surrounding equations and
are formalized according to their standard mathematical meaning:

- **Section 4, Definition 4.11** (equation (13a), line 1593): $\rho(x)[a, b]_{\mathcal{G}}$
  for $a, b \in \mathcal{H}$ denotes $\rho(x)[a, b]_{\mathcal{H}}$ (`IsLieMatchedPair` in
  `MatchedPairs.lean`).
- **Section 5, Remark 5.8** (line 2045) and **Definition 5.9** (lines 2055–2060): in line 2045,
  $L_\circ(x) \otimes \mathrm{id}$ for $a, b \in A^*$ denotes $L_\circ(a) \otimes \mathrm{id}$; in
  lines 2055–2060, "nearly anti-flexible bialgebra", "structure on $A$", and "(17b) and (17b)"
  correspond to "nearly associative bialgebra" (as used in the immediately following Theorem 5.10 at
  line 2080), "structure on $A^*$", and "(17a) and (17b)" (`IsNearlyAssocBialgebra` in
  `Bialgebras.lean`).
- **Section 6, Definition 6.3** (equation (30), line 2384): each term on the right-hand side carries
  an extra `\mu(`, clarified immediately by Table 1 (line 2297) and equation (31) (line 2391) as
  $\mu(\mu(x, y), \alpha(z)) - \mu(\mu(z, y), \alpha(x))
  = \mu(\alpha(x), \mu(y, z)) - \mu(\alpha(z), \mu(y, x))$ (`HomAlg.IsHomAntiFlexible` in
  `HomAlgebras.lean`).

## Source & Attribution

- **Title**: *Nearly associative and nearly Hom-associative algebras and bialgebras*
- **Author(s)**: Mafoya Landry Dassoundo, Sergei Silvestrov
- **Copyright**: Copyright © 2021 Mafoya Landry Dassoundo, Sergei Silvestrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.12377 (`arXiv:2101.12377`, version `arXiv:2101.12377v1`, submitted 2021-01-28); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical sections of `arXiv:2101.12377v1` (Sections 2–7; Section 1
is the narrative introduction). Every theorem, proposition, corollary, example, and counterexample
is proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero
additional axioms or external unproven hypotheses.

All paper-specific definitions, structures, theorems, and instances reside in
`namespace Papers.arxiv_2101_12377` and are exported via `Papers/arxiv_2101_12377.lean`. Where
a compiled statement in `arXiv:2101.12377v1` requires an explicit sign correction or structural
compatibility condition in the non-commutative or Hom-twisted setting, both a finite-dimensional
counterexample over characteristic-zero fields and the sharp amended theorem (together with the
unconditional commutative specialization) are proved; see `## Formalization Notes` for details.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Mathematical content |
|:--- |:--- |:--- |
| Section 2 (lines 605–726) | `Papers/arxiv_2101_12377/Basic.lean` | Nearly associative algebras $x \cdot (y \cdot z) = (z \cdot x) \cdot y$, 2D and 5D non-associative/non-commutative examples, 3D diagonal algebras, Lie-admissibility and commutator Lie algebra $\mathcal{G}(A)$, multiplication operators $L, R$, and anti-flexible algebras. |
| Section 3 (lines 729–1005) | `Papers/arxiv_2101_12377/Classification.lean` | Basis and 16-equation coordinate criteria for 2D nearly associative algebras, proof of commutativity and associativity over fields with $2 \neq 0$, canonical structure-constants families (`classFamily1`, `classFamily2`, `classFamily3OfRoot`, `classFamily3Real`), and isomorphism classification over fields with $2 \neq 0$ and over $\mathbb{R}$. |
| Section 4, Part 1 (lines 1331–1518) | `Papers/arxiv_2101_12377/Bimodules.lean` | Bimodules and equivalences, regular bimodule, split null extension $A \oplus V$, commutator Lie representation $l - r$, and dual/coadjoint bimodule characterizations and counterexamples. |
| Section 4, Part 2 (lines 1519–1791) | `Papers/arxiv_2101_12377/MatchedPairs.lean` | Matched pairs of nearly associative algebras and commutator Lie algebras, direct-sum characterization, and primal-dual matched-pair criteria and sign counterexample. |
| Section 5, Part 1 (lines 1795–1874) | `Papers/arxiv_2101_12377/ManinTriple.lean` | Left-invariant bilinear forms, regular–coadjoint bimodule equivalence, Manin triples and standard Manin triples associated with $\mathfrak{B}_d$, isomorphism of every finite-dimensional Manin triple to a standard one, and equivalence with matched pairs. |
| Section 5, Part 2 (lines 1894–2082) | `Papers/arxiv_2101_12377/Bialgebras.lean` | Coalgebra identities for $\Delta : A \to A \otimes A$ and dual $\gamma : A^* \to A^* \otimes A^*$, nearly associative bialgebras, three-way equivalence, 4D and 5D non-commutative counterexamples, and a non-degenerate 2D bialgebra / 4D Manin triple witness. |
| Sections 6 & 7 (lines 2123–2715) | `Papers/arxiv_2101_12377/HomAlgebras.lean` | General Hom-algebras $(A, \mu, \alpha)$, Hom-Lie, Hom-Lie admissible, Hom-associative, and $G$-Hom-associative algebras ($G \le \mathcal{S}_3$), the six subgroups $G_1$–$G_6$ of $\mathcal{S}_3$, Hom-flexible and Hom-anti-flexible algebras, nearly Hom-associative algebras, Hom-Lie admissibility, bimodules, split extensions, commutator Hom-Lie representations $l - r$, and matched pairs of Hom-Lie and nearly Hom-associative algebras. |
