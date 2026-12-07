# On Measure Quantifiers in First-Order Arithmetic (`arXiv:2104.12124v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Melissa Antonelli, Ugo Dal Lago, and Paolo Pistone, *"On Measure Quantifiers in First-Order Arithmetic (Long Version)"* (`arXiv:2104.12124v1`).

## Source & Attribution

- **Title**: *On Measure Quantifiers in First-Order Arithmetic (Long Version)*
- **Author(s)**: Melissa Antonelli, Ugo Dal Lago, Paolo Pistone
- **Copyright**: Copyright © 2021 Melissa Antonelli, Ugo Dal Lago, Paolo Pistone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12124 (`arXiv:2104.12124v1`); arXiv cs.LO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Covers all 10 compiled TeX files of `arXiv:2104.12124v1` (`main.tex` through `\end{document}`, `macros.tex`, `Introduction.tex`, `Semantics.tex`, `monkey.tex`, `Arit.tex`, `lemma.tex`, `Realizability.tex`, `RelatedWorks.tex`, `Conclusion.tex`), ignoring the uncompiled orphan `longversion.tex`. The historical measure-structure definitions in `RelatedWorks.tex` footnote are background citations from prior literature rather than target theorems of the paper.
- **Discrepancies documented under `## Formalization Notes`**: Where literal formulas in the preprint (`Semantics.tex` Example 2 and Footnote 2, `Arit.tex` quantifier-free $\Sigma_1^0$ characterization and query formula $F_q$, and `Realizability.tex` defined disjunction `orLiteral` and Example 2) fail under the paper's standing semantics, the formalization provides compiling counterexamples for the literal claims together with proofs of the sharp repaired theorems (`example2Formula`, $\Delta_0$-matrix `IsSigma10Formula`, `queryFormula`, `RFormula.or`, and `example2RFormula`).

## Module Map

All modules reside in `namespace Papers.arxiv_2104_12124` and are exported via `Papers/arxiv_2104_12124.lean`:

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| `Semantics.lean` | Section 2 (`Semantics.tex`) | `MQPA` syntax, Cantor fair-coin semantics `evalFormula`, `measurableSet_evalFormula`, cylinder definability, `box_logEquiv_neg_dia`, `valid_example1` |
| `ArithmeticCoding.lean` | Section 2 (`Semantics.tex`) | `delta0ExistsLe`, `delta0ForallLt`, `betaFormula`, `pow2Formula`, `not_valid_example2_footnote`, `not_valid_example2_literal`, `valid_example2` |
| `ProbabilityExamples.lean` | Section 3 (`monkey.tex`) | `second_borel_cantelli_cantor` (Theorem 1), `valid_imtFormula` (Infinite Monkey Theorem), `fairCoinMeasure_limsup_walkHitEvent_one_one` (Theorem 2), `valid_rwFormula` (Random Walk Theorem) |
| `RandomFunctions.lean` | Section 4 (`Arit.tex`) | `PseudoDist`, `RepresentsRandomFunction`, `IsArithmeticalRandomFunction`, Kleisli extensions (`kleisliSimple`, `kleisliTotal`), $\mathcal{PR}$ (`InPR`), `inPR_of_primrec_dyadic_tree` |
| `OracleRecursion.lean` | Section 4 (`Arit.tex`, `lemma.tex`) | $\mathcal{OR}$ (`InOR`), `measurableSet_auxSet` (Lemma 2), `exists_inOR_tree_of_inPR` (Lemma 3), `exists_singleOracleCode_of_inOR`, `inPR_iff_exists_inOR_eq_toRandomFunction` (Proposition 2) |
| `ProbabilisticTM.lean` | Section 4 (`Arit.tex`) | Gill one-tape PTMs (`ProbabilisticTM`, `ptmStep`, `ptmRandomFunction`, `IsComputableRandomFunction`), `inPR_of_isComputableRandomFunction` |
| `PTMCompiler.lean` | Section 4 (`Arit.tex`) | `isComputableRandomFunction_of_singleOracleCode` (single-oracle code to Gill PTM compiler) |
| `Delta0Renaming.lean` | Section 4 (`Arit.tex`) | $\Delta_0$ bounded-quantifier semantics, `renameFormula`, `extendInj`, `oracleEnv`, `conjList`, `wrapExistsLeFrom` |
| `Arithmetization.lean` | Section 4 (`Arit.tex`) | `isComputableRandomFunction_iff_inPR` (Proposition 1), `exists_sigma10_represents_toRandomFunction_of_inOR` & `isArithmetical_toRandomFunction_of_inOR` (Lemma 4), `exists_sigma10_represents_of_isComputableRandomFunction` & `isArithmetical_of_isComputableRandomFunction` (Theorem 3), $\Sigma_1^0$-QF & query counterexamples |
| `Realizability.lean` | Section 5 (`Realizability.tex`) | `PCFTerm`, `pcfStep`, `RFormula`, `Realizes`, `measurableSet_pcfConvSet` (Lemma 5), `measurableSet_realizeSet` (Lemma 6), `soundness_realizability` (Theorem 4), `realizes_example1`, `realizes_example2`, `not_logEquiv_toFormula_orLiteral`, `not_realizes_example2Literal` |

## Formalization Notes

The following minor literal statement discrepancies in `arXiv:2104.12124v1` were identified during formalization; each is verified by compiling counterexample theorems alongside the sharp repaired results under standard Lean axioms.

### 1. Section 2 (`Semantics.tex:216-222`): Example 2 and Footnote 2

- **Source text (`arXiv:2104.12124v1`)**:
  - `Semantics.tex:220` writes Example 2 as $\forall x.\, \mathbf{C}^{1/2^x} \forall_{y \le x}.\, \mathsf{FLIP}(y)$, stating that the probability for the first $x$ random bits to be true is at least $\frac{1}{2^x}$ and that the formula is valid.
  - `Semantics.tex:217-218` (Footnote 2) writes $\forall x.\, \mathbf{C}^{1/z} (\mathrm{EXP}(z, x) \land \forall y.\, (\exists w.\, (y + w = x) \to \mathsf{FLIP}(y)))$ without binding $z$.
- **Discrepancy**:
  1. With inclusive indexing $y \le x$ ($y \in \{0, \dots, x\}$), the inner universal formula constrains $x + 1$ bits rather than $x$ bits, giving measure $\frac{1}{2^{x+1}} < \frac{1}{2^x}$ (for instance at $x = 0$, $y \le 0$ selects $\{\omega \mid \omega(0) = \mathrm{true}\}$, which has measure $\frac{1}{2} < 1 = \frac{1}{2^0}$).
  2. In Footnote 2, $z$ is free inside $\mathbf{C}^{1/z}(\mathrm{EXP}(z, x) \land \dots)$; in any environment assigning $0$ to $z$, the denominator condition $z > 0$ fails so the $\mathbf{C}^{1/z}$ clause evaluates to $\emptyset$. (Also $w$ must bind only the equality $y + w = x$ before $\to \mathsf{FLIP}(y)$.)
- **Counterexamples & sharp repair (`ArithmeticCoding.lean`)**:
  - Counterexample to inclusive $y \le x$: `Papers.arxiv_2104_12124.not_valid_example2_literal : ¬ Valid example2LiteralFormula`.
  - Counterexample to unbound $z$: `Papers.arxiv_2104_12124.not_valid_example2_footnote : ¬ Valid example2FootnoteFormula`.
  - Sharp repair: replacing $y \le x$ with $y < x$ (`Formula.ltTerm`) and binding $z$ via $\forall x.\, \forall z.\, \mathrm{EXP}(z, x) \to \mathbf{C}^{1/z} \forall y.\, (y < x \to \mathsf{FLIP}(y))$ yields `example2Formula`, proved valid in `Papers.arxiv_2104_12124.valid_example2`.

### 2. Section 4 (`Arit.tex:149-150`): Quantifier-Free $\Sigma_1^0$ Strengthening of Theorem 3

- **Source text (`arXiv:2104.12124v1`)**:
  - `Arit.tex:149-150` defines a formula $A$ of $\mathsf{MQPA}$ to be $\Sigma_1^0$ if "$A$ is equivalent to a formula of the form $\exists x_1. \dots \exists x_n.\, A'$, where $A'$ contains neither first-order nor measure quantifiers", and states that any computable random function is represented by such a $\Sigma_1^0$ formula.
- **Discrepancy**:
  - If $A'(x_1, \dots, x_m, y)$ is strictly quantifier-free (`IsQuantifierFree`) with finitely many occurrences of $\mathsf{FLIP}(t_1), \dots, \mathsf{FLIP}(t_k)$, then whenever $\llbracket \exists x_1 \dots \exists x_n.\, A'(n_1, \dots, n_m, l) \rrbracket_\xi$ is nonempty, choosing any satisfying witness $(a_1, \dots, a_n)$ fixes at most $k = \mathrm{flipCount}(A')$ coin positions in the cylinder of a satisfying $\omega_0$, so the measure of $\llbracket \exists x_1 \dots \exists x_n.\, A'(n_1, \dots, n_m, l) \rrbracket_\xi$ is either $0$ or at least $2^{-\mathrm{flipCount}(A')}$.
  - Taking $l = \mathrm{flipCount}(A')$, no such formula (`IsSigma10QFFormula`) can represent a computable random function taking value $2^{-(l+1)} > 0$, such as the computable geometric distribution `prGeom1` (or `prGeom0` / `prGeom`).
- **Counterexamples & sharp repair (`Semantics.lean`, `Arithmetization.lean`)**:
  - Counterexamples: `Papers.arxiv_2104_12124.not_exists_sigma10QF_represents_geom_law`, `not_exists_sigma10QF_represents_prGeom`, `not_exists_sigma10QF_represents_prGeom0`, and `not_exists_sigma10QF_represents_prGeom1`.
  - Sharp repair: defining $\Sigma_1^0$ in the standard arithmetical sense (`IsSigma10Formula`: existential quantifiers over a $\Delta_0$ formula `IsDelta0Formula`, allowing bounded first-order quantifiers needed to query arbitrarily many bits $\mathsf{FLIP}(i)$ for $i \le B$), `exists_sigma10_represents_toRandomFunction_of_inOR` (Lemma 4) and `exists_sigma10_represents_of_isComputableRandomFunction` (Theorem 3) hold unconditionally.

### 3. Section 4 (`Arit.tex:675`): Query Formula $F_q$ in Lemma 4

- **Source text (`arXiv:2104.12124v1`)**:
  - `Arit.tex:675` states that $q^{\#}$ (for $q(x, \omega) = \omega(x)$) is defined by $F_q : x = \mathsf{FLIP}(x)$.
- **Discrepancy**:
  - $\mathsf{FLIP}(x)$ is an atomic formula rather than a term, so $x = \mathsf{FLIP}(x)$ is syntactically ill-typed in $\mathsf{MQPA}$; moreover the output variable $y$ is absent, and single-branch variants such as $(y = 1) \leftrightarrow \mathsf{FLIP}(x)$ or $(y = 1) \land \mathsf{FLIP}(x)$ fail to represent $q^{\#}$ (giving measure $1/2 \neq 0$ at $x = 0, y = 2$ and $0 \neq 1/2$ at $x = 0, y = 0$, respectively).
- **Counterexamples & sharp repair (`Arithmetization.lean`)**:
  - Counterexamples: `Papers.arxiv_2104_12124.not_representsRandomFunction_query_iff` and `Papers.arxiv_2104_12124.not_representsRandomFunction_query_and`.
  - Sharp repair: `queryFormula` encodes $((y = \mathtt{1} \land \mathsf{FLIP}(x)) \lor (y = \mathtt{0} \land \neg \mathsf{FLIP}(x)))$, used directly in the `.query` case of `exists_delta0_auxSet_of_inOR` and Lemma 4 (`exists_sigma10_represents_toRandomFunction_of_inOR`).

### 4. Section 5 (`Realizability.tex:45, 371-372`): Defined Disjunction and Example 2 Realizer

- **Source text (`arXiv:2104.12124v1`)**:
  - `Realizability.tex:45` defines disjunction $A \lor B$ as $\exists x.\, (x = \mathtt{0} \to A) \land (x = \mathtt{S}(\mathtt{0}) \to B)$.
  - `Realizability.tex:371-372` states that a realizer realizes $\forall x.\, \mathbf{C}^{1/2^x} \forall_{y \le x}.\, \mathsf{FLIP}(y)$ (as in Example 2 of `Semantics.tex`).
- **Discrepancy**:
  1. Because $x$ ranges over $\mathbb{N}$, instantiating $x = 2$ makes both antecedents $x = \mathtt{0}$ and $x = \mathtt{S}(\mathtt{0})$ false, so $\exists x.\, (x = \mathtt{0} \to A) \land (x = \mathtt{S}(\mathtt{0}) \to B)$ holds for any $A, B$ (even $\bot \lor \bot$) and admits a closed realizer for `orLiteral 0 bot bot`. Using $\neg(x = \mathtt{0})$ in the second branch (the standard Kreisel–Troelstra encoding $\exists x.\, (x = \mathtt{0} \to A) \land (\neg(x = \mathtt{0}) \to B)$) restores logical equivalence with $A \lor B$.
  2. By `soundness_realizability`, since `example2LiteralRFormula` (with $y \le x$) fails semantically at $x = 0$, it has no realizer at any oracle $\omega$. Replacing $y \le x$ by $y < x$ gives `example2RFormula`, which is realized by `example2Realizer`.
- **Counterexamples & sharp repairs (`Realizability.lean`)**:
  - Defined disjunction: `RFormula.orLiteral`, `not_logEquiv_toFormula_orLiteral`, `realizes_orLiteral_bot` vs. repaired `RFormula.or` and `logEquiv_toFormula_or` (used in `Formula.toRFormula` / `logEquiv_toFormula_toRFormula`).
  - Example 2 realizer: `example2LiteralRFormula` and `not_realizes_example2Literal` vs. repaired `example2RFormula`, `example2Realizer`, `realizes_example2`, and `logEquiv_toFormula_example2RFormula`.
