# Ideals in BIT Speciale Varieties (`arXiv:2103.01561`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Dali Zangurashvili, *Ideals in BIT speciale
varieties* (`arXiv:2103.01561`), verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the mathematical discrepancies found in the compiled preprint
Dali Zangurashvili, *Ideals in BIT speciale varieties* (`arXiv:2103.01561`,
`main.tex`) where a
printed statement fails under the paper's standing assumptions, together with the verified
counterexamples and amended theorems formalized in Lean 4 under standard Lean axioms.

### 1. Right-Cancellability Diagonal Inclusion (Section 2, lines 329–334)

- **Source location**: `main.tex` (`arXiv:2103.01561`),
  Section 2, lines 329–334 (remark immediately following the proof of Theorem 2.5).
- **Printed claim**: Inclusion `(2.9)`,
  $$\alpha_i(\theta(H, \dots, H, a), \theta(H, \dots, H, a)) \subseteq H,$$
  holds for *any* subset $H$ of a right-cancellable $\mathbb{V}$-algebra $A$.
- **Note**: For an arbitrary subset $H \subseteq A$ (even assuming $H$ is non-empty,
  $0 \in H$, and $H$ is closed under $\theta$ and $\alpha_i(-, 0)$), right-cancellability gives
  $$\alpha_i(\theta(h_1, \dots, h_n, a), \theta(h'_1, \dots, h'_n, a)) =
    \alpha_i(\theta(h_1, \dots, h_n, 0), \theta(h'_1, \dots, h'_n, 0)),$$
  which lies in $H$ when $H$ is closed under $\theta$ and *binary* $\alpha_i(-, -)$, but can fail
  without closure under $\alpha_i$.
- **Compiling counterexample**:
  `Papers.arxiv_2103_01561.exists_rightCancellable_not_alphaThetaDiagSub` in
  [`Characterizations.lean`](Papers/arxiv_2103_01561/Characterizations.lean). In `Multiplicative ℤ` (a model of
  `groupVariety`, which is right-cancellable because $(x a)(y a)^{-1} = x y^{-1}$), the subset
  $H = \{x \mid 0 \le \mathrm{toAdd}(x)\} \subseteq \mathbb{Z}$ is non-empty, contains $0$, and
  is closed under $\theta(x, y) = x + y$ and $\alpha(x, 0) = x$, yet
  $\alpha(\theta(0, 0), \theta(1, 0)) = 0 - 1 = -1 \notin H$.
- **Formalized statement**: Inclusion `(2.9)` holds in any right-cancellable algebra `M` satisfying
  the Ursini identities whenever `H` is non-empty and closed under `θ` and binary `αᵢ` (in
  particular, whenever `H` is a subalgebra), proved in
  `Papers.arxiv_2103_01561.alphaThetaDiagSub_of_isRightCancellable` and
  `Papers.arxiv_2103_01561.IsSubalgebra.alphaThetaDiagSub_of_isRightCancellable`
  ([`Characterizations.lean`](Papers/arxiv_2103_01561/Characterizations.lean)).

### 2. Two-Parameter Typo in Loop Equation `(3.15)` (Section 3, lines 496–498)

- **Source location**: `main.tex` (`arXiv:2103.01561`),
  Section 3, line 497, equation `(3.15)`.
- **Printed claim**: Theorem 2.6 `(iv)` for the variety of loops (and consequently `Ω`-loops via
  lines 530–531) lists the term
  $$(y_1 x_1) / (y_2 x_2)$$
  with two distinct parameter variables $x_1, x_2$, whereas instantiating `(2.18)`
  $\alpha(\theta(y_1, x), \theta(y_2, x))$ with `(3.1)` yields a single parameter variable
  $(y_1 x_1) / (y_2 x_1)$.
- **Note**: Evaluating $(y_1 x_1) / (y_2 x_2)$ at $y_1 = y_2 = e$ gives $x_1 / x_2$, which
  equals $e$ iff $x_1 = x_2$. Consequently, the literal printed term is not a $0$-ideal term on
  any nontrivial loop, and any subset $H$ containing $e$ and closed under it must equal the entire
  loop.
- **Compiling counterexample**:
  `Papers.arxiv_2103_01561.not_isIdealTerm_loopLiteralTerm315`,
  `Papers.arxiv_2103_01561.closedSet_loopLiteralTerm315_eq_univ`, and
  `Papers.arxiv_2103_01561.not_closedSet_loopLiteralTerm315_bot_commLoop6` in
  [`LoopExamples.lean`](Papers/arxiv_2103_01561/LoopExamples.lean). On the non-associative commutative loop
  `Loop.CommLoop6`, `loopLiteralTerm315` evaluates at $x = (\langle 1 \rangle, \langle 0 \rangle)$,
  $y = (1, 1)$ to $\langle 1 \rangle \neq 1$, and $\{1\}$ is a $0$-ideal that is not closed under
  `loopLiteralTerm315`.
- **Formalized statement**: Replacing `(3.15)` by the single-parameter term `(y₁ x₁) / (y₂ x₁)`
  (`loopRepairedTerm315`) yields genuine $0$-ideal-determining sets for loops and `Ω`-loops,
  proved in `Papers.arxiv_2103_01561.determinesIdeals_loopIdealTermSetIV` and
  `Papers.arxiv_2103_01561.determinesIdeals_omegaLoopIdealTermSetIV`
  ([`LoopExamples.lean`](Papers/arxiv_2103_01561/LoopExamples.lean)).

## Source & Attribution

- **Title**: *Ideals in BIT speciale varieties*
- **Author(s)**: Dali Zangurashvili
- **Copyright**: Copyright © 2021 Dali Zangurashvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.01561 (`arXiv:2103.01561v1`); arXiv math.CT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Scope**: Formalizes all compiled definitions, propositions, lemmas, theorems, corollaries,
  remarks, and concrete algebraic variety examples in Sections 1–3 of
  `main.tex`
  (arXiv version `arXiv:2103.01561`, submitted 2021-03-02). All theorems are proved under
  standard Lean axioms with zero `sorry`s and zero custom axioms.
- **Discrepancies and repairs**: Two compiled statements in the preprint (the right-cancellability
  remark in Section 2, lines 329–334, and the printed two-parameter loop term `(3.15)` in Section 3,
  line 497) fail as literally stated under the paper's standing hypotheses. Both have compiling
  counterexamples and proved repairs documented in `## Formalization Notes`.
- **Conventions noted inline**:
  - In Section 1 (line 92), the list of semi-abelian varieties includes "rings" under the
    non-unital (`rng`) signature `{0, +, -, *}`, and Section 3 (line 444) computes ideal-term
    generators `{y₁ + y₂, -y, x * y, y * x}`. Both ring conventions are formalized:
    [`NonUnitalRingExamples.lean`](Papers/arxiv_2103_01561/NonUnitalRingExamples.lean) models associative non-unital rings
    (`NonUnitalRing`, proved pointed, semi-abelian, and ideal-determined with `{y₁ + y₂, -y, x * y,
    y * x}` matching `TwoSidedIdeal`), while [`GroupAndRingExamples.lean`](Papers/arxiv_2103_01561/GroupAndRingExamples.lean)
    models associative **unital** rings via `FirstOrder.Language.ring` and `ringVariety` (proved
    BIT speciale and non-pointed in `PaperLib.ModelTheory.UniversalAlgebra.IdealDetermined`, and
    still admitting `{y₁ + y₂, -y, x * y, y * x}` because `1` introduces no single-coordinate
    coset term).
  - In Section 3 (line 537), the prose referring to Bělohlávek and Chajda's terms mentions "(3.13)
    and (3.14)" immediately before giving the explicit formulas `(3.26)` and `(3.27)`; those
    formulas are the outer numerator/denominator permutations of `(3.12)` and `(3.13)`, and the
    formalization uses `(3.26)` and `(3.27)` directly.

## Canonical Upstream Foundations

- **Universal algebra & BIT speciale varieties**:
  [`PaperLib/ModelTheory/UniversalAlgebra/IdealDetermined.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/ModelTheory/UniversalAlgebra/IdealDetermined.lean)
  provides `SplitTerm`, `Variety.IsIdealTerm`, `Variety.IsZeroIdeal`,
  `Variety.DeterminesIdeals`, `Congruence.kerClass`, `Variety.IsIdealDetermined`, `UrsiniTerms`,
  `SatisfiesUrsiniTerms`, `Variety.IsPointed`, the Ursini–Beutler ideal-determinedness theorem,
  the Bourn–Janelidze semi-abelian equivalence (`Variety.exists_isSemiAbelian_max_iff`), and the
  concrete varieties `groupVariety` and `ringVariety`.
- **Groups, rings, loops, and lattices**: `TauCeti.ModelTheory.Algebra.Group.Basic`,
  `Mathlib.ModelTheory.Algebra.Ring.Basic`, `Mathlib.RingTheory.TwoSidedIdeal.Basic`,
  `PaperLib.Algebra.Loop.Basic` (`Quasigroup`, `Loop`, `Loop.CommLoop6`),
  `PaperLib.Algebra.Loop.InnerMapping` (`Loop.IsNormalSubloop`, `Loop.Quotient`),
  `Mathlib.Order.Heyting.Basic` (`GeneralizedHeytingAlgebra`, `HeytingAlgebra`),
  `Mathlib.Order.BooleanAlgebra.Basic` (`BooleanAlgebra`, `symmDiff`), `Mathlib.Order.PFilter`,
  and `PaperLib.Order.Heyting.Subdirect`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2103_01561`.

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2103_01561/Defs.lean) | Section 2 (lines 136–276, 330–334) | `ursiniEquiv` (`~_H`), `ursiniClass`, closure predicates, coset inclusions `(2.1)`/`(2.8)`–`(2.10)`, Theorem 2.5 conditions, `IsRightCancellable` |
| [`SplitTerms.lean`](Papers/arxiv_2103_01561/SplitTerms.lean) | Section 2 (lines 338–393) | `SplitTerm` constructors for `(2.14)`–`(2.21)`, `idealTermSetI`–`IV`, `semiAbelianTermSetI`–`IV` |
| [`Characterizations.lean`](Papers/arxiv_2103_01561/Characterizations.lean) | Section 2 (lines 120–334) | Proposition 2.1, inclusion `(2.1)` + `Equiv.Perm (Fin 3)` counterexample, Lemmas 2.2–2.4, Theorem 2.5 (7-way & semi-abelian), right-cancellability repair & `Multiplicative ℤ` counterexample |
| [`IdealTermSets.lean`](Papers/arxiv_2103_01561/IdealTermSets.lean) | Section 2 (lines 338–428) | Theorem 2.6 (`DeterminesIdeals` for all 8 sets), finite-signature finiteness, `IsVarietyExtension`, Corollaries 2.7–2.10, empty-identity counterexample |
| [`GroupAndRingExamples.lean`](Papers/arxiv_2103_01561/GroupAndRingExamples.lean) | Section 3 (lines 429–459) | General right-division terms `(3.1)`, groups `(3.2)` (`Subgroup.Normal`), unital rings (`TwoSidedIdeal`), `Ω`-groups `(3.3)`–`(3.4)` (Higgins), unary distributive `ω(y)` |
| [`NonUnitalRingExamples.lean`](Papers/arxiv_2103_01561/NonUnitalRingExamples.lean) | Section 1 (line 92), Section 3 (line 444) | Non-unital rings (`NonUnitalRing`), semi-abelianity, ideal-determining set `{y₁ + y₂, -y, x * y, y * x}`, `TwoSidedIdeal` characterization |
| [`LoopExamples.lean`](Papers/arxiv_2103_01561/LoopExamples.lean) | Section 3 (lines 461–535) | Loops `(3.5)`–`(3.10)` ↔ `Loop` (`Loop.IsNormalSubloop`), Theorem 2.6 `(i)` `(3.11)`–`(3.14)`, `(3.15)` counterexample & repair, Bruck's theorem `(3.23)`, `Ω`-loops `(3.24)`–`(3.25)` & Higgins's theorem |
| [`GroupoidExamples.lean`](Papers/arxiv_2103_01561/GroupoidExamples.lean) | Section 1 (line 92), Section 3 (lines 537–544) | Right divisible involutory groupoids & right semi-loops, semi-abelianity, Halaš `(3.11)`–`(3.13)` and Bělohlávek–Chajda `(3.26)`–`(3.27)` |
| [`HeytingExamples.lean`](Papers/arxiv_2103_01561/HeytingExamples.lean) | Section 1 (line 92), Section 3 (lines 546–547) | Heyting semilattices (semi-abelian) and Heyting algebras (BIT speciale, non-pointed), Johnstone's terms (`0 = ⊤`), `Order.IsPFilter` correspondence |
| [`BooleanAlgebraExamples.lean`](Papers/arxiv_2103_01561/BooleanAlgebraExamples.lean) | Section 1 (line 92), Section 3 (lines 547–548) | Boolean algebras (non-pointed) with Johnstone's Heyting terms (`Order.IsPFilter`) and `symmDiff` group terms (`Order.IsIdeal`) |
| [`../arxiv-2103.01561.lean`](Papers/arxiv_2103_01561/) | Full paper | Top-level umbrella importing all paper modules |
