# Formalization of `arXiv:2101.11790v2`: *A propos des nombres de Conway : Lettre à un ami*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Labib Haddad's *A propos des nombres de Conway : Lettre à un ami* (`arXiv:2101.11790v2`), carried out strictly inside `namespace Papers.arxiv_2101_11790`.

## Source & Attribution

- **Title**: *A propos des nombres de Conway: Lettre à un ami*
- **Author(s)**: Labib Haddad
- **Copyright**: Copyright © 2021 Labib Haddad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11790 (`arXiv:2101.11790v2`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: Covers every mathematical definition, construction, lemma, proposition, and theorem in the compiled body of `Conway.tex` (Sections 1–9, up to `\enddocument` at line 1167), together with the concrete genealogical examples in Figure `f2.pdf`. Figures `f3.pdf`–`f6.pdf` in the *Annexes*, historical commentary, bibliography, and text after `\enddocument` contain no formalizable new mathematical claims. Six compiled-source statement discrepancies are documented with compiling counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).
- **Shared upstream carriers**: Reuses `Mathlib` and `PaperLib` components including `Ordinal`, `SetTheory.Surreal` (`PaperLib.SetTheory.Game.Surreal`), `Ordinal.nadd` (`PaperLib.SetTheory.Ordinal.Hessenberg`), `Ordinal.CantorNormalForm`, `PaperLib.SetTheory.Game.Infinitesimal`, `Localization.Away (2 : ℤ)`, `ℝ`, `HahnSeries` / `PaperLib.RingTheory.HahnSeries.Closure`, and `IsRealClosed` / `RealClosure` (`PaperLib.FieldTheory.IsRealClosed.{Basic,Polynomial,RealClosure}`).

## Module Map

- `Papers/arxiv_2101_11790.lean`: Root export re-exporting all 14 modules.
- `Papers/arxiv_2101_11790/Prologue.lean`: Dedekind partition cuts `Cut`, total order amalgamation `Amalgam`, set-level order abbreviations, intervals, and cofinality/coinitiality (Section 1).
- `Papers/arxiv_2101_11790/Generations.lean`: Ordinal-indexed raw cut trees `SurrealRaw`, hereditary cut equivalence, Dedekind validity, maximal generation elements, and raw negation (Sections 2–3).
- `Papers/arxiv_2101_11790/CutNumbers.lean`: Proper-class quotient type `SurrealNumber.{u}` (`not_small_surrealNumber`), generations `Total`/`Gen`, amalgamation isomorphism `totalSuccAmalgamIso : Total (α + 1) ≃o Amalgam (Total α)`, negation, explicit generations `0`–`2`, and ordinal embedding `ordinalToSurreal` (Sections 2–3).
- `Papers/arxiv_2101_11790/Names.lean`: Older-between lemma, mediator existence/uniqueness, `Name`, `intimateName`, synonymy, cut reconstruction, and canonical order isomorphism `toConwaySurreal` with `SetTheory.Surreal.{u}` (Section 4).
- `Papers/arxiv_2101_11790/Genealogy.lean`: Ascendants, parent-child relation and two children `x_- < x < x_+`, exact Figure `f2.pdf` examples (`leftChild_two`, `leftChild_three`, etc.), lineages, and class cuts `ClassCut` including the ordinal class cut (Section 7).
- `Papers/arxiv_2101_11790/Addition.lean`: Addition, linearly ordered abelian group structure, `addName_isNameOf`, and `toConwaySurrealAddOrderIso` (Section 5).
- `Papers/arxiv_2101_11790/RingStructure.lean`: Conway recursive multiplication, four-variable inequality, `mulName_isNameOf`, `CommRing`, and `IsStrictOrderedRing` (Section 6, part 1).
- `Papers/arxiv_2101_11790/Multiplication.lean`: Recursive multiplicative inverse, `Field` structure, setwise `*` and `⁻¹`, `conwayInvName_isNameOf`, and dextronomes `IsDextronome` / `exists_dextronome_of_pos` / `exists_dextronome_iff_pos` (Section 6, part 2).
- `Papers/arxiv_2101_11790/FiniteGenerations.lean`: Integer embeddings, `|S_n| = 2^n`, ordered ring isomorphism `T_ω ≃+* ℤ[1/2]`, and ordered field copy of `ℝ` (Section 8).
- `Papers/arxiv_2101_11790/MagnitudeExp.lean`: Commensurability, strict dominance `≪`, recursive `ω`-exponential `expOmega`, and unique leading-term exponent `existsUnique_commensurable_expOmega` (Section 9, part 1).
- `Papers/arxiv_2101_11790/NormalForm.lean`: Transfinite normal form expansions `NormalForm`, remainder dominance and simplicity properties, existence/uniqueness, and coincidence with Cantor normal form (Section 9, part 2).
- `Papers/arxiv_2101_11790/HahnEvaluation.lean`: Value group `HahnExp S` and ordered field embedding `hahnEvalHom : Lex ℝ⟦HahnExp S⟧ →+*o SurrealNumber.{u}` capturing normal-form expansions (Section 9, part 3a).
- `Papers/arxiv_2101_11790/RealClosedness.lean`: Proof of `IsRealClosed SurrealNumber.{u}`, polynomial intermediate value property `intermediate_value`, and universal ordered-field embedding `exists_orderRingHom_of_orderedField` (Section 9, part 3b).
- `Papers/arxiv_2101_11790/ErrataExamples.lean`: Compiling counterexamples for the six source-statement discrepancies in `Conway.tex` linked to their repaired theorems (see [Formalization Notes](#formalization-notes)).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_11790'
lake exe axioms --module 'Papers.arxiv_2101_11790'
```

## Formalization Notes

This document records the six statement discrepancies identified in the compiled LaTeX source `Conway.tex` of Labib Haddad, *A propos des nombres de Conway : Lettre à un ami* (`arXiv:2101.11790v2`), together with compiling counterexamples in `Papers/arxiv_2101_11790/ErrataExamples.lean` (`Papers.arxiv_2101_11790.Errata`) and repaired theorems proved under standard Lean axioms.

### 1. Cut-Label Shift in Generation-2 Displayed Chain (`Conway.tex` line 379)

- **Compiled statement (`Conway.tex` line 379)**: Displaying the total order on Generations 0, 1, and 2, the text writes `-2 < -1 < ( | -1, 0, 1) < 0 < (-1 | 0, 1) < 1 < 2`.
- **Discrepancy**: As defined on lines 377 and 397 (`-2 = (∅ | -1, 0, 1)` and `-1/2 = (-1 | 0, 1)`), the two cut labels are shifted right by one slot relative to line 380 (`-2 < -1 < -1/2 < 0 < 1/2 < 1 < 2`): literally, `-1 < (∅ | -1, 0, 1)` asserts `-1 < -2` and `0 < (-1 | 0, 1)` asserts `0 < -1/2`, both false. The intended cuts between `-1` and `0` and between `0` and `1` are `(-1 | 0, 1) = -1/2` and `(-1, 0 | 1) = 1/2`.
- **Counterexamples (`Papers/arxiv_2101_11790/ErrataExamples.lean`)**: `Errata.intimateName_negTwo` and `Errata.intimateName_negHalf` verify `(intimateName negTwo) = (∅ | {-1, 0, 1})` and `(intimateName negHalf) = ({-1} | {0, 1})`, and `Errata.gen2_cut_display_counterexample` proves `¬ (negOne < negTwo) ∧ ¬ (0 < negHalf)`.
- **Repaired formalization (`Papers/arxiv_2101_11790/CutNumbers.lean`)**: `SurrealNumber.gen_le_two_chain` establishes the corrected strict chain `negTwo < negOne < negHalf < 0 < half < 1 < two`.

### 2. Naive Intimate-Name Addition (`Conway.tex` line 579)

- **Compiled statement (`Conway.tex` line 579)**: For intimate names `{A | X}` of `a` and `{B | Y}` of `b`, the text writes `a + b ~ {A + B | X + Y}`.
- **Discrepancy**: Although `A + B < a + b < X + Y` always holds, the pair `{A + B | X + Y}` does not in general satisfy the cofinality and coinitiality conditions characterizing names of `a + b` (for example, when one right set is empty or fails to dominate intermediate cuts).
- **Counterexamples (`Papers/arxiv_2101_11790/ErrataExamples.lean`)**:
  - `Errata.naiveSumName_one_zero_val` and `Errata.naiveSumName_one_zero_not_isNameOf` show that `Errata.naiveSumName 1 0` has left and right sets `∅` and evaluates to `0 ≠ 1 + 0`.
  - `Errata.naiveSumName_one_half_val` and `Errata.naiveSumName_one_half_not_isNameOf` show that `Errata.naiveSumName 1 half` evaluates to `1 ≠ 1 + half`.
- **Repaired formalization (`Papers/arxiv_2101_11790/Addition.lean`)**: `SurrealNumber.addName_isNameOf` proves the full Conway addition name `{X + b, Y + a | U + b, V + a}` stated at `Conway.tex` lines 603–604 (illustrated on `(1, 0)` and `(1, half)` in `Errata.addName_repair_examples`).

### 3. Typographical Slip in Positivity of Multiplication (`Conway.tex` line 634)

- **Compiled statement (`Conway.tex` line 634)**: The text displays `0 > 0 et y > 0 ⇒ x.y > 0` for all `x, y`.
- **Discrepancy**: The left-hand hypothesis `0 > 0` is a typographical slip for `x > 0`. Taken literally, `0 > 0` is false; dropping the `x > 0` premise renders `∀ x y, 0 < y → 0 < x * y` false.
- **Witness (`Papers/arxiv_2101_11790/ErrataExamples.lean`)**: `Errata.typo_pos_mul_counterexample` proves `¬ ((0 : SurrealNumber.{u}) < 0)` and `¬ (∀ x y : SurrealNumber.{u}, 0 < y → 0 < x * y)` via `x = -1`, `y = 1`.
- **Repaired formalization (`Papers/arxiv_2101_11790/RingStructure.lean`)**: `SurrealNumber.mul_pos` establishes `0 < x → 0 < y → 0 < x * y`.

### 4. Empty Intersection in Dextronome Construction (`Conway.tex` lines 639–640)

- **Compiled statement (`Conway.tex` lines 639–640)**: Starting from the intimate name `(A | B)` of `a > 0` and setting `X = A ∩ ]0, a[`, the text asserts that `X` and `A` are cofinal so that `{X | B}` is a name of `a`.
- **Discrepancy**: Whenever `A` contains no strictly positive elements, `A ∩ ]0, a[` is empty, hence not cofinal to `A`, and `{A ∩ ]0, a[ | B}` need not name `a`.
- **Counterexamples (`Papers/arxiv_2101_11790/ErrataExamples.lean`)**: At `a = 1`, `Errata.dextronome_naive_empty_at_one` shows `(intimateName 1).left ∩ openInterval 0 1 = ∅`, `Errata.dextronome_naive_not_cofinal_at_one` refutes cofinality, and `Errata.dextronome_naive_not_isNameOf_one` proves `Errata.naiveDextronome 1` evaluates to `0 ≠ 1`.
- **Repaired formalization (`Papers/arxiv_2101_11790/Multiplication.lean`)**: `SurrealNumber.exists_dextronome_of_pos` proves that every `a > 0` admits a dextronome by taking `{A ∩ ]0, a[ | B}` when `A ∩ ]0, a[` is nonempty and `{(1/2) * a | B}` otherwise (exemplified by `Errata.oneDextronome_isDextronome` for `a = 1`).

### 5. Naive Product of Dextronomes (`Conway.tex` lines 657–658)

- **Compiled statement (`Conway.tex` lines 657–658)**: For dextronomes `{X | U}` of `a > 0` and `{Y | V}` of `b > 0`, the text states `a.b ~ {X.Y | U.V}`.
- **Discrepancy**: Omitting the Conway cross-terms causes `{X.Y | U.V}` to fail to name `a * b` in general, even when `X`, `U`, `Y`, `V` are all nonempty.
- **Counterexamples (`Papers/arxiv_2101_11790/ErrataExamples.lean`)**:
  - `Errata.naiveDextronomeMul_two_two_not_isNameOf` refutes the formula on `Errata.twoDextronome = {1 | ∅}`, where the naive product evaluates to `two ≠ two * two`.
  - `Errata.naiveDextronomeMul_half_half_not_isNameOf` refutes the formula on `Errata.halfDextronome = {half * half | 1}` (both parts nonempty), where the naive product evaluates to `half ≠ half * half`.
- **Repaired formalization (`Papers/arxiv_2101_11790/RingStructure.lean`)**: `SurrealNumber.mulName_isNameOf` proves Conway's full product name `{X·b + a·Y - X·Y, U·b + a·V - U·V | X·b + a·V - X·V, U·b + a·Y - U·Y}` for arbitrary names (exemplified at `twoDextronome` and `halfDextronome` in `Errata.mulName_repair_examples`).

### 6. Naive Multiplicative Inverse Name (`Conway.tex` line 663)

- **Compiled statement (`Conway.tex` line 663)**: For `a = (A | B) > 0`, the text states `1/a ~ {E | F}` where `E = {z > 0 : z.A < 1}` and `F = {z > 0 : z.B > 1}`.
- **Discrepancy**: Without the inductive Conway refinement generating options recursively, `E` and `F` fail to satisfy `E < F` (in fact `a⁻¹ ∈ E ∩ F` whenever `A < a < B`), and `E` is a proper class rather than a set (`¬ Small.{u} E`).
- **Counterexamples (`Papers/arxiv_2101_11790/ErrataExamples.lean`)**:
  - `Errata.naiveInv_half_not_setLtSet` shows `two ∈ Errata.naiveInvLeft half ∩ Errata.naiveInvRight half` (where both `A` and `B` are nonempty).
  - `Errata.naiveInv_two_not_setLtSet` shows `half ∈ Errata.naiveInvLeft two ∩ Errata.naiveInvRight two`.
  - `Errata.naiveInv_not_small` proves `¬ Small.{u} (Errata.naiveInvLeft two)` by injecting `(ordinalToSurreal α + two)⁻¹` from `Ordinal.{u}`.
- **Repaired formalization (`Papers/arxiv_2101_11790/Multiplication.lean`)**: `SurrealNumber.conwayInvName_isNameOf` constructs and verifies Conway's recursive inverse name `SurrealNumber.conwayInvName` (illustrated at `half` and `two` in `Errata.conwayInvName_repair_examples`).
