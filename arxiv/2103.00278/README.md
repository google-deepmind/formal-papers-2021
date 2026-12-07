# Formalization of "Right-cancellable protomodular algebras" (`arXiv:2103.00278v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Right-cancellable protomodular algebras*
- **Author(s)**: Dali Zangurashvili
- **Copyright**: Copyright © 2021 Dali Zangurashvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.00278 (`arXiv:2103.00278v1`, submitted 2021-02-27); arXiv math.CT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All definitions, examples, lemmas, propositions, theorems, and corollaries compiled in
`main.tex` (`arXiv:2103.00278v1`) are formalized with zero `sorry`s
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
imported external megatheorems and no conjecture axioms. Two minor statement discrepancies in the
source preprint are documented with formal counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes) (`Papers.arxiv_2103_00278.ex34_literal_t2_uncovered`,
`Papers.arxiv_2103_00278.ex34_repaired_partition`,
`Papers.arxiv_2103_00278.prop57_literal_group_counterexample_ynObj`,
`Papers.arxiv_2103_00278.prop57_literal_group_counterexample_pointed`, and
`Papers.arxiv_2103_00278.prop57_repaired_nonvacuity`).

All declarations in `Papers/arxiv_2103_00278/` live inside `namespace Papers.arxiv_2103_00278` and
reuse canonical shared structures from Mathlib, `TauCeti`
(`TauCeti.Topology.Algebra.Group.Separation`), and `PaperLib` (`PaperLib.Algebra.Loop.Basic`,
`PaperLib.Algebra.OmegaGroup.Malcev`, `PaperLib.ModelTheory.UniversalAlgebra.Protomodular`,
and `PaperLib.Order.Heyting.Semilattice`).

---

## Module Architecture

| Module | Sections Covered | Key Formalized Results |
| :--- | :--- | :--- |
| [Papers/arxiv_2103_00278.lean](Papers/arxiv_2103_00278/) | Root export | Re-exports all ten modules in the paper formalization. |
| [Defs.lean](Papers/arxiv_2103_00278/Defs.lean) | §§1–3 | `ProtomodularAlgebra`, morphisms/isomorphisms, identities (a)–(d), Mal'cev operation `malcevOp`, associative Mal'cev bijection with pointed groups (`IsAssocMalcev`, `assocMalcevEquivGroupWithUnit`), `IsStrict`, `isStrict_of_finite`, `LeftSemiloop` (`leftSemiloopEquivStrictProtomodular1`), `RightSemiloop`, and `IsRightCancellable`. |
| [HigherAssoc.lean](Papers/arxiv_2103_00278/HigherAssoc.lean) | §2 | `1`-associativity (`IsOneAssocOp`), `2`-associativity / consociativity (`IsConsociativeOp`), ternary implication `IsOneAssocOp.isAssocMalcev`, all five separating witnesses on `ℤ` and `Bool`, and canonical instances (`ofGroup`, `ofBooleanAlgebraGroup`, `ofBooleanAlgebra`, `ofLoop`, `ofHeytingSemilattice`, `ofGeneralizedBooleanAlgebra`). |
| [Syntax.lean](Papers/arxiv_2103_00278/Syntax.lean) | §2 (Thm 2.1, $\mathbb{V}_n$) | Syntactic `ProtomodularTerms`, Bourn–Janelidze varietal characterization (`isBournProtomodular_iff_hasProtomodularTerms`), and simplest protomodular variety `vnVariety` with category/model equivalences. |
| [GroupTerms.lean](Papers/arxiv_2103_00278/GroupTerms.lean) | §§1–2 | Syntactic `GroupTerms`, classical associative Mal'cev group-term criterion (`hasGroupTerm_iff_nonempty_closedTerm_and_assocMalcevTerm`), and ideal-determined congruence equivalence class characterization (`congruenceClass_eq_image_theta`). |
| [RightCancellable.lean](Papers/arxiv_2103_00278/RightCancellable.lean) | §3 | `Ex32Semiloop` (`Loop.CommLoop6` non-example), `Ex33Alg`, repaired `Ex34Alg`, `lemma3_5_tfae`, `loop_isGroup_of_isRightCancellable` (Prop 3.6), `isStrict_of_finite_isRightCancellable` (Prop 3.7), Remarks 3.8–3.9 (including join-free `HeytingSemilattice.not_ofHeytingSemilattice_isRightCancellable`), Lemma 3.10 (`IsRightCancellableLeft`, `IsRightCancellableRight`), and Remark 3.11 via `Loop.OctonionUnitLoop`. |
| [PrincipalAction.lean](Papers/arxiv_2103_00278/PrincipalAction.lean) | §4 | Translations `thetaTranslation`, Lemmas 4.1–4.3, Remark 4.4 (`Loop.OctonionUnitLoop`), `IsPrincipalAction` & Lemma 4.5 (`translationSubgroup`), Example 4.6 (`ex34TranslationSubgroupEquivKleinFour`), and Proposition 4.7 (`RCVnCat ≌ PrincipalActionQuadCat`, strictness, and `n = 1` group criteria). |
| [GroupStructure.lean](Papers/arxiv_2103_00278/GroupStructure.lean) | §5 (5.1–5.6) | Basepoint group structure `groupOpAt`, `divAt`, `groupAt` (Prop 5.1, Lemma 5.2, Ex 5.3), associativity of `malcevOp` (Cor 5.4), four-way varietal equivalence `theorem5_5_tfae` (Thm 5.5), arity-`0` boundary witness, and Remark 5.6. |
| [PointedEquiv.lean](Papers/arxiv_2103_00278/PointedEquiv.lean) | §§3, 5 (5.1, 5.7) | Factorisation `groupAtEquivTranslationSubgroup` through `gammaQuotAt`, pointed equivalence and isomorphism `rcvnPointedEquivYn` / `rcvnPointedIsoYn` (Prop 5.7), strictness, repaired `n = 1` group characterizations (`isGroup_ynToPointed_iff`, `isGroup_ynToPointed_of_rho_one`), and Proposition 3.7 via Proposition 5.7. |
| [TopologyAndCard.lean](Papers/arxiv_2103_00278/TopologyAndCard.lean) | §§1, 3, 5 (5.8) | Arbitrary-cardinality constructions for all `n ≥ 1` and `κ ≥ 3` non-group semi-loops, Proposition 5.8 (`not_groupTerm_of_finite_not_strict`) with infinite boundary witness, and Section 1 topological complete regularity / `T35Space` results (`completelyRegularSpace_of_topological_isRightCancellable`, `semiloopOfHomeomorph`, CPS Problem IX.1.17, via `TauCeti.Topology.Algebra.Group.Separation`). |
| [ErrataCounterexamples.lean](Papers/arxiv_2103_00278/ErrataCounterexamples.lean) | §3 (Ex 3.4), §5 (Prop 5.7) | Formal counterexamples and sharp repairs for Example 3.4 block $t_2$ and the Proposition 5.7 `n = 1` group characterization. |

## Formalization Notes

### Statement Discrepancies and Sharp Repairs

This section documents the two literal statement discrepancies encountered while formalizing Dali
Zangurashvili, *Right-cancellable protomodular algebras* (`arXiv:2103.00278v1`), together with
formal Lean 4 counterexamples (`Papers/arxiv_2103_00278/ErrataCounterexamples.lean`) and sharp
repairs verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), as well
as a note on automatic strictness for finite `1`-ary protomodular algebras (Propositions 3.7 and
5.8).

---

### 1. Example 3.4: Partition Block `t_2` (`main.tex:263`, `arXiv:2103.00278v1`)

#### Statement discrepancy

In Example 3.4 (`main.tex:263`), a $3$-ary protomodular algebra is
defined on $A = \{0, 1, 2, 3\}$ by partitioning $A^3$ into four blocks $t_0, t_1, t_2, t_3$. The
compiled text defines $t_2$ as a triple $(a_1, a_2, a_3)$ with

> "$a_1 > 1$ and either $a_2 \le 1$ or $a_2 \le 1$",

duplicating the condition $a_2 \le 1$ in place of $a_3 \le 1$. Under this literal definition, triples
with $a_1 > 1$, $a_2 > 1$, and $a_3 \le 1$ belong to none of $t_0, t_1, t_2, t_3$, leaving $\theta$
underdetermined there.

#### Formal counterexample

`Papers.arxiv_2103_00278.ex34_literal_t2_uncovered` (`Papers/arxiv_2103_00278/ErrataCounterexamples.lean`) proves under
standard Lean axioms that under the four literal predicates `ex34LitInT0`–`ex34LitInT3`, the triple
`(2, 2, 0)` (in `0`-based `Fin 4` coordinates, corresponding to $(2, 2, 0)$ in $\{0,1,2,3\}^3$)
belongs to none of the four blocks.

#### Sharp repair and downstream verification

Replacing the duplicate disjunct with $a_3 \le 1$ (`a₂ ≤ 1` in `0`-based coordinates, formalized as
`ex34RepBlock`) yields a unique partition of $\{0, 1, 2, 3\}^3$ coinciding with `Ex34Alg.rowVal`
(`Papers.arxiv_2103_00278.ex34_repaired_partition`). Under this repaired partition:

- `Ex34Alg.instProtomodularAlgebra` satisfies the `3`-ary protomodular identities and is
  right-cancellable (`Ex34Alg.isRightCancellable` in
  `Papers/arxiv_2103_00278/RightCancellable.lean`).
- Its translation subgroup is isomorphic to the Klein four-group $\mathbb{Z}_2 \times \mathbb{Z}_2$
  (`ex34TranslationSubgroupEquivKleinFour` in `Papers/arxiv_2103_00278/PrincipalAction.lean`,
  formalizing Example 4.6).

---

### 2. Proposition 5.7: Unqualified `n = 1` Group Characterization (`main.tex:797, 811, 824`, `arXiv:2103.00278v1`)

#### Statement discrepancy

The final sentence of Proposition 5.7 (`main.tex:797`) states:

> "If $n=1$, then the groups (with fixed elements) correspond precisely to the triples
> $(A, \sigma, \rho)$ with $\sigma = \varrho = 1_A$."

In the category $(RC\text{-}\mathbb{V}_1)_*$, objects carry an *arbitrary* distinguished fixed element
$u \in A$ (`RCVnPointedObj.base`), which need not coincide with the $\mathbb{V}_1$-algebra constant
$e_1 = \alpha_1(x, x)$ (`ProtomodularAlgebra.const 0`). Under the functor $Q : \mathbb{Y}_1 \to
(RC\text{-}\mathbb{V}_1)_*$ (`main.tex:811`), $e_1 = \rho(1_A)$ where $1_A$ denotes the distinguished
point (the identity of $(A, \cdot_u)$). Because any group structure matching $\theta$ must have $e_1$
as its group unit, the condition $\sigma = \rho = 1_A$ holds if and only if *both* the $\mathbb{V}_1$-
algebra is a group *and* the distinguished fixed element equals the group unit ($\rho(1_A) = 1_A$).

In the proof at `main.tex:824`, the argument writes $a = \alpha(a, e) = \rho(a)$, implicitly
identifying the distinguished point $e$ with the group identity $e_1 = \rho(e)$ (and also prints
$\varepsilon$ in place of $\sigma$ in "$\rho = \varepsilon = 1_A$").

#### Formal counterexamples

Both functor directions violate the unqualified `σ = ρ = id` characterization when the fixed point
differs from the group identity (`Papers/arxiv_2103_00278/ErrataCounterexamples.lean`):

- **`Q` direction (`Papers.arxiv_2103_00278.prop57_literal_group_counterexample_ynObj`)**: On the
  additive group of integers `Multiplicative ℤ`, the triple `ynShiftedInt : YnObj 1` defined by
  $\sigma(a) = a - 1$ and $\rho(a) = a + 1$ satisfies $\sigma \circ \rho = \mathrm{id}$, and its
  image `ynToPointedObj ynShiftedInt` is a genuine group $\mathbb{V}_1$-algebra (all three
  operations `theta`, `alpha 0`, and `const 0` match addition, subtraction, and identity `1` on
  `Multiplicative ℤ`), yet $\sigma \neq \mathrm{id}$ and $\rho \neq \mathrm{id}$.
- **`P` direction (`Papers.arxiv_2103_00278.prop57_literal_group_counterexample_pointed`)**:
  Equipping the standard additive group `Multiplicative ℤ` as a $\mathbb{V}_1$-algebra with the
  non-identity fixed element `1 : ℤ` yields an object `X : RCVnPointedObj 1` whose underlying
  $\mathbb{V}_1$-algebra is literally a group, yet `(pointedToYnObj X).sigma ≠ id` and
  `(pointedToYnObj X).rho ≠ id`.

#### Sharp repairs and non-vacuity

`Papers/arxiv_2103_00278/PointedEquiv.lean` formalizes the exact criteria with and without basepoint
alignment:

- **General `n = 1` characterization (`isGroup_ynToPointed_iff`, `isGroup_ynToPointed_iff_sigma`,
  `isGroup_ynToPointed_any_unit_iff`)**: `ynToPointedObj Y` has $\theta$ given by a `Group`
  structure on `Y.A` (automatically having unit `const 0 = Y.rho 1 0`) if and only if
  `∀ a, Y.rho (a * (Y.rho 1 0)⁻¹) 0 = a`, or equivalently `∀ a, Y.sigma (fun _ ↦ a) = a * (Y.rho 1 0)⁻¹`.
- **Basepoint-aligned specialization (`isGroup_ynToPointed_of_rho_one`)**: Under the alignment
  hypothesis `Y.rho 1 0 = 1` (distinguished element equals the group unit), `ynToPointedObj Y` is a
  group if and only if `σ = 1_A` and `ρ = 1_A`.
- **Non-vacuity (`prop57_repaired_nonvacuity`)**: Both the aligned class (`Y.rho 1 0 = 1`) and the
  shifted class (`Y.rho 1 0 ≠ 1`) are inhabited by nontrivial groups satisfying the sharp criterion.

---

### 3. Propositions 3.7 and 5.8: Automatic Strictness of Finite `1`-ary Protomodular Algebras

In any protomodular algebra `A`, the map `thetaAt b : (Fin n → A) → A` is surjective for every
`b : A` (`ProtomodularAlgebra.surjective_thetaAt` in `Papers/arxiv_2103_00278/Defs.lean`). When
`n = 1` and `A` is finite, every surjective self-map on `A` is bijective, so every finite `1`-ary
protomodular algebra is automatically strict (`ProtomodularAlgebra.isStrict_of_finite`) and hence
already a left semi-loop (`leftSemiloopEquivStrictProtomodular1`). This has two benign consequences
for the source statements:

- **Proposition 3.7**: The right-cancellability hypothesis is redundant; we formalize both the
  unconditional result (`ProtomodularAlgebra.isStrict_of_finite`) and the paper's proof via
  Proposition 5.7 (`isStrict_of_finite_isRightCancellable_via_prop5_7` in
  `Papers/arxiv_2103_00278/PointedEquiv.lean`).
- **Proposition 5.8**: As stated in `main.tex`, Proposition 5.8 is vacuously true because a finite
  `1`-ary protomodular algebra cannot fail to be strict (i.e., fail to be a left semi-loop). We
  formalize Proposition 5.8 verbatim as
  `Papers.arxiv_2103_00278.not_groupTerm_of_finite_not_strict`
  (`Papers/arxiv_2103_00278/TopologyAndCard.lean`), and also formalize the non-vacuous finite-subset
  cardinality step (`card_image_thetaAt_lt_of_not_strict`) together with an infinite boundary
  witness (`exists_infinite_group_protomodular1_not_strict`) showing that finiteness is essential.
