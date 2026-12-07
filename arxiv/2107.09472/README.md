# Verified Functional Programming of an Abstract Interpreter (`arXiv:2107.09472`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Verified Functional Programming of an Abstract Interpreter*
- **Author(s)**: Lucas Franceschino, David Pichardie, Jean-Pierre Talpin
- **Copyright**: Copyright © 2021 Lucas Franceschino, David Pichardie, Jean-Pierre Talpin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09472 (`arXiv:2107.09472v2`); DOI: https://doi.org/10.1007/978-3-030-88806-0_6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the complete abstract interpreter for the imperative language IMP
presented in `arXiv:2107.09472` (*Verified Functional Programming of an Abstract Interpreter*,
Sections 2–8, `main.tex:323–1562`), proved unconditionally under standard Lean axioms. Every
typeclass, concrete/abstract semantics, forward and backward interval transfer function,
threshold widening operator, weakly-relational abstract memory, terminating pre-/post-fixpoint
iterator, and statement soundness theorem from the paper is formalized inside
`namespace Papers.arxiv_2107_09472`, reusing canonical Mathlib carriers (`NonemptyInterval`,
`Interval`, `WithBot`, `Set.image2`, and `Relation.ReflTransGen`).

## Modules & Main Results

All declarations live in `namespace Papers.arxiv_2107_09472` and are exported via
`Papers/arxiv_2107_09472.lean`.

| Paper section (`main.tex`) | Module | Key Lean definitions & soundness theorems |
| :--- | :--- | :--- |
| §2–§3 IMP Syntax & Operational Semantics (`main.tex:323–508`, `842–844`, `889–897`, `947–948`, `1530–1532`) | `Language.lean` | `IntM`, `IntM.nAdd`/`nSub`/`nMul`/`eqM`/`ltM`/`andM`/`orM`, `IntM.addOverflows_iff`, `IntM.mulOverflows_iff`, `VarName`, `Mem`, `BinOp`, `Expr`, `Stmt`, `liftBinOp` (`Set.image2`), `concreteBinOp`, `liftOp`, `osemExpr`, `osemStmt` (`Relation.ReflTransGen`), `lemma_inv`, `stable_on_closure` |
| §4, §6, §7–§8 Abstract Domains & Fixpoint Iterators (`main.tex:509–711`, `1101–1224`, `1420–1444`, `1557–1561`) | `AbstractDomain.lean` | `OrderMeasure`, `AbsLattice`, `Adom`, `Adom.top_lemma`/`bot_lemma`/`meet_lemma`/`join_lemma`, `IsSoundBackwardOp`, `NumAdom`, `MemAdom`, `prefixpoint` (`prefixpoint_le`, `prefixpoint_fix`, `prefixpoint_rel`), `postfixpoint` (`postfixpoint_le`, `postfixpoint_fix`) |
| §5 & §6.1.1 Interval Abstract Domain (`main.tex:712–1100`, `1178–1190`) | `Intervals.lean` | `Itv'` (`NonemptyInterval`), `Itv` (`Interval`), `mkItv`, `itvCard`, `itvMeasure`, `instAbsLatticeItv`, `thresholds`, `widenBoundR`/`widenBoundL`, `itvWiden`, `instAdomItv`, `itvAdd_sound`, `itvInv_sound`, `itvSub_sound`, `lemma_min`, `lemma_mul`, `itvMul_sound`, `itvAsBool`, `itvEq_sound`, `itvLt_sound`, `itvAnd_sound`, `itvOr_sound`, `itvDiff_sound`, `backwardAdd_sound`, `backwardSub_sound`, `backwardMul_sound`, `backwardEq_sound`, `backwardAnd_sound`, `backwardOr_sound`, `backwardLt_sound`, `backwardLt_worked_example`, `instNumAdomItv` |
| §7 Weakly-Relational Abstract Memory (`main.tex:1225–1478`) | `AbstractMemory.lean` | `AMem` (`WithBot`), `memFold`, `memMapI`/`memMap1`/`memMap2`, `amemUpdate`, `amemGet`, `instAbsLatticeAMem`, `instAdomAMem`, `asemExpr` (`asemExpr_sound`), `backwardAsem` (`backwardAsem_le`, `backwardAsem_sound`), `backwardAsemFp` (`backwardAsemFp_le`, `backwardAsemFp_fix`, `backwardAsemFp_sound`), `instMemAdomAMem` |
| §8 Statement Abstract Interpretation (`main.tex:1479–1562`) | `StatementInterpreter.lean` | `asemStmt` (`asemStmt_sound`), `intervalAsemStmt` (`intervalAsemStmt_sound`), `asemStmt_loop_nonvacuity`, `asemStmt_choice_precision_witness` |

### Reused Upstream Carriers

- `Mathlib.Order.Interval.Basic`: `NonemptyInterval` (`Itv'`) and `Interval` (`Itv`) with lattice,
  bounded order, and `SetLike` concretization laws (`Interval.coe_inf`, `Interval.coe_subset_coe`).
- `Mathlib.Order.WithBot`: `WithBot` for `AMem`.
- `Mathlib.Logic.Relation`: `Relation.ReflTransGen` for loop semantics (`osemStmt .loop`) and
  `stable_on_closure`.
- `Mathlib.Data.Set.Image`: `Set.image2` for `liftBinOp`.

## Formalization Notes

- **Bounded machine integers (`IntM M`, `main.tex:360–369`)**: The paper leaves the concrete
  definition of `int_m` abstract, noting that `int_m` is a bounded subset of `int` with wrapping
  `+`, `-`, `*` where `max_int_m + 1 = min_int_m`. Its exact overflow predicates `add_overflows`
  (`main.tex:842–844`), `mul_overflows` (`main.tex:947–948`), and exact interval negation
  `itv_inv` (`main.tex:911–912`) hold on symmetric bounds `[-M, M]` (`min_int_m = -M`,
  `max_int_m = M`) with modulo-`(2M + 1)` wrapping arithmetic. We parametrize the entire
  development over any `(M : ℕ)` (with `[NeZero M]` where `1` is required, i.e., `M ≥ 1`),
  generalizing every symmetric signed machine-integer width, with `sizeIntM M = 2 * M + 2`
  strictly bounding `itvCard` as required by `OrderMeasure.rank_lt_max` (`main.tex:1422`).
- **Loop fixpoint argument (`main.tex:1547–1548`)**: In the `Loop body` branch of `asem_stmt`,
  the typeset listing omits the trailing initial-state argument `m#0` to `postfixpoint`, which
  takes four arguments in its definition at `main.tex:1557–1561`. `asemStmt` passes `m0` as the
  starting abstract memory, matching the type signature and soundness proof.
- **Worked `backward_lt` prose illustration (`main.tex:1056–1079`)**: In the explanatory sentence
  at `main.tex:1077`, `[6; 16]` is written where the subtracted interval `y - 1` for `y = [5; 15]`
  is `[4; 14]`; the implementation itself (`main.tex:1096–1097`) uses `itv_sub y (beta 1)` and
  produces the exact stated refinement `([5, M], [5, 15])`, proved for all `M ≥ 15` in
  `backwardLt_worked_example`.
