# Ackermann's Function in Iterative Form: A Proof Assistant Experiment (`arXiv:2104.11157`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Lawrence C. Paulson's paper proving the
termination of an iterative stack-based term rewriting system for Ackermann's function and its
equivalence to the classical recursive definition.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Ackermann's Function in Iterative Form: A Proof Assistant Experiment*
- **Author**: Lawrence C. Paulson
- **Copyright**: Copyright © 2021 Lawrence C. Paulson (retained under the Creative Commons license
  below).
- **Source**: <https://arxiv.org/abs/2104.11157> (`arXiv:2104.11157v2`, LaTeX source
  `Ack.tex`); published in *Bulletin of Symbolic Logic*, Vol. 27,
  Issue 4, December 2021, pp. 426–435, DOI: `10.1017/bsl.2021.47`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source material is licensed without warranties of any kind
  (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including `Papers/arxiv_2104_11157.lean`,
  the modules under `Papers/arxiv_2104_11157/`, and this `README.md`) is an
  AI-generated formalization adapted from the source preprint, translating and formalizing the
  mathematical definitions, lemmas, theorems, and proofs into Lean 4. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Scope & Canonical Carriers

- **Canonical library reuse**: Reuses Mathlib's recursive Ackermann function `ack`
  (`Mathlib.Computability.Ackermann`) and the abstract reduction system framework
  (`Relation.IsDeterministic`, `Relation.IsConfluent`, `Relation.IsNormalForm`,
  `Relation.HasNormalForm`, `Relation.NStep`, `Relation.IsNormalizingAt`,
  `Relation.IsTerminating`, `Relation.wellFoundedPart`) from
  `PaperLib.Logic.ProofTheory.{Rewriting,AbstractRewriting}`.
- **Paper-specific declarations (`namespace Papers.arxiv_2104_11157`)**: Formalizes every
  mathematical definition, example, lemma, and theorem in `Ack.tex`:
  - Section 1–2: recursive `ack`, non-existence of a total solution to $f(m, n) = f(n, m) + 1$
    (`no_total_swap_succ`), and the everywhere-undefined example $U(x) = U(x) + 1$ via its
    inductive graph $G_U$ (`UndefGraph`), domain $D_U$ (`UndefDom`), and choice function `undefFun`.
  - Section 3: anchored head-only list rewrite system `AckStep`, determinism, confluence,
    normal-form uniqueness, the 44-step `Relation.NStep` execution trace for $A(2, 3) = 9$, exact
    equivalence between head-only `AckStep` and interior rewriting with the explicit anchor symbol
    $\Box$ (`AckBoxStep`), and non-termination of unanchored interior rewriting
    (`AckStepUnanchored`) via the 3-step cycle `[1, 1] → [0, 1, 0] → [0, 2] → [1, 1]`.
  - Section 4–5: custom induction `ack_induct`, inductive termination domain `AckloopDom` and its
    equivalence with `Relation.IsNormalizingAt AckStep`, domain-lifting lemma `ackloopDom_longer`,
    totality via both length induction (`ackloopDom_of_length`) and stack-folding induction
    (`ackloopDom` via `acklist_induct`), strong termination `ackStep_isTerminating`, total
    iterative function `ackloop` defined by well-founded recursion with its five unconditional
    recursion equations and inductive graph `AckloopGraph`, equivalence `ackloop L = acklist L`,
    main theorem `ack m n = ackloop [n, m]`, and multi-step correspondence `[n, m] →* [ack m n]`.

## Module Structure

Umbrella module: [`Papers/arxiv_2104_11157.lean`](Papers/arxiv_2104_11157/)
(`'Papers.arxiv_2104_11157'`; all paper declarations live in `namespace Papers.arxiv_2104_11157`).

| Module | Source section (`Ack.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2104_11157/Defs.lean) | Sections 2–5 (definitions) | `UndefGraph`, `UndefDom`, `undefFun`, `AckStep`, `AckSymbol`, `encodeAckList`, `AckBoxStep`, `AckStepUnanchored`, `AckloopDom`, `AckloopGraph`, `acklist` |
| [`RewriteSystem.lean`](Papers/arxiv_2104_11157/RewriteSystem.lean) | Sections 2–3 | `no_total_swap_succ`, `undefGraph_set_eq_empty`, `undefDom_set_eq_empty`, `undefFun_eval`, `undef_eval_vacuous`, `ackStep_isDeterministic`, `ackStep_isConfluent`, `exists_ackStep_iff`, `ackStep_isNormalForm_iff`, `ackStep_normalForm_unique`, `ackStep_nStep_three_two_eq_nine`, `ackStep_reflTransGen_three_two`, `ackBoxStep_encodeList_iff`, `ackBoxStep_reflTransGen_encodeList_iff`, `ackStepUnanchored_iff_append`, `ackStepUnanchored_cycle`, `exists_infinite_ackStepUnanchored`, `not_isTerminating_ackStepUnanchored` |
| [`IterativeAck.lean`](Papers/arxiv_2104_11157/IterativeAck.lean) | Section 3 (line 132), Sections 4–5 | `ack_induct`, `ackloopDom_iff_acc`, `ackloopDom_iff_isNormalizingAt`, `ackloopDom_iff_mem_wellFoundedPart`, `ackloopDom_longer`, `acklist_induct`, `ackloopDom_of_length`, `ackloopDom`, `wellFounded_flip_ackStep`, `ackStep_isTerminating`, `ackloop`, `ackloop_cons_zero`, `ackloop_zero_cons_succ`, `ackloop_succ_cons_succ`, `ackloop_singleton`, `ackloop_nil`, `ackloop_induct`, `AckloopGraph.dom`, `AckloopGraph.unique`, `ackloopGraph_iff`, `ackloop_eq_acklist`, `ack_eq_ackloop`, `ackloop_three_two`, `ackStep_reflTransGen_ack`, `ackStep_reflTransGen_pair`, `ackStep_reflTransGen_ackloop`, `ackStep_reflTransGen_singleton_iff`, `ackStep_reflTransGen_pair_iff` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2104_11157'
```
