# Towards Substructural Property-Based Testing (`arXiv:2108.01610`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Towards Substructural Property-Based Testing*
- **Author(s)**: Marco Mantovani, Alberto Momigliano
- **Copyright**: Copyright © 2021 Marco Mantovani, Alberto Momigliano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01610 (`arXiv:2108.01610v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the proof-theoretic and programming-language results of Marco Mantovani and Alberto Momigliano, *Towards Substructural Property-Based Testing* (`arXiv:2108.01610`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2108_01610` and are exported via `Papers/arxiv_2108_01610.lean`. Upstream carriers reused include `Mathlib.Data.Finmap`, `Mathlib.Logic.Relation`, `Mathlib.Data.Multiset.*`, `Mathlib.Basic.NNReal.Defs`, `Cslib.Logics.Propositional.Defs`, `Cslib.Logics.Propositional.NaturalDeduction.Basic`, and `Cslib.Foundations.Semantics.LTS.Basic`.

### Scope

Every formalizable mathematical definition, inference system, encoding, adequacy theorem, refutation, and meta-theoretic claim in the compiled source `main.tex` is formalized. Two non-formalizable parts of the paper are outside scope:

- The stack-machine compiler and TAL type system mentioned briefly at `main.tex:1015–1021`, whose definitions are deferred to an external repository rather than stated in `main.tex`.
- The empirical SWI-Prolog timing plots and bounded-search benchmark tables in Section 3.2 (`main.tex:1034–1576`, Figures 3–5), except for the mathematical mutation properties (notably **M3** preserving all five IMP properties at `main.tex:1444–1447` and the concrete model-based testing counterexamples for **M3**, **M7**, **M8**, and **M9**), which are formally proved.

## Modules and Main Results

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2108_01610/Lolli.lean` | §2.1, Fig. 2 (`L477–618`) | `Goal`, `Clause`, `IOContext`, `ContextDiff`, `UniformProof`, `IOProof`, `ioProof_iff_uniformProof`, `uniformProof_with_comm`, `io_literal_unsound_counterexample` |
| `Papers/arxiv_2108_01610/FPC.lean` | §2, Fig. 2 (`L411–744`) | `Experts`, `FPCProof`, `fpcProof_sound_io`, `heightExperts`, `ioProof_iff_exists_height`, `sizeExperts`, `fpcProof_size_le`, `fpcProof_size_shift`, `ioProof_iff_exists_size_of_withFree`, `sizeExperts_with_unequal_branches_impossible`, `distExperts`, `fpcProof_dist_iff_of_pos`, `pairExperts`, `fpcProof_pair_fst`, `fpcProof_pair_snd`, `fpcProof_pair_of_pos_dist`, `CertExpr`, `pbt_counterexample_refutes` |
| `Papers/arxiv_2108_01610/Dyckhoff.lean` | §1.1, Fig. 1, §2.1 (`L316–401, L721–742`) | `ImpForm`, `LJF`, `ljf_sound_ipl`, `decideLJF`, `decideLJF_iff`, `instDecidableLJF`, `pvProgram`, `pv_adequate`, `pv_adequate_io`, `pvbProgram`, `counterexampleForm`, `pv_counterexampleForm`, `not_pvb_counterexampleForm`, `not_pv_implies_pvb`, `dyckhoff_pbt_refutation` |
| `Papers/arxiv_2108_01610/Imp.lean` | §3 (`L756–832, L913–917, L959, L985–1012`) | `Expr`, `Val`, `Ty`, `Cmd`, `State`, `TyEnv`, `Eval`, `BigStep`, `SmallStep`, `SmallStepStar`, `impLTS`, `instDeterministicImpLTS`, `subject_reduction_eval` (**srv**), `bigStep_det` (**dtx**), `state_preservation_bigStep` (**srx**), `smallStep_progress` (**pr**), `eq_literal_counterexample`, `bigStep_smallStep_eq` (**eq**), `bigStep_iff_smallStepStar` |
| `Papers/arxiv_2108_01610/ImpEncoding.lean` | §3.1 (`L833–984`) | `ImpAtom`, `encodeState`, `impCpsProgram`, `cps_eval_adequate_gen`, `cps_eval_adequate`, `cps_ceval_adequate_gen`, `cps_collect_adequate`, `cps_main_adequate`, `cps_eval_literal_inadequate`, `impAddProgram`, `additive_eval_adequate`, `additive_eval_literal_inadequate` |
| `Papers/arxiv_2108_01610/Mutations.lean` | §3.2, App. A (`L1441–1576, L1667–1677`) | `EvalM3`, `BigStepM3`, `SmallStepM3`, `bigStepM3_to_smallStepStarM3`, `m3_srv`, `m3_dtx`, `m3_srx`, `m3_pr`, `m3_eq`, `m3_mbt_killed`, `BigStepM7`, `m7_l_to_c`, `m7_c_to_l_killed`, `m8_type_c_to_l_killed`, `m9_type_c_to_l_killed` |

## Formalization Notes

Four minor statement discrepancies in compiled `main.tex` (`arXiv:2108.01610`) were identified during formalization. Each literal formulation is accompanied by a compiling counterexample theorem under standard Lean axioms together with the sharp repaired formulation and complete downstream proofs:

1. **Intuitionistic initial rule `init!` output context (`main.tex:531`, Figure 2).**
   The printed rule writes $\Xi : \Delta_I, {!}A \setminus \Delta_O, {!}A \vdash A$ with an unconstrained output context $\Delta_O$, whereas the prose (`main.tex:605–608`) specifies that ${!}A$ is not consumed and no linear resources may be discarded ($\Delta_I \setminus \Delta_I$). Under the literal rule (`IOProofLiteral`), `Papers.arxiv_2108_01610.io_literal_unsound_counterexample` proves that for distinct atoms $a \neq b$ and the empty program, $[{!}a, b] \setminus [{!}a, \square] \vdash a$ is derivable even though $\{a\}; \{b\} \not\Rightarrow a$ in uniform provability. Replacing $\Delta_O$ by $\Delta_I$ (`IOProof.initBang`, `FPCProof.initBang`) restores full Hodas–Miller soundness and completeness (`Papers.arxiv_2108_01610.ioProof_iff_uniformProof`).

2. **CPS `eval` addition clause continuation placement (`main.tex:927`, Section 3.1).**
   The displayed Lolli clause places the continuation `K` inside the exponential modality (`bang(sum(V1,V2,V,K))`). Because `${!}G` requires an empty linear context (`main.tex:511–512, 605–607`), any non-empty state $\sigma$ blocks provability even for `K = ⊤`. `Papers.arxiv_2108_01610.cps_eval_literal_inadequate` exhibits the counterexample $\sigma = \{0 \mapsto \mathrm{vi}(0)\}$ and $m = 1 + 2$: $\sigma \vdash 1 + 2 \Downarrow 3$ holds, yet $\ulcorner \sigma \urcorner \not\Rightarrow \mathtt{eval}(1 + 2, \mathrm{vi}(3), \top)$ under `impCpsLiteralProgram`. Moving `K` outside `bang` via tensor (`bang(sum(V1,V2,V)) x K` in `impCpsProgram`) makes both generalized and top-level CPS adequacy hold (`Papers.arxiv_2108_01610.cps_eval_adequate_gen`, `Papers.arxiv_2108_01610.cps_eval_adequate`).

3. **Additive `ev` addition clause resource disposal (`main.tex:952`, Section 3.1).**
   The displayed additive clause writes `ev(E1,vi(V1)) & ev(E2,vi(V2)) & bang(sum(V1,V2,V))`. Because additive conjunction `&` duplicates the full linear state $\ulcorner \sigma \urcorner$ into all conjuncts, the bare `bang(sum(V1,V2,V))` conjunct fails on every non-empty state. `Papers.arxiv_2108_01610.additive_eval_literal_inadequate` proves this on $\sigma = \{0 \mapsto \mathrm{vi}(0)\}$ and $m = 1 + 2$. Tensoring the banged pure check with `erase` (`bang(sum(V1,V2,V)) x erase` in `impAddProgram`) restores full additive adequacy (`Papers.arxiv_2108_01610.additive_eval_adequate`).

4. **Property **eq** initial state of small-step execution (`main.tex:1010`, Section 3.1).**
   The printed statement writes $(\sigma, c) \Downarrow \sigma_1 \longrightarrow (c, \sigma_1) \leadsto^* (\mathtt{skip}, \sigma_2) \longrightarrow \sigma_1 \approx \sigma_2$, launching small-step execution from the post-state $\sigma_1$ instead of the initial state $\sigma$. `Papers.arxiv_2108_01610.eq_literal_counterexample` refutes this literal statement on the well-typed command $x := x + 1$ and well-typed state $\sigma = \{x \mapsto 0\}$, yielding $\sigma_1 = \{x \mapsto 1\}$ and $\sigma_2 = \{x \mapsto 2\}$ with $\sigma_1 \not\approx \sigma_2$. Starting small-step execution from $\sigma$ gives both the repaired **eq** property (`Papers.arxiv_2108_01610.bigStep_smallStep_eq`) and full equivalence (`Papers.arxiv_2108_01610.bigStep_iff_smallStepStar`).
