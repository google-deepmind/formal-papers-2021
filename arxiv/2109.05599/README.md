# DELP: Dynamic Epistemic Logic for Security Protocols (`arXiv:2109.05599`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *DELP: Dynamic Epistemic Logic for Security Protocols* by Ioana Leuștean and Bogdan Macovei (`arXiv:2109.05599`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero raw axioms.

## Source & Attribution

- **Title**: *DELP: Dynamic Epistemic Logic for Security Protocols*
- **Author(s)**: Ioana Leustean, Bogdan Macovei
- **Copyright**: Copyright © 2021 Ioana Leustean, Bogdan Macovei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05599 (`arXiv:2109.05599v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled definition, lemma, theorem, and observation of `arXiv:2109.05599` is formalized in `namespace Papers.arxiv_2109_05599` under standard Lean axioms:

- **Section 3 (DELP theory)**: Syntax, message deduction, DELP models (Definition 1), restricted models (Definition 2), temporal models (Definition 3), and bisimilarity (Definition 4 via `Cslib.LTS.IsBisimulation`). Three statement discrepancies in the literal Section 3 text are documented with compiling standard-Lean-axioms counterexamples and sharp mathematical resolutions:
  - **Lemma 1 (`main.tex:522-535`)** is refuted under literal Definition 1 (`V(send_i) ⊆ ~_i`), repaired under the reversed inclusion `~_i ⊆ V(send_i), V(recv_i)` (`RepairedDelpModel`), and complemented by the valid converse `K_i φ → [send_i]φ ∧ [recv_i]φ` under literal Definition 1.
  - **Theorem 1 (`main.tex:593-599`)** holds in direction `(ii) → (i)` as literally stated, is refuted in direction `(i) → (ii)` under literal Definition 4 (which omits program Zig/Zag), and holds in both directions `(i) ↔ (ii)` once Definition 4 is extended with atomic program Zig/Zag (`DelpProgramBisimilar`).
  - **Theorem 2 (`main.tex:602-610`)** is refuted universally for every possible satisfaction relation on `ET(M)` because Definition 3 erases `V(send_i)` and `V(recv_i)` (while its epistemic-propositional fragment holds when initial knowledge `ε ∈ Exp(s)` everywhere). To recover the completeness goal at `main.tex:611`, `Completeness.lean` proves full **soundness and finite-model completeness** of the repaired star-free DELP Hilbert calculus (`DelpHilbert`) over finite S5 `RepairedDelpModel`s via Lindenbaum extension and finite filtration.
- **Sections 4–5 (Protocol calculus, BAN rules, and Needham–Schroeder)**: All five protocol verification results (**Lemma 2** `MMSK_is_correct`, **Lemma 3** `JR_is_correct`, **Lemma 4** `secv_imp_knowledge`, **Theorem 3** `A_knows_Kab`, and **Theorem 4** `B_knows_Kab`) are proved in full without Lean `axiom` declarations (encoding the Needham–Schroeder specification as the explicit DELP theory `nsTheory`, matching `main.tex:123`), together with consistency and non-triviality proofs.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2109_05599.lean` | Top-level re-export umbrella |
| `Papers/arxiv_2109_05599/Syntax.lean` | §3.1.1 `DelpMessage`, `MsgDerives`, `MsgEquiv`, `DelpProgram`, `DelpFormula` |
| `Papers/arxiv_2109_05599/Semantics.lean` | §3.1.2–3.1.4 Definition 1 (`DelpModel`), `RepairedDelpModel`, Lemma 1 audit, Definition 2 (`DelpModel.restrict`) |
| `Papers/arxiv_2109_05599/Bisimulation.lean` | §3.1.4 Definition 4 (`IsDelpBisimulation` via `Cslib.LTS.IsBisimulation`), `IsDelpProgramBisimulation`, Theorem 1 audit & repaired invariance |
| `Papers/arxiv_2109_05599/Temporal.lean` | §3.1.4 Definition 3 (`TemporalModel`, `temporalModelOfDelp`), Theorem 2 epistemic fragment & universal refutation |
| `Papers/arxiv_2109_05599/Completeness.lean` | Repaired star-free DELP Hilbert system (`DelpHilbert`), soundness, Lindenbaum lemma, and finite-model completeness via filtration |
| `Papers/arxiv_2109_05599/ProtocolCalculus.lean` | §4.1–4.2 `ProtoMessage`, `ProtoProgram`, `ProtoForm`, `ProtoCtx`, `ProtoProof`, Observations 1–2, consistency |
| `Papers/arxiv_2109_05599/BanRules.lean` | §4.3 BAN translation, Lemma 2 (`mmsk_is_correct`), Lemma 3 (`jr_is_correct`), consistency witnesses |
| `Papers/arxiv_2109_05599/NeedhamSchroeder.lean` | §5 `nsTheory`, Lemma 4 (`secv_imp_knowledge`), Theorem 3 (`a_knows_kab`), Theorem 4 (`b_knows_kab`), consistency & non-triviality |

## Source-to-Lean Correspondence

| Compiled Source Item (`arXiv:2109.05599`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:456-465`) | `DelpModel`, `DelpBaseModel.Satisfies`, `delpModel_nonvacuous` | Faithful |
| Lemma 1 (`main.tex:522-535`) | `lemma1_literal_false`, `delpModel_know_imp_action_mesg`, `lemma1_repaired_sound` | Counterexample + sharp repair (see Formalization Notes) |
| Definition 2 (`main.tex:551-555`) | `DelpModel.restrict` | Faithful |
| Definition 3 (`main.tex:557-568`) | `TemporalModel`, `temporalModelOfDelp`, `TemporalModel.Satisfies` | Faithful |
| Definition 4 (`main.tex:579-591`) | `IsDelpBisimulation`, `DelpBisimilar`, `IsDelpProgramBisimulation` | Faithful (+ repaired variant) |
| Theorem 1 (`main.tex:593-599`) | `theorem1_literal_backward`, `theorem1_literal_forward_false`, `theorem1_repaired_bisimilarity_invariance`, `theorem1_repaired_delpModel_invariance` | Counterexample + sharp repair (see Formalization Notes) |
| Theorem 2 (`main.tex:602-610`) | `theorem2_no_temporal_satisfaction`, `theorem2_no_temporal_satisfaction_repaired`, `theorem2_concrete_false`, `theorem2_epistemic_fragment`, `delpHilbert_sound_and_complete` | Counterexample (see Formalization Notes); completeness proved via filtration |
| Observation 1 (`main.tex:677-679`) | `honestyHypothesisForm`, `ProtoProof.honestyright` | Faithful |
| Observation 2 (`main.tex:680-682`) | `symmetricKeyHypothesisForm` | Faithful |
| Lemma 2 (`main.tex:722-740`) | `mmsk_is_correct`, `mmsk_ban_translation`, `mmsk_consistent_witness` | Faithful |
| Lemma 3 (`main.tex:743-758`) | `jr_is_correct`, `jr_ban_translation`, `jr_consistent_witness` | Faithful |
| Lemma 4 (`main.tex:843-855`) | `secv_imp_knowledge` | Faithful |
| Theorem 3 (`main.tex:858-873`) | `a_knows_kab`, `a_knows_kas`, `a_knows_kab_encrypted_kas` | Faithful |
| Theorem 4 (`main.tex:876-890`) | `b_knows_kab`, `b_knows_kbs`, `ab_know_kab`, `nsTheory_consistent`, `nsTheory_nontrivial` | Faithful |

## Formalization Notes

1. **Lemma 1 (`main.tex:522-535`, `arXiv:2109.05599`) — Inclusion direction in Definition 1 item 5**:
   Definition 1 item 5 (`main.tex:463`) states `V(send_i) ⊆ ~_i` and `V(recv_i) ⊆ ~_i`. Because both `[send_i]` and `K_i` are universal (box) modalities, `V(send_i) ⊆ ~_i` implies the converse `K_i φ → [send_i]φ ∧ [recv_i]φ` (`Papers.arxiv_2109_05599.delpModel_know_imp_action_mesg`), whereas the stated axiom `[send_i]@m ∨ [recv_i]@m → K_i @m` fails on a 2-world finite S5 DELP model with nonempty deduction-closed knowledge sets and equivalence program relations (`Papers.arxiv_2109_05599.lemma1_literal_false`, standing hypotheses witnessed by `Papers.arxiv_2109_05599.delpModel_nonvacuous`). Reversing item 5 to `~_i ⊆ V(send_i)` and `~_i ⊆ V(recv_i)` (`RepairedDelpModel`) validates `[send_i]@m ∨ [recv_i]@m → K_i @m` (`Papers.arxiv_2109_05599.lemma1_repaired_sound`) and the full star-free DELP Hilbert calculus (`Papers.arxiv_2109_05599.delpHilbert_sound`).

2. **Definition 4 & Theorem 1 (`main.tex:579-599`, `arXiv:2109.05599`) — Program Zig/Zag in bisimilarity**:
   Definition 4 (`main.tex:579-591`) checks propositional invariance, observation invariance (`Exp`), and epistemic Zig/Zag for `~_i`, omitting Zig/Zag for the program relations `V(send_i)` and `V(recv_i)`. While modal equivalence implies Definition-4 bisimilarity on all finite S5 DELP models (`Papers.arxiv_2109_05599.theorem1_literal_backward`), Definition-4 bisimilarity does not preserve `[send_i] p` (`Papers.arxiv_2109_05599.theorem1_literal_forward_false` for `DelpModel`, and `Papers.arxiv_2109_05599.theorem1_literal_forward_false_repaired` for `RepairedDelpModel`). Extending Definition 4 with atomic program Zig/Zag (`IsDelpProgramBisimulation`) yields the full biconditional invariance theorem for all DELP formulas including `∪`, `;`, `*` (`Papers.arxiv_2109_05599.theorem1_repaired_bisimilarity_invariance` and `Papers.arxiv_2109_05599.theorem1_repaired_delpModel_invariance`).

3. **Definition 3 & Theorem 2 (`main.tex:557-577, 602-610`, `arXiv:2109.05599`) — Temporal model erasure of program relations**:
   Definition 3 constructs `ET(M) = (H, →, ~', V')` using only `(R, ~, V|_atoms, Exp)` and discards `V(send_i)` and `V(recv_i)`. Two finite S5 DELP models differing only on `V(send_i)` produce identical temporal models (`Papers.arxiv_2109_05599.temporalModelOfDelp_counterexample_eq`) yet disagree on `[send_0] p`, so no satisfaction relation on `ET(M)` can satisfy Theorem 2 (`Papers.arxiv_2109_05599.theorem2_no_temporal_satisfaction`, and likewise under `RepairedDelpModel` in `Papers.arxiv_2109_05599.theorem2_no_temporal_satisfaction_repaired`; the concrete transition semantics also fails even when `V(send_i) = V(recv_i) = ~_i` in `Papers.arxiv_2109_05599.theorem2_concrete_false`, with non-vacuity of the standing hypotheses witnessed by `Papers.arxiv_2109_05599.delpModel_nonvacuous` and `Papers.arxiv_2109_05599.repairedDelpModel_nonvacuous`). On the epistemic-propositional fragment (`IsEpistemicOnly`), the equivalence holds whenever `ε ∈ Exp(s)` at every world `s` (`Papers.arxiv_2109_05599.theorem2_epistemic_fragment`), and fails for `K_0 p` if that condition is dropped (`Papers.arxiv_2109_05599.theorem2_epistemic_needs_initial_knowledge`). The temporal-model reduction proof of DELP completeness (`main.tex:608-611`) is not formalized via `ET(M)` because it depends on Theorem 2; instead, `Completeness.lean` gives a direct Henkin and finite-filtration completeness proof for the repaired star-free DELP system (`Papers.arxiv_2109_05599.delpHilbert_sound_and_complete`).

4. **Sections 4–5 (`main.tex:691-890`, `arXiv:2109.05599`) — Minor typographical adjustments and theory encoding**:
   - In `ProtoProof` (`main.tex:696`), `progrdistr` is listed as `[α](φ → ψ) → ([α]ψ → [α]ψ)` and is formalized as `[α](φ → ψ) → ([α]φ → [α]ψ)` matching `main.tex:487` (similarly `[α ∪ β]φ ↔ [α]φ ∧ [β]φ` repairs `[α]ψ` at `main.tex:489`).
   - The conjunction rules `andIntro`, `andLeft`, and `andRight` invoked in the paper's Lean proofs (`main.tex:736-738, 755-756, 869`) are included explicitly in `ProtoProof`.
   - The four Lean 3 `axiom` declarations `NSinit`, `NS₁AtoS`, `NS₂StoA`, `NS₃AtoB` (`main.tex:790-839`) are formalized without Lean axioms via explicit membership in the DELP theory `nsTheory` (`nsTheory ... ⊆ Γ`), matching `main.tex:123` and verified consistent and non-trivial (`Papers.arxiv_2109_05599.nsTheory_consistent`, `Papers.arxiv_2109_05599.nsTheory_nontrivial`).
