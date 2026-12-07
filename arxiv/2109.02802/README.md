# Implementing Security Protocol Monitors (`arXiv:2109.02802`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Implementing Security Protocol Monitors* by Yannick Chevalier and Michaël Rusinowitch (`arXiv:2109.02802`, SCSS 2021 / EPTCS 342.3). All definitions, propositions, theorems, monitor synthesis results, and concrete protocol case studies from `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2109_02802`.

## Source & Attribution

- **Title**: *Implementing Security Protocol Monitors*
- **Author(s)**: Yannick Chevalier, Michaël Rusinowitch
- **Copyright**: Copyright © 2021 Yannick Chevalier, Michaël Rusinowitch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02802 (`arXiv:2109.02802v1`); DOI: https://doi.org/10.4204/EPTCS.342.3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

Exported via the umbrella module [`Papers/arxiv_2109_02802.lean`](Papers/arxiv_2109_02802/):

| Module | Scope |
| :--- | :--- |
| [`DeductionSystem.lean`](Papers/arxiv_2109_02802/DeductionSystem.lean) | Section 2.1: deduction systems `D = (E, F, F_p)`, contexts, equational theories `=_{E}`, test systems (Definition 1), public-key system (Example 1), nonce extension `D ∪ N` (Example 4) |
| [`ActiveFrame.lean`](Papers/arxiv_2109_02802/ActiveFrame.lean) | Section 2.2: polarized traces, `input`/`output`/`negOutput`, trace equivalence, active frames, evaluation, input-based normalization, implementations, executions, executable traces (Definitions 2–5) |
| [`Compilation.lean`](Papers/arxiv_2109_02802/Compilation.lean) | Sections 2.3–2.4: reachability algorithms, trace refinement `Λ' ≤ Λ`, prudent implementations, finite basis property (Definitions 6–9), **Theorem 1** (`theo:executable`), **Theorem 2** (`th:main`) |
| [`ProtocolMonitor.lean`](Papers/arxiv_2109_02802/ProtocolMonitor.lean) | Sections 2.5, 3, 3.1–3.2: protocols, implementations, executions, monitors, execution logs, attack definitions & presentations (Definitions 10–16), **Proposition 1** (`prop:unique:input`), **Proposition 2** (`prop:unique:execution:log`), monitor synthesis |
| [`StaticEquivalence.lean`](Papers/arxiv_2109_02802/StaticEquivalence.lean) | Appendix A & Section 3.1: frames & static equivalence (Definition 17), trace-to-frame reduction, decidability transfer, and **Theorem 3** (`theo:decidability`) via multi-tape Turing machine polynomial-time reduction |
| [`NspkExample.lean`](Papers/arxiv_2109_02802/NspkExample.lean) | Examples 2, 5, 6 (`ex:active:frame`, `ex:frame:application`) and Section 2.4 prudence analysis on the Needham–Schroeder Public-Key initiator role |
| [`IsoExample.lean`](Papers/arxiv_2109_02802/IsoExample.lean) | Constructive `ReachabilityAlgorithm` and `FiniteBasisProperty` for the free 4-ary hash system; end-to-end Section 4 ISO/IEC 9797-1 Manual Authentication Mechanism 7a witness for Theorems 1–3, Propositions 1–2, and Monitor Synthesis |

## Correspondence with Source Paper

All declarations live in `namespace Papers.arxiv_2109_02802`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2.1, Deduction systems (`L295–357`) | `DeductionSystem`, `DeductionSystem.Context`, `DeductionSystem.evalContext`, `DeductionSystem.EqRel` |
| Example 1, Public key cryptography (`ex:pubkey`, `L358–373`) | `pubKeySystem`, `pubKeySystem_dec_enc`, `pubKeySystem_inv_not_public` |
| Example 4, Nonce generation (`ex:nonces`, `L407–427`) | `nonceSystem`, `DeductionSystem.withNonces`, `DeductionSystem.withNoncesContextEquiv`, `DeductionSystem.eqRel_withNonces_iff` |
| Definition 1, Test systems (`def:unification`, `L457–468`) | `DeductionSystem.TestSystem`, `DeductionSystem.SatisfiesTestSystem` |
| Definition 2, Trace (`def:trace`, `L477–514`) | `Polarity`, `LabeledMsg`, `Trace`, `Trace.IsPositive`, `Trace.IsNegative`, `Trace.input`, `Trace.output`, `Trace.negOutput`, `Trace.Equiv` |
| Definition 3, Active frame (`def:active:frame`, `L521–541`) | `ActiveFrame`, `ActiveFrame.IsInputBased`, `ActiveFrame.toInputBased`, `ActiveFrame.toInputBased_isInputBased` |
| Example 5, NSPK active frame (`ex:active:frame`, `L542–555`) | `nspkSystem`, `nspkActiveFrameA`, `nspkCheckedActiveFrameA` |
| Definition 4, Evaluation (`def:evaluation`, `L564–588`) | `ActiveFrame.Accepts`, `ActiveFrame.eval`, `ActiveFrame.toInputBased_accepts_iff`, `ActiveFrame.toInputBased_eval` |
| Example 6, NSPK frame application (`ex:frame:application`, `L589–615`) | `nspkTraceA`, `nspkActiveFrameA_implements_nspkTraceA` |
| Definition 5, Implementation & executability (`def:implementation`, `L624–632`) | `ActiveFrame.IsImplementation`, `ActiveFrame.IsExecution`, `DeductionSystem.IsExecutable` |
| Definition 6, Reachability algorithm (`L647–654`) | `DeductionSystem.ReachabilityAlgorithm` |
| **Theorem 1** (`theo:executable`, `L661–665`) | `DeductionSystem.computeImplementation`, `DeductionSystem.computeImplementation_isSome_iff`, `DeductionSystem.computeImplementation_spec`, `DeductionSystem.decidableIsExecutable` |
| Section 2.4, NSPK non-prudence (`L671–700`) | `nspkTamperedInput`, `nspkActiveFrameA_not_prudent`, `nspkCheckedActiveFrameA_implements_and_rejects` |
| Definition 7, Trace refinement (`def:refinement`, `L706–727`) | `DeductionSystem.Refines`, `DeductionSystem.RefinementEquiv` |
| Definition 8, Prudent implementation (`def:eq:prudent`, `L757–763`) | `ActiveFrame.IsPrudentImplementation` |
| Definition 9, Finite basis property (`def:acceptable`, `L770–790`) | `DeductionSystem.eqPairs`, `DeductionSystem.FiniteBasisProperty` |
| **Theorem 2** (`th:main`, `L809–814`) | `DeductionSystem.computePrudentImplementation`, `DeductionSystem.computePrudentImplementation_isSome_iff`, `DeductionSystem.computePrudentImplementation_spec`, `DeductionSystem.prudentImplementationOfExecutable`, `DeductionSystem.exists_prudentImplementation_of_executable` |
| Definition 10, Protocol (`def:protocol`, `L835–848`) | `Protocol`, `Protocol.IsExecutable` |
| Definition 11, Protocol implementation (`def:protocol:implementation`, `L856–868`) | `ProtocolImplementation`, `ProtocolImplementation.IsImplOf`, `ProtocolImplementation.IsPrudentImplOf` |
| Definition 12, Protocol execution (`def:protocol:execution`, `L870–885`) | `ProtocolExecution`, `ProtocolExecution.IsExecutionOf`, `ProtocolExecution.IsHonest`, `ProtocolExecution.honestParticipants`, `ProtocolExecution.toHonest` |
| Definition 13, Protocol monitor (`def:protocol:monitor`, `L910–916`) | `Protocol.IsMonitorFor` |
| **Proposition 1** (`prop:unique:input`, `L934–970`) | `monitor_frame_accepts_of_prudent`, `monitor_eval_refines` |
| Definition 14, Execution log (`def:log:execution`, `L983–996`) | `IsExecutionLog`, `executionLog`, `isExecutionLog_executionLog` |
| **Proposition 2** (`prop:unique:execution:log`, `L998–1023`) | `executionLog_exists_unique`, `executionLog_equiv_of_impls` |
| Definition 15, Attack definition (`def:attack:definition`, `L1044–1056`) | `AttackDefinition`, `AttackDefinition.IsAttackOn` |
| Definition 16, Attack presentation & detectability (`def:attack:presentation`, `L1063–1099`) | `attackPresentation`, `DeductionSystem.IsDetectable`, `DeductionSystem.AttackDetectabilitySet`, `attackPresentation_detectable_iff_of_impls` |
| **Theorem 3** (`theo:decidability`, `L1103–1119` & Appendix A `L1447–1572`) | `refinementEquiv_withNonces_iff_staticallyEquivalent`, `mem_attackDetectabilityNoNonceSet_iff_not_mem_staticEquivalenceSet`, `attackDetectability_withNonces_noNonce_iff`, `decidableAttackDetectabilityOfStaticEquivalence`, `computableInPolyTime_attackToFramePair`, `attackDetectability_polyTimeReducible_compl_staticEquivalence`, `not_attackDetectability_polyTimeReducible_staticEquivalence`, `attackDetectability_mem_P_of_staticEquivalence_mem_P` |
| Section 3.2, Monitor synthesis (`subsec:monitor:synthesis`, `L1121–1153`) | `monitor_synthesis_distinguishing_test` |
| Section 4, ISO/IEC 9797-1 case study (`sec:distributed:implementation`, `L1182–1262`) | `isoHashSystem`, `isoHashReachability`, `isoHashFiniteBasis`, `isoProtocol`, `isoProtocolImpl`, `isoMonitor`, `isoMonitorImpl`, `isoAttackDef`, `isoAttackPresentation_eq`, `isoAttack_detectable`, `isoAttack_monitor_synthesis_witness`, `isoAttack_not_staticallyEquivalent_and_withNonces_detectable` |
| Definition 17, Frames & static equivalence (Appendix A, `L1468–1512`) | `Frame`, `Frame.evalWithSub`, `DeductionSystem.StaticallyEquivalent`, `DeductionSystem.StaticEquivalenceSet` |

## Upstream Library Reuse

- **Mathlib**: `FirstOrder.Language`, `FirstOrder.Language.Term`, `Term.subst`, `Term.relabel`, `Term.varFinset`, `Language.withConstants`, `Term.constantsVarsEquiv`, `Term.listEncode`, `Term.encoding`, `Finset.sort`.
- **TauCeti**: `TauCeti.ModelTheory.Syntax`, `TauCeti.ModelTheory.Term.Symbols`, `TauCeti.ModelTheory.Term.Substitution` (`LHom.onTerm_relabel`, `LHom.onTerm_subst`, `LHom.onTerm_injective`).
- **Cslib / CslibFrontier**: `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.P`, `Cslib.Complexity.compl_mem_P`, `Turing.MultiTapeTM.ComputableInPolyTime`, and polynomial-time binary list/pair/option/bool encodings (`encPair`, `encList`, `encOption`, `encBool`).

## Scope and Design Notes

- **Output polarity convention (`main.tex:503` vs `1252–1253`)**: In Definition 2 (`main.tex:503`), `output(Λ)` is printed with flipped polarities (`?`), whereas execution logs and Section 3.2/4 (`main.tex:1252–1253`) treat execution logs as positive (`!`) traces so that refinement and monitor synthesis apply directly. We define `Trace.output` as the positive output trace (and also provide `Trace.negOutput` together with `Trace.map_msg_negOutput` verifying identical message sequences).
- **Theorem 3 complexity formulation (`main.tex:1103–1119`, `1515–1572`)**: For `N`-free traces `(s, s')` over a deduction system `D` extended with infinitely many public nonces `N`, `s` and `s'` are refinement-equivalent in `D ∪ N` iff they have matching polarities and their associated frames `φ_s, φ_{s'}` are statically equivalent in `D`. Consequently, `AttackDetectability_{D ∪ N}` (negation of refinement equivalence) polynomial-time Karp-reduces to the complement of `StaticEquivalence_D` (`attackDetectability_polyTimeReducible_compl_staticEquivalence`), and its complement polynomial-time Karp-reduces to `StaticEquivalence_D` (`not_attackDetectability_polyTimeReducible_staticEquivalence`). Since `P` is closed under complement (`Cslib.Complexity.compl_mem_P`), `StaticEquivalence_D ∈ P` implies `AttackDetectability_{D ∪ N} ∈ P` (`attackDetectability_mem_P_of_staticEquivalence_mem_P`), and decidability transfers in full universe polymorphism (`decidableAttackDetectabilityOfStaticEquivalence`).
- **Section 4 ISO/IEC 9797-1 role trace (`main.tex:1213, 1236, 1252–1253`)**: Following the explicit monitor role trace `tr_M(A)` in `main.tex:1236`, both hash terms in `isoTraceA` take `A` in their first argument (`h(A, D, k_A, R)` and `h(A, D, k_B, R)`), so the reflection substitution `k_B ↦ k_A` yields an execution accepted even by the Theorem 2 prudent implementation `isoProtocolImpl`, whose attack presentation is `([!h(A,D,k_A,R), !h(A,D,k_A,R)], [!h(A,D,k_A,R), !h(A,D,k_B,R)])` distinguished by `x_1 =? x_2`.
