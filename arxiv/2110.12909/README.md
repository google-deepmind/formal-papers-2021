# Formal Verification of the Ethereum 2.0 Beacon Chain (`arXiv:2110.12909`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formal Verification of the Ethereum 2.0 Beacon Chain*
- **Author(s)**: Franck Cassez, Joanne Fuller, Aditya Asgaonkar
- **Copyright**: Copyright © 2021 Franck Cassez, Joanne Fuller, Aditya Asgaonkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12909 (`arXiv:2110.12909v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical models, specifications, invariants, and theorems of
Cassez, Fuller, and Asgaonkar's *Formal Verification of the Ethereum 2.0 Beacon Chain*
(`arXiv:2110.12909`) in Lean 4 under `namespace Papers.arxiv_2110_12909`, proved unconditionally
under standard Lean axioms.

The formalization covers all compiled formal verification results presented in the paper:

1. **Beacon Chain State Transition & Functional Refinement (§3.1–§3.3, `eq-st`, `[S1]`, Listings `algo-state` & `algo-dafny1`)**:
   - Synthesized functional decomposition into `nextSlot`, `forwardStateToSlot`, and `updateBlock`.
   - Checked stepwise reference implementation with explicit `[S1]` defensive error handling
     (failed assertions, `uint64` overflow/underflow, out-of-bounds accesses, signature and state
     root validation) and proved loop termination.
   - All Listing `algo-dafny1` postconditions (`s' = updateBlock (forwardStateToSlot (nextSlot s) b.slot) b`,
     `s'.slot = b.slot`, `latest_block_header.parent_root` equation, `|validators| = |balances|`,
     epoch-attestation invariant preservation, and non-failure of `assert (b.state_root == hash_tree_root(s'))`).
   - Deterministic `Cslib.LTS` trace semantics for `eq-st` (`s_0 →^{b_0} s_1 →^{b_1} ⋯`) with
     multi-step invariant preservation (`Cslib.LTS.MTrInv`) and strict slot monotonicity.
   - `Cslib.DataStructure.StateTransitionSpec.Hoare` specification contract and formal
     `Cslib.DataStructure.Refinement` transferring functional properties to the imperative
     defensive transition machine.
2. **Active Validator Bounds & Array-Out-of-Bounds Analysis (§4.1, Listing `algo-get_att`)**:
   - Ethereum 2.0 Phase 0 swap-or-not validator shuffling (`computeShuffledPerm : Equiv.Perm (Fin n)`),
     balanced floored-division committee slicing, and checked `get_attesting_indices`.
   - Exact three-regime threshold theorem for active validator count $V$ and `MAX1 = 2048`:
     - $V \le 4{,}194{,}304$: $|\mathtt{get\_beacon\_committee}| \le 2048$ for all valid `(slot, index)`,
       ruling out array-out-of-bounds in `get_attesting_indices`.
     - $4{,}194{,}304 < V < 4{,}196{,}352$: at least one valid `(slot, index)` triggers an
       array-out-of-bounds error (`2049 > 2048`), while at least one remains in-bounds (`2048`),
       with exactly $V - 4{,}194{,}304$ oversized committees per epoch.
     - $4{,}196{,}352 \le V$: every valid `(slot, index)` triggers an array-out-of-bounds error.
3. **Block-Tree Well-Formedness, Ancestor Chains & Loop Termination (§3.2 item 2, §4.2)**:
   - Fork-Choice `BlockStore` with `parent?` returning `none` (`null`) at genesis and `some b.parentRoot`
     otherwise, coupled to `ValidBeaconState` and collision-free block hashing.
   - Strong normalization (`Relation.Terminating`) and acyclicity (`Relation.Acyclic`) of the
     parent relation via `Cslib.Foundations.Relation.Termination`, finiteness and strict slot
     decrease of ancestor sets, computable terminating `ancestorList` traversal, total ordering of
     ancestor chains under `<` on slot, unique minimum genesis block with slot `0`, graph-theoretic
     tree structure (`SimpleGraph.IsTree`), and invariant preservation under `state_transition`
     (`onBlock`).
4. **GasperFFG Justification, Finalisation & Accountable Safety (§2.3, §4.3)**:
   - Fixed-validator-set GasperFFG justification, $k$-finalisation ($k \ge 1$, specializing to
     Phase 0's $k = 1$ and $k = 2$ rules), double-vote and surround-vote slashing conditions,
     quorum intersection ($\ge 1/3$ stake), and accountable safety directly over `WellFormedBlockTree`.
5. **Unconditional Non-Degenerate Joint Witnesses**:
   - A constructive collision-free `HashConfig ℕ` via `Encodable`, a concrete 4-validator, 4-block,
     2-epoch, 2-fork execution exercising skipped empty slots, attestations, epoch rotation,
     `SimpleGraph.IsTree`, and fork conflicts, witnesses across all three active-validator regimes,
     and both honest and Byzantine-slashed GasperFFG witnesses.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2110_12909/Defs.lean` | Phase 0 constants, `BeaconState`, `BeaconBlock`, `HashConfig`, `TransitionError`, `ValidBeaconState` |
| `Papers/arxiv_2110_12909/ActiveValidatorBounds.lean` | Swap-or-not `Equiv.Perm`, committee slicing, Listing `algo-get_att`, §4.1 three-regime bounds |
| `Papers/arxiv_2110_12909/StateTransition.lean` | Functional decomposition, Listings `algo-state` & `algo-dafny1`, `Cslib.LTS`, `Hoare`, `Refinement` |
| `Papers/arxiv_2110_12909/BlockTree.lean` | `BlockStore`, `WellFormedBlockTree`, `Relation.Terminating`, total chain order, `SimpleGraph.IsTree`, `onBlock` |
| `Papers/arxiv_2110_12909/JustificationFinalization.lean` | GasperFFG justification, `KFinalized`, quorum intersection, accountable safety over `BlockStore` |
| `Papers/arxiv_2110_12909/Witnesses.lean` | Constructive `HashConfig ℕ` and unconditional non-degenerate joint witnesses |
| `Papers/arxiv_2110_12909.lean` | Top-level public re-export module |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2110_12909.*`) |
| :--- | :--- |
| §2.3 `[S1]` (`main.tex:459, 576-589`) | `TransitionError`, `stateTransitionChecked`, `stateTransitionDefensive` |
| §3.1 `eq-st` (`main.tex:534`) | `beaconLTS`, `beaconLTS_deterministic`, `beaconLTS_mtrInv_valid`, `beaconLTS_mtr_slot_mono` |
| §3.1 Listing `algo-state` (`main.tex:550-567`) | `stateTransitionChecked`, `processSlotsChecked`, `processBlockChecked` |
| §3.2 item 1 (`main.tex:660`) | `PendingAttestation`, `HashConfig`, `HashConfig.hashBlock_injective` |
| §3.2 item 2 (`main.tex:669-672`) | `WellFormedBlockTree`, `transGen_parentRel_slot_lt`, `strictAncestors_finite`, `genesis_mem_ancestorChain`, `toSimpleGraph_isTree` |
| §3.2 item 3 & §3.3 (`main.tex:673, 734-737`) | `nextSlot`, `forwardStateToSlot`, `updateBlock`, `stateTransitionSpecFn`, `beaconImplRefinesFunc` |
| §3.3 Listing `algo-dafny1` (`main.tex:700-730`) | `IsValidBlock`, `stateTransitionChecked_ok`, `stateTransition_slot_eq`, `stateTransition_parentRoot_eq`, `stateTransition_validators_balances_eq`, `stateTransition_preserves_valid`, `stateTransition_stateRoot_eq`, `beaconStateTransition_hoare` |
| §4.1 Listing `algo-get_att` (`main.tex:937-951`) | `computeShuffledPerm`, `getBeaconCommittee`, `getAttestingIndicesChecked` |
| §4.1 Regime 1: $V \le 4{,}194{,}304$ (`main.tex:957-960`) | `committeeLength_le_max_of_le`, `getAttestingIndices_no_oob_of_le` |
| §4.1 Regime 2: $4{,}194{,}304 < V < 4{,}196{,}352$ (`main.tex:961-962`) | `exists_committeeLength_gt_max_of_between`, `exists_mainnet_committeeSliceLength_le_max_of_between`, `card_oversized_committees_of_between`, `getAttestingIndices_exists_oob_of_between` |
| §4.1 Regime 3: $4{,}196{,}352 \le V$ (`main.tex:963-965`) | `committeeLength_gt_max_of_ge`, `getAttestingIndices_always_oob_of_ge` |
| §4.2 Block-tree invariants & loop termination (`main.tex:1074-1090`) | `parentRel_terminating`, `parentRel_acyclic`, `ancestorList`, `mem_ancestorList_iff`, `ancestorList_nodup_and_length_le`, `ancestorChain_total_order_by_slot`, `genesis_is_least_of_ancestorChain`, `slot_eq_zero_iff_eq_genesis`, `wellFormedBlockTree_genesis`, `wellFormedBlockTree_onBlock` |
| §2.3 & §4.3 GasperFFG safety (`main.tex:467, 1092-1106`) | `SupermajorityLink`, `Justified`, `KFinalized`, `quorum_intersection_one_third`, `justified_epoch_zero_eq_genesis`, `accountable_safety`, `safety_under_less_than_one_third_slashable` |

## Formalization Notes

- **Scope of compiled source**: The paper is a formal-verification case study reporting on an
  external Dafny codebase (`eth2.0-dafny`). This formalization captures all compiled mathematical
  definitions, specifications, algorithms, invariants, and theorems stated in `main.tex`, omitting
  uncompiled `\iffalse ... \fi` draft sections (such as the commented `get_next_power_of_two`
  example) and empirical codebase statistics (Table `tab-stat1`).
- **Phase 0 mainnet constants (§4.1)**: The three thresholds `4,194,304` and `4,196,352` in
  Section 4.1 arise from the Ethereum 2.0 Phase 0 mainnet preset (`SLOTS_PER_EPOCH = 32`,
  `MAX_COMMITTEES_PER_SLOT = 64`, `TARGET_COMMITTEE_SIZE = 128`, `MAX1 = 2048`), which is
  instantiated from the general `CommitteeConfig` and balanced floored-division slice theorems
  (`committeeSliceLength_eq_div_add`, `card_committeeSliceLength_eq_div_add_one`).
- **Cryptographic abstraction (§3.2)**: Following Section 3.2 item 1 (`main.tex:660`), hashing is
  modeled via an uninterpreted collision-free `HashConfig` (injective `hashHeader`, `hashBody`,
  `hashState` with sentinel `zeroRoot` outside the hash image). `Witnesses.lean` constructs a
  concrete `HashConfig ℕ` via `Encodable` to verify unconditional non-vacuity.
- **GasperFFG finalisation (§4.3)**: Section 4.3 (`main.tex:1098-1099`) summarizes proving
  justification and finalisation results for a fixed validator set on the block-tree (citing
  GasperFFG without reproducing external lemma statements in `main.tex`). `JustificationFinalization.lean`
  formalizes the core GasperFFG justification, $k$-finalisation ($k \ge 1$), and $1/3$-Byzantine
  accountable safety theorems directly over the verified `WellFormedBlockTree` structure.
