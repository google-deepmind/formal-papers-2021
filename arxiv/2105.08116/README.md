# A Neat Linked Queue with the Rear Blank Node (`arXiv:2105.08116`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Xie Xie, *"A Neat Linked Queue with the Rear Blank Node"* (`arXiv:2105.08116`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *A Neat Linked Queue with the Rear Blank Node*
- **Author(s)**: Xie Xie
- **Copyright**: Copyright © 2021 Xie Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08116 (`arXiv:2105.08116v3`, post-August 2021 revision)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies singly linked list implementations of queues, stacks, and output-restricted deques with $O(1)$ worst-case operations, introducing a **rear blank node** so that the queue is represented by the half-open pointer interval $[\texttt{left}, \texttt{right})$ rather than the traditional closed interval $[\texttt{F}, \texttt{R}]$ or header interval $(\texttt{H}, \texttt{R}]$.

This formalization models explicit pointer-addressed heaps with fresh allocation (`new`) and explicit deallocation (`delete`), allowing uninitialized fields in newly allocated blank nodes, proving memory safety (no dangling pointers, no use-after-free, no memory leaks), full FIFO/LIFO/output-restricted-deque functional correctness via `Cslib.DataStructure.Refinement` into `Cslib.DataStructure.StateTransitionSpec`, worst-case step bounds via `Refinement.Amortized` (small-step `LinkInstr` counts for the Section 5 rear-blank-node queue, and big-step cost-function bounds for the Section 6–7 circular queues), exact straight-line pointer-machine lower bounds (`≥ 3` steps for `dequeue`, `≥ 4` steps for `enqueue`), and peak-occupancy / steady-state zero-allocation theorems for the lazy circularly linked queue.

## Module Structure

- `Papers/arxiv_2105_08116.lean`: Root export module (`Papers.arxiv_2105_08116`).
- `Papers/arxiv_2105_08116/Defs.lean`: `LNode`, `LinkedHeap`, successor function $\mathcal{S}$ (`LinkedHeap.succPtr`), half-open pointer intervals `IsPointerInterval` / `IsDataInterval`, closed pointer intervals `IsClosedInterval`, computable sequence extraction `readInterval`, and STL-preconditioned `StateTransitionSpec` specifications (`stlQueueSpec`, `stlStackSpec`, `ordSpec`).
- `Papers/arxiv_2105_08116/HeaderQueue.lean`: Section 3 direct header-node method `(H, R]`, correctness & `Refinement`, necessity of the `if (F == R) R = H` check (`headerDequeueNoCheck_dangling_rear`), and Figure 1 witness.
- `Papers/arxiv_2105_08116/RearBlankQueue.lean`: Section 5 rear-blank-node queue `[left, right)`, branch-free `enqueue`/`dequeue`, pointer-machine operational semantics (`LinkInstr`, `execProg`), `blankQueueRefinement`, exact worst-case `4`/`3`-step small-step `Refinement.Amortized` bound, and Figures 2–3 witness.
- `Papers/arxiv_2105_08116/StepOptimality.lean`: Section 5 formal step-count lower bounds proving `3 ≤ prog.length` for any valid straight-line `dequeue` (`dequeue_step_lower_bound`) and `4 ≤ prog.length` for any valid straight-line `enqueue` (`enqueue_step_lower_bound`).
- `Papers/arxiv_2105_08116/CircularDeque.lean`: Section 6 single-pointer circularly linked queue, stack, and output-restricted deque `[right->next, right)`, header-vs-footer duality (`circHeaderFooterDuality`), `circPop_eq_circDequeue`, `Refinement` instances into `ordSpec`/`stlQueueSpec`/`stlStackSpec`, big-step cost bound `circularOrd_worstCase_steps` (over `circularOrdStepCost`), and Figures 4–5 witness.
- `Papers/arxiv_2105_08116/LazyCircularQueue.lean`: Section 7 lazy circularly linked queue, capacity invariant (`xs.length ≤ cap`), peak-occupancy capacity theorem (`lazyCircular_trace_capacity_eq_peak`), steady-state zero-allocation theorem (`lazyCircular_steady_state_zero_alloc`), `lazyCircularQueueRefinement`, big-step cost bound `lazyCircularQueue_worstCase_steps` (over `lazyStepCost`), and walkthrough of Figures 6–8.

## Source-to-Lean Correspondence (`arXiv:2105.08116`, `main.tex`)

| Paper section / item | Lean declaration(s) in `Papers.arxiv_2105_08116` |
| :--- | :--- |
| §2 `lnode<T>`, STL non-empty `dequeue`, sequence model (`main.tex:54-64`) | `LNode`, `LinkedHeap`, `stlQueueSpec`, `stlQueueSpec_stepFn_eq_cslib_queue` |
| §3 Header-node queue `(H, R]`, `dequeue`, `enqueue` (`main.tex:66-114`, Figure 1) | `HeaderQueueState`, `HeaderQueueInv`, `headerInit_inv`, `headerEnqueue_inv`, `headerDequeue_inv`, `headerQueueRefinement`, `headerQueue_example_012` |
| §3–§4 Boundary failure without `if (F == R) R = H`, Eqs. (1)–(2) (`main.tex:83, 92-93, 132-142`) | `IsClosedInterval`, `isClosedInterval_singleton_iff`, `closedInterval_singleton_dequeue_dangling`, `headerDequeueNoCheck_dangling_rear` |
| §4 Successor $\mathcal{S}(p) = p\texttt{->next}$ & half-open interval `[left, right)` (`main.tex:118-161`, Figure 2) | `LinkedHeap.succPtr`, `IsChain`, `IsPointerInterval`, `IsDataInterval`, `isDataInterval_unique`, `isDataInterval_dequeue_step`, `isDataInterval_enqueue_extend`, `readInterval_eq_of_isDataInterval` |
| §5 Rear blank node queue, branch-free `dequeue`/`enqueue`, Eq. (3), Figures 2–3 (`main.tex:163-214`) | `BlankQueueState`, `BlankQueueInv`, `blankInit_inv`, `blankIsEmpty_iff`, `blankQueue_noNull_on_active`, `blankEnqueue_inv`, `blankDequeue_inv`, `blankQueue_singleton_to_empty`, `blankQueueRefinement`, `blankQueue_worstCase_steps`, `blankQueue_example_012` |
| §5 Exact step-count minimality (`enqueue` ≥ 4, `dequeue` ≥ 3) (`main.tex:191-196`) | `LinkInstr`, `execProg`, `blankDequeueProg`, `blankEnqueueProg`, `exec_blankDequeueProg`, `exec_blankEnqueueProg`, `dequeue_step_lower_bound`, `enqueue_step_lower_bound`, `blankQueue_steps_exact_optimal` |
| §6 Circularly linked queue & stack / output-restricted deque, Figures 4–5 (`main.tex:216-273`) | `CircularState`, `CircularInv`, `circInit_inv`, `circIsEmpty_iff`, `circEnqueue_inv`, `circDequeue_inv`, `circPush_inv`, `circPop_inv`, `circPop_eq_circDequeue`, `circPop_circPush`, `circHeaderFooterDuality`, `circularOrdRefinement`, `circularOrd_worstCase_steps`, `circularQueueRefinement`, `circularStackRefinement`, `circular_example_012` |
| §7 Lazy circularly linked queue, capacity invariant & steady-state zero-allocation, Figures 6–8 (`main.tex:274-346`) | `LazyCircularState`, `LazyCircularInv`, `lazyInit_inv`, `lazyCircular_length_le_cap`, `lazyIsEmpty_iff`, `lazyIsFull_iff`, `lazyDequeue_inv`, `lazyEnqueue_inv_not_full`, `lazyEnqueue_inv_full`, `lazyEnqueue_inv`, `lazyCircular_trace_capacity_eq_peak`, `lazyCircular_steady_state_zero_alloc`, `lazyCircularQueueRefinement`, `lazyCircularQueue_worstCase_steps`, `lazyStepCost_steady_state`, `lazyCircular_figures_walkthrough` |

## Upstream Declarations Used

- `CslibFrontier.DataStructure.Queue.Spec`: `Cslib.DataStructure.Queue.QueueOp`, `Cslib.DataStructure.Queue.StackOp`, `Cslib.DataStructure.Queue.queue`, `Cslib.DataStructure.Queue.stack`.
- `CslibFrontier.DataStructure.StateTransition.Refinement`: `Cslib.DataStructure.StateTransitionSpec`, `Cslib.DataStructure.StateTransitionSpec.ofFn`, `Cslib.DataStructure.Methods`, `Cslib.DataStructure.Refinement`, `Cslib.DataStructure.Refinement.ofFn`, `Cslib.DataStructure.Refinement.Amortized`, `Cslib.DataStructure.Refinement.Amortized.ofFn`.

## Formalization Notes

- **No source discrepancies found**: All four singly linked data structures, pointer-interval invariants, boundary transitions, and complexity arguments in `arXiv:2105.08116` verify cleanly without modification.
- **Explicit heap and uninitialized fields**: To model C++ `new lnode<T>` and `delete p` faithfully without assuming zero-initialization, `LNode α` stores `data : Option α` and `next : Option ℕ`, and `blankInit` / `blankEnqueue` quantify universally over arbitrary initial node contents `initNode : LNode α`. This formally confirms Section 5's observation (`main.tex:193`) that `p->next = NULL` is never needed.
- **STL non-empty precondition**: Following Section 2 (`main.tex:62`), `stlQueueSpec`, `stlStackSpec`, and `ordSpec` restrict `dequeue` / `pop` / `popFront` to non-empty sequences while agreeing identically with `Cslib.DataStructure.Queue.queue` and `Cslib.DataStructure.Queue.stack` on their transition functions.
- **Step-count optimality model**: Section 5's minimality argument (`main.tex:191-196`) is formalized over the straight-line memory-safe pointer-machine instruction set `LinkInstr` (allowing arbitrary destination registers for allocation, freeing, pointer copies, `next`-loads, and field writes), establishing exact lower bounds of `3` instructions for `dequeue` and `4` instructions for `enqueue`.
- **Big-step vs. small-step cost certificates (Sections 5 vs. 6–7)**: In Section 5, `blankQueue_worstCase_steps` counts small-step `LinkInstr` pointer-machine instructions executed on `blankMachineSpec` (`4` for `enqueue`, `3` for `dequeue`). By contrast, the auxiliary Section 6–7 theorems `circularOrd_worstCase_steps` and `lazyCircularQueue_worstCase_steps` apply zero-potential `Refinement.Amortized` to asserted big-step cost functions (`circularOrdStepCost` and `lazyStepCost`, respectively) rather than small-step `LinkInstr` instruction counts. The source paper makes no exact step-count minimality claims in Sections 6–7, and all substantive Section 6–7 properties (`circHeaderFooterDuality`, `lazyCircular_trace_capacity_eq_peak`, `lazyCircular_steady_state_zero_alloc`, `lazyStepCost_steady_state`, and all `Refinement` instances) are proved directly from the concrete heap invariants.
