# Detectable Quantum Byzantine Agreement for Any Arbitrary Number of Dishonest Parties (`arXiv:2112.09437v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Vicent Cholvi, *"Detectable Quantum Byzantine Agreement for Any
Arbitrary Number of Dishonest Parties"* (`arXiv:2112.09437v1`).

## Source & Attribution

- **Title**: *Detectable Quantum Byzantine Agreement for Any Arbitrary Number of Dishonest Parties*
- **Author(s)**: Vicent Cholvi
- **Copyright**: Copyright © 2021 Vicent Cholvi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09437v1 (`arXiv:2112.09437v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all formal definitions, properties, quantum list-distribution constructions,
and protocol claims of `arXiv:2112.09437v1` under standard Lean axioms:

- **Section 2 (`sec:semi-correlated`)** is formalized and proved in full: Definition 1
  (`IsQCorrelatedLists` / `IsQCorrelated`), Definition 2 (`IsConsistent`), Property 1
  (`property1_consistent`), Property 2 (both deterministically via
  `property2_no_guarantee_deterministic` / `property2_no_guarantee_fixed_Q_of_fresh` and
  probabilistically under Figure 1's quantum distribution via `property2_probabilistic_bound`), and
  the worked examples.
- **Section 3 (`sec:distribution`) and Figure 1 (`fig:list_distribution`)** are formalized on
  `EuclideanSpace ℂ` reusing `Cslib.Quantum.ket`, `Cslib.Quantum.measure`,
  `Cslib.Quantum.maxEntangled`, `Cslib.Quantum.qft`, and `Cslib.Probability.PMF.uniformOfFintype`.
  We prove the exact Born-rule outcome distributions of `|Ψ₀⟩`, `|Ψ₁⟩`, `|Ψ^s_{i_1, ..., i_q}⟩_{q+1}`,
  and the quantum Fourier decoy basis, establish the exact `iff` repair (`∀ r, offsets r ≠ 0`) for
  the distinct-outcomes statement at `main.tex:189,194` (paired with the counterexample
  `psi3_zero_offset_counterexample`), and prove soundness of Figure 1
  (`fig1_produces_q_correlated_and_commander_detects`).
- **Section 4 (`sec:QBA-algorithm`), Figure 2 (`fig:qalgorithm`), and Theorem 1**: we formalize the
  synchronous `QBA(m)` protocol with strictly causal, non-rushing adversaries (`HonestCmdAdv`,
  `DishonestCmdAdv`), verify fault-free soundness (`qbaRunHonestCmd_zero_faults`) and
  standing-hypothesis non-vacuity (`qba_standing_hypotheses_nonvacuous`), and **refute Theorem 1**
  (`main.tex:335-362`): against a single dishonest party (`m ≥ 1`), `QBA(m)` fails both IC1
  (Agreement) and IC2 (Validity) deterministically and with probability tending to `1` under
  Figure 1's quantum distribution.

## Formalization Notes

1. **Property 1 typographical parameter (`main.tex:142`, `arXiv:2112.09437v1`):** The statement of
   Property 1 writes "$L_i^k = v$ for all $k \in P$" where the position subset was introduced as
   $R \subseteq Q$ in the same sentence. The formalization (`property1_consistent`) uses `R`,
   matching the proof at `main.tex:144-146`. The worked example at `main.tex:120` uses `n = 4`
   lists over `W = {0, 1, 2, 3}` (`w = 3`, so `|W| = n` rather than the standing inequality `w ≥ n`);
   the example's positive and negative checks are verified in `example_isQCorrelated`,
   `example_not_isQCorrelated`, and `example_property1_consistent`, and
   `exists_isQCorrelated_with_w_ge_n` provides a concrete witness satisfying `w ≥ n`.
2. **Property 2 nonempty position set (`main.tex:151-161`, `arXiv:2112.09437v1`):** Property 2
   requires the chosen position subset `R` to be nonempty: when `R = ∅`, `(v, {L_i^∅})` is
   vacuously consistent (`property2_empty_vacuous`). For every nonempty `R`, Property 2 holds both
   deterministically (`property2_no_guarantee_deterministic`,
   `property2_no_guarantee_fixed_Q_of_fresh`) and probabilistically under Figure 1's quantum
   distribution with exponential decay in `|R|` (`property2_probabilistic_bound`).
3. **Type-3 entangled state nonzero-offset condition (`main.tex:189,194`, `arXiv:2112.09437v1`):**
   Line 189 specifies `i_1, ..., i_w ∈ {0, 1, ..., w}` and line 194 states that if `i_1, ..., i_w`
   are pairwise different then all `w + 1` single-particle measurement outcomes are pairwise
   different. Because particle `0` carries implicit offset `0`, choosing `0` among `i_1, ..., i_w`
   causes particle `0` and the corresponding shifted particle to measure identically on every
   outcome in the support (`psi3_zero_offset_counterexample`). The sharp biconditional
   `measure_psi3_outcomes_injective_iff` establishes that all `w + 1` outcomes are pairwise distinct
   if and only if `offsets` is injective *and* nowhere zero (`∀ r, offsets r ≠ 0`); Figure 1's
   soundness (`fig1_produces_q_correlated_and_commander_detects`) is proved under this sharpened
   condition.
4. **Theorem 1 (`main.tex:335-362`, `arXiv:2112.09437v1`):** *"The protocol $QBA(m)$ solves with
   high probability the Byzantine Agreement problem for $m$ dishonest parties."* The proof of IC2 at
   `main.tex:341` invokes Property 2 under the assumption that only the commander knows which
   positions are correlated. However, Step 2 of `QBA(m)` (`main.tex:281`) sends the correlated
   position list `P ⊆ Q` (where `L_c^k = v_c`) to every party, including dishonest parties, and
   Step 3(a)iiB (`main.tex:298`) has every honest non-commander `h` broadcast its raw restricted
   list `L_h^P` to all parties. Because `L_h^P` is not bound to the order `v_c`, a single strictly
   causal, non-rushing dishonest party `d ≠ c` can form `P' = {k ∈ P | L_d^k = v'} ⊆ Q` for any
   `v' ≠ v_c`, construct `L_c^{P'} = [v_c, ..., v_c]` and restrict each received honest broadcast
   `L_h^P` to `L_h^{P'}` (`sublistOnSubset_restrictList`), and inject a deterministically consistent
   tuple for `v'` at round `1` (breaking IC2 across all honest non-commanders via
   `Papers.arxiv_2112_09437.qba_refute_ic2_exact_sets`, forcing `V_i = {v_c, v'}` for every honest
   non-commander `i ≠ c, d`; `Papers.arxiv_2112_09437.qba_refute_ic2_pigeonhole`, deterministic
   pigeonhole existence of `v' ≠ v_c` whenever `w * minLen ≤ |P_c|`; and
   `Papers.arxiv_2112_09437.qba_refute_ic2_any_decide`, universal IC2 failure for every decision
   rule `decide` and injective embedding `embed`, for all `n ≥ 3, w ≥ n, m ≥ 1, minLen ≥ 1`, on a
   `$Q$-correlated` witness in the support of `fig1FixedQPMF`) or at round `m + 1` to a single
   honest victim (breaking both IC1 and IC2 simultaneously via
   `Papers.arxiv_2112_09437.qba_refute_ic1_honest_commander` for all `m ≥ 1, n ≥ m + 3`, forcing
   `V_victim = {v_c, v'}` while `V_j = {v_c}` for every other honest non-commander `j`). Similarly,
   for `m = 1` and `n ≥ 3`, a dishonest commander alone (`F = {c}`) collects `L_i^P, L_j^P` at
   round `1` and sends a valid round-`2` tuple for `v₁ ≠ v₀` to `i` alone
   (`Papers.arxiv_2112_09437.qba_refute_ic1_dishonest_commander`). Under Figure 1's exact i.i.d.
   quantum distribution `fig1RandomPMF` with `0 < p < 1`, taking longer lists increases the
   cardinality of `P'` linearly in `len`, driving the adversary's joint IC1+IC2 attack probability
   strictly above `1 - ε` for every `minLen ≥ 1`, singleton-respecting `decide`, and `ε > 0` for
   all sufficiently long `len` (`Papers.arxiv_2112_09437.theorem1_refuted_probabilistic`), while
   standing-hypothesis non-vacuity and fault-free soundness are verified under standard Lean axioms
   in `Papers.arxiv_2112_09437.qba_standing_hypotheses_nonvacuous` and
   `Papers.arxiv_2112_09437.qbaRunHonestCmd_zero_faults`. No downstream results were left
   unformalized (Theorem 1 is the sole formal theorem in `main.tex`; the informal optimization
   remarks at `main.tex:364-371` are not stated as formal theorems).

## Module Overview

- `Papers/arxiv_2112_09437.lean`: Root re-export module.
- `Papers/arxiv_2112_09437/CorrelatedLists.lean`: Section 2 definitions (`IsQCorrelatedLists`,
  `IsQCorrelated`, `restrictList`, `sublistOnSubset`, `filterPosNe`, `IsConsistent`), Property 1,
  deterministic Property 2, and worked examples.
- `Papers/arxiv_2112_09437/QuantumDistribution.lean`: Section 3 quantum states (`psi0`, `psi1`,
  `psi3`, `dftState`), Born-rule measurements, `psi3_zero_offset_counterexample` and sharp
  `measure_psi3_outcomes_injective_iff`, BB84/DFT intercept-resend detection probability
  (`dft_decoy_intercept_resend_error_prob`), Figure 1 protocol distributions (`fig1FixedQPMF`,
  `fig1RandomPMF`) and soundness, and probabilistic Property 2 (`property2_probabilistic_bound`).
- `Papers/arxiv_2112_09437/QBAProtocol.lean`: Section 4 / Figure 2 synchronous `QBA(m)` protocol
  (`QBAMsg`, `QBAState`, `step3a`, `step3b`, `HonestCmdAdv`, `qbaTraceHonestCmd`,
  `DishonestCmdAdv`, `qbaTraceDishonestCmd`), `SatisfiesIC1`, `SatisfiesIC2`, fault-free soundness
  (`qbaRunHonestCmd_zero_faults`, `qba_zero_faults_ic1_ic2`), and non-vacuity
  (`qba_standing_hypotheses_nonvacuous`).
- `Papers/arxiv_2112_09437/Refutation.lean`: Causal adversary constructions (`ic2ForgeAdv`,
  `ic1SplitAdv`, `dishonestCmdSplitAdv`) and public disproofs of Theorem 1
  (`qba_refute_ic2_exact_sets`, `qba_refute_ic2_pigeonhole`, `qba_refute_ic2_any_decide`,
  `qba_refute_ic1_honest_commander`, `qba_refute_ic1_dishonest_commander`,
  `theorem1_refuted_probabilistic`).

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:106-116`) | `IsQCorrelatedLists`, `IsQCorrelated`, `isQCorrelatedLists_ofFn_iff` | Proved / Faithful |
| Example (`main.tex:120`) | `example_isQCorrelated`, `example_not_isQCorrelated`, `exists_isQCorrelated_with_w_ge_n` | Verified |
| Definition 2 (`def:consistent`, `main.tex:123-134`) | `IsConsistent`, `instDecidableIsConsistent` | Faithful |
| Property 1 (`property1`, `main.tex:140-146`) & Example (`main.tex:149`) | `property1_consistent`, `property1_consistent_subset`, `example_property1_consistent` | Proved (fixes `$P$` → `$R$` typo) |
| Property 2 (`property2`, `main.tex:151-161`) | `property2_no_guarantee_deterministic`, `property2_no_guarantee_fixed_Q_of_fresh`, `property2_probabilistic_bound`, `property2_empty_vacuous` | Proved (with `R.Nonempty`) |
| Section 3 states & distinctness (`main.tex:173-199`) | `psi0`, `psi1`, `psi3`, `measure_psi0`, `measure_psi1_apply`, `measure_psi3_apply`, `psi3_zero_offset_counterexample`, `measure_psi3_outcomes_injective_iff` | Repaired with counterexample (`i_r ≠ 0`) |
| Figure 1 (`fig:list_distribution`, `main.tex:202-246`) & DFT decoys (`main.tex:253`) | `fig1FixedQPMF`, `fig1_produces_q_correlated_and_commander_detects`, `fig1RandomPMF_support_sound`, `dft_decoy_intercept_resend_error_prob` | Proved |
| Figure 2 (`fig:qalgorithm`, `main.tex:266-329`) | `step3a`, `step3b`, `qbaTraceHonestCmd`, `qbaTraceDishonestCmd`, `qbaRunHonestCmd_zero_faults`, `qba_standing_hypotheses_nonvacuous` | Faithful (fault-free verified) |
| Theorem 1 (`main.tex:335-362`) | `qba_refute_ic2_exact_sets`, `qba_refute_ic2_pigeonhole`, `qba_refute_ic2_any_decide`, `qba_refute_ic1_honest_commander`, `qba_refute_ic1_dishonest_commander`, `theorem1_refuted_probabilistic` | Refuted (disproved under standard Lean axioms) |
