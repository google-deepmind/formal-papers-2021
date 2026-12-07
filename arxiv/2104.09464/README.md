# Discrete two-countour system with one-directional motion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete two-contour cellular automaton dynamical system studied by M. V. Yashina, A. G. Tatashev, and M. J. Fomina in *Discrete two-countour system with one-directional motion* (`arXiv:2104.09464`).

## Source & Attribution

- **Title**: *Discrete two-countour system with one-directional motion*
- **Authors**: M. V. Yashina, A. G. Tatashev, M. J. Fomina
- **Copyright**: Copyright © 2021 M. V. Yashina, A. G. Tatashev, M. J. Fomina (retained under the CC BY 4.0 license)
- **Source**: [https://arxiv.org/abs/2104.09464](https://arxiv.org/abs/2104.09464) (`arXiv:2104.09464v1`, publication date `2021-04-19`, staged TeX source `archiv-OM-27_11_20.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided without warranties, as described in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2104_09464.lean`, `Papers/arxiv_2104_09464/*.lean`) and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint. The definitions, lemmas, and regime theorems of Sections 2–5 are formalized in Lean 4 on canonical `ZMod n × ZMod n` carriers, printed statement/formula discrepancies are repaired with compiling counterexamples (`ErrataCounterexamples.lean` and `## Formalization Notes`), sharp extensions are added where appropriate, and the Section 5 global classification is proved across the full parameter space.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

- **Namespace & canonical state space**: All paper declarations live strictly inside `namespace Papers.arxiv_2104_09464`. Cells on each $n$-cell contour are modeled directly by `ZMod n`, so states are pairs $(\alpha_1, \alpha_2) \in \mathrm{ZMod}\,n \times \mathrm{ZMod}\,n$.
- **Coverage**:
  - Covers all compiled material in Sections 2–5 (`archiv-OM-27_11_20.tex`, lines 70–1511): system geometry and transition map, limit cycles and average cluster velocities, Lemmas 1–4, Theorems 1–25, and the complete Section 5 scenario classification.
  - Twelve printed discrepancies in `Theorems 5–9, 13, 15, 18–19, 23–24` and `Section 5 Scenario 6` (missing hypotheses, reversed inequalities, inconsistent conditions, formula typos, and mismatched worked examples) are repaired in `RegimesPart1`–`RegimesPart3`, with compiling Lean counterexamples, universal disproof (`theorem13_no_free_motion`), and vacuity proofs in `ErrataCounterexamples.lean`, documented in `## Formalization Notes` below.
  - `theorem16` unifies §4.16 over $l_2 > n - 2d$ (and `theorem16_source` specializes to the printed line 932 inequality $l_2 > n - d$). `theorem17`, `theorem18`, and `theorem20` generalize the paper's statements by dropping mathematically redundant upper bounds ($l_1, l_2 < 2d$ in Theorem 17, $l_1 < 2d$ in Theorem 18, and $l_1 + l_2 \le n$ in Theorem 20). `section5_classification` covers the full parameter space $0 < d \le n/2$, $0 < l_1 \le l_2 < n$, including the collapse strip $d < l_1 \le n - 2d$, $l_2 > n - d$ not assigned a separate numbered theorem in Section 4.

## Module Overview

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2104_09464.lean`](Papers/arxiv_2104_09464/) | Umbrella export | Re-exports all seven modules |
| [`Model.lean`](Papers/arxiv_2104_09464/Model.lean) | §§2–3 definitions (lines 70–98) | `clusterCells`, `occupiesNode`, `IsAcceptable`, `Delay1`, `Delay2`, `step`, `isAcceptable_step`, `IsFreeMotion`, `IsCollapse`, `limitPoint`, `limitPeriod`, `avgSpeed1`, `avgSpeed2` |
| [`Lemmas.lean`](Papers/arxiv_2104_09464/Lemmas.lean) | §3 Lemmas 1–4 (lines 100–123) | `checkpoint1`–`checkpoint4`, `lemma1_not_isFreeMotion_of_add_gt`, `exists_isFreeMotion_iff`, `lemma2_speed_nonzero_or_collapse`, `lemma3_periodic_orbit_checkpoint`, `lemma4_exists_collapse_iff`, `classify_by_checkpoints` |
| [`Checkpoints.lean`](Papers/arxiv_2104_09464/Checkpoints.lean) | §2 symmetry & §4 arcs | `step_swap`, `c1_to_c2_of_le`–`c4_free_of_lt_2d` |
| [`RegimesPart1.lean`](Papers/arxiv_2104_09464/RegimesPart1.lean) | §§4.1–4.8 Theorems 1–8 | `theorem1`–`theorem8`, `theorem5_sharp`, `theorem5_sharp_iff` |
| [`RegimesPart2.lean`](Papers/arxiv_2104_09464/RegimesPart2.lean) | §§4.9–4.16 Theorems 9–16 | `theorem9`–`theorem16`, `theorem16_source` |
| [`RegimesPart3.lean`](Papers/arxiv_2104_09464/RegimesPart3.lean) | §§4.17–4.25 & §5 (lines 972–1511) | `theorem17`–`theorem25`, `theorem19_disj`, `theorem20_21_sharp`, `theorem22_sharp`, `section5_classification` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2104_09464/ErrataCounterexamples.lean) | Printed statement witnesses | `theorem5_counterexample`–`section5_scenario6_counterexample`, `theorem13_no_free_motion` |

## Formalization Notes

Every statement or formula adjustment below has a compiling Lean 4 counterexample or inconsistency proof on the genuine `ZMod n × ZMod n` state space—satisfying all standing assumptions ($0 < d \le n/2$, $0 < l_1 \le l_2 < n$, and acceptability `IsAcceptable`) under standard Lean axioms—in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_09464/ErrataCounterexamples.lean), alongside a proved repaired statement in [`RegimesPart1.lean`](Papers/arxiv_2104_09464/RegimesPart1.lean)–[`RegimesPart3.lean`](Papers/arxiv_2104_09464/RegimesPart3.lean).

### 1. Theorem 5 (§4.5, `archiv-OM-27_11_20.tex:315-317`, `arXiv:2104.09464`): additional upper bound `l₁ + l₂ ≤ n - 2d`
- **Printed claim**: Assumes $l_1 \le d$, $l_2 > d$, and $l_1 + l_2 \le 2d$, concluding that the system enters free motion ($v_1 = v_2 = 1$) from every initial state.
- **Adjustment**: Without $l_1 + l_2 \le n - 2d$ (or $l_2 > n - 2d$), the checkpoint $(l_1 + d, 0)$ satisfies $l_1 + d \le n$ with $n - 2d < l_1 + l_2$, so it enters a $(l_1 + l_2 + 2d)$-cycle rather than free motion.
- **Lean counterexample**: `Papers.arxiv_2104_09464.theorem5_counterexample` (`(n, d, l₁, l₂) = (7, 2, 1, 3)` from acceptable state `(3, 0)` has period `8` and average speeds `v₁ = v₂ = 7/8 ≠ 1`).
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem5` adds `l₁ + l₂ ≤ n - 2 * d`, `Papers.arxiv_2104_09464.theorem5_sharp` proves self-organization under `l₁ + l₂ ≤ n - 2 * d ∨ n - 2 * d < l₂`, and `Papers.arxiv_2104_09464.theorem5_sharp_iff` establishes the exact `↔` characterization.

### 2. Theorem 6 (§4.6, `archiv-OM-27_11_20.tex:364-369,399`, `arXiv:2104.09464`): reversed hypothesis `l₁ + l₂ ≤ 2d` and denominator typo in `(2)`
- **Printed claim**: Assumes $l_1 \le d < l_2 < 2d$ and $l_1 + l_2 \le 2d$, concluding $v = 1$ or $v_1 = v_2 = n / (n - d + l_1 + l_2)$ (equation `(2)`).
- **Adjustment**: Two issues appear simultaneously: (a) the inequality $l_1 + l_2 \le 2d$ is reversed from $2d < l_1 + l_2 \le n - 2d$ (under $l_1 + l_2 \le 2d$, no $(n - 2d + l_1 + l_2)$-cycle exists, and if $l_1 + l_2 > n - 2d$ then $v = n / (l_1 + l_2 + 2d)$ occurs instead); (b) in equation `(2)`, the denominator prints $n - d + l_1 + l_2$ instead of $n - 2d + l_1 + l_2$ (compare line 388 of the paper's proof, which computes period $n - 2d + l_1 + l_2$).
- **Lean counterexamples**:
  - `Papers.arxiv_2104_09464.theorem6_printed_hyp_counterexample`: `(7, 2, 1, 3)` at `(3, 0)` satisfies the printed inequalities and yields `v₁ = v₂ = 7/8`, differing from both `1` and `7 / (7 - 2 + 1 + 3) = 7/9`.
  - `Papers.arxiv_2104_09464.theorem6_formula_counterexample`: the paper's own §4.6 example `(14, 3, 2, 5)` (line 399) starting at `(2, 3)` yields `v₁ = v₂ = 14/15`, differing from the printed formula `14 / (14 - 3 + 2 + 5) = 7/9`.
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem6` assumes `2 * d < l₁ + l₂` and `l₁ + l₂ ≤ n - 2 * d` and proves the sharp dichotomy between free motion and `n / (n - 2 * d + l₁ + l₂)`.

### 3. Theorem 7 (§4.7, `archiv-OM-27_11_20.tex:422-424,455`, `arXiv:2104.09464`): mutually inconsistent printed hypotheses
- **Printed claim**: Assumes $l_1 \le d$, $l_2 \ge 2d$, and $l_1 + l_2 \le 2d$.
- **Adjustment**: For any nonempty cluster ($l_1 > 0$), $l_2 \ge 2d$ and $l_1 + l_2 \le 2d$ cannot hold simultaneously; the intended upper bound is $l_1 + l_2 \le n - 2d$ (which the paper's worked example $(12, 2, 1, 5)$ at line 455 satisfies: $1 + 5 \le 12 - 4 = 8$).
- **Lean witnesses**: `Papers.arxiv_2104_09464.theorem7_printed_hyp_empty` proves vacuity of the printed hypotheses; `Papers.arxiv_2104_09464.theorem7_example` verifies self-organization on the paper's `(12, 2, 1, 5)` example.
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem7` replaces `l₁ + l₂ ≤ 2 * d` with `l₁ + l₂ ≤ n - 2 * d`.

### 4. Theorem 8 (§4.8, `archiv-OM-27_11_20.tex:476-482`, `arXiv:2104.09464`): additional lower bound `l₁ + l₂ > 2d`
- **Printed claim**: Assumes $l_1 \le d < l_2 < 2d$, $l_2 \le n - 2d$, and $l_1 + l_2 > n - 2d$, concluding $v = n / (l_1 + l_2 + 2d)$ or $v = n / (l_1 + l_2 + n - 2d)$.
- **Adjustment**: When $l_1 + l_2 \le 2d$, the checkpoint $(l_1, d)$ enters free motion ($v = 1$) rather than the $(l_1 + l_2 + n - 2d)$-cycle.
- **Lean counterexample**: `Papers.arxiv_2104_09464.theorem8_counterexample` (`(10, 3, 1, 4)` from `(1, 3)` satisfies all printed hypotheses and enters free motion with `v₁ = 1`, differing from `10/11` and `10/9`).
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem8` adds `2 * d < l₁ + l₂`.

### 5. Theorem 9 (§4.9, `archiv-OM-27_11_20.tex:553-555`, `arXiv:2104.09464`): typo `l₂ ≤ 2n - d` for `l₂ ≤ n - 2d`
- **Printed claim**: Assumes $l_1 \le d$, $2d \le l_2 \le 2n - d$, and $l_1 + l_2 > n - 2d$, concluding a single limit cycle with speed $n / (l_1 + l_2 + 2d)$.
- **Adjustment**: `2n - d` is a typo for `n - 2d` (as correctly stated in the §4.9 section heading, line 547). When $l_2 > n - 2d$, different regimes arise (for example Theorem 16 with asymmetric speeds $(1/2, 1)$).
- **Lean counterexample**: `Papers.arxiv_2104_09464.theorem9_counterexample` (`(5, 1, 1, 4)` at `(0, 0)` satisfies $2 \le 4 \le 9 = 2n - d$ and $5 > 3$, yet yields `(v₁, v₂) = (1/2, 1)` rather than `5/7`).
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem9` restores `l₂ ≤ n - 2 * d`.

### 6. Theorem 13 (§4.13, `archiv-OM-27_11_20.tex:815-818,841-856`, `arXiv:2104.09464`): free motion claimed where no free motion exists
- **Printed claim**: Assumes $l_1 \le d$, $l_1 \le n - 2d$, $l_2 > n - d$, $d < l_2 < 2d$, and $l_1 + l_2 > 2d$, concluding that the system enters free motion from any initial state.
- **Adjustment**: Since $l_2 > n - d \ge n - 2d$ (for $d > 0$) and $l_1 + l_2 > 2d$, Lemma 1 / `not_entersFreeMotion_of_gt` guarantees that **no** state can ever enter free motion. Under the §4.13 heading constraint $l_1 + l_2 \le n$ (line 811, absent from lines 815–817), all initial states instead enter the unique $(l_1 + l_2 + n - 2d)$-cycle (the paper's own worked example at lines 841–856 exhibits this cycle rather than free motion).
- **Lean counterexamples & universal disproof**:
  - `Papers.arxiv_2104_09464.theorem13_counterexample`: `(10, 4, 2, 7)` at `(6, 0)` enters an `11`-cycle with `v₁ = v₂ = 10/11 ≠ 1`.
  - `Papers.arxiv_2104_09464.theorem13_paper_example_counterexample`: the paper's worked example `(20, 8, 3, 14)` at `(11, 0)` enters a `21`-cycle with `v₁ = v₂ = 20/21 ≠ 1`.
  - `Papers.arxiv_2104_09464.theorem13_no_free_motion`: universal disproof showing that under the standing assumptions and printed Theorem 13 hypotheses, no state ever enters free motion.
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem13` adds `l₁ + l₂ ≤ n` and proves convergence to the unique `(l₁ + l₂ + n - 2 * d)`-cycle with speed `n / (l₁ + l₂ + n - 2 * d)`.

### 7. Theorem 15 (§4.15, `archiv-OM-27_11_20.tex:900-904`, `arXiv:2104.09464`): piecewise period formula when `l₁ + l₂ > 2(n - d)`
- **Printed claim**: Assumes $l_1 \le d$, $n - 2d < l_1 < n - d$, $l_2 > n - d$, and $l_1 + l_2 > n$, concluding $v_1 = v_2 = n / (n - 2d + l_1 + l_2)$.
- **Adjustment**: When $l_1 + l_2 > 2(n - d)$, the checkpoint $(l_1 + d, 0)$ reaches $(0, l_2 + d - n)$ via a delay of cluster 1 at node 1 rather than via $(l_1, d)$, yielding period $2(l_1 + l_2) - n$ instead of $n - 2d + l_1 + l_2$. (Additionally, the §4.15 heading at line 896 permits $l_1 \le n - d$ whereas line 901 writes strict $l_1 < n - d$.)
- **Lean counterexample**: `Papers.arxiv_2104_09464.theorem15_counterexample` (`(7, 3, 3, 6)` at `(6, 0)` satisfies all strict inequalities of line 901, yet yields `v₁ = v₂ = 7/11 ≠ 7/10`).
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem15` proves the unified speed `n / max (n - 2 * d + l₁ + l₂) (2 * (l₁ + l₂) - n)` under `l₁ ≤ n - d`.

### 8. Theorem 18 (§4.18, `archiv-OM-27_11_20.tex:1025-1028,1057`, `arXiv:2104.09464`): empty printed condition `d < l₁ ≤ d`
- **Printed claim**: Assumes $d < l_1 \le d$, $l_2 \ge 2d$, and $l_1 + l_2 \le n - d_1 - d_2$.
- **Adjustment**: `d < l₁ ≤ d` is a typo for `d < l₁ < 2d` (as printed in the §4.18 heading, line 1020).
- **Lean witnesses**: `Papers.arxiv_2104_09464.theorem18_printed_hyp_empty` proves emptiness of `d < l₁ ≤ d`; `Papers.arxiv_2104_09464.theorem18_example` verifies the paper's example `(12, 2, 3, 4)` under the repaired statement.
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem18` assumes `d < l₁` (generalizing `d < l₁ < 2 * d`).

### 9. Theorem 19 (§4.19, `archiv-OM-27_11_20.tex:1081-1084,1127`, `arXiv:2104.09464`): heading condition `l₁ ≥ 2d` and worked example
- **Printed claim**: Assumes $l_2 \ge 2d$ and $l_1 + l_2 \le n - 2d$ (without repeating $l_1 \ge 2d$ from the §4.19 heading, line 1076) and states that free motion or collapse occurs depending on the initial state; line 1127 illustrates with $(12, 2, 6, 7)$.
- **Adjustment**: (a) If $l_1 \le d$, Lemma 4 rules out collapse completely and Theorem 7 implies universal free motion, so collapse is realized only when $l_1 > d$ (in particular under the heading condition $l_1 \ge 2d$); (b) the worked example $(12, 2, 6, 7)$ violates $l_1 + l_2 \le n - 2d$ ($13 > 8$) and falls under Theorem 21 (`v = 12/17`).
- **Lean witnesses**:
  - `Papers.arxiv_2104_09464.theorem19_no_collapse_counterexample`: `(12, 2, 1, 5)` admits zero collapse states.
  - `Papers.arxiv_2104_09464.theorem19_paper_example_counterexample`: `(12, 2, 6, 7)` at `(8, 0)` reaches a `17`-cycle with speed `12/17 ∉ {0, 1}`.
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem19_disj` proves the universal disjunction without $l_1 \ge 2d$, and `Papers.arxiv_2104_09464.theorem19` proves realization of both outcomes under the heading hypothesis `2 * d ≤ l₁`.

### 10. Theorem 23 (§4.23, `archiv-OM-27_11_20.tex:1291-1293`, `arXiv:2104.09464`): heading condition `l₁ > d` (or `l₁ ≥ 2d`)
- **Printed claim**: Assumes $n - 2d < l_1 \le l_2 \le n - d$, without repeating $l_1 \ge 2d$ from the §4.23 heading (line 1287), and concludes universal collapse.
- **Adjustment**: When $n < 3d$, $n - 2d < l_1 \le d$ is nonempty; by Lemma 4 no collapse state exists when $l_1 \le d$.
- **Lean counterexample**: `Papers.arxiv_2104_09464.theorem23_counterexample` (`(5, 2, 2, 3)` at `(2, 2)` satisfies `1 < 2 ≤ 3 ≤ 3` and yields `v₁ = v₂ = 5/6 ≠ 0`).
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem23` adds `d < l₁`.

### 11. Theorem 24 (§4.24, `archiv-OM-27_11_20.tex:1342-1344`, `arXiv:2104.09464`): additional lower bound `l₁ > d`
- **Printed claim**: Assumes $n - 2d < l_1 \le n - d$ and $l_2 > n - d$, concluding universal collapse.
- **Adjustment**: Again when $n < 3d$, $n - 2d < l_1 \le d$ is consistent with the printed bounds, and collapse cannot occur when $l_1 \le d$.
- **Lean counterexample**: `Papers.arxiv_2104_09464.theorem24_counterexample` (`(5, 2, 2, 4)` at `(2, 2)` satisfies `1 < 2 ≤ 3` and `4 > 3`, yielding `v₁ = v₂ = 5/7 ≠ 0`).
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem24` adds `d < l₁`.

### 12. Section 5 Scenario 6 (`archiv-OM-27_11_20.tex:1498`, `arXiv:2104.09464`): typo `v₂ = 2 / (l₁ + l₂)` for `v₂ = n / (l₁ + l₂)`
- **Printed claim**: Item 6 of Section 5 states $v_1 = n / (2(l_1 + l_2))$ and $v_2 = 2 / (l_1 + l_2)$.
- **Adjustment**: `2` in the numerator of $v_2$ is a typo for $n$ (compare Theorem 14 equation `(9)`, line 868: $v_2 = n / (l_1 + l_2)$).
- **Lean counterexample**: `Papers.arxiv_2104_09464.section5_scenario6_counterexample` (`(12, 3, 2, 11)` at `(5, 0)` yields `v₂ = 12/13 ≠ 2/13`).
- **Repaired formalization**: `Papers.arxiv_2104_09464.theorem14` and `Papers.arxiv_2104_09464.section5_classification` prove $v_2 = n / (l_1 + l_2)$.

### Additional clarifications
- **Theorem 16 heading vs. theorem box (§4.16, `archiv-OM-27_11_20.tex:927,932`)**: The heading writes $n - 2d < l_2 \le n - d$ while the theorem statement writes $l_2 > n - d$ alongside $l_1 + l_2 \le n$ and $l_2 \ge 2d$. Both statements hold with the same `(1/2, 1)` cycle; `Papers.arxiv_2104_09464.theorem16` proves the unified range `n - 2 * d < l₂` and `theorem16_source` specializes to `n - d < l₂`.
- **Section 4 collapse parameter strip ($d < l_1 \le n - 2d$ and $l_2 > n - d$)**: While Section 4 does not assign a separate numbered theorem to this parameter strip, the system universally enters collapse there, and this case is fully formalized in `Papers.arxiv_2104_09464.section5_classification`.
- **Generalized hypotheses**: `theorem17` drops the redundant upper bounds $l_1, l_2 < 2d$, `theorem18` drops $l_1 < 2d$, and `theorem20` drops $l_1 + l_2 \le n$, strictly generalizing the respective Section 4 statements.
- **Routine notation typos**: Line 82 prints $d \le \frac{1}{2}$ for $d \le n/2$ (line 72); lines 979 and 1026 print $n - d_1 - d_2$ for $n - 2d$ (headings at lines 973 and 1020); line 1238 prints $l_2 \ge 2d$ in the §4.22 heading for $l_1 \ge 2d$ (Theorem 22 box, line 1243); line 1287 prints $n - 2d < l_1 \le n - 2d$ for $n - 2d < l_1 \le n - d$ (line 1292). These are standardized cleanly across the Lean statements.

## Mathematical Overview

The system models two closed $n$-cell contours, each carrying a single contiguous cluster of $l_i < n$ particles ($0 < l_1 \le l_2 < n$) moving synchronously at speed $1$ unless delayed at one of two shared nodes ($d \le n/2$ cells apart along each contour):

1. **Node geometry & acceptability**: Node 1 sits between cells $0$ and $1$ on contour 1 and cells $d$ and $d+1$ on contour 2; node 2 sits between cells $d$ and $d+1$ on contour 1 and cells $0$ and $1$ on contour 2. A state $(\alpha_1, \alpha_2) \in \mathrm{ZMod}\,n \times \mathrm{ZMod}\,n$ is *acceptable* (`IsAcceptable`) if the clusters do not simultaneously occupy the same node, an invariant preserved by `step` (`isAcceptable_step`).
2. **Competition resolution**: When both clusters arrive simultaneously at the same node, the cluster entering the longer remaining segment wins (`Delay1`, `Delay2`).
3. **Asymptotic dynamics**: Because $\mathrm{ZMod}\,n \times \mathrm{ZMod}\,n$ is finite, every orbit enters a periodic limit cycle (`exists_iterate_mem_periodicPts`, via `PaperLib.Dynamics.PeriodicPts.PreperiodicSet`). Every non-free, non-collapse limit cycle passes through at least one of the four canonical post-delay checkpoints `(l₁ + d, 0)`, `(0, l₂ + d)`, `(l₁, d)`, `(d, l₂)` (`lemma3_periodic_orbit_checkpoint`), enabling a complete partition (`section5_classification`) of the parameter space $0 < d \le n/2$, $0 < l_1 \le l_2 < n$ into the ten Section 5 scenarios plus the piecewise limit-cycle regimes of Theorems 6 and 15.

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2104_09464'
```
