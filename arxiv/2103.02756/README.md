# Formalization of `arXiv:2103.02756v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hsin-Lun Li, *"Probability of Consensus of Hegselmann-Krause Dynamics"*
(`arXiv:2103.02756v1`), inside namespace `Papers.arxiv_2103_02756` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Probability of Consensus of Hegselmann-Krause Dynamics*
- **Author(s)**: Hsin-Lun Li
- **Copyright**: Copyright © 2021 Hsin-Lun Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02756 (`arXiv:2103.02756v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All proofs run strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) using canonical `Mathlib` and `TauCeti` types (`EuclideanSpace ℝ (Fin d)`,
  `SimpleGraph (Fin n)`, `TauCeti.orderStatistic`, `TauCeti.Probability.uniformMeasure`,
  and order-statistic joint distribution laws).
- Every compiled definition, lemma, theorem, and corollary in
  `main.tex` (`arXiv:2103.02756v1`) is formalized. Two statement
  discrepancies in Section 4 (one-step preservation of `(*)` failing at `n = 6, 7` while repaired
  inductively via `StarOrInv6` and `StarOrInv7` to preserve Theorem `pT2`, and `s ≥ t` vs
  `s ≥ t + 1` in the remark at `main.tex:393`) are formally proved and documented under
  [## Formalization Notes](#formalization-notes) below.
- The empirical Monte Carlo simulation points and numerical plot figures in Figure 1
  (`main.tex:125–138`) are visualizations and are not formalized.

## Module Structure

- [Papers/arxiv_2103_02756.lean](Papers/arxiv_2103_02756/) — Umbrella export importing all modules.
- [Defs.lean](Papers/arxiv_2103_02756/Defs.lean) — Synchronous HK update, interaction graph `hkGraph`, `IsEpsTrivial`,
  `hkDiameter`, `IsConsensus`, `consensusEvent`, `SatisfiesStar`, `SatisfiesStarStar`, `unitBox`,
  `uniformBoxMeasure`, and Borel measurability lemmas.
- [ConnectedPreserving.lean](Papers/arxiv_2103_02756/ConnectedPreserving.lean) — Positive-negative coefficient matching
  (`pL1`), inter-agent distance bound (`pL2`), edge persistence (`pL3`), connected-preservation
  for `n ≤ 4` (`pL4`), and failure for `n ≥ 5` (`pL5`).
- [Consensus.lean](Papers/arxiv_2103_02756/Consensus.lean) — Consensus convergence for `ε`-trivial profiles, `ε / 2`-balls,
  persistent connectivity in real inner product spaces (via quadratic Lyapunov dissipation), and
  connected initial profiles with `n ≤ 4`.
- [MeasureBounds.lean](Papers/arxiv_2103_02756/MeasureBounds.lean) — Integral positivity (`pL6`), convexity under
  intersection and closure (`pL7`), Lebesgue measurability of convex sets (`pL8`), convex
  ball-intersection positivity (`pL9`), Theorem `pT1`, and Corollary `pCo1`.
- [OneDimOrder.lean](Papers/arxiv_2103_02756/OneDimOrder.lean) — Permutation equivariance, 1D order preservation (`pL10`),
  disconnected preservation (`pL11`), and the `1 ≤ n ≤ 4` consensus-connectivity equivalence.
- [OneDimStar.lean](Papers/arxiv_2103_02756/OneDimStar.lean) — Connectivity from `(*)`, strict inclusion of `ε`-triviality
  in `(*)`, counterexamples to 1-step `(*)` preservation at `n = 6, 7`, exact 1-step repair for
  `n = 4, 5`, Lemma `pL13` for `(**)`, and the remark fix at `main.tex:393`.
- [OneDimInvariants.lean](Papers/arxiv_2103_02756/OneDimInvariants.lean) — Disjunctive invariants `StarOrInv6` and
  `StarOrInv7`, inductive consensus repair for `4 ≤ n ≤ 7`, Theorem `pT2` on `ℝ` and
  `EuclideanSpace ℝ (Fin 1)`, and non-vacuity checks on `[0, 1]^6` and `[0, 1]^7`.
- [UniformOneDim.lean](Papers/arxiv_2103_02756/UniformOneDim.lean) — Ordered-simplex volumes, iterated `chainVol` integral
  representation, Corollary `pCo2` for `n = 2`, `n = 3`, and general `n ≥ 1` (`ε`-triviality,
  `ε / 2`-ball confinement, lower bound) on `uniformMeasure 0 1` and `uniformBoxMeasure 1`.
- [UniformOneDimFour.lean](Papers/arxiv_2103_02756/UniformOneDimFour.lean) — Three-regime evaluation of Corollary `pCo2`
  for `n = 4` (`ε ∈ (0, 1/3)`, `[1/3, 1/2)`, `[1/2, 1)`) on `uniformMeasure 0 1` and
  `uniformBoxMeasure 1`.

## Source Mapping

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2103_02756.*`) |
| :--- | :--- |
| HK dynamics, `N_i(t)`, `G(t)`, `δ`-triviality (L61–69) | `hkNeighbors`, `hkGraph`, `IsEpsTrivial`, `hkStep`, `hkTrajectory`, `isConsensus_of_isEpsTrivial` |
| Event `C`, conditions `(*)`, `(**)` (L71, L87–88) | `consensusEvent`, `SatisfiesStar`, `SatisfiesStarStar` |
| Theorem `pT1` (L72–82, L266–281) | `prob_consensus_ge_connected_of_le_four`, `prob_consensus_ge_integral_pos`, `probReal_consensus_pos` |
| Corollary `pCo1` (L84–86, L284–293) | `unitBox`, `uniformBoxMeasure`, `prob_consensus_uniformBox_ge` |
| Theorem `pT2` (L89–97, L395–398) | `prob_consensus_eq_connected_of_le_four_oneDim`, `prob_consensus_ge_satisfiesStar_oneDim`, `prob_consensus_bounds_oneDim` (and `P.real` / `EuclideanSpace ℝ (Fin 1)` variants) |
| Corollary `pCo2`, `n = 2` (L101–102, L403–410) | `probReal_consensus_uniform_fin_two`, `probReal_consensus_uniformBox_fin_two` |
| Corollary `pCo2`, `n = 3` (L103–109, L411–449) | `probReal_consensus_uniform_fin_three*`, `probReal_consensus_uniformBox_fin_three*` |
| Corollary `pCo2`, `n = 4` (L110–116, L450–541) | `probReal_consensus_uniform_fin_four*`, `probReal_consensus_uniformBox_fin_four*` |
| Corollary `pCo2`, general `n ≥ 1` (L117–123, L542–561) | `probReal_isEpsTrivial_uniform*`, `probReal_ball_uniform*`, `probReal_consensus_uniform_ge*` |
| Lemma `pL1` (L143–148) | `pos_neg_matching` |
| Lemma `pL2` (L151–173) | `dist_hkStep_le_of_adj` |
| Lemma `pL3` (L175–184) | `adj_hkStep_of_card_inter` |
| Lemma `pL4` (L186–211) | `connected_hkStep_of_le_four`, `isConnectedPreserving_of_le_four`, `connected_hkTrajectory_of_le_four` |
| Lemma `pL5` (L221–226) | `not_isConnectedPreserving_of_ge_five` |
| Lemma `pL6` (L229–235) | `setLIntegral_pos_of_pos`, `setIntegral_pos_of_pos` |
| Lemma `pL7` (L237–241) | `convex_iInter_of_convex`, `convex_inter_of_convex`, `convex_closure_of_convex` |
| Lemma `pL8` (L243–256) | `volume_frontier_eq_zero_of_convex`, `nullMeasurableSet_of_convex` |
| Lemma `pL9` (L258–263) | `volume_inter_ball_pos_of_convex` |
| Lemma `pL10` (L298–321) | `hkStep_le_hkStep_of_le`, `monotone_hkStep_of_monotone`, `orderStatistic_hkStep_eq` |
| Lemma `pL11` (L323–327) | `not_connected_hkStep_of_not_connected`, `not_isConsensus_of_not_connected_oneDim` |
| Unlabelled `(*)` lemma (L332–373) | `pL12_false_fin_six*`, `pL12_false_fin_seven*`, `satisfiesStar_hkStep_of_le_five`, `isConsensus_of_satisfiesStar_le_seven` |
| Observation `ε`-trivial `⊂neq (*)` (L374) | `isEpsTrivial_implies_satisfiesStar`, `exists_satisfiesStar_not_isEpsTrivial_of_ge_four` |
| Lemma `pL13` (L375–392) | `satisfiesStarStar_step_strict`, `satisfiesStarStar_hkStep`, `isConsensus_of_satisfiesStarStar` |
| Remark after `pL13` (L393) | `exists_isEpsTrivial_not_satisfiesStarStar_of_ge_four`, `exists_isEpsTrivial_not_satisfiesStarStar_and_eventually` |

## Formalization Notes

### 1. One-step preservation of `(*)` at `n = 6, 7` (Section 4, `main.tex:332–373`, `arXiv:2103.02756v1`)

The unlabelled lemma in Section 4 (`main.tex:332–373`; referred to as `pL12` in the formalization) states:

> For $4 \le n \le 7$, if $\mathscr{G}(t)$ satisfies $(\ast)$, then so does $\mathscr{G}(t + 1)$.

In the proof at `main.tex:369`, when adding the two worst-case endpoint gaps $\max (y_2' - y_1')$ and $\max (y_4' - y_3')$, the factor of $2$ multiplying $(m + 2)(n - m - 2)\epsilon$ was omitted, producing
$$\frac{(n - m - 2)(2m + 3)}{n(m + 2)}\epsilon$$
instead of the sharp bound
$$\frac{(n - m - 2)(3m + 5)}{n(m + 2)}\epsilon.$$
For $n = 4, 5$ ($m = 0$), the lemma still holds by a sharper case analysis on neighbor sets. However, for $n = 6$ ($m = 0$, ratio $5/3 > 1$) and $n = 7$ ($m = 1$, ratio $32/21 > 1$), one-step preservation of $(\ast)$ fails even when all opinions lie in $[0, 1]$.

All counterexamples and repairs are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Counterexamples (`Papers/arxiv_2103_02756/OneDimStar.lean`)**:
  - `Papers.arxiv_2103_02756.pL12_false_fin_six` (`ε = 1`, `![0, 9/10, 19/10, 19/10, 19/10, 2]`) and `Papers.arxiv_2103_02756.pL12_false_fin_six_of_pos` (arbitrary `ε > 0`).
  - `Papers.arxiv_2103_02756.pL12_false_fin_seven` (`ε = 1`, `![0, 0, 9/10, 19/10, 19/10, 19/10, 2]`) and `Papers.arxiv_2103_02756.pL12_false_fin_seven_of_pos` (arbitrary `ε > 0`).
- **Exact preservation for `n = 4, 5` (`Papers/arxiv_2103_02756/OneDimStar.lean`)**:
  - `Papers.arxiv_2103_02756.satisfiesStar_hkStep_of_le_five` and `Papers.arxiv_2103_02756.isConsensus_of_satisfiesStar_le_five`.
- **Inductive repair for `n = 6, 7` and downstream Theorem `pT2` (`Papers/arxiv_2103_02756/OneDimInvariants.lean`)**:
  - Defining `StarOrInv6 ε x := SatisfiesStar ε x ∨ InvLeft6 ε x ∨ InvRight6 ε x` and `StarOrInv7 ε x := SatisfiesStar ε x ∨ InvLeft7 ε x ∨ InvRight7 ε x`, one synchronous step preserves `StarOrInv6` (`starOrInv6_hkStep`, `0 ≤ ε`) and `StarOrInv7` (`starOrInv7_hkStep`), and every profile satisfying `StarOrInv6` / `StarOrInv7` is connected (`connected_of_starOrInv6`, `connected_of_starOrInv7`).
  - Consequently, `SatisfiesStar ε x₀` still implies `IsConsensus ε x₀` for `4 ≤ n ≤ 7` (`Papers.arxiv_2103_02756.isConsensus_of_satisfiesStar_le_seven`), preserving the downstream conclusion $P(\mathscr{C}) \ge P(\mathscr{G}(0)\text{ satisfies }(\ast))$ for $5 \le n \le 7$ in Theorem `pT2` (`Papers.arxiv_2103_02756.prob_consensus_ge_satisfiesStar_oneDim`), verified non-vacuous on `[0, 1]^6` and `[0, 1]^7` (`Papers.arxiv_2103_02756.pT2_nonvacuity_fin_six_seven`).

### 2. Time-index offset in the remark after Lemma `pL13` (Section 4, `main.tex:393`, `arXiv:2103.02756v1`)

At `main.tex:393`, after constructing `x₁(t) = 0`, `xᵢ(t) = ε` for `i > 1` (`n > 1`), which is `ε`-trivial at time `t` yet fails `(**)` at time `t`, the text states:

> Observe that $\mathscr{G}(s)$ satisfies $(\ast\ast)$ for all $s \ge t$.

Because $\mathscr{G}(t)$ does not satisfy $(\ast\ast)$, the claim holds for all $s \ge t + 1$ rather than $s \ge t$: after one synchronous step, all opinions collapse to a single common value, so every subsequent profile satisfies $(\ast\ast)$. Formalized in `Papers/arxiv_2103_02756/OneDimStar.lean` under standard Lean axioms via `Papers.arxiv_2103_02756.exists_isEpsTrivial_not_satisfiesStarStar_of_ge_four` (general `n ≥ 4`, `ε > 0`) and `Papers.arxiv_2103_02756.exists_isEpsTrivial_not_satisfiesStarStar_and_eventually` (`n = 4`, `ε = 1`, `![0, 1, 1, 1]`).
