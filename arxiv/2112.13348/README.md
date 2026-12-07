# Mixed Hegselmann-Krause Dynamics II (`arXiv:2112.13348`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hsin-Lun Li, *Mixed Hegselmann-Krause Dynamics II*
(`arXiv:2112.13348`, `main.tex`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

This note documents two discrepancies identified while formalizing Hsin-Lun Li,
*Mixed Hegselmann-Krause Dynamics II* (`main.tex`,
`arXiv:2112.13348`, DOI `10.3934/dcdsb.2022200`). Each item is paired with a compiling Lean 4
counterexample on the canonical carriers of `Papers.arxiv_2112_13348` in
`Papers/arxiv_2112_13348/ErrataCounterexamples.lean`, together with the amended formulation used
in the main convergence theorems.

### 1. Pair-interaction active set (`main.tex`, line 120)

- **Source statement**: In the standing assumptions for the nondeterministic mixed model
  (`main.tex`, line 120), the pair-interaction active edge set is written as
  $$U_t = \{(i, j) \in [n]^2 : \alpha_i(t) < 1 \text{ or } \alpha_j(t) < 1\},
    \qquad S \subset \{\text{all matchings in } G(0)\}.$$
- **Note**:
  1. Using a disjunction (`or`) rather than a conjunction (`and`) does not generally produce a
     matching (even on $K_3$ with $\alpha = (0, 1, 1)$, the active pair set is
     $\{\{0, 1\}, \{0, 2\}\}$, whose edges share vertex $0$).
  2. More substantively, even if $U_t$ is required to be a matching whose selected edges each have
     at least one non-stubborn endpoint ($\alpha_i(t) < 1 \lor \alpha_j(t) < 1$), Corollary 6
     (`main.tex`, lines 160–163) fails almost surely. On the path $P_3$ with
     $\epsilon = 1$, $1$-trivial initial profile $x_0 = (0, 1/2, 1)$, constant stubbornness
     $\alpha = (1, 0, 1)$ (so $\sup_t \max\{\alpha_i(t) : \alpha_i(t) < 1\} = 0 < 1$), and i.i.d.
     uniform matchings $U_t \in \{\{s(0, 1)\}, \{s(1, 2)\}\}$, agents $0$ and $2$ remain pinned at
     $0$ and $1$ while agent $1$ repeatedly moves above $1/2$ and then meets agent $0$, so almost
     surely the profile graph fails to be $1/4$-trivial for infinitely many $t$.
- **Verified counterexamples**:
  - `Papers.arxiv_2112_13348.not_isMatchingSet_or_stubborn_pairs`
  - `Papers.arxiv_2112_13348.ae_frequently_not_allComponentsDeltaTrivial_of_one_stubborn`
- **Formalization resolution**: `IsPairMixedHK` requires both endpoints of every selected matched
  edge to be non-stubborn (`matchingVerts (U t ω) = {i | α t ω i < 1}`, matching the Deffuant
  specialization on line 144). Under this condition, Theorem 5, Corollary 6, and Corollary 7 hold
  in full generality for arbitrary time-varying social graphs $G(t)$ and arbitrary asymmetric
  agent-dependent rates $\alpha_i(t)$ (`eventually_allComponentsDeltaTrivial_ae_of_pair`,
  `hittingTime_lt_top_ae_of_pair`, `tendsto_maxDist_zero_ae_of_pair`). Note also that in
  Corollary 7 (`main.tex`, line 165), the hypothesis that the update graph $\tilde{G}(t)$ is
  connected for infinitely many $t$ is inherently vacuous for pair interaction when $|V| \ge 3$
  (since matchings have maximum degree at most $1$ and cannot be connected on $3$ or more
  vertices); it is non-vacuous for $|V| \le 2$ (`tendsto_maxDist_zero_ae_deffuant_fin_two`) and
  for all $|V|$ under group interaction.

### 2. Clipped quadratic energy on incomplete or time-varying update graphs (`main.tex`, Lemma 8, lines 176–181, and Equation (2), line 263)

- **Source statement**: Lemma 8 (citing Hsin-Lun Li, *Mixed Hegselmann-Krause Dynamics*, 2021)
  states for $Z(t) = \sum_{i, j \in [n]} \|x_i(t) - x_j(t)\|^2 \wedge \epsilon^2$ that $Z$ is
  nonincreasing in $t$ and satisfies
  $$Z(t) - Z(t+1) \ge 4 \sum_{i \in [n]}
    \left(1 + |\mathscr{N}_i(t)| \frac{\alpha_i(t)}{1 - \alpha_i(t)}
      \mathbf{1}\{\alpha_i(t) < 1\}\right) \|x_i(t) - x_i(t+1)\|^2,$$
  and the proof of Theorem 5 telescopes this into Equation (2) (line 263):
  $$n^2 \epsilon^2 \ge 4 \sum_{t \ge 0} \sum_{i \in [n],\, \alpha_i(t) < 1} \|x_i(t) - x_i(t+1)\|^2.$$
- **Note**:
  1. The inequality for the unweighted complete-pair sum $Z(t)$ holds when the update graph is
     complete ($\tilde{G}(t) = K_n$, as in the deterministic mixed HK model), and generalizes
     verbatim to any fixed update graph $\tilde{G}$ when the sum is restricted to edges of
     $\tilde{G}$
     ($Z_{\tilde{G}}(t) = \sum_{(i, j) \in \tilde{E}} \|x_i(t) - x_j(t)\|^2 \wedge \epsilon^2$,
     formalized as `graphClippedEnergy`). However, $Z(t)$ itself can strictly increase in a single
     step whenever $\tilde{G}(t)$ is incomplete, because an active pair $\{i, j\}$ moving together
     can move away from a third non-adjacent agent $k$ with $\|x_i - x_k\| < \epsilon$. On $P_3$
     with $\epsilon = 1$, $x_0 = (0, 1/5, -9/10)$, and $\alpha = (0, 0, 0)$ (synchronous HK on the
     connected path $P_3$) or $\tilde{E} = \{s(0, 1)\}$ and $\alpha = (0, 0, 1)$ (classical
     Deffuant with $\mu = 1/2$), one step yields $Z(0) = 37/10 < 4 = Z(1)$.
  2. When the social graph $G(t)$ varies over time, the telescoped bound Equation (2)
     itself can fail with positive probability even for the asynchronous HK model.
     On `Fin 3` with $\epsilon = 1$, $x_0 = (0, 2/3, 1)$, and $G(t)$ alternating between
     $\{s(0, 1)\}$ (even $t$) and $\{s(1, 2)\}$ (odd $t$), on the cylinder event
     $\{\omega : \forall t < 82,\, \omega_t = 1\}$ of probability $3^{-82} > 0$, agent $1$
     oscillates between $2/3$ and $1/3$ at every step, giving
     $4 \sum_{t < 82} \sum_i \|x_i(t) - x_i(t+1)\|^2 = 328/9 > 9 = 3^2 \cdot 1^2$.
- **Verified counterexamples**:
  - `Papers.arxiv_2112_13348.quadraticClippedEnergy_lt_step_of_connected_incomplete`
  - `Papers.arxiv_2112_13348.quadraticClippedEnergy_lt_step_of_deffuant`
  - `Papers.arxiv_2112_13348.exists_asyncHK_timeVarying_sum_norm_sub_sq_gt`
- **Formalization resolution**:
  - Lemma 8 is proved both for the complete graph (`quadraticClippedEnergy_sub_step_ge_of_top`) and
    in generalized form for any fixed update graph $\tilde{G}$ (`graphClippedEnergy_sub_step_ge`,
    `sum_norm_sub_trajectory_sq_le`).
  - For **group interaction on any constant social graph $G$** (including both synchronous and
    asynchronous HK), Theorem 5, Corollary 6, and Corollary 7 are proved via `graphClippedEnergy`,
    independent factorization of $(1 - \alpha_i(t))^2$, Lemma 13 at $\alpha = 0$, and the First
    Borel–Cantelli lemma (`eventually_allComponentsDeltaTrivial_ae_of_group_const`,
    `hittingTime_lt_top_ae_of_group_const`, `tendsto_maxDist_zero_ae_of_group_const`).
  - For **group interaction on arbitrary time-varying social graphs $G(t)$** (including both
    synchronous and asynchronous HK without completeness or full-participation assumptions) and
    **pair interaction in full time-varying asymmetric generality**, Theorem 5, Corollary 6, and
    Corollary 7 are proved without Lemma 8 via the type-symmetric weighted-order-statistic Lyapunov
    functional `coordWeightedEnergy` (`TypeSymmetricLyapunov.lean`, `Convergence.lean`).

## Source & Attribution

- **Title**: *Mixed Hegselmann-Krause Dynamics II*
- **Author(s)**: Hsin-Lun Li
- **Copyright**: Copyright © 2021 Hsin-Lun Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13348 (`arXiv:2112.13348v1`); *Discrete and Continuous Dynamical Systems - B*, DOI: https://doi.org/10.3934/dcdsb.2022200
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All compiled definitions (Definitions 1–4), update equation (Equation (1)), spectral and energy
lemmas (Lemmas 8–13), main convergence results (Theorem 5, Corollaries 6 and 7), and concrete
model specializations (synchronous Hegselmann–Krause, asynchronous Hegselmann–Krause, and Deffuant)
are formalized inside `namespace Papers.arxiv_2112_13348` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms.

Two source discrepancies in `main.tex` are documented in
`## Formalization Notes` with compiling counterexamples in
`Papers/arxiv_2112_13348/ErrataCounterexamples.lean`:

1. **Pair-interaction active set (`main.tex`, line 120)**: requiring both endpoints of every
   matched edge to be non-stubborn (`matchingVerts (U t ω) = {i | α t ω i < 1}`) rather than at
   least one (`α_i < 1 ∨ α_j < 1`), under which Theorem 5, Corollary 6, and Corollary 7 hold in
   full generality for **arbitrary time-varying social graphs `G : ℕ → SimpleGraph V`** and
   **arbitrary asymmetric agent-dependent rates `α_i(t)`** (including the Deffuant model).
2. **Clipped quadratic energy on incomplete or time-varying update graphs (`main.tex`, Lemma 8
   and Equation (2))**: Lemma 8 holds for the complete update graph
   (`G_tilde = ⊤`) and generalizes verbatim to any fixed update graph `G_tilde` via
   `graphClippedEnergy`, while Equation (2) can fail with positive probability on time-varying
   asynchronous graphs. Consequently:
   - **Group interaction on arbitrary constant social graphs `G : SimpleGraph V`** (Theorem 5,
     Corollary 6, Corollary 7) is proved via `graphClippedEnergy`, independent factorization of
     `(1 - α_i(t)) ^ 2`, Lemma 13 at `α = 0`, and the First Borel–Cantelli lemma (`*_of_group_const`,
     `*_asyncHK`, `*_syncHK`).
   - **Group interaction on arbitrary time-varying social graphs `G : ℕ → SimpleGraph V`**
     (Theorem 5, Corollary 6, Corollary 7) is proved in **full generality**—covering both
     synchronous and asynchronous HK without completeness or full-participation assumptions—via the
     expected one-step drop of the weighted-order-statistic Lyapunov functional `coordWeightedEnergy`
     (`integral_coordWeightedEnergy_sub_mixedHKStep_ge`), product-measure factorization, and the
     First Borel–Cantelli lemma (`*_of_group`, `*_asyncHK_timeVarying`, `*_syncHK_timeVarying`).
   - **Pair interaction on arbitrary time-varying social graphs with arbitrary asymmetric
     agent-dependent rates** is proved via the pathwise one-step drop of `coordWeightedEnergy`
     (`*_of_pair`, `*_deffuant`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/SpectralGraph/LaplacianCheeger.lean` | Reusable spectral-graph prerequisites: generalized Laplacians (`SimpleGraph.IsGenLaplacian`), Perron–Frobenius simplicity/positivity, Courant–Fischer variational characterization, Cheeger's inequality ($2 i(G) \ge a(G) \ge i(G)^2 / (2 \Delta(G)) > 2 / |V|^3$), and Laplacian Gram coercivity (`SimpleGraph.mul_algebraicConnectivity_sq_le_diagonal_lapMatrix_gram`). |
| `Papers/arxiv_2112_13348/Graphs.lean` | Definitions 1–3: `opinionGraph`, `profileGraph`, `IsDeltaTrivial`, `IsDeltaTrivialOn`, `AllComponentsDeltaTrivial`, `matchingGraph`, `matchingVerts`, `edgeMatchingSubgraph`, and bridge from `SimpleGraph.IsMatchingSet` (`PaperLib.Combinatorics.Domination.Basic`) to `SimpleGraph.Subgraph.IsMatching`. |
| `Papers/arxiv_2112_13348/Dynamics.lean` | Equation (1): `closedProfileNeighbors`, `opinionAvgMatrix`, `mixedHKMatrix`, `one_sub_mixedHKMatrix_eq_lapMatrix`, `mixedHKStep`, `norm_sub_mixedHKStep_sq_eq`, `maxDist`, `mixedHKTrajectory`, `IsDeltaTrivial.mixedHKTrajectory`, `hittingTime`. |
| `Papers/arxiv_2112_13348/Models.lean` | Stochastic models `IsGroupMixedHK`, `IsPairMixedHK`, `activeAgents`, `maxActiveStubbornness`, `discreteSupport`, `groupUpdateGraph`, `pairUpdateGraph`, trajectory measurability, and concrete specializations `syncHKStubbornness` / `isGroupMixedHK_syncHK`, `asyncHKMeasure` / `asyncHKStubbornness` / `isGroupMixedHK_asyncHK`, and `deffuantMeasure` / `deffuantMatching` / `deffuantStubbornness` / `isPairMixedHK_deffuant` / `mixedHKStep_deffuant_{left,right,other}`. |
| `Papers/arxiv_2112_13348/EnergyAndSpectral.lean` | Definition 4 and Lemmas 8–13: `perronFrobenius_generalizedLaplacian`, `courantFischer_symmetric`, `cheeger_inequality`, `laplacian_gram_spectrum`, `quadraticClippedEnergy`, `graphClippedEnergy`, `graphClippedEnergy_sub_step_ge`, `quadraticClippedEnergy_sub_step_ge_of_top`, `sum_norm_sub_trajectory_sq_le`, `sum_norm_sub_mixedHKStep_sq_gt_of_not_isDeltaTrivialOn`, `sum_norm_sub_mixedHKStep_sq_gt_of_pair`. |
| `Papers/arxiv_2112_13348/TypeSymmetricLyapunov.lean` | Exponentially weighted sorted-order-statistic Lyapunov functional `sortedWeightedSum` and `coordWeightedEnergy`, pathwise one-step drop `coordWeightedEnergy_sub_mixedHKStep_ge`, deterministic time-varying convergence `eventually_allComponentsDeltaTrivial_of_eventually_typeSymmetric`, and expected one-step drop `integral_coordWeightedEnergy_sub_mixedHKStep_ge`. |
| `Papers/arxiv_2112_13348/Convergence.lean` | Theorem 5, Corollary 6, and Corollary 7 for constant-graph group interaction (`*_of_group_const`, `*_asyncHK`, `*_syncHK`), full-generality time-varying group interaction (`*_of_group`, `*_asyncHK_timeVarying`, `*_syncHK_timeVarying`), and full-generality time-varying asymmetric pair interaction (`*_of_pair`, `*_deffuant`). |
| `Papers/arxiv_2112_13348/ErrataCounterexamples.lean` | Compiling counterexamples for `## Formalization Notes`: `not_isMatchingSet_or_stubborn_pairs`, `ae_frequently_not_allComponentsDeltaTrivial_of_one_stubborn`, `quadraticClippedEnergy_lt_step_of_connected_incomplete`, `quadraticClippedEnergy_lt_step_of_deffuant`, `exists_asyncHK_timeVarying_sum_norm_sub_sq_gt`. |
| `Papers/arxiv_2112_13348.lean` | Root entrypoint re-exporting all modules of `Papers.arxiv_2112_13348`. |

## Source-to-Lean Map

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2112_13348` (or `PaperLib`) |
|:--- |:--- |
| Definition 1 (L84–90) | `opinionGraph`, `profileGraph`, `groupUpdateGraph`, `pairUpdateGraph` |
| Definition 2 (L92–94) | `IsDeltaTrivial`, `IsDeltaTrivialOn`, `AllComponentsDeltaTrivial` |
| Definition 3 (L96–98) | `SimpleGraph.IsMatchingSet`, `edgeMatchingSubgraph`, `isMatching_edgeMatchingSubgraph_iff` |
| Definition 4 (L100–107) | `SimpleGraph.IsGenLaplacian`, `SimpleGraph.lapMatrix` |
| Model & Eq. (1) (L109–146) | `mixedHKMatrix`, `mixedHKStep`, `mixedHKTrajectory`, `IsGroupMixedHK`, `IsPairMixedHK`, `isGroupMixedHK_syncHK`, `isGroupMixedHK_asyncHK`, `isPairMixedHK_deffuant`, `mixedHKStep_deffuant_{left,right,other}` |
| Theorem 5 (L154–157, 256–284) | `hittingTime`, `hittingTime_lt_top_ae_of_group_const`, `hittingTime_lt_top_ae_of_group`, `hittingTime_lt_top_ae_of_pair`, `hittingTime_lt_top_ae_asyncHK`, `hittingTime_lt_top_ae_asyncHK_timeVarying`, `hittingTime_lt_top_ae_deffuant` |
| Corollary 6 (L160–163, 286–301) | `eventually_allComponentsDeltaTrivial_ae_of_group_const`, `eventually_allComponentsDeltaTrivial_ae_of_group`, `eventually_allComponentsDeltaTrivial_ae_of_pair`, `eventually_allComponentsDeltaTrivial_ae_asyncHK`, `eventually_allComponentsDeltaTrivial_ae_asyncHK_timeVarying`, `eventually_allComponentsDeltaTrivial_ae_deffuant` |
| Corollary 7 (L164–167) | `tendsto_maxDist_zero_of_eventually_allComponentsDeltaTrivial`, `tendsto_maxDist_zero_ae_of_group_const`, `tendsto_maxDist_zero_ae_of_group`, `tendsto_maxDist_zero_ae_of_pair`, `tendsto_maxDist_zero_ae_syncHK`, `tendsto_maxDist_zero_ae_asyncHK`, `tendsto_maxDist_zero_ae_asyncHK_timeVarying`, `tendsto_maxDist_zero_ae_syncHK_timeVarying`, `tendsto_maxDist_zero_ae_deffuant_fin_two` |
| Lemma 8 (L176–181) | `quadraticClippedEnergy_sub_step_ge_of_top`, `graphClippedEnergy_sub_step_ge`, `sum_norm_sub_trajectory_sq_le` |
| Lemma 9 (L183–187) | `perronFrobenius_generalizedLaplacian` |
| Lemma 10 (L188–193) | `courantFischer_symmetric` |
| Lemma 11 (L194–200) | `cheeger_inequality` |
| Lemma 12 (L202–208) | `laplacian_gram_spectrum` |
| Lemma 13 (L211–254) | `sum_norm_sub_mixedHKStep_sq_gt_of_not_isDeltaTrivialOn`, `sum_norm_sub_mixedHKStep_sq_gt_of_not_allComponentsDeltaTrivial`, `sum_norm_sub_mixedHKStep_sq_gt_of_pair` |
