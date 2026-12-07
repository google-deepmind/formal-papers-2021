# The Complexity of Iterated Reversible Computation (`arXiv:2112.11607`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Eppstein, *The Complexity of Iterated Reversible Computation*,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Complexity of Iterated Reversible Computation*
- **Author(s)**: David Eppstein
- **Copyright**: Copyright © 2023 David Eppstein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11607 (`arXiv:2112.11607v4`); DOI: https://doi.org/10.46298/theoretics.23.10; TheoretiCS, Volume 2 (December 26, 2023) theoretics:9072
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Theorem Mapping

All numbered definitions, observations, lemmas, and theorems in `reversible.tex`
are formalized under `namespace Papers.arxiv_2112_11607` and exported by `Papers/arxiv_2112_11607.lean`:

| Paper Item (`reversible.tex`) | Lean 4 Declaration (`Papers.arxiv_2112_11607.*`) | Module |
| :--- | :--- | :--- |
| Obs. 1 (`obs:non-universal`, L108) | `obs_non_universal` | `ReversibleCircuits.lean` |
| Lem. 2 (`lem:invertible-to-reversible`, L120) | `lem_invertible_to_reversible` | `ReversibleSimulation.lean` |
| Def. 3 (`def:9`, L157) | `IBClass`, `IB_canon` | `ComplexityClasses.lean` |
| Obs. 4 (`obs:invertible-to-reversible`, L172) | `obs_invertible_to_reversible` | `ComplexityClasses.lean` |
| Lem. 5 (`lem:reduction-equivalence`, L180) | `lem_reduction_equivalence`, `lem_reduction_equivalence_core` | `ComplexityClasses.lean`, `ReductionEquivalence.lean` |
| Obs. 6 (`obs:inversion-by-iteration`, L208) | `obs_inversion_by_iteration` | `ComplexityClasses.lean` |
| Lem. 7 (`lem:iterated-inversion`, L230) | `lem_iterated_inversion` | `ComplexityClasses.lean` |
| Thm. 1 (`thm:6way`, L250) | `thm_6way` | `ComplexityClasses.lean` |
| Obs. 8 (`obs:fp-pspace`, L261) | `obs_fp_pspace` | `ComplexityClasses.lean` |
| Obs. 9 (`obs:circuit-completeness`, L271) | `obs_circuit_completeness` | `CircuitCompleteness.lean` |
| Def. 10 (L310) | `ImplicitGraphFamily`, `leafProblem` | `ImplicitForests.lean` |
| Thm. 2 (`thm:leaf-in-bif`, L317) | `thm_leaf_in_bif` | `ImplicitForests.lean` |
| Thm. 3 (`thm:FPPS`, L337) | `thm_FPPS` | `FPPSPACEEquiv.lean` |
| Thm. 4 (`thm:bbm-hardness`, L368) | `thm_bbm_hardness` | `BilliardBall.lean` |
| Lem. 11 (`lem:firing-squad`, L414) | `lem_firing_squad` | `OneDimRCA.lean` |
| Obs. 12 (`obs:noq`, L423) | `obs_noq` | `OneDimRCA.lean` |
| Lem. 13 (`lem:strobe-automaton`, L430) | `lem_strobe_automaton` | `StrobeAutomaton.lean` |
| Lem. 14 (`lem:strobe`, L454) | `lem_strobe`, `lem_strobe_pca` | `StrobeAutomaton.lean` |
| Thm. 5 (`thm:dim-redux`, L479) | `thm_dim_redux` | `OneDimRCADimRedux.lean` |
| Thm. 6 (`thm:1d-rca-completeness`, L494) | `thm_1d_rca_completeness` | `OneDimRCAComplete.lean` |
| Def. 15 (L542) | `PLPiece`, `PLMap`, `PLBijection` | `PiecewiseLinear.lean` |
| Obs. 16 (`obs:plb-poly`, L546) | `obs_plb_poly` | `PiecewiseLinearPoly.lean` |
| Lem. 17 (`lem:compose-plb`, L562) | `lem_compose_plb` | `PiecewiseLinear.lean` |
| Obs. 18 (`obs:rot`, L576) | `obs_rot` | `PiecewiseLinear.lean` |
| Lem. 19 (`lem:plb-permute`, L593) | `lem_plb_permute` | `PiecewiseLinearPermute.lean` |
| Thm. 7 (`thm:plb-complete`, L618) | `thm_plb_complete` | `PiecewiseLinearComplete.lean` |
| Defs. 20–21 (L648, L652) | `TriangulatedSurface`, `NormalCurve` | `IntervalExchange.lean` |
| Obs. 22 (L658) | `obs_normal_coords` | `IntervalExchange.lean` |
| Obs. 23 (`obs:normal-bit-complexity`, L681) | `obs_normal_bit_complexity` | `IntervalExchange.lean` |
| Def. 24 (L694) | `WeightedIIET`, `iietIterProblem` | `IntervalExchange.lean`, `IntervalExchangePoly.lean` |
| Thm. 8 (`thm:integer-exchange`, L711) | `thm_integer_exchange` | `IntervalExchangePoly.lean` |

## Formalization Notes

- **Lemma 14 (`lem:strobe`, `reversible.tex:454`) — global reversibility on non-uniform strobe configurations**:
  In the proof of Lemma 14 in `arXiv:2112.11607`, two arbitrary 1D reversible cellular automata
  $R_1, R_2$ are combined by letting each cell inspect its local strobe state and apply $R_1$ when
  lit and $R_2$ otherwise (`strobeRuleFwd`). On every strobe-uniform configuration (in particular,
  on every configuration reachable from the periodic strobe initialization of Lemma 13), this
  combined rule and its reverse (`strobeRuleInv`) are exact mutual inverses; this is proved as
  `Papers.arxiv_2112_11607.lem_strobe`. However, if $R_1$ and $R_2$ are arbitrary non-partitioning
  reversible rules (for instance, left-shift and right-shift on `Bool`), the pointwise switch
  `strobeRuleFwd` is not globally injective on arbitrary *non-uniform* strobe configurations where
  lit and unlit cells coexist on the tape; this is witnessed by the compiling theorem
  `Papers.arxiv_2112_11607.strobeRuleFwd_not_injective_nonuniform`. To ensure the 1D reversible
  cellular automata in Theorem 5 (`thm:dim-redux`) and Theorem 6 (`thm:1d-rca-completeness`) are
  *unconditionally* globally reversible on all bi-infinite and finite periodic configurations
  (without restricting to strobe-uniform tapes), we also formalize the unconditionally reversible
  partitioning-automaton strobing construction (`Papers.arxiv_2112_11607.strobePCA`,
  `Papers.arxiv_2112_11607.lem_strobe_pca`) and construct `Papers.arxiv_2112_11607.dimReduxRCA`
  as a composition of five unconditionally globally reversible 1D layers whose Margolus block layer
  activates only on globally disjoint matched pairs.
