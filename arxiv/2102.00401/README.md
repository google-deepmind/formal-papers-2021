# Sensitive group actions on regular curves of almost $\leq n$ order (`arXiv:2102.00401v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sensitive group actions on regular curves of almost $\leq n$ order*
- **Author(s)**: Suhua Wang, Enhui Shi, Hui Xu, Zhiwen Xie
- **Copyright**: Copyright © 2021 Suhua Wang, Enhui Shi, Hui Xu, Zhiwen Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00401v1 (`arXiv:2102.00401v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, and theorems of `arXiv:2102.00401v1` (`sensitive-nilpotent-group.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Main Theorem (`Theorem 1.2`)**: Let $X$ be a regular curve (compact connected metric space with a basis of open sets having finite boundary) of almost $\leq n$ order for some positive integer $n$, and let $G$ be a group acting continuously and sensitively on $X$. Then:
  1. $G$ admits a semi ping-pong configuration $(D, B_1, B_2, g_1, g_2)$ with separated nonempty open target sets $B_1, B_2 \subseteq D$ (`exists_semiPingPong_of_isSensitive`);
  2. $G$ contains a free noncommutative subsemigroup of rank $2$ (via an injective semigroup homomorphism `FreeSemigroup Bool →ₙ* G`, `mainTheorem`);
  3. the action $(X, G)$ has positive Ghys–Langevin–Walczak geometric entropy (`HasPositiveGeometricEntropy` in `mainTheorem`, and `0 < geometricEntropy G X S` for any symmetric generating set `S` when `G` is finitely generated in `mainTheorem_fg`);
  4. $G$ cannot be nilpotent (`¬ Group.IsNilpotent G`).
- **Intended-domain non-vacuity**: Verified jointly on the closed unit interval `[0, 1]` (`unitInterval_joint_hypotheses`), proving both `TopologicalSpace.IsRegularCurveOfAlmostOrderLe unitInterval 2` and `IsSensitive (unitInterval ≃ₜ unitInterval) unitInterval`, yielding `¬ Group.IsNilpotent (unitInterval ≃ₜ unitInterval)`.

## Section-to-Module Map

| Paper Section | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1 | Continuous actions, topological transitivity, transitive points, sensitivity | `Papers/arxiv-2102.00401/Preliminaries.lean` | `IsTopologicallyTransitiveOn`, `IsTopologicallyTransitive`, `isTopologicallyTransitive_iff_mulAction`, `IsTransitivePtOn`, `IsTopologicallyTransitiveOn.exists_isTransitivePtOn`, `isTopologicallyTransitiveOn_iff_exists_isTransitivePtOn`, `IsSensitive` |
| Section 2.2 | Geometric entropy, semi ping-pong, entropy positivity, nilpotent obstruction | `Papers/arxiv-2102.00401/Preliminaries.lean` & `PaperLib/GroupTheory/Semigroup/PingPong.lean` | `geometricEntropy`, `HasPositiveGeometricEntropy`, `semiPingPong_geometricEntropy_pos`, `MulAction.IsSemiPingPong`, `Group.not_injective_freeSemigroup_of_isNilpotent` |
| Section 2.3 | Regular curves, order $\leq n$, almost order $\leq n$, local connectedness, Boundary Bumping Theorem (`Theorem 2.1`) | `Papers/arxiv-2102.00401/Preliminaries.lean` & `PaperLib/Topology/Connected/RegularCurve.lean` | `TopologicalSpace.IsRegularCurve`, `TopologicalSpace.IsRegularCurveOfAlmostOrderLe`, `TopologicalSpace.IsRegularCurve.locallyConnectedSpace`, `boundaryBumping` |
| Section 3 | `Lemma 3.1`, `Proposition 3.2` | `Papers/arxiv-2102.00401/RegularCurves.lean` | `exists_connected_isOpen_subset_dist_frontier_ge_and_diam_ge`, `exists_isOpen_frequently_subset_of_regularCurve` |
| Section 4 | `Lemma 4.1`, `Proposition 4.2` | `Papers/arxiv-2102.00401/SensitivityTransitivity.lean` | `exists_finite_sep_connectedComponent_diam_le`, `exists_invariant_isOpen_isTopologicallyTransitive` |
| Section 5 & Section 1 | Existence of semi ping-pong, `Theorem 1.2`, and `[0, 1]` non-vacuity witness | `Papers/arxiv-2102.00401/MainTheorem.lean` | `exists_semiPingPong_of_isSensitive`, `mainTheorem`, `mainTheorem_fg`, `mainTheorem_hom`, `unitInterval_joint_hypotheses` |

## Formalization Notes

- **Theorem numbering**: In the compiled PDF of `arXiv:2102.00401v1`, `Question 1.1` and the main theorem share the `thm` counter, so the main theorem is numbered **Theorem 1.2**.
- **Implicit non-emptiness and separation conventions**:
  - `TopologicalSpace.IsRegularCurveOfAlmostOrderLe` (Section 2.3) and `exists_invariant_isOpen_isTopologicallyTransitive` (Proposition 4.2) make `V.Nonempty` explicit, matching the paper's abstract, Section 5 usage, and the proof of Proposition 4.2 (`Int(closure(Ga)) ≠ ∅`).
  - `MulAction.IsSemiPingPong` includes `A.Nonempty` (matching `D.Nonempty` in Section 5), and `semiPingPong_geometricEntropy_pos` / `semiPingPong_geometricEntropy_pos_subgroup` make explicit the positive metric separation `ε₀ > 0` between target sets `B₁` and `B₂` (which holds automatically in Section 5 when `B₁, B₂` are chosen as separated open balls).
- **Geometric entropy for general groups**: Because geometric entropy is defined in Section 2.2 for finitely generated groups with a symmetric generating set `S` containing `1`, `mainTheorem` expresses positive geometric entropy via `HasPositiveGeometricEntropy` (existence of a finitely generated subgroup `H ≤ G` and finite symmetric generating set `S ⊆ H` containing `1` with positive geometric entropy), alongside the direct finitely generated specialization `mainTheorem_fg` and homomorphism formulation `mainTheorem_hom`.
