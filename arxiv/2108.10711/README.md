# Layered Area-Proportional Rectangle Contact Representations (`arXiv:2108.10711`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Nöllenburg, Anaïs Villedieu, and Jules Wulms,
*Layered Area-Proportional Rectangle Contact Representations* (`arXiv:2108.10711v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorem or conjecture axioms.

## Scope Summary

All three theorems and supporting constructions in `main.tex`
(Sections 1–3 and Appendices A–C) are formalized in `namespace Papers.arxiv_2108_10711`:

- **Section 2 / Appendix A — Theorem 1 (area minimization via min-cost flow):**
  repaired and proved unconditionally (`theorem_flow_repaired`, `exists_minCostAreaFlow`) for every
  flow supply `B ≥ G.totalWidth`, paired with a 6-vertex counterexample
  (`flowCounterexample_infeasible_original`) demonstrating that the paper's original supply
  `b(s) = w_max · K` can render the network infeasible.
- **Section 3.1 / Appendix B — Theorem 2 (two-layer Algorithm $\mathcal{A}$):**
  all sound definitions and structural properties of Algorithm $\mathcal{A}$ are proved
  (`initial_fan_dichotomy`, `vertEdge_card`, `numEdges_eq`, `algA_isValid`, `algAWith_isValid`),
  and the contact-maximality claim of Theorem 2 is **refuted** by a mechanized 7-vertex
  counterexample under all standing hypotheses and both tie-breaking conventions
  (`theorem_2layer_refuted`), paired with a 6-vertex tie-breaking counterexample
  (`theorem_2layer_tiebreak_refuted`) and a 5-vertex standing-hypothesis witness where Algorithm
  $\mathcal{A}$ succeeds (`algA_positive_witness`). No downstream result in the paper depends on
  Theorem 2.
- **Section 3.2 / Appendix C — Theorem 3 (ILP model for contact maximization):** proved
  unconditionally (`theorem_ilp_optimal`, `exists_optimal_ilpSolution`) under the standing width
  bound `∀ v, ε ≤ G.vWidth v` and sufficient big-`M` bound `G.totalWidth ≤ M`, together with
  sharpness counterexamples for both hypotheses (`ilp_width_lt_eps_counterexample`,
  `ilp_small_M_counterexample`) and a 3-layer (`L = 3`) non-vacuity witness
  (`threeLayerILPWitness_optimal`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2108_10711.Defs` | Internally triangulated strips (`TriangulatedStrip`), `LayeredGraph`, `Representation`, `IsValid` (`F_L`/`F_R`), `totalGapLength`, `IsAreaMinimal`, `realizedContacts`, `IsContactMaximal`. |
| `Papers.arxiv_2108_10711.Compactification` | Difference-constraint digraph (`ConstraintArc`), acyclicity, Bellman–Ford solver, and compactification into `[0, G.totalWidth]`. |
| `Papers.arxiv_2108_10711.AreaFlowNet` | Min-cost flow network (`areaNetwork`, `FeasibleAreaFlow`, `IsMinCostAreaFlow`) on `TauCeti.Network` / `TauCeti.BoundedFlow`, and flow-to-representation extraction (`reprOfFlow`). |
| `Papers.arxiv_2108_10711.AreaMinimization` | `flowOfRepr`, repaired Theorem 1 (`theorem_flow_repaired`), original-supply counterexample (`flowCounterexample_infeasible_original`), and positive-gap witness (`positiveGapWitness_minCost`). |
| `Papers.arxiv_2108_10711.TwoLayerAlg` | `TwoLayerGraph`, fan/T-vertex dichotomy (`initial_fan_dichotomy`), planar edge counts (`vertEdge_card`, `numEdges_eq`), Algorithm $\mathcal{A}$ (`algA`, `algAWith`), and validity (`algA_isValid`). |
| `Papers.arxiv_2108_10711.TwoLayerRefutation` | Counterexample refutations of Theorem 2 (`theorem_2layer_refuted`, `theorem_2layer_tiebreak_refuted`) and non-vacuity witness (`algA_positive_witness`). |
| `Papers.arxiv_2108_10711.ILP` | ILP model (`ILPSolution`), Theorem 3 (`theorem_ilp_optimal`), sharpness counterexamples, and 3-layer witness (`threeLayerILPWitness_optimal`). |

## Paper-to-Lean Declaration Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2108_10711.*`) | Status |
| :--- | :--- | :--- |
| Problem model, strip triangulation, gaps & contacts (`main.tex:114–132`) | `TriangulatedStrip`, `LayeredGraph`, `Representation`, `IsValid`, `totalGapLength`, `realizedContacts` | Faithful |
| Flow network construction (`main.tex:141–148`, Appendix A `main.tex:265–286`) | `areaNetwork`, `FeasibleAreaFlow`, `IsMinCostAreaFlow`, `reprOfFlow`, `flowOfRepr` | Repaired supply `B ≥ G.totalWidth` |
| Theorem 1 (`main.tex:157–159`) | `theorem_flow_repaired`, `exists_minCostAreaFlow`, `flowCounterexample_infeasible_original` | Repaired (see Formalization Notes) |
| Bounding-box feasibility characterization (`main.tex:174–179`) | `exists_feasibleAreaFlow_iff_exists_validRepr_fitsInBox` | Faithful |
| Fan / T-vertex dichotomy & planar edge count (`main.tex:188–190, 220, 328`) | `TwoLayerGraph.initial_fan_dichotomy`, `TwoLayerGraph.vertEdge_card`, `TwoLayerGraph.numEdges_eq` | Faithful |
| Algorithm $\mathcal{A}$ validity (`main.tex:190–197`) | `algA`, `algAWith`, `algA_isValid`, `algAWith_isValid` | Faithful |
| Theorem 2 (`main.tex:202–204`, Appendix B `main.tex:289–329`) | `theorem_2layer_refuted`, `theorem_2layer_tiebreak_refuted`, `algA_positive_witness` | Refuted (see Formalization Notes) |
| ILP formulation Eqs. (1)–(7) (`main.tex:235–257`, Appendix C `main.tex:347–376`) | `ILPSolution`, `ILPSolution.ilpObjective`, `ILPSolution.IsOptimal` | Faithful |
| Theorem 3 (Appendix C `main.tex:379–381`) | `theorem_ilp_optimal`, `exists_optimal_ilpSolution`, `threeLayerILPWitness_optimal` | Faithful (explicit `∀ v, ε ≤ w_v`, `totalWidth ≤ M`) |

## Formalization Notes

1. **Flow-network supply bound in Theorem 1 (`main.tex:145, 157–159, 163, 269`,
   `arXiv:2108.10711`):** The source construction sets the flow supply to $b(s) = w_{\max} \cdot K$,
   where $w_{\max}$ is the maximum rectangle width and $K$ is the maximum number of vertices per
   layer. However, the embedding-preserving $F_L / F_R$ constraints across adjacent layers can force
   the overall horizontal span of every valid representation to exceed $w_{\max} \cdot K$. On the
   6-vertex, 2-layer graph `flowCounterexampleGraph` (`n₀ = n₁ = 3`, widths `(2, 2, 1)` and
   `(1, 2, 2)`), $w_{\max} \cdot K = 6$, a valid zero-gap representation exists in `[0, 8]`
   (`flowCounterexample_zeroGap`), yet every valid representation has span at least `8` and the
   flow network at supply `6` admits no feasible flow (`flowCounterexample_infeasible_original`).
   Replacing $w_{\max} \cdot K$ by any supply $B \ge \sum_{v \in V} w_v$ (`G.totalWidth`) suffices
   for every layered graph via Bellman–Ford compactification (`exists_valid_fitsInBox_le_totalGap`),
   and yields the repaired Theorem 1 (`theorem_flow_repaired`, `exists_minCostAreaFlow`), witnessed
   on a non-zero minimum-gap instance in `positiveGapWitness_minCost` (minimum cost `9`).
   Additionally, `literalNoFalseAdj_zeroGap_exists` documents why the embedding-preserving
   $F_L / F_R$ separation (`main.tex:253–257, 349, 372–376`) is the intended notion of validity
   throughout Sections 2–3: under literal non-overlap of non-adjacent vertical pairs alone, packing
   each row strictly to the right of the previous row gives a zero-gap drawing for every graph.

2. **Non-optimality of Algorithm $\mathcal{A}$ in Theorem 2 (`main.tex:195, 202–204`, Appendix B
   `main.tex:289–329`, `arXiv:2108.10711`):** While Algorithm $\mathcal{A}$ always produces a valid
   representation (`algA_isValid`, `algAWith_isValid`), it does not always maximize the number of
   realized $\varepsilon$-contacts. On the 7-vertex graph `counterexample7Graph` (`n₀ = 3, n₁ = 4`,
   zig-zag triangulation `lo = (0, 1, 2)`, `hi = (1, 2, 3)`, widths `w₀ = (5/4, 11/4, 5/4)` and
   `w₁ = (3/4, 5/2, 3/4, 3/4)`, $\varepsilon = 1/2$), all standing and local hypotheses hold
   (`0 < ε ≤ 1`, `∀ v, ε < w_v`, `v_{0,0}` a fan, `v_{1,0}` a T-vertex). Under both tie-breaking
   conventions (`preferNewOnTie = true` and `false`), Algorithm $\mathcal{A}$ achieves `9` realized
   contacts because when placing $R_{0,2}$, shifting $R_{1,2}$ (either solo or with its block) by
   $+3/4$ to reach an $\varepsilon$-contact with $R_{0,2}$ loses two earlier contacts (`7 < 8`).
   Yet shifting layer `1` rightward by only $+1/4$ forms a zero-length point contact between
   $R_{1,2}$ and $R_{0,2}$ (valid without creating a false adjacency) and lets $R_{1,3}$ realize
   both its horizontal contact with $R_{1,2}$ and its vertical contact with $R_{0,2}$, achieving
   `10` contacts (`Papers.arxiv_2108_10711.theorem_2layer_refuted`). This directly addresses the
   case analysis in Appendix B (`main.tex:306`), which assumed that moving the earlier fan to
   improve a subsequent placement requires achieving its own $\varepsilon$-contact. A second
   6-vertex instance `counterexample6Graph` (`Papers.arxiv_2108_10711.theorem_2layer_tiebreak_refuted`)
   further shows that the paper's greedy rightward tie-breaking rule (`main.tex:195, 303`) can
   turn a 2-vs-2 contact tie at step 2 into a strictly suboptimal final count (`6` vs. `7`).
   Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2108_10711.algA_positive_witness`.
   No downstream result in the paper depends on Theorem 2.

3. **Explicit standing hypotheses in Theorem 3 (Appendix C `main.tex:367–390`, `arXiv:2108.10711`):**
   Equations (4)–(5) check only $x_{i+1,j'} \le x_{i,j} + w_{i,j} - \varepsilon$ and
   $x_{i,j} \le x_{i+1,j'} + w_{i+1,j'} - \varepsilon$, which guarantee an overlap of length at
   least $\varepsilon$ provided every rectangle has width at least $\varepsilon$
   (`∀ v, ε ≤ G.vWidth v`); `ilp_width_lt_eps_counterexample` shows that a rectangle of width
   $1/2 < \varepsilon = 1$ can satisfy Equations (4)–(5) with $c = 0$ while realizing zero
   $\varepsilon$-contacts. Similarly, the indicator constant $M$ must be large enough to relax
   every non-realized contact in an optimal representation; compactification shows that
   `G.totalWidth ≤ M` always suffices (`exists_bounded_validRepr_same_contacts`,
   `theorem_ilp_optimal`), while `ilp_small_M_counterexample` shows that $M = 4$ renders the ILP
   infeasible on `ilpSmallMGraph`.

## Upstream Dependencies Reused

- **TauCeti:** `TauCeti.Network`, `TauCeti.Assignment`, `TauCeti.BoundedFlow`, and excess/flow
  lemmas from `TauCeti.Combinatorics.Network.{Basic,Excess,Flow}` for the Section 2 / Appendix A
  minimum-cost flow network.
- **Mathlib:** `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Basic`), compactness and extreme
  value theorem (`Mathlib.Topology.Order.Compact`), `Finset` / `Fintype` combinatorics, and linear
  arithmetic tactics.

## Source & Attribution

- **Title:** *Layered Area-Proportional Rectangle Contact Representations*
- **Author(s):** Martin Nöllenburg, Anaïs Villedieu, Jules Wulms
- **Copyright:** Copyright © 2021 Martin Nöllenburg, Anaïs Villedieu, Jules Wulms (retained under
  CC BY 4.0).
- **Source:** https://arxiv.org/abs/2108.10711 (`arXiv:2108.10711`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** AI-generated mathematical formalization adapted from the
  source preprint; no endorsement by or affiliation with the original authors or copyright holders
  is implied.
