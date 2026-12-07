# RNA Number of Some Parity Signed Generalized Petersen Graphs (`arXiv:2110.03264`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the single mathematical discrepancy identified during formalization of Deepak Sehrawat and Bikash Bhattacharjya, *RNA Number of Some Parity Signed Generalized Petersen Graphs* (`arXiv:2110.03264`, `main.tex`).

### 1. Wheel *rna* Number Indexing Discrepancy (`main.tex:150-154`, ``)

- **Source location**: `main.tex`, Section 2 (``), lines 150–154 (``).
- **Source statement**: The paper defines the wheel graph $W_n$ as the edge-disjoint union of $C_{n-1}$ and $K_{1,n-1}$ ($n$ vertices) and states:
  $$\sigma^{-}(W_n) = \left\lceil \frac{n+4}{2} \right\rceil.$$
- **Note**: Under the paper's $n$-vertex convention $W_n = C_{n-1} + K_{1,n-1}$ ($n \ge 4$, formalized as `SimpleGraph.wheelGraph (n - 1)`), any equicut $S \subset V(W_n)$ of cardinality $\lfloor n / 2 \rfloor$ splits the rim cycle $C_{n-1}$ with at least $2$ boundary edges and cuts at least $\lfloor n / 2 \rfloor$ spokes incident to the hub (if the hub lies outside $S$, all $|S| = \lfloor n / 2 \rfloor$ spokes cross; if the hub lies in $S$, the $(n - 1) - (\lfloor n / 2 \rfloor - 1) = \lceil n / 2 \rceil$ complementary rim spokes cross). Taking a contiguous rim arc of length $\lfloor n / 2 \rfloor$ avoiding the hub attains this lower bound, so:
  $$\sigma^{-}(W_n) = \left\lfloor \frac{n}{2} \right\rfloor + 2 = \left\lfloor \frac{n+4}{2} \right\rfloor.$$
  This agrees with $\lceil \frac{n+4}{2} \rceil$ for even $n \ge 4$, but differs by $1$ for every odd $n \ge 5$ (where $\lfloor \frac{n+4}{2} \rfloor = \frac{n+3}{2} \neq \frac{n+5}{2} = \lceil \frac{n+4}{2} \rceil$; e.g., at $n = 5$, $\sigma^{-}(W_5) = 4 \neq 5$). The discrepancy stems from citing Acharya–Kureethara–Zaslavsky (`[Acharya2, Theorem 12]`), where $W_n$ denotes the $(n+1)$-vertex wheel $C_n + K_1$ whose *rna* number is $\lfloor \frac{n+1}{2} \rfloor + 2 = \lceil \frac{n+4}{2} \rceil$.
- **Lean counterexample & adjusted formulation** (under standard Lean axioms `[propext, Classical.choice, Quot.sound]`):
  - Counterexamples (`Papers/arxiv_2110_03264/ErrataCounterexamples.lean`):
    - `Papers.arxiv_2110_03264.wheel_five_vertex_count`: `Fintype.card (Option (Fin 4)) = 5`.
    - `Papers.arxiv_2110_03264.wheel_five_counterexample`: `(wheelGraph 4).rnaNumber = 4 ∧ (wheelGraph 4).rnaNumber ≠ (5 + 4 + 1) / 2`.
    - `Papers.arxiv_2110_03264.wheel_odd_counterexample_family`: for every $k \ge 2$, `wheelGraph (2 * k)` has $2k + 1$ vertices and `rnaNumber = k + 2 ≠ ((2 * k + 1) + 4 + 1) / 2`.
  - Amended statements:
    - `SimpleGraph.rnaNumber_wheelGraph` (`PaperLib/Combinatorics/SimpleGraph/RnaCutCharacterization.lean`): for `3 ≤ m`, `(wheelGraph m).rnaNumber = (m + 1) / 2 + 2`.
    - `Papers.arxiv_2110_03264.rnaOfWheel_repaired` (`Papers/arxiv_2110_03264/Preliminaries.lean`) and `Papers.arxiv_2110_03264.wheel_rnaNumber_sharp_repair` (`Papers/arxiv_2110_03264/ErrataCounterexamples.lean`): for `4 ≤ n`, `(wheelGraph (n - 1)).rnaNumber = (n + 4) / 2`.

## Source & Attribution

- **Title**: *RNA Number of Some Parity Signed Generalized Petersen Graphs*
- **Author(s)**: Deepak Sehrawat, Bikash Bhattacharjya
- **Copyright**: Copyright © 2021 Deepak Sehrawat, Bikash Bhattacharjya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.03264 (`arXiv:2110.03264v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, examples, explicit parity vertex labelings (Figures 1–5), explicit cubic and `(4n ± 1)`-regular graph constructions (Figures 6–8), Algorithm 1 and its step-accumulating complexity analysis, open problems, and Conjecture 1 from `main.tex` (`arXiv:2110.03264`) are formalized in Lean 4 with zero `sorry`s.

Notes on scope and source correspondence:
- **Section 2 wheel *rna* number discrepancy**: At `main.tex:150-154` (``), the paper defines the wheel $W_n = C_{n-1} + K_{1,n-1}$ on $n$ vertices and states $\sigma^{-}(W_n) = \lceil (n + 4)/2 \rceil$. Under that $n$-vertex convention, the exact *rna* number is $\lfloor n/2 \rfloor + 2 = \lfloor (n + 4)/2 \rfloor$, differing from the ceiling formula for all odd $n \ge 5$ (starting at $W_5$, where $\sigma^{-}(W_5) = 4 \neq 5$). See `## Formalization Notes` and [ErrataCounterexamples.lean](Papers/arxiv_2110_03264/ErrataCounterexamples.lean).
- **Section 8 prose typo**: At `main.tex:1268` (Concluding Remarks), the prose summary prints "$8n+3$" when recalling Theorem 15 (``, `main.tex:1201-1203`), whose proved statement and formalization (`minOrder_fourNPlusOne_eq`) give the exact minimum order `8 * n + 6`.
- **Open problems & Conjecture 1**: Section 6 (`Problem 1`) and Section 8 (`Problems 2–4` and `Conjecture 1`) pose open optimization/computability questions; `minOrderRegularRnaOne`, `remainingGPParams`, `oddFourNMinusOneSharpnessSet`, `oddRegularRnaSet`, `maxOddRegularRna`, and `rnaPolyTimeConjecture` (`SimpleGraph.RnaPolyTimeConjecture`) formalize those exact open predicates, order-indexed bounds (`maxOddRegularRna k m ≤ m * k / 2`), and proved partial bounds without assuming them as axioms.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None assumed; Conjecture 1 (``, `main.tex:1280-1282`) is formalized purely as a `Prop` definition `Papers.arxiv_2110_03264.rnaPolyTimeConjecture` (abbreviating `SimpleGraph.RnaPolyTimeConjecture`).

## Module Overview

| Section / Topic | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Upstream carriers & cut characterization | [PaperLib/Combinatorics/SimpleGraph/RnaCutCharacterization.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/RnaCutCharacterization.lean) | Path/star/wheel `rnaNumber`, `rnaNumber = 1` cut-edge characterization, `bridgeJoin` bound, `even`-regular lower bound, `SimpleGraph.RnaPolyTimeConjecture` |
| Section 2 & GP cut decomposition | [Preliminaries.lean](Papers/arxiv_2110_03264/Preliminaries.lean) | Cited baselines (`rnaOfPath`, `rnaOfCycle`, `rnaOfStar`, `rnaOfWheel_repaired`, `rnaOfComplete`) and `gpOuterSet` / `gpInnerSet` / `gpSpokeCrossFinset` decomposition |
| Section 3 (Lemmas 1–3) | [ForbiddenCuts.lean](Papers/arxiv_2110_03264/ForbiddenCuts.lean) | Handshaking identity, forbidden equicuts of size `3` (`gp_no_equicut_three`), parity obstructions (`gp_even_equicut_of_even`, `gp_odd_equicut_of_odd`), `edgeConnectivity = 3` |
| Section 4.1 (Theorems 6–10, Remark 1, Lemma 4) | [MainBounds.lean](Papers/arxiv_2110_03264/MainBounds.lean) | `κ'(G) ≤ σ⁻(G)`, `3 ≤ σ⁻(P(n, k)) ≤ n`, coprime bounds `5 ≤ σ⁻(P(n, k))` and `6 ≤ σ⁻(P(2l, k))`, `σ⁻(P(3, 1)) = 3`, `σ⁻(P(n, 1))` |
| Section 4.2 (Lemmas 5–6, Theorems 11–12) | [PetersenStepTwo.lean](Papers/arxiv_2110_03264/PetersenStepTwo.lean) | `σ⁻(P(2l + 1, 2)) = 7` (`l ≥ 3`) and `σ⁻(P(2l, 2)) = 6` (`l ≥ 4`) with explicit parity labelings |
| Section 5 (Examples 5.1–5.6, Figures 1–5, Lemma 7) | [FamousPetersenGraphs.lean](Papers/arxiv_2110_03264/FamousPetersenGraphs.lean) | Exact *rna* numbers and Figure 1–5 parity labelings for `P(5, 2)`, `P(6, 2)`, `P(8, 3)`, `P(10, 2)`, `P(10, 3)`, and `P(12, 5)` |
| Section 6 (Theorems 13–15, Lemmas 8–13, Figures 6–8) | [RegularRnaOne.lean](Papers/arxiv_2110_03264/RegularRnaOne.lean) | Cut-edge theorem, paw graph `K_3 + e`, even-regular bound, `(4n - 1)`- and `(4n + 1)`-regular constructions, cubic orders `4, 6, 8, 10`, minimum orders |
| Sections 7–8 (Algorithm 1, Lemma 14, Theorem 16, Conjecture 1, Problems 2–4) | [Complexity.lean](Papers/arxiv_2110_03264/Complexity.lean) | Families `familyA`/`familyB`, computable `rnaAlgorithm`, step-counted `rnaAlgorithmTimed` in `O(2^n + n ^ (n / 2))`, `rnaPolyTimeConjecture`, Problems 2–4 |
| Section 2 wheel formalization note | [ErrataCounterexamples.lean](Papers/arxiv_2110_03264/ErrataCounterexamples.lean) | `wheelGraph 4` (`W_5`) counterexample, infinite odd-order family, and sharp `(n + 4) / 2` repair |
| Root import | [Papers/arxiv_2110_03264.lean](Papers/arxiv_2110_03264/) | Re-exports all paper modules under `Papers.arxiv_2110_03264` |
