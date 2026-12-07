# The Flip Schelling Process on Random Geometric and Erdős–Rényi Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Thomas Bläsius, Tobias Friedrich, Martin S. Krejca, and Louise
Molitor (`arXiv:2102.09856`), proving all definitions, technical lemmas, random-walk bounds,
toroidal disk-intersection formulas, multinomial–binomial couplings, and main segregation theorems
for random geometric graphs and Erdős–Rényi graphs under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations refer to the compiled source `arxiv_random_schelling.tex`
(`arXiv:2102.09856`). None of the four discrepancies below affects the paper's main theorems
(`thm:final-result` and `Thm:ER`), which hold with their exact stated constants and asymptotics.

---

### 1. Omitted independence hypothesis in `lem:dominating_binomial_distribution`

- **Source location**: Section 2.1, `arxiv_random_schelling.tex` lines 244–266
  (``).
- **Note**: The lemma states that for $X \sim \mathrm{Bin}(n, p)$ and
  $Y \sim \mathrm{Bin}(n, q)$ with $p \ge q$, one has $\Pr[X \ge Y] \ge 1/2$, without assuming
  that $X$ and $Y$ are independent. In the proof (line 261), equal marginal distributions of $X$
  and a coupled $Y' \sim \mathrm{Bin}(n, p)$ are used to conclude
  $\Pr[X \ge Y'] = \Pr[X \le Y']$, which requires independence (or exchangeability) of the pair.
  In contrast, `lem:equality_of_binomial_distributions` (line 808) explicitly assumes independence.
- **Counterexample**: For $n = 2$ and $p = q = 1/3$, coupling $(X, Y)$ on four outcomes with
  weights $(4/9, 1/9, 3/9, 1/9)$ at $(0, 1), (1, 2), (1, 0), (2, 0)$ yields both marginals equal
  to $\mathrm{Bin}(2, 1/3)$ while $\Pr[X \ge Y] = 4/9 < 1/2$.
  Formalized in `Papers.arxiv_2102_09856.dominating_binomial_counterexample` and
  `Papers.arxiv_2102_09856.exists_dependent_binomial_ge_lt_half` (`TechnicalLemmas.lean`).
- **Formalized statement**: Adding `IndepFun X Y P` yields the exact bound
  `Papers.arxiv_2102_09856.binomial_ge_prob_ge_half` (`TechnicalLemmas.lean`), which covers
  every application in the paper.

---

### 2. Omitted independence hypothesis in `lem:obvious-observation-on-conditional-probabilities`

- **Source location**: Section 2.1, `arxiv_random_schelling.tex` lines 341–383
  (``).
- **Note**: The lemma states that for arbitrary random variables $A, B, C$ satisfying
  $\Pr[A > C \land B > C] > 0$ and $\Pr[A > C \land B \le C] > 0$, one has
  $\Pr[A > B \land A > C] \ge \Pr[A > B] \cdot \Pr[A > C]$. The step at lines 372–373 uses
  $\Pr[B \le C \mid A > C] \ge \Pr[A > B \land B \le C]$, which does not hold in general because
  $A > B \land B \le C$ does not imply $A > C$ (outcomes with $B < A \le C$ can contribute to
  $\Pr[A > B \land B \le C]$ without contributing to $\Pr[A > C \land B \le C]$).
- **Counterexample**: On a four-outcome probability space with weights
  $(49/100, 49/100, 1/100, 1/100)$ and $(A, B, C)$ taking values $(2, 1, 3)$, $(2, 3, 1)$,
  $(3, 2, 1)$, $(3, 1, 2)$, both hypotheses hold ($\Pr[A > C \land B > C] = 1/2 > 0$ and
  $\Pr[A > C \land B \le C] = 1/100 > 0$), yet
  $\Pr[A > B \land A > C] = 2/100 < 2601/10000 = \Pr[A > B] \cdot \Pr[A > C]$.
  Formalized in `Papers.arxiv_2102_09856.conditional_prob_counterexample` and
  `Papers.arxiv_2102_09856.exists_dependent_conditional_prob_counterexample`
  (`TechnicalLemmas.lean`).
- **Formalized statement**: Assuming mutual independence of $(A, B, C)$ (more generally,
  `IndepFun A (fun ω ↦ (B ω, C ω)) P` and `IndepFun B C P`), Chebyshev's positive-association
  inequality for monotone functions of $A$ yields the conclusion unconditionally (even without
  the positivity hypotheses), formalized in `Papers.arxiv_2102_09856.prob_gt_and_gt_ge_mul`
  (and the three-event corollary `prob_gt_and_gt_and_const_ge_mul` in `TechnicalLemmas.lean`),
  matching every application in Section 3.5.

---

### 3. Coupling constant `3` vs. `6` in `lem:multi_vs_binom`

- **Source location**: Section 3.3, `arxiv_random_schelling.tex` lines 734–789
  (``).
- **Note**: The lemma asserts that for $X = (X_1, X_2, X_3, X_4) \sim \mathrm{Multi}(n, \mathbf{p})$
  with $\mathbf{p} = (p, q, q, 1 - p - 2q)$, there exist independent $Y_1 \sim \mathrm{Bin}(n, p)$
  and $Y_2, Y_3 \sim \mathrm{Bin}(n, q)$ such that
  $\Pr[(X_1, X_2, X_3) = (Y_1, Y_2, Y_3)] \ge 1 - 3n \max(p, q)^2$.
  In the proof (lines 765–769), conditioning three independent Bernoulli trials
  $(Y_{1,j}, Y_{2,j}, Y_{3,j})$ on $Y_{1,j} + Y_{2,j} + Y_{3,j} \le 1$ yields weights proportional
  to $(p(1-q)^2, (1-p)q(1-q), (1-p)q(1-q), (1-p)(1-q)^2)$ rather than $(p, q, q, 1 - p - 2q)$.
  For a single trial ($n = 1$), the total variation distance between $(X_1, X_2, X_3)$ and
  $(Y_1, Y_2, Y_3)$ is $4pq + 2q^2 - 3pq^2$, so no coupling can exceed agreement probability
  $1 - (4pq + 2q^2 - 3pq^2)$.
- **Counterexample**: For $n = 1$ and $p = q = 1/10$ (so $\mathbf{p} = (1/10, 1/10, 1/10, 7/10)$),
  every coupling on any probability space satisfies
  $\Pr[(X_1, X_2, X_3) = (Y_1, Y_2, Y_3)] \le 943/1000 < 970/1000 = 1 - 3 \cdot 1 \cdot (1/10)^2$.
  Formalized in `Papers.arxiv_2102_09856.multi_vs_binom_one_agreement_le` and
  `Papers.arxiv_2102_09856.not_exists_multi_vs_binom_three` (`MultinomialAndBinomialBounds.lean`).
- **Formalized statement**: Using the coordinatewise maximal single-trial coupling across $n$
  independent trials yields agreement probability at least
  $1 - n(4pq + 2q^2 - 3pq^2) \ge 1 - 6n \max(p, q)^2$ (with sharp leading constant $6$),
  formalized in `Papers.arxiv_2102_09856.multi_vs_binom_coupling` and
  `Papers.arxiv_2102_09856.multinomial_prob_ge_binomial_sub_six`
  (`MultinomialAndBinomialBounds.lean`). Because $6n \max(p, q)^2 = O(\overline{\delta}^2 / n) = o(1)$
  when $\overline{\delta} = o(\sqrt{n})$, the proof of `thm:final-result` goes through via the
  additive total-variation bound with the exact constant $9/800$.

---

### 4. Radius bound `r ≤ 1/3` for toroidal two-disk intersection area in `lem:probability_of_px`

- **Source location**: Section 3.4, `arxiv_random_schelling.tex` lines 884–948
  (``, ``, ``).
- **Note**: On the unit-area flat 2D torus $[0, 1)^2$ (Section 2, lines 229–231), a single
  disk of radius $r$ avoids self-overlap and has exact area $\pi r^2$ when $0 < r \le 1/2$,
  whereas two disks of radius $r$ centered at distance $d \le r$ avoid additional wrap-around
  overlap across the opposite side of the torus for all edges when $0 < r \le 1/3$ (which holds
  for all sufficiently large $n$ under $\overline{\delta} = o(\sqrt{n})$). The lemma states the
  exact Euclidean lens formula without restricting $r \le 1/3$.
- **Counterexample**: At $r = 2/5 \in (1/3, 1/2]$ (where each individual disk still has exact area
  $\pi r^2$ and $\overline{\delta} = (n - 1)\pi r^2$ holds), taking $u = (0, 0)$ and
  $v = (2/5, 0)$ gives $\mathrm{dist}(u, v) = r$ ($\tau = 1$), yet the periodic translate of the
  disk around $v$ at $(-3/5, 0)$ overlaps the disk around $u$ in an open region around $(-7/20, 0)$,
  so $\mu(R_{u \cap v})$ strictly exceeds the Euclidean lens area
  $r^2 (2 \arccos(1/2) - \sin(2 \arccos(1/2)))$.
  Formalized in `Papers.arxiv_2102_09856.torus_commonRegionProb_counterexample`
  (`TorusGeometry.lean`).
- **Formalized statement**: Exact equality holds for all $0 < r \le 1/3$
  (`Papers.arxiv_2102_09856.torus_commonRegionProb_eq`), `eq:pb_computation` holds for all
  $0 \le r \le 1/2$ (`torus_exclRegionProb_eq`), and the Euclidean lens formula remains a valid
  lower bound for all $0 < r \le 1/2$ (`torus_commonRegionProb_ge_lens`). In particular,
  `lem:larger-shared-area-for-many-edges` (`prob_commonRegion_ge_exclRegion`) holds for all $r > 0$.

## Source & Attribution

- **Title**: *The Flip Schelling Process on Random Geometric and Erdős–Rényi Graphs*
- **Author(s)**: Thomas Bläsius, Tobias Friedrich, Martin S. Krejca, Louise Molitor
- **Copyright**: `\Copyright{Thomas Bläsius, Tobias Friedrich, Martin~S. Krejca and Louise Molitor}`
  (Copyright © 2021 the authors, retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2102.09856 (`arXiv:2102.09856v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Axioms**: Every theorem in this formalization is proved unconditionally under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: Graphs use `SimpleGraph`; random geometric graphs use
  `SimpleGraph.geometricGraph` and `ProbabilityTheory.uniformSampleMeasure` over the flat 2D unit
  torus `UnitTorus2 := PiLp 2 (fun _ : Fin 2 ↦ UnitAddCircle)` with normalized Haar measure;
  Erdős–Rényi graphs use `ProbabilityTheory.erdosRenyiMeasure`; probabilistic laws use
  `ProbabilityTheory.binomial`, `TauCeti.Probability.multinomialMeasure`, and
  `TauCeti.Probability.rademacherMeasure`; Robbins–Stirling bounds reuse `Real.stirling_robbins_lt_factorial`
  and `Real.factorial_lt_stirling_robbins`.
- **Main theorems (both formulations)**: Both the main lower bound for random geometric graphs
  (`thm:final-result`) and the main upper bound for Erdős–Rényi graphs (`Thm:ER`) are proved in
  two forms:
  1. Edge-conditional monochrome probability $\Pr[M_{u,v} \mid \{u, v\} \in E]$ (equivalently the
     ratio of expectations $\mathbb{E}[\#M] / \mathbb{E}[\#E]$), following the paper's proofs;
  2. The literal expected fraction of monochrome edges $\mathbb{E}[\#M / \#E]$, obtained via
     edge-count variance bounds (using pairwise independence of edge indicators on the flat torus
     and mutual independence in $\mathcal{G}(n, p)$).
- **Denominator-positivity guards**: In Lemma 13 (`lem:equality_of_binomial_distributions`) and
  Theorem 6 (`thm:final-result`), the explicit hypotheses $1 \le \lfloor p(n+1) \rfloor$ and
  $2 \le \overline{\delta}$ (the latter noted in the paper immediately following Theorem 6) ensure
  that $\sqrt{2\pi d}$ and $\sqrt{2\pi \lfloor \overline{\delta}/2 \rfloor}$ are strictly positive.
- **Documented statement discrepancies**: Four intermediate lemmas require minor repairs (omitted
  independence hypotheses in Lemmas 1 and 5, optimal coupling constant `6` rather than `3` in
  Lemma 12 (`lem:multi_vs_binom`), and non-wrap-around radius bound `r ≤ 1/3` in Lemma 15
  (`lem:probability_of_px`)). Each is documented with a compiling Lean counterexample and sharp
  amended theorem in `## Formalization Notes`; all main theorems hold as stated with the exact
  constants of the paper.

## Section-to-Module Map

| Paper section | Compiled source items | Lean module (`Papers.arxiv_2102_09856.*`) |
|:--- |:--- |:--- |
| Section 2 (Model & Preliminaries) | Flat torus, RGG, Erdős–Rényi, neighborhoods, FSP, decisiveness | `Defs` |
| Section 2.1 (Useful Technical Lemmas) | `lem:dominating_binomial_distribution`, `lem:maximum_of_a_binomial_distribution`, `thm:stirling_approximation`, `cor:stirling_approximation`, `lem:obvious-observation-on-conditional-probabilities` | `TechnicalLemmas` |
| Section 3.1 (Decisive Neighborhoods) | `lem:decision_tree`, exact `1/2` bound when $N_{u \cap v} = 0$ | `DecisiveAndRandomWalk` |
| Section 3.2 (Random Walks) | `lem:obvious-lemma-rand-walk`, `claim:obvious-lemma-rand-walk-claim`, `lem:random_walk`, `thm:random-walk` (with tightness at `a = b = 3`) | `DecisiveAndRandomWalk` |
| Section 3.3 (Common Regions → Common Neighborhoods) | `lem:multi_vs_binom`, `lem:equality_of_binomial_distributions`, `lem:prob-x-more-than-1` | `MultinomialAndBinomialBounds` |
| Section 3.4 (Large Common Regions) | `lem:probability_of_px` (`eq:pa_computation`, `eq:pb_computation`), `lem:larger-shared-area-for-many-edges` | `TorusGeometry` |
| Section 3.5 (Proof of Main RGG Theorem) | `thm:final-result` (`rgg_edge_monochrome_prob_ge`, `rgg_expected_monochromeEdgeFraction_ge`, `rgg_constant_degree_segregation_lower_bound`) | `RandomGeometricMain` |
| Section 4 (Erdős–Rényi Graphs) | `Thm:ER` (`er_edge_monochrome_prob_asymptotic`, `er_expected_monochromeEdgeFraction_asymptotic`, `er_constant_degree_monochrome_upper_bound`) | `ErdosRenyiMain` |
| Umbrella export | Imports all modules above | `Papers/arxiv_2102_09856.lean` |
