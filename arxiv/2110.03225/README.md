# Lean 4 Formalization of `arXiv:2110.03225v1` (*On general Sombor index*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory formalizes Phanjoubam and Mawiong, *On general Sombor index*
(`arXiv:2110.03225v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and no additional axioms. Every compiled definition,
preliminary lemma, example, bound, Nordhaus–Gaddum inequality, and index comparison is formalized
on canonical `Mathlib` and `PaperLib` `SimpleGraph` topological-index carriers, together with
concrete counterexamples and adjusted formulations for the statement discrepancies documented in
[Formalization Notes](#formalization-notes).

## Formalization Notes

This file records the mathematical discrepancies identified during the formalization of
Chinglensana Phanjoubam and Sainkupar Mn Mawiong, *On general Sombor index* (`arXiv:2110.03225v1`,
compiled `main.tex`), together with the concrete counterexamples and
sharp amended theorems proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Path graph formula in Example 3.1(4) (`main.tex:149`)**:
   - *Source statement*: For $n \ge 3$, $SO_\alpha(P_n) = 2 \cdot 5^{\alpha/2} + 2(n - 3) 2^{\alpha/2}$.
   - *Discrepancy*: Each of the $n - 3$ interior edges of $P_n$ connects two vertices of degree $2$,
     contributing $(2^2 + 2^2)^{\alpha/2} = 8^{\alpha/2} = 2^{3\alpha/2}$ rather than
     $2 \cdot 2^{\alpha/2} = 2^{1 + \alpha/2}$ (the two expressions agree only when $n = 3$ or
     $\alpha = 1$).
   - *Formal counterexamples and repair*:
     - Counterexamples: `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_four_erratum_counterexample`
       ($P_4$ at $\alpha = 2$, where $SO_2(P_4) = 18 \ne 14$) and
       `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_erratum_counterexample_general`
       (all $n \ge 4$ and $\alpha \ne 1$), with exact coincidence iff $n = 3 \lor \alpha = 1$ in
       `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph_eq_source_iff`.
     - Adjusted formulation: `Papers.arxiv_2110_03225.generalSomborIndex_pathGraph` proves
       $SO_\alpha(P_n) = 2 \cdot 5^{\alpha/2} + (n - 3) 2^{3\alpha/2}$ for all $n \ge 3$ and
       $\alpha \in \mathbb{R}$.
   - *Boundary note for Example 3.1(1) (`main.tex:146`)*: The vertex-count formula
     $2^{-1+\alpha/2} n (n - 1)^{\alpha + 1}$ for $SO_\alpha(K_n)$ assumes $n \ge 2$ (at $n = 1$ and
     $\alpha = -1$, $0^0 = 1$ makes the formula positive while $SO_{-1}(K_1) = 0$; witnessed in
     `Papers.arxiv_2110_03225.generalSomborIndex_completeGraph_one_neg_one_sharp`), whereas the
     edge-count form $2^{\alpha/2} m (n - 1)^\alpha$ holds for all $n \in \mathbb{N}$
     (`Papers.arxiv_2110_03225.generalSomborIndex_completeGraph_edgeFinset`).

2. **Exponent threshold and equality characterization in Theorem 3.1 (`main.tex:154–169`)**:
   - *Source statement*: For a graph $G$ with $m \ge 1$ edges, (1)
     $SO_\alpha(G) \ge m^{1-\alpha/2} F(G)^{\alpha/2}$ if $\alpha < 0$ or $\alpha > 1$; (2)
     $SO_\alpha(G) \le m^{1-\alpha/2} F(G)^{\alpha/2}$ if $0 < \alpha < 1$; and equality holds in
     either case iff $G$ is bi-regular.
   - *Discrepancies*:
     - In the proof (`main.tex:161`), the convexity test is applied to $\alpha$ instead of the
       actual exponent $\alpha / 2$ of $x \mapsto x^{\alpha/2}$ on $(0, \infty)$. The function
       $x \mapsto x^{\alpha/2}$ is strictly convex when $\alpha < 0$ or $\alpha > 2$, strictly
       concave across the full interval $0 < \alpha < 2$, and linear at $\alpha = 2$. Consequently,
       the upper bound in (2) extends to all $0 < \alpha < 2$ (reversing the claimed lower bound in
       (1) on $(1, 2)$ whenever edge weights $d_G(u)^2 + d_G(v)^2$ are non-constant), and at
       $\alpha = 2$ equality holds identically for every graph ($SO_2(G) = F(G)$).
     - Remark 2.2 (``, `main.tex:124–132`) characterizes constant
       $d_G(u)^2 + d_G(v)^2$ as bi-regularity under the assumption that $G$ is connected and
       non-regular. Dropping that hypothesis in Theorem 3.1 omits regular graphs (including
       non-bipartite regular graphs such as $K_3$) and disconnected graphs whose edges share a
       common value of $d_G(u)^2 + d_G(v)^2$.
   - *Formal counterexamples and repairs*:
     - Counterexamples: `Papers.arxiv_2110_03225.theorem1_counterexample_alpha_Ioo_one_two`
       ($P_4$ at $\alpha = 3/2$ strictly reverses part (1)),
       `Papers.arxiv_2110_03225.theorem1_eq_counterexample_regular_nonBipartite` ($K_3$ achieves
       equality for every $\alpha$ while not being bi-regular),
       `Papers.arxiv_2110_03225.theorem1_eq_counterexample_at_two` ($P_4$ achieves equality at
       $\alpha = 2$ while being neither regular nor bi-regular), and
       `Papers.arxiv_2110_03225.theorem1_eq_counterexample_disconnected` ($K_2 \sqcup K_1$
       achieves equality for every $\alpha$ while being neither regular nor bi-regular).
     - Adjusted formulations: `Papers.arxiv_2110_03225.theorem1_lower_of_neg` ($\alpha < 0$),
       `Papers.arxiv_2110_03225.theorem1_lower_of_two_lt` ($\alpha > 2$),
       `Papers.arxiv_2110_03225.theorem1_eq_at_two` ($\alpha = 2$),
       `Papers.arxiv_2110_03225.theorem1_upper_of_Ioo_zero_two` ($0 < \alpha < 2$),
       `Papers.arxiv_2110_03225.theorem1_eq_iff_const_deg_sq_sum` ($\alpha \notin \{0, 2\}$), and
       `Papers.arxiv_2110_03225.theorem1_eq_iff_isRegular_or_isBiregular` (connected $G$,
       $\alpha \notin \{0, 2\}$).

3. **Parameter regimes in Corollary 3.2 (`main.tex:171–177`)**:
   - *Source statement*: For a graph $G$ on $n$ vertices and $m \ge 1$ edges, (1)
     $SO_\alpha(G) \ge 8^{\alpha/2} m^{1+\alpha} n^{-\alpha}$ if $\alpha < 0$ or $\alpha > 1$; (2)
     $SO_\alpha(G) \le 8^{\alpha/2} m^{1+\alpha} n^{-\alpha}$ if $0 < \alpha < 1$; equality holds
     iff $G$ is regular.
   - *Discrepancy*: Combining Theorem 3.1 with $F(G) \ge 8 m^3 n^{-2}$ reverses the latter inequality
     when $\alpha < 0$ (since $x \mapsto x^{\alpha/2}$ is decreasing) and puts the two bounds in
     opposite directions when $0 < \alpha < 1$. In fact,
     $SO_\alpha(G) \ge 8^{\alpha/2} m^{1+\alpha} n^{-\alpha}$ (with equality iff $G$ is regular)
     holds for **all** $\alpha > 0$ (including $0 < \alpha < 1$ and $1 \le \alpha \le 2$), so (2) is
     reversed, while for $\alpha < 0$ neither inequality holds in general.
   - *Formal counterexamples and repair*:
     - Counterexamples: `Papers.arxiv_2110_03225.corollary2_counterexample_Ioo_zero_one`
       ($P_3$ at $\alpha = 1/2$ strictly violates (2)),
       `Papers.arxiv_2110_03225.corollary2_counterexample_neg_lt` ($P_3$ at $\alpha = -2$ strictly
       violates (1)), and `Papers.arxiv_2110_03225.corollary2_counterexample_neg_gt`
       ($K_3 \sqcup K_2$ at $\alpha = -2$ strictly violates the reverse inequality).
     - Adjusted formulation: `Papers.arxiv_2110_03225.corollary2_lower_of_pos` and
       `Papers.arxiv_2110_03225.corollary2_eq_iff_isRegular_of_pos` for all $\alpha > 0$.

4. **Intermediate step Equation (2) in the proof of Theorem 3.4(1) (`main.tex:216, 223–230`)**:
   - *Source context*: The theorem statement of Theorem 3.4 (`main.tex:196–207`) holds without
     modification for all $n \ge 2$ and all stated $\alpha$ regimes. Within its proof, Equation (2)
     (``, `main.tex:224–227`) applies convexity of $x^{\alpha/2}$ for $\alpha > 1$,
     whereas this inequality holds for $\alpha \ge 2$ and reverses on $(0, 2)$ (witnessed on $P_4$ at
     $\alpha = 3/2$ in `Papers.arxiv_2110_03225.nordhausGaddum_eqn2_counterexample`). The Lean
     formalization supplies both the $\alpha \ge 2$ form (`nordhausGaddum_eqn2_of_two_le`) and the
     $0 < \alpha < 2$ reverse (`nordhausGaddum_eqn2_rev_of_Ioo_zero_two`), and establishes
     Theorem 3.4(1) for all $\alpha \ge 1$ directly via convexity of $x^\alpha$
     (`Papers.arxiv_2110_03225.nordhausGaddum_lower_of_one_le`). (Line 216 also contains a minor
     typographical $M_1(G)^2$ where $M_1(\overline{G})^2$ is intended, already corrected on
     line 219.)

5. **Sign restriction on $\alpha$ in Theorem 4.1 (`main.tex:244–254`)**:
   - *Source statement*: $\frac{2^{\alpha/2}}{\Delta^\alpha} R_\alpha(G) \le SO_\alpha(G) \le
     \frac{2^{\alpha/2}}{\delta^\alpha} R_\alpha(G)$ with equality iff $G$ is regular (implicitly
     assuming no isolated vertices, $\delta \ge 1$, so denominators are nonzero).
   - *Discrepancy*: The bounds in this direction require $\alpha > 0$ (as in Corollary 4.2 where
     $\alpha = 1$). When $\alpha < 0$, raising $2 / \Delta^2 \le 1 / d_G(u)^2 + 1 / d_G(v)^2 \le
     2 / \delta^2$ to $\alpha / 2 < 0$ reverses both inequalities, and at $\alpha = 0$ equality holds
     identically for every graph.
   - *Formal counterexample and repairs*:
     - Counterexample: `Papers.arxiv_2110_03225.theorem4_1_counterexample_neg` ($P_3$ at
       $\alpha = -2$ strictly violates both stated bounds).
     - Adjusted formulations: `Papers.arxiv_2110_03225.theorem4_1_bounds_of_pos` ($\alpha > 0$) and
       `Papers.arxiv_2110_03225.theorem4_1_bounds_of_neg` (reversed bounds for $\alpha < 0$, with
       equality iff regular in `theorem4_1_left_eq_iff_isRegular_of_neg` and
       `theorem4_1_right_eq_iff_isRegular_of_neg`).

6. **Sign of $\alpha$ and left equality characterization in Theorem 4.3 (`main.tex:260–270`) and Corollary 4.4 (`main.tex:272–273`)**:
   - *Source statements*: Theorem 4.3 asserts $\frac{\chi_\alpha(G)}{2^{\alpha/2}} \le SO_\alpha(G)
     \le \sqrt{m \Delta^\alpha \chi_\alpha(G)}$ with left equality iff $G$ is regular; Corollary 4.4
     specializes to $\alpha = 1$.
   - *Discrepancies*:
     - Both bounds of Theorem 4.3 require $\alpha > 0$ (both also hold with equality at $\alpha = 0$).
       When $\alpha < 0$, the lower bound reverses because $d_G(u)^2 + d_G(v)^2 \ge
       (d_G(u) + d_G(v))^2 / 2$ reverses upon raising to $\alpha / 2 < 0$, yielding
       $SO_\alpha(G) \le \chi_\alpha(G) / 2^{\alpha/2}$ (while Equation (4) (``)
       retains the same inequality direction for all $\alpha \in \mathbb{R}$, so neither
       $\le \sqrt{m \Delta^\alpha \chi_\alpha(G)}$ nor $\ge \sqrt{m \Delta^\alpha \chi_\alpha(G)}$
       holds in general for $\alpha < 0$); both unguarded bounds fail on $P_3$ at $\alpha = -2$.
     - For $\alpha > 0$ (including Corollary 4.4 at $\alpha = 1$), left equality holds iff
       $d_G(u) = d_G(v)$ across every edge (component-regularity, `SimpleGraph.IsComponentRegular`),
       which coincides with global regularity on connected graphs but admits disconnected unions of
       regular components of differing degrees such as $K_2 \sqcup K_3$.
   - *Formal counterexamples and repairs*:
     - Counterexamples: `Papers.arxiv_2110_03225.theorem4_3_counterexample_neg` ($P_3$ at
       $\alpha = -2$ violates both bounds of Theorem 4.3), and
       `Papers.arxiv_2110_03225.theorem4_3_left_eq_counterexample_disconnected` /
       `Papers.arxiv_2110_03225.corollary4_4_left_eq_counterexample_disconnected` ($K_2 \sqcup K_3$
       satisfies $1 \le \delta$ and achieves left equality without being regular).
     - Adjusted formulations: `Papers.arxiv_2110_03225.theorem4_3_bounds_of_pos`,
       `Papers.arxiv_2110_03225.theorem4_3_repaired_left_of_neg`,
       `Papers.arxiv_2110_03225.theorem4_3_left_eq_iff_isComponentRegular`,
       `Papers.arxiv_2110_03225.theorem4_3_left_eq_iff_isRegular_of_connected`, and the
       corresponding Corollary 4.4 characterizations `corollary4_4_*`.

## Source & Attribution

- **Title**: *On general Sombor index*
- **Author(s)**: Chinglensana Phanjoubam, Sainkupar Mn Mawiong
- **Copyright**: Copyright © 2021 Chinglensana Phanjoubam, Sainkupar Mn Mawiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.03225 (`arXiv:2110.03225v1`); DOI: https://doi.org/10.1142/S1793557123500523; Asian-European Journal of Mathematics, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Fidelity

- **Version pinned**: `arXiv:2110.03225v1` (`main.tex`).
- **Canonical carriers**: Built directly on `SimpleGraph V` from `Mathlib` and the shared
  topological-index definitions `SimpleGraph.generalSomborIndex`, `SimpleGraph.generalRandicIndex`,
  `SimpleGraph.generalSumConnectivityIndex`, `SimpleGraph.firstZagrebIndex`,
  `SimpleGraph.secondZagrebIndex`, `SimpleGraph.forgottenIndex`, `SimpleGraph.somborIndex`,
  `SimpleGraph.genZerothOrderRandicIndex`, `SimpleGraph.IsRegular`, and
  `SimpleGraph.IsComponentRegular` from `PaperLib.Combinatorics.TopologicalIndex`.
- **Statement repairs and counterexamples**: Six statement discrepancies in `arXiv:2110.03225v1`
  (Example 3.1(4) on $P_n$, Theorem 3.1's $\alpha / 2$ convexity threshold and equality
  characterization, Corollary 3.2's parameter regimes, Equation (2) in Theorem 3.4(1)'s proof,
  Theorem 4.1's $\alpha > 0$ requirement, and Theorem 4.3 / Corollary 4.4's $\alpha > 0$
  requirement and component-regular left equality characterization) are resolved via sharp repaired
  theorems alongside explicit finite-graph counterexamples; see [Formalization Notes](#formalization-notes).

## Module Map

| File | Contents (`main.tex` reference) |
|:--- |:--- |
| `Papers/arxiv_2110_03225.lean` | Root umbrella re-exporting all formalization submodules |
| `Papers/arxiv_2110_03225/Defs.lean` | General Sombor index $SO_\alpha(G)$, specializations ($\alpha = 0, 1, 2$), bi-degreed and bi-regular graphs with non-degenerate witnesses, Lemma 2.1, Remark 2.2 (`main.tex:100-132`) |
| `Papers/arxiv_2110_03225/Inequalities.lean` | Jensen's inequality (Lemma 2.3), Corollary 2.4, Radon's inequality (Lemma 2.5), and Cauchy–Schwarz lower bounds on $M_1(G)$ and $F(G)$ (`main.tex:134-141, 170`) |
| `Papers/arxiv_2110_03225/Examples.lean` | Example 3.1(1)–(4) on $K_n$, $\overline{K_n}$, $C_n$, $P_2$, and $P_n$ with adjusted formulation and counterexamples (`main.tex:144-151`) |
| `Papers/arxiv_2110_03225/Bounds.lean` | Subsection 3.1: Theorem 3.1, Corollary 3.2, and Theorem 3.3 (``), including adjusted formulations and counterexamples (`main.tex:153-194`) |
| `Papers/arxiv_2110_03225/NordhausGaddum.lean` | Subsection 3.2: Theorem 3.4 and proof Equations (1)–(3) for $SO_\alpha(G) + SO_\alpha(\overline{G})$ (`main.tex:195-239`) |
| `Papers/arxiv_2110_03225/Comparison.lean` | Section 4: Theorem 4.1, Corollary 4.2, Theorem 4.3, Equation (4), and Corollary 4.4 comparing $SO_\alpha(G)$ with $R_\alpha(G)$, $M_2(G)$, $\chi_\alpha(G)$, and $M_1(G)$ (`main.tex:240-273`) |
| `## Formalization Notes` | Mathematical discrepancies, counterexamples, and amended statements |
