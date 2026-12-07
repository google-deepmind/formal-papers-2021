# On the Cantor Set and the Cantor-Lebesgue Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Lihang Liu and Wilfredo O. Urbina, *"On the Cantor set and the Cantor-Lebesgue functions"* (`arXiv:2108.13791v1`, 2021).

## Formalization Notes

The notes below record two mathematical discrepancies identified in the compiled source `CantorSet_CantorLebesgueFunction2.tex` (`arXiv:2108.13791v1`) of Lihang Liu and Wilfredo O. Urbina, *"On the Cantor set and the Cantor-Lebesgue functions"*, together with their formal Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2108_13791`.

### 1. Constant Term in the Fifth Branch of $F_3$

- **Source location**: Section 2, `CantorSet_CantorLebesgueFunction2.tex` (`arXiv:2108.13791v1`), lines 360–378 (specifically line 367).
- **Note**: The text introduces $F_3(x)$ as *"also defined to be continuous and increasing"* via a 15-branch piecewise formula on $[0, 1]$, whose fifth branch is written as
  $$F_3(x) = \frac{27}{8} x - \frac{1}{4} \quad \text{for } \frac{2}{9} \le x \le \frac{7}{27}.$$
  With the constant term $-\frac{1}{4}$ instead of $-\frac{1}{2}$, the formula is inconsistent at the shared boundary points $x = \frac{2}{9}$ ($\frac{1}{4}$ from $[1/9, 2/9]$ versus $\frac{1}{2}$ from $[2/9, 7/27]$) and $x = \frac{7}{27}$ ($\frac{5}{8}$ from $[2/9, 7/27]$ versus $\frac{3}{8}$ from $[7/27, 8/27]$), and on $[0, 1]$ it is neither continuous nor increasing: for instance, at $x_1 = \frac{13}{54} \in (\frac{2}{9}, \frac{7}{27})$ and $x_2 = \frac{5}{18} \in (\frac{7}{27}, \frac{8}{27})$, one has $x_1 < x_2$ while $F_3^{\text{raw}}(x_1) = \frac{9}{16} > \frac{3}{8} = F_3^{\text{raw}}(x_2)$. Moreover, on $[2/9, 7/27]$ it does not agree with the third iterate of the recursive geometric construction $F_{n+1}(x) = \frac{1}{2} F_n(3x)$ for $0 \le x \le \frac{1}{3}$ (lines 398–403), which evaluates to $\frac{1}{2}\left(\frac{9}{4}(3x) - 1\right) = \frac{27}{8} x - \frac{1}{2}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2108_13791.paperF3Raw_not_monotoneOn`: proves `¬ MonotoneOn paperF3Raw (Set.Icc 0 1)` using $x_1 = 13/54$ and $x_2 = 5/18$.
  - `Papers.arxiv_2108_13791.paperF3Raw_not_continuousOn`: proves `¬ ContinuousOn paperF3Raw (Set.Icc 0 1)`.
- **Amended formalization**:
  - `Papers.arxiv_2108_13791.cantorApprox_three_eq`, `Papers.arxiv_2108_13791.continuous_cantorApprox`, and `Papers.arxiv_2108_13791.monotone_cantorApprox` (in [`PolygonalApproximation.lean`](Papers/arxiv_2108_13791/PolygonalApproximation.lean)): replace $-\frac{1}{4}$ by $-\frac{1}{2}$ on $[2/9, 7/27]$, matching the third inductive iterate `cantorApprox 3` and restoring continuity and monotonicity on $[0, 1]$.

### 2. Difference-Quotient Exponent in Nowhere Differentiability of $F$

- **Source location**: Section 2, `CantorSet_CantorLebesgueFunction2.tex` (`arXiv:2108.13791v1`), lines 318–335 (specifically lines 329–335).
- **Note**: In the proof that the one-dimensional Cantor-Lebesgue function $F$ is nowhere differentiable on $\mathcal{C}$, the authors consider $x, x_n \in \mathcal{C}$ agreeing in their first $2n$ ternary digits and differing at ternary place $2n+1$ (so $|x - x_n| = 2 / 3^{2n+1}$), and write
  $$F(x) - F(x_n) = (t_{2n+1} - \tau_{2n+1}) / 2^{n+1} \quad \text{and} \quad \frac{|F(x) - F(x_n)|}{|x - x_n|} = \frac{3}{4} \left(\frac{9}{2}\right)^n \longrightarrow \infty.$$
  Because $F$ sends the $(2n+1)$-th ternary digit $\varepsilon_{2n+1} \in \{0, 2\}$ to the $(2n+1)$-th binary digit $\varepsilon_{2n+1}/2 \in \{0, 1\}$ (rather than the $(n+1)$-th binary digit, as occurs for the first coordinate of $F^2$ in Section 3, line 479), the difference in $F$-values is $|F(x) - F(x_n)| = 1 / 2^{2n+1}$ rather than $1 / 2^{n+1}$, and the exact ratio is
  $$\frac{|F(x) - F(x_n)|}{|x - x_n|} = \frac{1 / 2^{2n+1}}{2 / 3^{2n+1}} = \frac{1}{2} \left(\frac{3}{2}\right)^{2n+1} = \frac{3}{4} \left(\frac{9}{4}\right)^n \longrightarrow \infty.$$
  For instance, at $x = 0 \in \mathcal{C}$ and $n = 1$ (where $x_1 = \frac{2}{27} \in \mathcal{C}$), $|x - x_1| = \frac{2}{27}$ and $|F(x) - F(x_1)| = \frac{1}{8}$, giving $\frac{|F(x) - F(x_1)|}{|x - x_1|} = \frac{27}{16} \neq \frac{27}{8} = \frac{3}{4} \left(\frac{9}{2}\right)^1$.
- **Lean counterexample**:
  - `Papers.arxiv_2108_13791.cantorFunction_diffQuotient_odd_counterexample`: verifies at $x = 0 \in \mathcal{C}$ and $n = 1$ that $|0 - x_1| = 2 / 3^3$ while $|F(0) - F(x_1)| / |0 - x_1| \neq (3 / 4) * (9 / 2) ^ 1$.
- **Amended formalization**:
  - `Papers.arxiv_2108_13791.cantorFunction_digitFlip_diff_quotient`, `Papers.arxiv_2108_13791.cantorFunction_oddDigitFlip_diff_quotient`, and `Papers.arxiv_2108_13791.cantorFunction_not_differentiableAt_of_mem_cantorSet` (in [`CantorLebesgueFunction.lean`](Papers/arxiv_2108_13791/CantorLebesgueFunction.lean)): prove the exact ratios $\frac{1}{2}(3/2)^{m+1}$ and $\frac{3}{4}(9/4)^n \to \infty$ and conclude nowhere differentiability of $F$ on $\mathcal{C}$.

## Source & Attribution

- **Title**: *On the Cantor set and the Cantor-Lebesgue functions*
- **Author(s)**: Lihang Liu, Wilfredo O. Urbina
- **Copyright**: Copyright © 2021 Lihang Liu, Wilfredo O. Urbina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13791 (`arXiv:2108.13791v1`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, characterizations, constructions, and theorems across Sections 1–3 of `CantorSet_CantorLebesgueFunction2.tex` (`arXiv:2108.13791v1`, compiled portion lines 40–629):

1. **Section 1 — Cantor Ternary Set**:
   - Iterative pre-Cantor approximations $\mathcal{C}_n$, explicit closed-form decompositions for $\mathcal{C}_0, \mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3$, and cylindrical decomposition $\mathcal{C}_n = \bigcup_{w : \mathrm{Fin}\,n \to \mathrm{Bool}} I_w$ into $2^n$ pairwise disjoint closed intervals of length $3^{-n}$.
   - Nonemptiness, containment of all preserved triadic endpoints, closedness, boundedness, compactness, perfection (with quantitative endpoint approximation), nowhere-denseness, Lebesgue measure zero (including the removed-interval series $\sum_{n=1}^\infty 2^{n-1}/3^n = 1$), continuum cardinality, self-similarity $\mathcal{C} = \mathcal{C}/3 \cup (2 + \mathcal{C})/3$, and exact Hausdorff dimension $\dim_{\mathrm{H}}(\mathcal{C}) = \log 2 / \log 3$.
   - Binary and ternary positional expansions on $[0, 1]$, dual expansions at dyadic and triadic rationals, uniqueness elsewhere, the $\{0, 2\}$-ternary characterization of $\mathcal{C}$, and the decomposition of $[0, 1] \setminus \mathcal{C}$ into pairwise disjoint removed middle-third open intervals $(a_w, b_w)$.
2. **Section 2 — The Cantor-Lebesgue Function**:
   - Binary-halving definition of $F$ on $\mathcal{C}$, well-definedness and compatibility across dual ternary/binary representations at triadic endpoints, non-injectivity ($F(1/3) = 1/2 = F(2/3)$), surjectivity onto $[0, 1]$, quantitative $3^{-m} \mapsto 2^{-m}$ modulus of uniform continuity on $\mathcal{C}$, and boundary values $F(0) = 0, F(1) = 1$.
   - Constant extension of $F$ across each removed interval $(a_w, b_w)$, continuity and monotonicity on $[0, 1]$, nowhere differentiability on $\mathcal{C}$ via digit-flip difference quotients, zero derivative off $\mathcal{C}$ and almost everywhere, and failure of the Fundamental Theorem of Calculus ($\int_0^1 F'(x)\,dx = 0 \neq 1 = F(1) - F(0)$).
   - Geometric construction of $F$ as the uniform limit of piecewise-linear polygonal approximants $F_n : [0, 1] \to [0, 1]$, explicit formulas for $F_1, F_2$, and repaired $F_3$, Cauchy estimates $|F_{n+1}(x) - F_n(x)| \le 2^{-(n+1)}$, and eventual constancy on $[0, 1] \setminus \mathcal{C}_n$.
3. **Section 3 — Lebesgue's Space-Filling Curves, Netto's Theorem, and Hausdorff's Theorem**:
   - Lebesgue's maps $F^2 : \mathcal{C} \to [0, 1]^2$ and $F^3 : \mathcal{C} \to [0, 1]^3$, their non-injectivity, surjectivity, uniform continuity, and nowhere differentiability on $\mathcal{C}$.
   - Piecewise-linear extensions $F^2_l : [0, 1] \to [0, 1]^2$ and $F^3_l : [0, 1] \to [0, 1]^3$, proving Lebesgue's theorem that both are continuous and map $[0, 1]$ surjectively onto $[0, 1]^2$ and $[0, 1]^3$.
   - Netto's theorem on the nonexistence of continuous bijections from $[0, 1]$ onto $[0, 1]^2$, $[0, 1]^3$, and $[0, 1]^d$ ($d \ge 2$), as well as between nonempty compact or second-countable Hausdorff topological manifolds of distinct dimensions.
   - Hausdorff's theorem that every nonempty compact subset of $\mathbb{R}^n$ (and every nonempty compact metric space) is a continuous image of $\mathcal{C}$, formalized both via the paper's explicit dyadic-block nested compact cover construction and via general compact metric space theory.

Two minor discrepancies in Section 2 of `CantorSet_CantorLebesgueFunction2.tex` (`arXiv:2108.13791v1`) are formally disproved by Lean counterexamples and repaired; see `## Formalization Notes`.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`CantorSetProperties.lean`](Papers/arxiv_2108_13791/CantorSetProperties.lean) | Section 1 | Pre-Cantor sets, topology, perfection, nowhere-denseness, Lebesgue measure, self-similarity, Hausdorff dimension |
| [`TernaryCharacterization.lean`](Papers/arxiv_2108_13791/TernaryCharacterization.lean) | Section 1 | Binary/ternary expansions on $[0, 1]$, $\{0, 2\}$-ternary characterization of $\mathcal{C}$, removed open intervals $(a_w, b_w)$ |
| [`CantorLebesgueFunction.lean`](Papers/arxiv_2108_13791/CantorLebesgueFunction.lean) | Section 2 | Cantor-Lebesgue function $F$ on $\mathcal{C}$ and $[0, 1]$, modulus of continuity, nowhere differentiability on $\mathcal{C}$, failure of FTC |
| [`PolygonalApproximation.lean`](Papers/arxiv_2108_13791/PolygonalApproximation.lean) | Section 2 | Polygonal approximants $F_n$, Cauchy bounds, uniform convergence to $F$, and $F_3$ piecewise formula repair |
| [`LebesgueSpaceFillingCurves.lean`](Papers/arxiv_2108_13791/LebesgueSpaceFillingCurves.lean) | Section 3 | Maps $F^2, F^3$ on $\mathcal{C}$, linear extensions $F^2_l, F^3_l$, and Lebesgue's continuity and surjectivity theorem |
| [`NettoAndHausdorff.lean`](Papers/arxiv_2108_13791/NettoAndHausdorff.lean) | Section 3 | Netto's dimension-invariance theorem on $[0, 1]^d$ and manifolds; Hausdorff's compact image theorem |
