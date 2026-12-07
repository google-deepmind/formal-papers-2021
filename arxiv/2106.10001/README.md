# The Reciprocals of Tails of the Alternating Riemann Zeta Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zhonghua Li and Lu Yan**, *"The reciprocals of tails of the alternating Riemann zeta function"*, `arXiv:2106.10001v1` (2021).

## Formalization Notes

### Source Statement Notes & Formalization notes (`arXiv:2106.10001v1`)

Formalization notes for Zhonghua Li and Lu Yan, *The reciprocals of tails of the alternating Riemann zeta function*, `arXiv:2106.10001v1` (`main.tex`).

### 1. Threshold Subscript Typo in Theorem 3.1(iii)

- **Source location**: Section 3, Theorem 3.1 (``, ``), `main.tex`, lines 414–418 (`arXiv:2106.10001v1`).
- **Note**: Item (iii) introduces a positive integer $k_{s,\mathrm{odd}}$ and states that the double inequality
  $$\frac{1}{g_s(k)+1} - \frac{1}{g_s(k+1)+1} < \frac{1}{(2k-1)^s} - \frac{1}{(2k)^s} < \frac{1}{g_s(k)} - \frac{1}{g_s(k+1)}$$
  holds "for any integer $k \ge k_{s,\mathrm{even}}$", whereas the conclusion asserts the odd-index tail enclosure
  $$\frac{1}{g_s\left(\frac{n+1}{2}\right)+1} < \zeta_n^*(s) < \frac{1}{g_s\left(\frac{n+1}{2}\right)}$$
  for every positive odd integer $n \ge 2 k_{s,\mathrm{odd}} - 1$. As confirmed by the introductory formulation in Section 2 (`main.tex`, lines 208–209) and the proof of Theorem 3.1 (`main.tex`, lines 444–449; note also line 450 writes "even" for "odd" when restating line 424), the intended domain in item (iii) is $k \ge k_{s,\mathrm{odd}}$.
- **Counterexample to the literal printed condition**: With $k \ge k_{s,\mathrm{even}}$ in item (iii), $k_{s,\mathrm{odd}} \ge 1$ is unconstrained by the hypotheses. Taking $s = 3$, the paper's cubic polynomials
  $$f_3(x) = -16x^3 + 12x^2 - 9x + 1, \qquad g_3(x) = 16x^3 - 36x^2 + 33x - 12$$
  from Lemmas 2.3 and 2.4 (`Papers.arxiv_2106_10001.evenBoundPoly3`, `Papers.arxiv_2106_10001.oddBoundPoly3`), $k_{3,\mathrm{even}} = 11$, and $k_{3,\mathrm{odd}} = 2$, every literal assumption of Theorem 3.1 holds (including $|f_3(k)| \to \infty$, $g_3(k) \to +\infty$, nonvanishing of all denominators $f_3(k), f_3(k)+1$ for $k \ge 11$ and $g_3(k), g_3(k)+1$ for $k \ge 1$, item (ii) for $k \ge 11$, and item (iii) for $k \ge 11$). However, at the odd integer $n = 3 = 2 k_{3,\mathrm{odd}} - 1$, one has $g_3\left(\frac{3+1}{2}\right) = g_3(2) = 38$, while summing the first six positive odd-even pairs of $\zeta_3^*(3)$ already exceeds $\frac{1}{38}$, so $\zeta_3^*(3) > \frac{1}{38} = \frac{1}{g_3((3+1)/2)}$. Conversely, in Subsection 3.4 ($s = 4$, $k_{4,\mathrm{even}} = 5$, $k_{4,\mathrm{odd}} = 6$), `Papers.arxiv_2106_10001.not_oddBoundPoly4_telescoping_bounds_five` shows that $g_4$ does not satisfy the double inequality at $k = k_{4,\mathrm{even}} = 5$, whereas Lemma 2.6 establishes it for $k \ge k_{4,\mathrm{odd}} = 6$.
  - Formal counterexamples in `Papers/arxiv_2106_10001/UnifiedBounds.lean`:
    `Papers.arxiv_2106_10001.one_div_thirty_eight_lt_dirichletEtaRealTail_three_three`,
    `Papers.arxiv_2106_10001.counterexample_bounds_of_poly_k_even_typo`, and
    `Papers.arxiv_2106_10001.not_forall_odd_bounds_of_k_even_threshold`.
- **Formalized statement**: Replacing $k \ge k_{s,\mathrm{even}}$ in item (iii) by $k \ge k_{s,\mathrm{odd}}$ yields the sharp valid theorem, formalized as `Papers.arxiv_2106_10001.dirichletEtaRealTail_bounds_of_poly` (and signed-limit specialization `Papers.arxiv_2106_10001.dirichletEtaRealTail_bounds_of_poly_signed`) in `Papers/arxiv_2106_10001/UnifiedBounds.lean`. All four main results (Theorems 1.1–1.4) hold without modification.

## Source & Attribution

- **Title**: *The reciprocals of tails of the alternating Riemann zeta function*
- **Authors**: Zhonghua Li and Lu Yan (School of Mathematical Sciences, Tongji University, Shanghai, China)
- **Copyright**: Copyright © 2021 Zhonghua Li and Lu Yan, retained under the Creative Commons Attribution 4.0 International license (`CC BY 4.0`).
- **Source**: https://arxiv.org/abs/2106.10001 (`arXiv:2106.10001v1`, submitted 18 June 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is provided "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2106_10001.lean` and `Papers/arxiv_2106_10001/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the preprint above, translating its definitions, lemmas, and theorems into mechanically verified Lean 4 proofs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems of `arXiv:2106.10001v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external pillar assumptions. Every declaration in this formalization resides inside `namespace Papers.arxiv_2106_10001`.

For an integer $n \ge 1$ and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$, the $n$-th tail of the alternating Riemann zeta (Dirichlet eta) series
$$\zeta_n^*(s) = \sum_{k=n}^{\infty} \frac{(-1)^{k+1}}{k^s}$$
converges conditionally on $0 < \mathrm{Re}(s) \le 1$ (including $s = 1$) and absolutely on $\mathrm{Re}(s) > 1$. To model conditional convergence faithfully at $s = 1$ without relying on unconditional `tsum` defaults, `PaperLib.NumberTheory.DirichletEta.Tail` defines `dirichletEtaTail n s` on $\mathbb{C}$ and `dirichletEtaRealTail n s` on $\mathbb{R}$ directly as the sequential limit $\lim_{N \to \infty} \sum_{k=n}^N (-1)^{k+1} k^{-s}$, proving compatibility with `dirichletEta` ($\eta(s) = (1 - 2^{1-s})\zeta(s)$, $\eta(1) = \log 2$), real-axis agreement (`Papers.arxiv_2106_10001.inv_dirichletEtaTail_ofReal_re`), absolute summability of the odd-even paired series for all real $s > 0$, and strict alternating signs ($\zeta_n^*(s) < 0$ for even $n \ge 2$ and $\zeta_n^*(s) > 0$ for odd $n \ge 1$).

The four main results of the paper give closed formulas for the integer parts $\lfloor \zeta_n^*(s)^{-1} \rfloor$ at $s = 1, 2, 3, 4$:

1. **Theorem 1.1 ($s = 1$)**: For every integer $n \ge 1$,
   $$\left\lfloor \zeta_n^*(1)^{-1} \right\rfloor = \begin{cases} -2n & \text{if } n \ge 2 \text{ is even,} \\ 2n - 1 & \text{if } n \ge 1 \text{ is odd.} \end{cases}$$
2. **Theorem 1.2 ($s = 2$)**: For every integer $n \ge 1$,
   $$\left\lfloor \zeta_n^*(2)^{-1} \right\rfloor = \begin{cases} -(2n^2 - 2n + 1) - 1 & \text{if } n \ge 2 \text{ is even,} \\ 2n^2 - 2n + 1 & \text{if } n \ge 1 \text{ is odd.} \end{cases}$$
3. **Theorem 1.3 ($s = 3$)**:
   $$\left\lfloor \zeta_n^*(3)^{-1} \right\rfloor = \begin{cases} -\left(2n^3 - 3n^2 + \frac{9}{2}n - \frac{5}{2}\right) - \frac{3}{2} & \text{if } n \ge 22 \text{ is even,} \\ 2n^3 - 3n^2 + \frac{9}{2}n - \frac{5}{2} & \text{if } n \ge 7 \text{ is odd.} \end{cases}$$
4. **Theorem 1.4 ($s = 4$)**:
   $$\left\lfloor \zeta_n^*(4)^{-1} \right\rfloor = \begin{cases} -(2n^4 - 4n^3 + 8n^2 - 6n - 8) - 1 & \text{if } n \ge 10 \text{ is even,} \\ 2n^4 - 4n^3 + 8n^2 - 6n - 8 & \text{if } n \ge 11 \text{ is odd.} \end{cases}$$

### Notation and Formalization Notes

- **Unsigned infinity in polynomial limits**: In Section 2 (line 205) and Theorem 3.1(i) (line 408), the paper writes $\lim_{k \to \infty} f_s(k) = \lim_{k \to \infty} g_s(k) = \infty$ following standard unsigned-infinity calculus notation ($|f_s(k)| \to +\infty$, so $1 / f_s(k) \to 0$), since $f_1, f_2, f_3, f_4$ have negative leading coefficients ($f_s(k) \to -\infty$) while $g_1, g_2, g_3, g_4$ have positive leading coefficients ($g_s(k) \to +\infty$). `Papers.arxiv_2106_10001.dirichletEtaRealTail_bounds_of_poly` formalizes condition (i) as $|f_s(k)| \to +\infty$ and $|g_s(k)| \to +\infty$; `Papers.arxiv_2106_10001.even_poly_lt_neg_one_of_telescoping` and `Papers.arxiv_2106_10001.odd_poly_pos_of_telescoping` further prove that the telescoping inequalities automatically force $f_s(k) < -1$ (for $k \ge k_{s,\mathrm{even}}$), $f_s(k) \to -\infty$, $g_s(k) > 0$ (for $k \ge k_{s,\mathrm{odd}}$), and $g_s(k) \to +\infty$, ensuring all denominators are strictly nonzero.
- **Exact half-integer expressions at $s = 3$**: In Theorem 1.3, the expressions $\frac{9}{2}n - \frac{5}{2}$ and $-\frac{3}{2}$ evaluate to integers depending on the parity of $n$. To avoid truncated integer division, `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_three_of_even`, `_of_odd`, and `_three` state the identity in $\mathbb{Q}$ via `(⌊(dirichletEtaRealTail n 3)⁻¹⌋ : ℚ)`, accompanied by integer-indexed forms `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_three_two_mul` and `_two_mul_add_one` in $\mathbb{Z}$ as well as complex-inverse real-part corollaries `Papers.arxiv_2106_10001.floor_re_inv_dirichletEtaTail_one`..`_four`.
- **Statement note on Theorem 3.1(iii)**: Item (iii) of Theorem 3.1 (`main.tex`, line 418) contains a typographical subscript $k \ge k_{s,\mathrm{even}}$ in place of $k \ge k_{s,\mathrm{odd}}$; see [Formalization Notes](#formalization-notes) for the counterexample and amended statement.

## Section-to-Module Mapping

| Paper Section | Source Labels | Lean Module | Main Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Definitions) | `` | `PaperLib.NumberTheory.DirichletEta.Tail`, `Papers.arxiv_2106_10001.UnifiedBounds` | `dirichletEtaTail`, `dirichletEtaRealTail`, `Papers.arxiv_2106_10001.inv_dirichletEtaTail_ofReal_re`, `Papers.arxiv_2106_10001.inv_dirichletEtaTail_ofReal_im` |
| Section 1 (Main Theorems 1.1–1.4) | ``–`` | `Papers.arxiv_2106_10001.MainTheorems` | `Papers.arxiv_2106_10001.floor_inv_dirichletEtaRealTail_one`..`_four`, `Papers.arxiv_2106_10001.floor_re_inv_dirichletEtaTail_one`..`_four` |
| Section 2 (Bounding Polynomials) | ``, ``–`` | `Papers.arxiv_2106_10001.Defs`, `Papers.arxiv_2106_10001.PolyBounds` | `Papers.arxiv_2106_10001.evenBoundPoly1`..`evenBoundPoly4`, `Papers.arxiv_2106_10001.oddBoundPoly1`..`oddBoundPoly4`, `tendsto_*_atBot`/`atTop`, `evenBoundPoly*_lt_neg_one`, `oddBoundPoly*_pos` |
| Section 2 (Telescoping Inequalities) | ``, ``–`` | `Papers.arxiv_2106_10001.Inequalities` | `Papers.arxiv_2106_10001.boundPoly1_telescoping_bounds`, `boundPoly2_telescoping_bounds`, `evenBoundPoly3_telescoping_bounds`, `oddBoundPoly3_telescoping_bounds`, `evenBoundPoly4_telescoping_bounds`, `oddBoundPoly4_telescoping_bounds`, `exists_bound_polys_of_le_four` |
| Section 3 (Unified Proof & Enclosures) | ``, `` | `Papers.arxiv_2106_10001.UnifiedBounds`, `Papers.arxiv_2106_10001.MainTheorems` | `Papers.arxiv_2106_10001.dirichletEtaRealTail_bounds_of_poly`, `dirichletEtaRealTail_bounds_of_poly_signed`, `dirichletEtaRealTail_bounds_of_poly_nonvacuous`, `dirichletEtaRealTail_one_even_bounds`..`dirichletEtaRealTail_four_odd_bounds` |
| Paper Umbrella | All sections | `Papers.arxiv_2106_10001` | Re-exports `Defs`, `PolyBounds`, `Inequalities`, `UnifiedBounds`, and `MainTheorems` |
