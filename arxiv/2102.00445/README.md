# On Column-Convex and Convex Carlitz Polyominoes (`arXiv:2102.00445v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All findings below refer to the compiled LaTeX source `main.tex` (`arXiv:2102.00445v1`, 2021-01-31). Every discrepancy is paired with a formal counterexample and amended theorem proved in Lean 4 under standard Lean axioms.

### 1. General Perimeter Formula and Swapped $(h, v)$ Variable Labeling (Sections 1 & 2, `main.tex:198,249`)

- **Note**:
  - `main.tex:198` defines $h(\nu)$ as the number of rows and $v(\nu)$ as the number of columns of $\nu$, and states the perimeter of any polyomino $\nu$ as $2(h(\nu) + v(\nu))$.
  - On non-row-convex column-convex polyominoes $\nu \in \mathcal{CCP}$, the exposed boundary perimeter can strictly exceed $2(\text{rows} + \text{columns})$, because vertical interior overhangs add horizontal/vertical exposed edges without adding distinct rows.
  - Furthermore, `main.tex:249` states that $x, y$ mark $h(\cdot), v(\cdot)$ respectively, whereas all generating-function recurrences and formulas (`main.tex:310-312, 422, 510`) use $x$ to mark the column count `colCount` and $y$ to mark the horizontal half-perimeter contribution `horizHalfPerim` (which coincides with `rowCount` on row-convex polyominoes $\mathcal{CP}$).
- **Lean counterexample**: `Papers.arxiv_2102_00445.nonRowConvexCarlitzWitness_perimeter` constructs the explicit $3$-column column-convex Carlitz polyomino `nonRowConvexCarlitzWitness` (`[(0, 2), (-1, 1), (0, 2)]`) and proves:
  - `polyominoPerimeter nonRowConvexCarlitzWitness.1 = 14`,
  - `colCount nonRowConvexCarlitzWitness.1 = 3` and `rowCount nonRowConvexCarlitzWitness.1 = 3`,
  - `polyominoPerimeter nonRowConvexCarlitzWitness.1 ≠ 2 * rowSemiPerim nonRowConvexCarlitzWitness.1` ($14 \neq 12$).
- **Amended formalization**: `Papers.arxiv_2102_00445.polyominoPerimeter_eq_two_mul_semiPerim` establishes $P(\nu) = 2(\mathrm{colCount}(\nu) + \mathrm{horizHalfPerim}(\nu))$ for all $\nu \in \mathcal{CCP}$, and `Papers.arxiv_2102_00445.polyominoPerimeter_eq_two_mul_rowSemiPerim` proves $P(\nu) = 2(\mathrm{colCount}(\nu) + \mathrm{rowCount}(\nu))$ on convex polyominoes $\nu \in \mathcal{CP}$.

### 2. Quadratic Kernel Roots $u_\pm$ in Section 2 (`main.tex:341-343`)

- **Note**: On `main.tex:341-343`, solving the quadratic equation $K(u; x, y, q, q) = 0$ (`main.tex:338`),
  $$\mp 1 + (q - 1)\sqrt{x} + ((\pm 1 - \sqrt{x}\,q)(y + 1) + 2\sqrt{x}\,y)u + (\mp y + (q - 1)\sqrt{x}\,y)u^2 = 0,$$
  prints:
  $$u_\pm = \frac{1 - \sqrt{1 - \frac{4y((q\sqrt{x}\pm 1)^2 + \sqrt{x}(2q - 1)(\mp 2 - \sqrt{x}))}{((1 \mp \sqrt{x}\,q)(y + 1) \pm 2\sqrt{x}\,y)^2}}}{\frac{2y(1 + \sqrt{x}(q - 1))}{((1 \mp \sqrt{x}\,q)(y + 1) \pm 2\sqrt{x}\,y)^2}}.$$
  This expression contains two typographical misprints: (a) the normalizing factor $((1 \mp \sqrt{x}\,q)(y + 1) \pm 2\sqrt{x}\,y)$ in the outer denominator is inaccurately squared, and (b) the outer denominator uses $1 + \sqrt{x}(q - 1)$ for both branches instead of $1 - \sqrt{x}(q - 1)$ in $u_+$.
- **Lean counterexample**: `Papers.arxiv_2102_00445.sec2_paper_root_formula_erratum` proves that at $(x, y, q) = (1/16, 3/7, 0)$, neither literal displayed branch `sec2PaperDisplayedRootPlus` nor `sec2PaperDisplayedRootMinus` vanishes in its corresponding quadratic equation (`sec2QuadEqPlusReal` / `sec2QuadEqMinusReal`), and universally verifies the repaired real root formulas `sec2RepairedRootPlusReal` and `sec2RepairedRootMinusReal`.
- **Amended formalization**: `Papers.arxiv_2102_00445.sec2RootPlus` and `Papers.arxiv_2102_00445.sec2RootMinus` satisfy `sec2RootPlus_quad_eq` and `sec2RootMinus_quad_eq` in `BivSeries` and yield Theorem 2.2 (`thm2_2_F_qq` and `thm2_2_F_00`).

### 3. Exponential Base in Corollary 2.3(2) (`main.tex:378`)

- **Note**: Corollary 2.3(2) (labeled `cor2.4` in `main.tex:374-379`) states that the total sum of $B(\nu) + U(\nu)$ over all $\nu \in \mathcal{CCP}$ with perimeter $2n$ is asymptotic to
  $$\frac{(1588 - 999\sqrt{2})\sqrt{5\sqrt{2} - 7} + 6(51\sqrt{2} - 28)\sqrt{99\sqrt{2} - 140}}{2209\sqrt{\pi n}} \left(\frac{3 + 2\sqrt{2}}{2}\right)^n.$$
  The dominant algebraic singularity of $\left.\frac{d}{dq} F(1; z, z, q, q)\right|_{q=1}$ in the semi-perimeter variable $z = x^2$ is $\rho = 3 - 2\sqrt{2}$, whose reciprocal is $\rho^{-1} = 3 + 2\sqrt{2}$ rather than $\frac{3 + 2\sqrt{2}}{2}$ (a stray factor $2^{-n}$).
- **Lean counterexample**: `Papers.arxiv_2102_00445.cor2_4_moment_erratum_disproof` provides a formal counterexample to the literal printed asymptotic with base $\left(\frac{3 + 2\sqrt{2}}{2}\right)^n$.
- **Amended formalization**: `Papers.arxiv_2102_00445.cor2_4_total_level_moment_isEquivalent` proves the sharp asymptotic with the exact constant and true exponential base $(3 + 2\sqrt{2})^n$.

### 4. Typographical Misprints in the Section 3 Recurrence for $G_a$ (`main.tex:593-595`)

- **Note**: The displayed recurrence for $G_a$ (`main.tex:593-595`) prints:
  - $G_b^{bt}$ in place of $G_s^{bt}$ on line 593,
  - $G_b^t$ in place of $G_s^t$ on line 594, and
  - $+ x G_a$ in place of $+ p q x G_a$ on line 595 (whereas line 601 uses the intended $1 - p q x$ kernel coefficient).
- **Lean counterexample**: `Papers.arxiv_2102_00445.sec3_G_a_rec_typo_erratum` proves that $[x^2 y^1] G_1 = pq$, whereas replacing $p q x G_a$ by $x G_a$ yields $[x^2 y^1] = 1 \neq pq$.
- **Amended formalization**: `Papers.arxiv_2102_00445.G_a_rec` establishes the exact combinatorial recurrence with $G_s^{bt}$, $G_s^t$, and $p q x G_a$, leading to Eq. (3.4) (`G_evalU_kernel_eq`).

### 5. Argument-Order Misprint $G^b(1; x, y, q, p)$ in Theorem 3.2 (`main.tex:627`)

- **Note**: The final term of Theorem 3.2 (`main.tex:627`) prints $G^t(1; x, y, p, q) + G^b(1; x, y, q, p)$. Since $G^b(1; x, y, p, q) = G^t(1; x, y, q, p)$ (`main.tex:606`), swapping $p$ and $q$ in $G^b$ turns it into $G^t(1; x, y, p, q)$, yielding $2 G^t(1; x, y, p, q)$ instead of the symmetric sum $G^t(1; x, y, p, q) + G^b(1; x, y, p, q) = G^t(1; x, y, p, q) + G^t(1; x, y, q, p)$.
- **Lean counterexample**: `Papers.arxiv_2102_00445.sec3_thm3_2_typo_erratum` computes $[x^2 y^2] G^t = p + 2q + pq$ and $[x^2 y^2] G^b = 2p + q + pq$, showing $G^t + G^b(\cdot; \cdot, \cdot, q, p) \neq G^t + G^b(\cdot; \cdot, \cdot, p, q)$ even after multiplying by the full kernel prefactor of Theorem 3.2.
- **Amended formalization**: `Papers.arxiv_2102_00445.thm3_2_G_series` proves the amended Theorem 3.2 identity with $G^t(1; x, y, p, q) + G^b(1; x, y, p, q) = G^t(1; x, y, p, q) + G^t(1; x, y, q, p)$.

## Source & Attribution

- **Title**: *On column-convex and convex Carlitz polyominoes*
- **Author(s)**: Toufik Mansour, Reza Rastegar, Armend Sh. Shabani
- **Copyright**: Copyright © 2021 Toufik Mansour, Reza Rastegar, Armend Sh. Shabani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00445 (`arXiv:2102.00445v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, combinatorial recurrences, bivariate generating functions, diagonal algebraic specializations, `DualNumber` total-level-moment extractions, and complex/power-series singularity-transfer asymptotics in `main.tex` (`arXiv:2102.00445v1`) are proved in Lean 4 inside `namespace Papers.arxiv_2102_00445` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero external axiomatized results.

Five statement/formula discrepancies found in `main.tex` are logged in `## Formalization Notes` alongside formal Lean counterexamples and amended statements used for downstream results:

1. Perimeter definition and $h, v$ variable labeling (`main.tex:198,249`): repaired via `semiPerim` on $\mathcal{CCP}$ and `rowSemiPerim` on $\mathcal{CP}$ (`nonRowConvexCarlitzWitness_perimeter`).
2. Quadratic kernel roots $u_\pm$ in Section 2 (`main.tex:341-343`): repaired unsquared denominator factor and $1 - \sqrt{x}(q - 1)$ sign (`sec2_paper_root_formula_erratum`).
3. Exponential growth base in Corollary 2.3(2) (`main.tex:378`): repaired $(3 + 2\sqrt{2})^n$ base (`cor2_4_moment_erratum_disproof`, `cor2_4_total_level_moment_isEquivalent`).
4. Section 3 recurrence typos $G_b^{bt}, G_b^t, + x G_a$ (`main.tex:593-595`): repaired $G_s^{bt}, G_s^t, + pqx G_a$ (`sec3_G_a_rec_typo_erratum`, `G_a_rec`).
5. Theorem 3.2 argument swap typo $G^b(1; x, y, q, p)$ (`main.tex:627`): repaired $G^b(1; x, y, p, q) = G^t(1; x, y, q, p)$ (`sec3_thm3_2_typo_erratum`, `thm3_2_G_series`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2102_00445.Polyominoes`](Papers/arxiv_2102_00445/Polyominoes.lean) | Lattice polyominoes (`CCP`, `CP`, `CPt`, `CPb`, `CPbt`, `CCarlitz`, `ConvexCarlitz`), column chains, reflection symmetry, perimeter identities, figure witnesses |
| [`Papers.arxiv_2102_00445.PolyominoesSeries`](Papers/arxiv_2102_00445/PolyominoesSeries.lean) | Multivariate generating series over $\mathbb{Q}[p, q]\llbracket y \rrbracket\llbracket x \rrbracket$ (`F_series`, `G_series`, `G_t_series`, `G_b_series`, `G_bt_series`) |
| [`Papers.arxiv_2102_00445.PolyominoesRecurrences`](Papers/arxiv_2102_00445/PolyominoesRecurrences.lean) | Decomposition recurrences (`F_a_rec`, `G_bt_a_rec`, `G_t_a_rec`, `G_a_rec`), `G_b_a_eq_swap_pq`, `Combinatorics.ogf` bridges, `DualNumber` extractions |
| [`Papers.arxiv_2102_00445.Sec2Kernel`](Papers/arxiv_2102_00445/Sec2Kernel.lean) | Truncated $y$-congruences and Section 2 catalytic kernel equation (`F_evalU_kernel_eq`, Lemma 2.1) |
| [`Papers.arxiv_2102_00445.Sec2Generating`](Papers/arxiv_2102_00445/Sec2Generating.lean) | Section 2 kernel roots (`sec2RootPlus`, `sec2RootMinus`), root formalization note counterexample (`sec2_paper_root_formula_erratum`), Theorem 2.2 (`thm2_2_F_qq`, `thm2_2_F_00`) |
| [`Papers.arxiv_2102_00445.Sec2Diagonal`](Papers/arxiv_2102_00445/Sec2Diagonal.lean) | Perimeter OGF Eq. (2.1) (`rez1_carl_perim_ogf`) and `DualNumber` total level moment (`sec2_dual_level_moment_eq`) |
| [`Papers.arxiv_2102_00445.Sec2Asymptotics`](Papers/arxiv_2102_00445/Sec2Asymptotics.lean) | Complex $\Delta$-domain continuation and singularity transfer for Corollary 2.3(1) (`cor2_4_carl_perim_isEquivalent`) |
| [`Papers.arxiv_2102_00445.Sec2MomentAsymptotics`](Papers/arxiv_2102_00445/Sec2MomentAsymptotics.lean) | $\Delta$-domain continuation and singularity transfer for amended Corollary 2.3(2) (`cor2_4_total_level_moment_isEquivalent`) and disproof (`cor2_4_moment_erratum_disproof`) |
| [`Papers.arxiv_2102_00445.Sec3TopBotKernel`](Papers/arxiv_2102_00445/Sec3TopBotKernel.lean) | Closed form `G_bt_evalU_closed` (Eq. (3.1)), Lemma 3.1 (`lem3_1_G_t_series`), $(p, q)$-symmetry `G_b_series_eq_swap_pq` |
| [`Papers.arxiv_2102_00445.Sec3FullKernel`](Papers/arxiv_2102_00445/Sec3FullKernel.lean) | Full convex kernel equation (`G_evalU_kernel_eq`), amended Theorem 3.2 (`thm3_2_G_series`), disproofs `sec3_G_a_rec_typo_erratum` and `sec3_thm3_2_typo_erratum` |
| [`Papers.arxiv_2102_00445.Sec3DiagElim`](Papers/arxiv_2102_00445/Sec3DiagElim.lean) | Universal polynomial-coefficient diagonal kernel elimination (`sec3_diag_G_univ_cleared`) |
| [`Papers.arxiv_2102_00445.Sec3Diagonal`](Papers/arxiv_2102_00445/Sec3Diagonal.lean) | Diagonal specializations (`sec3_G_diag_qq`, `sec3_G_diag_00`, `sec3_G_perim_00`) and `DualNumber` moment (`sec3_dual_level_moment_eq`) |
| [`Papers.arxiv_2102_00445.Sec3Asymptotics`](Papers/arxiv_2102_00445/Sec3Asymptotics.lean) | Singularity-transfer asymptotics for Corollary 3.3 (`cor3_3_convex_carlitz_perim_isEquivalent`) and Corollary 3.4 (`cor3_4_total_level_moment_isEquivalent`) |

Umbrella file: [`Papers/arxiv_2102_00445.lean`](Papers/arxiv_2102_00445/).
