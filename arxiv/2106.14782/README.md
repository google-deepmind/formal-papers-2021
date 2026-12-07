# Weighted Unary-Binary Trees, Hex-Trees, Marked Ordered Trees, and Related Structures

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered
trees, and related structures"* (`arXiv:2106.14782`, August 16, 2021 revision incorporating
`arXiv:2105.03350`), proved in full under standard Lean axioms (`0` `sorry`s, `0` megatheorem
axioms).

## Source & Attribution

- **Title**: *Weighted unary-binary trees, Hex-trees, marked ordered trees, and related structures*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2021 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14782 (`arXiv:2106.14782v2`, August 16, 2021 revision)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Architecture

This formalization covers all combinatorial structures, algebraic and rational-in-$u$ generating
functions, constructive bijections, worked finite examples (Figures 1–2 and Table 1), and complex
analytic asymptotic expansions in Sections 1–6 of `arXiv:2106.14782` (August 16, 2021 revision),
under standard Lean axioms. All paper-specific declarations reside in
`namespace Papers.arxiv_2106_14782` and are re-exported by the umbrella module
`Papers.arxiv_2106_14782` (`Papers/arxiv_2106_14782.lean`).

Reusable analytic combinatorics infrastructure developed for the Mellin and Flajolet–Odlyzko
singularity analyses is placed in `PaperLib.Combinatorics.Analytic`:

- `PaperLib/Combinatorics/Analytic/DyadicLambertSeries.lean`: Dyadic Lambert series $L_2(u)$ and
  exponential harmonic sum $H_2(w) = L_2(e^{-w})$, $2$-adic valuation power series expansion,
  doubling equation $H_2(w) - H_2(2w) = (e^{2w} - 1)^{-1}$, non-sectorial boundary blow-up, and
  Cauchy rectangle exponential decay of strip Fourier coefficients.
- `PaperLib/Combinatorics/Analytic/DyadicHarmonicSum.lean`: Flajolet–Prodinger sectorial Mellin
  asymptotic expansion of $H_2(w)$ on open subsectors $|\arg w| \le \theta_0 < \pi / 2$ with
  explicit $O(|w|)$ error and residue identity $\Gamma(\chi_k)\zeta(\chi_k) = (\log 2)\hat{g}(-k)$.
- `PaperLib/Combinatorics/Analytic/HortonStrahlerFluctuation.lean`: Periodic real Fourier series
  $\psi : \mathbb{R} \to \mathbb{R}$ governing Horton–Strahler register fluctuations, proving
  continuity, complex-series equality, unit periodicity $\psi(x + 1) = \psi(x)$, and non-constancy.

Four minor algebraic and normalization discrepancies identified in the source text are documented in
[Formalization Notes](#formalization-notes), with both formal refutations of the literal printed
expressions and full proofs of the repaired formulas.

## Source-to-Lean Correspondence

| Source Section / Item (`arXiv:2106.14782`, Aug 16, 2021 revision) | Module (`Papers/arxiv_2106_14782/`) | Key Declarations (`Papers.arxiv_2106_14782.*`) |
| --- | --- | --- |
| **§1** Introduction & OEIS A002212 overview (`main.tex:73–103`) | `UnaryBinaryHex.lean`, `SkewDyckPaths.lean` | `unaryBinarySeries_eq`, `hexTreeSeries_eq`, `oeisA002212_six_counts_eq` |
| **§2** Planar binary trees, Catalan substitution $z = \frac{u}{(1+u)^2}$, and register recurrences (`main.tex:104–265`) | `BinaryHortonStrahler.lean` | `hortonStrahler`, `binaryRegCount`, `binaryRegSeries_succ`, `binaryRegParam`, `X_eq_binaryRegParam_mul_inv_one_add_sq` |
| **§2** Explicit $R_p(z) = \frac{1 - u^2}{u}\frac{u^{2^p}}{1 - u^{2^{p+1}}}$, uniqueness, worked 6-node example (`main.tex:157–275`) | `BinaryHortonStrahler.lean` | `hortonStrahler_rec_unique`, `binaryRegSeries_eq_explicit`, `sectionTwoExampleTree`, `hortonStrahler_sectionTwoExampleTree` |
| **§3** $a$-weighted unary-binary trees & Hex-trees ($a = 1$), quadratic equation & kernel $z = \frac{u}{1 + (a+2)u + u^2}$ (`main.tex:278–505`) | `UnaryBinaryHex.lean` | `UnaryBinaryTree`, `unaryBinarySeries_eq`, `two_mul_X_mul_unaryBinarySeries_eq_sub_posSqrt`, `unaryBinaryParam`, `HexTree`, `hexTreeEquivUnaryBinary` |
| **§3** Register series $R_{a,p}(z)$, generalized trinomial coefficients, and dyadic valuation sum (`main.tex:506–524`; Note 1) | `UnaryBinaryRegister.lean` | `ubHortonStrahler`, `ubRegSeries_eq_explicit`, `unaryBinaryCount_eq_genTrinomialInt`, `prodingerLine510Formula_eq_neg_unaryBinaryCount`, `ubTotalRegisterSeries_eq_dyadic`, `hexRegSeries_eq_explicit` |
| **§3** $\Delta$-domain continuation of $u_a(z)$, tree-count asymptotics $[z^n] N_a(z)$, and $[z^n](\sqrt{1-z}\log(1-z))$ (`main.tex:525–600`) | `UnaryBinaryAsymptotics.lean` | `analyticUBParam`, `unaryBinaryCount_isEquivalent`, `unaryBinaryCount_sub_sqrtOneSubCoeff_isBigO`, `sqrtLogCoeff_eq_harmonic`, `sqrtLogCoeff_asymptotic` |
| **§3** Complex continuation & sectorial Mellin singular expansion of total register series (`main.tex:549–596`) | `RegisterSingularExpansion.lean` | `analyticTotalRegister`, `iteratedDeriv_analyticTotalRegister_div_factorial`, `ubSingularModel`, `analyticTotalRegister_local_expansion` |
| **§3** **Theorem 1**: Asymptotic average Horton–Strahler numbers for $a$-weighted unary-binary trees, binary trees ($a = 0$), and Hex-trees ($a = 1$) (`main.tex:597–633`; Note 2) | `RegisterAsymptotics.lean` | `ubAverageRegister_asymptotic`, `binaryAverageRegister_asymptotic`, `hexAverageRegister_asymptotic`, `prodingerLine628OscSum_eq`, `not_tendsto_sub_prodingerLine628_zero` |
| **§4** Marked ordered trees, Figures 1–2, bijection with $1$-unary-binary trees, and $A(z)$ (`main.tex:634–780`) | `MarkedOrderedTrees.lean` | `MarkedOrderedTree`, `MarkedOrderedTree.figure2_cases`, `markedOrderedTreeEquivUnaryBinary`, `markedTreeCount_values`, `markedTreeSeries_eq`, `two_mul_markedTreeSeries_eq_sub_posSqrt` |
| **§4** Skew Dyck paths, forbidden $UL$/$LU$ characterization of self-avoidance, and contour bijection (`main.tex:781–839`) | `SkewDyckPaths.lean` | `SkewDyckPath`, `skewDyck_nodup_iff_noULLU`, `isSkewDyckWord_iff_nodup`, `markedTreeEquivSkewDyckPath`, `card_skewDyckPath`, `hexTreeEquivMarkedTree` |
| **§5** Leaf distribution $F(z, u)$, total leaves $L(z) = \frac{z}{1 - v}$, and average leaf count $\sim \frac{2}{5} n$ (`main.tex:95, 840–865`; Note 3) | `MarkedTreeLeaves.lean` | `markedLeafPoly_four`, `markedLeafSeries_eq`, `markedLeafSeries_ne_typo_rhs`, `two_mul_markedLeafSeries_eq_sub_posSqrt`, `markedTotalLeavesSeries_eq_X_mul_inv`, `markedAverageLeaves_isEquivalent`, `not_markedAverageLeaves_isEquivalent_div_ten` |
| **§5** Node-chain height, bounded-height $p_h(z)$ & tail $q_h(z)$ closed forms, Figure 1 check (`main.tex:867–885`; Note 4a) | `MarkedTreeHeightSeries.lean` | `MarkedOrderedTree.nodeHeight`, `markedHeightBoundSeries_succ_eq_symbolic`, `markedHeightBoundSeries_three_ne_typo_rhs`, `markedHeightBoundSeries_succ_eq_closed`, `markedHeightTailSeries_succ_eq_closed`, `markedTotalHeight_four` |
| **§5** $\Delta$-domain continuation of $\frac{1}{z}\sum_{h \ge 1} q_h(z)$ and sectorial Euler–Maclaurin limit (`main.tex:885–905`) | `MarkedTreeHeightAnalytic.lean` | `analyticHeightTailSum`, `differentiableOn_analyticHeightTailSum`, `iteratedDeriv_analyticHeightTailSum_div_factorial`, `heightEulerConst`, `tendsto_sector_eulerMaclaurin` |
| **§5** $(X)$-adic limit $p_h \to A$, singular expansion $-\frac{3}{2}\log(1 - 5z)$, and average height $\sim \frac{3}{\sqrt{5}}\sqrt{\pi n}$ (`main.tex:96, 878, 888–920`; Note 4b) | `MarkedTreeHeight.lean` | `X_pow_dvd_markedTreeSeries_sub_markedHeightBoundSeries`, `analyticHeightTailSum_local_expansion`, `markedTotalHeight_succ_isEquivalent`, `markedAverageHeight_isEquivalent`, `not_markedAverageHeight_isEquivalent_two_div_sqrt_five` |
| **§6** Multi-edge trees ($\mathscr{E}$, $\mathscr{F}$), bijection with uncoloured unary-binary trees, and generating series (`main.tex:926–965, 1850–1875`) | `MultiEdgeTrees.lean` | `MultiEdgeTree`, `multiEdgeTreeEquivUnaryBinaryOfSize`, `multiEdgeTreeCount_three`, `multiEdgeTreeSeries_eq_quad`, `two_mul_X_mul_multiEdgeTreeSeries_eq_sub_posSqrt` |
| **§6** $3$-Motzkin paths, constructive bijection with multi-edge trees, and all 10 Table 1 pairs for $n = 3$ (`main.tex:966–1849`) | `ThreeMotzkinBijection.lean` | `ColoredMotzkinPath`, `multiEdgeTreeEquivThreeMotzkin`, `multiEdgeTreeSeries_eq_one_add_X_mul_threeMotzkinSeries`, `two_mul_X_sq_mul_threeMotzkinSeries_eq_sub_posSqrt`, `multiEdgeTreeEquivThreeMotzkin_examples` |
| **§6** Six-way OEIS A002212 equivalence across all six combinatorial families (`main.tex:101–103, 1850–1875`) | `SkewDyckPaths.lean` | `skewDyckPathEquivThreeMotzkin`, `oeisA002212_six_counts_eq` |

## Formalization Notes

This section records four minor algebraic and normalization discrepancies noted while formalizing
Helmut Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related
structures"* (`arXiv:2106.14782`, August 16, 2021 revision incorporating `arXiv:2105.03350`) in
Lean 4. In each case, both a formal refutation of the literal printed expression and a
machine-checked proof of the repaired statement are provided in `Papers.arxiv_2106_14782`.

---

### 1. Index Shift in Lagrange Inversion for Unary-Binary Tree Counts (Section 3, `main.tex` lines 509–511)

- **Source passage** (Section 3, lines 509–511): Applying Cauchy's integral formula under the
  substitution $z = \frac{u}{1 + (a + 2)u + u^2}$, the text writes
  $$[z^n](1 + u)
    = \frac{1}{2\pi i}\oint \frac{dz}{z^{n+1}}(1 + u)
    = \frac{1}{2\pi i}\oint \frac{du\,(1 - u^2)(1 + (a + 2)u + u^2)^{n+1}}{(1 + (a + 2)u + u^2)^2\, u^{n+1}}(1 + u)
    = [u^{n+1}](1 - u)(1 + u)^2(1 + (a + 2)u + u^2)^{n-1}$$
  and expands this as
  $$\binom{n - 1;\, 1, a + 2, 1}{n + 1} + \binom{n - 1;\, 1, a + 2, 1}{n}
    - \binom{n - 1;\, 1, a + 2, 1}{n - 1} - \binom{n - 1;\, 1, a + 2, 1}{n - 2}.$$
- **Observation**: Because $dz = \frac{1 - u^2}{(1 + (a + 2)u + u^2)^2}\, du$ and
  $\frac{1}{z^{n+1}} = \frac{(1 + (a + 2)u + u^2)^{n+1}}{u^{n+1}}$, the contour integral
  $\frac{1}{2\pi i}\oint \frac{du}{u^{n+1}}(1 - u)(1 + u)^2(1 + (a + 2)u + u^2)^{n-1}$ extracts
  $[u^n]$, not $[u^{n+1}]$. Expanding $(1 - u)(1 + u)^2 = 1 + u - u^2 - u^3$, the correct
  four-term coefficient is
  $$[u^n](1 - u)(1 + u)^2(1 + (a + 2)u + u^2)^{n-1}
    = \binom{n - 1;\, 1, a + 2, 1}{n} + \binom{n - 1;\, 1, a + 2, 1}{n - 1}
      - \binom{n - 1;\, 1, a + 2, 1}{n - 2} - \binom{n - 1;\, 1, a + 2, 1}{n - 3}.$$
  By symmetry of the generalized trinomial coefficients
  ($\binom{n - 1;\, 1, a + 2, 1}{k} = \binom{n - 1;\, 1, a + 2, 1}{2n - 2 - k}$), one has
  $\binom{n - 1;\, 1, a + 2, 1}{n} = \binom{n - 1;\, 1, a + 2, 1}{n - 2}$ and
  $\binom{n - 1;\, 1, a + 2, 1}{n + 1} = \binom{n - 1;\, 1, a + 2, 1}{n - 3}$, so the printed
  $[u^{n+1}]$ expansion collapses to
  $\binom{n - 1;\, 1, a + 2, 1}{n - 3} - \binom{n - 1;\, 1, a + 2, 1}{n - 1}$, which is strictly
  negative for all $n \ge 1$ and equals $-[z^n] N_a(z)$. Note that the subsequent contour integral
  for the tail series $[z^n] S_p(z)$ on lines 513–521 uses the unshifted contour integral correctly.
- **Lean 4 declarations** (`UnaryBinaryRegister.lean`):
  - Disproof of literal display: `Papers.arxiv_2106_14782.prodingerLine510Formula_eq_neg_unaryBinaryCount`
    and `Papers.arxiv_2106_14782.prodingerLine510Formula_neg` (showing
    `prodingerLine510Formula a n = -(unaryBinaryCount a n : ℤ) < 0` for all $n \ge 1$).
  - Repaired formula: `Papers.arxiv_2106_14782.unaryBinaryCount_eq_genTrinomialInt` (proving for all
    $n \ge 1$ that `(unaryBinaryCount a n : ℤ)` equals the unshifted four-term generalized trinomial
    sum $\binom{n - 1;\, 1, a + 2, 1}{n} + \binom{n - 1;\, 1, a + 2, 1}{n - 1}
    - \binom{n - 1;\, 1, a + 2, 1}{n - 2} - \binom{n - 1;\, 1, a + 2, 1}{n - 3}$, corresponding to
    $[u^n](1 - u)(1 + u)^2(1 + (a + 2)u + u^2)^{n-1}$ via `genTrinomialInt (a + 2) (n - 1)`).

---

### 2. Normalization Sign and $\sqrt{A}$ Factor in the Oscillatory Register Term (Section 3, Theorem 1, `main.tex` lines 621–622, 628–629)

- **Source passage** (Section 3, lines 621–622 and Theorem 1, lines 627–629): With $A = a + 4$ and
  $\chi_k = \frac{2\pi i k}{\log 2}$ ($k \in \mathbb{Z} \setminus \{0\}$), the singular expansion on
  line 595 records the oscillatory Mellin sum
  $$\frac{2}{\log 2}\sum_{k \ne 0} \Gamma(\chi_k)\zeta(\chi_k) A^{\frac{1}{2} - \frac{1}{2}\chi_k}
    (1 - z A)^{\frac{1}{2} - \frac{1}{2}\chi_k}.$$
  Dividing the $[z^n]$ coefficient by the tree-count denominator $-\sqrt{A}[z^n]\sqrt{1 - z A}$,
  lines 621–622 and line 628 of Theorem 1 display
  $$-\frac{4\sqrt{\pi A}}{\log 2}\sum_{k \ne 0}
    \frac{\Gamma(\chi_k)\zeta(\chi_k)}{\Gamma(\frac{\chi_k - 1}{2})}\,
    A^{-\frac{1}{2}\chi_k} n^{\frac{1}{2}\chi_k},$$
  and line 629 summarizes this oscillatory contribution as a periodic function $\psi(\log_4 n)$.
- **Observation**: Since $[z^n]\sqrt{1 - z A} = \frac{A^n}{\Gamma(-1/2)}\, n^{-3/2}(1 + O(n^{-1}))$
  with $\Gamma(-1/2) = -2\sqrt{\pi} < 0$, the denominator $-\sqrt{A}[z^n]\sqrt{1 - z A}$ is
  asymptotic to $+\frac{\sqrt{A}\, A^n}{2\sqrt{\pi}\, n^{3/2}}$ (positive), while
  $[z^n](1 - z A)^{(1 - \chi_k)/2} \sim \frac{A^n}{\Gamma((\chi_k - 1)/2)}\, n^{(\chi_k - 3)/2}$.
  Dividing the numerator by $+\frac{\sqrt{A}\, A^n}{2\sqrt{\pi}\, n^{3/2}}$ cancels $A^{1/2}$
  ($A^{(1 - \chi_k)/2} / \sqrt{A} = A^{-\chi_k / 2}$) and yields $+\frac{4\sqrt{\pi}}{\log 2}$
  rather than $-\frac{4\sqrt{\pi A}}{\log 2}$. Moreover, the factor
  $(n / A)^{\chi_k / 2} = e^{2\pi i k \log_4(n / A)}$ evaluates the $1$-periodic Flajolet–Prodinger
  function $\psi$ at the phase-shifted argument $\log_4(n / A) = \log_4 n - \log_4 A$ (for binary
  trees $a = 0$, $A = 4$ gives $\log_4 A = 1$, so $\psi(\log_4 n - 1) = \psi(\log_4 n)$ by unit
  periodicity, whereas for $a = 1$ Hex-trees $A = 5$ gives a genuine phase shift $-\log_4 5$).
- **Lean 4 declarations** (`RegisterAsymptotics.lean`):
  - Identification and disproof of literal line 628 display:
    `Papers.arxiv_2106_14782.prodingerLine628OscSum_eq` and
    `Papers.arxiv_2106_14782.not_tendsto_sub_prodingerLine628_zero` (using non-constancy and
    continuity of $\psi$ from `Combinatorics.Analytic.registerPeriodicPsi_nonconstant` together with
    $1 + \sqrt{a + 4} > 0$).
  - Repaired asymptotic theorem and specializations:
    `Papers.arxiv_2106_14782.ubAverageRegister_asymptotic`,
    `Papers.arxiv_2106_14782.binaryAverageRegister_asymptotic` ($a = 0$), and
    `Papers.arxiv_2106_14782.hexAverageRegister_asymptotic` ($a = 1$).

---

### 3. Symbolic Equation Typo and Leaf-Ratio Constant for Marked Ordered Trees (Section 1, `main.tex` line 95; Section 5, `main.tex` lines 845, 849, 861–862)

- **Source passage** (Section 5, lines 845, 849, and 860–863; announced in Section 1, line 95): Line
  845 prints the bivariate leaf generating function equation as
  $$F = zu + \frac{z}{1 - F}\bigl(zu\, 2(F - zu)\bigr)$$
  (literally `zu2(F-zu)`, omitting the $+$ sign between $zu$ and $2(F - zu)$), before solving the
  quadratic on line 849 as
  $$F(z, u) = \frac{1 - 2z + zu - \sqrt{1 - 4z - 2zu + 4z^2 + z^2 u^2}}{2}.$$
  Differentiating at $u = 1$ gives $L(z) = \frac{z}{1 - v} \sim \frac{1}{5\sqrt{5}}(1 - 5z)^{-1/2}$
  on lines 857–860, from which lines 861–862 divide $[z^n] L(z) \sim \frac{5^{n - 3/2}}{\sqrt{\pi n}}$
  by $[z^n] A(z) = [z^{n-1}](1 + v) \sim \frac{5^{n - 1/2}}{2\sqrt{\pi}\, n^{3/2}}$ and state
  average leaf count $\sim \frac{n}{10}$ (also quoted in line 95).
- **Observation**:
  1. On line 845, the parenthesized factor `zu2(F-zu)` omits the $+$ sign between $zu$ and
     $2(F - zu)$. Restoring the missing $+$ sign gives the corrected functional equation
     $$F = zu + \frac{z\bigl(zu + 2(F - zu)\bigr)}{1 - F},$$
     which simplifies to the quadratic $F^2 - (1 - 2z + zu)F + zu(1 - z) = 0$ and yields the exact
     square-root solution displayed on line 849.
  2. On lines 861–862, dividing $\frac{5^{n - 3/2}}{\sqrt{\pi n}}$ by
     $\frac{5^{n - 1/2}}{2\sqrt{\pi}\, n^{3/2}}$ multiplies by $2$ rather than dividing by $2$:
     $\frac{5^{-3/2}}{5^{-1/2} / 2}\, n = \frac{2}{5} n$ (not $\frac{n}{10}$). For instance, on the
     $10$ trees of size $n = 4$ in Figure 1 ($4u + 5u^2 + u^3$), the exact average leaf count is
     $17 / 10 = 1.7$, close to $\frac{2}{5} \cdot 4 = 1.6$.
- **Lean 4 declarations** (`MarkedTreeLeaves.lean`):
  - Disproof of literal line 845 display and repaired equation:
    `Papers.arxiv_2106_14782.markedLeafSeries_ne_typo_rhs`,
    `Papers.arxiv_2106_14782.markedLeafSeries_eq`, and
    `Papers.arxiv_2106_14782.two_mul_markedLeafSeries_eq_sub_posSqrt`.
  - Disproof of $n / 10$ and repaired $\frac{2}{5} n$ asymptotic:
    `Papers.arxiv_2106_14782.not_markedAverageLeaves_isEquivalent_div_ten` and
    `Papers.arxiv_2106_14782.markedAverageLeaves_isEquivalent`.

---

### 4. Recurrence Print Slip and $\lambda'(1) = 2 / 3$ Factor in Average Height of Marked Ordered Trees (Section 1, `main.tex` line 96; Section 5, `main.tex` lines 872, 892–893, 908, 916)

- **Source passage** (Section 5, lines 872 and 888–919; announced in Section 1, line 96):
  1. Line 872 writes
     $$p_{h+1} = z + \frac{z^2}{1 - p_h} + \frac{2z^2(p_h - z)}{1 - p_h}
       = -z + \frac{2z - z^2}{1 - p_h}.$$
  2. For the height-tail generating series
     $q_h(z) = z(1 - v^2)\frac{(v + 2)^{h - 1} v^h}{(1 + 2v)^{h - 1} - v^{h + 1}(v + 2)^{h - 1}}$,
     lines 892–893 replace $(v + 2)^{h - 1}$ and $(1 + 2v)^{h - 1}$ individually by $3^{h - 1}$ as
     $v \to 1$, approximating $\sum_{h \ge 1} q_h(z)$ by $2z(1 - v)\sum_{h \ge 1}\frac{v^h}{1 - v^h}
     \sim -2z\log(1 - v) \sim -z\log(1 - 5z)$ (line 908) and concluding average height
     $\sim \frac{2}{\sqrt{5}}\sqrt{\pi n}$ (lines 96 and 916).
- **Observation**:
  1. In the middle expression on line 872, the third term has $2z^2(p_h - z)$ in place of
     $2z(p_h - z)$; the right-hand expression $-z + \frac{2z - z^2}{1 - p_h}$ on the same line uses
     $2z(p_h - z)$ and matches the closed form on line 876.
  2. Writing $q_h(z) = z(1 - v^2)\frac{v\,\lambda(v)^{h - 1}}{1 - v^2 \lambda(v)^{h - 1}}$ with
     $\lambda(v) = \frac{v(v + 2)}{1 + 2v}$, one has $\lambda(1) = 1$ and
     $$1 - \lambda(v) = \frac{1 - v^2}{1 + 2v} \sim \frac{2}{3}(1 - v) \qquad (v \to 1),$$
     so $\lambda'(1) = \frac{2}{3} \ne 1$ (replacing $(v + 2)^{h - 1}$ and $(1 + 2v)^{h - 1}$ by
     $3^{h - 1}$ drops the factor $((v + 2) / (1 + 2v))^{h - 1} \approx e^{+(h - 1)(1 - v)/3}$ over
     the dominant range $h \asymp (1 - v)^{-1}$, since $(v + 2) / (1 + 2v) = 1 + (1 - v) / 3 +
     O((1 - v)^2) > 1$ for $v < 1$). Consequently,
     $$\sum_{h \ge 1} q_h(z) \sim 2z(1 - v)\frac{-\log(1 - \lambda(v))}{1 - \lambda(v)}
       \sim -3z\log(1 - v) \sim -\frac{3}{2} z\log(1 - 5z),$$
     giving $[z^{n+1}]\sum_{h \ge 1} q_h(z) \sim \frac{3}{2}\frac{5^n}{n}$ and average height
     $$\mathrm{markedAverageHeight}(n) \sim \frac{3}{\sqrt{5}}\sqrt{\pi n} \approx 1.3416\sqrt{\pi n}$$
     rather than $\frac{2}{\sqrt{5}}\sqrt{\pi n}$. Combinatorially, forbidding marks on edges to
     leaves rewards internal non-leaf rightmost edges, reducing the average leaf count to
     $\frac{2}{5} n < \frac{1}{2} n$ and correspondingly increasing the average height above the
     unmarked ordered-tree value $\sqrt{\pi n}$.
- **Lean 4 declarations** (`MarkedTreeHeightSeries.lean`, `MarkedTreeHeight.lean`):
  - Line 872 middle-expression refutation and repaired symbolic recurrence:
    `Papers.arxiv_2106_14782.markedHeightBoundSeries_three_ne_typo_rhs`,
    `Papers.arxiv_2106_14782.markedHeightBoundSeries_succ_eq_symbolic`, and
    `Papers.arxiv_2106_14782.markedHeightBoundSeries_succ_eq_inv`.
  - Repaired logarithmic singular expansion, total-height asymptotic, average-height asymptotic, and
    disproof of $\frac{2}{\sqrt{5}}\sqrt{\pi n}$:
    `Papers.arxiv_2106_14782.analyticHeightTailSum_local_expansion`,
    `Papers.arxiv_2106_14782.markedTotalHeight_succ_isEquivalent`,
    `Papers.arxiv_2106_14782.markedAverageHeight_isEquivalent`, and
    `Papers.arxiv_2106_14782.not_markedAverageHeight_isEquivalent_two_div_sqrt_five`.
