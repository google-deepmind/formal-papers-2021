# Formalization of `arXiv:2108.04275v1` — *The covering radius of permutation designs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *The covering radius of permutation designs*
- **Author**: Patrick Solé
- **Publication**: *Journal of Algebraic Combinatorics* (2022), `arXiv:2108.04275v1`
- **Source**: `main.tex`
- **Lean modules**: `Papers.arxiv_2108_04275.Defs`, `Papers.arxiv_2108_04275.Structure`, `Papers.arxiv_2108_04275.CoveringRadius`, `Papers.arxiv_2108_04275.ExamplesAndErrata`

## Formalization Notes

Source file: `main.tex` (Patrick Solé, *The covering radius of permutation designs*, *Journal of Algebraic Combinatorics* (2022), `arXiv:2108.04275v1`).

---

### 1. Relation Cardinality $|E_i|$ versus Sphere Valency $v_i$

1. **Source location (`main.tex`, Section 2.2, lines 186–187)**:
   > define $E_i = \{(x, y) \in S_n^2 \mid d_S(x, y) = i\}$ for all $i \in \{0, 1, \dots, n\}$. In that range of $i$, write $v_i = |E_i|$. Note that $v_i = w_{n-i}$.

2. **Explanation**:
   - Each permutation $x \in S_n$ has $w_{n-i}$ permutations $y \in S_n$ at distance $i$ (corresponding to $x y^{-1}$ having $n - i$ fixed points), so $|E_i| = n!\, w_{n-i}$ rather than $w_{n-i}$.
   - In the rest of the paper (lines 194, 200, 217, and 232), the symbol $v_i$ denotes the normalized sphere valency $w_{n-i} = |E_i| / n!$ (for instance, line 194 writes $f_i = v_i / n!$ for $D = S_n$, which sums to $1$ precisely when $v_i = w_{n-i}$). At $n = 2$ and $i = 0$, $E_0 = \{(1, 1), ((0\,1), (0\,1))\}$ has cardinality $2 \ne 1 = w_2$.

3. **Compiling Lean counterexample (`Papers/arxiv_2108_04275/ExamplesAndErrata.lean`)**:
   - `Papers.arxiv_2108_04275.erratum_permRel_ncard_ne_valency`: proves `(permRel (Fin 2) 0).ncard = 2`, `permSphereValency 2 0 = 1`, and `(permRel (Fin 2) 0).ncard ≠ permSphereValency 2 0`.

4. **Amended statement (`Papers/arxiv_2108_04275/Defs.lean`)**:
   - `Papers.arxiv_2108_04275.ncard_permRel_eq_factorial_mul_permSphereValency`: for all $i \le |\alpha|$, `|(permRel α i)| = |α|! * permSphereValency |α| i`.

---

### 2. Sign in the Monic Charlier Exponential Generating Function

1. **Source location (`main.tex`, Section 2.4, lines 224–228)**:
   > Let $C_k(x) = (-1)^k + \sum_{i=1}^k (-1)^{k-i} \binom{k}{i} x(x-1)\cdots(x-i+1)$. An exponential generating function is given in [(1.12.11)] as:
   > $e^t (1 - t)^x = \sum_{n=0}^\infty C_n(x) \frac{t^n}{n!}$.
   > Thus, for concreteness, $C_0(x) = 1$, $C_1(x) = x - 1$, $C_2(x) = x^2 - 3x + 1$.

2. **Explanation**:
   - The generating function $e^t (1 - t)^x$ produces the Koekoek–Swarttouw normalization $C_n^{\mathrm{KLS}}(x; 1) = (-1)^n C_n(x)$, whose degree-$1$ polynomial is $1 - x$ rather than $x - 1$.
   - For the monic polynomials $C_n(x)$ of line 224 (`Polynomial.soleCharlierPoly`), the exponential generating function is $e^{-t}(1 + t)^x$ (for $|t| < 1$). Evaluating at $x = 0$ and $t = 1/2$ yields $e^{1/2}(1 - 1/2)^0 = e^{1/2} \ne e^{-1/2} = \sum_{n=0}^\infty C_n(0) (1/2)^n / n!$, and differentiating at $t = 0$ gives $\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0} e^t (1 - t)^0 = 1 \ne -1 = C_1(0)$.

3. **Compiling Lean counterexample (`Papers/arxiv_2108_04275/ExamplesAndErrata.lean`)**:
   - `Papers.arxiv_2108_04275.erratum_soleCharlier_egf_sign`: disproves both the $t = 1/2, x = 0$ series identity and the $t = 0$ derivative equality for $e^t(1 - t)^x$ against `soleCharlierPoly ℝ`.

4. **Amended statements (`Papers/arxiv_2108_04275/Defs.lean`)**:
   - `Papers.arxiv_2108_04275.hasSum_eval_charlierPoly_mul_pow_div_factorial`: proves $e^t(1 - a^{-1} t)^x = \sum_{n=0}^\infty C_n^{\mathrm{KLS}}(x; a) t^n / n!$ for $|t| < |a|$.
   - `Papers.arxiv_2108_04275.hasSum_eval_soleCharlierPoly_mul_pow_div_factorial`: proves $e^{-t}(1 + t)^x = \sum_{n=0}^\infty C_n(x) t^n / n!$ for $|t| < 1$.

---

### 3. Omitted $x(s) < n$ Condition and Proof Discrepancies in Theorems 2 and 3

1. **Source locations (`main.tex`, Section 4, lines 271, 274, 278–283, 305)**:
   - Line 271 (Theorem 2):
     > If $D$ is a design of $S_n$ of half-strength $s > 1$, then $\rho(D) < n - x(s)$.
   - Line 274:
     > Define $P_s(x) = \widehat{C_s}(x) / (n - x + x(s))$.
   - Lines 278–283 (and analogously line 305 in Theorem 3):
     > Since, for a given $\sigma \in S_n$, the translate $\sigma D$ is also a $t$-design, we can write $\langle 1, \widehat{C_s} P_s \rangle_{\sigma D} = 0$. If we assume, looking for a contradiction, that $\rho(D) \ge n - x(s)$ we see that all terms in the above sum being nonnegative, must be zero. Hence all distances of $\sigma$ to $D$ must be roots of $\widehat{C_s}$...

2. **Explanation**:
   - **Missing bound $x(s) < n$ in Theorem 2**: Without an upper bound on $s$ (or $x(s)$) in terms of $n$, Lemma 1 ($\langle \widehat{C_s}, P_s \rangle_{S_n} = 0$) does not apply when $\deg(\widehat{C_s} P_s) = 2s - 1 > n$, and the conclusion itself fails whenever $x(s) \ge n$. For instance, $D = S_2$ is a $3$-design with $s = 2 > 1$ and $\rho(S_2) = 0$, whereas $2 - x(2) = (1 - \sqrt{5})/2 < 0$; similarly, $D = S_4$ is a $5$-design with $s = 3 > 1$ and $\rho(S_4) = 0$, whereas $x(3) > 4$ gives $4 - x(3) < 0$. The sharp hypothesis making $\rho(D) < n - x(s)$ true for all $t$-designs with $s > 1$ is $x(s) < n$ (implied in particular by $2s - 1 \le n$, hence also by $t \le n$).
   - **Sign in the denominator of $P_s$ (line 274)**: Since $\widehat{C_s}(x) = C_s(n - x)$ vanishes when $n - x = x(s)$, the root factor is $n - x - x(s)$ (or $x(s) - (n - x)$ for nonnegativity), not $n - x + x(s)$. For $n = 3, s = 2$, $3 - X + x(2)$ does not divide $\widehat{C_2}(X)$.
   - **Pairwise inner product $\langle \cdot, \cdot \rangle_{\sigma D}$ versus point-to-design distance sum (lines 278–283, 305)**: Left translation preserves pairwise distances, so $\langle 1, Q \rangle_{\sigma D} = \langle 1, Q \rangle_D$ averages $Q(d_S(\sigma x, \sigma y)) = Q(d_S(x, y))$ over $(x, y) \in D^2$ rather than $Q(d_S(\sigma, y))$ over $y \in D$. For $D = \langle (0\,1\,2) \rangle \le S_3$ and $\sigma = (0\,1)$, $\langle X^2, 1 \rangle_{\sigma D} = 6 \ne 4 = |D|^{-1}\sum_{y \in D} d_S(\sigma, y)^2$; moreover, in $\langle 1, \widehat{C_2} P_2 \rangle_{\sigma D}$ for $D = S_3$, the $i = 0$ term ($x = y \in \sigma D$, distance $0$) is strictly negative. The required point-to-design moment transfer holds instead via the matrix projection identity $T = P$ on $(\mathbb{R}^n)^t$ (`Papers.arxiv_2108_04275.sum_eval_permDist_eq_permSpaceInner`), proving $|D|^{-1}\sum_{y \in D} Q(d_S(\sigma, y)) = \langle 1, Q \rangle_n$ for every $\sigma \in S_n$ and every polynomial $Q$ of degree at most $t$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2108_04275/CoveringRadius.lean` and `ExamplesAndErrata.lean`)**:
   - `Papers.arxiv_2108_04275.permCoveringRadius_not_lt_of_card_le_charlierLargestZero` / `Papers.arxiv_2108_04275.erratum_thm2_unguarded_fin_two`: disproves unguarded Theorem 2 at $n = 2, t = 3$ ($s = 2$).
   - `Papers.arxiv_2108_04275.erratum_thm2_unguarded_fin_four`: disproves unguarded Theorem 2 at $n = 4, t = 5$ ($s = 3$).
   - `Papers.arxiv_2108_04275.erratum_proof_plus_sign_not_dvd`: proves $(3 - X + x(2)) \nmid \widehat{C_2}(X)$.
   - `Papers.arxiv_2108_04275.erratum_proof_translate_inner_ne_point_avg`: proves $\langle X^2, 1 \rangle_{\sigma D} = 6 \ne 4 = |D|^{-1}\sum_{y \in D} d_S(\sigma, y)^2$.
   - `Papers.arxiv_2108_04275.erratum_proof_translate_inner_term_neg`: proves the $i = 0$ summand of $\langle 1, \widehat{C_2} P_2 \rangle_{S_3}$ is strictly negative.

4. **Amended theorems (`Papers/arxiv_2108_04275/CoveringRadius.lean` and `Structure.lean`)**:
   - `Papers.arxiv_2108_04275.sum_eval_permDist_eq_permSpaceInner` (`Structure.lean`): Frobenius-trace proof of the point-to-design moment transfer for all polynomials of degree $\le t$.
   - `Papers.arxiv_2108_04275.permCoveringRadius_lt_of_isPermDesign`, `permCoveringRadius_lt_of_isPermDesign_of_two_mul_sub_le`, and `permCoveringRadius_lt_of_isPermDesign_of_le_card` (`CoveringRadius.lean`): sharp amended Theorem 2 under $x(s) < n$, $2s - 1 \le n$, and $t \le n$, plus `permCoveringRadius_le_card_sub_two_of_isPermDesign_two` ($t = 2$, $2 \le n$) and `permCoveringRadius_le_card_sub_one_of_isPermDesign_one` (Theorem 3, $1 \le n$).

---

### Formalization Notes on Standing Assumptions and Example 1

- **Routine non-degeneracy hypotheses**: In the formalization, $1 \le n$ is made explicit in Lemma 2 and Theorem 3, $2 \le n$ is made explicit for the $t = 2$ bound in Example 1, and $t \le n$ is made explicit in the forward implication of Theorem 1 ($t$-transitive subgroup $\implies$ $t$-design).
- **Example 1 numerical remarks (`main.tex:290, 295`)**: At line 290, $x(2) = (3 + \sqrt{5}) / 2 \approx 2.618034$ is printed as $x(2) \approx 2.616$; both lie in $(2, 3)$, so the integer bound $\rho(D) \le n - 3$ holds for $n \ge 3$. At line 295, the $t = 2$ bound $\rho(D) \le n - 2$ equals the Cameron–Wanless bound $n - t$ rather than exceeding it by $1$.

## Source & Attribution

- **Title**: *The covering radius of permutation designs*
- **Author(s)**: Patrick Solé
- **Copyright**: Copyright © 2021 Patrick Solé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04275 (`arXiv:2108.04275v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, example, and theorem in Sections 2–4 of the paper is formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `sorry` or additional
axioms. The general Charlier orthogonality, simple positive real roots, ordered zero API,
three-term recurrence, and Krasikov largest-zero bound reside in the reusable Charlier modules
`PaperLib.Analysis.OrthogonalPolynomials.Charlier` and
`PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros`.

Explicit domain conditions recorded in the formalized statements:
- The covering radius bound of Theorem 2 ($\rho(D) < n - x(s)$ for $s > 1$) requires
  $x(s) < n$ (equivalently $n$ strictly above the largest root of $C_s$), which follows whenever
  $2s - 1 \le n$ or $t \le n$; counterexamples without this bound appear in `## Formalization Notes`.
- The forward implication of Theorem 1 ($t$-transitive subgroup $\implies$ $t$-design) requires
  $t \le n$ (standing non-degeneracy for action on distinct $t$-tuples), whereas the converse
  holds for all $t \in \mathbb{N}$.
- Lemma 2 and Theorem 3 ($1$-designs) require $1 \le n$; the $t = 2$ bound in Example 1 requires
  $2 \le n$.

## Module Structure and Source Correspondence

| Source item (`main.tex`) | Lean module | Main Lean declarations |
|:--- |:--- |:--- |
| §2.2 Permutation metric $d_S$, metric axioms, $d_S \ne 1$ (L178–184) | `Papers/arxiv_2108_04275/Defs.lean` | `Papers.arxiv_2108_04275.permDist`, `permDist_self`, `permDist_comm`, `permDist_triangle`, `permDist_eq_zero_iff`, `permDist_ne_one`, `permDist_eq_hammingDist`, `permDist_eq_movedNorm` |
| §2.2 Rencontre generating polynomial & relations $E_i$ (L182–187) | `Papers/arxiv_2108_04275/Defs.lean` | `Papers.arxiv_2108_04275.sum_rencontreNumber_mul_pow`, `Papers.arxiv_2108_04275.permRel`, `Papers.arxiv_2108_04275.permSphereValency`, `ncard_permRel_eq_factorial_mul_permSphereValency` |
| §2.2 Covering radius $\rho(Y)$ (L188–189) | `Papers/arxiv_2108_04275/Defs.lean` | `Papers.arxiv_2108_04275.permSetDist`, `Papers.arxiv_2108_04275.permCoveringRadius`, `permCoveringRadius_le_iff`, `le_permCoveringRadius_iff` |
| §2.3 Frequencies $f_i$ & permutation $t$-designs (L193–207) | `Papers/arxiv_2108_04275/Defs.lean` | `Papers.arxiv_2108_04275.permFreq`, `permFreq_zero`, `sum_permFreq`, `permFreq_univ`, `Papers.arxiv_2108_04275.IsPermDesign`, `IsPermDesign.moment_eq`, `IsPermDesign.leftTranslate` |
| §2.4 Scalar products, Charlier polynomials $C_k$, $\widehat{C_k}$, EGF (L214–237) | `Papers/arxiv_2108_04275/Defs.lean` | `Papers.arxiv_2108_04275.permInner`, `Papers.arxiv_2108_04275.permSpaceInner`, `Papers.arxiv_2108_04275.soleCharlierPoly`, `Papers.arxiv_2108_04275.revSoleCharlierPoly`, `Papers.arxiv_2108_04275.hasSum_eval_soleCharlierPoly_mul_pow_div_factorial` |
| §2.4 Lemma 1: $\langle \widehat{C_r}, \widehat{C_s} \rangle_n = r!\delta_{rs}$ (L236–237) | `Papers/arxiv_2108_04275/CoveringRadius.lean` | `Papers.arxiv_2108_04275.permSpaceInner_revSoleCharlierPoly`, `permSpaceInner_revSoleCharlierPoly_of_add_le` |
| §3 Theorem 1: $t$-transitive subgroup $\iff$ $t$-design (L243–245) | `Papers/arxiv_2108_04275/Structure.lean` | `Papers.arxiv_2108_04275.isPermDesign_of_isMultiplyPretransitive`, `Papers.arxiv_2108_04275.isMultiplyPretransitive_of_isPermDesign`, `Papers.arxiv_2108_04275.isPermDesign_subgroup_iff_isMultiplyPretransitive` |
| §3 Point-to-design moment transfer ($T = P$) | `Papers/arxiv_2108_04275/Structure.lean` | `Papers.arxiv_2108_04275.sum_fixedPointCount_pow_eq_of_isPermDesign`, `Papers.arxiv_2108_04275.sum_eval_permDist_eq_permSpaceInner` |
| §3 Lemma 2: $1$-designs & equidistant $n$-sets (L248–249) | `Papers/arxiv_2108_04275/Structure.lean` | `Papers.arxiv_2108_04275.isPermDesign_one_iff`, `Papers.arxiv_2108_04275.permFreq_of_card_eq_of_pairwise_permDist_eq`, `Papers.arxiv_2108_04275.isPermDesign_one_of_card_eq_of_pairwise_permDist_eq` |
| §4 Lemma 3 & largest zero $x(k)$ (L255–261) | `PaperLib/.../CharlierZeros.lean` & `CoveringRadius.lean` | `Polynomial.splits_charlierPoly`, `Polynomial.nodup_roots_charlierPoly`, `Polynomial.charlierLargestZero`, `Papers.arxiv_2108_04275.splits_soleCharlierPoly`, `Papers.arxiv_2108_04275.card_roots_soleCharlierPoly` |
| §4 Lemma 4: non-integrality of roots for $k > 1$ (L263–267) | `PaperLib/.../CharlierZeros.lean` & `CoveringRadius.lean` | `Polynomial.not_isRoot_intCast_charlierPoly_one`, `Papers.arxiv_2108_04275.not_isRoot_intCast_soleCharlierPoly`, `Papers.arxiv_2108_04275.not_isRoot_intCast_revSoleCharlierPoly` |
| §4 Theorem 2: $\rho(D) < n - x(s)$ for $s > 1$ (L269–284) | `Papers/arxiv_2108_04275/CoveringRadius.lean` | `Papers.arxiv_2108_04275.permCoveringRadius_lt_of_isPermDesign`, `permCoveringRadius_lt_of_isPermDesign_of_two_mul_sub_le`, `permCoveringRadius_lt_of_isPermDesign_of_le_card` |
| §4 Example 1: explicit bounds for $t = 2, \dots, 8$ (L286–296) | `Papers/arxiv_2108_04275/CoveringRadius.lean` | `Papers.arxiv_2108_04275.permCoveringRadius_le_card_sub_two_of_isPermDesign_two`, `permCoveringRadius_le_card_sub_three_of_three_or_four`, `permCoveringRadius_le_card_sub_five_of_five_or_six`, `permCoveringRadius_le_card_sub_six_of_seven_or_eight` |
| §4 Krasikov bound: $x(k) \le k + 2\sqrt{k} + 1$ (L298) | `PaperLib/.../CharlierZeros.lean` & `CoveringRadius.lean` | `Polynomial.charlierLargestZero_le_krasikov_sharp`, `Papers.arxiv_2108_04275.charlierLargestZero_one_le_krasikov` |
| §4 Theorem 3: $\rho(D) \le n - 1$ for $1$-designs (L302–306) | `Papers/arxiv_2108_04275/CoveringRadius.lean` | `Papers.arxiv_2108_04275.permCoveringRadius_le_card_sub_one_of_isPermDesign_one` |
| Sharpness witnesses & formalization notes counterexamples | `Papers/arxiv_2108_04275/ExamplesAndErrata.lean` | `Papers.arxiv_2108_04275.witness_alternatingGroup_fin_five`, `witness_alternatingGroup_fin_four`, `witness_zpowers_finRotate_three`, `erratum_*` |

## Concrete Witnesses

- Intended-domain sharpness witnesses verify that the formalized bounds are tight:
  - `Papers.arxiv_2108_04275.witness_alternatingGroup_fin_five`: `alternatingGroup (Fin 5)` is a $3$-design with
    $\rho = 2 = 5 - 3$.
  - `Papers.arxiv_2108_04275.witness_alternatingGroup_fin_four`: `alternatingGroup (Fin 4)` is a $2$-design with
    $\rho = 2 = 4 - 2$.
  - `Papers.arxiv_2108_04275.witness_zpowers_finRotate_three`: $\langle (0\,1\,2) \rangle \le S_3$ has size $3$,
    pairwise distance $3$, distance frequencies $(1/3, 0, 0, 2/3)$, is a $1$-design, and attains
    $\rho = 2 = 3 - 1$.
- Documented statement and proof discrepancies (with compiling Lean counterexamples and repaired
  statements) are collected in `## Formalization Notes`.
