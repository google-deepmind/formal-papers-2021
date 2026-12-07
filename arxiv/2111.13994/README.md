# Formalization of `arXiv:2111.13994`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Alexander Berkovich, *"Bressoud's
identities for even moduli. New companions and related positivity results"*, `arXiv:2111.13994`
(`Discrete Mathematics`, 2022).

## Formalization Notes

The notes below record mathematical statement discrepancies and boundary omissions observed when
formalizing Alexander Berkovich, *"Bressoud's identities for even moduli. New companions and
related positivity results"*, `arXiv:2111.13994` (`main.tex`), in
Lean 4.

### 1. Statement Discrepancies (with Compiling Counterexamples and Adjusted Formulations)

1. **`Eq. (1.17)` (`main.tex`, lines 263 and 274) — $q$-Pascal recurrence at $(n, m) = (0, 0)$**:
   - **Printed statement**: Under $L, M, m, n \in \mathbb{N}$, `Eq. (1.17)` states
     $\binom{n}{m}_q = \binom{n - 1}{m - 1}_q + q^m \binom{n - 1}{m}_q = \binom{n - 1}{m}_q +
     q^{n - m} \binom{n - 1}{m - 1}_q$.
   - **Note**: At $(n, m) = (0, 0)$, the zero-padded $q$-binomial definition gives
     $\binom{0}{0}_q = 1$, whereas $\binom{-1}{-1}_q + q^0 \binom{-1}{0}_q = 0 + q^0 \cdot 0 = 0$.
   - **Lean disproof and repair (`Papers.arxiv_2111_13994.Transformations`)**:
     `not_qBinomZ_pascal_zero_zero` proves the inequality at $(0, 0)$ in $\mathbb{Z}[X]$;
     `qBinomZ_pascal_both_of_ne_zero` proves both recurrences for all $n, m \in \mathbb{N}$ under
     the sharp condition $n \ne 0 \lor m \ne 0$.

2. **`Eq. (1.4)` (`main.tex`, lines 150–154) — Missing $v \ge 2$ hypothesis**:
   - **Printed statement**: States that `Eq. (1.2)` and `Eq. (1.3)` imply
     $G(L, L + v - i, 2 - i/v, i/v, v, q) \ge 0$ for all $v \ge 1$ and $i = 1, \dots, v$.
   - **Note**: Both `Eq. (1.1)` and `Eq. (1.2)` assume $v \ge 2$. At $(v, i, L) =
     (1, 1, 1)$, the polynomial $G(1, 1, 1, 1, 1, X)$ in $\mathbb{Z}[X]$ evaluates to $1 - X$,
     whose $X$-coefficient is $-1$.
   - **Lean disproof and repair (`Papers.arxiv_2111_13994.FodaQuanoBressoud`)**:
     `polyBressoudG_one_one_one_one_one_eq` and `not_hasNonnegCoeffs_fodaQuano_v_eq_one` establish
     $G(1, 1, 1, 1, 1, X) = 1 - X$ and its lack of nonnegative coefficients;
     `hasNonnegCoeffs_fodaQuano_bressoudG` proves the inequality for all $v \ge 2$ and $1 \le i \le v$.

3. **`Eq. (1.11)` (`main.tex`, lines 215–222) — Omitted $v \ge 2$ hypothesis**:
   - **Printed statement**: States `Eq. (1.11)` for $1 \le i \le v$ without repeating $v \ge 2$
     from `Eq. (1.1)` and `Theorem 5.6` (line 701).
   - **Note**: At $(v, i, L) = (1, 1, 1)$, the empty product ($v - 1 = 0$ summation
     variables) on the left-hand side equals $1$, whereas the bilateral right-hand side equals
     $\sum_{j \in \mathbb{Z}} (-1)^j X^{j^2} \binom{2}{1 - j}_X = 1 - X$, which neither equals $1$
     nor has nonnegative coefficients.
   - **Lean disproof and repair (`Papers.arxiv_2111_13994.DoublyBounded`)**:
     `rhs_refinement_1_6_v_one_eq` and `not_refinement_1_6_v_eq_one` prove the counterexample at
     $(1, 1, 1)$ in $\mathbb{Z}[X]$; `refinement_1_6` and `hasNonnegCoeffs_refinement_1_6` prove
     `Eq. (1.11)` and its coefficient nonnegativity for all $v \ge 2$ and $1 \le i \le v$.

4. **`Eqs. (1.12)–(1.14)` (`main.tex`, lines 224–249) — Omitted $v \ge 2$ hypothesis**:
   - **Printed statement**: States `Eqs. (1.12)`, `(1.13)`, and `(1.14)` for
     $0 \le \Delta < v$ without repeating $v \ge 2$ inherited from `Eq. (1.11)`.
   - **Note**: At $(v, \Delta, L) = (1, 0, 2)$ in `Eq. (1.13)`, the polynomial equals
     $G(2, 2, 3/2, 3/2, 2, X) = 1 + X + 2 X^2 - X^3 + X^4$ in $\mathbb{Z}[X]$, which has
     $X^3$-coefficient $-1$.
   - **Lean disproof and repair (`Papers.arxiv_2111_13994.EvenModuliCompanions`)**:
     `not_hasNonnegCoeffs_1_8_v_eq_one` disproves the $v = 1$ case; `companion_1_7_identity`,
     `hasNonnegCoeffs_companion_1_8_bressoudG`, and `companion_1_9` establish the sharp $v \ge 2$
     results.

5. **`Eq. (3.15)` (`main.tex`, line 478) — Middle expression $X(L) - q^2 Y(L)$ vs. $X(L) - q^L Y(L)$**:
   - **Printed statement**: Line 478 writes $q^L X(L) + Y(L) = X(L) - q^2 Y(L) = (-q^2; q^2)_L$.
   - **Note**: Applying `Eq. (1.17)` after $j \mapsto -j$ gives the factor $q^L$ rather than
     $q^2$. At $L = 1$ in $\mathbb{Z}[X]$, $X(1) = 1 + X$ and $Y(1) = 1 - X$, so
     $X(1) - X^2 Y(1) = 1 + X - X^2 + X^3 \ne 1 + X^2 = (-X^2; X^2)_1$, whereas
     $X(L) - q^L Y(L) = (-q^2; q^2)_L$ holds for all $L \in \mathbb{N}$ (and yields `Eqs. (3.18)`
     and `(3.19)`).
   - **Lean disproof and repair (`Papers.arxiv_2111_13994.VariantPolynomials`)**:
     `not_variantXY_printed_2_15` proves the $L = 1$ inequality in $\mathbb{Z}[X]$, and
     `variantXY_rel_left` / `variantXY_rel_right` establish $q^L X(L) + Y(L) = X(L) - q^L Y(L) =
     (-q^2; q^2)_L$.

6. **`Lemma 5.1` (`main.tex`, lines 608–615) — Right-hand exponent and lower summation bound**:
   - **Printed statement**: Writes $\sum_{i = 0}^M q^{i^2 + (\alpha + \beta) i}
     \binom{m_1 + m_2 + M - i}{M - i}_q \binom{m_1}{i + j + \alpha}_q \binom{m_2}{i - j + \beta}_q
     = q^{j^2 + (\alpha - \beta) j} \binom{m_1 + M - j + \beta}{M + j + \alpha}_q
     \binom{m_2 + M + j + \alpha}{M - j + \beta}_q$ for arbitrary $\alpha, \beta, j \in \mathbb{Z}$
     and $m_1, m_2, M \in \mathbb{N}$.
   - **Discrepancies**:
     (a) The right-hand exponent $j^2 + (\alpha - \beta) j$ omits $-\alpha \beta$; the exact
     quadratic exponent is $(j + \alpha)(j - \beta) = j^2 + (\alpha - \beta) j - \alpha \beta$. At
     $(m_1, m_2, M, \alpha, \beta, j) = (2, 0, 0, 1, 1, 1)$ in $\mathbb{Z}[X]$, the left-hand side
     is $1$ whereas $X^{j^2 + (\alpha - \beta) j} \binom{2}{2}_X \binom{0}{0}_X = X$.
     (b) Truncating the sum to $i \ge 0$ omits nonzero negative-$i$ terms unless
     $j + \alpha \le 0 \lor \beta \le j$: at $(m_1, m_2, M, \alpha, \beta, j) = (0, 0, 1, 1, 1, 0)$
     over $\mathbb{Q}$ with $q = 2$, the one-sided sum over $0 \le i \le 1$ is $0$ whereas the
     right-hand side (which equals the bilateral $i = -1$ term) is $2^{-1} = 1/2$.
     (At $\alpha = \beta = 0$ in `Theorem 5.2`, both issues disappear.)
   - **Lean disproofs and repairs (`Papers.arxiv_2111_13994.DoublyBounded` &
     `QAnalogue.burge_*`)**: `not_burge_lemma_printed_exponent` and
     `not_burge_lemma_onesided_unguarded` witness both failures; `burge_polynomial_lemma_range`
     proves the sharp one-sided commutative-semiring form under $0 \le \alpha$, $0 \le \beta$, and
     $j + \alpha \le 0 \lor \beta \le j$, while `burge_polynomial_lemma_bilateral` proves the
     unrestricted bilateral Laurent form over any field for $q \ne 0$.

7. **`Eq. (5.24)` (`main.tex`, lines 817–821) — Omitted $v \ge 2$ hypothesis before `Theorem 5.9`**:
   - **Printed statement**: Lines 817–821 state `Eq. (5.24)` for $n > 0$ and $0 \le \Delta < v$
     before `Theorem 5.9` (line 823) restores $v \ge 2$.
   - **Note**: At $(v, \Delta, n, L) = (1, 0, 1, 2)$, the bilateral polynomial equals
     $1 + X + 2 X^2 - X^3 + X^4$ in $\mathbb{Z}[X]$ with $X^3$-coefficient $-1$.
   - **Lean disproof and repair (`Papers.arxiv_2111_13994.PositivityConjecture`)**:
     `not_hasNonnegCoeffs_positivity_4_24_v_eq_one` proves the failure at $(1, 0, 1, 2)$ and
     `hasNonnegCoeffs_positivity_4_24` proves `Eq. (5.24)` for all $v \ge 2$, $n > 0$, and
     $\Delta < v$.

### 2. Typographical Index Slips and Implicit Domain Hypotheses

The following minor typographical slips and implicit domain conventions are handled silently in the
formalized statements:

- **Dummy summation-index typos**: `main.tex` prints $\sum_{j = 1}^{v - 2} N_t$ instead of
  $\sum_{t = 1}^{v - 2} N_t$ in `Eq. (1.8)` (line 186), `Eq. (1.10)` (line 210), and
  `Eq. (1.14)` (line 245); $\sum_{j = 0}^M q^{i^2} \cdots$ instead of $\sum_{i = 0}^M$ in
  `Eq. (5.6)` (line 661); and $\sum_{i = 1}^{v - 1} N_j^2$ instead of $\sum_{j = 1}^{v - 1}
  N_j^2$ in `Eq. (5.11)` (line 704).
- **Implicit domain assumptions**: `Eq. (1.19)` (line 271) implicitly requires $z \ne 0$ (as
  shown by `QSeries.not_tsum_jacobi_triple_product_sq_zero_left`); `Eqs. (3.14)` and `(4.8)`
  require $q \ne 0$ for $(-1/q; q^2)_L$; `Eq. (3.21)`, `Theorem 3.1` (`Eq. (3.23)`),
  `Eq. (4.3)`, `Eq. (4.7)`, and `Eq. (4.9)` use division by $2$ (formalized both in
  division-free $2 \cdot (\cdots)$ form over any commutative ring and with `/ 2` under
  `[CharZero ...]`).

## Source & Attribution

- **Title**: *Bressoud's identities for even moduli. New companions and related positivity results*
- **Author(s)**: Alexander Berkovich
- **Copyright**: Copyright © 2022 Alexander Berkovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13994 (`arXiv:2111.13994v2`, v2); DOI: https://doi.org/10.1016/j.disc.2022.113104; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proved declarations in `Papers.arxiv_2111_13994` and the supporting `PaperLib` modules are
verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero extra axioms, zero `sorry`, and zero external pillar postulates.

- **Compiled results formalized unconditionally**: All 15 numbered items in
  `main.tex` (`Conjecture 1.1` as a canonical `Prop` predicate,
  `Theorem 1.2`, `Theorems 2.1, 2.2, 2.3, 3.1`, `Lemma 5.1`,
  `Theorems 5.2, 5.3, 5.4`, `Lemma 5.5`, `Theorems 5.6, 5.7, 5.8, 5.9`),
  together with every display equation across Sections 1–5 (`Eqs. (1.1)–(1.20)`,
  `Eqs. (2.1)–(2.15)`, `Eqs. (3.1)–(3.25)`, `Eqs. (4.1)–(4.10)`,
  and `Eqs. (5.1)–(5.25)`), are covered under `namespace Papers.arxiv_2111_13994`.
- **Open conjecture handling**: Bressoud's generalized Borwein positivity conjecture (`Conjecture 1.1`,
  `Eqs. (1.5)–(1.7)`) is an open problem in full generality and is defined once as the
  canonical `Prop` predicate `QAnalogue.BressoudPositivityConjecture` in
  [`BressoudPositivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/HabiroRing/BressoudPositivity.lean),
  bridged to `Eqs. (1.5)–(1.7)` by `bressoudPositivityConjecture_iff_1_2c` and
  conditionally specialized via `(hConj : BressoudPositivityConjecture)` in
  `hasNonnegCoeffs_of_bressoudPositivityConjecture`. Meanwhile, all three infinite families
  (`Theorems 5.7, 5.8, 5.9`) and their admissibility in
  `Conjecture 1.1` are proved unconditionally (`settled_bressoud_families`).
- **Source discrepancies & repairs**: Seven boundary/exponent discrepancies in `main.tex` (the
  $(0, 0)$ case of `Eq. (1.17)`, omitted $v \ge 2$ guards in `Eq. (1.4)`, `Eq. (1.11)`,
  `Eqs. (1.12)–(1.14)`, and `Eq. (5.24)`, the printed exponent/lower-limit omissions in
  `Lemma 5.1`, and the middle exponent $q^2$ vs. $q^L$ in `Eq. (3.15)`) are shown not to hold as stated by compiling
  counterexamples and proved in amended form; see `## Formalization Notes`.

## Module Map

### Paper Formalization (`Papers/arxiv_2111_13994/`)

- [`Papers/arxiv_2111_13994.lean`](Papers/arxiv_2111_13994/) — top-level module re-exporting the
  11 paper submodules.
- [`Defs.lean`](Papers/arxiv_2111_13994/Defs.lean) — multi-index suffix sums $N_j$, quadratic/linear tail exponents, and
  Foda–Quano / parity-combined Bressoud $q$-binomial products (`fodaQuanoProd`,
  `combinedBressoudProd`).
- [`Transformations.lean`](Papers/arxiv_2111_13994/Transformations.lean) — Section 1 preliminary $q$-binomial facts,
  disproof/repair of `Eq. (1.17)`, cutoff-free `finsum` Berkovich–Warnaar $C$-, $W$-, and
  $O$-transformations (`Theorems 2.1–2.3`), and the unified $\Delta < v$ parity-dispatch kernel.
- [`AnalyticTransforms.lean`](Papers/arxiv_2111_13994/AnalyticTransforms.lean) — Section 1–2 $q$-binomial limits
  (`Eqs. (1.15)`, `(1.16)`, `(1.20)`), square-base Jacobi triple product
  (`Eq. (1.19)`), and Tannery dominated-convergence limits (`Eqs. (2.6)`, `(2.11)`,
  `(2.15)`).
- [`FodaQuanoBressoud.lean`](Papers/arxiv_2111_13994/FodaQuanoBressoud.lean) — Foda–Quano polynomial refinement
  `Eq. (1.2)` for $v \ge 2$, $1 \le i \le v$, $v = 1$ disproof and repaired positivity
  `Eq. (1.4)`, and admissibility in `Conjecture 1.1`.
- [`DoublyBounded.lean`](Papers/arxiv_2111_13994/DoublyBounded.lean) — Section 5 (Part A): Burge's `Lemma 5.1`
  counterexamples and repairs, `Theorems 5.2–5.4`, `Lemma 5.5`, `Theorem 5.6`, singly-bounded
  limit `Eq. (1.11)` (with $v = 1$ disproof), and parity-combined identity `Eq. (5.13)`.
- [`VariantPolynomials.lean`](Papers/arxiv_2111_13994/VariantPolynomials.lean) — Section 3 $v = 2$ specializations, variant
  polynomials $A, B, X, Y, Z, C$, disproof and repair of `Eq. (3.15)`, and `Theorem 3.1`
  (`Eq. (3.23)`).
- [`EvenModuliCompanions.lean`](Papers/arxiv_2111_13994/EvenModuliCompanions.lean) — Bressoud's even-moduli theorem
  `Eq. (1.1)`, `Theorem 1.2` (`Eq. (1.8)`), `Eq. (1.9)`, `Eq. (1.10)`, and
  new companions `Eqs. (1.12)–(1.14)` (with $v = 1$ counterexample and $v \ge 2$ repairs).
- [`ModTwenty.lean`](Papers/arxiv_2111_13994/ModTwenty.lean) — Section 4 ten Rogers–Ramanujan–Bressoud identities
  modulo $20$ (`Eqs. (4.1)–(4.10)`) over any complete normed field with $\lVert q \rVert
  < 1$, plus a joint real positivity witness on $(0, 1)$.
- [`CompanionSeries.lean`](Papers/arxiv_2111_13994/CompanionSeries.lean) — $C$-transformation companion `Eq. (5.14)`,
  analytic limit `Eq. (5.15)`, base positivity `Eqs. (5.16)` and `(5.17)`, and shared
  affine $W$-transformation induction step.
- [`PositivityFamilies.lean`](Papers/arxiv_2111_13994/PositivityFamilies.lean) — first and second infinite Bressoud
  positivity families (`Eq. (5.18)`, `Theorem 5.7` `Eq. (5.19)`,
  `Eq. (5.20)`, `Eq. (5.21)`, `Theorem 5.8` `Eq. (5.22)`, and
  `Conjecture 1.1` admissibility).
- [`PositivityConjecture.lean`](Papers/arxiv_2111_13994/PositivityConjecture.lean) — third infinite positivity family
  (`Eq. (5.23)`, `Eq. (5.24)` with $v = 1$ disproof, `Theorem 5.9`
  `Eq. (5.25)`), `Conjecture 1.1` equivalence (`Eqs. (1.5)–(1.7)`), settled-family
  synthesis, and joint non-degenerate witness.

### Reusable `PaperLib` Modules

- [`QBinomialInt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/HabiroRing/QBinomialInt.lean) —
  integer-indexed Gaussian $q$-binomials $\binom{u}{v}_q$, trinomial pair products, coefficient
  nonnegativity in $R[X]$, Prodinger's recurrence, finite Cauchy $q$-binomial theorem, and Burge's
  $v = 1$ identity.
- [`QChuVandermonde.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/HabiroRing/QChuVandermonde.lean) —
  triangular integers, $q$-binomial regrouping, finite $q$-Chu–Vandermonde identities, and Burge's
  quadratic summation lemma (shifted polynomial, bilateral field, and one-sided semiring forms).
- [`BressoudPositivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/HabiroRing/BressoudPositivity.lean) —
  integer-indexed $q$-Pochhammer symbols, Bressoud polynomials $G(N, M, \alpha, \beta, K, q)$,
  admissibility, `QAnalogue.BressoudPositivityConjecture`, and $K = 2$ sharpness witnesses.
- [`PositivityTransforms.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/HabiroRing/PositivityTransforms.lean) —
  Berkovich–Warnaar $C$-, $W$-, and $O$-transformation kernels and positivity preservation over
  ordered commutative rings.
- [`BressoudLimits.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QSeries/BressoudLimits.lean) —
  $q$-Pochhammer bridges, strict positivity of $(a; q)_\infty$ over $\mathbb{R}$, uniform norm
  bounds, $q$-binomial limits, polynomial lifting, square-base Jacobi triple product, and Tannery
  limits for $C$-, $W$-, and $O$-series.

## Verification Summary

All targets pass scoped `lake build`, `lake exe runLinter`, scoped `lake exe module-system`, and
`lake exe axioms --module` strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
