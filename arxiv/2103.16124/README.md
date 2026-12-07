# Generalized Hypergeometric Bernoulli Numbers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of:

- **Authors**: Kalyan Chakraborty and Takao Komatsu
- **Title**: *Generalized hypergeometric Bernoulli numbers*
- **Submitted**: `2021-03-30` (updated `2021-04-03`)
- **DOI**: `10.1007/s13398-021-01042-2`
- **arXiv**: `arXiv:2103.16124v2` (https://arxiv.org/abs/2103.16124, `main.tex`, lines 87–774)
- **Umbrella target**: `Papers.arxiv_2103_16124` ([`arxiv_2103_16124.lean`](Papers/arxiv_2103_16124/))

## Formalization Notes

The notes below record verified statement discrepancies observed while formalizing Chakraborty and
Komatsu, *Generalized hypergeometric Bernoulli numbers* (`main.tex`, `arXiv:2103.16124`, compiled
body lines 87–774), followed by routine domain and convention notes. Each statement discrepancy is
accompanied by a compiling Lean counterexample on genuine objects satisfying every standing
hypothesis of the paper and by both the valid unshifted and repaired modulus-one statements. All
Lean declarations below are in `namespace Papers.arxiv_2103_16124` unless qualified otherwise
(`Bernoulli.*`).

### Modulus-One Remark Discrepancies

#### 1. Modulus-one trivial character polynomial shift (Section 3, `main.tex:250`)

- **Compiled source**: Following Eq. (3.1) (`main.tex:244–248`), Section 3 states that
  "$B_{N, n}(x) := B_{N, n, {\bf 1}}(x)$ is the hypergeometric Bernoulli polynomial in Eq. (2.1)"
  when $\chi = \mathbf{1}$.
- **Note**: Because Eq. (3.1) sums $a$ from $1$ to $f$, specializing to
  $\chi = \mathbf{1}$ of modulus $f = 1$ inserts $a = 1$ into the numerator exponential, giving
  $e^{(x + 1) t}$ rather than $e^{x t}$. Consequently $B_{N, n, \mathbf{1}}(x) = B_{N, n}(x + 1)$
  (matching the identity subsequently used in the proof of Proposition 3 at `main.tex:275`), rather
  than $B_{N, n}(x)$. Note that at $x = 0$ one obtains
  $B_{N, n, \mathbf{1}} = B_{N, n}(1) \ne B_{N, n}(0)$ in general.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_one_modOne_ne_eval`
    ([`Polynomial.lean`](Papers/arxiv_2103_16124/Polynomial.lean)): proves in $\mathbb{Q}$ at $N = 1, n = 1, x = 0$ that
    `(hypergeomBernoulliPoly (1: DirichletCharacter ℚ 1) 1 1).eval 0 ≠
    (Polynomial.bernoulliHypergeom 1 1).eval 0` ($1/2 \ne -1/2$).
  - `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_one_modOne_ne_bernoulliHypergeom`
    ([`Polynomial.lean`](Papers/arxiv_2103_16124/Polynomial.lean)): separates the polynomials themselves in $\mathbb{Q}[X]$.
- **Formalized statement**: `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_one_modOne_eq_comp_add_one`
  and `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_one_modOne`
  ([`Polynomial.lean`](Papers/arxiv_2103_16124/Polynomial.lean)) establish $B_{N, n, \mathbf{1}}(X) = B_{N, n}(X + 1)$
  over every commutative $\mathbb{Q}$-algebra.

#### 2. Modulus-one reduction of Proposition 7 and Agoh's identities (Section 4 Remark, `main.tex:383–392`)

- **Compiled source**: The Remark after Proposition 7 states that setting
  $N = f = 1$ in Proposition 7 yields
  $$\sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{i+1}}{i+1} + \frac{1}{n+1} = 0, \qquad
  \sum_{i=0}^{n-1} \binom{n}{i} \frac{B_{i+1}(x)}{i+1} + \frac{1}{n+1} = x^n,$$
  and that setting $\chi = \mathbf{1}$ (conductor $1$) in Eq. (4.1) yields
  $\sum_{i=0}^n \binom{N + n}{i} B_{N, i, \mathbf{1}} = 0$ (cited as `[AK1, Proposition 1 (3)]`).
- **Note**:
  1. The two displayed Agoh specializations hold for the classical Bernoulli numbers and polynomials
     (`bernoulli` and `Polynomial.bernoulli` under $B_1 = -1/2$), whereas substituting the
     $f = 1$ trivial-character quantities $B_{1, k, \mathbf{1}}$ and $B_{1, k, \mathbf{1}}(x) =
     B_k(x + 1)$ directly into Proposition 7 gives right-hand sides $S_n = 1$ and $S_n(x) =
     (x + 1)^n$ (already because $B_{1, 1, \mathbf{1}} = 1/2$ by Proposition 1 and $a = 1$ in $S_n$).
  2. Likewise, `[AK1, Proposition 1 (3)]` is the triangular identity for Howard's unshifted
     hypergeometric Bernoulli numbers $\sum_{i=0}^n \binom{N + n}{i} B_{N, i} = 0$, whereas the
     $f = 1$ specialization of Eq. (4.1) yields $\binom{N + n}{n} S_n = \binom{N + n}{n}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_16124.sum_choose_mul_hypergeomBernoulli_one_modOne_ne_zero`
    ([`Recurrence.lean`](Papers/arxiv_2103_16124/Recurrence.lean)): at $N = 1, n = 1$ over $\mathbb{Q}$, the $B_{1, i, \mathbf{1}}$
    Agoh left-hand side equals $1 \ne 0$.
  - `Papers.arxiv_2103_16124.sum_choose_add_hypergeomBernoulli_one_modOne_ne_zero`
    ([`Recurrence.lean`](Papers/arxiv_2103_16124/Recurrence.lean)): at $N = 1, n = 1$ over $\mathbb{Q}$,
    $\sum_{i=0}^1 \binom{2}{i} B_{1, i, \mathbf{1}} = 2 \ne 0$.
- **Valid and amended statements** ([`Recurrence.lean`](Papers/arxiv_2103_16124/Recurrence.lean)):
  - Classical / `[AK1]` identities:
    `Papers.arxiv_2103_16124.sum_choose_mul_bernoulli_add_div`,
    `Papers.arxiv_2103_16124.sum_choose_mul_aeval_bernoulli_add_div`, and
    `Papers.arxiv_2103_16124.sum_choose_add_algebraMap_bernoulliHypergeom_eq_zero`.
  - Repaired $B_{N, n, \mathbf{1}}$ identities:
    `Papers.arxiv_2103_16124.sum_choose_mul_hypergeomBernoulli_one_modOne_add_div`,
    `Papers.arxiv_2103_16124.sum_choose_mul_eval_hypergeomBernoulliPoly_one_modOne_add_div`, and
    `Papers.arxiv_2103_16124.sum_choose_add_hypergeomBernoulli_one_modOne`.

#### 3. Modulus-one positive-composition expression (Section 5 Remark 1, `main.tex:440–445`)

- **Compiled source**: Following Theorem 1, the Remark states that for
  $\chi = \mathbf{1}$ of conductor $1$, Eq. (5.1) reduces to
  $$B_{N, n, \mathbf{1}} = n! \sum_{r=1}^n (-N!)^r
  \sum_{\substack{i_1 + \cdots + i_r = n \\ i_1, \dots, i_r \ge 1}}
  \frac{1}{(N + i_1)! \cdots (N + i_r)!},$$
  citing `[AK1, Proposition 1 (4)]`.
- **Note**: At $f = 1$ and $\chi = \mathbf{1}$, every $S_{n - k}$ equals $1$
  (not $0$ for $k < n$), so Eq. (5.1) reduces to $\sum_{k=0}^n k! \binom{n}{k}
  \sum_{r=0}^k T_r(k) = \sum_{k=0}^n \binom{n}{k} B_{N, k} = B_{N, n}(1) = B_{N, n, \mathbf{1}}$.
  The single-summand expression $n! \sum_{r=1}^n T_r(n)$ of `[AK1, Proposition 1 (4)]` instead
  computes Howard's $B_{N, n}$.
- **Lean counterexample**: `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_ne_sum_posCompSum`
  ([`Expressions.lean`](Papers/arxiv_2103_16124/Expressions.lean)) proves in $\mathbb{Q}$ at $N = 1, n = 1$ that
  $B_{1, 1, \mathbf{1}} = 1/2 \ne -1/2 = 1! \cdot T_1(1)$.
- **Valid and amended statements** ([`Expressions.lean`](Papers/arxiv_2103_16124/Expressions.lean)):
  `Papers.arxiv_2103_16124.bernoulliHypergeom_eq_factorial_mul_sum_posCompSum` proves
  `[AK1, Proposition 1 (4)]` for `Bernoulli.bernoulliHypergeom`, and
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_eq_sum_posCompSum` gives the exact
  $f = 1$ expansion for `hypergeomBernoulli`.

#### 4. Modulus-one weak-composition expression (Section 5 Remark 2, `main.tex:480–485`)

- **Compiled source**: Following Theorem 2, the Remark states that for
  $\chi = \mathbf{1}$ of conductor $1$, Eq. (5.3) reduces to
  $$B_{N, n, \mathbf{1}} = n! \sum_{r=1}^n \binom{n + 1}{r + 1} (-N!)^r
  \sum_{\substack{i_1 + \cdots + i_r = n \\ i_1, \dots, i_r \ge 0}}
  \frac{1}{(N + i_1)! \cdots (N + i_r)!},$$
  citing `[AK1, Proposition 1 (5)]`.
- **Note**: Exactly as in Item 3, keeping all $S_{n - k} = 1$ terms in
  Eq. (5.3) sums over $0 \le k \le n$ to give $B_{N, n, \mathbf{1}} = B_{N, n}(1)$,
  whereas the single $k = n$ summand of `[AK1, Proposition 1 (5)]` evaluates Howard's $B_{N, n}$.
- **Lean counterexample**: `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_ne_sum_weakCompSum`
  ([`Expressions.lean`](Papers/arxiv_2103_16124/Expressions.lean)) proves in $\mathbb{Q}$ at $N = 1, n = 1$ that
  $B_{1, 1, \mathbf{1}} = 1/2 \ne -1/2 = 1! \cdot \binom{2}{2} \widetilde{T}_1(1)$.
- **Valid and amended statements** ([`Expressions.lean`](Papers/arxiv_2103_16124/Expressions.lean)):
  `Papers.arxiv_2103_16124.bernoulliHypergeom_eq_factorial_mul_sum_weakCompSum` proves
  `[AK1, Proposition 1 (5)]` for `Bernoulli.bernoulliHypergeom`, and
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_eq_sum_weakCompSum` gives the exact
  $f = 1$ expansion for `hypergeomBernoulli`.

#### 5. Modulus-one shifted power sum and Glaisher determinant (Section 6 Remark, `main.tex:555–566`)

- **Compiled source**: Following Theorem 3, the Remark states that for
  $\chi = \mathbf{1}$ of conductor $1$, "by $\widehat{S}_n = N! / (N + n)!$, the determinant
  Eq. (6.2) is reduced to" the `[AK1, Theorem 1]` determinant for $B_{N, n, \mathbf{1}}$
  with bottom row $N! / (N + n)!, \dots, N! / (N + 1)!$.
- **Note**: Directly from the definition of $\widehat{S}_n$ at `main.tex:534`,
  setting $f = 1$ and $\chi(1) = 1$ yields
  $$\widehat{S}_n = \frac{N!}{(N + n)!} - \frac{1}{n!}$$
  rather than $N! / (N + n)!$. Accordingly, the determinant with bottom row $N! / (N + k)!$ from
  `[AK1, Theorem 1]` computes Howard's $B_{N, n}$ rather than $B_{N, n, \mathbf{1}}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_16124.shiftedPowerSum_one_modOne_ne` ([`Determinant.lean`](Papers/arxiv_2103_16124/Determinant.lean)):
    proves at $N = 1, n = 1$ over $\mathbb{Q}$ that
    `shiftedPowerSum (1 : DirichletCharacter ℚ 1) 1 1 = -1 / 2 ≠ 1 / 2 = 1! / 2!`.
  - `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_ne_det`
    ([`Determinant.lean`](Papers/arxiv_2103_16124/Determinant.lean)): proves at $N = 1, n = 1$ over $\mathbb{Q}$ that
    `B_{1, 1, 1} = 1 / 2` differs from the `[AK1, Theorem 1]` determinant value `-1 / 2`.
- **Valid and amended statements** ([`Determinant.lean`](Papers/arxiv_2103_16124/Determinant.lean)):
  `Papers.arxiv_2103_16124.shiftedPowerSum_one_modOne` evaluates $\widehat{S}_n$ at $f = 1$,
  `Papers.arxiv_2103_16124.bernoulliHypergeom_eq_det` proves `[AK1, Theorem 1]` for
  `Bernoulli.bernoulliHypergeom`, and
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_eq_det` proves the repaired determinant
  formula for `B_{N, n, 1}` using bottom-row entries $N! / (N + k)! - 1 / k!$.

### Domain and Convention Notes

- **Conductor vs modulus `f ≥ 1`**: Sections 1–2 refer to $f$ as the conductor of $\chi$; all formal,
  polynomial, recurrence, composition, determinant, and analytic identities hold for arbitrary
  Dirichlet characters of modulus `f ≥ 1` (`[NeZero f]`) without assuming primitivity.
- **$B_1 = -1/2$ convention**: `bernoulli 1 = -1 / 2` in standard library conventions, which
  differs from `hypergeomBernoulli (1 : DirichletCharacter ℚ 1) 1 1 = 1 / 2` (matching Proposition 1
  at `main.tex:149–153`, formalized in `Papers.arxiv_2103_16124.hypergeomBernoulli_one_one_modOne`).
- **Index bounds at $N = 0$ and $n = 0$**: The paper assumes $1 \le N$ throughout and states
  Proposition 7, Theorems 1–2, and Proposition 6 for $1 \le n$. The formal power-series identities,
  Appell/binomial/Stirling relations, recurrences, composition sums, solved recurrences, and Appendix
  closed forms (when written with integer exponents `(f : ℚ) ^ ((k : ℤ) - N)`) remain valid at
  $N = 0$ and $n = 0$ and are stated without unnecessary bounds; conversely, `1 ≤ N` is retained
  for complex/real analytic convergence and Proposition 3, and `1 ≤ n` is retained for Theorem 3
  (verified sharp at $n = 0$ by
  `Papers.arxiv_2103_16124.hypergeomBernoulliDetMatrix_zero_det_ne_of_ne_one`).
- **Minor TeX source formatting**: Corollary 2 (`main.tex:310`) reuses the internal TeX label of
  Proposition 4 (`main.tex:291`), and the derivation of Eq. (6.4) writes $1/f_N$ in place of $1/f^N$
  (`main.tex:576`). Both are harmless in the compiled mathematical statements.

## Source & Attribution

- **Title**: *Generalized hypergeometric Bernoulli numbers*
- **Author(s)**: Kalyan Chakraborty, Takao Komatsu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.16124 (`arXiv:2103.16124`); DOI: https://doi.org/10.1007/s13398-021-01042-2
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

Every formalizable definition, proposition, theorem, corollary, identity, and Appendix formula in
the compiled body of `main.tex` (Sections 1–6 and the Appendix,
lines 87–774) is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Upfront scope notes:

1. **Modulus-one (`f = 1`) remark comparisons**: Five remarks in Sections 3–6 compare or equate
   unshifted hypergeometric Bernoulli quantities $B_{N, n}(x)$ with
   $B_{N, n, \mathbf{1}}(x) = B_{N, n}(x + 1)$ (or equate $S_n = 1$ with $0$). For each case, both
   the valid identity for $B_{N, n}$ (or classical Bernoulli numbers `bernoulli`) and the amended identity for
   $B_{N, n, \mathbf{1}}$ are proved, together with explicit separating counterexamples over
   $\mathbb{Q}$ and $\mathbb{Q}[X]$ documented in `## Formalization Notes`.
2. **Domain generality**: Algebraic identities over commutative $\mathbb{Q}$-algebras require only
   modulus `f ≥ 1` (`[NeZero f]`) rather than primitivity, and extend cleanly to $N = 0$ and $n = 0$
   where mathematically valid; complex/real disk generating series and Proposition 3 retain $1 \le N$,
   and the Glaisher determinant theorems retain $1 \le n$ (witnessed sharp at $n = 0$ by
   `Papers.arxiv_2103_16124.hypergeomBernoulliDetMatrix_zero_det_ne_of_ne_one`).
3. **Canonical mathematical carriers**: All paper declarations live inside
   `namespace Papers.arxiv_2103_16124`, built on canonical representations
   (`DirichletCharacter R f`, `PowerSeries`, `Polynomial`, `Combinatorics.posCompositionsOfLength`,
   `Combinatorics.weakCompositions`, `descPochhammer`, `Matrix.unitHessenbergColMatrix`,
   `Complex.kummerM`, `Real.kummerM`, and `Bernoulli.hypergeomBernoulliGenKernel`), reusing
   `PaperLib.NumberTheory.BernoulliPolynomial.HypergeometricBernoulli`,
   `PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics`,
   `PaperLib.Combinatorics.Enumerative.{Stirling,WeakComposition}`,
   `PaperLib.LinearAlgebra.Determinant.UpperHessenberg`, and
   `TauCeti.NumberTheory.DirichletCharacter.{GeneralizedBernoulli,Quadratic}`.

## Section-to-Module Map

| Source section (`main.tex`) | Module | Principal formalized items |
|:--- |:--- |:--- |
| Sec. 1–2 defs, Sec. 3 defn, Sec. 4 $S_n$ | [`Defs.lean`](Papers/arxiv_2103_16124/Defs.lean) | `hypergeomBernoulliSeries`, `hypergeomBernoulli`, `hypergeomBernoulliPoly`, `powerSum`, `powerSumPoly`, evaluation bridge `eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom` |
| Sec. 1–2, analytic EGFs | [`Basic.lean`](Papers/arxiv_2103_16124/Basic.lean) | Kummer & quotient EGFs over $\mathbb{R}$ and $\mathbb{C}$ on $\lvert t \rvert < 2\pi / f$ / $\lVert t \rVert < 2\pi / f$, Props 1–2, Cor 1, $N = 1$ bridge to `DirichletCharacter.generalizedBernoulli` |
| Sec. 3 | [`Polynomial.lean`](Papers/arxiv_2103_16124/Polynomial.lean) | Prop 3 (`f = 1` piecewise & $N = 1$ formulas, modulus-one shift law & counterexamples), Prop 4 Appell addition, Cor 2 binomial expansion, Prop 5 Stirling–falling-factorial, Prop 6 derivative laws |
| Sec. 4 | [`Recurrence.lean`](Papers/arxiv_2103_16124/Recurrence.lean) | Prop 7 binomial recurrences, Agoh $N = 1$ recurrences, classical Bernoulli recurrences, Sec. 4 modulus-one repairs & counterexamples |
| Sec. 5 | [`Expressions.lean`](Papers/arxiv_2103_16124/Expressions.lean) | `hypergeomPosCompSum`, `hypergeomWeakCompSum`, composition–binomial bridges, `[AK1]` formulas, Theorems 1–2, Sec. 5 modulus-one repairs & counterexamples |
| Sec. 6 | [`Determinant.lean`](Papers/arxiv_2103_16124/Determinant.lean) | `shiftedPowerSum`, `shiftedPowerSumPoly`, solved recurrences, `hypergeomGlaisherMatrix`, `hypergeomBernoulliDetMatrix`, `hypergeomBernoulliPolyDetMatrix`, Theorem 3 ($1 \le n$), `[AK1]` determinant, $n = 0$ sharpness, Sec. 6 modulus-one repairs/counterexamples |
| Appendix | [`Appendix.lean`](Papers/arxiv_2103_16124/Appendix.lean) | Factored $S_{n - k}$ identity, explicit formulas ($1 \le n \le 4$ and nontrivial $N = 1$ formulas), `quadCharMod3` intended-domain witnesses over $\mathbb{Q}$ and $\mathbb{C}$ |

## Concrete Intended-Domain Witnesses

Non-vacuity and nontriviality of the main algebraic, determinant, and analytic theorems are
witnessed on the odd quadratic Dirichlet character modulo `3` (`Papers.arxiv_2103_16124.quadCharMod3` in [`Appendix.lean`](Papers/arxiv_2103_16124/Appendix.lean)):

- `Papers.arxiv_2103_16124.quadCharMod3_ne_one`: verifies nontriviality over any nontrivial commutative
  ring of characteristic $\ne 2$ (including $\mathbb{Q}$ and $\mathbb{C}$).
- `Papers.arxiv_2103_16124.quadCharMod3_hypergeomBernoulli_witness`: verifies exact values
  `B_{1, 0, χ₃} = 0`, `B_{1, 1, χ₃} = -1 / 3`, `B_{2, 2, χ₃} = -1 / 9` alongside the `2 × 2` and
  `3 × 3` Glaisher determinant identities over $\mathbb{Q}$.
- `Papers.arxiv_2103_16124.hasSum_quadCharMod3_hypergeomBernoulli_one`: instantiates the convergent
  complex exponential generating series at $N = 2, f = 3, t = 1$ ($\lVert 1 \rVert < 2\pi / 3$).
- `Papers.arxiv_2103_16124.hypergeomBernoulliDetMatrix_zero_det_ne_of_ne_one`: confirms sharpness of
  `1 ≤ n` in Theorem 3 (`det = 1 ≠ 0 = B_{N, 0, χ}` for every nontrivial $\chi$ over a domain).

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2103_16124
```
