# On the divisibility of $q$-trinomial coefficients (`arXiv:2106.13613`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies observed between the compiled text of Ji-Cai Liu, *On the divisibility of $q$-trinomial coefficients* (`arXiv:2106.13613`, DOI `10.1007/s11139-022-00558-4`, `main.tex`), and the formally verified statements in Lean 4.

### 1. Finite pentagonal identity `\eqref{b-1}` at $n = 0$

- **Source location**: `main.tex`, Section 2, Lemma `\eqref{b-1}` (lines 170–181).
- **Note**: The lemma is stated for "any non-negative integer $n$":
  $$(1 - q^n) \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{(-1)^k q^{k(k-1)/2}}{1 - q^{n-k}} \binom{n-k}{k}_q = \mathcal{R}_n(q),$$
  where the $n = 3m$ branch of $\mathcal{R}_n(q)$ is $(-1)^m(1 + q^m)q^{m(3m-1)/2}$. At $n = 0$:
  1. The $k = 0$ denominator $1 - q^{n-k} = 1 - q^{0-0} = 0$ vanishes identically.
  2. Even after cancelling the $k = 0$ factor $(1 - q^n)/(1 - q^n)$ to $1$ and clearing denominators on the remaining $1 \le k \le \lfloor n/2 \rfloor$ terms, the left-hand side evaluates to $1$, whereas the $n = 3m$ right-hand side formula at $m = 0$ evaluates to $(-1)^0 (1 + q^0) q^0 = 2 \ne 1$.
- **Formalization & witnesses**:
  - `Papers.arxiv_2106_13613.one_sub_X_pow_zero_sub_zero_eq_zero` proves $(1 - X^{0-0}) = 0$ in $\mathbb{Z}[X]$.
  - `Papers.arxiv_2106_13613.cleared_pentagonalSum_zero_ne_polyPentagonalResidue_zero` proves that the cleared sum at $n = 0$ equals $1$ in $\mathbb{Z}(X)$ while `polyPentagonalResidue ℤ (3 * 0)` equals $2$.
  - `Papers.arxiv_2106_13613.one_add_one_sub_pow_sum_eq_ite` states the cleared rational identity for all $n \in \mathbb{N}$ with an explicit `if n = 0 then 1 else ...` guard, and `Papers.arxiv_2106_13613.one_sub_X_pow_mul_sum_eq_polyPentagonalResidue` (along with `\eqref{new-7}`, `sum_Icc_alternating_div_one_sub_X_pow_eq`) proves the unguarded identity for all $n \ge 1$, which is the range used throughout `\eqref{a-1}`, Theorem `\ref{t-1}`, and Theorem `\ref{t-2}`.

### 2. Printed leading term in `\eqref{a-3}`

- **Source location**: `main.tex`, Section 1, equation `\eqref{a-3}` (lines 130–132), versus Section 4, line 277.
- **Note**: Substituting $a = 2, b = 1$ into Straub's $q$-Wolstenholme–Ljunggren congruence `\eqref{new-5}` gives $\binom{2}{1}_{q^{n^2}} = 1 + q^{n^2}$, so `\eqref{a-3}` should read
  $$\binom{2n}{n}_q \equiv 1 + q^{n^2} - \frac{n^2 - 1}{12}(q^n - 1)^2 \pmod{\Phi_n(q)^3}.$$
  On line 131, the source prints $1 - q^{2n^2}$ in place of $1 + q^{n^2}$, whereas Section 4 (line 277) uses the intended term $1 + q^{n^2}$ to deduce `\eqref{c-5}`.
- **Formalization & witnesses**:
  - `Papers.arxiv_2106_13613.not_qModEq_central_polyQBinom_printed_a3_at_two` proves that at $n = 2$ the printed right-hand side $1 - X^8 - \frac{3}{12}(X^2 - 1)^2$ is not even congruent to $\binom{4}{2}_X$ modulo $\Phi_2(X) = X + 1$.
  - `QAnalogue.qModEq_central_polyQBinom_cyclotomic_cube` (in `PaperLib.NumberTheory.QCongruence.Wolstenholme`) establishes the corrected congruence modulo $\Phi_n(X)^3$ with $1 + X^{n^2}$ for every $n \ge 1$.

## Source & Attribution

- **Title**: *On the divisibility of $q$-trinomial coefficients*
- **Author(s)**: Ji-Cai Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.13613 (`arXiv:2106.13613v2`); DOI: `10.1007/s11139-022-00558-4`; *The Ramanujan Journal* (Rank #211); source file `main.tex`
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, and proof argument in `main.tex` (Sections 1–4) is formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized pillars.

All declarations belonging to this paper live inside `namespace Papers.arxiv_2106_13613` and are stated on canonical upstream carriers (`Polynomial`, `RatFunc`, `Polynomial.cyclotomic`, `QAnalogue.qBinom`, `QAnalogue.polyQBinom`, `QAnalogue.polyQInt`, `Int.extendZero`, `RatFunc.QModEq`, and `Rat.QModEq`). See `## Formalization Notes` for two minor statement discrepancies identified during formalization (the $n = 0$ boundary of `\eqref{b-1}` and a sign typo in `\eqref{a-3}`), both documented alongside compiling witnesses.

## Module & Theorem Map

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| `\eqref{new-1}`, Sills' binomial formulas | `trinomialCoeff`, `one_add_X_add_X_sq_pow_eq_sum_trinomialCoeff`, `trinomialCoeff_eq_sum_choose_mul_choose`, `trinomialCoeff_eq_alternating_sum_choose` | `Trinomial.lean` |
| `\eqref{new-2}`, piecewise $q$-binomial | `extendZero_qBinom_eq_ite`, `qBinom_mul_prod_one_sub_pow`, `extendZero_qBinom_ratFunc_eq_ite`, `qTrinom`, `polyQTrinom`, `algebraMap_polyQTrinom_eq_sum_zpow` | `Trinomial.lean` |
| `\eqref{new-3}`, `\eqref{new-4}` (Babbage, Andrews) | `Nat.prime_sq_dvd_choose_two_mul_sub_one`, `QAnalogue.polyQInt_sq_dvd_polyQBinom_two_mul_sub_one` | `PaperLib.NumberTheory.QCongruence.Wolstenholme` |
| `\eqref{new-5}` (Straub $q$-Wolstenholme–Ljunggren) | `QAnalogue.qModEq_polyQBinom_mul_cyclotomic_cube`, `Nat.prime_cube_dvd_choose_mul_sub_choose` | `PaperLib.NumberTheory.QCongruence.Wolstenholme` |
| `\eqref{a-3}` (corrected sign), `\eqref{c-5}` | `QAnalogue.qModEq_central_polyQBinom_cyclotomic_cube`, `QAnalogue.qModEq_central_polyQBinom_cyclotomic_sq` | `PaperLib.NumberTheory.QCongruence.Wolstenholme` |
| `\eqref{a-3}` printed sign counterexample | `not_qModEq_central_polyQBinom_printed_a3_at_two` | `ShiftedTrinomialCongruence.lean` |
| Lemma ``, `\eqref{new-7}` | `one_add_sum_Icc_qBinom_add_pow_mul_qBinom_eq_ite`, `one_add_one_sub_pow_sum_eq_ite`, `one_sub_X_pow_mul_sum_eq_polyPentagonalResidue`, `sum_Icc_alternating_div_one_sub_X_pow_eq` | `CentralTrinomialCongruence.lean` |
| Lemma `` (Tauraso reflection) | `qModEq_tauraso_reflection` (from `QAnalogue.qModEq_polyQBinom_two_mul_sub_one_cyclotomic`) | `CentralTrinomialCongruence.lean` |
| Proposition `` (`\eqref{a-1}`), `\eqref{b-3}`, `\eqref{new-6}` mod $p$ | `pentagonalResidue`, `polyPentagonalResidue`, `qModEq_sum_central_polyQBinom_div_polyQInt_sub`, `qModEq_sum_central_polyQBinom_div_polyQInt`, `qModEq_sum_central_choose_div_prime` | `CentralTrinomialCongruence.lean` |
| Theorem `` (Section 3) | `qModEq_polyQTrinom_zero_cyclotomic_sq`, `cyclotomic_sq_dvd_polyQTrinom_zero_sub`, and three mod-$3$ branches | `CentralTrinomialCongruence.lean` |
| Section 4 (`\eqref{c-1}`, `\eqref{c-2}`, `\eqref{c-3}`) | `QAnalogue.qModEq_polyQBinom_two_mul_cyclotomic_sq`, `qModEq_polyQBinom_two_mul_sub_add_cyclotomic`, `qModEq_polyQTrinom_two_mul_self_reduction`, `qModEq_polyPentagonalResidue_one` | `ShiftedTrinomialCongruence.lean` |
| Theorem `` (Section 4) | `qModEq_polyQTrinom_two_mul_self_cyclotomic_sq`, `cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub`, and three mod-$3$ branches | `ShiftedTrinomialCongruence.lean` |

Note on `\eqref{new-6}` (Remark, `main.tex` lines 200–204): the paper cites Z.-W. Sun's modulo-$p^2$ Euler-number congruence as motivation and notes that Proposition `` (`\eqref{a-1}`) is a $q$-analogue of the modulo-$p$ version; `qModEq_sum_central_choose_div_prime` proves that modulo-$p$ specialization directly from `\eqref{a-1}` at $q = 1$.

## Verification

All paper modules and upstream `PaperLib.NumberTheory.QCongruence.{Basic,Wolstenholme}` modules build cleanly and pass Lean linters, module-system checks, and axiom verification under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
