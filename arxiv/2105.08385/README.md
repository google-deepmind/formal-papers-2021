# Formalization of *Two Formulas for Plane Partitions* (`arXiv:2105.08385v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Lindqvist's preprint *Two Formulas for Plane Partitions*
(`arXiv:2105.08385v1`, `main.tex`). All derivations, generating
identities, combinatorial interpretations, statement-discrepancy counterexamples, and the recalled
statements of E. M. Wright's 1931 asymptotic formula for $pp(n)$ (`main.tex:67–71`) are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: Two Formulas for Plane Partitions
- **Author**: Peter Lindqvist (Department of Mathematical Sciences, Norwegian University of Science
  and Technology)
- **Copyright**: Copyright © 2021 Peter Lindqvist (retained by the author under CC BY 4.0; the
  preprint contains no explicit copyright banner beyond author attribution)
- **Source**: [arXiv:2105.08385](https://arxiv.org/abs/2105.08385) (`arXiv:2105.08385v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original source work and this adaptation are provided as-is
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications & Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2105_08385/`, the
  umbrella `Papers/arxiv_2105_08385.lean`, and this documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint (`arXiv:2105.08385v1`), translating its
  definitions, identities, and proofs into Lean 4 (including the documented formula repairs recorded
  in `## Formalization Notes`). No endorsement by or affiliation with the original author is implied.

## Scope

- All partition and plane-partition generating identities, derivations, combinatorial
  interpretations, worked numerical expansions, and E. M. Wright's cited 1931 asymptotic formula
  in `arXiv:2105.08385v1` (`main.tex`, lines 1–231) are formalized
  with zero `sorry`s.
- Formalized exclusively from `arXiv:2105.08385v1` (pinned locally without network access).

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
| :--- | :--- | :--- |
| Section 1 (`main.tex:44–103`) | Euler products, $p(5) = 7$, MacMahon product ($pp(n)$ for $n \le 5$), Wright's 1931 asymptotic formula & printed $+\frac{25}{36}$ exponent disproof, Cayley factors, Gaussian $q$-binomials, Euler bivariate series, Section 1 typo counterexamples | `Papers.arxiv_2105_08385.EulerIdentities`, `Papers.arxiv_2105_08385.WrightAsymptotic`, `Papers.arxiv_2105_08385.StanleyFormula`, `Papers.arxiv_2105_08385.CompanionFormula` |
| Section 2 (`main.tex:104–138`) | Plane partitions, main-diagonal traces, Bender--Knuth / RSK bijection, $pp(4) = 13$, $c_{4,2} = 6$, $a^2$ series | `PaperLib.Combinatorics.PlanePartition.{Trace,StanleyTrace}`, `Papers.arxiv_2105_08385.StanleyFormula` |
| Section 3 (`main.tex:140–183`) | Proof of Stanley's trace identity (``), recurrence and nonnegativity of $g_n(x)$ via Garsia--Gessel `biMajorPoly`, recurrence/typo witnesses | `PaperLib.Combinatorics.PlanePartition.BipartiteMajor`, `Papers.arxiv_2105_08385.StanleyFormula` |
| Section 4 (`main.tex:184–218`) | Euler's dual bivariate identity, proof of companion identity (``), $h_1,\dots,h_5$ expansions, strict-bipartite `majAscentPoly`, Section 4 counterexamples | `Papers.arxiv_2105_08385.EulerIdentities`, `Papers.arxiv_2105_08385.CompanionFormula` |
| Umbrella | Re-exports all paper modules | `Papers.arxiv_2105_08385` (`Papers/arxiv_2105_08385.lean`) |

## Formalization Notes

Several minor typographical and notational discrepancies in `arXiv:2105.08385v1`
(`main.tex`, lines 1–231 before `\end{document}`) were resolved
during formalization, with compiling standard-Lean-axioms counterexamples to the verbatim printed
expressions alongside the repaired theorems:

1. **Missing exponent $n - k$ in the Section 4 recurrence for $h_n(x)$**
   (`arXiv:2105.08385v1`, `main.tex:208–209`, Section 4)
   - *Printed statement*: After multiplying by $(1 - x)(1 - x^2)\cdots(1 - x^{n-1})$ and
     substituting $h_n x^n = (1 - x)\cdots(1 - x^n) e_n$, the boxed recurrence at `main.tex:209`
     prints
     $$h_n(x) = \sum_{k=1}^{n} \binom{\mathbf{n}}{\mathbf{k}} ((n-1))((n-2))\cdots((n-k+1))\, h_{n-k}(x)\, x^{\frac{k(k-1)}{2}}.$$
   - *Adjustment*: On `main.tex:205–206`, the intermediate terms carry $x^{n-k} d_{n-k}$ from the
     substitution $a \mapsto a x$, and $(((1))\cdots((n-k)))^2 d_{n-k} = h_{n-k}(x) x^{n-k}$ yields
     a second factor $x^{n-k}$. Thus $(1 - x^n) e_n$ contains $x^{n-k} \cdot x^{n-k} = x^{2n - 2k}$
     times $x^{k(k+1)/2}$, so dividing both sides of `main.tex:208` by $x^n$ leaves
     $x^{n - k + k(k - 1)/2}$ rather than $x^{k(k - 1)/2}$. Without the factor $x^{n - k}$, at
     $n = 2$ the printed formula evaluates to $1 + 2x - x^2$ instead of $2x$ (as listed in the
     Remark at `main.tex:215`).
   - *Lean formalization*: `Papers.arxiv_2105_08385.printedCompanionNumerator` defines the
     verbatim printed recurrence in `Papers/arxiv_2105_08385/CompanionFormula.lean`;
     `Papers.arxiv_2105_08385.printedCompanionNumerator_two` evaluates it to $1 + 2X - X^2$,
     `Papers.arxiv_2105_08385.printedCompanionNumerator_two_ne` distinguishes it from
     `Papers.arxiv_2105_08385.companionNumerator 2 = 2 * X`, and
     `Papers.arxiv_2105_08385.printedCompanionNumerator_fails_coeff_two` proves
     `(printedCompanionNumerator 2).toPowerSeries * X ^ 2 ≠ cayleySeriesProd ℤ 2 ^ 2 * coeff 2 (companionProdSeries ℤ)`.
     The repaired recurrence `Papers.arxiv_2105_08385.companionNumerator_of_pos` proves the
     product identity in
     `Papers.arxiv_2105_08385.cayleySeriesProd_sq_mul_coeff_companionProdSeries` and matches every
     Remark term $h_1, \dots, h_5$
     (`Papers.arxiv_2105_08385.companionNumerator_one`–`Papers.arxiv_2105_08385.companionNumerator_five`).

2. **Intermediate $d_{n-k}$ vs. $e_{n-k}$ notation in Section 4**
   (`arXiv:2105.08385v1`, `main.tex:205–206`, Section 4)
   - *Printed statement*: After setting $e_n = (1 - x)(1 - x^2)\cdots(1 - x^n) d_n$, the display
     on `main.tex:205–206` writes
     $x^{n-1} d_{n-1}\, x \binom{\mathbf{n}}{\mathbf{1}} + x^{n-2} d_{n-2}\, x^{1+2} \binom{\mathbf{n}}{\mathbf{2}} + \cdots$
     where the cumulative product $(1 - x)\cdots(1 - x^{n-k})$ has already been absorbed into
     $e_{n-k}$ when rewriting
     $\frac{(1 - x)\cdots(1 - x^n)}{(1 - x)\cdots(1 - x^k)} = (1 - x)\cdots(1 - x^{n-k}) \binom{\mathbf{n}}{\mathbf{k}}$.
   - *Lean formalization*: In `Papers/arxiv_2105_08385/CompanionFormula.lean`,
     `Papers.arxiv_2105_08385.printed_companionAux_rhs_two_ne` proves that at $n = 2$ over
     $\mathbb{Z}$, `cayleySeriesFactor ℤ 2 * companionAuxSeries ℤ 2` disagrees with the printed
     right-hand sum using `coeff (2 - k) (companionProdSeries ℤ)` ($d_{2-k}$); the repaired
     identity `Papers.arxiv_2105_08385.cayleySeriesFactor_mul_companionAuxSeries` proves the
     exact equation in terms of `companionAuxSeries R (n - k)` ($e_{n-k}$).

3. **Typographical exponent and operator omissions in product denominators and Gaussian numerator**
   (`arXiv:2105.08385v1`, `main.tex:63, 75, 84, 90, 168–170`)
   - *`main.tex:63` (MacMahon's product)*: The third factor is printed with $x$ in place of $x^3$
     as $(1 - x)^{-3}$ instead of $(1 - x^3)^{-3}$. In
     `Papers/arxiv_2105_08385/EulerIdentities.lean`,
     `Papers.arxiv_2105_08385.printed_macMahon_third_factor_fails_coeff_one` proves that the
     three-factor prefix `(1 - X)⁻¹ * (1 - X²)⁻² * (1 - X)⁻³` has
     $[X^1] = 4 \ne 1 = [X^1]\,\mathrm{generatingSeries}(\mathbb{Z})$ (higher factors contribute
     only $O(X^4)$), while `Papers.arxiv_2105_08385.hasProd_invOfUnit_generatingSeries` and
     `Papers.arxiv_2105_08385.tprod_invOfUnit_eq_one_add_tsum_planePartition` prove the identity
     with $(1 - X^{m+1})^{-(m+1)}$.
   - *`main.tex:75` (Stanley's product)*: The third factor is printed as $(1 - a x)^{-3}$ instead
     of $(1 - a x^3)^{-3}$. In `Papers/arxiv_2105_08385/StanleyFormula.lean`,
     `Papers.arxiv_2105_08385.printed_stanley_third_factor_fails_coeff_one_one` proves that the
     three-factor prefix `(1 - a x)⁻¹ (1 - a x²)⁻² (1 - a x)⁻³` has
     $[x^1][a^1] = 4 \ne 1 = [x^1][a^1]\,\mathrm{stanleyProdSeries}(\mathbb{Z})$ (higher factors
     contribute only $O(x^4)$), while `Papers.arxiv_2105_08385.stanleyProdFactor` and
     `Papers.arxiv_2105_08385.tprod_stanleyProdFactor_eq_one_add_tsum` use
     $(1 - a x^{m+1})^{-(m+1)}$.
   - *`main.tex:84` (Gaussian polynomial numerator)*: The numerator prints outer exponents
     $(1 - x)^{n-k+1}(1 - x)^{n-k+2}\cdots(1 - x^n)$ rather than
     $(1 - x^{n-k+1})(1 - x^{n-k+2})\cdots(1 - x^n)$. In
     `Papers/arxiv_2105_08385/EulerIdentities.lean`,
     `Papers.arxiv_2105_08385.not_dvd_printed_gaussian_num_three_two` proves that
     $(1 - X)(1 - X^2) \nmid (1 - X)^2(1 - X^3)$ in $\mathbb{Z}[X]$ (at $n = 3, k = 2$), while
     `Papers.arxiv_2105_08385.polyQBinom_mul_cayleyPolyProd` proves the cleared polynomial
     identity for the intended inner exponents.
   - *`main.tex:90` (unboxed display of ``)*: The unboxed display prints $(1 - x^3)^3$
     in the denominator instead of $(1 - x^3)^2$ (reconciled by the boxed display on
     `main.tex:103` and the Remark on `main.tex:216–218`). In
     `Papers/arxiv_2105_08385/CompanionFormula.lean`,
     `Papers.arxiv_2105_08385.printed_companion_denom_three_ne` proves that multiplying
     `coeff 3 (companionProdSeries ℤ)` by $(1 - X)^2 (1 - X^2)^2 (1 - X^3)^3$ disagrees with
     `(companionNumerator 3).toPowerSeries * X ^ 3`, while
     `Papers.arxiv_2105_08385.cayleySeriesProd_sq_mul_coeff_companionProdSeries` and
     `Papers.arxiv_2105_08385.tprod_companionFactor_eq_one_add_tsum` prove the
     squared-denominator identity.
   - *`main.tex:168–170` (denominator ellipsis in $b_n x^{-n}$)*: The ellipsis in the
     denominator prints $+$ instead of multiplication ($((1))((2))((3)) + \cdots + ((k))$). In
     `Papers/arxiv_2105_08385/StanleyFormula.lean`,
     `Papers.arxiv_2105_08385.sum_cayleyPoly_three_ne_cayleyPolyProd` and
     `Papers.arxiv_2105_08385.sum_cayleySeriesFactor_three_ne_cayleySeriesProd` prove that
     $\sum_{j=1}^3 ((j)) \ne ((1))((2))((3))$ over $\mathbb{Z}$, while
     `Papers.arxiv_2105_08385.stanleyAuxSeries_mul_sub_X_pow` uses the multiplicative Cayley
     product.

4. **Coefficient positivity phrasing and recurrence signs for $g_n(x)$**
   (`arXiv:2105.08385v1`, `main.tex:76, 180, 182`, Sections 1 and 3)
   - *Printed statement*: Sections 1 and 3 state that the $g_n(x)$ are polynomials with positive
     integer coefficients, and Section 3 argues by induction from the recurrence on
     `main.tex:180`.
   - *Lean formalization*: In `Papers/arxiv_2105_08385/StanleyFormula.lean`,
     `Papers.arxiv_2105_08385.exists_zero_coeff_stanleyNumerator_two` records $[X^1] g_2(X) = 0$
     (matching $g_2(x) = 1 + x^2$ on `main.tex:79`), showing that individual internal coefficients
     can vanish and that the intended statement is that $g_n(x)$ is a nonzero polynomial with
     nonnegative integer coefficients. Moreover,
     `Papers.arxiv_2105_08385.coeff_one_stanleyNumerator_summand_two_two_neg` proves that the
     $n = 2, k = 2$ recurrence summand $\binom{2}{2}_X ((1)) g_0(X) X^0 = 1 - X$ on `main.tex:180`
     has linear coefficient $-1 < 0$, so coefficient nonnegativity does not follow term-by-term
     from that recurrence alone; `Papers.arxiv_2105_08385.stanleyNumerator_eq_biMajorPoly` proves
     `stanleyNumerator n = Equiv.Perm.biMajorPoly n`, establishing
     `Papers.arxiv_2105_08385.coeff_stanleyNumerator_nonneg` and
     `Papers.arxiv_2105_08385.stanleyNumerator_ne_zero`.

5. **Missing minus sign in the exponent of $(n/2)$ in Wright's cited asymptotic formula**
   (`arXiv:2105.08385v1`, `main.tex:67–71`, Section 1)
   - *Printed statement*: In passing, Section 1 (`main.tex:69`) cites E. M. Wright's 1931
     asymptotic formula for $pp(n)$ as
     $$pp(n) \approx \frac{\zeta(3)^{\frac{7}{36}}}{\sqrt{12\pi}} \Bigl(\frac{n}{2}\Bigr)^{\frac{25}{36}} \exp\Bigl(3\,\zeta(3)^{\frac{1}{3}} \Bigl(\frac{n}{2}\Bigr)^{\frac{2}{3}} + \zeta'(-1)\Bigr).$$
   - *Adjustment*: The exponent of $n/2$ in Wright's theorem is $-\frac{25}{36}$, not
     $+\frac{25}{36}$. An elementary saddle-point estimate applied to the finite truncation of
     MacMahon's generating product yields $pp(n) \le \exp\bigl(3 \zeta(3)^{1/3} (n/2)^{2/3}\bigr)$
     for every $n \in \mathbb{N}$, so dividing $pp(n)$ by the printed expression with exponent
     $+\frac{25}{36}$ produces a ratio bounded by $O((n/2)^{-25/36}) \to 0$ rather than $1$.
   - *Lean formalization*: In `Papers/arxiv_2105_08385/WrightAsymptotic.lean`,
     `Papers.arxiv_2105_08385.printedWrightAsymptotic` defines the expression printed on
     `main.tex:69`, `Papers.arxiv_2105_08385.printedWrightAsymptotic_pos` confirms its
     positivity for $n \ge 1$, `Papers.arxiv_2105_08385.natCard_volume_le_exp` recalls the
     elementary saddle-point upper bound, and
     `Papers.arxiv_2105_08385.tendsto_natCard_volume_div_printedWrightAsymptotic_zero` together
     with `Papers.arxiv_2105_08385.not_tendsto_natCard_volume_div_printedWrightAsymptotic_one`
     prove unconditionally under standard Lean axioms alone (`propext`, `Classical.choice`,
     `Quot.sound`) that $pp(n) / W_{\mathrm{printed}}(n) \to 0$ and hence does not converge to
     $1$. The repaired formula with exponent $-\frac{25}{36}$ is recalled from
     `PaperLib.Combinatorics.PlanePartition.WrightAsymptotics` in
     `Papers.arxiv_2105_08385.wright_planePartition_asymptotic` and
     `Papers.arxiv_2105_08385.isEquivalent_natCard_volume_wrightAsymptotic`.
