# Dynatomic Polynomials, Necklace Operators, and Universal Relations for Dynamical Units

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2108_09333`, exported by
[`Papers/arxiv_2108_09333.lean`](Papers/arxiv_2108_09333/)) of:

> John R. Doyle, Paul Fili, and Trevor Hyde,
> *Dynatomic polynomials, necklace operators, and universal relations for dynamical units*,
> `arXiv:2108.09333v1` (`New York J. Math. 28 (2022) 534-556`).

## Scope

Every numbered definition, construction, lemma, proposition, theorem, corollary, and worked example
in `arXiv:2108.09333v1` is formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with sharp hypothesis repairs and counterexamples documented in
[Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2108_09333/CompositionRing.lean`](Papers/arxiv_2108_09333/CompositionRing.lean) (§2.1, §2.5):
  Composition rings (`CompositionRing`, `CompositionRingHom`), free composition rings
  `ℤ{S}` (`FreeCompositionRing`) with functoriality (`FreeCompositionRing.map`), evaluations
  (`FreeCompositionRing.evalAction`, `FreeCompositionRing.evalAction_comp_gen`), the free monoid
  composition calculation (Example 2.3, `example_comp_free_monoid`), the degree-one monoid-ring
  embedding `ℤ[S] ↪ ℤ{S}` under `∘` (Remark 2.4, `monoidAlgebraEmbed`,
  `monoidAlgebraEmbed_mul`, `monoidAlgebraEmbed_injective`), cyclic eventual-periodicity
  quotients `ℤ_{m,n}{f}` (`cyclicTailCon`, `QuotCyclicMonoid`, `QuotCyclicCompRing`), and
  composition algebras (Definition 2.17, `CompositionAlgebra`).
- [`Papers/arxiv_2108_09333/NecklaceOperators.lean`](Papers/arxiv_2108_09333/NecklaceOperators.lean) (§2.2–§2.3):
  The monoid semiring `Ψ` (`NecklaceRing`) and quotients `Ψ_{m,n}` (`QuotNecklaceRing`),
  multiplicative `Ψ`-exponentiation `α ^ ψ` (`powPsi`) and quotient compatibility
  (Lemma 2.7, `powPsi_congr_of_quotEq`), necklace operators `φ_d = φ_d^+ - φ_d^-`
  (Definition 2.8, `necklaceOp`, `necklaceOpPos`, `necklaceOpNeg`), the `ℚΨ`-module action on
  `ℚ[x]`, its descent to `ℚΨ_{m,n}`-module structure on `ℚ[x]/(x^{m+n} - x^m)`, and the
  `ℚΨ_{m,n}`-module isomorphism `ℚΨ_{m,n} ≃ₗ[ℚΨ_{m,n}] ℚ[x]/(x^{m+n} - x^m)` (Lemma 2.9,
  `polyNecklaceModule`, `quotPolyNecklaceModule`, `toQuotNecklaceRing_smul_mk`,
  `quotNecklaceModuleEquivQuotPoly`, `quotNecklaceEquivQuotPoly`), `core` / `cocore`
  (Definition 2.10), necklace polynomials `M_d(x)` (Definition 2.11, `necklacePoly`), and the
  vanishing criterion (Proposition 2.12, `necklaceOp_quot_eq_zero`, `dynatomicCompPos_congr_neg`).
- [`Papers/arxiv_2108_09333/AlgClosedPolyHelpers.lean`](Papers/arxiv_2108_09333/AlgClosedPolyHelpers.lean),
  [`Papers/arxiv_2108_09333/GenericDynatomic.lean`](Papers/arxiv_2108_09333/GenericDynatomic.lean) &
  [`Papers/arxiv_2108_09333/GenericDiscriminant.lean`](Papers/arxiv_2108_09333/GenericDiscriminant.lean) (§2.4):
  Generic degree-`k` polynomial `genericPoly` and generic separability / non-vanishing
  discriminant of `f^{m+n}(x) - f^m(x)` over `K(a_0, …, a_k)` via characteristic-dividing
  specialization `x^k + t x` and Morton's valuation argument for `x^k + t`
  (Lemma 2.13, `genericPoly_iterate_sub_separable`, `genericPoly_iterate_sub_discr_ne_zero`).
- [`Papers/arxiv_2108_09333/DynatomicMultiplicity.lean`](Papers/arxiv_2108_09333/DynatomicMultiplicity.lean),
  [`Papers/arxiv_2108_09333/DynatomicField.lean`](Papers/arxiv_2108_09333/DynatomicField.lean),
  [`Papers/arxiv_2108_09333/UniversalDynatomic.lean`](Papers/arxiv_2108_09333/UniversalDynatomic.lean) &
  [`Papers/arxiv_2108_09333/DynatomicPolynomials.lean`](Papers/arxiv_2108_09333/DynatomicPolynomials.lean) (§2.4):
  Root-multiplicity bounds, field-level and universal localized polynomiality of the `n`-th
  dynatomic polynomial `Φ_{f,n}(x)` (`dynatomicPoly`) and `(m, n)`-th generalized dynatomic
  polynomial `Φ_{f,m,n}(x)` (`genDynatomicPoly`, Definition 2.15), base change
  (`dynatomicPoly_map`, `genDynatomicPoly_map`), monicity and leading coefficients, the
  telescoping factorization `f^{m+n}(x) - f^m(x) = ∏_{i ≤ m, j ∣ n} Φ_{f,i,j}(x)`
  (Lemma 2.16, `iterate_sub_eq_prod_genDynatomicPoly`), and generic separability of
  `Φ_{f,m,n}(x)` (`genericPoly_genDynatomicPoly_separable`).
- [`Papers/arxiv_2108_09333/MainTheorem.lean`](Papers/arxiv_2108_09333/MainTheorem.lean) (§2.5, §3, §3.1):
  Polynomial composition action `g(x) ∘ α` (`polyComp`, `polyComp_comp_gen`), counterexample to
  unrestricted `ℤ{f}`-composition algebra associativity on `ℚ[X]`
  (`no_compositionAlgebra_freeCompositionRing_ratPoly`), Example 2.18 (`example_poly_comp_action`),
  `f`-stability (Definition 2.19, `IsPolyStable`), `f`-stability of `f^{m+n}(x) - f^m(x)`
  (Lemma 2.20, `polyIterate_sub_isPolyStable`), congruence modulo `f^{m+n}(x) - f^m(x)`
  (Lemma 2.21, `polyComp_congr_of_quotCompEq`), Main Theorem 1.1 / Theorem 3.1
  (`genDynatomicPoly_dvd_genDynatomicPoly_sub_one`,
  `genDynatomicPoly_dvd_genDynatomicPoly_sub_one_alt`), the quadratic example `f_a(x) = x^2 + a`
  for `d = 6, n = 2` (Example 3.3, `example_poly_six_quadratic`), and dynamical necklace
  polynomials `M_{f,d}(x)` (Proposition 3.6, `iterate_sub_dvd_dynNecklacePoly` under
  `(d : K) ≠ 0`, and characteristic-free `iterate_sub_dvd_dynNecklacePolyCleared`).
- [`Papers/arxiv_2108_09333/CoprimeNecklace.lean`](Papers/arxiv_2108_09333/CoprimeNecklace.lean) &
  [`Papers/arxiv_2108_09333/CyclotomicNecklace.lean`](Papers/arxiv_2108_09333/CyclotomicNecklace.lean) (§1.2, §3.3):
  Dirichlet character hyperplanes `ℋ_q` (Definition 3.11, `dirichletHyperplane`), coprime/non-coprime
  factorization and necklace multiplicativity (`necklaceOp_mul_of_coprime`), the hyperplane
  covering characterization `x^n - 1 ∣ M_d(x) ↔ Û_n ⊆ ⋃_{p ∣ d, p ∤ n} ℋ_p` under
  `gcd(cocore(d), n) = 1` (Theorem 1.4 / Theorem 3.12, `X_pow_sub_one_dvd_necklacePoly_iff`,
  `not_X_pow_sub_one_dvd_necklacePoly_iff_unconditional`), and group-ring vanishing
  (`necklaceOp_groupRing_eq_zero_of_X_pow_sub_one_dvd`).
- [`Papers/arxiv_2108_09333/Cyclotomic105Example.lean`](Papers/arxiv_2108_09333/Cyclotomic105Example.lean) (§1.2, §1.3) &
  [`Papers/arxiv_2108_09333/NecklaceExamples.lean`](Papers/arxiv_2108_09333/NecklaceExamples.lean) (§3.3):
  Factorizations of `M_{105}(x)` (Example 1.3, `necklacePoly_105_eq`,
  `X_pow_sub_one_dvd_necklacePoly_105`) and `Φ_{105}(x) - 1` (§1.3,
  `cyclotomic_105_sub_one_factors`), and the `n = 65` covering arrangements on `(ℤ/4ℤ)^2`
  (Example 3.14, `units65Equiv`, `lines65_covering`, `example_65_covering`,
  `example_65_arrangements`).
- [`Papers/arxiv_2108_09333/DynamicalUnits.lean`](Papers/arxiv_2108_09333/DynamicalUnits.lean) (§1.1, §3.1, §3.2):
  Evaluation of `Φ_{f,d}(α)` at a fixed point `α` with multiplier `λ = f'(α)`
  (Proposition 3.4, `eval_dynatomicPoly_fixedPoint`, `eval_dynatomicPoly_fixedPoint_eq_one`, and
  the `n = 1` counterexample `counterexample_prop_dynatomic_cyclotomic_n_eq_one`), universal
  dynamical unit product relations (Eq. 1.1 / Eq. 3.2, `universal_dynamical_unit_prod`,
  `universal_dynamical_unit_prod_numberField`, `isIntegral_and_isUnit_sub_numberField`),
  strictly preperiodic dynamical units `(m, n, c, d) = (1, 2, 1, 3)`
  (Example 3.7, `example_strictly_preperiodic_unit`), Morton–Silverman prime-congruence
  divisibility (Corollary 3.8, `dynatomicPoly_dvd_sub_one_of_prime_modEq_one`), resultant
  generalization of Benedetto's theorem (Proposition 3.9,
  `resultant_genDynatomicPoly_one_one_dynatomicPoly`, `prod_genDynatomicPoly_one_one_roots_eq_one`),
  and quadratic / cubic `x^3 + 1` corollaries (Corollary 3.10, `quadratic_dynamical_unit_prod`,
  `cubic_x_cube_add_one_dynamical_unit_prod`).
- [`Papers/arxiv_2108_09333/DynatomicExamples.lean`](Papers/arxiv_2108_09333/DynatomicExamples.lean) (§1.2, §3.1, §3.3):
  Explicit universal dynatomic divisibilities for `d = 105` (Example 1.3,
  `example_105_dynatomic_divisibility`) and `n = 65` (Example 3.14,
  `example_65_dynatomic_divisibility`), and generic necessity of `m > c ∨ n ∤ d` unconditionally
  across all characteristics (Example 3.2, `not_dynatomicPoly_dvd_sub_one_generic_of_one_or_eq`,
  `not_dynatomicPoly_dvd_sub_one_generic_of_char_dvd`,
  `not_dynatomicPoly_dvd_sub_one_generic_of_not_char_dvd`,
  `not_dynatomicPoly_dvd_sub_one_generic`).

## Source & Attribution

- **Title**: *Dynatomic polynomials, necklace operators, and universal relations for dynamical units*
- **Author(s)**: John R. Doyle, Paul Fili, Trevor Hyde
- **Copyright**: Copyright © 2021 John R. Doyle, Paul Fili, Trevor Hyde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.09333 (`arXiv:2108.09333v1`); New York J. Math. 28 (2022) 534-556
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Reference source: John R. Doyle, Paul Fili, and Trevor Hyde, *Dynatomic polynomials, necklace
operators, and universal relations for dynamical units*, `arXiv:2108.09333v1`
(`Dynatomic_factors_from_necklace_operators__2_.tex`).

1. **Proposition 3.4 (``, lines 703–719)**:
   - *Source statement*: For a polynomial $f(x) \in K[x]$ with fixed point $\alpha \in \overline{K}$,
     multiplier $\lambda := f'(\alpha)$, and $d \ge 2$, the second part asserts that if
     (1) $\lambda$ is a primitive $n$th root of unity, (2) $n$ is coprime to $d$, and
     (3) $x^n - 1$ divides $M_d(x)$, then $\Phi_{f,d}(\alpha) = 1$.
   - *Issue*: When $n = 1$ (so $\lambda = 1$ is a primitive $1$st root of unity), $\gcd(1, d) = 1$
     and $x^1 - 1 \mid M_d(x)$ hold for every $d \ge 2$, yet over $\mathbb{Q}$ (and whenever
     $\mathrm{char}(K) \nmid p - 1$ or $\mathrm{char}(K) = p$)
     $\Phi_{f,d}(\alpha) = \Phi_d(1) = p \ne 1$ whenever $d = p^k$ is a prime power.
   - *Counterexample & repair*: Formalized in
     `Papers.arxiv_2108_09333.counterexample_prop_dynatomic_cyclotomic_n_eq_one`
     (`Papers/arxiv_2108_09333/DynamicalUnits.lean`) for $f(x) = x^2 - x + 1 \in \mathbb{Q}[x]$,
     $\alpha = 1$, $n = 1$, and $d = 2$, where $f(1) = 1$, $f'(1) = 1$, $\gcd(1, 2) = 1$, and
     $(x - 1) \mid M_2(x)$, while $\Phi_{f,2}(1) = 2 \ne 1$. Adding the hypothesis $n \ge 2$
     restores the conclusion (`Papers.arxiv_2108_09333.eval_dynatomicPoly_fixedPoint_eq_one`).

2. **Section 2.5 (lines 585–591)**:
   - *Source claim*: States that a polynomial $f(x) \in R[x]$ gives $R[x]$ the structure of a
     $\mathbb{Z}\{f\}$-composition algebra (Definition 2.17) via $(g \circ \alpha)(x) = g(\alpha(f(x)))$,
     extending $g(x) \circ [f^k] = g(f^k(x))$ linearly and multiplicatively in $\alpha \in \mathbb{Z}\{f\}$.
   - *Issue & repair*: Because evaluation on the second argument satisfies
     $r \circ (\alpha \cdot \beta) = (r \circ \alpha) \cdot (r \circ \beta)$ (making
     $(2r) \circ [1]^2 = (2r)^2 = 4r^2$), whereas composition in $\mathbb{Z}\{f\}$ substitutes
     into the generators $[s]$ without squaring integer coefficients ($([1] + [1]) \circ [1]^2 = 2[1]^2$),
     unrestricted mixed associativity $r \circ (\alpha \circ \beta) = (r \circ \alpha) \circ \beta$
     (Definition 2.17(1)) fails whenever $2 r^2 \ne 0$: for $r = x$, $\alpha = [1] + [1]$, and
     $\beta = [1]^2$, $x \circ (\alpha \circ \beta) = 2x^2 \ne 4x^2 = (x \circ \alpha) \circ \beta$.
     Formalized in `Papers.arxiv_2108_09333.no_compositionAlgebra_freeCompositionRing_ratPoly`
     (`Papers/arxiv_2108_09333/MainTheorem.lean`). Mixed associativity holds when the outer
     factor is a generator $[f^k]$ (`Papers.arxiv_2108_09333.polyComp_comp_gen`), which is all
     that is needed for Lemma 2.21 (`Papers.arxiv_2108_09333.polyComp_congr_of_quotCompEq`) and
     all downstream results.

3. **Theorem 1.4 (``, lines 250–256) & Theorem 3.12 (``, lines 917–923)**:
   - *Source statement*: For integers $d, n \ge 1$, asserts that $x^n - 1$ divides $M_d(x)$ in
     $\mathbb{Q}[x]$ if and only if $\widehat{\mathcal{U}}_n \subseteq \bigcup_{p \mid d,\, p \nmid n} \mathcal{H}_p$.
   - *Issue*: In the proof (lines 945–949), writing $\tilde{d}$ for the largest divisor of $d$
     coprime to $n$, the $e = 1$ coefficient in
     $S_d(x) = \sum_{e \mid d/\tilde{d}} \mu(d/(\tilde{d}e)) S_{\tilde{d}}(x^e)$ is
     $\mu(d/\tilde{d})$, which equals $0$ rather than $\pm 1$ whenever some prime $p$ divides
     both $\mathrm{cocore}(d)$ (i.e., $p^2 \mid d$) and $n$.
   - *Counterexample & repair*: Formalized in
     `Papers.arxiv_2108_09333.not_X_pow_sub_one_dvd_necklacePoly_iff_unconditional`
     (`Papers/arxiv_2108_09333/CyclotomicNecklace.lean`) at $(d, n) = (4, 2)$, where
     $M_4(x) = \frac{1}{4}(x^4 - x^2)$ is divisible by $x^2 - 1$ while
     $\{p \mid 4 : p \nmid 2\} = \emptyset$ has empty hyperplane union. Adding the coprimality
     hypothesis $\gcd(\mathrm{cocore}(d), n) = 1$ (equivalently $d/\tilde{d}$ is squarefree)
     restores the equivalence (`Papers.arxiv_2108_09333.X_pow_sub_one_dvd_necklacePoly_iff` and
     `Papers.arxiv_2108_09333.X_pow_sub_one_dvd_necklacePoly_iff_subset_iUnion`), whereas the
     backward implication holds unconditionally
     (`Papers.arxiv_2108_09333.X_pow_sub_one_dvd_necklacePoly_of_forall_char`).
