# Dual exponential polynomials and a problem of Ozawa (`arXiv:2101.12473`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dual exponential polynomials and a problem of Ozawa*
- **Author(s)**: Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.12473 (`arXiv:2101.12473v1`); DOI: https://doi.org/10.1017/prm.2021.29
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, constructions, examples, intermediate equations, lemmas, propositions, theorems, and remarks in the compiled LaTeX source (`main.tex`) are formalized inside `namespace Papers.arxiv_2101_12473` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no external axiomatized pillars.

Eight minor discrepancies found in the compiled LaTeX statements are formally documented in [Formalization Notes](#formalization-notes), each paired with a Lean 4 counterexample or disproof theorem under standard Lean axioms together with the sharp repaired statement (no downstream results are omitted). The two open questions posed in Sections 3 and 4 (Open Problem 1 and Open Problem 2) remain stated as open questions in the paper; all fragility examples accompanying them are formalized in full.

## Module Architecture

### Paper Formalization (`Papers.arxiv_2101_12473`)

Exported via [`Papers/arxiv_2101_12473.lean`](Papers/arxiv_2101_12473/):

| Module | Sections & Main Formalized Content |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2101_12473/Defs.lean) | Core ODE predicate `IsSecondOrderLinearODESolution`, linearity and affine rescaling, Frei coefficients `freiCoeff` and solutions `freiSolution`, common factors `IsExpCommonFactor`, ray segment circumference `convexHullCircumference_of_subset_ray_segment`, quotient frequency identity `W_{f'/f} = W_f`, and sharp characterization/counterexample for `W_{f/f'} = W_{f'}`. |
| [`IntroExamples.lean`](Papers/arxiv_2101_12473/IntroExamples.lean) | Section 1 Frei substitution, recurrence/uniqueness (`freiCoeff_eq_of_isSecondOrderLinearODESolution`), `α = -1` companion (`frei_alpha_neg_one_companion`), Example 1.1, Example 1.2 (counterexample + repair), Example 1.3, intro single-term characterization (counterexample + repair), order-2 dual example, explicit order-1 primitives (`hasDerivAt_expMonomialPrimitive_split`), non-exponential-polynomial `erf` and `exp(-z^q)` (`q ≥ 2`) primitives (`exists_erf_primitive_not_isExpPoly`, `exists_cexp_neg_pow_primitive_not_isExpPoly`), ray subalgebra units, and Example 1.5 characteristic asymptotics. |
| [`InfiniteOrder.lean`](Papers/arxiv_2101_12473/InfiniteOrder.lean) | Example 1.7: unperturbed ODE coefficients and infinite-order solution `infiniteOrderF₁`, disproofs of the printed reduction-of-order integrand (`infiniteOrder_printed_integrand_erratum`) and printed first-order ODE (`infiniteOrder_firstOrder_ode_and_printed_erratum`), true first-order equation, linearly independent infinite-order companion (`exists_infiniteOrder_companion`), proof that all nontrivial solutions have infinite order (`infiniteOrder_all_nontrivial_solutions`), perturbed equation Eq. (1.9), and logarithmic-derivative comparison (`infiniteOrderF₁_logDeriv_isExpPoly`, `perturbedF₂_logDeriv_props`). |
| [`Commensurability.lean`](Papers/arxiv_2101_12473/Commensurability.lean) | Section 2 commensurability examples (`commensurableExampleF`, `commensurableExampleG`), rational frequency ratios (`exists_pos_rat_div_of_hasCommensurableExpFreqs`, `exists_ne_zero_rat_div_of_areStronglyDualExpPoly`), order-1 constant-multiplier factorization and zero-line confinement (`exists_prod_cexp_sub_of_order_one_const_multipliers`), `ℚ`-linear dependence vs commensurability (`ratDepCounterexample`), strong-duality examples (`strongDualExampleF/G`, `strongDualCounterexampleH`), and Section 2 product-commensurability counterexamples (`strongDual_product_erratum_order_one`, `strongDual_product_erratum_order_two`) and sharp general repair (`strongDual_sum_pow_and_product_commensurable`). |
| [`Duality.lean`](Papers/arxiv_2101_12473/Duality.lean) | Section 3 Theorem 3.1: order equality `exactExpOrder f = exactExpOrder A`, duality `AreDualExpPoly f A`, nonzero constant base multiplier of `f`, order bound `B ∈ Exp_{q-1}` (`nevanlinnaOrder B ≤ q - 1`), extremal frequency/multiplier equations (`exists_extremal_expFreq_equations_of_secondOrderODE`), single-frequency propagation, order-drop reduction for `A * deriv f`, and commensurability equivalence + strong duality (`hasCommensurableExpFreqs_iff_and_stronglyDual_of_secondOrderODE`, `dual_and_stronglyDual_of_secondOrderODE`). |
| [`SingleTerm.lean`](Papers/arxiv_2101_12473/SingleTerm.lean) | Frei `A * f'` order remark (`exactExpOrder_cexp_neg_mul_deriv_freiSolution`), Theorem 3.2 repaired with `1 ≤ exactExpOrder A` (`order_one_and_forms_of_singleTerm_secondOrderODE`) alongside two polynomial-`A` counterexamples, Theorem 1.6 (`dual_of_secondOrderODE_nevanlinnaOrder_lt`, `order_one_of_secondOrderODE_nevanlinnaOrder_mul_deriv_lt`) and Frei `m = 1` specialization, Proposition 3.3, Section 3 Remark(a) simple zeros of `F_m`, Open Problem 1 fragility equations (Eq. (3.14)), and joint non-vacuity witness (`joint_nonvacuity_singleTerm_duality_theoremA_prop33`). |
| [`SectorAsymptotics.lean`](Papers/arxiv_2101_12473/SectorAsymptotics.lean) | Section 3 Remark(b) (`remark_3_4_b_sector_dichotomy_and_poly`: `2q` open sectors of width `π / q` with alternating blowup and decay) and Section 2 strong-duality power expansions and product/derivative commensurability applied to Theorem 3.1 (`strongDual_ode_sum_pow_and_product_commensurable`). |
| [`HigherOrder.lean`](Papers/arxiv_2101_12473/HigherOrder.lean) | Section 4 higher-order examples: Example 4.1 (Eq. (4.1), including the printed auxiliary-identity counterexample and repair), Example 4.2, Open Problem 2 third-order fragility equation (`orderThreeExample_fragility_eq`), Lemma 4.3 (identities `tohgeExpOne_mul_iteratedDeriv_eq_sum` and `tohgeExpOne_iteratedDeriv_succ_eq_sum`, diagonal formula `tohgeP_diag_eq`, central odd-row vanishing `tohgeP_central_eq_zero` / `tohgeP_one_one_eq_zero`, complete nonvanishing criterion `tohgeP_ne_zero_iff`, `tohgeP_diag_ne_zero_iff`, `tohgeP_zero_ne_zero`, `tohgeQ_ne_zero`), and Example 4.4 `(q + 1)`-st order ODE family (`tohgeExpOne_family_ode`). |
| [`MultipleDuality.lean`](Papers/arxiv_2101_12473/MultipleDuality.lean) | Section 5: simultaneous duality for `exp(-z)` (`cexp_neg_simultaneous_duality`), `exp z` ODE characterization (`isSecondOrderLinearODESolution_cexp_iff`) and non-dual instances, Gundersen's `exp(z^q)` family (`gundersenExpPow_ode`), Example 5.1 (`(exp z + exp(-z)) exp(z^q)` and `exp(2z) + 1` duality classification for `H(z) = exp(n z)` and `H(z) = exp(i z)`), logarithmic derivative identities (`mul_cexp_pow_logDeriv_identities`), and the Airy obstruction (`airy_mul_cexp_pow_ode_iff_poly`). |

### Reusable Complex Exponential-Polynomial Foundation (`PaperLib.Analysis.Complex.ExpPoly.*`)

Paper-independent theory added in `PaperLib/Analysis/Complex/ExpPoly/` (all verified under standard Lean axioms):

- `PaperLib.Analysis.Complex.ExpPoly.Basic` — `Complex.IsExpPolyOfOrderLe`, `Complex.IsExpPoly`, `Complex.expPolySubalgebra`, `Complex.expMonomialPrimitive`, entirety, affine closure, growth bounds, and zero-free exponential factorization.
- `PaperLib.Analysis.Complex.ExpPoly.LinearIndep` — Borel–Nevanlinna linear independence of distinct-exponent exponential sums and non-exponential-polynomiality criteria (`erf` integrand and `exp(Q)` derivatives).
- `PaperLib.Analysis.Complex.ExpPoly.NormalForm` — canonical normalized representation `Complex.expPolyCanonRepr`, `Complex.exactExpOrder`, `Complex.expFreqSet`, `Complex.expMultiplier`, `Complex.conjExpFreqSet`, and `Complex.conjExpFreqSetZero`.
- `PaperLib.Analysis.Complex.ExpPoly.Differential` — normalized multiplier formulas under `deriv`, `iteratedDeriv`, `expMultiplier q (deriv f) w`, and order preservation under differentiation.
- `PaperLib.Analysis.Complex.ExpPoly.Circumference` — `Complex.convexHullCircumference` and convex-hull perimeter calculus on planar finite sets.
- `PaperLib.Analysis.Complex.ExpPoly.Classes` — `Complex.IsSimpleExpPoly`, `Complex.AreDualExpPoly`, `Complex.HasCommensurableExpFreqs`, `Complex.AreStronglyDualExpPoly`, polynomial-in-exponential expansions, product commensurability, and the ray differential subalgebra `Complex.expRaySubalgebra`.
- `PaperLib.Analysis.Complex.ExpPoly.RayAsymptotics` — sector blowup/decay estimates, finite tie sets, and simultaneous ray asymptotics for lists of exponential polynomials.
- `PaperLib.Analysis.Complex.ExpPoly.SteinmetzCircle` — `Complex.expSupportFun`, circle-average bounds, and Steinmetz's $L^1$ circle asymptotic.
- `PaperLib.Analysis.Complex.ExpPoly.ValueDistribution` — Nevanlinna proximity/characteristic/zero-counting asymptotics via `convexHullCircumference`, exact equality `nevanlinnaOrder f = exactExpOrder f`, logarithmic derivative bound, and Steinmetz's duality extraction criterion.

## Source-to-Lean Theorem Index

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2101_12473` |
| :--- | :--- |
| Section 1, Frei Eq. (1.1)–(1.2) (`L107–L127`) | `freiCoeff`, `freiSolution`, `isSecondOrderLinearODESolution_freiSolution`, `frei_ode_eval_iff`, `freiCoeff_eq_of_isSecondOrderLinearODESolution`, `eq_freiSolution_of_isSecondOrderLinearODESolution`, `frei_alpha_neg_one_companion` |
| Example 1.1 (`L145–L151`) | `ozawaExample_isSecondOrderLinearODESolution` |
| Example 1.2 (`L153–L158`) | `example_1_2_printed_counterexample`, `example_1_2_repaired` |
| Example 1.3 (`L160–L171`) | `example_1_3` |
| Section 1, intro single-term ODE (`L173–L179`) | `intro_oneTerm_printed_counterexample`, `intro_oneTerm_isSecondOrderLinearODESolution_iff` |
| Section 1, Definition 1.4, order-2 dual example & primitives (`L197–L238`) | `example_order_two_dual`, `hasDerivAt_expMonomialPrimitive_split`, `exists_erf_primitive_not_isExpPoly`, `exists_cexp_neg_pow_primitive_not_isExpPoly`, `exp_cexp_mem_expRaySubalgebra_unit` |
| Example 1.5 (`L240–L244`) | `example_1_5_characteristics`, `example_1_5_duality_and_circumferences` |
| Theorem 1.6 (`L255–L276`) | `dual_of_secondOrderODE_nevanlinnaOrder_lt`, `order_one_of_secondOrderODE_nevanlinnaOrder_mul_deriv_lt`, `freiSolution_one_eq_theoremA_specialization` |
| Example 1.7 (`L281–L317`, Eq. (1.8)–(1.9)) | `infiniteOrder_unperturbed_coeffs_props`, `infiniteOrderF₁_props`, `infiniteOrder_printed_integrand_erratum`, `infiniteOrder_firstOrder_ode_and_printed_erratum`, `exists_infiniteOrder_companion`, `infiniteOrder_all_nontrivial_solutions`, `perturbedF₂_props`, `infiniteOrderF₁_logDeriv_isExpPoly`, `perturbedF₂_logDeriv_props` |
| Section 2, Definitions 2.1–2.3, examples & products (Eq. (2.1)–(2.3), `L341–L440`) | `IsExpCommonFactor`, `hasCommensurableExpFreqs_iff_exists_isExpCommonFactor`, `isExpCommonFactor_commensurableExampleF_pi_and_half_pi`, `isExpCommonFactor_commensurableExampleG_I_and_two_I`, `exists_prod_cexp_sub_of_order_one_const_multipliers`, `not_hasCommensurableExpFreqs_ratDepCounterexample`, `areStronglyDualExpPoly_strongDualExample`, `not_areStronglyDualExpPoly_strongDualCounterexample`, `strongDual_product_erratum_order_one`, `strongDual_product_erratum_order_two`, `strongDual_sum_pow_and_product_commensurable`, `conjExpFreqSet_deriv_union_self`, `conjExpFreqSet_union_deriv_eq_iff`, `conjExpFreqSet_one_add_cexp_union_deriv_ne` |
| Theorem 3.1 (`L457–L598`) | `exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE`, `exists_extremal_expFreq_equations_of_secondOrderODE`, `expFreqSet_coeff_eq_neg_singleton_of_singleton`, `expMultiplier_zero_and_singleton_of_order_mul_deriv_lt`, `hasCommensurableExpFreqs_iff_and_stronglyDual_of_secondOrderODE`, `dual_and_stronglyDual_of_secondOrderODE`, `strongDual_ode_sum_pow_and_product_commensurable` |
| Section 3, Frei `A f'` remark (`L604–L609`) | `cexp_neg_mul_deriv_freiSolution`, `exactExpOrder_cexp_neg_mul_deriv_freiSolution`, `nevanlinnaOrder_cexp_neg_mul_deriv_freiSolution` |
| Theorem 3.2 (`L615–L667`) | `oneTerm_erratum_counterexample_order_two`, `oneTerm_erratum_counterexample_zero_coeff`, `order_one_and_forms_of_singleTerm_secondOrderODE` |
| Proposition 3.3 (`L676–L718`) | `expMultiplier_zero_isPolynomial_iff_isPolynomial_of_secondOrderODE`, `order_one_and_const_of_const_expMultipliers_of_secondOrderODE` |
| Section 3 Remark (a)–(b) (`L722–L734`) | `simple_zeros_maximal_expMultiplier_of_secondOrderODE`, `remark_3_4_b_sector_dichotomy_and_poly` |
| Open Problem 1 fragility (Eq. (3.14), `L743–L755`) | `fragility_meromorphic_ode_solution`, `differentiable_fragilityCoeffOne`, `differentiable_fragilityCoeffTwo`, `isSecondOrderLinearODESolution_fragility_one`, `isSecondOrderLinearODESolution_fragility_two` |
| Example 4.1 (Eq. (4.1), `L773–L793`) | `orderTwoExample_third_order_eq_one`, `orderTwoExample_third_order_eq_two`, `areDualExpPoly_orderTwoExample_coeffs`, `orderTwoExample_aux_identities`, `orderTwoExample_printed_aux_ne_zero` |
| Example 4.2 (`L795–L814`) | `orderThreeExample_fourth_order_eqs`, `areDualExpPoly_orderThreeExample_coeffs`, `orderThreeExample_aux_identities` |
| Open Problem 2 fragility (`L826–L830`) | `differentiable_fragilityOrderThreeCoeff`, `orderThreeExample_fragility_eq` |
| Lemma 4.3 (`L835–L890`) & Example 4.4 (`L892–L905`) | `tohgeExpOne_mul_iteratedDeriv_eq_sum`, `tohgeExpOne_iteratedDeriv_succ_eq_sum`, `tohgeP_diag_eq`, `tohgeP_central_eq_zero`, `tohgeP_one_one_eq_zero`, `tohgeP_ne_zero_iff`, `tohgeP_diag_ne_zero_iff`, `tohgeP_zero_ne_zero`, `tohgeQ_ne_zero`, `tohgeExpOne_family_ode` |
| Section 5 & Example 5.1 (`L918–L967`) | `cexp_neg_simultaneous_duality`, `isSecondOrderLinearODESolution_cexp_iff`, `cexp_ode_nondual_examples`, `gundersenExpPow_ode`, `coshMulExpPow_ode`, `expTwoAddOne_duality_int`, `expTwoAddOne_duality_cexp_I`, `mul_cexp_pow_logDeriv_identities`, `airy_mul_cexp_pow_ode_iff_poly` |

## Formalization Notes

During the formalization of Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, and Zhi-Tao Wen, *Dual exponential polynomials and a problem of Ozawa* (`arXiv:2101.12473`, DOI `10.1017/prm.2021.29`, compiled source `main.tex`), eight minor discrepancies were identified between literal compiled formulas/hypotheses and what holds in complex analysis. All counterexamples, disproofs, and sharp repairs below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2101_12473`.

---

### 1. Example 1.2 (`main.tex:154`) — Parenthesization Typo in `f(z)`

- **Printed statement (`main.tex:154–157`)**:
  > The function $f(z) = 1 + (1 - 3c)\bigl(e^z + (1 - \tfrac{3}{4}c)\bigr)e^{2z}$, $c \in \mathbb{C}\setminus\{\tfrac{1}{3},\tfrac{4}{3}\}$, solves $f'' + (-\tfrac{5}{3} - c + \tfrac{2}{3}e^{-z})f' + (2c - \tfrac{2}{3})f = 0$.
- **Discrepancy**: Distributing $e^{2z}$ in the printed expression yields $1 + (1 - 3c)(1 - \tfrac{3}{4}c)e^{2z} + (1 - 3c)e^{3z}$, which fails the differential equation for every $c \neq \tfrac{1}{3}$ (for example, at $c = 0$ and $z = 0$, the ODE left-hand side evaluates to $6 \neq 0$). Compare Eq. (1.9) at `main.tex:311`, which prints the intended formula without the extra outer factor of $e^{2z}$ on $e^z$.
- **Lean disproof & repair ([`IntroExamples.lean`](Papers/arxiv_2101_12473/IntroExamples.lean))**:
  - Disproof: `Papers.arxiv_2101_12473.example_1_2_printed_counterexample`
  - Sharp repair: `Papers.arxiv_2101_12473.example_1_2_repaired` proves that $f(z) = 1 + (1 - 3c)e^z + (1 - 3c)(1 - \tfrac{3}{4}c)e^{2z}$ solves the ODE for all $c \in \mathbb{C}$ and satisfies all claimed order, frequency, commensurability, and strong-duality properties for $c \in \mathbb{C}\setminus\{\tfrac{1}{3},\tfrac{4}{3}\}$.

---

### 2. Section 1 Single-Term Polynomial Characterization (`main.tex:175–179`) — Missing `-w` Term in `P₁(z)`

- **Printed statement (`main.tex:175–179`)**:
  > $f(z) = 1 + b e^{wz}$ solves $f'' + \{P_1(z) + P_2(z)e^{-wz}\}f' - P(z)f = 0$ for $P, P_1, P_2 \in \mathbb{C}[z]$ if and only if $P_1(z) = \frac{1}{w}P(z)$ and $P_2(z) = \frac{1}{bw}P(z)$.
- **Discrepancy**: Differentiating gives $f'' = bw^2 e^{wz}$ and $f' = bw e^{wz}$, so the $e^{wz}$ coefficient in the ODE is $bw^2 + bw P_1(z) - b P(z) = 0$. Hence (for $b, w \neq 0$) the exact equivalence requires $P_1(z) = \frac{1}{w}P(z) - w$ rather than $\frac{1}{w}P(z)$ (cf. Theorem 3.2 at `main.tex:620`, which correctly includes $-w$). For $b = w = 1$ and $P = P_1 = P_2 = 1$, the printed relations hold yet $f'' + (1 + e^{-z})f' - f = e^z \not\equiv 0$.
- **Lean disproof & repair ([`IntroExamples.lean`](Papers/arxiv_2101_12473/IntroExamples.lean))**:
  - Disproof: `Papers.arxiv_2101_12473.intro_oneTerm_printed_counterexample`
  - Sharp repair: `Papers.arxiv_2101_12473.intro_oneTerm_isSecondOrderLinearODESolution_iff`

---

### 3. Example 1.7 (`main.tex:292, 301–302`) — Reduction-of-Order Integrand and First-Order ODE Signs

- **Printed statements (`main.tex:290–293`, `301–302`)**:
  1. `main.tex:292` expands $g(z) = f(z)\int^z \frac{e^{-\zeta}}{f(\zeta)}\,d\zeta$ for $f(z) = \exp\bigl\{\frac{2}{3}e^{-z} + (\frac{8}{3} - n)z\bigr\}$ with integrand $\exp\bigl\{\frac{2}{3}e^{-\zeta} + (\frac{5}{3} - n)\zeta\bigr\}$.
  2. `main.tex:301–302` states that $g$ solves $g'(z) + \bigl\{-\frac{2}{3}e^{-z} + (\frac{8}{3} - n)\bigr\}g(z) = \exp\bigl\{\frac{4}{3}e^{-z} + (\frac{13}{3} - 2n)z\bigr\}$.
- **Discrepancy**: Since $1/f(\zeta) = \exp\bigl\{-\frac{2}{3}e^{-\zeta} - (\frac{8}{3} - n)\zeta\bigr\}$, the true reduction-of-order integrand $e^{-\zeta}/f(\zeta)$ is $\exp\bigl\{-\frac{2}{3}e^{-\zeta} + (-\frac{11}{3} + n)\zeta\bigr\}$ (the printed exponent has negated signs on $\frac{2}{3}e^{-\zeta}$ and $\frac{8}{3}-n$). Using the printed integrand yields functions failing the second-order ODE at $z = \pi i$ for every primitive. Differentiating $g(z)/f(z) = \int^z e^{-\zeta}/f(\zeta)\,d\zeta$ directly gives the true first-order ODE
  $$g'(z) + \Bigl\{\frac{2}{3}e^{-z} - \Bigl(\frac{8}{3} - n\Bigr)\Bigr\}g(z) = e^{-z},$$
  whereas no differentiable solution of this true equation satisfies the printed first-order equation.
- **Lean disproofs & true constructions ([`InfiniteOrder.lean`](Papers/arxiv_2101_12473/InfiniteOrder.lean))**:
  - Integrand disproof: `Papers.arxiv_2101_12473.infiniteOrder_printed_integrand_erratum`
  - True first-order reduction & printed ODE disproof: `Papers.arxiv_2101_12473.infiniteOrder_firstOrder_ode_and_printed_erratum`
  - Corrected companion & all-solutions infinite-order proof: `Papers.arxiv_2101_12473.exists_infiniteOrder_companion`, `Papers.arxiv_2101_12473.infiniteOrder_all_nontrivial_solutions`

---

### 4. Section 2 Strong-Duality Product Commensurability (`main.tex:392–393`) — Order Drop into `Exp_{q-1}`

- **Printed statement (`main.tex:392–393`)**:
  > For strongly dual exponential polynomials $f$ and $g$ (with common factor $w$ and degree-$0$ multipliers $F_0, G_0$), the product $(f(z) - F_0(z))(g(z) - G_0(z))$ is a commensurable exponential polynomial with either $w$ or $-w$ as a common factor; when $F_0$ and $G_0$ are constant, each derivative product $f^{(k)}(z)g^{(\ell)}(z)$ ($k, \ell \in \mathbb{N}$) is commensurable with the same common factor.
- **Discrepancy**: When all leading-order frequencies of $f - F_0$ and $g - G_0$ (or $f^{(k)}$ and $g^{(\ell)}$) cancel in the product, the product drops into $\mathrm{Exp}_{q-1}$ and the unconditional claim fails:
  1. At order $q = 1$, $f(z) = 1 + e^z$ and $g(z) = e^{-z}$ are strongly dual with common factor $w = 1$ and constant $F_0 = 1, G_0 = 0$, yet $(f - F_0)(g - G_0) \equiv 1$ and $f^{(k)}g^{(\ell)} \equiv (-1)^\ell$ ($k, \ell \ge 1$) lie in $\mathrm{Exp}_0$ and are not commensurable.
  2. At order $q = 2$, $f_1(z) = (e^z + e^{iz})e^{z^2}$ and $g(z) = e^{-z^2}$ are strongly dual with $F_0 = G_0 = 0$ and common factor $w = 1$, yet $(f_1 - F_0)(g - G_0) = e^z + e^{iz}$ has non-collinear frequencies $\{1, i\}$ and is not even simple. Similarly, $f_2(z) = e^{iz}e^{z^2}$ and $g(z) = e^{-z^2}$ give $(f_2 - F_0)(g - G_0) = e^{iz}$, which has neither $1$ nor $-1$ as a common factor.
  Adding the minimal hypothesis that the product does not lie in $\mathrm{Exp}_{q-1}$ restores both conclusions with a single shared common factor $w_1 \in \{w, -w\}$.
- **Lean disproofs & repair ([`Commensurability.lean`](Papers/arxiv_2101_12473/Commensurability.lean), [`SectorAsymptotics.lean`](Papers/arxiv_2101_12473/SectorAsymptotics.lean))**:
  - Order-1 counterexample: `Papers.arxiv_2101_12473.strongDual_product_erratum_order_one`
  - Order-2 counterexamples (non-simple and wrong common factor): `Papers.arxiv_2101_12473.strongDual_product_erratum_order_two`
  - Sharp general Section 2 repair: `Papers.arxiv_2101_12473.strongDual_sum_pow_and_product_commensurable` (and ODE application `Papers.arxiv_2101_12473.strongDual_ode_sum_pow_and_product_commensurable`)

---

### 5. Section 2 Quotient Conjugate-Frequency Remark (`main.tex:439`) — `W_{f/f'} = W_{f'}` Requires Excluding Nonzero Constant `F₀`

- **Printed statement (`main.tex:439`)**:
  > We also point out that $W_{f/f'} = W_{f'}$.
- **Discrepancy**: For a normalized exponential polynomial $f(z) = F_0(z) + \sum_{j=1}^m F_j(z)e^{w_j z^q}$, the quotient conjugate-frequency set $W_{f/f'} = W_f \cup W_{f'}$ agrees with $W_{f'}$ if and only if $F_0 \equiv 0$ or $F_0' \not\equiv 0$. When $F_0$ is a nonzero constant (which is specifically the case arising in Theorem 3.1), $0 \in W_f$ while $0 \notin W_{f'}$. For example, $f(z) = 1 + e^z$ has $W_{f/f'} = \{0, 1\} \neq \{1\} = W_{f'}$ (and convex-hull circumferences $2 \neq 0$). (In Theorem 3.1 itself, the case $1 \le \rho(f) \le \rho(A) - 1$ only requires $m(r, f/f') = O(r^{\rho(f)})$, which holds regardless of whether $W_{f/f'} = W_{f'}$.)
- **Lean disproof & sharp characterization ([`Defs.lean`](Papers/arxiv_2101_12473/Defs.lean))**:
  - Counterexample: `Papers.arxiv_2101_12473.conjExpFreqSet_one_add_cexp_union_deriv_ne`
  - Sharp characterization: `Papers.arxiv_2101_12473.conjExpFreqSet_union_deriv_eq_iff`

---

### 6. Theorem 3.2 (`main.tex:615–622`) — Omitted Transcendence Hypothesis on `A(z)`

- **Printed statement (`main.tex:616–617`)**:
  > Suppose that $f(z) = F_0(z) + F_1(z)e^{wz^q}$ is a solution of Eq. (1.3), where $A(z)$ is an exponential polynomial and $B(z)$ is an entire function satisfying $T(r, B) = o(T(r, A))$.
- **Discrepancy**: The proof invokes Theorem 3.1, which requires both $f$ and $A$ to be *transcendental* exponential polynomials ($1 \le \mathrm{exactExpOrder}\, A$). Without assuming $A$ is transcendental, polynomial $A(z)$ and constant $B(z)$ can still satisfy $T(r, B) = o(T(r, A))$:
  1. $f(z) = e^{z^2}$ solves $f'' - 2zf' - 2f = 0$ with $T(r, -2) = O(1) = o(\log(2r)) = o(T(r, -2z))$, contradicting $q = 1$.
  2. $f(z) = 1 + e^{2z}$ solves $f'' - 2f' + 0\cdot f = 0$ with $T(r, 0) = o(T(r, -2))$, contradicting the nonzero polynomial $P(z)$ in $B(z) = -\frac{wb}{c}P(z)$.
- **Lean disproofs & repair ([`SingleTerm.lean`](Papers/arxiv_2101_12473/SingleTerm.lean))**:
  - Counterexamples: `Papers.arxiv_2101_12473.oneTerm_erratum_counterexample_order_two`, `Papers.arxiv_2101_12473.oneTerm_erratum_counterexample_zero_coeff`
  - Sharp repair (adding `1 ≤ exactExpOrder A`): `Papers.arxiv_2101_12473.order_one_and_forms_of_singleTerm_secondOrderODE`

---

### 7. Example 4.1 Auxiliary Identity (`main.tex:789`) — Missing Prime on `f''`

- **Printed statement (`main.tex:789`)**:
  > $f'''(z) - 2z f'(z) - 4f'(z) = 0$ for $f(z) = e^{z^2} + 1$.
- **Discrepancy**: Evaluating at $z = 1$ gives $f'''(1) - 2f'(1) - 4f'(1) = 8e \neq 0$. Dividing the immediately preceding relation $zf''(z) = (2z^2 + 1)f'(z)$ by $z$ and differentiating shows the intended identity is $f'''(z) - 2z f''(z) - 4f'(z) = 0$.
- **Lean disproof & repair ([`HigherOrder.lean`](Papers/arxiv_2101_12473/HigherOrder.lean))**:
  - Counterexample at $z = 1$: `Papers.arxiv_2101_12473.orderTwoExample_printed_aux_ne_zero`
  - Repaired auxiliary identities: `Papers.arxiv_2101_12473.orderTwoExample_aux_identities`

---

### 8. Lemma 4.3 (`main.tex:844`) — Central Odd-Row Polynomials `P_{2m+1, m+1}(z) ≡ 0`

- **Printed statement (`main.tex:844`)**:
  > where the $P_{j,k}(z)$ and $Q_\ell(z)$ are non-zero polynomials satisfying (a) and (b).
- **Discrepancy**: Writing $M(z) = q z^{q-1}$ and $D(A) = A' + M A$, induction on the recurrence shows $P_{j,k} = a(j, k)\, D^{j-k}(M)$ with integer coefficients $a(j, k)$ satisfying $a(j, j + 1 - k) = -a(j, k)$ for $1 \le k \le j$ and $a(j, k) > 0$ for $0 \le 2k < j + 1$. Consequently, **every** central odd-row polynomial vanishes identically: $P_{2m+1, m+1}(z) \equiv 0$ for all $q, m \in \mathbb{N}$ (e.g. $P_{1,1} \equiv 0$, $P_{3,2} \equiv 0$, $P_{5,3} \equiv 0$, …). For $q \ge 1$, the exact nonvanishing criterion is $P_{j,k} \not\equiv 0 \iff k \le j \land \neg(\text{$j$ odd} \land 2k = j + 1)$. Both differential identities (i) and (ii), the recursions (a) and (b), $P_{j,0} \not\equiv 0$ for all $j \ge 0$, $P_{j,j} \not\equiv 0 \iff j \neq 1$, and $Q_\ell \not\equiv 0$ for $1 \le \ell \le q$ hold unconditionally.
- **Lean disproofs & sharp characterization ([`HigherOrder.lean`](Papers/arxiv_2101_12473/HigherOrder.lean))**:
  - Counterexamples: `Papers.arxiv_2101_12473.tohgeP_central_eq_zero` (all $P_{2m+1, m+1} \equiv 0$) and `Papers.arxiv_2101_12473.tohgeP_one_one_eq_zero`
  - Complete nonvanishing characterization & diagonal/column formulas: `Papers.arxiv_2101_12473.tohgeP_ne_zero_iff`, `Papers.arxiv_2101_12473.tohgeP_diag_eq`, `Papers.arxiv_2101_12473.tohgeP_diag_ne_zero_iff`, `Papers.arxiv_2101_12473.tohgeP_zero_ne_zero`, `Papers.arxiv_2101_12473.tohgeQ_ne_zero`
  - Verified identities & Example 4.4: `Papers.arxiv_2101_12473.tohgeExpOne_mul_iteratedDeriv_eq_sum`, `Papers.arxiv_2101_12473.tohgeExpOne_iteratedDeriv_succ_eq_sum`, `Papers.arxiv_2101_12473.tohgeExpOne_family_ode`
