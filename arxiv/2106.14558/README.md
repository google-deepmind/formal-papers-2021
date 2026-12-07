# Diophantine Problems Related to Cyclic Cubic and Quartic Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Szabolcs Tengely and Maciej Ulas, *Diophantine problems related to cyclic cubic and quartic fields*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using only compiled source material from `TUCyclic2021Sub.tex` (strictly preceding `\end{document}`).

## Formalization Notes

The items below document factual discrepancies in compiled statements or arguments of Szabolcs Tengely and Maciej Ulas, *Diophantine problems related to cyclic cubic and quartic fields* (`arXiv:2106.14558`, `TUCyclic2021Sub.tex`), together with the corresponding compiling Lean counterexamples and amended formulations.

### 1. Universal vs. Existential Divisor Quantification in Section 4 (Theorems 4.1, 4.2, and 4.7)

- **Source location**: `TUCyclic2021Sub.tex` lines 673–680 (Theorem 4.1 for $H_d$), lines 763–772 (Theorem 4.2 for $X_T$), and lines 896–907 (Theorem 4.7 for $Q_{a,b}$).
- **Note**: Each of the three divisor theorems quantifies over an arbitrary integer divisor $d_1$ of the right-hand discriminant integer (stating "if $(x,y) \in \mathbb{Z}^2$ is a solution ... and $d_1$ is a divisor of $\dots$, then $\dots$"), rather than asserting the existence of a divisor $d_1$ arising from the specific algebraic factorization in the proof. Because the discriminant typically has multiple divisors, an arbitrary divisor $d_1$ need not match the factor $3x + 3y - d$ (for $H_d$), $8x^2 + 32xy + 8y^2 - 2Tx - 2Ty + T^2/4$ (for $X_T$), or $(32x^2 - 8ax + 64y + a^2)/g$ (for $Q_{a,b}$).
- **Lean counterexamples** (in `Papers/arxiv_2106_14558/DiophantineCurves.lean`):
  - `hessian_universal_d1_counterexample`: for $d = 0 \neq -3$, the integral point $(0, -1) \in H_0(\mathbb{Z})$ and divisor $d_1 = 1 \mid 0^3 + 27$ yield $y = -1 \neq (0 + 1 - 0)/3 = 1/3$ and a strictly negative discriminant $-27 d^2 d_1^2 - 18 d d_1^3 - 3 d_1^4 - 12 (d^3 + 27) d_1 = -327 < 0$.
  - `baladyWash_universal_d1_counterexample`: for $T = 2$ (even, $T \neq \pm 8$), the integral point $(1, -1) \in X_2(\mathbb{Z})$ and divisor $d_1 = 1 \mid -255$ give $(4x + 4y)^2 = 0 \neq 1 + (-255)/1 - 2^2/2 = -256$.
  - `qab_universal_d1_counterexample`: for $(a, b) = (4, 4)$ ($4^4 \neq 1024 \cdot 4$, $g = \gcd(32, 32, 16) = 16$), the integral point $(0, 1) \in Q_{4,4}(\mathbb{Z})$ and divisor $d_1 = 1 \mid -15$ give $64x^2 = 0 \neq 1 \cdot 16 + (-15)\cdot 16/1 - 2\cdot 4^2 = -256$.
- **Amended theorems** (in `Papers/arxiv_2106_14558/DiophantineCurves.lean`):
  - `hessianPoint_exists_divisor` and `hessianPoint_real_formula`
  - `baladyWashPoint_exists_divisor`
  - `qabPoint_exists_divisor`

### 2. Section 3.5 ($S_1(2,4)$ Gröbner-Basis Step)

- **Source location**: `TUCyclic2021Sub.tex` lines 523–537 (Section 3.5, case $\deg f = 2, \deg g = 4$, subcase $i = 1$).
- **Note**: The concluding summary states that no new non-trivial solution exists in degree $(2,4)$, while the proof for $S_1(2,4)$ lists $H_{15}$ and $H_{395}$ from the Gröbner basis $G_1(2,4)$ and asserts that $H_1 = H_{12} = H_{395} = 0$ forces $b_1 = b_2 = b_3 = 0$, after which $H_{15} = 0$ would imply $b_4 = 0$. In fact, $(f(t), g(t)) = (t^2, \frac{1}{2}(t^4 + 2t^2 + 2))$ is an imprimitive degree-$(2,4)$ solution of $f^4 - 4g^2 + 4 \equiv 0 \pmod{fg}$ satisfying $a_2 b_1 - a_0 b_3 = 0$ with $b_4 = 1/2 \neq 0$, $H_{15} = 1/64 \neq 0$, and $H_{395} = 9/8 \neq 0$. (These imprimitive solutions come from composing the degree-$(1,2)$ family with $f$.)
- **Lean counterexample & amended statements** (in `Papers/arxiv_2106_14558/Quartic.lean`):
  - `quartic_24_S1_counterexample` verifies the polynomial solution and evaluates $b_4 = 1/2 \neq 0$, $a_2 b_1 - a_0 b_3 = 0$, $H_{15} \neq 0$, and $H_{395} \neq 0$.
  - `quartic_deg_two_four_classification` classifies all degree-$(2,4)$ solutions as $g = \pm \frac{1}{2}(f^2 \pm 2f + 2)$, and `quartic_deg_two_four_not_primitive` proves that none of them are primitive.

### 3. Section 3.9 (Degree-$(2,8)$ Formula)

- **Source location**: `TUCyclic2021Sub.tex` line 607 (Section 3.9, case $\deg f = 2, \deg g = 8$).
- **Note**: Line 607 writes $g(t) = \pm \frac{1}{2}(f(t)^2 + f(t) + 2)$ instead of $g(t) = \pm \frac{1}{4}(f(t)^4 + 4)$, describing the former as coming from the first solution in equation (11) composed with $f$. For any quadratic $f$, $\pm \frac{1}{2}(f(t)^2 + f(t) + 2)$ has degree $4$ (not $8$) and does not divide $f^4 + 4$.
- **Lean counterexample & amended statements** (in `Papers/arxiv_2106_14558/Quartic.lean`):
  - `quartic_28_formula_counterexample` shows that for $f = X^2$, $g_{\mathrm{claim}} = \frac{1}{2}(f^2 + f + 2)$ has degree $4$, $\pm g_{\mathrm{claim}} \nmid f^4 + 4$, and $g_{\mathrm{claim}}$ is not a quartic congruence solution with $f$, whereas $g_{\mathrm{sol}} = \frac{1}{4}(f^4 + 4)$ has degree $8$ and solves the congruence.
  - `quartic_deg_two_eight_classification` proves that every degree-$(2,8)$ solution satisfies $g = \pm \frac{1}{4}(f^4 + 4)$, and `quartic_deg_two_eight_not_primitive` proves non-primitivity.

### 4. Section 3.10 (Theorem 3.1 Sign Ambiguity Under Affine Equivalence)

- **Source location**: `TUCyclic2021Sub.tex` lines 433 and 616–651 (Theorem 3.1 and its proof, Section 3.10).
- **Note**: Section 3 states that without loss of generality one may assume $a_m > 0$ and $b_n > 0$ because $(\pm f, \pm g)$ is also a solution, and Theorem 3.1 then states that $(4t(t^2 - t + 1), 2t^2 - 2t + 1)$ is the unique solution with $\deg f = 3$ and $\deg g = 2$. Under affine equivalence $t \mapsto ut + v$ alone (preserving the positive leading coefficients $(4, 2)$), there are two distinct affine equivalence classes: `(4t(t^2 - t + 1), 2t^2 - 2t + 1)` and `(4t(t^2 + t + 1), 2t^2 + 2t + 1)`, related by $t \mapsto -t$ together with negating $f$ (the proof itself specifies "Up to the sign and replacement of $t$").
- **Lean counterexample & amended statements** (in `Papers/arxiv_2106_14558/Quartic.lean`):
  - `quartic_32_positive_leading_two_classes` verifies that `(4t(t^2 + t + 1), 2t^2 + 2t + 1)` solves the quartic congruence with degrees $(3,2)$ and positive leading coefficients $(4,2)$, is not affine equivalent to `quarticSol32`, and becomes affine equivalent to `quarticSol32` after negating its first component.
  - `quartic_deg_three_two_classification` establishes uniqueness of `quarticSol32` up to signs $(\pm f, \pm g)$ and affine substitution.

### 5. Minor Typographical Notes

- In Table 3 (`TUCyclic2021Sub.tex` line 988), the caption refers to $Q_{4a,a}$ whereas the surrounding prose (line 944), the table header $x^4 - 4y^2 + 4axy + 4 = 0$ (line 954), and all 80 tabulated integer points correspond to $Q_{4a,4}$ (verified in `table3_all_valid`).
- In Section 4.2 (`TUCyclic2021Sub.tex` lines 913–919), the equation for the second divisor $d_2$ divides by $d_1 g^2$ instead of $d_1 g$, although line 921 cancels correctly back to $d_1 g + (a^4 - 1024b)/(d_1 g) = 64 x^2 + 2a^2$ in the theorem statement (proved cleanly in `qabPoint_exists_divisor`).
- In Section 3.1 (`TUCyclic2021Sub.tex` line 459–464), the sign symmetry $(\pm f, \pm g)$ also allows $g$ to have negative leading coefficient unless normalized by sign, which is reflected explicitly in `quartic_deg_one_classification` via sign factors $s_f, s_g \in \{1, -1\}$.

## Source & Attribution

- **Title**: *Diophantine problems related to cyclic cubic and quartic fields*
- **Author(s)**: Szabolcs Tengely, Maciej Ulas
- **Copyright**: Copyright © 2021 Szabolcs Tengely, Maciej Ulas (arXiv:2106.14558v1 preprint, 2021; published in *Journal of Number Theory*, 2022; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14558v1 (`arXiv:2106.14558v1`); DOI: https://doi.org/10.1016/j.jnt.2022.01.003; *Journal of Number Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the LaTeX `\author` line in `TUCyclic2021Sub.tex` prints the first author's surname as "Tangely", whereas the correspondence address and accompanying bibliographic metadata record the canonical spelling "Szabolcs Tengely".)*

## Scope

The formalization covers all algebraic classification theorems, recursive constructions, factorization identities, repaired divisor theorems, and tabulated integral-point verifications proved in the paper:

- **Formalized under standard Lean axioms**:
  - Core congruence predicates $f^3 + g^3 + 1 \equiv 0 \pmod{fg}$ (`IsCubicCongSol`) and $f^4 - 4g^2 + 4 \equiv 0 \pmod{fg}$ (`IsQuarticCongSol`), equivalent system forms, quotient polynomials (`cubicLambda`, `quarticL`), affine substitutions (`affineSub`, `AffineEquivSol`), depressed form (`IsDepressed`), primitivity (`IsPrimitivePair`), $m$-th-power-free leading coefficients (`HasPowerFreeLeadingCoeff`), non-triviality predicates, degree bounds, and the even-degree theorem for rational divisors of $f^4 + 4$ (`even_natDegree_of_dvd_quarticAddFour`).
  - Complete classifications for the cubic congruence $f^3 + g^3 + 1 \equiv 0 \pmod{fg}$ with $\deg f = 1$ (and $\deg g \ge 1$, plus the boundary case $\deg g = 0$), $\deg f = \deg g = 2$ (plus the shifted congruence $f^3 + g^3 + 8 \equiv 0 \pmod{fg}$), and $(\deg f, \deg g) \in \{(2,3), (2,4), (2,5), (2,6)\}$, as well as the infinite recursive sequence `cubicSeq` preserving solvability, degree ordering, and coprimality of degrees.
  - Complete classifications for the quartic congruence $f^4 - 4g^2 + 4 \equiv 0 \pmod{fg}$ with $\deg f = 1$, non-existence of non-trivial solutions for $\deg f = 2$ across all $1 \le \deg g \le 8$ (including complete characterization of the imprimitive families in degrees $(2,4)$ and $(2,8)$), and classification up to sign changes for $(\deg f, \deg g) = (3,2)$.
  - Section 4 Diophantine curves $H_d : x^3 + y^3 + dxy + 1 = 0$, $X_T : (x+y)^4 - 4x^2y^2 + Txy(x+y) + 4 = 0$, and $Q_{a,b} : x^4 - 4y^2 + axy + b = 0$: equivalence of $H_d$ with `HesseCurve.mk (-(d : ℚ) / 3)` and ellipticity for $d \neq -3$, square-parameter family of six points on $H_{s^2}$, degree-$2$ map $\varphi(x,y) = (x+y, xy)$ from $X_T$ to $Q_{T,4}$, implication from $X_T$ to the simultaneous congruence system `IsQuarticCongInt`, algebraic factorization identities, compiling counterexamples and repaired existential divisor theorems for all three divisor results, Corollary 4.3 (`cor_C4_cases` verifies the three listed cases $T \in \{40, 154, 77236\}$) and the three Balady--Washington quartic polynomials, and machine-checked verification of all listed entries in Tables 1, 2, and 3.
- **Outside the scope of this formalization**:
  - Background Galois-theoretic and unit-group theorems cited in Section 1 and Section 4.2 from Shanks, Balady, and Balady--Washington (cyclic cubic/quartic Galois group and fundamental-unit claims for specialized $P_{f,g}$ and Balady--Washington quartics).
  - Exhaustiveness claims for the SageMath parameter searches across finite integer intervals ($d \in [-2 \cdot 10^6, 2 \cdot 10^6]$ for $H_d$, even $T \in [2, 15 \cdot 10^6]$ for $X_T$, $|x| < 10^7$ for equation (17), and $a \in [3, 5 \cdot 10^6]$ for $Q_{4a,4}$ / $Q_{2a,4}$); the listed solutions and counts/distinctness of those listed sets are verified in Lean, while exhaustive non-existence outside those listed parameters is not verified over those large search boxes.
  - Open problems stated in the paper (infinitely many disjoint orbits for `cubicSeq`, infinitely many non-trivial polynomial solutions in the quartic case, infinitely many integral solutions to equation (17), and finding further $T \neq 8$ with non-trivial integral points on $X_T$).

For statement discrepancies discovered in the compiled preprint and the corresponding amended statements and Lean counterexamples, see `## Formalization Notes`.

## Module Structure

| Source Section | Module | Summary of Contents |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2106_14558.lean`](Papers/arxiv_2106_14558/) | Re-exports all five formalization submodules. |
| Sections 1–3 (foundations) | [`Defs.lean`](Papers/arxiv_2106_14558/Defs.lean) | `IsCubicCongSol`, `IsQuarticCongSol`, `cubicLambda`, `quarticL`, `affineSub`, `AffineEquivSol`, `IsDepressed`, `IsPrimitivePair`, `HasPowerFreeLeadingCoeff`, `IsNonTrivialCubicSol`, `IsNonTrivialQuarticSol`, degree bounds, `even_natDegree_of_dvd_quarticAddFour`, parametric families. |
| Sections 2.1–2.3 | [`CubicLowDeg.lean`](Papers/arxiv_2106_14558/CubicLowDeg.lean) | Classifications for $\deg f = 1$, $\deg f = \deg g = 2$, $f^3 + g^3 + 8 \equiv 0 \pmod{fg}$, and $(\deg f, \deg g) = (2,3)$. |
| Sections 2.4–2.7 | [`CubicHigherDeg.lean`](Papers/arxiv_2106_14558/CubicHigherDeg.lean) | Classifications for $(\deg f, \deg g) \in \{(2,4), (2,5), (2,6)\}$, imprimitive $(2,4)$ family, and recursive co-prime sequence `cubicSeq`. |
| Sections 3.1–3.10 | [`Quartic.lean`](Papers/arxiv_2106_14558/Quartic.lean) | Classifications for $\deg f = 1$, all $1 \le \deg g \le 8$ when $\deg f = 2$, $(\deg f, \deg g) = (3,2)$, plus counterexamples for Sections 3.5 and 3.9. |
| Sections 4.1–4.2 | [`DiophantineCurves.lean`](Papers/arxiv_2106_14558/DiophantineCurves.lean) | `H_d` / `HesseCurve` connection, `X_T`, `Q_{a,b}`, `IsQuarticCongInt`, Corollary 4.3, Balady--Washington polynomials, Table 1–3 verifications, counterexamples, and repaired divisor theorems. |

## Verification

All declarations live inside `namespace Papers.arxiv_2106_14558`, compile without `sorry` or custom axioms, and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
