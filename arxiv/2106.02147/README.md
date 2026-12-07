# More Counterexamples to the Unit Conjecture for Group Rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alan G. Murray, *More Counterexamples to the Unit Conjecture for Group Rings* (`arXiv:2106.02147v1`).

## Formalization Notes

The notes below record three minor typographical discrepancies encountered while formalizing `arXiv:2106.02147v1` (`main.tex`, Alan G. Murray, *More Counterexamples to the Unit Conjecture for Group Rings*, 3 June 2021). None of the three affects the paper's three numbered theorems (Theorems 1, 2, and 3), which hold exactly as stated. Each item below cites the compiled location in `arXiv:2106.02147v1` and references a compiling counterexample on canonical carriers together with the formalized repair.

### 1. Missing $z$-Inversion Subscript in Two $(q, r)$ Pairs for $\mathbb{F}_2[P]$ (`main.tex`, Section 1, line 104)

- **Compiled statement (`arXiv:2106.02147v1`, `main.tex`, lines 99–105)**: After Theorem 1, the paper notes that matching Gardam's left-hand and right-hand sides over candidates of degree at most $1$ in $\{x^{\pm 1}, y^{\pm 1}, z^{\pm 1}\}$ yields 18 solutions in $\mathbb{F}_2[P]$ by pairing any of three choices for $(p, s)$ with any of six choices for $(q, r)$, listing the six $(q, r)$ choices on line 104 as
  $$(q, r),\ (q, z r_z),\ (q_x, r_y),\ (q_x, z r_{yz}),\ (z^{-1} q, z^{-1} r),\ (z^{-1} q_x, z^{-1} r_y).$$
- **Note**: In the second and fourth pairs $(q, z r_z)$ and $(q_x, z r_{yz})$, the $z$-inversion subscript on the first component was omitted. Under the definitions of $p, q, r, s \in \mathbb{F}_2[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$ in Theorem 1 (`main.tex`, lines 85–88) and the variable-inversion notation (`main.tex`, lines 40–42), pairing any of the three $(p, s)$ choices on line 103 with either $(q, z r_z)$ or $(q_x, z r_{yz})$ yields an element of $\mathbb{F}_2[P]$ that is not a unit (shown via the quotient homomorphism $x \mapsto 1,\ y \mapsto t,\ z \mapsto t$ into $M_4(\mathbb{F}_2[C_3])$, where the image matrix annihilates a nonzero vector).
- **Counterexamples in Lean**: `Papers.arxiv_2106_02147.not_isUnit_f2PrintedPair_q_zrz` and `Papers.arxiv_2106_02147.not_isUnit_f2PrintedPair_qx_zryz` in `Papers/arxiv_2106_02147/Char2.lean`.
- **Formalization**: Restoring the $z$-inversion subscript gives $(q_z, z r_z)$ and $(q_{xz}, z r_{yz})$ (`f2QRChoice` in `Papers/arxiv_2106_02147/Char2.lean`), which preserve degree at most $1$ in $\{x^{\pm 1}, y^{\pm 1}, z^{\pm 1}\}$ and produce all $3 \times 6 = 18$ pairwise-distinct non-trivial units in $\mathbb{F}_2[P]$ (`isUnit_f2FamilyUnit`, `not_isTrivialUnit_f2FamilyUnit`, `f2FamilyUnit_injective`).

### 2. Omitted $z^{1-t}$ Factor in the Fifth Reduced Ansatz Equation (`main.tex`, Section 2, line 172)

- **Compiled statement (`arXiv:2106.02147v1`, `main.tex`, lines 164–174)**: After specializing $f_4 = z^t f_2$ and deducing $f_5 = z^{1-t} f_3$ in the six-equation ansatz system (`main.tex`, lines 151–158), the fifth reduced equation on line 172 is written as
  $$f_2^* f_3 = z^{2t-1} f_3^* f_2 = (f_6^* f_1 + z f_1^* f_6) - (z^t + z^{1-t}) f_2^* f_2.$$
- **Note**: Substituting $f_4 = z^t f_2$ and $f_5 = z^{1-t} f_3$ into the fifth original equation $f_2^* f_5 = z f_5^* f_2 = f_3^* f_4 = z f_4^* f_3 = (f_6^* f_1 + z f_1^* f_6) - (f_2^* f_4 + z f_4^* f_2)$ (`main.tex`, line 156) yields
  $$z^{1-t} f_2^* f_3 = z^t f_3^* f_2 = (f_6^* f_1 + z f_1^* f_6) - (z^t + z^{1-t}) f_2^* f_2.$$
  Dividing the first two members by $z^{1-t}$ without dividing the right-hand side drops the factor $z^{1-t}$ (note that the subsequent algebraic elimination of $f_1$ and $f_3$ on lines 176–181 uses the correct unshifted relation).
- **Counterexample in Lean**: `Papers.arxiv_2106_02147.erratum_line172_counterexample` in `Papers/arxiv_2106_02147/AnsatzReduction.lean` exhibits nonzero Laurent polynomials $f_1, \dots, f_7 \in \mathbb{F}_2[z^{\pm 1}]$ at $t = 0$ satisfying $f_4 = z^0 f_2$, $f_5 = z^{1-0} f_3$, and the full ansatz system (`AnsatzSixEqs`), for which $f_2^* f_3 = 1 + z^{-1}$ while $(f_6^* f_1 + z f_1^* f_6) - (z^0 + z^1) f_2^* f_2 = 1 + z \neq 1 + z^{-1}$.
- **Formalization**: `Papers.arxiv_2106_02147.ReducedSixEqs` and `Papers.arxiv_2106_02147.ansatzSixEqs_iff_reducedSixEqs` in `Papers/arxiv_2106_02147/AnsatzReduction.lean` state and prove the exact equivalence retaining the factors $z^{1-t}$ and $z^t$ on the left-hand sides.

### 3. Typographical $(1 - z)^2$ for $(1 - g)^2$ in Monomial Discussion (`main.tex`, Section 2, line 204)

- **Compiled statement (`arXiv:2106.02147v1`, `main.tex`, lines 199–204)**: Setting $g = z^{1-2t}$ and $f_6 = (1 - g)^{d-2}$, line 201 expands $f_7 - z^{2t-1}(1 - g)^2 f_6 \equiv f_7 - z^{2t-1} - z^{2t-1}(-g)^d$, and lines 203–204 state: *"Now we can select $f_7 = z^{2t-1}$ so that both $f_7$ and $f_7 - z^{2t-1}(1 - z)^2 f_6$ are monomials, as required."*
- **Note**: The factor $(1 - z)^2$ on line 204 is a typographical slip for $(1 - g)^2 = (1 - z^{1-2t})^2$ (compare lines 192 and 201). Whenever $t \neq 0$, $g = z^{1-2t}$ differs from $z$, and $f_7 - z^{2t-1}(1 - z)^2 f_6$ need not be a monomial or a unit.
- **Counterexample in Lean**: `Papers.arxiv_2106_02147.erratum_line204_counterexample` in `Papers/arxiv_2106_02147/PrimeFamily.lean` evaluates the literal expression in $\mathbb{F}_3[z^{\pm 1}]$ at $d = 3, t = 1$ (`f₆ = 1 - z⁻¹`, `f₇ = z`), obtaining $1 + z - z^3$, and proves that it is neither a monomial nor a unit in $\mathbb{F}_3[z^{\pm 1}]$.
- **Formalization**: `Papers.arxiv_2106_02147.primeF_monomial_identity` in `Papers/arxiv_2106_02147/PrimeFamily.lean` proves that $f_7 - z^{2t-1}(1 - z^{1-2t})^2 f_6 = z^{2t - 1 + d(1 - 2t)}$ over any commutative ring of prime characteristic $d$.

## Source & Attribution

- **Title**: *More Counterexamples to the Unit Conjecture for Group Rings*
- **Author(s)**: Alan G. Murray
- **Copyright**: Copyright © 2021 Alan G. Murray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02147 (`arXiv:2106.02147v1`, 3 June 2021); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, algebraic reductions, intermediate lemmas, and all three theorems of `arXiv:2106.02147v1` (`main.tex`) are formalized in `namespace Papers.arxiv_2106_02147` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

- **Canonical carriers**: The Promislow–Hantzsche–Wendt group $P = \langle a, b \mid (a^2)^b = a^{-2},\ (b^2)^a = b^{-2} \rangle$ is formalized on Mathlib's `PresentedGroup`, torsion-freeness via `IsMulTorsionFree P`, group rings $R[P]$ and three-variable Laurent polynomial rings $R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$ via `MonoidAlgebra`, one-variable Laurent polynomials $R[z^{\pm 1}]$ via `LaurentPolynomial` (with unit characterization `LaurentPolynomial.isUnit_iff` from `TauCeti.Algebra.Polynomial.Laurent.Units`), and prime fields $\mathbb{F}_d$ via `ZMod d`.
- **Search remarks vs. algebraic verification**: Informal prose remarks in Sections 1 and 2 mentioning the low-degree computer searches that motivated the 18 solutions in $\mathbb{F}_2[P]$ and the 2 solutions in $\mathbb{F}_3[P]$ are represented by algebraic verification of invertibility, non-triviality, and pairwise distinctness of the resulting explicit group ring elements.
- **Statement discrepancies**: Three minor typographical discrepancies in intermediate formulas and candidate tables of `arXiv:2106.02147v1` (`main.tex`, lines 104, 172, and 204) are documented in `## Formalization Notes` together with compiling counterexamples and amended statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2106_02147/GroupP.lean` | Presentation of $P$, generators $a, b$ and squared elements $x = a^2, y = b^2, z = (ab)^2$, conjugation and reordering laws ($ba = x^{-1} y z^{-1} ab$), normal-form bijection $(\mathbb{Z}^3) \times \mathrm{Fin}\,4 \simeq P$ (`normalFormEquiv`), and torsion-freeness (`instIsMulTorsionFreeP`). |
| `Papers/arxiv_2106_02147/LaurentRing.lean` | `IsTrivialUnit`, `UnitConjecture`, and `GlobalUnitConjecture`; `LaurentPoly3 R` and variable-inversion automorphisms `invX`, `invY`, `invZ`, `invYZ`, `invXZ`, `invXY`; four-coset decomposition `quadElem` and `quadEquiv`; faithful $4 \times 4$ matrix representation `toMatrix4` and Dedekind-finiteness `instIsDedekindFiniteMonoidAlgebraP`; four-equation inverse system `quadElem_mul_eq_one_iff`, Gardam's selection `gardam_selection_four_eqs_iff`, two-equation reduction `gardam_selection_mul_eq_one_iff` / `isUnit_quadElem_of_gardam_eqs`, and $(q, r)$ symmetry lemmas. |
| `Papers/arxiv_2106_02147/Char2.lean` | Gardam's unit in $\mathbb{F}_2[P]$ (`gardam_counterexample`, Theorem 1), refutation of `UnitConjecture (ZMod 2) P` and `GlobalUnitConjecture`, the $3 \times 6 = 18$ pairwise-distinct non-trivial units in $\mathbb{F}_2[P]$ (`isUnit_f2FamilyUnit`, `not_isTrivialUnit_f2FamilyUnit`, `f2FamilyUnit_injective`), and non-unit disproofs for the two uninverted pairs on line 104 (`not_isUnit_f2PrintedPair_q_zrz`, `not_isUnit_f2PrintedPair_qx_zryz`). |
| `Papers/arxiv_2106_02147/Char3.lean` | Murray's two distinct non-trivial units $p + qa + rb + sab$ and $p + q_x a + r_y b + sab$ in $\mathbb{F}_3[P]$ (`murray_f3_counterexamples`, Theorem 2) and `not_unitConjecture_zmod_three`. |
| `Papers/arxiv_2106_02147/AnsatzReduction.lean` | Seven-polynomial ansatz in $R[z^{\pm 1}]$ (`ansatzUnit`), equivalence with `AnsatzSixEqs` (`ansatz_gardam_mul_eq_one_iff`), zero-polynomial dichotomy (`ansatz_zero_dichotomy`), deduction of $f_5 = z^{1-t} f_3$ from $f_4 = z^t f_2$ (`deduce_f5_of_f4_eq_T_mul`), `ReducedSixEqs` equivalence and line 172 counterexample, quadratic factorization (`quadratic_f1_f6_eq_zero`), deduction of $f_1$ and $f_3$ (`deduce_f1_eq`, `deduce_f3_eq`), `ReducedThreeEqs` equivalence, product-equals-one identity (`reducedThreeEqs_product_eq_one`), and characteristic-zero obstruction (`eq_zero_of_charZero_reducedThreeEqs`). |
| `Papers/arxiv_2106_02147/PrimeFamily.lean` | Frobenius identities in prime characteristic $d$, monomial collapse (`primeF_monomial_identity`) and line 204 counterexample, backsolved polynomials `primeF₁`–`primeF₇` satisfying `ReducedThreeEqs` and `AnsatzSixEqs`, explicit family `primeUnit` in $\mathbb{F}_d[P]$ and $K[P]$ (`murray_prime_counterexample`, `murray_charP_counterexample`, Theorem 3), and refutations `not_unitConjecture_zmod_prime` and `not_unitConjecture_charP_field`. |
