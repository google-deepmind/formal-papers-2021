# An Infinite, Two-parameter Family of Polynomials with Factorization Similar to $X^m - 1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Krithika and P. Vanchinathan, *An Infinite, Two-parameter Family of Polynomials with Factorization Similar to $X^m - 1$* (`arXiv:2111.14389`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document statement discrepancies observed while formalizing the compiled source `main.tex` (`arXiv:2111.14389`, submission dated 29 November 2021) of M. Krithika and P. Vanchinathan, *An Infinite, Two-parameter Family of Polynomials with Factorization Similar to $X^m - 1$*. Each item gives the source location, a compiling Lean counterexample on genuine carriers, and the sharp amended statement proved in the formalization.

### 1. Section 2 Example: Uniform degree of $1 + \sqrt{d}$ (`main.tex:96-98`)

- **Source statement (`arXiv:2111.14389`, `main.tex:97-98`)**:
  > For any square-free integer $d$, the algebraic number $1 + \sqrt{d}$ is of uniform degree $2$.
- **Note**:
  Three square-free integers $d \in \mathbb{Z}$ are exceptions:
  1. For $d = -1$ (square-free), $1 + \sqrt{-1} = 1 + i$ has degree $2$ over $\mathbb{Q}$, but $(1 + i)^4 = -4 \in \mathbb{Q}$ has degree $1 \neq 2$.
  2. For $d = -3$ (square-free), $1 + \sqrt{-3}$ has degree $2$ over $\mathbb{Q}$, but $(1 + \sqrt{-3})^3 = -8 \in \mathbb{Q}$ has degree $1 \neq 2$.
  3. For $d = 1$ (square-free in $\mathbb{Z}$), $1 + \sqrt{1} = 2 \in \mathbb{Q}$ has degree $1 \neq 2$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2111_14389/UniformDegree.lean`):
  - `Papers.arxiv_2111_14389.not_hasUniformDegreeOf_one_add_I`
  - `Papers.arxiv_2111_14389.not_hasUniformDegreeOf_one_add_sqrt_neg_three`
  - `Papers.arxiv_2111_14389.not_hasUniformDegreeOf_one_add_sqrt_one`
- **Sharp amended statement** (`Papers/arxiv_2111_14389/UniformDegree.lean`):
  - `Papers.arxiv_2111_14389.hasUniformDegreeOf_one_add_sqrt_of_squarefree`: for a square-free integer $d \in \mathbb{Z}$ and any element $s$ of a characteristic-zero field with $s^2 = d$, $1 + s$ has uniform degree $2$ over $\mathbb{Q}$ if and only if $d \notin \{1, -1, -3\}$.
  - `Papers.arxiv_2111_14389.hasUniformDegreeOf_one_add_sqrt_iff`: more generally, for any integer $d \in \mathbb{Z}$ that is not a perfect square and $s^2 = d$, $1 + s$ has uniform degree $2$ over $\mathbb{Q}$ if and only if $d \neq -1$ and $d \neq -3$. In particular, `hasUniformDegreeOf_one_add_complex_sqrt` establishes uniform degree $2$ for every positive square-free integer $d > 1$.

### 2. Section 3 Main Theorem & Separability Claim: Implicit $\alpha \neq 0$ Condition (`main.tex:214-229, 242-243`)

- **Source statement (`arXiv:2111.14389`, `main.tex:214-229`)**:
  > Let $\alpha$ be an algebraic integer of degree $k$ and $f(x)$ its minimal polynomial over $\mathbb{Q}$. Choose an integer $m > 2$ such that (i) $\mathbb{Q}[\zeta]$ and $\mathbb{Q}[\alpha]$ are linearly disjoint over $\mathbb{Q}$, and (ii) the degree of $\alpha^m$ is the same as the degree of $\alpha$. Denoting by $f_m(x)$ the minimal polynomial of $\alpha^m$ over $\mathbb{Q}$, define $F_m(x) := f_m(x^m)$. Then $F_m(x) = \prod_{d \mid m} \Phi_{d, f}(x)$ with one irreducible factor $\Phi_{d, f}$ of degree $\deg(f)\varphi(d)$ for each divisor $d \mid m$.
  And in the proof (`main.tex:242-243`):
  > In fact for any irreducible polynomial $h(x)$ in characteristic zero $h(x^m)$ has distinct roots (because $h$ has).
- **Note**:
  The statement omits the condition $\alpha \neq 0$ (equivalently $f(x) \neq x$). Taking $\alpha = 0$ (an algebraic integer of degree $k = 1$ with minimal polynomial $f(x) = x$) and $m = 3 > 2$, both hypotheses (i) and (ii) hold ($\mathbb{Q}[0] = \mathbb{Q}$ is linearly disjoint from $\mathbb{Q}[\zeta_3]$, and $\deg(0^3) = 1 = \deg(0)$), yet $F_3(x) = x^3$ is not separable (counterexample to the claim at `main.tex:242-243` for $h(x) = x$) and has no irreducible factor of degree $\deg(f)\varphi(3) = 2$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2111_14389/RelativeCyclotomic.lean`):
  - `Papers.arxiv_2111_14389.counterexample_mainTheorem_zero`
  - `Papers.arxiv_2111_14389.not_separable_X_comp_X_pow`
- **Sharp amended statement** (`Papers/arxiv_2111_14389/RelativeCyclotomic.lean`):
  - `Papers.arxiv_2111_14389.mainTheorem_factorization`, `mainTheorem_unique_irreducible_factors`, and `mainTheorem_complex` add the hypothesis $\alpha \neq 0$, under which the factorization and separability hold for every algebraic number $\alpha \neq 0$ and every $m \ge 1$.

*(Minor typographical note: in the Remark on Möbius inversion at `main.tex:317-318`, the exponent is printed as $\mu(n/d)$ where $n$ is unbound; the intended exponent $\mu(m/d)$ is formalized in `Papers.arxiv_2111_14389.relativeCyclotomic_eq_prod_relativePowerPoly_pow_moebius`.)*

## Source & Attribution

- **Title**: *An Infinite, Two-parameter Family of Polynomials with Factorization Similar to $X^m-1$*
- **Author(s)**: P Vanchinathan, Krithika M
- **Copyright**: Copyright © 2022 P Vanchinathan, Krithika M (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14389 (`arXiv:2111.14389v1`); DOI: https://doi.org/10.1080/00927872.2022.2100898; Communications in Algebra (Rank #239)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, main theorems, corollaries, remarks, and concrete polynomial examples from Sections 2–4 and the Abstract of `main.tex` (`arXiv:2111.14389`, November 29, 2021 submission) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`s.

Two minor statement discrepancies in `main.tex`—the exceptions $d \in \{-1, -3, 1\}$ in the Section 2 quadratic uniform-degree example, and the implicit $\alpha \neq 0$ condition in the Section 3 Main Theorem—are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`. In addition, the Main Theorem is established in slightly greater generality: for every algebraic number $\alpha \neq 0$ (not only algebraic integers) in any characteristic-zero field containing a primitive $m$-th root of unity and for all integers $m \ge 1$ (not only $m > 2$), alongside the specialization to $\mathbb{C}$ and integrality over $\mathbb{Z}$ when $\alpha$ is an algebraic integer. The empirical open question mentioned in Section 5 (Conclusion) is noted in the paper as unproved and is not claimed as a theorem.

## Section-to-Module Map

All declarations live in `namespace Papers.arxiv_2111_14389`, re-exported by [`Papers/arxiv_2111_14389.lean`](Papers/arxiv_2111_14389/).

| Source section & item | Module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2: Uniform degree (`main.tex:90-94`) | `Defs.lean` | `HasUniformDegree`, `HasUniformDegreeOf`, `hasUniformDegree_iff_nat` |
| Sec. 2: Galois polynomials & cyclotomic observation (`main.tex:199-205`) | `Defs.lean` | `IsGaloisPolynomial`, `isGaloisPolynomial_iff_isSplittingField_of_root`, `isGaloisPolynomial_iff_isGalois_of_root`, `isGaloisPolynomial_iff_natCard_gal`, `isGaloisPolynomial_cyclotomic` |
| Sec. 3: $f_m$, $F_m$, $\Phi_{d, f}$ definitions (`main.tex:223-233`) | `Defs.lean` | `powerMinpoly`, `relativePowerPoly`, `relativeCyclotomic` |
| Sec. 2: Example $1 + \sqrt{d}$ (`main.tex:96-98`) | `UniformDegree.lean` | `hasUniformDegreeOf_one_add_sqrt_iff`, `hasUniformDegreeOf_one_add_sqrt_of_squarefree`, `hasUniformDegreeOf_one_add_complex_sqrt`, `not_hasUniformDegreeOf_one_add_I`, `not_hasUniformDegreeOf_one_add_sqrt_neg_three`, `not_hasUniformDegreeOf_one_add_sqrt_one` |
| Sec. 2: Lemma 1 (`main.tex:105-143`) | `UniformDegree.lean` | `finite_not_hasUniformDegreeOf_add_int`, `lemma1_exists_add_int_hasUniformDegreeOf` |
| Sec. 2: Lemma 2 (`main.tex:152-156`) | `LinearDisjointness.lean` | `lemma2_linearDisjoint_iff_inf_eq_bot` |
| Sec. 2: Lemma 3 (`main.tex:165-188`) | `LinearDisjointness.lean` | `linearDisjoint_of_isSimpleGroup_not_comm`, `linearDisjoint_cyclotomic_of_isSimpleGroup_not_comm`, `quinticA5_gal_equiv_alternatingGroup`, `a5NumberField_linearDisjoint_cyclotomic`, `lemma3_exists_linearDisjoint_all_cyclotomic` |
| Sec. 3: Main Theorem & Abstract (i)–(iii) (`main.tex:28-33, 214-290`) | `RelativeCyclotomic.lean` | `counterexample_mainTheorem_zero`, `adjoin_mul_primitiveRoot_eq_sup`, `natDegree_relativeCyclotomic_eq`, `relativeCyclotomic_eq_of_minpoly_eq`, `mainTheorem_factorization`, `mainTheorem_unique_irreducible_factors`, `mainTheorem_complex`, `relativeCyclotomic_int_coeffs`, `relativePowerPoly_one_eq_X_pow_sub_one`, `relativeCyclotomic_one_eq_cyclotomic` |
| Sec. 3: Corollary & Sec. 4 Galois product (`main.tex:293-294, 320-328`) | `RelativeCyclotomic.lean` | `corollary_isGaloisPolynomial_relativeCyclotomic`, `gal_relativeCyclotomic_mulEquiv_prod`, `gal_relativeCyclotomic_mulEquiv_prod_units_zmod` |
| Sec. 3: Möbius inversion Remark (`main.tex:314-318`) | `RelativeCyclotomic.lean` | `relativeCyclotomic_eq_prod_relativePowerPoly_pow_moebius` |
| Sec. 3: Lemma 1 + Lemma 3 combination (`main.tex:297-302`) | `SqrtTwo.lean` | `exists_algebraic_integer_mainTheorem_all_m` |
| Sec. 3: Discussion of $\alpha = 1 + \sqrt{2}$ (`main.tex:308-312`) | `SqrtTwo.lean` | `sqrtTwo_mem_cyclotomic_iff_eight_dvd`, `linearDisjoint_oneAddSqrtTwo_cyclotomic_iff`, `oneAddSqrtTwo_factorization_of_not_eight_dvd`, `oneAddSqrtTwo_factorization_fails_of_eight_dvd`, `oneAddSqrtTwo_relativePowerPoly_eight` |
| Sec. 4: Example 1 ($m = 8$, $S_3 \times C_2 \times C_2$; `main.tex:332-355`) | `Examples.lean` | `example1Base_isGaloisPolynomial`, `example1Base_gal_equiv_perm3`, `example1_relativePowerPoly_eq`, `example1_relativeCyclotomic_eq`, `example1_theorem` |
| Sec. 4: Example 2 ($m = 3$, $S_3 \times C_2$; `main.tex:358-375`) | `Examples.lean` | `example2Base_isGaloisPolynomial`, `example2Base_gal_equiv_perm3`, `example2_relativePowerPoly_eq`, `example2_relativeCyclotomic_eq`, `example2_theorem` |
| Sec. 4: Example 3 ($m = 5$, $S_3 \times C_4$; `main.tex:378-390`) | `Examples.lean` | `example3_relativePowerPoly_eq`, `example3_relativeCyclotomic_eq`, `example3_theorem` |
