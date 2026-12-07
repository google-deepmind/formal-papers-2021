# Connections of Class Numbers to the Group Structure of Generalized Pythagorean Triples (`arXiv:2112.03663v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Connections of Class Numbers to the Group Structure of Generalized Pythagorean Triples* by Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, and Sagnik Mukherjee (`arXiv:2112.03663v1`, `math.NT`, 2021-12-07).

## Formalization Notes

The notes below record minor boundary-condition discrepancies identified while formalizing Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, and Sagnik Mukherjee, *Connections of Class Numbers to the Group Structure of Generalized Pythagorean Triples* (`arXiv:2112.03663v1`, `generalizedpellstructure10.tex`), together with the corresponding Lean 4 counterexamples and amended statements.

### 1. Boundary Case $c = 1$ ($k = 0$) in Lemma 3.3, Theorem 1.2, and Theorem 4.1

- **Source location**: `arXiv:2112.03663v1` (`generalizedpellstructure10.tex`, Theorem 1.2 at line 381, Lemma 3.3 at lines 442–444, and Theorem 4.1 at lines 626–629).
- **Source statement**: For $D > 1$ with $-D \equiv 2, 3 \pmod 4$ and elementary-$2$ class group, Lemma 3.3 states for an odd positive integer $c = p_1^{n_1}\cdots p_k^{n_k}$ that there exists a normalized solution $(a, b, c)$ if and only if $\left(\frac{-D}{p_i}\right) = 1$ for $1 \le i \le k$; Theorems 1.2 and 4.1 further state that when $\left(\frac{-D}{p_i}\right) = 1$ for all $1 \le i \le k$, there are $2^{k-1}$ normalized solutions $(a, b, c)$.
- **Note**: Definition 1.1 (line 348) restricts normalized solutions $(a, b, c)$ to positive integers $a, b, c \in \mathbb{N}$ (and the proof of Theorem 4.1 explicitly sets $c > 1$ in the definition of $T_1$ at line 632). At the odd positive integer $c = 1$ ($k = 0$ prime factors), the condition $\left(\frac{-D}{p_i}\right) = 1$ for all $1 \le i \le k$ holds vacuously, yet $a^2 + D b^2 = 1$ has no solution with $a, b \ge 1$ (and $2^{k-1} = 2^{-1}$ is not an integer).
- **Lean counterexample**: Formalized for $D = 2$ and $c = 1$ in `Papers.arxiv_2112_03663.erratum_c_eq_one_vacuous_prime_condition` ([`CountingAndExamples.lean`](Papers/arxiv_2112_03663/CountingAndExamples.lean)), verifying `Odd 1`, `∀ p ∈ (1 : ℕ).primeFactors, legendreSym p (-2) = 1`, `∀ a b, ¬ IsNormalizedSolution 2 a b 1`, and `Nat.card (normalizedSolutionsFor 2 1) = 0`.
- **Formalized statement**: Adding `1 < c` (`c > 1`) in `exists_isNormalizedSolution_iff_posDefProperClass`, `exists_isNormalizedSolution_iff_classGroup` ([`ExistenceAndClassGroup.lean`](Papers/arxiv_2112_03663/ExistenceAndClassGroup.lean)), `theorem_numsols_posDefProperClass`, `theorem_numsols_classGroup`, and `theorem_mainresult` ([`CountingAndExamples.lean`](Papers/arxiv_2112_03663/CountingAndExamples.lean)).

### 2. Exponent Boundary $\alpha = 0$ and Typographical Subscript in Lemma 3.4

- **Source location**: `arXiv:2112.03663v1` (`generalizedpellstructure10.tex`, Lemma 3.4 at lines 468–471).
- **Source statement**:
  > For some $p$ such that $\left(\frac{-D}{p_i}\right) = 1$, let $x_0^2 + D y_0^2 = p^{2\alpha}$ where $(x_0, y_0) = 1$. Also assume $p^{2\alpha} \mid c^2 + D d^2$ for some $c, d$ such that $(c, d) = 1$. Then *exactly one* of $x_0 + y_0\sqrt{-D} \mid c + d\sqrt{-D}$ or $x_0 - y_0\sqrt{-D} \mid c + d\sqrt{-D}$ holds in $\mathbb{Z}[\sqrt{-D}]$.
- **Note**: First, $p_i$ in $\left(\frac{-D}{p_i}\right) = 1$ is a typographical subscript for $p$ (and the proof uses that $p$ is an odd prime with $p \nmid D$). Second, if $\alpha = 0$ is allowed, then $p^{2\alpha} = 1$, $(x_0, y_0) = (\pm 1, 0)$ satisfies $x_0^2 + D y_0^2 = 1$, and **both** $x_0 + y_0\sqrt{-D} = \pm 1$ and $x_0 - y_0\sqrt{-D} = \pm 1$ divide $c + d\sqrt{-D}$ in $\mathbb{Z}[\sqrt{-D}]$, violating exclusive disjunction (*"exactly one"*).
- **Lean counterexample**: Formalized for $D = 2$, $p = 3$, $\alpha = 0$, $(x_0, y_0) = (1, 0)$, and $(c, d) = (1, 0)$ in `Papers.arxiv_2112_03663.erratum_alpha_eq_zero_both_divide` ([`CountingAndExamples.lean`](Papers/arxiv_2112_03663/CountingAndExamples.lean)).
- **Formalized statement**: Requiring $p$ to be an odd prime with $p \nmid D$ and $1 \le \alpha$ in `zsqrtd_xor_dvd_of_prime_pow` ([`FactorizationAndBasis.lean`](Papers/arxiv_2112_03663/FactorizationAndBasis.lean)).

### 3. Omitted Residue Condition $\left(\frac{-D}{p}\right) = 1$ in Lemma 3.5

- **Source location**: `arXiv:2112.03663v1` (`generalizedpellstructure10.tex`, Lemma 3.5 at lines 498–500).
- **Source statement**:
  > Let $p$ be an odd prime. Then $x^2 + D y^2 = z^2$ has unique normalized solution of the form $(a, b, p)$.
- **Note**: Without assuming $\left(\frac{-D}{p}\right) = 1$ (which the proof itself invokes at line 507 via Lemma 3.3), an odd prime $p$ with $\left(\frac{-D}{p}\right) \ne 1$ admits **zero** normalized solutions $(a, b, p)$, rather than a unique one. When $D > 1$ is squarefree, uniqueness holds unconditionally (at most one normalized solution exists for any odd prime $p$), while existence holds when $\left(\frac{-D}{p}\right) = 1$ and $C(-4D)$ is an elementary $2$-group.
- **Lean counterexample**: Formalized for $D = 2$ and $p = 5$ ($\left(\frac{-2}{5}\right) = -1 \ne 1$) in `Papers.arxiv_2112_03663.erratum_non_residue_prime_no_solution` ([`CountingAndExamples.lean`](Papers/arxiv_2112_03663/CountingAndExamples.lean)), verifying that no normalized solution $(a, b, 5)$ exists.
- **Formalized statement**: Split into unconditional uniqueness `unique_isNormalizedSolution_prime` (for any odd prime $p$ and squarefree $D > 1$) and existence-and-uniqueness `existsUnique_isNormalizedSolution_prime` when $\left(\frac{-D}{p}\right) = 1$ in [`FactorizationAndBasis.lean`](Papers/arxiv_2112_03663/FactorizationAndBasis.lean).

## Source & Attribution

- **Title**: *Connections of Class Numbers to the Group Structure of Generalized Pythagorean Triples*
- **Author(s)**: Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, Sagnik Mukherjee
- **Copyright**: Copyright © 2021 Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, Sagnik Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.03663 (`arXiv:2112.03663v1`); arXiv math.NT (2021-12-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, lemma, proposition, remark, theorem, and concrete example across Sections 1–5.1 of `arXiv:2112.03663v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero open-conjecture hypotheses:

- **Sections 1 & 2 (Normalized solutions and the rational unit-ellipse group $G_D(\mathbb{Q})$)**:
  - Positive integer normalized solutions $(a, b, c)$ to $x^2 + D y^2 = z^2$ with $\gcd(a, b, c) = 1$ (`IsNormalizedSolution`), pairwise coprimality under squarefree $D$, and reduced rational representations $(a/c, b/c)$ on $x^2 + D y^2 = 1$.
  - Construction of $G_D(\mathbb{Q})$ as the unitary group `PellCircle D` of $\mathbb{Q}[\sqrt{-D}]$ (`QuadraticAlgebra ℚ (-D) 0`), multiplicative isomorphism `pellCircleEquivEllipsePoints` with rational ellipse points under $(x_1, y_1) * (x_2, y_2) = (x_1 x_2 - D y_1 y_2, x_1 y_2 + x_2 y_1)$, and determination of the unit subgroup $U \subset \mathbb{Z}[\sqrt{-D}]$ ($U = \{\pm 1\}$ for $D > 1$; $U = \{\pm 1, \pm i\}$ for $D = 1$).
- **Section 3.1 (Parity, Hensel lifting, class groups, and solution existence)**:
  - Oddness of $c$ when $-D \equiv 2, 3 \pmod 4$ (Lemma 3.1, `odd_c_of_isNormalizedSolution`) and Hensel lifting modulo prime powers $p^{k+m}$ for $1 \le m \le k$ (Lemma 3.2, `hensel_lift_mod_prime_pow`).
  - Characterization of elementary $2$-groups (`IsElemTwoGroup`), equivalence with ambiguous reduced binary quadratic forms (`isElemTwoGroup_posDefProperClass_iff_ambiguous`), multiplicative isomorphism `classGroupMulEquivPosDefProperClass` between the ideal class group $\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}[\sqrt{-D}]})$ and the proper binary quadratic form class group $C(-4D)$, and the Legendre-symbol existence criterion for $(a, b, c)$ (Lemma 3.3, `exists_isNormalizedSolution_iff_posDefProperClass`, `exists_isNormalizedSolution_iff_classGroup`).
- **Sections 3.2 & 3.3 (Unique divisibility in $\mathbb{Z}[\sqrt{-D}]$ and direct product $G_D(\mathbb{Q}) \simeq^* U \times \bigoplus_{q \in S} \mathbb{Z}$)**:
  - Unique divisibility of $c + d\sqrt{-D}$ by $x_0 + y_0\sqrt{-D}$ or $x_0 - y_0\sqrt{-D}$ when $x_0^2 + D y_0^2 = p^{2\alpha} \mid c^2 + D d^2$ (Lemma 3.4, `zsqrtd_xor_dvd_of_prime_pow`).
  - Uniqueness and existence of prime-hypotenuse normalized solutions $(a, b, p)$ and elementary generators $\zeta_q = (x_0 + y_0\sqrt{-D})/q$ for $q \in S = \{\text{odd prime } q : \left(\frac{-D}{q}\right) = 1\}$ (Lemma 3.5, `unique_isNormalizedSolution_prime`, `existsUnique_isNormalizedSolution_prime`, `elemTriple`, `elemZeta`).
  - Coprime multiplication of normalized solutions (Lemma 3.7, `coprime_ellipse_mul`; the corollary `isNormalizedSolution_ellipse_mul` takes `.natAbs` and requires `1 < c₁ * c₂`, excluding the trivial unit product `c₁ = c₂ = 1`, matching the paper's Section 2 sign convention and Note 1 above), denominator retrieval from factorizations (Theorem 3.9, `retrieve_denom_of_eq_finsupp_prod`), prime-power factorization in $G_D(\mathbb{Q})$ (Theorem 3.6, `exists_factorization_pellCircle`), and the multiplicative group isomorphism `pellCircleMulEquiv` onto $U \times \bigoplus_{q \in S} \mathbb{Z}$.
- **Sections 1, 4, & 5.1 (Solution counting, main theorem, remarks, and concrete examples)**:
  - Exact count $2^{k-1}$ of normalized solutions $(a, b, c)$ for odd $c = p_1^{n_1}\cdots p_k^{n_k} > 1$ with all $p_i \in S$, and $0$ otherwise (Theorem 4.1, `theorem_numsols_posDefProperClass`, `theorem_numsols_classGroup`; Theorem 1.2, `theorem_mainresult`).
  - Remarks 4.2 and 4.3 (`remark_even_c_when_negD_mod_four_eq_one`, `remark_D_eq_one_units_and_symmetry`) and concrete Section 5.1 examples for $D \in \{1, 2, 5, 6, 10, 13, 22, 37, 58\}$ ($h \le 2$), $D = 210$ ($h = 8$, elementary $2$-group), $D = 26$ ($h = 6$, $\left(\frac{-26}{5}\right) = 1$ with no solution for $c = 5$), and $D = 34$ ($h = 4$, cyclic of order $4$ containing the non-ambiguous reduced form $[5, 2, 7]$).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv_2112_03663.lean`](Papers/arxiv_2112_03663/) | Re-exports all modules below in `namespace Papers.arxiv_2112_03663` |
| Sections 1, 2, 3.1 (Definition 1.1, Eq. (1.5), Eq. (2.4), Lemma 3.1, Lemma 3.2) | [`SolutionsAndGroup.lean`](Papers/arxiv_2112_03663/SolutionsAndGroup.lean) | `IsNormalizedSolution`, `isNormalizedSolution_iff_of_one_lt_of_squarefree`, `PellCircle`, `ellipseMul`, `EllipsePoints`, `pellCircleEquivEllipsePoints`, `zsqrtdToQuadField`, `pellUnits`, `mem_pellUnits_iff_eq_one_or_neg_one`, `mem_pellUnits_one_iff`, `ofNormalizedSolution`, `exists_reduced_rat_repr`, `unique_reduced_rat_repr`, `odd_c_of_isNormalizedSolution`, `hensel_lift_mod_prime_pow` |
| Sections 1, 3.1 (Lemma 3.3, class groups) | [`ExistenceAndClassGroup.lean`](Papers/arxiv_2112_03663/ExistenceAndClassGroup.lean) | `IsElemTwoGroup`, `isElemTwoGroup_posDefProperClass_iff_ambiguous`, `classGroupMulEquivPosDefProperClass`, `isElemTwoGroup_classGroup_iff_posDefProperClass`, `exists_isNormalizedSolution_of_forall_legendreSym`, `legendreSym_eq_one_of_isNormalizedSolution`, `exists_isNormalizedSolution_iff_posDefProperClass`, `exists_isNormalizedSolution_iff_classGroup` |
| Sections 3.2–3.3 (Lemma 3.4, Lemma 3.5, Theorem 3.6, Lemma 3.7, Theorem 3.9) | [`FactorizationAndBasis.lean`](Papers/arxiv_2112_03663/FactorizationAndBasis.lean) | `zsqrtd_xor_dvd_of_prime_pow`, `zsqrtd_associated_iff_eq_or_neg`, `unique_isNormalizedSolution_prime`, `existsUnique_isNormalizedSolution_prime`, `IsSplitOddPrime`, `SplitOddPrime`, `elemTriple`, `elemZeta`, `elemZeta_zpow_repr`, `coprime_ellipse_mul`, `isNormalizedSolution_ellipse_mul`, `finsupp_prod_elemZeta_reduced_repr`, `retrieve_denom_of_eq_finsupp_prod`, `exists_factorization_pellCircle`, `pellCircleMulEquiv` |
| Sections 1, 4, 5.1 (Theorem 4.1, Theorem 1.2, Remark 4.2, Remark 4.3, Section 5.1) | [`CountingAndExamples.lean`](Papers/arxiv_2112_03663/CountingAndExamples.lean) | `normalizedSolutionsFor`, `pellCircleFiber`, `boolProdNormalizedSolutionsEquivFiber`, `pellUnitsProdSignsEquivFiber`, `natCard_normalizedSolutionsFor_eq_two_pow`, `theorem_numsols_posDefProperClass`, `theorem_numsols_classGroup`, `theorem_mainresult`, `remark_even_c_when_negD_mod_four_eq_one`, `remark_D_eq_one_units_and_symmetry`, `example_small_classNumber_le_two`, `example_D_210_elemTwoGroup_card_eight`, `example_D_26_not_elemTwoGroup_and_no_sol_five`, `example_D_34_card_four_not_elemTwoGroup` |
