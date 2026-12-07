# Formalization of `arXiv:2111.04660v3`: First-Degree Prime Ideals of Composite Extensions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled mathematical statement discrepancies identified while formalizing
Giordano Santilli and Daniele Taufer, *First-degree prime ideals of composite extensions*
(`arXiv:2111.04660v3`, DOI `10.1515/jmc-2024-0036`, `main.tex`).
Each entry below cites the exact compiled location, summarizes the mathematical issue, references
the compiling counterexample in `Papers.arxiv_2111_04660`, and notes the sharp amended theorem.

---

### 1. Spurious Sign Factor in Additive Resultant Symmetry (Remark 2.7)

- **Source location**: `main.tex`, lines 237–244 (Remark 2.7, after Proposition 2.6 in Section 2.1).
- **Source statement**:
  $$R\big(g(y - x), f(x)\big) = (-1)^{nm} R_{f,g}(y) = R_{g,f}(y).$$
- **Note**: The first equality $R(g(y - x), f(x)) = (-1)^{nm} R_{f,g}(y)$ holds in full
  generality (`resultant_comp_C_X_sub_X_left`). However, replacing $f(x)$ with $f(y - x)$ via
  the reflection $x \mapsto y - x$ introduces another $(-1)^{nm}$ sign factor (since
  $f(y - x) = (-1)^n \prod_i (x - (y - \alpha_i))$ and each root difference negates), so the signs
  cancel and $R_{g,f}(y) = R_{f,g}(y)$ unconditionally. When $nm$ is odd and $R_{f,g} \neq 0$,
  $(-1)^{nm} R_{f,g}(y) \neq R_{g,f}(y)$.
- **Counterexample (`Papers/arxiv_2111_04660/Resultant.lean`)**:
  `not_forall_neg_one_pow_mul_addResultant_eq_comm` exhibits $f(x) = x - 1$, $g(x) = x - 2$
  over $\mathbb{Q}$ ($n = m = 1$), where $R_{f,g}(y) = R_{g,f}(y) = y - 3$ whereas
  $(-1)^1 R_{f,g}(y) = 3 - y$.
- **Formalization**: `addResultant_comm` proves `g.addResultant f = f.addResultant g` over any
  commutative ring, alongside `resultant_comp_C_X_sub_X_left`.

---

### 2. Missing Nonvanishing Condition Modulo $p$ in Splitting-Field Degree Divisibility (Proposition 3.9)

- **Source location**: `main.tex`, lines 440–465 (Proposition 3.9 in Section 3.2).
- **Source statement**: Let $f \in \mathbb{Z}[x]$ with splitting field $L/\mathbb{Q}$, $p$ a
  rational prime, and $h \in \mathbb{F}_p[x]$ an irreducible factor of $f \bmod p$; then
  $\deg h \mid [L : \mathbb{Q}]$.
- **Note**: The statement omits the nonvanishing hypothesis $f \bmod p \neq 0$. Whenever
  $p \mid f$ in $\mathbb{Z}[x]$, $f \bmod p = 0$ is divisible in $\mathbb{F}_p[x]$ by irreducible
  polynomials $h$ of every positive degree.
- **Counterexample (`Papers/arxiv_2111_04660/SplittingDegree.lean`)**:
  `not_forall_natDegree_dvd_finrank_splittingField` exhibits $f(x) = 2(x - 1) \in \mathbb{Z}[x]$,
  $p = 2$, and $h(x) = x^2 + x + 1 \in \mathbb{F}_2[x]$: $f \neq 0$, $h$ is irreducible, and
  $h \mid 0 = f \bmod 2$, yet $L = \mathbb{Q}$ has $[L : \mathbb{Q}] = 1$ while $\deg h = 2 \nmid 1$.
- **Formalization**: `natDegree_dvd_finrank_splittingField_of_irreducible_dvd_mod` adds the
  hypothesis `f.map (Int.castRingHom (ZMod p)) ≠ 0`, and
  `natDegree_dvd_finrank_splittingField_of_monic` proves the unconditional specialization when $f$
  is monic.

---

### 3. Principal-Ideal Intersection When $\mathbb{Z}[\alpha + \beta] \subsetneq \mathbb{Z}[\alpha, \beta]$ (Theorem 4.1)

- **Source location**: `main.tex`, lines 535–629 (Theorem 4.1 in Section 4).
- **Source statement**: For linearly disjoint number fields $\mathbb{Q}(\alpha)$ and
  $\mathbb{Q}(\beta)$ and coprime $e, d \in \mathbb{Z}$, letting
  $I = (e + d(\alpha + \beta))\mathbb{Z}[\alpha + \beta]$, the intersection satisfies
  $I \cap \mathbb{Z}[\alpha] = (\chi_\alpha)\mathbb{Z}[\alpha]$.
- **Note**: The forward inclusion $I \cap \mathbb{Z}[\alpha] \subseteq (\chi_\alpha)\mathbb{Z}[\alpha]$
  holds unconditionally (`mem_span_subringGen_of_mem_span_linearGen`). However, the proof of the
  reverse inclusion $(\supseteq)$ relies on $\chi_\alpha$ being an integral multiple of
  $\xi = e + d(\alpha + \beta)$ inside $\mathbb{Q}(\alpha, \beta)$ (specifically inside
  $\mathbb{Z}[\alpha, \beta]$), which does not place $\chi_\alpha$ inside
  $\xi\mathbb{Z}[\alpha + \beta]$ when $\mathbb{Z}[\alpha + \beta] \subsetneq \mathbb{Z}[\alpha, \beta]$.
- **Counterexample (`Papers/arxiv_2111_04660/PrincipalIntersection.lean`)**:
  `sqrt_two_sqrt_five_not_mem_span_linearGen` and `not_forall_subringGen_mem_span_linearGen` use
  $\alpha = \sqrt{2}$, $\beta = \sqrt{5}$, and $e = d = 1$. Here $\mathbb{Q}(\sqrt{2})$ and
  $\mathbb{Q}(\sqrt{5})$ are linearly disjoint and $\chi_\alpha = (1 + \sqrt{2})^2 - 5 =
  (1 + \sqrt{2} + \sqrt{5})(1 + \sqrt{2} - \sqrt{5})$, yet the cofactor
  $1 + \sqrt{2} - \sqrt{5}$ does not lie in $\mathbb{Z}[\sqrt{2} + \sqrt{5}]$, so
  $\chi_\alpha \notin I$.
- **Formalization**: `comap_span_adjoin_pair_eq_span_subringGen` establishes the exact equality
  $(e + d(\alpha + \beta))\mathbb{Z}[\alpha, \beta] \cap \mathbb{Z}[\alpha] =
  (\chi_\alpha)\mathbb{Z}[\alpha]$ unconditionally, and
  `comap_span_linearGen_eq_span_subringGen_of_adjoin_eq` proves $I \cap \mathbb{Z}[\alpha] =
  (\chi_\alpha)\mathbb{Z}[\alpha]$ under the additional hypothesis
  $\mathbb{Z}[\alpha + \beta] = \mathbb{Z}[\alpha, \beta]$.

---

### 4. Subring Typo and Containment vs. Multiplicative Divisibility in Theorem 4.3

- **Source location**: `main.tex`, lines 649–674 (Theorem 4.3 in Section 4).
- **Discrepancies**:
  1. **Minor subring typo (`main.tex:651`)**: The statement writes
     "`$(s, p)$ be a first-degree prime of $\mathbb{Z}[\alpha]$ dividing $I_\beta$`" in place of
     $\mathbb{Z}[\beta]$.
  2. **Containment vs. ideal divisibility in non-maximal orders**: The proof verifies the
     congruence $e + d(r + s) \equiv 0 \pmod{p}$, proving ideal containment $I \subseteq (r + s, p)$
     in $\mathbb{Z}[\alpha + \beta]$. In non-maximal monogenic orders $\mathbb{Z}[\alpha + \beta]$,
     prime containment $I \subseteq P$ need not imply multiplicative ideal factorization
     $P \mid I$ (i.e. $I = P \cdot J$ for some ideal $J \subseteq \mathbb{Z}[\alpha + \beta]$)
     at primes dividing the conductor.
- **Counterexample (`Papers/arxiv_2111_04660/ExceptionalDivisibility.lean`)**:
  `not_forall_combination_dvd_span_linearGen_of_non_dedekind` takes $\alpha = i$
  ($f = x^2 + 1$), $\beta = \sqrt{3}$ ($g = x^2 - 3$), $e = 2$, $d = 1$, $p = 2$, $r = 1$,
  $s = 1$. Both subring divisibilities $(1, 2) \mid (\chi_\alpha)\mathbb{Z}[i]$ and
  $(1, 2) \mid (\chi_\beta)\mathbb{Z}[\sqrt{3}]$ hold, $(1, 1)$ is not exceptional, and
  $I = (2 + i + \sqrt{3})\mathbb{Z}[i + \sqrt{3}] \subseteq P = (2, i + \sqrt{3})$, yet
  $P \nmid I$ in $\mathrm{Ideal}\,\mathbb{Z}[i + \sqrt{3}]$ (the quotient
  $(2 + i + \sqrt{3})/2 = 1 + (i + \sqrt{3})/2$ generates a proper overorder containing a
  splitting quadratic residue-field map over $\mathbb{F}_4$).
- **Adjusted formulations (`Papers/arxiv_2111_04660/Divisibility.lean`)**:
  `span_linearGen_le_combination_of_not_exceptional` and
  `span_subringGen_le_of_span_linearGen_le_combination` prove the general order-ideal containment
  statements (`I ≤ P`), while `combination_dvd_span_linearGen_of_not_exceptional`,
  `dvd_span_subringGen_left_of_combination_dvd_span_linearGen`, and
  `dvd_span_subringGen_right_of_combination_dvd_span_linearGen` prove multiplicative divisibility
  (`P ∣ I`) under `IsDedekindDomain` on the relevant monogenic order.

---

### 5. Missing Hypotheses in Degree-$2m$ Galois Correspondence (Proposition 4.9)

- **Source location**: `main.tex`, lines 755–786 (Proposition 4.9 in Section 4).
- **Source statement**: For $m$ odd, $\mathbb{Q}(\theta)/\mathbb{Q}$ Galois of degree $2m$ with
  subfields $\mathbb{Q}(\alpha)$ of degree $2$ and $\mathbb{Q}(\beta)$ of degree $m$, and
  coprime $d, e \in \mathbb{Z}$, either $I \cap \mathbb{Z}[\alpha] = (0)$ or the first-degree
  primes of $\mathbb{Z}[\theta]$ dividing $I$ are precisely the combinations of first-degree
  primes of $\mathbb{Z}[\alpha]$ and $\mathbb{Z}[\beta]$ dividing $I \cap \mathbb{Z}[\alpha]$ and
  $I \cap \mathbb{Z}[\beta]$.
- **Discrepancies**:
  1. **Normality of $\mathbb{Q}(\beta)/\mathbb{Q}$**: While every quadratic extension
     $\mathbb{Q}(\alpha)/\mathbb{Q}$ is normal (`normal_of_finrank_eq_two`), $\mathbb{Q}(\theta)/\mathbb{Q}$
     being Galois of degree $2m$ does not force the degree-$m$ subfield $\mathbb{Q}(\beta)/\mathbb{Q}$
     to be normal (for instance when $\mathrm{Gal}(\mathbb{Q}(\theta)/\mathbb{Q}) \simeq S_3$ for
     $m = 3$).
  2. **Content divisibility $p \mid \chi_\alpha$ in $\mathbb{Z}[\alpha]$**: Even when both
     $\mathbb{Q}(\alpha)/\mathbb{Q}$ and $\mathbb{Q}(\beta)/\mathbb{Q}$ are normal and
     $I \cap \mathbb{Z}[\alpha] \neq (0)$ (equivalently $\chi_\alpha \neq 0$), a prime $p$ can
     divide $\chi_\alpha$ in $\mathbb{Z}[\alpha]$, causing $\mathrm{ev}_{\alpha \mapsto w}(\chi_\alpha) \equiv 0 \pmod{p}$
     for every $w \in \mathbb{F}_p$ and allowing exceptional pairs to occur.
  3. **Ideal-intersection vs. $(\chi_\alpha)$ correspondence**: As in Theorem 4.1,
     identifying $(\chi_\alpha)\mathbb{Z}[\alpha]$ and $(\chi_\beta)\mathbb{Z}[\beta]$ with
     $I \cap \mathbb{Z}[\alpha]$ and $I \cap \mathbb{Z}[\beta]$ requires
     $\mathbb{Z}[\alpha + \beta] = \mathbb{Z}[\alpha, \beta]$.
- **Counterexamples (`Papers/arxiv_2111_04660/DegreeSixGalois.lean`)**:
  - `ex_prop_case6_s3_counterexample` and `not_forall_prop_case6_s3`: for $f = x^2 + 3$
    ($\alpha = i\sqrt{3}$), $g = x^3 - 2$, $e = -1$, $d = 1$, $p = 5$,
    $\mathbb{Q}(\alpha + \beta)/\mathbb{Q}$ is Galois of degree $6$,
    $100 \in I \cap \mathbb{Z}[\alpha] \neq (0)$, and $(1, 5)$ is a first-degree prime of
    $\mathbb{Z}[\alpha + \beta]$ containing $I$, yet $\mathbb{Z}[\alpha]$ has no first-degree
    prime of norm $5$.
  - `ex_prop_case6_content_counterexample` and `not_forall_prop_case6_ideal_le`: for
    $f = x^2 + 1$, $g = x^3 + x^2 - 2x - 1$, $e = -2$, $d = 1$, $p = 13$, both $\mathbb{Q}(\alpha)$
    and $\mathbb{Q}(\beta)$ are normal (with $\mathbb{Q}(\alpha + \beta)/\mathbb{Q}$ abelian
    Galois of degree $6$), $\chi_\alpha = 13\alpha$, $-169 \in I \cap \mathbb{Z}[\alpha] \neq (0)$,
    $(5, 13) \supseteq (\chi_\alpha)$, and $(7, 13) \supseteq (\chi_\beta)$, yet
    $(5 + 7, 13) \subseteq \mathbb{Z}[\alpha + \beta]$ does not contain $I$.
- **Adjusted formulations (`Papers/arxiv_2111_04660/DegreeSixGalois.lean`)**:
  `prop_case6_iff_of_not_dvd_chi` proves the prime-local equivalence assuming `Normal ℚ ℚ⟮β⟯` and
  `chi_α ∉ (p)ℤ[α]`, and `prop_case6_global_iff` proves the global equivalence with
  $I \cap \mathbb{Z}[\alpha]$ and $I \cap \mathbb{Z}[\beta]$ adding $\mathbb{Z}[\alpha + \beta] =
  \mathbb{Z}[\alpha, \beta]$ and `∀ p, p.Prime → chi_α ∉ (p)ℤ[α]`, verified jointly on
  $f = x^2 - x - 1$, $g = x^3 - 3x + 1$, $e = d = 1$, $p = 19$ in `degree_six_monogenic_galois_witness`.

## Source & Attribution

- **Title**: *First-degree prime ideals of composite extensions*
- **Author(s)**: Giordano Santilli, Daniele Taufer
- **Copyright**: Copyright © 2021 Giordano Santilli, Daniele Taufer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.04660 (`arXiv:2111.04660v3`); DOI: https://doi.org/10.1515/jmc-2024-0036; J. Math. Cryptol., vol. 19, No. 1, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory contains a formalization of the mathematical definitions, lemmas, propositions,
theorems, corollaries, and concrete algebraic examples in
`main.tex` (`arXiv:2111.04660v3`), built on `Mathlib`, `TauCeti`,
and `PaperLib.FieldTheory.Minpoly.Resultant` strictly inside `namespace Papers.arxiv_2111_04660`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical scope**:
  - **Section 2 (`Resultant.lean`, `LinearDisjoint.lean`)**: row-shifted Sylvester matrix
    definition and determinant bridge, resultant split root-difference and evaluation products,
    common-root vanishing criterion, additive resultant $R_{f,g}(y)$ and symmetry, subalgebra
    linear-disjointness TFAE, number-field composite degree and normality criteria, primitive
    generation $\mathbb{Q}(\alpha, \beta) = \mathbb{Q}(\alpha + \beta)$, and binary minimal
    polynomial $R_{f,g}$.
  - **Section 3 (`FirstDegreePrimes.lean`, `SplittingDegree.lean`, `Combination.lean`)**:
    first-degree prime ideals of monogenic orders $\mathbb{Z}[\theta]$, modular evaluation
    isomorphism and bijection with roots modulo $p$, splitting-field degree divisibility by local
    irreducible factor degrees, prime-ideal combination (forward and simple-root / normal-coprime
    converses), and the necessity counterexamples (`example_only_one_normal`,
    `example_non_coprime_normal`).
  - **Section 4 (`PrincipalIntersection.lean`, `Divisibility.lean`,
    `ExceptionalDivisibility.lean`, `DegreeSixGalois.lean`)**: principal-ideal intersection with
    $\mathbb{Z}[\alpha]$ (`chiPoly`, `subringGen`, $\mathbb{Z}[\alpha, \beta]$ vs
    $\mathbb{Z}[\alpha + \beta]$), relative and rational norm equalities, affine shift involution
    `shiftMap`, exceptional divisibility characterization, bottom-up and top-down divisibility
    (order-ideal containment and Dedekind ideal divisibility forms), the biquadratic exceptional
    case, concrete exceptional witness (`f = X^3 + X^2 + X + 19`, `g = X^4 - 6X^2 - 7X + 5`,
    `p = 11`), non-maximal order counterexample (`α = i`, `β = √3`, `p = 2`), and sharp
    prime-local and global degree-$2m$ Galois repairs with explicit $S_3$, abelian content, and
    monogenic degree-6 Galois witnesses.
  - **Section 5 algebraic core (`LinearDisjoint.lean`, `Combination.lean`)**: `iteratedAddResultant`,
    multi-field compositum primitive generation (`iSup_adjoin_eq_adjoin_sum_of_finrank_eq_prod`),
    minimal polynomial `minpoly_int_sum_eq_iteratedAddResultant`, and iterated combination
    `isFirstDegreePrime_firstDegreePrimeIdeal_sum`.
- **Non-theorem content outside scope**: Empirical Magma benchmark timings, asymptotic
  complexity estimates, Prime Number Theorem heuristics, and finite-field square-free density
  commentary (`main.tex`, Remark 3.7 and Sections 5.1–5.3 experimental
  tables/figures, `MagmaCode.m`) are computational performance evaluations rather than proved
  mathematical theorems in the source.
- **Discrepancy repairs**: Five compiled statement discrepancies (sign slip in Remark 2.7,
  omitted $f \bmod p \neq 0$ in Proposition 3.9, $\mathbb{Z}[\alpha + \beta]$ vs
  $\mathbb{Z}[\alpha, \beta]$ in Theorem 4.1, order-ideal containment vs
  multiplicative divisibility + subring typo in Theorem 4.3, and missing
  normality / $p \nmid \chi_\alpha$ / joint-ring hypotheses in Proposition 4.9)
  are shown not to hold as stated via counterexample and proved in sharp amended form; see
  `## Formalization Notes`.

---

## Module Map

| File | Paper section(s) | Key declarations |
|:--- |:--- |:--- |
| [`../arxiv_2111_04660.lean`](Papers/arxiv_2111_04660/) | All | Top-level umbrella re-exporting all submodules |
| [`Resultant.lean`](Papers/arxiv_2111_04660/Resultant.lean) | Sec. 2.1 | `sylvesterRowShifted`, `det_sylvesterRowShifted_eq_resultant`, `resultant_eq_prod_roots_sub_of_split`, `resultant_eq_zero_iff_exists_common_root`, `eval_addResultant`, `addResultant_comm`, `not_forall_neg_one_pow_mul_addResultant_eq_comm` |
| [`LinearDisjoint.lean`](Papers/arxiv_2111_04660/LinearDisjoint.lean) | Sec. 2.2, 5.1, 5.3 | `linearDisjoint_tfae`, `linearDisjoint_iff_finrank_sup`, `linearDisjoint_iff_inf_eq_bot_of_normal`, `adjoin_sup_adjoin_eq_adjoin_add`, `minpoly_int_add_eq_addResultant_of_linearDisjoint`, `iteratedAddResultant`, `minpoly_int_sum_eq_iteratedAddResultant` |
| [`FirstDegreePrimes.lean`](Papers/arxiv_2111_04660/FirstDegreePrimes.lean) | Sec. 3.1 | `IsFirstDegreePrime`, `firstDegreePrimeIdeal`, `adjoinEvalZMod`, `ker_adjoinEvalZMod`, `firstDegreePrimeEquiv` |
| [`SplittingDegree.lean`](Papers/arxiv_2111_04660/SplittingDegree.lean) | Sec. 3.2 (Prop. 3.9) | `not_forall_natDegree_dvd_finrank_splittingField`, `natDegree_dvd_finrank_splittingField_of_irreducible_dvd_mod`, `natDegree_dvd_finrank_splittingField_of_monic` |
| [`Combination.lean`](Papers/arxiv_2111_04660/Combination.lean) | Sec. 3, 5.3 | `isFirstDegreePrime_combination`, `isFirstDegreePrime_firstDegreePrimeIdeal_sum`, `IsFirstDegreeCombination`, `exists_combination_of_rootMultiplicity_eq_one`, `exists_combination_of_normal_of_coprime`, `example_only_one_normal`, `example_non_coprime_normal` |
| [`PrincipalIntersection.lean`](Papers/arxiv_2111_04660/PrincipalIntersection.lean) | Sec. 4 (Thm. 4.1, Lem. 4.8) | `chiPoly`, `linearGen`, `subringGen`, `mem_span_subringGen_of_mem_span_linearGen`, `comap_span_adjoin_pair_eq_span_subringGen`, `sqrt_two_sqrt_five_not_mem_span_linearGen`, `norm_rel_linearGen_eq_subringGen`, `norm_rat_linearGen_eq_norm_subringGen` |
| [`Divisibility.lean`](Papers/arxiv_2111_04660/Divisibility.lean) | Sec. 4 (Thm. 4.3, Rem. 4.5, Thm. 4.6) | `shiftMap`, `IsExceptionalDivisibilityPair`, `span_linearGen_le_combination_of_not_exceptional`, `combination_dvd_span_linearGen_of_not_exceptional`, `isExceptionalDivisibilityPair_X_sq_sub_C_iff`, `span_subringGen_le_of_span_linearGen_le_combination`, `dvd_span_subringGen_left_of_combination_dvd_span_linearGen`, `dvd_span_subringGen_right_of_combination_dvd_span_linearGen` |
| [`ExceptionalDivisibility.lean`](Papers/arxiv_2111_04660/ExceptionalDivisibility.lean) | Sec. 4 (Thm. 4.3, Ex. 4.4) | `not_forall_combination_dvd_span_linearGen_of_non_dedekind`, `example_exceptional_divisibility` |
| [`DegreeSixGalois.lean`](Papers/arxiv_2111_04660/DegreeSixGalois.lean) | Sec. 4 (Prop. 4.9) | `ex_prop_case6_s3_counterexample`, `not_forall_prop_case6_s3`, `ex_prop_case6_content_counterexample`, `not_forall_prop_case6_ideal_le`, `prop_case6_iff_of_not_dvd_chi`, `prop_case6_global_iff`, `degree_six_monogenic_galois_witness` |
