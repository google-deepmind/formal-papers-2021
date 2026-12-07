# A New Ramanujan-Type Identity for $L(2k+1, \chi_1)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor statement discrepancies and typographical slips encountered while formalizing Shashi Chourasiya, Md Kashif Jamal, and Bibekananda Maji, *"A new Ramanujan-type identity for $L(2k+1,\chi_1)$"* (`arXiv:2112.09322`, `main.tex`). Each note cites the compiled location in `arXiv:2112.09322` and points to both a Lean counterexample on genuine intended-domain objects and the amended theorem proved under standard Lean axioms.

---

### 1. Corollary 2.4 (Eq. (2.7), `main.tex` lines 307–314, `arXiv:2112.09322`)

- **Source statement (`arXiv:2112.09322`, `main.tex` lines 307–314)**:
  For a prime $p$, the principal Dirichlet character $\chi_1$ modulo $p$, and any integer $k \ge 0$, Equation (2.7) displays
  $$L(4k+3, \chi_1) = \frac{2}{p-1}\sum_{n=1}^{\infty} a_n \left(\sum_{d \mid n} \frac{\chi_1(d)}{d^{4k+3}}\right) e^{-2n\pi/p} + \frac{2^{4k}}{2(p-1)}\left(\frac{\pi}{p}\right)^{4k+3} \sum_{j=1}^{k} (-1)^{j-1}(p^{2j}-1)(p^{4k+4-2j}-1)\frac{B_{2j}}{(2j)!}\frac{B_{4k+4-2j}}{(4k+4-2j)!}.$$
- **Explanation**:
  As stated on lines 306 and 616 of `main.tex`, Corollary 2.4 is obtained by setting $\alpha = \beta = \pi / p$ and replacing $k$ with $2k + 1$ in Theorem 2.3. Under $k \mapsto 2k + 1$, the upper limit of the finite Bernoulli sum becomes $2k + 1$ rather than $k$, and multiplying through by $(4\pi/p)^{2k+1} / (p - 1)$ yields the prefactor $\frac{2^{4k+2}}{p-1}\left(\frac{\pi}{p}\right)^{4k+3}$ rather than $\frac{2^{4k}}{2(p-1)}\left(\frac{\pi}{p}\right)^{4k+3}$ (matching Equation (2.4) at $p = 2$). At $(p, k) = (2, 0)$, the left-hand side is $\frac{7}{8}\zeta(3) > \frac{7}{8}$, whereas in the printed formula the finite sum over $1 \le j \le 0$ is empty and the infinite series is strictly less than $\frac{16}{27}$.
- **Lean counterexample & amended theorem (`Papers/arxiv_2112_09322/RamanujanCorollaries.lean`)**:
  - Counterexample at $(p, k) = (2, 0)$: `Papers.arxiv_2112_09322.not_lerch_char_analogue_as_printed`
  - Amended statement for all primes $p$ and integers $k \ge 0$: `Papers.arxiv_2112_09322.lerch_char_analogue`

---

### 2. Classical Eisenstein Series Remark after Corollary 2.5 (Eq. (2.8), `main.tex` lines 335–338, `arXiv:2112.09322`)

- **Source statement (`arXiv:2112.09322`, `main.tex` lines 335–338)**:
  Immediately after Corollary 2.5, the italicized remark writes *"Let $k \ge 0$ be a positive integer. For $\alpha, \beta > 0$ with $\alpha \beta = \pi^2$, we have"* followed by Equation (2.8):
  $$\alpha^{k+1}\sum_{n=1}^{\infty}\frac{n^{2k+1}}{e^{2n\alpha}-1} - (-\beta)^{k+1}\sum_{n=1}^{\infty}\frac{n^{2k+1}}{e^{2n\beta}-1} = \bigl(\alpha^{k+1} - (-\beta)^{k+1}\bigr)\frac{B_{2k+2}}{4k+4}.$$
- **Explanation**:
  In Corollary 2.5 (`ramanujan_char_analogue_neg`), the prime-character twist cancels the weight-$2$ quasimodular term, so the identity holds for all $k \ge 0$. In the untwisted classical identity (2.8), the wording *"Let $k \ge 0$ be a positive integer"* conflates $k \ge 1$ ("positive integer") with $k \ge 0$: Equation (2.8) holds as printed for every positive integer $k \ge 1$ (corresponding to modular Eisenstein series $E_{2k+2}$ of weight $2k + 2 \ge 4$), whereas at $k = 0$ the quasimodular $S$-transformation of $E_2$ contributes an additional $-\frac{1}{4}$ term on the right-hand side. In particular, at $k = 0$ and $\alpha = \beta = \pi$, the left-hand side of (2.8) is $\frac{\pi}{12} - \frac{1}{4}$ while the printed right-hand side is $\frac{\pi}{12}$.
- **Lean counterexample & amended theorems (`Papers/arxiv_2112_09322/RamanujanCorollaries.lean`)**:
  - Counterexample to Equation (2.8) without $-\frac{1}{4}$ at $k = 0, \alpha = \beta = \pi$: `Papers.arxiv_2112_09322.not_ramanujan_eisenstein_identity_at_zero`
  - Classical identity for all positive integers $k \ge 1$: `Papers.arxiv_2112_09322.ramanujan_eisenstein_identity`
  - Weight-$2$ quasimodular identity at $k = 0$ (with $-\frac{1}{4}$): `Papers.arxiv_2112_09322.ramanujan_eisenstein_identity_zero`

---

### 3. Conjecture 2.10 (`main.tex` line 405, `arXiv:2112.09322`)

- **Source statement (`arXiv:2112.09322`, `main.tex` line 405)**:
  *"If $2 \mid k$, then the polynomials $\mathfrak{R}_{2k+1, p}(z)$ and $(p z)^{2k} - 1$ have only common roots $z = \pm i / p$, and if $2 \nmid k$, they do have any common roots."*
- **Explanation**:
  The second clause omits the word *"not"* by a typographical slip (compare `main.tex` line 714 in the proof of Theorem 2.12: *"Again, if $2 \nmid k$, they do not have any common roots"*). For instance, at $(p, k) = (2, 1)$, $\mathfrak{R}_{3, 2}(z) = \frac{z^2}{4}$ vanishes only at $z = 0$, whereas $(2z)^2 - 1$ vanishes at $z = \pm \frac{1}{2}$, so the two polynomials share no complex roots. In this formalization, the intended statement of Conjecture 2.10 is proved unconditionally for all integers $p \ge 2$ and $k \ge 1$.
- **Lean counterexample & amended theorems (`Papers/arxiv_2112_09322/RamanujanPolynomials.lean`)**:
  - Absence of common roots at $(p, k) = (2, 1)$: `Papers.arxiv_2112_09322.not_exists_common_root_two_one`
  - Unconditional proofs for all $p \ge 2$ and $k \ge 1$: `Papers.arxiv_2112_09322.ramanujanTypePoly_common_roots_even`, `Papers.arxiv_2112_09322.ramanujanTypePoly_common_roots_odd`, `Papers.arxiv_2112_09322.ramanujanTypePoly_common_roots_uhp` (and prime specializations `ramanujanTypePoly_common_roots_even_prime`, `ramanujanTypePoly_common_roots_odd_prime`, `ramanujanTypePoly_common_roots_uhp_prime`)

## Source & Attribution

- **Title**: *A new Ramanujan-type identity for $L(2k+1,\chi_1)$*
- **Author(s)**: Shashi Chourasiya, Md Kashif Jamal, Bibekananda Maji
- **Copyright**: Copyright © 2022 Shashi Chourasiya, Md Kashif Jamal, Bibekananda Maji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09322 (`arXiv:2112.09322v1`); DOI: https://doi.org/10.1007/s11139-022-00661-6; *The Ramanujan Journal* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2112.09322` by Shashi Chourasiya, Md Kashif Jamal, and Bibekananda Maji. Every declaration is placed in `namespace Papers.arxiv_2112_09322`, re-exported through `Papers/arxiv_2112_09322.lean`, and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper generalizes Ramanujan's classical formula for $\zeta(2k+1)$ and the $p = 2$ Malurkar–Berndt identity to the principal Dirichlet $L$-function $L(2k+1, \chi_1)$ modulo an arbitrary prime $p$, lifts this identity to a modular transformation formula on the upper half-plane $\mathbb{H}$ analogous to Grosswald's 1972 formula, introduces the family of Ramanujan-type polynomials $\mathfrak{R}_{2k+1, p}(z)$, and establishes Gun–Murty–Rath-type transcendence bounds for special values of the character-weighted Lambert series $\mathfrak{F}_{2k+1, \chi_1}(z)$.

### Treatment of the Two Conjectures in Section 2.1

- **Conjecture 2.9**: Conjecture 2.9 proposes that for every prime $p$ and integer $k \ge 1$, all nonzero complex roots of $\mathfrak{R}_{2k+1, p}(z)$ are non-real, simple, and lie on $|z| = 1/p$ (while $z = 0$ has multiplicity $2$). Because the general unimodular-simplicity question remains open for $k \ge 3$ and $p \ge 3$, Conjecture 2.9 is formalized as the `Prop` predicate `RamanujanTypePolyRootConjecture p k` and proved unconditionally for $k = 1$ (`ramanujanTypePolyRootConjecture_one`) and $k = 2$ (`ramanujanTypePolyRootConjecture_two`). Its general unconditional structural properties — degree $2k$, root multiplicity $2$ at $z = 0$, absence of nonzero real roots, reciprocal symmetry of $\mathfrak{R}_{2k+1, p}(z/p)$, and all seven explicit polynomials in Table 1 — are proved for all $p \ge 2$ and $k \ge 1$.
- **Conjecture 2.10 and Theorem 2.12**: Conjecture 2.10 characterizes the common complex roots of $\mathfrak{R}_{2k+1, p}(z)$ and $(p z)^{2k} - 1$ (namely $\pm i / p$ when $2 \mid k$, and none when $2 \nmid k$). Using Bernoulli-coefficient monotonicity and unimodular root dominance, `RamanujanPolynomials.lean` proves Conjecture 2.10 unconditionally under standard Lean axioms for all integers $p \ge 2$ and $k \ge 1$ (`ramanujanTypePoly_common_roots_even`, `ramanujanTypePoly_common_roots_odd`, `ramanujanTypePoly_common_roots_uhp`). Consequently, Theorem 2.12 (`finite_and_ncard_grosswald_diff_not_transcendental_le`, `finite_and_ncard_grosswald_both_algebraic_le`) is proved unconditionally for all primes $p$ and all integers $k \ge 0$, without assuming any unproved conjecture hypothesis.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Preliminaries.lean` | Prime weight sequence $a_n$ (`ramanujanCoeffA`), character-twisted divisor sum $\sigma_{w, \chi}(n)$ (`charDivisorSigma`), upper-half-plane Lambert series $F_w(z)$ (`divisorLambertF`) and $\mathfrak{F}_{w, \chi_1}(z)$ (`grosswaldCharSeries`), three-term prime decomposition, $p = 2$ Fermi–Dirac reduction, principal $L$-function formulas modulo $p$, Lemma 3.1 (`gamma_mul_zeta_mul_zeta_shift`), and Lemma 3.2 (`tsum_ramanujanCoeffA_div_cpow_eq`). |
| `RamanujanPolynomials.lean` | Classical Ramanujan polynomial $R_{2k+1}(z)$ (`ramanujanPolynomial`), Ramanujan-type polynomial $\mathfrak{R}_{2k+1, p}(z)$ (`ramanujanTypePoly`) and $\mathfrak{R}_{2k+1, p}(z/p)$ (`ramanujanTypeScaledPoly`), reciprocal functional equation, coefficient signs, degree $2k$, origin multiplicity $2$, absence of nonzero real roots, Conjecture 2.9 (`RamanujanTypePolyRootConjecture`) + $k = 1, 2$ proofs, Table 1 evaluations, and unconditional proof of Conjecture 2.10. |
| `GrosswaldIdentity.lean` | Classical Grosswald identity Eq. (1.6) (`grosswald_identity`), prime-character Grosswald analogue Theorem 2.8 (`grosswald_char_analogue`), negative-odd-weight $S$-transformations via Eisenstein series $E_2$ and $E_{2m+2}$ (`divisorLambertF_neg_one_transform`, `divisorLambertF_neg_odd_of_pos_transform`, `grosswald_char_analogue_neg`), and weight-$1$ ($k = 0$) logarithmic transformations (`divisorLambertF_one_neg_inv_sub`, `grosswaldCharSeries_one_neg_inv_sub`). |
| `RamanujanIdentities.lean` | Section 1 classical identities — Euler's $\zeta(2k)$ formula (`euler_zeta_even`), Ramanujan's odd-zeta formula for $k \in \mathbb{Z} \setminus \{0\}$ (`ramanujan_odd_zeta_identity`), Lerch's $\zeta(4k+3)$ formula (`lerch_zeta_four_mul_add_three`), and Ramanujan's $\tan \cdot \tanh$ partial-fraction expansion (`ramanujan_tan_mul_tanh`) — together with Theorem 2.1 + Remark 1 (`malurkar_berndt_ramanujan_identity`) and Theorem 2.3 (`ramanujan_char_analogue`). |
| `RamanujanCorollaries.lean` | Remark 2 (`malurkar_berndt_tanh_identity`), Corollary 2.2 (`tsum_tanh_odd_pi_div_two`), Eq. (2.4) (`lerch_analogue_zeta_four_mul_add_three`), Corollary 2.4 (`lerch_char_analogue` + counterexample `not_lerch_char_analogue_as_printed`), Corollary 2.5 (`ramanujan_char_analogue_neg`), Eq. (2.8) (`ramanujan_eisenstein_identity`, `ramanujan_eisenstein_identity_zero`, `not_ramanujan_eisenstein_identity_at_zero`), Theorem 2.6 (`ramanujan_char_analogue_zero`), Corollary 2.7 (`dedekind_fermi_dirac_analogue`), and Eq. (2.11) (`dedekind_eta_log_identity`). |
| `Transcendence.lean` | Transcendence over $\mathbb{Q}$ of $\zeta(2k)$ (`transcendental_riemannZeta_even`) and of the Corollary 2.2 $\tanh$ series (`transcendental_tsum_tanh_odd_pi_div_two`), normalized Grosswald quotient $\mathfrak{G}_{2k+1, \chi_1}(z)$ (`grosswaldQuotientG`), Proposition 2.11 (`finite_and_ncard_algebraic_grosswaldQuotientG_le_one`), unconditional Theorem 2.12 (`finite_and_ncard_grosswald_diff_not_transcendental_le`, `finite_and_ncard_grosswald_both_algebraic_le`), and $k = 0$ / even-$k$ sharpness witnesses. |

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2112.09322`) | Lean Declaration(s) in `Papers.arxiv_2112_09322` |
|:--- |:--- |
| Section 1, Eq. (1.1) & transcendence of $\zeta(2k)$ | `euler_zeta_even`, `transcendental_riemannZeta_even` |
| Section 1, Eq. (1.2) | `ramanujan_odd_zeta_identity` |
| Section 1, Eq. (1.3) | `lerch_zeta_four_mul_add_three` |
| Section 1, Eq. (1.6) | `divisorLambertF`, `grosswald_identity`, `grosswald_identity_sum` |
| Section 1, Eq. (1.7) | `ramanujanPolynomial` |
| Section 1, Eq. (1.10) | `ramanujan_tan_mul_tanh` |
| Section 2, Theorem 2.1 (Eq. (2.1)) & Remark 1 | `malurkar_berndt_ramanujan_identity_pos`, `malurkar_berndt_ramanujan_identity` |
| Section 2, Remark 2 (Eq. (2.2)) | `malurkar_berndt_tanh_identity` |
| Section 2, Corollary 2.2 (Eq. (2.3)) & transcendence | `tsum_tanh_odd_pi_div_two`, `transcendental_tsum_tanh_odd_pi_div_two` |
| Section 2, Eq. (2.4) | `lerch_analogue_zeta_four_mul_add_three` |
| Section 2, Theorem 2.3 (Eqs. (2.5)–(2.6)) | `ramanujanCoeffA`, `ramanujan_char_analogue_pos`, `ramanujan_char_analogue` |
| Section 2, Corollary 2.4 (Eq. (2.7)) | `lerch_char_analogue`, `not_lerch_char_analogue_as_printed` |
| Section 2, Corollary 2.5 | `ramanujan_char_analogue_neg` |
| Section 2, Eq. (2.8) | `ramanujan_eisenstein_identity`, `ramanujan_eisenstein_identity_zero`, `not_ramanujan_eisenstein_identity_at_zero` |
| Section 2, Theorem 2.6 (Eq. (2.9)) | `ramanujan_char_analogue_zero` |
| Section 2, Corollary 2.7 (Eq. (2.10)) | `dedekind_fermi_dirac_analogue` |
| Section 2, Remark (Eq. (2.11)) | `dedekind_eta_log_identity` |
| Section 2.1, Theorem 2.8 (Eqs. (2.12)–(2.13)) | `charDivisorSigma`, `grosswaldCharSeries`, `grosswald_char_analogue`, `grosswald_char_analogue_sum` |
| Section 2.1, Eq. (2.14) | `ramanujanTypePoly`, `ramanujanTypeScaledPoly` |
| Section 2.1, Conjecture 2.9 | `RamanujanTypePolyRootConjecture`, `ramanujanTypePolyRootConjecture_one`, `ramanujanTypePolyRootConjecture_two`, `natDegree_ramanujanTypePoly`, `rootMultiplicity_zero_ramanujanTypePoly`, `aeval_real_ramanujanTypePoly_eq_zero_iff` |
| Section 2.1, Conjecture 2.10 | `ramanujanTypePoly_common_roots_even`, `ramanujanTypePoly_common_roots_odd`, `ramanujanTypePoly_common_roots_uhp`, `not_exists_common_root_two_one` |
| Section 2.1, Proposition 2.11 (Eq. (2.15)) | `grosswaldQuotientG`, `grosswaldQuotientG_eq`, `subsingleton_algebraic_grosswaldQuotientG`, `finite_and_ncard_algebraic_grosswaldQuotientG_le_one` |
| Section 2.1, Theorem 2.12 (Eq. (2.16)) | `parityDelta`, `grosswaldDiff`, `finite_and_ncard_grosswald_diff_not_transcendental_le`, `finite_and_ncard_grosswald_diff_isAlgebraic_le`, `finite_and_ncard_grosswald_both_algebraic_le`, `grosswald_diff_isAlgebraic_zero_eq_singleton` |
| Section 3, Lemma 3.1 | `gamma_mul_zeta_mul_zeta_shift` |
| Section 3, Lemma 3.2 | `summable_ramanujanCoeffA_div_cpow`, `tsum_ramanujanCoeffA_div_cpow_eq` |
| Section 5, Reciprocal property & Table 1 | `ramanujanTypeScaledPoly_reciprocal`, `ramanujanTypeScaledPoly_two_one` through `ramanujanTypeScaledPoly_seven_four` |

## Statement Notes

Three minor typographical and boundary notes encountered in `arXiv:2112.09322` (in Corollary 2.4, Equation (2.8), and Conjecture 2.10), together with their Lean counterexample witnesses and amended theorems, are documented in `## Formalization Notes`.
