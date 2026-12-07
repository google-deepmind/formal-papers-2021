# Formalization of `arXiv:2108.03088v1`: *The Differential Spectrum of the Power Mapping $x^{p^n - 3}$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms of every definition, lemma,
theorem, corollary, remark formula, and worked example in:

> Haode Yan, Yongbo Xia, Chunlei Li, Tor Helleseth, Maosheng Xiong, and Jinquan Luo,
> *The Differential Spectrum of the Power Mapping $x^{p^n - 3}$*, `arXiv:2108.03088v1`
> (`main.tex`; published in *IEEE Transactions on Information Theory*,
> DOI: https://doi.org/10.1109/tit.2022.3162334).

## Formalization Notes

Statement discrepancies encountered while formalizing `main.tex`
(*The Differential Spectrum of the Power Mapping $x^{p^n - 3}$* by H. Yan, Y. Xia, C. Li,
T. Helleseth, M. Xiong, and J. Luo; `arXiv:2108.03088v1`) under standard Lean axioms are
recorded below with compiling Lean 4 counterexamples and sharp amended theorems inside
`namespace Papers.arxiv_2108_03088`.

---

### Note 1 — Boundary Exponent $d = 3^1 - 3 = 0$ at $(p, n) = (3, 1)$

1. **Source location (`main.tex`)**:
   - Line 213 (*"By setting $\frac{1}{0} = 0$, the above power mapping can be rewritten as
     $F(x) = x^{-2}$"*), line 136 (*"where $p$ is a prime number and $n$ is a positive integer"*),
     and line 275 (*"From now on, we always assume that $p$ is an odd prime"*): applied without
     excluding $(p, n) = (3, 1)$ in:
     - Equation (10) (lines 520–524)
     - Lemma 5 (lines 589–590)
     - Theorem 7 (lines 688–690)
     - Section IV.B $N(0) = 1$ and Equation (25) (lines 755 and 767–769)
     - Theorem 12 (Equations (28) and (29), lines 823–834)
     - Theorem 15 (lines 1000–1010, when substituting the closed-form formulas of Theorems 7 and 12
       into Equation (37))
     - Corollary 16(i) (lines 1029–1035, which omits the $n > 1$ condition that Theorem 1(iii)
       explicitly states on line 210).

2. **Mathematical counterexample**:
   When $p = 3$ and $n = 1$ ($p \ge 3$ odd prime, $n \ge 1$ positive integer), the exponent is
   $d = 3^1 - 3 = 0$. Under standard polynomial/monomial exponentiation $x^0 = 1$ for all
   $x \in \mathbb{F}_3$ (including $0^0 = 1$, whereas $x \mapsto x^{-2}$ under $0^{-1} = 0$ maps
   $0 \mapsto 0$), the power mapping $F(x) = x^{3^1 - 3}$ on $\mathbb{F}_3$ is the constant
   function $x \mapsto 1$. Consequently, $\mathbb{D}_1 F(x) = 1 - 1 = 0$ for all
   $x \in \mathbb{F}_3$, so:
   - $N(0) = \delta_F(1, 0) = 3 \neq 1$, and $N(\pm 1) = 0 \neq 1 + T_{\pm 1} = 1$ (since
     $T_1 = 0$ on $\mathbb{F}_3$).
   - The differential frequencies of $F$ are
     $[\omega_0, \omega_1, \omega_2, \omega_3, \omega_4, \omega_5] = [2, 0, 0, 1, 0, 0]$, so
     $\omega_3 = 1 \neq 0$ (counterexample to Theorem 12) and $\omega_0 = 2 \neq 0$, $\omega_1 = 0 \neq 3$
     (counterexample to Corollary 16(i) and the closed-form substitution in Theorem 15).
   - For the alternating system $x_1 - x_2 + x_3 - x_4 = 0$, $x_1^0 - x_2^0 + x_3^0 - x_4^0 = 0$
     over $\mathbb{F}_3$, the second equation holds identically, giving
     $|\mathcal{M}_1 \cap \mathcal{M}_3| = 3 \neq 1$ (counterexample to Eq. (10)),
     $|\mathcal{M}_i| = 9 \neq 5$ (counterexample to Lemma 5), and $M = |\mathcal{M}| = 27 \neq 15$
     (counterexample to Theorem 7).
   - By contrast, Lemma 4, Eq. (11), Lemma 6 (where all coordinates are nonzero so
     $x_i^0 = 1 = x_i^{-2}$, giving $|\mathcal{M}^\circ| = 6$), Theorem 1(ii)
     ($1 \le \delta(F) = 3 \le 5$), Eqs. (21)–(22), Theorem 9 ($\omega_5 = 0$), Lemma 13,
     Theorem 14 ($\omega_2 = 0$), Eq. (37) (in terms of actual $M, \omega_2, \omega_3, \omega_5$),
     and Corollary 16(ii)–(iii) (where $n > 0$ even forces $n \ge 2$, hence $3^n \ge 9 > 3$) all
     hold without any restriction.

3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2108_03088.diffEntry_powerSubThree_three_one_zero_ne_one` and
     `Papers.arxiv_2108_03088.diffEntry_powerSubThree_three_one_one_ne`
     (`Papers/arxiv_2108_03088/QuarticRoots.lean`)
   - `Papers.arxiv_2108_03088.natCard_inter_alternatingCoordZeroSet_three_one_zero_two_ne_one`
     (`Papers/arxiv_2108_03088/AlternatingSystem.lean`)
   - `Papers.arxiv_2108_03088.natCard_alternatingCoordZeroSet_three_one_ne`,
     `Papers.arxiv_2108_03088.alternatingDiffCount_powerSubThree_three_one_ne`,
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_three_one_three_ne_ite`, and
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_three_one_three_rat_ne`
     (`Papers/arxiv_2108_03088/Frequencies.lean`)
   - `Papers.arxiv_2108_03088.diffSpectrum_powerSubThree_three_one_closed_ne` and
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_three_one_zero_ne_cor16`
     (`Papers/arxiv_2108_03088/Spectrum.lean`).

4. **Sharp amended Lean theorems**:
   Every affected statement holds for `Papers.arxiv_2108_03088.invSqMap` ($x \mapsto x^{-2}$
   under $0^{-1} = 0$) over every finite field of odd characteristic (including $\mathbb{F}_3$),
   and holds for `Papers.arxiv_2108_03088.powerSubThree p n` ($x \mapsto x^{p^n - 3}$) under the
   sharp condition `3 < p ^ n` (equivalently `(p, n) ≠ (3, 1)` for odd prime $p$ and $n > 0$, or
   `1 < n` when $p = 3$ and $n$ is odd):
   - `Papers.arxiv_2108_03088.powerSubThree_eq_invSqMap`
     (`Papers/arxiv_2108_03088/CharacterSums.lean`)
   - `Papers.arxiv_2108_03088.diffEntry_invSqMap_one_zero`,
     `Papers.arxiv_2108_03088.diffEntry_invSqMap_one_of_ne`,
     `Papers.arxiv_2108_03088.diffEntry_invSqMap_one_one`,
     `Papers.arxiv_2108_03088.diffEntry_invSqMap_one_neg_one`, and their `powerSubThree`
     counterparts (`Papers/arxiv_2108_03088/QuarticRoots.lean`)
   - `Papers.arxiv_2108_03088.natCard_inter_alternatingCoordZeroSet_invSqMap` and
     `Papers.arxiv_2108_03088.natCard_inter_alternatingCoordZeroSet_powerSubThree`
     (`Papers/arxiv_2108_03088/AlternatingSystem.lean`)
   - `Papers.arxiv_2108_03088.natCard_alternatingCoordZeroSet_powerSubThree`,
     `Papers.arxiv_2108_03088.alternatingDiffCount_powerSubThree`,
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_three`, and
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_three_rat`
     (`Papers/arxiv_2108_03088/Frequencies.lean`)
   - `Papers.arxiv_2108_03088.diffSpectrum_powerSubThree_master`,
     `Papers.arxiv_2108_03088.diffSpectrumFreq_invSqMap_three_odd`, and
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_three_odd`
     (`Papers/arxiv_2108_03088/Spectrum.lean`).

---

### Note 2 — Fixed-$b$ vs Existential Scope in Lemma 10

1. **Source location (`main.tex`)**:
   - Lemma 10 (line 806): *"Let $b \in \mathbb{F}_{p^n} \setminus \{0, \pm 1\}$,
     and $g_b(x)$ be the polynomial defined as in (24). Then $g_b(x) = 0$ has a multiple root
     $x_0 \in \mathbb{F}_{p^n}$ if and only if $p \ne 7$ and $\eta(-3) = 1$. In this case, the
     multiple roots $x_0$'s are $-\frac{1}{2} \pm \frac{1}{6}\sqrt{-3}$, and the corresponding
     $b$'s are $\mp 3\sqrt{-3}$."*

2. **Mathematical counterexample**:
   In the first sentence, $b \in \mathbb{F}_{p^n} \setminus \{0, \pm 1\}$ is introduced as a fixed
   parameter, whereas the equality $b = \mp 3\sqrt{-3}$ is stated in the second sentence (in
   contrast to Lemma 11 on line 815, which places $b = \pm 3\sqrt{-3}$ inside the equivalence).
   Over $\mathbb{F}_{13}$ ($p = 13 \neq 7$, $n = 1$), $-3 \equiv 10 \equiv 6^2 \pmod{13}$ so
   $\eta(-3) = 1$, and $b = 2 \in \mathbb{F}_{13} \setminus \{0, \pm 1\}$, yet $b = 2 \notin
   \{\mp 3 \cdot 6\} = \{5, 8\}$, so $g_2(X) = X^4 + 2 X^3 + X^2 + X + 7 \in \mathbb{F}_{13}[X]$
   has no multiple root in $\mathbb{F}_{13}$.

3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2108_03088.two_ne_zero_one_neg_one_galoisField_thirteen`,
     `Papers.arxiv_2108_03088.quadChar_neg_three_galoisField_thirteen_one`, and
     `Papers.arxiv_2108_03088.not_exists_one_lt_rootMultiplicity_quarticAuxPoly_thirteen_two`
     (`Papers/arxiv_2108_03088/QuarticRoots.lean`).

4. **Sharp amended Lean theorems**:
   - Existential-over-$b$ characterization (`p ≠ 7 ∧ quadChar (GaloisField p n) (-3) = 1`):
     `Papers.arxiv_2108_03088.exists_ne_and_one_lt_rootMultiplicity_quarticAuxPoly_iff`
     (`Papers/arxiv_2108_03088/QuarticRoots.lean`).
   - Fixed-$b$ characterization (adding `∃ s, s ^ 2 = -3 ∧ b = -3 * s`):
     `Papers.arxiv_2108_03088.exists_one_lt_rootMultiplicity_quarticAuxPoly_iff`
     (`Papers/arxiv_2108_03088/QuarticRoots.lean`).
   - Pointwise $(b, x_0)$ characterization (`x₀ = -2⁻¹ + 6⁻¹ * s ∧ b = -3 * s`):
     `Papers.arxiv_2108_03088.one_lt_rootMultiplicity_quarticAuxPoly_galoisField_iff`
     (`Papers/arxiv_2108_03088/QuarticRoots.lean`).

---

### Note 3 — Differential $4$-Uniformity at $(p, n) = (7, 1)$ in Corollary 18

1. **Source location (`main.tex`)**:
   - Corollary 18 (lines 1082–1089): *"The power mapping $x^{7^n - 3}$ over
     $\mathbb{F}_{7^n}$ is differentially $4$-uniform and its differential spectrum $\mathbb{S}$ is
     given as follows: (i) $\mathbb{S} = [\omega_0 = \frac{3 \cdot 7^n - 5}{8}, \omega_1 =
     \frac{7^n + 2}{3}, \omega_2 = \frac{7^n + 1}{4}, \omega_3 = 0, \omega_4 =
     \frac{7^n - 7}{24}]$ if $n$ is odd ..."*

2. **Mathematical counterexample**:
   While the individual frequency formulas $\omega_0, \omega_1, \omega_2, \omega_3, \omega_4$ (and
   $\omega_5 = 0$) in Corollary 18(i) hold for every odd positive integer $n \ge 1$, at $n = 1$ they
   evaluate to $\omega_0 = 2$, $\omega_1 = 3$, $\omega_2 = 2$, $\omega_3 = 0$, and
   $\omega_4 = \frac{7^1 - 7}{24} = 0$ (with $\omega_5 = 0$). Because $\omega_4 = 0$,
   $\omega_3 = 0$, and $\omega_2 = 2 > 0$, the power mapping $x^{7^1 - 3} = x^4$ on $\mathbb{F}_7$
   has differential uniformity $\delta(F) = 2 \neq 4$ (with ordered differential spectrum
   $\mathbb{S} = [2, 3, 2]$ of length $3$ rather than $5$).

3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2108_03088.diffUniformity_powerSubThree_seven_one`,
     `Papers.arxiv_2108_03088.not_isDiffUniform_powerSubThree_seven_one_four`, and
     `Papers.arxiv_2108_03088.diffSpectrumList_powerSubThree_seven_one`
     (`Papers/arxiv_2108_03088/Spectrum.lean`).

4. **Sharp amended Lean theorems**:
   - Individual frequency formulas valid for all $n > 0$ (including $n = 1$):
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_seven_of_odd`,
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_seven_of_odd_rat`, and
     `Papers.arxiv_2108_03088.diffSpectrumFreq_powerSubThree_seven_of_even_rat`
     (`Papers/arxiv_2108_03088/Spectrum.lean`).
   - Differential $4$-uniformity and length-$5$ `diffSpectrumList` for all $n > 1$:
     `Papers.arxiv_2108_03088.diffUniformity_powerSubThree_seven`,
     `Papers.arxiv_2108_03088.isDiffUniform_powerSubThree_seven`,
     `Papers.arxiv_2108_03088.diffSpectrumList_powerSubThree_seven_of_odd`, and
     `Papers.arxiv_2108_03088.diffSpectrumList_powerSubThree_seven_of_even`
     (`Papers/arxiv_2108_03088/Spectrum.lean`).

## Source & Attribution

- **Title**: *The Differential Spectrum of the Power Mapping $x^{p^n - 3}$*
- **Author(s)**: Haode Yan, Yongbo Xia, Chunlei Li, Tor Helleseth, Maosheng Xiong, Jinquan Luo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2108.03088 (`arXiv:2108.03088v1`); DOI:
  https://doi.org/10.1109/tit.2022.3162334; *IEEE Transactions on Information Theory* (2022).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized prerequisites**: Cited background results — including Lidl–Niederreiter's quadratic
  polynomial character sum (*Finite Fields*, Theorem 5.48), Helleseth–Rong–Sandberg's power-mapping
  uniformity and second-moment collision theorems (Theorems 7 and 10), and Silverman's Frobenius
  eigenvalue power-trace formula, Hasse–Weil bound, and supersingularity trace criterion for
  $E : y^2 = x(x - 1)(x + 3)$ (*The Arithmetic of Elliptic Curves*, Chap. V) — are proved directly
  over `Mathlib`, `TauCeti`, and `PaperLib`.
- **Non-theorem prose/tables**: Table I (literature survey of previously studied exponents) and
  Table II (Magma printout of $\Gamma_{p,1}$ for $p \le 1000$) are expository reference tables;
  the explicit primes $p = 5$ and $p = 7$ from Example 1 and Remark 2 and all three worked cases
  $(p, n) \in \{(5, 4), (5, 5), (7, 4)\}$ in Examples 2–4 (Section IV) are proved directly in Lean.

## Theorem Mapping

| Source item (`main.tex`) | Lean module | Key Lean declaration(s) |
| --- | --- | --- |
| Definition 1 | `PaperLib` / `CharacterSums.lean` | `FiniteField.diffUniformity`, `FiniteField.diffSpectrumFreq`, `FiniteField.diffSpectrumList` |
| Theorem 1(i) ($p = 2$) | `CharacterSums.lean` | `diffUniformity_invSqMap_two`, `diffUniformity_powerSubThree_two`, `diffUniformity_powerSubThree_two_of_odd`, `diffUniformity_powerSubThree_two_of_even` |
| Theorem 1(ii) ($1 \le \delta(F) \le 5$) | `Frequencies.lean` | `diffUniformity_invSqMap_le_five`, `diffUniformity_powerSubThree_le_five`, `one_le_and_le_five_diffUniformity_powerSubThree` |
| Theorem 1(iii) ($p = 3$, odd $n > 1$) | `Spectrum.lean` | `diffUniformity_powerSubThree_three_of_odd`, `diffSpectrumList_powerSubThree_three_of_odd` |
| Lemma 2, Eqs. (1)–(3) | `CharacterSums.lean` | `finsum_quadChar_eval_quadratic`, `lambdaOneSum`, `lambdaTwoSum`, `lambdaOneSum_of_char_three`, `lambdaTwoSum_of_char_three` |
| Theorem 3, Eqs. (4)–(6) | `CharacterSums.lean` | `specEllipticCurve`, `gammaSum`, `lambdaOneSum_eq_gammaSum_sub`, `lambdaTwoSum_eq_gammaSum_sub`, `gammaSum_galoisField_of_frobenius_roots`, `abs_gammaSum_le`, `specCurveDefect_sq_lt` |
| Remark 1, Example 1, Remark 2 | `CharacterSums.lean` | `gammaSum_and_lambdaSums_galoisField`, `gammaSum_galoisField_five_complex`, `gammaSum_galoisField_seven`, `specCurveDefect_eq_zero_iff_isSupersingular`, `isSupersingular_specEllipticCurve_zmod_seven` |
| Lemma 4, Remark 3 | `QuarticRoots.lean` | `quarticAuxPoly`, `quarticAuxRootCount_one`, `exists_sq_eq_two_quadChar_eq_one_iff_quartic`, `exists_sq_eq_two_quadChar_galoisField_of_zmod_one`, `exists_sq_eq_two_quadChar_galoisField_of_zmod_neg_one` |
| Lemma 5, Lemma 6, Theorem 7, Eqs. (9)–(11) | `AlternatingSystem.lean`, `Frequencies.lean` | `alternatingCoordZeroSet`, `alternatingNonzeroSet`, `natCard_inter_alternatingCoordZeroSet_powerSubThree`, `natCard_alternatingCoordZeroSet_powerSubThree`, `natCard_alternatingNonzeroSet_powerSubThree`, `alternatingDiffCount_powerSubThree` |
| Lemma 8, Eqs. (21)–(22) | `Frequencies.lean` | `sum_diffSpectrumFreq_pow`, `sum_mul_diffSpectrumFreq_pow`, `sum_sq_mul_diffSpectrumFreq_pow_rat`, `sum_range_six_diffSpectrumFreq_powerSubThree` |
| Eqs. (23)–(26) | `QuarticRoots.lean` | `diffEntry_powerSubThree_one_zero`, `diffEntry_powerSubThree_one_of_ne`, `diffEntry_powerSubThree_one_one`, `quarticAuxRootCount_neg` |
| Theorem 9 | `Frequencies.lean` | `diffSpectrumFreq_powerSubThree_five`, `diffSpectrumFreq_powerSubThree_five_eq_two_iff`, `diffSpectrumFreq_powerSubThree_five_eq_zero_iff` |
| Lemma 10, Lemma 11 | `QuarticRoots.lean` | `one_lt_rootMultiplicity_quarticAuxPoly_galoisField_iff`, `exists_one_lt_rootMultiplicity_quarticAuxPoly_iff`, `exists_ne_and_one_lt_rootMultiplicity_quarticAuxPoly_iff`, `quarticAuxRootCount_eq_three_iff` |
| Theorem 12, Eqs. (28)–(29) | `Frequencies.lean` | `condThreeOne`, `condThreeTwo`, `diffSpectrumFreq_powerSubThree_three`, `diffSpectrumFreq_powerSubThree_three_rat` |
| Lemma 13, Eqs. (30)–(35) | `QuarticFactorization.lean` | `quarticParamSetA`, `quarticRootTwoSetB`, `depressedQuarticPoly`, `quarticRootTwoEquivParamA`, `pair_quarticRootTwoEquivParamA_one_neg_one` |
| Theorem 14, Eq. (36) | `QuarticFactorization.lean` | `omegaTwoBase`, `diffSpectrumFreq_powerSubThree_two_three`, `four_mul_diffSpectrumFreq_powerSubThree_two`, `diffSpectrumFreq_powerSubThree_two_rat` |
| Theorem 15, Remark 4, Eq. (37) | `Frequencies.lean`, `Spectrum.lean` | `diffSpectrumFreq_powerSubThree_zero_one_four_eq_rat`, `diffSpectrum_powerSubThree_master` |
| Corollary 16, Remark 5 | `Spectrum.lean` | `diffSpectrumFreq_powerSubThree_three_odd`, `diffSpectrumFreq_powerSubThree_three_mod_four_eq_two`, `diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero`, `diffUniformity_powerSubThree_three_mod_four_eq_zero` |
| Corollary 17 | `Spectrum.lean` | `diffSpectrumFreq_powerSubThree_five_of_odd_rat`, `diffSpectrumFreq_powerSubThree_five_mod_four_eq_two_rat`, `diffSpectrumFreq_powerSubThree_five_mod_four_eq_zero_rat`, `diffUniformity_powerSubThree_five_mod_four_eq_zero` |
| Corollary 18 | `Spectrum.lean` | `diffSpectrumFreq_powerSubThree_seven_of_odd`, `diffSpectrumFreq_powerSubThree_seven_of_even_rat`, `diffUniformity_powerSubThree_seven`, `isDiffUniform_powerSubThree_seven`, `diffSpectrumList_powerSubThree_seven_of_odd`, `diffSpectrumList_powerSubThree_seven_of_even`, `not_isDiffUniform_powerSubThree_seven_one_four` |
| Examples 2–4 | `Spectrum.lean` | `diffSpectrumList_powerSubThree_five_four`, `diffSpectrumList_powerSubThree_five_five`, `diffSpectrumList_powerSubThree_seven_four` |

## Architecture & Module Map

### Shared `PaperLib` Finite-Field Dependencies

- `PaperLib/FieldTheory/Finite/DifferentialSpectrum.lean`:
  directional discrete derivatives (`FiniteField.discreteDeriv`), difference multiplicities
  (`FiniteField.diffEntry`), Nyberg differential uniformity (`FiniteField.diffUniformity`,
  `FiniteField.IsDiffUniform`), full multiset and unit-shift differential spectra
  (`FiniteField.fullDiffSpectrum`, `FiniteField.diffSpectrumFreq`, `FiniteField.diffSpectrumList`),
  multiplicatively homogeneous maps (`FiniteField.IsMulHomogeneous`), zeroth/first-moment
  identities, and the Helleseth–Rong–Sandberg second-moment identity.
- `PaperLib/FieldTheory/Finite/QuadraticCharacter.lean`:
  typeclass-minimal quadratic character (`FiniteField.quadChar`), finite-extension parity law
  $\chi_E(\iota(x)) = \chi_K(x)^{[E : K]}$ (`FiniteField.quadChar_algebraMap`), complete univariate
  quadratic polynomial character sums (`FiniteField.finsum_quadChar_quadratic`), and hyperelliptic
  affine point counts (`FiniteField.natCard_sq_eq_apply_eq_add_finsum_quadChar`).

### Paper Modules (`Papers/arxiv_2108_03088/`, `namespace Papers.arxiv_2108_03088`)

- `CharacterSums.lean`: canonical power mapping `powerSubThree` ($x \mapsto x^{p^n-3}$) on
  `GaloisField p n`, `invSqMap` ($x \mapsto x^{-2}$), binary differential uniformity for $p = 2$
  ($n > 1$ for $x \mapsto x^{2^n - 3}$ where $2^n - 3 \ge 1$, and $n > 0$ for $x \mapsto x^{-2}$;
  Theorem 1(i)), character sums $\lambda_{1,p^n}$, $\lambda_{2,p^n}$, $\Gamma_{p,n}$,
  characteristic-$3$ evaluations, algebraic reductions $\lambda_{1,p^n} = \Gamma_{p,n} - \eta(-3)$
  and $\lambda_{2,p^n} = \Gamma_{p,n} - 1$, Weierstrass curve $E : y^2 = x(x - 1)(x + 3)$
  (`specEllipticCurve`, $\Delta = 2304$), Frobenius eigenvalue formula, Hasse–Weil bounds, explicit
  $p \in \{5, 7\}$ evaluations (Example 1), and supersingularity characterization (Remark 2).
- `QuarticRoots.lean`: auxiliary quartic $g_b(X) = X^4 + 2 X^3 + X^2 + 2 b^{-1} X + b^{-1}$
  (`quarticAuxPoly`, Eq. (24)), distinct-root count $T_b$ (`quarticAuxRootCount`), involution
  symmetry $T_{-b} = T_b$ (Eq. (26)), unit-shift derivative reduction (Eq. (25)), five-branch
  evaluation of $T_1$ (Lemma 4), quartic and base-field parity criteria for
  $\eta(-1 + 2\sqrt{2}) = 1$ (Remark 3), multiple-root classification (Lemma 10), and $T_b = 3$
  characterization (Lemma 11).
- `AlternatingSystem.lean`: coordinate-zero subsets $\mathcal{M}_i$ and all-nonzero subset
  $\mathcal{M}^\circ$ of the four-variable alternating system (Eq. (9)), intersection counts
  (Eqs. (10)–(11)), $|\mathcal{M}^\circ|$ evaluation via projective Vieta reduction (Lemma 6), and
  four-set inclusion–exclusion.
- `Frequencies.lean`: $T_1$-specialized $|\mathcal{M}_i|$ and $M$ formulas (Lemma 5, Theorem 7),
  odd-characteristic uniformity bound $1 \le \delta(F) \le 5$ (Theorem 1(ii)), power-mapping moment
  identities (Eqs. (21)–(22), Lemma 8), exact formulas for $\omega_5$ (Theorem 9) and $\omega_3$
  (Theorem 12, Eqs. (28)–(29)), and the $3 \times 3$ rational linear system for
  $(\omega_0, \omega_1, \omega_4)$ (Eq. (37)).
- `QuarticFactorization.lean`: depressed quartic $h_b(Y) = Y^4 - 2 Y^2 + 16 b^{-1} Y + 1$
  (Eq. (32)), bundled equivalence $\mathcal{B} \simeq \mathcal{A}$ (`quarticRootTwoEquivParamA`)
  and image of $\{\pm 1\}$ (Lemma 13, Eqs. (30)–(31)), $|\mathcal{A}|$ evaluations, and exact
  five-branch formula for $\omega_2$ (Theorem 14).
- `Spectrum.lean`: master differential spectrum theorem (Theorem 15, Eq. (37)), explicit
  closed-form specializations for $p = 3$ (Corollary 16 & Theorem 1(iii)), $p = 5$ (Corollary 17),
  and $p = 7$ (Corollary 18), boundary counterexamples at $(3, 1)$ and $(7, 1)$, and concrete
  intended-domain witnesses for $(p, n) \in \{(5, 4), (5, 5), (7, 4)\}$ (Examples 2–4).

## Verification

```bash
lake build --no-ansi -q
lake exe runLinter --no-build \
  Papers.arxiv_2108_03088.CharacterSums Papers.arxiv_2108_03088.QuarticRoots \
  Papers.arxiv_2108_03088.AlternatingSystem Papers.arxiv_2108_03088.Frequencies \
  Papers.arxiv_2108_03088.QuarticFactorization Papers.arxiv_2108_03088.Spectrum
lake exe module-system \
  Papers.arxiv_2108_03088.CharacterSums Papers.arxiv_2108_03088.QuarticRoots \
  Papers.arxiv_2108_03088.AlternatingSystem Papers.arxiv_2108_03088.Frequencies \
  Papers.arxiv_2108_03088.QuarticFactorization Papers.arxiv_2108_03088.Spectrum
lake exe axioms --root Papers
```
