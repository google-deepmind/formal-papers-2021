# Common Values of a Class of Linear Recurrences (`arXiv:2111.11081`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor missing side-conditions in the theorem statements of Attila Pethő,
*"Common values of a class of linear recurrences"*, `arXiv:2111.11081v1`
(`main.tex`).

---

### 1. Missing Side-Conditions $|b| \ge 2$ and $a^2 \notin \{0, b^p, 2b^p, 3b^p\}$ in Theorem 1.3(i)

- **Source Location**: `main.tex` (`arXiv:2111.11081v1`), Section 1,
  Theorem 1.3(i) (``, lines 125–136).
- **Statement in Source**: For integers $a, b, p, q$ with $p, q > 0$, $\gcd(p, q) = 1$, and $q$ even
  if $b$ is not a square, let $Q_1(X) = X^2 + aX + b^p$ with $a^2 - 4b^p < 0$, and let
  $P_1(X), P_2(X) \in \mathbb{Z}[X]$ satisfy $\overline{\lvert P_1 \rvert} < |b^{q/2}|$ and
  $\overline{\lvert P_2 \rvert} < \overline{\lvert Q_1 \rvert}$. Theorem 1.3(i) states that the
  polynomials $A(X) = (X \pm b^{q/2}) P_1(X)$ and $B(X) = Q_1(X) P_2(X)$ satisfy the hypotheses
  of Theorem 1.1.
- **Note**:
  1. When $|b| = 1$, the roots of $A(X)$ and $B(X)$ lie on the unit circle ($|\alpha| = \|\beta\| = 1$),
     violating $|\alpha| > 1$ and $\|\beta\| > 1$. For instance, taking $a = 0, b = 1, p = 1, q = 1,
     P_1 = P_2 = 1$ gives $A(X) = X - 1$ and $B(X) = X^2 + 1$ with $a^2 - 4b^p = -4 < 0$, where
     $|\alpha| = \|\beta\| = 1$ and $\bar{\beta}/\beta = -1$ is a root of unity.
  2. When $a^2 \in \{0, b^p, 2b^p, 3b^p\}$, the quadratic $Q_1(X) = X^2 + aX + b^p$ has conjugate
     roots $\beta = (-a \pm i\sqrt{4b^p - a^2})/2$ whose argument is a rational multiple of $\pi$
     ($\pm \pi/2, \pm 2\pi/3, \pm 3\pi/4, \pm 5\pi/6$), so $\bar{\beta}/\beta$ is a root of unity
     of order $2, 3, 4,$ or $6$. For instance, taking $a = 0, b = 2, p = 1, q = 2, P_1 = P_2 = 1$
     gives $A(X) = X - 2$ and $B(X) = X^2 + 2$ with $a^2 - 4b^p = -8 < 0$ and $|b| = 2$, where
     $\bar{\beta}/\beta = -1$.
- **Lean Counterexample**:
  `Papers.arxiv_2111_11081.not_pethoCharacteristicPairHyp_family_one_of_b_eq_one` and
  `Papers.arxiv_2111_11081.not_pethoCharacteristicPairHyp_family_one_of_a_eq_zero` in
  `Papers/arxiv_2111_11081/CharacteristicPolys.lean`.
- **Formalized statement**:
  `Papers.arxiv_2111_11081.characteristicPolys_family_one` in
  `Papers/arxiv_2111_11081/CharacteristicPolys.lean`, adding $|b| \ge 2$ and
  $a^2 \notin \{0, b^p, 2b^p, 3b^p\}$.

---

### 2. Missing Non-Degeneracy Hypothesis $a + b \neq 0$ in Corollary 1.5

- **Source Location**: `main.tex` (`arXiv:2111.11081v1`), Section 1,
  Corollary 1.5 (``, lines 144–154) and Section 5 proof (lines 435–455).
- **Statement in Source**: For integers $a, b$ satisfying $-27 - 18ab + a^2b^2 - 4a^3 + 4b^3 < 0$
  and any nonzero initial triple $(f_0, f_1, f_2) \in \mathbb{Z}^3 \setminus \{(0, 0, 0)\}$, the
  two-sided sequence $f_{n+3} = a f_{n+2} + b f_{n+1} + f_n$ ($n \ge 0$),
  $f_{-n} = -b f_{-n+1} - a f_{-n+2} + f_{-n+3}$ ($n \ge 1$) is stated to have only finitely
  many solutions $(n, m) \in \mathbb{Z}^2$ with $n \neq m$ and $f_n = f_m$.
- **Note**: In the proof in Section 5 (`main.tex`, line 437),
  the author assumes $\alpha \neq 1$ so that one direction grows exponentially (requiring $1$ not to
  be a root of $F(X) = X^3 - aX^2 - bX - 1$, i.e., $a + b \neq 0$), but omits $a + b \neq 0$ from
  the statement of Corollary 1.5. When $a = b = 0$ and $(f_0, f_1, f_2) = (1, 0, 0)$, the
  discriminant equals $-27 < 0$ and $(f_0, f_1, f_2) \neq (0, 0, 0)$, yet $f_{n+3} = f_n$ for all
  $n \in \mathbb{Z}$, so $f_{3k} = 1$ for every $k \in \mathbb{Z}$ and $f_n = f_m$ has infinitely
  many solutions with $n \neq m$.
- **Lean Counterexample**:
  `Papers.arxiv_2111_11081.infinite_twoSidedCubic_selfEqualities_of_add_eq_zero` in
  `Papers/arxiv_2111_11081/TwoSidedCubic.lean`.
- **Formalized statement**:
  `Papers.arxiv_2111_11081.finite_twoSidedCubic_selfEqualities` in
  `Papers/arxiv_2111_11081/TwoSidedCubic.lean`, adding $a + b \neq 0$.

## Source & Attribution

- **Title**: *Common values of a class of linear recurrences*
- **Author**: Attila Pethő
- **Source**: [https://arxiv.org/abs/2111.11081](https://arxiv.org/abs/2111.11081) (`arXiv:2111.11081v1`, `main.tex`)
- **Source Paper License**: CC0 1.0 Universal (Public Domain Dedication, [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legal code at [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 4(b) of CC0 1.0 at [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers.arxiv_2111_11081` and accompanying documentation) is an AI-generated adaptation of `arXiv:2111.11081v1`; no endorsement by or affiliation with the original author is implied.

## Overview and Formalized Scope

This Lean 4 formalization covers the main Diophantine inequality, characteristic-polynomial
families, and two-sided cubic recurrence multiplicity results of `arXiv:2111.11081v1`:

1. **Main Diophantine Inequality (Theorem 1.1) and Finiteness Corollary (Corollary 1.2)**:
   For integer linear recurrences $(a_n)_{n \ge 0}, (b_m)_{m \ge 0}$ with monic characteristic
   polynomials $A(X), B(X) \in \mathbb{Z}[X]$ such that $A(X)$ has a unique simple dominant real
   root $\alpha$ ($|\alpha| > 1$), $B(X)$ has a simple conjugate dominant pair $(\beta, \bar{\beta})$
   ($\|\beta\| > 1$), neither $\alpha/\beta$ nor $\bar{\beta}/\beta$ is a root of unity,
   $\delta = \log |\alpha| / \log \|\beta\| \in \mathbb{Q}$, and the minimal polynomials of $(a_n)$
   and $(b_m)$ vanish at $\alpha$ and $\beta$ respectively, there exists $c_{0,\min} > 0$ such
   that for every $c_0 > c_{0,\min}$ there exists $c_1 > 0$ with
   $$|a_n - b_m| > |a_n|^{1 - (c_0 \log^2 n)/n}$$
   for all $n, m \in \mathbb{N}$ with $\max\{n, m\} > c_1$ (`petho_main_inequality`). Consequently,
   $a_n = b_m$ has only finitely many solutions $(n, m) \in \mathbb{N}^2$
   (`finite_common_values_of_pethoCharacteristicPairHyp`).
2. **Parametric Characteristic Polynomial Families (Theorem 1.3 and Remark 1.4)**:
   - Family (i): $A(X) = (X \pm b^{q/2}) P_1(X)$ and $B(X) = Q_1(X) P_2(X)$ with
     $Q_1(X) = X^2 + aX + b^p$, $p, q > 0$, $|b| \ge 2$, $r_0^2 = b^q$, $a^2 - 4b^p < 0$,
     $a^2 \notin \{0, b^p, 2b^p, 3b^p\}$, $\overline{\lvert P_1 \rvert} < |b^{q/2}|$, and
     $\overline{\lvert P_2 \rvert} < \overline{\lvert Q_1 \rvert}$ satisfy the
     characteristic-polynomial hypotheses of Theorem 1.1 (`characteristicPolys_family_one`), with
     sharpness counterexamples when $|b| = 1$
     (`not_pethoCharacteristicPairHyp_family_one_of_b_eq_one`) or $a = 0$
     (`not_pethoCharacteristicPairHyp_family_one_of_a_eq_zero`).
   - Family (ii): $A(X) = Q_2(X) P_1(X)$ and $B(X) = (X^3 Q_2(1/X)) P_2(X)$ where
     $Q_2(X) = X^3 + aX^2 + bX + 1$ has real root $\alpha$ ($|\alpha| > 1$), complex conjugate
     roots $(\gamma, \bar{\gamma})$ with $\gamma \neq 0$, $\overline{\lvert P_1 \rvert} <
     \overline{\lvert Q_2 \rvert}$, and $\overline{\lvert P_2 \rvert} <
     \overline{\lvert X^3 Q_2(1/X) \rvert}$ (`characteristicPolys_family_two`), characterized by
     the negative cubic discriminant criterion $-27 + 18ab + a^2b^2 - 4a^3 - 4b^3 < 0$
     (`cubicDiscriminant_lt_zero_iff`).
3. **Self-Equalities in Two-Sided Cubic Recurrences (Corollary 1.5)**:
   For $a, b \in \mathbb{Z}$ with $-27 - 18ab + a^2b^2 - 4a^3 + 4b^3 < 0$ and $a + b \neq 0$, and
   any nonzero initial triple $(f_0, f_1, f_2) \in \mathbb{Z}^3 \setminus \{(0, 0, 0)\}$, the
   two-sided recurrence $f_{n+3} = a f_{n+2} + b f_{n+1} + f_n$ ($n \ge 0$),
   $f_{-n} = -b f_{-n+1} - a f_{-n+2} + f_{-n+3}$ ($n \ge 1$) has only finitely many solutions
   $(n, m) \in \mathbb{Z}^2$ with $n \neq m$ and $f_n = f_m$ (`finite_twoSidedCubic_selfEqualities`).
   When $a + b = 0$, the counterexample $a = b = 0, (f_0, f_1, f_2) = (1, 0, 0)$ yields $f_{3k} = 1$
   for all $k \in \mathbb{Z}$ (`infinite_twoSidedCubic_selfEqualities_of_add_eq_zero`).

## Section-to-Module Map

| Paper Section (`arXiv:2111.11081v1`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1 & 2 (Definitions, Notation, Heights) | `Papers/arxiv_2111_11081/Basic.lean` | `HasSimpleConjugateDominantPair`, `polyHouse`, `AreMultiplicativelyDependent`, `PethoCharacteristicPairHyp`, `cubicDiscriminant`, `weilHeight_*` |
| Section 1 & 4 (Theorem 1.3, Remark 1.4) | `Papers/arxiv_2111_11081/CharacteristicPolys.lean` | `characteristicPolys_family_one`, `characteristicPolys_family_two`, `cubicDiscriminant_lt_zero_iff`, sharpness counterexamples |
| Section 3 (Binet Expansions & Non-Vanishing) | `Papers/arxiv_2111_11081/Asymptotics.lean` | `isRoot_minCharPoly_of_irreducible_of_ne_zero`, `exists_real_dominant_binet_asymptotics`, `exists_complex_dominant_binet_asymptotics`, `exists_complex_rec_abs_bounds`, `exists_dominant_three_term_ne_zero` |
| Section 3 (Quadratic & Baker Bounds) | `Papers/arxiv_2111_11081/DiophantineBounds.lean` | `exists_quadratic_root_approx`, `exists_baker_uniform_lower_bound` |
| Section 1 & 3 (Theorem 1.1 & Corollary 1.2) | `Papers/arxiv_2111_11081/MainTheorem.lean` | `petho_main_inequality`, `finite_common_values_of_pethoCharacteristicPairHyp` |
| Section 1 & 5 (Corollary 1.5, Symmetry & Splitting) | `Papers/arxiv_2111_11081/TwoSidedCubicDefs.lean` | `twoSidedCubicSeq`, `twoSidedCubicSeq_int_step`, `twoSidedCubicSeq_neg_eq`, `cubicFwdPoly_splitting_of_disc_lt_zero`, `irreducible_cubicFwdPoly_rat` |
| Section 5 (Backward Binet Expansion & Non-Vanishing) | `Papers/arxiv_2111_11081/TwoSidedCubicBinet.lean` | `poly_three_roots_expand`, `cubicFwdPoly_neg_fac`, `bwdCubic_binet_and_nonvanishing` |
| Section 5 (Case 2: Backward Branch Baker Bound) | `Papers/arxiv_2111_11081/TwoSidedCubicBackward.lean` | `finite_bwdCubic_selfEqualities` |
| Section 1 & 5 (Corollary 1.5 & Sharpness) | `Papers/arxiv_2111_11081/TwoSidedCubic.lean` | `finite_fwdCubic_selfEqualities`, `finite_mixedCubic_selfEqualities`, `finite_twoSidedCubic_selfEqualities`, `infinite_twoSidedCubic_selfEqualities_of_add_eq_zero` |
