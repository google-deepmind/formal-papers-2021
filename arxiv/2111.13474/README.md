# On The Generalized Multiplicative Euler Phi Function (`arXiv:2111.13474`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On The Generalized Multiplicative Euler Phi Function*
- **Author(s)**: Mohammad El-Hindi, Therrar Kadri
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.13474 (`arXiv:2111.13474`); arXiv math.NT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization in Lean 4 of every compiled definition, lemma, proposition, theorem, corollary, and worked example in El-Hindi and Kadri's preprint `arXiv:2111.13474v1` (`main.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

All declarations live inside `namespace Papers.arxiv_2111_13474` and are built directly on canonical shared carriers (`ZMod`, `Units`, `Nat.totient`, `ArithmeticFunction`, `CommGroup.invariantFactors`, `AddCommGroup.ulmInvariant`, `TauCeti.ZMod.unitsTwoPowEquiv`, and `ZMod.isCyclic_units_iff`).

Six statement discrepancies in the source preprint (in Theorem 1 for $p = 2, 2k < \alpha$; Examples 2 and 5 at $n = 1080000$; Lemma 10 and Theorem 11 index filters and the $r = 0$ boundary; Theorem 17 at $n = 1$; Lemma 23 for $n = 2^\alpha p$ at $n = 12$; and Section 4.2 Item 2 together with Theorem 25 omitting the odd families $3^a$ and $p = 2q^b + 1$) are recorded with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper section | Lean module | Main results |
| :--- | :--- | :--- |
| Sections 1–2 & Def. 4 | `Papers/arxiv-2111.13474/Defs.lean` | `canonicalRing`, `nonempty_ringEquiv_of_addEquiv_pi_zmod`, `iteratedUnits`, `genTotient` ($\varphi^k$), `genTotientArith`, `iterTotient` ($\Phi^k$). |
| Section 2 (Thm. 1, Ex. 2, Thm. 3) & Section 3 (Ex. 5, Thm. 6, Prop. 7, Thm. 8, $n=7000$) | `Papers/arxiv-2111.13474/Structure.lean` | Prime-power decompositions of $U^k(\mathbb{Z}/p^\alpha\mathbb{Z})$, cyclicity criterion `isCyclic_iteratedUnits_two_iff`, coprime multiplicativity `genTotient_mul` / `isMultiplicative_genTotientArith`, odd-prime reduction `genTotient_odd_prime`, explicit formulas `genTotient_two_pow`, `genTotient_odd_prime_pow_of_lt`, `genTotient_odd_prime_pow_of_ge`, and worked examples ($1080000$, $7000$). |
| Section 4 intro (Lem. 10, Thm. 11, 6-term example) | `Papers/arxiv-2111.13474/ProductFormula.lean` | `gcdTotientRatio`, `totient_prod_two_pow`, `totient_prod_blocks`, `totient_prod_two_pow_mul`, `totient_example_six_terms`, and supermultiplicativity inequalities for $\varphi$, $\Phi^2$, and $\Phi^3$. |
| Section 4.1 ($\varphi^2(n) = \Phi^2(n)$ & Cor. 18) | `Papers/arxiv-2111.13474/PhiTwo.lean` | Power-of-$2$ (Lem. 13), odd prime-power (Lem. 14), $2^\alpha p^\beta$ (Lem. 15), and multi-odd-prime (Lem. 16) lemmas; `genTotient_two_eq_iterTotient_two_iff` (Thm. 17); `genTotient_two_eq_iterTotient_two_iff_isCyclic_units`; and `genTotient_two_le_iterTotient_two` (Cor. 18). |
| Section 4.2 ($\varphi^3(n) = \Phi^3(n)$) | `Papers/arxiv-2111.13474/PhiThree.lean` | `genTotient_three_le_iterTotient_three`, all prime-power and mixed-power lemmas (Lem. 19–24: $2^\alpha$, odd prime $p$, $p^2$, $p^\alpha$, $2^\alpha p$, $2^\alpha p^\beta$, multi-odd-prime), `genTotient_three_eq_iterTotient_three_iff` (Thm. 25), and `isCyclic_iteratedUnits_two_of_genTotient_three_eq_iterTotient_three`. |
| Umbrella export | `Papers/arxiv-2111.13474.lean` | Re-exports all five modules under `Papers.arxiv_2111_13474`. |

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2111.13474v1`). Each item records a discrepancy between the printed statement and the underlying mathematics, together with a compiling Lean 4 counterexample and the repaired theorem in `namespace Papers.arxiv_2111_13474`.

### 1. Theorem 1 (`main.tex:154-165`), Case $p = 2$, $2k < \alpha$

- **Source statement**: For $p = 2$ and $2k < \alpha$, the paper writes $U^k(\mathbb{Z}_{2^\alpha}) \approx \mathbb{Z}_{2^{\alpha - 2k + 1}}$.
- **Discrepancy**: For $2k < \alpha$, the group $U^k(\mathbb{Z}_{2^\alpha})$ is isomorphic to $\mathbb{Z}_2 \times \mathbb{Z}_{2^{\alpha - 2k}}$, not the cyclic group $\mathbb{Z}_{2^{\alpha - 2k + 1}}$. Both groups have order $2^{\alpha - 2k + 1}$ (so the order formula in Theorem 8 is unaffected), but $U^k(\mathbb{Z}_{2^\alpha})$ is non-cyclic whenever $2k < \alpha$ — consistent with Theorem 3 in the same paper, which excludes $n = 32 = 2^5$.
- **Lean counterexamples**:
  - `not_isCyclic_iteratedUnits_one_eight` ($k = 1, \alpha = 3$: $U^1(\mathbb{Z}_8)$ is not cyclic).
  - `not_isCyclic_iteratedUnits_two_thirtyTwo` and `isEmpty_iteratedUnits_two_thirtyTwo_mulEquiv_zmod_four` ($k = 2, \alpha = 5$: $U^2(\mathbb{Z}_{32})$ is not cyclic and admits no group isomorphism to $\mathbb{Z}_4$).
- **Repaired theorem**: `iteratedUnits_zmod_two_pow_equiv_prod_of_lt` in `Papers/arxiv-2111.13474/Structure.lean`.

### 2. Example 2 (`main.tex:182-203`) and Example 5 (`main.tex:243-252`)

- **Source statement**: Claims $U^3(\mathbb{Z}_{1080000}) \approx \mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_5$ and $\varphi^3(1080000) = 320$.
- **Discrepancy**: Since $1080000 = 2^6 \cdot 3^3 \cdot 5^4$, we have $U^3(\mathbb{Z}_{2^6}) \approx \mathbb{Z}_2$, $U^3(\mathbb{Z}_{3^3}) \approx \{0\} \times \{0\} \times \mathbb{Z}_2 \approx \mathbb{Z}_2$, and $U^3(\mathbb{Z}_{5^4}) \approx \{0\} \times \mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_5$. Thus there are three $\mathbb{Z}_2$ factors rather than four, giving order $2^3 \cdot 4 \cdot 5 = 160 \ne 320$.
- **Lean counterexample & repaired statements**: `genTotient_three_1080000`, `genTotient_three_1080000_ne_320`, and `iteratedUnits_three_1080000_equiv` in `Papers/arxiv-2111.13474/Structure.lean`.

### 3. Lemma 10 (`main.tex:482-496`) and Theorem 11 (`main.tex:502-524`)

- **Source statement**:
  1. In the inner product over $k = 1, \dots, r - 1$, both statements filter the index $i$ by $2^{k+1} \mid i + 1$.
  2. Theorem 11 states the expanded formula for $n = 2^r m$ with $r \ge 0$ and odd $m \ne 1$, expanding each $2^r$-block via Lemma 10 (which requires $r > 0$).
- **Discrepancies**:
  1. For $k \ge 1$, the condition $2^{k+1} \mid i + 1$ selects $i \equiv -1 \pmod{2^{k+1}}$ instead of the intended block starts $i \equiv 1 \pmod{2^{k+1}}$, i.e., $2^{k+1} \mid i - 1$. At $r = 2, n = 4, k = 1$, $\{0 < i < 4 : 4 \mid i + 1\} = \{3\}$, which omits the block starting at $i = 1$ and accesses $a_5, a_6$ beyond $a_4$ (yielding $4 \ne 8 = \varphi(16)$ for $a = (2, 2, 2, 2)$ padded with $1$s).
  2. At $r = 0$, the interval $t \cdot 2^0 < i < (1 + t) \cdot 2^0$ is empty for every $t$, so the expanded right-hand side omits all $\varphi(a_i)$ factors. For $r = 0, m = 3$ and $(a_1, a_2, a_3) = (2, 3, 5)$, the left-hand side is $\varphi(30) = 8$ while the literal right-hand side evaluates to $1$.
- **Lean counterexamples**: `powerof2_literal_filter_counterexample` and `pro_r_zero_counterexample` in `Papers/arxiv-2111.13474/ProductFormula.lean`.
- **Repaired theorems**: `totient_prod_two_pow` ($r \ge 1$ with $2^{k+1} \mid i - 1$), `totient_prod_blocks` (block form valid for all $r \ge 0, m \ge 1$), and `totient_prod_two_pow_mul` (expanded form for $r \ge 1, m \ge 1$ with $2^{k+1} \mid i - 1$) in `Papers/arxiv-2111.13474/ProductFormula.lean`.

### 4. Theorem 17 (`main.tex:815-818`)

- **Source statement**: States $\varphi^2(n) = \Phi^2(n)$ if and only if $n = 2, 4, p^\alpha$, or $2p^\alpha$ where $p$ is an odd prime (with $\alpha > 0$ from the preceding lemmas).
- **Discrepancy**: Among positive integers $n \ge 1$, $n = 1$ also satisfies $\varphi^2(1) = 1 = \Phi^2(1)$ and has cyclic unit group $(\mathbb{Z}/1\mathbb{Z})^\times$ (matching the paper's subsequent remark that $\varphi^2(n) = \Phi^2(n)$ iff $U(\mathbb{Z}_n)$ is cyclic, and matching the inclusion of $n = 1$ as a divisor of $8$ in Section 4.2). For $n \ge 2$, the paper's list is exact.
- **Lean counterexamples**: `genTotient_two_one_eq_iterTotient_two_one` and `one_not_in_eq1_paper_list` in `Papers/arxiv-2111.13474/PhiTwo.lean`.
- **Repaired theorems**: `genTotient_two_eq_iterTotient_two_iff` (for all $n > 0$), `genTotient_two_eq_iterTotient_two_iff_of_two_le` (for $n \ge 2$), and `genTotient_two_eq_iterTotient_two_iff_isCyclic_units` in `Papers/arxiv-2111.13474/PhiTwo.lean`.

### 5. Lemma 23 for $n = 2^\alpha p$, $\alpha < 6$ (`main.tex:1010-1015`)

- **Source statement**: Claims that if $n = 2^\alpha p$ with $\alpha < 6$, $p$ an odd prime, and $\varphi^3(n) = \Phi^3(n)$, then $\alpha = 1$ (and $p = 3, 5$ or $q^\beta + 1, 2q^\beta + 1$).
- **Discrepancy**: The proof assumes $2 \mid \varphi(p - 1)$ to pull $2^{\alpha - 1}$ out of $\varphi(2^{\alpha - 1} \varphi(p - 1))$. This fails for $p = 3$ since $\varphi(2) = 1$, where $\Phi^3(2^\alpha \cdot 3) = \varphi(2^{\alpha - 1}) = 2^{\alpha - 2}$ for $\alpha \ge 2$, yielding the additional solution $\alpha = 2, p = 3$, i.e. $n = 12$ (which the authors themselves include in Theorem 25 at `main.tex:1085`). Also, for an odd prime $q$, $q^\beta + 1$ is even and $> 2$, so no odd prime has the form $q^\beta + 1$.
- **Lean counterexample**: `genTotient_three_twelve_eq_iterTotient_three_twelve` ($n = 2^2 \cdot 3 = 12$ satisfies $\varphi^3(12) = \Phi^3(12) = 1$ with $\alpha = 2 \ne 1$).
- **Repaired theorem**: `genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_lt_six` in `Papers/arxiv-2111.13474/PhiThree.lean`.

### 6. Section 4.2 Item 2 (`main.tex:1075-1076`) and Theorem 25 (`main.tex:1084-1088`)

- **Source statement**:
  1. Item 2 (`main.tex:1075-1076`) writes: for $n = 2^\alpha p^\beta$ with $\alpha \ge 1, \beta \ge 1$ and $p$ an odd prime (assuming $\varphi^3(n) = \Phi^3(n)$), $p = 3$ and $\alpha = 1$.
  2. The Main Theorem (`main.tex:1084-1088`) states that $\varphi^3(n) = \Phi^3(n)$ if and only if $n \in \{5, 10, 12\}$, a divisor of $8$, $2 \cdot 3^a$, or $2p$ where $p = 2q^b + 1$ is prime with $q$ an odd prime.
- **Discrepancies**:
  1. Item 2 requires $\beta \ge 2$; at $\beta = 1$, both $n = 10 = 2^1 \cdot 5^1$ ($p = 5 \ne 3$) and $n = 12 = 2^2 \cdot 3^1$ ($\alpha = 2 \ne 1$) satisfy $\varphi^3(n) = \Phi^3(n)$.
  2. The Main Theorem omits two infinite families of odd solutions established in the paper's own preceding lemmas: $n = 3^a$ ($a \ge 1$, e.g. $n = 3, 9, 27$) and $n = p$ for any prime $p = 2q^b + 1$ ($q$ odd prime, $b \ge 1$, e.g. $n = 7, 11, 19$).
- **Lean counterexamples**:
  - `genTotient_three_ten_eq_iterTotient_three_ten` (Item 2 at $\beta = 1$: $n = 2^1 \cdot 5^1$).
  - `genTotient_three_three_eq_iterTotient_three_three`, `genTotient_three_nine_eq_iterTotient_three_nine`, `genTotient_three_seven_eq_iterTotient_three_seven`, and `three_and_seven_not_in_eq3_paper_list` ($n = 3, 9, 7$ satisfy $\varphi^3(n) = \Phi^3(n)$ but lie outside the paper's list).
- **Repaired theorems**: `genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_pow` ($\beta \ge 2$) and `genTotient_three_eq_iterTotient_three_iff` (complete biconditional for all $n > 0$) in `Papers/arxiv-2111.13474/PhiThree.lean`.
