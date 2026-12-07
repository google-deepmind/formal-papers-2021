# Several classes of PcN power functions over finite fields (`arXiv:2104.12942v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaoqiang Wang and Dabin Zheng, *"Several classes of PcN power functions over finite fields"* (`arXiv:2104.12942v1`).

## Scope & Verification Summary

- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Coverage**: All formal definitions, lemmas, propositions, theorems, corollaries, and computational examples across Sections 1–4 of `arXiv:2104.12942v1` (Section 5 is prose conclusions), with one open conjecture stated canonically and six source statement notes/repairs documented in `## Formalization Notes` (with counterexamples and repaired statements in `Papers/arxiv_2104_12942/Errata.lean`):
  - **Open conjecture (Section 3, Conjecture 13)**: Stated canonically as a `Prop` predicate (`EvenCharPcNConjecture`), with the unconditional sufficiency direction proved (`evenChar_isPcN_of_conjecture_rhs`). Note that the verbatim statement omits $c \neq 0$, under which the literal biconditional fails at $c = 0$ (e.g., $m = 4, d = 7$ over $\mathbb{F}_{2^4}$).
  - **Note 1 (Section 2, Lemma 3)**: The $(-1)$-$\mathrm{PcN}$ condition for $F(x) = x^{(p^k + 1)/2}$ ($p$ odd) is $v_2(m) < v_2(k)$ rather than $v_2(m) \le v_2(k) + 1$ (refuted at $(p, k, m) = (3, 1, 3)$ in `erratum_section2_lemma3_counterexample`; sharp equivalence `half_pow_add_one_isPcN_iff`—in particular proving that $v_2(k) = v_2(m)$ is not $(-1)$-$\mathrm{PcN}$—and exact uniformity `half_pow_add_one_cDiffUniformity_eq_of_le` / `half_pow_add_one_lemma3` for all $v_2(k) \le v_2(m)$ with $1 \le k < m$ proved in `OddCharHalfPow.lean`).
  - **Note 2 (Section 4, Example 19)**: The exponent $d = 111$ stated for $p = 17, m = 3, k = 1$ is not $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{17^3}$ ($x = 3$ and $x = 14$ collide under $(x + 1)^{111} + x^{111}$; disproved in `erratum_section4_example19_counterexample`); the intended exponent $d = 273$ is proved $(-1)$-$\mathrm{PcN}$ in `erratum_section4_example19_repaired` and `oddChar_one_mod_four_examples`.
  - **Note 3 (Section 4, Theorem 22, Part 2)**: For $c \notin \mathbb{F}_{p^{\gcd(m, k)}}$, $m$ even, and $k = m / 2$, the global $c$-differential uniformity satisfies ${}_c\Delta_F(0, 1 - c) = p^{m/2} + 1 \ge 4 > 2$ (disproved in `erratum_section4_theorem22_part2_counterexample`), whereas the nontrivial $a = 1$ slice satisfies $\max_{b \in K} {}_c\Delta_F(1, b) = 2$ with $a = 1$ spectrum $\{(p^m - p^{m/2})/2, p^{m/2}\}$ if and only if $m$ is even and $\gcd(m, k) = m / 2$ (`oddChar_pow_add_one_nontriv_apcn_of_notMem_subfield`), specializing to $k = m / 2$ when $1 \le k < m$ (`oddChar_pow_add_one_nontriv_apcn_of_lt`).
  - **Notes 4–6 (Section 2, Lemma 2; Section 2, Lemma 5 Case (2); Section 3, Lemma 8)**: Minor hypothesis and formula repairs for the $c \neq 1$ guard in Lemma 2 (with $c = 1$ proved separately), the odd-$h$ $N_{Q+1}$ formula in Bluher's Lemma 5 Case (2), and the dual multiplier $(c^{-1})^{d^{-1}}$ and invertibility condition $\gcd(d, p^m - 1) = 1$ in Lemma 8.

## Formalization Notes

The notes below record verified discrepancies and statement clarifications relative to the compiled LaTeX source `main.tex` (`arXiv:2104.12942v1`, Xiaoqiang Wang and Dabin Zheng, *"Several classes of PcN power functions over finite fields"*).

### 1. Condition typo in Section 2, Lemma 3 (`main.tex`, lines 268–270)

- **Source location**: `main.tex`, Section 2, Lemma 3 (lines 268–270), `arXiv:2104.12942v1`.
- **Source statement**: For an odd prime $p$, integers $1 \le k < m$ with $m \ge 3$, and $c = -1$, the lemma states that $F(x) = x^{\frac{p^k + 1}{2}}$ over $\mathbb{F}_{p^m}$ is $\mathrm{PcN}$ if and only if $v_2(m) \le v_2(k) + 1$, and otherwise ${}_{-1}\Delta_F = \frac{p^{\gcd(k, m)} + 1}{2}$.
- **Note**: The inequality direction/offset in the $\mathrm{PcN}$ condition is misstated: the true criterion (as in Mesnager et al., Theorem 6, and used later in Section 4 of the paper) is $v_2(m) < v_2(k)$ (equivalently $v_2(m) + 1 \le v_2(k)$), whereas for $v_2(k) < v_2(m)$ the uniformity is ${}_{-1}\Delta_F = \frac{p^{\gcd(k, m)} + 1}{2} > 1$, and for $v_2(k) = v_2(m)$ one already has $v_2(m) \le v_2(k) + 1$ without $F$ being $(-1)$-$\mathrm{PcN}$. Concretely, taking $(p, k, m) = (3, 1, 3)$ satisfies $1 \le k < m$, $m \ge 3$, and $v_2(3) = 0 \le 1 = v_2(1) + 1$, yet $(3^1 + 1)/2 = 2$ and in $\mathbb{F}_{3^3}$ the distinct elements $x_1 = 0$ and $x_2 = 2$ satisfy
  $$(0 + 1)^2 + 0^2 = 1 \quad \text{and} \quad (2 + 1)^2 + 2^2 = 3^2 + 4 = 1 \in \mathbb{F}_3,$$
  so ${}_{-1}\Delta_{x^2}(1, 1) \ge 2 > 1$ and $F(x) = x^{(3^1 + 1)/2}$ is not $(-1)$-$\mathrm{PcN}$.
- **Intended repair**: Under the sharp equivalence $F(x) = x^{\frac{p^k + 1}{2}}$ is $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{p^m}$ if and only if $v_2(m) < v_2(k)$ (in particular, the boundary case $v_2(k) = v_2(m)$ is proved not $(-1)$-$\mathrm{PcN}$), while for all $v_2(k) \le v_2(m)$ (with $1 \le k < m$, $m \ge 3$) the exact uniformity is ${}_{-1}\Delta_F = \frac{p^{\gcd(k, m)} + 1}{2}$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2104_12942.erratum_section2_lemma3_counterexample` in `Papers/arxiv_2104_12942/Errata.lean`.
  - Amended statements: `Papers.arxiv_2104_12942.half_pow_add_one_isPcN_iff`, `Papers.arxiv_2104_12942.half_pow_add_one_isPcN_of_lt`, `Papers.arxiv_2104_12942.half_pow_add_one_cDiffUniformity_eq_of_gt`, `Papers.arxiv_2104_12942.half_pow_add_one_cDiffUniformity_eq_of_le`, and `Papers.arxiv_2104_12942.half_pow_add_one_lemma3` in `Papers/arxiv_2104_12942/OddCharHalfPow.lean`.

### 2. Exponent typo in Section 4, Example 19 after Theorem 18 (`main.tex`, lines 793–797)

- **Source location**: `main.tex`, Section 4, Example 19 after Theorem 18 (lines 793–797), `arXiv:2104.12942v1`.
- **Source statement**: For $c = -1$ and $k = 1$, the example lists three parameter triples $(p, m, d)$ for which $F(x) = x^d$ is claimed to be $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{p^m}$: $(5, 5, 3645)$, $(13, 3, 157)$, and $(17, 3, 111)$.
- **Note**: For $(p, m, k) = (17, 3, 1)$, the congruence hypothesis of Theorem 18 requires
  $$d \cdot \frac{17^1 + 1}{2} \equiv \frac{17^3 + 1}{2} \pmod{17^3 - 1},$$
  i.e., $9 d \equiv 2457 \pmod{4912}$. The listed exponent $d = 111$ gives $9 \cdot 111 = 999 \not\equiv 2457 \pmod{4912}$, and $F(x) = x^{111}$ is not $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{17^3}$: in the prime subfield $\mathbb{F}_{17} \subseteq \mathbb{F}_{17^3}$, the distinct elements $x_1 = 3$ and $x_2 = 14$ satisfy
  $$(3 + 1)^{111} + 3^{111} = 4^{15} + 3^{15} = 13 + 6 = 2 \in \mathbb{F}_{17},$$
  $$(14 + 1)^{111} + 14^{111} = 15^{15} + 14^{15} = 8 + 11 = 2 \in \mathbb{F}_{17},$$
  so ${}_{-1}\Delta_{x^{111}}(1, 2) \ge 2 > 1$.
- **Intended repair**: Solving $9 d = 2457$ gives $d = 273$, which satisfies the congruence hypothesis of Theorem 18 and yields a $(-1)$-$\mathrm{PcN}$ monomial $F(x) = x^{273}$ over $\mathbb{F}_{17^3}$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2104_12942.erratum_section4_example19_counterexample` in `Papers/arxiv_2104_12942/Errata.lean`.
  - Amended statement: `Papers.arxiv_2104_12942.erratum_section4_example19_repaired` in `Papers/arxiv_2104_12942/Errata.lean` (and `Papers.arxiv_2104_12942.oddChar_one_mod_four_examples` in `Papers/arxiv_2104_12942/OddCharOneModFour.lean`).

### 3. Omission of the $a = 0$ differential count in Section 4, Theorem 22, Part 2 (`main.tex`, lines 818–823)

- **Source location**: `main.tex`, Section 4, Theorem 22, Part 2 (lines 818–823), `arXiv:2104.12942v1`.
- **Source statement**: For $F(x) = x^{p^k + 1}$ over $\mathbb{F}_{p^m}$ ($p$ an odd prime, $k \ge 1$) and $c \notin \mathbb{F}_{p^{\gcd(m, k)}}$, Part 2 states that $F(x)$ is $c$-$\mathrm{APcN}$ (meaning ${}_c\Delta_F = 2$) with $c$-differential spectrum $\mathbb{S} = \{\omega_0 = \frac{p^m - p^{m/2}}{2},\, \omega_1 = p^{m/2},\, \omega_2 = \frac{p^m - p^{m/2}}{2}\}$ if and only if $m$ is even and $k = m / 2$.
- **Note**: In the proof of Theorem 22 (lines 824–865), the authors analyze $\Delta(x) = (x + 1)^{p^k + 1} - c x^{p^k + 1} = b$, which determines ${}_c\Delta_F(a, b)$ for $a \in \mathbb{F}_{p^m}^*$, but omit the contribution at $a = 0$ from Lemma 2:
  $${}_c\Delta_F = \max\Bigl(\max_{b \in \mathbb{F}_{p^m}} {}_c\Delta_F(1, b),\; \gcd(p^k + 1, p^m - 1)\Bigr).$$
  When $m$ is even and $k = m / 2$, one has $p^{m/2} + 1 \mid (p^{m/2} + 1)(p^{m/2} - 1) = p^m - 1$, so at $a = 0$ and $b = 1 - c \neq 0$ the equation $(0 + x)^{p^{m/2} + 1} - c x^{p^{m/2} + 1} = 1 - c$ reduces to $x^{p^{m/2} + 1} = 1$, which has
  $${}_c\Delta_F(0, 1 - c) = \gcd(p^{m/2} + 1, p^m - 1) = p^{m/2} + 1 \ge 4 > 2$$
  solutions in $\mathbb{F}_{p^m}$. Consequently, ${}_c\Delta_F = p^{m/2} + 1 > 2$, so $F(x) = x^{p^{m/2} + 1}$ is not globally $c$-$\mathrm{APcN}$.
- **Intended repair**: The equivalence and spectrum formula hold for the non-trivial $c$-differential uniformity $\max_{a \in \mathbb{F}_{p^m}^*, b \in \mathbb{F}_{p^m}} {}_c\Delta_F(a, b) = \max_{b \in \mathbb{F}_{p^m}} {}_c\Delta_F(1, b) = 2$ (and $a = 1$ spectrum) when $c \notin \mathbb{F}_{p^{\gcd(m, k)}}$, whereas the full $c$-differential uniformity is ${}_c\Delta_F = p^{m/2} + 1$. For arbitrary $k \ge 1$ the exact condition on the $a = 1$ slice is that $m$ is even and $\gcd(m, k) = m / 2$, which specializes to $k = m / 2$ when $1 \le k < m$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2104_12942.erratum_section4_theorem22_part2_counterexample` in `Papers/arxiv_2104_12942/Errata.lean`.
  - Amended statements: `Papers.arxiv_2104_12942.oddChar_pow_add_one_nontriv_apcn_of_notMem_subfield` (general $\gcd(m, k) = m / 2$) and `Papers.arxiv_2104_12942.oddChar_pow_add_one_nontriv_apcn_of_lt` (specialized to $1 \le k < m$, $k = m / 2$) in `Papers/arxiv_2104_12942/OddCharAPcN.lean`.

### 4. Implicit $c \neq 1$ hypothesis in Section 2, Lemma 2 (`main.tex`, lines 257–264)

- **Source location**: `main.tex`, Section 2, Lemma 2 (lines 257–264), `arXiv:2104.12942v1`.
- **Source statement**: The lemma states ${}_c\Delta_F = \max\{\{{}_c\Delta_F(1, b) : b \in \mathbb{F}_{p^m}\} \cup \{\gcd(d, p^m - 1)\}\}$ for $F(x) = x^d$, without repeating the $c \neq 1$ condition noted in the preceding paragraph.
- **Note**: By Definition 1, $a = 0$ is excluded from the maximum when $c = 1$, so the $\gcd(d, p^m - 1)$ term only enters for $c \neq 1$ (for example, $F(x) = x^2$ over $\mathbb{F}_3$ has ${}_1\Delta_{x^2} = 1 \neq \gcd(2, 2) = 2$).
- **Formalization**: `Papers.arxiv_2104_12942.cDiffUniformity_pow_of_ne_one` and `Papers.arxiv_2104_12942.cDiffUniformity_pow_of_ne_one_sSup` include the explicit hypothesis `hc : c ≠ 1` (with standing `0 < d`), while `Papers.arxiv_2104_12942.cDiffUniformity_pow_one` separately proves ${}_1\Delta_{x^d} = \max_{b \in K} {}_1\Delta_{x^d}(1, b)$ in `Papers/arxiv_2104_12942/Defs.lean`.

### 5. Formula typo in Section 2, Lemma 5, Case (2) (`main.tex`, lines 285–295)

- **Source location**: `main.tex`, Section 2, Lemma 5, Case (2) (lines 285–295), `arXiv:2104.12942v1`.
- **Source statement**: In Bluher's theorem for $g(x) = x^{p^k + 1} - b x + b$ ($Q = p^{\gcd(m, k)}$, $h = [\mathbb{F}_{p^m} : \mathbb{F}_Q]$), Case (2) ($p$ and $h$ odd) prints $N_{Q+1} = \frac{Q^{h-1} - Q}{Q^2 - 1}$ (repeating the formula from Case (1) for even $h$).
- **Note**: When $h$ is odd, $h - 1$ is even, so $Q^2 - 1$ divides $Q^{h-1} - 1$ rather than $Q^{h-1} - Q$ (e.g., at $Q = 3, h = 3$, $(Q^{h-1} - Q)/(Q^2 - 1) = 3/4 \notin \mathbb{Z}$, whereas the true count is $(Q^{h-1} - 1)/(Q^2 - 1) = 1$).
- **Formalization**: `FiniteField.bluherParameterCount_odd_of_odd_prime` in `PaperLib/FieldTheory/Finite/ProjectiveBinomial.lean` proves the corrected formula $N_{Q+1} = \frac{Q^{h-1} - 1}{Q^2 - 1}$.

### 6. Dual multiplier and invertibility hypothesis in Section 3, Lemma 8 (`main.tex`, lines 316–334)

- **Source location**: `main.tex`, Section 3, Lemma 8 (lines 316–334), `arXiv:2104.12942v1`.
- **Source statement**: If $F(x) = x^d$ is $c$-$\mathrm{PcN}$ over $\mathbb{F}_{p^m}$, the lemma states that $F'(x) = x^{d^{-1}}$ is $c'$-$\mathrm{PcN}$ with $c' = c^d$, without explicitly assuming $\gcd(d, p^m - 1) = 1$.
- **Note**: Substituting $y = c x^d$ ($c \neq 0$) gives $x = (c^{-1} y)^{d^{-1}} = (c^{-1})^{d^{-1}} y^{d^{-1}}$, so the dual equation is $(y + b)^{d^{-1}} - (c^{-1})^{d^{-1}} y^{d^{-1}} = a$ and the dual multiplier is $c' = (c^{-1})^{d^{-1}}$ rather than $c^d$ (they agree when $c \in \{0, 1, -1\}$). Furthermore, invertibility $\gcd(d, p^m - 1) = 1$ does not follow when $c = 1$ (since $a = 0$ is excluded; e.g., $x^2$ is $1$-$\mathrm{PcN}$ over $\mathbb{F}_3$ while $\gcd(2, 2) = 2$), so invertibility is assumed explicitly via a modular inverse $d'$ with $d d' \equiv 1 \pmod{|K| - 1}$.
- **Formalization**: `Papers.arxiv_2104_12942.isPcN_pow_inv_iff_of_ne_zero` (with dual multiplier `c⁻¹ ^ d'`), `Papers.arxiv_2104_12942.isPcN_pow_inv_iff_of_zero`, `Papers.arxiv_2104_12942.isPcN_pow_inv_of_zero_or_pm_one`, and `Papers.arxiv_2104_12942.isPcN_pow_inv_of_gold` in `Papers/arxiv_2104_12942/EvenChar.lean`.

### 7. Boundary remark on Section 3, Conjecture 13 (`main.tex`, lines 409–416)

- **Source location**: `main.tex`, Section 3, Conjecture 13 (lines 409–416), `arXiv:2104.12942v1`.
- **Note**: `EvenCharPcNConjecture` formalizes Conjecture 13 verbatim as a `Prop` predicate (not an axiom), and `evenChar_isPcN_of_conjecture_rhs` proves its sufficiency direction unconditionally. Because the verbatim statement quantifies over all $c \in \mathbb{F}_{2^m}$ without excluding $c = 0$, and every exponent $d$ with $\gcd(d, 2^m - 1) = 1$ is $0$-$\mathrm{PcN}$, the literal biconditional is refutable at $c = 0$ (for example, $m = 4, d = 7$ over $\mathbb{F}_{2^4}$, where $\gcd(7, 15) = 1$ but $7$ is not of the listed forms).

## Source & Attribution

- **Title**: *Several classes of PcN power functions over finite fields*
- **Authors**: Xiaoqiang Wang, Dabin Zheng
- **Source**: [https://arxiv.org/abs/2104.12942](https://arxiv.org/abs/2104.12942) (`arXiv:2104.12942v1`, submitted 2021-04-26)
- **Copyright**: Copyright © 2021 Xiaoqiang Wang and Dabin Zheng (retained by the copyright holders under the license below)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: In accordance with Section 5 of CC BY 4.0, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2104_12942/`, together with `README.md`, constitute an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or licensors is implied.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2104_12942/Defs.lean` | Sections 1–2 | Multiplicative $c$-derivative, $c$-differential uniformity, $\mathrm{PcN}$/$\mathrm{APcN}$, $c$-differential spectrum, power-function reductions, and $\gcd(p^k + 1, p^m - 1)$ preliminaries |
| `Papers/arxiv_2104_12942/EvenChar.lean` | Section 3 | Inverse-exponent $\mathrm{PcN}$ equivalences, Gold $\mathrm{PcN}$ characterization over $\mathbb{F}_{2^m}$, Frobenius/inverse families, $\mathbb{F}_{2^6}$ benchmark, and Conjecture 13 |
| `Papers/arxiv_2104_12942/OddCharHelpers.lean` | Sections 2 & 4 | Shared arithmetic, finite-field cardinality/characteristic, square-sum counting, and quadratic-extension (`QuadExt`) helpers |
| `Papers/arxiv_2104_12942/OddCharHalfPow.lean` | Section 2 | Sharp $(-1)$-$\mathrm{PcN}$ equivalence ($v_2(m) < v_2(k)$) and exact uniformity $(p^{\gcd(k, m)} + 1)/2$ ($v_2(k) \le v_2(m)$ with $1 \le k < m$) for $x^{(p^k + 1)/2}$ |
| `Papers/arxiv_2104_12942/OddCharSystems.lean` | Section 4 | Solution counts ($0$ or $4$), $b = \pm 1$ vanishing, and mutual exclusivity of Systems (I)–(IV) when $p^k \equiv p^m \equiv 3 \pmod{4}$ |
| `Papers/arxiv_2104_12942/OddCharThreeModFour.lean` | Section 4 | Classification of $(-1)$-$\mathrm{PcN}$ power functions when $p^m \equiv 3 \pmod{4}$ and concrete examples |
| `Papers/arxiv_2104_12942/OddCharOneModFour.lean` | Section 4 | $(-1)$-$\mathrm{PcN}$ power functions when $p^m \equiv 1 \pmod{4}$ and concrete examples (with repaired $d = 273$ for $p = 17, m = 3$) |
| `Papers/arxiv_2104_12942/OddCharPcN.lean` | Section 4 | Re-export module for `OddCharThreeModFour` and `OddCharOneModFour` |
| `Papers/arxiv_2104_12942/OddCharAPcN.lean` | Section 4 | $\mathrm{APcN}$ characterizations and $a = 1$ $c$-differential spectra of $x^{p^k + 1}$ ($k > 0$) and $x^2$ ($k = 0$) in odd characteristic |
| `Papers/arxiv_2104_12942/Errata.lean` | Sections 2 & 4 | Counterexamples and amended statements for Lemma 3, Example 19, and Theorem 22 (Part 2) |

## Statement Fidelity Table

| Source Label / Location | Source Statement | Lean Declaration | Module | Status | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 1, Definition 1 | Multiplicative $c$-derivative ${}_c D_a F$, $c$-differential uniformity ${}_c\Delta_F$, $\mathrm{PcN}$ (${}_c\Delta_F = 1$), $\mathrm{APcN}$ (${}_c\Delta_F = 2$) | `cDeriv`, `cDiffCount`, `cDiffUniformity`, `IsCDiffUniform`, `IsPcN`, `IsAPcN`, `isPcN_iff_forall_existsUnique`, `isPcN_iff_forall_bijective`, `not_isPcN_one_of_charTwo`, `isAPcN_iff` | `Defs.lean` | Proved | Standard | Exact definitions and characterizations over arbitrary finite fields $K$ |
| Section 2, Lemma 2 | Reduction of ${}_c\Delta_{x^d}$ to ${}_c\Delta_{x^d}(1, b)$ and $\gcd(d, |K| - 1)$ | `cDiffCount_pow_eq_one_div`, `cDiffCount_pow_zero_eq_zero`, `cDiffCount_pow_zero_of_ne_zero`, `cDiffUniformity_pow_of_ne_one`, `cDiffUniformity_pow_of_ne_one_sSup`, `cDiffUniformity_pow_one`, `isPcN_pow_iff_of_ne_one`, `isAPcN_pow_iff_of_ne_one` | `Defs.lean` | Proved (Repaired) | Standard | Explicit $c \neq 1$ guard with separate $c = 1$ theorem; see `## Formalization Notes` |
| Section 2, Lemma 3 | $(-1)$-$\mathrm{PcN}$ characterization and uniformity of $F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^m}$ ($p$ odd) | `half_pow_add_one_isPcN_iff`, `half_pow_add_one_isPcN_of_lt`, `half_pow_add_one_cDiffUniformity_eq_of_gt`, `half_pow_add_one_cDiffUniformity_eq_of_le`, `half_pow_add_one_lemma3`, `erratum_section2_lemma3_counterexample` | `OddCharHalfPow.lean`, `Errata.lean` | Proved (Repaired) | Standard | Sharp condition is $v_2(m) < v_2(k)$ (rather than $v_2(m) \le v_2(k) + 1$), and ${}_{-1}\Delta_F = (p^{\gcd(k, m)} + 1)/2$ for all $v_2(k) \le v_2(m)$ ($1 \le k < m$); see `## Formalization Notes` |
| Section 2, Definition 4 | $c$-differential spectrum $\mathbb{S} = \{\omega_0, \dots, \omega_{{}_c\Delta_F}\}$ and identities $\sum \omega_i = |K|$, $\sum i \omega_i = |K|$ | `cDiffFreq`, `cDiffSpectrum`, `sum_cDiffFreq`, `sum_mul_cDiffFreq` | `Defs.lean` | Proved | Standard | Proved for general $F : K \to K$ |
| Section 2, Lemma 5 | Bluher's theorem: root counts $\{0, 1, 2, p^{\gcd(m, k)} + 1\}$ and parameter frequencies of $x^{p^k + 1} - b x + b$ ($b \in K^\times$) | `FiniteField.bluherRootCount_mem_of_ne_zero`, `FiniteField.bluherParameterCount_even`, `FiniteField.bluherParameterCount_odd_of_odd_prime`, `FiniteField.bluherParameterCount_odd_of_even_prime`, `FiniteField.bluherParameterCount_top_eq_zero_iff` | `PaperLib/FieldTheory/Finite/ProjectiveBinomial.lean` | Proved (Repaired) | Standard | Repairs Case (2) $N_{Q+1} = (Q^{h-1} - 1)/(Q^2 - 1)$; see `## Formalization Notes` |
| Section 2, Lemma 6 | Evaluation of $\gcd(p^k + 1, p^m - 1)$ and $\gcd(2^k + 1, 2^m - 1)$ | `gcd_pow_add_one_pow_sub_one`, `gcd_two_pow_add_one_two_pow_sub_one` | `Defs.lean` | Proved | Standard | Specializes `PaperLib.FieldTheory.Finite.PowerGcd` |
| Section 2, Lemma 7 | Linear modular congruence $a x \equiv b \pmod{m}$ solvability | `exists_mul_modEq_iff_gcd_dvd`, `exists_mul_modEq_one_iff_isCoprime` | `Defs.lean` | Proved | Standard | Exact iff characterization |
| Section 3, Lemma 8 | Inverse-exponent $\mathrm{PcN}$ equivalence between $x^d$ and $x^{d^{-1}}$ | `isPcN_pow_inv_iff_of_ne_zero`, `isPcN_pow_inv_iff_of_zero`, `isPcN_pow_inv_of_zero_or_pm_one`, `isPcN_pow_inv_of_gold` | `EvenChar.lean` | Proved (Repaired) | Standard | Uses true dual multiplier $(c^{-1})^{d^{-1}}$ and explicit invertibility $d d' \equiv 1 \pmod{|K| - 1}$; see `## Formalization Notes` |
| Section 3, Theorem 9 | $F(x) = x^{2^k + 1}$ over $\mathbb{F}_{2^m}$ is $c$-$\mathrm{PcN}$ iff $v_2(m) \le v_2(k)$ and $c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$ | `gold_isPcN_iff` | `EvenChar.lean` | Proved | Standard | Exact iff characterization |
| Section 3, Corollary 11 | Frobenius and inverse-exponent $\mathrm{PcN}$ families over $\mathbb{F}_{2^m}$ | `evenChar_isPcN_of_frobenius`, `evenChar_isPcN_of_gold_frobenius`, `evenChar_isPcN_of_gold_frobenius_inv`, `IsEvenCharPcNExponentCondition`, `evenChar_isPcN_of_condition` | `EvenChar.lean` | Proved | Standard | All three explicit families covered |
| Section 3, Example 12 | Exhaustive verification over $\mathbb{F}_{2^6}$ for the $17$ exponents $d \in \{1, 2, 4, 8, 10, 13, 16, 17, 19, 20, 26, 32, 34, 38, 40, 41, 52\}$ | `evenChar_example_m6` | `EvenChar.lean` | Proved | Standard | Verified over any field of cardinality $2^6$ |
| Section 3, Conjecture 13 | Open characterization of $c$-$\mathrm{PcN}$ monomials over $\mathbb{F}_{2^m}$ | `EvenCharPcNConjecture`, `evenCharPcNConjecture_def`, `evenChar_isPcN_of_conjecture_rhs` | `EvenChar.lean` | Stated + Sufficiency Proved | Standard | Canonical open-conjecture `Prop` predicate; see `## Formalization Notes` for $c = 0$ |
| Section 4, Lemma 14 | Solution count of Systems (I)–(IV) is $0$ or $4$ when $p^k \equiv p^m \equiv 3 \pmod{4}$, and $0$ when $b = \pm 1$ | `SystemI`, `SystemII`, `SystemIII`, `SystemIV`, `systemISolCount_eq_zero_or_four`, `systemIISolCount_eq_zero_or_four`, `systemIIISolCount_eq_zero_or_four`, `systemIVSolCount_eq_zero_or_four`, `systemSolCount_eq_zero_of_eq_pm_one` | `OddCharSystems.lean` | Proved | Standard | Exact $4$-to-$1$ parameterization via roots of unity plus $b = \pm 1$ vanishing |
| Section 4, Lemma 15 | Systems (I)–(IV) are pairwise mutually exclusive for any $b \in \mathbb{F}_{p^m}$ | `systems_mutually_exclusive` | `OddCharSystems.lean` | Proved | Standard | All 6 pairwise exclusions proved |
| Section 4, Theorem 16 | When $p^m \equiv 3 \pmod{4}$ and $d(p^k + 1) \equiv 2 \pmod{p^m - 1}$, $x^d$ is $(-1)$-$\mathrm{PcN}$ iff $d$ is odd | `oddChar_three_mod_four_isPcN_iff` | `OddCharThreeModFour.lean` | Proved | Standard | Covers both $p^k \equiv 1 \pmod{4}$ and $p^k \equiv 3 \pmod{4}$ |
| Section 4, Example 17 | Concrete instances $(p, m, d) \in \{(3, 5, 61), (7, 3, 43), (11, 3, 111)\}$ with $c = -1, k = 1$ | `oddChar_three_mod_four_examples` | `OddCharThreeModFour.lean` | Proved | Standard | Instantiates `oddChar_three_mod_four_isPcN_iff` |
| Section 4, Theorem 18 | When $p^m \equiv 1 \pmod{4}$, $v_2(k) = v_2(m)$, and $d \frac{p^k + 1}{2} \equiv \frac{p^m + 1}{2} \pmod{p^m - 1}$, $x^d$ is $(-1)$-$\mathrm{PcN}$ | `oddChar_one_mod_four_isPcN` | `OddCharOneModFour.lean` | Proved | Standard | Complete algebraic curve parameterization over $\mathbb{F}_{p^{2m}}$ |
| Section 4, Example 19 | Concrete instances $(p, m, d) \in \{(5, 5, 3645), (13, 3, 157), (17, 3, 273)\}$ with $c = -1, k = 1$ | `oddChar_one_mod_four_examples`, `erratum_section4_example19_counterexample`, `erratum_section4_example19_repaired` | `OddCharOneModFour.lean`, `Errata.lean` | Proved (Repaired) | Standard | Repaired $d = 111 \mapsto 273$ for $(17, 3)$; see `## Formalization Notes` |
| Section 4, Theorem 22 | $\mathrm{APcN}$ property and $a = 1$ differential spectra of $x^{p^k + 1}$ ($k > 0$) for $c \in \mathbb{F}_{p^{\gcd(m, k)}} \setminus \{1\}$ and $c \notin \mathbb{F}_{p^{\gcd(m, k)}}$ | `oddChar_pow_add_one_isAPcN_of_mem_subfield`, `oddChar_pow_add_one_nontriv_apcn_of_notMem_subfield`, `oddChar_pow_add_one_nontriv_apcn_of_lt`, `erratum_section4_theorem22_part2_counterexample` | `OddCharAPcN.lean`, `Errata.lean` | Proved (Repaired) | Standard | Part 2 holds for the nontrivial $a = 1$ slice $\max_{b \in K} {}_c\Delta_F(1, b) = 2$ (at $a = 0$, ${}_c\Delta_F(0, 1 - c) = p^{m/2} + 1 > 2$); see `## Formalization Notes` |
| Section 4, Remark 23 ($k = 0$) | For $c \neq 1$, $F(x) = x^2$ is $c$-$\mathrm{APcN}$ over $\mathbb{F}_{p^m}$ with $a = 1$ spectrum $\{(p^m - 1)/2, 1\}$ | `oddChar_sq_isAPcN` | `OddCharAPcN.lean` | Proved | Standard | Covers $k = 0$ squaring case |
