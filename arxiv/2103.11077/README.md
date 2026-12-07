# Permanents of $2\times 2$ Matrices Modulo $n$ (`arXiv:2103.11077v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Ayush Bohra and A. Satyanarayana Reddy, *Permanents of $2\times 2$ Matrices Modulo $n$*, `arXiv:2103.11077v1` (*PUMP Journal of Undergraduate Research*, Vol. 4, 2021, 141–145) (including exact characterizations, repaired value counts, and the explicit $n = 24$ counterexample for Corollary 2.4; see `## Formalization Notes`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified during the Lean 4 formalization of Ayush Bohra and A. Satyanarayana Reddy, *Permanents of $2\times 2$ Matrices Modulo $n$*, `arXiv:2103.11077v1` (*PUMP Journal of Undergraduate Research*, Vol. 4, 2021, 141–145).

### Item 1: Typographical Exponent in Corollary 2.4(ii) (`main.tex`, line 358)

- **Source statement (`arXiv:2103.11077v1`, Corollary 2.4(ii))**:
  > Let $n = 2^{a}p_{1}^{a_1}\cdots p_{r}^{a_r} \in \mathbb{N},$ where $a > 0.$ Then $g_n(x)$ takes $2^{r - 1} + 1$ possible values.
- **Note**: The exponent should be $r$, not $r - 1$: $g_n(x)$ takes $0$ whenever $2 \mid x$ (contributing $1$ value) and $g_{2^a}(1)\prod_{i=1}^r g_{p_i^{a_i}}(x)$ whenever $2 \nmid x$ (contributing up to $2^r$ nonzero values, one for each subset of $\{p_1, \dots, p_r\}$ dividing $x$), giving $2^r + 1$ values rather than $2^{r - 1} + 1$.
- **Explicit counterexample ($n = 24$, $r = 1$)**: Taking $n = 24 = 2^3 \cdot 3^1$ ($a = 3 > 0$, $r = 1$), the paper's formula $2^{r - 1} + 1$ yields $2^{0} + 1 = 2$, whereas the paper's own second worked example (`main.tex`, lines 408–415) explicitly computes the **three** distinct values $\{0, 7680, 3072\}$ ($3 = 2^1 + 1$).
- **Lean formalization**:
  - `range_g_two_mul_odd_prime_prod` characterizes the exact value set $\{0\} \cup \{g_{2^a}(1)\,\Phi_{S,e}(I) \mid I \subseteq S\}$.
  - `ncard_range_g_two_mul_odd_prime_prod_le` establishes the unconditional bound $|\operatorname{range}(g_n)| \le 2^r + 1$.
  - `ncard_range_g_two_mul_odd_prime_prod_eq_of_injOn` proves the corrected count $|\operatorname{range}(g_n)| = 2^r + 1$ whenever the $2^r$ odd-prime subset products are distinct.
  - `corollary_2_4_ii_counterexample_24` formally proves `(Set.range (g 24)).ncard = 3 ∧ (Set.range (g 24)).ncard ≠ 2 ^ (1 - 1) + 1`.

### Item 2: Implicit Distinctness of Subset Products in Corollary 2.4 (`main.tex`, lines 356–359)

- **Source statement (`arXiv:2103.11077v1`, Corollary 2.4)**: Claims that for $n = p_1^{a_1}\cdots p_r^{a_r}$ (respectively $n = 2^a p_1^{a_1}\cdots p_r^{a_r}$ with $a > 0$), $g_n(x)$ takes $2^r$ (respectively $2^r + 1$) possible values.
- **Note**: For every odd prime $p$ and $k \ge 1$, the ratio
  $$\frac{g_{p^k}(1)}{g_{p^k}(0)} = \frac{p^{3(k-1)}(p-1)(p^2+1)}{p^{3(k-1)}(p-1)^3} = \frac{p^2 + 1}{(p - 1)^2} > 1$$
  depends only on $p$. The cardinality of $\operatorname{range}(g_n)$ equals $2^r$ (or $2^r + 1$ when $2 \mid n$) if and only if the $2^r$ subset products $\prod_{p \in I} \frac{p^2+1}{(p-1)^2}$ for $I \subseteq \{p_1, \dots, p_r\}$ are pairwise distinct. While distinctness holds unconditionally for $r \le 2$ (since $\frac{p^2+1}{(p-1)^2}$ is strictly decreasing in $p \ge 3$), for $r \ge 3$ distinctness is an arithmetic property of the tuple $(p_1, \dots, p_r)$ rather than an automatic consequence of $p_1, \dots, p_r$ being distinct odd primes.
- **Lean formalization**:
  - `ncard_range_g_odd_prime_prod_le` and `ncard_range_g_two_mul_odd_prime_prod_le` prove the unconditional upper bounds $2^r$ and $2^r + 1$ for arbitrary $r \ge 0$.
  - `ncard_range_g_odd_prime_prod_eq_of_injOn` and `ncard_range_g_two_mul_odd_prime_prod_eq_of_injOn` prove exact equality $2^r$ and $2^r + 1$ under `Set.InjOn (oddPrimePowSubsetValue S e) (S.powerset : Set (Finset ℕ))`.
  - `oddPrimePowSubsetValue_injOn_of_card_le_two` proves this injectivity hypothesis unconditionally whenever $r = |S| \le 2$.

### Item 3: Positive-Integer Convention $\mathbb{N} = \{1, 2, \dots\}$ and $d = 1$ in Corollary 2.5 (`main.tex`, lines 206, 266, 289, 363, 368)

- **Source convention (`arXiv:2103.11077v1`)**: Throughout the paper, $\mathbb{N}$ denotes the positive integers $\{1, 2, 3, \dots\}$ (e.g., $n \in \mathbb{N}$ as a modulus of $\mathbb{Z}_n$, $k \in \mathbb{N}$ in $p^k$ where $p^{k-1}$ appears, and in Corollary 2.5's proof `main.tex:368` where the text writes "$(k, n) = d > 1$" while the sum $\sum_{d \mid n} \varphi(n/d)\, g_n(d)$ includes $d = 1$).
- **Lean formalization**: Since Lean's `ℕ` starts at `0`, every modulus hypothesis is stated cleanly with `[NeZero n]` (for $n \ge 1$) and every prime-power exponent with `(hk : 0 < k)` (for $k \ge 1$). In Corollary 2.5 (`sum_totient_mul_g`), `g_eq_g_gcd` handles all divisors $d \mid n$ uniformly, including $d = 1$ and $n = 1$.

## Source & Attribution

- **Title**: *Permanents of $2\times 2$ Matrices Modulo $n$*
- **Author(s)**: Ayush Bohra, A. Satyanarayana Reddy
- **Copyright**: Copyright © 2021 Ayush Bohra, A. Satyanarayana Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11077 (`arXiv:2103.11077v1`); PUMP Journal of Undergraduate Research, Vol4, 2021, 141-145
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2103_11077.lean`](Papers/arxiv_2103_11077/): Top-level barrel module re-exporting the formalization.
- [`Papers/arxiv_2103_11077/Defs.lean`](Papers/arxiv_2103_11077/Defs.lean): Definition of $2\times 2$ permanents over $\mathbb{Z}/n\mathbb{Z}$ (`permanent_fin_two`), the column-negation bijection $F_n(x) \simeq D_n(x)$ (`matPermSetEquivDetSet`), the invertible permanent fibers $G_n(x)$ (`glPermSet`), the counting function $g_n(x)$ (`g`), and the reduction homomorphism $\psi : \mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z}) \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ (`glReductionHom`).
- [`Papers/arxiv_2103_11077/Multiplicativity.lean`](Papers/arxiv_2103_11077/Multiplicativity.lean): Chinese Remainder Theorem bijections for $F_{ab}(x)$ (`matPermSetCrtEquiv`) and $G_{ab}(x)$ (`glPermSetCrtEquiv`), multiplicativity of $|F_n(x)|$ (`card_matPermSet_mul_of_coprime`) and $g_n(x)$ (`g_mul_of_coprime`, `g_prod_of_pairwise_coprime`), unit-scaling invariance (`glPermSetUnitEquiv`, `g_eq_g_one_of_isUnit`, `g_eq_g_one_of_coprime`), and the order formula $|\mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z})| = p^{4(k-1)}(p^2 - p)(p^2 - 1)$ (`card_gl_prime_pow`).
- [`Papers/arxiv_2103_11077/PrimePowers.lean`](Papers/arxiv_2103_11077/PrimePowers.lean): Entry-unit characterization for $G_n(0)$ (`isUnit_entry_of_mem_glPermSet_zero`, `coprime_entry_val_of_mem_glPermSet_zero`), the odd prime power zero formula $g_{p^k}(0) = (p^k - p^{k-1})^3$ (`g_prime_pow_zero`), parity vanishing $g_{2^k}(0) = 0$ (`g_two_pow_zero`), the shear bijection $\lambda : G_{p^k}(0) \simeq G_{p^k}(p^i)$ (`glPermSetShearEquiv`), prime power reduction (`g_prime_pow_of_dvd`, `g_prime_pow_of_not_dvd`, `g_prime_pow_ite`), GCD invariance (`g_eq_g_gcd`, `g_eq_of_gcd_eq`), the divisor-sum partition $|\mathrm{GL}_2(\mathbb{Z}/n\mathbb{Z})| = \sum_{d \mid n} \varphi(n/d)\, g_n(d)$ (`sum_totient_mul_g`), and closed formulas for $g_{p^k}(1)$ (`g_prime_pow_one`) and $g_{2^k}(1)$ (`g_two_pow_one`).
- [`Papers/arxiv_2103_11077/ValueCounts.lean`](Papers/arxiv_2103_11077/ValueCounts.lean): Section 1 GCD invariance (`card_matPermSet_eq_of_gcd_eq`) and divisor partition (`sum_totient_mul_card_matPermSet`, `pow_four_eq_sum_totient_mul_card_matPermSet`) for $|F_n(x)|$, exact value-set characterizations and count theorems for Corollary 2.4 (`range_g_odd_prime_prod`, `ncard_range_g_odd_prime_prod_le`, `ncard_range_g_odd_prime_prod_eq_of_injOn`, `oddPrimePowSubsetValue_injOn_of_card_le_two`, `range_g_two_mul_odd_prime_prod`, `ncard_range_g_two_mul_odd_prime_prod_le`, `ncard_range_g_two_mul_odd_prime_prod_eq_of_injOn`), the explicit counterexample at $n = 24$ (`corollary_2_4_ii_counterexample_24`), and all numerical evaluations in Worked Examples 1 and 2 (`g_75_*`, `range_g_75`, `ncard_range_g_75`, `g_24_*`, `range_g_24`).

## Paper-to-Lean Fidelity Table

| Paper Item (`main.tex` lines) | Lean Declaration | Module | Carrier / Signature Summary | Status | Notes / Formalization notes |
|:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1.1 (`191–200`) | `permanent_fin_two` | `Defs.lean` | `Matrix.permanent A = A 0 0 * A 1 1 + A 0 1 * A 1 0` on `Matrix (Fin 2) (Fin 2) R` | Faithful | Proved for general `CommRing R`, specialized to `ZMod n` |
| Section 1 $D_n(x), F_n(x)$ & column-negation bijection (`206–221`) | `matDetSet`, `matPermSet`, `matPermSetEquivDetSet`, `card_matPermSet_eq_card_matDetSet` | `Defs.lean` | `matPermSet n x ≃ matDetSet n x` on `Matrix (Fin 2) (Fin 2) (ZMod n)` | Faithful | Valid for all `n : ℕ` and `x : ℤ` |
| Section 1 property 1: multiplicativity of $\|F_n(x)\|$ (`224–225`) | `matPermSetCrtEquiv`, `card_matPermSet_mul_of_coprime` | `Multiplicativity.lean` | `a.Coprime b → Nat.card (matPermSet (a * b) x) = Nat.card (matPermSet a x) * Nat.card (matPermSet b x)` | Faithful | Uses `ZMod.chineseRemainder` |
| Section 1 property 2: GCD invariance of $\|F_n(x)\|$ (`226–227`) | `card_matPermSet_eq_of_gcd_eq` | `ValueCounts.lean` | `[NeZero n] → Int.gcd a n = Int.gcd b n → Nat.card (matPermSet n a) = Nat.card (matPermSet n b)` | Faithful | Extended from $n,x,y \in \mathbb{N}$ to `[NeZero n]`, `a b : ℤ` |
| Section 1 equation: $\|M_2(\mathbb{Z}_n)\| = \sum_{d \mid n} \varphi(n/d)\|F_n(d)\|$ (`229–230`) | `sum_totient_mul_card_matPermSet`, `pow_four_eq_sum_totient_mul_card_matPermSet` | `ValueCounts.lean` | `n ^ 4 = ∑ d ∈ n.divisors, Nat.totient (n / d) * Nat.card (matPermSet n d)` | Faithful | Fiberwise partition by $\gcd(\mathrm{perm}(A), n) = d$ |
| Section 1 $G_n(x), g_n(x)$ (`232–234`) | `glPermSet`, `g` | `Defs.lean` | `glPermSet n x : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod n))`, `g n x := Nat.card (glPermSet n x)` | Faithful | Canonical `Matrix.GeneralLinearGroup (Fin 2) (ZMod n)` |
| Section 1 Eq. (`\ref{eq-one}`): $\|\mathrm{GL}_2(\mathbb{Z}_{p^k})\|$ (`241–244`) | `glReductionHom`, `glReductionHom_surjective`, `card_ker_glReductionHom`, `card_gl_prime`, `card_gl_prime_pow` | `Defs.lean`, `Multiplicativity.lean` | `Nat.card (GL_2 (ZMod (p ^ k))) = p ^ (4 * (k - 1)) * (p ^ 2 - p) * (p ^ 2 - 1)` | Faithful | Uses `Matrix.card_GL_field` for $k=1$ and kernel counting |
| Remark 2.1 (`\ref{rem:rp}`, `258–265`) | `isUnit_entry_of_mem_glPermSet_zero`, `coprime_entry_val_of_mem_glPermSet_zero` | `PrimePowers.lean` | `A ∈ glPermSet n 0 → IsUnit (A i j)` and `Nat.Coprime (A i j).val n` | Faithful | Proved for all four entries `(i, j)` |
| Section 2 Eq. (`\ref{eq-two}`): $g_{p^k}(0)$ (`266–269`) | `g_prime_pow_zero_eq_totient_cube`, `g_prime_pow_zero` | `PrimePowers.lean` | `p.Prime → p ≠ 2 → 0 < k → g (p ^ k) 0 = (p ^ k - p ^ (k - 1)) ^ 3` | Faithful | Explicit parametrization $(a, b, c) \mapsto \begin{bmatrix}a & b \\ c & -a^{-1}bc\end{bmatrix}$ |
| Proposition 2.2 (`\ref{pro:multg}`, `279–285`) | `glPermSetCrtEquiv`, `g_mul_of_coprime`, `g_prod_of_pairwise_coprime` | `Multiplicativity.lean` | `a.Coprime b → g (a * b) x = g a x * g b x` | Faithful | CRT bijection restricted to invertible matrices |
| Proposition 2.3(i) (`\ref{pro:zero}`, `288–343`) | `glPermSetShearEquiv`, `g_prime_pow_of_dvd`, `g_two_pow_zero` | `PrimePowers.lean` | `(p : ℤ) ∣ x → g (p ^ k) x = g (p ^ k) 0` and `g (2 ^ k) 0 = 0` | Faithful | Shear bijection $\lambda$ + unit row scaling $h_m$ |
| Proposition 2.3(ii) (`\ref{pro:zero}`, `291, 344–353`) | `glPermSetUnitEquiv`, `g_eq_g_one_of_isUnit`, `g_eq_g_one_of_coprime`, `g_prime_pow_of_not_dvd` | `Multiplicativity.lean`, `PrimePowers.lean` | `¬ ((p : ℤ) ∣ x) → g (p ^ k) x = g (p ^ k) 1` | Faithful | Via general coprime-scaling invariance $g_n(k) = g_n(1)$ |
| Corollary 2.4(i)–(ii) (`355–359`) | `range_g_odd_prime_prod`, `ncard_range_g_odd_prime_prod_le`, `ncard_range_g_odd_prime_prod_eq_of_injOn`, `oddPrimePowSubsetValue_injOn_of_card_le_two`, `range_g_two_mul_odd_prime_prod`, `ncard_range_g_two_mul_odd_prime_prod_le`, `ncard_range_g_two_mul_odd_prime_prod_eq_of_injOn`, `corollary_2_4_ii_counterexample_24` | `ValueCounts.lean` | Exact value sets, upper bounds $2^r$ and $2^r + 1$, exact counts under subset-product distinctness (unconditional for $r \le 2$), and $n = 24$ disproof | Corrected | See `## Formalization Notes` Items 1–2 ($2^{r-1}+1 \to 2^r+1$ and subset-product distinctness) |
| Corollary 2.5 (`\ref{thm:main}`, `361–372`) | `g_eq_g_gcd`, `g_eq_of_gcd_eq`, `sum_totient_mul_g` | `PrimePowers.lean` | `Nat.card (GL_2 (ZMod n)) = ∑ d ∈ n.divisors, Nat.totient (n / d) * g n d` | Faithful | Includes $n = 1$ boundary case via `g_eq_g_gcd` |
| Corollary 2.6(i)–(iv) (`374–386`) | `g_prime_pow_zero`, `g_prime_pow_one`, `g_two_pow_zero`, `g_two_pow_one` | `PrimePowers.lean` | Closed formulas for $g_{p^k}(0)$, $g_{p^k}(1)$, $g_{2^k}(0)$, $g_{2^k}(1)$ | Faithful | Derived from Eqs. (`\ref{eq-one}`), (`\ref{eq-two}`), Prop. 2.3, Cor. 2.5 |
| Section 2 Worked Example 1: $n = 75$ (`393–405`) | `g_75_zero`, `g_75_one`, `g_75_three`, `g_75_five`, `g_75_fourteen`, `g_75_thirty_five`, `range_g_75`, `ncard_range_g_75` | `ValueCounts.lean` | Values $64000, 260000, 104000, 160000$ and $\mathrm{range}(g_{75})$ | Faithful | All 6 evaluations plus complete 4-element value set verified |
| Section 2 Worked Example 2: $n = 24$ (`408–419`) | `g_24_zero`, `g_24_one`, `g_24_three`, `g_24_fourteen`, `g_24_thirty_five`, `range_g_24` | `ValueCounts.lean` | Values $0, 7680, 3072$ and $\mathrm{range}(g_{24})$ | Faithful | All 5 evaluations plus complete 3-element value set verified |
