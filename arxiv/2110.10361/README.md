# Formalization of *Some $q$-congruences involving central $q$-binomial coefficients*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source `main.tex` of He-Xia Ni, *Some $q$-congruences involving central $q$-binomial coefficients* (`arXiv:2110.10361`, dated 2021-10-19; `\end{document}` at line 565).

---

### 1. Boundary Discrepancy in Corollary 1.3, eq. `` ($d = n - 1$ and $d = n - 2$)

- **Source location**: `main.tex`, Corollary 1.3 (``), eq. `` (lines 222–231), and its proof (lines 466–487).
- **Note**: Corollary 1.3 states eq. `` for all $n \ge 1$ and $1 \le d \le n - 1$. In the proof (lines 469–475 for $n \equiv d \pmod 2$, and lines 481–485 for $n \not\equiv d \pmod 2$), the sum over $1 \le k \le m$ (where $m = \lfloor (n + 1 - d) / 2 \rfloor$) is split into three pieces: the top endpoint $k = m$, the bottom endpoint $k = 1$, and the interior sum $2 \le k \le m - 1$. This decomposition requires $m \ge 2$, i.e., $d \le n - 3$. When $d = n - 1$ ($n \ge 2$) or $d = n - 2$ ($n \ge 3$), one has $m = 1$, so the single summand $k = 1$ is counted twice in the stated right-hand side of ``.
- **Counterexamples**:
  - For $n = 2, d = 1$ ($d = n - 1$, $n \not\equiv d \pmod 2$): the left-hand side of `` is $[1]_q \cdot q \binom{2}{2}_q (-q^2; q)_1 / [1]_q = q (1 + q^2) \equiv 2 q^{-1} \pmod{\Phi_2(q)}$, whereas the stated right-hand side evaluates to $2 q^{-1} + 2 q^{-1} (1 + q^2) \equiv 6 q^{-1} \pmod{\Phi_2(q)}$. Their difference is $4 q^{-1} \not\equiv 0 \pmod{\Phi_2(q)}$ (since $\Phi_2(q) = q + 1 \nmid 4$ in $\mathbb{Q}[q]$).
    - Formalized disproof: `Papers.arxiv_2110_10361.corollary_1_3_first_paper_counterexample_2_1` in `Papers/arxiv_2110_10361/SecondCongruences.lean`.
  - For $n = 3, d = 1$ ($d = n - 2$, $n \equiv d \pmod 2$): the left-hand side of `` reduces to $-2 q^{-4} (1 + q) \pmod{\Phi_3(q)}$, whereas the stated right-hand side reduces to $-4 q^{-4} (1 + q) \pmod{\Phi_3(q)}$. Their difference is $2 q^{-4} (1 + q) \not\equiv 0 \pmod{\Phi_3(q)}$ (since $\deg \Phi_3 = 2 > 1 = \deg(2 + 2 q)$).
    - Formalized disproof: `Papers.arxiv_2110_10361.corollary_1_3_first_paper_counterexample_3_1` in `Papers/arxiv_2110_10361/SecondCongruences.lean`.
- **Formalization**:
  - For $1 \le d \le n - 3$, the source statement holds verbatim: `Papers.arxiv_2110_10361.corollary_1_3_first`.
  - For $d = n - 1$ ($n \ge 2$), the exact congruence modulo $\Phi_n(q)$ is $2 q^{-1}$: `Papers.arxiv_2110_10361.corollary_1_3_first_boundary_sub_one`.
  - For $d = n - 2$ ($n \ge 3$), the exact congruence modulo $\Phi_n(q)$ is $-2 q^{-4} (1 + q)$: `Papers.arxiv_2110_10361.corollary_1_3_first_boundary_sub_two`.
  - Note: Corollary 1.4, eq. `` holds verbatim for all $1 \le d < p^a$ (including $d = p^a - 1$ and $d = p^a - 2$) when derived from these repaired boundary cases (`Papers.arxiv_2110_10361.corollary_1_4_first`).

---

### 2. Sign Discrepancy in Corollary 1.4, eq. `` ($p^a \equiv d \pmod 2$)

- **Source location**: `main.tex`, Corollary 1.4 (``), eq. `` (lines 252–256).
- **Note**: Eq. `` splits on the parity of $p^a - d$ and asserts that for an odd prime $p$, $a \ge 1$, and $1 \le d \le p^a - 1$,
  $$d \sum_{k=1}^{p^a} \frac{\binom{2 k}{k + d}}{k \, 4^k} \equiv \begin{cases} 1/2 & \text{if } p^a \not\equiv d \pmod 2, \\ -1/2 & \text{if } p^a \equiv d \pmod 2 \end{cases} \pmod p.$$
  However, eq. `` in Corollary 1.3 splits on the parity of $n$ (not $n - d$): its right-hand side is $2 q^{-\binom{d}{2}}$ when $n$ is odd and $-2 q^{-\binom{d}{2}}$ when $n$ is even. Setting $n = p^a$ with $p$ an odd prime forces $n$ to be odd for every $d$, so taking $q \to 1$ yields $4^{p^a} \cdot d \sum_{k=1}^{p^a} \frac{\binom{2k}{k+d}}{k 4^k} \equiv 2 \pmod p$. Since $4^{p^a} = 4 \cdot 4^{p^a - 1} \equiv 4 \pmod p$ by Fermat's Little Theorem, dividing by $4$ gives $1/2 \pmod p$ unconditionally for all $1 \le d < p^a$, regardless of the parity of $d$.
- **Counterexample**:
  - For $p = 3, a = 1, d = 1$ (where $3^1 = 3 \equiv 1 \pmod 2$):
    $$1 \cdot \sum_{k=1}^{3} \frac{\binom{2k}{k+1}}{k \, 4^k} = \frac{1}{4} + \frac{4}{32} + \frac{15}{192} = \frac{29}{64}.$$
    Modulo $3$, $\frac{29}{64} - \frac{1}{2} = -\frac{3}{64} \equiv 0 \pmod 3$, whereas $\frac{29}{64} - \left(-\frac{1}{2}\right) = \frac{61}{64}$ with $3 \nmid 61$, so the stated $-1/2$ branch fails.
  - Formalized disproof: `Papers.arxiv_2110_10361.corollary_1_4_second_paper_counterexample` in `Papers/arxiv_2110_10361/SecondCongruences.lean`.
- **Formalization**:
  - `Papers.arxiv_2110_10361.corollary_1_4_second_repaired` proves `RatModEq p (d * ∑ k ∈ Icc 1 (p^a), (2*k).choose (k+d) / (k * 4^k)) (1 / 2)` for every odd prime $p$, $a \ge 1$, and $1 \le d < p^a$.

---

### 3. Minor Typographical Notes

- **Missing parentheses in Theorem 1.1, eq. `` (`main.tex`, line 170)**: the numerator is typeset as `q^{(j^2-3j+k^2-k)/2-d^2+1}1+q^{j-1}` without parentheses around `1 + q^{j-1}`. Lines 365–369 of the proof explicitly write the intended product `q^{(j^2-3j+k^2-k)/2-d^2+1}(1+q^{j-1})`, which is formalized in `Papers.arxiv_2110_10361.theorem_1_1_second`.
- **Symbol typo in proof of Theorem 1.1 (`main.tex`, line 346, ``)**: the third term is printed as `q^{3d+3} X(n+1, d+2)` where `S(n+1, d+2)` is intended (as used immediately below on line 353).
- **Integrality of summands when $p \mid k$ in Corollary 1.4 (`main.tex`, lines 243–257)**: when $a \ge 2$ (and at $k = p^a$ in `` even for $a = 1$), the index $k$ can be divisible by $p$, so individual terms $\frac{d}{k} \binom{2k}{k+d}$ must be interpreted in $\mathbb{Q}$ (as $p$-integral rationals via the $q$-ballot divisibility $[k]_q \mid [d]_q \binom{2k}{k+d}_q$ in $\mathbb{Z}[q]$, formalized as `QAnalogue.polyQInt_dvd_polyQInt_mul_polyQBinom_two_mul`) rather than by inverting $k$ in $\mathbb{Z}/p\mathbb{Z}$. Accordingly, Corollary 1.4 is formalized via the $p$-local rational congruence predicate `Papers.arxiv_2110_10361.RatModEq p`.

## Source & Attribution

- **Title**: *Some $q$-congruences involving central $q$-binomial coefficients*
- **Author(s)**: He-Xia Ni
- **Copyright**: Copyright © 2021 He-Xia Ni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10361 (`arXiv:2110.10361v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, auxiliary lemmas, exact rational-function identities, cyclotomic $q$-congruences, and modulo-$p$ central binomial congruences from the compiled source `main.tex` (`arXiv:2110.10361`, publication date 2021-10-19). Every declaration is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Two statement discrepancies in the source preprint are documented with formal repairs and verified counterexamples in [Formalization Notes](#formalization-notes):
1. **Corollary 1.3, eq. `(1.15)` (``)**: the stated right-hand side holds for all $1 \le d \le n - 3$, while the boundary cases $d = n - 1$ ($n \ge 2$) and $d = n - 2$ ($n \ge 3$) satisfy the repaired congruences `2 * X ^ (-1)` and `-2 * X ^ (-4) * (1 + X)` modulo $\Phi_n(X)$ (refuted as stated at `(n, d) = (2, 1)` and `(3, 1)`).
2. **Corollary 1.4, eq. `(1.18)` (``)**: the congruence holds unconditionally with right-hand side $1 / 2$ modulo $p$ for all $1 \le d < p^a$; the source branch $-1 / 2$ when $p^a \equiv d \pmod 2$ is refuted at `(p, a, d) = (3, 1, 1)`.

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2110_10361` and are re-exported by [`Papers/arxiv_2110_10361.lean`](Papers/arxiv_2110_10361/):

- [`CongruenceAPI.lean`](Papers/arxiv_2110_10361/CongruenceAPI.lean): Lemmas 2.1 and 2.2 ($q$-Lucas and cyclotomic $q$-binomial reductions), `RatFunc K` nonvanishing and $q$-Pochhammer/absorption identities, cyclotomic rational-function congruences (`RatFuncModEq`), $p$-local rational congruences (`RatModEq`), and the monic lifting bridge from `RatFunc ℚ` to `ℤ[T; T⁻¹]` and $T \mapsto 1$ specialization.
- [`FirstIdentities.lean`](Papers/arxiv_2110_10361/FirstIdentities.lean): Theorem 1.1 (`` and ``) over `RatFunc K` for any field `K`, proved via the paper's two-step recurrences in $d$ and induction on $n$.
- [`FirstCongruences.lean`](Papers/arxiv_2110_10361/FirstCongruences.lean): Corollary 1.1 (`` in `R[T; T⁻¹]` and `` in `R[X]` over arbitrary commutative rings `R`) and Corollary 1.2 (`` and `` in `ZMod p` for odd primes `p`).
- [`SecondIdentities.lean`](Papers/arxiv_2110_10361/SecondIdentities.lean): Theorem 1.2 (`` and ``) over `RatFunc K` for any field `K`, proved via the paper's $d$-recurrences and induction on $n$.
- [`SecondCongruences.lean`](Papers/arxiv_2110_10361/SecondCongruences.lean): Corollary 1.3 (`` on $1 \le d \le n - 3$, repaired boundary cases $d = n - 1$ and $d = n - 2$, counterexamples at $(2, 1)$ and $(3, 1)$, and `` for all $1 \le d < n$) and Corollary 1.4 (`` for all $1 \le d < p^a$, repaired unconditional ``, and counterexample at $p = 3, a = 1, d = 1$) using $p$-local `RatModEq p` and the $q$-ballot divisibility $[k]_X \mid [d]_X \binom{2k}{k+d}_X$ to handle indices $k$ divisible by $p$.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2110_10361.*`) | File | Status |
|:--- |:--- |:--- |:--- |
| Lemma 2.1 (``, ``, L274–279) | `lemma_qLucas_nat`, `lemma_qLucas_int` | `CongruenceAPI.lean` | Faithful (arbitrary `CommRing R`) |
| Lemma 2.2 (``, ``, ``, L284–298) | `lemma_qBinom_mul_mod_cyclotomic`, `lemma_qBinom_two_mul_add_one_mod_cyclotomic` | `CongruenceAPI.lean` | Faithful (generalizes $a \ge 1$ to $a \in \mathbb{N}$ in ``) |
| Theorem 1.1, eq. `` (``, L164–168, L300–332) | `theorem_1_1_first`, `exponent_qb17_eq` | `FirstIdentities.lean` | Faithful (any `[Field K]`) |
| Theorem 1.1, eq. `` (``, L169–171, L334–373) | `theorem_1_1_second`, `exponent_qb19_eq` | `FirstIdentities.lean` | Faithful (any `[Field K]`; typographical note in `## Formalization Notes`) |
| Corollary 1.1, eq. `` (``, L174–182, L375–387) | `corollary_1_1_first`, `exponent_qb6_eq` | `FirstCongruences.lean` | Faithful (arbitrary `CommRing R`) |
| Corollary 1.1, eq. `` (``, L184–189, L388–395) | `corollary_1_1_second` | `FirstCongruences.lean` | Faithful (ordinary polynomial divisibility in `R[X]`) |
| Corollary 1.2, eqs. ``, `` (``, L193–205) | `corollary_1_2_first`, `corollary_1_2_second` | `FirstCongruences.lean` | Faithful (in `ZMod p`) |
| Theorem 1.2, eq. `` (``, L209–213, L407–433) | `theorem_1_2_first`, `exponent_qb20_eq` | `SecondIdentities.lean` | Faithful (any `[Field K]`) |
| Theorem 1.2, eq. `` (``, L214–217, L434–458) | `theorem_1_2_second` | `SecondIdentities.lean` | Faithful (any `[Field K]`) |
| Corollary 1.3, eq. `` (``, L222–231, L460–487) | `corollary_1_3_first`, `corollary_1_3_first_boundary_sub_one`, `corollary_1_3_first_boundary_sub_two`, `corollary_1_3_first_paper_counterexample_2_1`, `corollary_1_3_first_paper_counterexample_3_1` | `SecondCongruences.lean` | Statement discrepancy repaired (`## Formalization Notes`) |
| Corollary 1.3, eq. `` (``, L233–240, L489–499) | `corollary_1_3_second` | `SecondCongruences.lean` | Faithful |
| Corollary 1.4, eq. `` (``, L243–250) | `corollary_1_4_first` | `SecondCongruences.lean` | Faithful (all $1 \le d < p^a$, in `RatModEq p`) |
| Corollary 1.4, eq. `` (``, L252–257) | `corollary_1_4_second_repaired`, `corollary_1_4_second_paper_counterexample` | `SecondCongruences.lean` | Statement discrepancy repaired (`## Formalization Notes`) |

## Shared Mathematical Infrastructure

The characteristic-free polynomial and signed-integer Laurent $q$-Lucas theorem, its cyclotomic specializations, and the $q$-ballot polynomial divisibility $[k]_X \mid [d]_X \binom{2k}{k+d}_X$ in $R[X]$ are formalized as reusable library results in `PaperLib.RingTheory.HabiroRing.QLucas`, building on `PaperLib.RingTheory.HabiroRing.QAnalogue` and `PaperLib.RingTheory.HabiroRing.Cyclotomic`.
