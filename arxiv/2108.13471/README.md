# On the 2-adic valuation of ($a^b-c^d$)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of all mathematical definitions, lemmas, theorems, worked periodic examples, asymptotic limits, and 2-adic logarithmic approximations in Luca Onnis, *On the 2-adic valuation of ($a^b-c^d$)* (`arXiv:2108.13471`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems.

## Formalization Notes

- **Paper**: Luca Onnis, *On the 2-adic valuation of ($a^b-c^d$)* (`arXiv:2108.13471`, 2021-08-30, https://arxiv.org/abs/2108.13471)

### 1. Odd-Exponent Tie Locus in Section 3 (Theorem 2)

- **Source location**: `arXiv:2108.13471`, `main.tex`, Section 3 (Theorem 2, lines 272–276, 394–416, and summary lines 418–421).
- **Note**: For odd natural numbers $a, c$ and an even natural number $d$, Theorem 2 states that across all $b \in \mathbb{N}$,
  $$v_2(a^b - c^d) = \begin{cases} \max(v_2(c+1), v_2(c-1)) + v_2(d), & \text{if } b \text{ is even}, \\ \min(v_2(a-1), \max(v_2(c+1), v_2(c-1)) + v_2(d)), & \text{if } b \text{ is odd}, \end{cases}$$
  if and only if $\max(v_2(c+1), v_2(c-1)) + v_2(d) < \max(v_2(a+1), v_2(a-1)) + 1$.

  In the proof of the odd-$b$ branch (`main.tex` lines 394–411), the subcase $\max(v_2(a+1), v_2(a-1)) = v_2(a-1)$ with $u := \max(v_2(c+1), v_2(c-1)) + v_2(d) \ge v_2(a-1)$ correctly deduces $v_2(a-1) \le u < v_2(a-1) + 1$, hence $u = v_2(a-1)$, and evaluates $\min(v_2(a-1), u) = v_2(a-1)$. However, at this tie $v_2(a-1) = u$, the ultrametric inequality $v_2((a^b - 1) - (c^d - 1)) \ge \min(v_2(a^b - 1), v_2(c^d - 1))$ is not an equality: because $b$ is odd, $v_2(a^b - 1) = v_2(a - 1) = u = v_2(c^d - 1)$, so both $a^b - 1$ and $c^d - 1$ are odd multiples of $2^u$, and their difference is divisible by $2^{u+1}$. Consequently, $v_2(a^b - c^d) \ge u + 1 > \min(v_2(a-1), u)$ for every odd $b$.
- **Lean counterexample**: `Papers.arxiv_2108_13471.counterexample_theorem2_odd_tie` (`Papers/arxiv_2108_13471/ValuationBounds.lean`) verifies on $(a, b, c, d) = (17, 3, 5, 4)$ that all standing and local assumptions hold: $17, 3, 5$ are odd, $4$ is even, $17^3 - 5^4 = 4288 \ne 0$, and
  $$\max(v_2(5+1), v_2(5-1)) + v_2(4) = 2 + 2 = 4 < 5 = \max(v_2(17+1), v_2(17-1)) + 1,$$
  whereas $v_2(17^3 - 5^4) = v_2(4288) = 6 \ne 4 = \min(v_2(17-1), \max(v_2(5+1), v_2(5-1)) + v_2(4))$.
- **Amended characterization**:
  - For even $b$, the formula $v_2(a^b - c^d) = \max(v_2(c+1), v_2(c-1)) + v_2(d)$ holds unconditionally under $\max(v_2(c+1), v_2(c-1)) + v_2(d) < \max(v_2(a+1), v_2(a-1)) + 1$ (`theorem2_of_even`, `theorem2_even_iff`, `theorem2_multiplicity_of_even`).
  - For odd $b$, the lower bound $v_2(a^b - c^d) \ge \min(v_2(a-1), u)$ always holds (`min_le_emultiplicity_pow_sub_pow_of_odd`), equality holds whenever $v_2(a-1) \ne u$ (`emultiplicity_pow_sub_pow_of_odd_of_ne`, `theorem2_multiplicity_of_odd_of_ne`), $v_2(a^b - c^d) \ge u + 1$ holds at the tie $v_2(a-1) = u$ (`succ_le_emultiplicity_pow_sub_pow_of_odd_of_eq`), and the joint equivalence over all $b \in \mathbb{N}$ holds for $1 < a$ if and only if $u < \max(v_2(a+1), v_2(a-1)) + 1$ and $v_2(a-1) \ne u$ (`theorem2_repaired_iff`).

## Source & Attribution

- **Title**: *On the 2-adic valuation of ($a^b-c^d$)*
- **Author(s)**: Luca Onnis
- **Copyright**: Copyright © 2021 Luca Onnis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13471 (`arXiv:2108.13471v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Mapping

Integer $p$-adic valuations are modeled directly via Mathlib's extended multiplicity `emultiplicity (p : ℤ) : ℤ → ℕ∞` (which assigns `⊤` at `0` without totalization artifacts) alongside finite `ℕ`-valued specializations using `multiplicity (p : ℤ) : ℤ → ℕ` on nonzero integers. In Section 5, 2-adic limits and logarithms are formalized over Mathlib's 2-adic integers `ℤ_[2]` and 2-adic field `ℚ_[2]` using `NormedSpace.log`.

| Source section (`main.tex`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 1: Introduction (Definition 1, Lemmas 1–4) | `Papers/arxiv_2108_13471/ValuationBounds.lean` | Greatest-power characterization `isGreatest_dvd_multiplicity`, multiplicativity `multiplicity_mul_of_prime` / `emultiplicity_mul_of_prime`, ultrametric bounds and strict-inequality exactness `min_le_multiplicity_add_of_ne` / `emultiplicity_add_eq_min_of_ne`, and 2-adic lifting-the-exponent formulas for even and odd exponents (`emultiplicity_two_pow_sub_pow_of_even`, `emultiplicity_two_pow_sub_pow_of_odd`). |
| Section 2: Theorem 1 & Lemmas 5–6 | `Papers/arxiv_2108_13471/ValuationBounds.lean` | Mod-4 parity split of $c \pm 1$ (`four_dvd_add_one_and_emultiplicity_sub_one_of_max_eq`), binomial congruences modulo $2^{v+1}$ (`pow_even_two_pow_mul_odd_add_one_modEq`, `pow_odd_two_pow_mul_odd_add_one_modEq`), and full equivalences and finite specializations for Theorem 1 (`theorem1_even_iff`, `theorem1_of_even`, `theorem1_of_odd`, `theorem1_iff`, `theorem1_multiplicity_of_even`, `theorem1_multiplicity_of_odd`). |
| Section 3: Theorem 2 | `Papers/arxiv_2108_13471/ValuationBounds.lean` | Exact even-$b$ characterization (`theorem2_of_even`, `theorem2_even_iff`, `theorem2_multiplicity_of_even`), odd-$b$ lower bound and non-tie exactness (`min_le_emultiplicity_pow_sub_pow_of_odd`, `emultiplicity_pow_sub_pow_of_odd_of_ne`), tie-locus cancellation (`succ_le_emultiplicity_pow_sub_pow_of_odd_of_eq`), sharp repaired equivalence (`theorem2_repaired_iff`), and counterexample at $(17, 3, 5, 4)$ (`counterexample_theorem2_odd_tie`; see `## Formalization Notes`). |
| Section 4: Examples and considerations (Examples 1–3, Tables 1–2) | `Papers/arxiv_2108_13471/PeriodicExamples.lean` | General dyadic periodicity law along $n + 2^x k$ (`emultiplicity_two_pow_sub_eq_of_lt`, `multiplicity_two_pow_sub_eq_of_lt`), regime verification and parity bounds for $255^n - 1023^2$, $6145^n - 255^{64}$, and $1537^n - 13^{32}$, and all twelve periodic progression formulas in the two Section 4 tables (`example1_table_*`, `example2_table_*`, `example3_all`). |
| Section 5: Limits and curiosity (Lemma 7, conjecture, 2-adic logarithm & Example 1) | `Papers/arxiv_2108_13471/PadicLimits.lean` | Extended valuation at zero (`emultiplicity_zero_eq_top`), dyadic tower stabilization $v_2(a^b - c^{2^{d_1} k}) \to v_2(a^b - 1)$ (`tendsto_emultiplicity_pow_sub_pow_two_pow_mul`), unconditional proof of the Section 5.1 conjecture (`emultiplicity_pow_sub_pow_eq_of_le_add_one`), analysis of $v_2(15^n - 5^{2^m})$ (`fifteen_pow_sub_five_pow_two_pow_eight`), dyadic Iwasawa logarithm `dyadicIwasawaLog` on `ℤ_[2]ˣ`, 2-adic limit $v_2(15^n - 5^8) \to \infty$ as $n \to 8 \log_2(5) / \log_2(15) \in \mathbb{Z}_2$ (`tendsto_fifteen_pow_sub_five_pow_eight`), exact valuation $v_2(15^{202034} - 5^8) = 26$ (`emultiplicity_fifteen_pow_202034_sub_five_pow_eight`), and 2-adic truncation `(8 * log₂(5) / log₂(15)).appr m = 202034` for $18 \le m \le 22$ (`appr_eightLogFiveDivLogFifteen_of_Icc`). |
