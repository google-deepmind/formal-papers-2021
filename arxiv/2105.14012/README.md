# Note on Artin's Conjecture on Primitive Roots (`arXiv:2105.14012v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sankar Sitaraman, *Note on Artin's Conjecture on Primitive Roots* (`main.tex`, `arXiv:2105.14012v1`), exported by [`Papers/arxiv_2105_14012.lean`](Papers/arxiv_2105_14012/).

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2105.14012v1`).

### 1. Section 2b, Line 231: Integer vs. Modular Difference $h_{k+1} - h_k$

- **Source location**: `main.tex`, Section 2b, line 231 (`arXiv:2105.14012v1`).
- **Source text**:
  > Now note that $\left|\zeta_p^{-h_k} - \zeta_p^{-h_{k+1}}\right| = \left|2\sin\left(\frac{\pi(h_{k+1} - h_k)}{p}\right)\right| \le \frac{2\pi f_p}{p}$ because $h_{k+1} - h_k = f_p,$ for $k = 1, 2, \dots, p-2.$
- **Note**: In lines 222–223, $h_m \in \{1, \dots, p - 1\}$ is defined as the minimal positive residue satisfying $h_m \equiv m f_p \pmod p$, with $h_{k+1} - h_k \equiv f_p \pmod p$. Because $h_k$ and $h_{k+1}$ are reduced modulo $p$ into $\{1, \dots, p - 1\}$, their integer difference satisfies $h_{k+1} - h_k \in \{f_p, f_p - p\}$ rather than $h_{k+1} - h_k = f_p$ identically for all $k = 1, \dots, p - 2$ (whenever $h_k + f_p \ge p$, wrap-around occurs and $h_{k+1} - h_k = f_p - p < 0$).
- **Counterexample (`Papers.arxiv_2105_14012.permMulOrder_step_counterexample_five_two`)**: For the prime $p = 5$, base $a = 2$ ($5 \nmid 2$), and index $k = 1 \le p - 2 = 3$, the multiplicative order is $f_5 = \operatorname{ord}_5(2) = 4$, while $h_1 \equiv 1 \cdot 4 \equiv 4 \pmod 5$ gives $h_1 = 4$ and $h_2 \equiv 2 \cdot 4 \equiv 3 \pmod 5$ gives $h_2 = 3$. Hence as integers $h_2 - h_1 = 3 - 4 = -1 \ne 4 = f_5$.
- **Resolution in formalization**: The chord bound $|\zeta_p^{-h_k} - \zeta_p^{-h_{k+1}}| \le 2\pi f_p / p$ itself remains completely valid because $h_{k+1} - h_k \equiv f_p \pmod p$ implies $\zeta_p^{-h_k} - \zeta_p^{-h_{k+1}} = \zeta_p^{-h_{k+1}}(\zeta_p^{h_{k+1}-h_k} - 1) = \zeta_p^{-h_{k+1}}(\zeta_p^{f_p} - 1)$, giving $|\zeta_p^{-h_k} - \zeta_p^{-h_{k+1}}| = |2\sin(\pi f_p / p)| \le 2\pi f_p / p$. This is formalized in `Papers.arxiv_2105_14012.permMulOrder_step` (`Papers/arxiv_2105_14012/Periods.lean`) and `Papers.arxiv_2105_14012.norm_zetaPrime_neg_permMulOrder_sub_le` (`Papers/arxiv_2105_14012/Bounds.lean`).

### 2. Section 2c, Line 261 (Equation (4)): Algebraic Rewrite of the Cauchy–Schwarz Bound

- **Source location**: `main.tex`, Section 2c, Equation (4), line 261 (`arXiv:2105.14012v1`).
- **Source text**:
  > $$\frac{1}{p} \sum_i |\eta_i| \le \sqrt{\frac{p-1}{f_p}} \frac{\sqrt{p-f_p}}{p} = \sqrt{\frac{1}{f_p} - \frac{1}{p}} \times \sqrt{1 - \frac{f_p}{p}}. \eqno(4)$$
- **Note**: Expanding the intermediate expression gives
  $$\sqrt{\frac{p-1}{f_p}} \frac{\sqrt{p-f_p}}{p} = \sqrt{\frac{p-1}{p f_p}} \sqrt{1 - \frac{f_p}{p}} = \sqrt{\frac{1}{f_p} - \frac{1}{p f_p}} \sqrt{1 - \frac{f_p}{p}},$$
  which strictly exceeds $\sqrt{\frac{1}{f_p} - \frac{1}{p}} \sqrt{1 - \frac{f_p}{p}}$ whenever $f_p > 1$, so the final expression in Equation (4) is smaller than the actual Cauchy–Schwarz upper bound.
- **Counterexample (`Papers.arxiv_2105_14012.inv_prime_mul_sum_norm_cyclotomicPeriod_counterexample_five_two`)**: For the prime $p = 5$ and base $a = 2$ ($5 \nmid 2$), we have $f_5 = \operatorname{ord}_5(2) = 4$, $e_5 = (5 - 1)/4 = 1$, and the single cyclotomic period is $\eta_{2,5} = \sum_{j=1}^4 \zeta_5^{2 \cdot 2^j} = -1$. Thus
  $$\frac{1}{5} \sum_{i=1}^{1} |\eta_{g^i, 5}| = \frac{1}{5} = 0.2 > \frac{1}{10} = \sqrt{\frac{1}{4} - \frac{1}{5}} \sqrt{1 - \frac{4}{5}}.$$
- **Resolution in formalization**: `Papers.arxiv_2105_14012.inv_prime_mul_sum_norm_cyclotomicPeriod_le` (`Papers/arxiv_2105_14012/Estimates.lean`) proves the exact Cauchy–Schwarz bound $\frac{1}{p}\sum_{i=1}^{e_p} |\eta_{i,p}| \le \sqrt{\frac{p-1}{f_p}} \frac{\sqrt{p - f_p}}{p}$, and `Papers.arxiv_2105_14012.inv_prime_mul_sum_norm_cyclotomicPeriod_le_sqrt_sub` deduces the valid simplified upper bound $\sqrt{\frac{1}{f_p} - \frac{1}{p}}$ (obtained via $\frac{p-1}{p f_p} \le \frac{1}{f_p}$).

## Source & Attribution

- **Title**: *Note on Artin's Conjecture on Primitive Roots*
- **Author(s)**: Sankar Sitaraman
- **Copyright**: Copyright © 2021 Sankar Sitaraman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14012v1 (`arXiv:2105.14012v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Covers every definition and theorem in Sections 1–2c, together with the Abel-summation transfer $D(u) = O(u x^{1/4}/\log x) \implies S(x) = O(x^{1/4})$ and the large-order prime bound $\sum_{p < x,\, p \nmid a,\, f_p > p^{3/4}} 1/f_p = O(x^{1/4}/\log x)$ in Section 2d, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- In [`Estimates.lean`](Papers/arxiv_2105_14012/Estimates.lean), `isArtinPrimitiveRoot_of_sumOmegaPowSubOne` and `isArtinPrimitiveRoot_of_one_lt_and_sumOmegaPowSubOne` deduce `Int.IsArtinPrimitiveRoot a` conditionally from the Murty–Srinivasan criterion (`MurtySrinivasanCriterion`; M. R. Murty & S. Srinivasan, *Some remarks on Artin's conjecture*, Canad. Math. Bull. **30** (1987), no. 1, 80–85). Artin's open conjecture itself is imported from `PaperLib.NumberTheory.ArtinPrimitiveRoot.Basic` as the predicate `Int.ArtinPrimitiveRootConjecture`.
- Section 2c's concluding remark notes that bounding the trigonometric sine sums in Bound B remains open; accordingly, the formalization establishes the pointwise $|\eta_{r,p}| \le \sqrt{p}$ bound, the Cauchy–Schwarz $L^1$ period bound (Equation (4)), and the trigonometric sine-ratio upper bound (`theorem1_boundB_sin_le_mertens`) without claiming an unproven bound on the resulting double sine sum.

## Section-to-Module Map

| Paper Section (`main.tex`) | Module | Key Formalized Results |
| --- | --- | --- |
| §1 Introduction & Problem Setup (lines 45–87, 122–133) | [`Defs.lean`](Papers/arxiv_2105_14012/Defs.lean) | `IsPrimitiveRootMod`, `IsArtinBase`, bridges to `Int.IsArtinPrimitiveRoot`, `Int.ArtinPrimitiveRootConjecture`, and `Int.artinOrderRecipSum` ($S(x)$), $\omega_x(m)$ (`omegaLe`), $W(x)$ (`sumOmegaPowSubOneDiv`), $D(u)$ (`sumOmegaPowSubOne`), and $S(x) \le \sum_{j < x} \omega_x(\Phi_j(a))/j \le W(x)$ (`artinOrderRecipSum_le_sumOmegaPowSubOneDiv`). |
| §2a Reduction to $W(x)$ and $D(u)$ (lines 122–154) | [`Reduction.lean`](Papers/arxiv_2105_14012/Reduction.lean) | $2^{\omega(n)} \le \operatorname{rad}(n)$ (`two_pow_cardDistinctFactors_le_radical`), $\omega(a^j - 1) = O(j)$ (`omega_pow_sub_one_isBigO`), $\omega_x(a^j - 1) = O(j)$ (`omegaLe_pow_sub_one_isBigO`), $W(x) = O(x)$ (`sumOmegaPowSubOneDiv_isBigO_id`), $S(x) = O(x)$ (`artinOrderRecipSum_isBigO_id`), and $W(x) = O(x^\alpha) \implies S(x) = O(x^{1/4})$ for $\alpha \le 1/4$ (`artinOrderRecipSum_isBigO_quarter_of_sumOmegaPowSubOneDiv_isBigO_rpow`). |
| §1 & §2b Cosets & Cyclotomic Periods (lines 56–59, 73–84, 173–226) | [`Periods.lean`](Papers/arxiv_2105_14012/Periods.lean) | $\sigma_a$-orbit period (`zetaPrime_pow_pow_eq_zetaPrime_iff`), subgroup $\langle a \bmod p \rangle \le (\mathbb{Z}/p\mathbb{Z})^\times$ (`unitOrderSubgroup`), permutation $h_m \equiv m f_p \pmod p$ (`permMulOrder`, `permMulOrder_bijOn`), cyclotomic periods $\eta_{r,p}$ (`cyclotomicPeriod`) bridged to `ZMod.gaussianPeriod` (`algCyclotomicPeriod_val_eq_gaussianPeriod`), $\sum_{r=1}^{p-1} \eta_{r,p} = -f_p$ (`sum_Icc_pred_cyclotomicPeriod_eq`), and $\sum_{i=1}^{e_p} |\eta_{i,p}|^2 = p - f_p$ (`sum_Icc_normSq_cyclotomicPeriod_eq`, `cyclotomicPeriod_coset_sum_eq_sum_normSq`). |
| §1 Theorem 1 & §2b Bounds A and B (lines 88–96, 155–238) | [`Bounds.lean`](Papers/arxiv_2105_14012/Bounds.lean) | Equation (1) (`sumOmegaPowSubOne_eq_sum_zetaPrime`, `sumOmegaPowSubOne_eq_sum_zetaPrime_primesLE`), single-prime count $\sum_{j=1}^u \omega_p(a^j - 1) = \lfloor u / f_p \rfloor$ (`sum_Icc_omegaPrime_pow_sub_one_eq_natDiv`), Equation (2) (`sumOmegaPowSubOne_eq_split_periods`), Theorem 1 Bound A (`theorem1_boundA_le_mertens`, `theorem1_boundA_isBigO`, `theorem1_boundA_uniform`), Equation (3) Abel summation (`abel_summation_permMulOrder`), chord bound (`norm_zetaPrime_neg_permMulOrder_sub_le`), and Theorem 1 Bound B (`theorem1_boundB_le_mertens`, `theorem1_boundB_isBigO`, `theorem1_boundB_uniform`). |
| §2c–2d Estimates & Implications (lines 245–316) | [`Estimates.lean`](Papers/arxiv_2105_14012/Estimates.lean) | Pointwise bound $|\eta_{r,p}| \le \sqrt{p}$ (`norm_cyclotomicPeriod_le_sqrt`), Equation (4) Cauchy–Schwarz period bound (`inv_prime_mul_sum_norm_cyclotomicPeriod_le`, `inv_prime_mul_sum_norm_cyclotomicPeriod_le_sqrt_sub`), maximum-period Bound A (`theorem1_boundA_of_norm_le_mertens`), trigonometric sine-ratio Bound B (`norm_sum_permMulOrder_cyclotomicPeriod_le_sin`, `theorem1_boundB_sin_le_mertens`), Abel-summation transfer $D(u) = O(u x^{1/4}/\log x) \implies S(x) = O(x^{1/4})$ (`sumOmegaPowSubOneDiv_eq_abel`, `artinOrderRecipSum_isBigO_quarter_of_sumOmegaPowSubOne`), Artin-base deduction from the Murty–Srinivasan criterion (`MurtySrinivasanCriterion`, `isArtinPrimitiveRoot_of_sumOmegaPowSubOne`, `isArtinPrimitiveRoot_of_one_lt_and_sumOmegaPowSubOne`), large-order prime estimate $\sum_{p < x, \, p \nmid a, \, f_p > p^{3/4}} 1/f_p = O(x^{1/4}/\log x)$ (`artinOrderRecipSum_largeOrder_isBigO`), and concrete numerical witnesses/counterexamples (`theorem1_witness_two_five_three`, `theorem1_boundA_witness_two_five_three`, `permMulOrder_step_counterexample_five_two`, `inv_prime_mul_sum_norm_cyclotomicPeriod_counterexample_five_two`). |
