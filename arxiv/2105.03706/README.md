# Upper and Lower Bounds on the Size of $B_k[g]$ Sets (`arXiv:2105.03706v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Griffin Johnston, Michael Tait, and Craig Timmons, *Upper and lower bounds on the size of $B_k[g]$ sets*** (`arXiv:2105.03706v2`).

## Source & Attribution

- **Title**: *Upper and lower bounds on the size of $B_k[g]$ sets*
- **Authors**: Griffin Johnston, Michael Tait, and Craig Timmons
- **Source**: [https://arxiv.org/abs/2105.03706](https://arxiv.org/abs/2105.03706) (`arXiv:2105.03706v2`, first submitted May 8, 2021)
- **Copyright**: Copyright © 2021 Griffin Johnston, Michael Tait, and Craig Timmons (retained under the Creative Commons license below)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work is provided "as-is" and without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2105_03706/*.lean`), together with this `README.md`, constitute an AI-generated adaptation translating and formalizing the mathematical definitions, lemmas, theorems, and proofs of `arXiv:2105.03706v2` in Lean 4.
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement by or affiliation with Griffin Johnston, Michael Tait, Craig Timmons, or any affiliated institution.

## Scope

Formalizes all definitions, lemmas, propositions, and theorems across Sections 1, 2, and 3 of `main.tex` (`arXiv:2105.03706v2`), including:
- Section 1 extremal definitions ($B_k[g]$, $F_{k,g}(n)$), trivial multiset upper bound, and Sidon asymptotic $F_{2,1}(n) \sim n^{1/2}$;
- Theorem 2.3 (explicit non-asymptotic and $|A| \to \infty$ variance lower bounds for $g = 1$ and $g > 1$);
- Lemma 2.6 (normal approximation bounds for $Z$ and $Y$ at the exact `0.56` constant via `PaperLib`'s i.i.d. Shevtsova `0.4748` theorem, plus auxiliary unstandardized non-i.i.d. Berry–Esseen wrappers at constant `27` in `GaussianCdf.lean`);
- Theorem 1.6 unconditionally for all $k \ge 1$, $g \ge 1$, $n \ge 1$, both for $g = 1$ (`Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one`, `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_one`) and for $g > 1$ (`Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_gt_one`, `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_gt_one`);
- Section 3 finite-field Bose–Chowla $B_k[1]$ sets, Lemma 3.1 ($(A - A) \cap H = \{0\}$), quotient $B_k[g]$ construction, prime number theorem in arithmetic progressions window argument, and Theorem 1.9 ($F_{k,g}(n) \ge (1 - o(1))(gn)^{1/k}$).

## Formalization Notes

- **Overlapping difference summands in (2.1) (`main.tex:155-159, 192, 312-315`) and unconditional proof of Theorem 1.6(i)**:
  - In Section 2, for an additive $B_k[1]$ set $A \subseteq \{1, \dots, n\}$, equality of differences $a_1 + \cdots + a_p - b_1 - \cdots - b_q = a'_1 + \cdots + a'_p - b'_1 - \cdots - b'_q$ ($p = \lceil k/2 \rceil$, $q = \lfloor k/2 \rfloor$, $p + q = k$) gives equality of size-$k$ multisets $\{a_1, \dots, a_p\} + \{b'_1, \dots, b'_q\} = \{a'_1, \dots, a'_p\} + \{b_1, \dots, b_q\}$. This forces $\{a_1, \dots, a_p\} = \{a'_1, \dots, a'_p\}$ and $\{b_1, \dots, b_q\} = \{b'_1, \dots, b'_q\}$ when the positive and negative blocks have disjoint supports (`Papers.arxiv_2105_03706.card_disjoint_diff_fiber_le_of_isAddSidonOfOrder` and `Papers.arxiv_2105_03706.injOn_disjointMultisetPairDiff` in [`Defs.lean`](Papers/arxiv_2105_03706/Defs.lean)), whereas shared summands ($a_i = b_j$) cancel and can produce $\ge |A|^{k/2}$ (even $k$) or $\ge |A|^{\lfloor k/2 \rfloor}$ (odd $k$) ordered solutions.
  - Three compiling standard-Lean-axioms theorems in [`Errata.lean`](Papers/arxiv_2105_03706/Errata.lean) document this boundary behavior on non-degenerate $B_k[1]$ subsets of $\{1, \dots, n\}$:
    - `Papers.arxiv_2105_03706.counterexample_diff_fiber_even` ($k = 2, g = 1, n = 4$, `A = {1, 2, 4}`, `intVariance A = 14/9 > 0`, $c = 0$ difference fiber cardinality $3 > 1! \cdot 1!$, three distinct unordered multisets in `Sym ℤ 2`, and $\mathbb{P}[Y = 0] = 1/3 > 1/9$);
    - `Papers.arxiv_2105_03706.counterexample_diff_fiber_odd` ($k = 3, g = 1, n = 5$, `A = {1, 2, 5}`, `intVariance A = 26/9 > 0`, $c = 1$ difference fiber cardinality $5 > 2! \cdot 1!$, and $\mathbb{P}[Y = 1 - 8/3] = 5/27 > 2/27$);
    - `Papers.arxiv_2105_03706.exists_large_isAddSidonOfOrder_diff_fiber_gt` (for every $k \ge 2$ and $M \in \mathbb{N}$, constructs via Bose–Chowla a non-degenerate $B_k[1]$ set $A \subseteq \{1, \dots, n\}$ with $|A| \ge M$ and a difference fiber exceeding $\lceil k/2 \rceil! \lfloor k/2 \rfloor!$).
  - Theorem 1.6(i) ($g = 1$) nonetheless holds unconditionally for all $k \ge 1$ and $n \ge 1$ (`Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one`, `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_one`):
    - For $|A| \ge k^{5/2}$, overlapping pairs (`Papers.arxiv_2105_03706.card_overlap_pairs_le`) contribute at most $\lceil k/2 \rceil \lfloor k/2 \rfloor / |A|$, which is absorbed into $O(k^{-1/3})$ (`exists_const_card_le_normal_upper_bound_one_of_card_ge`, also yielding `exists_const_card_le_normal_upper_bound_one_of_large_n` for $n \ge k^{3k}$ and `exists_const_card_le_normal_upper_bound_one_add` with $+ k^{5/2}$).
    - For smaller cardinalities $|A| < k^{5/2}$ (with $k > 10^{72}$; smaller $k$ follow from the trivial bound), the formalization proves the exact bound across three regimes without assuming (2.1) on overlapping pairs: $|A| \le k^{13/9}$ via disjoint multiset-pair cardinality ([`SmallCardDisjoint.lean`](Papers/arxiv_2105_03706/SmallCardDisjoint.lean)), $k^{4/3} \log^2 k \le |A| < k^{5/3}$ via disjoint multiset-pair variance and balanced Rademacher splits ([`SmallCardDisjointPairs.lean`](Papers/arxiv_2105_03706/SmallCardDisjointPairs.lean), [`SmallCardVariance.lean`](Papers/arxiv_2105_03706/SmallCardVariance.lean), [`SmallCardSplitMid.lean`](Papers/arxiv_2105_03706/SmallCardSplitMid.lean)), and $k^{5/3} \le |A| < k^{5/2}$ ([`SmallCardSplit.lean`](Papers/arxiv_2105_03706/SmallCardSplit.lean)).
  - Part (ii) ($g > 1$, `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_gt_one`) uses sums rather than differences and holds unconditionally for all $k \ge 1$, $g > 1$, and $n \ge 1$.
- **Asymptotic variable in Theorem 2.3 (`main.tex:178-199`)**:
  - As reflected in the truncation step (`main.tex:190`), the $o(1)$ error term vanishes as $|A| \to \infty$ rather than as $n \to \infty$ for fixed small subsets $A \subseteq \{1, \dots, n\}$.
  - `Papers.arxiv_2105_03706.not_eventually_atTop_n_variance_bound_one` ([`Errata.lean`](Papers/arxiv_2105_03706/Errata.lean)) witnesses the failure of an $n \to \infty$ error term for fixed $k = 2, g = 1$ via the non-degenerate $B_2[1]$ set $A = \{1, 2\}$ ($\mathrm{Var}(A) = 1/4 > 0$, $|A|^4 / 12 = 4/3 > 1/2 = \lim_{n \to \infty} (2 + o(n)) \mathrm{Var}(A)$).
  - `Papers.arxiv_2105_03706.card_pow_two_mul_div_le_intVariance`, `Papers.arxiv_2105_03706.card_pow_two_mul_div_le_intVariance_one`, `Papers.arxiv_2105_03706.eventually_card_pow_div_le_intVariance_one`, `Papers.arxiv_2105_03706.eventually_card_pow_div_le_intVariance_gt_one`, `Papers.arxiv_2105_03706.exists_tendsto_zero_card_pow_div_le_intVariance_one`, and `Papers.arxiv_2105_03706.exists_tendsto_zero_card_pow_div_le_intVariance_gt_one` ([`UpperBoundStats.lean`](Papers/arxiv_2105_03706/UpperBoundStats.lean)) establish both explicit non-asymptotic bounds and the exact $|A| \to \infty$ asymptotic inequalities.
- **Berry–Esseen constant (`0.56` in Lemma 2.6; recalled Theorem 2.4 and auxiliary `GaussianCdf.lean` wrappers)**:
  - Theorem 2.4 (`main.tex:205-214`) recalls the external non-i.i.d. Berry–Esseen theorem at Shevtsova's constant `0.56` without proof, and is applied in the paper only to i.i.d. sums in (2.5) and Lemma 2.6. We do not reprove the non-i.i.d. theorem at constant `0.56`.
  - `Papers.arxiv_2105_03706.sSup_abs_sumRV_sub_cdf_gaussianReal_le_shevtsova` and `Papers.arxiv_2105_03706.sSup_abs_diffRV_sub_cdf_gaussianReal_le_shevtsova` ([`UpperBoundStats.lean`](Papers/arxiv_2105_03706/UpperBoundStats.lean)) prove the exact `0.56` (`56/100`) bounds of Lemma 2.6 under standard Lean axioms via Shevtsova's `0.4748` i.i.d. Berry–Esseen theorem in `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpConstant` together with a discrete-safe measure-convolution CDF inequality (`Papers.arxiv_2105_03706.sSup_abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le`) avoiding Lebesgue density assumptions on the discrete sums $Y_1, Y_2$.
  - Separately, [`GaussianCdf.lean`](Papers/arxiv_2105_03706/GaussianCdf.lean) provides auxiliary unstandardized non-i.i.d. Berry–Esseen wrappers at explicit constant `27` (from `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate`) used in the small-cardinality Rademacher-split proofs and yielding the identical $O(k^{-1/3})$ rate in Theorem 1.6.
- **Integer window parameter $t$ (`main.tex:284, 333`)**:
  - The half-width $t$ in the proof of Theorem 1.6 is chosen to be the positive integer $\lceil k^{1/3} n \rceil$ (`k^(1/3) n ≤ t ≤ 2 k^(1/3) n`), ensuring the half-open window $(-t, t]$ contains at most $2t$ integers while preserving the $O(k^{-1/3})$ error rate.

## Modules

| Module | Coverage |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2105_03706/Defs.lean) | Extremal cardinality `Papers.arxiv_2105_03706.maxAddSidonCard` ($F_{k,g}(n)$) via `Set.IsAddSidonOfOrder`, trivial upper bound, empirical mean/variance, Popoviciu & discrete-uniform variance, continuous-uniformization discrete variance lower bound, ordered sum and disjoint-difference fiber/multiset-pair bounds |
| [`GaussianCdf.lean`](Papers/arxiv_2105_03706/GaussianCdf.lean) | Auxiliary unstandardized non-i.i.d. Berry–Esseen wrappers (constant `27`) on `gaussianReal 0 v`, discrete-safe two-measure CDF convolution difference inequality, and symmetric Gaussian interval lower bounds |
| [`UpperBoundStats.lean`](Papers/arxiv_2105_03706/UpperBoundStats.lean) | Uniform i.i.d. product model on `Fin k → ↥A`, centered coordinates $X_i$ and partial sums $Y_1, Y_2, Y, Z$, non-asymptotic and $|A| \to \infty$ variance upper bounds (Theorem 2.3), and normal approximation of $Z$ and $Y$ at exact constant `0.56` (Lemma 2.6) |
| [`SmallCardDisjoint.lean`](Papers/arxiv_2105_03706/SmallCardDisjoint.lean) | Small-cardinality $B_k[1]$ bound for $|A| \le k^{13/9}$ via disjoint multiset-pair cardinality lower bounds |
| [`SmallCardDisjointPairs.lean`](Papers/arxiv_2105_03706/SmallCardDisjointPairs.lean) | Lower bounds on `Papers.arxiv_2105_03706.disjointMultisetPairs` for $|A| \ge k^{4/3}$ and $|A| \ge k^{5/3}$ |
| [`SmallCardVariance.lean`](Papers/arxiv_2105_03706/SmallCardVariance.lean) | Variance lower bound on `disjointMultisetPairs` closing the $\delta < \pi/24$ regime for $k^{4/3} \le |A| < k^{5/2}$ |
| [`SmallCardSplitCommon.lean`](Papers/arxiv_2105_03706/SmallCardSplitCommon.lean) | Shared random-partition (`posSub`, `negSub`, `signedBoolSum`), Berry–Esseen, and multiset fiber machinery for $\delta \ge \pi/24$ |
| [`SmallCardSplit.lean`](Papers/arxiv_2105_03706/SmallCardSplit.lean) | Balanced Rademacher partition closing $k^{5/3} \le |A| < k^{5/2}$ with $\delta \ge \pi/24$ |
| [`SmallCardSplitMid.lean`](Papers/arxiv_2105_03706/SmallCardSplitMid.lean) | Balanced Rademacher partition closing $k^{4/3} \log^2 k \le |A| < k^{5/3}$ with $\delta \ge \pi/24$ |
| [`UpperBound.lean`](Papers/arxiv_2105_03706/UpperBound.lean) | Unconditional $O(k^{-1/3})$ upper bounds (Theorem 1.6) for $g = 1$ (all $k, n \ge 1$, plus large-$|A|$, large-$n$, and $+ k^{5/2}$ forms) and $g > 1$ (all $k, n \ge 1$) |
| [`BoseChowla.lean`](Papers/arxiv_2105_03706/BoseChowla.lean) | Finite-field Bose–Chowla $B_k[1]$ construction in $\mathbb{Z}_{q^k - 1}$, unique order-$g$ subgroup $H$, Lemma 3.1 ($(A - A) \cap H = \{0\}$), quotient $B_k[g]$ sets in $\mathbb{Z}_{q^k - 1} / H \cong \mathbb{Z}_{(q^k - 1)/g}$, and prime-power integer lift to $\{1, \dots, n\}$ |
| [`PrimesInAP.lean`](Papers/arxiv_2105_03706/PrimesInAP.lean) | Prime counting in arithmetic progressions $\pi(x; c, m)$, bridge to `TauCeti.primeCount ℚ`, prime number theorem in arithmetic progressions, strict monotonicity of $x / \ln x$ on $(e, \infty)$, and prime existence in $[\alpha, \beta]$ |
| [`LowerBound.lean`](Papers/arxiv_2105_03706/LowerBound.lean) | Prime-power lower bound on $F_{k,g}(n)$, Theorem 1.9 ($F_{k,g}(n) \ge (1 - o(1))(gn)^{1/k}$), Sidon asymptotic $F_{2,1}(n) \sim n^{1/2}$, and existence of arbitrarily large $B_k[g]$ sets in $\{1, \dots, n\}$ with strictly positive empirical variance |
| [`Errata.lean`](Papers/arxiv_2105_03706/Errata.lean) | Compiling counterexamples on non-degenerate $B_k[1]$ sets documenting overlapping differences in (2.1) (`{1, 2, 4}`, `{1, 2, 5}`, and arbitrarily large Bose–Chowla sets) and the $|A| \to \infty$ asymptotic regime in Theorem 2.3 |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. 1: $B_k[g]$ sets and extremal size $F_{k,g}(n)$ (`main.tex:49-50`) | `Set.IsAddSidonOfOrder`, `Papers.arxiv_2105_03706.maxAddSidonCard`, `Papers.arxiv_2105_03706.card_le_maxAddSidonCard`, `Papers.arxiv_2105_03706.exists_subset_Icc_isAddSidonOfOrder_card_eq`, `Papers.arxiv_2105_03706.maxAddSidonCard_le_iff` |
| Sec. 1: Sidon set asymptotic $F_{2,1}(n) \sim n^{1/2}$ (`main.tex:52`) | `Papers.arxiv_2105_03706.maxAddSidonCard_two_one_lt_sqrt_add`, `Papers.arxiv_2105_03706.tendsto_maxAddSidonCard_two_one_div_sqrt` |
| Sec. 1: Trivial bound $\binom{\lvert A \rvert + k - 1}{k} \le gkn$, $F_{k,g}(n) \le (gk!kn)^{1/k}$ (`main.tex:59-60`) | `Papers.arxiv_2105_03706.choose_card_add_sub_one_le_of_isAddSidonOfOrder`, `Papers.arxiv_2105_03706.card_pow_le_of_isAddSidonOfOrder`, `Papers.arxiv_2105_03706.maxAddSidonCard_le_trivial` |
| Theorem 1.6(i) ($g = 1$ upper bound, `main.tex:100-106, 283-337`) | `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one`, `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_one`, `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one_of_card_ge`, `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one_of_large_n`, `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_one_of_large_n`, `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_one_add`, `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_one_add` |
| Theorem 1.6(ii) ($g > 1$ upper bound, `main.tex:108-112, 337-342`) | `Papers.arxiv_2105_03706.exists_const_card_le_normal_upper_bound_gt_one`, `Papers.arxiv_2105_03706.exists_const_maxAddSidonCard_le_normal_upper_bound_gt_one` |
| Theorem 1.9 ($F_{k,g}(n) \ge (1 - o(1))(gn)^{1/k}$, `main.tex:131-133, 455-485`) | `Papers.arxiv_2105_03706.eventually_one_sub_mul_rpow_le_maxAddSidonCard`, `Papers.arxiv_2105_03706.exists_tendsto_zero_one_sub_mul_rpow_le_maxAddSidonCard`, `Papers.arxiv_2105_03706.one_le_liminf_maxAddSidonCard_div_rpow` |
| Sec. 2: Empirical mean $\mathbb{E}(S)$, variance $\mathrm{Var}(S)$, $\delta \le 1/4$, $\mathrm{Var}(\{1, \dots, \ell\}) = (\ell^2 - 1)/12$ (`main.tex:149-154, 196`) | `Papers.arxiv_2105_03706.intMean`, `Papers.arxiv_2105_03706.intVariance`, `Papers.arxiv_2105_03706.intVariance_le_sub_one_sq_div_four`, `Papers.arxiv_2105_03706.intVariance_div_sq_le_quarter`, `Papers.arxiv_2105_03706.intVariance_Icc_one`, `Papers.arxiv_2105_03706.div_twelve_le_mean_sq_sub_of_fiber_le` |
| Sec. 2: Difference & sum fiber bounds (2.1), (2.2) (`main.tex:155-165`) | `Papers.arxiv_2105_03706.card_disjoint_diff_fiber_le_of_isAddSidonOfOrder`, `Papers.arxiv_2105_03706.injOn_disjointMultisetPairDiff`, `Papers.arxiv_2105_03706.card_overlap_pairs_le`, `Papers.arxiv_2105_03706.card_sum_fiber_le_of_isAddSidonOfOrder` |
| Theorem 2.3 (`main.tex:178-199`) | `Papers.arxiv_2105_03706.card_pow_two_mul_div_le_intVariance`, `Papers.arxiv_2105_03706.card_pow_two_mul_div_le_intVariance_one`, `Papers.arxiv_2105_03706.eventually_card_pow_div_le_intVariance_one`, `Papers.arxiv_2105_03706.eventually_card_pow_div_le_intVariance_gt_one`, `Papers.arxiv_2105_03706.exists_tendsto_zero_card_pow_div_le_intVariance_one`, `Papers.arxiv_2105_03706.exists_tendsto_zero_card_pow_div_le_intVariance_gt_one` |
| Sec. 2: Moment bounds (2.5) (`main.tex:221-229`; recalled non-i.i.d. Theorem 2.4 at `0.56` is external and not reproved; see Formalization Notes) | `Papers.arxiv_2105_03706.integral_abs_centeredCoordRV_cube_le`, `Papers.arxiv_2105_03706.integral_sumRV_sq`, `Papers.arxiv_2105_03706.integral_diffRV_sq` |
| Lemma 2.6 (`main.tex:235-279`, exact `0.56` bounds & discrete-safe convolution) | `Papers.arxiv_2105_03706.sSup_abs_sumRV_sub_cdf_gaussianReal_le_shevtsova`, `Papers.arxiv_2105_03706.sSup_abs_diffRV_sub_cdf_gaussianReal_le_shevtsova`, `Papers.arxiv_2105_03706.sSup_abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le` |
| Sec. 3: Bose–Chowla $B_k[1]$ set $A \subseteq \mathbb{Z}_{q^k - 1}$ and subgroup $H$ (`main.tex:353-365`) | `Papers.arxiv_2105_03706.boseChowlaSet`, `Papers.arxiv_2105_03706.card_boseChowlaSet`, `Papers.arxiv_2105_03706.isAddSidonOfOrder_boseChowlaSet`, `Papers.arxiv_2105_03706.boseChowlaSubgroup`, `Papers.arxiv_2105_03706.card_boseChowlaSubgroup`, `Papers.arxiv_2105_03706.eq_boseChowlaSubgroup_iff_card_eq` |
| Lemma 3.1 ($(A - A) \cap H = \{0\}$, `main.tex:370-416`) | `Papers.arxiv_2105_03706.boseChowlaSet_sub_inter_subgroup_eq_zero` |
| Sec. 3: Quotient $B_k[g]$ set $A_H \subseteq \Gamma$ (3.2), $\Gamma \cong \mathbb{Z}_{(q^k - 1)/g}$, and lift to $[n]$ (`main.tex:418-435, 475-480`) | `Papers.arxiv_2105_03706.boseChowlaQuotSet`, `Papers.arxiv_2105_03706.card_boseChowlaQuotSet`, `Papers.arxiv_2105_03706.isAddSidonOfOrder_boseChowlaQuotSet`, `Papers.arxiv_2105_03706.boseChowlaQuotAddEquiv`, `Papers.arxiv_2105_03706.exists_subset_Icc_isAddSidonOfOrder_of_isPrimePow`, `Papers.arxiv_2105_03706.le_maxAddSidonCard_of_isPrimePow` |
| Sec. 3: Primes in arithmetic progressions (3.3) & $x / \ln x$ monotonicity (`main.tex:456-474`) | `Papers.arxiv_2105_03706.primesCongruentCount`, `Papers.arxiv_2105_03706.tendsto_primesCongruentCount_div_div_log`, `Papers.arxiv_2105_03706.strictMonoOn_div_log`, `Papers.arxiv_2105_03706.eventually_exists_prime_in_progression_window` |

## Verification

From the repository root:

```bash
lake build
lake exe axioms --root Papers
lake exe runLinter --no-build
```
