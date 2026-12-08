# On a Density Conjecture about Unit Fractions (`arXiv:2112.03726v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **"On a density conjecture about unit fractions"** by **Thomas F. Bloom**
(with Appendix B co-written by **Bhavik Mehta**), `arXiv:2112.03726v2`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
`main.tex` (`arXiv:2112.03726v2`, Thomas F. Bloom, *"On a density
conjecture about unit fractions"*) under standard Lean axioms.

### 1. Intermediate Dyadic Turán Bound at $x = \exp(\sqrt{\log N})$ (`main.tex`, lines 222–224)

- **Location in `arXiv:2112.03726v2`**: Section 2.1, proof of Theorem 3,
  `main.tex`, lines 222–224.
- **Source statement**: For
  $$Y = \bigl\{n \in [1, N] : \omega(n) < \tfrac{99}{100}\log\log N \text{ or } \omega(n) \ge \tfrac{101}{100}\log\log N\bigr\},$$
  the text states that Turán's normal-order estimate
  $\sum_{n \le x} (\omega(n) - \log\log n)^2 \ll x \log\log x$ implies
  $$|Y \cap [x, 2x)| \ll \frac{x}{\log\log N}$$
  for all $N \ge x \ge \exp(\sqrt{\log N})$, and deduces on line 225 that
  $\sum_{n \in Y \cap [\exp(\sqrt{\log N}), N]} \frac{1}{n} \ll \frac{\log N}{\log\log N}$.
- **Note**: At the lower endpoint $x = \exp(\sqrt{\log N})$, one has
  $\log\log(2x) = \frac{1}{2}\log\log N + O(1)$, so Turán's variance bound around $\log\log n$
  shows that almost every integer $n \in [x, 2x)$ satisfies
  $\omega(n) = (\frac{1}{2} + o(1))\log\log N < \frac{99}{100}\log\log N$ and therefore belongs to
  $Y$. Hence $|Y \cap [x, 2x)| = (1 - o(1))x$, which cannot be bounded by $C x / \log\log N$ for any
  constant $C > 0$ as $N \to \infty$.
- **Counterexample and formalization**:
  `Papers.arxiv_2112_03726.not_exists_card_omega_bad_Ico_real_exp_sqrt_le` in
  `Papers/arxiv_2112_03726/Sieve.lean`.
- **Formal repair**: Whenever $\log\log x \ge \frac{995}{1000}\log\log N$ (in particular for
  $x \ge N^{1/\log\log N}$), one has $|\log\log n - \log\log N| \le \frac{5}{1000}\log\log N + O(1)$
  on $[x, 2x)$ and the dyadic bound $|Y \cap [x, 2x)| \ll x / \log\log N$ holds
  (`Papers.arxiv_2112_03726.exists_card_omega_bad_Ico_real_le`). On the complementary range
  $[\exp(\sqrt{\log N}), N^{1/\log\log N}]$, the entire harmonic sum is bounded by
  $\log(N^{1/\log\log N}) + O(1) = \frac{\log N}{\log\log N} + O(1)$. Combining the two ranges
  yields the target harmonic bound
  $\sum_{n \in Y \cap [\exp(\sqrt{\log N}), N]} \frac{1}{n} \ll \frac{\log N}{\log\log N}$ on line
  225 (`Papers.arxiv_2112_03726.eventually_sum_rec_omega_bad_Icc_exp_sqrt_le`), leaving Theorem 3
  (`Papers.arxiv_2112_03726.exists_const_eventually_exists_subset_recSum_eq_one`) unchanged.

### 2. Endpoint $k = 1$ in Lemma 5 (`main.tex`, lines 424–437)

- **Location in `arXiv:2112.03726v2`**: Section 4, Lemma 5, `main.tex`, lines 424–437.
- **Source statement**: Lemma 5 assumes $1 \le k \le c \log\log N$ and concludes that there exists
  $d$ satisfying $\omega(d) \le \frac{5}{\log k}\log\log N$ (together with
  $qd > M\exp(-(\log N)^{1-1/k})$ and the weighted reciprocal-sum lower bound).
- **Note**: At $k = 1$, $\log k = 0$, so the denominator in $\frac{5}{\log k}\log\log N$ vanishes.
  Under Lean's totalized real division (`x / 0 = 0`), the un-cleared inequality $\omega(d) \le 0$
  would force $d = 1$, which is incompatible with $qd > M\exp(-(\log N)^{1-1/k})$ for large $N$.
- **Formalization (`Papers/arxiv_2112_03726/MultiplierLemma.lean`)**:
  - `Papers.arxiv_2112_03726.exists_coprime_multiplier_of_recSumAt_ge` proves the exact un-cleared
    bound $\omega(d) \le \frac{5}{\log k}\log\log N$ under the nonzero-denominator guard
    $1 < k \le c \log\log N$.
  - `Papers.arxiv_2112_03726.exists_coprime_multiplier_of_recSumAt_ge_one_le` proves the
    cleared-denominator form $(\log k)\,\omega(d) \le 5 \log\log N$ over the full closed range
    $1 \le k \le c \log\log N$.
  - `Papers.arxiv_2112_03726.not_exists_coprime_multiplier_at_k_eq_one` confirms that the literal
    un-cleared statement fails at $k = 1$ under totalized division.

## Source & Attribution

- **Title**: *On a density conjecture about unit fractions*
- **Author(s)**: Thomas F. Bloom (with Appendix B co-written by Bhavik Mehta)
- **Copyright**: Copyright © 2021 Thomas F. Bloom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.03726 (`arXiv:2112.03726v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and proofs in
`main.tex` (`arXiv:2112.03726v2`, including Appendix A on
Pomerance's lower bound and the formal statements highlighted in Appendix B) are formalized inside
`namespace Papers.arxiv_2112_03726` and verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms or conditional conjecture hypotheses. Appendix B (`main.tex`, lines 611–678) is expository prose recounting the
authors' 2022 Lean 3 formalization; every mathematical claim displayed in Appendix B is proved here
in Lean 4 (`exists_finset_recSum_eq_one_of_upperNaturalDensity_pos`,
`exists_const_eventually_exists_subset_recSum_eq_one`, and `eventually_sum_primePowersIn_inv_ge`).

## Canonical Shared Carriers

The formalization states its theorems on upstream canonical carriers:

- **Lower and upper natural densities**: `ProbabilityTheory.lowerAsymptoticDensity`
  (`PaperLib.Combinatorics.Additive.ProgressionDensity`), `Dynamics.upperNaturalDensity`, and
  `Dynamics.prefixCardIcc` (`PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic`).
- **Asymptotic natural density**: `ProbabilityTheory.HasAsymptoticDensity`
  (`PaperLib.Probability.Exchangeability.AsymptoticDensity`,
  `PaperLib.Combinatorics.Additive.ProgressionDensity`, and
  `PaperLib.NumberTheory.LambertSeries.Basic`).
- **Prime-factor counting and prime powers**: `ArithmeticFunction.cardDistinctFactors` ($\omega(n)$),
  `IsPrimePow`, `Finset.lcm` (`Mathlib`), `Nat.primePowersLE` and `Nat.primesLE`
  (`PaperLib.NumberTheory.ArithmeticFunction.NormalOrder`).

## Module Map & Source Correspondence

| Module | Compiled `main.tex` items | Main Lean 4 declarations (`namespace Papers.arxiv_2112_03726`) |
|:--- |:--- |:--- |
| `Defs.lean` | Densities $\underline{d}, \overline{d}, \underline{\delta}, \overline{\delta}$, $\overline{\delta}(A) \le \overline{d}(A)$ (L65–76); $\lambda(N)$ (L82, L588); Table 1 notation $R(A), A_q, \mathcal{Q}_A, R(A;q)$ (L102–121); Mertens estimates `(1)` & `(2)` (L125–132) | `recSum`, `exactDivSub`, `primePowersIn`, `recSumAt`, `sum_recSumAt_div_eq_sum_omega_div`, `upperNaturalDensity_pos_of_hasAsymptoticDensity_pos`, `upperNaturalDensity_biUnion_le`, `prefixRecSum`, `lowerLogarithmicDensity`, `upperLogarithmicDensity`, `upperLogarithmicDensity_le_upperNaturalDensity`, `HasUnitFracSubset`, `maxUnitFracAvoid`, `exists_abs_sum_primePow_inv_sub_log_log_sub_le`, `sum_primePow_inv_Ioc_le`, `exists_prod_prime_one_sub_inv_asymp` |
| `Sieve.lean` | Lemma 1 (L202–212); Turán bounds (L222–225, L267–272); Lemma 2 (L246–260); Appendix A Pomerance lower bound (L582–610) | `exists_card_not_dvd_prime_Ico_le`, `exists_card_not_dvd_prime_Ico_real_le`, `exists_card_sdiff_two_primes_four_lt_le`, `exists_sum_sq_omega_sub_log_log_le`, `exists_card_omega_bad_Icc_le`, `exists_card_omega_bad_Ico_real_le`, `eventually_sum_rec_omega_bad_Icc_exp_sqrt_le`, `not_exists_card_omega_bad_Ico_real_exp_sqrt_le`, `pomeranceSet`, `not_hasUnitFracSubset_pomeranceSet`, `exists_const_eventually_log_log_sq_le_maxUnitFracAvoid` |
| `Fourier.lean` | Proposition 2 (L289–395) | `exists_card_subset_recSum_eq_one_div_of_fourier` |
| `TechnicalLemmas.lean` | Lemma 3 (L400–409); Lemma 4 (L411–421, L644–650); Lemma 6 (L531–544); Lemma 7 (L545–561) | `exists_sum_primePow_inv_gcd_le`, `exists_sum_primePow_inv_gcd_le_of_le_sixteen`, `eventually_sum_primePowersIn_inv_ge`, `eventually_exists_subset_recSumAt_ge`, `eventually_exists_subset_recSum_mem_Ico_and_recSumAt_ge` |
| `MultiplierLemma.lean` | Lemma 5 (L424–461) | `exists_coprime_multiplier_of_recSumAt_ge`, `exists_coprime_multiplier_of_recSumAt_ge_one_le`, `not_exists_coprime_multiplier_at_k_eq_one` |
| `ShortInterval.lean` | Proposition 3 (L467–527) | `ShortIntervalDivAt`, `eventually_short_interval_div_prop_tech_param`, `eventually_short_interval_div_of_sum_primePowersIn_le`, `eventually_exists_pruned_or_short_interval_div` |
| `Iterative.lean` | Proposition 1 (L147–157, L565–579) | `eventually_exists_subset_recSum_eq_one_div_mem_Icc` |
| `MainResults.lean` | Theorem 1 (L62–64); Theorem 2 (L70–76, L262–278, L624–627); Theorem 3 & $\lambda(N)$ bounds (L77–84, L215–240, L634–638); Corollary 1 (L181–198) | `eventually_exists_subset_recSum_eq_one_of_prime_div`, `exists_const_eventually_exists_subset_recSum_eq_one`, `exists_const_forall_sixteen_le_exists_subset_recSum_eq_one`, `exists_const_eventually_maxUnitFracAvoid_le`, `exists_consts_eventually_maxUnitFracAvoid_bounds`, `exists_finset_recSum_eq_one_of_upperNaturalDensity_pos`, `exists_finset_recSum_eq_one_of_hasAsymptoticDensity_pos`, `exists_finset_recSum_eq_one_of_upperLogarithmicDensity_pos`, `hasAsymptoticDensity_Ici_two`, `lowerAsymptoticDensity_Ici_two_eq_one`, `upperNaturalDensity_Ici_two_eq_one`, `exists_monochromatic_finset_recSum_eq_one`, `exists_monochromatic_finset_recSum_eq_one_on_Ici` |

## Related formalizations

- **unit-fractions (Lean formalization by Bloom and Mehta)** ([https://github.com/b-mehta/unit-fractions](https://github.com/b-mehta/unit-fractions)) — Authors' original Lean formalization accompanying arXiv:2112.03726.
