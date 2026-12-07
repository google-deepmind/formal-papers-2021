# Asymptotic Behaviour of the First Positions of Uniform Parking Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking functions* (`arXiv:2108.08661v1`, `main.tex`).

## Source & Attribution

- **Title**: *Asymptotic behaviour of the first positions of uniform parking functions*
- **Author(s)**: Etienne Bellin
- **Copyright**: Copyright © 2023 Etienne Bellin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.08661 (`arXiv:2108.08661v1`); DOI: https://doi.org/10.1017/jpr.2022.131; Journal of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Theorems

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2108.08661v1` are formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2108_08661` (building on reusable classical foundations in `Mathlib`, `TauCeti`, and `PaperLib` such as `Combinatorics.IsParkingFunction`, `Combinatorics.treeBfsParkingEquiv`, and `ProbabilityTheory.IsExchangeable`):

1. **Conditioned Random Walk Reformulation (Section 2)**:
   - Uniform pushforward along the Chassaing–Marckert breadth-first search bijection between labeled trees on `{0, …, n}` and parking functions of length `n` (`map_treeBfsParkingEquiv_uniformOn_univ`, backed by `Combinatorics.treeBfsParkingEquiv`).
   - Identification of the BFS child-count and parking occupation-count laws with i.i.d. `Poisson(1)` variables conditioned on the ballot excursion event `τ_{-1} = n + 1` (`map_occupationCount_parkingLaw_eq_cond_poisson`).
   - Exact falling-factorial formula for prefix joint probabilities `P(π_n(1) = i_1, …, π_n(k) = i_k)` (`parkingLaw_real_forall_castLE_eq`).

2. **Total Variation Convergence Rate (Section 1 Theorem 1(i) & Section 3)**:
   - Distinctness reduction `d_{TV}(k, n) ≤ 2 δ(k, n) + …` (`dTV_le_two_deltaTV_add`, `isBigO_dTV_of_isBigO_deltaTV`) and step-index monotonicity (`integral_prod_le_of_strictMono_le`).
   - Walk-sum majorization (`prod_mul_integral_prod_le_integral_prod_centeredPoissonWalk_add`), positivity conditioning inequality (`integral_indicator_isStrictPosPrefix_real_le`), and combined three-regime excursion moment bounds (`exists_const_cond_excursion_centeredPoissonWalk_moments_bounds`, `exists_const_cond_excursion_centeredPoissonWalk_pow_le`).
   - **Theorem 1(i)** (`isBigO_dTV_of_isLittleO_sqrt`): if `k_n ≤ n` and `k_n = o(√n)`, then `d_{TV}(k_n, n) = O(k_n / √n)`.

3. **Kolmogorov Distance Convergence Rate (Section 1 Theorem 1(ii) & Section 4)**:
   - Monotonicity `k ↦ d_K(k, n)` (`dK_mono_left`) and domination `d_K(k, n) ≤ d_{TV}(k, n)` (`dK_le_dTV`).
   - Bobkov empirical CDF product approximation (`dK_le_max_abs_integral_prod_centeredPoissonWalk_sub_div_add`) and telescoping product bound (`norm_prod_sub_prod_le_sum_mul_pow`).
   - **Theorem 1(ii)** (`isBigO_dK_of_isLittleO_of_sqrt_isLittleO`, `tendsto_dK_of_isLittleO`): if `k_n ≤ n`, `k_n = o(n)`, and `√n = o(k_n)`, then `d_K(k_n, n) = O(√n / k_n + (k_n / n)^{19/100})`; moreover `d_K(k_n, n) → 0` whenever `k_n = o(n)`.

4. **Limit Theorems for the Sum and Maximum of the First Parking Places (Section 1 Corollary 2, Proposition 3 & Section 5)**:
   - **Corollary 2(i)** (`tendstoInDistribution_standardizedPrefixSum`): if `k_n = o(√n)` and `k_n → ∞`, then `√(12 / k_n) ((π_n(1) + ⋯ + π_n(k_n)) / n - k_n / 2) → 𝒩(0, 1)` in distribution.
   - **Corollary 2(ii)** (`tendstoInDistribution_normalizedMaxTail`): if `k_n = o(n)` and `k_n → ∞`, then `k_n (1 - max {π_n(1), …, π_n(k_n)} / n) → ℰ(1)` in distribution.
   - **Proposition 3** (`suffixBridgeDistribution`, `exists_rv_tendsto_prob_sub_max_ge`): for every `a ∈ ℕ`, there exists a single integer-valued random variable `S_a^*` with `0 ≤ S_a^* ≤ a` almost surely such that for every `c ∈ (0, 1]` and every sequence `k_n ≤ n` with `k_n / n → c`, `P(n - max {π_n(1), …, π_n(k_n)} ≥ a) → E[(1 - c)^{a - S_a^*}]`.

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
| --- | --- | --- |
| §2 (``, ``, ``) | [`Papers/arxiv_2108_08661/Section2_Bijection.lean`](Papers/arxiv_2108_08661/Section2_Bijection.lean) | `parkingLaw`, `map_treeBfsParkingEquiv_uniformOn_univ`, `map_occupationCount_parkingLaw_eq_cond_poisson`, `parkingLaw_real_forall_castLE_eq`, `parkingLaw_real_forall_val_lt_eq_walkPrefixSum` |
| §1 Eq. (`\ref{dtv}`), §3.1 (``, `\ref{dtv'}`) | [`Papers/arxiv_2108_08661/Section3_Distinctness.lean`](Papers/arxiv_2108_08661/Section3_Distinctness.lean) | `dTV`, `deltaTV`, `dTV_le_two_deltaTV_add`, `isBigO_dTV_of_isBigO_deltaTV` |
| §3.2 (``, `\ref{majorare}`, ``) | [`Papers/arxiv_2108_08661/Section3_TotalVariation.lean`](Papers/arxiv_2108_08661/Section3_TotalVariation.lean) | `integral_prod_le_of_strictMono_le`, `integral_prod_le_of_monotone_le`, `prod_mul_integral_prod_le_integral_prod_centeredPoissonWalk_add` |
| §3.3 (``, ``) | [`Papers/arxiv_2108_08661/Section3_Moments.lean`](Papers/arxiv_2108_08661/Section3_Moments.lean) | `integral_indicator_isStrictPosPrefix_real_le`, `exists_const_cond_excursion_centeredPoissonWalk_moments_bounds`, `exists_const_cond_excursion_centeredPoissonWalk_pow_le` |
| §1 Theorem 1(i) (``), §3.4 (`\ref{eq borne ikn}`, `\ref{eq bound1}`) | [`Papers/arxiv_2108_08661/Section3_Theorem1i.lean`](Papers/arxiv_2108_08661/Section3_Theorem1i.lean) | `exists_const_integral_prod_centeredPoissonWalk_le`, `exists_const_deltaTV_le`, `isBigO_dTV_of_isLittleO_sqrt` |
| §1 Eq. (`\ref{dkol}`), Remark after Theorem 1, §4 (``, ``) | [`Papers/arxiv_2108_08661/Section4_Kolmogorov.lean`](Papers/arxiv_2108_08661/Section4_Kolmogorov.lean) | `dK`, `dK_mono_left`, `dK_le_dTV`, `dK_le_max_abs_integral_prod_centeredPoissonWalk_sub_div_add`, `norm_prod_sub_prod_le_sum_mul_pow` |
| §1 Theorem 1(ii) (``), Remark after Theorem 1, §4 (`\ref{eq separation interval}`) | [`Papers/arxiv_2108_08661/Section4_Theorem1ii.lean`](Papers/arxiv_2108_08661/Section4_Theorem1ii.lean) | `bellinAlpha`, `isBigO_dK_of_isLittleO_of_sqrt_isLittleO`, `tendsto_dK_of_isLittleO` |
| §1 Corollary 2(i)–(ii) (``), §5 | [`Papers/arxiv_2108_08661/Section5_Corollary2.lean`](Papers/arxiv_2108_08661/Section5_Corollary2.lean) | `standardizedPrefixSum`, `tendstoInDistribution_standardizedPrefixSum`, `normalizedMaxTail`, `tendstoInDistribution_normalizedMaxTail` |
| §1 Proposition 3 (``), §5 | [`Papers/arxiv_2108_08661/Section5_Proposition3.lean`](Papers/arxiv_2108_08661/Section5_Proposition3.lean) | `suffixBridgeDistribution`, `isProbabilityMeasure_suffixBridgeDistribution`, `exists_rv_tendsto_prob_sub_max_ge` |
| Root entry point | [`Papers/arxiv_2108_08661.lean`](Papers/arxiv_2108_08661/) | Re-exports all modules in `Papers.arxiv_2108_08661` |
