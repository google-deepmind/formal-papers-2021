# The Nonzero Gain Coefficients of Sobol's Sequences Are Always Powers of Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zexin Pan and Art B. Owen**, *"The nonzero gain coefficients of Sobol's
sequences are always powers of two"*, `arXiv:2106.10534v1` (June 2021; published in *Journal of
Complexity*, 2023).

## Formalization Notes

Source: Zexin Pan and Art B. Owen, *"The nonzero gain coefficients of Sobol's sequences are always
powers of two"*, `arXiv:2106.10534v1` (June 2021; *Journal of Complexity*, 2023).

### 1. Volume Formula for Subset-Parameterized Elementary Intervals (`Section 2.3`, equation `(5)`)

- **Compiled source statement (`arXiv:2106.10534v1`, Section 2.3, equation `(5)`)**:
  For a coordinate subset $u \subseteq \{1, \dots, s\}$ and multi-indices
  $\boldsymbol{k}, \boldsymbol{c} \in \mathbb{N}_0^{|u|}$ with $c_j < b^{k_j}$, equation `(5)`
  defines the subset-parameterized elementary interval
  $$E(u, \boldsymbol{k}, \boldsymbol{c}) = \prod_{j \in u} \Bigl[\frac{c_j}{b^{k_j}}, \frac{c_j + 1}{b^{k_j}}\Bigr) \prod_{j \notin u} [0, 1).$$
  Immediately below equation `(5)`, the text writes
  $$\mathrm{vol}(E(u, \boldsymbol{k}, \boldsymbol{x})) = b^{-|u| - |\boldsymbol{k}|}.$$

- **Mathematical note**:
  Aside from the typographical $\boldsymbol{x}$ in place of $\boldsymbol{c}$, each factor for
  $j \in u$ in equation `(5)` has length $b^{-k_j}$ and each factor for $j \notin u$ has length
  $1$, so the $s$-dimensional Lebesgue volume of $E(u, \boldsymbol{k}, \boldsymbol{c})$ as defined
  in equation `(5)` (and used with $c_j \in \mathbb{Z}_{2^{k_j}}$ in the proof of Theorem 1) is
  $$\mathrm{vol}(E(u, \boldsymbol{k}, \boldsymbol{c})) = \prod_{j \in u} b^{-k_j} = b^{-|\boldsymbol{k}|}.$$
  The smaller value $b^{-|u| - |\boldsymbol{k}|}$ is the volume of the refined sub-intervals
  $E(u, \boldsymbol{k} + \mathbf{1}, \boldsymbol{c}')$ of side length $b^{-(k_j + 1)}$ ($j \in u$),
  on which the base-$b$ Haar wavelet detail components $\nu_{u, \boldsymbol{k}}$ are constant.
  Whenever $b \ge 2$ and $u$ is nonempty, $b^{-|\boldsymbol{k}|}$ and $b^{-|u| - |\boldsymbol{k}|}$
  differ by a factor of $b^{|u|} \ge 2$.

- **Counterexample and amended Lean statements (`Papers/arxiv_2106_10534/ElementaryIntervals.lean`)**:
  - Disproof under all standing assumptions ($b \ge 2$, $s \ge 1$, nonempty $u$, valid cell indices
    $c_j < b^{k_j}$): `Papers.arxiv_2106_10534.volume_subElementaryInterval_ne_neg_card_add_sum`
    and the concrete $b = 2, s = 4, u = \{0, 1\}, \boldsymbol{k} = (1, 1), \boldsymbol{c} = (0, 0)$
    instance `Papers.arxiv_2106_10534.volume_subElementaryInterval_base2_dim4_ne` (where the
    Lebesgue volume of $E(u, \boldsymbol{k}, \boldsymbol{c})$ is $1/4 \ne 1/16 = 2^{-(|u| + |\boldsymbol{k}|)}$).
  - Repaired volume formulas: `Papers.arxiv_2106_10534.volume_subElementaryInterval` proves
    `volume (subElementaryInterval b u k c) = ENNReal.ofReal ((b : ℝ) ^ (-(∑ j : ↥u, (k j : ℤ))))`,
    and `Papers.arxiv_2106_10534.volume_subElementaryInterval_succ` proves that the refined
    interval `subElementaryInterval b u (fun j ↦ k j + 1) c` has volume
    `ENNReal.ofReal ((b : ℝ) ^ (-((u.card : ℤ) + ∑ j : ↥u, (k j : ℤ))))`.

## Source & Attribution

- **Title**: *The nonzero gain coefficients of Sobol's sequences are always powers of two*
- **Authors / Creators**: Zexin Pan and Art B. Owen (Stanford University)
- **Source**: [`arXiv:2106.10534v1`](https://arxiv.org/abs/2106.10534)
  (https://arxiv.org/abs/2106.10534, June 2021); *Journal of Complexity* (2023),
  DOI: [10.1016/j.jco.2022.101700](https://doi.org/10.1016/j.jco.2022.101700)
- **Copyright**: Copyright © 2021 Zexin Pan and Art B. Owen (retained under the source license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/,
  full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in the
  disclaimer of warranties and limitation of liability in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2106_10534/*.lean`)
  together with `README.md` constitute an AI-generated formal mathematical adaptation derived from
  `arXiv:2106.10534v1`.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by Zexin Pan, Art B. Owen,
  or any licensor of the source work.

## Mathematical Scope

Every definition, proposition, lemma, theorem, corollary, remark, and concrete example in
`arXiv:2106.10534v1` (Sections 1–6) is proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero
unproven conjecture hypotheses:

1. **General $(t, m, s)$-nets, scrambling gain coefficients, and the $2^{t+s-1}$ bound**
   (Sections 2.1–2.4 & Section 3, Corollary 3 / Remark 1):
   - Base-$b$ elementary intervals $E(\boldsymbol{k}, \boldsymbol{c})$, subset-parameterized
     elementary intervals $E(u, \boldsymbol{k}, \boldsymbol{c})$, $(t, m, s)$-nets, and
     $(t, s)$-sequences on $[0, 1)^s$.
   - Scrambling gain coefficients $\Gamma_{u, \boldsymbol{k}}$ and maximal gain
     $\Gamma = \sup_{u \neq \varnothing} \sup_{\boldsymbol{k}} \Gamma_{u, \boldsymbol{k}}$,
     nonnegativity $\Gamma_{u, \boldsymbol{k}} \ge 0$, infinite-series variance bound
     $\mathrm{var}(\hat\mu_{\mathrm{RQMC}}) \le \Gamma \sigma^2 / n$, vanishing gain when
     $|u| + |\boldsymbol{k}| \le m - t$, and the general $(t, m, s)$-net upper bound
     $\Gamma_{u, \boldsymbol{k}} \le b^{t + |u| - 1}$ ($\Gamma \le b^{t + s - 1}$, specializing in
     base $b = 2$ to $\Gamma_{u, \boldsymbol{k}} \le 2^{t + |u| - 1}$ and $\Gamma \le 2^{t + s - 1}$).
2. **Base-$2$ digital nets, kernel representations, and the power-of-two dichotomy**
   (Section 2.5, Section 3, & Section 4):
   - Binary generator-matrix construction $\vec{x}_{ij} = C_j \vec{i} \pmod 2$ over $\mathbb{Z}_2$,
     Sobol' upper-triangular unit-diagonal direction matrices, stacked row submatrices
     $C_{u, \boldsymbol{k}}$, $\nabla C_{u, \boldsymbol{k}}$, and $\nabla^w C_{u, \boldsymbol{k}}$,
     and the exact row-rank characterization of base-$2$ digital $(t, m, s)$-nets.
   - Proposition 1 ($0$-or-$2^{m - \mathrm{rank}(A)}$ solution counts over $\mathbb{Z}_2$),
     Theorem 1 (kernel-sum and signed powerset-count formulas for $\Gamma_{u, \boldsymbol{k}}$),
     Corollaries 1–2 ($\Gamma_{u, \boldsymbol{k}} = 0$ under full row rank of
     $C_{u, \boldsymbol{k} + \mathbf{1}}$ and $\Gamma_{u, \boldsymbol{k}} \le 2^{m - \mathrm{rank}(C_{u, \boldsymbol{k}})}$).
   - Generalized gain coefficients $\Gamma_{u, \boldsymbol{k}}^w$, Lemmas 1–2, Theorem 2
     ($\Gamma_{u, \boldsymbol{k}} \in \{0, 2^{m - \mathrm{rank}(C_{u, \boldsymbol{k}})}\}$),
     Corollary 4 ($\Gamma_{u, \boldsymbol{k}} = 2^{m - \mathrm{rank}(C_{u, \boldsymbol{k}})}$ iff
     $\sum_{j \in u} C_j(k_j + 1, :)$ belongs to the row space of $C_{u, \boldsymbol{k}}$), and
     exact attainment of $\Gamma = 2^r$ ($0 \le r \le m$) for every base-$2$ digital net in
     dimension $s \ge 1$.
3. **Reduced upper bounds via $t^*_u$ and Schmid's shift net** (Section 5):
   - Projected quality parameters $t$, $t_d$, $t_u$, and the refined parameter $t^*_u$, together
     with all monotonicity and maximum identities ($t_u = \max_{\varnothing \neq v \subseteq u} t^*_v$,
     $t_d = \max_{|u| \le d} t_u = \max_{|v| \le d} t^*_v$, and
     $t = \max_{1 \le d \le s} t_d = \max_{u \neq \varnothing} t_u = \max_{v \neq \varnothing} t^*_v$).
   - Theorem 3: whenever $C_{u, \mathbf{1}_u}$ has full row rank ($u \neq \varnothing$),
     $\sup_{\boldsymbol{k}} \Gamma_{u, \boldsymbol{k}} \le 2^{t^*_u + |u| - 1}$ and
     $\max_{\varnothing \neq v \subseteq u} \sup_{\boldsymbol{k}} \Gamma_{v, \boldsymbol{k}} = 2^{t^*_u + |u| - 1}$.
   - Corollary 5: $\Gamma = 2^m$ if some nonempty $u \subseteq \{1, \dots, s\}$ has
     $\mathrm{rank}(C_{u, \mathbf{1}_u}) < |u|$, and $\Gamma = 2^{t^*_{1:s} + s - 1}$ otherwise.
   - Example 1: Schmid's $(1, 4, 4)$ binary shift net ($m = s = 4$, $t = 1$, arbitrary fourth rows)
     satisfies $t^*_{1:4} = 0$ and $\Gamma = 8 < 16 = 2^{t + s - 1}$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2106.10534v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2106_10534`) |
|:--- |:--- |:--- |
| Sections 2.1–2.4 & Section 3 (Cor. 3, Rem. 1) | `Papers/arxiv_2106_10534/ElementaryIntervals.lean` | `elementaryInterval`, `subElementaryInterval`, `volume_elementaryInterval`, `volume_subElementaryInterval`, `IsTMSNet`, `IsTSSequence`, `gainCoeff`, `maxGainCoeff`, `gainCoeff_nonneg`, `IsTMSNet.gainCoeff_eq_zero`, `IsTMSNet.gainCoeff_le_pow`, `IsTMSNet.maxGainCoeff_two_le_two_pow`, `remark_base3_bound_comparison` |
| Sections 2.5, 3 (Prop. 1 & setup), & 4 (rank setup) | `Papers/arxiv_2106_10534/DigitalNet.lean` | `bitVec`, `bitVecEquiv`, `bitXor`, `digitalNetPoint`, `genRow`, `IsSobolDirectionMatrix`, `subMatrix`, `gradMatrix`, `gradSubMatrix`, `addIndicator`, `rank_subMatrix_addIndicator_eq`, `card_mulVec_eq_zero_or_two_pow`, `bitMatch`, `bitGainFactor`, `bitGainFactor_digitalNetPoint_bitXor` |
| Sections 2.3, 2.5, 3 (Thm. 1, Cors. 1–2), & 4 (Lemmas 1–2, Thm. 2, Cor. 4) | `Papers/arxiv_2106_10534/GainPowerOfTwo.lean` | `tsum_gainCoeff_mul_le_maxGainCoeff`, `isTMSNet_digitalNetPoint_iff`, `IsSobolDirectionMatrix.isTMSNet_proj_one`, `gainCoeff_digitalNetPoint_representation`, `gainCoeff_digitalNetPoint_eq_zero_of_rank_succ`, `gainCoeff_digitalNetPoint_le_two_pow_sub_rank`, `genGainCoeff`, `genGainCoeff_eq_zero_of_rank_sub_eq`, `exists_subset_prod_bitGainFactor_eq_one`, `gainCoeff_digitalNetPoint_eq_zero_or_two_pow`, `gainCoeff_digitalNetPoint_eq_two_pow_iff`, `exists_maxGainCoeff_digitalNetPoint_eq_two_pow`, `sobol_dim2_m2_maxGainCoeff` |
| Section 5 (Thm. 3, Cor. 5, Example 1) | `Papers/arxiv_2106_10534/ReducedBound.lean` | `tParam`, `tDimParam`, `tSubParam`, `tStarParam`, `isTMSNet_digitalNetPoint_iff_tParam_le`, `tSubParam_eq_sup_tStarParam`, `tDimParam_eq_sup_tStarParam`, `tParam_eq_sup_tStarParam`, `sup_gainCoeff_card_le_two_pow_tDimParam`, `sup_gainCoeff_le_and_subset_eq_two_zpow_tStarParam`, `maxGainCoeff_digitalNetPoint_eq_ite`, `schmidShiftNet`, `tParam_schmidShiftNet`, `tStarParam_schmidShiftNet`, `maxGainCoeff_schmidShiftNet` |
