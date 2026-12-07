# Nonhierarchical Generalization of the Perceptron GREM (`arXiv:2106.07279v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicola Kistler and Giulia Sebastiani, *On a nonhierarchical generalization
of the Perceptron GREM* (`arXiv:2106.07279v1`, published in *Stochastic Processes and their
Applications*, 2023).

## Scope & Verification

All compiled definitions, lemmas, propositions, and main theorems of
`main.tex` (`arXiv:2106.07279v1`) — together with the cited hierarchical Perceptron GREM
Boltzmann–Gibbs and Parisi duality results from Bolthausen–Kistler (2012) — are formalized and
proved in `namespace Papers.arxiv_2106_07279` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no `megatheorem` axioms.

Two discrepancies in `main.tex` are logged in
[Formalization Notes](#formalization-notes) with formal counterexamples under standard Lean axioms in
[`ParisiCounterexamples.lean`](Papers/arxiv_2106_07279/ParisiCounterexamples.lean), alongside the standing volume-divisibility
and asymptotic conventions:

1. **Normalization offset (`-\log 2`)**: the partition functions `Z_N` and `Z_N^T` (eqs. (2.4) and
   (2.14)) include the factor $2^{-N}$, so $f(0) = f^T(0) = 0$, whereas the stated Parisi
   functional $P^T(\boldsymbol{m})$ (eq. (2.17)) omits $-\log 2$ and attains minimum $\log 2$ at
   $\phi = 0$. Theorem 2.2 (eq. (2.21)) is proved verbatim for
   $f(\phi) = \min_{T \in \mathcal{C}_n} f^T(\phi)$ and with the repaired
   `normalizedParisiFunctional n μ T m φ = parisiFunctional n μ T m φ - Real.log 2` for the
   Parisi minimum.
2. **Case 2 proof step (eq. (4.25))**: the claimed implication
   $\partial_k P^{\mathcal{T}}(\boldsymbol{m}') > 0 \implies m'_1 = \dots = m'_k$ is refuted at
   $n = 3$ with $\boldsymbol{m}^* = (1/2, 3/4, 3/4)$; Theorem 2.2 is proved via a repaired
   flat-block reordering and KKT complementarity argument.

## Module Structure

- [`Papers/arxiv_2106_07279.lean`](Papers/arxiv_2106_07279/): top-level umbrella export.
- [`Defs.lean`](Papers/arxiv_2106_07279/Defs.lean): nonempty species subsets `PSet n`, maximal inclusion chains `Chain n`,
  level partitions, canonical `ProbabilityMeasure` marginals and coordinate splits, and the
  nonhierarchical and coarse-grained Hamiltonians, partition functions, and free energies.
- [`ParisiDefs.lean`](Papers/arxiv_2106_07279/ParisiDefs.lean): entropic side-constraints `constraintSet`, `feasibleSet`,
  `chainFeasibleSet`, quenched rate functions `quenchedRate` / `chainQuenchedRate`, Boltzmann–Gibbs
  objectives/values, Parisi simplex `parisiSimplex`, recursion `parisiPhi`, functionals
  `parisiFunctional` / `normalizedParisiFunctional`, and generalized Gibbs densities.
- [`RelativeEntropy.lean`](Papers/arxiv_2106_07279/RelativeEntropy.lean): relative entropy chain rule and monotonicity
  (Lemma 3.1), weak lower semicontinuity (Lemma 3.2), compactness/convexity of constraint sets, and
  existence of near-optimal strictly feasible measures.
- [`RelativeSanov.lean`](Papers/arxiv_2106_07279/RelativeSanov.lean): contraction of Sanov's theorem to coupled coordinate
  projections and characterization of the good rate function `relSanovRate` (Lemma 3.3).
- [`EmpiricalLDP.lean`](Papers/arxiv_2106_07279/EmpiricalLDP.lean): disorder law predicates `IsDisorderLaw` and
  `IsChainDisorderLaw`, single-configuration and coupled-pair empirical-measure LDPs (Lemma 3.3),
  and independence of disjoint configurations.
- [`GibbsCounting.lean`](Papers/arxiv_2106_07279/GibbsCounting.lean): exponential upper, forbidden-region, and
  second-moment lower bounds on the counting variable `countEmpirical` / `chainCountEmpirical`
  (Propositions 3.4, 3.5, and 3.6).
- [`GibbsPrinciple.lean`](Papers/arxiv_2106_07279/GibbsPrinciple.lean): almost-sure convergence of the finite-volume free
  energies to `gibbsValue` (Theorem 2.1) and `chainGibbsValue` (Bolthausen–Kistler Theorem 2.3),
  plus equivalence with `quenchedRate` / `chainQuenchedRate`.
- [`ParisiMeasure.lean`](Papers/arxiv_2106_07279/ParisiMeasure.lean): construction of the generalized Gibbs probability
  measure `gibbsMeasure`, prefix marginals, Markov step kernels `gibbsPrefixStepKernel`, and
  stepwise relative entropy `stepKL`.
- [`ParisiCalculus.lean`](Papers/arxiv_2106_07279/ParisiCalculus.lean): differentiability of the Parisi recursion and the
  explicit partial-derivative formula $\partial_j P^T(\boldsymbol{m})$ (`main.tex` eqs. (4.13) and
  (4.15)).
- [`ParisiDuality.lean`](Papers/arxiv_2106_07279/ParisiDuality.lean): weak Parisi duality, equality characterization via
  `gibbsMeasure`, and existence of a Parisi minimizer on `parisiSimplex n`.
- [`ParisiOptimality.lean`](Papers/arxiv_2106_07279/ParisiOptimality.lean): KKT optimality and complementarity on flat
  blocks, strong hierarchical duality `chainGibbsValue_eq_sInf_normalizedParisiFunctional`, and
  uniqueness of the hierarchical Gibbs maximizer and Parisi minimizer.
- [`ParisiPrinciple.lean`](Papers/arxiv_2106_07279/ParisiPrinciple.lean): feasibility of `gibbsMeasure` for a minimizing
  chain (amended Case 2 via flat-block reordering) and Theorem 2.2.
- [`ParisiCounterexamples.lean`](Papers/arxiv_2106_07279/ParisiCounterexamples.lean): formal counterexamples for the
  entries in `## Formalization Notes`, plus canonical infinite-product non-vacuity witnesses
  `exists_isDisorderLaw` and `exists_isChainDisorderLaw`.

## Source-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2106_07279`) |
|:--- |:--- |
| Theorem 2.1 (eqs. (2.6)–(2.7)) | `ae_tendsto_freeEnergy`, `ae_tendsto_freeEnergy_succ`, `gibbsValue_eq_iSup_quenchedRate` |
| Theorem 2.2 (eq. (2.21)) | `gibbsValue_eq_iInf_chainGibbsValue`, `gibbsValue_eq_iInf_sInf_normalizedParisiFunctional`, `gibbsValue_eq_iInf_normalizedParisiFunctional`, `exists_chain_minimizer_gibbsValue` |
| Lemma 3.1 (eqs. (3.1)–(3.2)) | `klDiv_eq_klDiv_marginal_add_klDiv_marginalProd`, `klDiv_eq_klDiv_psetMarginal_add`, `klDiv_marginal_le_klDiv`, `klDiv_psetMarginal_le_klDiv` |
| Lemma 3.2 | `lowerSemicontinuous_klDiv_left`, `lowerSemicontinuous_klDiv_marginalProd`, `lowerSemicontinuous_klDiv_psetMarginal` |
| Lemma 3.3 | `hasLDP_pair_empMeasure`, `isGoodRateFunction_relSanovRate`, `relSanovRate_eq_klDiv_add` |
| Proposition 3.4 | `exists_open_nhds_countEmpirical_upper` |
| Proposition 3.5 | `exists_open_nhds_countEmpirical_eq_zero_of_not_mem_constraintSet` |
| Proposition 3.6 | `exists_open_nhds_countEmpirical_lower` |
| Hierarchical Perceptron GREM ([bk2] Thms. 2.3–2.5, Prop. 3.6; eqs. (2.18)–(2.20), (4.2), (4.13), (4.15)) | `ae_tendsto_chainFreeEnergy`, `chainGibbsValue_eq_sInf_normalizedParisiFunctional`, `eq_gibbsMeasure_of_isMaxOn_chainFeasibleSet`, `unique_isMinOn_parisiFunctional`, `hasDerivAt_parisiFunctional_update` |
| Formalization notes disproofs & non-vacuity | `parisiFunctional_zero_ne_chainGibbsValue`, `parisiFunctional_zero_ne_gibbsValue`, `exists_minChain_minimizer_pos_deriv_not_all_eq`, `exists_isDisorderLaw`, `exists_isChainDisorderLaw` |

## Formalization Notes

Source: Nicola Kistler, Giulia Sebastiani, *On a nonhierarchical generalization of the Perceptron
GREM*, `arXiv:2106.07279v1` (`main.tex`, DOI `10.1016/j.spa.2023.05.008`).

### 1. Missing `-\log 2` normalization offset in the Parisi functional (Section 2, eqs. (2.17), (2.20)–(2.21); Section 4, eqs. (4.2), (4.12))

- **Compiled location**: `main.tex`, Section 2 eq. (2.17), eq. (2.20), Theorem 2.2 eq. (2.21), and
  Section 4 eq. (4.2) and eq. (4.12).
- **Note**: Equations (2.4) and (2.14) normalize the partition functions by $2^{-N}$:
  $$Z_N(\phi) = 2^{-N} \sum_{\alpha=1}^{2^N} e^{H_N(\alpha)}, \qquad
    Z_N^T(\phi) = 2^{-N} \sum_{\alpha=1}^{2^N} e^{H_N^T(\alpha)},$$
  so the limiting free energies satisfy $f(0) = f^T(0) = 0$. In contrast, equation (2.17) defines
  $$P^T(\boldsymbol{m}) = \frac{\log 2}{n} \sum_{k=1}^n \frac{1}{m_k} + \phi_0^T(\boldsymbol{m})$$
  (matching the unnormalized convention without $2^{-N}$ in Bolthausen–Kistler [bk2]). At
  $\phi = 0$, $\phi_0^T(\boldsymbol{m}) = 0$, so
  $\min_{\boldsymbol{m} \in \Delta} P^T(\boldsymbol{m}) = P^T(1, \dots, 1) = \log 2 \neq 0$,
  which contradicts $f^T(\phi) = \min_{\boldsymbol{m} \in \Delta} P^T(\boldsymbol{m})$
  (eqs. (2.20) and (4.2)) and
  $f(\phi) = \min_{T \in \mathcal{C}_n} \min_{\boldsymbol{m} \in \Delta} P^T(\boldsymbol{m})$
  (eq. (2.21)).
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2106_07279.parisiFunctional_zero_ne_chainGibbsValue` in
    `Papers/arxiv_2106_07279/ParisiCounterexamples.lean` proves that for every $n > 0$, Polish
    space $S$, disorder marginal family $\mu$, and chain $T \in \mathcal{C}_n$,
    `chainGibbsValue n μ T 0 = 0 ≠ log 2 = sInf (parisiFunctional n μ T · 0 '' parisiSimplex n)`.
  - `Papers.arxiv_2106_07279.parisiFunctional_zero_ne_gibbsValue` in
    `Papers/arxiv_2106_07279/ParisiCounterexamples.lean` proves the corresponding strict inequality
    `gibbsValue n μ 0 ≠ ⨅ T, sInf (parisiFunctional n μ T · 0 '' parisiSimplex n)`.
- **Formalization**: Subtract $\log 2$ from $P^T(\boldsymbol{m})$, defining
  `normalizedParisiFunctional n μ T m φ = parisiFunctional n μ T m φ - Real.log 2`
  (equivalently, $\frac{\log 2}{n} \sum_{k=1}^n (\frac{1}{m_k} - 1) + \phi_0^T(\boldsymbol{m})$).
  With this shift, the hierarchical Parisi formula
  `Papers.arxiv_2106_07279.chainGibbsValue_eq_sInf_normalizedParisiFunctional` and Theorem 2.2
  (`Papers.arxiv_2106_07279.gibbsValue_eq_iInf_sInf_normalizedParisiFunctional`,
  `Papers.arxiv_2106_07279.gibbsValue_eq_iInf_normalizedParisiFunctional`, and
  `Papers.arxiv_2106_07279.exists_chain_minimizer_gibbsValue`) hold in full generality; the
  Boltzmann–Gibbs equality $f(\phi) = \min_{T \in \mathcal{C}_n} f^T(\phi)$
  (`Papers.arxiv_2106_07279.gibbsValue_eq_iInf_chainGibbsValue`) holds unchanged.

### 2. Case 2 implication $\partial_k P^{\mathcal{T}}(\boldsymbol{m}') > 0 \implies m'_1 = \dots = m'_k$ (Section 4, eqs. (4.25)–(4.27))

- **Compiled location**: `main.tex`, Section 4 eqs. (4.25), (4.26), and (4.27) inside the proof of
  Theorem 2.2.
- **Note**: For a minimizing chain $\mathcal{T} \in \mathcal{C}_n$ and minimizer
  $\boldsymbol{m}' = \arg\min_{\boldsymbol{m} \in \Delta} P^{\mathcal{T}}(\boldsymbol{m})$, the
  proof claims in eqs. (4.25)–(4.26) that $\partial_k P^{\mathcal{T}}(\boldsymbol{m}') > 0$ implies
  $m'_j = m'_{j+1}$ for all $j = 1, \dots, k - 1$ (equivalently $l(\mathcal{T}, k) = 1$,
  so $m'_1 = m'_2 = \dots = m'_k$, eq. (4.27)). The step following eq. (4.26) varies $m_k$ alone in
  $[m'_{l-1}, m'_{k+1}]$, which leaves the simplex $\Delta$ whenever $l < k$ because
  $m'_{k-1} = m'_k > m'_{l-1}$. Decreasing $m_k$ inside $\Delta$ requires decreasing the entire
  constant block $m'_l = \dots = m'_k$ simultaneously, which yields only the block-sum
  first-order condition $\sum_{j=l}^k \partial_j P^{\mathcal{T}}(\boldsymbol{m}') \le 0$ and does
  not rule out $\partial_k P^{\mathcal{T}}(\boldsymbol{m}') > 0$ with $l > 1$ (compensated by
  negative derivatives earlier in the block).
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2106_07279.exists_minChain_minimizer_pos_deriv_not_all_eq` in
    `Papers/arxiv_2106_07279/ParisiCounterexamples.lean` constructs $n = 3$,
    $T = \text{canonicalChain } 3$, symmetric $\{0, 1\}$-Bernoulli disorder $\mu$ on $\mathbb{R}$,
    a bounded continuous $\phi : (\mathcal{P}_3 \to \mathbb{R}) \to_b \mathbb{R}$, and
    $\boldsymbol{m}^* = (1/2, 3/4, 3/4) \in \Delta$ such that $T$ minimizes
    `chainGibbsValue 3 μ · φ` over all chains, $\boldsymbol{m}^*$ minimizes
    `parisiFunctional 3 μ T · φ` on $\Delta$, $\partial_2 P^T(\boldsymbol{m}^*) > 0$ (0-indexed
    $k = 2$, corresponding to 1-indexed $k = 3$), yet $m^*_0 = 1/2 \neq 3/4 = m^*_1$.
- **Formalization**: Theorem 2.2 remains true. In
  `Papers/arxiv_2106_07279/ParisiPrinciple.lean` (`gibbsMeasure_mem_feasibleSet_of_isMinOn`), the
  Case 2 proof is amended by working on the maximal flat block $\{l, \dots, k\}$ containing
  $k_J$ (with $m'_{l-1} < m'_l = \dots = m'_k$ when $l > 0$). Reordering species only within
  $A^{\mathcal{T}}_{k+1} \setminus A^{\mathcal{T}}_l$ leaves the prefix chain up to level $l$
  unchanged, preserves the Parisi value and generalized Gibbs measure across the flat block, and
  combines the KKT complementarity equality
  $H(G^{\mathcal{T}}_l \mid \mu^{(\mathcal{P}^{\mathcal{T}}_l)}) = \frac{l}{n} \log 2$ at the
  jump $m'_{l-1} < m'_l$ with the relative entropy chain rule to deduce
  $G^{\mathcal{T}} \in C_J$.

### 3. Asymptotic quantifier in Proposition 3.4 and standing volume conventions (`0 < n`, `N = n * M`)

- **Proposition 3.4 (`exists_open_nhds_countEmpirical_upper`)**: The statement of Proposition 3.4
  in Section 3 of `main.tex` omits the phrase "for $N$ large enough" (which is stated explicitly in
  Propositions 3.5 and 3.6 and used in the proof of Theorem 2.1), even though its proof relies on
  the asymptotic Sanov upper bound. The Lean formalization
  `Papers.arxiv_2106_07279.exists_open_nhds_countEmpirical_upper` restores the asymptotic quantifier
  `∀ᶠ M : ℕ in atTop`, matching the proof and its use in Theorem 2.1.
- **Standing species and volume conventions (`0 < n`, `N = n * M`)**: In Section 2 of `main.tex`,
  each species spin takes values in $\{1, \dots, 2^{N/n}\}$, which implicitly requires $n > 0$ and
  $N$ divisible by $n$. Throughout the formalization we make these conventions explicit via `hn : 0 < n`
  and `N = n * M` (with `Config n M := Fin n → Fin (2 ^ M)`, and `N = n * (M + 1)` in the
  asymptotic LDP and counting statements so that $N > 0$ along the sequence).

## Source & Attribution

- **Title**: *On a nonhierarchical generalization of the Perceptron GREM*
- **Author(s)**: Nicola Kistler, Giulia Sebastiani
- **Copyright**: Copyright © 2023 Nicola Kistler, Giulia Sebastiani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07279v1 (`arXiv:2106.07279v1`); DOI: https://doi.org/10.1016/j.spa.2023.05.008; *Stochastic Processes and their Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
