# Formalization of Collins–Yao–Yuan (2022) (`arXiv:2112.05995v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of:

> Benoît Collins, Jianfeng Yao, Wangjun Yuan, *"On spectral distribution of sample covariance
> matrices from large dimensional and large $k$-fold tensor products"*, `arXiv:2112.05995v1`,
> *Electronic Journal of Probability*, 2022, DOI: `https://doi.org/10.1214/22-ejp825`.

All declarations are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2112_05995` and exported through
[`Papers/arxiv_2112_05995.lean`](Papers/arxiv_2112_05995/).

## Source & Attribution

- **Title**: *On spectral distribution of sample covariance matrices from large dimensional and large k-fold tensor products*
- **Author(s)**: Benoît Collins, Jianfeng Yao, Wangjun Yuan
- **Copyright**: Copyright © 2022 Benoît Collins, Jianfeng Yao, Wangjun Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05995 (`arXiv:2112.05995`); DOI: https://doi.org/10.1214/22-ejp825; Electronic Journal of Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Architecture

* [`Papers/arxiv_2112_05995.lean`](Papers/arxiv_2112_05995/) — Root umbrella exporting all ten modules below.
* [`Defs.lean`](Papers/arxiv_2112_05995/Defs.lean) — Canonical $s$-sequences $\mathcal{C}_{s,p}$, bipartite graphs $g(i_1, \alpha)$, the five graph classes $\Delta_1$–$\Delta_5$, tree sequences $\mathcal{C}_{s,p}^{(1)}$, the rank-one $k$-fold tensor sample covariance matrix $M_{n,k,m}$, normalized trace moments $n^{-k}\mathrm{Tr}(M_{n,k,m}^p)$, limiting moments $\gamma_p$, and the scaled Marčenko–Pastur distribution.
* [`CentralizationRank.lean`](Papers/arxiv_2112_05995/CentralizationRank.lean) — Identification of `tensorVec` with the `PiTensorProduct` standard basis, weighted Gram factorization $M_{n,k,m} = Y\,\mathrm{diag}(\tau)\,Y^*$, positive semidefiniteness for $\tau \ge 0$, spectral measure moment identity, and the Remark 2.1 centralization rank bound $\mathrm{rank}(Y - \mathring{Y}) \le k n^{k-1}$ with Bai–Silverstein CDF bound $k / n$.
* [`DeltaGraphs.lean`](Papers/arxiv_2112_05995/DeltaGraphs.lean) — Equivalence-class decomposition $[m]^p = \bigsqcup_{s=1}^p \mathcal{J}_{s,p}(m)$, connectedness of glued graphs, Euler-characteristic vertex-count bounds on $\Delta_1$–$\Delta_5$, and two-sequence union edge multiplicity bounds for variance analysis.
* [`TensorExpectations.lean`](Papers/arxiv_2112_05995/TensorExpectations.lean) — Expansion of $n^{-k}\mathbb{E}[\mathrm{Tr}\,M_{n,k,m}^p]$ over canonical sequences, cyclic index-rotation identity between trace and graph factor expectations, exact evaluations on $\Delta_1, \Delta_2, \Delta_4$, uniform moment bounds on $\Delta_5$, and asymptotic factorization of injective $\tau$-moment sums.
* [`DeltaCounting.lean`](Papers/arxiv_2112_05995/DeltaCounting.lean) — Equivalence between $\mathcal{C}_{s,p}^{(1)}$ and noncrossing partitions (`NoncrossingPartition`), Narayana cardinality $|\mathcal{C}_{s,p}^{(1)}| = \frac{1}{p}\binom{p}{s}\binom{p}{s-1}$ (Lemma 3.1), $|\Delta_4|$ and $|\Delta_3|$ counting formulas (Lemmas 3.2–3.4 and Corollary 3.1), and convexity inequality $\sum_{t=1}^s \binom{\deg_t(\alpha)}{2} \le \binom{p+1-s}{2}$.
* [`VarianceBounds.lean`](Papers/arxiv_2112_05995/VarianceBounds.lean) — Fourth-moment integrability of normalized traces, cancellation of disjoint sequence pairs in $\mathrm{Var}(n^{-k}\mathrm{Tr}\,M_{n,k,m}^p)$, $O(n^{-k})$ variance bound, and summability $\sum_{n=1}^\infty \mathrm{Var}(n^{-k}\mathrm{Tr}\,M_{n,k,m}^p) < \infty$ for $k \ge 2$ (Theorem 2.1(ii) and Proposition 2.1(ii)).
* [`SpectralTightness.lean`](Papers/arxiv_2112_05995/SpectralTightness.lean) — Chebyshev and first Borel–Cantelli almost-sure convergence engine, tightness of empirical spectral measures from second-moment convergence (Remark 2.2), method of moments for the scaled Marčenko–Pastur law, second-moment obstruction to Marčenko–Pastur convergence, and the infinite-product probability space `InfiniteTensorSampleSpace`.
* [`MomentProperties.lean`](Papers/arxiv_2112_05995/MomentProperties.lean) — Explicit evaluations of $\gamma_1, \gamma_2, \gamma_3, \gamma_4$ for $\tau_\alpha \equiv 1$, Jensen lower bound $1 \le m_4$, exponential growth lower bound $\gamma_p \ge c\theta^{p(p-1)/2}$, convergence/divergence of the Carleman series (Remark 2.2), and Marčenko–Pastur moment identities when $d = 0$ or $m_4 = 1$.
* [`SpectralMoments.lean`](Papers/arxiv_2112_05995/SpectralMoments.lean) — Falling-factorial approximation $n(n-1)\cdots(n-q+1)/n^q = 1 - \binom{q}{2}/n + O(n^{-2})$, complex exponential limit $(1 + a/n + O(n^{-2}))^{k_n} \to e^{da}$, $O(n^{-2})$ expansion of `innerGraphSum` on $\mathcal{C}_{s,p}^{(1)}$ and $O(n^{-1})$ bound off $\mathcal{C}_{s,p}^{(1)}$, and expected spectral moment convergence for $d > 0$ (Theorem 2.1(i)) and $d = 0$ (Proposition 2.1(i)).
* [`AlmostSureLimits.lean`](Papers/arxiv_2112_05995/AlmostSureLimits.lean) — Almost-sure convergence of normalized trace moments (Theorem 2.1(ii) and Proposition 2.1(ii)), almost-sure tightness of empirical spectral measures (Remark 2.2), almost-sure weak convergence to the scaled Marčenko–Pastur law when $d = 0$ (Remark A.1) or $m_4 = 1$, sharp $d = 0$ equivalence when $m_4 > 1$, and concrete infinite-product instantiations (`m_4 = 2` for `d = 1` and `d = 0`, and `m_4 = 1` for `d = 1`).

---

## Correspondence with `LSD-1211.tex`

| Paper Reference (`LSD-1211.tex`) | Mathematical Content | Lean 4 Declaration(s) |
|---|---|---|
| Section 1, (1.1) (lines 71–75) | Tensor vectors $Y_\alpha = \mathbf{y}_\alpha^{(1)} \otimes \cdots \otimes \mathbf{y}_\alpha^{(k)}$ and matrix $M_{n,k,m} = \sum_{\alpha=1}^m \tau_\alpha Y_\alpha Y_\alpha^*$ | `tensorVec`, `tensorSampleMatrix`, `randomTensorMatrix`, `piTensorProduct_repr_tprod_eq_tensorVec`, `tensorSampleMatrix_eq_mul_diagonal_mul_conjTranspose` |
| Abstract & Section 1 (lines 57, 87–91) | Marčenko–Pastur limit characterization for $\tau_\alpha \equiv 1$ ($k = o(n)$ iff when $m_4 > 1$; holds for all $d \ge 0$ when $m_4 = 1$; non-convergence witness) | `ae_tendsto_spectralMeasure_scaledMarchenkoPastur_iff_tendsto_div_zero`, `ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_m4_eq_one`, `not_ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_pos_of_one_lt_m4`, `kurtosisTwoTensor_not_ae_tendsto_scaledMarchenkoPastur` |
| Section 2, Theorem 2.1(i) (lines 128–146) | Expected normalized trace limit $\lim_{n\to\infty} n^{-k}\mathbb{E}[\mathrm{Tr}\,M_{n,k,m}^p] = \gamma_p$ for $d > 0$ ($p \ge 1$) | `tendsto_integral_normalizedTrace_of_d_pos`, `tendsto_integral_normalizedTrace_single_of_d_pos`, `theorem2_1_moments_and_ae_tendsto` |
| Section 2, Theorem 2.1(ii) (lines 147–154) | Variance summability $\sum_{n=1}^\infty \mathrm{Var}(n^{-k}\mathrm{Tr}\,M_{n,k,m}^p) < \infty$ ($k \ge 2$) and a.s. moment convergence for $d > 0$ | `summable_variance_normalizedTrace_of_d_pos`, `summable_variance_normalizedTrace_single_of_d_pos`, `ae_tendsto_normalizedTrace_of_d_pos`, `theorem2_1_moments_and_ae_tendsto` |
| Section 2, Remark 2.1, (2.4) (lines 158–169) | Centralization difference rank bound $\le k n^{k-1}$ and Bai–Silverstein CDF bound $\le k / n$ | `tensorVec_sub_centralized_eq_sum`, `rank_tensorColumnMatrix_sub_centralized_le`, `centralization_spectralMeasure_cdf_diff_le`, `centralization_spectralMeasure_cdf_sSup_le` |
| Section 2, lines 171–179 | Low-order limiting moments $\gamma_1, \gamma_2, \gamma_3, \gamma_4$ for $\tau_\alpha \equiv 1$ | `limitingSpectralMoment_one`, `limitingSpectralMoment_const_one_one`–`limitingSpectralMoment_const_one_four`, `gamma1_const_one_eq_one_iff` |
| Section 2, Remark 2.2 (lines 182–185) | Lower bound $\gamma_p \ge c\theta^{p(p-1)/2}$, Carleman condition ($m_4 > 1$ vs. $m_4 = 1$), and a.s. tightness of empirical spectral measures | `le_limitingSpectralMoment_const_one`, `summable_carlemanTerm_of_one_lt_m4`, `not_summable_carlemanTerm_of_m4_eq_one`, `ae_isTightMeasureSet_spectralMeasure_of_d_pos` |
| Section 2, Proposition 2.1 (lines 191–207) | Expected moment limit, variance summability, and a.s. moment convergence in the slow-growth regime $d = 0$ ($k \ge 2$ eventually) | `tendsto_integral_normalizedTrace_of_d_zero`, `summable_variance_normalizedTrace`, `ae_tendsto_normalizedTrace_of_d_zero`, `prop2_1_moments_and_ae_tendsto` |
| Section 3, (3.1) & graphs (lines 219–236) | Canonical $s$-sequences $\mathcal{C}_{s,p}$, bipartite graphs $g(i_1,\alpha)$, and classes $\Delta_1$–$\Delta_5$ | `IsCanonicalSeq`, `canonicalSeqs`, `univ_eq_biUnion_sSequences`, `InDelta1`–`InDelta5`, `inDelta_trichotomy`, `vertex_sum_of_inDelta1`, `vertex_sum_of_inDelta5` |
| Section 3, Lemma 3.1 (lines 240–311) | Noncrossing characterization of $\mathcal{C}_{s,p}^{(1)}$ and cardinality $|\mathcal{C}_{s,p}^{(1)}| = \frac{1}{p}\binom{p}{s}\binom{p}{s-1}$ | `inDelta1_iff_isNoncrossing_and_kreweras`, `mem_canonicalTreeSeqs_iff_isNoncrossing`, `card_canonicalTreeSeqs`, `card_canonicalTreeSeqs_cast_real` |
| Section 3, Remark 3.1 (lines 313–315) | Non-sufficiency of the local character condition for membership in $\mathcal{C}_{s,p}^{(1)}$ | `satisfiesCharRestriction_of_mem_canonicalTreeSeqs`, `remark_charRestriction_not_sufficient` |
| Section 3.1, (3.6)–(3.12) & (3.18) (lines 325–406, 517–535) | Trace moment expansion, $\Delta_1$–$\Delta_5$ expectation evaluations, and $O(n^{-2})$ / $O(n^{-1})$ asymptotics of `innerGraphSum` | `integral_normalizedTrace_randomTensorMatrix`, `canonicalGraphExpectation_of_inDelta1`, `canonicalGraphExpectation_of_inDelta2`, `canonicalGraphExpectation_of_inDelta4`, `norm_pow_mul_innerGraphSum_sub_le_of_mem_canonicalTreeSeqs`, `norm_pow_mul_innerGraphSum_le_of_not_mem_canonicalTreeSeqs` |
| Section 3.1, Lemma 3.2 (lines 417–464) | Cardinality $|\Delta_4(p, s; \alpha)| = \sum_{t=1}^s \binom{\deg_t(\alpha)}{2}$ for $\alpha \in \mathcal{C}_{s,p}^{(1)}$ | `card_delta4Seqs_eq` |
| Section 3.1, Lemma 3.3 (lines 468–474) | Non-membership of alternating sequences $(\dots, u, \dots, v, \dots, u, \dots, v, \dots)$ in $\mathcal{C}_{s,p}^{(1)}$ | `not_mem_canonicalTreeSeqs_of_alternating` |
| Section 3.1, Corollary 3.1 (lines 478–480) | Every $\Delta_3(p, s; \alpha)$-graph for $\alpha \in \mathcal{C}_{s,p}^{(1)}$ has paired opposite-orientation edges | `inDelta3_paired_of_mem_canonicalTreeSeqs` |
| Section 3.1, Lemma 3.4 (lines 484–515) | Cardinality $|\Delta_3(p, s; \alpha)| = \binom{p+1-s}{2} - \sum_{t=1}^s \binom{\deg_t(\alpha)}{2}$ for $\alpha \in \mathcal{C}_{s,p}^{(1)}$ | `sum_choose_two_seqDeg_le`, `card_delta3Seqs_eq` |
| Section 3.2 (lines 541–620) | Variance expansion over non-disjoint canonical sequence pairs and $O(n^{-k})$ variance bound | `variance_normalizedTrace_eq_sum_nonDisjoint`, `jointGraphFactorExpectation_eq_mul_of_seqsDisjoint`, `jointGraphFactorExpectation_eq_zero_of_unionEdgeMult_eq_one`, `variance_normalizedTrace_le` |
| Appendix A, Proposition 2.1 & Remark A.1 (lines 625–666) | Slow-growth ($d = 0$) limit moments, a.s. tightness, a.s. weak convergence to the scaled Marčenko–Pastur law for $\tau_\alpha \equiv 1$, and slow-growth instantiation | `tendsto_integral_normalizedTrace_of_d_zero`, `ae_isTightMeasureSet_spectralMeasure_of_d_zero`, `limitingSpectralMomentZero_const_one_eq_integral_pow_scaledMarchenkoPastur`, `ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_zero`, `kurtosisTwoSlowTensor_prop2_1_and_scaledMarchenkoPastur` |

---

## Scope and Discrepancies

* **Index and Moment Clarifications**: Theorem 2.1(i) and Proposition 2.1(i) are formalized for all positive integers $p \ge 1$ (following the paper's positive-integer convention; at $p = 0$, `normalizedTrace_zero` gives $n^{-k}\mathrm{Tr}(M_{n,k,m}^0) = 1$, whereas $\sum_{s=1}^0 = 0$). Several local formulas and hypotheses in `arXiv:2112.05995v1`—namely $\gamma_1$ on line 174, the cyclic indexing convention for $E(i_1, \alpha)$ on line 337, the evaluation of $E(i_1, \alpha)$ on $\Delta_3(p, s; \alpha)$ for general complex entries on line 360, and the non-degeneracy hypothesis $m_4 > 1$ for the necessity of $k = o(n)$ in the Marčenko–Pastur limit on lines 57 and 90—are documented and refined in [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records minor typographical adjustments, indexing conventions, and local hypothesis
clarifications made when formalizing `LSD-1211.tex` (`arXiv:2112.05995v1`) of:

> Benoît Collins, Jianfeng Yao, Wangjun Yuan, *"On spectral distribution of sample covariance
> matrices from large dimensional and large $k$-fold tensor products"*, `arXiv:2112.05995v1`
> (published in *Electronic Journal of Probability*, 2022, DOI:
> `https://doi.org/10.1214/22-ejp825`).

All results below are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. First Limiting Moment $\gamma_1$ for Unit Weights $\tau_\alpha \equiv 1$ (`LSD-1211.tex`, Section 2, line 174)

* **Paper statement (`arXiv:2112.05995v1`, line 174)**: Following Theorem 2.1, the paper
  specializes to $\tau_\alpha \equiv 1$ ($m_q^{(\tau)} = 1$ for all $q \ge 1$), sets
  $\theta = e^{d(m_4 - 1)}$, and displays the first four limiting moments with $\gamma_1 = 1$,
  $\gamma_2 = c\theta + c^2$, $\gamma_3 = c\theta^3 + 3c^2\theta + c^3$, and
  $\gamma_4 = c\theta^6 + 4c^2\theta^3 + 2c^2\theta^2 + 6c^3\theta + c^4$.
* **Clarification**: By (2.3) (`LSD-1211.tex`, line 144) at $p = 1$, the only canonical sequence is
  $\alpha = (1) \in \mathcal{C}_{1,1}^{(1)}$ with $\deg_1(\alpha) = 1$ and $\binom{1}{2} = 0$, so
  $$\gamma_1 = c^1 \cdot m_1^{(\tau)} \cdot e^{d(m_4 - 1)\binom{1}{2}} = c m_1^{(\tau)}.$$
  Thus $\gamma_1 = c$ for $\tau_\alpha \equiv 1$ (matching $\gamma_1 = 1$ when $c = 1$).
  (Similarly, Remark 2.2 on line 183, noting that Carleman's condition fails, applies when
  $m_4 > 1$; at $m_4 = 1$, $\theta = 1$ and the Carleman series diverges as verified by
  `not_summable_carlemanTerm_of_m4_eq_one`.)
* **Formalization in Lean 4**:
  * `Papers.arxiv_2112_05995.limitingSpectralMoment_one` proves
    `limitingSpectralMoment c d m₄ m_τ 1 = c * m_τ 1`.
  * `Papers.arxiv_2112_05995.gamma1_const_one_eq_one_iff` proves
    `limitingSpectralMoment c d m₄ (fun _ ↦ 1) 1 = 1 ↔ c = 1`, and
    `limitingSpectralMoment_const_one_one` gives $\gamma_1 = c$.

---

### 2. Cyclic Indexing Shift Between $E(i_1, \alpha)$ and $g(i_1, \alpha)$ (`LSD-1211.tex`, Section 3.1, lines 337–343)

* **Paper statement (`arXiv:2112.05995v1`, (3.6), lines 336–343)**:
  In expanding $n^{-k}\mathbb{E}[\mathrm{Tr}\,M_{n,k,m}^p]$, line 337 defines
  $$E(i_1, \alpha) = \mathbb{E}\left[\prod_{t=1}^p \big(\mathbf{y}_{\alpha_t}^{(1)}\big)_{i_1^{(t)}} \overline{\big(\mathbf{y}_{\alpha_t}^{(1)}\big)_{i_1^{(t+1)}}}\right]$$
  with the same column index $\alpha_t$ on both factors at step $t$, and lines 341–343 analyze
  the sum over $i_1 \in [n]^p$ via the bipartite graph $g(i_1, \alpha)$ (line 225) whose
  down-edges connect $\alpha_t \to i_1^{(t)}$ and whose up-edges connect
  $i_1^{(t)} \to \alpha_{t+1}$.
* **Indexing shift**: The bipartite graph $g(i_1, \alpha)$ corresponds directly to the
  cyclically shifted factor expectation
  $$E_{\mathrm{graph}}(i_1, \alpha) = \mathbb{E}\left[\prod_{t=1}^p \overline{\big(\mathbf{y}_{\alpha_t}^{(1)}\big)_{i_1^{(t)}}} \big(\mathbf{y}_{\alpha_{t+1}}^{(1)}\big)_{i_1^{(t)}}\right] = \mathbb{E}\left[\prod_{t=1}^p \big(\mathbf{y}_{\alpha_t}^{(1)}\big)_{i_1^{(t-1)}} \overline{\big(\mathbf{y}_{\alpha_t}^{(1)}\big)_{i_1^{(t)}}}\right],$$
  which differs from (3.6) by a 1-step cyclic shift of $i_1$. For an individual tuple such as
  $p = 3, s = 2, r = 2$, $\alpha = (1, 1, 2)$, and $i_1 = (1, 2, 2)$, one has
  $g(i_1, \alpha) \in \Delta_1(3, 2; \alpha)$ with $E_{\mathrm{graph}}(i_1, \alpha) = n^{-3}$
  whereas the unshifted product in (3.6) evaluates to $0$. Summing over all $i_1 \in [n]^p$
  leaves the total sum invariant, so the trace expansion and all subsequent asymptotics hold
  without change once $E_{\mathrm{graph}}(i_1, \alpha)$ is used in place of $E(i_1, \alpha)$.
* **Formalization in Lean 4**:
  * `Papers.arxiv_2112_05995.traceFactorExpectation_eq_graphFactorExpectation_comp_finRotate`
    proves the exact cyclic-shift identity between `traceFactorExpectation` and
    `graphFactorExpectation`, so their sums over all $w \in [n]^p$ agree identically
    (`sum_traceFactorExpectation_eq_sum_graphFactorExpectation`).
  * `Papers.arxiv_2112_05995.erratum_unshifted_traceFactorExpectation_delta1` records the
    explicit difference at $p = 3, s = 2, r = 2$ with $\alpha = \texttt{![0, 0, 1]}$ and
    $w = \texttt{![0, 1, 1]}$.

---

### 3. Evaluation $E(i_1, \alpha) = n^{-p}$ on $\Delta_3(p, s; \alpha)$ for Complex Entries (`LSD-1211.tex`, Section 3.1, line 360)

* **Paper statement (`arXiv:2112.05995v1`, line 360)**:
  *"For $i_1 \in \mathcal{C}_{r,p}$ with $g(i_1, \alpha) \in \Delta_3(p, s; \alpha)$, by the
  definition of $\Delta_3(p, s; \alpha)$, we have $E(i_1, \alpha) = n^{-p}$ and $p = r + s$."*
* **Observation**: The standing assumption (line 71) allows $\xi_1$ to be a centered *complex*
  random variable with $\mathbb{E}[|\xi_1|^2] = 1$, without assuming $\mathbb{E}[\xi_1^2] = 1$.
  In $\Delta_3(p, s; \alpha)$, every undirected edge between an $\alpha$-vertex and an $i$-vertex
  has multiplicity $2$, so each coincident pair of edges consists either of one down-edge and one
  up-edge (contributing $\mathbb{E}[|\xi_1|^2] = 1$) or of two identically oriented edges
  (contributing $\mathbb{E}[\xi_1^2]$ or $\mathbb{E}[\overline{\xi_1}^2]$). For instance, if
  $\xi_1$ is uniformly distributed on $\{1, -1, i, -i\}$ (`fourPhaseVar` under
  `fourPhaseMeasure`), then $\mathbb{E}[\xi_1] = 0$, $\mathbb{E}[|\xi_1|^2] = 1$, and
  $\mathbb{E}[\xi_1^2] = 0$. For $p = 4, s = 2, r = 2$ with $\alpha = (1, 2, 1, 2) \in \mathcal{C}_{2,4}$
  and $w = (1, 2, 1, 2) \in \mathcal{C}_{2,4}$, the graph $g(w, \alpha)$ belongs to
  $\Delta_3(4, 2; \alpha)$ and yields $E_{\mathrm{graph}}(w, \alpha) = 0 \neq n^{-4}$.
  However, for every $\alpha \in \mathcal{C}_{s,p}^{(1)}$ (the only class contributing to the
  $O(1)$ and $O(n^{-1})$ terms in the limit), Corollary 3.1 ensures that every coincident edge
  pair in $\Delta_3(p, s; \alpha)$ consists of one down-edge and one up-edge, so
  $E_{\mathrm{graph}}(w, \alpha) = n^{-p}$ holds unconditionally for all complex $\xi_1$ with
  $\mathbb{E}[|\xi_1|^2] = 1$; off $\mathcal{C}_{s,p}^{(1)}$, the uniform bound
  $|E_{\mathrm{graph}}(w, \alpha)| \le n^{-p}$ suffices.
* **Formalization in Lean 4**:
  * `Papers.arxiv_2112_05995.inDelta3_paired_of_mem_canonicalTreeSeqs` and
    `Papers.arxiv_2112_05995.canonicalGraphExpectation_of_paired_le_one` prove $E_{\mathrm{graph}}(w, \alpha) = n^{-p}$ on $\Delta_3(p, s; \alpha)$ for all $\alpha \in \mathcal{C}_{s,p}^{(1)}$.
  * `Papers.arxiv_2112_05995.erratum_delta3_non_tree_expectation` records the `fourPhaseVar`
    example on $\alpha = w = (1, 2, 1, 2) \notin \mathcal{C}_{2,4}^{(1)}$.

---

### 4. Non-Degeneracy Hypothesis $m_4 > 1$ for the $k = o(n)$ Equivalence (`LSD-1211.tex`, Abstract, line 57, and Section 1, line 90)

* **Paper statement (`arXiv:2112.05995v1`, lines 57 and 90)**:
  Line 57 states: *"As a byproduct, we show that the Mar\v{c}enko-Pastur law limit holds if and
  only if $k = o(n)$ for this tensor model."* Line 90 repeats: *"the empirical spectral
  distribution (ESD) of $M_{n,k,m}$ with $\tau_\alpha \equiv 1$ converges to the
  Mar\v{c}enko-Pastur law if and only if $k = o(n)$."*
* **Observation**: By Jensen's inequality, any centered unit-variance variable satisfies
  $m_4 = \mathbb{E}[|\xi_1|^4] \ge (\mathbb{E}[|\xi_1|^2])^2 = 1$, with equality $m_4 = 1$ if
  and only if $|\xi_1| = 1$ almost surely (for example, Rademacher $\pm 1$ or four-phase
  $\{1, -1, i, -i\}$ entries). When $m_4 = 1$ and $\tau_\alpha \equiv 1$, we have
  $\theta = e^{d(m_4 - 1)} = 1$ for *every* $d \ge 0$, including $d > 0$ (where $k_n / n \to d > 0$).
  Consequently, every limiting spectral moment $\gamma_p$ in (2.3) equals the $p$-th moment of
  the scaled Marčenko–Pastur distribution with parameter $c$, and the empirical spectral
  distributions converge almost surely to the scaled Marčenko–Pastur law even when $d > 0$.
  Under the natural non-degeneracy condition $m_4 > 1$ (i.e., $|\xi_1|$ not a.s. constant), the
  equivalence with $k = o(n)$ holds sharply.
* **Formalization in Lean 4**:
  * `Papers.arxiv_2112_05995.ae_tendsto_spectralMeasure_scaledMarchenkoPastur_iff_tendsto_div_zero`
    proves the sharp equivalence under $m_4 > 1$ (for $c > 0$, $d \ge 0$, and $k_n \ge 2$
    eventually): almost-sure weak convergence to `scaledMarchenkoPastur c` holds if and only if
    $d = 0$ ($k_n = o(n)$).
  * `Papers.arxiv_2112_05995.ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_m4_eq_one`
    proves almost-sure convergence to `scaledMarchenkoPastur c` for arbitrary $d \in \mathbb{R}$
    whenever $m_4 = 1$.
  * `Papers.arxiv_2112_05995.erratum_marchenkoPastur_holds_when_d_pos_and_m4_eq_one` constructs
    an explicit infinite-product witness on `InfiniteTensorSampleSpace` with `fourPhaseVar`
    ($m_4 = 1$), $k_n = n + 2$ ($k_n / n \to 1 > 0$), $m_n = n^{n+2}$, and $\tau_\alpha \equiv 1$.

---

### 5. Positive-Integer Moment Indexing Convention (`LSD-1211.tex`, lines 132, 144, and 197)

* **Convention**: Following the paper's convention of using $\mathbb{N}$ and $\mathbb{N}_+$ for
  positive integers (for instance, line 71 writes "For $n \in \mathbb{N}$" alongside $1/\sqrt{n}$),
  the moment limit formulas (2.3) and (2.5) with outer sum $\sum_{s=1}^p$ are formalized in
  Lean 4 for all $p \ge 1$ (`tendsto_integral_normalizedTrace_of_d_pos` and
  `tendsto_integral_normalizedTrace_of_d_zero`), while `normalizedTrace_zero` records the
  $p = 0$ identity `normalizedTrace M 0 = 1`.
