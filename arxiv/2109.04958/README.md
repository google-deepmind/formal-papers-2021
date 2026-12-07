# Bidirectional Bond Percolation Model for the Spread of Information in Financial Markets (`arXiv:2109.04958v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of *Bidirectional bond percolation model for the spread of information in financial markets* by Stefano Chiaradonna and Nicolas Lanchier (`arXiv:2109.04958v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `percolation.tex` (`arXiv:2109.04958v1`).

### 1. Removable $0/0$ singularities at $\mu p = 1$, $\mu p q = 1$, and $\mu p^2 = 1$ in Theorem 1 (lines 133–144)

- **Source statement**: Under $p, q \in (0, 1)$, $\mu(\{0\}) = 0$, and $r \le R$, Theorem 1 (`percolation.tex`, line 137) writes
  $$E_r(S) = \frac{1}{1 - \mu p} \left(1 + q\left(\frac{1 - q^r}{1 - q}\right)(1 - p) - (\mu p)^{R - r + 1}\left(\frac{1 - pq(1 + (\mu - 1)(\mu pq)^r)}{1 - \mu pq}\right)\right),$$
  and line 142 specializes this at $p = q$ with denominator $(1 - \mu p)(1 - \mu p^2)$, without excluding the removable-singularity loci $\mu p = 1$, $\mu p q = 1$, and $\mu p^2 = 1$.
- **Note**: Under the standing assumptions $p, q \in (0, 1)$, $\mu(\{0\}) = 0$, and $r \le R$, all three loci occur inside the open parameter domain and cause literal division by zero (proved in `Papers.arxiv_2109_04958.truncClusterSize_singularities_erratum_counterexample`):
  - At $\mu = \delta_2$, $p = 1/2$, $q = 1/3$, $r = R = 1$ ($\mu p = 1$), Lean's totalized division yields $0$ while the true expectation is $3/2$.
  - At $\mu = \delta_3$, $p = 2/3$, $q = 1/2$, $r = R = 1$ ($\mu p \ne 1$, $\mu p q = 1$), Lean's totalized division yields $-7/6$ while the true expectation is $13/6$.
  - At $\mu = \delta_4$, $p = q = 1/2$, $r = R = 1$ ($\mu p \ne 1$, $\mu p^2 = 1$), Lean's totalized division yields $-5/4$ while the true expectation is $9/4$.
- **Formalization resolution**:
  - `Papers.arxiv_2109_04958.integral_truncClusterSize_eq` and `Papers.arxiv_2109_04958.integral_truncClusterSize_symmetric_eq` state the generic closed-form formulas with explicit non-degeneracy hypotheses $\mu p \ne 1$, $\mu p q \ne 1$, and $\mu p^2 \ne 1$.
  - `Papers.arxiv_2109_04958.integral_truncClusterSize_eq_of_mul_eq_one` ($\mu p = 1$), `Papers.arxiv_2109_04958.integral_truncClusterSize_eq_of_mul_mul_eq_one` ($\mu p q = 1$), and `Papers.arxiv_2109_04958.integral_truncClusterSize_symmetric_eq_of_mul_sq_eq_one` ($\mu p^2 = 1$) establish the continuous boundary formulas at each excluded locus.

### 2. Removable $0/0$ singularity at $\nu_+ = 1$ in Lemma 5 (lines 251–257)

- **Source statement**: Lemma 5 (`percolation.tex`, lines 251–257) writes the finite-radius subtree first and second moments at height $m$ with geometric denominators $1 - \nu_+$ and $(1 - \nu_+)^3$ without assuming $\nu_+ \ne 1$.
- **Note**: Under the standing assumptions $p \in (0, 1)$ and $\mu(\{0\}) = 0$, the critical locus $\nu_+ = 1$ occurs at $\mu = \delta_2$, $p = 1/2$, $m = 1$, where $\mathrm{Var}(X_+) = 1/2 > 0$ and the literal closed-form expressions divide by $0$ (evaluating to $0$ in Lean), whereas $\mathbb{E}[S_1] = 2$ and $\mathbb{E}[S_1^2] = 9/2$ (proved in `Papers.arxiv_2109_04958.totalProgenyLaw_critical_erratum_counterexample`).
- **Formalization resolution**:
  - `Papers.arxiv_2109_04958.integral_totalProgenyLaw` and `Papers.arxiv_2109_04958.integral_sq_totalProgenyLaw` add the explicit non-degeneracy hypothesis $\nu_+ \ne 1$.
  - `Papers.arxiv_2109_04958.integral_totalProgenyLaw_of_eq_one` ($m + 1$) and `Papers.arxiv_2109_04958.integral_sq_totalProgenyLaw_of_eq_one` ($\frac{1}{6} m (m + 1)(2m + 1)\Sigma_+^2 + (m + 1)^2$) establish the critical $\nu_+ = 1$ boundary identities.

### 3. Removable $0/0$ singularity at $q = \mu p$ in Theorem 3 (lines 173–178)

- **Source statement**: For $\mu p < 1$ and $n > r$, Theorem 3 (`percolation.tex`, line 177) writes
  $$P_r(\operatorname{diam}(\mathscr{C}) \ge 2n) \le \frac{1 - (q / \mu p)^{r + 1}}{1 - (q / \mu p)}\,(\mu p)^n.$$
- **Note**: In Section 6 (`percolation.tex`, line 463), the proof derives this expression by summing the finite geometric series $\sum_{k=0}^r (\mu p)^{r - k} q^k = (\mu p)^r \sum_{k=0}^r (q / (\mu p))^k$. When $q = \mu p$, the closed-form geometric quotient $\frac{1 - (q / (\mu p))^{r + 1}}{1 - q / (\mu p)}$ has a $0/0$ removable singularity whose denominator vanishes. In Lean's totalized real division (`x / 0 = 0`), the literal closed-form right-hand side evaluates to $0$, whereas the true probability can be strictly positive: for $\mu = \delta_2$, $p = 1/4$, $q = 1/2$ (so $\mu p = 1/2 < 1$ and $q = \mu p$), we have $\mathbb{P}_0(\operatorname{diam}(\mathscr{C}) \ge 2) \ge 1/16 > 0$ (proved in `Papers.arxiv_2109_04958.decay_ratio_erratum_counterexample`).
- **Formalization resolution**:
  - `Papers.arxiv_2109_04958.prob_clusterDiamGe_two_mul_le_sum` establishes the unrolled finite-sum bound $\mathbb{P}_r(\operatorname{diam}(\mathscr{C}) \ge 2n) \le \bigl(\sum_{k=0}^r (\mu p)^{r - k} q^k\bigr)(\mu p)^{n - r}$ uniformly for all $p, q \in [0, 1]$, including $q = \mu p$.
  - `Papers.arxiv_2109_04958.prob_clusterDiamGe_two_mul_le` establishes the closed-form geometric ratio bound under the non-degeneracy hypotheses $p > 0$ and $q \ne \mu p$.
  - `Papers.arxiv_2109_04958.prob_clusterDiamGe_two_mul_le_of_eq` establishes the continuous L'Hôpital boundary bound $(r + 1)(\mu p)^n$ when $q = \mu p$.

## Source & Attribution

- **Title**: *Bidirectional bond percolation model for the spread of information in financial markets*
- **Author(s)**: Stefano Chiaradonna and Nicolas Lanchier
- **Copyright**: Copyright © 2021 Stefano Chiaradonna, Nicolas Lanchier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04958 (`arXiv:2109.04958v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main theorems, corollaries, and figure witnesses across Sections 1–6 of `percolation.tex` (`arXiv:2109.04958v1`) are formalized completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatic pillars.

## Module Structure

| Module | Source Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2109_04958.Model` | Sections 2–4 (`lines 110–244, 309`) | Offspring variance bridge lemmas on `ProbabilityTheory.variance`, product probability measure `bidirGWMeasure μ p q` on Ulam–Harris trees with independent downward ($p$) and upward ($q$) bonds, ancestral-downward path characterization `bidirReachable_iff_ancestor_down`, wet clusters `wetCluster` and `truncClusterSize`, highest wet distance `highestWetDist`, and disjoint subtree partition `truncClusterSize_eq_sum`. |
| `Papers.arxiv_2109_04958.ClusterMeasurability` | Sections 2–6 (`lines 131, 194–244, 379, 420–471`) | Monotone convergence `infClusterSize_eq_iSup_truncClusterSize`, generation sizes `highestWetGenSize` from the highest wet vertex, diameter-to-generation bound `two_mul_le_dist_imp_highestWetGenSize_pos`, product measurability of all cluster/diameter observables, and the Figure 1 partition witness `fig1_partition_witness`. |
| `Papers.arxiv_2109_04958.SubtreeMoments` | Sections 2–4 (Lemmas 4–8) | Truncated geometric upward distance law `truncatedGeomLaw` and factorial moments $\mathbb{E}[D], \mathbb{E}[D(D - 1)]$; thinned offspring laws $X_+$ and $X_-$ with means $\mu p, (\mu - 1)p$ and `ProbabilityTheory.variance` formulas $p(1 - p)\mu + p^2\sigma^2, p(1 - p)(\mu - 1) + p^2\sigma^2$; recursive progeny laws `totalProgenyLaw` and `diffProgenyLaw` with finite-radius (including critical $\nu_+ = 1$) and infinite-horizon first and second moments, plus counterexample `totalProgenyLaw_critical_erratum_counterexample`. |
| `Papers.arxiv_2109_04958.SubtreeIndependence` | Sections 3–5 (`lines 183–378`) | Almost-sure survival `ae_replicate_zero_mem_ulamHarrisAliveSet` of the distance-$r$ source `List.replicate r 0` when $\mu(\{0\}) = 0$, pushforward law identifications (`map_highestWetDist_bidirGWMeasure`, `map_subtreeWetSize_bidirGWMeasure`, `map_subtreeDiffWetSize_zero_bidirGWMeasure`), and mutual independence `iIndepFun_subtreePartitionObs_bidirGWMeasure` via disjoint coordinate blocks. |
| `Papers.arxiv_2109_04958.ClusterMoments` | Sections 2, 4–5 (Theorems 1–2) | **Theorem 1** (`integral_truncClusterSize_eq`, `condIntegral_truncClusterSize_eq`), removable-singularity boundary cases at $\mu p = 1$ and $\mu p q = 1$ (`integral_truncClusterSize_eq_of_mul_eq_one`, `integral_truncClusterSize_eq_of_mul_mul_eq_one`), $p = q$ specializations recovering Jevtić–Lanchier (2020, Theorem 4) (`integral_truncClusterSize_symmetric_eq`, `integral_truncClusterSize_symmetric_eq_of_mul_sq_eq_one`), singularity counterexamples `truncClusterSize_singularities_erratum_counterexample`, subcritical infinite-tree first moment (`lintegral_infClusterSize_eq`, `integral_infClusterSize_toReal_eq`), supercritical divergence (`lintegral_infClusterSize_eq_top_of_supercritical`), **Theorem 2** (`lintegral_infClusterSize_sq_eq`, `integral_infClusterSize_sq_toReal_eq`), and quadratic tail decay $\mathbb{P}_r(S > n) \le C / n^2$ (`prob_infClusterSize_gt_le`, `exists_quadratic_tail_bound_infClusterSize`). |
| `Papers.arxiv_2109_04958.DiameterDecay` | Sections 2, 6 (Lemma 9, Theorem 3) | **Lemma 9** (`integral_highestWetGenSize_zero`, `integral_highestWetGenSize_succ_lt`, `integral_highestWetGenSize_succ_ge`), **Theorem 3** unrolled finite-sum bound (`prob_clusterDiamGe_two_mul_le_sum`), closed-form ratio bound (`prob_clusterDiamGe_two_mul_le`), boundary bound at $q = \mu p$ (`prob_clusterDiamGe_two_mul_le_of_eq`), exponential decay (`tendsto_prob_clusterDiamGe_two_mul`), boundary counterexample `decay_ratio_erratum_counterexample`, and non-deterministic positive-variance joint parameter witness `subcritical_parameters_joint_witness`. |

## Source Notes

See `## Formalization Notes` for formalization notes regarding the omitted division-by-zero boundary hypotheses in Lemma 5 ($\nu_+ = 1$), Theorem 1 ($\mu p = 1$ and $\mu p q = 1$, plus $\mu p^2 = 1$ when $p = q$), and Theorem 3 ($q = \mu p$).
