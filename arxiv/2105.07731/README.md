# Connectivity of 1d Random Geometric Graphs (`arXiv:2105.07731v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), of *Connectivity of 1d random geometric graphs* by Alexander P.
Kartun-Giles, Kostas Koufos, and Nicolas Privault (`arXiv:2105.07731v2`).

## Formalization Notes

The notes below record four minor statement discrepancies observed while formalizing *Connectivity of 1d
random geometric graphs* by Alexander P. Kartun-Giles, Kostas Koufos, and Nicolas Privault
(`arXiv:2105.07731v2`, `1d.tex`), together with the corresponding
Lean counterexamples on the paper's canonical carriers and the sharp amended statements proved in
`namespace Papers.arxiv_2105_07731`.

---

### 1. Boundary Cases $k = 1$ and $k = 2$: Strict Edge Threshold and Intensity Factor $\lambda$

- **Source location**: `arXiv:2105.07731v2`, `1d.tex` lines 231, 553, and 623 (Section 2.2
  and the proofs of Theorems 1 and 2).
- **Note**:
  1. In lines 229 and 305, the edge set of the one-dimensional hard random geometric graph is
     defined using the strict Euclidean distance threshold
     $E := \{\{x, y\} \in V^2 : |x - y| < r_0\}$. In lines 231, 553, and 623, the one-hop count
     between $0$ and $1$ is written $\sigma_1 = \mathbf{1}_{\{r_0 \ge 1\}}$; at the boundary value
     $r_0 = 1$, $|0 - 1| = 1$ is not strictly less than $r_0$, so no edge joins $0$ to $1$ and
     $\sigma_1 = 0 \ne 1$.
  2. In lines 229 and 545, the lens vertex counts satisfy
     $m_1, \dots, m_{k-1} \sim \mathrm{Poisson}(\lambda |L|)$ with $|L| = k r_0 - 1$, whereas lines
     231, 553, and 623 write $\sigma_2 \sim \mathrm{Poisson}(2 r_0 - 1)$, omitting the point-process
     intensity $\lambda$ from the Poisson rate $\lambda (2 r_0 - 1)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2105_07731.oneHopCount_at_one` (`RandomGeometricGraph.lean`) and
    `Papers.arxiv_2105_07731.oneHopCount_discrepancy_at_one` (`MainTheorems.lean`): under
    `pppUnitInterval lam` at $r_0 = 1$, `kHopCount ω.pts 1 1 = 0` with probability $1$, whereas
    `if (1 : ℝ) ≤ 1 then 1 else 0` evaluates to $1$.
  - `Papers.arxiv_2105_07731.twoHopCount_missing_lambda_counterexample` (`MainTheorems.lean`):
    on `pppUnitInterval 2` ($\lambda = 2 > 0$) at $r_0 = 3 / 4 \in (1 / 2, 1)$,
    $\mathbb{P}(\sigma_2 = 0) = e^{-1}$, whereas $\mathrm{Poisson}(2 r_0 - 1) = \mathrm{Poisson}(1 / 2)$
    assigns $\{0\}$ probability $e^{-1/2} \ne e^{-1}$.
- **Amended statements**:
  - `Papers.arxiv_2105_07731.oneHopCount_eq`, `Papers.arxiv_2105_07731.prob_pppUnitInterval_oneHopCount`,
    and `Papers.arxiv_2105_07731.integral_pppUnitInterval_pow_oneHopCount`:
    $\sigma_1 = \mathbf{1}_{\{r_0 > 1\}}$.
  - `Papers.arxiv_2105_07731.hasLaw_twoHopCount`,
    `Papers.arxiv_2105_07731.prob_pppUnitInterval_twoHopCount_eq`, and
    `Papers.arxiv_2105_07731.integral_pppUnitInterval_pow_twoHopCount`: for $\lambda \ge 0$ and
    $1 / 2 < r_0 < 1$, $\sigma_2 \sim \mathrm{Poisson}(\lambda (2 r_0 - 1))$ with unconditional PGF
    $\mathbb{E}[q^{\sigma_2}] = \exp(\lambda (2 r_0 - 1) (q - 1))$.

---

### 2. Lower Bound $k \ge 3$ in Theorem 2 (Eq. (2.7))

- **Source location**: `arXiv:2105.07731v2`, `1d.tex` lines 242–250 (Section 2.2,
  Theorem 2, Eq. (2.7)).
- **Note**: Theorem 1 (Eq. (2.6)) assumes $k \ge 3$, whereas Theorem 2
  states "Let $k \ge 2$" for the general coefficient-extraction formula
  Eq. (2.7):
  $$\mathbb{E}\big[q^{\sigma_k}\big] = \frac{1}{\binom{m_1 + \cdots + m_{k-1}}{m_1, \dots, m_{k-1}}} [u^{m_{k-1}}] \sum_{\Pi \in \mathcal{P}(\mathcal{M}_{k-2})} \prod_{t=0}^{m_{k-2}} \frac{1}{(1 - u q^{S_t(\Pi)})^{1 + \sum_{l=1}^{k-3} \pi_{k-2,l}^\star(t)}}.$$
  At $k = 2$, the lattice $\mathcal{M}_{k-2} = \mathcal{M}_0$ and upper product index $m_{k-2} = m_0$
  are outside the indexing $m_1, \dots, m_{k-1}$. Moreover, conditioned on $m_1 \ge 1$ points in the
  single lens $L_1$ when $1 / 2 < r_0 < 1$, every point of $L_1$ connects to both $0$ and $1$, so
  $\sigma_2 = m_1$ identically and the conditional PGF is $q^{m_1}$ (with zero $q^0$ term). By
  contrast, because every restricted partition sequence begins at $S_0 = 0$, any evaluation of the
  $[u^{m_1}]$ negative-binomial product with $S_0 = 0$ includes the $t = 0$ factor $(1 - u)^{-(1 + c_0)}$,
  producing a strictly positive $q^0$ constant term and taking values $\ge 1 > q^{m_1}$ for all
  $q \in (0, 1)$. (In the proof of Theorem 2 on line 623, $1 \le k \le 2$ is handled separately
  before applying the partition generating function at $k \ge 3$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2105_07731.two_hop_pgf_formula_discrepancy` (`PathEnumeration.lean`) and
    `Papers.arxiv_2105_07731.cond_twoHopPGF_ne_coeffExtract_formula` (`MainTheorems.lean`): for
    any $\lambda > 0$, $1 / 2 < r_0 < 1$, $m_1 \ge 1$, $q \in (0, 1)$, $m_0 \in \mathbb{N}$, and
    $S, c : \mathbb{N} \to \mathbb{N}$ with $S_0 = 0$, the conditional two-hop PGF under
    `pppUnitInterval lam` given `lensCount 2 r₀ 0 ω = m₁` equals $q^{m_1}$ and is strictly less than
    (hence unequal to) the normalized $[u^{m_1}]$ product.
- **Amended statements**:
  - `Papers.arxiv_2105_07731.thm2_cond_kHopCount_pgf`,
    `Papers.arxiv_2105_07731.thm2_cond_kHopCount_pgf_expanded`, and
    `Papers.arxiv_2105_07731.thm2_uncond_kHopCount_pgf`: Theorem 2 holds sharply for all $k \ge 3$,
    while the $k = 2$ conditional and unconditional PGFs are given by `cond_twoHopCount_eq`
    ($q^{m_1}$) and `integral_pppUnitInterval_pow_twoHopCount` ($\exp(\lambda (2 r_0 - 1) (q - 1))$).

---

### 3. Unit Hypercells and Index Order in the Hypervolume Formula (Eq. (3.8))

- **Source location**: `arXiv:2105.07731v2`, `1d.tex` lines 398–400 (Section 3.2.2,
  Eq. (3.8)).
- **Note**: Given a lattice path $\Pi_{k-1} \in \mathcal{P}(\mathcal{M}_{k-1})$, Section
  3.2.2 defines $\pi_{u,v}(\Pi_{k-1})$ to be a sequence of $m_u$ integers each at most $m_v$
  (or equivalently, in the Ferrers convention used in Eqs. (3.9)–(3.14) and Section 3.4 where
  $\pi_{1,2}$ has $m_2$ parts bounded by $m_1$ and $S(\Pi_3) = (\sum_{i_1=1}^t \pi_{1,2}(i_1))_{t=0}^{m_2}$,
  $\pi_{u,v}(x_v)$ is the $x_v$-th part of $\pi_{u,v}$ for $0 \le x_v < m_v$, bounded by $m_u$).
  Equation (3.8) writes
  $$V(\Pi_{k-1}) := \#\{\mathrm{cell}_{u,v}(x_1, \dots, x_{k-1}) : x_v < \pi_{u,v}(x_u),\, 1 \le u < v \le k - 1\}.$$
  Counting $2$-dimensional projections $\mathrm{cell}_{u,v}(x)$ instead of $(k - 1)$-dimensional
  unit hypercubes $\mathrm{cell}(x_1, \dots, x_{k-1})$ collapses coordinates when $k \ge 4$, and
  writing $x_v < \pi_{u,v}(x_u)$ swaps the domain and bound dimensions when $m_u \ne m_v$: for
  instance, when $d = 2$ with $m = (1, 2)$ and $\Pi_2 = (e_1, e_2, e_2)$ (one step in direction $1$
  followed by two steps in direction $2$), both unit squares $[0, 1] \times [0, 1]$ and
  $[0, 1] \times [1, 2]$ lie beneath the path ($\pi_{1,2} = (1, 1)$, $V(\Pi_2) = 1 + 1 = 2$), whereas
  ranging over $0 \le x_1 < m_1 = 1$ and $0 \le x_2 < m_2 = 2$ with $x_2 < \pi_{1,2}(x_1) = 1$ yields
  only $1$ cell.
- **Lean counterexample**:
  - `Papers.arxiv_2105_07731.pathVolume_swapped_indices_counterexample` (`LatticePaths.lean`): on
    $d = 2$, $m = (1, 2)$, and $w = [0, 1, 1] \in \mathrm{boxLatticePaths}\,[1, 2]$, the true
    enclosed volume `pathVolume ![1, 2] [0, 1, 1]` and recursive partition sum `(restrictedPartSeq ![1, 2] [0, 1, 1]).getD 2 0`
    both equal $2$, whereas the swapped-index set $\{x \in [0, 1) \times [0, 2) : x_2 < \pi_{1,2}(x_1)\}$
    has cardinality $1 \ne 2$.
- **Amended statements**:
  - `Papers.arxiv_2105_07731.cellsUnderPath`, `Papers.arxiv_2105_07731.pathVolume`,
    `Papers.arxiv_2105_07731.pathVolume_eq_getD_restrictedPartSeq`, and
    `Papers.arxiv_2105_07731.pathVolume_eq_seqDot` (`LatticePaths.lean`), together with the
    geometric RGG path-bijection `Papers.arxiv_2105_07731.kHopCount_iUnion_range_eq_pathVolume`
    (`RandomGeometricGraph.lean`): counting $(k - 1)$-dimensional unit cells with
    $x_u < \pi_{u,v}(x_v)$ for all $1 \le u < v \le k - 1$ matches both the recursive restricted
    partition sequence Eqs. (3.9)–(3.14) and the exact $k$-hop path count $\sigma_k$.

---

### 4. Inner Summation Lower Limit When $0 \in S$ in the Restricted Partition Series (Eq. (3.20))

- **Source location**: `arXiv:2105.07731v2`, `1d.tex` lines 453–458 (Section 3.3,
  Eq. (3.20)).
- **Note**: For a finite set of nonnegative integers $S$, Eq. (3.20) writes
  $$\sum_{r=0}^\infty u^r \sum_{n=r}^{r \max(S)} p_S(n, r) q^n = \prod_{k \in S} \frac{1}{1 - u q^k}.$$
  When $S \subseteq \mathbb{N}^+$ (every allowed part is $\ge 1$), any sum of $r$ parts from $S$ is
  at least $r$, so $p_S(n, r) = 0$ for $n < r$. However, in the paper's immediately following
  application Eq. (3.22) ($S = \{0, 1, \dots, m_1\}$) and throughout Section 4.2 ($S_0(\Pi) = 0 \in S(\Pi)$),
  $0$ belongs to $S$, so partitions into $r$ parts from $S$ (allowing $0$ as a part) can have sum
  $0 \le n < r$, and the $[u^r]$ coefficient of $\prod_{k \in S} (1 - u q^k)^{-1}$ starts at $n = 0$
  rather than $n = r$.
- **Lean counterexample**:
  - `Papers.arxiv_2105_07731.counterexample_restricted_partition_lower_limit_with_zero`
    (`GeneratingSeries.lean`): for $S = \{0, 1\}$ and $r = 1$, $p_{\{0, 1\}}(0, 1) = 1$; over
    $\mathbb{Z}[q]$, $[u^1] \prod_{k \in \{0, 1\}} (1 - u q^k)^{-1} = 1 + q \in \mathbb{Z}[q]$
    whereas $\sum_{n = 1}^{1 \cdot \max\{0, 1\}} p_{\{0, 1\}}(n, 1) q^n = q \ne 1 + q$; and at the
    interior real value $q = 1 / 2 \in (0, 1)$, the $[u^1]$ coefficient equals $3 / 2$ whereas the
    $n = 1$ sum equals $1 / 2 \ne 3 / 2$.
- **Amended statements**:
  - `Papers.arxiv_2105_07731.coeffExtract_restricted_partition_series` and
    `Papers.arxiv_2105_07731.coeffExtract_restricted_partition_series_field`
    (`GeneratingSeries.lean`): for every finite $S \subseteq \mathbb{N}$ and every $r \in \mathbb{N}$,
    $[u^r] \prod_{k \in S} (1 - u q^k)^{-1} = \sum_{n = 0}^{r \cdot S.\max'} p_S(n, r) q^n$ (and
    when $0 \notin S$, $p_S(n, r) = 0$ for all $n < r$).

## Source & Attribution

- **Title**: *Connectivity of 1d random geometric graphs*
- **Author(s)**: Alexander P. Kartun-Giles, Kostas Koufos, Nicolas Privault
- **Copyright**: Copyright © 2021 Alexander P. Kartun-Giles, Kostas Koufos, Nicolas Privault (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07731 (`arXiv:2105.07731v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The preprint `arXiv:2105.07731v2` investigates the distribution and probability generating function
of the number $\sigma_k$ of $k$-hop paths connecting the boundary endpoints $0$ and $1$ in the
one-dimensional hard random geometric graph $G(V, E)$ on $V = \mathcal{P}_\lambda \cup \{0, 1\}$,
where $\mathcal{P}_\lambda \subset [0, 1]$ is a homogeneous Poisson point process of intensity
$\lambda \ge 0$ and edges join distinct vertices at Euclidean distance $|x - y| < r_0$. Under the
non-overlapping lens condition

$$\frac{1}{k} < r_0 < \frac{1}{k - 1},$$

any $k$-hop path from $0$ to $1$ visits one vertex in each disjoint open lens
$L_j = B(0, j r_0) \cap B(1, (k - j) r_0) = (1 - (k - j) r_0, j r_0)$ ($1 \le j \le k - 1$) of
common width $|L_j| = k r_0 - 1 > 0$. Conditioning on the per-lens point counts
$(m_1, \dots, m_{k-1})$, right-to-left affine normalization maps the spatial ordering of lens
points onto uniformly distributed $(k - 1)$-dimensional box lattice paths in
$\mathcal{M}_{k-1} = \{0, \dots, m_1\} \times \dots \times \{0, \dots, m_{k-1}\}$ so that $\sigma_k$
equals the discrete hypervolume $V(\Pi_{k-1})$ enclosed beneath the path.

All mathematical definitions, intermediate combinatorial and geometric identities, main theorems,
three-hop Gaussian $q$-binomial corollaries, and the worked $k = 4$ $[4 \times 4 \times 4]$ example
of `arXiv:2105.07731v2` are formalized inside `namespace Papers.arxiv_2105_07731` under standard
Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems
and zero unproved or open-conjecture hypotheses:

- Both **conditional-on-lens-counts** statements (using `ProbabilityTheory.cond` on the genuine
  homogeneous Poisson point process `pppUnitInterval lam` for $\lambda > 0$, matching the fixed-$m$
  expressions printed in Eqs. (2.6)–(2.9)) and **unconditional Poisson-mixture** `tsum` statements
  (integrating over $m_1, \dots, m_{k-1} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Poisson}(\lambda (k r_0 - 1))$
  for all $\lambda \ge 0$, with $|q| \le 1$ ensuring integrability of $q^{\sigma_k}$ for $k \ge 3$)
  are proved.
- As in Section 4.1.2 of the source paper, the overlapping-lens regime $r_0 \ge 1 / (k - 1)$ for
  $k \ge 2$ is outside the paper's scope (left by the authors to future work); Appendix A of the
  preprint consists of illustrative Monte Carlo Mathematica simulation code rather than additional
  theorems.
- Four minor statement discrepancies in `arXiv:2105.07731v2` ($k = 1, 2$ boundary parameters,
  the $k \ge 2$ vs. $k \ge 3$ lower bound in Theorem 2, swapped indices in Eq. (3.8), and the
  inner summation lower limit when $0 \in S$ in Eq. (3.20)) are documented with compiling Lean
  counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`1d.tex`, `arXiv:2105.07731v2`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2.1, §3.2, §3.4, §4.1.3 (Eqs. (2.1)–(2.4), (3.2)–(3.14), (3.23)–(3.30), (4.9)) | `LatticePaths.lean` | `hyperrectLattice`, `stepLatticePaths`, `boxLatticePaths`, `card_boxLatticePaths`, `faceProjection`, `ferrersSeq`, `partMult`, `seqDot`, `cellsUnderPath`, `pathVolume`, `restrictedPartSeq`, `pathVolume_eq_seqDot`, `card_filter_initProjection_faceProjection`, `examplePath4`, `degeneracy_examplePath4` |
| §3.3, §4.2 (Eqs. (3.15)–(3.22), (4.10)–(4.12)) | `GeneratingSeries.lean` | `coeffExtract`, `partitionCount`, `partsPartitionCount`, `restrictedPartitionCount`, `hasProd_euler_partition_series`, `coeffExtract_bivariate_parts_series`, `coeffExtract_restricted_partition_series`, `qBinom_eq_prod_div_prod`, `qBinom_eq_sum_restrictedPartitionCount`, `coeffExtract_prod_negBinom_field` |
| §2.2, §2.3, §4.1.3, §4.2 (Eqs. (2.6)–(2.9), (4.9)–(4.13)) | `PathEnumeration.lean` | `prefixCounts`, `partitionDegeneracy`, `card_boxLatticePaths_pathVolume_eq`, `kHopPMFFormula`, `uniform_boxLatticePaths_pmf_eq`, `kHopPGFFormula`, `kHopPGFFormula_eq_sum_kHopPMFFormula`, `uniform_boxLatticePaths_pgf_eq`, `kHopPMFFormula_three_eq_sum_filter`, `kHopPGFFormula_three_eq_qBinom`, `kHopPMFFormula_four_example_pos`, `two_hop_pgf_formula_discrepancy` |
| §2.2, §3.1, §4.1.1, §4.1.3 (Eqs. (2.5), (4.1)–(4.8)) | `RandomGeometricGraph.lean` | `rggVertexSet`, `rgg1d`, `kHopPaths`, `kHopCount`, `kHopCount_eq_zero_of_le`, `oneHopCount_eq`, `lens`, `lens_eq_Ioo`, `volume_real_lens`, `lens_lt_of_lt`, `kHopPathsEquivLensChains`, `twoHopCount_eq_ncard_lens`, `normLensCoord`, `lensSimplexCell`, `kHopCount_iUnion_range_eq_pathVolume`, `fixedLensSampleMeasure`, `prob_fixedLensSampleMeasure_kHopCount_eq`, `integral_fixedLensSampleMeasure_pow_kHopCount` |
| §2.2, §2.3, §3.1, §4.1, §4.2 (Eq. (3.1), Theorems 1 & 2, Corollaries 2.1 & 2.2) | `MainTheorems.lean` | `pppUnitInterval`, `prob_intervalCount_eq`, `indepFun_intervalCount_of_disjoint`, `hasLaw_lensCount`, `iIndepFun_lensCount`, `hasLaw_twoHopCount`, `cond_pppUnitInterval_kHopCount_eq_fixedLensSampleMeasure`, `thm1_cond_kHopCount_pmf`, `thm1_uncond_kHopCount_pmf`, `thm2_cond_kHopCount_pgf`, `thm2_uncond_kHopCount_pgf`, `cor1_cond_threeHop_pmf`, `cor1_uncond_threeHop_pmf`, `cor2_cond_threeHop_pgf`, `cor2_uncond_threeHop_pgf`, `nonvacuity_fourHop_benchmark` |
