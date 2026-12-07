# Formalization of *Pinnacle Set Properties* (`arXiv:2105.10388`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms of *Pinnacle set properties* by
Rachel Domagalski, Jinting Liang, Quinn Minnich, Bruce E. Sagan, Jamie Schmidt, and Alexander
Sietsema (`arXiv:2105.10388`, `main.tex`).

## Formalization Notes

The notes below record minor boundary, prefactor, and indexing discrepancies encountered while
formalizing `main.tex` (`arXiv:2105.10388`) in Lean 4 under standard
Lean axioms, together with compiling counterexamples on the intended carriers and the corresponding
repaired Lean declarations inside `namespace Papers.arxiv_2105_10388`.

---

### 1. Empty-product boundary cases at $d = 1, 2$ for $p_d(m)$ (`` and Theorem 3.3)

- **Source location**: `main.tex` (`arXiv:2105.10388`), Section 3
  (``), lines 917–934 (``, Lemma 3.2) and lines 958–963 (Theorem 3.3, first
  equality).
- **Note**:
  For $d \in \mathbb{P}$, lines 917–920 define
  $$p_d(m) = \frac{m - 2d + 1}{(d - 1)!} \prod_{i=2}^{d-1} (m - i)$$
  as a polynomial in $m$ of degree $d - 1$, Lemma 3.2 (``) states
  $\Delta p_d(m) = p_{d-1}(m)$ and $p_d(2d + 1) = C_d$, and Theorem 3.3 states that for
  $m, d \in \mathbb{P}$ with $m > 2d$ one has $\mathfrak{p}(m, d) = p_d(m)$.
  In the ballot formula $\frac{m - 2d + 1}{m - 1} \binom{m - 1}{d - 1}$, the denominator $m - 1$
  cancels the top factor of $\binom{m - 1}{d - 1}$ whenever $d \ge 2$, leaving
  $\prod_{i=2}^{d-1} (m - i)$. At $d = 1$, however, $\binom{m - 1}{0} = 1$ contains no $m - 1$
  factor, while the empty product $\prod_{i=2}^{0} (m - i)$ evaluates to $1$, so the displayed
  definition yields $p_1(m) = m - 1$ rather than the constant polynomial $1$ (while
  $p_2(m) = m - 3$). Consequently:
  - At $d = 1 \in \mathbb{P}$: $\deg p_1 = 1 \ne 0 = d - 1$.
  - At $d = 2 \in \mathbb{P}$: $\Delta p_2(m) = (m - 2) - (m - 3) = 1 \ne m - 1 = p_1(m)$ (for
    instance at $m = 3$, $1 \ne 2$), and at $d = 1$ the index $d - 1 = 0$ leaves $\mathbb{P}$.
  - At $d = 1 \in \mathbb{P}$: $p_1(2 \cdot 1 + 1) = p_1(3) = 2 \ne 1 = C_1$.
  - At $d = 1, m = 3 \in \mathbb{P}$ (satisfying $m = 3 > 2 = 2d$): $\mathfrak{p}(3, 1) = 1$
    (realized uniquely by $\{3\}$), whereas $p_1(3) = 2 \ne 1$.
  The second and third equalities of Theorem 3.3,
  $\mathfrak{p}(m, d) = \frac{m - 2d + 1}{m - 1}\binom{m - 1}{d - 1} = \#\mathcal{B}_{m - d, d - 1}$,
  hold unconditionally for all $m, d \in \mathbb{P}$ with $m > 2d$, including $d = 1$.
- **Compiling Lean counterexamples** (`PinnacleDiffPoly.lean` and `BallotNumbers.lean`):
  - `Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly_one_ne`
  - `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval_two_three_ne` and
    `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval_two_ne`
  - `Papers.arxiv_2105_10388.pinnacleDiffEval_one_three_ne_catalan`
  - `Papers.arxiv_2105_10388.pinnacleMaxCardCount_three_one_ne_pinnacleDiffEval`
- **Repaired Lean theorems** (`PinnacleDiffPoly.lean` and `BallotNumbers.lean`):
  - `Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly` (`2 ≤ d`)
  - `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval` (`3 ≤ d`)
  - `Papers.arxiv_2105_10388.pinnacleDiffEval_two_mul_add_one` (`2 ≤ d`)
  - `Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_pinnacleDiffEval` (`2 ≤ d` and `2 * d < m`),
    alongside the unconditional `1 ≤ d`, `2 * d < m` theorems
    `Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_choose_rat` and
    `Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_card_ballotSequences`.

---

### 2. Prefactor $2^{n - d - 1}$ and boundary-vale convention in Theorem 4.9 (``)

- **Source location**: `main.tex` (`arXiv:2105.10388`), Section 4
  (``), line 1351 (`\mathrm{Val}\,\pi`) and lines 1357–1367 (``, Theorem
  4.9, citing Diaz-Lopez, Harris, Huang, Insko, and Nilsen `[DLHHIN21]`).
- **Note**:
  - **Prefactor $2^{n - 2d - 1}$ vs $2^{n - d - 1}$**: Line 1361 writes
    $$p_S(n) = 2^{n - 2d - 1} \sum_{T \in \mathcal{V}_n(S)} \prod_{s \in S} \binom{N_{ST}(s)}{2}
      \prod_{t \in [n] - (S \uplus T)} N_{ST}(t).$$
    In `[DLHHIN21, Theorem 2.13]`, each of the $n - 2d - 1$ non-extrema $t \notin S \cup T$ has
    $2 N_{ST}(t)$ placement choices and each of the $d$ pinnacles $s \in S$ merges an ordered pair
    of active vale components in $2 \binom{N_{ST}(s)}{2} = N_{ST}(s)(N_{ST}(s) - 1)$ ways, giving
    overall prefactor $2^{n - d - 1}$ rather than $2^{n - 2d - 1}$. At $n = 3$ and $S = \{3\}$
    ($d = 1$, $S \in \mathcal{A}_3$), $\mathfrak{S}_3$ has $p_{\{3\}}(3) = 2$ permutations with
    pinnacle set $\{3\}$ (`132` and `231`), both having boundary-inclusive vale set $T = \{1, 2\}$
    ($N_{ST}(3) = 2$, $\binom{2}{2} = 1$, $[3] \setminus (S \cup T) = \emptyset$), so the displayed
    prefactor $2^{3 - 2 - 1} = 1$ evaluates to $1 \ne 2$.
  - **Boundary-inclusive vales**: Line 1351 writes
    $\mathrm{Val}\,\pi = \{\pi_i \mid \pi_{i-1} > \pi_i < \pi_{i+1}\}$ using `[DLHHIN21]`'s implicit
    boundary convention $\pi_0 = \pi_{n+1} = \infty$ (`Papers.arxiv_2105_10388.valeSet` in
    `PermStats.lean`). Under interior-only vales (`1 < i < n`), at $n = 3, S = \{3\}$ the interior
    vale set of `132` is $\emptyset$ so $\binom{N_{ST}(3)}{2} = \binom{0}{2} = 0$ (giving $0 \ne 2$
    in Theorem 4.9), and at $n = 3, S = \emptyset$ the permutations `123` (interior vale set
    $\emptyset$) and `213` (interior vale set $\{1\}$) realize $2 \ne 1$ interior vale sets
    (contradicting Theorem 4.10, ``).
- **Compiling Lean counterexamples** (`ValeExcess.lean`):
  - `Papers.arxiv_2105_10388.pinnaclePermCount_ne_paper_vale_formula_three`
  - `Papers.arxiv_2105_10388.interiorValeSets_counterexamples_three`
- **Repaired Lean theorems** (`ValeArchipelago.lean` and `ValeEnumeration.lean`):
  - `Papers.arxiv_2105_10388.pinnaclePermCount_eq_sum_admissibleValeSets` (in `ℕ`, prefactor
    `2 ^ (n - S.card - 1)`)
  - `Papers.arxiv_2105_10388.pinnaclePermCount_eq_sum_admissibleValeSets_rat` (in `ℚ` for all
    `1 ≤ n` and `IsAdmissiblePinnacleSet S`, prefactor `(2 : ℚ) ^ ((n : ℤ) - S.card - 1)`)
  - `Papers.arxiv_2105_10388.card_admissibleValeSets` (`` with boundary-inclusive
    `valeSet`).

---

### 3. Section 4 boundary conditions and higher-dale composition rank indexing

- **Source locations**: `main.tex` (`arXiv:2105.10388`), Section 4
  (``):
  - Lines 1074–1079 (``, Lemma 4.2): bijection between $\{\pi \in \mathfrak{S}_n \mid
    \mathrm{Pin}\,\pi = S\}$ and $\{[\pi] \in [\mathfrak{S}_{n+1}] \mid \mathrm{Pin}[\pi] =
    S \cup \{n + 1\}\}$.
  - Lines 1446–1453 (``, Lemma 4.11): $j \le n_0 + \dots + n_{r_j - 1}$ for all
    $j \in [d + 1]$ (with $d \in \mathbb{P}$ made explicit immediately afterwards in line 1458).
  - Lines 1492–1515 (Corollary 4.13): $\#\mathcal{O}(S) = \sum_{\alpha \in C'(d)} \delta_{2 \oplus
    \alpha} 2^o \prod_{i=0}^{d-2} (d + 1 - i - r_{d - 1 - i})$ for $\alpha = [\alpha_1, \dots,
    \alpha_{d-1}] \in C'(d)$.
  - Line 1014 vs lines 1043, 1241, 1343, 1375: Section 4 fixes the standing setup "$S = \{s_1 <
    \dots < s_d\}$ is an admissible pinnacle set for permutations in $\mathfrak{S}_n$"
    ($S \in \mathcal{A}_n$, i.e. admissible $S \subseteq [1, n]$).
- **Discrepancies at degenerate/unshifted specializations**:
  - In Lemma 4.2 (``), if $n + 1 \in S$ (outside $S \subseteq [1, n]$, e.g. $n = 1$ and
    $S = \{2\}$), $\{\pi \in \mathfrak{S}_1 \mid \mathrm{Pin}\,\pi = \{2\}\} = \emptyset$ whereas
    $S \cup \{2\} = \{2\}$ is realized by $[12] \in [\mathfrak{S}_2]$.
  - In Lemma 4.11 (``), at $d = 0$ ($S = \emptyset, n = 1$), $D_{[\tau]} = \emptyset$
    (`main.tex` lines 1097–1104) while $1 \in [0 + 1]$, so the unique cyclic ordering of $\emptyset$
    is admissible without having a dale rank $r_1$.
  - In Corollary 4.13 (lines 1507–1515), the factor $d + 1 - i - r_{d - 1 - i}$ carries over the
    dale value $r_j \in \{2, \dots, d\}$ of $B \subseteq D'$ from Theorem 4.12 (``,
    lines 1470–1476). Because $C'(d)$ is indexed as $\alpha = [\alpha_1, \dots, \alpha_{d-1}]$ from
    $1$ to $d - 1$, this dale value equals $r_{d + 1 - i}(2 \oplus \alpha) = r_{d - 1 - i}(\alpha)
    + 1$; substituting the unshifted $1$-based composition rank $r_{d - 1 - i}(\alpha)$ at
    $S = \{3, 5\}$ ($d = 2$, $\alpha = [1]$) evaluates to $4 \ne 2 = \#\mathcal{O}(\{3, 5\})$.
  - If $S$ is admissible in a larger symmetric group but $S \notin \mathcal{A}_n$ (e.g. $n = 1$ and
    $S = \{3\}$), $p_{\{3\}}(1) = 0$ whereas $s_1 = 3 > 2 = n + 1$ causes the dale and composition
    summations in Theorems 4.1 / 4.6 and Corollary 4.8 to evaluate to $1 / 2 \ne 0$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2105_10388.isEmpty_permPinnacle_equiv_cyclicPinnacle_two`
    (`CyclicFactorPlacement.lean`)
  - `Papers.arxiv_2105_10388.isAdmissibleCyclicOrdering_empty_dale_counterexample`
    (`AdmissibleOrderings.lean`)
  - `Papers.arxiv_2105_10388.card_admissibleOrderings_ne_unshifted_comp_sum_35`
    (`CompositionCounts.lean`)
  - `Papers.arxiv_2105_10388.pinnaclePermCount_ne_dale_sum_of_not_subset`
    (`CompositionCounts.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2105_10388.permPinnacleEquivCyclicPinnacle` (`n + 1 ∉ S`) and
    `Papers.arxiv_2105_10388.permPinnacleEquivCyclicPinnacle_of_mem`
    (`S ∈ admissiblePinnacleSets n`, `CyclicFactorPlacement.lean`)
  - `Papers.arxiv_2105_10388.isAdmissibleCyclicOrdering_iff` (`1 ≤ S.card`,
    `CyclicOrderingGap.lean`, with `S = ∅` covered by
    `Papers.arxiv_2105_10388.admissibleOrderings_empty`)
  - `Papers.arxiv_2105_10388.card_admissibleOrderings_eq_comp_sum` and
    `Papers.arxiv_2105_10388.card_admissibleOrderings_eq_comp_sum_shifted`
    (`CompositionCounts.lean`)
  - `Papers.arxiv_2105_10388.pinnaclePermCount_eq_dale_sum`,
    `Papers.arxiv_2105_10388.pinnaclePermCount_eq_comp_sum`, and
    `Papers.arxiv_2105_10388.card_admissibleValeSets` (`S ∈ admissiblePinnacleSets n`, matching
    Section 4's standing setup on line 1014).

## Source & Attribution

- **Title**: *Pinnacle set properties*
- **Author(s)**: Rachel Domagalski, Jinting Liang, Quinn Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema
- **Copyright**: Copyright © 2022 Rachel Domagalski, Jinting Liang, Quinn Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.10388 (`arXiv:2105.10388v1`); DOI: https://doi.org/10.1016/j.disc.2022.112882; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Library Prerequisites (`PaperLib`)

- `PaperLib/Combinatorics/Enumerative/Ballot.lean`: $(p, q)$-ballot sequences
  `Combinatorics.IsBallotSequence` and `Combinatorics.ballotSequences` on `List Bool`, the
  $1$-based `false`-position equivalence `Combinatorics.ballotSequencesEquivFalsePos`, Pascal
  last-step decomposition, Bertrand's ballot theorem over `ℕ` and `ℚ`
  (`Combinatorics.card_ballotSequences`, `Combinatorics.card_ballotSequences_rat`), and the
  $(d + 1, d)$ Catalan specialization (`Combinatorics.card_ballotSequences_succ_self`).

## Paper Module Map & Source Correspondence

All declarations in `Papers/arxiv_2105_10388/` reside in `namespace Papers.arxiv_2105_10388`:

| Module(s) | Contents & Key Declarations | Source Labels / Sections |
|:--- |:--- |:--- |
| `PermStats.lean`, `AdmissibleSets.lean`, `Defs.lean` | 1-based `peakSet`, `pinnacleSet`, `pinnacleWord`, boundary-inclusive `valeSet`, `IsAdmissiblePinnacleSet`, `isAdmissiblePinnacleSet_iff_of_pos`, `isAdmissiblePinnacleSet_iff`, `admissiblePinnacleSets`, `pinnacleMaxCardSets`, `pinnacleMaxCardCount`, `pinnaclePermCount`, `admissibleValeSets`, `admissibleOrderings`, `pinnacleBoundary`, `pinnacleGap`, Section 1 benchmarks (`18524376`, `{3, 5, 7}`) | Section 1 (``), Section 3, Section 4 |
| `PeakSets.lean`, `PeakPolynomial.lean` | Peak-set non-consecutive characterization `exists_perm_peakSet_iff`, Fibonacci count `card_admissiblePeakSets`, explicit `peakPoly S : Polynomial ℚ`, `card_perm_peakSet_eq_peakPoly`, `exists_peakPoly` | Section 1 (``) |
| `InterleavedPerms.lean`, `RightCanonicalPerms.lean`, `AdmissibleCount.lean` | `interleavedPerm`, `interleavedPerms`, `card_interleavedPerms`, `rightCanonicalPerm`, `rightCanonicalPerms`, `pinnacleSet_rightCanonicalPerm`, `card_rightCanonicalPerms`, `rightCanonicalPerms_eq_interleavedPerms`, `card_admissiblePinnacleSets`, `phiMap_eq_psiMap`, `n = 9` benchmarks | Section 1 (``), Section 2 (``, ``, ``, ``, ``) |
| `PinnacleDiffPoly.lean`, `BallotNumbers.lean` | `pinnacleDiffPoly`, `pinnacleDiffEval`, `fwdDiff_pinnacleDiffEval`, `pinnacleDiffEval_two_mul_add_one`, finite-difference proof of `pinnacleMaxCardCount_eq_pinnacleDiffEval`, `pinnacleMaxCardCount_eq_choose_rat`, `pinnacleMaxCardCount_eq_card_ballotSequences`, `ballotToPinnacleMaxCardEquiv` (`η`), `d = 1, 2` boundary counterexamples | Section 3 (``, ``, ``) |
| `CyclicPerm.lean`, `DaleRankSet.lean`, `CyclicDales.lean` | `CyclicPerm`, `CyclicPerm.equivPermInit`, `cyclicPinnacleSet`, `DaleSide`, `DaleElem`, `daleSubRank`, `daleCountGe`, `daleRankSet`, `card_cyclicPerm_daleRankSet_superset`, Figure 2 benchmark | Section 4 (``, ``) |
| `DaleCompositions.lean` | `daleWeakCompositions` (`C(d)`), `daleOrderCompositions` (`C'(d)`), `daleToComp`, `compRank`, `compCountGe`, `compOnes`, `prependTwo`, `card_daleToComp_fiber`, `card_daleHigherToComp_fiber` | Section 4 (compositions) |
| `CyclicFactorPlacement.lean`, `CyclicPlacement.lean`, `CyclicPlacementBlocks.lean`, `CyclicPlacementFiber.lean`, `FixedPinnacleCount.lean`, `SmallPinnacleCounts.lean` | `permPinnacleEquivCyclicPinnacle`, `permPinnacleEquivCyclicPinnacle_of_mem`, `CyclicPlacement`, `CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_eq_iff`, `card_placements_toCyclicPerm_eq`, `card_placements_fixed_order`, `pinnaclePermCount_eq_dale_sum_int`, `pinnaclePermCount_eq_dale_sum`, `pinnaclePermCount_empty`, `pinnaclePermCount_singleton`, `pinnaclePermCount_pair` | Section 4 (``, ``, ``, ``, ``, ``–``) |
| `ValeExcess.lean`, `ValeArchipelago.lean`, `ValeEnumeration.lean` | `valeExcess`, `catalanWeakCompositions` (`K(d)`), `pinnaclePermCount_eq_sum_admissibleValeSets`, `pinnaclePermCount_eq_sum_admissibleValeSets_rat`, `card_admissibleValeSets`, prefactor & interior-vale counterexamples | Section 4 (``, ``) |
| `CyclicOrderingGap.lean`, `AdmissibleOrderings.lean`, `CompositionCounts.lean` | `cyclicOrderingToWord`, `IsAdmissibleCyclicOrdering`, `isAdmissibleCyclicOrdering_iff`, `daleAdmIndicator`, `card_admissibleOrderings`, `pinnaclePermCount_eq_comp_sum`, `compAdmIndicator`, `card_admissibleOrderings_eq_comp_sum`, `card_admissibleOrderings_eq_comp_sum_shifted`, `joint_domain_benchmark_three_pinnacles` | Section 4 (``, ``, ``, Corollary 4.13) |
