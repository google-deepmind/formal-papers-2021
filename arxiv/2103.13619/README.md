# Asymptotic Formula for Balanced Words (`arXiv:2103.13619`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shigeki Akiyama's paper *"Asymptotic formula for balanced words"*
(`BalancedWords4.tex`).

## Formalization Notes

Formalization notes for Shigeki Akiyama, *"Asymptotic formula for balanced words"* (`arXiv:2103.13619`; published in *Journal of Number Theory*, 2022, DOI `10.1016/j.jnt.2021.07.014`), referencing compiled lines in `BalancedWords4.tex`.

### 1. Non-strict slope inequality in Theorem 1 (`BalancedWords4.tex:81-95`, Section 1)

- **Source statement**: Theorem 1 (`BalancedWords4.tex:81-95`, Section 1) states
  $B(n, t, u) = 1 + \sum_{m=1}^n A(m, t, u)$ with the non-strict inequality $i / j \le t$ in the
  definition of $A(m, t, u)$.
- **Note**: In the definition of $B(n, t, u)$ (`[0, u) × [1 - t, 1]`), at $u = 0$ the intercept
  interval $[0, 0)$ is empty, so $B(n, t, 0) = 0$ whereas
  $1 + \sum_{m=1}^n A_{\mathrm{strict}}(m, t, 0) = 1$. For $u \in (0, 1]$, a reduced fraction
  $i / j = t$ with $0 \le i < j \le n$ and $\langle m i / j \rangle < u$ lies on the upper horizontal
  boundary $y = t$ of the parameter box $[0, u) \times [0, t]$ and does not create a new cell inside
  $[0, u) \times [0, t]$ at step $m$. Thus including $i / j = t$ overcounts $B(n, t, u)$ by $1$ at
  each $m \in \{j, \dots, n\}$ where $\langle m i / j \rangle < u$.
- **Lean counterexamples** (`BalancedCount.lean`):
  - `Papers.arxiv_2103_13619.balancedBoxCount_two_half_half_ne`: proves $B(2, 1/2, 1/2) = 3$
    whereas $1 + \sum_{m=1}^2 A(m, 1/2, 1/2) = 4$.
  - `Papers.arxiv_2103_13619.balancedBoxCount_one_zero_half_ne`: proves $B(1, 0, 1/2) = 1$
    whereas $1 + A(1, 0, 1/2) = 2$.
- **Amended statements** (`BalancedCount.lean`):
  - `Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_strict`: exact universal identity
    $B(n, t, u) = 1 + \sum_{m=1}^n A_{\mathrm{strict}}(m, t, u)$ replacing $i/j \le t$ with $i/j < t$,
    valid for all $n \ge 0$, $t \in [0, 1]$, and $u \in (0, 1]$.
  - `Papers.arxiv_2103_13619.balancedBoxCount_eq_one_add_sum_of_not_farey`: exact equality with
    non-strict $A(m, t, u)$ whenever $t$ avoids Farey fractions of denominator $\le n$.
  - `Papers.arxiv_2103_13619.abs_balancedBoxCount_sub_one_add_sum_le`: unconditional uniform
    bound $|B(n, t, u) - (1 + \sum_{m=1}^n A(m, t, u))| \le n$ for all $t \in [0, 1]$ and
    $u \in (0, 1]$.

### 2. Slope and 1-based indexing in the partition map $\psi$ (Section 2, `BalancedWords4.tex:195`)

- **Source statement**: Section 2 (`BalancedWords4.tex:195`) writes the partition map as
  $\psi : (\rho, \alpha) \mapsto (s_n(1 - \alpha, \rho))_{n=1}^m$, while line 203 cuts $X = [0, 1) \times [0, 1]$
  by $x = n y - \ell$ for $n \in \{1, \dots, m\}$, line 208 sets $y = 1 - \alpha$, and line 219 writes
  the $0$-indexed rotation coding $(\chi_{[1-\alpha, 1)}(R^{i-1}(x)))_{i=1}^m = (s_{i-1}(\alpha, \rho))_{i=1}^m$.
- **Note**: In the literal formula $(s_n(1 - \alpha, \rho))_{n=1}^m$ of line 195, replacing
  $\alpha$ with $1 - \alpha$ and starting at $n = 1$ rather than $n = 0$ shifts the cylinder cells
  and disagrees with line 203, line 219, and Example 5 (`BalancedWords4.tex:290-303`,
  $B(8, 0.7, 0.59) = 50$).
- **Lean counterexample** (`BalancedCount.lean`):
  - `Papers.arxiv_2103_13619.balancedBoxCount_shifted_example_ne`: evaluates the literal map
    $(\rho, \alpha) \mapsto (s_k(1 - \alpha, \rho))_{k=1}^4$ on $[0, 59/100) \times [1 - 7/10, 1]$
    and proves it produces $13$ balanced words, whereas $B(4, 7/10, 59/100) = 12$.
- **Amended formulation** (`MechanicalWords.lean`, `BalancedCount.lean`):
  - Using the 0-indexed map $(\rho, \alpha) \mapsto (s_k(\alpha, \rho))_{k=0}^{m-1}$
    (`lowerMechWord m α ρ` at $p = (\rho, \alpha)$, equivalently `lowerMechWord m (1 - y) x`) matches
    the rotation coding of line 219, the cell inequalities of line 203 (`lowerMechWord_eq_iff_cell`),
    and the values in Example 5 (`BalancedWords4.tex:290-303`:
    `coprimeFracSum_example`, `balancedBoxCount_example`).

### 3. Strict $0 \le c < \ell$ condition in Yasutomi's set $P(m)$ (Section 2, `BalancedWords4.tex:253-256`)

- **Source statement**: Section 2 (`BalancedWords4.tex:253-256`) defines the intersection-coordinate
  set $P(m)$ with $0 \le b, \ell < m$ and $0 \le c < \ell$.
- **Note**: The case $\ell = 0$ corresponds to intersections of $x = m y - b$ with the $y$-axis
  $x = 0$ ($x = 0 \cdot y - 0$), i.e. Farey fractions $b / m$ of denominator dividing $m$. No integer
  $c$ satisfies $0 \le c < 0$, so $P(m)$ with $c < \ell$ omits every fraction of exact denominator $m$
  present in $Q(m)$ (`BalancedWords4.tex:258-261`).
- **Lean counterexample** (`BalancedCount.lean`):
  - `Papers.arxiv_2103_13619.yasutomiP_strict_c_omits_half`: proves $1/2 \in Q(2)$ for
    $(m, t, u) = (2, 1, 1)$, whereas no natural numbers $b < 2$, $\ell < 2$, $c < \ell$ satisfy
    $(b - c) / (2 - \ell) = 1/2$.
- **Amended statements** (`BalancedCount.lean`):
  - `Papers.arxiv_2103_13619.yasutomiP_eq_yasutomiQ` and
    `Papers.arxiv_2103_13619.yasutomiPStrict_eq_yasutomiQStrict`: relaxing $0 \le c < \ell$ to
    $0 \le c \le \ell$ includes the $y$-axis intersections ($\ell = 0, c = 0$) and yields
    $P(m) = Q(m)$.

### 4. $O(n^2 (\log n)^{15/2})$ remainder in Corollary 3 for general Jordan measurable regions (Section 1, `BalancedWords4.tex:144-153`)

- **Source statement**: Corollary 3 (`BalancedWords4.tex:145-149`, Section 1) states that for any
  Jordan measurable region $W$ in the unit square,
  $\mathrm{Card}\{x \in \mathcal{B}(n) \mid (\rho, \alpha) \in W\} = \frac{\mathrm{Area}(W)}{\pi^2} n^3 + O(n^2 (\log n)^{15/2})$.
- **Note**: Approximating a general Jordan measurable set $W$ within $\varepsilon > 0$ by finite
  unions of rectangles incurs an $\varepsilon$-dependent number of rectangles and boundary segments, so
  their implied $O$-constants grow as $\varepsilon \to 0$. Consequently, the uniform $O(n^2 (\log n)^{15/2})$
  error bound holds for finite unions of rectangles, whereas general Jordan measurable regions admit
  only the $o(n^3)$ asymptotic and can exceed any fixed $C n^2 (\log n)^{15/2}$ bound.
- **Lean counterexample** (`RegionErrata.lean`):
  - `Papers.arxiv_2103_13619.exists_compact_jordan_not_isBigO`: constructs a compact, countable,
    Jordan measurable subset $W \subseteq [0, 1) \times [0, 1]$ with Lebesgue measure $0$ whose
    counting error `#(balancedWordsInRegion n W) - (volume W).toReal / π^2 * n^3` is not
    $O(n^2 (\log n)^{15/2})$.
- **Amended statements** (`RegionAsymptotics.lean`, `JordanRegions.lean`):
  - `Papers.arxiv_2103_13619.card_balancedWordsInRegion_biUnion_rect_sub_isBigO`: establishes the
    $O(n^2 (\log n)^{15/2})$ remainder for every finite union of axis-aligned rectangles in
    $[0, 1) \times [0, 1]$.
  - `Papers.arxiv_2103_13619.card_balancedWordsInRegion_jordan_isLittleO`: establishes the general
    Jordan measurable asymptotic $\#(\text{balancedWordsInRegion } n\ W) = \frac{\mathrm{Area}(W)}{\pi^2} n^3 + o(n^3)$.

### 5. Large-sieve spacing sum indices and missing diagonal term (Section 5, `BalancedWords4.tex:774-776`)

- **Source statement**: In the proof of Theorem 2 (`BalancedWords4.tex:768-777`, Section 5),
  for the multiset $\{m/b \mid K < m \le 2K,\ N < b \le 2N\}$ with $|m/b| \le 2K/N$,
  line 774 writes $\sum_{|m/b_1 - m/b_2| < 1/(4LM)} 1$ (repeating $m$ instead of independent indices
  $m_1, m_2 \in (K, 2K]$) and line 776 bounds this spacing sum by $\ll K N (N^2 / (4 L M K) + 1)$,
  producing only the factor $\log \min(L, M)$ on line 777.
- **Note**: In the actual double large-sieve spacing sum over pairs
  $(m_1, b_1), (m_2, b_2) \in (K, 2K] \times (N, 2N]$ satisfying
  $|m_1/b_1 - m_2/b_2| < 1/(4 L M)$ (`line776SpacingSum`), equal-ratio pairs $m_1 / b_1 = m_2 / b_2$
  contribute $\gg \sum_{K < m_1 \le 2K,\, N < b_1 \le 2N} \gcd(m_1, b_1) \asymp K N \log(2 \min(K, N))$
  independently of $L M$. For $K = L = M = N$, the spacing sum grows at least on the order of
  $N^2 \log N$, exceeding $O(N^2 (N^2 / (4 N^3) + 1)) = O(N^2)$.
- **Lean counterexample** (`RegionErrata.lean`):
  - `Papers.arxiv_2103_13619.not_isBigO_line776_spacing_sum`: proves that
    `line776SpacingSum N N N N` grows at least as $c N^2 \log N$ as $N \to \infty$ and therefore is
    not $O(N^2 (N^2 / (4 N^3) + 1))$.
- **Amended statement** (`RegionErrata.lean`):
  - `Papers.arxiv_2103_13619.exists_line776SpacingSum_le`: proves that there exists an explicit
    constant $C > 0$ (witnessed by $C = 19$) such that
    `line776SpacingSum K L M N ≤ C * (K N log(2 min(K, N)) + K N (N^2 / (L M) + 1))` for all
    integers $K, L, M, N \ge 1$. (The main box asymptotic in Theorem 2 is proved independently in
    `CumulativeExpSum.lean` via Möbius inversion, geometric summation, and Vinogradov window
    sandwiching, yielding the sharper $O(n^2 (\log n)^3)$ bound.)

## Source & Attribution

- **Title**: *Asymptotic formula for balanced words*
- **Author(s)**: Shigeki Akiyama
- **Copyright**: Copyright © 2022 Shigeki Akiyama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.13619 (`arXiv:2103.13619v1`); DOI: https://doi.org/10.1016/j.jnt.2021.07.014; Journal of Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems in [`Papers/arxiv_2103_13619/`](Papers/arxiv_2103_13619/) live strictly
inside `namespace Papers.arxiv_2103_13619` and are proved under standard Lean axioms.

Scope notes relative to `BalancedWords4.tex`:

- **Sturmian and mechanical words** (Section 1, `BalancedWords4.tex:39-65`): formalized in full,
  including balancedness of finite/infinite words, lower and upper mechanical sequences, rotation
  coding, simultaneous mechanical realization of finite balanced words, and the Morse–Hedlund
  characterizations of Sturmian words.
- **Exact counting formula & Yasutomi dissection** (Eq. (1), Theorem 1 at
  `BalancedWords4.tex:81-95`, Section 2, Example 5 at `BalancedWords4.tex:290-303`): formalized in
  full, repairing the boundary inequality ($i/j < t$ rather than $i/j \le t$), the 0-indexed
  rotation coding map, and the $y$-axis inequality $0 \le c \le \ell$ in $P(m) = Q(m)$ (see
  `## Formalization Notes`).
- **Theorem 2 (`BalancedWords4.tex:106-121`, Eq. (2) at `BalancedWords4.tex:116-119`), Corollary 3
  (`BalancedWords4.tex:145-149`), Corollary 4 (`BalancedWords4.tex:179-187`, Eq. (3) at
  `BalancedWords4.tex:182-185`), and Remark 10 (`BalancedWords4.tex:832-840`)** (Sections 1, 3, 4, 5):
  - `balancedBoxCount_one_one` / `(balancedWords n).card` asymptotic
    `((n^3 + 3n^2)/π^2 + O(n^2 exp(-c (log n)^{3/5} (log log n)^{-1/5})))` is proved via
    Korobov–Vinogradov reciprocal zeta bounds, Cesàro totient Mellin inversion, and contour
    shifting (`ZetaTotient`, `ZetaTotientAsymptotics`, `MainBoxAsymptotics`).
  - Corollary 4 (`RiemannHypothesis` equivalence for the $O(n^{3/2 + \varepsilon})$ remainder) is
    proved in `ZetaTotientRH` and `MainBoxAsymptotics`.
  - Uniform $B(n, t, 1) = t n^3 / \pi^2 + O(n^2)$ is proved via the Prime Number Theorem bound on
    $M(x)$ and Niederreiter's uniform estimate (`MoebiusPNT`, `NiederreiterFarey`,
    `MainBoxAsymptotics`).
  - Uniform $B(n, t, u) = (t u / \pi^2) n^3 + O(n^2 (\log n)^3)$ (and hence $O(n^2 (\log n)^{15/2})$)
    is proved via Möbius inversion, geometric summation, and Vinogradov window sandwiching
    (`CumulativeExpSum`, `RegionAsymptotics`), bypassing the Section 5 spacing-sum discrepancy on
    lines 774–776 (whose counterexample and repaired upper bound are proved in `RegionErrata`).
  - Rectangle and finite-union asymptotics satisfy the $O(n^2 (\log n)^{15/2})$ remainder
    (`RegionAsymptotics`), while general Jordan measurable subsets $W \subseteq [0, 1) \times [0, 1]$
    satisfy the sharp $o(n^3)$ asymptotic (`JordanRegions`), alongside a compact Jordan measurable
    area-zero counterexample refuting the $O(n^2 (\log n)^{15/2})$ remainder claim in Corollary 3
    (`RegionErrata`).
  - Remark 10 (`BalancedWords4.tex:832-840`): $A(m, t, u) = 3 t u m^2 / \pi^2 + O(m^{3/2} (\log m)^{9/2})$
    is proved directly from the paper's Dirichlet sine-integral separation (`DirichletGcd`) and
    Bombieri–Iwaniec double large sieve (`VinogradovLargeSieve`) in `RemarkAAsymptotic`.
- **External literature remarks cited without proof in the source**:
  - Section 1 (`BalancedWords4.tex:162-170`) mentions classical Riemann Hypothesis equivalences for
    Farey exponential sums and Franel's $L^2$-discrepancy integral (Franel 1924, Fujii 2005); these
    are background references outside Corollary 4 (`BalancedWords4.tex:179-187`).
  - Section 3 (`BalancedWords4.tex:517-547`) cites Fujii (2007, Theorems 1 and 2) on Hecke's
    Dirichlet series $Z_t(s) = \sum_{b=1}^\infty (\{bt\} - 1/2) b^{-s}$ for almost all $t$ and
    algebraic $t$. Here `heckeFractZeta`, its half-plane convergence on $\mathrm{Re}(s) > 1$,
    integer-shift periodicity, evaluation $Z_0(s) = -\frac{1}{2}\zeta(s)$, and the conditional
    second-main-term implication (`balancedBoxCount_one_sub_isLittleO_of_moebiusFractCumul`) are
    formalized; Fujii's external analytic-continuation proof for $Z_t(s)$ is not formalized.

## Statement Correspondence

| Source Statement | `BalancedWords4.tex` Span | Primary Lean Declarations (`Papers.arxiv_2103_13619.*`) |
|:--- |:--- |:--- |
| Eq. (1) | `BalancedWords4.tex:68-71` | `balancedBoxCount_one_one`, `card_balancedWords` |
| Theorem 1 | `BalancedWords4.tex:81-95` | `balancedBoxCount_eq_one_add_sum_strict`, `balancedBoxCount_eq_one_add_sum_of_not_farey`, `abs_balancedBoxCount_sub_one_add_sum_le`, `balancedBoxCount_two_half_half_ne`, `balancedBoxCount_one_zero_half_ne` |
| Theorem 2 (part 1) | `BalancedWords4.tex:106-110` | `exists_abs_balancedBoxCount_sub_le`, `exists_abs_balancedBoxCount_sub_le_rpow`, `balancedBoxCount_sub_isBigO` |
| Theorem 2 (part 2) | `BalancedWords4.tex:111-114` | `exists_balancedBoxCount_one_one_sub_isBigO`, `exists_card_balancedWords_sub_isBigO` |
| Theorem 2 (part 3 / Eq. (2)) | `BalancedWords4.tex:115-119` | `exists_abs_balancedBoxCount_one_sub_le`, `balancedBoxCount_one_sub_isBigO` |
| Corollary 3 | `BalancedWords4.tex:145-149` | `card_balancedWordsInRegion_biUnion_rect_sub_isBigO`, `card_balancedWordsInRegion_jordan_isLittleO`, `exists_compact_jordan_not_isBigO` |
| Corollary 4 (Eq. (3)) | `BalancedWords4.tex:179-187` | `balancedBoxCount_one_one_error_iff_riemannHypothesis`, `card_balancedWords_error_iff_riemannHypothesis`, `totientCesaroSum_error_iff_riemannHypothesis`, `totientTriangleSum_error_iff_riemannHypothesis` |
| Example 5 | `BalancedWords4.tex:290-303` | `coprimeFracSum_example`, `balancedBoxCount_example` |
| Lemma 6 | `BalancedWords4.tex:309-315` | `exists_totientCesaroSum_sub_le`, `exists_totientCesaroSum_sub_isBigO`, `exists_totientTriangleSum_sub_isBigO` |
| Lemma 7 | `BalancedWords4.tex:591-600` | `norm_sum_mul_stdExp_le_largeSieve` |
| Lemma 8 | `BalancedWords4.tex:603-619` | `norm_dirichletSepIntegral_sub_step_le`, `norm_dirichletSepIntegral_sub_step_le_of_ne` |
| Lemma 9 | `BalancedWords4.tex:628-633` | `abs_sum_Ioc_gcd_sub_le`, `exists_abs_sum_Ioc_gcd_sub_le` |
| Remark 10 | `BalancedWords4.tex:832-840` | `exists_abs_coprimeFracSum_sub_le`, `coprimeFracSum_sub_isBigO` |

## Module Inventory

| Module | Source Section (`BalancedWords4.tex`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`MechanicalWords.lean`](Papers/arxiv_2103_13619/MechanicalWords.lean) | §1 (L39–65), §2 (L207–225) | `IsBalancedWord`, `IsSturmianNatWord`, `lowerMechSeq`, `upperMechSeq`, `lowerMechWord`, `exists_mech_eq_of_isBalancedWord` |
| [`SturmianAperiodic.lean`](Papers/arxiv_2103_13619/SturmianAperiodic.lean) | §1 (L46–58) | `not_isEventuallyPeriodic_of_isSturmian`, `complexity_le_of_lowerMechSeq`, `exists_irrational_mech_of_balanced_aperiodic` |
| [`SturmianUnbalanced.lean`](Papers/arxiv_2103_13619/SturmianUnbalanced.lean) | §1 (L46–58) | `minimal_unbalanced_pair`, `central_prefix_count_eq_div`, `no_crossover_false_aux` |
| [`SturmianMorseHedlund.lean`](Papers/arxiv_2103_13619/SturmianMorseHedlund.lean) | §1 (L46–58) | `isSturmianNatWord_iff_isBalancedNatWord_and_not_isEventuallyPeriodicOneSided`, `isSturmianNatWord_iff_exists_irrational_mech` |
| [`TotientFareyCounting.lean`](Papers/arxiv_2103_13619/TotientFareyCounting.lean) | §1 (L156–161), §3 (L366–383, L422–475) | `totientSummatory`, `exists_abs_totientSummatory_sub_le`, `coprimeFracSum`, `moebiusFractSingle`, `moebiusFractCumul`, `moebiusSum` |
| [`BalancedCount.lean`](Papers/arxiv_2103_13619/BalancedCount.lean) | §1 (Eq. (1), Theorem 1), §2 (Eq. (4), Example 5) | `balancedWordsInRegion`, `balancedBoxCount`, `yasutomiP_eq_yasutomiQ`, `balancedBoxCount_eq_one_add_sum_strict`, `card_balancedWords`, `balancedBoxCount_example`, boundary/indexing formalization notes counterexamples |
| [`MoebiusPNT.lean`](Papers/arxiv_2103_13619/MoebiusPNT.lean) | §3 (L463–475) | `moebiusCesaro`, `invZeta`, `exists_vinogradov_invZeta_log_bound`, `moebiusCesaro_eq_vertical_integral` |
| [`NiederreiterFarey.lean`](Papers/arxiv_2103_13619/NiederreiterFarey.lean) | §1 (L173), §3 (Eq. (11), Eq. (12), L463–515) | `exists_abs_moebiusSum_le`, `exists_abs_moebiusFractSingle_le`, `exists_abs_moebiusFractCumul_le`, `exists_abs_coprimeFracSum_one_sub_le` |
| [`ZetaTotient.lean`](Papers/arxiv_2103_13619/ZetaTotient.lean) | §3 (Eq. (6), Lemma 6 proof, L309–363) | `totientCesaroSum`, `totientTriangleSum`, `exists_korobov_vinogradov_riemannZeta_inv_bound`, `LSeries_totient_eq_div_riemannZeta`, `totientCesaroSum_eq_vertical_integral` |
| [`ZetaTotientAsymptotics.lean`](Papers/arxiv_2103_13619/ZetaTotientAsymptotics.lean) | §3 (Lemma 6, Eq. (7), L309–387) | `exists_totientCesaroSum_sub_le`, `exists_totientCesaroSum_sub_isBigO`, `exists_totientTriangleSum_sub_isBigO` |
| [`ZetaTotientRH.lean`](Papers/arxiv_2103_13619/ZetaTotientRH.lean) | §1 (Corollary 4, Eq. (3)), §3 (L389–403) | `totientCesaroSum_error_iff_riemannHypothesis`, `totientTriangleSum_error_iff_riemannHypothesis` |
| [`DirichletGcd.lean`](Papers/arxiv_2103_13619/DirichletGcd.lean) | §4 (Lemma 8, Lemma 9, L603–646) | `dirichletStep`, `norm_dirichletSepIntegral_sub_step_le`, `abs_sum_Ioc_gcd_sub_le`, `card_Ico_linear_eq_le_gcd` |
| [`VinogradovLargeSieve.lean`](Papers/arxiv_2103_13619/VinogradovLargeSieve.lean) | §4 (Eq. (15), Eq. (16), Lemma 7, L568–600) | `torusIntervalDist`, `vinogradovWindow`, `norm_vinogradovCoeff_le`, `norm_sum_mul_stdExp_le_largeSieve` |
| [`RemarkAAsymptotic.lean`](Papers/arxiv_2103_13619/RemarkAAsymptotic.lean) | §5 (Remark 10, L832–840) | `exists_abs_coprimeFracSum_sub_le`, `coprimeFracSum_sub_isBigO` |
| [`CumulativeExpSum.lean`](Papers/arxiv_2103_13619/CumulativeExpSum.lean) | §1 (Theorem 2), §3 (Eq. (13)), §5 (L650–831) | `exists_abs_one_add_sum_coprimeFracSum_sub_le`, `exists_abs_one_add_sum_coprimeFracSum_sub_le_rpow`, `one_add_sum_coprimeFracSum_sub_isBigO` |
| [`RegionAsymptotics.lean`](Papers/arxiv_2103_13619/RegionAsymptotics.lean) | §1 (Theorem 2, Corollary 3, L106–153) | `exists_abs_balancedBoxCount_sub_le`, `balancedBoxCount_sub_isBigO`, `convex_balancedCell`, `card_balancedWordsInRegion_biUnion_rect_sub_isBigO` |
| [`JordanRegions.lean`](Papers/arxiv_2103_13619/JordanRegions.lean) | §1 (Corollary 3, L144–153) | `IsJordanMeasurable`, `card_balancedWordsInRegion_jordan_isLittleO` |
| [`MainBoxAsymptotics.lean`](Papers/arxiv_2103_13619/MainBoxAsymptotics.lean) | §1 (Theorem 2, Eq. (2), Corollary 4, Eq. (3)), §3 | `exists_balancedBoxCount_one_one_sub_isBigO`, `exists_abs_balancedBoxCount_one_sub_le`, `balancedBoxCount_one_one_error_iff_riemannHypothesis`, `balancedBoxCount_one_sub_isLittleO_of_moebiusFractCumul`, `heckeFractZeta` |
| [`RegionErrata.lean`](Papers/arxiv_2103_13619/RegionErrata.lean) | §1 (Corollary 3, L144–153), §5 (L774–776) | `exists_compact_jordan_not_isBigO`, `line776SpacingSum`, `not_isBigO_line776_spacing_sum`, `exists_line776SpacingSum_le` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2103_13619'
```
