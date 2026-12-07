# Formalization of `arxiv-2102.00443`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Toufik Mansour and Reza Rastegar's *Pattern occurrences in $k$-ary words revisited: a few new and
old observations* (`arXiv:2102.00443v5`, updated 2022-12-21; DOI `10.1016/j.jcta.2022.105596`). All
paper-level declarations live inside `namespace Papers.arxiv_2102_00443`, built on canonical
carriers from `Mathlib`, `TauCeti` (including `TauCeti.Probability.Kernel.Matrix.Basic`),
`PaperLib.Combinatorics.Words.PatternOccurrence`,
`PaperLib.Combinatorics.PermutationPattern.{TopStatistics,CatalanAvoidance,SchroderPatterns,CycleAvoidance,BursteinConjecture,Baxter,Simple}`,
`PaperLib.Combinatorics.Permutation.{GeneratingTree4132,Bona1342Wilf}`,
`PaperLib.LinearAlgebra.Matrix.TriangularPowers`, and
`PaperLib.Probability.MarkovProcess.IntertwiningDuality`.

All sound definitions, upstream lemmas, independent results, and sharp repaired theorems are proved
with zero `sorry`s. Five literal published statements in `main.tex`
(Theorem 1.1(b), Theorem 1.1(c), Eq. (13), the left inequality of Eq. (14) together with its
line-539 lower-bound consequence, and Eq. (16)) are false under the paper's standing hypotheses
and are formally refuted by public zero-`sorry` standard-Lean-axioms disproof theorems (see
[Formalization Notes](#formalization-notes)), with zero conditional `(hFalse : ...)` wrappers.

## Source & Attribution

- **Title**: *Pattern occurrences in k-ary words revisited: A few new and old observations*
- **Author(s)**: Toufik Mansour, Reza Rastegar
- **Copyright**: Copyright © 2022 Toufik Mansour, Reza Rastegar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00443v5 (`arXiv:2102.00443v5`); DOI: https://doi.org/10.1016/j.jcta.2022.105596; Journal of Combinatorial Theory, Series A
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Compiled TeX Source**: `main.tex`

## Formalization Notes

During formalization of `main.tex` (`arXiv:2102.00443v5`), we identified
statement discrepancies in Theorem 1.1(b), Theorem 1.1(c), Eqs. (13)–(14) (together with the
line-539 lower bound), and Eq. (16), each refuted under the paper's standing assumptions (`1 ≤ k`,
`2 ≤ v.length`, `v.toFinset.card < k`, with standing-hypothesis non-vacuity proved in
`Papers.arxiv_2102_00443.standing_hypotheses_nonempty`) by compiling zero-`sorry` Lean theorems
under standard Lean axioms together with sharp repaired theorems, plus minor typographical and
diagram details noted below.

Downstream results not formalized: None — the literal false statements of Theorem 1.1(b),
Theorem 1.1(c), Eqs. (13)–(14), `main.tex:539`, and Eq. (16) are omitted as positive claims (with
zero conditional wrappers) and replaced by their sharp repaired theorems; all other compiled
definitions, lemmas, theorems, corollaries, and section arguments in `main.tex` are proved
unconditionally.

### 1. Theorem 1.1(b) (`main.tex:186`) & Eqs. (13)–(14) (`main.tex:525`, `main.tex:535`, and `main.tex:539`) — Unachievable `r` and Occurrence-Subsequence Bounds

- **Source locations**: `main.tex` (`arXiv:2102.00443v5`), Theorem 1.1(b)
  (`main.tex:186`), Eq. (13) (`main.tex:525`), Eq. (14)
  (`main.tex:535`), and the unnumbered lower bound `f_0^v([k]^{n - r\ell}) \le f_r^v([k]^n)`
  at `main.tex:539`.
- **Mathematical analysis and counterexamples**:
  - Theorem 1.1(b) states $\lim_{n\to\infty} f_r^v([k]^n)^{1/n} = d - 1$ for every pattern $v$ of
    length $\ell \ge 2$ with $d$ distinct letters, every $k > d$, and every $r \in \mathbb{N}_0$,
    relying on Eq. (14)'s lower bound $f_0^v([k]^{n-s}) \le f_{r,s}^v([k]^n)$ for
    $\ell + r - 1 \le s \le r\ell$ and its `main.tex:539` consequence $f_0^v([k]^{n-r\ell}) \le f_r^v([k]^n)$.
    These fail when no word over $[k]$ achieves $r$ occurrences of $v$.
  - For the block pattern $v = 0^m 1^m$ ($m \ge 1$), every ordered letter pair $a < b$ contributes
    $0$, $1$, or at least $m + 1$ occurrences. At $m = 4$ ($v = 0^4 1^4$, $\ell = 8 \ge 2$, $d = 2$)
    and $k = 3 > 2$, no ternary word of any length has $r = 4$ occurrences of $v$, so
    $f_4^v([3]^n) = 0$ for all $n$, $\lim_{n\to\infty} f_4^v([3]^n)^{1/n} = 0 \neq 1 = d - 1$, and
    at $n = 32$ we have $f_0^v([3]^0) = 1 > 0 = f_4^v([3]^{32})$.
  - Even when $r$ is achievable and $n > \max(r\ell, \ell \binom{k}{d})$, Eq. (13) starts the sum
    at $s = \ell + r - 1$, omitting tighter overlaps: for $v = 01$ ($\ell = 2$, $d = 2$),
    $k = 3 > 2$, $r = 3$, $n = 7 > 6 = r\ell = \ell \binom{3}{2}$, the word $w = 0120000$ has $3$
    occurrences supported on $s = 3 < 4 = \ell + r - 1$, so the sum over $4 \le s \le 6$ is
    strictly smaller than $f_3^{01}([3]^7)$. Likewise, the left inequality of Eq. (14) fails at
    $v = 01$, $k = 3$, $r = 3$, $s = 6 = r\ell$, $n = 6$, where
    $f_{3,6}^{01}([3]^6) = 0 < 1 = f_0^{01}([3]^0)$ (and at $n = 7$, $f_{3,6}^{01}([3]^7) = 0 < 3 = f_0^{01}([3]^1)$).
- **Lean refutations and repaired theorems**:
  - Refutations: `Papers.arxiv_2102_00443.not_theorem_1_1_b` (instantiated via the block pattern
    `0^4 1^4` at `k = 3, r = 4` in `Papers.arxiv_2102_00443.theorem_1_1_b_counterexample`),
    `Papers.arxiv_2102_00443.not_sec3_avoid_le_exactOcc` (`ErrataWitnesses.lean`), and
    `Papers.arxiv_2102_00443.not_eq13` (`Papers.arxiv_2102_00443.eq13_counterexample`),
    `Papers.arxiv_2102_00443.not_eq14_left` (`Papers.arxiv_2102_00443.eq14_left_counterexample`),
    `eq14_left_large_n_counterexample` (`OccurrenceSubword.lean`).
  - Repaired theorems: `Papers.arxiv_2102_00443.tendsto_card_exactOccWords_rpow_iff`,
    `Papers.arxiv_2102_00443.tendsto_card_exactOccWords_rpow_iff_general`,
    `Papers.arxiv_2102_00443.tendsto_card_exactOccWords_rpow_of_count_eq_one`,
    `tendsto_card_exactOccWords_rpow_of_nodup`, `tendsto_card_exactOccWords_zero_rpow`
    (`GrowthRates.lean`), and the `0 ≤ s ≤ min n (r * ℓ)` decomposition and upper bound in
    `Papers.arxiv_2102_00443.card_exactOccWords_eq_sum_subwordLen`,
    `card_exactOccWords_eq_sum_subwordLen_min`,
    `Papers.arxiv_2102_00443.card_exactOccWordsWithSubwordLen_le`,
    `card_exactOccWords_le_sum_avoid` (`OccurrenceSubword.lean`).

### 2. Theorem 1.1(c) (`main.tex:187-188` & `main.tex:491`) — Polynomial-Exponential Form over `ℤ[X]` vs `ℚ[X]`

- **Source locations**: `main.tex` (`arXiv:2102.00443v5`), Theorem 1.1(c)
  (`main.tex:187-188`) and its proof remark at `main.tex:491`.
- **Mathematical analysis and counterexamples**:
  - Theorem 1.1(c) states $f_0^v([k]^n) = \sum_{i=0}^n a_{i,k,v}(n)(d-1)^i$ with
    $a_{i,k,v} \in \mathbb{Z}[n]$, appealing to the diagonal entries of $P_{v,k}$. In fact, a finite
    upper-triangular matrix with integer diagonal entries in $\{0, 1, \dots, d-1\}$ has entries of
    $(k P_{v,k})^n$ given for $n \ge |\mathcal{V}_k(v)|$ by $\sum_{j=1}^{d-1} p_j(n) j^n$ over
    $\mathbb{Q}[n]$ (not $\mathbb{Z}[n]$, and with a finite transient for $n < |\mathcal{V}_k(v)|$
    coming from zero diagonal entries).
  - Over $\mathbb{Z}[n]$ or $\mathbb{Q}[n]$, the stated formula fails at $d = 1$ ($v = 00$, $\ell = 2$,
    $k = 2 > 1$): $(d-1)^i = 0^i$ collapses the sum to $a_{0,2,00}(n)$, which vanishes for $n \ge 3$
    (since $f_0^{00}([2]^n) = 0$) and thus cannot equal $f_0^{00}([2]^1) = 2$.
  - Over $\mathbb{Z}[n]$, for $d = 3, 4$ ($k = 7 > d$), congruence modulo $d - 1$ forces
    $a_{0,7,v}(1) \equiv a_{0,7,v}(d) \pmod{d-1}$, contradicting
    $f_0^{012}([7]^1) = 7 \not\equiv 7^3 - \binom{7}{3} \pmod 2$ and
    $f_0^{0123}([7]^1) = 7 \not\equiv 7^4 - \binom{7}{4} \pmod 3$. Moreover, at $v = 01$, $k = 3$
    ($\ell = 2$, $d = 2 < 3$), even an eventual sum $\sum_{j=0}^{1} a_j(n) j^n$ fails over
    $\mathbb{Z}[n]$ because $f_0^{01}([3]^n) = \binom{n+2}{2} = \frac{1}{2}(n+2)(n+1) \notin \mathbb{Z}[n]$.
- **Lean refutations and repaired theorem**:
  - Refutations: `Papers.arxiv_2102_00443.not_theorem_1_1_c` (`ℤ[X]`),
    `Papers.arxiv_2102_00443.not_theorem_1_1_c_rat` (`ℚ[X]` at `d = 1`),
    `Papers.arxiv_2102_00443.theorem_1_1_c_counterexample_d1`, `theorem_1_1_c_counterexample_d1_int`,
    `Papers.arxiv_2102_00443.theorem_1_1_c_counterexample_d3`,
    `Papers.arxiv_2102_00443.theorem_1_1_c_counterexample_d4`, and
    `Papers.arxiv_2102_00443.theorem_1_1_c_intended_int_poly_counterexample` (`ErrataWitnesses.lean`).
  - Repaired theorem: `Papers.arxiv_2102_00443.exists_poly_exp_card_exactOccWords_zero_all` (`PolyExpFormulas.lean`),
    proving the exact `ℚ[X]` representation with explicit finite transient vanishing for
    `n ≥ (avoidStates v k).card`.

### 3. Eq. (16) (`main.tex:606`) — `r`-Independence, Coefficient Ring `ℚ[X]`, and Transient Terms

- **Source location**: `main.tex` (`arXiv:2102.00443v5`), Eq. (16)
  (`main.tex:606`).
- **Mathematical analysis and counterexamples**:
  - Eq. (16) writes $f_r^v(\mathcal{S}_n) = \sum_{i=0}^n (d-1)^i \sum_{k=1}^n (-1)^{n-k}\binom{n}{k} a_{i,k,v}(n)$
    with an $r$-independent right-hand side and no finite transient term, inheriting the issues in
    Theorem 1.1(c).
  - At $v = 01$ ($\ell = 2$, $d = 2$) and $n = 3$, $f_0^{01}(\mathcal{S}_3) = 1 \neq 2 = f_1^{01}(\mathcal{S}_3)$,
    refuting $r$-independence.
  - At $v = 00$ ($\ell = 2$, $d = 1$), the transient-free $\mathbb{Q}[X]$ sum over $1 \le j \le d-1$
    is empty and vanishes identically, whereas $f_0^{00}(\mathcal{S}_n) = n! \neq 0$ for every $n$.
- **Lean refutations and repaired theorem**:
  - Refutations: `Papers.arxiv_2102_00443.not_eq16`,
    `Papers.arxiv_2102_00443.eq16_r_independence_counterexample`, and
    `Papers.arxiv_2102_00443.eq16_transient_free_counterexample` (`ErrataWitnesses.lean`).
  - Repaired theorem: `Papers.arxiv_2102_00443.exists_poly_exp_card_exactOccPerm_zero` (`PolyExpFormulas.lean`),
    proving the exact inclusion-exclusion polynomial-exponential representation over `ℚ[X]` for
    $f_0^v(\mathcal{S}_n)$ ($1 \le n$) with explicit transient `t k n` vanishing whenever `k < d` or
    `(avoidStates v k).card ≤ n`.

### 4. Minor Typographical, Diagram, and Proof-Detail Notes Handled Directly

- **Section 1, Theorem 1.1(a) division at `d = 1` (`main.tex:185`, `main.tex:509`)**: the divided
  ratio $\frac{k - d + 1}{d - 1}$ in `main.tex:185` requires $d \ge 2$, whereas the pre-division
  binomial bound on `main.tex:509` holds for all $1 \le d \le k$ (and for $d = 1$ all counts vanish
  for $n > (\ell - 1)k$). We formalize the divided bound for `2 ≤ d < k`
  (`card_exactOccWords_zero_bounds_real`, `card_exactOccWords_zero_bounds_real_of_lt`), the
  non-divided bound for all `1 ≤ d ≤ k` (`card_exactOccWords_zero_bounds_nat`,
  `card_exactOccWords_zero_bounds_real_nondiv`), and `d = 1` vanishing
  (`card_exactOccWords_zero_eq_zero_of_toFinset_card_eq_one`) in `MarkovChain.lean`.
- **Section 1, Brändén–Mansour notation (`main.tex:205`)**: `main.tex:205` prints
  $f_0^v(\mathcal{S}_0^v)$ for $f_0^v(\mathcal{S}_n)$.
- **Section 1, Corollary 1.3 examples (`main.tex:228`, `main.tex:234`)**:
  - At `main.tex:228`, the quoted Burstein formula prints $\binom{2k - 2m}{k - m}$ instead of
    $\binom{2(k - 2 - m)}{k - 2 - m}$ (`burstein_line228_typo_witness` in `WordWilf123.lean`),
    while `card_exactOccWords_perm123_eq_perm132` proves $f_0^{123}([k]^n) = f_0^{132}([k]^n)$
    unconditionally for all $k, n$.
  - At `main.tex:234`, the text writes $v_1 = 1324$ and $v_2 = 2413$ while citing Bóna
    (1997, which treats $1342$); `1324` is a transposition slip for `1342`. We refute
    Wilf-equivalence of `1324` and `2413` in $S_6$ (`513 ≠ 512`,
    `perm1324_not_wilfEquiv_perm2413_witness` in `Perm1324Witness.lean`), prove Bóna's theorem
    $f_0^{1342}(\mathcal{S}_n) = f_0^{2413}(\mathcal{S}_n)$ for all `n`
    (`card_exactOccPerm_perm1342_eq_perm2413` in `Corollary13.lean` via
    `Equiv.Perm.card_avoidsPattern_perm1342_eq_perm2413` in `Bona1342Wilf.lean`), prove
    $f_0^{1342}([5]^6) = 14494 \neq 14493 = f_0^{2413}([5]^6)$ (`perm1342_not_wilfEquivWords_perm2413`),
    the general-pattern non-converse (`exists_wilfEquivPerm_not_wilfEquivWords`), and inversion
    Wilf-equivalence for `1342` and `1423` (`card_exactOccPerm_perm1342_eq_perm1423`) in
    `Corollary13.lean`.
- **Section 2, one-step extension (`main.tex:259`)**: the prose omits maximality of $A \subseteq \Phi_k(v)$,
  which is needed for deterministic transitions $\nu = \xi i$ and Section 3 Eqs. (11)–(12);
  formalized deterministically in `Defs.lean` (`patternStep`, `patternStepRel_iff_maximal_subset`).
- **Section 2, Figure 3 Hasse diagram (`main.tex:335-357`) and Algorithm 1 (`main.tex:367`)**:
  `card_avoidStates_fig3` verifies all 12 nodes $q_0 \dots q_8, q_{10} \dots q_{12}$ in $\mathcal{V}_4(132)$,
  `fig3_missing_edge_witness` (`Automaton.lean`) verifies the covering edge
  $q_4 = (1, 1, 1, 2) \to q_{11} = (1, 14, 14, 24)$ omitted from the TikZ edge path on `main.tex:348-357`,
  and Algorithm 1 (`main.tex:367`) takes the fixed ambient alphabet size `k` rather than the distinct
  letter count of `w` (`runAvoidanceAutomaton_eq_alg1`).
- **Section 2, Lemma 2.2 initial set and proof (`main.tex:413`, `main.tex:437-441`)**: `main.tex:413`
  identifies $v_1$ with its rank in the distinct letters of $v$ (`extendLetters_emptyState_eq` uses the
  exact rank in `v.toFinset`), and `card_extendLetters_ge` (`Automaton.lean`) proves the stated
  inequality $\# L_{v,k}(\xi) \ge k - d + 1$ directly via instance realization rather than the
  Case 2 coordinate-dropping projection (`main.tex:437-441`).
- **Section 3 & Section 4 typographical slips**: `main.tex:478` writes $\xi \in \mathcal{V}_k(\xi)$ for
  $\xi \in \mathcal{V}_k(v)$; `main.tex:497` writes $i \in \mathbb{N}$ for $i \in \mathbb{N}_0$ in the
  pure-birth transition formula starting at $\tilde{Z}(0) = 0$; `main.tex:569` is formalized as the
  word-set union identity `biUnion_exactOccWords_erase` while refuting the misparenthesized
  alphabet-union reading in `not_biUnion_exactOccWords_erase_wordsOn_biUnion`; `main.tex:573` writes
  a tautological intersection instead of $\bigcap_{e \in I} F_r^v(A_e^n) = F_r^v((A \setminus I)^n)$
  (formalized as `inf'_exactOccWords_erase`); `main.tex:577` writes $(-1)^{n - \#I}$ for
  $(-1)^{\#I - 1}$; `main.tex:580` and `main.tex:587` write $f_0^v$ instead of $f_r^v$.

## Module Architecture

### Shared Reusable Foundations (`PaperLib`)

1. [`PaperLib/Combinatorics/Words/PatternOccurrence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/PatternOccurrence.lean)  
   Canonical carriers and foundational API for finite words on finite alphabets (`List.wordsOn`,
   `List.exactLetterWords`), word pattern embeddings and counts (`List.PatternOccEmbedding`,
   `List.patternOccCount`, `List.AvoidsWordPattern`, `List.patternSetOccCount`,
   `List.AvoidsWordPatternSet`), complementary subword reconstruction (`List.eq_of_extractSubword_eq`),
   the permutation pattern bridge (`List.avoidsWordPattern_toWord_iff_avoidsPattern`,
   `List.patternOccCount_toWord_eq_embeddingCount`), and exact-occurrence word/permutation families
   (`List.exactOccWords`, `List.exactOccExactLetterWords`, `List.exactOccPerm`) with alphabet-size
   invariance and exact-letter partition.
2. [`PaperLib/LinearAlgebra/Matrix/TriangularPowers.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/TriangularPowers.lean)  
   DAG / upper-triangular row-sum binomial domination (`Matrix.sum_pow_apply_le_triangularBinomBound`)
   and exact polynomial-exponential representation for upper-triangular matrices over
   characteristic-zero fields (`Matrix.exists_poly_exp_pow_apply_all`,
   `Matrix.exists_poly_exp_pow_apply_of_linearOrder`, `Matrix.exists_poly_exp_int_pow_apply_range`).
3. [`PaperLib/Probability/MarkovProcess/IntertwiningDuality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovProcess/IntertwiningDuality.lean) & `TauCeti.Probability.Kernel.Matrix.Basic`  
   Row-stochastic matrix predicate (`ProbabilityTheory.IsStochasticMatrix`) and the `TauCeti`
   `Matrix.rowStochastic.toKernel` bridge with matrix-power compatibility (`toKernel_pow`).
4. [`PaperLib/Combinatorics/Permutation/GeneratingTree4132.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Permutation/GeneratingTree4132.lean)  
   Finite-set-labeled generating tree for `4132`- and `1342`-avoiding permutations
   (`PatternPerm.bonaTreeChildren`, `PatternPerm.bonaTreeCount`, `Equiv.Perm.label4132`,
   `Equiv.Perm.card_avoidsPattern_perm1342_eq_bonaTreeCount`).
5. [`PaperLib/Combinatorics/Permutation/Bona1342Wilf.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Permutation/Bona1342Wilf.lean)  
   Generating tree for `2413`-avoiding permutations matching `PatternPerm.bonaTreeChildren`
   (`Equiv.Perm.label2413`, `Equiv.Perm.card_avoidsPattern_perm2413_eq_bonaTreeCount`) and Wilf
   equivalence of `4132`, `1342`, and `2413` (`Equiv.Perm.card_avoidsPattern_perm1342_eq_perm2413`,
   `PatternPerm.isWilfEquivalent_perm1342_perm2413`).

### Paper Formalization (`Papers/arxiv_2102_00443/`, `namespace Papers.arxiv_2102_00443`)

1. [`Defs.lean`](Papers/arxiv_2102_00443/Defs.lean) — Section 2 definitions (Eq. (5)):
   pattern instances `Φ_k(v)` (`patternInstances`), lexicographic order `<_∘`, prefix-vector state
   space `Ξ_k(v)` (`PatternState`), `emptyState`, deterministic extension `patternStep`, extensible
   alphabet `L_{v,k}(ξ)` (`extendLetters`), one-step relation `PatternStepRel`, and poset `<_⋄`
   (`PatternPosetLT`, `PatternPosetLE`).
2. [`Automaton.lean`](Papers/arxiv_2102_00443/Automaton.lean) — Section 2 automaton, Figures 1–3,
   Algorithm 1 (Figure 4), Lemma 2.1 (Eq. (6)), and Lemma 2.2 (Eqs. (7)–(8)):
   `runAvoidanceAutomaton`, `runAvoidanceAutomaton_eq_alg1`, `reachableStates`, `hitStates`,
   `avoidStates`, `avoidStates_eq_of_closed`, Algorithm 1 exactness, chain-depth bound
   (`card_chain_avoidStates_le`), extensible-letter lower bound (`card_extendLetters_ge`), boundary
   identities, `k = 4` Hasse-diagram counts (`card_avoidStates_fig1`, `card_avoidStates_fig2`,
   `card_avoidStates_fig3`), and the omitted Figure 3 covering edge witness
   (`fig3_missing_edge_witness`).
3. [`MarkovChain.lean`](Papers/arxiv_2102_00443/MarkovChain.lean) — Section 3 (Eqs. (11)–(12)) and Theorem 1.1(a):
   `automatonCountMatrix`, `automatonTransitionMatrix` (`P_{v,k}`), `avoidSubmatrix`, walk
   enumeration, uniform product-measure state/Markov/avoidance probability theorems
   (`uniformWordStateProb_eq_pow_transition`, `uniformWordStepProb_eq_mul_transition`,
   `uniformWordAvoidProb_eq_sum_pow_transition`, `uniformWordAvoidProb_le_triangularBinomBound`),
   and Theorem 1.1(a) (`card_exactOccWords_zero_bounds_nat`, `card_exactOccWords_zero_bounds_real_nondiv`,
   `card_exactOccWords_zero_bounds_real`, `card_exactOccWords_zero_bounds_real_of_lt`, and `d = 1` vanishing).
4. [`MarkovChainProcess.lean`](Papers/arxiv_2102_00443/MarkovChainProcess.lean) — Section 3 infinite-horizon Markov chain
   `Z(n)` and pure birth process `tilde{Z}(n)` (`main.tex:449-511`):
   stochastic transition kernel `automatonTransitionKernel`, `uniformSeqMeasure`, `automatonChain`,
   `isMarkovChain_automatonChain`, pure birth kernel `pureBirthKernel` and Bernoulli-sum process
   `pureBirthChain`, `isMarkovChain_pureBirthChain`, and stochastic domination
   `uniformSeqMeasure_avoid_le_pureBirthChain`.
5. [`GrowthRates.lean`](Papers/arxiv_2102_00443/GrowthRates.lean) — Theorem 1.1(b):
   unconditional `r = 0` and `d = 1` limits, suffix-padding lower bound, sharp repaired `iff`
   (`tendsto_card_exactOccWords_rpow_iff`, `tendsto_card_exactOccWords_rpow_iff_general`), and
   unconditional convergence for simple-letter / duplicate-free patterns.
6. [`PolyExpFormulas.lean`](Papers/arxiv_2102_00443/PolyExpFormulas.lean) — Repaired Theorem 1.1(c)
   and repaired Eq. (16):
   exact `ℚ[X]` polynomial-exponential formulas with explicit finite transients
   (`exists_poly_exp_card_exactOccWords_zero_all`, `exists_poly_exp_card_exactOccPerm_zero`), plus
   concrete witnesses (`markovAsymptotics_witnesses`).
7. [`OccurrenceSubword.lean`](Papers/arxiv_2102_00443/OccurrenceSubword.lean) — Section 1 (`occ_{21}(35239)`) and Section 3
   Eqs. (13)–(14):
   occurrence support/subsequence (`occSupport`, `occSubword`), minimality/uniqueness
   (`length_occSubword_le_of_sublist`, `occSupport_eq_of_patternOccCount_extractSubword_eq_of_length_le`),
   refined subword-length enumeration and upper bounds, and counterexamples/refutations
   (`eq13_counterexample`, `eq14_left_counterexample`, `not_eq13`, `not_eq14_left`).
8. [`PermutationSieve.lean`](Papers/arxiv_2102_00443/PermutationSieve.lean) — Section 1 permutation characterization, Theorem 1.2(a)
   (Eq. (3)), and Section 4 (Eqs. (15), (17)–(19)):
   permutation-word characterization (`mem_exactOccWords_constTwo_zero_univ_iff`), exact-letter sieve
   identities (`exactOccExactLetterWords_eq_sdiff_biUnion`, `biUnion_exactOccWords_erase`,
   `not_biUnion_exactOccWords_erase_wordsOn_biUnion`, `inf'_exactOccWords_erase`,
   `card_exactOccExactLetterWords_eq_sum_powerset`, `card_exactOccExactLetterWords_fin_eq_alt_sum`),
   inclusion-exclusion bridge (`card_exactOccSetPerm_eq_alt_sum`, `card_exactOccPerm_eq_alt_sum`),
   `12`-avoidance stars-and-bars and alternating binomial identity, and first-occurrence splitting bounds.
9. [`Corollary13.lean`](Papers/arxiv_2102_00443/Corollary13.lean) — Corollary 1.3 (`main.tex:222-234`):
   word-to-permutation Wilf transfer (`card_exactOccPerm_eq_of_card_exactOccWords_eq`),
   `123`/`132` Catalan enumeration (`card_exactOccPerm_perm123_eq_catalan`,
   `card_exactOccPerm_perm132_eq_catalan`), general-pattern non-converse
   (`exists_wilfEquivPerm_not_wilfEquivWords`), Bóna's `1342`/`2413` permutation Wilf-equivalence
   (`card_exactOccPerm_perm1342_eq_perm2413`), `1342`/`1423` inversion duality
   (`card_exactOccPerm_perm1342_eq_perm1423`), and `1342`/`2413` word non-equivalence on `[5]^6`
   (`card_exactOccWords_perm1342_5_6`, `card_exactOccWords_perm2413_5_6`,
   `perm1342_not_wilfEquivWords_perm2413`).
10. [`WordWilf123.lean`](Papers/arxiv_2102_00443/WordWilf123.lean) — Corollary 1.3 example (`main.tex:228`):
   bijective proof of `f_0^{123}([k]^n) = f_0^{132}([k]^n)` for all `k, n` via left-to-right minima
   skeletons (`card_exactOccWords_perm123_eq_perm132`) and Burstein line-228 typo witness
   (`burstein_line228_typo_witness`).
11. [`ExactOccEgf.lean`](Papers/arxiv_2102_00443/ExactOccEgf.lean) — Theorem 1.2(b) (Eq. (4)):
   formal power-series exact-occurrence EGFs (`permExactOccEgf`, `wordExactOccEgf`,
   `hasSum_permExactOccEgf`, `hasSum_permExactOccEgf_chainRule`) and analytic real-variable EGFs
   on `|x| < (2e)⁻¹` (`hasSum_permExactOccEgfReal`).
12. [`ErrataWitnesses.lean`](Papers/arxiv_2102_00443/ErrataWitnesses.lean) — Universal statement refutations, concrete
   counterexamples, and non-vacuity witness (`standing_hypotheses_nonempty`).
13. [`Perm1324Witness.lean`](Papers/arxiv_2102_00443/Perm1324Witness.lean) — Corollary 1.3 `1324`/`2413` transposition
   witness (`card_avoidsPattern_perm1324_six`, `card_avoidsPattern_perm2413_six`,
   `perm1324_not_wilfEquiv_perm2413_witness`).
14. [`Papers/arxiv_2102_00443.lean`](Papers/arxiv_2102_00443/) — Umbrella re-export module.

## Source-to-Lean Correspondence

All declarations below reside in `Papers.arxiv_2102_00443` unless explicitly prefixed with `List.`.

| Source Reference | Location (`main.tex`) | Primary Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Pattern occurrences & `occ_{21}(35239)` | Sec. 1 (ll. 162–179) | `List.patternOccCount`, `occSubword`, `length_occSubword_le_of_sublist`, `occSubword_example_21` | Faithful |
| Theorem 1.1(a) | Sec. 1, 3 (l. 185, ll. 493–511) | `card_exactOccWords_zero_bounds_nat`, `card_exactOccWords_zero_bounds_real_nondiv`, `card_exactOccWords_zero_bounds_real`, `card_exactOccWords_zero_bounds_real_of_lt` | Faithful & generalizes |
| Theorem 1.1(b) | Sec. 1, 3 (l. 186, ll. 516–552) | `not_theorem_1_1_b`, `theorem_1_1_b_counterexample`, `tendsto_card_exactOccWords_rpow_iff`, `tendsto_card_exactOccWords_rpow_of_count_eq_one` | Refuted + Repaired (see Formalization Notes) |
| Theorem 1.1(c) | Sec. 1, 3 (ll. 187–188, l. 491) | `not_theorem_1_1_c`, `not_theorem_1_1_c_rat`, `exists_poly_exp_card_exactOccWords_zero_all`, `theorem_1_1_c_counterexample_*` | Refuted + Repaired (see Formalization Notes) |
| Permutations `𝒮_n = F_0^{11}([n]^n)` | Sec. 1 (l. 195) | `mem_exactOccWords_constTwo_zero_univ_iff` | Faithful |
| Theorem 1.2 (Eqs. (3)–(4)) | Sec. 1, 4 (ll. 207–220, ll. 558–595) | `card_exactOccPerm_eq_alt_sum`, `card_exactOccSetPerm_eq_alt_sum`, `hasSum_permExactOccEgf`, `hasSum_permExactOccEgf_chainRule`, `hasSum_permExactOccEgfReal` | Faithful |
| Corollary 1.3 & examples | Sec. 1 (ll. 222–234) | `card_exactOccPerm_eq_of_card_exactOccWords_eq`, `card_exactOccWords_perm123_eq_perm132`, `burstein_line228_typo_witness`, `card_exactOccPerm_perm123_eq_perm132`, `exists_wilfEquivPerm_not_wilfEquivWords`, `card_exactOccPerm_perm1342_eq_perm2413`, `card_exactOccPerm_perm1342_eq_perm1423`, `perm1342_not_wilfEquivWords_perm2413`, `perm1324_not_wilfEquiv_perm2413_witness` | Faithful (`l. 228` & `1324`/`1342` slips noted) |
| Section 2 poset `Φ_k`, `Ξ_k`, `ℰ_k`, `𝒱_k`, Figs. 1–3, Alg. 1 | Sec. 2 (ll. 238–385) | `patternInstances`, `PatternState`, `runAvoidanceAutomaton`, `runAvoidanceAutomaton_eq_alg1`, `avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates`, `card_avoidStates_fig*`, `fig3_missing_edge_witness` | Faithful (Fig. 3 edge & Alg. 1 noted) |
| Lemma 2.1 (Eq. (6)) | Sec. 2 (ll. 387–399) | `stateWeight_le_of_mem_avoidStates`, `card_chain_avoidStates_le` | Faithful & generalizes |
| Lemma 2.2 (Eqs. (7)–(8)) | Sec. 2 (ll. 403–443) | `card_extendLetters_ge`, `extendLetters_emptyState_eq`, `card_extendLetters_emptyState` | Faithful & generalizes |
| Markov chain `Z(n)`, pure birth `tilde{Z}(n)`, & prob. bound | Sec. 3 (ll. 446–512) | `automatonTransitionMatrix`, `automatonTransitionKernel`, `isMarkovChain_automatonChain`, `pureBirthKernel`, `pureBirthChain`, `isMarkovChain_pureBirthChain`, `uniformSeqMeasure_avoid_le_pureBirthChain`, `uniformWordAvoidProb_le_triangularBinomBound` | Faithful |
| Occurrence-length bounds Eqs. (13)–(14) & l. 539 | Sec. 3 (ll. 523–540) | `not_eq13`, `not_eq14_left`, `not_sec3_avoid_le_exactOcc`, `card_exactOccWords_eq_sum_subwordLen`, `card_exactOccWordsWithSubwordLen_le`, `eq13_counterexample`, `eq14_left_counterexample` | Refuted + Repaired (see Formalization Notes) |
| Section 4 sieve & `12`-avoidance | Sec. 4 (ll. 558–602) | `exactOccExactLetterWords_eq_sdiff_biUnion`, `biUnion_exactOccWords_erase`, `inf'_exactOccWords_erase`, `card_exactOccExactLetterWords_fin_eq_alt_sum`, `card_exactOccWords_inc2_zero`, `sum_neg_one_pow_mul_choose_choose_eq_one` | Faithful |
| Eq. (16) | Sec. 4 (ll. 604–608) | `not_eq16`, `exists_poly_exp_card_exactOccPerm_zero`, `eq16_r_independence_counterexample`, `eq16_transient_free_counterexample` | Refuted + Repaired (see Formalization Notes) |
| Splitting bounds Eqs. (17)–(19) | Sec. 4 (ll. 611–622) | `List.card_exactOccWords_eq_sum_exactLetterWords`, `card_exactOccExactLetterWords_zero_le`, `card_exactOccWords_univ_le_sum` | Faithful |
