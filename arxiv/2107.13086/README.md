# A Sharp Estimate of the Discrepancy of a Certain Numerical Sequence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Lind, *"A sharp estimate of the discrepancy of a certain numerical
sequence"*, `arXiv:2107.13086v1`.

## Formalization Notes

The notes below record minor statement and proof-step discrepancies encountered while formalizing
Martin Lind, *"A sharp estimate of the discrepancy of a certain numerical sequence"*,
`arXiv:2107.13086v1` (<https://arxiv.org/abs/2107.13086>). None of these affect the validity of
Theorem 1.

### 1. Exact Star Discrepancy of the Interior Uniform Grid (`Section 2`, Equation `(6)`, line 168; `Section 4`, line 319)

- **Compiled source location (`arXiv:2107.13086v1`)**:
  - Section 2, lines 165–169 (displayed equation `(6)`): for the finite
    sequence $\xi = \{j / N\}_{j=1}^{N-1}$ of length $N - 1$ ($N \ge 2$), the text states
    $$D_{N-1}^*(\xi) = \frac{1}{N - 1}.$$
  - Section 4, line 319: applying that formula to the $(p_j - 1)$-element prime-inverse block
    $E_{p_j} = \{\overline{i} / p_j\}_{i=1}^{p_j - 1}$ (a permutation of $\{i / p_j\}_{i=1}^{p_j - 1}$),
    the proof writes $(p_j - 1) D_{p_j - 1}^*(E_{p_j}) = 1$.
- **Note**:
  For every integer $N \ge 2$, the exact star discrepancy of $\xi = \{j / N\}_{j=1}^{N-1}$ is
  $1 / N$ rather than $1 / (N - 1)$. Indeed, for $r \in (j / N, (j + 1) / N)$ ($0 \le j \le N - 1$),
  $A_{N-1}(\xi, r) = j$, so
  $$\left|\frac{A_{N-1}(\xi, r)}{N - 1} - r\right| = \left|\frac{j}{N - 1} - r\right| \le \frac{1}{N},$$
  attained at $r = 1 - 1 / N$ (where $A_{N-1}(\xi, 1 - 1/N) = N - 1$) and approached as
  $r \to (1 / N)^-$. For instance:
  - at $N = 2$, $\xi = \{1/2\}$ has $D_1^*(\xi) = 1/2 \ne 1/(2 - 1) = 1$;
  - at $N = 3$, $\xi = \{1/3, 2/3\}$ has $D_2^*(\xi) = 1/3 \ne 1/(3 - 1) = 1/2$.
  Consequently, for every prime $p$, $D_{p - 1}^*(E_p) = 1 / p$ and
  $(p - 1) D_{p - 1}^*(E_p) = (p - 1) / p < 1$. Because $(p_j - 1) D_{p_j - 1}^*(E_{p_j}) \le 1$
  still holds, the upper bound $N D_N^*(\eta) \le m(1 + o(1))$ in Section 4 follows without change.
- **Lean counterexamples and amended statements**
  (`Papers.arxiv_2107_13086`, in `BlockDiscrepancy.lean` and `Errata.lean`):
  - Counterexamples on `uniformInteriorBlock` and `primeInvBlock`:
    `finStarDiscrepancy_uniformInteriorBlock_two_ne`,
    `finStarDiscrepancy_uniformInteriorBlock_three_ne`,
    `finStarDiscrepancy_uniformInteriorBlock_ne_inv_pred`,
    `mul_finStarDiscrepancy_primeInvBlock_two_ne_one`,
    `mul_finStarDiscrepancy_primeInvBlock_three_ne_one`,
    `mul_finStarDiscrepancy_primeInvBlock_ne_one`.
  - Sharp amended identities and upper bounds:
    `finStarDiscrepancy_uniformInteriorBlock` ($D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) = 1 / N$),
    `finStarDiscrepancy_uniformInteriorBlock_lt_inv_pred` ($< 1 / (N - 1)$),
    `finStarDiscrepancy_primeInvBlock_length` ($D_{p-1}^*(E_p) = 1 / p$),
    `mul_finStarDiscrepancy_primeInvBlock_eq` ($(p - 1) D_{p-1}^*(E_p) = (p - 1) / p$),
    `mul_finStarDiscrepancy_primeInvBlock_le_one` ($\le 1$).

### Formalization Notes (Statements True as Written)

- **Remark 6 (`Section 2`, lines 209–218)**: Equation `(9)`,
  $\max_{1 \le k \le p - 1} k D_k^*(\zeta_p) \ge (p - 1) / 8$, is
  stated for an arbitrary prime $p$, while line 215 chooses $k = (p - 1) / 2$, which is an integer
  only for odd primes $p \ge 3$. For $p = 2$, taking $k = 1$ gives $1 \cdot D_1^*(\{1/2\}) = 1/2 \ge
  (2 - 1)/8 = 1/8$, so equation `(9)` holds as stated for every prime $p$
  (`div_eight_le_sup_mul_finStarDiscrepancy_uniformInteriorBlock`).
- **Sharpness lower bound in Theorem 1 (`Section 1`, Equation `(5)`,
  line 133; `Section 4`, lines 331–350)**: Theorem 1 states the strict lower bound
  $\liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) > 1/2$, whereas the proof in Section 4
  evaluates only along the subsequence $N = P(m)$ at $r = 1 - 1 / (2 p_m)$ and writes $\ge 1/2$ on
  line 349. Evaluating for every $N \ge 1$ at $r = 1 - 1 / p_{m(N)+1} \in (0, 1]$ shows that all
  first $N$ elements of $\eta$ lie in $[0, r]$, yielding $D_N^*(\eta) \ge 1 / p_{m(N)+1}$ for all
  $N \ge 1$ and $\liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) \ge 1 > 1/2$ unconditionally
  (`one_le_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`,
  `one_half_lt_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`).

## Source & Attribution

- **Title**: A sharp estimate of the discrepancy of a certain numerical sequence
- **Author**: Martin Lind (Department of Mathematics and Computer Science, Karlstad University)
- **Copyright**: Copyright © 2021 Martin Lind (retained under the Creative Commons Attribution 4.0
  International License)
- **Source**: <https://arxiv.org/abs/2107.13086> (`arXiv:2107.13086v1`, dated 2021-07-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`
  (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work is provided as-is and
  as-available, without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2107_13086/`
  together with `README.md` constitute an AI-generated
  Lean 4 formalization adapted from `arXiv:2107.13086v1`, translating the paper's definitions,
  statements, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with
  Martin Lind or the copyright holder is implied.

## Scope

Every section (`Sections 1–4`), definition, proposition, lemma, remark, and main theorem in the
compiled source of `arXiv:2107.13086v1` is formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no open-conjecture or conditional hypotheses.

Specifically:

1. **Sequence and finite-block star discrepancy**: $1$-indexed interval counts $A_N(\xi, J)$ and
   closed-interval counts $A_N(\xi, r) = A_N(\xi, [0, r])$, equidistribution in $[0, 1]$, closed-interval
   star discrepancy $D_N^*(\xi)$, equivalence between equidistribution in $[0, 1]$ and
   $\lim_{N \to \infty} D_N^*(\xi) = 0$, finite-block concatenation triangle inequality, and both
   the $O(1 / \sqrt{N})$ upper bound and infinitely-often $\Omega(1 / \sqrt{N})$ lower bound for the
   increasing rational block sequence $\omega = \{1/2, 1/3, 2/3, 1/4, 2/4, 3/4, \dots\}$.
2. **Incomplete Kloosterman sums and prime-inverse block discrepancy**: unconditional proof of
   $\bigl\|\sum_{j=1}^k e(h \overline{j} / p)\bigr\| \le 8 \sqrt{p} \ln p$ via discrete Fourier
   completion modulo $p$ and Weil's prime-modulus Kloosterman bound, combined with the
   one-dimensional Erdős–Turán inequality to yield $k D_k^*(E_p) \le 60 \sqrt{p} (\ln p)^2$,
   $\max_{1 \le k \le p_m - 1} k D_k^*(E_{p_m}) = o(m)$, and the contrasting lower bound
   $\max_{1 \le k \le p - 1} k D_k^*(\{j / p\}_{j=1}^{p-1}) \ge (p - 1) / 8$.
3. **Prime-sum asymptotics and Lambert $W$ inversion**: unconditional derivations of
   $p_m = m \ln(m)(1 + o(1))$ from the rational Prime Number Theorem, the cumulative block-length
   sum $P(m) = \sum_{k=1}^m (p_k - 1) = \frac{1}{2} m^2 \ln(m)(1 + o(1))$, principal-branch Lambert
   $W$ identities, and asymptotic inversion $N = (\frac{1}{2} + o(1)) m(N)^2 \ln m(N)$ and
   $m(N) = (2 + o(1)) \sqrt{N / \ln N}$ for the unique index $P(m) \le N < P(m + 1)$.
4. **Sharp discrepancy of the prime-inverse sequence $\eta$**: upper bound
   $D_N^*(\eta) = O(1 / \sqrt{N \ln N})$ (with $\limsup_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta)
   \le 2$) and sharp lower bound $\liminf_{N \to \infty} \sqrt{N \ln N} \, D_N^*(\eta) \ge 1 > 1/2$.

## Section-to-Module Mapping

| Paper section (`arXiv:2107.13086v1`) | Lean module | Principal declarations (`Papers.arxiv_2107_13086`) |
|:--- |:--- |:--- |
| Section 1 (counts, $D_N^*$, equidistribution, sequence $\omega$) & Section 2 (Remark 2, Proposition 3, interior and prime-inverse blocks) | `Papers/arxiv_2107_13086/BlockDiscrepancy.lean` | `seqCount`, `IsEquidistributedUnitInterval`, `starDiscrepancyIcc`, `isEquidistributedUnitInterval_iff_tendsto_starDiscrepancyIcc`, `finStarDiscrepancy`, `mul_finStarDiscrepancy_flatten_le`, `uniformInteriorBlock`, `finStarDiscrepancy_uniformInteriorBlock`, `primeInvBlock`, `rationalBlockSeq`, `starDiscrepancyIcc_rationalBlockSeq_isBigO`, `exists_frequently_gt_starDiscrepancyIcc_rationalBlockSeq` |
| Section 2 (exponential-sum and Erdős–Turán estimate behind equation `(8)` / Lemma 4) | `Papers/arxiv_2107_13086/IncompleteKloosterman.lean` | `norm_sum_stdExp_inv_val_le`, `exists_norm_sum_stdExp_inv_val_le`, `abs_card_Icc_inv_val_div_sub_le`, `exists_abs_card_Icc_inv_val_div_sub_le` |
| Section 3 ($p_m$, $P(m)$, Lambert $W$, and Lemma 8 block-index asymptotics) | `Papers/arxiv_2107_13086/PrimeSumAsymptotics.lean` | `tendsto_nthPrimeOne_div_mul_log`, `primePredSum`, `tendsto_primePredSum_div_half_sq_mul_log`, `exp_lambertW_eq_div`, `tendsto_lambertW_nat_mul_div_log`, `primeBlockIndex`, `tendsto_div_primeBlockIndex_sq_mul_log`, `tendsto_primeBlockIndex_div_sqrt_div_log`, `tendsto_sqrt_mul_log_div_nthPrimeOne_primeBlockIndex_succ` |
| Section 1 ($\eta$, Theorem 1), Section 2 (Lemma 4, Remark 6), & Section 4 (Proof of Theorem 1) | `Papers/arxiv_2107_13086/MainTheorem.lean` | `mul_finStarDiscrepancy_primeInvBlock_le`, `isLittleO_maxPrefixPrimeInvDiscrepancy`, `div_eight_le_sup_mul_finStarDiscrepancy_uniformInteriorBlock`, `primeInvSeq`, `map_range_primeInvSeq_eq_append`, `exists_starDiscrepancyIcc_primeInvSeq_le`, `starDiscrepancyIcc_primeInvSeq_isBigO`, `one_le_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`, `one_half_lt_liminf_sqrt_mul_log_mul_starDiscrepancyIcc_primeInvSeq`, `primeInvSeq_starDiscrepancy_sharp` |
| Statement clarifications for full-block star discrepancy (equation `(6)` and Section 4) | `Papers/arxiv_2107_13086/Errata.lean` | `finStarDiscrepancy_uniformInteriorBlock_two_ne`, `finStarDiscrepancy_uniformInteriorBlock_three_ne`, `finStarDiscrepancy_uniformInteriorBlock_ne_inv_pred`, `finStarDiscrepancy_primeInvBlock_length`, `mul_finStarDiscrepancy_primeInvBlock_ne_one` |
