# Law of Large Numbers for Permanents of Random Constrained Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ghurumuruhan Ganesan, *"Law of Large Numbers for Permanents of Random Constrained Matrices"*, `arXiv:2112.05627` (`perm_bd_fin.tex`, dated `2021-12-10`).

## Formalization Notes

The notes below record two compiled-source typographical discrepancies identified during the Lean 4 formalization of Ghurumuruhan Ganesan, *"Law of Large Numbers for Permanents of Random Constrained Matrices"*, `arXiv:2112.05627` (`perm_bd_fin.tex`, dated `2021-12-10`), together with verified Lean counterexamples and amended statements in [ErrataCounterexamples.lean](Papers/arxiv_2112_05627/ErrataCounterexamples.lean).

Both Proposition 1 and Theorem 1 hold unconditionally as stated in the paper.

---

### 1. Inverted Factorial Ratio in the Homogeneous Mean Formula

- **Source location**: `perm_bd_fin.tex` (`arXiv:2112.05627`, dated `2021-12-10`), Section 1, homogeneous $0$--$1$ example following Theorem 1.
- **Note**: In the homogeneous $0$--$1$ discussion ($Z_{i,j} = 1$, $r_i = r$), the text states:
  > *"In the case of complete homogeneity, i.e. if $r_i = r = r(n)$ for each $1 \le i \le n$, then $\mu_n = r^n \cdot \frac{n^n}{n!}$ is the van der Waerden bound..."*

  By Theorem 1, $\mu_n := \bigl(\prod_{i=1}^n r_i\bigr) \cdot \frac{\nu^n n!}{n^n}$, which specializes for $\nu = 1$ and $r_i = r$ to $r^n \cdot \frac{n!}{n^n}$ (the van der Waerden bound recalled earlier in Section 1), rather than $r^n \cdot \frac{n^n}{n!}$. For every $n \ge 2$ and $r \ge 1$, $n! < n^n$, so the printed fraction strictly exceeds $\mu_n$.
- **Lean counterexample**: `Papers.arxiv_2112_05627.erratum_line395_discrepancy` and `Papers.arxiv_2112_05627.erratum_line395_fin2` in [ErrataCounterexamples.lean](Papers/arxiv_2112_05627/ErrataCounterexamples.lean) prove $\mu_n < r^n \frac{n^n}{n!}$ for all $n \ge 2, r \ge 1$ and evaluate the case $n = 2, r = 1$ ($\mu_2 = 1/2 \ne 2$).
- **Formalized statement**: `Papers.arxiv_2112_05627.erratum_line395_repair` (`constrainedMean (fun _ ↦ r) 1 = r^n · n! / n^n`) and `Papers.arxiv_2112_05627.homogeneous_doublyStochastic_permanent_ge_constrainedMean` in [BinarySpecializations.lean](Papers/arxiv_2112_05627/BinarySpecializations.lean).

---

### 2. Omitted $\delta/\nu^2$ Factor in an Intermediate Bound of the Proof of Proposition 1

- **Source location**: `perm_bd_fin.tex` (`arXiv:2112.05627`, dated `2021-12-10`), Section 2, proof of Proposition 1, display following Eq. (2.13).
- **Note**: From Eq. (2.13), the text states $k! \ge k^k e^{-k}$ and $\beta_{\mathrm{up}} \le \frac{2n\delta}{r_{\mathrm{low}}\nu^2}$, and writes:
  $$(e + e^{-1}) \sum_{k=n-\log n}^n \frac{\beta_{\mathrm{up}}^k}{k!} \le (e + e^{-1}) \sum_{k=n-\log n}^n \left(\frac{2ne}{k r_{\mathrm{low}}}\right)^k \le (e + e^{-1}) \sum_{k=n-\log n}^n \left(\frac{2ne\delta}{(n-\log n) r_{\mathrm{low}} \nu^2}\right)^k.$$

  The middle expression omits the factor $\frac{\delta}{\nu^2}$ inside the $k$-th power (which is restored in the rightmost expression and in Eq. (2.14)). When $\delta > \nu^2$, the middle inequality can fail strictly.
- **Lean counterexample**: `Papers.arxiv_2112_05627.erratum_line501_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2112_05627/ErrataCounterexamples.lean) constructs a genuine `61 × 61` constrained random matrix ensemble (`twoPointMatrixLaw` with row counts $r_i = 60 \le 61$ and i.i.d. entries $Z_{i,j} \in \{100, 1\}$ with probabilities $(1/10, 9/10)$, giving $\nu = 10.9$, $\delta = 1000.9$, and $r_{\mathrm{low}} = 60 \ge 6\delta/\nu^2$), verifying every standing and local assumption of Proposition 1 while proving that the middle inequality fails strictly for every $m$ in $\lfloor 61 - \log 61 \rfloor \le m \le 61$.
- **Formalized statement**: `Papers.arxiv_2112_05627.erratum_line501_repair` in [ErrataCounterexamples.lean](Papers/arxiv_2112_05627/ErrataCounterexamples.lean) proves the middle inequality unconditionally for all $2 \le n$, $1 \le m$, $2 \le r_{\mathrm{low}} \le r_{\mathrm{up}}$, $0 < \nu$, and $0 \le \delta$ once $\frac{\delta}{\nu^2}$ is restored. In the formalization of Proposition 1 itself (`secondMoment_ratio_bounds_uniform` and `secondMoment_ratio_bounds_eventually`), the tail is bounded directly via `exists_nat_altInvFactorialSum_weighted_bounds` in [DerangementBounds.lean](Papers/arxiv_2112_05627/DerangementBounds.lean).

## Source & Attribution

- **Title**: Law of Large Numbers for Permanents of Random Constrained Matrices
- **Author**: Ghurumuruhan Ganesan (Institute of Mathematical Sciences, HBNI, Chennai)
- **Copyright**: Copyright © 2021 Ghurumuruhan Ganesan (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2112.05627](https://arxiv.org/abs/2112.05627) (`arXiv:2112.05627v1`, dated `2021-12-10`; staged LaTeX source `perm_bd_fin.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is, without warranties of any kind (see Section 5 of [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2112_05627.lean`, `Papers/arxiv_2112_05627/*.lean`) and companion documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint, translating its definitions, lemmas, propositions, theorems, examples, and proofs into formal Lean 4 proofs.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Compiled-source coverage**: Every formalizable definition, proposition, theorem, example, and proof step in the compiled body of `perm_bd_fin.tex` (up to `\end{document}`) is formalized.
- **Notes on source statements**:
  - Two typographical discrepancies in `perm_bd_fin.tex` (Section 1, homogeneous $0$--$1$ example following Theorem 1, and Section 2, proof of Proposition 1 following Eq. (2.13)) are documented with formal counterexamples and amended statements in `## Formalization Notes` and [ErrataCounterexamples.lean](Papers/arxiv_2112_05627/ErrataCounterexamples.lean). Neither affects Proposition 1 or Theorem 1, both of which are proved unconditionally as stated.
  - In the Section 2 constant-$r$ $0$--$1$ example (following Proposition 1), plugging into Eq. (2.3) requires the standing hypothesis $r_{\mathrm{low}} \ge 6\delta/\nu^2$ of Proposition 1, i.e. $r_0 \ge 6$ when $\delta = \nu^2 = 1$; this hypothesis is stated explicitly on `IsConstrainedRandomMatrix.tendsto_const_rowCount_binary_secondMoment_ratio`, while the underlying deterministic exponential ratio limit `tendsto_const_rowCount_secondMoment_ratio` holds for all $r \ge 2$.

## Module Overview

All declarations in this formalization live inside `namespace Papers.arxiv_2112_05627`.

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2112_05627.lean](Papers/arxiv_2112_05627/) | Umbrella module re-exporting the full formalization |
| [RowCombinatorics.lean](Papers/arxiv_2112_05627/RowCombinatorics.lean) | Constrained $0$--$1$ matrix family $\mathcal{M}$, binomial row counts, and uniform product measure factorization |
| [ConstrainedMatrix.lean](Papers/arxiv_2112_05627/ConstrainedMatrix.lean) | Row independence, entry/pair marginals Eqs. (2.4)–(2.5), and ensemble predicate `IsConstrainedRandomMatrix` |
| [DerangementBounds.lean](Papers/arxiv_2112_05627/DerangementBounds.lean) | Alternating derangement sum bounds $b_j = d_j / j!$ and uniform weighted sandwich for $\beta \in [1/2, n/3]$ |
| [ExponentialAsymptotics.lean](Papers/arxiv_2112_05627/ExponentialAsymptotics.lean) | Section 3 exponential Taylor asymptotics and constant-$r$ growth rate $\theta > 1$ |
| [FirstMoment.lean](Papers/arxiv_2112_05627/FirstMoment.lean) | Permutation expansion Eq. (1.1), nominal mean $\mu_n$, parameters $\alpha_{\mathrm{up}}, \beta_{\mathrm{up}}, \alpha_{\mathrm{low}}, \beta_{\mathrm{low}}$, and first moment $\mathbb{E}[T_n] = \mu_n$ |
| [MomentIdentities.lean](Papers/arxiv_2112_05627/MomentIdentities.lean) | Pairwise expansion Eq. (2.6), cross-moment identity Eq. (2.7), and derangement-sum bounds Eqs. (2.10) and (2.16) |
| [SecondMomentBounds.lean](Papers/arxiv_2112_05627/SecondMomentBounds.lean) | Proposition 1 (Eq. (2.3)), constant-$r$ $0$--$1$ second-moment growth asymptotic, and canonical `twoPointMatrixLaw` ensemble construction |
| [MainTheorem.lean](Papers/arxiv_2112_05627/MainTheorem.lean) | Theorem 1 (Eq. (1.3)) and Chebyshev weak law of large numbers |
| [BinarySpecializations.lean](Papers/arxiv_2112_05627/BinarySpecializations.lean) | Logarithmic-band and homogeneous $0$--$1$ examples and link to the Egorychev–Falikman / van der Waerden bound |
| [CanonicalWitnesses.lean](Papers/arxiv_2112_05627/CanonicalWitnesses.lean) | Joint intended-domain non-vacuity witnesses on `twoPointMatrixLaw` (inhomogeneous non-binary ensemble, constant-$r_0 = 6$, growing $r_0(n) = \lceil \sqrt{n}\log n \rceil$, and `3 × 3` $2$-regular matrix) |
| [ErrataCounterexamples.lean](Papers/arxiv_2112_05627/ErrataCounterexamples.lean) | Formal counterexamples and amended statements for the compiled-source discrepancies in Section 1 (homogeneous $0$--$1$ example) and Section 2 (proof of Proposition 1 following Eq. (2.13)) |

## Source-to-Lean Correspondence

All Lean identifiers below are qualified relative to `Papers.arxiv_2112_05627`.

| Compiled source (`perm_bd_fin.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Eq. (1.1) | `permTerm`, `permanent_eq_sum_permTerm` |
| Section 1, constrained ensemble setup | `constrainedBinaryMatrices`, `IsConstrainedRandomMatrix` |
| Section 1, Theorem 1, first moment | `constrainedMean`, `IsConstrainedRandomMatrix.integral_perm_eq_constrainedMean` |
| Section 1, Theorem 1, Eqs. (1.2)–(1.3) | `IsConstrainedRandomMatrix.tendsto_L2_perm_div_constrainedMean`, `IsConstrainedRandomMatrix.tendsto_secondMoment_div_constrainedMean_sq` |
| Abstract & Section 1, WLLN | `IsConstrainedRandomMatrix.tendsto_wlln_perm_div_constrainedMean` |
| Section 1, $0$--$1$ band example | `IsConstrainedRandomMatrix.tendsto_L2_logBand_binary`, `IsConstrainedRandomMatrix.tendsto_wlln_logBand_binary` |
| Section 1, homogeneous $0$--$1$ example & van der Waerden bound | `homogeneous_r_cond_iff`, `IsConstrainedRandomMatrix.tendsto_L2_homogeneous_binary`, `IsConstrainedRandomMatrix.tendsto_wlln_homogeneous_binary`, `homogeneous_doublyStochastic_permanent_ge_constrainedMean`, `constrainedBinaryMatrices_doublyRegular_permanent_ge` |
| Section 2, Proposition 1, Eqs. (2.1)–(2.3) | `alphaUp`, `betaUp`, `alphaLow`, `betaLow`, `IsConstrainedRandomMatrix.secondMoment_ratio_bounds_uniform`, `IsConstrainedRandomMatrix.secondMoment_ratio_bounds_eventually` |
| Section 2, constant-$r$ $0$--$1$ asymptotic | `one_lt_one_sub_inv_mul_exp`, `tendsto_const_rowCount_secondMoment_ratio`, `IsConstrainedRandomMatrix.tendsto_const_rowCount_binary_secondMoment_ratio` |
| Section 2, Eqs. (2.4)–(2.5) | `HasLaw.prob_entry_eq_one_constrainedBinaryMatrices`, `HasLaw.prob_entry_pair_eq_one_constrainedBinaryMatrices` |
| Section 2, Eqs. (2.6)–(2.8), (2.10), (2.16) | `IsConstrainedRandomMatrix.integral_perm_sq_eq_sum`, `IsConstrainedRandomMatrix.integral_permTerm_mul_permTerm_eq`, `IsConstrainedRandomMatrix.integral_permTerm_mul_permTerm_le`, `IsConstrainedRandomMatrix.integral_perm_sq_le`, `IsConstrainedRandomMatrix.le_integral_perm_sq` |
| Section 2, Eqs. (2.11)–(2.18) | `altInvFactorialSum`, `abs_altInvFactorialSum_sub_exp_neg_one_lt`, `exists_nat_altInvFactorialSum_weighted_bounds` |
| Section 3, Eqs. (3.1)–(3.3) | `tendsto_div_sub_one_pow_exp`, `isLittleO_exp_mul_one_sub_sub_one`, `tendsto_one_add_mul_exp_sub_one_pow_one` |
