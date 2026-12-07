# A Proof of Sanov's Theorem via Discretizations (`arXiv:2112.04280`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source audited: Rangel Baldasso, Roberto I. Oliveira, Alan Pereira, and Guilherme Reis,
*A proof of Sanov's Theorem via discretizations*, `Sanov.tex`
(`arXiv:2112.04280`, 2021-12-08 per `NOTICE`). Only compiled text
preceding `\end{document}` is considered. All counterexamples and amended statements below are
mechanically verified in [Errata.lean](Papers/arxiv_2112_04280/Errata.lean), [MartingaleConvergence.lean](Papers/arxiv_2112_04280/MartingaleConvergence.lean),
[SupInfApprox.lean](Papers/arxiv_2112_04280/SupInfApprox.lean), and [SanovTheorem.lean](Papers/arxiv_2112_04280/SanovTheorem.lean).

---

### 1. Tail-Supremum Parameter `m₀` in Lemma 4.3 and Eq. (6.1)

- **Source location**: `Sanov.tex`, lines 247–251
  (Lemma 4.3) and lines 515–516 (Eq. (6.1)), together with the
  specialization `m₀ ≥ H(υ | μ)` in the proof of Proposition 4.6 (line 376).
- **Note**: The paper defines
  $$I^0(\upsilon) := \sup_{m \ge m_0} \inf_{\sigma \in \bar{B}_{1/\sqrt{m}}(\upsilon)} H(\sigma \mid \mu^m)$$
  and asserts $I^0(\upsilon) = H(\upsilon \mid \mu)$ for every $\mu, \upsilon \in \mathcal{P}(M)$ and
  every $m_0 \in \mathbb{N}$ (and later applies this with $m_0 \ge H(\upsilon \mid \mu)$).
  In the proof (line 521), the upper bound
  $\d_{\mathrm{BL}}(\upsilon, \upsilon^m) \le c / m \le 1 / \sqrt{m}$ holds only for sufficiently
  large $m \ge c^2$, not for all $m \ge m_0$. When $m_0 < c^2$, early indices $m$ may exclude all
  measures supported on the finite tag alphabet $M_m$ from $\bar{B}_{1/\sqrt{m}}(\upsilon)$, driving
  the closed-ball infimum at $m = m_0$—and hence the supremum over $m \ge m_0$—to $+\infty$.
- **Lean counterexamples**:
  1. `Papers.arxiv_2112_04280.erratum_supinf_gaussianReal` ([Errata.lean](Papers/arxiv_2112_04280/Errata.lean)): For
     `μ₀ := (gaussianReal 0 1).toProbabilityMeasure` on `ℝ`, **every** `D : TaggedPartitionSeq μ₀`
     (which automatically satisfies `closure (⋃ m, D.compactSet m) = Set.univ`), and **every**
     `m₀ : ℕ`, conditioning `μ₀` on `[x₀, x₀ + 1]` sufficiently far outside `Set.range (D.tag m₀)`
     yields a probability measure `υ` with `sanovRate μ₀ υ ≠ ⊤` whose closed-ball infimum at `m₀`
     equals `⊤`, so the supremum over `m ≥ m₀` is `⊤ ≠ sanovRate μ₀ υ`.
  2. `Papers.arxiv_2112_04280.erratum_supinf_ge_sanovRate_scale_two` ([Errata.lean](Papers/arxiv_2112_04280/Errata.lean)):
     Even under the condition `(sanovRate μ υ).toReal ≤ m₀ + 1` (invoked on line 376) together
     with the standing full-support exhaustion condition `closure (⋃ m, D.compactSet m) = Set.univ`
     (`Sanov.tex` line 176), taking the closed Polish subspace `M := ({0, 2, 4} : Set ℝ)` with
     full-support law `μ = (299/300) δ₀ + (1/320) δ₂ + (1/4800) δ₄`,
     `υ = (5/8) δ₀ + (3/8) δ₂`, `m₀ = 1` (paper scale `2`), and an explicit
     `D : TaggedPartitionSeq μ` having `D.compactSet 1 = {0}`, `D.compactSet 2 = Set.univ`, and
     `D.tag 1 = ![0, 4]` gives `(sanovRate μ υ).toReal < 2 = m₀ + 1` while the closed-ball
     infimum at `m₀ = 1` is `⊤`.
- **Amended statements**:
  - `Papers.arxiv_2112_04280.tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure`
    ([SupInfApprox.lean](Papers/arxiv_2112_04280/SupInfApprox.lean)): Unconditional convergence as $m \to \infty$:
    $$\lim_{m \to \infty} \inf_{\sigma \in \bar{B}_{\mathrm{BL}}(\upsilon, 1/\sqrt{m+1})} H(\sigma \mid \mu^m) = H(\upsilon \mid \mu).$$
  - `Papers.arxiv_2112_04280.iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`
    ([SupInfApprox.lean](Papers/arxiv_2112_04280/SupInfApprox.lean)): Tail-supremum equality over $m \ge m_0$ whenever
    $H(\upsilon \mid \mu) \neq \infty \implies (3 + 2 H(\upsilon \mid \mu))^2 \le m_0 + 1$.

---

### 2. Missing Threshold `m ≥ 9` in Eq. (4.16) (`Sanov.tex`, lines 358–366)

- **Source location**: `Sanov.tex`, lines 358–366 (proof of
  Proposition 4.6), together with the proof of Lemma 4.4 (line 277).
- **Note**: Line 362 invokes Lemma 4.4 (which bounds the
  deviation event $\{d_{\mathrm{BL}}(L_n, L_n^m) > 3/m\}$) to conclude
  $\frac{1}{n} \log \mathbb{P}(d_{\mathrm{BL}}(L_n, L_n^m) > 1/\sqrt{m}) \le -m$ and obtain
  Eq. (4.16):
  $$-I(\upsilon) \le \max\left\{ -\inf_{\sigma \in \bar{B}_{1/\sqrt{m}}(\upsilon)} H(\sigma \mid \mu^m), \; -m \right\}.$$
  However, $3 / m \le 1 / \sqrt{m}$ holds if and only if $m \ge 9$ (`8 ≤ m` in 0-based Lean
  indexing). For small $m$ (such as paper scale $m = 2$, where $3 / 2 > 1 / \sqrt{2}$),
  Eq. (4.16) itself can fail even on a genuine empirical-measure LDP.
- **Lean counterexample**: `Papers.arxiv_2112_04280.erratum_eq_bound_I_scale_two`
  ([Errata.lean](Papers/arxiv_2112_04280/Errata.lean)) shows on the full-support Polish space `M := ({0, 2, 4} : Set ℝ)`
  with `μ = (299/300) δ₀ + (1/320) δ₂ + (1/4800) δ₄`, `υ = (5/8) δ₀ + (3/8) δ₂`,
  `closure (⋃ m, D.compactSet m) = Set.univ`, and `I = sanovRate μ` at scale `m = 1` (paper scale
  `2`) that `(sanovRate μ υ).toReal < 2` while the closed-ball infimum at `m = 1` equals `⊤`,
  violating Eq. (4.16).
- **Amended statements**:
  - `Papers.arxiv_2112_04280.three_div_le_inv_sqrt_iff` ([Errata.lean](Papers/arxiv_2112_04280/Errata.lean)): Proves
    `3 / (m + 1 : ℝ) ≤ 1 / Real.sqrt (m + 1 : ℝ) ↔ 8 ≤ m`.
  - `Papers.arxiv_2112_04280.eq_bound_I_of_eight_le` ([SanovTheorem.lean](Papers/arxiv_2112_04280/SanovTheorem.lean)):
    Establishes Eq. (4.16) for all `8 ≤ m` (paper scale `m ≥ 9`), which combines
    with the asymptotic Lemma 4.3 limit in `sanovRate_le_subseqRate` to complete
    Proposition 4.6.

---

### 3. Omitted Negative-Part Term in the Proof of Lemma 5.2 (`Sanov.tex`, line 468)

- **Source location**: `Sanov.tex`, lines 466–469 (proof of Lemma 5.2).
- **Proof step discrepancy**: For $K := \sup_m H(\upsilon^m \mid \mu^m) = \sup_m \mathbb{E}_\mu[S_m \log S_m] < \infty$,
  lines 466–469 assert for every $M > 0$:
  $$\mathbb{E}_\mu\big[S_m \mathbf{1}_{\{S_m \ge M\}}\big] \le \mathbb{E}_\mu\left[S_m \mathbf{1}_{\{S_m \ge M\}} \frac{\log S_m}{\log M}\right] \le \frac{K}{\log M}.$$
  Besides requiring $M > 1$ for $\log M > 0$, the second inequality omits the negative contribution
  from $\{S_m < 1\}$, where $S_m \log S_m \ge -e^{-1}$ can be strictly negative. Because
  $\mathbb{E}_\mu[S_m \mathbf{1}_{\{S_m \ge M\}} \log S_m] = \mathbb{E}_\mu[S_m \log S_m] - \mathbb{E}_\mu[S_m \mathbf{1}_{\{S_m < M\}} \log S_m]$,
  $\mathbb{E}_\mu[S_m \mathbf{1}_{\{S_m \ge M\}}]$ can strictly exceed $K / \log M$.
- **Lean counterexample**: `Papers.arxiv_2112_04280.erratum_martingale_tail_bound_real`
  ([Errata.lean](Papers/arxiv_2112_04280/Errata.lean)) uses `μ = (1/4) δ₀ + (3/4) δ₁` and `υ = (1/2) δ₀ + (1/2) δ₁` on
  `ℝ`, and `Papers.arxiv_2112_04280.erratum_martingale_tail_bound_fullSupport` establishes the
  same conclusion on the full-support Polish subspace `({0, 1} : Set ℝ)` where
  `closure (⋃ k, D.compactSet k) = Set.univ` holds automatically for every `D`. For **every**
  `D : TaggedPartitionSeq μ` and **every** `m : ℕ`, `S_m` takes values `2` and `2 / 3`, giving
  `E_μ[S_m 1_{S_m ≥ 2}] = 1 / 2` whereas `K / log 2 = 1 / 2 + (1 / 2) * log (2 / 3) / log 2 < 1 / 2`.
- **Amended statements**:
  - `Papers.arxiv_2112_04280.neg_exp_neg_one_le_mul_log` and
    `Papers.arxiv_2112_04280.setIntegral_ge_le_of_mul_log` ([Errata.lean](Papers/arxiv_2112_04280/Errata.lean)): Prove
    $-e^{-1} \le x \log x$ for $x \ge 0$ and the corrected tail bound
    $\mathbb{E}_\mu[S \mathbf{1}_{\{S \ge M\}}] \le (\mathbb{E}_\mu[S \log S] + e^{-1}) / \log M$
    for all $M > 1$.
  - `Papers.arxiv_2112_04280.setIntegral_discLikelihoodRatio_ge_le` and
    `Papers.arxiv_2112_04280.uniformIntegrable_discLikelihoodRatio`
    ([MartingaleConvergence.lean](Papers/arxiv_2112_04280/MartingaleConvergence.lean)): Prove the uniform supremum bound
    $\mathbb{E}_\mu[S_m \mathbf{1}_{\{S_m \ge M\}}] \le (K + e^{-1}) / \log M$ and deduce uniform
    integrability to complete Lemma 5.2.

## Source & Attribution

- **Title**: *A proof of Sanov's Theorem via discretizations*
- **Author(s)**: Rangel Baldasso, Roberto I. Oliveira, Alan Pereira, Guilherme Reis
- **Copyright**: Copyright © 2021 Rangel Baldasso, Roberto I. Oliveira, Alan Pereira, Guilherme Reis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04280v2 (`arXiv:2112.04280v2`); DOI: https://doi.org/10.1007/s10959-022-01174-0; Journal of Theoretical Probability (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, and formalizable remark in the compiled text of
  Sanov.tex
  (Sections 1–6, strictly preceding `\end{document}`, dated `2021-12-08` per
  `NOTICE`) is formalized on genuine
  `MeasureTheory.ProbabilityMeasure` spaces and Polish Borel spaces with zero `sorry`s.
- All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- The main theorem (`Papers.arxiv_2112_04280.sanov_theorem_hasLDP` and variants) is proved via
  the paper's discretization argument: finite-alphabet Sanov theorem pushed forward to nested
  tagged partitions, exponential equivalence (Lemma 4.4), martingale convergence of
  discretized likelihood ratios (Lemma 4.1), partition recovery and closed-ball entropy
  approximation (repaired Lemma 4.3), exponential tightness of Polish empirical measures, and
  subsequence compactness.
- Lean uses 0-based `ℕ` indexing, so sample count `n` and discretization scale `m` in the paper
  correspond to `n + 1` and `m + 1` in the Lean formalization (`1 / (m + 1 : ℝ)`).
- Three compiled-source discrepancies identified during formalization (the unrestricted `m₀` tail
  supremum in Lemma 4.3 / Eq. (6.1), the missing `m ≥ 9` condition in
  Eq. (4.16), and the omitted `-exp (-1)` negative-part term at line 468 in the proof of
  Lemma 5.2) are proved as explicit counterexamples in
  [Errata.lean](Papers/arxiv_2112_04280/Errata.lean), documented in `## Formalization Notes`, and incorporated in repaired
  form in [MartingaleConvergence.lean](Papers/arxiv_2112_04280/MartingaleConvergence.lean),
  [SupInfApprox.lean](Papers/arxiv_2112_04280/SupInfApprox.lean), and [SanovTheorem.lean](Papers/arxiv_2112_04280/SanovTheorem.lean).

## Section-to-Module Mapping

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | [arxiv_2112_04280.lean](Papers/arxiv_2112_04280/) | Re-exports all six submodules |
| Sections 1–2 (Eq. (1.1), Eq. (1.2), Definition 2.1, Section 2 coupling, Eq. (2.8), Lemma 2.3) | [Preliminaries.lean](Papers/arxiv_2112_04280/Preliminaries.lean) | `relEntropyVar`, `SatisfiesLDP`, `entropy_inequality`, `lemma_entropy_integral_formula`, `boundedLipDist_weak_metrization`, `boundedLipDist_le_expectation_min_dist_two` |
| Section 3 (Eq. (3.1), closed support, Lemma 3.1, Eq. (3.6), finite-space extension) | [Discretization.lean](Papers/arxiv_2112_04280/Discretization.lean) | `exists_compact_measure_compl_le`, `closed_support_reduction`, `hasLDP_map_subtypeVal_of_closedSupport`, `TaggedPartitionSeq`, `exists_taggedPartitionSeq`, `gaussianDiscretization`, `hasLDP_discEmpirical` |
| Section 4 (Lemma 4.1, Remark 4.2) & Section 5 (Lemma 5.1, Lemma 5.2) | [MartingaleConvergence.lean](Papers/arxiv_2112_04280/MartingaleConvergence.lean) | `boundedLipDist_discMeasure_le_div_of_sanovRate_le`, `TaggedPartitionSeq.discLikelihoodRatio`, `martingale_and_uniformIntegrable_discLikelihoodRatio`, `iSup_sanovRate_discMeasure_eq`, `sanovRate_map_finitePartitionProj_le` |
| Section 6 (recovery measure Eq. (6.6), Lemma 6.1) & repaired Lemma 4.3 | [SupInfApprox.lean](Papers/arxiv_2112_04280/SupInfApprox.lean) | `discRecoveryMeasure`, `exists_mem_boundedLipBall_sanovRate_le_of_liminf_lt`, `tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure`, `iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq` |
| Section 4 (Lemma 4.4, Eq. (4.8), Proposition 4.5, repaired Eq. (4.16), Proposition 4.6) & Theorem 1.1 | [SanovTheorem.lean](Papers/arxiv_2112_04280/SanovTheorem.lean) | `measure_boundedLipDist_empiricalMeasure_discEmpirical_gt_le`, `subseqRate_le_sanovRate`, `eq_bound_I_of_eight_le`, `sanovRate_le_subseqRate`, `sanov_theorem_hasLDP`, `sanov_theorem_satisfiesLDP`, `sanov_theorem_relEntropyVar` |
| Source discrepancies & adjusted formulations | [Errata.lean](Papers/arxiv_2112_04280/Errata.lean) | `erratum_supinf_gaussianReal`, `erratum_supinf_ge_sanovRate_scale_two`, `erratum_eq_bound_I_scale_two`, `three_div_le_inv_sqrt_iff`, `erratum_martingale_tail_bound_real`, `erratum_martingale_tail_bound_fullSupport`, `setIntegral_ge_le_of_mul_log` |
