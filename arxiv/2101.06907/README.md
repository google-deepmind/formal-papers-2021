# Quartic Perturbation-based Outage-constrained Robust Design in Two-hop One-way Relay Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni, Jiaying Li, and Anthony Man-Cho So,
*"Quartic Perturbation-based Outage-constrained Robust Design in Two-hop One-way Relay Networks"*,
`arXiv:2101.06907v1` (2021).

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing Sissi Xiaoxiao Wu,
Sherry Xue-Ying Ni, Jiaying Li, and Anthony Man-Cho So, *"Quartic Perturbation-based
Outage-constrained Robust Design in Two-hop One-way Relay Networks"*, `arXiv:2101.06907v1`
(`Outage_Constrained_BF.tex`). Compiling Lean 4 counterexamples on
canonical carriers satisfying the paper's standing assumptions are provided in
`Papers/arxiv-2101.06907/Errata.lean`.

### 1. Theorem 1(b), Eq. `(15)` — Lifted Vector Argument and `a_0(x) > 0` Boundary

- **Compiled source location (`arXiv:2101.06907v1`)**: `Outage_Constrained_BF.tex`, Section III.A,
  Theorem 1(b), Eq. `(15)` (line 250), and Appendix A (lines 1222–1236).
- **Note**:
  1. Equation `(15)` writes `a_0(x) \ge c(\rho) \|U^{1/2} x\|`, where `x \in \mathbb{C}^n` and
     `U \in \mathbb{C}^{|S| \times |S|}` (`|S| = 1 + m + m^2 + m^3 + m^4`). In Appendix A
     (lines 1226 and 1230) and in applications `(16)` and `(18)`, the matrix square root `U^{1/2}` acts on the
     lifted affine coefficient vector `v(x) \in \mathbb{C}^{|S|}` from Theorem 1(a), i.e.,
     `\|U^{1/2} v(x)\|_2`.
  2. At the boundary where `v(x) = 0` and `a_0(x) = 0`, the non-strict inequality
     `a_0(x) \ge c(\rho) \|U^{1/2} v(x)\|_2` holds as `0 \ge 0`, whereas `f(x, \xi) = 0` gives
     `\Pr(f(x, \xi) \ge 0) = 1 > \rho` for every `\rho \in (0, 1)`. The proof in Appendix A
     (line 1222) applies Markov's inequality `\Pr(|\bar{f}| \ge t) \le \mathbb{E}[|\bar{f}|^q] / t^q`
     at threshold `t \le a_0(x)`, which requires `t > 0` (`a_0(x) > 0`).
- **Counterexample**: `Papers.arxiv_2101_06907.erratum_thm1_eq15_zero_margin_counterexample` in
  `Papers/arxiv-2101.06907/Errata.lean` constructs a non-constant real-valued affine chaos model
  `f(x, \xi) = -\mathrm{Re}(x_0) + \mathrm{Re}(x_0) \xi_0` (`n = 1, m = 1`) at `x = 0` and
  `\rho = 1/2`, satisfying `\mathrm{Im}\,f(x, \xi) = 0` for all `x \in \mathbb{C}` and
  `\xi \in \mathbb{R}` together with `c(1/2) \|U^{1/2} v(0)\|_2 = 0 \le \mathrm{Re}\,a_0(0) = 0`,
  while `\Pr(\mathrm{Re}\,f(0, \xi) \ge 0) = 1 > 1/2`.
- **Formalized statement**: `Papers.arxiv_2101_06907.thm1_soc_safe_repaired` in
  `Papers/arxiv-2101.06907/MomentTheorem.lean` states the SOC bound with `\|U^{1/2} v(x)\|_2` and
  `0 < \mathrm{Re}\,a_0(x)`. In the relay optimization formulations `(16)` and `(18)`, strict
  positivity `0 < a_0(W)` holds automatically for every feasible `W` without adding a separate
  constraint (`Papers.arxiv_2101_06907.IsM4Feasible.a0Coeff_pos` and
  `Papers.arxiv_2101_06907.IsM2Feasible.a0Coeff_pos`).

### 2. Tables I and II — Diagonal Entries `U_{(i,i),(i,i)}` and `U^{\mathrm{quad}}_{(i,i),(i,i)}`

- **Compiled source location (`arXiv:2101.06907v1`)**: `Outage_Constrained_BF.tex`, Section III.A,
  Table I (line 330, coefficients `C_1(i)`–`C_9(i)` at lines 366–375) and
  Section III.B, Table II (line 528, coefficients `C_1(i)`–`C_9(i)` at
  lines 442–451).
- **Note**: For `1 \le i = j = k = \ell \le L`, both Table I and Table II write
  `\sum_{m=1}^9 C_m(i) C_m(i)^*` for `\mathbb{E}[|M(x, y)_{i,i}|^2]`. In `M(x, y)_{(i,i)}`, the
  terms multiplying `|x_i|^2 = x_i x_i^*` and `|y_i|^2 = y_i y_i^*` have nonzero mean (`1`) and
  nonzero centered variance (`\mathbb{E}[(|x_i|^2 - 1)^2] = \mathbb{E}[(|y_i|^2 - 1)^2] = 1` for
  `x_i, y_i \sim \mathcal{CN}(0, 1)`). Grouping those expectations into `C_1(i)`–`C_4(i)` and
  `C_9(i)` accounts for projections onto `{1, x_i, x_i^*, y_i, y_i^*, x_i y_i^*, x_i y_i,
  x_i^* y_i^*, x_i^* y_i}` (which yields exact cross-entries for `(i, j) \ne (k, \ell)` and for
  off-diagonal `i \ne j`), but omits the orthonormal basis modes involving `|x_i|^2 - 1` and
  `|y_i|^2 - 1` on the `(i, i), (i, i)` entry:
  - In Table I (fourth-order method), 7 orthonormal modes (`m = 9..15` in `m4CoeffC`:
    `|y_i|^2 - 1`, `|x_i|^2 - 1`, `(|x_i|^2 - 1)(|y_i|^2 - 1)`, `x_i(|y_i|^2 - 1)`,
    `x_i^*(|y_i|^2 - 1)`, `(|x_i|^2 - 1)y_i^*`, `(|x_i|^2 - 1)y_i`) are omitted on `(i, i), (i, i)`.
  - In Table II (second-order method), 2 orthonormal modes (`m = 9..10` in `m2CoeffC`:
    `|y_i|^2 - 1` and `|x_i|^2 - 1`) are omitted on `(i, i), (i, i)`.
- **Counterexample**:
  `Papers.arxiv_2101_06907.erratum_table1_and_table2_diagonal_variance_counterexample` in
  `Papers/arxiv-2101.06907/Errata.lean` evaluates both formulas on the admissible two-relay
  complex-channel network `sampleRelayNetwork` at `\gamma = 1` and rank-one beamforming matrix
  `W = w w^H` (`w = [1, 0]^T`), proving that `\mathrm{vec}(W)^H U^{\mathrm{table}} \mathrm{vec}(W)`
  strictly underestimates `\mathbb{E}[\|\langle W, M(x, y) \rangle_F\|^2]` for both Table I and
  Table II.
- **Formalized statement**: `Papers.arxiv_2101_06907.U4Matrix`
  (`matrixMomCov_M4Matrix_eq`, `U4Matrix_sub_U4TableMatrix_apply`, and
  `U4Matrix_sub_U4TableMatrix_diag_re_pos` in `Papers/arxiv-2101.06907/MomentMethodM4.lean`) and
  `Papers.arxiv_2101_06907.U2Matrix` (`matrixMomCov_M2Matrix_eq` and
  `U2Matrix_sub_U2TableMatrix_apply` in `Papers/arxiv-2101.06907/MomentMethodM2.lean`) include the
  full 16-term and 11-term diagonal sums so that `U = \mathbb{E}[\mathrm{vec}(M)\mathrm{vec}(M)^H]`
  holds entrywise.

### 3. Proof of Theorem 2, Eq. `(22)` — Off-Diagonal Coefficient in `\mathbb{E}[Q(\xi)^2]`

- **Compiled source location (`arXiv:2101.06907v1`)**: `Outage_Constrained_BF.tex`, Section V,
  proof of Theorem 2, lines 742–745 and Eq. `(22)` (line 749); also Theorem 2 statement line 719
  (`\lambda I_{4L} - A \succeq 0` for `A \in \mathbb{R}^{m \times m}`).
- **Note**: For symmetric `A \in \mathbb{R}^{m \times m}`, expanding
  `\mathbb{E}[(\xi^T A \xi + a^T \xi)^2]` under `\xi \sim \mathcal{N}(0, I_m)` gives, for each
  ordered pair `i \ne j`, both `(k, l) = (i, j)` and `(k, l) = (j, i)` in
  `\sum_{i,j,k,l} a_{ij} a_{kl} \mathbb{E}[\xi_i \xi_j \xi_k \xi_l]`, contributing
  `a_{ij}^2 + a_{ij} a_{ji} = 2 a_{ij}^2` rather than `a_{ij}^2`. Consequently,
  `\mathbb{E}[Q(\xi)^2] = \|a\|_2^2 + 2\|A\|_F^2 + (\mathrm{tr}(A))^2`, which exceeds the display
  `\|a\|_2^2 + \|A\|_F^2 + (\mathrm{tr}(A))^2 + \sum_{i=1}^m a_{ii}^2` at lines 744 and 749 by
  `\sum_{i \ne j} a_{ij}^2` (and in Theorem 2 line 719, the identity matrix has dimension `m` rather
  than `4L`). Because `2\|A\|_F^2 \ge \|A\|_F^2`, the lower bound at Eq. `(24)` (line 758)
  and Theorem 2's relative tightness conclusion remain valid.
- **Counterexample**: `Papers.arxiv_2101_06907.erratum_thm2_eq22_offdiag_moment_counterexample` in
  `Papers/arxiv-2101.06907/Errata.lean` takes `m = 2`, symmetric `A = \begin{psmallmatrix} 0 & 1 \\
  1 & 0 \end{psmallmatrix}`, and `a = e_1`, showing `\mathbb{E}[Q(\xi)^2] = 5` whereas the formula
  at lines 744 and 749 evaluates to `3`.
- **Formalized statement**: `Papers.arxiv_2101_06907.integral_gaussQuadLin_sq`,
  `Papers.arxiv_2101_06907.integral_gaussQuadLin_sq_eq_paper_display_add_offDiag`, and
  `Papers.arxiv_2101_06907.thm2_moment_implies_bernstein` in
  `Papers/arxiv-2101.06907/TightnessAnalysis.lean`.

## Source & Attribution

- **Title**: *Quartic Perturbation-based Outage-constrained Robust Design in Two-hop One-way Relay Networks*
- **Author(s)**: Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni, Jiaying Li, Anthony Man-Cho So
- **Copyright**: Copyright © 2021 Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni, Jiaying Li, Anthony Man-Cho So (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06907 (`arXiv:2101.06907v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, optimization problem formulations, intermediate lemmas, theorems, and
proofs in Sections II–V and Appendix A of `arXiv:2101.06907v1` are formalized inside
`namespace Papers.arxiv_2101_06907` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms and zero external megatheorems:

- **Shared Gaussian probability foundations**:
  - `PaperLib/Probability/Malliavin/IsonormalChaos/PolynomialHypercontractivity.lean`: Janson
    (1997, Theorem 5.10) moment hypercontractivity `𝔼[|P(ξ)|^q]^{1/q} ≤ (q - 1)^{d/2} 𝔼[|P(ξ)|^2]^{1/2}`
    for multivariate Gaussian polynomials of total degree `≤ d` and its quartic specialization
    (Lemma 1).
  - `PaperLib/Probability/Concentration/GaussianQuadraticBernstein.lean`: Wang–So–Chang–Ma
    (2014, Lemma 02) sub-gamma MGF and Bernstein-type right-tail bounds for indefinite symmetric
    Gaussian quadratic-plus-linear forms `Z^T A Z + a^T Z` under `Z ~ N(0, I_m)`.
- **Empirical simulation section**: Section VI (Monte Carlo simulation plots and rank/feasibility
  tables) and the heuristic post-SDR Gaussian randomization commentary in Remark 1 are
  numerical/algorithmic commentary rather than formal theorem statements.
- **Weight conjugation convention**: Eqs. `(2)`–`(3)` write `y(t) = g^H Diag(w) r(t)` with `w`,
  whereas the SNR display and Eq. `(4)` write `f ⊙ g^*` with `w^*`; `relaySNR` and `quarticFormQ`
  follow the SNR/matrix convention consistently.
- **Source discrepancies**: Three minor formula/boundary discrepancies in `arXiv:2101.06907v1`
  (Eq. `(15)` vector argument and `a_0(x) > 0` boundary; Tables I & II `(i, i), (i, i)` variance
  entries; and the off-diagonal coefficient in Eq. `(22)` inside the proof of Theorem 2) are
  repaired and accompanied by compiling counterexamples in `Papers/arxiv-2101.06907/Errata.lean`;
  see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2101.06907v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Eqs. `(1)`–`(3)`) | `Papers/arxiv-2101.06907/Defs.lean` | `RelayNetwork`, `RelayNetwork.Admissible`, `relayReceivedSignal`, `relayTransmitSignal`, `destReceivedSignal`, `expected_relayTransmitPower_eq`, `expected_destReceived_normSq_eq`, `stdComplexGaussian`, `channelPerturbMeasure` |
| Section II (Eqs. `(4)`–`(9)`) | `Papers/arxiv-2101.06907/SystemModel.lean` | `signalLinkMatrix`, `noiseLinkMatrix`, `snrNumMatrix`, `snrDenMatrix`, `relayPowerMatrix`, `expectedRelayPowerMatrix`, `relaySNR`, `quarticFormQ`, `relaySNR_le_iff_quarticFormQ_nonneg`, `IsOutageFeasibleVec`, `IsOutageFeasibleMat`, `isOutageFeasibleVec_iff_vecMulVec`, `sdr_relaxation_sound`, `a0Coeff` |
| Sections III–IV Gaussian pushforward & moments | `Papers/arxiv-2101.06907/GaussianRealification.lean`, `Papers/arxiv-2101.06907/TwoHopBasis.lean` | `PerturbIdx`, `perturbToReal`, `hasLaw_perturbToReal`, `HopBasisIdx`, `twoHopBasis`, `integral_twoHopBasis_mul_conj`, `integral_sum_twoHopBasis_mul_conj`, `bessel_single_twoHopBasis_le` |
| Section III.A Theorem 1 & Appendix A (Eqs. `(10)`–`(15)`) | `Papers/arxiv-2101.06907/MomentTheorem.lean` | `qRho`, `cRho`, `qRho_hypercontractivity_bound`, `QuarticChaosModel`, `thm1_part_a`, `quartic_chaos_moment_bound`, `thm1_part_b_repaired`, `thm1_soc_safe_repaired`, `matrixMomCov`, `matrixInner_moment_soc_safe` |
| Section III.A Fourth-order moment SDR (Problem `(16)`, Table I) | `Papers/arxiv-2101.06907/MomentMethodM4.lean` | `M4Matrix`, `quarticFormQ_eq_m4`, `m4CoeffC`, `m4CoeffD`, `U4Matrix`, `U4TableMatrix`, `matrixMomCov_M4Matrix_eq`, `U4Matrix_sub_U4TableMatrix_apply`, `IsM4Feasible`, `IsM4Feasible.a0Coeff_pos`, `IsM4Feasible.safe_of_admissible` |
| Section III.B Second-order moment SDR (Eq. `(17)`, Problem `(18)`, Table II) | `Papers/arxiv-2101.06907/MomentMethodM2.lean` | `M2Matrix`, `fQuad_eq_m2`, `m2CoeffC`, `m2CoeffD`, `U2Matrix`, `U2TableMatrix`, `matrixMomCov_M2Matrix_eq`, `U2Matrix_sub_U2TableMatrix_apply`, `IsM2Feasible`, `IsM2Feasible.a0Coeff_pos`, `IsM2Feasible.safe_of_admissible` |
| Section IV Bernstein-type SDR (Eq. `(19)`, Problem `(20)`) | `Papers/arxiv-2101.06907/BernsteinMethod.lean` | `fQuad`, `sXi`, `vXi`, `b2MatK1`, `b2MatK2`, `b2MatK3`, `b2MatK4_1`, `b2MatK4_2`, `b2MatR`, `b2MatRBar`, `fQuad_eq_neg_b2Quad`, `IsB2Feasible`, `IsB2Feasible.delta_pos`, `IsB2Feasible.safe_of_admissible` |
| Section V Relative tightness (Theorem 2, Eqs. `(21)`–`(26)`) | `Papers/arxiv-2101.06907/TightnessAnalysis.lean`, `Papers/arxiv-2101.06907/RelayTightness.lean` | `gaussQuadLin`, `integral_gaussQuadLin_sq`, `IsQuadMomentFeasible`, `IsQuadBernsteinFeasible`, `thm2_moment_implies_bernstein`, `exists_quadBernstein_not_quadMoment`, `IsM2Feasible.to_isB2Feasible`, `IsM2Feasible.exists_isB2Feasible` |
| Source discrepancy counterexamples | `Papers/arxiv-2101.06907/Errata.lean` | `erratum_thm1_eq15_zero_margin_counterexample`, `erratum_table1_and_table2_diagonal_variance_counterexample`, `erratum_thm2_eq22_offdiag_moment_counterexample` |
