# Regularized Identification with Internal Positivity Side-Information (`arXiv:2111.00407v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad Khosravi and Roy S. Smith, *Regularized Identification with
Internal Positivity Side-Information* (`arXiv:2111.00407v1`).

## Formalization Notes

The notes below record the compiled-LaTeX statement discrepancies encountered while formalizing
Mohammad Khosravi and Roy S. Smith, *Regularized Identification with Internal Positivity
Side-Information* (`arXiv:2111.00407v1`), together with the compiling counterexamples and repaired
Lean 4 statements verified under standard Lean axioms.

---

### 1. Upper Summation Index in Eqs. (59), (65), and (102)

- **Compiled TeX location (`arXiv:2111.00407v1`)**:
  - `sec_005_TowardsFiniteDim.tex`, lines 461–465
    (Eq. (59) in Theorem 16) and lines 554–555
    (Eq. (65)).
  - `sec_007_Extentions.tex`, lines 358–362 (Eq. (102)).
- **Note**:
  The first sum is printed as $\sum_{i=0}^{n_{\mathscr{D}}} x_i^{\mathrm{m}} L_{t_i}^u(\mathbb{k}_t)$
  (and $\sum_{i=0}^{n_{\mathscr{D}}} x_i L_{t_i}^u(\mathbb{k}_t)$ in Eq. (102)).
  However, the measurement dataset has $n_{\mathscr{D}}$ sampling instants indexed
  $0, \dots, n_{\mathscr{D}} - 1$, the parameter vector has length $n_{\mathscr{D}} + m + 1$
  (or $n_{\mathscr{D}} + n_g$ in Section 7.3) with $x_{n_{\mathscr{D}}}$ already multiplying
  $\mathbb{k}_0(t)$ in the second sum, and the paper's own proof expansions
  Eq. (64) (`sec_005_TowardsFiniteDim.tex`, line 541) and lines 549 and 681 sum
  only up to $n_{\mathscr{D}} - 1$.
- **Compiling counterexamples (`Papers/arxiv_2111_00407/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2111_00407.erratum_hm_rep_reconstructSeqVerbatim_ne`: on `RKHS.tcKernel (1 / 4)`
    with $n_{\mathscr{D}} = 1$, $m = 0$, $u = \delta_0$, $t_0 = 0$, $x = [0, 1]^\top$, and an
    extended schedule $t_{\mathrm{ext}} = [0, 0]$, `reconstructSeqVerbatim` evaluates to $2$ at
    $t = 0$, whereas `reconstructH` and `reconstructSeq` evaluate to $1$.
  - `Papers.arxiv_2111_00407.erratum_g_rep_zsrReconstructSeqVerbatim_ne`: on a finitely
    supported kernel $K(s, t) = \mathbf{1}_{s = 0 \land t = 0}$ (`IsSupportedBefore K 1`) with
    $n_{\mathscr{D}} = 1$, $n_g = 1$, $u = \delta_0$, $t_0 = 0$, and $x = [0, 1]^\top$,
    `zsrReconstructSeqVerbatim` evaluates to $2$ at $t = 0$, whereas `zsrReconstructSeq` evaluates
    to $1$.
- **Formalized statement**:
  `reconstructH`, `reconstructSeq` (`Defs.lean`), and `zsrReconstructSeq`
  (`ZeroSpectralRadius.lean`) sum over `Fin n_D` ($i = 0, \dots, n_{\mathscr{D}} - 1$), matching
  `thm_rep_posi_id_general`, `thm_rep_posi_id`, `prp_rep_posi_id_NUP`, `prp_rep_posi_id_SNP`,
  and `zsr_rep_posi_id`.

---

### 2. Diagonal Kernel Relaxation Remark (Remark 3) for $\mathbb{k}_{\mathrm{DC}}$

- **Compiled TeX location (`arXiv:2111.00407v1`)**:
  `sec_005_TowardsFiniteDim.tex`, lines 746–748 (Remark 3
  following Theorem 19).
- **Note**:
  Remark 3 asserts that for both $\mathbb{k}_{\mathrm{TC}}$ and $\mathbb{k}_{\mathrm{DC}}$,
  Assumption 1 (`KernelDominated`) can be relaxed to
  $|\mathbb{k}(t, t)| \le \rho_{\mathrm{d}}^t$ (with $\rho_{\mathrm{d}} \in (0, \rho)$) for all
  $t \in \mathbb{Z}_+$ while preserving the single-step horizon bound
  $m^* \le t_{n_{\mathscr{D}} - 1} - \underline{t} + 1$.
  - For $\mathbb{k}_{\mathrm{TC}}(\beta)(s, t) = \beta^{\max(s, t)}$, the diagonal bound
    $\beta^t \le \rho_{\mathrm{d}}^t$ forces $\beta \le \rho_{\mathrm{d}} < \rho$, so the
    single-step bound holds (`FiniteDimensionalQP.mStar_le_algInitHorizon_tcKernel_of_diag_le`,
    strictly beyond `KernelDominated` as witnessed by `tcKernel_quarter_half_strict_remark_witness`).
  - For $\mathbb{k}_{\mathrm{DC}}(\beta, \gamma)(s, t) = \beta^{(s+t)/2} \gamma^{|s-t|}$, the
    diagonal is $\mathbb{k}_{\mathrm{DC}}(t, t) = \beta^t$, whereas tail entries ($s > m$) scale
    as $(\sqrt{\beta} \gamma)^{s - m}$. Whenever $\beta \le \rho_{\mathrm{d}} < \rho < \sqrt{\beta} |\gamma|$,
    the diagonal condition $|\mathbb{k}_{\mathrm{DC}}(t, t)| \le \rho_{\mathrm{d}}^t$ holds even
    though tail decay is slower than $\rho^s$.
- **Compiling counterexample (`Papers/arxiv_2111_00407/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2111_00407.erratum_dc_diag_relaxation_counterexample`: with $\beta = 1/4$,
  $\gamma = 1$, $\rho_{\mathrm{d}} = 1/3$, $\rho = 2/5$, and $D = (u = \delta_0, t = [0], y = [0])$,
  all hypotheses `DomPoleExciting D ρ`, `VanishesBefore D.u 0`, and
  $|\mathbb{k}_{\mathrm{DC}}(t, t)| = (1/4)^t \le (1/3)^t$ hold (while `KernelDominated` fails
  since $1/2 = \sqrt{\beta}|\gamma| > \rho = 2/5$), yet for *every* truncation horizon
  $m \in \mathbb{N}$ (including `algInitHorizon D.t 0 = 1`), `optSolTrunc` has `J_inf = ⊤`,
  differs from `optSolInf`, and produces a negative synthesized impulse entry (so no threshold $m^*$
  exists).
- **Formalized statement**:
  `FiniteDimensionalQP.lean` establishes the diagonal relaxation for $\mathbb{k}_{\mathrm{TC}}$
  (`mStar_le_algInitHorizon_tcKernel_of_diag_le`) and the sharp tail condition
  $\sqrt{\beta} |\gamma| \le \rho_{\mathrm{d}} < \rho$ for $\mathbb{k}_{\mathrm{DC}}$
  (`mStar_le_algInitHorizon_dcKernel_of_sqrt_mul_abs_le`).

---

### 3. Excitation Assumption in Theorem 20

- **Compiled TeX location (`arXiv:2111.00407v1`)**:
  `sec_007_Extentions.tex`, line 101 (Theorem 20).
- **Note**:
  Theorem 20 cites Assumption 2 (`DomPoleExciting D ρ`, i.e.
  $L_{t_i}^u(f_{\rho, 0}) \ne 0$ for some $i$). For multiplicity $n \ge 2$, the top scalar
  coefficient $a \ge a_{\min}$ is not regularized by $\varepsilon \|\mathbf{a}\|^2$ in
  Eqs. (90) and (92), and multiplies
  $f_{\rho, n - 1}(t) = t^{n - 1} \rho^t$. When $L_{t_i}^u(f_{\rho, n - 1}) = 0$ for all $i$
  (for instance, $t_0 = 0$ with $u = \delta_0$), `DomPoleExciting D ρ` can hold while $a$ is
  completely unconstrained by both the objective and the finite-horizon positivity inequalities
  once the lower-order modes make the impulse response nonnegative.
- **Compiling counterexample (`Papers/arxiv_2111_00407/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2111_00407.erratum_nup_domPoleExciting_insufficient`: for $n = 2$, $\rho = 1/2$,
  $a_{\min} = 1$, $\lambda = 1$, $\varepsilon = 1$, $K = \mathbb{k}_{\mathrm{TC}}(1/16)$,
  $u = \delta_0$, $t = [0]$, and $y = [1]$, `DomPoleExciting D (1 / 2)` and all stated assumptions
  of Theorem 20 hold while `TopPolyModeExciting D (1 / 2) 2` fails; for every
  horizon $m \in \mathbb{N}$ and every $a \ge 1$, `(a, fun _ ↦ 1 / 3, (1 / 3) • seqKerFun H 0)`
  is an optimal solution of `J_trunc_NUP`, `J_F_NUP`, and `nupQPObjective`, giving a counterexample to uniqueness.
- **Formalized statement**:
  `NonSimplePoleQP.prp_rep_posi_id_NUP` replaces `DomPoleExciting D ρ` with
  `TopPolyModeExciting D ρ n` ($\exists i,\, L_{t_i}^u(f_{\rho, n - 1}) \ne 0$), which reduces
  to `DomPoleExciting D ρ` when $n = 1$ (`NonSimplePole.topPolyModeExciting_one_iff`).

---

### 4. `liminf` vs. `lim` in Eq. (93) (Multiple Simple Dominant Poles)

- **Compiled TeX location (`arXiv:2111.00407v1`)**:
  `sec_007_Extentions.tex`, lines 171 (Eq. (93)) and
  176–177.
- **Note**:
  Eq. (93) defines $\mathscr{P}_\rho^{(n)}$ using
  $\liminf_{t \to \infty} \rho^{-t} |h_t| = 0$ instead of $\lim_{t \to \infty} \rho^{-t} h_t = 0$
  (contrast the $\lim_{t \to \infty} \rho^{-t} g_t = a$ and $\lim_{t \to \infty} \rho^{-t} h_t = 0$
  conditions in Section 4 and Section 7.1, line 46). Under the
  `liminf` condition, a subsequence $h_{2k+1} = 0$ forces $\liminf_{t \to \infty} \rho^{-t}|h_t| = 0$
  while even indices $h_{2k}$ can carry slower-decaying nonnegative modes that violate internal
  positivity and prevent $n = 1$ reduction to $\mathscr{P}_\rho$.
- **Compiling counterexample (`Papers/arxiv_2111_00407/ErrataCyclicCounterexample.lean`)**:
  `Papers.arxiv_2111_00407.erratum_cyclicDomPoleSetVerbatim_counterexample`: for $\rho = 1/4$ and
  $n = 1$, the finite-Hankel-rank nonnegative $\ell^1$ sequence
  $g_t = (1/4)^t + \mathbf{1}_{2 \mid t} (3/4)^t (1 + \cos(2\pi \sqrt{2}\, t))$ belongs to
  `cyclicDomPoleSetVerbatim (1 / 4) 1`, fails `simpleDomPoleSet (1 / 4)`, and is not internally
  positive (`g ∉ intPosSet`), giving a counterexample to both $\mathscr{P}_\rho^{(1)} = \mathscr{P}_\rho$ (line 176)
  and $\mathscr{P}_\rho^{(n)} \subseteq \mathscr{P}$ (line 177).
- **Formalized statement**:
  `MultipleSimplePoles.cyclicDomPoleSet` requires `Filter.Tendsto (fun t ↦ h t / ρ ^ t) Filter.atTop
  (nhds 0)`, yielding `cyclicDomPoleSet_one_eq_simpleDomPoleSet` and
  `cyclicDomPoleSet_subset_intPosSet`.

---

### 5. Data-Fit Residual Sign Discrepancy in Theorem 21 and Eq. (100)

- **Compiled TeX location (`arXiv:2111.00407v1`)**:
  `sec_007_Extentions.tex`, line 289
  (Eq. (100) in Theorem 21).
- **Note**:
  The QP data-fit residual is printed as
  $\|\mathbf{y} - B^{\mathrm{r}} \mathbf{a}^{\mathrm{r}} - B^{\mathrm{i}} \mathbf{a}^{\mathrm{i}}
  - [O\ L] x\|^2$ with a minus sign on $B^{\mathrm{i}} \mathbf{a}^{\mathrm{i}}$. Because the
  cyclotomic dominant mode is $f_t = \sum_{k=0}^{n-1} (a_k^{\mathrm{r}} f_{\rho, k}^{\mathrm{r}}(t)
  - a_k^{\mathrm{i}} f_{\rho, k}^{\mathrm{i}}(t))$ (lines 183, 203), the empirical loss residual is
  $\mathbf{y} - B^{\mathrm{r}} \mathbf{a}^{\mathrm{r}} + B^{\mathrm{i}} \mathbf{a}^{\mathrm{i}}
  - [O\ L] x$ with a plus sign on $B^{\mathrm{i}} \mathbf{a}^{\mathrm{i}}$. Since negating
  $\mathbf{a}^{\mathrm{i}}$ leaves the DFT equality and $\liminf$ inequality constraints invariant,
  the verbatim QP objective systematically flips the sign of the optimal imaginary weights whenever
  $\mathbf{a}^{\mathrm{i},*} \ne 0$.
- **Compiling counterexample (`Papers/arxiv_2111_00407/ErrataSnpQPCounterexample.lean`)**:
  `Papers.arxiv_2111_00407.erratum_snpQPObjectiveVerbatim_counterexample`: with $n = 3$,
  $\rho = 1/2$, $a_{\min} = 1$, $\lambda = 10000$, $\varepsilon = 1$,
  $K = \mathbb{k}_{\mathrm{TC}}(1/16)$, $u = \delta_0$, $t = [0, 1]$, and $y = [1, 20]$, for
  *every* horizon $m \in \mathbb{N}$:
  1. the optimal `aIm_s` for `snpQPObjective` satisfies `aIm_s ≠ 0`;
  2. `(aRe_s, -aIm_s, x_s)` is feasible and uniquely minimizes `snpQPObjectiveVerbatim` (up to
     `reconstructH`); and
  3. `(aRe_s, -aIm_s, x_s)` has strictly larger `snpQPObjective` than `(aRe_s, aIm_s, x_s)` and
     fails optimality for `snpQPObjective`, `J_trunc_SNP`, and `J_F_SNP`.
- **Formalized statement**:
  `MultipleSimplePolesDFT.snpQPObjective` uses `+ matBi D ρ n *ᵥ aIm`, matching
  `snpEmpiricalLoss` and `MultipleSimplePolesQP.prp_rep_posi_id_SNP`.

## Source & Attribution

- **Title**: *Regularized Identification with Internal Positivity Side-Information*
- **Author(s)**: Mohammad Khosravi, Roy S. Smith
- **Copyright**: Copyright © 2021 Mohammad Khosravi, Roy S. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00407 (`arXiv:2111.00407v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled definitions, lemmas, propositions, theorems, corollaries, and
  proofs across Sections 3–7 and Appendices A.1–A.3 of `arXiv:2111.00407v1`, together with the
  Section 8.1 benchmark impulse response (`monteCarloImpulse` and its internal positivity in
  `PositiveRealization.lean`).
- **Out-of-scope empirical/experimental items**: Empirical Monte Carlo tables
  (`tbl:example_1_bias_variance`), experimental DAISY heating-system dataset evaluations
  (`ssec:heating`, `tbl:example_2_R2_fit`), MATLAB/`CVX`/`bayesopt` software configuration details,
  and experimental data/plot figures (`boxplot.pdf`, `heatexp.pdf`, `data.pdf`, `test_data.pdf`) in
  Section 8 (`sec_008_Numerics.tex`) are empirical evaluations rather than formal mathematical
  theorems.
- **Formalization notes**: Five compiled-source mathematical discrepancies (Eqs. (59), (65), and
  (102) upper indices, Remark 3 DC diagonal relaxation, Theorem 20 top-mode excitation, Eq. (93)
  `liminf` vs. `lim`, and Theorem 21 / Eq. (100) data-fit sign) are documented with repairs and
  compiling counterexamples in `## Formalization Notes`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2111_00407` under
[`Papers/arxiv_2111_00407.lean`](Papers/arxiv_2111_00407/):

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §§ 3–6 | `IdentificationData`, `extPosSet`, `intPosSet`, `AugmentedRKHS`, `J_F`, `J_inf`, `J_trunc`, `KernelDominated`, `DomPoleExciting`, `VanishesBefore`, `qpObjective`, `algInitHorizon`, `posiIDIter` |
| `PositiveRealization.lean` | § 4, App. A.1–A.2, § 8.1 | `thm_ex_pos`, `thm_kronecker`, `thm_in_pos`, `thm_in_pos_ex_pos`, `exampleCosineImpulse_separates_positivity`, `thm_pos_real`, `cor_dom_pole_simple`, `thm_denseness_IP_EP`, `thm_kernel_to_RKHS_def`, `thm_kernel_to_RKHS_unique`, `thm_opt_h_rank`, `monteCarloImpulse_mem_intPosSet` |
| `InfiniteOptimization.lean` | § 5.1 (Part 1) | `strictConvexOn_regObjective`, `existsUnique_minimizer_on_closed_convex`, `thm_J_sol`, `optSolInf`, `thm_Jm_sol`, `optSolTrunc` |
| `HorizonTruncation.lean` | § 5.1 (Part 2) | `exists_min_empiricalLoss_zero`, `m0Bound_decay_le`, `thm_Jm_star_sol`, `mStar`, `cor_m_star`, `cor_rem_ul_s`, `isPosiIDStopping_optSolTrunc_iff_upTo` |
| `RepresenterBridge.lean` | §§ 5.2, 7 | `exists_scaled_decay_realization`, `augFeatureVec`, `reconstructH_causalReadout`, `reconstructH_eval_pos`, `reconstructH_norm_sq`, `hasFiniteHankelRank_reconstructH` |
| `FiniteDimensionalQP.lean` | §§ 5.2, 6, App. A.3 | `thm_rep_thm`, `thm_rep_posi_id_general`, `thm_rep_posi_id`, `rem_OLK_at_rest`, `thm_kernel_TC_DC_SS_are_FHR`, `thm_rank_Hankel`, `thm_mstar_TC`, `alg_posiID_terminates`, `alg_posiID_single_step_tc_dc`, `posiID_joint_nonvacuity` |
| `NonSimplePole.lean` | § 7.1 (Setup) | `polyMode`, `nupDominantMode`, `nupPosSet`, `nupPosSet_one_eq_simpleDomPoleSet`, `nupPosSet_subset_intPosSet`, `TopPolyModeExciting`, `topPolyModeExciting_one_iff` |
| `NonSimplePoleQP.lean` | § 7.1 (QP) | `nupQPObjective_eq_regObjective`, `isNUPQPFeasible_iff_trunc`, `prp_rep_posi_id_NUP`, `nup_two_joint_nonvacuity` |
| `MultipleSimplePoles.lean` | § 7.2 (Cones) | `snpDominantMode`, `cyclicDomModeSet`, `cyclicDomPoleSet`, `mem_cyclicDomModeSet_iff_periodic`, `cyclicDomPoleSet_one_eq_simpleDomPoleSet`, `cyclicDomPoleSet_subset_intPosSet` |
| `MultipleSimplePolesDFT.lean` | § 7.2 (DFT) | `dft_matrix_orthogonality`, `snp_dft_existsUnique`, `snp_liminf_ge_iff_matVr_add_matVi_ge`, `snp_ereal_liminf_ge_iff_matVr_add_matVi_ge`, `snpQPObjective_eq_regObjective` |
| `MultipleSimplePolesQP.lean` | § 7.2 (QP) | `prp_rep_posi_id_SNP`, `snp_three_joint_nonvacuity` |
| `ZeroSpectralRadius.lean` | § 7.3 | `zsr_minimal_nilpotent_iff_eventually_zero`, `zsr_zeroSpectralRadius_characterization`, `IsSupportedBefore`, `zsr_rep_posi_id`, `zsr_joint_nonvacuity` |
| `ErrataCyclicCounterexample.lean` | § 7.2 Note 4 | `erratum_cyclicDomPoleSetVerbatim_counterexample` |
| `ErrataSnpQPCounterexample.lean` | § 7.2 Note 5 | `erratum_snpQPObjectiveVerbatim_counterexample` |
| `ErrataCounterexamples.lean` | §§ 5, 7 formalization notes 1–3 | `erratum_hm_rep_reconstructSeqVerbatim_ne`, `erratum_g_rep_zsrReconstructSeqVerbatim_ne`, `erratum_dc_diag_relaxation_counterexample`, `erratum_nup_domPoleExciting_insufficient` |

## Shared Library Modules (`PaperLib`)

Paper-independent reproducing kernel and positive linear system prerequisites live in:

- `PaperLib.Analysis.PositiveDefinite.StableKernel.Basic`: sequence RKHS (`RKHS.IsSeqRKHS`,
  `RKHS.seqKerFun`) and stability (`RKHS.IsStableKernel`).
- `PaperLib.Analysis.PositiveDefinite.StableKernel.DecayKernels`: Mercer, stability, and
  finite-Hankel-rank proofs for `RKHS.tcKernel`, `RKHS.dcKernel`, and `RKHS.ssKernel`.
- `PaperLib.Analysis.PositiveDefinite.StableKernel.Representer`: monotone finite-dimensional
  subspace representer theorem on $\mathbb{R} \cup \{+\infty\}$.
- `PaperLib.Optimization.Control.PositiveSystem.Defs`: discrete-time causal SISO
  `PositiveSystem.LinearStateSpace`, `PositiveSystem.causalReadout`,
  `PositiveSystem.IsExternallyPositive`, and `PositiveSystem.IsInternallyPositive`.
- `PaperLib.Optimization.Control.PositiveSystem.Hankel`: Hankel operator
  `PositiveSystem.hankelCLM`, finite Hankel rank, and Kronecker minimal realizations.
- `PaperLib.Optimization.Control.PositiveSystem.DominantPole`: shift, finite-support, and
  simple dominant-pole positive realization theorem.
- `PaperLib.Optimization.Control.PositiveSystem.Rationality`: rational generating series
  equivalence (`PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries`), finite
  support (`RKHS.IsFinitelySupportedKernel`), finite Hankel rank
  (`RKHS.IsFiniteHankelRankKernel`), and zero-spectral-radius nilpotency equivalence.
- `PaperLib.Optimization.Control.PositiveSystem.ModalDominantPole`: higher-multiplicity and
  cyclotomic dominant-pole realizations plus the irrational-frequency cosine obstruction.
