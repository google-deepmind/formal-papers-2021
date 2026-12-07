# Joint Delay and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2111.10365v4` (`main.tex`, updated 2023-01-21), proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero
`sorry`, zero open-conjecture hypotheses, and zero additional axioms. All paper-specific
declarations reside in `namespace Papers.arxiv_2111_10365`.

## Formalization Notes

The following discrepancies were identified when formalizing the compiled LaTeX source
(`main.tex`, `arXiv:2111.10365v4`, strictly before
`\end{document}`) of Dang Qua Nguyen and Taejoon Kim, *Joint Delay and Phase Precoding Under
True-Time Delay Constraints for THz Massive MIMO*. All counterexamples below satisfy the paper's
standing assumptions and are machine-checked under standard Lean axioms.

### 1. Asymptotic Array-Gain Decay (Section II-B, Lemma 1)

* **Source location**: `main.tex` (`arXiv:2111.10365v4`),
  Section II-B, lines 223–242 (Lemma 1 and its proof citing Bracewell, *The Fourier
  Transform and its Applications*, 3rd ed., McGraw-Hill, 2000).
* **Note**: The compiled statement asserts that for any non-central subcarrier
  ($f_k \neq f_c$), the array gain satisfies $\lim_{N_t \to \infty} g(\mathbf{f}_l, \psi_{k,l}) = 0$,
  and its proof claims $\Delta_{k,l} = \frac{\pi}{2}(\psi_{k,l} - \psi_{c,l}) \neq 0$ from
  $f_k \neq f_c$ alone while invoking the distributional sinc-to-Dirac-delta limit. Under the
  paper's standing hypotheses ($\Psi_l \in [-\pi/2, \pi/2]$, $f_c > 0$, half-wavelength spacing
  $d = \nu / (2 f_c)$, $f_k \neq f_c$), the convergence fails in two regimes:
  1. **Broadside AoD** ($\Psi_l = 0$): here $\psi_{c,l} = \sin \Psi_l = 0$ and $\Delta_{k,l} = 0$
     for all subcarriers, so $g(\mathbf{f}_l, \psi_{k,l}) = 1$ for every $N_t \ge 1$.
  2. **Spatial aliasing** ($\Delta_{k,l} \in \pi \mathbb{Z} \setminus \{0\}$): here
     $\sin \Delta_{k,l} = 0$, so $g(\mathbf{f}_l, \psi_{k,l}) = 1$ for every $N_t \ge 1$.
* **Lean counterexamples** (`Papers/arxiv_2111_10365/Channel.lean`):
  * `Papers.arxiv_2111_10365.lemma1_broadside_counterexample` ($f_c = 300$, $B = 30$, $K = 3$,
    $k = 0$, $f_k = 290 \neq 300$, $\Psi_l = 0$).
  * `Papers.arxiv_2111_10365.lemma1_aliasing_counterexample` ($f_c = 1$, $B = 6$, $K = 3$,
    $k = 2$, $f_k = 3 \neq 1$, $\Psi_l = \pi / 2$, giving $\Delta_{k,l} = \pi$).
* **Formalized statement**: Assuming non-broadside AoD ($\sin \Psi_l \neq 0$) and non-aliasing
  subcarrier frequency ($0 < f_k < 2 f_c$ with $f_k \neq f_c$), we have
  $0 < |\Delta_{k,l}| < \pi / 2$ and $\sin \Delta_{k,l} \neq 0$, whence
  $\lim_{N_t \to \infty} g(\mathbf{f}_l, \psi_{k,l}) = 0$
  (`Papers.arxiv_2111_10365.tendsto_arrayGain_subcarrier_zero`, and more generally
  `Papers.arxiv_2111_10365.tendsto_arrayGain_ulaSteering_zero`).

### 2. Cauchy–Schwarz Equality Condition for the Reference Precoder (Section IV-B)

* **Source location**: `main.tex` (`arXiv:2111.10365v4`),
  Section IV-B, lines 337–339.
* **Note**: After establishing $g(\mathbf{f}_k^{(l)}, \psi_{k,l}) =
  |\mathbf{f}^H(N_t, \psi_{k,l})\mathbf{f}_k^{(l)}| \le
  \|\mathbf{f}(N_t, \psi_{k,l})\|_2 \|\mathbf{f}_k^{(l)}\|_2 = 1$ for
  $\mathbf{f}_k^{(l)} \in \mathcal{F}_{N_t, 1}$, the text states that equality holds if and only
  if $\mathbf{f}_k^{(l)} = \mathbf{f}(N_t, \psi_{k,l})$. Because the array gain takes the
  complex modulus of the inner product, equality holds if and only if $\mathbf{f}_k^{(l)}$ agrees
  with $\mathbf{f}(N_t, \psi_{k,l})$ up to an arbitrary unit-modulus global phase factor
  $e^{j\theta}$ ($\theta \in \mathbb{R}$).
* **Lean counterexample** (`Papers/arxiv_2111_10365/HybridModel.lean`):
  * `Papers.arxiv_2111_10365.cauchySchwarz_iff_counterexample` shows that
    $\mathbf{v} = -\mathbf{f}(4, 0) \in \mathcal{F}_{4,1}$ satisfies $g(\mathbf{v}, 0) = 1$ while
    $\mathbf{v} \neq \mathbf{f}(4, 0)$.
* **Formalized statement**: `Papers.arxiv_2111_10365.arrayGain_eq_one_iff_exists_phase_mul_ulaSteering`
  proves that for $N_t > 0$ and $\mathbf{v} \in \mathcal{F}_{N_t, 1}$,
  $g(\mathbf{v}, \psi) = 1 \iff \exists \theta \in \mathbb{R},\; \mathbf{v} = e^{i\theta} \mathbf{f}(N_t, \psi)$.
  The reference design `(5)` remains an optimal fully-digital precoder attaining unit array gain
  at every subcarrier (`Papers.arxiv_2111_10365.arrayGain_fullyDigitalOptPrecoder_col_eq_one`).

### 3. Modulo Phase-Reduction Statement (Lemma 2) and Equivalence `(6)–(7) ↔ (8)` (Section V, Appendix A)

* **Source location**: `main.tex` (`arXiv:2111.10365v4`),
  Section V, lines 377–400 (Lemma 2, `(7)`, `(8)`) and
  Appendix A, lines 526–532.
* **Discrepancies**:
  1. The modulo phase-reduction claim asserts for all $x_0 \in \mathbb{R}$ that
     $\arg\min_{y: \bmod(y, \pi) \neq x_0} |e^{j x_0} - e^{j y}| =
     \arg\min_{y: \bmod(y, \pi) \neq x_0} |x_0 - y|$, whereas Appendix A assumes
     $0 < |x_0 - y| < \pi$. Without restricting $|x_0 - y| \le \pi$, the equality fails both when
     $x_0 \notin [0, \pi)$ (where $\bmod(y, \pi) \neq x_0$ is vacuous) and when
     $x_0 = 0 \in [0, \pi)$ on subsets containing $2\pi$-wrapped points.
  2. Section V (lines 386–400) states that applying this identity converts `(6)`–`(7)`
     into an equivalent phase-domain quadratic program `(8)`.
     Because the box constraint $0 \le \vartheta_m^{(l)} \le \vartheta_{\max}$ does not confine the
     unconstrained phases $x_{n,m}^{(l)} \in \mathbb{R}$ (and per-subcarrier phase residuals) to
     $[-\pi, \pi]$, global minimizers of `(8)` need not minimize `(6)` or `(7)` due to $2\pi$
     periodicity.
* **Lean counterexamples** (`Papers/arxiv_2111_10365/PhaseReduction.lean`):
  * `Papers.arxiv_2111_10365.lemma2_unconstrained_counterexample`: at $x_0 = 2\pi$, $y = 0$
    minimizes $|e^{i \cdot 2\pi} - e^{i y}|$ over $\{y \mid \bmod(y, \pi) \neq 2\pi\}$ while
    failing to minimize $|2\pi - y|$.
  * `Papers.arxiv_2111_10365.lemma2_mod_domain_counterexample`: at $x_0 = 0 \in [0, \pi)$ on
    $S = \{1, 2\pi - \frac{1}{2}\} \subseteq \{y \mid \bmod(y, \pi) \neq 0\}$, $2\pi - \frac{1}{2}$
    minimizes $|e^0 - e^{i y}|$ on $S$ while $1$ minimizes $|0 - y|$ on $S$.
  * `Papers.arxiv_2111_10365.lemma_eq6_eq7_not_equivalent`: for $f_c = 10$, $B = 2$, $K = 3$,
    $M = 1$, $N = 33$, $N_{RF} = 1$, $\psi_c = \frac{1}{2}$, and $t_{\max} = \frac{1}{20}$
    ($\vartheta_{\max} = 1$), the unique strict global minimizer `(xStar, ϑMaxMat)` of `(8)` on
    `delayBox 1 1 1` achieves strictly larger objective value in both `(6)` and `(7)` than the
    feasible point `(xAlt, tMaxMat)` obtained by incrementing phase coordinate $n = 32$ by $+1$.
* **Amended statements**: On any subset $S \subseteq [x_0 - \pi, x_0 + \pi]$, the sets of global
  minimizers of $|e^{i x_0} - e^{i y}|$ (and its square) and $|x_0 - y|$ (and its square) coincide
  (`Papers.arxiv_2111_10365.argminOn_norm_exp_sub_exp_eq_argminOn_abs_sub`,
  `Papers.arxiv_2111_10365.argminOn_norm_exp_sub_exp_sq_eq_argminOn_abs_sub_sq`). Problem `(6)`
  is strictly equivalent to `(7)`
  (`Papers.arxiv_2111_10365.isMinOn_frobeniusApproxObj_iff_phaseExpObj`), and `(8)`
  is strictly equivalent to `(9)` and `(10)`
  (`Papers.arxiv_2111_10365.isMinOn_phaseQuadObj_iff_matrixPhaseObj`,
  `Papers.arxiv_2111_10365.isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt`).

### 4. Factor-of-2 Omission in Intermediate KKT Expressions (Appendix B)

* **Source location**: `main.tex` (`arXiv:2111.10365v4`),
  Appendix B, lines 569–594 (equations `(17)` and `(18)`).
* **Note**: Equation `(17)` states KKT stationarity as
  $2\mathbf{C}\mathbf{a}_m^{(l)} - 2\mathbf{d}_m^{(l)} + \lambda_1 \mathbf{e}_{N+1} -
  \lambda_2 \mathbf{e}_{N+1} = 0$. When $\lambda_1 > 0, \lambda_2 = 0$, solving `(17)` yields
  $\mathbf{a}_m^{(l)} = \mathbf{C}^{-1}(\mathbf{d}_m^{(l)} - \frac{\lambda_1}{2}\mathbf{e}_{N+1})$
  and enforcing $\mathbf{e}_{N+1}^T \mathbf{a}_m^{(l)} = \vartheta_{\max}$ yields
  $\lambda_1 = 2 \frac{\mathbf{e}_{N+1}^T \mathbf{C}^{-1}\mathbf{d}_m^{(l)} - \vartheta_{\max}}
  {\mathbf{e}_{N+1}^T \mathbf{C}^{-1}\mathbf{e}_{N+1}}$. In `arXiv:2111.10365v4`, line 582 and
  equation `(18)` (line 590) already include the $1/2$ factor inside $\mathbf{a}_m^{(l)}$, while
  the expression for $\lambda_1$ at line 593 still omits the factor of $2$ (and line 582 still
  writes $\mathbf{b}_m^{(l)}$ for $\mathbf{d}_m^{(l)}$). Consequently, substituting line 593's
  unscaled $\lambda_1$ into `(18)` no longer cancels and yields `aFrom17`, which violates primal
  feasibility. Conversely, pairing the unscaled primal formula `aUnscaled` (so `(11)` and `(12)`
  remain valid) with the unscaled $\lambda_1$ violates `(17)` (`Optimization.IsQPKKT`), whereas
  pairing `aUnscaled` with $2\lambda_1$ satisfies both `(17)` and primal feasibility.
* **Lean witness** (`Papers/arxiv_2111_10365/ClosedFormSolution.lean`):
  * `Papers.arxiv_2111_10365.appendixB_kkt_multiplier_factor_discrepancy` exhibits an active
    instance ($f_c = 10$, $B = 2$, $K = 3$, $M = 1$, $N = 2$, $\psi_c = 1$, $\vartheta_{\max} = 1/4$,
    $m = 0$) where `C.PosDef`, $\lambda_{\mathrm{paper}} = 1/675 > 0$, `aUnscaled` satisfies
    $\mathbf{e}_{N+1}^T \mathbf{a}_{\mathrm{unscaled}} = \vartheta_{\max}$ yet fails `(17)` and
    `Optimization.IsQPKKT` with multiplier `![λ_paper, 0]`, `aFrom17` fails feasibility, `aFrom18`
    fails the boundary equation, and `aUnscaled` with `![2 * λ_paper, 0]` satisfies both `(17)`
    and `Optimization.IsQPKKT`.
* **Formalized statement**: Using the exact KKT multiplier
  `Papers.arxiv_2111_10365.optKKTMultiplier`, `isQPKKT_optCompositeVec` certifies `(17)` and
  `Optimization.IsQPKKT`, and `isQPPrimalOpt_optCompositeVec`, `isMinOn_matrixPhaseObj_opt`, and
  `isMinOn_phaseQuadObj_opt` certify global primal optimality of `(11)`–`(12)` across all
  $K > 0$, $N > 0$, $f_c > 0$, $\psi_c \ge 0$, and $t_{\max} \ge 0$.

## Source & Attribution

- **Title**: *Joint Delay and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO*
- **Author(s)**: Dang Qua Nguyen, Taejoon Kim
- **Copyright**: Copyright © 2021 Dang Qua Nguyen, Taejoon Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10365 (`arXiv:2111.10365v4`, updated 2023-01-21); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

Every mathematical definition, theorem, optimization reformulation, KKT derivation, closed-form
solution, prior-method comparison, and selection criterion from Sections II–V and Appendices A–B
of `arXiv:2111.10365v4` is formalized in full parameter generality (`M`, `N`, `K`, `N_RF`, `fc`,
`B`, `ψ_c`, `t_max`). Numerical simulation figures in Section II-B and Section VI (`Fig. 1`,
`Fig. 3`, `Fig. 4`) are represented via
the general closed-form array-gain theorems together with an exact machine-checked witness
(`sectionVI_benchmark_witness`) at the paper's benchmark parameters (`fc = 300 GHz`, `B = 30 GHz`,
`K = 129`, `M = 16`, `N = 16`, `ψ_c = 0.8`, `t_max ∈ {330 ps, 340 ps, 350 ps}`). Empirical sweeps
and plotted Monte Carlo / multi-grid curves in external plotting scripts are outside the formal
scope.

## Module Architecture & Source Correspondence

| Module | Paper sections / compiled items | Key declarations |
|:--- |:--- |:--- |
| [Channel.lean](Papers/arxiv_2111_10365/Channel.lean) | Preliminaries, Sec. II-A–B (eqs. `(1)`–`(2)`, Lemma 1, Fig. 1) | `subcarrierFreq`, `subcarrierRatio`, `sum_subcarrierRatio`, `sum_subcarrierRatio_sq`, `ulaSteering`, `constModulusMatrices`, `spatialDirection`, `mimoOfdmChannel` (1), `arrayGain`, `exp_geom_sum_norm_eq`, `arrayGain_ulaSteering_eq_abs_sin_div` (2), `tendsto_arrayGain_subcarrier_zero`, `lemma1_broadside_counterexample`, `lemma1_aliasing_counterexample` |
| [HybridModel.lean](Papers/arxiv_2111_10365/HybridModel.lean) | Sec. III (Fig. 2, eq. `(3)`), Sec. IV-A (eq. `(4)`), Sec. IV-B (eq. `(5)`), Sec. V (eqs. `(6a)–(6e)`, `(7)`) | `blkDiagCols`, `psSubmatrix`, `psPrecoder`, `ttdPrecoder`, `psPrecoder_entry_norm_of_ne_zero`, `ttdPrecoder_entry_norm_of_ne_zero`, `psPrecoder_mul_ttdPrecoder_mem_constModulusMatrices`, `receivedSignal_hybrid` (3), `normDelay`, `normDelayMax`, `pathPhaseCoeff`, `arrayGain_hybridPrecoderCol_eq` (4), `*signInvariant*`, `fullyDigitalOptPrecoder` (5), `arrayGain_eq_one_iff_exists_phase_mul_ulaSteering`, `cauchySchwarz_iff_counterexample`, `frobeniusApproxObj_eq_phaseExpSum` |
| [PhaseReduction.lean](Papers/arxiv_2111_10365/PhaseReduction.lean) | Sec. V & App. A (Lemma 2, eqs. `(7)`–`(10)`) | `realMod`, `norm_exp_sub_exp_eq`, `argminOn_norm_exp_sub_exp_eq_argminOn_abs_sub`, `lemma2_unconstrained_counterexample`, `lemma2_mod_domain_counterexample`, `phaseExpObj` (7), `isMinOn_frobeniusApproxObj_iff_phaseExpObj`, `phaseQuadObj` (8), `lemma_eq6_eq7_not_equivalent`, `compositeVec`, `compositeMat`, `subcarrierDesignMat`, `phaseRefMat`, `matrixPhaseObj` (9), `isMinOn_phaseQuadObj_iff_matrixPhaseObj`, `hessianMat`, `hessianMat_posSemidef`, `linearTermVec`, `lcqpObj` (10), `isMinOn_matrixPhaseObj_iff_forall_isQPPrimalOpt`, `isMinOn_phaseQuadObj_iff_forall_isQPPrimalOpt` |
| [ClosedFormSolution.lean](Papers/arxiv_2111_10365/ClosedFormSolution.lean) | App. B (eqs. `(15a)–(15b)`, `(16)`–`(18)`), Sec. V (Theorem 1, eqs. `(11)`–`(12)`) | `etaParam`, `schurComplementScalar_hessianMat`, `hessianMat_posDef_iff`, `hessianMatInv`, `hessianMat_inv_eq`, `unitLastVec_dotProduct_hessianMat_inv_mulVec_unitLastVec` `(15a)`, `unitLastVec_dotProduct_hessianMat_inv_mulVec_linearTermVec` `(15b)`, `appendixB_kkt_multiplier_factor_discrepancy`, `optPSPhase` (11), `optTTDDelay` (12), `optNormDelay`, `optCompositeVec`, `optKKTMultiplier`, `isQPKKT_optCompositeVec`, `isQPPrimalOpt_optCompositeVec`, `isMinOn_matrixPhaseObj_opt`, `existsUnique_isMinOn_matrixPhaseObj`, `isMinOn_phaseQuadObj_opt`, `existsUnique_isMinOn_phaseQuadObj` |
| [ComparisonAndCriteria.lean](Papers/arxiv_2111_10365/ComparisonAndCriteria.lean) | Sec. V (Remark 1, eqs. `(13)`–`(14)`), Sec. VI (Fig. 3, Fig. 4) | `priorPSPhase`, `priorTTDDelay`, `clippedPriorTTDDelay`, `optTTDDelay_lt_priorTTDDelay`, `arrayGain_opt_eq_arrayGain_prior`, `avgHybridArrayGain_opt_eq_prior`, `ntSelectionBound` (13), `tmaxSelectionBound` (14), `nt_le_ntSelectionBound_iff_tmaxSelectionBound_le`, `tmaxSelectionBound_le_forall_of_last`, `ntSelectionBound_le_forall_of_last`, `tmaxSelectionBound_le_of_mem_Icc`, `nt_le_ntSelectionBound_of_mem_Icc`, `sectionVI_benchmark_witness` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2111_10365
lake exe axioms --module Papers.arxiv_2111_10365
```
