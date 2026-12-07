# Formalization of arXiv:2109.04667v2 — *A Structure Preserving Numerical Scheme for Fokker--Planck Equations of Structured Neural Networks with Learning Rules*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Verified against the compiled arXiv v2 source `update_2022Apr21.tex`
(`arXiv:2109.04667v2`, updated 2022-06-26). Minor typographical slips (such as $t^m = m \Delta v$
vs. $m \Delta t$, endpoint summation bounds, and $\Delta t$ vs. $\Delta v$ in Section 4.2) are
recorded under `## Notation & Typographical Notes` below.

### 1. Branch-Overwrite Collisions in Definition 1 (Section 2.3, eq. (2.14))

- **Source location**: Section 2.3, Definition 1, eq. (2.14) (`update_2022Apr21.tex:287-304`,
  `arXiv:2109.04667v2`).
- **Note**: In eq. (2.14), the entries $(\boldsymbol{M}_j^{\overline{N}})_{kl}$
  ($1 \le k, l \le n_v$, corresponding to 0-based active indices `i, j : Fin nv` and reset index
  `r : Fin nv`) are written as a mutually exclusive `\begin{cases}` list in which the tridiagonal
  rules ($l = k - 1$, $l = k + 1$, $l = k$, $l = k = n_v$, $l = k = 1$) precede the reset
  flux-shift rule $-1$ at $k = r + 1, l = n_v$.
  - When `r = nv - 2` ($k = n_v - 1$), the reset position `(r, nv - 1)` coincides with the
    superdiagonal `(i, i + 1)`. Under a literal exclusive `\begin{cases}` reading, the $-1$
    flux-shift term is omitted and the entry remains $-M_{n_v - 3/2, j} / M_{n_v - 1, j}$.
  - When `r = nv - 1` ($k = n_v$), the reset position `(r, nv - 1)` coincides with the last
    diagonal entry `(nv - 1, nv - 1)`. Under a literal exclusive `\begin{cases}` reading, the $-1$
    flux-shift term is omitted and the entry remains $M_{n_v - 3/2, j} / M_{n_v - 1, j} + 1$
    rather than cancelling $+1 - 1 = 0$.
  In both cases, the literal matrix ceases to represent the finite-volume $v$-flux eq. (2.12),
  its last column sum equals `1` instead of `0`, and Lemma 1 fails because
  $\ker(\boldsymbol{M}_j^{\overline{N}}) = \{\boldsymbol{0}\}$.
- **Formal Lean counterexamples** (`Papers/arxiv_2109_04667/MatrixM.lean`):
  - `Papers.arxiv_2109_04667.paperMatrixMLiteral` (literal `\begin{cases}` definition).
  - `Papers.arxiv_2109_04667.erratum_matrixM_collision_refutes_kernel` (`nv = 3`, `nw = 2`,
    $V_{\min} = -2 < V_R = v_1 = 0 < V_F = 4$, `r = 1 = nv - 2`, showing the kernel is trivial).
  - `Papers.arxiv_2109_04667.erratum_matrixM_last_collision_refutes_kernel` (`nv = 3`, `nw = 2`,
    $V_{\min} = -2 < V_R = v_2 = 2 < V_F = 4$, `r = 2 = nv - 1`, showing the kernel is trivial).
- **Formalized statement**: `Papers.arxiv_2109_04667.matrixM` defines $\boldsymbol{M} =
  \mathrm{tridiagSG}\ M + \mathrm{fluxShiftMatrix}\ r$ via additive superposition at colliding
  indices. It agrees with eq. (2.14) whenever `r.val + 2 < nv` (`matrixM_apply_of_lt`),
  matches the finite-volume $v$-flux eq. (2.12) for every `nv ≥ 1` and every `r : Fin nv`
  (`isVSplitStep_iff_matrixEq`), and satisfies Lemma 1 unconditionally
  (`exists_pos_matrixM_mulVec_eq_zero` and `exists_pos_schemeMatrixM_mulVec_eq_zero`).

### 2. Bidiagonal Preconditioner and Subscript Transposition in the Proof of Lemma 1 (Section 3.2, eq. (3.4))

- **Source location**: Section 3.2, proof of Lemma 1, eq. (3.4) (`update_2022Apr21.tex:385-414`,
  `arXiv:2109.04667v2`).
- **Discrepancies**:
  1. **Non-eliminating bidiagonal left multiplier**: The proof left-multiplies `M *ᵥ q = 0` by
     the bidiagonal matrix $\boldsymbol{L}$ with $L_{kl} = 1$ for $k = l$ or $k = l + 1$ and $0$
     otherwise. Because $\boldsymbol{M}_j^{\overline{N}}$ has nonzero subdiagonal entries across
     every row, adjacent-row pairs leave uncancelled subdiagonal entries in
     $\boldsymbol{L} \boldsymbol{M}_j^{\overline{N}}$ whenever $n_v \ge 3$ (e.g., entry $(2, 0)$
     is $-M_{1/2, j} / M_{0, j} < 0$), so $\boldsymbol{L} \boldsymbol{M}_j^{\overline{N}}
     \boldsymbol{q} = \boldsymbol{0}$ does not reduce to the two-term backward system eq. (3.4).
  2. **Index transposition in eq. (3.4)**: Display eq. (3.4) writes the weight ratios as
     $M_{i, j}^{\overline{N}} / M_{i, j+1}^{\overline{N}}$ and
     $M_{i, j}^{\overline{N}} / M_{i, j+1/2}^{\overline{N}}$ (varying the $w$-index $j$ rather
     than the $v$-index $i$, and similarly mixing indices in the $i = n-2$ line). The true
     coefficients from column $j$ of $\boldsymbol{M}_j^{\overline{N}}$ vary the $v$-index:
     $M_{i, j}^{\overline{N}} / M_{i+1, j}^{\overline{N}}$ and
     $M_{i, j}^{\overline{N}} / M_{i+1/2, j}^{\overline{N}}$.
  Note that the statement of Lemma 1 itself remains true once `matrixM` is formed by additive
  superposition.
- **Formal Lean counterexamples** (`Papers/arxiv_2109_04667/MatrixM.lean`):
  - `Papers.arxiv_2109_04667.paperBidiagL` and
    `Papers.arxiv_2109_04667.erratum_bidiagL_nonvanishing_lower` (showing that entry `(2, 0)` of
    `paperBidiagL 4 * matrixM M r` equals `-harmonicMean (M 0) (M 1) / M 0 ≠ 0`).
  - `Papers.arxiv_2109_04667.erratum_kernelVec_recurrence_index_swap` (showing that the literal
    $j$-incremented ratio disagrees with the true kernel recurrence `kernelVec_succ` on a grid
    where $w$-varying weights differ from $v$-varying weights).
- **Amended proof and recurrence**: `Papers.arxiv_2109_04667.lowerTriOnes` replaces $\boldsymbol{L}$
  by the cumulative lower-triangular all-ones matrix $(L_{\mathrm{cumul}})_{kl} = \mathbf{1}_{l \le k}$,
  for which `(lowerTriOnes nv * matrixM M r) *ᵥ x` telescopes exactly to the total interface flux
  `-(sgFlux M x k.succ + shiftFlux r x k.succ)` (`lowerTriOnes_mul_matrixM_mulVec`), yielding the
  corrected backward recurrence `kernelVec_succ` and establishing
  `exists_pos_matrixM_mulVec_eq_zero`.

## Source & Attribution

- **Title**: *A Structure Preserving Numerical Scheme for Fokker--Planck Equations of Structured Neural Networks with Learning Rules*
- **Authors**: Qing He, Jingwei Hu, and Zhennan Zhou
- **Copyright**: Copyright © 2021 Qing He, Jingwei Hu, and Zhennan Zhou (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2109.04667v2](https://arxiv.org/abs/2109.04667v2) (`update_2022Apr21.tex`, updated 2022-06-26), also published in *SIAM Journal on Scientific Computing* (2022, DOI [https://doi.org/10.1137/21m1445600](https://doi.org/10.1137/21m1445600))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided "as-is" without warranties of any kind, in accordance with Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2109_04667.lean`, `Papers/arxiv_2109_04667/*.lean`, and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, theorem statements, and proofs of the source preprint in Lean 4, including the statement and proof repairs documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Root module**: `Papers/arxiv_2109_04667.lean` (`Papers.arxiv_2109_04667`)
- **Shared library foundations used**:
  - `TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder`
  - `TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis`
  - `PaperLib.LinearAlgebra.Matrix.MMatrix`
  - `PaperLib.LinearAlgebra.Matrix.SmallGain`
  - `PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple`
- **Axiom & Conjecture Status**: `0` errors, `0` warnings, `0` `sorry`s, `571` declarations verified under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`; no extra axioms, megatheorems, or open-conjecture hypotheses).
- **Formalization boundary**:
  - **In scope (formalized)**: All discrete finite-volume schemes ($v$-SI and $v$-FI), grid geometry, discrete observables, $w$-Godunov and $v$-Scharfetter--Gummel numerical fluxes, matrix formulation $\boldsymbol{M}_j^{\overline{N}}$ (Definition 1), mass conservation (Theorem 1) and discrete $H_j$ balance, positive 1D kernel (Lemma 1), Plemmons M-matrix characterization (Lemma 2), unconditional $v$-wise positivity preservation (Lemma 3 and Theorem 2), discrete $v$-wise quasi-steady equilibria, nonlinear $v$-FI step existence, discrete $\varepsilon \to 0^+$ asymptotic-preserving limits, Section 4 benchmark specifications, the Hermite orthonormal basis bridge, and concrete benchmark witnesses verifying simultaneous satisfiability of all scheme hypotheses.
  - **Out of scope (not formalized)**: Continuous PDE well-posedness and formal $\varepsilon \to 0$ PDE derivations in Sections 1 and 3.4 (eqs. (1.8), (3.7)–(3.9), (3.13), and the cited Theorem 3.1 of Perthame--Salort--Wainrib 2017), as well as floating-point numerical runs and empirical convergence tables/figures in Section 4 (Tables 1–3, Figures 1–8).

## Mathematical Overview & Highlights

1. **Grid, Observables, Fluxes, and Finite-Volume Schemes (`Grid.lean`)**:
   - Models the uniform grid `Grid nv nw` on $[V_{\min}, V_F] \times [W_{\min}, W_{\max}]$ with time step $\Delta t$ (`dv`, `dw`, `vPoint`, `vHalf`, `wPoint`, `tPoint`), model coefficients `NnlifCoeffs` ($a, \varepsilon, I, K, \sigma$), discrete firing rate $N_j^m$ (`firingRate`), total firing rate $\overline{N}^m$ (`totalFiringRate`), synaptic weight marginal $H_j^m$ (`weightDist`), and total discrete mass (`totalMass`).
   - Defines the explicit $w$-wise Godunov flux `godunovWFlux`, the Scharfetter--Gummel nodal Maxwellians `sgWeight` (and $w_j$-weighted variant `sgWeightFull`), harmonic mean `harmonicMean`, Heaviside function `heaviside`, and implicit reset-flux-shifted $v$-flux `vFlux`.
   - Formalizes the unified scheme `IsSchemeStep`, its $w$/$v$-split equivalence `isSchemeStep_iff_exists_split` (`IsWSplitStep` and `IsVSplitStep` with explicit `wSplitUpdate`), and the $v$-SI / $v$-FI specializations `IsVSIStep` and `IsVFIStep`.
2. **Mass Conservation & Macroscopic Balance (`Conservation.lean`)**:
   - Proves columnwise conservation across the implicit $v$-step (`sum_active_eq_of_isVSplitStep`, `weightDist_eq_of_isVSplitStep`), total mass conservation across `IsWSplitStep`, the combined scheme step (`totalMass_eq_of_isSchemeStep`, Theorem 1), `IsVSIStep`, `IsVFIStep`, arbitrary multi-step trajectories (`totalMass_seq_eq`), and the discrete $H_j$ macroscopic transport balance (`weightDist_step_balance`).
3. **Implicit $v$-Step Matrix & Positive 1D Kernel (`MatrixM.lean`)**:
   - Decomposes the $n_v \times n_v$ discretization operator `matrixM M r = tridiagSG M + fluxShiftMatrix r`, establishes Z-matrix and zero-column-sum properties (`matrixM_isZMatrix`, `sum_matrixM_col_eq_zero`), and proves exact equivalence with `IsVSplitStep`, `IsVSIStep`, and `IsVFIStep` (`isVSplitStep_iff_matrixEq`, `isVSIStep_iff_matrixEq`, `isVFIStep_iff_matrixEq`).
   - Constructs the strictly positive kernel vector `kernelVec` by backward recurrence (`kernelVec_succ`) and cumulative lower-triangular reduction (`lowerTriOnes`), proving Lemma 1 (`exists_pos_matrixM_mulVec_eq_zero` and `exists_pos_schemeMatrixM_mulVec_eq_zero`) and classifying `matrixM M r` via `PaperLib.LinearAlgebra.Matrix.MMatrix` as a block-irreducible singular almost non-singular M-matrix of kernel dimension `1` and rank `nv - 1`.
   - Exhibits four compiling Lean counterexamples documenting two statement and proof discrepancies in Definition 1 (eq. (2.14)) and the proof of Lemma 1 (Section 3.2, eq. (3.4)).
4. **Plemmons M-Matrix Criterion & Unconditional Positivity (`Positivity.lean`)**:
   - Proves Lemma 2 (`isNonsingularMMatrix_and_isMonotone_of_exists_pos_mulVec_pos` and four-way equivalence `tfae_isNonsingularMMatrix_of_isZMatrix`) via `PaperLib.LinearAlgebra.Matrix.SmallGain` and `PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple`.
   - Proves Lemma 3 (`vStepMatrix_isNonsingularMMatrix`, `vStepMatrix_isMonotone`, `existsUnique_isVSplitStep`, `isVSplitStep_nonneg`, comparison principle `isVSplitStep_le`) and Theorem 2 (`isSchemeStep_nonneg`, `existsUnique_isVSIStep`, `isVSIStep_nonneg`, `isVFIStep_nonneg`) with no restriction on $\Delta t / (\Delta v)^2$ or $\varepsilon$, alongside explicit $w$-CFL sufficiency (`wCFL_sufficient_of_bound`) and multi-step positivity (`isVSIStep_seq_nonneg`).
5. **Quasi-Steady States, $v$-FI Existence & AP Convergence (`Asymptotics.lean`)**:
   - Formalizes discrete $v$-wise quasi-steady states (`IsDiscreteQuasiSteady`, normalized column formula `quasiSteadyCol`, automatic nonnegativity `isDiscreteQuasiSteady_nonneg`, and unconditional existence `exists_isDiscreteQuasiSteady` via the Intermediate Value Theorem for any $\sigma$ continuous on $[0, \infty)$).
   - Proves continuity of the parameter-dependent M-matrix resolvent `(vStepMatrix ...)⁻¹` and existence of nonnegative $v$-FI steps under the $w$-CFL condition (`exists_isVFIStep_of_wCFL`).
   - Proves uniform invertibility of `matrixM M r + allOnesMatrix nv` (`isUnit_matrixM_add_ones`), quantitative $O(\varepsilon)$ convergence of linear/$v$-SI steps (`vSplitStep_tendsto_quasiSteady`, `vsiStep_tendsto_delayed_quasiSteady`), uniform $O(\varepsilon)$ residual decay (`vfiStep_matrixM_residual_bound`), convergent limit-point extraction (`exists_subseq_vfiStep_tendsto`), and full convergence under equilibrium uniqueness (`vfiStep_tendsto_of_unique`).
6. **Section 4 Benchmarks, Hermite Basis Bridge & Concrete Witnesses (`Benchmarks.lean`)**:
   - Formalizes the Section 4.1–4.4 grids (`benchInhibGrid`, `benchOOAGrid`, `benchAPGrid`), coefficients (`benchInhibCoeffs`, `benchExcitSteadyCoeffs`, `benchExcitUnsteadyCoeffs`), initial/input profiles (`pInit`, `doublePeakInput`, `hermiteInput`, `hermiteInputPos`, `inhibLearningK`), and bounded interaction $\sigma(\overline{N}) = k\overline{N}/(1+\overline{N})$ (`boundedSigma`).
   - Bridges the paper's normalized Hermite functions directly to `TauCeti.hermiteFunction` (`hermitePsi_zero`, `hermitePsi_one`, `hermitePsi_rec`) and certifies $L^2(\mathbb{R})$ orthonormal basis completeness via `TauCeti.hermiteHilbertBasis` (`hermiteHilbertBasisL2`).
   - Constructs concrete Section 4 benchmark witnesses verifying simultaneous satisfiability across all main theorems (`bench_joint_witness` for inhibitory $v$-SI conservation, positivity, and M-matrix properties; `bench_excit_steady_witness` for excitatory `boundedSigma` quasi-steady and $v$-FI existence; and `bench_const_sigma_ap_witness` for full unique $\varepsilon \to 0^+$ convergence).

## Notation & Typographical Notes

Minor typographical slips in the compiled arXiv v2 source (`update_2022Apr21.tex`) are normalized transparently in the Lean definitions:
- Section 2.1, eq. (2.2) prints $t^m = m \Delta v$; `Grid.tPoint` uses $t^m = m \Delta t$.
- Section 2.1, eq. (2.5); Section 2.3, eq. (2.18); and Section 4.2, eq. (4.5) print $\sum_{j=0}^{n_v}$ for the synaptic-weight quadrature; `totalFiringRate` sums over $j \in \{0, \dots, n_w\}$.
- Section 2.1, eq. (2.6) prints $H_j^m = \Delta v \sum_{i=1}^{n_v} p_{i,j}^m$ instead of the active interior cell sum $i \in \{0, \dots, n_v - 1\}$ (`weightDist`), matching Section 3.1, eq. (3.2) and Section 4.2, eq. (4.1).
- Section 2.2, eq. (2.13) and Section 2.3, eq. (2.15) print the nodal weight exponent with $\sigma(\overline{N})$ without the $w_j$ factor from eq. (1.8); both `sgWeight` (literal printed formula) and `sgWeightFull` (weight-coupled $w_j \sigma(\overline{N})$) are defined, and all matrix/positivity/linear-AP results hold for any strictly positive weight vector `M > 0`.
- Section 4.2, eq. (4.4) prints $N_j^H = a P_{n_v - 1, j}^H / \Delta t$, the sentence before eq. (4.5) prints $\Delta v \sum_{j=0}^{n_w} H_j = 1$, and eq. (4.5) prints $\Delta t \sum_{i=0}^{n_v-1} P_{i,j}^{(k+1)} = H_j$; `IsDiscreteQuasiSteady` and `quasiSteadyCol` use $\Delta v$ for $v$-derivatives/$v$-integrals and $\Delta w$ for $w$-integrals, matching eqs. (2.4) and (4.1).
- Section 4.3 prints $\varphi_i(10w+5)+1$ in Figure 4 and $\psi_i(10w+5)+1$ in eq. (4.9); both denote the normalized Hermite functions `TauCeti.hermiteFunction i`.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2109.04667v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Grid & observables (eqs. (2.1)–(2.6)) | `Grid.lean` | `Grid`, `NnlifCoeffs`, `Grid.dv`, `Grid.dw`, `Grid.vPoint`, `Grid.wPoint`, `Grid.tPoint`, `firingRate`, `totalFiringRate`, `weightDist`, `totalMass` |
| Sec. 2.2, Numerical fluxes & schemes (eqs. (2.7)–(2.13)) | `Grid.lean` | `advectionCoeff`, `physWFlux`, `godunovWFlux`, `schemeGodunovWFlux`, `heaviside`, `harmonicMean`, `sgWeight`, `sgWeightFull`, `vFlux`, `IsSchemeStep`, `IsWSplitStep`, `IsVSplitStep`, `IsVSIStep`, `IsVFIStep`, `isSchemeStep_iff_exists_split` |
| Sec. 2.3, Definition 1 (eqs. (2.14)–(2.15)) | `MatrixM.lean` | `tridiagSG`, `fluxShiftMatrix`, `matrixM`, `schemeMatrixM`, `schemeMatrixMFull`, `matrixM_apply_of_lt`, `erratum_matrixM_collision_refutes_kernel`, `erratum_matrixM_last_collision_refutes_kernel` |
| Sec. 2.3, Matrix equations (eqs. (2.16)–(2.18)) | `MatrixM.lean`, `Asymptotics.lean` | `isVSplitStep_iff_matrixEq`, `isVSIStep_iff_matrixEq`, `isVFIStep_iff_matrixEq`, `vStepColSol`, `vStepGridSol`, `exists_isVFIStep_of_wCFL` |
| Sec. 3.1, Theorem 1 (eqs. (3.1)–(3.2)) | `Conservation.lean` | `sum_active_eq_of_isVSplitStep`, `weightDist_eq_of_isVSplitStep`, `totalMass_eq_of_isSchemeStep`, `totalMass_eq_of_isVSIStep`, `totalMass_eq_of_isVFIStep`, `totalMass_seq_eq`, `weightedTotalMass_eq_of_isSchemeStep` |
| Sec. 3.2, Lemma 1 (eqs. (3.3)–(3.4)) | `MatrixM.lean` | `lowerTriOnes`, `kernelVec`, `kernelVec_succ`, `kernelVec_pos`, `matrixM_mulVec_kernelVec`, `exists_pos_matrixM_mulVec_eq_zero`, `exists_pos_schemeMatrixM_mulVec_eq_zero`, `matrixM_isBlockIrreducible`, `finrank_ker_matrixM`, `rank_matrixM`, `erratum_bidiagL_nonvanishing_lower`, `erratum_kernelVec_recurrence_index_swap` |
| Sec. 3.3, Lemma 2 (Plemmons F16 $\iff$ K33) | `Positivity.lean` | `isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos`, `isNonsingularMMatrix_and_isMonotone_of_exists_pos_mulVec_pos`, `tfae_isNonsingularMMatrix_of_isZMatrix` |
| Sec. 3.3, Lemma 3 (eq. (3.5)) | `Positivity.lean` | `vStepMatrix`, `vStepMatrix_isNonsingularMMatrix`, `vStepMatrix_isMonotone`, `existsUnique_isVSplitStep`, `isVSplitStep_nonneg`, `isVSplitStep_le` |
| Sec. 3.3, Theorem 2 (eq. (3.6)) | `Positivity.lean` | `isSchemeStep_nonneg`, `existsUnique_isVSIStep`, `isVSIStep_nonneg`, `isVFIStep_nonneg`, `wCFL_sufficient_of_bound`, `isVSIStep_seq_nonneg` |
| Sec. 3.4, Discrete macroscopic $H_j$ & AP limits (eqs. (3.10)–(3.12)) | `Conservation.lean`, `Asymptotics.lean` | `weightDist_step_balance`, `isUnit_matrixM_add_ones`, `vSplitStep_tendsto_quasiSteady`, `vsiStep_tendsto_delayed_quasiSteady`, `vfiStep_matrixM_residual_bound`, `exists_subseq_vfiStep_tendsto`, `vfiStep_tendsto_of_unique` |
| Sec. 4.1–4.2, Discrete quasi-steady states & AP test (eqs. (4.1)–(4.8)) | `Asymptotics.lean`, `Benchmarks.lean` | `IsDiscreteQuasiSteady`, `isDiscreteQuasiSteady_iff_matrixEq`, `quasiSteadyCol`, `exists_isDiscreteQuasiSteady`, `benchOOAGrid`, `benchAPGrid`, `pInit`, `doublePeakInput`, `bench_const_sigma_ap_witness` |
| Sec. 4.3, Learning-testing Hermite inputs (eqs. (4.9)–(4.10)) | `Benchmarks.lean` | `hermiteInput`, `inhibLearningK`, `hermitePsi_zero`, `hermitePsi_one`, `hermitePsi_rec`, `hermiteHilbertBasisL2` |
| Sec. 4.4, Positive synaptic weights (eqs. (4.11)–(4.12)) | `Benchmarks.lean` | `hermiteInputPos`, `boundedSigma`, `boundedSigma_nonneg`, `boundedSigma_lt_of_nonneg`, `continuousOn_boundedSigma`, `benchExcitSteadyCoeffs`, `benchExcitUnsteadyCoeffs`, `bench_excit_steady_witness`, `bench_joint_witness` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2109_04667/Grid.lean` | 816 |
| `Papers/arxiv_2109_04667/Conservation.lean` | 239 |
| `Papers/arxiv_2109_04667/MatrixM.lean` | 1,494 |
| `Papers/arxiv_2109_04667/Positivity.lean` | 573 |
| `Papers/arxiv_2109_04667/Asymptotics.lean` | 1,158 |
| `Papers/arxiv_2109_04667/Benchmarks.lean` | 629 |
| `Papers/arxiv_2109_04667.lean` | 152 |
| **Total (`Papers/arxiv_2109_04667*`)** | **5,061** |
