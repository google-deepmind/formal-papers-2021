# An Algebraic Approach to the Kuramoto Model (`arXiv:2105.04923v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory in *"An algebraic approach to the Kuramoto
model"* by **Lyle Muller**, **Ján Mináč**, and **Tung T. Nguyen**, including all algebraic
derivations, spectral diagonalizations, order-parameter synchronization theorems, and random-graph
ensembles in `ko1.tex`, together with formal disproofs and a sharp
equal-imaginary-part repair of the paper's literal claim that the complex-valued Kuramoto ODE
admits a solution whose argument coincides identically with the original real Kuramoto dynamics
(see `## Scope & Real-vs.-Complex Notes` and `## Formalization Notes`).

## Source & Attribution

- **Title**: An algebraic approach to the Kuramoto model
- **Authors / Creators**: Lyle Muller, Ján Mináč, Tung T. Nguyen
- **Source**: [https://arxiv.org/abs/2105.04923](https://arxiv.org/abs/2105.04923)
  (`arXiv:2105.04923v3`, submitted 2021-05-11; staged source `ko1.tex`)
- **Published Reference**: *Physical Review E* **104** (2), L022201 (August 2021),
  DOI: `10.1103/PhysRevE.104.L022201`
- **Copyright**: Copyright © 2021 Lyle Muller, Ján Mináč, Tung T. Nguyen (retained under the
  source license).
- **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind (Section 5 of CC BY 4.0).
- **Modification / Adaptation Notice**: All Lean 4 modules in `Papers/arxiv_2105_04923/`
  (together with `Papers/arxiv_2105_04923.lean` and `README.md`) are an AI-generated
  formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors or
  publisher is implied.

## Scope & Real-vs.-Complex Notes

- **Compiled-source scope**: Covers every mathematical model, algebraic derivation, spectral
  diagonalization, order-parameter synchronization theorem, real-vs.-complex ODE comparison,
  and random-graph ensemble compiled in the main Letter (`ko1.tex`),
  supported by the reusable circulant-DFT library `PaperLib.LinearAlgebra.Matrix.CirculantDFT`,
  with zero `sorry`. (External Supplemental Material on inhomogeneous intrinsic frequencies,
  referenced as `\cite{Supplement}` in the Letter, is absent from the staged source; Figures 1–4
  are numerical forward-Euler / Runge–Kutta simulation plots whose network models and exact
  parameters are formalized in `RingGraph`, `OrderParameter`, `RealComplexComparison`, and
  `RandomGraphs`.)
- **Notation conventions in `ko1.tex`**: Where `ko1.tex` line 147 writes $\boldsymbol{\theta} \in
  \mathbb{R}^N$ immediately after Eq. (5) (while lines 127 and 185 treat $\boldsymbol{\theta} =
  \boldsymbol{\theta}_{\mathrm{re}} + \mathrm{i}\boldsymbol{\theta}_{\mathrm{im}} \in
  \mathbb{C}^N$), the formalization uses `V → ℂ`. Where `ko1.tex` line 231 writes
  $\theta_j(t) \in [1, N]$ for oscillator $j$'s phase (cf. line 111, $j \in [1, N]$ and
  $\theta_j(t) \in [-\pi, \pi]$), the formalization uses index `j : Fin N` and phase
  `θ : Fin N → ℝ`.

## Formalization Notes

All algebraic derivations of the complex-valued Kuramoto model, its linear matrix-exponential lift,
spectral diagonalizations, ring-graph CDT spectrum, order-parameter synchronization properties, and
random-graph ensembles in `ko1.tex` (`arXiv:2105.04923v3`,
Equations (1)–(15)) hold as stated. One literal wording in the Abstract (`ko1.tex:84`: *"whose
argument coincides with the original Kuramoto dynamics"*) and main text (`ko1.tex:127`: *"requires
a scaling of the coupling strength ($\gamma = 2\kappa/\pi$); as we will show, the resulting
complex-valued system admits a solution whose argument agrees with the original KM"*; see also
`ko1.tex:103,235`) does not hold as an exact ODE identity for general trajectories (as the Letter's
own numerical comparisons in Fig. 1, line 117, and lines 216 and 231 reflect by comparing close
dynamics rather than identical trajectories):

- **Amplitude-weighted phase ODE**: As proved in
  `Papers.arxiv_2105_04923.hasDerivAt_re_im_of_isComplexKuramotoSol`, the real part
  $\theta_{i,\mathrm{re}}(t)$ of a complex Kuramoto solution satisfies
  $$\dot{\theta}_{i,\mathrm{re}} = \gamma \sum_{j=1}^N A_{ij} e^{\theta_{i,\mathrm{im}} -
  \theta_{j,\mathrm{im}}} \sin(\theta_{j,\mathrm{re}} - \theta_{i,\mathrm{re}})$$
  rather than the unmodulated real Kuramoto ODE (Eq. (1)) in general.
- **Formally verified counterexamples** (under standard Lean axioms `propext`, `Classical.choice`,
  `Quot.sound`):
  1. *Coupling-constant mismatch on $K_2$* (`ko1.tex:127`): On the symmetric trajectory
     `Papers.arxiv_2105_04923.k2ComplexKuramotoWitness` starting at $(-\pi/4, \pi/4)$, where all
     imaginary parts remain equal, the real part solves Eq. (1) with coupling $\gamma$, not
     $\kappa = \pi\gamma/2$; for every $\kappa \neq 0$, $\gamma = 2\kappa/\pi$, and every set
     $s \subseteq \mathbb{R}$ with $0 \in s$,
     `Papers.arxiv_2105_04923.not_isRealKuramotoSolOn_re_k2ComplexKuramotoWitness_of_couplingGamma`
     and `Papers.arxiv_2105_04923.not_isRealKuramotoSol_re_k2ComplexKuramotoWitness_of_couplingGamma`
     prove that the real part does not satisfy the real Kuramoto ODE with coupling $\kappa$.
  2. *Structural non-equivalence on $K_3$ for every real coupling constant* (`ko1.tex:84,127`): On
     $K_3$ with real initial phases $(0, 0, \pi/2)$ and any $\gamma \neq 0$,
     `Papers.arxiv_2105_04923.k3ComplexKuramotoWitness` is the unique local (on any preconnected
     set containing $0$) and global smooth solution of Eq. (2) starting at $(0, 0, \pi/2)$
     (`Papers.arxiv_2105_04923.eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSolOn`,
     `Papers.arxiv_2105_04923.eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSol`,
     `Papers.arxiv_2105_04923.isComplexKuramotoSol_k3Witness`) whose real part stays globally in
     $(-\pi, \pi]$ (`Papers.arxiv_2105_04923.re_k3ComplexKuramotoWitness_mem_Ioc`) and agrees
     identically with the principal argument `analyticalPhases`
     (`Papers.arxiv_2105_04923.re_k3ComplexKuramotoWitness_eq_analyticalPhases`), yet
     `Papers.arxiv_2105_04923.not_isRealKuramotoSolOn_re_k3ComplexKuramotoWitness`,
     `Papers.arxiv_2105_04923.not_isRealKuramotoSol_re_k3ComplexKuramotoWitness`,
     `Papers.arxiv_2105_04923.not_isRealKuramotoSolOn_of_exp_eq_k3Witness`,
     `Papers.arxiv_2105_04923.not_isRealKuramotoSol_of_exp_eq_k3Witness`, and
     `Papers.arxiv_2105_04923.k3NonEquivalence_witness` prove that for **every**
     $\kappa' \in \mathbb{R}$, every homogeneous rotating-frame frequency $\omega \in \mathbb{R}$,
     and any open neighborhood $s \subseteq \mathbb{R}$ of $0$ containing a nonzero time $t \neq 0$
     (and globally on $\mathbb{R}$), neither its real part nor any phase trajectory matching
     `analyticalPhases` modulo $2\pi$ satisfies Eq. (1) with coupling $\kappa'$ (since Eq. (1) on
     any symmetric matrix has constant total-phase derivative $3\omega$ and vanishes at $t = 0$,
     forcing $\omega = 0$ and contradicting the strictly nonzero derivative of the complex
     solution's phase sum for $t \neq 0$).
  3. *Counterphase equilibrium vs. finite-time zero crossing on $K_{200}$* (`ko1.tex:216`):
     `Papers.arxiv_2105_04923.k200Counterphase_real_vs_complex_contrast` proves that for the
     $\{0, \pi\}$ counterphase initial state (150 nodes at $0$, 50 at $\pi$), the constant
     trajectory is a global equilibrium of Eq. (1) with constant order parameter $1/2$, while the
     analytical complex state passes through $0$ at $t^* = \log(3)/(200\gamma)$ and its order
     parameter converges to $1$.
- **Sharp repair**: `Papers.arxiv_2105_04923.isRealKuramotoSolOn_re_of_im_eq` and
  `Papers.arxiv_2105_04923.isRealKuramotoSol_re_of_im_eq` prove that whenever adjacent nodes
  share equal imaginary parts ($A_{ij} \neq 0 \implies \theta_{i,\mathrm{im}}(t) =
  \theta_{j,\mathrm{im}}(t)$), the real part $\theta_{\mathrm{re}}(t)$ solves the zero-frequency
  real Kuramoto ODE exactly with coupling constant $\gamma$ (witnessed non-trivially by
  `Papers.arxiv_2105_04923.isRealKuramotoSol_re_k2ComplexKuramotoWitness`).

## Source-to-Module Mapping

| Source Location (`ko1.tex`) | Mathematical Content | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| Eq. (1) (``), lines 107–122 | Real Kuramoto ODE and homogeneous rotating coordinate frame ($\omega = 0$) | `ComplexReformulation`: `Papers.arxiv_2105_04923.IsRealKuramotoSol`, `Papers.arxiv_2105_04923.IsRealKuramotoSolOn`, `Papers.arxiv_2105_04923.rotatingFrame`, `Papers.arxiv_2105_04923.isRealKuramotoSol_rotatingFrame_iff` |
| Eq. (2) (``), lines 123–128 | Complex-valued Kuramoto ODE with rescaled coupling $\gamma = 2\kappa/\pi$ | `ComplexReformulation`: `Papers.arxiv_2105_04923.couplingGamma`, `Papers.arxiv_2105_04923.IsComplexKuramotoSol`, `Papers.arxiv_2105_04923.IsComplexKuramotoSolOn` |
| Eqs. (3)–(10) (``, ``), lines 129–175 | Euler interaction identity, diagonal matrix inversion, linear lift $\dot{\boldsymbol{x}} = \gamma A \boldsymbol{x}$, exact matrix-exponential solution $\boldsymbol{x}(t) = e^{\gamma t A}\boldsymbol{x}(0)$, local uniqueness on preconnected sets, and local phase-lift existence | `ComplexReformulation`: `Papers.arxiv_2105_04923.euler_interaction_identity`, `Papers.arxiv_2105_04923.diag_exp_neg_mul_diag_exp`, `Papers.arxiv_2105_04923.eqMatrix_of_isComplexKuramotoSol`, `Papers.arxiv_2105_04923.eqDiag_of_isComplexKuramotoSol`, `Papers.arxiv_2105_04923.isComplexKuramotoSol_iff_hasDerivAt_exp`, `Papers.arxiv_2105_04923.complexKuramotoState`, `Papers.arxiv_2105_04923.exp_mulVec_of_isComplexKuramotoSolOn`, `Papers.arxiv_2105_04923.exp_mulVec_of_isComplexKuramotoSol`, `Papers.arxiv_2105_04923.exists_open_ball_isComplexKuramotoSolOn` |
| Eq. (11), lines 177–183 | Spectral diagonalization $\boldsymbol{x}(t) = V e^{\gamma t D} V^{-1}\boldsymbol{x}(0)$ for undirected graphs | `ComplexReformulation`: `Papers.arxiv_2105_04923.complexKuramotoState_eq_of_conj`, `Papers.arxiv_2105_04923.undirectedGraph_adjMatrix_diagonalization` |
| Eq. (12), lines 185–191 | Polar amplitude-phase decomposition $e^{\mathrm{i}z} = e^{-\mathrm{Im}(z)} e^{\mathrm{i}\,\mathrm{Re}(z)}$, principal argument recovery, and coupled $(\theta_{\mathrm{re}}, \theta_{\mathrm{im}})$ ODE | `ComplexReformulation`: `Papers.arxiv_2105_04923.complexExp_re_im_decomp`, `Papers.arxiv_2105_04923.arg_complexExp_eq_re`, `Papers.arxiv_2105_04923.hasDerivAt_re_im_of_isComplexKuramotoSol`, `Papers.arxiv_2105_04923.k2RealKuramotoWitness`, `Papers.arxiv_2105_04923.k2ComplexKuramotoWitness` |
| Lines 84, 127, 216 (see Formalization Notes) | Total-phase conservation for real KM, sharp equal-imaginary-part coincidence repair, $K_2$ coupling-mismatch & local/global $K_3$ non-equivalence disproofs, and $K_{200}$ counterphase equilibrium vs. zero-crossing escape | `RealComplexComparison`: `Papers.arxiv_2105_04923.hasDerivAt_sum_of_isRealKuramotoSolOn_symm`, `Papers.arxiv_2105_04923.sum_eq_of_isRealKuramotoSol_symm`, `Papers.arxiv_2105_04923.isRealKuramotoSolOn_re_of_im_eq`, `Papers.arxiv_2105_04923.not_isRealKuramotoSolOn_re_k2ComplexKuramotoWitness_of_couplingGamma`, `Papers.arxiv_2105_04923.not_isRealKuramotoSol_re_k2ComplexKuramotoWitness_of_couplingGamma`, `Papers.arxiv_2105_04923.k3ComplexKuramotoWitness`, `Papers.arxiv_2105_04923.isComplexKuramotoSol_k3Witness`, `Papers.arxiv_2105_04923.eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSolOn`, `Papers.arxiv_2105_04923.eq_k3ComplexKuramotoWitness_of_isComplexKuramotoSol`, `Papers.arxiv_2105_04923.re_k3ComplexKuramotoWitness_mem_Ioc`, `Papers.arxiv_2105_04923.not_isRealKuramotoSolOn_re_k3ComplexKuramotoWitness`, `Papers.arxiv_2105_04923.not_isRealKuramotoSol_re_k3ComplexKuramotoWitness`, `Papers.arxiv_2105_04923.not_isRealKuramotoSolOn_of_exp_eq_k3Witness`, `Papers.arxiv_2105_04923.not_isRealKuramotoSol_of_exp_eq_k3Witness`, `Papers.arxiv_2105_04923.k3NonEquivalence_witness`, `Papers.arxiv_2105_04923.isRealKuramotoSol_const_of_mem_zero_pi`, `Papers.arxiv_2105_04923.k200Counterphase_real_vs_complex_contrast` |
| Lines 111, 196, 248 | Undirected ring graph $\mathfrak{G}_{RG}(N, k)$, regularity, $C_N$ at $k = 1$, and $K_N$ at $k \ge \lfloor N/2 \rfloor$ ($K_3$, $K_{200}$) | `RingGraph`: `Papers.arxiv_2105_04923.ringGraph`, `Papers.arxiv_2105_04923.ringGraph_one_eq_cycleGraph`, `Papers.arxiv_2105_04923.ringGraph_eq_top_of_half_le`, `Papers.arxiv_2105_04923.isRegularOfDegree_ringGraph`, `Papers.arxiv_2105_04923.ringGraph_three_one`, `Papers.arxiv_2105_04923.ringGraph_twoHundred_hundred` |
| Eqs. (13)–(14), lines 200–213 | Circulant adjacency matrix, unitary DFT diagonalization (CDT), cosine eigenvalues, and closed-form matrix-exponential propagator | `PaperLib.LinearAlgebra.Matrix.CirculantDFT` (`Matrix.dftCirculantEigenvalue`, `Matrix.rowCirculant_eq_dftMatrix_mul_diagonal`, `Matrix.exp_smul_rowCirculant`) and `RingGraph`: `Papers.arxiv_2105_04923.ringGraphEigenvalue`, `Papers.arxiv_2105_04923.ringGraph_adjMatrix_eq_dftMatrix_mul_diagonal`, `Papers.arxiv_2105_04923.exp_smul_ringGraph_adjMatrix_mulVec`, `Papers.arxiv_2105_04923.exp_smul_completeGraph_adjMatrix_mulVec`, `Papers.arxiv_2105_04923.ringGraph_three_one_witness` |
| Eq. (15), lines 214–232 | Kuramoto order parameter $r(t) = N^{-1}\sum_j e^{\mathrm{i}\theta_j(t)} \in [0, 1]$, synchronization iff $\lvert r \rvert = 1$, asymptotic synchronization ($t \to +\infty$ and $\kappa \to +\infty$) and counterphase escape on $K_N$, and $K_2, K_3, K_{200}$ witnesses | `OrderParameter`: `Papers.arxiv_2105_04923.analyticalPhases`, `Papers.arxiv_2105_04923.kuramotoOrderParam_mem_Icc`, `Papers.arxiv_2105_04923.kuramotoOrderParam_eq_one_iff`, `Papers.arxiv_2105_04923.complexKuramotoState_ringGraph_eq_dft`, `Papers.arxiv_2105_04923.tendsto_kuramotoOrderParam_analyticalPhases_ringGraph`, `Papers.arxiv_2105_04923.kuramotoOrderParam_analyticalPhases_ringGraph_couplingGamma_zero`, `Papers.arxiv_2105_04923.tendsto_kuramotoOrderParam_analyticalPhases_ringGraph_atTop_kappa`, `Papers.arxiv_2105_04923.balanced_complexKuramotoState_ringGraph`, `Papers.arxiv_2105_04923.kuramotoOrderParam_k2Witness`, `Papers.arxiv_2105_04923.k3Synchronization_witness`, `Papers.arxiv_2105_04923.k200CounterphaseEscape_witness` |
| Lines 233–244 (Fig. 4) | Erdős–Rényi $\mathfrak{G}_{ER}(N, p)$ and Watts–Strogatz $\mathfrak{G}_{WS}(N, k, q)$ random graph ensembles, edge-count preservation, almost-sure spectral Kuramoto evaluation, and Figure 4 parameter witnesses | `RandomGraphs`: `Papers.arxiv_2105_04923.simpleGraph_spectral_complexKuramoto`, `Papers.arxiv_2105_04923.erdosRenyiMeasure`, `Papers.arxiv_2105_04923.erdosRenyiMeasure_ae_spectral_kuramoto`, `Papers.arxiv_2105_04923.erdosRenyi_fig4_witness`, `Papers.arxiv_2105_04923.wsEdgePairs`, `Papers.arxiv_2105_04923.wattsStrogatzPMF`, `Papers.arxiv_2105_04923.wattsStrogatzMeasure`, `Papers.arxiv_2105_04923.wattsStrogatzMeasure_zero`, `Papers.arxiv_2105_04923.wattsStrogatzMeasure_ae_edgeSet_ncard`, `Papers.arxiv_2105_04923.wattsStrogatzMeasure_ae_spectral_kuramoto`, `Papers.arxiv_2105_04923.wattsStrogatz_smallWorld_nontrivial_witness`, `Papers.arxiv_2105_04923.wattsStrogatz_fig4_witness` |
| — | Umbrella export | `Papers.arxiv_2105_04923` |
