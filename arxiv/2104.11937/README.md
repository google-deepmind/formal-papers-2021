# Non-Commutative Graphs Based on Finite-Infinite System Couplings (`arXiv:2104.11937v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. G. Amosov, A. S. Mokeev, and A. N. Pechen, *"Non-commutative graphs based on finite-infinite system couplings: quantum error correction for a qubit coupled to a coherent field"*, `arXiv:2104.11937v1` (*Phys. Rev. A*, **103**:4, 042407 (2021)).

## Formalization Notes

All entries below reference the compiled LaTeX source
`AmosovMokeevPechen_QEC_JC_System.tex` (`arXiv:2104.11937v1`, *Phys. Rev. A*, **103**:4, 042407 (2021)). Every discrepancy listed here is a local statement discrepancy: a formal disproof witness is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2104_11937`, together with the sharp amended statement and all downstream results.

### 1. Ground-State Eigenenergy Formula (`AmosovMokeevPechen_QEC_JC_System.tex:176`)

- **Source statement**: Section 3 writes $E_{0,g} = \frac{\omega_f + \Delta}{2}$ where $\Delta = \omega_f - \omega_s$.
- **Note**: On $|0, g\rangle = |g\rangle \otimes |0\rangle$, the Jaynes–Cummings Hamiltonian $H = \omega_f a^+ a^- + \frac{\omega_s}{2}\sigma_z + \frac{\kappa}{2}(\sigma^- a^+ + \sigma^+ a^-)$ satisfies $H|0,g\rangle = -\frac{\omega_s}{2}|0,g\rangle = \frac{\Delta - \omega_f}{2}|0,g\rangle$, whereas $\frac{\omega_f + \Delta}{2} = \omega_f - \frac{\omega_s}{2}$ differs by $\omega_f$.
- **Formal witness and repair** (`Papers/arxiv_2104_11937/JaynesCummings.lean`):
  - Disproof witness: `Papers.arxiv_2104_11937.erratum_groundEnergy_discrepancy` proves `((1 : ℝ) + jcDetuning 1 1) / 2 ≠ jcGroundEnergy 1`.
  - Adjusted formulation: `jcGroundEnergy ωs = -ωs / 2`, `jcGroundEnergy_eq_detuning`, and `jcHamiltonian_ground` establish the exact eigenvalue $-\omega_s / 2 = (\Delta - \omega_f) / 2$.

### 2. Dressed-State Mixing Angle and Normalization (`AmosovMokeevPechen_QEC_JC_System.tex:165–173`)

- **Source statement**: For $\Delta \neq 0$, Section 3 defines $\theta_n = \tan^{-1}(\kappa\sqrt{n}/\Delta)$ for $|n, +\rangle = \cos(\theta_n/2)|n-1,e\rangle + \sin(\theta_n/2)|n,g\rangle$ and $|n, -\rangle = \sin(\theta_n/2)|n-1,e\rangle - \cos(\theta_n/2)|n,g\rangle$; for $\Delta = 0$, it writes unnormalized $|n,+\rangle = |n-1,e\rangle + |n,g\rangle$ and $|n,-\rangle = |n,g\rangle - |n-1,e\rangle$.
- **Note**:
  1. Because $\tan^{-1}(\kappa\sqrt{n}/\Delta) \in (-\pi/2, \pi/2)$ has the opposite sign relative to the $(|n-1,e\rangle, |n,g\rangle)$ Hamiltonian block (off-diagonal $\frac{\kappa\sqrt{n}}{2}$, diagonal difference $-\Delta$), the formula $\theta_n = \tan^{-1}(\kappa\sqrt{n}/\Delta)$ does not produce eigenvectors of $H$ for $\Delta \neq 0$ and is undefined at $\Delta = 0$.
  2. The resonant vectors omit the normalization factor $1/\sqrt{2}$ (and invert the sign of $|n, -\rangle$ relative to the $\theta_n \to \pi/2$ limit).
- **Formal witnesses and repair** (`Papers/arxiv_2104_11937/JaynesCummings.lean`):
  - Disproof witnesses: `Papers.arxiv_2104_11937.erratum_nonresonant_arctan_not_eigenvector` shows that at $(\omega_f, \omega_s, \kappa) = (2, 1, 1)$, $n = 1$, $\theta_1 = \arctan(1) = \pi/4$, the candidate vector $\cos(\theta_1/2)|0,e\rangle + \sin(\theta_1/2)|1,g\rangle$ is not an eigenvector of `jcHamiltonian 2 1 1`; `Papers.arxiv_2104_11937.erratum_resonant_unnormalized_norm_ne_one` proves `‖jcKetE 0 + jcKetG 1‖ ≠ 1`.
  - Adjusted formulation: `jcMixingAngle ωf ωs κ n` equals $\pi/2$ when $\Delta = 0 \wedge \kappa = 0$ and $\arccos(-\Delta / \sqrt{\Delta^2 + \kappa^2 n})$ otherwise, unifying both regimes and giving exact orthonormal dressed eigenvectors (`jcHamiltonian_dressedPlus`, `jcHamiltonian_dressedMinus`, `jcDressedBasis`).

### 3. Open Upper Endpoint $[0, R)$ vs. Closed Interval $[0, R]$ (`AmosovMokeevPechen_QEC_JC_System.tex:276, 311–316`)

- **Source statement**: Section 5 takes $x \in [0, R]$ in the definitions of $P_x^1, P_x^2$ and in the statement of Theorem 1 (`L311–316`), as well as $\rho_1, \rho_2 > 0$ on $[0, R]$ (`L276`), whereas Section 4 (`L242, L248`) uses $0 \le x < R$.
- **Note**: For any integrable positive weight $\rho$ on $(0, R)$ with $R > 0$, the power moments satisfy $c_k \le c_0 R^k$, so $R^k / c_k \ge c_0^{-1} > 0$ for every $k \in \mathbb{N}$ and the normalization series $N(R)^2 = \sum_{k=0}^\infty R^k / c_k$ diverges at $x = R$. Thus $|J, R, y\rangle$ and $|S, R, y\rangle$ are not well-defined unit states and $P_R^1$ is not a projection (collapsing to $0$ under totalized summation).
- **Formal witnesses and repair** (`Papers/arxiv_2104_11937/TheoremOne.lean`):
  - Disproof witnesses: `Papers.arxiv_2104_11937.erratum_gazeauKlauderVec_boundary_diverges` and `Papers.arxiv_2104_11937.erratum_gazeauKlauder_boundary_diverges`.
  - Adjusted formulation: parameterizing `x ∈ Set.Ico 0 R` ($[0, R)$), under which `theoremOne` and `theoremOne_paper_threshold` hold.

### 4. Integral Weight $R^{-1}$ and Subspace Misprint in Theorem 1 Proof (`AmosovMokeevPechen_QEC_JC_System.tex:332–334`)

- **Source statement**: In the proof of Theorem 1, the identity-resolution integral is written as
  $$\int_0^R \int_{-\infty}^{+\infty} \tau_1(x)\left(|J,x,t\rangle\langle J,x,t| + \frac{1}{\tau_1(x)}\mathbb{I}_{\mathcal{H}_2} + \frac{\tau_2(x)}{\tau_1(x)}|S,x,t\rangle\langle S,x,t|\right) dx\,d\mu(t) = \mathbb{I}_{\mathcal{H}}.$$
- **Note**: Multiplying $\tau_1(x)^{-1} P_{\mathcal{H}_3}$ by $\tau_1(x)$ and integrating over $x \in (0, R)$ yields $R \cdot P_{\mathcal{H}_3}$ unless normalized by $R^{-1}$, and the middle projector is printed as $\mathbb{I}_{\mathcal{H}_2}$ rather than $P_{\mathcal{H}_3}$ (whereas $P_{\mathcal{H}_1} + 2 P_{\mathcal{H}_2} \neq \mathbb{I}_{\mathcal{H}}$).
- **Formal witnesses and repair** (`Papers/arxiv_2104_11937/TheoremOne.lean`):
  - Disproof witnesses: `Papers.arxiv_2104_11937.erratum_integral_weight_missing_inv_R` and `Papers.arxiv_2104_11937.erratum_middle_term_subspace2_ne_one`.
  - Adjusted formulation: `jcStarProjection_sum_eq_id` ($P_{\mathcal{H}_1} + P_{\mathcal{H}_2} + P_{\mathcal{H}_3} = \mathbb{I}$), combined with the individual ultraweak/WOT resolutions `starProjection_jcSubspace1_mem_ultraweakClosure_gkProjJ` and `starProjection_jcSubspace2_mem_ultraweakClosure_gkProjS` and membership `P_{\mathcal{H}_3} ∈ unitaryOrbitUltraweakGraph` (`one_mem_unitaryOrbitUltraweakGraph_jc`).

### 5. Anticlique Cross-Term Misprint (`AmosovMokeevPechen_QEC_JC_System.tex:340`)

- **Source statement**: The anticlique verification displays $P_{\mathcal{H}_3} |S,x,t\rangle\langle J,x,t| P_{\mathcal{H}_3} = 0$.
- **Note**: In verifying the Knill–Laflamme condition on the orbit of $P_x^2 = |S,x,0\rangle\langle S,x,0|$, the required diagonal term is $P_{\mathcal{H}_3} |S,x,t\rangle\langle S,x,t| P_{\mathcal{H}_3} = 0$ rather than the off-diagonal cross term $|S,x,t\rangle\langle J,x,t|$. Both vanish by orthogonality $\mathcal{H}_1, \mathcal{H}_2 \perp \mathcal{H}_3$.
- **Formal witness** (`Papers/arxiv_2104_11937/TheoremOne.lean`):
  - `Papers.arxiv_2104_11937.erratum_anticlique_cross_term_zero` proves that both the printed cross term and the intended diagonal projection vanish, with `starProjection_jcSubspace3_comp_gkProjS_comp` supplying the term needed in `theoremOne`.

### 6. Dimension Count of $\mathcal{H}_3(K_0)$ and Haroche Example (`AmosovMokeevPechen_QEC_JC_System.tex:345–349, 373`)

- **Source statement**: Section 6 states that $\dim \mathcal{H}_3(K_0) = K_0 - 1$ (stating $\mathcal{H}_3(1)$ would be empty), sets $K_0^* = \max\{3, M_0\}$ to obtain $\dim \mathcal{H}_3 \ge 2$, and for the Haroche parameters with $K_0 = 3$ reports $D_{\min} = 2$ with $\mathcal{H}_3(3)$ spanned by $|g,0\rangle$ and $|1,-\rangle = |1,g\rangle - |0,e\rangle$.
- **Note**: By Eq. (15) (`L206`), $\mathcal{H}_3(K_0) = \mathrm{span}(\{|0, g\rangle\} \cup \{|n, -\rangle : 1 \le n < K_0\})$ is spanned by $1 + (K_0 - 1) = K_0$ pairwise orthogonal unit eigenstates for every $K_0 \ge 1$. Consequently:
  1. $\dim \mathcal{H}_3(K_0) = K_0$ (never $K_0 - 1$): $\mathcal{H}_3(1) = \mathrm{span}\{|0, g\rangle\}$ has dimension $1$, $\mathcal{H}_3(3)$ is spanned by $\{|0, g\rangle, |1, -\rangle, |2, -\rangle\}$ and has dimension $3$ (not $2$), and the sharp lower bound for $\dim \mathcal{H}_3(K_0) \ge 2$ is $K_0 \ge \max\{2, M_0\}$.
  2. The displayed Haroche eigenstate $|1,-\rangle = |1,g\rangle - |0,e\rangle$ omits the $1/\sqrt{2}$ normalization factor (and flips the global sign).
- **Formal witnesses and repairs** (`Papers/arxiv_2104_11937/ErrorSubspaceAnalysis.lean`):
  - Disproof witnesses: `erratum_jcSubspace3_finrank_ne_pred`, `erratum_jcSubspace3_one_nonempty`, `erratum_haroche_jcSubspace3_three`, `erratum_haroche_dressedMinus_one`.
  - Adjusted formulations: `finrank_jcSubspace3` ($\dim \mathcal{H}_3(K_0) = K_0$), `repairedCodingThreshold` ($\max\{2, M_0\}$), `two_le_finrank_jcSubspace3_of_repairedCodingThreshold_le`, `jcSubspace3_three_eq_span`, `haroche_finrank_jcSubspace3` ($= 3$ at $K_0 = 3$), `haroche_repaired_finrank_eq_two` ($= 2$ at $K_0 = 2$), `haroche_dressedMinus_one_eq`, and `theoremOne` (covering every $K_0 \ge \max\{2, M_0\}$, while `theoremOne_paper_threshold` preserves the source bound $K_0 \ge \max\{3, M_0\}$).

### 7. Non-Resonant $\gamma_s$-Monotonicity, Resonant Extremality, and Fig. 2 Endpoint (`AmosovMokeevPechen_QEC_JC_System.tex:357, 359–362`)

- **Source statement**:
  1. *"For non-resonant case for fixed $\gamma_f$ decreasing the value $\gamma_s$ will decrease $M_0$."* (`L357`)
  2. *"The resonant case is the extremal case in the inequality (26), what means if $M_0$ satisfies it for some $\gamma_f$, then for the same parameter $\gamma_f$ the number $M_0$ also solves the inequality in the resonant case."* (`L357`)
  3. Figure 2 (`L359–362`) plots $D_{\min}$ rising above $1200$ over $\gamma_f \in [0.02, 0.20]$, $\gamma_s \in [0, 140]$ (and plots $K_0^* - 1$ via Item 6).
- **Note**:
  1. In Eq. (26), $\sqrt{(\gamma_f^{-1} - \gamma_s^{-1})^2 + m + 1} + \sqrt{(\gamma_f^{-1} - \gamma_s^{-1})^2 + m} > \gamma_f / 2$, the left-hand side increases strictly with $|\gamma_f^{-1} - \gamma_s^{-1}|$. Hence, for $\gamma_s > \gamma_f$, decreasing $\gamma_s$ toward $\gamma_f$ *increases* $M_0$, whereas decreasing $\gamma_s$ decreases $M_0$ only when $\gamma_s \le \gamma_f$.
  2. Because $(\gamma_f^{-1} - \gamma_s^{-1})^2 \ge 0$, every $m$ satisfying the resonant inequality ($\gamma_s = \gamma_f$) solves the non-resonant inequality for all $\gamma_s$ (the reverse direction of the stated implication), so $M_0(\omega_f, \omega_s, \kappa) \le M_0(\omega_f, \omega_f, \kappa)$.
  3. Because the left-hand side of Eq. (26) is at least $1$ for all $m \ge 1$, $\gamma_f < 2$ forces $M_0 = 1$ for every $\gamma_s \in \mathbb{R}$, disagreeing with the large-$D_{\min}$ growth in Fig. 2 (e.g., at $(\gamma_f, \gamma_s) = (0.20, 140)$).
- **Formal witnesses and adjusted formulations** (`Papers/arxiv_2104_11937/ErrorSubspaceAnalysis.lean`):
  - Disproof witnesses: `erratum_decreasing_gammaS_counterexample` (at $\omega_f = 200, \kappa = 1493$, decreasing $\gamma_s$ from $149.3$ to $7.465$ raises $M_0$ from $\le 3$ to $\ge 4$), `erratum_resonant_extremal_counterexample` (at $(\omega_f, \omega_s, \kappa) = (200, 10, 1493)$ and $m = 3$, `mindimIneq` holds non-resonantly yet fails resonantly), and `erratum_fig2_endpoint` (at $(\gamma_f, \gamma_s) = (1/5, 140)$, $M_0 = 1$, giving `repairedCodingThreshold = 2` and `paperCodingThreshold = 3`).
  - Adjusted formulations: `jcMinThreshold_mono_gammaS_le_gammaF`, `jcMinThreshold_mono_gammaF_le_gammaS`, `mindimIneq_of_resonant`, `jcMinThreshold_le_resonant`, and `jcMinThreshold_eq_one_of_couplingRateF_lt_two`.

## Source & Attribution

- **Title**: *Non-commutative graphs based on finite-infinite system couplings: quantum error correction for a qubit coupled to a coherent field*
- **Author(s)**: G. G. Amosov, A. S. Mokeev, A. N. Pechen
- **Copyright**: Copyright © 2021 G. G. Amosov, A. S. Mokeev, A. N. Pechen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11937 (`arXiv:2104.11937v1`); DOI: https://doi.org/10.1103/PhysRevA.103.042407; Phys. Rev. A, 103:4, 042407 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, construction, intermediate lemma, and theorem across Sections 2–6 of `AmosovMokeevPechen_QEC_JC_System.tex` (`arXiv:2104.11937v1`) is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external conjecture assumptions.

Several local statement discrepancies in the source preprint (concerning the ground-state eigenenergy $E_{0,g}$, dressed mixing-angle branch and resonant normalization, open vs. closed interval $[0, R)$ in Section 5, the $R^{-1}$ weight and $\mathbb{I}_{\mathcal{H}_2}$ / cross-term typos in the proof of Theorem 1, the exact dimension $\dim \mathcal{H}_3(K_0) = K_0$ vs. $K_0 - 1$, non-resonant $\gamma_s$-monotonicity, resonant extremality, and the numerical endpoint in Fig. 2) are formally witnessed by disproof theorems and amended; see `## Formalization Notes`. Section 1 is an introductory literature overview, and Section 7 summarizes the proved main results while noting applicability to general Hamiltonians admitting a direct-sum decomposition into two strictly increasing eigenenergy sequences (captured abstractly by the general Gazeau–Klauder and isometry-pushforward API in `Papers/arxiv_2104_11937/Prerequisites/Analysis/InnerProductSpace/GazeauKlauder.lean`).

## Canonical Carriers and Library Architecture

1. **General Gazeau–Klauder Theory (`Papers/arxiv_2104_11937/Prerequisites/Analysis/InnerProductSpace/GazeauKlauder.lean`, `namespace InnerProductSpace`)**:
   Paper-independent development of Gazeau–Klauder coherent states on an arbitrary complex Hilbert space `H` with `HilbertBasis ℕ ℂ H`, strictly increasing real eigenvalues `h : ℕ → ℝ`, and strictly positive integrable weight `ρ` on `(0, R)`:
   - Power moments and $k$-th root limit: `gazeauKlauderMoment`, `gazeauKlauderMoment_pos`, `gazeauKlauderMoment_le`, `le_gazeauKlauderMoment`, `tendsto_gazeauKlauderMoment_root`.
   - Normalization series, positivity, continuity on $[0, R)$, and local integrability of $\tau$: `gazeauKlauderNormSq`, `gazeauKlauderNorm`, `gazeauKlauderTau`, `summable_gazeauKlauderNormSq`, `continuousOn_gazeauKlauderNorm`, `integrableOn_gazeauKlauderTau`.
   - Coherent vectors and rank-one orthogonal projections: `gazeauKlauderVec`, `norm_gazeauKlauderVec`, `continuousOn_gazeauKlauderVec`, `gazeauKlauderProj`, `isStarProjection_gazeauKlauderProj`, `continuousOn_gazeauKlauderProj`.
   - Diagonal unitary evolution and temporal stability: `diagUnitary`, `diagUnitary_mem_unitary`, `continuous_diagUnitary_apply`, `diagUnitary_apply_gazeauKlauderVec`, `apply_gazeauKlauderVec_of_apply_basis`, `diagUnitary_conj_gazeauKlauderProj`, `conj_gazeauKlauderProj_of_apply_basis`.
   - Cesàro–Bochner norm convergence and WOT/ultraweak resolution of the identity: `wotClosureSubmodule`, `gazeauKlauderSpan`, `gazeauKlauderAvgOp`, `gazeauKlauderDiagOp`, `tendsto_gazeauKlauderAvgOp_norm`, `tendsto_gazeauKlauderDiagOp_wot`, `tendsto_gazeauKlauderDiagOp_ultraweak`, `one_mem_ultraweakClosure_gazeauKlauderProj`, `one_mem_wotClosure_gazeauKlauderProj`.
   - Linear-isometry pushforward to closed subspaces and concrete witness: `isometryConjCLM`, `tendsto_isometryConj_ultraweak`, `tendsto_isometryConj_wot`, `starProjection_mem_ultraweakClosure_gazeauKlauderProj_of_isometry`, `starProjection_mem_wotClosure_gazeauKlauderProj_of_isometry`, `witness_l2_gazeauKlauder`.

2. **Paper Modules (`Papers/arxiv_2104_11937/`, `namespace Papers.arxiv_2104_11937`, entry `Papers/arxiv_2104_11937.lean`)**:
   - `QuantumGraphs.lean` (Section 2): `IsNoncommutativeGraph` (bridged to `Submodule.IsOperatorSystem`), `IsPaperQuantumAnticlique` (bridged to `QuantumInfo.IsQuantumAnticlique` via `isPaperQuantumAnticlique_iff_knillLaflamme` and preserved under `ultraweakClosure` / `wotClosure`), `IsKrausFamily`, `krausDualChannel`, `finKrausChannel`, `krausSpan`, `krausUltraweakGraph`, `krausWOTGraph`, `IsOrthogonalResolution`, `projMeasurement`, `evolvedProj`, `evolvedProjMeasurement`, `unitaryOrbitSpan`, `unitaryOrbitUltraweakGraph`, `unitaryOrbitWOTGraph`, `isOperatorSystem_unitaryOrbitWOTGraph_of_isOrthogonalResolution`, `isPaperQuantumAnticlique_unitaryOrbitWOTGraph_iff`, `isPaperQuantumAnticlique_evolvedProjMeasurement_iff`, and finite-dimensional witness `exists_unitaryOrbit_operatorSystem_and_paperQuantumAnticlique`.
   - `JaynesCummings.lean` (Section 3 & Fig. 1): `QubitHilbert` (`EuclideanSpace ℂ (Fin 2)` with `TauCeti.pauli` bridges `sigmaZ_eq_pauli`, `sigmaPlus_add_sigmaMinus_eq_pauli`, `smul_sigmaMinus_sub_sigmaPlus_eq_pauli`), `FieldHilbert` (`Lp ℂ 2 volume` with `TauCeti.hermiteHilbertBasis` and Hermite–Schwartz ladder bridges), `JCHilbert` (`HilbertTensor ℂ QubitHilbert FieldHilbert`), `jcHamiltonian` on `jcCore`, exact dressed eigenstates `jcDressedPlus`/`jcDressedMinus` (`jcHamiltonian_ground`, `jcHamiltonian_dressedPlus`, `jcHamiltonian_dressedMinus`), `jcDressedBasis`, unitary evolution `jcUnitary` satisfying the Schrödinger equation (`hasDerivAt_jcUnitary_apply_core`), spectral sequences `jcSeqJ`/`jcSeqS`, minimal threshold `jcMinThreshold` (`strictMono_jcSeqJ`, `jcSeqS_strictMono_ge`), orthogonal direct sum `jcSubspace1 ⊕ jcSubspace2 ⊕ jcSubspace3` (`jcStarProjection_sum_eq_id`, `jcUnitary_comp_starProjection_jcSubspace{1,2,3}`, `finrank_jcSubspace3`), and Section 3 formalization notes (`erratum_groundEnergy_discrepancy`, `erratum_resonant_unnormalized_norm_ne_one`, `erratum_nonresonant_arctan_not_eigenvector`).
   - `TheoremOne.lean` (Section 5): coherent states `gkStateJ`/`gkStateS` and projections `gkProjJ`/`gkProjS` in $\mathcal{H}_1$ and $\mathcal{H}_2(K_0)$, Cesàro–Bochner and WOT/ultraweak identity resolutions (`tendsto_gkProjJ_avg_norm`, `tendsto_gkDiagOpJ_ultraweak`, `starProjection_jcSubspace1_mem_ultraweakClosure_gkProjJ`, `starProjection_jcSubspace2_mem_ultraweakClosure_gkProjS`), temporal stability (`jcUnitary_apply_gkState{J,S}`, `jcUnitary_conj_gkProj{J,S}`), projection family `jcProjectionFamily` and bridge operator `jcBridgeOp`, `one_mem_unitaryOrbit{Ultraweak,WOT}Graph_jc`, main theorems `theoremOne` (sharp threshold $K_0 \ge \max\{2, M_0\}$), `theoremOne_paper_threshold` (source threshold $K_0 \ge \max\{3, M_0\}$), `theoremOne_witness`, and Section 5 formalization notes (`erratum_gazeauKlauderVec_boundary_diverges`, `erratum_gazeauKlauder_boundary_diverges`, `erratum_integral_weight_missing_inv_R`, `erratum_middle_term_subspace2_ne_one`, `erratum_anticlique_cross_term_zero`).
   - `ErrorSubspaceAnalysis.lean` (Section 6, Fig. 2, Fig. 3): `repairedCodingThreshold` / `paperCodingThreshold`, `couplingRateF` / `couplingRateS`, `mindimIneq` (`jcMinThreshold_le_iff_mindimIneq`), resonant steps (`resonant_threshold_le_jcMinThreshold`, `resonant_four_le_jcMinThreshold_iff`, `resonant_four_threshold_bounds`), RWA regime (`jcMinThreshold_eq_one_of_couplingRateF_lt_two`, `rwa_thresholds_eq`), non-symmetry (`mindimIneq_nonsymmetric`, `jcMinThreshold_nonsymmetric`), Haroche parameters (`harocheKappa`, `harocheOmega`, `haroche_jcMinThreshold_eq_one`, `haroche_finrank_jcSubspace3`, `haroche_repaired_finrank_eq_two`, `haroche_dressedMinus_one_eq`), unbounded dimension (`exists_jcSubspace3_finrank_ge`), and Section 6 formalization notes with adjusted formulations (`erratum_jcSubspace3_finrank_ne_pred`, `erratum_jcSubspace3_one_nonempty`, `erratum_haroche_jcSubspace3_three`, `erratum_haroche_dressedMinus_one`, `mindimIneq_of_resonant`, `jcMinThreshold_le_resonant`, `erratum_resonant_extremal_counterexample`, `erratum_decreasing_gammaS_counterexample`, `jcMinThreshold_mono_gammaS_le_gammaF`, `jcMinThreshold_mono_gammaF_le_gammaS`, `erratum_fig2_endpoint`).

## Verification Commands

```bash
lake build Papers.arxiv_2104_11937.Prerequisites.Analysis.InnerProductSpace.GazeauKlauder
lake exe runLinter --no-build Papers.arxiv_2104_11937.Prerequisites.Analysis.InnerProductSpace.GazeauKlauder
lake exe module-system Papers.arxiv_2104_11937 Papers.arxiv_2104_11937.Prerequisites.Analysis.InnerProductSpace.GazeauKlauder
lake exe axioms --module Papers.arxiv_2104_11937
lake exe axioms --module Papers.arxiv_2104_11937.Prerequisites.Analysis.InnerProductSpace.GazeauKlauder
```
