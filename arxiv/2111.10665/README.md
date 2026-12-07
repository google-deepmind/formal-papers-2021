# Location-Aware Beamforming for MIMO-Enabled UAV Communications: An Unknown Input Observer Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Location-aware Beamforming for MIMO-enabled UAV Communications: An Unknown Input Observer Approach*
- **Author(s)**: Alireza Mohammadi, Mehdi Rahmati, Hafiz Malik
- **Copyright**: Copyright © 2021 Alireza Mohammadi, Mehdi Rahmati, Hafiz Malik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10665 (`arXiv:2111.10665v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Version**: Formalized from the compiled LaTeX source of `arXiv:2111.10665v1` (`main.tex`, strictly preceding `\end{document}`).
- **Mathematical Scope**: Every formal mathematical definition, state-space reduction, synthesis linear matrix inequality (LMI), stability/gain theorem, input-reconstruction bound, angular-extraction lemma, and deterministic simulation model in Sections II, III, and IV is formalized and proved in full. Three statement discrepancies discovered during formalization are documented with explicit counterexamples and proved repairs in [Formalization Notes](#formalization-notes). Empirical Monte Carlo RF link-level bit-error-rate and spectral-efficiency simulation plots (Figures 4–8 of the preprint, generated via 16-QAM OFDM waveform and convolutional coding runs) are numerical plots outside the scope of deterministic mathematical theorems.

## Module Overview & Source Correspondence

| Lean Module | Source Section & Labels | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2111_10665.CommunicationModel`](Papers/arxiv_2111_10665/CommunicationModel.lean) | Section II: Communication Model & Beamformer Design (``, ``, ``, Eqs. (1)–(2), (7)) | `steeringPhaseNode`, `centralSteeringVec`, `uavSteeringVec`, `receivedSignal`, `steeringMatrix`, `zfBeamformer`, `steeringPhaseNode_injOn_Ioo`, `steeringPhaseNode_injOn_Icc_of_lt`, `steeringMatrix_injective_of_pairwise_ne`, `zfBeamformer_gram_posDef`, `zfBeamformer_right_inv`, `zfBeamformer_conj_hermitian_inv`, `zfBeamformer_zero_forcing` |
| [`Papers.arxiv_2111_10665.KinematicModel`](Papers/arxiv_2111_10665/KinematicModel.lean) | Section II: Equations of Motion of the UAV Network (``, ``, Eqs. (3)–(6)) | `singleUavStep`, `uavStackLinearEquiv`, `uavStackIsometry`, `samplingMatrix`, `nonsing_inv_samplingMatrix`, `l2_opNorm_samplingMatrix`, `lumpedUnknownInput`, `aggregateStateStep`, `aggregateOutput`, `singleUavStep_iff_aggregateStateStep` |
| [`Papers.arxiv_2111_10665.CentralizedObserver`](Papers/arxiv_2111_10665/CentralizedObserver.lean) | Section III: The Centralized UIO for UAV Networks (``, ``, ``, ``, ``, ``, ``, ``, Eqs. (8)–(13), Propositions 1–2) | `uioPredictStep`, `perfOutput`, `uavObserverLmiMatrix`, `uavPerfLmiMatrix`, `IsUavObserverLmiSolution`, `uavObserverGain`, `uavObserverState`, `inputEstMatrix`, `uioInputEstimate`, `proposition_state_existence`, `proposition_state_gues`, `proposition_state_linf_zero_init`, `proposition_state_linf_asymptotic`, `proposition_input_repaired`, `proposition_input_sharp`, `estimatedAngle`, `abs_cos_estimatedAngle_sub_le`, `estimatedAngle_lipschitz_cos_on_ball`, `beamformer_zero_forcing_of_estimatedAngles`, `beamformer_zero_forcing_of_positions` |
| [`Papers.arxiv_2111_10665.ErrataAndSimulations`](Papers/arxiv_2111_10665/ErrataAndSimulations.lean) | Section IV: Simulation Studies (Eqs. (14)–(15), LMI scenarios, delay cutoffs) & Discrepancy Counterexamples | `literalPaperLmiMatrix`, `lmi_literal_posP_uninhabited`, `proposition_input_unscaled_counterexample`, `zfBeamformer_unconjugated_interference_counterexample`, `circularNominalVelocity`, `circularPerturbationVelocity`, `circularLumpedInput_bounded`, `section4_lmi_scenarios`, `lmi_infeasible_of_large_dt`, `section4_dt_cutoffs_infeasible`, `four_uav_closed_loop_witness` |
| [`Papers.arxiv_2111_10665`](Papers/arxiv_2111_10665/) | Full Paper Umbrella | Re-exports all four paper modules above |

The general discrete-time unknown input observer synthesis and $\ell_\infty$-gain theory underlying Section III is developed in the [`DiscreteObserver`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Dynamics/DiscreteObserver/) leaf modules [`PaperLib.Dynamics.DiscreteObserver.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Nonautonomous/DiscreteObserver/Basic.lean) (`Matrix.leftMoorePenrose`, `Matrix.conjRightMoorePenrose`, `Dynamics.IsObserverLmiSolution`, `Dynamics.observer_lyapunov_step`, `Dynamics.isObserverLmiSolution_feasible`) and [`PaperLib.Dynamics.DiscreteObserver.Stability`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Nonautonomous/DiscreteObserver/Stability.lean) (`Dynamics.observer_gues`, `Dynamics.observer_linf_gain_zero_init`, `Dynamics.observer_limsup_perf_le`, `Dynamics.observer_limsup_input_error_zero_row_le`, and `Dynamics.isObserverLmiSolution_smul_one`).

## Summary of Source Discrepancies

Three formal statement discrepancies in `arXiv:2111.10665v1` are verified with explicit Lean counterexamples and proved repairs in [Formalization Notes](#formalization-notes):

1. **Block $(3,3)$ Sign in Eq. (10) (``)**: Printed as $+\mathbf{P}$ instead of $-\mathbf{P}$, rendering the negated LMI matrix non-positive-semidefinite for every $N \ge 1$ and $\mathbf{P} \succ \mathbf{0}$ (`lmi_literal_posP_uninhabited`).
2. **Missing Pseudoinverse Norm Factor $\|\mathbf{G}^\dagger\|$ in Proposition 2 (``)**: Claims $\limsup_{k\to\infty} \|\hat{\mathbf{W}}_k - \mathbf{W}_k\| \le 3\gamma\gamma_W$ without the factor $\|\mathbf{G}^\dagger\| = \max_i |\Delta T_i|^{-1}$ (`proposition_input_unscaled_counterexample`). Restored in `proposition_input_repaired` (factor $3\|\mathbf{G}^\dagger\|$) and sharpened in `proposition_input_sharp` (tight factor $2\|\mathbf{G}^\dagger\|$).
3. **Conjugation Convention in Baseband Precoding (``, Eq. (7))**: Under the $\mathbf{a}^H(\theta)\mathbf{s}$ inner-product convention of Eq. (1), cancelling inter-UAV interference requires conjugating $\mathbf{F} = \mathbf{A}^*(\mathbf{A}^\top\mathbf{A}^*)^{-1}$ (`zfBeamformer_unconjugated_interference_counterexample`, `zfBeamformer_zero_forcing`).

## Formalization Notes

All entries below refer to the compiled LaTeX source `main.tex` of Mohammadi, Rahmati, and Malik, *Location-aware Beamforming for MIMO-enabled UAV Communications: An Unknown Input Observer Approach* (`arXiv:2111.10665v1`), strictly preceding `\end{document}`.

---

### 1. Block $(3,3)$ Sign Discrepancy in the Synthesis LMI (Section III, Eq. (10), ``)

- **Source Location**: `arXiv:2111.10665v1`, Section III, Eq. (10) (``, `main.tex` lines 307–317).
- **Discrepancy**: Eq. (10) writes the first synthesis linear matrix inequality as
  $$\begin{bmatrix} (\alpha-1)\mathbf{P} & \star & \star \\ \mathbf{0} & -\alpha\mathbf{I}_{2N} & \star \\ \mathbf{P}-\mathbf{Z} & \mathbf{Z}\mathbf{D}-\mathbf{P}\mathbf{B}_T & \mathbf{P} \end{bmatrix} \preceq \mathbf{0}$$
  with $+\mathbf{P}$ in the $(3,3)$ diagonal block while requiring $\mathbf{P} = \mathbf{P}^\top \succ \mathbf{0}$. Because $\mathbf{P}$ is positive definite, testing the negated block matrix on any vector of the form $(0, 0, z)^\top$ with $z \neq 0$ produces $-z^\top \mathbf{P} z < 0$, so the literal inequality has no solution for any $N \ge 1$ and $\mathbf{P} \succ \mathbf{0}$.
- **Formal Counterexample**: [`Papers.arxiv_2111_10665.lmi_literal_posP_uninhabited`](Papers/arxiv_2111_10665/ErrataAndSimulations.lean) proves `¬ (-literalPaperLmiMatrix α ΔT D P Z).PosSemidef` for every $N \ge 1$, every $\alpha \in \mathbb{R}$, every $\Delta T$, $\mathbf{D}$, $\mathbf{Z}$, and every $\mathbf{P} \succ \mathbf{0}$.
- **Repaired Formulation**: Replacing the $(3,3)$ block $+\mathbf{P}$ with $-\mathbf{P}$ yields the standard Schur-complement quadratic Lyapunov dissipation condition (`uavObserverLmiMatrix` and `IsUavObserverLmiSolution` in [`CentralizedObserver.lean`](Papers/arxiv_2111_10665/CentralizedObserver.lean)), verified across all three Section IV designs in [`section4_lmi_scenarios`](Papers/arxiv_2111_10665/ErrataAndSimulations.lean) and proved feasible in general in [`proposition_state_existence`](Papers/arxiv_2111_10665/CentralizedObserver.lean).

---

### 2. Omitted Pseudoinverse Operator Norm Factor in Asymptotic Unknown Input Reconstruction (Section III, Proposition 2, ``)

- **Source Location**: `arXiv:2111.10665v1`, Section III, Proposition 2 (``, `main.tex` lines 365–368).
- **Discrepancy**: Proposition 2 states that when $\mathbf{H} = \mathbf{I}_{2N}$, the unknown input reconstruction error satisfies
  $$\limsup_{k \to \infty} \|\hat{\mathbf{W}}_k - \mathbf{W}_k\| \le 3 \gamma \gamma_W, \qquad \gamma_W := \|\mathbf{W}\|_\infty,$$
  omitting the operator norm $\|\mathbf{G}^\dagger\|$ of the Moore–Penrose pseudoinverse $\mathbf{G}^\dagger = (\mathbf{G}^\top \mathbf{G})^{-1}\mathbf{G}^\top$ of $\mathbf{G} = [\mathbf{B}_T^\top,\, \mathbf{0}_{2N}^\top]^\top$. From Eq. (12) (``),
  $$\hat{\mathbf{W}}_k - \mathbf{W}_k = \mathbf{G}^\dagger \begin{bmatrix} \mathbf{E}_{k+1} - \mathbf{E}_k \\ -\mathbf{E}_k \end{bmatrix} = \mathbf{B}_T^{-1}(\mathbf{E}_{k+1} - \mathbf{E}_k),$$
  so $\|\hat{\mathbf{W}}_k - \mathbf{W}_k\|$ scales with $\|\mathbf{G}^\dagger\| = \max_{1 \le i \le N} |\Delta T_i|^{-1}$. Whenever any sampling interval satisfies $0 < \Delta T_i < 1$ (including $\Delta T = 0.15\text{ s}$ in Section IV, where $\|\mathbf{G}^\dagger\| = 20/3$), the unscaled bound $3\gamma\gamma_W$ can be violated.
- **Formal Counterexample**: [`Papers.arxiv_2111_10665.proposition_input_unscaled_counterexample`](Papers/arxiv_2111_10665/ErrataAndSimulations.lean) constructs a single-UAV ($N = 1$) instance with $\alpha = \frac{1}{2}$, $\Delta T = \frac{3}{20}$, $\mathbf{D} = \frac{1}{2}\mathbf{I}_2$, $\mathbf{P} = \frac{184}{25}\mathbf{I}_2$, $\mathbf{Z} = \frac{4}{5}\mathbf{P}$, $\mu = \frac{25}{184}$ ($\gamma = \frac{5}{\sqrt{184}}$), zero initial states, and $\mathbf{W}_k = (-1)^k e_0$ ($\|\mathbf{W}\|_\infty = 1$), proving that `(P, Z, μ)` solves the synthesis LMIs while
  $$\limsup_{k \to \infty} \|\hat{\mathbf{W}}_k - \mathbf{W}_k\| = \frac{25}{9} > \frac{15}{\sqrt{184}} = 3 \gamma \|\mathbf{W}\|_\infty.$$
- **Repaired Formulation**: [`proposition_input_repaired`](Papers/arxiv_2111_10665/CentralizedObserver.lean) proves the bound $\limsup_{k \to \infty} \|\hat{\mathbf{W}}_k - \mathbf{W}_k\| \le 3 \|\mathbf{G}^\dagger\| \gamma \|\mathbf{W}\|_\infty$, and [`proposition_input_sharp`](Papers/arxiv_2111_10665/CentralizedObserver.lean) establishes the tight bound $2 \|\mathbf{G}^\dagger\| \gamma \|\mathbf{W}\|_\infty$ by exploiting the zero lower block of $\mathbf{G}$.

---

### 3. Complex Conjugation Convention in Baseband Zero-Forcing Beamforming (Section II, Eq. (7), ``)

- **Source Location**: `arXiv:2111.10665v1`, Section II, Eq. (7) (``, `main.tex` lines 268–273) in conjunction with Eq. (1) (``, `main.tex` line 192).
- **Discrepancy**: Eq. (7) defines the baseband transmit beamformer matrix as
  $$\mathbf{F} = \mathbf{A}^*(\hat{\pmb{\theta}}_k)\Big(\mathbf{A}^\top(\hat{\pmb{\theta}}_k)\mathbf{A}^*(\hat{\pmb{\theta}}_k)\Big)^{-1} \in \mathbb{C}^{M_{\mathrm{CE}} \times N}$$
  and states that the transmitted signal is $\mathbf{s} = \mathbf{F}\hat{\mathbf{s}}$. While $\mathbf{A}^\top(\hat{\pmb{\theta}}_k)\mathbf{F} = \mathbf{I}_N$, the received signal model in Eq. (1) pairs the central steering vector via the Hermitian inner product $\mathbf{a}^H(\theta_{i,k})\mathbf{s}_{i,k}$. Taking complex conjugates gives $\mathbf{A}^H(\hat{\pmb{\theta}}_k)\mathbf{F}^* = \mathbf{I}_N$, whereas $\mathbf{A}^H(\hat{\pmb{\theta}}_k)\mathbf{F} = \mathbf{A}^H \mathbf{A}^* (\mathbf{A}^\top \mathbf{A}^*)^{-1}$ does not in general vanish off the diagonal when the steering phase nodes are non-real.
- **Formal Counterexample**: [`Papers.arxiv_2111_10665.zfBeamformer_unconjugated_interference_counterexample`](Papers/arxiv_2111_10665/ErrataAndSimulations.lean) takes $M_{\mathrm{CE}} = 2$, $N = 2$, half-wavelength spacing $d = \lambda / 2$, angles $\hat{\pmb{\theta}} = (0, \pi/6)^\top \in (-\pi/2, \pi/2)^2$, and data vector $\hat{\mathbf{s}} = (1, 0)^\top$ intended solely for the first UAV, proving that transmitting $\mathbf{s}_{\mathrm{lit}} = \mathbf{F}\hat{\mathbf{s}}$ yields nonzero inter-UAV inner product $\langle \mathbf{a}(\hat{\theta}_1), \mathbf{s}_{\mathrm{lit}} \rangle_{\mathbb{C}} = 1 - j \neq 0$ at the second UAV, whereas transmitting $\mathbf{s}_{\mathrm{conj}} = \mathbf{F}^*\hat{\mathbf{s}} = \mathbf{A}(\mathbf{A}^H\mathbf{A})^{-1}\hat{\mathbf{s}}$ yields $\langle \mathbf{a}(\hat{\theta}_1), \mathbf{s}_{\mathrm{conj}} \rangle_{\mathbb{C}} = 0$.
- **Repaired Formulation**: [`zfBeamformer_conj_hermitian_inv`](Papers/arxiv_2111_10665/CommunicationModel.lean) and [`zfBeamformer_zero_forcing`](Papers/arxiv_2111_10665/CommunicationModel.lean) (together with [`beamformer_zero_forcing_of_estimatedAngles`](Papers/arxiv_2111_10665/CentralizedObserver.lean)) formulate zero-forcing interference cancellation using $\mathbf{s} = \mathbf{F}^*\hat{\mathbf{s}}$ (equivalently, $\mathbf{F}_{\mathrm{ZF}} = \mathbf{A}(\mathbf{A}^H\mathbf{A})^{-1}$).

---

### 4. Minor Notational Notes

- **Matrix Dimension of $\mathbf{D}$ in Prose (`arXiv:2111.10665v1`, Section II, `main.tex` line 252)**: In the text immediately following Eq. (6) (``), the feedthrough matrix is printed as $\mathbf{D} \in \mathbb{R}^{N \times 2N}$. Because Eq. (6) reads $\mathbf{Y}_k = \mathbf{I}_{2N}\mathbf{X}_k + \mathbf{D}\mathbf{W}_k$ with $\mathbf{X}_k, \mathbf{W}_k \in \mathbb{R}^{2N}$ (and Section IV sets $\mathbf{D} = 0.5\mathbf{I}_8$ for $N = 4$), $\mathbf{D}$ has dimension $\mathbb{R}^{2N \times 2N}$.
- **Notation Inversion in Figure 3 Caption (`arXiv:2111.10665v1`, Section IV, `main.tex` lines 567 and 680)**: The caption of Figure 3 and its accompanying sentence write $\mu = \sqrt{\gamma} \le 0.25$, inverting the definition $\gamma = \sqrt{\mu}$ used throughout Section III and the rest of Section IV (`main.tex` lines 319, 349, 678, and 693, where $\mu \le 0.25$ corresponds to $\gamma \le 0.5$).
