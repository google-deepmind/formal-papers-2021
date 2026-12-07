# Aitken-Schwarz Heterogeneous Domain Decomposition for EMT-TS Simulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical modeling, spectral analysis, and Aitken-Schwarz domain
decomposition results in *Aitken-Schwarz heterogeneous Domain Decomposition for EMT-TS Simulation*
(`arXiv:2102.02507v1`).

## Source & Attribution

- **Title:** Aitken-Schwarz heterogeneous Domain Decomposition for EMT-TS Simulation
- **Author(s):** Héléna Schourick (published in the preprint as H. Shourick),
  Damien Tromeur-Dervout, and Laurent Chedot
- **Source:** https://arxiv.org/abs/2102.02507 (`arXiv:2102.02507v1`, submitted 2021-02-04;
  published in *Lecture Notes in Computational Science and Engineering*, vol. 145, 2023)
- **Copyright:** Copyright © 2021 Héléna Schourick, Damien Tromeur-Dervout, and Laurent Chedot
  (retained by the authors under the source license)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The source preprint is licensed as-is without warranties, as set
  forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** This directory (`Papers/arxiv_2102_02507/`,
  `Papers/arxiv_2102_02507.lean`, and `README.md`) is an AI-generated Lean 4 formalization adapted
  from the source preprint. Mathematical definitions, statements, and proofs have been translated
  into Lean 4 and formally verified, with three verified source discrepancies documented under
  `## Formalization Notes` below. The original source paper files are not redistributed here. No
  endorsement by the original authors or by arXiv is implied.

## Scope

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero `sorry`s.

- **Formalized:**
  - General matrix algebra for restricted additive Schwarz (RAS), two-subdomain restricted
    multiplicative Schwarz (RMS), pure linear error propagation, exact one-step Aitken acceleration,
    RAS–RMS spectral correspondence, and block lower-bidiagonal multi-step systems
    (`PaperLib.NumericalAnalysis.LinearAlgebra.AitkenSchwarz`).
  - Section 2 (`Modeling.lean`): linear DAE EMT Backward Euler discretization, dynamic-phasor
    harmonic differentiation, realified single-harmonic dynamic-phasor block matrix `H_TS`, its
    exact equivalence with the complex shifted-frequency linear system, and complex spectral
    equivalence for the realified `2n × 2n` RMS error operator
    (`rmsErrorOp_phasorRealBlock_eigenvalue_iff`).
  - Section 3 (`CircuitDefs.lean`, `CircuitDDM.lean`, `CircuitTable1.lean`): the 14-variable RLC
    circuit DAE (Figure 1), global equivalence between the repaired and literal Figure 1 KCL
    systems (`systemMatrix_mulVec_eq_iff_fig1`), non-overlapping and overlap-1 graph partitions
    (Figure 2) with interface completeness, subdomain and global matrix invertibility
    (`isUnit_systemMatrix`), exact closed-form overlap-invariant RMS eigenvalue `λ_RMS(p, s)` and
    rank-1 factorization of `P₂ P₁`, complete nonzero eigenvalue characterizations of `P_RMS` and
    `P_RAS`, unconditional one-step Aitken acceleration whenever `λ_RMS(p, s) ≠ 1`, realified
    `28 × 28` TS conjugate eigenvalue lifting, verified numerical bounds and Aitken well-posedness
    for Table 1 (including divergence and the beneficial time-step increase trend), and formal
    counterexamples for three source discrepancies.
  - Section 4 (`HeterogeneousDDM.lean`): harmonic recombination (`E_{emt}^{TS}`) and discrete
    Fourier extraction (`E_{TS}^{emt}`) transfer operators with exact Nyquist round-trip recovery,
    the `(m + 1)`-block lower-bidiagonal EMT system `ℍ_emt` and coupling `𝔼_emt^{TS}` with
    invertibility and Duhamel terminal expansion, additive and multiplicative heterogeneous Schwarz
    iterations with pure linear error laws and exact Aitken acceleration, and a concrete 2D DAE
    (`Fin 1 ⊕ Fin 1`, `m = 2`) multi-rate witness.
- **Empirical plots:** Time-series numerical simulation trajectories in Figures 3–4 are solver
  plots rather than analytical theorems and are not simulated.

## Module Structure & Paper Correspondence

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2102_02507.*`) |
| --- | --- | --- |
| General RAS/RMS, Aitken acceleration, and block lower-bidiagonal algebra | `PaperLib.NumericalAnalysis.LinearAlgebra.AitkenSchwarz` | `Matrix.aitkenAccel`, `Matrix.aitkenAccel_eq_fixed`, `Matrix.rasStep_fixed`, `Matrix.rmsStep_fixed`, `Matrix.rasErrorOp_eigenvalue_sq_rmsErrorOp`, `Matrix.isUnit_blockLowerBidiag_iff`, `Matrix.blockLowerBidiag_duhamel` |
| Section 2 (EMT & Dynamic Phasor TS modeling, realified spectral lifting) | [`Modeling.lean`](Papers/arxiv_2102_02507/Modeling.lean) | `LinearDae.emtMatrix`, `LinearDae.emtRhsMatrix`, `LinearDae.emtStepEq`, `LinearDae.emtStepEq_iff_block`, `LinearDae.isUnit_emtMatrix_iff`, `LinearDae.phasorSignal`, `LinearDae.hasDerivAt_phasorSignal`, `LinearDae.phasorRealBlock`, `LinearDae.tsTwoHarmonicMatrix`, `LinearDae.phasorRealBlock_mulVec_complexToRealVec`, `LinearDae.det_phasorRealBlock_eq_normSq_det`, `LinearDae.isUnit_phasorRealBlock_iff`, `LinearDae.rmsErrorOp_phasorRealBlock_eigenvalue_iff` |
| Section 3 (RLC circuit DAE definitions, Figure 1–2 partitions & completeness) | [`CircuitDefs.lean`](Papers/arxiv_2102_02507/CircuitDefs.lean) | `RlcCircuit.Params`, `RlcCircuit.paperParams`, `RlcCircuit.paperParamsReal`, `RlcCircuit.paperOmega0`, `RlcCircuit.Var`, `RlcCircuit.massMatrix`, `RlcCircuit.conductanceMatrix`, `RlcCircuit.systemMatrix`, `RlcCircuit.systemMatrix_mulVec_eq_iff_fig1`, `RlcCircuit.omega1Own`, `RlcCircuit.omega2Own`, `RlcCircuit.omega1Ov`, `RlcCircuit.omega2Ov`, `RlcCircuit.ext1NoOv_complete`, `RlcCircuit.ext2NoOv_complete`, `RlcCircuit.ext1Ov_complete`, `RlcCircuit.ext2Ov_complete`, `RlcCircuit.rmsEigenvalue`, `RlcCircuit.rmsEigenvectorOmega2` |
| Section 3 (RLC circuit DDM invertibility, spectrum, & Aitken acceleration) | [`CircuitDDM.lean`](Papers/arxiv_2102_02507/CircuitDDM.lean) | `RlcCircuit.isUnit_subdomain1_noOv`, `RlcCircuit.isUnit_subdomain2_noOv`, `RlcCircuit.isUnit_subdomain1_ov`, `RlcCircuit.isUnit_subdomain2_ov`, `RlcCircuit.isUnit_systemMatrix`, `RlcCircuit.rmsProduct_noOv_eigenvector`, `RlcCircuit.rmsProduct_ov_eigenvector`, `RlcCircuit.rmsProduct_noOv_rank_one`, `RlcCircuit.rmsProduct_ov_rank_one`, `RlcCircuit.rmsErrorOp_noOv_eigenvalue`, `RlcCircuit.rmsErrorOp_ov_eigenvalue`, `RlcCircuit.rmsErrorOp_noOv_eigenvalue_eq`, `RlcCircuit.rmsErrorOp_ov_eigenvalue_eq`, `RlcCircuit.rasErrorOp_noOv_eigenvalue_sq_eq`, `RlcCircuit.rasErrorOp_ov_eigenvalue_sq_eq`, `RlcCircuit.aitkenAccel_rlc_noOv_of_ne_one`, `RlcCircuit.aitkenAccel_rlc_ov_of_ne_one`, `RlcCircuit.aitkenAccel_rms_rlc_noOv`, `RlcCircuit.aitkenAccel_rms_rlc_ov` |
| Section 3 (Table 1 realified TS eigenvalues, bounds, & discrepancy counterexamples) | [`CircuitTable1.lean`](Papers/arxiv_2102_02507/CircuitTable1.lean) | `RlcCircuit.paper_ts_realified_subdomain_isUnit`, `RlcCircuit.paper_ts_realified_rms_noOv_eigenvalues`, `RlcCircuit.paper_ts_realified_rms_ov_eigenvalues`, `RlcCircuit.paper_rms_k0_dt2e4`, `RlcCircuit.paper_rms_k0_dt2e3`, `RlcCircuit.paper_ras_emt_dt2e4_bounds`, `RlcCircuit.paper_rms_k1_dt2e4_bounds`, `RlcCircuit.paper_rms_k1_dt2e3_bounds`, `RlcCircuit.paper_table1_divergent`, `RlcCircuit.paper_step_increase_reduces_modulus`, `RlcCircuit.paper_table1_aitken_well_posed`, `RlcCircuit.coupling_typo_counterexample`, `RlcCircuit.fig1_noOv_subdomain1_singular`, `RlcCircuit.paper_rms_k1_dt2e3_im_ne_0188` |
| Section 4 (Heterogeneous multi-rate EMT–TS DDM) | [`HeterogeneousDDM.lean`](Papers/arxiv_2102_02507/HeterogeneousDDM.lean) | `HetDdm.tsToEmtTransfer`, `HetDdm.tsToEmtTransfer_eq_phasorSignal`, `HetDdm.emtToTsFourierCoeff`, `HetDdm.emtToTsFourierCoeff_tsToEmtTransfer`, `HetDdm.emtBlockMatrix`, `HetDdm.emtBlockSystem_iff_steps`, `HetDdm.emtBlockSystem_terminal_duhamel`, `HetDdm.CoupledSystem`, `HetDdm.CoupledSystem.additiveStep_eq_iff`, `HetDdm.CoupledSystem.aitkenAccel_additive_exact`, `HetDdm.CoupledSystem.multiplicativeStep_eq_iff`, `HetDdm.CoupledSystem.multiplicative_iterate_sub_fixed`, `HetDdm.CoupledSystem.aitkenAccel_multiplicative_exact`, `HetDdm.exists_nondegenerate_coupledSystem` |
| Paper umbrella | [`../arxiv-2102.02507.lean`](Papers/arxiv_2102_02507/) | Re-exports `Modeling`, `CircuitDefs`, `CircuitDDM`, `CircuitTable1`, and `HeterogeneousDDM` |

## Formalization Notes

Three minor discrepancies in the compiled source `DD26_EMTTS_v1.tex` (`arXiv:2102.02507v1`) were
identified during formalization; each is accompanied by an explicit standard-Lean-axioms
counterexample theorem in [`CircuitTable1.lean`](Papers/arxiv_2102_02507/CircuitTable1.lean) and a repaired formulation
under which all downstream claims hold:

1. **External coupling matrix index (`DD26_EMTTS_v1.tex:355`, `arXiv:2102.02507v1`, Section 3):**
   The text prints $E_i = R_{i,e} H R_{i,e}^T$ (the $|E_i| \times |E_i|$ principal submatrix on the
   external index set) instead of the $|W_i| \times |E_i|$ coupling block $R_i H R_{i,e}^T$
   required in $A_i x_i + E_i x_{i,e} = R_i b$.
   - *Counterexample:* `Papers.arxiv_2102_02507.RlcCircuit.coupling_typo_counterexample` exhibits
     a $2 \times 2$ real matrix where $(R_E H R_E^T)_{1,1} = 7 \ne 3 = (R_W H R_E^T)_{0,1}$.
   - *Repaired formulation:* `Matrix.couplingMatrix H W E = indexRestrict W * H * (indexRestrict E)ᵀ`
     in `PaperLib.NumericalAnalysis.LinearAlgebra.AitkenSchwarz`, under which the RAS and RMS
     fixed-point and error-propagation theorems (`Matrix.rasStep_fixed`, `Matrix.rmsStep_fixed`) hold.

2. **Figure 1 KCL row choice and non-overlapping `Ω₁` invertibility (`DD26_EMTTS_v1.tex:347`,
   `arXiv:2102.02507v1`, Figure 1, compiled eq. (17), the 14th equation of Figure 1):**
   Figure 1 lists the six KCL equations at nodes 2–7 (ending with $i_{67} - i_{71} = 0$) and omits
   the node-1 KCL ($i_{71} - i_{12} = 0$). Globally, these two 6-equation KCL sets define the same
   solution set (`Papers.arxiv_2102_02507.RlcCircuit.systemMatrix_mulVec_eq_iff_fig1` in
   [`CircuitDefs.lean`](Papers/arxiv_2102_02507/CircuitDefs.lean)). However, under the Figure 2 non-overlapping partition
   $\Omega_1 = \{v_1, v_2, v_3, v_7, i_{12}, i_{23}, i_{34}, i_{71}\}$, the literal eq. (17) row
   leaves $i_{12}$ unconstrained inside $\Omega_1$, making $A_1 = R_1 H_{\mathrm{fig1}} R_1^T$
   singular for every choice of parameters and frequency $s$.
   - *Counterexample:* `Papers.arxiv_2102_02507.RlcCircuit.fig1_noOv_subdomain1_singular`
     constructs an explicit nonzero kernel vector of $R_1 H_{\mathrm{fig1}} R_1^T$ for arbitrary
     parameters `p` and frequency `s` over any nontrivial commutative ring.
   - *Repaired formulation:* Using the globally equivalent node-1 KCL ($i_{71} - i_{12} = 0$) in
     `Papers.arxiv_2102_02507.RlcCircuit.conductanceMatrix` yields unconditionally invertible
     subdomain matrices (`RlcCircuit.isUnit_subdomain1_noOv`, `RlcCircuit.isUnit_subdomain1_ov`),
     matches all Figure 2 interface sets (`RlcCircuit.ext1NoOv_complete`,
     `RlcCircuit.ext2NoOv_complete`, `RlcCircuit.ext1Ov_complete`, `RlcCircuit.ext2Ov_complete`),
     and reproduces the overlap-invariant closed-form RMS eigenvalue `RlcCircuit.rmsEigenvalue`.

3. **Table 1 imaginary part for `TS k = 1, ΔT = 2 · 10⁻³` (`DD26_EMTTS_v1.tex:755`,
   `arXiv:2102.02507v1`, Section 3, Table 1):**
   Table 1 prints the dominant RMS eigenvalue pair at $s = 500 \pm 100\pi i$ as
   $-1.28888 \pm 0.188i$, whereas exact evaluation of the closed-form eigenvalue
   $\lambda_{\mathrm{RMS}}(s) = -(C_2/C_1 + C_2(Z_s + R_1 + R_2)s + C_2(L_1 + L_2)s^2)$ for the
   Figure 1 parameters yields $-1.2888255\ldots \mp 0.4882035\ldots i$ (a transcription slip
   `0.188` for `0.488`, together with a last-digit slip `-1.28888` for `-1.28883`). The paper's
   qualitative conclusions—divergence ($|\lambda| > 1$) and strict modulus reduction when
   increasing $\Delta T$ from $2 \cdot 10^{-4}$ to $2 \cdot 10^{-3}$—remain true.
   - *Counterexample & sharp bounds:*
     `Papers.arxiv_2102_02507.RlcCircuit.paper_rms_k1_dt2e3_im_ne_0188` proves
     $|\mathrm{Im}(\lambda_{\mathrm{RMS}}(500 + 100\pi i)) - (-0.188)| > 0.3$ and
     $|\mathrm{Im}(\lambda_{\mathrm{RMS}}(500 + 100\pi i)) - 0.188| > 0.6$;
     `Papers.arxiv_2102_02507.RlcCircuit.paper_rms_k1_dt2e3_bounds` proves
     $\mathrm{Re}(\lambda_{\mathrm{RMS}}) \in (-1.2889, -1.2888)$ and
     $\mathrm{Im}(\lambda_{\mathrm{RMS}}) \in (-0.4883, -0.4881)$;
     `Papers.arxiv_2102_02507.RlcCircuit.paper_ts_realified_rms_noOv_eigenvalues` and
     `paper_ts_realified_rms_ov_eigenvalues` lift the conjugate pair to the realified $28 \times 28$
     TS RMS operator; and `RlcCircuit.paper_table1_divergent` and
     `RlcCircuit.paper_step_increase_reduces_modulus` verify the qualitative conclusions.

4. **Minor notational typos (non-substantive):**
   - Section 2 (`DD26_EMTTS_v1.tex:152`): line 132 introduces two harmonics $k = a$ and $k = b$,
     while the displayed two-harmonic block matrix $\mathbf{H}_{TS}$ writes $c$ in place of $b$.
     (`LinearDae.tsTwoHarmonicMatrix` in [`Modeling.lean`](Papers/arxiv_2102_02507/Modeling.lean) is parameterized by
     arbitrary harmonic indices `a b : ℤ`.)
   - Section 4 (`DD26_EMTTS_v1.tex:796`): the TS previous-step projection block is printed as
     $\Theta_{\mathrm{emt}}$ instead of $\Theta_{\mathrm{TS}}$ (corrected at line 850).
   - Section 4 (`DD26_EMTTS_v1.tex:841`): the terminal micro-step timestamps in $\mathbb{W}_{TS}^{N+1}$
     are printed as $t^{p-1}, t^p$ where the micro-step count is $m$ (matching
     $w_{\mathrm{emt}}^{m-1}, w_{\mathrm{emt}}^m$ at line 831).

## Building

```bash
lake build
```
