# Quantum Description of Angles in the Plane (`arXiv:2111.11501v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roberto Beneduci, Emmanuel Frion, and Jean-Pierre Gazeau, *Quantum Description of Angles in the Plane* (`arXiv:2111.11501v2`, *Acta Polytechnica* 62(1):8–15, 2022).

All mathematical definitions, operator identities, and theorems compiled in `POVM_Acta_RB_EF_JPG_3.tex` (`arXiv:2111.11501v2`) are proved inside `namespace Papers.arxiv_2111_11501` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no extra axioms, and no unproved conjectures. One repairable coefficient swap in Eq. (54) (and the accompanying tensor-product expansion in Eq. (55), Section 4.3 of `POVM_Acta_RB_EF_JPG_3.tex`) is formally shown not to hold as stated via counterexample (`paper_entangstates_counterexample`) and replaced by its exact identity (`tensorToC2_symm_spinHalfCoherent`); see [Formalization Notes](#formalization-notes).

## Formalization Notes

Source paper: Roberto Beneduci, Emmanuel Frion, Jean-Pierre Gazeau, *Quantum Description of Angles in the Plane*, `arXiv:2111.11501v2` (published in *Acta Polytechnica* 62(1):8–15, 2022, DOI `10.14311/AP.2022.62.0008`).

### 1. Tensor-Product Expansion of Spin-1/2 Coherent States (Section 4.3, Eqs. (54)–(55))

### Description of the Discrepancy

In Section 4.3 (`POVM_Acta_RB_EF_JPG_3.tex`, `arXiv:2111.11501v2`), Eqs. (54)–(55) represent the spin-$1/2$ coherent state
$$|\theta, \phi\rangle = \cos\frac{\theta}{2} |\uparrow\rangle + \sin\frac{\theta}{2} e^{\mathrm{i}\phi} |\downarrow\rangle \in \mathbb{C}^2$$
under the $\mathbb{R}$-linear isometric isomorphism $\mathbb{R}^2_A \otimes \mathbb{R}^2_B \cong \mathbb{R}^4 \cong \mathbb{C}^2$ defined in Eqs. (42)–(43) as:
$$|\theta, \phi\rangle = \cos\frac{\theta}{2}\, |0\rangle_A \otimes |0\rangle_B - \sin\frac{\theta}{2} \cos\phi\, \left|\frac{\pi}{2}\right\rangle_A \otimes \left|\frac{\pi}{2}\right\rangle_B + \sin\frac{\theta}{2} \sin\phi\, |0\rangle_A \otimes \left|\frac{\pi}{2}\right\rangle_B + 0\, \left|\frac{\pi}{2}\right\rangle_A \otimes |0\rangle_B.$$

However, the basis correspondence fixed earlier in Eq. (43) (Section 4.3) identifies
- $|0\rangle \otimes |0\rangle = \mathbf{e}_1$,
- $\left|\frac{\pi}{2}\right\rangle \otimes \left|\frac{\pi}{2}\right\rangle = -\mathbf{e}_2$,
- $|0\rangle \otimes \left|\frac{\pi}{2}\right\rangle = \mathrm{i}\mathbf{e}_1$ (contributing the imaginary part of the first $\mathbb{C}^2$ component),
- $\left|\frac{\pi}{2}\right\rangle \otimes |0\rangle = \mathrm{i}\mathbf{e}_2$ (contributing the imaginary part of the second $\mathbb{C}^2$ component).

Since the second $\mathbb{C}^2$ component of $|\theta, \phi\rangle$ is $\sin\frac{\theta}{2} e^{\mathrm{i}\phi} = \sin\frac{\theta}{2}\cos\phi + \mathrm{i}\sin\frac{\theta}{2}\sin\phi$, the coefficient $\sin\frac{\theta}{2}\sin\phi$ multiplies $\mathrm{i}\mathbf{e}_2 = \left|\frac{\pi}{2}\right\rangle_A \otimes |0\rangle_B$ rather than $\mathrm{i}\mathbf{e}_1 = |0\rangle_A \otimes \left|\frac{\pi}{2}\right\rangle_B$. Equivalently, the third and fourth basis coefficients are swapped in both the $4$-vector display (Eq. (54)) and the tensor-product expansion (Eq. (55)).

### Counterexample, Adjusted formulation, and Formalization

This discrepancy is repairable (Case 1) without affecting downstream results:

- **Counterexample**: `Papers.arxiv_2111_11501.paper_entangstates_counterexample` (`Papers/arxiv_2111_11501/CoherentStatesAndHemisphere.lean`) evaluates the literal expression from Eq. (55) at $\theta = \pi / 2, \phi = \pi / 2$ under standard Lean axioms and proves both that it differs from `tensorToC2.symm (spinHalfCoherent (π / 2) (π / 2))` and that its image under `tensorToC2` differs from `spinHalfCoherent (π / 2) (π / 2)`.
- **Formalization**: `Papers.arxiv_2111_11501.tensorToC2_symm_spinHalfCoherent` (`Papers/arxiv_2111_11501/CoherentStatesAndHemisphere.lean`) proves the exact expansion
  $$\text{tensorToC2.symm} (|\theta, \phi\rangle) = \cos\frac{\theta}{2}\, |0\rangle \otimes |0\rangle - \sin\frac{\theta}{2}\cos\phi\, \left|\frac{\pi}{2}\right\rangle \otimes \left|\frac{\pi}{2}\right\rangle + \sin\frac{\theta}{2}\sin\phi\, \left|\frac{\pi}{2}\right\rangle \otimes |0\rangle.$$
- **Downstream results preserved**: All downstream results in Section 4.3 (`tensorToC2_symm_spinHalfCoherent_entangled_iff`, `coherentToHemi`, `coherentToHemi_mem_upperHemisphere`, `coherentToHemi_surjOn_upperHemisphere`, `upperHemisphereToQuot`, `coherentToHemi_equator_add_pi`) are formally proved using the repaired correspondence, and the three coordinate inner products (`coherentToHemi_zero_eq_inner`, `coherentToHemi_one_eq_inner`, `coherentToHemi_two_eq_inner`) pair with the $\mathbf{e}_1$, $-\mathbf{e}_2$, and $\mathrm{i}\mathbf{e}_2$ tensor basis vectors respectively.

## Source & Attribution

- **Title**: *Quantum Description of Angles in the Plane*
- **Author(s)**: Roberto Beneduci, Emmanuel Frion, Jean-Pierre Gazeau
- **Copyright**: Copyright © 2021 Roberto Beneduci, Emmanuel Frion, Jean-Pierre Gazeau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11501 (`arXiv:2111.11501v2`); DOI: https://doi.org/10.14311/AP.2022.62.0008; *Acta Polytechnica* 62(1):8–15, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv_2111_11501.lean](Papers/arxiv_2111_11501/): Root export module re-exporting the fifteen formalization modules below.
- [QuantumAnglesDefs.lean](Papers/arxiv_2111_11501/QuantumAnglesDefs.lean): Section 3.1 (and `τ₂` rotational action from Section 3.3) — pure planar states `pureKet`, rank-one projectors `pureProj`, Pauli matrices `sigma1`, `sigma3`, `sigma2C`, `tau2`, planar rotations `rot2D`, directional observables `sigmaAngle` with `{±1}` eigenvalues, and mixed density matrices `mixedState`.
- [HalfDiskCorrespondence.lean](Papers/arxiv_2111_11501/HalfDiskCorrespondence.lean): Section 3.1 — upper half-disk `UpperHalfDisk`, surjectivity `exists_mixedState_eq_of_isDensityMatrix`, polar injectivity `mixedState_injOn`, and the explicit half-disk bijection `upperHalfDiskEquivDensityMatrix` onto real `2 × 2` density matrices.
- [POVMsAndHolevo.lean](Papers/arxiv_2111_11501/POVMsAndHolevo.lean): Section 2.1 — normalized WOT-countably-additive POVMs `IsNormalizedPOVM` and PVMs `IsPVM`, trace-class density operators `IsDensityOperator`, convex state space `S(H)`, the Holevo probability measure `holevoMeasure`, injectivity `holevoMeasure_injective`, and matrix POVM/affine-state predicates (`IsMatrixPOVM`, `IsAffineStateMeasure`).
- [MatrixHolevo.lean](Papers/arxiv_2111_11501/MatrixHolevo.lean): Section 2.1 — full finite-dimensional Holevo bijection `holevoEquiv` between matrix POVMs (`IsMatrixPOVM`) and affine maps into probability measures (`IsAffineStateMeasure`), with non-vacuity witness `exists_isMatrixPOVM_and_affineStateMeasure_witness`.
- [OperatorHolevoForm.lean](Papers/arxiv_2111_11501/OperatorHolevoForm.lean): Section 2.1 — affine Hilbert-space state measures `IsAffineOpStateMeasure`, rank-one states `rankOneState`, quadratic form `qOp`, sesquilinear reconstruction and Riesz–Fréchet normalized POVM `holevoOp`, and symmetric uniqueness `eq_of_isSymmetric_re_inner_eq`.
- [OperatorHolevo.lean](Papers/arxiv_2111_11501/OperatorHolevo.lean): Section 2.1 — full general Hilbert-space Holevo bijection `holevoOperatorEquiv` (`IsNormalizedPOVM` ↔ `IsAffineOpStateMeasure` on trace-class density operators `S(H)`) via spectral decomposition and finite-rank convex approximation, with joint witness `exists_holevoOperatorEquiv_witness`.
- [IntegralQuantization.lean](Papers/arxiv_2111_11501/IntegralQuantization.lean): Section 2.2 — general integral quantization `integralQuantOp`, `L∞` boundedness `integralQuantLp`, unity/reality/positivity axioms, unitary group covariance `integralQuantOp_covariance`, induced POVMs `integralQuantPOVM`, finite-dimensional matrix integral quantization `integralQuantMatrix`, and the Section 2.2 expectation identities `integral_holevoMeasure_integralQuantPOVM` and `integralQuantMatrix_holevoEquiv` (`A_f = ∫ f dF`).
- [CircleMeasure.lean](Papers/arxiv_2111_11501/CircleMeasure.lean): Section 3.2 prerequisites — normalized circle measure `dφ/π` on `[0, 2π)` (`circleMeasure`), Haar-measure comparison on `AddCircle (2π)`, trigonometric orthogonality on `[0, 2π)`, and continuous-function embeddings into `L²` and `L∞`.
- [CircleQuantization.lean](Papers/arxiv_2111_11501/CircleQuantization.lean): Section 3.2 — circle quantization `circleQuant` with `ρ_{r, φ + φ₀}`, resolution of the identity (`circleQuant_one`), Pauli formula (`circleQuant_eq_pauli`), `SO(2)` covariance, induced circle POVM `circleQuantPOVM`, the 3-dimensional subspace `V₃` and commutator `[A_{e₁}, A_{e₂}] = -(r²/2) τ₂`, and the continuous convex superposition formula `mixedState_eq_circleQuant` (`r ≥ 2s`).
- [ToeplitzNaimark.lean](Papers/arxiv_2111_11501/ToeplitzNaimark.lean): Section 3.2 — pure-state (`r = 1`) isometric Toeplitz–Naimark realization `naimarkPureIso`, mixed-state doubled-space (`L² ⊕₂ L²`) realization `naimarkMixedIso` for `0 ≤ r ≤ 1`, and explicit PVM dilation `naimarkMixedIso_pvm_dilation`.
- [CircleNaimarkV3.lean](Papers/arxiv_2111_11501/CircleNaimarkV3.lean): Section 3.2 — single-space `L²(S¹, dφ/π)` isometric realization `naimarkSingleV3Iso` on `V₃` using harmonics `1` and `5`, complex `OperatorDilation.PosOpValMeasure` Naimark dilation `circleQuantPosOpValMeasure_naimark_dilation`, and joint non-vacuity witness `exists_integralQuant_witness`.
- [LinearPolarization.lean](Papers/arxiv_2111_11501/LinearPolarization.lean): Section 3.3 — Stokes matrix `stokesMatrix` and its density-matrix criterion `r² + A² ≤ 1`, matrix exponentials `exp(θ τ₂) = R(θ)` and `exp(θ τ₂ ⊗ P)`, interaction Hamiltonian `polHamiltonian`, orthogonal evolution `polEvolution` and Dirac-sequence limit (`tendsto_integral_mul_diracSeq`), four-term evolved composite state, and Malus's laws (`malus_parallel`, `malus_perp`, `malus_parallel_pure`, `malus_perp_pure`).
- [BellInequality.lean](Papers/arxiv_2111_11501/BellInequality.lean): Sections 4.1–4.2 — canonical orthonormal tensor basis `canonicalTensorBasis`, the four maximally entangled Bell states `bellPhiPlus`, `bellPhiMinus`, `bellPsiPlus`, `bellPsiMinus` (`bellBasis`), singlet correlation `inner_bellPsiMinus_sigmaAngle`, local hidden-variable expectation `hvExpectation`, baby Bell inequality `baby_bell_inequality`, trigonometric consequence `bell_trig_ineq_of_singlet`, explicit violation `bell_inequality_violated`, and no-go theorem `no_local_hidden_variable_model_for_singlet`.
- [IsomorphismsAndCatStates.lean](Papers/arxiv_2111_11501/IsomorphismsAndCatStates.lean): Section 4 — isomorphism chain `ℝ² ⊗ ℝ² ≃ ℝ² × ℝ² ≃ ℝ² ⊕ ℝ² ≃ ℂ²` (`tensorToProdL2`, `tensorToProd`, `tensorToDirectSum`, `tensorToC2`), Bell-basis transformation matrix `bellTransformMatrix`, and flip and beam-splitter cat operators (`flipOp`, `catOp`).
- [CoherentStatesAndHemisphere.lean](Papers/arxiv_2111_11501/CoherentStatesAndHemisphere.lean): Section 4.3 — spin-1/2 coherent states `spinHalfCoherent` and `SU(2) → SO(3)` (`coherentSU2`, `toSO3_coherentSU2_mulVec_northPole`), quaternionic polar isomorphism `posRealProdSU2EquivQuat` (`tensorToQuat`), repaired coherent-state expansion in `ℝ² ⊗ ℝ²` (`tensorToC2_symm_spinHalfCoherent`, refuting Eq. (54) via `paper_entangstates_counterexample`), upper hemisphere correspondence `UpperHemisphere`/`coherentToHemi`, and antipodal quotient `S² / ℤ₂` (`upperHemisphereToQuot`).
- [Formalization Notes](#formalization-notes): Counterexample and repair documentation for Eqs. (54)–(55).

## Formalization Context

- **Truthful mathematical scope**: All compiled definitions, algebraic/analytic identities, and physical theorems in Sections 2–5 of `arXiv:2111.11501v2` (`POVM_Acta_RB_EF_JPG_3.tex`, excluding commented-out draft passages) are formalized under standard Lean axioms. The qualitative prose of Sections 1 and 5 has no standalone theorem statements beyond the mathematical formulas formalized in Sections 2–4; geometric diagrams (Figure 1 and Figure 2) have their mathematical content formalized via `pureKet`/`pureProj` and `UpperHemisphere`/`coherentToHemi`/`upperHemisphereToQuot`.
- **Formalization note (Section 4.3, Eqs. (54)–(55) of `POVM_Acta_RB_EF_JPG_3.tex`)**: The manuscript swaps the third and fourth tensor-basis coefficients (`|0⟩ ⊗ |π/2⟩` and `|π/2⟩ ⊗ |0⟩`) relative to the basis identification fixed in Eq. (43) and Eq. (50). `paper_entangstates_counterexample` exhibits the discrepancy at `θ = π/2, φ = π/2`, and `tensorToC2_symm_spinHalfCoherent` supplies the exact expansion used throughout the remaining Section 4.3 theorems. See [Formalization Notes](#formalization-notes).
