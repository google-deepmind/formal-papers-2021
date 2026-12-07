# Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Białończyk, Fernando Javier Gómez-Ruiz, and Adolfo del Campo,
*Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature:
Exact Results*, New J. Phys. **23**, 093033 (2021) (`arXiv:2105.05055v2`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional
axioms.

## Formalization Notes

The items below record concrete discrepancies observed between literal expressions printed in the
compiled source `NJP_Suscep_Accepted.tex` (`arXiv:2105.05055v2`, published as New J. Phys. **23**,
093033 (2021)) and the mathematically exact formulas required by the paper's derivations. Every
entry links to compiling counterexamples and repaired proofs on canonical carriers inside
`Papers/arxiv_2105_05055/`.

### 1. Real-Space Jordan–Wigner Boundary Pairing Term (Section 2, ``, line 133)

- **Printed formula**: The boundary contribution to the real-space fermionic Hamiltonian in
  `` (line 133) is written as
  $$+P\bigl[c_N^\dagger c_1 + c_1^\dagger c_N + \gamma(c_N c_1 + c_1 c_N)\bigr].$$
- **Note**: Because the canonical anticommutation relations give $\{c_N, c_1\} = 0$, the
  printed pairing term $\gamma(c_N c_1 + c_1 c_N)$ vanishes identically whenever $N \ge 2$ and
  fails to be Hermitian. Computing the Jordan–Wigner transformation directly from
  $-\frac{1+\gamma}{2}\sigma_N^x\sigma_1^x - \frac{1-\gamma}{2}\sigma_N^y\sigma_1^y$ produces
  $$+P\bigl[c_N^\dagger c_1 + c_1^\dagger c_N + \gamma(c_N^\dagger c_1^\dagger + c_1 c_N)\bigr].$$
- **Formalized counterexample and repair (`JordanWigner.lean`)**: `jwRealSpaceLiteral` encodes
  the literal expression from line 133, `jwRealSpaceLiteral_ne_xySpinHamiltonian` exhibits its
  disagreement with `xySpinHamiltonian` at $N = 2, \gamma = 1, g = 0$, and
  `xySpinHamiltonian_eq_jwFermion` establishes the exact Jordan–Wigner identity with the
  Hermitian boundary pairing term.

### 2. Non-Hermitian Momentum-Space Pairing Term (Section 2, ``, lines 148 and 180)

- **Printed formula**: Both the general momentum-space Hamiltonian (line 148) and the
  negative-parity sector Hamiltonian $H^-(\gamma, g)$ (line 180) print the pairing term as
  $(c_k^\dagger c_{-k}^\dagger + c_k c_{-k})\,\gamma\sin k$.
- **Note**: Since $(c_k^\dagger c_{-k}^\dagger)^\dagger = c_{-k} c_k = -c_k c_{-k}$ from
  $\{c_k, c_{-k}\} = 0$, the literal combination $c_k^\dagger c_{-k}^\dagger + c_k c_{-k}$ is not
  self-adjoint whenever $\gamma \sin k \neq 0$. The Hermitian Fourier transform of the real-space
  pairing interaction is $c_k^\dagger c_{-k}^\dagger + c_{-k} c_k$.
- **Formalized counterexample and repair (`SectorHamiltonians.lean`)**: `literalMomentumPairing`
  and `posFermionHamiltonianLiteral` encode the literal operator,
  `not_isHermitian_literalMomentumPairing` and `not_isHermitian_posFermionHamiltonianLiteral`
  disprove Hermiticity (with `posFermionHamiltonianLiteral_ne_posFermionHamiltonian` at
  $m = 1, \gamma = 1, g = 0$), and `posSector_realSpace_eq_posFermionHamiltonian` /
  `negSector_realSpace_eq_negFermionHamiltonian` prove the exact sector identities.

### 3. Critical Scaling and Ratio of the Positive-Parity Dynamical Gap (Section 2, lines 210–218)

- **Printed formula**: Line 212 defines the positive-parity dynamical gap by the single-quasiparticle
  dispersion $\mathrm{gap}(g) = \sqrt{g^2 - 2g\cos(\pi/N) + 1} = \epsilon_{\pi/N}(1, g)$, and
  lines 216–218 state $\mathrm{gap}(g = 1) \approx 4\pi/N$ and that this gap is approximately
  eight times larger than $\Delta(1) \approx \pi/(2N)$.
- **Note**: For the single-mode function $\mathrm{gap}(g)$ of line 212 at $g = 1$,
  $\epsilon_{\pi/N}(1, 1) = 2\sin(\pi/(2N)) < \pi/N < 4\pi/N$, so $(2m)\,\mathrm{gap}(1) \to \pi$
  and $\mathrm{gap}(1)/\Delta(1) < 2$ with limit $2$ rather than $8$. Within the positive-parity
  subspace of $H^+(1, g) = \sum_{k \in \mathbf{k}^+} 2\epsilon_k(\gamma_k^\dagger \gamma_k +
  \gamma_{-k}^\dagger \gamma_{-k} - 1)$, fermion-parity preservation requires creating a pair of
  quasiparticles $\gamma_{\pi/N}^\dagger \gamma_{-\pi/N}^\dagger$, giving actual physical
  excitation energy $E_1^+(g) - E_0^+(g) = 4\epsilon_{\pi/N}(1, g) = 4\,\mathrm{gap}(g)$, which
  indeed satisfies $(2m)(E_1^+(1) - E_0^+(1)) \to 4\pi$ and ratio $8$.
- **Formalized counterexamples and repair (`IsingGap.lean`)**: `isingDynamicalGap` captures line
  212, with `isingDynamicalGap_lt_pi_div`, `isingDynamicalGap_lt_four_pi_div`,
  `isingDynamicalGap_div_isingSymmetryGap_one_lt_two`, `tendsto_two_mul_mul_isingDynamicalGap_one`,
  and `tendsto_isingDynamicalGap_div_isingSymmetryGap_one` proving the literal asymptotics ($4\times$
  smaller than stated). `isingPosExcitationGap` and `isingPosFirstExcitedVec` formalize the
  parity-preserving two-quasiparticle excitation, with
  `xyPosSectorHamiltonian_mulVec_isingPosFirstExcitedVec`,
  `tendsto_two_mul_mul_isingPosExcitationGap_one`, and
  `tendsto_isingPosExcitationGap_div_isingSymmetryGap_one` confirming the $4\pi/N$ asymptotic and
  ratio $8$.

### 4. Tensor Product vs. Kronecker Sum in Proposition 2 (Section 3, ``, lines 273–282)

- **Printed formula**: Lines 277 and 280 write
  $$\exp \mathcal{P}\Bigl(\bigotimes_{i=1}^n O_{k_i}\Bigr) =
  \mathcal{P}\Bigl(\bigotimes_{i=1}^n \exp O_{k_i}\Bigr), \qquad
  \exp \mathcal{N}\Bigl(\bigotimes_{i=1}^n O_{k_i}\Bigr) =
  \mathcal{N}\Bigl(\bigotimes_{i=1}^n \exp O_{k_i}\Bigr).$$
- **Note**: With the tensor product $\bigotimes_{i=1}^n O_{k_i}$ inside $\exp(\cdot)$, the
  equation fails even for $n = 1$ (since $\mathcal{P}(O_{k_1})$ vanishes on $\mathcal{H}_{k_1}^{(n)}$
  where $\exp(0) = I \neq 0$) and also after left-multiplying by $\mathcal{P}$ for $n \ge 2$
  (because eigenvalues of tensor products multiply rather than add). As used in Example 1
  (``), the generator inside $\exp(\cdot)$ is the multi-factor
  Kronecker sum $\sum_{i=1}^n I \otimes \cdots \otimes O_{k_i} \otimes \cdots \otimes I$.
- **Formalized counterexamples and repair (`ParityTensorCalculus.lean`)**:
  `exp_posParityTensor_ne_posParityTensor_exp` and
  `posParityProj_mul_exp_posParityTensor_ne_posParityTensor_exp` refute the literal tensor-product
  exponent identities, while `posParityProj_mul_exp_multiKroneckerSum` and
  `negParityProj_mul_exp_multiKroneckerSum` prove the repaired Kronecker-sum laws.

### 5. Transposed Exponent Signs in $\tilde\rho_\pi$ (Section 3, Example 1, lines 354–360)

- **Printed formula**: After defining $H_\pi(g) = \mathrm{diag}(-1 - g, 1 + g)$ (lines 321–326),
  lines 354–359 print $\tilde\rho_\pi = \mathrm{diag}(\exp[-\beta(g+1)], \exp[\beta(g+1)])$.
- **Note**: Evaluating $\exp(-\beta H_\pi(g))$ reverses both signs to
  $\mathrm{diag}(\exp[\beta(g+1)], \exp[-\beta(g+1)])$ whenever $\beta(g + 1) \neq 0$. Moreover,
  swapping the even-parity $(1,1)$ and odd-parity $(2,2)$ entries reverses the sign of
  $\mathrm{Tr}\,\tilde\rho_\pi^{(p)} - \mathrm{Tr}\,\tilde\rho_\pi^{(n)}$ in Proposition 3,
  which must equal $+2\sinh(\beta(g+1))$ (with $\tilde\rho_\pi = \exp(-\beta H_\pi)$) to yield
  the minus sign on the negative boundary term in ``.
- **Formalized counterexample and repair (`XYGibbsState.lean`)**: `xyBoundaryGibbsPiLiteral`
  models lines 354–359, `xyBoundaryGibbsPiLiteral_ne_exp` and
  `xyBoundaryGibbsPiLiteral_one_one_ne_exp` exhibit the discrepancy, and `exp_xyBoundaryHamiltonianPi`
  with `trace_xyNegSectorUnnormGibbs` recovers ``.

### 6. Missing Square Root on $\det$ in the General $2 \times 2$ Fidelity Formula (Section 4, ``, line 445)

- **Printed formula**: Line 445 prints
  $$\mathrm{Tr}\Bigl(\sqrt{\sqrt{\tilde\rho_k^{(p)}}\tilde\sigma_k^{(p)}\sqrt{\tilde\rho_k^{(p)}}}\Bigr)
  = \bigl[\mathrm{Tr}(\tilde\rho_k^{(p)}\tilde\sigma_k^{(p)}) + 2\,\mathrm{det}(\tilde\rho_k^{(p)}\tilde\sigma_k^{(p)})\bigr]^{1/2}.$$
- **Note**: For general positive semidefinite $2 \times 2$ matrices $A, B$, the qubit Uhlmann
  fidelity identity reads $[\mathrm{Tr}(AB) + 2\sqrt{\det(AB)}]^{1/2}$; dropping the inner square
  root fails whenever $\det(AB) \notin \{0, 1\}$, e.g., for $A = B = 2I_2$. On the unimodular mode
  Gibbs blocks $\tilde\rho_k^{(p)}, \tilde\sigma_k^{(p)}$ of traceless $2 \times 2$ generators,
  $\det(\tilde\rho_k^{(p)}\tilde\sigma_k^{(p)}) = 1$, where $\sqrt{\det} = \det = 1$.
- **Formalized counterexample and repair (`UhlmannFidelity.lean`)**: `uhlmannFidelity_fin_two`
  proves the general formula, `uhlmannFidelity_fin_two_ne_literal_of_two_smul_one` disproves the
  omitted square root at $A = B = 2I_2$, and `uhlmannFidelity_fin_two_of_det_eq_one` /
  `uhlmannFidelity_fin_two_eq_sqrt_re_trace_add_two` verify the specialization to $\det = 1$.

### 7. Halved Hyperbolic Arguments in $u_k(\rho \mid \sigma)$ and $v_k(\rho \mid \sigma)$ (Section 4, ``, lines 449–450)

- **Printed formula**: Lines 449–450 define
  $$u_k(\rho \mid \sigma) = 2\cosh\!\left(\frac{\beta^\rho \epsilon_k^\rho + \beta^\sigma \epsilon_k^\sigma}{2}\right)\cos\!\left(\frac{\vartheta_k^\rho - \vartheta_k^\sigma}{2}\right), \quad
  v_k(\rho \mid \sigma) = 2\cosh\!\left(\frac{\beta^\rho \epsilon_k^\rho - \beta^\sigma \epsilon_k^\sigma}{2}\right)\sin\!\left(\frac{\vartheta_k^\rho - \vartheta_k^\sigma}{2}\right).$$
- **Note**: Because $\tilde\rho_k^{(p)}$ and $\tilde\sigma_k^{(p)}$ in lines 425–441 carry
  the factor $2$ from $H_k$ (exponentials with $-2\beta^\rho$ and $-2\beta^\sigma$), the identity
  $1 + \cosh(2a \pm 2b) = 2\cosh^2(a \pm b)$ yields hyperbolic arguments
  $\beta^\rho \epsilon_k^\rho \pm \beta^\sigma \epsilon_k^\sigma$ without division by $2$. Using
  the literal halved arguments in ``–`` fails
  unit self-fidelity even on the two-spin Ising chain at $\beta = \gamma = g = 1$.
- **Formalized counterexamples and repair (`ModeThermalFidelity.lean`, `ThermalFidelity.lean`)**:
  `modeFidelityULiteral` / `modeFidelityVLiteral` and `xyFidelityLiteral` capture lines 449–450,
  `modeFidelityLiteral_sq_ne_uhlmannFidelity_sq`, `xyFidelityLiteral_one_lt_one`, and
  `xyFidelityLiteral_one_ne_uhlmannFidelity` provide single-mode and many-body counterexamples,
  and `uhlmannFidelity_xyGibbsDensity` (`ThermalFidelity.lean`) together with
  `uhlmannFidelity_gibbsDensity_xySpinHamiltonian` (`SectorDiagonalization.lean`) prove exact
  agreement with the operator-theoretic Uhlmann fidelity using the repaired `modeFidelityU`/`V`
  and `xyModeU`/`V`.

### 8. Exponent Signs in the TLA Thermal Fidelity Formula (Section 5.2, line 664)

- **Printed formula**: Line 664 writes
  $$F_{\mathrm{TLA}}(\beta, g \mid \beta + \delta, g) =
  \frac{1 + e^{(-\beta + \delta/2)\Delta(g)}}{\sqrt{1 + e^{-\beta\Delta(g)}}\sqrt{1 + e^{(\beta + \delta)\Delta(g)}}}.$$
- **Note**: Factoring $e^{-(\beta + \delta/2)E_0^+(g)}$ from numerator and denominator of
  $Z_{\mathrm{TLA}}(\beta + \delta/2, g)/\sqrt{Z_{\mathrm{TLA}}(\beta, g)\, Z_{\mathrm{TLA}}(\beta + \delta, g)}$
  gives exponents $-(\beta + \delta/2)\Delta(g)$ in the numerator and $-(\beta + \delta)\Delta(g)$
  in the second denominator square root. Evaluating line 664 literally at $\delta = 0$ yields
  $e^{-\beta\Delta(g)/2} \neq 1$ whenever $\beta\Delta(g) \neq 0$, whereas the amended formula
  recovers unit self-fidelity and differentiates at $\delta = 0$ to the printed specific heat
  expression in line 669.
- **Formalized counterexamples and repair (`TwoLevelSpecificHeat.lean`)**:
  `tlaThermalFidelityLiteral` encodes line 664, `tlaThermalFidelityLiteral_zero`,
  `tlaThermalFidelityLiteral_ne_one`, `tlaThermalFidelityLiteral_ne_partitionThermalFidelity`, and
  `tlaThermalFidelityLiteral_ne_uhlmannFidelity_isingTLAGibbsDensity` provide counterexamples, and
  `tlaThermalFidelity_eq_repaired`, `uhlmannFidelity_isingTLAGibbsDensity_same_field_repaired`, and
  `isingTLASpecificHeat_eq` establish the amended formula and line 669.

## Source & Attribution

- **Title**: *Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature: Exact Results*
- **Author(s)**: Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo
- **Copyright**: Copyright © 2021 Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05055 (`arXiv:2105.05055v2`); DOI: https://doi.org/10.1088/1367-2630/ac23f0; New J. Phys. 23, 093033 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized directly from compiled `NJP_Suscep_Accepted.tex` in
  `arXiv:2105.05055v2` (matching the published version in New J. Phys. **23**, 093033).
- **Canonical carriers**: Quantum Gibbs states and density matrices use `Matrix.gibbsDensity` and
  `Matrix.IsDensityMatrix` (`PaperLib.InformationTheory.QuantumEntropy.Gibbs`); multi-mode
  Kronecker products and sums use `Matrix.piKronecker` and `Matrix.multiKroneckerSum`
  (`PaperLib.InformationTheory.QuantumEntropy.Multipartite`); Pauli spin operators, matrix
  exponentials, functional-calculus square roots, and Taylor jets reuse `TauCeti.pauli`,
  `TauCeti.Analysis.Normed.Algebra.MatrixExponential`, `TauCeti.Analysis.Matrix.Sqrt`,
  `TauCeti.taylorWithinEval_univ_two`, and `TaylorJet` (`PaperLib.Analysis.Calculus.TaylorJet.Basic`).
- **Scope of analytical results vs. numerical plots**: All analytical definitions, derivations,
  Propositions 1–3, Example 1, exact and Positive Parity Approximation (PPA) Uhlmann fidelities and
  susceptibilities, Two-Level Approximation (TLA) rank-2 operator derivations, critical scaling
  laws, specific heat formulas, and the Appendix A fourth-order finite-difference error bound are
  formally proved. Numerical plots generated in Wolfram Mathematica for concrete finite grids
  (Figures 0–5 and small-chain exact diagonalization benchmarks at $N \in \{6, 8, 10, 50, 100\}$)
  are outside the scope of symbolic mathematical proof.
- **Discrepancies documented in `## Formalization Notes`**: Eight typographical or sign/factor discrepancies in
  the compiled text of `arXiv:2105.05055v2` are paired with explicit counterexamples on genuine
  carriers and formal proofs of the corrected formulas; see `## Formalization Notes`.

## Module Map

| Module | Sections / Labels | Mathematical Content |
|:--- |:--- |:--- |
| `CARAlgebra.lean` | §2 (``) | CAR family relations, Bogoliubov rotations, parity invariance, pair/boundary Hamiltonians |
| `ParityTensor.lean` | §3 (``, Prop. 1) | Parity-graded mode blocks, $\mathcal{P}$/$\mathcal{N}$ tensor products, site splitting, Prop. 1 |
| `ParityTensorCalculus.lean` | §3–4 (Props. 2–3, ``) | Kronecker-sum exponentials (Prop. 2), trace laws (Prop. 3), CFC square roots |
| `UhlmannFidelity.lean` | §1 (``), §4 (``) | Operator Uhlmann fidelity, unitary invariance, block additivity, $2\times 2$ formula |
| `ModeThermalFidelity.lean` | §4 (``) | $2\times 2$ Bogoliubov block exponentials, single-mode parameters $u_k, v_k$ and fidelity |
| `XYSpinChain.lean` | §2 (``), §5.1 | Pauli operators, spin parity $P$, periodic XY Hamiltonian, momentum grids, dispersion |
| `JordanWigner.lean` | §2 (``) | Real-space Jordan–Wigner fermions, CAR verification, exact spin-to-fermion Hamiltonian |
| `SectorFourier.lean` | §2 (``) | Unitary $\mathbf{K}^\pm$ Fourier transforms, momentum fermions, spin-parity projectors |
| `XYGibbsState.lean` | §3 Ex. 1 (``, ``) | Mode/boundary Hamiltonians, sector Gibbs blocks, four-term partition function $Z$, $Z_F^+$ |
| `FockBasis.lean` | §2 (``) | CAR vacuum existence, Fock unitaries $U^\pm$, diagonalization of $H^\pm$ |
| `SectorHamiltonians.lean` | §2 (``) | Parity-sector bridges from `xySpinHamiltonian` to $H^\pm$ |
| `ThermalFidelity.lean` | §4 (``–`3`, ``) | Many-body exact and PPA thermal Uhlmann fidelity for arbitrary XY Gibbs states |
| `TwoLevelFidelity.lean` | §1 (``, ``), §5.1 | General thermal/field susceptibility operators, normalized TLA weight matrix and fidelity |
| `ThermalSusceptibility.lean` | §5 (``, ``, ``) | Commuting Gibbs fidelity, exact/PPA Ising field & thermal susceptibilities, $\beta \to 0$ limit |
| `SectorDiagonalization.lean` | §3–5 (end-to-end bridge) | Direct bridge on `Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ g) β⁻¹` |
| `GroundOverlap.lean` | §1 (``), §2 (``, ``) | Pure-state overlap fidelity, BCS product states, sector ground eigenvectors and overlaps |
| `GroundSusceptibility.lean` | §1, §5.1 (``, ``) | Exact $\chi_0^\pm(g)$ rational forms, Taylor expansions, critical limits $N(N-1)/32$ & $(N^2-3N+2)/96$ |
| `IsingGap.lean` | §2 (``, ``) | Nonnegativity & decay of $\Delta(g)$, critical $\Delta(1)$ and $2$-quasiparticle dynamical gap |
| `TwoLevelSusceptibility.lean` | §5.1 (``, ``, ``) | Rank-2 `isingTLAGibbsDensity`, $R(\beta)$, $N^2$ critical peak, $\beta \to 0$ failure limit |
| `TwoLevelSpecificHeat.lean` | §5.2 (``) | Commuting thermal fidelity, $C_v = 4\beta^2 \xi$, TLA specific heat and critical scaling |
| `FiniteDifference.lean` | App. A (``) | Fourth-order central second difference, polynomial exactness up to degree 5, $\mathcal{O}(\Delta x^4)$ |
