# Random Matrices and Quantum Hamilton-Jacobi Method (`arXiv:2107.06494v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Haritha and K. V. S. Shiv Chaitanya, *"Random Matrices and Quantum Hamilton-Jacobi Method"* (`arXiv:2107.06494v1`, 2021).

## Formalization Notes

Statement discrepancies and formal refutations observed while formalizing K. Haritha and K. V. S. Shiv Chaitanya, *"Random Matrices and Quantum Hamilton-Jacobi Method"* (`arXiv:2107.06494v1`). All counterexamples, repairs, and refutation theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Local Sign, Index, and Normalization Discrepancies (Repaired)

1. **Logarithmic quantum momentum sign (Eq. (7))**:
   Differentiating the Cole–Hopf ansatz $\psi = \exp(i S / \hbar)$ (Eq. (3)) gives $\psi'/\psi = \frac{i}{\hbar} S' = \frac{i}{\hbar} p$, so $p = -i\hbar \frac{d}{dx}\ln \psi$, whereas Eq. (7) omits the minus sign and writes $+i\hbar \frac{d}{dx}\ln\psi$ (giving $-p$).
   - Refutation witness: `Papers.arxiv_2107_06494.literal_lg1_refuted`.
   - Amended identity (matching the minus sign in Eq. (29) and the positive contour quantization in Eq. (8)): `Papers.arxiv_2107_06494.logDeriv_coleHopfWave_eq`, `Papers.arxiv_2107_06494.contourActionAngle_circle_roots_mul_cexp`.

2. **Dyson log-gas Hamiltonian sign and $\beta$ factor (Eq. (11))**:
   Eq. (11) writes $\mathrm{Tr}(H) = -\sum_{i=1}^N V(x_i) - \beta \sum_{i < j} \ln |x_i - x_j|$ inside $\mathcal{P} = C_n e^{-\beta \mathrm{Tr}(H)}$ (Eq. (10)), which differs from Eq. (12) ($c_n \prod_i e^{-\beta V(x_i)} \prod_{i < j} |x_i - x_j|^\beta$) by sign of $V$ and an extra $\beta$ factor on the logarithmic interaction.
   - Counterexample witness: `Papers.arxiv_2107_06494.literalPaperTrH_erratum`.
   - Amended formulation: `Papers.arxiv_2107_06494.dysonLogGasPotential` and `Papers.arxiv_2107_06494.dysonLogGas_stationary_fokkerPlanck`.

3. **Stieltjes electrostatic sum indices (Eq. (15))**:
   Eq. (15) writes $\sum_{1 \le i < k \le n}^n \ln |x_i - x_j|$; the intended summation over $1 \le i < j \le n$ (`Polynomial.stieltjesJacobiEnergy`) yields the exact Stieltjes–Jacobi electrostatic minimum theorem in `Polynomial.stieltjesJacobiEnergy_isMinOn_iff_jacobiZero` and `Papers.arxiv_2107_06494.theorem1_stieltjes_jacobi_minimum`.

4. **Hermite polynomial differential equation solution (Eq. (19))**:
   The differential equation $f''(x) - 2x f'(x) + 2n f(x) = 0$ is satisfied by the Hermite polynomials $H_n(x)$ (`Polynomial.physicistsHermiteR_ode`), not by the Gaussian-weighted wave functions $c_n e^{-x^2/2} H_n(x)$ written in Eq. (19) (which instead satisfy the harmonic-oscillator Schrödinger equation `-ψ'' + x^2 ψ = (2n + 1) ψ`).
   - Counterexample witness: `Papers.arxiv_2107_06494.literal_hor_refuted`.
   - Amended equations: `Papers.arxiv_2107_06494.physicistsHermiteR_ode_complex`, `Papers.arxiv_2107_06494.hermiteFunction_schrodinger_ode_real`.

5. **Fokker–Planck self-adjointness domain and omitted sum (Theorem 3, Eq. (25))**:
   In unweighted $L^2(\mathbb{R}^N)$, the Fokker–Planck operator $\mathcal{L}_{\mathrm{FP}}$ is symmetric iff the drift vanishes (`Papers.arxiv_2107_06494.fokkerPlanck_unweighted_symm_iff_zero`, `Papers.arxiv_2107_06494.fokkerPlanck_unweighted_not_symm_witness`). Self-adjointness holds in the weighted space $L^2(w\,\mathrm{d}x)$ iff $b = \frac{1}{\beta}\nabla(\ln w)$ (`Papers.arxiv_2107_06494.fokkerPlanck_weighted_symm_iff_gradient`, `Papers.arxiv_2107_06494.fokkerPlanck_exp_weighted_symm_iff_gradient`). Additionally, Eq. (25) omits $\sum_{j=1}^N$, restored in `Papers.arxiv_2107_06494.fokkerPlanck_conjugation_schrodinger`.

6. **Stationary Burgers sign and mass factor (Theorem 5, Eq. (31))**:
   Differentiating $p^2 - i\hbar p' = 2m(E - V)$ (Eq. (6)) produces $-i\hbar p'' + 2 p p' + 2m V' = 0$, whereas Eq. (31) writes $-i\hbar p'' - 2 p p' + V' = 0$.
   - Counterexample witness: `Papers.arxiv_2107_06494.literal_bugy_refuted`.
   - Amended statements: `Papers.arxiv_2107_06494.coleHopf_stationary_burgers`, `Papers.arxiv_2107_06494.coleHopf_stationary_burgers_u_neg`.

7. **Burgers complex-pole evolution prefactor and indices (Theorem 6, Eq. (33))**:
   Time evolution requires $\partial_t p$ in the time-dependent complex Burgers PDE $p_t + 2 p p_z - i\hbar p_{zz} = 0$, and the Choodnovsky–Choodnovsky pole ansatz $p(z,t) = \sum_{k=1}^n \frac{-i\hbar}{z - x_k(t)}$ satisfies it iff $\dot{x}_k(t) = -2i\hbar \sum_{j \neq k} (x_k(t) - x_j(t))^{-1}$ (note Eq. (33) omits the $-2i\hbar$ prefactor, reverses $(x_k - x_j)$ vs index $j$, and refers to the nonlinear system as linear).
   - Counterexample witness: `Papers.arxiv_2107_06494.literal_ufie_refuted`.
   - Repaired iff theorem: `Papers.arxiv_2107_06494.burgersPoleExpansion_iff_calogeroKirchhoff`.

8. **Section 6 GUE determinant and product display typos (Eqs. (44)–(45))**:
   The display Eq. (44) contains a column typographical slip repeating $H_0(x_0)$ down the first column instead of $H_0(x_0), H_1(x_0), \dots, H_n(x_0)$ (for $n = 1$ the literal determinant evaluates to $2x_1 - 1$, verified in `Papers.arxiv_2107_06494.equation_hor1_det_refuted`), and Eq. (45) contains a boundary index typo $0 \le i \le j \le n$ in place of $0 \le i < j \le n$ (making the literal product vanish identically due to $i = j$, verified in `Papers.arxiv_2107_06494.equation_opi_identically_zero`). With column `0` and $0 \le i < j \le n$ restored, the Hermite Vandermonde determinant identity (`Papers.arxiv_2107_06494.hermite_vandermonde_det_eq`), the repaired GUE product density (`Papers.arxiv_2107_06494.repaired_opi_product_eq_gueVandermondeDensity`), the squared Slater determinant bridge (`Papers.arxiv_2107_06494.hermite_slater_det_sq_eq_gueVandermondeDensity`), and the $\beta = 2$ GUE eigenvalue density identity (`Papers.arxiv_2107_06494.gueDensity_eq_slaterDet_hermite`) all hold in full generality.

### 2. Refuted Key Claims (Standard-Lean-Axioms Disproofs)

1. **Corollary 1 imaginary-parameter substitution (Section 3, Eqs. (24)–(26))**:
   Setting $\beta = -2i$ and $\partial H = i\mathcal{W}$ in Eqs. (24)–(26) yields a complex potential $-\frac{i}{2}(\mathcal{W}^2 - \mathcal{W}')$ and energy factor $i E / 2$ rather than the real Schrödinger equation Eq. (2) with $V = -\frac{1}{2}(\mathcal{W}^2 - \mathcal{W}')$.
   - Disproof: `Papers.arxiv_2107_06494.literal_corollary1_refuted`.
   - Repaired imaginary-time Wick rotation ($t = i\tau$, real $\beta = 2$): `Papers.arxiv_2107_06494.wickRotation_fokkerPlanck_to_schrodinger`, `Papers.arxiv_2107_06494.wickRotation_fokkerPlanck_to_timeDepSchrodinger_oneD`.

2. **Theorem 4 & Eq. (30) superpotential polynomial quantization**:
   First, substituting $p = -i f'/f + Q$ into Eq. (6) gives $-f'' - 2i Q f' + [Q^2 - iQ' - E + V] f = 0$ (`Papers.arxiv_2107_06494.qhj_polynomial_ode_repaired`), whereas Eq. (30) writes $+2i Q f'$ (refuted even on the harmonic oscillator for $E > 1$ in `Papers.arxiv_2107_06494.literal_dif11_harmonic_refuted`). Second, even with the corrected sign, an arbitrary superpotential does not yield polynomial solutions of degree $\ge 1$: for the sextic anharmonic superpotential $\mathcal{W}(x) = x^3$ (`V(x) = x^6 - 3x^2`, which admits the $L^2$ ground state $\psi_0(x) = e^{-x^4/4}$ verified in `Papers.arxiv_2107_06494.sexticAnharmonic_groundState_schrodinger`), no polynomial of degree $\ge 1$ solves `qhjPolyOdeOp` for any $E \in \mathbb{C}$ (`Papers.arxiv_2107_06494.theorem4_superpotential_poly_refuted`).

3. **Theorem 7 stationary Kirchhoff polynomial reduction (Eqs. (34)–(35))**:
   For $\mathcal{W}(x) = x^3$ and $n = 2$, $x = (-2^{-1/4}, 2^{-1/4})$ solves the stationary Kirchhoff equations (Eq. (34)), yet its nodal polynomial $X^2 - 2^{-1/2}$ satisfies no constant-coefficient ODE $-f'' + 2y^3 f' + C_0 f = 0$ on $\mathbb{R}$ (`Papers.arxiv_2107_06494.theorem7_kirchhoff_poly_refuted`).

4. **Theorem 8 quantum action formula (Eqs. (36)–(38))**:
   The expression Eq. (36) has a free index $k$ over $i \neq j$ (so $j = k$ hits the singular term $\ln |x_k - x_k|$ whenever $n \ge 2$), and when symmetrized (`+i \sum_{i \neq j} \ln |x_i - x_j|`) its partial derivative $-2i$ differs in sign and multiplicity from Eq. (37) (`+i`) (`Papers.arxiv_2107_06494.theorem8_action_gradient_refuted`); moreover, an expression independent of the single spatial coordinate $x$ cannot solve the 1D harmonic-oscillator QHJ Riccati equation Eq. (4) (`Papers.arxiv_2107_06494.theorem8_1d_action_refuted`). The repaired $n$-variable Dyson log-gas action whose critical points coincide with stationary Kirchhoff equilibrium is formalized in `Papers.arxiv_2107_06494.dysonLogGasAction_critical_iff_kirchhoff`.

5. **Theorem 9 $\beta = -i$ random-matrix identification (Eqs. (11), (39))**:
   Setting $\beta = -i$ in Eq. (11) yields $\prod_{i < j} |x_i - x_j|^{-1}$ rather than a regular Vandermonde factor (`Papers.arxiv_2107_06494.theorem9_literalTrH_beta_neg_i_refuted`), and a pure-phase wave function $\psi = C e^{i H}$ with real $H \in C^2$ and $\Delta H \neq 0$ forces a non-real Schrödinger potential $\mathrm{Im}(V_{\mathrm{Sch}}) = \frac{1}{2}\Delta H \neq 0$ (`Papers.arxiv_2107_06494.theorem9_phase_schrodinger_complex_potential`, `Papers.arxiv_2107_06494.theorem9_harmonic_purePhase_nonreal_potential`). For $\beta = 2$, the real Vandermonde–Gaussian wave function $\Psi$ is an exact $N$-body harmonic-oscillator eigenstate with energy $N^2 / 2$ (`Papers.arxiv_2107_06494.dyson_beta2_vandermonde_harmonic_eigenfunction`).

6. **Theorem 10 additive density formula (Eq. (40))**:
   For $n \ge 1$ and $c \neq 0$, the GUE Vandermonde density never equals any additive single-particle sum $\sum_{i=0}^n \|\psi(x_i)\|^2$ (Eq. (40), refuted in `Papers.arxiv_2107_06494.theorem10_sum_formula_refuted`). The exact identification of the $\beta = 2$ GUE eigenvalue density with the squared Hermite Slater determinant is proved in `Papers.arxiv_2107_06494.gueDensity_eq_slaterDet_hermite` (for the separate Section 6 typographical slips in Eqs. (44)–(45), see item 8 in Section 1 above).

All downstream results in `arXiv:2107.06494v1` (Theorems 7–10) are directly evaluated in Lean 4 under standard Lean axioms, with explicit counterexample theorems alongside repaired counterparts where such counterparts exist (zero compiled claims omitted).

## Source & Attribution

- **Title**: *Random Matrices and Quantum Hamilton-Jacobi Method*
- **Author(s)**: K. Haritha, K. V. S. Shiv Chaitanya
- **Copyright**: Copyright © 2021 K. Haritha, K. V. S. Shiv Chaitanya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06494 (`arXiv:2107.06494v1`); DOI: https://doi.org/10.1140/epjs/s11734-021-00363-y; arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations across `PaperLib.Analysis.OrthogonalPolynomials.StieltjesElectrostatic` and `Papers.arxiv_2107_06494.*` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses.

This formalization establishes the sound mathematical results of `arXiv:2107.06494v1` (QHJ/Cole–Hopf equivalences, exact contour action quantization, Stieltjes' Jacobi and Hermite electrostatic equilibrium theorems, Fokker–Planck stationary Gibbs measures and weighted-$L^2$ symmetry equivalence, Choodnovsky–Choodnovsky Burgers pole dynamics, SUSY operator factorization, and exact Hermite/Laguerre/Jacobi illustrations), proves amended formulations for local sign/normalization discrepancies (documented in `## Formalization Notes`), and provides formal standard-Lean-axioms refutation theorems for compiled claims that do not hold as stated in `arXiv:2107.06494v1` (listed in `## Formalization Notes` above).

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.OrthogonalPolynomials.StieltjesElectrostatic` | Stieltjes nodal log-derivative identity, Stieltjes–Jacobi electrostatic minimum (Theorem 1), Hermite equilibrium characterization, degree-2 witnesses |
| `Papers.arxiv_2107_06494.Defs` | QHJ, Schrödinger, SUSY, Fokker–Planck, Dyson log-gas, Burgers, and GUE density definitions + GUE bridge |
| `Papers.arxiv_2107_06494.QuantumHamiltonJacobi` | Stationary & time-dependent Cole–Hopf/QHJ, contour action quantization, SUSY factorization, harmonic/Coulomb/Jacobi illustrations |
| `Papers.arxiv_2107_06494.FokkerPlanck` | Theorem 2 (Gibbs & Dyson stationarity), Theorem 3 (conjugation & weighted-$L^2$ symmetry iff gradient drift), Corollary 1 refutation & Wick rotation |
| `Papers.arxiv_2107_06494.BurgersAndStieltjes` | Theorem 1 & Hermite bridges, Theorem 5 (Cole–Hopf to stationary Burgers), Theorem 6 (Choodnovsky–Choodnovsky pole evolution iff) |
| `Papers.arxiv_2107_06494.RefutedClaimsAndGue` | Non-vacuity witness, Theorems 4 & 7–10 refutations, repaired QHJ ODE & log-gas critical equivalence, Calogero–Dyson $\beta = 2$ eigenfunction, GUE Slater determinant |
| `Papers.arxiv_2107_06494` | Umbrella re-export module |
