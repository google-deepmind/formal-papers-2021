# Lean 4 Formalization of `arXiv:2107.00688`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of F Alberto Grünbaum's paper *"Commuting integral and differential operators and the master symmetries of the Korteweg–de Vries equation"* (`main.tex`).

## Source & Attribution

- **Title**: *Commuting integral and differential operators and the master symmetries of the Korteweg–de Vries equation*
- **Author(s)**: F. Alberto Grünbaum
- **Copyright**: Copyright © 2021 F. Alberto Grünbaum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00688 (`arXiv:2107.00688v1`); DOI: https://doi.org/10.1088/1361-6420/ac11c6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, equations, master-symmetry identities, differential-integral commutation theorems, and Case-1 printed-formula discrepancy disproofs and repairs across Sections 1–5 of the compiled preprint (`main.tex`, lines 1–1889) are formalized and proved with zero `sorry`s **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**.

Canonical shared carriers and results are imported from upstream:
- `PaperLib.Analysis.SpecialFunctions.Bessel` and `PaperLib.Analysis.SpecialFunctions.BesselInterlacing` (`Real.sqrt_mul_besselJ_liouville_ode`) for Bessel ODEs and eigenfunctions $f_\nu(x, z) = \sqrt{xz} J_\nu(xz)$.
- `PaperLib.Analysis.ODE.CrumDarboux` (`ODE.schrodingerOp`, `ODE.darbouxPotential`, `ODE.darbouxTransform`, `ODE.schrodingerOp_darbouxTransform`) for the Darboux–Crum factorization.
- `TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic` (`TauCeti.integralOperatorLp`) for bounded integral operators on $L^2([-G, G], dz)$.

Six printed formula discrepancies in the compiled preprint (`main.tex` lines 328, 607, 914, 1161, 1204, and 1463) are formally disproved under standard Lean axioms and repaired with proved replacements; see [`## Formalization Notes`](#formalization-notes).

## Mathematical Overview

1. **Section 1.3 — Bessel Operators, Fourier Kernel, and Slepian's Theorem** (`BesselModule.lean`, `IntegralOperatorBridge.lean`):
   - Bessel Schrödinger potential `besselPotential` and complexified analytic eigenfunctions `slepianEigenfn n x z` satisfying the Bessel ODE (`schrodingerOpℂ_slepianEigenfn`) and all four creation/annihilation identities `\eqref{creation1x}`–`\eqref{creation2z}`.
   - The classical Fourier ($\nu = -1/2$) kernel `fourierKernel` (`fourierKernel_closedForm`, Case-1 missing-factor-2 disproof `fourierKernel_literal_false`, and $L^2([-G, G], dz)$ commutation `fourierKernel_Lp_commutes`).
   - Slepian Bessel kernels `slepianKernel`, Christoffel–Darboux closed forms (`slepianKernel_closedForm`, `slepianKernel_succ_closedForm`), Slepian differential operators `slepianDiffOp`, and $L^2([-G, G], dz)$ commutation (`slepianKernel_commutes`, `slepianKernel_Lp_commutes`) on the dense smooth subspace `smoothVanishingNearZeroLpSet G`.
2. **Section 2 — The Darboux Process and $\theta$-Parametrization** (`Darboux.lean`):
   - Complex Darboux factorization `schrodingerOpℂ_eq_darbouxFactor`, potential transformation `schrodingerOpℂ_darbouxTransform`, eigenfunction mapping `schrodingerOpℂ_darbouxEigenfn`, logarithmic $\theta$-potential representation `darbouxPotential_thetaPotential`, Wronskian Christoffel–Darboux identity `hasDerivAt_darboux_christoffel_darboux`, and two-step composition `darboux_double_step_christoffel_darboux`.
3. **Section 3 — Bispectral $\theta$-Functions, Rational Potentials, and Bispectrality** (`ThetaPotentials.lean`, `BispectralTheta.lean`):
   - Functions `theta₀`–`theta₆`, explicit rational potentials `V₀`–`V₆`, parameter-limit interpolations (`V₂_limit_zero`, `V₂_limit_inf`, `V₃_limit_zero`, `V₃_limit_inf`), theta recursion (`theta_recursion_one_literal_false` at $k = 1$, sharp `theta_recursion_one`–`theta_recursion_five`), and Darboux zero-modes.
   - Darboux-transformed Bessel eigenfunctions `ftilde₁`–`ftilde₄`, unconditional spectral eigenvalue equations `\eqref{eq1}`, and higher-order spectral differential equations `\eqref{eq2}` (`bispectral_eq2_₀`–`bispectral_eq2_₅`).
4. **Section 4 — KdV Hierarchy and Master Symmetries** (`KdvAlgebra.lean`, `KdvPotentialsDecay.lean`, `KdvMasterSymmetry.lean`):
   - Smooth right-decaying function class `SmoothRightDecay` ($O(x^{-2-m})$ as $x \to +\infty$) and right-normalized integration operator `rightAntideriv` ($\partial_x^{-1}$ vanishing at $+\infty$).
   - Recursion tensor `kdvNext` ($\mathbb{N}_u$), translation hierarchy `kdvTrans` ($\mathbb{X}_j$), master symmetries `kdvMaster` ($\tau_j$), explicit expansions for $\tau_0, \tau_1, \tau_2$, and the full infinite-dimensional Lie algebra relations $[\mathbb{X}_j, \mathbb{X}_l] = 0$, $[\mathbb{X}_j, \tau_l] = -(j + 1/2)\mathbb{X}_{l+j}$, and $[\tau_j, \tau_l] = (l - j)\tau_{l+j}$.
   - Concrete evaluations $\tau_0(V_3)$, $\tau_1(V_3) = 0$, $\tau_1(V_4)$, $\tau_1(V_5)$, $\tau_2(V_6)$, and joint non-vacuity (`kdvMaster_potentials_hypotheses_inhabited`).
5. **Section 5 — Commuting Integral and Differential Operators (Examples 1–4)** (`Examples12Algebra.lean`, `Examples12.lean`, `Example3.lean`, `Example4Algebra.lean`, `Example4Kernel.lean`, `Example4Nice.lean`, `Example4CommEngine.lean`, `Example4CommFiveStates.lean`, `Example4CommFive.lean`, `Example4CommLow.lean`, `Example4Comm.lean`, `Example4.lean`):
   - Symbolic Laurent/Slepian polynomial algebra and bivariate Bessel module telescoping engine (`OperatorAlgebra.lean`, `BivOperatorAlgebra.lean`, `SlepianPolyComm.lean`).
   - **Example 1** (`Examples12.lean`): rank-one Darboux kernel `K₁`, repaired Christoffel–Darboux form `K₁_closedForm` (disproof `K₁_literal_sign_false`), order-4 divergence operator `ex1DivDiffOp = ex1NiceDiffOp`, pointwise symmetry, $L^2([-G, G], dz)$ commutation (`ex1_commutes`), and `ex1_nonvacuity`.
   - **Example 2** (`Examples12.lean`): kernel `K₂`, repaired closed forms `K₂_closedForm` / `K₂_monic_closedForm` (disproofs `K₂_literal_sign_false`, `K₂_minus_sign_false`), repaired order-6 operator `ex2NiceDiffOp` (`+ 4 G^4 t_2 \mathbb{A}_1 = + 3 G^4 \tilde{t}_2 \mathbb{A}_1`; disproof `ex2_printed_nice2_not_comm`), $L^2([-G, G], dz)$ commutation (`ex2_commutes`), and `ex2_nonvacuity`.
   - **Example 3** (`Example3.lean`): two-parameter rank-2 Darboux kernel `K₃`, closed form `K₃_closedForm`, order-10 divergence operator `ex3DivOp = ex3NiceDiffOp`, $L^2([-G, G], dz)$ commutation (`ex3_commutes`, `ex3_niceDiffOp_commutes`), and `ex3_hypotheses_inhabited`.
   - **Example 4** (`Example4.lean`): two-parameter kernel `K₄`, closed form `K₄_closedForm`, order-14 divergence operator `ex4DivOp = ex4NiceDiffOp` in odd Slepian operators $\mathbb{A}_1, \mathbb{A}_3, \mathbb{A}_5$, $L^2([-G, G], dz)$ commutation (`ex4_commutes`, `ex4_niceDiffOp_commutes`), `ex4_hypotheses_inhabited`, and disproofs `ex4_literal_u7_false_on_Ioo`, `ex4_literal_u7_false` for the repeated `u_7` print in `\eqref{nice4}`.

## Formalization Notes

Each discrepancy below from `main.tex` (`arXiv:2107.00688`, DOI `https://doi.org/10.1088/1361-6420/ac11c6`) is formally disproved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) while retaining all standing and local paper hypotheses, paired with its sharp repaired statement and proof in `Papers/arxiv_2107_00688/`.

### Statement Discrepancies (Disproved and Repaired)

1. **Missing factor of `2` in the Fourier kernel (`main.tex:328`, `arXiv:2107.00688`)**:
   - **Compiled display**:
     $$K_T(z_1, z_2) = \int_{-T}^T e^{i z_1 x} e^{-i z_2 x}\,dx = \frac{\sin(T(z_1 - z_2))}{z_1 - z_2}.$$
   - **Note**: For $z_1 \ne z_2$, $\int_{-T}^T e^{i(z_1 - z_2)x}\,dx = 2\,\frac{\sin(T(z_1 - z_2))}{z_1 - z_2}$; the printed formula omits the factor of `2`.
   - **Disproof & repair (`Papers/arxiv_2107_00688/BesselModule.lean`)**:
     - Disproof: `Papers.arxiv_2107_00688.fourierKernel_literal_false` (witnessed at `(T, z_1, z_2) = (1, \pi/2, 0)`).
     - Repaired formula & commutation: `Papers.arxiv_2107_00688.fourierKernel_closedForm`, `Papers.arxiv_2107_00688.fourierKernel_commutes`, and `Papers.arxiv_2107_00688.fourierKernel_Lp_commutes` (`IntegralOperatorBridge.lean`).

2. **Theta-function recursion factor at `k = 1` (`main.tex:607`, `arXiv:2107.00688`)**:
   - **Compiled display**:
     $$\theta'_{k+1}\theta_{k-1} - \theta_{k+1}\theta'_{k-1} = (2k - 1)\theta_k^2.$$
   - **Note**: At $k = 1$, using $\theta_0(x) = 1$, $\theta_1(x) = x^{1/2}$, and $\theta_2(t_1, x) = x^2 + t_1$ from lines 571–573, the left-hand side is $2x = 2\theta_1(x)^2$, whereas $(2 \cdot 1 - 1)\theta_1(x)^2 = \theta_1(x)^2$. The printed $(2k - 1)\theta_k^2$ identity holds verbatim for $k = 2, 3, 4, 5$.
   - **Disproof & repair (`Papers/arxiv_2107_00688/ThetaPotentials.lean`)**:
     - Disproof: `Papers.arxiv_2107_00688.theta_recursion_one_literal_false` (witnessed at `(t_1, x) = (0, 1)`).
     - Sharp theorems: `Papers.arxiv_2107_00688.theta_recursion_one` (`= 2 \theta_1^2`) and `Papers.arxiv_2107_00688.theta_recursion_two`–`theta_recursion_five`.

3. **Reversed Christoffel–Darboux numerator sign in `K_1` (`main.tex:914`, `arXiv:2107.00688`)**:
   - **Compiled display (`\eqref{newkernel}` closed form)**:
     $$K(z_1, z_2) = \frac{z_1 f_1(T, z_1) f_2(T, z_2) - z_2 f_2(T, z_1) f_1(T, z_2)}{z_1^2 - z_2^2} + \frac{2 t_1 f_1(T, z_1) f_1(T, z_2)}{(t_1 + T^2) T z_1 z_2}.$$
   - **Note**: Since $\frac{\partial f_1}{\partial x} = \frac{3}{2x} f_1 - z f_2$ (`\eqref{creation1x}` at $\nu = 1$) and $f_1 L_1 f_2$ integrates via the Wronskian, the Christoffel–Darboux numerator for $\int_0^T \widetilde{f}_1(x, z_1)\widetilde{f}_1(x, z_2)\,dx$ has the opposite sign: $z_2 f_2(T, z_1) f_1(T, z_2) - z_1 f_1(T, z_1) f_2(T, z_2)$ (at $t_1 = 0$, the integral equals $\int_0^T f_2(x, z_1) f_2(x, z_2)\,dx$, which is positive near $(z_1, z_2) = (0, 0)$).
   - **Disproof & repair (`Papers/arxiv_2107_00688/Examples12.lean`)**:
     - Disproof: `Papers.arxiv_2107_00688.K₁_literal_sign_false` (witnessed at `(t_1, T) = (0, 1)`).
     - Repaired closed form: `Papers.arxiv_2107_00688.K₁_closedForm`.

4. **Reversed signs and monic parameter normalization in `K_2` (`main.tex:1161`, cf. `main.tex:1237`, `arXiv:2107.00688`)**:
   - **Compiled display (`\eqref{newkernel2}` closed form)**:
     $$K(z_1, z_2) = \frac{z_1 f_2(T, z_1) f_3(T, z_2) - z_2 f_3(T, z_1) f_2(T, z_2)}{z_1^2 - z_2^2} - \frac{4 t_2 f_2(T, z_1) f_2(T, z_2)}{(t_2 + T^4) T z_1 z_2}.$$
   - **Notes**:
     1. Under Section 3's parameter convention $\theta_3(t_2, x) = \frac{3}{4} x^{9/2} + t_2 x^{1/2}$ (line 574), the monic factor $\tilde{t}_2 + x^4$ appearing in lines 1161 and 1237 corresponds to $\tilde{t}_2 = \frac{4}{3} t_2$.
     2. The Christoffel–Darboux numerator sign is reversed (it equals $z_2 f_3(T, z_1) f_2(T, z_2) - z_1 f_2(T, z_1) f_3(T, z_2)$).
     3. The rank-one perturbation term carries `+` rather than `-`, i.e. $+\frac{4\tilde{t}_2 f_2(T, z_1) f_2(T, z_2)}{(\tilde{t}_2 + T^4) T z_1 z_2} = +\frac{16 t_2 f_2(T, z_1) f_2(T, z_2)}{(3T^4 + 4t_2) T z_1 z_2}$.
   - **Disproofs & repairs (`Papers/arxiv_2107_00688/Examples12.lean`)**:
     - Literal disproof: `Papers.arxiv_2107_00688.K₂_literal_sign_false` (at `(t_2, T) = (1, 1)`).
     - Disproof of the `-` perturbation sign even after fixing the Christoffel–Darboux sign (proved for both $t_2$ and $\tilde{t}_2 = \frac{4}{3} t_2$): `Papers.arxiv_2107_00688.K₂_minus_sign_false`.
     - Repaired closed forms: `Papers.arxiv_2107_00688.K₂_closedForm` (in $t_2$) and `Papers.arxiv_2107_00688.K₂_monic_closedForm` (in $\tilde{t}_2$).

5. **Missing `G^2` factor in `\eqref{nice2}` (`main.tex:1204`, `arXiv:2107.00688`)**:
   - **Compiled display**:
     $$\mathfrak{op} = \mathbb{A}_3^3 - \frac{29}{4}\mathbb{A}_3^2 + \frac{195 - 256 G^2 T^2}{16}\mathbb{A}_3 + \frac{435 G^2 T^2}{8} + 3 G^2 t_2 \mathbb{A}_1.$$
   - **Note**: The trailing term prints `+ 3 G^2 t_2 \mathbb{A}_1` instead of `+ 3 G^4 \tilde{t}_2 \mathbb{A}_1` (which equals `+ 4 G^4 t_2 \mathbb{A}_1` in Section 3's normalization $t_2 = \frac{3}{4} \tilde{t}_2$). For any $G$ with $G^2 \ne 1$ and $t_2 \ne 0$, the printed operator does not commute with `K_2`.
   - **Disproof & repair (`Papers/arxiv_2107_00688/Examples12.lean`)**:
     - Disproof (covering both `3 G^2 t_2 \mathbb{A}_1` and `3 G^2 \tilde{t}_2 \mathbb{A}_1` at `(G, T, t_2) = (2, 1, 1)`): `Papers.arxiv_2107_00688.ex2_printed_nice2_not_comm`.
     - Repaired operator & commutation: `Papers.arxiv_2107_00688.ex2NiceDiffOp`, `Papers.arxiv_2107_00688.ex2NiceDiffOp_monic_eq`, `Papers.arxiv_2107_00688.ex2DivDiffOp_eq_nice`, and `Papers.arxiv_2107_00688.ex2_commutes`.

6. **Repeated `u_7` coefficient in `\eqref{nice4}` (`main.tex:1463`, `arXiv:2107.00688`)**:
   - **Compiled display**:
     $$\dots + t_3(u_1 \mathbb{A}_3^4 + u_2 \mathbb{A}_1^4 + u_3 \mathbb{A}_3^3 + u_4 \mathbb{A}_1^3 + u_5 \mathbb{A}_3^2 + u_6 \mathbb{A}_1^2 + u_7 \mathbb{A}_3 + u_7 \mathbb{A}_1 + u_7 I).$$
   - **Note**: In the last three `t_3`-terms of `\eqref{nice4}`, the coefficient name `u_7` is printed three times (`u_7 \mathbb{A}_3 + u_7 \mathbb{A}_1 + u_7 I`) instead of three distinct parameter polynomials `u_7 \mathbb{A}_3 + u_8 \mathbb{A}_1 + u_9 I` (with `u_7 = \frac{14}{5} G^6 (2944 G^2 T^2 - 1455)`, `u_8 = -\frac{14}{15} G^6 (896 G^2 T^2 + 1665)`, `u_9 = \frac{1316}{5} G^8 T^2 (2 G^2 T^2 - 81)`).
   - **Disproofs & repair (`Papers/arxiv_2107_00688/Example4.lean`)**:
     - Disproofs: `Papers.arxiv_2107_00688.ex4_literal_u7_false_on_Ioo` (even restricted to $(0, G) \times (0, G)$) and `Papers.arxiv_2107_00688.ex4_literal_u7_false` (witnessed at `(G, T, t_3, t_4) = (1, 1/2, 1, 0)`).
     - Repaired operator & commutation: `Papers.arxiv_2107_00688.ex4NiceDiffOp`, `Papers.arxiv_2107_00688.ex4DivOp_eq_ex4NiceDiffOp`, `Papers.arxiv_2107_00688.ex4_commutes`, and `Papers.arxiv_2107_00688.ex4_niceDiffOp_commutes`.

### Minor Notation and Cross-Reference Notes

- **`main.tex:723`**: Writes $\mathbb{X}_j(u) = \mathbb{N}_u^j u_x,\; j = 2, 3, 4, \dots$; the recursion formula holds for all $j \ge 0$ (`Papers.arxiv_2107_00688.kdvTrans`, `kdvTrans_one_eq_neg_kdvEq` in `KdvAlgebra.lean`).
- **`main.tex:1409`**: Labels the Darboux-deformed operator built from `\theta_5` as $L_4(t_3, t_4)$ rather than $L_5(t_3, t_4)$.
- **`main.tex:1494`**: Prints `\eqref{nice3}` in the closing sentence of Section 5.4 (`"Notice that only \mathbb{A}_\nu with odd \nu enter in \eqref{nice3}"`), referring to `\eqref{nice4}` (`Papers.arxiv_2107_00688.ex4NiceTerms_odd_orders`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2107_00688.lean` | Root umbrella re-exporting all 23 paper modules |
| `Papers/arxiv_2107_00688/OperatorAlgebra.lean` | Sparse 4-parameter polynomial arithmetic, `LOp` Weyl algebra, `BesselMod`, divergence bridge |
| `Papers/arxiv_2107_00688/BivOperatorAlgebra.lean` | Bivariate `BivKey`/`BivMod`, Schwarz mixed-partial engine, telescoping Slepian commutators |
| `Papers/arxiv_2107_00688/Darboux.lean` | §2 complex Darboux factorization, $\theta$-potential formula, Wronskian Christoffel–Darboux |
| `Papers/arxiv_2107_00688/BesselModule.lean` | §1.3 Bessel ODE, creation/annihilation rules, Fourier discrepancy, Slepian kernel commutation |
| `Papers/arxiv_2107_00688/IntegralOperatorBridge.lean` | `L²([-G, G], dz)` `TauCeti.integralOperatorLp` bridge, dense test domains, IBP commutation |
| `Papers/arxiv_2107_00688/SlepianPolyComm.lean` | Split-kernel `SlepianPolyTerm` commutation specification on `L²([-G, G], dz)` |
| `Papers/arxiv_2107_00688/ThetaPotentials.lean` | §3 $\theta_0$–$\theta_6$, potentials `V₀`–`V₆`, limits, recursion discrepancy, Darboux zero-modes |
| `Papers/arxiv_2107_00688/BispectralTheta.lean` | Darboux eigenfunctions `ftilde₁`–`ftilde₄` and unconditional bispectrality `\eqref{eq1}`, `\eqref{eq2}` |
| `Papers/arxiv_2107_00688/KdvAlgebra.lean` | §4 `SmoothRightDecay`, `rightAntideriv`, KdV/master-symmetry Lie algebra |
| `Papers/arxiv_2107_00688/KdvPotentialsDecay.lean` | Polynomial decay bounds and exact `rightAntideriv` formulas for `V₃`–`V₆` |
| `Papers/arxiv_2107_00688/KdvMasterSymmetry.lean` | §4 evaluations $\tau_0(V_3), \tau_1(V_3), \tau_1(V_4), \tau_1(V_5), \tau_2(V_6)$ and non-vacuity |
| `Papers/arxiv_2107_00688/Examples12Algebra.lean` | §5.1–§5.2 symbolic Laurent/Slepian identities and commutator reductions |
| `Papers/arxiv_2107_00688/Examples12.lean` | §5.1 Example 1 (`K₁`, order 4) and §5.2 Example 2 (`K₂`, order 6) theorems & discrepancy disproofs |
| `Papers/arxiv_2107_00688/Example3.lean` | §5.3 Example 3 (`K₃`, order 10) kernel closed form, commutation, and non-vacuity |
| `Papers/arxiv_2107_00688/Example4Algebra.lean` | §5.4 `dDenom₄`, `ex4PertBiv`, `ex4DivLPolys`, `ex4NiceTerms`, and `ex4DivRes` reduction |
| `Papers/arxiv_2107_00688/Example4Kernel.lean` | §5.4 kernel `K₄` smoothness, `D₄`, and Christoffel–Darboux closed form |
| `Papers/arxiv_2107_00688/Example4Nice.lean` | §5.4 chunked equivalence `ex4_divOpScaled_eq_nice` |
| `Papers/arxiv_2107_00688/Example4CommEngine.lean` | Fast `CommState` telescoping engine and `[4 𝔸₁, K₄]` computation (`ex4_a1_comm_eq`) |
| `Papers/arxiv_2107_00688/Example4CommFiveStates.lean` | Cached `CommState` checkpoints for `4 𝔸₅` on `K₄` |
| `Papers/arxiv_2107_00688/Example4CommFive.lean` | Cached `(4 𝔸₅)^j` (`1 ≤ j ≤ 7`) commutator units |
| `Papers/arxiv_2107_00688/Example4CommLow.lean` | Cached `(4 𝔸₃)^j` and `(4 𝔸₁)^j` (`1 ≤ j ≤ 4`) commutator units |
| `Papers/arxiv_2107_00688/Example4Comm.lean` | Proof of `ex4_slepianPolyComm_eq_zero` for `\eqref{nice4}` |
| `Papers/arxiv_2107_00688/Example4.lean` | §5.4 `ex4DivOp`, `ex4NiceDiffOp`, `ex4_commutes`, and `\eqref{nice4}` `u_7` discrepancy disproofs |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2107_00688'
```
