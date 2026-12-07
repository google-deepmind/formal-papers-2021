# Formalization of `arXiv:2111.03190` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Chen Greif and Yunhui He**, *"A closed-form multigrid smoothing factor for an additive Vanka-type smoother applied to the Poisson equation"* (`arXiv:2111.03190`, `mass_Vanka.tex`).

All theorems and definitions in this development are formalized inside `namespace Papers.arxiv_2111_03190` and verified completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Scope & Coverage

- **Analytical Definitions, Stencils, Symbols, and Theorems (Sections 1–4)**: Every compiled definition, finite-difference/FEM-mass stencil, local patch matrix and explicit inverse, relative Fourier quadratic form, closed-form optimal LFA smoothing factor theorem (Theorems 3.1–3.7, plus the 1D and 2D damped Jacobi baselines from Table 1), comparison remarks (Remarks 3.1 and 3.2), and the general two-grid error-propagation operator and LFA convergence factor (Definition 4.1) are formalized and proved under standard Lean axioms.
- **Typographical Discrepancies in the Source**: Three formula typos in `mass_Vanka.tex` (the $e^{-\iota 2\theta}$ coefficient in eq. ``, the Jacobi scaling $M_J = \frac{6}{h^2} I$ on line 773, and the repeated $(2 + \cos\theta_2)$ factor on line 804) are amended in the main theorems and witnessed by compiling counterexamples; see `## Formalization Notes`.
- **Numerical Experiments Boundary (Section 4)**: Section 4 reports floating-point numerical sampling experiments on a $64$-point grid ($h = 1/64$) in Table 2 and Figures 2–4 (whose `.eps`/`.pdf` plot files are not included in the arXiv source archive). While the general two-grid error operator `twoGridErrorOp`, the LFA two-grid convergence factor `lfaTwoGridFactor` (Definition 4.1), and all exact rational optimal relaxation parameters $\omega_{\mathrm{opt}}$ in Table 2 are formalized, the empirical grid-sampled floating-point table entries and missing plot figures are not formalized.

## Module Structure

- [`Papers/arxiv_2111_03190.lean`](Papers/arxiv_2111_03190/): Root umbrella module re-exporting all five formalization files.
- [`Papers/arxiv_2111_03190/Defs.lean`](Papers/arxiv_2111_03190/Defs.lean): Additive Vanka operator `vankaOperator`, bridge `vankaOperator_eq_additiveSchwarzPrecondInv` to `Matrix.additiveSchwarzPrecondInv`, single-step relaxation error operator `relaxationErrorOp`, two-grid error operator `twoGridErrorOp`, low/high LFA frequency regions `lfaLowFreq` / `lfaHighFreq`, LFA smoothing and two-grid factors (`lfaSmoothingFactor`, `lfaScalarSmoothingFactor`, `lfaOptSmoothingFactor`, `lfaTwoGridFactor`), minimax optimization theorem `lfaScalarSmoothingFactor_opt`, and cosine-coordinate characterization of `lfaHighFreq d` (`cos_mem_lfaHighFreq_domain`, `exists_mem_lfaHighFreq_cos_eq`).
- [`Papers/arxiv_2111_03190/OneDim.lean`](Papers/arxiv_2111_03190/OneDim.lean): 1D Laplacian stencil/symbol (`laplaceStencil1D`, `laplaceSymbol1D`), 1D damped Jacobi (`jacobi1D_opt_smoothing_factor`), 1D element-wise Vanka patch matrix/inverse, relative Fourier quadratic form, stencil, linear FEM mass relation (`vankaElemStencil1D_eq_smul_femMassStencil1D`), Theorem 3.1 (`vankaElem1D_opt_smoothing_factor`), and 1D vertex-wise Vanka patch matrix/inverse, symbol, stencil, and Theorem 3.2 (`vankaVert1D_opt_smoothing_factor`).
- [`Papers/arxiv_2111_03190/TwoDim.lean`](Papers/arxiv_2111_03190/TwoDim.lean): 2D Laplacian stencil/symbol (`laplaceStencil2D`, `laplaceSymbol2D`), Figure 1 patch node layouts (`elemPatchNodes2D`, `vertPatchNodes2D`), 2D damped Jacobi (`jacobi2D_opt_smoothing_factor`), 2D element-wise Vanka patch matrix/inverse, symbol, stencil, bilinear FEM mass connection (`vankaElemStencil2D_eq`), Theorems 3.3 and 3.4 (`vankaElem2D_opt_smoothing_factor`, `femMass2D_opt_smoothing_factor`), 2D vertex-wise Vanka patch matrix/inverse, symbol, stencil, Theorem 3.5 (`vankaVert2D_opt_smoothing_factor`), and Remark 3.1 (`remark_2d_elem_vs_vert_comparison`).
- [`Papers/arxiv_2111_03190/ThreeDim.lean`](Papers/arxiv_2111_03190/ThreeDim.lean): 3D Laplacian symbol (`laplaceSymbol3D`), tensor-product scaled mass stencil `massStencil3D` and symbol `massSymbol3D`, Theorem 3.6 (`jacobi3D_opt_smoothing_factor`), Theorem 3.7 (`mass3D_opt_smoothing_factor`), and Remark 3.2 (`tensorVertStencil3D`, `tensorVertSymbol3D`, `remark_3d_tensor_vert_vs_mass`).
- [`Papers/arxiv_2111_03190/ErrataCounterexamples.lean`](Papers/arxiv_2111_03190/ErrataCounterexamples.lean): Compiling counterexamples (`counterexample_vertSymbol1D_printed`, `counterexample_jacobi3D_scaling`, `counterexample_mass3D_repeated_theta2`) for the three formalization notes.

## Statement Correspondence

| Source Reference (`mass_Vanka.tex`) | Lean Declaration (`Papers.arxiv_2111_03190.*`) | Result |
|:--- |:--- |:--- |
| Section 2, eq. `` | `vankaOperator`, `vankaOperator_eq_additiveSchwarzPrecondInv` | Additive Vanka operator $M = \sum_i V_i^T W_i A_i^{-1} V_i$ and bridge to `Matrix.additiveSchwarzPrecondInv` |
| Section 2, eq. `` | `relaxationErrorOp` | Single-step relaxation error operator $S = I - \omega M A_h$ |
| Section 2, Figure 1 (``) | `elemPatchNodes2D`, `vertPatchNodes2D` | 4-node element-wise and 5-node vertex-wise patch layouts |
| Section 3, Definition 3.1 (``) | `lfaLowFreq`, `lfaHighFreq`, `lfaSmoothingFactor`, `lfaScalarSmoothingFactor`, `lfaOptSmoothingFactor` | LFA frequency regions and optimal smoothing factor $\mu_{\mathrm{opt}} = \inf_\omega \mu(\omega)$ |
| Section 3.1, Table 1 & line 354 | `jacobi1D_opt_smoothing_factor` | 1D damped Jacobi: $\omega_{\mathrm{opt}} = 2/3$, $\mu_{\mathrm{opt}} = 1/3$ |
| Section 3.1.1, Theorem 3.1 (``) | `vankaElem1D_opt_smoothing_factor` | 1D element-wise Vanka: $\omega_{\mathrm{opt}} = 12/17$, $\mu_{e,\mathrm{opt}} = 1/17$ |
| Section 3.1.2, Theorem 3.2 (``) | `vankaVert1D_opt_smoothing_factor` | 1D vertex-wise Vanka: $\omega_{\mathrm{opt}} = 81/104$, $\mu_{v,\mathrm{opt}} = 1/26$ |
| Section 3.2, Table 1 & line 580 | `jacobi2D_opt_smoothing_factor` | 2D damped Jacobi: $\omega_{\mathrm{opt}} = 4/5$, $\mu_{\mathrm{opt}} = 3/5$ |
| Section 3.2.1, Theorem 3.3 (``) | `vankaElem2D_opt_smoothing_factor` | 2D element-wise Vanka: $\omega_{\mathrm{opt}} = 24/25$, $\mu_{e,\mathrm{opt}} = 7/25$ |
| Section 3.2.1, eq. `` & Theorem 3.4 (``) | `vankaElemStencil2D_eq`, `femMass2D_opt_smoothing_factor` | $M_e = \frac{3}{8} M_{fe} + \frac{h^2}{8} \mathcal{I}$; 2D bilinear FEM mass relaxation: $\omega_{\mathrm{opt}} = 3/4$, $\mu_{fe,\mathrm{opt}} = 1/3$ |
| Section 3.2.2, Theorem 3.5 (``) & Remark 3.1 | `vankaVert2D_opt_smoothing_factor`, `remark_2d_elem_vs_vert_comparison` | 2D vertex-wise Vanka: $\omega_{\mathrm{opt}} = 20/23$, $\mu_{v,\mathrm{opt}} = 9/23$; 2D vs 1D patch comparison |
| Section 3.3, Theorem 3.6 (``) | `jacobi3D_opt_smoothing_factor` | 3D damped Jacobi: $\omega_{\mathrm{opt}} = 6/7$, $\mu_{J,\mathrm{opt}} = 5/7$ |
| Section 3.3, Theorem 3.7 (``) & Remark 3.2 | `mass3D_opt_smoothing_factor`, `remark_3d_tensor_vert_vs_mass` | 3D trilinear FEM mass relaxation: $\omega_{\mathrm{opt}} = 729/848$, $\mu_{m,\mathrm{opt}} = 131/212$ |
| Section 4, Definition 4.1 (``) | `twoGridErrorOp`, `lfaTwoGridFactor` | Two-grid error-propagation operator $E$ and LFA two-grid convergence factor $\rho$ |

## Formalization Notes

The notes below record typographical discrepancies identified in the compiled LaTeX source `mass_Vanka.tex` (`arXiv:2111.03190`) during formalization, together with their mathematical resolutions and compiling counterexamples in `Papers/arxiv_2111_03190/ErrataCounterexamples.lean`.

1. **Coefficient of $e^{-\iota 2\theta}$ in the 1D vertex-wise Vanka symbol (Section 3.1.2, eq. ``, `mass_Vanka.tex`, line 398)**
   - **Printed statement**: Equation `` writes
     $$\widetilde{M} = \widetilde{V}^T \widetilde{W} \Phi^T A_i^{-1} \Phi \widetilde{V} = \frac{h^2}{12}\left(10 + 4e^{\iota\theta} + 4e^{-\iota\theta} + e^{\iota 2\theta} + 4e^{-\iota 2\theta}\right),$$
     with coefficient $4$ rather than $1$ on the $e^{-\iota 2\theta}$ term.
   - **Discrepancy and counterexample**: Direct evaluation of the Hermitian quadratic form $\widetilde{V}^T \widetilde{W} \Phi^H A_i^{-1} \Phi \widetilde{V}$ (and the discrete Fourier transform of the symmetric five-point stencil $M_v = \frac{h^2}{12}\begin{bmatrix} 1 & 4 & 10 & 4 & 1 \end{bmatrix}$ in eq. ``, line 403) yields coefficient $1$ on $e^{-\iota 2\theta}$, giving $\frac{h^2}{6}(5 + 4\cos\theta + \cos(2\theta))$, which is used in the proof of Theorem 3.2 (line 424). At $h = 1 > 0$ and $\theta = \pi/4$, the printed right-hand side differs from the true symbol by $\frac{1}{4}e^{-\iota \pi/2} = -\frac{\iota}{4} \neq 0$; see `Papers.arxiv_2111_03190.counterexample_vertSymbol1D_printed`.
   - **Formalization**: `Papers.arxiv_2111_03190.vankaVertSymbol1D` and `vankaVertSymbol1D_eq_quadForm` in `Papers/arxiv_2111_03190/OneDim.lean` use the corrected symmetric symbol.

2. **Scaling factor in the 3D damped Jacobi preconditioner $M_J$ (Section 3.3, `mass_Vanka.tex`, line 773)**
   - **Printed statement**: Line 773 defines $M_J = \frac{6}{h^2} I$ as the point-wise Jacobi preconditioner for the 3D seven-point Laplacian $\widetilde{A}_h = \frac{2}{h^2}(3 - \cos\theta_1 - \cos\theta_2 - \cos\theta_3)$, and line 785 writes $\widetilde{M}_J \widetilde{A}_h = \frac{1}{3}(3 - \cos\theta_1 - \cos\theta_2 - \cos\theta_3)$.
   - **Discrepancy and counterexample**: Because the diagonal of the 3D finite-difference Laplacian is $\frac{6}{h^2} I$, its inverse is $D^{-1} = \frac{h^2}{6} I$ rather than $\frac{6}{h^2} I$. Using $M_J = \frac{6}{h^2} I$ gives $\widetilde{M}_J \widetilde{A}_h = \frac{12}{h^4}(3 - \cos\theta_1 - \cos\theta_2 - \cos\theta_3)$, which at $h = 1 > 0$ and $\boldsymbol{\theta} = (\pi, \pi, \pi)$ equals $72 \neq 2$; see `Papers.arxiv_2111_03190.counterexample_jacobi3D_scaling`.
   - **Formalization**: `Papers.arxiv_2111_03190.jacobiSymbol3D` (`h ^ 2 / 6`) and `jacobi3D_opt_smoothing_factor` in `Papers/arxiv_2111_03190/ThreeDim.lean` use the inverse diagonal scaling $M_J = \frac{h^2}{6} I$, under which Theorem 3.6 holds verbatim.

3. **Repeated $(2 + \cos\theta_2)$ factor in the display formula for $T = \widetilde{M}_3 \widetilde{A}_h$ (Section 3.3, proof of Theorem 3.7, `mass_Vanka.tex`, line 804)**
   - **Printed statement**: Line 804 displays
     $$T = \widetilde{M}_3 \widetilde{A}_h = \frac{2}{27}(2 + \cos\theta_1)(2 + \cos\theta_2)(2 + \cos\theta_2)(3 - \cos\theta_1 - \cos\theta_2 - \cos\theta_3),$$
     repeating $(2 + \cos\theta_2)$ in place of $(2 + \cos\theta_3)$ before immediately writing $g(x,y,z) = \frac{2}{27}(2+x)(2+y)(2+z)(3-x-y-z)$ on line 807.
   - **Discrepancy and counterexample**: At $\boldsymbol{\theta} = (0, 0, \pi)$, the printed product evaluates to $12/27$ whereas the true symbol product evaluates to $4/27$; see `Papers.arxiv_2111_03190.counterexample_mass3D_repeated_theta2`.
   - **Formalization**: `Papers.arxiv_2111_03190.massSymbol3D` and `mass3D_opt_smoothing_factor` in `Papers/arxiv_2111_03190/ThreeDim.lean` use the symmetric three-variable product `(2 + cos θ₁)(2 + cos θ₂)(2 + cos θ₃)`.

## Source & Attribution

- **Title**: *A closed-form multigrid smoothing factor for an additive Vanka-type smoother applied to the Poisson equation*
- **Author(s)**: Chen Greif, Yunhui He
- **Copyright**: Copyright © 2021 Chen Greif, Yunhui He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03190 (`arXiv:2111.03190v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
