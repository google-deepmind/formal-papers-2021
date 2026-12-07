# A note on using the mass matrix as a preconditioner for the Poisson equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chen Greif and Yunhui He, *"A note on using the mass matrix as a
preconditioner for the Poisson equation"* (`arXiv:2111.03191v1`).

## Formalization Notes

The following discrepancies in `mass_CG.tex` (`arXiv:2111.03191v1`,
Chen Greif and Yunhui He, *"A note on using the mass matrix as a preconditioner for the Poisson
equation"*) are recorded here alongside compiling witnesses on the exact discretized operators:

1. **Floor-rounded peak mode indices and coarse-mesh 3D minimum eigenvalue in Theorem 2.1
   (Equations (6)–(8), `mass_CG.tex:178, 185, 190, 251`)**:
   - **Maximum eigenvalue rounding**: Equations (6), (7), and (8) evaluate the numerator of
     `\kappa_p` at the floor-rounded integer mode indices `k = \lfloor 2 / (3h) \rfloor` (1D),
     `k = (\lfloor 1 / (2h) \rfloor, \lfloor 1 / (2h) \rfloor)` (2D), and
     `k = (\beta, \beta, \beta)` with `\beta = \lfloor \arccos(1/4) / (\pi h) \rfloor` (3D).
     Whenever `2/(3h) \in \mathbb{N}` (equivalently `n \equiv 2 \pmod 3`, hitting
     `\cos(\pi h k) = -1/2`) in 1D or `1/(2h) \in \mathbb{N}` (equivalently `n` odd, hitting
     `\cos(\pi h k) = 0`) in 2D, these formulas equal the exact spectral condition number
     `\kappa_2(T_d)` (`l2CondNumber_precondLaplacian1D_eq_paperKappaP1_of_mod_three`,
     `l2CondNumber_precondLaplacian2D_eq_paperKappaP2_of_odd`). On non-aligned grids, however, the
     ceiling index `\lceil \cdot \rceil` can lie closer to the continuous maximizer (`-1/2`, `0`,
     or `1/4`), causing the floor-indexed expression to underestimate `\kappa_2(T_d)`:
     - In 1D at `n = 3` (`h = 1/4`), `\lfloor 2/(3h) \rfloor = 2` yields
       `paperKappaP1 3 < \kappa_2(T_1(3))` (`paperKappaP1_lt_l2CondNumber_three`), because mode
       `k = 3` (`\cos(3\pi/4) = -\sqrt{2}/2`) has strictly larger eigenvalue than mode `k = 2`.
     - In 2D at `n = 2` (`h = 1/3`), `\lfloor 1/(2h) \rfloor = 1` yields
       `paperKappaP2 2 = 1 < 6/5 = \kappa_2(T_2(2))` (`paperKappaP2_lt_l2CondNumber_two`): here
       `\lambda_{(1,1)}(T_2(2)) = 25/18` is the minimum eigenvalue,
       `\lambda_{(2,2)}(T_2(2)) = 3/2` already gives ratio `27/25 > 1` (witnessed in
       `paperKappaP2_lt_l2CondNumber_two`), and
       `\lambda_{(1,2)}(T_2(2)) = \lambda_{(2,1)}(T_2(2)) = 5/3` achieves the true maximum, so
       `\kappa_2(T_2(2)) = (5/3)/(25/18) = 6/5`.
     - In 3D at `n = 1` (`h = 1/2`), `\beta = \lfloor \arccos(1/4) / (\pi/2) \rfloor = 0` yields
       `paperKappaP3 1 = 0`, whereas `T_3(1)` is a `1 \times 1` symmetric positive definite matrix
       with `\kappa_2(T_3(1)) = 1` (`paperKappaP3_eq_zero_and_l2CondNumber_one`).
   - **Coarse-mesh 3D minimum eigenvalue (`mass_CG.tex:251`)**: The proof states
     `\lambda_{\min}(T_3) = \frac{2}{9}(2 + \cos(\pi h))^3(1 - \cos(\pi h))`, attained at mode
     `k = (1, 1, 1)`. This holds for all `n \ge 6` (`h \le 1/7`, where `\cos(\pi h) > 9/10 >
     \sqrt{4/5}`, formalized in `iInf_precondLaplacian3DEig`), whereas for `2 \le n \le 5` mode
     `k = (n, n, n)` (`\cos(\pi h n) = -\cos(\pi h)`) has strictly smaller eigenvalue; for instance
     at `n = 2` (`h = 1/3`), `\lambda_{(2,2,2)}(T_3(2)) = 9/8 < 125/72 = \lambda_{(1,1,1)}(T_3(2))`
     (`precondLaplacian3DEig_two_last_lt_first`).
   - **Boundary-face extrema in the 3D proof (`mass_CG.tex:246`)**: On the boundary face `z = -1`,
     `g_2(x, y) = (2 + x)(2 + y)(4 - x - y)` on `[-1, 1]^2` is stated to have maximum
     `g_2(1/2, 1) = 75/4` and minimum `g_2(0, -1) = 10`, whereas `g_2(2/3, 2/3) = 512/27 > 75/4`
     and `g_2(-1, -1) = 6 < 10`. Since `512/27 < 6561/256 = (9/4)^4`, the global maximum of
     `f_3` on `[-1, 1]^3` is unaffected (`poly3D_boundary_faces`).
   - **Theorem 2.2 (`mass_CG.tex:262, 271, 280`)**: The expressions for `r_1, r_2, r_3` equal
     `\kappa_2(A_d) / \kappa_{p,d}` (`paperRatio1_eq_div`, `paperRatio2_eq_div`,
     `paperRatio3_eq_div`, requiring `n \ge 2` in 3D so `\beta \ge 1`), inheriting the same
     finite-grid discrepancy while converging to the exact asymptotic limits `8/3`, `9/2`, and
     `2^9/3^4` as `n \to \infty` (`tendsto_trueRatio1`, `tendsto_trueRatio2`,
     `tendsto_trueRatio3`).

2. **Sign of the logarithmic factor in the CG iteration estimate (`mass_CG.tex:299`)**:
   - Line 299 writes `k \approx \frac{1}{2} \log(\epsilon / 2) \sqrt{\kappa}` for the iteration
     count needed to achieve `\|x - x_k\|_A \le \epsilon`. For `0 < \epsilon < 2`,
     `\log(\epsilon / 2) < 0`; the positive iteration estimate is
     `cgTheoreticalIter \kappa \epsilon = \frac{1}{2} \log(2 / \epsilon) \sqrt{\kappa} =
     -\frac{1}{2} \log(\epsilon / 2) \sqrt{\kappa}` (`two_mul_cgRateFactor_pow_le_of_log_ratio`),
     and the minus signs cancel in the ratio `k / k_p = \sqrt{\kappa / \kappa_p}` at Equation (9)
     (`cgTheoreticalIter_div`).

3. **Mesh-step vs. grid-size monotonicity phrasing in Section 3 (`mass_CG.tex:322`)**:
   - Line 322 states that *"when $h$ increases, the ratio $r_d$ increases, but $r_d$ is bounded"*,
     whereas Table 1 increases `n \in \{8, 16, 32\}` (so `h = 1/(n+1)` decreases while `r_d`
     increases toward `8/3`, `9/2`, and `2^9/3^4`).

## Source & Attribution

- **Title**: *A note on using the mass matrix as a preconditioner for the Poisson equation*
- **Author(s)**: Chen Greif, Yunhui He
- **Copyright**: Copyright © 2021 Chen Greif, Yunhui He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03191 (`arXiv:2111.03191v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in this formalization are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional
axioms.

- **Covered**: All analytical definitions and results in Sections 1–2 (`mass_CG.tex:70-306`),
  including the 1D, 2D, and 3D finite-difference Dirichlet Laplacians `A_1, A_2, A_3`, the 1D
  linear finite element mass matrix `M` and scaled preconditioners `M_1 = h M`, `M_2 = M \otimes M`,
  `M_3 = h^{-1} M \otimes M \otimes M`, the preconditioned operators `T_d = M_d A_d` and their
  symmetric similarity transformations `M_d^{1/2} A_d M_d^{1/2}`, simultaneous orthogonal `DST-I`
  diagonalization, exact eigenvalues of `A_d` (Lemma 2.1), `M_d` (Lemma 2.2), and `T_d`
  (Theorem 2.1), exact condition numbers `\kappa_2(A_d) \to \infty` (Lemma 2.3), global polynomial
  extrema and sharp/aligned condition-number formulas for `T_d` (Theorem 2.1), condition-number
  ratios `r_1, r_2, r_3` and their mesh-refinement limits `8/3`, `9/2`, and `2^9 / 3^4`
  (Theorem 2.2), Conjugate Gradient energy-norm convergence bounds, theoretical iteration-count
  ratios `k / k_p = \sqrt{\kappa / \kappa_p} = \sqrt{r}`, and analytical verification of the
  Section 3 spectral clustering (`n = 32`, `1,024 \times 1,024`) and grid parameters.
- **Boundary**: Floating-point numerical experiments and empirical iteration tables/plots in
  Section 3 (`mass_CG.tex:309-380`) are outside the analytical theorem scope beyond the exact
  spectral bounds, mode indices, and matrix dimensions verified in `CGConvergence.lean`.

## Module Map

- `Papers/arxiv_2111_03191/Operators.lean`: uniform mesh step `h = 1/(n+1)`, operators `A_d`, `M`,
  `M_d`, `T_d = M_d A_d`, symmetric square-root similarity transforms `M_d^{1/2} A_d M_d^{1/2}`,
  3D `DST-I` diagonalization, and the `ℓ₂` condition-number formula.
- `Papers/arxiv_2111_03191/Spectrum.lean`: exact eigenvalues of `A_d` (Lemma 2.1), `M_d`
  (Lemma 2.2), `T_d` (Theorem 2.1), and `\kappa_2(A_d) \to \infty` (Lemma 2.3).
- `Papers/arxiv_2111_03191/ConditionNumber.lean`: polynomial extrema on `[-1, 1]^d`, exact minimum
  eigenvalues of `T_d`, condition-number formulas (Theorem 2.1), sharp bounds, grid-alignment
  theorems, and coarse-mesh witnesses.
- `Papers/arxiv_2111_03191/ConditionRatio.lean`: condition-number ratios `r_1, r_2, r_3` and
  asymptotic limits `8/3`, `9/2`, `2^9 / 3^4` (Theorem 2.2).
- `Papers/arxiv_2111_03191/CGConvergence.lean`: CG energy-norm convergence rates, theoretical
  iteration-count ratio `k / k_p = \sqrt{r}`, and Section 3 spectral clustering and grid checks.
- `## Formalization Notes`: statement discrepancies and compiling counterexamples.
