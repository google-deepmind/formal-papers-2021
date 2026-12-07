# Full Operator Preconditioning and the Accuracy of Solving Linear Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stephan Mohr, Yuji Nakatsukasa, and Carolina Urzúa-Torres,
*Full operator preconditioning and the accuracy of solving linear systems* (`arXiv:2105.07963v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: Full operator preconditioning and the accuracy of solving linear systems
- **Authors**: Stephan Mohr, Yuji Nakatsukasa, Carolina Urzúa-Torres
- **Copyright**: Copyright © 2024 Stephan Mohr, Yuji Nakatsukasa, Carolina Urzúa-Torres (retained
  under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2105.07963 (`arXiv:2105.07963v1`; published in *IMA Journal
  of Numerical Analysis*, 24 January 2024, DOI https://doi.org/10.1093/imanum/drad104)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of
  CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2105_07963/` and
  `Papers/arxiv_2105_07963.lean`) is an AI-generated adaptation of `arXiv:2105.07963v1`,
  translating the paper's mathematical definitions, constructions, lemmas, propositions, theorems,
  and corollaries into machine-checked Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Coverage

Formalizes the mathematical theory across Sections 1–5 of `arXiv:2105.07963v1` (compiled TeX
`main_plain.tex`):

1. `Papers/arxiv_2105_07963/Basic.lean` (Sections 1 & 2): Petrov–Galerkin discretization, error
   splitting into discretization and numerical error, FOP equivalence to adjoint-preconditioned
   test/trial bases, matrix preconditioning rounding-error barrier (`κ₂(L)` sharpness and
   unitary-diagonal witness), diagonal-preconditioning exception, and operator-norm inheritance.
2. `Papers/arxiv_2105_07963/Interpolation.lean` (Section 3): polynomial interpolation matrices,
   basis-change FOP (`V_n = M_n C_n`), exponential conditioning lower bound `2^(n - 2) ≤ κ₂(M_n)`
   for monomial Vandermonde matrices on `[-1, 1]` versus `κ₂(V_n) = √2` for Chebyshev Vandermonde
   matrices, Sobolev `H¹(-1, 1)` point-evaluation dual norm bounds, and Section 3 notes/repairs.
3. `Papers/arxiv_2105_07963/Spectral.lean` (Section 4.1–4.2): `N`-th order linear differential
   operators, Chebyshev Galerkin systems, banded Chebyshev multiplication matrices, and
   ultraspherical differentiation `D_λ` and conversion `S_λ` matrices.
4. `Papers/arxiv_2105_07963/SpectralFOP.lean` (Section 4.2–4.3): Olver–Townsend ultraspherical
   spectral assembly and right preconditioning, continuous Hilbert-space FOP preconditioners
   `R_l` and `R_r`, and the Section 4.3 lower-order term shift identity.
5. `Papers/arxiv_2105_07963/HermiteMass.lean` (Section 5.2): cubic Hermite reference shape
   functions, block-tridiagonal mass matrix `M_n`, positive definiteness, the Section 5.2
   `prop:condM` counterexample at `n = 17`, and the repaired uniform bound `κ₂(M_n) ≤ 210`.
6. `Papers/arxiv_2105_07963/HermiteBasis.lean` (Section 5.2): global `C¹` piecewise cubic
   Hermite finite-element basis `φ_{k, a} ∈ H²₀(-1, 1)`, exact `L²(-1, 1)` Gram matrix
   identification `⟪φ_p, φ_q⟫ = M_n`, and linear independence in `L²(-1, 1)` and `H²₀(-1, 1)`.
7. `Papers/arxiv_2105_07963/FEMPrecond.lean` (Section 5.1–5.2): fourth-order weak forms on
   `H²₀(-1, 1)`, biharmonic coercivity, and the continuous boundary-corrected four-fold integration
   preconditioner `R : L²(-1, 1) →L[ℝ] H²₀(-1, 1)`.
8. `Papers/arxiv_2105_07963/FEM.lean` (Section 5.2–5.3): weak-derivative and a.e. bridges
   for `(R v)''` and `(R v)'''`, compactness of the lower-order perturbation `K` (Remark 5.5),
   exact operator decomposition `a(w, R v) = ⟪w, (I + K) v⟫_{L²}` (`eq:LRpertI`), and
   mesh-independent conditioning (`thm:Cond`, `biharmonic_fop_cond_le`, `cor_IKrev`,
   `fourthOrder_fop_cond_le`).

## Formalization Notes

During formalization of `arXiv:2105.07963v1` (`main_plain.tex`),
four minor statement discrepancies were found, verified via machine-checked counterexamples, and
repaired cleanly:

1. **Chebyshev Interpolation Nodes (`eq:chebpts`, `main_plain.tex:764-771`, `arXiv:2105.07963v1`)**:
   The text prints $x_j = \cos\left(\frac{2j - 1}{2(n + 1)}\right)$ and states
   $\kappa(\mathbf{L}_{T(n)}) = \sqrt{2}$ for all $n \in \mathbb{N}$ (omitting $\pi$, writing
   denominator $2(n + 1)$ instead of $2n$, and including $n = 1$).
   - Counterexample: `Papers.arxiv_2105_07963.erratum_chebpts_formula_refutation`
     (`Papers/arxiv_2105_07963/Interpolation.lean`) verifies $T_1(\cos(1/4)) \ne 0$,
     $T_2(\cos(1/6)) \ne 0$, $\kappa_2 > \sqrt{2}$ at $n = 2$ for both the literal formula and the
     denominator-$2(n + 1)$ variant, and $\kappa_2(\mathbf{L}_{T(1)}) = 1 \ne \sqrt{2}$.
   - Repaired formalization: `Polynomial.chebyshevTZero`
     (`PaperLib/NumericalAnalysis/Approximation/ChebyshevCollocation.lean`),
     `interpMatrix_chebyshevT_eq_chebyshevVandermonde`, `l2CondNumber_interpMatrix_chebyshevT`
     ($\kappa_2(\mathbf{L}_{T(n)}) = \sqrt{2}$ for $n \ge 2$), and
     `l2CondNumber_interpMatrix_chebyshevT_one` ($\kappa_2(\mathbf{L}_{T(1)}) = 1$).

2. **Interpolation Matrix Norm Bound (Section 3.3, `main_plain.tex:937-954`, `arXiv:2105.07963v1`)**:
   Line 950 states $\|\mathbf{L}_\phi\|_2 \le \alpha \max_{1 \le l \le n} \|\phi_l\|_{H^1(-1, 1)}$;
   summing Cauchy–Schwarz over $j, k \in \{1, \dots, n\}$ requires a dimensional factor $\sqrt{n}$
   (with $\ell^2$-sum norm) or $n$ (with $\max_l$).
   - Counterexample: `Papers.arxiv_2105_07963.erratum_interp_norm_bound_missing_n`
     (`Papers/arxiv_2105_07963/Interpolation.lean`).
   - Repaired formalization: `Papers.arxiv_2105_07963.l2_opNorm_diracMatrix_le_sqrt_sum_sq` and
     `Papers.arxiv_2105_07963.l2_opNorm_diracMatrix_le_nat_mul_sup`.

3. **Ultraspherical FOP Leading-Order Identity (Section 4.3, `main_plain.tex:1324-1331`,
   `arXiv:2105.07963v1`)**:
   Line 1327 writes $\mathcal{R}_l \frac{d^N}{dx^N} \mathcal{R}_r = \mathcal{I}$ on $L^2(\rho^{(0)})$;
   because $\ker(d^N/dx^N) = \mathbb{P}_{N-1}$ and $\mathcal{R}_r(T_k)$ shifts degree down by $N$
   under differentiation, $\mathcal{R}_l \frac{d^N}{dx^N} \mathcal{R}_r$ is the left shift by $N$
   ($T_k \mapsto 0$ for $k < N$, $T_k \mapsto T_{k-N}$ for $k \ge N$).
   - Exact characterization and counterexample: `Papers.arxiv_2105_07963.rl_derivN_rr_chebyshevT`
     and `Papers.arxiv_2105_07963.erratum_rl_derivN_rr_ne_id`
     (`Papers/arxiv_2105_07963/SpectralFOP.lean`).

4. **Cubic Hermite Mass Matrix Conditioning (`prop:condM`, `main_plain.tex:1622-1660`,
   `arXiv:2105.07963v1`)**:
   Proposition 5.1 claims $\kappa(\mathbf{M}) \le 39 \frac{1 + \delta}{1 - \delta} \approx 174.82$
   with $\delta = \frac{3 + \sqrt{13/3}}{8}$. Interior block rows have two off-diagonal blocks
   (giving Gerschgorin radius $2\delta > 1$), and Rayleigh quotients show
   $\kappa_2(\mathbf{M}_n) \ge \frac{210 n - 54}{n + 3} \to 210$, exceeding the claimed bound for
   all $n \ge 17$.
   - Counterexample: `Papers.arxiv_2105_07963.rayleigh_lowerBound_l2CondNumber_hermiteMassMatrix`
     and `Papers.arxiv_2105_07963.erratum_prop_condM_gt`
     (`Papers/arxiv_2105_07963/HermiteMass.lean`).
   - Repaired uniform bound: `Papers.arxiv_2105_07963.prop_condM_repaired`
     ($\kappa_2(\mathbf{M}_n) \le 210$ for all $n \in \mathbb{N}$), which feeds
     `Papers.arxiv_2105_07963.biharmonic_fop_cond_le` ($\kappa_2(\tilde{\mathbf{L}}_{1h}) \le 210$).

Note also that numerical experiments and empirical figures (`gmres_performance.png`, `figure31.pdf`,
`condition-number.png`, `nonpreconditioned-simple-example.png`, `relative_error_1.png`,
`comparison-condition-number.png`, `relative_error_2.png`) report MATLAB/Chebfun plots and are
empirical illustrations rather than theorem statements.
