# On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs (`arXiv:2111.05616v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, decompositions, structural theorems,
application examples, and iterative Krylov solver theory in:

> Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld,
> *On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from Dissipative
> Hamiltonian DAEs*, `arXiv:2111.05616v3`, 2022 (published in *SIAM Journal on Scientific
> Computing*, 2022, DOI: `10.1137/21m1458594`).

All mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries in
Sections 1–5 and the structural/matrix results of Sections 6.1–6.3 of the compiled manuscript
(`glms.tex`) are formalized with zero `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2111_05616`. Empirical MATLAB/IFISS runtime tables and convergence
plots in Section 6 are benchmark reports outside mathematical theorem scope, while the exact
block matrix structures and convergence bounds referenced there are formally proved. Two minor
statement discrepancies in the source manuscript—the missing real-field restriction for Widlund's
even/odd optimality and Chebyshev bound (`§5.1`, Table 1) and the sign of $J_{22} - R_{22}$ in
Example 3.4—are verified via concrete Lean counterexamples and sharp theorems in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs*
- **Author(s)**: Candan Güdücü, Jörg Liesen, Volker Mehrmann, Daniel B. Szyld
- **Copyright**: Copyright © 2021–2022 Candan Güdücü, Jörg Liesen, Volker Mehrmann, Daniel B. Szyld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05616 (`arXiv:2111.05616v3`); arXiv `math.NA`; published in *SIAM Journal on Scientific Computing* (DOI: https://doi.org/10.1137/21m1458594)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Defs.lean`](Papers/arxiv_2111_05616/Defs.lean): Section 1 Hermitian/skew-Hermitian splitting $A = H + S$
  (equation (1.1)), accretivity bridges, invertibility of matrices with $H > 0$, Bendixson's
  eigenvalue rectangle, Section 2 `DHDAESystem` (equations (2.1)–(2.4)),
  energy-dissipation balance, implicit midpoint discretization (equations (4.1)–(4.2)),
  and the $\tau \to 0$ limit $H \to E$, $S \to 0$.
- [`StaircaseDAE.lean`](Papers/arxiv_2111_05616/StaircaseDAE.lean): Section 2 five-block unitary staircase decomposition
  (Lemma 1, equations (2.5)–(2.6)).
- [`StaircaseRegularity.lean`](Papers/arxiv_2111_05616/StaircaseRegularity.lean): Unitary block-dimension invariance
  (`dims_unique`) and pencil regularity equivalence with $n_5 = 0$ and forward IVP uniqueness.
- [`StaircaseIndex.lean`](Papers/arxiv_2111_05616/StaircaseIndex.lean): Differentiation index
  `DHDAESystem.diffIndex : WithTop ℕ` defined via the Weierstrass canonical form largest Jordan
  block at $\infty$ (`⊤` when irregular), equivalence with the Drazin index of
  $(\lambda E - (J - R))^{-1} E$, proof of the `[AchAM21, Cor. 1]` staircase index trichotomy
  (`0`, `1`, `2`), and concrete `Fin` witnesses.
- [`Examples.lean`](Papers/arxiv_2111_05616/Examples.lean): Section 3 Case 1 ($E > 0$, index `0`), Example 3.1
  (equations (3.1)–(3.2), Section 6.1 multi-body system, and trajectory equivalence),
  and Example 3.2 (equation (3.3), poroelasticity).
- [`ExamplesCaseTwo.lean`](Papers/arxiv_2111_05616/ExamplesCaseTwo.lean): Section 3 Case 2 (equation (3.4), index `1`
  and `R₂₂` sharpness), Example 3.3 (Figure 1, five-state RLC circuit),
  Example 3.4 (equation (3.5), stabilized Stokes and sign check), and Section 6.2
  (`stokesSaddleMatrix`).
- [`ExamplesCaseThree.lean`](Papers/arxiv_2111_05616/ExamplesCaseThree.lean): Section 3 Case 3 (index `2`), Example 3.5
  (equation (3.6), constructive Householder QR staircase reduction), and Example 3.6
  (constructive SVD reduction to equation (3.7)).
- [`SplitStaircase.lean`](Papers/arxiv_2111_05616/SplitStaircase.lean): Section 4 simultaneous unitary split staircase
  form (Lemma 2, equation (4.3)) via spectral rank splitting and inductive SVD.
- [`SchurReduction.lean`](Papers/arxiv_2111_05616/SchurReduction.lean): Sections 4.1–4.2 Cauchy eigenvalue interlacing and
  successive Schur complement reduction (Lemma 3).
- [`SchurPositivity.lean`](Papers/arxiv_2111_05616/SchurPositivity.lean): Example 4.1 (unstabilized Stokes staircase Schur
  complement), Corollary 1 (Schur positivity of every block Schur complement), Section 6.3
  (linearized Navier–Stokes system), and a three-block singular `Fin 4` staircase witness.
- [`HSSIteration.lean`](Papers/arxiv_2111_05616/HSSIteration.lean): Section 5 Hermitian/skew-Hermitian splitting (HSS)
  iteration, Cayley contraction bound $\|(\alpha I - H)(\alpha I + H)^{-1}\|_2 < 1$, and
  unconditional Bai–Golub–Ng convergence.
- [`HPreconditioning.lean`](Papers/arxiv_2111_05616/HPreconditioning.lean): Section 5 left-preconditioned system
  $(I + K) x = \hat{b}$ ($K = H^{-1} S$), Krylov space coincidence, $H$-adjoint, `IsHNormalOne`,
  and $H$-unitary spectral diagonalization.
- [`HLanczos.lean`](Papers/arxiv_2111_05616/HLanczos.lean): Section 5 three-term $H$-orthonormal Lanczos decomposition
  (equation (5.2)) and shifted tridiagonal matrix $\tilde{T}_{k+1,k}$.
- [`WidlundSolver.lean`](Papers/arxiv_2111_05616/WidlundSolver.lean): Section 5.1 Petrov–Galerkin characterization and
  Lanczos tridiagonal reduction over `[RCLike 𝕜]`, real even/odd Conjugate Gradient equivalence,
  $H$-energy optimality, Chebyshev error bounds (5.3), and the `Fin 3` complex counterexample.
- [`RapoportSolver.lean`](Papers/arxiv_2111_05616/RapoportSolver.lean): Section 5.2 Rapoport's minimal-residual method
  (equation (5.4)), Lanczos least-squares normal equations, $B$-orthogonality, and the
  nine-step $H^{-1}$-residual optimality chain (5.5).
- [`FreundRuscheweyh.lean`](Papers/arxiv_2111_05616/FreundRuscheweyh.lean): Section 5.2 self-contained proof of the
  Freund–Ruscheweyh minimax polynomial theorem on $1 + i[-\lambda, \lambda]$ and Rapoport's
  geometric convergence bound (5.6) over $\mathbb{C}$ and $\mathbb{R}$.
- [`RapoportGMRES.lean`](Papers/arxiv_2111_05616/RapoportGMRES.lean): Section 5.3 left-preconditioned GMRES (`L-GMRES`),
  equations (5.7)–(5.8), Table 1 summary, and the joint four-solver `Fin 2` implicit-midpoint
  witness.

## Formalization Notes

Two minor source discrepancies are logged below and proved under standard Lean axioms:

1. **Widlund optimality and Chebyshev bound (`§5.1`, Table 1)**:
   `Papers.arxiv_2111_05616.exists_complex_widlund_counterexample_fin_three` exhibits a $3 \times 3$
   complex system with $H = I_3 > 0$, $S = -S^*$, and $\sigma(K) \subseteq i[-10, 10]$ violating
   both the even-step $H$-norm minimization formula and (5.3) at step $2k = 2$;
   the real-matrix optimality and Chebyshev bounds are proved for `ℝ`-valued $H, S, b$ in
   [`WidlundSolver.lean`](Papers/arxiv_2111_05616/WidlundSolver.lean).
2. **Sign of $J_{22} - R_{22}$ in Example 3.4 (`§3`)**:
   `Papers.arxiv_2111_05616.stokesStab_J₂₂_sub_R₂₂_eq_and_ne` verifies that
   equation (3.5) gives $J_{22} - R_{22} = 0 - (-C) = C$ rather than $-C$
   (invertibility and index `1` remain unchanged).

Paper: Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld, *On Non-Hermitian
Positive (Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs*,
`arXiv:2111.05616v3` (DOI: `10.1137/21m1458594`).

### 1. Real vs. Complex Hypothesis in Widlund's Optimality Formula and Chebyshev Bound

- **Compiled source location**: `glms.tex`, Section 5.1 (including equation (5.3)) and Table 1.
- **Source statement**: Throughout Section 1 and Section 5, system matrices are stated over
  $\mathbb{C}^{n,n}$ with $A = H + S$, $H = H^* > 0$, $S = -S^*$, $K = H^{-1} S$, and
  $\hat{b} = H^{-1} b$. Within this complex setting, Section 5.1 and Table 1 state that the
  even and odd subsequences of Widlund's iterates satisfy
  $$\|x - x_{2k}^W\|_H = \min_{z \in (I - K)\mathcal{K}_{2k}(K, \hat{b})} \|x - z\|_H$$
  (and analogously for $x_{2k+1}^W$) together with the Chebyshev convergence bound
  $$\frac{\|x - x_{2k}^W\|_H}{\|x\|_H} \le
    2 \left(\frac{\sqrt{1 + \lambda^2} - 1}{\sqrt{1 + \lambda^2} + 1}\right)^k$$
  whenever the purely imaginary eigenvalues of $K$ lie in $i[-\lambda, \lambda]$ ($\lambda > 0$),
  citing Hageman, Luk, and Young (1980), Eisenstat (1983), and Szyld and Widlund (1993,
  Theorem 4.2).
- **Mathematical note**: The cited results of Widlund (1978), Hageman--Luk--Young (1980),
  Eisenstat (1983), and Szyld--Widlund (1993) are formulated for real matrices
  $H, S \in \mathbb{R}^{n,n}$ ($H = H^T > 0$, $S = -S^T$) and real right-hand sides
  $b \in \mathbb{R}^n$. Over $\mathbb{R}$, skew-symmetry implies $v^T S v = 0$ for every real
  vector $v$, so the Lanczos tridiagonal matrix $T_{k,k} = V_k^T S V_k$ has zero diagonal, which
  decouples the even and odd Krylov coordinates and reduces $x_{2k}^W$ to a Conjugate Gradient
  iterate on $(I - K^2)$. Over $\mathbb{C}$, a skew-Hermitian matrix $S = -S^*$ can have nonzero
  purely imaginary diagonal Rayleigh quotients $v^* S v \in i\mathbb{R}$, so $T_{k,k}$ need not
  have zero diagonal and the even/odd minimization and Chebyshev bound need not hold.
- **Counterexample over $\mathbb{C}$**:
  `Papers.arxiv_2111_05616.exists_complex_widlund_counterexample_fin_three`
  (`Papers/arxiv_2111_05616/WidlundSolver.lean`) constructs $H = I_3 > 0$,
  $S = \mathrm{diag}(-10i, -4i, 4i) = -S^*$ on $\mathbb{C}^3$, $\lambda = 10 > 0$ with
  $\sigma(K) = \{-10i, -4i, 4i\} \subseteq i[-10, 10]$, $x = (1, 2, 1)^T$, and $b = (H + S) x$,
  and proves under standard Lean axioms that at step $2k = 2$ ($k = 1$) the Widlund iterate
  satisfies $\|x - x_2^W\|_H > 2 \|x\|_H$, violating both the minimization identity (comparing
  against $0 \in (I - K)\mathcal{K}_2(K, \hat{b})$) and the Chebyshev bound (5.3).
- **Formalized resolution**: In `Papers/arxiv_2111_05616/WidlundSolver.lean`, the Petrov--Galerkin
  characterization, uniqueness, three-term Lanczos tridiagonal reduction, and finite termination of
  Widlund's method are proved over any `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$), while the
  even/odd $H$-norm minimization theorems (`isLeast_energyNorm_widlundIterate_two_mul`,
  `isLeast_energyNorm_widlundIterate_two_mul_add_one`) and Chebyshev error bounds
  (`energyNorm_widlundIterate_two_mul_le_chebyshev`,
  `energyNorm_widlundIterate_two_mul_add_one_le_chebyshev`) are proved under standard Lean axioms
  for real data $H, S \in \mathbb{R}^{I,I}$ and $b \in \mathbb{R}^I$, matching the cited theorems
  of Eisenstat (1983) and Szyld--Widlund (1993).

### 2. Sign of $J_{22} - R_{22}$ in Example 3.4 (Stabilized Unsteady Stokes)

- **Compiled source location**: `glms.tex`, Section 3, Example 3.4 (lines 375–389; equation (3.5), line 387).
- **Source statement**: Equation (3.5) defines the dHDAE coefficient matrices
  $$E = \begin{bmatrix} M & 0 \\ 0 & 0 \end{bmatrix}, \qquad
    J = \begin{bmatrix} A_S & B \\ -B^* & 0 \end{bmatrix}, \qquad
    R = \begin{bmatrix} -A_H & 0 \\ 0 & -C \end{bmatrix},$$
  with $-C = -C^* > 0$, while the concluding sentence writes: "In terms of (3.4) we have the
  Hermitian positive definite matrix $E_{11} = M$, and the nonsingular matrix $J_{22} - R_{22} = -C$."
- **Mathematical note**: Since $J_{22} = 0$ and $R_{22} = -C$ in (3.5)
  (so that $J - R$ has $(2,2)$ block $0 - (-C) = C$), matching (3.5)
  against (3.4) gives $J_{22} - R_{22} = C$ (Hermitian negative definite and
  nonsingular), whereas $-C = R_{22}$ is Hermitian positive definite. Nonsingularity of
  $J_{22} - R_{22}$, index-1 regularity of the dHDAE, and positive definiteness of the midpoint
  Hermitian part $H = E + \frac{\tau}{2} R$ (which uses $R_{22} = -C > 0$) are unaffected.
- **Verified sign theorem and witness**: In `Papers/arxiv_2111_05616/ExamplesCaseTwo.lean`,
  `Papers.arxiv_2111_05616.stokesStab_J₂₂_sub_R₂₂_eq_and_ne` proves under standard Lean axioms
  that whenever $(-C) > 0$, $(0 : \mathrm{Matrix}\, I_p\, I_p\, \mathbb{K}) - (-C) = C$ and
  $C$ is invertible, while for nonempty $I_p$, $0 - (-C) \neq -C$ and $C$ is not positive
  semidefinite; `exists_stokesStabDHDAE_witness` exhibits an explicit `Fin 2 ⊕ Fin 1` witness
  with $C = -I_1$. Both `stokesStabDHDAE` and the index-1 / midpoint positive-definiteness results
  hold verbatim as stated from (3.5).

## Verification

Verified on the frozen commit using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2111_05616
```
