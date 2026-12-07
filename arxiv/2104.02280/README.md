# Inverse Properties of a Class of Pentadiagonal Matrices (`arXiv:2104.02280v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Inverse properties of a class of pentadiagonal matrices related to higher order difference operators*
- **Author(s)**: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan Amanbek
- **Copyright**: Copyright © 2021 Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan Amanbek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02280 (`arXiv:2104.02280`, version `arXiv:2104.02280v1`, submitted 2021-04-06); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This directory formalizes `arXiv:2104.02280v1` in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars, inside
`namespace Papers.arxiv_2104_02280`.

Every analytical definition, lemma, corollary, and theorem in Sections 1–3 of
`preprint_fixed_point_iteration_pentadiagonal_matrices.tex` (`arXiv:2104.02280v1`) is formalized:

1. **Core Definitions (`Defs.lean`)**:
   - The continuous fourth-order nonlinear beam equation $\phi^{(4)}(x) = K e^{-\phi(x)}$ on
     $(0, 1)$, clamped-free ($\phi(0) = \phi'(0) = 0$, $\phi''(1) = \phi'''(1) = 0$) and
     clamped-clamped ($\phi(0) = \phi'(0) = \phi(1) = \phi'(1) = 0$) boundary conditions, and the
     mixed second-order bending-moment formulation $\omega = \phi''$.
   - The discrete nonlinear system $A u = h^4 K \exp(-u)$, fixed-point iteration
     $u^{\ell+1} = h^4 K A^{-1} \exp(-u^\ell)$, contraction factor
     $L_p = h^4 K \|A^{-1}\|_p$ built directly on canonical `Matrix.lpOpNorm` from
     `PaperLib.LinearAlgebra.Matrix.InducedLpNorm`, the clamped-free matrix `clampedFreeMat`
     and explicit inverse `clampedFreeInvMat`, and the clamped-clamped matrix `clampedClampedMat`,
     Woodbury factors, explicit inverse `clampedClampedInvMat`, and contraction-rate factor
     `clampedClampedRateFactor`.
2. **Continuous Fourth-Order Nonlinear Beam BVP (`BeamBVP.lean`)**:
   - Non-solvability by $\phi \equiv 0$ for $K > 0$, equivalence between the fourth-order
     clamped-free BVP and the mixed second-order system $\omega = \phi''$, strict convexity,
     monotonicity, and positivity on $(0, 1]$ (in both the mixed and fourth-order formulations),
     and unconditional $C^4(\mathbb{R})$ existence witnesses for $K = 1$ under both clamped-clamped
     (via `ODE.clampedBeamOp0` contraction) and clamped-free boundary conditions.
3. **Induced Operator Norms & Banach Fixed-Point Engine (`FixedPointEngine.lean`)**:
   - Bridge lemmas for `Matrix.lpOpNorm` on `Fin m → ℝ` ($p \in \{1, 2, \infty\}$): exact
     $\ell^1$ column-sum and $\ell^\infty$ row-sum formulas, the Schur/Hölder bound
     $\|B\|_2 \le \sqrt{\|B\|_1 \|B\|_\infty}$ via `Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1`,
     and diagonal operator-norm bounds.
   - Positivity preservation from $u^0 > 0$, coordinatewise Mean-Value Theorem diagonal
     linearization $G = -\mathrm{diag}(e^{-\xi})$ with $\|G\|_p < 1$, Banach contraction existence,
     global uniqueness on $\mathbb{R}^n$, positivity, and geometric convergence whenever
     $L_p = h^4 K \|A^{-1}\|_p < 1$, and 1-based power-sum identities of degrees $1, 2, 3$.
4. **Clamped-Free Pentadiagonal Discretization (`ClampedFree.lean`)**:
   - The $n \times n$ nonsymmetric, non-diagonally-dominant pentadiagonal matrix `clampedFreeMat n`
     ($n \ge 5$) and its explicit closed-form inverse `clampedFreeInvMat n` (Theorem 2.1,
     ``).
   - Strict entrywise positivity $A^{-1} > 0$ (Corollary 2.2, ``) and strict
     columnwise/rowwise monotonicity (Lemma 2.3, ``).
   - Exact operator norms $\|A^{-1}\|_1 = (n^4 - n^2) / 8$ and
     $\|A^{-1}\|_\infty = (n^4 + n^2) / 8$ (Theorem 2.4, ``) together with
     $\|A^{-1}\|_2 \le \sqrt{n^8 - n^4} / 8 \le n^4 / 8$.
   - Discrete strict convexity of consecutive differences (Lemma 2.5, ``, where 1-based
     row $i \in \{3, \dots, n - 1\}$ corresponds to offset $j = i - 2 \in \{1, \dots, n - 3\}$)
     and strict positivity and monotonicity $0 < u_1 < u_2 < \dots < u_n$ of every discrete
     solution (Theorem 2.6, ``), plus fixed-point convergence at $h = 1 / n$ and a
     concrete $n = 5$ witness.
5. **Clamped-Clamped Rank-2 Decomposition & Woodbury Factorization (`ClampedClampedWoodbury.lean`)**:
   - The symmetric, centrosymmetric (`Matrix.IsCentrosymmetric`), positive-definite clamped-clamped
     pentadiagonal matrix `clampedClampedMat n` and its rank-2 perturbation $A = T^2 + U U^T$ over
     the 1D Dirichlet Laplacian symmetric nonsingular M-matrix $T = \mathrm{poissonTridiag}\, n$.
   - Canonical Green's inverse `Matrix.poissonTridiagGreen`, explicit $2 \times 2$ capacitance
     matrix $I_2 + U^T T^{-2} U$ with determinant $(n^2 + 2n + 3) / 3 > 0$, Sherman–Morrison–Woodbury
     middle factor $M = I + \widetilde{M}$ (with positive diagonal, sign-changing off-diagonal
     entries, and failure of the M-matrix property for $n \ge 5$), and both Woodbury factorizations
     $A^{-1} = T^{-2} - T^{-2} U (I_2 + U^T T^{-2} U)^{-1} U^T T^{-2} = T^{-1} M T^{-1}$.
6. **Clamped-Clamped Explicit Positive Inverse (`ClampedClampedInverse.lean`)**:
   - Explicit Woodbury intermediate product $Y = M T^{-1}$ and closed-form entries, symmetry,
     centrosymmetry, and strict entrywise positivity of $A^{-1}$ (Theorem 3.1, ``).
7. **Clamped-Clamped Operator Norms, Repairs & Convergence (`ClampedClampedNorms.lean`)**:
   - Exact row sums and $\ell^1$/$\ell^\infty$ norms of $T^{-1}$ ($\le (n + 1)^2 / 8$, with equality
     for odd $n$) and exact cubic power-sum row sums $t(t + 2) / 24$ ($t = (i + 1)(n - i)$) and
     continuous row-sum derivative identity for $A^{-1}$.
   - Sharp operator-norm bound $\|A^{-1}\|_p \le (n + 1)^2 ((n + 1)^2 + 8) / 384$ for
     $p \in \{1, 2, \infty\}$, with exact equality for odd $n$ and $p \in \{1, \infty\}$
     (Theorem 3.3, ``), exact closed-form equality
     $n(n + 2)(n^2 + 2n + 8) / 384$ for even $n$ attained at the two central rows with even-$n$
     relative error $(2n^2 + 4n + 9) / (n(n + 2)(n^2 + 2n + 8)) \to 0$, and the coarser bound
     $\|A^{-1}\|_p \le (n + 1)^4 / 32$ (Theorem 3.2, unlabelled in `.tex`).
   - Formal counterexamples and sharp repairs for two intermediate numerical bounds in Section 3
     (see `## Formalization Notes`), monotone convergence of the rate factor
     $(1 + 8 / (n + 1)^2) / 384 \searrow 1 / 384$, clamped-clamped fixed-point convergence to a
     unique positive centrosymmetric solution at $h = 1 / (n + 1)$, and concrete witnesses at
     $n = 5$ and $n = 6$.

Section 4 (``) of the preprint reports numerical experiments and convergence
tables/plots; its analytical inputs and benchmark evaluations are captured by the convergence
theorems and exact rational norm/rate evaluations in `ClampedFree.lean` and
`ClampedClampedNorms.lean` (`Papers.arxiv_2104_02280.clampedClamped_table5_exact_norms` for
Table `\ref{table5}` and `Papers.arxiv_2104_02280.contractionFactor_clampedClampedMat_n99_K386_gt_one`
for the $n = 99, K = 386$ benchmark on line 837).

---

## Formalization Notes

Two intermediate numerical bound discrepancies in Section 3 (``) of
`preprint_fixed_point_iteration_pentadiagonal_matrices.tex`
(`arXiv:2104.02280v1`, submitted 2021-04-06) under the paper's standing assumption $n \ge 5$ are
recorded here collegially together with their formal counterexamples on the paper's matrix
carriers and sharp repaired bounds proved under standard Lean axioms in
`Papers/arxiv_2104_02280/ClampedClampedNorms.lean`:

1. **Intermediate Norm Estimates on $\widetilde{M}$ and $M$ in the Proof of Theorem 3.2 (`arXiv:2104.02280v1`, `preprint_fixed_point_iteration_pentadiagonal_matrices.tex:666–689`)**:
   - *Compiled source statements*: Setting $\widetilde{m}_{i,j} = q_0(n) + q_1(n)(i + j) + q_2(n) i j$
     on $\{1, \dots, n\}^2$ for the Sherman–Morrison–Woodbury middle factor
     $M = I_n - (T^{-1} U)(I_2 + U^T T^{-2} U)^{-1}(T^{-1} U)^T$, the proof estimates
     $$\sum_{j=1}^n |\widetilde{m}_{i,j}| \le \frac{1}{2}\bigl(|\widetilde{m}_{i,0}| + |\widetilde{m}_{i,n+1}|\bigr)(n + 1) = \frac{n^2 + 5}{n^2 + 2n + 3}$$
     (lines 673–675) and deduces
     $$\|M\|_1 = \max_{1 \le i \le n} \sum_{j=1}^n |m_{i,j}| \le 1 + \frac{n^2 + 5}{n^2 + 2n + 3} \le 2$$
     (lines 684–689).
   - *Mathematical analysis*: With $D = (n + 1)(n^2 + 2n + 3)$, the bilinear formula gives
     $D \widetilde{m}_{i,0} = -(4n^2 + (8 - 6i)n + 6 - 6i)$ and
     $D \widetilde{m}_{i,n+1} = 2n^2 + 4n - 6i(n + 1)$. At $i = 1$ and $n \ge 3$,
     $D \widetilde{m}_{1,0} = -(4n^2 + 2n) < 0$ whereas
     $D \widetilde{m}_{1,n+1} = 2n^2 - 2n - 6 > 0$, so $j \mapsto \widetilde{m}_{1,j}$ changes sign
     on $[0, n + 1]$ and $D(|\widetilde{m}_{1,0}| + |\widetilde{m}_{1,n+1}|) = 6n^2 - 6$ (giving
     trapezoid value $(3n^2 - 3)/(n^2 + 2n + 3)$ rather than $(n^2 + 5)/(n^2 + 2n + 3)$, which
     arose from transposed endpoint coefficients on line 670 and subtracting rather than adding
     the two endpoint magnitudes on line 674). Under $n \ge 5$:
     - At $n = 5$, row $1$ (0-based row `0`) satisfies
       $\sum_{j=1}^5 |\widetilde{m}_{1,j}| = 35 / 38 > 30 / 38 = (5^2 + 5) / (5^2 + 2 \cdot 5 + 3)$,
       refuted by `Papers.arxiv_2104_02280.clampedClampedTildeM_rowSum_n5_counterexample` and
       `Papers.arxiv_2104_02280.not_forall_sum_abs_clampedClampedTildeM_le`.
     - At $n = 18$, column $1$ (and row $1$, by symmetry) of $M$ satisfies
       $\sum_{i=1}^{18} |m_{i,1}| = 4657 / 2299 > 2$, so $\|M\|_1 > 2$ and $\|M\|_\infty > 2$
       (refuted by `Papers.arxiv_2104_02280.clampedClampedM_opNorm_one_n18_counterexample`,
       `Papers.arxiv_2104_02280.not_forall_lpOpNorm_one_clampedClampedM_le_two`, and
       `Papers.arxiv_2104_02280.clampedClampedM_opNorm_top_n18_gt_two`).
   - *Sharp repair & status of Theorem 3.2*: The sharp uniform bounds over all $n$ are
     $\sum_{j=1}^n |\widetilde{m}_{i,j}| < 5 / 3$
     (`Papers.arxiv_2104_02280.sum_abs_clampedClampedTildeM_row_lt`) and
     $\|M\|_p < 8 / 3$ for $p \in \{1, 2, \infty\}$
     (`Papers.arxiv_2104_02280.lpOpNorm_clampedClampedM_lt`), with
     $\lim_{n \to \infty} \|M_n\|_1 = 8 / 3$
     (`Papers.arxiv_2104_02280.tendsto_lpOpNorm_one_clampedClampedM`), yielding the direct
     Woodbury factorization bound $\|A^{-1}\|_p \le (n + 1)^4 / 24$
     (`Papers.arxiv_2104_02280.lpOpNorm_clampedClampedMat_inv_le_24_via_woodbury`). Meanwhile,
     Theorem 3.2's stated conclusion $\|A^{-1}\|_p \le (n + 1)^4 / 32$ (lines 643–648) holds
     unconditionally for all $n$ and $p \in \{1, 2, \infty\}$
     (`Papers.arxiv_2104_02280.lpOpNorm_clampedClampedMat_inv_le_32`) as a consequence of
     Theorem 3.3 (``).

2. **Numerical Evaluation of the Clamped-Clamped Rate Factor and Contraction Bound at $n = 5$ (`arXiv:2104.02280v1`, `preprint_fixed_point_iteration_pentadiagonal_matrices.tex:819`)**:
   - *Compiled source statement*: Post-Theorem 3.3 discussion states: *"For $n \ge 5$, the factor
     $(1 + 8/(n+1)^2)/384 \le 11/3474$. So, alternatively, if $K$ satisfies the condition in the
     above theorem, we can have a simpler bound: $L_p < 11/3474$."*
   - *Mathematical analysis & repair*: At $n = 5$,
     $$\frac{1 + 8 / (5 + 1)^2}{384} = \frac{1 + 8 / 36}{384} = \frac{11 / 9}{384} = \frac{11}{3456} > \frac{11}{3474}$$
     (refuted by `Papers.arxiv_2104_02280.clampedClampedRateFactor_n5_counterexample` and
     `Papers.arxiv_2104_02280.not_forall_clampedClampedRateFactor_le`), and at
     $n = 5, K = 100$ (which satisfies $0 < K < 3456 / 11$) one has $L_\infty = 275 / 864$ with
     $11 / 3474 < 275 / 864 < 1$
     (`Papers.arxiv_2104_02280.contractionFactor_clampedClampedMat_n5_K100_counterexample` and
     `Papers.arxiv_2104_02280.not_forall_contractionFactor_clampedClampedMat_lt`). The
     sharp uniform rate-factor bound for $n \ge 5$ is $\le 11 / 3456$
     (`Papers.arxiv_2104_02280.clampedClampedRateFactor_le_sharp`), giving
     $L_p \le (11 / 3456) K$ (`Papers.arxiv_2104_02280.contractionFactor_clampedClampedMat_le_of_five_le`)
     and $L_p < 1$ whenever $0 \le K < 3456 / 11$
     (`Papers.arxiv_2104_02280.contractionFactor_clampedClampedMat_lt_one_of_five_le`), while
     the rate factor satisfies $\le 11 / 3474$ for all $n \ge 6$
     (`Papers.arxiv_2104_02280.clampedClampedRateFactor_le_of_six_le`).

---

## Module Map

| Preprint Section | Lean Module | Contents |
| :--- | :--- | :--- |
| Core definitions (``–``) | `Papers/arxiv_2104_02280/Defs.lean` | Continuous BVP predicates, discrete beam system, `contractionFactor` via `Matrix.lpOpNorm`, clamped-free & clamped-clamped matrices, Woodbury factors, and inverses |
| Section 1 (``, Eqs. ``–``) | `Papers/arxiv_2104_02280/BeamBVP.lean` | Non-solvability by $0$, mixed bending-moment equivalence, convexity/monotonicity/positivity, and $C^4(\mathbb{R})$ existence witnesses for $K = 1$ |
| Section 2 iteration setup (``, ``, ``, ``) | `Papers/arxiv_2104_02280/FixedPointEngine.lean` | `Matrix.lpOpNorm` bridge lemmas, Schur/Hölder bound, MVT diagonal linearization, Banach contraction convergence, power sums |
| Section 2 (``, Eqs. ``–``, ``, ``, ``, ``, ``, ``) | `Papers/arxiv_2104_02280/ClampedFree.lean` | Clamped-free matrix, explicit inverse (Thm 2.1), positivity (Cor 2.2), monotonicity (Lem 2.3), exact norms (Thm 2.4), discrete convexity & monotonicity (Lem 2.5, Thm 2.6), convergence |
| Section 3 (``, Eqs. ``–``, ``) | `Papers/arxiv_2104_02280/ClampedClampedWoodbury.lean` | Clamped-clamped matrix, $A = T^2 + U U^T$, canonical Green's inverse of $T$, capacitance matrix, Woodbury factor $M$, factorizations of $A^{-1}$ |
| Section 3 (``) | `Papers/arxiv_2104_02280/ClampedClampedInverse.lean` | Intermediate product $Y = M T^{-1}$, closed-form inverse of $A$, symmetry, centrosymmetry, strict entrywise positivity (Thm 3.1) |
| Section 3 (``, Theorem 3.2, line 819) | `Papers/arxiv_2104_02280/ClampedClampedNorms.lean` | Norms of $T^{-1}$ and $A^{-1}$, cubic power-sum row sums, $(n+1)^4/32$ (Thm 3.2) and sharp $(n+1)^2((n+1)^2+8)/384$ bounds (Thm 3.3), odd/even exact norms, discrepancy counterexamples & sharp repairs, convergence |
| Umbrella | `Papers/arxiv_2104_02280.lean` | Top-level public re-export of all paper modules |
