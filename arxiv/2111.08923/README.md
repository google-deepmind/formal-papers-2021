# An Efficient Iteration for the Extremal Solutions of Discrete-Time Algebraic Riccati Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chun-Yueh Chiang and Hung-Yuan Fan, *"An efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations"* ([`arXiv:2111.08923v1`](https://arxiv.org/abs/2111.08923)), compiled from `MaxSolDARE_1022_arxiv.tex`.

## Source & Attribution

- **Title**: *An efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations*
- **Author(s)**: Chun-Yueh Chiang, Hung-Yuan Fan
- **Copyright**: Copyright © 2021 Chun-Yueh Chiang, Hung-Yuan Fan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08923 (`arXiv:2111.08923v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every compiled theorem, lemma, proposition, corollary, algorithm, and exact matrix example in `arXiv:2111.08923v1` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The following minor source discrepancies identified in `MaxSolDARE_1022_arxiv.tex` (`arXiv:2111.08923v1`) are documented via explicit `Fin 2` counterexample theorems and proved in repaired sharp form with all downstream results intact:

1. **Section 1 & Theorem 3.2(ii): $\mathcal{R}_\ge \cap \mathbb{N}_n$ vs. $\mathcal{R}_= \cap \mathbb{N}_n$ (`MaxSolDARE_1022_arxiv.tex:112`, `MaxSolDARE_1022_arxiv.tex:718`, `arXiv:2111.08923v1`)**:
   - Line `L112` writes $\mathcal{R}_\ge \cap \mathbb{N}_n = \{X_{\mathrm{s}}\}$ under stabilizability and detectability, and Theorem 3.2(ii) (`L718`) states that $X_{+,M}$ is the maximal element of $\mathcal{R}_\ge \cap \mathbb{N}_n$.
   - The supersolution cone $\mathcal{R}_\ge \cap \mathbb{N}_n$ is unbounded above even for stabilizable and detectable systems (`Papers.arxiv_2111_08923.thm3p2_superSet_unbounded_counterexample`), whereas the intended equality $\mathcal{R}_= \cap \mathbb{N}_n = \{X_{\mathrm{s}}\}$ and maximality of $X_{+,M}$ in $\mathcal{R}_=$ hold and are proved in `Papers.arxiv_2111_08923.intro_L112_solSet_inter_psd_eq_singleton`, `Papers.arxiv_2111_08923.thm3p2_ii`, and `Papers.arxiv_2111_08923.thm3p2`.

2. **Lemma 2.4(ii): existential vs. universal eigenvalue hypothesis (`MaxSolDARE_1022_arxiv.tex:367`, `arXiv:2111.08923v1`)**:
   - States $\rho(B) < 1$ if $\rho(A) < 1$ or $\mathrm{Ker}(Q) \cap E_\lambda(B) = \{0\}$ `"for some"` $\lambda \in \sigma(B)$.
   - For $B = A = \mathrm{diag}(0, 1)$ and $Q = X_0 = \mathrm{diag}(1, 0)$, the hypotheses $\mathcal{S}_B(X_0) = Q \ge Q$ and $\mathrm{Ker}(Q) \cap E_\lambda(B) = \{0\}$ hold at $\lambda = 0 \in \sigma(B)$ yet $\rho(B) = 1$ (`Papers.arxiv_2111_08923.lem2p2_ii_existential_counterexample`). The conclusion $\rho(B) < 1$ holds under universal quantification over $\lambda \in \sigma(B)$ (`Papers.arxiv_2111_08923.lem2p2_ii`).

3. **Section 2.3.1: missing factor $G$ in $\widehat{A}$ (`MaxSolDARE_1022_arxiv.tex:517`, `arXiv:2111.08923v1`)**:
   - Writes $\widehat{A} = A^{-1}(I + H^{(A)})^{-1}$ instead of $A^{-1}(I + G H^{(A)})^{-1}$.
   - Taking $A = I, G = 0, H = I$ gives $\widehat{A} = I \neq \frac{1}{2} I$ (`Papers.arxiv_2111_08923.dual1Ahat_line517_typo_counterexample`); the corrected formula is `dual1AhatCompact` / `dual1Ahat`.

4. **Section 2.3.1: misplaced $B$ in equation (2.10c) for $\widehat{H}$ (`MaxSolDARE_1022_arxiv.tex:552`, `arXiv:2111.08923v1`)**:
   - Writes $\widehat{H} = H^{(A)} - B^{\mathrm{H}} H^{(A)} \widehat{R}^{-1} H^{(A)} B$.
   - For non-symmetric coupling (witnessed on `Fin 2` in `Papers.arxiv_2111_08923.dual1Hhat_line552_typo_counterexample`), the subtracted term differs from the exact Woodbury identity $H^{(A)} - H^{(A)} B \widehat{R}^{-1} B^{\mathrm{H}} H^{(A)}$ proved in `Papers.arxiv_2111_08923.dual1Hhat_eq_sub`.

5. **Section 2.3.1: off-solution failure of equation (2.11) (`MaxSolDARE_1022_arxiv.tex:561–562`, `arXiv:2111.08923v1`)**:
   - Writes $(\mathcal{R}(X) - X)^{(A)} = (\mathcal{D}_1(Y) - Y)(I + G H^{(A)})$ for $Y = -X$ unconditionally.
   - This identity fails away from the solution set (`Papers.arxiv_2111_08923.dual1_off_solution_counterexample` for $X = 2I, C = 0$); the solution equivalence $X = \mathcal{R}(X) \iff -X = \mathcal{D}_1(-X)$ follows from the universal algebraic factorization proved in `Papers.arxiv_2111_08923.dual1Map_neg_add_universal`.

6. **Section 2.3.2: invertibility of $X - H$ (`MaxSolDARE_1022_arxiv.tex:569–570`, `arXiv:2111.08923v1`)**:
   - States that if $X$ is a Hermitian solution of the DARE then $X - H$ is nonsingular, without assuming $X$ is nonsingular.
   - Taking $A = B = R = I, C = 0, X = 0$ yields $X - H = 0$ (`Papers.arxiv_2111_08923.dual2_sub_H_nonsingular_counterexample`). Under `IsUnit A`, `IsUnit (X - H) ↔ IsUnit X` holds on `dareCompactSolSet` (`Papers.arxiv_2111_08923.isUnit_sub_iff_isUnit_of_mem_dareCompactSolSet`).

7. **Section 3.2.1: bottom-right entry in block PBH factorization (`MaxSolDARE_1022_arxiv.tex:907`, `arXiv:2111.08923v1`)**:
   - Prints $0$ instead of $I$ in the $(2,2)$ block of the rightmost factor $\begin{bmatrix} I & 0 \\ -\widehat{R}^{-1} B^{\mathrm{H}} H^{(A)} & 0 \end{bmatrix}$.
   - Refuted in `Papers.arxiv_2111_08923.dual1_pbh_decomp_typo_counterexample` and proved with bottom-right identity block $I$ in `Papers.arxiv_2111_08923.fromCols_dual1Ahat_sub_dual1Bhat_eq`.

8. **Theorem 3.4(ii): missing inverse on Stein operator (`MaxSolDARE_1022_arxiv.tex:923`, `arXiv:2111.08923v1`)**:
   - Initializes $Y_0 = \mathcal{S}_{\widehat{A}_{\widehat{F}}}(\widehat{H}_{\widehat{F}})$.
   - Must be the Stein solution $Y_0 = \mathcal{S}_{\widehat{A}_{\widehat{F}}}^{-1}(\widehat{H}_{\widehat{F}})$ so that $Y_0$ is a dual supersolution generating a nonincreasing FPI (`Papers.arxiv_2111_08923.thm3p1_dual_L923_counterexample`, repaired in `Papers.arxiv_2111_08923.thm3p1_dual_ii`).

9. **Theorem 3.4(ii): sign of exponent on $\mu(T_{X_{-,m}})$ (`MaxSolDARE_1022_arxiv.tex:925`, `arXiv:2111.08923v1`)**:
   - Writes $\rho(T_{X_{-,m}}^{-1})^2 = \mu(T_{X_{-,m}})^2 \le 1$.
   - Since $\mu(M) \ge 1$ and $\rho(M^{-1}) = \mu(M)^{-1}$, the exponent is $-2$: $\rho(T_{X_{-,m}}^{-1})^2 = \mu(T_{X_{-,m}})^{-2} \le 1$ (`Papers.arxiv_2111_08923.thm3p1_dual_L925_counterexample`, repaired in `Papers.arxiv_2111_08923.thm3p1_dual_ii`).

10. **Theorem 3.4(ii): primal $R$ vs. dual $\widehat{R}$ in $\widehat{H}_{\widehat{F}}$ (`MaxSolDARE_1022_arxiv.tex:926`, `arXiv:2111.08923v1`)**:
    - Writes $\widehat{H}_{\widehat{F}} = \widehat{H} + \widehat{F}^{\mathrm{H}} R \widehat{F}$ instead of $\widehat{H} + \widehat{F}^{\mathrm{H}} \widehat{R} \widehat{F}$.
    - Refuted when $R \neq \widehat{R}$ (`Papers.arxiv_2111_08923.thm3p1_dual_L926_counterexample`); using dual $\widehat{R}$ (`dual1Rhat`) is required for $Y_0$ to be a dual supersolution (`Papers.arxiv_2111_08923.thm3p1_dual_ii`).

11. **Theorem 3.6 & Corollary 4.4(i): rate subscript $T_{Z_\infty}^{-1}$ / $T_{G_\infty}^{-1}$ (`MaxSolDARE_1022_arxiv.tex:1061`, `MaxSolDARE_1022_arxiv.tex:1284`, `arXiv:2111.08923v1`)**:
    - Writes the convergence rate bound as $\rho_{\mathbb{D}}(T_{Z_\infty}^{-1})^2$ (`L1061`) and $\rho_{\mathbb{D}}(T_{G_\infty}^{-1})^2$ (`L1284`).
    - $G_\infty = Z_\infty$ is the stabilizing solution of the second dual DARE with closed-loop matrix $W_{Z_\infty} = (I + H Z_\infty)^{-1} A^{\mathrm{H}}$, whose spectrum agrees with $T_{X_{-,m}}^{-1}$ (under `IsUnit A`), whereas the primal closed-loop matrix $T_{Z_\infty}$ differs and can fail the rate bound (`Papers.arxiv_2111_08923.thm3p7_rate_subscript_counterexample`, `Papers.arxiv_2111_08923.cor4p3_rate_subscript_counterexample`). Repaired to $\rho_{\mathbb{D}}(W_{Z_\infty})^2$ (equivalently $\rho_{\mathbb{D}}(T_{X_{-,m}}^{-1})^2$ when `IsUnit A`) in `Papers.arxiv_2111_08923.thm3p7` and `Papers.arxiv_2111_08923.cor4p3_i`.

12. **Proof of Theorem 4.3: exponent $r^k - 1$ vs. $r^k$ on $\widehat{X}_k$ (`MaxSolDARE_1022_arxiv.tex:1266`, `arXiv:2111.08923v1`)**:
    - Claims $\widehat{X}_k = \mathcal{R}^{(r^k - 1)}(X_0)$ for all $k \ge 0$ in the proof of Theorem 4.3.
    - Algorithm 1 (`L1223`) and `(4.2)`–`(4.3)` (`L1104–1108`) give $\widehat{X}_0 = X_0$ and $\widehat{X}_k = \mathcal{R}^{(r^k)}(X_0)$ for $k \ge 1$ (`Papers.arxiv_2111_08923.afpiXhat_L1266_counterexample`), while $\mathbf{H}_k = H_{r^k - 1} = \mathcal{R}^{(r^k)}(0)$ for all $k \ge 0$ (`Papers.arxiv_2111_08923.afpiXhat_eq_dareFPI`, `Papers.arxiv_2111_08923.thm4p2_ii`).

13. **Example 5.4: dual stabilizing gain $\widehat{F} = [0.62, 0.52]$ (`MaxSolDARE_1022_arxiv.tex:1624–1625`, `arXiv:2111.08923v1`)**:
    - Sets $\widehat{F} = [0.62, 0.52]$ and states that $\widehat{A}_{\widehat{F}} = \widehat{A} - \widehat{B}\widehat{F}$ is d-stable.
    - For $(\widehat{A}, \widehat{B})$, $\widehat{A} - \widehat{B}[0.62, 0.52]$ has determinant $718/325 > 1$ and eigenvalues with $|\lambda|^2 = 718/325 > 1$, so it is not Schur-stable (`Papers.arxiv_2111_08923.ex4_Fhat_L1624_not_schurStable`). Instead $[0.62, 0.52]$ stabilizes $(\widetilde{A}, \widetilde{B})$; shifting by $\widehat{R}^{-1}\widetilde{C} = [24/65, 16/65]$ yields $\widehat{F}_{\mathrm{corr}} = [0.62 - 24/65, 0.52 - 16/65]$, giving the identical Schur-stable closed-loop matrix $\widehat{A} - \widehat{B}\widehat{F}_{\mathrm{corr}} = \widetilde{A} - \widetilde{B}[0.62, 0.52]$ (`Papers.arxiv_2111_08923.ex4_Fhat_corr_schurStable`).

- **Remark 4.6 & Empirical Content**: In Section 4.3 Remark 4.6, `cor4p3_dual2ClosedLoop_spectralRadiusReal_lt_one` and `remark_afpi_convergence_comparison` formalize the convergence comparison by proving that Corollary 4.4 together with `IsUnit A` forces $1 < \mu(T_{X_{-,m}})$ (hence order-$r$ R-superlinear convergence for both `AFPI(r)` variants), while exhibiting a `Fin 2` witness satisfying Theorem 4.5(ii)'s PBH condition with $\mu(T_{X_{-,m}}) = 1$ outside $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n$. In Section 5, every exact matrix system, extremal solution, residual vanishing, stability property, and `AFPI(r)` guarantee in Examples 5.1–5.4 is formalized; floating-point MATLAB `dlyap`/CPU timing logs and the empirical residual benchmark plot `fig_Ex6p2.eps` lie outside exact algebraic scope (beyond the exact $1/r$ convergence behavior observed in Example 5.3).

## Module Map

### Paper-Independent `PaperLib` Prerequisites

- `PaperLib/Optimization/Control/DiscreteLyapunov/Hermitian.lean`: Hermitian complex Stein map `Matrix.hermitianSteinMap`, convergent Stein series `Matrix.hermitianSteinSeries`, complex Schur stability (`Matrix.IsComplexSchurStable`), and monotone Loewner convergence limits (`Matrix.hermitianLoewnerLim`).
- `PaperLib/Optimization/Control/Controllability/ComplexStabilizability.lean`: complex stabilizability (`Matrix.IsComplexStabilizable`), detectability (`Matrix.IsComplexDetectable`), and PBH rank criteria.
- `PaperLib/Optimization/Control/Controllability/DiskSpectralDecay.lean`: spectral radius in the open unit disk (`Matrix.spectralRadiusInOpenUnitDisk`) and discrete-time asymptotic decay bounds on stable generalized eigenspaces.

### Paper Modules (`Papers/arxiv_2111_08923/`)

- `Papers/arxiv_2111_08923/Defs.lean`: `spectralRadiusReal`, `minSpectrumNorm`, reciprocal spectral identities, and matrix R-linear / order-`r` R-superlinear convergence rates (Definition 2.1).
- `Papers/arxiv_2111_08923/Operators.lean`: standard and compact DARE operators (`dareOpA`, `dareOp`, `dareMap`), gain `dareGain`, closed-loop matrix `dareClosedLoop`, solution/supersolution sets, and `dareFPI`.
- `Papers/arxiv_2111_08923/RiccatiIdentities.lean`: Section 2.1 Riccati–Stein identities (`lem2p1`, `lem2p7`), difference formulas, and Loewner monotonicity.
- `Papers/arxiv_2111_08923/SteinCriteria.lean`: Section 2.2 Stein criteria (`lem2p2`, `thm2p3`, `rem2p4`, `lem2p5`, `lem2p6`) and `lem2p2_ii_existential_counterexample`.
- `Papers/arxiv_2111_08923/DualDARE.lean`: Section 2.3 first and second dual DAREs, Woodbury identities, spectral reciprocity, PBH equivalences, and counterexamples to `L517`, `L552`, `L561–562`, `L569–570`, `L907`.
- `Papers/arxiv_2111_08923/PositiveExtremalRate.lean`: operator-norm Loewner bounds, boundary Schur stability of limits, and R-linear convergence rates for monotone DARE FPIs.
- `Papers/arxiv_2111_08923/PositiveExtremal.lean`: Section 3.1 `thm3p1`, `thm3p2`, `thm3p3`, extremal comparison `prop_positiveExtremal_comparison`, `intro_L112_solSet_inter_psd_eq_singleton`, and `thm3p2_superSet_unbounded_counterexample`.
- `Papers/arxiv_2111_08923/SemigroupFPI.lean`: Section 4.1–4.2 semigroup law (`HasSemigroupProperty`), discrete flow (`HasDiscreteFlow`), `opF`, `seqF`, `iterOpF`, Algorithm 1 (`afpiAlgTriple`, `afpiXhat`), and exact flow identifications.
- `Papers/arxiv_2111_08923/NegativeExtremal.lean`: feedback-initialized nonincreasing FPI, Section 3.2.1 `thm3p1_dual`, and counterexamples to `L923`, `L925`, `L926`.
- `Papers/arxiv_2111_08923/NegativeExtremalDual2.lean`: Section 3.2.2 Lemma 3.5 (`thm3p4`), Theorem 3.6 (`thm3p7`), and `thm3p7_rate_subscript_counterexample`.
- `Papers/arxiv_2111_08923/AcceleratedFPI.lean`: Section 4.3 Theorem 4.3, Corollary 4.4, Theorem 4.5, Remark 4.6 comparison (`cor4p3_dual2ClosedLoop_spectralRadiusReal_lt_one`, `remark_afpi_convergence_comparison`), and `L1266`/`L1284` counterexamples.
- `Papers/arxiv_2111_08923/Examples.lean`: normalized DARE residual `dareNormalizedResidual` and Section 5 Examples 5.1–5.3 (`ex1`, `ex2`, `ex3`).
- `Papers/arxiv_2111_08923/Example4.lean`: Section 5 Example 5.4 (`ex4`), `L1624–1625` dual gain refutation (`ex4_Fhat_L1624_not_schurStable`), and repair (`ex4_Fhat_corr_schurStable`).
