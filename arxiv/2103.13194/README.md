# Passivity Preserving Model Reduction via Spectral Factorization (`arXiv:2103.13194v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Passivity preserving model reduction via spectral factorization*
- **Author(s)**: Tobias Breiten, Benjamin Unger
- **Copyright**: Copyright © 2021 Tobias Breiten, Benjamin Unger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.13194 (`arXiv:2103.13194v3`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of all mathematical definitions, algorithms, theorems, remarks, and analytical examples in Tobias Breiten and Benjamin Unger, *Passivity preserving model reduction via spectral factorization* (`BreU21.tex`, `arXiv:2103.13194v3`).

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2103_13194` and are exported through `Papers/arxiv_2103_13194.lean`.
- **Empirical / Numerical Section Boundary**: The numerical experiments, MATLAB/FEniCS plots, and error tables in Section 4 (Figures 1–5 and Tables 1–2, comparing empirical approximation errors for $n = 1000$ mass-spring-damper and $n = 980$ poroelasticity benchmarks) are non-theorem numerical illustrations and are not formalized as numeric table claims; the mathematical 3-block port-Hamiltonian descriptor structure, coordinate transformation $z = E x$, passivity, and Hurwitz stability with artificial damping $\eta > 0$ from Section 4.2 are formalized in `HankelMinimality.lean`.
- **Formalization Divergences**: Minor sign, transpose, index, and hypothesis discrepancies in `BreU21.tex` (`arXiv:2103.13194v3`) are recorded collegially under `## Formalization Notes` below, each paired with a compiling counterexample in `ErrataWitnesses.lean` and the repaired result in the main modules.

## Formalization Notes

The items below record mathematical discrepancies found in the compiled source `BreU21.tex` (`arXiv:2103.13194v3`), together with the repaired statements used in this formalization and compiling counterexamples in `Papers/arxiv_2103_13194/ErrataWitnesses.lean`.

### 1. Sign in Lur'e equation (2.10b) (`BreU21.tex:372`, `arXiv:2103.13194v3`)

- **Compiled statement**: Equation (2.10b) (`eqn:LureEquations`, `BreU21.tex:372`) writes $X B - C^\top = L^\top M$, while simultaneously defining $\mathcal{W}(X)$ in (2.7) (`BreU21.tex:298`) with $(1,2)$ block $C^\top - X B$, stating the Cholesky-like factorization $\mathcal{W}(X) = [L\; M]^\top [L\; M]$ in (2.11) (`BreU21.tex:381-388`), taking $L = (D + D^\top)^{-1/2}(C - B^\top X)$ and $M = (D + D^\top)^{1/2}$ in the regular case (`BreU21.tex:399`), stating that $(X^{-1}, X^{-1} L^\top, M^\top)$ solves the dual Lur'e equations (2.13) with $Y C^\top - B = \widehat{L}\widehat{M}^\top$ (`BreU21.tex:438,442`), and asserting $H^\top(-s) H(s) = \Phi(s)$ for $H(s) = M + L(sI_n - A)^{-1} B$ (`BreU21.tex:587-596`).
- **Counterexample**: `Papers.arxiv_2103_13194.erratum_lure_2_8b_sign` in `ErrataWitnesses.lean` constructs the minimal, Hurwitz-stable, strictly positive real system (`errA₁`, `errB₁`, `errC₁`, `errD₁`) with `X = I₂`, `L' = -errL₁`, `M = errM₁`, which satisfies the printed equations (2.10a)–(2.10c) yet violates (2.11), the dual Lur'e claim at line 442, and $H'(-0)^\top H'(0) = \Phi(0)$ ($0 \neq 16$).
- **Repair**: Replace (2.10b) by $C^\top - X B = L^\top M$ (`Papers.arxiv_2103_13194.IsLureSolution` in `Defs.lean`). With this sign, all four equivalences hold (`isLureSolution_iff_isSpectralFactor`, `isPositiveRealARE_iff_isLureSolution_sqrt`, `isLureSolution_iff_isDualLureSolution_inv` in `PassivityKYP.lean`, and `spectralFactor_mul_eq_popovFun` in `HardyErrorBound.lean`).

### 2. Perturbed singular ARE (`BreU21.tex:412`, `arXiv:2103.13194v3`)

- **Compiled statement**: In the singular case ($D + D^\top$ singular, $D_\varepsilon := D + \tfrac{\varepsilon}{2} I_m$), the unnumbered display at `BreU21.tex:412` writes $-A^\top X_\varepsilon - X_\varepsilon A - (C^\top - X B)(D + D^\top + \varepsilon I_m)^{-1}(C - B^\top C) = 0$, writing unsubscripted $X$ in the left factor and $C - B^\top C$ (dimensionally conformable only when $m = n$) in the right factor.
- **Counterexample**: `Papers.arxiv_2103_13194.erratum_singular_perturbed_are` in `ErrataWitnesses.lean` uses the minimal, Hurwitz-stable, passive singular system (`errA₂`, `errB₂`, `errC₂`, `errD₂`) with $\varepsilon = 1/4$: since $C - B^\top C = 0$, the printed equation reduces to $-A^\top X_\varepsilon - X_\varepsilon A = 0$, which admits no symmetric positive definite solution $X_\varepsilon > 0$.
- **Repair**: Replace $X$ and $C - B^\top C$ by $X_\varepsilon$ and $C - B^\top X_\varepsilon$, i.e., `IsPositiveRealARE A B C (D + (ε / 2) • 1) X_ε`, which is satisfied by `X_ε = I₂ > 0` on the same witness.

### 3. Transpose placement in dual positive real ARE (2.14b) (`BreU21.tex:447`, `arXiv:2103.13194v3`)

- **Compiled statement**: Equation (2.14b) (`eqn:positiveRealARE`, `BreU21.tex:447`) writes $A Y + Y^\top A + (B - Y C^\top)(D + D^\top)^{-1}(B^\top - C Y) = 0$, with $Y^\top A$ instead of $Y A^\top$.
- **Counterexample**: `Papers.arxiv_2103_13194.erratum_dual_are_2_12b_no_posDef_solution` in `ErrataWitnesses.lean` proves that on System 1 (`errA₁`, `errB₁`, `errC₁`, `errD₁`, where $D + D^\top > 0$ and $A^\top \neq A$), no symmetric positive definite matrix $Y$ satisfies the printed equation (2.14b).
- **Repair**: Replace $Y^\top A$ by $Y A^\top$ (`Papers.arxiv_2103_13194.IsDualPositiveRealARE` in `Defs.lean`); then $Y = X^{-1}$ solves the dual ARE whenever $X > 0$ solves the primal ARE (`isPositiveRealARE_iff_isDualPositiveRealARE_inv` in `PassivityKYP.lean`).

### 4. Row-dimension bound `k ≤ n` for general KYP spectral factors (`BreU21.tex:579`, `arXiv:2103.13194v3`)

- **Compiled statement**: `BreU21.tex:579` states that for any symmetric positive semidefinite solution $X$ of $\mathcal{W}(X) \ge 0$, one can factorize $\mathcal{W}(X) = [L\; M]^\top [L\; M]$ with $L \in \mathbb{R}^{k \times n}$ and $M \in \mathbb{R}^{k \times m}$, $k \le n$.
- **Counterexample**: `Papers.arxiv_2103_13194.erratum_spectral_factor_row_bound` in `ErrataWitnesses.lean` constructs the minimal, Hurwitz-stable, passive system (`errA₃`, `errB₃`, `errC₃`, `errD₃`, $n = 2, m = 1$) with KYP solution $X = I_2 > 0$, where $\mathcal{W}(I_2) = \mathrm{diag}(2, 4, 2) > 0$ has rank $3 > 2 = n$, admitting no factorization with $k \le 2$.
- **Repair**: The sharp row-dimension bound for a general KYP solution is $k = \mathrm{rank}(\mathcal{W}(X)) \le n + m$ (`exists_minRank_isLureSolution_of_kypMatrix_posSemidef` and `exists_isLureSolution_iff_kypMatrix_posSemidef` in `PassivityKYP.lean`).

### 5. Sign typo in Theorem 3.1 proof identity (`BreU21.tex:624-625`, `arXiv:2103.13194v3`)

- **Compiled statement**: Inside the proof of Theorem 3.1 (`thm:H2errorSpectralFactor`, `BreU21.tex:624-625`), the intermediate display writes $\Phi(\cdot) - \tilde{\Phi}(\cdot) = H^\top(-\cdot) H(\cdot) - \tilde{H}^\top(-\cdot) \tilde{H}(-\cdot) = H^\top(-\cdot)(H(\cdot) - \tilde{H}(-\cdot)) + (H^\top(-\cdot) - \tilde{H}^\top(-\cdot))\tilde{H}(\cdot)$, with $\tilde{H}(-\cdot)$ instead of $\tilde{H}(\cdot)$ in two places.
- **Counterexample**: `Papers.arxiv_2103_13194.erratum_thm31_proof_sign` in `ErrataWitnesses.lean` evaluates both printed expressions at $s = i$ on System 1 with $\tilde{\Sigma} = \Sigma_1$ and $\tilde{H} = H_1$, yielding $[[2 - 4i]] \neq 0$.
- **Repair**: Replace $\tilde{H}(-\cdot)$ by $\tilde{H}(\cdot)$ in lines 624–625. Theorem 3.1 holds as stated and is proved unconditionally in `HardyErrorBound.lean` (`thm_H2errorSpectralFactor`).

### 6. Cholesky state-space transformation in Algorithm 4 Remark 3 (`BreU21.tex:667`, `arXiv:2103.13194v3`)

- **Compiled statement**: For $\tilde{X} = T^\top T$, Remark 3 (`BreU21.tex:665-669`) defines $\tilde{A}_T = T^{-1} \tilde{A} T^\top$, $\tilde{B}_T = T^{-1} \tilde{B}$, $\tilde{C}_T = \tilde{C} T^\top$, $\tilde{D}_T = \tilde{D}$ and claims this transformation preserves the transfer function and yields KYP solution $I_r$.
- **Counterexample**: `Papers.arxiv_2103_13194.erratum_remark3_state_transform` in `ErrataWitnesses.lean` constructs System 4 with upper-triangular Cholesky factor $T = [[2, 1], [0, 1]]$, showing that the printed formulas violate both transfer-function invariance ($\tilde{G}_T(1) = [[5]] \neq [[16/3]] = \tilde{G}(1)$) and the identity KYP inequality.
- **Repair**: Under the state coordinate change $\tilde{x}_T = T \tilde{x}$, the similarity transformation is $\tilde{A}_T = T \tilde{A} T^{-1}$, $\tilde{B}_T = T \tilde{B}$, $\tilde{C}_T = \tilde{C} T^{-1}$, $\tilde{D}_T = \tilde{D}$, which preserves the transfer function (`transferFun_conj_state`) and satisfies $\mathcal{W}_T(I_r) \ge 0$ (`kypMatrix_conj_one`, `remark3_phRepresentation_of_cholesky` in `SpectralFactorMOR.lean`).

### 7. Sign in Remark 3.5 dual Popov factorization (`BreU21.tex:776-782`, `arXiv:2103.13194v3`)

- **Compiled statement**: Remark 3.5 (`BreU21.tex:775-783`) uses $+s I_n + A^\top$ in both the left and right factors around $\mathcal{W}_{\mathrm{d}}(X_{\mathrm{d}})$.
- **Counterexample**: `Papers.arxiv_2103_13194.erratum_remark36_dual_popov_sign` in `ErrataWitnesses.lean` constructs System 5 (whose dual is System 1 with $X_{\mathrm{d}} = I_2 > 0$) and proves the printed right-hand side disagrees with $\Phi_5(s)$ at both $s = 2$ and $s = i$.
- **Repair**: Evaluate the left factor at $-s$, i.e., $((-s) I_n + A^\top)^{-1}(-C)^\top$ (`dual_popovFun_eq_dualKyp_quad` in `SpectralFactorMOR.lean`).

### 8. Sign in Möbius transformation invertibility condition (`BreU21.tex:852-855`, `arXiv:2103.13194v3`)

- **Compiled statement**: In the subsection *Contractivity preserving model reduction* (`BreU21.tex:852-855`), the text states *"Provided that $\det(I_m + \breve{G}(s)) \neq 0$ and $I_m + \breve{D}$ is invertible, let us utilize the Moebius transformation $\mathcal{M}$ defined by $\breve{G}(s) \mapsto \mathcal{M}(\breve{G})(s) = G(s) = (I_m - \breve{G}(s))^{-1}(I_m + \breve{G}(s))$."*
- **Counterexample**: `Papers.arxiv_2103_13194.erratum_moebius_invertibility_sign` in `ErrataWitnesses.lean` constructs the minimal, Hurwitz-stable, bounded-real System 6 ($\breve{G}(s) = \tfrac{1}{2(s+1)} + \tfrac{1}{s+2}$), where $I_1 + \breve{D}$ and $I_1 + \breve{G}(0) = [[2]]$ are invertible yet $I_1 - \breve{G}(0) = 0$ is singular.
- **Repair**: Require $\det(I_m - \breve{G}(s)) \neq 0$ (and $I_m - \breve{D}$ invertible for a proper state-space realization), matching $(I_m - \breve{G}(s))^{-1}$ in $\mathcal{M}(\breve{G})(s)$ (`moebiusTransform_add_one_inv`, `posSemidef_moebius_popov_of_boundedReal`, `moebiusTransform_sub_eq`, and `h2RightNorm_moebius_sub_le` in `BoundedRealKYP.lean` and `HankelMinimality.lean`).

### 9. Asymptotic (Hurwitz) stability in Theorem 2.3 (`BreU21.tex:318`, `arXiv:2103.13194v3`)

- **Compiled statement**: Theorem 2.3 (`\label{thm:equivalence}`, `BreU21.tex:318`) assumes that system (1.1) is "minimal and stable".
- **Clarification**: In the formalization (`tfae_positiveReal_passive_pH_kyp`, `isPositiveReal_of_isPassive`, and `exists_posDef_kypMatrix_posSemidef_of_isPositiveReal` in `PassivityKYP.lean` and `MimoKYP.lean`), stability is instantiated as asymptotic (Hurwitz) stability (`A.IsHurwitzStable`), ensuring $i\omega I_n - A$ is invertible for all $\omega \in \mathbb{R}$ so that $\Phi(i\omega)$ in Definition 2.1(i) is well-defined everywhere on the imaginary axis.

### 10. Reduced-resolvent invertibility guard in Theorem 2.5 (`BreU21.tex:477`, `arXiv:2103.13194v3`)

- **Compiled statement**: Theorem 2.5 (`\label{thm:rationalInterp}`, `BreU21.tex:477`) assumes $\lambda, \mu \notin \sigma(A)$ and states tangential/Hermite interpolation for the projected reduced-order model $(\tilde{A}, \tilde{B}, \tilde{C}, \tilde{D})$.
- **Clarification**: For $\tilde{G}(\lambda)$ and $\tilde{G}(\mu)$ to be well-defined and for the projection identity to hold without pole cancellation, the reduced resolvents $\lambda I_r - \tilde{A}$ and $\mu I_r - \tilde{A}$ must also be nonsingular ($\lambda, \mu \notin \sigma(\tilde{A})$). The formalization (`thm_rationalInterp_right`, `thm_rationalInterp_left`, `thm_rationalInterp_hermite`, `thm_rationalInterp_real` in `RationalInterpolation.lean`) makes this `hred` hypothesis explicit.

### 11. Observability of $(\tilde{A}, \tilde{L})$ in Algorithm 4 Remark 2 (`BreU21.tex:664`, `arXiv:2103.13194v3`)

- **Compiled statement**: Remark 2 after Algorithm 4 (`BreU21.tex:664`) notes that ensuring a positive definite solution $\tilde{X}$ of the Lyapunov equation (3.3) requires the eigenvalues of $\tilde{A}$ to have negative real part.
- **Clarification**: Hurwitz stability of $\tilde{A}$ alone guarantees a unique symmetric positive *semidefinite* solution $\tilde{X} \ge 0$; strict positive definiteness $\tilde{X} > 0$ additionally requires $(\tilde{A}, \tilde{L})$ to be observable (which holds whenever the reduced spectral factor is minimal, as assumed in Theorem 3.2). The formalization (`remark2_lyapunov_unique_posDef` in `SpectralFactorMOR.lean`) includes `Atilde.IsObservable Ltilde` explicitly.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 1, 2.1–2.2, 3 | Transfer functions, minimality, Popov function, positive realness, passivity, LTI trajectories and Duhamel state, port-Hamiltonian representations, KYP matrix, Lur'e and algebraic Riccati equations, bounded-real systems, Möbius transforms, and unnormalized $\mathcal{H}_2/\mathcal{H}_\infty/L^2/L^\infty$ norms. |
| `MimoKYP.lean` | Section 2.1 | Self-contained proof of the MIMO positive-real Kalman–Yakubovich–Popov lemma (`exists_posDef_kypMatrix_posDef_of_isStrictlyPositiveReal`, `exists_posDef_kypMatrix_posSemidef_of_isPositiveReal`), variation-of-constants trajectory existence (`duhamelState_isLTITrajectory`, `exists_isLTITrajectory`), Popov quadratic factorization, and observability positivity. |
| `PassivityKYP.lean` | Sections 2.1–2.2 | Remark 2.2 (co-energy pH form), Theorem 2.3 (`tfae_positiveReal_passive_pH_kyp`), Remark 2.4 (pH realization from a KYP solution), Lur'e–spectral-factor equivalences, minimal-rank factorization (`rank W(X) ≤ n + m`), regular Schur-complement ARE, and primal–dual Lur'e/ARE duality. |
| `WillemsSolutions.lean` | Section 2.2 | Willems' available storage via Duhamel trajectories and existence of minimal and maximal positive definite KYP solutions `0 < X_min ≤ X ≤ X_max` in both regular and singular regimes (`exists_isMinimalKYPSolution`, `exists_isMaximalKYPSolution`). |
| `RationalInterpolation.lean` | Sections 2.3–2.4 | Algorithm 1 (positive real balanced truncation `prbt_kyp_posSemidef`), Theorem 2.5 (right, left, and Hermite tangential rational interpolation `thm_rationalInterp_*`), Algorithm 2 (IRKA fixed-point optimality `irka_fixed_point_satisfies_H2optimal`), and Algorithm 3 (pH-IRKA structure preservation `phIrka_preserves_pH` and right interpolation). |
| `HardyErrorBound.lean` | Section 3 | Spectral factorization `H(-s)ᵀ H(s) = Φ(s)`, vertical-supremum equality `‖F‖_{H₂(ℂ_+)} = ‖F‖_{L²(iℝ)}`, orthogonal splitting `L²(iℝ) = H₂(ℂ_+) ⊕ H₂(ℂ_-)`, and Theorem 3.1 (`thm_H2errorSpectralFactor`). |
| `H2Optimality.lean` | Section 2.4 | Cauchy integral inner-product formulas on `H₂(ℂ_+)` and Theorem 2.6 (`thm_H2optimal`, `thm_H2optimal_poleResidue_real`, `thm_H2optimal_poleResidue_complex`): necessary tangential and Hermite interpolation conditions for $\mathcal{H}_2$-optimal reduced-order models. |
| `SpectralFactorMOR.lean` | Section 3 | Algorithm 4 (`alg4D`, `alg4X`, `alg4C`), Remarks 1–4 (feedthrough preservation, Lyapunov uniqueness, Cholesky pH state transformation `remark3_phRepresentation_of_cholesky`, Petrov–Galerkin correction term, and Wilson Sylvester bounds), main passivity-preservation theorem (`theorem_alg4_preserves_passivity`), Example 3.3 (`exNoMin_not_isMinimal`), Remark 3.4 (`isMinimal_of_markov_match_and_rank`), and Remark 3.5 (`dual_popovFun_eq_dualKyp_quad`). |
| `BoundedRealKYP.lean` | Section 3 | General MIMO Bounded Real Lemma (`exists_isBoundedRealLureSolution`, `exists_posDef_isBoundedRealLureSolution`), right half-plane $H_\infty$ maximum-modulus principle, Cayley/Möbius state-space realization (`transferFun_cayleyTransform_eq`, `isMinimal_cayleyTransform`, `isHurwitzStable_cayleyTransform`, `isPositiveReal_cayleyTransform`), and contraction scaling limit. |
| `HankelMinimality.lean` | Sections 3, 4.2 | Hankel singular values, Theorem 3.6 (`thm_HankelSingularValuesSpectralFactor`, `thm_HankelSingularValuesSpectralFactor_of_passive`), unconditional bounded-real Lur'e equivalence, contractivity, and spectral factorization (`isBoundedReal_iff_exists_isBoundedRealLureSolution`, `boundedReal_contractivity`, `duhamelState_boundedReal_contractivity`, `exists_boundedReal_spectralFactor`), Möbius $\mathcal{H}_2$ error bounds (`h2RightNorm_moebius_sub_le`, `h2RightNorm_moebius_sub_le_spectralFactor`), and Section 4.2 linear poroelasticity pH realization and Hurwitz stability (`poro_isPHRepresentation`, `poro_isPassive`, `poro_isHurwitzStable`). |
| `ErrataWitnesses.lean` | `Formalization Notes` & checks | Compiling counterexamples on minimal Hurwitz-stable 2×2 systems for each source discrepancy and joint intended-domain non-vacuity checks across headline theorems. |
