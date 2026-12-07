# On the Classification of Stable Solutions of Some Elliptic Equations in Half-Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Foued Mtiri, Abdelbaki Selmi, and Cherif Zaidi**, *On the Classification of Stable Solutions of some elliptic equations in half-space* (`arXiv:2107.04999`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Every definition, remark, lemma, proposition, and theorem in the paper is formalized in full under standard Lean axioms with zero `sorry`s and zero external axioms:

- **Mixed nonlinear boundary value problems (Eqs. (1.2)–(1.3))**: classical $C^2(\overline{\mathbb{R}^N_+})$ solutions of $-\Delta u + \lambda u = |u|^{p-1} u$ in $\mathbb{R}^N_+$ ($N \ge 2$, $p > 1$, $\lambda > 0$) with $\frac{\partial u}{\partial \nu} = |u|^{q-1} u$ on $\Sigma_1 = \{x_N = 0, x_1 > 0\}$ ($q > 1$) and either $\frac{\partial u}{\partial \nu} = 0$ or $u = 0$ on $\Sigma_2 = \{x_N = 0, x_1 < 0\}$.
- **Stability, Morse index, and Remarks 1.1–1.3 (Definition 1.1, Eqs. (1.4) and (1.7))**: linearized quadratic form $Q_u(\varphi)$, equivalence between stability and Morse index $0$ (Remark 1.1(i)), exterior stability for finite Morse index solutions (Remark 1.1(ii)), supercritical exponent observations (Remark 1.2), and Liouville rigidity for $L^\infty$-bounded and $L^2$-doubling globally stable solutions via Eq. (1.7) (Remark 1.3).
- **A priori integral estimates (Proposition 1.1, Eqs. (1.5)–(1.6))**: annular $R^{-2}\int_{A_R^+} u^2$ and power-law $R^{N - 2\frac{p+1}{p-1}}$ bounds for solutions that are stable or stable outside a compact set.
- **Monotonicity formula and supercritical blow-down (Proposition 1.2, Eqs. (1.8)–(1.9))**: differentiation formula for $E(u, \tau)$, monotonicity for $2q - p - 1 \ge 0$, and blow-down uniqueness for $p > \frac{N+2}{N-2}$.
- **Half-ball and half-space Pohozaev and energy identities (Lemma 4.1, Eqs. (4.1) and (4.5)–(4.7))**: local half-ball identities and global passage to $R_n \to \infty$ under finite energy for all $N \ge 2$.
- **Main classification theorems (Theorems 1.1, 1.2, and 1.3)**: nonexistence of nontrivial globally stable solutions ($N = 2$ for all $p, q > 1$, and $N \ge 3$ for $1 < p \le \frac{N+2}{N-2}$ with $q > 1$ or $p > \frac{N+2}{N-2}$ with $2q - p - 1 \ge 0$), subcritical solutions stable outside a compact set under the $L^\infty(\mathbb{R}^N_+)$ smallness threshold, and critical/supercritical solutions stable outside a compact set for $N \ge 3$, $p \ge \frac{N+2}{N-2}$, and $2q - p - 1 \ge 0$.

## Section-to-Module Map

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.2)–(1.3), Definition 1.1, Eqs. (1.4) and (1.8)) | [`Defs.lean`](Papers/arxiv_2107_04999/Defs.lean) | `IsMixedNeumannSol`, `IsMixedDirichletSol`, `IsHalfSpaceMixedSol`, `stabilityForm`, `IsStableSol`, `IsStableOutsideCompact`, `HasMorseIndexEq`, `rescaledSol`, `monotonicityEnergy`, `bulkMonotonicityEnergy` |
| Section 1 Remark 1.1 (i)–(ii) & Section 2 Dirichlet cutoff | [`StabilityForm.lean`](Papers/arxiv_2107_04999/StabilityForm.lean) | `isStableSol_iff_hasMorseIndexEq_zero`, `HasMorseIndexEq.exists_isStableOutsideCompact`, `halfBall_weak_identity`, `stabilityForm_nonneg_of_isMixedDirichletSol` |
| Section 2 Proposition 1.1 (Eqs. (1.5)–(1.6)) & Section 1 Remark 1.3 (Eq. (1.7)) | [`EnergyEstimates.lean`](Papers/arxiv_2107_04999/EnergyEstimates.lean) | `integral_estimate_annulus_of_isStableOutsideCompact`, `integral_estimate_radius_of_isStableOutsideCompact`, `integral_estimate_annulus_of_isStableSol`, `integral_estimate_radius_of_isStableSol`, `exists_l2_doubling_seq_of_bounded`, `doubling_stable_eq_zero`, `bounded_stable_eq_zero` |
| Section 2 Proposition 1.2 (Eqs. (1.8)–(1.9)) | [`Monotonicity.lean`](Papers/arxiv_2107_04999/Monotonicity.lean) | `rescaledSol_pde`, `hasDerivAt_rescaledSol`, `hasDerivAt_monotonicityEnergy`, `monotoneOn_monotonicityEnergy`, `monotonicityEnergy_nonneg` |
| Section 3 Case 3 & Section 4.2 Step 2 (Eqs. (3.1)–(3.4)) | [`SupercriticalBlowdown.lean`](Papers/arxiv_2107_04999/SupercriticalBlowdown.lean) | `eq_zero_of_supercritical_integral_estimates` |
| Section 4 Lemma 4.1 (Eqs. (4.1) and (4.5)–(4.7)) | [`Pohozaev.lean`](Papers/arxiv_2107_04999/Pohozaev.lean) | `pohozaev_halfBall_identity`, `energy_halfBall_identity`, `pohozaev_halfSpace_identity`, `energy_halfSpace_identity`, `combined_pohozaev_energy_identity` |
| Sections 1, 3, and 4: Theorems 1.1–1.3 & Remark 1.2 | [`LiouvilleTheorems.lean`](Papers/arxiv_2107_04999/LiouvilleTheorems.lean) | `stable_eq_zero`, `two_q_sub_p_sub_one_nonneg_of_le`, `q_gt_critical_trace_of_supercritical`, `subcritical_stableOutsideCompact_eq_zero`, `supercritical_stableOutsideCompact_eq_zero` |

## Formalization Notes

- **Proposition 1.1 constant dependence (`EnergyEstimates.lean`)**: The source paper writes $C = C(N, p)$ informally in Proposition 1.1 (`main.tex`), whereas combining the stability inequality Eq. (2.2) and the weak identity Eq. (2.3) jointly for both the bulk $|u|^{p+1}$ term and the $\Sigma_1$ boundary $|u|^{q+1}$ term with $\alpha = \min(p, q)$ introduces dependence on $q$ as well. The formalized statements quantify $C = C(N, p, q) > 0$ uniformly over $\lambda$, $R_0$, $u$, $\mathcal{K}$, and $R$ (and take $\mathcal{K} \subset B_{R_0}$ in $\mathbb{R}^N$, which strictly generalizes $\mathcal{K} \subset B_{R_0}^+$), with $C_0 > 0$ independent of $R$ in the exterior stability case.
- **Remark 1.3 (`exists_l2_doubling_seq_of_bounded`, `doubling_stable_eq_zero`, `bounded_stable_eq_zero`)**: `exists_l2_doubling_seq_of_bounded` proves the $L^2$-doubling sequence condition Eq. (1.7) directly from $L^\infty(\mathbb{R}^N_+)$ boundedness (explicitly guarded via `eLpNorm u ⊤ (volume.restrict (upperHalfSpace hN)) ≠ ⊤`), `doubling_stable_eq_zero` establishes $u \equiv 0$ under the Eq. (1.7) hypothesis itself, and `bounded_stable_eq_zero` combines them to obtain the headline $L^\infty$-boundedness corollary.
- **Dimension $N = 2$ in Lemma 4.1 (`Pohozaev.lean`)**: `pohozaev_halfBall_identity` and all Section 4 global identities hold for all $N \ge 2$ (using the 0-dimensional Hausdorff counting measure on $\partial B_R \cap \Sigma_1 = \{(R, 0)\}$ when $N = 2$).
- **Standing parameter and domain conventions**: Proposition 1.1 and Remark 1.3 explicitly carry the standing hypotheses $p > 1$, $q > 1$, $\lambda > 0$ and integrate the boundary nonlinearity over $\Sigma_1 \cap B_R$ (`sigmaOneBall`). In Theorem 1.2, finiteness of the $L^\infty(\mathbb{R}^N_+)$ norm is explicitly guarded via `eLpNorm u ⊤ ... ≠ ⊤`. In Remark 1.1(ii), the compact set $\mathcal{K}$ is taken in $\mathbb{R}^N$ so that compactly supported test functions on $\overline{\mathbb{R}^N_+}$ are cleanly excluded from $\mathcal{K}$.

## Source & Attribution

- **Title**: *On the Classification of Stable Solutions of some elliptic equations in half-space*
- **Author(s)**: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi
- **Copyright**: Copyright © 2021 Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04999 (`arXiv:2107.04999v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
