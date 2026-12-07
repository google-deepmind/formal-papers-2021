# Subdifferential Decomposition of 1D-Regularized Total Variation with Nonhomogeneous Coefficients

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shodai Kubota, *"Subdifferential decomposition of 1D-regularized total variation with nonhomogeneous coefficients"* (`arXiv:2104.10417`).

## Source & Attribution

- **Title**: *Subdifferential decomposition of 1D-regularized total variation with nonhomogeneous coefficients*
- **Author(s)**: Shodai Kubota
- **Copyright**: Copyright © 2021 Shodai Kubota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10417 (`arXiv:2104.10417v2`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2104_10417/` reside in `namespace Papers.arxiv_2104_10417` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

On $\Omega = (-L, L)$ ($0 < L < \infty$) with $H = L^2(-L, L)$, $V = H^1(-L, L)$, $V_0 = H^1_0(-L, L)$, and coefficients $\alpha, \beta \in H^1(-L, L)$ satisfying $\alpha \ge 0$ and $\min_{[-L, L]} \beta > 0$ (`CoeffHypothesis`), the formalization establishes:

1. **Lower semicontinuous envelope and Fenchel–Moreau duality** for the weighted total variation $V_\alpha(\theta)$ (`\eqref{V}`, `Remark \ref{Rem.V_alp}`, `\eqref{V_another}`): properness, convexity, weak sequential lower semicontinuity in $H$, smooth approximation by $H^1(-L, L)$ functions, and identification of $V_\alpha$ with the relaxation of $\tilde{V}_\alpha(\theta) = \int_\Omega \alpha |\partial_x \theta|\,dx$ via Fenchel–Moreau biconjugation.
2. **Subdifferential characterization of $W_\beta$** (`Remark \ref{Rem.W_bt}`): $\theta^* \in \partial W_\beta(\theta)$ iff $\theta \in V$, $\beta \partial_x \theta \in V_0$, and $\theta^* = -\partial_x(\beta \partial_x \theta)$ in $H$.
3. **Mosco convergence of regularized energies** (`Lemma \ref{Mosco.psi}`, `\eqref{phi.e}`): for $f^\varepsilon(y) = \sqrt{\varepsilon^2 + y^2}$, the approximating functionals $\Phi^\varepsilon_{\alpha,\beta}$ Mosco-converge to $\Phi_{\alpha,\beta} = V_\alpha + W_\beta$ on $H$ as $\varepsilon \downarrow 0$, implying graph convergence of $\partial \Phi^\varepsilon_{\alpha,\beta}$ to $\partial \Phi_{\alpha,\beta}$ (`Remark \ref{Rem.MG}`, Fact 1).
4. **Step 1 — Maximal monotonicity and identification of $\partial \Phi_{\alpha,\beta}$** (`\eqref{A.0}`--`\eqref{A.0f}`, `Remark \ref{lem.op.ap}`, `\eqref{claim3-01}`, `\eqref{claim4-01}`--`\eqref{claim4-13}`): Minty surjectivity $\mathrm{Ran}(I + \mathcal{A}^0) = H$ via coercive direct-method minimization for $I + \partial \Phi^\varepsilon_{\alpha,\beta}$ and Mosco graph passage as $\varepsilon \downarrow 0$, proving $\partial \Phi_{\alpha,\beta} = \mathcal{A}^0$.
5. **Step 2 — Subdifferential decomposition and $H^2$-regularity** (`Claims #1`--`#4`, `\eqref{target}`, `\eqref{elp01}`): using the single-valued Lipschitz inverse $\rho_{(\alpha,\beta)}^*(r) = ([r - \alpha]^+ - [r + \alpha]^-)/\beta$ of $\rho_{(\alpha,\beta)}(r) = \alpha \operatorname{Sgn}(r) + \beta r$, proving $\partial_x \theta \in H^1_0(-L, L)$, $\theta \in H^2(-L, L)$, $\beta \partial_x \theta \in H^1_0(-L, L)$, $\alpha \varpi^* \in H^1_0(-L, L)$, and the decomposition $\partial \Phi_{\alpha,\beta} = \partial V_\alpha + \partial W_\beta$ in $H \times H$.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (`\eqref{target}`, `\eqref{elp01}`) & Section 4 Step 2 (`Claims #1`--`#4`, `\eqref{step2-00}`--`\eqref{claim5-14}`) | `Papers/arxiv_2104_10417/MainTheorem.lean` | `claim1_h2_regularity`, `claim2_mem_subdifferential_wBeta`, `claim3_mem_subdifferential_vAlpha`, `claim4_subdifferential_sum`, `main_theorem_subdifferential_decomposition`, `elliptic_h2_regularity`, `main_theorem_nontrivial_instantiation` |
| Section 2 (`\eqref{ass01}`, `Example \ref{exConvex}`, `\eqref{Phi}`, `\eqref{V}`, `\eqref{W}`, `\eqref{phi.e}`, `\eqref{A.0}`--`\eqref{A.0f}`) | `Papers/arxiv_2104_10417/Defs.lean` | `HSpace`, `VSpace`, `V0Space`, `H2Space`, `W11Space`, `CoeffHypothesis`, `fEps`, `sgnSet`, `vAlpha`, `wBeta`, `phiAlphaBeta`, `phiEps`, `opAEpsGraph`, `opA0`, `rhoMap`, `rhoInv`, `exists_nontrivial_coeffHypothesis` |
| Section 2 (`Remark \ref{Rem.W_bt}`, `Remark \ref{lem.op.ap}`, `\eqref{claim4-12}`--`\eqref{claim4-13}`) | `Papers/arxiv_2104_10417/SobolevCalc.lean` | `w1p_value_injective`, `integral_value_mul_gradient_eq_neg_of_mem_v0Space`, `exists_vSpace_of_weak_ibp`, `exists_mul_vSpace`, `exists_div_vSpace_of_pos`, `posPartVSpace` |
| Section 2 & Section 4 (Rellich–Kondrachov compactness on `(-L, L)`, `\eqref{claim4-05}`, `\eqref{claim4-08}`) | `Papers/arxiv_2104_10417/Compactness.lean` | `exists_subseq_tendsto_toWeakSpace_hSpace`, `exists_subseq_weak_vSpace_and_strong_hSpace`, `tendsto_gradient_of_weighted_norm_sq_tendsto` |
| Section 2 (`Definition \ref{Def.Mosco}`, `Remark \ref{Rem.MG}`, `Example \ref{Rem.ExMG}`) | `Papers/arxiv_2104_10417/MoscoTheory.lean` | `tendsto_subdifferential_of_tendstoMosco`, `tendstoMosco_fEps`, `tendstoMosco_integralFEpsFunctional`, `ae_mem_sgnSet_of_tendsto_fEpsDeriv` |
| Section 2 (`\eqref{V}`, `\eqref{W}`, `\eqref{Phi}`, `Remark \ref{Rem.Phi_eps}`) | `Papers/arxiv_2104_10417/Functionals.lean` | `vAlpha_convex`, `lowerSemicontinuous_vAlpha`, `wBeta_convex`, `lowerSemicontinuous_wBeta`, `phiAlphaBeta_convex`, `lowerSemicontinuous_phiAlphaBeta` |
| Section 2 (`Remark \ref{Rem.V_alp}`, Fact 3) | `Papers/arxiv_2104_10417/VAlphaRelaxation.lean` | `exists_vSpace_primitive`, `exists_v0Space_tendsto_hSpace`, `exists_clamp_v0Space`, `vAlpha_eq_vTilde_of_vSpace` |
| Section 2 (`Remark \ref{Rem.V_alp}`, Fact 4) | `Papers/arxiv_2104_10417/FenchelMoreauVAlpha.lean` | `vAlphaUnrelaxed`, `exists_vSpace_tendsto_vTilde` |
| Section 2 (`Remark \ref{Rem.W_bt}`) | `Papers/arxiv_2104_10417/SubdifferentialWBeta.lean` | `mem_subdifferential_wBeta_iff` |
| Section 2 & Section 4 (`Remark \ref{Rem.Phi_eps}`, `Remark \ref{lem.op.ap}`, `\eqref{claim3-01}`) | `Papers/arxiv_2104_10417/Subdifferentials.lean` | `phiEps_zero_eq_phiAlphaBeta`, `opAEpsGraph_iff_mem_subdifferential_phiEps`, `opA0_subset_subdifferential_phiAlphaBeta` |
| Section 3 (`Lemma \ref{Mosco.psi}`, `\eqref{phi.e}`) | `Papers/arxiv_2104_10417/MoscoConvergencePhiEps.lean` | `tendstoMosco_phiEps` |
| Section 2 (`Remark \ref{Rem.Phi_eps}`, `\eqref{phi.e}`) | `Papers/arxiv_2104_10417/PhiEpsProperties.lean` | `phiEps_convex`, `lowerSemicontinuous_phiEps` |
| Section 4 Step 1 (`\eqref{claim4-01}`--`\eqref{claim4-13}`) | `Papers/arxiv_2104_10417/StepOne.lean` | `surjective_id_add_opA0`, `opA0_eq_subdifferential_phiAlphaBeta` |

## Formalization Notes

- **Test-function space in `V_α`**: `admissibleTestSet` uses `φ ∈ H¹₀(-L, L)` with `|φ| ≤ α` on `[-L, L]` instead of `φ ∈ V ∩ C_c(-L, L)` in `\eqref{V}`, which defines the identical supremum functional `V_α` by density of `C_c^∞(-L, L)` in `H¹₀(-L, L)`.
- **Full derivative in Claim #1 (`H²`-regularity)**: the formalization of `claim1_h2_regularity` computes the weak derivative of `([flux - α]⁺ - [flux + α]⁻) / β` via Lipschitz positive-part truncation (`posPartVSpace`) and quotienting by `β > 0`, accounting for the full `∂_x α` and `∂_x β` terms.
