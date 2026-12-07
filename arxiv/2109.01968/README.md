# Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints: Refined Bounds via Splitting (`arXiv:2109.01968v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Complement-decoupling hypothesis in Theorem 2 (Section III assumption (v), line 257, and Section IV-B, lines 464–505 of `GKYJournal2021.tex`)**:
   - **Source statement**: Assumption (v) defines the candidate coordinate-subset family $\Gamma$ solely by uniform positivity of the partial Jacobian determinant:
     $$\Gamma = \Bigl\{p \subseteq \{1,\dots,N\} : \exists c_p > 0 \text{ such that } \bigl|\det D f_w^p(x_{p_1},\dots,x_{p_{|p|}},x_{z_1},\dots,x_{z_{N-|p|}})\bigr| > c_p,\ \forall x \in \mathbb{R}^N, w \in \mathcal{W}\Bigr\}.$$
     In Section IV-B (lines 464–505), the proof fixes an initial complement vector $\hat{x}$, open-loop controls $u$, and noise realizations $w$, defines $\varphi_{t,u,w}(x) := \pi_p(\phi(t, (x, \hat{x}), u, w))$, and expands volumes along a single complement trajectory $y_t$ independent of $x$ using injectivity of the partial maps $f_{w_t}^p(\cdot, y_t)$.
   - **Note**: Without requiring that the complementary coordinates $\pi_{p^c}(f(z, w))$ are independent of $\pi_p(z)$, the complement trajectory $y_t(x) = \pi_{p^c}(\phi(t, (x, \hat{x}), u, w))$ depends on $x$, the slice maps $f_{w_t}^p(\cdot, y)$ need not be injective, and the capacity inequality can fail:
     1. *Non-injective partial map (`coupledDiffeoDynamics` in [`Examples.lean`](Papers/arxiv_2109_01968/Examples.lean))*: On $\mathbb{R}^3$ with trivial noise $\mathcal{W} = \{()\}$ and $p = \{0, 1\}$, the $C^\infty$ map
        $$f(x_1, x_2, y) = \bigl(e^{x_1}\cos(x_2 e^{-2x_1}),\, e^{x_1}\sin(x_2 e^{-2x_1}),\, \tfrac{1}{2} x_2 e^{-2x_1} + \arctan y\bigr)$$
        is globally injective on $\mathbb{R}^3$ (`coupledDiffeoDynamics_injective`) and satisfies $|\det D f^p(x_1, x_2, y)| = 1 > \tfrac{1}{2} > 0$ everywhere (`mem_unsplitGamma_coupledDiffeoDynamics`), yet $f^p((0, 0), 0) = (1, 0) = f^p((0, 2\pi), 0)$ (`not_injective_partialMap_coupledDiffeoDynamics`).
     2. *Periodic unsplit dynamics (`coupledLinearDynamics` in [`Examples.lean`](Papers/arxiv_2109_01968/Examples.lean)) and full-hypothesis counterexample*: On $\mathbb{R}^2$ with $B = 0$, trivial noise $\mathcal{W} = \{()\}$, and a $1$-symbol channel $\mathcal{M} = \{()\}$ ($C = \log_2 1 = 0$), the invertible linear system
        $$f(x, y) = \begin{pmatrix} 2 & 3 \\ -1 & -1 \end{pmatrix} \begin{pmatrix} x \\ y \end{pmatrix}$$
        satisfies $A^6 = I_2$ (`openLoopState_coupledLinearDynamics_six`), so every closed-loop trajectory is $6$-periodic and the Dirac measure at $0$ is stationary and ergodic (`isAMSErgodicWith_dirac_zero`). For $p = \{0\}$, $|\det D f^{\{0\}}(x, y)| = 2 > 1 > 0$ everywhere (`mem_unsplitGamma_coupledLinearDynamics`), giving $\log_2 |\det D f^{\{0\}}| = 1 > 0 = C$ (`channelCapacity_unit_lt_coupledLinearDynamics`). Note that `coupledLinearDynamics` with `Measure.dirac 0` violates Theorem 2's standing bounded-density assumptions (iv) and (vi) (at $x_0 = 0$, even a decoupled $1$-D expanding map violates the bound), and therefore illustrates periodic unsplit dynamics rather than a full-hypothesis counterexample. A genuine counterexample satisfying all assumptions (i)–(vi) of Theorem 2 is $f(z, w) = \tfrac{3}{4} A z + w$ with the same matrix $A$, i.i.d. $\mathcal{N}(0, I_2)$ noise, stationary Gaussian initial state $x_0 \sim \mathcal{N}(0, \Sigma)$ (admitting bounded joint and conditional densities), $B = 0$, and $C = 0$, which yields $\log_2(3/2) > 0 = C$.
   - **Formalization repair**: `splittingGamma` (`Defs.lean`) refines the uncoupled-unrestricted family `unsplitGamma` by requiring `IsComplementUncoupled p (fun z ↦ f (z, w))` for all $w \in \mathcal{W}$. This decoupling hypothesis holds unconditionally when $p = \{1, \dots, N\}$ (`isComplementUncoupled_univ`) and in Examples 1 and 2 of the paper (`mem_splittingGamma_ex1Dynamics`, `mem_splittingGamma_ex2Dynamics`).

2. **Block-diagonal coordinate-change narrowing in Remark 3 (Section III, lines 279–290 of `GKYJournal2021.tex`)**:
   - **Source statement**: Remark 3 states that the bound in Theorem 2 is invariant under a linear change of coordinates because the Jacobian determinant is invariant under linear coordinate changes.
   - **Note**: While full-Jacobian determinant invariance ($p = \{1, \dots, N\}$) holds under arbitrary linear equivalences (`partialJacobianDet_conj_linearEquiv` in [`CapacityBound.lean`](Papers/arxiv_2109_01968/CapacityBound.lean)), invariance of the partial Jacobian determinant $|\det D f_w^p|$ for a proper coordinate subset $p \neq \{1, \dots, N\}$ fails under general non-block-diagonal linear coordinate changes (for instance, swapping the two coordinates of Example 1 changes $|\det D f^{\{0\}}|$ from $2$ to $1/2$).
   - **Formalization repair**: [`CapacityBound.lean`](Papers/arxiv_2109_01968/CapacityBound.lean) establishes full-Jacobian invariance under arbitrary linear equivalences (`partialJacobianDet_conj_linearEquiv`) and partial-Jacobian invariance under block-diagonal linear equivalences respecting the splitting $(p, p^c)$ (`blockLinearEquiv`, `partialJacobianDet_conj_blockLinearEquiv`).

## Source & Attribution

- **Title**: *Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints: Refined Bounds via Splitting*
- **Author(s)**: Nicolás Garcia, Christoph Kawan, Serdar Yüksel
- **Copyright**: Copyright © 2021 Nicolás Garcia, Christoph Kawan, Serdar Yüksel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.01968 (`arXiv:2109.01968`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2109.01968v1` (`GKYJournal2021.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in `namespace Papers.arxiv_2109_01968` and are re-exported by `Papers.arxiv_2109_01968` (`Papers/arxiv_2109_01968.lean`).

The paper establishes a necessary lower bound on the noiseless channel capacity $C = \log_2 |\mathcal{M}|$ required for a causal coding and control policy to render a discrete-time nonlinear stochastic system
$$x_{t+1} = f(x_t, w_t) + B u_t$$
asymptotically mean stationary (AMS) ergodic with asymptotic mean $Q$:
$$\max_{p \in \Gamma} \iint \log_2 \bigl|\det D f_w^p(x_{p_1}, \dots, x_{p_{|p|}}, x_{z_1}, \dots, x_{z_{N-|p|}})\bigr|\, dQ(x)\, d\nu(w) \le C.$$

## Scope & Mathematical Notes

- **Scope**: Formalizes all definitions, lemmas, main theorem, remarks, and motivating examples from the compiled preprint `arXiv:2109.01968v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Complement decoupling (`splittingGamma`)**: As documented in `## Formalization Notes`, the slice volume-growth argument in Section IV-B of `arXiv:2109.01968v1` requires that the complementary coordinates $\pi_{p^c}(f(z, w))$ do not depend on $\pi_p(z)$ (`IsComplementUncoupled`). This condition is included in `splittingGamma` (while the uncoupled-unrestricted family is also defined as `unsplitGamma`), and concrete counterexamples showing why decoupling cannot be omitted are formalized in `Examples.lean`.

## Module Map

| Module | Source Correspondence (`GKYJournal2021.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2109_01968/Defs.lean) | Section I (Eq. (1)), Section III (Eq. (9), assumptions (i)–(vi)) | `channelCapacity`, `CodingControlPolicy`, `openLoopState`, `closedLoopState`, `coordProj`, `coordSplitEquiv`, `coordPermEquiv`, `partialMap`, `partialJacobianDet`, `unsplitGamma`, `IsComplementUncoupled`, `splittingGamma`, `AdmitsBoundedDensity`, `HasCondBoundedDensity` |
| [`AsymptoticErgodicity.lean`](Papers/arxiv_2109_01968/AsymptoticErgodicity.lean) | Section I-B (Definition 1, Theorem 1, Eq. (2)), Section IV-A (Eq. (13)) | `IsStationaryMeasure`, `HasAsymptoticMean`, `IsAMSMeasure`, `coordMarginal`, `IsErgodicMeasure`, `IsAMSErgodicWith`, `pointwise_ergodic_theorem`, `ams_ergodic_indicator_tendsto`, `tendsto_cesaro_of_orthogonal_bounded`, `joint_state_noise_indicator_tendsto` |
| [`StabilizationEntropy.lean`](Papers/arxiv_2109_01968/StabilizationEntropy.lean) | Section IV-A (Definition 2, Definition 3, Lemma 1, Eq. (12)) | `IsSpanningControlSet`, `minSpanningCard`, `enatLog2`, `stabilizationEntropy`, `epsRateFamily`, `exists_pos_epsRateFamily_valid`, `stabilizationEntropy_epsRateFamily_le_channelCapacity` |
| [`VolumeGrowth.lean`](Papers/arxiv_2109_01968/VolumeGrowth.lean) | Section IV-B (Proof of Theorem 2, Eqs. (16)–(19), lines 432–516) | `sliceFlow`, `complTrajectory`, `contDiff_sliceFlow`, `injective_sliceFlow`, `mul_volume_le_volume_image_partialMap_add`, `cellInfDet`, `cellVisitTimes`, `spanning_finset_card_volume_bound`, `partition_sum_le_of_card_bound` |
| [`ConditionalSlice.lean`](Papers/arxiv_2109_01968/ConditionalSlice.lean) | Section IV-B (conditional reduction lines 409–419, $\varepsilon \to 0^+$ limit lines 517–520, dyadic partitions) | `exists_condDistrib_slice_ae_one`, `finite_partition_capacity_bound`, `dyadicIcc`, `dyadicBox` |
| [`MonotoneApprox.lean`](Papers/arxiv_2109_01968/MonotoneApprox.lean) | Section IV-B (simple-function supremum and monotone convergence, lines 521–526) | `lintegral_logb_partialJacobianDet_sub_le` |
| [`CapacityBound.lean`](Papers/arxiv_2109_01968/CapacityBound.lean) | Section III (Theorem 2, Eq. (10), Remarks 1–3) | `capacity_bound_of_mem_splittingGamma`, `max_filtered_splittingGamma_capacity_bound`, `max_splittingGamma_capacity_bound`, `full_jacobian_capacity_bound`, `hasCondBoundedDensity_of_iIndepFun`, `partialJacobianDet_conj_linearEquiv`, `partialJacobianDet_conj_blockLinearEquiv` |
| [`Examples.lean`](Papers/arxiv_2109_01968/Examples.lean) | Section I-B (Example 1, Example 2) & `## Formalization Notes` counterexamples | `ex1Dynamics`, `mem_splittingGamma_ex1Dynamics`, `ex1Dynamics_capacity_bound`, `ex2Dynamics`, `mem_splittingGamma_ex2Dynamics`, `logb_partialJacobianDet_ex2Dynamics_refinement`, `ex2Dynamics_capacity_bound`, `coupledDiffeoDynamics`, `coupledLinearDynamics` |
