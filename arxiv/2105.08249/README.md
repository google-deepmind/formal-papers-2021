# Formalization of `arXiv:2105.08249v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Bokalo and O. Sus, *Optimal Control Problems for Evolutionary
Variational Inequalities with Volterra type Operators* (`arXiv:2105.08249v1`), proved completely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization of M. Bokalo and O. Sus, *Optimal Control Problems for Evolutionary Variational
Inequalities with Volterra type Operators* (`arXiv:2105.08249v1`).

### Section 3: Condition `(\mathcal{A}_4)` and Remark 2 (`main.tex`, lines 368–413, eq. (12))

#### Description of the discrepancy

In Section 3 (`main.tex`, lines 368–373), condition `(\mathcal{A}_4)`
is stated as requiring `\mathcal{B} : C([0,T];H) \to L^\infty(0,T;H)` to be a **bounded linear
operator** satisfying the Volterra Lipschitz estimate

$$|\mathcal{B}(w_1)(t) - \mathcal{B}(w_2)(t)| \le L \int_0^t |w_1(s) - w_2(s)|\,ds.$$

Immediately below, Remark 2 (`main.tex`, lines 384–413, eq. (12)) introduces the
Carathéodory Nemytskii–Volterra operator

$$\widetilde{\mathcal{B}}(w)(t) := \widetilde{B}\Bigl(t, \int_0^t \widetilde{b}(t, s, w(s))\,ds\Bigr)$$

where `\widetilde{B}` and `\widetilde{b}` satisfy nonlinear Lipschitz and zero-at-zero
assumptions (1)–(2) (eqs. (13)–(14)), and states that `\widetilde{\mathcal{B}}` satisfies condition
`(\mathcal{A}_4)` with `L = L_1 L_2`.

Because `\widetilde{B}(t, \cdot)` and `\widetilde{b}(t, s, \cdot)` are only assumed Lipschitz and
zero-preserving rather than additive or linear, `\widetilde{\mathcal{B}}` need not be linear.

#### Lean counterexample on genuine carriers

In [`InitialValueProblem.lean`](Papers/arxiv_2105_08249/InitialValueProblem.lean), the theorem
`Papers.arxiv_2105_08249.exists_nemytskiiVolterra_not_additive` constructs the concrete operator
over `H = \mathbb{R}`, `T = 1` with `\widetilde{B}(t, v) = |v|` and `\widetilde{b}(t, s, v) = v`:

- Every assumption of Remark 2 is verified (`L_1 = L_2 = 1`), and
  `isVolterraLipschitz_nemytskiiVolterra` proves that `\widetilde{\mathcal{B}}` satisfies the
  Volterra Lipschitz bound `IsVolterraLipschitz` with constant `L = 1`.
- For the constant trajectories `w_1 \equiv 1` and `w_2 \equiv -1` in `C([0,1]; \mathbb{R})`,
  `\widetilde{\mathcal{B}}(w_1 + w_2)(t) = 0` whereas
  `\widetilde{\mathcal{B}}(w_1)(t) + \widetilde{\mathcal{B}}(w_2)(t) = 2t > 0` for all
  `t \in (0, 1)`, so `\widetilde{\mathcal{B}}(w_1 + w_2)` is not even a.e. equal to
  `\widetilde{\mathcal{B}}(w_1) + \widetilde{\mathcal{B}}(w_2)` on `(0, 1)`.

#### Repaired formalization

In [`Defs.lean`](Papers/arxiv_2105_08249/Defs.lean), `IsVolterraLipschitz` formulates condition `(\mathcal{A}_4)` using
zero-preservation (`\mathcal{B}(0) = 0` a.e.), a.e. strong measurability, and the Volterra
Lipschitz bound, without requiring linearity or additivity. Under this sharper hypothesis:

- Linear integral operators (`isVolterraLipschitz_integralOp`) and Carathéodory
  Nemytskii–Volterra operators (`isVolterraLipschitz_nemytskiiVolterra`) both satisfy
  `IsVolterraLipschitz`.
- Theorems 1, 2, and 3 (`unique_isVolterraInclusionSol`,
  `existsUnique_isVolterraInclusionSol_and_energy_estimate`,
  `existsUnique_isVolterraInclusionSol`, `exists_optimalControl`, and
  `exists_optimalControl_weightedControlSpace`) are proved without linearity of `\mathcal{B}`,
  and strictly generalize the stated linear-operator case.

### Sections 4–5: Non-emptiness guard in Theorem 3

In Theorem 3 (`exists_optimalControl` and `exists_optimalControl_weightedControlSpace`), we include
the explicit routine non-emptiness guard `hU_ne : U_ad.Nonempty`, which is omitted from the
statement in Section 4 (`main.tex`, line 540) but implicitly used in Section 5 (`main.tex`, line 547)
when picking a minimizing sequence in `U_ad`.

## Source & Attribution

- **Title**: *Optimal Control Problems for Evolutionary Variational Inequalities with Volterra type Operators*
- **Author(s)**: M. Bokalo, O. Sus
- **Copyright**: Copyright © 2021 M. Bokalo, O. Sus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08249 (`arXiv:2105.08249v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, lemmas, propositions, and theorems in `Papers.arxiv_2105_08249`
  are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
  `sorry`s and zero external axioms.
- In particular, Theorems 1–3, Rockafellar's maximal monotonicity of the subdifferential for proper
  convex lower semicontinuous functionals, Aubin's compactness theorem, and Brézis's existence theorem
  for Hilbert-space subdifferential evolutions (`y' + ∂ψ(y) ∋ h`) are proved from first principles
  inside the formalization (reusing existing `Mathlib`, `TauCeti`, and `PaperLib` carriers and
  variational/monotone-operator infrastructure).
- Following Section 3 (`## Formalization Notes`), condition `(\mathcal{A}_4)` (`IsVolterraLipschitz`) omits the
  unused linearity requirement so that both linear Volterra integral operators and nonlinear
  Carathéodory Nemytskii–Volterra operators are covered by Theorems 1–3.
- Section 1 presents an introductory PDE example (`V = W^{1,p}(\Omega)`, `H = L^2(\Omega)`,
  `A v = -\Delta_p v + |v|^{p-2}v`) illustrating the abstract evolution-triple framework; the
  abstract theorems of Sections 2–5 are established for general separable reflexive evolution triples
  `ι : V →L[ℝ] H`, together with a concrete infinite-dimensional Hilbert realization
  `diagCompactEmbedding : ℓ²(ℕ) →L[ℝ] ℓ²(ℕ)` and obstacle potential `lpTwoObstaclePotential p`
  witnessing joint non-vacuity (`exists_joint_nonvacuous_optimalControl`).

## Section-to-Module Map

| Paper section / labels | Module | Main Lean declarations |
|:--- |:--- |:--- |
| §§2–4 definitions (eq. (8), `W_q^1`, `(\mathcal{A}_1)`–`(\mathcal{A}_4)`, Definition 1, `U`, eqs. (22)–(23)) | [`Defs.lean`](Papers/arxiv_2105_08249/Defs.lean) | `IsEvolutionTriple`, `Wp1Evolution`, `effDomain`, `IsConvexPotential`, `IsLscPotential`, `subdiffDomain`, `IsCoercivePotential`, `IsVolterraLipschitz`, `IsVolterraInclusionSol`, `energyBoundConst`, `weightedControlMeasure`, `WeightedControlSpace`, `costFunctional`, `IsOptimalControl` |
| §2 calculus, Proposition 1, Proposition 2, eq. (9) | [`EvolutionTriple.lean`](Papers/arxiv_2105_08249/EvolutionTriple.lean) | `hasWeakLineDerivOn_norm_sq_of_gelfandDual_Lp`, `Wp1Evolution.toContinuousMap`, `Wp1Evolution.norm_sq_sub_norm_sq_eq_integral`, `norm_le_liminf_of_tendsto_toWeakSpace`, `norm_le_liminf_of_tendsto_toWeakDual`, `exists_subseq_tendsto_compLp_and_continuous_of_hasWeakLineDerivOn` |
| §3 / §5 Hilbert extension, Rockafellar maximal monotonicity, Pettis lift | [`HilbertExtension.lean`](Papers/arxiv_2105_08249/HilbertExtension.lean) | `IsEvolutionTriple.separableSpace`, `hilbertExtension`, `isProperPotential_hilbertExtension`, `lowerSemicontinuous_hilbertExtension`, `mem_subdifferential_hilbertExtension_iff`, `isMaximalMonotone_subdifferential_hilbertExtension`, `memLp_top_lift_of_continuous_comp_eq` |
| §3 / §5 maximal-monotone demi-closedness & Brézis evolution (`y' + ∂ψ(y) ∋ h`) | [`SubdifferentialEvolution.lean`](Papers/arxiv_2105_08249/SubdifferentialEvolution.lean) | `ae_mem_of_tendsto_weak_and_strong_maximalMonotone`, `norm_sq_sub_norm_sq_eq_two_mul_integral_inner`, `exists_subdiff_evolution_sol`, `subdiff_evolution_stability` |
| §3 Remarks 1–3, Theorem 1, Theorem 2 (eq. (18)) | [`InitialValueProblem.lean`](Papers/arxiv_2105_08249/InitialValueProblem.lean) | `zero_mem_subdifferential_zero_of_isCoercivePotential`, `isVolterraLipschitz_integralOp`, `isVolterraLipschitz_nemytskiiVolterra`, `exists_nemytskiiVolterra_not_additive`, `mem_subdifferential_add_indicator_iff`, `variationalInequality_of_isVolterraInclusionSol`, `unique_isVolterraInclusionSol`, `existsUnique_isVolterraInclusionSol_and_energy_estimate`, `existsUnique_isVolterraInclusionSol` |
| §4 weighted control space `U = L^2_ω(0, T; H*)` & infinite-dimensional triple | [`ControlSpace.lean`](Papers/arxiv_2105_08249/ControlSpace.lean) | `weightedControlSpace_inner_eq_integral`, `weightedControlSpace_norm_sq_eq_integral`, `memLp_weightedControlMeasure_iff_locallyMemLp`, `diagCompactEmbedding`, `isEvolutionTriple_diagCompactEmbedding`, `not_finiteDimensional_lpTwoNat`, `lpTwoObstaclePotential` |
| §§4–5 optimal control existence (Theorem 3) & joint non-vacuity | [`OptimalControl.lean`](Papers/arxiv_2105_08249/OptimalControl.lean) | `stateTrajectory`, `stateTrajectory_solves_and_energy_estimate`, `exists_optimalControl`, `exists_optimalControl_weightedControlSpace`, `exists_joint_nonvacuous_optimalControl` |
