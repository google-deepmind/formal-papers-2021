# Formalization of `arXiv:2111.02384v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations"* (`arXiv:2111.02384v5`, source `SchNM_MM_Malay.tex`).

**Scope and axioms**: All definitions, intermediate lemmas, main theorems, sharpness examples, and formalization note counterexamples from `SchNM_MM_Malay.tex` (lines 1–1276) are formalized inside `namespace Papers.arxiv_2111_02384` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Three compiled statement and formula discrepancies discovered during formalization are witnessed by explicit counterexample theorems and paired with amended forms in `## Formalization Notes`.

## Formalization Notes

During formalization of M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations"* (`arXiv:2111.02384v5`, source `SchNM_MM_Malay.tex`), three compiled mathematical discrepancies were identified. Each discrepancy is witnessed in Lean 4 by a public counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and each has a sharp amended form used in all downstream proofs.

### Statement and Formula Discrepancies

#### 1. Lemma 2.7 (`SchNM_MM_Malay.tex:530-564`)

- **Source statement**: For every `z₀ ∈ 𝔹₁`, Lemma 2.7 (citing Chen–Liu–Pan) states:
  $$D\varphi_\xi(z_0)^\dagger \varphi_\xi(z_0) = \frac{1 - \|\xi\|^2}{|1 - \langle z_0, \xi \rangle|^2} z_0.$$
- **Note**: In the proof (`SchNM_MM_Malay.tex:548-561`), the coefficient of `ξ` only vanishes when `‖z₀‖² = 1` (i.e., on the boundary `∂𝔹₁`). Inside the open unit ball `𝔹₁`, the exact adjoint identity has an additional radial-deficiency term along `ξ`:
  $$D\varphi_\xi(z_0)^\dagger \varphi_\xi(z_0) = \frac{1 - \|\xi\|^2}{\|1 - \langle \xi, z_0 \rangle\|^2} z_0 + \frac{(1 - \|\xi\|^2)(\|z_0\|^2 - 1)}{\|1 - \langle \xi, z_0 \rangle\|^2 (1 - \langle z_0, \xi \rangle)} \xi.$$
- **Formal counterexample**: `Papers.arxiv_2111_02384.lemma_2_7_counterexample` (`HilbertHalfSpace.lean:1232`) exhibits `H₁ = ℂ`, `ξ = 1/2 ∈ 𝔹₁`, `z₀ = 0 ∈ 𝔹₁`, for which the claimed right-hand side is `0` while `Dφ_ξ(0)† (φ_ξ(0)) = -3 / 8 ≠ 0`.
- **Amended form and downstream impact**: `Papers.arxiv_2111_02384.adjoint_fderiv_unitBallMobius_apply` establishes the exact closed-ball formula, and `Papers.arxiv_2111_02384.adjoint_fderiv_unitBallMobius_sphere` (along with `Papers.arxiv_2111_02384.realAdjoint_fderiv_unitBallMobius_sphere`) proves the stated formula for all `z₀ ∈ ∂𝔹₁`. Because Proposition 2.9 applies Lemma 2.7 only at boundary points `z₀ ∈ ∂𝔹₁`, Proposition 2.9 (`Papers.arxiv_2111_02384.proposition_2_9`) holds as stated.

#### 2. Constant Factor in the `s⁻` Remark after Proposition 2.4 (`SchNM_MM_Malay.tex:466`)

- **Source statement**: Following Proposition 2.4 (`SchNM_MM_Malay.tex:460-465`), line 466 writes:
  $$s^-(\lvert P_c b \rvert) = \frac{1 - \lvert a \rvert}{1 + \lvert a \rvert} = e^-(\lvert a \rvert),$$
  where $a = \tan(\lvert P_c b \rvert \pi / 4)$.
- **Note**: Line 466 omits the factor `2 / π` that appears correctly in Proposition 2.4 (`SchNM_MM_Malay.tex:464`) and in the definition of `s⁻` in Proposition 2.5 (`SchNM_MM_Malay.tex:483`, `s⁻(x) = (2 / π) cot((π / 4)(1 + x))`).
- **Formal counterexample**: `Papers.arxiv_2111_02384.proposition_2_4_line466_counterexample` (`PluriharmonicSchwarz.lean:483`) exhibits `b = 0 ∈ 𝔻`, `c = 1 ∈ ∂𝔻`, giving `a = 0`, `(1 - |a|) / (1 + |a|) = 1`, and `sMinus |⟪b, c⟫_ℝ| = 2 / π ≠ 1`.
- **Amended form**: Proposition 2.4 (`Papers.arxiv_2111_02384.proposition_2_4`) is formalized with the exact bound `(2 / π) * ((1 - |a|) / (1 + |a|)) ≤ ‖d‖` matching `SchNM_MM_Malay.tex:464` and `sMinus`.

#### 3. Conjugate Omission in the Antilinear Adjoint Definition (`SchNM_MM_Malay.tex:597`)

- **Source statement**: In the proof of Claim 2.8 (`SchNM_MM_Malay.tex:597`), the adjoint `L₂‡` of a bounded complex-antilinear operator `L₂ : H₁ → H₂` is characterized by $\langle L_2^\ddagger(w), z \rangle = \langle w, L_2(z) \rangle$ for all `z ∈ H₁` and `w ∈ H₂`.
- **Note**: Because $\langle \cdot, \cdot \rangle$ is antilinear in one slot and linear in the other, $\langle w, L_2(z) \rangle$ has the same homogeneity in `z` as $\overline{\langle L_2^\ddagger(w), z \rangle}$ rather than $\langle L_2^\ddagger(w), z \rangle$; the conjugate-free identity cannot hold for any nonzero antilinear operator. The correct characterization is $\langle L_2^\ddagger w, z \rangle = \overline{\langle w, L_2 z \rangle}$, whose real part matches the real inner-product adjoint $\mathrm{Re}\,\langle L_2^\ddagger w, z \rangle = \mathrm{Re}\,\langle w, L_2 z \rangle$.
- **Formal counterexample**: `Papers.arxiv_2111_02384.antilinearAdjoint_paper_eq_false` (`HilbertHalfSpace.lean:837`) proves on `H₁ = H₂ = ℂ` with `L₂ = conj` that no bounded antilinear map `T : ℂ →SL[starRingEnd ℂ] ℂ` satisfies `⟪T w, z⟫ = ⟪w, L₂ z⟫` (under either inner-product linearity convention, tested at `w = 1`, `z = i`).
- **Amended form**: `Papers.arxiv_2111_02384.antilinearAdjoint` constructs the bounded antilinear adjoint satisfying `⟪antilinearAdjoint L₂ w, z⟫ = conj ⟪w, L₂ z⟫` (`antilinearAdjoint_inner_left`) and `realAdjoint (antilinearToRealCLM L₂) = antilinearToRealCLM (antilinearAdjoint L₂)` (`realAdjoint_antilinear`), leaving Claim 2.8 (`Papers.arxiv_2111_02384.claim_2_8_complexLinear`) intact.

### Minor Typographical Notes in Proofs and Exposition

The following two proof/prose typos do not affect any theorem or lemma statement:

- **Proof of Proposition 2.9 (`SchNM_MM_Malay.tex:621`)**: writes $\varphi_\xi(z_0) = p \in \partial \mathbb{B}_2$ instead of $p \in \partial \mathbb{B}_1$ (since $\varphi_\xi$ maps $\overline{\mathbb{B}_1}$ to itself). `Papers.arxiv_2111_02384.proposition_2_9` uses `p ∈ ∂𝔹₁`.
- **Section 4 Hopf-condition discussion (`SchNM_MM_Malay.tex:1155`)**: writes $b_i(x) = \frac{2(n - 2)}{1 - |x|^2}$ for the first-order coefficients of $\Delta_0$, omitting the coordinate factor $x_i$ present in the definition of $\Delta_0$ at `SchNM_MM_Malay.tex:932`. `Papers.arxiv_2111_02384.inv_quarter_mul_hyperbolicLaplacian_eq_ellipticOperator` and `hyperbolicLaplacian_drift_unbounded` use the exact drift vector field `((2 * (n - 2)) / (1 - ‖x‖ ^ 2)) • x` from `L932`.

## Source & Attribution

- **Title**: *The Boundary Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations*
- **Author(s)**: M. Mateljević, N. Mutavdžić
- **Copyright**: Copyright © 2021 M. Mateljević, N. Mutavdžić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02384 (`arXiv:2111.02384v5`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Foundations

The formalization builds directly on canonical shared types and analytic theorems across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Harmonic and inner-product infrastructure (`Mathlib`)**: `InnerProductSpace.HarmonicOnNhd` (`harmonicAt_congr_nhds` in [`HigherDimHarmonic.lean`](Papers/arxiv_2111_02384/HigherDimHarmonic.lean)), `InnerProductSpace.complexToReal`, `Laplacian` (`Mathlib.Analysis.InnerProductSpace.Laplacian`, `Δ`), Hahn–Banach norming functionals (`exists_dual_vector`), `ordinaryHypergeometric` (`₂F₁`), and Bochner integral calculus (vector-valued Hilbert and Banach pluriharmonicity are defined in [`Defs.lean`](Papers/arxiv_2111_02384/Defs.lean) as `IsHilbertPluriharmonicOn` and `IsBanachPluriharmonicOn` on top of `HarmonicOnNhd` and `StrongDual`).
- **Unit-ball automorphisms, spherical caps, and invariant measures (`PaperLib`)**: `Complex.unitBallMobius` (`PaperLib.Geometry.BoundedSymmetricDomain.UnitBall`, `PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure`), `Complex.IsBiholomorphicOn` (`PaperLib.Analysis.SeveralComplexVariables.Biholomorphism`), spherical caps `Metric.openSphericalCap` / `Metric.closedSphericalCap` (`PaperLib.Geometry.Sphere.Cap`, `PaperLib.Geometry.Sphere.CapMeasure`), Euler integrals for `₂F₁` (`Real.ordinaryHypergeometric_eq_euler_integral` in `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss`), orthogonal Haar measures (`PaperLib.MeasureTheory.Geometric.GrassmannianMeasure`), and uniform-sphere integral formulas (`PaperLib.Probability.Moments.UniformSphere`).
- **Poisson integrals, maximum principles, and special functions (`TauCeti`)**: `TauCeti.ballPoissonKernel`, `TauCeti.ballPoissonIntegral`, `TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd`, `TauCeti.harmonicOnNhd_ballPoissonIntegral`, `TauCeti.tendsto_setIntegral_ballPoissonKernel_away` (`TauCeti.Analysis.PDE.GreenFunction.Ball`, `TauCeti.Analysis.PDE.GreenFunction.BoundaryConcentration`, `TauCeti.Analysis.PDE.PoissonIntegral.Ball`), `TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, `TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv` (`TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence`, `TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma`), parametric integral differentiation (`TauCeti.Analysis.Calculus.ParametricIntegral`, `TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral`), `TauCeti.Probability.uniformSphereMeasure`, `TauCeti.roundSphereVolume`, `TauCeti.regularizedIncompleteBeta`, `TauCeti.inverseRegularizedIncompleteBeta`, Schwarz–Pick estimates (`TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic`), and weak-`L²` sequential compactness (`TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact`, `TauCeti.MeasureTheory.Function.Lp.UniformConvex`).

## Module Overview

| Module | Source Coverage | Key Public Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2111_02384/Defs.lean) | Defs 2.1, 2.2, L689; `s⁻`, `σ_*(n)`, `α(c)`, `Δ₀`, `P_hyp`, `M_c^n`, `m_c^n`, `C_m`, `D_n(a)` | `realAdjoint`, `halfSpace`, `realHalfSpace`, `IsHilbertPluriharmonicOn`, `IsBanachPluriharmonicOn`, `sMinus`, `sphereSurfaceConstant`, `realSphericalCapAngle`, `hyperbolicLaplacian`, `IsHyperbolicHarmonicOn`, `hyperbolicPoissonKernel`, `hyperbolicPoissonIntegral`, `harmonicExtremalUpper`, `harmonicExtremalLower`, `hyperbolicExtremalUpper`, `hyperbolicExtremalLower`, `kalajConstant`, `burgethConstant` |
| [`HilbertHalfSpace.lean`](Papers/arxiv_2111_02384/HilbertHalfSpace.lean) | Claim 2.3, `L_ℝ = L_ℂ ⊕ L̄_ℂ`, Claim 2.8, Lemma 2.6, Lemma 2.7 | `claim_2_3_tangent`, `claim_2_3_halfSpace`, `boundary_normal_eq_smul_ball`, `real_boundary_normal_eq_smul_ball`, `realMixedAdjoint`, `mixed_boundary_normal_eq_smul_ball`, `linearMap_real_eq_complex_add_antilinear`, `claim_2_8_complexLinear`, `antilinearAdjoint`, `antilinearAdjoint_paper_eq_false`, `mobiusA`, `isBiholomorphicOn_nhd_closedBall_unitBallMobius`, `adjoint_fderiv_unitBallMobius_apply`, `lemma_2_7_counterexample`, `adjoint_fderiv_unitBallMobius_sphere` |
| [`SphericalMeasure.lean`](Papers/arxiv_2111_02384/SphericalMeasure.lean) | Prop 4.1, cap measures, extremal bounds, Poisson kernel mass-1 | `integral_uniformSphereMeasure_inner`, `integral_toSphere_inner`, `uniformSphereMeasure_closedSphericalCap_cos_angle`, `harmonicExtremalUpper_eq_ballPoissonIntegral`, `hyperbolicExtremalUpper_eq_hyperbolicPoissonIntegral`, `integral_hyperbolicPoissonKernel`, `hyperbolicPoissonIntegral_const` |
| [`ExtremalDerivatives.lean`](Papers/arxiv_2111_02384/ExtremalDerivatives.lean) | Lemma 4.3, Lemma 4.5, `D₂(a) = s⁻(a)` | `harmonicExtremalUpperCl`, `hyperbolicExtremalUpperCl`, `hasDerivWithinAt_harmonicExtremalUpperCl_one`, `burgethConstant_pos`, `hasDerivWithinAt_hyperbolicExtremalUpperCl_one`, `realSphericalCapAngle_two`, `burgethConstant_two_eq_sMinus` |
| [`PluriharmonicSchwarz.lean`](Papers/arxiv_2111_02384/PluriharmonicSchwarz.lean) | Prop 2.4, Prop 2.5, Thm 1.1, Prop 1.2, Prop 2.9, Thm 3.1, Thm 1.3 | `harmonicOnNhd_real_strip_le`, `proposition_2_4`, `proposition_2_4_line466_counterexample`, `proposition_2_5`, `theorem_1_1`, `proposition_1_2`, `IsHilbertPluriharmonicOn.comp_unitBallMobius`, `proposition_2_9`, `theorem_3_1`, `theorem_1_3` |
| [`HyperbolicPoisson.lean`](Papers/arxiv_2111_02384/HyperbolicPoisson.lean) | `Δ₀` maximum principle, `Δ₀`-harmonicity and boundary convergence of `P_hyp[f]` | `inv_quarter_mul_hyperbolicLaplacian_eq_nonDivergence`, `le_of_hyperbolicLaplacian_nonneg_closedBall`, `isHyperbolicHarmonicOn_hyperbolicPoissonIntegral`, `tendsto_hyperbolicPoissonIntegral`, `eqOn_hyperbolicPoissonIntegral_of_isHyperbolicHarmonicOn`, `abs_hyperbolicPoissonIntegral_le` |
| [`KalajAndDerivatives.lean`](Papers/arxiv_2111_02384/KalajAndDerivatives.lean) | Lemma 2.11 (`C_m`) | `kalajProfile`, `hasDerivAt_harmonicExtremalUpper_half`, `kalajProfile_one_eq_kalajConstant`, `burgethConstant_zero_eq_kalajConstant`, `kalajConstant_pos`, `strictAntiOn_kalajProfile`, `kalajConstant_lt_kalajProfile` |
| [`HarmonicPoissonRep.lean`](Papers/arxiv_2111_02384/HarmonicPoissonRep.lean) | Bounded harmonic Poisson representation (`L694–698`) and cap boundary convergence | `exists_weak_L2_subseq_on_sphere`, `exists_ballPoissonIntegral_eq_of_harmonicOnNhd`, `ballPoissonIntegral_zero_eq_integral_uniformSphereMeasure`, `tendsto_ballPoissonIntegral_closedSphericalCap` |
| [`HyperbolicHopf.lean`](Papers/arxiv_2111_02384/HyperbolicHopf.lean) | Hopf Lemma (Gilbarg–Trudinger, Lem 3.4) and hyperbolic counterexample (`L1115–1157`) | `ellipticOperator`, `hopf_lemma_interior_sphere`, `hyperbolicHopfCounterexampleFn`, `isHyperbolicHarmonicOn_hyperbolicHopfCounterexampleFn`, `hyperbolicLaplacian_drift_unbounded`, `hyperbolicHopf_counterexample` |
| [`HyperbolicPoissonRep.lean`](Papers/arxiv_2111_02384/HyperbolicPoissonRep.lean) | Hyperbolic-harmonic mean-value property and Poisson representation (`L939–955`) | `integral_uniformSphereMeasure_smul_of_isHyperbolicHarmonicOn`, `exists_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonicOn`, `hyperbolicPoissonIntegral_zero_eq_integral_uniformSphereMeasure` |
| [`Burgeth.lean`](Papers/arxiv_2111_02384/Burgeth.lean) | Burgeth's theorem with equality rigidity (`L982–992`), Kalaj (1.4)–(1.5) | `burgeth_harmonic`, `burgeth_harmonic_eq_right`, `burgeth_harmonic_eq_left`, `burgeth_hyperbolic`, `burgeth_hyperbolic_eq_right`, `burgeth_hyperbolic_eq_left`, `kalajUpperExtremal`, `kalaj_1_5_eq_harmonicExtremalUpper_half`, `kalaj_1_4` |
| [`HigherDimHarmonic.lean`](Papers/arxiv_2111_02384/HigherDimHarmonic.lean) | Theorem 2.12 and Theorem 4.4 with sharpness | `theorem_2_11_limsup`, `theorem_2_11_limsup_of_isBoundedUnder`, `theorem_2_11_fderiv`, `theorem_2_11_differentiableAt`, `theorem_2_11_sharp_two`, `theorem_4_4_limsup`, `theorem_4_4_limsup_of_isBoundedUnder`, `theorem_4_4_fderiv`, `theorem_4_4_differentiableAt`, `theorem_4_4_sharp` |

## Source Results Map

| Paper Result (`SchNM_MM_Malay.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Theorem 1.1 (`L218–230`) | `theorem_1_1`, `theorem_1_1_contDiffAt` | Formalized |
| Proposition 1.2 (`L241–244`) | `proposition_1_2`, `proposition_1_2_differentiableAt` | Formalized |
| Theorem 1.3 (Chen–Hamada–Ponnusamy–Vijayakumar, Thm 3.3, `L254–262`) | `theorem_1_3`, `theorem_1_3_differentiableAt` | Formalized |
| Definitions 2.1–2.2 (`L342–360`), §3 Banach (`L897–900`) | `IsHilbertPluriharmonicOn`, `IsBanachPluriharmonicOn` | Formalized |
| Claim 2.3 (`L406–428`) | `claim_2_3_tangent`, `claim_2_3_halfSpace`, `boundary_normal_eq_smul_ball` | Formalized |
| Proposition 2.4 (`L460–465`; `L466` remark) | `proposition_2_4`, `proposition_2_4_fderiv`, `proposition_2_4_line466_counterexample` | Formalized (remark discrepancy logged) |
| Proposition 2.5 (`L474–487`) | `proposition_2_5`, `proposition_2_5_differentiableAt` | Formalized |
| Lemma 2.6 (`L508–518`) | `mobiusA_comp_mobiusA`, `mobiusA_apply_self`, `isBiholomorphicOn_nhd_closedBall_unitBallMobius` | Formalized |
| Lemma 2.7 (`L530–564`) | `lemma_2_7_counterexample`, `adjoint_fderiv_unitBallMobius_apply`, `adjoint_fderiv_unitBallMobius_sphere` | Repaired on `∂𝔹₁` + counterexample on `𝔹₁` |
| Claim 2.8 & operator splitting (`L576–598`) | `linearMap_real_eq_complex_add_antilinear`, `claim_2_8_complexLinear`, `antilinearAdjoint_paper_eq_false` | Repaired conjugate identity + counterexample |
| Proposition 2.9 (`L601–612`) | `proposition_2_9`, `proposition_2_9_differentiableAt` | Formalized |
| Definition 2.10 (`L689–691`) & Kalaj (1.4)–(1.5) (`L699–710`) | `HarmonicOnNhd`, `kalajUpperExtremal`, `kalaj_1_5_eq_harmonicExtremalUpper_half`, `kalaj_1_4` | Formalized |
| Lemma 2.11 (`L718–724`) | `kalajProfile`, `burgethConstant_zero_eq_kalajConstant`, `strictAntiOn_kalajProfile` | Formalized |
| Theorem 2.12 (`L731–745`) | `theorem_2_11_limsup`, `theorem_2_11_fderiv`, `theorem_2_11_differentiableAt`, `theorem_2_11_sharp_two` | Formalized |
| Theorem 3.1 (`L902–908`) | `theorem_3_1`, `theorem_3_1_differentiableAt` | Formalized |
| Hyperbolic-harmonic def (`L931–933`) & kernel mass-1 (`L947–949`) | `hyperbolicLaplacian`, `IsHyperbolicHarmonicOn`, `integral_hyperbolicPoissonKernel` | Formalized |
| Proposition 4.1 (`L969–972`) | `integral_uniformSphereMeasure_inner`, `integral_toSphere_inner` | Formalized |
| Burgeth's Theorem (`L982–992`) | `burgeth_harmonic`, `burgeth_harmonic_eq_right`/`left`, `burgeth_hyperbolic`, `burgeth_hyperbolic_eq_right`/`left` | Formalized |
| Lemma 4.3 (`L995–997`) | `hasDerivWithinAt_harmonicExtremalUpperCl_one`, `burgethConstant_pos` | Formalized |
| Theorem 4.4 (`L1093–1102`) | `theorem_4_4_limsup`, `theorem_4_4_fderiv`, `theorem_4_4_differentiableAt`, `theorem_4_4_sharp` | Formalized |
| Lemma 4.5 (`L1115–1118`) | `hasDerivWithinAt_hyperbolicExtremalUpperCl_one` | Formalized |
| Hopf Lemma (`L1142–1153`) & counterexample (`L1155–1157`) | `hopf_lemma_interior_sphere`, `hyperbolicLaplacian_drift_unbounded`, `hyperbolicHopf_counterexample` | Formalized |

## Verification

All Lean 4 modules build and pass linters and module-system checks cleanly, and `#print axioms` confirms that every declaration in `Papers.arxiv_2111_02384` depends solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2111_02384
lake exe axioms --module Papers.arxiv_2111_02384
```
