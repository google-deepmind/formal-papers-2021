module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Fumin Zhang, and Xiaojing Ye,
"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation",
arXiv:2109.13359 (v2), https://arxiv.org/abs/2109.13359. Original paper copyright (c) 2021
Nathan Gaby, Fumin Zhang, and Xiaojing Ye, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2109_13359/README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.DifferenceEquation.Comparison
public import Papers.arxiv_2109_13359.Approximation
public import Papers.arxiv_2109_13359.Risk

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Lyapunov-Net Orbital-Derivative Approximation, Relative Ball Coverings, and Certification

This module formalizes Section III-C (``, lines 343–511) of Gaby,
Zhang, and Ye, *"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function
Approximation"* (`arXiv:2109.13359v2`) inside `namespace Papers.arxiv_2109_13359`.

## Source correspondence

From `lyapunov_net.tex`:
- Assumption 1 and cube bound `‖f‖_{C(Ω)} ≤ L_f √d` (lines 344–345, 357):
  `IsLipschitzEquilibriumFieldOn`, `IsLipschitzEquilibriumFieldOn.norm_apply_le_mul_norm`,
  `IsLipschitzEquilibriumFieldOn.norm_apply_le_mul_sqrt`.
- Comparison classes `𝒦_∞` and `ℒ` (lines 358–366): `IsClassKInfty`, `IsClassL`,
  `isClassKInfty_mul_const`, `isClassL_inv_one_add`, `isLyapunovFunctionOn_of_comparison_bounds`.
- Assumption 2 (``, ``, lines 348–355, 367, 459):
  `not_differentiableAt_zero_of_norm_lower_bound`,
  `not_exists_contDiff_on_unitSymmCube_with_norm_squeeze`, `IsTargetLyapunovFor`.
- Lemma 3 (``, Equation (6), ``, lines 445–469):
  `lyapunovDecayRate`, `lyapunovDecayRateUnscaled`,
  `exists_coordPartialDeriv_bound_orbitalDeriv_exceeds_unscaled`,
  `not_exists_differentiableAt_zero_lyapunovNet_ge_alpha_norm`,
  `not_exists_repu_annLyapunovNet_ge_alpha_norm`,
  `exists_halfBounded_repu_lyapunovNet_orbitalDeriv_le`,
  `exists_bounded_repu_lyapunovNet_orbitalDeriv_le`.
- Uniform orbital-derivative Lipschitz constant `M > 0` on `signDefiniteParamSet` (repaired line
  471): `exists_lipschitz_orbitalDeriv_annLyapunovNet_on_signDefinite`.
- Lemma 4 (``, lines 475–492): `isCompact_puncturedDomain_unitSymmCube`,
  `nonempty_puncturedDomain_unitSymmCube`, `exists_relative_ball_cover_puncturedDomain`.
- Theorem 1 (lines 494–510, zero assumed Lipschitz hypothesis):
  `orbitalDeriv_le_on_puncturedDomain_of_relative_cover`,
  `certification_of_signDefinite_empiricalLyapunovRiskL1_minimizer`,
  `exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRiskL1`,
  `exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRisk`.
- Intended-domain joint non-vacuity directly instantiating Repaired Theorem 1:
  `linearStableField`, `normTargetLyapunov`, `intended_domain_certification_nonvacuous`,
  `intended_domain_certification_witness`.

## Formalization Notes

See `Papers/arxiv_2109_13359/README.md` (`## Formalization Notes`) for origin non-differentiability
in Assumption 2 (lines 348–355), the `√d` factor in Lemma 3 (lines 447, 452, 465–466), the
near-origin `(5a)` disproof for `d ≥ 2` in Lemma 3 (line 447), and the restriction to
`signDefiniteParamSet c₀ δ` for the uniform orbital-derivative Lipschitz constant `M > 0`
(line 471) and Theorem 1 (lines 495–510).
-/

public section

namespace Papers.arxiv_2109_13359

open NeuralNetwork
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Lipschitz Dynamical System on `Ω` with Equilibrium at `0` -/

section LipschitzDynamicalSystem

/-- A vector field `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` defines an
`L_f`-Lipschitz autonomous dynamical system on `Ω` with equilibrium at `0` if `0 < L_f`, `f` is
`L_f`-Lipschitz on `Ω`, and `f 0 = 0`. -/
def IsLipschitzEquilibriumFieldOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (L_f : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < L_f ∧ LipschitzOnWith (Real.toNNReal L_f) f Ω ∧ f 0 = 0

lemma isLipschitzEquilibriumFieldOn_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (L_f : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsLipschitzEquilibriumFieldOn Ω L_f f =
      (0 < L_f ∧ LipschitzOnWith (Real.toNNReal L_f) f Ω ∧ f 0 = 0) := by rfl

@[simp, grind =]
theorem isLipschitzEquilibriumFieldOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {L_f : ℝ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsLipschitzEquilibriumFieldOn Ω L_f f ↔
      0 < L_f ∧ LipschitzOnWith (Real.toNNReal L_f) f Ω ∧ f 0 = 0 := by rfl

namespace IsLipschitzEquilibriumFieldOn

variable {d : ℕ} {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} {L_f : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem pos (hf : IsLipschitzEquilibriumFieldOn Ω L_f f) : 0 < L_f := hf.1

theorem lipschitzOnWith (hf : IsLipschitzEquilibriumFieldOn Ω L_f f) :
    LipschitzOnWith (Real.toNNReal L_f) f Ω := hf.2.1

theorem map_zero (hf : IsLipschitzEquilibriumFieldOn Ω L_f f) : f 0 = 0 := hf.2.2

theorem mono (hf : IsLipschitzEquilibriumFieldOn Ω₂ L_f f) (hsub : Ω₁ ⊆ Ω₂) :
    IsLipschitzEquilibriumFieldOn Ω₁ L_f f :=
  ⟨hf.pos, hf.lipschitzOnWith.mono hsub, hf.map_zero⟩

/-- Pairwise distance bound `dist (f x) (f y) ≤ L_f * dist x y` on `Ω`. -/
theorem dist_le_mul (hf : IsLipschitzEquilibriumFieldOn Ω L_f f)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    dist (f x) (f y) ≤ L_f * dist x y := by
  have h := hf.lipschitzOnWith.dist_le_mul x hx y hy
  rwa [Real.coe_toNNReal L_f hf.pos.le] at h

/-- Pairwise norm difference bound `‖f x - f y‖ ≤ L_f * ‖x - y‖` on `Ω`. -/
theorem norm_sub_le (hf : IsLipschitzEquilibriumFieldOn Ω L_f f)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖f x - f y‖ ≤ L_f * ‖x - y‖ := by
  simpa only [dist_eq_norm] using hf.dist_le_mul hx hy

/-- Linear growth bound `‖f x‖ ≤ L_f * ‖x‖` for `x ∈ Ω` when `0 ∈ Ω`. -/
theorem norm_apply_le_mul_norm (hf : IsLipschitzEquilibriumFieldOn Ω L_f f)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ‖f x‖ ≤ L_f * ‖x‖ := by
  simpa [hf.map_zero] using hf.norm_sub_le hx h0

/-- Uniform supremum bound `‖f x‖ ≤ L_f * √d` on the symmetric unit cube `Ω = [-1, 1]^d`. -/
theorem norm_apply_le_mul_sqrt (hf : IsLipschitzEquilibriumFieldOn (unitSymmCube d) L_f f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitSymmCube d) :
    ‖f x‖ ≤ L_f * Real.sqrt d :=
  (hf.norm_apply_le_mul_norm (zero_mem_unitSymmCube d) hx).trans
    (mul_le_mul_of_nonneg_left (norm_le_sqrt_of_mem_unitSymmCube hx) hf.pos.le)

end IsLipschitzEquilibriumFieldOn

end LipschitzDynamicalSystem

/-! ### 2. Comparison Function Classes `𝒦_∞` and `ℒ` and Generalized Lyapunov Condition -/

section ComparisonFunctions

/-- A comparison function `α : ℝ → ℝ` belongs to class `𝒦_∞` (`ODE.IsClassKInf`) if it is
continuous and strictly increasing on `[0, ∞)`, satisfies `α 0 = 0`, and satisfies
`lim_{s → ∞} α(s) = ∞`. -/
abbrev IsClassKInfty (α : ℝ → ℝ) : Prop := ODE.IsClassKInf α

lemma isClassKInfty_def (α : ℝ → ℝ) :
    IsClassKInfty α = (ODE.IsClassK α ∧ Filter.Tendsto α Filter.atTop Filter.atTop) :=
  ODE.isClassKInf_def α

theorem isClassKInfty_iff {α : ℝ → ℝ} :
    IsClassKInfty α ↔ ContinuousOn α (Set.Ici 0) ∧ StrictMonoOn α (Set.Ici 0) ∧
      α 0 = 0 ∧ Filter.Tendsto α Filter.atTop Filter.atTop :=
  (ODE.isClassKInf_iff (γ := α)).trans
    ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h3, h2, h4⟩, fun ⟨h1, h3, h2, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩

namespace IsClassKInfty

variable {α : ℝ → ℝ}

theorem continuousOn (h : IsClassKInfty α) : ContinuousOn α (Set.Ici 0) := h.isClassK.continuousOn
theorem strictMonoOn (h : IsClassKInfty α) : StrictMonoOn α (Set.Ici 0) := h.isClassK.strictMonoOn
theorem map_zero (h : IsClassKInfty α) : α 0 = 0 := h.isClassK.map_zero
theorem tendsto_atTop (h : IsClassKInfty α) : Filter.Tendsto α Filter.atTop Filter.atTop :=
  ODE.IsClassKInf.tendsto_atTop h

/-- A class-`𝒦_∞` function is strictly positive on `(0, ∞)`. -/
theorem pos_of_pos (h : IsClassKInfty α) {s : ℝ} (hs : 0 < s) : 0 < α s := h.isClassK.pos hs

/-- A class-`𝒦_∞` function is nonnegative on `[0, ∞)`. -/
theorem nonneg_of_nonneg (h : IsClassKInfty α) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ α s :=
  h.isClassK.nonneg hs

/-- On `[0, ∞)`, a class-`𝒦_∞` function vanishes if and only if its argument is `0`. -/
theorem eq_zero_iff_of_nonneg (h : IsClassKInfty α) {s : ℝ} (hs : 0 ≤ s) : α s = 0 ↔ s = 0 := by
  constructor
  · intro h0
    rcases eq_or_lt_of_le hs with rfl | hpos
    · rfl
    · exact absurd h0 (h.pos_of_pos hpos).ne'
  · rintro rfl; exact h.map_zero

end IsClassKInfty

/-- Any positive linear scaling `s ↦ c * s` (`0 < c`) belongs to class `𝒦_∞`. -/
theorem isClassKInfty_mul_const {c : ℝ} (hc : 0 < c) : IsClassKInfty (fun s ↦ c * s) :=
  ODE.isClassKInf_mul_left hc

/-- A comparison function `σ : ℝ → ℝ` belongs to class `ℒ` (`ODE.IsClassL`) if it is
continuous, strictly decreasing, and strictly positive on `[0, ∞)`, and satisfies
`lim_{s → ∞} σ(s) = 0`. -/
abbrev IsClassL (σ : ℝ → ℝ) : Prop := ODE.IsClassL σ

lemma isClassL_def (σ : ℝ → ℝ) :
    IsClassL σ = (ContinuousOn σ (Set.Ici 0) ∧ StrictAntiOn σ (Set.Ici 0) ∧
      Filter.Tendsto σ Filter.atTop (nhds 0)) :=
  ODE.isClassL_def σ

theorem isClassL_iff {σ : ℝ → ℝ} :
    IsClassL σ ↔ ContinuousOn σ (Set.Ici 0) ∧ StrictAntiOn σ (Set.Ici 0) ∧
      (∀ s ≥ 0, 0 < σ s) ∧ Filter.Tendsto σ Filter.atTop (nhds 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, ha, _, ht⟩ ↦ ODE.isClassL_iff.mpr ⟨hc, ha, ht⟩⟩
  have h' := ODE.isClassL_iff.mp h
  exact ⟨h'.1, h'.2.1, fun _ hs ↦ ODE.IsClassL.pos h hs, h'.2.2⟩

namespace IsClassL

variable {σ : ℝ → ℝ}

theorem continuousOn (h : IsClassL σ) : ContinuousOn σ (Set.Ici 0) := ODE.IsClassL.continuousOn h
theorem strictAntiOn (h : IsClassL σ) : StrictAntiOn σ (Set.Ici 0) := ODE.IsClassL.strictAntiOn h
theorem pos_of_nonneg (h : IsClassL σ) {s : ℝ} (hs : 0 ≤ s) : 0 < σ s := ODE.IsClassL.pos h hs
theorem tendsto_atTop (h : IsClassL σ) : Filter.Tendsto σ Filter.atTop (nhds 0) :=
  ODE.IsClassL.tendsto_zero h

end IsClassL

/-- The canonical comparison function `s ↦ (1 + s)⁻¹` belongs to class `ℒ`. -/
theorem isClassL_inv_one_add : IsClassL (fun s ↦ (1 + s)⁻¹) := by
  simpa only [add_comm] using ODE.isClassL_inv_add_one

/-- **Lyapunov Function from `𝒦_∞` and `ℒ` Comparison Bounds** (Section III-C, remarks after
Assumption 2): if `α, β ∈ 𝒦_∞`, `σ ∈ ℒ`, and `ρ : ℝ^d → ℝ` satisfy `α(‖x‖) ≤ V(x) ≤ β(‖x‖)` on `Ω`
and `DV(x) · f(x) ≤ -ρ(x)` for `x ∈ Ω \ {0}` where `ρ(x) ≥ α(‖x‖) σ(‖x‖)` on `Ω`, then `V` is a
Lyapunov function on `Ω` for `f`. -/
theorem isLyapunovFunctionOn_of_comparison_bounds {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α β σ : ℝ → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : IsClassKInfty α) (hβ : IsClassKInfty β) (hσ : IsClassL σ)
    (hV_bounds : ∀ x ∈ Ω, α ‖x‖ ≤ V x ∧ V x ≤ β ‖x‖)
    (hρ : ∀ x ∈ Ω, α ‖x‖ * σ ‖x‖ ≤ ρ x)
    (horb : ∀ x ∈ Ω, x ≠ 0 → orbitalDeriv V f x ≤ -ρ x) :
    IsLyapunovFunctionOn Ω f V := by
  rw [isLyapunovFunctionOn_iff, isPositiveDefiniteOn_iff]
  refine ⟨⟨fun x hx ↦ (hα.nonneg_of_nonneg (norm_nonneg x)).trans (hV_bounds x hx).1,
    fun x hx ↦ ?_⟩, fun x hx hne ↦ ?_⟩
  · constructor
    · intro hV0
      have hα_eq : α ‖x‖ = 0 :=
        le_antisymm (by linarith [(hV_bounds x hx).1]) (hα.nonneg_of_nonneg (norm_nonneg x))
      exact norm_eq_zero.mp ((hα.eq_zero_iff_of_nonneg (norm_nonneg x)).mp hα_eq)
    · rintro rfl
      have h1 : α 0 ≤ V 0 := by simpa using (hV_bounds 0 hx).1
      have h2 : V 0 ≤ β 0 := by simpa using (hV_bounds 0 hx).2
      linarith [hα.map_zero, hβ.map_zero]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hρ_pos : 0 < ρ x :=
      (mul_pos (hα.pos_of_pos hnorm_pos) (hσ.pos_of_nonneg hnorm_pos.le)).trans_le (hρ x hx)
    linarith [horb x hx hne]

end ComparisonFunctions

/-! ### 3. Linear-Norm Squeeze Bounds, Origin Non-Differentiability, and Repaired Target Class -/

section TargetLyapunov

private lemma euclid_single_apply {d : ℕ} (i : Fin d) (a : ℝ) (j : Fin d) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by simp [EuclideanSpace.single]

private lemma scale_first_basis_mem_unitSymmCube {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : |t| ≤ 1) :
    t • (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) ∈ unitSymmCube d := by
  rw [mem_unitSymmCube_iff]; intro j; rw [abs_le] at ht
  simp only [PiLp.smul_apply, euclid_single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs
  · exact ⟨ht.1, ht.2⟩
  · exact ⟨by norm_num, by norm_num⟩

private lemma norm_first_basis_one {d : ℕ} (hd : 0 < d) :
    ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

/-- **Origin Non-Differentiability under a Linear Euclidean-Norm Lower Bound**:
for `d ≥ 1` and `α > 0`, no function `V : EuclideanSpace ℝ (Fin d) → ℝ` with `V 0 = 0` and
`∀ x ∈ unitSymmCube d, α * ‖x‖ ≤ V x` is differentiable at `0`. -/
theorem not_differentiableAt_zero_of_norm_lower_bound {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα : 0 < α) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV0 : V 0 = 0) (hV_low : ∀ x ∈ unitSymmCube d, α * ‖x‖ ≤ V x) :
    ¬ DifferentiableAt ℝ V 0 := by
  intro hdiff
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := norm_first_basis_one hd
  have hγ_pos : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
  have hγ_neg : HasDerivAt (fun t : ℝ ↦ (-t) • e₀) (-e₀) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.smul_const e₀
  have hV0' : HasFDerivAt V (fderiv ℝ V 0) ((0 : ℝ) • e₀) := by simpa using hdiff.hasFDerivAt
  have hV0'' : HasFDerivAt V (fderiv ℝ V 0) ((-(0 : ℝ)) • e₀) := by simpa using hdiff.hasFDerivAt
  let g : ℝ → ℝ := fun t ↦ V (t • e₀) + V ((-t) • e₀)
  have hg_deriv : HasDerivAt g 0 0 := by
    have hsum := (hV0'.comp_hasDerivAt 0 hγ_pos).add (hV0''.comp_hasDerivAt 0 hγ_neg)
    rwa [map_neg, add_neg_cancel] at hsum
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hg_deriv) (2 * α) (by positivity)
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hlt := hδ (show dist t 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  have hlow_pos : α * t ≤ V (t • e₀) := by
    have h := hV_low (t • e₀) (scale_first_basis_mem_unitSymmCube hd (by rwa [abs_of_pos ht_pos]))
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one] at h
  have hlow_neg : α * t ≤ V ((-t) • e₀) := by
    have h := hV_low ((-t) • e₀)
      (scale_first_basis_mem_unitSymmCube hd (by rwa [abs_neg, abs_of_pos ht_pos]))
    rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, he₀_norm, mul_one] at h
  have hg_ge : 2 * α * t ≤ g t := by dsimp [g]; linarith
  have hg_pos : 0 < g t := by nlinarith
  simp only [Real.dist_eq, show g 0 = 0 by simp [g, hV0], sub_zero, smul_zero, Real.norm_eq_abs,
    abs_of_pos ht_pos, abs_of_pos hg_pos, abs_of_pos (mul_pos (inv_pos.mpr ht_pos) hg_pos)] at hlt
  have hge : 2 * α ≤ t⁻¹ * g t := by rw [le_inv_mul_iff₀ ht_pos, mul_comm t (2 * α)]; exact hg_ge
  linarith

/-- For `d ≥ 1` and `α > 0`, no function differentiable at `0` satisfies a two-sided linear norm
squeeze `α * ‖x‖ ≤ V x ∧ V x ≤ β * ‖x‖` on `unitSymmCube d`. -/
theorem not_exists_contDiff_on_unitSymmCube_with_norm_squeeze {d : ℕ} (hd : 0 < d)
    {α β : ℝ} (hα : 0 < α) :
    ¬ ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
      DifferentiableAt ℝ V 0 ∧ ∀ x ∈ unitSymmCube d, α * ‖x‖ ≤ V x ∧ V x ≤ β * ‖x‖ := by
  rintro ⟨V, hdiff, hsqueeze⟩
  have h0 := hsqueeze 0 (zero_mem_unitSymmCube d)
  simp only [norm_zero, mul_zero] at h0
  exact not_differentiableAt_zero_of_norm_lower_bound hd hα (le_antisymm h0.2 h0.1)
    (fun x hx ↦ (hsqueeze x hx).1) hdiff

/-- Target Lyapunov function predicate: `Vstar ∈ lyapunovTargetSpace d α` with positive constants
`α, β, γ`, linear norm squeeze `α * ‖x‖ ≤ Vstar x ≤ β * ‖x‖` on `unitSymmCube d`, and orbital
derivative decay `DVstar(x) · f(x) ≤ -γ * ‖x‖` for `x ∈ unitSymmCube d \ {0}`. -/
def IsTargetLyapunovFor (d : ℕ) (α β γ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Vstar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < γ ∧ Vstar ∈ lyapunovTargetSpace d α ∧
    (∀ x ∈ unitSymmCube d, α * ‖x‖ ≤ Vstar x ∧ Vstar x ≤ β * ‖x‖) ∧
    (∀ x ∈ unitSymmCube d, x ≠ 0 → orbitalDeriv Vstar f x ≤ -γ * ‖x‖)

lemma isTargetLyapunovFor_def (d : ℕ) (α β γ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTargetLyapunovFor d α β γ f Vstar =
      (0 < α ∧ 0 < β ∧ 0 < γ ∧ Vstar ∈ lyapunovTargetSpace d α ∧
        (∀ x ∈ unitSymmCube d, α * ‖x‖ ≤ Vstar x ∧ Vstar x ≤ β * ‖x‖) ∧
        (∀ x ∈ unitSymmCube d, x ≠ 0 → orbitalDeriv Vstar f x ≤ -γ * ‖x‖)) := by rfl

@[simp, grind =]
theorem isTargetLyapunovFor_iff {d : ℕ} {α β γ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Vstar : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTargetLyapunovFor d α β γ f Vstar ↔
      0 < α ∧ 0 < β ∧ 0 < γ ∧ Vstar ∈ lyapunovTargetSpace d α ∧
        (∀ x ∈ unitSymmCube d, α * ‖x‖ ≤ Vstar x ∧ Vstar x ≤ β * ‖x‖) ∧
        (∀ x ∈ unitSymmCube d, x ≠ 0 → orbitalDeriv Vstar f x ≤ -γ * ‖x‖) := by rfl

namespace IsTargetLyapunovFor

variable {d : ℕ} {α β γ : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Vstar : EuclideanSpace ℝ (Fin d) → ℝ}

theorem alpha_pos (h : IsTargetLyapunovFor d α β γ f Vstar) : 0 < α := h.1
theorem beta_pos (h : IsTargetLyapunovFor d α β γ f Vstar) : 0 < β := h.2.1
theorem gamma_pos (h : IsTargetLyapunovFor d α β γ f Vstar) : 0 < γ := h.2.2.1
theorem mem_lyapunovTargetSpace (h : IsTargetLyapunovFor d α β γ f Vstar) :
    Vstar ∈ lyapunovTargetSpace d α := h.2.2.2.1

theorem lower_bound (h : IsTargetLyapunovFor d α β γ f Vstar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitSymmCube d) : α * ‖x‖ ≤ Vstar x :=
  (h.2.2.2.2.1 x hx).1

theorem upper_bound (h : IsTargetLyapunovFor d α β γ f Vstar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitSymmCube d) : Vstar x ≤ β * ‖x‖ :=
  (h.2.2.2.2.1 x hx).2

theorem orbitalDeriv_le (h : IsTargetLyapunovFor d α β γ f Vstar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitSymmCube d) (hne : x ≠ 0) :
    orbitalDeriv Vstar f x ≤ -γ * ‖x‖ := h.2.2.2.2.2 x hx hne

theorem apply_zero (h : IsTargetLyapunovFor d α β γ f Vstar) : Vstar 0 = 0 := by
  have h1 := h.lower_bound (zero_mem_unitSymmCube d)
  have h2 := h.upper_bound (zero_mem_unitSymmCube d)
  simp only [norm_zero, mul_zero] at h1 h2
  exact le_antisymm h2 h1

/-- Any target Lyapunov function `Vstar` in `IsTargetLyapunovFor` is differentiable at every
nonzero point `x ∈ unitSymmCube d`. -/
theorem differentiableAt_of_mem_unitSymmCube (h : IsTargetLyapunovFor d α β γ f Vstar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitSymmCube d) (hx_ne : x ≠ 0) :
    DifferentiableAt ℝ Vstar x := by
  obtain ⟨gbar, U, hU_open, hcube_sub, hgbar_cd, -, -, hV_eq⟩ :=
    mem_lyapunovTargetSpace_iff.mp h.mem_lyapunovTargetSpace
  have hU_nhds : U ∈ nhds x := hU_open.mem_nhds (hcube_sub hx)
  have hgb : DifferentiableAt ℝ gbar x :=
    (hgbar_cd.contDiffAt hU_nhds).differentiableAt one_ne_zero
  have hev : Vstar =ᶠ[nhds x] fun y ↦ gbar y + α * ‖y‖ := by
    filter_upwards [hU_nhds] with y hy using hV_eq y hy
  exact (hgb.add ((differentiableAt_id.norm ℝ hx_ne).const_mul α)).congr_of_eventuallyEq hev

/-- Any target Lyapunov function `Vstar` in `IsTargetLyapunovFor` is differentiable at every point
of the punctured cube `Ω_δ = puncturedDomain (unitSymmCube d) δ` (`0 < δ`). -/
theorem differentiableAt_of_mem_puncturedDomain (h : IsTargetLyapunovFor d α β γ f Vstar)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ puncturedDomain (unitSymmCube d) δ) :
    DifferentiableAt ℝ Vstar x :=
  h.differentiableAt_of_mem_unitSymmCube (puncturedDomain_subset _ _ hx)
    (ne_zero_of_mem_puncturedDomain hδ hx)

/-- Every target Lyapunov function is positive definite on `unitSymmCube d`. -/
theorem isPositiveDefiniteOn (h : IsTargetLyapunovFor d α β γ f Vstar) :
    IsPositiveDefiniteOn (unitSymmCube d) Vstar := by
  rw [isPositiveDefiniteOn_iff]
  refine ⟨fun x hx ↦ (mul_nonneg h.alpha_pos.le (norm_nonneg x)).trans (h.lower_bound hx),
    fun x hx ↦ ⟨fun hV0 ↦ ?_, fun hx0 ↦ hx0 ▸ h.apply_zero⟩⟩
  have hmul0 : α * ‖x‖ = 0 :=
    le_antisymm (by linarith [h.lower_bound hx]) (mul_nonneg h.alpha_pos.le (norm_nonneg x))
  exact norm_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left h.alpha_pos.ne')

/-- Every target Lyapunov function satisfies `IsLyapunovFunctionOn (unitSymmCube d) f Vstar`. -/
theorem isLyapunovFunctionOn (h : IsTargetLyapunovFor d α β γ f Vstar) :
    IsLyapunovFunctionOn (unitSymmCube d) f Vstar := by
  rw [isLyapunovFunctionOn_iff]
  refine ⟨h.isPositiveDefiniteOn, fun x hx hne ↦ ?_⟩
  have hpos : 0 < γ * ‖x‖ := mul_pos h.gamma_pos (norm_pos_iff.mpr hne)
  linarith [h.orbitalDeriv_le hx hne]

end IsTargetLyapunovFor

end TargetLyapunov

/-! ### 4. Lemma 3: Sharpness, Near-Origin `(5a)` Disproof, and Repaired Existence on `Ω_δ` -/

section LyapunovNetOrbitalDeriv

/-- The dimension-scaled orbital-derivative decay rate `a_{γ,ε} = γ - ε * √d * L_f` obtained by
bounding each coordinate partial derivative within `ε` via Cauchy–Schwarz. -/
def lyapunovDecayRate (d : ℕ) (γ L_f ε : ℝ) : ℝ := γ - ε * Real.sqrt d * L_f

lemma lyapunovDecayRate_def (d : ℕ) (γ L_f ε : ℝ) :
    lyapunovDecayRate d γ L_f ε = γ - ε * Real.sqrt d * L_f := by rfl

@[simp, grind =]
lemma lyapunovDecayRate_apply (d : ℕ) (γ L_f ε : ℝ) :
    lyapunovDecayRate d γ L_f ε = γ - ε * Real.sqrt d * L_f := by rfl

/-- When `0 < L_f`, `0 < d`, and `ε < γ / (√d * L_f)`, the decay rate
`lyapunovDecayRate d γ L_f ε` is strictly positive. -/
theorem lyapunovDecayRate_pos {d : ℕ} {γ L_f ε : ℝ}
    (hL : 0 < L_f) (hd : 0 < d) (hε : ε < γ / (Real.sqrt d * L_f)) :
    0 < lyapunovDecayRate d γ L_f ε := by
  have hdenom : 0 < Real.sqrt d * L_f := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hL
  have hmul : ε * (Real.sqrt d * L_f) < γ := (lt_div_iff₀ hdenom).mp hε
  rw [lyapunovDecayRate_def]; linarith

/-- The unscaled orbital-derivative decay rate `γ - ε * L_f` obtained when the full Euclidean
operator norm `‖fderiv ℝ V x - fderiv ℝ Vstar x‖` is bounded by `ε`. -/
def lyapunovDecayRateUnscaled (γ L_f ε : ℝ) : ℝ := γ - ε * L_f

lemma lyapunovDecayRateUnscaled_def (γ L_f ε : ℝ) :
    lyapunovDecayRateUnscaled γ L_f ε = γ - ε * L_f := by rfl

@[simp, grind =]
lemma lyapunovDecayRateUnscaled_apply (γ L_f ε : ℝ) :
    lyapunovDecayRateUnscaled γ L_f ε = γ - ε * L_f := by rfl

/-- When `0 < L_f` and `ε < γ / L_f`, `lyapunovDecayRateUnscaled γ L_f ε` is strictly positive. -/
theorem lyapunovDecayRateUnscaled_pos {γ L_f ε : ℝ}
    (hL : 0 < L_f) (hε : ε < γ / L_f) : 0 < lyapunovDecayRateUnscaled γ L_f ε := by
  have hmul : ε * L_f < γ := (lt_div_iff₀ hL).mp hε
  rw [lyapunovDecayRateUnscaled_def]; linarith

@[grind =]
theorem lyapunovDecayRate_one_eq_unscaled (γ L_f ε : ℝ) :
    lyapunovDecayRate 1 γ L_f ε = lyapunovDecayRateUnscaled γ L_f ε := by simp

/-- For `0 < d`, `0 ≤ L_f`, and `0 ≤ ε`, `lyapunovDecayRate d γ L_f ε ≤
lyapunovDecayRateUnscaled γ L_f ε`. -/
theorem lyapunovDecayRate_le_unscaled {d : ℕ} (hd : 0 < d) {γ L_f ε : ℝ}
    (hL : 0 ≤ L_f) (hε : 0 ≤ ε) :
    lyapunovDecayRate d γ L_f ε ≤ lyapunovDecayRateUnscaled γ L_f ε := by
  have h1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hmul : ε * 1 * L_f ≤ ε * Real.sqrt d * L_f :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hε) hL
  rw [lyapunovDecayRate_def, lyapunovDecayRateUnscaled_def]; linarith

/-- Diagonal vector `(t, ..., t)` in `EuclideanSpace ℝ (Fin d)`. -/
def diagVec (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ t)

lemma diagVec_def (d : ℕ) (t : ℝ) : diagVec d t = WithLp.toLp 2 (fun _ : Fin d ↦ t) := by rfl

@[simp, grind =]
theorem diagVec_apply (d : ℕ) (t : ℝ) (i : Fin d) : diagVec d t i = t := by rfl

theorem diagVec_mem_unitSymmCube (d : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    diagVec d t ∈ unitSymmCube d := mem_unitSymmCube_iff.mpr fun _ ↦ ht

theorem norm_diagVec_of_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖diagVec d t‖ = t * Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin d, ‖(diagVec d t).ofLp i‖ ^ 2) = (d : ℝ) * t ^ 2 := by
    simp [diagVec_def, Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq ht, mul_comm]

/-- Linear coordinate-sum functional `x ↦ -ε * ∑ i : Fin d, x i`, each of whose coordinate partial
derivatives equals `-ε`. -/
def negCoordSumLinear (d : ℕ) (ε : ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  -ε • ∑ i : Fin d, EuclideanSpace.proj (𝕜 := ℝ) i

lemma negCoordSumLinear_def (d : ℕ) (ε : ℝ) :
    negCoordSumLinear d ε = -ε • ∑ i : Fin d, EuclideanSpace.proj (𝕜 := ℝ) i := by rfl

@[simp, grind =]
theorem negCoordSumLinear_apply (d : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    negCoordSumLinear d ε x = -ε * ∑ i : Fin d, x i := by simp [negCoordSumLinear_def]

theorem coordPartialDeriv_negCoordSumLinear {d : ℕ} (i : Fin d) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coordPartialDeriv i (negCoordSumLinear d ε) x = -ε := by
  rw [coordPartialDeriv_def, (negCoordSumLinear d ε).fderiv]; simp [negCoordSumLinear_def]

/-- **Sharpness of the `√d` Factor under Coordinate-Wise Partial-Derivative Bounds (`d ≥ 2`)**:
for any `d ≥ 2`, `0 < L_f`, `0 < ε`, and `t ∈ (0, 1]`, and any function `Vstar` differentiable at
`x = diagVec d t` with `orbitalDeriv Vstar (fun y ↦ (-L_f) • y) x = -γ * ‖x‖`, the perturbed
function `V(y) = Vstar(y) - ε * ∑ i, y_i` satisfies
`∀ i : Fin d, |coordPartialDeriv i V x - coordPartialDeriv i Vstar x| ≤ ε`, yet its orbital
derivative at `x` along `f(y) = (-L_f) • y` equals `-(lyapunovDecayRate d γ L_f ε) * ‖x‖`, which
is strictly greater than `-(lyapunovDecayRateUnscaled γ L_f ε) * ‖x‖`. -/
theorem exists_coordPartialDeriv_bound_orbitalDeriv_exceeds_unscaled {d : ℕ} (hd : 2 ≤ d)
    {γ L_f ε t : ℝ} (hL : 0 < L_f) (hε : 0 < ε) (ht_pos : 0 < t) (ht_le : t ≤ 1)
    {Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : DifferentiableAt ℝ Vstar (diagVec d t))
    (horb_star :
      orbitalDeriv Vstar (fun y : EuclideanSpace ℝ (Fin d) ↦ (-L_f) • y) (diagVec d t) =
        -γ * ‖diagVec d t‖) :
    diagVec d t ∈ unitSymmCube d ∧
      ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i : Fin d,
          |coordPartialDeriv i V (diagVec d t) - coordPartialDeriv i Vstar (diagVec d t)| ≤ ε) ∧
        orbitalDeriv V (fun y : EuclideanSpace ℝ (Fin d) ↦ (-L_f) • y) (diagVec d t) =
          -(lyapunovDecayRate d γ L_f ε) * ‖diagVec d t‖ ∧
        -(lyapunovDecayRateUnscaled γ L_f ε) * ‖diagVec d t‖ <
          orbitalDeriv V (fun y : EuclideanSpace ℝ (Fin d) ↦ (-L_f) • y) (diagVec d t) := by
  let x : EuclideanSpace ℝ (Fin d) := diagVec d t
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (-L_f) • y
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := negCoordSumLinear d ε
  have hx_mem : diagVec d t ∈ unitSymmCube d := diagVec_mem_unitSymmCube d ⟨by linarith, ht_le⟩
  have horb_eq : orbitalDeriv (Vstar + ⇑L) f x = -(lyapunovDecayRate d γ L_f ε) * ‖x‖ := by
    have horb_L : orbitalDeriv L f x = ε * Real.sqrt d * L_f * ‖x‖ := by
      rw [orbitalDeriv_def, L.fderiv]
      change negCoordSumLinear d ε ((-L_f) • diagVec d t) =
        ε * Real.sqrt d * L_f * ‖diagVec d t‖
      rw [negCoordSumLinear_apply, norm_diagVec_of_nonneg d ht_pos.le]
      have hsum : (∑ i : Fin d, ((-L_f) • diagVec d t) i) = (d : ℝ) * (-L_f * t) := by
        simp [PiLp.smul_apply]
      rw [hsum]
      have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
      calc -ε * ((d : ℝ) * (-L_f * t)) = ε * (d : ℝ) * L_f * t := by ring
        _ = ε * (Real.sqrt d * Real.sqrt d) * L_f * t := by rw [hsq]
        _ = ε * Real.sqrt d * L_f * (t * Real.sqrt d) := by ring
    rw [orbitalDeriv_add_left f hdiff L.differentiableAt, horb_star, horb_L, lyapunovDecayRate_def]
    ring
  refine ⟨hx_mem, Vstar + ⇑L, fun i ↦ ?_, horb_eq, ?_⟩
  · have hsub : coordPartialDeriv i (Vstar + ⇑L) x - coordPartialDeriv i Vstar x =
        coordPartialDeriv i L x := by
      rw [coordPartialDeriv_def, coordPartialDeriv_def, coordPartialDeriv_def,
        fderiv_add hdiff L.differentiableAt, add_apply, add_sub_cancel_left]
    rw [hsub, coordPartialDeriv_negCoordSumLinear, abs_neg, abs_of_pos hε]
  · rw [horb_eq]
    have hsqrt_gt : (1 : ℝ) < Real.sqrt d := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hd)
    have hnorm_pos : 0 < ‖x‖ := by
      rw [show ‖x‖ = t * Real.sqrt d from norm_diagVec_of_nonneg d ht_pos.le]
      exact mul_pos ht_pos (lt_trans zero_lt_one hsqrt_gt)
    have hrate_lt : lyapunovDecayRate d γ L_f ε < lyapunovDecayRateUnscaled γ L_f ε := by
      rw [lyapunovDecayRate_def, lyapunovDecayRateUnscaled_def]
      have hmul : ε * 1 * L_f < ε * Real.sqrt d * L_f :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsqrt_gt hε) hL
      linarith
    exact mul_lt_mul_of_pos_right (neg_lt_neg hrate_lt) hnorm_pos

/-- **Disproof of Global `(5a)` Lower Bound for Smooth-Core Lyapunov-Nets in Dimension `d ≥ 2`
(Lemma 3, line 447)**:
for any `d ≥ 2`, `αbar < α`, and ANY scalar function `φ : EuclideanSpace ℝ (Fin d) → ℝ`
differentiable at `0`, the Lyapunov-Net `lyapunovNet φ αbar x = |φ x - φ 0| + αbar * ‖x‖`
CANNOT satisfy `α * ‖x‖ ≤ lyapunovNet φ αbar x` for all `x ∈ unitSymmCube d`, because the
Fréchet derivative `fderiv ℝ φ 0 : ℝ^d → ℝ` has a nonzero kernel direction `u` along which
`|φ (t • u) - φ 0| = o(t)`. -/
theorem not_exists_differentiableAt_zero_lyapunovNet_ge_alpha_norm {d : ℕ} (hd : 2 ≤ d)
    {αbar α : ℝ} (hα : αbar < α) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : DifferentiableAt ℝ φ 0) :
    ¬ ∀ x ∈ unitSymmCube d, α * ‖x‖ ≤ lyapunovNet φ αbar x := by
  intro hge
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (fderiv ℝ φ 0).toLinearMap
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_euclideanSpace_fin, Module.finrank_self] at hle; omega
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨v₁, v₂, hLv, hv_ne⟩ := hnot_inj
  let v : EuclideanSpace ℝ (Fin d) := v₁ - v₂
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
  have hv_ker : fderiv ℝ φ 0 v = 0 := by change L (v₁ - v₂) = 0; rw [map_sub, hLv, sub_self]
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos),
      inv_mul_cancel₀ hv_norm_pos.ne']
  have hu_ker : fderiv ℝ φ 0 u = 0 := by dsimp [u]; rw [map_smul, hv_ker, smul_zero]
  have hγ : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • u) := by simpa using hφ.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (t • u)) 0 0 := by
    have h := hφ0.comp_hasDerivAt 0 hγ; rwa [hu_ker] at h
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hcomp) (α - αbar) (sub_pos.mpr hα)
  let t : ℝ := min 1 (r / 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hr_pos)
  have hlt := hr (show dist t 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos))
  have htu_norm : ‖t • u‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one]
  have htu_mem : t • u ∈ unitSymmCube d := mem_unitSymmCube_iff.mpr fun i ↦ abs_le.mp <|
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le (t • u) i).trans
      (htu_norm.symm ▸ min_le_left _ _))
  have hdiff_lt : |φ (t • u) - φ 0| < (α - αbar) * t := by
    simp only [Real.dist_eq, zero_smul, sub_zero, smul_zero, Real.norm_eq_abs, abs_of_pos ht_pos,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (abs_nonneg _))] at hlt
    have h1 := (inv_mul_lt_iff₀ ht_pos).mp hlt; linarith
  have hlow := hge (t • u) htu_mem
  rw [lyapunovNet_apply, htu_norm] at hlow; linarith

/-- **RePU Corollary of the Near-Origin `(5a)` Disproof (Lemma 3, line 447)**:
for `2 ≤ d` and `αbar < α`, no RePU network architecture `c₀ : ANNChain d 1` and parameter vector
`θ : Fin c₀.paramCount → ℝ` can satisfy `α * ‖x‖ ≤ annLyapunovNet c₀ repu2 αbar θ x` on all of
`unitSymmCube d`. -/
theorem not_exists_repu_annLyapunovNet_ge_alpha_norm {d : ℕ} (hd : 2 ≤ d)
    {αbar α : ℝ} (hα : αbar < α) :
    ¬ ∃ (c₀ : ANNChain d 1) (θ : Fin c₀.paramCount → ℝ),
      ∀ x ∈ unitSymmCube d, α * ‖x‖ ≤ annLyapunovNet c₀ repu2 αbar θ x := by
  rintro ⟨c₀, θ, hge⟩
  exact not_exists_differentiableAt_zero_lyapunovNet_ge_alpha_norm hd hα
    (differentiable_annScalarRealize_repu2 c₀ θ 0)
    (fun x hx ↦ by simpa only [annLyapunovNet_def] using hge x hx)

/-- **Orbital-Derivative Perturbation Bound from Coordinate Partial Derivatives**:
if `f` is an `L_f`-Lipschitz equilibrium vector field on `Ω` (`0 ∈ Ω`), `DVstar(x) · f(x) ≤
-γ * ‖x‖`, and `|D_i V(x) - D_i Vstar(x)| ≤ ε` for all `i : Fin d`, then
`DV(x) · f(x) ≤ -(lyapunovDecayRate d γ L_f ε) * ‖x‖`. -/
theorem orbitalDeriv_le_of_coordPartialDeriv_approx {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {L_f γ ε : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLipschitzEquilibriumFieldOn Ω L_f f) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω)
    (hε : 0 ≤ ε) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (horb_star : orbitalDeriv Vstar f x ≤ -γ * ‖x‖)
    (hcoord : ∀ i : Fin d, |coordPartialDeriv i V x - coordPartialDeriv i Vstar x| ≤ ε) :
    orbitalDeriv V f x ≤ -(lyapunovDecayRate d γ L_f ε) * ‖x‖ := by
  have hdiff_eq : orbitalDeriv V f x - orbitalDeriv Vstar f x =
      ∑ i : Fin d, (coordPartialDeriv i V x - coordPartialDeriv i Vstar x) * (f x) i := by
    rw [orbitalDeriv_eq_sum_coord, orbitalDeriv_eq_sum_coord, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [coordPartialDeriv_def, sub_mul]
  have htri : |orbitalDeriv V f x - orbitalDeriv Vstar f x| ≤
      ∑ i : Fin d, |coordPartialDeriv i V x - coordPartialDeriv i Vstar x| * |(f x) i| := by
    rw [hdiff_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
  have hsum_D : ∑ i : Fin d, |coordPartialDeriv i V x - coordPartialDeriv i Vstar x| ^ 2 ≤
      (ε * Real.sqrt d) ^ 2 := by
    calc ∑ i : Fin d, |coordPartialDeriv i V x - coordPartialDeriv i Vstar x| ^ 2
        ≤ ∑ _i : Fin d, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hcoord i, abs_nonneg (coordPartialDeriv i V x - coordPartialDeriv i Vstar x)]
      _ = (ε * Real.sqrt d) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]
  have hsum_f : ∑ i : Fin d, |(f x) i| ^ 2 = ‖f x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ sq_abs ((f x) i)
  have hsq : (∑ i : Fin d, |coordPartialDeriv i V x - coordPartialDeriv i Vstar x| * |(f x) i|) ^ 2
      ≤ (ε * Real.sqrt d * ‖f x‖) ^ 2 := by
    calc (∑ i : Fin d, |coordPartialDeriv i V x - coordPartialDeriv i Vstar x| * |(f x) i|) ^ 2
        ≤ (∑ i : Fin d, |coordPartialDeriv i V x - coordPartialDeriv i Vstar x| ^ 2) *
            (∑ i : Fin d, |(f x) i| ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (ε * Real.sqrt d * ‖f x‖) ^ 2 := by
          rw [hsum_f, show (ε * Real.sqrt d * ‖f x‖) ^ 2 =
            (ε * Real.sqrt d) ^ 2 * ‖f x‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right hsum_D (sq_nonneg ‖f x‖)
  have herr : |orbitalDeriv V f x - orbitalDeriv Vstar f x| ≤ ε * Real.sqrt d * (L_f * ‖x‖) :=
    (htri.trans (le_of_sq_le_sq hsq (by positivity))).trans
      (mul_le_mul_of_nonneg_left (hf.norm_apply_le_mul_norm h0 hx) (by positivity))
  have hle := (le_abs_self _).trans herr
  rw [lyapunovDecayRate_def]; linarith

/-- **Orbital-Derivative Perturbation Bound from Operator-Norm Fréchet Derivative Approximation**:
if `f` is an `L_f`-Lipschitz equilibrium vector field on `Ω` (`0 ∈ Ω`), `DVstar(x) · f(x) ≤
-γ * ‖x‖`, and `‖fderiv ℝ V x - fderiv ℝ Vstar x‖ ≤ ε`, then
`DV(x) · f(x) ≤ -(lyapunovDecayRateUnscaled γ L_f ε) * ‖x‖`. -/
theorem orbitalDeriv_le_of_fderiv_approx {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {L_f γ ε : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLipschitzEquilibriumFieldOn Ω L_f f) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω)
    (hε : 0 ≤ ε) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (horb_star : orbitalDeriv Vstar f x ≤ -γ * ‖x‖)
    (hfderiv : ‖fderiv ℝ V x - fderiv ℝ Vstar x‖ ≤ ε) :
    orbitalDeriv V f x ≤ -(lyapunovDecayRateUnscaled γ L_f ε) * ‖x‖ := by
  have herr : |orbitalDeriv V f x - orbitalDeriv Vstar f x| ≤ ε * (L_f * ‖x‖) :=
    calc |orbitalDeriv V f x - orbitalDeriv Vstar f x|
        = ‖(fderiv ℝ V x - fderiv ℝ Vstar x) (f x)‖ := by
          rw [orbitalDeriv_def, orbitalDeriv_def, ← sub_apply, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ V x - fderiv ℝ Vstar x‖ * ‖f x‖ :=
          (fderiv ℝ V x - fderiv ℝ Vstar x).le_opNorm (f x)
      _ ≤ ε * (L_f * ‖x‖) :=
          mul_le_mul hfderiv (hf.norm_apply_le_mul_norm h0 hx) (norm_nonneg _) hε
  have hle : orbitalDeriv V f x - orbitalDeriv Vstar f x ≤ ε * (L_f * ‖x‖) :=
    (le_abs_self _).trans herr
  rw [lyapunovDecayRateUnscaled_def]; linarith

/-- **Refined Repaired Lemma 3 with Half-Bounded Last Layer**:
returns `c₀ : ANNChain d 1` and `θstar ∈ positiveBranchParamSet c₀ δ` with
`HasHalfBoundedLastLayer (annChainOfParams c₀ θstar)` such that `V_θstar` is positive definite on
`Ω`, approximates `Vstar` within `ε` in `W^{1,∞}(Ω_δ)`, and satisfies both orbital-derivative
bounds. -/
theorem exists_halfBounded_repu_lyapunovNet_orbitalDeriv_le {d : ℕ}
    {L_f α β γ αbar δ ε : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLipschitzEquilibriumFieldOn (unitSymmCube d) L_f f)
    (hV : IsTargetLyapunovFor d α β γ f Vstar)
    (hαbar_pos : 0 < αbar) (hαbar_lt : αbar < α) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (c₀ : ANNChain d 1) (θstar : Fin c₀.paramCount → ℝ),
      θstar ∈ positiveBranchParamSet c₀ δ ∧
        HasHalfBoundedLastLayer (annChainOfParams c₀ θstar) ∧
        IsPositiveDefiniteOn (unitSymmCube d) (annLyapunovNet c₀ repu2 αbar θstar) ∧
        (∀ x ∈ unitSymmCube d, αbar * ‖x‖ ≤ annLyapunovNet c₀ repu2 αbar θstar x) ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          α * ‖x‖ - ε ≤ annLyapunovNet c₀ repu2 αbar θstar x ∧
            annLyapunovNet c₀ repu2 αbar θstar x ≤ β * ‖x‖ + ε) ∧
        w1InftyENormOn (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θstar - Vstar) ≤ ENNReal.ofReal ε ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) f x ≤
            -(lyapunovDecayRate d γ L_f ε) * ‖x‖) ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) f x ≤
            -(lyapunovDecayRateUnscaled γ L_f ε) * ‖x‖) := by
  obtain ⟨c₀, θstar, hθ_pos, hθ_half, hpd, hval, hfderiv, hcoord, hw1, _⟩ :=
    exists_halfBounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain
      hδ hαbar_pos hαbar_lt hV.mem_lyapunovTargetSpace hε
  refine ⟨c₀, θstar, hθ_pos, hθ_half, hpd,
    fun x _ ↦ by rw [annLyapunovNet_def]; exact le_lyapunovNet _ αbar x,
    fun x hx ↦ ?_, hw1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hcube := puncturedDomain_subset _ _ hx
    have hdiff := abs_le.mp (hval x hx)
    constructor <;> linarith [hV.lower_bound hcube, hV.upper_bound hcube]
  · have hcube := puncturedDomain_subset _ _ hx
    exact orbitalDeriv_le_of_coordPartialDeriv_approx hf (zero_mem_unitSymmCube d) hε.le hcube
      (hV.orbitalDeriv_le hcube (ne_zero_of_mem_puncturedDomain hδ hx)) (fun i ↦ hcoord i x hx)
  · have hcube := puncturedDomain_subset _ _ hx
    exact orbitalDeriv_le_of_fderiv_approx hf (zero_mem_unitSymmCube d) hε.le hcube
      (hV.orbitalDeriv_le hcube (ne_zero_of_mem_puncturedDomain hδ hx)) (hfderiv x hx)

/-- **Repaired Lemma 3 (``, Equation (6))**:
existence of `c₀ : ANNChain d 1` and `θstar ∈ positiveBranchParamSet c₀ δ` (hence
`θstar ∈ signDefiniteParamSet c₀ δ ⊆ boundedParamSet c₀.paramCount`) whose Lyapunov-Net is positive
definite on `Ω`, approximates `Vstar` within `ε` in `W^{1,∞}(Ω_δ)`, and satisfies both decay bounds
on `Ω_δ`. -/
theorem exists_bounded_repu_lyapunovNet_orbitalDeriv_le {d : ℕ}
    {L_f α β γ αbar δ ε : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLipschitzEquilibriumFieldOn (unitSymmCube d) L_f f)
    (hV : IsTargetLyapunovFor d α β γ f Vstar)
    (hαbar_pos : 0 < αbar) (hαbar_lt : αbar < α) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (c₀ : ANNChain d 1) (θstar : Fin c₀.paramCount → ℝ),
      θstar ∈ positiveBranchParamSet c₀ δ ∧
        IsPositiveDefiniteOn (unitSymmCube d) (annLyapunovNet c₀ repu2 αbar θstar) ∧
        (∀ x ∈ unitSymmCube d, αbar * ‖x‖ ≤ annLyapunovNet c₀ repu2 αbar θstar x) ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          α * ‖x‖ - ε ≤ annLyapunovNet c₀ repu2 αbar θstar x ∧
            annLyapunovNet c₀ repu2 αbar θstar x ≤ β * ‖x‖ + ε) ∧
        w1InftyENormOn (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θstar - Vstar) ≤ ENNReal.ofReal ε ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) f x ≤
            -(lyapunovDecayRate d γ L_f ε) * ‖x‖) ∧
        (∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) f x ≤
            -(lyapunovDecayRateUnscaled γ L_f ε) * ‖x‖) := by
  obtain ⟨c₀, θstar, hθ_pos, -, hpd, hlow, hsqueeze, hw1, horb, horb_u⟩ :=
    exists_halfBounded_repu_lyapunovNet_orbitalDeriv_le hf hV hαbar_pos hαbar_lt hδ hε
  exact ⟨c₀, θstar, hθ_pos, hpd, hlow, hsqueeze, hw1, horb, horb_u⟩

end LyapunovNetOrbitalDeriv

/-! ### 5. Finite Relative-Radius Ball Coverings of the Punctured Domain `Ω_δ` -/

section RelativeBallCover

/-- The punctured symmetric unit cube `Ω_δ = [-1, 1]^d \ B(0; δ)` is compact. -/
theorem isCompact_puncturedDomain_unitSymmCube (d : ℕ) (δ : ℝ) :
    IsCompact (puncturedDomain (unitSymmCube d) δ) := by
  rw [puncturedDomain_def]
  exact (isCompact_unitSymmCube d).diff Metric.isOpen_ball

/-- For `d ≥ 1` and `δ < 1`, the punctured symmetric unit cube `Ω_δ = [-1, 1]^d \ B(0; δ)` is
nonempty (witnessed by the first standard basis vector `e_0`, which has norm `1 > δ`). -/
theorem nonempty_puncturedDomain_unitSymmCube {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : δ < 1) :
    (puncturedDomain (unitSymmCube d) δ).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, mem_puncturedDomain_iff.mpr ⟨?_, ?_⟩⟩
  · simpa using scale_first_basis_mem_unitSymmCube hd (t := 1) (by norm_num)
  · rw [norm_first_basis_one hd]; exact hδ.le

/-- **Finite Relative-Radius Open-Ball Covering of `Ω_δ` (Lemma 4, ``)**:
for any dimension `d ≥ 1`, any `δ ∈ (0, 1)`, and any relative radius factor `c > 0`, there exist a
positive sample count `N > 0` and collocation points `pts : Fin N → EuclideanSpace ℝ (Fin d)` in
`Ω_δ = puncturedDomain (unitSymmCube d) δ` such that
`Ω_δ ⊆ ⋃ i : Fin N, Metric.ball (pts i) (c * ‖pts i‖)`. -/
theorem exists_relative_ball_cover_puncturedDomain {d : ℕ} (hd : 0 < d)
    {δ c : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hc_pos : 0 < c) :
    ∃ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)),
      0 < N ∧
        (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) ∧
        puncturedDomain (unitSymmCube d) δ ⊆
          ⋃ i : Fin N, Metric.ball (pts i) (c * ‖pts i‖) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := puncturedDomain (unitSymmCube d) δ
  let U : K → Set (EuclideanSpace ℝ (Fin d)) := fun x ↦ Metric.ball x.1 (c * ‖x.1‖)
  have hcover_all : K ⊆ ⋃ x : K, U x := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩,
      Metric.mem_ball_self (mul_pos hc_pos (norm_pos_of_mem_puncturedDomain hδ_pos hx))⟩
  obtain ⟨t, ht_cov⟩ := (isCompact_puncturedDomain_unitSymmCube d δ).elim_finite_subcover U
    (fun _ ↦ Metric.isOpen_ball) hcover_all
  obtain ⟨x₀, hx₀⟩ := nonempty_puncturedDomain_unitSymmCube hd hδ_lt
  obtain ⟨x₁, hx₁_t, -⟩ := Set.mem_iUnion₂.mp (ht_cov hx₀)
  let e : Fin t.card ≃ {x // x ∈ t} := t.equivFin.symm
  refine ⟨t.card, fun i ↦ (e i).1.1, Finset.card_pos.mpr ⟨x₁, hx₁_t⟩, fun i ↦ (e i).1.2, ?_⟩
  intro y hy
  obtain ⟨x, hx_t, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
  refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨x, hx_t⟩, ?_⟩
  simpa [e, U] using hy_ball

end RelativeBallCover

/-! ### 6. Uniform Orbital-Derivative Lipschitz Bound on `signDefiniteParamSet` -/

section UniformOrbitalDerivLipschitz

private lemma fderiv_norm_apply_eq_inner {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) z v = ⟪‖z‖⁻¹ • z, v⟫ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (‖w‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖z‖ ^ 2))) • (2 • innerSL ℝ z)) z :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hz_pos.ne')).comp_hasFDerivAt z
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (‖w‖ ^ 2)) = fun w ↦ ‖w‖ from
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w)] at hcomp
  rw [hcomp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_sq hz_pos.le, real_inner_smul_left]
  field_simp [hz_pos.ne']

private lemma norm_unit_vec_sub_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : δ ≤ ‖x‖) (hy : δ ≤ ‖y‖) :
    ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ ≤ (2 / δ) * ‖y - x‖ := by
  have hx_pos : 0 < ‖x‖ := hδ.trans_le hx
  have hy_pos : 0 < ‖y‖ := hδ.trans_le hy
  have h1 : ‖‖y‖⁻¹ • (y - x)‖ = ‖y‖⁻¹ * ‖y - x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos)]
  have h2 : ‖(‖y‖⁻¹ - ‖x‖⁻¹) • x‖ ≤ ‖y‖⁻¹ * ‖y - x‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show ‖y‖⁻¹ - ‖x‖⁻¹ = (‖x‖ - ‖y‖) / (‖y‖ * ‖x‖) by field_simp [hx_pos.ne', hy_pos.ne'],
      abs_div, abs_of_pos (mul_pos hy_pos hx_pos),
      show |‖x‖ - ‖y‖| / (‖y‖ * ‖x‖) * ‖x‖ = ‖y‖⁻¹ * |‖y‖ - ‖x‖| by
        rw [abs_sub_comm ‖x‖ ‖y‖]; field_simp [hx_pos.ne', hy_pos.ne']]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y x) (inv_nonneg.mpr hy_pos.le)
  have hsum : ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ ≤ (2 / ‖y‖) * ‖y - x‖ := by
    rw [show ‖y‖⁻¹ • y - ‖x‖⁻¹ • x = ‖y‖⁻¹ • (y - x) + (‖y‖⁻¹ - ‖x‖⁻¹) • x by
      rw [smul_sub, sub_smul]; abel]
    calc ‖‖y‖⁻¹ • (y - x) + (‖y‖⁻¹ - ‖x‖⁻¹) • x‖
        ≤ ‖‖y‖⁻¹ • (y - x)‖ + ‖(‖y‖⁻¹ - ‖x‖⁻¹) • x‖ := norm_add_le _ _
      _ ≤ ‖y‖⁻¹ * ‖y - x‖ + ‖y‖⁻¹ * ‖y - x‖ := by linarith [h1, h2]
      _ = (2 / ‖y‖) * ‖y - x‖ := by ring
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) hδ hy) (norm_nonneg _))

private lemma abs_orbitalDeriv_norm_sub_le {d : ℕ} {L_f δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsLipschitzEquilibriumFieldOn (unitSymmCube d) L_f f) (hδ : 0 < δ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ puncturedDomain (unitSymmCube d) δ)
    (hy : y ∈ puncturedDomain (unitSymmCube d) δ) :
    |orbitalDeriv (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) f y -
        orbitalDeriv (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) f x| ≤
      ((2 / δ) * L_f * Real.sqrt d + L_f) * ‖y - x‖ := by
  have hx_cube := puncturedDomain_subset _ _ hx
  have hy_cube := puncturedDomain_subset _ _ hy
  have hx_norm : δ ≤ ‖x‖ := (mem_puncturedDomain_iff.mp hx).2
  have hy_norm : δ ≤ ‖y‖ := (mem_puncturedDomain_iff.mp hy).2
  have hx_pos : 0 < ‖x‖ := hδ.trans_le hx_norm
  have hun_x : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  rw [orbitalDeriv_def, orbitalDeriv_def,
    fderiv_norm_apply_eq_inner (ne_zero_of_mem_puncturedDomain hδ hy) (f y),
    fderiv_norm_apply_eq_inner (ne_zero_of_mem_puncturedDomain hδ hx) (f x),
    show ⟪‖y‖⁻¹ • y, f y⟫ - ⟪‖x‖⁻¹ • x, f x⟫ =
      ⟪‖y‖⁻¹ • y - ‖x‖⁻¹ • x, f y⟫ +
        ⟪‖x‖⁻¹ • x, f y - f x⟫ by rw [inner_sub_left, inner_sub_right]; ring]
  have h1 : |⟪‖y‖⁻¹ • y - ‖x‖⁻¹ • x, f y⟫| ≤ ((2 / δ) * ‖y - x‖) * (L_f * Real.sqrt d) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_unit_vec_sub_le hδ hx_norm hy_norm)
      (hf.norm_apply_le_mul_sqrt hy_cube) (norm_nonneg _) (by positivity))
  have h2 : |⟪‖x‖⁻¹ • x, f y - f x⟫| ≤ L_f * ‖y - x‖ := by
    calc |⟪‖x‖⁻¹ • x, f y - f x⟫| ≤ ‖‖x‖⁻¹ • x‖ * ‖f y - f x‖ := abs_real_inner_le_norm _ _
      _ = ‖f y - f x‖ := by rw [hun_x, one_mul]
      _ ≤ L_f * ‖y - x‖ := hf.norm_sub_le hy_cube hx_cube
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Proven Uniform Orbital-Derivative Lipschitz Constant `M > 0` on `signDefiniteParamSet`
(Repaired Line 471)**:
for any RePU architecture `c₀ : ANNChain d 1`, `L_f`-Lipschitz equilibrium vector field `f` on
`unitSymmCube d`, `αbar : ℝ`, and `δ > 0`, there exists `M > 0` such that
`orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f` is `M`-Lipschitz on `Ω_δ` for every
`θ ∈ signDefiniteParamSet c₀ δ`. -/
theorem exists_lipschitz_orbitalDeriv_annLyapunovNet_on_signDefinite {d : ℕ}
    (c₀ : ANNChain d 1) {L_f αbar δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsLipschitzEquilibriumFieldOn (unitSymmCube d) L_f f) (hδ : 0 < δ) :
    ∃ M > 0, ∀ θ ∈ signDefiniteParamSet c₀ δ,
      ∀ x ∈ puncturedDomain (unitSymmCube d) δ, ∀ y ∈ puncturedDomain (unitSymmCube d) δ,
        |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f y -
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f x| ≤ M * ‖y - x‖ := by
  obtain ⟨B_grad, L_grad, ⟨hBg, hLg⟩, hgrad⟩ :=
    exists_uniform_fderiv_bounds_annScalarRealize_repu2 c₀ (R := 1) zero_le_one
  let C_phi : ℝ := L_grad * (L_f * Real.sqrt d) + B_grad * L_f
  let C_norm : ℝ := (2 / δ) * L_f * Real.sqrt d + L_f
  let M : ℝ := max 1 (C_phi + |αbar| * C_norm)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun θ hθ x hx y hy ↦ ?_⟩
  obtain ⟨hθ_bdd, hsign⟩ := mem_signDefiniteParamSet_iff.mp hθ
  have hx_cube := puncturedDomain_subset _ _ hx
  have hy_cube := puncturedDomain_subset _ _ hy
  have hx_ne := ne_zero_of_mem_puncturedDomain hδ hx
  have hy_ne := ne_zero_of_mem_puncturedDomain hδ hy
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := annScalarRealize c₀ repu2 θ
  have hφ_diff : Differentiable ℝ φ := differentiable_annScalarRealize_repu2 c₀ θ
  have hgrad_xy := hgrad θ hθ_bdd x y
    (norm_ofLp_le_one_of_mem_unitSymmCube hx_cube) (norm_ofLp_le_one_of_mem_unitSymmCube hy_cube)
  have hphi_lip : |orbitalDeriv φ f y - orbitalDeriv φ f x| ≤ C_phi * ‖y - x‖ := by
    rw [orbitalDeriv_def, orbitalDeriv_def, show fderiv ℝ φ y (f y) - fderiv ℝ φ x (f x) =
      (fderiv ℝ φ y - fderiv ℝ φ x) (f y) +
        fderiv ℝ φ x (f y - f x) by rw [sub_apply, map_sub]; ring]
    have h1 : |(fderiv ℝ φ y - fderiv ℝ φ x) (f y)| ≤ (L_grad * ‖y - x‖) * (L_f * Real.sqrt d) := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ φ y - fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul hgrad_xy.2
        (hf.norm_apply_le_mul_sqrt hy_cube) (norm_nonneg _) (mul_nonneg hLg (norm_nonneg _)))
    have h2 : |fderiv ℝ φ x (f y - f x)| ≤ B_grad * (L_f * ‖y - x‖) := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul hgrad_xy.1
        (hf.norm_sub_le hy_cube hx_cube) (norm_nonneg _) hBg)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C_phi]; ring))
  have hcombine : |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f y -
      orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f x| ≤
      |orbitalDeriv φ f y - orbitalDeriv φ f x| + |αbar| *
        |orbitalDeriv (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) f y -
          orbitalDeriv (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) f x| := by
    rw [show annLyapunovNet c₀ repu2 αbar θ = lyapunovNet φ αbar from
      funext (annLyapunovNet_def c₀ repu2 αbar θ)]
    rcases hsign with hgt | hlt
    · rw [orbitalDeriv_lyapunovNet_of_gt f (hφ_diff y) hy_ne (hgt y hy),
        orbitalDeriv_lyapunovNet_of_gt f (hφ_diff x) hx_ne (hgt x hx),
        show (orbitalDeriv φ f y + αbar * orbitalDeriv (fun w ↦ ‖w‖) f y) -
          (orbitalDeriv φ f x + αbar * orbitalDeriv (fun w ↦ ‖w‖) f x) =
          (orbitalDeriv φ f y - orbitalDeriv φ f x) +
            αbar * (orbitalDeriv (fun w ↦ ‖w‖) f y - orbitalDeriv (fun w ↦ ‖w‖) f x) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
    · rw [orbitalDeriv_lyapunovNet_of_lt f (hφ_diff y) hy_ne (hlt y hy),
        orbitalDeriv_lyapunovNet_of_lt f (hφ_diff x) hx_ne (hlt x hx),
        show (-orbitalDeriv φ f y + αbar * orbitalDeriv (fun w ↦ ‖w‖) f y) -
          (-orbitalDeriv φ f x + αbar * orbitalDeriv (fun w ↦ ‖w‖) f x) =
          -(orbitalDeriv φ f y - orbitalDeriv φ f x) +
            αbar * (orbitalDeriv (fun w ↦ ‖w‖) f y - orbitalDeriv (fun w ↦ ‖w‖) f x) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul])
  calc |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f y -
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f x|
      ≤ C_phi * ‖y - x‖ + |αbar| * (C_norm * ‖y - x‖) := hcombine.trans (add_le_add hphi_lip
          (mul_le_mul_of_nonneg_left (abs_orbitalDeriv_norm_sub_le hf hδ hx hy) (abs_nonneg _)))
    _ = (C_phi + |αbar| * C_norm) * ‖y - x‖ := by ring
    _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end UniformOrbitalDerivLipschitz

/-! ### 7. Repaired Theorem 1: Certification of Empirical Risk Minimizers (Zero `hlip`) -/

section EmpiricalRiskCertification

/-- **Pointwise-to-Domain Orbital-Derivative Transfer via a Relative-Radius Ball Cover**:
if `pts : Fin N → EuclideanSpace ℝ (Fin d)` in `Ω_δ` covers `Ω_δ` by balls
`B(pts i; c * ‖pts i‖)`, `orbitalDeriv V f` is `M`-Lipschitz on `Ω_δ` (`0 < M`), `c < γbar / M`,
and `DV(pts i) · f(pts i) ≤ -γbar * ‖pts i‖` for all `i : Fin N`, then
`DV(y) · f(y) ≤ -(γbar - M * c) * δ` for all `y ∈ Ω_δ`. -/
theorem orbitalDeriv_le_on_puncturedDomain_of_relative_cover {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {δ γbar M c : ℝ}
    {pts : Fin N → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : 0 < M) (hc : c < γbar / M)
    (hpts_mem : ∀ i : Fin N, pts i ∈ puncturedDomain Ω δ)
    (hcover : puncturedDomain Ω δ ⊆ ⋃ i : Fin N, Metric.ball (pts i) (c * ‖pts i‖))
    (hlip : ∀ x ∈ puncturedDomain Ω δ, ∀ y ∈ puncturedDomain Ω δ,
      |orbitalDeriv V f y - orbitalDeriv V f x| ≤ M * ‖y - x‖)
    (hpts_orb : ∀ i : Fin N, orbitalDeriv V f (pts i) ≤ -γbar * ‖pts i‖) :
    ∀ y ∈ puncturedDomain Ω δ, orbitalDeriv V f y ≤ -(γbar - M * c) * δ := by
  have hMc_lt : M * c < γbar := by have h := (lt_div_iff₀ hM).mp hc; linarith
  intro y hy
  obtain ⟨i, hy_ball⟩ := Set.mem_iUnion.mp (hcover hy)
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  have hx_norm : δ ≤ ‖pts i‖ := (mem_puncturedDomain_iff.mp (hpts_mem i)).2
  have hdiff_le : orbitalDeriv V f y - orbitalDeriv V f (pts i) ≤ M * (c * ‖pts i‖) :=
    calc orbitalDeriv V f y - orbitalDeriv V f (pts i)
        ≤ |orbitalDeriv V f y - orbitalDeriv V f (pts i)| := le_abs_self _
      _ ≤ M * ‖y - pts i‖ := hlip (pts i) (hpts_mem i) y hy
      _ ≤ M * (c * ‖pts i‖) := mul_le_mul_of_nonneg_left hy_ball.le hM.le
  have hscale : (γbar - M * c) * δ ≤ (γbar - M * c) * ‖pts i‖ :=
    mul_le_mul_of_nonneg_left hx_norm (by linarith)
  linarith [hpts_orb i]

/-- **Certification for Fixed Architecture over `signDefiniteParamSet` (`L¹`, Zero `hlip`)**:
given `d ≥ 1`, `δ ∈ (0, 1)`, `0 < αbar`, `0 < γbar`, an `L_f`-Lipschitz equilibrium vector field
`f` on `unitSymmCube d`, and an architecture `c₀ : ANNChain d 1` with a witness
`θstar ∈ signDefiniteParamSet c₀ δ` satisfying `DV_{θstar}(x) · f(x) ≤ -γbar * ‖x‖` on `Ω_δ`,
there exists a proven uniform orbital-derivative Lipschitz constant `M > 0` on
`signDefiniteParamSet c₀ δ` (with `0 < γbar / M`) such that for every `c ∈ (0, γbar / M)`, there
exist `N > 0` and collocation points `pts : Fin N → Ω_δ` covering `Ω_δ` by balls
`B(pts i; c * ‖pts i‖)`, and furthermore for EVERY such finite relative-ball covering `(N, pts)`,
a zero-risk `L¹` global minimizer on `signDefiniteParamSet c₀ δ` exists and every global minimizer
on `signDefiniteParamSet c₀ δ` achieves risk `0`, satisfies
`DV_{θhat}(y) · f(y) ≤ -(γbar - M * c) * δ` on `Ω_δ`, and is a `δ`-accurate Lyapunov function on
`unitSymmCube d`. -/
theorem certification_of_signDefinite_empiricalLyapunovRiskL1_minimizer {d : ℕ} (hd : 0 < d)
    (c₀ : ANNChain d 1) {L_f αbar δ γbar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hαbar : 0 < αbar) (hγbar : 0 < γbar)
    (hf : IsLipschitzEquilibriumFieldOn (unitSymmCube d) L_f f)
    (hexists :
      ∃ θstar ∈ signDefiniteParamSet c₀ δ,
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) f x ≤ -γbar * ‖x‖) :
    ∃ M > 0, 0 < γbar / M ∧
      (∀ θ ∈ signDefiniteParamSet c₀ δ,
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ, ∀ y ∈ puncturedDomain (unitSymmCube d) δ,
          |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f y -
            orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f x| ≤ M * ‖y - x‖) ∧
      ∀ c : ℝ, 0 < c → c < γbar / M →
        (∃ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N ∧
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) ∧
          (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
            ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) ∧
          (∃ θ₀ ∈ signDefiniteParamSet c₀ δ,
            empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) = 0 ∧
            ∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) ≤
                empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) ∧
          ∀ θhat ∈ signDefiniteParamSet c₀ δ,
            (∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) ≤
                empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) →
            empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
            (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
              orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) f y ≤ -(γbar - M * c) * δ) ∧
            IsDeltaAccurateLyapunovOn (unitSymmCube d) δ f (annLyapunovNet c₀ repu2 αbar θhat)) ∧
        ∀ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N →
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) →
          (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
            ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) →
          (∃ θ₀ ∈ signDefiniteParamSet c₀ δ,
            empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) = 0 ∧
            ∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) ≤
                empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) ∧
          ∀ θhat ∈ signDefiniteParamSet c₀ δ,
            (∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) ≤
                empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) →
            empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
            (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
              orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) f y ≤ -(γbar - M * c) * δ) ∧
            IsDeltaAccurateLyapunovOn (unitSymmCube d) δ f (annLyapunovNet c₀ repu2 αbar θhat) := by
  obtain ⟨M, hM_pos, hlip⟩ :=
    exists_lipschitz_orbitalDeriv_annLyapunovNet_on_signDefinite c₀ (αbar := αbar) hf hδ_pos
  obtain ⟨θstar, hθstar_mem, hθstar_orb⟩ := hexists
  refine ⟨M, hM_pos, div_pos hγbar hM_pos, hlip, fun c hc_pos hc_lt ↦ ?_⟩
  let D := puncturedDomain (unitSymmCube d) δ
  let Θ := signDefiniteParamSet c₀ δ
  let V := annLyapunovNet c₀ repu2 αbar
  let R {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) (θ : Fin c₀.paramCount → ℝ) :=
    empiricalLyapunovRiskL1 pts f γbar (V θ)
  have hfor_pts : ∀ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N →
      (∀ i, pts i ∈ D) → (∀ y ∈ D, ∃ i, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) →
      (∃ θ₀ ∈ Θ, R pts θ₀ = 0 ∧ ∀ θ ∈ Θ, R pts θ₀ ≤ R pts θ) ∧
      ∀ θhat ∈ Θ, (∀ θ ∈ Θ, R pts θhat ≤ R pts θ) →
        R pts θhat = 0 ∧ (∀ y ∈ D, orbitalDeriv (V θhat) f y ≤ -(γbar - M * c) * δ) ∧
        IsDeltaAccurateLyapunovOn (unitSymmCube d) δ f (V θhat) := by
    intro N pts hN_pos hpts_mem hcover
    have hℓ_θstar : R pts θstar = 0 := (empiricalLyapunovRiskL1_eq_zero_iff hN_pos pts f γbar _).mpr
      fun i ↦ hθstar_orb (pts i) (hpts_mem i)
    refine ⟨⟨θstar, hθstar_mem, hℓ_θstar, fun θ _ ↦ by
        rw [hℓ_θstar]; exact empiricalLyapunovRiskL1_nonneg pts f γbar _⟩,
      fun θhat hθhat_mem hmin ↦ ?_⟩
    have hℓ_θhat : R pts θhat = 0 :=
      le_antisymm ((hmin θstar hθstar_mem).trans_eq hℓ_θstar)
        (empiricalLyapunovRiskL1_nonneg pts f γbar _)
    have horb_dom : ∀ y ∈ D, orbitalDeriv (V θhat) f y ≤ -(γbar - M * c) * δ :=
      orbitalDeriv_le_on_puncturedDomain_of_relative_cover hM_pos hc_lt hpts_mem
        (fun y hy ↦ Set.mem_iUnion.mpr (hcover y hy)) (hlip θhat hθhat_mem)
        ((empiricalLyapunovRiskL1_eq_zero_iff hN_pos pts f γbar _).mp hℓ_θhat)
    have hMc_lt : M * c < γbar := by have h := (lt_div_iff₀ hM_pos).mp hc_lt; linarith
    have hneg_bound : -(γbar - M * c) * δ < 0 := by
      have hpos : 0 < (γbar - M * c) * δ := mul_pos (by linarith) hδ_pos; linarith
    exact ⟨hℓ_θhat, horb_dom, isDeltaAccurateLyapunovOn_iff.mpr
      ⟨isPositiveDefiniteOn_annLyapunovNet (unitSymmCube d) c₀ repu2 hαbar θhat,
        fun y hy ↦ (horb_dom y hy).trans_lt hneg_bound⟩⟩
  obtain ⟨N, pts, hN_pos, hpts_mem, hcover⟩ :=
    exists_relative_ball_cover_puncturedDomain hd hδ_pos hδ_lt hc_pos
  have hcov' : ∀ y ∈ D, ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖) :=
    fun y hy ↦ Set.mem_iUnion.mp (hcover hy)
  exact ⟨⟨N, pts, hN_pos, hpts_mem, hcov', hfor_pts N pts hN_pos hpts_mem hcov'⟩, hfor_pts⟩

/-- **Headline Repaired Theorem 1 (`L¹` Empirical Lyapunov Risk, Zero `hlip`)**:
given `d ≥ 1`, `δ ∈ (0, 1)`, `0 < αbar < α`, `0 < ε`, an `L_f`-Lipschitz equilibrium vector field
`f` on `unitSymmCube d`, a target Lyapunov function `Vstar` satisfying
`IsTargetLyapunovFor d α β γ f Vstar`, and `0 < γbar ≤ lyapunovDecayRate d γ L_f ε`, there exist
a RePU network architecture `c₀ : ANNChain d 1` and a proven uniform orbital-derivative Lipschitz
constant `M > 0` on `signDefiniteParamSet c₀ δ` (with `0 < γbar / M`) such that for every
`c ∈ (0, γbar / M)` (in particular `c ∈ (0, min (γbar / M) 1)`), there exist `N > 0` and
collocation points `pts : Fin N → Ω_δ` covering `Ω_δ` by balls `B(pts i; c * ‖pts i‖)`, and
for EVERY such finite relative-ball covering `(N, pts)`, an `L¹` empirical risk minimizer on
`signDefiniteParamSet c₀ δ` exists with risk `0`, and every global minimizer on
`signDefiniteParamSet c₀ δ` achieves risk `0`, satisfies
`DV_{θhat}(y) · f(y) ≤ -(γbar - M * c) * δ` on `Ω_δ`, and is a `δ`-accurate Lyapunov function on
`Ω = [-1, 1]^d`. -/
theorem exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRiskL1
    {d : ℕ} (hd : 0 < d) {L_f α β γ αbar δ ε γbar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hαbar_pos : 0 < αbar) (hαbar_lt : αbar < α) (hε : 0 < ε)
    (hf : IsLipschitzEquilibriumFieldOn (unitSymmCube d) L_f f)
    (hV : IsTargetLyapunovFor d α β γ f Vstar)
    (hγbar_pos : 0 < γbar) (hγbar_le : γbar ≤ lyapunovDecayRate d γ L_f ε) :
    ∃ (c₀ : ANNChain d 1) (M : ℝ), 0 < M ∧ 0 < γbar / M ∧
      (∀ θ ∈ signDefiniteParamSet c₀ δ,
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ, ∀ y ∈ puncturedDomain (unitSymmCube d) δ,
          |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f y -
            orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f x| ≤ M * ‖y - x‖) ∧
      ∀ c : ℝ, 0 < c → c < γbar / M →
        (∃ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N ∧
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) ∧
          (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
            ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) ∧
          (∃ θ₀ ∈ signDefiniteParamSet c₀ δ,
            empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) = 0 ∧
            ∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) ≤
                empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) ∧
          ∀ θhat ∈ signDefiniteParamSet c₀ δ,
            (∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) ≤
                empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) →
            empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
            (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
              orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) f y ≤ -(γbar - M * c) * δ) ∧
            IsDeltaAccurateLyapunovOn (unitSymmCube d) δ f (annLyapunovNet c₀ repu2 αbar θhat)) ∧
        ∀ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N →
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) →
          (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
            ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) →
          (∃ θ₀ ∈ signDefiniteParamSet c₀ δ,
            empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) = 0 ∧
            ∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) ≤
                empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) ∧
          ∀ θhat ∈ signDefiniteParamSet c₀ δ,
            (∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) ≤
                empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) →
            empiricalLyapunovRiskL1 pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
            (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
              orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) f y ≤ -(γbar - M * c) * δ) ∧
            IsDeltaAccurateLyapunovOn (unitSymmCube d) δ f (annLyapunovNet c₀ repu2 αbar θhat) := by
  obtain ⟨c₀, θstar, hθ_pos, -, -, -, -, horb, -⟩ :=
    exists_bounded_repu_lyapunovNet_orbitalDeriv_le hf hV hαbar_pos hαbar_lt hδ_pos hε
  obtain ⟨M, hM_pos, hdiv_pos, hlip, hcert⟩ :=
    certification_of_signDefinite_empiricalLyapunovRiskL1_minimizer
      hd c₀ hδ_pos hδ_lt hαbar_pos hγbar_pos hf
      ⟨θstar, positiveBranchParamSet_subset_signDefiniteParamSet c₀ δ hθ_pos,
        fun x hx ↦ (horb x hx).trans
          (mul_le_mul_of_nonneg_right (neg_le_neg hγbar_le) (norm_nonneg x))⟩
  exact ⟨c₀, M, hM_pos, hdiv_pos, hlip, hcert⟩

/-- **Headline Repaired Theorem 1 (`L²` Empirical Lyapunov Risk, Zero `hlip`)**:
the exact zero-`hlip` certification theorem for the `L²` empirical Lyapunov risk
`empiricalLyapunovRisk` (Equation (4)) over `signDefiniteParamSet c₀ δ`, establishing both
existence of a finite relative-ball covering and universal certification across every finite
relative-ball covering `(N, pts)`. -/
theorem exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRisk
    {d : ℕ} (hd : 0 < d) {L_f α β γ αbar δ ε γbar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hαbar_pos : 0 < αbar) (hαbar_lt : αbar < α) (hε : 0 < ε)
    (hf : IsLipschitzEquilibriumFieldOn (unitSymmCube d) L_f f)
    (hV : IsTargetLyapunovFor d α β γ f Vstar)
    (hγbar_pos : 0 < γbar) (hγbar_le : γbar ≤ lyapunovDecayRate d γ L_f ε) :
    ∃ (c₀ : ANNChain d 1) (M : ℝ), 0 < M ∧ 0 < γbar / M ∧
      (∀ θ ∈ signDefiniteParamSet c₀ δ,
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ, ∀ y ∈ puncturedDomain (unitSymmCube d) δ,
          |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f y -
            orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) f x| ≤ M * ‖y - x‖) ∧
      ∀ c : ℝ, 0 < c → c < γbar / M →
        (∃ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N ∧
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) ∧
          (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
            ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) ∧
          (∃ θ₀ ∈ signDefiniteParamSet c₀ δ,
            empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) = 0 ∧
            ∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) ≤
                empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) ∧
          ∀ θhat ∈ signDefiniteParamSet c₀ δ,
            (∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) ≤
                empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) →
            empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
            (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
              orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) f y ≤ -(γbar - M * c) * δ) ∧
            IsDeltaAccurateLyapunovOn (unitSymmCube d) δ f (annLyapunovNet c₀ repu2 αbar θhat)) ∧
        ∀ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N →
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) →
          (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
            ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) →
          (∃ θ₀ ∈ signDefiniteParamSet c₀ δ,
            empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) = 0 ∧
            ∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θ₀) ≤
                empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) ∧
          ∀ θhat ∈ signDefiniteParamSet c₀ δ,
            (∀ θ ∈ signDefiniteParamSet c₀ δ,
              empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) ≤
                empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θ)) →
            empiricalLyapunovRisk pts f γbar (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
            (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
              orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) f y ≤ -(γbar - M * c) * δ) ∧
            IsDeltaAccurateLyapunovOn (unitSymmCube d) δ f (annLyapunovNet c₀ repu2 αbar θhat) := by
  obtain ⟨c₀, M, hM_pos, hdiv_pos, hlip, hcert1⟩ :=
    exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRiskL1
      hd hδ_pos hδ_lt hαbar_pos hαbar_lt hε hf hV hγbar_pos hγbar_le
  refine ⟨c₀, M, hM_pos, hdiv_pos, hlip, fun c hc_pos hc_lt ↦ ?_⟩
  obtain ⟨⟨N₀, pts₀, hN₀_pos, hpts₀_mem, hcover₀, _⟩, huniv1⟩ := hcert1 c hc_pos hc_lt
  let D := puncturedDomain (unitSymmCube d) δ
  let Θ := signDefiniteParamSet c₀ δ
  let V := annLyapunovNet c₀ repu2 αbar
  let R {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) (θ : Fin c₀.paramCount → ℝ) :=
    empiricalLyapunovRisk pts f γbar (V θ)
  have hfor_pts2 : ∀ (N : ℕ) (pts : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N →
      (∀ i, pts i ∈ D) → (∀ y ∈ D, ∃ i, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) →
      (∃ θ₀ ∈ Θ, R pts θ₀ = 0 ∧ ∀ θ ∈ Θ, R pts θ₀ ≤ R pts θ) ∧
      ∀ θhat ∈ Θ, (∀ θ ∈ Θ, R pts θhat ≤ R pts θ) →
        R pts θhat = 0 ∧ (∀ y ∈ D, orbitalDeriv (V θhat) f y ≤ -(γbar - M * c) * δ) ∧
        IsDeltaAccurateLyapunovOn (unitSymmCube d) δ f (V θhat) := by
    intro N pts hN_pos hpts_mem hcover
    obtain ⟨⟨θ₀, hθ₀_mem, hℓ1_θ₀, _⟩, hmin1⟩ := huniv1 N pts hN_pos hpts_mem hcover
    have hℓ2_θ₀ : R pts θ₀ = 0 :=
      (empiricalLyapunovRisk_eq_zero_iff_empiricalLyapunovRiskL1_eq_zero pts f γbar _).mpr hℓ1_θ₀
    refine ⟨⟨θ₀, hθ₀_mem, hℓ2_θ₀, fun θ _ ↦ by
        rw [hℓ2_θ₀]; exact empiricalLyapunovRisk_nonneg pts f γbar _⟩,
      fun θhat hθhat_mem hmin2 ↦ ?_⟩
    have hℓ2_θhat : R pts θhat = 0 :=
      le_antisymm ((hmin2 θ₀ hθ₀_mem).trans_eq hℓ2_θ₀) (empiricalLyapunovRisk_nonneg pts f γbar _)
    have hℓ1_θhat : empiricalLyapunovRiskL1 pts f γbar (V θhat) = 0 :=
      (empiricalLyapunovRisk_eq_zero_iff_empiricalLyapunovRiskL1_eq_zero pts f γbar _).mp hℓ2_θhat
    obtain ⟨_, horb_dom, hdelta⟩ := hmin1 θhat hθhat_mem fun θ _ ↦ by
      rw [hℓ1_θhat]; exact empiricalLyapunovRiskL1_nonneg pts f γbar _
    exact ⟨hℓ2_θhat, horb_dom, hdelta⟩
  exact ⟨⟨N₀, pts₀, hN₀_pos, hpts₀_mem, hcover₀,
      hfor_pts2 N₀ pts₀ hN₀_pos hpts₀_mem hcover₀⟩, hfor_pts2⟩

end EmpiricalRiskCertification

/-! ### 8. Intended-Domain Joint Non-Vacuity Directly Invoking Repaired Theorem 1 -/

section JointNonVacuity

/-- Stable linear vector field `f(x) = (-k) • x` on `EuclideanSpace ℝ (Fin d)`. -/
def linearStableField (d : ℕ) (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (-k) • x

lemma linearStableField_def (d : ℕ) (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearStableField d k x = (-k) • x := by rfl

@[simp, grind =]
lemma linearStableField_apply (d : ℕ) (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearStableField d k x = (-k) • x := by rfl

/-- For any `k > 0` and domain `Ω ⊆ EuclideanSpace ℝ (Fin d)`, `linearStableField d k` is a
`k`-Lipschitz equilibrium vector field on `Ω`. -/
theorem isLipschitzEquilibriumFieldOn_linearStableField (d : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {k : ℝ} (hk : 0 < k) :
    IsLipschitzEquilibriumFieldOn Ω k (linearStableField d k) := by
  rw [isLipschitzEquilibriumFieldOn_iff]
  refine ⟨hk, lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ ↦ ?_, smul_zero (-k)⟩
  rw [Real.coe_toNNReal k hk.le, dist_eq_norm, dist_eq_norm,
    linearStableField_def, linearStableField_def, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_pos hk]

/-- Scaled Euclidean norm target Lyapunov function `V^*(x) = α * ‖x‖` on
`EuclideanSpace ℝ (Fin d)`. -/
def normTargetLyapunov (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := α * ‖x‖

lemma normTargetLyapunov_def (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normTargetLyapunov d α x = α * ‖x‖ := by rfl

@[simp, grind =]
lemma normTargetLyapunov_apply (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normTargetLyapunov d α x = α * ‖x‖ := by rfl

/-- Radial Euler homogeneity of the Fréchet derivative of `normTargetLyapunov d α`: for any
`x ≠ 0`, `fderiv ℝ (normTargetLyapunov d α) x x = α * ‖x‖`. -/
theorem fderiv_normTargetLyapunov_self {d : ℕ} (α : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    fderiv ℝ (normTargetLyapunov d α) x x = α * ‖x‖ := by
  have hdiff : DifferentiableAt ℝ (normTargetLyapunov d α) x := by
    rw [show normTargetLyapunov d α = fun y ↦ α * ‖y‖ from funext (normTargetLyapunov_def d α)]
    exact (differentiableAt_id.norm ℝ hx).const_mul α
  have hγ : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hV_at_one : HasFDerivAt (normTargetLyapunov d α)
      (fderiv ℝ (normTargetLyapunov d α) x) ((1 : ℝ) • x) := by simpa using hdiff.hasFDerivAt
  have hev : (fun t : ℝ ↦ t * (α * ‖x‖)) =ᶠ[nhds (1 : ℝ)]
      ((normTargetLyapunov d α) ∘ fun t : ℝ ↦ t • x) := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    change t * (α * ‖x‖) = normTargetLyapunov d α (t • x)
    rw [normTargetLyapunov_def, norm_smul, Real.norm_eq_abs, abs_of_pos ht]; ring
  have hlin : HasDerivAt (fun t : ℝ ↦ t * (α * ‖x‖)) (α * ‖x‖) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (α * ‖x‖)
  exact (hV_at_one.comp_hasDerivAt 1 hγ).unique (hlin.congr_of_eventuallyEq hev.symm)

/-- At every nonzero state `x ≠ 0`, the orbital derivative of `normTargetLyapunov d α` along
`linearStableField d k` equals `-(α * k) * ‖x‖`. -/
theorem orbitalDeriv_normTargetLyapunov_linearStableField {d : ℕ} (α k : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    orbitalDeriv (normTargetLyapunov d α) (linearStableField d k) x = -(α * k) * ‖x‖ := by
  rw [orbitalDeriv_def, linearStableField_def, map_smul, smul_eq_mul,
    fderiv_normTargetLyapunov_self α hx]
  ring

/-- For any dimension `d : ℕ`, `α > 0`, and `k > 0`, `normTargetLyapunov d α` satisfies
`IsTargetLyapunovFor d α α (α * k) (linearStableField d k) (normTargetLyapunov d α)`. -/
theorem isTargetLyapunovFor_normTargetLyapunov (d : ℕ) {α k : ℝ}
    (hα : 0 < α) (hk : 0 < k) :
    IsTargetLyapunovFor d α α (α * k) (linearStableField d k) (normTargetLyapunov d α) := by
  rw [isTargetLyapunovFor_iff]
  have hmem : normTargetLyapunov d α ∈ lyapunovTargetSpace d α := by
    rw [show normTargetLyapunov d α = fun x ↦ α * ‖x‖ from funext (normTargetLyapunov_def d α)]
    exact norm_mul_mem_lyapunovTargetSpace d α
  refine ⟨hα, hα, mul_pos hα hk, hmem,
    fun x _ ↦ ⟨by rw [normTargetLyapunov_def], by rw [normTargetLyapunov_def]⟩,
    fun x _ hx ↦ ?_⟩
  rw [orbitalDeriv_normTargetLyapunov_linearStableField α k hx]

/-- **Joint Intended-Domain Non-Vacuity Directly Invoking Repaired Theorem 1**:
for every dimension `d ≥ 1`, decay constant `k > 0`, norm weights `0 < αbar < α`, radius
`δ ∈ (0, 1)`, tolerance `0 < ε`, and target margin
`0 < γbar ≤ lyapunovDecayRate d (α * k) k ε`, directly instantiating
`exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRiskL1` on
`linearStableField d k` and `normTargetLyapunov d α` yields an explicit RePU architecture
`c₀ : ANNChain d 1`, a uniform Lipschitz constant `M > 0`, a covering ratio
`c ∈ (0, min (γbar / M) 1)`, `N > 0` collocation points `pts : Fin N → Ω_δ`, and a global
minimizer `θhat ∈ signDefiniteParamSet c₀ δ` attaining zero `L¹` and `L²` empirical risks and
certified as a `δ`-accurate Lyapunov function on `unitSymmCube d`. -/
theorem intended_domain_certification_nonvacuous {d : ℕ} (hd : 0 < d)
    {k α αbar δ ε γbar : ℝ} (hk : 0 < k)
    (hαbar_pos : 0 < αbar) (hαbar_lt : αbar < α)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hε_pos : 0 < ε) (hγbar_pos : 0 < γbar)
    (hγbar_le : γbar ≤ lyapunovDecayRate d (α * k) k ε) :
    IsLipschitzEquilibriumFieldOn (unitSymmCube d) k (linearStableField d k) ∧
      IsTargetLyapunovFor d α α (α * k) (linearStableField d k) (normTargetLyapunov d α) ∧
      ∃ (c₀ : ANNChain d 1) (M c : ℝ) (N : ℕ)
        (pts : Fin N → EuclideanSpace ℝ (Fin d)) (θhat : Fin c₀.paramCount → ℝ),
        0 < M ∧ 0 < c ∧ c < γbar / M ∧ c < 1 ∧ 0 < N ∧
          (∀ θ ∈ signDefiniteParamSet c₀ δ,
            ∀ x ∈ puncturedDomain (unitSymmCube d) δ, ∀ y ∈ puncturedDomain (unitSymmCube d) δ,
              |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) (linearStableField d k) y -
                orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) (linearStableField d k) x| ≤
                  M * ‖y - x‖) ∧
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) ∧
          (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
            ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) ∧
          θhat ∈ signDefiniteParamSet c₀ δ ∧
          (∀ θ ∈ signDefiniteParamSet c₀ δ,
            empiricalLyapunovRiskL1 pts (linearStableField d k) γbar
              (annLyapunovNet c₀ repu2 αbar θhat) ≤
            empiricalLyapunovRiskL1 pts (linearStableField d k) γbar
              (annLyapunovNet c₀ repu2 αbar θ)) ∧
          empiricalLyapunovRiskL1 pts (linearStableField d k) γbar
            (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
          empiricalLyapunovRisk pts (linearStableField d k) γbar
            (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
          (∀ y ∈ puncturedDomain (unitSymmCube d) δ,
            orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (linearStableField d k) y ≤
              -(γbar - M * c) * δ) ∧
          IsDeltaAccurateLyapunovOn (unitSymmCube d) δ (linearStableField d k)
            (annLyapunovNet c₀ repu2 αbar θhat) := by
  have hf := isLipschitzEquilibriumFieldOn_linearStableField d (unitSymmCube d) hk
  have hV := isTargetLyapunovFor_normTargetLyapunov d (hαbar_pos.trans hαbar_lt) hk
  obtain ⟨c₀, M, hM_pos, -, hlip, hcert⟩ :=
    exists_zero_minimizer_and_isDeltaAccurateLyapunovOn_of_empiricalLyapunovRiskL1
      hd hδ_pos hδ_lt hαbar_pos hαbar_lt hε_pos hf hV hγbar_pos hγbar_le
  let c : ℝ := min (1 / 2) (γbar / (2 * M))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hγbar_pos (mul_pos (by norm_num) hM_pos))
  have hc_lt : c < γbar / M := (min_le_right _ _).trans_lt <| by
    rw [show γbar / (2 * M) = (γbar / M) / 2 by ring]
    exact half_lt_self (div_pos hγbar_pos hM_pos)
  obtain ⟨⟨N, pts, hN_pos, hpts_mem, hcover, ⟨θhat, hθhat_mem, -, hθhat_min⟩, hmin_cert⟩, -⟩ :=
    hcert c hc_pos hc_lt
  obtain ⟨hℓ1_zero, horb_dom, hdelta⟩ := hmin_cert θhat hθhat_mem hθhat_min
  have hℓ2_zero := (empiricalLyapunovRisk_eq_zero_iff_empiricalLyapunovRiskL1_eq_zero pts
    (linearStableField d k) γbar (annLyapunovNet c₀ repu2 αbar θhat)).mpr hℓ1_zero
  exact ⟨hf, hV, c₀, M, c, N, pts, θhat, hM_pos, hc_pos, hc_lt,
    (min_le_left _ _).trans_lt (by norm_num), hN_pos, hlip, hpts_mem, hcover, hθhat_mem,
    hθhat_min, hℓ1_zero, hℓ2_zero, horb_dom, hdelta⟩

/-- **Unconditional Non-Degenerate Joint Witness for Repaired Theorem 1**:
for every dimension `d ≥ 2`, instantiating `intended_domain_certification_nonvacuous` at the
explicit concrete parameters `k = 1`, `α = 2`, `αbar = 1`, `δ = 1 / 2`, `ε = 1 / (4 * d)`, and
`γbar = 1 / 2` returns the full `IsLipschitzEquilibriumFieldOn`, `IsTargetLyapunovFor`, and
`IsDeltaAccurateLyapunovOn` certification package with no hypotheses beyond `2 ≤ d`. -/
theorem intended_domain_certification_witness {d : ℕ} (hd : 2 ≤ d) :
    IsLipschitzEquilibriumFieldOn (unitSymmCube d) 1 (linearStableField d 1) ∧
      IsTargetLyapunovFor d 2 2 2 (linearStableField d 1) (normTargetLyapunov d 2) ∧
      ∃ (c₀ : ANNChain d 1) (M c : ℝ) (N : ℕ)
        (pts : Fin N → EuclideanSpace ℝ (Fin d)) (θhat : Fin c₀.paramCount → ℝ),
        0 < M ∧ 0 < c ∧ c < (1 / 2 : ℝ) / M ∧ c < 1 ∧ 0 < N ∧
          (∀ θ ∈ signDefiniteParamSet c₀ (1 / 2),
            ∀ x ∈ puncturedDomain (unitSymmCube d) (1 / 2),
            ∀ y ∈ puncturedDomain (unitSymmCube d) (1 / 2),
              |orbitalDeriv (annLyapunovNet c₀ repu2 1 θ) (linearStableField d 1) y -
                orbitalDeriv (annLyapunovNet c₀ repu2 1 θ) (linearStableField d 1) x| ≤
                  M * ‖y - x‖) ∧
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) (1 / 2)) ∧
          (∀ y ∈ puncturedDomain (unitSymmCube d) (1 / 2),
            ∃ i : Fin N, y ∈ Metric.ball (pts i) (c * ‖pts i‖)) ∧
          θhat ∈ signDefiniteParamSet c₀ (1 / 2) ∧
          (∀ θ ∈ signDefiniteParamSet c₀ (1 / 2),
            empiricalLyapunovRiskL1 pts (linearStableField d 1) (1 / 2)
              (annLyapunovNet c₀ repu2 1 θhat) ≤
            empiricalLyapunovRiskL1 pts (linearStableField d 1) (1 / 2)
              (annLyapunovNet c₀ repu2 1 θ)) ∧
          empiricalLyapunovRiskL1 pts (linearStableField d 1) (1 / 2)
            (annLyapunovNet c₀ repu2 1 θhat) = 0 ∧
          empiricalLyapunovRisk pts (linearStableField d 1) (1 / 2)
            (annLyapunovNet c₀ repu2 1 θhat) = 0 ∧
          (∀ y ∈ puncturedDomain (unitSymmCube d) (1 / 2),
            orbitalDeriv (annLyapunovNet c₀ repu2 1 θhat) (linearStableField d 1) y ≤
              -((1 / 2 : ℝ) - M * c) * (1 / 2)) ∧
          IsDeltaAccurateLyapunovOn (unitSymmCube d) (1 / 2) (linearStableField d 1)
            (annLyapunovNet c₀ repu2 1 θhat) := by
  have hd_pos : 0 < d := by omega
  have hd_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqrt_le : Real.sqrt d ≤ d := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have herr_le : (1 / (4 * (d : ℝ))) * Real.sqrt d * 1 ≤ 1 / 4 := by
    calc (1 / (4 * (d : ℝ))) * Real.sqrt d * 1 ≤ (1 / (4 * (d : ℝ))) * (d : ℝ) * 1 := by gcongr
      _ = 1 / 4 := by field_simp [hd_real.ne']
  have hγbar_le : (1 / 2 : ℝ) ≤ lyapunovDecayRate d ((2 : ℝ) * 1) 1 (1 / (4 * (d : ℝ))) := by
    rw [lyapunovDecayRate_def]; linarith
  simpa only [mul_one] using intended_domain_certification_nonvacuous hd_pos
    (k := 1) (α := 2) (αbar := 1) (δ := 1 / 2) (ε := 1 / (4 * (d : ℝ))) (γbar := 1 / 2)
    zero_lt_one zero_lt_one one_lt_two (by norm_num) (by norm_num)
    (by positivity) (by norm_num) hγbar_le

end JointNonVacuity

end

end Papers.arxiv_2109_13359
