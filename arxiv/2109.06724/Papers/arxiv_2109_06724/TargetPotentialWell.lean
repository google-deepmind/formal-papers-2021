module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Guadalupe Romero, Bowen Yi, "Immersion
   and invariance orbital stabilization of underactuated mechanical systems with collocated
   pre-feedback", arXiv:2109.06724 (v2), https://arxiv.org/abs/2109.06724. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2109_06724.Defs

/-!
# Target Hamiltonian Energy Conservation and Potential-Well Turning Points

This module establishes the coordinate calculus utilities for `StateVec n`, energy conservation
and coercive bounds for the 1-DOF conservative mechanical target system `\eqref{tsys}`
(`ξ̇₁ = ξ₂`, `ξ̇₂ = ρ(ξ₁) + β(ξ₁) ξ₂²`) with Hamiltonian `\eqref{Hxi}`, and potential-well
monotonicity and turning-point geometry on `[a_min, b_min]` for Romero and Yi
(`arXiv:2109.06724v2`).

## Main declarations

- `statePt2`, `reflect2`: coordinate constructors and velocity-reflection involution on
  `StateVec 2`.
- `hasDerivWithinAt_stateVec_iff`, `hasDerivAt_stateVec_iff`, `tendsto_stateVec_iff`,
  `norm_stateVec2_le`, `norm_stateVec4_le`: componentwise calculus and norm bounds for `StateVec`.
- `conservativeTargetVF`, `contDiffOn_conservativeTargetVF`: target vector field `\eqref{tsys}`
  and its `C¹` regularity.
- `targetHamiltonianVal`, `conservative_1dof_energy_shifted_bounds`,
  `conservative_1dof_energy_const_within`, `conservative_1dof_energy_const`: energy conservation
  and velocity bounds.
- `potential_well_strictAnti_strictMono`, `potential_well_turning_points`: strict monotonicity and
  turning-point pairs `x_L < ξ₁* < x_R` for any energy level `c ∈ (U(ξ₁*), min U(a) U(b))`.

## Source correspondence

- Section 3, Assumption **A3**, proof of Proposition 2 (`\label{pro2}`, lines
  572–626), equations `\eqref{tsys}`, `\eqref{Hxi}`, and `\eqref{tsyst_H}` of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology

section StateVecHelpers

/-- Coordinate constructor `(u₀, u₁) ↦ (u₀, u₁)ᵀ` in `StateVec 2`. -/
noncomputable def statePt2 (u₀ u₁ : ℝ) : StateVec 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i =>
    match i with
    | 0 => u₀
    | 1 => u₁

@[simp]
theorem statePt2_apply_0 (u₀ u₁ : ℝ) : statePt2 u₀ u₁ 0 = u₀ := by rfl

@[simp]
theorem statePt2_apply_1 (u₀ u₁ : ℝ) : statePt2 u₀ u₁ 1 = u₁ := by rfl

/-- Velocity-reversal map `(ξ₁, ξ₂) ↦ (ξ₁, -ξ₂)` on `StateVec 2`. -/
noncomputable def reflect2 (ξ : StateVec 2) : StateVec 2 :=
  statePt2 (ξ 0) (-ξ 1)

@[simp]
theorem reflect2_apply_0 (ξ : StateVec 2) : reflect2 ξ 0 = ξ 0 := by rfl

@[simp]
theorem reflect2_apply_1 (ξ : StateVec 2) : reflect2 ξ 1 = -ξ 1 := by rfl

theorem reflect2_self_eq (x : ℝ) : reflect2 (statePt2 x 0) = statePt2 x 0 := by
  ext i
  fin_cases i <;> simp

/-- Coordinatewise characterization of `HasDerivWithinAt` for `ℝ → StateVec n`. -/
theorem hasDerivWithinAt_stateVec_iff {n : ℕ} {f : ℝ → StateVec n} {v : StateVec n}
    {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f v S t ↔
      ∀ i : Fin n, HasDerivWithinAt (fun s => f s i) (v i) S t := by
  constructor
  · intro hf i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hf
  · intro h
    have hpi : HasDerivWithinAt (fun s i => f s i) (fun i => v i) S t :=
      hasDerivWithinAt_pi.mpr h
    have hcomp := ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] StateVec n)
      |>.hasFDerivAt.comp_hasDerivWithinAt t hpi
    convert hcomp using 1 <;>
      [ (ext s i; simp [EuclideanSpace.equiv]); (ext i; simp [EuclideanSpace.equiv]) ]

/-- Coordinatewise characterization of `HasDerivAt` for `ℝ → StateVec n`. -/
theorem hasDerivAt_stateVec_iff {n : ℕ} {f : ℝ → StateVec n} {v : StateVec n} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i : Fin n, HasDerivAt (fun s => f s i) (v i) t := by
  simp only [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_stateVec_iff

/-- Coordinatewise characterization of `Tendsto` for `StateVec n`. -/
theorem tendsto_stateVec_iff {α : Type*} {n : ℕ} {f : α → StateVec n} {L : Filter α}
    {x₀ : StateVec n} :
    Tendsto f L (𝓝 x₀) ↔ ∀ i : Fin n, Tendsto (fun t => f t i) L (𝓝 (x₀ i)) := by
  constructor
  · intro h i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto x₀ |>.comp h
  · intro h
    have hpi : Tendsto (fun t i => f t i) L (𝓝 (fun i => x₀ i)) := tendsto_pi_nhds.mpr h
    have hcomp := ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] StateVec n)
      |>.continuous.tendsto (fun i => x₀ i) |>.comp hpi
    convert hcomp using 1
    · ext t i
      simp [EuclideanSpace.equiv]
    · ext i
      simp [EuclideanSpace.equiv]

/-- Euclidean `ℓ²`-to-`ℓ¹` norm bound on `StateVec 2`: `‖ξ‖ ≤ |ξ 0| + |ξ 1|`. -/
theorem norm_stateVec2_le (ξ : StateVec 2) : ‖ξ‖ ≤ |ξ 0| + |ξ 1| := by
  have hsq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hle : ‖ξ‖ ^ 2 ≤ (|ξ 0| + |ξ 1|) ^ 2 := by
    rw [hsq]
    nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), sq_abs (ξ 0), sq_abs (ξ 1)]
  have h1 := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1

/-- Euclidean `ℓ²`-to-`ℓ¹` norm bound on `StateVec 4`. -/
theorem norm_stateVec4_le (x : StateVec 4) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| + |x 3| := by
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  have hle : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2| + |x 3|) ^ 2 := by
    rw [hsq, ← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2), ← sq_abs (x 3)]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
  have h1 := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1

end StateVecHelpers

section TargetEnergy

/-- Conservative 1-DOF mechanical target vector field `α(ξ) = (ξ₂, ρ(ξ₁) + β(ξ₁) ξ₂²)`
(`\eqref{tsys}`). -/
noncomputable def conservativeTargetVF (rho beta : ℝ → ℝ) (ξ : StateVec 2) : StateVec 2 :=
  statePt2 (ξ 1) (rho (ξ 0) + beta (ξ 0) * (ξ 1) ^ 2)

@[simp]
theorem conservativeTargetVF_apply_0 (rho beta : ℝ → ℝ) (ξ : StateVec 2) :
    conservativeTargetVF rho beta ξ 0 = ξ 1 := by rfl

@[simp]
theorem conservativeTargetVF_apply_1 (rho beta : ℝ → ℝ) (ξ : StateVec 2) :
    conservativeTargetVF rho beta ξ 1 = rho (ξ 0) + beta (ξ 0) * (ξ 1) ^ 2 := by rfl

/-- Time-reversal invariance of `conservativeTargetVF`: if `γ` satisfies `γ̇ = α(γ)` at `c - t`,
then `s ↦ reflect2 (γ (c - s))` satisfies `α(reflect2 (γ (c - t)))` at `t`. -/
theorem hasDerivAt_reflect2_rev {rho beta : ℝ → ℝ} {γ : ℝ → StateVec 2} {c t : ℝ}
    (hγ : HasDerivAt γ (conservativeTargetVF rho beta (γ (c - t))) (c - t)) :
    HasDerivAt (fun s => reflect2 (γ (c - s)))
      (conservativeTargetVF rho beta (reflect2 (γ (c - t)))) t := by
  rw [hasDerivAt_stateVec_iff] at hγ ⊢
  have hlin : HasDerivAt (fun s => c - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub c
  intro i
  fin_cases i
  · change HasDerivAt (fun s => reflect2 (γ (c - s)) 0)
      (conservativeTargetVF rho beta (reflect2 (γ (c - t))) 0) t
    have hc0 := (hγ 0).comp t hlin
    simp only [reflect2_apply_0, conservativeTargetVF_apply_0, reflect2_apply_1]
    have heq : (fun s => γ (c - s) 0) = (fun s => γ s 0) ∘ HSub.hSub c := rfl
    rw [heq]
    convert hc0 using 1
    rw [conservativeTargetVF_apply_0]
    ring
  · change HasDerivAt (fun s => reflect2 (γ (c - s)) 1)
      (conservativeTargetVF rho beta (reflect2 (γ (c - t))) 1) t
    have hc1 := ((hγ 1).comp t hlin).fun_neg
    simp only [reflect2_apply_1, conservativeTargetVF_apply_1, reflect2_apply_0]
    have heq : (fun s => -(γ (c - s) 1)) = (fun i => -((fun s => γ s 1) ∘ HSub.hSub c) i) := rfl
    rw [heq]
    convert hc1 using 1
    rw [conservativeTargetVF_apply_1]
    ring

/-- `C¹` regularity of `conservativeTargetVF` on the open cylinder `{ξ : StateVec 2 | ξ 0 ∈ dom}`
whenever `rho` and `beta` are `C¹` on `dom`. -/
theorem contDiffOn_conservativeTargetVF {dom : Set ℝ} {rho beta : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 rho dom) (hβ : ContDiffOn ℝ 1 beta dom) :
    ContDiffOn ℝ 1 (conservativeTargetVF rho beta) {ξ : StateVec 2 | ξ 0 ∈ dom} := by
  let U : Set (StateVec 2) := {ξ | ξ 0 ∈ dom}
  have hp0 : ContDiffOn ℝ 1 (fun ξ : StateVec 2 => ξ 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ 1 (fun ξ : StateVec 2 => ξ 1) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hmap : Set.MapsTo (fun ξ : StateVec 2 => ξ 0) U dom := fun _ h => h
  have hcomp0 : ContDiffOn ℝ 1 (fun ξ : StateVec 2 => rho (ξ 0)) U := hρ.comp hp0 hmap
  have hcomp1 : ContDiffOn ℝ 1 (fun ξ : StateVec 2 => beta (ξ 0)) U := hβ.comp hp0 hmap
  have hc1 : ContDiffOn ℝ 1 (fun ξ : StateVec 2 => rho (ξ 0) + beta (ξ 0) * (ξ 1) ^ 2) U :=
    hcomp0.add (hcomp1.mul (hp1.pow 2))
  have hpi : ContDiffOn ℝ 1
      (fun ξ : StateVec 2 => fun i : Fin 2 => conservativeTargetVF rho beta ξ i) U := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · simpa using hp1
    · simpa using hc1
  have heq : conservativeTargetVF rho beta =
      (fun ξ : StateVec 2 =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => conservativeTargetVF rho beta ξ i)) := by
    ext ξ i
    rfl
  rw [heq]
  have hcle : ContDiff ℝ 1 ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] StateVec 2) :=
    ContinuousLinearMap.contDiff _
  exact hcle.comp_contDiffOn hpi

/-- Target Hamiltonian value `ℋ(ξ₁, ξ₂) = ½ m(ξ₁) ξ₂² + U(ξ₁)` (`\eqref{Hxi}`). -/
noncomputable def targetHamiltonianVal (m U : ℝ → ℝ) (ξ₁ ξ₂ : ℝ) : ℝ :=
  (1 / 2) * m ξ₁ * ξ₂ ^ 2 + U ξ₁

theorem targetHamiltonianVal_def (m U : ℝ → ℝ) (ξ₁ ξ₂ : ℝ) :
    targetHamiltonianVal m U ξ₁ ξ₂ = (1 / 2) * m ξ₁ * ξ₂ ^ 2 + U ξ₁ := by rfl

/-- Coercive velocity bounds on shifted energy `ℋ(ξ₁, ξ₂) - U(ξ₁*)`: if `0 < m_min ≤ m(ξ₁)` and
`U(ξ₁*) ≤ U(ξ₁)`, then `ℋ - U(ξ₁*) ≥ 0`, `ξ₂² ≤ (2 / m_min)(ℋ - U(ξ₁*))`, and
`|ξ₂| ≤ √(2 / m_min) √(ℋ - U(ξ₁*))`. -/
theorem conservative_1dof_energy_shifted_bounds {m U : ℝ → ℝ} {m_min ξ₁_star ξ₁ ξ₂ : ℝ}
    (hm_min_pos : 0 < m_min) (hm_le : m_min ≤ m ξ₁) (hU_le : U ξ₁_star ≤ U ξ₁) :
    0 ≤ targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star ∧
      ξ₂ ^ 2 ≤ (2 / m_min) * (targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star) ∧
      |ξ₂| ≤ Real.sqrt (2 / m_min) *
        Real.sqrt (targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star) := by
  have hm_pos : 0 < m ξ₁ := lt_of_lt_of_le hm_min_pos hm_le
  have hkin : 0 ≤ (1 / 2) * m ξ₁ * ξ₂ ^ 2 := by positivity
  have hHs : 0 ≤ targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star := by
    rw [targetHamiltonianVal_def]
    linarith
  have hsq : ξ₂ ^ 2 ≤ (2 / m_min) * (targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star) := by
    have h1 : (1 / 2) * m_min * ξ₂ ^ 2 ≤ (1 / 2) * m ξ₁ * ξ₂ ^ 2 := by
      nlinarith [sq_nonneg ξ₂]
    have h2 : (1 / 2) * m_min * ξ₂ ^ 2 ≤ targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star := by
      rw [targetHamiltonianVal_def]
      linarith
    have h3 : m_min * ξ₂ ^ 2 ≤ 2 * (targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star) := by linarith
    calc
      ξ₂ ^ 2 = (m_min * ξ₂ ^ 2) / m_min := by field_simp [hm_min_pos.ne']
      _ ≤ (2 * (targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star)) / m_min :=
          div_le_div_of_nonneg_right h3 hm_min_pos.le
      _ = (2 / m_min) * (targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star) := by ring
  have hsqrt :
      |ξ₂| ≤ Real.sqrt (2 / m_min) * Real.sqrt (targetHamiltonianVal m U ξ₁ ξ₂ - U ξ₁_star) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at h1
    exact h1
  exact ⟨hHs, hsq, hsqrt⟩

/-- Within-set derivative `HasDerivWithinAt (ℋ ∘ ξ) 0 S t` along any solution segment of
`\eqref{tsys}`. -/
theorem conservative_1dof_energy_const_within {m U rho beta : ℝ → ℝ}
    {ξ : ℝ → StateVec 2} {S : Set ℝ} {t : ℝ}
    (hm_deriv : HasDerivAt m (-2 * beta (ξ t 0) * m (ξ t 0)) (ξ t 0))
    (hU_deriv : HasDerivAt U (-rho (ξ t 0) * m (ξ t 0)) (ξ t 0))
    (hξ0 : HasDerivWithinAt (fun s => ξ s 0) (ξ t 1) S t)
    (hξ1 : HasDerivWithinAt (fun s => ξ s 1)
      (rho (ξ t 0) + beta (ξ t 0) * (ξ t 1) ^ 2) S t) :
    HasDerivWithinAt (fun s => targetHamiltonianVal m U (ξ s 0) (ξ s 1)) 0 S t := by
  have hm_t : HasDerivWithinAt (fun s => m (ξ s 0))
      ((-2 * beta (ξ t 0) * m (ξ t 0)) * ξ t 1) S t :=
    hm_deriv.comp_hasDerivWithinAt t hξ0
  have hU_t : HasDerivWithinAt (fun s => U (ξ s 0))
      ((-rho (ξ t 0) * m (ξ t 0)) * ξ t 1) S t :=
    hU_deriv.comp_hasDerivWithinAt t hξ0
  have hsq : HasDerivWithinAt (fun s => (ξ s 1) ^ 2)
      ((rho (ξ t 0) + beta (ξ t 0) * (ξ t 1) ^ 2) * ξ t 1 +
        ξ t 1 * (rho (ξ t 0) + beta (ξ t 0) * (ξ t 1) ^ 2)) S t := by
    simpa [sq] using hξ1.fun_mul hξ1
  have hkin : HasDerivWithinAt (fun s => (1 / 2) * m (ξ s 0) * (ξ s 1) ^ 2)
      ((1 / 2) * (((-2 * beta (ξ t 0) * m (ξ t 0)) * ξ t 1) * (ξ t 1) ^ 2 +
        m (ξ t 0) * ((rho (ξ t 0) + beta (ξ t 0) * (ξ t 1) ^ 2) * ξ t 1 +
          ξ t 1 * (rho (ξ t 0) + beta (ξ t 0) * (ξ t 1) ^ 2)))) S t := by
    convert (hm_t.fun_mul hsq).const_mul (1 / 2) using 1
    ext s; ring
  convert hkin.fun_add hU_t using 1
  · ext s; exact (targetHamiltonianVal_def m U (ξ s 0) (ξ s 1)).symm
  · ring

/-- Full-derivative energy conservation `HasDerivAt (ℋ ∘ ξ) 0 t` along `\eqref{tsys}`. -/
theorem conservative_1dof_energy_const {m U rho beta : ℝ → ℝ}
    {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hm_deriv : HasDerivAt m (-2 * beta (ξ₁ t) * m (ξ₁ t)) (ξ₁ t))
    (hU_deriv : HasDerivAt U (-rho (ξ₁ t) * m (ξ₁ t)) (ξ₁ t))
    (hξ₁ : HasDerivAt ξ₁ (ξ₂ t) t)
    (hξ₂ : HasDerivAt ξ₂ (rho (ξ₁ t) + beta (ξ₁ t) * (ξ₂ t) ^ 2) t) :
    HasDerivAt (fun s => targetHamiltonianVal m U (ξ₁ s) (ξ₂ s)) 0 t := by
  let ξ : ℝ → StateVec 2 := fun s => statePt2 (ξ₁ s) (ξ₂ s)
  have h0 : HasDerivWithinAt (fun s => ξ s 0) (ξ t 1) Set.univ t :=
    hξ₁.hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun s => ξ s 1) (rho (ξ t 0) + beta (ξ t 0) * (ξ t 1) ^ 2)
      Set.univ t :=
    hξ₂.hasDerivWithinAt
  simpa [ξ, hasDerivWithinAt_univ] using
    conservative_1dof_energy_const_within (ξ := ξ) (S := Set.univ) hm_deriv hU_deriv h0 h1

end TargetEnergy

section PotentialWellGeometry

/-- On a well `[a_min, b_min] ⊆ dom` around `ξ₁*`, `U` is strictly decreasing on `[a_min, ξ₁*]`
and strictly increasing on `[ξ₁*, b_min]`, giving `U(ξ₁*) < min (U(a_min)) (U(b_min))`. -/
theorem potential_well_strictAnti_strictMono {dom : Set ℝ} {m U rho : ℝ → ℝ}
    {a_min ξ₁_star b_min : ℝ}
    (hIcc : Set.Icc a_min b_min ⊆ dom) (ha_lt : a_min < ξ₁_star) (hb_lt : ξ₁_star < b_min)
    (hU_deriv : ∀ x ∈ dom, HasDerivAt U (-rho x * m x) x)
    (hU_neg : ∀ x ∈ Set.Ioo a_min ξ₁_star, -rho x * m x < 0)
    (hU_pos : ∀ x ∈ Set.Ioo ξ₁_star b_min, 0 < -rho x * m x) :
    StrictAntiOn U (Set.Icc a_min ξ₁_star) ∧
      StrictMonoOn U (Set.Icc ξ₁_star b_min) ∧
      U ξ₁_star < min (U a_min) (U b_min) := by
  have hU_cont : ContinuousOn U (Set.Icc a_min b_min) := fun x hx =>
    (hU_deriv x (hIcc hx)).continuousAt.continuousWithinAt
  have hL_cont : ContinuousOn U (Set.Icc a_min ξ₁_star) :=
    hU_cont.mono (Set.Icc_subset_Icc_right hb_lt.le)
  have hR_cont : ContinuousOn U (Set.Icc ξ₁_star b_min) :=
    hU_cont.mono (Set.Icc_subset_Icc_left ha_lt.le)
  have hL_anti : StrictAntiOn U (Set.Icc a_min ξ₁_star) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => -rho x * m x)
      (convex_Icc a_min ξ₁_star) hL_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hU_deriv x (hIcc ⟨hx.1.le, hx.2.le.trans hb_lt.le⟩)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hU_neg x hx
  have hR_mono : StrictMonoOn U (Set.Icc ξ₁_star b_min) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => -rho x * m x)
      (convex_Icc ξ₁_star b_min) hR_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hU_deriv x (hIcc ⟨ha_lt.le.trans hx.1.le, hx.2.le⟩)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hU_pos x hx
  have hUa : U ξ₁_star < U a_min :=
    hL_anti ⟨le_rfl, ha_lt.le⟩ ⟨ha_lt.le, le_rfl⟩ ha_lt
  have hUb : U ξ₁_star < U b_min :=
    hR_mono ⟨le_rfl, hb_lt.le⟩ ⟨hb_lt.le, le_rfl⟩ hb_lt
  exact ⟨hL_anti, hR_mono, lt_min hUa hUb⟩

/-- Existence and exact well-confinement of turning points `x_L < ξ₁* < x_R` for any level
`c ∈ (U(ξ₁*), min (U(a_min)) (U(b_min)))`. -/
theorem potential_well_turning_points {dom : Set ℝ} {m U rho : ℝ → ℝ}
    {a_min ξ₁_star b_min c : ℝ}
    (hIcc : Set.Icc a_min b_min ⊆ dom) (ha_lt : a_min < ξ₁_star) (hb_lt : ξ₁_star < b_min)
    (hU_deriv : ∀ x ∈ dom, HasDerivAt U (-rho x * m x) x)
    (hU_neg : ∀ x ∈ Set.Ioo a_min ξ₁_star, -rho x * m x < 0)
    (hU_pos : ∀ x ∈ Set.Ioo ξ₁_star b_min, 0 < -rho x * m x)
    (hc : c ∈ Set.Ioo (U ξ₁_star) (min (U a_min) (U b_min))) :
    ∃ x_L x_R : ℝ,
      x_L ∈ Set.Ioo a_min ξ₁_star ∧
      x_R ∈ Set.Ioo ξ₁_star b_min ∧
      U x_L = c ∧ U x_R = c ∧
      (∀ x ∈ Set.Ioo x_L x_R, U x < c) ∧
      (∀ x ∈ Set.Icc a_min b_min, U x ≤ c → x ∈ Set.Icc x_L x_R) ∧
      (∀ x ∈ Set.Icc x_L x_R, U ξ₁_star ≤ U x) := by
  obtain ⟨hL_anti, hR_mono, _⟩ :=
    potential_well_strictAnti_strictMono hIcc ha_lt hb_lt hU_deriv hU_neg hU_pos
  have hU_cont : ContinuousOn U (Set.Icc a_min b_min) := fun x hx =>
    (hU_deriv x (hIcc hx)).continuousAt.continuousWithinAt
  have hL_cont : ContinuousOn U (Set.Icc a_min ξ₁_star) :=
    hU_cont.mono (Set.Icc_subset_Icc_right hb_lt.le)
  have hR_cont : ContinuousOn U (Set.Icc ξ₁_star b_min) :=
    hU_cont.mono (Set.Icc_subset_Icc_left ha_lt.le)
  obtain ⟨x_L, hxL_mem, hxL_eq⟩ :=
    intermediate_value_Ioo' ha_lt.le hL_cont ⟨hc.1, lt_of_lt_of_le hc.2 (min_le_left _ _)⟩
  obtain ⟨x_R, hxR_mem, hxR_eq⟩ :=
    intermediate_value_Ioo hb_lt.le hR_cont ⟨hc.1, lt_of_lt_of_le hc.2 (min_le_right _ _)⟩
  refine ⟨x_L, x_R, hxL_mem, hxR_mem, hxL_eq, hxR_eq, ?_, ?_, ?_⟩
  · intro x hx
    rcases le_or_gt x ξ₁_star with hx_le | hx_gt
    · have h1 := hL_anti ⟨hxL_mem.1.le, hxL_mem.2.le⟩ ⟨hxL_mem.1.le.trans hx.1.le, hx_le⟩ hx.1
      rwa [hxL_eq] at h1
    · have h1 := hR_mono ⟨hx_gt.le, hx.2.le.trans hxR_mem.2.le⟩ ⟨hxR_mem.1.le, hxR_mem.2.le⟩ hx.2
      rwa [hxR_eq] at h1
  · intro x hx hUx
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 := hL_anti ⟨hx.1, hlt.le.trans hxL_mem.2.le⟩ ⟨hxL_mem.1.le, hxL_mem.2.le⟩ hlt
      rw [hxL_eq] at h1
      linarith
    · by_contra hgt
      push Not at hgt
      have h1 := hR_mono ⟨hxR_mem.1.le, hxR_mem.2.le⟩ ⟨hxR_mem.1.le.trans hgt.le, hx.2⟩ hgt
      rw [hxR_eq] at h1
      linarith
  · intro x hx
    rcases le_or_gt x ξ₁_star with hx_le | hx_gt
    · rcases eq_or_lt_of_le hx_le with rfl | hlt
      · exact le_rfl
      · exact (hL_anti ⟨hxL_mem.1.le.trans hx.1, hx_le⟩ ⟨ha_lt.le, le_rfl⟩ hlt).le
    · exact (hR_mono ⟨le_rfl, hb_lt.le⟩ ⟨hx_gt.le, hx.2.trans hxR_mem.2.le⟩ hx_gt).le

end PotentialWellGeometry

end Papers.arxiv_2109_06724
