module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siu A. Chin, Durward Cator, "The anatomy of
   Boris type solvers and the Lie operator formalism for deriving large time-step magnetic field
   integrators", arXiv:2109.01901 (v2), https://arxiv.org/abs/2109.01901, DOI:
   https://doi.org/10.1016/j.jcp.2022.111422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01901.ElectromagneticSolvers
public import Papers.arxiv_2109_01901.SecondOrderSolvers

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

Formalizes concrete counterexamples for the Eq. (2.18) omission of $\omega(\mathbf{r})$ in
`ManyborRevisedFinal.tex` (documented in
`README.md#formalization-notes`) and verifies joint non-vacuity of all standing hypotheses on
genuinely non-uniform and constant electromagnetic field configurations.

## Main declarations
- `lieVB_coord_ne_cross3_counterexample`
- `lieVB_iterate_coord_ne_cross3_counterexample`
- `nonuniform_field_hypotheses_nonvacuous`
- `constant_field_hypotheses_nonvacuous`

## Source correspondence
- `ManyborRevisedFinal.tex`, Section 2 (Eq. (2.23) at lines 415–416), Section 4, Section 5,
  Section 6, and Appendix A.

## Formalization Notes
- Eq. (2.18) (`ManyborRevisedFinal.tex`, lines 415–416) writes
  $V_B \mathbf{v} = \mathcal{C}\mathbf{v}$ and $(V_B)^n \mathbf{v} = \mathcal{C}^n \mathbf{v}$,
  omitting the scalar gyrofrequency $\omega(\mathbf{r})$ (and $\omega(\mathbf{r})^n$). Repaired in
  `LieOperator.lean` as `lieVB_coord` and `lieVB_iterate_coord`, and refuted in literal form below.
-/

public section

namespace Papers.arxiv_2109_01901

open scoped EuclideanSpace RealInnerProductSpace

private lemma zHat_norm_one : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]

private lemma cross3_zHat_xHat :
    cross3 (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0] = !₂[0, 1, 0] := by
  ext i; fin_cases i <;> simp [cross3_apply, crossProduct]

section ErrataCounterexamples

/-- Counterexample to the literal Eq. (2.18) identity $V_B \mathbf{v} = \mathcal{C}\mathbf{v}$
(`ManyborRevisedFinal.tex`, lines 415–416): on a unit magnetic axis $\hat{\mathbf{B}}(\mathbf{r}) =
\hat{\mathbf{z}}$, gyrofrequency $\omega(\mathbf{r}) = 2$, and velocity $\mathbf{v} = (1, 0, 0)$,
$(V_B v_1)(\mathbf{r}, \mathbf{v}) = 2 \neq 1 = (\mathcal{C}\mathbf{v})_1$. -/
theorem lieVB_coord_ne_cross3_counterexample :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let r : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    ‖bHat r‖ = 1 ∧
      lieVB ω bHat (fun p ↦ p.2 1) r v = 2 ∧
      cross3 (bHat r) v 1 = 1 ∧
      lieVB ω bHat (fun p ↦ p.2 1) r v ≠ cross3 (bHat r) v 1 := by
  dsimp only
  have hc : cross3 (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0] 1 = 1 := by
    rw [cross3_zHat_xHat]; rfl
  have hvb :
      lieVB (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (fun p ↦ p.2 1) !₂[0, 0, 0] !₂[1, 0, 0] = 2 := by
    rw [lieVB_coord, hc]; norm_num
  refine ⟨zHat_norm_one, hvb, hc, ?_⟩
  rw [hvb, hc]; norm_num

/-- Counterexample to the literal Eq. (2.18) iterated identity
$(V_B)^n \mathbf{v} = \mathcal{C}^n \mathbf{v}$ (`ManyborRevisedFinal.tex`, lines 415–416) at
$n = 2$: on $\hat{\mathbf{B}}(\mathbf{r}) = \hat{\mathbf{z}}$, $\omega(\mathbf{r}) = 2$, and
$\mathbf{v} = (1, 0, 0)$, $((V_B)^2 v_0)(\mathbf{r}, \mathbf{v}) = -4 \neq -1 =
(\mathcal{C}^2 \mathbf{v})_0$. -/
theorem lieVB_iterate_coord_ne_cross3_counterexample :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let r : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    ‖bHat r‖ = 1 ∧
      ((fun (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) p ↦
          lieVB ω bHat W p.1 p.2)^[2] (fun p ↦ p.2 0)) (r, v) = -4 ∧
      ((cross3 (bHat r))^[2] v) 0 = -1 ∧
      ((fun (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) p ↦
          lieVB ω bHat W p.1 p.2)^[2] (fun p ↦ p.2 0)) (r, v) ≠
        ((cross3 (bHat r))^[2] v) 0 := by
  dsimp only
  have hc2 : ((cross3 (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))^[2] !₂[1, 0, 0]) 0 = -1 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, cross3_zHat_xHat]
    simp [cross3_apply, crossProduct]
  have hvb2 : ((fun (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) p ↦
      lieVB (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) W p.1 p.2)^[2] (fun p ↦ p.2 0))
        (!₂[0, 0, 0], !₂[1, 0, 0]) = -4 := by
    rw [lieVB_iterate_coord, hc2]; norm_num
  refine ⟨zHat_norm_one, hvb2, hc2, ?_⟩
  rw [hvb2, hc2]; norm_num

end ErrataCounterexamples

section NonVacuityWitnesses

/-- Joint non-vacuity of the general non-uniform electromagnetic field hypotheses: a spatially
varying smooth gyrofrequency $\omega(\mathbf{r}) = 2 + r_0^2 + r_1^2 > 0$, unit axis
$\hat{\mathbf{B}}(\mathbf{r}) = \hat{\mathbf{z}}$, smooth non-trivial acceleration
$\mathbf{a}(\mathbf{r}) = (r_0, 2 r_1, 1)$, and non-zero small and large time steps satisfy all
regularity, non-vanishing, and step-size conditions simultaneously. -/
theorem nonuniform_field_hypotheses_nonvacuous :
    ∃ (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
      (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) (dt_small dt_large : ℝ),
      (∀ r, ‖bHat r‖ = 1) ∧
      (∀ r, ω r ≠ 0) ∧
      Differentiable ℝ ω ∧
      Differentiable ℝ bHat ∧
      Differentiable ℝ a ∧
      dt_small ≠ 0 ∧
      |ω r₀ * dt_small| ≤ 2 ∧
      2 < ω r₀ * dt_large ∧
      v₀ ≠ 0 ∧
      a r₀ ≠ 0 := by
  let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦ 2 + r 0 ^ 2 + r 1 ^ 2
  let bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
  let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun r ↦ !₂[r 0, 2 * r 1, 1]
  refine ⟨ω, bHat, a, !₂[1, 0, 0], !₂[0, 1, 1], 1 / 2, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact zHat_norm_one
  · intro r
    have h0 : 0 ≤ r 0 ^ 2 := sq_nonneg _
    have h1 : 0 ≤ r 1 ^ 2 := sq_nonneg _
    dsimp only [ω]; linarith
  · have hp0 : Differentiable ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 0) :=
      (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).differentiable
    have hp1 : Differentiable ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 1) :=
      (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).differentiable
    exact ((differentiable_const (2 : ℝ)).add (hp0.pow 2)).add (hp1.pow 2)
  · exact differentiable_const _
  · have ha_eq : a = fun r : EuclideanSpace ℝ (Fin 3) ↦
        (r 0) • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        (2 * r 1) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
      ext r i; fin_cases i <;> simp [a]
    rw [ha_eq]
    have hp0 : Differentiable ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 0) :=
      (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).differentiable
    have hp1 : Differentiable ℝ (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 1) :=
      (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).differentiable
    exact ((hp0.smul (differentiable_const _)).add
      ((hp1.const_smul (2 : ℝ)).smul (differentiable_const _))).add (differentiable_const _)
  · norm_num
  · have hω₀ : ω !₂[1, 0, 0] = 3 := by dsimp [ω]; norm_num
    rw [hω₀]; norm_num
  · have hω₀ : ω !₂[1, 0, 0] = 3 := by dsimp [ω]; norm_num
    rw [hω₀]; norm_num
  · intro hv
    have h1 : (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) 1 = (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      congrArg (fun u ↦ u 1) hv
    simp at h1
  · intro ha
    have h2 : a !₂[1, 0, 0] 2 = (0 : EuclideanSpace ℝ (Fin 3)) 2 :=
      congrArg (fun u ↦ u 2) ha
    simp [a] at h2

/-- Joint non-vacuity of the constant-field theorem hypotheses (`stepEB2B_const_EB_on_orbit`,
`stepC2A_const_gyrocircle`, `stepB2B_const_gyrocircle`, `stepBLF_ne_stepB2B_pos`, and
`stepModM2B_const_exact_orbit`): $\omega = 2 \neq 0$, $\Delta t = 1/2 \neq 0$,
$|\omega\Delta t| = 1 \le 2$, $\cos(\omega\Delta t/2) = \cos(1/2) \neq 0$, and non-zero
$\mathbf{v}_0, \mathbf{a}$. -/
theorem constant_field_hypotheses_nonvacuous :
    ∃ (ω v₀ dt : ℝ) (a r₀ : EuclideanSpace ℝ (Fin 3)),
      ω ≠ 0 ∧ v₀ ≠ 0 ∧ dt ≠ 0 ∧ ω * dt ≠ 0 ∧
      |ω * dt| ≤ 2 ∧ Real.cos (ω * dt / 2) ≠ 0 ∧ a ≠ 0 ∧ r₀ ≠ 0 := by
  refine ⟨2, 3, 1 / 2, !₂[1, -1, 2], !₂[3 / 2, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hcos : 0 < Real.cos (2 * (1 / 2 : ℝ) / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [Real.two_le_pi]
    exact hcos.ne'
  · intro ha
    have h0 : (!₂[1, -1, 2] : EuclideanSpace ℝ (Fin 3)) 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrArg (fun u ↦ u 0) ha
    simp at h0
  · intro hr
    have h0 : (!₂[3 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrArg (fun u ↦ u 0) hr
    simp at h0

end NonVacuityWitnesses

end Papers.arxiv_2109_01901
