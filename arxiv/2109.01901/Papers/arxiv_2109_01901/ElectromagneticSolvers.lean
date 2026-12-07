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

public import Papers.arxiv_2109_01901.ElectromagneticEquivalence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Electromagnetic Boris Solvers `EB1A`, `EB1B`, `EBLF`, and `EB2B`

Formalizes the electromagnetic Boris integrators and exact constant-field trajectory theorem of
Section 6 (Eqs. (6.17)–(6.22)) of Chin and Cator (`arXiv:2109.01901v2`) under
standard Lean axioms:
- Electromagnetic solvers `EB1A`, `EB1B`, `EBLF`, and `EB2B` built from `vEBBoris = vBBoris +
  vFBoris`, and their exact phase-space `MeasurePreserving` and
  `NumericalAnalysis.IsVolumePreservingMap` volume preservation in arbitrary static fields.
- Exact on-orbit trajectory theorem for `EB2B` in constant $\mathbf{E}, \mathbf{B}$ for arbitrary
  $\Delta t \in \mathbb{R}$ and $n \in \mathbb{N}$ (exact parallel motion along $\hat{\mathbf{z}}$
  and exact perpendicular gyrocircle of radius $r_g = \|\tilde{\mathbf{v}}_0^\perp\| / |\omega|$ in
  the $\mathbf{E} \times \mathbf{B}$ drift frame).
- Section 6 benchmark field configurations (Parker–Birdsall Figs. 1 & 4 and He et al. 2015
  supercircle).

## Main declarations
- `vEBGen`, `vEBBoris`, `flowEBBoris`, `stepEB1A`, `stepEB1B`, `stepEBLF`, `stepEB2B`
- `measurePreserving_flowEBBoris`, `measurePreserving_stepEB1A`, `measurePreserving_stepEB1B`,
  `measurePreserving_stepEBLF`, `measurePreserving_stepEB2B`
- `isVolumePreservingMap_flowEBBoris`, `isVolumePreservingMap_stepEB1A`,
  `isVolumePreservingMap_stepEB1B`, `isVolumePreservingMap_stepEBLF`,
  `isVolumePreservingMap_stepEB2B`
- `stepEB2B_const_EB_on_orbit`
- `parkerBirdsall_fig1_exb_params`, `parkerBirdsall_fig4_pol_params`, `he2015Gyrofreq`,
  `he2015Accel`, `he2015_supercircle_params`

## Source correspondence
- `ManyborRevisedFinal.tex`, Section 6, Eqs. (6.17)–(6.22).

## Formalization Notes
- None in this module.
-/

public section

namespace Papers.arxiv_2109_01901

open MeasureTheory
open scoped EuclideanSpace RealInnerProductSpace

/-! ### Electromagnetic Boris Solvers `EB1A`, `EB1B`, `EBLF`, `EB2B` and Exact On-Orbit Theorem -/

section ElectromagneticBorisSolvers

/-- Generalized electromagnetic velocity update with effective angle $\phi$ and Boris electric
impulse $\mathbf{v}_F^B$. -/
@[nolint defsWithUnderscore]
noncomputable def vEBGen (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  rotVec (bHat r) (ϕ (ω r * dt)) v + vFBoris ω bHat a r dt

theorem vEBGen_def :
    vEBGen = fun ϕ ω bHat a r v dt ↦
      rotVec (bHat r) (ϕ (ω r * dt)) v + vFBoris ω bHat a r dt := by
  ext ϕ ω bHat a r v dt i; rw [vEBGen]

@[simp] theorem vEBGen_apply (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vEBGen ϕ ω bHat a r v dt =
      rotVec (bHat r) (ϕ (ω r * dt)) v + vFBoris ω bHat a r dt := by
  rw [vEBGen]

/-- Combined Boris electromagnetic velocity update $\mathbf{v}_B^B + \mathbf{v}_F^B$
(Eqs. (6.20)–(6.21)). -/
@[nolint defsWithUnderscore]
noncomputable def vEBBoris (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vBBoris ω bHat r v dt + vFBoris ω bHat a r dt

theorem vEBBoris_def :
    vEBBoris = fun ω bHat a r v dt ↦ vBBoris ω bHat r v dt + vFBoris ω bHat a r dt := by
  ext ω bHat a r v dt i; rw [vEBBoris]

@[simp] theorem vEBBoris_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vEBBoris ω bHat a r v dt = vBBoris ω bHat r v dt + vFBoris ω bHat a r dt := by
  rw [vEBBoris]

theorem vEBGen_borisAngle : vEBGen borisAngle = vEBBoris := by
  ext ω bHat a r v dt i
  rw [vEBGen_apply, vEBBoris_apply, ← vBGen_def, ← vBBoris_eq_vBGen_borisAngle]

/-- Phase-space Boris electromagnetic velocity flow map $(\mathbf{r}, \mathbf{v}) \mapsto
(\mathbf{r}, \mathbf{v}_B^B + \mathbf{v}_F^B)$. -/
@[nolint defsWithUnderscore]
noncomputable def flowEBBoris (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, vEBBoris ω bHat a z.1 z.2 dt)

theorem flowEBBoris_def :
    flowEBBoris = fun ω bHat a dt z ↦ (z.1, vEBBoris ω bHat a z.1 z.2 dt) := by
  ext ω bHat a dt z <;> rw [flowEBBoris]

@[simp] theorem flowEBBoris_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    flowEBBoris ω bHat a dt (r, v) = (r, vEBBoris ω bHat a r v dt) := by
  rw [flowEBBoris]

/-- First-order velocity-first electromagnetic Boris integrator `EB1A` (Section 6). -/
@[nolint defsWithUnderscore]
noncomputable def stepEB1A (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  flowT dt ∘ flowEBBoris ω bHat a dt

theorem stepEB1A_def :
    stepEB1A = fun ω bHat a dt ↦ flowT dt ∘ flowEBBoris ω bHat a dt := by
  ext ω bHat a dt z <;> rw [stepEB1A]

@[simp] theorem stepEB1A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepEB1A ω bHat a dt (r, v) =
      (r + dt • vEBBoris ω bHat a r v dt, vEBBoris ω bHat a r v dt) := by
  rw [stepEB1A_def]
  dsimp only
  simp only [Function.comp_apply, flowEBBoris_apply, flowT_apply]

/-- First-order position-first electromagnetic Boris integrator `EB1B` (Section 6). -/
@[nolint defsWithUnderscore]
noncomputable def stepEB1B (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  flowEBBoris ω bHat a dt ∘ flowT dt

theorem stepEB1B_def :
    stepEB1B = fun ω bHat a dt ↦ flowEBBoris ω bHat a dt ∘ flowT dt := by
  ext ω bHat a dt z <;> rw [stepEB1B]

@[simp] theorem stepEB1B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepEB1B ω bHat a dt (r, v) =
      (r + dt • v, vEBBoris ω bHat a (r + dt • v) v dt) := by
  rw [stepEB1B_def]
  dsimp only
  simp only [Function.comp_apply, flowT_apply, flowEBBoris_apply]

/-- Staggered leap-frog electromagnetic Boris integrator `EBLF` (Section 6, initialized from
`initMagLF dt`). -/
@[nolint defsWithUnderscore]
noncomputable def stepEBLF (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let r' := z.1 + dt • z.2
  (r', vEBBoris ω bHat a r' z.2 dt)

theorem stepEBLF_def :
    stepEBLF = fun ω bHat a dt z ↦
      let r' := z.1 + dt • z.2
      (r', vEBBoris ω bHat a r' z.2 dt) := by
  ext ω bHat a dt z <;> rw [stepEBLF]

@[simp] theorem stepEBLF_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepEBLF ω bHat a dt (r, v) =
      (r + dt • v, vEBBoris ω bHat a (r + dt • v) v dt) := by
  rw [stepEBLF_def]

theorem stepEBLF_eq_stepEB1B (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    stepEBLF ω bHat a dt = stepEB1B ω bHat a dt := by
  ext ⟨r, v⟩ <;> simp

/-- Second-order symmetric electromagnetic Boris integrator `EB2B` (Eqs. (6.17)–(6.18)). -/
@[nolint defsWithUnderscore]
noncomputable def stepEB2B (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  flowT (dt / 2) ∘ flowEBBoris ω bHat a dt ∘ flowT (dt / 2)

theorem stepEB2B_def :
    stepEB2B = fun ω bHat a dt ↦
      flowT (dt / 2) ∘ flowEBBoris ω bHat a dt ∘ flowT (dt / 2) := by
  ext ω bHat a dt z <;> rw [stepEB2B]

@[simp] theorem stepEB2B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepEB2B ω bHat a dt (r, v) =
      let rHalf := r + (dt / 2) • v
      let v₁ := vEBBoris ω bHat a rHalf v dt
      (rHalf + (dt / 2) • v₁, v₁) := by
  rw [stepEB2B_def]
  dsimp only
  simp only [Function.comp_apply, flowT_apply, flowEBBoris_apply]

private lemma measurable_borisAngle : Measurable borisAngle := by
  rw [borisAngle_def]
  exact measurable_const.mul (Real.continuous_arctan.measurable.comp (measurable_id.div_const 2))

private lemma measurable_vFBoris {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hω : Measurable ω) (hb_meas : Measurable bHat) (ha : Measurable a) (dt : ℝ) :
    Measurable (fun r ↦ vFBoris ω bHat a r dt) := by
  rw [show (fun r ↦ vFBoris ω bHat a r dt) = fun r ↦
      let θ := ω r * dt
      dt • (a r + (((θ / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (a r) +
        ((θ ^ 2 / 4) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (cross3 (bHat r) (a r)))) from
    funext (vFBoris_apply ω bHat a · dt)]
  have hθ : Measurable (fun r ↦ ω r * dt) := hω.mul_const dt
  have hden : Measurable (fun r ↦ 1 + (ω r * dt) ^ 2 / 4) :=
    measurable_const.add ((hθ.pow_const 2).div_const 4)
  have hca : Measurable (fun r ↦ cross3 (bHat r) (a r)) :=
    continuous_cross3.measurable.comp (hb_meas.prodMk ha)
  have hcca : Measurable (fun r ↦ cross3 (bHat r) (cross3 (bHat r) (a r))) :=
    continuous_cross3.measurable.comp (hb_meas.prodMk hca)
  exact (ha.add ((((hθ.div_const 2).div hden).smul hca).add
    ((((hθ.pow_const 2).div_const 4).div hden).smul hcca))).const_smul dt

/-- Exact Lebesgue measure preservation of `flowEBBoris` in arbitrary static fields without any
$\omega(\mathbf{r}) \neq 0$ restriction. -/
theorem measurePreserving_flowEBBoris {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (flowEBBoris ω bHat a dt) volume volume := by
  have hcomp : flowEBBoris ω bHat a dt =
      (fun z ↦ (z.1, z.2 + vFBoris ω bHat a z.1 dt)) ∘ flowVB ω bHat borisAngle dt := by
    ext ⟨r, v⟩
    · simp
    · simp only [Function.comp_apply, flowEBBoris_apply, flowVB_apply, vEBBoris_apply,
        vBBoris_eq_vBGen_borisAngle]
  rw [hcomp]
  exact (measurePreserving_velShift (measurable_vFBoris hω hb_meas ha dt)).comp
    (measurePreserving_flowVB hb hω hb_meas measurable_borisAngle dt)

theorem measurePreserving_stepEB1A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (stepEB1A ω bHat a dt) volume volume := by
  rw [stepEB1A_def]
  exact (measurePreserving_flowT dt).comp (measurePreserving_flowEBBoris hb hω hb_meas ha dt)

theorem measurePreserving_stepEB1B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (stepEB1B ω bHat a dt) volume volume := by
  rw [stepEB1B_def]
  exact (measurePreserving_flowEBBoris hb hω hb_meas ha dt).comp (measurePreserving_flowT dt)

theorem measurePreserving_stepEBLF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (stepEBLF ω bHat a dt) volume volume := by
  rw [stepEBLF_eq_stepEB1B]; exact measurePreserving_stepEB1B hb hω hb_meas ha dt

theorem measurePreserving_stepEB2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (stepEB2B ω bHat a dt) volume volume := by
  rw [stepEB2B_def]
  exact (measurePreserving_flowT (dt / 2)).comp
    ((measurePreserving_flowEBBoris hb hω hb_meas ha dt).comp (measurePreserving_flowT (dt / 2)))

private lemma differentiable_borisAngle : Differentiable ℝ borisAngle := by
  rw [borisAngle_def]
  exact (Real.differentiable_arctan.comp (differentiable_id.div_const 2)).const_mul 2

private lemma differentiable_vFBoris {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    Differentiable ℝ (fun r ↦ vFBoris ω bHat a r dt) := by
  rw [show (fun r ↦ vFBoris ω bHat a r dt) = fun r ↦
      let θ := ω r * dt
      dt • (a r + (((θ / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (a r) +
        ((θ ^ 2 / 4) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (cross3 (bHat r) (a r)))) from
    funext (vFBoris_apply ω bHat a · dt)]
  have hθ : Differentiable ℝ (fun r ↦ ω r * dt) := hω.mul_const dt
  have hθ_2 : Differentiable ℝ (fun r ↦ (ω r * dt) / 2) := by
    simpa [div_eq_mul_inv] using hθ.mul_const ((2 : ℝ)⁻¹)
  have hθ2 : Differentiable ℝ (fun r ↦ (ω r * dt) ^ 2) := hθ.pow 2
  have hθ2_4 : Differentiable ℝ (fun r ↦ (ω r * dt) ^ 2 / 4) := by
    simpa [div_eq_mul_inv] using hθ2.mul_const ((4 : ℝ)⁻¹)
  have hden : Differentiable ℝ (fun r ↦ 1 + (ω r * dt) ^ 2 / 4) :=
    (differentiable_const (1 : ℝ)).add hθ2_4
  have hden_ne : ∀ r, 1 + (ω r * dt) ^ 2 / 4 ≠ 0 := fun _ ↦ by positivity
  have hden_inv : Differentiable ℝ (fun r ↦ (1 + (ω r * dt) ^ 2 / 4)⁻¹) := hden.inv hden_ne
  have hq1_mul : Differentiable ℝ (fun r ↦ ((ω r * dt) / 2) * (1 + (ω r * dt) ^ 2 / 4)⁻¹) :=
    hθ_2.mul hden_inv
  have hq2_mul : Differentiable ℝ (fun r ↦ ((ω r * dt) ^ 2 / 4) * (1 + (ω r * dt) ^ 2 / 4)⁻¹) :=
    hθ2_4.mul hden_inv
  have hq1 : Differentiable ℝ (fun r ↦ (ω r * dt) / 2 / (1 + (ω r * dt) ^ 2 / 4)) := by
    simpa only [div_eq_mul_inv] using hq1_mul
  have hq2 : Differentiable ℝ (fun r ↦ (ω r * dt) ^ 2 / 4 / (1 + (ω r * dt) ^ 2 / 4)) := by
    simpa only [div_eq_mul_inv] using hq2_mul
  have hca : Differentiable ℝ (fun r ↦ cross3 (bHat r) (a r)) :=
    differentiable_cross3.comp (hb_diff.prodMk ha_diff)
  have hcca : Differentiable ℝ (fun r ↦ cross3 (bHat r) (cross3 (bHat r) (a r))) :=
    differentiable_cross3.comp (hb_diff.prodMk hca)
  exact (ha_diff.add ((hq1.smul hca).add (hq2.smul hcca))).const_smul dt

private lemma velShift_lift_vp {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : Differentiable ℝ g) :
    NumericalAnalysis.IsVolumePreservingMap
      (liftToCoords (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (z.1, z.2 + g z.1))) := by
  let g' : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
    (g ((EuclideanSpace.equiv (Fin 3) ℝ).symm x)).ofLp
  have hg' : Differentiable ℝ g' :=
    (EuclideanSpace.equiv (Fin 3) ℝ).differentiable.comp
      (hg.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable)
  have hpart : liftToCoords (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (z.1, z.2 + g z.1)) =
      NumericalAnalysis.partitionedVectorField id (fun x₁ x₂ ↦ x₂ + g' x₁) := by
    ext f (i | i) <;> simp [liftToCoords_def, NumericalAnalysis.partitionedVectorField_inl,
      NumericalAnalysis.partitionedVectorField_inr, g']
  have hv : Differentiable ℝ (fun z : (Fin 3 ⊕ Fin 3) → ℝ ↦
      (fun x₁ x₂ ↦ x₂ + g' x₁) (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    let L1 : ((Fin 3 ⊕ Fin 3) → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)
    let L2 : ((Fin 3 ⊕ Fin 3) → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr i)
    exact L2.differentiable.add (hg'.comp L1.differentiable)
  rw [hpart]
  refine ⟨NumericalAnalysis.differentiable_partitionedVectorField differentiable_id hv, fun y ↦ ?_⟩
  rw [NumericalAnalysis.jacobianMatrix_partitionedVectorField_eq_fromBlocks
    (differentiable_id (y ∘ Sum.inl)) (hv y),
    NumericalAnalysis.jacobianMatrix_id]
  have h2 : NumericalAnalysis.partialJacobian2 (fun x₁ x₂ ↦ x₂ + g' x₁)
      (y ∘ Sum.inl) (y ∘ Sum.inr) = 1 := by
    rw [NumericalAnalysis.partialJacobian2_def]
    have hfd : HasFDerivAt (fun x₂ ↦ x₂ + g' (y ∘ Sum.inl))
        (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (y ∘ Sum.inr) := by
      simpa using (hasFDerivAt_id (y ∘ Sum.inr)).add
        (hasFDerivAt_const (𝕜 := ℝ) (g' (y ∘ Sum.inl)) (y ∘ Sum.inr))
    rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt hfd]
    exact LinearMap.toMatrix'_id
  rw [h2, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for `flowEBBoris` in
arbitrary differentiable static fields (even where $B(\mathbf{r}) = 0$). -/
theorem isVolumePreservingMap_flowEBBoris {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (flowEBBoris ω bHat a dt)) := by
  have hcomp : flowEBBoris ω bHat a dt =
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (z.1, z.2 + vFBoris ω bHat a z.1 dt)) ∘ flowVB ω bHat borisAngle dt := by
    ext ⟨r, v⟩
    · simp
    · simp only [Function.comp_apply, flowEBBoris_apply, flowVB_apply, vEBBoris_apply,
        vBBoris_eq_vBGen_borisAngle]
  rw [hcomp, liftToCoords_comp]
  exact (velShift_lift_vp (differentiable_vFBoris hω hb_diff ha_diff dt)).comp
    (isVolumePreservingMap_flowVB hb hω hb_diff differentiable_borisAngle dt)

theorem isVolumePreservingMap_stepEB1A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (stepEB1A ω bHat a dt)) := by
  rw [stepEB1A_def, liftToCoords_comp]
  exact (isVolumePreservingMap_flowT dt).comp
    (isVolumePreservingMap_flowEBBoris hb hω hb_diff ha_diff dt)

theorem isVolumePreservingMap_stepEB1B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (stepEB1B ω bHat a dt)) := by
  rw [stepEB1B_def, liftToCoords_comp]
  exact (isVolumePreservingMap_flowEBBoris hb hω hb_diff ha_diff dt).comp
    (isVolumePreservingMap_flowT dt)

theorem isVolumePreservingMap_stepEBLF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (stepEBLF ω bHat a dt)) := by
  rw [stepEBLF_eq_stepEB1B]; exact isVolumePreservingMap_stepEB1B hb hω hb_diff ha_diff dt

theorem isVolumePreservingMap_stepEB2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (stepEB2B ω bHat a dt)) := by
  rw [stepEB2B_def, liftToCoords_comp, liftToCoords_comp]
  exact (isVolumePreservingMap_flowT (dt / 2)).comp
    ((isVolumePreservingMap_flowEBBoris hb hω hb_diff ha_diff dt).comp
      (isVolumePreservingMap_flowT (dt / 2)))

/-! #### Exact On-Orbit Trajectory Theorem for `EB2B` in Constant $\mathbf{E}, \mathbf{B}$ -/

private lemma zHat_norm_eq_one : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private lemma vec3_eq {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_vec3_xy (x y : ℝ) :
    ‖(!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 : (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3)) 0 = x := rfl
  have h1 : (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3)) 1 = y := rfl
  have h2 : (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  rw [h0, h1, h2]; simp [Real.norm_eq_abs, sq_abs]

private lemma cross3_zHat_coords (u : EuclideanSpace ℝ (Fin 3)) :
    cross3 !₂[0, 0, 1] u = !₂[-u 1, u 0, 0] := by
  refine vec3_eq ?_ ?_ ?_ <;>
    (simp only [cross3_apply, cross_apply, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail]; ring)

private lemma rotVec_zHat_coords (ψ ux uy uz : ℝ) :
    rotVec (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ψ !₂[ux, uy, uz] =
      !₂[ux * Real.cos ψ - uy * Real.sin ψ, ux * Real.sin ψ + uy * Real.cos ψ, uz] := by
  refine vec3_eq ?_ ?_ ?_ <;>
    (simp only [rotVec_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross3_apply,
      cross_apply, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]; ring)

private lemma stepEB2B_const_z_step {ω : ℝ} (hω : ω ≠ 0) (a r v : EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) :
    let zHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let uD : EuclideanSpace ℝ (Fin 3) := !₂[-a 1 / ω, a 0 / ω, 0]
    let θB := borisAngle (ω * dt)
    let r₁ := (stepEB2B (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) dt (r, v)).1
    let v₁ := (stepEB2B (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) dt (r, v)).2
    let w₀x := v 0 - uD 0
    let w₀y := v 1 - uD 1
    let w₁x := w₀x * Real.cos θB - w₀y * Real.sin θB
    let w₁y := w₀x * Real.sin θB + w₀y * Real.cos θB
    v₁ = !₂[uD 0 + w₁x, uD 1 + w₁y, v 2 + a 2 * dt] ∧
      r₁ = !₂[r 0 + dt * uD 0 + (dt / 2) * (w₀x + w₁x),
        r 1 + dt * uD 1 + (dt / 2) * (w₀y + w₁y),
        r 2 + v 2 * dt + (1 / 2) * a 2 * dt ^ 2] := by
  dsimp only
  set zHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  set uD : EuclideanSpace ℝ (Fin 3) := !₂[-a 1 / ω, a 0 / ω, 0]
  set θB := borisAngle (ω * dt)
  have huD_eq : exbDrift (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) (r + (dt / 2) • v) = uD := by
    rw [exbDrift_apply]; dsimp only [zHat]; rw [cross3_zHat_coords]
    refine vec3_eq ?_ ?_ ?_ <;>
      (dsimp only [uD]
       simp only [PiLp.smul_apply, smul_eq_mul, Function.comp_apply, Fin.succ_zero_eq_one,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
         Matrix.vecTail]; ring)
  have hequiv := boris_three_way_equivalence (ω := fun _ ↦ ω) (bHat := fun _ ↦ zHat)
    (a := fun _ ↦ a) (r := r + (dt / 2) • v) zHat_norm_eq_one hω v dt
  have hv₁_eq : vEBBoris (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) (r + (dt / 2) • v) v dt =
      vBunemanFull θB zHat a uD dt v := by
    rw [vEBBoris_apply, ← hequiv.1, hequiv.2.2, huD_eq]
  have hv_sub : v - uD = !₂[v 0 - uD 0, v 1 - uD 1, v 2] :=
    vec3_eq rfl rfl (by change v 2 - 0 = v 2; ring)
  have hv₁_coords :
      vEBBoris (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) (r + (dt / 2) • v) v dt =
        !₂[uD 0 + ((v 0 - uD 0) * Real.cos θB - (v 1 - uD 1) * Real.sin θB),
          uD 1 + ((v 0 - uD 0) * Real.sin θB + (v 1 - uD 1) * Real.cos θB),
          v 2 + a 2 * dt] := by
    rw [hv₁_eq, vBunemanFull_apply, hv_sub]; dsimp only [zHat]
    rw [rotVec_zHat_coords, parComp_def]
    have hinner : ⟪(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)), a⟫ = a 2 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    rw [hinner]
    refine vec3_eq ?_ ?_ ?_ <;>
      (dsimp only [uD]
       simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply,
         Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.vecHead, Matrix.vecTail]; ring)
  simp only [stepEB2B_apply, hv₁_coords]
  refine ⟨rfl, vec3_eq ?_ ?_ ?_⟩ <;>
    (dsimp only [uD]
     simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply,
       Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       Matrix.vecHead, Matrix.vecTail]; ring)

private lemma boris_step_gyrocenter_invariant {ω : ℝ} (hω : ω ≠ 0) (dt wx wy : ℝ) :
    let θ := ω * dt
    let θB := borisAngle θ
    let wx' := wx * Real.cos θB - wy * Real.sin θB
    let wy' := wx * Real.sin θB + wy * Real.cos θB
    (dt / 2) * (wx + wx') - wy' / ω = -(wy / ω) ∧
      (dt / 2) * (wy + wy') + wx' / ω = wx / ω := by
  dsimp only
  have hpos : 1 + (ω * dt) ^ 2 / 4 ≠ 0 := by positivity
  rw [sin_borisAngle, cos_borisAngle]
  refine ⟨by field_simp [hω, hpos]; ring, by field_simp [hω, hpos]; ring⟩

private lemma stepEB2B_const_z_iterate {ω : ℝ} (hω : ω ≠ 0) (a r₀ v₀ : EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (n : ℕ) :
    let zHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let uD : EuclideanSpace ℝ (Fin 3) := !₂[-a 1 / ω, a 0 / ω, 0]
    let zₙ := (stepEB2B (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) dt)^[n] (r₀, v₀)
    let wx := zₙ.2 0 - uD 0
    let wy := zₙ.2 1 - uD 1
    let w₀x := v₀ 0 - uD 0
    let w₀y := v₀ 1 - uD 1
    zₙ.2 2 = v₀ 2 + a 2 * (n * dt) ∧
      zₙ.1 2 = r₀ 2 + v₀ 2 * (n * dt) + (1 / 2) * a 2 * (n * dt) ^ 2 ∧
      (zₙ.1 0 - (n * dt) * uD 0) - wy / ω = r₀ 0 - w₀y / ω ∧
      (zₙ.1 1 - (n * dt) * uD 1) + wx / ω = r₀ 1 + w₀x / ω ∧
      wx ^ 2 + wy ^ 2 = w₀x ^ 2 + w₀y ^ 2 := by
  dsimp only
  set zHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  set uD : EuclideanSpace ℝ (Fin 3) := !₂[-a 1 / ω, a 0 / ω, 0]
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hvz, hrz, hcx, hcy, hwsq⟩
    set zn := (stepEB2B (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) dt)^[n] (r₀, v₀)
    have hstep := stepEB2B_const_z_step hω a zn.1 zn.2 dt
    dsimp only at hstep
    rw [Function.iterate_succ_apply', hstep.1, hstep.2]
    set θB := borisAngle (ω * dt)
    set wx := zn.2 0 - uD 0
    set wy := zn.2 1 - uD 1
    set wx' := wx * Real.cos θB - wy * Real.sin θB
    set wy' := wx * Real.sin θB + wy * Real.cos θB
    have hinv := boris_step_gyrocenter_invariant hω dt wx wy
    dsimp only at hinv
    have hcast : ((n + 1 : ℕ) : ℝ) * dt = (n : ℝ) * dt + dt := by push_cast; ring
    have hvx : (!₂[uD 0 + wx', uD 1 + wy', zn.2 2 + a 2 * dt] : EuclideanSpace ℝ (Fin 3)) 0 -
        uD 0 = wx' := by change uD 0 + wx' - uD 0 = wx'; ring
    have hvy : (!₂[uD 0 + wx', uD 1 + wy', zn.2 2 + a 2 * dt] : EuclideanSpace ℝ (Fin 3)) 1 -
        uD 1 = wy' := by change uD 1 + wy' - uD 1 = wy'; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change zn.2 2 + a 2 * dt = v₀ 2 + a 2 * (((n + 1 : ℕ) : ℝ) * dt); rw [hvz, hcast]; ring
    · change zn.1 2 + zn.2 2 * dt + 1 / 2 * a 2 * dt ^ 2 =
          r₀ 2 + v₀ 2 * (((n + 1 : ℕ) : ℝ) * dt) + 1 / 2 * a 2 * (((n + 1 : ℕ) : ℝ) * dt) ^ 2
      rw [hrz, hvz, hcast]; ring
    · have hpx : (!₂[zn.1 0 + dt * uD 0 + (dt / 2) * (wx + wx'),
            zn.1 1 + dt * uD 1 + (dt / 2) * (wy + wy'),
            zn.1 2 + zn.2 2 * dt + (1 / 2) * a 2 * dt ^ 2] : EuclideanSpace ℝ (Fin 3)) 0 =
          zn.1 0 + dt * uD 0 + (dt / 2) * (wx + wx') := rfl
      rw [hvy, hpx, hcast]; linarith [hcx, hinv.1]
    · have hpy : (!₂[zn.1 0 + dt * uD 0 + (dt / 2) * (wx + wx'),
            zn.1 1 + dt * uD 1 + (dt / 2) * (wy + wy'),
            zn.1 2 + zn.2 2 * dt + (1 / 2) * a 2 * dt ^ 2] : EuclideanSpace ℝ (Fin 3)) 1 =
          zn.1 1 + dt * uD 1 + (dt / 2) * (wy + wy') := rfl
      rw [hvx, hpy, hcast]; linarith [hcy, hinv.2]
    · rw [hvx, hvy]
      calc wx' ^ 2 + wy' ^ 2 = (wx ^ 2 + wy ^ 2) * (Real.cos θB ^ 2 + Real.sin θB ^ 2) := by
            dsimp [wx', wy']; ring
        _ = wx ^ 2 + wy ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (v₀ 0 - uD 0) ^ 2 + (v₀ 1 - uD 1) ^ 2 := hwsq

/-- **Exact on-orbit theorem for `EB2B` in constant $\mathbf{E}, \mathbf{B}$** (Section 6,
claim 3 and Appendix B): for constant $\mathbf{B} = B\hat{\mathbf{z}}$ ($\omega \neq 0$),
constant acceleration $\mathbf{a}$, $\mathbf{E} \times \mathbf{B}$ drift
$\mathbf{u}_D = (-a_y / \omega, a_x / \omega, 0)$, and arbitrary $\Delta t \in \mathbb{R}$ and
$n \in \mathbb{N}$:
1. Parallel motion along $\hat{\mathbf{z}}$ is exact.
2. In the $\mathbf{E} \times \mathbf{B}$ drift frame $\mathbf{r}_{\mathrm{rel}} = \mathbf{r}_n -
   (n\Delta t)\mathbf{u}_D$, the perpendicular trajectory lies strictly on the exact gyrocircle
   of radius $r_g = \|\tilde{\mathbf{v}}_0^\perp\| / |\omega|$. -/
theorem stepEB2B_const_EB_on_orbit {ω : ℝ} (hω : ω ≠ 0)
    (a r₀ v₀ : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) (n : ℕ) :
    let zHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let uD : EuclideanSpace ℝ (Fin 3) := !₂[-a 1 / ω, a 0 / ω, 0]
    let vTilde₀Perp : EuclideanSpace ℝ (Fin 3) := !₂[v₀ 0 - uD 0, v₀ 1 - uD 1, 0]
    let rg := ‖vTilde₀Perp‖ / |ω|
    let zₙ := (stepEB2B (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) dt)^[n] (r₀, v₀)
    let r_rel := zₙ.1 - (n * dt) • uD
    let r_center := r₀ + (1 / ω) • cross3 zHat (v₀ - uD)
    zₙ.1 2 = r₀ 2 + v₀ 2 * (n * dt) + (1 / 2) * a 2 * (n * dt) ^ 2 ∧
      zₙ.2 2 = v₀ 2 + a 2 * (n * dt) ∧
      ‖perpComp zHat (r_rel - r_center)‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set zHat : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  set uD : EuclideanSpace ℝ (Fin 3) := !₂[-a 1 / ω, a 0 / ω, 0]
  set zₙ := (stepEB2B (fun _ ↦ ω) (fun _ ↦ zHat) (fun _ ↦ a) dt)^[n] (r₀, v₀)
  have hit := stepEB2B_const_z_iterate hω a r₀ v₀ dt n
  dsimp only at hit
  rcases hit with ⟨hvz, hrz, hcx, hcy, hwsq⟩
  refine ⟨hrz, hvz, ?_⟩
  set wx := zₙ.2 0 - uD 0
  set wy := zₙ.2 1 - uD 1
  have hcross_v : cross3 zHat (v₀ - uD) = !₂[-(v₀ 1 - uD 1), v₀ 0 - uD 0, 0] := by
    dsimp only [zHat]; rw [cross3_zHat_coords]; rfl
  have hrc0 : (r₀ + (1 / ω) • cross3 zHat (v₀ - uD)) 0 = r₀ 0 - (v₀ 1 - uD 1) / ω := by
    rw [hcross_v]; change r₀ 0 + (1 / ω) * -(v₀ 1 - uD 1) = r₀ 0 - (v₀ 1 - uD 1) / ω; ring
  have hrc1 : (r₀ + (1 / ω) • cross3 zHat (v₀ - uD)) 1 = r₀ 1 + (v₀ 0 - uD 0) / ω := by
    rw [hcross_v]; change r₀ 1 + (1 / ω) * (v₀ 0 - uD 0) = r₀ 1 + (v₀ 0 - uD 0) / ω; ring
  have hperp_vec : perpComp zHat ((zₙ.1 - (n * dt) • uD) -
      (r₀ + (1 / ω) • cross3 zHat (v₀ - uD))) = !₂[wy / ω, -(wx / ω), 0] := by
    rw [perpComp_def, parComp_def]
    set diff := (zₙ.1 - (n * dt) • uD) - (r₀ + (1 / ω) • cross3 zHat (v₀ - uD))
    refine vec3_eq ?_ ?_ ?_
    · change diff 0 - ⟪zHat, diff⟫ * (0 : ℝ) = wy / ω
      have hd0 : diff 0 = (zₙ.1 0 - (n * dt) * uD 0) -
          (r₀ + (1 / ω) • cross3 zHat (v₀ - uD)) 0 := rfl
      rw [hd0, hrc0]; linarith
    · change diff 1 - ⟪zHat, diff⟫ * (0 : ℝ) = -(wx / ω)
      have hd1 : diff 1 = (zₙ.1 1 - (n * dt) * uD 1) -
          (r₀ + (1 / ω) • cross3 zHat (v₀ - uD)) 1 := rfl
      rw [hd1, hrc1]; linarith
    · change diff 2 - ⟪zHat, diff⟫ * (1 : ℝ) = 0
      have hinner : ⟪zHat, diff⟫ = diff 2 := by
        simp [zHat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      rw [hinner]; ring
  rw [hperp_vec, norm_sq_vec3_xy]
  calc (wy / ω) ^ 2 + (-(wx / ω)) ^ 2
      = (wx ^ 2 + wy ^ 2) / ω ^ 2 := by ring
    _ = ((v₀ 0 - uD 0) ^ 2 + (v₀ 1 - uD 1) ^ 2) / ω ^ 2 := by rw [hwsq]
    _ = (‖!₂[v₀ 0 - uD 0, v₀ 1 - uD 1, 0]‖ / |ω|) ^ 2 := by
        rw [div_pow, sq_abs, norm_sq_vec3_xy]

end ElectromagneticBorisSolvers

/-! ### Section 6 Numerical Benchmark Field Configurations (Lines 1204–1269) -/

section Section6Benchmarks

/-- Parker–Birdsall Fig. 1 $\mathbf{E} \times \mathbf{B}$ drift parameters (lines 1204–1216):
$\omega = 250, a_z = -1, v_{\perp,0} = 0.4, \Delta t = 0.1975$, giving
$v_d = 1/\omega = 0.004$, $r_g = 0.0016$, $\theta = 49.375$, and $r_g \theta = 0.079$. -/
theorem parkerBirdsall_fig1_exb_params :
    let ω : ℝ := 250
    let dt : ℝ := 0.1975
    let vPerp : ℝ := 0.4
    let vd := 1 / ω
    let rg := vPerp / ω
    let θ := ω * dt
    exbDrift (fun _ ↦ ω) (fun _ ↦ !₂[1, 0, 0]) (fun _ ↦ !₂[0, 0, -1]) 0 = !₂[0, vd, 0] ∧
      vd = 0.004 ∧ rg = 0.0016 ∧ θ = 49.375 ∧ rg * θ = 0.079 := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [exbDrift_apply]
  refine vec3_eq ?_ ?_ ?_ <;>
    (simp only [PiLp.smul_apply, smul_eq_mul, cross3_apply, cross_apply, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]; norm_num)

/-- Parker–Birdsall Fig. 4 polarization drift parameters (lines 1230–1241):
$\omega = 100, v_{z,0} = 0.1, \Delta t = 0.5$, giving $r_g = 0.001$, $\theta = 50$,
$r_g \theta = 0.05$, $v_d(t) = 0.02 t$, and cumulative drift $z_{\mathrm{drift}}(t) = 0.01 t^2$. -/
theorem parkerBirdsall_fig4_pol_params (t : ℝ) :
    let ω : ℝ := 100
    let dt : ℝ := 0.5
    let vz₀ : ℝ := 0.1
    let rg := vz₀ / ω
    let θ := ω * dt
    rg = 0.001 ∧ θ = 50 ∧ rg * θ = 0.05 ∧ (2 * t) / ω = 0.02 * t ∧
      (1 / 2 : ℝ) * (0.02 * t) * t = 0.01 * t ^ 2 := by
  dsimp only; refine ⟨by norm_num, by norm_num, by norm_num, by ring, by ring⟩

/-- Radial magnetic gyrofrequency $\omega(\mathbf{r}) = \sqrt{x^2 + y^2}$ for the 2D He et al.
(2015) supercircle benchmark $\mathbf{B}(\mathbf{r}) = r\hat{\mathbf{z}}$ (Eq. (6.22)). -/
@[nolint defsWithUnderscore]
noncomputable def he2015Gyrofreq (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (r 0 ^ 2 + r 1 ^ 2)

theorem he2015Gyrofreq_def :
    he2015Gyrofreq = fun r ↦ Real.sqrt (r 0 ^ 2 + r 1 ^ 2) := by
  ext r; rw [he2015Gyrofreq]

@[simp] theorem he2015Gyrofreq_apply (r : EuclideanSpace ℝ (Fin 3)) :
    he2015Gyrofreq r = Real.sqrt (r 0 ^ 2 + r 1 ^ 2) := by
  rw [he2015Gyrofreq]

/-- Radial electric acceleration $\mathbf{a}(\mathbf{r}) = \frac{10^{-1}}{r^3}(x\hat{\mathbf{x}} +
y\hat{\mathbf{y}})$ for the 2D He et al. (2015) supercircle benchmark (Eq. (6.22)). -/
@[nolint defsWithUnderscore]
noncomputable def he2015Accel (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let rad := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
  ((1 / 10 : ℝ) / rad ^ 3) • !₂[r 0, r 1, 0]

theorem he2015Accel_def :
    he2015Accel = fun r ↦
      let rad := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
      ((1 / 10 : ℝ) / rad ^ 3) • !₂[r 0, r 1, 0] := by
  ext r i; rw [he2015Accel]

@[simp] theorem he2015Accel_apply (r : EuclideanSpace ℝ (Fin 3)) :
    he2015Accel r =
      let rad := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
      ((1 / 10 : ℝ) / rad ^ 3) • !₂[r 0, r 1, 0] := by
  rw [he2015Accel]

/-- He et al. (2015) supercircle initial-state parameters at $\mathbf{r}_0 = (0, -1, 0)$
(Eq. (6.22)): $\omega(\mathbf{r}_0) = 1$, gyroperiod $T = 2\pi / \omega(\mathbf{r}_0) = 2\pi$,
and $\mathbf{a}(\mathbf{r}_0) = (0, -1/10, 0)$. -/
theorem he2015_supercircle_params :
    let r₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, -1, 0]
    he2015Gyrofreq r₀ = 1 ∧
      2 * Real.pi / he2015Gyrofreq r₀ = 2 * Real.pi ∧
      he2015Accel r₀ = !₂[0, -(1 / 10), 0] := by
  dsimp only
  have hrad : Real.sqrt (((!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      ((!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) 1) ^ 2) = 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [he2015Gyrofreq_apply, hrad]
  · rw [he2015Gyrofreq_apply, hrad, div_one]
  · rw [he2015Accel_apply]; dsimp only; rw [hrad]
    refine vec3_eq ?_ ?_ ?_ <;> (simp only [PiLp.smul_apply, smul_eq_mul]; norm_num)

end Section6Benchmarks

end Papers.arxiv_2109_01901
