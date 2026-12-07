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

public import Papers.arxiv_2109_01901.FirstOrderSolvers

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Magnetic Boris-Type Solvers, BLF vs. B2B, and Exact Solvers

Formalizes Sections 4–5 and Appendix A (Eqs. (4.1)–(4.8),
(5.1)–(5.6), and (A.1)–(A.4)) of Chin and Cator (`arXiv:2109.01901v2`) under standard Lean axioms:
- Second-order symmetric Strang-split magnetic integrators (Section 4, Eqs. (4.1)–(4.3)):
  - Velocity-centered (`2A`): `stepMag2A`, `stepM2A`, `stepC2A`, `stepB2A` using half-angle
    velocity rotations `flowVBHalf` with angle $\phi(\omega(\mathbf{r})\Delta t)/2$.
  - Position-centered (`2B`): `stepMag2B`, `stepM2B`, `stepB2B`, `stepC2B`.
- Exact time-reversibility (`stepMag2A_neg_dt_comp`, `stepMag2B_neg_dt_comp`), exact kinetic energy
  conservation (`stepMag2A_norm_snd`, `stepMag2B_norm_snd`), and exact phase-space volume
  preservation (`MeasurePreserving` and `NumericalAnalysis.IsVolumePreservingMap`) in general
  magnetic fields.
- Exact constant-magnetic-field gyrocircle invariants for all $n \in \mathbb{N}$ across all six
  second-order solvers (Eqs. (4.4)–(4.8)), proving that `C2A` (for $|\theta| \le 2$) and `B2B`
  (for all $\Delta t \in \mathbb{R}$) lie strictly on the exact origin-centered gyrocircle of
  radius $r_g$, while `B2A` and `C2B` exhibit off-center gyrocircle errors.
- Large-$\Delta t$ diameter-bouncing limit for `B2B` ($\theta_B(\theta) \to \pi$,
  $\cos\theta_B(\theta) \to -1$, $\sin\theta_B(\theta) \to 0$, and 1-step antipodal bounce as
  $\Delta t \to +\infty$) and concrete $\Delta t = \pi/4$ four-step upright square orbits for `M2A`
  and `M2B` (Fig. `mb2`).
- Section 5 proof that leap-frog Boris (`BLF`) and symmetric Boris (`B2B`) are distinct algorithms
  (Eqs. (5.1)–(5.6), Fig. `blfcomp`): operator telescope in general magnetic fields and the
  constant-field mid-chord Pythagorean relation $\|M\|^2 = \|P\|^2 - \|Q - P\|^2/4 = r_g^2$.
- Appendix A modified second-order solvers `stepModM2A` and `stepModM2B` with coefficients
  $g(\theta) = 1 - \frac{\sin(\theta/2)}{\theta/2}$ and
  $h(\theta) = 1 - \frac{\tan(\theta/2)}{\theta/2}$ (Eqs. (A.1)–(A.4)), proving exact cyclotron
  trajectories for all $n \in \mathbb{N}$ and decoupling back to `C2A` and `B2B`.

## Main declarations
- `flowVBHalf`, `stepMag2A`, `stepM2A`, `stepC2A`, `stepB2A`
- `stepMag2B`, `stepM2B`, `stepB2B`, `stepC2B`
- `stepMag2A_neg_dt_comp`, `stepMag2B_neg_dt_comp`, `stepMag2A_norm_snd`, `stepMag2B_norm_snd`
- `measurePreserving_stepMag2A`, `measurePreserving_stepMag2B`,
  `isVolumePreservingMap_stepMag2A`, `isVolumePreservingMap_stepMag2B`
- `stepMag2A_const_z_gyrocircle`, `stepMag2B_const_z_gyrocircle`,
  `stepM2A_const_gyrocircle`, `stepC2A_const_gyrocircle`, `stepB2A_const_gyrocircle`,
  `stepM2B_const_gyrocircle`, `stepB2B_const_gyrocircle`, `stepC2B_const_gyrocircle`
- `tendsto_borisAngle_atTop`, `tendsto_stepB2B_const_one_step_atTop`,
  `stepM2A_four_step_square`, `stepM2B_four_step_square`
- `stepMag2B_iterate_eq_flowT_stepMagLF`, `stepB2B_iterate_eq_flowT_stepBLF`,
  `stepBLF_stepB2B_midchord_pythagoras`, `stepBLF_ne_stepB2B_pos`
- `modCoeffG`, `modCoeffH`, `stepModMag2A`, `stepModMag2B`, `stepModM2A`, `stepModM2B`,
  `stepModM2A_const_exact_orbit`, `stepModM2B_const_exact_orbit`,
  `stepModM2A_asinAngle_eq_stepC2A`, `stepModM2B_borisAngle_eq_stepB2B`

## Source correspondence
- `ManyborRevisedFinal.tex`, Section 4 (Eqs. (4.1)–(4.8)), Section 5 (Eqs. (5.1)–(5.6)),
  and Appendix A (Eqs. (A.1)–(A.4)).

## Formalization Notes
- None in this module.
-/

public section

namespace Papers.arxiv_2109_01901

open Filter MeasureTheory
open scoped EuclideanSpace RealInnerProductSpace Topology

/-! ### Second-Order Strang-Split Magnetic Integrators (Section 4, Eqs. (4.1)–(4.3)) -/

section SecondOrderIntegrators

/-- Half-angle magnetic velocity rotation $(\mathbf{r}, \mathbf{v}) \mapsto
(\mathbf{r}, R(\hat{\mathbf{B}}(\mathbf{r}), \phi(\omega(\mathbf{r})\Delta t)/2)[\mathbf{v}])$
used in `2A` Strang-split integrators (Eqs. (4.1)–(4.2)). -/
@[nolint defsWithUnderscore]
noncomputable def flowVBHalf (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, rotVec (bHat z.1) (ϕ (ω z.1 * dt) / 2) z.2)

theorem flowVBHalf_def (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowVBHalf ω bHat ϕ dt z = (z.1, rotVec (bHat z.1) (ϕ (ω z.1 * dt) / 2) z.2) := by
  rw [flowVBHalf]

@[simp] theorem flowVBHalf_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    flowVBHalf ω bHat ϕ dt (r, v) = (r, rotVec (bHat r) (ϕ (ω r * dt) / 2) v) := by
  rw [flowVBHalf_def]

theorem flowVBHalf_eq_flowVB (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (dt : ℝ) :
    flowVBHalf ω bHat ϕ dt = flowVB ω bHat (fun θ ↦ ϕ θ / 2) dt := by
  ext ⟨r, v⟩ <;> simp [flowVBHalf_apply, flowVB_apply, vBGen_def]

/-- Generalized symmetric velocity-centered second-order magnetic integrator
$\mathcal{T}_{2A}^\phi = \exp(\frac{\Delta t}{2}V_B^\phi)\exp(\Delta t T)
\exp(\frac{\Delta t}{2}V_B^\phi)$ (Eqs. (4.1)–(4.2)). -/
@[nolint defsWithUnderscore]
noncomputable def stepMag2A (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  flowVBHalf ω bHat ϕ dt ∘ flowT dt ∘ flowVBHalf ω bHat ϕ dt

theorem stepMag2A_def (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    stepMag2A ϕ ω bHat dt = flowVBHalf ω bHat ϕ dt ∘ flowT dt ∘ flowVBHalf ω bHat ϕ dt := by
  rw [stepMag2A]

@[simp] theorem stepMag2A_apply (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepMag2A ϕ ω bHat dt (r, v) =
      (r + dt • rotVec (bHat r) (ϕ (ω r * dt) / 2) v,
       rotVec (bHat (r + dt • rotVec (bHat r) (ϕ (ω r * dt) / 2) v))
         (ϕ (ω (r + dt • rotVec (bHat r) (ϕ (ω r * dt) / 2) v) * dt) / 2)
         (rotVec (bHat r) (ϕ (ω r * dt) / 2) v)) := by
  rw [stepMag2A_def, Function.comp_apply, Function.comp_apply,
    flowVBHalf_apply, flowT_apply, flowVBHalf_apply]

/-- Second-order exact-angle velocity-centered magnetic integrator M2A (Eq. (4.2)). -/
@[nolint defsWithUnderscore]
noncomputable def stepM2A :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  stepMag2A id

theorem stepM2A_def : stepM2A = stepMag2A id := by rw [stepM2A]

@[simp] theorem stepM2A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepM2A ω bHat dt (r, v) =
      (r + dt • rotVec (bHat r) ((ω r * dt) / 2) v,
       rotVec (bHat (r + dt • rotVec (bHat r) ((ω r * dt) / 2) v))
         ((ω (r + dt • rotVec (bHat r) ((ω r * dt) / 2) v) * dt) / 2)
         (rotVec (bHat r) ((ω r * dt) / 2) v)) := by
  simp only [stepM2A_def, stepMag2A_apply, id_eq]

/-- Second-order arcsine velocity-centered Boris integrator C2A (Eqs. (4.2), (4.5)). -/
@[nolint defsWithUnderscore]
noncomputable def stepC2A :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  stepMag2A asinAngle

theorem stepC2A_def : stepC2A = stepMag2A asinAngle := by rw [stepC2A]

@[simp] theorem stepC2A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepC2A ω bHat dt (r, v) = stepMag2A asinAngle ω bHat dt (r, v) := by
  rw [stepC2A_def]

/-- Second-order tangent-angle velocity-centered integrator B2A (Section 4). -/
@[nolint defsWithUnderscore]
noncomputable def stepB2A :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  stepMag2A borisAngle

theorem stepB2A_def : stepB2A = stepMag2A borisAngle := by rw [stepB2A]

@[simp] theorem stepB2A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepB2A ω bHat dt (r, v) = stepMag2A borisAngle ω bHat dt (r, v) := by
  rw [stepB2A_def]

/-- Generalized symmetric position-centered second-order magnetic integrator
$\mathcal{T}_{2B}^\phi = \exp(\frac{\Delta t}{2}T)\exp(\Delta t V_B^\phi)
\exp(\frac{\Delta t}{2}T)$ (Eqs. (4.1), (4.3)). -/
@[nolint defsWithUnderscore]
noncomputable def stepMag2B (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  flowT (dt / 2) ∘ flowVB ω bHat ϕ dt ∘ flowT (dt / 2)

theorem stepMag2B_def (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    stepMag2B ϕ ω bHat dt = flowT (dt / 2) ∘ flowVB ω bHat ϕ dt ∘ flowT (dt / 2) := by
  rw [stepMag2B]

@[simp] theorem stepMag2B_apply (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepMag2B ϕ ω bHat dt (r, v) =
      (r + (dt / 2) • v + (dt / 2) • vBGen ω bHat ϕ (r + (dt / 2) • v) v dt,
       vBGen ω bHat ϕ (r + (dt / 2) • v) v dt) := by
  rw [stepMag2B_def, Function.comp_apply, Function.comp_apply,
    flowT_apply, flowVB_apply, flowT_apply]

/-- Second-order exact-angle position-centered magnetic integrator M2B (Eq. (4.3)). -/
@[nolint defsWithUnderscore]
noncomputable def stepM2B :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  stepMag2B id

theorem stepM2B_def : stepM2B = stepMag2B id := by rw [stepM2B]

@[simp] theorem stepM2B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepM2B ω bHat dt (r, v) =
      (r + (dt / 2) • v + (dt / 2) • vB ω bHat (r + (dt / 2) • v) v dt,
       vB ω bHat (r + (dt / 2) • v) v dt) := by
  rw [stepM2B_def, stepMag2B_apply, vBGen_id]

/-- Symmetric second-order Boris integrator B2B (Eqs. (4.3), (4.7)). -/
@[nolint defsWithUnderscore]
noncomputable def stepB2B :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  stepMag2B borisAngle

theorem stepB2B_def : stepB2B = stepMag2B borisAngle := by rw [stepB2B]

@[simp] theorem stepB2B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepB2B ω bHat dt (r, v) = stepMag2B borisAngle ω bHat dt (r, v) := by
  rw [stepB2B_def]

/-- Second-order arcsine position-centered integrator C2B (Section 4). -/
@[nolint defsWithUnderscore]
noncomputable def stepC2B :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  stepMag2B asinAngle

theorem stepC2B_def : stepC2B = stepMag2B asinAngle := by rw [stepC2B]

@[simp] theorem stepC2B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepC2B ω bHat dt (r, v) = stepMag2B asinAngle ω bHat dt (r, v) := by
  rw [stepC2B_def]

/-! #### Time-Reversibility, Energy Conservation, and Volume Preservation -/

private lemma borisAngle_odd (θ : ℝ) : borisAngle (-θ) = -borisAngle θ := by
  rw [borisAngle_apply, borisAngle_apply, neg_div, Real.arctan_neg, mul_neg]

private lemma asinAngle_odd (θ : ℝ) : asinAngle (-θ) = -asinAngle θ := by
  rw [asinAngle_apply, asinAngle_apply, neg_div, Real.arcsin_neg, mul_neg]

private lemma flowVBHalf_neg_dt_flowVBHalf {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hϕ : ∀ θ, ϕ (-θ) = -ϕ θ) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowVBHalf ω bHat ϕ (-dt) (flowVBHalf ω bHat ϕ dt z) = z := by
  rcases z with ⟨r, v⟩
  simp only [flowVBHalf_apply]
  have hθ : ϕ (ω r * (-dt)) / 2 = -(ϕ (ω r * dt) / 2) := by
    rw [mul_neg, hϕ, neg_div]
  rw [hθ, rotVec_rotVec (hb r), neg_add_cancel, rotVec_zero_angle]

private lemma flowVB_neg_dt_flowVB {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hϕ : ∀ θ, ϕ (-θ) = -ϕ θ) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowVB ω bHat ϕ (-dt) (flowVB ω bHat ϕ dt z) = z := by
  rcases z with ⟨r, v⟩
  simp only [flowVB_apply, vBGen_def]
  have hθ : ϕ (ω r * (-dt)) = -ϕ (ω r * dt) := by rw [mul_neg, hϕ]
  rw [hθ, rotVec_rotVec (hb r), neg_add_cancel, rotVec_zero_angle]

/-- Exact time-reversibility $\mathcal{T}_{2A}^\phi(-\Delta t) \circ \mathcal{T}_{2A}^\phi(\Delta t)
= \mathrm{id}$ for any odd angle map $\phi$ and unit field $\hat{\mathbf{B}}$ (Eq. (4.1)). -/
theorem stepMag2A_neg_dt_comp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hϕ : ∀ θ, ϕ (-θ) = -ϕ θ) (dt : ℝ) :
    stepMag2A ϕ ω bHat (-dt) ∘ stepMag2A ϕ ω bHat dt = id := by
  funext z
  simp only [Function.comp_apply, id_eq, stepMag2A_def]
  rw [flowVBHalf_neg_dt_flowVBHalf hb hϕ dt, flowT_neg_flowT dt,
    flowVBHalf_neg_dt_flowVBHalf hb hϕ dt]

/-- Exact time-reversibility $\mathcal{T}_{2B}^\phi(-\Delta t) \circ \mathcal{T}_{2B}^\phi(\Delta t)
= \mathrm{id}$ for any odd angle map $\phi$ and unit field $\hat{\mathbf{B}}$ (Eq. (4.1)). -/
theorem stepMag2B_neg_dt_comp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hϕ : ∀ θ, ϕ (-θ) = -ϕ θ) (dt : ℝ) :
    stepMag2B ϕ ω bHat (-dt) ∘ stepMag2B ϕ ω bHat dt = id := by
  funext z
  simp only [Function.comp_apply, id_eq, stepMag2B_def, neg_div]
  rw [flowT_neg_flowT (dt / 2), flowVB_neg_dt_flowVB hb hϕ dt, flowT_neg_flowT (dt / 2)]

/-- Time-reversibility of `M2A` in general magnetic fields. -/
theorem stepM2A_neg_dt_comp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) :
    stepM2A ω bHat (-dt) ∘ stepM2A ω bHat dt = id := by
  rw [stepM2A_def]; exact stepMag2A_neg_dt_comp (ϕ := id) hb (fun _ ↦ rfl) dt

/-- Time-reversibility of `C2A` in general magnetic fields. -/
theorem stepC2A_neg_dt_comp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) :
    stepC2A ω bHat (-dt) ∘ stepC2A ω bHat dt = id := by
  rw [stepC2A_def]; exact stepMag2A_neg_dt_comp (ϕ := asinAngle) hb asinAngle_odd dt

/-- Time-reversibility of `B2A` in general magnetic fields. -/
theorem stepB2A_neg_dt_comp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) :
    stepB2A ω bHat (-dt) ∘ stepB2A ω bHat dt = id := by
  rw [stepB2A_def]; exact stepMag2A_neg_dt_comp (ϕ := borisAngle) hb borisAngle_odd dt

/-- Time-reversibility of `M2B` in general magnetic fields. -/
theorem stepM2B_neg_dt_comp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) :
    stepM2B ω bHat (-dt) ∘ stepM2B ω bHat dt = id := by
  rw [stepM2B_def]; exact stepMag2B_neg_dt_comp (ϕ := id) hb (fun _ ↦ rfl) dt

/-- Time-reversibility of `C2B` in general magnetic fields. -/
theorem stepC2B_neg_dt_comp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) :
    stepC2B ω bHat (-dt) ∘ stepC2B ω bHat dt = id := by
  rw [stepC2B_def]; exact stepMag2B_neg_dt_comp (ϕ := asinAngle) hb asinAngle_odd dt

/-- Time-reversibility of `B2B` in general magnetic fields. -/
theorem stepB2B_neg_dt_comp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) :
    stepB2B ω bHat (-dt) ∘ stepB2B ω bHat dt = id := by
  rw [stepB2B_def]; exact stepMag2B_neg_dt_comp (ϕ := borisAngle) hb borisAngle_odd dt

/-- Exact speed / kinetic energy conservation for `stepMag2A` in general magnetic fields. -/
theorem stepMag2A_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (ϕ : ℝ → ℝ) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(stepMag2A ϕ ω bHat dt z).2‖ = ‖z.2‖ := by
  rcases z with ⟨r, v⟩
  simp only [stepMag2A_apply, norm_rotVec (hb _)]

/-- Exact speed / kinetic energy conservation for `stepMag2B` in general magnetic fields. -/
theorem stepMag2B_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (ϕ : ℝ → ℝ) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(stepMag2B ϕ ω bHat dt z).2‖ = ‖z.2‖ := by
  rcases z with ⟨r, v⟩
  simp only [stepMag2B_apply, norm_vBGen hb]

/-- Exact speed conservation for `M2A` in general magnetic fields. -/
theorem stepM2A_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hb : ∀ r, ‖bHat r‖ = 1)
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(stepM2A ω bHat dt z).2‖ = ‖z.2‖ := stepMag2A_norm_snd hb id dt z

/-- Exact speed conservation for `C2A` in general magnetic fields. -/
theorem stepC2A_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hb : ∀ r, ‖bHat r‖ = 1)
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(stepC2A ω bHat dt z).2‖ = ‖z.2‖ := stepMag2A_norm_snd hb asinAngle dt z

/-- Exact speed conservation for `B2A` in general magnetic fields. -/
theorem stepB2A_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hb : ∀ r, ‖bHat r‖ = 1)
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(stepB2A ω bHat dt z).2‖ = ‖z.2‖ := stepMag2A_norm_snd hb borisAngle dt z

/-- Exact speed conservation for `M2B` in general magnetic fields. -/
theorem stepM2B_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hb : ∀ r, ‖bHat r‖ = 1)
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(stepM2B ω bHat dt z).2‖ = ‖z.2‖ := stepMag2B_norm_snd hb id dt z

/-- Exact speed conservation for `C2B` in general magnetic fields. -/
theorem stepC2B_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hb : ∀ r, ‖bHat r‖ = 1)
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(stepC2B ω bHat dt z).2‖ = ‖z.2‖ := stepMag2B_norm_snd hb asinAngle dt z

/-- Exact speed conservation for `B2B` in general magnetic fields. -/
theorem stepB2B_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hb : ∀ r, ‖bHat r‖ = 1)
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(stepB2B ω bHat dt z).2‖ = ‖z.2‖ := stepMag2B_norm_snd hb borisAngle dt z

private lemma measurable_borisAngle : Measurable borisAngle := by
  rw [borisAngle_def]
  exact measurable_const.mul (Real.continuous_arctan.measurable.comp (measurable_id.div_const 2))

private lemma measurable_asinAngle : Measurable asinAngle := by
  rw [asinAngle_def]
  exact measurable_const.mul (Real.continuous_arcsin.measurable.comp (measurable_id.div_const 2))

/-- Exact phase-space Lebesgue measure preservation for `flowVBHalf`. -/
theorem measurePreserving_flowVBHalf {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (hϕ : Measurable ϕ) (dt : ℝ) :
    MeasurePreserving (flowVBHalf ω bHat ϕ dt) volume volume := by
  rw [flowVBHalf_eq_flowVB]
  exact measurePreserving_flowVB hb hω hb_meas (hϕ.div_const 2) dt

/-- Exact phase-space Lebesgue measure preservation for `stepMag2A` in general magnetic fields. -/
theorem measurePreserving_stepMag2A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (hϕ : Measurable ϕ) (dt : ℝ) :
    MeasurePreserving (stepMag2A ϕ ω bHat dt) volume volume := by
  rw [stepMag2A_def]
  exact (measurePreserving_flowVBHalf hb hω hb_meas hϕ dt).comp
    ((measurePreserving_flowT dt).comp (measurePreserving_flowVBHalf hb hω hb_meas hϕ dt))

/-- Exact phase-space Lebesgue measure preservation for `stepMag2B` in general magnetic fields. -/
theorem measurePreserving_stepMag2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (hϕ : Measurable ϕ) (dt : ℝ) :
    MeasurePreserving (stepMag2B ϕ ω bHat dt) volume volume := by
  rw [stepMag2B_def]
  exact (measurePreserving_flowT (dt / 2)).comp
    ((measurePreserving_flowVB hb hω hb_meas hϕ dt).comp (measurePreserving_flowT (dt / 2)))

/-- Exact phase-space Lebesgue measure preservation for `M2A`. -/
theorem measurePreserving_stepM2A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepM2A ω bHat dt) volume volume := by
  rw [stepM2A_def]; exact measurePreserving_stepMag2A hb hω hb_meas measurable_id dt

/-- Exact phase-space Lebesgue measure preservation for `C2A`. -/
theorem measurePreserving_stepC2A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepC2A ω bHat dt) volume volume := by
  rw [stepC2A_def]; exact measurePreserving_stepMag2A hb hω hb_meas measurable_asinAngle dt

/-- Exact phase-space Lebesgue measure preservation for `B2A`. -/
theorem measurePreserving_stepB2A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepB2A ω bHat dt) volume volume := by
  rw [stepB2A_def]; exact measurePreserving_stepMag2A hb hω hb_meas measurable_borisAngle dt

/-- Exact phase-space Lebesgue measure preservation for `M2B`. -/
theorem measurePreserving_stepM2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepM2B ω bHat dt) volume volume := by
  rw [stepM2B_def]; exact measurePreserving_stepMag2B hb hω hb_meas measurable_id dt

/-- Exact phase-space Lebesgue measure preservation for `C2B`. -/
theorem measurePreserving_stepC2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepC2B ω bHat dt) volume volume := by
  rw [stepC2B_def]; exact measurePreserving_stepMag2B hb hω hb_meas measurable_asinAngle dt

/-- Exact phase-space Lebesgue measure preservation for `B2B`. -/
theorem measurePreserving_stepB2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepB2B ω bHat dt) volume volume := by
  rw [stepB2B_def]; exact measurePreserving_stepMag2B hb hω hb_meas measurable_borisAngle dt

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for `flowVBHalf`. -/
theorem isVolumePreservingMap_flowVBHalf {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (hϕ : Differentiable ℝ ϕ) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (flowVBHalf ω bHat ϕ dt)) := by
  rw [flowVBHalf_eq_flowVB]
  exact isVolumePreservingMap_flowVB hb hω hb_diff (hϕ.div_const 2) dt

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for `stepMag2A`. -/
theorem isVolumePreservingMap_stepMag2A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (hϕ : Differentiable ℝ ϕ) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (stepMag2A ϕ ω bHat dt)) := by
  rw [stepMag2A_def, liftToCoords_comp, liftToCoords_comp]
  exact (isVolumePreservingMap_flowVBHalf hb hω hb_diff hϕ dt).comp
    ((isVolumePreservingMap_flowT dt).comp (isVolumePreservingMap_flowVBHalf hb hω hb_diff hϕ dt))

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for `stepMag2B`. -/
theorem isVolumePreservingMap_stepMag2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (hϕ : Differentiable ℝ ϕ) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (stepMag2B ϕ ω bHat dt)) := by
  rw [stepMag2B_def, liftToCoords_comp, liftToCoords_comp]
  exact (isVolumePreservingMap_flowT (dt / 2)).comp
    ((isVolumePreservingMap_flowVB hb hω hb_diff hϕ dt).comp
      (isVolumePreservingMap_flowT (dt / 2)))

end SecondOrderIntegrators

/-! ### Constant-Field Gyrocircle Theorems, Large-$\Delta t$ Limit, and Square Orbits -/

section ConstantFieldSecondOrder

private lemma rotVec_zHat (ψ ux uy uz : ℝ) :
    rotVec (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ψ !₂[ux, uy, uz] =
      !₂[ux * Real.cos ψ - uy * Real.sin ψ, ux * Real.sin ψ + uy * Real.cos ψ, uz] := by
  ext i
  fin_cases i <;> simp [rotVec_def, cross3_apply, cross_apply] <;> ring

private lemma rotVec_zHat_vel (v₀ a b : ℝ) :
    rotVec (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) b !₂[-v₀ * Real.sin a, v₀ * Real.cos a, 0] =
      !₂[-v₀ * Real.sin (a + b), v₀ * Real.cos (a + b), 0] := by
  rw [rotVec_zHat, Real.sin_add, Real.cos_add]
  ext i; fin_cases i <;> simp <;> ring

private lemma norm_sq_vec3 (x y : ℝ) :
    ‖(!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_sub_zero_center (x : ℝ) :
    ‖(!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ ^ 2 = x ^ 2 := by
  have hsub : (!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0] = !₂[x, 0, 0] := by
    ext i; fin_cases i <;> simp
  rw [hsub, norm_sq_vec3]; ring

private lemma norm_sq_circle_point (xc Rg φ : ℝ) :
    ‖(!₂[xc + Rg * Real.cos φ, Rg * Real.sin φ, 0] : EuclideanSpace ℝ (Fin 3)) -
      !₂[xc, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  have hsub : (!₂[xc + Rg * Real.cos φ, Rg * Real.sin φ, 0] : EuclideanSpace ℝ (Fin 3)) -
      !₂[xc, 0, 0] = !₂[Rg * Real.cos φ, Rg * Real.sin φ, 0] := by
    ext i; fin_cases i <;> simp
  rw [hsub, norm_sq_vec3]
  calc (Rg * Real.cos φ) ^ 2 + (Rg * Real.sin φ) ^ 2
      = Rg ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = Rg ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma boris_params_simplify {rg θ : ℝ} (hθ : θ ≠ 0) :
    Real.sin (borisAngle θ / 2) ≠ 0 ∧
      rg * (1 - (θ / 2) / Real.tan (borisAngle θ / 2)) = 0 ∧
      rg * ((θ / 2) / Real.sin (borisAngle θ / 2)) = rg * Real.sqrt (1 + θ ^ 2 / 4) := by
  have hpos : 0 < 1 + θ ^ 2 / 4 := by positivity
  have hsqrt : Real.sqrt (1 + θ ^ 2 / 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hhalf : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
  have hsin : Real.sin (borisAngle θ / 2) ≠ 0 := by
    rw [sin_half_borisAngle]; exact div_ne_zero hhalf hsqrt
  refine ⟨hsin, ?_, ?_⟩
  · rw [tan_half_borisAngle, div_self hhalf, sub_self, mul_zero]
  · rw [sin_half_borisAngle]; field_simp [hhalf, hsqrt]

private lemma asin_params_simplify {rg θ : ℝ} (hθ_le : |θ| ≤ 2) (hθ : θ ≠ 0) :
    Real.sin (asinAngle θ / 2) ≠ 0 ∧
      rg * (1 - (θ / 2) / Real.tan (asinAngle θ / 2)) =
        rg * (1 - Real.sqrt (1 - θ ^ 2 / 4)) ∧
      rg * ((θ / 2) / Real.sin (asinAngle θ / 2)) = rg := by
  have hhh : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
  have hsin : Real.sin (asinAngle θ / 2) ≠ 0 := by rw [sin_half_asinAngle hθ_le]; exact hhh
  refine ⟨hsin, ?_, ?_⟩
  · rw [Real.tan_eq_sin_div_cos, sin_half_asinAngle hθ_le, cos_half_asinAngle]
    have hdiv : (θ / 2) / ((θ / 2) / Real.sqrt (1 - θ ^ 2 / 4)) =
        Real.sqrt (1 - θ ^ 2 / 4) := by field_simp [hhh]
    rw [hdiv]
  · rw [sin_half_asinAngle hθ_le, div_self hhh, mul_one]

private lemma stepMag2A_zero_dt_iterate (ϕ : ℝ → ℝ) (ω : ℝ)
    (bHat r₀ v₀ : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ((stepMag2A ϕ (fun _ ↦ ω) (fun _ ↦ bHat) 0)^[n] (r₀, v₀)).1 = r₀ := by
  have hgen : ∀ k : ℕ, ∀ v : EuclideanSpace ℝ (Fin 3),
      ((stepMag2A ϕ (fun _ ↦ ω) (fun _ ↦ bHat) 0)^[k] (r₀, v)).1 = r₀ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro v; rw [Function.iterate_succ_apply, stepMag2A_apply, zero_smul, add_zero]; exact ih _
  exact hgen n v₀

private lemma stepMag2B_zero_dt_iterate (ϕ : ℝ → ℝ) (ω : ℝ)
    (bHat r₀ v₀ : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ((stepMag2B ϕ (fun _ ↦ ω) (fun _ ↦ bHat) 0)^[n] (r₀, v₀)).1 = r₀ := by
  have hgen : ∀ k : ℕ, ∀ v : EuclideanSpace ℝ (Fin 3),
      ((stepMag2B ϕ (fun _ ↦ ω) (fun _ ↦ bHat) 0)^[k] (r₀, v)).1 = r₀ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro v
      simp only [Function.iterate_succ_apply, stepMag2B_apply, zero_div, zero_smul, add_zero]
      exact ih _
  exact hgen n v₀

private lemma stepMag2A_const_z_iterate (ϕ : ℝ → ℝ) (ω rg dt : ℝ)
    (hsin : Real.sin (ϕ (ω * dt) / 2) ≠ 0) (n : ℕ) :
    let α := ϕ (ω * dt)
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.sin (α / 2))
    let Rg := rg * ((θ / 2) / Real.sin (α / 2))
    (stepMag2A ϕ (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, ω * rg, 0]) =
      (!₂[xc + Rg * Real.cos (n * α), Rg * Real.sin (n * α), 0],
       !₂[-(ω * rg) * Real.sin (n * α), (ω * rg) * Real.cos (n * α), 0]) := by
  dsimp only
  set α := ϕ (ω * dt)
  set θ := ω * dt
  set xc := rg * (1 - (θ / 2) / Real.sin (α / 2))
  set Rg := rg * ((θ / 2) / Real.sin (α / 2))
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero]
    rw [show xc + Rg = rg by dsimp [xc, Rg]; ring]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, stepMag2A_apply, rotVec_zHat_vel, rotVec_zHat_vel]
    have ha_succ : ((n + 1 : ℕ) : ℝ) * α = n * α + α := by push_cast; ring
    have ha_sum : n * α + α / 2 + α / 2 = ((n + 1 : ℕ) : ℝ) * α := by rw [ha_succ]; ring
    rw [ha_sum]
    have hpx : xc + Rg * Real.cos (n * α) + dt * (-(ω * rg) * Real.sin (n * α + α / 2)) =
        xc + Rg * Real.cos (((n + 1 : ℕ) : ℝ) * α) := by
      rw [ha_succ, Real.cos_add, Real.sin_add, show α = 2 * (α / 2) by ring,
        Real.cos_two_mul, Real.sin_two_mul]
      dsimp [Rg, θ]; field_simp [hsin]; ring_nf; rw [Real.sin_sq]; ring
    have hpy : Rg * Real.sin (n * α) + dt * (ω * rg * Real.cos (n * α + α / 2)) =
        Rg * Real.sin (((n + 1 : ℕ) : ℝ) * α) := by
      rw [ha_succ, Real.sin_add, Real.cos_add, show α = 2 * (α / 2) by ring,
        Real.cos_two_mul, Real.sin_two_mul]
      dsimp [Rg, θ]; field_simp [hsin]; ring_nf; rw [Real.sin_sq]; ring
    refine Prod.ext ?_ rfl
    ext i; fin_cases i
    · exact hpx
    · exact hpy
    · simp

private lemma stepMag2B_const_z_iterate (ϕ : ℝ → ℝ) (ω rg dt : ℝ)
    (hsin : Real.sin (ϕ (ω * dt) / 2) ≠ 0) (n : ℕ) :
    let α := ϕ (ω * dt)
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.tan (α / 2))
    let Rg := rg * ((θ / 2) / Real.tan (α / 2))
    (stepMag2B ϕ (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, ω * rg, 0]) =
      (!₂[xc + Rg * Real.cos (n * α), Rg * Real.sin (n * α), 0],
       !₂[-(ω * rg) * Real.sin (n * α), (ω * rg) * Real.cos (n * α), 0]) := by
  dsimp only
  set α := ϕ (ω * dt)
  set θ := ω * dt
  set xc := rg * (1 - (θ / 2) / Real.tan (α / 2))
  set Rg := rg * ((θ / 2) / Real.tan (α / 2))
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero]
    rw [show xc + Rg = rg by dsimp [xc, Rg]; ring]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, stepMag2B_apply, vBGen_def, rotVec_zHat_vel]
    have ha_succ : ((n + 1 : ℕ) : ℝ) * α = n * α + α := by push_cast; ring
    rw [ha_succ]
    have hpx : xc + Rg * Real.cos (n * α) + dt / 2 * (-(ω * rg) * Real.sin (n * α)) +
        dt / 2 * (-(ω * rg) * Real.sin (n * α + α)) =
        xc + Rg * Real.cos (((n + 1 : ℕ) : ℝ) * α) := by
      rw [ha_succ, Real.cos_add, Real.sin_add, show α = 2 * (α / 2) by ring,
        Real.cos_two_mul, Real.sin_two_mul]
      dsimp [Rg, θ]; rw [Real.tan_eq_sin_div_cos]
      field_simp [hsin]; ring_nf; rw [Real.sin_sq]; ring
    have hpy : Rg * Real.sin (n * α) + dt / 2 * (ω * rg * Real.cos (n * α)) +
        dt / 2 * (ω * rg * Real.cos (n * α + α)) =
        Rg * Real.sin (((n + 1 : ℕ) : ℝ) * α) := by
      rw [ha_succ, Real.sin_add, Real.cos_add, show α = 2 * (α / 2) by ring,
        Real.cos_two_mul, Real.sin_two_mul]
      dsimp [Rg, θ]; rw [Real.tan_eq_sin_div_cos]
      field_simp [hsin]; ring_nf; rw [Real.sin_sq]; ring
    rw [ha_succ] at hpx hpy
    refine Prod.ext ?_ rfl
    ext i; fin_cases i
    · exact hpx
    · exact hpy
    · simp

/-- Exact constant-field gyrocircle invariant for general velocity-centered `stepMag2A`:
$x_c = r_g(1 - \frac{\theta/2}{\sin(\alpha/2)})$, $y_c = 0$,
$R_g = r_g \frac{\theta/2}{\sin(\alpha/2)}$ (Eqs. (4.4)–(4.5)). -/
theorem stepMag2A_const_z_gyrocircle (ϕ : ℝ → ℝ) (ω rg dt : ℝ)
    (hsin : Real.sin (ϕ (ω * dt) / 2) ≠ 0) (n : ℕ) :
    let α := ϕ (ω * dt)
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.sin (α / 2))
    let Rg := rg * ((θ / 2) / Real.sin (α / 2))
    ‖((stepMag2A ϕ (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, ω * rg, 0])).1 - !₂[xc, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  have hit := stepMag2A_const_z_iterate ϕ ω rg dt hsin n
  dsimp only at hit
  rw [hit, norm_sq_circle_point]

/-- Exact constant-field gyrocircle invariant for general position-centered `stepMag2B`:
$x_c = r_g(1 - \frac{\theta/2}{\tan(\alpha/2)})$, $y_c = 0$,
$R_g = r_g \frac{\theta/2}{\tan(\alpha/2)}$ (Eqs. (4.6)–(4.7)). -/
theorem stepMag2B_const_z_gyrocircle (ϕ : ℝ → ℝ) (ω rg dt : ℝ)
    (hsin : Real.sin (ϕ (ω * dt) / 2) ≠ 0) (n : ℕ) :
    let α := ϕ (ω * dt)
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.tan (α / 2))
    let Rg := rg * ((θ / 2) / Real.tan (α / 2))
    ‖((stepMag2B ϕ (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, ω * rg, 0])).1 - !₂[xc, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  have hit := stepMag2B_const_z_iterate ϕ ω rg dt hsin n
  dsimp only at hit
  rw [hit, norm_sq_circle_point]

/-- Exact gyrocenter $(x_c, 0)$ and gyroradius $R_g$ invariance for `M2A` for all
$n \in \mathbb{N}$ (Eqs. (4.4)–(4.5)). -/
theorem stepM2A_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0)
    (hsin : Real.sin (ω * dt / 2) ≠ 0) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.sin (θ / 2))
    let Rg := rg * ((θ / 2) / Real.sin (θ / 2))
    ‖((stepM2A (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[xc, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
  rw [stepM2A_def, hv₀]
  exact stepMag2A_const_z_gyrocircle id ω rg dt hsin n

/-- Exact origin-centered gyrocircle $(0, 0)$ of exact radius $r_g$ for `C2A` for all
$n \in \mathbb{N}$ whenever $|\theta| \le 2$ (Eq. (4.5)). -/
theorem stepC2A_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0) (hθ_le : |ω * dt| ≤ 2) (n : ℕ) :
    let rg := v₀ / ω
    ‖((stepC2A (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[0, 0, 0]‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt; rw [stepC2A_def, stepMag2A_zero_dt_iterate]; simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, _, hRg⟩ := asin_params_simplify (rg := rg) hθ_le hθ
    have hxc : rg * (1 - (ω * dt / 2) / Real.sin (asinAngle (ω * dt) / 2)) = 0 := by
      rw [sin_half_asinAngle hθ_le, div_self (div_ne_zero hθ two_ne_zero), sub_self, mul_zero]
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepC2A_def, hv₀]
    have h := stepMag2A_const_z_gyrocircle asinAngle ω rg dt hsin n
    dsimp only at h
    rw [hxc, hRg] at h
    exact h

/-- Off-center gyrocircle invariance for `B2A`: $x_c = r_g(1 - \sqrt{1 + \theta^2/4})$,
$R_g = r_g\sqrt{1 + \theta^2/4}$ for all $n \in \mathbb{N}$ (Section 4). -/
theorem stepB2A_const_gyrocircle {ω v₀ : ℝ} (hω : ω ≠ 0) (dt : ℝ) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - Real.sqrt (1 + θ ^ 2 / 4))
    let Rg := rg * Real.sqrt (1 + θ ^ 2 / 4)
    ‖((stepB2A (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[xc, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt; rw [stepB2A_def, stepMag2A_zero_dt_iterate]; simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, _, hRg⟩ := boris_params_simplify (rg := rg) hθ
    have hxc : rg * (1 - (ω * dt / 2) / Real.sin (borisAngle (ω * dt) / 2)) =
        rg * (1 - Real.sqrt (1 + (ω * dt) ^ 2 / 4)) := by
      have hdiv : rg * ((ω * dt / 2) / Real.sin (borisAngle (ω * dt) / 2)) =
          rg * Real.sqrt (1 + (ω * dt) ^ 2 / 4) := hRg
      linarith
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepB2A_def, hv₀]
    have h := stepMag2A_const_z_gyrocircle borisAngle ω rg dt hsin n
    dsimp only at h
    rw [hxc, hRg] at h
    exact h

/-- Exact gyrocenter $(x_c, 0)$ and gyroradius $R_g$ invariance for `M2B` for all
$n \in \mathbb{N}$ (Eqs. (4.6)–(4.7)). -/
theorem stepM2B_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0)
    (hsin : Real.sin (ω * dt / 2) ≠ 0) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.tan (θ / 2))
    let Rg := rg * ((θ / 2) / Real.tan (θ / 2))
    ‖((stepM2B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[xc, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
  rw [stepM2B_def, hv₀]
  exact stepMag2B_const_z_gyrocircle id ω rg dt hsin n

/-- Exact origin-centered gyrocircle $(0, 0)$ of exact radius $r_g$ for symmetric Boris `B2B`
for all $\Delta t \in \mathbb{R}$ and all $n \in \mathbb{N}$ (Eqs. (4.7)–(4.8)). -/
theorem stepB2B_const_gyrocircle {ω v₀ : ℝ} (hω : ω ≠ 0) (dt : ℝ) (n : ℕ) :
    let rg := v₀ / ω
    ‖((stepB2B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[0, 0, 0]‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt; rw [stepB2B_def, stepMag2B_zero_dt_iterate]; simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, hxc, _⟩ := boris_params_simplify (rg := rg) hθ
    have hRg_tan : rg * (ω * dt / 2 / Real.tan (borisAngle (ω * dt) / 2)) = rg := by linarith
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepB2B_def, hv₀]
    have h := stepMag2B_const_z_gyrocircle borisAngle ω rg dt hsin n
    dsimp only at h
    rw [hxc, hRg_tan] at h
    exact h

/-- Off-center gyrocircle invariance for `C2B`: $x_c = r_g(1 - \sqrt{1 - \theta^2/4})$,
$R_g = r_g\sqrt{1 - \theta^2/4}$ for all $n \in \mathbb{N}$ when $|\theta| \le 2$ (Section 4). -/
theorem stepC2B_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0) (hθ_le : |ω * dt| ≤ 2) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - Real.sqrt (1 - θ ^ 2 / 4))
    let Rg := rg * Real.sqrt (1 - θ ^ 2 / 4)
    ‖((stepC2B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[xc, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt; rw [stepC2B_def, stepMag2B_zero_dt_iterate]; simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, hxc, _⟩ := asin_params_simplify (rg := rg) hθ_le hθ
    have hRg_tan : rg * (ω * dt / 2 / Real.tan (asinAngle (ω * dt) / 2)) =
        rg * Real.sqrt (1 - (ω * dt) ^ 2 / 4) := by linarith
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepC2B_def, hv₀]
    have h := stepMag2B_const_z_gyrocircle asinAngle ω rg dt hsin n
    dsimp only at h
    rw [hxc, hRg_tan] at h
    exact h

/-! #### Large-$\Delta t$ Diameter-Bouncing Limit for `B2B` and Four-Step Square Orbits -/

/-- Large-angle asymptotic limit $\lim_{\theta \to +\infty} \theta_B(\theta) = \pi$
(Section 4). -/
theorem tendsto_borisAngle_atTop :
    Tendsto borisAngle atTop (nhds Real.pi) := by
  have hhalf : Tendsto (fun θ : ℝ ↦ θ / 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
  have harc : Tendsto (fun θ : ℝ ↦ 2 * Real.arctan (θ / 2)) atTop (nhds (2 * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hhalf).const_mul 2
  rw [show 2 * (Real.pi / 2) = Real.pi by ring] at harc
  simpa [borisAngle_def] using harc

/-- Large-angle asymptotic limit $\lim_{\theta \to +\infty} \cos\theta_B(\theta) = -1$. -/
theorem tendsto_cos_borisAngle_atTop :
    Tendsto (fun θ ↦ Real.cos (borisAngle θ)) atTop (nhds (-1)) := by
  have h := (Real.continuous_cos.tendsto Real.pi).comp tendsto_borisAngle_atTop
  rwa [Real.cos_pi] at h

/-- Large-angle asymptotic limit $\lim_{\theta \to +\infty} \sin\theta_B(\theta) = 0$. -/
theorem tendsto_sin_borisAngle_atTop :
    Tendsto (fun θ ↦ Real.sin (borisAngle θ)) atTop (nhds 0) := by
  have h := (Real.continuous_sin.tendsto Real.pi).comp tendsto_borisAngle_atTop
  rwa [Real.sin_pi] at h

/-- Large-$\Delta t$ diameter-bouncing limit for `B2B` (Section 4): as $\Delta t \to +\infty$
for $\omega > 0$, a single step of `B2B` from $((r_g, 0, 0), (0, v_0, 0))$ converges to the
antipodal state $((-r_g, 0, 0), (0, -v_0, 0))$ on the exact gyrocircle. -/
theorem tendsto_stepB2B_const_one_step_atTop {ω v₀ : ℝ} (hω : 0 < ω) :
    let rg := v₀ / ω
    Tendsto
      (fun dt ↦ stepB2B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt
        (!₂[rg, 0, 0], !₂[0, v₀, 0]))
      atTop (nhds (!₂[-rg, 0, 0], !₂[0, -v₀, 0])) := by
  dsimp only
  set rg := v₀ / ω
  have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω.ne').symm
  have hθ_top : Tendsto (fun dt : ℝ ↦ ω * dt) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hω tendsto_id
  have hcos : Tendsto (fun dt ↦ Real.cos (borisAngle (ω * dt))) atTop (nhds (-1)) :=
    tendsto_cos_borisAngle_atTop.comp hθ_top
  have hsin : Tendsto (fun dt ↦ Real.sin (borisAngle (ω * dt))) atTop (nhds 0) :=
    tendsto_sin_borisAngle_atTop.comp hθ_top
  have hev : ∀ᶠ dt in atTop,
      stepB2B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt
          (!₂[rg, 0, 0], !₂[0, v₀, 0]) =
        (!₂[rg * Real.cos (borisAngle (ω * dt)), rg * Real.sin (borisAngle (ω * dt)), 0],
         !₂[-v₀ * Real.sin (borisAngle (ω * dt)), v₀ * Real.cos (borisAngle (ω * dt)), 0]) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with dt hdt
    have hθ_ne : ω * dt ≠ 0 := mul_ne_zero hω.ne' hdt.ne'
    obtain ⟨hsin_ne, hxc, _⟩ := boris_params_simplify (rg := rg) hθ_ne
    have hRg_tan : rg * (ω * dt / 2 / Real.tan (borisAngle (ω * dt) / 2)) = rg := by linarith
    have hit := stepMag2B_const_z_iterate borisAngle ω rg dt hsin_ne 1
    dsimp only at hit
    rw [Function.iterate_one] at hit
    rw [stepB2B_def, hv₀, hit]
    simp only [Nat.cast_one, one_mul, hxc, hRg_tan, zero_add, neg_mul]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hpos_tendsto : Tendsto
      (fun dt ↦ (!₂[rg * Real.cos (borisAngle (ω * dt)),
        rg * Real.sin (borisAngle (ω * dt)), 0] : EuclideanSpace ℝ (Fin 3)))
      atTop (nhds !₂[-rg, 0, 0]) := by
    rw [← (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply !₂[-rg, 0, 0]]
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp ?_
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simpa using hcos.const_mul rg
    · simpa using hsin.const_mul rg
    · exact tendsto_const_nhds
  have hvel_tendsto : Tendsto
      (fun dt ↦ (!₂[-v₀ * Real.sin (borisAngle (ω * dt)),
        v₀ * Real.cos (borisAngle (ω * dt)), 0] : EuclideanSpace ℝ (Fin 3)))
      atTop (nhds !₂[0, -v₀, 0]) := by
    rw [← (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply !₂[0, -v₀, 0]]
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp ?_
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simpa using hsin.const_mul (-v₀)
    · simpa using hcos.const_mul v₀
    · exact tendsto_const_nhds
  exact hpos_tendsto.prodMk_nhds hvel_tendsto

private lemma four_step_square_of_circle_iterate
    {step : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {d : ℝ}
    (hit : ∀ n : ℕ, step^[n] (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) =
      (!₂[(1 / 2 - d) + d * Real.cos (n * (Real.pi / 2)),
          d * Real.sin (n * (Real.pi / 2)), 0],
       !₂[-Real.sin (n * (Real.pi / 2)), Real.cos (n * (Real.pi / 2)), 0])) :
    step (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) = (!₂[1 / 2 - d, d, 0], !₂[-1, 0, 0]) ∧
      step^[2] (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) = (!₂[1 / 2 - 2 * d, 0, 0], !₂[0, -1, 0]) ∧
      step^[3] (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) = (!₂[1 / 2 - d, -d, 0], !₂[1, 0, 0]) ∧
      step^[4] (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) = (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Function.iterate_one step, hit 1]
    simp only [Nat.cast_one, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
  · rw [hit 2]
    simp only [Nat.cast_ofNat, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      Real.cos_pi, Real.sin_pi]
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp; ring
    · ext i; fin_cases i <;> simp
  · rw [hit 3]
    simp only [Nat.cast_ofNat, show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
      Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
  · rw [hit 4]
    simp only [Nat.cast_ofNat, show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring,
      Real.cos_two_pi, Real.sin_two_pi]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)

/-- Concrete Section 4 upright four-step square orbit for `M2A` at $\omega = 2, v_0 = 1,
r_g = 1/2, \Delta t = \pi / 4, \theta = \pi / 2$ (Fig. `mb2`). -/
theorem stepM2A_four_step_square :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let dt := Real.pi / 4
    let z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      (!₂[1 / 2, 0, 0], !₂[0, 1, 0])
    let d := Real.pi * Real.sqrt 2 / 8
    stepM2A ω bHat dt z₀ = (!₂[1 / 2 - d, d, 0], !₂[-1, 0, 0]) ∧
      (stepM2A ω bHat dt)^[2] z₀ = (!₂[1 / 2 - 2 * d, 0, 0], !₂[0, -1, 0]) ∧
      (stepM2A ω bHat dt)^[3] z₀ = (!₂[1 / 2 - d, -d, 0], !₂[1, 0, 0]) ∧
      (stepM2A ω bHat dt)^[4] z₀ = z₀ := by
  dsimp only
  have hθ : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have hsin_ne : Real.sin ((2 : ℝ) * (Real.pi / 4) / 2) ≠ 0 := by
    rw [hθ, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity
  have hRg : (1 / 2 : ℝ) * (((2 : ℝ) * (Real.pi / 4) / 2) /
      Real.sin ((2 : ℝ) * (Real.pi / 4) / 2)) = Real.pi * Real.sqrt 2 / 8 := by
    rw [hθ, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; nlinarith
  have hit := stepMag2A_const_z_iterate id 2 (1 / 2) (Real.pi / 4) hsin_ne
  dsimp only [id_eq] at hit
  have hv0 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [stepM2A_def]
  refine four_step_square_of_circle_iterate (d := Real.pi * Real.sqrt 2 / 8) fun n ↦ ?_
  have hn := hit n
  simp only [mul_sub, mul_one, neg_mul] at hn
  rw [hv0, hRg, hθ] at hn
  simp only [one_mul] at hn
  exact hn

/-- Concrete Section 4 upright four-step square orbit for `M2B` at $\omega = 2, v_0 = 1,
r_g = 1/2, \Delta t = \pi / 4, \theta = \pi / 2$ (Fig. `mb2`). -/
theorem stepM2B_four_step_square :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let dt := Real.pi / 4
    let z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      (!₂[1 / 2, 0, 0], !₂[0, 1, 0])
    stepM2B ω bHat dt z₀ = (!₂[1 / 2 - Real.pi / 8, Real.pi / 8, 0], !₂[-1, 0, 0]) ∧
      (stepM2B ω bHat dt)^[2] z₀ = (!₂[1 / 2 - Real.pi / 4, 0, 0], !₂[0, -1, 0]) ∧
      (stepM2B ω bHat dt)^[3] z₀ = (!₂[1 / 2 - Real.pi / 8, -(Real.pi / 8), 0], !₂[1, 0, 0]) ∧
      (stepM2B ω bHat dt)^[4] z₀ = z₀ := by
  dsimp only
  have hθ : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have hsin_ne : Real.sin ((2 : ℝ) * (Real.pi / 4) / 2) ≠ 0 := by
    rw [hθ, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity
  have hRg : (1 / 2 : ℝ) * (((2 : ℝ) * (Real.pi / 4) / 2) /
      Real.tan ((2 : ℝ) * (Real.pi / 4) / 2)) = Real.pi / 8 := by
    rw [hθ, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]; ring
  have hit := stepMag2B_const_z_iterate id 2 (1 / 2) (Real.pi / 4) hsin_ne
  dsimp only [id_eq] at hit
  have hv0 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [stepM2B_def]
  have h := four_step_square_of_circle_iterate (d := Real.pi / 8)
    (step := stepMag2B id (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)) fun n ↦ ?_
  · rwa [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h
  · have hn := hit n
    simp only [mul_sub, mul_one, neg_mul] at hn
    rw [hv0, hRg, hθ] at hn
    simp only [one_mul] at hn
    exact hn

end ConstantFieldSecondOrder

/-! ### Section 5: Leap-Frog Boris (`BLF`) vs. Symmetric Boris (`B2B`) (Eqs. (5.1)–(5.6)) -/

section LeapFrogVsSymmetricBoris

/-- General operator telescope in arbitrary magnetic fields (Eqs. (5.1)–(5.5)):
$n$ iterations of $\mathcal{T}_{2B}^\phi$ equal $n$ iterations of the staggered leap-frog solver
from `initMagLF` followed by a final half-step drift $\exp((\Delta t/2)T)$. -/
theorem stepMag2B_iterate_eq_flowT_stepMagLF (ϕ : ℝ → ℝ)
    (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    (stepMag2B ϕ ω bHat dt)^[n] z =
      flowT (dt / 2) ((stepMagLF ϕ ω bHat dt)^[n] (initMagLF dt z)) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, initMagLF_eq_flowT, flowT_add, add_neg_cancel,
      flowT_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rw [stepMag2B_def, Function.comp_apply, Function.comp_apply, flowT_add, add_halves,
      stepMagLF_eq_stepMag1B, stepMag1B_def, Function.comp_apply]

/-- Specialization of the operator telescope to symmetric Boris `B2B` vs. leap-frog Boris `BLF`
in arbitrary magnetic fields (Eqs. (5.1), (5.5)). -/
theorem stepB2B_iterate_eq_flowT_stepBLF
    (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    (stepB2B ω bHat dt)^[n] z =
      flowT (dt / 2) ((stepBLF ω bHat dt)^[n] (initMagLF dt z)) := by
  rw [stepB2B_def, stepBLF_def]
  exact stepMag2B_iterate_eq_flowT_stepMagLF borisAngle ω bHat dt z n

private lemma stepBLF_iterate_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ‖((stepBLF ω bHat dt)^[n] z).2‖ = ‖z.2‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', stepBLF_norm_snd hb, ih]

/-- Constant-field mid-chord Pythagorean theorem comparing `BLF` and `B2B` (Eq. (5.6),
Fig. `blfcomp`): if $P$ and $Q$ are the $n$-th and $(n+1)$-st positions of `BLF` and $M$ is the
$n$-th position of `B2B`, then $M = \frac{1}{2}(P + Q)$ is the chord midpoint,
$\langle M, Q - P \rangle = 0$, $\|Q - P\|^2 = r_g^2 \theta^2$,
$\|P\|^2 = \|Q\|^2 = r_g^2(1 + \theta^2/4)$, and $\|M\|^2 = \|P\|^2 - \|Q - P\|^2/4 = r_g^2$. -/
theorem stepBLF_stepB2B_midchord_pythagoras {ω v₀ : ℝ} (hω : ω ≠ 0) (dt : ℝ) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let ωFn : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ ω
    let bHatFn : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      (!₂[rg, 0, 0], !₂[0, v₀, 0])
    let P := ((stepBLF ωFn bHatFn dt)^[n] (initMagLF dt z₀)).1
    let Q := ((stepBLF ωFn bHatFn dt)^[n + 1] (initMagLF dt z₀)).1
    let M := ((stepB2B ωFn bHatFn dt)^[n] z₀).1
    M = (1 / 2 : ℝ) • (P + Q) ∧
      ⟪M, Q - P⟫ = 0 ∧
      ‖Q - P‖ ^ 2 = rg ^ 2 * θ ^ 2 ∧
      ‖P‖ ^ 2 = rg ^ 2 * (1 + θ ^ 2 / 4) ∧
      ‖Q‖ ^ 2 = rg ^ 2 * (1 + θ ^ 2 / 4) ∧
      ‖M‖ ^ 2 = ‖P‖ ^ 2 - ‖Q - P‖ ^ 2 / 4 ∧
      ‖M‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  set θ := ω * dt
  set ωFn : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ ω
  set bHatFn : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
  set z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    (!₂[rg, 0, 0], !₂[0, v₀, 0])
  set zn := (stepBLF ωFn bHatFn dt)^[n] (initMagLF dt z₀)
  set P := zn.1
  set Q := ((stepBLF ωFn bHatFn dt)^[n + 1] (initMagLF dt z₀)).1
  set M := ((stepB2B ωFn bHatFn dt)^[n] z₀).1
  have hQ : Q = P + dt • zn.2 := by
    change ((stepBLF ωFn bHatFn dt)^[n + 1] (initMagLF dt z₀)).1 = P + dt • zn.2
    rw [Function.iterate_succ_apply']
    change (stepBLF ωFn bHatFn dt zn).1 = P + dt • zn.2
    rcases zn with ⟨r, v⟩
    simp [stepBLF_apply, P]
  have hM : M = P + (dt / 2) • zn.2 := by
    change ((stepB2B ωFn bHatFn dt)^[n] z₀).1 = P + (dt / 2) • zn.2
    rw [stepB2B_iterate_eq_flowT_stepBLF]
    change (flowT (dt / 2) zn).1 = P + (dt / 2) • zn.2
    rcases zn with ⟨r, v⟩
    simp [flowT_apply, P]
  have hmid : M = (1 / 2 : ℝ) • (P + Q) := by
    rw [hM, hQ]; module
  have hzero : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i; fin_cases i <;> simp
  have hP_norm : ‖P‖ ^ 2 = rg ^ 2 * (1 + θ ^ 2 / 4) := by
    have h := stepBLF_const_gyrocircle (ω := ω) (v₀ := v₀) hω dt n
    dsimp only at h
    rw [hzero, sub_zero, mul_pow, Real.sq_sqrt (by positivity)] at h
    exact h
  have hQ_norm : ‖Q‖ ^ 2 = rg ^ 2 * (1 + θ ^ 2 / 4) := by
    have h := stepBLF_const_gyrocircle (ω := ω) (v₀ := v₀) hω dt (n + 1)
    dsimp only at h
    rw [hzero, sub_zero, mul_pow, Real.sq_sqrt (by positivity)] at h
    exact h
  have hM_norm : ‖M‖ ^ 2 = rg ^ 2 := by
    have h := stepB2B_const_gyrocircle (ω := ω) (v₀ := v₀) hω dt n
    dsimp only at h
    rw [hzero, sub_zero] at h
    exact h
  have horth : ⟪M, Q - P⟫ = 0 := by
    rw [hmid, real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm P Q,
      hP_norm, hQ_norm]
    ring
  have hb : ∀ r, ‖bHatFn r‖ = 1 := fun _ ↦ by
    dsimp [bHatFn]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hvn_norm : ‖zn.2‖ = ‖(!₂[0, v₀, 0] : EuclideanSpace ℝ (Fin 3))‖ := by
    dsimp [zn]; rw [stepBLF_iterate_norm_snd hb, initMagLF_apply]
  have hchord : ‖Q - P‖ ^ 2 = rg ^ 2 * θ ^ 2 := by
    rw [hQ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hvn_norm,
      norm_sq_vec3, (mul_div_cancel₀ v₀ hω).symm]
    dsimp [θ]; ring
  exact ⟨hmid, horth, hchord, hP_norm, hQ_norm, by rw [hM_norm, hP_norm, hchord]; ring, hM_norm⟩

/-- Non-equivalence of `BLF` and `B2B`: whenever $\omega \neq 0$, $v_0 \neq 0$, and
$\Delta t \neq 0$, the $n$-th position of `BLF` never equals the $n$-th position of `B2B`
for any $n \in \mathbb{N}$ (Section 5). -/
theorem stepBLF_ne_stepB2B_pos {ω v₀ dt : ℝ} (hω : ω ≠ 0) (hv₀ : v₀ ≠ 0) (hdt : dt ≠ 0)
    (n : ℕ) :
    let rg := v₀ / ω
    let ωFn : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ ω
    let bHatFn : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let z₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      (!₂[rg, 0, 0], !₂[0, v₀, 0])
    ((stepBLF ωFn bHatFn dt)^[n] (initMagLF dt z₀)).1 ≠
      ((stepB2B ωFn bHatFn dt)^[n] z₀).1 := by
  intro rg ωFn bHatFn z₀ heq
  obtain ⟨_, _, _, hP, _, _, hM⟩ := stepBLF_stepB2B_midchord_pythagoras hω dt n
  rw [heq] at hP
  have hrg : v₀ / ω ≠ 0 := div_ne_zero hv₀ hω
  have hθ : ω * dt ≠ 0 := mul_ne_zero hω hdt
  have hpos : 0 < (v₀ / ω) ^ 2 * ((ω * dt) ^ 2 / 4) := by positivity
  linarith

end LeapFrogVsSymmetricBoris

/-! ### Appendix A: Two Exact Magnetic Field Solvers (Eqs. (A.1)–(A.4)) -/

section AppendixAExactSolvers

/-- Appendix A modification coefficient $g(\theta) = 1 - \frac{\sin(\theta/2)}{\theta/2}$
for velocity-centered exact magnetic integration (Eq. (A.3)). -/
@[nolint defsWithUnderscore]
noncomputable def modCoeffG (θ : ℝ) : ℝ := 1 - Real.sin (θ / 2) / (θ / 2)

theorem modCoeffG_def (θ : ℝ) : modCoeffG θ = 1 - Real.sin (θ / 2) / (θ / 2) := by rw [modCoeffG]

@[simp] theorem modCoeffG_apply (θ : ℝ) : modCoeffG θ = 1 - Real.sin (θ / 2) / (θ / 2) := by
  rw [modCoeffG_def]

/-- Decoupled Appendix A velocity-centered coefficient $1 - \frac{\sin(\alpha/2)}{\theta/2}$
obtained when decoupling the rotation angle $\alpha$ in Eq. (A.3) from the step angle $\theta$
(Appendix A). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledModCoeffG (α θ : ℝ) : ℝ := 1 - Real.sin (α / 2) / (θ / 2)

theorem decoupledModCoeffG_def (α θ : ℝ) :
    decoupledModCoeffG α θ = 1 - Real.sin (α / 2) / (θ / 2) := by rw [decoupledModCoeffG]

@[simp] theorem decoupledModCoeffG_apply (α θ : ℝ) :
    decoupledModCoeffG α θ = 1 - Real.sin (α / 2) / (θ / 2) := by rw [decoupledModCoeffG_def]

theorem decoupledModCoeffG_self (θ : ℝ) : decoupledModCoeffG θ θ = modCoeffG θ := by
  rw [decoupledModCoeffG_apply, modCoeffG_apply]

/-- Appendix A modification coefficient $h(\theta) = 1 - \frac{\tan(\theta/2)}{\theta/2}$
for position-centered exact magnetic integration (Eq. (A.4)). -/
@[nolint defsWithUnderscore]
noncomputable def modCoeffH (θ : ℝ) : ℝ := 1 - Real.tan (θ / 2) / (θ / 2)

theorem modCoeffH_def (θ : ℝ) : modCoeffH θ = 1 - Real.tan (θ / 2) / (θ / 2) := by rw [modCoeffH]

@[simp] theorem modCoeffH_apply (θ : ℝ) : modCoeffH θ = 1 - Real.tan (θ / 2) / (θ / 2) := by
  rw [modCoeffH_def]

/-- Decoupled Appendix A position-centered coefficient $1 - \frac{\tan(\alpha/2)}{\theta/2}$
obtained when decoupling the rotation angle $\alpha$ in Eq. (A.4) from the step angle $\theta$
(Appendix A). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledModCoeffH (α θ : ℝ) : ℝ := 1 - Real.tan (α / 2) / (θ / 2)

theorem decoupledModCoeffH_def (α θ : ℝ) :
    decoupledModCoeffH α θ = 1 - Real.tan (α / 2) / (θ / 2) := by rw [decoupledModCoeffH]

@[simp] theorem decoupledModCoeffH_apply (α θ : ℝ) :
    decoupledModCoeffH α θ = 1 - Real.tan (α / 2) / (θ / 2) := by rw [decoupledModCoeffH_def]

theorem decoupledModCoeffH_self (θ : ℝ) : decoupledModCoeffH θ θ = modCoeffH θ := by
  rw [decoupledModCoeffH_apply, modCoeffH_apply]

/-- Parameterized Appendix A velocity-centered scheme with rotation angle map $\phi$ and
double-cross-product modification coefficient $g$ (Eq. (A.1)). -/
@[nolint defsWithUnderscore]
noncomputable def stepModMag2A (ϕ g : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let v1 := rotVec (bHat z.1) (ϕ (ω z.1 * dt) / 2) z.2
  let r1 := z.1 + dt • (v1 + g (ω z.1 * dt) • cross3 (bHat z.1) (cross3 (bHat z.1) v1))
  (r1, rotVec (bHat r1) (ϕ (ω r1 * dt) / 2) v1)

theorem stepModMag2A_def (ϕ g : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stepModMag2A ϕ g ω bHat dt z =
      let v1 := rotVec (bHat z.1) (ϕ (ω z.1 * dt) / 2) z.2
      let r1 := z.1 + dt • (v1 + g (ω z.1 * dt) • cross3 (bHat z.1) (cross3 (bHat z.1) v1))
      (r1, rotVec (bHat r1) (ϕ (ω r1 * dt) / 2) v1) := by rw [stepModMag2A]

@[simp] theorem stepModMag2A_apply (ϕ g : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    stepModMag2A ϕ g ω bHat dt (r, v) =
      let v1 := rotVec (bHat r) (ϕ (ω r * dt) / 2) v
      let r1 := r + dt • (v1 + g (ω r * dt) • cross3 (bHat r) (cross3 (bHat r) v1))
      (r1, rotVec (bHat r1) (ϕ (ω r1 * dt) / 2) v1) := by rw [stepModMag2A_def]

/-- Appendix A modified velocity-centered exact magnetic solver (Eq. (A.1)). -/
@[nolint defsWithUnderscore]
noncomputable def stepModM2A :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  stepModMag2A id modCoeffG

theorem stepModM2A_def : stepModM2A = stepModMag2A id modCoeffG := by rw [stepModM2A]

@[simp] theorem stepModM2A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    stepModM2A ω bHat dt (r, v) = stepModMag2A id modCoeffG ω bHat dt (r, v) := by
  rw [stepModM2A_def]

/-- Parameterized Appendix A position-centered scheme with rotation angle map $\phi$ and
double-cross-product modification coefficient $h$ (Eq. (A.2)). -/
@[nolint defsWithUnderscore]
noncomputable def stepModMag2B (ϕ h : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let rHalf := z.1 + (dt / 2) •
    (z.2 + h (ω z.1 * dt) • cross3 (bHat z.1) (cross3 (bHat z.1) z.2))
  let v1 := vBGen ω bHat ϕ rHalf z.2 dt
  let r1 := rHalf + (dt / 2) •
    (v1 + h (ω rHalf * dt) • cross3 (bHat rHalf) (cross3 (bHat rHalf) v1))
  (r1, v1)

theorem stepModMag2B_def (ϕ h : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stepModMag2B ϕ h ω bHat dt z =
      let rHalf := z.1 + (dt / 2) •
        (z.2 + h (ω z.1 * dt) • cross3 (bHat z.1) (cross3 (bHat z.1) z.2))
      let v1 := vBGen ω bHat ϕ rHalf z.2 dt
      let r1 := rHalf + (dt / 2) •
        (v1 + h (ω rHalf * dt) • cross3 (bHat rHalf) (cross3 (bHat rHalf) v1))
      (r1, v1) := by rw [stepModMag2B]

@[simp] theorem stepModMag2B_apply (ϕ h : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    stepModMag2B ϕ h ω bHat dt (r, v) =
      let rHalf := r + (dt / 2) • (v + h (ω r * dt) • cross3 (bHat r) (cross3 (bHat r) v))
      let v1 := vBGen ω bHat ϕ rHalf v dt
      let r1 := rHalf + (dt / 2) •
        (v1 + h (ω rHalf * dt) • cross3 (bHat rHalf) (cross3 (bHat rHalf) v1))
      (r1, v1) := by rw [stepModMag2B_def]

/-- Appendix A modified position-centered exact magnetic solver (Eq. (A.2)). -/
@[nolint defsWithUnderscore]
noncomputable def stepModM2B :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  stepModMag2B id modCoeffH

theorem stepModM2B_def : stepModM2B = stepModMag2B id modCoeffH := by rw [stepModM2B]

@[simp] theorem stepModM2B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    stepModM2B ω bHat dt (r, v) = stepModMag2B id modCoeffH ω bHat dt (r, v) := by
  rw [stepModM2B_def]

private lemma cross3_zHat_double_xy (c vx vy : ℝ) :
    (!₂[vx, vy, 0] : EuclideanSpace ℝ (Fin 3)) +
      c • cross3 !₂[0, 0, 1] (cross3 !₂[0, 0, 1] !₂[vx, vy, 0]) =
      !₂[(1 - c) * vx, (1 - c) * vy, 0] := by
  ext i
  fin_cases i <;> simp [cross3_apply, cross_apply] <;> ring

/-- Exact cyclotron orbit theorem for `stepModM2A` in a constant magnetic field (Appendix A,
Eqs. (A.1), (A.3)): for all $n \in \mathbb{N}$ (when $\theta = \omega \Delta t \neq 0$),
`stepModM2A` reproduces the exact analytical cyclotron trajectory and lies on the exact
gyrocircle of radius $r_g$. -/
theorem stepModM2A_const_exact_orbit {ω v₀ dt : ℝ} (hω : ω ≠ 0) (hθ : ω * dt ≠ 0) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let zₙ := (stepModM2A (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])
    zₙ = (!₂[rg * Real.cos (n * θ), rg * Real.sin (n * θ), 0],
          !₂[-v₀ * Real.sin (n * θ), v₀ * Real.cos (n * θ), 0]) ∧
      ‖zₙ.1 - !₂[0, 0, 0]‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  set θ := ω * dt
  have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
  have hhalf : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
  have hdt : dt ≠ 0 := right_ne_zero_of_mul hθ
  have hit : ∀ k : ℕ,
      (stepModM2A (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[k]
          (!₂[rg, 0, 0], !₂[0, v₀, 0]) =
        (!₂[rg * Real.cos (k * θ), rg * Real.sin (k * θ), 0],
         !₂[-v₀ * Real.sin (k * θ), v₀ * Real.cos (k * θ), 0]) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, stepModM2A_apply, stepModMag2A_def]
      dsimp only [id_eq]
      rw [rotVec_zHat_vel, cross3_zHat_double_xy, rotVec_zHat_vel]
      have ha_succ : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by push_cast; ring
      rw [show k * θ + θ / 2 + θ / 2 = ((k + 1 : ℕ) : ℝ) * θ by rw [ha_succ]; ring]
      have hcoeff : 1 - modCoeffG θ = Real.sin (θ / 2) / (θ / 2) := by
        rw [modCoeffG_apply]; ring
      have hpx : rg * Real.cos (k * θ) +
          dt * ((1 - modCoeffG θ) * (-v₀ * Real.sin (k * θ + θ / 2))) =
          rg * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
        rw [hcoeff, hv₀, ha_succ, Real.cos_add, Real.sin_add, show θ = 2 * (θ / 2) by ring,
          Real.cos_two_mul, Real.sin_two_mul]
        dsimp [θ] at hhalf ⊢; field_simp [hhalf, hdt]; ring_nf; rw [Real.sin_sq]; ring
      have hpy : rg * Real.sin (k * θ) +
          dt * ((1 - modCoeffG θ) * (v₀ * Real.cos (k * θ + θ / 2))) =
          rg * Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
        rw [hcoeff, hv₀, ha_succ, Real.sin_add, Real.cos_add, show θ = 2 * (θ / 2) by ring,
          Real.cos_two_mul, Real.sin_two_mul]
        dsimp [θ] at hhalf ⊢; field_simp [hhalf, hdt]; ring_nf; rw [Real.sin_sq]; ring
      refine Prod.ext ?_ rfl
      ext i; fin_cases i
      · exact hpx
      · exact hpy
      · simp
  refine ⟨hit n, ?_⟩
  rw [hit n]
  simpa using norm_sq_circle_point 0 rg (n * θ)

/-- Exact cyclotron orbit theorem for `stepModM2B` in a constant magnetic field (Appendix A,
Eqs. (A.2), (A.4)): for all $n \in \mathbb{N}$ (when $\theta = \omega \Delta t \neq 0$ and
$\cos(\theta/2) \neq 0$), `stepModM2B` reproduces the exact analytical cyclotron trajectory and
lies on the exact gyrocircle of radius $r_g$. -/
theorem stepModM2B_const_exact_orbit {ω v₀ dt : ℝ} (hω : ω ≠ 0) (hθ : ω * dt ≠ 0)
    (hcos : Real.cos (ω * dt / 2) ≠ 0) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let zₙ := (stepModM2B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])
    zₙ = (!₂[rg * Real.cos (n * θ), rg * Real.sin (n * θ), 0],
          !₂[-v₀ * Real.sin (n * θ), v₀ * Real.cos (n * θ), 0]) ∧
      ‖zₙ.1 - !₂[0, 0, 0]‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  set θ := ω * dt
  have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
  have hhalf : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
  have hdt : dt ≠ 0 := right_ne_zero_of_mul hθ
  have hit : ∀ k : ℕ,
      (stepModM2B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[k]
          (!₂[rg, 0, 0], !₂[0, v₀, 0]) =
        (!₂[rg * Real.cos (k * θ), rg * Real.sin (k * θ), 0],
         !₂[-v₀ * Real.sin (k * θ), v₀ * Real.cos (k * θ), 0]) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, stepModM2B_apply, stepModMag2B_def]
      dsimp only [id_eq]
      rw [cross3_zHat_double_xy, vBGen_def, rotVec_zHat_vel, cross3_zHat_double_xy]
      have ha_succ : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by push_cast; ring
      have hcoeff : 1 - modCoeffH θ = Real.tan (θ / 2) / (θ / 2) := by
        rw [modCoeffH_apply]; ring
      have hpx : rg * Real.cos (k * θ) +
          dt / 2 * ((1 - modCoeffH θ) * (-v₀ * Real.sin (k * θ))) +
          dt / 2 * ((1 - modCoeffH θ) * (-v₀ * Real.sin (k * θ + θ))) =
          rg * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
        rw [hcoeff, hv₀, ha_succ, Real.cos_add, Real.sin_add, show θ = 2 * (θ / 2) by ring,
          Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
        dsimp [θ] at hhalf hcos ⊢; field_simp [hhalf, hcos, hdt]; ring_nf; rw [Real.sin_sq]; ring
      have hpy : rg * Real.sin (k * θ) +
          dt / 2 * ((1 - modCoeffH θ) * (v₀ * Real.cos (k * θ))) +
          dt / 2 * ((1 - modCoeffH θ) * (v₀ * Real.cos (k * θ + θ))) =
          rg * Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
        rw [hcoeff, hv₀, ha_succ, Real.sin_add, Real.cos_add, show θ = 2 * (θ / 2) by ring,
          Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
        dsimp [θ] at hhalf hcos ⊢; field_simp [hhalf, hcos, hdt]; ring_nf; rw [Real.sin_sq]; ring
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i
        · exact hpx
        · exact hpy
        · simp
      · dsimp only [id_eq]; rw [ha_succ]
  refine ⟨hit n, ?_⟩
  rw [hit n]
  simpa using norm_sq_circle_point 0 rg (n * θ)

/-- Vanishing of the decoupled coefficient $1 - \frac{\sin(\theta_C(\theta)/2)}{\theta/2} = 0$
for $|\theta| \le 2$, $\theta \neq 0$ (Appendix A). -/
theorem decoupledModCoeffG_asinAngle {θ : ℝ} (hθ_le : |θ| ≤ 2) (hθ : θ ≠ 0) :
    decoupledModCoeffG (asinAngle θ) θ = 0 := by
  have hhalf : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
  rw [decoupledModCoeffG_apply, sin_half_asinAngle hθ_le, div_self hhalf, sub_self]

/-- Vanishing of the decoupled coefficient $1 - \frac{\tan(\theta_B(\theta)/2)}{\theta/2} = 0$
for $\theta \neq 0$ (Appendix A). -/
theorem decoupledModCoeffH_borisAngle {θ : ℝ} (hθ : θ ≠ 0) :
    decoupledModCoeffH (borisAngle θ) θ = 0 := by
  have hhalf : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
  rw [decoupledModCoeffH_apply, tan_half_borisAngle, div_self hhalf, sub_self]

/-- Decoupling the rotation angle to $\theta_C$ in Eq. (A.3) forces
$1 - \frac{\sin(\theta_C/2)}{\theta/2} = 0$ and reduces `stepModMag2A` to `C2A`
(Appendix A). -/
theorem stepModM2A_asinAngle_eq_stepC2A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (hθ_le : ∀ r, |ω r * dt| ≤ 2) (hθ : ∀ r, ω r * dt ≠ 0) :
    stepModMag2A asinAngle (fun θ ↦ decoupledModCoeffG (asinAngle θ) θ) ω bHat dt =
      stepC2A ω bHat dt := by
  have hg : ∀ r, decoupledModCoeffG (asinAngle (ω r * dt)) (ω r * dt) = 0 :=
    fun r ↦ decoupledModCoeffG_asinAngle (hθ_le r) (hθ r)
  funext ⟨r, v⟩
  simp only [stepModMag2A_apply, stepC2A_apply, hg, zero_smul, add_zero]
  rw [stepMag2A_apply]

/-- Decoupling the rotation angle to $\theta_B$ in Eq. (A.4) forces
$1 - \frac{\tan(\theta_B/2)}{\theta/2} = 0$ and reduces `stepModMag2B` to `B2B`
(Appendix A). -/
theorem stepModM2B_borisAngle_eq_stepB2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (hθ : ∀ r, ω r * dt ≠ 0) :
    stepModMag2B borisAngle (fun θ ↦ decoupledModCoeffH (borisAngle θ) θ) ω bHat dt =
      stepB2B ω bHat dt := by
  have hh : ∀ r, decoupledModCoeffH (borisAngle (ω r * dt)) (ω r * dt) = 0 :=
    fun r ↦ decoupledModCoeffH_borisAngle (hθ r)
  funext ⟨r, v⟩
  simp only [stepModMag2B_apply, stepB2B_apply, hh, zero_smul, add_zero]
  rw [stepMag2B_apply]

end AppendixAExactSolvers

end Papers.arxiv_2109_01901
