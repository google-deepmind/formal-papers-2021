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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2109_01901.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-!
# Lie Differential Operators, Velocity Updates, and Phase-Space Flows

Formalizes Section 2 of Chin and Cator (`arXiv:2109.01901v2`):
- Generalized and exact magnetic velocity rotation $\mathbf{v}_B^\phi, \mathbf{v}_B$ (Eq. (2.15))
  and combined electromagnetic update $\mathbf{v}_F$ (Eq. (2.16)–(2.17)), with ODE proofs.
- Lie operators $T, V_F, V_B, V_{BF}$ (Eqs. (2.2)–(2.4)), trajectory differentiation
  $\frac{d}{dt}W = (T + V_{BF})W$, repaired iterated velocity action Eq. (2.18), and
  exact kinetic energy conservation $V_B(\mathbf{v}^2) = 0$ (Eq. (2.11b)).
- Exact phase-space flow maps $\exp(\Delta t T)$, $\exp(\Delta t V_F)$, $\exp(\Delta t V_B)$,
  and $\exp(\Delta t V_{BF})$ (Eqs. (2.7), (2.8), (2.13), (2.14)).

## Main declarations
- `vBGen`, `vB`, `vF`, `vF_eq_par_perp`, `hasDerivAt_vB`, `hasDerivAt_vB_add_vF`
- `lieT`, `lieVF`, `lieVB`, `lieVBF`, `hasDerivAt_comp_lorentzODE`
- `lieVB_coord`, `lieVB_iterate_coord`, `lieVB_norm_sq`
- `flowT`, `flowVF`, `flowVB`, `flowVBF`

## Source correspondence
- `ManyborRevisedFinal.tex`, Section 2, Eqs. (2.1)–(2.22).

## Formalization Notes
- Eq. (2.18) (`ManyborRevisedFinal.tex:415-416`) writes $V_B \mathbf{v} = \mathcal{C}\mathbf{v}$
  and $(V_B)^n \mathbf{v} = \mathcal{C}^n \mathbf{v}$, omitting $\omega(\mathbf{r})$ (resp.
  $\omega(\mathbf{r})^n$); formalized and repaired in `lieVB_coord` and `lieVB_iterate_coord`.
-/

public section

namespace Papers.arxiv_2109_01901

open scoped EuclideanSpace RealInnerProductSpace

/-! ### Exact Magnetic ($\mathbf{v}_B$) and Electromagnetic ($\mathbf{v}_F$) Velocity Updates -/

section VelocityUpdates

/-- Generalized magnetic velocity rotation $\mathbf{v}_B^\phi(\mathbf{r}, \mathbf{v}, \Delta t)$
using effective angle map $\phi(\omega(\mathbf{r})\Delta t)$ (Section 3). -/
@[nolint defsWithUnderscore]
noncomputable def vBGen (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  rotVec (bHat r) (ϕ (ω r * dt)) v

/-- Exact fixed-position magnetic velocity rotation $\mathbf{v}_B(\mathbf{r}, \mathbf{v}, \Delta t)$
(Eq. (2.15)). -/
@[nolint defsWithUnderscore]
noncomputable def vB (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vBGen ω bHat id r v dt

/-- Exact fixed-position electromagnetic drift/acceleration update
$\mathbf{v}_F(\mathbf{r}, \Delta t)$ (Eq. (2.16)). -/
@[nolint defsWithUnderscore]
noncomputable def vF (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let θ := ω r * dt
  dt • a r + ((1 - Real.cos θ) / ω r) • cross3 (bHat r) (a r) +
    (dt * (1 - Real.sin θ / θ)) • cross3 (bHat r) (cross3 (bHat r) (a r))

theorem vBGen_def (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vBGen ω bHat ϕ r v dt = rotVec (bHat r) (ϕ (ω r * dt)) v := by
  rw [vBGen]

theorem vB_def (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vB ω bHat r v dt = rotVec (bHat r) (ω r * dt) v := by
  rw [vB, vBGen_def, id]

theorem vBGen_id (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vBGen ω bHat id r v dt = vB ω bHat r v dt := by
  rw [vB]

theorem vF_def (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vF ω bHat a r dt =
      let θ := ω r * dt
      dt • a r + ((1 - Real.cos θ) / ω r) • cross3 (bHat r) (a r) +
        (dt * (1 - Real.sin θ / θ)) • cross3 (bHat r) (cross3 (bHat r) (a r)) := by
  rw [vF]

@[simp] theorem norm_vBGen {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (ϕ : ℝ → ℝ) (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    ‖vBGen ω bHat ϕ r v dt‖ = ‖v‖ := by
  rw [vBGen_def]; exact norm_rotVec (hb r) (ϕ (ω r * dt)) v

@[simp] theorem norm_vB {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    ‖vB ω bHat r v dt‖ = ‖v‖ := by
  rw [vB_def]; exact norm_rotVec (hb r) (ω r * dt) v

/-- Eq. (2.17) decomposition of $\mathbf{v}_F(\mathbf{r}, \Delta t)$ into parallel and
perpendicular components (valid for all $\Delta t \in \mathbb{R}$ when $\omega(\mathbf{r}) \neq 0$
and $\|\hat{\mathbf{B}}(\mathbf{r})\| = 1$). -/
theorem vF_eq_par_perp {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0) (dt : ℝ) :
    vF ω bHat a r dt = dt • parComp (bHat r) (a r) +
      (1 / ω r) • ((1 - Real.cos (ω r * dt)) • cross3 (bHat r) (perpComp (bHat r) (a r)) +
        Real.sin (ω r * dt) • perpComp (bHat r) (a r)) := by
  rw [vF_def]
  dsimp only
  rw [cross3_cross3_eq_neg_perpComp hb, smul_neg, ← cross3_perpComp (bHat r) (a r)]
  conv_lhs =>
    arg 1; arg 1; arg 2
    rw [← parComp_add_perpComp (bHat r) (a r)]
  rcases eq_or_ne dt 0 with rfl | hdt
  · simp
  · have hc1 : dt - dt * (1 - Real.sin (ω r * dt) / (ω r * dt)) =
        Real.sin (ω r * dt) / ω r := by
      field_simp [hω, hdt]
      ring
    calc dt • (parComp (bHat r) (a r) + perpComp (bHat r) (a r)) +
          ((1 - Real.cos (ω r * dt)) / ω r) • cross3 (bHat r) (perpComp (bHat r) (a r)) +
          -((dt * (1 - Real.sin (ω r * dt) / (ω r * dt))) • perpComp (bHat r) (a r))
        = dt • parComp (bHat r) (a r) +
            (dt - dt * (1 - Real.sin (ω r * dt) / (ω r * dt))) • perpComp (bHat r) (a r) +
            ((1 - Real.cos (ω r * dt)) / ω r) • cross3 (bHat r) (perpComp (bHat r) (a r)) := by
          rw [smul_add, sub_smul]; abel
      _ = dt • parComp (bHat r) (a r) +
            (1 / ω r) • ((1 - Real.cos (ω r * dt)) • cross3 (bHat r) (perpComp (bHat r) (a r)) +
              Real.sin (ω r * dt) • perpComp (bHat r) (a r)) := by
          rw [hc1, smul_add, smul_smul, smul_smul]
          simp only [one_div, inv_mul_eq_div]
          abel

/-- Exact ODE solution for fixed-position magnetic rotation (Eq. (2.17a)):
$t \mapsto \mathbf{v}_B(\mathbf{r}, \mathbf{v}, t)$ satisfies
$\frac{d\mathbf{v}}{dt} = \omega(\mathbf{r})\hat{\mathbf{B}}(\mathbf{r}) \times \mathbf{v}$. -/
theorem hasDerivAt_vB {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖bHat r‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ vB ω bHat r v s)
      (ω r • cross3 (bHat r) (vB ω bHat r v t)) t := by
  have hfun : (fun s ↦ vB ω bHat r v s) = fun s ↦
      parComp (bHat r) v + Real.cos (ω r * s) • perpComp (bHat r) v +
        Real.sin (ω r * s) • cross3 (bHat r) (perpComp (bHat r) v) := by
    funext s; rw [vB_def, rotVec_eq_par_perp hb]
  rw [hfun]
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω r * s)) (-Real.sin (ω r * t) * ω r) t := by
    convert (Real.hasDerivAt_cos (ω r * t)).comp t ((hasDerivAt_id t).const_mul (ω r)) using 1
    · rfl
    · ring
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω r * s)) (Real.cos (ω r * t) * ω r) t := by
    convert (Real.hasDerivAt_sin (ω r * t)).comp t ((hasDerivAt_id t).const_mul (ω r)) using 1
    · rfl
    · ring
  have hd := ((hasDerivAt_const t (parComp (bHat r) v)).add
    (hcos.smul_const (perpComp (bHat r) v))).add
    (hsin.smul_const (cross3 (bHat r) (perpComp (bHat r) v)))
  rw [zero_add] at hd
  have hrhs : ω r • cross3 (bHat r) (vB ω bHat r v t) =
      (-Real.sin (ω r * t) * ω r) • perpComp (bHat r) v +
        (Real.cos (ω r * t) * ω r) • cross3 (bHat r) (perpComp (bHat r) v) := by
    rw [vB_def, rotVec_eq_par_perp hb, cross3_add_right, cross3_add_right,
      cross3_parComp, zero_add, cross3_smul_right, cross3_smul_right,
      cross3_perpComp, cross3_cross3_eq_neg_perpComp hb, smul_add, smul_smul, smul_smul,
      smul_neg, ← neg_smul, mul_comm (ω r) (Real.cos _), mul_comm (ω r) (Real.sin _),
      neg_mul, add_comm]
  rw [hrhs]
  convert hd using 1

/-- Exact ODE solution for fixed-position combined $\mathbf{E}$-$\mathbf{B}$ evolution
(Eq. (2.14)): $t \mapsto \mathbf{v}_B(\mathbf{r}, \mathbf{v}, t) + \mathbf{v}_F(\mathbf{r}, t)$
satisfies $\frac{d\mathbf{v}}{dt} = \omega(\mathbf{r})\hat{\mathbf{B}}(\mathbf{r}) \times
\mathbf{v} + \mathbf{a}(\mathbf{r})$. -/
theorem hasDerivAt_vB_add_vF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ vB ω bHat r v s + vF ω bHat a r s)
      (ω r • cross3 (bHat r) (vB ω bHat r v t + vF ω bHat a r t) + a r) t := by
  have hvB := hasDerivAt_vB (ω := ω) hb v t
  have hvF_fun : (fun s ↦ vF ω bHat a r s) = fun s ↦
      s • parComp (bHat r) (a r) +
        (1 / ω r) • ((1 - Real.cos (ω r * s)) • cross3 (bHat r) (perpComp (bHat r) (a r)) +
          Real.sin (ω r * s) • perpComp (bHat r) (a r)) := by
    funext s; exact vF_eq_par_perp hb hω s
  have hcos : HasDerivAt (fun s ↦ 1 - Real.cos (ω r * s)) (ω r * Real.sin (ω r * t)) t := by
    have h0 := (hasDerivAt_const t (1 : ℝ)).sub
      ((Real.hasDerivAt_cos (ω r * t)).comp t ((hasDerivAt_id t).const_mul (ω r)))
    convert h0 using 1
    · rfl
    · ring
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω r * s)) (ω r * Real.cos (ω r * t)) t := by
    convert (Real.hasDerivAt_sin (ω r * t)).comp t ((hasDerivAt_id t).const_mul (ω r)) using 1
    · rfl
    · ring
  have hvF_d : HasDerivAt (fun s ↦ vF ω bHat a r s)
      (parComp (bHat r) (a r) +
        (1 / ω r) • ((ω r * Real.sin (ω r * t)) • cross3 (bHat r) (perpComp (bHat r) (a r)) +
          (ω r * Real.cos (ω r * t)) • perpComp (bHat r) (a r))) t := by
    rw [hvF_fun]
    have h1 : HasDerivAt (fun s : ℝ ↦ s • parComp (bHat r) (a r)) (parComp (bHat r) (a r)) t := by
      simpa using (hasDerivAt_id t).smul_const (parComp (bHat r) (a r))
    exact h1.add (((hcos.smul_const _).add (hsin.smul_const _)).const_smul (1 / ω r))
  have hvF_rhs : parComp (bHat r) (a r) +
      (1 / ω r) • ((ω r * Real.sin (ω r * t)) • cross3 (bHat r) (perpComp (bHat r) (a r)) +
        (ω r * Real.cos (ω r * t)) • perpComp (bHat r) (a r)) =
      ω r • cross3 (bHat r) (vF ω bHat a r t) + a r := by
    rw [vF_eq_par_perp hb hω t, cross3_add_right, cross3_smul_right, cross3_parComp, smul_zero,
      zero_add, cross3_smul_right, cross3_add_right, cross3_smul_right, cross3_smul_right,
      cross3_perpComp, cross3_cross3_eq_neg_perpComp hb, smul_smul,
      mul_one_div_cancel hω, one_smul, smul_add, smul_smul, smul_smul, one_div,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hω, one_mul, one_mul, smul_neg]
    conv_rhs =>
      arg 2
      rw [← parComp_add_perpComp (bHat r) (a r)]
    rw [sub_smul, one_smul]
    abel
  rw [hvF_rhs] at hvF_d
  have hsum := hvB.add hvF_d
  have hrhs : ω r • cross3 (bHat r) (vB ω bHat r v t) +
      (ω r • cross3 (bHat r) (vF ω bHat a r t) + a r) =
      ω r • cross3 (bHat r) (vB ω bHat r v t + vF ω bHat a r t) + a r := by
    rw [← add_assoc, ← smul_add, ← cross3_add_right]
  rw [hrhs] at hsum
  exact hsum

end VelocityUpdates

/-! ### Lie Differential Operators on Phase Space (Eqs. (2.2)--(2.8) and (2.18)) -/

section LieOperators

/-- Kinetic Lie operator $T W(\mathbf{r}, \mathbf{v}) = \mathbf{v} \cdot \nabla_{\mathbf{r}} W$
(Eq. (2.3)). -/
@[nolint defsWithUnderscore]
noncomputable def lieT (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fun r' ↦ W (r', v)) r v

/-- Electric-force Lie operator $V_F W(\mathbf{r}, \mathbf{v}) = \mathbf{a}(\mathbf{r}) \cdot
\nabla_{\mathbf{v}} W$ (Eq. (2.4)). -/
@[nolint defsWithUnderscore]
noncomputable def lieVF (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fun v' ↦ W (r, v')) v (a r)

/-- Magnetic Lie operator $V_B W(\mathbf{r}, \mathbf{v}) =
\omega(\mathbf{r})(\hat{\mathbf{B}}(\mathbf{r}) \times \mathbf{v}) \cdot \nabla_{\mathbf{v}} W$
(Eq. (2.4)). -/
@[nolint defsWithUnderscore]
noncomputable def lieVB (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fun v' ↦ W (r, v')) v (ω r • cross3 (bHat r) v)

/-- Combined Lorentz Lie operator $V_{BF} W = V_B W + V_F W$ (Eq. (2.4)). -/
@[nolint defsWithUnderscore]
noncomputable def lieVBF (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lieVB ω bHat W r v + lieVF a W r v

theorem lieT_def (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    lieT W r v = fderiv ℝ (fun r' ↦ W (r', v)) r v := by
  rw [lieT]

theorem lieVF_def (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    lieVF a W r v = fderiv ℝ (fun v' ↦ W (r, v')) v (a r) := by
  rw [lieVF]

theorem lieVB_def (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    lieVB ω bHat W r v = fderiv ℝ (fun v' ↦ W (r, v')) v (ω r • cross3 (bHat r) v) := by
  rw [lieVB]

theorem lieVBF_def (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    lieVBF ω bHat a W r v = lieVB ω bHat W r v + lieVF a W r v := by
  rw [lieVBF]

/-- Eq. (2.2) evolution identity $\frac{d}{dt} W(\mathbf{r}(t), \mathbf{v}(t)) =
(T + V_{BF}) W(\mathbf{r}(t), \mathbf{v}(t))$ along any trajectory solving Eq. (2.1). -/
theorem hasDerivAt_comp_lorentzODE {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (ω (r t) • cross3 (bHat (r t)) (v t) + a (r t)) t)
    (hW : DifferentiableAt ℝ W (r t, v t)) :
    HasDerivAt (fun s ↦ W (r s, v s))
      (lieT W (r t) (v t) + lieVBF ω bHat a W (r t) (v t)) t := by
  have hcomp := hW.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk hr hv)
  have h1 : fderiv ℝ (fun r' ↦ W (r', v t)) (r t) =
      (fderiv ℝ W (r t, v t)).comp (ContinuousLinearMap.inl ℝ _ _) := by
    have ha : HasFDerivAt (fun r' ↦ W (r', v t))
        ((fderiv ℝ W (r t, v t)).comp (ContinuousLinearMap.inl ℝ _ _)) (r t) :=
      hW.hasFDerivAt.comp (r t) ((hasFDerivAt_id (r t)).prodMk (hasFDerivAt_const (v t) (r t)))
    exact ha.fderiv
  have h2 : fderiv ℝ (fun v' ↦ W (r t, v')) (v t) =
      (fderiv ℝ W (r t, v t)).comp (ContinuousLinearMap.inr ℝ _ _) := by
    have ha : HasFDerivAt (fun v' ↦ W (r t, v'))
        ((fderiv ℝ W (r t, v t)).comp (ContinuousLinearMap.inr ℝ _ _)) (v t) :=
      hW.hasFDerivAt.comp (v t) ((hasFDerivAt_const (r t) (v t)).prodMk (hasFDerivAt_id (v t)))
    exact ha.fderiv
  have heq : fderiv ℝ W (r t, v t) (v t, ω (r t) • cross3 (bHat (r t)) (v t) + a (r t)) =
      lieT W (r t) (v t) + lieVBF ω bHat a W (r t) (v t) := by
    rw [lieT_def, lieVBF_def, lieVB_def, lieVF_def, h1, h2]
    simp only [ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    ext <;> simp
  rwa [heq] at hcomp

/-- Action of $V_B$ on velocity coordinate projections (repaired Eq. (2.18)):
$(V_B v_i)(\mathbf{r}, \mathbf{v}) = \omega(\mathbf{r})(\hat{\mathbf{B}}(\mathbf{r}) \times
\mathbf{v})_i$. -/
theorem lieVB_coord (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (r v : EuclideanSpace ℝ (Fin 3)) :
    lieVB ω bHat (fun p ↦ p.2 i) r v = ω r * cross3 (bHat r) v i := by
  rw [lieVB_def]
  have hp : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin 3) ↦ v' i)
      (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i) v :=
    (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).hasFDerivAt
  rw [hp.fderiv, EuclideanSpace.coe_proj]
  change (ω r • cross3 (bHat r) v) i = ω r * cross3 (bHat r) v i
  rw [PiLp.smul_apply, smul_eq_mul]

/-- Iterated action of $V_B$ on velocity coordinates (repaired Eq. (2.18)):
$((V_B)^n v_i)(\mathbf{r}, \mathbf{v}) = \omega(\mathbf{r})^n
(\mathcal{C}^n \mathbf{v})_i$. -/
theorem lieVB_iterate_coord (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (n : ℕ) (r v : EuclideanSpace ℝ (Fin 3)) :
    ((fun (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) p ↦
        lieVB ω bHat W p.1 p.2)^[n] (fun p ↦ p.2 i)) (r, v) =
      ω r ^ n * ((cross3 (bHat r))^[n] v) i := by
  induction n generalizing v i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', lieVB_def]
    have hfun : (fun v' ↦ ((fun (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) p ↦
          lieVB ω bHat W p.1 p.2)^[n] (fun p ↦ p.2 i)) (r, v')) =
        fun v' ↦ ω r ^ n * ((cross3 (bHat r))^[n] v') i := by
      funext v'; exact ih i v'
    rw [hfun]
    have hlin_a : ∀ m (x y : EuclideanSpace ℝ (Fin 3)),
        (cross3 (bHat r))^[m] (x + y) =
          (cross3 (bHat r))^[m] x + (cross3 (bHat r))^[m] y := by
      intro m x y; induction m generalizing x y with
      | zero => simp
      | succ m ihm => simp only [Function.iterate_succ_apply', cross3_add_right, ihm]
    have hlin_s : ∀ m (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        (cross3 (bHat r))^[m] (c • x) = c • (cross3 (bHat r))^[m] x := by
      intro m c x; induction m generalizing x with
      | zero => simp
      | succ m ihm => simp only [Function.iterate_succ_apply', cross3_smul_right, ihm]
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      { toFun := fun v' ↦ ω r ^ n * ((cross3 (bHat r))^[n] v') i
        map_add' u₁ u₂ := by rw [hlin_a, PiLp.add_apply, mul_add]
        map_smul' c u := by
          simp only [hlin_s, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    let CL : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := L.toContinuousLinearMap
    have hCL : (fun v' ↦ ω r ^ n * ((cross3 (bHat r))^[n] v') i) = CL := rfl
    rw [hCL, CL.hasFDerivAt.fderiv]
    change ω r ^ n * ((cross3 (bHat r))^[n] (ω r • cross3 (bHat r) v)) i =
      ω r ^ (n + 1) * ((cross3 (bHat r))^[n + 1] v) i
    rw [hlin_s, PiLp.smul_apply, smul_eq_mul, Function.iterate_succ_apply, pow_succ]
    ring

/-- Action of $V_B$ on kinetic energy $\|\mathbf{v}\|^2$ vanishes identically (Eq. (2.11b)):
$V_B (\mathbf{v}^2) = 0$. -/
theorem lieVB_norm_sq (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) :
    lieVB ω bHat (fun p ↦ ‖p.2‖ ^ 2) r v = 0 := by
  rw [lieVB_def]
  have hd : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin 3) ↦ ‖v'‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ v).comp (ContinuousLinearMap.id ℝ _))) v :=
    (hasFDerivAt_id v).norm_sq
  rw [hd.fderiv]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    real_inner_smul_right]
  rw [inner_cross3_self, mul_zero, mul_zero]

end LieOperators

/-! ### Phase-Space Flow Maps (Eqs. (2.7), (2.8), (2.13), (2.14)) -/

section FlowMaps

/-- Position translation map $\exp(\Delta t T)(\mathbf{r}, \mathbf{v}) =
(\mathbf{r} + \Delta t\,\mathbf{v}, \mathbf{v})$ (Eq. (2.7)). -/
@[nolint defsWithUnderscore]
def flowT (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1 + dt • z.2, z.2)

/-- Electric-force translation map $\exp(\Delta t V_F)(\mathbf{r}, \mathbf{v}) =
(\mathbf{r}, \mathbf{v} + \Delta t\,\mathbf{a}(\mathbf{r}))$ (Eq. (2.8)). -/
@[nolint defsWithUnderscore]
def flowVF (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, z.2 + dt • a z.1)

/-- Magnetic rotation flow $\exp(\Delta t V_B^\phi)(\mathbf{r}, \mathbf{v}) =
(\mathbf{r}, \mathbf{v}_B^\phi(\mathbf{r}, \mathbf{v}, \Delta t))$ (Eq. (2.13)). -/
@[nolint defsWithUnderscore]
noncomputable def flowVB (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, vBGen ω bHat ϕ z.1 z.2 dt)

/-- Combined Lorentz flow $\exp(\Delta t V_{BF})(\mathbf{r}, \mathbf{v}) =
(\mathbf{r}, \mathbf{v}_B(\mathbf{r}, \mathbf{v}, \Delta t) +
\mathbf{v}_F(\mathbf{r}, \Delta t))$ (Eq. (2.14)). -/
@[nolint defsWithUnderscore]
noncomputable def flowVBF (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, vB ω bHat z.1 z.2 dt + vF ω bHat a z.1 dt)

theorem flowT_def (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowT dt z = (z.1 + dt • z.2, z.2) := by
  rw [flowT]

theorem flowVF_def (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowVF a dt z = (z.1, z.2 + dt • a z.1) := by
  rw [flowVF]

theorem flowVB_def (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowVB ω bHat ϕ dt z = (z.1, vBGen ω bHat ϕ z.1 z.2 dt) := by
  rw [flowVB]

theorem flowVBF_def (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowVBF ω bHat a dt z = (z.1, vB ω bHat z.1 z.2 dt + vF ω bHat a z.1 dt) := by
  rw [flowVBF]

@[simp] theorem flowT_apply (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    flowT dt (r, v) = (r + dt • v, v) := by
  rw [flowT_def]

@[simp] theorem flowVF_apply (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    flowVF a dt (r, v) = (r, v + dt • a r) := by
  rw [flowVF_def]

@[simp] theorem flowVB_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ϕ : ℝ → ℝ) (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    flowVB ω bHat ϕ dt (r, v) = (r, vBGen ω bHat ϕ r v dt) := by
  rw [flowVB_def]

@[simp] theorem flowVBF_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    flowVBF ω bHat a dt (r, v) = (r, vB ω bHat r v dt + vF ω bHat a r dt) := by
  rw [flowVBF_def]

theorem flowT_add (t₁ t₂ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowT t₁ (flowT t₂ z) = flowT (t₁ + t₂) z := by
  rcases z with ⟨r, v⟩
  simp only [flowT_apply, add_smul, add_assoc]
  rw [add_comm (t₂ • v) (t₁ • v)]

theorem flowT_zero (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowT 0 z = z := by
  rcases z with ⟨r, v⟩
  simp

theorem flowT_neg_flowT (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    flowT (-t) (flowT t z) = z := by
  rw [flowT_add, neg_add_cancel, flowT_zero]

theorem flowVB_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (ϕ : ℝ → ℝ) (dt : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(flowVB ω bHat ϕ dt z).2‖ = ‖z.2‖ := by
  rw [flowVB_def]; exact norm_vBGen hb ϕ z.1 z.2 dt

end FlowMaps

end Papers.arxiv_2109_01901
