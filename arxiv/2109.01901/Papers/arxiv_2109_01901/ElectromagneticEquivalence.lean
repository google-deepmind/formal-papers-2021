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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Electromagnetic Integrators `EM2` and Buneman–Boris Equivalence

Formalizes the first half of Section 6 (Eqs. (6.1)–(6.21)) of Chin and Cator
(`arXiv:2109.01901v2`) under standard Lean axioms:
- Second-order symmetric Lie-splitting electromagnetic integrators `EM2A` and `EM2B`
  (Eqs. (6.1)–(6.2)) and their exact phase-space `MeasurePreserving` and
  `NumericalAnalysis.IsVolumePreservingMap` volume preservation in arbitrary static fields.
- Buneman's $\mathbf{E} \times \mathbf{B}$ drift-subtracting velocity update `vBuneman` and
  `vBunemanFull` (Eqs. (6.3)–(6.8)), exact equivalence with $\mathbf{v}_B + \mathbf{v}_F$,
  small-$\Delta t$ Taylor remainder bound (Eq. (6.10)), and exact $1/\omega$ singularity
  cancellation under the Boris angle $\theta_B$ (Eq. (6.11)).
- Boris implicit midpoint inversion (`IsBorisImplicitMidpoint`, `borisImplicitLHS`,
  `borisImplicitRHS`, `borisImplicitInv`), Cayley / $[1/1]$ Padé identity (Eqs. (6.12)–(6.15)),
  Boris $\mathbf{E}$-$\mathbf{B}$ half-kick splitting `vBorisEBSplit`, three-way equivalence
  between Buneman drift subtraction, Boris implicit midpoint inversion, and Boris splitting
  (Eqs. (6.16)–(6.21)), and second-order general-angle splitting discrepancy (Eq. (6.19)).

## Main declarations
- `stepEM2A`, `stepEM2B`, `measurePreserving_stepEM2A`, `measurePreserving_stepEM2B`,
  `isVolumePreservingMap_stepEM2A`, `isVolumePreservingMap_stepEM2B`
- `exbDrift`, `vBuneman`, `vBunemanFull`, `vBuneman_perp_eq`,
  `vBunemanFull_eq_vB_add_vF`, `exbDrift_taylor_bound`, `exbDrift_borisAngle_nonsingular`
- `vBBoris`, `vFBoris`, `vBBoris_eq_vBGen_borisAngle`, `IsBorisImplicitMidpoint`,
  `borisImplicitLHS`, `borisImplicitRHS`, `borisImplicitInv`,
  `borisImplicitInv_comp_LHS`, `borisImplicitLHS_comp_Inv`,
  `borisImplicitInv_borisImplicitRHS_eq_rotVec`, `existsUnique_borisImplicitMidpoint`
- `vBorisEBSplit`, `boris_three_way_equivalence`, `generalEBSplit_taylor_bound`,
  `generalEBSplit_eq619_taylor_bound`, `generalEBSplit_discrepancy_lower_bound`,
  `generalEBSplit_ne_exact`

## Source correspondence
- `ManyborRevisedFinal.tex`, Section 6, Eqs. (6.1)–(6.21).

## Formalization Notes
- None in this module.
-/

public section

namespace Papers.arxiv_2109_01901

open MeasureTheory
open scoped EuclideanSpace RealInnerProductSpace

/-! ### Second-Order Electromagnetic Integrators `EM2A` and `EM2B` (Eqs. (6.1)–(6.2)) -/

section EM2Solvers

/-- Second-order velocity-first symmetric electromagnetic Lie integrator
$\mathcal{T}_{2A} = \exp(\frac{\Delta t}{2} V_{BF}) \exp(\Delta t T)
\exp(\frac{\Delta t}{2} V_{BF})$ (Eq. (6.1)). -/
@[nolint defsWithUnderscore]
noncomputable def stepEM2A (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  flowVBF ω bHat a (dt / 2) ∘ flowT dt ∘ flowVBF ω bHat a (dt / 2)

/-- Second-order position-first symmetric electromagnetic Lie integrator
$\mathcal{T}_{2B} = \exp(\frac{\Delta t}{2} T) \exp(\Delta t V_{BF})
\exp(\frac{\Delta t}{2} T)$ (Eq. (6.2)). -/
@[nolint defsWithUnderscore]
noncomputable def stepEM2B (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  flowT (dt / 2) ∘ flowVBF ω bHat a dt ∘ flowT (dt / 2)

theorem stepEM2A_def :
    stepEM2A = fun ω bHat a dt ↦
      flowVBF ω bHat a (dt / 2) ∘ flowT dt ∘ flowVBF ω bHat a (dt / 2) := by
  ext ω bHat a dt z <;> rw [stepEM2A]

@[simp] theorem stepEM2A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepEM2A ω bHat a dt (r, v) =
      let vHalf := vB ω bHat r v (dt / 2) + vF ω bHat a r (dt / 2)
      let r₁ := r + dt • vHalf
      (r₁, vB ω bHat r₁ vHalf (dt / 2) + vF ω bHat a r₁ (dt / 2)) := by
  rw [stepEM2A_def]; simp only [Function.comp_apply, flowVBF_apply, flowT_apply]

theorem stepEM2B_def :
    stepEM2B = fun ω bHat a dt ↦
      flowT (dt / 2) ∘ flowVBF ω bHat a dt ∘ flowT (dt / 2) := by
  ext ω bHat a dt z <;> rw [stepEM2B]

@[simp] theorem stepEM2B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepEM2B ω bHat a dt (r, v) =
      let rHalf := r + (dt / 2) • v
      let v₁ := vB ω bHat rHalf v dt + vF ω bHat a rHalf dt
      (rHalf + (dt / 2) • v₁, v₁) := by
  rw [stepEM2B_def]; simp only [Function.comp_apply, flowT_apply, flowVBF_apply]

/-- Exact phase-space Lebesgue `MeasurePreserving` property for `EM2A` in arbitrary static
fields (Eq. (6.1)). -/
theorem measurePreserving_stepEM2A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (stepEM2A ω bHat a dt) volume volume := by
  rw [stepEM2A_def]
  exact ((measurePreserving_flowVBF hb hω hb_meas ha (dt / 2)).comp
    (measurePreserving_flowT dt)).comp (measurePreserving_flowVBF hb hω hb_meas ha (dt / 2))

/-- Exact phase-space Lebesgue `MeasurePreserving` property for `EM2B` in arbitrary static
fields (Eq. (6.2)). -/
theorem measurePreserving_stepEM2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (stepEM2B ω bHat a dt) volume volume := by
  rw [stepEM2B_def]
  exact (measurePreserving_flowT (dt / 2)).comp
    ((measurePreserving_flowVBF hb hω hb_meas ha dt).comp (measurePreserving_flowT (dt / 2)))

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for `EM2A`. -/
theorem isVolumePreservingMap_stepEM2A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hω_ne : ∀ r, ω r ≠ 0)
    (hb_diff : Differentiable ℝ bHat) (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (stepEM2A ω bHat a dt)) := by
  rw [stepEM2A_def, liftToCoords_comp, liftToCoords_comp]
  exact ((isVolumePreservingMap_flowVBF hb hω hω_ne hb_diff ha_diff (dt / 2)).comp
    (isVolumePreservingMap_flowT dt)).comp
      (isVolumePreservingMap_flowVBF hb hω hω_ne hb_diff ha_diff (dt / 2))

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for `EM2B`. -/
theorem isVolumePreservingMap_stepEM2B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hω_ne : ∀ r, ω r ≠ 0)
    (hb_diff : Differentiable ℝ bHat) (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (stepEM2B ω bHat a dt)) := by
  rw [stepEM2B_def, liftToCoords_comp, liftToCoords_comp]
  exact (isVolumePreservingMap_flowT (dt / 2)).comp
    ((isVolumePreservingMap_flowVBF hb hω hω_ne hb_diff ha_diff dt).comp
      (isVolumePreservingMap_flowT (dt / 2)))

end EM2Solvers

/-! ### Buneman Drift-Subtracting Update and Equivalence with $\mathbf{v}_B + \mathbf{v}_F$ -/

section BunemanDrift

/-- The $\mathbf{E} \times \mathbf{B}$ drift velocity
$\mathbf{u}(\mathbf{r}) = \frac{1}{\omega(\mathbf{r})} \hat{\mathbf{B}}(\mathbf{r}) \times
\mathbf{a}(\mathbf{r})$ (Eq. (6.3)). -/
@[nolint defsWithUnderscore]
noncomputable def exbDrift (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / ω r) • cross3 (bHat r) (a r)

theorem exbDrift_def :
    exbDrift = fun ω bHat a r ↦ (1 / ω r) • cross3 (bHat r) (a r) := by
  ext ω bHat a r i; rw [exbDrift]

@[simp] theorem exbDrift_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    exbDrift ω bHat a r = (1 / ω r) • cross3 (bHat r) (a r) := by
  rw [exbDrift]

/-- Buneman's drift-subtracting perpendicular velocity update
$\mathbf{v}_1 = R(\hat{\mathbf{B}}, \psi)[\mathbf{v}_0 - \mathbf{u}_D] + \mathbf{u}_D$
(Eqs. (6.5)–(6.6)). -/
@[nolint defsWithUnderscore]
noncomputable def vBuneman (ψ : ℝ) (bHat uD v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  rotVec bHat ψ (v - uD) + uD

theorem vBuneman_def :
    vBuneman = fun ψ bHat uD v ↦ rotVec bHat ψ (v - uD) + uD := by
  ext ψ bHat uD v i; rw [vBuneman]

@[simp] theorem vBuneman_apply (ψ : ℝ) (bHat uD v : EuclideanSpace ℝ (Fin 3)) :
    vBuneman ψ bHat uD v = rotVec bHat ψ (v - uD) + uD := by
  rw [vBuneman]

/-- Full Buneman velocity update including the parallel acceleration impulse
$\Delta t\,\mathbf{a}_\parallel$ (Eqs. (6.7)–(6.8)). -/
@[nolint defsWithUnderscore]
noncomputable def vBunemanFull (ψ : ℝ) (bHat a uD : EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  dt • parComp bHat a + rotVec bHat ψ (v - uD) + uD

theorem vBunemanFull_def :
    vBunemanFull = fun ψ bHat a uD dt v ↦
      dt • parComp bHat a + rotVec bHat ψ (v - uD) + uD := by
  ext ψ bHat a uD dt v i; rw [vBunemanFull]

@[simp] theorem vBunemanFull_apply (ψ : ℝ) (bHat a uD : EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    vBunemanFull ψ bHat a uD dt v =
      dt • parComp bHat a + rotVec bHat ψ (v - uD) + uD := by
  rw [vBunemanFull]

/-- Algebraic expansion of Buneman's drift-subtracting update for
$\mathbf{a} \perp \hat{\mathbf{B}}$ and arbitrary rotation angle $\psi$ (Eqs. (6.7)–(6.8)). -/
theorem vBuneman_perp_eq {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (_hω : ω r ≠ 0)
    (ha : ⟪bHat r, a r⟫ = 0) (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    vBuneman ψ (bHat r) (exbDrift ω bHat a r) v =
      rotVec (bHat r) ψ v +
        (1 / ω r) • ((1 - Real.cos ψ) • cross3 (bHat r) (a r) + Real.sin ψ • a r) := by
  set b := bHat r
  set a₀ := a r
  set u := exbDrift ω bHat a r
  have hbu : cross3 b u = -((1 / ω r) • a₀) := by
    dsimp [u]
    rw [exbDrift_apply, cross3_smul_right, cross3_cross3_of_inner_eq_zero hb ha, smul_neg]
  have hrot_u : rotVec b ψ u =
      u - ((1 / ω r) * Real.sin ψ) • a₀ - ((1 / ω r) * (1 - Real.cos ψ)) • cross3 b a₀ := by
    rw [rotVec_def, hbu, cross3_neg_right, cross3_smul_right, smul_neg, smul_neg, smul_smul,
      smul_smul, mul_comm (Real.sin ψ), mul_comm (1 - Real.cos ψ), ← sub_eq_add_neg,
      ← sub_eq_add_neg]
  have hsub : v - u = v + (-1 : ℝ) • u := by rw [neg_one_smul, sub_eq_add_neg]
  rw [vBuneman_apply, hsub, rotVec_add_vec, rotVec_smul_vec, neg_one_smul, hrot_u]
  have hu_cancel : -(u - ((1 / ω r) * Real.sin ψ) • a₀ -
      ((1 / ω r) * (1 - Real.cos ψ)) • cross3 b a₀) + u =
      (1 / ω r) • ((1 - Real.cos ψ) • cross3 b a₀ + Real.sin ψ • a₀) := by
    rw [smul_add, smul_smul, smul_smul]; abel
  rw [add_assoc, hu_cancel]

/-- Full equivalence between Buneman's drift-subtracting update at $\psi = \omega(\mathbf{r})
\Delta t$ and $\mathbf{v}_B + \mathbf{v}_F$ for arbitrary $\mathbf{v}, \mathbf{a}$
(Eqs. (6.7)–(6.8)). -/
theorem vBunemanFull_eq_vB_add_vF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vBunemanFull (ω r * dt) (bHat r) (a r) (exbDrift ω bHat a r) dt v =
      vB ω bHat r v dt + vF ω bHat a r dt := by
  let aPerpFn : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun r' ↦ perpComp (bHat r') (a r')
  have hu_eq : exbDrift ω bHat a r = exbDrift ω bHat aPerpFn r := by simp [exbDrift_apply, aPerpFn]
  have hperp := vBuneman_perp_eq (ω := ω) (bHat := bHat) (a := aPerpFn) hb hω
    (inner_b_perpComp hb (a r)) (ω r * dt) v
  rw [vBunemanFull_apply, add_assoc]
  have hbun : rotVec (bHat r) (ω r * dt) (v - exbDrift ω bHat a r) + exbDrift ω bHat a r =
      vBuneman (ω r * dt) (bHat r) (exbDrift ω bHat aPerpFn r) v := by
    rw [hu_eq, vBuneman_apply]
  rw [hbun, hperp, ← vB_def, vF_eq_par_perp hb hω dt]
  dsimp [aPerpFn]; abel

private lemma nonneg_of_deriv_sign {φ φ' : ℝ → ℝ} (h0 : φ 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt φ (φ' x) x)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ' x) (hneg : ∀ x : ℝ, x ≤ 0 → φ' x ≤ 0) (t : ℝ) :
    0 ≤ φ t := by
  rcases le_total 0 t with ht | ht
  · have hmono : MonotoneOn φ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
          rw [interior_Ici] at hy; rw [(hd y).deriv]; exact hpos y hy.le
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht; rwa [h0] at h
  · have hanti : AntitoneOn φ (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
          rw [interior_Iic] at hy; rw [(hd y).deriv]; exact hneg y hy.le
    have h := hanti ht (Set.mem_Iic.mpr le_rfl) ht; rwa [h0] at h

private lemma hasDerivAt_poly_term (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ n / c) (n * x ^ (n - 1) / c) x := by
  simpa using (hasDerivAt_pow n x).div_const c

private lemma cos_ge_one_sub_sq_div_two (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t :=
  sub_nonneg.mp <| nonneg_of_deriv_sign (φ := fun x ↦ Real.cos x - (1 - x ^ 2 / 2)) (by norm_num)
    (fun x ↦ (Real.hasDerivAt_cos x).sub
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_poly_term 2 2 x)))
    (fun x hx ↦ by
      have hs := Real.sin_le hx
      simp only [Nat.cast_ofNat]
      linarith)
    (fun x hx ↦ by
      have hs := Real.sin_le (by linarith : 0 ≤ -x)
      rw [Real.sin_neg] at hs
      simp only [Nat.cast_ofNat]
      linarith) t

private lemma sin_sub_cubic_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.sin y - (y - y ^ 3 / 6))
      (Real.cos x - (1 - x ^ 2 / 2)) x := fun x ↦ by
    convert (Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id' x).sub (hasDerivAt_poly_term 3 6 x)) using 1; ring
  have hm : Monotone (fun y : ℝ ↦ Real.sin y - (y - y ^ 3 / 6)) :=
    monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ by
      rw [(hd x).deriv, sub_nonneg]; exact cos_ge_one_sub_sq_div_two x
  simpa using hm ht

private lemma sin_sub_id_bound (t : ℝ) : |Real.sin t - t| ≤ |t| ^ 3 / 6 := by
  rcases le_total 0 t with hge | hle
  · have hlow := sin_sub_cubic_nonneg hge; have hup := Real.sin_le hge
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hge]; linarith
  · have hlow := sin_sub_cubic_nonneg (t := -t) (by linarith)
    have hup := Real.sin_le (by linarith : 0 ≤ -t)
    rw [Real.sin_neg] at hlow hup; rw [abs_of_nonneg (by linarith), abs_of_nonpos hle]
    have hp3 : (-t) ^ 3 = -(t ^ 3) := by ring
    rw [hp3]; linarith

private lemma cos_taylor_four (t : ℝ) :
    0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t ∧
      (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t ≤ t ^ 6 / 720 := by
  let f : ℝ → ℝ := fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.sin x - (x - x ^ 3 / 6)) x := fun x ↦ by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_poly_term 2 2 x)).add
      (hasDerivAt_poly_term 4 24 x)).sub (Real.hasDerivAt_cos x) using 1; ring
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := nonneg_of_deriv_sign hf0 hf_deriv
    (fun _ hy ↦ sin_sub_cubic_nonneg hy)
    (fun y hy ↦ by
      have hpos := sin_sub_cubic_nonneg (t := -y) (by linarith)
      rw [Real.sin_neg] at hpos; linarith)
  let g : ℝ → ℝ := fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (f x) x := fun x ↦ by
    convert (((hasDerivAt_id' x).sub (hasDerivAt_poly_term 3 6 x)).add
      (hasDerivAt_poly_term 5 120 x)).sub (Real.hasDerivAt_sin x) using 1; dsimp [f]; ring
  have hg_mono : Monotone g :=
    monotone_of_deriv_nonneg (fun x ↦ (hg_deriv x).differentiableAt) fun x ↦ by
      rw [(hg_deriv x).deriv]; exact hf_nonneg x
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  have hh_nonneg : 0 ≤ t ^ 6 / 720 - f t :=
    nonneg_of_deriv_sign (φ := fun x ↦ x ^ 6 / 720 - f x) (by dsimp [f]; norm_num)
      (fun x ↦ (hasDerivAt_poly_term 6 720 x).sub (hf_deriv x))
      (fun y hy ↦ by
        have hgy := hg_mono hy; rw [hg0] at hgy; dsimp [g] at hgy
        simp only [Nat.cast_ofNat]; linarith)
      (fun y hy ↦ by
        have hgy := hg_mono hy; rw [hg0] at hgy; dsimp [g] at hgy
        simp only [Nat.cast_ofNat]; linarith) t
  exact ⟨hf_nonneg t, sub_nonneg.mp hh_nonneg⟩

private lemma sin_taylor_five (t : ℝ) :
    |Real.sin t - (t - t ^ 3 / 6)| ≤ |t| ^ 5 / 120 := by
  let g : ℝ → ℝ := fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := fun x ↦ by
    convert (((hasDerivAt_id' x).sub (hasDerivAt_poly_term 3 6 x)).add
      (hasDerivAt_poly_term 5 120 x)).sub (Real.hasDerivAt_sin x) using 1; ring
  have hg_mono : Monotone g :=
    monotone_of_deriv_nonneg (fun x ↦ (hg_deriv x).differentiableAt) fun x ↦ by
      rw [(hg_deriv x).deriv]; exact (cos_taylor_four x).1
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  rcases le_total 0 t with ht | ht
  · have h1 := sin_sub_cubic_nonneg ht; have h2 : 0 ≤ g t := hg0 ▸ hg_mono ht
    rw [abs_of_nonneg h1, abs_of_nonneg ht]; dsimp [g] at h2; linarith
  · have hpos := sin_sub_cubic_nonneg (t := -t) (by linarith); rw [Real.sin_neg] at hpos
    have h2 : g t ≤ 0 := hg0 ▸ hg_mono ht
    rw [abs_of_nonpos (by linarith), abs_of_nonpos ht]
    have hp5 : (-t) ^ 5 = -(t ^ 5) := by ring
    rw [hp5]; dsimp [g] at h2; linarith

/-- Small-$\Delta t$ Taylor remainder bound for the $\mathbf{E} \times \mathbf{B}$ drift term
(Eq. (6.10)): for $|\theta| \le 1$ ($\theta = \omega(\mathbf{r}) \Delta t \ne 0$). -/
theorem exbDrift_taylor_bound {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0) {dt : ℝ}
    (hθ_ne : ω r * dt ≠ 0) (hθ_le : |ω r * dt| ≤ 1) :
    let θ := ω r * dt
    let aPerp := perpComp (bHat r) (a r)
    ‖(1 / ω r) • ((1 - Real.cos θ) • cross3 (bHat r) aPerp + Real.sin θ • aPerp) -
      dt • ((θ * (1 / 2 - θ ^ 2 / 24)) • cross3 (bHat r) aPerp +
        (1 - θ ^ 2 / 6) • aPerp)‖ ≤
      |dt| * (|θ| ^ 4 / 24 + |θ| ^ 4 / 120) * ‖aPerp‖ := by
  dsimp only
  set θ := ω r * dt
  set aPerp := perpComp (bHat r) (a r)
  have hθ_abs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
  have hdt : dt ≠ 0 := right_ne_zero_of_mul hθ_ne
  have hdiff : (1 / ω r) • ((1 - Real.cos θ) • cross3 (bHat r) aPerp + Real.sin θ • aPerp) -
      dt • ((θ * (1 / 2 - θ ^ 2 / 24)) • cross3 (bHat r) aPerp + (1 - θ ^ 2 / 6) • aPerp) =
      (dt * (((1 - θ ^ 2 / 2 + θ ^ 4 / 24) - Real.cos θ) / θ)) • cross3 (bHat r) aPerp +
        (dt * ((Real.sin θ - (θ - θ ^ 3 / 6)) / θ)) • aPerp := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have hc1 : (1 / ω r) * (1 - Real.cos θ) - dt * (θ * (1 / 2 - θ ^ 2 / 24)) =
        dt * (((1 - θ ^ 2 / 2 + θ ^ 4 / 24) - Real.cos θ) / θ) := by
      dsimp [θ]; field_simp [hω, hdt]; ring
    have hc2 : (1 / ω r) * Real.sin θ - dt * (1 - θ ^ 2 / 6) =
        dt * ((Real.sin θ - (θ - θ ^ 3 / 6)) / θ) := by
      dsimp [θ]; field_simp [hω, hdt]
    rw [← hc1, ← hc2, sub_smul, sub_smul]; abel
  have hnorm_cross : ‖cross3 (bHat r) aPerp‖ = ‖aPerp‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_cross3_perp hb]
    dsimp [aPerp]; rw [perpComp_def, parComp_def, inner_b_perpComp hb, zero_smul, sub_zero]
  have hcos_b := cos_taylor_four θ
  have hb1 : |((1 - θ ^ 2 / 2 + θ ^ 4 / 24) - Real.cos θ) / θ| ≤ |θ| ^ 4 / 24 := by
    rw [abs_div, abs_of_nonneg hcos_b.1, div_le_iff₀ hθ_abs_pos]
    have hpow : |θ| ^ 4 / 24 * |θ| = |θ| ^ 5 / 24 := by ring
    have h6 : θ ^ 6 = |θ| ^ 6 := by
      calc θ ^ 6 = (θ ^ 2) ^ 3 := by ring
        _ = (|θ| ^ 2) ^ 3 := by rw [sq_abs]
        _ = |θ| ^ 6 := by ring
    have hle5 : |θ| ^ 6 ≤ |θ| ^ 5 := by
      rw [show |θ| ^ 6 = |θ| ^ 5 * |θ| by ring]; nlinarith [pow_nonneg (abs_nonneg θ) 5]
    rw [hpow]; linarith [hcos_b.2]
  have hb2 : |(Real.sin θ - (θ - θ ^ 3 / 6)) / θ| ≤ |θ| ^ 4 / 120 := by
    rw [abs_div, div_le_iff₀ hθ_abs_pos, show |θ| ^ 4 / 120 * |θ| = |θ| ^ 5 / 120 by ring]
    exact sin_taylor_five θ
  rw [hdiff]
  calc ‖(dt * (((1 - θ ^ 2 / 2 + θ ^ 4 / 24) - Real.cos θ) / θ)) • cross3 (bHat r) aPerp +
        (dt * ((Real.sin θ - (θ - θ ^ 3 / 6)) / θ)) • aPerp‖
      ≤ ‖(dt * (((1 - θ ^ 2 / 2 + θ ^ 4 / 24) - Real.cos θ) / θ)) • cross3 (bHat r) aPerp‖ +
          ‖(dt * ((Real.sin θ - (θ - θ ^ 3 / 6)) / θ)) • aPerp‖ := norm_add_le _ _
    _ = |dt| * |((1 - θ ^ 2 / 2 + θ ^ 4 / 24) - Real.cos θ) / θ| * ‖aPerp‖ +
          |dt| * |(Real.sin θ - (θ - θ ^ 3 / 6)) / θ| * ‖aPerp‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          hnorm_cross]
    _ ≤ |dt| * (|θ| ^ 4 / 24) * ‖aPerp‖ + |dt| * (|θ| ^ 4 / 120) * ‖aPerp‖ := by gcongr
    _ = |dt| * (|θ| ^ 4 / 24 + |θ| ^ 4 / 120) * ‖aPerp‖ := by ring

end BunemanDrift

/-! ### Singularity Cancellation under Boris Angle $\theta_B$ (Eq. (6.11)) -/

section BorisSingularityCancellation

/-- Exact $1/\omega$ singularity cancellation in Buneman's drift term when rotated by the Boris
angle $\theta_B(\theta) = 2\arctan(\theta/2)$ (Eq. (6.11)). -/
theorem exbDrift_borisAngle_nonsingular {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hω : ω r ≠ 0) (dt : ℝ) :
    let θ := ω r * dt
    (1 / ω r) • ((1 - Real.cos (borisAngle θ)) • cross3 (bHat r) (a r) +
      Real.sin (borisAngle θ) • a r) =
      dt • (((θ / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (a r) +
        (1 / (1 + θ ^ 2 / 4)) • a r) := by
  dsimp only
  set θ := ω r * dt
  have hpos : (1 + θ ^ 2 / 4) ≠ 0 := by positivity
  rw [cos_borisAngle, sin_borisAngle, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul]
  have hc1 : (1 / ω r) * (1 - (1 - θ ^ 2 / 4) / (1 + θ ^ 2 / 4)) =
      dt * ((θ / 2) / (1 + θ ^ 2 / 4)) := by
    dsimp [θ]; field_simp [hω, hpos]; ring
  have hc2 : (1 / ω r) * (θ / (1 + θ ^ 2 / 4)) = dt * (1 / (1 + θ ^ 2 / 4)) := by
    dsimp [θ]; field_simp [hω, hpos]
  rw [hc1, hc2]

end BorisSingularityCancellation

/-! ### Boris Implicit Midpoint Inversion, Cayley Form, and 3-Way Equivalence -/

section BorisImplicitAndEquivalence

/-- Boris's explicit rational magnetic velocity update $\mathbf{v}_B^B(\mathbf{r}, \mathbf{v},
\Delta t)$ (Eq. (6.20)). -/
@[nolint defsWithUnderscore]
noncomputable def vBBoris (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let θ := ω r * dt
  v + ((θ / (1 + θ ^ 2 / 4)) • cross3 (bHat r) v +
    ((θ ^ 2 / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (cross3 (bHat r) v))

theorem vBBoris_def :
    vBBoris = fun ω bHat r v dt ↦
      let θ := ω r * dt
      v + ((θ / (1 + θ ^ 2 / 4)) • cross3 (bHat r) v +
        ((θ ^ 2 / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (cross3 (bHat r) v)) := by
  ext ω bHat r v dt i; rw [vBBoris]

@[simp] theorem vBBoris_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vBBoris ω bHat r v dt =
      let θ := ω r * dt
      v + ((θ / (1 + θ ^ 2 / 4)) • cross3 (bHat r) v +
        ((θ ^ 2 / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (cross3 (bHat r) v)) := by
  rw [vBBoris]

/-- Boris's explicit rational electric impulse update $\mathbf{v}_F^B(\mathbf{r}, \Delta t)$
(Eq. (6.21)). -/
@[nolint defsWithUnderscore]
noncomputable def vFBoris (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let θ := ω r * dt
  dt • (a r + (((θ / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (a r) +
    ((θ ^ 2 / 4) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (cross3 (bHat r) (a r))))

theorem vFBoris_def :
    vFBoris = fun ω bHat a r dt ↦
      let θ := ω r * dt
      dt • (a r + (((θ / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (a r) +
        ((θ ^ 2 / 4) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (cross3 (bHat r) (a r)))) := by
  ext ω bHat a r dt i; rw [vFBoris]

@[simp] theorem vFBoris_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vFBoris ω bHat a r dt =
      let θ := ω r * dt
      dt • (a r + (((θ / 2) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (a r) +
        ((θ ^ 2 / 4) / (1 + θ ^ 2 / 4)) • cross3 (bHat r) (cross3 (bHat r) (a r)))) := by
  rw [vFBoris]

/-- Equivalence of Boris's rational magnetic velocity update `vBBoris` with Rodrigues rotation at
the Boris angle $\theta_B = 2\arctan(\theta/2)$ (Eq. (6.20)). -/
theorem vBBoris_eq_vBGen_borisAngle (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vBBoris ω bHat r v dt = vBGen ω bHat borisAngle r v dt := by
  rw [vBBoris_apply, vBGen_def, rotVec_def]
  dsimp only
  set θ := ω r * dt
  have hpos : (1 + θ ^ 2 / 4) ≠ 0 := by positivity
  have hcos : 1 - Real.cos (borisAngle θ) = (θ ^ 2 / 2) / (1 + θ ^ 2 / 4) := by
    rw [cos_borisAngle]; field_simp [hpos]; ring
  rw [sin_borisAngle, hcos, add_assoc]

/-- Boris's implicit midpoint velocity relation
$\mathbf{v}_1 - \mathbf{v}_0 = \frac{1}{2}\theta \hat{\mathbf{B}} \times (\mathbf{v}_1 +
\mathbf{v}_0) + \Delta t\,\mathbf{a}$ (Eq. (6.12)). -/
@[nolint defsWithUnderscore]
def IsBorisImplicitMidpoint (bHat a : EuclideanSpace ℝ (Fin 3)) (θ dt : ℝ)
    (v₀ v₁ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  v₁ - v₀ = (θ / 2) • cross3 bHat (v₁ + v₀) + dt • a

theorem isBorisImplicitMidpoint_def (bHat a : EuclideanSpace ℝ (Fin 3)) (θ dt : ℝ)
    (v₀ v₁ : EuclideanSpace ℝ (Fin 3)) :
    IsBorisImplicitMidpoint bHat a θ dt v₀ v₁ =
      (v₁ - v₀ = (θ / 2) • cross3 bHat (v₁ + v₀) + dt • a) := by
  rw [IsBorisImplicitMidpoint]

@[simp] theorem isBorisImplicitMidpoint_iff (bHat a : EuclideanSpace ℝ (Fin 3)) (θ dt : ℝ)
    (v₀ v₁ : EuclideanSpace ℝ (Fin 3)) :
    IsBorisImplicitMidpoint bHat a θ dt v₀ v₁ ↔
      v₁ - v₀ = (θ / 2) • cross3 bHat (v₁ + v₀) + dt • a :=
  Iff.rfl

/-- Left-hand-side Boris operator $(I - \frac{1}{2}\theta \mathcal{C})\mathbf{v}$ (Eq. (6.13)). -/
@[nolint defsWithUnderscore]
noncomputable def borisImplicitLHS (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := v - (θ / 2) • cross3 bHat v
  map_add' u v := by rw [cross3_add_right, smul_add]; abel
  map_smul' c v := by
    rw [cross3_smul_right, smul_sub, smul_comm (θ / 2) c]
    simp only [RingHom.id_apply]

theorem borisImplicitLHS_def (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    borisImplicitLHS bHat θ =
      { toFun := fun v ↦ v - (θ / 2) • cross3 bHat v
        map_add' := fun u v ↦ by rw [cross3_add_right, smul_add]; abel
        map_smul' := fun c v ↦ by
          rw [cross3_smul_right, smul_sub, smul_comm (θ / 2) c]
          simp only [RingHom.id_apply] } := by
  rw [borisImplicitLHS]

@[simp] theorem borisImplicitLHS_apply (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    borisImplicitLHS bHat θ v = v - (θ / 2) • cross3 bHat v := by
  rw [borisImplicitLHS]; rfl

/-- Right-hand-side Boris operator $(I + \frac{1}{2}\theta \mathcal{C})\mathbf{v}$ (Eq. (6.13)). -/
@[nolint defsWithUnderscore]
noncomputable def borisImplicitRHS (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := v + (θ / 2) • cross3 bHat v
  map_add' u v := by rw [cross3_add_right, smul_add]; abel
  map_smul' c v := by
    rw [cross3_smul_right, smul_add, smul_comm (θ / 2) c]
    simp only [RingHom.id_apply]

theorem borisImplicitRHS_def (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    borisImplicitRHS bHat θ =
      { toFun := fun v ↦ v + (θ / 2) • cross3 bHat v
        map_add' := fun u v ↦ by rw [cross3_add_right, smul_add]; abel
        map_smul' := fun c v ↦ by
          rw [cross3_smul_right, smul_add, smul_comm (θ / 2) c]
          simp only [RingHom.id_apply] } := by
  rw [borisImplicitRHS]

@[simp] theorem borisImplicitRHS_apply (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    borisImplicitRHS bHat θ v = v + (θ / 2) • cross3 bHat v := by
  rw [borisImplicitRHS]; rfl

/-- Explicit inverse $(I - \frac{1}{2}\theta \mathcal{C})^{-1}$ on all of $\mathbb{R}^3$ via
$\mathcal{C}^3 = -\mathcal{C}$ (Eq. (6.14)). -/
@[nolint defsWithUnderscore]
noncomputable def borisImplicitInv (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun w := (1 / (1 + θ ^ 2 / 4)) •
    ((1 + θ ^ 2 / 4) • w + (θ / 2) • cross3 bHat w +
      (θ ^ 2 / 4) • cross3 bHat (cross3 bHat w))
  map_add' u v := by
    rw [cross3_add_right, cross3_add_right, smul_add (1 + θ ^ 2 / 4),
      smul_add (θ / 2), smul_add (θ ^ 2 / 4), ← smul_add (1 / (1 + θ ^ 2 / 4))]
    congr 1; abel_nf
  map_smul' c w := by
    rw [cross3_smul_right, cross3_smul_right]
    simp only [RingHom.id_apply]
    rw [smul_comm c (1 / (1 + θ ^ 2 / 4))]
    congr 1
    rw [smul_add, smul_add, smul_comm c (1 + θ ^ 2 / 4), smul_comm c (θ / 2),
      smul_comm c (θ ^ 2 / 4)]

theorem borisImplicitInv_def (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    borisImplicitInv bHat θ =
      { toFun := fun w ↦ (1 / (1 + θ ^ 2 / 4)) •
          ((1 + θ ^ 2 / 4) • w + (θ / 2) • cross3 bHat w +
            (θ ^ 2 / 4) • cross3 bHat (cross3 bHat w))
        map_add' := fun u v ↦ by
          rw [cross3_add_right, cross3_add_right, smul_add (1 + θ ^ 2 / 4),
            smul_add (θ / 2), smul_add (θ ^ 2 / 4), ← smul_add (1 / (1 + θ ^ 2 / 4))]
          congr 1; abel_nf
        map_smul' := fun c w ↦ by
          rw [cross3_smul_right, cross3_smul_right]
          simp only [RingHom.id_apply]
          rw [smul_comm c (1 / (1 + θ ^ 2 / 4))]
          congr 1
          rw [smul_add, smul_add, smul_comm c (1 + θ ^ 2 / 4), smul_comm c (θ / 2),
            smul_comm c (θ ^ 2 / 4)] } := by
  rw [borisImplicitInv]

@[simp] theorem borisImplicitInv_apply (bHat : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    borisImplicitInv bHat θ w =
      (1 / (1 + θ ^ 2 / 4)) •
        ((1 + θ ^ 2 / 4) • w + (θ / 2) • cross3 bHat w +
          (θ ^ 2 / 4) • cross3 bHat (cross3 bHat w)) := by
  rw [borisImplicitInv]; rfl

/-- Left inverse identity $(I - \frac{1}{2}\theta \mathcal{C})^{-1}(I - \frac{1}{2}\theta
\mathcal{C})\mathbf{v} = \mathbf{v}$ on all of $\mathbb{R}^3$ (Eq. (6.14)). -/
theorem borisImplicitInv_comp_LHS {bHat : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    borisImplicitInv bHat θ (borisImplicitLHS bHat θ v) = v := by
  have hpos : (1 + θ ^ 2 / 4) ≠ 0 := by positivity
  rw [borisImplicitLHS_apply, borisImplicitInv_apply, cross3_sub_right, cross3_sub_right,
    cross3_smul_right, cross3_smul_right,
    cross3_cube_eq_neg hb, smul_neg, smul_sub (1 + θ ^ 2 / 4), smul_sub (θ / 2),
    sub_neg_eq_add, smul_add (θ ^ 2 / 4), smul_smul, smul_smul, smul_smul]
  have hcollect : (1 + θ ^ 2 / 4) • v - ((1 + θ ^ 2 / 4) * (θ / 2)) • cross3 bHat v +
      ((θ / 2) • cross3 bHat v - ((θ / 2) * (θ / 2)) • cross3 bHat (cross3 bHat v)) +
      ((θ ^ 2 / 4) • cross3 bHat (cross3 bHat v) +
        ((θ ^ 2 / 4) * (θ / 2)) • cross3 bHat v) =
      (1 + θ ^ 2 / 4) • v := by
    have hc1 : -((1 + θ ^ 2 / 4) * (θ / 2)) + θ / 2 + (θ ^ 2 / 4) * (θ / 2) = 0 := by ring
    have hc2 : -((θ / 2) * (θ / 2)) + θ ^ 2 / 4 = 0 := by ring
    calc _ = (1 + θ ^ 2 / 4) • v +
            (-((1 + θ ^ 2 / 4) * (θ / 2)) + θ / 2 + (θ ^ 2 / 4) * (θ / 2)) • cross3 bHat v +
            (-((θ / 2) * (θ / 2)) + θ ^ 2 / 4) • cross3 bHat (cross3 bHat v) := by
          simp only [add_smul, neg_smul]; abel_nf
      _ = (1 + θ ^ 2 / 4) • v := by rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero]
  rw [hcollect, smul_smul, one_div_mul_cancel hpos, one_smul]

/-- Right inverse identity $(I - \frac{1}{2}\theta \mathcal{C})(I - \frac{1}{2}\theta
\mathcal{C})^{-1}\mathbf{w} = \mathbf{w}$ on all of $\mathbb{R}^3$ (Eq. (6.14)). -/
theorem borisImplicitLHS_comp_Inv {bHat : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat‖ = 1) (θ : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    borisImplicitLHS bHat θ (borisImplicitInv bHat θ w) = w := by
  have hpos : (1 + θ ^ 2 / 4) ≠ 0 := by positivity
  rw [borisImplicitInv_apply, borisImplicitLHS_apply, cross3_smul_right, smul_smul,
    mul_comm (θ / 2), ← smul_smul, ← smul_sub, cross3_add_right, cross3_add_right,
    cross3_smul_right, cross3_smul_right, cross3_smul_right, cross3_cube_eq_neg hb, smul_neg,
    smul_add, smul_add, smul_neg, smul_smul, smul_smul, smul_smul, ← sub_eq_add_neg]
  have hcollect : (1 + θ ^ 2 / 4) • w + (θ / 2) • cross3 bHat w +
      (θ ^ 2 / 4) • cross3 bHat (cross3 bHat w) -
      (((θ / 2) * (1 + θ ^ 2 / 4)) • cross3 bHat w +
        ((θ / 2) * (θ / 2)) • cross3 bHat (cross3 bHat w) -
        ((θ / 2) * (θ ^ 2 / 4)) • cross3 bHat w) =
      (1 + θ ^ 2 / 4) • w := by
    have hc1 : θ / 2 - (θ / 2) * (1 + θ ^ 2 / 4) + (θ / 2) * (θ ^ 2 / 4) = 0 := by ring
    have hc2 : θ ^ 2 / 4 - (θ / 2) * (θ / 2) = 0 := by ring
    calc _ = (1 + θ ^ 2 / 4) • w +
            (θ / 2 - (θ / 2) * (1 + θ ^ 2 / 4) + (θ / 2) * (θ ^ 2 / 4)) • cross3 bHat w +
            (θ ^ 2 / 4 - (θ / 2) * (θ / 2)) • cross3 bHat (cross3 bHat w) := by
          rw [add_smul, add_smul, sub_smul, sub_smul]; abel
      _ = (1 + θ ^ 2 / 4) • w := by rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero]
  rw [hcollect, smul_smul, one_div_mul_cancel hpos, one_smul]

/-- Cayley / $[1/1]$ Padé identity $\mathcal{R}_B = (I - \frac{1}{2}\theta \mathcal{C})^{-1}
(I + \frac{1}{2}\theta \mathcal{C}) = R(\hat{\mathbf{B}}, \theta_B)$ on all of $\mathbb{R}^3$
(Eqs. (6.14)–(6.15)). -/
theorem borisImplicitInv_borisImplicitRHS_eq_rotVec {bHat : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖bHat‖ = 1) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    borisImplicitInv bHat θ (borisImplicitRHS bHat θ v) = rotVec bHat (borisAngle θ) v := by
  have hpos : (1 + θ ^ 2 / 4) ≠ 0 := by positivity
  rw [borisImplicitRHS_apply, borisImplicitInv_apply, rotVec_def, cross3_add_right,
    cross3_add_right, cross3_smul_right, cross3_smul_right,
    cross3_cube_eq_neg hb, smul_neg, sin_borisAngle]
  have hcos : 1 - Real.cos (borisAngle θ) = (θ ^ 2 / 2) / (1 + θ ^ 2 / 4) := by
    rw [cos_borisAngle]; field_simp [hpos]; ring
  rw [hcos, smul_add (1 + θ ^ 2 / 4), smul_add (θ / 2), smul_add (θ ^ 2 / 4), smul_neg,
    smul_smul, smul_smul, smul_smul, ← sub_eq_add_neg]
  have hcollect : (1 + θ ^ 2 / 4) • v + ((1 + θ ^ 2 / 4) * (θ / 2)) • cross3 bHat v +
      ((θ / 2) • cross3 bHat v + ((θ / 2) * (θ / 2)) • cross3 bHat (cross3 bHat v)) +
      ((θ ^ 2 / 4) • cross3 bHat (cross3 bHat v) - ((θ ^ 2 / 4) * (θ / 2)) • cross3 bHat v) =
      (1 + θ ^ 2 / 4) • v + θ • cross3 bHat v +
        (θ ^ 2 / 2) • cross3 bHat (cross3 bHat v) := by
    have hc1 : (1 + θ ^ 2 / 4) * (θ / 2) + θ / 2 - (θ ^ 2 / 4) * (θ / 2) = θ := by ring
    have hc2 : (θ / 2) * (θ / 2) + θ ^ 2 / 4 = θ ^ 2 / 2 := by ring
    calc _ = (1 + θ ^ 2 / 4) • v +
            ((1 + θ ^ 2 / 4) * (θ / 2) + θ / 2 - (θ ^ 2 / 4) * (θ / 2)) • cross3 bHat v +
            ((θ / 2) * (θ / 2) + θ ^ 2 / 4) • cross3 bHat (cross3 bHat v) := by
          simp only [add_smul, sub_smul]; abel_nf
      _ = (1 + θ ^ 2 / 4) • v + θ • cross3 bHat v +
            (θ ^ 2 / 2) • cross3 bHat (cross3 bHat v) := by rw [hc1, hc2]
  rw [hcollect, smul_add, smul_add, smul_smul, smul_smul, smul_smul, one_div_mul_cancel hpos,
    one_smul, show (1 / (1 + θ ^ 2 / 4)) * θ = θ / (1 + θ ^ 2 / 4) by ring,
    show (1 / (1 + θ ^ 2 / 4)) * (θ ^ 2 / 2) = (θ ^ 2 / 2) / (1 + θ ^ 2 / 4) by ring]

private lemma borisImplicitInv_dt_accel {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (r : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    borisImplicitInv (bHat r) (ω r * dt) (dt • a r) = vFBoris ω bHat a r dt := by
  rw [map_smul, borisImplicitInv_apply, vFBoris_apply]
  dsimp only
  congr 1
  have hpos : (1 + (ω r * dt) ^ 2 / 4) ≠ 0 := by positivity
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, one_div_mul_cancel hpos, one_smul,
    add_assoc,
    show (1 / (1 + (ω r * dt) ^ 2 / 4)) * (ω r * dt / 2) =
      (ω r * dt / 2) / (1 + (ω r * dt) ^ 2 / 4) by ring,
    show (1 / (1 + (ω r * dt) ^ 2 / 4)) * ((ω r * dt) ^ 2 / 4) =
      ((ω r * dt) ^ 2 / 4) / (1 + (ω r * dt) ^ 2 / 4) by ring]

private lemma isBorisImplicitMidpoint_iff_lin {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (r v₀ v₁ : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    IsBorisImplicitMidpoint (bHat r) (a r) (ω r * dt) dt v₀ v₁ ↔
      borisImplicitLHS (bHat r) (ω r * dt) v₁ =
        borisImplicitRHS (bHat r) (ω r * dt) v₀ + dt • a r := by
  set θ := ω r * dt
  rw [isBorisImplicitMidpoint_iff, borisImplicitLHS_apply, borisImplicitRHS_apply,
    cross3_add_right, smul_add]
  constructor <;> intro h
  · calc v₁ - (θ / 2) • cross3 (bHat r) v₁
        = v₀ + (v₁ - v₀) - (θ / 2) • cross3 (bHat r) v₁ := by abel
      _ = v₀ + ((θ / 2) • cross3 (bHat r) v₁ + (θ / 2) • cross3 (bHat r) v₀ + dt • a r) -
            (θ / 2) • cross3 (bHat r) v₁ := by rw [h]
      _ = v₀ + (θ / 2) • cross3 (bHat r) v₀ + dt • a r := by abel
  · calc v₁ - v₀
        = (v₁ - (θ / 2) • cross3 (bHat r) v₁) + (θ / 2) • cross3 (bHat r) v₁ - v₀ := by abel
      _ = (v₀ + (θ / 2) • cross3 (bHat r) v₀ + dt • a r) +
            (θ / 2) • cross3 (bHat r) v₁ - v₀ := by rw [h]
      _ = (θ / 2) • cross3 (bHat r) v₁ + (θ / 2) • cross3 (bHat r) v₀ + dt • a r := by abel

private lemma isBorisImplicitMidpoint_vBBoris_add_vFBoris {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (v₀ : EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) :
    IsBorisImplicitMidpoint (bHat r) (a r) (ω r * dt) dt v₀
      (vBBoris ω bHat r v₀ dt + vFBoris ω bHat a r dt) := by
  rw [isBorisImplicitMidpoint_iff_lin, map_add, vBBoris_eq_vBGen_borisAngle, vBGen_def,
    ← borisImplicitInv_borisImplicitRHS_eq_rotVec hb (ω r * dt) v₀,
    borisImplicitLHS_comp_Inv hb, ← borisImplicitInv_dt_accel r dt,
    borisImplicitLHS_comp_Inv hb]

/-- Existence and uniqueness of the solution to Boris's implicit midpoint equation (Eq. (6.12))
for arbitrary vectors $\mathbf{v}_0, \mathbf{a} \in \mathbb{R}^3$ (Eqs. (6.14), (6.20)–(6.21)). -/
theorem existsUnique_borisImplicitMidpoint {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (v₀ : EuclideanSpace ℝ (Fin 3))
    (dt : ℝ) :
    ∃! v₁ : EuclideanSpace ℝ (Fin 3),
      IsBorisImplicitMidpoint (bHat r) (a r) (ω r * dt) dt v₀ v₁ := by
  refine ⟨vBBoris ω bHat r v₀ dt + vFBoris ω bHat a r dt,
    isBorisImplicitMidpoint_vBBoris_add_vFBoris hb v₀ dt, ?_⟩
  intro v₁ hv₁
  rw [isBorisImplicitMidpoint_iff_lin] at hv₁
  have hinv := congrArg (borisImplicitInv (bHat r) (ω r * dt)) hv₁
  rw [borisImplicitInv_comp_LHS hb, map_add,
    borisImplicitInv_borisImplicitRHS_eq_rotVec hb, ← vBGen_def,
    ← vBBoris_eq_vBGen_borisAngle, borisImplicitInv_dt_accel] at hinv
  exact hinv

/-- Boris's symmetric $\mathbf{E}$-$\mathbf{B}$ half-kick splitting velocity update
$\mathbf{v}_1 = R(\hat{\mathbf{B}}, \theta_B)[\mathbf{v}_0 + \frac{1}{2}\Delta t\,\mathbf{a}] +
\frac{1}{2}\Delta t\,\mathbf{a}$ (Eqs. (6.16)–(6.18)). -/
@[nolint defsWithUnderscore]
noncomputable def vBorisEBSplit (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v₀ : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let vHalf := v₀ + (dt / 2) • a r
  vBGen ω bHat borisAngle r vHalf dt + (dt / 2) • a r

theorem vBorisEBSplit_def :
    vBorisEBSplit = fun ω bHat a r v₀ dt ↦
      let vHalf := v₀ + (dt / 2) • a r
      vBGen ω bHat borisAngle r vHalf dt + (dt / 2) • a r := by
  ext ω bHat a r v₀ dt i; rw [vBorisEBSplit]

@[simp] theorem vBorisEBSplit_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r v₀ : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vBorisEBSplit ω bHat a r v₀ dt =
      let vHalf := v₀ + (dt / 2) • a r
      vBGen ω bHat borisAngle r vHalf dt + (dt / 2) • a r := by
  rw [vBorisEBSplit]

/-- **Three-way Boris velocity equivalence** (Section 6, Eqs. (6.11)–(6.21)):
Boris's $\mathbf{E}$-$\mathbf{B}$ half-kick splitting, Boris's explicit rational form
$\mathbf{v}_B^B + \mathbf{v}_F^B$, Boris's implicit midpoint relation, and Buneman's
drift-subtracting update at the Boris angle $\theta_B$ are all algebraically identical. -/
theorem boris_three_way_equivalence {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    vBorisEBSplit ω bHat a r v₀ dt = vBBoris ω bHat r v₀ dt + vFBoris ω bHat a r dt ∧
      IsBorisImplicitMidpoint (bHat r) (a r) (ω r * dt) dt v₀
        (vBorisEBSplit ω bHat a r v₀ dt) ∧
      vBorisEBSplit ω bHat a r v₀ dt =
        vBunemanFull (borisAngle (ω r * dt)) (bHat r) (a r) (exbDrift ω bHat a r) dt v₀ := by
  set θ := ω r * dt
  have hpos : (1 + θ ^ 2 / 4) ≠ 0 := by positivity
  have hsplit : vBorisEBSplit ω bHat a r v₀ dt =
      vBBoris ω bHat r v₀ dt + vFBoris ω bHat a r dt := by
    rw [vBorisEBSplit_apply]
    dsimp only
    rw [vBGen_def, rotVec_add_vec, rotVec_smul_vec,
      vBBoris_eq_vBGen_borisAngle, vBGen_def, vFBoris_apply, add_assoc]
    dsimp only [θ]
    congr 1
    rw [rotVec_def, sin_borisAngle]
    have hcos : 1 - Real.cos (borisAngle (ω r * dt)) =
        ((ω r * dt) ^ 2 / 2) / (1 + (ω r * dt) ^ 2 / 4) := by
      rw [cos_borisAngle]; field_simp [hpos]; ring
    rw [hcos, smul_add, smul_add, smul_smul, smul_smul,
      show (dt / 2) * (ω r * dt / (1 + (ω r * dt) ^ 2 / 4)) =
        dt * ((ω r * dt / 2) / (1 + (ω r * dt) ^ 2 / 4)) by ring,
      show (dt / 2) * (((ω r * dt) ^ 2 / 2) / (1 + (ω r * dt) ^ 2 / 4)) =
        dt * (((ω r * dt) ^ 2 / 4) / (1 + (ω r * dt) ^ 2 / 4)) by ring,
      ← smul_smul dt, ← smul_smul dt]
    have ha2 : (dt / 2) • a r + (dt / 2) • a r = dt • a r := by rw [← add_smul]; ring_nf
    calc _ = ((dt / 2) • a r + (dt / 2) • a r) +
            dt • ((ω r * dt / 2) / (1 + (ω r * dt) ^ 2 / 4)) • cross3 (bHat r) (a r) +
            dt • (((ω r * dt) ^ 2 / 4) / (1 + (ω r * dt) ^ 2 / 4)) •
              cross3 (bHat r) (cross3 (bHat r) (a r)) := by abel
      _ = dt • (a r + (((ω r * dt / 2) / (1 + (ω r * dt) ^ 2 / 4)) • cross3 (bHat r) (a r) +
            (((ω r * dt) ^ 2 / 4) / (1 + (ω r * dt) ^ 2 / 4)) •
              cross3 (bHat r) (cross3 (bHat r) (a r)))) := by
          rw [ha2, smul_add, smul_add]; abel
  refine ⟨hsplit, ?_, ?_⟩
  · rw [hsplit]
    exact isBorisImplicitMidpoint_vBBoris_add_vFBoris hb v₀ dt
  · rw [hsplit]
    let aPerpFn : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun r' ↦ perpComp (bHat r') (a r')
    have hu_eq : exbDrift ω bHat a r = exbDrift ω bHat aPerpFn r := by
      simp [exbDrift_apply, aPerpFn]
    have hperp := vBuneman_perp_eq (ω := ω) (bHat := bHat) (a := aPerpFn) hb hω
      (inner_b_perpComp hb (a r)) (borisAngle θ) v₀
    have hnonsing := exbDrift_borisAngle_nonsingular (ω := ω) (bHat := bHat) (a := aPerpFn) hω dt
    dsimp only at hnonsing
    rw [vBunemanFull_apply, add_assoc]
    have hbun : rotVec (bHat r) (borisAngle θ) (v₀ - exbDrift ω bHat a r) + exbDrift ω bHat a r =
        vBuneman (borisAngle θ) (bHat r) (exbDrift ω bHat aPerpFn r) v₀ := by
      rw [hu_eq, vBuneman_apply]
    rw [hbun, hperp, hnonsing, ← vBGen_def, ← vBBoris_eq_vBGen_borisAngle, add_left_comm]
    congr 1
    rw [vFBoris_apply]
    dsimp only [aPerpFn, θ]
    rw [cross3_perpComp, cross3_cross3_eq_neg_perpComp hb, smul_neg, smul_add, smul_add,
      smul_add, smul_neg, smul_smul, smul_smul, smul_smul, ← sub_eq_add_neg]
    have hpar_split : dt • a r = dt • parComp (bHat r) (a r) + dt • perpComp (bHat r) (a r) := by
      rw [← smul_add, parComp_add_perpComp]
    have hcoeff : dt * (1 / (1 + (ω r * dt) ^ 2 / 4)) =
        dt - dt * (((ω r * dt) ^ 2 / 4) / (1 + (ω r * dt) ^ 2 / 4)) := by
      field_simp [hpos]; ring
    rw [hpar_split, hcoeff, sub_smul]; abel

private lemma half_rotVec_add_accel_eq {bHat a : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖bHat‖ = 1) (θ dt : ℝ) :
    let aPerp := perpComp bHat a
    (dt / 2) • rotVec bHat θ a + (dt / 2) • a =
      dt • parComp bHat a + (dt * ((1 + Real.cos θ) / 2)) • aPerp +
        (dt * (Real.sin θ / 2)) • cross3 bHat aPerp := by
  dsimp only
  set aPerp := perpComp bHat a
  rw [rotVec_eq_par_perp hb]
  have ha_split : (dt / 2) • a = (dt / 2) • parComp bHat a + (dt / 2) • aPerp := by
    rw [← smul_add, parComp_add_perpComp]
  have hpar_add : (dt / 2) • parComp bHat a + (dt / 2) • parComp bHat a = dt • parComp bHat a := by
    rw [← add_smul]; ring_nf
  have h1 : ((dt / 2) * Real.cos θ) • aPerp + (dt / 2) • aPerp =
      (dt * ((1 + Real.cos θ) / 2)) • aPerp := by
    rw [← add_smul]; congr 1; ring
  rw [ha_split, smul_add, smul_add, smul_smul, smul_smul,
    show (dt / 2) * Real.sin θ = dt * (Real.sin θ / 2) by ring]
  dsimp [aPerp] at h1 ⊢
  calc _ = ((dt / 2) • parComp bHat a + (dt / 2) • parComp bHat a) +
          (((dt / 2) * Real.cos θ) • perpComp bHat a + (dt / 2) • perpComp bHat a) +
          (dt * (Real.sin θ / 2)) • cross3 bHat (perpComp bHat a) := by abel
    _ = _ := by rw [hpar_add, h1]

private lemma norm_cross3_perpComp_eq {bHat a : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat‖ = 1) :
    ‖cross3 bHat (perpComp bHat a)‖ = ‖perpComp bHat a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_cross3_perp hb, perpComp_def,
    parComp_def, inner_b_perpComp hb, zero_smul, sub_zero]

private lemma generalEBSplit_diff_eq {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) {dt : ℝ} (hθ_ne : ω r * dt ≠ 0) :
    let θ := ω r * dt
    let aPerp := perpComp (bHat r) (a r)
    (rotVec (bHat r) θ (v₀ + (dt / 2) • a r) + (dt / 2) • a r) -
      (vB ω bHat r v₀ dt + vF ω bHat a r dt) =
      (dt * (Real.sin θ / 2 - (1 - Real.cos θ) / θ)) • cross3 (bHat r) aPerp +
        (dt * ((1 + Real.cos θ) / 2 - Real.sin θ / θ)) • aPerp := by
  dsimp only
  set θ := ω r * dt
  set aPerp := perpComp (bHat r) (a r)
  have hdt_ne : dt ≠ 0 := right_ne_zero_of_mul hθ_ne
  have hrot_a := half_rotVec_add_accel_eq (a := a r) hb θ dt
  dsimp only at hrot_a
  have hvF_rew : vF ω bHat a r dt =
      dt • parComp (bHat r) (a r) +
        (dt * (Real.sin θ / θ)) • aPerp +
        (dt * ((1 - Real.cos θ) / θ)) • cross3 (bHat r) aPerp := by
    rw [vF_eq_par_perp hb hω dt, smul_add, smul_smul, smul_smul,
      show (1 / ω r) * (1 - Real.cos θ) = dt * ((1 - Real.cos θ) / θ) by
        dsimp [θ]; field_simp [hω, hdt_ne],
      show (1 / ω r) * Real.sin θ = dt * (Real.sin θ / θ) by
        dsimp [θ]; field_simp [hω, hdt_ne]]
    dsimp [aPerp, θ]; abel
  rw [rotVec_add_vec, rotVec_smul_vec, ← vB_def, add_assoc, hrot_a, hvF_rew]
  calc _ = ((dt * (Real.sin θ / 2)) • cross3 (bHat r) aPerp -
            (dt * ((1 - Real.cos θ) / θ)) • cross3 (bHat r) aPerp) +
          ((dt * ((1 + Real.cos θ) / 2)) • aPerp - (dt * (Real.sin θ / θ)) • aPerp) := by abel
    _ = _ := by rw [← sub_smul, ← sub_smul, ← mul_sub, ← mul_sub]

/-- Second-order splitting discrepancy for a general rotation angle $\theta = \omega(\mathbf{r})
\Delta t \ne 0$ (Eq. (6.19)): local $O(|\Delta t|\theta^2) = O(\Delta t^3)$ discrepancy. -/
theorem generalEBSplit_taylor_bound {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) {dt : ℝ} (hθ_ne : ω r * dt ≠ 0) :
    let θ := ω r * dt
    let aPerp := perpComp (bHat r) (a r)
    ‖(rotVec (bHat r) θ (v₀ + (dt / 2) • a r) + (dt / 2) • a r) -
      (vB ω bHat r v₀ dt + vF ω bHat a r dt)‖ ≤
      |dt| * (|θ| ^ 3 / 8 + 5 * θ ^ 2 / 12) * ‖aPerp‖ := by
  dsimp only
  set θ := ω r * dt
  set aPerp := perpComp (bHat r) (a r)
  have hθ_abs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
  have hdiff := generalEBSplit_diff_eq a hb hω v₀ hθ_ne
  dsimp only at hdiff
  have hnorm_cross : ‖cross3 (bHat r) aPerp‖ = ‖aPerp‖ := norm_cross3_perpComp_eq hb
  have hsin_b : |Real.sin θ / 2 - (1 - Real.cos θ) / θ| ≤ |θ| ^ 3 / 8 := by
    have hc1 : |(1 - Real.cos θ) / θ - θ / 2| ≤ |θ| ^ 3 / 24 := by
      rw [show (1 - Real.cos θ) / θ - θ / 2 = ((1 - Real.cos θ) - θ ^ 2 / 2) / θ by
        field_simp [hθ_ne], abs_div, div_le_iff₀ hθ_abs_pos]
      have hup : (1 - Real.cos θ) - θ ^ 2 / 2 ≤ 0 := by linarith [cos_ge_one_sub_sq_div_two θ]
      have hlow2 : -(θ ^ 4 / 24) ≤ (1 - Real.cos θ) - θ ^ 2 / 2 := by
        linarith [(cos_taylor_four θ).1]
      have habs4 : |θ| ^ 4 = θ ^ 4 := by
        calc |θ| ^ 4 = (|θ| ^ 2) ^ 2 := by ring
          _ = (θ ^ 2) ^ 2 := by rw [sq_abs]
          _ = θ ^ 4 := by ring
      rw [abs_of_nonpos hup, show |θ| ^ 3 / 24 * |θ| = |θ| ^ 4 / 24 by ring, habs4]
      linarith
    rw [show Real.sin θ / 2 - (1 - Real.cos θ) / θ =
      (Real.sin θ - θ) / 2 - ((1 - Real.cos θ) / θ - θ / 2) by ring]
    calc _ ≤ |(Real.sin θ - θ) / 2| + |((1 - Real.cos θ) / θ - θ / 2)| := abs_sub _ _
      _ = |Real.sin θ - θ| / 2 + |((1 - Real.cos θ) / θ - θ / 2)| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (|θ| ^ 3 / 6) / 2 + |θ| ^ 3 / 24 := by gcongr; exact sin_sub_id_bound θ
      _ = |θ| ^ 3 / 8 := by ring
  have hcos_b : |(1 + Real.cos θ) / 2 - Real.sin θ / θ| ≤ 5 * θ ^ 2 / 12 := by
    have hc1 : |(1 + Real.cos θ) / 2 - 1| ≤ θ ^ 2 / 4 := by
      rw [show (1 + Real.cos θ) / 2 - 1 = -((1 - Real.cos θ) / 2) by ring, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))]
      linarith [cos_ge_one_sub_sq_div_two θ]
    have hs1 : |Real.sin θ / θ - 1| ≤ θ ^ 2 / 6 := by
      rw [show Real.sin θ / θ - 1 = (Real.sin θ - θ) / θ by field_simp [hθ_ne], abs_div,
        div_le_iff₀ hθ_abs_pos, show θ ^ 2 / 6 * |θ| = |θ| ^ 3 / 6 by rw [← sq_abs θ]; ring]
      exact sin_sub_id_bound θ
    rw [show (1 + Real.cos θ) / 2 - Real.sin θ / θ =
      ((1 + Real.cos θ) / 2 - 1) - (Real.sin θ / θ - 1) by ring]
    calc _ ≤ |(1 + Real.cos θ) / 2 - 1| + |Real.sin θ / θ - 1| := abs_sub _ _
      _ ≤ θ ^ 2 / 4 + θ ^ 2 / 6 := by gcongr
      _ = 5 * θ ^ 2 / 12 := by ring
  rw [hdiff]
  calc ‖(dt * (Real.sin θ / 2 - (1 - Real.cos θ) / θ)) • cross3 (bHat r) aPerp +
        (dt * ((1 + Real.cos θ) / 2 - Real.sin θ / θ)) • aPerp‖
      ≤ ‖(dt * (Real.sin θ / 2 - (1 - Real.cos θ) / θ)) • cross3 (bHat r) aPerp‖ +
          ‖(dt * ((1 + Real.cos θ) / 2 - Real.sin θ / θ)) • aPerp‖ := norm_add_le _ _
    _ = |dt| * |Real.sin θ / 2 - (1 - Real.cos θ) / θ| * ‖aPerp‖ +
          |dt| * |(1 + Real.cos θ) / 2 - Real.sin θ / θ| * ‖aPerp‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          hnorm_cross]
    _ ≤ |dt| * (|θ| ^ 3 / 8) * ‖aPerp‖ + |dt| * (5 * θ ^ 2 / 12) * ‖aPerp‖ := by gcongr
    _ = |dt| * (|θ| ^ 3 / 8 + 5 * θ ^ 2 / 12) * ‖aPerp‖ := by ring

/-- Explicit Eq. (6.19) Taylor expansion for the general-angle $\mathbf{E}$-$\mathbf{B}$
splitting force term $\frac{\Delta t}{2}(R(\hat{\mathbf{B}}(\mathbf{r}), \theta) +
I)[\mathbf{a}]$, showing the coefficients $\theta(1/2 - \theta^2/12)$ and $1 - \theta^2/4$
(vs. $1/2 - \theta^2/24$ and $1 - \theta^2/6$ in Eq. (6.10)). -/
theorem generalEBSplit_eq619_taylor_bound {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (dt : ℝ) :
    let θ := ω r * dt
    let aPerp := perpComp (bHat r) (a r)
    ‖(dt / 2) • (rotVec (bHat r) θ (a r) + a r) -
      (dt • parComp (bHat r) (a r) +
        dt • ((θ * (1 / 2 - θ ^ 2 / 12)) • cross3 (bHat r) aPerp +
          (1 - θ ^ 2 / 4) • aPerp))‖ ≤
      |dt| * (|θ| ^ 5 / 240 + θ ^ 4 / 48) * ‖aPerp‖ := by
  dsimp only
  set θ := ω r * dt
  set aPerp := perpComp (bHat r) (a r)
  have hrot_a := half_rotVec_add_accel_eq (a := a r) hb θ dt
  dsimp only at hrot_a
  have hdiff : (dt / 2) • (rotVec (bHat r) θ (a r) + a r) -
      (dt • parComp (bHat r) (a r) +
        dt • ((θ * (1 / 2 - θ ^ 2 / 12)) • cross3 (bHat r) aPerp +
          (1 - θ ^ 2 / 4) • aPerp)) =
      (dt * (Real.sin θ / 2 - θ * (1 / 2 - θ ^ 2 / 12))) • cross3 (bHat r) aPerp +
        (dt * ((1 + Real.cos θ) / 2 - (1 - θ ^ 2 / 4))) • aPerp := by
    rw [smul_add, hrot_a, smul_add, smul_smul, smul_smul]
    calc _ = ((dt * (Real.sin θ / 2)) • cross3 (bHat r) aPerp -
              (dt * (θ * (1 / 2 - θ ^ 2 / 12))) • cross3 (bHat r) aPerp) +
            ((dt * ((1 + Real.cos θ) / 2)) • aPerp -
              (dt * (1 - θ ^ 2 / 4)) • aPerp) := by abel
      _ = _ := by rw [← sub_smul, ← sub_smul, ← mul_sub, ← mul_sub]
  have hsin_b : |Real.sin θ / 2 - θ * (1 / 2 - θ ^ 2 / 12)| ≤ |θ| ^ 5 / 240 := by
    rw [show Real.sin θ / 2 - θ * (1 / 2 - θ ^ 2 / 12) =
      (Real.sin θ - (θ - θ ^ 3 / 6)) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [sin_taylor_five θ]
  have hcos_b : |(1 + Real.cos θ) / 2 - (1 - θ ^ 2 / 4)| ≤ θ ^ 4 / 48 := by
    have hlow : 0 ≤ Real.cos θ - (1 - θ ^ 2 / 2) := sub_nonneg.mpr (cos_ge_one_sub_sq_div_two θ)
    have hup : Real.cos θ - (1 - θ ^ 2 / 2) ≤ θ ^ 4 / 24 := by linarith [(cos_taylor_four θ).1]
    rw [show (1 + Real.cos θ) / 2 - (1 - θ ^ 2 / 4) =
      (Real.cos θ - (1 - θ ^ 2 / 2)) / 2 by ring,
      abs_of_nonneg (div_nonneg hlow (by norm_num))]
    linarith
  have hnorm_cross : ‖cross3 (bHat r) aPerp‖ = ‖aPerp‖ := norm_cross3_perpComp_eq hb
  rw [hdiff]
  calc ‖(dt * (Real.sin θ / 2 - θ * (1 / 2 - θ ^ 2 / 12))) • cross3 (bHat r) aPerp +
        (dt * ((1 + Real.cos θ) / 2 - (1 - θ ^ 2 / 4))) • aPerp‖
      ≤ ‖(dt * (Real.sin θ / 2 - θ * (1 / 2 - θ ^ 2 / 12))) • cross3 (bHat r) aPerp‖ +
          ‖(dt * ((1 + Real.cos θ) / 2 - (1 - θ ^ 2 / 4))) • aPerp‖ := norm_add_le _ _
    _ = |dt| * |Real.sin θ / 2 - θ * (1 / 2 - θ ^ 2 / 12)| * ‖aPerp‖ +
          |dt| * |(1 + Real.cos θ) / 2 - (1 - θ ^ 2 / 4)| * ‖aPerp‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          hnorm_cross]
    _ ≤ |dt| * (|θ| ^ 5 / 240) * ‖aPerp‖ + |dt| * (θ ^ 4 / 48) * ‖aPerp‖ := by gcongr
    _ = |dt| * (|θ| ^ 5 / 240 + θ ^ 4 / 48) * ‖aPerp‖ := by ring

/-- Quantitative lower bound on the third-order splitting discrepancy of general-angle
$\mathbf{E}$-$\mathbf{B}$ half-kick splitting (Section 6, Eq. (6.19)): for
$0 < |\theta| \le 1$, the discrepancy is bounded below by $\frac{1}{16}|\Delta t|\theta^2
\|\mathbf{a}_\perp\|$. -/
theorem generalEBSplit_discrepancy_lower_bound {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) {dt : ℝ} (hθ_ne : ω r * dt ≠ 0)
    (hθ_le : |ω r * dt| ≤ 1) :
    let θ := ω r * dt
    let aPerp := perpComp (bHat r) (a r)
    |dt| * θ ^ 2 / 16 * ‖aPerp‖ ≤
      ‖(rotVec (bHat r) θ (v₀ + (dt / 2) • a r) + (dt / 2) • a r) -
        (vB ω bHat r v₀ dt + vF ω bHat a r dt)‖ := by
  dsimp only
  set θ := ω r * dt
  set aPerp := perpComp (bHat r) (a r)
  have hdiff := generalEBSplit_diff_eq a hb hω v₀ hθ_ne
  dsimp only at hdiff
  set c₁ := dt * (Real.sin θ / 2 - (1 - Real.cos θ) / θ)
  set c₂ := dt * ((1 + Real.cos θ) / 2 - Real.sin θ / θ)
  have hsin_div : 1 - θ ^ 2 / 6 ≤ Real.sin θ / θ := by
    have hsin_abs : |θ| - |θ| ^ 3 / 6 ≤ Real.sin |θ| := by
      linarith [sin_sub_cubic_nonneg (abs_nonneg θ)]
    have hθ_abs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
    have hdiv : 1 - |θ| ^ 2 / 6 ≤ Real.sin |θ| / |θ| := by
      rw [le_div_iff₀ hθ_abs_pos]
      calc (1 - |θ| ^ 2 / 6) * |θ| = |θ| - |θ| ^ 3 / 6 := by ring
        _ ≤ Real.sin |θ| := hsin_abs
    have hsym : Real.sin |θ| / |θ| = Real.sin θ / θ := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, neg_div_neg_eq]
    rw [sq_abs] at hdiv
    rw [← hsym]; exact hdiv
  have hcos_half : (1 + Real.cos θ) / 2 ≤ 1 - θ ^ 2 / 4 + θ ^ 4 / 48 := by
    linarith [(cos_taylor_four θ).1]
  have hθ_sq_le : θ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hθ_le]
  have hgap : θ ^ 2 / 16 ≤ Real.sin θ / θ - (1 + Real.cos θ) / 2 := by
    nlinarith [sq_nonneg θ]
  have hc₂_lb : |dt| * θ ^ 2 / 16 ≤ |c₂| := by
    have habs_gap : θ ^ 2 / 16 ≤ |(1 + Real.cos θ) / 2 - Real.sin θ / θ| :=
      le_trans hgap (by simpa [neg_sub] using neg_le_abs ((1 + Real.cos θ) / 2 - Real.sin θ / θ))
    calc |dt| * θ ^ 2 / 16 = |dt| * (θ ^ 2 / 16) := by ring
      _ ≤ |dt| * |(1 + Real.cos θ) / 2 - Real.sin θ / θ| :=
          mul_le_mul_of_nonneg_left habs_gap (abs_nonneg dt)
      _ = |c₂| := (abs_mul dt _).symm
  have hsq : (|c₂| * ‖aPerp‖) ^ 2 ≤ ‖c₁ • cross3 (bHat r) aPerp + c₂ • aPerp‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_cross3_right_self,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (|c₁| * ‖cross3 (bHat r) aPerp‖)]
  have hnorm_lb : |c₂| * ‖aPerp‖ ≤ ‖c₁ • cross3 (bHat r) aPerp + c₂ • aPerp‖ :=
    (sq_le_sq₀ (mul_nonneg (abs_nonneg c₂) (norm_nonneg aPerp)) (norm_nonneg _)).mp hsq
  rw [hdiff]
  exact le_trans (mul_le_mul_of_nonneg_right hc₂_lb (norm_nonneg aPerp)) hnorm_lb

/-- Non-exactness of general-angle $\mathbf{E}$-$\mathbf{B}$ half-kick splitting (Section 6,
lines 1156–1164): whenever $0 < |\omega(\mathbf{r})\Delta t| \le 1$ and
$\mathbf{a}_\perp(\mathbf{r}) \neq 0$, the splitting with angle $\theta = \omega(\mathbf{r})
\Delta t$ does not equal the exact update $\mathbf{v}_B + \mathbf{v}_F$. -/
theorem generalEBSplit_ne_exact {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)} (hb : ‖bHat r‖ = 1) (hω : ω r ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) {dt : ℝ} (hθ_ne : ω r * dt ≠ 0)
    (hθ_le : |ω r * dt| ≤ 1) (haPerp : perpComp (bHat r) (a r) ≠ 0) :
    rotVec (bHat r) (ω r * dt) (v₀ + (dt / 2) • a r) + (dt / 2) • a r ≠
      vB ω bHat r v₀ dt + vF ω bHat a r dt := by
  have hlb := generalEBSplit_discrepancy_lower_bound (a := a) hb hω v₀ hθ_ne hθ_le
  dsimp only at hlb
  have hdt_ne : dt ≠ 0 := right_ne_zero_of_mul hθ_ne
  have hpos : 0 < |dt| * (ω r * dt) ^ 2 / 16 * ‖perpComp (bHat r) (a r)‖ :=
    mul_pos (div_pos (mul_pos (abs_pos.mpr hdt_ne) (sq_pos_of_ne_zero hθ_ne)) (by norm_num))
      (norm_pos_iff.mpr haPerp)
  intro heq
  have hzero : ‖(rotVec (bHat r) (ω r * dt) (v₀ + (dt / 2) • a r) + (dt / 2) • a r) -
      (vB ω bHat r v₀ dt + vF ω bHat a r dt)‖ = 0 := by
    rw [heq, sub_self, norm_zero]
  linarith

end BorisImplicitAndEquivalence

end Papers.arxiv_2109_01901
