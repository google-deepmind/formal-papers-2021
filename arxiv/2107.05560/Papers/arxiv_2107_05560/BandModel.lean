module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Q. Song, J. D. H. Smith, L. Luo, J.
   Wang, "Geometric pumping and dephasing at topological phase transition", arXiv:2107.05560,
   https://arxiv.org/abs/2107.05560, DOI: https://doi.org/10.1103/PhysRevB.105.035101. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05560.PhaseGeometry
public import Papers.arxiv_2107_05560.PumpingAsymptotics
public import Papers.arxiv_2107_05560.StabilityDensityMeasure
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Curve.Reparam

/-!
# Two-Band Su–Schrieffer–Heeger Model, Winding Number, and Particle-Hole Symmetry

This module formalizes the two-band spinless Su–Schrieffer–Heeger (SSH) tight-binding extension
of geometric pumping and dephasing across a topological phase transition in Lean under standard
Lean axioms, following Song, Smith, Luo, and Wang (`arXiv:2107.05560v3`).

## Main declarations

* **Two-band SSH Bloch vector, contour, and Hamiltonian**: `sshBlochVec`, `sshBlochVec_def`,
  `sshBlochVec_zero`, `sshBlochVec_one`, `sshBlochVec_two`, `ssh_circle_eq`, `sshContour`,
  `sshContour_def`, `sshContour_eq_blochVec`, `sshContour_re`, `sshContour_im`,
  `normSq_sshContour`, `sshContour_ne_zero_of_abs_ne`, `sshHamiltonian`, `sshHamiltonian_def`,
  `sshHamiltonian_apply`, `isHermitian_sshHamiltonian`, `trace_sshHamiltonian`,
  `sshHamiltonian_sq`, and `exists_sshHamiltonian_eq_zero_iff`.
* **Brillouin-zone winding number**: `sshWindingNumber`, `sshWindingNumber_def`,
  `sshWindingNumber_eq_circleMap_windingNumber`, `sshWindingNumber_eq_one_of_abs_lt`,
  `sshWindingNumber_eq_zero_of_abs_gt`, and `sshWindingNumber_mem_of_abs_ne`.
* **Time-dependent driven SSH model and neighborhood asymptotics**: `sshDrivenHopping`,
  `sshDrivenHopping_def`, `sshDriven_tpt_winding_flip`, `sshDriven_trivial_winding_zero`,
  `sshHamiltonian_driven_ne_zero_of_two_lt`, `continuous_pGeom`, `tendsto_pGeom_pi`,
  `tendsto_pGeom_zero`, `unstable_full_measure_near_pi`, and `unstable_full_measure_near_zero`.
* **Chiral and particle-hole symmetries**: `chiral_sshHamiltonian`, `bdiParticleHoleConj`,
  `bdiParticleHoleConj_def`, `bdiParticleHoleConj_apply`, `bdiParticleHoleConj_mul`,
  `bdiParticleHoleConj_involutive`, `bdiParticleHoleConj_sshHamiltonian`,
  `particleHoleConj_blochHamiltonian`, `particleHoleConj_sshHamiltonian`, and
  `ssh_propagator_mem_SU2`.

## Source correspondence

Corresponds to `Ad_Pump_8.tex` (`arXiv:2107.05560`):
* Section 2 (band-model extension paragraph) and endnote `Note2`: `sshBlochVec`, `ssh_circle_eq`,
  `sshContour`, `sshHamiltonian`, `exists_sshHamiltonian_eq_zero_iff`, `sshWindingNumber`,
  `sshWindingNumber_eq_one_of_abs_lt`, and `sshWindingNumber_eq_zero_of_abs_gt`.
* Section 2 (driven hopping `v(t) = a + cos(ω t)`, `w(t) = 1`) and endnotes `Note`, `Note3`:
  `sshDrivenHopping`, `sshDriven_tpt_winding_flip`, `sshDriven_trivial_winding_zero`,
  `continuous_pGeom`, `tendsto_pGeom_pi`, `tendsto_pGeom_zero`, `unstable_full_measure_near_pi`,
  and `unstable_full_measure_near_zero`.
* Section 2 (particle-hole symmetry replacing time-reversal symmetry in Appendix A, Eqs. (3) and
  (8)-(11)): `chiral_sshHamiltonian`, `bdiParticleHoleConj`, `bdiParticleHoleConj_sshHamiltonian`,
  `particleHoleConj_blochHamiltonian`, and `ssh_propagator_mem_SU2`.

## Formalization Notes

* Endnote `Note` of `Ad_Pump_8.tex` remarks that the averaged geometric pumping formula converges
  only on the unstable complement while the slice `Θ = π` belongs to the stable set, interpreting
  `Θ = π` as shorthand for an infinitesimal neighborhood of `π`. As established in
  `PumpingAsymptotics`, the Cesàro limit and phase average `pGeom` in fact converge
  unconditionally at `Θ = π` (`pGeom Real.pi = 1 / 2`); `unstable_full_measure_near_pi` and
  `tendsto_pGeom_pi` formalize the endnote's neighborhood statement directly by showing that in
  every open strip `(π - ε, π) × (-π / 2, π / 2)` (`0 < ε ≤ π`), the ergodic unstable set carries
  full positive `phaseMeasure2D` measure while `pGeom Θ → 1 / 2` as `Θ → π`.
-/

public section

namespace Papers.arxiv_2107_05560

open Complex Filter Matrix MeasureTheory Set
open scoped Topology ComplexConjugate

/-! ### 1. Two-band SSH Bloch vector, contour, and Hamiltonian -/

/-- Two-band Su–Schrieffer–Heeger (SSH) pseudospin Bloch vector
`d(k) = (v + w cos (k l), w sin (k l), 0)` with intracell hopping `v`, intercell hopping `w`,
lattice constant `l`, and quasimomentum `k`. -/
noncomputable def sshBlochVec (v w l k : ℝ) : Fin 3 → ℝ :=
  ![v + w * Real.cos (k * l), w * Real.sin (k * l), 0]

/-- Unfolding identity for `sshBlochVec`. -/
theorem sshBlochVec_def (v w l k : ℝ) :
    sshBlochVec v w l k = ![v + w * Real.cos (k * l), w * Real.sin (k * l), 0] := by rfl

/-- First (`x`) component of `sshBlochVec`. -/
@[simp]
theorem sshBlochVec_zero (v w l k : ℝ) :
    sshBlochVec v w l k 0 = v + w * Real.cos (k * l) := by rfl

/-- Second (`y`) component of `sshBlochVec`. -/
@[simp]
theorem sshBlochVec_one (v w l k : ℝ) :
    sshBlochVec v w l k 1 = w * Real.sin (k * l) := by rfl

/-- Third (`z`) component of `sshBlochVec`, which vanishes identically due to chiral symmetry. -/
@[simp]
theorem sshBlochVec_two (v w l k : ℝ) :
    sshBlochVec v w l k 2 = 0 := by rfl

/-- As the quasimomentum `k` varies, the planar components `(d_x(k), d_y(k))` of `sshBlochVec`
lie on the circle `(d_x - v)^2 + d_y^2 = w^2` centered at `(v, 0)` of radius `|w|`. -/
theorem ssh_circle_eq (v w l k : ℝ) :
    (sshBlochVec v w l k 0 - v) ^ 2 + (sshBlochVec v w l k 1) ^ 2 = w ^ 2 := by
  simp only [sshBlochVec_zero, sshBlochVec_one]
  calc
    (v + w * Real.cos (k * l) - v) ^ 2 + (w * Real.sin (k * l)) ^ 2
      = w ^ 2 * (Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2) := by ring
    _ = w ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Complex-plane Bloch contour `d_x(k) + i d_y(k) = v + w e^{i k l}` of the two-band SSH model,
expressed directly via `circleMap (v : ℂ) w (k * l)`. -/
noncomputable def sshContour (v w l k : ℝ) : ℂ :=
  circleMap (v : ℂ) w (k * l)

/-- Unfolding identity for `sshContour`. -/
theorem sshContour_def (v w l k : ℝ) :
    sshContour v w l k = circleMap (v : ℂ) w (k * l) := by rfl

/-- Decomposition of `sshContour` into real and imaginary parts given by the planar components of
`sshBlochVec`. -/
theorem sshContour_eq_blochVec (v w l k : ℝ) :
    sshContour v w l k =
      (sshBlochVec v w l k 0 : ℂ) + Complex.I * (sshBlochVec v w l k 1 : ℂ) := by
  rw [sshContour_def, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    sshBlochVec_zero, sshBlochVec_one]
  push_cast
  ring

/-- Real part of `sshContour`, equal to `sshBlochVec v w l k 0`. -/
@[simp]
theorem sshContour_re (v w l k : ℝ) :
    (sshContour v w l k).re = sshBlochVec v w l k 0 := by
  rw [sshContour_eq_blochVec]
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_self,
    add_zero]

/-- Imaginary part of `sshContour`, equal to `sshBlochVec v w l k 1`. -/
@[simp]
theorem sshContour_im (v w l k : ℝ) :
    (sshContour v w l k).im = sshBlochVec v w l k 1 := by
  rw [sshContour_eq_blochVec]
  simp only [add_im, ofReal_im, mul_im, I_re, one_mul, I_im, zero_mul, ofReal_re, zero_add]

/-- Squared complex modulus `|d_x(k) + i d_y(k)|^2 = v^2 + w^2 + 2 v w cos (k l)` of the SSH
Bloch contour. -/
theorem normSq_sshContour (v w l k : ℝ) :
    Complex.normSq (sshContour v w l k) = v ^ 2 + w ^ 2 + 2 * v * w * Real.cos (k * l) := by
  rw [Complex.normSq_apply, sshContour_re, sshContour_im, sshBlochVec_zero, sshBlochVec_one]
  calc
    (v + w * Real.cos (k * l)) * (v + w * Real.cos (k * l)) +
        w * Real.sin (k * l) * (w * Real.sin (k * l))
      = v ^ 2 + w ^ 2 * (Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2) +
          2 * v * w * Real.cos (k * l) := by ring
    _ = v ^ 2 + w ^ 2 + 2 * v * w * Real.cos (k * l) := by rw [Real.cos_sq_add_sin_sq]; ring

private lemma circleMap_ne_zero_of_abs_ne {v w : ℝ} (h : |v| ≠ |w|) (θ : ℝ) :
    circleMap (v : ℂ) w θ ≠ 0 := by
  intro h0
  have hnorm : ‖circleMap (v : ℂ) w θ - (v : ℂ)‖ = |w| := by
    rw [circleMap_sub_center, norm_circleMap_zero]
  rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact h hnorm

/-- Whenever `|v| ≠ |w|`, the SSH Bloch contour avoids the origin for all `l` and `k`. -/
theorem sshContour_ne_zero_of_abs_ne {v w : ℝ} (h : |v| ≠ |w|) (l k : ℝ) :
    sshContour v w l k ≠ 0 :=
  circleMap_ne_zero_of_abs_ne h (k * l)

/-- Two-band Bloch Hamiltonian `H(k) = ∑_i d_i(k) σ_i` of the spinless SSH chain. -/
noncomputable def sshHamiltonian (v w l k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (sshBlochVec v w l k)

/-- Unfolding identity for `sshHamiltonian`. -/
theorem sshHamiltonian_def (v w l k : ℝ) :
    sshHamiltonian v w l k = TauCeti.pauli (sshBlochVec v w l k) := by rfl

/-- Explicit off-diagonal `2 × 2` matrix representation of `sshHamiltonian` in terms of
`sshContour` and its complex conjugate. -/
theorem sshHamiltonian_apply (v w l k : ℝ) :
    sshHamiltonian v w l k = !![0, star (sshContour v w l k); sshContour v w l k, 0] := by
  rw [sshHamiltonian_def, TauCeti.pauli_apply, sshBlochVec_two, sshContour_eq_blochVec]
  generalize sshBlochVec v w l k 0 = x, sshBlochVec v w l k 1 = y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RCLike.star_def, mul_comm]
  ring

/-- The two-band SSH Bloch Hamiltonian is Hermitian for all real parameters `(v, w, l, k)`. -/
theorem isHermitian_sshHamiltonian (v w l k : ℝ) :
    (sshHamiltonian v w l k).IsHermitian :=
  TauCeti.isHermitian_pauli (sshBlochVec v w l k)

/-- The two-band SSH Bloch Hamiltonian is traceless for all real parameters `(v, w, l, k)`. -/
theorem trace_sshHamiltonian (v w l k : ℝ) :
    (sshHamiltonian v w l k).trace = 0 :=
  TauCeti.trace_pauli (sshBlochVec v w l k)

/-- Square of the SSH Bloch Hamiltonian:
`H(k)^2 = (v^2 + w^2 + 2 v w cos (k l)) I₂`, yielding symmetric band energies
`± √(v^2 + w^2 + 2 v w cos (k l))`. -/
theorem sshHamiltonian_sq (v w l k : ℝ) :
    (sshHamiltonian v w l k) ^ 2 =
      ((v ^ 2 + w ^ 2 + 2 * v * w * Real.cos (k * l) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq, sshHamiltonian_def, TauCeti.pauli_mul_self]
  congr 2
  calc
    sshBlochVec v w l k ⬝ᵥ sshBlochVec v w l k
      = (v + w * Real.cos (k * l)) ^ 2 + (w * Real.sin (k * l)) ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three, sshBlochVec_zero, sshBlochVec_one,
          sshBlochVec_two]
        ring
    _ = v ^ 2 + w ^ 2 * (Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2) +
          2 * v * w * Real.cos (k * l) := by ring
    _ = v ^ 2 + w ^ 2 + 2 * v * w * Real.cos (k * l) := by rw [Real.cos_sq_add_sin_sq]; ring

/-- For nonzero lattice constant `l ≠ 0`, the SSH band gap closes at some quasimomentum `k`
(`sshHamiltonian v w l k = 0`) if and only if `|v| = |w|`. -/
theorem exists_sshHamiltonian_eq_zero_iff {v w l : ℝ} (hl : l ≠ 0) :
    (∃ k : ℝ, sshHamiltonian v w l k = 0) ↔ |v| = |w| := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hne
    have h10 : sshHamiltonian v w l k 1 0 = 0 := by rw [hk]; rfl
    rw [sshHamiltonian_apply] at h10
    exact sshContour_ne_zero_of_abs_ne hne l k (by simpa using h10)
  · intro habs
    rcases abs_eq_abs.mp habs with rfl | rfl
    · refine ⟨Real.pi / l, ?_⟩
      have hvec : sshBlochVec v v l (Real.pi / l) = 0 := by
        ext i
        fin_cases i <;> simp [div_mul_cancel₀ _ hl]
      rw [sshHamiltonian_def, hvec, map_zero]
    · refine ⟨0, ?_⟩
      have hvec : sshBlochVec (-w) w l 0 = 0 := by
        ext i
        fin_cases i <;> simp
      rw [sshHamiltonian_def, hvec, map_zero]

/-! ### 2. Brillouin-zone winding number via `TauCeti.Contour.windingNumber` -/

/-- Winding number of the SSH Bloch contour `k ↦ sshContour v w l k` around the origin `0 ∈ ℂ`
over one Brillouin-zone period `k ∈ [0, 2π / l]`. -/
noncomputable def sshWindingNumber (v w l : ℝ) : ℂ :=
  TauCeti.Contour.windingNumber (sshContour v w l) 0 (2 * Real.pi / l) 0

/-- Unfolding identity for `sshWindingNumber`. -/
theorem sshWindingNumber_def (v w l : ℝ) :
    sshWindingNumber v w l =
      TauCeti.Contour.windingNumber (sshContour v w l) 0 (2 * Real.pi / l) 0 := by rfl

private lemma intervalIntegrable_circleMap_index_reparam {v w : ℝ} (hvw : |v| ≠ |w|)
    {φ : ℝ → ℝ} {c a b : ℝ} (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ c t) :
    IntervalIntegrable
      (fun t => ((circleMap (v : ℂ) w ∘ φ) t - 0)⁻¹ * deriv (circleMap (v : ℂ) w ∘ φ) t)
      volume a b := by
  let γ : ℝ → ℂ := circleMap (v : ℂ) w
  have hγ_diff : ∀ u ∈ φ '' Set.uIcc a b, DifferentiableAt ℝ γ u :=
    fun u _ => differentiable_circleMap (v : ℂ) w u
  have hγ'_cont : ContinuousOn (deriv γ) (φ '' Set.uIcc a b) :=
    (Complex.continuous_deriv_circleMap (v : ℂ) w).continuousOn
  have hcomp_deriv : ContinuousOn (deriv (γ ∘ φ)) (Set.uIcc a b) :=
    TauCeti.Contour.continuousOn_deriv_comp_reparam hφ continuousOn_const hγ_diff hγ'_cont
  have hcomp_cont : ContinuousOn (γ ∘ φ) (Set.uIcc a b) :=
    (continuous_circleMap (v : ℂ) w).continuousOn.comp (HasDerivAt.continuousOn hφ)
      (Set.mapsTo_image φ _)
  exact TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcomp_cont
    (fun t _ => circleMap_ne_zero_of_abs_ne hvw (φ t)) hcomp_deriv.intervalIntegrable

private lemma windingNumber_circleMap_comp_reparam {v w : ℝ} (hvw : |v| ≠ |w|)
    {φ : ℝ → ℝ} {c a b : ℝ} (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ c t) :
    TauCeti.Contour.windingNumber (circleMap (v : ℂ) w ∘ φ) a b 0 =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ u in φ a..φ b, (circleMap (v : ℂ) w u - 0)⁻¹ * deriv (circleMap (v : ℂ) w) u := by
  let γ : ℝ → ℂ := circleMap (v : ℂ) w
  have hcomp_cont : ContinuousOn (γ ∘ φ) (Set.uIcc a b) :=
    (continuous_circleMap (v : ℂ) w).continuousOn.comp (HasDerivAt.continuousOn hφ)
      (Set.mapsTo_image φ _)
  have hw := TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcomp_cont
    (fun t _ => circleMap_ne_zero_of_abs_ne hvw (φ t))
    (intervalIntegrable_circleMap_index_reparam hvw hφ)
  have hf_cont : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (γ '' (φ '' Set.uIcc a b)) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
    rintro z ⟨u, _, rfl⟩
    exact sub_ne_zero.mpr (circleMap_ne_zero_of_abs_ne hvw u)
  have hrep := TauCeti.Contour.integral_deriv_smul_comp_reparam (γ := γ)
    (f := fun z : ℂ => (z - 0)⁻¹) hφ continuousOn_const
    (fun u _ => differentiable_circleMap (v : ℂ) w u)
    (Complex.continuous_deriv_circleMap (v : ℂ) w).continuousOn hf_cont
  simp only [smul_eq_mul, mul_comm (deriv _ _)] at hrep
  rw [hw, hrep]

/-- For positive lattice constant `0 < l` and non-critical hoppings `|v| ≠ |w|`, linear
reparametrization `θ = k l` identifies `sshWindingNumber v w l` over `[0, 2π / l]` with the
canonical `circleMap (v : ℂ) w` winding number over `[0, 2π]`. -/
theorem sshWindingNumber_eq_circleMap_windingNumber {v w l : ℝ} (hl : 0 < l) (hvw : |v| ≠ |w|) :
    sshWindingNumber v w l =
      TauCeti.Contour.windingNumber (circleMap (v : ℂ) w) 0 (2 * Real.pi) 0 := by
  have hcurve : sshContour v w l = circleMap (v : ℂ) w ∘ fun k : ℝ => k * l := by
    ext k
    exact sshContour_def v w l k
  rw [sshWindingNumber_def, hcurve]
  have hφ : ∀ t ∈ Set.uIcc 0 (2 * Real.pi / l), HasDerivAt (fun k : ℝ => k * l) l t :=
    fun t _ => by simpa using (hasDerivAt_id t).mul_const l
  have hlhs := windingNumber_circleMap_comp_reparam hvw hφ
  simp only [zero_mul, div_mul_cancel₀ _ hl.ne'] at hlhs
  rw [hlhs]
  exact (TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    (continuous_circleMap (v : ℂ) w).continuousOn
    (fun θ _ => circleMap_ne_zero_of_abs_ne hvw θ)
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
      (continuous_circleMap (v : ℂ) w).continuousOn
      (fun θ _ => circleMap_ne_zero_of_abs_ne hvw θ)
      ((Complex.continuous_deriv_circleMap (v : ℂ) w).intervalIntegrable 0 (2 * Real.pi)))).symm

private lemma circleMap_neg_radius_eq_shift (v w θ : ℝ) :
    circleMap (v : ℂ) w θ = circleMap (v : ℂ) (-w) (θ + Real.pi) := by
  rw [circleMap, circleMap, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  ring

private lemma periodic_circleMap_index_integrand (v R : ℝ) :
    Function.Periodic
      (fun u : ℝ => (circleMap (v : ℂ) R u - 0)⁻¹ * deriv (circleMap (v : ℂ) R) u)
      (2 * Real.pi) := by
  intro u
  have hc : circleMap (v : ℂ) R (u + 2 * Real.pi) = circleMap (v : ℂ) R u :=
    periodic_circleMap (v : ℂ) R u
  have hd : deriv (circleMap (v : ℂ) R) (u + 2 * Real.pi) = deriv (circleMap (v : ℂ) R) u := by
    rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 R u]
  simp only [hc, hd]

private lemma windingNumber_circleMap_eq_abs {v w : ℝ} (hvw : |v| ≠ |w|) :
    TauCeti.Contour.windingNumber (circleMap (v : ℂ) w) 0 (2 * Real.pi) 0 =
      TauCeti.Contour.windingNumber (circleMap (v : ℂ) |w|) 0 (2 * Real.pi) 0 := by
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw]
  · rw [abs_of_neg hw]
    have hvw_neg : |v| ≠ |-w| := by rwa [abs_neg]
    have hcurve : circleMap (v : ℂ) w = circleMap (v : ℂ) (-w) ∘ (fun θ : ℝ => θ + Real.pi) :=
      funext (circleMap_neg_radius_eq_shift v w)
    have hφ : ∀ t ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt (fun θ : ℝ => θ + Real.pi) 1 t :=
      fun t _ => (hasDerivAt_id t).add_const Real.pi
    rw [hcurve, windingNumber_circleMap_comp_reparam hvw_neg hφ, zero_add]
    have hper :
        (∫ u in Real.pi..(2 * Real.pi + Real.pi),
            (circleMap (v : ℂ) (-w) u - 0)⁻¹ * deriv (circleMap (v : ℂ) (-w)) u) =
          ∫ u in (0 : ℝ)..(2 * Real.pi),
            (circleMap (v : ℂ) (-w) u - 0)⁻¹ * deriv (circleMap (v : ℂ) (-w)) u := by
      rw [add_comm (2 * Real.pi) Real.pi]
      simpa using (periodic_circleMap_index_integrand v (-w)).intervalIntegral_add_eq Real.pi 0
    rw [hper]
    exact (TauCeti.Contour.windingNumber_eq_integral_of_avoidance
      (continuous_circleMap (v : ℂ) (-w)).continuousOn
      (fun θ _ => circleMap_ne_zero_of_abs_ne hvw_neg θ)
      (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
        (continuous_circleMap (v : ℂ) (-w)).continuousOn
        (fun θ _ => circleMap_ne_zero_of_abs_ne hvw_neg θ)
        ((Complex.continuous_deriv_circleMap (v : ℂ) (-w)).intervalIntegrable _ _))).symm

/-- In the topological phase `|v| < |w|` (for any nonzero lattice constant `0 < l`), the SSH
Brillouin-zone winding number equals `1`. -/
theorem sshWindingNumber_eq_one_of_abs_lt {v w l : ℝ} (hl : 0 < l) (hvw : |v| < |w|) :
    sshWindingNumber v w l = 1 := by
  rw [sshWindingNumber_eq_circleMap_windingNumber hl hvw.ne,
    windingNumber_circleMap_eq_abs hvw.ne]
  refine TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt ?_
  simpa [dist_zero_left, Complex.norm_real, Real.norm_eq_abs] using hvw

/-- In the trivial phase `|w| < |v|` (for any positive lattice constant `0 < l`), the SSH
Brillouin-zone winding number equals `0`. -/
theorem sshWindingNumber_eq_zero_of_abs_gt {v w l : ℝ} (hl : 0 < l) (hwv : |w| < |v|) :
    sshWindingNumber v w l = 0 := by
  rw [sshWindingNumber_eq_circleMap_windingNumber hl hwv.ne',
    windingNumber_circleMap_eq_abs hwv.ne']
  refine TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist (abs_nonneg w) ?_
  simpa [dist_zero_left, Complex.norm_real, Real.norm_eq_abs] using hwv

/-- For any non-critical hopping pair `|v| ≠ |w|` and `0 < l`, the SSH Brillouin-zone winding
number takes quantized values in `{0, 1}`. -/
theorem sshWindingNumber_mem_of_abs_ne {v w l : ℝ} (hl : 0 < l) (hvw : |v| ≠ |w|) :
    sshWindingNumber v w l ∈ ({0, 1} : Set ℂ) := by
  rcases lt_or_gt_of_ne hvw with hlt | hgt
  · simp [sshWindingNumber_eq_one_of_abs_lt hl hlt]
  · simp [sshWindingNumber_eq_zero_of_abs_gt hl hgt]

/-! ### 3. Time-dependent driven SSH model and neighborhood asymptotics -/

/-- Periodically driven intracell hopping amplitude `v(t) = a + cos (ω t)` of the phonon-modulated
two-band SSH model (with unit intercell hopping `w = 1`). -/
noncomputable def sshDrivenHopping (a ω t : ℝ) : ℝ :=
  a + Real.cos (ω * t)

/-- Unfolding identity for `sshDrivenHopping`. -/
theorem sshDrivenHopping_def (a ω t : ℝ) :
    sshDrivenHopping a ω t = a + Real.cos (ω * t) := by rfl

/-- In the topological phase transition driving regime `0 < a < 2` (with `ω ≠ 0` and `0 < l`),
the driven SSH model with `v(t) = a + cos (ω t)` and `w = 1`:
1. starts in the trivial winding sector `sshWindingNumber = 0` at `t = 0`,
2. transitions to the topological winding sector `sshWindingNumber = 1` at half-period
   `t = π / ω`,
3. undergoes exact band-gap closure `H(π / l) = 0` at the Brillouin-zone boundary `k = π / l` at
   some time `t ∈ [0, π / |ω|]`, and
4. inverts the sign of the pseudospin `x`-component `d_x(π / l)` from positive (`> 0`) at `t = 0`
   to negative (`< 0`) at `t = π / ω` (realizing polar rotation angle `Θ = π`). -/
theorem sshDriven_tpt_winding_flip {a ω l : ℝ} (ha0 : 0 < a) (ha2 : a < 2) (hω : ω ≠ 0)
    (hl : 0 < l) :
    sshWindingNumber (sshDrivenHopping a ω 0) 1 l = 0 ∧
      sshWindingNumber (sshDrivenHopping a ω (Real.pi / ω)) 1 l = 1 ∧
      (∃ t ∈ Set.Icc 0 (Real.pi / |ω|),
        sshHamiltonian (sshDrivenHopping a ω t) 1 l (Real.pi / l) = 0) ∧
      (0 < sshBlochVec (sshDrivenHopping a ω 0) 1 l (Real.pi / l) 0 ∧
        sshBlochVec (sshDrivenHopping a ω (Real.pi / ω)) 1 l (Real.pi / l) 0 < 0) := by
  have hw0 : sshWindingNumber (sshDrivenHopping a ω 0) 1 l = 0 := by
    refine sshWindingNumber_eq_zero_of_abs_gt hl ?_
    simp only [sshDrivenHopping_def, mul_zero, Real.cos_zero, abs_one]
    rw [abs_of_pos (by linarith)]
    linarith
  have hwpi : sshWindingNumber (sshDrivenHopping a ω (Real.pi / ω)) 1 l = 1 := by
    refine sshWindingNumber_eq_one_of_abs_lt hl ?_
    simp only [sshDrivenHopping_def, mul_div_cancel₀ _ hω, Real.cos_pi, abs_one]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hgap : ∃ t ∈ Set.Icc 0 (Real.pi / |ω|),
      sshHamiltonian (sshDrivenHopping a ω t) 1 l (Real.pi / l) = 0 := by
    have hω_pos : 0 < |ω| := abs_pos.mpr hω
    let t₀ : ℝ := Real.arccos (1 - a) / |ω|
    have ht₀_mem : t₀ ∈ Set.Icc 0 (Real.pi / |ω|) :=
      ⟨div_nonneg (Real.arccos_nonneg _) hω_pos.le,
        div_le_div_of_nonneg_right (Real.arccos_le_pi _) hω_pos.le⟩
    have hcos_t₀ : Real.cos (ω * t₀) = 1 - a := by
      have habs_mul : |ω * t₀| = Real.arccos (1 - a) := by
        rw [abs_mul, abs_of_nonneg ht₀_mem.1, mul_div_cancel₀ _ hω_pos.ne']
      rw [← Real.cos_abs, habs_mul]
      exact Real.cos_arccos (by linarith) (by linarith)
    refine ⟨t₀, ht₀_mem, ?_⟩
    have hvec : sshBlochVec (sshDrivenHopping a ω t₀) 1 l (Real.pi / l) = 0 := by
      ext i
      fin_cases i <;>
        simp [sshDrivenHopping_def, hcos_t₀, div_mul_cancel₀ _ hl.ne']
    rw [sshHamiltonian_def, hvec, map_zero]
  have hsign : 0 < sshBlochVec (sshDrivenHopping a ω 0) 1 l (Real.pi / l) 0 ∧
      sshBlochVec (sshDrivenHopping a ω (Real.pi / ω)) 1 l (Real.pi / l) 0 < 0 := by
    constructor
    · simp only [sshBlochVec_zero, sshDrivenHopping_def, mul_zero, Real.cos_zero,
        div_mul_cancel₀ _ hl.ne', Real.cos_pi]
      linarith
    · simp only [sshBlochVec_zero, sshDrivenHopping_def, mul_div_cancel₀ _ hω,
        div_mul_cancel₀ _ hl.ne', Real.cos_pi]
      linarith
  exact ⟨hw0, hwpi, hgap, hsign⟩

/-- In the non-topological driving regime `2 < a` (with `0 < l`), at every time `t`:
1. the Brillouin-zone winding number stays fixed at `0`,
2. the zone-boundary pseudospin component `d_x(π / l)` remains strictly positive (`> 0`), so no
   band inversion occurs (`Θ = 0`), and
3. the corresponding averaged geometric pumping probability vanishes (`pGeom 0 = 0`). -/
theorem sshDriven_trivial_winding_zero {a ω l : ℝ} (ha : 2 < a) (hl : 0 < l) (t : ℝ) :
    sshWindingNumber (sshDrivenHopping a ω t) 1 l = 0 ∧
      0 < sshBlochVec (sshDrivenHopping a ω t) 1 l (Real.pi / l) 0 ∧
      pGeom 0 = 0 := by
  have hcos : -1 ≤ Real.cos (ω * t) := Real.neg_one_le_cos (ω * t)
  refine ⟨?_, ?_, pGeom_zero⟩
  · refine sshWindingNumber_eq_zero_of_abs_gt hl ?_
    rw [abs_one, sshDrivenHopping_def, abs_of_pos (by linarith)]
    linarith
  · simp only [sshBlochVec_zero, sshDrivenHopping_def, div_mul_cancel₀ _ hl.ne', Real.cos_pi]
    linarith

/-- When `2 < a`, the driven SSH Bloch Hamiltonian remains gapped (`≠ 0`) across all times `t`,
lattice constants `l`, and quasimomenta `k`. -/
theorem sshHamiltonian_driven_ne_zero_of_two_lt {a : ℝ} (ha : 2 < a) (ω t l k : ℝ) :
    sshHamiltonian (sshDrivenHopping a ω t) 1 l k ≠ 0 := by
  intro h0
  have h10 : sshHamiltonian (sshDrivenHopping a ω t) 1 l k 1 0 = 0 := by rw [h0]; rfl
  rw [sshHamiltonian_apply] at h10
  have habs : |sshDrivenHopping a ω t| ≠ |(1 : ℝ)| := by
    have hcos : -1 ≤ Real.cos (ω * t) := Real.neg_one_le_cos (ω * t)
    rw [abs_one, sshDrivenHopping_def, abs_of_pos (by linarith)]
    linarith
  exact sshContour_ne_zero_of_abs_ne habs l k (by simpa using h10)

/-- Phase-averaged geometric pumping `pGeom` is continuous across all polar angles `Θ : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_pGeom : Continuous pGeom := by
  rw [funext pGeom_eq]
  fun_prop

/-- As `Θ` approaches the band-inversion angle `π`, `pGeom Θ` converges to the universal maximum
`1 / 2`. -/
theorem tendsto_pGeom_pi : Filter.Tendsto pGeom (𝓝 Real.pi) (𝓝 (1 / 2)) := by
  rw [← pGeom_pi]
  exact continuous_pGeom.tendsto Real.pi

/-- As `Θ` approaches the non-inverting angle `0`, `pGeom Θ` converges to `0`. -/
theorem tendsto_pGeom_zero : Filter.Tendsto pGeom (𝓝 0) (𝓝 0) := by
  nth_rw 2 [← pGeom_zero]
  exact continuous_pGeom.tendsto 0

/-- In every open neighborhood strip `U = (π - ε, π) × (-π / 2, π / 2)` (`0 < ε ≤ π`) left of
`Θ = π`:
1. `U` has strictly positive normalized 2D phase measure `phaseMeasure2D U > 0`,
2. the stable subset `U ∩ stableSet2D` has `phaseMeasure2D` measure `0`,
3. the ergodic unstable subset `U ∩ unstableSet2D` carries full measure `phaseMeasure2D U`, and
4. for every tolerance `δ > 0`, `pGeom Θ` stays within `δ` of `1 / 2` on `(π - ε', π)` for
   sufficiently small `ε' > 0`. -/
theorem unstable_full_measure_near_pi {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi) :
    let U : Set (ℝ × ℝ) :=
      Set.Ioo (Real.pi - ε) Real.pi ×ˢ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
    0 < phaseMeasure2D U ∧
      phaseMeasure2D (U ∩ stableSet2D) = 0 ∧
      phaseMeasure2D (U ∩ unstableSet2D) = phaseMeasure2D U ∧
      ∀ δ > 0, ∃ ε' > 0, ∀ Θ ∈ Set.Ioo (Real.pi - ε') Real.pi, |pGeom Θ - 1 / 2| < δ := by
  intro U
  have hU_meas : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hU_sub : U ⊆ phaseDomain2D := by
    rw [phaseDomain2D_def]
    exact Set.prod_mono
      (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)
      (fun y hy => ⟨hy.1.le, hy.2.le⟩)
  have hU_pos : 0 < phaseMeasure2D U := by
    rw [phaseMeasure2D_def, smul_apply, smul_eq_mul, Measure.restrict_apply hU_meas,
      Set.inter_eq_left.mpr hU_sub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, show Real.pi - (Real.pi - ε) = ε by ring,
      show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring]
    exact ENNReal.mul_pos
      (ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top).ne'
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε0).ne'
        (ENNReal.ofReal_pos.mpr Real.pi_pos).ne').ne'
  have hU_stable : phaseMeasure2D (U ∩ stableSet2D) = 0 :=
    measure_mono_null Set.inter_subset_right phaseMeasure2D_stableSet2D
  have hU_unstable : phaseMeasure2D (U ∩ unstableSet2D) = phaseMeasure2D U := by
    have hpart := measure_inter_add_sdiff U measurableSet_stableSet2D (μ := phaseMeasure2D)
    rw [hU_stable, zero_add, Set.sdiff_eq, ← unstableSet2D_eq_compl] at hpart
    exact hpart
  have hcont : ∀ δ > 0, ∃ ε' > 0, ∀ Θ ∈ Set.Ioo (Real.pi - ε') Real.pi, |pGeom Θ - 1 / 2| < δ := by
    intro δ hδ
    obtain ⟨ε', hε', hball⟩ := Metric.tendsto_nhds_nhds.mp tendsto_pGeom_pi δ hδ
    refine ⟨ε', hε', fun Θ hΘ => ?_⟩
    have hdist : dist Θ Real.pi < ε' := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hΘ.2)]
      linarith [hΘ.1]
    simpa [Real.dist_eq] using hball hdist
  exact ⟨hU_pos, hU_stable, hU_unstable, hcont⟩

/-- In every open neighborhood strip `V = (0, ε) × (-π / 2, π / 2)` (`0 < ε ≤ π`) right of
`Θ = 0`, the unstable subset carries full positive `phaseMeasure2D` measure while `pGeom Θ`
becomes arbitrarily small as `ε → 0`. -/
theorem unstable_full_measure_near_zero {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi) :
    let V : Set (ℝ × ℝ) := Set.Ioo 0 ε ×ˢ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
    0 < phaseMeasure2D V ∧
      phaseMeasure2D (V ∩ stableSet2D) = 0 ∧
      phaseMeasure2D (V ∩ unstableSet2D) = phaseMeasure2D V ∧
      ∀ δ > 0, ∃ ε' > 0, ∀ Θ ∈ Set.Ioo 0 ε', pGeom Θ < δ := by
  intro V
  have hV_meas : MeasurableSet V := measurableSet_Ioo.prod measurableSet_Ioo
  have hV_sub : V ⊆ phaseDomain2D := by
    rw [phaseDomain2D_def]
    exact Set.prod_mono
      (fun x hx => ⟨hx.1.le, hx.2.le.trans hεpi⟩)
      (fun y hy => ⟨hy.1.le, hy.2.le⟩)
  have hV_pos : 0 < phaseMeasure2D V := by
    rw [phaseMeasure2D_def, smul_apply, smul_eq_mul, Measure.restrict_apply hV_meas,
      Set.inter_eq_left.mpr hV_sub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, sub_zero, show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring]
    exact ENNReal.mul_pos
      (ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top).ne'
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε0).ne'
        (ENNReal.ofReal_pos.mpr Real.pi_pos).ne').ne'
  have hV_stable : phaseMeasure2D (V ∩ stableSet2D) = 0 :=
    measure_mono_null Set.inter_subset_right phaseMeasure2D_stableSet2D
  have hV_unstable : phaseMeasure2D (V ∩ unstableSet2D) = phaseMeasure2D V := by
    have hpart := measure_inter_add_sdiff V measurableSet_stableSet2D (μ := phaseMeasure2D)
    rw [hV_stable, zero_add, Set.sdiff_eq, ← unstableSet2D_eq_compl] at hpart
    exact hpart
  have hcont : ∀ δ > 0, ∃ ε' > 0, ∀ Θ ∈ Set.Ioo 0 ε', pGeom Θ < δ := by
    intro δ hδ
    obtain ⟨ε', hε', hball⟩ := Metric.tendsto_nhds_nhds.mp tendsto_pGeom_zero δ hδ
    refine ⟨ε', hε', fun Θ hΘ => ?_⟩
    have hdist : dist Θ 0 < ε' := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hΘ.1]
      exact hΘ.2
    have habs : |pGeom Θ - 0| < δ := by simpa [Real.dist_eq] using hball hdist
    rw [sub_zero, abs_of_nonneg (pGeom_nonneg Θ)] at habs
    exact habs
  exact ⟨hV_pos, hV_stable, hV_unstable, hcont⟩

/-! ### 4. Chiral and particle-hole symmetries -/

/-- Chiral (sublattice) symmetry of the two-band SSH Bloch Hamiltonian:
`σ_z H(k) σ_z = -H(k)` for all `(v, w, l, k)`. -/
theorem chiral_sshHamiltonian (v w l k : ℝ) :
    TauCeti.pauli ![0, 0, 1] * sshHamiltonian v w l k * TauCeti.pauli ![0, 0, 1] =
      -sshHamiltonian v w l k := by
  rw [sshHamiltonian_apply, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Class BDI antiunitary particle-hole conjugation `Ξ M Ξ⁻¹ = σ_z M^* σ_z` for `Ξ = σ_z K`,
where `K` is entrywise complex conjugation. -/
noncomputable def bdiParticleHoleConj (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1] * M.map star * TauCeti.pauli ![0, 0, 1]

/-- Unfolding identity for `bdiParticleHoleConj`. -/
theorem bdiParticleHoleConj_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bdiParticleHoleConj M =
      TauCeti.pauli ![0, 0, 1] * M.map star * TauCeti.pauli ![0, 0, 1] := by rfl

/-- Closed entrywise formula for `bdiParticleHoleConj`. -/
theorem bdiParticleHoleConj_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bdiParticleHoleConj M = !![star (M 0 0), -star (M 0 1); -star (M 1 0), star (M 1 1)] := by
  rw [bdiParticleHoleConj_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `bdiParticleHoleConj` is multiplicative on `2 × 2` complex matrices. -/
theorem bdiParticleHoleConj_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    bdiParticleHoleConj (A * B) = bdiParticleHoleConj A * bdiParticleHoleConj B := by
  rw [bdiParticleHoleConj_apply, bdiParticleHoleConj_apply, bdiParticleHoleConj_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul] <;> ring

/-- `bdiParticleHoleConj` is an involution (`Ξ^2 = +1`, Altland–Zirnbauer class BDI). -/
theorem bdiParticleHoleConj_involutive : Function.Involutive bdiParticleHoleConj := by
  intro M
  rw [bdiParticleHoleConj_apply, bdiParticleHoleConj_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Momentum-space BDI particle-hole symmetry of the SSH Bloch Hamiltonian:
`σ_z H(k)^* σ_z = -H(-k)`. -/
theorem bdiParticleHoleConj_sshHamiltonian (v w l k : ℝ) :
    bdiParticleHoleConj (sshHamiltonian v w l k) = -sshHamiltonian v w l (-k) := by
  rw [bdiParticleHoleConj_apply, sshHamiltonian_apply, sshHamiltonian_apply]
  have hstar_contour : star (sshContour v w l k) = sshContour v w l (-k) := by
    rw [sshContour_eq_blochVec, sshContour_eq_blochVec, star_add, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal, sshBlochVec_zero, sshBlochVec_one,
      sshBlochVec_zero, sshBlochVec_one, neg_mul, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hcontour_neg : sshContour v w l k = star (sshContour v w l (-k)) := by
    rw [← hstar_contour, star_star]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hcontour_neg]

/-- At each fixed quasimomentum mode treated as an independent two-band pseudospin Hamiltonian
`H = d · σ`, antiunitary pseudospin particle-hole conjugation `Ξ = -i σ_y K` (`timeReversalConj`)
satisfies `Ξ (d · σ) Ξ⁻¹ = -(d · σ)`. -/
theorem particleHoleConj_blochHamiltonian (d : Fin 3 → ℝ) :
    timeReversalConj (TauCeti.pauli d) = -TauCeti.pauli d := by
  rw [timeReversalConj_apply, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [star_sub, star_add, star_mul] <;> ring

/-- Fixed-quasimomentum pseudospin particle-hole symmetry of the SSH Bloch Hamiltonian:
`timeReversalConj (sshHamiltonian v w l k) = -sshHamiltonian v w l k`. -/
theorem particleHoleConj_sshHamiltonian (v w l k : ℝ) :
    timeReversalConj (sshHamiltonian v w l k) = -sshHamiltonian v w l k :=
  particleHoleConj_blochHamiltonian (sshBlochVec v w l k)

/-- **Particle-hole-symmetric SSH mode propagator in `SU(2)`**: at any fixed quasimomentum `k`
with driven hoppings `v w : ℝ → ℝ`, any Schrödinger propagator `U` satisfying `U 0 = 1` and
`∂_τ U(τ) = -i H(k; τ) U(τ)` preserves `timeReversalConj (U t) = U t`, belongs to `SU(2)` for
all `t : ℝ`, and yields a well-defined `TauCeti.SU2` trajectory element. -/
theorem ssh_propagator_mem_SU2 {v w : ℝ → ℝ} (l k : ℝ) {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU0 : U 0 = 1)
    (hODE : ∀ τ, HasDerivAt U (-Complex.I • (sshHamiltonian (v τ) (w τ) l k * U τ)) τ)
    (t : ℝ) :
    timeReversalConj (U t) = U t ∧ U t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h := schrodinger_propagator_unitary_and_timeReversal hU0
    (fun τ => isHermitian_sshHamiltonian (v τ) (w τ) l k)
    (fun τ => particleHoleConj_sshHamiltonian (v τ) (w τ) l k) hODE t
  exact ⟨h.2.1, h.2.2⟩

end Papers.arxiv_2107_05560
