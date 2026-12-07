module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_02678.KeplerianQNS
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General Eccentric Keplerian Spherical Modal Decomposition and ODE Verification

Formalization of the Jordan eigenvector decomposition, initial spherical modal constants,
geometric mode shapes, linearized LVLH ODE verification, and Section 4.1 structural properties of
Burnett and Schaub (`arXiv:2112.02678v1`), building on `KeplerianOrbit` and `KeplerianQNS`:

- Jordan eigenvector matrix `Vmat` and inverse `VmatInv` realizing `keplerSphericalConstants`,
  Jordan eigenstructure `LambdaXs *ᵥ vMode i = 0` (`i < 5`) and `LambdaXs *ᵥ vMode 5 = vMode 4`,
  equivalence of the no-drift modal condition `c₆ = 0` with linearized `δa = 0`, and compiling
  counterexample to the `c₁` subscript omission in Eq. (25a).
- Full modal decomposition `keplerMode` / `keplerModalState`, initial-state recovery
  `keplerModalState_self`, rectilinear along-track mode 1 (`keplerMode_zero_eq`), in-plane /
  out-of-plane decoupling (`keplerMode_outOfPlane_planar_zero`,
  `keplerMode_inPlane_outOfPlane_zero`), exact offset-circle mode 5 (`keplerMode_four_circle`),
  drift-mode decomposition (`keplerMode_five_eq`), and `c₁` along-track shift invariance.
- Linearized eccentric Keplerian ODE `HasDerivAt o.Gc ...` and exact ODE solutions
  `hasDerivAt_keplerMode`, `hasDerivAt_keplerModalState`, plus a joint eccentric inclined witness.

## Main declarations

- `Papers.arxiv_2112_02678.KeplerChiefOrbit.Vmat`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.VmatInv`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.vMode`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerSphericalConstants`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.LambdaXs_mulVec_vMode_of_lt_five`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.LambdaXs_mulVec_vMode_five`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.Vmat_mulVec_keplerSphericalConstants`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerSphericalConstants_drift_eq_zero_iff_linear_da`,
  `Papers.arxiv_2112_02678.counterexample_kepler_c1_typo`.
- `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerMode`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerModalState`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerModalState_self`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerMode_zero_eq`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerMode_outOfPlane_planar_zero`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerMode_inPlane_outOfPlane_zero`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.modeFiveCenter`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerMode_four_circle`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerMode_five_eq`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.keplerModalState_x_eq_of_eq_ne_zero`.
- `Papers.arxiv_2112_02678.KeplerChiefOrbit.aLvlhTheta`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.Gc`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_Gc`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_FmatInv_mul_Pxs`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_keplerMode`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_keplerModalState`.
- `Papers.arxiv_2112_02678.eccentricInclinedWitness`,
  `Papers.arxiv_2112_02678.eccentricInclinedWitness_properties`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(`arXiv:2112.02678v1`):
- Section 2.1 (Eq. (23), Eq. (25), Eq. (17), line 332):
  `Vmat`, `VmatInv`, `keplerSphericalConstants`, `LambdaXs_mulVec_vMode_of_lt_five`,
  `LambdaXs_mulVec_vMode_five`, `keplerModalState_self`, `keplerMode_five_eq`,
  `counterexample_kepler_c1_typo`.
- Section 4.1 (Table 1, lines 688, 713--745): `keplerMode_zero_eq`,
  `keplerMode_outOfPlane_planar_zero`, `keplerMode_inPlane_outOfPlane_zero`,
  `keplerMode_four_circle`, `keplerSphericalConstants_drift_eq_zero_iff_linear_da`,
  `keplerModalState_x_eq_of_eq_ne_zero`.

## Formalization notes

- Section 2.1, Eq. (25a) (`arXiv:2112.02678v1`): the displayed formula for `c₁` writes
  `-v_{t,0} / (v_{r,0} r) δr₀ + θ_{r,0}` without the initial subscript `0` on `r`.
  `keplerSphericalConstants` uses `o.r0`, under which `Vmat *ᵥ keplerSphericalConstants xs0 = xs0`
  holds identically, whereas `counterexample_kepler_c1_typo` proves that replacing `r₀` with
  `r(π)` fails to invert `Vmat` on the eccentric witness. See `README.md`
  (`## Formalization Notes`) for further details.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2112_02678

namespace KeplerChiefOrbit

/-! ### Jordan Eigenvector Matrix `[V_{R_{x_s}}]` and Initial Modal Constants -/

section JordanAndConstants

variable (o : KeplerChiefOrbit)

/-- Jordan eigenvector matrix `[V_{R_{x_s}}]` of `[Λ_{x_s}]` (Eq. (23)). -/
noncomputable def Vmat : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 ∧ j.1 = 4 then (2 * o.R21 * o.a / o.gamma) * o.A0 * o.C0 * o.gamma * o.a
  else if i.1 = 1 ∧ j.1 = 0 then 1
  else if i.1 = 1 ∧ j.1 = 4 then (2 * o.R21 * o.a / o.gamma) * (o.B0 + 1) ^ 2 * o.C0
  else if i.1 = 2 ∧ j.1 = 1 then 1 else if i.1 = 3 ∧ j.1 = 2 then 1
  else if i.1 = 3 ∧ j.1 = 4 then (2 * o.R21 * o.a / o.gamma) * o.B0 * o.gamma * o.a
  else if i.1 = 4 ∧ j.1 = 2 then -o.A0 / (o.gamma * o.a)
  else if i.1 = 4 ∧ j.1 = 4 then -(4 * o.R21 * o.a / o.gamma) * o.A0 * (o.B0 + 1)
  else if i.1 = 4 ∧ j.1 = 5 then 1 else if i.1 = 5 ∧ j.1 = 3 then 1 else 0

/-- Entrywise evaluation of `Vmat`. -/
@[simp, grind =] lemma Vmat_apply (i j : Fin 6) : o.Vmat i j =
    if i.1 = 0 ∧ j.1 = 4 then (2 * o.R21 * o.a / o.gamma) * o.A0 * o.C0 * o.gamma * o.a
    else if i.1 = 1 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 4 then (2 * o.R21 * o.a / o.gamma) * (o.B0 + 1) ^ 2 * o.C0
    else if i.1 = 2 ∧ j.1 = 1 then 1 else if i.1 = 3 ∧ j.1 = 2 then 1
    else if i.1 = 3 ∧ j.1 = 4 then (2 * o.R21 * o.a / o.gamma) * o.B0 * o.gamma * o.a
    else if i.1 = 4 ∧ j.1 = 2 then -o.A0 / (o.gamma * o.a)
    else if i.1 = 4 ∧ j.1 = 4 then -(4 * o.R21 * o.a / o.gamma) * o.A0 * (o.B0 + 1)
    else if i.1 = 4 ∧ j.1 = 5 then 1 else if i.1 = 5 ∧ j.1 = 3 then 1 else 0 := by rfl

/-- The `i`-th Jordan basis vector `vᵢ` (column `i` of `[V_{R_{x_s}}]`). -/
noncomputable def vMode (i : Fin 6) : Fin 6 → ℝ := fun j ↦ o.Vmat j i

/-- Unfolded formula for `vMode`. -/
theorem vMode_def (i : Fin 6) : o.vMode i = fun j ↦ o.Vmat j i := by rfl

/-- Coordinate evaluation of `vMode`. -/
@[simp, grind =] lemma vMode_apply (i j : Fin 6) : o.vMode i j = o.Vmat j i := by rfl

private lemma GsMat_θ₀_mulVec_vMode4 (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) : o.GsMat o.θ₀ *ᵥ ![0, o.Vmat 1 4, 0, 0, 0, 0] = o.vMode 4 := by
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  have hgam_ne := o.gamma_ne_zero (by linarith) he_lt
  have he1_ne : o.e ^ 2 - 1 ≠ 0 := by linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have h1e_ne : 1 - o.e ^ 2 ≠ 0 := (o.one_sub_e_sq_pos (by linarith) he_lt).ne'
  have hh_sq := o.h_sq hμ ha (by linarith) he_lt
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, GsMat_apply, vMode_apply, Vmat_apply]
  all_goals
    simp only [C0_def, vt_def, vr_def, r0_def, radius_def, ← kappa0_def, A0_def, o.gamma_eq,
      p_def, B0_def]
    field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk0_ne, hgam_ne, he1_ne, h1e_ne]
    (try simp only [hh_sq, p_def, kappa0_def, kappa_def]); ring

private lemma GsMatInv_θ₀_mulVec_vMode4 (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) :
    o.GsMatInv o.θ₀ *ᵥ o.vMode 4 = ![0, o.Vmat 1 4, 0, 0, 0, 0] := by
  rw [← o.GsMat_θ₀_mulVec_vMode4 hμ ha he_nonneg he_lt, Matrix.mulVec_mulVec,
    o.GsMatInv_mul_GsMat hμ ha he_nonneg he_lt hinc, Matrix.one_mulVec]

/-- All five non-drift Jordan basis vectors `v₁, ..., v₅` (`i < 5`) lie in `ker Λ_{x_s}`. -/
theorem LambdaXs_mulVec_vMode_of_lt_five (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) {i : Fin 6} (hi : i.1 < 5) :
    o.LambdaXs *ᵥ o.vMode i = 0 := by
  rw [LambdaXs_def, o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h0 : ∑ j : Fin 6, o.GsMatInv o.θ₀ 0 j * o.vMode i j = 0 := by
    fin_cases i
    · simp [Fin.sum_univ_six, GsMatInv_apply, vMode_apply, Vmat_apply]
    · simp [Fin.sum_univ_six, GsMatInv_apply, vMode_apply, Vmat_apply]
    · have hp_ne := o.p_ne_zero ha (by linarith) he_lt
      have hgam_ne := o.gamma_ne_zero (by linarith) he_lt
      simp only [Fin.sum_univ_six, GsMatInv_apply, vMode_apply, Vmat_apply, Fin.isValue,
        Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6).1) = 3 from rfl,
        show ((4 : Fin 6).1) = 4 from rfl, show ((5 : Fin 6).1) = 5 from rfl, and_self,
        and_false, false_and, ↓reduceIte, Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero,
        add_zero, zero_add, mul_one]
      rw [← vr0_def, o.vr0_eq_neg_A0]
      have hp_gam : o.p = -o.a * o.gamma := by rw [p_def, o.gamma_eq]; ring
      field_simp [hμ.ne', ha.ne', hp_ne, hgam_ne]; rw [hp_gam]; ring
    · simp [Fin.sum_univ_six, GsMatInv_apply, vMode_apply, Vmat_apply]
    · change (o.GsMatInv o.θ₀ *ᵥ o.vMode 4) 0 = 0
      rw [o.GsMatInv_θ₀_mulVec_vMode4 hμ ha he_nonneg he_lt hinc]; rfl
    · exfalso; simp at hi
  have hlam : o.LambdaDoe *ᵥ (o.GsMatInv o.θ₀ *ᵥ o.vMode i) = 0 := by
    ext k; fin_cases k <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, LambdaDoe_apply, Pi.zero_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6).1) = 3 from rfl,
        show ((4 : Fin 6).1) = 4 from rfl, show ((5 : Fin 6).1) = 5 from rfl, and_self,
        and_false, false_and, ↓reduceIte, Nat.reduceEqDiff, one_ne_zero, zero_ne_one, zero_mul,
        add_zero]
    rw [← Fin.sum_univ_six (f := fun j ↦ o.GsMatInv o.θ₀ 0 j * o.vMode i j), h0, mul_zero]
  rw [hlam, Matrix.mulVec_zero]

/-- The drift basis vector `v₆` (`i = 5`) is the generalized eigenvector mapped to `v₅` (`i = 4`):
`[Λ_{x_s}] v₆ = v₅`. -/
theorem LambdaXs_mulVec_vMode_five (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) :
    o.LambdaXs *ᵥ o.vMode 5 = o.vMode 4 := by
  have hgam_ne := o.gamma_ne_zero (by linarith) he_lt
  have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have heta_ne := o.eta_ne_zero (by linarith) he_lt
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have he1_ne : o.e ^ 2 - 1 ≠ 0 := by linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have hentry : o.R21 * (2 * o.h * o.a ^ 2 / o.μ) = o.Vmat 1 4 := by
    simp [Vmat_apply, o.B0_add_one, C0_def, R21_def, r0_def, radius_def, ← kappa0_def]
    field_simp [hμ.ne', ha.ne', hgam_ne, hk0_ne, hp_ne, hh_ne, heta_ne, he1_ne]
    rw [p_def]; ring
  rw [LambdaXs_def, o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hlam : o.LambdaDoe *ᵥ (o.GsMatInv o.θ₀ *ᵥ o.vMode 5) = ![0, o.Vmat 1 4, 0, 0, 0, 0] := by
    ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, LambdaDoe_apply,
      GsMatInv_apply, vMode_apply, Vmat_apply, hentry]
  rw [hlam, o.GsMat_θ₀_mulVec_vMode4 hμ ha he_nonneg he_lt]

/-- Fundamental solution constants `(c₁, ..., c₆)` in terms of initial spherical relative
coordinates `(δr₀, θ_{r,0}, φ_{r,0}, δṙ₀, θ̇_{r,0}, φ̇_{r,0})` (Eq. (25)). -/
noncomputable def keplerSphericalConstants (xs0 : Fin 6 → ℝ) : Fin 6 → ℝ := fun i ↦
  if i.1 = 0 then -(o.vt0 / (o.vr0 * o.r0)) * xs0 0 + xs0 1 else if i.1 = 1 then xs0 2
  else if i.1 = 2 then (1 / o.C0) * (((1 - o.r0 / o.p) * o.vt0 / o.vr0) * xs0 0 + o.C0 * xs0 3)
  else if i.1 = 3 then xs0 5
  else if i.1 = 4 then -(o.vt0 / (3 * o.vr0 * o.a)) * o.meanMotion * (o.r0 / o.p) * xs0 0
  else (o.μ / (o.h * o.r0 ^ 2)) * (1 + o.p / o.r0) * xs0 0 +
    (o.vr0 / (o.vt0 * o.r0)) * xs0 3 + xs0 4

/-- Unfolded formula for `keplerSphericalConstants`. -/
theorem keplerSphericalConstants_def (xs0 : Fin 6 → ℝ) :
    o.keplerSphericalConstants xs0 = fun i ↦
      if i.1 = 0 then -(o.vt0 / (o.vr0 * o.r0)) * xs0 0 + xs0 1 else if i.1 = 1 then xs0 2
      else if i.1 = 2 then (1 / o.C0) * (((1 - o.r0 / o.p) * o.vt0 / o.vr0) * xs0 0 + o.C0 * xs0 3)
      else if i.1 = 3 then xs0 5
      else if i.1 = 4 then -(o.vt0 / (3 * o.vr0 * o.a)) * o.meanMotion * (o.r0 / o.p) * xs0 0
      else (o.μ / (o.h * o.r0 ^ 2)) * (1 + o.p / o.r0) * xs0 0 +
        (o.vr0 / (o.vt0 * o.r0)) * xs0 3 + xs0 4 := by rfl

/-- Coordinate evaluation of `keplerSphericalConstants`. -/
@[simp, grind =] lemma keplerSphericalConstants_apply (xs0 : Fin 6 → ℝ) (i : Fin 6) :
    o.keplerSphericalConstants xs0 i =
      if i.1 = 0 then -(o.vt0 / (o.vr0 * o.r0)) * xs0 0 + xs0 1 else if i.1 = 1 then xs0 2
      else if i.1 = 2 then (1 / o.C0) * (((1 - o.r0 / o.p) * o.vt0 / o.vr0) * xs0 0 + o.C0 * xs0 3)
      else if i.1 = 3 then xs0 5
      else if i.1 = 4 then -(o.vt0 / (3 * o.vr0 * o.a)) * o.meanMotion * (o.r0 / o.p) * xs0 0
      else (o.μ / (o.h * o.r0 ^ 2)) * (1 + o.p / o.r0) * xs0 0 +
        (o.vr0 / (o.vt0 * o.r0)) * xs0 3 + xs0 4 := by rfl

/-- Explicit inverse matrix `[V_{R_{x_s}}]⁻¹` realizing `keplerSphericalConstants`. -/
noncomputable def VmatInv : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 ∧ j.1 = 0 then -(o.vt0 / (o.vr0 * o.r0)) else if i.1 = 0 ∧ j.1 = 1 then 1
  else if i.1 = 1 ∧ j.1 = 2 then 1
  else if i.1 = 2 ∧ j.1 = 0 then ((1 - o.r0 / o.p) * o.vt0) / (o.C0 * o.vr0)
  else if i.1 = 2 ∧ j.1 = 3 then 1 else if i.1 = 3 ∧ j.1 = 5 then 1
  else if i.1 = 4 ∧ j.1 = 0 then -(o.vt0 / (3 * o.vr0 * o.a)) * o.meanMotion * (o.r0 / o.p)
  else if i.1 = 5 ∧ j.1 = 0 then (o.μ / (o.h * o.r0 ^ 2)) * (1 + o.p / o.r0)
  else if i.1 = 5 ∧ j.1 = 3 then o.vr0 / (o.vt0 * o.r0) else if i.1 = 5 ∧ j.1 = 4 then 1 else 0

/-- Entrywise evaluation of `VmatInv`. -/
@[simp, grind =] lemma VmatInv_apply (i j : Fin 6) : o.VmatInv i j =
    if i.1 = 0 ∧ j.1 = 0 then -(o.vt0 / (o.vr0 * o.r0)) else if i.1 = 0 ∧ j.1 = 1 then 1
    else if i.1 = 1 ∧ j.1 = 2 then 1
    else if i.1 = 2 ∧ j.1 = 0 then ((1 - o.r0 / o.p) * o.vt0) / (o.C0 * o.vr0)
    else if i.1 = 2 ∧ j.1 = 3 then 1 else if i.1 = 3 ∧ j.1 = 5 then 1
    else if i.1 = 4 ∧ j.1 = 0 then -(o.vt0 / (3 * o.vr0 * o.a)) * o.meanMotion * (o.r0 / o.p)
    else if i.1 = 5 ∧ j.1 = 0 then (o.μ / (o.h * o.r0 ^ 2)) * (1 + o.p / o.r0)
    else if i.1 = 5 ∧ j.1 = 3 then o.vr0 / (o.vt0 * o.r0)
    else if i.1 = 5 ∧ j.1 = 4 then 1 else 0 := by rfl

/-- Action of `VmatInv` matches `keplerSphericalConstants`. -/
theorem VmatInv_mulVec (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (xs0 : Fin 6 → ℝ) : o.VmatInv *ᵥ xs0 = o.keplerSphericalConstants xs0 := by
  have hC0 := o.C0_ne_zero hμ ha he_nonneg he_lt
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, VmatInv_apply,
      keplerSphericalConstants_apply]
  field_simp [hC0]

/-- Right inverse identity `Vmat * VmatInv = 1`. -/
theorem Vmat_mul_VmatInv (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hvr0 : o.vr0 ≠ 0) : o.Vmat * o.VmatInv = 1 := by
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  have hgam_ne := o.gamma_ne_zero (by linarith) he_lt
  have heta_ne := o.eta_ne_zero (by linarith) he_lt
  have hn_ne := (o.meanMotion_pos hμ ha).ne'
  have he1_ne : o.e ^ 2 - 1 ≠ 0 := by linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have h1e_ne : 1 - o.e ^ 2 ≠ 0 := (o.one_sub_e_sq_pos (by linarith) he_lt).ne'
  have hA0_ne : o.A0 ≠ 0 := fun hA ↦ hvr0 (by rw [o.vr0_eq_neg_A0, hA, mul_zero])
  have hA_eq : o.q2 * Real.cos o.θ₀ - o.q1 * Real.sin o.θ₀ ≠ 0 := by
    rw [← A0_def]; exact hA0_ne
  have hA_eq' : Real.cos o.θ₀ * o.q2 - o.q1 * Real.sin o.θ₀ ≠ 0 := by
    intro h; exact hA_eq (by linarith)
  have hh_n := o.h_eq_a_sq_eta_meanMotion hμ ha (by linarith) he_lt
  have heta_sq := o.eta_sq he_lt (by linarith)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, Vmat_apply, VmatInv_apply]
  all_goals
    simp only [o.vr0_eq_neg_A0, R21_def, C0_def, vt0_def, vt_def, r0_def, radius_def,
      ← kappa0_def, hh_n, o.gamma_eq, p_def, A0_def, B0_def]
    field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk0_ne, hgam_ne, heta_ne, he1_ne, h1e_ne,
      hA0_ne, hA_eq, hA_eq', hn_ne]
    (try simp only [o.meanMotion_sq hμ ha, heta_sq, kappa0_def, kappa_def])
    field_simp [ha.ne']
    rw [← o.q1_sq_add_q2_sq]
    ring

/-- Left inverse identity `VmatInv * Vmat = 1`. -/
theorem VmatInv_mul_Vmat (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hvr0 : o.vr0 ≠ 0) : o.VmatInv * o.Vmat = 1 :=
  mul_eq_one_comm.mp (o.Vmat_mul_VmatInv hμ ha he_nonneg he_lt hvr0)

/-- Exact recovery of initial spherical relative state from `keplerSphericalConstants`
(Eq. (25)). -/
theorem Vmat_mulVec_keplerSphericalConstants (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hvr0 : o.vr0 ≠ 0) (xs0 : Fin 6 → ℝ) :
    o.Vmat *ᵥ o.keplerSphericalConstants xs0 = xs0 := by
  rw [← o.VmatInv_mulVec hμ ha he_nonneg he_lt, Matrix.mulVec_mulVec,
    o.Vmat_mul_VmatInv hμ ha he_nonneg he_lt hvr0, Matrix.one_mulVec]

/-- Exact recovery of modal constants from `[V_{R_{x_s}}] c` (Eq. (25)). -/
theorem keplerSphericalConstants_Vmat_mulVec (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hvr0 : o.vr0 ≠ 0) (c : Fin 6 → ℝ) :
    o.keplerSphericalConstants (o.Vmat *ᵥ c) = c := by
  rw [← o.VmatInv_mulVec hμ ha he_nonneg he_lt, Matrix.mulVec_mulVec,
    o.VmatInv_mul_Vmat hμ ha he_nonneg he_lt hvr0, Matrix.one_mulVec]

/-- Invertibility of `[V_{R_{x_s}}]` whenever `v_{r,0} ≠ 0` (`e sin f₀ ≠ 0`). -/
theorem isUnit_Vmat (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hvr0 : o.vr0 ≠ 0) : IsUnit o.Vmat :=
  ⟨⟨o.Vmat, o.VmatInv, o.Vmat_mul_VmatInv hμ ha he_nonneg he_lt hvr0,
    o.VmatInv_mul_Vmat hμ ha he_nonneg he_lt hvr0⟩, rfl⟩

/-- Explicit matrix inverse `o.Vmat⁻¹ = o.VmatInv`. -/
theorem Vmat_inv_eq (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hvr0 : o.vr0 ≠ 0) : o.Vmat⁻¹ = o.VmatInv :=
  Matrix.inv_eq_right_inv (o.Vmat_mul_VmatInv hμ ha he_nonneg he_lt hvr0)

/-- Literal formula from Eq. (25a) (`arXiv:2112.02678v1` line 301) using a general
radius `r` instead of `o.r0` in the `c₁` coefficient. -/
noncomputable def keplerSphericalConstantsTypo (r : ℝ) (xs0 : Fin 6 → ℝ) : Fin 6 → ℝ := fun i ↦
  if i.1 = 0 then -(o.vt0 / (o.vr0 * r)) * xs0 0 + xs0 1
  else o.keplerSphericalConstants xs0 i

/-- Unfolded formula for `keplerSphericalConstantsTypo`. -/
theorem keplerSphericalConstantsTypo_def (r : ℝ) (xs0 : Fin 6 → ℝ) :
    o.keplerSphericalConstantsTypo r xs0 = fun i ↦
      if i.1 = 0 then -(o.vt0 / (o.vr0 * r)) * xs0 0 + xs0 1
      else o.keplerSphericalConstants xs0 i := by rfl

/-- Coordinate evaluation of `keplerSphericalConstantsTypo`. -/
@[simp, grind =] lemma keplerSphericalConstantsTypo_apply (r : ℝ) (xs0 : Fin 6 → ℝ) (i : Fin 6) :
    o.keplerSphericalConstantsTypo r xs0 i =
      if i.1 = 0 then -(o.vt0 / (o.vr0 * r)) * xs0 0 + xs0 1
      else o.keplerSphericalConstants xs0 i := by rfl

/-- Whenever `r ≠ 0`, `r ≠ o.r0`, `v_{t,0} ≠ 0`, `v_{r,0} ≠ 0`, and `xs0 0 ≠ 0`, replacing `r₀`
with `r` in the `c₁` formula fails to satisfy `Vmat *ᵥ c = xs0`. -/
theorem Vmat_mulVec_keplerSphericalConstantsTypo_ne (hμ : 0 < o.μ) (ha : 0 < o.a)
    (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hvr0 : o.vr0 ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (hr_ne : r ≠ o.r0) {xs0 : Fin 6 → ℝ} (hx0 : xs0 0 ≠ 0) :
    o.Vmat *ᵥ o.keplerSphericalConstantsTypo r xs0 ≠ xs0 := by
  intro heq
  have h1 := congrFun heq 1
  have htrue := congrFun (o.Vmat_mulVec_keplerSphericalConstants hμ ha he_nonneg he_lt hvr0 xs0) 1
  have hdiff : (o.Vmat *ᵥ o.keplerSphericalConstantsTypo r xs0) 1 -
      (o.Vmat *ᵥ o.keplerSphericalConstants xs0) 1 =
      (-(o.vt0 / (o.vr0 * r)) + o.vt0 / (o.vr0 * o.r0)) * xs0 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Vmat_apply,
      keplerSphericalConstantsTypo_apply, keplerSphericalConstants_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6).1) = 3 from rfl,
      show ((4 : Fin 6).1) = 4 from rfl, show ((5 : Fin 6).1) = 5 from rfl, and_self,
      and_false, false_and, ↓reduceIte, Nat.reduceEqDiff, one_ne_zero, zero_mul, add_zero,
      one_mul]
    ring
  rw [h1, htrue, sub_self] at hdiff
  have hzero : -(o.vt0 / (o.vr0 * r)) + o.vt0 / (o.vr0 * o.r0) = 0 :=
    (mul_eq_zero.mp hdiff.symm).resolve_right hx0
  have hvt0 := o.vt0_ne_zero hμ ha he_nonneg he_lt
  have hr0 := o.r0_ne_zero ha he_nonneg he_lt
  have hmul : o.vt0 * (r - o.r0) = 0 := by
    field_simp [hvr0, hr, hr0] at hzero
    linarith
  exact hr_ne (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hvt0))

/-- Exact scaling relation between the drift modal constant `c₆` (`index 5`) and the linearized
semi-major axis variation `δa₀ = ([G_s(θ₀)]⁻¹ xs0)₀`:
`c₆ = (μ / (2 h a²)) * ([G_s(θ₀)]⁻¹ xs0)₀`. -/
theorem keplerSphericalConstants_five_eq_scaled_GsMatInv (hμ : 0 < o.μ) (ha : 0 < o.a)
    (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (xs0 : Fin 6 → ℝ) :
    o.keplerSphericalConstants xs0 5 =
      (o.μ / (2 * o.h * o.a ^ 2)) * (o.GsMatInv o.θ₀ *ᵥ xs0) 0 := by
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hr0_ne := o.r0_ne_zero ha he_nonneg he_lt
  have hvt0_eq : o.vt0 * o.r0 = o.h := by
    rw [vt0_def, vt_def, ← r0_def, div_mul_cancel₀ _ hr0_ne]
  simp only [keplerSphericalConstants_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
    GsMatInv_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 6).1) = 3 from rfl, show ((4 : Fin 6).1) = 4 from rfl,
    show ((5 : Fin 6).1) = 5 from rfl, and_self, and_false, false_and, ↓reduceIte,
    Nat.reduceEqDiff, one_ne_zero, zero_ne_one, zero_mul, add_zero]
  rw [← r0_def, ← vr0_def, hvt0_eq]
  field_simp [hμ.ne', ha.ne', hh_ne, hr0_ne]

/-- **Linearized no-drift equivalence (Section 4.1)**: for any bounded elliptic chief orbit
(`0 < μ`, `0 < a`, `0 ≤ e < 1`), vanishing of the secular drift constant `c₆ = 0` is equivalent
to vanishing of the linearized semi-major axis variation `δa₀ = ([G_s(θ₀)]⁻¹ xs0)₀ = 0`. -/
theorem keplerSphericalConstants_drift_eq_zero_iff_linear_da (hμ : 0 < o.μ) (ha : 0 < o.a)
    (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (xs0 : Fin 6 → ℝ) :
    o.keplerSphericalConstants xs0 5 = 0 ↔ (o.GsMatInv o.θ₀ *ᵥ xs0) 0 = 0 := by
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hscale : o.μ / (2 * o.h * o.a ^ 2) ≠ 0 :=
    div_ne_zero hμ.ne' (mul_ne_zero (mul_ne_zero two_ne_zero hh_ne) (pow_ne_zero 2 ha.ne'))
  rw [o.keplerSphericalConstants_five_eq_scaled_GsMatInv hμ ha he_nonneg he_lt xs0,
    mul_eq_zero, or_iff_right_of_imp (fun h ↦ False.elim (hscale h))]

end JordanAndConstants

/-! ### Full Modal Decomposition and Exact Geometric Mode Shapes -/

section ModalSolutionsAndGeometry

variable (o : KeplerChiefOrbit)

/-- The `i`-th linearly mapped spherical fundamental modal solution `ψᵢ(θ)` in Cartesian LVLH
coordinates (Eq. (17)). -/
noncomputable def keplerMode (i : Fin 6) (θ : ℝ) : Fin 6 → ℝ :=
  if i.1 < 5 then o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ o.vMode i)
  else o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ ((θ - o.θ₀) • o.vMode 4 + o.vMode 5))

/-- Full eccentric Keplerian spherical-to-Cartesian modal state `x_{c(s)}(θ)`
(Eq. (17)). -/
noncomputable def keplerModalState (c : Fin 6 → ℝ) (θ : ℝ) : Fin 6 → ℝ :=
  (∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), c i • (o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ o.vMode i))) +
    c 5 • (o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ ((θ - o.θ₀) • o.vMode 4 + o.vMode 5)))

/-- Unfolded formula for `keplerMode`. -/
theorem keplerMode_def (i : Fin 6) (θ : ℝ) : o.keplerMode i θ =
    if i.1 < 5 then o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ o.vMode i)
    else o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ ((θ - o.θ₀) • o.vMode 4 + o.vMode 5)) := by rfl

/-- Unfolded formula for `keplerModalState`. -/
theorem keplerModalState_def (c : Fin 6 → ℝ) (θ : ℝ) : o.keplerModalState c θ =
    (∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), c i • (o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ o.vMode i))) +
      c 5 • (o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ ((θ - o.θ₀) • o.vMode 4 + o.vMode 5))) := by rfl

/-- Decomposition of `keplerModalState` as the full sum over `Fin 6`. -/
theorem keplerModalState_eq_sum (c : Fin 6 → ℝ) (θ : ℝ) :
    o.keplerModalState c θ = ∑ i : Fin 6, c i • o.keplerMode i θ := by
  rw [keplerModalState_def, Fin.sum_univ_six]; simp [keplerMode_def, Finset.sum_insert]; abel

/-- Decomposition of the drift mode `ψ₆(θ)` (`i = 5`) into a secularly scaled mode 5 plus a
periodic vector term (Eq. (17), line 332). -/
theorem keplerMode_five_eq (θ : ℝ) :
    o.keplerMode 5 θ =
      (θ - o.θ₀) • o.keplerMode 4 θ + o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ o.vMode 5) := by
  simp only [keplerMode_def, show ¬ ((5 : Fin 6).1 < 5) by decide,
    show ((4 : Fin 6).1 < 5) by decide, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Exact Cartesian initial-state recovery at `θ = θ₀`. -/
theorem keplerModalState_self (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hvr0 : o.vr0 ≠ 0) (xc0 : Fin 6 → ℝ) :
    o.keplerModalState (o.keplerSphericalConstants (o.Fmat o.θ₀ *ᵥ xc0)) o.θ₀ = xc0 := by
  let c := o.keplerSphericalConstants (o.Fmat o.θ₀ *ᵥ xc0)
  have hP := o.Pxs_self hμ ha he_nonneg he_lt hinc
  have hVc := o.Vmat_mulVec_keplerSphericalConstants hμ ha he_nonneg he_lt hvr0 (o.Fmat o.θ₀ *ᵥ xc0)
  have hsum : ∑ i : Fin 6, c i • o.vMode i = o.Vmat *ᵥ c := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vMode_apply, Matrix.mulVec,
      dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  calc
    o.keplerModalState c o.θ₀ = ∑ i : Fin 6, c i • o.keplerMode i o.θ₀ :=
      o.keplerModalState_eq_sum c o.θ₀
    _ = ∑ i : Fin 6, c i • (o.FmatInv o.θ₀ *ᵥ o.vMode i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> simp [keplerMode_def, hP, Matrix.one_mulVec]
    _ = o.FmatInv o.θ₀ *ᵥ (∑ i : Fin 6, c i • o.vMode i) := by
      rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mulVec_smul]
    _ = o.FmatInv o.θ₀ *ᵥ (o.Fmat o.θ₀ *ᵥ xc0) := by rw [hsum, hVc]
    _ = xc0 := by
      rw [Matrix.mulVec_mulVec, o.FmatInv_mul_Fmat ha he_nonneg he_lt, Matrix.one_mulVec]

/-- **Mode 1 is purely along-track rectilinear motion**:
`ψ₁(θ) = (0, r(θ), 0, 0, vᵣ(θ), 0)ᵀ` for every `θ`. -/
theorem keplerMode_zero_eq (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0) (θ : ℝ) :
    o.keplerMode 0 θ = ![0, o.radius θ, 0, 0, o.vr θ, 0] := by
  have hu0 : o.GsMatInv o.θ₀ *ᵥ o.vMode 0 = ![0, 1, 0, -o.q2, o.q1, 0] := by
    have hv0 : o.vMode 0 = ![0, 1, 0, 0, 0, 0] := by
      ext j; fin_cases j <;> simp [vMode_apply, Vmat_apply]
    rw [hv0, ← o.GsMat_mulVec_phase hμ ha he_nonneg he_lt o.θ₀, Matrix.mulVec_mulVec,
      o.GsMatInv_mul_GsMat hμ ha he_nonneg he_lt hinc, Matrix.one_mulVec]
  have hP0 : o.Pdoe θ *ᵥ ![0, 1, 0, -o.q2, o.q1, 0] = ![0, 1, 0, -o.q2, o.q1, 0] := by
    have hinv := o.P22_sub_q2_P24_add_q1_P25 he_nonneg he_lt hq1 θ
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pdoe_apply]; linarith
  have hPxs0 : o.Pxs θ *ᵥ o.vMode 0 = ![0, 1, 0, 0, 0, 0] := by
    rw [Pxs_def, o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hu0, hP0, o.GsMat_mulVec_phase hμ ha he_nonneg he_lt θ]
  have h0 : o.keplerMode 0 θ = o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ o.vMode 0) := by simp [keplerMode_def]
  rw [h0, hPxs0]; ext j; fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, FmatInv_apply]

/-- **Radial scale invariance under variations of `c₁` (Section 4.1, line 741)**: changing only
the first modal constant `c 0` leaves the radial coordinate `x(θ)` identically unchanged. -/
theorem keplerModalState_x_eq_of_eq_ne_zero (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0) {c c' : Fin 6 → ℝ}
    (hc : ∀ i ≠ (0 : Fin 6), c' i = c i) (θ : ℝ) :
    o.keplerModalState c' θ 0 = o.keplerModalState c θ 0 := by
  rw [o.keplerModalState_eq_sum c' θ, o.keplerModalState_eq_sum c θ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six,
    o.keplerMode_zero_eq hμ ha he_nonneg he_lt hinc hq1 θ, Matrix.cons_val_zero, mul_zero,
    zero_add]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · rw [hc 1 (by decide)]
        · rw [hc 2 (by decide)]
      · rw [hc 3 (by decide)]
    · rw [hc 4 (by decide)]
  · rw [hc 5 (by decide)]

/-- **Along-track shift under variations of `c₁` (Section 4.1, line 741)**: changing only `c 0`
translates the along-track coordinate `y(θ)` purely by `(c' 0 - c 0) * r(θ)`. -/
theorem keplerModalState_y_sub_eq_of_eq_ne_zero (hμ : 0 < o.μ) (ha : 0 < o.a)
    (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0)
    {c c' : Fin 6 → ℝ} (hc : ∀ i ≠ (0 : Fin 6), c' i = c i) (θ : ℝ) :
    o.keplerModalState c' θ 1 - o.keplerModalState c θ 1 = (c' 0 - c 0) * o.radius θ := by
  rw [o.keplerModalState_eq_sum c' θ, o.keplerModalState_eq_sum c θ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six,
    o.keplerMode_zero_eq hμ ha he_nonneg he_lt hinc hq1 θ, Matrix.cons_val_one,
    Matrix.cons_val_zero, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide),
    hc 5 (by decide)]
  ring

/-- **Out-of-plane modes 2 and 4 are purely cross-track (`z`, `ż` only)**:
for `i ∈ {1, 3}` and any planar index `j ∈ {0, 1, 3, 4}`, `ψᵢ(θ)_j = 0`. -/
theorem keplerMode_outOfPlane_planar_zero (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0) (θ : ℝ) {i j : Fin 6}
    (hi : i = 1 ∨ i = 3) (hj : j ≠ 2 ∧ j ≠ 5) : o.keplerMode i θ j = 0 := by
  have hinv := o.P22_sub_q2_P24_add_q1_P25 he_nonneg he_lt hq1 θ
  have hph := o.GsMat_mulVec_phase hμ ha he_nonneg he_lt θ
  have hph_k : ∀ k : Fin 6, o.GsMat θ k 1 - o.q2 * o.GsMat θ k 3 + o.q1 * o.GsMat θ k 4 =
      if k.1 = 1 then 1 else 0 := fun k ↦ by
    have h := congr_fun hph k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h ⊢ <;> linarith
  have htd0_ne := o.thetaDot_ne_zero hμ ha he_nonneg he_lt o.θ₀
  have hplanar : ∀ u : Fin 6 → ℝ, u 0 = 0 → u 3 = -o.q2 * u 1 → u 4 = o.q1 * u 1 →
      u 1 + Real.cos o.inc * u 5 = 0 →
      ∀ k : Fin 6, k ≠ 2 ∧ k ≠ 5 → (o.FmatInv θ *ᵥ (o.GsMat θ *ᵥ (o.Pdoe θ *ᵥ u))) k = 0 := by
    intro u hu0 hu3 hu4 hu15 k hk
    have hPu : o.Pdoe θ *ᵥ u = u := by
      ext m; fin_cases m <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pdoe_apply, hu0, hu3, hu4]
      linear_combination (u 1) * hinv
    have hGs034 : ∀ m : Fin 6, m = 0 ∨ m = 3 ∨ m = 4 → (o.GsMat θ *ᵥ u) m = 0 := by
      intro m hm; have h0 := hph_k m
      rcases hm with rfl | rfl | rfl <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, GsMat_apply, Fin.isValue,
          Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6).1) = 3 from rfl,
          show ((4 : Fin 6).1) = 4 from rfl, show ((5 : Fin 6).1) = 5 from rfl, and_self,
          and_false, false_and, ↓reduceIte, Nat.reduceEqDiff, zero_ne_one, mul_zero, zero_add,
          hu0, hu3, hu4] at h0 ⊢ <;>
        linear_combination (u 1) * h0
    have hGs : ∀ m : Fin 6, m ≠ 2 ∧ m ≠ 5 → (o.GsMat θ *ᵥ u) m = 0 := by
      intro m hm; fin_cases m <;> try (simp at hm; done)
      · exact hGs034 0 (Or.inl rfl)
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, GsMat_apply, hu15]
      · exact hGs034 3 (Or.inr (Or.inl rfl))
      · exact hGs034 4 (Or.inr (Or.inr rfl))
    have hGv : o.GsMat θ *ᵥ u = ![0, 0, (o.GsMat θ *ᵥ u) 2, 0, 0, (o.GsMat θ *ᵥ u) 5] := by
      ext m; fin_cases m <;> first | rfl | exact hGs _ (by decide)
    rw [hPu, hGv]; fin_cases k <;> try (simp at hk; done)
    all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, FmatInv_apply]
  have hmode : o.keplerMode i θ =
      o.FmatInv θ *ᵥ (o.GsMat θ *ᵥ (o.Pdoe θ *ᵥ (o.GsMatInv o.θ₀ *ᵥ o.vMode i))) := by
    rcases hi with rfl | rfl <;>
      simp [keplerMode_def, Pxs_def, o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc,
        ← Matrix.mulVec_mulVec]
  rw [hmode]; refine hplanar (o.GsMatInv o.θ₀ *ᵥ o.vMode i) ?_ ?_ ?_ ?_ j hj
  all_goals rcases hi with rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, GsMatInv_apply, vMode_apply, Vmat_apply] <;>
    field_simp [hinc, htd0_ne] <;> ring

/-- **In-plane modes (`0, 2, 4, 5`) have zero out-of-plane (`z`, `ż`) components**:
completely decoupled from modes 2 and 4. -/
theorem keplerMode_inPlane_outOfPlane_zero (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) {i j : Fin 6}
    (hi : i ≠ 1 ∧ i ≠ 3) (hj : j = 2 ∨ j = 5) : o.keplerMode i θ j = 0 := by
  have hpres : ∀ w : Fin 6 → ℝ, w 2 = 0 → w 5 = 0 →
      (o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ w)) 2 = 0 ∧ (o.FmatInv θ *ᵥ (o.Pxs θ *ᵥ w)) 5 = 0 := by
    intro w hw2 hw5
    rw [Pxs_def, o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hu2 : (o.GsMatInv o.θ₀ *ᵥ w) 2 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; simp [GsMatInv_apply, hw2, hw5]
    have hu5 : (o.GsMatInv o.θ₀ *ᵥ w) 5 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; simp [GsMatInv_apply, hw2, hw5]
    have hP2 : (o.Pdoe θ *ᵥ (o.GsMatInv o.θ₀ *ᵥ w)) 2 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; simp [Pdoe_apply, hu2]
    have hP5 : (o.Pdoe θ *ᵥ (o.GsMatInv o.θ₀ *ᵥ w)) 5 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; simp [Pdoe_apply, hu5]
    have hG2 : (o.GsMat θ *ᵥ (o.Pdoe θ *ᵥ (o.GsMatInv o.θ₀ *ᵥ w))) 2 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; simp [GsMat_apply, hP2, hP5]
    have hG5 : (o.GsMat θ *ᵥ (o.Pdoe θ *ᵥ (o.GsMatInv o.θ₀ *ᵥ w))) 5 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; simp [GsMat_apply, hP2, hP5]
    have hG2' : ((o.GsMat θ * (o.Pdoe θ * o.GsMatInv o.θ₀)) *ᵥ w) 2 = 0 := by
      simpa only [Matrix.mulVec_mulVec] using hG2
    have hG5' : ((o.GsMat θ * (o.Pdoe θ * o.GsMatInv o.θ₀)) *ᵥ w) 5 = 0 := by
      simpa only [Matrix.mulVec_mulVec] using hG5
    constructor
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      simp [FmatInv_apply, hG2']
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      simp [FmatInv_apply, hG2', hG5']
  have hv_z : ∀ k : Fin 6, k ≠ 1 ∧ k ≠ 3 → o.vMode k 2 = 0 ∧ o.vMode k 5 = 0 := by
    intro k hk; fin_cases k <;> try (simp at hk; done)
    all_goals simp [vMode_apply, Vmat_apply]
  by_cases hlt : i.1 < 5
  · have h := hpres (o.vMode i) (hv_z i hi).1 (hv_z i hi).2
    simp only [keplerMode_def, hlt, ↓reduceIte]; rcases hj with rfl | rfl <;> [exact h.1; exact h.2]
  · have h := hpres ((θ - o.θ₀) • o.vMode 4 + o.vMode 5) (by simp) (by simp)
    simp only [keplerMode_def, hlt, ↓reduceIte]; rcases hj with rfl | rfl <;> [exact h.1; exact h.2]

/-- Along-track circle center `S = -3 a / n` of the offset circular mode 5 (`i = 4`). -/
noncomputable def modeFiveCenter : ℝ := -(3 * o.a) / o.meanMotion

/-- Unfolded formula for `modeFiveCenter`. -/
theorem modeFiveCenter_def : o.modeFiveCenter = -(3 * o.a) / o.meanMotion := by rfl

/-- Relationship between `modeFiveCenter` and the `(1, 4)` entry of `[V_{R_{x_s}}]`. -/
theorem modeFiveCenter_eq (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) :
    o.modeFiveCenter = (o.p / o.kappa0 ^ 2) * o.Vmat 1 4 := by
  have heta_ne := o.eta_ne_zero (by linarith) he_lt
  have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  have hn_ne := (o.meanMotion_pos hμ ha).ne'
  have hh_n := o.h_eq_a_sq_eta_meanMotion hμ ha (by linarith) he_lt
  have he1_ne : o.e ^ 2 - 1 ≠ 0 := by linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have h1e_ne : 1 - o.e ^ 2 ≠ 0 := (o.one_sub_e_sq_pos (by linarith) he_lt).ne'
  simp only [modeFiveCenter_def, Fin.isValue, Vmat_apply, Fin.coe_ofNat_eq_mod, Nat.one_mod,
    one_ne_zero, Nat.reduceMod, and_true, ↓reduceIte, OfNat.ofNat_ne_zero, and_false, and_self,
    gamma_eq, B0_add_one]
  rw [R21_def, C0_def, r0_def, radius_def, ← kappa0_def,
    o.gamma_eq_neg_eta_sq he_lt (by linarith), p_def, o.eta_sq he_lt (by linarith), hh_n]
  field_simp [hμ.ne', ha.ne', heta_ne, hk0_ne, hn_ne]
  rw [o.meanMotion_sq hμ ha, o.eta_sq he_lt (by linarith)]
  field_simp [ha.ne', he1_ne, h1e_ne]; ring

private lemma keplerMode_four_eq (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) :
    o.keplerMode 4 θ = o.FmatInv θ *ᵥ (o.GsMat θ *ᵥ ![0, o.P22 θ * o.Vmat 1 4, 0, 0, 0, 0]) := by
  have hP4 :
      o.Pdoe θ *ᵥ ![0, o.Vmat 1 4, 0, 0, 0, 0] = ![0, o.P22 θ * o.Vmat 1 4, 0, 0, 0, 0] := by
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pdoe_apply]
  simp only [keplerMode_def, show ((4 : Fin 6).1) < 5 by decide, ↓reduceIte, Pxs_def,
    o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    o.GsMatInv_θ₀_mulVec_vMode4 hμ ha he_nonneg he_lt hinc, hP4]

/-- Exact closed-form radial coordinate `x(θ)` of mode 5 (`i = 4`). -/
theorem keplerMode_four_x (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) :
    o.keplerMode 4 θ 0 = o.modeFiveCenter * (o.q1 * Real.sin θ - o.q2 * Real.cos θ) := by
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  rw [o.keplerMode_four_eq hμ ha he_nonneg he_lt hinc θ, o.modeFiveCenter_eq hμ ha he_nonneg he_lt]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, FmatInv_apply, GsMat_apply, P22_def,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6).1) = 3 from rfl,
    show ((4 : Fin 6).1) = 4 from rfl, show ((5 : Fin 6).1) = 5 from rfl, and_self, and_false,
    false_and, ↓reduceIte, Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero, zero_mul,
    add_zero, zero_add, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [vt_def, vr_def, radius_def]; field_simp [hp_ne, hh_ne, hk_ne, hk0_ne]

/-- Exact closed-form along-track coordinate `y(θ)` of mode 5 (`i = 4`). -/
theorem keplerMode_four_y (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) :
    o.keplerMode 4 θ 1 = o.modeFiveCenter * o.kappa θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ; have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  rw [o.keplerMode_four_eq hμ ha he_nonneg he_lt hinc θ, o.modeFiveCenter_eq hμ ha he_nonneg he_lt]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, FmatInv_apply, GsMat_apply, P22_def,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6).1) = 3 from rfl,
    show ((4 : Fin 6).1) = 4 from rfl, show ((5 : Fin 6).1) = 5 from rfl, and_self, and_false,
    false_and, ↓reduceIte, Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero, zero_mul,
    add_zero, zero_add, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [radius_def]; field_simp [hk_ne, hk0_ne]

/-- Mode 5 (`i = 4`) has zero out-of-plane displacement `z(θ) = 0`. -/
theorem keplerMode_four_z (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) : o.keplerMode 4 θ 2 = 0 :=
  o.keplerMode_inPlane_outOfPlane_zero hμ ha he_nonneg he_lt hinc θ (by decide) (Or.inl rfl)

/-- **Mode 5 is an exact offset circle whose radius-to-center ratio equals chief eccentricity `e`**:
`x₅(θ)² + (y₅(θ) - S)² = (S e)²`, where `S = modeFiveCenter = -3 a / n`. -/
theorem keplerMode_four_circle (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (θ : ℝ) :
    (o.keplerMode 4 θ 0) ^ 2 + (o.keplerMode 4 θ 1 - o.modeFiveCenter) ^ 2 =
      (o.modeFiveCenter * o.e) ^ 2 := by
  rw [o.keplerMode_four_x hμ ha he_nonneg he_lt hinc θ,
    o.keplerMode_four_y hμ ha he_nonneg he_lt hinc θ, kappa_def]
  calc
    (o.modeFiveCenter * (o.q1 * Real.sin θ - o.q2 * Real.cos θ)) ^ 2 +
        (o.modeFiveCenter * (1 + o.q1 * Real.cos θ + o.q2 * Real.sin θ) - o.modeFiveCenter) ^ 2
        = o.modeFiveCenter ^ 2 * ((o.q1 ^ 2 + o.q2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
          ring
    _ = (o.modeFiveCenter * o.e) ^ 2 := by
      rw [o.q1_sq_add_q2_sq, Real.cos_sq_add_sin_sq, mul_one]; ring

private lemma kappa_periodic (θ : ℝ) : o.kappa (θ + 2 * Real.pi) = o.kappa θ := by
  simp [kappa_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma P22_periodic (θ : ℝ) : o.P22 (θ + 2 * Real.pi) = o.P22 θ := by
  simp [P22_def, o.kappa_periodic]

private lemma P24_periodic (θ : ℝ) : o.P24 (θ + 2 * Real.pi) = o.P24 θ := by
  simp [P24_def, F24_def, o.kappa_periodic, Real.sin_add_two_pi]

private lemma P25_periodic (θ : ℝ) : o.P25 (θ + 2 * Real.pi) = o.P25 θ := by
  simp [P25_def, F25_def, o.kappa_periodic, Real.sin_add_two_pi]

private lemma Pdoe_mulVec_periodic_of_zero {u : Fin 6 → ℝ} (hu0 : u 0 = 0) (θ : ℝ) :
    o.Pdoe (θ + 2 * Real.pi) *ᵥ u = o.Pdoe θ *ᵥ u := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pdoe_apply, hu0,
      o.P22_periodic, o.P24_periodic, o.P25_periodic]

private lemma FmatInv_periodic (θ : ℝ) : o.FmatInv (θ + 2 * Real.pi) = o.FmatInv θ := by
  have hr : o.radius (θ + 2 * Real.pi) = o.radius θ := by simp [radius_def, o.kappa_periodic]
  have hvr : o.vr (θ + 2 * Real.pi) = o.vr θ := by
    simp [vr_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [FmatInv_apply, hr, hvr]

private lemma GsMat_periodic (θ : ℝ) : o.GsMat (θ + 2 * Real.pi) = o.GsMat θ := by
  have hr : o.radius (θ + 2 * Real.pi) = o.radius θ := by simp [radius_def, o.kappa_periodic]
  have hvr : o.vr (θ + 2 * Real.pi) = o.vr θ := by
    simp [vr_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hvt : o.vt (θ + 2 * Real.pi) = o.vt θ := by simp [vt_def, hr]
  have htd : o.thetaDot (θ + 2 * Real.pi) = o.thetaDot θ := by simp [thetaDot_def, hr]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GsMat_apply, hr, hvr, hvt, htd, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma GsMatInv_mulVec_vMode_zero_of_lt_five (hμ : 0 < o.μ) (ha : 0 < o.a)
    (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) {i : Fin 6}
    (hlt : i.1 < 5) : (o.GsMatInv o.θ₀ *ᵥ o.vMode i) 0 = 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i
  · simp [GsMatInv_apply, vMode_apply, Vmat_apply]
  · simp [GsMatInv_apply, vMode_apply, Vmat_apply]
  · have hp_ne := o.p_ne_zero ha (by linarith) he_lt
    have hgam_ne := o.gamma_ne_zero (by linarith) he_lt
    simp only [GsMatInv_apply, vMode_apply, Vmat_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6).1) = 3 from rfl,
      show ((4 : Fin 6).1) = 4 from rfl, show ((5 : Fin 6).1) = 5 from rfl, and_self,
      and_false, false_and, ↓reduceIte, Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero,
      add_zero, zero_add, mul_one]
    rw [← vr0_def, o.vr0_eq_neg_A0]
    have hp_gam : o.p = -o.a * o.gamma := by rw [p_def, o.gamma_eq]; ring
    field_simp [hμ.ne', ha.ne', hp_ne, hgam_ne]; rw [hp_gam]; ring
  · simp [GsMatInv_apply, vMode_apply, Vmat_apply]
  · have h4 : (o.GsMatInv o.θ₀ *ᵥ o.vMode ⟨4, by decide⟩) 0 = 0 := by
      change (o.GsMatInv o.θ₀ *ᵥ o.vMode 4) 0 = 0
      rw [o.GsMatInv_θ₀_mulVec_vMode4 hμ ha he_nonneg he_lt hinc]; rfl
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using h4
  · exfalso; simp at hlt

/-- **Exact `2π`-periodicity of the five non-drifting Keplerian modes (Section 4.1, lines 713,
772)**: for `i.1 < 5`, `(GsMatInv θ₀ *ᵥ vMode i) 0 = 0` cancels `P₂₁(θ)` identically, making
`keplerMode i` strictly `2π`-periodic in argument of latitude `θ`. -/
theorem keplerMode_periodic_of_lt_five (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) {i : Fin 6} (hlt : i.1 < 5) :
    Function.Periodic (o.keplerMode i) (2 * Real.pi) := fun θ ↦ by
  have hu0 : (o.GsMatInv o.θ₀ *ᵥ o.vMode i) 0 = 0 :=
    o.GsMatInv_mulVec_vMode_zero_of_lt_five hμ ha he_nonneg he_lt hinc hlt
  have hPxs : o.Pxs (θ + 2 * Real.pi) *ᵥ o.vMode i = o.Pxs θ *ᵥ o.vMode i := by
    simp only [Pxs_def, o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc, ← Matrix.mulVec_mulVec,
      o.Pdoe_mulVec_periodic_of_zero hu0 θ, o.GsMat_periodic θ]
  simp only [keplerMode_def, hlt, ↓reduceIte, hPxs, o.FmatInv_periodic θ]

/-- **Exact `2π`-periodicity of drift-free eccentric Keplerian relative orbits (`c₆ = 0`)**:
whenever `c 5 = 0`, the relative trajectory `keplerModalState c` is strictly `2π`-periodic in
argument of latitude `θ`. -/
theorem keplerModalState_periodic_of_drift_eq_zero (hμ : 0 < o.μ) (ha : 0 < o.a)
    (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0)
    {c : Fin 6 → ℝ} (hc5 : c 5 = 0) :
    Function.Periodic (o.keplerModalState c) (2 * Real.pi) := fun θ ↦ by
  rw [o.keplerModalState_eq_sum c (θ + 2 * Real.pi), o.keplerModalState_eq_sum c θ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : i.1 < 5
  · rw [o.keplerMode_periodic_of_lt_five hμ ha he_nonneg he_lt hinc hlt θ]
  · have hi5 : i = 5 := Fin.ext (by omega)
    simp [hi5, hc5]

end ModalSolutionsAndGeometry

/-! ### Linearized Eccentric Keplerian Relative-Motion ODE in `θ` -/

section LinearizedODE

variable (o : KeplerChiefOrbit)

/-- Linearized eccentric Keplerian LVLH plant matrix in argument of latitude `θ`,
`[A_LVLH,θ(θ)] = (1 / θ̇(θ)) [A_LVLH(θ)]`. -/
noncomputable def aLvlhTheta (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let td := o.thetaDot θ; let r3 := (o.radius θ) ^ 3
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 3 then 1 / td else if i.1 = 1 ∧ j.1 = 4 then 1 / td
    else if i.1 = 2 ∧ j.1 = 5 then 1 / td
    else if i.1 = 3 ∧ j.1 = 0 then td + 2 * o.μ / (r3 * td)
    else if i.1 = 3 ∧ j.1 = 1 then -2 * o.vr θ / o.radius θ else if i.1 = 3 ∧ j.1 = 4 then 2
    else if i.1 = 4 ∧ j.1 = 0 then 2 * o.vr θ / o.radius θ
    else if i.1 = 4 ∧ j.1 = 1 then td - o.μ / (r3 * td) else if i.1 = 4 ∧ j.1 = 3 then -2
    else if i.1 = 5 ∧ j.1 = 2 then -o.μ / (r3 * td) else 0

/-- Entrywise evaluation of `aLvlhTheta`. -/
@[simp, grind =] lemma aLvlhTheta_apply (θ : ℝ) (i j : Fin 6) : o.aLvlhTheta θ i j =
    let td := o.thetaDot θ; let r3 := (o.radius θ) ^ 3
    if i.1 = 0 ∧ j.1 = 3 then 1 / td else if i.1 = 1 ∧ j.1 = 4 then 1 / td
    else if i.1 = 2 ∧ j.1 = 5 then 1 / td
    else if i.1 = 3 ∧ j.1 = 0 then td + 2 * o.μ / (r3 * td)
    else if i.1 = 3 ∧ j.1 = 1 then -2 * o.vr θ / o.radius θ else if i.1 = 3 ∧ j.1 = 4 then 2
    else if i.1 = 4 ∧ j.1 = 0 then 2 * o.vr θ / o.radius θ
    else if i.1 = 4 ∧ j.1 = 1 then td - o.μ / (r3 * td) else if i.1 = 4 ∧ j.1 = 3 then -2
    else if i.1 = 5 ∧ j.1 = 2 then -o.μ / (r3 * td) else 0 := by rfl

/-- Linearized QNS-to-Cartesian coordinate map `[G_c(θ)] = [F(θ)]⁻¹ [G_s(θ)]`. -/
noncomputable def Gc (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := o.FmatInv θ * o.GsMat θ

/-- Unfolded formula for `Gc`. -/
theorem Gc_def (θ : ℝ) : o.Gc θ = o.FmatInv θ * o.GsMat θ := by rfl

private noncomputable def GcClosed (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let r := o.radius θ; let dr := o.vr θ; let vt := o.vt θ
  let ct := Real.cos θ; let st := Real.sin θ
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then r / o.a else if i.1 = 0 ∧ j.1 = 1 then dr * r ^ 2 / o.h
    else if i.1 = 0 ∧ j.1 = 3 then -(r / o.p) * (2 * o.a * o.q1 + r * ct)
    else if i.1 = 0 ∧ j.1 = 4 then -(r / o.p) * (2 * o.a * o.q2 + r * st)
    else if i.1 = 1 ∧ j.1 = 1 then r else if i.1 = 1 ∧ j.1 = 5 then r * Real.cos o.inc
    else if i.1 = 2 ∧ j.1 = 2 then r * st else if i.1 = 2 ∧ j.1 = 5 then -r * ct * Real.sin o.inc
    else if i.1 = 3 ∧ j.1 = 0 then -dr / (2 * o.a)
    else if i.1 = 3 ∧ j.1 = 1 then (1 / r - 1 / o.p) * o.h
    else if i.1 = 3 ∧ j.1 = 3 then (1 / o.p) * (dr * o.a * o.q1 + o.h * st)
    else if i.1 = 3 ∧ j.1 = 4 then (1 / o.p) * (dr * o.a * o.q2 - o.h * ct)
    else if i.1 = 4 ∧ j.1 = 0 then -3 * vt / (2 * o.a) else if i.1 = 4 ∧ j.1 = 1 then -dr
    else if i.1 = 4 ∧ j.1 = 3 then (vt / o.p) * (3 * o.a * o.q1 + 2 * r * ct)
    else if i.1 = 4 ∧ j.1 = 4 then (vt / o.p) * (3 * o.a * o.q2 + 2 * r * st)
    else if i.1 = 4 ∧ j.1 = 5 then dr * Real.cos o.inc
    else if i.1 = 5 ∧ j.1 = 2 then dr * st + vt * ct
    else if i.1 = 5 ∧ j.1 = 5 then (-dr * ct + vt * st) * Real.sin o.inc else 0

private lemma Gc_eq_GcClosed (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (θ : ℝ) : o.Gc θ = o.GcClosed θ := by
  have hr_ne := o.radius_ne_zero ha he_nonneg he_lt θ
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Gc, GcClosed, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_six, FmatInv_apply,
      GsMat_apply, vt_def, thetaDot_def, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6).1) = 3 from rfl, show ((4 : Fin 6).1) = 4 from rfl,
      show ((5 : Fin 6).1) = 5 from rfl, and_self, and_false, false_and, ↓reduceIte,
      Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul] <;>
    field_simp [hr_ne, hh_ne, hp_ne]; ring

/-- Exact matrix differential equation for the QNS-to-Cartesian Jacobian `[G_c(θ)]`:
`d[G_c]/dθ = [A_LVLH,θ(θ)] [G_c(θ)] - [G_c(θ)] [A_{δoe}(θ)]`. -/
theorem hasDerivAt_Gc (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (θ : ℝ) : HasDerivAt o.Gc (o.aLvlhTheta θ * o.Gc θ - o.Gc θ * o.Adoe θ) θ := by
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hr_ne := o.radius_ne_zero ha he_nonneg he_lt θ
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  have h1e_ne : 1 - o.e ^ 2 ≠ 0 := (o.one_sub_e_sq_pos (by linarith) he_lt).ne'
  have hh_sq := o.h_sq hμ ha (by linarith) he_lt
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hs3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by rw [pow_succ, hs2]; ring
  have hr := o.hasDerivAt_radius hμ ha he_nonneg he_lt θ
  have hr2 : HasDerivAt (fun x ↦ o.radius x ^ 2) (2 * o.radius θ * (o.vr θ / o.thetaDot θ)) θ :=
    (hr.fun_pow 2).congr_deriv (by ring)
  have hvr := o.hasDerivAt_vr hμ ha he_nonneg he_lt θ
  have hvt := o.hasDerivAt_vt ha he_nonneg he_lt θ
  have hc := Real.hasDerivAt_cos θ; have hs := Real.hasDerivAt_sin θ
  have hfun : o.Gc = o.GcClosed := funext fun x ↦ o.Gc_eq_GcClosed hμ ha he_nonneg he_lt x
  rw [hfun]
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six, aLvlhTheta_apply,
      Adoe_apply, GcClosed, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6).1) = 3 from rfl, show ((4 : Fin 6).1) = 4 from rfl,
      show ((5 : Fin 6).1) = 5 from rfl, and_self, and_false, false_and, ↓reduceIte,
      Nat.reduceEqDiff, one_ne_zero, zero_ne_one, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, sub_self] <;>
    (try exact hasDerivAt_const θ 0)
  · exact (hr.div_const o.a).congr_deriv (by
      simp only [thetaDot_def, vr_def, radius_def]; field_simp [ha.ne', hh_ne, hk_ne]; ring)
  · exact ((hvr.fun_mul hr2).div_const o.h).congr_deriv (by
      simp only [thetaDot_def, vr_def, radius_def]; field_simp [hp_ne, hh_ne, hk_ne]
      rw [hh_sq, kappa_def]; ring)
  · exact (((hr.div_const o.p).fun_neg).fun_mul ((hasDerivAt_const θ (2 * o.a * o.q1)).fun_add
      (hr.fun_mul hc))).congr_deriv (by
      simp only [thetaDot_def, vr_def, radius_def]; field_simp [hp_ne, hh_ne, hk_ne, h1e_ne]
      rw [p_def, kappa_def, ← o.q1_sq_add_q2_sq]; ring)
  · exact (((hr.div_const o.p).fun_neg).fun_mul ((hasDerivAt_const θ (2 * o.a * o.q2)).fun_add
      (hr.fun_mul hs))).congr_deriv (by
      simp only [thetaDot_def, vr_def, radius_def]; field_simp [hp_ne, hh_ne, hk_ne, h1e_ne]
      rw [p_def, kappa_def, ← o.q1_sq_add_q2_sq]; ring)
  · exact (hasDerivAt_const θ 0).congr_deriv (by
      simp only [thetaDot_def, vt_def, radius_def]; field_simp [ha.ne', hh_ne, hk_ne]; ring)
  · exact hr.congr_deriv (by
      simp only [thetaDot_def, vr_def, radius_def]; field_simp [hh_ne, hk_ne]; ring)
  · exact (hasDerivAt_const θ 0).congr_deriv (by
      simp only [thetaDot_def, vt_def, radius_def]; field_simp [hp_ne, hh_ne, hk_ne, h1e_ne]
      rw [p_def]; ring)
  · exact (hasDerivAt_const θ 0).congr_deriv (by
      simp only [thetaDot_def, vt_def, radius_def]; field_simp [hp_ne, hh_ne, hk_ne, h1e_ne]
      rw [p_def]; ring)
  · exact (hr.mul_const (Real.cos o.inc)).congr_deriv
      (by simp only [thetaDot_def]; field_simp [hh_ne])
  · exact (hr.fun_mul hs).congr_deriv (by simp only [thetaDot_def, vt_def]; field_simp [hh_ne])
  · exact ((hr.fun_neg.fun_mul hc).mul_const (Real.sin o.inc)).congr_deriv (by
      simp only [thetaDot_def, vt_def]; field_simp [hh_ne])
  · exact (hvr.fun_neg.div_const (2 * o.a)).congr_deriv (by
      simp only [thetaDot_def, vt_def, radius_def]; field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk_ne]
      rw [hh_sq, kappa_def]; ring)
  · exact ((((hasDerivAt_const θ 1).fun_div hr hr_ne).fun_sub
      (hasDerivAt_const θ (1 / o.p))).mul_const o.h).congr_deriv (by
      simp only [thetaDot_def, vr_def, radius_def]
      field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk_ne]
      rw [hh_sq, p_def, kappa_def, ← o.q1_sq_add_q2_sq]; ring_nf)
  · exact ((((hvr.mul_const o.a).mul_const o.q1).fun_add
      (hs.const_mul o.h)).const_mul (1 / o.p)).congr_deriv (by
      simp only [thetaDot_def, vt_def, radius_def]
      field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk_ne, h1e_ne]
      rw [hh_sq, p_def, kappa_def, ← o.q1_sq_add_q2_sq]; ring_nf)
  · exact ((((hvr.mul_const o.a).mul_const o.q2).fun_sub
      (hc.const_mul o.h)).const_mul (1 / o.p)).congr_deriv (by
      simp only [thetaDot_def, vt_def, radius_def]
      field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk_ne, h1e_ne]
      rw [hh_sq, p_def, kappa_def, ← o.q1_sq_add_q2_sq]; ring_nf)
  · exact (hasDerivAt_const θ 0).congr_deriv (by
      simp only [vr_def, radius_def]; field_simp [hμ.ne', hp_ne, hh_ne, hk_ne]; ring)
  · exact ((hvt.const_mul (-3)).div_const (2 * o.a)).congr_deriv (by
      simp only [vr_def, radius_def]; field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk_ne]; ring)
  · exact hvr.fun_neg.congr_deriv (by
      simp only [thetaDot_def, vr_def, radius_def]; field_simp [hμ.ne', hp_ne, hh_ne, hk_ne]
      rw [hh_sq, kappa_def]; ring)
  · exact ((hvt.div_const o.p).fun_mul ((hasDerivAt_const θ (3 * o.a * o.q1)).fun_add
      ((hr.const_mul 2).fun_mul hc))).congr_deriv (by
      simp only [thetaDot_def, vt_def, vr_def, radius_def]
      field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk_ne, h1e_ne]
      rw [p_def, kappa_def, ← o.q1_sq_add_q2_sq]; ring_nf)
  · exact ((hvt.div_const o.p).fun_mul ((hasDerivAt_const θ (3 * o.a * o.q2)).fun_add
      ((hr.const_mul 2).fun_mul hs))).congr_deriv (by
      simp only [thetaDot_def, vt_def, vr_def, radius_def]
      field_simp [hμ.ne', ha.ne', hp_ne, hh_ne, hk_ne, h1e_ne]
      rw [p_def, kappa_def, ← o.q1_sq_add_q2_sq]; ring_nf)
  · exact (hvr.mul_const (Real.cos o.inc)).congr_deriv (by
      simp only [thetaDot_def, radius_def]
      field_simp [hμ.ne', hp_ne, hh_ne, hk_ne])
  · exact ((hvr.fun_mul hs).fun_add (hvt.fun_mul hc)).congr_deriv (by
      simp only [thetaDot_def, vt_def, vr_def, radius_def]
      field_simp [hμ.ne', hp_ne, hh_ne, hk_ne]
      rw [hh_sq, kappa_def]; ring)
  · exact (((hvr.fun_neg.fun_mul hc).fun_add (hvt.fun_mul hs)).mul_const
      (Real.sin o.inc)).congr_deriv (by
      simp only [thetaDot_def, vt_def, vr_def, radius_def]
      field_simp [hμ.ne', hp_ne, hh_ne, hk_ne]
      rw [hh_sq, kappa_def]; ring)

private lemma hasDerivAt_matrix_mul {M N : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {dM dN : Matrix (Fin 6) (Fin 6) ℝ} {θ : ℝ}
    (hM : HasDerivAt M dM θ) (hN : HasDerivAt N dN θ) :
    HasDerivAt (fun x ↦ M x * N x) (dM * N θ + M θ * dN) θ :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) k).fun_mul
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN k) j)

private lemma hasDerivAt_matrix_mulVec {M : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {dM : Matrix (Fin 6) (Fin 6) ℝ} {v : ℝ → Fin 6 → ℝ} {dv : Fin 6 → ℝ} {θ : ℝ}
    (hM : HasDerivAt M dM θ) (hv : HasDerivAt v dv θ) :
    HasDerivAt (fun x ↦ M x *ᵥ v x) (dM *ᵥ v θ + M θ *ᵥ dv) θ :=
  hasDerivAt_pi.mpr fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) k).fun_mul (hasDerivAt_pi.mp hv k)

/-- Exact LF matrix differential equation for `[F(θ)]⁻¹ [P_{x_s}(θ)]`:
`d/dθ ([F(θ)]⁻¹ [P_{x_s}(θ)]) = [A_LVLH,θ(θ)] ([F(θ)]⁻¹ [P_{x_s}(θ)]) -
([F(θ)]⁻¹ [P_{x_s}(θ)]) [Λ_{x_s}]`. -/
theorem hasDerivAt_FmatInv_mul_Pxs (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (fun x ↦ o.FmatInv x * o.Pxs x)
      (o.aLvlhTheta θ * (o.FmatInv θ * o.Pxs θ) - (o.FmatInv θ * o.Pxs θ) * o.LambdaXs) θ := by
  have hGcP := hasDerivAt_matrix_mul (o.hasDerivAt_Gc hμ ha he_nonneg he_lt θ)
    (o.hasDerivAt_Pdoe ha he_nonneg he_lt hq1 hcos)
  have hC : HasDerivAt (fun _ : ℝ ↦ (o.GsMat o.θ₀)⁻¹) 0 θ :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const θ _
  have hfull := hasDerivAt_matrix_mul hGcP hC
  have hfun : (fun x ↦ o.FmatInv x * o.Pxs x) = fun x ↦ o.Gc x * o.Pdoe x * (o.GsMat o.θ₀)⁻¹ := by
    funext x; simp only [Pxs_def, Gc_def, Matrix.mul_assoc]
  rw [hfun]
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hfull i) j).congr_deriv ?_
  have hGs_inv : (o.GsMat o.θ₀)⁻¹ * o.GsMat o.θ₀ = 1 := by
    rw [o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc, o.GsMatInv_mul_GsMat hμ ha he_nonneg he_lt hinc]
  have h0 : o.FmatInv θ * o.Pxs θ = o.Gc θ * o.Pdoe θ * (o.GsMat o.θ₀)⁻¹ := congrFun hfun θ
  have hmat : (((o.aLvlhTheta θ * o.Gc θ - o.Gc θ * o.Adoe θ) * o.Pdoe θ +
      o.Gc θ * (o.Adoe θ * o.Pdoe θ - o.Pdoe θ * o.LambdaDoe)) * (o.GsMat o.θ₀)⁻¹ +
      o.Gc θ * o.Pdoe θ * 0) = o.aLvlhTheta θ * (o.FmatInv θ * o.Pxs θ) -
      (o.FmatInv θ * o.Pxs θ) * o.LambdaXs := by
    rw [h0]
    simp only [Matrix.mul_zero, add_zero, sub_mul, add_mul, mul_sub, Matrix.mul_assoc,
      LambdaXs_def]
    rw [← Matrix.mul_assoc (o.GsMat o.θ₀)⁻¹ (o.GsMat o.θ₀), hGs_inv, Matrix.one_mul]; abel
  exact congrFun (congrFun hmat i) j

/-- Every fundamental modal solution `ψᵢ(θ)` solves the exact linearized eccentric Keplerian
relative-motion ODE `dψᵢ/dθ = [A_LVLH,θ(θ)] ψᵢ(θ)`. -/
theorem hasDerivAt_keplerMode (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0) (i : Fin 6) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (o.keplerMode i) (o.aLvlhTheta θ *ᵥ o.keplerMode i θ) θ := by
  have hM := o.hasDerivAt_FmatInv_mul_Pxs hμ ha he_nonneg he_lt hinc hq1 hcos
  by_cases hlt : i.1 < 5
  · have hfun : o.keplerMode i = fun x ↦ (o.FmatInv x * o.Pxs x) *ᵥ o.vMode i := by
      funext x; simp [keplerMode_def, hlt, Matrix.mulVec_mulVec]
    rw [hfun]
    have hv : HasDerivAt (fun _ : ℝ ↦ o.vMode i) 0 θ :=
      hasDerivAt_pi.mpr fun k ↦ hasDerivAt_const θ _
    refine (hasDerivAt_matrix_mulVec hM hv).congr_deriv ?_
    simp only [Matrix.mulVec_zero, add_zero, Matrix.sub_mulVec]
    rw [← Matrix.mulVec_mulVec (o.vMode i) (o.FmatInv θ * o.Pxs θ) o.LambdaXs,
      o.LambdaXs_mulVec_vMode_of_lt_five hμ ha he_nonneg he_lt hinc hlt, Matrix.mulVec_zero,
      sub_zero, Matrix.mulVec_mulVec]
  · have hfun : o.keplerMode i =
        fun x ↦ (o.FmatInv x * o.Pxs x) *ᵥ ((x - o.θ₀) • o.vMode 4 + o.vMode 5) := by
      funext x; simp [keplerMode_def, hlt, Matrix.mulVec_mulVec]
    rw [hfun]
    have hv : HasDerivAt (fun x ↦ (x - o.θ₀) • o.vMode 4 + o.vMode 5) (o.vMode 4) θ :=
      hasDerivAt_pi.mpr fun k ↦ by
        simpa using ((((hasDerivAt_id θ).sub (hasDerivAt_const θ o.θ₀)).mul_const
          (o.vMode 4 k)).fun_add (hasDerivAt_const θ (o.vMode 5 k)))
    refine (hasDerivAt_matrix_mulVec hM hv).congr_deriv ?_
    have hkill : (o.FmatInv θ * o.Pxs θ * o.LambdaXs) *ᵥ ((θ - o.θ₀) • o.vMode 4 + o.vMode 5) =
        (o.FmatInv θ * o.Pxs θ) *ᵥ o.vMode 4 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec (o.vMode 4) (o.FmatInv θ * o.Pxs θ) o.LambdaXs,
        ← Matrix.mulVec_mulVec (o.vMode 5) (o.FmatInv θ * o.Pxs θ) o.LambdaXs,
        o.LambdaXs_mulVec_vMode_of_lt_five hμ ha he_nonneg he_lt hinc (i := 4) (by decide),
        o.LambdaXs_mulVec_vMode_five hμ ha he_nonneg he_lt hinc,
        Matrix.mulVec_zero, smul_zero, zero_add]
    rw [Matrix.sub_mulVec, hkill, sub_add_cancel, Matrix.mulVec_mulVec]

private lemma hasDerivAt_P22 (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    HasDerivAt o.P22
      ((2 * (o.q2 * Real.cos θ - o.q1 * Real.sin θ) / o.kappa θ) * o.P22 θ) θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ; have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  rw [show o.P22 = fun x ↦ o.kappa x ^ 2 / o.kappa0 ^ 2 from funext o.P22_def]
  refine (((o.hasDerivAt_kappa θ).fun_pow 2).div_const (o.kappa0 ^ 2)).congr_deriv ?_
  dsimp only; field_simp [hk_ne, hk0_ne]; ring

private lemma hasDerivAt_P24 (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    HasDerivAt o.P24
      ((2 * (o.q2 * Real.cos θ - o.q1 * Real.sin θ) / o.kappa θ) * o.P24 θ +
        (2 * Real.cos θ / o.kappa θ + 3 * o.q1 / (1 - o.e ^ 2))) θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  have h1e_ne : 1 - o.e ^ 2 ≠ 0 := (o.one_sub_e_sq_pos (by linarith) he_lt).ne'
  have he1_ne : o.e ^ 2 - 1 ≠ 0 := by linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have h1e_c : 4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) ≠ 0 := by
    rw [o.q1_sq_add_q2_sq]; linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have hk2 : HasDerivAt (fun x ↦ o.kappa x ^ 2)
      (2 * o.kappa θ * (-o.q1 * Real.sin θ + o.q2 * Real.cos θ)) θ :=
    ((o.hasDerivAt_kappa θ).fun_pow 2).congr_deriv (by ring)
  have hdiff := (hasDerivAt_const θ (o.F24 o.θ₀)).fun_sub (o.hasDerivAt_F24 he_nonneg he_lt θ)
  rw [show o.P24 = fun x ↦ o.kappa x ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) *
    (o.F24 o.θ₀ - o.F24 x) from funext o.P24_def]
  refine ((hk2.div_const (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1))).fun_mul hdiff).congr_deriv ?_
  dsimp only; rw [o.q1_sq_add_q2_sq]; field_simp [hk_ne, h1e_ne, he1_ne, h1e_c]; ring

private lemma hasDerivAt_P25 (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hq1 : o.q1 ≠ 0) (θ : ℝ) :
    HasDerivAt o.P25
      ((2 * (o.q2 * Real.cos θ - o.q1 * Real.sin θ) / o.kappa θ) * o.P25 θ +
        (2 * Real.sin θ / o.kappa θ + 3 * o.q2 / (1 - o.e ^ 2))) θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  have h1e_ne : 1 - o.e ^ 2 ≠ 0 := (o.one_sub_e_sq_pos (by linarith) he_lt).ne'
  have he1_ne : o.e ^ 2 - 1 ≠ 0 := by linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have h1e_c : 4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1) ≠ 0 := by
    rw [o.q1_sq_add_q2_sq]; linarith [o.one_sub_e_sq_pos (by linarith) he_lt]
  have hk2 : HasDerivAt (fun x ↦ o.kappa x ^ 2)
      (2 * o.kappa θ * (-o.q1 * Real.sin θ + o.q2 * Real.cos θ)) θ :=
    ((o.hasDerivAt_kappa θ).fun_pow 2).congr_deriv (by ring)
  have hdiff := (hasDerivAt_const θ (o.F25 o.θ₀)).fun_sub (o.hasDerivAt_F25 he_nonneg he_lt hq1 θ)
  rw [show o.P25 = fun x ↦ o.kappa x ^ 2 / (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1)) *
    (o.F25 o.θ₀ - o.F25 x) from funext o.P25_def]
  refine ((hk2.div_const (4 * (o.q1 ^ 2 + o.q2 ^ 2 - 1))).fun_mul hdiff).congr_deriv ?_
  dsimp only; rw [o.q1_sq_add_q2_sq]; field_simp [hk_ne, h1e_ne, he1_ne, h1e_c]; ring

private lemma hasDerivAt_Pdoe_mulVec_of_zero (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (hq1 : o.q1 ≠ 0) {u : Fin 6 → ℝ} (hu0 : u 0 = 0) (θ : ℝ) :
    HasDerivAt (fun x ↦ o.Pdoe x *ᵥ u)
      ((o.Adoe θ * o.Pdoe θ - o.Pdoe θ * o.LambdaDoe) *ᵥ u) θ := by
  have h22 := (o.hasDerivAt_P22 he_nonneg he_lt θ).mul_const (u 1)
  have h24 := (o.hasDerivAt_P24 he_nonneg he_lt θ).mul_const (u 3)
  have h25 := (o.hasDerivAt_P25 he_nonneg he_lt hq1 θ).mul_const (u 4)
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  fin_cases k <;> dsimp only
  · have hfn : (fun x ↦ (o.Pdoe x *ᵥ u) ⟨0, by decide⟩) = fun _ ↦ u 0 := by
      funext x; simp [Matrix.mulVec, dotProduct, Pdoe_apply]
    rw [hfn]
    refine (hasDerivAt_const θ (u 0)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
      Adoe_apply, Pdoe_apply, LambdaDoe_apply]
  · have hfn : (fun x ↦ (o.Pdoe x *ᵥ u) ⟨1, by decide⟩) =
        fun x ↦ o.P22 x * u 1 + o.P24 x * u 3 + o.P25 x * u 4 := by
      funext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pdoe_apply, hu0]
    rw [hfn]
    refine ((h22.fun_add h24).fun_add h25).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
      Adoe_apply, Pdoe_apply, LambdaDoe_apply, hu0]
  · have hfn : (fun x ↦ (o.Pdoe x *ᵥ u) ⟨2, by decide⟩) = fun _ ↦ u 2 := by
      funext x; simp [Matrix.mulVec, dotProduct, Pdoe_apply]
    rw [hfn]
    refine (hasDerivAt_const θ (u 2)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
      Adoe_apply, Pdoe_apply, LambdaDoe_apply]
  · have hfn : (fun x ↦ (o.Pdoe x *ᵥ u) ⟨3, by decide⟩) = fun _ ↦ u 3 := by
      funext x; simp [Matrix.mulVec, dotProduct, Pdoe_apply]
    rw [hfn]
    refine (hasDerivAt_const θ (u 3)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
      Adoe_apply, Pdoe_apply, LambdaDoe_apply]
  · have hfn : (fun x ↦ (o.Pdoe x *ᵥ u) ⟨4, by decide⟩) = fun _ ↦ u 4 := by
      funext x; simp [Matrix.mulVec, dotProduct, Pdoe_apply]
    rw [hfn]
    refine (hasDerivAt_const θ (u 4)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
      Adoe_apply, Pdoe_apply, LambdaDoe_apply]
  · have hfn : (fun x ↦ (o.Pdoe x *ᵥ u) ⟨5, by decide⟩) = fun _ ↦ u 5 := by
      funext x; simp [Matrix.mulVec, dotProduct, Pdoe_apply]
    rw [hfn]
    refine (hasDerivAt_const θ (u 5)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
      Adoe_apply, Pdoe_apply, LambdaDoe_apply]

/-- **Global-in-`θ` linearized LVLH ODE for the five non-drifting Keplerian modes**:
for `i.1 < 5`, `ψᵢ(θ) = keplerMode i θ` is differentiable for **every** `θ : ℝ` (without
requiring `cos (θ / 2) ≠ 0`) and solves `dψᵢ/dθ = [A_LVLH,θ(θ)] ψᵢ(θ)`. -/
theorem hasDerivAt_keplerMode_of_lt_five (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0) {i : Fin 6} (hlt : i.1 < 5)
    (θ : ℝ) :
    HasDerivAt (o.keplerMode i) (o.aLvlhTheta θ *ᵥ o.keplerMode i θ) θ := by
  let u := o.GsMatInv o.θ₀ *ᵥ o.vMode i
  have hu0 : u 0 = 0 := o.GsMatInv_mulVec_vMode_zero_of_lt_five hμ ha he_nonneg he_lt hinc hlt
  have hfun : o.keplerMode i = fun x ↦ o.Gc x *ᵥ (o.Pdoe x *ᵥ u) := by
    funext x
    simp only [keplerMode_def, hlt, ↓reduceIte, Pxs_def, Gc_def, u,
      o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hfun]
  refine (hasDerivAt_matrix_mulVec (o.hasDerivAt_Gc hμ ha he_nonneg he_lt θ)
    (o.hasDerivAt_Pdoe_mulVec_of_zero he_nonneg he_lt hq1 hu0 θ)).congr_deriv ?_
  have hmat : ((o.aLvlhTheta θ * o.Gc θ - o.Gc θ * o.Adoe θ) * o.Pdoe θ +
      o.Gc θ * (o.Adoe θ * o.Pdoe θ - o.Pdoe θ * o.LambdaDoe)) * o.GsMatInv o.θ₀ =
      o.aLvlhTheta θ * (o.Gc θ * o.Pdoe θ * o.GsMatInv o.θ₀) -
      (o.FmatInv θ * o.Pxs θ * o.LambdaXs) := by
    simp only [sub_mul, add_mul, mul_sub, Matrix.mul_assoc, Pxs_def, Gc_def, LambdaXs_def,
      o.GsMat_inv_eq hμ ha he_nonneg he_lt hinc]
    rw [← Matrix.mul_assoc (o.GsMatInv o.θ₀) (o.GsMat o.θ₀),
      o.GsMatInv_mul_GsMat hμ ha he_nonneg he_lt hinc, Matrix.one_mul]
    abel
  have hcollapse : (o.aLvlhTheta θ * o.Gc θ - o.Gc θ * o.Adoe θ) *ᵥ (o.Pdoe θ *ᵥ u) +
      o.Gc θ *ᵥ ((o.Adoe θ * o.Pdoe θ - o.Pdoe θ * o.LambdaDoe) *ᵥ u) =
      (((o.aLvlhTheta θ * o.Gc θ - o.Gc θ * o.Adoe θ) * o.Pdoe θ +
        o.Gc θ * (o.Adoe θ * o.Pdoe θ - o.Pdoe θ * o.LambdaDoe)) * o.GsMatInv o.θ₀) *ᵥ
      o.vMode i := by
    simp only [u, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mul_assoc, add_mul]
  rw [hcollapse, hmat, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec (o.vMode i) (o.FmatInv θ * o.Pxs θ) o.LambdaXs,
    o.LambdaXs_mulVec_vMode_of_lt_five hμ ha he_nonneg he_lt hinc hlt, Matrix.mulVec_zero,
    sub_zero]
  simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Global-in-`θ` linearized LVLH ODE for drift-free eccentric Keplerian relative orbits**:
whenever `c 5 = 0`, `x_{c(s)}(θ) = keplerModalState c θ` solves `dx/dθ = [A_LVLH,θ(θ)] x(θ)`
for **every** `θ : ℝ` without branch-cut restrictions. -/
theorem hasDerivAt_keplerModalState_of_drift_eq_zero (hμ : 0 < o.μ) (ha : 0 < o.a)
    (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0)
    {c : Fin 6 → ℝ} (hc5 : c 5 = 0) (θ : ℝ) :
    HasDerivAt (o.keplerModalState c) (o.aLvlhTheta θ *ᵥ o.keplerModalState c θ) θ := by
  have hfun : o.keplerModalState c =
      fun x ↦ ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), c i • o.keplerMode i x := by
    funext x
    rw [o.keplerModalState_eq_sum c x, Fin.sum_univ_six]
    simp [hc5, Finset.sum_insert, add_assoc]
  have hlt_mem : ∀ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), i.1 < 5 := by
    intro i hi; fin_cases i <;> simp at hi ⊢
  rw [hfun]
  have hsum : HasDerivAt
      (fun x ↦ ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), c i • o.keplerMode i x)
      (∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
        c i • (o.aLvlhTheta θ *ᵥ o.keplerMode i θ)) θ :=
    hasDerivAt_pi.mpr fun j ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        HasDerivAt.fun_sum fun i hi ↦
          (hasDerivAt_pi.mp
            (o.hasDerivAt_keplerMode_of_lt_five hμ ha he_nonneg he_lt hinc hq1 (hlt_mem i hi) θ)
            j).const_mul (c i)
  refine hsum.congr_deriv ?_
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_smul _ _ _).symm

/-- Every linear modal superposition `x_{c(s)}(θ) = keplerModalState c θ` solves the exact
linearized eccentric Keplerian relative-motion ODE `dx/dθ = [A_LVLH,θ(θ)] x(θ)`. -/
theorem hasDerivAt_keplerModalState (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e)
    (he_lt : o.e < 1) (hinc : Real.sin o.inc ≠ 0) (hq1 : o.q1 ≠ 0) (c : Fin 6 → ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (o.keplerModalState c) (o.aLvlhTheta θ *ᵥ o.keplerModalState c θ) θ := by
  have hfun : o.keplerModalState c = fun x ↦ ∑ i : Fin 6, c i • o.keplerMode i x :=
    funext fun x ↦ o.keplerModalState_eq_sum c x
  rw [hfun]
  have hsum : HasDerivAt (fun x ↦ ∑ i : Fin 6, c i • o.keplerMode i x)
      (∑ i : Fin 6, c i • (o.aLvlhTheta θ *ᵥ o.keplerMode i θ)) θ :=
    hasDerivAt_pi.mpr fun j ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        HasDerivAt.fun_sum fun i _ ↦
          (hasDerivAt_pi.mp (o.hasDerivAt_keplerMode hμ ha he_nonneg he_lt hinc hq1 i hcos)
            j).const_mul (c i)
  refine hsum.congr_deriv ?_; rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_smul _ _ _).symm

end LinearizedODE

end KeplerChiefOrbit

/-! ### Concrete Non-Degenerate Eccentric Inclined Orbit Witness and Counterexample -/

section ConcreteWitness

/-- Concrete non-degenerate eccentric inclined chief orbit `(μ = 10, a = 3, e = 2/5, inc = π/4,
ω = π/4, θ₀ = π/2)` jointly satisfying all non-singularity and physical hypotheses of
Section 2.1. -/
noncomputable def eccentricInclinedWitness : KeplerChiefOrbit where
  μ := 10
  a := 3
  e := 2 / 5
  inc := Real.pi / 4
  ω := Real.pi / 4
  θ₀ := Real.pi / 2

/-- Unfolded formula for `eccentricInclinedWitness`. -/
theorem eccentricInclinedWitness_def :
    eccentricInclinedWitness =
      { μ := 10, a := 3, e := 2 / 5, inc := Real.pi / 4, ω := Real.pi / 4, θ₀ := Real.pi / 2 } := by
  rfl

/-- Joint intended-domain witness verifying that `eccentricInclinedWitness` satisfies every physical
and non-singularity hypothesis (`0 < μ`, `0 < a`, `0 < e < 1`, `sin i ≠ 0`, `q₁ ≠ 0`, `v_{r,0} ≠ 0`,
`cos (θ₀ / 2) ≠ 0`) together with invertibility, Jordan eigenstructure, initial-state recovery,
rectilinear mode 1, exact offset-circle mode 5, `2π`-periodicity and global-in-`θ` ODE smoothness
of the bounded modes, and the full linearized eccentric Keplerian ODE. -/
theorem eccentricInclinedWitness_properties (xc0 : Fin 6 → ℝ) (θ : ℝ) :
    let o := eccentricInclinedWitness
    0 < o.μ ∧ 0 < o.a ∧ 0 < o.e ∧ o.e < 1 ∧ Real.sin o.inc ≠ 0 ∧ o.q1 ≠ 0 ∧ o.vr0 ≠ 0 ∧
      Real.cos (o.θ₀ / 2) ≠ 0 ∧ IsUnit (o.Pdoe o.θ₀) ∧ IsUnit (o.Fmat o.θ₀) ∧
      IsUnit (o.GsMat o.θ₀) ∧ IsUnit o.Vmat ∧ o.Pxs o.θ₀ = 1 ∧
      o.LambdaXs *ᵥ o.vMode 5 = o.vMode 4 ∧
      o.keplerModalState (o.keplerSphericalConstants (o.Fmat o.θ₀ *ᵥ xc0)) o.θ₀ = xc0 ∧
      o.keplerMode 0 θ = ![0, o.radius θ, 0, 0, o.vr θ, 0] ∧
      (o.keplerMode 4 θ 0) ^ 2 + (o.keplerMode 4 θ 1 - o.modeFiveCenter) ^ 2 =
        (o.modeFiveCenter * o.e) ^ 2 ∧
      Function.Periodic (o.keplerMode 4) (2 * Real.pi) ∧
      HasDerivAt (o.keplerMode 4) (o.aLvlhTheta θ *ᵥ o.keplerMode 4 θ) θ ∧
      HasDerivAt (o.keplerModalState (o.keplerSphericalConstants (o.Fmat o.θ₀ *ᵥ xc0)))
        (o.aLvlhTheta o.θ₀ *ᵥ
          o.keplerModalState (o.keplerSphericalConstants (o.Fmat o.θ₀ *ᵥ xc0)) o.θ₀) o.θ₀ := by
  intro o
  have hμ : 0 < o.μ := by norm_num [o, eccentricInclinedWitness]
  have ha : 0 < o.a := by norm_num [o, eccentricInclinedWitness]
  have he_pos : 0 < o.e := by norm_num [o, eccentricInclinedWitness]
  have he_lt : o.e < 1 := by norm_num [o, eccentricInclinedWitness]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hinc : Real.sin o.inc ≠ 0 := by
    simp only [o, eccentricInclinedWitness, Real.sin_pi_div_four]
    exact div_ne_zero hsq2 two_ne_zero
  have hq1 : o.q1 ≠ 0 := by
    simp only [KeplerChiefOrbit.q1_def, o, eccentricInclinedWitness, Real.cos_pi_div_four]
    exact mul_ne_zero (by norm_num) (div_ne_zero hsq2 two_ne_zero)
  have hvr0 : o.vr0 ≠ 0 := by
    have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
    have hp_ne := o.p_ne_zero ha (by linarith) he_lt
    rw [KeplerChiefOrbit.vr0_def, KeplerChiefOrbit.vr_def]
    have hθ0 : o.θ₀ = Real.pi / 2 := rfl
    rw [hθ0, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simpa only [mul_one, mul_zero, sub_zero] using mul_ne_zero (div_ne_zero hh_ne hp_ne) hq1
  have hcos : Real.cos (o.θ₀ / 2) ≠ 0 := by
    have h4 : o.θ₀ / 2 = Real.pi / 4 := by simp only [o, eccentricInclinedWitness]; ring
    rw [h4, Real.cos_pi_div_four]; exact div_ne_zero hsq2 two_ne_zero
  exact ⟨hμ, ha, he_pos, he_lt, hinc, hq1, hvr0, hcos,
    o.isUnit_Pdoe he_pos.le he_lt o.θ₀, o.isUnit_Fmat ha he_pos.le he_lt o.θ₀,
    o.isUnit_GsMat hμ ha he_pos.le he_lt hinc o.θ₀, o.isUnit_Vmat hμ ha he_pos.le he_lt hvr0,
    o.Pxs_self hμ ha he_pos.le he_lt hinc, o.LambdaXs_mulVec_vMode_five hμ ha he_pos.le he_lt hinc,
    o.keplerModalState_self hμ ha he_pos.le he_lt hinc hvr0 xc0,
    o.keplerMode_zero_eq hμ ha he_pos.le he_lt hinc hq1 θ,
    o.keplerMode_four_circle hμ ha he_pos.le he_lt hinc θ,
    o.keplerMode_periodic_of_lt_five hμ ha he_pos.le he_lt hinc (i := 4) (by decide),
    o.hasDerivAt_keplerMode_of_lt_five hμ ha he_pos.le he_lt hinc hq1 (i := 4) (by decide) θ,
    o.hasDerivAt_keplerModalState hμ ha he_pos.le he_lt hinc hq1 _ hcos⟩

/-- Counterexample to the subscript omission (`r` vs. `r₀`) in Eq. (25a) (`c₁`):
on `eccentricInclinedWitness` at `θ = π` and `xs0 = ![1, 0, 0, 0, 0, 0]`, `r(π) ≠ r₀` and hence
`Vmat *ᵥ keplerSphericalConstantsTypo (radius π) xs0 ≠ xs0`. -/
theorem counterexample_kepler_c1_typo :
    let o := eccentricInclinedWitness
    o.Vmat *ᵥ o.keplerSphericalConstantsTypo (o.radius Real.pi) ![1, 0, 0, 0, 0, 0] ≠
      ![1, 0, 0, 0, 0, 0] := by
  intro o
  have hμ : 0 < o.μ := by norm_num [o, eccentricInclinedWitness]
  have ha : 0 < o.a := by norm_num [o, eccentricInclinedWitness]
  have he_pos : 0 < o.e := by norm_num [o, eccentricInclinedWitness]
  have he_lt : o.e < 1 := by norm_num [o, eccentricInclinedWitness]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hq1 : o.q1 ≠ 0 := by
    simp only [KeplerChiefOrbit.q1_def, o, eccentricInclinedWitness, Real.cos_pi_div_four]
    exact mul_ne_zero (by norm_num) (div_ne_zero hsq2 two_ne_zero)
  have hvr0 : o.vr0 ≠ 0 := by
    have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
    have hp_ne := o.p_ne_zero ha (by linarith) he_lt
    rw [KeplerChiefOrbit.vr0_def, KeplerChiefOrbit.vr_def]
    have hθ0 : o.θ₀ = Real.pi / 2 := rfl
    rw [hθ0, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simpa only [mul_one, mul_zero, sub_zero] using mul_ne_zero (div_ne_zero hh_ne hp_ne) hq1
  have hrpi : o.radius Real.pi ≠ 0 := o.radius_ne_zero ha he_pos.le he_lt Real.pi
  have hkap_ne : o.kappa Real.pi ≠ o.kappa0 := by
    rw [KeplerChiefOrbit.kappa0_def, KeplerChiefOrbit.kappa_def, KeplerChiefOrbit.kappa_def,
      KeplerChiefOrbit.q1_def, KeplerChiefOrbit.q2_def]
    have hθ0 : o.θ₀ = Real.pi / 2 := rfl
    have hω : o.ω = Real.pi / 4 := rfl
    have he : o.e = 2 / 5 := rfl
    rw [hθ0, hω, he, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    intro heq
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hr_ne : o.radius Real.pi ≠ o.r0 := by
    rw [KeplerChiefOrbit.r0_def, KeplerChiefOrbit.radius_def, KeplerChiefOrbit.radius_def,
      ← KeplerChiefOrbit.kappa0_def]
    intro heq
    have hp_ne := o.p_ne_zero ha (by linarith) he_lt
    have hk_pi := o.kappa_ne_zero he_pos.le he_lt Real.pi
    have hk0 := o.kappa0_ne_zero he_pos.le he_lt
    field_simp [hp_ne, hk_pi, hk0] at heq
    exact hkap_ne heq.symm
  exact o.Vmat_mulVec_keplerSphericalConstantsTypo_ne hμ ha he_pos.le he_lt hvr0 hrpi hr_ne
    (by norm_num)

end ConcreteWitness

end Papers.arxiv_2112_02678
