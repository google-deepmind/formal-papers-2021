module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Confined Klein-Gordon
   oscillator from a (2+1)-dimensional G\"{u}rses to a G\"{u}rses or a pseudo-G\"{u}rses
   space-time backgrounds: Invariance and isospectrality", arXiv:2110.13833 (v2),
   https://arxiv.org/abs/2110.13833, DOI: https://doi.org/10.1140/epjc/s10052-022-10085-7.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Energy Equation and Qualitative Spectrum of the Confined KG-Oscillator

Formalization of the spectral energy equation Eq. (21) and qualitative
spectral properties in Section 2 (lines 241–271), Section 3 (lines 336–344), Section 6
(lines 527–540), and Figures 1–4 of `Gurses-PDM.tex`
(`arXiv:2110.13833v2`):

* Eq. (21) residual & equation: `energyEqResidual`, `energyEq`, collapse at `A = B = 0`
  (`energyEq_zero_cornell_iff`), and exact symmetries.
* Existence and uniqueness of positive and negative energy branches `energyPos` (`> 0`) and
  `energyNeg` (`< 0`), root-sign characterization, and monotone comparison criteria.
* Qualitative spectral features: flat-space degeneracy (`Ω = 0`), `ℓ = 0` symmetry, absence of
  level crossings for fixed `ℓ` (`StrictMono` / `StrictAnti` in `n_r`), vorticity boosting and
  energy gap shifts, monotonicity of levels and gap in `η`, continuity in `Ω`, `±ℓ` inversion
  and positive-`Ω` level crossings, and asymptotic slope / partial clustering as `Ω → ±∞`.

## Formalization notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2110_13833

open Filter Topology

/-! ### 1. Spectral Energy Equation (Eq. 21) and Exact Symmetries -/

/-- Residual function of the spectral energy equation Eq. (21). -/
def energyEqResidual (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) : ℝ :=
  E ^ 2 - 2 * Ω * ℓ * E - 2 * η - m ^ 2 - 2 * A * B +
    m ^ 2 * A ^ 2 / (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) -
    2 * Real.sqrt (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) *
      (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1)

theorem energyEqResidual_def (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) :
    energyEqResidual m η A B Ω ℓ n_r E = E ^ 2 - 2 * Ω * ℓ * E - 2 * η - m ^ 2 - 2 * A * B +
      m ^ 2 * A ^ 2 / (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) -
      2 * Real.sqrt (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) *
        (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1) := by dsimp [energyEqResidual]

/-- Spectral energy equation Eq. (21) with denominator/square-root positivity guard
`0 < Ω² E² + η² + A²`. -/
def energyEq (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) : Prop :=
  0 < Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2 ∧ energyEqResidual m η A B Ω ℓ n_r E = 0

theorem energyEq_def (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) : energyEq m η A B Ω ℓ n_r E =
    (0 < Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2 ∧ energyEqResidual m η A B Ω ℓ n_r E = 0) := by
  dsimp [energyEq]

@[simp]
theorem energyEq_iff (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) : energyEq m η A B Ω ℓ n_r E ↔
    0 < Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2 ∧ energyEqResidual m η A B Ω ℓ n_r E = 0 := by
  rw [energyEq_def]

/-- Collapse of Eq. (21) at `A = B = 0` to the unconfined KG-oscillator Eq. (12). -/
theorem energyEq_zero_cornell_iff (m η Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) :
    energyEq m η 0 0 Ω ℓ n_r E ↔ 0 < Ω ^ 2 * E ^ 2 + η ^ 2 ∧
      E ^ 2 - 2 * Ω * ℓ * E - 2 * η - m ^ 2 =
        2 * Real.sqrt (Ω ^ 2 * E ^ 2 + η ^ 2) * (2 * (n_r : ℝ) + |ℓ| + 1) := by
  rw [energyEq_iff, energyEqResidual_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_div, sub_zero, Real.sqrt_sq_eq_abs, sub_eq_zero]

theorem energyEqResidual_neg_omega_neg_ell (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) :
    energyEqResidual m η A B (-Ω) (-ℓ) n_r E = energyEqResidual m η A B Ω ℓ n_r E := by
  simp only [energyEqResidual_def, neg_sq, neg_mul, mul_neg, neg_neg]
theorem energyEq_neg_omega_neg_ell (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) :
    energyEq m η A B (-Ω) (-ℓ) n_r E ↔ energyEq m η A B Ω ℓ n_r E := by
  simp only [energyEq_iff, energyEqResidual_neg_omega_neg_ell, neg_sq]
theorem energyEqResidual_neg_energy_neg_ell (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) :
    energyEqResidual m η A B Ω (-ℓ) n_r (-E) = energyEqResidual m η A B Ω ℓ n_r E := by
  simp only [energyEqResidual_def, neg_sq, neg_mul, mul_neg, neg_neg]
theorem energyEq_neg_energy_neg_ell (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) :
    energyEq m η A B Ω (-ℓ) n_r (-E) ↔ energyEq m η A B Ω ℓ n_r E := by
  simp only [energyEq_iff, energyEqResidual_neg_energy_neg_ell, neg_sq]
theorem energyEqResidual_neg_energy_neg_omega (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) :
    energyEqResidual m η A B (-Ω) ℓ n_r (-E) = energyEqResidual m η A B Ω ℓ n_r E := by
  simp only [energyEqResidual_def, neg_sq, neg_mul, mul_neg, neg_neg]
theorem energyEq_neg_energy_neg_omega (m η A B Ω ℓ : ℝ) (n_r : ℕ) (E : ℝ) :
    energyEq m η A B (-Ω) ℓ n_r (-E) ↔ energyEq m η A B Ω ℓ n_r E := by
  simp only [energyEq_iff, energyEqResidual_neg_energy_neg_omega, neg_sq]

/-! ### 2. Analytic Properties and Unique Energy Branches -/

private def radialCoeff (B ℓ : ℝ) (n_r : ℕ) : ℝ :=
  2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1
private theorem abs_add_one_le_radialCoeff (B ℓ : ℝ) (n_r : ℕ) :
    |ℓ| + 1 ≤ radialCoeff B ℓ n_r := by
  have h1 : |ℓ| ≤ Real.sqrt (ℓ ^ 2 + B ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg B))
  dsimp [radialCoeff]; linarith [show (0 : ℝ) ≤ 2 * (n_r : ℝ) by positivity]
private theorem one_le_radialCoeff (B ℓ : ℝ) (n_r : ℕ) : 1 ≤ radialCoeff B ℓ n_r := by
  linarith [abs_nonneg ℓ, abs_add_one_le_radialCoeff B ℓ n_r]
private theorem abs_le_radialCoeff (B ℓ : ℝ) (n_r : ℕ) : |ℓ| ≤ radialCoeff B ℓ n_r := by
  linarith [abs_add_one_le_radialCoeff B ℓ n_r]
private theorem add_radialCoeff_pos (B ℓ : ℝ) (n_r : ℕ) : 0 < radialCoeff B ℓ n_r + ℓ := by
  linarith [neg_le_abs ℓ, abs_add_one_le_radialCoeff B ℓ n_r]
private theorem offset_pos_of_nonneg {η A B ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) : 0 < η + A * B +
      Real.sqrt (η ^ 2 + A ^ 2) * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1) := by
  have h2 : 0 < 2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1 := by positivity
  linarith [mul_pos (Real.sqrt_pos.mpr hD) h2]

theorem energyEqResidual_at_zero_lt (m η A B Ω ℓ : ℝ) (n_r : ℕ) (hD : 0 < η ^ 2 + A ^ 2)
    (hpos : 0 < η + A * B + Real.sqrt (η ^ 2 + A ^ 2) *
      (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1)) :
    energyEqResidual m η A B Ω ℓ n_r 0 < 0 := by
  rw [energyEqResidual_def, show Ω ^ 2 * (0 : ℝ) ^ 2 + η ^ 2 + A ^ 2 = η ^ 2 + A ^ 2 by ring]
  have hfrac : m ^ 2 * A ^ 2 / (η ^ 2 + A ^ 2) - m ^ 2 ≤ 0 := by
    rw [show m ^ 2 * A ^ 2 / (η ^ 2 + A ^ 2) - m ^ 2 = -(m ^ 2 * η ^ 2 / (η ^ 2 + A ^ 2)) by
      field_simp [hD.ne']; ring]
    exact neg_nonpos.mpr (by positivity)
  have h0sq : (0 : ℝ) ^ 2 = 0 := by norm_num
  linarith

theorem continuous_energyEqResidual (m η A B Ω ℓ : ℝ) (n_r : ℕ) (hD : 0 < η ^ 2 + A ^ 2) :
    Continuous (energyEqResidual m η A B Ω ℓ n_r) := by
  change Continuous (fun E ↦ energyEqResidual m η A B Ω ℓ n_r E); simp_rw [energyEqResidual_def]
  fun_prop (disch := exact fun E ↦ (by linarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg E)] :
    0 < Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2).ne')

private theorem tendsto_inv_add_div_sq_atTop {C b : ℝ} {f : ℝ → ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (hf : ∀ x : ℝ, 0 ≤ f x) :
    Tendsto (fun x : ℝ ↦ C / (f x + b) / x ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x ↦ div_nonneg (div_nonneg hC
    (add_nonneg (hf x) hb.le)) (sq_nonneg x)) ?_ (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (n := 2) (by norm_num)) :
      Tendsto (fun x : ℝ ↦ (C / b) / x ^ 2) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hC hb (le_add_of_nonneg_left
    (hf x))) (sq_nonneg x)

theorem tendsto_energyEqResidual_div_sq_atTop (m η A B Ω ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) :
    Tendsto (fun E : ℝ ↦ energyEqResidual m η A B Ω ℓ n_r E / E ^ 2) atTop (𝓝 1) := by
  let c := radialCoeff B ℓ n_r
  have hc : 0 ≤ c := (one_le_radialCoeff B ℓ n_r).trans' zero_le_one
  have ht1 : Tendsto (fun E : ℝ ↦ 2 * Ω * ℓ / E) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht2 : Tendsto (fun E : ℝ ↦ (2 * η + m ^ 2 + 2 * A * B) / E ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 2) (by norm_num))
  have ht3 : Tendsto (fun E : ℝ ↦
      m ^ 2 * A ^ 2 / (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) / E ^ 2) atTop (𝓝 0) := by
    simpa [add_assoc] using tendsto_inv_add_div_sq_atTop (f := fun E ↦ Ω ^ 2 * E ^ 2)
      (by positivity) hD (fun E ↦ by positivity)
  have ht4 : Tendsto (fun E : ℝ ↦
      2 * Real.sqrt (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) * c / E ^ 2) atTop (𝓝 0) := by
    have h4lim : Tendsto (fun E : ℝ ↦
        2 * c * (|Ω| / E + Real.sqrt (η ^ 2 + A ^ 2) / E ^ 2)) atTop (𝓝 0) := by
      rw [show 𝓝 (0 : ℝ) = 𝓝 (2 * c * (0 + 0)) by congr 1; ring]
      exact tendsto_const_nhds.mul ((tendsto_const_nhds.div_atTop tendsto_id).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 2) (by norm_num))))
    refine squeeze_zero' (Eventually.of_forall fun E ↦ by positivity) ?_ h4lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    have hsq : Real.sqrt (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) ≤
        |Ω| * E + Real.sqrt (η ^ 2 + A ^ 2) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hD.le, show (|Ω| * E) ^ 2 = Ω ^ 2 * E ^ 2 by rw [mul_pow, sq_abs],
        show 0 ≤ |Ω| * E * Real.sqrt (η ^ 2 + A ^ 2) by positivity]
    refine le_trans (le_of_eq (by ring)) ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * c)) (sq_nonneg E)).trans_eq ?_)
    field_simp [hE.ne']
  have hlim : Tendsto (fun E : ℝ ↦ 1 - 2 * Ω * ℓ / E - (2 * η + m ^ 2 + 2 * A * B) / E ^ 2 +
      m ^ 2 * A ^ 2 / (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) / E ^ 2 -
      2 * Real.sqrt (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) * c / E ^ 2) atTop (𝓝 1) := by
    rw [show 𝓝 (1 : ℝ) = 𝓝 (1 - 0 - 0 + 0 - 0) by congr 1; ring]
    exact (((tendsto_const_nhds.sub ht1).sub ht2).add ht3).sub ht4
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
  simp only [energyEqResidual_def, radialCoeff, c]; field_simp [hE.ne']; ring

theorem tendsto_energyEqResidual_atTop (m η A B Ω ℓ : ℝ) (n_r : ℕ) (hD : 0 < η ^ 2 + A ^ 2) :
    Tendsto (energyEqResidual m η A B Ω ℓ n_r) atTop atTop := by
  refine ((tendsto_energyEqResidual_div_sq_atTop m η A B Ω ℓ n_r hD).pos_mul_atTop zero_lt_one
    (tendsto_pow_atTop (n := 2) (by norm_num))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE; field_simp [hE.ne']

private theorem hasDerivAt_energyEqResidual (m η A B Ω ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (E : ℝ) : HasDerivAt (energyEqResidual m η A B Ω ℓ n_r)
      (2 * E - 2 * Ω * ℓ -
        2 * m ^ 2 * A ^ 2 * Ω ^ 2 * E / (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) ^ 2 -
        2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1) * Ω ^ 2 * E /
          Real.sqrt (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2)) E := by
  let D : ℝ → ℝ := fun x ↦ Ω ^ 2 * x ^ 2 + η ^ 2 + A ^ 2
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x ↦ by
    dsimp [D]; linarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg x)]
  have hD_deriv : HasDerivAt D (2 * Ω ^ 2 * E) E :=
    ((((hasDerivAt_pow 2 E).const_mul (Ω ^ 2)).add_const (η ^ 2)).add_const (A ^ 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hinv := (hD_deriv.inv (hD_pos E).ne').const_mul (m ^ 2 * A ^ 2)
  have hsqrt := ((hD_deriv.sqrt (hD_pos E).ne').const_mul 2).mul_const
    (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1)
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * Ω * ℓ * x - 2 * η - m ^ 2 - 2 * A * B)
      (2 * E - 2 * Ω * ℓ) E :=
    (((((hasDerivAt_pow 2 E).sub ((hasDerivAt_id E).const_mul (2 * Ω * ℓ))).sub_const
      (2 * η)).sub_const (m ^ 2)).sub_const (2 * A * B)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one])
  refine (((hpoly.add hinv).sub hsqrt).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp only [energyEqResidual_def, D, div_eq_mul_inv, Pi.add_apply, Pi.sub_apply, Pi.inv_apply]
  · have hs := (Real.sqrt_pos.mpr (hD_pos E)).ne'; have hd := (hD_pos E).ne'
    dsimp only [D] at hs hd ⊢; field_simp [hs, hd]; ring

theorem mul_deriv_sub_energyEqResidual_pos (m η A B Ω ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) {E : ℝ}
    (hF : 0 ≤ energyEqResidual m η A B Ω ℓ n_r E) :
    0 < E * deriv (energyEqResidual m η A B Ω ℓ n_r) E -
      energyEqResidual m η A B Ω ℓ n_r E := by
  set d := Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2; set s := Real.sqrt d; set c := radialCoeff B ℓ n_r
  have hD_pos : 0 < d := by dsimp [d]; linarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg E)]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hc_ge := one_le_radialCoeff B ℓ n_r
  have h_abs_omE : |Ω * E| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [d]; linarith [hD.le])
  have h_abs_prod : |Ω * ℓ * E| ≤ c * s := calc
    |Ω * ℓ * E| = |ℓ| * |Ω * E| := by rw [show Ω * ℓ * E = ℓ * (Ω * E) by ring, abs_mul]
    _ ≤ c * s := mul_le_mul (abs_le_radialCoeff B ℓ n_r) h_abs_omE (abs_nonneg _) (by positivity)
  have h_cross : 0 ≤ Ω * ℓ * E + c * s := by linarith [neg_le_abs (Ω * ℓ * E)]
  have hid : E * deriv (energyEqResidual m η A B Ω ℓ n_r) E -
      energyEqResidual m η A B Ω ℓ n_r E =
      energyEqResidual m η A B Ω ℓ n_r E + 2 * (Ω * ℓ * E + c * s) + 4 * (η + A * B) +
        2 * m ^ 2 * ((Ω ^ 2 * E ^ 2 + η ^ 2) ^ 2 + A ^ 2 * η ^ 2) / d ^ 2 +
        2 * c * (η ^ 2 + A ^ 2) / s := by
    rw [(hasDerivAt_energyEqResidual m η A B Ω ℓ n_r hD E).deriv, energyEqResidual_def]
    have hsq := Real.sq_sqrt hD_pos.le
    set s₀ := Real.sqrt (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2); set d₀ := Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2
    have hs₀_ne : s₀ ≠ 0 := hs_pos.ne'; have hd₀_ne : d₀ ≠ 0 := hD_pos.ne'
    change _ = _; rw [show s = s₀ from rfl, show d = d₀ from rfl]
    dsimp only [c, radialCoeff]; field_simp [hs₀_ne, hd₀_ne]
    linear_combination 2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1) * d₀ ^ 2 * hsq
  rw [hid]; linarith [show 0 < 2 * c * (η ^ 2 + A ^ 2) / s by positivity,
    show 0 ≤ 2 * m ^ 2 * ((Ω ^ 2 * E ^ 2 + η ^ 2) ^ 2 + A ^ 2 * η ^ 2) / d ^ 2 by positivity]

private theorem pos_root_strict_after {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) {E₁ E₂ : ℝ} (hE₁ : 0 < E₁)
    (h12 : E₁ < E₂) (hF₁ : 0 ≤ energyEqResidual m η A B Ω ℓ n_r E₁) :
    0 < energyEqResidual m η A B Ω ℓ n_r E₂ := by
  by_contra hle; push Not at hle
  let F := energyEqResidual m η A B Ω ℓ n_r; let G : ℝ → ℝ := fun E ↦ F E / E
  have hG_cont : ContinuousOn G (Set.Icc E₁ E₂) :=
    (continuous_energyEqResidual m η A B Ω ℓ n_r hD).continuousOn.div continuousOn_id
      (fun E hE ↦ (hE₁.trans_le hE.1).ne')
  have hG_deriv : ∀ E, 0 < E → HasDerivAt G ((E * deriv F E - F E) / E ^ 2) E := fun E hE ↦ by
    have hF_d := hasDerivAt_energyEqResidual m η A B Ω ℓ n_r hD E
    refine (hF_d.div (hasDerivAt_id E) hE.ne').congr_deriv ?_
    simp only [id_eq]; dsimp only [F]; rw [hF_d.deriv]; ring
  set g' := (E₁ * deriv F E₁ - F E₁) / E₁ ^ 2
  have hg'_pos : 0 < g' :=
    div_pos (mul_deriv_sub_energyEqResidual_pos m η A B Ω ℓ n_r hD hη hF₁) (sq_pos_of_pos hE₁)
  have htend : ∀ᶠ E in 𝓝[>] E₁, ‖E - E₁‖⁻¹ * ‖G E - G E₁ - (E - E₁) • g'‖ < g' / 2 :=
    ((hasDerivAt_iff_tendsto.mp (hG_deriv E₁ hE₁)).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (half_pos hg'_pos))
  obtain ⟨E₃, hE₃_mem, hE₃_bd⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT h12) htend).exists
  have hE₃_sub : 0 < E₃ - E₁ := sub_pos.mpr hE₃_mem.1
  have hG₃_gt₁ : G E₁ < G E₃ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE₃_sub, smul_eq_mul, inv_mul_eq_div,
      div_lt_iff₀ hE₃_sub] at hE₃_bd
    have hneg := (abs_lt.mp hE₃_bd).1; linarith [mul_pos (half_pos hg'_pos) hE₃_sub]
  have hG₂_le : G E₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (hE₁.trans h12).le
  have hG₃_pos : 0 < G E₃ := by linarith [div_nonneg hF₁ hE₁.le]
  obtain ⟨Em, hEm_mem, hEm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h12.le) hG_cont
  have hEm_ge : G E₃ ≤ G Em := hEm_max ⟨hE₃_mem.1.le, hE₃_mem.2.le⟩
  have hEm_Ioo : Em ∈ Set.Ioo E₁ E₂ := ⟨lt_of_le_of_ne hEm_mem.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hEm_mem.2 (fun h ↦ by subst h; linarith)⟩
  have hEm_pos : 0 < Em := hE₁.trans hEm_Ioo.1
  have hderiv_zero := (hEm_max.isLocalMax (mem_nhds_iff.mpr
    ⟨Set.Ioo E₁ E₂, Set.Ioo_subset_Icc_self, isOpen_Ioo, hEm_Ioo⟩)).hasDerivAt_eq_zero
      (hG_deriv Em hEm_pos)
  have hFEm_pos : 0 < F Em := by
    have := mul_pos (show 0 < G Em by linarith) hEm_pos
    rwa [div_mul_cancel₀ _ hEm_pos.ne'] at this
  have hderiv_pos : 0 < (Em * deriv F Em - F Em) / Em ^ 2 := div_pos
    (mul_deriv_sub_energyEqResidual_pos m η A B Ω ℓ n_r hD hη hFEm_pos.le) (sq_pos_of_pos hEm_pos)
  linarith

/-- Existence and uniqueness of a positive root `E > 0` of Eq. (21) when `0 < η² + A²` and
`0 ≤ η + A * B`. -/
theorem existsUnique_pos_energyEq (m η A B Ω ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    ∃! E : ℝ, 0 < E ∧ energyEq m η A B Ω ℓ n_r E := by
  have h0 := energyEqResidual_at_zero_lt m η A B Ω ℓ n_r hD (offset_pos_of_nonneg hD hη)
  obtain ⟨R, hR_pos, hR_F⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_energyEqResidual_atTop m η A B Ω ℓ n_r hD).eventually_gt_atTop 0)).exists
  obtain ⟨E₀, hE₀_mem, hE₀_eq⟩ := intermediate_value_Ioo hR_pos.le
    (continuous_energyEqResidual m η A B Ω ℓ n_r hD).continuousOn ⟨h0, hR_F⟩
  refine ⟨E₀, ⟨hE₀_mem.1, (energyEq_iff ..).mpr
    ⟨by linarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg E₀)], hE₀_eq⟩⟩, fun E ⟨hE_pos, hE_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy E E₀ with hlt | heq | hgt
  · exact False.elim ((pos_root_strict_after hD hη hE_pos hlt
      ((energyEq_iff ..).mp hE_eq).2.ge).ne' hE₀_eq)
  · exact heq
  · exact False.elim ((pos_root_strict_after hD hη hE₀_mem.1 hgt
      hE₀_eq.ge).ne' ((energyEq_iff ..).mp hE_eq).2)

/-- Existence and uniqueness of a negative root `E < 0` of Eq. (21) when `0 < η² + A²` and
`0 ≤ η + A * B`. -/
theorem existsUnique_neg_energyEq (m η A B Ω ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    ∃! E : ℝ, E < 0 ∧ energyEq m η A B Ω ℓ n_r E := by
  obtain ⟨E₀, ⟨hE₀_pos, hE₀_eq⟩, hE₀_uniq⟩ := existsUnique_pos_energyEq m η A B Ω (-ℓ) n_r hD hη
  refine ⟨-E₀, ⟨neg_lt_zero.mpr hE₀_pos, (energyEq_neg_energy_neg_ell m η A B Ω ℓ n_r (-E₀)).mp
    (by simpa using hE₀_eq)⟩, fun E ⟨hE_neg, hE_eq⟩ ↦ ?_⟩
  linarith [hE₀_uniq (-E) ⟨neg_pos.mpr hE_neg, (energyEq_neg_energy_neg_ell m η A B Ω ℓ n_r E).mpr
    hE_eq⟩]

/-- Unique positive energy branch `E₊(m, η, A, B, Ω, ℓ, n_r) > 0` of Eq. (21)
(totalized to `0` outside the existence domain). -/
def energyPos (m η A B Ω ℓ : ℝ) (n_r : ℕ) : ℝ :=
  sInf {E : ℝ | 0 < E ∧ energyEq m η A B Ω ℓ n_r E}
theorem energyPos_def (m η A B Ω ℓ : ℝ) (n_r : ℕ) : energyPos m η A B Ω ℓ n_r =
    sInf {E : ℝ | 0 < E ∧ energyEq m η A B Ω ℓ n_r E} := by dsimp [energyPos]

/-- Unique negative energy branch `E₋(m, η, A, B, Ω, ℓ, n_r) < 0` of Eq. (21)
(totalized to `0` outside the existence domain). -/
def energyNeg (m η A B Ω ℓ : ℝ) (n_r : ℕ) : ℝ :=
  sSup {E : ℝ | E < 0 ∧ energyEq m η A B Ω ℓ n_r E}
theorem energyNeg_def (m η A B Ω ℓ : ℝ) (n_r : ℕ) : energyNeg m η A B Ω ℓ n_r =
    sSup {E : ℝ | E < 0 ∧ energyEq m η A B Ω ℓ n_r E} := by dsimp [energyNeg]

theorem energyPos_spec {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) :
    0 < energyPos m η A B Ω ℓ n_r ∧ energyEq m η A B Ω ℓ n_r (energyPos m η A B Ω ℓ n_r) := by
  obtain ⟨E₀, hE₀, huniq⟩ := existsUnique_pos_energyEq m η A B Ω ℓ n_r hD hη
  have hset : {E : ℝ | 0 < E ∧ energyEq m η A B Ω ℓ n_r E} = {E₀} :=
    Set.ext fun E ↦ ⟨fun hE ↦ huniq E hE, fun hE ↦ hE ▸ hE₀⟩
  rwa [energyPos_def, hset, csInf_singleton]
theorem energyPos_pos {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) : 0 < energyPos m η A B Ω ℓ n_r := (energyPos_spec hD hη).1
theorem energyPos_eq {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) : energyEq m η A B Ω ℓ n_r (energyPos m η A B Ω ℓ n_r) :=
  (energyPos_spec hD hη).2
theorem energyPos_residual_eq_zero {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) : energyEqResidual m η A B Ω ℓ n_r (energyPos m η A B Ω ℓ n_r) = 0 :=
  ((energyEq_iff ..).mp (energyPos_eq hD hη)).2
theorem energyPos_unique {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) {E : ℝ} (hE_pos : 0 < E) (hE_eq : energyEq m η A B Ω ℓ n_r E) :
    E = energyPos m η A B Ω ℓ n_r :=
  (existsUnique_pos_energyEq m η A B Ω ℓ n_r hD hη).unique ⟨hE_pos, hE_eq⟩ (energyPos_spec hD hη)
theorem energyPos_eq_iff {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) {E : ℝ} (hE_pos : 0 < E) :
    E = energyPos m η A B Ω ℓ n_r ↔ energyEq m η A B Ω ℓ n_r E :=
  ⟨fun h ↦ h ▸ energyPos_eq hD hη, fun h ↦ energyPos_unique hD hη hE_pos h⟩

theorem energyNeg_spec {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) :
    energyNeg m η A B Ω ℓ n_r < 0 ∧ energyEq m η A B Ω ℓ n_r (energyNeg m η A B Ω ℓ n_r) := by
  obtain ⟨E₀, hE₀, huniq⟩ := existsUnique_neg_energyEq m η A B Ω ℓ n_r hD hη
  have hset : {E : ℝ | E < 0 ∧ energyEq m η A B Ω ℓ n_r E} = {E₀} :=
    Set.ext fun E ↦ ⟨fun hE ↦ huniq E hE, fun hE ↦ hE ▸ hE₀⟩
  rwa [energyNeg_def, hset, csSup_singleton]
theorem energyNeg_neg {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) : energyNeg m η A B Ω ℓ n_r < 0 := (energyNeg_spec hD hη).1
theorem energyNeg_eq {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) : energyEq m η A B Ω ℓ n_r (energyNeg m η A B Ω ℓ n_r) :=
  (energyNeg_spec hD hη).2
theorem energyNeg_unique {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) {E : ℝ} (hE_neg : E < 0) (hE_eq : energyEq m η A B Ω ℓ n_r E) :
    E = energyNeg m η A B Ω ℓ n_r :=
  (existsUnique_neg_energyEq m η A B Ω ℓ n_r hD hη).unique ⟨hE_neg, hE_eq⟩ (energyNeg_spec hD hη)
theorem energyNeg_eq_iff {m η A B Ω ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) {E : ℝ} (hE_neg : E < 0) :
    E = energyNeg m η A B Ω ℓ n_r ↔ energyEq m η A B Ω ℓ n_r E :=
  ⟨fun h ↦ h ▸ energyNeg_eq hD hη, fun h ↦ energyNeg_unique hD hη hE_neg h⟩

theorem energyNeg_eq_neg_energyPos_neg_ell {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    energyNeg m η A B Ω ℓ n_r = -energyPos m η A B Ω (-ℓ) n_r := by
  symm; refine energyNeg_unique hD hη (neg_lt_zero.mpr (energyPos_pos hD hη)) ?_
  exact (energyEq_neg_energy_neg_ell m η A B Ω ℓ n_r _).mp (by simpa using energyPos_eq hD hη)
theorem energyPos_neg_omega_neg_ell {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    energyPos m η A B (-Ω) (-ℓ) n_r = energyPos m η A B Ω ℓ n_r := by
  refine energyPos_unique hD hη (energyPos_pos hD hη) ?_
  exact (energyEq_neg_omega_neg_ell m η A B Ω ℓ n_r _).mp (energyPos_eq hD hη)
theorem energyNeg_neg_omega_neg_ell {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    energyNeg m η A B (-Ω) (-ℓ) n_r = energyNeg m η A B Ω ℓ n_r := by
  rw [energyNeg_eq_neg_energyPos_neg_ell hD hη, energyNeg_eq_neg_energyPos_neg_ell hD hη, neg_neg]
  congr 1; simpa using energyPos_neg_omega_neg_ell (Ω := Ω) (ℓ := -ℓ) hD hη

theorem energyPos_lt_iff {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) {E : ℝ} (hE : 0 < E) :
    energyPos m η A B Ω ℓ n_r < E ↔ 0 < energyEqResidual m η A B Ω ℓ n_r E := by
  have hz := energyPos_residual_eq_zero (m := m) (Ω := Ω) (ℓ := ℓ) (n_r := n_r) hD hη
  refine ⟨fun hlt ↦ pos_root_strict_after hD hη (energyPos_pos hD hη) hlt hz.ge, fun hpos ↦ ?_⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · exact (pos_root_strict_after hD hη hE hlt hpos.le).ne' hz

theorem lt_energyPos_iff {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) {E : ℝ} (hE : 0 < E) :
    E < energyPos m η A B Ω ℓ n_r ↔ energyEqResidual m η A B Ω ℓ n_r E < 0 := by
  have hz := energyPos_residual_eq_zero (m := m) (Ω := Ω) (ℓ := ℓ) (n_r := n_r) hD hη
  refine ⟨fun hlt ↦ ?_, fun hneg ↦ ?_⟩
  · by_contra hge; push Not at hge; exact (pos_root_strict_after hD hη hE hlt hge).ne' hz
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [(energyPos_lt_iff hD hη hE).mp hlt]

theorem energyPos_lt_of_residual_lt {m₁ η₁ A₁ B₁ Ω₁ ℓ₁ m₂ η₂ A₂ B₂ Ω₂ ℓ₂ : ℝ} {n₁ n₂ : ℕ}
    (hD₁ : 0 < η₁ ^ 2 + A₁ ^ 2) (hη₁ : 0 ≤ η₁ + A₁ * B₁)
    (hD₂ : 0 < η₂ ^ 2 + A₂ ^ 2) (hη₂ : 0 ≤ η₂ + A₂ * B₂)
    (h_lt : ∀ E : ℝ, 0 < E →
      energyEqResidual m₁ η₁ A₁ B₁ Ω₁ ℓ₁ n₁ E < energyEqResidual m₂ η₂ A₂ B₂ Ω₂ ℓ₂ n₂ E) :
    energyPos m₂ η₂ A₂ B₂ Ω₂ ℓ₂ n₂ < energyPos m₁ η₁ A₁ B₁ Ω₁ ℓ₁ n₁ := by
  have hE₂_pos := energyPos_pos (m := m₂) (Ω := Ω₂) (ℓ := ℓ₂) (n_r := n₂) hD₂ hη₂
  have hres := h_lt _ hE₂_pos
  rw [energyPos_residual_eq_zero (m := m₂) (Ω := Ω₂) (ℓ := ℓ₂) (n_r := n₂) hD₂ hη₂] at hres
  exact (lt_energyPos_iff hD₁ hη₁ hE₂_pos).mpr hres

/-! ### 3. Qualitative Spectral Phenomena (Section 2, Section 6, Figures 1–4) -/

/-- Closed-form squared energy in the flat-space limit `Ω = 0`. -/
theorem energyPos_zero_omega_sq {m η A B ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) : energyPos m η A B 0 ℓ n_r ^ 2 =
      2 * η + m ^ 2 + 2 * A * B - m ^ 2 * A ^ 2 / (η ^ 2 + A ^ 2) +
        2 * Real.sqrt (η ^ 2 + A ^ 2) * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1) := by
  have h := energyPos_residual_eq_zero (m := m) (Ω := 0) (ℓ := ℓ) (n_r := n_r) hD hη
  rw [energyEqResidual_def,
    show (0 : ℝ) ^ 2 * energyPos m η A B 0 ℓ n_r ^ 2 + η ^ 2 + A ^ 2 = η ^ 2 + A ^ 2 by ring] at h
  linarith

/-- Flat-space `±ℓ` degeneracy at `Ω = 0` (Fig. 4(a)). -/
theorem energyPos_zero_omega_neg_ell {m η A B ℓ : ℝ} {n_r : ℕ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) : energyPos m η A B 0 (-ℓ) n_r = energyPos m η A B 0 ℓ n_r := by
  simpa using energyPos_neg_omega_neg_ell (m := m) (Ω := 0) (ℓ := ℓ) (n_r := n_r) hD hη

/-- Flat-space charge-conjugation symmetry `E₋ = -E₊` at `Ω = 0` (Fig. 4(a)). -/
theorem energyNeg_zero_omega_eq_neg_energyPos {m η A B ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    energyNeg m η A B 0 ℓ n_r = -energyPos m η A B 0 ℓ n_r := by
  rw [energyNeg_eq_neg_energyPos_neg_ell hD hη, energyPos_zero_omega_neg_ell hD hη]

/-- Flat-space strict ordering of positive and negative levels in `|ℓ|` (Fig. 4(a)). -/
theorem energyPos_zero_omega_lt_of_abs_lt {m η A B ℓ₁ ℓ₂ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (habs : |ℓ₁| < |ℓ₂|) :
    energyPos m η A B 0 ℓ₁ n_r < energyPos m η A B 0 ℓ₂ n_r := by
  refine energyPos_lt_of_residual_lt hD hη hD hη fun E _ ↦ ?_
  simp only [energyEqResidual_def, mul_zero, zero_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_add]
  have hsq_lt : ℓ₁ ^ 2 < ℓ₂ ^ 2 := by
    rw [← sq_abs ℓ₁, ← sq_abs ℓ₂]; exact sq_lt_sq' (by linarith [abs_nonneg ℓ₁]) habs
  have hsqrt_lt := Real.sqrt_lt_sqrt (by positivity)
    (by linarith : ℓ₁ ^ 2 + B ^ 2 < ℓ₂ ^ 2 + B ^ 2)
  have hsqrtD := Real.sqrt_pos.mpr hD; nlinarith

theorem energyNeg_zero_omega_lt_of_abs_lt {m η A B ℓ₁ ℓ₂ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (habs : |ℓ₁| < |ℓ₂|) :
    energyNeg m η A B 0 ℓ₂ n_r < energyNeg m η A B 0 ℓ₁ n_r := by
  rw [energyNeg_zero_omega_eq_neg_energyPos hD hη, energyNeg_zero_omega_eq_neg_energyPos hD hη]
  exact neg_lt_neg (energyPos_zero_omega_lt_of_abs_lt hD hη habs)

/-- Absence of rotation-coupling term when `ℓ = 0`: `E₋ = -E₊` (Fig. 3(c), L247). -/
theorem energyNeg_zero_ell_eq_neg_energyPos {m η A B Ω : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    energyNeg m η A B Ω 0 n_r = -energyPos m η A B Ω 0 n_r := by
  rw [energyNeg_eq_neg_energyPos_neg_ell hD hη, neg_zero]

/-- No level crossings in `n_r` for fixed `ℓ` (Fig. 4(b)-(c), L540). -/
theorem strictMono_energyPos_nr {m η A B Ω ℓ : ℝ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) : StrictMono (fun n_r : ℕ ↦ energyPos m η A B Ω ℓ n_r) := by
  intro n₁ n₂ hn; refine energyPos_lt_of_residual_lt hD hη hD hη fun E _ ↦ ?_
  simp only [energyEqResidual_def]
  have hs := Real.sqrt_pos.mpr (by linarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg E)] :
    0 < Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2)
  have hcast : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hn; nlinarith

theorem strictAnti_energyNeg_nr {m η A B Ω ℓ : ℝ} (hD : 0 < η ^ 2 + A ^ 2)
    (hη : 0 ≤ η + A * B) : StrictAnti (fun n_r : ℕ ↦ energyNeg m η A B Ω ℓ n_r) := by
  intro n₁ n₂ hn; dsimp only
  rw [energyNeg_eq_neg_energyPos_neg_ell hD hη, energyNeg_eq_neg_energyPos_neg_ell hD hη]
  exact neg_lt_neg (strictMono_energyPos_nr hD hη hn)

/-- Vorticity boosting and upward energy-gap shift when `0 < Ω * ℓ` (Fig. 3(a)-(b), L247). -/
theorem energyPos_neg_ell_lt_of_mul_pos {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hΩℓ : 0 < Ω * ℓ) :
    energyPos m η A B Ω (-ℓ) n_r < energyPos m η A B Ω ℓ n_r := by
  refine energyPos_lt_of_residual_lt hD hη hD hη fun E hE ↦ ?_
  simp only [energyEqResidual_def, neg_sq]; linarith [mul_pos hΩℓ hE]

theorem energyNeg_neg_ell_lt_of_mul_pos {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hΩℓ : 0 < Ω * ℓ) :
    energyNeg m η A B Ω (-ℓ) n_r < energyNeg m η A B Ω ℓ n_r := by
  rw [energyNeg_eq_neg_energyPos_neg_ell hD hη, energyNeg_eq_neg_energyPos_neg_ell hD hη, neg_neg]
  exact neg_lt_neg (energyPos_neg_ell_lt_of_mul_pos hD hη hΩℓ)

theorem energyPos_add_energyNeg_pos_of_mul_pos {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hΩℓ : 0 < Ω * ℓ) :
    0 < energyPos m η A B Ω ℓ n_r + energyNeg m η A B Ω ℓ n_r := by
  rw [energyNeg_eq_neg_energyPos_neg_ell hD hη]
  linarith [energyPos_neg_ell_lt_of_mul_pos (m := m) (n_r := n_r) hD hη hΩℓ]

/-- Vorticity downward shift when `Ω * ℓ < 0` (Fig. 3(b), L247, L540). -/
theorem energyPos_lt_neg_ell_of_mul_neg {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hΩℓ : Ω * ℓ < 0) :
    energyPos m η A B Ω ℓ n_r < energyPos m η A B Ω (-ℓ) n_r := by
  simpa using energyPos_neg_ell_lt_of_mul_pos (m := m) (ℓ := -ℓ) (n_r := n_r) hD hη (by linarith)

theorem energyNeg_lt_neg_ell_of_mul_neg {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hΩℓ : Ω * ℓ < 0) :
    energyNeg m η A B Ω ℓ n_r < energyNeg m η A B Ω (-ℓ) n_r := by
  simpa using energyNeg_neg_ell_lt_of_mul_pos (m := m) (ℓ := -ℓ) (n_r := n_r) hD hη (by linarith)

theorem energyPos_add_energyNeg_neg_of_mul_neg {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hΩℓ : Ω * ℓ < 0) :
    energyPos m η A B Ω ℓ n_r + energyNeg m η A B Ω ℓ n_r < 0 := by
  rw [energyNeg_eq_neg_energyPos_neg_ell hD hη]
  linarith [energyPos_lt_neg_ell_of_mul_neg (m := m) (n_r := n_r) hD hη hΩℓ]

/-- Even when `ℓ = 0`, nonzero vorticity `Ω ≠ 0` strictly raises `E₊` and lowers `E₋` relative
to `Ω = 0` (L247, Fig. 3(c)). -/
theorem energyPos_zero_omega_lt {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hΩ : Ω ≠ 0) (hΩℓ : 0 ≤ Ω * ℓ) :
    energyPos m η A B 0 ℓ n_r < energyPos m η A B Ω ℓ n_r := by
  refine energyPos_lt_of_residual_lt hD hη hD hη fun E hE ↦ ?_
  simp only [energyEqResidual_def, mul_zero, zero_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_add]
  have hΩE_pos : 0 < Ω ^ 2 * E ^ 2 := mul_pos (sq_pos_of_ne_zero hΩ) (sq_pos_of_pos hE)
  have hfrac : m ^ 2 * A ^ 2 / (Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2) ≤
      m ^ 2 * A ^ 2 / (η ^ 2 + A ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hD (by linarith)
  have hsqrt_lt := Real.sqrt_lt_sqrt hD.le
    (by linarith : η ^ 2 + A ^ 2 < Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2)
  nlinarith [mul_nonneg hΩℓ hE.le,
    show (0 : ℝ) < 2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1 by positivity]

theorem energyNeg_lt_zero_omega {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hΩ : Ω ≠ 0) (hΩℓ : Ω * ℓ ≤ 0) :
    energyNeg m η A B Ω ℓ n_r < energyNeg m η A B 0 ℓ n_r := by
  rw [energyNeg_eq_neg_energyPos_neg_ell hD hη, energyNeg_zero_omega_eq_neg_energyPos hD hη,
    ← energyPos_zero_omega_neg_ell hD hη]
  exact neg_lt_neg (energyPos_zero_omega_lt hD hη hΩ (by linarith))

/-- Monotonicity of `E₊`, `E₋`, and the energy gap `E₊ - E₋` in `η ≥ 0` (Fig. 3, L540). -/
theorem energyPos_lt_of_eta_lt {m η₁ η₂ A B Ω ℓ : ℝ} {n_r : ℕ}
    (hη₁_nonneg : 0 ≤ η₁) (hη₁₂ : η₁ < η₂) (hD₁ : 0 < η₁ ^ 2 + A ^ 2) (hη₁ : 0 ≤ η₁ + A * B) :
    energyPos m η₁ A B Ω ℓ n_r < energyPos m η₂ A B Ω ℓ n_r := by
  have hη_sq_lt : η₁ ^ 2 < η₂ ^ 2 := sq_lt_sq' (by linarith) hη₁₂
  refine energyPos_lt_of_residual_lt (by linarith) (by linarith) hD₁ hη₁ fun E _ ↦ ?_
  simp only [energyEqResidual_def]
  have hD₁_E : 0 < Ω ^ 2 * E ^ 2 + η₁ ^ 2 + A ^ 2 := by
    linarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg E)]
  have hfrac : m ^ 2 * A ^ 2 / (Ω ^ 2 * E ^ 2 + η₂ ^ 2 + A ^ 2) ≤
      m ^ 2 * A ^ 2 / (Ω ^ 2 * E ^ 2 + η₁ ^ 2 + A ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hD₁_E (by linarith)
  have hsqrt := Real.sqrt_lt_sqrt hD₁_E.le
    (by linarith : Ω ^ 2 * E ^ 2 + η₁ ^ 2 + A ^ 2 < Ω ^ 2 * E ^ 2 + η₂ ^ 2 + A ^ 2)
  nlinarith [show (0 : ℝ) < 2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + 1 by positivity]

theorem energyNeg_lt_of_eta_lt {m η₁ η₂ A B Ω ℓ : ℝ} {n_r : ℕ}
    (hη₁_nonneg : 0 ≤ η₁) (hη₁₂ : η₁ < η₂) (hD₁ : 0 < η₁ ^ 2 + A ^ 2) (hη₁ : 0 ≤ η₁ + A * B) :
    energyNeg m η₂ A B Ω ℓ n_r < energyNeg m η₁ A B Ω ℓ n_r := by
  have hD₂ : 0 < η₂ ^ 2 + A ^ 2 := by linarith [sq_lt_sq' (by linarith : -η₂ < η₁) hη₁₂]
  rw [energyNeg_eq_neg_energyPos_neg_ell hD₁ hη₁, energyNeg_eq_neg_energyPos_neg_ell hD₂
    (by linarith)]
  exact neg_lt_neg (energyPos_lt_of_eta_lt hη₁_nonneg hη₁₂ hD₁ hη₁)

theorem energyGap_lt_of_eta_lt {m η₁ η₂ A B Ω ℓ : ℝ} {n_r : ℕ}
    (hη₁_nonneg : 0 ≤ η₁) (hη₁₂ : η₁ < η₂) (hD₁ : 0 < η₁ ^ 2 + A ^ 2) (hη₁ : 0 ≤ η₁ + A * B) :
    energyPos m η₁ A B Ω ℓ n_r - energyNeg m η₁ A B Ω ℓ n_r <
      energyPos m η₂ A B Ω ℓ n_r - energyNeg m η₂ A B Ω ℓ n_r :=
  sub_lt_sub (energyPos_lt_of_eta_lt hη₁_nonneg hη₁₂ hD₁ hη₁)
    (energyNeg_lt_of_eta_lt hη₁_nonneg hη₁₂ hD₁ hη₁)

/-- Continuity of `Ω ↦ E₊(m, η, A, B, Ω, ℓ, n_r)` and `E₋` in the vorticity parameter `Ω`. -/
theorem continuous_energyPos_omega (m η A B ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    Continuous (fun Ω : ℝ ↦ energyPos m η A B Ω ℓ n_r) := by
  rw [continuous_iff_continuousAt]; intro Ω₀; rw [Metric.continuousAt_iff]; intro ε hε
  set E₀ := energyPos m η A B Ω₀ ℓ n_r; have hE₀_pos : 0 < E₀ := energyPos_pos hD hη
  set a := max (E₀ / 2) (E₀ - ε / 2); set b := E₀ + ε / 2
  have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hE₀_pos)
  have ha_lt : a < E₀ := max_lt (half_lt_self hE₀_pos) (by dsimp [E₀]; linarith)
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hcont_at : ∀ E : ℝ, Continuous (fun Ω : ℝ ↦ energyEqResidual m η A B Ω ℓ n_r E) := by
    intro E; simp_rw [energyEqResidual_def]
    fun_prop (disch := exact fun Ω ↦ (by linarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg E)] :
      0 < Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2).ne')
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((hcont_at a).continuousAt.eventually (gt_mem_nhds ((lt_energyPos_iff hD hη ha_pos).mp
      ha_lt))).and ((hcont_at b).continuousAt.eventually (lt_mem_nhds
      ((energyPos_lt_iff hD hη hb_pos).mp (by dsimp [b]; linarith)))))
  refine ⟨δ, hδ_pos, fun Ω hdist ↦ ?_⟩; obtain ⟨hFa', hFb'⟩ := hδ hdist
  have hlo := (lt_energyPos_iff hD hη ha_pos).mpr hFa'
  have hhi := (energyPos_lt_iff hD hη hb_pos).mpr hFb'
  dsimp only [a, b] at hlo hhi
  rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [le_max_right (E₀ / 2) (E₀ - ε / 2)]

theorem continuous_energyNeg_omega (m η A B ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    Continuous (fun Ω : ℝ ↦ energyNeg m η A B Ω ℓ n_r) := by
  have heq : (fun Ω ↦ energyNeg m η A B Ω ℓ n_r) = (fun Ω ↦ -energyPos m η A B Ω (-ℓ) n_r) :=
    funext fun _ ↦ energyNeg_eq_neg_energyPos_neg_ell hD hη
  rw [heq]; exact (continuous_energyPos_omega m η A B (-ℓ) n_r hD hη).neg

/-- Inversion crossing of `±ℓ` levels at `Ω = 0` (Fig. 4(a), L540). -/
theorem energyPos_inversion_crossing {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hℓ : 0 < ℓ) :
    (Ω < 0 → energyPos m η A B Ω ℓ n_r < energyPos m η A B Ω (-ℓ) n_r) ∧
      (energyPos m η A B 0 (-ℓ) n_r = energyPos m η A B 0 ℓ n_r) ∧
      (0 < Ω → energyPos m η A B Ω (-ℓ) n_r < energyPos m η A B Ω ℓ n_r) :=
  ⟨fun hΩ ↦ energyPos_lt_neg_ell_of_mul_neg hD hη (mul_neg_of_neg_of_pos hΩ hℓ),
    energyPos_zero_omega_neg_ell hD hη,
    fun hΩ ↦ energyPos_neg_ell_lt_of_mul_pos hD hη (mul_pos hΩ hℓ)⟩

theorem energyNeg_inversion_crossing {m η A B Ω ℓ : ℝ} {n_r : ℕ}
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) (hℓ : 0 < ℓ) :
    (Ω < 0 → energyNeg m η A B Ω ℓ n_r < energyNeg m η A B Ω (-ℓ) n_r) ∧
      (energyNeg m η A B 0 (-ℓ) n_r = energyNeg m η A B 0 ℓ n_r) ∧
      (0 < Ω → energyNeg m η A B Ω (-ℓ) n_r < energyNeg m η A B Ω ℓ n_r) :=
  ⟨fun hΩ ↦ energyNeg_lt_neg_ell_of_mul_neg hD hη (mul_neg_of_neg_of_pos hΩ hℓ),
    by rw [energyNeg_zero_omega_eq_neg_energyPos hD hη,
      energyNeg_zero_omega_eq_neg_energyPos hD hη, energyPos_zero_omega_neg_ell hD hη],
    fun hΩ ↦ energyNeg_neg_ell_lt_of_mul_pos hD hη (mul_pos hΩ hℓ)⟩

theorem energyPos_unconfined_zero_neg_two : energyPos 1 1 0 0 0 (-2) 0 = 3 := by
  symm; refine energyPos_unique (by norm_num) (by norm_num) (by norm_num) ?_
  rw [energyEq_zero_cornell_iff]; norm_num
theorem energyPos_unconfined_zero_one : energyPos 1 1 0 0 0 1 0 = Real.sqrt 7 := by
  symm; refine energyPos_unique (by norm_num) (by norm_num) (by positivity) ?_
  rw [energyEq_zero_cornell_iff]; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
theorem energyPos_unconfined_one_neg_two_lt : energyPos 1 1 0 0 1 (-2) 0 < 4 := by
  refine (energyPos_lt_iff (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 4)).mpr ?_
  rw [energyEqResidual_def, show Real.sqrt ((-2 : ℝ) ^ 2 + 0 ^ 2) = 2 by
    rw [show (-2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 29 / 6)).mpr
    (by norm_num : (1 : ℝ) ^ 2 * 4 ^ 2 + 1 ^ 2 + 0 ^ 2 < (29 / 6) ^ 2)
  norm_num at hs ⊢; linarith
theorem lt_energyPos_unconfined_one_one : 4 < energyPos 1 1 0 0 1 1 0 := by
  refine (lt_energyPos_iff (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 4)).mpr ?_
  rw [energyEqResidual_def, show Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 by
    rw [show (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs := (Real.lt_sqrt (by norm_num)).mpr
    (by norm_num : (4 : ℝ) ^ 2 < 1 ^ 2 * 4 ^ 2 + 1 ^ 2 + 0 ^ 2)
  norm_num at hs ⊢; linarith

/-- Positive-`Ω` level crossing between `ℓ = -2` and `ℓ = 1` in `(0, 1)` (Fig. 1(a)). -/
theorem exists_energyPos_crossing_unconfined :
    ∃ Ω ∈ Set.Ioo (0 : ℝ) 1, energyPos 1 1 0 0 Ω (-2) 0 = energyPos 1 1 0 0 Ω 1 0 := by
  let g : ℝ → ℝ := fun Ω ↦ energyPos 1 1 0 0 Ω 1 0 - energyPos 1 1 0 0 Ω (-2) 0
  have hg_cont : Continuous g :=
    (continuous_energyPos_omega 1 1 0 0 1 0 (by norm_num) (by norm_num)).sub
      (continuous_energyPos_omega 1 1 0 0 (-2) 0 (by norm_num) (by norm_num))
  have hg0 : g 0 < 0 := by
    dsimp [g]; rw [energyPos_unconfined_zero_one, energyPos_unconfined_zero_neg_two]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (7 : ℝ) < 3 ^ 2)]
  have hg1 : 0 < g 1 := by
    dsimp [g]; linarith [energyPos_unconfined_one_neg_two_lt, lt_energyPos_unconfined_one_one]
  obtain ⟨Ω, hΩ_mem, hΩ_eq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg0, hg1⟩
  exact ⟨Ω, hΩ_mem, by dsimp [g] at hΩ_eq; linarith⟩

private theorem tendsto_energyEqResidual_ray_atTop (m η A B ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun Ω : ℝ ↦ energyEqResidual m η A B Ω ℓ n_r (t * Ω) / Ω ^ 2) atTop
      (𝓝 (t * (t - 2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + ℓ + 1)))) := by
  let c := radialCoeff B ℓ n_r
  have hconst1 : Tendsto (fun Ω : ℝ ↦ (2 * η + m ^ 2 + 2 * A * B) / Ω ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 2) (by norm_num))
  have hfrac : Tendsto (fun Ω : ℝ ↦
      m ^ 2 * A ^ 2 / (Ω ^ 2 * (t * Ω) ^ 2 + η ^ 2 + A ^ 2) / Ω ^ 2) atTop (𝓝 0) := by
    simpa [add_assoc] using tendsto_inv_add_div_sq_atTop (f := fun Ω ↦ Ω ^ 2 * (t * Ω) ^ 2)
      (by positivity) hD (fun Ω ↦ by positivity)
  have hsqrt_lim : Tendsto (fun Ω : ℝ ↦ Real.sqrt (t ^ 2 + (η ^ 2 + A ^ 2) / Ω ^ 4))
      atTop (𝓝 t) := by
    have hinner : Tendsto (fun Ω : ℝ ↦ t ^ 2 + (η ^ 2 + A ^ 2) / Ω ^ 4) atTop (𝓝 (t ^ 2)) := by
      rw [show 𝓝 (t ^ 2) = 𝓝 (t ^ 2 + 0) by congr 1; ring]
      exact tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 4) (by norm_num)))
    have := hinner.sqrt; rwa [Real.sqrt_sq ht.le] at this
  have hlim : Tendsto (fun Ω : ℝ ↦ t ^ 2 - 2 * ℓ * t - (2 * η + m ^ 2 + 2 * A * B) / Ω ^ 2 +
        m ^ 2 * A ^ 2 / (Ω ^ 2 * (t * Ω) ^ 2 + η ^ 2 + A ^ 2) / Ω ^ 2 -
        2 * c * Real.sqrt (t ^ 2 + (η ^ 2 + A ^ 2) / Ω ^ 4))
      atTop (𝓝 (t * (t - 2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + ℓ + 1)))) := by
    rw [show 𝓝 (t * (t - 2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + ℓ + 1))) =
        𝓝 (t ^ 2 - 2 * ℓ * t - 0 + 0 - 2 * c * t) by congr 1; dsimp [c, radialCoeff]; ring]
    exact (((tendsto_const_nhds.sub hconst1).add hfrac).sub (tendsto_const_nhds.mul hsqrt_lim))
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
  have hrad : Real.sqrt (Ω ^ 2 * (t * Ω) ^ 2 + η ^ 2 + A ^ 2) =
      Ω ^ 2 * Real.sqrt (t ^ 2 + (η ^ 2 + A ^ 2) / Ω ^ 4) := by
    have heq : Ω ^ 2 * (t * Ω) ^ 2 + η ^ 2 + A ^ 2 =
        (Ω ^ 2) ^ 2 * (t ^ 2 + (η ^ 2 + A ^ 2) / Ω ^ 4) := by field_simp [hΩ.ne']; ring
    rw [heq, Real.sqrt_mul (sq_nonneg (Ω ^ 2)), Real.sqrt_sq (sq_nonneg Ω)]
  rw [energyEqResidual_def, hrad]; dsimp [c, radialCoeff]; field_simp [hΩ.ne']; ring

/-- Asymptotic linear slope of `E₊(Ω)` as `Ω → +∞`:
`E₊(Ω) / Ω → 2 (2 n_r + √(ℓ² + B²) + ℓ + 1)` (Fig. 1(a), Fig. 2(b)-(f)). -/
theorem tendsto_energyPos_div_omega_atTop (m η A B ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    Tendsto (fun Ω : ℝ ↦ energyPos m η A B Ω ℓ n_r / Ω) atTop
      (𝓝 (2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + ℓ + 1))) := by
  set S := 2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) + ℓ + 1)
  have hS_pos : 0 < S := by
    have := add_radialCoeff_pos B ℓ n_r; dsimp [S, radialCoeff] at this ⊢; linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ := min (ε / 2) (S / 2); set t₁ := S - δ; set t₂ := S + δ
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hS_pos)
  have ht₁_pos : 0 < t₁ := by
    dsimp [t₁]; linarith [(min_le_right (ε / 2) (S / 2)).trans_lt (half_lt_self hS_pos)]
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_energyEqResidual_ray_atTop m η A B ℓ n_r hD ht₁_pos).eventually
      (gt_mem_nhds (mul_neg_of_pos_of_neg ht₁_pos (by dsimp [t₁, S]; linarith)))).and
      ((tendsto_energyEqResidual_ray_atTop m η A B ℓ n_r hD ht₂_pos).eventually
        (lt_mem_nhds (mul_pos ht₂_pos (by dsimp [t₂, S]; linarith))))))
  refine ⟨M, fun Ω hΩ ↦ ?_⟩; obtain ⟨hΩ_pos, hF₁_div, hF₂_div⟩ := hM Ω hΩ
  have hlo' : t₁ < energyPos m η A B Ω ℓ n_r / Ω := (lt_div_iff₀ hΩ_pos).mpr
    ((lt_energyPos_iff hD hη (mul_pos ht₁_pos hΩ_pos)).mpr
      (by simpa [hΩ_pos.ne'] using mul_neg_of_neg_of_pos hF₁_div (sq_pos_of_pos hΩ_pos)))
  have hhi' : energyPos m η A B Ω ℓ n_r / Ω < t₂ := (div_lt_iff₀ hΩ_pos).mpr
    ((energyPos_lt_iff hD hη (mul_pos ht₂_pos hΩ_pos)).mpr
      (by simpa [hΩ_pos.ne'] using mul_pos hF₂_div (sq_pos_of_pos hΩ_pos)))
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [(min_le_left (ε / 2) (S / 2)).trans_lt (half_lt_self hε)]

/-- Asymptotic slope of `E₊(Ω)` as `Ω → -∞` via `(Ω, ℓ) ↔ (-Ω, -ℓ)`. -/
theorem tendsto_energyPos_div_omega_atBot (m η A B ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    Tendsto (fun Ω : ℝ ↦ energyPos m η A B Ω ℓ n_r / Ω) atBot
      (𝓝 (-2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) - ℓ + 1))) := by
  have hneg := ((tendsto_energyPos_div_omega_atTop m η A B (-ℓ) n_r hD hη).comp
    tendsto_neg_atBot_atTop).neg
  rw [show -(2 * (2 * (n_r : ℝ) + Real.sqrt ((-ℓ) ^ 2 + B ^ 2) + -ℓ + 1)) =
      -2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) - ℓ + 1) by
    simp only [neg_sq]; ring] at hneg
  refine hneg.congr' (Eventually.of_forall fun Ω ↦ ?_)
  dsimp [Function.comp_apply]; rw [energyPos_neg_omega_neg_ell hD hη, div_neg, neg_neg]

/-- Partial clustering of positive levels when `B = 0` and `ℓ ≤ 0`: all `ℓ ≤ 0` share the
exact same asymptotic slope `2 (2 n_r + 1)` as `Ω → +∞` (Fig. 1(a)). -/
theorem tendsto_energyPos_div_omega_atTop_zeroB (m η A : ℝ) {ℓ : ℝ} (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η) (hℓ : ℓ ≤ 0) :
    Tendsto (fun Ω : ℝ ↦ energyPos m η A 0 Ω ℓ n_r / Ω) atTop
      (𝓝 (2 * (2 * (n_r : ℝ) + 1))) := by
  have h := tendsto_energyPos_div_omega_atTop m η A 0 ℓ n_r hD (by simpa using hη)
  rwa [show 2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + 0 ^ 2) + ℓ + 1) = 2 * (2 * (n_r : ℝ) + 1) by
    rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos hℓ]; ring] at h

/-- Asymptotic slope and partial clustering of `E₋(Ω)` as `Ω → +∞` (Fig. 1(a)). -/
theorem tendsto_energyNeg_div_omega_atTop (m η A B ℓ : ℝ) (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η + A * B) :
    Tendsto (fun Ω : ℝ ↦ energyNeg m η A B Ω ℓ n_r / Ω) atTop
      (𝓝 (-2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) - ℓ + 1))) := by
  have h := (tendsto_energyPos_div_omega_atTop m η A B (-ℓ) n_r hD hη).neg
  rw [show -(2 * (2 * (n_r : ℝ) + Real.sqrt ((-ℓ) ^ 2 + B ^ 2) + -ℓ + 1)) =
      -2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + B ^ 2) - ℓ + 1) by simp only [neg_sq]; ring] at h
  refine h.congr' (Eventually.of_forall fun Ω ↦ ?_)
  dsimp only; rw [energyNeg_eq_neg_energyPos_neg_ell hD hη, neg_div]

theorem tendsto_energyNeg_div_omega_atTop_zeroB (m η A : ℝ) {ℓ : ℝ} (n_r : ℕ)
    (hD : 0 < η ^ 2 + A ^ 2) (hη : 0 ≤ η) (hℓ : 0 ≤ ℓ) :
    Tendsto (fun Ω : ℝ ↦ energyNeg m η A 0 Ω ℓ n_r / Ω) atTop
      (𝓝 (-2 * (2 * (n_r : ℝ) + 1))) := by
  have h := tendsto_energyNeg_div_omega_atTop m η A 0 ℓ n_r hD (by simpa using hη)
  rwa [show -2 * (2 * (n_r : ℝ) + Real.sqrt (ℓ ^ 2 + 0 ^ 2) - ℓ + 1) = -2 * (2 * (n_r : ℝ) + 1) by
    rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg hℓ]; ring] at h

end Papers.arxiv_2110_13833
end
