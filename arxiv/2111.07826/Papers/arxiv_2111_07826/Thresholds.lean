module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria I. Delova, Olga S. Rozanova,
   "The Interplay of Regularizing Factors in the Model of Upper Hybrid Oscillations of Cold
   Plasma", arXiv:2111.07826 (v3), https://arxiv.org/abs/2111.07826, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07826.PeriodicAndBlowup
public import Papers.arxiv_2111_07826.Spectrum

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Upper Hybrid Plasma Oscillations: Standard-Pulse Bounds & Collision Thresholds

Sharp amplitude and density estimates for the Section 3 standard pulse (`\eqref{ddd}`), universal
global smoothness for `0 ≤ k < 1 / 2`, and the Section 4 Corollary 1 collision-intensity
thresholds `ν₁(B₀) = uhNuMinus B₀` and `ν₂(B₀) = uhNuPlus B₀` (`arXiv:2111.07826v3`,
`Hybrid2.tex`).

## Main declarations & source correspondence (`Hybrid2.tex`)

* Section 3 (`\eqref{ddd}`, ll. 406–427): `uhStandardPulse_eval_half_rhostar`,
  `abs_uhStandardPulse_le_peak`, `electronDensity_uhStandardPulse_zero`,
  `electronDensity_uhStandardPulse_pos`, `electronDensity_uhStandardPulse_nonneg`,
  `electronDensity_uhStandardPulse_zero_nonpos_iff`, `electronDensity_uhStandardPulse_pos_iff`,
  `uhQ_pos_of_nu_nonneg_of_lt_half`, `uhQ_uhStandardPulse_pos_of_lt_half`,
  `isUpperHybridSol_uhStandardPulse_of_lt_half`.
* Section 4 Corollary 1 (ll. 492–517): `uhB0Crit`, `uhNuCritZero`, `uhThresholdPoly`, `uhNuMinus`,
  `uhNuPlus`, `sixteen_B0_sq_mul_uhK`, `uhNuMinus_sq_eq`, `uhNuPlus_sq_eq`,
  `uhK_eq_biquadratic_thresholds`, `uhNuCritZero_lt_uhNuMinus_and_lt_uhNuPlus`,
  `uhK_nonpos_iff_mem_Icc_thresholds`, `uhK_neg_iff_mem_Ioo_thresholds`,
  `uhK_eq_zero_iff_eq_thresholds`, `uhK_pos_iff_outside_thresholds`, `uhK_pos_of_uhB0Crit_lt_abs`,
  `uhThresholds_at_uhB0Crit`, `uhCubicPoly_roots_real_at_uhB0Crit`,
  `tendsto_uhNuMinus_nhdsWithin_zero`, `tendsto_uhNuPlus_nhdsWithin_zero`,
  `uhK_zero_left_nonpos_iff`, `not_exists_upper_threshold_at_zero`,
  `forall_im_eq_zero_iff_mem_Icc_thresholds`, `exists_im_ne_zero_iff_outside_thresholds`,
  `exists_im_ne_zero_of_uhB0Crit_lt_abs`.

## Formalization Notes

In Section 4 Corollary 1 (`Hybrid2.tex`, lines 492–517):
1. Line 500 writes `B0` instead of `|B₀|` in the denominator of `\nu_\pm`, making `\nu_\pm < 0`
   for `B₀ < 0`; `uhNuMinus` and `uhNuPlus` use `4 * |B₀|` (`uhNuMinus_neg`, `uhNuPlus_neg`).
2. At `B₀ = 0`, `0 ≤ \bar B₀`, yet there is no finite upper threshold `\nu_2(0) < +\infty`:
   `uhNuPlus → +∞` as `B₀ → 0` (`tendsto_uhNuPlus_nhdsWithin_zero`) and `uhK 0 ν ≤ 0 ↔ 2 ≤ ν`
   for `ν ≥ 0` (`not_exists_upper_threshold_at_zero`).
3. At `|B₀| = \bar B₀ = √2 / 4`, the thresholds coalesce to `3√6 / 4` (`uhNuMinus = uhNuPlus =
   uhNuCritZero`) with `uhK B₀ (3√6 / 4) = 0` (`uhThresholds_at_uhB0Crit`) and purely real roots
   (`uhCubicPoly_roots_real_at_uhB0Crit`), refuting strict inequalities `3√6 / 4 < ν₁ < ν₂` and
   oscillatory stabilization for all `|B₀| ≥ \bar B₀`.
-/

public section

namespace Papers.arxiv_2111_07826

open Filter Polynomial Real Set Topology

/-! ### 1. Standard-Pulse Peak, Density Positivity & Universal Non-Blowup (`k < 1 / 2`) -/

section StandardPulseThresholds

private lemma exp_neg_half_eq : Real.exp (-1 / 2) = 1 / Real.sqrt (Real.exp 1) := by
  have h2 : Real.sqrt (Real.exp 1) ^ 2 = Real.exp (1 / 2) ^ 2 := by
    rw [Real.sq_sqrt (Real.exp_pos _).le, sq, ← Real.exp_add]; norm_num
  rw [(sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp h2, one_div, ← Real.exp_neg]
  norm_num

/-- Exact value of the standard pulse at `ρ = ρstar / 2`, attaining `k * ρstar / (2 * √e)`. -/
theorem uhStandardPulse_eval_half_rhostar (k ρstar : ℝ) (hρ : ρstar ≠ 0) :
    uhStandardPulse k ρstar (ρstar / 2) = k * ρstar / (2 * Real.sqrt (Real.exp 1)) := by
  have hexp : -(2 * (ρstar / 2) ^ 2 / ρstar ^ 2) = -1 / 2 := by field_simp [hρ]
  rw [uhStandardPulse_def, hexp, exp_neg_half_eq]; ring

/-- Sharp uniform bound `|uhStandardPulse k ρstar ρ| ≤ |k| * ρstar / (2 * √e)` (`0 < ρstar`). -/
theorem abs_uhStandardPulse_le_peak {k ρstar : ℝ} (hρ : 0 < ρstar) (ρ : ℝ) :
    |uhStandardPulse k ρstar ρ| ≤ |k| * ρstar / (2 * Real.sqrt (Real.exp 1)) := by
  let u : ℝ := 2 * ρ / ρstar
  have hexp_bound : |u| * Real.exp (-u ^ 2 / 2) ≤ Real.exp (-1 / 2) := by
    have hquad : |u| ≤ (u ^ 2 + 1) / 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have hexp1 : (u ^ 2 + 1) / 2 ≤ Real.exp ((u ^ 2 - 1) / 2) := by
      linarith [Real.add_one_le_exp ((u ^ 2 - 1) / 2)]
    have hmul := mul_le_mul_of_nonneg_right (hquad.trans hexp1) (Real.exp_pos (-u ^ 2 / 2)).le
    rwa [← Real.exp_add, show (u ^ 2 - 1) / 2 + -u ^ 2 / 2 = -1 / 2 by ring] at hmul
  have hval : |uhStandardPulse k ρstar ρ| =
      |k| * ρstar / 2 * (|u| * Real.exp (-u ^ 2 / 2)) := by
    rw [uhStandardPulse_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      show |ρ| = ρstar / 2 * |u| by
        dsimp only [u]; rw [abs_div, abs_mul, abs_two, abs_of_pos hρ]; field_simp [hρ.ne'],
      show -(2 * ρ ^ 2 / ρstar ^ 2) = -u ^ 2 / 2 by dsimp only [u]; field_simp [hρ.ne']]
    ring
  have hle := mul_le_mul_of_nonneg_left hexp_bound (by positivity : 0 ≤ |k| * ρstar / 2)
  rw [← hval, exp_neg_half_eq] at hle; exact hle.trans_eq (by ring)

/-- Initial electron density of the standard pulse at the origin `ρ = 0` equals `1 - k`. -/
theorem electronDensity_uhStandardPulse_zero (k ρstar : ℝ) :
    electronDensity (fun _ ↦ uhStandardPulse k ρstar) 0 0 = 1 - k := by
  rw [electronDensity_apply, deriv_uhStandardPulse_zero]

/-- Strict positivity of the initial electron density for `0 ≤ k < 1` and `ρstar ≠ 0`. -/
theorem electronDensity_uhStandardPulse_pos {k ρstar : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hρ : ρstar ≠ 0) (ρ : ℝ) : 0 < electronDensity (fun _ ↦ uhStandardPulse k ρstar) 0 ρ := by
  rw [electronDensity_apply]; linarith [deriv_uhStandardPulse_le hk0 hρ ρ]

/-- Nonnegativity of the initial electron density for `0 ≤ k ≤ 1` and `ρstar ≠ 0`. -/
theorem electronDensity_uhStandardPulse_nonneg {k ρstar : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hρ : ρstar ≠ 0) (ρ : ℝ) : 0 ≤ electronDensity (fun _ ↦ uhStandardPulse k ρstar) 0 ρ := by
  rw [electronDensity_apply]; linarith [deriv_uhStandardPulse_le hk0 hρ ρ]

/-- Sharpness at the origin: initial electron density at `ρ = 0` is nonpositive iff `1 ≤ k`. -/
theorem electronDensity_uhStandardPulse_zero_nonpos_iff (k ρstar : ℝ) :
    electronDensity (fun _ ↦ uhStandardPulse k ρstar) 0 0 ≤ 0 ↔ 1 ≤ k := by
  rw [electronDensity_uhStandardPulse_zero]; constructor <;> intro h <;> linarith

/-- Global positivity of the standard-pulse initial electron density (`0 ≤ k`) iff `k < 1`. -/
theorem electronDensity_uhStandardPulse_pos_iff {k ρstar : ℝ} (hk0 : 0 ≤ k) (hρ : ρstar ≠ 0) :
    (∀ ρ : ℝ, 0 < electronDensity (fun _ ↦ uhStandardPulse k ρstar) 0 ρ) ↔ k < 1 :=
  ⟨fun h ↦ by have h0 := h 0; rw [electronDensity_uhStandardPulse_zero] at h0; linarith,
    fun hk1 ρ ↦ electronDensity_uhStandardPulse_pos hk0 hk1 hρ ρ⟩

/-- Universal strict positivity of `uhQ B₀ ν 0 0 s₀ θ` for all `B₀ : ℝ`, `0 ≤ ν`, `0 ≤ θ`,
and `s₀ < 1 / 2`. -/
theorem uhQ_pos_of_nu_nonneg_of_lt_half {B₀ ν s₀ θ : ℝ} (hν : 0 ≤ ν)
    (hs₀ : s₀ < 1 / 2) (hθ : 0 ≤ θ) : 0 < uhQ B₀ ν 0 0 s₀ θ := by
  let st := uhCharState B₀ ν 0 0 s₀
  have hen := uhEnergy_le_of_nu_nonneg hν ordConnected_univ (mem_univ 0) (mem_univ θ) hθ
    (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν 0 0 s₀ τ).1.hasDerivWithinAt)
    (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν 0 0 s₀ τ).2.1.hasDerivWithinAt)
    (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν 0 0 s₀ τ).2.2.hasDerivWithinAt)
  rw [uhCharState_zero] at hen
  have h1 : (st θ).2.2 ^ 2 ≤ uhEnergy (st θ).1 (st θ).2.1 (st θ).2.2 := by
    rw [uhEnergy_apply]; linarith [sq_nonneg (st θ).1, sq_nonneg (st θ).2.1]
  have hlow : -|s₀| ≤ (st θ).2.2 := (abs_le.mp (sq_le_sq.mp
    (h1.trans (hen.trans_eq (by rw [uhEnergy_apply]; ring))))).1
  rw [uhQ_eq_one_add_charState_sub]
  rcases le_or_gt 0 s₀ with hs | hs <;> [rw [abs_of_nonneg hs] at hlow;
    rw [abs_of_neg hs] at hlow] <;> linarith

/-- For standard-pulse initial data with `0 ≤ k < 1 / 2` and `ρstar ≠ 0`, `uhQ` stays strictly
positive for every `B₀ : ℝ`, `0 ≤ ν`, `0 ≤ θ`, and `ρ₀ : ℝ`. -/
theorem uhQ_uhStandardPulse_pos_of_lt_half {B₀ ν k ρstar : ℝ} (hν : 0 ≤ ν)
    (hρ : ρstar ≠ 0) (hk0 : 0 ≤ k) (hk_half : k < 1 / 2) {θ : ℝ} (hθ : 0 ≤ θ) (ρ₀ : ℝ) :
    0 < uhQ B₀ ν (deriv (0 : ℝ → ℝ) ρ₀) (deriv (0 : ℝ → ℝ) ρ₀)
      (deriv (uhStandardPulse k ρstar) ρ₀) θ := by
  simp only [Pi.zero_def, deriv_const']
  exact uhQ_pos_of_nu_nonneg_of_lt_half hν ((deriv_uhStandardPulse_le hk0 hρ ρ₀).trans_lt hk_half)
    hθ

/-- Universal global `C¹` smoothness of the standard-pulse Cauchy solution for `0 ≤ k < 1 / 2`
across all magnetic fields `B₀ : ℝ` and all nonnegative collision intensities `0 ≤ ν`. -/
theorem isUpperHybridSol_uhStandardPulse_of_lt_half {B₀ ν k ρstar : ℝ}
    (hν : 0 ≤ ν) (hρ : ρstar ≠ 0) (hk0 : 0 ≤ k) (hk_half : k < 1 / 2) :
    IsUpperHybridSol B₀ ν 0 0 (uhStandardPulse k ρstar)
      (uhEulerV₁ B₀ ν 0 0 (uhStandardPulse k ρstar))
      (uhEulerV₂ B₀ ν 0 0 (uhStandardPulse k ρstar))
      (uhEulerE B₀ ν 0 0 (uhStandardPulse k ρstar)) :=
  isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_bdd (n := ⊤) le_top contDiff_const contDiff_const
    (contDiff_uhStandardPulse k ρstar) ⟨|k| * |ρstar| / Real.sqrt 2, fun ρ ↦
      ⟨by rw [Pi.zero_apply, abs_zero]; positivity,
        by rw [Pi.zero_apply, abs_zero]; positivity, abs_uhStandardPulse_le k hρ ρ⟩⟩
    fun _ hθ ρ₀ ↦ (uhQ_uhStandardPulse_pos_of_lt_half hν hρ hk0 hk_half hθ.le ρ₀).ne'

end StandardPulseThresholds

/-! ### 2. Collision-Intensity Thresholds `ν₁(B₀), ν₂(B₀)` & Regime Classification -/

section CollisionThresholds

/-- Critical magnetic-field threshold `√2 / 4` above which oscillations always persist. -/
noncomputable def uhB0Crit : ℝ := Real.sqrt 2 / 4
/-- Definitional expansion of `uhB0Crit`. -/
theorem uhB0Crit_def : uhB0Crit = Real.sqrt 2 / 4 := by rfl
/-- Strict positivity of `uhB0Crit`. -/
theorem uhB0Crit_pos : 0 < uhB0Crit := by
  rw [uhB0Crit_def]; exact div_pos (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)
/-- Square identity `uhB0Crit ^ 2 = 1 / 8`. -/
@[simp, grind =] theorem uhB0Crit_sq : uhB0Crit ^ 2 = 1 / 8 := by
  rw [uhB0Crit_def, div_pow, Real.sq_sqrt zero_le_two]; norm_num

/-- Critical collision intensity `(3 / 4) * √6` at `|B₀| = uhB0Crit`. -/
noncomputable def uhNuCritZero : ℝ := 3 / 4 * Real.sqrt 6
/-- Definitional expansion of `uhNuCritZero`. -/
theorem uhNuCritZero_def : uhNuCritZero = 3 / 4 * Real.sqrt 6 := by rfl
/-- Strict positivity of `uhNuCritZero`. -/
theorem uhNuCritZero_pos : 0 < uhNuCritZero := by
  rw [uhNuCritZero_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
/-- Square identity `uhNuCritZero ^ 2 = 27 / 8`. -/
@[simp, grind =] theorem uhNuCritZero_sq : uhNuCritZero ^ 2 = 27 / 8 := by
  rw [uhNuCritZero_def, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Inner polynomial `1 - 24 B₀² + 192 B₀⁴ - 512 B₀⁶` under the threshold inner radical. -/
def uhThresholdPoly (B₀ : ℝ) : ℝ := 1 - 24 * B₀ ^ 2 + 192 * B₀ ^ 4 - 512 * B₀ ^ 6
/-- Definitional expansion of `uhThresholdPoly`. -/
theorem uhThresholdPoly_def (B₀ : ℝ) :
    uhThresholdPoly B₀ = 1 - 24 * B₀ ^ 2 + 192 * B₀ ^ 4 - 512 * B₀ ^ 6 := by rfl
/-- Cube factorization `uhThresholdPoly B₀ = (1 - 8 * B₀ ^ 2) ^ 3`. -/
theorem uhThresholdPoly_eq_cube (B₀ : ℝ) : uhThresholdPoly B₀ = (1 - 8 * B₀ ^ 2) ^ 3 := by
  rw [uhThresholdPoly_def]; ring

/-- Lower collision-intensity threshold `ν₁(B₀) = ν_-(B₀)` (even in `B₀` via `4 * |B₀|`). -/
noncomputable def uhNuMinus (B₀ : ℝ) : ℝ :=
  Real.sqrt (2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 - 2 * Real.sqrt (uhThresholdPoly B₀)) / (4 * |B₀|)
/-- Definitional expansion of `uhNuMinus`. -/
theorem uhNuMinus_def (B₀ : ℝ) : uhNuMinus B₀ =
    Real.sqrt (2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 - 2 * Real.sqrt (uhThresholdPoly B₀)) /
      (4 * |B₀|) := by rfl

/-- Upper collision-intensity threshold `ν₂(B₀) = ν_+(B₀)` (even in `B₀` via `4 * |B₀|`). -/
noncomputable def uhNuPlus (B₀ : ℝ) : ℝ :=
  Real.sqrt (2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 + 2 * Real.sqrt (uhThresholdPoly B₀)) / (4 * |B₀|)
/-- Definitional expansion of `uhNuPlus`. -/
theorem uhNuPlus_def (B₀ : ℝ) : uhNuPlus B₀ =
    Real.sqrt (2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 + 2 * Real.sqrt (uhThresholdPoly B₀)) /
      (4 * |B₀|) := by rfl

/-- Nonnegativity of `uhNuMinus`. -/
theorem uhNuMinus_nonneg (B₀ : ℝ) : 0 ≤ uhNuMinus B₀ := by rw [uhNuMinus_def]; positivity
/-- Nonnegativity of `uhNuPlus`. -/
theorem uhNuPlus_nonneg (B₀ : ℝ) : 0 ≤ uhNuPlus B₀ := by rw [uhNuPlus_def]; positivity

/-- Evenness of `uhNuMinus` in `B₀`. -/
@[simp, grind =] theorem uhNuMinus_neg (B₀ : ℝ) : uhNuMinus (-B₀) = uhNuMinus B₀ := by
  simp only [uhNuMinus_def, uhThresholdPoly_def, abs_neg, Even.neg_pow (by decide : Even 2),
    Even.neg_pow (by decide : Even 4), Even.neg_pow (by decide : Even 6)]

/-- Evenness of `uhNuPlus` in `B₀`. -/
@[simp, grind =] theorem uhNuPlus_neg (B₀ : ℝ) : uhNuPlus (-B₀) = uhNuPlus B₀ := by
  simp only [uhNuPlus_def, uhThresholdPoly_def, abs_neg, Even.neg_pow (by decide : Even 2),
    Even.neg_pow (by decide : Even 4), Even.neg_pow (by decide : Even 6)]

/-- Totalized value of `uhNuMinus` at `B₀ = 0`. -/
@[simp, grind =] theorem uhNuMinus_zero : uhNuMinus 0 = 0 := by simp [uhNuMinus_def]
/-- Totalized value of `uhNuPlus` at `B₀ = 0`. -/
@[simp, grind =] theorem uhNuPlus_zero : uhNuPlus 0 = 0 := by simp [uhNuPlus_def]

/-- Completion-of-square identity for `16 * B₀ ^ 2 * uhK B₀ ν`. -/
theorem sixteen_B0_sq_mul_uhK (B₀ ν : ℝ) :
    16 * B₀ ^ 2 * uhK B₀ ν = (4 * B₀ ^ 2 * ν ^ 2 + 4 * B₀ ^ 4 - 10 * B₀ ^ 2 - 1 / 2) ^ 2 -
      (1 - 8 * B₀ ^ 2) ^ 3 / 4 := by rw [uhK_def]; ring

private lemma abs_le_uhB0Crit_iff {B₀ : ℝ} : |B₀| ≤ uhB0Crit ↔ B₀ ^ 2 ≤ 1 / 8 := by
  rw [← sq_le_sq₀ (abs_nonneg B₀) uhB0Crit_pos.le, sq_abs, uhB0Crit_sq]
private lemma abs_lt_uhB0Crit_iff {B₀ : ℝ} : |B₀| < uhB0Crit ↔ B₀ ^ 2 < 1 / 8 := by
  rw [← sq_lt_sq₀ (abs_nonneg B₀) uhB0Crit_pos.le, sq_abs, uhB0Crit_sq]
private lemma uhB0Crit_lt_abs_iff {B₀ : ℝ} : uhB0Crit < |B₀| ↔ 1 / 8 < B₀ ^ 2 := by
  rw [← sq_lt_sq₀ uhB0Crit_pos.le (abs_nonneg B₀), sq_abs, uhB0Crit_sq]

private lemma threshold_radicands_of_abs_le {B₀ : ℝ} (hle : |B₀| ≤ uhB0Crit) :
    let t := Real.sqrt (1 - 8 * B₀ ^ 2)
    0 ≤ t ∧ t ≤ 1 ∧ t ^ 2 = 1 - 8 * B₀ ^ 2 ∧ Real.sqrt (uhThresholdPoly B₀) = t ^ 3 ∧
      2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 - 2 * Real.sqrt (uhThresholdPoly B₀) =
        (1 - t) * (3 + t) ^ 3 / 4 ∧
      2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 + 2 * Real.sqrt (uhThresholdPoly B₀) =
        (1 + t) * (3 - t) ^ 3 / 4 ∧
      0 ≤ 2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 - 2 * Real.sqrt (uhThresholdPoly B₀) ∧
      0 ≤ 2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 + 2 * Real.sqrt (uhThresholdPoly B₀) := by
  dsimp only; have hB2 : B₀ ^ 2 ≤ 1 / 8 := abs_le_uhB0Crit_iff.mp hle
  set t := Real.sqrt (1 - 8 * B₀ ^ 2); have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 - 8 * B₀ ^ 2 := Real.sq_sqrt (by linarith)
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg B₀]
  have hB2_eq : B₀ ^ 2 = (1 - t ^ 2) / 8 := by linarith
  have hpoly : Real.sqrt (uhThresholdPoly B₀) = t ^ 3 := by
    rw [uhThresholdPoly_eq_cube, ← ht2, show (t ^ 2) ^ 3 = (t ^ 3) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg ht0 3)]
  have hm : 2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 - 2 * Real.sqrt (uhThresholdPoly B₀) =
      (1 - t) * (3 + t) ^ 3 / 4 := by
    rw [hpoly, show B₀ ^ 4 = (B₀ ^ 2) ^ 2 by ring, hB2_eq]; ring
  have hp : 2 + 40 * B₀ ^ 2 - 16 * B₀ ^ 4 + 2 * Real.sqrt (uhThresholdPoly B₀) =
      (1 + t) * (3 - t) ^ 3 / 4 := by
    rw [hpoly, show B₀ ^ 4 = (B₀ ^ 2) ^ 2 by ring, hB2_eq]; ring
  exact ⟨ht0, ht1, ht2, hpoly, hm, hp,
    hm.symm ▸ mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)) (by norm_num),
    hp.symm ▸ mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)) (by norm_num)⟩

/-- Rational square formula for `uhNuMinus B₀` in `t = √(1 - 8 B₀²)` (`0 < |B₀| ≤ uhB0Crit`). -/
theorem uhNuMinus_sq_eq {B₀ : ℝ} (h0 : B₀ ≠ 0) (hle : |B₀| ≤ uhB0Crit) :
    let t := Real.sqrt (1 - 8 * B₀ ^ 2); (uhNuMinus B₀) ^ 2 = (3 + t) ^ 3 / (8 * (1 + t)) := by
  dsimp only; obtain ⟨_, _, ht2, _, hm, _, hm_nn, _⟩ := threshold_radicands_of_abs_le hle
  set t := Real.sqrt (1 - 8 * B₀ ^ 2); have ht_lt : t < 1 := by nlinarith [sq_pos_of_ne_zero h0]
  rw [uhNuMinus_def, div_pow, Real.sq_sqrt hm_nn, hm, mul_pow, sq_abs,
    show (4 : ℝ) ^ 2 * B₀ ^ 2 = 2 * (1 - t) * (1 + t) by linarith]
  field_simp [show 1 - t ≠ 0 by linarith, show 1 + t ≠ 0 by linarith]; ring

/-- Rational square formula for `uhNuPlus B₀` in `t = √(1 - 8 B₀²)` (`0 < |B₀| ≤ uhB0Crit`). -/
theorem uhNuPlus_sq_eq {B₀ : ℝ} (h0 : B₀ ≠ 0) (hle : |B₀| ≤ uhB0Crit) :
    let t := Real.sqrt (1 - 8 * B₀ ^ 2); (uhNuPlus B₀) ^ 2 = (3 - t) ^ 3 / (8 * (1 - t)) := by
  dsimp only; obtain ⟨_, _, ht2, _, _, hp, _, hp_nn⟩ := threshold_radicands_of_abs_le hle
  set t := Real.sqrt (1 - 8 * B₀ ^ 2); have ht_lt : t < 1 := by nlinarith [sq_pos_of_ne_zero h0]
  rw [uhNuPlus_def, div_pow, Real.sq_sqrt hp_nn, hp, mul_pow, sq_abs,
    show (4 : ℝ) ^ 2 * B₀ ^ 2 = 2 * (1 - t) * (1 + t) by linarith]
  field_simp [show 1 - t ≠ 0 by linarith, show 1 + t ≠ 0 by linarith]; ring

/-- Exact biquadratic factorization of `uhK B₀ ν` in terms of `uhNuMinus B₀` and `uhNuPlus B₀`
for all `0 < |B₀| ≤ uhB0Crit` and all `ν : ℝ`. -/
theorem uhK_eq_biquadratic_thresholds {B₀ : ℝ} (h0 : B₀ ≠ 0) (hle : |B₀| ≤ uhB0Crit) (ν : ℝ) :
    uhK B₀ ν = B₀ ^ 2 * (ν ^ 2 - (uhNuMinus B₀) ^ 2) * (ν ^ 2 - (uhNuPlus B₀) ^ 2) := by
  obtain ⟨_, _, ht2, hpoly, _, _, hm_nn, hp_nn⟩ := threshold_radicands_of_abs_le hle
  set t := Real.sqrt (1 - 8 * B₀ ^ 2); have hB02 : B₀ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hm : 4 * B₀ ^ 2 * (uhNuMinus B₀) ^ 2 = 1 / 2 + 10 * B₀ ^ 2 - 4 * B₀ ^ 4 - t ^ 3 / 2 := by
    rw [uhNuMinus_def, div_pow, Real.sq_sqrt hm_nn, mul_pow, sq_abs, hpoly]
    field_simp [hB02]; ring
  have hp : 4 * B₀ ^ 2 * (uhNuPlus B₀) ^ 2 = 1 / 2 + 10 * B₀ ^ 2 - 4 * B₀ ^ 4 + t ^ 3 / 2 := by
    rw [uhNuPlus_def, div_pow, Real.sq_sqrt hp_nn, mul_pow, sq_abs, hpoly]
    field_simp [hB02]; ring
  have h16 : 16 * B₀ ^ 2 * uhK B₀ ν =
      16 * B₀ ^ 2 * (B₀ ^ 2 * (ν ^ 2 - (uhNuMinus B₀) ^ 2) * (ν ^ 2 - (uhNuPlus B₀) ^ 2)) := by
    rw [sixteen_B0_sq_mul_uhK, ← ht2]
    have hfac : (4 * B₀ ^ 2 * ν ^ 2 + 4 * B₀ ^ 4 - 10 * B₀ ^ 2 - 1 / 2) ^ 2 - (t ^ 2) ^ 3 / 4 =
        (4 * B₀ ^ 2 * ν ^ 2 - 4 * B₀ ^ 2 * (uhNuMinus B₀) ^ 2) *
          (4 * B₀ ^ 2 * ν ^ 2 - 4 * B₀ ^ 2 * (uhNuPlus B₀) ^ 2) := by rw [hm, hp]; ring
    rw [hfac]; ring
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hB02) h16

/-- Strict ordering `uhNuCritZero < uhNuMinus B₀ < uhNuPlus B₀` on `0 < |B₀| < uhB0Crit`. -/
theorem uhNuCritZero_lt_uhNuMinus_and_lt_uhNuPlus {B₀ : ℝ} (h0 : B₀ ≠ 0)
    (hlt : |B₀| < uhB0Crit) : uhNuCritZero < uhNuMinus B₀ ∧ uhNuMinus B₀ < uhNuPlus B₀ := by
  set t := Real.sqrt (1 - 8 * B₀ ^ 2)
  have hB2_lt : B₀ ^ 2 < 1 / 8 := abs_lt_uhB0Crit_iff.mp hlt
  have ht2 : t ^ 2 = 1 - 8 * B₀ ^ 2 := Real.sq_sqrt (by linarith)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_lt : t < 1 := by nlinarith [sq_pos_of_ne_zero h0]
  have hm_sq := uhNuMinus_sq_eq h0 hlt.le; have hp_sq := uhNuPlus_sq_eq h0 hlt.le
  have h1 : uhNuCritZero ^ 2 < (uhNuMinus B₀) ^ 2 := by
    rw [uhNuCritZero_sq, hm_sq, ← sub_pos, show (3 + t) ^ 3 / (8 * (1 + t)) - 27 / 8 =
      t ^ 2 * (9 + t) / (8 * (1 + t)) by field_simp [show 1 + t ≠ 0 by linarith]; ring]
    positivity
  have h2 : (uhNuMinus B₀) ^ 2 < (uhNuPlus B₀) ^ 2 := by
    rw [hm_sq, hp_sq, ← sub_pos, show (3 - t) ^ 3 / (8 * (1 - t)) - (3 + t) ^ 3 / (8 * (1 + t)) =
      2 * t ^ 3 / ((1 - t) * (1 + t)) by
        field_simp [show 1 - t ≠ 0 by linarith, show 1 + t ≠ 0 by linarith]; ring]
    have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt; positivity
  exact ⟨(sq_lt_sq₀ uhNuCritZero_pos.le (uhNuMinus_nonneg B₀)).mp h1,
    (sq_lt_sq₀ (uhNuMinus_nonneg B₀) (uhNuPlus_nonneg B₀)).mp h2⟩

/-- Monotonic regime: for `0 < |B₀| < uhB0Crit`, `0 ≤ ν`, `uhK B₀ ν ≤ 0` iff `ν ∈ [ν₁, ν₂]`. -/
theorem uhK_nonpos_iff_mem_Icc_thresholds {B₀ ν : ℝ} (h0 : B₀ ≠ 0) (hlt : |B₀| < uhB0Crit)
    (hν : 0 ≤ ν) : uhK B₀ ν ≤ 0 ↔ ν ∈ Icc (uhNuMinus B₀) (uhNuPlus B₀) := by
  obtain ⟨hc, hmp⟩ := uhNuCritZero_lt_uhNuMinus_and_lt_uhNuPlus h0 hlt
  have hm_pos := uhNuCritZero_pos.trans hc; have hp_pos := hm_pos.trans hmp
  rw [uhK_eq_biquadratic_thresholds h0 hlt.le ν, mul_assoc (B₀ ^ 2)]
  have hmul : B₀ ^ 2 * ((ν ^ 2 - (uhNuMinus B₀) ^ 2) * (ν ^ 2 - (uhNuPlus B₀) ^ 2)) ≤ 0 ↔
      (ν ^ 2 - (uhNuMinus B₀) ^ 2) * (ν ^ 2 - (uhNuPlus B₀) ^ 2) ≤ 0 :=
    ⟨fun h ↦ nonpos_of_mul_nonpos_right h (sq_pos_of_ne_zero h0),
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h⟩
  rw [hmul, mul_nonpos_iff]
  simp only [sub_nonneg, sub_nonpos, sq_le_sq₀ hν hm_pos.le, sq_le_sq₀ hm_pos.le hν,
    sq_le_sq₀ hν hp_pos.le, sq_le_sq₀ hp_pos.le hν]
  exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨h1, h2⟩, by linarith], fun h ↦ Or.inl h⟩

/-- Exact vanishing locus of `uhK B₀ ν` on `0 < |B₀| < uhB0Crit` and `0 ≤ ν`. -/
theorem uhK_eq_zero_iff_eq_thresholds {B₀ ν : ℝ} (h0 : B₀ ≠ 0) (hlt : |B₀| < uhB0Crit)
    (hν : 0 ≤ ν) : uhK B₀ ν = 0 ↔ ν = uhNuMinus B₀ ∨ ν = uhNuPlus B₀ := by
  obtain ⟨hc, hmp⟩ := uhNuCritZero_lt_uhNuMinus_and_lt_uhNuPlus h0 hlt
  have hm_pos := uhNuCritZero_pos.trans hc; have hp_pos := hm_pos.trans hmp
  rw [uhK_eq_biquadratic_thresholds h0 hlt.le ν, mul_eq_zero, mul_eq_zero]
  simp only [pow_eq_zero_iff (by decide : 2 ≠ 0), h0, false_or, sub_eq_zero,
    sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hν, abs_of_pos hm_pos, abs_of_pos hp_pos]

/-- Strict monotonic regime (`0 < |B₀| < uhB0Crit`, `0 ≤ ν`): `uhK < 0` iff `ν ∈ (ν₁, ν₂)`. -/
theorem uhK_neg_iff_mem_Ioo_thresholds {B₀ ν : ℝ} (h0 : B₀ ≠ 0) (hlt : |B₀| < uhB0Crit)
    (hν : 0 ≤ ν) : uhK B₀ ν < 0 ↔ ν ∈ Ioo (uhNuMinus B₀) (uhNuPlus B₀) := by
  rw [lt_iff_le_and_ne, uhK_nonpos_iff_mem_Icc_thresholds h0 hlt hν, ne_eq,
    uhK_eq_zero_iff_eq_thresholds h0 hlt hν]
  exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 (fun h ↦ hne (Or.inl h.symm)),
      lt_of_le_of_ne h2 (fun h ↦ hne (Or.inr h))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2.le⟩, fun h ↦ by rcases h with rfl | rfl <;> linarith⟩⟩

/-- Oscillatory regime (`0 < |B₀| < uhB0Crit`, `0 ≤ ν`): `0 < uhK B₀ ν` iff `ν < ν₁ ∨ ν₂ < ν`. -/
theorem uhK_pos_iff_outside_thresholds {B₀ ν : ℝ} (h0 : B₀ ≠ 0) (hlt : |B₀| < uhB0Crit)
    (hν : 0 ≤ ν) : 0 < uhK B₀ ν ↔ ν < uhNuMinus B₀ ∨ uhNuPlus B₀ < ν := by
  rw [← not_le, uhK_nonpos_iff_mem_Icc_thresholds h0 hlt hν, mem_Icc, not_and_or, not_le, not_le]

/-- Above `uhB0Crit < |B₀|`, `uhK B₀ ν` is strictly positive for all `ν : ℝ`. -/
theorem uhK_pos_of_uhB0Crit_lt_abs {B₀ : ℝ} (hgt : uhB0Crit < |B₀|) (ν : ℝ) : 0 < uhK B₀ ν := by
  have hB2 : 1 / 8 < B₀ ^ 2 := uhB0Crit_lt_abs_iff.mp hgt
  have hcube : (1 - 8 * B₀ ^ 2) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
  have hmul : 0 < 16 * B₀ ^ 2 * uhK B₀ ν := by
    rw [sixteen_B0_sq_mul_uhK]
    nlinarith [sq_nonneg (4 * B₀ ^ 2 * ν ^ 2 + 4 * B₀ ^ 4 - 10 * B₀ ^ 2 - 1 / 2)]
  exact pos_of_mul_pos_right hmul (by positivity)

/-- Coalescence at `|B₀| = uhB0Crit`: thresholds equal `uhNuCritZero` and `uhK = 0`. -/
theorem uhThresholds_at_uhB0Crit {B₀ : ℝ} (heq : |B₀| = uhB0Crit) :
    uhNuMinus B₀ = uhNuCritZero ∧ uhNuPlus B₀ = uhNuCritZero ∧ uhK B₀ uhNuCritZero = 0 ∧
      ∀ ν : ℝ, 0 ≤ ν → (uhK B₀ ν ≤ 0 ↔ ν = uhNuCritZero) := by
  have hB2 : B₀ ^ 2 = 1 / 8 := by rw [← sq_abs, heq, uhB0Crit_sq]
  have h0 : B₀ ≠ 0 := by intro h; rw [h, zero_pow (by decide : 2 ≠ 0)] at hB2; linarith
  have ht0 : Real.sqrt (1 - 8 * B₀ ^ 2) = 0 := by rw [hB2]; norm_num
  have hm : uhNuMinus B₀ = uhNuCritZero := (sq_eq_sq₀ (uhNuMinus_nonneg B₀)
    uhNuCritZero_pos.le).mp ((uhNuMinus_sq_eq h0 heq.le).trans
      (by simp only [ht0, uhNuCritZero_sq]; norm_num))
  have hp : uhNuPlus B₀ = uhNuCritZero := (sq_eq_sq₀ (uhNuPlus_nonneg B₀)
    uhNuCritZero_pos.le).mp ((uhNuPlus_sq_eq h0 heq.le).trans
      (by simp only [ht0, uhNuCritZero_sq]; norm_num))
  have hK_eq : ∀ ν : ℝ, uhK B₀ ν = B₀ ^ 2 * (ν ^ 2 - uhNuCritZero ^ 2) ^ 2 := fun ν ↦ by
    rw [uhK_eq_biquadratic_thresholds h0 heq.le ν, hm, hp]; ring
  refine ⟨hm, hp, by rw [hK_eq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero], fun ν hν ↦ ?_⟩
  rw [hK_eq]
  exact ⟨fun hle ↦ (sq_eq_sq₀ hν uhNuCritZero_pos.le).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle (sq_pos_of_ne_zero h0)) (sq_nonneg _)))),
    by rintro rfl; simp⟩

/-- At `|B₀| = uhB0Crit`, `ν = uhNuCritZero`, all roots of `uhCubicPoly B₀ ν` are real. -/
theorem uhCubicPoly_roots_real_at_uhB0Crit {B₀ : ℝ} (heq : |B₀| = uhB0Crit) (z : ℂ)
    (hz : aeval z (uhCubicPoly B₀ uhNuCritZero) = 0) : z.im = 0 :=
  (uhK_nonpos_iff_forall_im_eq_zero B₀ uhNuCritZero).mp
    (uhThresholds_at_uhB0Crit heq).2.2.1.le z hz

private lemma tendsto_uhSqrt_nhdsWithin_zero :
    Tendsto (fun B₀ : ℝ ↦ Real.sqrt (1 - 8 * B₀ ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : Continuous (fun B₀ : ℝ ↦ Real.sqrt (1 - 8 * B₀ ^ 2)) := by fun_prop
  simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma mem_nhdsWithin_zero_uhB0Crit : {(0 : ℝ)}ᶜ ∩ Ioo (-uhB0Crit) uhB0Crit ∈ 𝓝[≠] 0 :=
  inter_mem_nhdsWithin _ (Ioo_mem_nhds (neg_lt_zero.mpr uhB0Crit_pos) uhB0Crit_pos)

/-- Unmagnetized limit of the lower threshold: `uhNuMinus B₀ → 2` as `B₀ → 0` (`B₀ ≠ 0`). -/
theorem tendsto_uhNuMinus_nhdsWithin_zero : Tendsto uhNuMinus (𝓝[≠] 0) (𝓝 2) := by
  let f : ℝ → ℝ := fun B₀ ↦ let t := Real.sqrt (1 - 8 * B₀ ^ 2); (3 + t) ^ 3 / (8 * (1 + t))
  have ht := tendsto_uhSqrt_nhdsWithin_zero
  have hf_tend : Tendsto f (𝓝[≠] 0) (𝓝 4) := by
    have hdiv := (((tendsto_const_nhds (x := (3 : ℝ))).add ht).pow 3).div
      ((tendsto_const_nhds (x := (8 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add ht))
      (by norm_num : 8 * (1 + (1 : ℝ)) ≠ 0)
    rw [show ((3 + (1 : ℝ)) ^ 3 / (8 * (1 + 1)) : ℝ) = 4 by norm_num] at hdiv; exact hdiv
  have hev : (fun B₀ ↦ (uhNuMinus B₀) ^ 2) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [mem_nhdsWithin_zero_uhB0Crit] with B₀ ⟨h0, hIoo⟩
    exact uhNuMinus_sq_eq h0 (abs_lt.mpr hIoo).le
  have hcomp := (Real.continuous_sqrt.continuousAt (x := 4)).tendsto.comp
    (hf_tend.congr' hev.symm)
  rw [show Real.sqrt 4 = 2 by rw [← Real.sqrt_sq zero_le_two]; norm_num] at hcomp
  exact hcomp.congr (fun B₀ ↦ Real.sqrt_sq (uhNuMinus_nonneg B₀))

/-- Unmagnetized limit of the upper threshold: `uhNuPlus B₀ → +∞` as `B₀ → 0` (`B₀ ≠ 0`). -/
theorem tendsto_uhNuPlus_nhdsWithin_zero : Tendsto uhNuPlus (𝓝[≠] 0) atTop := by
  let t : ℝ → ℝ := fun B₀ ↦ Real.sqrt (1 - 8 * B₀ ^ 2)
  have ht := tendsto_uhSqrt_nhdsWithin_zero
  have h1t_gt : Tendsto (fun B₀ ↦ 1 - t B₀) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht) ?_
    filter_upwards [mem_nhdsWithin_zero_uhB0Crit] with B₀ ⟨h0, hIoo⟩
    have hB2_lt : B₀ ^ 2 < 1 / 8 := abs_lt_uhB0Crit_iff.mp (abs_lt.mpr hIoo)
    have ht2 : (t B₀) ^ 2 = 1 - 8 * B₀ ^ 2 := Real.sq_sqrt (by linarith)
    exact sub_pos.mpr (by nlinarith [sq_pos_of_ne_zero h0])
  have hnum_tend : Tendsto (fun B₀ ↦ (3 - t B₀) ^ 3 / 8) (𝓝[≠] 0) (𝓝 1) := by
    simpa [show ((3 - (1 : ℝ)) ^ 3 / 8 : ℝ) = 1 by norm_num] using
      (((tendsto_const_nhds (x := (3 : ℝ))).sub ht).pow 3).div_const 8
  have hev : (fun B₀ ↦ (uhNuPlus B₀) ^ 2) =ᶠ[𝓝[≠] 0]
      (fun B₀ ↦ (3 - t B₀) ^ 3 / 8 * (1 - t B₀)⁻¹) := by
    filter_upwards [mem_nhdsWithin_zero_uhB0Crit] with B₀ ⟨h0, hIoo⟩
    rw [uhNuPlus_sq_eq h0 (abs_lt.mpr hIoo).le, div_eq_mul_inv, mul_inv]; ring
  have hsq_atTop := (hnum_tend.pos_mul_atTop zero_lt_one
    (tendsto_inv_nhdsGT_zero.comp h1t_gt)).congr' hev.symm
  rw [tendsto_atTop] at hsq_atTop ⊢
  intro b; filter_upwards [hsq_atTop ((max b 0) ^ 2)] with B₀ hB₀
  exact (le_max_left b 0).trans ((sq_le_sq₀ (le_max_right b 0) (uhNuPlus_nonneg B₀)).mp hB₀)

/-- Unmagnetized monotonic criterion at `B₀ = 0`: for `0 ≤ ν`, `uhK 0 ν ≤ 0 ↔ 2 ≤ ν`. -/
theorem uhK_zero_left_nonpos_iff {ν : ℝ} (hν : 0 ≤ ν) : uhK 0 ν ≤ 0 ↔ 2 ≤ ν := by
  rw [uhK_zero_left]; constructor <;> intro h <;> nlinarith

/-- No finite upper threshold bounds `uhK 0 ν ≤ 0` for `0 ≤ ν`. -/
theorem not_exists_upper_threshold_at_zero :
    ¬ ∃ ν₂ : ℝ, ∀ ν : ℝ, 0 ≤ ν → (uhK 0 ν ≤ 0 → ν ≤ ν₂) := by
  rintro ⟨ν₂, hν₂⟩
  have hle := hν₂ (max 2 (ν₂ + 1)) (le_trans zero_le_two (le_max_left _ _))
    ((uhK_zero_left_nonpos_iff (le_trans zero_le_two (le_max_left _ _))).mpr (le_max_left _ _))
  linarith [le_max_right 2 (ν₂ + 1)]

/-- Spectral monotonic regime (`0 < |B₀| < uhB0Crit`, `0 ≤ ν`): roots real iff `ν ∈ [ν₁, ν₂]`. -/
theorem forall_im_eq_zero_iff_mem_Icc_thresholds {B₀ ν : ℝ} (h0 : B₀ ≠ 0)
    (hlt : |B₀| < uhB0Crit) (hν : 0 ≤ ν) :
    (∀ z : ℂ, aeval z (uhCubicPoly B₀ ν) = 0 → z.im = 0) ↔
      ν ∈ Icc (uhNuMinus B₀) (uhNuPlus B₀) :=
  (uhK_nonpos_iff_forall_im_eq_zero B₀ ν).symm.trans (uhK_nonpos_iff_mem_Icc_thresholds h0 hlt hν)

/-- Spectral oscillatory regime (`0 < |B₀| < uhB0Crit`, `0 ≤ ν`): nonreal root iff outside. -/
theorem exists_im_ne_zero_iff_outside_thresholds {B₀ ν : ℝ} (h0 : B₀ ≠ 0)
    (hlt : |B₀| < uhB0Crit) (hν : 0 ≤ ν) :
    (∃ z : ℂ, aeval z (uhCubicPoly B₀ ν) = 0 ∧ z.im ≠ 0) ↔
      ν < uhNuMinus B₀ ∨ uhNuPlus B₀ < ν :=
  (uhK_pos_iff_exists_im_ne_zero B₀ ν).symm.trans (uhK_pos_iff_outside_thresholds h0 hlt hν)

/-- Above `uhB0Crit < |B₀|`, `uhCubicPoly B₀ ν` always admits a nonreal root for any `ν : ℝ`. -/
theorem exists_im_ne_zero_of_uhB0Crit_lt_abs {B₀ : ℝ} (hgt : uhB0Crit < |B₀|) (ν : ℝ) :
    ∃ z : ℂ, aeval z (uhCubicPoly B₀ ν) = 0 ∧ z.im ≠ 0 :=
  (uhK_pos_iff_exists_im_ne_zero B₀ ν).mp (uhK_pos_of_uhB0Crit_lt_abs hgt ν)

end CollisionThresholds

end Papers.arxiv_2111_07826
