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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2111_07826.Characteristics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Upper Hybrid Plasma Oscillations: Periodicity, Blow-Up, Standard Pulse & Errata

Undamped periodic theory (``, `\eqref{crit2}`), blow-up criterion (``,
`\eqref{Tc}`) with gradient/density divergence, Section 3 standard-pulse witnesses (`\eqref{ddd}`,
`\eqref{k_kr}`), and errata disproofs (`arXiv:2111.07826v3`,
`Hybrid2.tex`).

## Main declarations

* Undamped theory (``, `\eqref{crit2}`): `uhCharState_nu_zero_eq`, `uhQ_nu_zero_eq`,
  `uhCharState_add_uhPeriod`, `uhQ_add_uhPeriod`, `uhCharMap_add_uhPeriod`,
  `uhCharInv_add_uhPeriod`, `uhEuler_add_uhPeriod`, `uhUndampedCrit`,
  `exists_uhQ_nu_zero_eq_zero_mem_Ioo`, `forall_uhQ_nu_zero_pos_iff`,
  `uhUndampedCrit_lt_zero_of_isUpperHybridSolOn_Icc_uhPeriod`,
  `uhUndampedCrit_lt_zero_of_isUpperHybridSol`,
  `uhUndampedCrit_lt_zero_of_isPeriodicUpperHybridSol`,
  `not_isUpperHybridSolOn_Icc_uhPeriod_of_crit_nonneg`,
  `isPeriodicUpperHybridSol_uhEuler_of_surj`, `isPeriodicUpperHybridSol_uhEuler_of_bdd`,
  `uhEnergy_const_of_isPeriodicUpperHybridSol`.
* Blow-up criterion (``, `\eqref{Tc}`): `uhBlowupTime`, `uhBlowupTime_nonneg`,
  `uhQ_pos_of_lt_uhBlowupTime`, `uhBlowupTime_pos_of_bddDeriv`, `uhQ_pos_of_isUpperHybridSol`,
  `uhQ_ne_zero_of_isUpperHybridSol`, `isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_surj`,
  `isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_bdd`, `isUpperHybridSolOn_Ico_uhBlowupTime_of_bdd`,
  `not_isUpperHybridSolOn_Icc_of_uhQ_eq_zero`, `not_isUpperHybridSolOn_Icc_of_uhBlowupTime_lt`,
  `tendsto_deriv_sq_sum_atTop_of_uhQ_eq_zero`, `tendsto_abs_electronDensity_atTop_of_uhQ_eq_zero`,
  `exists_blowup_mem_Ioo_uhPeriod_of_crit_nonneg`.
* Standard pulse `\eqref{ddd}`, `\eqref{k_kr}` & errata: `uhStandardPulse`,
  `contDiff_uhStandardPulse`, `deriv_uhStandardPulse_zero`, `deriv_uhStandardPulse_le`,
  `abs_uhStandardPulse_le`, `uhStandardPulse_periodic_witness`, `uhCritPulseK`, `uhQ_B0_zero_eq`,
  `uhQ_B0_zero_crit_eq_zero`, `uhQ_B0_zero_pos_of_lt_crit`, `uhStandardPulse_damped_witness`,
  `not_exists_upperHybridSolOn_Icc_pi_arctan`, `not_exists_periodicUpperHybridSol_arctan`.

## Source correspondence

* `Hybrid2.tex` (`arXiv:2111.07826v3`): Theorem 1 (``,
  `\eqref{crit2}`, lines 210–216); Theorem 3 (``, `\eqref{Tc}`, lines 348–364);
  Section 3 pulse `\eqref{ddd}` and `\eqref{k_kr}` (lines 400–427).

## Formalization Notes

1. Literal sufficiency of Theorems 1 (``, lines 210–216) and 3 (``, lines
   348–356) fails for unbounded `C^∞` data (`not_exists_upperHybridSolOn_Icc_pi_arctan`,
   `not_exists_periodicUpperHybridSol_arctan`; repaired via `hsurj` or `hbdd`).
2. In `\eqref{Tc}` (line 354), `inf_{θ_* > 0} {ρ₀ ∈ ℝ | Q(θ_*, ρ₀) = 0}` is a misprint for the
   infimum of roots `θ_* > 0` over `ρ₀ ∈ ℝ` (line 363), formalized in `uhBlowupTime`.
-/

public section

namespace Papers.arxiv_2111_07826

open Filter Function Real Set Topology
open scoped ContDiff

private lemma continuous_uhQ_time (B₀ ν q₁₀ q₂₀ s₀ : ℝ) : Continuous (uhQ B₀ ν q₁₀ q₂₀ s₀) := by
  have h : uhQ B₀ ν q₁₀ q₂₀ s₀ =
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ uhQ B₀ ν p.1.1 p.1.2.1 p.1.2.2 p.2) ∘
        fun τ ↦ ((q₁₀, q₂₀, s₀), τ) := by rfl
  rw [h]; exact (contDiff_uhQ B₀ ν).continuous.comp (continuous_const.prodMk continuous_id)

private lemma continuous_uhCharState_time (B₀ ν v₁₀ v₂₀ e₀ : ℝ) :
    Continuous (uhCharState B₀ ν v₁₀ v₂₀ e₀) := by
  have h : uhCharState B₀ ν v₁₀ v₂₀ e₀ =
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ uhCharState B₀ ν p.1.1 p.1.2.1 p.1.2.2 p.2) ∘
        fun τ ↦ ((v₁₀, v₂₀, e₀), τ) := by rfl
  rw [h]; exact (contDiff_uhCharState B₀ ν).continuous.comp (continuous_const.prodMk continuous_id)

/-! ### 1. Undamped (`ν = 0`) Closed Form, Periodicity & Theorem 1 -/

section UndampedTheory

/-- Exact trigonometric closed form for `uhCharState` at zero damping (`ν = 0`),
with angular frequency `ω₀ = √(1 + B₀²)`. -/
theorem uhCharState_nu_zero_eq (B₀ v₁₀ v₂₀ e₀ θ : ℝ) :
    let ω₀ := Real.sqrt (1 + B₀ ^ 2)
    let e := e₀ + (v₁₀ / ω₀) * Real.sin (ω₀ * θ) -
      ((e₀ + B₀ * v₂₀) / ω₀ ^ 2) * (1 - Real.cos (ω₀ * θ))
    uhCharState B₀ 0 v₁₀ v₂₀ e₀ θ =
      (v₁₀ * Real.cos (ω₀ * θ) - ((e₀ + B₀ * v₂₀) / ω₀) * Real.sin (ω₀ * θ),
        v₂₀ + B₀ * (e - e₀), e) := by
  dsimp only; let ω₀ := Real.sqrt (1 + B₀ ^ 2)
  have hωpos : 0 < ω₀ := Real.sqrt_pos.mpr (by positivity)
  have hωne : ω₀ ≠ 0 := hωpos.ne'
  have hωsq : ω₀ ^ 2 = 1 + B₀ ^ 2 := Real.sq_sqrt (by positivity)
  let e : ℝ → ℝ := fun τ ↦
    e₀ + (v₁₀ / ω₀) * Real.sin (ω₀ * τ) - ((e₀ + B₀ * v₂₀) / ω₀ ^ 2) * (1 - Real.cos (ω₀ * τ))
  let v₁ : ℝ → ℝ := fun τ ↦
    v₁₀ * Real.cos (ω₀ * τ) - ((e₀ + B₀ * v₂₀) / ω₀) * Real.sin (ω₀ * τ)
  let v₂ : ℝ → ℝ := fun τ ↦ v₂₀ + B₀ * (e τ - e₀)
  have hsin : ∀ τ, HasDerivAt (fun t ↦ Real.sin (ω₀ * t)) (ω₀ * Real.cos (ω₀ * τ)) τ := fun τ ↦
    ((Real.hasDerivAt_sin (ω₀ * τ)).comp τ ((hasDerivAt_id τ).const_mul ω₀)).congr_deriv (by ring)
  have hcos : ∀ τ, HasDerivAt (fun t ↦ Real.cos (ω₀ * t)) (-ω₀ * Real.sin (ω₀ * τ)) τ := fun τ ↦
    ((Real.hasDerivAt_cos (ω₀ * τ)).comp τ ((hasDerivAt_id τ).const_mul ω₀)).congr_deriv (by ring)
  have he_d : ∀ τ, HasDerivWithinAt e (v₁ τ) univ τ := fun τ ↦
    (((hasDerivAt_const τ e₀).fun_add ((hsin τ).const_mul (v₁₀ / ω₀))).fun_sub
      (((hasDerivAt_const τ (1 : ℝ)).fun_sub (hcos τ)).const_mul
        ((e₀ + B₀ * v₂₀) / ω₀ ^ 2))).hasDerivWithinAt.congr_deriv
      (by dsimp only [v₁]; field_simp; ring)
  have hv₁_d : ∀ τ, HasDerivWithinAt v₁ (-e τ - B₀ * v₂ τ - 0 * v₁ τ) univ τ := fun τ ↦ by
    refine (((hcos τ).const_mul v₁₀).fun_sub
      ((hsin τ).const_mul ((e₀ + B₀ * v₂₀) / ω₀))).hasDerivWithinAt.congr_deriv ?_
    calc _ = -(e₀ + B₀ * v₂₀) - ω₀ ^ 2 * (e τ - e₀) := by dsimp only [e]; field_simp; ring
      _ = -(e₀ + B₀ * v₂₀) - (1 + B₀ ^ 2) * (e τ - e₀) := by rw [hωsq]
      _ = -e τ - B₀ * v₂ τ - 0 * v₁ τ := by dsimp only [v₂]; ring
  have hv₂_d : ∀ τ, HasDerivWithinAt v₂ (B₀ * v₁ τ - 0 * v₂ τ) univ τ := fun τ ↦
    (((hasDerivAt_const τ v₂₀).fun_add (((he_d τ).hasDerivAt univ_mem).fun_sub
      (hasDerivAt_const τ e₀) |>.const_mul B₀)).hasDerivWithinAt).congr_deriv (by ring)
  exact (eq_uhCharState_of_hasDerivWithinAt (B₀ := B₀) (ν := 0) (v₁₀ := v₁₀) (v₂₀ := v₂₀)
    (e₀ := e₀) ordConnected_univ (mem_univ 0) (by simp [v₁]) (by simp [v₂, e]) (by simp [e])
    (fun τ _ ↦ hv₁_d τ) (fun τ _ ↦ hv₂_d τ) (fun τ _ ↦ he_d τ) (mem_univ θ)).symm

/-- Exact trigonometric closed form for `uhQ` at zero damping (`ν = 0`). -/
theorem uhQ_nu_zero_eq (B₀ q₁₀ q₂₀ s₀ θ : ℝ) :
    let ω₀ := Real.sqrt (1 + B₀ ^ 2)
    uhQ B₀ 0 q₁₀ q₂₀ s₀ θ =
      1 + (q₁₀ / ω₀) * Real.sin (ω₀ * θ) -
        ((s₀ + B₀ * q₂₀) / ω₀ ^ 2) * (1 - Real.cos (ω₀ * θ)) := by
  dsimp only; rw [uhQ_eq_one_add_charState_sub, uhCharState_nu_zero_eq]; ring

/-- Exact `uhPeriod B₀`-periodicity of `uhCharState` at zero damping (`ν = 0`). -/
theorem uhCharState_add_uhPeriod (B₀ v₁₀ v₂₀ e₀ θ : ℝ) :
    uhCharState B₀ 0 v₁₀ v₂₀ e₀ (θ + uhPeriod B₀) = uhCharState B₀ 0 v₁₀ v₂₀ e₀ θ := by
  rw [uhCharState_nu_zero_eq, uhCharState_nu_zero_eq]
  have hω : Real.sqrt (1 + B₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hper : Real.sqrt (1 + B₀ ^ 2) * (θ + uhPeriod B₀) =
      Real.sqrt (1 + B₀ ^ 2) * θ + 2 * Real.pi := by rw [mul_add, uhPeriod_def]; field_simp
  rw [hper, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Exact `uhPeriod B₀`-periodicity of `uhQ` at zero damping (`ν = 0`). -/
theorem uhQ_add_uhPeriod (B₀ q₁₀ q₂₀ s₀ θ : ℝ) :
    uhQ B₀ 0 q₁₀ q₂₀ s₀ (θ + uhPeriod B₀) = uhQ B₀ 0 q₁₀ q₂₀ s₀ θ := by
  rw [uhQ_eq_one_add_charState_sub, uhCharState_add_uhPeriod, ← uhQ_eq_one_add_charState_sub]

/-- Exact `uhPeriod B₀`-periodicity of `uhCharMap` at zero damping (`ν = 0`). -/
theorem uhCharMap_add_uhPeriod (B₀ : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    uhCharMap B₀ 0 V₁₀ V₂₀ E₀ (θ + uhPeriod B₀) ρ₀ = uhCharMap B₀ 0 V₁₀ V₂₀ E₀ θ ρ₀ := by
  rw [uhCharMap_def, uhCharMap_def, uhCharState_add_uhPeriod]

/-- Exact `uhPeriod B₀`-periodicity of `uhCharInv` at zero damping (`ν = 0`). -/
theorem uhCharInv_add_uhPeriod (B₀ : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    uhCharInv B₀ 0 V₁₀ V₂₀ E₀ (θ + uhPeriod B₀) ρ = uhCharInv B₀ 0 V₁₀ V₂₀ E₀ θ ρ := by
  rw [uhCharInv_def, uhCharInv_def, funext (uhCharMap_add_uhPeriod B₀ V₁₀ V₂₀ E₀ θ)]

/-- Exact `uhPeriod B₀`-periodicity of `(uhEulerV₁, uhEulerV₂, uhEulerE)` at zero damping. -/
theorem uhEuler_add_uhPeriod (B₀ : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    uhEulerV₁ B₀ 0 V₁₀ V₂₀ E₀ (θ + uhPeriod B₀) ρ = uhEulerV₁ B₀ 0 V₁₀ V₂₀ E₀ θ ρ ∧
      uhEulerV₂ B₀ 0 V₁₀ V₂₀ E₀ (θ + uhPeriod B₀) ρ = uhEulerV₂ B₀ 0 V₁₀ V₂₀ E₀ θ ρ ∧
      uhEulerE B₀ 0 V₁₀ V₂₀ E₀ (θ + uhPeriod B₀) ρ = uhEulerE B₀ 0 V₁₀ V₂₀ E₀ θ ρ := by
  simp only [uhEulerV₁_def, uhEulerV₂_def, uhEulerE_def,
    uhCharInv_add_uhPeriod, uhCharState_add_uhPeriod, and_self]

/-- Left-hand side `q₁₀² + 2 s₀ + 2 B₀ q₂₀ - B₀² - 1` of the undamped criterion `\eqref{crit2}`. -/
def uhUndampedCrit (B₀ q₁₀ q₂₀ s₀ : ℝ) : ℝ :=
  q₁₀ ^ 2 + 2 * s₀ + 2 * B₀ * q₂₀ - B₀ ^ 2 - 1

/-- Definitional expansion of `uhUndampedCrit`. -/
theorem uhUndampedCrit_def (B₀ q₁₀ q₂₀ s₀ : ℝ) :
    uhUndampedCrit B₀ q₁₀ q₂₀ s₀ = q₁₀ ^ 2 + 2 * s₀ + 2 * B₀ * q₂₀ - B₀ ^ 2 - 1 := by rfl

@[simp, grind =]
theorem uhUndampedCrit_apply (B₀ q₁₀ q₂₀ s₀ : ℝ) :
    uhUndampedCrit B₀ q₁₀ q₂₀ s₀ = q₁₀ ^ 2 + 2 * s₀ + 2 * B₀ * q₂₀ - B₀ ^ 2 - 1 := by rfl

private lemma uhQ_nu_zero_trig_form (B₀ q₁₀ q₂₀ s₀ θ : ℝ) :
    let ω₀ := Real.sqrt (1 + B₀ ^ 2); let A := (s₀ + B₀ * q₂₀) / ω₀ ^ 2; let B := q₁₀ / ω₀
    uhQ B₀ 0 q₁₀ q₂₀ s₀ θ = (1 - A) + A * Real.cos (ω₀ * θ) + B * Real.sin (ω₀ * θ) ∧
      (1 - A) ^ 2 - (A ^ 2 + B ^ 2) = -uhUndampedCrit B₀ q₁₀ q₂₀ s₀ / ω₀ ^ 2 := by
  dsimp only
  have hωsq : Real.sqrt (1 + B₀ ^ 2) ^ 2 = 1 + B₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hωne : Real.sqrt (1 + B₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨by rw [uhQ_nu_zero_eq]; ring, ?_⟩
  rw [uhUndampedCrit_def]; field_simp; rw [hωsq]; ring

/-- Whenever the undamped criterion `\eqref{crit2}` fails (`0 ≤ uhUndampedCrit`), `uhQ` vanishes at
some interior time `θ ∈ (0, uhPeriod B₀)`. -/
theorem exists_uhQ_nu_zero_eq_zero_mem_Ioo {B₀ q₁₀ q₂₀ s₀ : ℝ}
    (hcrit : 0 ≤ uhUndampedCrit B₀ q₁₀ q₂₀ s₀) :
    ∃ θ ∈ Ioo 0 (uhPeriod B₀), uhQ B₀ 0 q₁₀ q₂₀ s₀ θ = 0 := by
  let ω₀ := Real.sqrt (1 + B₀ ^ 2); let A := (s₀ + B₀ * q₂₀) / ω₀ ^ 2
  let B := q₁₀ / ω₀; let C := 1 - A
  have hωpos : 0 < ω₀ := Real.sqrt_pos.mpr (by positivity)
  have hid := fun θ ↦ uhQ_nu_zero_trig_form B₀ q₁₀ q₂₀ s₀ θ
  have hdiff : C ^ 2 - (A ^ 2 + B ^ 2) ≤ 0 := by
    rw [(hid 0).2]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcrit) (sq_nonneg _)
  have hR2_pos : 0 < A ^ 2 + B ^ 2 := by
    by_contra hle
    have h0 : A ^ 2 + B ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    linarith [hdiff, show C ^ 2 - (A ^ 2 + B ^ 2) = 1 by simp [C, hA0, hB0]]
  let R := Real.sqrt (A ^ 2 + B ^ 2); have hRpos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hRsq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hR2_pos.le
  let u := -A / R; let v := -B / R
  have huv : u ^ 2 + v ^ 2 = 1 := by dsimp only [u, v]; field_simp; rw [← hRsq]
  have hu_le : -1 ≤ u ∧ u ≤ 1 := by
    rw [← abs_le, ← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg v]
  obtain ⟨φ, hφ0, hφ2π, hcosφ, hsinφ⟩ :
      ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ 2 * Real.pi ∧ Real.cos φ = u ∧ Real.sin φ = v := by
    by_cases hv : 0 ≤ v
    · exact ⟨Real.arccos u, Real.arccos_nonneg u,
        (Real.arccos_le_pi u).trans (by linarith [Real.pi_pos]),
        Real.cos_arccos hu_le.1 hu_le.2,
        by rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq hv]⟩
    · exact ⟨2 * Real.pi - Real.arccos u, by linarith [Real.arccos_le_pi u, Real.pi_pos],
        by linarith [Real.arccos_nonneg u],
        by rw [Real.cos_two_pi_sub, Real.cos_arccos hu_le.1 hu_le.2],
        by rw [Real.sin_two_pi_sub, Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith,
          Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hv), neg_neg]⟩
  let θm := φ / ω₀
  have hθmP : θm ≤ uhPeriod B₀ := by
    rw [uhPeriod_def]; exact div_le_div_of_nonneg_right hφ2π hωpos.le
  have hQ_θm : uhQ B₀ 0 q₁₀ q₂₀ s₀ θm ≤ 0 := by
    rw [(hid θm).1, mul_div_cancel₀ φ hωpos.ne', hcosφ, hsinφ]
    have hval : C + A * u + B * v = C - R := by
      dsimp only [u, v]; field_simp
      rw [show C * R + -A ^ 2 + -B ^ 2 = C * R - (A ^ 2 + B ^ 2) by ring, ← hRsq]; ring
    rw [hval]; have hCR : C ^ 2 ≤ R ^ 2 := by linarith [hdiff, hRsq]
    nlinarith
  have hQ0 : uhQ B₀ 0 q₁₀ q₂₀ s₀ 0 = 1 := uhQ_zero B₀ 0 q₁₀ q₂₀ s₀
  have hQP : uhQ B₀ 0 q₁₀ q₂₀ s₀ (uhPeriod B₀) = 1 := by
    simpa [zero_add] using uhQ_add_uhPeriod B₀ q₁₀ q₂₀ s₀ 0
  have hθm_lt : θm < uhPeriod B₀ := lt_of_le_of_ne hθmP fun h ↦ by rw [h, hQP] at hQ_θm; linarith
  obtain ⟨θ, hθmem, hθ0⟩ := intermediate_value_Icc' (div_nonneg hφ0 hωpos.le)
    (continuous_uhQ_time B₀ 0 q₁₀ q₂₀ s₀).continuousOn ⟨hQ_θm, by linarith [hQ0]⟩
  exact ⟨θ, ⟨lt_of_le_of_ne hθmem.1 fun h ↦ by rw [← h, hQ0] at hθ0; linarith,
    hθmem.2.trans_lt hθm_lt⟩, hθ0⟩

/-- Exact equivalence between global positivity of `uhQ` at zero damping (`ν = 0`) and strict
negativity of `uhUndampedCrit` (`\eqref{crit2}`). -/
theorem forall_uhQ_nu_zero_pos_iff (B₀ q₁₀ q₂₀ s₀ : ℝ) :
    (∀ θ, 0 < uhQ B₀ 0 q₁₀ q₂₀ s₀ θ) ↔ uhUndampedCrit B₀ q₁₀ q₂₀ s₀ < 0 := by
  constructor
  · intro hpos; by_contra hle
    obtain ⟨θ, _, hθ⟩ := exists_uhQ_nu_zero_eq_zero_mem_Ioo (not_lt.mp hle)
    exact (hpos θ).ne' hθ
  · intro hcrit θ
    let ω₀ := Real.sqrt (1 + B₀ ^ 2); let A := (s₀ + B₀ * q₂₀) / ω₀ ^ 2
    let B := q₁₀ / ω₀; let C := 1 - A
    have hωsq : ω₀ ^ 2 = 1 + B₀ ^ 2 := Real.sq_sqrt (by positivity)
    have hC_pos : 0 < C := by
      have ha : 2 * (s₀ + B₀ * q₂₀) < 1 + B₀ ^ 2 := by
        rw [uhUndampedCrit_def] at hcrit; nlinarith [sq_nonneg q₁₀]
      dsimp only [C, A]; rw [sub_pos, div_lt_one (by positivity), hωsq]; linarith [sq_nonneg B₀]
    have hid := uhQ_nu_zero_trig_form B₀ q₁₀ q₂₀ s₀ θ
    have hC2 : A ^ 2 + B ^ 2 < C ^ 2 := by
      have hpos : 0 < -uhUndampedCrit B₀ q₁₀ q₂₀ s₀ / ω₀ ^ 2 :=
        div_pos (neg_pos.mpr hcrit) (by positivity)
      linarith [hid.2]
    have hcs : (A * Real.cos (ω₀ * θ) + B * Real.sin (ω₀ * θ)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      have hsq : (A * Real.cos (ω₀ * θ) + B * Real.sin (ω₀ * θ)) ^ 2 +
          (A * Real.sin (ω₀ * θ) - B * Real.cos (ω₀ * θ)) ^ 2 = A ^ 2 + B ^ 2 := by
        calc _ = (A ^ 2 + B ^ 2) * (Real.cos (ω₀ * θ) ^ 2 + Real.sin (ω₀ * θ) ^ 2) := by ring
          _ = A ^ 2 + B ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      linarith [sq_nonneg (A * Real.sin (ω₀ * θ) - B * Real.cos (ω₀ * θ))]
    rw [hid.1]; nlinarith

/-- Necessity of `\eqref{crit2}` (`uhUndampedCrit < 0`) for any `C¹` undamped solution on
`[0, uhPeriod B₀]`. -/
theorem uhUndampedCrit_lt_zero_of_isUpperHybridSolOn_Icc_uhPeriod {B₀ : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ 0 (Icc 0 (uhPeriod B₀)) V₁₀ V₂₀ E₀ V₁ V₂ E) (ρ₀ : ℝ) :
    uhUndampedCrit B₀ (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) < 0 := by
  by_contra hle
  obtain ⟨θ, hθ, hQ0⟩ := exists_uhQ_nu_zero_eq_zero_mem_Ioo (not_lt.mp hle)
  exact (hsol.uhQ_pos (convex_Icc 0 (uhPeriod B₀)).ordConnected
    (left_mem_Icc.mpr (uhPeriod_pos B₀).le) ⟨hθ.1.le, hθ.2.le⟩ ρ₀).ne' hQ0

/-- Necessity of `\eqref{crit2}` for any global forward-in-time `C¹` undamped solution on
`[0, ∞)`. -/
theorem uhUndampedCrit_lt_zero_of_isUpperHybridSol {B₀ : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSol B₀ 0 V₁₀ V₂₀ E₀ V₁ V₂ E) (ρ₀ : ℝ) :
    uhUndampedCrit B₀ (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) < 0 :=
  uhUndampedCrit_lt_zero_of_isUpperHybridSolOn_Icc_uhPeriod
    (((isUpperHybridSol_iff _ _ _ _ _ _ _ _).1 hsol).mono
      (uniqueDiffOn_Icc (uhPeriod_pos B₀)) Icc_subset_Ici_self) ρ₀

/-- Necessity of `\eqref{crit2}` for any periodic `C¹` undamped solution (``). -/
theorem uhUndampedCrit_lt_zero_of_isPeriodicUpperHybridSol {B₀ : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicUpperHybridSol B₀ V₁₀ V₂₀ E₀ V₁ V₂ E) (ρ₀ : ℝ) :
    uhUndampedCrit B₀ (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) < 0 :=
  uhUndampedCrit_lt_zero_of_isUpperHybridSol hsol.isUpperHybridSol ρ₀

/-- Finite-time nonexistence of `C¹` undamped solutions on `[0, uhPeriod B₀]` when
`uhUndampedCrit ≥ 0` at some point `ρ₀`. -/
theorem not_isUpperHybridSolOn_Icc_uhPeriod_of_crit_nonneg {B₀ : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    (hcrit : ∃ ρ₀, 0 ≤ uhUndampedCrit B₀ (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀))
    (V₁ V₂ E : ℝ → ℝ → ℝ) :
    ¬ IsUpperHybridSolOn B₀ 0 (Icc 0 (uhPeriod B₀)) V₁₀ V₂₀ E₀ V₁ V₂ E := fun hsol ↦ by
  obtain ⟨ρ₀, hρ₀⟩ := hcrit
  exact (not_lt_of_ge hρ₀) (uhUndampedCrit_lt_zero_of_isUpperHybridSolOn_Icc_uhPeriod hsol ρ₀)

/-- Repaired sufficiency of Theorem 1 (``) assuming surjectivity of `uhCharMap`. -/
theorem isPeriodicUpperHybridSol_uhEuler_of_surj {B₀ : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hcrit : ∀ ρ₀, uhUndampedCrit B₀ (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) < 0)
    (hsurj : ∀ θ, Function.Surjective (uhCharMap B₀ 0 V₁₀ V₂₀ E₀ θ)) :
    IsPeriodicUpperHybridSol B₀ V₁₀ V₂₀ E₀
      (uhEulerV₁ B₀ 0 V₁₀ V₂₀ E₀) (uhEulerV₂ B₀ 0 V₁₀ V₂₀ E₀) (uhEulerE B₀ 0 V₁₀ V₂₀ E₀) := by
  rw [isPeriodicUpperHybridSol_iff]
  refine ⟨isUpperHybridSolOn_uhEuler uniqueDiffOn_univ hn hV₁₀ hV₂₀ hE₀
    (fun θ _ ρ₀ ↦ (forall_uhQ_nu_zero_pos_iff B₀ _ _ _).2 (hcrit ρ₀) θ)
    (fun θ _ ↦ hsurj θ), uhEuler_add_uhPeriod B₀ V₁₀ V₂₀ E₀⟩

/-- Repaired sufficiency of Theorem 1 (``) for globally bounded `C^n` (`1 ≤ n`)
initial data satisfying `\eqref{crit2}` everywhere. -/
theorem isPeriodicUpperHybridSol_uhEuler_of_bdd {B₀ : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hbdd : ∃ C : ℝ, ∀ ρ, |V₁₀ ρ| ≤ C ∧ |V₂₀ ρ| ≤ C ∧ |E₀ ρ| ≤ C)
    (hcrit : ∀ ρ₀, uhUndampedCrit B₀ (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) < 0) :
    IsPeriodicUpperHybridSol B₀ V₁₀ V₂₀ E₀
      (uhEulerV₁ B₀ 0 V₁₀ V₂₀ E₀) (uhEulerV₂ B₀ 0 V₁₀ V₂₀ E₀) (uhEulerE B₀ 0 V₁₀ V₂₀ E₀) :=
  isPeriodicUpperHybridSol_uhEuler_of_surj hn hV₁₀ hV₂₀ hE₀ hcrit
    (surjective_uhCharMap_of_bdd B₀ 0 hV₁₀.continuous hV₂₀.continuous hE₀.continuous hbdd)

/-- Conservation of characteristic energy `uhEnergy` along every characteristic of a periodic
undamped upper hybrid solution. -/
theorem uhEnergy_const_of_isPeriodicUpperHybridSol {B₀ : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicUpperHybridSol B₀ V₁₀ V₂₀ E₀ V₁ V₂ E) (θ ρ₀ : ℝ) :
    let ρL := uhCharMap B₀ 0 V₁₀ V₂₀ E₀ θ ρ₀
    uhEnergy (V₁ θ ρL) (V₂ θ ρL) (E θ ρL) = uhEnergy (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) := by
  dsimp only
  have hsol' := ((isPeriodicUpperHybridSol_iff _ _ _ _ _ _ _).1 hsol).1
  have hev := hsol'.eval_uhCharMap ordConnected_univ (mem_univ 0) (mem_univ θ) ρ₀
  have h1 := congrArg Prod.fst hev; have h2 := congrArg (fun p ↦ p.2.1) hev
  have h3 := congrArg (fun p ↦ p.2.2) hev; dsimp only at h1 h2 h3; rw [h1, h2, h3]
  have hcon := uhEnergy_const_of_nu_zero (B₀ := B₀) ordConnected_univ (mem_univ 0) (mem_univ θ)
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ 0 (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).1.hasDerivWithinAt)
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ 0 (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).2.1.hasDerivWithinAt)
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ 0 (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).2.2.hasDerivWithinAt)
  simpa only [uhCharState_zero] using hcon

end UndampedTheory

/-! ### 2. Blow-Up Time `\eqref{Tc}`, Theorem 3 (``), and Gradient Blow-Up -/

section BlowupCriterion

/-- Blow-up time `T_c` (`\eqref{Tc}`): infimum of positive times `θ > 0` where `uhQ` vanishes
for some initial position `ρ₀ ∈ ℝ` (`0` when no positive root exists). -/
noncomputable def uhBlowupTime (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) : ℝ :=
  sInf {θ : ℝ | 0 < θ ∧ ∃ ρ₀ : ℝ,
    uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ = 0}

/-- Definitional expansion of `uhBlowupTime`. -/
theorem uhBlowupTime_def (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) :
    uhBlowupTime B₀ ν V₁₀ V₂₀ E₀ =
      sInf {θ : ℝ | 0 < θ ∧ ∃ ρ₀ : ℝ,
        uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ = 0} := by rfl

/-- Nonnegativity of `uhBlowupTime`. -/
theorem uhBlowupTime_nonneg (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) :
    0 ≤ uhBlowupTime B₀ ν V₁₀ V₂₀ E₀ := by
  rw [uhBlowupTime_def]
  by_cases hne : ({θ : ℝ | 0 < θ ∧ ∃ ρ₀ : ℝ,
      uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ = 0}).Nonempty
  · exact le_csInf hne fun _ h ↦ h.1.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma uhQ_pos_on_Icc_of_ne_zero {B₀ ν q₁₀ q₂₀ s₀ T : ℝ}
    (hQ : ∀ θ ∈ Ioc 0 T, uhQ B₀ ν q₁₀ q₂₀ s₀ θ ≠ 0) :
    ∀ θ ∈ Icc 0 T, 0 < uhQ B₀ ν q₁₀ q₂₀ s₀ θ := by
  intro θ hθ
  have hne : ∀ τ ∈ Icc 0 θ, uhQ B₀ ν q₁₀ q₂₀ s₀ τ ≠ 0 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · rw [uhQ_zero]; exact one_ne_zero
    · exact hQ τ ⟨hpos, hτ.2.trans hθ.2⟩
  by_contra hle
  have hlt : uhQ B₀ ν q₁₀ q₂₀ s₀ θ < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne θ ⟨hθ.1, le_rfl⟩)
  have h0 : uhQ B₀ ν q₁₀ q₂₀ s₀ 0 = 1 := uhQ_zero B₀ ν q₁₀ q₂₀ s₀
  obtain ⟨τ, hτmem, hτ0⟩ := intermediate_value_Icc' hθ.1
    (continuous_uhQ_time B₀ ν q₁₀ q₂₀ s₀).continuousOn ⟨hlt.le, by linarith⟩
  exact hne τ hτmem hτ0

/-- Strict positivity of `uhQ` for all `0 ≤ θ < uhBlowupTime B₀ ν V₁₀ V₂₀ E₀` and all `ρ₀`. -/
theorem uhQ_pos_of_lt_uhBlowupTime {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθT : θ < uhBlowupTime B₀ ν V₁₀ V₂₀ E₀) (ρ₀ : ℝ) :
    0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ := by
  refine uhQ_pos_on_Icc_of_ne_zero (fun τ hτ hQ0 ↦ ?_) θ ⟨hθ0, le_rfl⟩
  have hle : uhBlowupTime B₀ ν V₁₀ V₂₀ E₀ ≤ τ := by
    rw [uhBlowupTime_def]; exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hτ.1, ρ₀, hQ0⟩
  linarith [hτ.2, hθT, hle]

/-- If the initial spatial derivatives `(V₁₀', V₂₀', E₀')` are uniformly bounded and `uhQ` has a
positive root, then `0 < uhBlowupTime B₀ ν V₁₀ V₂₀ E₀`. -/
theorem uhBlowupTime_pos_of_bddDeriv {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ ρ₀,
      |deriv V₁₀ ρ₀| ≤ M ∧ |deriv V₂₀ ρ₀| ≤ M ∧ |deriv E₀ ρ₀| ≤ M)
    (hroot : ∃ θ > 0, ∃ ρ₀ : ℝ,
      uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ = 0) :
    0 < uhBlowupTime B₀ ν V₁₀ V₂₀ E₀ := by
  obtain ⟨M, hM⟩ := hbdd; let M' := max M 0
  have hM' : ∀ ρ₀, |deriv V₁₀ ρ₀| ≤ M' ∧ |deriv V₂₀ ρ₀| ≤ M' ∧ |deriv E₀ ρ₀| ≤ M' := fun ρ₀ ↦
    ⟨(hM ρ₀).1.trans (le_max_left _ _), (hM ρ₀).2.1.trans (le_max_left _ _),
      (hM ρ₀).2.2.trans (le_max_left _ _)⟩
  let K := Real.sqrt (3 * M' ^ 2 * Real.exp (2 * |ν|))
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = 3 * M' ^ 2 * Real.exp (2 * |ν|) := Real.sq_sqrt (by positivity)
  let δ := min 1 (1 / (K + 1))
  have hδpos : 0 < δ := lt_min one_pos (div_pos one_pos (by linarith))
  have hδle : ∀ θ : ℝ, 0 < θ → (∃ ρ₀ : ℝ,
      uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ = 0) → δ ≤ θ := by
    intro θ hθ ⟨ρ₀, hQ0⟩; by_contra hlt; have hθlt : θ < δ := not_le.mp hlt
    let q₁₀ := deriv V₁₀ ρ₀; let q₂₀ := deriv V₂₀ ρ₀; let s₀ := deriv E₀ ρ₀
    have hp1_bd : ∀ s ∈ Icc 0 θ, ‖uhP₁ B₀ ν q₁₀ q₂₀ s₀ s‖ ≤ K := fun s hs ↦ by
      have hen := uhEnergy_le_exp (B₀ := B₀) (ν := ν) ordConnected_univ (mem_univ 0) (mem_univ s)
        (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν q₁₀ q₂₀ s₀ τ).1.hasDerivWithinAt)
        (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν q₁₀ q₂₀ s₀ τ).2.1.hasDerivWithinAt)
        (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν q₁₀ q₂₀ s₀ τ).2.2.hasDerivWithinAt)
      simp only [uhCharState_zero, sub_zero, abs_of_nonneg hs.1] at hen
      have hp1 : uhP₁ B₀ ν q₁₀ q₂₀ s₀ s = (uhCharState B₀ ν q₁₀ q₂₀ s₀ s).1 :=
        congrArg Prod.fst (uhP_eq_uhCharState B₀ ν q₁₀ q₂₀ s₀ s)
      have h1 : uhP₁ B₀ ν q₁₀ q₂₀ s₀ s ^ 2 ≤
          uhEnergy (uhCharState B₀ ν q₁₀ q₂₀ s₀ s).1
            (uhCharState B₀ ν q₁₀ q₂₀ s₀ s).2.1 (uhCharState B₀ ν q₁₀ q₂₀ s₀ s).2.2 := by
        rw [uhEnergy_def, hp1]; linarith [sq_nonneg (uhCharState B₀ ν q₁₀ q₂₀ s₀ s).2.1,
          sq_nonneg (uhCharState B₀ ν q₁₀ q₂₀ s₀ s).2.2]
      have hE0 : uhEnergy q₁₀ q₂₀ s₀ ≤ 3 * M' ^ 2 := by
        obtain ⟨a, b, c⟩ := hM' ρ₀; rw [uhEnergy_def]
        have ha : q₁₀ ^ 2 ≤ M' ^ 2 := by rw [← sq_abs q₁₀]; gcongr
        have hb : q₂₀ ^ 2 ≤ M' ^ 2 := by rw [← sq_abs q₂₀]; gcongr
        have hc : s₀ ^ 2 ≤ M' ^ 2 := by rw [← sq_abs s₀]; gcongr
        linarith
      have hexp : Real.exp (2 * |ν| * s) ≤ Real.exp (2 * |ν|) := Real.exp_le_exp.mpr
        (mul_le_of_le_one_right (by positivity) (hs.2.trans (hθlt.le.trans (min_le_left _ _))))
      have hsq : uhP₁ B₀ ν q₁₀ q₂₀ s₀ s ^ 2 ≤ K ^ 2 :=
        (h1.trans hen).trans ((mul_le_mul hE0 hexp (Real.exp_pos _).le (by positivity)).trans_eq
          hKsq.symm)
      rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hK0, sq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hmvt := (convex_Icc 0 θ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hasDerivAt_uhY_components B₀ ν q₁₀ q₂₀ s₀ s).1.hasDerivWithinAt)
      hp1_bd ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩
    rw [uhQ_zero, hQ0, sub_zero, zero_sub, norm_neg, Real.norm_of_nonneg hθ.le, norm_one] at hmvt
    have hKθ : K * θ ≤ K * (1 / (K + 1)) :=
      mul_le_mul_of_nonneg_left (hθlt.le.trans (min_le_right _ _)) hK0
    linarith [show K * (1 / (K + 1)) < 1 by rw [mul_one_div, div_lt_one (by linarith)]; linarith]
  obtain ⟨θ₀, hθ₀pos, ρ₀, hQ₀⟩ := hroot; rw [uhBlowupTime_def]
  exact hδpos.trans_le (le_csInf ⟨θ₀, hθ₀pos, ρ₀, hQ₀⟩ fun θ ⟨hθpos, hρ⟩ ↦ hδle θ hθpos hρ)

/-- Necessity of `0 < uhQ` on `[0, ∞)` for any global forward-in-time `C¹` upper hybrid solution
(``). -/
theorem uhQ_pos_of_isUpperHybridSol {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {V₁ V₂ E : ℝ → ℝ → ℝ} (hsol : IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E)
    {θ : ℝ} (hθ : 0 ≤ θ) (ρ₀ : ℝ) :
    0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ :=
  ((isUpperHybridSol_iff _ _ _ _ _ _ _ _).1 hsol).uhQ_pos
    (convex_Ici 0).ordConnected (mem_Ici.mpr le_rfl) hθ ρ₀

/-- Necessity of nonvanishing `uhQ ≠ 0` on `(0, ∞)` for any global forward-in-time `C¹` upper
hybrid solution (``). -/
theorem uhQ_ne_zero_of_isUpperHybridSol {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {V₁ V₂ E : ℝ → ℝ → ℝ} (hsol : IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E)
    {θ : ℝ} (hθ : 0 < θ) (ρ₀ : ℝ) :
    uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ ≠ 0 :=
  (uhQ_pos_of_isUpperHybridSol hsol hθ.le ρ₀).ne'

/-- Repaired sufficiency of Theorem 3 (``) assuming surjectivity of `uhCharMap`. -/
theorem isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_surj {B₀ ν : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hQ : ∀ θ > 0, ∀ ρ₀, uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ ≠ 0)
    (hsurj : ∀ θ ≥ 0, Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) :
    IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀
      (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀) (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀) (uhEulerE B₀ ν V₁₀ V₂₀ E₀) :=
  (isUpperHybridSol_iff _ _ _ _ _ _ _ _).2 <|
    isUpperHybridSolOn_uhEuler (uniqueDiffOn_Ici 0) hn hV₁₀ hV₂₀ hE₀
      (fun θ hθ ρ₀ ↦ uhQ_pos_on_Icc_of_ne_zero (fun τ hτ ↦ hQ τ hτ.1 ρ₀) θ ⟨hθ, le_rfl⟩) hsurj

/-- Repaired sufficiency of Theorem 3 (``) for bounded `C^n` (`1 ≤ n`) initial data. -/
theorem isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_bdd {B₀ ν : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hbdd : ∃ C : ℝ, ∀ ρ, |V₁₀ ρ| ≤ C ∧ |V₂₀ ρ| ≤ C ∧ |E₀ ρ| ≤ C)
    (hQ : ∀ θ > 0, ∀ ρ₀, uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ ≠ 0) :
    IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀
      (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀) (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀) (uhEulerE B₀ ν V₁₀ V₂₀ E₀) :=
  isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_surj hn hV₁₀ hV₂₀ hE₀ hQ fun θ _ ↦
    surjective_uhCharMap_of_bdd B₀ ν hV₁₀.continuous hV₂₀.continuous hE₀.continuous hbdd θ

/-- Maximal pre-blowup `C¹` solution on `[0, uhBlowupTime)` for bounded `C^n` (`1 ≤ n`) data. -/
theorem isUpperHybridSolOn_Ico_uhBlowupTime_of_bdd {B₀ ν : ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hbdd : ∃ C : ℝ, ∀ ρ, |V₁₀ ρ| ≤ C ∧ |V₂₀ ρ| ≤ C ∧ |E₀ ρ| ≤ C) :
    IsUpperHybridSolOn B₀ ν (Ico 0 (uhBlowupTime B₀ ν V₁₀ V₂₀ E₀)) V₁₀ V₂₀ E₀
      (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀) (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀) (uhEulerE B₀ ν V₁₀ V₂₀ E₀) :=
  isUpperHybridSolOn_uhEuler_of_bdd (uniqueDiffOn_Ico 0 _) hn hV₁₀ hV₂₀ hE₀ hbdd
    fun _ hθ ρ₀ ↦ uhQ_pos_of_lt_uhBlowupTime hθ.1 hθ.2 ρ₀

/-- Nonexistence of any `C¹` solution on `[0, T]` (`0 < T`) when `uhQ` vanishes at some
`θ ∈ (0, T]` and `ρ₀ ∈ ℝ`. -/
theorem not_isUpperHybridSolOn_Icc_of_uhQ_eq_zero {B₀ ν T : ℝ} (hT : 0 < T)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {θ ρ₀ : ℝ} (hθ : θ ∈ Ioc 0 T)
    (hQ : uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ = 0)
    (V₁ V₂ E : ℝ → ℝ → ℝ) :
    ¬ IsUpperHybridSolOn B₀ ν (Icc 0 T) V₁₀ V₂₀ E₀ V₁ V₂ E := fun hsol ↦
  (hsol.uhQ_pos (convex_Icc 0 T).ordConnected (left_mem_Icc.mpr hT.le)
    ⟨hθ.1.le, hθ.2⟩ ρ₀).ne' hQ

/-- Nonexistence of any `C¹` solution on `[0, T]` (`0 < T`) beyond a genuine finite blow-up time
`uhBlowupTime < T`. -/
theorem not_isUpperHybridSolOn_Icc_of_uhBlowupTime_lt {B₀ ν T : ℝ} (hT : 0 < T)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    (hroot : ({θ : ℝ | 0 < θ ∧ ∃ ρ₀ : ℝ,
      uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ = 0}).Nonempty)
    (hTc : uhBlowupTime B₀ ν V₁₀ V₂₀ E₀ < T) (V₁ V₂ E : ℝ → ℝ → ℝ) :
    ¬ IsUpperHybridSolOn B₀ ν (Icc 0 T) V₁₀ V₂₀ E₀ V₁ V₂ E := by
  rw [uhBlowupTime_def] at hTc
  obtain ⟨θ, ⟨hθ0, ρ₀, hQ0⟩, hθT⟩ := exists_lt_of_csInf_lt hroot hTc
  exact not_isUpperHybridSolOn_Icc_of_uhQ_eq_zero hT ⟨hθ0, hθT.le⟩ hQ0 V₁ V₂ E

private lemma tendsto_uhQ_nhdsGT_zero {B₀ ν θstar : ℝ} (hθstar : 0 < θstar)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν (Ico 0 θstar) V₁₀ V₂₀ E₀ V₁ V₂ E)
    {ρ₀ : ℝ} (hQ : uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θstar = 0) :
    Tendsto (uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀)) (𝓝[<] θstar) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by rw [← hQ]; exact (continuous_uhQ_time B₀ ν _ _ _).continuousWithinAt)
    (by filter_upwards [Ioo_mem_nhdsLT hθstar] with θ hθ
        exact hsol.uhQ_pos (convex_Ico 0 θstar).ordConnected (left_mem_Ico.mpr hθstar)
          ⟨hθ.1.le, hθ.2⟩ ρ₀)

/-- **Spatial-derivative blow-up** as `θ → θ*⁻`: if `(V₁, V₂, E)` is a `C¹` solution on `[0, θ*)`
and `uhQ` vanishes at `(θ*, ρ₀)`, then `(∂_ρ V₁)² + (∂_ρ V₂)² + (∂_ρ E)² → +∞` along the
characteristic `ρL(θ, ρ₀)` as `θ ↗ θ*`. -/
theorem tendsto_deriv_sq_sum_atTop_of_uhQ_eq_zero {B₀ ν θstar : ℝ} (hθstar : 0 < θstar)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν (Ico 0 θstar) V₁₀ V₂₀ E₀ V₁ V₂ E)
    {ρ₀ : ℝ} (hQ : uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θstar = 0) :
    Tendsto (fun θ ↦
      let ρL := uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀
      deriv (V₁ θ) ρL ^ 2 + deriv (V₂ θ) ρL ^ 2 + deriv (E θ) ρL ^ 2)
      (𝓝[<] θstar) atTop := by
  let q₁₀ := deriv V₁₀ ρ₀; let q₂₀ := deriv V₂₀ ρ₀; let s₀ := deriv E₀ ρ₀
  let Psq : ℝ → ℝ := fun θ ↦
    uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ ^ 2 + uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ ^ 2 + uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ ^ 2
  have hLpos : 0 < Psq θstar := by
    by_contra hle; have h0 : Psq θstar = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    dsimp only [Psq] at h0
    have hp1 : uhP₁ B₀ ν q₁₀ q₂₀ s₀ θstar = 0 := by
      nlinarith [sq_nonneg (uhP₂ B₀ ν q₁₀ q₂₀ s₀ θstar), sq_nonneg (uhP₃ B₀ ν q₁₀ q₂₀ s₀ θstar)]
    have hp2 : uhP₂ B₀ ν q₁₀ q₂₀ s₀ θstar = 0 := by
      nlinarith [sq_nonneg (uhP₁ B₀ ν q₁₀ q₂₀ s₀ θstar), sq_nonneg (uhP₃ B₀ ν q₁₀ q₂₀ s₀ θstar)]
    have hp3 : uhP₃ B₀ ν q₁₀ q₂₀ s₀ θstar = 0 := by
      nlinarith [sq_nonneg (uhP₁ B₀ ν q₁₀ q₂₀ s₀ θstar), sq_nonneg (uhP₂ B₀ ν q₁₀ q₂₀ s₀ θstar)]
    exact uhY_ne_zero B₀ ν q₁₀ q₂₀ s₀ θstar (by
      ext i j; fin_cases j; rcases i with i | i <;> fin_cases i
      · simpa [← uhQ_def] using hQ
      · simpa [← uhP₁_def] using hp1
      · simpa [← uhP₂_def] using hp2
      · simpa [← uhP₃_def] using hp3)
  have hPcont : Continuous Psq := by
    have hst := continuous_uhCharState_time B₀ ν q₁₀ q₂₀ s₀
    have hpeq : Psq = fun θ ↦ (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).1 ^ 2 +
        (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.1 ^ 2 + (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.2 ^ 2 := by
      ext θ; have h := uhP_eq_uhCharState B₀ ν q₁₀ q₂₀ s₀ θ
      simp only [Psq, ← congrArg Prod.fst h, ← congrArg (fun p ↦ p.2.1) h,
        ← congrArg (fun p ↦ p.2.2) h]
    rw [hpeq]; exact ((hst.fst.pow 2).add (hst.snd.fst.pow 2)).add (hst.snd.snd.pow 2)
  have hQ_gt := tendsto_uhQ_nhdsGT_zero hθstar hsol hQ
  have hQsq_gt : Tendsto (fun θ ↦ uhQ B₀ ν q₁₀ q₂₀ s₀ θ ^ 2) (𝓝[<] θstar) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [← zero_pow two_ne_zero]; exact (hQ_gt.mono_right nhdsWithin_le_nhds).pow 2)
      (by filter_upwards [hQ_gt.eventually_mem self_mem_nhdsWithin] with θ hθ
          exact sq_pos_of_pos hθ)
  refine ((hPcont.continuousWithinAt).pos_mul_atTop hLpos
    (tendsto_inv_nhdsGT_zero.comp hQsq_gt)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hθstar] with θ hθ
  obtain ⟨h1, h2, h3⟩ := hsol.deriv_space_eval_uhCharMap (convex_Ico 0 θstar).ordConnected
    (left_mem_Ico.mpr hθstar) ⟨hθ.1.le, hθ.2⟩ ρ₀
  dsimp only [Psq, Function.comp_apply]; rw [h1, h2, h3]; ring

/-- **Electron-density blow-up** as `θ → θ*⁻`: whenever `deriv E₀ ρ₀ ≠ 1` and `uhQ` vanishes at
`(θ*, ρ₀)`, `|N(θ, ρL(θ, ρ₀))| → +∞` as `θ ↗ θ*`. -/
theorem tendsto_abs_electronDensity_atTop_of_uhQ_eq_zero {B₀ ν θstar : ℝ} (hθstar : 0 < θstar)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν (Ico 0 θstar) V₁₀ V₂₀ E₀ V₁ V₂ E)
    {ρ₀ : ℝ} (hE₀ : deriv E₀ ρ₀ ≠ 1)
    (hQ : uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θstar = 0) :
    Tendsto (fun θ ↦ |electronDensity E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀)|)
      (𝓝[<] θstar) atTop := by
  have hQ_gt := tendsto_uhQ_nhdsGT_zero hθstar hsol hQ
  have hne : 0 < |1 - deriv E₀ ρ₀| := abs_pos.mpr (sub_ne_zero.mpr hE₀.symm)
  refine (Tendsto.pos_mul_atTop hne tendsto_const_nhds
    (tendsto_inv_nhdsGT_zero.comp hQ_gt)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hθstar] with θ hθ
  have hmem : θ ∈ Ico 0 θstar := ⟨hθ.1.le, hθ.2⟩
  have hN := hsol.electronDensity_eval_uhCharMap (convex_Ico 0 θstar).ordConnected
    (left_mem_Ico.mpr hθstar) hmem ρ₀
  have hQpos := hsol.uhQ_pos (convex_Ico 0 θstar).ordConnected
    (left_mem_Ico.mpr hθstar) hmem ρ₀
  rw [hN, abs_div, abs_of_pos hQpos, div_eq_mul_inv]; rfl

/-- **Finite-time spatial-gradient blow-up for Theorem 1 (``, line 215)**: if the
opposite inequality `0 ≤ uhUndampedCrit` holds at some `ρ₀ ∈ ℝ`, then there exists a first
positive root `θ* ∈ (0, uhPeriod B₀)` of `uhQ` along `ρ₀` such that `0 < uhQ` on `[0, θ*)` and
for every `C¹` solution `(V₁, V₂, E)` on `[0, θ*)`, `(∂_ρ V₁)² + (∂_ρ V₂)² + (∂_ρ E)² → +∞`
along `ρL(θ, ρ₀)` as `θ ↗ θ*`. -/
theorem exists_blowup_mem_Ioo_uhPeriod_of_crit_nonneg {B₀ ρ₀ : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    (hcrit : 0 ≤ uhUndampedCrit B₀ (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀)) :
    ∃ θstar ∈ Ioo 0 (uhPeriod B₀),
      uhQ B₀ 0 (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θstar = 0 ∧
      (∀ θ ∈ Ico 0 θstar, 0 < uhQ B₀ 0 (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ) ∧
      ∀ V₁ V₂ E : ℝ → ℝ → ℝ,
        IsUpperHybridSolOn B₀ 0 (Ico 0 θstar) V₁₀ V₂₀ E₀ V₁ V₂ E →
        Tendsto (fun θ ↦
          let ρL := uhCharMap B₀ 0 V₁₀ V₂₀ E₀ θ ρ₀
          deriv (V₁ θ) ρL ^ 2 + deriv (V₂ θ) ρL ^ 2 + deriv (E θ) ρL ^ 2)
          (𝓝[<] θstar) atTop := by
  let Q := uhQ B₀ 0 (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀)
  obtain ⟨θ₁, hθ₁_mem, hQ₁⟩ := exists_uhQ_nu_zero_eq_zero_mem_Ioo hcrit
  let S : Set ℝ := Icc 0 θ₁ ∩ {θ : ℝ | Q θ = 0}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq (continuous_uhQ_time B₀ 0 _ _ _) continuous_const)
  have hS_ne : S.Nonempty := ⟨θ₁, ⟨hθ₁_mem.1.le, le_rfl⟩, hQ₁⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let θstar := sInf S
  have hmem : θstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hθstar_pos : 0 < θstar := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by
    have hQ0 : Q 0 = 1 := uhQ_zero B₀ 0 _ _ _
    have hmem2 : Q θstar = 0 := hmem.2
    rw [h0] at hQ0; linarith
  have hθstar_lt : θstar < uhPeriod B₀ := hmem.1.2.trans_lt hθ₁_mem.2
  refine ⟨θstar, ⟨hθstar_pos, hθstar_lt⟩, hmem.2, fun θ hθ ↦ ?_,
    fun V₁ V₂ E hsol ↦ tendsto_deriv_sq_sum_atTop_of_uhQ_eq_zero hθstar_pos hsol hmem.2⟩
  refine uhQ_pos_on_Icc_of_ne_zero (fun τ hτ hQτ ↦ ?_) θ ⟨hθ.1, le_rfl⟩
  have hle : θstar ≤ τ := csInf_le hS_bdd ⟨⟨hτ.1.le, (hτ.2.trans_lt hθ.2).le.trans hmem.1.2⟩, hQτ⟩
  linarith [hτ.2, hθ.2, hle]

end BlowupCriterion

/-! ### 3. Section 3 Standard Pulse, Joint Non-Vacuity Witnesses & Errata Disproofs -/

section StandardPulseAndErrata

/-- Standard localized laser-pulse electric field profile `\eqref{ddd}`:
`E₀(ρ) = k * ρ * exp (-2 ρ² / ρ_*²)`. -/
noncomputable def uhStandardPulse (k ρstar ρ : ℝ) : ℝ :=
  k * ρ * Real.exp (-(2 * ρ ^ 2 / ρstar ^ 2))

/-- Definitional expansion of `uhStandardPulse`. -/
theorem uhStandardPulse_def (k ρstar ρ : ℝ) :
    uhStandardPulse k ρstar ρ = k * ρ * Real.exp (-(2 * ρ ^ 2 / ρstar ^ 2)) := by rfl

/-- Smoothness (`C^∞`) of `uhStandardPulse` on `ℝ`. -/
theorem contDiff_uhStandardPulse (k ρstar : ℝ) : ContDiff ℝ ⊤ (uhStandardPulse k ρstar) := by
  have heq : uhStandardPulse k ρstar =
      fun ρ : ℝ ↦ k * ρ * Real.exp (-(2 * ρ ^ 2 / ρstar ^ 2)) :=
    funext (uhStandardPulse_def k ρstar)
  rw [heq]; exact (contDiff_const.mul contDiff_id).mul
    ((((contDiff_const.mul (contDiff_id.pow 2)).div_const (ρstar ^ 2)).neg).exp)

private lemma hasDerivAt_uhStandardPulse (k ρstar ρ : ℝ) :
    HasDerivAt (uhStandardPulse k ρstar)
      (k * (1 - 4 * ρ ^ 2 / ρstar ^ 2) * Real.exp (-(2 * ρ ^ 2 / ρstar ^ 2))) ρ := by
  have heq : uhStandardPulse k ρstar =
      fun x : ℝ ↦ k * x * Real.exp (-(2 * x ^ 2 / ρstar ^ 2)) := by rfl
  rw [heq]
  have hpow : HasDerivAt (fun x : ℝ ↦ -(2 * x ^ 2 / ρstar ^ 2)) (-(4 * ρ / ρstar ^ 2)) ρ :=
    (((hasDerivAt_pow 2 ρ).const_mul 2).div_const (ρstar ^ 2)).neg.congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  refine (((hasDerivAt_id ρ).const_mul k).mul hpow.exp).congr_deriv ?_
  simp only [id_eq, mul_one]
  by_cases hρstar : ρstar = 0
  · simp [hρstar]
  · field_simp [hρstar]; ring

/-- Spatial derivative of `uhStandardPulse` at the origin `ρ = 0`. -/
@[simp, grind =]
theorem deriv_uhStandardPulse_zero (k ρstar : ℝ) : deriv (uhStandardPulse k ρstar) 0 = k := by
  rw [(hasDerivAt_uhStandardPulse k ρstar 0).deriv]; simp

/-- Global upper bound `deriv (uhStandardPulse k ρstar) ρ ≤ k` for `0 ≤ k` and `ρstar ≠ 0`. -/
theorem deriv_uhStandardPulse_le {k ρstar : ℝ} (hk : 0 ≤ k) (hρstar : ρstar ≠ 0) (ρ : ℝ) :
    deriv (uhStandardPulse k ρstar) ρ ≤ k := by
  rw [(hasDerivAt_uhStandardPulse k ρstar ρ).deriv]
  let u := 2 * ρ ^ 2 / ρstar ^ 2; have hu : 0 ≤ u := by positivity
  have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hlin : (1 - 4 * ρ ^ 2 / ρstar ^ 2) * Real.exp (-(2 * ρ ^ 2 / ρstar ^ 2)) ≤ 1 := by
    rw [show 1 - 4 * ρ ^ 2 / ρstar ^ 2 = 1 - 2 * u by dsimp only [u]; ring]
    nlinarith [Real.exp_pos (-u)]
  calc k * (1 - 4 * ρ ^ 2 / ρstar ^ 2) * Real.exp (-(2 * ρ ^ 2 / ρstar ^ 2))
      = k * ((1 - 4 * ρ ^ 2 / ρstar ^ 2) * Real.exp (-(2 * ρ ^ 2 / ρstar ^ 2))) := by ring
    _ ≤ k * 1 := mul_le_mul_of_nonneg_left hlin hk
    _ = k := mul_one k

/-- Global uniform amplitude bound for `uhStandardPulse` when `ρstar ≠ 0`. -/
theorem abs_uhStandardPulse_le (k : ℝ) {ρstar : ℝ} (hρstar : ρstar ≠ 0) (ρ : ℝ) :
    |uhStandardPulse k ρstar ρ| ≤ |k| * |ρstar| / Real.sqrt 2 := by
  rw [uhStandardPulse_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  let t := Real.sqrt 2 * |ρ| / |ρstar|
  have htsq : t ^ 2 = 2 * ρ ^ 2 / ρstar ^ 2 := by
    dsimp only [t]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs, sq_abs]
  have htexp : t * Real.exp (-t ^ 2) ≤ 1 := by
    have h1 : t ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h1.trans (Real.add_one_le_exp (t ^ 2))
  have hρ_eq : |ρ| * Real.exp (-(2 * ρ ^ 2 / ρstar ^ 2)) =
      (|ρstar| / Real.sqrt 2) * (t * Real.exp (-t ^ 2)) := by
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hρabs : |ρstar| ≠ 0 := abs_ne_zero.mpr hρstar
    dsimp only [t]; rw [← htsq]; dsimp only [t]; field_simp
  rw [mul_assoc, hρ_eq]
  calc |k| * (|ρstar| / Real.sqrt 2 * (t * Real.exp (-t ^ 2)))
      ≤ |k| * (|ρstar| / Real.sqrt 2 * 1) := by gcongr
    _ = |k| * |ρstar| / Real.sqrt 2 := by ring

/-- **Joint non-vacuity witness for Theorem 1 (``)**: for `B₀ : ℝ`, `ρstar ≠ 0`, and
`0 < k < 1 / 2`, `(0, 0, uhStandardPulse k ρstar)` generates a periodic `C¹` solution. -/
theorem uhStandardPulse_periodic_witness (B₀ : ℝ) {ρstar k : ℝ}
    (hρstar : ρstar ≠ 0) (hk0 : 0 < k) (hk1 : k < 1 / 2) :
    IsPeriodicUpperHybridSol B₀ 0 0 (uhStandardPulse k ρstar)
      (uhEulerV₁ B₀ 0 0 0 (uhStandardPulse k ρstar))
      (uhEulerV₂ B₀ 0 0 0 (uhStandardPulse k ρstar))
      (uhEulerE B₀ 0 0 0 (uhStandardPulse k ρstar)) := by
  refine isPeriodicUpperHybridSol_uhEuler_of_bdd (n := ⊤) le_top contDiff_const contDiff_const
    (contDiff_uhStandardPulse k ρstar) ⟨|k| * |ρstar| / Real.sqrt 2, fun ρ ↦
      ⟨by rw [Pi.zero_apply, abs_zero]; positivity, by rw [Pi.zero_apply, abs_zero]; positivity,
       abs_uhStandardPulse_le k hρstar ρ⟩⟩ fun ρ₀ ↦ ?_
  have hd : deriv (uhStandardPulse k ρstar) ρ₀ ≤ k := deriv_uhStandardPulse_le hk0.le hρstar ρ₀
  rw [uhUndampedCrit_apply]; simp only [Pi.zero_def, deriv_const']; nlinarith [sq_nonneg B₀]

/-- Critical standard-pulse amplitude `k_cr(ν)` (`\eqref{k_kr}`):
`1 / (1 + exp (-ν π / √(4 - ν²)))`. -/
noncomputable def uhCritPulseK (ν : ℝ) : ℝ :=
  1 / (1 + Real.exp (-ν * Real.pi / Real.sqrt (4 - ν ^ 2)))

/-- Definitional expansion of `uhCritPulseK`. -/
theorem uhCritPulseK_def (ν : ℝ) :
    uhCritPulseK ν = 1 / (1 + Real.exp (-ν * Real.pi / Real.sqrt (4 - ν ^ 2))) := by rfl

/-- Strict positivity of `uhCritPulseK` for all `ν : ℝ`. -/
theorem uhCritPulseK_pos (ν : ℝ) : 0 < uhCritPulseK ν := by
  rw [uhCritPulseK_def]
  exact div_pos one_pos (by linarith [Real.exp_pos (-ν * Real.pi / Real.sqrt (4 - ν ^ 2))])

@[simp, grind =]
theorem uhCritPulseK_zero : uhCritPulseK 0 = 1 / 2 := by simp [uhCritPulseK_def]; norm_num

private lemma hasDerivAt_damped_exp_cos_sin (α β : ℝ) (hβ : β ≠ 0) (τ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-α * t) * (Real.cos (β * t) + (α / β) * Real.sin (β * t)))
      (-((α ^ 2 + β ^ 2) / β) * Real.exp (-α * τ) * Real.sin (β * τ)) τ := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (-α * t)) (-α * Real.exp (-α * τ)) τ :=
    (((hasDerivAt_id τ).const_mul (-α)).exp).congr_deriv (by simp only [id_eq]; ring)
  have hsin : HasDerivAt (fun t ↦ Real.sin (β * t)) (β * Real.cos (β * τ)) τ :=
    ((Real.hasDerivAt_sin (β * τ)).comp τ ((hasDerivAt_id τ).const_mul β)).congr_deriv (by ring)
  have hcos : HasDerivAt (fun t ↦ Real.cos (β * t)) (-β * Real.sin (β * τ)) τ :=
    ((Real.hasDerivAt_cos (β * τ)).comp τ ((hasDerivAt_id τ).const_mul β)).congr_deriv (by ring)
  exact (hexp.mul (hcos.fun_add (hsin.const_mul (α / β)))).congr_deriv (by field_simp; ring)

/-- Exact closed form for `uhQ 0 ν 0 0 s₀ θ` in the underdamped regime `0 ≤ ν < 2` at `B₀ = 0`. -/
theorem uhQ_B0_zero_eq {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2) (s₀ θ : ℝ) :
    let α := ν / 2; let β := Real.sqrt (4 - ν ^ 2) / 2
    uhQ 0 ν 0 0 s₀ θ =
      1 - s₀ + s₀ * Real.exp (-α * θ) * (Real.cos (β * θ) + (α / β) * Real.sin (β * θ)) := by
  dsimp only; let α := ν / 2; let β := Real.sqrt (4 - ν ^ 2) / 2
  have h4pos : 0 < 4 - ν ^ 2 := by nlinarith
  have hβpos : 0 < β := div_pos (Real.sqrt_pos.mpr h4pos) zero_lt_two
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    dsimp only [α, β]; rw [div_pow, div_pow, Real.sq_sqrt h4pos.le]; ring
  let e : ℝ → ℝ := fun τ ↦
    s₀ * Real.exp (-α * τ) * (Real.cos (β * τ) + (α / β) * Real.sin (β * τ))
  let v₁ : ℝ → ℝ := fun τ ↦ -(s₀ / β) * Real.exp (-α * τ) * Real.sin (β * τ)
  let v₂ : ℝ → ℝ := fun _ ↦ 0
  have he_d : ∀ τ, HasDerivWithinAt e (v₁ τ) univ τ := fun τ ↦ by
    have h1 := ((hasDerivAt_damped_exp_cos_sin α β hβpos.ne' τ).const_mul s₀).hasDerivWithinAt
      (s := univ)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp only [e]; ring)
      (by dsimp only [e]; ring)).congr_deriv (by dsimp only [v₁]; rw [hαβ]; ring)
  have hv₁_d : ∀ τ, HasDerivWithinAt v₁ (-e τ - 0 * v₂ τ - ν * v₁ τ) univ τ := fun τ ↦ by
    have hexp : HasDerivAt (fun t ↦ Real.exp (-α * t)) (-α * Real.exp (-α * τ)) τ :=
      (((hasDerivAt_id τ).const_mul (-α)).exp).congr_deriv (by simp only [id_eq]; ring)
    have hsin : HasDerivAt (fun t ↦ Real.sin (β * t)) (β * Real.cos (β * τ)) τ :=
      ((Real.hasDerivAt_sin (β * τ)).comp τ ((hasDerivAt_id τ).const_mul β)).congr_deriv (by ring)
    refine ((hexp.const_mul (-(s₀ / β))).mul hsin).hasDerivWithinAt.congr_deriv ?_
    dsimp only [e, v₁, v₂]; rw [show ν = 2 * α by dsimp only [α]; ring]
    field_simp [hβpos.ne']; ring
  have heq := eq_uhCharState_of_hasDerivWithinAt (B₀ := 0) (ν := ν) (v₁₀ := 0) (v₂₀ := 0)
    (e₀ := s₀) ordConnected_univ (mem_univ 0) (by simp [v₁]) rfl (by simp [e])
    (fun τ _ ↦ hv₁_d τ) (fun τ _ ↦ by simpa [v₂] using hasDerivWithinAt_const τ univ (0 : ℝ))
    (fun τ _ ↦ he_d τ) (mem_univ θ)
  rw [uhQ_eq_one_add_charState_sub, ← heq]; dsimp only [e]; ring

/-- At the critical amplitude `k = uhCritPulseK ν` (`0 ≤ ν < 2`), `uhQ 0 ν 0 0 k` vanishes at
`θ = 2π / √(4 - ν²)`. -/
theorem uhQ_B0_zero_crit_eq_zero {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2) :
    uhQ 0 ν 0 0 (uhCritPulseK ν) (2 * Real.pi / Real.sqrt (4 - ν ^ 2)) = 0 := by
  rw [uhQ_B0_zero_eq hν0 hν2]
  have h4pos : 0 < 4 - ν ^ 2 := by nlinarith
  have hsqne : Real.sqrt (4 - ν ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h4pos).ne'
  have hβθ : Real.sqrt (4 - ν ^ 2) / 2 * (2 * Real.pi / Real.sqrt (4 - ν ^ 2)) = Real.pi := by
    field_simp
  rw [hβθ, Real.cos_pi, Real.sin_pi, mul_zero, add_zero,
    show -(ν / 2) * (2 * Real.pi / Real.sqrt (4 - ν ^ 2)) =
      -ν * Real.pi / Real.sqrt (4 - ν ^ 2) by ring, uhCritPulseK_def]
  have hexp : 1 + Real.exp (-ν * Real.pi / Real.sqrt (4 - ν ^ 2)) ≠ 0 := by
    linarith [Real.exp_pos (-ν * Real.pi / Real.sqrt (4 - ν ^ 2))]
  field_simp [hexp]; ring

private lemma sin_nat_mul_pi_nonneg_of_even {n : ℕ} (hn : n % 2 = 0) {x : ℝ}
    (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) : 0 ≤ Real.sin (x + n * Real.pi) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [Nat.cast_mul, Nat.cast_two, show x + 2 * (m : ℝ) * Real.pi = x + m * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]
  exact Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi

private lemma sin_nat_mul_pi_nonpos_of_odd {n : ℕ} (hn : n % 2 = 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) : Real.sin (x + n * Real.pi) ≤ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
    show x + (2 * (m : ℝ) + 1) * Real.pi = (x + Real.pi) + m * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi)

private lemma damped_osc_bounds {α β θ : ℝ} (hα0 : 0 ≤ α) (hβpos : 0 < β)
    (hαβ : α ^ 2 + β ^ 2 = 1) (hθ : 0 ≤ θ) :
    let g : ℝ → ℝ := fun τ ↦
      1 - Real.exp (-α * τ) * (Real.cos (β * τ) + (α / β) * Real.sin (β * τ))
    0 ≤ g θ ∧ g θ ≤ 1 + Real.exp (-α * Real.pi / β) := by
  intro g
  have hg_d : ∀ τ, HasDerivAt g ((1 / β) * Real.exp (-α * τ) * Real.sin (β * τ)) τ := fun τ ↦
    ((hasDerivAt_const τ (1 : ℝ)).fun_sub
      (hasDerivAt_damped_exp_cos_sin α β hβpos.ne' τ)).congr_deriv (by rw [hαβ]; ring)
  let n : ℕ := Int.toNat ⌊β * θ / Real.pi⌋
  have hfl0 : 0 ≤ ⌊β * θ / Real.pi⌋ := Int.floor_nonneg.mpr (by positivity)
  have hn_le : (n : ℝ) ≤ β * θ / Real.pi := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]; exact Int.floor_le _
  have hlt_n1 : β * θ / Real.pi < ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
    exact Int.lt_floor_add_one _
  let a := (n : ℝ) * Real.pi / β; let b := ((n + 1 : ℕ) : ℝ) * Real.pi / β
  have hθa : a ≤ θ := by
    dsimp only [a]; rw [div_le_iff₀ hβpos, mul_comm θ β]; exact (le_div_iff₀ Real.pi_pos).mp hn_le
  have hθb : θ ≤ b := by
    dsimp only [b]; rw [le_div_iff₀ hβpos, mul_comm θ β]
    exact ((div_lt_iff₀ Real.pi_pos).mp hlt_n1).le
  have hab : a ≤ b := hθa.trans hθb
  have hg_even : ∀ k : ℕ, k % 2 = 0 → 0 ≤ g (k * Real.pi / β) := fun k hk ↦ by
    have hk_mul : β * (k * Real.pi / β) = k * Real.pi := by field_simp [hβpos.ne']
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    dsimp only [g]; rw [hk_mul, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp only [pow_mul, neg_one_sq, one_pow, mul_zero, add_zero, mul_one]
    have hle : Real.exp (-α * ((2 * m : ℕ) * Real.pi / β)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0) (by positivity))
    linarith
  have hg_odd : ∀ k : ℕ, k % 2 = 1 → 1 ≤ k →
      g (k * Real.pi / β) ≤ 1 + Real.exp (-α * Real.pi / β) := fun k hk hk1 ↦ by
    have hk_mul : β * (k * Real.pi / β) = k * Real.pi := by field_simp [hβpos.ne']
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    dsimp only [g]; rw [hk_mul, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, mul_zero, add_zero,
      mul_neg, mul_one, sub_neg_eq_add]
    have hmul : α * Real.pi / β ≤ α * ((2 * m + 1 : ℕ) * Real.pi / β) := by
      rw [show α * ((2 * m + 1 : ℕ) * Real.pi / β) = (2 * m + 1 : ℕ) * (α * Real.pi / β) by ring]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk1)
    have hexp : Real.exp (-α * ((2 * m + 1 : ℕ) * Real.pi / β)) ≤ Real.exp (-α * Real.pi / β) :=
      Real.exp_le_exp.mpr (by
        rw [show -α * ((2 * m + 1 : ℕ) * Real.pi / β) =
            -(α * ((2 * m + 1 : ℕ) * Real.pi / β)) by ring,
          show -α * Real.pi / β = -(α * Real.pi / β) by ring]
        exact neg_le_neg hmul)
    linarith
  have hsign : ∀ t ∈ Icc a b, let x := β * t - n * Real.pi
      0 ≤ x ∧ x ≤ Real.pi ∧ β * t = x + n * Real.pi := fun t ht ↦ by
    have h1 : (n : ℝ) * Real.pi ≤ β * t := by rw [mul_comm β t]; exact (div_le_iff₀ hβpos).mp ht.1
    have h2 : β * t ≤ ((n : ℝ) + 1) * Real.pi := by
      rw [mul_comm β t]
      simpa only [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hβpos).mp ht.2
    exact ⟨by linarith, by linarith, by ring⟩
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · have hmono : MonotoneOn g (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        obtain ⟨hx0, hxpi, hbt⟩ := hsign t (interior_subset ht)
        rw [(hg_d t).deriv, hbt]
        exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one hβpos.le) (Real.exp_pos _).le)
          (sin_nat_mul_pi_nonneg_of_even hn0 hx0 hxpi)
    exact ⟨(hg_even n hn0).trans (hmono ⟨le_rfl, hab⟩ ⟨hθa, hθb⟩ hθa),
      (hmono ⟨hθa, hθb⟩ ⟨hab, le_rfl⟩ hθb).trans (hg_odd (n + 1) (by omega) (Nat.succ_pos n))⟩
  · have hanti : AntitoneOn g (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        obtain ⟨hx0, hxpi, hbt⟩ := hsign t (interior_subset ht)
        rw [(hg_d t).deriv, hbt]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (div_nonneg zero_le_one hβpos.le) (Real.exp_pos _).le)
          (sin_nat_mul_pi_nonpos_of_odd hn1 hx0 hxpi)
    have hgb : 0 ≤ g b := by simpa [b] using hg_even (n + 1) (by omega)
    have hga : g a ≤ 1 + Real.exp (-α * Real.pi / β) := by simpa [a] using hg_odd n hn1 (by omega)
    exact ⟨hgb.trans (hanti ⟨hθa, hθb⟩ ⟨hab, le_rfl⟩ hθb),
      (hanti ⟨le_rfl, hab⟩ ⟨hθa, hθb⟩ hθa).trans hga⟩

/-- Strict positivity of `uhQ 0 ν 0 0 s₀ θ` for all `θ ≥ 0` whenever `0 ≤ ν < 2` and
`s₀ < uhCritPulseK ν`. -/
theorem uhQ_B0_zero_pos_of_lt_crit {ν s₀ θ : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2)
    (hs₀ : s₀ < uhCritPulseK ν) (hθ : 0 ≤ θ) : 0 < uhQ 0 ν 0 0 s₀ θ := by
  rw [uhQ_B0_zero_eq hν0 hν2]
  let α := ν / 2; let β := Real.sqrt (4 - ν ^ 2) / 2
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have h4pos : 0 < 4 - ν ^ 2 := by nlinarith
  have hβpos : 0 < β := div_pos (Real.sqrt_pos.mpr h4pos) zero_lt_two
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    dsimp only [α, β]; rw [div_pow, div_pow, Real.sq_sqrt h4pos.le]; ring
  have hg_bound := damped_osc_bounds hα0 hβpos hαβ hθ
  dsimp only at hg_bound
  set g : ℝ → ℝ := fun τ ↦ 1 - Real.exp (-α * τ) * (Real.cos (β * τ) + α / β * Real.sin (β * τ))
  rw [show 1 - s₀ + s₀ * Real.exp (-α * θ) * (Real.cos (β * θ) + α / β * Real.sin (β * θ)) =
    1 - s₀ * g θ by dsimp only [g]; ring]
  by_cases hs0_le : s₀ ≤ 0
  · nlinarith [hg_bound.1]
  · have hs0_pos : 0 < s₀ := not_le.mp hs0_le
    have hden_eq : -α * Real.pi / β = -ν * Real.pi / Real.sqrt (4 - ν ^ 2) := by
      dsimp only [α, β]; field_simp
    have hden_pos : 0 < 1 + Real.exp (-α * Real.pi / β) := by
      linarith [Real.exp_pos (-α * Real.pi / β)]
    have hscrit : s₀ * (1 + Real.exp (-α * Real.pi / β)) < 1 := by
      rw [uhCritPulseK_def, ← hden_eq] at hs₀; exact (lt_div_iff₀ hden_pos).mp hs₀
    nlinarith [hg_bound.2]

/-- **Joint non-vacuity witness for Theorem 3 (``)**: for `0 ≤ ν < 2`, `ρstar ≠ 0`, and
`0 < k < uhCritPulseK ν`, `(0, 0, uhStandardPulse k ρstar)` generates a global `C¹` solution. -/
theorem uhStandardPulse_damped_witness {ν ρstar k : ℝ}
    (hν0 : 0 ≤ ν) (hν2 : ν < 2) (hρstar : ρstar ≠ 0) (hk0 : 0 < k) (hkc : k < uhCritPulseK ν) :
    IsUpperHybridSol 0 ν 0 0 (uhStandardPulse k ρstar)
      (uhEulerV₁ 0 ν 0 0 (uhStandardPulse k ρstar))
      (uhEulerV₂ 0 ν 0 0 (uhStandardPulse k ρstar))
      (uhEulerE 0 ν 0 0 (uhStandardPulse k ρstar)) := by
  refine isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_bdd (n := ⊤) le_top contDiff_const
    contDiff_const (contDiff_uhStandardPulse k ρstar) ⟨|k| * |ρstar| / Real.sqrt 2, fun ρ ↦
      ⟨by rw [Pi.zero_apply, abs_zero]; positivity, by rw [Pi.zero_apply, abs_zero]; positivity,
       abs_uhStandardPulse_le k hρstar ρ⟩⟩ fun θ hθ ρ₀ ↦ ?_
  have hd : deriv (uhStandardPulse k ρstar) ρ₀ ≤ k := deriv_uhStandardPulse_le hk0.le hρstar ρ₀
  simp only [Pi.zero_def, deriv_const']
  exact (uhQ_B0_zero_pos_of_lt_crit hν0 hν2 (hd.trans_lt hkc) hθ.le).ne'

private lemma arctan_counterexample_props :
    let E₀ : ℝ → ℝ := fun ρ ↦ ρ / 2 - Real.arctan ρ
    ContDiff ℝ ⊤ E₀ ∧ (∀ ρ₀, uhUndampedCrit 0 0 0 (deriv E₀ ρ₀) < 0) ∧
      (∀ θ ρ₀, 0 < uhQ 0 0 0 0 (deriv E₀ ρ₀) θ) ∧
      ∀ ρ₀, uhCharMap 0 0 0 0 E₀ Real.pi ρ₀ = 2 * Real.arctan ρ₀ := by
  intro E₀
  have hcd : ContDiff ℝ ⊤ E₀ := (contDiff_id.div_const 2).sub Real.contDiff_arctan
  have hd : ∀ ρ₀, deriv E₀ ρ₀ = 1 / 2 - 1 / (1 + ρ₀ ^ 2) := fun ρ₀ ↦ by
    have h := ((hasDerivAt_id ρ₀).div_const 2).fun_sub (Real.hasDerivAt_arctan ρ₀)
    simpa only [E₀, id_eq] using h.deriv
  have hcrit : ∀ ρ₀, uhUndampedCrit 0 0 0 (deriv E₀ ρ₀) < 0 := fun ρ₀ ↦ by
    rw [uhUndampedCrit_apply, hd ρ₀]
    linarith [div_pos (one_pos (α := ℝ)) (by positivity : 0 < 1 + ρ₀ ^ 2)]
  have hQ : ∀ θ ρ₀, 0 < uhQ 0 0 0 0 (deriv E₀ ρ₀) θ := fun θ ρ₀ ↦
    (forall_uhQ_nu_zero_pos_iff 0 0 0 (deriv E₀ ρ₀)).2 (hcrit ρ₀) θ
  have hmap : ∀ ρ₀, uhCharMap 0 0 0 0 E₀ Real.pi ρ₀ = 2 * Real.arctan ρ₀ := fun ρ₀ ↦ by
    have hsq : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [uhCharMap_def, uhCharState_nu_zero_eq]; dsimp only [E₀]; rw [hsq]
    simp only [Pi.zero_apply, one_mul, mul_zero, zero_mul, add_zero, one_pow, div_one, Real.cos_pi]
    ring
  exact ⟨hcd, hcrit, hQ, hmap⟩

/-- **Erratum disproof for literal unbounded sufficiency of Theorems 1 and 3 on `[0, π]`**:
`E₀(ρ) = ρ/2 - arctan ρ`, `V₁₀ = V₂₀ = 0`, `B₀ = ν = 0` is `C^∞`, satisfies `\eqref{crit2}` and
`0 < uhQ` everywhere, yet admits NO `C¹` solution on `[0, π]`. -/
theorem not_exists_upperHybridSolOn_Icc_pi_arctan :
    let E₀ : ℝ → ℝ := fun ρ ↦ ρ / 2 - Real.arctan ρ
    ContDiff ℝ ⊤ E₀ ∧ (∀ ρ₀, uhUndampedCrit 0 0 0 (deriv E₀ ρ₀) < 0) ∧
      (∀ θ ρ₀, 0 < uhQ 0 0 0 0 (deriv E₀ ρ₀) θ) ∧
      ¬ ∃ V₁ V₂ E : ℝ → ℝ → ℝ, IsUpperHybridSolOn 0 0 (Icc 0 Real.pi) 0 0 E₀ V₁ V₂ E := by
  obtain ⟨hcd, hcrit, hQ, hmap⟩ := arctan_counterexample_props
  refine ⟨hcd, hcrit, hQ, ?_⟩; rintro ⟨V₁, V₂, E, hsol⟩
  obtain ⟨ρ₀, hρ₀⟩ := hsol.surjective_uhCharMap (convex_Icc 0 Real.pi).ordConnected
    (left_mem_Icc.mpr Real.pi_pos.le) (right_mem_Icc.mpr Real.pi_pos.le) Real.pi
  rw [hmap] at hρ₀; linarith [Real.arctan_lt_pi_div_two ρ₀]

/-- **Erratum disproof for literal unbounded sufficiency of Theorem 1 (``)**:
`E₀(ρ) = ρ/2 - arctan ρ`, `V₁₀ = V₂₀ = 0`, `B₀ = ν = 0` is `C^∞`, satisfies `\eqref{crit2}` and
`0 < uhQ` everywhere, yet admits NO periodic `C¹` solution. -/
theorem not_exists_periodicUpperHybridSol_arctan :
    let E₀ : ℝ → ℝ := fun ρ ↦ ρ / 2 - Real.arctan ρ
    ContDiff ℝ ⊤ E₀ ∧ (∀ ρ₀, uhUndampedCrit 0 0 0 (deriv E₀ ρ₀) < 0) ∧
      (∀ θ ρ₀, 0 < uhQ 0 0 0 0 (deriv E₀ ρ₀) θ) ∧
      ¬ ∃ V₁ V₂ E : ℝ → ℝ → ℝ, IsPeriodicUpperHybridSol 0 0 0 E₀ V₁ V₂ E := by
  obtain ⟨hcd, hcrit, hQ, hnot⟩ := not_exists_upperHybridSolOn_Icc_pi_arctan
  refine ⟨hcd, hcrit, hQ, ?_⟩; rintro ⟨V₁, V₂, E, hsol⟩
  have hsol' := ((isPeriodicUpperHybridSol_iff _ _ _ _ _ _ _).1 hsol).1
  exact hnot ⟨V₁, V₂, E, hsol'.mono (uniqueDiffOn_Icc Real.pi_pos) (subset_univ _)⟩

end StandardPulseAndErrata

end Papers.arxiv_2111_07826
