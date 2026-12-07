/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2102_01137.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonautonomous Superlinear ODI Blow-Up and Lifespan Estimates

Algebraic exponent bridges and nonautonomous superlinear ordinary differential inequality (ODI)
blow-up estimates for locally absolutely continuous positive functions `H : ℝ → ℝ` satisfying
`H'(t) ≥ c₁ (H t)^p t^{-γ}` almost everywhere on `[t₀, T)`.

## Main declarations

* `Papers.arxiv_2102_01137.odiTimeExponent`, `Papers.arxiv_2102_01137.odiTimeExponent_def`,
  `Papers.arxiv_2102_01137.odiTimeExponent_pos`,
  `Papers.arxiv_2102_01137.odiTimeExponent_lt_one_iff`,
  `Papers.arxiv_2102_01137.odiTimeExponent_eq_one_iff`,
  `Papers.arxiv_2102_01137.neg_sub_one_div_one_sub_odiTimeExponent`: the time-decay exponent
  `γ = ((1 - k)(N - 1) + k + μ)(p - 1) / 2` from the nonlinear ODI in `arXiv:2102.01137v2` and
  its bridges to `criticalExp` and `lifespanExponent`.
* `Papers.arxiv_2102_01137.withTop_le_coe_of_forall_lt`: `WithTop ℝ` upper-bound criterion from a
  uniform bound on all smaller real times.
* `Papers.arxiv_2102_01137.integral_rpow_neg_lt_of_ae_odi`: integral comparison estimate for
  locally absolutely continuous functions satisfying `H'(t) ≥ c₁ (H t)^p t^{-γ}` almost everywhere.
* `Papers.arxiv_2102_01137.exists_lifespan_rpow_le_of_ae_odi`: explicit subcritical (`0 < γ < 1`)
  lifespan upper bound `T ≤ C ε^{-(p - 1)/(1 - γ)}`.
* `Papers.arxiv_2102_01137.exists_lifespan_exp_le_of_ae_odi`: explicit critical (`γ = 1`)
  lifespan upper bound `T ≤ exp(C ε^{-(p - 1)})`.
* `Papers.arxiv_2102_01137.exists_lifespanBound_le_of_ae_odi`: unified lifespan bound matching
  `Papers.arxiv_2102_01137.lifespanBound` across the full blow-up range `1 < p ≤ p_E(N, k, μ)`.

## Source correspondence

* `arXiv:2102.01137v2`:
  - ``: `Papers.arxiv_2102_01137.odiTimeExponent`,
    `Papers.arxiv_2102_01137.exists_lifespan_rpow_le_of_ae_odi`,
    `Papers.arxiv_2102_01137.exists_lifespan_exp_le_of_ae_odi`,
    `Papers.arxiv_2102_01137.exists_lifespanBound_le_of_ae_odi`
  - `` (lifespan dichotomy):
    `Papers.arxiv_2102_01137.exists_lifespanBound_le_of_ae_odi`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_01137

open MeasureTheory Set Filter

/-! ### Exponent bridges for the nonlinear ODI -/

/-- The time-decay exponent `γ := ((1 - k)(N - 1) + k + μ)(p - 1) / 2` appearing in the
nonlinear differential inequality `H'(t) ≥ C H(t)^p t^{-γ}`. -/
def odiTimeExponent (N : ℕ) (k μ pExp : ℝ) : ℝ :=
  ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1) / 2

/-- Definitional unfolding of `odiTimeExponent`. -/
theorem odiTimeExponent_def (N : ℕ) (k μ pExp : ℝ) :
    odiTimeExponent N k μ pExp = ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1) / 2 := by
  rfl

/-- Positivity of `odiTimeExponent N k μ pExp` for `N ≥ 1`, `0 ≤ k < 1`, `0 < μ`, and `1 < pExp`. -/
theorem odiTimeExponent_pos {N : ℕ} (hN : 1 ≤ N) {k μ pExp : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : 0 < μ) (hp : 1 < pExp) :
    0 < odiTimeExponent N k μ pExp := by
  rw [odiTimeExponent_def]
  exact div_pos (mul_pos (effectiveDim_pos hN hk0 hk1 hμ) (sub_pos.mpr hp)) two_pos

/-- Subcriticality characterization `odiTimeExponent N k μ pExp < 1 ↔ pExp < criticalExp N k μ`
for `N ≥ 1`, `0 ≤ k < 1`, and `0 < μ`. -/
theorem odiTimeExponent_lt_one_iff {N : ℕ} (hN : 1 ≤ N) {k μ pExp : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k < 1) (hμ : 0 < μ) :
    odiTimeExponent N k μ pExp < 1 ↔ pExp < criticalExp N k μ := by
  rw [odiTimeExponent_def, ← lifespanDenom_pos_iff hN hk0 hk1 hμ]
  constructor <;> intro h <;> linarith

/-- Criticality characterization `odiTimeExponent N k μ pExp = 1 ↔ pExp = criticalExp N k μ`
for `N ≥ 1`, `0 ≤ k < 1`, and `0 < μ`. -/
theorem odiTimeExponent_eq_one_iff {N : ℕ} (hN : 1 ≤ N) {k μ pExp : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k < 1) (hμ : 0 < μ) :
    odiTimeExponent N k μ pExp = 1 ↔ pExp = criticalExp N k μ := by
  rw [odiTimeExponent_def, ← lifespanDenom_eq_zero_iff hN hk0 hk1 hμ]
  constructor <;> intro h <;> linarith

/-- Identification of the subcritical ODI lifespan exponent
`-(p - 1) / (1 - γ)` with `lifespanExponent k μ N p` when `p < criticalExp N k μ`. -/
theorem neg_sub_one_div_one_sub_odiTimeExponent {N : ℕ} (hN : 1 ≤ N) {k μ pExp : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hμ : 0 < μ) (hp : pExp < criticalExp N k μ) :
    -(pExp - 1) / (1 - odiTimeExponent N k μ pExp) = lifespanExponent k μ N pExp := by
  have hlt : odiTimeExponent N k μ pExp < 1 :=
    (odiTimeExponent_lt_one_iff hN hk0 hk1 hμ).mpr hp
  have hden1 : 1 - odiTimeExponent N k μ pExp ≠ 0 := (sub_pos.mpr hlt).ne'
  have hden2 : 2 - ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1) ≠ 0 :=
    ((lifespanDenom_pos_iff hN hk0 hk1 hμ).mpr hp).ne'
  rw [odiTimeExponent_def, lifespanExponent_def]
  rw [odiTimeExponent_def] at hden1
  field_simp [hden1, hden2]

/-! ### General nonautonomous superlinear ODI blow-up lemmas -/

/-- Upper bound `T ≤ (B : WithTop ℝ)` from `t ≤ B` for every real `t` strictly below `T`. -/
theorem withTop_le_coe_of_forall_lt {T : WithTop ℝ} {B : ℝ}
    (h : ∀ t : ℝ, (t : WithTop ℝ) < T → t ≤ B) :
    T ≤ (B : WithTop ℝ) := by
  cases T with
  | top =>
      have h1 := h (B + 1) (WithTop.coe_lt_top (B + 1))
      linarith
  | coe a =>
      rw [WithTop.coe_le_coe]
      by_contra! hBa
      have hmid := h ((a + B) / 2) (WithTop.coe_lt_coe.mpr (by linarith))
      linarith

/-- Integral comparison for a locally absolutely continuous function `H` bounded below by `c₀ > 0`
and satisfying `H'(s) ≥ c₁ H(s)^p s^{-γ}` a.e. on `[t₀, T)` with `0 < t₀` and `1 < p`:
for any `t ∈ [t₀, T)`, `c₁ * ∫ s in t₀..t, s ^ (-γ) < (p - 1)⁻¹ * c₀ ^ (-(p - 1))`. -/
theorem integral_rpow_neg_lt_of_ae_odi {t₀ c₀ c₁ pExp γ : ℝ} (ht₀ : 0 < t₀) (hc₀ : 0 < c₀)
    (hp : 1 < pExp) {T : WithTop ℝ} {H H' : ℝ → ℝ}
    (hAC : ∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T → AbsolutelyContinuousOnInterval H t₀ b)
    (hlow : ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → c₀ ≤ H t)
    (hH' : ∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T →
      ∀ᵐ t ∂volume.restrict (Icc t₀ b), t ∈ Ioo t₀ b →
        HasDerivAt H (H' t) t ∧ c₁ * (H t) ^ pExp * t ^ (-γ) ≤ H' t)
    {t : ℝ} (ht₀t : t₀ ≤ t) (htT : (t : WithTop ℝ) < T) :
    c₁ * ∫ s in t₀..t, s ^ (-γ) < (pExp - 1)⁻¹ * c₀ ^ (-(pExp - 1)) := by
  have hp1 : 0 < pExp - 1 := sub_pos.mpr hp
  let φ : ℝ → ℝ := fun y ↦ -(pExp - 1)⁻¹ * y ^ (-(pExp - 1))
  let K : ℝ → ℝ := fun s ↦ -(pExp - 1)⁻¹ * (H s) ^ (-(pExp - 1))
  have hH_pos : ∀ s ∈ uIcc t₀ t, c₀ ≤ H s := by
    intro s hs
    rw [uIcc_of_le ht₀t] at hs
    exact hlow s hs.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) htT)
  have hK_ac : AbsolutelyContinuousOnInterval K t₀ t := by
    have hcomp : AbsolutelyContinuousOnInterval (φ ∘ H) t₀ t := by
      refine (hAC t ht₀t htT).comp_of_contDiffAt ?_
      rintro y ⟨s, hs, rfl⟩
      have hys : 0 < H s := lt_of_lt_of_le hc₀ (hH_pos s hs)
      exact contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hys.ne')
    exact hcomp.congr (fun s _ ↦ rfl)
  have hne₀ : ∀ᵐ s, s ≠ t₀ := by simp [ae_iff, measure_singleton]
  have hne₁ : ∀ᵐ s, s ≠ t := by simp [ae_iff, measure_singleton]
  have hIcc : ∀ᵐ s, s ∈ Icc t₀ t → s ∈ Ioo t₀ t →
      HasDerivAt H (H' s) s ∧ c₁ * (H s) ^ pExp * s ^ (-γ) ≤ H' s :=
    (ae_restrict_iff' measurableSet_Icc).mp (hH' t ht₀t htT)
  have hK_deriv : ∀ᵐ s, s ∈ uIoc t₀ t → HasDerivAt K ((H s) ^ (-pExp) * H' s) s := by
    filter_upwards [hIcc, hne₁] with s hs hst hmem
    rw [uIoc_of_le ht₀t] at hmem
    have hs_mem : s ∈ uIcc t₀ t := uIcc_of_le ht₀t ▸ ⟨hmem.1.le, hmem.2⟩
    have hs_pos : 0 < H s := lt_of_lt_of_le hc₀ (hH_pos s hs_mem)
    have hH_d : HasDerivAt H (H' s) s :=
      (hs ⟨hmem.1.le, hmem.2⟩ ⟨hmem.1, lt_of_le_of_ne hmem.2 hst⟩).1
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (-(pExp - 1)))
        (-(pExp - 1) * (H s) ^ (-(pExp - 1) - 1)) (H s) :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    have hφ_d : HasDerivAt φ ((H s) ^ (-pExp)) (H s) := by
      refine (hpow.const_mul (-(pExp - 1)⁻¹)).congr_deriv ?_
      have hexp : -(pExp - 1) - 1 = -pExp := by ring
      rw [hexp, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hp1.ne', one_mul]
    exact hφ_d.comp s hH_d
  have hFTC : ∫ s in t₀..t, (H s) ^ (-pExp) * H' s = K t - K t₀ :=
    hK_ac.integral_eq_sub_of_ae_hasDerivAt hK_deriv
  have hInt_rhs : IntervalIntegrable (fun s ↦ (H s) ^ (-pExp) * H' s) volume t₀ t :=
    hK_ac.intervalIntegrable_of_ae_hasDerivAt hK_deriv
  have hInt_lhs : IntervalIntegrable (fun s ↦ c₁ * s ^ (-γ)) volume t₀ t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht₀t ?_
    refine continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦ ?_)
    exact Or.inl (lt_of_lt_of_le ht₀ hs.1).ne'
  have hle_ae : (fun s ↦ c₁ * s ^ (-γ)) ≤ᵐ[volume.restrict (Icc t₀ t)]
      fun s ↦ (H s) ^ (-pExp) * H' s := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hIcc, hne₀, hne₁] with s hs hs0 hs1 hmem
    have hIne := (hs hmem ⟨lt_of_le_of_ne hmem.1 hs0.symm, lt_of_le_of_ne hmem.2 hs1⟩).2
    have hs_pos : 0 < H s :=
      lt_of_lt_of_le hc₀ (hlow s hmem.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hmem.2) htT))
    have hpow_pos : 0 < (H s) ^ (-pExp) := Real.rpow_pos_of_pos hs_pos (-pExp)
    calc
      c₁ * s ^ (-γ) = (H s) ^ (-pExp) * (c₁ * (H s) ^ pExp * s ^ (-γ)) := by
        rw [mul_assoc, ← mul_assoc ((H s) ^ (-pExp)), mul_comm ((H s) ^ (-pExp)) c₁,
          mul_assoc c₁, ← mul_assoc ((H s) ^ (-pExp)), ← Real.rpow_add hs_pos, neg_add_cancel,
          Real.rpow_zero, one_mul]
      _ ≤ (H s) ^ (-pExp) * H' s := mul_le_mul_of_nonneg_left hIne hpow_pos.le
  have hmono : c₁ * ∫ s in t₀..t, s ^ (-γ) ≤ K t - K t₀ := by
    rw [← intervalIntegral.integral_const_mul, ← hFTC]
    exact intervalIntegral.integral_mono_ae_restrict ht₀t hInt_lhs hInt_rhs hle_ae
  have hKt_pos : 0 < (pExp - 1)⁻¹ * (H t) ^ (-(pExp - 1)) :=
    mul_pos (inv_pos.mpr hp1) (Real.rpow_pos_of_pos (lt_of_lt_of_le hc₀ (hlow t ht₀t htT)) _)
  have hKt₀_le : (pExp - 1)⁻¹ * (H t₀) ^ (-(pExp - 1)) ≤ (pExp - 1)⁻¹ * c₀ ^ (-(pExp - 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hp1).le
    have ht₀T : (t₀ : WithTop ℝ) < T := lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht₀t) htT
    exact Real.rpow_le_rpow_of_nonpos hc₀ (hlow t₀ le_rfl ht₀T) (neg_nonpos.mpr hp1.le)
  have hK_lt : K t - K t₀ < (pExp - 1)⁻¹ * c₀ ^ (-(pExp - 1)) := by
    dsimp [K]
    linarith
  exact lt_of_le_of_lt hmono hK_lt

private theorem pow_neg_sub_one_inv_cancel {x pExp : ℝ} (hx : 0 < x) (hp : 1 < pExp) :
    (x ^ ((pExp - 1)⁻¹)) ^ (-(pExp - 1)) = x⁻¹ := by
  have hp1 : pExp - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [← Real.rpow_mul hx.le, mul_neg, inv_mul_cancel₀ hp1, Real.rpow_neg_one]

/-- Subcritical (`0 < γ < 1`) explicit lifespan upper bound for a locally absolutely continuous
positive solution of `H'(t) ≥ c₁ (H t)^p t^{-γ}` satisfying `H(t) ≥ a₀ ε` on `[t₀, T)`. -/
theorem exists_lifespan_rpow_le_of_ae_odi {t₀ a₀ c₁ pExp γ : ℝ} (ht₀ : 1 < t₀) (ha₀ : 0 < a₀)
    (hc₁ : 0 < c₁) (hp : 1 < pExp) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ} {T : WithTop ℝ} {H H' : ℝ → ℝ},
      0 < ε → ε ≤ ε₀ →
      (∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T → AbsolutelyContinuousOnInterval H t₀ b) →
      (∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → a₀ * ε ≤ H t) →
      (∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T →
        ∀ᵐ t ∂volume.restrict (Icc t₀ b), t ∈ Ioo t₀ b →
          HasDerivAt H (H' t) t ∧ c₁ * (H t) ^ pExp * t ^ (-γ) ≤ H' t) →
      T ≤ ((C * ε ^ (-(pExp - 1) / (1 - γ)) : ℝ) : WithTop ℝ) := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀
  have hp1 : 0 < pExp - 1 := sub_pos.mpr hp
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let A : ℝ := (1 - γ) / ((pExp - 1) * c₁ * a₀ ^ (pExp - 1))
  have hA_pos : 0 < A := by
    refine div_pos h1γ (mul_pos (mul_pos hp1 hc₁) (Real.rpow_pos_of_pos ha₀ _))
  let ε₀ : ℝ := (A / t₀) ^ ((pExp - 1)⁻¹)
  let C : ℝ := (2 * A) ^ ((1 - γ)⁻¹)
  have ht₀γ_pos : 0 < t₀ ^ (1 - γ) := Real.rpow_pos_of_pos ht₀_pos (1 - γ)
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos (div_pos hA_pos ht₀_pos) _
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (mul_pos two_pos hA_pos) _
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun {ε T H H'} hε hεε₀ hAC hlow hH' ↦ ?_⟩
  have hε₀_eq : A * ε₀ ^ (-(pExp - 1)) = t₀ := by
    dsimp [ε₀]
    rw [pow_neg_sub_one_inv_cancel (div_pos hA_pos ht₀_pos) hp, inv_div]
    field_simp [hA_pos.ne']
  have ht₀_le_A : t₀ ^ (1 - γ) ≤ A * ε ^ (-(pExp - 1)) := by
    calc
      t₀ ^ (1 - γ) ≤ t₀ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht₀.le (by linarith)
      _ = t₀ := Real.rpow_one t₀
      _ = A * ε₀ ^ (-(pExp - 1)) := hε₀_eq.symm
      _ ≤ A * ε ^ (-(pExp - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA_pos.le
        exact Real.rpow_le_rpow_of_nonpos hε hεε₀ (neg_nonpos.mpr hp1.le)
  have hpow_C : (2 * A * ε ^ (-(pExp - 1))) ^ ((1 - γ)⁻¹) = C * ε ^ (-(pExp - 1) / (1 - γ)) := by
    dsimp [C]
    rw [Real.mul_rpow (mul_pos two_pos hA_pos).le (Real.rpow_nonneg hε.le _),
      ← Real.rpow_mul hε.le, ← div_eq_mul_inv]
  have ht₀_le_C : t₀ ≤ C * ε ^ (-(pExp - 1) / (1 - γ)) := by
    have h2A : t₀ ^ (1 - γ) ≤ 2 * A * ε ^ (-(pExp - 1)) := by
      have hnonneg : 0 ≤ A * ε ^ (-(pExp - 1)) :=
        mul_nonneg hA_pos.le (Real.rpow_nonneg hε.le _)
      linarith
    calc
      t₀ = (t₀ ^ (1 - γ)) ^ ((1 - γ)⁻¹) := by
        rw [← Real.rpow_mul ht₀_pos.le, mul_inv_cancel₀ h1γ.ne', Real.rpow_one]
      _ ≤ (2 * A * ε ^ (-(pExp - 1))) ^ ((1 - γ)⁻¹) :=
        Real.rpow_le_rpow ht₀γ_pos.le h2A (inv_pos.mpr h1γ).le
      _ = C * ε ^ (-(pExp - 1) / (1 - γ)) := hpow_C
  refine withTop_le_coe_of_forall_lt fun t htT ↦ ?_
  rcases le_or_gt t t₀ with htt₀ | ht₀t
  · exact htt₀.trans ht₀_le_C
  · have hc₀ : 0 < a₀ * ε := mul_pos ha₀ hε
    have hint := integral_rpow_neg_lt_of_ae_odi ht₀_pos hc₀ hp hAC hlow hH' ht₀t.le htT
    have heval : ∫ s in t₀..t, s ^ (-γ) = (t ^ (1 - γ) - t₀ ^ (1 - γ)) / (1 - γ) := by
      have hpow : -1 < -γ := by linarith
      rw [integral_rpow (Or.inl hpow)]
      have h1 : -γ + 1 = 1 - γ := by ring
      rw [h1]
    rw [heval] at hint
    have haε : (a₀ * ε) ^ (-(pExp - 1)) = (a₀ ^ (pExp - 1))⁻¹ * ε ^ (-(pExp - 1)) := by
      rw [Real.mul_rpow ha₀.le hε.le, Real.rpow_neg ha₀.le]
    have hdiff : t ^ (1 - γ) - t₀ ^ (1 - γ) < A * ε ^ (-(pExp - 1)) := by
      rw [haε] at hint
      have hdiv : c₁ * (t ^ (1 - γ) - t₀ ^ (1 - γ)) / (1 - γ) <
          (pExp - 1)⁻¹ * (a₀ ^ (pExp - 1))⁻¹ * ε ^ (-(pExp - 1)) := by
        simpa only [mul_div_assoc', mul_assoc] using hint
      have hmul := mul_lt_mul_of_pos_right hdiv (div_pos h1γ hc₁)
      have hlhs : c₁ * (t ^ (1 - γ) - t₀ ^ (1 - γ)) / (1 - γ) * ((1 - γ) / c₁) =
          t ^ (1 - γ) - t₀ ^ (1 - γ) := by
        field_simp [hc₁.ne', h1γ.ne']
      have hrhs : (pExp - 1)⁻¹ * (a₀ ^ (pExp - 1))⁻¹ * ε ^ (-(pExp - 1)) * ((1 - γ) / c₁) =
          A * ε ^ (-(pExp - 1)) := by
        dsimp [A]
        field_simp [hp1.ne', hc₁.ne', (Real.rpow_pos_of_pos ha₀ (pExp - 1)).ne']
      linarith
    have htγ_le : t ^ (1 - γ) ≤ 2 * A * ε ^ (-(pExp - 1)) := by linarith
    have ht_pos : 0 < t := ht₀_pos.trans ht₀t
    calc
      t = (t ^ (1 - γ)) ^ ((1 - γ)⁻¹) := by
        rw [← Real.rpow_mul ht_pos.le, mul_inv_cancel₀ h1γ.ne', Real.rpow_one]
      _ ≤ (2 * A * ε ^ (-(pExp - 1))) ^ ((1 - γ)⁻¹) :=
        Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) htγ_le (inv_pos.mpr h1γ).le
      _ = C * ε ^ (-(pExp - 1) / (1 - γ)) := hpow_C

/-- Critical (`γ = 1`) explicit lifespan upper bound for a locally absolutely continuous
positive solution of `H'(t) ≥ c₁ (H t)^p t^{-1}` satisfying `H(t) ≥ a₀ ε` on `[t₀, T)`. -/
theorem exists_lifespan_exp_le_of_ae_odi {t₀ a₀ c₁ pExp : ℝ} (ht₀ : 1 < t₀) (ha₀ : 0 < a₀)
    (hc₁ : 0 < c₁) (hp : 1 < pExp) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ} {T : WithTop ℝ} {H H' : ℝ → ℝ},
      0 < ε → ε ≤ ε₀ →
      (∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T → AbsolutelyContinuousOnInterval H t₀ b) →
      (∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → a₀ * ε ≤ H t) →
      (∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T →
        ∀ᵐ t ∂volume.restrict (Icc t₀ b), t ∈ Ioo t₀ b →
          HasDerivAt H (H' t) t ∧ c₁ * (H t) ^ pExp * t ^ (-1 : ℝ) ≤ H' t) →
      T ≤ (Real.exp (C * ε ^ (-(pExp - 1))) : WithTop ℝ) := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀
  have hp1 : 0 < pExp - 1 := sub_pos.mpr hp
  have hlogt₀_pos : 0 < Real.log t₀ := Real.log_pos ht₀
  let A : ℝ := ((pExp - 1) * c₁ * a₀ ^ (pExp - 1))⁻¹
  have hA_pos : 0 < A :=
    inv_pos.mpr (mul_pos (mul_pos hp1 hc₁) (Real.rpow_pos_of_pos ha₀ _))
  let ε₀ : ℝ := (A / Real.log t₀) ^ ((pExp - 1)⁻¹)
  let C : ℝ := 2 * A
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos (div_pos hA_pos hlogt₀_pos) _
  have hC_pos : 0 < C := mul_pos two_pos hA_pos
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun {ε T H H'} hε hεε₀ hAC hlow hH' ↦ ?_⟩
  have hε₀_eq : A * ε₀ ^ (-(pExp - 1)) = Real.log t₀ := by
    dsimp [ε₀]
    rw [pow_neg_sub_one_inv_cancel (div_pos hA_pos hlogt₀_pos) hp, inv_div]
    field_simp [hA_pos.ne']
  have hlogt₀_le : Real.log t₀ ≤ A * ε ^ (-(pExp - 1)) := by
    calc
      Real.log t₀ = A * ε₀ ^ (-(pExp - 1)) := hε₀_eq.symm
      _ ≤ A * ε ^ (-(pExp - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA_pos.le
        exact Real.rpow_le_rpow_of_nonpos hε hεε₀ (neg_nonpos.mpr hp1.le)
  have ht₀_le_exp : t₀ ≤ Real.exp (C * ε ^ (-(pExp - 1))) := by
    have hlog_le : Real.log t₀ ≤ C * ε ^ (-(pExp - 1)) := by
      have hnonneg : 0 ≤ A * ε ^ (-(pExp - 1)) :=
        mul_nonneg hA_pos.le (Real.rpow_nonneg hε.le _)
      dsimp [C]
      linarith
    calc
      t₀ = Real.exp (Real.log t₀) := (Real.exp_log ht₀_pos).symm
      _ ≤ Real.exp (C * ε ^ (-(pExp - 1))) := Real.exp_le_exp.mpr hlog_le
  refine withTop_le_coe_of_forall_lt fun t htT ↦ ?_
  rcases le_or_gt t t₀ with htt₀ | ht₀t
  · exact htt₀.trans ht₀_le_exp
  · have hc₀ : 0 < a₀ * ε := mul_pos ha₀ hε
    have ht_pos : 0 < t := ht₀_pos.trans ht₀t
    have hint := integral_rpow_neg_lt_of_ae_odi ht₀_pos hc₀ hp hAC hlow hH' ht₀t.le htT
    have heval : ∫ s in t₀..t, s ^ (-1 : ℝ) = Real.log t - Real.log t₀ := by
      simp_rw [Real.rpow_neg_one]
      rw [integral_inv_of_pos ht₀_pos ht_pos, Real.log_div ht_pos.ne' ht₀_pos.ne']
    rw [heval] at hint
    have haε : (a₀ * ε) ^ (-(pExp - 1)) = (a₀ ^ (pExp - 1))⁻¹ * ε ^ (-(pExp - 1)) := by
      rw [Real.mul_rpow ha₀.le hε.le, Real.rpow_neg ha₀.le]
    have hdiff : Real.log t - Real.log t₀ < A * ε ^ (-(pExp - 1)) := by
      rw [haε] at hint
      have hmul := mul_lt_mul_of_pos_right hint (inv_pos.mpr hc₁)
      have hlhs : c₁ * (Real.log t - Real.log t₀) * c₁⁻¹ = Real.log t - Real.log t₀ := by
        field_simp [hc₁.ne']
      have hrhs : (pExp - 1)⁻¹ * ((a₀ ^ (pExp - 1))⁻¹ * ε ^ (-(pExp - 1))) * c₁⁻¹ =
          A * ε ^ (-(pExp - 1)) := by
        dsimp [A]
        field_simp [hp1.ne', hc₁.ne', (Real.rpow_pos_of_pos ha₀ (pExp - 1)).ne']
      linarith
    have hlogt_le : Real.log t ≤ C * ε ^ (-(pExp - 1)) := by
      dsimp [C]
      linarith
    calc
      t = Real.exp (Real.log t) := (Real.exp_log ht_pos).symm
      _ ≤ Real.exp (C * ε ^ (-(pExp - 1))) := Real.exp_le_exp.mpr hlogt_le

/-- Unified lifespan upper bound for a locally absolutely continuous positive solution of the
Einstein–de Sitter nonlinear ODI `H'(t) ≥ c₁ H(t)^p t^{-odiTimeExponent N k μ p}` for
`1 ≤ N`, `0 ≤ k < 1`, `0 < μ`, and `1 < p ≤ criticalExp N k μ`. -/
theorem exists_lifespanBound_le_of_ae_odi {N : ℕ} (hN : 1 ≤ N) {k μ pExp t₀ a₀ c₁ : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hμ : 0 < μ) (hp1 : 1 < pExp)
    (hpE : pExp ≤ criticalExp N k μ) (ht₀ : 1 < t₀) (ha₀ : 0 < a₀) (hc₁ : 0 < c₁) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ} {T : WithTop ℝ} {H H' : ℝ → ℝ},
      0 < ε → ε ≤ ε₀ →
      (∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T → AbsolutelyContinuousOnInterval H t₀ b) →
      (∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → a₀ * ε ≤ H t) →
      (∀ b : ℝ, t₀ ≤ b → (b : WithTop ℝ) < T →
        ∀ᵐ t ∂volume.restrict (Icc t₀ b), t ∈ Ioo t₀ b →
          HasDerivAt H (H' t) t ∧
            c₁ * (H t) ^ pExp * t ^ (-odiTimeExponent N k μ pExp) ≤ H' t) →
      T ≤ ((lifespanBound k μ N pExp C ε : ℝ) : WithTop ℝ) := by
  rcases lt_or_eq_of_le hpE with hp_lt | hp_eq
  · have hγ₀ : 0 < odiTimeExponent N k μ pExp := odiTimeExponent_pos hN hk0 hk1 hμ hp1
    have hγ₁ : odiTimeExponent N k μ pExp < 1 :=
      (odiTimeExponent_lt_one_iff hN hk0 hk1 hμ).mpr hp_lt
    obtain ⟨ε₀, hε₀, C, hC, hbound⟩ :=
      exists_lifespan_rpow_le_of_ae_odi ht₀ ha₀ hc₁ hp1 hγ₀ hγ₁
    refine ⟨ε₀, hε₀, C, hC, fun {ε T H H'} hε hεε₀ hAC hlow hH' ↦ ?_⟩
    have hle := hbound hε hεε₀ hAC hlow hH'
    rwa [neg_sub_one_div_one_sub_odiTimeExponent hN hk0 hk1 hμ hp_lt,
      ← lifespanBound_of_lt hp_lt] at hle
  · have hγ_eq : odiTimeExponent N k μ pExp = 1 :=
      (odiTimeExponent_eq_one_iff hN hk0 hk1 hμ).mpr hp_eq
    obtain ⟨ε₀, hε₀, C, hC, hbound⟩ := exists_lifespan_exp_le_of_ae_odi ht₀ ha₀ hc₁ hp1
    refine ⟨ε₀, hε₀, C, hC, fun {ε T H H'} hε hεε₀ hAC hlow hH' ↦ ?_⟩
    rw [hγ_eq] at hH'
    have hle := hbound hε hεε₀ hAC hlow hH'
    rwa [← lifespanBound_of_eq hp_eq] at hle

end Papers.arxiv_2102_01137

end
