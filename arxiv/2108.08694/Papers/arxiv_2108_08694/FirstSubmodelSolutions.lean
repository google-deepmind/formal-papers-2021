module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# First BPS Submodel Solutions in Arbitrary Spatial Dimension

Radial Bogomolnyi equations, implicit `₂F₁` conservation laws, compacton cutoff radii,
large-dimension asymptotics, and energy-density equipartition for the first BPS Skyrme submodel.
-/

public section

namespace Papers.arxiv_2108_08694

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Pion-Mass Potential and Radial Bogomolnyi Equation -/

/-- Pion-mass potential raised to power `s : ℝ`, `V(ξ) = (1 - cos ξ) ^ s`. -/
noncomputable def pionMassPotential (s ξ : ℝ) : ℝ :=
  (1 - Real.cos ξ) ^ s

@[simp]
theorem pionMassPotential_apply (s ξ : ℝ) :
    pionMassPotential s ξ = (1 - Real.cos ξ) ^ s := by
  rfl

/-- Nonnegativity of `pionMassPotential s ξ` for all real `s` and `ξ`. -/
theorem pionMassPotential_nonneg (s ξ : ℝ) : 0 ≤ pionMassPotential s ξ :=
  Real.rpow_nonneg (sub_nonneg.mpr (Real.cos_le_one ξ)) s

/-- Half-angle reduction of the pion-mass potential and its square root for `0 ≤ sin (ξ / 2)`. -/
theorem pionMassPotential_eq_two_pow_mul_sin_rpow (s ξ : ℝ) (hξ : 0 ≤ Real.sin (ξ / 2)) :
    pionMassPotential s ξ = (2 : ℝ) ^ s * Real.sin (ξ / 2) ^ (2 * s) ∧
      Real.sqrt (pionMassPotential s ξ) = (2 : ℝ) ^ (s / 2) * Real.sin (ξ / 2) ^ s := by
  have hcos : 1 - Real.cos ξ = 2 * Real.sin (ξ / 2) ^ 2 := by
    have h := Real.cos_two_mul (ξ / 2)
    rw [show 2 * (ξ / 2) = ξ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (ξ / 2)]
  have hpot : pionMassPotential s ξ = (2 : ℝ) ^ s * Real.sin (ξ / 2) ^ (2 * s) := by
    rw [pionMassPotential_apply, hcos, Real.mul_rpow (by norm_num) (sq_nonneg _),
      ← Real.rpow_two (Real.sin (ξ / 2)), ← Real.rpow_mul hξ, show 2 * s = s * 2 by ring]
  refine ⟨hpot, ?_⟩
  rw [hpot, Real.sqrt_mul (Real.rpow_nonneg (by norm_num) s), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hξ,
    show s * (1 / 2) = s / 2 by ring, show 2 * s * (1 / 2) = s by ring]

/-- Signed (`±`) radial Bogomolnyi equation for the first BPS Skyrme submodel. -/
noncomputable def IsFirstSubmodelBogomolnyiPm (σ : ℝ) (d : ℕ) (B γ₀ γd s : ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) : Prop :=
  B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r -
    σ * Real.sqrt (γ₀ / γd) * Real.sqrt (pionMassPotential s (ξ r)) = 0

@[simp]
theorem isFirstSubmodelBogomolnyiPm_iff (σ : ℝ) (d : ℕ) (B γ₀ γd s : ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) :
    IsFirstSubmodelBogomolnyiPm σ d B γ₀ γd s ξ r ↔
      B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r -
        σ * Real.sqrt (γ₀ / γd) * Real.sqrt (pionMassPotential s (ξ r)) = 0 := by
  rfl

/-- Radial Bogomolnyi equation for the first BPS Skyrme submodel (`-` branch). -/
noncomputable def IsFirstSubmodelBogomolnyi (d : ℕ) (B γ₀ γd s : ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) : Prop :=
  B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r -
    Real.sqrt (γ₀ / γd) * Real.sqrt (pionMassPotential s (ξ r)) = 0

@[simp]
theorem isFirstSubmodelBogomolnyi_iff (d : ℕ) (B γ₀ γd s : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    IsFirstSubmodelBogomolnyi d B γ₀ γd s ξ r ↔
      B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r -
        Real.sqrt (γ₀ / γd) * Real.sqrt (pionMassPotential s (ξ r)) = 0 := by
  rfl

/-- Radial rescaling `r ↦ B ^ (-1 / d) * r` for the signed first-submodel Bogomolnyi equation. -/
theorem firstSubmodelBogomolnyiPm_rescaling {σ : ℝ} {d : ℕ} {B γ₀ γd s : ℝ} {ξ : ℝ → ℝ} {r : ℝ}
    (hB : 0 < B) (hd : 1 ≤ d) :
    IsFirstSubmodelBogomolnyiPm σ d B γ₀ γd s ξ r ↔
      IsFirstSubmodelBogomolnyiPm σ d 1 γ₀ γd s (fun ρ ↦ ξ (B ^ (1 / (d : ℝ)) * ρ))
        (B ^ (-(1 / (d : ℝ))) * r) := by
  set c : ℝ := B ^ (1 / (d : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hB _
  have hcinv : B ^ (-(1 / (d : ℝ))) = c⁻¹ := Real.rpow_neg hB.le _
  have hcr : c * (B ^ (-(1 / (d : ℝ))) * r) = r := by
    rw [hcinv, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hderiv : deriv (fun ρ ↦ ξ (c * ρ)) (B ^ (-(1 / (d : ℝ))) * r) = c * deriv ξ r := by
    rw [deriv_comp_mul_left c ξ (B ^ (-(1 / (d : ℝ))) * r), hcr, smul_eq_mul]
  have hdiv : Real.sin (ξ r) / (B ^ (-(1 / (d : ℝ))) * r) = c * (Real.sin (ξ r) / r) := by
    rw [hcinv, div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hcd : c ^ d = B := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast c d, ← Real.rpow_mul hB.le, one_div_mul_cancel hd_ne, Real.rpow_one]
  have hk : 1 * (Real.sin (ξ (c * (B ^ (-(1 / (d : ℝ))) * r))) / (B ^ (-(1 / (d : ℝ))) * r)) ^
      (d - 1) * deriv (fun ρ ↦ ξ (c * ρ)) (B ^ (-(1 / (d : ℝ))) * r) =
      B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r := by
    rw [hcr, hdiv, hderiv, mul_pow, one_mul]
    have hpow : c ^ (d - 1) * c = B := by
      rw [← pow_succ c (d - 1), Nat.sub_add_cancel hd, hcd]
    linear_combination (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r * hpow
  simp only [isFirstSubmodelBogomolnyiPm_iff]; rw [hk, hcr]

/-- Radial rescaling `r ↦ B ^ (-1 / d) * r` for the first-submodel Bogomolnyi equation. -/
theorem firstSubmodelBogomolnyi_rescaling {d : ℕ} {B γ₀ γd s : ℝ} {ξ : ℝ → ℝ} {r : ℝ}
    (hB : 0 < B) (hd : 1 ≤ d) :
    IsFirstSubmodelBogomolnyi d B γ₀ γd s ξ r ↔
      IsFirstSubmodelBogomolnyi d 1 γ₀ γd s (fun ρ ↦ ξ (B ^ (1 / (d : ℝ)) * ρ))
        (B ^ (-(1 / (d : ℝ))) * r) := by
  simpa only [IsFirstSubmodelBogomolnyi, IsFirstSubmodelBogomolnyiPm, one_mul] using
    firstSubmodelBogomolnyiPm_rescaling (σ := 1) hB hd

/-! ### 2. Implicit Hypergeometric Solution and Conservation Law for `s ≠ d` -/

/-- Hypergeometric implicit function for the first submodel when `s ≠ d`. -/
noncomputable def firstSubmodelImplicitNe (d : ℕ) (s θ : ℝ) : ℝ :=
  (Real.sin (θ / 2) ^ ((d : ℝ) - s) / ((d : ℝ) - s)) *
    ordinaryHypergeometric (1 - (d : ℝ) / 2) (((d : ℝ) - s) / 2) ((2 + (d : ℝ) - s) / 2)
      (Real.sin (θ / 2) ^ 2)

@[simp]
theorem firstSubmodelImplicitNe_apply (d : ℕ) (s θ : ℝ) :
    firstSubmodelImplicitNe d s θ =
      (Real.sin (θ / 2) ^ ((d : ℝ) - s) / ((d : ℝ) - s)) *
        ordinaryHypergeometric (1 - (d : ℝ) / 2) (((d : ℝ) - s) / 2) ((2 + (d : ℝ) - s) / 2)
          (Real.sin (θ / 2) ^ 2) := by
  rfl

/-- Incomplete-beta integral representation of `firstSubmodelImplicitNe d s θ` for `s < d` and
`0 ≤ θ < π`. -/
theorem firstSubmodelImplicitNe_eq_integral {d : ℕ} {s : ℝ} (hsd : s < d)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    firstSubmodelImplicitNe d s θ =
      (1 / 2) * ∫ t in (0 : ℝ)..(Real.sin (θ / 2) ^ 2),
        t ^ (((d : ℝ) - s) / 2 - 1) * (1 - t) ^ ((d : ℝ) / 2 - 1) := by
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hx1 : Real.sin (θ / 2) ^ 2 < 1 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2), sq_pos_of_pos hcos_pos]
  have hint := Real.integral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric
    (a := ((d : ℝ) - s) / 2) ((d : ℝ) / 2) (by linarith) (sq_nonneg _) hx1
  have hpow : (Real.sin (θ / 2) ^ 2) ^ (((d : ℝ) - s) / 2) =
      Real.sin (θ / 2) ^ ((d : ℝ) - s) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hsin_nonneg,
      show (2 : ℝ) * (((d : ℝ) - s) / 2) = (d : ℝ) - s by ring]
  have hdiv : ((d : ℝ) - s)⁻¹ = (((d : ℝ) - s) / 2)⁻¹ * (1 / 2) := by
    field_simp [sub_ne_zero.mpr hsd.ne]
  rw [hint, hpow, show ((d : ℝ) - s) / 2 + 1 = (2 + (d : ℝ) - s) / 2 by ring,
    ordinaryHypergeometric_symm (((d : ℝ) - s) / 2) (1 - (d : ℝ) / 2),
    firstSubmodelImplicitNe_apply, div_eq_mul_inv, hdiv]
  ring

private lemma ordinaryHypergeometric_self_eq_one_sub_rpow {b c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) :
    ordinaryHypergeometric c b c x = (1 - x) ^ (-b) := by
  have heul := Real.ordinaryHypergeometric_euler_transform c b hc hx
  have hzero : ordinaryHypergeometric 0 (c - b) c x = 1 := by
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [ascPochhammer_ne_zero_eval_zero ℝ hn]
  rwa [sub_self, hzero, mul_one, zero_sub] at heul

private lemma hasDerivAt_rpow_div_mul_ordinaryHypergeometric {a b x : ℝ}
    (ha : a ≠ 0) (hc : ∀ n : ℕ, (a + 1) + n ≠ 0) (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t : ℝ ↦ (t ^ a / a) * ordinaryHypergeometric b a (a + 1) t)
      (x ^ (a - 1) * (1 - x) ^ (-b)) x := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hx_norm : ‖x‖ < 1 := by simpa only [Real.norm_eq_abs] using hx_abs
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ a / a) (x ^ (a - 1)) x := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).div_const a).congr_deriv ?_
    field_simp [ha]
  refine (h1.mul (hasDerivAt_ordinaryHypergeometric b a hc hx_norm)).congr_deriv ?_
  have hshift : ordinaryHypergeometric (a + 1) b (a + 1) x - ordinaryHypergeometric b a (a + 1) x =
      (b * x / (a + 1)) * ordinaryHypergeometric (b + 1) (a + 1) (a + 2) x := by
    have h := ordinaryHypergeometric_sub_left_one (a + 1) b (hc 0) hx_norm
    simp only [Nat.cast_zero, add_zero, add_sub_cancel_right] at h
    rw [ordinaryHypergeometric_symm a b (a + 1) x, show (a + 1 + 1 : ℝ) = a + 2 by ring,
      ordinaryHypergeometric_symm (a + 1) (b + 1) (a + 2) x] at h
    exact h
  have hcomb : ordinaryHypergeometric b a (a + 1) x +
      (b * x / (a + 1)) * ordinaryHypergeometric (b + 1) (a + 1) (a + 2) x =
      (1 - x) ^ (-b) := by
    linarith [ordinaryHypergeometric_self_eq_one_sub_rpow (b := b) hc hx_abs]
  have hxa : x ^ a = x ^ (a - 1) * x := by
    rw [← Real.rpow_add_one hx.1.ne' (a - 1), sub_add_cancel]
  rw [← hcomb, show a + 1 + 1 = a + 2 by ring, hxa]; field_simp [ha]

/-- Derivative of `firstSubmodelImplicitNe d s` on `(0, π)` when `s ≠ d` and `(2 + d - s) / 2`
is not a non-positive integer. Note that `arXiv:2108.08694v3` line 330 overlooks non-termination
of the `₂F₁` series for odd `d` (`s < d`) and hypergeometric poles `(2 + d - s) / 2 ∈ ℤ_{≤ 0}`
when `s > d`, so the pole-avoidance hypothesis `hc` is required outside `s < d` (see
`README.md` `## Formalization Notes`). -/
theorem hasDerivAt_firstSubmodelImplicitNe {d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hsd : s ≠ d)
    (hc : ∀ n : ℕ, (2 + (d : ℝ) - s) / 2 + n ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (firstSubmodelImplicitNe d s)
      (Real.sin θ ^ (d - 1) / ((2 : ℝ) ^ (d : ℝ) * Real.sin (θ / 2) ^ s)) θ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hx_mem : Real.sin (θ / 2) ^ 2 ∈ Set.Ioo 0 1 :=
    ⟨sq_pos_of_pos hsin_pos, by linarith [Real.sin_sq_add_cos_sq (θ / 2), sq_pos_of_pos hcos_pos]⟩
  set a : ℝ := ((d : ℝ) - s) / 2
  set b : ℝ := 1 - (d : ℝ) / 2
  have ha_ne : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hsd.symm) (by norm_num)
  have hc' : ∀ n : ℕ, (a + 1) + n ≠ 0 := fun n ↦ by
    simpa only [a, show ((d : ℝ) - s) / 2 + 1 = (2 + (d : ℝ) - s) / 2 by ring] using hc n
  have hu : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ 2)
      (Real.sin (θ / 2) * Real.cos (θ / 2)) θ := by
    refine (((Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).pow
      2).congr_deriv ?_
    dsimp only [Function.comp_apply, id_eq]; ring
  have hcomp := ((hasDerivAt_rpow_div_mul_ordinaryHypergeometric (b := b) ha_ne hc' hx_mem).comp
    θ hu).const_mul (1 / 2 : ℝ)
  have heq : firstSubmodelImplicitNe d s =ᶠ[𝓝 θ] fun t : ℝ ↦
      (1 / 2 : ℝ) * (((Real.sin (t / 2) ^ 2) ^ a / a) *
        ordinaryHypergeometric b a (a + 1) (Real.sin (t / 2) ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    have hsin_t : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hpow : (Real.sin (t / 2) ^ 2) ^ a = Real.sin (t / 2) ^ ((d : ℝ) - s) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hsin_t]; dsimp only [a]; ring_nf
    have ha_inv : (1 / 2 : ℝ) * (Real.sin (t / 2) ^ ((d : ℝ) - s) / a) =
        Real.sin (t / 2) ^ ((d : ℝ) - s) / ((d : ℝ) - s) := by
      dsimp only [a]; field_simp [sub_ne_zero.mpr hsd.symm]
    rw [firstSubmodelImplicitNe_apply, hpow,
      show a + 1 = (2 + (d : ℝ) - s) / 2 by ring, ← mul_assoc, ha_inv]
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  have hsin_sq : (Real.sin (θ / 2) ^ 2) ^ (a - 1) = Real.sin (θ / 2) ^ ((m : ℝ) - s - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hsin_pos.le]; dsimp only [a]; push_cast; ring_nf
  have hcos_sq : (1 - Real.sin (θ / 2) ^ 2) ^ (-b) = Real.cos (θ / 2) ^ ((m : ℝ) - 1) := by
    have h1s : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [h1s, ← Real.rpow_two, ← Real.rpow_mul hcos_pos.le]; dsimp only [b]; push_cast; ring_nf
  have hsin_full : Real.sin θ ^ m =
      (2 : ℝ) ^ m * Real.sin (θ / 2) ^ (m : ℝ) * Real.cos (θ / 2) ^ (m : ℝ) := by
    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
    rw [h2, mul_pow, mul_pow, Real.rpow_natCast, Real.rpow_natCast]
  have hsr : Real.sin (θ / 2) ^ ((m : ℝ) - s - 1) * Real.sin (θ / 2) =
      Real.sin (θ / 2) ^ (m : ℝ) / Real.sin (θ / 2) ^ s := by
    rw [← Real.rpow_add_one hsin_pos.ne', ← Real.rpow_sub hsin_pos]; congr 1; ring
  have hcr : Real.cos (θ / 2) ^ ((m : ℝ) - 1) * Real.cos (θ / 2) = Real.cos (θ / 2) ^ (m : ℝ) := by
    rw [← Real.rpow_add_one hcos_pos.ne', sub_add_cancel]
  have h2pow : (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m := by
    rw [Real.rpow_natCast, pow_succ']
  rw [Nat.add_sub_cancel, hsin_sq, hcos_sq, hsin_full, h2pow]
  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsne : Real.sin (θ / 2) ^ s ≠ 0 := (Real.rpow_pos_of_pos hsin_pos _).ne'
  calc
    (1 / 2 : ℝ) * (Real.sin (θ / 2) ^ ((m : ℝ) - s - 1) * Real.cos (θ / 2) ^ ((m : ℝ) - 1) *
        (Real.sin (θ / 2) * Real.cos (θ / 2))) =
        (1 / 2 : ℝ) * (Real.sin (θ / 2) ^ ((m : ℝ) - s - 1) * Real.sin (θ / 2)) *
          (Real.cos (θ / 2) ^ ((m : ℝ) - 1) * Real.cos (θ / 2)) := by ring
    _ = _ := by rw [hsr, hcr]; field_simp [h2ne, hsne]

/-- Derivative of `firstSubmodelImplicitNe d s` on `(0, π)` in the compacton regime `s < d`. -/
theorem hasDerivAt_firstSubmodelImplicitNe_of_lt {d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hsd : s < d)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (firstSubmodelImplicitNe d s)
      (Real.sin θ ^ (d - 1) / ((2 : ℝ) ^ (d : ℝ) * Real.sin (θ / 2) ^ s)) θ :=
  hasDerivAt_firstSubmodelImplicitNe hd hsd.ne (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hθ

private lemma bogomolnyiPm_zero_deriv_eq_zero {d : ℕ} {s γ₀ γd a b : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hξ : DifferentiableOn ℝ ξ (Set.Ioo a b))
    (hξ_range : ∀ r ∈ Set.Ioo a b, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo a b, IsFirstSubmodelBogomolnyiPm 0 d 1 γ₀ γd s ξ r) :
    ∀ r ∈ Set.Ioo a b, deriv ξ r = 0 := by
  have hne : ∀ t ∈ Set.Ioo a b, d = 1 ∨ t ≠ 0 → deriv ξ t = 0 := by
    intro t ht hdt
    have ht_eq := hbog t ht
    rw [isFirstSubmodelBogomolnyiPm_iff, zero_mul, zero_mul, sub_zero, one_mul] at ht_eq
    rcases hdt with rfl | ht0
    · simpa only [Nat.sub_self, pow_zero, one_mul] using ht_eq
    · have hsin_pos : 0 < Real.sin (ξ t) :=
        Real.sin_pos_of_pos_of_lt_pi (hξ_range t ht).1 (hξ_range t ht).2
      have hpow_ne : (Real.sin (ξ t) / t) ^ (d - 1) ≠ 0 :=
        pow_ne_zero _ (div_ne_zero hsin_pos.ne' ht0)
      exact (mul_eq_zero.mp ht_eq).resolve_left hpow_ne
  intro r hr
  by_cases hcond : d = 1 ∨ r ≠ 0
  · exact hne r hr hcond
  · push Not at hcond
    rcases hcond with ⟨_, rfl⟩
    have hconstL : ∃ c₁ : ℝ, ∀ t ∈ Set.Ioo a 0, ξ t = c₁ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ (hξ.differentiableAt
          (isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hr.2⟩)).differentiableWithinAt)
        (fun t ht ↦ hne t ⟨ht.1, ht.2.trans hr.2⟩ (Or.inr ht.2.ne))
    have hconstR : ∃ c₂ : ℝ, ∀ t ∈ Set.Ioo 0 b, ξ t = c₂ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ (hξ.differentiableAt
          (isOpen_Ioo.mem_nhds ⟨hr.1.trans ht.1, ht.2⟩)).differentiableWithinAt)
        (fun t ht ↦ hne t ⟨hr.1.trans ht.1, ht.2⟩ (Or.inr ht.1.ne'))
    obtain ⟨c₁, hc₁⟩ := hconstL
    obtain ⟨c₂, hc₂⟩ := hconstR
    have hcont : ContinuousAt ξ 0 := (hξ.differentiableAt (isOpen_Ioo.mem_nhds hr)).continuousAt
    have hc₁_eq : c₁ = ξ 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT hr.1)
        fun t ht ↦ (hc₁ t ht).symm))
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have hc₂_eq : c₂ = ξ 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr.2)
        fun t ht ↦ (hc₂ t ht).symm))
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have heq : ξ =ᶠ[𝓝 0] fun _ ↦ ξ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · exact (hc₁ t ⟨ht.1, ht0⟩).trans hc₁_eq
      · rfl
      · exact (hc₂ t ⟨ht0, ht.2⟩).trans hc₂_eq
    rw [heq.deriv_eq, deriv_const]

private lemma bogomolnyiPm_radial_deriv_identity {σ : ℝ} {d : ℕ} {s γ₀ γd : ℝ} {ξ : ℝ → ℝ}
    {r : ℝ} (hd : 1 ≤ d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) (hξ_mem : ξ r ∈ Set.Ioo 0 Real.pi)
    (hcond : d = 1 ∨ σ ≠ 0 ∨ r ≠ 0)
    (hbog : IsFirstSubmodelBogomolnyiPm σ d 1 γ₀ γd s ξ r) :
    (Real.sin (ξ r) ^ (d - 1) / ((2 : ℝ) ^ (d : ℝ) * Real.sin (ξ r / 2) ^ s)) * deriv ξ r =
      σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) *
        ((d : ℝ) * (r / 2) ^ (d - 1) * (1 / 2)) := by
  have hsin2_pos : 0 < Real.sin (ξ r / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hξ_mem.1]) (by linarith [hξ_mem.2, Real.pi_pos])
  have hsin_pos : 0 < Real.sin (ξ r) := Real.sin_pos_of_pos_of_lt_pi hξ_mem.1 hξ_mem.2
  have hpot := (pionMassPotential_eq_two_pow_mul_sin_rpow s (ξ r) hsin2_pos.le).2
  rw [isFirstSubmodelBogomolnyiPm_iff, one_mul, hpot] at hbog
  have hbog_eq : (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r =
      σ * Real.sqrt (γ₀ / γd) * ((2 : ℝ) ^ (s / 2) * Real.sin (ξ r / 2) ^ s) := by linarith
  have hderiv_ξ : deriv ξ r =
      σ * Real.sqrt (γ₀ / γd) * ((2 : ℝ) ^ (s / 2) * Real.sin (ξ r / 2) ^ s) *
        (r / Real.sin (ξ r)) ^ (d - 1) := by
    by_cases hd1 : d = 1
    · subst hd1; simpa using hbog_eq
    · have hσr : σ ≠ 0 ∨ r ≠ 0 := hcond.resolve_left hd1
      have hr_ne : r ≠ 0 := by
        rcases hσr with hσ | hr0
        · rintro rfl
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : d - 1 ≠ 0) with ⟨k, hk⟩
          rw [hk, div_zero, zero_pow (Nat.succ_ne_zero k), zero_mul] at hbog_eq
          have hpos : 0 < Real.sqrt (γ₀ / γd) *
              ((2 : ℝ) ^ (s / 2) * Real.sin (ξ 0 / 2) ^ s) :=
            mul_pos (Real.sqrt_pos.mpr (div_pos hγ₀ hγd))
              (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hsin2_pos _))
          have hmul : σ * (Real.sqrt (γ₀ / γd) *
              ((2 : ℝ) ^ (s / 2) * Real.sin (ξ 0 / 2) ^ s)) = 0 := by linarith
          exact hσ ((mul_eq_zero.mp hmul).resolve_right hpos.ne')
        · exact hr0
      calc
        deriv ξ r = ((Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) *
            (r / Real.sin (ξ r)) ^ (d - 1) := by
          rw [div_pow, div_pow]; field_simp [hsin_pos.ne', hr_ne]
        _ = _ := by rw [hbog_eq]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_const : Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (d : ℝ) =
      (2 : ℝ) ^ (s / 2) * Real.sqrt (γ₀ / γd) := by
    have h2s : Real.sqrt ((2 : ℝ) ^ s) = (2 : ℝ) ^ (s / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), show s * (1 / 2) = s / 2 by ring]
    rw [show (2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd) = ((2 : ℝ) ^ s * (γ₀ / γd)) / (d : ℝ) ^ 2 by
        ring,
      Real.sqrt_div (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (div_nonneg hγ₀.le hγd.le))
        ((d : ℝ) ^ 2),
      Real.sqrt_sq hd_pos.le, div_mul_cancel₀ _ hd_pos.ne',
      Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _), h2s]
  have hd_eq : (2 : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ (d - 1) * 2 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
    rw [Real.rpow_natCast, Nat.add_sub_cancel, pow_succ]
  have hrad_simp : σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) *
      ((d : ℝ) * (r / 2) ^ (d - 1) * (1 / 2)) =
      σ * ((2 : ℝ) ^ (s / 2) * Real.sqrt (γ₀ / γd)) * r ^ (d - 1) / (2 : ℝ) ^ (d : ℝ) := by
    rw [div_pow, hd_eq]
    linear_combination σ * (r ^ (d - 1) / ((2 : ℝ) ^ (d - 1) * 2)) * hsqrt_const
  rw [hderiv_ξ, hrad_simp, div_pow]
  have h2d_ne : (2 : ℝ) ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hsins_ne : Real.sin (ξ r / 2) ^ s ≠ 0 := (Real.rpow_pos_of_pos hsin2_pos _).ne'
  field_simp [h2d_ne, hsins_ne, hsin_pos.ne']

/-- Conservation law along signed unit-charge Bogomolnyi solutions for `s ≠ d` and
`(2 + d - s) / 2 ∉ -ℕ`. Because `arXiv:2108.08694v3` line 330 overlooks non-termination for odd
`d` (`s < d`) and hypergeometric poles `(2 + d - s) / 2 ∈ ℤ_{≤ 0}` when `s > d`, the
pole-avoidance hypothesis `hc` is required outside `s < d` (see `README.md`). -/
theorem firstSubmodelImplicitNe_const_of_bogomolnyiPm {σ : ℝ} {d : ℕ} {s γ₀ γd a b : ℝ}
    {ξ : ℝ → ℝ} (hd : 1 ≤ d) (hsd : s ≠ d) (hc : ∀ n : ℕ, (2 + (d : ℝ) - s) / 2 + n ≠ 0)
    (hγ₀ : 0 < γ₀) (hγd : 0 < γd)
    (hξ : DifferentiableOn ℝ ξ (Set.Ioo a b))
    (hξ_range : ∀ r ∈ Set.Ioo a b, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo a b, IsFirstSubmodelBogomolnyiPm σ d 1 γ₀ γd s ξ r) :
    (∀ r ∈ Set.Ioo a b, deriv (fun t : ℝ ↦ firstSubmodelImplicitNe d s (ξ t) -
        σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d) r = 0) ∧
      ∃ c_d : ℝ, ∀ r ∈ Set.Ioo a b, firstSubmodelImplicitNe d s (ξ r) -
        σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (r / 2) ^ d = c_d := by
  have hhas : ∀ r ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ firstSubmodelImplicitNe d s (ξ t) -
      σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d) 0 r := by
    intro r hr
    have hImp := (hasDerivAt_firstSubmodelImplicitNe hd hsd hc (hξ_range r hr)).comp r
      (hξ.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hRad : HasDerivAt
        (fun t : ℝ ↦ σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d)
        (σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) *
          ((d : ℝ) * (r / 2) ^ (d - 1) * (1 / 2))) r :=
      (((hasDerivAt_id r).div_const 2).pow d).const_mul _
    refine (hImp.sub hRad).congr_deriv (sub_eq_zero.mpr ?_)
    by_cases hσ : σ = 0
    · subst hσ
      have hdz := bogomolnyiPm_zero_deriv_eq_zero hd hξ hξ_range hbog r hr
      simp [hdz]
    · exact bogomolnyiPm_radial_deriv_identity hd hγ₀ hγd (hξ_range r hr) (Or.inr (Or.inl hσ))
        (hbog r hr)
  refine ⟨fun r hr ↦ (hhas r hr).deriv, ?_⟩
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hhas r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hhas r hr).deriv)

/-- Conservation law along unit-charge Bogomolnyi solutions for `s ≠ d` and
`(2 + d - s) / 2 ∉ -ℕ`. Because `arXiv:2108.08694v3` line 330 overlooks non-termination for odd
`d` (`s < d`) and hypergeometric poles `(2 + d - s) / 2 ∈ ℤ_{≤ 0}` when `s > d`, the
pole-avoidance hypothesis `hc` is required outside `s < d` (see `README.md`). -/
theorem firstSubmodelImplicitNe_const_of_bogomolnyi {d : ℕ} {s γ₀ γd a b : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hsd : s ≠ d) (hc : ∀ n : ℕ, (2 + (d : ℝ) - s) / 2 + n ≠ 0)
    (hγ₀ : 0 < γ₀) (hγd : 0 < γd)
    (hξ : DifferentiableOn ℝ ξ (Set.Ioo a b))
    (hξ_range : ∀ r ∈ Set.Ioo a b, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo a b, IsFirstSubmodelBogomolnyi d 1 γ₀ γd s ξ r) :
    (∀ r ∈ Set.Ioo a b, deriv (fun t : ℝ ↦ firstSubmodelImplicitNe d s (ξ t) -
        Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d) r = 0) ∧
      ∃ c_d : ℝ, ∀ r ∈ Set.Ioo a b, firstSubmodelImplicitNe d s (ξ r) -
        Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (r / 2) ^ d = c_d := by
  simpa only [one_mul] using firstSubmodelImplicitNe_const_of_bogomolnyiPm (σ := 1) hd hsd hc
    hγ₀ hγd hξ hξ_range (fun r hr ↦ by
      simpa only [isFirstSubmodelBogomolnyiPm_iff, isFirstSubmodelBogomolnyi_iff, one_mul] using
        hbog r hr)

/-- Compacton-regime specialization (`s < d`) of `firstSubmodelImplicitNe_const_of_bogomolnyiPm`.
-/
theorem firstSubmodelImplicitNe_const_of_bogomolnyiPm_of_lt {σ : ℝ} {d : ℕ} {s γ₀ γd a b : ℝ}
    {ξ : ℝ → ℝ} (hd : 1 ≤ d) (hsd : s < d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd)
    (hξ : DifferentiableOn ℝ ξ (Set.Ioo a b))
    (hξ_range : ∀ r ∈ Set.Ioo a b, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo a b, IsFirstSubmodelBogomolnyiPm σ d 1 γ₀ γd s ξ r) :
    (∀ r ∈ Set.Ioo a b, deriv (fun t : ℝ ↦ firstSubmodelImplicitNe d s (ξ t) -
        σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d) r = 0) ∧
      ∃ c_d : ℝ, ∀ r ∈ Set.Ioo a b, firstSubmodelImplicitNe d s (ξ r) -
        σ * Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (r / 2) ^ d = c_d :=
  firstSubmodelImplicitNe_const_of_bogomolnyiPm hd hsd.ne
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hγ₀ hγd hξ hξ_range hbog

/-- Compacton-regime specialization (`s < d`) of `firstSubmodelImplicitNe_const_of_bogomolnyi`. -/
theorem firstSubmodelImplicitNe_const_of_bogomolnyi_of_lt {d : ℕ} {s γ₀ γd a b : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hsd : s < d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd)
    (hξ : DifferentiableOn ℝ ξ (Set.Ioo a b))
    (hξ_range : ∀ r ∈ Set.Ioo a b, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo a b, IsFirstSubmodelBogomolnyi d 1 γ₀ γd s ξ r) :
    (∀ r ∈ Set.Ioo a b, deriv (fun t : ℝ ↦ firstSubmodelImplicitNe d s (ξ t) -
        Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d) r = 0) ∧
      ∃ c_d : ℝ, ∀ r ∈ Set.Ioo a b, firstSubmodelImplicitNe d s (ξ r) -
        Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) * (r / 2) ^ d = c_d :=
  firstSubmodelImplicitNe_const_of_bogomolnyi hd hsd.ne
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hγ₀ hγd hξ hξ_range hbog

/-! ### 3. Implicit Hypergeometric Solution and Conservation Law for `s = d` -/

/-- Hypergeometric implicit function for the first submodel when `s = d`. -/
noncomputable def firstSubmodelImplicitEq (d : ℕ) (θ : ℝ) : ℝ :=
  (Real.cos (θ / 2) ^ d / (d : ℝ)) *
    ordinaryHypergeometric 1 ((d : ℝ) / 2) ((2 + (d : ℝ)) / 2) (Real.cos (θ / 2) ^ 2)

@[simp]
theorem firstSubmodelImplicitEq_apply (d : ℕ) (θ : ℝ) :
    firstSubmodelImplicitEq d θ =
      (Real.cos (θ / 2) ^ d / (d : ℝ)) *
        ordinaryHypergeometric 1 ((d : ℝ) / 2) ((2 + (d : ℝ)) / 2) (Real.cos (θ / 2) ^ 2) := by
  rfl

/-- Incomplete-beta integral representation of `firstSubmodelImplicitEq d θ` for `1 ≤ d` and
`0 < θ ≤ π`. -/
theorem firstSubmodelImplicitEq_eq_integral {d : ℕ} (hd : 1 ≤ d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    firstSubmodelImplicitEq d θ =
      (1 / 2) * ∫ t in (0 : ℝ)..(Real.cos (θ / 2) ^ 2),
        t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ ((0 : ℝ) - 1) := by
  have hcos_nonneg : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hx1 : Real.cos (θ / 2) ^ 2 < 1 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2), sq_pos_of_pos hsin_pos]
  have hint := Real.integral_rpow_mul_one_sub_rpow_eq_one_sub_rpow_mul_ordinaryHypergeometric
    (0 : ℝ) (by positivity : 0 < (d : ℝ) / 2) (sq_nonneg _) hx1
  have hpow : (Real.cos (θ / 2) ^ 2) ^ ((d : ℝ) / 2) = Real.cos (θ / 2) ^ d := by
    rw [← Real.rpow_two, ← Real.rpow_mul hcos_nonneg, ← Real.rpow_natCast,
      show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring]
  rw [hint, hpow, Real.rpow_zero, mul_one, add_zero,
    show (d : ℝ) / 2 + 1 = (2 + (d : ℝ)) / 2 by ring,
    ordinaryHypergeometric_symm ((d : ℝ) / 2) 1, firstSubmodelImplicitEq_apply]
  ring

/-- Derivative of `firstSubmodelImplicitEq d` on `(0, π)` for `1 ≤ d`. -/
theorem hasDerivAt_firstSubmodelImplicitEq {d : ℕ} (hd : 1 ≤ d)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (firstSubmodelImplicitEq d)
      (-(Real.sin θ ^ (d - 1) / ((2 : ℝ) ^ (d : ℝ) * Real.sin (θ / 2) ^ d))) θ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  set x : ℝ := Real.cos (θ / 2) ^ 2
  have hx_mem : x ∈ Set.Ioo 0 1 :=
    ⟨sq_pos_of_pos hcos_pos, by linarith [Real.sin_sq_add_cos_sq (θ / 2), sq_pos_of_pos hsin_pos]⟩
  set g : ℝ → ℝ := fun t ↦ t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ ((0 : ℝ) - 1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hg_int : IntervalIntegrable g volume 0 x := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    rw [uIcc_of_le hx_mem.1.le] at ht; linarith [ht.2, hx_mem.2]
  have hg_cont : ContinuousAt g x :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hx_mem.1.ne')).mul
      ((Real.continuousAt_rpow_const _ _ (Or.inl (sub_ne_zero_of_ne hx_mem.2.ne'))).comp
        (continuousAt_const.sub continuousAt_id))
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).stronglyMeasurableAtFilter
  have hu : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) ^ 2)
      (-(Real.sin (θ / 2) * Real.cos (θ / 2))) θ := by
    refine (((Real.hasDerivAt_cos (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).pow
      2).congr_deriv ?_
    dsimp only [Function.comp_apply, id_eq]; ring
  have hcomp :=
    ((intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_cont).comp θ hu).const_mul
      (1 / 2 : ℝ)
  have heq : firstSubmodelImplicitEq d =ᶠ[𝓝 θ]
      fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(Real.cos (t / 2) ^ 2), g u := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact firstSubmodelImplicitEq_eq_integral hd ht.1 ht.2.le
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  have hcos_sq : (Real.cos (θ / 2) ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2 - 1) =
      Real.cos (θ / 2) ^ ((m : ℝ) - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hcos_pos.le]; push_cast; ring_nf
  have hsin_sq : (1 - Real.cos (θ / 2) ^ 2) ^ ((0 : ℝ) - 1) = Real.sin (θ / 2) ^ (-2 : ℝ) := by
    have h1c : 1 - Real.cos (θ / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [h1c, ← Real.rpow_two, ← Real.rpow_mul hsin_pos.le]; ring_nf
  have hsin_full : Real.sin θ ^ m =
      (2 : ℝ) ^ m * Real.sin (θ / 2) ^ (m : ℝ) * Real.cos (θ / 2) ^ (m : ℝ) := by
    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
    rw [h2, mul_pow, mul_pow, Real.rpow_natCast, Real.rpow_natCast]
  have hcr : Real.cos (θ / 2) ^ ((m : ℝ) - 1) * Real.cos (θ / 2) = Real.cos (θ / 2) ^ (m : ℝ) := by
    rw [← Real.rpow_add_one hcos_pos.ne', sub_add_cancel]
  have hsr : Real.sin (θ / 2) ^ (-2 : ℝ) * Real.sin (θ / 2) = (Real.sin (θ / 2))⁻¹ := by
    rw [← Real.rpow_add_one hsin_pos.ne', show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]
  have h2pow : (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m := by
    rw [Real.rpow_natCast, pow_succ']
  dsimp only [Function.comp_apply, g, x]
  rw [hcos_sq, hsin_sq, Nat.add_sub_cancel, hsin_full, h2pow, pow_succ (Real.sin (θ / 2)) m,
    ← Real.rpow_natCast (Real.sin (θ / 2)) m]
  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsm_ne : Real.sin (θ / 2) ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hsin_pos _).ne'
  calc
    (1 / 2 : ℝ) * (Real.cos (θ / 2) ^ ((m : ℝ) - 1) * Real.sin (θ / 2) ^ (-2 : ℝ) *
        -(Real.sin (θ / 2) * Real.cos (θ / 2))) =
        -(1 / 2 : ℝ) * (Real.cos (θ / 2) ^ ((m : ℝ) - 1) * Real.cos (θ / 2)) *
          (Real.sin (θ / 2) ^ (-2 : ℝ) * Real.sin (θ / 2)) := by ring
    _ = _ := by rw [hcr, hsr]; field_simp [h2ne, hsm_ne, hsin_pos.ne']

/-- Conservation law along signed unit-charge Bogomolnyi solutions for `s = d` (noting the `+ σ`
sign, reversed relative to eq. (18') of the source due to the `-` sign in
`hasDerivAt_firstSubmodelImplicitEq`). -/
theorem firstSubmodelImplicitEq_const_of_bogomolnyiPm {σ : ℝ} {d : ℕ} {γ₀ γd a b : ℝ}
    {ξ : ℝ → ℝ} (hd : 1 ≤ d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd)
    (hξ : DifferentiableOn ℝ ξ (Set.Ioo a b))
    (hξ_range : ∀ r ∈ Set.Ioo a b, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo a b, IsFirstSubmodelBogomolnyiPm σ d 1 γ₀ γd d ξ r) :
    (∀ r ∈ Set.Ioo a b, deriv (fun t : ℝ ↦ firstSubmodelImplicitEq d (ξ t) +
        σ * Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d) r = 0) ∧
      ∃ c'_d : ℝ, ∀ r ∈ Set.Ioo a b, firstSubmodelImplicitEq d (ξ r) +
        σ * Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γd)) * (r / 2) ^ d = c'_d := by
  have hhas : ∀ r ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ firstSubmodelImplicitEq d (ξ t) +
      σ * Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d) 0 r := by
    intro r hr
    have hImp := (hasDerivAt_firstSubmodelImplicitEq hd (hξ_range r hr)).comp r
      (hξ.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hRad : HasDerivAt
        (fun t : ℝ ↦ σ * Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d)
        (σ * Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γd)) *
          ((d : ℝ) * (r / 2) ^ (d - 1) * (1 / 2))) r :=
      (((hasDerivAt_id r).div_const 2).pow d).const_mul _
    refine (hImp.add hRad).congr_deriv ?_
    by_cases hσ : σ = 0
    · subst hσ
      have hdz := bogomolnyiPm_zero_deriv_eq_zero hd hξ hξ_range hbog r hr
      simp [hdz]
    · have hid := bogomolnyiPm_radial_deriv_identity (s := (d : ℝ)) hd hγ₀ hγd
        (hξ_range r hr) (Or.inr (Or.inl hσ)) (hbog r hr)
      rw [Real.rpow_natCast (Real.sin (ξ r / 2)) d, Real.rpow_natCast (2 : ℝ) d] at hid
      rw [Real.rpow_natCast (2 : ℝ) d]
      linarith
  refine ⟨fun r hr ↦ (hhas r hr).deriv, ?_⟩
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hhas r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hhas r hr).deriv)

/-- Conservation law along unit-charge Bogomolnyi solutions for `s = d`. -/
theorem firstSubmodelImplicitEq_const_of_bogomolnyi {d : ℕ} {γ₀ γd a b : ℝ} {ξ : ℝ → ℝ}
    (hd : 1 ≤ d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd)
    (hξ : DifferentiableOn ℝ ξ (Set.Ioo a b))
    (hξ_range : ∀ r ∈ Set.Ioo a b, ξ r ∈ Set.Ioo 0 Real.pi)
    (hbog : ∀ r ∈ Set.Ioo a b, IsFirstSubmodelBogomolnyi d 1 γ₀ γd d ξ r) :
    (∀ r ∈ Set.Ioo a b, deriv (fun t : ℝ ↦ firstSubmodelImplicitEq d (ξ t) +
        Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γd)) * (t / 2) ^ d) r = 0) ∧
      ∃ c'_d : ℝ, ∀ r ∈ Set.Ioo a b, firstSubmodelImplicitEq d (ξ r) +
        Real.sqrt ((2 : ℝ) ^ d * γ₀ / ((d : ℝ) ^ 2 * γd)) * (r / 2) ^ d = c'_d := by
  simpa only [one_mul] using firstSubmodelImplicitEq_const_of_bogomolnyiPm (σ := 1) hd
    hγ₀ hγd hξ hξ_range (fun r hr ↦ by
      simpa only [isFirstSubmodelBogomolnyiPm_iff, isFirstSubmodelBogomolnyi_iff, one_mul] using
        hbog r hr)

/-! ### 4. Compacton Cutoff Radius and Large-Dimension Asymptotics -/

/-- Exact compacton cutoff radius for `0 < s < d`. -/
noncomputable def firstSubmodelCutoffRadius (d : ℕ) (γ₀ γd s : ℝ) : ℝ :=
  2 * (((d : ℝ) / ((d : ℝ) - s)) * Real.sqrt (γd / ((2 : ℝ) ^ s * γ₀)) *
    (Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((2 + (d : ℝ) - s) / 2) /
      Real.Gamma ((d : ℝ) - s / 2))) ^ (1 / (d : ℝ))

@[simp]
theorem firstSubmodelCutoffRadius_apply (d : ℕ) (γ₀ γd s : ℝ) :
    firstSubmodelCutoffRadius d γ₀ γd s =
      2 * (((d : ℝ) / ((d : ℝ) - s)) * Real.sqrt (γd / ((2 : ℝ) ^ s * γ₀)) *
        (Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((2 + (d : ℝ) - s) / 2) /
          Real.Gamma ((d : ℝ) - s / 2))) ^ (1 / (d : ℝ)) := by
  rfl

/-- Positivity of `firstSubmodelCutoffRadius d γ₀ γd s` for `1 ≤ d`, `s < d`, `0 < γ₀`, `0 < γd`.
-/
theorem firstSubmodelCutoffRadius_pos {d : ℕ} {γ₀ γd s : ℝ}
    (hd : 1 ≤ d) (hsd : s < d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) :
    0 < firstSubmodelCutoffRadius d γ₀ γd s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbase : 0 < ((d : ℝ) / ((d : ℝ) - s)) * Real.sqrt (γd / ((2 : ℝ) ^ s * γ₀)) *
      (Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((2 + (d : ℝ) - s) / 2) /
        Real.Gamma ((d : ℝ) - s / 2)) :=
    mul_pos (mul_pos (div_pos hd_pos (sub_pos.mpr hsd))
      (Real.sqrt_pos.mpr (div_pos hγd (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hγ₀))))
      (div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
  rw [firstSubmodelCutoffRadius_apply]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hbase _)

/-- Exact evaluation at `θ = π` matching the compacton cutoff radius via Gauss's summation. -/
theorem firstSubmodelImplicitNe_pi_eq_cutoff {d : ℕ} {γ₀ γd s : ℝ}
    (hd : 1 ≤ d) (hsd : s < d) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) :
    firstSubmodelImplicitNe d s Real.pi =
      Real.sqrt ((2 : ℝ) ^ s * γ₀ / ((d : ℝ) ^ 2 * γd)) *
        (firstSubmodelCutoffRadius d γ₀ γd s / 2) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgauss := (Real.hasSum_ordinaryHypergeometricCoefficient_of_pos
    (by linarith : 0 < ((d : ℝ) - s) / 2)
    (by linarith : ((d : ℝ) - s) / 2 < (2 + (d : ℝ) - s) / 2)
    (by linarith : 0 < (2 + (d : ℝ) - s) / 2 - ((d : ℝ) - s) / 2 - (1 - (d : ℝ) / 2))).tsum_eq
  have h2F1 : ordinaryHypergeometric (1 - (d : ℝ) / 2) (((d : ℝ) - s) / 2)
      ((2 + (d : ℝ) - s) / 2) 1 =
      Real.Gamma ((2 + (d : ℝ) - s) / 2) * Real.Gamma ((d : ℝ) / 2) /
        Real.Gamma ((d : ℝ) - s / 2) := by
    rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_eq_tsum]; dsimp only
    simp only [one_pow, smul_eq_mul, mul_one]
    rw [hgauss, show (2 + (d : ℝ) - s) / 2 - ((d : ℝ) - s) / 2 - (1 - (d : ℝ) / 2) =
        (d : ℝ) / 2 by ring,
      show (2 + (d : ℝ) - s) / 2 - ((d : ℝ) - s) / 2 = 1 by ring,
      show (2 + (d : ℝ) - s) / 2 - (1 - (d : ℝ) / 2) = (d : ℝ) - s / 2 by ring,
      Real.Gamma_one, one_mul]
  set M : ℝ := ((d : ℝ) / ((d : ℝ) - s)) * Real.sqrt (γd / ((2 : ℝ) ^ s * γ₀)) *
    (Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((2 + (d : ℝ) - s) / 2) /
      Real.Gamma ((d : ℝ) - s / 2))
  have hM_nonneg : 0 ≤ M := mul_nonneg
    (mul_nonneg (div_nonneg hd_pos.le (by linarith)) (Real.sqrt_nonneg _))
    (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hr_pow : (firstSubmodelCutoffRadius d γ₀ γd s / 2) ^ d = M := by
    rw [show firstSubmodelCutoffRadius d γ₀ γd s / 2 = M ^ (1 / (d : ℝ)) by
        rw [firstSubmodelCutoffRadius_apply]; ring,
      ← Real.rpow_natCast (M ^ (1 / (d : ℝ))) d, ← Real.rpow_mul hM_nonneg,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  rw [firstSubmodelImplicitNe_apply, Real.sin_pi_div_two, one_pow, Real.one_rpow, h2F1, hr_pow]
  have hA_pos : 0 < (2 : ℝ) ^ s * γ₀ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hγ₀
  dsimp only [M]
  rw [Real.sqrt_div hA_pos.le ((d : ℝ) ^ 2 * γd), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hd_pos.le, Real.sqrt_div hγd.le ((2 : ℝ) ^ s * γ₀)]
  field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hγd).ne']

/-- Beta-function and Euler-integral representation of `firstSubmodelCutoffRadius d γ₀ γd s`. -/
theorem firstSubmodelCutoffRadius_eq_beta_integral {d : ℕ} {γ₀ γd s : ℝ}
    (hd : 1 ≤ d) (hsd : s < d) :
    firstSubmodelCutoffRadius d γ₀ γd s =
      2 * (((d : ℝ) / ((d : ℝ) - s)) * Real.sqrt (γd / ((2 : ℝ) ^ s * γ₀)) *
        ((d : ℝ) - s / 2) *
        ∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2)) ^
        (1 / (d : ℝ)) := by
  set u : ℝ := (d : ℝ) - s / 2
  have hu : u ≠ 0 := by dsimp only [u]; linarith
  have hGne : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos (by dsimp only [u]; linarith)).ne'
  have hsum : (d : ℝ) / 2 + (((d : ℝ) - s) / 2 + 1) = u + 1 := by dsimp only [u]; ring
  have hG : Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((2 + (d : ℝ) - s) / 2) / Real.Gamma u =
      u * ProbabilityTheory.beta ((d : ℝ) / 2) (((d : ℝ) - s) / 2 + 1) := by
    rw [ProbabilityTheory.beta, hsum, Real.Gamma_add_one hu,
      show (2 + (d : ℝ) - s) / 2 = ((d : ℝ) - s) / 2 + 1 by ring]
    field_simp [hu, hGne]
  have hd2 : 0 < (d : ℝ) / 2 := by positivity
  have hds2 : 0 < ((d : ℝ) - s) / 2 + 1 := by linarith
  have hint : ProbabilityTheory.beta ((d : ℝ) / 2) (((d : ℝ) - s) / 2 + 1) =
      ∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2) := by
    simpa only [add_sub_cancel_right] using (TauCeti.integral_rpow_mul_one_sub_rpow hd2 hds2).symm
  rw [firstSubmodelCutoffRadius_apply, show (d : ℝ) - s / 2 = u from rfl, hG, hint]; ring_nf

private lemma tendsto_cutoff_prefactor_rpow_atTop {s γ₀ γd : ℝ}
    (hs : 0 < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) :
    Tendsto (fun d : ℕ ↦ (((d : ℝ) / ((d : ℝ) - s)) *
        Real.sqrt (γd / ((2 : ℝ) ^ s * γ₀)) * ((d : ℝ) - s / 2)) ^ (1 / (d : ℝ)))
      atTop (𝓝 1) := by
  set K : ℝ := Real.sqrt (γd / ((2 : ℝ) ^ s * γ₀))
  have hK_pos : 0 < K :=
    Real.sqrt_pos.mpr (div_pos hγd (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hγ₀))
  have hinv : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hK_lim : Tendsto (fun d : ℕ ↦ K ^ ((1 : ℝ) / (d : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hK_pos.ne' (b := 0)).tendsto.comp hinv
  have h2K_lim : Tendsto (fun d : ℕ ↦ (2 * K) ^ ((1 : ℝ) / (d : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (mul_pos (by norm_num) hK_pos).ne' (b := 0)).tendsto.comp hinv
  have hupper_lim : Tendsto
      (fun d : ℕ ↦ (2 * K) ^ ((1 : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_one] using
      h2K_lim.mul (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop)
  have hbound : ∀ᶠ d : ℕ in atTop,
      K ^ ((1 : ℝ) / (d : ℝ)) ≤
        (((d : ℝ) / ((d : ℝ) - s)) * K * ((d : ℝ) - s / 2)) ^ ((1 : ℝ) / (d : ℝ)) ∧
      (((d : ℝ) / ((d : ℝ) - s)) * K * ((d : ℝ) - s / 2)) ^ ((1 : ℝ) / (d : ℝ)) ≤
        (2 * K) ^ ((1 : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 * s + 2))] with d hd_ceil
    have hd_real : 2 * s + 2 ≤ (d : ℝ) := Nat.ceil_le.mp hd_ceil
    have hd_pos : (0 : ℝ) < d := by linarith
    have hexp_nn : (0 : ℝ) ≤ 1 / (d : ℝ) := div_nonneg zero_le_one hd_pos.le
    have hds_pos : 0 < (d : ℝ) - s := by linarith
    have hratio_ge : 1 ≤ (d : ℝ) / ((d : ℝ) - s) := (one_le_div hds_pos).mpr (by linarith)
    have hratio_le : (d : ℝ) / ((d : ℝ) - s) ≤ 2 := (div_le_iff₀ hds_pos).mpr (by linarith)
    have hlow : K ≤ ((d : ℝ) / ((d : ℝ) - s)) * K * ((d : ℝ) - s / 2) := by
      have h1 : K ≤ ((d : ℝ) / ((d : ℝ) - s)) * K := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio_ge hK_pos.le
      have h2 : (1 : ℝ) ≤ (d : ℝ) - s / 2 := by linarith
      simpa only [mul_one] using mul_le_mul h1 h2 zero_le_one
        (mul_nonneg (div_nonneg hd_pos.le hds_pos.le) hK_pos.le)
    have hhigh : ((d : ℝ) / ((d : ℝ) - s)) * K * ((d : ℝ) - s / 2) ≤ (2 * K) * (d : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hratio_le hK_pos.le)
        (by linarith) (by linarith) (mul_nonneg zero_le_two hK_pos.le)
    refine ⟨Real.rpow_le_rpow hK_pos.le hlow hexp_nn, ?_⟩
    calc
      (((d : ℝ) / ((d : ℝ) - s)) * K * ((d : ℝ) - s / 2)) ^ ((1 : ℝ) / (d : ℝ)) ≤
          ((2 * K) * (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow
          (mul_nonneg (mul_nonneg (div_nonneg hd_pos.le hds_pos.le) hK_pos.le) (by linarith))
          hhigh hexp_nn
      _ = (2 * K) ^ ((1 : ℝ) / (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
        rw [Real.mul_rpow (mul_nonneg zero_le_two hK_pos.le) hd_pos.le]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hK_lim hupper_lim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma beta_integrand_split {d : ℕ} {s t : ℝ} (hs : 0 < s) (hd : s + 2 < (d : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2) =
      (t * (1 - t)) ^ ((d : ℝ) / 2 - 1 - s / 2) * (t ^ (s / 2) * (1 - t)) := by
  set q : ℝ := (d : ℝ) / 2 - 1 - s / 2
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have ht_pow : t ^ ((d : ℝ) / 2 - 1) = t ^ q * t ^ (s / 2) := by
    rw [← Real.rpow_add' ht0 (by dsimp only [q]; linarith)]; congr 1; dsimp only [q]; ring
  have h1t_pow : (1 - t) ^ (((d : ℝ) - s) / 2) = (1 - t) ^ q * (1 - t) := by
    rw [← Real.rpow_add_one' h1t (by dsimp only [q]; linarith)]; congr 1; dsimp only [q]; ring
  rw [ht_pow, h1t_pow, Real.mul_rpow ht0 h1t]; ring

private lemma tendsto_beta_integral_rpow_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun d : ℕ ↦
        (∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2)) ^
          (1 / (d : ℝ)))
      atTop (𝓝 (1 / 2)) := by
  set I : ℕ → ℝ := fun d ↦
    ∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2)
  set q : ℕ → ℝ := fun d ↦ (d : ℝ) / 2 - 1 - s / 2
  have hq_div : Tendsto (fun d : ℕ ↦ q d / (d : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hsub := tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun d : ℕ ↦ (1 + s / 2) / (d : ℝ)) atTop (𝓝 0))
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [q]; field_simp [hd_ne]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_sqrt : ContinuousAt (fun δ : ℝ ↦ Real.sqrt (1 / 4 - δ ^ 2)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2))
  have hsqrt4 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, Real.sqrt_mul_self (by norm_num)]
  rw [ContinuousAt, show Real.sqrt (1 / 4 - (0 : ℝ) ^ 2) = 1 / 2 by
      rw [sq, mul_zero, sub_zero, hsqrt4],
    Metric.tendsto_nhds_nhds] at hcont_sqrt
  obtain ⟨η, hη_pos, hη⟩ := hcont_sqrt (ε / 2) (by positivity)
  set δ : ℝ := min (η / 2) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 8 := min_le_right _ _
  have hδ_sqrt : 1 / 2 - ε / 2 < Real.sqrt (1 / 4 - δ ^ 2) := by
    have hdist : dist δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h := hη hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith [h.2]
  have hbase_pos : 0 < 1 / 4 - δ ^ 2 := by nlinarith
  set cδ : ℝ := (2 * δ) * ((1 / 4 : ℝ) ^ (s / 2) * (1 / 4))
  have hcδ_pos : 0 < cδ := by positivity
  have hinv_lim : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_lim : Tendsto
      (fun d : ℕ ↦ cδ ^ ((1 : ℝ) / (d : ℝ)) * (1 / 4 - δ ^ 2) ^ (q d / (d : ℝ))) atTop
      (𝓝 (Real.sqrt (1 / 4 - δ ^ 2))) := by
    have hc_lim := (Real.continuousAt_const_rpow hcδ_pos.ne' (b := 0)).tendsto.comp hinv_lim
    have hb_lim := (Real.continuousAt_const_rpow hbase_pos.ne' (b := 1 / 2)).tendsto.comp hq_div
    have hmul := hc_lim.mul hb_lim
    simp only [Function.comp_def, Real.rpow_zero, one_mul] at hmul
    simpa only [Real.sqrt_eq_rpow] using hmul
  have hhigh_lim : Tendsto (fun d : ℕ ↦ (1 / 4 : ℝ) ^ (q d / (d : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h := (Real.continuousAt_const_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)
      (b := 1 / 2)).tendsto.comp hq_div
    have hval : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by rw [← Real.sqrt_eq_rpow, hsqrt4]
    simpa only [Function.comp_def, hval] using h
  have hev_sq : ∀ᶠ d : ℕ in atTop,
      cδ ^ ((1 : ℝ) / (d : ℝ)) * (1 / 4 - δ ^ 2) ^ (q d / (d : ℝ)) ≤ I d ^ ((1 : ℝ) / (d : ℝ)) ∧
      I d ^ ((1 : ℝ) / (d : ℝ)) ≤ (1 / 4 : ℝ) ^ (q d / (d : ℝ)) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (s + 3))] with d hd_ceil
    have hd_real : s + 3 ≤ (d : ℝ) := Nat.ceil_le.mp hd_ceil
    have hd_pos : (0 : ℝ) < d := by linarith
    have hexp_nn : (0 : ℝ) ≤ 1 / (d : ℝ) := div_nonneg zero_le_one hd_pos.le
    have hq_pos : 0 < q d := by dsimp only [q]; linarith
    have hd2 : 0 < (d : ℝ) / 2 := by positivity
    have hds2 : 0 < ((d : ℝ) - s) / 2 + 1 := by linarith
    have hint_d : IntervalIntegrable
        (fun t : ℝ ↦ t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2)) volume 0 1 := by
      simpa only [add_sub_cancel_right] using
        TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hd2 hds2 (by simp) (by simp)
    have hI_nonneg : 0 ≤ I d := intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
    have hI_upper : I d ≤ (1 / 4 : ℝ) ^ q d := by
      have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
        hint_d intervalIntegrable_const fun t ht ↦ by
          rw [beta_integrand_split hs (by linarith) ht.1 ht.2]
          have ht1t : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
          have hq4 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
          have hp1 : (t * (1 - t)) ^ q d ≤ (1 / 4 : ℝ) ^ q d :=
            Real.rpow_le_rpow ht1t hq4 hq_pos.le
          have hp2 : t ^ (s / 2) * (1 - t) ≤ 1 := by
            nlinarith [Real.rpow_le_one ht.1 ht.2 (by positivity : 0 ≤ s / 2),
              Real.rpow_nonneg ht.1 (s / 2), ht.1]
          exact (mul_le_of_le_one_right (Real.rpow_nonneg ht1t _) hp2).trans hp1
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hmono
    have hI_lower : cδ * (1 / 4 - δ ^ 2) ^ q d ≤ I d := by
      let aδ : ℝ := 1 / 2 - δ
      let bδ : ℝ := 1 / 2 + δ
      have hint_sub : IntervalIntegrable
          (fun t : ℝ ↦ t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2)) volume aδ bδ :=
        hint_d.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le zero_le_one]; exact ⟨by dsimp [aδ]; linarith, by dsimp [aδ]; linarith⟩)
          (by
            rw [uIcc_of_le zero_le_one]; exact ⟨by dsimp [bδ]; linarith, by dsimp [bδ]; linarith⟩))
      have hsub_le_I :
          (∫ t in aδ..bδ, t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2)) ≤ I d :=
        intervalIntegral.integral_mono_interval (by dsimp [aδ]; linarith)
          (by dsimp [aδ, bδ]; linarith) (by dsimp [bδ]; linarith)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
          hint_d
      have hconst_le : cδ * (1 / 4 - δ ^ 2) ^ q d ≤
          ∫ t in aδ..bδ, t ^ ((d : ℝ) / 2 - 1) * (1 - t) ^ (((d : ℝ) - s) / 2) := by
        have hmono := intervalIntegral.integral_mono_on
          (by dsimp [aδ, bδ]; linarith : aδ ≤ bδ)
          intervalIntegrable_const hint_sub fun t ht ↦ by
            have ht0 : 0 ≤ t := by dsimp [aδ] at ht; linarith [ht.1]
            have ht1 : t ≤ 1 := by dsimp [bδ] at ht; linarith [ht.2]
            rw [beta_integrand_split hs (by linarith) ht0 ht1]
            have hsq : (t - 1 / 2) ^ 2 ≤ δ ^ 2 := by
              rw [sq_le_sq, abs_of_pos hδ_pos, abs_le]
              dsimp [aδ, bδ] at ht
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hquad : 1 / 4 - δ ^ 2 ≤ t * (1 - t) := by
              linarith [show t * (1 - t) = 1 / 4 - (t - 1 / 2) ^ 2 by ring]
            have hp1 : (1 / 4 - δ ^ 2) ^ q d ≤ (t * (1 - t)) ^ q d :=
              Real.rpow_le_rpow hbase_pos.le hquad hq_pos.le
            have hp2 : (1 / 4 : ℝ) ^ (s / 2) * (1 / 4) ≤ t ^ (s / 2) * (1 - t) := by
              dsimp [aδ, bδ] at ht
              exact mul_le_mul
                (Real.rpow_le_rpow (by norm_num) (by linarith [ht.1]) (by positivity))
                (by linarith [ht.2]) (by norm_num) (Real.rpow_nonneg ht0 _)
            calc
              (1 / 4 : ℝ) ^ (s / 2) * (1 / 4) * (1 / 4 - δ ^ 2) ^ q d =
                  (1 / 4 - δ ^ 2) ^ q d * ((1 / 4 : ℝ) ^ (s / 2) * (1 / 4)) := by ring
              _ ≤ (t * (1 - t)) ^ q d * (t ^ (s / 2) * (1 - t)) :=
                mul_le_mul hp1 hp2 (by positivity)
                  (Real.rpow_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) _)
        rw [intervalIntegral.integral_const, show bδ - aδ = 2 * δ by dsimp [aδ, bδ]; ring,
          smul_eq_mul] at hmono
        simpa only [cδ, mul_assoc] using hmono
      exact hconst_le.trans hsub_le_I
    refine ⟨?_, ?_⟩
    · calc
        cδ ^ ((1 : ℝ) / (d : ℝ)) * (1 / 4 - δ ^ 2) ^ (q d / (d : ℝ)) =
            (cδ * (1 / 4 - δ ^ 2) ^ q d) ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [Real.mul_rpow hcδ_pos.le (Real.rpow_nonneg hbase_pos.le _),
            ← Real.rpow_mul hbase_pos.le, show q d * (1 / (d : ℝ)) = q d / (d : ℝ) by ring]
        _ ≤ I d ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg hcδ_pos.le (Real.rpow_nonneg hbase_pos.le _))
            hI_lower hexp_nn
    · calc
        I d ^ ((1 : ℝ) / (d : ℝ)) ≤ ((1 / 4 : ℝ) ^ q d) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow hI_nonneg hI_upper hexp_nn
        _ = (1 / 4 : ℝ) ^ (q d / (d : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num), show q d * (1 / (d : ℝ)) = q d / (d : ℝ) by ring]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hlow_lim.eventually (eventually_gt_nhds hδ_sqrt)).and
      ((hhigh_lim.eventually (eventually_lt_nhds (show (1 / 2 : ℝ) < 1 / 2 + ε by linarith))).and
        hev_sq))
  refine ⟨N, fun d hd ↦ ?_⟩
  obtain ⟨hl, hh, hsq1, hsq2⟩ := hN d hd
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- As `d → ∞` (for fixed `0 < s`, `0 < γ₀`, `0 < γd`), the compacton cutoff radius converges to
`1`. -/
theorem tendsto_firstSubmodelCutoffRadius_atTop {s γ₀ γd : ℝ}
    (hs : 0 < s) (hγ₀ : 0 < γ₀) (hγd : 0 < γd) :
    Tendsto (fun d : ℕ ↦ firstSubmodelCutoffRadius d γ₀ γd s) atTop (𝓝 1) := by
  have hprod := ((tendsto_cutoff_prefactor_rpow_atTop hs hγ₀ hγd).mul
    (tendsto_beta_integral_rpow_atTop hs)).const_mul (2 : ℝ)
  rw [one_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (s + 1))] with d hd_ceil
  have hd_real : s + 1 ≤ (d : ℝ) := Nat.ceil_le.mp hd_ceil
  have hd1 : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    subst hd0; simp only [CharP.cast_eq_zero] at hd_real; linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  rw [firstSubmodelCutoffRadius_eq_beta_integral hd1 (by linarith),
    Real.mul_rpow (mul_nonneg (mul_nonneg (div_nonneg hd_pos.le (by linarith))
      (Real.sqrt_nonneg _)) (by linarith))
      (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)),
    mul_assoc]

/-! ### 5. Energy Density Equipartition, Asymptotic Tail Integrability, and Witness -/

/-- Kinetic energy density of the first BPS Skyrme submodel. -/
noncomputable def firstSubmodelKineticDensity (d : ℕ) (B γd : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  γd * B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2

@[simp]
theorem firstSubmodelKineticDensity_apply (d : ℕ) (B γd : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelKineticDensity d B γd ξ r =
      γd * B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2 := by
  rfl

/-- Potential energy density of the first BPS Skyrme submodel. -/
noncomputable def firstSubmodelPotentialDensity (γ₀ s : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  γ₀ * pionMassPotential s (ξ r)

@[simp]
theorem firstSubmodelPotentialDensity_apply (γ₀ s : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelPotentialDensity γ₀ s ξ r = γ₀ * pionMassPotential s (ξ r) := by
  rfl

/-- Total static energy density of the first BPS Skyrme submodel. -/
noncomputable def firstSubmodelEnergyDensity (d : ℕ) (B γ₀ γd s : ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  firstSubmodelKineticDensity d B γd ξ r + firstSubmodelPotentialDensity γ₀ s ξ r

@[simp]
theorem firstSubmodelEnergyDensity_apply (d : ℕ) (B γ₀ γd s : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelEnergyDensity d B γ₀ γd s ξ r =
      firstSubmodelKineticDensity d B γd ξ r + firstSubmodelPotentialDensity γ₀ s ξ r := by
  rfl

/-- Energy-density equipartition along any signed Bogomolnyi solution with `σ ^ 2 = 1`. -/
theorem firstSubmodelPm_energyDensity_equipartition {σ : ℝ} {d : ℕ} {B γ₀ γd s : ℝ}
    {ξ : ℝ → ℝ} {r : ℝ} (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γd)
    (hbog : IsFirstSubmodelBogomolnyiPm σ d B γ₀ γd s ξ r) :
    firstSubmodelKineticDensity d B γd ξ r = firstSubmodelPotentialDensity γ₀ s ξ r ∧
      firstSubmodelEnergyDensity d B γ₀ γd s ξ r = 2 * (γ₀ * pionMassPotential s (ξ r)) := by
  rw [isFirstSubmodelBogomolnyiPm_iff] at hbog
  have hsq_eq : (B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) ^ 2 =
      (σ * Real.sqrt (γ₀ / γd) * Real.sqrt (pionMassPotential s (ξ r))) ^ 2 := by
    rw [sub_eq_zero.mp hbog]
  have hkin : firstSubmodelKineticDensity d B γd ξ r =
      firstSubmodelPotentialDensity γ₀ s ξ r := by
    have hlhs : (B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) ^ 2 =
        B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (d - 1) 2]
    have hrhs : (σ * Real.sqrt (γ₀ / γd) * Real.sqrt (pionMassPotential s (ξ r))) ^ 2 =
        (γ₀ / γd) * pionMassPotential s (ξ r) := by
      rw [mul_pow, mul_pow, hσ, one_mul, Real.sq_sqrt (div_nonneg hγ₀ hγd.le),
        Real.sq_sqrt (pionMassPotential_nonneg s (ξ r))]
    calc
      firstSubmodelKineticDensity d B γd ξ r =
          γd * (B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) := by
        rw [firstSubmodelKineticDensity_apply]; ring
      _ = γd * ((γ₀ / γd) * pionMassPotential s (ξ r)) := by rw [← hlhs, hsq_eq, hrhs]
      _ = firstSubmodelPotentialDensity γ₀ s ξ r := by
        rw [firstSubmodelPotentialDensity_apply]; field_simp [hγd.ne']
  refine ⟨hkin, ?_⟩
  rw [firstSubmodelEnergyDensity_apply, hkin, firstSubmodelPotentialDensity_apply]; ring

/-- Energy-density equipartition along any Bogomolnyi solution. -/
theorem firstSubmodel_energyDensity_equipartition {d : ℕ} {B γ₀ γd s : ℝ} {ξ : ℝ → ℝ} {r : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γd) (hbog : IsFirstSubmodelBogomolnyi d B γ₀ γd s ξ r) :
    firstSubmodelKineticDensity d B γd ξ r = firstSubmodelPotentialDensity γ₀ s ξ r ∧
      firstSubmodelEnergyDensity d B γ₀ γd s ξ r = 2 * (γ₀ * pionMassPotential s (ξ r)) :=
  firstSubmodelPm_energyDensity_equipartition (σ := 1) (one_pow 2) hγ₀ hγd
    (by simpa using hbog)

/-- Asymptotic tail exponent bound and integrability on `[R, ∞)` for `s > d > 0` and `0 < R`. -/
private theorem integrableOn_rpow_tail_of_lt {d : ℕ} {s R : ℝ}
    (hd : 0 < (d : ℝ)) (hsd : (d : ℝ) < s) (hR : 0 < R) :
    (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) < -1 ∧
      IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ))))
        (Set.Ici R) volume := by
  have hsd_pos : 0 < s - (d : ℝ) := sub_pos.mpr hsd
  have hexp : (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) < -1 := by
    have hid : (d : ℝ) - 1 - 2 * s * (d : ℝ) / (s - (d : ℝ)) =
        -1 - (d : ℝ) * (s + (d : ℝ)) / (s - (d : ℝ)) := by
      field_simp [hsd_pos.ne']; ring
    have hpos : 0 < (d : ℝ) * (s + (d : ℝ)) / (s - (d : ℝ)) := by
      have hs_pos : 0 < s := hd.trans hsd
      positivity
    linarith
  exact ⟨hexp, (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hexp hR)⟩

/-- Explicit `d = 2, s = 1` compacton witness demonstrating joint satisfiability on `(0, R)`. -/
theorem exists_firstSubmodelBogomolnyi_compacton_witness :
    let R := firstSubmodelCutoffRadius 2 1 1 1
    let ξ : ℝ → ℝ := fun r ↦ 2 * Real.arcsin (r ^ 2 / (4 * Real.sqrt 2))
    0 < R ∧ DifferentiableOn ℝ ξ (Set.Ioo 0 R) ∧
      (∀ r ∈ Set.Ioo 0 R, ξ r ∈ Set.Ioo 0 Real.pi) ∧
      (∀ r ∈ Set.Ioo 0 R, IsFirstSubmodelBogomolnyi 2 1 1 1 1 ξ r) ∧
      (∀ r ∈ Set.Ioo 0 R,
        firstSubmodelImplicitNe 2 1 (ξ r) -
          Real.sqrt ((2 : ℝ) ^ (1 : ℝ) * 1 / ((2 : ℝ) ^ 2 * 1)) * (r / 2) ^ 2 = 0) := by
  intro R ξ
  have hR_pos : 0 < R := firstSubmodelCutoffRadius_pos (by omega) (by norm_num) one_pos one_pos
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (1 : ℝ) * 1 / ((2 : ℝ) ^ 2 * 1)) = 1 / Real.sqrt 2 := by
    rw [Real.rpow_one, mul_one, mul_one,
      show (2 : ℝ) / (2 : ℝ) ^ 2 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one 2, Real.sqrt_one]
  have h2F1_const : ∀ z : ℝ, ordinaryHypergeometric (1 - ((2 : ℕ) : ℝ) / 2)
      ((((2 : ℕ) : ℝ) - 1) / 2) ((2 + ((2 : ℕ) : ℝ) - 1) / 2) z = 1 := by
    intro z
    rw [show 1 - ((2 : ℕ) : ℝ) / 2 = 0 by norm_num, ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [ascPochhammer_ne_zero_eval_zero ℝ hn]
  have hR_sq : R ^ 2 = 4 * Real.sqrt 2 := by
    have hpi := firstSubmodelImplicitNe_pi_eq_cutoff (d := 2) (γ₀ := 1) (γd := 1) (s := 1)
      (by omega) (by norm_num) one_pos one_pos
    have hlhs : firstSubmodelImplicitNe 2 1 Real.pi = 1 := by
      rw [firstSubmodelImplicitNe_apply, h2F1_const, Real.sin_pi_div_two]; norm_num
    push_cast at hpi; rw [hlhs, hsqrt] at hpi
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 : (R / 2) ^ 2 = Real.sqrt 2 := by field_simp [hs2] at hpi ⊢; linarith [hpi]
    calc
      R ^ 2 = 4 * (R / 2) ^ 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [h1]
  have hu_mem : ∀ r ∈ Set.Ioo 0 R, r ^ 2 / (4 * Real.sqrt 2) ∈ Set.Ioo 0 1 := by
    intro r hr
    have hs2_pos : 0 < 4 * Real.sqrt 2 := by positivity
    refine ⟨div_pos (sq_pos_of_pos hr.1) hs2_pos, ?_⟩
    rw [div_lt_one hs2_pos, ← hR_sq]; nlinarith [hr.1, hr.2]
  have hhas : ∀ r ∈ Set.Ioo 0 R, HasDerivAt ξ
      (r / (Real.sqrt 2 * Real.sqrt (1 - (r ^ 2 / (4 * Real.sqrt 2)) ^ 2))) r := by
    intro r hr
    have hum := hu_mem r hr
    have harg : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (4 * Real.sqrt 2)) (r / (2 * Real.sqrt 2)) r := by
      refine ((hasDerivAt_pow 2 r).div_const (4 * Real.sqrt 2)).congr_deriv ?_; ring
    refine (((Real.hasDerivAt_arcsin (by linarith [hum.1]) hum.2.ne).comp r harg).const_mul
      2).congr_deriv ?_
    ring
  refine ⟨hR_pos, fun r hr ↦ (hhas r hr).differentiableAt.differentiableWithinAt,
    fun r hr ↦ ⟨by linarith [Real.arcsin_pos.mpr (hu_mem r hr).1],
      by linarith [Real.arcsin_lt_pi_div_two.mpr (hu_mem r hr).2]⟩, ?_, ?_⟩
  · intro r hr
    have hum := hu_mem r hr
    have hhalf : ξ r / 2 = Real.arcsin (r ^ 2 / (4 * Real.sqrt 2)) := by dsimp only [ξ]; ring
    have hsin_half : Real.sin (ξ r / 2) = r ^ 2 / (4 * Real.sqrt 2) := by
      rw [hhalf]; exact Real.sin_arcsin (by linarith [hum.1]) (by linarith [hum.2])
    have hsin_full : Real.sin (ξ r) =
        2 * (r ^ 2 / (4 * Real.sqrt 2)) * Real.sqrt (1 - (r ^ 2 / (4 * Real.sqrt 2)) ^ 2) := by
      have h := Real.sin_two_mul (ξ r / 2)
      rw [show 2 * (ξ r / 2) = ξ r by ring, hsin_half, hhalf, Real.cos_arcsin] at h
      exact h
    have hpot :=
      (pionMassPotential_eq_two_pow_mul_sin_rpow 1 (ξ r) (by linarith [hsin_half, hum.1])).2
    rw [isFirstSubmodelBogomolnyi_iff, div_self one_ne_zero, Real.sqrt_one, one_mul, one_mul,
      show 2 - 1 = 1 from rfl, pow_one, hpot, Real.rpow_one, hsin_half, (hhas r hr).deriv,
      hsin_full, show (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 from (Real.sqrt_eq_rpow 2).symm]
    set S : ℝ := Real.sqrt (1 - (r ^ 2 / (4 * Real.sqrt 2)) ^ 2)
    have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hum.1, hum.2])).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hr.1.ne', hS_ne, hs2_ne]
    rw [Real.sq_sqrt (by norm_num)]; ring
  · intro r hr
    have hum := hu_mem r hr
    have hsin_half : Real.sin (ξ r / 2) = r ^ 2 / (4 * Real.sqrt 2) := by
      rw [show ξ r / 2 = Real.arcsin (r ^ 2 / (4 * Real.sqrt 2)) by dsimp only [ξ]; ring]
      exact Real.sin_arcsin (by linarith [hum.1]) (by linarith [hum.2])
    rw [firstSubmodelImplicitNe_apply, h2F1_const, hsin_half, hsqrt]
    norm_num; ring

end Papers.arxiv_2108_08694
