module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06431.BeamOperator
public import Papers.arxiv_2111_06431.DecayRateOptimization
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Papers.arxiv_2111_06431.BeamRegularity
import Papers.arxiv_2111_06431.ContradictionEstimates
import Papers.arxiv_2111_06431.HardyInterpolation
import Papers.arxiv_2111_06431.RiccatiKernelBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Riccati WKB Transformation and Volterra Integral Equation (Section 4)

This module defines the Riccati WKB transformation (`riccatiWeight`, `riccatiZPlus`,
`riccatiZMinus`), derives the integrated Volterra integral equations (`(4.25)`–`(4.64)`) without
derivative loss on the damping coefficient `a(x)`, proves the Volterra contraction bound
`volterra_sup_bound_of_double_integral_le_half`, and establishes the Hardy and Cauchy-Schwarz
double-integral estimates used for the interface bounds at `x = 0`.

## Formalization notes

- **WKB second-derivative identity and Volterra kernel (`(4.21)`, `(4.24)`, `(4.25)`, `(4.26)`,
  `Beam_KV.tex:461-501`)**: `(4.21)` (`:468`) writes `+ \lambda_n^2 / (1 + i \lambda_n a(x))` for
  the square of `w(x) = i \lambda_n / (1 + i \lambda_n a(x))^{1/2}` (`riccatiWeight`) instead of
  `riccatiWeight a lam x ^ 2 = -((lam : ℂ) ^ 2) / riccatiDenom a lam x` (`riccatiWeight_sq`).
  `(4.24)` (`:484`), `(4.25)` (`:492-496`), and `(4.26)` (`:500`) also drop the square root in
  the Volterra kernel (`i \lambda_n / (1 + i \lambda_n a(s))` instead of `riccatiWeight a lam s`)
  and carry inverted signs and swapped `i` factors on the forcing terms `M(\xi)`, `M'(\xi)`, `g`,
  and `f''`. See `riccati_literal_psbkv16_counterexample`; `riccatiZZeroPlus`,
  `riccatiZZeroMinus`, `riccatiZPlus_volterra_eq`, and `riccatiZMinus_volterra_eq` establish the
  corrected Volterra identities directly via double integration by parts without differentiating
  `a(x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

/-! ### Section 2: Riccati weight and WKB functions (`(4.21)`) -/

section RiccatiDefs

/-- The complex denominator `1 + i lam a(x)` of the Riccati WKB transformation. -/
@[expose]
def riccatiDenom (a : ℝ → ℝ) (lam x : ℝ) : ℂ :=
  1 + ((lam : ℂ) * I) * (a x : ℂ)

theorem riccatiDenom_def (a : ℝ → ℝ) (lam x : ℝ) :
    riccatiDenom a lam x = 1 + ((lam : ℂ) * I) * (a x : ℂ) := rfl

@[simp]
theorem riccatiDenom_re (a : ℝ → ℝ) (lam x : ℝ) : (riccatiDenom a lam x).re = 1 := by
  simp [riccatiDenom]

@[simp]
theorem riccatiDenom_im (a : ℝ → ℝ) (lam x : ℝ) : (riccatiDenom a lam x).im = lam * a x := by
  simp [riccatiDenom]

theorem riccatiDenom_mem_slitPlane (a : ℝ → ℝ) (lam x : ℝ) :
    riccatiDenom a lam x ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))

theorem riccatiDenom_ne_zero (a : ℝ → ℝ) (lam x : ℝ) : riccatiDenom a lam x ≠ 0 :=
  Complex.slitPlane_ne_zero (riccatiDenom_mem_slitPlane a lam x)

theorem norm_riccatiDenom_sq (a : ℝ → ℝ) (lam x : ℝ) :
    ‖riccatiDenom a lam x‖ ^ 2 = 1 + lam ^ 2 * a x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [riccatiDenom_re, riccatiDenom_im]
  ring

theorem norm_riccatiDenom (a : ℝ → ℝ) (lam x : ℝ) :
    ‖riccatiDenom a lam x‖ = (1 + lam ^ 2 * a x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_riccatiDenom_sq, Real.sqrt_eq_rpow]

/-- The Riccati WKB weight `i lam / (1 + i lam a(x))^(1/2)`. -/
@[expose]
def riccatiWeight (a : ℝ → ℝ) (lam x : ℝ) : ℂ :=
  ((lam : ℂ) * I) * Complex.cpow (1 + ((lam : ℂ) * I) * (a x : ℂ)) (-(1 / 2 : ℂ))

theorem riccatiWeight_def (a : ℝ → ℝ) (lam x : ℝ) :
    riccatiWeight a lam x =
      ((lam : ℂ) * I) * Complex.cpow (1 + ((lam : ℂ) * I) * (a x : ℂ)) (-(1 / 2 : ℂ)) :=
  rfl

@[simp]
theorem riccatiWeight_apply (a : ℝ → ℝ) (lam x : ℝ) :
    riccatiWeight a lam x =
      ((lam : ℂ) * I) * Complex.cpow (1 + ((lam : ℂ) * I) * (a x : ℂ)) (-(1 / 2 : ℂ)) :=
  rfl

theorem norm_riccatiWeight (a : ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    ‖riccatiWeight a lam x‖ = lam * (1 + lam ^ 2 * a x ^ 2) ^ (-(1 / 4 : ℝ)) := by
  rw [riccatiWeight_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam,
    Complex.norm_I, mul_one]
  congr 1
  change ‖(riccatiDenom a lam x) ^ (-(1 / 2 : ℂ))‖ = _
  have hre : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
  rw [hre, Complex.norm_cpow_real (riccatiDenom a lam x) (-(1 / 2 : ℝ)), norm_riccatiDenom,
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem riccatiWeight_sq (a : ℝ → ℝ) (lam x : ℝ) :
    riccatiWeight a lam x ^ 2 = -((lam : ℂ) ^ 2) / riccatiDenom a lam x := by
  rw [riccatiWeight_def]
  change (((lam : ℂ) * I) * (riccatiDenom a lam x) ^ (-(1 / 2 : ℂ))) ^ 2 = _
  rw [mul_pow, mul_pow, Complex.I_sq, mul_neg_one, sq ((riccatiDenom a lam x) ^ (-(1 / 2 : ℂ))),
    ← Complex.cpow_add _ _ (riccatiDenom_ne_zero a lam x)]
  have hexp : -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = (-1 : ℂ) := by norm_num
  rw [hexp, Complex.cpow_neg_one, neg_mul, neg_div, div_eq_mul_inv]

/-- Counterexample to the naive sign and dropped-square-root kernel in the WKB second-derivative
identity and Volterra kernel: for `a(x) = x`, `lam = 1`, and `x = 1 / 2`,
`riccatiWeight a 1 (1 / 2) ^ 2` equals `-((1 : ℂ) ^ 2) / riccatiDenom a 1 (1 / 2)` rather than
`+((1 : ℂ) ^ 2) / riccatiDenom a 1 (1 / 2)`, and `riccatiWeight a 1 (1 / 2)` strictly differs
from the dropped-square-root Volterra kernel `((1 : ℂ) * I) / riccatiDenom a 1 (1 / 2)`. -/
theorem riccati_literal_psbkv16_counterexample :
    let a : ℝ → ℝ := fun x ↦ x
    riccatiWeight a 1 (1 / 2) ^ 2 = -((1 : ℂ) ^ 2) / riccatiDenom a 1 (1 / 2) ∧
      riccatiWeight a 1 (1 / 2) ^ 2 ≠ ((1 : ℂ) ^ 2) / riccatiDenom a 1 (1 / 2) ∧
      riccatiWeight a 1 (1 / 2) ≠ ((1 : ℂ) * I) / riccatiDenom a 1 (1 / 2) := by
  intro a
  have hsq : riccatiWeight a 1 (1 / 2) ^ 2 = -((1 : ℂ) ^ 2) / riccatiDenom a 1 (1 / 2) := by
    simpa only [Complex.ofReal_one] using riccatiWeight_sq a 1 (1 / 2)
  have hden_ne : riccatiDenom a 1 (1 / 2) ≠ 0 := riccatiDenom_ne_zero a 1 (1 / 2)
  refine ⟨hsq, ?_, ?_⟩
  · intro h_pos
    rw [hsq] at h_pos
    have hmul : -((1 : ℂ) ^ 2) = (1 : ℂ) ^ 2 := by
      have h := congr_arg (· * riccatiDenom a 1 (1 / 2)) h_pos
      simpa only [div_mul_cancel₀ _ hden_ne] using h
    rw [Complex.ext_iff] at hmul
    norm_num at hmul
  · intro h_kernel
    have h_kernel_sq := congr_arg (· ^ 2) h_kernel
    rw [hsq, div_pow, one_mul, Complex.I_sq] at h_kernel_sq
    have hden_sq_ne : riccatiDenom a 1 (1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
    have hcross : -((1 : ℂ) ^ 2) * riccatiDenom a 1 (1 / 2) ^ 2 =
        (-1 : ℂ) * riccatiDenom a 1 (1 / 2) := by
      have h := congr_arg
        (· * riccatiDenom a 1 (1 / 2) * riccatiDenom a 1 (1 / 2) ^ 2) h_kernel_sq
      rw [div_mul_cancel₀ _ hden_ne, mul_assoc _ (riccatiDenom a 1 (1 / 2)),
        mul_comm (riccatiDenom a 1 (1 / 2)), ← mul_assoc,
        div_mul_cancel₀ _ hden_sq_ne] at h
      exact h
    have hden_eq_one : riccatiDenom a 1 (1 / 2) = 1 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-1 : ℂ) ≠ 0) hden_ne)
      calc ((-1 : ℂ) * riccatiDenom a 1 (1 / 2)) * riccatiDenom a 1 (1 / 2)
          = -((1 : ℂ) ^ 2) * riccatiDenom a 1 (1 / 2) ^ 2 := by ring
        _ = (-1 : ℂ) * riccatiDenom a 1 (1 / 2) := hcross
        _ = ((-1 : ℂ) * riccatiDenom a 1 (1 / 2)) * 1 := by ring
    rw [Complex.ext_iff] at hden_eq_one
    have him := hden_eq_one.2
    simp only [riccatiDenom_im, one_mul, Complex.one_im] at him
    dsimp only [a] at him
    norm_num at him

theorem continuousOn_riccatiWeight {a : ℝ → ℝ} (ha : ContinuousOn a (Ico (0 : ℝ) 1)) (lam : ℝ) :
    ContinuousOn (riccatiWeight a lam) (Ico (0 : ℝ) 1) := by
  have hden : ContinuousOn (riccatiDenom a lam) (Ico (0 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ha))
  have hpow : ContinuousOn (fun x ↦ (riccatiDenom a lam x) ^ (-(1 / 2 : ℂ))) (Ico (0 : ℝ) 1) :=
    fun x hx ↦ ContinuousWithinAt.cpow (hden x hx) continuousWithinAt_const
      (Or.inl (by simp))
  exact continuousOn_const.mul hpow

/-- The positive Riccati WKB function
`z^+(x) = (i lam / sqrt(1 + i lam a(x))) ∫_x^ξ ∫_t^ξ v(s) ds dt + v(x)`. -/
@[expose]
def riccatiZPlus (a : ℝ → ℝ) (vH : BeamH2Zero) (lam ξ x : ℝ) : ℂ :=
  riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) + vH.toFun x

theorem riccatiZPlus_def (a : ℝ → ℝ) (vH : BeamH2Zero) (lam ξ x : ℝ) :
    riccatiZPlus a vH lam ξ x =
      riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) + vH.toFun x :=
  rfl

@[simp]
theorem riccatiZPlus_apply (a : ℝ → ℝ) (vH : BeamH2Zero) (lam ξ x : ℝ) :
    riccatiZPlus a vH lam ξ x =
      riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) + vH.toFun x :=
  rfl

/-- The negative Riccati WKB function
`z^-(x) = (i lam / sqrt(1 + i lam a(x))) ∫_x^ξ ∫_t^ξ v(s) ds dt - v(x)`. -/
@[expose]
def riccatiZMinus (a : ℝ → ℝ) (vH : BeamH2Zero) (lam ξ x : ℝ) : ℂ :=
  riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) - vH.toFun x

theorem riccatiZMinus_def (a : ℝ → ℝ) (vH : BeamH2Zero) (lam ξ x : ℝ) :
    riccatiZMinus a vH lam ξ x =
      riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) - vH.toFun x :=
  rfl

@[simp]
theorem riccatiZMinus_apply (a : ℝ → ℝ) (vH : BeamH2Zero) (lam ξ x : ℝ) :
    riccatiZMinus a vH lam ξ x =
      riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) - vH.toFun x :=
  rfl

theorem vH_toFun_eq_half_sub_riccatiZ (a : ℝ → ℝ) (vH : BeamH2Zero) (lam ξ x : ℝ) :
    vH.toFun x = (1 / 2 : ℂ) * (riccatiZPlus a vH lam ξ x - riccatiZMinus a vH lam ξ x) := by
  simp only [riccatiZPlus_apply, riccatiZMinus_apply]
  ring

/-- Continuity of the upper-tail integral `t ↦ ∫ s in t..ξ, f s` on `[c, ξ]`. -/
theorem continuousOn_tail_integral {f : ℝ → ℂ} {c ξ : ℝ} (hcξ : c ≤ ξ)
    (hf : IntervalIntegrable f volume c ξ) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in t..ξ, f s) (Icc c ξ) := by
  have hicc : IntegrableOn f (uIcc c ξ) volume := by
    rw [uIcc_of_le hcξ]
    exact hf.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in c..t, f s) (Icc c ξ) :=
    uIcc_of_le hcξ ▸ intervalIntegral.continuousOn_primitive_interval hicc
  have heq : EqOn (fun t : ℝ ↦ ∫ s in t..ξ, f s)
      (fun t : ℝ ↦ (∫ s in c..ξ, f s) - ∫ s in c..t, f s) (Icc c ξ) := fun t ht ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2)))
      (hf.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht.1 ht.2) right_mem_uIcc))
    exact eq_sub_of_add_eq' hadj
  exact (continuousOn_const.sub hprim).congr heq

/-- Continuity of the single and double upper-tail integrals of a continuous function. -/
theorem continuousOn_iterated_tail_integral {f : ℝ → ℂ} {c ξ : ℝ} (hc : -1 ≤ c)
    (hξ1 : ξ ≤ 1) (hcξ : c ≤ ξ) (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in t..ξ, f s) (Icc c ξ) ∧
      ContinuousOn (fun x : ℝ ↦ ∫ t in x..ξ, ∫ s in t..ξ, f s) (Icc c ξ) := by
  have hI1 : ContinuousOn (fun t : ℝ ↦ ∫ s in t..ξ, f s) (Icc c ξ) :=
    continuousOn_tail_integral hcξ
      ((hf.mono (Icc_subset_Icc hc hξ1)).intervalIntegrable_of_Icc hcξ)
  exact ⟨hI1, continuousOn_tail_integral hcξ (hI1.intervalIntegrable_of_Icc hcξ)⟩

theorem continuousOn_riccatiZPlus {a : ℝ → ℝ} (ha : ContinuousOn a (Ico (0 : ℝ) 1))
    (vH : BeamH2Zero) (lam : ℝ) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ContinuousOn (riccatiZPlus a vH lam ξ) (Icc (0 : ℝ) ξ) := by
  have hI2 := (continuousOn_iterated_tail_integral (by norm_num) (hξ1.le.trans (by norm_num)) hξ0
    vH.continuousOn_toFun).2
  have hw := (continuousOn_riccatiWeight ha lam).mono (Icc_subset_Ico_right hξ1)
  have hv := vH.continuousOn_toFun.mono
    (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) (hξ1.le.trans (by norm_num)))
  exact (hw.mul hI2).add hv

theorem continuousOn_riccatiZMinus {a : ℝ → ℝ} (ha : ContinuousOn a (Ico (0 : ℝ) 1))
    (vH : BeamH2Zero) (lam : ℝ) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ContinuousOn (riccatiZMinus a vH lam ξ) (Icc (0 : ℝ) ξ) := by
  have h1 := continuousOn_riccatiZPlus ha vH lam hξ0 hξ1
  have hv := vH.continuousOn_toFun.mono
    (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) (hξ1.le.trans (by norm_num)))
  have heq : EqOn (riccatiZMinus a vH lam ξ)
      (fun x ↦ riccatiZPlus a vH lam ξ x - 2 * vH.toFun x) (Icc (0 : ℝ) ξ) := fun x _ ↦ by
    simp only [riccatiZMinus_apply, riccatiZPlus_apply]; ring
  exact (h1.sub (continuousOn_const.mul hv)).congr heq

end RiccatiDefs

/-! ### Section 3: Volterra integral equation & maximum principle (`(4.25)`–`(4.64)`) -/

section VolterraEquation

/-- Resolvent residual `(i λ I - 𝒜) U` in the beam energy space. -/
@[expose]
def resolventResidual (a : ℝ → ℝ) (lam : ℝ) (U : (beamGenerator a).domain) : BeamEnergySpace :=
  ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U

theorem resolventResidual_def (a : ℝ → ℝ) (lam : ℝ) (U : (beamGenerator a).domain) :
    resolventResidual a lam U =
      ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U := rfl

/-- Integrated Volterra forcing term `z_0^+(x)` on `[0, ξ]`. -/
@[expose]
def riccatiZZeroPlus (a : ℝ → ℝ) (U : (beamGenerator a).domain) (vH : BeamH2Zero)
    (M M' : ℝ → ℂ) (lam ξ x : ℝ) : ℂ :=
  let F : BeamEnergySpace := resolventResidual a lam U
  let fH : BeamH2Zero := (WithLp.ofLp F).1
  let gL2 : BeamL2 := (WithLp.ofLp F).2
  vH.toFun ξ + vH.derivFun ξ * ((x - ξ : ℝ) : ℂ) +
    riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) +
    (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) +
    M ξ * (∫ t in x..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s) -
    M' ξ * (∫ t in x..ξ, ∫ s in t..ξ,
      (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ)) +
    (∫ t in x..ξ, ∫ s in t..ξ,
      (((lam : ℂ) * I) / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) -
    (∫ t in x..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s)

theorem riccatiZZeroPlus_def (a : ℝ → ℝ) (U : (beamGenerator a).domain) (vH : BeamH2Zero)
    (M M' : ℝ → ℂ) (lam ξ : ℝ) :
    riccatiZZeroPlus a U vH M M' lam ξ = fun x ↦
      let F : BeamEnergySpace := resolventResidual a lam U
      let fH : BeamH2Zero := (WithLp.ofLp F).1
      let gL2 : BeamL2 := (WithLp.ofLp F).2
      vH.toFun ξ + vH.derivFun ξ * ((x - ξ : ℝ) : ℂ) +
        riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) +
        (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) +
        M ξ * (∫ t in x..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s) -
        M' ξ * (∫ t in x..ξ, ∫ s in t..ξ,
          (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ)) +
        (∫ t in x..ξ, ∫ s in t..ξ,
          (((lam : ℂ) * I) / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) -
        (∫ t in x..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s) := rfl

@[simp]
theorem riccatiZZeroPlus_apply (a : ℝ → ℝ) (U : (beamGenerator a).domain) (vH : BeamH2Zero)
    (M M' : ℝ → ℂ) (lam ξ x : ℝ) :
    riccatiZZeroPlus a U vH M M' lam ξ x =
      let F : BeamEnergySpace := resolventResidual a lam U
      let fH : BeamH2Zero := (WithLp.ofLp F).1
      let gL2 : BeamL2 := (WithLp.ofLp F).2
      vH.toFun ξ + vH.derivFun ξ * ((x - ξ : ℝ) : ℂ) +
        riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) +
        (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) +
        M ξ * (∫ t in x..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s) -
        M' ξ * (∫ t in x..ξ, ∫ s in t..ξ,
          (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ)) +
        (∫ t in x..ξ, ∫ s in t..ξ,
          (((lam : ℂ) * I) / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) -
        (∫ t in x..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s) := rfl

/-- Integrated Volterra forcing term `z_0^-(x)` on `[0, ξ]`. -/
@[expose]
def riccatiZZeroMinus (a : ℝ → ℝ) (U : (beamGenerator a).domain) (vH : BeamH2Zero)
    (M M' : ℝ → ℂ) (lam ξ x : ℝ) : ℂ :=
  let F : BeamEnergySpace := resolventResidual a lam U
  let fH : BeamH2Zero := (WithLp.ofLp F).1
  let gL2 : BeamL2 := (WithLp.ofLp F).2
  (-vH.toFun ξ) - vH.derivFun ξ * ((x - ξ : ℝ) : ℂ) +
    riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) +
    (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) -
    M ξ * (∫ t in x..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s) +
    M' ξ * (∫ t in x..ξ, ∫ s in t..ξ,
      (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ)) -
    (∫ t in x..ξ, ∫ s in t..ξ,
      (((lam : ℂ) * I) / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) +
    (∫ t in x..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s)

theorem riccatiZZeroMinus_def (a : ℝ → ℝ) (U : (beamGenerator a).domain) (vH : BeamH2Zero)
    (M M' : ℝ → ℂ) (lam ξ : ℝ) :
    riccatiZZeroMinus a U vH M M' lam ξ = fun x ↦
      let F : BeamEnergySpace := resolventResidual a lam U
      let fH : BeamH2Zero := (WithLp.ofLp F).1
      let gL2 : BeamL2 := (WithLp.ofLp F).2
      (-vH.toFun ξ) - vH.derivFun ξ * ((x - ξ : ℝ) : ℂ) +
        riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) +
        (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) -
        M ξ * (∫ t in x..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s) +
        M' ξ * (∫ t in x..ξ, ∫ s in t..ξ,
          (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ)) -
        (∫ t in x..ξ, ∫ s in t..ξ,
          (((lam : ℂ) * I) / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) +
        (∫ t in x..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s) := rfl

@[simp]
theorem riccatiZZeroMinus_apply (a : ℝ → ℝ) (U : (beamGenerator a).domain) (vH : BeamH2Zero)
    (M M' : ℝ → ℂ) (lam ξ x : ℝ) :
    riccatiZZeroMinus a U vH M M' lam ξ x =
      let F : BeamEnergySpace := resolventResidual a lam U
      let fH : BeamH2Zero := (WithLp.ofLp F).1
      let gL2 : BeamL2 := (WithLp.ofLp F).2
      (-vH.toFun ξ) - vH.derivFun ξ * ((x - ξ : ℝ) : ℂ) +
        riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) +
        (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) -
        M ξ * (∫ t in x..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s) +
        M' ξ * (∫ t in x..ξ, ∫ s in t..ξ,
          (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ)) -
        (∫ t in x..ξ, ∫ s in t..ξ,
          (((lam : ℂ) * I) / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) +
        (∫ t in x..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s) := rfl

/-- Interval integrability of an `L²(-1, 1)` function on any subinterval `[c, d] ⊆ [-1, 1]`. -/
theorem intervalIntegrable_beamL2_sub (g : BeamL2) {c d : ℝ}
    (hc : -1 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    IntervalIntegrable (fun s : ℝ ↦ g s) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
  have hmem : IntegrableOn (fun x : ℝ ↦ g x) (Ioo (-1) 1) volume :=
    (Lp.memLp g).integrable one_le_two
  exact hmem.mono_set (Ioo_subset_Ioo hc hd)

private lemma vH_double_ftc_eq (vH : BeamH2Zero) {x ξ : ℝ} (hx0 : -1 ≤ x) (hxξ : x ≤ ξ)
    (hξ1 : ξ ≤ 1) :
    vH.toFun x = vH.toFun ξ + vH.derivFun ξ * ((x - ξ : ℝ) : ℂ) +
      ∫ t in x..ξ, ∫ s in t..ξ, (vH.1 : BeamL2) s := by
  have hint_d2 : IntervalIntegrable (fun s : ℝ ↦ (vH.1 : BeamL2) s) volume x ξ :=
    intervalIntegrable_beamL2_sub vH.1 hx0 hxξ hξ1
  have hderiv_sub : ∀ t ∈ uIcc x ξ,
      vH.derivFun t = vH.derivFun ξ - ∫ s in t..ξ, (vH.1 : BeamL2) s := fun t ht ↦ by
    rw [uIcc_of_le hxξ] at ht
    have hfull := intervalIntegrable_beamL2_sub vH.1 (by norm_num : (-1 : ℝ) ≤ -1)
      (hx0.trans hxξ) hξ1
    have hsub1 : uIcc (-1) t ⊆ uIcc (-1) ξ :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (hx0.trans ht.1) ht.2)
    have hsub2 : uIcc t ξ ⊆ uIcc (-1) ξ :=
      uIcc_subset_uIcc (mem_uIcc_of_le (hx0.trans ht.1) ht.2) right_mem_uIcc
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hfull.mono_set hsub1) (hfull.mono_set hsub2)
    exact eq_sub_of_add_eq hadj
  have htoFun_sub : vH.toFun x = vH.toFun ξ - ∫ t in x..ξ, vH.derivFun t := by
    have hint_v' : IntervalIntegrable vH.derivFun volume (-1) ξ :=
      (vH.continuousOn_derivFun.mono (Icc_subset_Icc_right hξ1)).intervalIntegrable_of_Icc
        (hx0.trans hxξ)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_v'.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hx0 hxξ)))
      (hint_v'.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hx0 hxξ) right_mem_uIcc))
    exact eq_sub_of_add_eq hadj
  have hI1_cont : ContinuousOn (fun t : ℝ ↦ ∫ s in t..ξ, (vH.1 : BeamL2) s) (uIcc x ξ) := by
    rw [uIcc_of_le hxξ]
    exact continuousOn_tail_integral hxξ hint_d2
  have hint_t : ∫ t in x..ξ, vH.derivFun t =
      ((ξ - x : ℝ) : ℂ) * vH.derivFun ξ - ∫ t in x..ξ, ∫ s in t..ξ, (vH.1 : BeamL2) s := by
    rw [intervalIntegral.integral_congr hderiv_sub,
      intervalIntegral.integral_sub intervalIntegrable_const hI1_cont.intervalIntegrable,
      intervalIntegral.integral_const, Complex.real_smul]
  rw [htoFun_sub, hint_t]
  have hneg_sub : ((x - ξ : ℝ) : ℂ) = -((ξ - x : ℝ) : ℂ) := by push_cast; ring
  rw [hneg_sub]
  ring

/-- Double fundamental theorem of calculus identity for the bending moment `M`. -/
theorem moment_double_ftc_eq {a : ℝ → ℝ} (U : (beamGenerator a).domain)
    {vH : BeamH2Zero} (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    {M M' : ℝ → ℂ} (hp : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    (lam : ℝ) {s ξ : ℝ} (hs0 : 0 ≤ s) (hsξ : s ≤ ξ) (hξ1 : ξ ≤ 1) :
    let F : BeamEnergySpace := resolventResidual a lam U
    let gL2 : BeamL2 := (WithLp.ofLp F).2
    M s = M ξ - M' ξ * ((ξ - s : ℝ) : ℂ) -
      ((lam : ℂ) * I) * (∫ r in s..ξ, ∫ q in r..ξ, vH.toFun q) +
      ∫ r in s..ξ, ∫ q in r..ξ, gL2 q := by
  intro F gL2
  have hs_icc : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hsξ.trans hξ1⟩
  have hξ_icc : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hξ1⟩
  have hM_sub : M s = M ξ - ∫ r in s..ξ, M' r := by
    have hint_M' : IntervalIntegrable M' volume (-1) 1 :=
      hp.2.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_M'.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs_icc.1 hs_icc.2)))
      (hint_M'.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hs_icc.1 hs_icc.2)
        (mem_uIcc_of_le hξ_icc.1 hξ_icc.2)))
    have hdiff : M ξ - M s = ∫ r in s..ξ, M' r := by
      rw [hp.1 ξ hξ_icc, hp.1 s hs_icc, ← hadj]
      ring
    linear_combination -hdiff
  have hg_eq : gL2 = ((lam : ℂ) * I) • (WithLp.ofLp (U : BeamEnergySpace)).2 +
      MemLp.toLp (deriv M') hp.2.memLp_deriv := by
    dsimp only [gL2, F]
    rw [resolventResidual_def, beamGenerator_apply_eq U hv hp hM_ae]
    exact sub_neg_eq_add _ _
  have hderivM'_ae : deriv M' =ᵐ[beamMeasure] fun q ↦ gL2 q - ((lam : ℂ) * I) * vH.toFun q := by
    filter_upwards [Lp.coeFn_add (((lam : ℂ) * I) • (WithLp.ofLp (U : BeamEnergySpace)).2)
        (MemLp.toLp (deriv M') hp.2.memLp_deriv),
      Lp.coeFn_smul ((lam : ℂ) * I) (WithLp.ofLp (U : BeamEnergySpace)).2,
      MemLp.coeFn_toLp hp.2.memLp_deriv, hv, vH.toBeamL2_ae_eq] with q h1 h2 h3 h4 h5
    have hq : gL2 q = ((lam : ℂ) * I) * vH.toFun q + deriv M' q := by
      rw [hg_eq, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← h4, h5, h3]
    linear_combination -hq
  have hM'_sub : ∀ r ∈ uIcc s ξ, M' r = M' ξ -
      (∫ q in r..ξ, gL2 q) + ((lam : ℂ) * I) * (∫ q in r..ξ, vH.toFun q) := fun r hr ↦ by
    rw [uIcc_of_le hsξ] at hr
    have hr_icc : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2.trans hξ1⟩
    have hftc := hp.2.integral_deriv_eq_sub hr_icc hξ_icc
    have hae_r : ∀ᵐ q ∂volume, q ∈ uIoc r ξ →
        deriv M' q = gL2 q - ((lam : ℂ) * I) * vH.toFun q := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hr.2,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo (by linarith [hr.1]) hξ1) hderivM'_ae
    rw [intervalIntegral.integral_congr_ae hae_r,
      intervalIntegral.integral_sub
        (intervalIntegrable_beamL2_sub gL2 (by linarith [hr.1]) hr.2 hξ1)
        ((vH.continuousOn_toFun.mono
          (Icc_subset_Icc (by linarith [hr.1]) hξ1)).intervalIntegrable_of_Icc
          hr.2 |>.const_mul _),
      intervalIntegral.integral_const_mul] at hftc
    linear_combination hftc
  have hcont_g : ContinuousOn (fun r : ℝ ↦ ∫ q in r..ξ, gL2 q) (uIcc s ξ) := by
    rw [uIcc_of_le hsξ]
    exact continuousOn_tail_integral hsξ (intervalIntegrable_beamL2_sub gL2 (by linarith) hsξ hξ1)
  have hcont_v : ContinuousOn (fun r : ℝ ↦ ((lam : ℂ) * I) * ∫ q in r..ξ, vH.toFun q)
      (uIcc s ξ) := by
    rw [uIcc_of_le hsξ]
    exact continuousOn_const.mul ((continuousOn_iterated_tail_integral (by linarith) hξ1 hsξ
      vH.continuousOn_toFun).1)
  have hint_r : ∫ r in s..ξ, M' r =
      ((ξ - s : ℝ) : ℂ) * M' ξ - (∫ r in s..ξ, ∫ q in r..ξ, gL2 q) +
        ((lam : ℂ) * I) * (∫ r in s..ξ, ∫ q in r..ξ, vH.toFun q) := by
    rw [intervalIntegral.integral_congr hM'_sub,
      intervalIntegral.integral_add
        (intervalIntegrable_const.sub hcont_g.intervalIntegrable)
        hcont_v.intervalIntegrable,
      intervalIntegral.integral_sub intervalIntegrable_const hcont_g.intervalIntegrable,
      intervalIntegral.integral_const, Complex.real_smul, intervalIntegral.integral_const_mul]
  rw [hM_sub, hint_r]
  ring

/-- **Volterra integral equation for `riccatiZPlus`**:
for `0 < ξ < 1` and `x ∈ [0, ξ]`,
`riccatiZPlus a vH lam ξ x = riccatiZZeroPlus a U vH M M' lam ξ x -`
`∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZPlus a vH lam ξ s`. -/
theorem riccatiZPlus_volterra_eq {a : ℝ → ℝ} (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    (U : (beamGenerator a).domain) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    {M M' : ℝ → ℂ} (hp : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    (lam : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) ξ) :
    riccatiZPlus a vH lam ξ x =
      riccatiZZeroPlus a U vH M M' lam ξ x -
        ∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZPlus a vH lam ξ s := by
  set F : BeamEnergySpace := resolventResidual a lam U
  set fH : BeamH2Zero := (WithLp.ofLp F).1
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  have hf_eq : (fH.1 : BeamL2) = ((lam : ℂ) * I) • ((WithLp.ofLp (U : BeamEnergySpace)).1).1 -
      vH.1 := by
    dsimp only [fH, F]
    rw [resolventResidual_def, beamGenerator_apply_eq U hv hp hM_ae]
    rfl
  have hden_cont : ContinuousOn (fun s ↦ (riccatiDenom a lam s)⁻¹) (Icc (0 : ℝ) ξ) :=
    ContinuousOn.inv₀
      ((continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ha_cont))).mono (Icc_subset_Ico_right hξ1))
      fun s _ ↦ riccatiDenom_ne_zero a lam s
  have hw_cont : ContinuousOn (riccatiWeight a lam) (Icc (0 : ℝ) ξ) :=
    (continuousOn_riccatiWeight ha_cont lam).mono (Icc_subset_Ico_right hξ1)
  have hI2_v_cont : ContinuousOn (fun s ↦ ∫ r in s..ξ, ∫ q in r..ξ, vH.toFun q) (Icc (0 : ℝ) ξ) :=
    (continuousOn_iterated_tail_integral (by norm_num) (hξ1.le.trans (by norm_num)) hξ0.le
      vH.continuousOn_toFun).2
  have hI2_g_cont : ContinuousOn (fun s ↦ ∫ r in s..ξ, ∫ q in r..ξ, gL2 q) (Icc (0 : ℝ) ξ) := by
    have hI1 := continuousOn_tail_integral hξ0.le
      (intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ0.le (hξ1.le.trans (by norm_num)))
    exact continuousOn_tail_integral hξ0.le (hI1.intervalIntegrable_of_Icc hξ0.le)
  let K_ilam : ℝ → ℂ := fun s ↦ ((lam : ℂ) * I) / riccatiDenom a lam s
  have hKilam_cont : ContinuousOn K_ilam (Icc (0 : ℝ) ξ) :=
    continuousOn_const.mul hden_cont
  have hv''_ae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) ξ)),
      (vH.1 : BeamL2) s =
        ((lam : ℂ) ^ 2 / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, vH.toFun q) +
        K_ilam s * M ξ -
        K_ilam s * ((ξ - s : ℝ) : ℂ) * M' ξ +
        K_ilam s * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q) -
        (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s := by
    have hsub : volume.restrict (Ioo (0 : ℝ) ξ) ≤ beamMeasure :=
      Measure.restrict_mono_set volume (Ioo_subset_Ioo (by norm_num) (hξ1.le.trans (by norm_num)))
    filter_upwards [hM_ae.filter_mono (Measure.ae_mono' hsub.absolutelyContinuous),
      (Lp.coeFn_sub (((lam : ℂ) * I) • ((WithLp.ofLp (U : BeamEnergySpace)).1).1) vH.1).filter_mono
        (Measure.ae_mono' hsub.absolutelyContinuous),
      (Lp.coeFn_smul ((lam : ℂ) * I) ((WithLp.ofLp (U : BeamEnergySpace)).1).1).filter_mono
        (Measure.ae_mono' hsub.absolutelyContinuous),
      ae_restrict_mem measurableSet_Ioo] with s hMs hf1 hf2 hsIoo
    have ha_pos : dampingCoeff a s = a s := dampingCoeff_of_pos a hsIoo.1
    have hf_pt : (fH.1 : BeamL2) s =
        ((lam : ℂ) * I) * (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) s -
          (vH.1 : BeamL2) s := by
      rw [hf_eq, hf1, Pi.sub_apply, hf2, Pi.smul_apply, smul_eq_mul]
    have hden_ne : riccatiDenom a lam s ≠ 0 := riccatiDenom_ne_zero a lam s
    have hrel : riccatiDenom a lam s * (vH.1 : BeamL2) s =
        ((lam : ℂ) * I) * M s - (fH.1 : BeamL2) s := by
      rw [hMs, ha_pos, hf_pt, riccatiDenom_def]
      ring
    have hv_div : (vH.1 : BeamL2) s = K_ilam s * M s -
        (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s := by
      apply mul_left_cancel₀ hden_ne
      rw [hrel, mul_sub]
      dsimp only [K_ilam]
      field_simp [hden_ne]
    rw [hv_div]
    have hm_ftc := moment_double_ftc_eq U hv hp hM_ae lam hsIoo.1.le hsIoo.2.le
      (hξ1.le.trans (by norm_num))
    dsimp only [F, gL2] at hm_ftc
    rw [hm_ftc]
    dsimp only [K_ilam]
    have hilam_sq : ((lam : ℂ) * I) * ((lam : ℂ) * I) = -((lam : ℂ) ^ 2) := by
      calc ((lam : ℂ) * I) * ((lam : ℂ) * I) = (lam : ℂ) ^ 2 * I ^ 2 := by ring
        _ = -((lam : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    calc ((lam : ℂ) * I) / riccatiDenom a lam s *
          ((M ξ - M' ξ * ((ξ - s : ℝ) : ℂ) -
            (lam : ℂ) * I * ∫ r in s..ξ, ∫ q in r..ξ, vH.toFun q) +
            ∫ r in s..ξ, ∫ q in r..ξ, gL2 q) -
        1 / riccatiDenom a lam s * (fH.1 : BeamL2) s
        = ((lam : ℂ) * I) / riccatiDenom a lam s * M ξ -
          ((lam : ℂ) * I) / riccatiDenom a lam s * ((ξ - s : ℝ) : ℂ) * M' ξ -
          (((lam : ℂ) * I) * ((lam : ℂ) * I)) / riccatiDenom a lam s *
            (∫ r in s..ξ, ∫ q in r..ξ, vH.toFun q) +
          ((lam : ℂ) * I) / riccatiDenom a lam s * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q) -
          1 / riccatiDenom a lam s * (fH.1 : BeamL2) s := by ring
      _ = (lam : ℂ) ^ 2 / riccatiDenom a lam s * (∫ r in s..ξ, ∫ q in r..ξ, vH.toFun q) +
          ((lam : ℂ) * I) / riccatiDenom a lam s * M ξ -
          ((lam : ℂ) * I) / riccatiDenom a lam s * ((ξ - s : ℝ) : ℂ) * M' ξ +
          ((lam : ℂ) * I) / riccatiDenom a lam s * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q) -
          1 / riccatiDenom a lam s * (fH.1 : BeamL2) s := by
          rw [hilam_sq]; ring
  have hv_ftc := vH_double_ftc_eq vH (by linarith [hx.1]) hx.2 (hξ1.le.trans (by norm_num))
  have hint_t_eq : ∀ t ∈ uIcc x ξ,
      (∫ s in t..ξ, (vH.1 : BeamL2) s) +
        (∫ s in t..ξ, riccatiWeight a lam s * riccatiZPlus a vH lam ξ s) =
      (∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) +
        M ξ * (∫ s in t..ξ, K_ilam s) -
        M' ξ * (∫ s in t..ξ, K_ilam s * ((ξ - s : ℝ) : ℂ)) +
        (∫ s in t..ξ, K_ilam s * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) -
        (∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s) := by
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    have hsub_t : Icc t ξ ⊆ Icc (0 : ℝ) ξ := Icc_subset_Icc_left (hx.1.trans ht.1)
    have h1_int : IntervalIntegrable (fun s ↦ (vH.1 : BeamL2) s) volume t ξ :=
      intervalIntegrable_beamL2_sub vH.1 (by linarith [hx.1, ht.1]) ht.2
        (hξ1.le.trans (by norm_num))
    have h2_int : IntervalIntegrable
        (fun s ↦ riccatiWeight a lam s * riccatiZPlus a vH lam ξ s) volume t ξ :=
      ((hw_cont.mul (continuousOn_riccatiZPlus ha_cont vH lam hξ0.le hξ1)).mono
        hsub_t).intervalIntegrable_of_Icc ht.2
    have h3_int : IntervalIntegrable (fun s ↦ riccatiWeight a lam s * vH.toFun s) volume t ξ :=
      ((hw_cont.mul (vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num)
        (hξ1.le.trans (by norm_num))))).mono hsub_t).intervalIntegrable_of_Icc ht.2
    have h4_int : IntervalIntegrable (fun s ↦ K_ilam s) volume t ξ :=
      (hKilam_cont.mono hsub_t).intervalIntegrable_of_Icc ht.2
    have h5_int : IntervalIntegrable (fun s ↦ K_ilam s * ((ξ - s : ℝ) : ℂ)) volume t ξ :=
      ((hKilam_cont.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.sub continuousOn_id))).mono hsub_t).intervalIntegrable_of_Icc ht.2
    have h6_int : IntervalIntegrable
        (fun s ↦ K_ilam s * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) volume t ξ :=
      ((hKilam_cont.mul hI2_g_cont).mono hsub_t).intervalIntegrable_of_Icc ht.2
    have h7_int : IntervalIntegrable
        (fun s ↦ (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s) volume t ξ :=
      (intervalIntegrable_beamL2_sub fH.1 (by linarith [hx.1, ht.1]) ht.2
        (hξ1.le.trans (by norm_num))).continuousOn_mul
        ((uIcc_of_le ht.2) ▸ ((continuousOn_const.mul hden_cont).mono hsub_t))
    rw [← intervalIntegral.integral_add h1_int h2_int,
      ← intervalIntegral.integral_const_mul (M ξ),
      ← intervalIntegral.integral_const_mul (M' ξ),
      ← intervalIntegral.integral_add h3_int (h4_int.const_mul _),
      ← intervalIntegral.integral_sub (h3_int.add (h4_int.const_mul _)) (h5_int.const_mul _),
      ← intervalIntegral.integral_add
        ((h3_int.add (h4_int.const_mul _)).sub (h5_int.const_mul _)) h6_int,
      ← intervalIntegral.integral_sub
        (((h3_int.add (h4_int.const_mul _)).sub (h5_int.const_mul _)).add h6_int) h7_int]
    refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.2,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (hx.1.trans ht.1)) hv''_ae] with s hs
    rw [hs, riccatiZPlus_apply, mul_add, ← mul_assoc, ← sq, riccatiWeight_sq]
    ring
  have hcont_outer : ∀ (φ : ℝ → ℂ), ContinuousOn φ (Icc (0 : ℝ) ξ) →
      IntervalIntegrable (fun t ↦ ∫ s in t..ξ, φ s) volume x ξ := fun φ hφ ↦
    ((continuousOn_tail_integral hξ0.le (hφ.intervalIntegrable_of_Icc hξ0.le)).mono
      (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
  have hcont_l2_outer : ∀ (g : BeamL2) (ψ : ℝ → ℂ), ContinuousOn ψ (Icc (0 : ℝ) ξ) →
      IntervalIntegrable (fun t ↦ ∫ s in t..ξ, ψ s * g s) volume x ξ := fun g ψ hψ ↦ by
    have hψg_int : IntervalIntegrable (fun s ↦ ψ s * g s) volume 0 ξ :=
      (intervalIntegrable_beamL2_sub g (by norm_num) hξ0.le
        (hξ1.le.trans (by norm_num))).continuousOn_mul ((uIcc_of_le hξ0.le) ▸ hψ)
    exact ((continuousOn_tail_integral hξ0.le hψg_int).mono
      (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
  have ho1 := hcont_l2_outer vH.1 (fun _ ↦ 1) continuousOn_const
  simp only [one_mul] at ho1
  have ho2 := hcont_outer _ (hw_cont.mul (continuousOn_riccatiZPlus ha_cont vH lam hξ0.le hξ1))
  have ho3 := hcont_outer _ (hw_cont.mul (vH.continuousOn_toFun.mono
    (Icc_subset_Icc (by norm_num) (hξ1.le.trans (by norm_num)))))
  have ho4 := hcont_outer _ hKilam_cont
  have ho5 := hcont_outer (fun s ↦ K_ilam s * ((ξ - s : ℝ) : ℂ))
    (hKilam_cont.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub continuousOn_id)))
  have ho6 := hcont_outer _ (hKilam_cont.mul hI2_g_cont)
  have ho7 := hcont_l2_outer fH.1 (fun s ↦ 1 / riccatiDenom a lam s)
    (continuousOn_const.mul hden_cont)
  have houter_eq : (∫ t in x..ξ, ∫ s in t..ξ, (vH.1 : BeamL2) s) +
      (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZPlus a vH lam ξ s) =
      (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) +
      M ξ * (∫ t in x..ξ, ∫ s in t..ξ, K_ilam s) -
      M' ξ * (∫ t in x..ξ, ∫ s in t..ξ, K_ilam s * ((ξ - s : ℝ) : ℂ)) +
      (∫ t in x..ξ, ∫ s in t..ξ, K_ilam s * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) -
      (∫ t in x..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s) := by
    have h_lhs : (∫ t in x..ξ, ∫ s in t..ξ, (vH.1 : BeamL2) s) +
        (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZPlus a vH lam ξ s) =
        ∫ t in x..ξ, ((∫ s in t..ξ, (vH.1 : BeamL2) s) +
          (∫ s in t..ξ, riccatiWeight a lam s * riccatiZPlus a vH lam ξ s)) :=
      (intervalIntegral.integral_add ho1 ho2).symm
    have h_rhs : ∫ t in x..ξ, ((∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) +
          M ξ * (∫ s in t..ξ, K_ilam s) -
          M' ξ * (∫ s in t..ξ, K_ilam s * ((ξ - s : ℝ) : ℂ)) +
          (∫ s in t..ξ, K_ilam s * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) -
          (∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s)) =
        (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) +
        M ξ * (∫ t in x..ξ, ∫ s in t..ξ, K_ilam s) -
        M' ξ * (∫ t in x..ξ, ∫ s in t..ξ, K_ilam s * ((ξ - s : ℝ) : ℂ)) +
        (∫ t in x..ξ, ∫ s in t..ξ, K_ilam s * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)) -
        (∫ t in x..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s) := by
      have h12 := ho3.add (ho4.const_mul (M ξ))
      have h123 := h12.sub (ho5.const_mul (M' ξ))
      have h1234 := h123.add ho6
      dsimp only [Pi.mul_apply] at ho3 ho6 h12 h123 h1234
      rw [intervalIntegral.integral_sub h1234 ho7,
        intervalIntegral.integral_add h123 ho6,
        intervalIntegral.integral_sub h12 (ho5.const_mul (M' ξ)),
        intervalIntegral.integral_add ho3 (ho4.const_mul (M ξ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [h_lhs, ← h_rhs]
    exact intervalIntegral.integral_congr hint_t_eq
  have hv_int_eq := eq_sub_of_add_eq houter_eq
  rw [riccatiZPlus_apply, hv_ftc, riccatiZZeroPlus_apply]
  dsimp only [F, fH, gL2, K_ilam] at hv_int_eq ⊢
  simp only [div_eq_mul_inv, one_mul] at hv_int_eq ⊢
  rw [hv_int_eq]
  ring

/-- **Volterra integral equation for `riccatiZMinus`**:
for `0 < ξ < 1` and `x ∈ [0, ξ]`,
`riccatiZMinus a vH lam ξ x = riccatiZZeroMinus a U vH M M' lam ξ x +`
`∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZMinus a vH lam ξ s`. -/
theorem riccatiZMinus_volterra_eq {a : ℝ → ℝ} (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    (U : (beamGenerator a).domain) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    {M M' : ℝ → ℂ} (hp : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    (lam : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) ξ) :
    riccatiZMinus a vH lam ξ x =
      riccatiZZeroMinus a U vH M M' lam ξ x +
        ∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZMinus a vH lam ξ s := by
  have hplus := riccatiZPlus_volterra_eq ha_cont U hv hp hM_ae lam hξ0 hξ1 hx
  have hw_cont : ContinuousOn (riccatiWeight a lam) (Icc (0 : ℝ) ξ) :=
    (continuousOn_riccatiWeight ha_cont lam).mono (Icc_subset_Ico_right hξ1)
  have h_outer_wv : ∀ {φ : ℝ → ℂ}, ContinuousOn φ (Icc (0 : ℝ) ξ) →
      IntervalIntegrable (fun t ↦ ∫ s in t..ξ, φ s) volume x ξ := fun {φ} hφ ↦
    ((continuousOn_tail_integral hξ0.le (hφ.intervalIntegrable_of_Icc hξ0.le)).mono
      (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
  have h1 := h_outer_wv (hw_cont.mul (continuousOn_riccatiZPlus ha_cont vH lam hξ0.le hξ1))
  have h2 := h_outer_wv (hw_cont.mul (continuousOn_riccatiZMinus ha_cont vH lam hξ0.le hξ1))
  have hdiff : (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZMinus a vH lam ξ s) -
      (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZPlus a vH lam ξ s) =
      -2 * (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) := by
    have h12 := intervalIntegral.integral_sub h2 h1
    dsimp only [Pi.mul_apply] at h12
    rw [← h12, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx.2] at ht
    have hsub_t : Icc t ξ ⊆ Icc (0 : ℝ) ξ := Icc_subset_Icc_left (hx.1.trans ht.1)
    have ha : IntervalIntegrable (fun s ↦ riccatiWeight a lam s * riccatiZPlus a vH lam ξ s)
        volume t ξ :=
      ((hw_cont.mul (continuousOn_riccatiZPlus ha_cont vH lam hξ0.le hξ1)).mono
        hsub_t).intervalIntegrable_of_Icc ht.2
    have hb : IntervalIntegrable (fun s ↦ riccatiWeight a lam s * riccatiZMinus a vH lam ξ s)
        volume t ξ :=
      ((hw_cont.mul (continuousOn_riccatiZMinus ha_cont vH lam hξ0.le hξ1)).mono
        hsub_t).intervalIntegrable_of_Icc ht.2
    rw [← intervalIntegral.integral_sub hb ha, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [riccatiZPlus_apply, riccatiZMinus_apply]; ring
  have hzp : riccatiZPlus a vH lam ξ x + riccatiZMinus a vH lam ξ x =
      2 * riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) := by
    dsimp only [riccatiZPlus_apply, riccatiZMinus_apply]; ring
  have hzz : riccatiZZeroPlus a U vH M M' lam ξ x + riccatiZZeroMinus a U vH M M' lam ξ x =
      2 * riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) +
        2 * (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) := by
    dsimp only [riccatiZZeroPlus_apply, riccatiZZeroMinus_apply]; ring
  calc riccatiZMinus a vH lam ξ x
      = (2 * riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s)) -
          riccatiZPlus a vH lam ξ x := eq_sub_of_add_eq' hzp
    _ = (riccatiZZeroPlus a U vH M M' lam ξ x + riccatiZZeroMinus a U vH M M' lam ξ x -
          2 * (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s)) -
          (riccatiZZeroPlus a U vH M M' lam ξ x -
            ∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZPlus a vH lam ξ s) := by
        rw [hplus]; linear_combination -hzz
    _ = riccatiZZeroMinus a U vH M M' lam ξ x +
          ∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * riccatiZMinus a vH lam ξ s := by
        linear_combination -hdiff

/-- **Volterra contraction bound**: if `z` solves
`z x = z₀ x + σ * ∫ t in x..ξ, ∫ s in t..ξ, K s * z s` on `[c, ξ]` (`0 ≤ c ≤ ξ`) with `‖σ‖ ≤ 1`
and `(ξ - c) * ∫ s in c..ξ, ‖K s‖ ≤ 1 / 2`, then
`∀ x ∈ Icc c ξ, ‖z x‖ ≤ 2 * sSup ((fun y ↦ ‖z₀ y‖) '' Icc c ξ)`. -/
theorem volterra_sup_bound_of_double_integral_le_half {z z₀ K : ℝ → ℂ} {σ : ℂ} {c ξ : ℝ}
    (hcξ : c ≤ ξ) (hσ : ‖σ‖ ≤ 1)
    (hz_cont : ContinuousOn z (Icc c ξ)) (hz₀_cont : ContinuousOn z₀ (Icc c ξ))
    (hK_cont : ContinuousOn K (Icc c ξ))
    (hvol : ∀ x ∈ Icc c ξ, z x = z₀ x + σ * ∫ t in x..ξ, ∫ s in t..ξ, K s * z s)
    (hcontr : (ξ - c) * ∫ s in c..ξ, ‖K s‖ ≤ 1 / 2) :
    0 ≤ sSup ((fun y ↦ ‖z₀ y‖) '' Icc c ξ) ∧
      ∀ x ∈ Icc c ξ, ‖z x‖ ≤ 2 * sSup ((fun y ↦ ‖z₀ y‖) '' Icc c ξ) := by
  have hne : (Icc c ξ).Nonempty := ⟨c, left_mem_Icc.mpr hcξ⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hz_cont.norm
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hz₀_cont.norm
  set M₀ : ℝ := sSup ((fun y ↦ ‖z₀ y‖) '' Icc c ξ)
  have hM₀_eq : M₀ = ‖z₀ y₀‖ := by
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy₀_max hy
    · exact le_csSup (isCompact_Icc.image_of_continuousOn hz₀_cont.norm).bddAbove
        (mem_image_of_mem _ hy₀_mem)
  have hM₀_nonneg : 0 ≤ M₀ := hM₀_eq ▸ norm_nonneg (z₀ y₀)
  have hKz_cont : ContinuousOn (fun s ↦ K s * z s) (Icc c ξ) := hK_cont.mul hz_cont
  have hKz_int : IntervalIntegrable (fun s ↦ K s * z s) volume c ξ :=
    hKz_cont.intervalIntegrable_of_Icc hcξ
  have hK_norm_int : IntervalIntegrable (fun s ↦ ‖K s‖) volume c ξ :=
    hK_cont.norm.intervalIntegrable_of_Icc hcξ
  have h_inner_bound : ∀ t ∈ Icc x₀ ξ,
      ‖∫ s in t..ξ, K s * z s‖ ≤ (∫ s in c..ξ, ‖K s‖) * ‖z x₀‖ := fun t ht ↦ by
    have ht_icc : t ∈ Icc c ξ := ⟨hx₀_mem.1.trans ht.1, ht.2⟩
    calc ‖∫ s in t..ξ, K s * z s‖
        ≤ ∫ s in t..ξ, ‖K s * z s‖ := intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ∫ s in t..ξ, ‖K s‖ * ‖z x₀‖ := by
          refine intervalIntegral.integral_mono_on ht.2
            (hKz_int.norm.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht_icc.1 ht_icc.2)
              right_mem_uIcc))
            ((hK_norm_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht_icc.1 ht_icc.2)
              right_mem_uIcc)).mul_const _) fun s hs ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hx₀_max ⟨ht_icc.1.trans hs.1, hs.2⟩) (norm_nonneg _)
      _ ≤ ∫ s in c..ξ, ‖K s‖ * ‖z x₀‖ := by
          refine intervalIntegral.integral_mono_interval ht_icc.1 ht.2 le_rfl
            (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (hK_norm_int.mul_const _)
      _ = (∫ s in c..ξ, ‖K s‖) * ‖z x₀‖ := intervalIntegral.integral_mul_const _ _
  have h_outer_bound : ‖∫ t in x₀..ξ, ∫ s in t..ξ, K s * z s‖ ≤ (1 / 2) * ‖z x₀‖ := by
    have hI1_int : IntervalIntegrable (fun t ↦ ∫ s in t..ξ, K s * z s) volume x₀ ξ :=
      ((continuousOn_tail_integral hcξ hKz_int).mono
        (Icc_subset_Icc_left hx₀_mem.1)).intervalIntegrable_of_Icc hx₀_mem.2
    calc ‖∫ t in x₀..ξ, ∫ s in t..ξ, K s * z s‖
        ≤ ∫ t in x₀..ξ, ‖∫ s in t..ξ, K s * z s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx₀_mem.2
      _ ≤ ∫ _ in x₀..ξ, ((∫ s in c..ξ, ‖K s‖) * ‖z x₀‖) :=
          intervalIntegral.integral_mono_on hx₀_mem.2 hI1_int.norm intervalIntegrable_const
            h_inner_bound
      _ = ((∫ s in c..ξ, ‖K s‖) * ‖z x₀‖) * (ξ - x₀) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ = ((ξ - x₀) * ∫ s in c..ξ, ‖K s‖) * ‖z x₀‖ := by ring
      _ ≤ ((ξ - c) * ∫ s in c..ξ, ‖K s‖) * ‖z x₀‖ := by
          have hK_int_nn : 0 ≤ ∫ s in c..ξ, ‖K s‖ :=
            intervalIntegral.integral_nonneg hcξ fun _ _ ↦ norm_nonneg _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [hx₀_mem.1]) hK_int_nn) (norm_nonneg _)
      _ ≤ (1 / 2) * ‖z x₀‖ := mul_le_mul_of_nonneg_right hcontr (norm_nonneg _)
  have hzx₀_le : ‖z x₀‖ ≤ 2 * M₀ := by
    have hstep : ‖z x₀‖ ≤ M₀ + (1 / 2) * ‖z x₀‖ := by
      calc ‖z x₀‖ = ‖z₀ x₀ + σ * ∫ t in x₀..ξ, ∫ s in t..ξ, K s * z s‖ := by
            rw [hvol x₀ hx₀_mem]
        _ ≤ ‖z₀ x₀‖ + ‖σ * ∫ t in x₀..ξ, ∫ s in t..ξ, K s * z s‖ := norm_add_le _ _
        _ ≤ ‖z₀ x₀‖ + ‖σ‖ * ‖∫ t in x₀..ξ, ∫ s in t..ξ, K s * z s‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ M₀ + 1 * ((1 / 2) * ‖z x₀‖) := by
            have hz₀_le : ‖z₀ x₀‖ ≤ M₀ := by rw [hM₀_eq]; exact hy₀_max hx₀_mem
            exact add_le_add hz₀_le (mul_le_mul hσ h_outer_bound (norm_nonneg _) zero_le_one)
        _ = M₀ + (1 / 2) * ‖z x₀‖ := by ring
    linarith
  exact ⟨hM₀_nonneg, fun x hx ↦ (hx₀_max hx).trans hzx₀_le⟩

end VolterraEquation

/-! ### Section 4: Hardy bounds and interface estimates at `x = 0` (`(4.66)`–`(4.72)`) -/

section InterfaceBounds

private lemma weighted_hardy_step {α₁ β₁ : ℝ}
    (h : (1 < α₁ ∧ α₁ - 2 ≤ β₁) ∨ (α₁ = 1 ∧ β₁ = 0) ∨ (0 ≤ α₁ ∧ α₁ < 1 ∧ -1 < β₁)) :
    ∃ C > (0 : ℝ), ∀ y : ℝ → ℂ,
      ContinuousOn y (Ioc 0 1) →
      (∀ ε ∈ Ioo 0 1, TauCeti.IsInH1Interval ε 1 y) →
      y 1 = 0 →
      IntegrableOn (fun x ↦ x ^ α₁ * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume →
      IntegrableOn (fun x ↦ x ^ β₁ * ‖y x‖ ^ 2) (Ioo 0 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ β₁ * ‖y x‖ ^ 2 ≤
          C * ∫ x in Ioo (0 : ℝ) 1, x ^ α₁ * ‖deriv y x‖ ^ 2 := by
  rcases h with h1 | ⟨rfl, rfl⟩ | h3
  · exact weighted_hardy_power_Ioo (Or.inl h1)
  · obtain ⟨C, hCpos, hC⟩ := weighted_hardy_critical_Ioo zero_le_one (by norm_num)
    refine ⟨C, hCpos, fun y hy1 hy2 hy3 hy4 ↦ ?_⟩
    simpa only [Real.rpow_one, Real.rpow_zero, one_mul] using hC y hy1 hy2 hy3 hy4
  · exact weighted_hardy_power_Ioo (Or.inr h3)

/-- Two-step weighted Hardy inequality bounding `∫ x ^ β * ‖vH x‖²` by `∫ a x * ‖vH'' x‖²`. -/
theorem hardy_double_weighted_vH_bound {a : ℝ → ℝ} {α c_a β βBar : ℝ}
    (hα : 0 < α) (hc : 0 < c_a) (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) {M_a : ℝ}
    (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    (hβ_gt : -1 < β) (hpair : IsHardyExponentPair α β βBar) :
    ∃ C > (0 : ℝ), ∀ (vH : BeamH2Zero),
      IntegrableOn (fun x ↦ x ^ β * ‖vH.toFun x‖ ^ 2) (Ioo (0 : ℝ) 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖vH.toFun x‖ ^ 2 ≤
          C * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
  rcases hpair with ⟨_, hβBar_gt, h1a, h1b, h1c, h2a, h2b, h2c⟩
  have hstep1_hyp :
      (1 < α ∧ α - 2 ≤ βBar) ∨ (α = 1 ∧ βBar = 0) ∨ (0 ≤ α ∧ α < 1 ∧ -1 < βBar) := by
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · exact Or.inr (Or.inr ⟨hα.le, hlt, h1c hα.le hlt⟩)
    · exact Or.inr (Or.inl ⟨rfl, h1b rfl⟩)
    · exact Or.inl ⟨hgt, h1a hgt⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := weighted_hardy_step hstep1_hyp
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :
      ∃ C₂ > (0 : ℝ), ∀ y : ℝ → ℂ,
        ContinuousOn y (Ioc 0 1) →
        (∀ ε ∈ Ioo 0 1, TauCeti.IsInH1Interval ε 1 y) →
        y 1 = 0 →
        IntegrableOn (fun x ↦ x ^ βBar * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume →
        IntegrableOn (fun x ↦ x ^ β * ‖y x‖ ^ 2) (Ioo 0 1) volume ∧
          ∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖y x‖ ^ 2 ≤
            C₂ * ∫ x in Ioo (0 : ℝ) 1, x ^ βBar * ‖deriv y x‖ ^ 2 := by
    by_cases hβBar_neg : βBar < 0
    · obtain ⟨C₂, hC₂_pos, hC₂⟩ := weighted_hardy_power_Ioo (α := 0) (β := β)
        (Or.inr ⟨le_rfl, zero_lt_one, hβ_gt⟩)
      refine ⟨C₂, hC₂_pos, fun y hy1 hy2 hy3 hy4 ↦ ?_⟩
      have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
          x ^ (0 : ℝ) * ‖deriv y x‖ ^ 2 ≤ x ^ βBar * ‖deriv y x‖ ^ 2 := fun x hx ↦
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hβBar_neg.le) (sq_nonneg _)
      have hy4_0 : IntegrableOn (fun x ↦ x ^ (0 : ℝ) * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume := by
        have hmeas_d : AEStronglyMeasurable (deriv y) (volume.restrict (Ioo 0 1)) := by
          let I : ℕ → Set ℝ := fun n ↦ Ioo (1 / (n + 2 : ℝ)) 1
          have hU : (⋃ n : ℕ, I n) = Ioo 0 1 := by
            ext x; simp only [mem_iUnion, mem_Ioo, I]
            refine ⟨fun ⟨_, hn1, hn2⟩ ↦ ⟨lt_trans (by positivity) hn1, hn2⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
            obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
            refine ⟨n, ?_, hx1⟩
            rw [one_div, inv_lt_comm₀ (by positivity) hx0]; linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [← hU, aestronglyMeasurable_iUnion_iff]
          intro n
          exact (hy2 (1 / (n + 2 : ℝ))
            ⟨by positivity, (div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
              (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩).memLp_deriv.aestronglyMeasurable
        refine hy4.mono' (AEStronglyMeasurable.mul
          ((ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id)
            (fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne')).aestronglyMeasurable
            measurableSet_Ioo) (hmeas_d.norm.pow 2)) ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun x hx ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))]
        exact hpt x hx
      obtain ⟨hint0, hle0⟩ := hC₂ y hy1 hy2 hy3 hy4_0
      exact ⟨hint0, hle0.trans
        (mul_le_mul_of_nonneg_left (setIntegral_mono_on hy4_0 hy4 measurableSet_Ioo hpt)
          hC₂_pos.le)⟩
    · push Not at hβBar_neg
      have hstep2_hyp : (1 < βBar ∧ βBar - 2 ≤ β) ∨ (βBar = 1 ∧ β = 0) ∨
          (0 ≤ βBar ∧ βBar < 1 ∧ -1 < β) := by
        rcases lt_trichotomy βBar 1 with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨hβBar_neg, hlt, h2c hβBar_neg hlt⟩)
        · exact Or.inr (Or.inl ⟨rfl, h2b rfl⟩)
        · exact Or.inl ⟨hgt, h2a hgt⟩
      exact weighted_hardy_step hstep2_hyp
  refine ⟨C₂ * C₁ * c_a⁻¹, by positivity, fun vH ↦ ?_⟩
  have hmono01 : Ioo (0 : ℝ) 1 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo_left (by norm_num)
  have hsq_beam : IntegrableOn (fun x ↦ ‖(vH.1 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp vH.1).aestronglyMeasurable).mp (Lp.memLp vH.1)
  have hsq_v'' : IntegrableOn (fun x ↦ ‖(vH.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    hsq_beam.mono_set hmono01
  have ha_v''_int : IntegrableOn (fun x ↦ a x * ‖(vH.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume := by
    refine hsq_v''.bdd_mul (c := max M_a 0)
      ((ha_cont.aestronglyMeasurable measurableSet_Ico).mono_set Ioo_subset_Ico_self) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ ?_
    have ha_nn : 0 ≤ a x := (mul_nonneg hc.le (Real.rpow_nonneg hx.1.le _)).trans (ha_low x hx)
    rw [Real.norm_of_nonneg ha_nn]
    exact (ha_bdd x ⟨hx.1.le, hx.2⟩).trans (le_max_left _ _)
  have hxα_v''_int : IntegrableOn (fun x ↦ x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume := by
    refine (ha_v''_int.const_mul c_a⁻¹).mono'
      (((ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id)
        (fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne')).aestronglyMeasurable
        measurableSet_Ioo).mul
        ((Lp.memLp vH.1).aestronglyMeasurable.mono_set hmono01 |>.norm.pow 2))
      ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))]
    have hmul : c_a * (x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2) ≤ a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
      calc c_a * (x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2)
          = (c_a * x ^ α) * ‖(vH.1 : BeamL2) x‖ ^ 2 := by ring
        _ ≤ a x * ‖(vH.1 : BeamL2) x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (ha_low x hx) (sq_nonneg _)
    exact (le_inv_mul_iff₀ hc).mpr hmul
  have hd_v'_ae : (fun x ↦ x ^ α * ‖deriv vH.derivFun x‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hmono01 vH.deriv_derivFun_ae_eq] with x hx
    rw [hx]
  have hy'_int : IntegrableOn (fun x ↦ x ^ α * ‖deriv vH.derivFun x‖ ^ 2) (Ioo 0 1) volume :=
    hxα_v''_int.congr_fun_ae hd_v'_ae.symm
  obtain ⟨hv'_int, hv'_le⟩ := hC₁ vH.derivFun
    (vH.continuousOn_derivFun.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))))
    (fun ε hε ↦ by
      have hsub_ε : Icc ε 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by linarith [hε.1])
      refine TauCeti.isInH1Interval_of_integral_eq_sub (vH.continuousOn_derivFun.mono hsub_ε)
        ((Lp.memLp vH.1).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_left (by linarith [hε.1])) le_rfl))
        fun x hx ↦ ?_
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_beamL2_sub vH.1 (c := -1) (d := ε) (by norm_num)
          (by linarith [hε.1]) hε.2.le)
        (intervalIntegrable_beamL2_sub vH.1 (c := ε) (d := x) (by linarith [hε.1])
          hx.1.le hx.2.le)
      have hsub : vH.derivFun x - vH.derivFun ε = ∫ s in ε..x, (vH.1 : BeamL2) s := by
        change (∫ s in (-1 : ℝ)..x, (vH.1 : BeamL2) s) -
          (∫ s in (-1 : ℝ)..ε, (vH.1 : BeamL2) s) = ∫ s in ε..x, (vH.1 : BeamL2) s
        rw [← hadj]; ring
      exact hsub.symm)
    vH.derivFun_one hy'_int
  have hd_v_ae : (fun x ↦ x ^ βBar * ‖deriv vH.toFun x‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ x ^ βBar * ‖vH.derivFun x‖ ^ 2 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦ by
      rw [(vH.hasDerivAt_toFun (hmono01 hx)).deriv]
  have hy_int : IntegrableOn (fun x ↦ x ^ βBar * ‖deriv vH.toFun x‖ ^ 2) (Ioo 0 1) volume :=
    hv'_int.congr_fun_ae hd_v_ae.symm
  obtain ⟨hv_int, hv_le⟩ := hC₂ vH.toFun
    (vH.continuousOn_toFun.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))))
    (fun ε hε ↦ by
      have hsub_ε : Icc ε 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by linarith [hε.1])
      have hint_df : IntervalIntegrable vH.derivFun volume (-1) 1 :=
        vH.continuousOn_derivFun.intervalIntegrable_of_Icc (by norm_num)
      have hmem_df : MemLp vH.derivFun 2 (volume.restrict (Ioo (-1) 1)) :=
        (memLp_two_iff_integrable_sq_norm
          ((vH.continuousOn_derivFun.aestronglyMeasurable measurableSet_Icc).mono_set
            Ioo_subset_Icc_self)).mpr
          ((vH.continuousOn_derivFun.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      refine TauCeti.isInH1Interval_of_integral_eq_sub (vH.continuousOn_toFun.mono hsub_ε)
        (hmem_df.mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_left (by linarith [hε.1])) le_rfl))
        fun x hx ↦ ?_
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_df.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (mem_uIcc_of_le (a := -1) (b := 1) (by linarith [hε.1]) hε.2.le)))
        (hint_df.mono_set (uIcc_subset_uIcc
          (mem_uIcc_of_le (a := -1) (b := 1) (by linarith [hε.1]) hε.2.le)
          (mem_uIcc_of_le (a := -1) (b := 1) (by linarith [hε.1, hx.1]) hx.2.le)))
      have hsub : vH.toFun x - vH.toFun ε = ∫ t in ε..x, vH.derivFun t := by
        change (∫ t in (-1 : ℝ)..x, vH.derivFun t) -
          (∫ t in (-1 : ℝ)..ε, vH.derivFun t) = ∫ t in ε..x, vH.derivFun t
        rw [← hadj]; ring
      exact hsub.symm)
    vH.toFun_one hy_int
  rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hd_v_ae)]
    at hv_le
  rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hd_v'_ae)]
    at hv'_le
  have hxα_le_a : ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤
      c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on hxα_v''_int (ha_v''_int.const_mul c_a⁻¹) measurableSet_Ioo
      fun x hx ↦ ?_
    have hmul : c_a * (x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2) ≤ a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
      calc c_a * (x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2)
          = (c_a * x ^ α) * ‖(vH.1 : BeamL2) x‖ ^ 2 := by ring
        _ ≤ a x * ‖(vH.1 : BeamL2) x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (ha_low x hx) (sq_nonneg _)
    exact (le_inv_mul_iff₀ hc).mpr hmul
  refine ⟨hv_int, ?_⟩
  calc ∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖vH.toFun x‖ ^ 2
      ≤ C₂ * ∫ x in Ioo (0 : ℝ) 1, x ^ βBar * ‖vH.derivFun x‖ ^ 2 := hv_le
    _ ≤ C₂ * (C₁ * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hv'_le hC₂_pos.le
    _ ≤ C₂ * (C₁ * (c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxα_le_a hC₁_pos.le) hC₂_pos.le
    _ = C₂ * C₁ * c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by ring

/-- Interval integrability congruence on `(c, d)` for `c ≤ d`. -/
theorem intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : IntervalIntegrable f volume c d)
    (hfg : ∀ s ∈ Ioo c d, f s = g s) :
    IntervalIntegrable g volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd] at hf ⊢
  refine hf.congr_fun_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall hfg

/-- Cauchy-Schwarz inequality `∫_t^ξ √(f s * g s) ≤ √(∫_0^ξ f s) * √(∫_0^1 g s)`. -/
theorem integral_sqrt_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ} {t ξ : ℝ}
    (ht0 : 0 ≤ t) (htξ : t ≤ ξ) (hξ1 : ξ ≤ 1)
    (hf_nn : ∀ s ∈ Ioo (0 : ℝ) ξ, 0 ≤ f s)
    (hg_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ g s)
    (hf_int : IntervalIntegrable f volume 0 ξ)
    (hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume)
    (hfg_int : IntervalIntegrable (fun s ↦ Real.sqrt (f s * g s)) volume t ξ) :
    ∫ s in t..ξ, Real.sqrt (f s * g s) ≤
      Real.sqrt (∫ s in (0 : ℝ)..ξ, f s) * Real.sqrt (∫ s in Ioo (0 : ℝ) 1, g s) := by
  rcases eq_or_lt_of_le htξ with rfl | htξ_lt
  · simp only [intervalIntegral.integral_same]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h0ξ : 0 ≤ ξ := ht0.trans htξ
  have hf_int_ioo : IntegrableOn f (Ioo (0 : ℝ) ξ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h0ξ).mp hf_int
  have hfg_int_ioo : IntegrableOn (fun s ↦ Real.sqrt (f s * g s)) (Ioo t ξ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htξ).mp hfg_int
  have hIf_nn : 0 ≤ ∫ s in (0 : ℝ)..ξ, f s := by
    rw [intervalIntegral.integral_of_le h0ξ, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo hf_nn
  have hIg_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, g s :=
    setIntegral_nonneg measurableSet_Ioo hg_nn
  set A : ℝ := Real.sqrt (∫ s in (0 : ℝ)..ξ, f s)
  set B : ℝ := Real.sqrt (∫ s in Ioo (0 : ℝ) 1, g s)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hsub_0ξ : Ioo t ξ ⊆ Ioo (0 : ℝ) ξ := Ioo_subset_Ioo_left ht0
  have hsub_01 : Ioo t ξ ⊆ Ioo (0 : ℝ) 1 := hsub_0ξ.trans (Ioo_subset_Ioo_right hξ1)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hIf0 : ∫ s in Ioo (0 : ℝ) ξ, f s = 0 := by
      have hsq := Real.sq_sqrt hIf_nn
      change A ^ 2 = ∫ s in (0 : ℝ)..ξ, f s at hsq
      rw [← hA0, sq, zero_mul, intervalIntegral.integral_of_le h0ξ,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsq
      exact hsq.symm
    have hfae : f =ᵐ[volume.restrict (Ioo (0 : ℝ) ξ)] 0 := by
      rw [← MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hf_nn)) hf_int_ioo]
      exact hIf0
    have hfgae : (fun s ↦ Real.sqrt (f s * g s)) =ᵐ[volume.restrict (Ioo t ξ)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_0ξ hfae] with s hs
      simp [hs]
    rw [intervalIntegral.integral_of_le htξ, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hfgae)]
    simp [mul_nonneg hA_nn hB_nn]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hIg0 : ∫ s in Ioo (0 : ℝ) 1, g s = 0 := by
      have hsq := Real.sq_sqrt hIg_nn
      change B ^ 2 = ∫ s in Ioo (0 : ℝ) 1, g s at hsq
      rw [← hB0, sq, zero_mul] at hsq
      exact hsq.symm
    have hgae : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      rw [← MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hg_nn)) hg_int]
      exact hIg0
    have hfgae : (fun s ↦ Real.sqrt (f s * g s)) =ᵐ[volume.restrict (Ioo t ξ)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_01 hgae] with s hs
      simp [hs]
    rw [intervalIntegral.integral_of_le htξ, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hfgae)]
    simp [mul_nonneg hA_nn hB_nn]
  have hpt : ∀ s ∈ Ioo t ξ,
      Real.sqrt (f s * g s) ≤ (1 / 2 : ℝ) * ((B / A) * f s + (A / B) * g s) := fun s hs ↦ by
    have hfs : 0 ≤ f s := hf_nn s (hsub_0ξ hs)
    have hgs : 0 ≤ g s := hg_nn s (hsub_01 hs)
    set u : ℝ := Real.sqrt (B / A) * Real.sqrt (f s)
    set w : ℝ := Real.sqrt (A / B) * Real.sqrt (g s)
    have huw : u * w = Real.sqrt (f s * g s) := by
      calc u * w = (Real.sqrt (B / A) * Real.sqrt (A / B)) *
              (Real.sqrt (f s) * Real.sqrt (g s)) := by dsimp only [u, w]; ring
        _ = Real.sqrt ((B / A) * (A / B)) * Real.sqrt (f s * g s) := by
              rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hfs]
        _ = 1 * Real.sqrt (f s * g s) := by
              rw [div_mul_div_cancel₀ hA_pos.ne', div_self hB_pos.ne', Real.sqrt_one]
        _ = Real.sqrt (f s * g s) := one_mul _
    have husq : u ^ 2 = (B / A) * f s := by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hfs]
    have hwsq : w ^ 2 = (A / B) * g s := by
      dsimp only [w]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hgs]
    linarith [two_mul_le_add_sq u w]
  have hrhs_int : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ((B / A) * f s + (A / B) * g s))
      (Ioo t ξ) volume :=
    (((hf_int_ioo.mono_set hsub_0ξ).const_mul (B / A)).add
      ((hg_int.mono_set hsub_01).const_mul (A / B))).const_mul (1 / 2)
  rw [intervalIntegral.integral_of_le htξ, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc ∫ s in Ioo t ξ, Real.sqrt (f s * g s)
      ≤ ∫ s in Ioo t ξ, (1 / 2 : ℝ) * ((B / A) * f s + (A / B) * g s) :=
        setIntegral_mono_on hfg_int_ioo hrhs_int measurableSet_Ioo hpt
    _ = (1 / 2 : ℝ) * (((B / A) * ∫ s in Ioo t ξ, f s) + ((A / B) * ∫ s in Ioo t ξ, g s)) := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add ((hf_int_ioo.mono_set hsub_0ξ).const_mul (B / A))
            ((hg_int.mono_set hsub_01).const_mul (A / B)),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ (1 / 2 : ℝ) * (((B / A) * ∫ s in Ioo (0 : ℝ) ξ, f s) +
          ((A / B) * ∫ s in Ioo (0 : ℝ) 1, g s)) := by
        have hle1 : ∫ s in Ioo t ξ, f s ≤ ∫ s in Ioo (0 : ℝ) ξ, f s :=
          setIntegral_mono_set hf_int_ioo
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hf_nn))
            hsub_0ξ.eventuallySubset
        have hle2 : ∫ s in Ioo t ξ, g s ≤ ∫ s in Ioo (0 : ℝ) 1, g s :=
          setIntegral_mono_set hg_int
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hg_nn))
            hsub_01.eventuallySubset
        have hstep_a : (B / A) * ∫ s in Ioo t ξ, f s ≤ (B / A) * ∫ s in Ioo (0 : ℝ) ξ, f s :=
          mul_le_mul_of_nonneg_left hle1 (div_nonneg hB_nn hA_nn)
        have hstep_b : (A / B) * ∫ s in Ioo t ξ, g s ≤ (A / B) * ∫ s in Ioo (0 : ℝ) 1, g s :=
          mul_le_mul_of_nonneg_left hle2 (div_nonneg hA_nn hB_nn)
        exact mul_le_mul_of_nonneg_left (add_le_add hstep_a hstep_b) (by norm_num)
    _ = (1 / 2 : ℝ) * ((B / A) * A ^ 2 + (A / B) * B ^ 2) := by
        have hA2 : A ^ 2 = ∫ s in (0 : ℝ)..ξ, f s := Real.sq_sqrt hIf_nn
        have hB2 : B ^ 2 = ∫ s in Ioo (0 : ℝ) 1, g s := Real.sq_sqrt hIg_nn
        rw [intervalIntegral.integral_of_le h0ξ, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hA2
        have hA2' : ∫ s in Ioo (0 : ℝ) ξ, f s = A ^ 2 := hA2.symm
        have hB2' : ∫ s in Ioo (0 : ℝ) 1, g s = B ^ 2 := hB2.symm
        rw [hA2', hB2']
    _ = A * B := by field_simp [hA_pos.ne', hB_pos.ne']; ring

/-- Continuity of the positive Volterra forcing term `riccatiZZeroPlus` on `[0, ξ]`. -/
theorem continuousOn_riccatiZZeroPlus {a : ℝ → ℝ} (ha : ContinuousOn a (Ico (0 : ℝ) 1))
    (U : (beamGenerator a).domain) (vH : BeamH2Zero) (M M' : ℝ → ℂ)
    (lam : ℝ) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ContinuousOn (riccatiZZeroPlus a U vH M M' lam ξ) (Icc (0 : ℝ) ξ) := by
  set F : BeamEnergySpace := resolventResidual a lam U
  set fH : BeamH2Zero := (WithLp.ofLp F).1
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  have hξ_le1 : ξ ≤ 1 := hξ1.le
  have hden_cont : ContinuousOn (fun s ↦ (riccatiDenom a lam s)⁻¹) (Icc (0 : ℝ) ξ) :=
    ContinuousOn.inv₀
      ((continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ha))).mono (Icc_subset_Ico_right hξ1))
      fun s _ ↦ riccatiDenom_ne_zero a lam s
  have hw_cont : ContinuousOn (riccatiWeight a lam) (Icc (0 : ℝ) ξ) :=
    (continuousOn_riccatiWeight ha lam).mono (Icc_subset_Ico_right hξ1)
  let K_ilam : ℝ → ℂ := fun s ↦ ((lam : ℂ) * I) / riccatiDenom a lam s
  have hKilam_cont : ContinuousOn K_ilam (Icc (0 : ℝ) ξ) :=
    continuousOn_const.mul hden_cont
  have hI2_v : ContinuousOn (fun x ↦ ∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) (Icc (0 : ℝ) ξ) :=
    (continuousOn_iterated_tail_integral (by norm_num) hξ_le1 hξ0 vH.continuousOn_toFun).2
  have hI2_g : ContinuousOn (fun s ↦ ∫ r in s..ξ, ∫ q in r..ξ, gL2 q) (Icc (0 : ℝ) ξ) := by
    have hI1 := continuousOn_tail_integral hξ0
      (intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ0 hξ_le1)
    exact continuousOn_tail_integral hξ0 (hI1.intervalIntegrable_of_Icc hξ0)
  have hcont_outer : ∀ {φ : ℝ → ℂ}, ContinuousOn φ (Icc (0 : ℝ) ξ) →
      ContinuousOn (fun x ↦ ∫ t in x..ξ, ∫ s in t..ξ, φ s) (Icc (0 : ℝ) ξ) := fun {φ} hφ ↦
    continuousOn_tail_integral hξ0
      ((continuousOn_tail_integral hξ0 (hφ.intervalIntegrable_of_Icc hξ0)).intervalIntegrable_of_Icc
        hξ0)
  have hcont_l2_outer : ∀ (g : BeamL2) (ψ : ℝ → ℂ), ContinuousOn ψ (Icc (0 : ℝ) ξ) →
      ContinuousOn (fun x ↦ ∫ t in x..ξ, ∫ s in t..ξ, ψ s * g s) (Icc (0 : ℝ) ξ) := fun g ψ hψ ↦ by
    have hψg_int : IntervalIntegrable (fun s ↦ ψ s * g s) volume 0 ξ :=
      (intervalIntegrable_beamL2_sub g (by norm_num) hξ0 hξ_le1).continuousOn_mul
        ((uIcc_of_le hξ0) ▸ hψ)
    exact continuousOn_tail_integral hξ0
      ((continuousOn_tail_integral hξ0 hψg_int).intervalIntegrable_of_Icc hξ0)
  have t1 : ContinuousOn (fun x : ℝ ↦ vH.toFun ξ + vH.derivFun ξ * ((x - ξ : ℝ) : ℂ))
      (Icc (0 : ℝ) ξ) :=
    continuousOn_const.add (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.sub continuousOn_const)))
  have t2 : ContinuousOn
      (fun x : ℝ ↦ riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s))
      (Icc (0 : ℝ) ξ) := hw_cont.mul hI2_v
  have t3 := hcont_outer (hw_cont.mul (vH.continuousOn_toFun.mono
    (Icc_subset_Icc (by norm_num) hξ_le1)))
  have t4 : ContinuousOn (fun x ↦ M ξ * ∫ t in x..ξ, ∫ s in t..ξ, K_ilam s) (Icc (0 : ℝ) ξ) :=
    continuousOn_const.mul (hcont_outer hKilam_cont)
  have t5 : ContinuousOn (fun x ↦ M' ξ * ∫ t in x..ξ, ∫ s in t..ξ, K_ilam s * ((ξ - s : ℝ) : ℂ))
      (Icc (0 : ℝ) ξ) :=
    continuousOn_const.mul (hcont_outer (hKilam_cont.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub continuousOn_id))))
  have t6 := hcont_outer (hKilam_cont.mul hI2_g)
  have t7 := hcont_l2_outer fH.1 (fun s ↦ 1 / riccatiDenom a lam s)
    (continuousOn_const.mul hden_cont)
  exact ((((((t1.add t2).add t3).add t4).sub t5).add t6).sub t7)

/-- Continuity of the negative Volterra forcing term `riccatiZZeroMinus` on `[0, ξ]`. -/
theorem continuousOn_riccatiZZeroMinus {a : ℝ → ℝ} (ha : ContinuousOn a (Ico (0 : ℝ) 1))
    (U : (beamGenerator a).domain) (vH : BeamH2Zero) (M M' : ℝ → ℂ)
    (lam : ℝ) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ContinuousOn (riccatiZZeroMinus a U vH M M' lam ξ) (Icc (0 : ℝ) ξ) := by
  have hp := continuousOn_riccatiZZeroPlus ha U vH M M' lam hξ0 hξ1
  have hw_cont : ContinuousOn (riccatiWeight a lam) (Icc (0 : ℝ) ξ) :=
    (continuousOn_riccatiWeight ha lam).mono (Icc_subset_Ico_right hξ1)
  have hI2_v : ContinuousOn (fun x ↦ ∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) (Icc (0 : ℝ) ξ) :=
    (continuousOn_iterated_tail_integral (by norm_num) hξ1.le hξ0 vH.continuousOn_toFun).2
  have hI2_wv : ContinuousOn (fun x ↦ ∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s)
      (Icc (0 : ℝ) ξ) :=
    continuousOn_tail_integral hξ0
      ((continuousOn_tail_integral hξ0
        ((hw_cont.mul (vH.continuousOn_toFun.mono
          (Icc_subset_Icc (by norm_num) hξ1.le))).intervalIntegrable_of_Icc
          hξ0)).intervalIntegrable_of_Icc hξ0)
  have heq : EqOn (riccatiZZeroMinus a U vH M M' lam ξ)
      (fun x ↦ 2 * riccatiWeight a lam x * (∫ t in x..ξ, ∫ s in t..ξ, vH.toFun s) +
        2 * (∫ t in x..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s) -
        riccatiZZeroPlus a U vH M M' lam ξ x) (Icc (0 : ℝ) ξ) := fun x _ ↦ by
    dsimp only [riccatiZZeroMinus_apply, riccatiZZeroPlus_apply]; ring
  exact ((((continuousOn_const.mul hw_cont).mul hI2_v).add
    (continuousOn_const.mul hI2_wv)).sub hp).congr heq

/-- Double-integral bound for `riccatiWeight a lam s * vH.toFun s` via Hardy exponents. -/
theorem riccatiWeight_double_integral_le {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {β : ℝ} (hβ_lt : β < 1) {lam ξ y : ℝ} (hlam_pos : 0 < lam)
    (hy : y ∈ Icc (0 : ℝ) ξ) (hξ_lt1 : ξ < 1) (vH : BeamH2Zero)
    (hv_beta_int : IntegrableOn (fun s ↦ s ^ β * ‖vH.toFun s‖ ^ 2) (Ioo (0 : ℝ) 1) volume) :
    ‖∫ t in y..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s‖ ≤
      ξ * lam * Real.sqrt (∫ s in (0 : ℝ)..ξ,
        s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) *
      Real.sqrt (∫ s in Ioo (0 : ℝ) 1, s ^ β * ‖vH.toFun s‖ ^ 2) := by
  have hξ_pos : 0 ≤ ξ := hy.1.trans hy.2
  set J₁ : ℝ := Real.sqrt (∫ s in (0 : ℝ)..ξ,
    s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)))
  set J₂ : ℝ := Real.sqrt (∫ s in Ioo (0 : ℝ) 1, s ^ β * ‖vH.toFun s‖ ^ 2)
  have hw_cont : ContinuousOn (riccatiWeight a lam) (Icc (0 : ℝ) ξ) :=
    (continuousOn_riccatiWeight ha_cont lam).mono (Icc_subset_Ico_right hξ_lt1)
  have hwv_cont : ContinuousOn (fun s ↦ riccatiWeight a lam s * vH.toFun s) (Icc (0 : ℝ) ξ) :=
    hw_cont.mul (vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ_lt1.le))
  have hI1_wv : ContinuousOn (fun t ↦ ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s)
      (Icc (0 : ℝ) ξ) :=
    continuousOn_tail_integral hξ_pos (hwv_cont.intervalIntegrable_of_Icc hξ_pos)
  have h_inner : ∀ t ∈ Icc y ξ,
      ‖∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s‖ ≤ lam * J₁ * J₂ := by
    intro t ht
    have ht0 : 0 ≤ t := hy.1.trans ht.1
    have hf_int : IntervalIntegrable
        (fun s : ℝ ↦ s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) volume 0 ξ :=
      intervalIntegrable_rpow_mul_half ha_cont hβ_lt hξ_pos hξ_lt1.le
    have hfg_int : IntervalIntegrable
        (fun s ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) * ‖vH.toFun s‖) volume t ξ := by
      have hcont : ContinuousOn
          (fun s ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) * ‖vH.toFun s‖) (Icc t ξ) := by
        refine (ContinuousOn.rpow_const ?_ fun s _ ↦ Or.inl (by positivity)).mul
          (vH.continuousOn_toFun.mono (Icc_subset_Icc (by linarith) hξ_lt1.le)).norm
        exact continuousOn_const.add (continuousOn_const.mul
          ((ha_cont.mono (Icc_subset_Ico_right hξ_lt1)).mono
            (Icc_subset_Icc_left ht0) |>.pow 2))
      exact hcont.intervalIntegrable_of_Icc ht.2
    have hfg_eq : ∀ s : ℝ, 0 < s →
        Real.sqrt ((s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) *
          (s ^ β * ‖vH.toFun s‖ ^ 2)) =
        (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) * ‖vH.toFun s‖ := fun s hs_pos ↦ by
      have hhalf : -(1 / 2 : ℝ) = -(1 / 4 : ℝ) + -(1 / 4 : ℝ) := by norm_num
      have hrp : (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) =
          (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) *
            (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) := by
        rw [hhalf, Real.rpow_add (by positivity)]
      have h1 : (s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) *
          (s ^ β * ‖vH.toFun s‖ ^ 2) =
          ((1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) * ‖vH.toFun s‖) ^ 2 := by
        calc (s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) *
              (s ^ β * ‖vH.toFun s‖ ^ 2)
            = (s ^ (-β) * s ^ β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) *
                ‖vH.toFun s‖ ^ 2 := by ring
          _ = s ^ (-β + β) * ((1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) *
                (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ))) * ‖vH.toFun s‖ ^ 2 := by
                rw [← Real.rpow_add hs_pos, hrp]
          _ = ((1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) * ‖vH.toFun s‖) ^ 2 := by
                simp; ring
      rw [h1, Real.sqrt_sq (by positivity)]
    have hcs := integral_sqrt_mul_le_sqrt_mul_sqrt ht0 ht.2 hξ_lt1.le
      (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hs.1) _)
        (Real.rpow_pos_of_pos (by positivity) _).le)
      (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hs.1) _) (sq_nonneg _))
      hf_int hv_beta_int
      (intervalIntegrable_congr_Ioo ht.2 hfg_int fun s hs ↦
        (hfg_eq s (lt_of_le_of_lt ht0 hs.1)).symm)
    have hnorm_congr : ∫ s in t..ξ, ‖riccatiWeight a lam s * vH.toFun s‖ =
        lam * ∫ s in t..ξ, Real.sqrt ((s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) *
          (s ^ β * ‖vH.toFun s‖ ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.2]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, norm_riccatiWeight a hlam_pos.le s,
        hfg_eq s (lt_of_le_of_lt ht0 hs.1)]; ring
    calc ‖∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s‖
        ≤ ∫ s in t..ξ, ‖riccatiWeight a lam s * vH.toFun s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.2
      _ = lam * ∫ s in t..ξ, Real.sqrt ((s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) *
            (s ^ β * ‖vH.toFun s‖ ^ 2)) := hnorm_congr
      _ ≤ lam * (J₁ * J₂) := mul_le_mul_of_nonneg_left hcs hlam_pos.le
      _ = lam * J₁ * J₂ := by ring
  calc ‖∫ t in y..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s‖
      ≤ ∫ t in y..ξ, ‖∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hy.2
    _ ≤ ∫ _ in y..ξ, (lam * J₁ * J₂) :=
        intervalIntegral.integral_mono_on hy.2
          ((hI1_wv.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2).norm
          intervalIntegrable_const h_inner
    _ = (lam * J₁ * J₂) * (ξ - y) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ (lam * J₁ * J₂) * ξ := mul_le_mul_of_nonneg_left (by linarith [hy.1]) (by positivity)
    _ = ξ * lam * J₁ * J₂ := by ring

/-- Double-integral bound for `(1 / riccatiDenom a lam s) * fL2 s` via Cauchy-Schwarz. -/
theorem riccatiInvDenom_beamL2_double_integral_le {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) {lam ξ y : ℝ} (hlam_pos : 0 < lam)
    (hy : y ∈ Icc (0 : ℝ) ξ) (hξ_lt1 : ξ < 1) (fL2 : BeamL2) {M_f : ℝ} (hMf_nn : 0 ≤ M_f)
    (hf_norm : ‖fL2‖ ≤ M_f) :
    ‖∫ t in y..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * fL2 s‖ ≤
      ξ * Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * M_f := by
  have hξ_pos : 0 ≤ ξ := hy.1.trans hy.2
  have hden_cont : ContinuousOn (fun s ↦ (riccatiDenom a lam s)⁻¹) (Icc (0 : ℝ) ξ) :=
    ContinuousOn.inv₀
      ((continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ha_cont))).mono (Icc_subset_Ico_right hξ_lt1))
      fun s _ ↦ riccatiDenom_ne_zero a lam s
  have hf_sq_beam : IntegrableOn (fun s ↦ ‖fL2 s‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp fL2).aestronglyMeasurable).mp (Lp.memLp fL2)
  have hf_sq_int : IntegrableOn (fun s ↦ ‖fL2 s‖ ^ 2) (Ioo (0 : ℝ) 1) volume :=
    hf_sq_beam.mono_set (Ioo_subset_Ioo_left (by norm_num))
  have hf_sq_le : ∫ s in Ioo (0 : ℝ) 1, ‖fL2 s‖ ^ 2 ≤ M_f ^ 2 := by
    calc ∫ s in Ioo (0 : ℝ) 1, ‖fL2 s‖ ^ 2
        ≤ ∫ s in Ioo (-1 : ℝ) 1, ‖fL2 s‖ ^ 2 :=
          setIntegral_mono_set hf_sq_beam (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Ioo_subset_Ioo_left (by norm_num)).eventuallySubset
      _ = ‖fL2‖ ^ 2 := (beamL2_norm_sq fL2).symm
      _ ≤ M_f ^ 2 := by nlinarith [norm_nonneg fL2, hf_norm]
  have h_in : ∀ t ∈ Icc y ξ,
      ‖∫ s in t..ξ, (1 / riccatiDenom a lam s) * fL2 s‖ ≤
        Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * M_f := by
    intro t ht
    have ht0 : 0 ≤ t := hy.1.trans ht.1
    have hinv_int : IntervalIntegrable (fun s ↦ (1 + lam ^ 2 * a s ^ 2)⁻¹) volume 0 ξ :=
      intervalIntegrable_congr_Ioo hξ_pos
        (intervalIntegrable_rpow_one_add_lam_sq_of_le_one ha_cont zero_le_one lam le_rfl
          hξ_pos hξ_lt1.le) fun s _ ↦ Real.rpow_neg_one _
    have hf_int_t := intervalIntegrable_beamL2_sub fL2 (by linarith) ht.2 hξ_lt1.le
    have hfg_int : IntervalIntegrable
        (fun s ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) * ‖fL2 s‖) volume t ξ := by
      refine hf_int_t.norm.continuousOn_mul ?_
      rw [uIcc_of_le ht.2]
      refine ContinuousOn.rpow_const ?_ fun s _ ↦ Or.inl (by positivity)
      exact continuousOn_const.add (continuousOn_const.mul
        ((ha_cont.mono (Icc_subset_Ico_right hξ_lt1)).mono (Icc_subset_Icc_left ht0) |>.pow 2))
    have hcs := integral_sqrt_mul_le_sqrt_mul_sqrt (f := fun s ↦ (1 + lam ^ 2 * a s ^ 2)⁻¹)
      (g := fun s ↦ ‖fL2 s‖ ^ 2) ht0 ht.2 hξ_lt1.le
      (fun _ _ ↦ inv_nonneg.mpr (by positivity)) (fun _ _ ↦ sq_nonneg _)
      hinv_int hf_sq_int (intervalIntegrable_congr_Ioo ht.2 hfg_int fun s _ ↦ by
        have hhalf : (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) := by norm_num
        have hrp : (1 + lam ^ 2 * a s ^ 2)⁻¹ =
            (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) *
              (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, hhalf, Real.rpow_add (by positivity)]
        have h1 : (1 + lam ^ 2 * a s ^ 2)⁻¹ * ‖fL2 s‖ ^ 2 =
            ((1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) * ‖fL2 s‖) ^ 2 := by
          rw [hrp]; ring
        rw [h1, Real.sqrt_sq (by positivity)])
    have hB_le : Real.sqrt (∫ s in Ioo (0 : ℝ) 1, ‖fL2 s‖ ^ 2) ≤ M_f := by
      calc Real.sqrt (∫ s in Ioo (0 : ℝ) 1, ‖fL2 s‖ ^ 2)
          ≤ Real.sqrt (M_f ^ 2) := Real.sqrt_le_sqrt hf_sq_le
        _ = M_f := Real.sqrt_sq hMf_nn
    calc ‖∫ s in t..ξ, (1 / riccatiDenom a lam s) * fL2 s‖
        ≤ ∫ s in t..ξ, ‖(1 / riccatiDenom a lam s) * fL2 s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.2
      _ = ∫ s in t..ξ, Real.sqrt ((1 + lam ^ 2 * a s ^ 2)⁻¹ * ‖fL2 s‖ ^ 2) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [norm_mul, one_div, norm_inv, norm_riccatiDenom, ← Real.rpow_neg_one,
            ← Real.rpow_mul (by positivity)]
          have hhalf : (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) := by norm_num
          have hrp : (1 + lam ^ 2 * a s ^ 2)⁻¹ =
              (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) *
                (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg_one, hhalf, Real.rpow_add (by positivity)]
          have h1 : (1 + lam ^ 2 * a s ^ 2)⁻¹ * ‖fL2 s‖ ^ 2 =
              ((1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) * ‖fL2 s‖) ^ 2 := by
            rw [hrp]; ring
          rw [h1, Real.sqrt_sq (by positivity)]
          norm_num
      _ ≤ Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) *
            Real.sqrt (∫ s in Ioo (0 : ℝ) 1, ‖fL2 s‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * M_f :=
          mul_le_mul_of_nonneg_left hB_le (Real.sqrt_nonneg _)
  have hI1_f : ContinuousOn
      (fun t ↦ ∫ s in t..ξ, (1 / riccatiDenom a lam s) * fL2 s) (Icc (0 : ℝ) ξ) := by
    have hψf_int : IntervalIntegrable
        (fun s ↦ (1 / riccatiDenom a lam s) * fL2 s) volume 0 ξ :=
      (intervalIntegrable_beamL2_sub fL2 (by norm_num) hξ_pos hξ_lt1.le).continuousOn_mul
        ((uIcc_of_le hξ_pos) ▸ (continuousOn_const.mul hden_cont))
    exact continuousOn_tail_integral hξ_pos hψf_int
  calc ‖∫ t in y..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * fL2 s‖
      ≤ ∫ t in y..ξ, ‖∫ s in t..ξ, (1 / riccatiDenom a lam s) * fL2 s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hy.2
    _ ≤ ∫ _ in y..ξ, (Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * M_f) :=
        intervalIntegral.integral_mono_on hy.2
          ((hI1_f.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2).norm
          intervalIntegrable_const h_in
    _ = (Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * M_f) * (ξ - y) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ (Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * M_f) * ξ :=
        mul_le_mul_of_nonneg_left (by linarith [hy.1]) (by positivity)
    _ = ξ * Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * M_f := by ring

end InterfaceBounds

end Papers.arxiv_2111_06431
