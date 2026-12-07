module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieao Zhu, Zijian Zhang, Zhongzhichao Wan,
   Linglong Dai, "Finite-Time Capacity: Making Exceed-Shannon Possible?", arXiv:2111.00444 (v3),
   https://arxiv.org/abs/2111.00444. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2111_00444.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Section IV-A and Appendix E: Ornstein–Uhlenbeck Mercer Eigenpairs and Closed-Form `C_sh`

Formalizes Section IV-A (`L248–311`) and Appendix E (`L528–576`) of Jieao Zhu, Zijian Zhang,
Zhongzhichao Wan, and Linglong Dai, *"Finite-Time Capacity: Making Exceed-Shannon Possible?"*
(`arXiv:2111.00444v3`, `journal.tex`).

## Main declarations
- `expAutocorrLag`, `expAutocorr`, `expAngularPSD`, `isStrictlyPosDef_expAutocorr`.
- `ouResonantFreq`, `ouResonantFreq_secular`, `ouResonantFreq_tan_eq`.
- `ouEigenvalue`, `ouEigenfunction`, `isMercerExpansionOnWindow_ou`, `ouEigenvalue_tsum`.
- `ouImproperIntegralJ`, `ouImproperIntegralJ_eq`, `shannonAngularCapacity_expAngularPSD`.

## Source correspondence
`journal.tex` (`arXiv:2111.00444v3`), `L260–264`,
`\label{eq_proof_integral_1}`–`\label{eq_proof_integral_3}`.

## Formalization Notes
None. -/

public section
noncomputable section
open Filter Finset Function MeasureTheory ProbabilityTheory Real Topology
open scoped ComplexOrder ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2111_00444

/-! ### 1. Exponential autocorrelation kernel and Lorentzian PSD (`L249–253`, `L299–305`) -/

/-- Lag autocorrelation `R_X(τ) = P exp(-α |τ|)`. -/
def expAutocorrLag (P α τ : ℝ) : ℝ := P * Real.exp (-α * |τ|)
@[simp] theorem expAutocorrLag_apply (P α τ : ℝ) :
    expAutocorrLag P α τ = P * Real.exp (-α * |τ|) := by rfl
theorem expAutocorrLag_def (P α) : expAutocorrLag P α = fun τ ↦ P * Real.exp (-α * |τ|) := by rfl
/-- Exponential autocorrelation `R_X(t₁, t₂) = P exp(-α |t₁ - t₂|)` (`L250`). -/
def expAutocorr (P α t₁ t₂ : ℝ) : ℝ := P * Real.exp (-α * |t₁ - t₂|)
@[simp] theorem expAutocorr_apply (P α t₁ t₂ : ℝ) :
    expAutocorr P α t₁ t₂ = P * Real.exp (-α * |t₁ - t₂|) := by rfl
theorem expAutocorr_def (P α : ℝ) :
    expAutocorr P α = fun t₁ t₂ ↦ P * Real.exp (-α * |t₁ - t₂|) := by rfl
theorem expAutocorr_eq_lag (P α t₁ t₂ : ℝ) :
    expAutocorr P α t₁ t₂ = expAutocorrLag P α (t₁ - t₂) := by rfl
theorem expAutocorr_diag (P α t : ℝ) : expAutocorr P α t t = P := by simp [expAutocorr]
theorem expAutocorr_symm (P α t₁ t₂ : ℝ) : expAutocorr P α t₁ t₂ = expAutocorr P α t₂ t₁ := by
  simp only [expAutocorr_apply, abs_sub_comm]
theorem continuous_expAutocorr (P α : ℝ) : Continuous fun p : ℝ × ℝ ↦ expAutocorr P α p.1 p.2 := by
  simp only [expAutocorr_apply]; fun_prop
/-- Lorentzian angular PSD `S_X(ω) = 2 P α / (α² + ω²)` (`\label{eq_Csh_example2}`, `L304`). -/
def expAngularPSD (P α ω : ℝ) : ℝ := 2 * P * α / (α ^ 2 + ω ^ 2)
@[simp] theorem expAngularPSD_apply (P α ω : ℝ) :
    expAngularPSD P α ω = 2 * P * α / (α ^ 2 + ω ^ 2) := by rfl
theorem expAngularPSD_def (P α) : expAngularPSD P α = fun ω ↦ 2 * P * α / (α ^ 2 + ω ^ 2) := by rfl
theorem integrable_expAutocorrLag {P α : ℝ} (hα : 0 < α) : Integrable (expAutocorrLag P α) := by
  have h1 : expAutocorrLag P α = fun τ : ℝ ↦ P * Real.exp (-(α * |τ|)) := by ext τ; simp [neg_mul]
  exact h1 ▸ (TauCeti.integrable_exp_neg_mul_abs hα).const_mul P
/-- Wiener–Khinchin cosine Fourier integral of `expAutocorrLag P α` for `0 < α` (`L250`, `L304`). -/
theorem integral_expAutocorrLag_mul_cos {P α : ℝ} (hα : 0 < α) (ω : ℝ) :
    (∫ τ : ℝ, expAutocorrLag P α τ * Real.cos (ω * τ)) = expAngularPSD P α ω := by
  let g : ℝ → ℂ := fun τ ↦ Complex.exp ((ω : ℂ) * τ * Complex.I) * (Real.exp (-(α * |τ|)) : ℂ)
  have hg_int : Integrable g := (TauCeti.integrable_exp_neg_mul_abs hα).mono' (by fun_prop)
    (.of_forall fun τ ↦ by
      rw [norm_mul, show (ω : ℂ) * τ * Complex.I = ((ω * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)])
  have hre_int := Complex.reCLM.integral_comp_comm hg_int
  rw [TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs hα ω] at hre_int
  have hre_val : (∫ τ : ℝ, Real.exp (-α * |τ|) * Real.cos (ω * τ)) = 2 * α / (α ^ 2 + ω ^ 2) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re, g, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, show ∀ τ : ℝ, ((ω : ℂ) * τ * Complex.I).re = 0 by intro τ; simp,
      show ∀ τ : ℝ, ((ω : ℂ) * τ * Complex.I).im = ω * τ by intro τ; simp,
      Complex.exp_re, Real.exp_zero, one_mul, neg_mul, mul_comm (Real.cos _)] using hre_int
  rw [show (∫ τ : ℝ, expAutocorrLag P α τ * Real.cos (ω * τ)) =
      P * ∫ τ : ℝ, Real.exp (-α * |τ|) * Real.cos (ω * τ) by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun τ ↦ by simp [mul_assoc]),
    hre_val, expAngularPSD_apply]; ring
/-- Strict positive definiteness of `expAutocorr P α` on `ℝ` for `0 < P` and `0 < α`. -/
theorem isStrictlyPosDef_expAutocorr {P α : ℝ} (hP : 0 < P) (hα : 0 < α) :
    Matrix.IsStrictlyPosDef (expAutocorr P α) := by
  let γ : ℝ≥0 := ⟨α, hα.le⟩; let F : ℝ → ℂ := fun τ ↦ (Real.exp (-(α * |τ|)) : ℂ)
  have hF_eq : F = MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure 0 γ) := by
    ext τ; rw [TauCeti.Probability.charFun_cauchyMeasure]; change (Real.exp (-(α * |τ|)) : ℂ) =
      Complex.exp ((τ : ℂ) * (0 : ℝ) * Complex.I - ((α : ℝ) : ℂ) * |τ|); simp [Complex.ofReal_exp]
  have hF_spd : TauCeti.IsStrictlyPositiveDefiniteSub F :=
    (hF_eq ▸ TauCeti.isPositiveDefiniteSub_charFun).isStrictlyPositiveDefiniteSub_of_integrable
      (by fun_prop) (TauCeti.integrable_exp_neg_mul_abs hα).ofReal ⟨0, by simp [F]⟩
  have h1_spd : Matrix.IsStrictlyPosDef (fun t₁ t₂ : ℝ ↦ Real.exp (-α * |t₁ - t₂|)) := by
    simpa only [F, RCLike.re_to_complex, Complex.ofReal_re, neg_mul] using
      (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hF_spd).re
  simpa only [expAutocorr_def, RCLike.ofReal_real_eq_id, id_eq] using h1_spd.const_mul_of_pos hP
/-- Covariance-kernel property of `expAutocorr P α` on `ℝ` for `0 ≤ P` and `0 < α`. -/
theorem isCovarianceKernel_expAutocorr {P α : ℝ} (hP : 0 ≤ P) (hα : 0 < α) :
    IsCovarianceKernel (expAutocorr P α) := by
  have h1 : IsCovarianceKernel (expAutocorr 1 α) := isCovarianceKernel_iff.mpr fun I ↦
    ((isStrictlyPosDef_expAutocorr zero_lt_one hα).posDef_submatrix
      (Subtype.coe_injective : Function.Injective (Subtype.val : I → ℝ))).posSemidef
  simpa only [expAutocorr_def, one_mul] using h1.smul hP

/-! ### 2. Resonant frequencies `ouResonantFreq` and secular equation (`L266–295`) -/

private def ouSecularFun (α T ω : ℝ) : ℝ := 2 * Real.arctan (ω / α) + ω * T
private lemma strictMono_ouSecularFun {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    StrictMono (ouSecularFun α T) := fun _ _ hlt ↦ by
  unfold ouSecularFun
  linarith [Real.arctan_strictMono (div_lt_div_of_pos_right hlt hα), mul_lt_mul_of_pos_right hlt hT]
private lemma ouSecularFun_left_lt {α T : ℝ} (hT : 0 < T) (k : ℕ) :
    ouSecularFun α T ((k : ℝ) * Real.pi / T) < ((k + 1 : ℕ) : ℝ) * Real.pi := by
  unfold ouSecularFun; rw [div_mul_cancel₀ _ hT.ne']
  push_cast; linarith [Real.arctan_lt_pi_div_two ((k : ℝ) * Real.pi / T / α)]
private lemma ouSecularFun_right_gt {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * Real.pi < ouSecularFun α T (((k + 1 : ℕ) : ℝ) * Real.pi / T) := by
  unfold ouSecularFun; rw [div_mul_cancel₀ _ hT.ne']
  linarith [Real.arctan_pos.mpr (by positivity : 0 < ((k + 1 : ℕ) : ℝ) * Real.pi / T / α)]
/-- Unique positive root `ω > 0` of `2 arctan(ω/α) + ω T = (k + 1) π`. -/
theorem existsUnique_ouResonantFreq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    ∃! ω : ℝ, 0 < ω ∧ 2 * Real.arctan (ω / α) + ω * T = ((k + 1 : ℕ) : ℝ) * Real.pi := by
  let a : ℝ := (k : ℝ) * Real.pi / T; let b : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / T
  have hab : a ≤ b := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) Real.pi_pos.le) hT.le
  obtain ⟨ω, hω_mem, hω_eq⟩ := intermediate_value_Icc hab (by unfold ouSecularFun; fun_prop)
    ⟨(ouSecularFun_left_lt hT k).le, (ouSecularFun_right_gt hα hT k).le⟩
  have ha_lt : a < ω := lt_of_le_of_ne hω_mem.1 fun h ↦ (ouSecularFun_left_lt hT k).ne (h ▸ hω_eq)
  exact ⟨ω, ⟨lt_of_le_of_lt (by positivity) ha_lt, hω_eq⟩, fun ω' hω' ↦
    (strictMono_ouSecularFun hα hT).injective (hω'.2.trans hω_eq.symm)⟩
/-- `0`-indexed resonant frequency `ω_k` (`\label{eq_eigenpairs}`, `0` outside `0 < α, T`). -/
def ouResonantFreq (α T : ℝ) (k : ℕ) : ℝ :=
  if h : 0 < α ∧ 0 < T then (existsUnique_ouResonantFreq h.1 h.2 k).choose else 0
theorem ouResonantFreq_def (α T : ℝ) (k : ℕ) : ouResonantFreq α T k =
    if h : 0 < α ∧ 0 < T then (existsUnique_ouResonantFreq h.1 h.2 k).choose else 0 := by rfl
private lemma ouResonantFreq_spec {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    0 < ouResonantFreq α T k ∧ 2 * Real.arctan (ouResonantFreq α T k / α) +
      ouResonantFreq α T k * T = ((k + 1 : ℕ) : ℝ) * Real.pi := by
  simp only [ouResonantFreq, hα, hT, and_self, ↓reduceDIte]
  exact (existsUnique_ouResonantFreq hα hT k).choose_spec.1
theorem ouResonantFreq_pos {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) : 0 < ouResonantFreq α T k :=
  (ouResonantFreq_spec hα hT k).1
/-- Secular equation `2 arctan(ω_k / α) + ω_k T = (k + 1) π` (`\label{eq_eigenpairs}`, `L289`). -/
theorem ouResonantFreq_secular {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    2 * Real.arctan (ouResonantFreq α T k / α) + ouResonantFreq α T k * T =
      ((k + 1 : ℕ) : ℝ) * Real.pi := (ouResonantFreq_spec hα hT k).2
theorem ouResonantFreq_eq_sub {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    2 * Real.arctan (ouResonantFreq α T k / α) =
      ((k + 1 : ℕ) : ℝ) * Real.pi - ouResonantFreq α T k * T := by
  linarith [ouResonantFreq_secular hα hT k]
theorem ouResonantFreq_unique {α T ω : ℝ} {k : ℕ} (hα : 0 < α) (hT : 0 < T) (hω : 0 < ω)
    (hsec : 2 * Real.arctan (ω / α) + ω * T = ((k + 1 : ℕ) : ℝ) * Real.pi) :
    ω = ouResonantFreq α T k :=
  (existsUnique_ouResonantFreq hα hT k).unique ⟨hω, hsec⟩ (ouResonantFreq_spec hα hT k)
theorem ouResonantFreq_gt {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    (k : ℝ) * Real.pi / T < ouResonantFreq α T k :=
  (strictMono_ouSecularFun hα hT).lt_iff_lt.mp <|
    (ouSecularFun_left_lt hT k).trans_eq (ouResonantFreq_secular hα hT k).symm
theorem ouResonantFreq_lt {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    ouResonantFreq α T k < ((k + 1 : ℕ) : ℝ) * Real.pi / T :=
  (strictMono_ouSecularFun hα hT).lt_iff_lt.mp <|
    (ouResonantFreq_secular hα hT k).trans_lt (ouSecularFun_right_gt hα hT k)
theorem ouResonantFreq_strictMono {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    StrictMono (ouResonantFreq α T) := fun j k hjk ↦
  (ouResonantFreq_lt hα hT j).trans_le ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjk) Real.pi_pos.le)
    hT.le).trans (ouResonantFreq_gt hα hT k).le)
private lemma sin_two_arctan (x : ℝ) : Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  calc 2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2))
      = 2 * x / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by ring
    _ = 2 * x / (1 + x ^ 2) := by rw [Real.mul_self_sqrt (by positivity)]
private lemma cos_two_arctan (x : ℝ) : Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) :=
  by rw [Real.cos_two_mul', Real.sin_arctan, Real.cos_arctan, div_pow, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)]; ring
theorem ouResonantFreq_sin_mul {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    Real.sin (ouResonantFreq α T k * T) =
      (-1 : ℝ) ^ k * (2 * α * ouResonantFreq α T k / (α ^ 2 + ouResonantFreq α T k ^ 2)) := by
  rw [show ouResonantFreq α T k * T = ((k + 1 : ℕ) : ℝ) * Real.pi -
    2 * Real.arctan (ouResonantFreq α T k / α) by linarith [ouResonantFreq_secular hα hT k],
    Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub, pow_succ,
    sin_two_arctan]; field_simp [hα.ne']
theorem ouResonantFreq_cos_mul {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    Real.cos (ouResonantFreq α T k * T) =
      (-1 : ℝ) ^ k * ((ouResonantFreq α T k ^ 2 - α ^ 2) / (α ^ 2 + ouResonantFreq α T k ^ 2)) := by
  rw [show ouResonantFreq α T k * T = ((k + 1 : ℕ) : ℝ) * Real.pi -
    2 * Real.arctan (ouResonantFreq α T k / α) by linarith [ouResonantFreq_secular hα hT k],
    Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, add_zero, pow_succ,
    cos_two_arctan]; field_simp [hα.ne']; ring
/-- Homogeneous sinusoidal Robin boundary determinant condition. -/
theorem ouSinusoidalBC_sin_cos_rel {α T ω A B : ℝ} (hω : ω ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hbc0 : B * ω = α * A) (hbcT : B * ω * Real.cos (ω * T) - A * ω * Real.sin (ω * T) =
      -α * (A * Real.cos (ω * T) + B * Real.sin (ω * T))) :
    (ω ^ 2 - α ^ 2) * Real.sin (ω * T) = 2 * ω * α * Real.cos (ω * T) := by
  have hA : A ≠ 0 := hAB.elim id fun hB hA0 ↦
    hB ((mul_eq_zero.mp (by rw [hbc0, hA0, mul_zero])).resolve_right hω)
  have hprod : A * ((ω ^ 2 - α ^ 2) * Real.sin (ω * T) - 2 * ω * α * Real.cos (ω * T)) = 0 := by
    linear_combination -ω * hbcT + (ω * Real.cos (ω * T) + α * Real.sin (ω * T)) * hbc0
  linarith [(mul_eq_zero.mp hprod).resolve_left hA]
/-- Cross-multiplied tangent secular identity (`\label{eq_determine_omega_2}`, `L277`). -/
theorem ouResonantFreq_sin_cos_rel {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    (ouResonantFreq α T k ^ 2 - α ^ 2) * Real.sin (ouResonantFreq α T k * T) =
      2 * ouResonantFreq α T k * α * Real.cos (ouResonantFreq α T k * T) := by
  rw [ouResonantFreq_sin_mul hα hT k, ouResonantFreq_cos_mul hα hT k]; ring
/-- Tangent secular equation (`\label{eq_determine_omega_2}`, `L277`). -/
theorem ouResonantFreq_tan_eq {α T : ℝ} {k : ℕ} (hα : 0 < α) (hT : 0 < T)
    (hωα : ouResonantFreq α T k ≠ α) : Real.tan (ouResonantFreq α T k * T) =
      2 * ouResonantFreq α T k * α / (ouResonantFreq α T k ^ 2 - α ^ 2) := by
  rw [Real.tan_eq_sin_div_cos, ouResonantFreq_sin_mul hα hT k, ouResonantFreq_cos_mul hα hT k]
  set ω := ouResonantFreq α T k; have hω_pos : 0 < ω := ouResonantFreq_pos hα hT k
  have hdiff : ω ^ 2 - α ^ 2 ≠ 0 := (show ω ^ 2 - α ^ 2 = (ω - α) * (ω + α) by ring) ▸
    mul_ne_zero (sub_ne_zero.mpr hωα) (by linarith)
  have hden : α ^ 2 + ω ^ 2 ≠ 0 := by positivity
  field_simp [hdiff, hden, pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]

/-! ### 3. Eigenpairs, ODE + Robin BCs, and complete Mercer expansion (`L254–296`) -/

/-- Eigenvalue `λ_k = 2 α P / (α² + ω_k²)` (`\label{eq_eigenpairs}`, `L290`). -/
def ouEigenvalue (P α T : ℝ) (k : ℕ) : ℝ := 2 * α * P / (α ^ 2 + ouResonantFreq α T k ^ 2)
@[simp] theorem ouEigenvalue_apply (P α T : ℝ) (k : ℕ) :
    ouEigenvalue P α T k = 2 * α * P / (α ^ 2 + ouResonantFreq α T k ^ 2) := by rfl
theorem ouEigenvalue_def (P α T : ℝ) :
    ouEigenvalue P α T = fun k ↦ 2 * α * P / (α ^ 2 + ouResonantFreq α T k ^ 2) := by rfl
theorem ouEigenvalue_pos {P α : ℝ} (hP : 0 < P) (hα : 0 < α) (T : ℝ) (k : ℕ) :
    0 < ouEigenvalue P α T k := by rw [ouEigenvalue_apply]; positivity
theorem ouEigenvalue_strictAnti {P α T : ℝ} (hP : 0 < P) (hα : 0 < α) (hT : 0 < T) :
    StrictAnti (ouEigenvalue P α T) := fun j k hjk ↦ by
  simp only [ouEigenvalue_apply]; have hωj := ouResonantFreq_pos hα hT j
  have hlt := ouResonantFreq_strictMono hα hT hjk
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
/-- Unnormalized sinusoidal eigenwaveform `ω_k cos(ω_k t) + α sin(ω_k t)` (`L291`). -/
def ouUnnormWave (α T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ouResonantFreq α T k * Real.cos (ouResonantFreq α T k * t) +
    α * Real.sin (ouResonantFreq α T k * t)
@[simp] theorem ouUnnormWave_apply (α T : ℝ) (k : ℕ) (t : ℝ) :
    ouUnnormWave α T k t = ouResonantFreq α T k * Real.cos (ouResonantFreq α T k * t) +
      α * Real.sin (ouResonantFreq α T k * t) := by rfl
private lemma hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c
/-- Closed-form `L²([0, T])` norm-squared `(1 / 2) ((α² + ω_k²) T + 2 α)` of `ouUnnormWave`. -/
theorem integral_ouUnnormWave_sq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    (∫ t in (0 : ℝ)..T, ouUnnormWave α T k t ^ 2) =
      (1 / 2 : ℝ) * ((α ^ 2 + ouResonantFreq α T k ^ 2) * T + 2 * α) := by
  simp only [ouUnnormWave_apply]; set ω := ouResonantFreq α T k
  have hω : 0 < ω := ouResonantFreq_pos hα hT k
  let G : ℝ → ℝ := fun t ↦ ((α ^ 2 + ω ^ 2) / 2) * t +
    ((ω ^ 2 - α ^ 2) / (2 * ω)) * (Real.sin (ω * t) * Real.cos (ω * t)) + α * Real.sin (ω * t) ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt G ((ω * Real.cos (ω * t) + α * Real.sin (ω * t)) ^ 2) t := fun t _ ↦ by
    have hlin := hasDerivAt_const_mul_id ω t
    rw [show G = fun s ↦ ((α ^ 2 + ω ^ 2) / 2) * s + ((ω ^ 2 - α ^ 2) / (2 * ω)) *
      (Real.sin (ω * s) * Real.cos (ω * s)) + α * (Real.sin (ω * s) * Real.sin (ω * s)) by
        ext s; dsimp only [G]; ring]
    refine (((hasDerivAt_const_mul_id ((α ^ 2 + ω ^ 2) / 2) t).fun_add
      (((hlin.sin).fun_mul (hlin.cos)).const_mul ((ω ^ 2 - α ^ 2) / (2 * ω)))).fun_add
      (((hlin.sin).fun_mul (hlin.sin)).const_mul α)).congr_deriv ?_
    have hs2' : Real.sin (ω * t) ^ 2 = 1 - Real.cos (ω * t) ^ 2 := by
      linear_combination Real.cos_sq_add_sin_sq (ω * t)
    field_simp [hω.ne']; rw [show (ω * Real.cos (ω * t) + α * Real.sin (ω * t)) ^ 2 =
      ω ^ 2 * Real.cos (ω * t) ^ 2 + 2 * α * ω * Real.sin (ω * t) * Real.cos (ω * t) +
        α ^ 2 * Real.sin (ω * t) ^ 2 by ring, hs2']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]; dsimp only [G]
  rw [ouResonantFreq_sin_mul hα hT k, ouResonantFreq_cos_mul hα hT k]
  have hden : α ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hs2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [sq, ← mul_pow]; norm_num
  simp only [mul_zero, Real.sin_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]
  field_simp [hω.ne', hden]; rw [show ouResonantFreq α T k = ω from rfl, hs2]; ring
/-- Normalization constant `Z_k := √(∫_0^T ouUnnormWave(t)² dt)`. -/
def ouNormConst (α T : ℝ) (k : ℕ) : ℝ := Real.sqrt (∫ t in (0 : ℝ)..T, ouUnnormWave α T k t ^ 2)
theorem ouNormConst_def (α T : ℝ) (k : ℕ) :
    ouNormConst α T k = Real.sqrt (∫ t in (0 : ℝ)..T, ouUnnormWave α T k t ^ 2) := by rfl
theorem ouNormConst_pos {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) : 0 < ouNormConst α T k := by
  rw [ouNormConst_def, integral_ouUnnormWave_sq hα hT k]; positivity
theorem ouNormConst_sq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    ouNormConst α T k ^ 2 = (1 / 2 : ℝ) * ((α ^ 2 + ouResonantFreq α T k ^ 2) * T + 2 * α) := by
  rw [ouNormConst_def, integral_ouUnnormWave_sq hα hT k, Real.sq_sqrt (by positivity)]
/-- Normalized continuous eigenfunction `φ_k` (`\label{eq_eigenpairs}`, `L291`). -/
def ouEigenfunction (α T : ℝ) (k : ℕ) : C(ℝ, ℝ) :=
  ⟨fun t ↦ (1 / ouNormConst α T k) * (ouResonantFreq α T k * Real.cos (ouResonantFreq α T k * t) +
    α * Real.sin (ouResonantFreq α T k * t)), by fun_prop⟩
@[simp] theorem ouEigenfunction_apply (α T : ℝ) (k : ℕ) (t : ℝ) :
    ouEigenfunction α T k t = (1 / ouNormConst α T k) *
      (ouResonantFreq α T k * Real.cos (ouResonantFreq α T k * t) +
        α * Real.sin (ouResonantFreq α T k * t)) := by rfl
private lemma hasDerivAt_ouEigenfunction_explicit (α T : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (ouEigenfunction α T k) ((1 / ouNormConst α T k) *
      (-ouResonantFreq α T k ^ 2 * Real.sin (ouResonantFreq α T k * t) +
        α * ouResonantFreq α T k * Real.cos (ouResonantFreq α T k * t))) t := by
  have hlin := hasDerivAt_const_mul_id (ouResonantFreq α T k) t
  exact (((hlin.cos.const_mul (ouResonantFreq α T k)).add (hlin.sin.const_mul α)).const_mul
    (1 / ouNormConst α T k)).congr_deriv (by ring)
private lemma deriv_ouEigenfunction_eq (α T : ℝ) (k : ℕ) (t : ℝ) :
    deriv (ouEigenfunction α T k) t = (1 / ouNormConst α T k) *
      (-ouResonantFreq α T k ^ 2 * Real.sin (ouResonantFreq α T k * t) +
        α * ouResonantFreq α T k * Real.cos (ouResonantFreq α T k * t)) :=
  (hasDerivAt_ouEigenfunction_explicit α T k t).deriv
private lemma hasDerivAt_ouEigenfunction (α T : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (ouEigenfunction α T k) (deriv (ouEigenfunction α T k) t) t :=
  (deriv_ouEigenfunction_eq α T k t).symm ▸ hasDerivAt_ouEigenfunction_explicit α T k t
private lemma hasDerivAt_deriv_ouEigenfunction (α T : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (deriv (ouEigenfunction α T k))
      (-ouResonantFreq α T k ^ 2 * ouEigenfunction α T k t) t := by
  rw [funext (deriv_ouEigenfunction_eq α T k)]; set ω := ouResonantFreq α T k
  have hlin := hasDerivAt_const_mul_id ω t
  refine (((hlin.sin.const_mul (-ω ^ 2)).add (hlin.cos.const_mul (α * ω))).const_mul
    (1 / ouNormConst α T k)).congr_deriv ?_; simp only [ouEigenfunction_apply, ω]; ring
/-- Harmonic-oscillator differential equation `λ_k φ_k''(s) = (α² λ_k - 2 α P) φ_k(s)` (`L261`). -/
theorem ouEigenfunction_ode {P α : ℝ} (hα : 0 < α) (T : ℝ) (k : ℕ) (s : ℝ) :
    ouEigenvalue P α T k * deriv (deriv (ouEigenfunction α T k)) s =
      (α ^ 2 * ouEigenvalue P α T k - 2 * α * P) * ouEigenfunction α T k s := by
  rw [(hasDerivAt_deriv_ouEigenfunction α T k s).deriv, ouEigenvalue_apply]
  have hden : α ^ 2 + ouResonantFreq α T k ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring
/-- Left Robin boundary condition `φ_k'(0) = α φ_k(0)` (`L262`). -/
theorem ouEigenfunction_deriv_zero (α T : ℝ) (k : ℕ) :
    deriv (ouEigenfunction α T k) 0 = α * ouEigenfunction α T k 0 := by
  rw [deriv_ouEigenfunction_eq, ouEigenfunction_apply]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, add_zero, zero_add]; ring
/-- Right Robin boundary condition `φ_k'(T) = -α φ_k(T)` (`L263`). -/
theorem ouEigenfunction_deriv_right {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) :
    deriv (ouEigenfunction α T k) T = -α * ouEigenfunction α T k T := by
  rw [deriv_ouEigenfunction_eq, ouEigenfunction_apply]
  linear_combination -(1 / ouNormConst α T k) * ouResonantFreq_sin_cos_rel hα hT k
/-- Split characteristic integral equation (`\label{eq_integral_eqn}`, `L255`). -/
theorem ouEigenfunction_integral_split {P α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ) (s : ℝ) :
    (∫ t in (0 : ℝ)..s, P * Real.exp (-α * (s - t)) * ouEigenfunction α T k t) +
        (∫ t in s..T, P * Real.exp (-α * (t - s)) * ouEigenfunction α T k t) =
      ouEigenvalue P α T k * ouEigenfunction α T k s := by
  set ω := ouResonantFreq α T k; set φ := ouEigenfunction α T k
  have hden : α ^ 2 + ω ^ 2 ≠ 0 := by positivity
  let H₁ : ℝ → ℝ := fun t ↦ (P / (α ^ 2 + ω ^ 2)) * Real.exp (-α * (s - t)) * (α * φ t - deriv φ t)
  let H₂ : ℝ → ℝ := fun t ↦ -(P / (α ^ 2 + ω ^ 2)) * Real.exp (-α * (t - s)) * (α * φ t + deriv φ t)
  have hH₁ : ∀ t ∈ Set.uIcc (0 : ℝ) s, HasDerivAt H₁ (P * Real.exp (-α * (s - t)) * φ t) t := by
    intro t _; have hlin : HasDerivAt (fun r : ℝ ↦ -α * (s - r)) α t := by
      simpa using ((hasDerivAt_const t s).sub (hasDerivAt_id t)).const_mul (-α)
    exact ((hlin.exp.const_mul (P / (α ^ 2 + ω ^ 2))).mul
      (((hasDerivAt_ouEigenfunction α T k t).const_mul α).fun_sub
        (hasDerivAt_deriv_ouEigenfunction α T k t))).congr_deriv (by field_simp [hden]; ring)
  have hH₂ : ∀ t ∈ Set.uIcc s T, HasDerivAt H₂ (P * Real.exp (-α * (t - s)) * φ t) t := by
    intro t _; have hlin : HasDerivAt (fun r : ℝ ↦ -α * (r - s)) (-α) t := by
      simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t s)).const_mul (-α)
    exact ((hlin.exp.const_mul (-(P / (α ^ 2 + ω ^ 2)))).mul
      (((hasDerivAt_ouEigenfunction α T k t).const_mul α).fun_add
        (hasDerivAt_deriv_ouEigenfunction α T k t))).congr_deriv (by field_simp [hden]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH₁
      ((by fun_prop : Continuous _).intervalIntegrable 0 s),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH₂
      ((by fun_prop : Continuous _).intervalIntegrable s T)]; dsimp only [H₁, H₂]
  rw [ouEigenfunction_deriv_zero α T k, ouEigenfunction_deriv_right hα hT k, ouEigenvalue_apply]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; field_simp [hden]; ring
private lemma integral_expAutocorr_mul_eq_add (P α : ℝ) {T s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (ψ : C(ℝ, ℝ)) : (∫ t in (0 : ℝ)..T, expAutocorr P α s t * ψ t) =
      (∫ t in (0 : ℝ)..s, P * Real.exp (-α * (s - t)) * ψ t) +
        (∫ t in s..T, P * Real.exp (-α * (t - s)) * ψ t) := by
  have hint : ∀ a b, IntervalIntegrable (fun t ↦ expAutocorr P α s t * ψ t) volume a b :=
    fun a b ↦ (by simp only [expAutocorr_apply]; fun_prop : Continuous _).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s T),
    show (∫ t in (0 : ℝ)..s, expAutocorr P α s t * ψ t) =
      ∫ t in (0 : ℝ)..s, P * Real.exp (-α * (s - t)) * ψ t from
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hs.1] at ht; simp [abs_of_nonneg (sub_nonneg.mpr ht.2)],
    show (∫ t in s..T, expAutocorr P α s t * ψ t) =
      ∫ t in s..T, P * Real.exp (-α * (t - s)) * ψ t from
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hs.2] at ht
          rw [expAutocorr_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]]
/-- Characteristic integral equation `∫_0^T R_X(s, t) φ_k(t) dt = λ_k φ_k(s)` (`L255`). -/
theorem ouEigenfunction_integral_eq {P α T : ℝ} (hα : 0 < α) (hT : 0 < T) (k : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    (∫ t in (0 : ℝ)..T, expAutocorr P α s t * ouEigenfunction α T k t) =
      ouEigenvalue P α T k * ouEigenfunction α T k s := by
  rw [integral_expAutocorr_mul_eq_add P α hs, ouEigenfunction_integral_split hα hT k s]
/-- `L²([0, T])` orthonormality `∫_0^T φ_j(t) φ_k(t) dt = δ_{jk}`. -/
theorem ouEigenfunction_orthonormal {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (j k : ℕ) :
    (∫ t in (0 : ℝ)..T, ouEigenfunction α T j t * ouEigenfunction α T k t) =
      if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk; rw [show (∫ t in (0 : ℝ)..T, ouEigenfunction α T j t * ouEigenfunction α T j t) =
      (1 / ouNormConst α T j ^ 2) * ∫ t in (0 : ℝ)..T, ouUnnormWave α T j t ^ 2 by
        rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun t _ ↦
          by simp only [ouEigenfunction_apply, ouUnnormWave_apply]; ring,
      integral_ouUnnormWave_sq hα hT j, ouNormConst_sq hα hT j]
    exact one_div_mul_cancel (by positivity)
  · set ωj := ouResonantFreq α T j; set ωk := ouResonantFreq α T k
    set φj := ouEigenfunction α T j; set φk := ouEigenfunction α T k
    let W : ℝ → ℝ := fun t ↦ φj t * deriv φk t - deriv φj t * φk t
    have hW : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt W ((ωj ^ 2 - ωk ^ 2) * (φj t * φk t)) t :=
      fun t _ ↦ (((hasDerivAt_ouEigenfunction α T j t).mul
        (hasDerivAt_deriv_ouEigenfunction α T k t)).fun_sub
        ((hasDerivAt_deriv_ouEigenfunction α T j t).mul
          (hasDerivAt_ouEigenfunction α T k t))).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)
    rw [intervalIntegral.integral_const_mul] at hftc; dsimp only [W] at hftc
    rw [ouEigenfunction_deriv_zero α T j, ouEigenfunction_deriv_zero α T k,
      ouEigenfunction_deriv_right hα hT j, ouEigenfunction_deriv_right hα hT k] at hftc
    have hω_ne : ωj ≠ ωk := (ouResonantFreq_strictMono hα hT).injective.ne hjk
    have hω_sum : ωj + ωk ≠ 0 := by
      linarith [ouResonantFreq_pos hα hT j, ouResonantFreq_pos hα hT k]
    have hsq_ne : ωj ^ 2 - ωk ^ 2 ≠ 0 := (show ωj ^ 2 - ωk ^ 2 = (ωj - ωk) * (ωj + ωk) by ring) ▸
      mul_ne_zero (sub_ne_zero.mpr hω_ne) hω_sum
    exact (mul_eq_zero.mp (by linarith : (ωj ^ 2 - ωk ^ 2) * ∫ t in (0 : ℝ)..T, φj t * φk t = 0)
      ).resolve_left hsq_ne
private lemma eq_left_of_hasDerivAt_zero_on_Icc {g : ℝ → ℝ} {T : ℝ}
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt g 0 s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    g t = g 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · rfl
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos
    (fun s hs ↦ (hg s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    fun s hs ↦ hg s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [sub_zero, eq_comm, div_eq_zero_iff] at hc; linarith [hc.resolve_right ht_pos.ne']
private lemma hasDerivAt_exp_const_mul (c s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s :=
  (hasDerivAt_const_mul_id c s).exp.congr_deriv (mul_comm _ _)
private lemma hasDerivAt_integral_exp_mul (c : ℝ) (ψ : C(ℝ, ℝ)) (s : ℝ) :
    HasDerivAt (fun r ↦ ∫ t in (0 : ℝ)..r, Real.exp (c * t) * ψ t) (Real.exp (c * s) * ψ s) s := by
  have hc : Continuous fun t : ℝ ↦ Real.exp (c * t) * ψ t := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
private lemma classify_ou_eigenpair {P α T ν : ℝ} {ψ : C(ℝ, ℝ)}
    (hP : 0 < P) (hα : 0 < α) (hT : 0 < T) (hν : 0 < ν) (hnorm : (∫ t in (0 : ℝ)..T, ψ t ^ 2) = 1)
    (heig : ∀ s ∈ Set.Icc (0 : ℝ) T, (∫ t in (0 : ℝ)..T, expAutocorr P α s t * ψ t) = ν * ψ s) :
    ∃ (k : ℕ) (c : ℝ), c ^ 2 = 1 ∧ ν = ouEigenvalue P α T k ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ψ s = c * ouEigenfunction α T k s := by
  let I₁ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, Real.exp (α * t) * ψ t
  let C_T : ℝ := ∫ t in (0 : ℝ)..T, Real.exp (-α * t) * ψ t
  let I₂ : ℝ → ℝ := fun s ↦ C_T - ∫ t in (0 : ℝ)..s, Real.exp (-α * t) * ψ t
  have hI₂_eq : ∀ s : ℝ, I₂ s = ∫ t in s..T, Real.exp (-α * t) * ψ t := fun s ↦ by
    have hint : ∀ a b, IntervalIntegrable (fun t ↦ Real.exp (-α * t) * ψ t) volume a b :=
      fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b; dsimp only [I₂, C_T]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s T)]
  let u : ℝ → ℝ := fun s ↦ ν⁻¹ * P * (Real.exp (-α * s) * I₁ s + Real.exp (α * s) * I₂ s)
  let u₁ : ℝ → ℝ := fun s ↦ ν⁻¹ * P * (-α * Real.exp (-α * s) * I₁ s + α * Real.exp (α * s) * I₂ s)
  let u₂ : ℝ → ℝ := fun s ↦ α ^ 2 * u s - (2 * α * P / ν) * ψ s
  have hu_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, u s = ψ s := fun s hs ↦ by
    have hsplit := (integral_expAutocorr_mul_eq_add P α hs ψ).symm.trans (heig s hs)
    rw [show (∫ t in (0 : ℝ)..s, P * Real.exp (-α * (s - t)) * ψ t) =
        P * (Real.exp (-α * s) * I₁ s) by
          dsimp only [I₁]; rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun t _ ↦
            by rw [show -α * (s - t) = -α * s + α * t by ring, Real.exp_add]; ring,
      show (∫ t in s..T, P * Real.exp (-α * (t - s)) * ψ t) = P * (Real.exp (α * s) * I₂ s) by
        rw [hI₂_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [show -α * (t - s) = α * s + -α * t by ring, Real.exp_add]; ring] at hsplit
    dsimp only [u]; field_simp [hν.ne']; simp only [neg_mul] at hsplit ⊢; linarith
  have hI₂_deriv : ∀ s : ℝ, HasDerivAt I₂ (-(Real.exp (-α * s) * ψ s)) s := fun s ↦
    ((hasDerivAt_const s C_T).fun_sub (hasDerivAt_integral_exp_mul (-α) ψ s)).congr_deriv
      (zero_sub _)
  have hexp : ∀ s : ℝ, Real.exp (-(α * s)) * Real.exp (α * s) = 1 := fun s ↦ by
    rw [← Real.exp_add]; simp
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (u₁ s) s := fun s ↦ by
    refine ((((hasDerivAt_exp_const_mul (-α) s).mul (hasDerivAt_integral_exp_mul α ψ s)).fun_add
      ((hasDerivAt_exp_const_mul α s).mul (hI₂_deriv s))).const_mul (ν⁻¹ * P)).congr_deriv ?_
    dsimp only [u₁]; simp only [neg_mul]
    linear_combination (ν⁻¹ * P * ψ s) * hexp s - (ν⁻¹ * P * ψ s) * hexp s
  have hu₁_deriv : ∀ s : ℝ, HasDerivAt u₁ (u₂ s) s := fun s ↦ by
    refine (((((hasDerivAt_exp_const_mul (-α) s).const_mul (-α)).mul
      (hasDerivAt_integral_exp_mul α ψ s)).fun_add
      (((hasDerivAt_exp_const_mul α s).const_mul α).mul (hI₂_deriv s))).const_mul (ν⁻¹ * P)
      ).congr_deriv ?_; dsimp only [u₂, u]; rw [div_eq_mul_inv]; simp only [neg_mul]
    linear_combination -(2 * α * P * ν⁻¹ * ψ s) * hexp s
  have hbc0 : u₁ 0 = α * u 0 := by
    dsimp only [u₁, u, I₁]; rw [intervalIntegral.integral_same]; simp only [mul_zero]; ring
  have hbcT : u₁ T = -α * u T := by
    dsimp only [u₁, u]; rw [hI₂_eq, intervalIntegral.integral_same]; simp only [mul_zero]; ring
  have hψ_not_zero : ¬ ∀ s ∈ Set.Icc (0 : ℝ) T, u s = 0 := fun hall ↦ by
    have hc : (∫ t in (0 : ℝ)..T, ψ t ^ 2) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht; rw [← hu_eq t ht, hall t ht, sq, mul_zero]
    rw [hc, intervalIntegral.integral_zero] at hnorm; norm_num at hnorm
  have hgap_pos : 0 < 2 * α * P / ν - α ^ 2 := by
    by_contra hle; let q : ℝ := α ^ 2 - 2 * α * P / ν; have hq : 0 ≤ q := by dsimp [q]; linarith
    have hf_d : ∀ s ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun r ↦ u r * u₁ r) (u₁ s ^ 2 + q * u s ^ 2) s := fun s hs ↦
      ((hu_deriv s).fun_mul (hu₁_deriv s)).congr_deriv
        (by dsimp only [u₂, q]; rw [← hu_eq s hs]; ring)
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ u r * u₁ r)
      (fun s ↦ u₁ s ^ 2 + q * u s ^ 2) hT (fun s hs ↦ (hf_d s hs).continuousAt.continuousWithinAt)
      fun s hs ↦ hf_d s ⟨hs.1.le, hs.2.le⟩; rw [sub_zero] at hslope
    have hnn : 0 ≤ (u T * u₁ T - u 0 * u₁ 0) / T :=
      hslope ▸ add_nonneg (sq_nonneg _) (mul_nonneg hq (sq_nonneg _))
    have hdiff : 0 ≤ u T * u₁ T - u 0 * u₁ 0 :=
      ((div_nonneg_iff.mp hnn).resolve_right fun h ↦ hT.not_ge h.2).1; rw [hbc0, hbcT] at hdiff
    have hu0 : u 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right
      (by nlinarith [mul_nonneg hα.le (sq_nonneg (u T))] : α * u 0 ^ 2 ≤ 0) hα) (sq_nonneg _))
    set γ := Real.sqrt q; have hγ_sq : γ ^ 2 = q := Real.sq_sqrt hq
    have hg₁ : ∀ s ∈ Set.Icc (0 : ℝ) T, Real.exp (-γ * s) * (u₁ s + γ * u s) = 0 := fun s hs ↦ by
      refine (eq_left_of_hasDerivAt_zero_on_Icc
        (g := fun r ↦ Real.exp (-γ * r) * (u₁ r + γ * u r)) (fun r hr ↦ ?_) hs).trans
        (by rw [hbc0, hu0]; ring)
      have hu₂_r : u₂ r = γ ^ 2 * u r := by dsimp only [u₂, q] at *; rw [← hu_eq r hr, hγ_sq]; ring
      exact ((hasDerivAt_exp_const_mul (-γ) r).mul
        ((hu₁_deriv r).fun_add ((hu_deriv r).const_mul γ))).congr_deriv (by rw [hu₂_r]; ring)
    have hg₂ : ∀ s ∈ Set.Icc (0 : ℝ) T, Real.exp (γ * s) * u s = 0 := fun s hs ↦ by
      refine (eq_left_of_hasDerivAt_zero_on_Icc (g := fun r ↦ Real.exp (γ * r) * u r)
        (fun r hr ↦ ?_) hs).trans (by rw [hu0, mul_zero])
      have h0 := (mul_eq_zero.mp (hg₁ r hr)).resolve_left (Real.exp_pos _).ne'
      exact ((hasDerivAt_exp_const_mul γ r).mul (hu_deriv r)).congr_deriv
        (by linear_combination Real.exp (γ * r) * h0)
    exact hψ_not_zero fun s hs ↦ (mul_eq_zero.mp (hg₂ s hs)).resolve_left (Real.exp_pos _).ne'
  set ω := Real.sqrt (2 * α * P / ν - α ^ 2); have hω_pos : 0 < ω := Real.sqrt_pos.mpr hgap_pos
  have hω_sq : ω ^ 2 = 2 * α * P / ν - α ^ 2 := Real.sq_sqrt hgap_pos.le
  have hν_eq : ν = 2 * α * P / (α ^ 2 + ω ^ 2) := by
    rw [show α ^ 2 + ω ^ 2 = 2 * α * P / ν by linarith]; field_simp [hP.ne', hα.ne', hν.ne']
  have hu₂_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, u₂ s = -ω ^ 2 * u s := fun s hs ↦ by
    dsimp only [u₂]; rw [← hu_eq s hs, hω_sq]; ring
  let C₁ : ℝ → ℝ := fun s ↦ u s * Real.cos (ω * s) - (u₁ s / ω) * Real.sin (ω * s)
  let C₂ : ℝ → ℝ := fun s ↦ u s * Real.sin (ω * s) + (u₁ s / ω) * Real.cos (ω * s)
  have hC₁ : ∀ s ∈ Set.Icc (0 : ℝ) T, C₁ s = u 0 := fun s hs ↦ by
    refine (eq_left_of_hasDerivAt_zero_on_Icc (fun r hr ↦ ?_) hs).trans (by simp [C₁])
    have hlin := hasDerivAt_const_mul_id ω r
    exact (((hu_deriv r).mul hlin.cos).fun_sub (((hu₁_deriv r).div_const ω).mul hlin.sin)
      ).congr_deriv (by rw [hu₂_ode r hr]; field_simp [hω_pos.ne']; ring)
  have hC₂ : ∀ s ∈ Set.Icc (0 : ℝ) T, C₂ s = α * u 0 / ω := fun s hs ↦ by
    refine (eq_left_of_hasDerivAt_zero_on_Icc (fun r hr ↦ ?_) hs).trans (by simp [C₂, hbc0])
    have hlin := hasDerivAt_const_mul_id ω r
    exact (((hu_deriv r).mul hlin.sin).fun_add (((hu₁_deriv r).div_const ω).mul hlin.cos)
      ).congr_deriv (by rw [hu₂_ode r hr]; field_simp [hω_pos.ne']; ring)
  have hu_form : ∀ s ∈ Set.Icc (0 : ℝ) T,
      u s = (u 0 / ω) * (ω * Real.cos (ω * s) + α * Real.sin (ω * s)) := fun s hs ↦ by
    have hcomb : C₁ s * Real.cos (ω * s) + C₂ s * Real.sin (ω * s) = u s := by
      dsimp only [C₁, C₂]; linear_combination u s * Real.cos_sq_add_sin_sq (ω * s)
    rw [← hcomb, hC₁ s hs, hC₂ s hs]; field_simp [hω_pos.ne']
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hψ_not_zero fun s hs ↦ by
    rw [hu_form s hs, h0, zero_div, zero_mul]
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have huT_ne : u T ≠ 0 := fun h0 ↦ hu0_ne (by
    have h1 := hC₁ T hT_mem; dsimp only [C₁] at h1; rw [hbcT, h0] at h1; simp at h1; exact h1.symm)
  have htrig : (ω ^ 2 - α ^ 2) * Real.sin (ω * T) = 2 * ω * α * Real.cos (ω * T) := by
    have hrel : ω * (α * C₁ T - ω * C₂ T) = 0 := by
      rw [hC₁ T hT_mem, hC₂ T hT_mem]; field_simp [hω_pos.ne']; ring
    dsimp only [C₁, C₂] at hrel; rw [hbcT] at hrel
    have hprod : u T * ((ω ^ 2 - α ^ 2) * Real.sin (ω * T) - 2 * ω * α * Real.cos (ω * T)) = 0 := by
      field_simp [hω_pos.ne'] at hrel; linarith
    linarith [(mul_eq_zero.mp hprod).resolve_left huT_ne]
  have hsin_sec : Real.sin (2 * Real.arctan (ω / α) + ω * T) = 0 := by
    rw [Real.sin_add, sin_two_arctan, cos_two_arctan]
    have hden : α ^ 2 + ω ^ 2 ≠ 0 := by positivity
    field_simp [hα.ne', hden]; linarith [htrig]
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_sec
  have hθ_pos : 0 < Real.arctan (ω / α) := Real.arctan_pos.mpr (div_pos hω_pos hα)
  have hm_pos : 0 < m := by
    exact_mod_cast (pos_of_mul_pos_left (by rw [hm]; positivity) Real.pi_pos.le : (0 : ℝ) < m)
  let k : ℕ := (m - 1).toNat; have hsec : 2 * Real.arctan (ω / α) + ω * T = ((k + 1 : ℕ) : ℝ) *
      Real.pi := by rw [← hm, show m = ((k + 1 : ℕ) : ℤ) by omega]; norm_cast
  have hω_eq : ω = ouResonantFreq α T k := ouResonantFreq_unique hα hT hω_pos hsec
  let c : ℝ := (u 0 / ω) * ouNormConst α T k
  have hψ_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, ψ s = c * ouEigenfunction α T k s := fun s hs ↦ by
    rw [← hu_eq s hs, hu_form s hs, ouEigenfunction_apply, ← hω_eq]
    dsimp only [c]; field_simp [(ouNormConst_pos hα hT k).ne']
  have hc_sq : c ^ 2 = 1 := by
    have h1 : (∫ t in (0 : ℝ)..T, ψ t ^ 2) =
        c ^ 2 * ∫ t in (0 : ℝ)..T, ouEigenfunction α T k t * ouEigenfunction α T k t := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun t ht ↦
        by rw [Set.uIcc_of_le hT.le] at ht; rw [hψ_eq t ht]; ring
    simp only [hnorm, ouEigenfunction_orthonormal hα hT k k, ↓reduceIte, mul_one] at h1
    exact h1.symm
  exact ⟨k, c, hc_sq, by rw [hν_eq, hω_eq, ouEigenvalue_apply], hψ_eq⟩
/-- Mercer trace identity `∑_k ouEigenvalue P α T k = P T` (`L252–253`). -/
theorem ouEigenvalue_tsum {P α T : ℝ} (hP : 0 < P) (hα : 0 < α) (hT : 0 < T) :
    (∑' k : ℕ, ouEigenvalue P α T k) = P * T := by
  obtain ⟨ι, _, _, lam, φ, hM, htr, _⟩ := exists_isMercerExpansionOnWindow hT
    (continuous_expAutocorr P α) (isCovarianceKernel_expAutocorr hP.le hα)
  have htr_PT : (∫ t in (0 : ℝ)..T, expAutocorr P α t t) = P * T := by
    simp [intervalIntegral.integral_const, mul_comm]
  choose f c hc_sq hlam_eq hφ_eq using fun i : ι ↦ classify_ou_eigenpair hP hα hT (hM.lam_pos i)
    (by simpa only [sq, ↓reduceIte] using hM.orthonormal i i) (hM.eigenpair i)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; have horth := hM.orthonormal i j; simp only [hne, ↓reduceIte] at horth
    have hcalc : (∫ t in (0 : ℝ)..T, φ i t * φ j t) = (c i * c j) *
        ∫ t in (0 : ℝ)..T, ouEigenfunction α T (f i) t * ouEigenfunction α T (f i) t := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun t ht ↦
        by rw [Set.uIcc_of_le hT.le] at ht; rw [hφ_eq i t ht, hφ_eq j t ht, hij]; ring
    simp only [ouEigenfunction_orthonormal hα hT (f i) (f i), ↓reduceIte, mul_one] at hcalc
    have hprod_sq : (c i * c j) ^ 2 = 1 := by rw [mul_pow, hc_sq i, hc_sq j, mul_one]
    rw [hcalc.symm.trans horth, zero_pow two_ne_zero] at hprod_sq; norm_num at hprod_sq
  have hf_surj : Function.Surjective f := fun k ↦ by
    by_contra hk_miss
    have horth_i : ∀ i : ι, (∫ t in (0 : ℝ)..T, φ i t * ouEigenfunction α T k t) = 0 := fun i ↦ by
      have hk_ne : f i ≠ k := fun h ↦ hk_miss ⟨i, h⟩
      rw [show (∫ t in (0 : ℝ)..T, φ i t * ouEigenfunction α T k t) =
        c i * ∫ t in (0 : ℝ)..T, ouEigenfunction α T (f i) t * ouEigenfunction α T k t by
          rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr
            fun t ht ↦ by rw [Set.uIcc_of_le hT.le] at ht; rw [hφ_eq i t ht]; ring,
        ouEigenfunction_orthonormal hα hT (f i) k]; simp [hk_ne]
    have hsum_zero : ∀ s : Finset ι,
        (∫ t in (0 : ℝ)..T, (∑ i ∈ s, lam i * φ i 0 * φ i t) * ouEigenfunction α T k t) = 0 := by
      intro s; induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
        rw [show (fun t ↦ (∑ i ∈ insert a s, lam i * φ i 0 * φ i t) * ouEigenfunction α T k t) =
          fun t ↦ (lam a * φ a 0) * (φ a t * ouEigenfunction α T k t) +
            (∑ i ∈ s, lam i * φ i 0 * φ i t) * ouEigenfunction α T k t by
              ext t; rw [Finset.sum_insert ha]; ring,
          intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 T)
            ((by fun_prop : Continuous _).intervalIntegrable 0 T),
          intervalIntegral.integral_const_mul, horth_i a, mul_zero, zero_add, ih]
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (ouEigenfunction α T k).continuous.continuousOn
    let M : ℝ := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hunif : TendstoUniformlyOn (fun s : Finset ι ↦ fun t : ℝ ↦
        ((∑ i ∈ s, lam i * φ i 0 * φ i t) - expAutocorr P α 0 t) * ouEigenfunction α T k t)
        0 atTop (Set.uIcc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hM.tendstoUniformlyOn)
        (ε / (2 * M)) (by positivity)] with s hs t ht; rw [Set.uIcc_of_le hT.le] at ht
      have hpt : |expAutocorr P α 0 t - ∑ i ∈ s, lam i * φ i 0 * φ i t| < ε / (2 * M) := by
        simpa only [Real.dist_eq] using hs (0, t) ⟨⟨le_rfl, hT.le⟩, ht⟩
      rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul, abs_sub_comm]
      exact (mul_le_mul hpt.le ((Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_left _ _))
        (abs_nonneg _) (by positivity)).trans_lt
        (by rw [show ε / (2 * M) * M = ε / 2 by field_simp [hM_pos.ne']]; exact half_lt_self hε)
    have htend := hunif.tendsto_intervalIntegral_nhds_zero (μ := volume)
    have hconst : ∀ s : Finset ι, (∫ t in (0 : ℝ)..T,
        ((∑ i ∈ s, lam i * φ i 0 * φ i t) - expAutocorr P α 0 t) * ouEigenfunction α T k t) =
          -(∫ t in (0 : ℝ)..T, expAutocorr P α 0 t * ouEigenfunction α T k t) := fun s ↦ by
      rw [show (fun t ↦ ((∑ i ∈ s, lam i * φ i 0 * φ i t) - expAutocorr P α 0 t) *
          ouEigenfunction α T k t) = fun t ↦ (∑ i ∈ s, lam i * φ i 0 * φ i t) *
            ouEigenfunction α T k t - expAutocorr P α 0 t * ouEigenfunction α T k t by ext t; ring,
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 T)
          ((by simp only [expAutocorr_apply]; fun_prop : Continuous _).intervalIntegrable 0 T),
        hsum_zero s, zero_sub]
    simp only [hconst] at htend
    have hlim0 : (∫ t in (0 : ℝ)..T, expAutocorr P α 0 t * ouEigenfunction α T k t) = 0 :=
      neg_eq_zero.mp (tendsto_const_nhds_iff.mp htend)
    rw [ouEigenfunction_integral_eq hα hT k ⟨le_rfl, hT.le⟩, ouEigenfunction_apply] at hlim0
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at hlim0
    linarith [mul_pos (ouEigenvalue_pos hP hα T k)
      (mul_pos (one_div_pos.mpr (ouNormConst_pos hα hT k)) (ouResonantFreq_pos hα hT k))]
  exact (((Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).tsum_eq (ouEigenvalue P α T)).symm.trans
    (tsum_congr fun i ↦ (hlam_eq i).symm)).trans (htr.trans htr_PT)
private lemma mercer_completeness_ou_aux {P α T : ℝ} (hP : 0 < P) (hα : 0 < α) (hT : 0 < T) :
    IsMercerExpansionOnWindow (expAutocorr P α) T (ouEigenvalue P α T) (ouEigenfunction α T) ∧
      (∑' k : ℕ, ouEigenvalue P α T k ^ 2) =
        ∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..T, expAutocorr P α t₁ t₂ ^ 2 := by
  let K : C(Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T, ℝ) := ⟨fun p ↦ expAutocorr P α p.1.1 p.2.1,
    (continuous_expAutocorr P α).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) T),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := fun _ x ↦ by
    simpa only [K, ContinuousMap.coe_mk, ← sampleCovMatrix_def] using
      posSemidef_sampleCovMatrix_of_isCovarianceKernel (isCovarianceKernel_expAutocorr hP.le hα)
        (fun i ↦ (x i : ℝ))
  have htr : (∑' k : ℕ, ouEigenvalue P α T k) = ∫ t in (0 : ℝ)..T, expAutocorr P α t t := by
    rw [ouEigenvalue_tsum hP hα hT]; simp [intervalIntegral.integral_const, mul_comm]
  obtain ⟨hsum, hhs, hhas, habs, hunif⟩ := MeasureTheory.mercer_completeness_Icc_of_tsum_eq hT
    hK_psd (K' := expAutocorr P α) (fun _ _ ↦ rfl) (ouEigenvalue P α T) (ouEigenfunction α T)
    (ouEigenvalue_pos hP hα T) (ouEigenfunction_orthonormal hα hT)
    (fun k _ hs ↦ ouEigenfunction_integral_eq hα hT k hs) htr
  exact ⟨⟨ouEigenvalue_pos hP hα T, hsum, ouEigenfunction_orthonormal hα hT,
    fun k _ hs ↦ ouEigenfunction_integral_eq hα hT k hs, hhas, habs, hunif⟩, hhs⟩
/-- Complete Mercer expansion of `expAutocorr P α` on `[0, T]`. -/
theorem isMercerExpansionOnWindow_ou {P α T : ℝ} (hP : 0 < P) (hα : 0 < α) (hT : 0 < T) :
    IsMercerExpansionOnWindow (expAutocorr P α) T (ouEigenvalue P α T) (ouEigenfunction α T) :=
  (mercer_completeness_ou_aux hP hα hT).1
/-- Hilbert–Schmidt eigenvalue-square identity `∑_k λ_k² = ∫_0^T ∫_0^T R_X(t₁, t₂)² dt₂ dt₁`. -/
theorem ouEigenvalue_sq_tsum {P α T : ℝ} (hP : 0 < P) (hα : 0 < α) (hT : 0 < T) :
    (∑' k : ℕ, ouEigenvalue P α T k ^ 2) =
      ∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..T, expAutocorr P α t₁ t₂ ^ 2 :=
  (mercer_completeness_ou_aux hP hα hT).2

/-! ### 4. Appendix E improper integral `J(Q, α)` and closed-form `C_sh` (`L300–308`, `L528–576`) -/

/-- Appendix E improper integral `J(Q, α) := ∫_{-∞}^{+∞} log (1 + Q / (α² + ω²)) dω` (`L531`). -/
def ouImproperIntegralJ (Q α : ℝ) : ℝ := ∫ ω : ℝ, Real.log (1 + Q / (α ^ 2 + ω ^ 2))
@[simp] theorem ouImproperIntegralJ_apply (Q α : ℝ) :
    ouImproperIntegralJ Q α = ∫ ω : ℝ, Real.log (1 + Q / (α ^ 2 + ω ^ 2)) := by rfl
theorem ouImproperIntegralJ_def (Q α : ℝ) :
    ouImproperIntegralJ Q α = ∫ ω : ℝ, Real.log (1 + Q / (α ^ 2 + ω ^ 2)) := by rfl
theorem ouImproperIntegralJ_zero_left (α : ℝ) : ouImproperIntegralJ 0 α = 0 := by
  simp [ouImproperIntegralJ_apply]
private lemma integral_inv_add_sq {c : ℝ} (hc : 0 < c) :
    (∫ ω : ℝ, (c ^ 2 + ω ^ 2)⁻¹) = Real.pi / c := by
  have hchg := Measure.integral_comp_mul_left (fun ω : ℝ ↦ (c ^ 2 + ω ^ 2)⁻¹) c
  rw [abs_inv, abs_of_pos hc, smul_eq_mul, show (fun x : ℝ ↦ (c ^ 2 + (c * x) ^ 2)⁻¹) =
    fun x : ℝ ↦ (c ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ by ext x; field_simp [hc.ne'], integral_const_mul,
    integral_univ_inv_one_add_sq] at hchg; field_simp [hc.ne'] at hchg ⊢; linarith
private lemma integrable_inv_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun ω : ℝ ↦ (c ^ 2 + ω ^ 2)⁻¹ := by
  by_contra hnot; have h0 := integral_undef hnot; rw [integral_inv_add_sq hc] at h0
  linarith [div_pos Real.pi_pos hc]
theorem integrable_ouImproperIntegralJ_integrand {Q α : ℝ} (hQ : 0 ≤ Q) (hα : 0 < α) :
    Integrable fun ω : ℝ ↦ Real.log (1 + Q / (α ^ 2 + ω ^ 2)) := by
  have hcont : Continuous fun ω : ℝ ↦ Real.log (1 + Q / (α ^ 2 + ω ^ 2)) :=
    Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) fun ω ↦ by positivity))
      fun ω ↦ by positivity
  refine ((integrable_inv_add_sq hα).const_mul Q).mono' hcont.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_); have hu_nn : 0 ≤ Q / (α ^ 2 + ω ^ 2) := by positivity
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), ← div_eq_mul_inv]
  exact (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
/-- Parametric derivative `∂J(q, α)/∂q = π / √(α² + q)`. -/
theorem hasDerivAt_ouImproperIntegralJ {q α : ℝ} (hq : 0 ≤ q) (hα : 0 < α) :
    HasDerivAt (fun p ↦ ouImproperIntegralJ p α) (Real.pi / Real.sqrt (α ^ 2 + q)) q := by
  let s : Set ℝ := Set.Ioo (-(α ^ 2 / 2)) (q + 1); have hs : s ∈ 𝓝 q :=
    Ioo_mem_nhds (by nlinarith) (by linarith)
  let F : ℝ → ℝ → ℝ := fun p ω ↦ Real.log (1 + p / (α ^ 2 + ω ^ 2))
  let F' : ℝ → ℝ → ℝ := fun p ω ↦ ((α ^ 2 + p) + ω ^ 2)⁻¹
  let c₀ : ℝ := α / Real.sqrt 2; have hc₀ : 0 < c₀ := by positivity
  have hc₀_sq : c₀ ^ 2 = α ^ 2 / 2 := by dsimp only [c₀]; rw [div_pow, Real.sq_sqrt zero_le_two]
  have hden_pos : ∀ {p : ℝ}, p ∈ s → ∀ ω : ℝ, 0 < (α ^ 2 + p) + ω ^ 2 := fun {p} hp ω ↦ by
    have hp1 : -(α ^ 2 / 2) < p := hp.1; nlinarith [sq_pos_of_pos hα, sq_nonneg ω]
  have harg_pos : ∀ {p : ℝ}, p ∈ s → ∀ ω : ℝ, 0 < 1 + p / (α ^ 2 + ω ^ 2) := fun {p} hp ω ↦ by
    have hden : 0 < α ^ 2 + ω ^ 2 := by positivity
    rw [show 1 + p / (α ^ 2 + ω ^ 2) = ((α ^ 2 + p) + ω ^ 2) / (α ^ 2 + ω ^ 2) by
      field_simp [hden.ne']; ring]; exact div_pos (hden_pos hp ω) hden
  have hF_meas : ∀ᶠ p in 𝓝 q, AEStronglyMeasurable (F p) volume := by
    filter_upwards [hs] with p hp; exact (Continuous.log
      (continuous_const.add (continuous_const.div (by fun_prop) fun ω ↦ by positivity))
      fun ω ↦ (harg_pos hp ω).ne').aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂volume, ∀ p ∈ s, ‖F' p ω‖ ≤ (c₀ ^ 2 + ω ^ 2)⁻¹ := .of_forall fun ω p hp ↦ by
    have hp1 : -(α ^ 2 / 2) < p := hp.1; rw [Real.norm_of_nonneg (inv_nonneg.mpr
      (hden_pos hp ω).le), hc₀_sq]; exact inv_anti₀ (by positivity) (by linarith)
  have h_diff : ∀ᵐ ω ∂volume, ∀ p ∈ s, HasDerivAt (F · ω) (F' p ω) p := .of_forall fun ω p hp ↦ by
    have hden : 0 < α ^ 2 + ω ^ 2 := by positivity
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 + r / (α ^ 2 + ω ^ 2)) (1 / (α ^ 2 + ω ^ 2)) p :=
      ((hasDerivAt_const p (1 : ℝ)).fun_add
        ((hasDerivAt_id p).div_const (α ^ 2 + ω ^ 2))).congr_deriv (by ring)
    refine (hlin.log (harg_pos hp ω).ne').congr_deriv ?_; dsimp only [F']; field_simp [hden.ne']
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrable_ouImproperIntegralJ_integrand hq hα)
    ((Continuous.inv₀ (by fun_prop) fun ω ↦ by positivity).aestronglyMeasurable)
    h_bound (integrable_inv_add_sq hc₀) h_diff).2
  have hval : (∫ ω : ℝ, F' q ω) = Real.pi / Real.sqrt (α ^ 2 + q) := by
    rw [show F' q = fun ω : ℝ ↦ (Real.sqrt (α ^ 2 + q) ^ 2 + ω ^ 2)⁻¹ by
      ext ω; dsimp only [F']; rw [Real.sq_sqrt (by positivity)]]
    exact integral_inv_add_sq (by positivity)
  simpa only [ouImproperIntegralJ_apply, F, hval] using hd
/-- Closed-form `J(Q, α) = 2 π (√(α² + Q) - α)` (`\label{eq_proof_integral_3}`, `L559–564`). -/
theorem ouImproperIntegralJ_eq {Q α : ℝ} (hQ : 0 ≤ Q) (hα : 0 < α) :
    ouImproperIntegralJ Q α = 2 * Real.pi * (Real.sqrt (α ^ 2 + Q) - α) := by
  let G : ℝ → ℝ := fun p ↦ 2 * Real.pi * (Real.sqrt (α ^ 2 + p) - α)
  have hdiff : ∀ p ∈ Set.Icc (0 : ℝ) Q,
      HasDerivAt (fun r ↦ ouImproperIntegralJ r α - G r) 0 p := fun p hp ↦ by
    have hp0 : 0 ≤ p := hp.1; have hpos : 0 < α ^ 2 + p := by positivity
    have hlin : HasDerivAt (fun r : ℝ ↦ α ^ 2 + r) 1 p :=
      ((hasDerivAt_const p (α ^ 2)).fun_add (hasDerivAt_id p)).congr_deriv (zero_add 1)
    have hdG : HasDerivAt G (Real.pi / Real.sqrt (α ^ 2 + p)) p :=
      (((hlin.sqrt hpos.ne').sub_const α).const_mul (2 * Real.pi)).congr_deriv
        (by field_simp [hpos.ne'])
    exact ((hasDerivAt_ouImproperIntegralJ hp0 hα).fun_sub hdG).congr_deriv (sub_self _)
  have heq := eq_left_of_hasDerivAt_zero_on_Icc hdiff ⟨hQ, le_rfl⟩
  have hG0 : G 0 = 0 := by dsimp only [G]; rw [add_zero, Real.sqrt_sq hα.le, sub_self, mul_zero]
  rw [ouImproperIntegralJ_zero_left, hG0, sub_zero, sub_eq_zero] at heq; exact heq
/-- Closed-form angular-frequency AWGN Shannon capacity (`\label{eq_Csh_example2}`, `L300–308`). -/
theorem shannonAngularCapacity_expAngularPSD {P α n₀ : ℝ} (hP : 0 ≤ P) (hα : 0 < α)
    (hn₀ : 0 < n₀) : shannonAngularCapacity (expAngularPSD P α) n₀ =
      (1 / 2 : ℝ) * (Real.sqrt (α ^ 2 + 4 * P * α / n₀) - α) := by
  rw [shannonAngularCapacity_apply, show (∫ ω : ℝ, Real.log (1 + expAngularPSD P α ω / (n₀ / 2))) =
      ouImproperIntegralJ (4 * P * α / n₀) α from integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [expAngularPSD_apply]; have hden : α ^ 2 + ω ^ 2 ≠ 0 := by positivity
        congr 1; field_simp [hden, hn₀.ne']; ring),
    ouImproperIntegralJ_eq (by positivity) hα]; field_simp [Real.pi_ne_zero]; ring
/-- Closed-form ordinary-frequency AWGN Shannon capacity (`\label{eq_Csh_example2}`, `L300–308`). -/
theorem shannonColoredCapacity_expAngularPSD {P α n₀ : ℝ} (hP : 0 ≤ P) (hα : 0 < α) (hn₀ : 0 < n₀) :
    shannonColoredCapacity (fun f ↦ expAngularPSD P α (2 * Real.pi * f)) (fun _ ↦ n₀ / 2) =
      (1 / 2 : ℝ) * (Real.sqrt (α ^ 2 + 4 * P * α / n₀) - α) := by
  rw [shannonColoredCapacity_eq_shannonAngularCapacity,
    shannonAngularCapacity_expAngularPSD hP hα hn₀]

end Papers.arxiv_2111_00444
end
