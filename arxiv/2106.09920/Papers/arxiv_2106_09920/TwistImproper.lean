module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Richard Nock, Lalitha
   Sankar, "Being Properly Improper", arXiv:2106.09920 (v2), https://arxiv.org/abs/2106.09920.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09920.Defs
public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Twist-Improperness of Focal Loss and Super Loss

This module formalizes the twist-improperness results of Sypherd, Nock, and Sankar,
*Being Properly Improper* (`arXiv:2106.09920v2`), under standard Lean axioms:

1. **Focal loss**: definition of the focal loss family `focalLoss γ` (`γ ≥ 0`), symmetry,
   agreement at `γ = 0` with logarithmic loss `alphaLoss 1`, well-behavedness (`IsWellBehaved`),
   interior first-order stationarity in terms of `focalAux`, monotone decrease of the ratio
   `focalAux u γ / focalAux (1 - u) γ` on `γ ≥ 0` for `u ∈ (0, 1 / 2]`, and twist-improperness
   (`not_isTwistProper_focalLoss`).
2. **Super Loss**: definition of the Super Loss wrapper `superLoss ℓ τ lam` on extended-real
   `CPELoss` partial losses (allowing `+∞` boundary divergences as in log loss) via
   `superLossTransformEReal` and the principal branch `Real.lambertW` of Lambert's `W` function,
   the Lambert-`W` identities and supremum `sup_{z ≥ -e⁻¹} exp(-W(z)) = e`, stationarity and
   global optimality of `superLossSigma`, everywhere differentiability `d/dy L*_λ(y) = σ*(y)` and
   strict monotonicity of `superLossTransform`, interior first-order optimality, interior
   twist-improperness (`not_interiorTwistProper_superLoss`), unconditional twist-improperness
   (`not_isTwistProper_superLoss`), and instantiations for log loss (`alphaLoss 1`),
   `(1 / 2)`-loss (`alphaLoss (1 / 2)`), and finite real-valued partial losses.

## Main declarations

* `Papers.arxiv_2106_09920.focalLossPos`, `focalLoss`, `focalAux`: focal loss and its
  first-order auxiliary function `f(u, γ) = u^γ (γ (1 - u) log(1 - u) - u)`.
* `Papers.arxiv_2106_09920.isSymmetric_focalLoss`, `focalLoss_zero_eqOn_alphaLoss_one`,
  `isWellBehaved_focalLoss`: structural regularity of focal loss.
* `Papers.arxiv_2106_09920.focalLoss_fermat_eq`, `focalLoss_fermat_div_eq`, `focalAux_div_le`,
  `not_isTwistProper_focalLoss`: first-order stationarity, ratio bound, and twist-improperness
  of focal loss.
* `Papers.arxiv_2106_09920.superLossObj`, `superLossSigma`, `superLossTransform`,
  `superLossTransformEReal`, `superLoss`: Super Loss objective, closed-form Lambert-`W` minimizer
  `σ*`, transformed partial loss `L*_λ` on `ℝ` and `EReal`, and wrapped `CPELoss`.
* `Papers.arxiv_2106_09920.sSup_exp_neg_lambertW`, `hasDerivAt_superLossObj_superLossSigma`,
  `superLossTransform_le_superLossObj`, `hasDerivAt_superLossTransform`,
  `hasDerivAt_superLossTransform_comp`, `strictMono_superLossTransform`: Lambert-`W` supremum,
  variational optimality of `σ*`, exact chain-rule derivative, and strict monotonicity.
* `Papers.arxiv_2106_09920.superLoss_fermat_eq`, `not_interiorTwistProper_superLoss`,
  `not_isTwistProper_superLoss`, `not_isTwistProper_superLoss_alphaLoss_one`,
  `not_isTwistProper_superLoss_alphaLoss_half`, `not_isTwistProper_superLoss_ofReal`:
  interior and full twist-improperness of Super Loss for extended-real and real partial losses.

## Source correspondence

* Section 4 (Lemma 6, `main.tex:408–410`) and Appendix A.3 (`main.tex:1065–1103`):
  `focalLossPos`, `focalLoss`, `focalAux`, `focalLoss_fermat_eq`, `focalLoss_fermat_div_eq`,
  `focalAux_div_le`, `not_isTwistProper_focalLoss`.
* Appendix A.3 (Lemma 13, `main.tex:1106–1192`): `superLossObj`, `superLossSigma`,
  `superLossTransform`, `superLossTransformEReal`, `superLoss`, `sSup_exp_neg_lambertW`,
  `hasDerivAt_superLossTransform`, `hasDerivAt_superLossTransform_comp`,
  `strictMono_superLossTransform`, `superLoss_fermat_eq`, `not_interiorTwistProper_superLoss`,
  `not_isTwistProper_superLoss`.
-/

public section

namespace Papers.arxiv_2106_09920

open Set Filter
open scoped Topology

/-! ### Focal loss: definition and basic regularity -/

/-- Positive-class partial loss `ℓ₁^FL(u) = -(1 - u)^γ log u` of the focal loss, extended by `⊤`
on `(-∞, 0]` to preserve continuity at `u = 0`. -/
noncomputable def focalLossPos (γ u : ℝ) : EReal :=
  if u ≤ 0 then ⊤ else (((-(1 - u) ^ γ * Real.log u) : ℝ) : EReal)

lemma focalLossPos_def (γ u : ℝ) :
    focalLossPos γ u = if u ≤ 0 then ⊤ else (((-(1 - u) ^ γ * Real.log u) : ℝ) : EReal) := by
  rfl

lemma focalLossPos_of_nonpos {γ u : ℝ} (hu : u ≤ 0) : focalLossPos γ u = ⊤ := by
  simp [focalLossPos, hu]

lemma focalLossPos_of_pos {γ u : ℝ} (hu : 0 < u) :
    focalLossPos γ u = (((-(1 - u) ^ γ * Real.log u) : ℝ) : EReal) := by
  have hle : ¬ u ≤ 0 := not_le.mpr hu
  simp [focalLossPos, hle]

/-- Focal loss family parameterized by focusing parameter `γ : ℝ`, with symmetric negative-class
partial loss `ℓ₋₁^FL(u) = ℓ₁^FL(1 - u)`. -/
noncomputable def focalLoss (γ : ℝ) : CPELoss :=
  ⟨focalLossPos γ, fun u ↦ focalLossPos γ (1 - u)⟩

lemma focalLoss_def (γ : ℝ) :
    focalLoss γ = ⟨focalLossPos γ, fun u ↦ focalLossPos γ (1 - u)⟩ := by rfl

@[simp]
lemma focalLoss_lossPos (γ u : ℝ) : (focalLoss γ).lossPos u = focalLossPos γ u := by rfl

@[simp]
lemma focalLoss_lossNeg (γ u : ℝ) : (focalLoss γ).lossNeg u = focalLossPos γ (1 - u) := by rfl

/-- The focal loss is symmetric on `[0, 1]` for every `γ : ℝ`. -/
theorem isSymmetric_focalLoss (γ : ℝ) : (focalLoss γ).IsSymmetric := by
  rw [CPELoss.isSymmetric_iff]
  intro u _
  simp [sub_sub_cancel]

/-- At `γ = 0`, the focal loss coincides with logarithmic loss `alphaLoss 1`. -/
theorem focalLoss_zero_eq_alphaLoss_one : focalLoss 0 = alphaLoss 1 := by
  ext u
  · rcases le_or_gt u 0 with hu | hu
    · rw [focalLoss_lossPos, focalLossPos_of_nonpos hu, alphaLoss_one_lossPos_of_nonpos hu]
    · rw [focalLoss_lossPos, focalLossPos_of_pos hu, alphaLoss_one_lossPos_of_pos hu]
      simp
  · rcases le_or_gt (1 - u) 0 with hu | hu
    · rw [focalLoss_lossNeg, focalLossPos_of_nonpos hu, alphaLoss_lossNeg,
        ← alphaLoss_lossPos, alphaLoss_one_lossPos_of_nonpos hu]
    · rw [focalLoss_lossNeg, focalLossPos_of_pos hu, alphaLoss_lossNeg,
        ← alphaLoss_lossPos, alphaLoss_one_lossPos_of_pos hu]
      simp

/-- At `γ = 0`, both partial losses of `focalLoss 0` agree with those of `alphaLoss 1` on
`[0, 1]`. -/
theorem focalLoss_zero_eqOn_alphaLoss_one :
    ∀ u ∈ Icc (0 : ℝ) 1,
      (focalLoss 0).lossPos u = (alphaLoss 1).lossPos u ∧
        (focalLoss 0).lossNeg u = (alphaLoss 1).lossNeg u := by
  intro u _
  rw [focalLoss_zero_eq_alphaLoss_one]
  exact ⟨rfl, rfl⟩

private lemma continuousOn_focalLossPos {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (focalLossPos γ) (Icc 0 1) := by
  have hpow_cont : Continuous fun x : ℝ ↦ (1 - x) ^ γ :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hγ
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [ContinuousWithinAt]
    have hEq : Icc (0 : ℝ) 1 = {0} ∪ Ioc 0 1 := by
      ext x
      simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun hx ↦ (eq_or_lt_of_le hx.1).imp Eq.symm (fun h ↦ ⟨h, hx.2⟩),
        fun hx ↦ hx.elim (fun h ↦ ⟨h.ge, by linarith⟩) fun h ↦ ⟨h.1.le, h.2⟩⟩
    rw [hEq, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
    refine ⟨tendsto_pure_nhds (focalLossPos γ) 0, ?_⟩
    rw [focalLossPos_of_nonpos le_rfl]
    have hpow0 : Tendsto (fun x : ℝ ↦ (1 - x) ^ γ) (𝓝[>] 0) (𝓝 1) := by
      have h1 : ((1 : ℝ) - 0) ^ γ = 1 := by simp
      simpa [h1] using (hpow_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlog0 : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hprod : Tendsto (fun x : ℝ ↦ -(1 - x) ^ γ * Real.log x) (𝓝[>] 0) atTop := by
      have h := hpow0.pos_mul_atTop zero_lt_one hlog0
      refine h.congr fun x ↦ ?_
      ring
    have hEReal :
        Tendsto (fun x : ℝ ↦ (((-(1 - x) ^ γ * Real.log x) : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ⊤) :=
      EReal.tendsto_coe_nhds_top_iff.mpr hprod
    have hmono : Tendsto (fun x : ℝ ↦ (((-(1 - x) ^ γ * Real.log x) : ℝ) : EReal))
        (𝓝[Ioc 0 1] 0) (𝓝 ⊤) :=
      hEReal.mono_left (nhdsWithin_mono 0 Ioc_subset_Ioi_self)
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (focalLossPos_of_pos hx.1).symm
  · have hcontAt : ContinuousAt (fun x : ℝ ↦ (((-(1 - x) ^ γ * Real.log x) : ℝ) : EReal)) u := by
      refine EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.comp ?_
      exact hpow_cont.neg.continuousAt.mul (Real.continuousAt_log hu0.ne')
    refine hcontAt.continuousWithinAt.congr_of_eventuallyEq ?_ (focalLossPos_of_pos hu0)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu0)] with x hx
    exact focalLossPos_of_pos hx

/-- For every `γ ≥ 0`, `focalLoss γ` satisfies the standing regularity condition
`CPELoss.IsWellBehaved`. -/
theorem isWellBehaved_focalLoss {γ : ℝ} (hγ : 0 ≤ γ) : (focalLoss γ).IsWellBehaved := by
  rw [CPELoss.isWellBehaved_iff]
  have hpos : ContinuousOn (focalLossPos γ) (Icc 0 1) := continuousOn_focalLossPos hγ
  refine ⟨hpos, hpos.comp (continuous_const.sub continuous_id).continuousOn ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  · intro u _
    rw [focalLoss_lossPos, focalLoss_lossNeg]
    refine ⟨?_, ?_⟩
    · rcases le_or_gt u 0 with h1 | h1
      · rw [focalLossPos_of_nonpos h1]
        exact top_ne_bot
      · rw [focalLossPos_of_pos h1]
        exact EReal.coe_ne_bot _
    · rcases le_or_gt (1 - u) 0 with h2 | h2
      · rw [focalLossPos_of_nonpos h2]
        exact top_ne_bot
      · rw [focalLossPos_of_pos h2]
        exact EReal.coe_ne_bot _
  · intro u hu
    rw [focalLoss_lossPos, focalLoss_lossNeg, focalLossPos_of_pos hu.1,
      focalLossPos_of_pos (sub_pos.mpr hu.2)]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_top _⟩

/-! ### Focal loss: first-order condition, ratio monotonicity, and twist-improperness -/

/-- Auxiliary function `f(u, γ) = u^γ (γ (1 - u) log(1 - u) - u)` governing interior critical
points of the focal conditional risk. -/
noncomputable def focalAux (u γ : ℝ) : ℝ :=
  u ^ γ * (γ * (1 - u) * Real.log (1 - u) - u)

lemma focalAux_def (u γ : ℝ) :
    focalAux u γ = u ^ γ * (γ * (1 - u) * Real.log (1 - u) - u) := by rfl

@[simp]
lemma focalAux_zero_right (u : ℝ) : focalAux u 0 = -u := by
  simp [focalAux]

/-- For every `u ∈ (0, 1)` and `γ ≥ 0`, `focalAux u γ < 0`. -/
lemma focalAux_neg {u γ : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hγ : 0 ≤ γ) : focalAux u γ < 0 := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hlog : Real.log (1 - u) < 0 := Real.log_neg hu1 (sub_lt_self 1 hu0)
  have hterm : γ * (1 - u) * Real.log (1 - u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ hu1.le) hlog.le
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hu0 γ) (by linarith)

private noncomputable def focalRiskReal (γ v u : ℝ) : ℝ :=
  v * (-(1 - u) ^ γ * Real.log u) + (1 - v) * (-u ^ γ * Real.log (1 - u))

private lemma pointwiseRisk_focalLoss_eq_coe {γ v u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (focalLoss γ).pointwiseRisk u v = ((focalRiskReal γ v u : ℝ) : EReal) := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  rw [CPELoss.pointwiseRisk_def, focalLoss_lossPos, focalLoss_lossNeg,
    focalLossPos_of_pos hu0, focalLossPos_of_pos hu1, sub_sub_cancel]
  simp [focalRiskReal, EReal.coe_add, EReal.coe_mul]

private lemma hasDerivAt_focalBranch (γ : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ γ * Real.log x)
      (focalAux (1 - u) γ / (u * (1 - u))) u := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ γ) (-1 * γ * (1 - u) ^ (γ - 1)) u :=
    ((hasDerivAt_const u 1).sub (hasDerivAt_id u) |>.congr_deriv (by ring)).rpow_const
      (Or.inl hu1.ne')
  have hprod : HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ γ * Real.log x)
      (-(-1 * γ * (1 - u) ^ (γ - 1)) * Real.log u + -(1 - u) ^ γ * u⁻¹) u :=
    h1.neg.mul (Real.hasDerivAt_log hu0.ne')
  refine hprod.congr_deriv ?_
  have hrpow : (1 - u) ^ (γ - 1) = (1 - u) ^ γ * (1 - u)⁻¹ := Real.rpow_sub_one hu1.ne' γ
  rw [hrpow, focalAux, sub_sub_cancel]
  field_simp [hu0.ne', hu1.ne']
  ring

/-- Interior first-order optimality condition for focal loss: if `u ∈ (0, 1)` minimizes the
conditional risk at `v`, then `(1 - v) f(u, γ) = v f(1 - u, γ)`. -/
theorem focalLoss_fermat_eq {γ u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hmem : u ∈ (focalLoss γ).bayesTiltedEstimate v) :
    (1 - v) * focalAux u γ = v * focalAux (1 - u) γ := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hu_symm : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨hu1, sub_lt_self 1 hu0⟩
  have hmem_eq : (focalLoss γ).pointwiseRisk u v = (focalLoss γ).bayesRiskEReal v :=
    ((CPELoss.mem_bayesTiltedEstimate_iff _ _ _).mp hmem).2
  have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ γ * Real.log x)
      (focalAux (1 - u) γ / (u * (1 - u))) u := hasDerivAt_focalBranch γ hu
  have hd2_raw : HasDerivAt (fun x : ℝ ↦ -(1 - (1 - x)) ^ γ * Real.log (1 - x))
      (focalAux (1 - (1 - u)) γ / ((1 - u) * (1 - (1 - u))) * (-1)) u :=
    (hasDerivAt_focalBranch γ hu_symm).comp u
      (((hasDerivAt_const u 1).sub (hasDerivAt_id u)).congr_deriv (by ring))
  have hd2 : HasDerivAt (fun x : ℝ ↦ -x ^ γ * Real.log (1 - x))
      (-(focalAux u γ / (u * (1 - u)))) u := by
    refine (hd2_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp [sub_sub_cancel]
    · simp only [sub_sub_cancel]
      ring
  have hderiv : HasDerivAt (focalRiskReal γ v)
      (v * (focalAux (1 - u) γ / (u * (1 - u))) +
        (1 - v) * (-(focalAux u γ / (u * (1 - u))))) u :=
    (hd1.const_mul v).add (hd2.const_mul (1 - v))
  have hloc : IsLocalMin (focalRiskReal γ v) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hle : (focalLoss γ).pointwiseRisk u v ≤ (focalLoss γ).pointwiseRisk x v := by
      rw [hmem_eq, CPELoss.bayesRiskEReal_def]
      exact biInf_le _ hxIcc
    rw [pointwiseRisk_focalLoss_eq_coe hu, pointwiseRisk_focalLoss_eq_coe hx] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hzero : deriv (focalRiskReal γ v) u = 0 := hloc.deriv_eq_zero
  rw [hderiv.deriv] at hzero
  have hden : u * (1 - u) ≠ 0 := mul_ne_zero hu0.ne' hu1.ne'
  have hmul := congrArg (fun t ↦ t * (u * (1 - u))) hzero
  field_simp [hden] at hmul
  linarith

/-- Ratio form of interior first-order optimality for focal loss: for `u ∈ (0, 1)`, `v ∈ (0, 1)`,
and `γ ≥ 0`, `u ∈ (focalLoss γ).bayesTiltedEstimate v` implies
`focalAux u γ / focalAux (1 - u) γ = v / (1 - v)`. -/
theorem focalLoss_fermat_div_eq {γ u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hγ : 0 ≤ γ) (hmem : u ∈ (focalLoss γ).bayesTiltedEstimate v) :
    focalAux u γ / focalAux (1 - u) γ = v / (1 - v) := by
  have hf := focalLoss_fermat_eq hu hmem
  have hden : focalAux (1 - u) γ ≠ 0 :=
    (focalAux_neg ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩ hγ).ne
  have hv1 : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
  rw [div_eq_div_iff hden hv1]
  linarith

private noncomputable def focalSmallB (u : ℝ) : ℝ :=
  u * Real.log u - (1 - u) * Real.log (1 - u)

private lemma focalSmallB_nonpos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    focalSmallB u ≤ 0 := by
  have hcont : Continuous focalSmallB :=
    Real.continuous_mul_log.sub
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  let g : ℝ → ℝ := fun x ↦ Real.log x + Real.log (1 - x) + 2
  have hg : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt focalSmallB (g x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 := Real.hasDerivAt_mul_log hx0
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
        ((Real.log (1 - x) + 1) * (-1)) x :=
      (Real.hasDerivAt_mul_log hx1).comp x
        (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring))
    refine (h1.sub h2).congr_deriv ?_
    simp only [g]
    ring
  have hg' : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (deriv focalSmallB) (x⁻¹ - (1 - x)⁻¹) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hdg : HasDerivAt g (x⁻¹ - (1 - x)⁻¹) x := by
      have hlog1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log hx1).comp x
          (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring))
      refine ((Real.hasDerivAt_log hx0).add hlog1 |>.add (hasDerivAt_const x 2)).congr_deriv ?_
      ring
    refine hdg.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hg y hy).deriv
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) (1 / 2)) focalSmallB := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 (1 / 2)) hcont.continuousOn ?_ ?_ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx ↦ (hg' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply, (hg' x hx).deriv]
      exact sub_nonneg.mpr (inv_le_inv₀ (by linarith [hx.2]) hx.1 |>.mpr (by linarith [hx.2]))
  have hw0 : 0 ≤ 1 - 2 * u := by linarith [hu.2]
  have hw1 : 0 ≤ 2 * u := by linarith [hu.1]
  have hwsum : (1 - 2 * u) + 2 * u = 1 := by ring
  have hcomb : (1 - 2 * u) • (0 : ℝ) + (2 * u) • (1 / 2 : ℝ) = u := by
    simp only [smul_eq_mul]
    ring
  have h0 : focalSmallB 0 = 0 := by simp [focalSmallB]
  have hhalf : focalSmallB (1 / 2) = 0 := by
    simp only [focalSmallB]
    norm_num
  have hineq := hconv.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hw0 hw1 hwsum
  rw [hcomb, h0, hhalf] at hineq
  simpa using hineq

private lemma hasDerivAt_focalAux {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (γ : ℝ) :
    HasDerivAt (focalAux u)
      (u ^ γ * (γ * ((1 - u) * Real.log (1 - u) * Real.log u) - focalSmallB u)) γ := by
  have hu0 : 0 < u := hu.1
  have h1 : HasDerivAt (fun t : ℝ ↦ u ^ t) (u ^ γ * Real.log u) γ :=
    (Real.hasStrictDerivAt_const_rpow hu0 γ).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (1 - u) * Real.log (1 - u) - u)
      ((1 - u) * Real.log (1 - u)) γ := by
    have hlin : (fun t : ℝ ↦ t * (1 - u) * Real.log (1 - u) - u) =
        fun t ↦ t * ((1 - u) * Real.log (1 - u)) - u := by
      ext t
      ring
    rw [hlin]
    exact (((hasDerivAt_id γ).mul_const ((1 - u) * Real.log (1 - u))).sub
      (hasDerivAt_const γ u)).congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  simp only [focalSmallB]
  ring

/-- For fixed `u ∈ (0, 1 / 2]`, the ratio `γ ↦ focalAux u γ / focalAux (1 - u) γ` is antitone
on `[0, ∞)`. -/
theorem antitoneOn_focalAux_div {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    AntitoneOn (fun γ ↦ focalAux u γ / focalAux (1 - u) γ) (Ici 0) := by
  have huIoo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  have hu_symm : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  let L₁ : ℝ := Real.log u
  let L₂ : ℝ := Real.log (1 - u)
  let A : ℝ := u * (1 - u) * L₁ * L₂ * (L₁ - L₂)
  let B : ℝ := -(L₁ - L₂) * (u ^ 2 * L₁ + (1 - u) ^ 2 * L₂)
  let C : ℝ := focalSmallB u
  have hder : ∀ γ : ℝ, 0 ≤ γ →
      HasDerivAt (fun t ↦ focalAux u t / focalAux (1 - u) t)
        (((u * (1 - u)) ^ γ / (focalAux (1 - u) γ) ^ 2) * (A * γ ^ 2 + B * γ + C)) γ := by
    intro γ hγ
    have hne : focalAux (1 - u) γ ≠ 0 := (focalAux_neg hu_symm hγ).ne
    have hd1 := hasDerivAt_focalAux huIoo γ
    have hd2 := hasDerivAt_focalAux hu_symm γ
    refine (hd1.div hd2 hne).congr_deriv ?_
    have hmul_rpow : (u * (1 - u)) ^ γ = u ^ γ * (1 - u) ^ γ :=
      Real.mul_rpow huIoo.1.le hu_symm.1.le
    rw [hmul_rpow]
    simp only [focalAux, focalSmallB, A, B, C, L₁, L₂, sub_sub_cancel]
    field_simp [hne]
    ring
  have hcont : ContinuousOn (fun t ↦ focalAux u t / focalAux (1 - u) t) (Ici 0) :=
    fun γ hγ ↦ (hder γ hγ).continuousAt.continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
  · rw [interior_Ici]
    exact fun γ hγ ↦ (hder γ hγ.le).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro γ hγ
    rw [(hder γ hγ.le).deriv]
    have hL1 : L₁ < 0 := Real.log_neg huIoo.1 huIoo.2
    have hL2 : L₂ < 0 := Real.log_neg hu_symm.1 hu_symm.2
    have hLdiff : L₁ - L₂ ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log huIoo.1 (by linarith [hu.2]))
    have hA : A ≤ 0 := by
      have hpos : 0 ≤ u * (1 - u) * (L₁ * L₂) :=
        mul_nonneg (mul_nonneg huIoo.1.le hu_symm.1.le) (mul_pos_of_neg_of_neg hL1 hL2).le
      simpa [A, mul_assoc] using mul_nonpos_of_nonneg_of_nonpos hpos hLdiff
    have hB : B ≤ 0 := by
      have hneg_sum : u ^ 2 * L₁ + (1 - u) ^ 2 * L₂ ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hL1.le)
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - u)) hL2.le)
      have hnonneg : 0 ≤ -(L₁ - L₂) := neg_nonneg.mpr hLdiff
      exact mul_nonpos_of_nonneg_of_nonpos hnonneg hneg_sum
    have hC : C ≤ 0 := focalSmallB_nonpos ⟨hu.1.le, hu.2⟩
    have hquad : A * γ ^ 2 + B * γ + C ≤ 0 := by
      have h1 : A * γ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg γ)
      have h2 : B * γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB hγ.le
      linarith
    have hfac : 0 ≤ (u * (1 - u)) ^ γ / (focalAux (1 - u) γ) ^ 2 :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg huIoo.1.le hu_symm.1.le) γ) (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos hfac hquad

/-- For every `u ∈ (0, 1 / 2]` and `γ ≥ 0`, `focalAux u γ / focalAux (1 - u) γ ≤ u / (1 - u)`. -/
theorem focalAux_div_le {u γ : ℝ} (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) (hγ : 0 ≤ γ) :
    focalAux u γ / focalAux (1 - u) γ ≤ u / (1 - u) := by
  have hmono : focalAux u γ / focalAux (1 - u) γ ≤ focalAux u 0 / focalAux (1 - u) 0 :=
    antitoneOn_focalAux_div hu self_mem_Ici hγ hγ
  have h0 : focalAux u 0 / focalAux (1 - u) 0 = u / (1 - u) := by
    simp only [focalAux_zero_right, neg_div_neg_eq]
  rwa [h0] at hmono

/-- The focal loss family `{focalLoss γ}_{γ ≥ 0}` is not twist-proper. -/
theorem not_isTwistProper_focalLoss :
    ¬ IsTwistProper (fun γ : {γ : ℝ // 0 ≤ γ} ↦ focalLoss γ.1) := by
  rw [isTwistProper_iff]
  intro h
  obtain ⟨⟨γ, hγ⟩, hmem⟩ :=
    h (1 / 4) ⟨by norm_num, by norm_num⟩ (3 / 4) ⟨by norm_num, by norm_num⟩
  have hratio_eq := focalLoss_fermat_div_eq ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hγ hmem
  have hratio_le : focalAux (1 / 4) γ / focalAux (1 - 1 / 4) γ ≤ (1 / 4) / (1 - 1 / 4) :=
    focalAux_div_le ⟨by norm_num, by norm_num⟩ hγ
  rw [hratio_eq] at hratio_le
  norm_num at hratio_le

/-! ### Super Loss: Lambert-`W` minimizer, derivative identity, and twist-improperness -/

/-- Pointwise Super Loss variational objective `(y - τ) σ + λ (log σ)^2`. -/
noncomputable def superLossObj (y τ lam σ : ℝ) : ℝ :=
  (y - τ) * σ + lam * (Real.log σ) ^ 2

lemma superLossObj_def (y τ lam σ : ℝ) :
    superLossObj y τ lam σ = (y - τ) * σ + lam * (Real.log σ) ^ 2 := by rfl

/-- Closed-form Lambert-`W` confidence weight
`σ*(y) = exp(-W(max(-e⁻¹, (y - τ) / (2 λ))))` of the Super Loss. -/
noncomputable def superLossSigma (τ lam y : ℝ) : ℝ :=
  Real.exp (-Real.lambertW (max (-Real.exp (-1)) ((y - τ) / (2 * lam))))

lemma superLossSigma_def (τ lam y : ℝ) :
    superLossSigma τ lam y =
      Real.exp (-Real.lambertW (max (-Real.exp (-1)) ((y - τ) / (2 * lam)))) := by
  rfl

/-- Equivalence between `1 / 2 * max(-2 e⁻¹, (y - τ) / λ)` and `max(-e⁻¹, (y - τ) / (2 λ))`. -/
lemma superLossSigma_arg_eq (τ lam y : ℝ) :
    (1 / 2 : ℝ) * max (-2 * Real.exp (-1)) ((y - τ) / lam) =
      max (-Real.exp (-1)) ((y - τ) / (2 * lam)) := by
  have hmul :=
    mul_max_of_nonneg (-2 * Real.exp (-1)) ((y - τ) / lam) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hmul.trans ?_
  congr 1 <;> ring

/-- Transformed partial loss `L*_λ(y) = (y - τ) σ*(y) + λ (log σ*(y))^2` of the Super Loss. -/
noncomputable def superLossTransform (τ lam y : ℝ) : ℝ :=
  superLossObj y τ lam (superLossSigma τ lam y)

lemma superLossTransform_def (τ lam y : ℝ) :
    superLossTransform τ lam y = superLossObj y τ lam (superLossSigma τ lam y) := by rfl

/-- Extended-real Super Loss transform `L*_λ : EReal → EReal`, extending `superLossTransform τ lam`
to `±∞` by `⊥ ↦ ⊥` and `⊤ ↦ ⊤`. -/
noncomputable def superLossTransformEReal (τ lam : ℝ) (y : EReal) : EReal :=
  if y = ⊥ then ⊥
  else if y = ⊤ then ⊤
  else (superLossTransform τ lam y.toReal : EReal)

lemma superLossTransformEReal_def (τ lam : ℝ) (y : EReal) :
    superLossTransformEReal τ lam y =
      if y = ⊥ then ⊥
      else if y = ⊤ then ⊤
      else (superLossTransform τ lam y.toReal : EReal) := by rfl

@[simp]
lemma superLossTransformEReal_bot (τ lam : ℝ) :
    superLossTransformEReal τ lam ⊥ = ⊥ := by
  simp [superLossTransformEReal]

@[simp]
lemma superLossTransformEReal_top (τ lam : ℝ) :
    superLossTransformEReal τ lam ⊤ = ⊤ := by
  simp [superLossTransformEReal]

@[simp]
lemma superLossTransformEReal_coe (τ lam r : ℝ) :
    superLossTransformEReal τ lam (r : EReal) = (superLossTransform τ lam r : EReal) := by
  simp [superLossTransformEReal]

/-- Super Loss wrapper of an extended-real `CPELoss` `ℓ` with threshold `τ` and regularization
parameter `λ`. -/
noncomputable def superLoss (ℓ : CPELoss) (τ lam : ℝ) : CPELoss where
  lossPos u := superLossTransformEReal τ lam (ℓ.lossPos u)
  lossNeg u := superLossTransformEReal τ lam (ℓ.lossNeg u)

lemma superLoss_def (ℓ : CPELoss) (τ lam : ℝ) :
    superLoss ℓ τ lam =
      ⟨fun u ↦ superLossTransformEReal τ lam (ℓ.lossPos u),
        fun u ↦ superLossTransformEReal τ lam (ℓ.lossNeg u)⟩ := by rfl

@[simp]
lemma superLoss_lossPos (ℓ : CPELoss) (τ lam u : ℝ) :
    (superLoss ℓ τ lam).lossPos u = superLossTransformEReal τ lam (ℓ.lossPos u) := by rfl

@[simp]
lemma superLoss_lossNeg (ℓ : CPELoss) (τ lam u : ℝ) :
    (superLoss ℓ τ lam).lossNeg u = superLossTransformEReal τ lam (ℓ.lossNeg u) := by rfl

lemma superLoss_ofReal (ℓ₁ ℓ₂ : ℝ → ℝ) (τ lam : ℝ) :
    superLoss (CPELoss.ofReal ℓ₁ ℓ₂) τ lam =
      CPELoss.ofReal (fun u ↦ superLossTransform τ lam (ℓ₁ u))
        (fun u ↦ superLossTransform τ lam (ℓ₂ u)) := by
  ext u <;> simp [superLoss]

/-- Derivative identity `W'(z) = 1 / (z + exp(W(z)))` on `(-e⁻¹, ∞)`. -/
theorem hasDerivAt_lambertW_inv_add_exp {z : ℝ} (hz : -Real.exp (-1) < z) :
    HasDerivAt Real.lambertW (1 / (z + Real.exp (Real.lambertW z))) z := by
  refine (Real.hasDerivAt_lambertW hz).congr_deriv ?_
  have h1 : 1 + Real.lambertW z ≠ 0 := by linarith [Real.lambertW_neg_one_lt hz]
  have hmul : Real.lambertW z * Real.exp (Real.lambertW z) = z := Real.lambertW_mul_exp hz.le
  have hden : z + Real.exp (Real.lambertW z) =
      (1 + Real.lambertW z) * Real.exp (Real.lambertW z) := by
    linarith
  rw [hden, Real.exp_neg]
  field_simp [h1, Real.exp_ne_zero]

/-- Algebraic simplification `(1 + W(z)) / (z + exp(W(z))) = exp(-W(z))` on `(-e⁻¹, ∞)`. -/
theorem one_add_lambertW_div_add_exp {z : ℝ} (hz : -Real.exp (-1) < z) :
    (1 + Real.lambertW z) / (z + Real.exp (Real.lambertW z)) = Real.exp (-Real.lambertW z) := by
  have h1 : 1 + Real.lambertW z ≠ 0 := by linarith [Real.lambertW_neg_one_lt hz]
  have hmul : Real.lambertW z * Real.exp (Real.lambertW z) = z := Real.lambertW_mul_exp hz.le
  have hden : z + Real.exp (Real.lambertW z) =
      (1 + Real.lambertW z) * Real.exp (Real.lambertW z) := by
    linarith
  rw [hden, Real.exp_neg]
  field_simp [h1, Real.exp_ne_zero]

/-- Supremum identity `sup_{z ≥ -e⁻¹} exp(-W(z)) = e`. -/
theorem sSup_exp_neg_lambertW :
    sSup ((fun z ↦ Real.exp (-Real.lambertW z)) '' Ici (-Real.exp (-1))) = Real.exp 1 := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨-Real.exp (-1), self_mem_Ici, ?_⟩
    simp
  · rintro _ ⟨z, hz, rfl⟩
    exact Real.exp_le_exp.mpr (by linarith [Real.lambertW_ge_neg_one hz])

/-- For all `τ, λ, y : ℝ`, `0 < superLossSigma τ lam y`. -/
lemma superLossSigma_pos (τ lam y : ℝ) : 0 < superLossSigma τ lam y :=
  Real.exp_pos _

/-- For all `τ, λ, y : ℝ`, `superLossSigma τ lam y ≤ e`. -/
lemma superLossSigma_le_exp_one (τ lam y : ℝ) : superLossSigma τ lam y ≤ Real.exp 1 := by
  rw [superLossSigma]
  exact Real.exp_le_exp.mpr
    (by linarith [Real.lambertW_ge_neg_one (le_max_left (-Real.exp (-1)) ((y - τ) / (2 * lam)))])

/-- For `λ > 0`, `y ↦ superLossSigma τ lam y` is antitone on `ℝ`. -/
lemma antitone_superLossSigma {τ lam : ℝ} (hlam : 0 < lam) :
    Antitone (superLossSigma τ lam) := by
  intro y₁ y₂ hy
  rw [superLossSigma, superLossSigma]
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  refine Real.lambertW_monoOn (le_max_left _ _) (le_max_left _ _) ?_
  exact max_le_max_left (-Real.exp (-1))
    (div_le_div_of_nonneg_right (sub_le_sub_right hy τ) (by positivity))

lemma continuous_superLossSigma (τ lam : ℝ) : Continuous (superLossSigma τ lam) := by
  have harg : Continuous fun y : ℝ ↦ max (-Real.exp (-1)) ((y - τ) / (2 * lam)) :=
    continuous_const.max ((continuous_id.sub continuous_const).div_const (2 * lam))
  have hW : Continuous fun y : ℝ ↦ Real.lambertW (max (-Real.exp (-1)) ((y - τ) / (2 * lam))) :=
    Real.continuousOn_lambertW.comp_continuous harg fun _ ↦ le_max_left _ _
  exact Real.continuous_exp.comp hW.neg

lemma continuous_superLossTransform (τ lam : ℝ) : Continuous (superLossTransform τ lam) := by
  have hσ := continuous_superLossSigma τ lam
  have hlog : Continuous fun y : ℝ ↦ Real.log (superLossSigma τ lam y) :=
    hσ.log fun y ↦ (superLossSigma_pos τ lam y).ne'
  exact ((continuous_id.sub continuous_const).mul hσ).add
    (continuous_const.mul (hlog.pow 2))

/-- First-order stationarity of `superLossSigma`: when `(y - τ) / (2 λ) ≥ -e⁻¹` and `λ > 0`,
`σ ↦ superLossObj y τ lam σ` has zero derivative at `σ = superLossSigma τ lam y`. -/
theorem hasDerivAt_superLossObj_superLossSigma {y τ lam : ℝ} (hlam : 0 < lam)
    (hz : -Real.exp (-1) ≤ (y - τ) / (2 * lam)) :
    HasDerivAt (superLossObj y τ lam) 0 (superLossSigma τ lam y) := by
  set z : ℝ := (y - τ) / (2 * lam)
  set w : ℝ := Real.lambertW z
  have hσ_eq : superLossSigma τ lam y = Real.exp (-w) := by
    simp [superLossSigma, z, w, max_eq_right hz]
  set σ : ℝ := superLossSigma τ lam y
  have hσ_pos : 0 < σ := superLossSigma_pos τ lam y
  have hdlog : HasDerivAt (fun s : ℝ ↦ (Real.log s) ^ 2) (2 * Real.log σ * σ⁻¹) σ :=
    ((hasDerivAt_pow 2 (Real.log σ)).comp σ (Real.hasDerivAt_log hσ_pos.ne')).congr_deriv (by ring)
  have hd : HasDerivAt (superLossObj y τ lam)
      ((y - τ) * 1 + lam * (2 * Real.log σ * σ⁻¹)) σ :=
    ((hasDerivAt_id σ).const_mul (y - τ)).add (hdlog.const_mul lam)
  refine hd.congr_deriv ?_
  have hlogσ : Real.log σ = -w := by rw [hσ_eq, Real.log_exp]
  have hmul : w * Real.exp w = z := Real.lambertW_mul_exp hz
  have hyτ : y - τ = 2 * lam * (w * Real.exp w) := by
    rw [hmul]
    dsimp [z]
    field_simp [hlam.ne']
  rw [hlogσ, hσ_eq, Real.exp_neg, inv_inv, hyτ]
  ring

private lemma superLossObj_sub_superLossTransform_ge {y τ lam σ : ℝ} (hlam : 0 < lam)
    (hy : τ ≤ y) (hσ : 0 < σ) :
    lam * (Real.log σ + Real.lambertW ((y - τ) / (2 * lam))) ^ 2 ≤
      superLossObj y τ lam σ - superLossTransform τ lam y := by
  set z : ℝ := (y - τ) / (2 * lam)
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hy) (by positivity)
  have hz : -Real.exp (-1) ≤ z := (neg_nonpos.mpr (Real.exp_pos (-1)).le).trans hz0
  set w : ℝ := Real.lambertW z
  have hw0 : 0 ≤ w := Real.lambertW_nonneg hz0
  have hσ_eq : superLossSigma τ lam y = Real.exp (-w) := by
    simp [superLossSigma, z, w, max_eq_right hz]
  have hmul : w * Real.exp w = z := Real.lambertW_mul_exp hz
  have hyτ : y - τ = 2 * lam * (w * Real.exp w) := by
    rw [hmul]
    dsimp [z]
    field_simp [hlam.ne']
  set t : ℝ := Real.log σ
  have hexpt : Real.exp t = σ := Real.exp_log hσ
  have hexp_bound : w + t ≤ Real.exp (w + t) - 1 := by
    linarith [Real.add_one_le_exp (w + t)]
  have hprod_le : 2 * lam * w * (w + t) ≤ 2 * lam * w * (Real.exp (w + t) - 1) :=
    mul_le_mul_of_nonneg_left hexp_bound (by positivity)
  have hexp_ident : (y - τ) * (σ - Real.exp (-w)) = 2 * lam * w * (Real.exp (w + t) - 1) := by
    rw [← hexpt, hyτ, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rw [superLossTransform, superLossObj, superLossObj, hσ_eq, Real.log_exp]
  have hrew : ((y - τ) * σ + lam * t ^ 2) - ((y - τ) * Real.exp (-w) + lam * (-w) ^ 2) =
      (y - τ) * (σ - Real.exp (-w)) + lam * (t ^ 2 - w ^ 2) := by ring
  rw [hrew, hexp_ident]
  linarith [show 2 * lam * w * (w + t) + lam * (t ^ 2 - w ^ 2) = lam * (t + w) ^ 2 by ring]

/-- Global optimality on `(0, ∞)` when `y ≥ τ` and `λ > 0`: `superLossSigma τ lam y` minimizes
`σ ↦ superLossObj y τ lam σ` over all `σ > 0`. -/
theorem superLossTransform_le_superLossObj {y τ lam σ : ℝ} (hlam : 0 < lam) (hy : τ ≤ y)
    (hσ : 0 < σ) :
    superLossTransform τ lam y ≤ superLossObj y τ lam σ := by
  have hdiff := superLossObj_sub_superLossTransform_ge hlam hy hσ
  have hsq : 0 ≤ lam * (Real.log σ + Real.lambertW ((y - τ) / (2 * lam))) ^ 2 :=
    mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- Strict global optimality on `(0, ∞)` when `y ≥ τ` and `λ > 0`: for every `σ > 0` distinct
from `superLossSigma τ lam y`, `superLossTransform τ lam y < superLossObj y τ lam σ`. -/
theorem superLossTransform_lt_superLossObj {y τ lam σ : ℝ} (hlam : 0 < lam) (hy : τ ≤ y)
    (hσ : 0 < σ) (hne : σ ≠ superLossSigma τ lam y) :
    superLossTransform τ lam y < superLossObj y τ lam σ := by
  have hdiff := superLossObj_sub_superLossTransform_ge hlam hy hσ
  set z : ℝ := (y - τ) / (2 * lam)
  have hz : -Real.exp (-1) ≤ z :=
    (neg_nonpos.mpr (Real.exp_pos (-1)).le).trans (div_nonneg (sub_nonneg.mpr hy) (by positivity))
  have htne : Real.log σ + Real.lambertW z ≠ 0 := by
    intro htw
    apply hne
    rw [superLossSigma, max_eq_right hz, ← Real.exp_log hσ]
    congr 1
    linarith
  have hsq : 0 < lam * (Real.log σ + Real.lambertW z) ^ 2 := mul_pos hlam (sq_pos_of_ne_zero htne)
  linarith

private lemma superLossTransform_of_le {τ lam y : ℝ}
    (hz : (y - τ) / (2 * lam) ≤ -Real.exp (-1)) :
    superLossTransform τ lam y = (y - τ) * Real.exp 1 + lam := by
  have hσ : superLossSigma τ lam y = Real.exp 1 := by
    simp [superLossSigma, max_eq_left hz]
  rw [superLossTransform, superLossObj, hσ, Real.log_exp]
  ring

private lemma superLossTransform_of_ge {τ lam y : ℝ} (hlam : 0 < lam)
    (hz : -Real.exp (-1) ≤ (y - τ) / (2 * lam)) :
    superLossTransform τ lam y =
      lam * (2 * Real.lambertW ((y - τ) / (2 * lam)) +
        (Real.lambertW ((y - τ) / (2 * lam))) ^ 2) := by
  set z : ℝ := (y - τ) / (2 * lam)
  set w : ℝ := Real.lambertW z
  have hσ : superLossSigma τ lam y = Real.exp (-w) := by
    simp [superLossSigma, z, w, max_eq_right hz]
  have hmul : w * Real.exp w = z := Real.lambertW_mul_exp hz
  have hyτ : y - τ = 2 * lam * (w * Real.exp w) := by
    rw [hmul]
    dsimp [z]
    field_simp [hlam.ne']
  rw [superLossTransform, superLossObj, hσ, Real.log_exp, hyτ, Real.exp_neg]
  field_simp [Real.exp_ne_zero]

/-- Exact derivative of the Super Loss transform: for `λ > 0` and every `y : ℝ`,
`d/dy L*_λ(y) = σ*(y)`. -/
theorem hasDerivAt_superLossTransform {τ lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (superLossTransform τ lam) (superLossSigma τ lam y) y := by
  let y₀ : ℝ := τ - 2 * lam * Real.exp (-1)
  have hjoin : ∀ x ≠ y₀, HasDerivAt (superLossTransform τ lam) (superLossSigma τ lam x) x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hz_lt : (x - τ) / (2 * lam) < -Real.exp (-1) := by
        rw [div_lt_iff₀ (by positivity)]
        dsimp [y₀] at hlt
        linarith
      have hσx : superLossSigma τ lam x = Real.exp 1 := by
        simp [superLossSigma, max_eq_left hz_lt.le]
      have hd_aff : HasDerivAt (fun t : ℝ ↦ (t - τ) * Real.exp 1 + lam) (Real.exp 1) x := by
        have := (((hasDerivAt_id x).sub (hasDerivAt_const x τ)).mul_const (Real.exp 1)).add
          (hasDerivAt_const x lam)
        exact this.congr_deriv (by ring)
      rw [hσx]
      refine hd_aff.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with t ht
      have hzt : (t - τ) / (2 * lam) ≤ -Real.exp (-1) := by
        rw [div_le_iff₀ (by positivity)]
        dsimp [y₀] at ht
        linarith [mem_Iio.mp ht]
      exact superLossTransform_of_le hzt
    · have hz_gt : -Real.exp (-1) < (x - τ) / (2 * lam) := by
        rw [lt_div_iff₀ (by positivity)]
        dsimp [y₀] at hgt
        linarith
      set z : ℝ := (x - τ) / (2 * lam)
      set w : ℝ := Real.lambertW z
      have hσx : superLossSigma τ lam x = Real.exp (-w) := by
        simp [superLossSigma, z, w, max_eq_right hz_gt.le]
      have hdz : HasDerivAt (fun t : ℝ ↦ (t - τ) / (2 * lam)) (1 / (2 * lam)) x := by
        have := ((hasDerivAt_id x).sub (hasDerivAt_const x τ)).div_const (2 * lam)
        exact this.congr_deriv (by ring)
      have hdw : HasDerivAt (fun t : ℝ ↦ Real.lambertW ((t - τ) / (2 * lam)))
          (Real.exp (-w) / (1 + w) * (1 / (2 * lam))) x :=
        (Real.hasDerivAt_lambertW hz_gt).comp x hdz
      have hdpoly : HasDerivAt (fun u : ℝ ↦ lam * (2 * u + u ^ 2)) (2 * lam * (1 + w)) w := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u + u ^ 2) (2 * 1 + 2 * w ^ (2 - 1)) w :=
          ((hasDerivAt_id w).const_mul 2).add (hasDerivAt_pow 2 w)
        exact (h1.const_mul lam).congr_deriv (by ring)
      have hd_rhs : HasDerivAt
          (fun t : ℝ ↦ lam * (2 * Real.lambertW ((t - τ) / (2 * lam)) +
            (Real.lambertW ((t - τ) / (2 * lam))) ^ 2))
          (Real.exp (-w)) x := by
        have h1w : 1 + w ≠ 0 := by linarith [Real.lambertW_neg_one_lt hz_gt]
        refine (hdpoly.comp x hdw).congr_deriv ?_
        field_simp [hlam.ne', h1w]
      rw [hσx]
      refine hd_rhs.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      have hzt : -Real.exp (-1) ≤ (t - τ) / (2 * lam) := by
        rw [le_div_iff₀ (by positivity)]
        dsimp [y₀] at ht
        linarith [mem_Ioi.mp ht]
      exact superLossTransform_of_ge hlam hzt
  exact hasDerivAt_of_hasDerivAt_of_ne' hjoin
    (continuous_superLossTransform τ lam).continuousAt
    (continuous_superLossSigma τ lam).continuousAt y

/-- Chain-rule derivative of a Super Loss partial loss: if `HasDerivAt f d u` and `λ > 0`, then
`x ↦ superLossTransform τ lam (f x)` has derivative `d * superLossSigma τ lam (f u)` at `u`. -/
theorem hasDerivAt_superLossTransform_comp {f : ℝ → ℝ} {d u τ lam : ℝ} (hlam : 0 < lam)
    (hf : HasDerivAt f d u) :
    HasDerivAt (fun x ↦ superLossTransform τ lam (f x))
      (d * superLossSigma τ lam (f u)) u := by
  have h := (hasDerivAt_superLossTransform (τ := τ) hlam (f u)).comp u hf
  exact h.congr_deriv (mul_comm _ _)

/-- For `λ > 0`, `superLossTransform τ lam` is strictly increasing on `ℝ`. -/
theorem strictMono_superLossTransform {τ lam : ℝ} (hlam : 0 < lam) :
    StrictMono (superLossTransform τ lam) := by
  refine strictMono_of_deriv_pos fun y ↦ ?_
  rw [(hasDerivAt_superLossTransform hlam y).deriv]
  exact superLossSigma_pos τ lam y

private lemma superLoss_pointwiseRisk_eq_of_finite {ℓ : CPELoss} {τ lam x v : ℝ}
    (hx_pos_bot : ℓ.lossPos x ≠ ⊥) (hx_pos_top : ℓ.lossPos x ≠ ⊤)
    (hx_neg_bot : ℓ.lossNeg x ≠ ⊥) (hx_neg_top : ℓ.lossNeg x ≠ ⊤) :
    (superLoss ℓ τ lam).pointwiseRisk x v =
      ((v * superLossTransform τ lam (ℓ.lossPos x).toReal +
        (1 - v) * superLossTransform τ lam (ℓ.lossNeg x).toReal : ℝ) : EReal) := by
  have hpos : ℓ.lossPos x = ((ℓ.lossPos x).toReal : EReal) :=
    (EReal.coe_toReal hx_pos_top hx_pos_bot).symm
  have hneg : ℓ.lossNeg x = ((ℓ.lossNeg x).toReal : EReal) :=
    (EReal.coe_toReal hx_neg_top hx_neg_bot).symm
  rw [CPELoss.pointwiseRisk_def, superLoss_lossPos, superLoss_lossNeg]
  conv_lhs => rw [hpos, hneg]
  simp [EReal.coe_add, EReal.coe_mul]

/-- Interior first-order optimality equation for the Super Loss at `u ∈ (0, 1)`. -/
theorem superLoss_fermat_eq {ℓ : CPELoss} {τ lam u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hlam : 0 < lam)
    (hfin : ∀ x ∈ Ioo (0 : ℝ) 1,
      ℓ.lossPos x ≠ ⊥ ∧ ℓ.lossPos x ≠ ⊤ ∧ ℓ.lossNeg x ≠ ⊥ ∧ ℓ.lossNeg x ≠ ⊤)
    (hd₁ : DifferentiableAt ℝ (fun x ↦ (ℓ.lossPos x).toReal) u)
    (hd₂ : DifferentiableAt ℝ (fun x ↦ (ℓ.lossNeg x).toReal) u)
    (hmem : u ∈ (superLoss ℓ τ lam).bayesTiltedEstimate v) :
    v * (deriv (fun x ↦ (ℓ.lossPos x).toReal) u *
        superLossSigma τ lam (ℓ.lossPos u).toReal) +
      (1 - v) * (deriv (fun x ↦ (ℓ.lossNeg x).toReal) u *
        superLossSigma τ lam (ℓ.lossNeg u).toReal) = 0 := by
  have hmem_eq :
      (superLoss ℓ τ lam).pointwiseRisk u v = (superLoss ℓ τ lam).bayesRiskEReal v :=
    ((CPELoss.mem_bayesTiltedEstimate_iff _ _ _).mp hmem).2
  let ℓ₁ : ℝ → ℝ := fun x ↦ (ℓ.lossPos x).toReal
  let ℓ₂ : ℝ → ℝ := fun x ↦ (ℓ.lossNeg x).toReal
  let R : ℝ → ℝ := fun x ↦
    v * superLossTransform τ lam (ℓ₁ x) + (1 - v) * superLossTransform τ lam (ℓ₂ x)
  have hdR : HasDerivAt R
      (v * (deriv ℓ₁ u * superLossSigma τ lam (ℓ₁ u)) +
        (1 - v) * (deriv ℓ₂ u * superLossSigma τ lam (ℓ₂ u))) u :=
    ((hasDerivAt_superLossTransform_comp hlam hd₁.hasDerivAt).const_mul v).add
      ((hasDerivAt_superLossTransform_comp hlam hd₂.hasDerivAt).const_mul (1 - v))
  have hufin := hfin u hu
  have hloc : IsLocalMin R u := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hxfin := hfin x hx
    have hle : (superLoss ℓ τ lam).pointwiseRisk u v ≤
        (superLoss ℓ τ lam).pointwiseRisk x v := by
      rw [hmem_eq, CPELoss.bayesRiskEReal_def]
      exact biInf_le _ hxIcc
    rw [superLoss_pointwiseRisk_eq_of_finite hufin.1 hufin.2.1 hufin.2.2.1 hufin.2.2.2,
      superLoss_pointwiseRisk_eq_of_finite hxfin.1 hxfin.2.1 hxfin.2.2.1 hxfin.2.2.2,
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hzero : deriv R u = 0 := hloc.deriv_eq_zero
  rwa [hdR.deriv] at hzero

private lemma deriv_nonneg_of_monotoneOn_Ioo {f : ℝ → ℝ} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hmono : MonotoneOn f (Ioo 0 1)) (hd : DifferentiableAt ℝ f c) :
    0 ≤ deriv f c := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (slope f c) (𝓝[≠] c) (𝓝 (deriv f c)) := hd.hasDerivAt.tendsto_slope
  have hev : ∀ᶠ x in 𝓝[>] c, slope f c x < 0 :=
    (hlim.mono_left (nhdsWithin_mono c fun _ hx ↦ ne_of_gt hx)).eventually (gt_mem_nhds hlt)
  have hmem : Ioo c 1 ∈ 𝓝[>] c := Ioo_mem_nhdsGT hc.2
  obtain ⟨x, hslope, hcx, hx1⟩ := (hev.and hmem).exists
  have hle : f c ≤ f x := hmono hc ⟨hc.1.trans hcx, hx1⟩ hcx.le
  have hnonneg : 0 ≤ slope f c x := by
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hcx).le
  linarith

private lemma exists_mem_Ioo_mul_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ v ∈ Ioo (0 : ℝ) 1, v * a < (1 - v) * b := by
  have hden : 0 < a + 2 * b := by linarith
  refine ⟨b / (a + 2 * b), ⟨div_pos hb hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  have hsub : 1 - b / (a + 2 * b) = (a + b) / (a + 2 * b) := by
    field_simp [hden.ne']
    ring
  rw [hsub, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hden]
  nlinarith

/-- Interior twist-improperness of the Super Loss under interior differentiability: even when
clean and twisted posteriors are restricted to `(0, 1)`, no parameter pair `(τ, λ)` (`λ > 0`) can
realize all interior Bayes tilted estimates for any extended-real CPE loss `ℓ` with strictly
decreasing `ℓ₁`, strictly increasing `ℓ₋₁`, and interior differentiability **(D)**. -/
theorem not_interiorTwistProper_superLoss {ℓ : CPELoss}
    (h₁ : StrictAntiOn ℓ.lossPos (Icc 0 1)) (h₂ : StrictMonoOn ℓ.lossNeg (Icc 0 1))
    (hD : ℓ.IsDifferentiableOnOpen) :
    ¬ ∀ ηc ∈ Ioo (0 : ℝ) 1, ∀ ηt ∈ Ioo (0 : ℝ) 1,
      ∃ p : ℝ × {lam : ℝ // 0 < lam},
        ηc ∈ (superLoss ℓ p.1 p.2.1).bayesTiltedEstimate ηt := by
  intro hint
  rw [CPELoss.isDifferentiableOnOpen_iff] at hD
  let ℓ₁ : ℝ → ℝ := fun x ↦ (ℓ.lossPos x).toReal
  let ℓ₂ : ℝ → ℝ := fun x ↦ (ℓ.lossNeg x).toReal
  have hfin : ∀ x ∈ Ioo (0 : ℝ) 1,
      ℓ.lossPos x ≠ ⊥ ∧ ℓ.lossPos x ≠ ⊤ ∧ ℓ.lossNeg x ≠ ⊥ ∧ ℓ.lossNeg x ≠ ⊤ := hD.1
  have hd₁ : DifferentiableOn ℝ ℓ₁ (Ioo 0 1) := hD.2.1
  have hd₂ : DifferentiableOn ℝ ℓ₂ (Ioo 0 1) := hD.2.2
  have h₁_real : StrictAntiOn ℓ₁ (Ioo 0 1) := by
    intro a ha b hb hab
    have hlt : ℓ.lossPos b < ℓ.lossPos a :=
      h₁ (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab
    have ha_f := hfin a ha
    have hb_f := hfin b hb
    rw [← EReal.coe_toReal hb_f.2.1 hb_f.1, ← EReal.coe_toReal ha_f.2.1 ha_f.1,
      EReal.coe_lt_coe_iff] at hlt
    exact hlt
  have h₂_real : StrictMonoOn ℓ₂ (Ioo 0 1) := by
    intro a ha b hb hab
    have hlt : ℓ.lossNeg a < ℓ.lossNeg b :=
      h₂ (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab
    have ha_f := hfin a ha
    have hb_f := hfin b hb
    rw [← EReal.coe_toReal ha_f.2.2.2 ha_f.2.2.1, ← EReal.coe_toReal hb_f.2.2.2 hb_f.2.2.1,
      EReal.coe_lt_coe_iff] at hlt
    exact hlt
  have hsubIcc : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo 0 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont₁ : ContinuousOn ℓ₁ (Icc (1 / 4) (3 / 4)) := (hd₁.mono hsubIcc).continuousOn
  have hdiff₁ : DifferentiableOn ℝ ℓ₁ (Ioo (1 / 4) (3 / 4)) :=
    hd₁.mono (Ioo_subset_Icc_self.trans hsubIcc)
  obtain ⟨c, hcsub, hc_eq⟩ := exists_deriv_eq_slope ℓ₁ (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    hcont₁ hdiff₁
  have hc : c ∈ Ioo (0 : ℝ) 1 := hsubIcc (Ioo_subset_Icc_self hcsub)
  have hd1c_neg : deriv ℓ₁ c < 0 := by
    rw [hc_eq]
    have hlt : ℓ₁ (3 / 4) < ℓ₁ (1 / 4) :=
      h₁_real ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (by norm_num)
  have hd1At : DifferentiableAt ℝ ℓ₁ c := hd₁.differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hd2At : DifferentiableAt ℝ ℓ₂ c := hd₂.differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hd2c_nonneg : 0 ≤ deriv ℓ₂ c :=
    deriv_nonneg_of_monotoneOn_Ioo hc h₂_real.monotoneOn hd2At
  rcases eq_or_lt_of_le hd2c_nonneg with hd2_zero | hd2_pos
  · obtain ⟨⟨τ, lam, hlam⟩, hmem⟩ := hint c hc (1 / 2) ⟨by norm_num, by norm_num⟩
    have hf := superLoss_fermat_eq hc hlam hfin hd1At hd2At hmem
    rw [← hd2_zero] at hf
    have hσ1 : 0 < superLossSigma τ lam (ℓ₁ c) := superLossSigma_pos τ lam (ℓ₁ c)
    nlinarith
  · rcases le_or_gt (ℓ₂ c) (ℓ₁ c) with hle | hgt
    · obtain ⟨ηt, hηt, hlt⟩ := exists_mem_Ioo_mul_lt (neg_pos.mpr hd1c_neg) hd2_pos
      obtain ⟨⟨τ, lam, hlam⟩, hmem⟩ := hint c hc ηt hηt
      have hf := superLoss_fermat_eq hc hlam hfin hd1At hd2At hmem
      have hσ_le : superLossSigma τ lam (ℓ₁ c) ≤ superLossSigma τ lam (ℓ₂ c) :=
        antitone_superLossSigma hlam hle
      have hσ2_pos : 0 < superLossSigma τ lam (ℓ₂ c) := superLossSigma_pos τ lam (ℓ₂ c)
      have hmul_le :
          (1 - ηt) * deriv ℓ₂ c * superLossSigma τ lam (ℓ₂ c) ≤
            ηt * (-deriv ℓ₁ c) * superLossSigma τ lam (ℓ₂ c) := by
        have h1 : (1 - ηt) * deriv ℓ₂ c * superLossSigma τ lam (ℓ₂ c) =
            ηt * (-deriv ℓ₁ c) * superLossSigma τ lam (ℓ₁ c) := by linarith
        rw [h1]
        exact mul_le_mul_of_nonneg_left hσ_le (mul_nonneg hηt.1.le (neg_nonneg.mpr hd1c_neg.le))
      have hcancel : (1 - ηt) * deriv ℓ₂ c ≤ ηt * (-deriv ℓ₁ c) :=
        le_of_mul_le_mul_right hmul_le hσ2_pos
      linarith
    · obtain ⟨w, hw, hlt⟩ := exists_mem_Ioo_mul_lt hd2_pos (neg_pos.mpr hd1c_neg)
      set ηt : ℝ := 1 - w
      have hηt : ηt ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hw.2, sub_lt_self 1 hw.1⟩
      obtain ⟨⟨τ, lam, hlam⟩, hmem⟩ := hint c hc ηt hηt
      have hf := superLoss_fermat_eq hc hlam hfin hd1At hd2At hmem
      have hσ_le : superLossSigma τ lam (ℓ₂ c) ≤ superLossSigma τ lam (ℓ₁ c) :=
        antitone_superLossSigma hlam hgt.le
      have hσ1_pos : 0 < superLossSigma τ lam (ℓ₁ c) := superLossSigma_pos τ lam (ℓ₁ c)
      have hmul_le :
          ηt * (-deriv ℓ₁ c) * superLossSigma τ lam (ℓ₁ c) ≤
            (1 - ηt) * deriv ℓ₂ c * superLossSigma τ lam (ℓ₁ c) := by
        have h1 : ηt * (-deriv ℓ₁ c) * superLossSigma τ lam (ℓ₁ c) =
            (1 - ηt) * deriv ℓ₂ c * superLossSigma τ lam (ℓ₂ c) := by linarith
        rw [h1]
        exact mul_le_mul_of_nonneg_left hσ_le
          (mul_nonneg (sub_nonneg.mpr hηt.2.le) hd2_pos.le)
      have hcancel : ηt * (-deriv ℓ₁ c) ≤ (1 - ηt) * deriv ℓ₂ c :=
        le_of_mul_le_mul_right hmul_le hσ1_pos
      have hsub : 1 - ηt = w := by dsimp [ηt]; ring
      rw [hsub] at hcancel
      linarith

private lemma superLossTransform_sub_eq_exists_sigma {τ lam a b : ℝ} (hlam : 0 < lam)
    (hab : a < b) :
    ∃ ξ ∈ Ioo a b,
      superLossTransform τ lam b - superLossTransform τ lam a =
        superLossSigma τ lam ξ * (b - a) := by
  have hcont : ContinuousOn (superLossTransform τ lam) (Icc a b) :=
    (continuous_superLossTransform τ lam).continuousOn
  have hdiff : DifferentiableOn ℝ (superLossTransform τ lam) (Ioo a b) :=
    fun y _ ↦ (hasDerivAt_superLossTransform hlam y).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (superLossTransform τ lam) hab hcont hdiff
  rw [(hasDerivAt_superLossTransform hlam ξ).deriv, eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
  exact ⟨ξ, hξ, hslope.symm⟩

/-- Twist-improperness of the Super Loss (`main.tex:1116–1118`, Lemma 13): for any extended-real
CPE loss `ℓ` finite on `(0, 1)` (`main.tex:285`, allowing `+∞` boundary divergences as in log loss
and Matusita loss) with `ℓ.lossPos` strictly decreasing on `[0, 1]` and `ℓ.lossNeg` strictly
increasing on `[0, 1]`, the Super Loss family `{(τ, λ) ↦ superLoss ℓ τ λ}_{τ ∈ ℝ, λ > 0}` is not
twist-proper. -/
theorem not_isTwistProper_superLoss {ℓ : CPELoss}
    (h₁ : StrictAntiOn ℓ.lossPos (Icc 0 1)) (h₂ : StrictMonoOn ℓ.lossNeg (Icc 0 1))
    (hfin : ∀ u ∈ Ioo (0 : ℝ) 1,
      ℓ.lossPos u ≠ ⊥ ∧ ℓ.lossPos u ≠ ⊤ ∧ ℓ.lossNeg u ≠ ⊥ ∧ ℓ.lossNeg u ≠ ⊤) :
    ¬ IsTwistProper (fun p : ℝ × {lam : ℝ // 0 < lam} ↦ superLoss ℓ p.1 p.2.1) := by
  rw [isTwistProper_iff]
  intro htp
  let ℓ₁ : ℝ → ℝ := fun u ↦ (ℓ.lossPos u).toReal
  let ℓ₂ : ℝ → ℝ := fun u ↦ (ℓ.lossNeg u).toReal
  have h14_oo : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12_oo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h34_oo : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h14 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h14_oo
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h12_oo
  have h34 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h34_oo
  have hf14 := hfin (1 / 4) h14_oo
  have hf12 := hfin (1 / 2) h12_oo
  have hf34 := hfin (3 / 4) h34_oo
  have h₁_14_12 : ℓ₁ (1 / 2) < ℓ₁ (1 / 4) := by
    have hlt : ℓ.lossPos (1 / 2) < ℓ.lossPos (1 / 4) := h₁ h14 h12 (by norm_num)
    rwa [← EReal.coe_toReal hf12.2.1 hf12.1, ← EReal.coe_toReal hf14.2.1 hf14.1,
      EReal.coe_lt_coe_iff] at hlt
  have h₁_12_34 : ℓ₁ (3 / 4) < ℓ₁ (1 / 2) := by
    have hlt : ℓ.lossPos (3 / 4) < ℓ.lossPos (1 / 2) := h₁ h12 h34 (by norm_num)
    rwa [← EReal.coe_toReal hf34.2.1 hf34.1, ← EReal.coe_toReal hf12.2.1 hf12.1,
      EReal.coe_lt_coe_iff] at hlt
  have h₂_14_12 : ℓ₂ (1 / 4) < ℓ₂ (1 / 2) := by
    have hlt : ℓ.lossNeg (1 / 4) < ℓ.lossNeg (1 / 2) := h₂ h14 h12 (by norm_num)
    rwa [← EReal.coe_toReal hf14.2.2.2 hf14.2.2.1, ← EReal.coe_toReal hf12.2.2.2 hf12.2.2.1,
      EReal.coe_lt_coe_iff] at hlt
  have h₂_12_34 : ℓ₂ (1 / 2) < ℓ₂ (3 / 4) := by
    have hlt : ℓ.lossNeg (1 / 2) < ℓ.lossNeg (3 / 4) := h₂ h12 h34 (by norm_num)
    rwa [← EReal.coe_toReal hf12.2.2.2 hf12.2.2.1, ← EReal.coe_toReal hf34.2.2.2 hf34.2.2.1,
      EReal.coe_lt_coe_iff] at hlt
  rcases le_or_gt (ℓ₂ (1 / 2)) (ℓ₁ (1 / 2)) with hle | hgt
  · have hd₁ : 0 < ℓ₁ (1 / 4) - ℓ₁ (1 / 2) := sub_pos.mpr h₁_14_12
    have hd₂ : 0 < ℓ₂ (1 / 2) - ℓ₂ (1 / 4) := sub_pos.mpr h₂_14_12
    obtain ⟨ηt, hηtIoo, hlt⟩ := exists_mem_Ioo_mul_lt hd₁ hd₂
    obtain ⟨⟨τ, lam, hlam⟩, hmem⟩ := htp (1 / 2) h12 ηt (Ioo_subset_Icc_self hηtIoo)
    have hmem_eq :
        (superLoss ℓ τ lam).pointwiseRisk (1 / 2) ηt =
          (superLoss ℓ τ lam).bayesRiskEReal ηt :=
      ((CPELoss.mem_bayesTiltedEstimate_iff _ _ _).mp hmem).2
    obtain ⟨ξ₁, hξ₁, hdiff₁⟩ := superLossTransform_sub_eq_exists_sigma hlam h₁_14_12
    obtain ⟨ξ₂, hξ₂, hdiff₂⟩ := superLossTransform_sub_eq_exists_sigma hlam h₂_14_12
    have hξ_le : ξ₂ ≤ ξ₁ := by linarith [hξ₁.1, hξ₂.2]
    have hσ_le : superLossSigma τ lam ξ₁ ≤ superLossSigma τ lam ξ₂ :=
      antitone_superLossSigma hlam hξ_le
    have hmin_real : ηt * superLossTransform τ lam (ℓ₁ (1 / 2)) +
          (1 - ηt) * superLossTransform τ lam (ℓ₂ (1 / 2)) ≤
        ηt * superLossTransform τ lam (ℓ₁ (1 / 4)) +
          (1 - ηt) * superLossTransform τ lam (ℓ₂ (1 / 4)) := by
      have hmin : (superLoss ℓ τ lam).pointwiseRisk (1 / 2) ηt ≤
          (superLoss ℓ τ lam).pointwiseRisk (1 / 4) ηt := by
        rw [hmem_eq, CPELoss.bayesRiskEReal_def]
        exact biInf_le _ h14
      rw [superLoss_pointwiseRisk_eq_of_finite hf12.1 hf12.2.1 hf12.2.2.1 hf12.2.2.2,
        superLoss_pointwiseRisk_eq_of_finite hf14.1 hf14.2.1 hf14.2.2.1 hf14.2.2.2,
        EReal.coe_le_coe_iff] at hmin
      exact hmin
    have hineq : (1 - ηt) * (superLossTransform τ lam (ℓ₂ (1 / 2)) -
          superLossTransform τ lam (ℓ₂ (1 / 4))) ≤
        ηt * (superLossTransform τ lam (ℓ₁ (1 / 4)) -
          superLossTransform τ lam (ℓ₁ (1 / 2))) := by linarith
    rw [hdiff₁, hdiff₂] at hineq
    have hσ₂_pos : 0 < superLossSigma τ lam ξ₂ := superLossSigma_pos τ lam ξ₂
    have hstep : (1 - ηt) * (ℓ₂ (1 / 2) - ℓ₂ (1 / 4)) * superLossSigma τ lam ξ₂ ≤
        ηt * (ℓ₁ (1 / 4) - ℓ₁ (1 / 2)) * superLossSigma τ lam ξ₂ := by
      calc (1 - ηt) * (ℓ₂ (1 / 2) - ℓ₂ (1 / 4)) * superLossSigma τ lam ξ₂
          = (1 - ηt) * (superLossSigma τ lam ξ₂ * (ℓ₂ (1 / 2) - ℓ₂ (1 / 4))) := by ring
        _ ≤ ηt * (superLossSigma τ lam ξ₁ * (ℓ₁ (1 / 4) - ℓ₁ (1 / 2))) := hineq
        _ ≤ ηt * (superLossSigma τ lam ξ₂ * (ℓ₁ (1 / 4) - ℓ₁ (1 / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ_le hd₁.le) hηtIoo.1.le
        _ = ηt * (ℓ₁ (1 / 4) - ℓ₁ (1 / 2)) * superLossSigma τ lam ξ₂ := by ring
    have hcancel := le_of_mul_le_mul_right hstep hσ₂_pos
    exact hlt.not_ge hcancel
  · have hd₁ : 0 < ℓ₁ (1 / 2) - ℓ₁ (3 / 4) := sub_pos.mpr h₁_12_34
    have hd₂ : 0 < ℓ₂ (3 / 4) - ℓ₂ (1 / 2) := sub_pos.mpr h₂_12_34
    obtain ⟨w, hwIoo, hlt⟩ := exists_mem_Ioo_mul_lt hd₂ hd₁
    set ηt : ℝ := 1 - w
    have hηtIoo : ηt ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hwIoo.2, sub_lt_self 1 hwIoo.1⟩
    obtain ⟨⟨τ, lam, hlam⟩, hmem⟩ := htp (1 / 2) h12 ηt (Ioo_subset_Icc_self hηtIoo)
    have hmem_eq :
        (superLoss ℓ τ lam).pointwiseRisk (1 / 2) ηt =
          (superLoss ℓ τ lam).bayesRiskEReal ηt :=
      ((CPELoss.mem_bayesTiltedEstimate_iff _ _ _).mp hmem).2
    obtain ⟨ξ₁, hξ₁, hdiff₁⟩ := superLossTransform_sub_eq_exists_sigma hlam h₁_12_34
    obtain ⟨ξ₂, hξ₂, hdiff₂⟩ := superLossTransform_sub_eq_exists_sigma hlam h₂_12_34
    have hξ_le : ξ₁ ≤ ξ₂ := by linarith [hξ₁.2, hξ₂.1]
    have hσ_le : superLossSigma τ lam ξ₂ ≤ superLossSigma τ lam ξ₁ :=
      antitone_superLossSigma hlam hξ_le
    have hmin_real : ηt * superLossTransform τ lam (ℓ₁ (1 / 2)) +
          (1 - ηt) * superLossTransform τ lam (ℓ₂ (1 / 2)) ≤
        ηt * superLossTransform τ lam (ℓ₁ (3 / 4)) +
          (1 - ηt) * superLossTransform τ lam (ℓ₂ (3 / 4)) := by
      have hmin : (superLoss ℓ τ lam).pointwiseRisk (1 / 2) ηt ≤
          (superLoss ℓ τ lam).pointwiseRisk (3 / 4) ηt := by
        rw [hmem_eq, CPELoss.bayesRiskEReal_def]
        exact biInf_le _ h34
      rw [superLoss_pointwiseRisk_eq_of_finite hf12.1 hf12.2.1 hf12.2.2.1 hf12.2.2.2,
        superLoss_pointwiseRisk_eq_of_finite hf34.1 hf34.2.1 hf34.2.2.1 hf34.2.2.2,
        EReal.coe_le_coe_iff] at hmin
      exact hmin
    have hineq : ηt * (superLossTransform τ lam (ℓ₁ (1 / 2)) -
          superLossTransform τ lam (ℓ₁ (3 / 4))) ≤
        (1 - ηt) * (superLossTransform τ lam (ℓ₂ (3 / 4)) -
          superLossTransform τ lam (ℓ₂ (1 / 2))) := by linarith
    rw [hdiff₁, hdiff₂] at hineq
    have hσ₁_pos : 0 < superLossSigma τ lam ξ₁ := superLossSigma_pos τ lam ξ₁
    have hstep : ηt * (ℓ₁ (1 / 2) - ℓ₁ (3 / 4)) * superLossSigma τ lam ξ₁ ≤
        w * (ℓ₂ (3 / 4) - ℓ₂ (1 / 2)) * superLossSigma τ lam ξ₁ := by
      have hsub : 1 - ηt = w := by dsimp [ηt]; ring
      calc ηt * (ℓ₁ (1 / 2) - ℓ₁ (3 / 4)) * superLossSigma τ lam ξ₁
          = ηt * (superLossSigma τ lam ξ₁ * (ℓ₁ (1 / 2) - ℓ₁ (3 / 4))) := by ring
        _ ≤ (1 - ηt) * (superLossSigma τ lam ξ₂ * (ℓ₂ (3 / 4) - ℓ₂ (1 / 2))) := hineq
        _ ≤ (1 - ηt) * (superLossSigma τ lam ξ₁ * (ℓ₂ (3 / 4) - ℓ₂ (1 / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ_le hd₂.le)
            (sub_nonneg.mpr hηtIoo.2.le)
        _ = w * (ℓ₂ (3 / 4) - ℓ₂ (1 / 2)) * superLossSigma τ lam ξ₁ := by rw [hsub]; ring
    have hcancel := le_of_mul_le_mul_right hstep hσ₁_pos
    exact hlt.not_ge hcancel

/-- Specialization of `not_isTwistProper_superLoss` to finite real-valued partial losses
`ℓ₁, ℓ₂ : ℝ → ℝ`. -/
theorem not_isTwistProper_superLoss_ofReal {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁ : StrictAntiOn ℓ₁ (Icc 0 1)) (h₂ : StrictMonoOn ℓ₂ (Icc 0 1)) :
    ¬ IsTwistProper
      (fun p : ℝ × {lam : ℝ // 0 < lam} ↦ superLoss (CPELoss.ofReal ℓ₁ ℓ₂) p.1 p.2.1) := by
  refine not_isTwistProper_superLoss ?_ ?_ ?_
  · intro a ha b hb hab
    simp only [CPELoss.ofReal_lossPos, EReal.coe_lt_coe_iff]
    exact h₁ ha hb hab
  · intro a ha b hb hab
    simp only [CPELoss.ofReal_lossNeg, EReal.coe_lt_coe_iff]
    exact h₂ ha hb hab
  · intro u _
    simp only [CPELoss.ofReal_lossPos, CPELoss.ofReal_lossNeg]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

private lemma strictAntiOn_alphaLoss_one_lossPos :
    StrictAntiOn (alphaLoss 1).lossPos (Icc 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · rw [alphaLoss_one_lossPos_of_nonpos le_rfl, alphaLoss_one_lossPos_of_pos hab]
    exact EReal.coe_lt_top _
  · rw [alphaLoss_one_lossPos_of_pos ha_pos, alphaLoss_one_lossPos_of_pos (ha_pos.trans hab),
      EReal.coe_lt_coe_iff, neg_lt_neg_iff]
    exact Real.log_lt_log ha_pos hab

private lemma strictMonoOn_alphaLoss_one_lossNeg :
    StrictMonoOn (alphaLoss 1).lossNeg (Icc 0 1) := by
  intro a ha b hb hab
  rw [alphaLoss_lossNeg, alphaLoss_lossNeg, ← alphaLoss_lossPos 1 (1 - a),
    ← alphaLoss_lossPos 1 (1 - b)]
  exact strictAntiOn_alphaLoss_one_lossPos
    ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
    ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
    (sub_lt_sub_left hab 1)

/-- The Super Loss applied to the extended-real logarithmic loss `alphaLoss 1` (diverging to `+∞`
at the boundary) is not twist-proper (`main.tex:1119`). -/
theorem not_isTwistProper_superLoss_alphaLoss_one :
    ¬ IsTwistProper (fun p : ℝ × {lam : ℝ // 0 < lam} ↦ superLoss (alphaLoss 1) p.1 p.2.1) := by
  refine not_isTwistProper_superLoss strictAntiOn_alphaLoss_one_lossPos
    strictMonoOn_alphaLoss_one_lossNeg ?_
  intro u hu
  rw [alphaLoss_lossNeg, ← alphaLoss_lossPos 1 (1 - u), alphaLoss_one_lossPos_of_pos hu.1,
    alphaLoss_one_lossPos_of_pos (sub_pos.mpr hu.2)]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

private lemma strictAntiOn_alphaLoss_half_lossPos :
    StrictAntiOn (alphaLoss ((1 / 2 : ℝ) : EReal)).lossPos (Icc 0 1) := by
  intro a ha b hb hab
  have h12_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h12_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have h12_ne : (1 / 2 : ℝ) ≠ 1 := h12_lt.ne
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · rw [alphaLoss_coe_lossPos_of_nonpos_of_lt_one h12_pos h12_lt le_rfl,
      alphaLoss_coe_lossPos_of_pos h12_pos h12_ne hab]
    exact EReal.coe_lt_top _
  · have hb_pos : 0 < b := ha_pos.trans hab
    rw [alphaLoss_coe_lossPos_of_pos h12_pos h12_ne ha_pos,
      alphaLoss_coe_lossPos_of_pos h12_pos h12_ne hb_pos, EReal.coe_lt_coe_iff]
    have hpow : b ^ (-1 : ℝ) < a ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact inv_strictAnti₀ ha_pos hab
    have hexp : ((1 / 2 : ℝ) - 1) / (1 / 2 : ℝ) = -1 := by norm_num
    have hcoef : (1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1) = -1 := by norm_num
    rw [hexp, hcoef]
    linarith

private lemma strictMonoOn_alphaLoss_half_lossNeg :
    StrictMonoOn (alphaLoss ((1 / 2 : ℝ) : EReal)).lossNeg (Icc 0 1) := by
  intro a ha b hb hab
  rw [alphaLoss_lossNeg, alphaLoss_lossNeg,
    ← alphaLoss_lossPos ((1 / 2 : ℝ) : EReal) (1 - a),
    ← alphaLoss_lossPos ((1 / 2 : ℝ) : EReal) (1 - b)]
  exact strictAntiOn_alphaLoss_half_lossPos
    ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
    ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
    (sub_lt_sub_left hab 1)

/-- The Super Loss applied to the extended-real `α = 1 / 2` loss `alphaLoss (1 / 2)` (diverging to
`+∞` at the boundary) is not twist-proper (`main.tex:1119`). -/
theorem not_isTwistProper_superLoss_alphaLoss_half :
    ¬ IsTwistProper
      (fun p : ℝ × {lam : ℝ // 0 < lam} ↦
        superLoss (alphaLoss ((1 / 2 : ℝ) : EReal)) p.1 p.2.1) := by
  refine not_isTwistProper_superLoss strictAntiOn_alphaLoss_half_lossPos
    strictMonoOn_alphaLoss_half_lossNeg ?_
  intro u hu
  have h12_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h12_ne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  rw [alphaLoss_lossNeg, ← alphaLoss_lossPos ((1 / 2 : ℝ) : EReal) (1 - u),
    alphaLoss_coe_lossPos_of_pos h12_pos h12_ne hu.1,
    alphaLoss_coe_lossPos_of_pos h12_pos h12_ne (sub_pos.mpr hu.2)]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

end Papers.arxiv_2106_09920
