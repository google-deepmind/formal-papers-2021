module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.ShiftedODEMoments
public import Papers.arxiv_2101_03446.IntegralExpansions

import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dimension-Free Exponential Contractivity (Appendix B, Part 1)

Formalizes the first half of Appendix B of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* `gronwall_linear_rate`, `gronwall_linear_rate_rpow`: two-parameter integrating-factor
  Grönwall inequalities (Dragomir, cited at `L1488` and `L1573`).
* `coordTransform_inv_fst`, `coordTransform_inv_snd`, `norm_fst_le_coordTransform`,
  `norm_snd_le_coordTransform`: coordinate norm equivalences for `(λ, η)` coordinates.
* `norm_coordTransform_arcFlowFrom_sub_le`, `norm_yTildeErr_succ_le`,
  `condLpNorm_yTildeErr_succ_le`, `lpNorm_yTildeErr_succ_le` (`thm:exp_contract`):
  exponential contractivity of the shifted ODE in the `(λ, η)` norm with rate
  `alphaVal γ u m M lam`, plus `alphaVal_zero_pos` (`Remark` at `L1464`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section IntegratingFactorGronwall

/-- **Two-parameter integrating-factor Grönwall inequality** (Dragomir, cited at `L1488` and
`L1573`):
if `φ` is continuous on `[a, b]`, `g` is continuous on `[a, b]` with `g a = 0` and continuous
nonnegative derivative `g'` on `(a, b)`, and
`∫ s in a..t, φ s ≤ g t + ∫ s in a..t, (γ + K * (s - a)) * ∫ r in a..s, φ r` for `t ∈ [a, b]`
(`γ ≥ 0`, `K ≥ 0`), then
`∫ s in a..t, φ s ≤ Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) * g t` on `[a, b]`. -/
theorem gronwall_linear_rate {φ g g' : ℝ → ℝ} {a b γ K : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn φ (Icc a b)) (hg_cont : ContinuousOn g (Icc a b)) (hga : g a = 0)
    (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hg'_cont : ContinuousOn g' (Icc a b)) (hg'_nn : ∀ s ∈ Icc a b, 0 ≤ g' s)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc a b, ∫ s in a..t, φ s ≤
      g t + ∫ s in a..t, (γ + K * (s - a)) * ∫ r in a..s, φ r) :
    ∀ t ∈ Icc a b, ∫ s in a..t, φ s ≤
      Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) * g t := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ s in a..t, φ s
  have hΦ_cont : ContinuousOn Φ (Icc a b) := by
    have hφ_int : IntegrableOn φ (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hφ_cont.integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hφ_int
    rwa [uIcc_of_le hab] at this
  let ψ : ℝ → ℝ := fun s ↦ (γ + K * (s - a)) * Φ s
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))).mul hΦ_cont
  let G : ℝ → ℝ := fun t ↦ ∫ s in a..t, ψ s
  have hG_cont : ContinuousOn G (Icc a b) := by
    have hψ_int : IntegrableOn ψ (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hψ_cont.integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hψ_int
    rwa [uIcc_of_le hab] at this
  let E : ℝ → ℝ := fun t ↦ Real.exp (-(γ * (t - a) + (1 / 2) * K * (t - a) ^ 2))
  have hE_cont : Continuous E := by fun_prop
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (-(γ + K * (s - a)) * E s) s := fun s ↦ by
    have hs1 : HasDerivAt (fun x ↦ x - a) 1 s := (hasDerivAt_id s).sub_const a
    have hp : HasDerivAt (fun x ↦ γ * (x - a) + (1 / 2) * K * (x - a) ^ 2)
        (γ + K * (s - a)) s := by
      have h1' := hs1.const_mul γ
      have h2' := (hs1.pow 2).const_mul ((1 / 2 : ℝ) * K)
      convert h1'.add h2' using 1
      ring
    simpa [E, mul_comm] using hp.neg.exp
  have hE_le_one : ∀ s ∈ Icc a b, E s ≤ 1 := fun s hs ↦ by
    have hsa : 0 ≤ s - a := sub_nonneg.mpr hs.1
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  let F : ℝ → ℝ := fun s ↦ E s * (g s + G s)
  let F' : ℝ → ℝ := fun s ↦ E s * (g' s + ψ s - (γ + K * (s - a)) * (g s + G s))
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · simp [hga]
  have hF_cont : ContinuousOn F (Icc a t) :=
    hE_cont.continuousOn.mul ((hg_cont.add hG_cont).mono (Icc_subset_Icc_right ht.2))
  have hF'_cont : ContinuousOn F' (Icc a t) :=
    hE_cont.continuousOn.mul
      (((hg'_cont.add hψ_cont).sub
        ((continuousOn_const.add (continuousOn_const.mul
          (continuousOn_id.sub continuousOn_const))).mul (hg_cont.add hG_cont))).mono
        (Icc_subset_Icc_right ht.2))
  have hF_deriv : ∀ s ∈ Ioo a t, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs_ab.1 hs_ab.2
    have hG_s : HasDerivAt G (ψ s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hψ_cont.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs_ab.2.le)
          ).intervalIntegrable)
        ((hψ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
          (nhdsWithin_eq_nhds.mpr hnhds ▸ le_rfl))
        (hψ_cont.continuousAt hnhds)
    have hsum_s : HasDerivAt (fun x ↦ g x + G x) (g' s + ψ s) s :=
      (hg_deriv s hs_ab).add hG_s
    convert (hE_deriv s).mul hsum_s using 1
    dsimp [F']
    ring
  have hF_ftc : ∫ s in a..t, F' s = F t - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_cont hF_deriv
      (hF'_cont.intervalIntegrable_of_Icc ht.1)
  have hg_ftc : ∫ s in a..t, g' s = g t - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hg_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((hg'_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have hF'_le : ∀ s ∈ Icc a t, F' s ≤ g' s := fun s hs ↦ by
    have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hsa : 0 ≤ s - a := sub_nonneg.mpr hs.1
    have hrate_nn : 0 ≤ γ + K * (s - a) := by positivity
    have hΦ_le : Φ s ≤ g s + G s := hbound s hs_ab
    have hdiff_le : ψ s - (γ + K * (s - a)) * (g s + G s) ≤ 0 := by
      dsimp [ψ]
      nlinarith
    have hE_pos : 0 < E s := Real.exp_pos _
    have h1 : F' s ≤ E s * g' s := by
      dsimp [F']
      nlinarith
    have h2 : E s * g' s ≤ 1 * g' s :=
      mul_le_mul_of_nonneg_right (hE_le_one s hs_ab) (hg'_nn s hs_ab)
    linarith
  have hint_le : ∫ s in a..t, F' s ≤ ∫ s in a..t, g' s :=
    intervalIntegral.integral_mono_on ht.1
      (hF'_cont.intervalIntegrable_of_Icc ht.1)
      ((hg'_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      hF'_le
  have hFa : F a = 0 := by simp [F, G, hga]
  rw [hF_ftc, hg_ftc, hFa, hga, sub_zero, sub_zero] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le
    (Real.exp_pos (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2)).le
  have hexp_cancel : Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) * E t = 1 := by
    dsimp [E]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hgG : g t + G t ≤ Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) * g t := by
    calc g t + G t = (Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) * E t) * (g t + G t) := by
          rw [hexp_cancel, one_mul]
      _ = Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) * F t := by dsimp [F]; ring
      _ ≤ Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) * g t := hmul
  exact (hbound t ht).trans hgG

/-- Power-law specialization of `gronwall_linear_rate` (`g(t) = C * (t - a) ^ q`, `q ≥ 1`):
bounds `∫ s in a..t, φ s` by
`C * Real.exp (γ * (b - a) + (1 / 2) * K * (b - a) ^ 2) * (t - a) ^ q`. -/
theorem gronwall_linear_rate_rpow {φ : ℝ → ℝ} {a b C γ K q : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn φ (Icc a b)) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hq : 1 ≤ q)
    (hbound : ∀ t ∈ Icc a b, ∫ s in a..t, φ s ≤
      C * (t - a) ^ q + ∫ s in a..t, (γ + K * (s - a)) * ∫ r in a..s, φ r) :
    ∀ t ∈ Icc a b, ∫ s in a..t, φ s ≤
      C * Real.exp (γ * (b - a) + (1 / 2) * K * (b - a) ^ 2) * (t - a) ^ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hg_cont : ContinuousOn (fun s ↦ C * (s - a) ^ q) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
      fun _ _ ↦ Or.inr hq_pos.le)
  have hg'_cont : ContinuousOn (fun s ↦ C * (q * (s - a) ^ (q - 1))) (Icc a b) :=
    continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by linarith)))
  have hg_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt (fun x ↦ C * (x - a) ^ q) (C * (q * (s - a) ^ (q - 1))) s := fun s _ ↦ by
    have hs1 : HasDerivAt (fun x ↦ x - a) 1 s := (hasDerivAt_id s).sub_const a
    have hrp : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * (s - a) ^ (q - 1)) (s - a) :=
      Real.hasDerivAt_rpow_const (Or.inr hq)
    simpa using (hrp.comp s hs1).const_mul C
  have hmain := gronwall_linear_rate hab hφ_cont hg_cont
    (by simp [Real.zero_rpow hq_pos.ne']) hg_deriv hg'_cont
    (fun s hs ↦ mul_nonneg hC (mul_nonneg hq_pos.le
      (Real.rpow_nonneg (sub_nonneg.mpr hs.1) _)))
    hγ hK hbound
  intro t ht
  have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have htb : t - a ≤ b - a := sub_le_sub_right ht.2 a
  have hexp : Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) ≤
      Real.exp (γ * (b - a) + (1 / 2) * K * (b - a) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : (t - a) ^ 2 ≤ (b - a) ^ 2 := pow_le_pow_left₀ hta htb 2
    nlinarith
  calc ∫ s in a..t, φ s
      ≤ Real.exp (γ * (t - a) + (1 / 2) * K * (t - a) ^ 2) * (C * (t - a) ^ q) := hmain t ht
    _ ≤ Real.exp (γ * (b - a) + (1 / 2) * K * (b - a) ^ 2) * (C * (t - a) ^ q) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg hC (Real.rpow_nonneg hta q))
    _ = C * Real.exp (γ * (b - a) + (1 / 2) * K * (b - a) ^ 2) * (t - a) ^ q := by ring

end IntegratingFactorGronwall

section ExponentialContractivity

/-- Remark (`L1464`): when `γ > 0` and `γ ^ 2 > u * M`, the contraction rate `alphaVal γ u m M 0`
at `λ = 0` is strictly positive. -/
lemma alphaVal_zero_pos {γ u m M : ℝ} (hγ : 0 < γ) (hγ2 : u * M < γ ^ 2) :
    0 < alphaVal γ u m M 0 := by
  rw [alphaVal_def]
  exact div_pos (lt_max_of_lt_left (by linarith)) (by linarith)

/-- First coordinate recovery identity (`L1432`): for `η = etaVal γ lam` with `2 * lam ≠ γ`,
`q 0 = (1 / (η - lam)) • (coordTransform γ lam q 1 - coordTransform γ lam q 0)`. -/
lemma coordTransform_inv_fst {d : ℕ} {γ lam : ℝ} (hlam : 2 * lam ≠ γ) (q : Euc2 d) :
    q 0 = (1 / (etaVal γ lam - lam)) • (coordTransform γ lam q 1 - coordTransform γ lam q 0) := by
  have hne : γ - 2 * lam ≠ 0 := by intro h; apply hlam; linarith
  have hdenom : etaVal γ lam - lam = γ - 2 * lam := by rw [etaVal_def]; ring
  rw [hdenom]
  simp only [coordTransform_zero, coordTransform_one]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, etaVal_def]
  field_simp [hne]
  ring

/-- Second coordinate recovery identity (`L1508`): for `η = etaVal γ lam` with `2 * lam ≠ γ`,
`q 1 = (1 / (η - lam)) • (η • coordTransform γ lam q 0 - lam • coordTransform γ lam q 1)`. -/
lemma coordTransform_inv_snd {d : ℕ} {γ lam : ℝ} (hlam : 2 * lam ≠ γ) (q : Euc2 d) :
    q 1 = (1 / (etaVal γ lam - lam)) •
      (etaVal γ lam • coordTransform γ lam q 0 - lam • coordTransform γ lam q 1) := by
  have hne : γ - 2 * lam ≠ 0 := by intro h; apply hlam; linarith
  have hdenom : etaVal γ lam - lam = γ - 2 * lam := by rw [etaVal_def]; ring
  rw [hdenom]
  simp only [coordTransform_zero, coordTransform_one]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, etaVal_def]
  field_simp [hne]
  ring

/-- Position recovery norm bound: for `2 * lam < γ`,
`‖q 0‖ ≤ (√2 / (etaVal γ lam - lam)) * ‖coordTransform γ lam q‖`. -/
lemma norm_fst_le_coordTransform {d : ℕ} {γ lam : ℝ} (hlam : 2 * lam < γ) (q : Euc2 d) :
    ‖q 0‖ ≤ (√2 / (etaVal γ lam - lam)) * ‖coordTransform γ lam q‖ := by
  let η := etaVal γ lam
  have hη_sub : 0 < η - lam := by simp only [η, etaVal_def]; linarith
  rw [coordTransform_inv_fst hlam.ne q, norm_smul, Real.norm_of_nonneg (by positivity)]
  set w := coordTransform γ lam q 0
  set z := coordTransform γ lam q 1
  have hcs : ‖z - w‖ ≤ √2 * ‖coordTransform γ lam q‖ := by
    have htri : ‖z - w‖ ≤ ‖w‖ + ‖z‖ := by
      calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
        _ = ‖w‖ + ‖z‖ := add_comm _ _
    have hsq : (‖w‖ + ‖z‖) ^ 2 ≤ (√2 * ‖coordTransform γ lam q‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num),
        show ‖coordTransform γ lam q‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 by
          simpa [coordTransform_def, w, z] using norm_vec2_sq w z]
      nlinarith [sq_nonneg (‖w‖ - ‖z‖)]
    exact htri.trans (le_of_sq_le_sq hsq (by positivity))
  calc 1 / (η - lam) * ‖z - w‖
      ≤ 1 / (η - lam) * (√2 * ‖coordTransform γ lam q‖) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (√2 / (η - lam)) * ‖coordTransform γ lam q‖ := by ring

/-- Velocity recovery norm bound (`L1507–1511`): for `0 ≤ lam` and `2 * lam < γ`,
`‖q 1‖ ≤ (√2 * etaVal γ lam / (etaVal γ lam - lam)) * ‖coordTransform γ lam q‖`. -/
lemma norm_snd_le_coordTransform {d : ℕ} {γ lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (q : Euc2 d) :
    ‖q 1‖ ≤ (√2 * etaVal γ lam / (etaVal γ lam - lam)) * ‖coordTransform γ lam q‖ := by
  let η := etaVal γ lam
  have hη_sub : 0 < η - lam := by simp only [η, etaVal_def]; linarith
  have hlam_le_η : lam ≤ η := by linarith
  have hη_nn : 0 ≤ η := by linarith
  rw [coordTransform_inv_snd hlam.ne q, norm_smul, Real.norm_of_nonneg (by positivity)]
  set w := coordTransform γ lam q 0
  set z := coordTransform γ lam q 1
  have htri : ‖η • w - lam • z‖ ≤ η * (‖w‖ + ‖z‖) := by
    calc ‖η • w - lam • z‖ ≤ ‖η • w‖ + ‖lam • z‖ := norm_sub_le _ _
      _ = η * ‖w‖ + lam * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hη_nn, Real.norm_of_nonneg hlam0]
      _ ≤ η * ‖w‖ + η * ‖z‖ := by gcongr
      _ = η * (‖w‖ + ‖z‖) := by ring
  have hcs : ‖w‖ + ‖z‖ ≤ √2 * ‖coordTransform γ lam q‖ := by
    have hsq : (‖w‖ + ‖z‖) ^ 2 ≤ (√2 * ‖coordTransform γ lam q‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num),
        show ‖coordTransform γ lam q‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 by
          simpa [coordTransform_def, w, z] using norm_vec2_sq w z]
      nlinarith [sq_nonneg (‖w‖ - ‖z‖)]
    exact le_of_sq_le_sq hsq (by positivity)
  calc 1 / (η - lam) * ‖η • w - lam • z‖
      ≤ 1 / (η - lam) * (η * (√2 * ‖coordTransform γ lam q‖)) :=
        mul_le_mul_of_nonneg_left (htri.trans (mul_le_mul_of_nonneg_left hcs hη_nn)) (by positivity)
    _ = (√2 * η / (η - lam)) * ‖coordTransform γ lam q‖ := by ring

private lemma gradient_sub_eq_integral_hessian {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (x y : Euc d) :
    gradient f y - gradient f x =
      ∫ r in (0 : ℝ)..1, hessianOperator f (x + r • (y - x)) (y - x) := by
  have hc : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) r := fun r ↦ by
    simpa using ((hasDerivAt_id r).smul_const (y - x)).const_add x
  simpa using grad_curve_sub_eq_integral hf hc continuous_const 0 1

/-- Repaired exponential contraction rate
`α^{rep} = min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) / (γ - 2 * lam)` (`thm:exp_contract`,
`L1451–1455` and `eq:contraction_rate` at `L731`): in `L1451–1455`,
`-((u * M - η^2) ∨ (lam^2 - u * m))` equals `(η^2 - u * M) ∧ (u * m - lam^2)` rather than `∨`. -/
noncomputable def alphaValRep (γ u m M lam : ℝ) : ℝ :=
  min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) / (γ - 2 * lam)

lemma alphaValRep_def (γ u m M lam : ℝ) :
    alphaValRep γ u m M lam =
      min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) / (γ - 2 * lam) := rfl

lemma alphaValRep_le_alphaVal {γ u m M lam : ℝ} (hlam : 2 * lam < γ) :
    alphaValRep γ u m M lam ≤ alphaVal γ u m M lam :=
  div_le_div_of_nonneg_right (min_le_max) (by linarith)

/-- Repaired Remark (`L1464`): when `γ > 0`, `u > 0`, `m > 0`, and `γ ^ 2 > u * M`,
the repaired contraction rate `alphaValRep γ u m M 0 = min (γ^2 - u * M) (u * m) / γ` is
strictly positive. -/
lemma alphaValRep_zero_pos {γ u m M : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hm : 0 < m)
    (hγ2 : u * M < γ ^ 2) :
    0 < alphaValRep γ u m M 0 := by
  unfold alphaValRep
  exact div_pos (lt_min (by linarith) (by nlinarith)) (by linarith)

/-- Moreover, whenever the balanced parameter choice `(γ - lam)^2 - u * M = u * m - lam^2` holds
(for instance `lam = (γ^2 - u * (M + m)) / (2 * γ)` when `γ^2 ≥ u * (M + m)`), `alphaValRep` and
the literal `alphaVal` coincide! -/
lemma alphaValRep_eq_alphaVal_of_eq {γ u m M lam : ℝ}
    (hbal : (γ - lam) ^ 2 - u * M = u * m - lam ^ 2) :
    alphaValRep γ u m M lam = alphaVal γ u m M lam := by
  simp [alphaValRep, alphaVal_def, hbal]

/-- Pathwise synchronous-coupling exponential contraction (`thm:exp_contract` deterministic core,
`L1421–1456`, repaired with `alphaValRep`): for two shifted ODE trajectories driven by the same
`(W_n, H_n, K_n)` over duration `τ ≥ 0`, `‖coordTransform γ lam (ẑ τ - z̃ τ)‖` is bounded by
`exp (-alphaValRep γ u m M lam * τ) * ‖coordTransform γ lam (z₁ - z₂)‖`. -/
theorem norm_coordTransform_arcFlowFrom_sub_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) {γ u lam : ℝ} (hu : 0 ≤ u) (_hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (h : ℝ) (W_n H_n K_n : Euc d) (z₁ z₂ : Euc2 d) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖coordTransform γ lam
        (arcFlowFrom hf.toHasC1ULDBounds γ u h W_n H_n K_n z₁ τ -
          arcFlowFrom hf.toHasC1ULDBounds γ u h W_n H_n K_n z₂ τ)‖ ≤
      Real.exp (-alphaValRep γ u m M lam * τ) * ‖coordTransform γ lam (z₁ - z₂)‖ := by
  let hf1 := hf.toHasC1ULDBounds
  let η := etaVal γ lam
  have hη_sub : 0 < η - lam := by simp only [η, etaVal_def]; linarith
  let α := alphaValRep γ u m M lam
  let g₁ := arcFlowFrom hf1 γ u h W_n H_n K_n z₁
  let g₂ := arcFlowFrom hf1 γ u h W_n H_n K_n z₂
  let Δ : ℝ → Euc2 d := fun s ↦ g₁ s - g₂ s
  let w : ℝ → Euc d := fun s ↦ coordTransform γ lam (Δ s) 0
  let z : ℝ → Euc d := fun s ↦ coordTransform γ lam (Δ s) 1
  let E : ℝ → ℝ := fun s ↦ ‖w s‖ ^ 2 + ‖z s‖ ^ 2
  have hΔ_deriv : ∀ s : ℝ, HasDerivAt Δ (uldDrift γ u f (g₁ s) - uldDrift γ u f (g₂ s)) s :=
    fun s ↦ by
      have hd := (hasDerivAt_arcFlowFrom hf1 γ u h W_n H_n K_n z₁ s).sub
        (hasDerivAt_arcFlowFrom hf1 γ u h W_n H_n K_n z₂ s)
      exact hd.congr_deriv (shiftedOdeField_sub_eq_uldDrift_sub γ u h f W_n H_n K_n (g₁ s) (g₂ s))
  let p0 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 0
  let p1 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 1
  have hw_deriv : ∀ s : ℝ, HasDerivAt w
      (η • (g₂ s 1 - g₁ s 1) + u • (gradient f (g₂ s 0) - gradient f (g₁ s 0))) s := fun s ↦ by
    have hd0 : HasDerivAt (fun r ↦ Δ r 0) ((uldDrift γ u f (g₁ s) - uldDrift γ u f (g₂ s)) 0) s :=
      p0.hasFDerivAt.comp_hasDerivAt s (hΔ_deriv s)
    have hd1 : HasDerivAt (fun r ↦ Δ r 1) ((uldDrift γ u f (g₁ s) - uldDrift γ u f (g₂ s)) 1) s :=
      p1.hasFDerivAt.comp_hasDerivAt s (hΔ_deriv s)
    refine ((hd0.const_smul lam).add hd1).congr_deriv ?_
    simp only [uldDrift_def, PiLp.sub_apply, vec2_zero, vec2_one, η, etaVal_def]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hz_deriv : ∀ s : ℝ, HasDerivAt z
      (lam • (g₂ s 1 - g₁ s 1) + u • (gradient f (g₂ s 0) - gradient f (g₁ s 0))) s := fun s ↦ by
    have hd0 : HasDerivAt (fun r ↦ Δ r 0) ((uldDrift γ u f (g₁ s) - uldDrift γ u f (g₂ s)) 0) s :=
      p0.hasFDerivAt.comp_hasDerivAt s (hΔ_deriv s)
    have hd1 : HasDerivAt (fun r ↦ Δ r 1) ((uldDrift γ u f (g₁ s) - uldDrift γ u f (g₂ s)) 1) s :=
      p1.hasFDerivAt.comp_hasDerivAt s (hΔ_deriv s)
    refine ((hd0.const_smul η).add hd1).congr_deriv ?_
    simp only [uldDrift_def, PiLp.sub_apply, vec2_zero, vec2_one, η, etaVal_def]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  let E' : ℝ → ℝ := fun s ↦
    2 * ⟪w s, η • (g₂ s 1 - g₁ s 1) + u • (gradient f (g₂ s 0) - gradient f (g₁ s 0))⟫_ℝ +
    2 * ⟪z s, lam • (g₂ s 1 - g₁ s 1) + u • (gradient f (g₂ s 0) - gradient f (g₁ s 0))⟫_ℝ
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (E' s) s := fun s ↦ by
    have hw2 : HasDerivAt (fun r ↦ ‖w r‖ ^ 2)
        (2 * ⟪w s,
          η • (g₂ s 1 - g₁ s 1) + u • (gradient f (g₂ s 0) - gradient f (g₁ s 0))⟫_ℝ) s := by
      have hi := (hw_deriv s).inner ℝ (hw_deriv s)
      simpa [real_inner_self_eq_norm_sq, real_inner_comm, two_mul] using hi
    have hz2 : HasDerivAt (fun r ↦ ‖z r‖ ^ 2)
        (2 * ⟪z s,
          lam • (g₂ s 1 - g₁ s 1) + u • (gradient f (g₂ s 0) - gradient f (g₁ s 0))⟫_ℝ) s := by
      have hi := (hz_deriv s).inner ℝ (hz_deriv s)
      simpa [real_inner_self_eq_norm_sq, real_inner_comm, two_mul] using hi
    exact hw2.add hz2
  have hE_rate : ∀ s : ℝ, E' s ≤ -(2 * α) * E s := fun s ↦ by
    have hinv_x : g₂ s 0 - g₁ s 0 = (1 / (η - lam)) • (w s - z s) := by
      have hx := coordTransform_inv_fst hlam.ne (Δ s)
      change g₁ s 0 - g₂ s 0 = (1 / (η - lam)) • (z s - w s) at hx
      calc g₂ s 0 - g₁ s 0 = -(g₁ s 0 - g₂ s 0) := by abel
        _ = -((1 / (η - lam)) • (z s - w s)) := by rw [hx]
        _ = (1 / (η - lam)) • (w s - z s) := by module
    have hinv_v : g₂ s 1 - g₁ s 1 = (1 / (η - lam)) • (lam • z s - η • w s) := by
      have hv := coordTransform_inv_snd hlam.ne (Δ s)
      change g₁ s 1 - g₂ s 1 = (1 / (η - lam)) • (η • w s - lam • z s) at hv
      calc g₂ s 1 - g₁ s 1 = -(g₁ s 1 - g₂ s 1) := by abel
        _ = -((1 / (η - lam)) • (η • w s - lam • z s)) := by rw [hv]
        _ = (1 / (η - lam)) • (lam • z s - η • w s) := by module
    let seg : ℝ → Euc d := fun r ↦ g₁ s 0 + r • (g₂ s 0 - g₁ s 0)
    have hseg_c : Continuous seg := continuous_const.add (continuous_id.smul continuous_const)
    have hgrad_eq : gradient f (g₂ s 0) - gradient f (g₁ s 0) =
        (1 / (η - lam)) • ∫ r in (0 : ℝ)..1, hessianOperator f (seg r) (w s - z s) := by
      rw [gradient_sub_eq_integral_hessian hf (g₁ s 0) (g₂ s 0)]
      change ∫ r in (0 : ℝ)..1, hessianOperator f (seg r) (g₂ s 0 - g₁ s 0) = _
      rw [hinv_x]
      have hsmul : (fun r ↦ hessianOperator f (seg r) ((1 / (η - lam)) • (w s - z s))) =
          fun r ↦ (1 / (η - lam)) • hessianOperator f (seg r) (w s - z s) :=
        funext fun r ↦ map_smul _ _ _
      rw [hsmul, intervalIntegral.integral_smul]
    have hH_cont : ∀ v : Euc d, Continuous fun r ↦ hessianOperator f (seg r) v := fun v ↦
      (hf.continuous_hessianOperator.comp hseg_c).clm_apply continuous_const
    let I_ww := ∫ r in (0 : ℝ)..1, ⟪w s, hessianOperator f (seg r) (w s)⟫_ℝ
    let I_zz := ∫ r in (0 : ℝ)..1, ⟪z s, hessianOperator f (seg r) (z s)⟫_ℝ
    have hinner_w : ⟪w s, ∫ r in (0 : ℝ)..1, hessianOperator f (seg r) (w s - z s)⟫_ℝ =
        I_ww - ∫ r in (0 : ℝ)..1, ⟪w s, hessianOperator f (seg r) (z s)⟫_ℝ := by
      let Lw : Euc d →L[ℝ] ℝ := innerSL ℝ (w s)
      have hcomm := (Lw.intervalIntegral_comp_comm
        ((hH_cont (w s - z s)).intervalIntegrable (μ := volume) 0 1)).symm
      change Lw (∫ r in (0 : ℝ)..1, hessianOperator f (seg r) (w s - z s)) = _
      rw [hcomm]
      have hpt : (fun r ↦ Lw (hessianOperator f (seg r) (w s - z s))) =
          fun r ↦ ⟪w s, hessianOperator f (seg r) (w s)⟫_ℝ -
            ⟪w s, hessianOperator f (seg r) (z s)⟫_ℝ := by
        funext r
        simp [Lw, map_sub]
      rw [hpt]
      exact intervalIntegral.integral_sub
        (((continuous_const : Continuous fun _ : ℝ ↦ w s).inner
          (hH_cont (w s))).intervalIntegrable (μ := volume) 0 1)
        (((continuous_const : Continuous fun _ : ℝ ↦ w s).inner
          (hH_cont (z s))).intervalIntegrable (μ := volume) 0 1)
    have hinner_z : ⟪z s, ∫ r in (0 : ℝ)..1, hessianOperator f (seg r) (w s - z s)⟫_ℝ =
        (∫ r in (0 : ℝ)..1, ⟪w s, hessianOperator f (seg r) (z s)⟫_ℝ) - I_zz := by
      let Lz : Euc d →L[ℝ] ℝ := innerSL ℝ (z s)
      have hcomm := (Lz.intervalIntegral_comp_comm
        ((hH_cont (w s - z s)).intervalIntegrable (μ := volume) 0 1)).symm
      change Lz (∫ r in (0 : ℝ)..1, hessianOperator f (seg r) (w s - z s)) = _
      rw [hcomm]
      have hpt : (fun r ↦ Lz (hessianOperator f (seg r) (w s - z s))) =
          fun r ↦ ⟪w s, hessianOperator f (seg r) (z s)⟫_ℝ -
            ⟪z s, hessianOperator f (seg r) (z s)⟫_ℝ := by
        funext r
        have hsym := hf.isSymmetric_hessianOperator (seg r) (w s) (z s)
        have hsym' : ⟪z s, hessianOperator f (seg r) (w s)⟫_ℝ =
            ⟪w s, hessianOperator f (seg r) (z s)⟫_ℝ := by
          calc ⟪z s, hessianOperator f (seg r) (w s)⟫_ℝ
              = ⟪hessianOperator f (seg r) (w s), z s⟫_ℝ := real_inner_comm _ _
            _ = ⟪w s, hessianOperator f (seg r) (z s)⟫_ℝ := hsym
        simp only [Lz, innerSL_apply_apply, map_sub, hsym']
      rw [hpt]
      exact intervalIntegral.integral_sub
        (((continuous_const : Continuous fun _ : ℝ ↦ w s).inner
          (hH_cont (z s))).intervalIntegrable (μ := volume) 0 1)
        (((continuous_const : Continuous fun _ : ℝ ↦ z s).inner
          (hH_cont (z s))).intervalIntegrable (μ := volume) 0 1)
    have hI_ww_le : I_ww ≤ M * ‖w s‖ ^ 2 := by
      have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
        (((continuous_const : Continuous fun _ : ℝ ↦ w s).inner
          (hH_cont (w s))).intervalIntegrable (μ := volume) 0 1)
        intervalIntegrable_const fun r _ ↦ by
          rw [real_inner_comm]
          exact (hf.inner_hessian_bounds (seg r) (w s)).2
      simpa using hmono
    have hI_zz_ge : m * ‖z s‖ ^ 2 ≤ I_zz := by
      have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
        intervalIntegrable_const
        (((continuous_const : Continuous fun _ : ℝ ↦ z s).inner
          (hH_cont (z s))).intervalIntegrable (μ := volume) 0 1) fun r _ ↦ by
          rw [real_inner_comm]
          exact (hf.inner_hessian_bounds (seg r) (z s)).1
      simpa using hmono
    have hE'_id : E' s = (2 / (η - lam)) *
        (-((η ^ 2 - u * M) * ‖w s‖ ^ 2 + (u * m - lam ^ 2) * ‖z s‖ ^ 2) +
          u * (I_ww - M * ‖w s‖ ^ 2) + u * (m * ‖z s‖ ^ 2 - I_zz)) := by
      dsimp only [E']
      rw [hinv_v, hgrad_eq]
      simp only [smul_smul, inner_add_right, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hinner_w, hinner_z]
      rw [real_inner_comm (z s) (w s)]
      field_simp [hη_sub.ne']
      ring
    have hquad_le :
        -((η ^ 2 - u * M) * ‖w s‖ ^ 2 + (u * m - lam ^ 2) * ‖z s‖ ^ 2) +
          u * (I_ww - M * ‖w s‖ ^ 2) + u * (m * ‖z s‖ ^ 2 - I_zz) ≤
        -((η ^ 2 - u * M) * ‖w s‖ ^ 2 + (u * m - lam ^ 2) * ‖z s‖ ^ 2) := by
      nlinarith
    have hsum_le :
        -((η ^ 2 - u * M) * ‖w s‖ ^ 2 + (u * m - lam ^ 2) * ‖z s‖ ^ 2) ≤
        -(min (η ^ 2 - u * M) (u * m - lam ^ 2) * E s) := by
      have hw1 : min (η ^ 2 - u * M) (u * m - lam ^ 2) ≤ η ^ 2 - u * M := min_le_left _ _
      have hz1 : min (η ^ 2 - u * M) (u * m - lam ^ 2) ≤ u * m - lam ^ 2 := min_le_right _ _
      dsimp [E]
      nlinarith [sq_nonneg ‖w s‖, sq_nonneg ‖z s‖]
    rw [hE'_id]
    have h1 := mul_le_mul_of_nonneg_left (hquad_le.trans hsum_le)
      (by positivity : 0 ≤ 2 / (η - lam))
    have hα_eq : (2 / (η - lam)) * (-(min (η ^ 2 - u * M) (u * m - lam ^ 2) * E s)) =
        -(2 * α) * E s := by
      have hdenom : η - lam = γ - 2 * lam := by simp only [η, etaVal_def]; ring
      have hsub' : γ - 2 * lam ≠ 0 := by linarith
      dsimp [α, alphaValRep]
      rw [hdenom]
      simp only [η, etaVal_def]
      field_simp [hsub']
    linarith
  have hgr := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul (T := 0) (lam := 2 * α)
    (fun s _ ↦ hE_deriv s) (fun s _ ↦ hE_rate s) hτ
  have hE_eq : ∀ s : ℝ, E s = ‖coordTransform γ lam (Δ s)‖ ^ 2 := fun s ↦ by
    dsimp [E, w, z]
    symm
    simpa [coordTransform_def] using norm_vec2_sq (coordTransform γ lam (Δ s) 0)
      (coordTransform γ lam (Δ s) 1)
  rw [hE_eq τ, hE_eq 0, sub_zero] at hgr
  have hΔ0 : Δ 0 = z₁ - z₂ := by simp [Δ, g₁, g₂]
  rw [hΔ0] at hgr
  have hrhs_sq : ‖coordTransform γ lam (z₁ - z₂)‖ ^ 2 * Real.exp (-(2 * α * τ)) =
      (Real.exp (-α * τ) * ‖coordTransform γ lam (z₁ - z₂)‖) ^ 2 := by
    have hexp2 : Real.exp (-α * τ) ^ 2 = Real.exp (-(2 * α * τ)) := by
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      congr 1; ring
    rw [mul_pow, hexp2, mul_comm]
  rw [hrhs_sq] at hgr
  exact le_of_sq_le_sq hgr (by positivity)

/-- Pathwise contraction for `\widetilde{y}_{n+1}` (`thm:exp_contract` pathwise form, repaired):
`‖\widetilde{y}_{n+1}‖ ≤ exp (-alphaValRep γ u m M lam * h_n) ‖y_n‖`. -/
theorem norm_yTildeErr_succ_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) {γ u lam : ℝ} (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) (W : ℝ → Euc d) (z₀ zTilde₀ : Euc2 d) (n : ℕ) :
    ‖yTildeErr hf.toHasC1ULDBounds γ u t lam W z₀ zTilde₀ (n + 1)‖ ≤
      Real.exp (-alphaValRep γ u m M lam * stepSize t n) *
        ‖yErr hf.toHasC1ULDBounds γ u t lam W z₀ zTilde₀ n‖ := by
  rw [yTildeErr_def, shiftedApprox_succ_sub_primeApprox_succ, hatFlow_def, arcFlow_def,
    show t (n + 1) - t n = stepSize t n from rfl, yErr_def]
  exact norm_coordTransform_arcFlowFrom_sub_le hf hu hlam0 hlam (stepSize t n) _ _ _ _ _
    (ht.stepSize_pos n).le

/-- **Exponential contractivity of the shifted ODE (`thm:exp_contract`, conditional `L_2^n` form,
`eq:exp_contract`, repaired with `alphaValRep`)**:
`‖\widetilde{y}_{n+1}‖_{L_2^n} ≤ e^{-α^{rep} h_n} ‖y_n‖_2` almost surely. -/
theorem condLpNorm_yTildeErr_succ_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    {γ u lam : ℝ} (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    condLpNorm P (ℱ (t n).toNNReal) 2
      (fun ω ↦ yTildeErr hf.toHasC1ULDBounds γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω)
        (n + 1)) ≤ᵐ[P]
      fun ω ↦ Real.exp (-alphaValRep γ u m M lam * stepSize t n) *
        ‖yErr hf.toHasC1ULDBounds γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n‖ := by
  have hP := hW.isProbabilityMeasure
  let hf1 := hf.toHasC1ULDBounds
  let Y := fun ω ↦ yTildeErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) (n + 1)
  let Z := fun ω ↦ yErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n
  let c := Real.exp (-alphaValRep γ u m M lam * stepSize t n)
  have hY_mem : MemLp Y 2 P := by
    have h := memLp_yTildeErr hW hf1 γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem (n + 1)
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hZ_mem : MemLp Z 2 P := by
    have h := memLp_yErr hW hf1 γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem n
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hZ_m := stronglyMeasurable_yErr hW hf1 γ u ht lam hz₀ hzTilde₀ n
  have hYi : Integrable (fun ω ↦ ‖Y ω‖ ^ (2 : ℝ)) P := by
    simpa using hY_mem.integrable_norm_pow two_ne_zero
  have hZi : Integrable (fun ω ↦ ‖(c • Z) ω‖ ^ (2 : ℝ)) P := by
    simpa using (hZ_mem.const_smul c).integrable_norm_pow two_ne_zero
  have hpt : ∀ ω, ‖Y ω‖ ^ (2 : ℝ) ≤ ‖(c • Z) ω‖ ^ (2 : ℝ) := fun ω ↦ by
    change ‖Y ω‖ ^ (2 : ℝ) ≤ ‖c • Z ω‖ ^ (2 : ℝ)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_yTildeErr_succ_le hf hu hlam0 hlam ht (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n)
      (by norm_num)
  have hmono := condExp_mono (m := ℱ (t n).toNNReal) hYi hZi (ae_of_all P hpt)
  have hconst := condLpNorm_const_of_stronglyMeasurable (P := P) (ℱ.le _)
    (by norm_num : (0 : ℝ) < 2) (hZ_m.const_smul c) hZi
  filter_upwards [hmono, condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) 2 Y,
    condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) 2 (c • Z),
    condExp_nonneg (m := ℱ (t n).toNNReal)
      (ae_of_all P fun ω ↦ Real.rpow_nonneg (norm_nonneg (Y ω)) 2),
    hconst] with ω hle hY_eq hZ_eq hY_nn hZ_val
  rw [← hY_eq]
  have h1 : (P[fun ω' ↦ ‖Y ω'‖ ^ (2 : ℝ) | ℱ (t n).toNNReal] ω) ^ (1 / (2 : ℝ)) ≤
      (P[fun ω' ↦ ‖(c • Z) ω'‖ ^ (2 : ℝ) | ℱ (t n).toNNReal] ω) ^ (1 / (2 : ℝ)) :=
    Real.rpow_le_rpow hY_nn hle (by positivity)
  rw [hZ_eq, hZ_val] at h1
  change _ ≤ ‖c • Z ω‖ at h1
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  exact h1

/-- Unconditional `L_2` consequence of `thm:exp_contract` (repaired with `alphaValRep`):
`lpNorm P 2 \widetilde{y}_{n+1} ≤ e^{-α^{rep} h_n} lpNorm P 2 y_n`. -/
theorem lpNorm_yTildeErr_succ_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    {γ u lam : ℝ} (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    lpNorm P 2 (fun ω ↦ yTildeErr hf.toHasC1ULDBounds γ u t lam (fun r ↦ W r ω)
      (z₀ ω) (zTilde₀ ω) (n + 1)) ≤
      Real.exp (-alphaValRep γ u m M lam * stepSize t n) *
        lpNorm P 2 (fun ω ↦ yErr hf.toHasC1ULDBounds γ u t lam (fun r ↦ W r ω)
          (z₀ ω) (zTilde₀ ω) n) := by
  have hP := hW.isProbabilityMeasure
  let hf1 := hf.toHasC1ULDBounds
  let c := Real.exp (-alphaValRep γ u m M lam * stepSize t n)
  have hY_m := ((stronglyMeasurable_yTildeErr hW hf1 γ u ht lam hz₀ hzTilde₀ (n + 1)).mono
    (ℱ.le _)).aestronglyMeasurable (μ := P)
  have hZ_mem : MemLp (fun ω ↦ yErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n) 2 P := by
    have h := memLp_yErr hW hf1 γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem n
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hZi : Integrable (fun ω ↦ ‖c • yErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n‖ ^
      (2 : ℝ)) P := by
    simpa using (hZ_mem.const_smul c).integrable_norm_pow two_ne_zero
  have hle := lpNorm_le_of_norm_le_ae (P := P) (by norm_num : (0 : ℝ) < 2)
    (Y := fun ω ↦ c • yErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n)
    (ae_of_all P fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact norm_yTildeErr_succ_le hf hu hlam0 hlam ht (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n)
    hZi hY_m
  rwa [lpNorm_smul P (by norm_num) c, abs_of_nonneg (Real.exp_pos _).le] at hle

end ExponentialContractivity

end Papers.arxiv_2101_03446
