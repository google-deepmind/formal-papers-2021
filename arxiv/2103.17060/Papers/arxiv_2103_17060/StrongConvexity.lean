module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanari Kimura, Hideitsu Hino,
   "$\alpha$-Geodesical Skew Divergence", arXiv:2103.17060 (v4),
   https://arxiv.org/abs/2103.17060, DOI: https://doi.org/10.3390/e23050528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17060.Interpolation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Convexity, Strong Convexity, and Sharpness for $\alpha$-Geodesical Skew Divergence

Formalization and sharp repair of `preprint.tex` lines 724–782 (Theorem 3.1) of Kimura and Hino,
*$\alpha$-Geodesical Skew Divergence*, `arXiv:2103.17060v4`, under standard Lean axioms.
`preprint.tex` line 728 treats $r = m_f^{(\alpha,\lambda)}(p, q)$ as independent of $p$, claiming
$1$-strong convexity w.r.t. total variation for all $\alpha, \lambda$. We prove universal
convexity ($\alpha \ge -1, \lambda \in [0, 1]$, `alphaGeodesicSkewDiv_convex`), sharp
$\lambda$-strong convexity w.r.t. `tvDist` ($\alpha \in [1, 3], \lambda \in (0, 1]$,
`alphaGeodesicSkewDiv_stronglyConvex`, `klIntegral_stronglyConvex`), and all five sharpness
counterexamples ($\lambda = 0$, $\lambda < 1$, $\alpha < -1$, $\alpha < 1$, $\alpha > 3$).
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_17060

-- ## Private Helpers

private theorem sigmaFinite_of_posProbDensity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p : PosProbDensity μ) : SigmaFinite μ :=
  let p' := p.integrable.aestronglyMeasurable.mk p
  have hae : (p : X → ℝ) =ᵐ[μ] p' := p.integrable.aestronglyMeasurable.ae_eq_mk
  Measure.FiniteSpanningSetsIn.sigmaFinite (μ := μ) (C := univ)
    ⟨fun n ↦ {x | ¬ 0 < p' x} ∪ {x | 1 / ((n : ℝ) + 1) ≤ p' x}, fun _ ↦ trivial, fun n ↦
      (measure_union_le _ _).trans_lt <| by
        rw [ae_iff.mp (hae.mono fun x hx ↦ hx ▸ p.pos x), zero_add]
        exact (p.integrable.congr hae).measure_ge_lt_top (by positivity),
      Set.eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr <| (lt_or_ge 0 (p' x)).elim (fun hx ↦
        (exists_nat_one_div_lt hx).elim fun n hn ↦ ⟨n, Or.inr hn.le⟩)
        fun hx ↦ ⟨0, Or.inl hx.not_gt⟩⟩

private theorem convex_comb_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (1 - s) * a + s * b := (eq_or_lt_of_le hs.1).elim (fun h0 ↦ by simpa [← h0] using ha)
  fun h0 ↦ add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) ha.le) (mul_pos h0 hb)

private theorem sq_integral_sqrt_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : Integrable (fun x ↦ √(f x * g x)) μ) :
    (∫ x, √(f x * g x) ∂μ) ^ 2 ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  let A := ∫ x, f x ∂μ; let B := ∫ x, √(f x * g x) ∂μ; let C := ∫ x, g x ∂μ
  have hq (c : ℝ) : 0 ≤ A - 2 * c * B + c ^ 2 * C := by
    have h1 : Integrable (fun x ↦ f x - 2 * c * √(f x * g x)) μ := hf.sub (hfg.const_mul _)
    have hle : 0 ≤ ∫ x, (f x - 2 * c * √(f x * g x) + c ^ 2 * g x) ∂μ := integral_nonneg fun x ↦
      (show f x - 2 * c * √(f x * g x) + c ^ 2 * g x = (√(f x) - c * √(g x)) ^ 2 by
        rw [sub_sq, sq_sqrt (hf_nn x), mul_pow, sq_sqrt (hg_nn x), sqrt_mul (hf_nn x)]
        ring) ▸ sq_nonneg _
    rwa [integral_add h1 (hg.const_mul _), integral_sub hf (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hle
  rcases eq_or_lt_of_le (integral_nonneg hg_nn : 0 ≤ C) with hC0 | hC
  · have hB : B = 0 := by_contra fun hne ↦ by
      have hBp := lt_of_le_of_ne (integral_nonneg fun _ ↦ sqrt_nonneg _) (Ne.symm hne)
      linarith [hq ((A + 1) / (2 * B)), (show ((A + 1) / (2 * B)) ^ 2 * C = 0 by
        rw [show C = 0 from hC0.symm, mul_zero]),
        (show 2 * ((A + 1) / (2 * B)) * B = A + 1 by field_simp [hBp.ne'])]
    dsimp only [B, C] at hB hC0; rw [hB, ← hC0]; simp
  · exact (div_le_iff₀ hC).mp (by linarith [hq (B / C), (show (B / C) ^ 2 * C = B ^ 2 / C by
      field_simp [hC.ne']), (show 2 * (B / C) * B = 2 * (B ^ 2 / C) by ring)])

private theorem taylor_order_two_integral {h h' h'' : ℝ → ℝ}
    (hh' : ∀ r ∈ Ioi 0, HasDerivAt h (h' r) r) (hh'' : ∀ r ∈ Ioi 0, HasDerivAt h' (h'' r) r)
    (hh''_cont : ContinuousOn h'' (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s ↦ (1 - s) * h'' ((1 - s) * a + s * b)) volume 0 1 ∧
      h b - (h a + h' a * (b - a)) =
        (b - a) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * h'' ((1 - s) * a + s * b) := by
  let γ : ℝ → ℝ := fun s ↦ (1 - s) * a + s * b; have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := by simp
  have hγ_d (s : ℝ) : HasDerivAt γ (b - a) s := (((hasDerivAt_const s (1 : ℝ)).sub
    (hasDerivAt_id s)).mul_const a |>.add ((hasDerivAt_id s).mul_const b)).congr_deriv (by ring)
  have hG_d {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t ↦ h' (γ t))
      ((b - a) * h'' (γ s)) s := by simpa [Function.comp_def, mul_comm] using
    (hh'' (γ s) (convex_comb_pos ha hb hs)).comp s (hγ_d s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s hs ↦ by simpa [Function.comp_def, mul_comm] using
      (hh' (γ s) (convex_comb_pos ha hb (huI ▸ hs))).comp s (hγ_d s))
    (ContinuousOn.intervalIntegrable (by rw [huI]; exact fun s hs ↦
      (hG_d hs).continuousAt.continuousWithinAt.const_mul (b - a)))
  have hcomp : ContinuousOn (fun s ↦ h'' (γ s)) (uIcc 0 1) :=
    hh''_cont.comp (by fun_prop) fun s hs ↦ convex_comb_pos ha hb (huI ▸ hs)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun t : ℝ ↦ 1 - t) (u' := fun _ ↦ -1) (fun s _ ↦ ((hasDerivAt_const s (1 : ℝ)).sub
      (hasDerivAt_id s)).congr_deriv (by norm_num)) (fun s hs ↦ hG_d (huI ▸ hs))
    intervalIntegrable_const (hcomp.const_mul (b - a)).intervalIntegrable
  simp only [γ, zero_mul, sub_zero, one_mul, add_zero, sub_self, zero_add, mul_left_comm _
    (b - a), intervalIntegral.integral_const_mul, neg_one_mul, intervalIntegral.integral_neg]
    at hftc hibp
  exact ⟨((continuousOn_const.sub continuousOn_id).mul hcomp).intervalIntegrable, by nlinarith⟩

-- ## Skew Kernel Calculus

private noncomputable def skewKernel (α lam q r : ℝ) : ℝ := r * Real.log (r / fInterp lam α r q)
private noncomputable def skewDenom (α lam q r : ℝ) : ℝ :=
  (1 - lam) * r ^ ((1 - α) / 2) + lam * q ^ ((1 - α) / 2)
private noncomputable def skewTheta (α lam q r : ℝ) : ℝ :=
  (1 - lam) * r ^ ((1 - α) / 2) / skewDenom α lam q r
private noncomputable def skewWeight (α lam q r : ℝ) : ℝ :=
  (1 - skewTheta α lam q r) * (1 - ((1 - α) / 2) * skewTheta α lam q r)
private noncomputable def skewDeriv1 (α lam q r : ℝ) : ℝ :=
  Real.log (r / fInterp lam α r q) + 1 - skewTheta α lam q r
private noncomputable def skewDeriv2 (α lam q r : ℝ) : ℝ := skewWeight α lam q r / r

private theorem skewDenom_pos {α lam q r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : 0 < skewDenom α lam q r := (eq_or_lt_of_le hlam.1).elim
  (fun h0 ↦ by simpa [skewDenom, ← h0] using rpow_pos_of_pos hr _) fun hp ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hlam.2) (rpow_pos_of_pos hr _).le)
      (mul_pos hp (rpow_pos_of_pos hq _))

private theorem skewTheta_mem_Icc {α lam q r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : skewTheta α lam q r ∈ Icc (0 : ℝ) 1 :=
  have hD := skewDenom_pos (α := α) hlam hq hr
  ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) (rpow_pos_of_pos hr _).le) hD.le,
    (div_le_one hD).mpr <| by
      dsimp only [skewDenom]; linarith [mul_nonneg hlam.1 (rpow_pos_of_pos hq ((1 - α) / 2)).le]⟩

private theorem one_sub_skewTheta {α lam q r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : 1 - skewTheta α lam q r = lam * q ^ ((1 - α) / 2) / skewDenom α lam q r := by
  have hD := (skewDenom_pos (α := α) hlam hq hr).ne'; dsimp only [skewDenom] at hD
  rw [skewTheta, skewDenom]; field_simp [hD]; ring

private theorem one_sub_skewTheta_pos {α lam q r : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : 0 < 1 - skewTheta α lam q r :=
  (one_sub_skewTheta ⟨hlam.1.le, hlam.2⟩ hq hr).symm ▸
    div_pos (mul_pos hlam.1 (rpow_pos_of_pos hq _)) (skewDenom_pos ⟨hlam.1.le, hlam.2⟩ hq hr)

private theorem skewWeight_nonneg {α lam q r : ℝ} (hα : -1 ≤ α) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hq : 0 < q) (hr : 0 < r) : 0 ≤ skewWeight α lam q r :=
  have hθ := skewTheta_mem_Icc (α := α) hlam hq hr
  mul_nonneg (sub_nonneg.mpr hθ.2) (by nlinarith [hθ.1, hθ.2])

private theorem div_skewWeight_le {α lam q r : ℝ} (hα : α ∈ Icc (1 : ℝ) 3)
    (hlam : lam ∈ Ioc (0 : ℝ) 1) (hq : 0 < q) (hr : 0 < r) :
    r / skewWeight α lam q r ≤ (1 + ((1 - lam) / lam) * (1 + (1 - α) / 2)) * r +
      ((1 - lam) / lam) * (-((1 - α) / 2)) * q := by
  let u : ℝ := (1 - α) / 2; have hθ := skewTheta_mem_Icc (α := α) ⟨hlam.1.le, hlam.2⟩ hq hr
  have h1θ := one_sub_skewTheta_pos (α := α) hlam hq hr
  have hw : 1 - skewTheta α lam q r ≤ skewWeight α lam q r :=
    le_mul_of_one_le_right h1θ.le (by nlinarith [hα.1, hθ.1])
  have hy : r ^ (1 + u) * q ^ (-u) ≤ (1 + u) * r + (-u) * q := geom_mean_le_arith_mean2_weighted
    (by change 0 ≤ 1 + (1 - α) / 2; linarith [hα.2])
    (by change 0 ≤ -((1 - α) / 2); linarith [hα.1]) hr.le hq.le (by ring)
  have h1 : r / (1 - skewTheta α lam q r) = r + ((1 - lam) / lam) * (r ^ (1 + u) * q ^ (-u)) := by
    rw [one_sub_skewTheta ⟨hlam.1.le, hlam.2⟩ hq hr, div_div_eq_mul_div, skewDenom, rpow_add hr,
      rpow_one, rpow_neg hq.le]; field_simp [(rpow_pos_of_pos hq u).ne', hlam.1.ne']; ring
  dsimp [u] at h1 hy; linarith [div_le_div_of_nonneg_left hr.le h1θ hw,
    mul_le_mul_of_nonneg_left hy (div_nonneg (sub_nonneg.mpr hlam.2) hlam.1.le)]

private theorem hasDerivAt_skewDenom {α lam q r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : HasDerivAt (skewDenom α lam q)
      (((1 - α) / 2) * skewTheta α lam q r * skewDenom α lam q r / r) r := by
  refine (((hasDerivAt_rpow_const (p := (1 - α) / 2) (Or.inl hr.ne')).const_mul (1 - lam)
    ).add_const _).congr_deriv ?_
  have hD := (skewDenom_pos (α := α) hlam hq hr).ne'
  simp only [skewTheta, skewDenom, rpow_sub hr, rpow_one] at hD ⊢; field_simp [hr.ne', hD]

private theorem hasDerivAt_skewRatio {α lam q r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : HasDerivAt (fun x ↦ Real.log (x / fInterp lam α x q))
      ((1 - skewTheta α lam q r) / r) r := by
  by_cases h1 : α = 1
  · subst h1; refine (((hasDerivAt_log hr.ne').sub_const (Real.log q)).const_mul lam
      |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun x hx ↦ by
        rw [fInterp_one, log_div hx.ne' (exp_pos _).ne', log_exp]; ring)).congr_deriv
      (by simp [skewTheta, skewDenom]; ring)
  · let u := (1 - α) / 2; have hu : u ≠ 0 := fun h ↦ h1 (by change (1 - α) / 2 = 0 at h; linarith)
    have hD := (skewDenom_pos (α := α) hlam hq hr).ne'
    refine (((hasDerivAt_log hr.ne').sub (((hasDerivAt_skewDenom hlam hq hr).log hD).const_mul
      u⁻¹)).congr_deriv (by dsimp [u]; field_simp [hu, hr.ne', hD])).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun x hx ↦ by
        have hDx := skewDenom_pos (α := α) hlam hq hx; dsimp only [Pi.sub_apply]
        rw [fInterp_def, fMeanGen_of_ne_one h1, fMeanGen_of_ne_one h1, fMeanGenInv_of_ne_one h1,
          show (2 : ℝ) / (1 - α) = u⁻¹ by dsimp [u]; rw [inv_div]]
        change Real.log (x / skewDenom α lam q x ^ u⁻¹) = _
        rw [log_div hx.ne' (rpow_pos_of_pos hDx u⁻¹).ne', log_rpow hDx])

private theorem hasDerivAt_skewTheta {α lam q r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : HasDerivAt (skewTheta α lam q)
      ((1 - skewTheta α lam q r) * ((1 - α) / 2) * skewTheta α lam q r / r) r := by
  have hD := (skewDenom_pos (α := α) hlam hq hr).ne'
  refine ((((hasDerivAt_skewDenom hlam hq hr).inv hD).const_mul (-(lam * q ^ ((1 - α) / 2)))
    ).const_add 1 |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr)
      fun x hx ↦ by
        have h1x := one_sub_skewTheta (α := α) hlam hq hx
        simp only [Pi.inv_apply, div_eq_mul_inv] at h1x ⊢; linarith)).congr_deriv
    (by rw [one_sub_skewTheta hlam hq hr]; field_simp [hD, hr.ne'])

private theorem hasDerivAt_skewKernel {α lam q r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : HasDerivAt (skewKernel α lam q) (skewDeriv1 α lam q r) r :=
  ((hasDerivAt_id r).mul (hasDerivAt_skewRatio hlam hq hr)).congr_deriv
    (by simp only [id_eq, skewDeriv1]; field_simp [hr.ne']; ring)

private theorem hasDerivAt_skewDeriv1 {α lam q r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hr : 0 < r) : HasDerivAt (skewDeriv1 α lam q) (skewDeriv2 α lam q r) r :=
  (((hasDerivAt_skewRatio hlam hq hr).add_const 1).sub (hasDerivAt_skewTheta hlam hq hr)
    ).congr_deriv (by simp only [skewDeriv2, skewWeight]; field_simp [hr.ne'])

private theorem continuousOn_skewDeriv2 (α lam q : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hq : 0 < q) : ContinuousOn (skewDeriv2 α lam q) (Ioi 0) :=
  have hrp : ContinuousOn (fun r : ℝ ↦ (1 - lam) * r ^ ((1 - α) / 2)) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))
  have hθ := hrp.div (hrp.add continuousOn_const) fun _ hr ↦ (skewDenom_pos hlam hq hr).ne'
  ((continuousOn_const.sub hθ).mul (continuousOn_const.sub (continuousOn_const.mul hθ))).div
    continuousOn_id fun _ hx ↦ ne_of_gt hx

-- ## Universal Convexity

private theorem convexOn_skewKernel {α lam q : ℝ} (hα : -1 ≤ α) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hq : 0 < q) : ConvexOn ℝ (Ioi 0) (skewKernel α lam q) :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (fun _ hr ↦ (hasDerivAt_skewKernel hlam hq hr).continuousAt.continuousWithinAt)
    (fun _ hr ↦ (hasDerivAt_skewKernel hlam hq (interior_subset hr)).hasDerivWithinAt)
    (fun _ hr ↦ (hasDerivAt_skewDeriv1 hlam hq (interior_subset hr)).hasDerivWithinAt)
    fun _ hr ↦ div_nonneg (skewWeight_nonneg hα hlam hq (interior_subset hr))
      (interior_subset hr).le

private theorem aestronglyMeasurable_integrand {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α lam : ℝ) (p q : PosProbDensity μ) :
    AEStronglyMeasurable (alphaGeodesicSkewIntegrand α lam p q) μ := by
  have hp := p.integrable.aemeasurable; have hq := q.integrable.aemeasurable
  have hf : AEMeasurable (fun x ↦ fInterp lam α (p x) (q x)) μ := by
    by_cases h1 : α = 1
    · exact (measurable_exp.comp_aemeasurable (((measurable_log.comp_aemeasurable hp).const_mul
        (1 - lam)).add ((measurable_log.comp_aemeasurable hq).const_mul lam))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [h1, fInterp_one])
    · exact ((((hp.pow_const ((1 - α) / 2)).const_mul (1 - lam)).add ((hq.pow_const
        ((1 - α) / 2)).const_mul lam)).pow_const (2 / (1 - α))).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; rw [fInterp_def,
          fMeanGen_of_ne_one h1, fMeanGen_of_ne_one h1, fMeanGenInv_of_ne_one h1])
  exact (hp.mul (measurable_log.comp_aemeasurable (hp.div hf))).aestronglyMeasurable.congr
    (Filter.Eventually.of_forall fun x ↦ (alphaGeodesicSkewIntegrand_apply α lam p q x).symm)

private theorem integrable_alphaGeodesicSkewIntegrand_mix {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {α lam : ℝ} (hα : -1 ≤ α) (hlam : lam ∈ Icc (0 : ℝ) 1)
    {p₀ p₁ q : PosProbDensity μ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hi₀ : Integrable (alphaGeodesicSkewIntegrand α lam p₀ q) μ)
    (hi₁ : Integrable (alphaGeodesicSkewIntegrand α lam p₁ q) μ) :
    Integrable (alphaGeodesicSkewIntegrand α lam (p₀.mix t ht p₁) q) μ := by
  let pt := p₀.mix t ht p₁
  refine ((integrable_mul_log_div_max pt q).abs.add ((hi₀.const_mul (1 - t)).add
    (hi₁.const_mul t)).abs).mono' (aestronglyMeasurable_integrand α lam pt q)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hlow := (alphaGeodesicSkewIntegrand_bounds hlam (α := α) pt.pos q.pos x).1
  have hcvx := (convexOn_skewKernel hα hlam (q.pos x)).2 (p₀.pos x) (p₁.pos x)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul, skewKernel, ← PosProbDensity.mix_apply ht p₀ p₁ x] at hcvx
  simp only [Pi.add_apply, alphaGeodesicSkewIntegrand_apply, norm_eq_abs, abs_le] at hlow ⊢
  set L := pt x * Real.log (pt x / max (pt x) (q x))
  set R := (1 - t) * (p₀ x * Real.log (p₀ x / fInterp lam α (p₀ x) (q x))) +
    t * (p₁ x * Real.log (p₁ x / fInterp lam α (p₁ x) (q x)))
  exact ⟨by linarith [neg_abs_le L, abs_nonneg R], by linarith [abs_nonneg L, le_abs_self R]⟩

/-- Universal convexity of `alphaGeodesicSkewDiv` for $\alpha \ge -1, \lambda \in [0, 1]$ under
integrability (`preprint.tex` Thm. 3.1, generalized to all $\alpha \ge -1, \lambda \in [0, 1]$). -/
theorem alphaGeodesicSkewDiv_convex_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {α lam : ℝ} (hα : -1 ≤ α) (hlam : lam ∈ Icc (0 : ℝ) 1)
    {p₀ p₁ q : PosProbDensity μ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hi₀ : Integrable (alphaGeodesicSkewIntegrand α lam p₀ q) μ)
    (hi₁ : Integrable (alphaGeodesicSkewIntegrand α lam p₁ q) μ) :
    alphaGeodesicSkewDiv α lam (p₀.mix t ht p₁) q ≤
      (1 - t) * alphaGeodesicSkewDiv α lam p₀ q + t * alphaGeodesicSkewDiv α lam p₁ q := by
  simp only [alphaGeodesicSkewDiv_eq_integral_integrand]
  refine (integral_mono (integrable_alphaGeodesicSkewIntegrand_mix hα hlam ht hi₀ hi₁)
    ((hi₀.const_mul (1 - t)).add (hi₁.const_mul t)) fun x ↦ by
      simpa [skewKernel, alphaGeodesicSkewIntegrand_apply, PosProbDensity.mix_apply] using
        (convexOn_skewKernel hα hlam (q.pos x)).2 (p₀.pos x) (p₁.pos x) (sub_nonneg.mpr ht.2) ht.1
          (by ring)).trans_eq (by dsimp only [Pi.add_apply]; rw [integral_add (hi₀.const_mul _)
            (hi₁.const_mul _), integral_const_mul, integral_const_mul])

/-- Universal convexity of `alphaGeodesicSkewDiv` for $\alpha \ge -1, \lambda \in [0, 1]$ when
$D_{\mathrm{KL}}[p_0 \Vert q] < \infty$ and $D_{\mathrm{KL}}[p_1 \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_convex {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α lam : ℝ} (hα : -1 ≤ α) (hlam : lam ∈ Icc (0 : ℝ) 1)
    {p₀ p₁ q : PosProbDensity μ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hfin₀ : klDivergence p₀.toNonneg q ≠ ∞) (hfin₁ : klDivergence p₁.toNonneg q ≠ ∞) :
    alphaGeodesicSkewDiv α lam (p₀.mix t ht p₁) q ≤
      (1 - t) * alphaGeodesicSkewDiv α lam p₀ q + t * alphaGeodesicSkewDiv α lam p₁ q :=
  alphaGeodesicSkewDiv_convex_of_integrable hα hlam ht
    (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α hlam hfin₀)
    (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α hlam hfin₁)

/-- Unconditional convexity of `alphaGeodesicSkewDiv` for $\alpha \in [-1, 1)$ and
$\lambda \in [0, 1)$ without KL-finiteness assumptions. -/
theorem alphaGeodesicSkewDiv_convex_of_lt_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α lam : ℝ} (hα : -1 ≤ α) (hα1 : α < 1) (hlam : lam ∈ Ico (0 : ℝ) 1)
    (p₀ p₁ q : PosProbDensity μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    alphaGeodesicSkewDiv α lam (p₀.mix t ht p₁) q ≤
      (1 - t) * alphaGeodesicSkewDiv α lam p₀ q + t * alphaGeodesicSkewDiv α lam p₁ q :=
  alphaGeodesicSkewDiv_convex_of_integrable hα ⟨hlam.1, hlam.2.le⟩ ht
    (integrable_alphaGeodesicSkewIntegrand_of_lt_one hα1 hlam p₀ q)
    (integrable_alphaGeodesicSkewIntegrand_of_lt_one hα1 hlam p₁ q)

-- ## Sharp Strong Convexity

private theorem integral_sq_mul_skewDeriv2_ge {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α lam : ℝ} (hα : α ∈ Icc (1 : ℝ) 3) (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (p₀ p₁ q : PosProbDensity μ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun x ↦ (p₁ x - p₀ x) ^ 2 * skewDeriv2 α lam (q x) ((1 - u) * p₀ x + u * p₁ x))
      μ ∧ lam * tvDist p₁.toMeasure p₀.toMeasure ^ 2 ≤
        ∫ x, (p₁ x - p₀ x) ^ 2 * skewDeriv2 α lam (q x) ((1 - u) * p₀ x + u * p₁ x) ∂μ := by
  let p := p₀.mix u ⟨hu.1.le, hu.2.le⟩ p₁
  have hp_eq (x : X) : p x = (1 - u) * p₀ x + u * p₁ x :=
    PosProbDensity.mix_apply ⟨hu.1.le, hu.2.le⟩ p₀ p₁ x
  simp_rw [← hp_eq]; have hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  let m : ℝ := min u (1 - u); have hm_pos : 0 < m := lt_min hu.1 (sub_pos.mpr hu.2)
  have hθ (x : X) := skewTheta_mem_Icc (α := α) hlam' (q.pos x) (p.pos x)
  have hw_pos (x : X) : 0 < skewWeight α lam (q x) (p x) :=
    mul_pos (one_sub_skewTheta_pos hlam (q.pos x) (p.pos x)) (by nlinarith [hα.1, (hθ x).1])
  let f (x : X) := (p₁ x - p₀ x) ^ 2 * skewDeriv2 α lam (q x) (p x)
  let g (x : X) := p x / skewWeight α lam (q x) (p x)
  have hf_nn (x : X) : 0 ≤ f x := mul_nonneg (sq_nonneg _) (div_nonneg (hw_pos x).le (p.pos x).le)
  have hw_aem : AEMeasurable (fun x ↦ skewWeight α lam (q x) (p x)) μ :=
    let hp := (p.integrable.aemeasurable.pow_const ((1 - α) / 2)).const_mul (1 - lam)
    let hθa := hp.div (hp.add ((q.integrable.aemeasurable.pow_const _).const_mul lam))
    (aemeasurable_const.sub hθa).mul (aemeasurable_const.sub (hθa.const_mul _))
  have hft_int : Integrable f μ := ((p₀.integrable.add p₁.integrable).const_mul (2 * m⁻¹)).mono'
    (((p₁.integrable.sub p₀.integrable).aemeasurable.pow_const 2).mul
      (hw_aem.div p.integrable.aemeasurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      have hm_le' : p₀ x + p₁ x ≤ m⁻¹ * p x := (le_inv_mul_iff₀ hm_pos).mpr <| by
        rw [hp_eq]
        nlinarith [min_le_right u (1 - u), min_le_left u (1 - u), p₀.nonneg x, p₁.nonneg x]
      have hw_le : skewWeight α lam (q x) (p x) ≤ 2 := (mul_le_mul (sub_le_self 1 (hθ x).1)
        (by nlinarith [hα.1, hα.2, (hθ x).1, (hθ x).2]) (by nlinarith [hα.1, (hθ x).1])
        zero_le_one : skewWeight α lam (q x) (p x) ≤ 1 * 2).trans_eq (one_mul 2)
      rw [norm_eq_abs, abs_of_nonneg (hf_nn x)]; dsimp only [f, skewDeriv2, Pi.add_apply]
      rw [← mul_div_assoc, div_le_iff₀ (p.pos x)]
      nlinarith [mul_le_mul (by nlinarith [p₀.nonneg x, p₁.nonneg x] : (p₁ x - p₀ x) ^ 2 ≤
        (p₀ x + p₁ x) ^ 2) hw_le (hw_pos x).le (sq_nonneg _), hm_le', p₀.nonneg x, p₁.nonneg x])
  let A := 1 + ((1 - lam) / lam) * (1 + (1 - α) / 2)
  let B := ((1 - lam) / lam) * (-((1 - α) / 2))
  have hg_dom : Integrable (fun x ↦ A * p x + B * q x) μ :=
    (p.integrable.const_mul A).add (q.integrable.const_mul B)
  have hg_int : Integrable g μ := hg_dom.mono' (p.integrable.aemeasurable.div
    hw_aem).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_eq_abs, abs_of_nonneg (div_nonneg (p.pos x).le (hw_pos x).le)]
      exact div_skewWeight_le hα hlam (q.pos x) (p.pos x))
  have hg_bound : ∫ x, g x ∂μ ≤ lam⁻¹ := ((integral_mono hg_int hg_dom fun x ↦
    div_skewWeight_le hα hlam (q.pos x) (p.pos x)).trans_eq <| by
      rw [integral_add (p.integrable.const_mul A) (q.integrable.const_mul B), integral_const_mul,
        integral_const_mul, p.integral_eq_one, q.integral_eq_one]).trans_eq
    (by dsimp [A, B]; field_simp [hlam.1.ne']; ring)
  have hprod (x : X) : √(f x * g x) = |p₁ x - p₀ x| := by
    rw [show f x * g x = (p₁ x - p₀ x) ^ 2 by dsimp only [f, g, skewDeriv2]; field_simp
      [(hw_pos x).ne', (p.pos x).ne'], sqrt_sq_eq_abs]
  have hcs := sq_integral_sqrt_mul_le hf_nn (fun x ↦ div_nonneg (p.pos x).le (hw_pos x).le)
    hft_int hg_int ((p₁.integrable.sub p₀.integrable).abs.congr
      (Filter.Eventually.of_forall fun x ↦ (hprod x).symm))
  exact ⟨hft_int, by
    rw [PosProbDensity.tvDist_toMeasure_eq_integral,
      ← integral_congr_ae (Filter.Eventually.of_forall hprod)]
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hg_bound
      (integral_nonneg hf_nn))) hlam.1.le).trans_eq
      (by rw [mul_left_comm, mul_inv_cancel₀ hlam.1.ne', mul_one])⟩

private noncomputable def taylorMixKernel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α lam t : ℝ) (p₀ p₁ q : PosProbDensity μ) (x : X) (s : ℝ) : ℝ := t * (1 - t) * (1 - s) *
  (p₁ x - p₀ x) ^ 2 * (t * skewDeriv2 α lam (q x) ((1 - (1 - s) * t) * p₀ x +
    ((1 - s) * t) * p₁ x) + (1 - t) * skewDeriv2 α lam (q x) ((1 - ((1 - s) * t + s)) * p₀ x +
      ((1 - s) * t + s) * p₁ x))

private theorem aemeasurable_taylorMixKernel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α lam t : ℝ) (p₀ p₁ q : PosProbDensity μ) : AEMeasurable
      (Function.uncurry fun x s ↦ ENNReal.ofReal (taylorMixKernel α lam t p₀ p₁ q x s))
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have hp₀ := p₀.integrable.aemeasurable.comp_fst (ν := ν)
  have hp₁ := p₁.integrable.aemeasurable.comp_fst (ν := ν)
  let mixf (f : ℝ → ℝ) (hf : Continuous f) : AEMeasurable (fun z : X × ℝ ↦
      skewDeriv2 α lam (q z.1) ((1 - f z.2) * p₀ z.1 + f z.2 * p₁ z.1)) (μ.prod ν) :=
    let mf := (hf.measurable.comp measurable_snd).aemeasurable (μ := μ.prod ν)
    let r := ((aemeasurable_const.sub mf).mul hp₀).add (mf.mul hp₁)
    let hrp := (r.pow_const ((1 - α) / 2)).const_mul (1 - lam)
    let hθ := hrp.div (hrp.add ((q.integrable.aemeasurable.comp_fst.pow_const _).const_mul lam))
    ((aemeasurable_const.sub hθ).mul (aemeasurable_const.sub (hθ.const_mul _))).div r
  exact ((((by fun_prop : Continuous fun s : ℝ ↦ t * (1 - t) * (1 - s)).measurable.comp
    measurable_snd).aemeasurable.mul ((hp₁.sub hp₀).pow_const 2)).mul
    (((mixf (fun s ↦ (1 - s) * t) (by fun_prop)).const_mul t).add
      ((mixf (fun s ↦ (1 - s) * t + s) (by fun_prop)).const_mul (1 - t)))).ennreal_ofReal

private theorem delta_eq_integral_taylorMixKernel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (p₀ p₁ q : PosProbDensity μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : X) :
    IntegrableOn (taylorMixKernel α lam t p₀ p₁ q x) (Ioc (0 : ℝ) 1) volume ∧
      (1 - t) * alphaGeodesicSkewIntegrand α lam p₀ q x +
          t * alphaGeodesicSkewIntegrand α lam p₁ q x -
          alphaGeodesicSkewIntegrand α lam (p₀.mix t ht p₁) q x =
        ∫ s in (0 : ℝ)..1, taylorMixKernel α lam t p₀ p₁ q x s := by
  let pt := p₀.mix t ht p₁; let ϕ := skewKernel α lam (q x)
  have htay {b : ℝ} (hb : 0 < b) := taylor_order_two_integral (fun _ hr ↦ hasDerivAt_skewKernel
    hlam (q.pos x) hr) (fun _ hr ↦ hasDerivAt_skewDeriv1 hlam (q.pos x) hr)
    (continuousOn_skewDeriv2 α lam (q x) hlam (q.pos x)) (pt.pos x) hb
  have hd01 : p₀ x - pt x = -t * (p₁ x - p₀ x) ∧ p₁ x - pt x = (1 - t) * (p₁ x - p₀ x) := by
    simp only [pt, PosProbDensity.mix_apply]; constructor <;> ring
  have hmix {s : ℝ} : (1 - s) * pt x + s * p₀ x = (1 - (1 - s) * t) * p₀ x +
      ((1 - s) * t) * p₁ x ∧ (1 - s) * pt x + s * p₁ x =
        (1 - ((1 - s) * t + s)) * p₀ x + ((1 - s) * t + s) * p₁ x := by
    simp only [pt, PosProbDensity.mix_apply]; constructor <;> ring
  obtain ⟨hi0, ht0⟩ := htay (p₀.pos x); obtain ⟨hi1, ht1⟩ := htay (p₁.pos x)
  refine ⟨((hi0.const_mul ((1 - t) * (p₀ x - pt x) ^ 2)).add
      (hi1.const_mul (t * (p₁ x - pt x) ^ 2))).1.congr_fun (fun s _ ↦ by
        dsimp only [taylorMixKernel]; rw [← hmix.1, ← hmix.2, hd01.1, hd01.2]; ring)
      measurableSet_Ioc, ?_⟩
  rw [show (1 - t) * alphaGeodesicSkewIntegrand α lam p₀ q x + t * alphaGeodesicSkewIntegrand α
        lam p₁ q x - alphaGeodesicSkewIntegrand α lam pt q x = (1 - t) * (ϕ (p₀ x) - (ϕ (pt x) +
        skewDeriv1 α lam (q x) (pt x) * (p₀ x - pt x))) + t * (ϕ (p₁ x) - (ϕ (pt x) +
        skewDeriv1 α lam (q x) (pt x) * (p₁ x - pt x))) by
      simp only [ϕ, skewKernel, alphaGeodesicSkewIntegrand_apply]; rw [hd01.1, hd01.2]; ring,
    ht0, ht1, ← mul_assoc, ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _)]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [hd01.1, hd01.2, hmix.1, hmix.2]; dsimp only [taylorMixKernel]; ring

/-- Sharp $\lambda$-strong convexity of `alphaGeodesicSkewDiv` with respect to total variation
distance `tvDist` for $\alpha \in [1, 3]$ and $\lambda \in (0, 1]$ under integrability of the
endpoints (sharp correction of `preprint.tex` Theorem 3.1). -/
theorem alphaGeodesicSkewDiv_stronglyConvex_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {α lam : ℝ} (hα : α ∈ Icc (1 : ℝ) 3) (hlam : lam ∈ Ioc (0 : ℝ) 1)
    {p₀ p₁ q : PosProbDensity μ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hi₀ : Integrable (alphaGeodesicSkewIntegrand α lam p₀ q) μ)
    (hi₁ : Integrable (alphaGeodesicSkewIntegrand α lam p₁ q) μ) :
    (t * (1 - t) / 2) * lam * tvDist p₁.toMeasure p₀.toMeasure ^ 2 ≤
      (1 - t) * alphaGeodesicSkewDiv α lam p₀ q + t * alphaGeodesicSkewDiv α lam p₁ q -
        alphaGeodesicSkewDiv α lam (p₀.mix t ht p₁) q := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [show p₀.mix 0 ht p₁ = p₀ from PosProbDensity.ext (funext fun x ↦ by simp)]; simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [show p₀.mix 1 ht p₁ = p₁ from PosProbDensity.ext (funext fun x ↦ by simp)]; simp
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩; let pt := p₀.mix t ht p₁
  have hipt := integrable_alphaGeodesicSkewIntegrand_mix (by linarith [hα.1]) hlam' ht hi₀ hi₁
  let δ (x : X) := (1 - t) * alphaGeodesicSkewIntegrand α lam p₀ q x +
    t * alphaGeodesicSkewIntegrand α lam p₁ q x - alphaGeodesicSkewIntegrand α lam pt q x
  have hδ_int : Integrable δ μ := ((hi₀.const_mul (1 - t)).add (hi₁.const_mul t)).sub hipt
  have hΔ_eq : (1 - t) * alphaGeodesicSkewDiv α lam p₀ q + t * alphaGeodesicSkewDiv α lam p₁ q -
      alphaGeodesicSkewDiv α lam pt q = ∫ x, δ x ∂μ := by
    simp only [alphaGeodesicSkewDiv_eq_integral_integrand, ← integral_const_mul]
    rw [← integral_add (hi₀.const_mul _) (hi₁.const_mul _)]
    exact (integral_sub ((hi₀.const_mul _).add (hi₁.const_mul _)) hipt).symm
  let K := taylorMixKernel α lam t p₀ p₁ q
  have hK_nn (x : X) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ K x s :=
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have sd {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) := div_nonneg (skewWeight_nonneg (by linarith [hα.1])
      hlam' (q.pos x) (convex_comb_pos (p₀.pos x) (p₁.pos x) hu))
      (convex_comb_pos (p₀.pos x) (p₁.pos x) hu).le
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg ht0.le (sd ⟨by positivity,
      by nlinarith [hs.1, ht1]⟩)) (mul_nonneg h1t (sd ⟨by nlinarith [hs.1, hs.2, ht0],
        by nlinarith [hs.2, ht1]⟩)))
  have hdx (x : X) := delta_eq_integral_taylorMixKernel (α := α) hlam' p₀ p₁ q ht x
  have hδ_nn (x : X) : 0 ≤ δ x := by
    dsimp only [δ, pt]; rw [(hdx x).2, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hK_nn x ⟨hs.1.le, hs.2⟩
  have : SigmaFinite μ := sigmaFinite_of_posProbDensity p₀
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let c : ℝ := t * (1 - t) * lam * tvDist p₁.toMeasure p₀.toMeasure ^ 2
  have hc_nn : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg ht0.le h1t) hlam.1.le) (sq_nonneg _)
  have h_s_lower :
      ∀ᵐ s ∂ν, ENNReal.ofReal (c * (1 - s)) ≤ ∫⁻ x, ENNReal.ofReal (K x s) ∂μ := by
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [volume.ae_ne 1] with s hne hm
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩
    let u₀ := (1 - s) * t; let u₁ := (1 - s) * t + s
    obtain ⟨hI0i, hI0l⟩ := integral_sq_mul_skewDeriv2_ge hα hlam p₀ p₁ q
      (⟨mul_pos (sub_pos.mpr hs.2) ht0, by nlinarith [hs.1, ht0, ht1]⟩ : u₀ ∈ Ioo 0 1)
    obtain ⟨hI1i, hI1l⟩ := integral_sq_mul_skewDeriv2_ge hα hlam p₀ p₁ q
      (⟨by nlinarith [hs.1, hs.2, ht0], by nlinarith [hs.2, ht1]⟩ : u₁ ∈ Ioo 0 1)
    have hK_eq : (fun x ↦ K x s) = fun x ↦ (t * (1 - t) * (1 - s)) * (t * ((p₁ x - p₀ x) ^ 2 *
        skewDeriv2 α lam (q x) ((1 - u₀) * p₀ x + u₀ * p₁ x)) + (1 - t) * ((p₁ x - p₀ x) ^ 2 *
        skewDeriv2 α lam (q x) ((1 - u₁) * p₀ x + u₁ * p₁ x))) :=
      funext fun x ↦ by dsimp only [K, taylorMixKernel, u₀, u₁]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal (hK_eq ▸ ((hI0i.const_mul t).add
      (hI1i.const_mul (1 - t))).const_mul _) (Filter.Eventually.of_forall fun x ↦
        hK_nn x ⟨hs.1.le, hs.2.le⟩), hK_eq, integral_const_mul, integral_add (hI0i.const_mul t)
      (hI1i.const_mul (1 - t)), integral_const_mul, integral_const_mul]
    exact ENNReal.ofReal_le_ofReal <| (by dsimp [c]; ring : c * (1 - s) = (t * (1 - t) *
      (1 - s)) * (lam * tvDist p₁.toMeasure p₀.toMeasure ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left (by nlinarith [hI0l, hI1l, ht0.le, h1t])
        (mul_nonneg (mul_nonneg ht0.le h1t) (sub_nonneg.mpr hs.2.le)))
  have hlin_val : ∫ s in (0 : ℝ)..1, c * (1 - s) =
      (t * (1 - t) / 2) * lam * tvDist p₁.toMeasure p₀.toMeasure ^ 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ -((1 - s) ^ 2 / 2)) (f' := fun s ↦ 1 - s) (fun s _ ↦
        ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2 |>.div_const 2
          ).neg).congr_deriv (by norm_num; ring)) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_const_mul, h]; dsimp [c]; norm_num; ring
  rw [hΔ_eq]; refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hδ_nn)).mp ?_
  rw [← hlin_val, intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun s : ℝ ↦ c * (1 - s)).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        mul_nonneg hc_nn (sub_nonneg.mpr hs.2)),
    ofReal_integral_eq_lintegral_ofReal hδ_int (Filter.Eventually.of_forall hδ_nn),
    show (fun x ↦ ENNReal.ofReal (δ x)) = fun x ↦ ∫⁻ s, ENNReal.ofReal (K x s) ∂ν from
      funext fun x ↦ by dsimp only [δ, pt]; rw [(hdx x).2,
        intervalIntegral.integral_of_le zero_le_one, ← ofReal_integral_eq_lintegral_ofReal
        (hdx x).1 (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          hK_nn x ⟨hs.1.le, hs.2⟩)],
    lintegral_lintegral_swap (aemeasurable_taylorMixKernel α lam t p₀ p₁ q)]
  exact lintegral_mono_ae h_s_lower

/-- Sharp $\lambda$-strong convexity of `alphaGeodesicSkewDiv` w.r.t. `tvDist` for
$\alpha \in [1, 3]$ and $\lambda \in (0, 1]$ under KL-finiteness (`preprint.tex` Thm. 3.1). -/
theorem alphaGeodesicSkewDiv_stronglyConvex {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α lam : ℝ} (hα : α ∈ Icc (1 : ℝ) 3) (hlam : lam ∈ Ioc (0 : ℝ) 1)
    {p₀ p₁ q : PosProbDensity μ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hfin₀ : klDivergence p₀.toNonneg q ≠ ∞) (hfin₁ : klDivergence p₁.toNonneg q ≠ ∞) :
    (t * (1 - t) / 2) * lam * tvDist p₁.toMeasure p₀.toMeasure ^ 2 ≤
      (1 - t) * alphaGeodesicSkewDiv α lam p₀ q + t * alphaGeodesicSkewDiv α lam p₁ q -
        alphaGeodesicSkewDiv α lam (p₀.mix t ht p₁) q :=
  alphaGeodesicSkewDiv_stronglyConvex_of_integrable hα hlam ht
    (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α ⟨hlam.1.le, hlam.2⟩ hfin₀)
    (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α ⟨hlam.1.le, hlam.2⟩ hfin₁)

/-- Corollary ($\lambda = 1$): $1$-strong convexity of `klIntegral` w.r.t. `tvDist`. -/
theorem klIntegral_stronglyConvex {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p₀ p₁ q : PosProbDensity μ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hfin₀ : klDivergence p₀.toNonneg q ≠ ∞) (hfin₁ : klDivergence p₁.toNonneg q ≠ ∞) :
    (t * (1 - t) / 2) * tvDist p₁.toMeasure p₀.toMeasure ^ 2 ≤
      (1 - t) * klIntegral μ p₀ q + t * klIntegral μ p₁ q -
        klIntegral μ (p₀.mix t ht p₁) q := by
  simpa only [mul_one, alphaGeodesicSkewDiv_one_right] using alphaGeodesicSkewDiv_stronglyConvex
    (α := 1) (lam := 1) ⟨le_rfl, by norm_num⟩ ⟨zero_lt_one, le_rfl⟩ ht hfin₀ hfin₁

-- ## Sharpness Counterexamples

private theorem tvDist_boolPosDensity {w₀ w₁ : ℝ} (hw₀0 : 0 < w₀) (hw₀1 : w₀ < 1)
    (hw₁0 : 0 < w₁) (hw₁1 : w₁ < 1) : tvDist (boolPosDensity w₁ hw₁0 hw₁1).toMeasure
      (boolPosDensity w₀ hw₀0 hw₀1).toMeasure = 2 * |w₁ - w₀| := by
  rw [PosProbDensity.tvDist_toMeasure_eq_integral, integral_fintype Integrable.of_finite,
    Fintype.sum_bool]
  simp only [MeasurableSpace.measurableSet_top, count_real_singleton', boolPosDensity_apply,
    ↓reduceIte, smul_eq_mul, one_mul, Bool.false_eq_true, sub_sub_sub_cancel_left]
  rw [abs_sub_comm w₀ w₁]; ring

private theorem boolPosDensity_ne {w₀ w₁ : ℝ} (hw₀0 : 0 < w₀) (hw₀1 : w₀ < 1) (hw₁0 : 0 < w₁)
    (hw₁1 : w₁ < 1) (hne : w₀ ≠ w₁) : boolPosDensity w₀ hw₀0 hw₀1 ≠ boolPosDensity w₁ hw₁0 hw₁1 :=
  fun h ↦ hne (by simpa [boolPosDensity_apply] using congrArg (fun p ↦ p true) h)

private noncomputable def fin3Density (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    PosProbDensity (Measure.count : Measure (Fin 3)) :=
  finPosDensity (fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else 1 - a - b)
    (fun i ↦ by fin_cases i <;> norm_num <;> linarith) (by simp [Fin.sum_univ_three])

private theorem rpow_inv_min_bound (u A C : ℝ) (hu : 0 < u) (hA : 0 < A) (hC : 0 < C) :
    let x := (min (A ^ u) C) ^ u⁻¹; 0 < x ∧ x ^ u = min (A ^ u) C ∧ x ≤ A := by
  intro x; have hB := lt_min (rpow_pos_of_pos hA u) hC; have hx : 0 < x := rpow_pos_of_pos hB _
  have hxu : x ^ u = min (A ^ u) C := by
    dsimp [x]; rw [← rpow_mul hB.le, inv_mul_cancel₀ hu.ne', rpow_one]
  exact ⟨hx, hxu, (rpow_le_rpow_iff hx.le hA.le hu).mp (hxu.symm ▸ min_le_left _ _)⟩

private theorem skewKernel_sub_lin_bound {α lam q r u : ℝ} (hu_eq : u = (1 - α) / 2)
    (hα : α ≠ 1) (hlam : lam ∈ Ioo (0 : ℝ) 1) (hq : 0 < q) (hr : 0 < r) :
    (0 < u → r * (-u⁻¹ * Real.log (1 - lam)) - r * u⁻¹ * (lam * q ^ u / ((1 - lam) * r ^ u)) ≤
      skewKernel α lam q r ∧ skewKernel α lam q r ≤ r * (-u⁻¹ * Real.log (1 - lam))) ∧
    (u < 0 → r * (-u⁻¹ * Real.log (1 - lam)) ≤ skewKernel α lam q r ∧ skewKernel α lam q r ≤
      r * (-u⁻¹ * Real.log (1 - lam)) + r * (-u)⁻¹ * (lam * q ^ u / ((1 - lam) * r ^ u))) := by
  have hu : u ≠ 0 := fun h ↦ hα (by linarith); have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  let a := (1 - lam) * r ^ u; let b := lam * q ^ u
  have ha : 0 < a := mul_pos h1lam (rpow_pos_of_pos hr u)
  have hb : 0 ≤ b := mul_nonneg hlam.1.le (rpow_pos_of_pos hq u).le
  have hD : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
  have h0 := Real.log_nonneg ((one_le_div ha).mpr (le_add_of_nonneg_right hb))
  have h1 : Real.log ((a + b) / a) ≤ b / a :=
    (Real.log_le_sub_one_of_pos (div_pos hD ha)).trans_eq (by field_simp [ha.ne']; ring)
  have heq : skewKernel α lam q r = r * (-u⁻¹ * Real.log (1 - lam)) -
      r * u⁻¹ * Real.log ((a + b) / a) := by
    dsimp only [skewKernel, a, b]; rw [fInterp_def, fMeanGen_of_ne_one hα, fMeanGen_of_ne_one hα,
      fMeanGenInv_of_ne_one hα, show (2 : ℝ) / (1 - α) = u⁻¹ by rw [hu_eq, inv_div], ← hu_eq,
      Real.log_div hr.ne' (rpow_pos_of_pos hD u⁻¹).ne', Real.log_rpow hD,
      Real.log_div hD.ne' ha.ne', Real.log_mul h1lam.ne' (rpow_pos_of_pos hr u).ne',
      Real.log_rpow hr]; field_simp [hu]; ring
  refine ⟨fun hu_pos ↦ ?_, fun hu_neg ↦ ?_⟩
  · have hc := mul_nonneg hr.le (inv_nonneg.mpr hu_pos.le); rw [heq]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left h1 hc], by linarith [mul_nonneg hc h0]⟩
  · have hc := mul_nonneg hr.le (inv_nonneg.mpr (neg_pos.mpr hu_neg).le)
    rw [heq, show r * u⁻¹ * Real.log ((a + b) / a) = -(r * (-u)⁻¹ * Real.log ((a + b) / a)) by
      rw [inv_neg]; ring]
    exact ⟨by linarith [mul_nonneg hc h0], by linarith [mul_le_mul_of_nonneg_left h1 hc]⟩

private theorem exists_fin3_counterexample {α lam c a b q₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < 1) (hq₀ : 0 < q₀) (hq : q₀ + q₀ < 1) (hne : a ≠ b)
    (hlt : skewKernel α lam q₀ a + skewKernel α lam q₀ b -
        2 * skewKernel α lam q₀ ((a + b) / 2) < (b - a) ^ 2 * c / 2) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure (Fin 3)), p₀ ≠ p₁ ∧
      (1 - (2⁻¹ : ℝ)) * alphaGeodesicSkewDiv α lam p₀ q + 2⁻¹ * alphaGeodesicSkewDiv α lam p₁ q -
          alphaGeodesicSkewDiv α lam (p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁) q <
        ((2⁻¹ : ℝ) * (1 - 2⁻¹) / 2) * c * tvDist p₁.toMeasure p₀.toMeasure ^ 2 := by
  let p₀ := fin3Density a b ha hb hab; let p₁ := fin3Density b a hb ha (by linarith)
  let q := fin3Density q₀ q₀ hq₀ hq₀ hq
  refine ⟨p₀, p₁, q, fun h ↦ hne (by
    simpa [p₀, p₁, fin3Density, finPosDensity_apply] using congrArg (fun f ↦ f 0) h), ?_⟩
  have hfin3 (p : PosProbDensity (Measure.count : Measure (Fin 3))) : alphaGeodesicSkewDiv α lam
      p q = skewKernel α lam (q 0) (p 0) + skewKernel α lam (q 1) (p 1) +
        skewKernel α lam (q 2) (p 2) := by
    rw [alphaGeodesicSkewDiv_def, integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_three, skewKernel, add_assoc]
  have hm := PosProbDensity.mix_apply (⟨by norm_num, by norm_num⟩ : (2⁻¹ : ℝ) ∈ Icc 0 1) p₀ p₁
  rw [hfin3, hfin3, hfin3, hm 0, hm 1, hm 2, PosProbDensity.tvDist_toMeasure_eq_integral,
    integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp only [p₀, p₁, q, fin3Density, finPosDensity_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    MeasurableSpace.measurableSet_top, count_real_singleton', smul_eq_mul, one_mul]
  rw [abs_sub_comm a b, show (1 - b - a - (1 - a - b) : ℝ) = 0 by ring, abs_zero,
    show |b - a| + |b - a| + 0 = 2 * |b - a| by ring, mul_pow, sq_abs]
  ring_nf at hlt ⊢; linarith

private theorem not_uniform_strongConvex_zero_fin3 (α c : ℝ) (hc : 0 < c) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure (Fin 3)), p₀ ≠ p₁ ∧
      (1 - (2⁻¹ : ℝ)) * alphaGeodesicSkewDiv α 0 p₀ q + 2⁻¹ * alphaGeodesicSkewDiv α 0 p₁ q -
          alphaGeodesicSkewDiv α 0 (p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁) q <
        ((2⁻¹ : ℝ) * (1 - 2⁻¹) / 2) * c * tvDist p₁.toMeasure p₀.toMeasure ^ 2 :=
  have hz {r : ℝ} (hr : 0 < r) : skewKernel α 0 (1 / 3) r = 0 := by
    simp [skewKernel, fInterp_zero_left α hr]
  exists_fin3_counterexample (a := 1 / 4) (b := 1 / 2) (q₀ := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hz (by norm_num), hz (by norm_num), hz (by norm_num)]; norm_num; positivity)

/-- Erratum 1 ($\lambda = 0$, `preprint.tex` lines 724–782): $D_{\mathrm{GS}}^{(\alpha, 0)} = 0$,
so strong convexity fails for every $\alpha \in \mathbb{R}$ and $c > 0$. -/
theorem not_strongConvex_zero_right (α : ℝ) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure Bool), p₀ ≠ p₁ ∧
      ∀ {c : ℝ}, 0 < c → ∀ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1),
        (1 - t) * alphaGeodesicSkewDiv α 0 p₀ q + t * alphaGeodesicSkewDiv α 0 p₁ q -
            alphaGeodesicSkewDiv α 0 (p₀.mix t ⟨ht.1.le, ht.2.le⟩ p₁) q <
          (t * (1 - t) / 2) * c * tvDist p₁.toMeasure p₀.toMeasure ^ 2 := by
  refine ⟨boolPosDensity (1 / 4) (by norm_num) (by norm_num), boolPosDensity (3 / 4) (by norm_num)
    (by norm_num), boolPosDensity (1 / 2) (by norm_num) (by norm_num),
    boolPosDensity_ne _ _ _ _ (by norm_num), fun {c} hc {t} ht ↦ ?_⟩
  simp only [alphaGeodesicSkewDiv_zero_right, mul_zero, add_zero, sub_zero, tvDist_boolPosDensity]
  norm_num; exact mul_pos (div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) two_pos) hc

/-- Sharpness of modulus $\lambda$ at $\alpha = 1$: for $\lambda \in [0, 1]$ and $c > \lambda$,
$c$-strong convexity fails for $D_{\mathrm{GS}}^{(1, \lambda)}$. -/
theorem not_strongConvex_gt_lam_at_one {lam c : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hc : lam < c) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure Bool), p₀ ≠ p₁ ∧
      (1 - (2⁻¹ : ℝ)) * alphaGeodesicSkewDiv 1 lam p₀ q + 2⁻¹ * alphaGeodesicSkewDiv 1 lam p₁ q -
          alphaGeodesicSkewDiv 1 lam (p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁) q <
        ((2⁻¹ : ℝ) * (1 - 2⁻¹) / 2) * c * tvDist p₁.toMeasure p₀.toMeasure ^ 2 := by
  let d := min (1 / 8 : ℝ) ((c - lam) / (4 * (lam + c))); have hd8 : d ≤ 1 / 8 := min_le_left _ _
  have hd_pos : 0 < d := lt_min (by norm_num) (div_pos (sub_pos.mpr hc) (by linarith [hlam.1]))
  let p₀ := boolPosDensity (1 / 2 - d) (by linarith) (by linarith)
  let p₁ := boolPosDensity (1 / 2 + d) (by linarith) (by linarith)
  let q := boolPosDensity (1 / 2) (by norm_num) (by norm_num)
  refine ⟨p₀, p₁, q, boolPosDensity_ne _ _ _ _ (by linarith), ?_⟩
  have hmix : p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁ = q := PosProbDensity.ext <| funext
    fun b ↦ (PosProbDensity.mix_apply _ p₀ p₁ b).trans
      (by cases b <;> simp [p₀, p₁, q, boolPosDensity_apply] <;> ring)
  have hkl0 : klIntegral Measure.count p₀ q = (1 / 2 - d) * Real.log (1 - 2 * d) +
      (1 / 2 + d) * Real.log (1 + 2 * d) := by
    rw [klIntegral_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [p₀, q, boolPosDensity_apply]; norm_num; ring_nf
  have hkl1 : klIntegral Measure.count p₁ q = klIntegral Measure.count p₀ q := by
    rw [hkl0, klIntegral_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [p₁, q, boolPosDensity_apply]; norm_num; ring_nf
  have h1m : 0 < 1 - 2 * d := (by linarith); have h1p : 0 < 1 + 2 * d := (by linarith)
  have hkl_le : klIntegral Measure.count p₀ q ≤ 2 * d ^ 2 * ((1 + 2 * d) / (1 - 2 * d)) := by
    have h1 := log_le_sub_one_of_pos (mul_pos h1m h1p); rw [log_mul h1m.ne' h1p.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h1p h1m)) hd_pos.le
    rw [log_div h1p.ne' h1m.ne'] at h2; rw [hkl0]
    linarith [show (1 / 2 : ℝ) * ((1 - 2 * d) * (1 + 2 * d) - 1) + d * ((1 + 2 * d) / (1 - 2 * d)
      - 1) = 2 * d ^ 2 * ((1 + 2 * d) / (1 - 2 * d)) by field_simp [h1m.ne']; ring]
  have hstrict : lam * ((1 + 2 * d) / (1 - 2 * d)) < c := by
    rw [← mul_div_assoc, div_lt_iff₀ h1m]
    linarith [(le_div_iff₀ (by linarith [hlam.1] : 0 < 4 * (lam + c))).mp
      (min_le_right (1 / 8 : ℝ) ((c - lam) / (4 * (lam + c))))]
  rw [alphaGeodesicSkewDiv_one_left, alphaGeodesicSkewDiv_one_left, hmix,
    alphaGeodesicSkewDiv_self, sub_zero, hkl1, tvDist_boolPosDensity,
    show (1 / 2 + d) - (1 / 2 - d) = 2 * d by ring, abs_of_pos (by linarith),
    show ((2⁻¹ : ℝ) * (1 - 2⁻¹) / 2) * c * (2 * (2 * d)) ^ 2 = c * (2 * d ^ 2) by ring]
  linarith [(mul_le_mul_of_nonneg_left hkl_le hlam.1).trans_lt (lt_of_eq_of_lt (by ring)
    (mul_lt_mul_of_pos_right hstrict (mul_pos two_pos (sq_pos_of_pos hd_pos))))]

/-- Erratum 2 (modulus $1$ fails for $\lambda \in [0, 1)$, `preprint.tex` lines 766–781). -/
theorem not_strongConvex_modulus_one {lam : ℝ} (hlam : lam ∈ Ico (0 : ℝ) 1) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure Bool), p₀ ≠ p₁ ∧
      (1 - (2⁻¹ : ℝ)) * alphaGeodesicSkewDiv 1 lam p₀ q + 2⁻¹ * alphaGeodesicSkewDiv 1 lam p₁ q -
          alphaGeodesicSkewDiv 1 lam (p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁) q <
        ((2⁻¹ : ℝ) * (1 - 2⁻¹) / 2) * tvDist p₁.toMeasure p₀.toMeasure ^ 2 := by
  simpa only [mul_one] using not_strongConvex_gt_lam_at_one ⟨hlam.1, hlam.2.le⟩ hlam.2

/-- Erratum 3 ($\alpha < -1$, `preprint.tex` L724–782): not convex for $\lambda \in (0, 1)$. -/
theorem not_convex_of_lt_neg_one {α lam : ℝ} (hα : α < -1) (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure (Fin 3)), p₀ ≠ p₁ ∧
      (1 - (2⁻¹ : ℝ)) * alphaGeodesicSkewDiv α lam p₀ q + 2⁻¹ * alphaGeodesicSkewDiv α lam p₁ q <
        alphaGeodesicSkewDiv α lam (p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁) q := by
  let u : ℝ := (1 - α) / 2; have hu : 1 < u := by change 1 < (1 - α) / 2; linarith
  have hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.le⟩
  let R := (u - 1) * (1 - lam) * (1 / 4 : ℝ) ^ u / lam
  have hr_pos : 0 < R := div_pos (mul_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hlam.2))
    (rpow_pos_of_pos (by norm_num) _)) hlam.1
  let ε := (min ((1 / 4 : ℝ) ^ u) (R / 2)) ^ u⁻¹
  obtain ⟨hε_pos, hεu, _⟩ := rpow_inv_min_bound u (1 / 4) (R / 2) (by linarith) (by norm_num)
    (half_pos hr_pos)
  have hsc : StrictConcaveOn ℝ (Icc (1 / 4 : ℝ) (1 / 2)) (skewKernel α lam ε) := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) (fun r hr ↦ (hasDerivAt_skewKernel
      hlam' hε_pos (by linarith [hr.1])).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    have hr' : 0 < r := by linarith [hr.1]
    have hd1 : deriv (skewKernel α lam ε) =ᶠ[𝓝 r] skewDeriv1 α lam ε := Filter.eventually_of_mem
      (isOpen_Ioi.mem_nhds hr') fun y hy ↦ (hasDerivAt_skewKernel hlam' hε_pos hy).deriv
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd1.deriv_eq,
      (hasDerivAt_skewDeriv1 hlam' hε_pos hr').deriv, skewDeriv2, skewWeight]
    refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (one_sub_skewTheta_pos ⟨hlam.1, hlam.2.le⟩ hε_pos hr') ?_) hr'
    have hlt_main : lam * ε ^ u < (u - 1) * (1 - lam) * r ^ u :=
      ((by rw [hεu, mul_comm]; exact (lt_div_iff₀ hlam.1).mp ((min_le_right _ _).trans_lt
        (half_lt_self hr_pos)) : lam * ε ^ u < (u - 1) * (1 - lam) * (1 / 4) ^ u)).trans_le
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (by norm_num) hr.1 (by linarith))
          (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hlam.2.le)))
    rw [sub_lt_zero, ← show u = (1 - α) / 2 from rfl, skewTheta, mul_div_assoc',
      one_lt_div (skewDenom_pos (α := α) hlam' hε_pos hr')]
    dsimp only [skewDenom]; linarith
  simpa only [mul_zero, zero_mul, sub_lt_zero] using exists_fin3_counterexample (α := α)
    (lam := lam) (c := 0) (a := 1 / 4) (b := 1 / 2) (q₀ := ε) (by norm_num) (by norm_num)
    (by norm_num) hε_pos (by linarith) (by norm_num) (by
      have hmid := hsc.2 (by norm_num : (1 / 4 : ℝ) ∈ Icc _ _)
        (by norm_num : (1 / 2 : ℝ) ∈ Icc _ _) (by norm_num) (by norm_num : (0 : ℝ) < 2⁻¹)
        (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
      simp only [smul_eq_mul] at hmid; linarith)

/-- Erratum 3 concrete instance ($\alpha = -3$): $D_{\mathrm{GS}}^{(-3, \lambda)}$ is not convex. -/
theorem not_convex_neg_three {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure (Fin 3)), p₀ ≠ p₁ ∧
      (1 - (2⁻¹ : ℝ)) * alphaGeodesicSkewDiv (-3) lam p₀ q +
          2⁻¹ * alphaGeodesicSkewDiv (-3) lam p₁ q <
        alphaGeodesicSkewDiv (-3) lam (p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁) q :=
  not_convex_of_lt_neg_one (by norm_num) hlam

/-- Erratum 4 ($\alpha < 1$): uniform $c$-strong convexity fails ($\lambda \in [0, 1), c > 0$). -/
theorem not_uniform_strongConvex_of_lt_one {α lam c : ℝ} (hα : α < 1)
    (hlam : lam ∈ Ico (0 : ℝ) 1) (hc : 0 < c) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure (Fin 3)), p₀ ≠ p₁ ∧
      (1 - (2⁻¹ : ℝ)) * alphaGeodesicSkewDiv α lam p₀ q + 2⁻¹ * alphaGeodesicSkewDiv α lam p₁ q -
          alphaGeodesicSkewDiv α lam (p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁) q <
        ((2⁻¹ : ℝ) * (1 - 2⁻¹) / 2) * c * tvDist p₁.toMeasure p₀.toMeasure ^ 2 := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
  · exact not_uniform_strongConvex_zero_fin3 α c hc
  · let u : ℝ := (1 - α) / 2; have hu : 0 < u := by change 0 < (1 - α) / 2; linarith
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
    let m : ℝ := 3 / 10; have hm : 0 < m := by norm_num [m]
    let K := 2 * m * u⁻¹ * lam / ((1 - lam) * m ^ u); have hK : 0 < K := by positivity
    let ε := (min ((1 / 4 : ℝ) ^ u) (c / (100 * K))) ^ u⁻¹
    obtain ⟨hε, hεu, _⟩ := rpow_inv_min_bound u (1 / 4) (c / (100 * K)) hu (by norm_num)
      (by positivity)
    have hkb {r : ℝ} (hr : 0 < r) :=
      (skewKernel_sub_lin_bound rfl hα.ne ⟨hlam_pos, hlam.2⟩ hε hr).1 hu
    have h_lb := (hkb hm).1
    rw [show m * u⁻¹ * (lam * ε ^ u / ((1 - lam) * m ^ u)) = (K / 2) * ε ^ u by
      dsimp only [K]; field_simp [hu.ne', h1lam.ne', (rpow_pos_of_pos hm u).ne']] at h_lb
    have hK_lt : K * ε ^ u < c / 50 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 100 * K)).mp
        (by rw [hεu]; exact min_le_right _ _ : ε ^ u ≤ _)]
    exact exists_fin3_counterexample (a := 1 / 5) (b := 2 / 5) (q₀ := ε) (by norm_num)
      (by norm_num) (by norm_num) hε (by linarith) (by norm_num) <| by
        have := (hkb (r := 1 / 5) (by norm_num)).2; have := (hkb (r := 2 / 5) (by norm_num)).2
        rw [show (1 / 5 + 2 / 5 : ℝ) / 2 = m by norm_num [m]]; linarith

/-- Erratum 5 ($\alpha > 3$): uniform $c$-strong convexity fails for all $\lambda \in [0, 1)$,
$c > 0$. -/
theorem not_uniform_strongConvex_of_gt_three {α lam c : ℝ} (hα : 3 < α)
    (hlam : lam ∈ Ico (0 : ℝ) 1) (hc : 0 < c) :
    ∃ p₀ p₁ q : PosProbDensity (Measure.count : Measure (Fin 3)), p₀ ≠ p₁ ∧
      (1 - (2⁻¹ : ℝ)) * alphaGeodesicSkewDiv α lam p₀ q + 2⁻¹ * alphaGeodesicSkewDiv α lam p₁ q -
          alphaGeodesicSkewDiv α lam (p₀.mix (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p₁) q <
        ((2⁻¹ : ℝ) * (1 - 2⁻¹) / 2) * c * tvDist p₁.toMeasure p₀.toMeasure ^ 2 := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
  · exact not_uniform_strongConvex_zero_fin3 α c hc
  · let s := (α - 1) / 2; have hs1 : 1 < s := by change 1 < (α - 1) / 2; linarith
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
    let P := s⁻¹ * (lam / (1 - lam)) * (1 / 4 : ℝ) ^ (-s)
    let C := P * (1 + (2 : ℝ) ^ (s + 1)); have hC_pos : 0 < C := by positivity
    let e := (min ((1 / 8 : ℝ) ^ (s - 1)) (c / (4 * C))) ^ (s - 1)⁻¹
    obtain ⟨he, hes1, _⟩ := rpow_inv_min_bound (s - 1) (1 / 8) (c / (4 * C)) (sub_pos.mpr hs1)
      (by norm_num) (by positivity)
    have hkb {r : ℝ} (hr : 0 < r) := (skewKernel_sub_lin_bound (by dsimp [s]; ring : -s = _)
      (by linarith) ⟨hlam_pos, hlam.2⟩ (by norm_num : (0 : ℝ) < 1 / 4) hr).2 (by linarith)
    have h_lb := (hkb (by linarith : 0 < (e + 2 * e) / 2)).1
    have h_ub {r : ℝ} (hr : 0 < r) : skewKernel α lam (1 / 4) r ≤
        r * (s⁻¹ * Real.log (1 - lam)) + P * r ^ (s + 1) := by
      have h1 := (hkb hr).2
      rwa [inv_neg, neg_neg, neg_neg, show r * s⁻¹ * (lam * (1 / 4 : ℝ) ^ (-s) / ((1 - lam) *
        r ^ (-s))) = P * r ^ (s + 1) by
          rw [rpow_add hr, rpow_one, rpow_neg hr.le]; dsimp only [P]
          field_simp [h1lam.ne', (rpow_pos_of_pos hr s).ne']] at h1
    have hC_lt : C * e ^ (s - 1) < c / 2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * C)).mp
        (by rw [hes1]; exact min_le_right _ _ : e ^ (s - 1) ≤ _)]
    exact exists_fin3_counterexample (a := e) (b := 2 * e) (q₀ := 1 / 4) he (by linarith)
      (by linarith) (by norm_num) (by norm_num) (by linarith) <| by
        have h1 := h_ub he; have h2 := h_ub (by linarith : 0 < 2 * e)
        rw [mul_rpow two_pos.le he.le] at h2; rw [inv_neg, neg_neg] at h_lb
        have hsum : skewKernel α lam (1 / 4) e + skewKernel α lam (1 / 4) (2 * e) -
            2 * skewKernel α lam (1 / 4) ((e + 2 * e) / 2) ≤ C * (e ^ (s - 1) * e ^ 2) := by
          rw [← rpow_two, ← rpow_add he, show s - 1 + 2 = s + 1 by ring]; dsimp [C]; linarith
        rw [show (2 * e - e) ^ 2 * c / 2 = (c / 2) * e ^ 2 by ring]
        exact hsum.trans_lt (by nlinarith [sq_pos_of_pos he])

end Papers.arxiv_2103_17060
