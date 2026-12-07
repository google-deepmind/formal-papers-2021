module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.MovingPlanes
public import Papers.arxiv_2107_03902.KernelPDE
import Papers.arxiv_2107_03902.CutoffGreenIdentity
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Equivalence Between Anisotropic PDE and Integral Equations

This module proves the Green's representation formula and PDE-to-integral equivalence results
from Yating Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), under standard Lean axioms:

- `pde_to_integral_general`: any $C^2(\overline{\mathbb{R}^d_+})$ solution of
  $\Delta u + \frac{\beta}{y_d} \partial_{y_d} u + F = 0$ in $\mathbb{R}^d_+$ ($d \ge 3$,
  $\beta > 0$) decaying to $0$ at infinity satisfies
  $u(x) = \int_{\mathbb{R}^d_+} K_\beta(x, y) y_d^\beta F(y)\, dy$.
- `lemma_3_2_pde_to_integral` (Lemma 3.2, `\label{lem7}`): PDE-to-integral equivalence for the
  scalar critical equation in $\mathbb{R}^{n+1}_+$ with weight exponent $b - 1$.
- `system_pde_to_integral`: coupled system counterpart in $\mathbb{R}^{n+1}_+$.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped Laplacian InnerProductSpace

variable {d n : ℕ}

/-! ### Section 3: Limit Analysis and Green's Representation Formula -/

private theorem tendsto_sing1 [NeZero d] (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (closedUpperHalfSpace d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d) :
    Tendsto (fun ε : ℝ ↦ ∫ y in upperHalfSpace d,
        y (lastIdx d) ^ β * greenKernelK β x y *
          (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
            fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hxd : 0 < x (lastIdx d) := mem_upperHalfSpace_iff.mp hx
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  have hDu_cont := continuousOn_fderivWithin_of_contDiffOn_two hu_c2
  obtain ⟨M₁, _, hM₁_pos, _, hM₁, _⟩ := exists_bound_deriv_bumpOneFour
  let δ : ℝ := x (lastIdx d) / 4
  have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ < x (lastIdx d) := by dsimp only [δ]; linarith
  have hball_sub : closedBall x (2 * δ) ⊆ closedUpperHalfSpace d :=
    (closedBall_subset_upperHalfSpace h2δ).trans upperHalfSpace_subset_closedUpperHalfSpace
  obtain ⟨M_Du, hM_Du⟩ := (isCompact_closedBall x (2 * δ)).exists_bound_of_continuousOn
    (hDu_cont.mono hball_sub)
  let M_Du' := max M_Du 0
  have hM_Du'_nn : 0 ≤ M_Du' := le_max_right _ _
  let C₁ := greenUpperBoundConst d β * (4 * M₁ * M_Du') *
    ((2 : ℝ) ^ (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖∫ y in upperHalfSpace d, y (lastIdx d) ^ β * greenKernelK β x y *
        (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
          fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x))‖ ≤ C₁ * ε := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hball_uhs : closedBall x (2 * ε) ⊆ upperHalfSpace d :=
      closedBall_subset_upperHalfSpace (by linarith [hε.2])
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      y (lastIdx d) ^ β * greenKernelK β x y *
        (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
          fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x))
    have hg_bound : ∀ y ∈ closedBall x (2 * ε),
        ‖g y‖ ≤ greenUpperBoundConst d β * (4 * M₁ * M_Du') * ε ^ (1 - (d : ℝ)) := fun y hy ↦ by
      by_cases hlt : ‖y - x‖ < ε
      · rw [show g y = 0 by simp [g, deriv_bump_norm_sq_div_eq_zero_of_lt hε_pos hlt], norm_zero]
        have := (greenUpperBoundConst_pos hd hβ).le; positivity
      · have hge : ε ≤ ‖y - x‖ := not_lt.mp hlt
        have hle : ‖y - x‖ ≤ 2 * ε := by simpa [mem_closedBall, dist_eq_norm] using hy
        have hne : x ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hge; linarith
        have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace (hball_uhs hy)
        have hK_le : greenKernelK β x y * y (lastIdx d) ^ β ≤
            greenUpperBoundConst d β * ε ^ (2 - (d : ℝ)) := by
          refine (greenKernelK_mul_lastIdx_rpow_le hd hβ hx_cl hy_cl hne).trans ?_
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hε_pos hge (by linarith))
            (greenUpperBoundConst_pos hd hβ).le
        have hDu_le : |fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x)| ≤ M_Du' * (2 * ε) := by
          have hy_2δ : y ∈ closedBall x (2 * δ) := by
            rw [mem_closedBall, dist_eq_norm]; linarith [hε.2]
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul ((hM_Du y hy_2δ).trans (le_max_left _ _)) hle (norm_nonneg _) hM_Du'_nn)
        have hK_nn : 0 ≤ y (lastIdx d) ^ β * greenKernelK β x y :=
          mul_nonneg (Real.rpow_nonneg (mem_closedUpperHalfSpace_iff.mp hy_cl) _)
            (greenKernelK_nonneg hd hβ x y)
        have hε_comb : ε ^ (2 - (d : ℝ)) * (2 / ε ^ 2 * (2 * ε)) = 4 * ε ^ (1 - (d : ℝ)) := by
          have h1 : ε ^ (2 - (d : ℝ)) / ε = ε ^ (1 - (d : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε_pos]; congr 1; ring
          calc ε ^ (2 - (d : ℝ)) * (2 / ε ^ 2 * (2 * ε))
              = 4 * (ε ^ (2 - (d : ℝ)) / ε) := by field_simp [hε_pos.ne']; ring
            _ = 4 * ε ^ (1 - (d : ℝ)) := by rw [h1]
        rw [Real.norm_eq_abs]; dsimp only [g]
        rw [abs_mul, abs_of_nonneg hK_nn, abs_mul, abs_neg, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 / ε ^ 2)]
        have h2 : (2 / ε ^ 2 * |deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)|) *
            |fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x)| ≤
            2 / ε ^ 2 * (M₁ * (M_Du' * (2 * ε))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hM₁ _) hDu_le (abs_nonneg _) hM₁_pos.le) (by positivity)
        have h4 := mul_le_mul (show y (lastIdx d) ^ β * greenKernelK β x y ≤
            greenUpperBoundConst d β * ε ^ (2 - (d : ℝ)) by linarith) h2 (by positivity)
          (mul_nonneg (greenUpperBoundConst_pos hd hβ).le (Real.rpow_nonneg hε_pos.le _))
        have h5 : greenUpperBoundConst d β * ε ^ (2 - (d : ℝ)) *
            (2 / ε ^ 2 * (M₁ * (M_Du' * (2 * ε)))) =
            greenUpperBoundConst d β * (M₁ * M_Du') *
              (ε ^ (2 - (d : ℝ)) * (2 / ε ^ 2 * (2 * ε))) := by ring
        rw [h5, hε_comb] at h4; linarith
    have hg_eq : (∫ y in upperHalfSpace d, g y) = ∫ y in closedBall x (2 * ε), g y :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        isOpen_upperHalfSpace.measurableSet.nullMeasurableSet hball_uhs
        (Eventually.of_forall fun y ⟨_, hy⟩ ↦ by
          simp [g, deriv_bump_norm_sq_div_eq_zero_of_gt hε_pos
            (by simpa [mem_closedBall, dist_eq_norm, not_le] using hy)])
    have hg_int : IntegrableOn g (closedBall x (2 * ε)) volume := by
      refine (integrableOn_const (hs := measure_closedBall_lt_top.ne)).mono' ?_
        (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet hg_bound)
      have hae : (closedBall x (2 * ε) \ {x} : Set _) =ᵐ[volume] closedBall x (2 * ε) :=
        sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton x))
      rw [← Measure.restrict_congr_set hae]
      have hψ' : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          -(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2))) :=
        (continuous_const.mul
          (((bumpOneFour_contDiff (k := 2)).continuous_deriv (by norm_num)).comp
            (((continuous_id.sub continuous_const).norm.pow 2).div_const (ε ^ 2)))).neg
      have hsub : closedBall x (2 * ε) \ {x} ⊆ closedUpperHalfSpace d \ {x} :=
        sdiff_subset_sdiff_left (hball_uhs.trans upperHalfSpace_subset_closedUpperHalfSpace)
      exact ((((Real.continuous_rpow_const hβ.le).comp
        (EuclideanSpace.proj (lastIdx d)).continuous).continuousOn.mul
        ((continuousOn_greenKernelK hβ hx).mono hsub)).mul
        (hψ'.continuousOn.mul ((hDu_cont.mono (hsub.trans sdiff_subset)).clm_apply
          (continuous_id.sub continuous_const).continuousOn))).aestronglyMeasurable
        (isClosed_closedBall.measurableSet.diff (measurableSet_singleton x))
    change ‖∫ y in upperHalfSpace d, g y‖ ≤ _
    rw [hg_eq]
    refine (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on hg_int.norm (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        isClosed_closedBall.measurableSet hg_bound).trans ?_
    rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_eq x (by positivity),
      Real.mul_rpow two_pos.le hε_pos.le]
    have hε_pow : ε ^ (d : ℝ) * ε ^ (1 - (d : ℝ)) = ε := by
      rw [← Real.rpow_add hε_pos, show (d : ℝ) + (1 - (d : ℝ)) = 1 by ring, Real.rpow_one]
    have hring : (2 : ℝ) ^ (d : ℝ) * ε ^ (d : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (greenUpperBoundConst d β * (4 * M₁ * M_Du') * ε ^ (1 - (d : ℝ))) =
        C₁ * (ε ^ (d : ℝ) * ε ^ (1 - (d : ℝ))) := by dsimp only [C₁]; ring
    rw [hring, hε_pow]
  exact squeeze_zero_norm' hbound (by
    simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul C₁)

private theorem tendsto_sing2 [NeZero d] (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d) :
    Tendsto (fun ε : ℝ ↦ -(∫ y in upperHalfSpace d,
        y (lastIdx d) ^ β * u y *
          (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
            greenKernelDeriv β x y (y - x))))
      (𝓝[>] (0 : ℝ)) (𝓝 (u x)) := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hxd : 0 < x (lastIdx d) := mem_upperHalfSpace_iff.mp hx
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  obtain ⟨M₁, _, hM₁_pos, _, hM₁, _⟩ := exists_bound_deriv_bumpOneFour
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ bumpOneFour (‖z‖ ^ 2)
  have hf_c1 : ContDiff ℝ 1 f :=
    (bumpOneFour_contDiff (k := 1)).comp ((contDiff_norm_sq ℝ).of_le le_top)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 2) fun z hz ↦ by
      by_contra hnot
      have hgt : 2 < ‖z‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hnot
      exact hz (bumpOneFour_eq_zero (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith))
  have hf_fderiv : ∀ z : EuclideanSpace ℝ (Fin d),
      fderiv ℝ f z = (2 * deriv bumpOneFour (‖z‖ ^ 2)) • innerSL ℝ z := fun z ↦ by
    have hEq : f = radialCutoff (d := d) 1 := by funext w; simp [f, radialCutoff_apply]
    rw [hEq, (hasFDerivAt_radialCutoff (R := 1) z).fderiv]; simp
  have hrad := TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hf_c1 hf_supp
  rw [finrank_euclideanSpace_fin, show f 0 = 1 from bumpOneFour_eq_one (by simp), mul_one] at hrad
  let δ : ℝ := x (lastIdx d) / 4
  have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ < x (lastIdx d) := by dsimp only [δ]; linarith
  let J : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε z ↦
    (x + ε • z) (lastIdx d) ^ β * u (x + ε • z) *
      (2 * deriv bumpOneFour (‖z‖ ^ 2) * (ε ^ ((d : ℝ) - 1) • greenKernelDeriv β x (x + ε • z)) z)
  have hI2_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      -(∫ y in upperHalfSpace d, y (lastIdx d) ^ β * u y *
        (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
          greenKernelDeriv β x y (y - x))) =
      ∫ z in closedBall (0 : _) 2, J ε z := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hball_uhs : closedBall x (2 * ε) ⊆ upperHalfSpace d :=
      closedBall_subset_upperHalfSpace (by linarith [hε.2])
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      y (lastIdx d) ^ β * u y *
        (2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2) * greenKernelDeriv β x y (y - x))
    have hneg : -(∫ y in upperHalfSpace d, y (lastIdx d) ^ β * u y *
        (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
          greenKernelDeriv β x y (y - x))) = ∫ y in upperHalfSpace d, g y := by
      rw [← integral_neg]
      exact setIntegral_congr_fun isOpen_upperHalfSpace.measurableSet fun y _ ↦ by
        dsimp only [g]; ring
    rw [hneg, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      isOpen_upperHalfSpace.measurableSet.nullMeasurableSet hball_uhs
      (Eventually.of_forall fun y ⟨_, hy⟩ ↦ by
        simp [g, deriv_bump_norm_sq_div_eq_zero_of_gt hε_pos
          (by simpa [mem_closedBall, dist_eq_norm, not_le] using hy)])]
    have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ x + ε • z) ⁻¹' closedBall x (2 * ε) =
        closedBall 0 2 := by
      ext z; simp only [mem_preimage, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero,
        norm_smul, Real.norm_of_nonneg hε_pos.le]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hch1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun y ↦ (closedBall x (2 * ε)).indicator g y) x
    have hch2 := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun w ↦ (closedBall x (2 * ε)).indicator g (x + w)) ε (hR := hε_pos.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hch2
    rw [← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet, ← hch1,
      ← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
    have hsmul : (∫ w, (closedBall x (2 * ε)).indicator g (x + w)) =
        ε ^ d * ∫ z, (closedBall x (2 * ε)).indicator g (x + ε • z) := by
      rw [hch2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hε_pos.ne'), one_mul]
    rw [hsmul, ← MeasureTheory.integral_const_mul]
    congr 1; funext z
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2
    · have hz' : x + ε • z ∈ closedBall x (2 * ε) := by rwa [← hpre] at hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']; dsimp only [g, J]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow,
        mul_div_cancel_left₀ _ (sq_pos_of_pos hε_pos).ne', map_smul, smul_eq_mul, smul_apply,
        smul_eq_mul]
      have hε_pow : ε ^ d * (2 / ε ^ 2 * ε) = 2 * ε ^ ((d : ℝ) - 1) := by
        have h1 : ε ^ d / ε = ε ^ ((d : ℝ) - 1) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add hε_pos]
          congr 1
        calc ε ^ d * (2 / ε ^ 2 * ε) = 2 * (ε ^ d / ε) := by field_simp [hε_pos.ne']
          _ = 2 * ε ^ ((d : ℝ) - 1) := by rw [h1]
      calc ε ^ d * ((x + ε • z) (lastIdx d) ^ β * u (x + ε • z) *
            (2 / ε ^ 2 * deriv bumpOneFour (‖z‖ ^ 2) *
              (ε * greenKernelDeriv β x (x + ε • z) z)))
          = (x + ε • z) (lastIdx d) ^ β * u (x + ε • z) * deriv bumpOneFour (‖z‖ ^ 2) *
            greenKernelDeriv β x (x + ε • z) z * (ε ^ d * (2 / ε ^ 2 * ε)) := by ring
        _ = _ := by rw [hε_pow]; ring
    · have hz' : x + ε • z ∉ closedBall x (2 * ε) := by rwa [← hpre] at hz
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', mul_zero]
  have hball_sub : closedBall x (2 * δ) ⊆ closedUpperHalfSpace d :=
    (closedBall_subset_upperHalfSpace h2δ).trans upperHalfSpace_subset_closedUpperHalfSpace
  obtain ⟨M_u, hM_u⟩ := (isCompact_closedBall x (2 * δ)).exists_bound_of_continuousOn
    (hu_cont.mono hball_sub)
  let M_u' := max M_u 0
  let M_dom : ℝ := M_u' * (2 * M₁) * greenGradBoundConst d β * 2
  let limFn : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    u x * (-((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
      (‖z‖ ^ (-(d : ℝ)) * fderiv ℝ f z z))
  have hlim_eval : (∫ z in closedBall (0 : _) 2, limFn z) = u x := by
    rw [← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
    have hind : (closedBall (0 : _) 2).indicator limFn = limFn := funext fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2
      · exact Set.indicator_of_mem hz limFn
      · rw [Set.indicator_of_notMem hz]
        have hgt : 2 < ‖z‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hz
        have h0 : deriv bumpOneFour (‖z‖ ^ 2) = 0 :=
          deriv_bumpOneFour_eq_zero_of_four_lt (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
        simp [limFn, hf_fderiv, h0]
    rw [hind]; dsimp only [limFn]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hrad]
    have hv : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp [hv.ne', hd0]
  have hDCT : Tendsto (fun ε ↦ ∫ z in closedBall (0 : _) 2, J ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z in closedBall (0 : _) 2, limFn z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_dom) ?_ ?_
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hae : (closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 \ {0} : Set _) =ᵐ[volume]
          closedBall 0 2 :=
        sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))
      rw [← Measure.restrict_congr_set hae]
      have hmap : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ x + ε • z) :=
        continuous_const.add (continuous_const_smul ε)
      have hsub : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 \ {0},
          x + ε • z ∈ closedUpperHalfSpace d \ {x} := fun z ⟨hz2, hz0⟩ ↦ by
        refine ⟨hball_sub (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε_pos.le]; nlinarith [(by simpa [mem_closedBall, dist_zero_right]
          using hz2 : ‖z‖ ≤ 2), hε.2]), fun h ↦ ?_⟩
        have hεz : ε • z = 0 := by simpa using congrArg (fun v ↦ v - x) h
        exact hz0 ((smul_eq_zero.mp hεz).resolve_left hε_pos.ne')
      have hyd_c := ((Real.continuous_rpow_const hβ.le).comp
        (EuclideanSpace.proj (lastIdx d)).continuous).comp hmap
      have hψ'_c : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
          2 * deriv bumpOneFour (‖z‖ ^ 2)) :=
        continuous_const.mul ((bumpOneFour_contDiff (k := 2)).continuous_deriv
          (by norm_num) |>.comp (continuous_norm.pow 2))
      exact ((hyd_c.continuousOn.mul (hu_cont.comp hmap.continuousOn fun z hz ↦ (hsub z hz).1)).mul
        (hψ'_c.continuousOn.mul (((continuousOn_const (c := ε ^ ((d : ℝ) - 1))).smul
          ((continuousOn_greenKernelDeriv hβ hx).comp hmap.continuousOn hsub)).clm_apply
          continuousOn_id))).aestronglyMeasurable
        (isClosed_closedBall.measurableSet.diff (measurableSet_singleton 0))
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hε_pos : 0 < ε := hε.1
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
      by_cases hlt1 : ‖z‖ < 1
      · have h0 : deriv bumpOneFour (‖z‖ ^ 2) = 0 :=
          deriv_bumpOneFour_eq_zero_of_lt_one
            (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg z])
        rw [show J ε z = 0 by simp [J, h0], norm_zero]
        have hG := (greenGradBoundConst_pos hd hβ).le
        have hMu : 0 ≤ M_u' := le_max_right _ _
        positivity
      · have hz1 : 1 ≤ ‖z‖ := not_lt.mp hlt1
        have hz2 : ‖z‖ ≤ 2 := by simpa [mem_closedBall, dist_zero_right] using hz
        have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz1; linarith
        have hmem_2δ : x + ε • z ∈ closedBall x (2 * δ) := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hε_pos.le]; nlinarith [hε.2]
        have hy_cl : x + ε • z ∈ closedUpperHalfSpace d := hball_sub hmem_2δ
        have hne : x ≠ x + ε • z := fun h ↦ hz_ne
          ((smul_eq_zero.mp (by
            simpa using congrArg (fun v ↦ v - x) h.symm : ε • z = 0)).resolve_left hε_pos.ne')
        have hgrad := norm_greenKernelDeriv_mul_rpow_le hd hβ hx_cl hy_cl hne
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le,
          Real.mul_rpow hε_pos.le (norm_nonneg z)] at hgrad
        have hε_c : ε ^ ((d : ℝ) - 1) * ε ^ (1 - (d : ℝ)) = 1 := by
          rw [← Real.rpow_add hε_pos, show (d : ℝ) - 1 + (1 - (d : ℝ)) = 0 by ring, Real.rpow_zero]
        have hzn_le : ‖z‖ ^ (1 - (d : ℝ)) ≤ 1 := by
          simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hz1 (by linarith)
        have hyd_nn := Real.rpow_nonneg (mem_closedUpperHalfSpace_iff.mp hy_cl) β
        have hgrad' : (x + ε • z) (lastIdx d) ^ β *
            ‖(ε ^ ((d : ℝ) - 1) • greenKernelDeriv β x (x + ε • z)) z‖ ≤
            greenGradBoundConst d β * 2 := by
          have h1 : ‖(ε ^ ((d : ℝ) - 1) • greenKernelDeriv β x (x + ε • z)) z‖ ≤
              ε ^ ((d : ℝ) - 1) * ‖greenKernelDeriv β x (x + ε • z)‖ * ‖z‖ := by
            rw [smul_apply, norm_smul,
              Real.norm_of_nonneg (Real.rpow_nonneg hε_pos.le _), mul_assoc]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
              (Real.rpow_nonneg hε_pos.le _)
          have h2 := mul_le_mul_of_nonneg_left h1 hyd_nn
          have h4 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgrad (Real.rpow_nonneg hε_pos.le ((d : ℝ) - 1)))
            (norm_nonneg z)
          have h5 : greenGradBoundConst d β * (ε ^ (1 - (d : ℝ)) * ‖z‖ ^ (1 - (d : ℝ))) *
              ε ^ ((d : ℝ) - 1) * ‖z‖ =
              greenGradBoundConst d β * (ε ^ ((d : ℝ) - 1) * ε ^ (1 - (d : ℝ))) *
                ‖z‖ ^ (1 - (d : ℝ)) * ‖z‖ := by ring
          rw [h5, hε_c, mul_one] at h4
          have h6 := mul_le_mul
            (mul_le_mul_of_nonneg_left hzn_le (greenGradBoundConst_pos hd hβ).le)
            hz2 (norm_nonneg z) (mul_nonneg (greenGradBoundConst_pos hd hβ).le zero_le_one)
          linarith
        have hu_le : |u (x + ε • z)| ≤ M_u' := by
          have h := hM_u _ hmem_2δ; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
        rw [Real.norm_eq_abs]; dsimp only [J]
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hyd_nn,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        have hre : (x + ε • z) (lastIdx d) ^ β * |u (x + ε • z)| *
            (2 * |deriv bumpOneFour (‖z‖ ^ 2)| *
              |(ε ^ ((d : ℝ) - 1) • greenKernelDeriv β x (x + ε • z)) z|) =
            |u (x + ε • z)| * (2 * |deriv bumpOneFour (‖z‖ ^ 2)|) *
              ((x + ε • z) (lastIdx d) ^ β *
                ‖(ε ^ ((d : ℝ) - 1) • greenKernelDeriv β x (x + ε • z)) z‖) := by
          rw [Real.norm_eq_abs]; ring
        rw [hre]
        have hMu_nn : 0 ≤ M_u' := le_max_right _ _
        have hstep := mul_le_mul
          (mul_le_mul hu_le
            (mul_le_mul_of_nonneg_left (hM₁ (‖z‖ ^ 2)) (by norm_num : (0 : ℝ) ≤ 2))
            (by positivity) hMu_nn) hgrad' (by positivity) (by positivity)
        dsimp only [M_dom]; linarith
    · have hzero_ae : ∀ᵐ z ∂(volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)),
          z ≠ 0 := by
        rw [ae_restrict_iff' isClosed_closedBall.measurableSet]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))]
          with z hz _; exact hz
      filter_upwards [hzero_ae] with z hz_ne
      have hmap_t : Tendsto (fun ε : ℝ ↦ x + ε • z) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have hc : Continuous (fun ε : ℝ ↦ x + ε • z) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hlim_yd : Tendsto (fun ε : ℝ ↦ (x + ε • z) (lastIdx d) ^ β) (𝓝[>] (0 : ℝ))
          (𝓝 (x (lastIdx d) ^ β)) :=
        (((Real.continuous_rpow_const hβ.le).comp
          (EuclideanSpace.proj (lastIdx d)).continuous).continuousAt).tendsto.comp hmap_t
      have hlim_u : Tendsto (fun ε : ℝ ↦ u (x + ε • z)) (𝓝[>] (0 : ℝ)) (𝓝 (u x)) :=
        ((hu_cont x hx_cl).continuousAt (mem_of_superset (isOpen_upperHalfSpace.mem_nhds hx)
          upperHalfSpace_subset_closedUpperHalfSpace)).tendsto.comp hmap_t
      have hlim_DK : Tendsto
          (fun ε : ℝ ↦ (ε ^ ((d : ℝ) - 1) • greenKernelDeriv β x (x + ε • z)) z) (𝓝[>] (0 : ℝ))
          (𝓝 (-((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
            x (lastIdx d) ^ (-β) * ‖z‖ ^ (-(d : ℝ)) * ‖z‖ ^ 2)) := by
        have h1 := (ContinuousLinearMap.apply ℝ ℝ z).continuous.continuousAt.tendsto.comp
          (tendsto_rpow_mul_fderiv_greenKernelK_rescaled hd hβ hx hz_ne)
        have hval : (ContinuousLinearMap.apply ℝ ℝ z)
            ((-((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
              x (lastIdx d) ^ (-β) * ‖z‖ ^ (-(d : ℝ))) • innerSL ℝ z) =
            -((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
              x (lastIdx d) ^ (-β) * ‖z‖ ^ (-(d : ℝ)) * ‖z‖ ^ 2 := by
          simp [innerSL_apply_apply]
        rw [hval] at h1
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < x (lastIdx d) / (2 * (‖z‖ + 1)))]
          with ε hε
        have hy_uhs : x + ε • z ∈ upperHalfSpace d :=
          closedBall_subset_upperHalfSpace (r := ε * ‖z‖)
            (by have := (lt_div_iff₀ (by positivity : 0 < 2 * (‖z‖ + 1))).mp hε.2; nlinarith [hε.1,
              norm_nonneg z])
            (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hε.1.le])
        have hne : x ≠ x + ε • z := fun h ↦ hz_ne
          ((smul_eq_zero.mp (by
            simpa using congrArg (fun v ↦ v - x) h.symm : ε • z = 0)).resolve_left hε.1.ne')
        simp only [Function.comp_def, ContinuousLinearMap.apply_apply,
          (hasFDerivAt_greenKernelK hβ hx hy_uhs hne).fderiv]
      have hprod := (hlim_yd.mul hlim_u).mul (hlim_DK.const_mul (2 * deriv bumpOneFour (‖z‖ ^ 2)))
      have hEq_lim : x (lastIdx d) ^ β * u x *
          (2 * deriv bumpOneFour (‖z‖ ^ 2) *
            (-((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
              x (lastIdx d) ^ (-β) * ‖z‖ ^ (-(d : ℝ)) * ‖z‖ ^ 2)) = limFn z := by
        have hβc : x (lastIdx d) ^ β * x (lastIdx d) ^ (-β) = 1 := by
          rw [← Real.rpow_add hxd, add_neg_cancel, Real.rpow_zero]
        have hfz : fderiv ℝ f z z = 2 * deriv bumpOneFour (‖z‖ ^ 2) * ‖z‖ ^ 2 := by
          rw [hf_fderiv]; simp [innerSL_apply_apply]
        dsimp only [limFn]; rw [hfz]
        calc _ = (x (lastIdx d) ^ β * x (lastIdx d) ^ (-β)) *
              (u x * (-((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
                (‖z‖ ^ (-(d : ℝ)) * (2 * deriv bumpOneFour (‖z‖ ^ 2) * ‖z‖ ^ 2)))) := by ring
          _ = _ := by rw [hβc, one_mul]
      rwa [hEq_lim] at hprod
  rw [hlim_eval] at hDCT
  exact hDCT.congr' (hI2_eq.mono fun _ h ↦ h.symm)

private theorem tendsto_inf [NeZero d] (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (closedUpperHalfSpace d))
    (hdecay : Tendsto (fun y ↦ u y)
      (comap (fun y ↦ ‖y‖) atTop ⊓ principal (closedUpperHalfSpace d)) (𝓝 0))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d) :
    Tendsto (fun R : ℝ ↦ ∫ y in upperHalfSpace d,
        u y * y (lastIdx d) ^ β *
          (2 * (2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) * greenKernelDeriv β x y y) +
            greenKernelK β x y *
              (Laplacian.laplacian (radialCutoff R) y +
                2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2))))
      atTop (𝓝 0) := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  obtain ⟨M₁, M₂, hM₁_pos, hM₂_nn, hM₁, hM₂⟩ := exists_bound_deriv_bumpOneFour
  let A_c : ℝ := 8 * M₁ * greenGradBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 1) +
    greenUpperBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 2) * (16 * M₂ + 2 * ((d : ℝ) + β) * M₁)
  let C_ann : ℝ := (2 : ℝ) ^ (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * A_c
  have hv_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hG1 := greenGradBoundConst_pos hd hβ
  have hG0 := greenUpperBoundConst_pos hd hβ
  have hA_pos : 0 < A_c := by dsimp only [A_c]; positivity
  have hC_pos : 0 < C_ann := by dsimp only [C_ann]; positivity
  rw [Metric.tendsto_atTop]
  intro ε_tol hε_tol
  have hdec_ev : ∀ᶠ y in comap (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) atTop ⊓
      principal (closedUpperHalfSpace d), |u y| ≤ ε_tol / (2 * C_ann) := by
    filter_upwards [hdecay (closedBall_mem_nhds (0 : ℝ) (by positivity : 0 < ε_tol / (2 * C_ann)))]
      with y hy
    simpa [mem_closedBall, Real.dist_eq] using hy
  rw [eventually_inf_principal, eventually_comap] at hdec_ev
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hdec_ev
  refine ⟨max R₀ (2 * ‖x‖ + 1), fun R hR ↦ ?_⟩
  have hR_ge_R₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hR_ge_x : 2 * ‖x‖ + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hR_pos : 0 < R := by linarith [norm_nonneg x]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    u y * y (lastIdx d) ^ β *
      (2 * (2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) * greenKernelDeriv β x y y) +
        greenKernelK β x y *
          (Laplacian.laplacian (radialCutoff R) y +
            2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)))
  let B_val : ℝ := ε_tol / (2 * C_ann) * A_c * R ^ (-(d : ℝ))
  have hB_nn : 0 ≤ B_val := by dsimp only [B_val]; positivity
  have hg_bound : ∀ y ∈ upperHalfSpace d ∩ closedBall (0 : _) (2 * R), ‖g y‖ ≤ B_val := by
    intro y ⟨hy_uhs, hy_ball⟩
    by_cases hltR : ‖y‖ < R
    · rw [show g y = 0 by simp [g, laplacian_radialCutoff_eq_zero_of_lt hR_pos hltR,
        deriv_bump_norm_sq_div_eq_zero_of_lt hR_pos hltR], norm_zero]; exact hB_nn
    · have hy_ge : R ≤ ‖y‖ := not_lt.mp hltR
      have hy_le : ‖y‖ ≤ 2 * R := by simpa [mem_closedBall, dist_zero_right] using hy_ball
      have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace hy_uhs
      have hxy_ge : R / 2 ≤ ‖x - y‖ := by
        have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
          rw [norm_sub_rev]; simpa [sub_add_cancel] using norm_add_le (y - x) x
        linarith
      have hne : x ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hxy_ge; linarith
      have hu_le : |u y| ≤ ε_tol / (2 * C_ann) := hR₀ ‖y‖ (le_trans hR_ge_R₀ hy_ge) y rfl hy_cl
      have hK_le : greenKernelK β x y * y (lastIdx d) ^ β ≤
          greenUpperBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 2) * R ^ (2 - (d : ℝ)) := by
        refine (greenKernelK_mul_lastIdx_rpow_le hd hβ hx_cl hy_cl hne).trans ?_
        have hrp := Real.rpow_le_rpow_of_nonpos (half_pos hR_pos) hxy_ge
          (by linarith : 2 - (d : ℝ) ≤ 0)
        rw [div_two_rpow_eq hR_pos, show -(2 - (d : ℝ)) = (d : ℝ) - 2 by ring] at hrp
        have := mul_le_mul_of_nonneg_left hrp hG0.le; linarith
      have hDK_le : y (lastIdx d) ^ β * ‖greenKernelDeriv β x y‖ ≤
          greenGradBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 1) * R ^ (1 - (d : ℝ)) := by
        refine (norm_greenKernelDeriv_mul_rpow_le hd hβ hx_cl hy_cl hne).trans ?_
        have hrp := Real.rpow_le_rpow_of_nonpos (half_pos hR_pos) hxy_ge
          (by linarith : 1 - (d : ℝ) ≤ 0)
        rw [div_two_rpow_eq hR_pos, show -(1 - (d : ℝ)) = (d : ℝ) - 1 by ring] at hrp
        have := mul_le_mul_of_nonneg_left hrp hG1.le; linarith
      have hlap_le : |Laplacian.laplacian (radialCutoff R) y +
          2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)| ≤
          (16 * M₂ + 2 * ((d : ℝ) + β) * M₁) / R ^ 2 := by
        rw [laplacian_radialCutoff,
          show 4 * ‖y‖ ^ 2 / R ^ 4 * deriv (deriv bumpOneFour) (‖y‖ ^ 2 / R ^ 2) +
            2 * (d : ℝ) / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) +
            2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) =
            4 * ‖y‖ ^ 2 / R ^ 4 * deriv (deriv bumpOneFour) (‖y‖ ^ 2 / R ^ 2) +
            2 * ((d : ℝ) + β) / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * ‖y‖ ^ 2 / R ^ 4),
          abs_of_nonneg (by positivity : 0 ≤ 2 * ((d : ℝ) + β) / R ^ 2)]
        have hsq : 4 * ‖y‖ ^ 2 / R ^ 4 ≤ 16 / R ^ 2 := by
          have hysq : ‖y‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg y]
          rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hR_pos)]
          nlinarith [sq_pos_of_pos hR_pos]
        have h1 := mul_le_mul hsq (hM₂ (‖y‖ ^ 2 / R ^ 2)) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left (hM₁ (‖y‖ ^ 2 / R ^ 2))
          (by positivity : 0 ≤ 2 * ((d : ℝ) + β) / R ^ 2)
        have h3 : 16 / R ^ 2 * M₂ + 2 * ((d : ℝ) + β) / R ^ 2 * M₁ =
            (16 * M₂ + 2 * ((d : ℝ) + β) * M₁) / R ^ 2 := by ring
        linarith
      have hR1 : R ^ (1 - (d : ℝ)) / R = R ^ (-(d : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; congr 1; ring
      have hR2 : R ^ (2 - (d : ℝ)) / R ^ 2 = R ^ (-(d : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast R 2, ← Real.rpow_neg hR_pos.le,
          ← Real.rpow_add hR_pos]; congr 1; push_cast; ring
      have hyd_nn := Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_uhs).le β
      have hK_nn := greenKernelK_nonneg hd hβ x y
      have hpart1 : |y (lastIdx d) ^ β * (2 * (2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) *
          greenKernelDeriv β x y y))| ≤
          8 * M₁ * greenGradBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 1) * R ^ (-(d : ℝ)) := by
        have hDKy : |greenKernelDeriv β x y y| ≤ ‖greenKernelDeriv β x y‖ * (2 * R) := by
          have h := ContinuousLinearMap.le_opNorm (greenKernelDeriv β x y) y
          rw [Real.norm_eq_abs] at h
          exact h.trans (mul_le_mul_of_nonneg_left hy_le (norm_nonneg _))
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hyd_nn,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by positivity : 0 ≤ 2 / R ^ 2)]
        have ha : y (lastIdx d) ^ β * (2 * (2 / R ^ 2 * |deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)| *
            |greenKernelDeriv β x y y|)) ≤
            (y (lastIdx d) ^ β * ‖greenKernelDeriv β x y‖) * (8 * M₁ / R) := by
          have h1 : y (lastIdx d) ^ β * (2 * (2 / R ^ 2 * |deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)| *
              |greenKernelDeriv β x y y|)) ≤
              y (lastIdx d) ^ β *
                (2 * (2 / R ^ 2 * M₁ * (‖greenKernelDeriv β x y‖ * (2 * R)))) := by
            gcongr; exact hM₁ _
          have h2 : y (lastIdx d) ^ β *
              (2 * (2 / R ^ 2 * M₁ * (‖greenKernelDeriv β x y‖ * (2 * R)))) =
              (y (lastIdx d) ^ β * ‖greenKernelDeriv β x y‖) * (8 * M₁ / R) := by
            field_simp [hR_pos.ne']; ring
          linarith
        have hc := mul_le_mul_of_nonneg_right hDK_le (by positivity : 0 ≤ 8 * M₁ / R)
        have hd_eq : greenGradBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 1) * R ^ (1 - (d : ℝ)) *
            (8 * M₁ / R) =
            8 * M₁ * greenGradBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 1) *
              (R ^ (1 - (d : ℝ)) / R) := by ring
        rw [hd_eq, hR1] at hc; linarith
      have hpart2 : |y (lastIdx d) ^ β * (greenKernelK β x y *
          (Laplacian.laplacian (radialCutoff R) y +
            2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)))| ≤
          greenUpperBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 2) *
            (16 * M₂ + 2 * ((d : ℝ) + β) * M₁) * R ^ (-(d : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hyd_nn, abs_of_nonneg hK_nn]
        have hb := mul_le_mul hK_le hlap_le (abs_nonneg _) (by positivity)
        have hc : greenUpperBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 2) * R ^ (2 - (d : ℝ)) *
            ((16 * M₂ + 2 * ((d : ℝ) + β) * M₁) / R ^ 2) =
            greenUpperBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 2) *
              (16 * M₂ + 2 * ((d : ℝ) + β) * M₁) * (R ^ (2 - (d : ℝ)) / R ^ 2) := by ring
        rw [hc, hR2] at hb
        linarith
      rw [Real.norm_eq_abs, show g y = u y * (y (lastIdx d) ^ β * (2 * (2 / R ^ 2 *
          deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) * greenKernelDeriv β x y y)) +
          y (lastIdx d) ^ β * (greenKernelK β x y *
            (Laplacian.laplacian (radialCutoff R) y +
              2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)))) by dsimp only [g]; ring,
        abs_mul]
      have hsum : |y (lastIdx d) ^ β * (2 * (2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) *
            greenKernelDeriv β x y y)) +
          y (lastIdx d) ^ β * (greenKernelK β x y *
            (Laplacian.laplacian (radialCutoff R) y +
              2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)))| ≤ A_c * R ^ (-(d : ℝ)) := by
        have h := (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
        dsimp only [A_c]; linarith
      have hmul := mul_le_mul hu_le hsum (abs_nonneg _) (by positivity)
      dsimp only [B_val]; linarith
  have hset_meas : MeasurableSet (upperHalfSpace d ∩ closedBall (0 : _) (2 * R)) :=
    isOpen_upperHalfSpace.measurableSet.inter isClosed_closedBall.measurableSet
  have hset_fin : volume (upperHalfSpace d ∩ closedBall (0 : _) (2 * R)) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
  have hg_eq : (∫ y in upperHalfSpace d, g y) =
      ∫ y in upperHalfSpace d ∩ closedBall (0 : _) (2 * R), g y :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      isOpen_upperHalfSpace.measurableSet.nullMeasurableSet inter_subset_left
      (Eventually.of_forall fun y ⟨hy1, hy2⟩ ↦ by
        have hgt : 2 * R < ‖y‖ := by
          simpa [mem_closedBall, dist_zero_right, not_le] using fun hm ↦ hy2 ⟨hy1, hm⟩
        simp [g, laplacian_radialCutoff_eq_zero_of_gt hR_pos hgt,
          deriv_bump_norm_sq_div_eq_zero_of_gt hR_pos hgt])
  have hg_int : IntegrableOn g (upperHalfSpace d ∩ closedBall (0 : _) (2 * R)) volume := by
    have hae : ((upperHalfSpace d ∩ closedBall (0 : _) (2 * R)) \ {x} : Set _) =ᵐ[volume]
        upperHalfSpace d ∩ closedBall (0 : _) (2 * R) :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton x))
    rw [← integrableOn_congr_set_ae hae]
    have hmeas_d := hset_meas.diff (measurableSet_singleton x)
    have hψ' : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)) :=
      ((bumpOneFour_contDiff (k := 2)).continuous_deriv (by norm_num)).comp
        ((continuous_norm.pow 2).div_const (R ^ 2))
    have hLap := (contDiff_radialCutoff (d := d) (R := R)).continuous_laplacian
    have hyd := (Real.continuous_rpow_const hβ.le).comp (EuclideanSpace.proj (lastIdx d)).continuous
    have hg_c : ContinuousOn g (closedUpperHalfSpace d \ {x}) :=
      ((hu_cont.mono sdiff_subset).mul hyd.continuousOn).mul
        ((continuousOn_const.mul ((continuousOn_const.mul hψ'.continuousOn).mul
          ((continuousOn_greenKernelDeriv hβ hx).clm_apply continuousOn_id))).add
        ((continuousOn_greenKernelK hβ hx).mul
          (hLap.continuousOn.add (continuousOn_const.mul hψ'.continuousOn))))
    have hsub : (upperHalfSpace d ∩ closedBall (0 : _) (2 * R)) \ {x} ⊆
        closedUpperHalfSpace d \ {x} := fun y ⟨⟨hy1, _⟩, hy2⟩ ↦
      ⟨upperHalfSpace_subset_closedUpperHalfSpace hy1, hy2⟩
    refine (integrableOn_const (hs := ne_top_of_le_ne_top hset_fin
      (measure_mono sdiff_subset))).mono'
      ((hg_c.mono hsub).aestronglyMeasurable hmeas_d)
      (ae_restrict_of_forall_mem hmeas_d fun y hy ↦ hg_bound y hy.1)
  rw [Real.dist_eq, sub_zero]
  change |∫ y in upperHalfSpace d, g y| < ε_tol
  rw [hg_eq, ← Real.norm_eq_abs]
  have hvol_le : volume.real (upperHalfSpace d ∩ closedBall (0 : _) (2 * R)) ≤
      (2 : ℝ) ^ (d : ℝ) * R ^ (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [← Real.mul_rpow two_pos.le hR_pos.le, ← volume_real_closedBall_eq 0 (by positivity)]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
  have hle : ‖∫ y in upperHalfSpace d ∩ closedBall (0 : _) (2 * R), g y‖ ≤
      (2 : ℝ) ^ (d : ℝ) * R ^ (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        B_val := by
    refine (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on hg_int.norm (integrableOn_const (hs := hset_fin)) hset_meas
        hg_bound).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hvol_le hB_nn
  have hR_c : R ^ (d : ℝ) * R ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
  have hsimp : (2 : ℝ) ^ (d : ℝ) * R ^ (d : ℝ) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * B_val = ε_tol / 2 := by
    dsimp only [B_val, C_ann]
    have hre : (2 : ℝ) ^ (d : ℝ) * R ^ (d : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (ε_tol / (2 * ((2 : ℝ) ^ (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          A_c)) * A_c * R ^ (-(d : ℝ))) =
        (R ^ (d : ℝ) * R ^ (-(d : ℝ))) * (ε_tol / 2) *
          (((2 : ℝ) ^ (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * A_c) /
           ((2 : ℝ) ^ (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * A_c)) := by
      ring
    rw [hre, hR_c, div_self hC_pos.ne', one_mul, mul_one]
  linarith

/-- Green's representation formula: for $d \ge 3$ and $\beta > 0$, every classical
$C^2(\overline{\mathbb{R}^d_+})$ solution $u$ of
$\Delta u + \frac{\beta}{y_d} \partial_{y_d} u + F = 0$ in $\mathbb{R}^d_+$ decaying to $0$ at
infinity satisfies $u(x) = \int_{\mathbb{R}^d_+} K_\beta(x, y) y_d^\beta F(y)\, dy$ for all
$x \in \mathbb{R}^d_+$. -/
theorem pde_to_integral_general [NeZero d] (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {F u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsAnisotropicPDESolution β F u)
    (hF_cont : ContinuousOn F (closedUpperHalfSpace d))
    (hF_nonneg : ∀ y ∈ upperHalfSpace d, 0 ≤ F y)
    (hF_int : ∀ x ∈ upperHalfSpace d,
      IntegrableOn (fun y ↦ greenKernelK β x y * y (lastIdx d) ^ β * F y)
        (upperHalfSpace d) volume)
    (hdecay : Filter.Tendsto (fun y ↦ u y)
      (Filter.comap (fun y ↦ ‖y‖) Filter.atTop ⊓ Filter.principal (closedUpperHalfSpace d))
      (nhds 0)) :
    ∀ x ∈ upperHalfSpace d,
      u x = ∫ y in upperHalfSpace d, greenKernelK β x y * y (lastIdx d) ^ β * F y := by
  intro x hx
  have hxd : 0 < x (lastIdx d) := mem_upperHalfSpace_iff.mp hx
  obtain ⟨hu_c2, _, _⟩ := (isAnisotropicPDESolution_iff β F u).mp hu
  let I_inf : ℝ → ℝ := fun R ↦ ∫ y in upperHalfSpace d,
    u y * y (lastIdx d) ^ β *
      (2 * (2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) * greenKernelDeriv β x y y) +
        greenKernelK β x y *
          (Laplacian.laplacian (radialCutoff R) y +
            2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)))
  have hSing1 := tendsto_sing1 hd hβ hu_c2 hx
  have hSing2 := tendsto_sing2 hd hβ hu_c2.continuousOn hx
  have hInf : Tendsto I_inf atTop (𝓝 0) := tendsto_inf hd hβ hu_c2.continuousOn hdecay hx
  have hStep3 : ∀ R : ℝ, ‖x‖ + 1 < R →
      (∫ y in upperHalfSpace d, radialCutoff R y * y (lastIdx d) ^ β * greenKernelK β x y * F y) =
        u x - I_inf R := fun R hR ↦ by
    have hLHS : Tendsto (fun ε ↦ ∫ y in upperHalfSpace d,
          excisionCutoff x ε y * radialCutoff R y * y (lastIdx d) ^ β * greenKernelK β x y * F y)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ y in upperHalfSpace d,
          radialCutoff R y * y (lastIdx d) ^ β * greenKernelK β x y * F y)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ greenKernelK β x y * y (lastIdx d) ^ β * F y) ?_ ?_ (hF_int x hx) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        have hχ_m : Measurable (excisionCutoff x ε) :=
          measurable_const.sub ((bumpOneFour_contDiff (k := 1)).continuous.measurable.comp
            (((continuous_id.sub continuous_const).norm.pow 2).div_const (ε ^ 2)).measurable)
        have hη_m : Measurable (radialCutoff (d := d) R) :=
          (contDiff_radialCutoff (d := d) (R := R)).continuous.measurable
        exact ((hχ_m.mul hη_m).aestronglyMeasurable.mul
          (hF_int x hx).aestronglyMeasurable).congr (Eventually.of_forall fun y ↦ by
            simp only [Pi.mul_apply]; ring)
      · filter_upwards [self_mem_nhdsWithin] with ε _
        filter_upwards [ae_restrict_mem isOpen_upperHalfSpace.measurableSet] with y hy
        have hχ_nn : 0 ≤ excisionCutoff x ε y := sub_nonneg.mpr bumpOneFour.le_one
        have hχ_le : excisionCutoff x ε y ≤ 1 := sub_le_self _ bumpOneFour.nonneg
        have hη_nn : 0 ≤ radialCutoff R y := bumpOneFour.nonneg
        have hη_le : radialCutoff R y ≤ 1 := bumpOneFour.le_one
        have hK_nn := greenKernelK_nonneg hd hβ x y
        have hyd_nn := Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy).le β
        have hF_nn := hF_nonneg y hy
        have hprod_nn : 0 ≤ greenKernelK β x y * y (lastIdx d) ^ β * F y := by positivity
        have hfac : excisionCutoff x ε y * radialCutoff R y ≤ 1 := by nlinarith
        rw [Real.norm_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_right hfac hprod_nn; linarith
      · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_sub_pos_iff.mpr hy))] with ε hε
        rw [excisionCutoff_eq_one_of_two_mul_le hε.1 (by linarith [hε.2]), one_mul]
    have hRHS : Tendsto (fun ε ↦ (∫ y in upperHalfSpace d,
          y (lastIdx d) ^ β * greenKernelK β x y *
            (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
              fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x))) +
        -(∫ y in upperHalfSpace d,
          y (lastIdx d) ^ β * u y *
            (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
              greenKernelDeriv β x y (y - x))) - I_inf R)
        (𝓝[>] (0 : ℝ)) (𝓝 (u x - I_inf R)) := by
      simpa using (hSing1.add hSing2).sub tendsto_const_nhds
    have hEq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∫ y in upperHalfSpace d,
          excisionCutoff x ε y * radialCutoff R y * y (lastIdx d) ^ β * greenKernelK β x y * F y) =
        (∫ y in upperHalfSpace d,
          y (lastIdx d) ^ β * greenKernelK β x y *
            (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
              fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x))) +
        -(∫ y in upperHalfSpace d,
          y (lastIdx d) ^ β * u y *
            (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
              greenKernelDeriv β x y (y - x))) - I_inf R := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hxd) (by norm_num : (0 : ℝ) < 1 / 2))]
        with ε hε
      have hg := green_identity_cutoff hβ hu hF_cont hx hε.1
        (by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)])
      dsimp only [I_inf]; linarith [hg]
    exact tendsto_nhds_unique hLHS (hRHS.congr' (hEq_ev.mono fun _ h ↦ h.symm))
  have hLHS_R : Tendsto
      (fun R ↦ ∫ y in upperHalfSpace d,
        radialCutoff R y * y (lastIdx d) ^ β * greenKernelK β x y * F y)
      atTop (𝓝 (∫ y in upperHalfSpace d, greenKernelK β x y * y (lastIdx d) ^ β * F y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ greenKernelK β x y * y (lastIdx d) ^ β * F y) ?_ ?_ (hF_int x hx) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
      have hηm := (contDiff_radialCutoff (d := d) (R := R)).continuous.measurable
      exact (hηm.aestronglyMeasurable.mul (hF_int x hx).aestronglyMeasurable).congr
        (Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
      filter_upwards [ae_restrict_mem isOpen_upperHalfSpace.measurableSet] with y hy
      have hη_nn : 0 ≤ radialCutoff R y := bumpOneFour.nonneg
      have hη_le : radialCutoff R y ≤ 1 := bumpOneFour.le_one
      have hK_nn := greenKernelK_nonneg hd hβ x y
      have hyd_nn := Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy).le β
      have hF_nn := hF_nonneg y hy
      rw [Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_right hη_le
        (by positivity : 0 ≤ greenKernelK β x y * y (lastIdx d) ^ β * F y)
      linarith
    · filter_upwards with y
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max ‖y‖ 0)] with R hR
      rw [radialCutoff_eq_one_of_norm_le (lt_of_le_of_lt (le_max_right _ _) hR)
        (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hR))]; ring
  have hRHS_R : Tendsto (fun R ↦ u x - I_inf R) atTop (𝓝 (u x)) := by
    simpa using tendsto_const_nhds.sub hInf
  exact (tendsto_nhds_unique hLHS_R
    (hRHS_R.congr' ((eventually_gt_atTop (‖x‖ + 1)).mono fun R hR ↦ (hStep3 R hR).symm))).symm

/-! ### Section 4: Critical-Decay Integrability, Scalar and System Equivalence -/

theorem integrableOn_greenKernel_mul_pow_of_decay [NeZero d] (hd : 3 ≤ d)
    {β p q c : ℝ} (hβ : 0 < β) (hp : 0 < p) (hpq : 2 < p * q) (hc : 0 < c)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cont : ContinuousOn v (closedUpperHalfSpace d))
    (hv_pos : ∀ y ∈ closedUpperHalfSpace d, 0 < v y)
    (hv_decay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ y ∈ closedUpperHalfSpace d, R < ‖y‖ →
      v y ≤ C * ‖y‖ ^ (-q))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d) :
    IntegrableOn (fun y ↦ greenKernelK β x y * y (lastIdx d) ^ β * (c * (v y) ^ p))
      (upperHalfSpace d) volume := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hx
  obtain ⟨C, R, hC, hR, hdec⟩ := hv_decay
  let R₀ : ℝ := max R (2 * ‖x‖ + 1)
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hR (le_max_left _ _)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    greenKernelK β x y * y (lastIdx d) ^ β * (c * (v y) ^ p)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (upperHalfSpace d)) := by
    have hae : (upperHalfSpace d \ {x} : Set _) =ᵐ[volume] upperHalfSpace d :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton x))
    rw [← Measure.restrict_congr_set hae]
    have hsub : upperHalfSpace d \ {x} ⊆ closedUpperHalfSpace d \ {x} :=
      sdiff_subset_sdiff_left upperHalfSpace_subset_closedUpperHalfSpace
    have hvp : ContinuousOn (fun y ↦ (v y) ^ p) (upperHalfSpace d \ {x}) := fun y hy ↦
      (hv_cont.mono (hsub.trans sdiff_subset) y hy).rpow_const (Or.inl (hv_pos y (hsub hy).1).ne')
    exact ((((continuousOn_greenKernelK hβ hx).mono hsub).mul
      (((Real.continuous_rpow_const hβ.le).comp
        (EuclideanSpace.proj (lastIdx d)).continuous).continuousOn)).mul
      (continuousOn_const.mul hvp)).aestronglyMeasurable
      (isOpen_upperHalfSpace.measurableSet.diff (measurableSet_singleton x))
  have hnear : IntegrableOn f (upperHalfSpace d ∩ closedBall 0 R₀) volume := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : _) R₀).inter_right
      isClosed_closedUpperHalfSpace).exists_bound_of_continuousOn
      (hv_cont.mono inter_subset_right)
    let M' := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right _ _
    have hdom_ball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ (2 - (d : ℝ)))
        (ball x (R₀ + ‖x‖ + 1)) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith) x
    have hsub_ball : upperHalfSpace d ∩ closedBall 0 R₀ ⊆ ball x (R₀ + ‖x‖ + 1) :=
      fun y ⟨_, hy⟩ ↦ by
        rw [mem_ball, dist_eq_norm]
        have h1 : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := by simpa [sub_eq_add_neg] using norm_add_le y (-x)
        linarith [(by simpa [mem_closedBall, dist_zero_right] using hy : ‖y‖ ≤ R₀)]
    refine ((hdom_ball.mono_set hsub_ball).const_mul
      (greenUpperBoundConst d β * (c * M' ^ p))).mono'
      (hf_meas.mono_set inter_subset_left) ?_
    filter_upwards [ae_restrict_mem
      (isOpen_upperHalfSpace.measurableSet.inter isClosed_closedBall.measurableSet),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y ⟨hy_uhs, hy_ball⟩ hy_ne
    have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace hy_uhs
    have hK_le := greenKernelK_mul_lastIdx_rpow_le hd hβ hx_cl hy_cl (Ne.symm hy_ne)
    have hv_le : v y ≤ M' := by
      have h := hM y ⟨hy_ball, hy_cl⟩; rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_left _ _))
    have hvp_le := Real.rpow_le_rpow (hv_pos y hy_cl).le hv_le hp.le
    have hK_nn := greenKernelK_nonneg hd hβ x y
    have hyd_nn := Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_uhs).le β
    have hvp_nn := Real.rpow_nonneg (hv_pos y hy_cl).le p
    rw [Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul hK_le (mul_le_mul_of_nonneg_left hvp_le hc.le) (by positivity)
      (mul_nonneg (greenUpperBoundConst_pos hd hβ).le (Real.rpow_nonneg (norm_nonneg _) _))
    linarith
  have hfar : IntegrableOn f (upperHalfSpace d ∩ (closedBall 0 R₀)ᶜ) volume := by
    have hdom_far : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 - (d : ℝ) - p * q))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ volume := by
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
        ⟨0, EuclideanSpace.single (lastIdx d) 1, fun h ↦ by
          have := congrArg norm h
          rw [norm_zero, norm_euclideanSingle_one] at this; norm_num at this⟩
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR₀, finrank_euclideanSpace_fin]
      linarith
    let K_far : ℝ := greenUpperBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 2) * (c * C ^ p)
    refine ((hdom_far.mono_set inter_subset_right).const_mul K_far).mono'
      (hf_meas.mono_set inter_subset_left) ?_
    filter_upwards [ae_restrict_mem
      (isOpen_upperHalfSpace.measurableSet.inter isClosed_closedBall.measurableSet.compl)]
      with y ⟨hy_uhs, hy_far⟩
    have hy_cl := upperHalfSpace_subset_closedUpperHalfSpace hy_uhs
    have hgt : R₀ < ‖y‖ := by
      simpa [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hy_far
    have hy_pos : 0 < ‖y‖ := lt_trans hR₀ hgt
    have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
        rw [norm_sub_rev]; simpa [sub_add_cancel] using norm_add_le (y - x) x
      linarith [le_max_right R (2 * ‖x‖ + 1)]
    have hne : x ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hxy_ge; linarith
    have hK_le : greenKernelK β x y * y (lastIdx d) ^ β ≤
        greenUpperBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 2) * ‖y‖ ^ (2 - (d : ℝ)) := by
      refine (greenKernelK_mul_lastIdx_rpow_le hd hβ hx_cl hy_cl hne).trans ?_
      have hrp := Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy_ge
        (by linarith : 2 - (d : ℝ) ≤ 0)
      rw [div_two_rpow_eq hy_pos, show -(2 - (d : ℝ)) = (d : ℝ) - 2 by ring] at hrp
      have := mul_le_mul_of_nonneg_left hrp (greenUpperBoundConst_pos hd hβ).le; linarith
    have hvp_le : (v y) ^ p ≤ C ^ p * ‖y‖ ^ (-(p * q)) := by
      have h2 := Real.rpow_le_rpow (hv_pos y hy_cl).le
        (hdec y hy_cl (lt_of_le_of_lt (le_max_left _ _) hgt)) hp.le
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hy_pos.le _),
        ← Real.rpow_mul hy_pos.le, show (-q) * p = -(p * q) by ring] at h2
      exact h2
    have hK_nn := greenKernelK_nonneg hd hβ x y
    have hyd_nn := Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_uhs).le β
    have hvp_nn := Real.rpow_nonneg (hv_pos y hy_cl).le p
    rw [Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul hK_le (mul_le_mul_of_nonneg_left hvp_le hc.le) (by positivity)
      (by have := (greenUpperBoundConst_pos hd hβ).le; positivity)
    have hpow_comb : ‖y‖ ^ (2 - (d : ℝ)) * ‖y‖ ^ (-(p * q)) = ‖y‖ ^ (2 - (d : ℝ) - p * q) := by
      rw [← Real.rpow_add hy_pos]; congr 1
    have hring : greenUpperBoundConst d β * (2 : ℝ) ^ ((d : ℝ) - 2) * ‖y‖ ^ (2 - (d : ℝ)) *
        (c * (C ^ p * ‖y‖ ^ (-(p * q)))) =
        K_far * (‖y‖ ^ (2 - (d : ℝ)) * ‖y‖ ^ (-(p * q))) := by dsimp only [K_far]; ring
    rw [hring, hpow_comb] at hmul; exact hmul
  rw [show upperHalfSpace d =
      (upperHalfSpace d ∩ closedBall 0 R₀) ∪ (upperHalfSpace d ∩ (closedBall 0 R₀)ᶜ) by
    rw [← inter_union_distrib_left, union_compl_self, inter_univ]]
  exact hnear.union hfar

theorem tendsto_zero_of_rpow_decay [NeZero d] {q : ℝ} (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_nn : ∀ y ∈ closedUpperHalfSpace d, 0 ≤ u y)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ y ∈ closedUpperHalfSpace d, R < ‖y‖ →
      u y ≤ C * ‖y‖ ^ (-q)) :
    Tendsto u (comap (fun y ↦ ‖y‖) atTop ⊓ principal (closedUpperHalfSpace d)) (𝓝 0) := by
  obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
  refine squeeze_zero' (g := fun y : EuclideanSpace ℝ (Fin d) ↦ C * ‖y‖ ^ (-q)) ?_ ?_ ?_
  · rw [eventually_inf_principal]; exact Eventually.of_forall hu_nn
  · rw [eventually_inf_principal, eventually_comap]
    filter_upwards [eventually_gt_atTop R] with r hr y rfl hy
    exact hdec y hy hr
  · exact ((by simpa using (tendsto_rpow_neg_atTop hq).const_mul C :
      Tendsto (fun r : ℝ ↦ C * r ^ (-q)) atTop (𝓝 0)).comp tendsto_comap).mono_left inf_le_left

/-- Every positive $C^2(\overline{\mathbb{R}^{n+1}_+})$ solution $\bar{u}$ of the critical
anisotropic PDE $\Delta \bar{u} + \frac{b-1}{y_{n+1}} \partial_{y_{n+1}} \bar{u} +
\bar{c} \bar{u}^{\tilde{\tau}} = 0$ with decay $\bar{u}(x) = O(|x|^{-(n+b-2)})$ is a positive
solution of the corresponding integral equation. -/
theorem lemma_3_2_pde_to_integral (hn : 3 ≤ n) {b cBar : ℝ}
    (hb : 1 < b) (hcBar : 0 < cBar)
    {uBar : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (huBar_pos : ∀ x ∈ closedUpperHalfSpace (n + 1), 0 < uBar x)
    (huBar_pde : IsAnisotropicPDESolution (b - 1) (fun y ↦ cBar * (uBar y) ^ critExp n b) uBar)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧
      ∀ x ∈ closedUpperHalfSpace (n + 1), R < ‖x‖ → uBar x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) :
    IsPositiveIntegralSolution (b - 1) (fun t ↦ cBar * t ^ critExp n b) uBar := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hβ : 0 < b - 1 := by linarith
  have hp : 0 < critExp n b := critExp_pos hn (by linarith)
  have hq : 0 < (n : ℝ) + b - 2 := by linarith
  have hpq : 2 < critExp n b * ((n : ℝ) + b - 2) := by
    rw [critExp_def, div_mul_cancel₀ _ hq.ne']; linarith
  have hu_cont : ContinuousOn uBar (closedUpperHalfSpace (n + 1)) :=
    ((isAnisotropicPDESolution_iff _ _ _).mp huBar_pde).1.continuousOn
  have hF_cont : ContinuousOn (fun y ↦ cBar * (uBar y) ^ critExp n b)
      (closedUpperHalfSpace (n + 1)) :=
    continuousOn_const.mul fun y hy ↦ (hu_cont y hy).rpow_const (Or.inl (huBar_pos y hy).ne')
  have hF_int : ∀ x ∈ upperHalfSpace (n + 1),
      IntegrableOn (fun y ↦ greenKernelK (b - 1) x y * y (lastIdx (n + 1)) ^ (b - 1) *
        (cBar * (uBar y) ^ critExp n b)) (upperHalfSpace (n + 1)) volume := fun x hx ↦
    integrableOn_greenKernel_mul_pow_of_decay (by omega : 3 ≤ n + 1) hβ hp hpq hcBar
      hu_cont huBar_pos hdecay hx
  have hrep := pde_to_integral_general (by omega : 3 ≤ n + 1) hβ huBar_pde hF_cont
    (fun y hy ↦ mul_nonneg hcBar.le (Real.rpow_nonneg
      (huBar_pos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).le _)) hF_int
    (tendsto_zero_of_rpow_decay hq (fun y hy ↦ (huBar_pos y hy).le) hdecay)
  rw [isPositiveIntegralSolution_def, isIntegralEquationSolution_def]
  exact ⟨⟨hu_cont, fun x hx ↦ (huBar_pos x hx).le, fun x hx ↦ ⟨hF_int x hx, hrep x hx⟩⟩, huBar_pos⟩

/-- Every positive $C^2(\overline{\mathbb{R}^{n+1}_+})$ solution pair $(\bar{u}, \bar{v})$ of
the critical anisotropic elliptic system with decay $O(|x|^{-(n+b-2)})$ is a positive solution
of the corresponding coupled integral system. -/
theorem system_pde_to_integral (hn : 3 ≤ n) {b c₁ c₂ : ℝ}
    (hb : 1 < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {uBar vBar : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hpos : ∀ x ∈ closedUpperHalfSpace (n + 1), 0 < uBar x ∧ 0 < vBar x)
    (huBar_pde : IsAnisotropicPDESolution (b - 1) (fun y ↦ c₁ * (vBar y) ^ critExp n b) uBar)
    (hvBar_pde : IsAnisotropicPDESolution (b - 1) (fun y ↦ c₂ * (uBar y) ^ critExp n b) vBar)
    (hdecay : ∃ C R, 0 < C ∧ 0 < R ∧
      ∀ x ∈ closedUpperHalfSpace (n + 1), R < ‖x‖ →
        uBar x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) ∧ vBar x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2))) :
    IsPositiveIntegralSystemSolution (b - 1)
      (fun t ↦ c₁ * t ^ critExp n b) (fun t ↦ c₂ * t ^ critExp n b) uBar vBar := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hβ : 0 < b - 1 := by linarith
  have hp : 0 < critExp n b := critExp_pos hn (by linarith)
  have hq : 0 < (n : ℝ) + b - 2 := by linarith
  have hpq : 2 < critExp n b * ((n : ℝ) + b - 2) := by
    rw [critExp_def, div_mul_cancel₀ _ hq.ne']; linarith
  have hu_cont : ContinuousOn uBar (closedUpperHalfSpace (n + 1)) :=
    ((isAnisotropicPDESolution_iff _ _ _).mp huBar_pde).1.continuousOn
  have hv_cont : ContinuousOn vBar (closedUpperHalfSpace (n + 1)) :=
    ((isAnisotropicPDESolution_iff _ _ _).mp hvBar_pde).1.continuousOn
  obtain ⟨C, R, hC, hR, hdec⟩ := hdecay
  have hdec_u : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace (n + 1), R < ‖x‖ →
      uBar x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) := ⟨C, R, hC, hR, fun x hx h ↦ (hdec x hx h).1⟩
  have hdec_v : ∃ C R, 0 < C ∧ 0 < R ∧ ∀ x ∈ closedUpperHalfSpace (n + 1), R < ‖x‖ →
      vBar x ≤ C * ‖x‖ ^ (-((n : ℝ) + b - 2)) := ⟨C, R, hC, hR, fun x hx h ↦ (hdec x hx h).2⟩
  have hF1_cont : ContinuousOn (fun y ↦ c₁ * (vBar y) ^ critExp n b)
      (closedUpperHalfSpace (n + 1)) :=
    continuousOn_const.mul fun y hy ↦ (hv_cont y hy).rpow_const (Or.inl (hpos y hy).2.ne')
  have hF2_cont : ContinuousOn (fun y ↦ c₂ * (uBar y) ^ critExp n b)
      (closedUpperHalfSpace (n + 1)) :=
    continuousOn_const.mul fun y hy ↦ (hu_cont y hy).rpow_const (Or.inl (hpos y hy).1.ne')
  have hF1_int : ∀ x ∈ upperHalfSpace (n + 1),
      IntegrableOn (fun y ↦ greenKernelK (b - 1) x y * y (lastIdx (n + 1)) ^ (b - 1) *
        (c₁ * (vBar y) ^ critExp n b)) (upperHalfSpace (n + 1)) volume := fun x hx ↦
    integrableOn_greenKernel_mul_pow_of_decay (by omega : 3 ≤ n + 1) hβ hp hpq hc₁
      hv_cont (fun y hy ↦ (hpos y hy).2) hdec_v hx
  have hF2_int : ∀ x ∈ upperHalfSpace (n + 1),
      IntegrableOn (fun y ↦ greenKernelK (b - 1) x y * y (lastIdx (n + 1)) ^ (b - 1) *
        (c₂ * (uBar y) ^ critExp n b)) (upperHalfSpace (n + 1)) volume := fun x hx ↦
    integrableOn_greenKernel_mul_pow_of_decay (by omega : 3 ≤ n + 1) hβ hp hpq hc₂
      hu_cont (fun y hy ↦ (hpos y hy).1) hdec_u hx
  have hrep_u := pde_to_integral_general (by omega : 3 ≤ n + 1) hβ huBar_pde hF1_cont
    (fun y hy ↦ mul_nonneg hc₁.le (Real.rpow_nonneg
      (hpos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).2.le _)) hF1_int
    (tendsto_zero_of_rpow_decay hq (fun y hy ↦ (hpos y hy).1.le) hdec_u)
  have hrep_v := pde_to_integral_general (by omega : 3 ≤ n + 1) hβ hvBar_pde hF2_cont
    (fun y hy ↦ mul_nonneg hc₂.le (Real.rpow_nonneg
      (hpos y (upperHalfSpace_subset_closedUpperHalfSpace hy)).1.le _)) hF2_int
    (tendsto_zero_of_rpow_decay hq (fun y hy ↦ (hpos y hy).2.le) hdec_v)
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def]
  exact ⟨⟨hu_cont, hv_cont, fun x hx ↦ ⟨(hpos x hx).1.le, (hpos x hx).2.le⟩,
    fun x hx ↦ ⟨hF1_int x hx, hrep_u x hx⟩, fun x hx ↦ ⟨hF2_int x hx, hrep_v x hx⟩⟩, hpos⟩


end Papers.arxiv_2107_03902
