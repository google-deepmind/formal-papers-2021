module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_00768.GlobalEnergyCorollary
public import Papers.arxiv_2102_00768.CutoffSobolev

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Base Estimates for Localized Weighted Energy

Establishes the cutoff Gaussian integration-by-parts boundary estimate, localized energy
decompositions, continuity of `localEnergy` and its similarity-time derivative, slab derivative
estimates, upper energy bound, and potential-controlled lower bound for `localEnergy`
parameterized in $\gamma \ge 0$ (`HasGlobalSimilarityBounds`), supporting
`Papers.arxiv-2102.00768.LocalEnergy` (`\label{ap:upELc}`, Proposition 2.6, Lemmas 2.7–2.8).

## Main declarations

- **Cutoff Gaussian positivity & IBP**: `integral_radialCutoff_sq_gaussianWeight_pos`,
  `exists_ibp_radialCutoff_cross_bound`.
- **Localized energy decompositions & continuity**: `localEnergy_split`,
  `localEnergy_split_nonlinearity`, `scaled_potential_sub_main_integral_le`,
  `continuousOn_localEnergy`, `continuousOn_deriv_localEnergy`.
- **Slab derivative & half-sided local energy bounds**: `localEnergy_slab_deriv_bound`,
  `localEnergy_upper_bound_of_globalBounds`, `neg_localEnergy_le_potential_bound`.

## Source correspondence

Formalizes the cutoff IBP step (`\eqref{1nov3}`, `\eqref{1fev6}`), the upper-bound half of
Appendix C (`\label{ap:upELc}`, `\eqref{E011bis2020}`–`\eqref{bis222}`), and the remainder
bounds shared with Lemma 2.8 (`\label{lemm:tmpq2}`) in `main.tex`
(`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Part 1: Cutoff bounds, positive weighted mass, and Gaussian IBP boundary lemma -/

private lemma log_two_add_sq_pos_loc (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith [sq_nonneg u])

private lemma rpow_neg_le_of_Icc_one {s τ r : ℝ} (hs1 : 1 ≤ s) (hτ : τ ∈ Icc s (s + 1)) :
    τ ^ (-r) ≤ (2 : ℝ) ^ |r| * s ^ (-r) := by
  have hs0 : 0 < s := by linarith only [hs1]
  have hτ0 : 0 < τ := by linarith only [hs0, hτ.1]
  rcases le_or_gt 0 r with hr | hr
  · exact (Real.rpow_le_rpow_of_nonpos hs0 hτ.1 (by linarith only [hr])).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hs0.le (-r))
        (Real.one_le_rpow one_le_two (abs_nonneg r)))
  · have h1 := Real.rpow_le_rpow hτ0.le (by linarith only [hs1, hτ.2] : τ ≤ 2 * s)
      (by linarith only [hr] : 0 ≤ -r)
    rw [Real.mul_rpow zero_le_two hs0.le, show (2 : ℝ) ^ (-r) = (2 : ℝ) ^ |r| by
      rw [abs_of_neg hr]] at h1
    exact h1

private lemma integrable_mul_sq_gaussianWeight {N : ℕ} {f ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    {M : ℝ} (hf : Integrable (fun y ↦ f y * gaussianWeight y) volume)
    (hψ : Continuous ψ) (hM : ∀ y, |ψ y| ≤ M) :
    Integrable (fun y ↦ f y * (ψ y) ^ 2 * gaussianWeight y) volume := by
  refine ((hf.abs.const_mul (M ^ 2)).mono'
    ((hf.aestronglyMeasurable.mul (hψ.pow 2).aestronglyMeasurable).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring))
    (ae_of_all _ fun y ↦ ?_))
  have hψ2 : (ψ y) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)),
    abs_of_pos (gaussianWeight_pos y), abs_mul, abs_of_pos (gaussianWeight_pos y)]
  calc |f y| * (ψ y) ^ 2 * gaussianWeight y
      = (ψ y) ^ 2 * (|f y| * gaussianWeight y) := by ring
    _ ≤ M ^ 2 * (|f y| * gaussianWeight y) :=
        mul_le_mul_of_nonneg_right hψ2 (mul_nonneg (abs_nonneg _) (gaussianWeight_pos y).le)

private lemma exists_radialCutoff_iteratedFDeriv_two_bound {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ M₂ > 0, ∀ y : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ 2 (radialCutoff R) y‖ ≤ M₂ := by
  have hψ2 : ContDiff ℝ 2 (radialCutoff (N := N) R) := (contDiff_radialCutoff hR).of_le (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N))
    (2 * R)).exists_bound_of_continuousOn
    (continuous_norm.comp (hψ2.continuous_iteratedFDeriv le_rfl)).continuousOn
  refine ⟨max 1 M₀, by positivity, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 (2 * R)
  · exact (Real.norm_eq_abs _ ▸ le_abs_self _ |>.trans (hM₀ y hy)).trans (le_max_right 1 M₀)
  · have hev0 : radialCutoff R =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      exact radialCutoff_eq_zero_of_notMem_ball hR fun hb ↦ hz (Metric.ball_subset_closedBall hb)
    have h0 : iteratedFDeriv ℝ 2 (radialCutoff R) y = 0 := by
      rw [hev0.iteratedFDeriv ℝ 2 |>.eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]; rfl
    rw [h0, norm_zero]; exact (le_max_left 1 M₀).trans' zero_le_one

/-- Positivity of the Gaussian-weighted $L^2$ mass of the radial cutoff `radialCutoff R` for
$R > 0$ in every dimension $N \ge 0$. -/
theorem integral_radialCutoff_sq_gaussianWeight_pos {N : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < ∫ y : EuclideanSpace ℝ (Fin N), (radialCutoff R y) ^ 2 * gaussianWeight y := by
  let ψ := radialCutoff (N := N) R
  let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
  let c : ℝ := Real.exp (-R ^ 2 / 4)
  have hint_all : Integrable (fun y ↦ (ψ y) ^ 2 * gaussianWeight y) volume :=
    (integrable_gaussianWeight.const_mul 1).mono'
      ((((contDiff_radialCutoff hR).continuous.pow 2).mul
        contDiff_gaussianWeight.continuous).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)),
          abs_of_pos (gaussianWeight_pos y), one_mul]
        exact mul_le_of_le_one_left (gaussianWeight_pos y).le
          (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y)))
  have h1 : c * volume.real B ≤ ∫ y in B, (ψ y) ^ 2 * gaussianWeight y := by
    rw [show c * volume.real B = ∫ _ in B, c by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on
      ((continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ c)
        (Metric.closedBall 0 R)).integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall)
      hint_all.integrableOn measurableSet_ball fun y hy ↦ ?_
    have hyn : ‖y‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le 2
    rw [show ψ y = 1 from radialCutoff_eq_one_of_mem_ball hy, one_pow, one_mul,
      gaussianWeight_def]
    exact Real.exp_le_exp.mpr (by linarith only [hyn])
  have h2 : ∫ y in B, (ψ y) ^ 2 * gaussianWeight y ≤ ∫ y, (ψ y) ^ 2 * gaussianWeight y :=
    setIntegral_le_integral hint_all
      (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
  linarith only [mul_pos (Real.exp_pos (-R ^ 2 / 4)) hB_pos, h1, h2]

/-- Gaussian integration-by-parts bound (`\eqref{1nov3}` / `\eqref{1fev6}`): for any bounded
$C^1$ function $v$ with bounded gradient, `|-4 ∫ v ψ ⟪∇ v, ∇ ψ⟫ ρ| ≤ C_IBP ∫ v^2 ρ`
where `ψ = radialCutoff R`. -/
theorem exists_ibp_radialCutoff_cross_bound {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ C_IBP > 0, ∀ (v : EuclideanSpace ℝ (Fin N) → ℝ),
      ContDiff ℝ 1 v → (∃ B ≥ 0, ∀ y, |v y| ≤ B ∧ ‖∇ v y‖ ≤ B) →
      |-4 * ∫ y, v y * radialCutoff R y * ⟪∇ v y, ∇ (radialCutoff R) y⟫_ℝ *
          gaussianWeight y| ≤
        C_IBP * ∫ y, (v y) ^ 2 * gaussianWeight y := by
  let ψ := radialCutoff (N := N) R
  obtain ⟨M, hM, hψ_bds⟩ := exists_radialCutoff_deriv_bounds (N := N) hR
  obtain ⟨M₂, _, hψ2_bd⟩ := exists_radialCutoff_iteratedFDeriv_two_bound (N := N) hR
  have hψ_cd2 : ContDiff ℝ 2 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  let C_IBP : ℝ := 2 * (1 + R) * M + 2 * M ^ 2
  refine ⟨C_IBP, by dsimp only [C_IBP]; positivity, fun v hv ⟨B, hB, hv_bd⟩ ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ y * (v y) ^ 2
  have hφ_cd1 : ContDiff ℝ 1 φ := hψ_cd1.mul (by simpa [sq] using hv.mul hv)
  let Cφ : ℝ := 3 * M * B ^ 2 + 1
  have hv_sq : ∀ y, (v y) ^ 2 ≤ B ^ 2 := fun y ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd y).1 2
  have hou : ∀ y, |(Δ ψ y - 1 / 2 * ⟪y, ∇ ψ y⟫_ℝ) * ψ y| ≤ (1 + R) * M := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall 0 (2 * R)
    · have hin : |1 / 2 * ⟪y, ∇ ψ y⟫_ℝ| ≤ R * M := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have := (abs_real_inner_le_norm y (∇ ψ y)).trans (mul_le_mul
          (mem_closedBall_zero_iff.mp hy) (hψ_bds y).2.1 (norm_nonneg _) (by positivity))
        linarith only [this]
      have h1 : |Δ ψ y - 1 / 2 * ⟪y, ∇ ψ y⟫_ℝ| ≤ (1 + R) * M :=
        (abs_sub _ _).trans (by linarith only [(hψ_bds y).2.2, hin])
      have hψ1 : |ψ y| ≤ 1 := by
        dsimp only [ψ]; rw [abs_of_nonneg (radialCutoff_nonneg R y)]
        exact radialCutoff_le_one R y
      rw [abs_mul]
      exact (mul_le_mul h1 hψ1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    · rw [show ψ y = 0 from radialCutoff_eq_zero_of_notMem_ball hR
        fun hb ↦ hy (Metric.ball_subset_closedBall hb), mul_zero, abs_zero]
      positivity
  have hibp := integral_laplacian_sub_half_inner_mul_gaussianWeight hψ_cd2 hφ_cd1
    (le_trans hM.le (le_max_left M M₂)) (by positivity : 0 ≤ Cφ) (k := 0)
    (fun y ↦ (hψ_bds y).2.1.trans (le_max_left _ _))
    (fun y ↦ (hψ2_bd y).trans (le_max_right _ _))
    (fun y ↦ by
      dsimp only [φ]; rw [abs_mul, abs_of_nonneg (sq_nonneg (v y)), pow_zero]
      have hm := mul_le_mul (hψ_bds y).1 (hv_sq y) (sq_nonneg _) hM.le
      dsimp only [Cφ]; nlinarith only [hm, mul_nonneg hM.le (sq_nonneg B)])
    (fun y ↦ by
      dsimp only [φ]; rw [hasGradientAt_mul_sq hψ_cd1 hv y, pow_zero]
      have h1 : ‖(v y) ^ 2 • ∇ ψ y‖ ≤ M * B ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul (hv_sq y) (hψ_bds y).2.1 (norm_nonneg _) (sq_nonneg B)).trans_eq
          (by ring)
      have h2 : ‖(2 * ψ y * v y) • ∇ v y‖ ≤ 2 * M * B ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [mul_le_mul (mul_le_mul (hψ_bds y).1 (hv_bd y).1 (abs_nonneg _) hM.le)
          (hv_bd y).2 (norm_nonneg _) (mul_nonneg hM.le hB)]
      have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
      dsimp only [Cφ]; nlinarith only [htri, mul_nonneg hM.le (sq_nonneg B)])
  have hgrad_ψ : Continuous (∇ ψ) :=
    (toDual ℝ _).symm.continuous.comp (hψ_cd1.continuous_fderiv one_ne_zero)
  have hgrad_v : Continuous (∇ v) :=
    (toDual ℝ _).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)
  have hint_g1 : Integrable (fun y ↦ ‖∇ ψ y‖ ^ 2 * (v y) ^ 2 * gaussianWeight y) :=
    integrable_mul_gaussianWeight_of_bound (C := M ^ 2 * B ^ 2) (k := 0)
      ((hgrad_ψ.norm.pow 2).mul (hv.continuous.pow 2)).aestronglyMeasurable fun y ↦ by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), pow_zero]
        nlinarith only [mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hψ_bds y).2.1 2)
          (hv_sq y) (sq_nonneg _) (sq_nonneg M), mul_nonneg (sq_nonneg M) (sq_nonneg B)]
  have hint_g2 : Integrable (fun y ↦ v y * ψ y * ⟪∇ v y, ∇ ψ y⟫_ℝ * gaussianWeight y) :=
    integrable_mul_gaussianWeight_of_bound (C := M ^ 2 * B ^ 2) (k := 0)
      (((hv.continuous.mul hψ_cd1.continuous).mul (hgrad_v.inner hgrad_ψ)).aestronglyMeasurable)
      fun y ↦ by
        rw [abs_mul, abs_mul, pow_zero]
        have hm := mul_le_mul (mul_le_mul (hv_bd y).1 (hψ_bds y).1 (abs_nonneg _) hB)
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hv_bd y).2 (hψ_bds y).2.1 (norm_nonneg _) hB))
          (abs_nonneg _) (mul_nonneg hB hM.le)
        nlinarith only [hm, mul_nonneg (sq_nonneg M) (sq_nonneg B)]
  have hint_ou : Integrable (fun y ↦ (Δ ψ y - 1 / 2 * ⟪y, ∇ ψ y⟫_ℝ) * ψ y *
      (v y) ^ 2 * gaussianWeight y) :=
    integrable_mul_gaussianWeight_of_bound (C := (1 + R) * M * B ^ 2) (k := 0)
      ((((hψ_cd2.laplacian (m := 0) le_rfl).continuous.sub
        (continuous_const.mul (continuous_id.inner hgrad_ψ))).mul hψ_cd1.continuous).mul
        (hv.continuous.pow 2)).aestronglyMeasurable fun y ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (v y)), pow_zero]
        nlinarith only [mul_le_mul (hou y) (hv_sq y) (sq_nonneg _) (by positivity),
          mul_nonneg (by positivity : 0 ≤ (1 + R) * M) (sq_nonneg B)]
  have hint_v2 : Integrable (fun y ↦ (v y) ^ 2 * gaussianWeight y) :=
    integrable_mul_gaussianWeight_of_bound (C := B ^ 2) (k := 0)
      (hv.continuous.pow 2).aestronglyMeasurable fun y ↦ by
        rw [abs_of_nonneg (sq_nonneg (v y)), pow_zero]; nlinarith only [hv_sq y, sq_nonneg B]
  have hgrad_phi : ∀ y, ⟪∇ ψ y, ∇ φ y⟫_ℝ * gaussianWeight y =
      ‖∇ ψ y‖ ^ 2 * (v y) ^ 2 * gaussianWeight y +
      2 * (v y * ψ y * ⟪∇ v y, ∇ ψ y⟫_ℝ * gaussianWeight y) := fun y ↦ by
    dsimp only [φ]
    rw [hasGradientAt_mul_sq hψ_cd1 hv y, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (∇ ψ y) (∇ v y)]; ring
  have hlhs_eq : ∫ y, ⟪∇ ψ y, ∇ φ y⟫_ℝ * gaussianWeight y =
      (∫ y, ‖∇ ψ y‖ ^ 2 * (v y) ^ 2 * gaussianWeight y) +
      2 * (∫ y, v y * ψ y * ⟪∇ v y, ∇ ψ y⟫_ℝ * gaussianWeight y) := by
    rw [integral_congr_ae (ae_of_all _ hgrad_phi)]
    have hcm := integral_const_mul (μ := volume) (2 : ℝ)
      (fun y ↦ v y * ψ y * ⟪∇ v y, ∇ ψ y⟫_ℝ * gaussianWeight y)
    convert integral_add hint_g1 (hint_g2.const_mul 2) using 1
    rw [show (∫ y, 2 * (v y * ψ y * ⟪∇ v y, ∇ ψ y⟫_ℝ * gaussianWeight y)) =
      2 * (∫ y, v y * ψ y * ⟪∇ v y, ∇ ψ y⟫_ℝ * gaussianWeight y) from by
        simpa only [mul_assoc] using hcm]
  have hou_eq : ∫ y, (Δ ψ y - 1 / 2 * ⟪y, ∇ ψ y⟫_ℝ) * φ y * gaussianWeight y =
      ∫ y, (Δ ψ y - 1 / 2 * ⟪y, ∇ ψ y⟫_ℝ) * ψ y * (v y) ^ 2 * gaussianWeight y :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [φ]; ring)
  rw [hlhs_eq, hou_eq] at hibp
  have hcross_eq : -4 * (∫ y, v y * ψ y * ⟪∇ v y, ∇ ψ y⟫_ℝ * gaussianWeight y) =
      2 * (∫ y, (Δ ψ y - 1 / 2 * ⟪y, ∇ ψ y⟫_ℝ) * ψ y * (v y) ^ 2 * gaussianWeight y) +
      2 * (∫ y, ‖∇ ψ y‖ ^ 2 * (v y) ^ 2 * gaussianWeight y) := by rw [hibp]; ring
  have h1 : |∫ y, (Δ ψ y - 1 / 2 * ⟪y, ∇ ψ y⟫_ℝ) * ψ y * (v y) ^ 2 * gaussianWeight y| ≤
      ((1 + R) * M) * (∫ y, (v y) ^ 2 * gaussianWeight y) := by
    refine abs_integral_le_integral_abs.trans ?_; rw [← integral_const_mul]
    refine integral_mono hint_ou.abs (hint_v2.const_mul ((1 + R) * M)) fun y ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (v y)), abs_of_pos (gaussianWeight_pos y)]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hou y) (sq_nonneg (v y))) (gaussianWeight_pos y).le]
  have h2 : |∫ y, ‖∇ ψ y‖ ^ 2 * (v y) ^ 2 * gaussianWeight y| ≤
      M ^ 2 * (∫ y, (v y) ^ 2 * gaussianWeight y) := by
    rw [abs_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (gaussianWeight_pos y).le), ← integral_const_mul]
    refine integral_mono hint_g1 (hint_v2.const_mul (M ^ 2)) fun y ↦ ?_
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hψ_bds y).2.1 2) (sq_nonneg (v y)))
      (gaussianWeight_pos y).le]
  rw [hcross_eq]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |∫ y, (Δ ψ y - 1 / 2 * ⟪y, ∇ ψ y⟫_ℝ) * ψ y * (v y) ^ 2 * gaussianWeight y| +
        2 * |∫ y, ‖∇ ψ y‖ ^ 2 * (v y) ^ 2 * gaussianWeight y|
      ≤ 2 * (((1 + R) * M) * (∫ y, (v y) ^ 2 * gaussianWeight y)) +
        2 * (M ^ 2 * (∫ y, (v y) ^ 2 * gaussianWeight y)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
          (mul_le_mul_of_nonneg_left h2 zero_le_two)
    _ = C_IBP * ∫ y, (v y) ^ 2 * gaussianWeight y := by dsimp only [C_IBP]; ring

/-! ### Part 2: `localEnergy` decompositions, continuity, and slab derivative bounds -/

private lemma continuousWithinAt_slice {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {S : Set ℝ} {f : ℝ × α → β} (hf : ContinuousOn f (S ×ˢ univ))
    {τ : ℝ} (hτ : τ ∈ S) (y : α) :
    ContinuousWithinAt (fun r ↦ f (r, y)) S τ :=
  hf.comp (continuous_id.prodMk (continuous_const (y := y))).continuousOn
    (fun _ hr ↦ ⟨hr, trivial⟩) τ hτ

private lemma continuousOn_scalingPhi {p a s₁ s₂ : ℝ} (hs₁0 : 0 < s₁) :
    ContinuousOn (scalingPhi p a) (Icc s₁ s₂) := by
  rw [funext (scalingPhi_def p a)]
  exact (Real.continuous_exp.comp (continuous_id.div_const (p - 1))).continuousOn.mul
    (continuousOn_id.rpow_const fun _ hτ ↦ Or.inl (hs₁0.trans_le hτ.1).ne')

private lemma continuousOn_scaledWeight {p a s₁ s₂ : ℝ} (hs₁0 : 0 < s₁) :
    ContinuousOn (fun τ ↦ Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1)))
      (Icc s₁ s₂) :=
  (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const (p - 1))
    ).continuousOn.mul (continuousOn_id.rpow_const fun _ hτ ↦ Or.inl (hs₁0.trans_le hτ.1).ne')

private lemma integral_sum_energy_eq {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u)
    {τ : ℝ} (hτ0 : 0 < τ) (hτT : -Real.log T < τ) :
    let w := similarityTransform p a T x₀ u
    ∫ y, (‖∇ (w τ) y‖ ^ 2 + (deriv (fun r ↦ w r y) τ) ^ 2 + (w τ y) ^ 2) *
        gaussianWeight y =
      (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) +
      (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
  intro w
  have hi1 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hi2 := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hi3 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have h12 := integral_add hi1 hi2
  have h123 := integral_add (hi1.add hi2) hi3
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans (h123.trans (congrArg (· + _) h12))
  dsimp only [Pi.add_apply]; ring

/-- Decomposition of `localEnergy` into localized gradient, $L^2_\rho$, and scaled potential
integrals. -/
theorem localEnergy_split {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : Continuous ψ) {M : ℝ} (hM : ∀ y, |ψ y| ≤ M)
    {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    localEnergy p a s ψ (w s) =
      1 / 2 * (∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
      1 / (2 * (p - 1)) * (∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) -
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        (∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y) := by
  intro w
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have ht1 := (integrable_mul_sq_gaussianWeight
    (integrable_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT) hψ hM).const_mul (1 / 2)
  have ht2 := (integrable_mul_sq_gaussianWeight
    (integrable_w_sq_gaussianWeight hp x₀ hu hs0 hsT) hψ hM).const_mul (1 / (2 * (p - 1)))
  have ht3 := (integrable_mul_sq_gaussianWeight
    (integrable_potential_gaussianWeight hp x₀ hu hs0 hsT) hψ hM).const_mul W
  have hsub := integral_sub (ht1.add ht2) ht3
  have hadd := integral_add ht1 ht2
  rw [localEnergy_def]
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans
    (hsub.trans (congrArg (· - _) hadd |>.trans ?_))
  · dsimp only [Pi.add_apply, Pi.sub_apply, W]; ring
  · dsimp only [W]; rw [integral_const_mul, integral_const_mul, integral_const_mul]

/-- Decomposition of `localEnergy` separating the leading scaled log-power nonlinearity
$s^{-a} \int |w|^{p+1} \log^a(2 + \varphi^2 w^2) \psi^2 \rho$ from the subleading potential
remainder. -/
theorem localEnergy_split_nonlinearity {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : Continuous ψ) {M : ℝ} (hM : ∀ y, |ψ y| ≤ M)
    {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    localEnergy p a s ψ (w s) =
      1 / 2 * (∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
      1 / (2 * (p - 1)) * (∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) -
      1 / (p + 1) * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
        (ψ y) ^ 2 * gaussianWeight y) -
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        (∫ y, (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          (ψ y) ^ 2 * gaussianWeight y) := by
  intro w
  have hp1 : 0 < p + 1 := by linarith only [hp]
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hs1 := (integrable_mul_sq_gaussianWeight
    (integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT) hψ hM).const_mul
    (1 / (p + 1) * s ^ (-a))
  have hs2 := (integrable_mul_sq_gaussianWeight
    (integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT) hψ hM).const_mul W
  have hF_split : W * (∫ y, potential p a (scalingPhi p a s * w s y) *
        (ψ y) ^ 2 * gaussianWeight y) =
      1 / (p + 1) * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
        (ψ y) ^ 2 * gaussianWeight y) +
      W * (∫ y, (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
        (ψ y) ^ 2 * gaussianWeight y) := by
    rw [← integral_const_mul (μ := volume) W]
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans ((integral_add hs1 hs2).trans ?_)
    · have hsc := scaling_nonlinearity_identity hp a hs0 (w s y)
      dsimp only [Pi.add_apply, W] at hsc ⊢
      calc W * (potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y)
          = 1 / (p + 1) * (W * (scalingPhi p a s * w s y *
              nonlinearity p a (scalingPhi p a s * w s y))) * (ψ y) ^ 2 * gaussianWeight y +
            W * ((potential p a (scalingPhi p a s * w s y) -
              scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
              (ψ y) ^ 2 * gaussianWeight y) := by field_simp [hp1.ne']; ring
        _ = _ := by rw [hsc]; ring
    · rw [integral_const_mul, integral_const_mul]
  have hsp := localEnergy_split hp x₀ hu hψ hM hs0 hsT
  dsimp only [W] at hF_split
  linarith only [hsp, hF_split]

/-- Integrated potential-minus-nonlinearity remainder bound preserving a bounded spatial weight
$\psi^2$ inside the leading log-power integral. -/
theorem scaled_potential_sub_main_integral_le {N : ℕ} {p a C_sub Mρ T : ℝ}
    (hp : 1 < p) (hC_sub : 0 < C_sub)
    (hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ)
    (hsub_bd : ∀ s ≥ 1, ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        |potential p a (scalingPhi p a s * z) -
          scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1)| ≤
        C_sub * Real.exp (-s) + C_sub / s ^ (a + 1) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : Continuous ψ) {M : ℝ} (hM : ∀ y, |ψ y| ≤ M)
    {s : ℝ} (hs1 : 1 ≤ s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        (∫ y, |potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)| *
          (ψ y) ^ 2 * gaussianWeight y) ≤
      C_sub * M ^ 2 * Mρ * Real.exp (-s) +
      C_sub / s * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
        (ψ y) ^ 2 * gaussianWeight y) := by
  intro w
  have hs0 : 0 < s := by linarith only [hs1]
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hint_rem := integrable_mul_sq_gaussianWeight
    (integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT) hψ hM
  have hint_nl := integrable_mul_sq_gaussianWeight
    (integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT) hψ hM
  have hψ_sq : ∀ y, (ψ y) ^ 2 ≤ M ^ 2 := fun y ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2
  have hs_div : C_sub / s ^ (a + 1) = C_sub / s * s ^ (-a) := by
    rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]
    field_simp [hs0.ne', (Real.rpow_pos_of_pos hs0 a).ne']
  have h_abs_int : Integrable (fun y ↦ |potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)| *
        (ψ y) ^ 2 * gaussianWeight y) :=
    hint_rem.abs.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), abs_of_pos (gaussianWeight_pos y)])
  rw [← integral_const_mul]
  have hmono := integral_mono (h_abs_int.const_mul W)
    ((integrable_gaussianWeight.const_mul (C_sub * M ^ 2 * Real.exp (-s))).add
      (hint_nl.const_mul (C_sub / s * s ^ (-a)))) fun y ↦ by
    have h0 := hsub_bd s hs1 (w s y)
    have h1 := mul_le_mul_of_nonneg_right h0 (sq_nonneg (ψ y))
    dsimp only [Pi.add_apply]
    have hm := mul_le_mul_of_nonneg_left (hψ_sq y) (by positivity : 0 ≤ C_sub * Real.exp (-s))
    rw [hs_div] at h1
    have h2 : W * |potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)| *
          (ψ y) ^ 2 ≤
        C_sub * M ^ 2 * Real.exp (-s) +
        C_sub / s * s ^ (-a) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2) := by
      dsimp only [W]; linarith only [h1, hm]
    have h3 := mul_le_mul_of_nonneg_right h2 (gaussianWeight_pos y).le
    rw [add_mul] at h3
    simpa only [mul_assoc] using h3
  dsimp only [Pi.add_apply] at hmono
  have hadd := integral_add (integrable_gaussianWeight.const_mul (C_sub * M ^ 2 * Real.exp (-s)))
    (hint_nl.const_mul (C_sub / s * s ^ (-a)))
  rw [integral_const_mul, integral_const_mul] at hadd
  have hc := mul_le_mul_of_nonneg_left hMρ_bd (by positivity : 0 ≤ C_sub * M ^ 2 * Real.exp (-s))
  dsimp only [W] at hmono
  linarith only [hmono, hadd, hc]

/-- Continuity of `τ ↦ localEnergy p a τ ψ (w τ)` on any compact similarity subslab
$[s_1, s_2] \subset (\max(0, -\log T), \infty)$. -/
theorem continuousOn_localEnergy {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : Continuous ψ) {M : ℝ} (hM : ∀ y, |ψ y| ≤ M)
    {s₁ s₂ : ℝ} (hs₁0 : 0 < s₁) (hs₁T : -Real.log T < s₁) (hs₁₂ : s₁ ≤ s₂) :
    let w := similarityTransform p a T x₀ u
    ContinuousOn (fun τ ↦ localEnergy p a τ ψ (w τ)) (Icc s₁ s₂) := by
  intro w
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T hs₁₂
  obtain ⟨hB_pt, hw_c, hgw_c, _, _⟩ := hsub x₀
  let W : ℝ → ℝ := fun τ ↦ Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
  have hW_c : ContinuousOn W (Icc s₁ s₂) := continuousOn_scaledWeight hs₁0
  have hphi_c : ContinuousOn (scalingPhi p a) (Icc s₁ s₂) := continuousOn_scalingPhi hs₁0
  obtain ⟨MW_raw, hMW_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_c
  obtain ⟨Mphi_raw, hMphi_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hphi_c
  let MW : ℝ := max 1 MW_raw
  let Mphi : ℝ := max 1 Mphi_raw
  obtain ⟨MF_raw, hMF_raw⟩ :=
    (isCompact_Icc (a := -(Mphi * B)) (b := Mphi * B)).exists_bound_of_continuousOn
      (continuous_potential hp a).continuousOn
  let MF : ℝ := max 1 MF_raw
  have hM_nn : 0 ≤ M := (abs_nonneg (ψ 0)).trans (hM 0)
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  let C : ℝ := (1 / 2 * B ^ 2 + 1 / (2 * (p - 1)) * B ^ 2 + MW * MF) * M ^ 2
  refine (continuousOn_integral_mul_gaussianWeight_of_bound
    (fun τ y ↦ (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
      W τ * potential p a (scalingPhi p a τ * w τ y)) * (ψ y) ^ 2)
    (C := C) (k := 0) ?_ ?_ ?_).congr fun τ _ ↦ by
      rw [localEnergy_def]
  · intro τ hτ
    have hw3 := contDiff_three_similarityTransform hp x₀ hu (hs₁T.trans_le hτ.1)
    have hgrad_c : Continuous (∇ (w τ)) :=
      (toDual ℝ _).symm.continuous.comp
        ((hw3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).continuous_fderiv (by norm_num))
    exact ((((continuous_const.mul (hgrad_c.norm.pow 2)).add
      (continuous_const.mul (hw3.continuous.pow 2))).sub
      (continuous_const.mul ((continuous_potential hp a).comp
        (continuous_const.mul hw3.continuous)))).mul (hψ.pow 2)).aestronglyMeasurable
  · intro τ hτ y
    have hw_r := continuousWithinAt_slice hw_c hτ y
    have hgw_r := continuousWithinAt_slice hgw_c hτ y
    have hF_r := (continuous_potential hp a).continuousAt.comp_continuousWithinAt
      ((hphi_c τ hτ).mul hw_r)
    exact ((((continuousWithinAt_const.mul (hgw_r.norm.pow 2)).add
      (continuousWithinAt_const.mul (hw_r.pow 2))).sub
      ((hW_c τ hτ).mul hF_r)).mul continuousWithinAt_const)
  · intro τ hτ y
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_zero]
    have hMW : |W τ| ≤ MW := (Real.norm_eq_abs _ ▸ hMW_raw τ hτ).trans (le_max_right _ _)
    have hMp : |scalingPhi p a τ| ≤ Mphi :=
      (Real.norm_eq_abs _ ▸ hMphi_raw τ hτ).trans (le_max_right _ _)
    have hU : scalingPhi p a τ * w τ y ∈ Icc (-(Mphi * B)) (Mphi * B) := abs_le.mp (by
      rw [abs_mul]; exact mul_le_mul hMp (hB_pt τ hτ y).1 (abs_nonneg _) (by positivity))
    have hF : |potential p a (scalingPhi p a τ * w τ y)| ≤ MF :=
      (Real.norm_eq_abs _ ▸ hMF_raw _ hU).trans (le_max_right _ _)
    have hgw2 : ‖∇ (w τ) y‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hB_pt τ hτ y).2.1 2
    have hw2 : (w τ y) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_pt τ hτ y).1 2
    have hψ2 : (ψ y) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2
    have hsum : |1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
        W τ * potential p a (scalingPhi p a τ * w τ y)| ≤
        1 / 2 * B ^ 2 + 1 / (2 * (p - 1)) * B ^ 2 + MW * MF := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_mul]
      have h1 := mul_le_mul hMW hF (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ 1 / (2 * (p - 1)))
      linarith only [hgw2, h1, h2]
    have hm := mul_le_mul hsum hψ2 (sq_nonneg _) (by positivity)
    exact hm.trans (le_mul_of_one_le_right (by positivity) (by norm_num))

/-- Continuity of `τ ↦ deriv (fun r ↦ localEnergy p a r ψ (w r)) τ` on any compact similarity
subslab $[s_1, s_2] \subset (\max(0, -\log T), \infty)$ for bounded $C^1$ weights with bounded
gradient. -/
theorem continuousOn_deriv_localEnergy {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψ_bd : ∃ M ≥ 0, ∀ y, |ψ y| ≤ M ∧ ‖∇ ψ y‖ ≤ M)
    {s₁ s₂ : ℝ} (hs₁0 : 0 < s₁) (hs₁T : -Real.log T < s₁) (hs₁₂ : s₁ ≤ s₂) :
    let w := similarityTransform p a T x₀ u
    ContinuousOn (fun τ ↦ deriv (fun r ↦ localEnergy p a r ψ (w r)) τ) (Icc s₁ s₂) := by
  intro w
  obtain ⟨M, hM0, hM⟩ := hψ_bd
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T hs₁₂
  obtain ⟨hB_pt, hw_c, hgw_c, _, hdt_c⟩ := hsub x₀
  have hψ_sq : ∀ y, (ψ y) ^ 2 ≤ M ^ 2 := fun y ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y).1 2
  have hgrad_ψ : Continuous (∇ ψ) :=
    (toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have hc1 : ContinuousOn (fun τ ↦ ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * (ψ y) ^ 2 *
      gaussianWeight y) (Icc s₁ s₂) :=
    (continuousOn_integral_mul_gaussianWeight_of_bound
      (fun τ y ↦ (deriv (fun r ↦ w r y) τ) ^ 2 * (ψ y) ^ 2) (C := 2 * B ^ 2 * M ^ 2) (k := 2)
      (fun τ (hτ : τ ∈ Icc s₁ s₂) ↦ (((contDiff_one_deriv_similarityTransform hp x₀ hu
        (hs₁0.trans_le hτ.1) (hs₁T.trans_le hτ.1)).continuous.pow 2).mul
        (hψ.continuous.pow 2)).aestronglyMeasurable)
      (fun τ hτ y ↦ ((continuousWithinAt_slice hdt_c hτ y).pow 2).mul continuousWithinAt_const)
      (fun τ hτ y ↦ by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← sq_abs]
        have h1 : |deriv (fun r ↦ w r y) τ| ^ 2 ≤ B ^ 2 * (1 + ‖y‖) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_pt τ hτ y).2.2.2.2.2.1 2
        have h2 : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith only [sq_nonneg (1 - ‖y‖)]
        have hm := mul_le_mul h1 (hψ_sq y) (sq_nonneg _) (by positivity)
        nlinarith only [hm, h2, mul_nonneg (sq_nonneg B) (sq_nonneg M)])).congr
      fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hc2 : ContinuousOn (fun τ ↦ ∫ y, deriv (fun r ↦ w r y) τ * ψ y *
      ⟪∇ (w τ) y, ∇ ψ y⟫_ℝ * gaussianWeight y) (Icc s₁ s₂) :=
    (continuousOn_integral_mul_gaussianWeight_of_bound
      (fun τ y ↦ deriv (fun r ↦ w r y) τ * ψ y * ⟪∇ (w τ) y, ∇ ψ y⟫_ℝ)
      (C := B ^ 2 * M ^ 2) (k := 1)
      (fun τ (hτ : τ ∈ Icc s₁ s₂) ↦ by
        have hdt := (contDiff_one_deriv_similarityTransform hp x₀ hu (hs₁0.trans_le hτ.1)
          (hs₁T.trans_le hτ.1)).continuous
        have hw2 := (contDiff_three_similarityTransform hp x₀ hu
          (hs₁T.trans_le hτ.1)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
        have hgw : Continuous (∇ (w τ)) :=
          (toDual ℝ _).symm.continuous.comp (hw2.continuous_fderiv (by norm_num))
        exact ((hdt.mul hψ.continuous).mul (hgw.inner hgrad_ψ)).aestronglyMeasurable)
      (fun τ hτ y ↦ ((continuousWithinAt_slice hdt_c hτ y).mul continuousWithinAt_const).mul
        ((continuousWithinAt_slice hgw_c hτ y).inner continuousWithinAt_const))
      (fun τ hτ y ↦ by
        rw [abs_mul, abs_mul, pow_one]
        have h1 := mul_le_mul (hB_pt τ hτ y).2.2.2.2.2.1 (hM y).1 (abs_nonneg _) (by positivity)
        have h2 : |⟪∇ (w τ) y, ∇ ψ y⟫_ℝ| ≤ B * M :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hB_pt τ hτ y).2.1 (hM y).2 (norm_nonneg _) hB.le)
        have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        nlinarith only [hm, mul_nonneg (sq_nonneg B) (sq_nonneg M)])).congr
      fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hc3 : ContinuousOn (fun τ ↦ ∫ y, w τ y * deriv (fun r ↦ w r y) τ * (ψ y) ^ 2 *
      gaussianWeight y) (Icc s₁ s₂) :=
    (continuousOn_integral_mul_gaussianWeight_of_bound
      (fun τ y ↦ w τ y * deriv (fun r ↦ w r y) τ * (ψ y) ^ 2)
      (C := B ^ 2 * M ^ 2) (k := 1)
      (fun τ (hτ : τ ∈ Icc s₁ s₂) ↦ (((contDiff_three_similarityTransform hp x₀ hu
        (hs₁T.trans_le hτ.1)).continuous.mul (contDiff_one_deriv_similarityTransform hp x₀ hu
        (hs₁0.trans_le hτ.1) (hs₁T.trans_le hτ.1)).continuous).mul
        (hψ.continuous.pow 2)).aestronglyMeasurable)
      (fun τ hτ y ↦ ((continuousWithinAt_slice hw_c hτ y).mul
        (continuousWithinAt_slice hdt_c hτ y)).mul continuousWithinAt_const)
      (fun τ hτ y ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_one]
        have h1 := mul_le_mul (hB_pt τ hτ y).1 (hB_pt τ hτ y).2.2.2.2.2.1
          (abs_nonneg _) hB.le
        have hm := mul_le_mul h1 (hψ_sq y) (sq_nonneg _) (by positivity)
        nlinarith only [hm, mul_nonneg (sq_nonneg B) (sq_nonneg M)])).congr
      fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hphi_c : ContinuousOn (scalingPhi p a) (Icc s₁ s₂) := continuousOn_scalingPhi hs₁0
  obtain ⟨Mphi_raw, hMphi_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hphi_c
  let Mphi : ℝ := max 1 Mphi_raw
  obtain ⟨MF_raw, hMF_raw⟩ :=
    (isCompact_Icc (a := -(Mphi * B)) (b := Mphi * B)).exists_bound_of_continuousOn
      (continuous_potential hp a).continuousOn
  obtain ⟨Mf_raw, hMf_raw⟩ :=
    (isCompact_Icc (a := -(Mphi * B)) (b := Mphi * B)).exists_bound_of_continuousOn
      (continuous_nonlinearity hp a).continuousOn
  let MF : ℝ := max 1 (max MF_raw Mf_raw)
  have hrem_c : ∀ c : ℝ, ContinuousOn (fun τ ↦ ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
      scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / c) *
      (ψ y) ^ 2 * gaussianWeight y) (Icc s₁ s₂) := fun c ↦
    (continuousOn_integral_mul_gaussianWeight_of_bound
      (fun τ y ↦ (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / c) * (ψ y) ^ 2)
      (C := (MF + Mphi * B * MF * |c|⁻¹) * M ^ 2) (k := 0)
      (fun τ (hτ : τ ∈ Icc s₁ s₂) ↦ by
        have hU : Continuous (fun y ↦ scalingPhi p a τ * w τ y) :=
          continuous_const.mul
            (contDiff_three_similarityTransform hp x₀ hu (hs₁T.trans_le hτ.1)).continuous
        exact ((((continuous_potential hp a).comp hU).sub
          ((hU.mul ((continuous_nonlinearity hp a).comp hU)).div_const c)).mul
          (hψ.continuous.pow 2)).aestronglyMeasurable)
      (fun τ hτ y ↦ by
        have hU_r := (hphi_c τ hτ).mul (continuousWithinAt_slice hw_c hτ y)
        exact (((continuous_potential hp a).continuousAt.comp_continuousWithinAt hU_r).sub
          ((hU_r.mul ((continuous_nonlinearity hp a).continuousAt.comp_continuousWithinAt hU_r)
            ).div_const c)).mul continuousWithinAt_const)
      (fun τ hτ y ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_zero]
        have hMp : |scalingPhi p a τ| ≤ Mphi :=
          (Real.norm_eq_abs _ ▸ hMphi_raw τ hτ).trans (le_max_right _ _)
        have hU_mem : scalingPhi p a τ * w τ y ∈ Icc (-(Mphi * B)) (Mphi * B) := abs_le.mp (by
          rw [abs_mul]; exact mul_le_mul hMp (hB_pt τ hτ y).1 (abs_nonneg _) (by positivity))
        have hF : |potential p a (scalingPhi p a τ * w τ y)| ≤ MF :=
          (Real.norm_eq_abs _ ▸ hMF_raw _ hU_mem).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        have hf : |nonlinearity p a (scalingPhi p a τ * w τ y)| ≤ MF :=
          (Real.norm_eq_abs _ ▸ hMf_raw _ hU_mem).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        have hUf : |scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y)| ≤
            Mphi * B * MF := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul hMp (hB_pt τ hτ y).1 (abs_nonneg _) (by positivity))
            hf (abs_nonneg _) (by positivity)
        have hsub_c : |potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / c| ≤
            MF + Mphi * B * MF * |c|⁻¹ := by
          refine (abs_sub _ _).trans ?_; rw [div_eq_mul_inv, abs_mul, abs_inv]
          linarith only [hF, mul_le_mul_of_nonneg_right hUf (inv_nonneg.mpr (abs_nonneg c))]
        have hm := mul_le_mul hsub_c (hψ_sq y) (sq_nonneg _) (by positivity)
        exact hm.trans (le_mul_of_one_le_right (by positivity) (by norm_num)))).congr
      fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hW_c := continuousOn_scaledWeight (p := p) (a := a) (s₂ := s₂) hs₁0
  have hinv_c : ContinuousOn (fun τ : ℝ ↦ a / ((p - 1) * τ)) (Icc s₁ s₂) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun τ hτ ↦ mul_ne_zero (sub_pos.mpr hp).ne' (hs₁0.trans_le hτ.1).ne'
  have hinv2_c : ContinuousOn (fun τ : ℝ ↦ 2 * a / ((p - 1) * τ)) (Icc s₁ s₂) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun τ hτ ↦ mul_ne_zero (sub_pos.mpr hp).ne' (hs₁0.trans_le hτ.1).ne'
  refine ((((hc1.neg.sub (hc2.const_mul 2)).add (hinv_c.mul hc3)).add
    ((hW_c.const_mul ((p + 1) / (p - 1))).mul (hrem_c (p + 1)))).sub
    ((hinv2_c.mul hW_c).mul (hrem_c 2))).congr fun τ hτ ↦ ?_
  dsimp only [w, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  rw [(hasDerivAt_localEnergy hp x₀ hu hψ ⟨M, hM0, hM⟩ (hs₁0.trans_le hτ.1)
    (hs₁T.trans_le hτ.1)).deriv]
  simp only [mul_assoc]

private lemma exists_deriv_localEnergy_abs_le {N : ℕ} {p a : ℝ} (hp : 1 < p)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_bd : ∃ M ≥ 0, ∀ y, |ψ y| ≤ M ∧ ‖∇ ψ y‖ ≤ M) :
    ∃ C > (0 : ℝ), ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, 1 ≤ s → -Real.log T < s →
        let w := similarityTransform p a T x₀ u
        |deriv (fun τ ↦ localEnergy p a τ ψ (w τ)) s| ≤
          C * (∫ y, (‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 + (w s y) ^ 2) *
            gaussianWeight y) +
          C * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
          C * Real.exp (-s) := by
  obtain ⟨M, hM0, hM⟩ := hψ_bd
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith only [hp]
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  let C_sum : ℝ := (2 + |a| / (p - 1)) * M ^ 2 + 1
  let d₀ : ℝ := |1 / (p + 1) - 1 / 2|
  let C_nl : ℝ := ((p + 1) / (p - 1) * C_sub + 2 * |a| / (p - 1) * (C_sub + d₀)) * M ^ 2 + 1
  let C_exp : ℝ := ((p + 1) / (p - 1) + 2 * |a| / (p - 1)) * C_sub * M ^ 2 * Mρ + 1
  let C : ℝ := max C_sum (max C_nl C_exp)
  refine ⟨C, by dsimp only [C, C_sum]; positivity, fun {T u} hu x₀ {s} hs1 hsT ↦ ?_⟩
  intro w
  have hs0 : 0 < s := by linarith only [hs1]
  rw [(hasDerivAt_localEnergy hp x₀ hu hψ ⟨M, hM0, hM⟩ hs0 hsT).deriv]
  have hint_gw2 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hint_dt2 := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT
  have hint_sum : Integrable (fun y ↦ (‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 +
      (w s y) ^ 2) * gaussianWeight y) :=
    ((hint_gw2.add hint_dt2).add hint_w2).congr (ae_of_all _ fun y ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hψ_sq : ∀ y, (ψ y) ^ 2 ≤ M ^ 2 := fun y ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y).1 2
  obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  have hdt_c := contDiff_one_deriv_similarityTransform hp x₀ hu hs0 hsT
  have hw2 := (contDiff_three_similarityTransform hp x₀ hu hsT).of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hgrad_w : Continuous (∇ (w s)) :=
    (toDual ℝ _).symm.continuous.comp (hw2.continuous_fderiv (by norm_num))
  have hgrad_ψ : Continuous (∇ ψ) :=
    (toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have h_dt_le : ∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * (ψ y) ^ 2 * gaussianWeight y ≤
      M ^ 2 * ∫ y, (‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 + (w s y) ^ 2) *
        gaussianWeight y := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_mul_sq_gaussianWeight hint_dt2 hψ.continuous fun y ↦
      (hM y).1) (hint_sum.const_mul (M ^ 2)) fun y ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hψ_sq y) (sq_nonneg (deriv (fun τ ↦ w τ y) s))
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith only [sq_nonneg ‖∇ (w s) y‖, sq_nonneg (w s y)] :
        (deriv (fun τ ↦ w τ y) s) ^ 2 ≤
          ‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 + (w s y) ^ 2) (sq_nonneg M)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      ((h1.trans_eq (mul_comm _ _)).trans h2) (gaussianWeight_pos y).le
  have h_cross_le : |2 * ∫ y, deriv (fun τ ↦ w τ y) s * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ *
      gaussianWeight y| ≤
      M ^ 2 * ∫ y, (‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 + (w s y) ^ 2) *
        gaussianWeight y := by
    have hint_cr := integrable_mul_gaussianWeight_of_bound (C := B ^ 2 * M ^ 2) (k := 1)
      ((hdt_c.continuous.mul hψ.continuous).mul (hgrad_w.inner hgrad_ψ)).aestronglyMeasurable
      fun y ↦ by
        dsimp only [Pi.mul_apply]; rw [abs_mul, abs_mul, pow_one]
        have h1 := mul_le_mul (hB_pt s ⟨le_rfl, le_rfl⟩ y).2.2.2.2.2.1 (hM y).1
          (abs_nonneg _) (by positivity)
        have h2 := (abs_real_inner_le_norm (∇ (w s) y) (∇ ψ y)).trans
          (mul_le_mul (hB_pt s ⟨le_rfl, le_rfl⟩ y).2.1 (hM y).2 (norm_nonneg _) hB.le)
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs zero_le_two).trans ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hint_cr.abs.const_mul 2) (hint_sum.const_mul (M ^ 2)) fun y ↦ ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (gaussianWeight_pos y)]
    have hm : 2 * (|deriv (fun τ ↦ w τ y) s| * |ψ y| * |⟪∇ (w s) y, ∇ ψ y⟫_ℝ|) ≤
        2 * (|deriv (fun τ ↦ w τ y) s| * M * (‖∇ (w s) y‖ * M)) := by
      gcongr
      · exact (hM y).1
      · exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hM y).2 (norm_nonneg _))
    have hsq2 : 2 * (|deriv (fun τ ↦ w τ y) s| * ‖∇ (w s) y‖) ≤
        (deriv (fun τ ↦ w τ y) s) ^ 2 + ‖∇ (w s) y‖ ^ 2 := by
      nlinarith only [sq_nonneg (|deriv (fun τ ↦ w τ y) s| - ‖∇ (w s) y‖),
        sq_abs (deriv (fun τ ↦ w τ y) s)]
    linarith only [mul_le_mul_of_nonneg_right (by
      linarith only [hm, mul_le_mul_of_nonneg_left hsq2 (sq_nonneg M),
        mul_nonneg (sq_nonneg M) (sq_nonneg (w s y))] :
      2 * (|deriv (fun τ ↦ w τ y) s| * |ψ y| * |⟪∇ (w s) y, ∇ ψ y⟫_ℝ|) ≤
        M ^ 2 * (‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 + (w s y) ^ 2))
      (gaussianWeight_pos y).le]
  have h_wdt_le : |a / ((p - 1) * s) * ∫ y, w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 *
      gaussianWeight y| ≤ (|a| / (p - 1) * M ^ 2) * ∫ y,
        (‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 + (w s y) ^ 2) * gaussianWeight y := by
    have hint_wdt := integrable_mul_gaussianWeight_of_bound (C := B ^ 2 * M ^ 2) (k := 1)
      ((hw2.continuous.mul hdt_c.continuous).mul (hψ.continuous.pow 2)).aestronglyMeasurable
      fun y ↦ by
        dsimp only [Pi.mul_apply, Pi.pow_apply]
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_one]
        exact (mul_le_mul (mul_le_mul (hB_pt s ⟨le_rfl, le_rfl⟩ y).1
          (hB_pt s ⟨le_rfl, le_rfl⟩ y).2.2.2.2.2.1 (abs_nonneg _) hB.le)
          (hψ_sq y) (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hcoef : |a / ((p - 1) * s)| ≤ |a| / (p - 1) := by
      rw [abs_div, abs_mul, abs_of_pos hpm, abs_of_pos hs0]
      exact (div_le_self (by positivity) hs1).trans_eq' (by field_simp [hpm.ne', hs0.ne'])
    rw [abs_mul]
    refine (mul_le_mul hcoef abs_integral_le_integral_abs (abs_nonneg _) (by positivity)).trans ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hint_wdt.abs.const_mul (|a| / (p - 1)))
      (hint_sum.const_mul (|a| / (p - 1) * M ^ 2)) fun y ↦ ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)),
      abs_of_pos (gaussianWeight_pos y)]
    have h1 : |w s y| * |deriv (fun τ ↦ w τ y) s| ≤
        (w s y) ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 := by
      nlinarith only [sq_nonneg (|w s y| - |deriv (fun τ ↦ w τ y) s|),
        sq_abs (w s y), sq_abs (deriv (fun τ ↦ w τ y) s)]
    have h2 : |w s y| * |deriv (fun τ ↦ w τ y) s| * (ψ y) ^ 2 ≤
        M ^ 2 * (‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 + (w s y) ^ 2) := by
      linarith only [mul_le_mul h1 (hψ_sq y) (sq_nonneg _) (by positivity),
        mul_nonneg (sq_nonneg M) (sq_nonneg ‖∇ (w s) y‖)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (gaussianWeight_pos y).le)
      (by positivity : 0 ≤ |a| / (p - 1))).trans_eq (by ring)
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have h_nl_psi_le : ∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
        gaussianWeight y ≤ M ^ 2 * ∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_mul_sq_gaussianWeight hint_nl hψ.continuous fun y ↦ (hM y).1)
      (hint_nl.const_mul (M ^ 2)) fun y ↦ ?_
    have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := by
      rw [← mul_pow]; exact (log_two_add_sq_pos_loc _).le
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψ_sq y) (by positivity :
      0 ≤ |w s y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a))
      (gaussianWeight_pos y).le
    linarith only [hm]
  have hmain_sub := scaled_potential_sub_main_integral_le hp hC_sub (le_max_right 1 _) hsub_bd hu
    x₀ hψ.continuous (fun y ↦ (hM y).1) hs1 hsT
  dsimp only at hmain_sub
  have hnl_psi_nn : 0 ≤ s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
      gaussianWeight y) := by
    refine mul_nonneg (Real.rpow_nonneg hs0.le (-a)) (integral_nonneg fun y ↦ ?_)
    have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := by
      rw [← mul_pow]; exact (log_two_add_sq_pos_loc _).le
    have := gaussianWeight_pos y; positivity
  have hrem_abs_bd : W * (∫ y, |potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)| *
        (ψ y) ^ 2 * gaussianWeight y) ≤ C_sub * M ^ 2 * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
      C_sub * M ^ 2 * Mρ * Real.exp (-s) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_nl_psi_le
      (Real.rpow_nonneg hs0.le (-a))) hC_sub.le
    have h2 := mul_le_mul_of_nonneg_right (div_le_self hC_sub.le hs1) hnl_psi_nn
    dsimp only [W]; linarith only [hmain_sub, h1, h2]
  have hirem1 := integrable_mul_sq_gaussianWeight
    (integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT)
    hψ.continuous fun y ↦ (hM y).1
  have h_rem1_le : |(p + 1) / (p - 1) * Real.exp (-(p + 1) * s / (p - 1)) *
      s ^ (2 * a / (p - 1)) *
      (∫ y, (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
        (ψ y) ^ 2 * gaussianWeight y)| ≤
      ((p + 1) / (p - 1) * C_sub * M ^ 2) * s ^ (-a) *
        (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
      ((p + 1) / (p - 1) * C_sub * M ^ 2 * Mρ) * Real.exp (-s) := by
    rw [show (p + 1) / (p - 1) * Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) =
      (p + 1) / (p - 1) * W from by dsimp only [W]; ring, abs_mul, abs_mul,
      abs_of_pos (div_pos hp1 hpm), abs_of_nonneg hW_nn]
    have h_int : |∫ y, (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          (ψ y) ^ 2 * gaussianWeight y| ≤
        ∫ y, |potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)| *
          (ψ y) ^ 2 * gaussianWeight y := by
      refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), abs_of_pos (gaussianWeight_pos y)]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_int hW_nn)
      (div_nonneg hp1.le hpm.le)
    have h2 := mul_le_mul_of_nonneg_left hrem_abs_bd (div_nonneg hp1.le hpm.le)
    rw [← mul_assoc] at h1; rw [mul_add] at h2; linarith only [h1, h2]
  have h_rem2_le : |2 * a / ((p - 1) * s) * Real.exp (-(p + 1) * s / (p - 1)) *
      s ^ (2 * a / (p - 1)) * (∫ y, (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
        (ψ y) ^ 2 * gaussianWeight y)| ≤
      (2 * |a| / (p - 1) * (C_sub + d₀) * M ^ 2) * s ^ (-a) *
        (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
      (2 * |a| / (p - 1) * C_sub * M ^ 2 * Mρ) * Real.exp (-s) := by
    have hinl_psi := integrable_mul_sq_gaussianWeight hint_nl hψ.continuous fun y ↦ (hM y).1
    have hW_pos : 0 < W := by dsimp only [W]; positivity
    have hUf_eq : ∀ y, W⁻¹ * (s ^ (-a) * |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) =
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) := fun y ↦ by
      rw [← scaling_nonlinearity_identity hp a hs0 (w s y)]
      dsimp only [W]; rw [inv_mul_cancel_left₀ hW_pos.ne']
    have hpt_eq : (fun y ↦ (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
        (ψ y) ^ 2 * gaussianWeight y) = fun y ↦ (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
        (ψ y) ^ 2 * gaussianWeight y + (1 / (p + 1) - 1 / 2) * (W⁻¹ * s ^ (-a)) *
        (|w s y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
          (ψ y) ^ 2 * gaussianWeight y) := funext fun y ↦ by
      rw [show (1 / (p + 1) - 1 / 2) * (W⁻¹ * s ^ (-a)) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
          gaussianWeight y) = (1 / (p + 1) - 1 / 2) * (W⁻¹ * (s ^ (-a) * |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a)) * (ψ y) ^ 2 *
          gaussianWeight y by ring, hUf_eq y]
      field_simp [hp1.ne']; ring
    have hirem2 : Integrable (fun y ↦ (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
        (ψ y) ^ 2 * gaussianWeight y) := by rw [hpt_eq]; exact hirem1.add (hinl_psi.const_mul _)
    have h_abs2 : Integrable (fun y ↦ |potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)| *
        (ψ y) ^ 2 * gaussianWeight y) :=
      hirem1.abs.congr (ae_of_all _ fun y ↦ by
        dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), abs_of_pos (gaussianWeight_pos y)])
    have hc_le : |2 * a / ((p - 1) * s)| ≤ 2 * |a| / (p - 1) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hpm, abs_of_pos hs0]
      exact (div_le_self (by positivity) hs1).trans_eq' (by field_simp [hpm.ne', hs0.ne'])
    have h_int2 : W * |∫ y, (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
          (ψ y) ^ 2 * gaussianWeight y| ≤
        (C_sub + d₀) * M ^ 2 * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
        C_sub * M ^ 2 * Mρ * Real.exp (-s) := by
      have h_tri : |∫ y, (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
            (ψ y) ^ 2 * gaussianWeight y| ≤
          ∫ y, |(potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
            (ψ y) ^ 2 * gaussianWeight y| := abs_integral_le_integral_abs
      have h_mono := integral_mono hirem2.abs
        (h_abs2.add (hinl_psi.const_mul (d₀ * W⁻¹ * s ^ (-a)))) fun y ↦ by
        dsimp only [Pi.add_apply]
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), abs_of_pos (gaussianWeight_pos y)]
        let U := scalingPhi p a s * w s y
        have htri : |potential p a U - U * nonlinearity p a U / 2| ≤
            |potential p a U - U * nonlinearity p a U / (p + 1)| +
            d₀ * W⁻¹ * s ^ (-a) * (|w s y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) := by
          rw [show potential p a U - U * nonlinearity p a U / 2 =
              (potential p a U - U * nonlinearity p a U / (p + 1)) +
              (1 / (p + 1) - 1 / 2) * (U * nonlinearity p a U) by
            field_simp [hp1.ne']; ring]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg (mul_nonlinearity_nonneg p a U), ← hUf_eq y]; dsimp only [d₀]
          ring
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right htri (sq_nonneg (ψ y))) (gaussianWeight_pos y).le
        dsimp only [U, w] at hm ⊢
        rw [add_mul, add_mul] at hm; simpa only [mul_assoc] using hm
      dsimp only [Pi.add_apply] at h_mono
      have hadd := integral_add h_abs2 (hinl_psi.const_mul (d₀ * W⁻¹ * s ^ (-a)))
      rw [integral_const_mul] at hadd
      have h_mul := mul_le_mul_of_nonneg_left (h_tri.trans (h_mono.trans_eq hadd)) hW_nn
      have h_nl_w : W * (d₀ * W⁻¹ * s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
            gaussianWeight y) ≤
          d₀ * M ^ 2 * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) := by
        have h_eq : W * (d₀ * W⁻¹ * s ^ (-a)) = d₀ * s ^ (-a) := by field_simp [hW_pos.ne']
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h_nl_psi_le (Real.rpow_nonneg hs0.le (-a)))
          (abs_nonneg (1 / (p + 1) - 1 / 2))
        rw [← mul_assoc W (d₀ * W⁻¹ * s ^ (-a)) _, h_eq]; linarith only [hmul]
      linarith only [h_mul, hrem_abs_bd, h_nl_w]
    rw [show 2 * a / ((p - 1) * s) * Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) =
      2 * a / ((p - 1) * s) * W from by dsimp only [W]; ring,
      abs_mul, abs_mul, abs_of_nonneg hW_nn, mul_assoc]
    have hm := mul_le_mul hc_le h_int2 (by positivity) (by positivity)
    rw [mul_add] at hm; exact hm.trans_eq (by ring)
  set S₁ : ℝ := ∫ y, (‖∇ (w s) y‖ ^ 2 + (deriv (fun τ ↦ w τ y) s) ^ 2 +
    (w s y) ^ 2) * gaussianWeight y
  set S₂ : ℝ := s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
    (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y
  have hS₁_nn : 0 ≤ S₁ :=
    integral_nonneg fun y ↦ mul_nonneg (by positivity) (gaussianWeight_pos y).le
  have hS₂_nn : 0 ≤ S₂ := mul_nonneg (Real.rpow_nonneg hs0.le _) (integral_nonneg fun y ↦ by
    have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := by
      rw [← mul_pow]; exact (log_two_add_sq_pos_loc _).le
    have := gaussianWeight_pos y; positivity)
  have hm1 := mul_le_mul_of_nonneg_right
    (show (2 + |a| / (p - 1)) * M ^ 2 ≤ C from
      (by dsimp only [C_sum]; linarith only : (2 + |a| / (p - 1)) * M ^ 2 ≤ C_sum).trans
        (le_max_left C_sum _)) hS₁_nn
  have hm2 := mul_le_mul_of_nonneg_right
    (show ((p + 1) / (p - 1) * C_sub + 2 * |a| / (p - 1) * (C_sub + d₀)) * M ^ 2 ≤ C from
      (by dsimp only [C_nl]; linarith only :
        ((p + 1) / (p - 1) * C_sub + 2 * |a| / (p - 1) * (C_sub + d₀)) * M ^ 2 ≤ C_nl).trans
        ((le_max_left C_nl C_exp).trans (le_max_right C_sum _))) hS₂_nn
  have hm3 := mul_le_mul_of_nonneg_right
    (show ((p + 1) / (p - 1) + 2 * |a| / (p - 1)) * C_sub * M ^ 2 * Mρ ≤ C from
      (by dsimp only [C_exp]; linarith only :
        ((p + 1) / (p - 1) + 2 * |a| / (p - 1)) * C_sub * M ^ 2 * Mρ ≤ C_exp).trans
        ((le_max_right C_nl C_exp).trans (le_max_right C_sum _))) (Real.exp_pos (-s)).le
  dsimp only [w, S₁, S₂] at h_dt_le h_cross_le h_wdt_le h_rem1_le h_rem2_le hm1 hm2 hm3 ⊢
  have h_t12 : |(-∫ y, (deriv (fun τ ↦ similarityTransform p a T x₀ u τ y) s) ^ 2 * (ψ y) ^ 2 *
        gaussianWeight y) - 2 * ∫ y, deriv (fun τ ↦ similarityTransform p a T x₀ u τ y) s *
        ψ y * ⟪∇ (similarityTransform p a T x₀ u s) y, ∇ ψ y⟫_ℝ * gaussianWeight y| ≤
      2 * M ^ 2 * S₁ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (integral_nonneg fun y ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gaussianWeight_pos y).le)]
    linarith only [h_dt_le, h_cross_le]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h_t12 h_wdt_le)) h_rem1_le)) h_rem2_le).trans ?_)
  calc _ = (2 + |a| / (p - 1)) * M ^ 2 * S₁ +
        ((p + 1) / (p - 1) * C_sub + 2 * |a| / (p - 1) * (C_sub + d₀)) * M ^ 2 * S₂ +
        ((p + 1) / (p - 1) + 2 * |a| / (p - 1)) * C_sub * M ^ 2 * Mρ * Real.exp (-s) :=
      by ring
    _ ≤ _ := (add_le_add (add_le_add hm1 hm2) hm3).trans_eq (by ring)

/-- Unit-slab integral bound on the time derivative of `localEnergy` parameterized in
$\gamma \ge 0$ under `HasGlobalSimilarityBounds`. -/
theorem localEnergy_slab_deriv_bound {N : ℕ} {p a γ S₀ R : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) :
    ∃ C_der > (0 : ℝ), ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      HasGlobalSimilarityBounds N p a T γ S₀ K u →
      let ψ := radialCutoff (N := N) R
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S₀ ≤ s →
        let w := similarityTransform p a T x₀ u
        ∫ τ in Icc s (s + 1), |deriv (fun r ↦ localEnergy p a r ψ (w r)) τ| ≤
          (C_der * (1 + (2 : ℝ) ^ |a|) * K + C_der) * s ^ γ := by
  let ψ := radialCutoff (N := N) R
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_bd : ∃ M ≥ 0, ∀ y, |ψ y| ≤ M ∧ ‖∇ ψ y‖ ≤ M := by
    obtain ⟨M, hM, hMb⟩ := exists_radialCutoff_deriv_bounds (N := N) hR
    exact ⟨M, hM.le, fun y ↦ ⟨(hMb y).1, (hMb y).2.1⟩⟩
  obtain ⟨C, hC_pos, hC_der⟩ := exists_deriv_localEnergy_abs_le hp hψ_cd1 hψ_bd
  refine ⟨C, hC_pos, fun {T K u} hu hbds x₀ {s} hs ↦ ?_⟩
  intro w
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hs)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs]
  have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  have hca := continuousOn_integral_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hcb := continuousOn_integral_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hcc := continuousOn_integral_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hcnl := continuousOn_integral_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hcder := (continuousOn_deriv_localEnergy hp x₀ hu hψ_cd1 hψ_bd hs0 hsT hs_le).abs
  let I_sum : ℝ → ℝ := fun τ ↦ ∫ y, (‖∇ (w τ) y‖ ^ 2 + (deriv (fun r ↦ w r y) τ) ^ 2 +
    (w τ y) ^ 2) * gaussianWeight y
  have hc_sum : ContinuousOn I_sum (Icc s (s + 1)) :=
    ((hca.add hcb).add hcc).congr fun τ hτ ↦ by
      dsimp only [I_sum, Pi.add_apply, w]
      exact integral_sum_energy_eq hp x₀ hu (by linarith only [hs0, hτ.1]) (hsT.trans_le hτ.1)
  let I_nl : ℝ → ℝ := fun τ ↦ ∫ y, |w τ y| ^ (p + 1) *
    (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y
  let g_rhs : ℝ → ℝ := fun τ ↦ C * I_sum τ + C * (2 : ℝ) ^ |a| * s ^ (-a) * I_nl τ + C
  have hg_c : ContinuousOn g_rhs (Icc s (s + 1)) :=
    ((continuousOn_const.mul hc_sum).add (continuousOn_const.mul hcnl)).add continuousOn_const
  have hpt : ∀ τ ∈ Icc s (s + 1),
      |deriv (fun r ↦ localEnergy p a r ψ (w r)) τ| ≤ g_rhs τ := fun τ hτ ↦ by
    have hτ1 : 1 ≤ τ := hs1.trans hτ.1
    have h1 := hC_der hu x₀ hτ1 (hsT.trans_le hτ.1)
    have hnl_nn : 0 ≤ I_nl τ := integral_nonneg fun y ↦ by
      have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
        rw [← mul_pow]; exact (log_two_add_sq_pos_loc _).le
      have := gaussianWeight_pos y; positivity
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_neg_le_of_Icc_one (r := a) hs1 hτ) hC_pos.le) hnl_nn
    have h4 : C * Real.exp (-τ) ≤ C :=
      mul_le_of_le_one_right hC_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hτ1]))
    dsimp only [g_rhs, I_sum, I_nl, w] at h1 ⊢
    rw [← mul_assoc C ((2 : ℝ) ^ |a|) _] at h3
    linarith only [h1, h3, h4]
  have hmono := setIntegral_mono_on (hcder.integrableOn_Icc (μ := volume))
    (hg_c.integrableOn_Icc (μ := volume)) measurableSet_Icc hpt
  have hi_sum : IntegrableOn (fun τ ↦ C * I_sum τ) (Icc s (s + 1)) volume :=
    (continuousOn_const.mul hc_sum).integrableOn_Icc (μ := volume)
  have hi_nl : IntegrableOn (fun τ ↦ C * (2 : ℝ) ^ |a| * s ^ (-a) * I_nl τ)
      (Icc s (s + 1)) volume :=
    (continuousOn_const.mul hcnl).integrableOn_Icc (μ := volume)
  have hi_C : IntegrableOn (fun _ : ℝ ↦ C) (Icc s (s + 1)) volume :=
    (continuousOn_const : ContinuousOn _ (Icc s (s + 1))).integrableOn_Icc (μ := volume)
  have hg_eq : ∫ τ in Icc s (s + 1), g_rhs τ =
      C * (∫ τ in Icc s (s + 1), I_sum τ) +
      C * (2 : ℝ) ^ |a| * s ^ (-a) * (∫ τ in Icc s (s + 1), I_nl τ) + C := by
    dsimp only [g_rhs]
    have hadd1 := integral_add (hi_sum.add hi_nl) hi_C
    have hadd2 := integral_add hi_sum hi_nl
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul, setIntegral_const,
      Measure.real, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
  rw [hg_eq] at hmono
  obtain ⟨_, _, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  obtain ⟨_, _, hslab_sum, hslab_nl, _, _⟩ := hgb x₀ hs
  have h_sum_bd := mul_le_mul_of_nonneg_left hslab_sum hC_pos.le
  have h_nl_bd := mul_le_mul_of_nonneg_left hslab_nl (by positivity : 0 ≤ C * (2 : ℝ) ^ |a|)
  have h_C_bd : C ≤ C * s ^ γ := le_mul_of_one_le_right hC_pos.le (Real.one_le_rpow hs1 hγ)
  dsimp only [I_nl, I_sum, w, ψ] at hmono h_sum_bd h_nl_bd ⊢
  linarith only [hmono, h_sum_bd, h_nl_bd, h_C_bd,
    (by ring : C * (K * s ^ γ) + C * (2 : ℝ) ^ |a| * (K * s ^ γ) + C * s ^ γ =
      (C * (1 + (2 : ℝ) ^ |a|) * K + C) * s ^ γ)]

/-- Upper bound `localEnergy p a s (radialCutoff R) (w s) ≤ Q_up * s ^ γ` parameterized in
$\gamma \ge 0$ (`\label{ap:upELc}`, first half). -/
theorem localEnergy_upper_bound_of_globalBounds {N : ℕ} {p a γ S₀ R : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) :
    ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      HasGlobalSimilarityBounds N p a T γ S₀ K u →
      ∃ Q_up > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S₀ ≤ s →
        localEnergy p a s (radialCutoff R) (similarityTransform p a T x₀ u s) ≤
          Q_up * s ^ γ := by
  let ψ := radialCutoff (N := N) R
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_bd : ∃ M ≥ 0, ∀ y, |ψ y| ≤ M ∧ ‖∇ ψ y‖ ≤ M := by
    obtain ⟨M, hM, hMb⟩ := exists_radialCutoff_deriv_bounds (N := N) hR
    exact ⟨M, hM.le, fun y ↦ ⟨(hMb y).1, (hMb y).2.1⟩⟩
  have hψ_le1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (radialCutoff_nonneg R y)]; exact radialCutoff_le_one R y
  obtain ⟨C_der, hC_der, hslab_der⟩ := localEnergy_slab_deriv_bound (N := N) hp hγ hS₀ hR
  intro T K u hu hbds
  obtain ⟨_, hK_pos, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  let Q₁ : ℝ := C_der * (1 + (2 : ℝ) ^ |a|) * K + C_der
  let Q₃ : ℝ := max (1 / 2) (1 / (2 * (p - 1))) * K
  refine ⟨Q₁ + Q₃, by dsimp only [Q₁, Q₃]; positivity, fun x₀ {s} hs ↦ ?_⟩
  let w := similarityTransform p a T x₀ u
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hs)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs]
  have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  have hcont_E := continuousOn_localEnergy hp x₀ hu hψ_cd1.continuous hψ_le1 hs0 hsT hs_le
  have hcont_dE := continuousOn_deriv_localEnergy hp x₀ hu hψ_cd1 hψ_bd hs0 hsT hs_le
  have hca := continuousOn_integral_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hcb := continuousOn_integral_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hcc := continuousOn_integral_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  let c₀ : ℝ := max (1 / 2) (1 / (2 * (p - 1)))
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let I_sum : ℝ → ℝ := fun τ ↦
    (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
    (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) +
    (∫ y, (w τ y) ^ 2 * gaussianWeight y)
  have hE_pt : ∀ τ ∈ Icc s (s + 1), localEnergy p a τ ψ (w τ) ≤ c₀ * I_sum τ := fun τ hτ ↦ by
    have hτ0 : 0 < τ := by linarith only [hs0, hτ.1]
    have hτT : -Real.log T < τ := hsT.trans_le hτ.1
    have hi_gw := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
    have hi_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
    have hsp := localEnergy_split hp x₀ hu hψ_cd1.continuous hψ_le1 hτ0 hτT
    have hF_nn : 0 ≤ Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1)) *
        ∫ y, potential p a (scalingPhi p a τ * w τ y) * (ψ y) ^ 2 * gaussianWeight y :=
      mul_nonneg (by positivity) (integral_nonneg fun y ↦
        mul_nonneg (mul_nonneg (potential_nonneg _ _ _) (sq_nonneg _)) (gaussianWeight_pos y).le)
    have h1 : ∫ y, ‖∇ (w τ) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y ≤
        ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
      integral_mono (integrable_mul_sq_gaussianWeight hi_gw hψ_cd1.continuous hψ_le1) hi_gw
        fun y ↦ mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y)))
          (gaussianWeight_pos y).le
    have h2 : ∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y ≤
        ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
      integral_mono (integrable_mul_sq_gaussianWeight hi_w2 hψ_cd1.continuous hψ_le1) hi_w2
        fun y ↦ mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y)))
          (gaussianWeight_pos y).le
    have hpm : 0 < p - 1 := sub_pos.mpr hp
    have ha_nn : 0 ≤ ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hb_nn : 0 ≤ ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hc_nn : 0 ≤ ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    dsimp only [c₀, I_sum, w] at hsp h1 h2 ha_nn hb_nn hc_nn ⊢
    have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (2 * (p - 1)))
    have h3 := mul_le_mul_of_nonneg_right (le_max_left (1 / 2) (1 / (2 * (p - 1)))) ha_nn
    have h4 := mul_le_mul_of_nonneg_right (le_max_right (1 / 2) (1 / (2 * (p - 1)))) hc_nn
    have h5 := mul_nonneg (le_trans (by norm_num) (le_max_left (1 / 2) (1 / (2 * (p - 1))))) hb_nn
    rw [mul_add, mul_add]
    linarith only [hsp, hF_nn, h1', h2', h3, h4, h5]
  have hmono_E := setIntegral_mono_on (hcont_E.integrableOn_Icc (μ := volume))
    ((continuousOn_const.mul ((hca.add hcb).add hcc)).integrableOn_Icc (μ := volume))
    measurableSet_Icc hE_pt
  dsimp only [Pi.mul_apply, Pi.add_apply] at hmono_E; rw [integral_const_mul] at hmono_E
  obtain ⟨_, _, hslab_sum, _, _, _⟩ := hgb x₀ hs
  have hIsum_int : ∫ τ in Icc s (s + 1), I_sum τ = ∫ τ in Icc s (s + 1), ∫ y,
      (‖∇ (w τ) y‖ ^ 2 + (deriv (fun r ↦ w r y) τ) ^ 2 + (w τ y) ^ 2) * gaussianWeight y :=
    setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ (integral_sum_energy_eq hp x₀ hu
      (by linarith only [hs0, hτ.1]) (hsT.trans_le hτ.1)).symm
  have hE_int_bd : ∫ τ in Icc s (s + 1), localEnergy p a τ ψ (w τ) ≤ Q₃ * s ^ γ := by
    rw [hIsum_int] at hmono_E
    dsimp only [Q₃, c₀]; linarith only [hmono_E, mul_le_mul_of_nonneg_left hslab_sum hc₀_pos.le]
  obtain ⟨σ, hσ_mem, hσ_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs_le) hcont_E
  have hEσ_bd : localEnergy p a σ ψ (w σ) ≤ Q₃ * s ^ γ := by
    have h_const_le := setIntegral_mono_on
      ((continuousOn_const : ContinuousOn _ (Icc s (s + 1))).integrableOn_Icc (μ := volume))
      (hcont_E.integrableOn_Icc (μ := volume)) measurableSet_Icc fun τ hτ ↦ hσ_min hτ
    rw [setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at h_const_le
    exact h_const_le.trans hE_int_bd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ ↦ localEnergy p a τ ψ (w τ))
    (f' := fun τ ↦ deriv (fun r ↦ localEnergy p a r ψ (w r)) τ) (a := s) (b := σ)
    (fun τ hτ ↦ by
      rw [uIcc_of_le hσ_mem.1] at hτ
      have hd := hasDerivAt_localEnergy hp x₀ hu hψ_cd1 hψ_bd
        (by linarith only [hs0, hτ.1]) (hsT.trans_le hτ.1)
      exact hd.deriv ▸ hd)
    ((hcont_dE.mono (by rw [uIcc_of_le hσ_mem.1]; exact Icc_subset_Icc_right hσ_mem.2)
      ).intervalIntegrable)
  have h_abs_int : |∫ τ in s..σ, deriv (fun r ↦ localEnergy p a r ψ (w r)) τ| ≤ Q₁ * s ^ γ := by
    refine ((intervalIntegral.abs_integral_le_integral_abs hσ_mem.1).trans ?_).trans
      (hslab_der hu hbds x₀ hs)
    rw [intervalIntegral.integral_of_le hσ_mem.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set
      ((hcont_dE.abs.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ abs_nonneg _) (Ioc_subset_Ioc_right hσ_mem.2).eventuallySubset
  have hEs_sub : localEnergy p a s ψ (w s) - localEnergy p a σ ψ (w σ) ≤
      |∫ τ in s..σ, deriv (fun r ↦ localEnergy p a r ψ (w r)) τ| := by
    rw [← neg_sub (localEnergy p a σ ψ (w σ)), ← hftc]; exact neg_le_abs _
  dsimp only [ψ, w] at hEs_sub hEσ_bd ⊢
  linarith only [hEs_sub, h_abs_int, hEσ_bd, add_mul Q₁ Q₃ (s ^ γ)]

/-- Upper bound on `-localEnergy p a τ ψ (w τ)` purely in terms of the global scaled log-power
nonlinearity integral and an exponentially decaying Gaussian-mass error. -/
theorem neg_localEnergy_le_potential_bound {N : ℕ} {p a C_sub Mρ T : ℝ}
    (hp : 1 < p) (hC_sub : 0 < C_sub)
    (hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ)
    (hsub_bd : ∀ s ≥ 1, ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        |potential p a (scalingPhi p a s * z) -
          scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1)| ≤
        C_sub * Real.exp (-s) + C_sub / s ^ (a + 1) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : Continuous ψ) (hψ_le1 : ∀ y, |ψ y| ≤ 1)
    {τ : ℝ} (hτ1 : 1 ≤ τ) (hτT : -Real.log T < τ) :
    let w := similarityTransform p a T x₀ u;
    -localEnergy p a τ ψ (w τ) ≤
      (1 / (p + 1) + C_sub) * τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) +
      C_sub * Mρ * Real.exp (-τ) := by
  intro w
  have hτ0 : 0 < τ := by linarith only [hτ1]
  have hsp := localEnergy_split_nonlinearity hp x₀ hu hψ hψ_le1 hτ0 hτT
  have hgw_nn : 0 ≤ 1 / 2 * ∫ y, ‖∇ (w τ) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y := mul_nonneg
    (by norm_num) (integral_nonneg fun y ↦ mul_nonneg (by positivity) (gaussianWeight_pos y).le)
  have hw2_nn : 0 ≤ 1 / (2 * (p - 1)) * ∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y :=
    mul_nonneg (by positivity) (integral_nonneg fun y ↦
      mul_nonneg (by positivity) (gaussianWeight_pos y).le)
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  have hψ_sq : ∀ y, (ψ y) ^ 2 ≤ 1 := fun y ↦ by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hψ_le1 y)
  have hnl_mono : ∫ y, |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 *
        (w τ y) ^ 2)) ^ a * (ψ y) ^ 2 * gaussianWeight y ≤
      ∫ y, |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 *
        (w τ y) ^ 2)) ^ a * gaussianWeight y := by
    refine integral_mono (integrable_mul_sq_gaussianWeight hint_nl hψ hψ_le1) hint_nl fun y ↦ ?_
    have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
      rw [← mul_pow]; exact (log_two_add_sq_pos_loc _).le
    have hm := mul_le_mul_of_nonneg_left (hψ_sq y) (by positivity :
      0 ≤ |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a)
    linarith only [mul_le_mul_of_nonneg_right hm (gaussianWeight_pos y).le]
  have hmain := scaled_potential_sub_main_integral_le hp hC_sub hMρ_bd hsub_bd hu x₀ hψ hψ_le1
    hτ1 hτT
  dsimp only at hmain; rw [one_pow, mul_one] at hmain
  have hrem_int : ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        (ψ y) ^ 2 * gaussianWeight y ≤
      ∫ y, |potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)| *
        (ψ y) ^ 2 * gaussianWeight y := by
    have hirem := integrable_mul_sq_gaussianWeight
      (integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT) hψ hψ_le1
    refine integral_mono hirem (hirem.abs.congr (ae_of_all _ fun y ↦ by dsimp only; rw [abs_mul,
      abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), abs_of_pos (gaussianWeight_pos y)])) fun y ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
        (gaussianWeight_pos y).le
  have hnl_psi_nn : 0 ≤ τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) * (Real.log (2 +
      (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * (ψ y) ^ 2 * gaussianWeight y) :=
    mul_nonneg (Real.rpow_nonneg hτ0.le _) (integral_nonneg fun y ↦ by
      have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
        rw [← mul_pow]; exact (log_two_add_sq_pos_loc _).le
      have := gaussianWeight_pos y; positivity)
  linarith only [hsp, hgw_nn, hw2_nn,
    mul_le_mul_of_nonneg_left hnl_mono (by positivity : 0 ≤ 1 / (p + 1) * τ ^ (-a)),
    mul_le_mul_of_nonneg_left hnl_mono (by positivity : 0 ≤ C_sub * τ ^ (-a)),
    mul_le_mul_of_nonneg_left hrem_int
      (by positivity : 0 ≤ Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))),
    hmain, mul_le_mul_of_nonneg_right (div_le_self hC_sub.le hτ1) hnl_psi_nn]

end Papers.arxiv_2102_00768

end
