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

public import Papers.arxiv_2102_00768.LocalEnergyBase

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Localized Weighted Energy Bounds, Ball $L^{p-\varepsilon+1}$ and Gradient Estimates

Establishes the two-sided localized weighted energy estimates for `localEnergy` with smooth radial
cutoff `radialCutoff R` from Hamza–Zaag (`arXiv:2102.00768v2`), parameterized cleanly in the
polynomial growth rate $\gamma \ge 0$ (`HasGlobalSimilarityBounds`) so both Section 2
($\gamma = b + 1$) and Section 3.3 ($\gamma = 0$) reuse the exact same theorems:

- Parameterized Appendix C (`\label{ap:upELc}`): `exists_abs_localEnergy_le_of_globalBounds`;
- Proposition 2.6 (`\label{prop:upElc}`): `exists_localEnergy_bound`;
- Lemma 2.7 (`\label{rema:boundLpW12}`): `exists_ball_lp_le_grad_add_pow_of_globalBounds` and
  `exists_ball_lp_le_grad_add_pow`;
- Lemma 2.8 (`\label{lemm:tmpq2}`): `exists_ball_grad_sq_le_mul_deriv_of_globalBounds` and
  `exists_ball_grad_sq_le_mul_deriv`.

## Main declarations

- **Parameterized Appendix C & Proposition 2.6**: `exists_abs_localEnergy_le_of_globalBounds`,
  `exists_localEnergy_bound`.
- **Lemma 2.7 (`\label{rema:boundLpW12}`)**: `exists_ball_lp_le_grad_add_pow_of_globalBounds`,
  `exists_ball_lp_le_grad_add_pow`.
- **Lemma 2.8 (`\label{lemm:tmpq2}`)**: `exists_ball_grad_sq_le_mul_deriv_of_globalBounds`,
  `exists_ball_grad_sq_le_mul_deriv`.

## Source correspondence

Formalizes Appendix C (`\label{ap:upELc}`, `\eqref{E011bis2020}`–`\eqref{bis222}`),
Proposition 2.6 (`\label{prop:upElc}`, `\eqref{Eloc1}`), Lemma 2.7 (`\label{rema:boundLpW12}`,
`\eqref{31oct123}`), and Lemma 2.8 (`\label{lemm:tmpq2}`, `\eqref{equ:boundLp123}`) in
`main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Part 3: Lower bound and two-sided Appendix C / Proposition 2.6 -/

private lemma log_two_add_sq_pos_le2 (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith only [sq_nonneg u])

private lemma rpow_neg_le_of_Icc_one' {s τ r : ℝ} (hs1 : 1 ≤ s) (hτ : τ ∈ Icc s (s + 1)) :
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

private lemma integrable_mul_sq_gw {N : ℕ} {f ψ : EuclideanSpace ℝ (Fin N) → ℝ}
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

private lemma intervalIntegral_le_of_unit_slabs {g : ℝ → ℝ} {s_star s B : ℝ}
    (hss : s_star ≤ s) (hB : 0 ≤ B)
    (hg_cont : ContinuousOn g (Icc s_star (s + 1)))
    (hg_nn : ∀ τ ∈ Icc s_star (s + 1), 0 ≤ g τ)
    (hslab : ∀ a ∈ Icc s_star s, ∫ τ in Icc a (a + 1), g τ ≤ B) :
    ∫ τ in s_star..s, g τ ≤ B * (s - s_star + 1) := by
  let k : ℕ := Nat.floor (s - s_star)
  let n : ℕ := k + 1
  have hk_le : (k : ℝ) ≤ s - s_star := Nat.floor_le (sub_nonneg.mpr hss)
  have hlt_n : s - s_star < (n : ℝ) := by push_cast [n, k]; exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ s - s_star + 1 := by push_cast [n]; linarith only [hk_le]
  have hind : ∀ j : ℕ, j ≤ n → ∫ τ in s_star..(s_star + j), g τ ≤ B * j := by
    intro j hj
    induction j with
    | zero => simp
    | succ m ih =>
      have ihm := ih (Nat.le_of_succ_le hj)
      have hm_le_k : (m : ℝ) ≤ s - s_star := by
        have : m ≤ k := Nat.lt_succ_iff.mp (by simpa [n] using hj)
        exact (Nat.cast_le.mpr this).trans hk_le
      have h_int1 : IntervalIntegrable g volume s_star (s_star + m) :=
        (hg_cont.mono (by
          rw [uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg m))]
          exact Icc_subset_Icc_right (by linarith only [hm_le_k]))).intervalIntegrable
      have h_int2 : IntervalIntegrable g volume (s_star + m) (s_star + ((m + 1 : ℕ) : ℝ)) :=
        (hg_cont.mono (by
          rw [uIcc_of_le (by push_cast; linarith only)]
          exact Icc_subset_Icc (le_add_of_nonneg_right (Nat.cast_nonneg m))
            (by push_cast; linarith only [hm_le_k]))).intervalIntegrable
      have hadj := intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2
      have h_step : ∫ τ in (s_star + m)..(s_star + ((m + 1 : ℕ) : ℝ)), g τ ≤ B := by
        rw [intervalIntegral.integral_of_le (by push_cast; linarith only),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          show s_star + ((m + 1 : ℕ) : ℝ) = (s_star + m) + 1 by push_cast; ring]
        exact hslab (s_star + m) ⟨le_add_of_nonneg_right (Nat.cast_nonneg m),
          by linarith only [hm_le_k]⟩
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      linarith only [hadj, ihm, h_step, (by rw [hcast]; ring : B * ((m + 1 : ℕ) : ℝ) = B * m + B)]
  have hn_bound := hind n le_rfl
  have hs_le_n : s ≤ s_star + n := by linarith only [hlt_n]
  have hsn_le_1 : s_star + n ≤ s + 1 := by linarith only [hn_le]
  have h_mono : ∫ τ in s_star..s, g τ ≤ ∫ τ in s_star..(s_star + n), g τ := by
    rw [intervalIntegral.integral_of_le hss,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right (Nat.cast_nonneg n))]
    refine setIntegral_mono_set
      ((hg_cont.mono (Icc_subset_Icc_right hsn_le_1)).integrableOn_Icc (μ := volume) |>.mono_set
        Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦
        hg_nn τ ⟨hτ.1.le, hτ.2.trans hsn_le_1⟩)
      (Ioc_subset_Ioc_right hs_le_n).eventuallySubset
  have hB_le : B * n ≤ B * (s - s_star + 1) := mul_le_mul_of_nonneg_left hn_le hB
  linarith only [h_mono, hn_bound, hB_le]

private lemma hasDerivAt_inv_rpow_mul_sq_cutoff {N : ℕ} {p a γ T R : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) (hR : 0 < R)
    {τ : ℝ} (hτ0 : 0 < τ) (hτT : -Real.log T < τ) :
    let ψ := radialCutoff (N := N) R
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun r ↦ r ^ (-γ) * ∫ y, (w r y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y)
      (-(γ / τ) * (τ ^ (-γ) * ∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
        τ ^ (-γ) * (2 * ∫ y, w τ y * deriv (fun r ↦ w r y) τ * (ψ y) ^ 2 * gaussianWeight y))
      τ := by
  intro ψ w
  let wt : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (ψ y) ^ 2 * gaussianWeight y
  have hwt_meas : AEStronglyMeasurable wt volume :=
    ((((contDiff_radialCutoff hR).continuous.pow 2).mul
      contDiff_gaussianWeight.continuous).aestronglyMeasurable)
  have hwt_bd : ∃ M ≥ 0, ∀ y, |wt y| ≤ M * gaussianWeight y := ⟨1, zero_le_one, fun y ↦ by
    dsimp only [wt]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (gaussianWeight_pos y), one_mul]
    exact mul_le_of_le_one_left (gaussianWeight_pos y).le
      (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y))⟩
  have hJ := hasDerivAt_integral_sq_mul_weight hp x₀ hu hτ0 hτT hwt_meas hwt_bd
  have hJ' : HasDerivAt (fun r ↦ ∫ y, (w r y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y)
      (2 * ∫ y, w τ y * deriv (fun r ↦ w r y) τ * (ψ y) ^ 2 * gaussianWeight y) τ := by
    refine (hJ.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [wt]; ring))).congr_deriv ?_
    congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [wt]; ring)
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (-γ)) (-γ * τ ^ (-γ - 1)) τ := by
    simpa using (hasDerivAt_id τ).rpow_const (p := -γ) (Or.inl hτ0.ne')
  refine (hrpow.mul hJ').congr_deriv ?_
  rw [Real.rpow_sub hτ0 (-γ) 1, Real.rpow_one]; ring

private lemma hasDerivAt_shifted_localEnergy {N : ℕ} {p a γ Q₅ T R : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) (hR : 0 < R)
    {τ : ℝ} (hτ0 : 0 < τ) (hτT : -Real.log T < τ) :
    let ψ := radialCutoff (N := N) R
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun r ↦ (p + 3) * r ^ (-γ) * localEnergy p a r ψ (w r) + Q₅)
      ((p + 3) * τ ^ (-γ) * deriv (fun r ↦ localEnergy p a r ψ (w r)) τ -
        γ * (p + 3) * τ ^ (-γ - 1) * localEnergy p a τ ψ (w τ)) τ := by
  intro ψ w
  obtain ⟨M, hM, hMb⟩ := exists_radialCutoff_deriv_bounds (N := N) hR
  have hE := hasDerivAt_localEnergy hp x₀ hu ((contDiff_radialCutoff hR).of_le (by simp))
    ⟨M, hM.le, fun y ↦ ⟨(hMb y).1, (hMb y).2.1⟩⟩ hτ0 hτT
  have hE' : HasDerivAt (fun r ↦ localEnergy p a r ψ (w r))
      (deriv (fun r ↦ localEnergy p a r ψ (w r)) τ) τ := hE.deriv ▸ hE
  have hrpow : HasDerivAt (fun r : ℝ ↦ (p + 3) * r ^ (-γ))
      ((p + 3) * (-γ * τ ^ (-γ - 1))) τ := by
    simpa using ((hasDerivAt_id τ).rpow_const (p := -γ) (Or.inl hτ0.ne')).const_mul (p + 3)
  exact ((hrpow.mul hE').add_const Q₅).congr_deriv (by ring)

private lemma deriv_inv_rpow_sq_cutoff_ge {N : ℕ} {p a γ S₀ R C_sub Mρ : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) (hC_sub : 0 < C_sub)
    (hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ)
    (hsub_bd : ∀ s ≥ 1, ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        |potential p a (scalingPhi p a s * z) -
          scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1)| ≤
        C_sub * Real.exp (-s) + C_sub / s ^ (a + 1) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) :
    ∃ S_d ≥ S₀, ∃ C_IBP > (0 : ℝ),
      ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        HasGlobalSimilarityBounds N p a T γ S₀ K u →
        let ψ := radialCutoff (N := N) R;
        let Q₅ : ℝ := C_IBP * K + (p + 3) * C_sub * Mρ + 1;
        ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {τ : ℝ},
          max (1 - Real.log T) S_d ≤ τ →
          let w := similarityTransform p a T x₀ u;
          -((p + 3) * τ ^ (-γ) * localEnergy p a τ ψ (w τ) + Q₅) +
            (p - 1) / (2 * (p + 1)) * τ ^ (-γ) * (τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
              (ψ y) ^ 2 * gaussianWeight y) ≤
            deriv (fun r ↦ r ^ (-γ) * ∫ y, (w r y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) τ := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith only [hp]
  have hp3 : 0 < p + 3 := by linarith only [hp]
  have hMρ_nn : 0 ≤ Mρ := (integral_nonneg fun y ↦ (gaussianWeight_pos y).le).trans hMρ_bd
  obtain ⟨C_IBP, hC_IBP, hIBP⟩ := exists_ibp_radialCutoff_cross_bound (N := N) hR
  let S_d : ℝ := max S₀ (max (4 * |2 * a / (p - 1) - γ| + 1)
    (2 * (p + 1) * (p + 3) * C_sub / (p - 1) + 1))
  refine ⟨S_d, le_max_left _ _, C_IBP, hC_IBP, fun {T K u} hu hbds ↦ ?_⟩
  intro ψ Q₅ x₀ τ hτ w
  have hτS₀ : S₀ ≤ τ := (le_max_left _ _).trans ((le_max_right _ _).trans hτ)
  have hτ1 : 1 ≤ τ := hS₀.trans hτS₀
  have hτ0 : 0 < τ := by linarith only [hτ1]
  have hτT : -Real.log T < τ := by linarith only [le_max_left (1 - Real.log T) S_d, hτ]
  have hτ_gb : max (1 - Real.log T) S₀ ≤ τ := max_le ((le_max_left _ _).trans hτ) hτS₀
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_le1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (radialCutoff_nonneg R y)]; exact radialCutoff_le_one R y
  obtain ⟨Mψ, hMψ, hMψb⟩ := exists_radialCutoff_deriv_bounds (N := N) hR
  have hderI := (hasDerivAt_inv_rpow_mul_sq_cutoff (γ := γ) hp x₀ hu hR hτ0 hτT).deriv
  have hide := integral_mul_deriv_similarityTransform_eq hp x₀ hu hψ_cd1
    ⟨Mψ, hMψ.le, fun y ↦ ⟨(hMψb y).1, (hMψb y).2.1⟩⟩ hτ0 hτT
  have hsp := localEnergy_split_nonlinearity hp x₀ hu hψ_cd1.continuous hψ_le1 hτ0 hτT
  have hτγ_nn : 0 ≤ τ ^ (-γ) := Real.rpow_nonneg hτ0.le (-γ)
  have hτγ_le1 : τ ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ1 (neg_nonpos.mpr hγ)
  have h_gw_nn : 0 ≤ τ ^ (-γ) * ((p - 1) / 2 * ∫ y, ‖∇ (w τ) y‖ ^ 2 * (ψ y) ^ 2 *
      gaussianWeight y) :=
    mul_nonneg hτγ_nn (mul_nonneg (by positivity) (integral_nonneg fun y ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gaussianWeight_pos y).le))
  have h_w2_coef : 0 ≤ 1 / 2 + (2 * a / (p - 1) - γ) / τ := by
    have hτa : 4 * |2 * a / (p - 1) - γ| + 1 ≤ τ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hτ))
    have h1 : |2 * a / (p - 1) - γ| / τ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hτ0 (by norm_num : (0 : ℝ) < 4)]; linarith only [hτa]
    have h2 : |(2 * a / (p - 1) - γ) / τ| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hτ0]; exact h1
    linarith only [(abs_le.mp h2).1]
  have h_w2_nn : 0 ≤ τ ^ (-γ) * ((1 / 2 + (2 * a / (p - 1) - γ) / τ) *
      ∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) :=
    mul_nonneg hτγ_nn (mul_nonneg h_w2_coef (integral_nonneg fun y ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gaussianWeight_pos y).le))
  have h_ibp_bd : |-4 * ∫ y, w τ y * ψ y * ⟪∇ (w τ) y, ∇ ψ y⟫_ℝ * gaussianWeight y| ≤
      C_IBP * K * τ ^ γ := by
    obtain ⟨B, _, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hτ0 hτT le_rfl
    obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
    have hw1 : ContDiff ℝ 1 (w τ) :=
      (contDiff_three_similarityTransform hp x₀ hu hτT).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hib := hIBP (w τ) hw1 ⟨B, by positivity, fun y ↦
      ⟨(hB_pt τ ⟨le_rfl, le_rfl⟩ y).1, (hB_pt τ ⟨le_rfl, le_rfl⟩ y).2.1⟩⟩
    obtain ⟨_, _, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
    obtain ⟨_, hw2_gb, _, _, _, _⟩ := hgb x₀ hτ_gb
    have hcm := mul_le_mul_of_nonneg_left hw2_gb hC_IBP.le
    dsimp only [ψ, w] at hib hcm ⊢; linarith only [hib, hcm]
  have h_cross_ge : -(C_IBP * K) ≤
      τ ^ (-γ) * (-4 * ∫ y, w τ y * ψ y * ⟪∇ (w τ) y, ∇ ψ y⟫_ℝ * gaussianWeight y) := by
    have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h_ibp_bd) hτγ_nn
    have h_eq : τ ^ (-γ) * -(C_IBP * K * τ ^ γ) = -(C_IBP * K) := by
      rw [mul_neg, mul_comm (C_IBP * K), ← mul_assoc, ← Real.rpow_add hτ0,
        neg_add_cancel, Real.rpow_zero, one_mul]
    linarith only [h2, h_eq]
  have hmain := scaled_potential_sub_main_integral_le hp hC_sub hMρ_bd hsub_bd hu
    x₀ hψ_cd1.continuous hψ_le1 hτ1 hτT
  dsimp only at hmain; rw [one_pow, mul_one] at hmain
  have h_rem_le : (p + 3) * (Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1)) *
        ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          (ψ y) ^ 2 * gaussianWeight y) ≤
      (p + 3) * C_sub * Mρ * Real.exp (-τ) + (p + 3) * C_sub / τ * (τ ^ (-a) *
        ∫ y, |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
          (ψ y) ^ 2 * gaussianWeight y) := by
    have hirem := integrable_mul_sq_gw
      (integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT)
      hψ_cd1.continuous hψ_le1
    have h_abs : ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          (ψ y) ^ 2 * gaussianWeight y ≤
        ∫ y, |potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)| *
          (ψ y) ^ 2 * gaussianWeight y :=
      integral_mono hirem (hirem.abs.congr (ae_of_all _ fun y ↦ by
        dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)),
          abs_of_pos (gaussianWeight_pos y)]))
        fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          (sq_nonneg _)) (gaussianWeight_pos y).le
    have hW_nn : 0 ≤ Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1)) := by positivity
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_abs hW_nn) hp3.le
    have hmn := mul_le_mul_of_nonneg_left hmain hp3.le
    dsimp only [w, ψ] at hm hmn ⊢; exact (hm.trans hmn).trans_eq (by ring)
  have hτ_rem : (p + 3) * C_sub / τ ≤ (p - 1) / (2 * (p + 1)) := by
    have hτb : 2 * (p + 1) * (p + 3) * C_sub / (p - 1) + 1 ≤ τ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hτ))
    rw [div_le_div_iff₀ hτ0 (by positivity : 0 < 2 * (p + 1))]
    have h1 : (p + 3) * C_sub * (2 * (p + 1)) ≤ (p - 1) * (2 * (p + 1) * (p + 3) * C_sub /
        (p - 1) + 1) := by
      calc (p + 3) * C_sub * (2 * (p + 1))
          ≤ (p + 3) * C_sub * (2 * (p + 1)) + (p - 1) := by linarith only [hpm]
        _ = (p - 1) * (2 * (p + 1) * (p + 3) * C_sub / (p - 1) + 1) := by field_simp [hpm.ne']
    exact h1.trans (mul_le_mul_of_nonneg_left hτb hpm.le)
  have hnl_nn : 0 ≤ τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * (ψ y) ^ 2 *
      gaussianWeight y :=
    mul_nonneg (Real.rpow_nonneg hτ0.le _) (integral_nonneg fun y ↦ by
      have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
        rw [← mul_pow]; exact (log_two_add_sq_pos_le2 _).le
      have := gaussianWeight_pos y; positivity)
  have hexp_le : (p + 3) * C_sub * Mρ * Real.exp (-τ) ≤ (p + 3) * C_sub * Mρ :=
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith only [hτ1]))
  have h_rem_scaled : -((p + 3) * C_sub * Mρ) ≤
      -(τ ^ (-γ) * ((p + 3) * (Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1)) *
        ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          (ψ y) ^ 2 * gaussianWeight y))) +
      τ ^ (-γ) * ((p - 1) / (2 * (p + 1)) * (τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * (ψ y) ^ 2 *
        gaussianWeight y)) := by
    have h1 := mul_le_mul_of_nonneg_left (h_rem_le.trans (add_le_add hexp_le
      (mul_le_mul_of_nonneg_right hτ_rem hnl_nn))) hτγ_nn
    have h2 : τ ^ (-γ) * ((p + 3) * C_sub * Mρ) ≤ (p + 3) * C_sub * Mρ :=
      mul_le_of_le_one_left (by positivity) hτγ_le1
    linarith only [h1, h2]
  set I_gw := ∫ y, ‖∇ (w τ) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y
  set I_w2 := ∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y
  set I_cr := ∫ y, w τ y * ψ y * ⟪∇ (w τ) y, ∇ ψ y⟫_ℝ * gaussianWeight y
  set I_nl := ∫ y, |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 *
    (w τ y) ^ 2)) ^ a * (ψ y) ^ 2 * gaussianWeight y
  set I_rm := ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
    scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
    (ψ y) ^ 2 * gaussianWeight y
  set Wτ : ℝ := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
  have halg : deriv (fun r ↦ r ^ (-γ) * ∫ y, (w r y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) τ +
      ((p + 3) * τ ^ (-γ) * localEnergy p a τ ψ (w τ) + Q₅) -
      (p - 1) / (2 * (p + 1)) * τ ^ (-γ) * (τ ^ (-a) * I_nl) =
      τ ^ (-γ) * ((p - 1) / 2 * I_gw) +
      τ ^ (-γ) * ((1 / 2 + (2 * a / (p - 1) - γ) / τ) * I_w2) +
      (τ ^ (-γ) * (-4 * I_cr) + C_IBP * K) +
      (-(τ ^ (-γ) * ((p + 3) * (Wτ * I_rm))) +
        τ ^ (-γ) * ((p - 1) / (2 * (p + 1)) * (τ ^ (-a) * I_nl)) + (p + 3) * C_sub * Mρ) + 1 := by
    rw [hderI, hide, hsp]
    have hnl_c : 2 - (p + 3) / (p + 1) - (p - 1) / (2 * (p + 1)) = (p - 1) / (2 * (p + 1)) := by
      field_simp [hp1.ne']; ring
    have hw_c : -(γ / τ) + (-2 / (p - 1) * (1 - a / τ) + (p + 3) / (2 * (p - 1))) =
        1 / 2 + (2 * a / (p - 1) - γ) / τ := by field_simp [hpm.ne', hτ0.ne']; ring
    have hgw_c : -2 + (p + 3) * (1 / 2) = (p - 1) / 2 := by ring
    dsimp only [Q₅, Wτ]
    calc -(γ / τ) * (τ ^ (-γ) * I_w2) + τ ^ (-γ) * (2 * (-I_gw - 2 * I_cr -
            1 / (p - 1) * (1 - a / τ) * I_w2 + τ ^ (-a) * I_nl)) +
          ((p + 3) * τ ^ (-γ) * (1 / 2 * I_gw + 1 / (2 * (p - 1)) * I_w2 -
            1 / (p + 1) * τ ^ (-a) * I_nl - Wτ * I_rm) +
            (C_IBP * K + (p + 3) * C_sub * Mρ + 1)) -
          (p - 1) / (2 * (p + 1)) * τ ^ (-γ) * (τ ^ (-a) * I_nl)
        = τ ^ (-γ) * ((-2 + (p + 3) * (1 / 2)) * I_gw) +
          τ ^ (-γ) * ((-(γ / τ) + (-2 / (p - 1) * (1 - a / τ) +
            (p + 3) / (2 * (p - 1)))) * I_w2) + (τ ^ (-γ) * (-4 * I_cr) + C_IBP * K) +
          (-(τ ^ (-γ) * ((p + 3) * (Wτ * I_rm))) +
            τ ^ (-γ) * ((2 - (p + 3) / (p + 1) - (p - 1) / (2 * (p + 1))) * (τ ^ (-a) * I_nl)) +
            (p + 3) * C_sub * Mρ) + 1 := by ring
      _ = _ := by rw [hgw_c, hw_c, hnl_c]
  have h1 := h_gw_nn; have h2 := h_w2_nn; have h3 := h_cross_ge; have h4 := h_rem_scaled
  dsimp only [I_gw, I_w2, I_cr, I_nl, I_rm, Wτ] at halg h1 h2 h3 h4 ⊢
  linarith only [halg, h1, h2, h3, h4]

private lemma localEnergy_lower_bound_of_globalBounds {N : ℕ} {p a γ S₀ R : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) :
    ∃ S_lo ≥ S₀, ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      HasGlobalSimilarityBounds N p a T γ S₀ K u →
      ∃ Q_lo > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S_lo ≤ s →
        -Q_lo * s ^ γ ≤
          localEnergy p a s (radialCutoff R) (similarityTransform p a T x₀ u s) := by
  have hp1 : 0 < p + 1 := by linarith only [hp]
  have hp3 : 0 < p + 3 := by linarith only [hp]
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < (p + 3) / 4 := by linarith only [hp]
  let q : ℝ := (p + 3) / 4
  let ψ := radialCutoff (N := N) R
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_bd : ∃ M ≥ 0, ∀ y, |ψ y| ≤ M ∧ ‖∇ ψ y‖ ≤ M := by
    obtain ⟨M, hM, hMb⟩ := exists_radialCutoff_deriv_bounds (N := N) hR
    exact ⟨M, hM.le, fun y ↦ ⟨(hMb y).1, (hMb y).2.1⟩⟩
  have hψ_le1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (radialCutoff_nonneg R y)]; exact radialCutoff_le_one R y
  let M_ψ : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), (ψ y) ^ 2 * gaussianWeight y
  have hMψ_pos : 0 < M_ψ := integral_radialCutoff_sq_gaussianWeight_pos hR
  have hwt_int : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ (ψ y) ^ 2 * gaussianWeight y) :=
    (integrable_mul_sq_gw (f := fun _ ↦ 1) (integrable_gaussianWeight.congr
      (ae_of_all _ fun _ ↦ (one_mul _).symm)) hψ_cd1.continuous hψ_le1).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  have hMρ1 : 1 ≤ Mρ := le_max_left 1 _
  have hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ := le_max_right 1 _
  obtain ⟨S_d, hS_d, C_IBP, hC_IBP, hI_der⟩ :=
    deriv_inv_rpow_sq_cutoff_ge (N := N) hp hγ hS₀ hR hC_sub hMρ_bd hsub_bd
  obtain ⟨C_der, hC_der, hslab_der⟩ := localEnergy_slab_deriv_bound (N := N) hp hγ hS₀ hR
  obtain ⟨C_lh, hC_lh, h_lh⟩ := exists_scaled_log_nonlinearity_lower_half hp a
  let c_ode : ℝ := (p - 1) / (2 * (p + 1)) * C_lh * M_ψ ^ (1 - q)
  have hc_ode : 0 < c_ode := by dsimp only [c_ode]; positivity
  obtain ⟨T_star, hT_star, hblow⟩ := exists_blowUp_horizon_of_superlinear_ode hc_ode hq
  refine ⟨S_d, hS_d, fun {T K u} hu hbds ↦ ?_⟩
  obtain ⟨_, hK_pos, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  let Q₅ : ℝ := C_IBP * K + (p + 3) * C_sub * Mρ + 1
  let Q₁ : ℝ := C_der * (1 + (2 : ℝ) ^ |a|) * K + C_der
  let Q₈ : ℝ := (p + 3) * Q₁ + γ * (p + 3) * (1 / (p + 1) + C_sub) * (2 : ℝ) ^ |a| * K +
    γ * (p + 3) * C_sub * Mρ
  have hQ₈_nn : 0 ≤ Q₈ := by dsimp only [Q₈, Q₁]; positivity
  let M_G : ℝ := Q₈ * (T_star + 1) + (p - 1) / (2 * (p + 1)) * C_lh * M_ψ + 1
  have hMG_pos : 0 < M_G := by dsimp only [M_G]; positivity
  have hQ₅_pos : 0 < Q₅ := by dsimp only [Q₅]; positivity
  let Q_lo : ℝ := (M_G + Q₅) / (p + 3)
  refine ⟨Q_lo, by dsimp only [Q_lo]; positivity, fun x₀ {s_star} hs_star ↦ ?_⟩
  by_contra hlt; push Not at hlt
  let w := similarityTransform p a T x₀ u
  let I_ψ : ℝ → ℝ := fun r ↦ r ^ (-γ) * ∫ y, (w r y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y
  let G_ψ : ℝ → ℝ := fun r ↦ (p + 3) * r ^ (-γ) * localEnergy p a r ψ (w r) + Q₅
  have hs_starS₀ : S₀ ≤ s_star := hS_d.trans ((le_max_right _ _).trans hs_star)
  have hs_star1 : 1 ≤ s_star := hS₀.trans hs_starS₀
  have hs_star0 : 0 < s_star := by linarith only [hs_star1]
  have hs_starT : -Real.log T < s_star := by linarith only [le_max_left _ S_d |>.trans hs_star]
  have hG_star : G_ψ s_star ≤ -M_G := by
    have hmul : (p + 3) * s_star ^ (-γ) * localEnergy p a s_star ψ (w s_star) ≤
        (p + 3) * s_star ^ (-γ) * (-Q_lo * s_star ^ γ) :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have heq : (p + 3) * s_star ^ (-γ) * (-Q_lo * s_star ^ γ) = -(M_G + Q₅) := by
      dsimp only [Q_lo]
      rw [show (p + 3) * s_star ^ (-γ) * (-((M_G + Q₅) / (p + 3)) * s_star ^ γ) =
        -((p + 3) * ((M_G + Q₅) / (p + 3)) * (s_star ^ (-γ) * s_star ^ γ)) by ring,
        mul_div_cancel₀ _ hp3.ne', ← Real.rpow_add hs_star0, neg_add_cancel, Real.rpow_zero,
        mul_one]
    dsimp only [G_ψ, ψ, w]; linarith only [hmul, heq]
  have hG_le : ∀ τ ∈ Icc s_star (s_star + T_star), G_ψ τ ≤ -M_G + Q₈ * (T_star + 1) := by
    intro τ hτ
    have hs_end : s_star ≤ τ + 1 := by linarith only [hτ.1]
    have h_dE_c := continuousOn_deriv_localEnergy hp x₀ hu hψ_cd1 hψ_bd hs_star0 hs_starT hs_end
    have h_E_c := continuousOn_localEnergy hp x₀ hu hψ_cd1.continuous hψ_le1 hs_star0 hs_starT
      hs_end
    have h_nl_c := continuousOn_integral_scaled_log_nonlinearity_gaussianWeight hp x₀ hu
      hs_star0 hs_starT hs_end
    have hrγ_c : ContinuousOn (fun r : ℝ ↦ r ^ (-γ)) (Icc s_star (τ + 1)) :=
      continuousOn_id.rpow_const fun r hr ↦ Or.inl (by linarith only [hs_star0, hr.1] : r ≠ 0)
    have hrγ1_c : ContinuousOn (fun r : ℝ ↦ r ^ (-γ - 1)) (Icc s_star (τ + 1)) :=
      continuousOn_id.rpow_const fun r hr ↦ Or.inl (by linarith only [hs_star0, hr.1] : r ≠ 0)
    have hra_c : ContinuousOn (fun r : ℝ ↦ r ^ (-a)) (Icc s_star (τ + 1)) :=
      continuousOn_id.rpow_const fun r hr ↦ Or.inl (by linarith only [hs_star0, hr.1] : r ≠ 0)
    let g_dom : ℝ → ℝ := fun r ↦
      (p + 3) * r ^ (-γ) * |deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r| +
      γ * (p + 3) * r ^ (-γ - 1) * ((1 / (p + 1) + C_sub) * r ^ (-a) *
        (∫ y, |w r y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a *
          gaussianWeight y) + C_sub * Mρ * Real.exp (-r))
    have hg_cont : ContinuousOn g_dom (Icc s_star (τ + 1)) :=
      ((continuousOn_const.mul hrγ_c).mul h_dE_c.abs).add
        ((continuousOn_const.mul hrγ1_c).mul
          (((continuousOn_const.mul hra_c).mul h_nl_c).add
            (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)))
    have hg_nn : ∀ r ∈ Icc s_star (τ + 1), 0 ≤ g_dom r := fun r hr ↦ by
      have hr0 : 0 < r := by linarith only [hs_star0, hr.1]
      have hnl_nn : 0 ≤ ∫ y, |w r y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a * gaussianWeight y :=
        integral_nonneg fun y ↦ by
          have : 0 ≤ Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2) := by
            rw [← mul_pow]; exact (log_two_add_sq_pos_le2 _).le
          have := gaussianWeight_pos y; positivity
      dsimp only [g_dom]; positivity
    have hd_le_dom : ∀ r ∈ Icc s_star τ, deriv G_ψ r ≤ g_dom r := fun r hr ↦ by
      have hr1 : 1 ≤ r := hs_star1.trans hr.1
      have hr0 : 0 < r := by linarith only [hr1]
      have hrT : -Real.log T < r := hs_starT.trans_le hr.1
      have hder := (hasDerivAt_shifted_localEnergy (γ := γ) (Q₅ := Q₅) hp x₀ hu hR hr0 hrT).deriv
      have hneg := neg_localEnergy_le_potential_bound hp hC_sub hMρ_bd hsub_bd hu x₀
        hψ_cd1.continuous hψ_le1 hr1 hrT
      have h1 : (p + 3) * r ^ (-γ) * deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r ≤
          (p + 3) * r ^ (-γ) * |deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have h2 : -(γ * (p + 3) * r ^ (-γ - 1) * localEnergy p a r ψ (w r)) ≤
          γ * (p + 3) * r ^ (-γ - 1) * ((1 / (p + 1) + C_sub) * r ^ (-a) *
            (∫ y, |w r y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a * gaussianWeight y) +
            C_sub * Mρ * Real.exp (-r)) := by
        rw [show -(γ * (p + 3) * r ^ (-γ - 1) * localEnergy p a r ψ (w r)) =
          γ * (p + 3) * r ^ (-γ - 1) * (-localEnergy p a r ψ (w r)) by ring]
        exact mul_le_mul_of_nonneg_left hneg (by positivity)
      dsimp only [G_ψ, g_dom, ψ, w] at hder h1 h2 ⊢
      linarith only [hder, h1, h2]
    have hslab_dom : ∀ b ∈ Icc s_star τ, ∫ r in Icc b (b + 1), g_dom r ≤ Q₈ := fun b hb ↦ by
      have hb_sd : max (1 - Real.log T) S_d ≤ b := hs_star.trans hb.1
      have hb_gb : max (1 - Real.log T) S₀ ≤ b :=
        max_le (by linarith only [le_max_left (1 - Real.log T) S_d, hb_sd])
          (hS_d.trans ((le_max_right _ _).trans hb_sd))
      have hb1 : 1 ≤ b := hs_star1.trans hb.1
      have hb0 : 0 < b := by linarith only [hb1]
      have hsub_b : Icc b (b + 1) ⊆ Icc s_star (τ + 1) :=
        Icc_subset_Icc hb.1 (by linarith only [hb.2])
      have hdE_slab := hslab_der hu hbds x₀ hb_gb
      obtain ⟨_, _, _, hnl_gb, _, _⟩ := hgb x₀ hb_gb
      let d_rhs : ℝ → ℝ := fun r ↦
        (p + 3) * b ^ (-γ) * |deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r| +
        γ * (p + 3) * (1 / (p + 1) + C_sub) * (2 : ℝ) ^ |a| * b ^ (-γ) * (b ^ (-a) *
          ∫ y, |w r y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a *
            gaussianWeight y) + γ * (p + 3) * C_sub * Mρ
      have hd_rhs_c : ContinuousOn d_rhs (Icc b (b + 1)) :=
        ((continuousOn_const.mul (h_dE_c.abs.mono hsub_b)).add
          (continuousOn_const.mul (continuousOn_const.mul (h_nl_c.mono hsub_b)))).add
          continuousOn_const
      have hpt_b : ∀ r ∈ Icc b (b + 1), g_dom r ≤ d_rhs r := fun r hr ↦ by
        have hr0 : 0 < r := by linarith only [hb0, hr.1]
        have hr1 : 1 ≤ r := hb1.trans hr.1
        have hnl_nn : 0 ≤ ∫ y, |w r y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a * gaussianWeight y :=
          integral_nonneg fun y ↦ by
            have : 0 ≤ Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2) := by
              rw [← mul_pow]; exact (log_two_add_sq_pos_le2 _).le
            have := gaussianWeight_pos y; positivity
        have hrγ_le : r ^ (-γ) ≤ b ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos hb0 hr.1 (neg_nonpos.mpr hγ)
        have hrγ1_le : r ^ (-γ - 1) ≤ b ^ (-γ) := by
          rw [Real.rpow_sub hr0 (-γ) 1, Real.rpow_one]
          exact (div_le_self (Real.rpow_nonneg hr0.le (-γ)) hr1).trans hrγ_le
        have h1 : (p + 3) * r ^ (-γ) * |deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r| ≤
            (p + 3) * b ^ (-γ) * |deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrγ_le hp3.le) (abs_nonneg _)
        have h2a := rpow_neg_le_of_Icc_one' (r := a) hb1 hr
        have h2 : γ * (p + 3) * r ^ (-γ - 1) * ((1 / (p + 1) + C_sub) * r ^ (-a) *
              ∫ y, |w r y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a *
                gaussianWeight y) ≤
            γ * (p + 3) * (1 / (p + 1) + C_sub) * (2 : ℝ) ^ |a| * b ^ (-γ) * (b ^ (-a) *
              ∫ y, |w r y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a *
                gaussianWeight y) := by
          have hm := mul_le_mul hrγ1_le
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2a (by positivity : 0 ≤ 1 / (p + 1) + C_sub)) hnl_nn)
            (by positivity) (by positivity)
          have hml := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ γ * (p + 3))
          exact (hml.trans_eq' (by ring)).trans_eq (by ring)
        have h3 : γ * (p + 3) * r ^ (-γ - 1) * (C_sub * Mρ * Real.exp (-r)) ≤
            γ * (p + 3) * C_sub * Mρ := by
          have hbγ1 : b ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (neg_nonpos.mpr hγ)
          have h_exp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hr1])
          have hm : r ^ (-γ - 1) * (C_sub * Mρ * Real.exp (-r)) ≤ 1 * (C_sub * Mρ) :=
            mul_le_mul (hrγ1_le.trans hbγ1)
              (mul_le_of_le_one_right (by positivity) h_exp) (by positivity) zero_le_one
          exact ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ γ * (p + 3))).trans_eq'
            (by ring)).trans_eq (by ring)
        dsimp only [g_dom, d_rhs]
        rw [mul_add (γ * (p + 3) * r ^ (-γ - 1))]
        linarith only [h1, h2, h3]
      have hmono := setIntegral_mono_on ((hg_cont.mono hsub_b).integrableOn_Icc (μ := volume))
        (hd_rhs_c.integrableOn_Icc (μ := volume)) measurableSet_Icc hpt_b
      have hi1 : IntegrableOn (fun r ↦ (p + 3) * b ^ (-γ) *
          |deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r|) (Icc b (b + 1)) volume :=
        (continuousOn_const.mul (h_dE_c.abs.mono hsub_b)).integrableOn_Icc (μ := volume)
      have hi2 : IntegrableOn (fun r ↦ γ * (p + 3) * (1 / (p + 1) + C_sub) * (2 : ℝ) ^ |a| *
          b ^ (-γ) * (b ^ (-a) * ∫ y, |w r y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a * gaussianWeight y))
          (Icc b (b + 1)) volume :=
        (continuousOn_const.mul (continuousOn_const.mul
          (h_nl_c.mono hsub_b))).integrableOn_Icc (μ := volume)
      have hi3 : IntegrableOn (fun _ : ℝ ↦ γ * (p + 3) * C_sub * Mρ) (Icc b (b + 1)) volume :=
        (continuousOn_const : ContinuousOn _ (Icc b (b + 1))).integrableOn_Icc (μ := volume)
      have heq_rhs : ∫ r in Icc b (b + 1), d_rhs r =
          (p + 3) * b ^ (-γ) *
            (∫ r in Icc b (b + 1), |deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r|) +
          γ * (p + 3) * (1 / (p + 1) + C_sub) * (2 : ℝ) ^ |a| * b ^ (-γ) * (b ^ (-a) *
            ∫ r in Icc b (b + 1), ∫ y, |w r y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a * gaussianWeight y) +
          γ * (p + 3) * C_sub * Mρ := by
        dsimp only [d_rhs]
        have hadd1 := integral_add (hi1.add hi2) hi3
        have hadd2 := integral_add hi1 hi2
        dsimp only [Pi.add_apply] at hadd1 hadd2
        rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
          setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
          ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      rw [heq_rhs] at hmono
      have hb_inv : b ^ (-γ) * b ^ γ = 1 := by
        rw [← Real.rpow_add hb0, neg_add_cancel, Real.rpow_zero]
      have hterm1 : (p + 3) * b ^ (-γ) * ∫ r in Icc b (b + 1),
          |deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r| ≤ (p + 3) * Q₁ := by
        have hm := mul_le_mul_of_nonneg_left hdE_slab (by positivity : 0 ≤ (p + 3) * b ^ (-γ))
        dsimp only [Q₁, ψ, w] at hm ⊢
        calc _ ≤ (p + 3) * b ^ (-γ) * ((C_der * (1 + (2 : ℝ) ^ |a|) * K + C_der) * b ^ γ) := hm
          _ = (p + 3) * (C_der * (1 + (2 : ℝ) ^ |a|) * K + C_der) * (b ^ (-γ) * b ^ γ) := by ring
          _ = _ := by rw [hb_inv, mul_one]
      have hterm2 : γ * (p + 3) * (1 / (p + 1) + C_sub) * (2 : ℝ) ^ |a| * b ^ (-γ) * (b ^ (-a) *
          ∫ r in Icc b (b + 1), ∫ y, |w r y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a * gaussianWeight y) ≤
          γ * (p + 3) * (1 / (p + 1) + C_sub) * (2 : ℝ) ^ |a| * K := by
        have hm := mul_le_mul_of_nonneg_left hnl_gb
          (by positivity : 0 ≤ γ * (p + 3) * (1 / (p + 1) + C_sub) * (2 : ℝ) ^ |a| * b ^ (-γ))
        dsimp only [w] at hm ⊢
        rw [mul_comm K (b ^ γ), ← mul_assoc (_ * b ^ (-γ)) (b ^ γ) K,
          mul_assoc _ (b ^ (-γ)) (b ^ γ), hb_inv, mul_one] at hm
        exact hm
      dsimp only [Q₈]; linarith only [hmono, hterm1, hterm2]
    have hsub_u : uIcc s_star τ ⊆ Icc s_star (τ + 1) := by
      rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one)
    have hint_G' : IntervalIntegrable (deriv G_ψ) volume s_star τ := by
      have h_cont_G' : ContinuousOn (fun r ↦ (p + 3) * r ^ (-γ) *
          deriv (fun ρ ↦ localEnergy p a ρ ψ (w ρ)) r -
          γ * (p + 3) * r ^ (-γ - 1) * localEnergy p a r ψ (w r)) (Icc s_star (τ + 1)) :=
        ((continuousOn_const.mul hrγ_c).mul h_dE_c).sub
          ((continuousOn_const.mul hrγ1_c).mul h_E_c)
      have h_eq : ContinuousOn (deriv G_ψ) (Icc s_star (τ + 1)) :=
        h_cont_G'.congr fun r hr ↦
          (hasDerivAt_shifted_localEnergy (γ := γ) (Q₅ := Q₅) hp x₀ hu hR
            (by linarith only [hs_star0, hr.1]) (hs_starT.trans_le hr.1)).deriv
      exact (h_eq.mono hsub_u).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := G_ψ) (f' := deriv G_ψ) (a := s_star) (b := τ)
      (fun r hr ↦ by
        rw [uIcc_of_le hτ.1] at hr
        have hd := hasDerivAt_shifted_localEnergy (γ := γ) (Q₅ := Q₅) hp x₀ hu hR
          (by linarith only [hs_star0, hr.1]) (hs_starT.trans_le hr.1)
        exact hd.deriv ▸ hd)
      hint_G'
    have hint_der : ∫ r in s_star..τ, deriv G_ψ r ≤ ∫ r in s_star..τ, g_dom r :=
      intervalIntegral.integral_mono_on hτ.1 hint_G' (hg_cont.mono hsub_u).intervalIntegrable
        fun r hr ↦ hd_le_dom r hr
    have h_slabs := intervalIntegral_le_of_unit_slabs hτ.1 hQ₈_nn hg_cont hg_nn hslab_dom
    have hQ₈_le : Q₈ * (τ - s_star + 1) ≤ Q₈ * (T_star + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hτ.2]) hQ₈_nn
    linarith only [hG_star, hftc, hint_der, h_slabs, hQ₈_le]
  have hI_ode : ∀ τ ∈ Icc s_star (s_star + T_star), 1 + c_ode * (I_ψ τ) ^ q ≤ deriv I_ψ τ := by
    intro τ hτ
    have hτ_sd : max (1 - Real.log T) S_d ≤ τ := hs_star.trans hτ.1
    have hτ1 : 1 ≤ τ := hs_star1.trans hτ.1
    have hτ0 : 0 < τ := by linarith only [hτ1]
    have hτT : -Real.log T < τ := hs_starT.trans_le hτ.1
    have h_ge := hI_der hu hbds x₀ hτ_sd
    have hG := hG_le τ hτ
    have h_lh_int : C_lh * (∫ y, |w τ y| ^ ((p + 3) / 2) * (ψ y) ^ 2 * gaussianWeight y) -
          C_lh * M_ψ ≤
        τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * (ψ y) ^ 2 *
          gaussianWeight y := by
      have hi_nl := integrable_mul_sq_gw
        (integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT)
        hψ_cd1.continuous hψ_le1
      obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hτ0 hτT le_rfl
      obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
      have hi_half : Integrable (fun y ↦ |w τ y| ^ ((p + 3) / 2) * (ψ y) ^ 2 *
          gaussianWeight y) :=
        integrable_mul_sq_gw (integrable_mul_gaussianWeight_of_bound
          (C := B ^ ((p + 3) / 2)) (k := 0)
          (((contDiff_three_similarityTransform hp x₀ hu hτT).continuous.abs.rpow_const fun _ ↦
            Or.inr (by positivity : 0 ≤ (p + 3) / 2)).aestronglyMeasurable) fun y ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), pow_zero]
            have hr : |w τ y| ^ ((p + 3) / 2) ≤ B ^ ((p + 3) / 2) :=
              Real.rpow_le_rpow (abs_nonneg _) (hB_pt τ ⟨le_rfl, le_rfl⟩ y).1 (by positivity)
            linarith only [hr, show (0 : ℝ) ≤ B ^ ((p + 3) / 2) by positivity])
          hψ_cd1.continuous hψ_le1
      have h_sub_int : Integrable (fun y ↦ C_lh * (|w τ y| ^ ((p + 3) / 2) * (ψ y) ^ 2 *
          gaussianWeight y) - C_lh * ((ψ y) ^ 2 * gaussianWeight y)) :=
        (hi_half.const_mul C_lh).sub (hwt_int.const_mul C_lh)
      have h_mono := integral_mono h_sub_int (hi_nl.const_mul (τ ^ (-a))) fun y ↦ by
        have hwt_nn : 0 ≤ (ψ y) ^ 2 * gaussianWeight y :=
          mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
        linarith only [mul_le_mul_of_nonneg_right (h_lh τ hτ1 (w τ y)) hwt_nn]
      rw [integral_sub (hi_half.const_mul C_lh) (hwt_int.const_mul C_lh),
        integral_const_mul, integral_const_mul, integral_const_mul] at h_mono
      exact h_mono
    have h_jensen : M_ψ ^ (1 - q) * (∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) ^ q ≤
        ∫ y, |w τ y| ^ ((p + 3) / 2) * (ψ y) ^ 2 * gaussianWeight y := by
      have hi_w2 := integrable_mul_sq_gw (integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT)
        hψ_cd1.continuous hψ_le1
      obtain ⟨B, _, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hτ0 hτT le_rfl
      obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
      have hi_half : Integrable (fun y ↦ ((w τ y) ^ 2) ^ q * ((ψ y) ^ 2 * gaussianWeight y)) := by
        have h_eq : (fun y ↦ ((w τ y) ^ 2) ^ q * ((ψ y) ^ 2 * gaussianWeight y)) =
            fun y ↦ |w τ y| ^ ((p + 3) / 2) * (ψ y) ^ 2 * gaussianWeight y := funext fun y ↦ by
          rw [← sq_abs (w τ y), ← Real.rpow_two |w τ y|, ← Real.rpow_mul (abs_nonneg _),
            show (2 : ℝ) * q = (p + 3) / 2 by dsimp only [q]; ring]
          ring
        rw [h_eq]
        exact integrable_mul_sq_gw (integrable_mul_gaussianWeight_of_bound
          (C := B ^ ((p + 3) / 2)) (k := 0)
          (((contDiff_three_similarityTransform hp x₀ hu hτT).continuous.abs.rpow_const fun _ ↦
            Or.inr (by positivity : 0 ≤ (p + 3) / 2)).aestronglyMeasurable) fun y ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), pow_zero]
            have hr : |w τ y| ^ ((p + 3) / 2) ≤ B ^ ((p + 3) / 2) :=
              Real.rpow_le_rpow (abs_nonneg _) (hB_pt τ ⟨le_rfl, le_rfl⟩ y).1 (by positivity)
            linarith only [hr, show (0 : ℝ) ≤ B ^ ((p + 3) / 2) by positivity])
          hψ_cd1.continuous hψ_le1
      have hj := rpow_integral_mul_le_integral_rpow_mul (N := N) hq
        (wt := fun y ↦ (ψ y) ^ 2 * gaussianWeight y) (f := fun y ↦ (w τ y) ^ 2)
        (fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le) (fun y ↦ sq_nonneg _)
        hMψ_pos hwt_int
        (hi_w2.congr (ae_of_all _ fun y ↦ by dsimp only; ring)) hi_half
      have hrhs_eq : ∫ y, ((w τ y) ^ 2) ^ q * ((ψ y) ^ 2 * gaussianWeight y) =
          ∫ y, |w τ y| ^ ((p + 3) / 2) * (ψ y) ^ 2 * gaussianWeight y :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only
          rw [← sq_abs (w τ y), ← Real.rpow_two |w τ y|, ← Real.rpow_mul (abs_nonneg _),
            show (2 : ℝ) * q = (p + 3) / 2 by dsimp only [q]; ring]
          ring)
      have hlhs_eq : ∫ y, (w τ y) ^ 2 * ((ψ y) ^ 2 * gaussianWeight y) =
          ∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y :=
        integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      rw [hrhs_eq, hlhs_eq] at hj; exact hj
    have h_rpow_q : (I_ψ τ) ^ q ≤
        τ ^ (-γ) * (∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) ^ q := by
      have hw2_nn : 0 ≤ ∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y :=
        integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (gaussianWeight_pos y).le
      dsimp only [I_ψ]
      rw [Real.mul_rpow (Real.rpow_nonneg hτ0.le (-γ)) hw2_nn,
        ← Real.rpow_mul hτ0.le (-γ) q]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hτ1
        (by have : γ ≤ γ * q := le_mul_of_one_le_right hγ hq.le; linarith only [this]))
        (Real.rpow_nonneg hw2_nn q)
    have hτγ_le1 : τ ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ1 (neg_nonpos.mpr hγ)
    have hc_mul : (p - 1) / (2 * (p + 1)) * τ ^ (-γ) * (C_lh * M_ψ ^ (1 - q) *
        (∫ y, (w τ y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) ^ q) ≤
        (p - 1) / (2 * (p + 1)) * τ ^ (-γ) * (C_lh * ∫ y, |w τ y| ^ ((p + 3) / 2) *
          (ψ y) ^ 2 * gaussianWeight y) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h_jensen hC_lh.le).trans_eq' (by ring))
        (by positivity : 0 ≤ (p - 1) / (2 * (p + 1)) * τ ^ (-γ))
    have hnl_lo := mul_le_mul_of_nonneg_left h_lh_int
      (by positivity : 0 ≤ (p - 1) / (2 * (p + 1)) * τ ^ (-γ))
    have h1 := mul_le_mul_of_nonneg_left h_rpow_q
      (by positivity : 0 ≤ (p - 1) / (2 * (p + 1)) * C_lh * M_ψ ^ (1 - q))
    have h2 : τ ^ (-γ) * ((p - 1) / (2 * (p + 1)) * C_lh * M_ψ) ≤
        (p - 1) / (2 * (p + 1)) * C_lh * M_ψ :=
      mul_le_of_le_one_left (by positivity) hτγ_le1
    dsimp only [G_ψ, M_G, c_ode, ψ, w] at hG h_ge hnl_lo hc_mul h1 h2 ⊢
    linarith only [hG, h_ge, hnl_lo, hc_mul, h1, h2]
  exact hblow (s₀ := s_star) (I := I_ψ) (I' := deriv I_ψ)
    (fun τ hτ ↦ mul_nonneg (Real.rpow_nonneg (by linarith only [hs_star0, hτ.1]) (-γ))
      (integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (gaussianWeight_pos y).le))
    (fun τ hτ ↦
      have hd := hasDerivAt_inv_rpow_mul_sq_cutoff (γ := γ) hp x₀ hu hR
        (by linarith only [hs_star0, hτ.1]) (hs_starT.trans_le hτ.1)
      hd.deriv ▸ hd)
    hI_ode

/-- Parameterized Appendix C (`\label{ap:upELc}`, `\eqref{Eloc1}`): two-sided localized weighted
energy bound `|localEnergy p a s (radialCutoff R) (w s)| ≤ Q * s ^ γ` for any polynomial global
energy growth rate $\gamma \ge 0$ (`HasGlobalSimilarityBounds`), with threshold $S \ge S_0$
depending only on `(N, p, a, γ, S₀)`. -/
theorem exists_abs_localEnergy_le_of_globalBounds {N : ℕ} {p a γ S₀ R : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) :
    ∃ S ≥ S₀, ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      HasGlobalSimilarityBounds N p a T γ S₀ K u →
      ∃ Q > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S ≤ s →
        |localEnergy p a s (radialCutoff R) (similarityTransform p a T x₀ u s)| ≤ Q * s ^ γ := by
  obtain ⟨S_lo, hS_lo, hlo⟩ := localEnergy_lower_bound_of_globalBounds (N := N) hp hγ hS₀ hR
  refine ⟨S_lo, hS_lo, fun {T K u} hu hbds ↦ ?_⟩
  obtain ⟨Q_up, hQ_up, hup⟩ :=
    localEnergy_upper_bound_of_globalBounds (N := N) hp hγ hS₀ hR hu hbds
  obtain ⟨Q_lo, hQ_lo, hlow⟩ := hlo hu hbds
  refine ⟨max Q_up Q_lo, lt_of_lt_of_le hQ_up (le_max_left _ _), fun x₀ {s} hs ↦ ?_⟩
  have hsS₀ : max (1 - Real.log T) S₀ ≤ s :=
    max_le ((le_max_left (1 - Real.log T) S_lo).trans hs)
      (hS_lo.trans ((le_max_right (1 - Real.log T) S_lo).trans hs))
  have hsγ_nn : 0 ≤ s ^ γ :=
    Real.rpow_nonneg (by linarith only [hS₀, le_max_right (1 - Real.log T) S₀, hsS₀]) γ
  exact abs_le.mpr ⟨by nlinarith only [(hlow x₀ hs), le_max_right Q_up Q_lo, hsγ_nn],
    by nlinarith only [(hup x₀ hsS₀), le_max_left Q_up Q_lo, hsγ_nn]⟩

/-- Proposition 2.6 (`\label{prop:upElc}`, `\eqref{Eloc1}`): two-sided localized weighted energy
bound `|localEnergy p a s (radialCutoff R) (w s)| ≤ K₁₃ * s ^ (b + 1)` where
$b = m_0(p + 3)/2$. -/
theorem exists_localEnergy_bound {N : ℕ} {p a R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    ∃ m₀ > (1 : ℝ), ∃ S₄ ≥ (1 : ℝ),
      let b := m₀ * (p + 3) / 2
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ K₁₃ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (1 - Real.log T) S₄ ≤ s →
          |localEnergy p a s (radialCutoff R) (similarityTransform p a T x₀ u s)| ≤
            K₁₃ * s ^ (b + 1) := by
  obtain ⟨m₀, hm₀, _, _, S₀, hS₀, hglob⟩ :=
    exists_global_similarity_energy_bounds (N := N) hp (a := a)
  have hb1 : 0 ≤ m₀ * (p + 3) / 2 + 1 := by nlinarith only [hm₀, hp]
  obtain ⟨S₄, hS₄, hloc⟩ := exists_abs_localEnergy_le_of_globalBounds (N := N) hp hb1 hS₀ hR
  refine ⟨m₀, hm₀, S₄, hS₀.trans hS₄, fun {T u} hu ↦ ?_⟩
  obtain ⟨_, _, _, _, hgb, _⟩ := hglob hu
  exact hloc hu hgb

/-! ### Part 4: Ball $L^{p-\varepsilon+1}$ and gradient estimates (Lemmas 2.7 and 2.8) -/

/-- Parameterized Lemma 2.7 (`\label{rema:boundLpW12}`, `\eqref{31oct123}`): for any
$\varepsilon \in (0, p - 1)$, controls $\int_{B_R} |w(s, y)|^{p - \varepsilon + 1}\,dy$ by
$\|\nabla w(s)\|_{L^2(B_{2R})}^2 + s^\gamma$. -/
theorem exists_ball_lp_le_grad_add_pow_of_globalBounds {N : ℕ} {p a γ S₀ R ε : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) (hε : ε ∈ Ioo 0 (p - 1)) :
    ∃ S ≥ S₀, ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      HasGlobalSimilarityBounds N p a T γ S₀ K u →
      ∃ K₁₄ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S ≤ s →
        let w := similarityTransform p a T x₀ u
        ∫ y in Metric.ball 0 R, |w s y| ^ (p - ε + 1) ≤
          K₁₄ * ((∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) + s ^ γ) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hpε : 0 ≤ p - ε + 1 := by linarith only [hε.2]
  obtain ⟨S, hS, hloc⟩ := exists_abs_localEnergy_le_of_globalBounds (N := N) hp hγ hS₀ hR
  obtain ⟨Cε, hCε, hpot_lo⟩ := exists_scaled_potential_lower hp a ε hε
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  let cR : ℝ := Real.exp (-R ^ 2 / 4)
  have hcR : 0 < cR := Real.exp_pos _
  refine ⟨S, hS, fun {T K u} hu hbds ↦ ?_⟩
  obtain ⟨Q, hQ, hE_bd⟩ := hloc hu hbds
  obtain ⟨_, hK, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  let K₁₄ : ℝ := cR⁻¹ * max (1 / 2) (K / (2 * (p - 1)) + Q + Cε * Mρ) + 1
  refine ⟨K₁₄, by dsimp only [K₁₄]; positivity, fun x₀ {s} hs ↦ ?_⟩
  intro w
  let ψ := radialCutoff (N := N) R
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_le1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (radialCutoff_nonneg R y)]; exact radialCutoff_le_one R y
  have hsS₀ : max (1 - Real.log T) S₀ ≤ s :=
    max_le ((le_max_left (1 - Real.log T) S).trans hs)
      (hS.trans ((le_max_right (1 - Real.log T) S).trans hs))
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hsS₀)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S, hs]
  have hsγ_ge1 : 1 ≤ s ^ γ := Real.one_le_rpow hs1 hγ
  have hsp := localEnergy_split hp x₀ hu hψ_cd1.continuous hψ_le1 hs0 hsT
  have hE_lo : -(Q * s ^ γ) ≤ localEnergy p a s ψ (w s) := (abs_le.mp (hE_bd x₀ hs)).1
  obtain ⟨_, hw2_gb, _, _, _, _⟩ := hgb x₀ hsS₀
  have hw2_psi : ∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y ≤ K * s ^ γ := by
    have hi_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hs0 hsT
    have hm := integral_mono (integrable_mul_sq_gw hi_w2 hψ_cd1.continuous hψ_le1) hi_w2
      fun y ↦ mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y)))
        (gaussianWeight_pos y).le
    dsimp only [w] at hm hw2_gb ⊢; exact hm.trans hw2_gb
  have hgw_ball : ∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y ≤
      ∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2 := by
    have hw2 := (contDiff_three_similarityTransform hp x₀ hu hsT).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hgc : Continuous (fun y ↦ ‖∇ (w s) y‖ ^ 2) :=
      ((toDual ℝ _).symm.continuous.comp (hw2.continuous_fderiv (by norm_num))).norm.pow 2
    have hind_int : Integrable ((Metric.ball 0 (2 * R)).indicator fun y ↦ ‖∇ (w s) y‖ ^ 2) :=
      (integrable_indicator_iff measurableSet_ball).mpr
        ((hgc.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))).mono_set
          Metric.ball_subset_closedBall)
    have hi_gw := integrable_mul_sq_gw (integrable_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT)
      hψ_cd1.continuous hψ_le1
    have hm := integral_mono hi_gw hind_int fun y ↦ by
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
      · rw [indicator_of_mem hy]
        have hψ2 : (ψ y) ^ 2 ≤ 1 :=
          pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y)
        have hρ1 : gaussianWeight y ≤ 1 := by
          rw [gaussianWeight_def, Real.exp_le_one_iff]; nlinarith only [sq_nonneg ‖y‖]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (sq_nonneg _) hψ2) (gaussianWeight_pos y).le |>.trans
          (mul_le_of_le_one_right (sq_nonneg _) hρ1)
      · rw [indicator_of_notMem hy, show ψ y = 0 from radialCutoff_eq_zero_of_notMem_ball hR hy,
          zero_pow two_ne_zero, mul_zero, zero_mul]
    rwa [MeasureTheory.integral_indicator measurableSet_ball] at hm
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hpot_hi : W * ∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 *
      gaussianWeight y ≤ 1 / 2 * (∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) +
        (K / (2 * (p - 1)) + Q) * s ^ γ := by
    have h1 := mul_le_mul_of_nonneg_left hgw_ball (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := mul_le_mul_of_nonneg_left hw2_psi (by positivity : 0 ≤ 1 / (2 * (p - 1)))
    dsimp only [W, ψ, w] at hsp h1 h2 ⊢
    linarith only [hsp, hE_lo, h1, h2,
      (by ring : 1 / (2 * (p - 1)) * (K * s ^ γ) + Q * s ^ γ = (K / (2 * (p - 1)) + Q) * s ^ γ)]
  have hcont_lp : Continuous (fun y ↦ |w s y| ^ (p - ε + 1)) :=
    (contDiff_three_similarityTransform hp x₀ hu hsT).continuous.abs.rpow_const fun _ ↦ Or.inr hpε
  have h_lp_int : IntegrableOn (fun y ↦ |w s y| ^ (p - ε + 1)) (Metric.ball 0 R) volume :=
    (hcont_lp.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  have h_pot_int : Integrable (fun y ↦ potential p a (scalingPhi p a s * w s y) *
      (ψ y) ^ 2 * gaussianWeight y) :=
    integrable_mul_sq_gw (integrable_potential_gaussianWeight hp x₀ hu hs0 hsT)
      hψ_cd1.continuous hψ_le1
  have h_psi_int : Integrable (fun y ↦ (ψ y) ^ 2 * gaussianWeight y) :=
    (integrable_mul_sq_gw (f := fun _ ↦ 1) (integrable_gaussianWeight.congr
      (ae_of_all _ fun _ ↦ (one_mul _).symm)) hψ_cd1.continuous hψ_le1).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have h_rhs_int : Integrable (fun y ↦ (W * potential p a (scalingPhi p a s * w s y) + Cε) *
      (ψ y) ^ 2 * gaussianWeight y) :=
    ((h_pot_int.const_mul W).add (h_psi_int.const_mul Cε)).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)
  have h_ball_mono : cR * (∫ y in Metric.ball 0 R, |w s y| ^ (p - ε + 1)) ≤
      ∫ y in Metric.ball 0 R, (W * potential p a (scalingPhi p a s * w s y) + Cε) *
        (ψ y) ^ 2 * gaussianWeight y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (h_lp_int.const_mul cR) h_rhs_int.integrableOn measurableSet_ball
      fun y hy ↦ ?_
    have hψ1 : ψ y = 1 := radialCutoff_eq_one_of_mem_ball hy
    have hcR_le : cR ≤ gaussianWeight y := by
      have hyn : ‖y‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le 2
      dsimp only [cR]; rw [gaussianWeight_def, Real.exp_le_exp]; linarith only [hyn]
    have hpt := mul_le_mul (hpot_lo s hs1 (w s y)) hcR_le (by positivity)
      (by have := potential_nonneg p a (scalingPhi p a s * w s y); positivity)
    rw [hψ1, one_pow, mul_one]; dsimp only [W] at hpt ⊢; linarith only [hpt]
  have h_glob_le : ∫ y in Metric.ball 0 R, (W * potential p a (scalingPhi p a s * w s y) + Cε) *
        (ψ y) ^ 2 * gaussianWeight y ≤
      W * (∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y) +
        Cε * Mρ * s ^ γ := by
    have hle := setIntegral_le_integral (s := Metric.ball 0 R) h_rhs_int
      (ae_of_all _ fun y ↦ mul_nonneg (mul_nonneg
        (by have := potential_nonneg p a (scalingPhi p a s * w s y); positivity) (sq_nonneg _))
        (gaussianWeight_pos y).le)
    have hsplit : ∫ y, (W * potential p a (scalingPhi p a s * w s y) + Cε) *
          (ψ y) ^ 2 * gaussianWeight y =
        W * (∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y) +
          Cε * ∫ y, (ψ y) ^ 2 * gaussianWeight y := by
      calc ∫ y, (W * potential p a (scalingPhi p a s * w s y) + Cε) *
              (ψ y) ^ 2 * gaussianWeight y
          = ∫ y, (W * (potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 *
              gaussianWeight y) + Cε * ((ψ y) ^ 2 * gaussianWeight y)) :=
            integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
        _ = W * (∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y) +
              Cε * ∫ y, (ψ y) ^ 2 * gaussianWeight y := by
            rw [integral_add (h_pot_int.const_mul W) (h_psi_int.const_mul Cε),
              integral_const_mul, integral_const_mul]
    have hψ_mass : ∫ y, (ψ y) ^ 2 * gaussianWeight y ≤ Mρ := by
      refine (integral_mono h_psi_int integrable_gaussianWeight fun y ↦ ?_).trans
        (le_max_right 1 _)
      exact mul_le_of_le_one_left (gaussianWeight_pos y).le
        (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y))
    have hCε_bd : Cε * ∫ y, (ψ y) ^ 2 * gaussianWeight y ≤ Cε * Mρ * s ^ γ :=
      (mul_le_mul_of_nonneg_left hψ_mass hCε.le).trans
        (le_mul_of_one_le_right (by positivity) hsγ_ge1)
    linarith only [hle, hsplit, hCε_bd]
  have hcomb : cR * (∫ y in Metric.ball 0 R, |w s y| ^ (p - ε + 1)) ≤
      1 / 2 * (∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) +
        (K / (2 * (p - 1)) + Q + Cε * Mρ) * s ^ γ := by
    linarith only [h_ball_mono, h_glob_le, hpot_hi, (by ring :
      (K / (2 * (p - 1)) + Q) * s ^ γ + Cε * Mρ * s ^ γ = (K / (2 * (p - 1)) + Q + Cε * Mρ) *
        s ^ γ)]
  have h1 : 0 ≤ ∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ s ^ γ := Real.rpow_nonneg hs0.le γ
  have hmax_le : 1 / 2 * (∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) +
        (K / (2 * (p - 1)) + Q + Cε * Mρ) * s ^ γ ≤
      max (1 / 2) (K / (2 * (p - 1)) + Q + Cε * Mρ) *
        ((∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) + s ^ γ) := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h2)
  have hdiv := mul_le_mul_of_nonneg_left (hcomb.trans hmax_le) (inv_pos.mpr hcR).le
  rw [inv_mul_cancel_left₀ hcR.ne', ← mul_assoc] at hdiv
  exact hdiv.trans (mul_le_mul_of_nonneg_right (by dsimp only [K₁₄]; linarith only)
    (add_nonneg h1 h2))

/-- Lemma 2.7 (`\label{rema:boundLpW12}`, `\eqref{31oct123}`): for any
$\varepsilon \in (0, p - 1)$, controls $\int_{B_R} |w(s, y)|^{p - \varepsilon + 1}\,dy$ by
$\|\nabla w(s)\|_{L^2(B_{2R})}^2 + s^{b+1}$ where $b = m_0(p + 3)/2$. -/
theorem exists_ball_lp_le_grad_add_pow {N : ℕ} {p a R ε : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hε : ε ∈ Ioo 0 (p - 1)) :
    ∃ m₀ > (1 : ℝ), ∃ S₄ ≥ (1 : ℝ),
      let b := m₀ * (p + 3) / 2
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ K₁₄ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (1 - Real.log T) S₄ ≤ s →
          let w := similarityTransform p a T x₀ u
          ∫ y in Metric.ball 0 R, |w s y| ^ (p - ε + 1) ≤
            K₁₄ * ((∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) + s ^ (b + 1)) := by
  obtain ⟨m₀, hm₀, _, _, S₀, hS₀, hglob⟩ :=
    exists_global_similarity_energy_bounds (N := N) hp (a := a)
  have hb1 : 0 ≤ m₀ * (p + 3) / 2 + 1 := by nlinarith only [hm₀, hp]
  obtain ⟨S₄, hS₄, hlem⟩ :=
    exists_ball_lp_le_grad_add_pow_of_globalBounds (N := N) hp hb1 hS₀ hR hε
  refine ⟨m₀, hm₀, S₄, hS₀.trans hS₄, fun {T u} hu ↦ ?_⟩
  obtain ⟨_, _, _, _, hgb, _⟩ := hglob hu
  exact hlem hu hgb

/-- Parameterized Lemma 2.8 (`\label{lemm:tmpq2}`, `\eqref{equ:boundLp123}`): for any polynomial
global energy growth rate $\gamma \ge 0$, controls $\int_{B_R} \|\nabla w(s, y)\|^2\,dy$ by
$\|w \partial_s w \psi_R^2\|_{L^1(B_{2R})} + s^\gamma$. -/
theorem exists_ball_grad_sq_le_mul_deriv_of_globalBounds {N : ℕ} {p a γ S₀ R : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) :
    ∃ S ≥ S₀, ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      HasGlobalSimilarityBounds N p a T γ S₀ K u →
      ∃ K₁₆ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S ≤ s →
        let w := similarityTransform p a T x₀ u
        ∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2 ≤
          K₁₆ * ((∫ y in Metric.ball 0 (2 * R),
            |w s y * deriv (fun τ ↦ w τ y) s * (radialCutoff R y) ^ 2|) + s ^ γ) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith only [hp]
  have hp3 : 0 < p + 3 := by linarith only [hp]
  obtain ⟨S_loc, hS_loc, hloc⟩ := exists_abs_localEnergy_le_of_globalBounds (N := N) hp hγ hS₀ hR
  obtain ⟨C_IBP, hC_IBP, hIBP⟩ := exists_ibp_radialCutoff_cross_bound (N := N) hR
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  let cR : ℝ := Real.exp (-R ^ 2 / 4)
  have hcR : 0 < cR := Real.exp_pos _
  let S : ℝ := max S_loc ((p + 1) * (p + 3) / (p - 1) * C_sub + 1)
  refine ⟨S, hS_loc.trans (le_max_left _ _), fun {T K u} hu hbds ↦ ?_⟩
  obtain ⟨Q, hQ, hE_bd⟩ := hloc hu hbds
  obtain ⟨_, hK, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  let K_pow : ℝ := 2 * (p + 3) / (p - 1) * Q + 2 / (p - 1) * C_IBP * K +
    1 / (p - 1) * (1 + 4 * |a| / (p - 1)) * K + 2 * (p + 3) / (p - 1) * C_sub * Mρ
  let K₁₆ : ℝ := cR⁻¹ * max (4 / (p - 1)) K_pow + 1
  refine ⟨K₁₆, by dsimp only [K₁₆, K_pow]; positivity, fun x₀ {s} hs ↦ ?_⟩
  intro w
  let ψ := radialCutoff (N := N) R
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_le1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (radialCutoff_nonneg R y)]; exact radialCutoff_le_one R y
  obtain ⟨Mψ, hMψ, hMψb⟩ := exists_radialCutoff_deriv_bounds (N := N) hR
  have hs_loc : max (1 - Real.log T) S_loc ≤ s :=
    max_le ((le_max_left (1 - Real.log T) S).trans hs)
      ((le_max_left _ _).trans ((le_max_right (1 - Real.log T) S).trans hs))
  have hsS₀ : max (1 - Real.log T) S₀ ≤ s :=
    max_le ((le_max_left (1 - Real.log T) S_loc).trans hs_loc)
      (hS_loc.trans ((le_max_right (1 - Real.log T) S_loc).trans hs_loc))
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hsS₀)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S, hs]
  have hsγ_ge1 : 1 ≤ s ^ γ := Real.one_le_rpow hs1 hγ
  have hide := integral_mul_deriv_similarityTransform_eq hp x₀ hu hψ_cd1
    ⟨Mψ, hMψ.le, fun y ↦ ⟨(hMψb y).1, (hMψb y).2.1⟩⟩ hs0 hsT
  have hsp := localEnergy_split_nonlinearity hp x₀ hu hψ_cd1.continuous hψ_le1 hs0 hsT
  obtain ⟨_, hw2_gb, _, _, _, _⟩ := hgb x₀ hsS₀
  have h_w2_le : ∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y ≤ K * s ^ γ := by
    have hi_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hs0 hsT
    have hm := integral_mono (integrable_mul_sq_gw hi_w2 hψ_cd1.continuous hψ_le1) hi_w2
      fun y ↦ mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y)))
        (gaussianWeight_pos y).le
    dsimp only [w] at hm hw2_gb ⊢; exact hm.trans hw2_gb
  have h_cross_le : 8 / (p - 1) * (∫ y, w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ *
      gaussianWeight y) ≤ 2 / (p - 1) * C_IBP * K * s ^ γ := by
    obtain ⟨B, _, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
    obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
    have hw1 : ContDiff ℝ 1 (w s) :=
      (contDiff_three_similarityTransform hp x₀ hu hsT).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hib := hIBP (w s) hw1 ⟨B, by positivity, fun y ↦
      ⟨(hB_pt s ⟨le_rfl, le_rfl⟩ y).1, (hB_pt s ⟨le_rfl, le_rfl⟩ y).2.1⟩⟩
    have h0 := (neg_le_abs
      (-4 * ∫ y, w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y)).trans
      (hib.trans (mul_le_mul_of_nonneg_left hw2_gb hC_IBP.le))
    have h1 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 / (p - 1))
    dsimp only [ψ, w] at h1 ⊢
    exact (h1.trans_eq' (by ring)).trans_eq (by ring)
  have h_E_le : 2 * (p + 3) / (p - 1) * localEnergy p a s ψ (w s) ≤
      2 * (p + 3) / (p - 1) * Q * s ^ γ := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hE_bd x₀ hs_loc)).2
      (by positivity : 0 ≤ 2 * (p + 3) / (p - 1))
    linarith only [h1]
  have h_w2_term : (4 / (p - 1) ^ 2 * (1 - a / s) - (p + 3) / (p - 1) ^ 2) *
      (∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) ≤
      1 / (p - 1) * (1 + 4 * |a| / (p - 1)) * K * s ^ γ := by
    have hcoef : 4 / (p - 1) ^ 2 * (1 - a / s) - (p + 3) / (p - 1) ^ 2 ≤
        1 / (p - 1) * (1 + 4 * |a| / (p - 1)) := by
      have hid : 4 / (p - 1) ^ 2 * (1 - a / s) - (p + 3) / (p - 1) ^ 2 =
          1 / (p - 1) * (-1 - 4 * a / ((p - 1) * s)) := by field_simp [hpm.ne', hs0.ne']; ring
      have h_a : -(4 * a / ((p - 1) * s)) ≤ 4 * |a| / (p - 1) := by
        have h1 : -(4 * a / ((p - 1) * s)) ≤ |4 * a / ((p - 1) * s)| := neg_le_abs _
        have h2 : |4 * a / ((p - 1) * s)| = (4 * |a| / (p - 1)) / s := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos hpm, abs_of_pos hs0]; field_simp [hpm.ne', hs0.ne']
        exact (h1.trans_eq h2).trans (div_le_self (by positivity) hs1)
      rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith only [h_a]) (by positivity)
    have hw2_nn : 0 ≤ ∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (gaussianWeight_pos y).le
    have h_rhs := mul_le_mul_of_nonneg_left h_w2_le
      (by positivity : 0 ≤ 1 / (p - 1) * (1 + 4 * |a| / (p - 1)))
    exact (mul_le_mul_of_nonneg_right hcoef hw2_nn).trans (h_rhs.trans_eq (by ring))
  have hmain := scaled_potential_sub_main_integral_le hp hC_sub (le_max_right 1 _) hsub_bd hu
    x₀ hψ_cd1.continuous hψ_le1 hs1 hsT
  dsimp only at hmain; rw [one_pow, mul_one] at hmain
  have h_rem_le : 2 * (p + 3) / (p - 1) *
        (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          ∫ y, (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            (ψ y) ^ 2 * gaussianWeight y) -
        2 / (p + 1) * (s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
          gaussianWeight y) ≤
      2 * (p + 3) / (p - 1) * C_sub * Mρ * s ^ γ := by
    have hirem := integrable_mul_sq_gw
      (integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT)
      hψ_cd1.continuous hψ_le1
    have h_abs : ∫ y, (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          (ψ y) ^ 2 * gaussianWeight y ≤
        ∫ y, |potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)| *
          (ψ y) ^ 2 * gaussianWeight y :=
      integral_mono hirem (hirem.abs.congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)),
          abs_of_pos (gaussianWeight_pos y)])) fun y ↦
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
          (gaussianWeight_pos y).le
    have hs_rem : 2 * (p + 3) / (p - 1) * C_sub / s ≤ 2 / (p + 1) := by
      have hs_ge : (p + 1) * (p + 3) / (p - 1) * C_sub + 1 ≤ s :=
        (le_max_right _ _).trans ((le_max_right (1 - Real.log T) S).trans hs)
      rw [div_le_div_iff₀ hs0 hp1]
      have h1 : 2 * (p + 3) / (p - 1) * C_sub * (p + 1) ≤
          2 * ((p + 1) * (p + 3) / (p - 1) * C_sub + 1) := by
        linarith only [(by ring :
          2 * (p + 3) / (p - 1) * C_sub * (p + 1) = 2 * ((p + 1) * (p + 3) / (p - 1) * C_sub))]
      exact h1.trans (mul_le_mul_of_nonneg_left hs_ge zero_le_two)
    have hnl_nn : 0 ≤ s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
        gaussianWeight y :=
      mul_nonneg (Real.rpow_nonneg hs0.le _) (integral_nonneg fun y ↦ by
        have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := by
          rw [← mul_pow]; exact (log_two_add_sq_pos_le2 _).le
        have := gaussianWeight_pos y; positivity)
    have hexp_le : 2 * (p + 3) / (p - 1) * C_sub * Mρ * Real.exp (-s) ≤
        2 * (p + 3) / (p - 1) * C_sub * Mρ * s ^ γ :=
      (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith only [hs1]))).trans
        (le_mul_of_one_le_right (by positivity) hsγ_ge1)
    have hW_nn : 0 ≤ Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_abs hW_nn)
      (by positivity : 0 ≤ 2 * (p + 3) / (p - 1))
    have h2 := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2 * (p + 3) / (p - 1))
    have h3 := mul_le_mul_of_nonneg_right hs_rem hnl_nn
    have hdist : 2 * (p + 3) / (p - 1) * (C_sub * Mρ * Real.exp (-s) + C_sub / s * s ^ (-a) *
          ∫ y, |w s y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
            (ψ y) ^ 2 * gaussianWeight y) =
        2 * (p + 3) / (p - 1) * C_sub * Mρ * Real.exp (-s) +
          2 * (p + 3) / (p - 1) * C_sub / s * (s ^ (-a) *
            ∫ y, |w s y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
              (ψ y) ^ 2 * gaussianWeight y) := by ring
    dsimp only [w, ψ, Mρ] at h1 h2 h3 hexp_le hdist ⊢
    linarith only [h1, h2, h3, hexp_le, hdist]
  have h_wdt_ball : 4 / (p - 1) * ∫ y, w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 *
        gaussianWeight y ≤
      4 / (p - 1) * ∫ y in Metric.ball 0 (2 * R),
        |w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2| := by
    obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
    obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
    have hc_wdt : Continuous (fun y ↦ |w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2|) :=
      continuous_abs.comp (((contDiff_three_similarityTransform hp x₀ hu hsT).continuous.mul
        (contDiff_one_deriv_similarityTransform hp x₀ hu hs0 hsT).continuous).mul
        (hψ_cd1.continuous.pow 2))
    have hind_int : Integrable ((Metric.ball 0 (2 * R)).indicator fun y ↦
        |w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2|) :=
      (integrable_indicator_iff measurableSet_ball).mpr
        ((hc_wdt.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))).mono_set
          Metric.ball_subset_closedBall)
    have hi_wdt : Integrable (fun y ↦ w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 *
        gaussianWeight y) :=
      integrable_mul_sq_gw (integrable_mul_gaussianWeight_of_bound (C := B ^ 2) (k := 1)
        ((contDiff_three_similarityTransform hp x₀ hu hsT).continuous.mul
          (contDiff_one_deriv_similarityTransform hp x₀ hu hs0 hsT).continuous
          ).aestronglyMeasurable fun y ↦ by
          rw [abs_mul, pow_one]
          exact (mul_le_mul (hB_pt s ⟨le_rfl, le_rfl⟩ y).1
            (hB_pt s ⟨le_rfl, le_rfl⟩ y).2.2.2.2.2.1 (abs_nonneg _) hB.le).trans_eq (by ring))
        hψ_cd1.continuous hψ_le1
    have hm := integral_mono hi_wdt hind_int fun y ↦ by
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
      · rw [indicator_of_mem hy]
        have hρ1 : gaussianWeight y ≤ 1 := by
          rw [gaussianWeight_def, Real.exp_le_one_iff]; nlinarith only [sq_nonneg ‖y‖]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (gaussianWeight_pos y).le).trans
          (mul_le_of_le_one_right (abs_nonneg _) hρ1)
      · rw [indicator_of_notMem hy, show ψ y = 0 from radialCutoff_eq_zero_of_notMem_ball hR hy,
          zero_pow two_ne_zero, mul_zero, zero_mul]
    rw [MeasureTheory.integral_indicator measurableSet_ball] at hm
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h_id_gw : ∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y =
      4 / (p - 1) * (∫ y, w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 * gaussianWeight y) +
      2 * (p + 3) / (p - 1) * localEnergy p a s ψ (w s) +
      8 / (p - 1) * (∫ y, w s y * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) +
      (4 / (p - 1) ^ 2 * (1 - a / s) - (p + 3) / (p - 1) ^ 2) *
        (∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) +
      2 * (p + 3) / (p - 1) *
        (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          ∫ y, (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            (ψ y) ^ 2 * gaussianWeight y) -
      2 / (p + 1) * (s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * (ψ y) ^ 2 *
        gaussianWeight y) := by
    dsimp only [w]
    rw [hide, hsp]
    have hc1 : 4 / (p - 1) * (-1) + 2 * (p + 3) / (p - 1) * (1 / 2) = 1 := by
      field_simp [hpm.ne']; ring
    have hc2 : 4 / (p - 1) * (-2) + 8 / (p - 1) = 0 := by field_simp [hpm.ne']; ring
    have hc3 : 4 / (p - 1) * (-1 / (p - 1) * (1 - a / s)) +
        2 * (p + 3) / (p - 1) * (1 / (2 * (p - 1))) +
        (4 / (p - 1) ^ 2 * (1 - a / s) - (p + 3) / (p - 1) ^ 2) = 0 := by
      field_simp [hpm.ne', hs0.ne']; ring
    have hc4 : 4 / (p - 1) * 1 - 2 * (p + 3) / (p - 1) * (1 / (p + 1)) - 2 / (p + 1) = 0 := by
      field_simp [hpm.ne', hp1.ne']; ring
    set I_gw := ∫ y, ‖∇ (similarityTransform p a T x₀ u s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y
    set I_cr := ∫ y, similarityTransform p a T x₀ u s y * ψ y *
      ⟪∇ (similarityTransform p a T x₀ u s) y, ∇ ψ y⟫_ℝ * gaussianWeight y
    set I_w2 := ∫ y, (similarityTransform p a T x₀ u s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y
    set I_nl := ∫ y, |similarityTransform p a T x₀ u s y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * (similarityTransform p a T x₀ u s y) ^ 2)) ^ a *
      (ψ y) ^ 2 * gaussianWeight y
    set I_rm := ∫ y, (potential p a (scalingPhi p a s * similarityTransform p a T x₀ u s y) -
      scalingPhi p a s * similarityTransform p a T x₀ u s y *
        nonlinearity p a (scalingPhi p a s * similarityTransform p a T x₀ u s y) / (p + 1)) *
      (ψ y) ^ 2 * gaussianWeight y
    calc I_gw = (4 / (p - 1) * (-1) + 2 * (p + 3) / (p - 1) * (1 / 2)) * I_gw +
          (4 / (p - 1) * (-2) + 8 / (p - 1)) * I_cr +
          (4 / (p - 1) * (-1 / (p - 1) * (1 - a / s)) +
            2 * (p + 3) / (p - 1) * (1 / (2 * (p - 1))) +
            (4 / (p - 1) ^ 2 * (1 - a / s) - (p + 3) / (p - 1) ^ 2)) * I_w2 +
          (4 / (p - 1) * 1 - 2 * (p + 3) / (p - 1) * (1 / (p + 1)) - 2 / (p + 1)) *
            (s ^ (-a) * I_nl) := by rw [hc1, hc2, hc3, hc4]; ring
      _ = _ := by ring
  have h_ball_lhs : cR * (∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2) ≤
      ∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y := by
    have hi_gw := integrable_mul_sq_gw (integrable_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT)
      hψ_cd1.continuous hψ_le1
    have h1 : cR * (∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2) ≤
        ∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y := by
      have hw2 := (contDiff_three_similarityTransform hp x₀ hu hsT).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      have hgc : Continuous (fun y ↦ ‖∇ (w s) y‖ ^ 2) :=
        ((toDual ℝ _).symm.continuous.comp (hw2.continuous_fderiv (by norm_num))).norm.pow 2
      have h_ball_int : IntegrableOn (fun y ↦ ‖∇ (w s) y‖ ^ 2) (Metric.ball 0 R) volume :=
        (hgc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
          Metric.ball_subset_closedBall
      rw [← integral_const_mul]
      refine setIntegral_mono_on (h_ball_int.const_mul cR) hi_gw.integrableOn measurableSet_ball
        fun y hy ↦ ?_
      have hcR_le : cR ≤ gaussianWeight y := by
        have hyn : ‖y‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le 2
        dsimp only [cR]; rw [gaussianWeight_def, Real.exp_le_exp]; linarith only [hyn]
      rw [show ψ y = 1 from radialCutoff_eq_one_of_mem_ball hy, one_pow, mul_one, mul_comm cR]
      exact mul_le_mul_of_nonneg_left hcR_le (sq_nonneg _)
    exact h1.trans (setIntegral_le_integral hi_gw (ae_of_all _ fun y ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gaussianWeight_pos y).le))
  have hcomb : cR * (∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2) ≤
      4 / (p - 1) * (∫ y in Metric.ball 0 (2 * R),
        |w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2|) + K_pow * s ^ γ := by
    have h_rhs := add_le_add (add_le_add (add_le_add h_E_le h_cross_le) h_w2_term) h_rem_le
    rw [← add_mul, ← add_mul, ← add_mul] at h_rhs
    dsimp only [K_pow]; linarith only [h_ball_lhs, h_id_gw, h_wdt_ball, h_rhs]
  have h1 : 0 ≤ ∫ y in Metric.ball 0 (2 * R), |w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2| :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ s ^ γ := Real.rpow_nonneg hs0.le γ
  have hmax_le : 4 / (p - 1) * (∫ y in Metric.ball 0 (2 * R),
          |w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2|) + K_pow * s ^ γ ≤
      max (4 / (p - 1)) K_pow * ((∫ y in Metric.ball 0 (2 * R),
        |w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2|) + s ^ γ) := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h2)
  have hdiv := mul_le_mul_of_nonneg_left (hcomb.trans hmax_le) (inv_pos.mpr hcR).le
  rw [inv_mul_cancel_left₀ hcR.ne', ← mul_assoc] at hdiv
  exact hdiv.trans (mul_le_mul_of_nonneg_right
    (by dsimp only [K₁₆]; linarith only) (add_nonneg h1 h2))

/-- Lemma 2.8 (`\label{lemm:tmpq2}`, `\eqref{equ:boundLp123}`): controls
$\int_{B_R} \|\nabla w(s, y)\|^2\,dy$ by $\|w \partial_s w \psi_R^2\|_{L^1(B_{2R})} + s^{b+1}$
where $b = m_0(p + 3)/2$. -/
theorem exists_ball_grad_sq_le_mul_deriv {N : ℕ} {p a R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    ∃ m₀ > (1 : ℝ), ∃ S₅ ≥ (1 : ℝ),
      let b := m₀ * (p + 3) / 2
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ K₁₆ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (1 - Real.log T) S₅ ≤ s →
          let w := similarityTransform p a T x₀ u
          ∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2 ≤
            K₁₆ * ((∫ y in Metric.ball 0 (2 * R),
              |w s y * deriv (fun τ ↦ w τ y) s * (radialCutoff R y) ^ 2|) + s ^ (b + 1)) := by
  obtain ⟨m₀, hm₀, _, _, S₀, hS₀, hglob⟩ :=
    exists_global_similarity_energy_bounds (N := N) hp (a := a)
  have hb1 : 0 ≤ m₀ * (p + 3) / 2 + 1 := by nlinarith only [hm₀, hp]
  obtain ⟨S₅, hS₅, hlem⟩ :=
    exists_ball_grad_sq_le_mul_deriv_of_globalBounds (N := N) hp hb1 hS₀ hR
  refine ⟨m₀, hm₀, S₅, hS₀.trans hS₅, fun {T u} hu ↦ ?_⟩
  obtain ⟨_, _, _, _, hgb, _⟩ := hglob hu
  exact hlem hu hgb

end Papers.arxiv_2102_00768

end
