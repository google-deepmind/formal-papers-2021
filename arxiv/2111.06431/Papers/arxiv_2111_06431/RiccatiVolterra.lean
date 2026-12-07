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
public import Papers.arxiv_2111_06431.RiccatiEquations

import Papers.arxiv_2111_06431.BeamRegularity
import Papers.arxiv_2111_06431.ContradictionEstimates
import Papers.arxiv_2111_06431.RiccatiKernelBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interface Boundary Estimates at `x = 0` (Section 4)

This module completes the Riccati WKB and Volterra analysis from Section 4 of
Fathi Hassine, *Stabilization for Euler-Bernoulli beam equation with a local degenerated
Kelvin-Voigt damping* (`arXiv:2111.06431v1`, `Beam_KV.tex`) by
proving `exists_lam_lower_bound_interface_zero_le` (`(4.66)`, `(4.70)`, `(4.72)`),
bounding `|v(0)|`, `|M'(0)|`, and `|M(0)|` by `C * (Real.sqrt (E * R) + R + B_ξ)` for all
sufficiently large frequencies `lam ≥ Λ₀`.

## Formalization notes

* In `(4.62)` (`Beam_KV.tex:781`), the source asserts that `IsValidDelta α δ`
  (`α / (α + 2) < δ < 1 / α` for `0 < α < 2`) suffices for normal convergence of the Volterra
  series `(4.26)` (`(4.61)`–`(4.63)`). Because `(4.26)` dropped the square root in the Volterra
  kernel, the true WKB kernel `riccatiWeight a lam s` has modulus
  `lam * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ))` (`norm_riccatiWeight`) rather than
  `(1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))`, so when `α * δ < 1` the double-integral contraction
  bound `ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ ≤ 1 / 2` for `ξ = lam ^ (-δ)` requires
  `(1 + α) / (4 + α) < δ` (`isValidDelta_volterra_contraction_counterexample`, at `α = 1 / 2`,
  `δ = 1 / 4`, `a(x) = x ^ (1 / 2 : ℝ)`). Accordingly,
  `exists_lam_lower_bound_interface_zero_le` takes `hδ_wkb : 1 ≤ α * δ ∨ (1 + α) / (4 + α) < δ`.
  The optimal Section 5 choices of `δ` (`exists_isAdmissibleParams_strict_of_gt`) satisfy `hδ_wkb`,
  so Theorem 2.1 is unaffected.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

section InterfaceBounds

private lemma riccatiZ_zero_norm_le {a : ℝ → ℝ} (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    (U : (beamGenerator a).domain) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    {M M' : ℝ → ℂ} (hp_M : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    (lam : ℝ) {ξ : ℝ} (hξ_pos : 0 < ξ) (hξ_lt1 : ξ < 1)
    (hcontr : ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ ≤ 1 / 2)
    {B₀ : ℝ}
    (hz₀_bound : ∀ y ∈ Icc (0 : ℝ) ξ,
      ‖riccatiZZeroPlus a U vH M M' lam ξ y‖ ≤ B₀ ∧
      ‖riccatiZZeroMinus a U vH M M' lam ξ y‖ ≤ B₀) :
    ‖riccatiZPlus a vH lam ξ 0‖ ≤ 2 * B₀ ∧ ‖riccatiZMinus a vH lam ξ 0‖ ≤ 2 * B₀ := by
  have hne_0ξ : (Icc (0 : ℝ) ξ).Nonempty := ⟨0, left_mem_Icc.mpr hξ_pos.le⟩
  have hw_cont : ContinuousOn (riccatiWeight a lam) (Icc (0 : ℝ) ξ) :=
    (continuousOn_riccatiWeight ha_cont lam).mono (Icc_subset_Ico_right hξ_lt1)
  have hcontr_0ξ : (ξ - 0) * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ ≤ 1 / 2 := by
    rw [sub_zero]; exact hcontr
  constructor
  · obtain ⟨_, hsup⟩ := volterra_sup_bound_of_double_integral_le_half hξ_pos.le
      (by norm_num : ‖(-1 : ℂ)‖ ≤ 1)
      (continuousOn_riccatiZPlus ha_cont vH lam hξ_pos.le hξ_lt1)
      (continuousOn_riccatiZZeroPlus ha_cont U vH M M' lam hξ_pos.le hξ_lt1)
      hw_cont
      (fun x hx ↦ by
        rw [neg_one_mul, ← sub_eq_add_neg]
        exact riccatiZPlus_volterra_eq ha_cont U hv hp_M hM_ae lam hξ_pos hξ_lt1 hx)
      hcontr_0ξ
    have hsSup_le : sSup ((fun y ↦ ‖riccatiZZeroPlus a U vH M M' lam ξ y‖) '' Icc (0 : ℝ) ξ) ≤
        B₀ := by
      refine csSup_le (hne_0ξ.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (hz₀_bound y hy).1
    exact (hsup 0 (left_mem_Icc.mpr hξ_pos.le)).trans
      (mul_le_mul_of_nonneg_left hsSup_le zero_le_two)
  · obtain ⟨_, hsup⟩ := volterra_sup_bound_of_double_integral_le_half hξ_pos.le
      (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
      (continuousOn_riccatiZMinus ha_cont vH lam hξ_pos.le hξ_lt1)
      (continuousOn_riccatiZZeroMinus ha_cont U vH M M' lam hξ_pos.le hξ_lt1)
      hw_cont
      (fun x hx ↦ by
        rw [one_mul]
        exact riccatiZMinus_volterra_eq ha_cont U hv hp_M hM_ae lam hξ_pos hξ_lt1 hx)
      hcontr_0ξ
    have hsSup_le : sSup ((fun y ↦ ‖riccatiZZeroMinus a U vH M M' lam ξ y‖) '' Icc (0 : ℝ) ξ) ≤
        B₀ := by
      refine csSup_le (hne_0ξ.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (hz₀_bound y hy).2
    exact (hsup 0 (left_mem_Icc.mpr hξ_pos.le)).trans
      (mul_le_mul_of_nonneg_left hsSup_le zero_le_two)

private lemma moment_deriv_zero_norm_le {a : ℝ → ℝ}
    (U : (beamGenerator a).domain) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    {M M' : ℝ → ℂ} (hp_M : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    {lam ξ : ℝ} (hlam_pos : 0 < lam) (hξ_pos : 0 < ξ) (hξ_lt1 : ξ < 1) :
    let F : BeamEnergySpace := resolventResidual a lam U
    let gL2 : BeamL2 := (WithLp.ofLp F).2
    ‖M' 0‖ ≤ ‖M' ξ‖ + ‖∫ q in (0 : ℝ)..ξ, gL2 q‖ + lam * ‖∫ q in (0 : ℝ)..ξ, vH.toFun q‖ := by
  intro F gL2
  have hg_eq : gL2 = ((lam : ℂ) * I) • (WithLp.ofLp (U : BeamEnergySpace)).2 +
      MemLp.toLp (deriv M') hp_M.2.memLp_deriv := by
    dsimp only [gL2, F]
    rw [resolventResidual_def, beamGenerator_apply_eq U hv hp_M hM_ae]
    exact sub_neg_eq_add _ _
  have hderivM'_ae : deriv M' =ᵐ[beamMeasure] fun q ↦ gL2 q - ((lam : ℂ) * I) * vH.toFun q := by
    filter_upwards [Lp.coeFn_add (((lam : ℂ) * I) • (WithLp.ofLp (U : BeamEnergySpace)).2)
        (MemLp.toLp (deriv M') hp_M.2.memLp_deriv),
      Lp.coeFn_smul ((lam : ℂ) * I) (WithLp.ofLp (U : BeamEnergySpace)).2,
      MemLp.coeFn_toLp hp_M.2.memLp_deriv, hv, vH.toBeamL2_ae_eq] with q h1 h2 h3 h4 h5
    have hq : gL2 q = ((lam : ℂ) * I) * vH.toFun q + deriv M' q := by
      rw [hg_eq, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← h4, h5, h3]
    exact eq_sub_of_add_eq' hq.symm
  have hftc := hp_M.2.integral_deriv_eq_sub (⟨by norm_num, zero_le_one⟩ : (0 : ℝ) ∈ Icc (-1) 1)
    ⟨by linarith, hξ_lt1.le⟩
  have hae_0 : ∀ᵐ q ∂volume, q ∈ uIoc (0 : ℝ) ξ →
      deriv M' q = gL2 q - ((lam : ℂ) * I) * vH.toFun q := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hξ_pos.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by norm_num) hξ_lt1.le) hderivM'_ae
  rw [intervalIntegral.integral_congr_ae hae_0,
    intervalIntegral.integral_sub
      (intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ_pos.le hξ_lt1.le)
      ((vH.continuousOn_toFun.mono
        (Icc_subset_Icc (by norm_num) hξ_lt1.le)).intervalIntegrable_of_Icc
        hξ_pos.le |>.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  have hM'0_eq : M' 0 = M' ξ - (∫ q in (0 : ℝ)..ξ, gL2 q) +
      ((lam : ℂ) * I) * (∫ q in (0 : ℝ)..ξ, vH.toFun q) := by
    linear_combination hftc
  rw [hM'0_eq]
  have htri : ‖M' ξ - (∫ q in (0 : ℝ)..ξ, gL2 q) +
      ((lam : ℂ) * I) * (∫ q in (0 : ℝ)..ξ, vH.toFun q)‖ ≤
      ‖M' ξ‖ + ‖∫ q in (0 : ℝ)..ξ, gL2 q‖ +
      ‖((lam : ℂ) * I) * (∫ q in (0 : ℝ)..ξ, vH.toFun q)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hnorm_v : ‖((lam : ℂ) * I) * (∫ q in (0 : ℝ)..ξ, vH.toFun q)‖ =
      lam * ‖∫ q in (0 : ℝ)..ξ, vH.toFun q‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
      Complex.norm_I, mul_one]
  linarith

private lemma moment_zero_norm_le {a : ℝ → ℝ}
    (U : (beamGenerator a).domain) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    {M M' : ℝ → ℂ} (hp_M : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    {lam ξ : ℝ} (hlam_pos : 0 < lam) (hξ_pos : 0 < ξ) (hξ_lt1 : ξ < 1) :
    let F : BeamEnergySpace := resolventResidual a lam U
    let gL2 : BeamL2 := (WithLp.ofLp F).2
    ‖M 0‖ ≤ ‖M ξ‖ + ‖M' ξ‖ + lam * ‖∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ, vH.toFun q‖ +
      ‖∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ, gL2 q‖ := by
  intro F gL2
  have hm := moment_double_ftc_eq U hv hp_M hM_ae lam le_rfl hξ_pos.le hξ_lt1.le
  dsimp only [F, gL2] at hm
  rw [hm]
  have htri : ‖M ξ - M' ξ * ((ξ - 0 : ℝ) : ℂ) -
      ((lam : ℂ) * I) * (∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ, vH.toFun q) +
      ∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ, gL2 q‖ ≤
      ‖M ξ‖ + ‖M' ξ * ((ξ - 0 : ℝ) : ℂ)‖ +
      ‖((lam : ℂ) * I) * (∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ, vH.toFun q)‖ +
      ‖∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ, gL2 q‖ :=
    (norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  have hM'ξ : ‖M' ξ * ((ξ - 0 : ℝ) : ℂ)‖ ≤ ‖M' ξ‖ := by
    rw [norm_mul, sub_zero, Complex.norm_real, Real.norm_of_nonneg hξ_pos.le]
    exact mul_le_of_le_one_right (norm_nonneg _) hξ_lt1.le
  have hnorm_v : ‖((lam : ℂ) * I) * (∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ, vH.toFun q)‖ =
      lam * ‖∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ, vH.toFun q‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
      Complex.norm_I, mul_one]
  linarith

private lemma exists_interface_kernel_constants
    {a : ℝ → ℝ} {α κ : ℝ} (ha : DampingAssumption a α κ)
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    {γ δ β₀ β' β'' β βBar : ℝ}
    (hparam : IsAdmissibleParams α γ δ β₀ β' β'' β βBar)
    (hδ_wkb : 1 ≤ α * δ ∨ (1 + α) / (4 + α) < δ) :
    ∃ Λ₁ ≥ (2 : ℝ), ∃ C_H > (0 : ℝ), ∃ C_h > (0 : ℝ), ∃ C_mh > (0 : ℝ), ∃ C_inv > (0 : ℝ),
      (∀ vH : BeamH2Zero,
        IntegrableOn (fun x : ℝ ↦ x ^ β * ‖vH.toFun x‖ ^ 2) (Ioo (0 : ℝ) 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖vH.toFun x‖ ^ 2 ≤
          C_H * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) ∧
      (∀ {lam ξ : ℝ}, Λ₁ ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
        ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ ≤ 1 / 2) ∧
      (∀ {lam ξ : ℝ}, Λ₁ ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
        ξ * lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ C_h) ∧
      (∀ {lam ξ : ℝ}, Λ₁ ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
        ξ * lam * Real.sqrt (∫ s in (0 : ℝ)..ξ,
            s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) ≤
          C_mh * lam ^ (1 - (3 - β) / 2 * δ)) ∧
      (∀ {lam ξ : ℝ}, Λ₁ ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
        ξ * Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * lam ^ (-γ) ≤ C_inv) := by
  have hα : 0 < α := ha.1
  have ha_cont : ContinuousOn a (Ico (0 : ℝ) 1) := ha.2.2.2.2.2.2.1
  obtain ⟨c_a, hc_pos, ha_low⟩ := ha.exists_lower_bound_rpow
  rcases hparam with ⟨_, hδ, hΔ, hβ_gt, hβ_lt, _, _, hpair, _, hp, _, hβγ⟩
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨C_H, hCH_pos, hCH⟩ := hardy_double_weighted_vH_bound hα hc_pos ha_low ha_cont ha_bdd
    hβ_gt hpair
  by_cases hαδ : 1 ≤ α * δ
  · have hδ_half : 1 / 2 < δ := by
      rcases hΔ with ⟨_, hδ_lt, _, _⟩ | ⟨hδ_half, _⟩
      · have : α * δ < 1 := (lt_div_iff₀' hα).mp hδ_lt
        linarith
      · exact hδ_half
    set η : ℝ := 2 * δ - 1
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    set Λ₁ : ℝ := max 2 ((2 : ℝ) ^ (1 / η))
    refine ⟨Λ₁, le_max_left _ _, C_H, hCH_pos, 1, zero_lt_one,
      (1 - β) ^ (-(1 / 2 : ℝ)), by positivity, 1, zero_lt_one, hCH, ?_, ?_, ?_, ?_⟩
    · intro lam ξ hlam hξ0 hξ_le
      have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hlam)
      have hlam_pos : 0 < lam := by linarith
      have hx₂_le1 : lam ^ (-δ) ≤ 1 := rpow_neg_le_one_of_one_le hlam1 hδ.le
      have hint_w : ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ ≤ lam * ξ := by
        have hint_eq : ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ =
            ∫ s in (0 : ℝ)..ξ, lam * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) :=
          intervalIntegral.integral_congr fun s _ ↦ norm_riccatiWeight a hlam_pos.le s
        rw [hint_eq, intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
        calc ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ))
            ≤ ∫ _ in (0 : ℝ)..ξ, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hξ0.le
                (intervalIntegrable_rpow_one_add_lam_sq_of_le_one ha_cont (by norm_num) lam
                  le_rfl hξ0.le (hξ_le.trans hx₂_le1))
                intervalIntegrable_const fun s _ ↦
                  rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) lam (a s)
          _ = ξ := by simp
      have hpow_le : lam ^ (-η) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ^ (1 / η) ≤ lam := (le_max_right _ _).trans hlam
        have h2 : (2 : ℝ) ≤ lam ^ η := by
          calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη_pos.ne', Real.rpow_one]
            _ ≤ lam ^ η := Real.rpow_le_rpow (by positivity) h1 hη_pos.le
        rw [Real.rpow_neg hlam_pos.le]
        exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
      calc ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖
          ≤ ξ * (lam * ξ) := mul_le_mul_of_nonneg_left hint_w hξ0.le
        _ ≤ lam ^ (-δ) * (lam * lam ^ (-δ)) := by gcongr
        _ = lam ^ (-η) := by
            calc lam ^ (-δ) * (lam * lam ^ (-δ))
                = lam ^ (1 : ℝ) * lam ^ (-δ) * lam ^ (-δ) := by rw [Real.rpow_one]; ring
              _ = lam ^ ((1 : ℝ) + -δ + -δ) := by
                  rw [Real.rpow_add hlam_pos, Real.rpow_add hlam_pos]
              _ = lam ^ (-η) := by dsimp only [η]; ring_nf
        _ ≤ 1 / 2 := hpow_le
    · intro lam ξ hlam hξ0 hξ_le
      have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hlam)
      have hlam_pos : 0 < lam := by linarith
      have hx₂_le1 : lam ^ (-δ) ≤ 1 := rpow_neg_le_one_of_one_le hlam1 hδ.le
      have hint : ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ξ := by
        calc ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))
            ≤ ∫ _ in (0 : ℝ)..ξ, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hξ0.le
                (intervalIntegrable_rpow_one_add_lam_sq_of_le_one ha_cont (by norm_num) lam
                  le_rfl hξ0.le (hξ_le.trans hx₂_le1))
                intervalIntegrable_const fun s _ ↦
                  rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) lam (a s)
          _ = ξ := by simp
      calc ξ * lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))
          ≤ ξ * lam * ξ := mul_le_mul_of_nonneg_left hint (by positivity)
        _ ≤ lam ^ (-δ) * lam * lam ^ (-δ) := by gcongr
        _ = lam ^ (1 - 2 * δ) := by
            calc lam ^ (-δ) * lam * lam ^ (-δ)
                = lam ^ (1 : ℝ) * lam ^ (-δ) * lam ^ (-δ) := by rw [Real.rpow_one]; ring
              _ = lam ^ ((1 : ℝ) + -δ + -δ) := by
                  rw [Real.rpow_add hlam_pos, Real.rpow_add hlam_pos]
              _ = lam ^ (1 - 2 * δ) := by ring_nf
        _ ≤ 1 := by
            have h1 := rpow_neg_le_one_of_one_le hlam1 (show 0 ≤ -(1 - 2 * δ) by linarith)
            simpa only [neg_neg] using h1
    · intro lam ξ hlam hξ0 hξ_le
      have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hlam)
      have hlam_pos : 0 < lam := by linarith
      have hx₂_le1 : lam ^ (-δ) ≤ 1 := rpow_neg_le_one_of_one_le hlam1 hδ.le
      have hg_int : IntervalIntegrable
          (fun s : ℝ ↦ s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) volume 0 ξ :=
        intervalIntegrable_rpow_mul_half ha_cont hβ_lt hξ0.le (hξ_le.trans hx₂_le1)
      have hrpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-β)) volume 0 ξ :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β)
      have hint : ∫ s in (0 : ℝ)..ξ,
          s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) ≤
          (1 - β)⁻¹ * lam ^ (-δ * (1 - β)) := by
        calc ∫ s in (0 : ℝ)..ξ, s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))
            ≤ ∫ s in (0 : ℝ)..ξ, s ^ (-β) :=
              intervalIntegral.integral_mono_on hξ0.le hg_int hrpow_int fun s hs ↦
                mul_le_of_le_one_right (Real.rpow_nonneg hs.1 _)
                  (rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) lam (a s))
          _ = (1 - β)⁻¹ * ξ ^ (1 - β) := by
              rw [integral_rpow (Or.inl (by linarith : -1 < -β)),
                Real.zero_rpow (by linarith : -β + 1 ≠ 0), sub_zero,
                show -β + 1 = 1 - β by ring, div_eq_mul_inv, mul_comm]
          _ ≤ (1 - β)⁻¹ * (lam ^ (-δ)) ^ (1 - β) := by gcongr
          _ = (1 - β)⁻¹ * lam ^ (-δ * (1 - β)) := by rw [← Real.rpow_mul hlam_pos.le]
      have hsqrt : Real.sqrt (∫ s in (0 : ℝ)..ξ,
          s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) ≤
          (1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 - β) / 2 * δ) := by
        calc Real.sqrt (∫ s in (0 : ℝ)..ξ,
                s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)))
            ≤ Real.sqrt ((1 - β)⁻¹ * lam ^ (-δ * (1 - β))) := Real.sqrt_le_sqrt hint
          _ = Real.sqrt ((1 - β)⁻¹) * Real.sqrt (lam ^ (-δ * (1 - β))) :=
              Real.sqrt_mul (by positivity) _
          _ = (1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 - β) / 2 * δ) := by
              simp only [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul h1β.le,
                ← Real.rpow_mul hlam_pos.le]
              ring_nf
      calc ξ * lam * Real.sqrt (∫ s in (0 : ℝ)..ξ,
              s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)))
          ≤ lam ^ (-δ) * lam * ((1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 - β) / 2 * δ)) := by
            gcongr
        _ = (1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (1 - (3 - β) / 2 * δ) := by
            have hpow : lam ^ (-δ) * lam * lam ^ (-(1 - β) / 2 * δ) =
                lam ^ (1 - (3 - β) / 2 * δ) := by
              calc lam ^ (-δ) * lam * lam ^ (-(1 - β) / 2 * δ)
                  = lam ^ (1 : ℝ) * lam ^ (-δ) * lam ^ (-(1 - β) / 2 * δ) := by
                      rw [Real.rpow_one]; ring
                _ = lam ^ ((1 : ℝ) + -δ + -(1 - β) / 2 * δ) := by
                      rw [Real.rpow_add hlam_pos, Real.rpow_add hlam_pos]
                _ = lam ^ (1 - (3 - β) / 2 * δ) := by ring_nf
            calc lam ^ (-δ) * lam * ((1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 - β) / 2 * δ))
                = (1 - β) ^ (-(1 / 2 : ℝ)) * (lam ^ (-δ) * lam * lam ^ (-(1 - β) / 2 * δ)) := by
                    ring
              _ = (1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (1 - (3 - β) / 2 * δ) := by rw [hpow]
    · intro lam ξ hlam hξ0 hξ_le
      have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hlam)
      have hlam_pos : 0 < lam := by linarith
      have hx₂_le1 : lam ^ (-δ) ≤ 1 := rpow_neg_le_one_of_one_le hlam1 hδ.le
      have hint : ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹ ≤ ξ := by
        have hf_eq : ∀ s : ℝ, (1 + lam ^ 2 * a s ^ 2)⁻¹ =
            (1 + lam ^ 2 * a s ^ 2) ^ (-(1 : ℝ)) := fun s ↦ (Real.rpow_neg_one _).symm
        simp_rw [hf_eq]
        calc ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 : ℝ))
            ≤ ∫ _ in (0 : ℝ)..ξ, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hξ0.le
                (intervalIntegrable_rpow_one_add_lam_sq_of_le_one ha_cont zero_le_one lam le_rfl
                  hξ0.le (hξ_le.trans hx₂_le1))
                intervalIntegrable_const fun s _ ↦
                  rpow_one_add_lam_sq_mul_sq_neg_le_one zero_le_one lam (a s)
          _ = ξ := by simp
      have hsqrt : Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) ≤ lam ^ (-δ / 2) := by
        calc Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹)
            ≤ Real.sqrt (lam ^ (-δ)) := Real.sqrt_le_sqrt (hint.trans hξ_le)
          _ = lam ^ (-δ / 2) := by
              simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_pos.le]; ring_nf
      calc ξ * Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * lam ^ (-γ)
          ≤ lam ^ (-δ) * lam ^ (-δ / 2) * lam ^ (-γ) := by gcongr
        _ = lam ^ (-3 / 2 * δ - γ) := by
            rw [← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos]; ring_nf
        _ ≤ 1 := by
            have h1 := rpow_neg_le_one_of_one_le hlam1 (show 0 ≤ -(-3 / 2 * δ - γ) by linarith)
            simpa only [neg_neg] using h1
  · push Not at hαδ
    have hδ_low_wkb : (1 + α) / (4 + α) < δ := hδ_wkb.resolve_left (not_le.mpr hαδ)
    have hδ_low_delta : α / (α + 2) < δ := by
      rcases hΔ with ⟨h1, _, _, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact False.elim (not_lt_of_ge ((div_le_iff₀' hα).mp h2) hαδ)
    obtain ⟨C_q, hCq_pos, hCq⟩ := integral_rpow_quarter_le hα hc_pos ha_low ha_cont hδ hαδ
    obtain ⟨C_h, hCh_pos, hCh⟩ := integral_rpow_half_le hα hc_pos ha_low ha_cont hδ hαδ
    obtain ⟨C_mh, hCmh_pos, hCmh⟩ := integral_rpow_mul_half_le hα hc_pos ha_low ha_cont hδ hαδ hβ_lt
    obtain ⟨C_inv, hCinv_pos, hCinv⟩ := integral_rpow_inv_le hα hc_pos ha_low ha_cont hδ hαδ
    set η : ℝ := δ + (1 + 2 * δ) / (2 + α) - 1
    have hη_pos : 0 < η := by
      dsimp only [η]
      have hmul : 1 + α < δ * (4 + α) := (div_lt_iff₀ (by linarith)).mp hδ_low_wkb
      rw [sub_pos, ← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith)]
      linarith [show (1 - δ) * (2 + α) = 2 + α - 2 * δ - α * δ by ring,
        show δ * (4 + α) = 4 * δ + α * δ by ring]
    set Λ₁ : ℝ := max 2 ((2 * C_q) ^ (1 / η))
    refine ⟨Λ₁, le_max_left _ _, C_H, hCH_pos, C_h, hCh_pos,
      Real.sqrt C_mh, Real.sqrt_pos.mpr hCmh_pos, Real.sqrt C_inv, Real.sqrt_pos.mpr hCinv_pos,
      hCH, ?_, ?_, ?_, ?_⟩
    · intro lam ξ hlam hξ0 hξ_le
      have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hlam)
      have hlam_pos : 0 < lam := by linarith
      have hint_w : ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ ≤
          lam * (C_q * lam ^ (-(1 + 2 * δ) / (2 + α))) := by
        have hint_eq : ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ =
            ∫ s in (0 : ℝ)..ξ, lam * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) :=
          intervalIntegral.integral_congr fun s _ ↦ norm_riccatiWeight a hlam_pos.le s
        rw [hint_eq, intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hCq hlam1 hξ0 hξ_le) hlam_pos.le
      have hpow_le : C_q * lam ^ (-η) ≤ 1 / 2 := by
        have h1 : (2 * C_q) ^ (1 / η) ≤ lam := (le_max_right _ _).trans hlam
        have h2 : 2 * C_q ≤ lam ^ η := by
          calc 2 * C_q = ((2 * C_q) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one]
            _ ≤ lam ^ η := Real.rpow_le_rpow (by positivity) h1 hη_pos.le
        rw [Real.rpow_neg hlam_pos.le]
        calc C_q * (lam ^ η)⁻¹ ≤ C_q * (2 * C_q)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) hCq_pos.le
          _ = 1 / 2 := by field_simp [hCq_pos.ne']
      have hw_nonneg : 0 ≤ ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ :=
        intervalIntegral.integral_nonneg hξ0.le fun _ _ ↦ norm_nonneg _
      calc ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖
          ≤ lam ^ (-δ) * (lam * (C_q * lam ^ (-(1 + 2 * δ) / (2 + α)))) :=
            mul_le_mul hξ_le hint_w hw_nonneg (Real.rpow_nonneg hlam_pos.le _)
        _ = C_q * lam ^ (-η) := by
            have hpow : lam ^ (-δ) * (lam * lam ^ (-(1 + 2 * δ) / (2 + α))) = lam ^ (-η) := by
              calc lam ^ (-δ) * (lam * lam ^ (-(1 + 2 * δ) / (2 + α)))
                  = lam ^ (1 : ℝ) * lam ^ (-δ) * lam ^ (-(1 + 2 * δ) / (2 + α)) := by
                      rw [Real.rpow_one]; ring
                _ = lam ^ ((1 : ℝ) + -δ + -(1 + 2 * δ) / (2 + α)) := by
                      rw [Real.rpow_add hlam_pos, Real.rpow_add hlam_pos]
                _ = lam ^ (-η) := by dsimp only [η]; ring_nf
            calc lam ^ (-δ) * (lam * (C_q * lam ^ (-(1 + 2 * δ) / (2 + α))))
                = C_q * (lam ^ (-δ) * (lam * lam ^ (-(1 + 2 * δ) / (2 + α)))) := by ring
              _ = C_q * lam ^ (-η) := by rw [hpow]
        _ ≤ 1 / 2 := hpow_le
    · intro lam ξ hlam hξ0 hξ_le
      have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hlam)
      have hlam_pos : 0 < lam := by linarith
      have hexp_le : 1 - δ - (1 + δ) / (1 + α) ≤ 0 := by
        have hmul : α < δ * (α + 2) := (div_lt_iff₀ (by linarith)).mp hδ_low_delta
        rw [sub_nonpos, le_div_iff₀ (by linarith)]
        linarith [show (1 - δ) * (1 + α) = 1 + α - δ - α * δ by ring,
          show δ * (α + 2) = α * δ + 2 * δ by ring]
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) :=
        intervalIntegral.integral_nonneg hξ0.le fun _ _ ↦
          (Real.rpow_pos_of_pos (by positivity) _).le
      calc ξ * lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))
          ≤ lam ^ (-δ) * lam * (C_h * lam ^ (-(1 + δ) / (1 + α))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hξ_le hlam_pos.le)
              (hCh hlam1 hξ0 hξ_le) hint_nn (by positivity)
        _ = C_h * lam ^ (1 - δ - (1 + δ) / (1 + α)) := by
            have hpow : lam ^ (-δ) * lam * lam ^ (-(1 + δ) / (1 + α)) =
                lam ^ (1 - δ - (1 + δ) / (1 + α)) := by
              calc lam ^ (-δ) * lam * lam ^ (-(1 + δ) / (1 + α))
                  = lam ^ (1 : ℝ) * lam ^ (-δ) * lam ^ (-(1 + δ) / (1 + α)) := by
                      rw [Real.rpow_one]; ring
                _ = lam ^ ((1 : ℝ) + -δ + -(1 + δ) / (1 + α)) := by
                      rw [Real.rpow_add hlam_pos, Real.rpow_add hlam_pos]
                _ = lam ^ (1 - δ - (1 + δ) / (1 + α)) := by ring_nf
            calc lam ^ (-δ) * lam * (C_h * lam ^ (-(1 + δ) / (1 + α)))
                = C_h * (lam ^ (-δ) * lam * lam ^ (-(1 + δ) / (1 + α))) := by ring
              _ = C_h * lam ^ (1 - δ - (1 + δ) / (1 + α)) := by rw [hpow]
        _ ≤ C_h * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hCh_pos.le
            have h1 := rpow_neg_le_one_of_one_le hlam1
              (show 0 ≤ -(1 - δ - (1 + δ) / (1 + α)) by linarith)
            simpa only [neg_neg] using h1
        _ = C_h := mul_one _
    · intro lam ξ hlam hξ0 hξ_le
      have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hlam)
      have hlam_pos : 0 < lam := by linarith
      set Emax : ℝ := max (-(1 + δ) / (1 + α) * (1 - β)) (-(1 - α * δ) / (1 + α) - δ * (1 - β))
      have hEmax_le : Emax ≤ -δ * (1 - β) := by
        dsimp only [Emax]
        rw [max_le_iff]
        constructor
        · have hfrac : δ ≤ (1 + δ) / (1 + α) := by
            rw [le_div_iff₀ (by linarith)]
            linarith [show δ * (1 + α) = δ + α * δ by ring]
          have hmul_le : δ * (1 - β) ≤ (1 + δ) / (1 + α) * (1 - β) :=
            mul_le_mul_of_nonneg_right hfrac h1β.le
          linarith [show -(1 + δ) / (1 + α) * (1 - β) = -((1 + δ) / (1 + α) * (1 - β)) by ring]
        · have hneg : -(1 - α * δ) / (1 + α) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          linarith
      have hsqrt : Real.sqrt (∫ s in (0 : ℝ)..ξ,
          s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) ≤
          Real.sqrt C_mh * lam ^ (-(1 - β) / 2 * δ) := by
        calc Real.sqrt (∫ s in (0 : ℝ)..ξ,
                s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)))
            ≤ Real.sqrt (C_mh * lam ^ Emax) := Real.sqrt_le_sqrt (hCmh hlam1 hξ0 hξ_le)
          _ ≤ Real.sqrt (C_mh * lam ^ (-δ * (1 - β))) := by
              refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hCmh_pos.le)
              exact Real.rpow_le_rpow_of_exponent_le hlam1 hEmax_le
          _ = Real.sqrt C_mh * Real.sqrt (lam ^ (-δ * (1 - β))) := Real.sqrt_mul hCmh_pos.le _
          _ = Real.sqrt C_mh * lam ^ (-(1 - β) / 2 * δ) := by
              simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_pos.le]; ring_nf
      calc ξ * lam * Real.sqrt (∫ s in (0 : ℝ)..ξ,
              s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)))
          ≤ lam ^ (-δ) * lam * (Real.sqrt C_mh * lam ^ (-(1 - β) / 2 * δ)) := by gcongr
        _ = Real.sqrt C_mh * lam ^ (1 - (3 - β) / 2 * δ) := by
            have hpow : lam ^ (-δ) * lam * lam ^ (-(1 - β) / 2 * δ) =
                lam ^ (1 - (3 - β) / 2 * δ) := by
              calc lam ^ (-δ) * lam * lam ^ (-(1 - β) / 2 * δ)
                  = lam ^ (1 : ℝ) * lam ^ (-δ) * lam ^ (-(1 - β) / 2 * δ) := by
                      rw [Real.rpow_one]; ring
                _ = lam ^ ((1 : ℝ) + -δ + -(1 - β) / 2 * δ) := by
                      rw [Real.rpow_add hlam_pos, Real.rpow_add hlam_pos]
                _ = lam ^ (1 - (3 - β) / 2 * δ) := by ring_nf
            calc lam ^ (-δ) * lam * (Real.sqrt C_mh * lam ^ (-(1 - β) / 2 * δ))
                = Real.sqrt C_mh * (lam ^ (-δ) * lam * lam ^ (-(1 - β) / 2 * δ)) := by ring
              _ = Real.sqrt C_mh * lam ^ (1 - (3 - β) / 2 * δ) := by rw [hpow]
    · intro lam ξ hlam hξ0 hξ_le
      have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hlam)
      have hlam_pos : 0 < lam := by linarith
      have hexp_le : -(2 + δ) / (2 * (1 + 2 * α)) - δ - γ ≤ 0 := by
        have hp_lt := hp
        rw [pMain_of_mul_lt_one hαδ, max_le_iff, max_le_iff, max_le_iff] at hp_lt
        exact hp_lt.2.2.1
      have hsqrt : Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) ≤
          Real.sqrt C_inv * lam ^ (-(2 + δ) / (2 * (1 + 2 * α))) := by
        calc Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹)
            ≤ Real.sqrt (C_inv * lam ^ (-(2 + δ) / (1 + 2 * α))) :=
              Real.sqrt_le_sqrt (hCinv hlam1 hξ0 hξ_le)
          _ = Real.sqrt C_inv * Real.sqrt (lam ^ (-(2 + δ) / (1 + 2 * α))) :=
              Real.sqrt_mul hCinv_pos.le _
          _ = Real.sqrt C_inv * lam ^ (-(2 + δ) / (2 * (1 + 2 * α))) := by
              simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_pos.le]
              congr 1; field_simp
      calc ξ * Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * lam ^ (-γ)
          ≤ lam ^ (-δ) * (Real.sqrt C_inv * lam ^ (-(2 + δ) / (2 * (1 + 2 * α)))) * lam ^ (-γ) := by
            gcongr
        _ = Real.sqrt C_inv * lam ^ (-(2 + δ) / (2 * (1 + 2 * α)) - δ - γ) := by
            have hpow : lam ^ (-δ) * lam ^ (-(2 + δ) / (2 * (1 + 2 * α))) * lam ^ (-γ) =
                lam ^ (-(2 + δ) / (2 * (1 + 2 * α)) - δ - γ) := by
              rw [← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos]; ring_nf
            calc lam ^ (-δ) * (Real.sqrt C_inv * lam ^ (-(2 + δ) / (2 * (1 + 2 * α)))) * lam ^ (-γ)
                = Real.sqrt C_inv *
                    (lam ^ (-δ) * lam ^ (-(2 + δ) / (2 * (1 + 2 * α))) * lam ^ (-γ)) := by ring
              _ = Real.sqrt C_inv * lam ^ (-(2 + δ) / (2 * (1 + 2 * α)) - δ - γ) := by rw [hpow]
        _ ≤ Real.sqrt C_inv * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            have h1 := rpow_neg_le_one_of_one_le hlam1
              (show 0 ≤ -(-(2 + δ) / (2 * (1 + 2 * α)) - δ - γ) by linarith)
            simpa only [neg_neg] using h1
        _ = Real.sqrt C_inv := mul_one _

private lemma riccatiZZero_uniform_bound
    {a : ℝ → ℝ} {α κ : ℝ} (ha : DampingAssumption a α κ)
    {γ δ β₀ β' β'' β βBar : ℝ}
    (hparam : IsAdmissibleParams α γ δ β₀ β' β'' β βBar)
    {Λ₁ C_H C_h C_mh C_inv : ℝ} (hΛ₁_ge2 : (2 : ℝ) ≤ Λ₁)
    (hCH_pos : 0 < C_H) (hCmh_pos : 0 < C_mh)
    (hCH : ∀ vH : BeamH2Zero,
      IntegrableOn (fun x : ℝ ↦ x ^ β * ‖vH.toFun x‖ ^ 2) (Ioo (0 : ℝ) 1) volume ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖vH.toFun x‖ ^ 2 ≤
        C_H * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2)
    (hK_half : ∀ {lam ξ : ℝ}, Λ₁ ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
      ξ * lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ C_h)
    (hK_mul_half : ∀ {lam ξ : ℝ}, Λ₁ ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
      ξ * lam * Real.sqrt (∫ s in (0 : ℝ)..ξ,
          s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) ≤
        C_mh * lam ^ (1 - (3 - β) / 2 * δ))
    (hK_inv : ∀ {lam ξ : ℝ}, Λ₁ ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
      ξ * Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * lam ^ (-γ) ≤ C_inv)
    {lam : ℝ} (hlam : Λ₁ ≤ lam)
    (U : (beamGenerator a).domain) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    {M M' : ℝ → ℂ}
    {ξ : ℝ} (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ lam ^ (-δ)) :
    let C_v1 := (1 - β) ^ (-(1 / 2 : ℝ)) * Real.sqrt C_H
    let C_z := max (2 + 2 * C_h) (max (C_v1 + C_mh * Real.sqrt C_H) (C_h + C_inv))
    let E := ‖(U : BeamEnergySpace)‖
    let R := lam ^ γ * ‖resolventResidual a lam U‖
    let B_ξ := ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖
    (∀ y ∈ Icc (0 : ℝ) ξ,
      ‖riccatiZZeroPlus a U vH M M' lam ξ y‖ ≤ C_z * (Real.sqrt (E * R) + R + B_ξ) ∧
      ‖riccatiZZeroMinus a U vH M M' lam ξ y‖ ≤ C_z * (Real.sqrt (E * R) + R + B_ξ)) ∧
    ‖∫ s in (0 : ℝ)..ξ, vH.toFun s‖ ≤ C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) ∧
    lam * ‖∫ t in (0 : ℝ)..ξ, ∫ s in t..ξ, vH.toFun s‖ ≤ C_v1 * Real.sqrt (E * R) ∧
    ‖∫ q in (0 : ℝ)..ξ, ((WithLp.ofLp (resolventResidual a lam U)).2 : BeamL2) q‖ ≤
      lam ^ (-δ / 2 - γ) * R ∧
    ‖∫ r in (0 : ℝ)..ξ, ∫ q in r..ξ,
      ((WithLp.ofLp (resolventResidual a lam U)).2 : BeamL2) q‖ ≤ R := by
  dsimp only
  have ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x := ha.2.2.2.1
  have ha_cont : ContinuousOn a (Ico (0 : ℝ) 1) := ha.2.2.2.2.2.2.1
  rcases hparam with ⟨_, hδ, _, hβ_gt, hβ_lt, _, _, _, _, hp, _, _⟩
  have h1β : 0 < 1 - β := by linarith
  have h13βγ : 1 - (3 - β) / 2 * δ - γ / 2 ≤ 0 := by
    by_cases hαδ : 1 ≤ α * δ
    · have hp_ge := hp
      rw [pMain_of_one_le_mul hαδ, max_le_iff, max_le_iff, max_le_iff] at hp_ge
      exact (max_le_iff.mp hp_ge.2.2.2).1
    · push Not at hαδ
      have hp_lt := hp
      rw [pMain_of_mul_lt_one hαδ, max_le_iff, max_le_iff, max_le_iff] at hp_lt
      exact (max_le_iff.mp hp_lt.2.2.2).2
  set C_v1 : ℝ := (1 - β) ^ (-(1 / 2 : ℝ)) * Real.sqrt C_H
  set C_z : ℝ := max (2 + 2 * C_h) (max (C_v1 + C_mh * Real.sqrt C_H) (C_h + C_inv))
  have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans (hΛ₁_ge2.trans hlam)
  have hlam_pos : 0 < lam := by linarith
  have hξ_lt1 : ξ < 1 := by
    have h2_le : (2 : ℝ) ≤ lam := hΛ₁_ge2.trans hlam
    calc ξ ≤ lam ^ (-δ) := hξ_le
      _ ≤ (2 : ℝ) ^ (-δ) := by
          rw [Real.rpow_neg hlam_pos.le, Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_le_rpow (by norm_num) h2_le hδ.le)
      _ < 1 := by
          rw [Real.rpow_neg (by norm_num)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ)
  set F : BeamEnergySpace := resolventResidual a lam U
  set fH : BeamH2Zero := (WithLp.ofLp F).1
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  set E : ℝ := ‖(U : BeamEnergySpace)‖
  set R : ℝ := lam ^ γ * ‖F‖
  set B_ξ : ℝ := ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖
  have hE_eq : E = ‖(U : BeamEnergySpace)‖ := rfl
  have hR_eq : R = lam ^ γ * ‖F‖ := rfl
  have hB_eq : B_ξ = ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖ := rfl
  have hR_nn : 0 ≤ R := hR_eq ▸ mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (norm_nonneg _)
  have hB_nn : 0 ≤ B_ξ := by rw [hB_eq]; positivity
  have hF_norm : ‖F‖ = lam ^ (-γ) * R := by
    rw [hR_eq, Real.rpow_neg hlam_pos.le,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hlam_pos _).ne']
  have hf_norm : ‖(fH.1 : BeamL2)‖ ≤ lam ^ (-γ) * R := by
    rw [← hF_norm]
    exact WithLp.norm_fst_le _ F
  have hg_norm : ‖gL2‖ ≤ lam ^ (-γ) * R := by
    rw [← hF_norm]
    exact WithLp.norm_snd_le _ F
  have hdamp_v : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤ lam ^ (-γ) * (E * R) := by
    have h1 := damping_v_secondDeriv_sq_le ha_nn ha_cont U lam hv
    rw [← resolventResidual_def] at h1
    change ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤ ‖F‖ * E at h1
    rw [hF_norm] at h1
    linarith [show lam ^ (-γ) * R * E = lam ^ (-γ) * (E * R) by ring]
  obtain ⟨hv_beta_int, hv_beta_le⟩ := hCH vH
  have hhardy_v : Real.sqrt (∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖vH.toFun x‖ ^ 2) ≤
      Real.sqrt C_H * lam ^ (-γ / 2) * Real.sqrt (E * R) := by
    have h1 : ∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖vH.toFun x‖ ^ 2 ≤ C_H * (lam ^ (-γ) * (E * R)) :=
      hv_beta_le.trans (mul_le_mul_of_nonneg_left hdamp_v hCH_pos.le)
    calc Real.sqrt (∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖vH.toFun x‖ ^ 2)
        ≤ Real.sqrt (C_H * (lam ^ (-γ) * (E * R))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt C_H * Real.sqrt (lam ^ (-γ) * (E * R)) := Real.sqrt_mul hCH_pos.le _
      _ = Real.sqrt C_H * (Real.sqrt (lam ^ (-γ)) * Real.sqrt (E * R)) := by
          rw [Real.sqrt_mul (Real.rpow_nonneg hlam_pos.le _)]
      _ = Real.sqrt C_H * lam ^ (-γ / 2) * Real.sqrt (E * R) := by
          simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_pos.le]; ring_nf
  have h_v_int1 : ∀ t ∈ Icc (0 : ℝ) ξ,
      ‖∫ s in t..ξ, vH.toFun s‖ ≤ C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) := by
    intro t ht
    have hv_int_t : IntervalIntegrable vH.toFun volume t ξ :=
      (vH.continuousOn_toFun.mono
        (Icc_subset_Icc (by linarith [ht.1]) hξ_lt1.le)).intervalIntegrable_of_Icc ht.2
    have hcs := integral_sqrt_mul_le_sqrt_mul_sqrt (f := fun s : ℝ ↦ s ^ (-β))
      (g := fun s : ℝ ↦ s ^ β * ‖vH.toFun s‖ ^ 2) ht.1 ht.2 hξ_lt1.le
      (fun s hs ↦ Real.rpow_nonneg hs.1.le _)
      (fun s hs ↦ mul_nonneg (Real.rpow_nonneg hs.1.le _) (sq_nonneg _))
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β))
      hv_beta_int (intervalIntegrable_congr_Ioo ht.2 hv_int_t.norm fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_le_of_lt ht.1 hs.1
        have h1 : s ^ (-β) * (s ^ β * ‖vH.toFun s‖ ^ 2) = ‖vH.toFun s‖ ^ 2 := by
          calc s ^ (-β) * (s ^ β * ‖vH.toFun s‖ ^ 2)
              = (s ^ (-β) * s ^ β) * ‖vH.toFun s‖ ^ 2 := by ring
            _ = s ^ (-β + β) * ‖vH.toFun s‖ ^ 2 := by rw [← Real.rpow_add hs_pos]
            _ = ‖vH.toFun s‖ ^ 2 := by simp
        rw [h1, Real.sqrt_sq (norm_nonneg _)])
    have hA_le : Real.sqrt (∫ s in (0 : ℝ)..ξ, s ^ (-β)) ≤
        (1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 - β) / 2 * δ) := by
      have h1 : ∫ s in (0 : ℝ)..ξ, s ^ (-β) ≤ (1 - β)⁻¹ * lam ^ (-δ * (1 - β)) := by
        rw [integral_rpow (Or.inl (by linarith : -1 < -β)),
          Real.zero_rpow (by linarith : -β + 1 ≠ 0), sub_zero,
          show -β + 1 = 1 - β by ring, div_eq_mul_inv, mul_comm]
        calc (1 - β)⁻¹ * ξ ^ (1 - β) ≤ (1 - β)⁻¹ * (lam ^ (-δ)) ^ (1 - β) := by gcongr
          _ = (1 - β)⁻¹ * lam ^ (-δ * (1 - β)) := by rw [← Real.rpow_mul hlam_pos.le]
      calc Real.sqrt (∫ s in (0 : ℝ)..ξ, s ^ (-β))
          ≤ Real.sqrt ((1 - β)⁻¹ * lam ^ (-δ * (1 - β))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt ((1 - β)⁻¹) * Real.sqrt (lam ^ (-δ * (1 - β))) :=
            Real.sqrt_mul (by positivity) _
        _ = (1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 - β) / 2 * δ) := by
            simp only [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul h1β.le,
              ← Real.rpow_mul hlam_pos.le]
            ring_nf
    have hnorm_congr : ∫ s in t..ξ, ‖vH.toFun s‖ =
        ∫ s in t..ξ, Real.sqrt (s ^ (-β) * (s ^ β * ‖vH.toFun s‖ ^ 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.2]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_pos : 0 < s := lt_of_le_of_lt ht.1 hs.1
      have h1 : s ^ (-β) * (s ^ β * ‖vH.toFun s‖ ^ 2) = ‖vH.toFun s‖ ^ 2 := by
        calc s ^ (-β) * (s ^ β * ‖vH.toFun s‖ ^ 2)
            = (s ^ (-β) * s ^ β) * ‖vH.toFun s‖ ^ 2 := by ring
          _ = s ^ (-β + β) * ‖vH.toFun s‖ ^ 2 := by rw [← Real.rpow_add hs_pos]
          _ = ‖vH.toFun s‖ ^ 2 := by simp
      rw [h1, Real.sqrt_sq (norm_nonneg _)]
    calc ‖∫ s in t..ξ, vH.toFun s‖
        ≤ ∫ s in t..ξ, ‖vH.toFun s‖ := intervalIntegral.norm_integral_le_integral_norm ht.2
      _ = ∫ s in t..ξ, Real.sqrt (s ^ (-β) * (s ^ β * ‖vH.toFun s‖ ^ 2)) := hnorm_congr
      _ ≤ Real.sqrt (∫ s in (0 : ℝ)..ξ, s ^ (-β)) *
            Real.sqrt (∫ s in Ioo (0 : ℝ) 1, s ^ β * ‖vH.toFun s‖ ^ 2) := hcs
      _ ≤ ((1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 - β) / 2 * δ)) *
            (Real.sqrt C_H * lam ^ (-γ / 2) * Real.sqrt (E * R)) :=
          mul_le_mul hA_le hhardy_v (Real.sqrt_nonneg _) (by positivity)
      _ = C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) := by
          have hpow : lam ^ (-(1 - β) / 2 * δ) * lam ^ (-γ / 2) =
              lam ^ (-(1 - β) / 2 * δ - γ / 2) := by
            rw [← Real.rpow_add hlam_pos]; ring_nf
          calc ((1 - β) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 - β) / 2 * δ)) *
                (Real.sqrt C_H * lam ^ (-γ / 2) * Real.sqrt (E * R))
              = C_v1 * (lam ^ (-(1 - β) / 2 * δ) * lam ^ (-γ / 2)) * Real.sqrt (E * R) := by
                  dsimp only [C_v1]; ring
            _ = C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) := by rw [hpow]
  have h_v_int2 : ∀ y ∈ Icc (0 : ℝ) ξ,
      lam * ‖∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s‖ ≤ C_v1 * Real.sqrt (E * R) := by
    intro y hy
    have hI1_cont : ContinuousOn (fun t ↦ ∫ s in t..ξ, vH.toFun s) (Icc (0 : ℝ) ξ) :=
      (continuousOn_iterated_tail_integral (by norm_num) hξ_lt1.le hξ_pos.le
        vH.continuousOn_toFun).1
    have hI2_le : ‖∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s‖ ≤
        ξ * (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R)) := by
      calc ‖∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s‖
          ≤ ∫ t in y..ξ, ‖∫ s in t..ξ, vH.toFun s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hy.2
        _ ≤ ∫ _ in y..ξ, (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R)) :=
            intervalIntegral.integral_mono_on hy.2
              ((hI1_cont.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2).norm
              intervalIntegrable_const fun t ht ↦ h_v_int1 t (Icc_subset_Icc_left hy.1 ht)
        _ = (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R)) * (ξ - y) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R)) * ξ :=
            mul_le_mul_of_nonneg_left (by linarith [hy.1]) (by positivity)
        _ = ξ * (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R)) := by ring
    calc lam * ‖∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s‖
        ≤ lam * (ξ * (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R))) :=
          mul_le_mul_of_nonneg_left hI2_le hlam_pos.le
      _ ≤ lam * (lam ^ (-δ) * (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R))) := by
          gcongr
      _ = C_v1 * lam ^ (1 - (3 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) := by
          have hpow : lam * lam ^ (-δ) * lam ^ (-(1 - β) / 2 * δ - γ / 2) =
              lam ^ (1 - (3 - β) / 2 * δ - γ / 2) := by
            calc lam * lam ^ (-δ) * lam ^ (-(1 - β) / 2 * δ - γ / 2)
                = lam ^ (1 : ℝ) * lam ^ (-δ) * lam ^ (-(1 - β) / 2 * δ - γ / 2) := by
                    rw [Real.rpow_one]
              _ = lam ^ ((1 : ℝ) + -δ + (-(1 - β) / 2 * δ - γ / 2)) := by
                    rw [Real.rpow_add hlam_pos, Real.rpow_add hlam_pos]
              _ = lam ^ (1 - (3 - β) / 2 * δ - γ / 2) := by ring_nf
          calc lam * (lam ^ (-δ) * (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R)))
              = C_v1 * (lam * lam ^ (-δ) * lam ^ (-(1 - β) / 2 * δ - γ / 2)) *
                  Real.sqrt (E * R) := by ring
            _ = C_v1 * lam ^ (1 - (3 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) := by rw [hpow]
      _ ≤ C_v1 * 1 * Real.sqrt (E * R) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Real.sqrt_nonneg _)
          have h1 := rpow_neg_le_one_of_one_le hlam1
            (show 0 ≤ -(1 - (3 - β) / 2 * δ - γ / 2) by linarith)
          simpa only [neg_neg] using h1
      _ = C_v1 * Real.sqrt (E * R) := by ring
  have h_g_int1 : ∀ r ∈ Icc (0 : ℝ) ξ,
      ‖∫ q in r..ξ, gL2 q‖ ≤ lam ^ (-δ / 2 - γ) * R := by
    intro r hr
    have hg_sq_beam : IntegrableOn (fun q ↦ ‖gL2 q‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp gL2).aestronglyMeasurable).mp (Lp.memLp gL2)
    have hg_sq_int : IntegrableOn (fun q ↦ ‖gL2 q‖ ^ 2) (Ioo (0 : ℝ) 1) volume :=
      hg_sq_beam.mono_set (Ioo_subset_Ioo_left (by norm_num))
    have hg_sq_le : ∫ q in Ioo (0 : ℝ) 1, ‖gL2 q‖ ^ 2 ≤ (lam ^ (-γ) * R) ^ 2 := by
      calc ∫ q in Ioo (0 : ℝ) 1, ‖gL2 q‖ ^ 2
          ≤ ∫ q in Ioo (-1 : ℝ) 1, ‖gL2 q‖ ^ 2 :=
            setIntegral_mono_set hg_sq_beam (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Ioo_subset_Ioo_left (by norm_num)).eventuallySubset
        _ = ‖gL2‖ ^ 2 := (beamL2_norm_sq gL2).symm
        _ ≤ (lam ^ (-γ) * R) ^ 2 := by nlinarith [norm_nonneg gL2, hg_norm]
    have hg_int_r := intervalIntegrable_beamL2_sub gL2 (by linarith [hr.1]) hr.2 hξ_lt1.le
    have hcs := integral_sqrt_mul_le_sqrt_mul_sqrt (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun q : ℝ ↦ ‖gL2 q‖ ^ 2) hr.1 hr.2 hξ_lt1.le
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ sq_nonneg _) intervalIntegrable_const hg_sq_int
      (intervalIntegrable_congr_Ioo hr.2 hg_int_r.norm fun q _ ↦ by
        rw [one_mul, Real.sqrt_sq (norm_nonneg _)])
    have hnorm_congr : ∫ q in r..ξ, ‖gL2 q‖ = ∫ q in r..ξ, Real.sqrt (1 * ‖gL2 q‖ ^ 2) :=
      intervalIntegral.integral_congr fun q _ ↦ by rw [one_mul, Real.sqrt_sq (norm_nonneg _)]
    have hA_le : Real.sqrt (∫ _ in (0 : ℝ)..ξ, (1 : ℝ)) ≤ lam ^ (-δ / 2) := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      calc Real.sqrt ξ ≤ Real.sqrt (lam ^ (-δ)) := Real.sqrt_le_sqrt hξ_le
        _ = lam ^ (-δ / 2) := by
            simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_pos.le]; ring_nf
    have hB_le : Real.sqrt (∫ q in Ioo (0 : ℝ) 1, ‖gL2 q‖ ^ 2) ≤ lam ^ (-γ) * R := by
      calc Real.sqrt (∫ q in Ioo (0 : ℝ) 1, ‖gL2 q‖ ^ 2)
          ≤ Real.sqrt ((lam ^ (-γ) * R) ^ 2) := Real.sqrt_le_sqrt hg_sq_le
        _ = lam ^ (-γ) * R := Real.sqrt_sq (by positivity)
    calc ‖∫ q in r..ξ, gL2 q‖
        ≤ ∫ q in r..ξ, ‖gL2 q‖ := intervalIntegral.norm_integral_le_integral_norm hr.2
      _ = ∫ q in r..ξ, Real.sqrt (1 * ‖gL2 q‖ ^ 2) := hnorm_congr
      _ ≤ Real.sqrt (∫ _ in (0 : ℝ)..ξ, (1 : ℝ)) *
            Real.sqrt (∫ q in Ioo (0 : ℝ) 1, ‖gL2 q‖ ^ 2) := hcs
      _ ≤ lam ^ (-δ / 2) * (lam ^ (-γ) * R) :=
          mul_le_mul hA_le hB_le (Real.sqrt_nonneg _) (by positivity)
      _ = lam ^ (-δ / 2 - γ) * R := by
          rw [← mul_assoc, ← Real.rpow_add hlam_pos]; ring_nf
  have h_g_int2 : ∀ s ∈ Icc (0 : ℝ) ξ,
      ‖∫ r in s..ξ, ∫ q in r..ξ, gL2 q‖ ≤ R := by
    intro s hs
    have hI1_g : ContinuousOn (fun r ↦ ∫ q in r..ξ, gL2 q) (Icc (0 : ℝ) ξ) :=
      continuousOn_tail_integral hξ_pos.le
        (intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ_pos.le hξ_lt1.le)
    calc ‖∫ r in s..ξ, ∫ q in r..ξ, gL2 q‖
        ≤ ∫ r in s..ξ, ‖∫ q in r..ξ, gL2 q‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.2
      _ ≤ ∫ _ in s..ξ, (lam ^ (-δ / 2 - γ) * R) :=
          intervalIntegral.integral_mono_on hs.2
            ((hI1_g.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2).norm
            intervalIntegrable_const fun r hr ↦ h_g_int1 r (Icc_subset_Icc_left hs.1 hr)
      _ = (lam ^ (-δ / 2 - γ) * R) * (ξ - s) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ (lam ^ (-δ / 2 - γ) * R) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hs.1, hξ_lt1]) (by positivity)
      _ = lam ^ (-δ / 2 - γ) * R := mul_one _
      _ ≤ 1 * R := by
          refine mul_le_mul_of_nonneg_right ?_ hR_nn
          have h1 := rpow_neg_le_one_of_one_le hlam1 (show 0 ≤ -(-δ / 2 - γ) by linarith)
          simpa only [neg_neg] using h1
      _ = R := one_mul _
  have hden_cont : ContinuousOn (fun s ↦ (riccatiDenom a lam s)⁻¹) (Icc (0 : ℝ) ξ) :=
    ContinuousOn.inv₀
      ((continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ha_cont))).mono (Icc_subset_Ico_right hξ_lt1))
      fun s _ ↦ riccatiDenom_ne_zero a lam s
  have hKilam_cont :
      ContinuousOn (fun s ↦ ((lam : ℂ) * I) / riccatiDenom a lam s) (Icc (0 : ℝ) ξ) :=
    continuousOn_const.mul hden_cont
  have hz₀_bound : ∀ y ∈ Icc (0 : ℝ) ξ,
      ‖riccatiZZeroPlus a U vH M M' lam ξ y‖ ≤ C_z * (Real.sqrt (E * R) + R + B_ξ) ∧
      ‖riccatiZZeroMinus a U vH M M' lam ξ y‖ ≤ C_z * (Real.sqrt (E * R) + R + B_ξ) := by
    intro y hy
    have hb1 : ‖vH.toFun ξ + vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)‖ ≤ 2 * B_ξ := by
      calc ‖vH.toFun ξ + vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)‖
          ≤ ‖vH.toFun ξ‖ + ‖vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ * |y - ξ| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ * 1 := by
            gcongr
            rw [abs_of_nonpos (by linarith [hy.2])]
            linarith [hy.1, hξ_lt1]
        _ ≤ 2 * B_ξ := by rw [hB_eq]; linarith [norm_nonneg (M ξ), norm_nonneg (M' ξ)]
    have hb2 : ‖riccatiWeight a lam y * (∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s)‖ ≤
        C_v1 * Real.sqrt (E * R) := by
      rw [norm_mul, norm_riccatiWeight a hlam_pos.le y, mul_assoc]
      calc lam * ((1 + lam ^ 2 * a y ^ 2) ^ (-(1 / 4 : ℝ)) *
              ‖∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s‖)
          ≤ lam * (1 * ‖∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) lam (a y)) (norm_nonneg _))
              hlam_pos.le
        _ = lam * ‖∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s‖ := by rw [one_mul]
        _ ≤ C_v1 * Real.sqrt (E * R) := h_v_int2 y hy
    have hb3 : ‖∫ t in y..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s‖ ≤
        C_mh * Real.sqrt C_H * Real.sqrt (E * R) := by
      calc ‖∫ t in y..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s‖
          ≤ ξ * lam * Real.sqrt (∫ s in (0 : ℝ)..ξ,
              s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (∫ s in Ioo (0 : ℝ) 1, s ^ β * ‖vH.toFun s‖ ^ 2) :=
              riccatiWeight_double_integral_le ha_cont hβ_lt hlam_pos hy hξ_lt1 vH hv_beta_int
        _ ≤ (C_mh * lam ^ (1 - (3 - β) / 2 * δ)) *
              (Real.sqrt C_H * lam ^ (-γ / 2) * Real.sqrt (E * R)) :=
            mul_le_mul (hK_mul_half hlam hξ_pos hξ_le) hhardy_v (Real.sqrt_nonneg _) (by positivity)
        _ = C_mh * Real.sqrt C_H * (lam ^ (1 - (3 - β) / 2 * δ) * lam ^ (-γ / 2)) *
              Real.sqrt (E * R) := by ring
        _ = C_mh * Real.sqrt C_H * lam ^ (1 - (3 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) := by
            rw [← Real.rpow_add hlam_pos]; ring_nf
        _ ≤ C_mh * Real.sqrt C_H * 1 * Real.sqrt (E * R) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (Real.sqrt_nonneg _)
            have h1 := rpow_neg_le_one_of_one_le hlam1
              (show 0 ≤ -(1 - (3 - β) / 2 * δ - γ / 2) by linarith)
            simpa only [neg_neg] using h1
        _ = C_mh * Real.sqrt C_H * Real.sqrt (E * R) := by ring
    have hKilam_double : ∀ (φ : ℝ → ℂ) (Mφ : ℝ), ContinuousOn φ (Icc (0 : ℝ) ξ) →
        (∀ s ∈ Icc (0 : ℝ) ξ, ‖φ s‖ ≤ Mφ) → 0 ≤ Mφ →
        ‖∫ t in y..ξ, ∫ s in t..ξ, (((lam : ℂ) * I) / riccatiDenom a lam s) * φ s‖ ≤
          C_h * Mφ := by
      intro φ Mφ hφ_cont hφ_le hMφ_nn
      have hI1_φ : ContinuousOn
          (fun t ↦ ∫ s in t..ξ, (((lam : ℂ) * I) / riccatiDenom a lam s) * φ s) (Icc (0 : ℝ) ξ) :=
        continuousOn_tail_integral hξ_pos.le
          ((hKilam_cont.mul hφ_cont).intervalIntegrable_of_Icc hξ_pos.le)
      have h_in : ∀ t ∈ Icc y ξ,
          ‖∫ s in t..ξ, (((lam : ℂ) * I) / riccatiDenom a lam s) * φ s‖ ≤
            (lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) * Mφ := by
        intro t ht
        have ht0 : 0 ≤ t := hy.1.trans ht.1
        have h_half_int : IntervalIntegrable
            (fun s ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) volume 0 ξ :=
          intervalIntegrable_rpow_one_add_lam_sq_of_le_one ha_cont (by norm_num) lam le_rfl
            hξ_pos.le hξ_lt1.le
        calc ‖∫ s in t..ξ, (((lam : ℂ) * I) / riccatiDenom a lam s) * φ s‖
            ≤ ∫ s in t..ξ, ‖(((lam : ℂ) * I) / riccatiDenom a lam s) * φ s‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.2
          _ ≤ ∫ s in t..ξ,
                (lam * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) * Mφ := by
              refine intervalIntegral.integral_mono_on ht.2
                (((hKilam_cont.mul hφ_cont).mono
                  (Icc_subset_Icc_left ht0)).intervalIntegrable_of_Icc ht.2).norm
                (((h_half_int.mono_set (by
                  rw [uIcc_of_le ht.2, uIcc_of_le hξ_pos.le]
                  exact Icc_subset_Icc_left ht0)).const_mul lam).mul_const Mφ) fun s hs ↦ ?_
              rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
                Complex.norm_I, mul_one, norm_riccatiDenom, div_eq_mul_inv,
                ← Real.rpow_neg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hφ_le s ⟨ht0.trans hs.1, hs.2⟩) (by positivity)
          _ ≤ ∫ s in (0 : ℝ)..ξ,
                (lam * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) * Mφ :=
              intervalIntegral.integral_mono_interval ht0 ht.2 le_rfl
                (Eventually.of_forall fun _ ↦ by positivity)
                ((h_half_int.const_mul lam).mul_const Mφ)
          _ = (lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) * Mφ := by
              rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      calc ‖∫ t in y..ξ, ∫ s in t..ξ, (((lam : ℂ) * I) / riccatiDenom a lam s) * φ s‖
          ≤ ∫ t in y..ξ, ‖∫ s in t..ξ, (((lam : ℂ) * I) / riccatiDenom a lam s) * φ s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hy.2
        _ ≤ ∫ _ in y..ξ,
              ((lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) * Mφ) :=
            intervalIntegral.integral_mono_on hy.2
              ((hI1_φ.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2).norm
              intervalIntegrable_const h_in
        _ = ((lam * ∫ s in (0 : ℝ)..ξ,
              (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) * Mφ) * (ξ - y) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ((lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) * Mφ) * ξ := by
            have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) :=
              intervalIntegral.integral_nonneg hξ_pos.le fun _ _ ↦ by positivity
            exact mul_le_mul_of_nonneg_left (by linarith [hy.1]) (by positivity)
        _ = (ξ * lam * ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))) * Mφ := by ring
        _ ≤ C_h * Mφ := mul_le_mul_of_nonneg_right (hK_half hlam hξ_pos hξ_le) hMφ_nn
    have hb4 : ‖M ξ * (∫ t in y..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s)‖ ≤
        C_h * B_ξ := by
      have h1 := hKilam_double (fun _ ↦ 1) 1 continuousOn_const (fun _ _ ↦ by simp) zero_le_one
      simp only [mul_one] at h1
      have hMξ_le : ‖M ξ‖ ≤ B_ξ := by
        rw [hB_eq]
        linarith [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ), norm_nonneg (M' ξ)]
      rw [norm_mul]
      calc ‖M ξ‖ * ‖∫ t in y..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s‖
          ≤ B_ξ * ‖∫ t in y..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s‖ :=
            mul_le_mul_of_nonneg_right hMξ_le (norm_nonneg _)
        _ ≤ B_ξ * C_h := mul_le_mul_of_nonneg_left h1 hB_nn
        _ = C_h * B_ξ := mul_comm _ _
    have hb5 : ‖M' ξ * (∫ t in y..ξ, ∫ s in t..ξ,
        (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ))‖ ≤ C_h * B_ξ := by
      have h1 := hKilam_double (fun s ↦ ((ξ - s : ℝ) : ℂ)) 1
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub continuousOn_id))
        (fun s hs ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [hs.1, hξ_lt1]) zero_le_one
      simp only [mul_one] at h1
      have hM'ξ_le : ‖M' ξ‖ ≤ B_ξ := by
        rw [hB_eq]
        linarith [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ), norm_nonneg (M ξ)]
      rw [norm_mul]
      calc ‖M' ξ‖ * ‖∫ t in y..ξ, ∫ s in t..ξ,
              (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ)‖
          ≤ B_ξ * ‖∫ t in y..ξ, ∫ s in t..ξ,
              (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hM'ξ_le (norm_nonneg _)
        _ ≤ B_ξ * C_h := mul_le_mul_of_nonneg_left h1 hB_nn
        _ = C_h * B_ξ := mul_comm _ _
    have hb6 : ‖∫ t in y..ξ, ∫ s in t..ξ,
        (((lam : ℂ) * I) / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)‖ ≤
        C_h * R := by
      have hI2_g_cont : ContinuousOn (fun s ↦ ∫ r in s..ξ, ∫ q in r..ξ, gL2 q) (Icc (0 : ℝ) ξ) := by
        have hI1 := continuousOn_tail_integral hξ_pos.le
          (intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ_pos.le hξ_lt1.le)
        exact continuousOn_tail_integral hξ_pos.le (hI1.intervalIntegrable_of_Icc hξ_pos.le)
      exact hKilam_double _ R hI2_g_cont h_g_int2 hR_nn
    have hb7 : ‖∫ t in y..ξ, ∫ s in t..ξ,
        (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s‖ ≤ C_inv * R := by
      calc ‖∫ t in y..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s‖
          ≤ ξ * Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * (lam ^ (-γ) * R) :=
            riccatiInvDenom_beamL2_double_integral_le ha_cont hlam_pos hy hξ_lt1 fH.1
              (by positivity) hf_norm
        _ = (ξ * Real.sqrt (∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹) * lam ^ (-γ)) * R := by
            ring
        _ ≤ C_inv * R := mul_le_mul_of_nonneg_right (hK_inv hlam hξ_pos hξ_le) hR_nn
    have hsum_le : 2 * B_ξ + C_v1 * Real.sqrt (E * R) +
        C_mh * Real.sqrt C_H * Real.sqrt (E * R) + C_h * B_ξ + C_h * B_ξ + C_h * R + C_inv * R ≤
        C_z * (Real.sqrt (E * R) + R + B_ξ) := by
      have h1 : 2 + 2 * C_h ≤ C_z := le_max_left _ _
      have h2 : C_v1 + C_mh * Real.sqrt C_H ≤ C_z := (le_max_left _ _).trans (le_max_right _ _)
      have h3 : C_h + C_inv ≤ C_z := (le_max_right _ _).trans (le_max_right _ _)
      calc 2 * B_ξ + C_v1 * Real.sqrt (E * R) +
            C_mh * Real.sqrt C_H * Real.sqrt (E * R) + C_h * B_ξ + C_h * B_ξ + C_h * R + C_inv * R
          = (C_v1 + C_mh * Real.sqrt C_H) * Real.sqrt (E * R) + (C_h + C_inv) * R +
              (2 + 2 * C_h) * B_ξ := by ring
        _ ≤ C_z * Real.sqrt (E * R) + C_z * R + C_z * B_ξ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_right h3 hR_nn))
              (mul_le_mul_of_nonneg_right h1 hB_nn)
        _ = C_z * (Real.sqrt (E * R) + R + B_ξ) := by ring
    set z1 : ℂ := vH.toFun ξ + vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)
    set z2 : ℂ := riccatiWeight a lam y * (∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s)
    set z3 : ℂ := ∫ t in y..ξ, ∫ s in t..ξ, riccatiWeight a lam s * vH.toFun s
    set z4 : ℂ := M ξ * (∫ t in y..ξ, ∫ s in t..ξ, ((lam : ℂ) * I) / riccatiDenom a lam s)
    set z5 : ℂ := M' ξ * (∫ t in y..ξ, ∫ s in t..ξ,
      (((lam : ℂ) * I) / riccatiDenom a lam s) * ((ξ - s : ℝ) : ℂ))
    set z6 : ℂ := ∫ t in y..ξ, ∫ s in t..ξ,
      (((lam : ℂ) * I) / riccatiDenom a lam s) * (∫ r in s..ξ, ∫ q in r..ξ, gL2 q)
    set z7 : ℂ := ∫ t in y..ξ, ∫ s in t..ξ, (1 / riccatiDenom a lam s) * (fH.1 : BeamL2) s
    constructor
    · rw [riccatiZZeroPlus_apply]
      change ‖z1 + z2 + z3 + z4 - z5 + z6 - z7‖ ≤ C_z * (Real.sqrt (E * R) + R + B_ξ)
      have htri : ‖z1 + z2 + z3 + z4 - z5 + z6 - z7‖ ≤
          ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ + ‖z7‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl))
          le_rfl)) le_rfl)
      linarith [htri, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hsum_le]
    · rw [riccatiZZeroMinus_apply]
      set z1_neg : ℂ := -vH.toFun ξ - vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)
      change ‖z1_neg + z2 + z3 - z4 + z5 - z6 + z7‖ ≤ C_z * (Real.sqrt (E * R) + R + B_ξ)
      have hb1_neg : ‖z1_neg‖ ≤ 2 * B_ξ := by
        have heq : z1_neg = -z1 := by dsimp only [z1_neg, z1]; ring
        rw [heq, norm_neg]; exact hb1
      have htri : ‖z1_neg + z2 + z3 - z4 + z5 - z6 + z7‖ ≤
          ‖z1_neg‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ + ‖z7‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl))
          le_rfl)) le_rfl)
      linarith [htri, hb1_neg, hb2, hb3, hb4, hb5, hb6, hb7, hsum_le]
  exact ⟨hz₀_bound, h_v_int1 0 (left_mem_Icc.mpr hξ_pos.le),
    h_v_int2 0 (left_mem_Icc.mpr hξ_pos.le),
    h_g_int1 0 (left_mem_Icc.mpr hξ_pos.le),
    h_g_int2 0 (left_mem_Icc.mpr hξ_pos.le)⟩

/-- **Interface boundary estimate at `x = 0`**: under `DampingAssumption a α κ`, an upper bound
`M_a` on `[0, 1)`, admissible parameters `IsAdmissibleParams α γ δ β₀ β' β'' β βBar` with
`1 ≤ α * δ ∨ (1 + α) / (4 + α) < δ`, there exist `Λ₀ ≥ 1` and `C > 0` such that for all `lam ≥ Λ₀`,
every `U ∈ 𝒟(𝒜)` with velocity `vH ∈ H₀²(-1, 1; ℂ)` and bending moment pair `(M, M')`, and
every `ξ ∈ [lam ^ (-δ) / 2, lam ^ (-δ)]`, `‖vH.toFun 0‖`, `‖M' 0‖`, and `‖M 0‖` are bounded by
`C * (Real.sqrt (E * R) + R + B_ξ)`. -/
theorem exists_lam_lower_bound_interface_zero_le
    {a : ℝ → ℝ} {α κ : ℝ} (ha : DampingAssumption a α κ)
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    {γ δ β₀ β' β'' β βBar : ℝ}
    (hparam : IsAdmissibleParams α γ δ β₀ β' β'' β βBar)
    (hδ_wkb : 1 ≤ α * δ ∨ (1 + α) / (4 + α) < δ) :
    ∃ Λ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ),
      ∀ {lam : ℝ}, Λ₀ ≤ lam →
      ∀ (U : (beamGenerator a).domain) {vH : BeamH2Zero},
        (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
          ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ) →
      ∀ {M M' : ℝ → ℂ}, IsBeamH2Pair M M' →
        (M =ᵐ[beamMeasure] fun x ↦
          (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
            (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) →
      ∀ {ξ : ℝ}, ξ ∈ Icc (lam ^ (-δ) / 2) (lam ^ (-δ)) →
        let E := ‖(U : BeamEnergySpace)‖
        let R := lam ^ γ * ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖
        let B_ξ := ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖
        ‖vH.toFun 0‖ ≤ C * (Real.sqrt (E * R) + R + B_ξ) ∧
        ‖M' 0‖ ≤ C * (Real.sqrt (E * R) + R + B_ξ) ∧
        ‖M 0‖ ≤ C * (Real.sqrt (E * R) + R + B_ξ) := by
  have ha_cont : ContinuousOn a (Ico (0 : ℝ) 1) := ha.2.2.2.2.2.2.1
  obtain ⟨Λ₁, hΛ₁_ge2, C_H, hCH_pos, C_h, _, C_mh, hCmh_pos, C_inv, _,
      hCH, hK_contr, hK_half, hK_mul_half, hK_inv⟩ :=
    exists_interface_kernel_constants ha ha_bdd hparam hδ_wkb
  have hparam' := hparam
  rcases hparam' with ⟨hγ_pos, hδ, _, hβ_gt, hβ_lt, _, _, _, _, _, _, hβγ⟩
  have h1β : 0 < 1 - β := by linarith only [hβ_lt]
  set C_v1 : ℝ := (1 - β) ^ (-(1 / 2 : ℝ)) * Real.sqrt C_H
  set C_z : ℝ := max (2 + 2 * C_h) (max (C_v1 + C_mh * Real.sqrt C_H) (C_h + C_inv))
  set C_all : ℝ := max (2 * C_z) (2 + C_v1)
  refine ⟨Λ₁, (by norm_num : (1 : ℝ) ≤ 2).trans hΛ₁_ge2, C_all, by positivity,
    fun {lam} hlam U {vH} hv {M M'} hp_M hM_ae {ξ} hξ ↦ ?_⟩
  dsimp only
  have hlam1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 2).trans (hΛ₁_ge2.trans hlam)
  have hlam_pos : 0 < lam := by linarith only [hlam1]
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (half_pos (Real.rpow_pos_of_pos hlam_pos _)) hξ.1
  have hξ_le : ξ ≤ lam ^ (-δ) := hξ.2
  have hξ_lt1 : ξ < 1 := by
    have h2_le : (2 : ℝ) ≤ lam := hΛ₁_ge2.trans hlam
    calc ξ ≤ lam ^ (-δ) := hξ_le
      _ ≤ (2 : ℝ) ^ (-δ) := by
          rw [Real.rpow_neg hlam_pos.le, Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_le_rpow (by norm_num) h2_le hδ.le)
      _ < 1 := by
          rw [Real.rpow_neg (by norm_num)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ)
  obtain ⟨hz₀_bound, hv_int1_0, hv_int2_0, hg_int1_0, hg_int2_0⟩ :=
    riccatiZZero_uniform_bound ha hparam hΛ₁_ge2 hCH_pos hCmh_pos hCH
      hK_half hK_mul_half hK_inv hlam U hv hξ_pos hξ_le
  set E : ℝ := ‖(U : BeamEnergySpace)‖
  set R : ℝ := lam ^ γ * ‖resolventResidual a lam U‖
  set B_ξ : ℝ := ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖
  have hB_eq : B_ξ = ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖ := rfl
  have hR_nn : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (norm_nonneg _)
  have hB_nn : 0 ≤ B_ξ := by rw [hB_eq]; positivity
  have hCv1_nn : 0 ≤ C_v1 := by positivity
  have hRHS_nn : 0 ≤ Real.sqrt (E * R) + R + B_ξ := by
    linarith only [Real.sqrt_nonneg (E * R), hR_nn, hB_nn]
  obtain ⟨hz_plus_0, hz_minus_0⟩ := riccatiZ_zero_norm_le ha_cont U hv hp_M hM_ae lam
    hξ_pos hξ_lt1 (hK_contr hlam hξ_pos hξ_le) hz₀_bound
  have hv0_le : ‖vH.toFun 0‖ ≤ C_all * (Real.sqrt (E * R) + R + B_ξ) := by
    have hv_diff : ‖vH.toFun 0‖ ≤ 2 * C_z * (Real.sqrt (E * R) + R + B_ξ) := by
      rw [vH_toFun_eq_half_sub_riccatiZ a vH lam ξ 0, norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have htri := norm_sub_le (riccatiZPlus a vH lam ξ 0) (riccatiZMinus a vH lam ξ 0)
      linarith only [htri, hz_plus_0, hz_minus_0]
    have hCall_ge : 2 * C_z ≤ C_all := le_max_left (2 * C_z) (2 + C_v1)
    exact hv_diff.trans (mul_le_mul_of_nonneg_right hCall_ge hRHS_nn)
  have hM'_0_le : ‖M' 0‖ ≤ C_all * (Real.sqrt (E * R) + R + B_ξ) := by
    have hraw := moment_deriv_zero_norm_le U hv hp_M hM_ae hlam_pos hξ_pos hξ_lt1
    dsimp only at hraw
    have hterm_g : ‖∫ q in (0 : ℝ)..ξ,
        ((WithLp.ofLp (resolventResidual a lam U)).2 : BeamL2) q‖ ≤ R := by
      calc ‖∫ q in (0 : ℝ)..ξ, ((WithLp.ofLp (resolventResidual a lam U)).2 : BeamL2) q‖
          ≤ lam ^ (-δ / 2 - γ) * R := hg_int1_0
        _ ≤ 1 * R := by
            refine mul_le_mul_of_nonneg_right ?_ hR_nn
            have h1 := rpow_neg_le_one_of_one_le hlam1
              (show 0 ≤ -(-δ / 2 - γ) by linarith only [hδ, hγ_pos])
            simpa only [neg_neg] using h1
        _ = R := one_mul _
    have hterm_v : lam * ‖∫ q in (0 : ℝ)..ξ, vH.toFun q‖ ≤ C_v1 * Real.sqrt (E * R) := by
      calc lam * ‖∫ q in (0 : ℝ)..ξ, vH.toFun q‖
          ≤ lam * (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R)) :=
            mul_le_mul_of_nonneg_left hv_int1_0 hlam_pos.le
        _ = C_v1 * lam ^ (1 - (1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) := by
            have hpow : lam * lam ^ (-(1 - β) / 2 * δ - γ / 2) =
                lam ^ (1 - (1 - β) / 2 * δ - γ / 2) := by
              calc lam * lam ^ (-(1 - β) / 2 * δ - γ / 2)
                  = lam ^ (1 : ℝ) * lam ^ (-(1 - β) / 2 * δ - γ / 2) := by rw [Real.rpow_one]
                _ = lam ^ ((1 : ℝ) + (-(1 - β) / 2 * δ - γ / 2)) := by
                    rw [← Real.rpow_add hlam_pos]
                _ = lam ^ (1 - (1 - β) / 2 * δ - γ / 2) := by ring_nf
            calc lam * (C_v1 * lam ^ (-(1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R))
                = C_v1 * (lam * lam ^ (-(1 - β) / 2 * δ - γ / 2)) *
                    Real.sqrt (E * R) := by ring
              _ = C_v1 * lam ^ (1 - (1 - β) / 2 * δ - γ / 2) * Real.sqrt (E * R) := by rw [hpow]
        _ ≤ C_v1 * 1 * Real.sqrt (E * R) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (Real.sqrt_nonneg _)
            have h1 := rpow_neg_le_one_of_one_le hlam1
              (show 0 ≤ -(1 - (1 - β) / 2 * δ - γ / 2) by linarith only [hβγ])
            simpa only [neg_neg] using h1
        _ = C_v1 * Real.sqrt (E * R) := by ring
    have hM'ξ : ‖M' ξ‖ ≤ B_ξ := by
      rw [hB_eq]; linarith only [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
        norm_nonneg (M ξ)]
    have hCall_ge : 2 + C_v1 ≤ C_all := le_max_right (2 * C_z) (2 + C_v1)
    have hM'0_bound : ‖M' 0‖ ≤ (2 + C_v1) * (Real.sqrt (E * R) + R + B_ξ) := by
      have h1 : ‖M' 0‖ ≤ B_ξ + R + C_v1 * Real.sqrt (E * R) := by
        linarith only [hraw, hM'ξ, hterm_g, hterm_v]
      have h2 : 0 ≤ 2 * Real.sqrt (E * R) + R + C_v1 * R + C_v1 * B_ξ := by positivity
      linarith only [h1, h2, show (2 + C_v1) * (Real.sqrt (E * R) + R + B_ξ) =
        B_ξ + R + C_v1 * Real.sqrt (E * R) +
          (2 * Real.sqrt (E * R) + R + C_v1 * R + C_v1 * B_ξ) + B_ξ by ring, hB_nn]
    exact hM'0_bound.trans (mul_le_mul_of_nonneg_right hCall_ge hRHS_nn)
  have hM_0_le : ‖M 0‖ ≤ C_all * (Real.sqrt (E * R) + R + B_ξ) := by
    have hraw := moment_zero_norm_le U hv hp_M hM_ae hlam_pos hξ_pos hξ_lt1
    dsimp only at hraw
    have hMξ : ‖M ξ‖ ≤ B_ξ := by
      rw [hB_eq]; linarith only [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
        norm_nonneg (M' ξ)]
    have hM'ξ : ‖M' ξ‖ ≤ B_ξ := by
      rw [hB_eq]; linarith only [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
        norm_nonneg (M ξ)]
    have hCall_ge : 2 + C_v1 ≤ C_all := le_max_right (2 * C_z) (2 + C_v1)
    have hM0_bound : ‖M 0‖ ≤ (2 + C_v1) * (Real.sqrt (E * R) + R + B_ξ) := by
      have h1 : ‖M 0‖ ≤ B_ξ + B_ξ + C_v1 * Real.sqrt (E * R) + R := by
        linarith only [hraw, hMξ, hM'ξ, hv_int2_0, hg_int2_0]
      have h2 : 0 ≤ 2 * Real.sqrt (E * R) + R + C_v1 * R + C_v1 * B_ξ := by positivity
      linarith only [h1, h2, show (2 + C_v1) * (Real.sqrt (E * R) + R + B_ξ) =
        B_ξ + B_ξ + C_v1 * Real.sqrt (E * R) + R +
          (2 * Real.sqrt (E * R) + R + C_v1 * R + C_v1 * B_ξ) by ring]
    exact hM0_bound.trans (mul_le_mul_of_nonneg_right hCall_ge hRHS_nn)
  exact ⟨hv0_le, hM'_0_le, hM_0_le⟩

end InterfaceBounds

section VolterraContractionCounterexample

/-- **Counterexample showing the naive range `α / (α + 2) < δ < 1 / α` is insufficient for the
WKB Volterra contraction**: at `α = 1 / 2`, `δ = 1 / 4`, and `a(x) = x ^ (1 / 2 : ℝ)`, both
`DampingAssumption a (1 / 2) 1` and `IsValidDelta (1 / 2) (1 / 4)` hold (`1 / 5 < 1 / 4 < 2`),
yet `¬ ((1 + 1 / 2) / (4 + 1 / 2) < 1 / 4)` (`1 / 3 < 1 / 4` fails) and for `lam = (2 : ℝ) ^ 32`
and `ξ = lam ^ (-(1 / 4 : ℝ))` the double-integral contraction quantity
`ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖` exceeds `1 / 2`. -/
theorem isValidDelta_volterra_contraction_counterexample :
    let a : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ)
    DampingAssumption a (1 / 2) 1 ∧
    IsValidDelta (1 / 2) (1 / 4) ∧
    ¬ ((1 + (1 / 2 : ℝ)) / (4 + 1 / 2) < (1 / 4 : ℝ)) ∧
    ∃ lam ≥ (1 : ℝ), let ξ := lam ^ (-(1 / 4 : ℝ));
      0 < ξ ∧ ξ < 1 ∧ 1 / 2 < ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ := by
  dsimp only
  let a : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ)
  have ha_cont : ContinuousOn a (Ico (0 : ℝ) 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have ha_damp : DampingAssumption a (1 / 2) 1 := by
    refine ⟨by norm_num, by norm_num, zero_lt_one,
      fun x hx ↦ Real.rpow_nonneg hx.1 _,
      fun x hx y _ hxy ↦ Real.rpow_le_rpow hx.1 hxy (by norm_num),
      ⟨1, by
        rintro _ ⟨x, hx, rfl⟩
        exact Real.rpow_le_one hx.1 hx.2.le (by norm_num)⟩,
      ha_cont, ?_, ?_⟩
    · intro x hx
      exact (Real.contDiffAt_rpow_const_of_ne hx.1.ne').contDiffWithinAt
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (div_self (Real.rpow_pos_of_pos hx _).ne').symm
  have hvalid : IsValidDelta (1 / 2) (1 / 4) := by
    left; norm_num
  have hnot_wkb : ¬ ((1 + (1 / 2 : ℝ)) / (4 + 1 / 2) < (1 / 4 : ℝ)) := by norm_num
  refine ⟨ha_damp, hvalid, hnot_wkb, (2 : ℝ) ^ 32, by norm_num, ?_⟩
  set lam : ℝ := (2 : ℝ) ^ 32
  set ξ : ℝ := lam ^ (-(1 / 4 : ℝ))
  change 0 < ξ ∧ ξ < 1 ∧ 1 / 2 < ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖
  have hlam_pos : 0 < lam := by positivity
  have hξ_eq : ξ = (2 : ℝ) ^ (-8 : ℝ) := by
    dsimp only [ξ, lam]
    rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hξ_pos : 0 < ξ := by rw [hξ_eq]; positivity
  have hξ_lt1 : ξ < 1 := by rw [hξ_eq]; norm_num
  have hpt : ∀ s ∈ Icc (0 : ℝ) ξ,
      (2 : ℝ) ^ (17 : ℝ) ≤ ‖riccatiWeight a lam s‖ := fun s hs ↦ by
    have ha_le : a s ≤ (2 : ℝ) ^ (-4 : ℝ) := by
      have ha_s : a s ≤ ξ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hs.1 hs.2 (by norm_num)
      have hξ_half : ξ ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by
        rw [hξ_eq, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact ha_s.trans_eq hξ_half
    have ha_sq : a s ^ 2 ≤ (2 : ℝ) ^ (-8 : ℝ) := by
      have h1 : a s ^ 2 ≤ ((2 : ℝ) ^ (-4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hs.1 _) ha_le 2
      have h2 : ((2 : ℝ) ^ (-4 : ℝ)) ^ 2 = (2 : ℝ) ^ (-8 : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-4 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact h1.trans_eq h2
    have hlam_sq : lam ^ 2 = (2 : ℝ) ^ (64 : ℝ) := by
      dsimp only [lam]
      norm_num
    have hbase_le : 1 + lam ^ 2 * a s ^ 2 ≤ (2 : ℝ) ^ (60 : ℝ) := by
      have hprod : lam ^ 2 * a s ^ 2 ≤ (2 : ℝ) ^ (56 : ℝ) := by
        calc lam ^ 2 * a s ^ 2
            ≤ (2 : ℝ) ^ (64 : ℝ) * (2 : ℝ) ^ (-8 : ℝ) := by
              rw [hlam_sq]
              exact mul_le_mul_of_nonneg_left ha_sq (by positivity)
          _ = (2 : ℝ) ^ (56 : ℝ) := by norm_num
      have h56 : (1 : ℝ) + (2 : ℝ) ^ (56 : ℝ) ≤ (2 : ℝ) ^ (60 : ℝ) := by norm_num
      linarith
    have hpow_ge : (2 : ℝ) ^ (-15 : ℝ) ≤ (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) := by
      have h1 : ((2 : ℝ) ^ (60 : ℝ)) ^ (-(1 / 4 : ℝ)) ≤
          (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by norm_num)
      have h2 : ((2 : ℝ) ^ (60 : ℝ)) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-15 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      exact h2.symm.trans_le h1
    rw [norm_riccatiWeight a hlam_pos.le s]
    have hlam32 : lam = (2 : ℝ) ^ (32 : ℝ) := by dsimp only [lam]; norm_num
    calc (2 : ℝ) ^ (17 : ℝ) = lam * (2 : ℝ) ^ (-15 : ℝ) := by rw [hlam32]; norm_num
      _ ≤ lam * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  have hw_int : IntervalIntegrable (fun s ↦ ‖riccatiWeight a lam s‖) volume 0 ξ := by
    have hcont : ContinuousOn (fun s ↦ ‖riccatiWeight a lam s‖) (Icc (0 : ℝ) ξ) :=
      ((continuousOn_riccatiWeight ha_cont lam).mono (Icc_subset_Ico_right hξ_lt1)).norm
    exact hcont.intervalIntegrable_of_Icc hξ_pos.le
  have hint_ge : ξ * (2 : ℝ) ^ (17 : ℝ) ≤ ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ := by
    have hmono := intervalIntegral.integral_mono_on hξ_pos.le intervalIntegrable_const hw_int hpt
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
  refine ⟨hξ_pos, hξ_lt1, ?_⟩
  have hprod_ge : ξ * (ξ * (2 : ℝ) ^ (17 : ℝ)) ≤
      ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a lam s‖ :=
    mul_le_mul_of_nonneg_left hint_ge hξ_pos.le
  have hval : ξ * (ξ * (2 : ℝ) ^ (17 : ℝ)) = 2 := by
    rw [hξ_eq]
    norm_num
  rw [hval] at hprod_ge
  exact lt_of_lt_of_le (by norm_num) hprod_ge

end VolterraContractionCounterexample

end Papers.arxiv_2111_06431
