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

public import Papers.arxiv_2102_00768.WeightedIdentities

/-!
# Local and Natural Energy Derivatives and Classical Energy Inequalities

Establishes the exact similarity-time derivatives of the localized weighted energy
`localEnergy p a τ ψ (w τ)` (Appendix C, `\label{ap:upELc}`), global natural energy
`naturalEnergy p a τ (w τ)` (`\eqref{E00}`), and quadratic functional `quadraticFunctional τ (w τ)`
(`\eqref{j2}`), together with the differential inequalities Lemma 2.2 (`\label{lem22}`) and
Lemma 2.3 (`\label{LemJ_0}`) from Hamza–Zaag (`arXiv:2102.00768v2`).

## Main declarations

- **Exact energy derivatives**: `hasDerivAt_localEnergy`, `hasDerivAt_naturalEnergy`,
  `hasDerivAt_quadraticFunctional`.
- **Differential inequalities**: `exists_deriv_naturalEnergy_le`,
  `exists_deriv_quadraticFunctional_le`.

## Source correspondence

Formalizes Section 2.1 (`\label{lem22}`, `\eqref{E011}`, `\eqref{E011bis}`, `\eqref{E00}`,
`\label{LemJ_0}`, `\eqref{6nov2018}`, `\eqref{DEC1999}`, `\eqref{j2}`) and Appendix C
(`\label{ap:upELc}`) in `main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

private lemma log_two_add_sq_pos'' (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith [sq_nonneg u])

private lemma integrable_cont_gaussianWeight' {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Continuous f) {C : ℝ} {k : ℕ} (hbd : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ k)) :
    Integrable (fun y ↦ f y * gaussianWeight y) :=
  integrable_mul_gaussianWeight_of_bound hf.aestronglyMeasurable hbd

/-- Exact similarity-time derivative of the localized weighted energy
`localEnergy p a τ ψ (w τ)` for any bounded $C^1$ weight $\psi$ with bounded gradient. -/
theorem hasDerivAt_localEnergy {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψ_bd : ∃ M ≥ 0, ∀ y, |ψ y| ≤ M ∧ ‖∇ ψ y‖ ≤ M)
    {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun τ ↦ localEnergy p a τ ψ (w τ))
      (-(∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) -
        2 * (∫ y, deriv (fun τ ↦ w τ y) s * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) +
        a / ((p - 1) * s) * (∫ y, w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 * gaussianWeight y) +
        (p + 1) / (p - 1) * Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          (∫ y, (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            (ψ y) ^ 2 * gaussianWeight y) -
        2 * a / ((p - 1) * s) * Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          (∫ y, (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
            (ψ y) ^ 2 * gaussianWeight y)) s := by
  intro w
  obtain ⟨M, hM0, hM⟩ := hψ_bd
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith
  let s₁ : ℝ := (max 0 (-Real.log T) + s) / 2
  let s₂ : ℝ := s + 1
  have hs₁0 : 0 < s₁ := by dsimp only [s₁]; linarith [le_max_left (0 : ℝ) (-Real.log T)]
  have hs₁T : -Real.log T < s₁ := by
    dsimp only [s₁]; linarith [le_max_right (0 : ℝ) (-Real.log T)]
  have hs_in : s ∈ Ioo s₁ s₂ :=
    ⟨by dsimp only [s₁]; linarith [max_lt hs0 hsT], lt_add_one s⟩
  obtain ⟨B, hB_pos, hsub⟩ :=
    exists_subslab_bounds_similarityTransform hp hu hs₁0 hs₁T (hs_in.1.trans hs_in.2).le
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
  let W : ℝ → ℝ := fun τ ↦ Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
  obtain ⟨MW_raw, hMW_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const (p - 1))
      ).continuousOn.mul
      (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (hs₁0.trans_le hτ.1).ne') :
      ContinuousOn W (Icc s₁ s₂))
  obtain ⟨Mphi_raw, hMphi_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by rw [funext (scalingPhi_def p a)]
        exact (Real.continuous_exp.comp (continuous_id.div_const (p - 1))).continuousOn.mul
          (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (hs₁0.trans_le hτ.1).ne') :
      ContinuousOn (scalingPhi p a) (Icc s₁ s₂))
  let MW : ℝ := max 1 MW_raw
  let Mphi : ℝ := max 1 Mphi_raw
  have hMW : ∀ τ ∈ Icc s₁ s₂, |W τ| ≤ MW := fun τ hτ ↦
    (Real.norm_eq_abs _ ▸ hMW_raw τ hτ).trans (le_max_right _ _)
  have hMphi : ∀ τ ∈ Icc s₁ s₂, |scalingPhi p a τ| ≤ Mphi := fun τ hτ ↦
    (Real.norm_eq_abs _ ▸ hMphi_raw τ hτ).trans (le_max_right _ _)
  let Umax : ℝ := Mphi * B
  obtain ⟨MF_raw, hMF_raw⟩ := (isCompact_Icc (a := -Umax) (b := Umax)).exists_bound_of_continuousOn
    (continuous_potential hp a).continuousOn
  obtain ⟨Mf_raw, hMf_raw⟩ := (isCompact_Icc (a := -Umax) (b := Umax)).exists_bound_of_continuousOn
    (continuous_nonlinearity hp a).continuousOn
  let MF : ℝ := max 1 (max MF_raw Mf_raw)
  have hMF_pos : 0 < MF := by positivity
  have hU_mem : ∀ τ ∈ Icc s₁ s₂, ∀ y, scalingPhi p a τ * w τ y ∈ Icc (-Umax) Umax := fun τ hτ y ↦
    abs_le.mp (by
      rw [abs_mul]
      exact mul_le_mul (hMphi τ hτ) (hB_pt τ hτ y).1 (abs_nonneg _) (by positivity))
  have hF_bd : ∀ τ ∈ Icc s₁ s₂, ∀ y, |potential p a (scalingPhi p a τ * w τ y)| ≤ MF :=
    fun τ hτ y ↦ (Real.norm_eq_abs _ ▸ hMF_raw _ (hU_mem τ hτ y)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hf_bd : ∀ τ ∈ Icc s₁ s₂, ∀ y, |nonlinearity p a (scalingPhi p a τ * w τ y)| ≤ MF :=
    fun τ hτ y ↦ (Real.norm_eq_abs _ ▸ hMf_raw _ (hU_mem τ hτ y)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hψ_sq : ∀ y, (ψ y) ^ 2 ≤ M ^ 2 := fun y ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y).1 2
  let F : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun τ y ↦
    (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
      W τ * potential p a (scalingPhi p a τ * w τ y)) * (ψ y) ^ 2 * gaussianWeight y
  let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun τ y ↦
    (⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ +
      1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ -
      Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
        nonlinearity p a (scalingPhi p a τ * w τ y) * deriv (fun r ↦ w r y) τ +
      (p + 1) / (p - 1) * W τ *
        (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) -
      2 * a / ((p - 1) * τ) * W τ *
        (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / 2)) *
      (ψ y) ^ 2 * gaussianWeight y
  have hnhds : Ioo s₁ s₂ ∈ 𝓝 s := Ioo_mem_nhds hs_in.1 hs_in.2
  have hF_meas : ∀ᶠ τ in 𝓝 s, AEStronglyMeasurable (F τ) volume := by
    filter_upwards [hnhds] with τ hτ
    have hw3 := contDiff_three_similarityTransform hp x₀ hu (hs₁T.trans hτ.1)
    have hgrad_c : Continuous (∇ (w τ)) :=
      (toDual ℝ _).symm.continuous.comp
        ((hw3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).continuous_fderiv (by norm_num))
    exact (((((continuous_const.mul (hgrad_c.norm.pow 2)).add
      (continuous_const.mul (hw3.continuous.pow 2))).sub
      (continuous_const.mul ((continuous_potential hp a).comp
        (continuous_const.mul hw3.continuous)))).mul
      (hψ.continuous.pow 2)).mul contDiff_gaussianWeight.continuous).aestronglyMeasurable
  have hw3s := contDiff_three_similarityTransform hp x₀ hu hsT
  have hw2s : ContDiff ℝ 2 (w s) := hw3s.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hdt1s := contDiff_one_deriv_similarityTransform hp x₀ hu hs0 hsT
  have hgws : Continuous (∇ (w s)) :=
    (toDual ℝ _).symm.continuous.comp (hw2s.continuous_fderiv (by norm_num))
  have hgdts : Continuous (∇ (fun z ↦ deriv (fun r ↦ w r z) s)) :=
    (toDual ℝ _).symm.continuous.comp (hdt1s.continuous_fderiv one_ne_zero)
  have hs_cc : s ∈ Icc s₁ s₂ := ⟨hs_in.1.le, hs_in.2.le⟩
  have hFs_int : Integrable (F s) volume :=
    integrable_cont_gaussianWeight'
      (C := (1 / 2 * B ^ 2 + 1 / (2 * (p - 1)) * B ^ 2 + MW * MF) * M ^ 2) (k := 0)
      ((((continuous_const.mul (hgws.norm.pow 2)).add
        (continuous_const.mul (hw3s.continuous.pow 2))).sub
        (continuous_const.mul ((continuous_potential hp a).comp
          (continuous_const.mul hw3s.continuous)))).mul (hψ.continuous.pow 2)) fun y ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_zero]
        have hg2 : ‖∇ (w s) y‖ ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hB_pt s hs_cc y).2.1 2
        have hw2_b : (w s y) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_pt s hs_cc y).1 2
        have hWF : |W s * potential p a (scalingPhi p a s * w s y)| ≤ MW * MF := by
          rw [abs_mul]
          exact mul_le_mul (hMW s hs_cc) (hF_bd s hs_cc y) (abs_nonneg _) (by positivity)
        have hsum : |1 / 2 * ‖∇ (w s) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s y) ^ 2 -
            W s * potential p a (scalingPhi p a s * w s y)| ≤
            1 / 2 * B ^ 2 + 1 / (2 * (p - 1)) * B ^ 2 + MW * MF := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity)]
          linarith [mul_le_mul_of_nonneg_left hw2_b (by positivity : 0 ≤ 1 / (2 * (p - 1)))]
        have h11 : 1 ≤ (1 : ℝ) + ‖y‖ ^ (0 : ℕ) := by rw [pow_zero]; norm_num
        calc |1 / 2 * ‖∇ (w s) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s y) ^ 2 -
              W s * potential p a (scalingPhi p a s * w s y)| * (ψ y) ^ 2
            ≤ (1 / 2 * B ^ 2 + 1 / (2 * (p - 1)) * B ^ 2 + MW * MF) * M ^ 2 :=
              mul_le_mul hsum (hψ_sq y) (sq_nonneg _) (by positivity)
          _ ≤ (1 / 2 * B ^ 2 + 1 / (2 * (p - 1)) * B ^ 2 + MW * MF) * M ^ 2 * (1 + ‖y‖ ^ (0 : ℕ)) :=
              le_mul_of_one_le_right (by positivity) h11
  have hF'_meas : AEStronglyMeasurable (F' s) volume := by
    have hU : Continuous (fun y ↦ scalingPhi p a s * w s y) := continuous_const.mul hw3s.continuous
    have hFc := (continuous_potential hp a).comp hU
    have hfc := (continuous_nonlinearity hp a).comp hU
    exact (((((((hgws.inner hgdts).add ((continuous_const.mul hw3s.continuous).mul
      hdt1s.continuous)).sub ((continuous_const.mul hfc).mul hdt1s.continuous)).add
      (continuous_const.mul (hFc.sub ((hU.mul hfc).div_const _)))).sub
      (continuous_const.mul (hFc.sub ((hU.mul hfc).div_const _)))).mul
      (hψ.continuous.pow 2)).mul contDiff_gaussianWeight.continuous).aestronglyMeasurable
  let C₁ : ℝ := (B ^ 2 + 1 / (p - 1) * B ^ 2 + MW * Mphi * MF * B +
    ((p + 1) / (p - 1) + 2 * |a| / ((p - 1) * s₁)) * MW * (MF + Mphi * B * MF)) * M ^ 2
  have h_bound : ∀ᵐ y ∂volume, ∀ τ ∈ Ioo s₁ s₂, ‖F' τ y‖ ≤ C₁ * (1 + ‖y‖ ^ 1) * gaussianWeight y :=
    ae_of_all _ fun y τ hτ ↦ by
      have hτ_cc : τ ∈ Icc s₁ s₂ := ⟨hτ.1.le, hτ.2.le⟩
      have hτ0 : 0 < τ := hs₁0.trans hτ.1
      obtain ⟨hw_b, hgw_b, _, _, _, hdt_b, hgdt_b⟩ := hB_pt τ hτ_cc y
      have h1 : |⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ| ≤ B ^ 2 * (1 + ‖y‖) :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hgw_b hgdt_b (norm_nonneg _) hB_pos.le).trans_eq (by ring))
      have h2 : |1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ| ≤
          1 / (p - 1) * B ^ 2 * (1 + ‖y‖) := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hpm)]
        calc 1 / (p - 1) * |w τ y| * |deriv (fun r ↦ w r y) τ|
            = 1 / (p - 1) * (|w τ y| * |deriv (fun r ↦ w r y) τ|) := by ring
          _ ≤ 1 / (p - 1) * (B * (B * (1 + ‖y‖))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hw_b hdt_b (abs_nonneg _) hB_pos.le)
                (by positivity)
          _ = _ := by ring
      have hWphi : |Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1))| ≤ MW * Mphi := by
        rw [← exp_mul_scalingPhi_eq hp a hτ0, abs_mul]
        exact mul_le_mul (hMW τ hτ_cc) (hMphi τ hτ_cc) (abs_nonneg _) (by positivity)
      have h3 : |Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a τ * w τ y) * deriv (fun r ↦ w r y) τ| ≤
          MW * Mphi * MF * B * (1 + ‖y‖) := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul hWphi (hf_bd τ hτ_cc y) (abs_nonneg _) (by positivity))
          hdt_b (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hUf : |scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y)| ≤
          Mphi * B * MF := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hMphi τ hτ_cc) hw_b (abs_nonneg _) (by positivity))
          (hf_bd τ hτ_cc y) (abs_nonneg _) (by positivity)
      have hsub1 : |potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)| ≤
          MF + Mphi * B * MF := by
        refine (abs_sub _ _).trans ?_; rw [abs_div, abs_of_pos hp1]
        linarith [hF_bd τ hτ_cc y, (div_le_self (abs_nonneg _) (by linarith : 1 ≤ p + 1)).trans hUf]
      have hsub2 : |potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / 2| ≤
          MF + Mphi * B * MF := by
        refine (abs_sub _ _).trans ?_; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hF_bd τ hτ_cc y,
          (div_le_self (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans hUf]
      have h4 : |(p + 1) / (p - 1) * W τ *
          (potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) /
              (p + 1))| ≤
          (p + 1) / (p - 1) * MW * (MF + Mphi * B * MF) * (1 + ‖y‖) := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hp1 hpm)]
        calc (p + 1) / (p - 1) * |W τ| *
              |potential p a (scalingPhi p a τ * w τ y) -
                scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)|
            = (p + 1) / (p - 1) * (|W τ| *
                |potential p a (scalingPhi p a τ * w τ y) -
                  scalingPhi p a τ * w τ y *
                    nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)|) := by ring
          _ ≤ (p + 1) / (p - 1) * (MW * (MF + Mphi * B * MF)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hMW τ hτ_cc) hsub1 (abs_nonneg _) (by positivity))
                (div_nonneg hp1.le hpm.le)
          _ ≤ (p + 1) / (p - 1) * (MW * (MF + Mphi * B * MF)) * (1 + ‖y‖) :=
              le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y])
          _ = _ := by ring
      have h5 : |2 * a / ((p - 1) * τ) * W τ *
          (potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / 2)| ≤
          (2 * |a| / ((p - 1) * s₁)) * MW * (MF + Mphi * B * MF) * (1 + ‖y‖) := by
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_mul, abs_of_pos hpm, abs_of_pos hτ0]
        have hc : 2 * |a| / ((p - 1) * τ) ≤ 2 * |a| / ((p - 1) * s₁) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hpm hs₁0)
            (mul_le_mul_of_nonneg_left hτ.1.le hpm.le)
        calc 2 * |a| / ((p - 1) * τ) * |W τ| *
              |potential p a (scalingPhi p a τ * w τ y) -
                scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / 2|
            ≤ 2 * |a| / ((p - 1) * s₁) * (MW * (MF + Mphi * B * MF)) := by
              rw [mul_assoc (2 * |a| / ((p - 1) * τ))]
              exact mul_le_mul hc (mul_le_mul (hMW τ hτ_cc) hsub2 (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ ≤ 2 * |a| / ((p - 1) * s₁) * (MW * (MF + Mphi * B * MF)) * (1 + ‖y‖) :=
              le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y])
          _ = _ := by ring
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)),
        abs_of_pos (gaussianWeight_pos y), pow_one]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianWeight_pos y).le
      have htri : |⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ +
          1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ -
          Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
            nonlinearity p a (scalingPhi p a τ * w τ y) * deriv (fun r ↦ w r y) τ +
          (p + 1) / (p - 1) * W τ *
            (potential p a (scalingPhi p a τ * w τ y) -
              scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) -
          2 * a / ((p - 1) * τ) * W τ *
            (potential p a (scalingPhi p a τ * w τ y) -
              scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / 2)| ≤
          (B ^ 2 + 1 / (p - 1) * B ^ 2 + MW * Mphi * MF * B +
            ((p + 1) / (p - 1) + 2 * |a| / ((p - 1) * s₁)) * MW * (MF + Mphi * B * MF)) *
            (1 + ‖y‖) := by
        have t1 := abs_sub
          (⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ +
            1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ -
            Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
              nonlinearity p a (scalingPhi p a τ * w τ y) * deriv (fun r ↦ w r y) τ +
            (p + 1) / (p - 1) * W τ *
              (potential p a (scalingPhi p a τ * w τ y) -
                scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)))
          (2 * a / ((p - 1) * τ) * W τ *
            (potential p a (scalingPhi p a τ * w τ y) -
              scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / 2))
        have t2 := abs_add_le
          (⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ +
            1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ -
            Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
              nonlinearity p a (scalingPhi p a τ * w τ y) * deriv (fun r ↦ w r y) τ)
          ((p + 1) / (p - 1) * W τ *
            (potential p a (scalingPhi p a τ * w τ y) -
              scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)))
        have t3 := abs_sub
          (⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ +
            1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ)
          (Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
            nonlinearity p a (scalingPhi p a τ * w τ y) * deriv (fun r ↦ w r y) τ)
        have t4 := abs_add_le
          (⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ)
          (1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ)
        linarith only [t1, t2, t3, t4, h1, h2, h3, h4, h5]
      exact (mul_le_mul htri (hψ_sq y) (sq_nonneg _) (by positivity)).trans_eq
        (by dsimp only [C₁]; ring)
  have h_diff : ∀ᵐ y ∂volume, ∀ τ ∈ Ioo s₁ s₂, HasDerivAt (F · y) (F' τ y) τ :=
    ae_of_all _ fun y τ hτ ↦ by
      have hτ0 : 0 < τ := hs₁0.trans hτ.1
      have hτT : -Real.log T < τ := hs₁T.trans hτ.1
      have hgw := hasDerivAt_half_norm_sq
        (hasDerivAt_gradient_similarityTransform hp x₀ hu hτ0 hτT y)
      have hw_d0 := hasDerivAt_similarityTransform hp x₀ hu hτ0 hτT y
      have hw_d : HasDerivAt (fun r ↦ w r y) (deriv (fun r ↦ w r y) τ) τ := hw_d0.deriv ▸ hw_d0
      have hw_sq : HasDerivAt (fun r ↦ 1 / (2 * (p - 1)) * (w r y) ^ 2)
          (1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ) τ := by
        refine ((hw_d.pow 2).const_mul (1 / (2 * (p - 1)))).congr_deriv ?_
        field_simp [hpm.ne']; ring
      have hWF_d := (hasDerivAt_scaledWeight hp a hτ0).mul
        ((hasDerivAt_potential hp a (scalingPhi p a τ * w τ y)).comp τ
          ((hasDerivAt_scalingPhi hp a hτ0).mul hw_d))
      refine ((((hgw.add hw_sq).sub hWF_d).mul_const ((ψ y) ^ 2)).mul_const
        (gaussianWeight y)).congr_deriv ?_
      dsimp only [F', W]
      have hexp := exp_mul_scalingPhi_eq hp a hτ0
      have hpm_ne : p - 1 ≠ 0 := hpm.ne'
      have hp1_ne : p + 1 ≠ 0 := hp1.ne'
      have hτ_ne : τ ≠ 0 := hτ0.ne'
      set U := scalingPhi p a τ * w τ y
      set fU := nonlinearity p a U
      set FU := potential p a U
      set Wτ := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
      have hcomb : ((-(p + 1) / (p - 1) + 2 * a / ((p - 1) * τ)) * Wτ * FU +
          Wτ * (fU * (1 / (p - 1) * (1 - a / τ) * scalingPhi p a τ * w τ y +
            scalingPhi p a τ * deriv (fun r ↦ w r y) τ))) =
          (Wτ * scalingPhi p a τ) * fU * deriv (fun r ↦ w r y) τ -
            (p + 1) / (p - 1) * Wτ * (FU - U * fU / (p + 1)) +
            2 * a / ((p - 1) * τ) * Wτ * (FU - U * fU / 2) := by
        dsimp only [U]; field_simp [hpm_ne, hp1_ne, hτ_ne]; ring
      change (⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ +
          1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ -
          ((-(p + 1) / (p - 1) + 2 * a / ((p - 1) * τ)) * Wτ * FU +
            Wτ * (fU * (1 / (p - 1) * (1 - a / τ) * scalingPhi p a τ * w τ y +
              scalingPhi p a τ * deriv (fun r ↦ w r y) τ)))) *
          (ψ y) ^ 2 * gaussianWeight y =
          (⟪∇ (w τ) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) τ) y⟫_ℝ +
            1 / (p - 1) * w τ y * deriv (fun r ↦ w r y) τ -
            Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) * fU * deriv (fun r ↦ w r y) τ +
            (p + 1) / (p - 1) * Wτ * (FU - U * fU / (p + 1)) -
            2 * a / ((p - 1) * τ) * Wτ * (FU - U * fU / 2)) *
          (ψ y) ^ 2 * gaussianWeight y
      rw [hcomb]; dsimp only [Wτ] at hexp ⊢; rw [hexp]; ring
  obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hF_meas
    hFs_int hF'_meas h_bound
    (integrable_cont_gaussianWeight' (C := C₁) (k := 1)
      (continuous_const.mul (continuous_const.add (continuous_norm.pow 1)))
      fun y ↦ by
        have : 0 ≤ C₁ := by
          dsimp only [C₁]
          have : 0 ≤ MW := by dsimp only [MW]; positivity
          have : 0 ≤ Mphi := by dsimp only [Mphi]; positivity
          positivity
        rw [abs_of_nonneg (by positivity)])
    h_diff
  refine (hder.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ localEnergy_def p a τ ψ (w τ))).congr_deriv ?_
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ deriv (fun r ↦ w r y) s * (ψ y) ^ 2
  have hφ : ContDiff ℝ 1 φ := hdt1s.mul (by simpa [sq] using hψ.mul hψ)
  let Cφ : ℝ := 3 * B * M ^ 2 + 3 * B * M
  have hφ1_y : ∀ y, ‖∇ φ y‖ ≤ Cφ * (1 + ‖y‖) := fun y ↦ by
    dsimp only [φ, Cφ]; rw [hasGradientAt_mul_sq hdt1s hψ y]
    have hn1 : ‖(ψ y) ^ 2 • ∇ (fun z ↦ deriv (fun r ↦ w r z) s) y‖ ≤
        M ^ 2 * (B * (1 + ‖y‖)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hψ_sq y) (hB_pt s hs_cc y).2.2.2.2.2.2 (norm_nonneg _) (sq_nonneg M)
    have hn2 : ‖(2 * deriv (fun r ↦ w r y) s * ψ y) • ∇ ψ y‖ ≤
        2 * B * M ^ 2 * (1 + ‖y‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm := mul_le_mul (mul_le_mul (hB_pt s hs_cc y).2.2.2.2.2.1 (hM y).1 (abs_nonneg _)
        (by positivity)) (hM y).2 (norm_nonneg _) (by positivity)
      nlinarith [norm_nonneg y]
    have hn1' : ‖(ψ y) ^ 2 • ∇ (fun z ↦ deriv (fun r ↦ w r z) s) y‖ ≤
        B * M ^ 2 * (1 + ‖y‖) := by linarith
    have hsum1 : B * M ^ 2 * (1 + ‖y‖) + 2 * B * M ^ 2 * (1 + ‖y‖) ≤
        (3 * B * M ^ 2 + 3 * B * M) * (1 + ‖y‖) := by
      have h1 : 0 ≤ 3 * B * M * (1 + ‖y‖) := by positivity
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hibp := integral_laplacian_sub_half_inner_mul_gaussianWeight hw2s hφ hB_pos.le
    (C := Cφ) (by dsimp only [Cφ]; positivity) (k := 1)
    (fun y ↦ (hB_pt s hs_cc y).2.1) (fun y ↦ (hB_pt s hs_cc y).2.2.1)
    (fun y ↦ by
      dsimp only [φ, Cφ]; rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_one]
      have hm := mul_le_mul (hB_pt s hs_cc y).2.2.2.2.2.1 (hψ_sq y) (sq_nonneg _) (by positivity)
      have h3 : B * (1 + ‖y‖) * M ^ 2 ≤ (3 * B * M ^ 2 + 3 * B * M) * (1 + ‖y‖) := by
        have : 0 ≤ 2 * B * M ^ 2 * (1 + ‖y‖) + 3 * B * M * (1 + ‖y‖) := by positivity
        linarith
      exact hm.trans h3)
    (fun y ↦ by rw [pow_one]; exact hφ1_y y)
  have hint_gφ : Integrable (fun y ↦ ⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y) :=
    integrable_cont_gaussianWeight' (C := B * Cφ) (k := 1)
      (hgws.inner ((toDual ℝ _).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero))) fun y ↦ by
        rw [pow_one]; exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hB_pt s hs_cc y).2.1 (hφ1_y y) (norm_nonneg _) hB_pos.le).trans_eq
            (by ring))
  have hint_ou : Integrable (fun y ↦ (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y *
      gaussianWeight y) :=
    integrable_cont_gaussianWeight' (C := 2 * B ^ 2 * M ^ 2) (k := 2)
      ((((hw3s.laplacian (m := 1) (by norm_num)).continuous.sub
        (continuous_const.mul (continuous_id.inner hgws))).mul hφ.continuous)) fun y ↦ by
        rw [abs_mul]
        have hou : |Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ| ≤ B * (1 + ‖y‖) := by
          have hin : |1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ| ≤ B * ‖y‖ := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have := (abs_real_inner_le_norm y (∇ (w s) y)).trans
              (mul_le_mul_of_nonneg_left (hB_pt s hs_cc y).2.1 (norm_nonneg y))
            linarith [mul_nonneg hB_pos.le (norm_nonneg y)]
          exact (abs_sub _ _).trans (by linarith [(hB_pt s hs_cc y).2.2.2.1])
        have hφ_b : |φ y| ≤ B * M ^ 2 * (1 + ‖y‖) := by
          dsimp only [φ]; rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ y))]
          exact (mul_le_mul (hB_pt s hs_cc y).2.2.2.2.2.1 (hψ_sq y) (sq_nonneg _)
            (by positivity)).trans_eq (by ring)
        have h1y : (1 + ‖y‖) * (1 + ‖y‖) ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
        exact (mul_le_mul hou hφ_b (abs_nonneg _) (by positivity)).trans
          (by nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg M)])
  have hint_dt2 : Integrable (fun y ↦ (deriv (fun τ ↦ w τ y) s) ^ 2 * (ψ y) ^ 2 *
      gaussianWeight y) :=
    integrable_cont_gaussianWeight' (C := 2 * B ^ 2 * M ^ 2) (k := 2)
      ((hdt1s.continuous.pow 2).mul (hψ.continuous.pow 2)) fun y ↦ by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hdt_sq : (deriv (fun τ ↦ w τ y) s) ^ 2 ≤ B ^ 2 * (1 + ‖y‖) ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB_pt s hs_cc y).2.2.2.2.2.1 2
        have h1y : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
        exact (mul_le_mul hdt_sq (hψ_sq y) (sq_nonneg _) (by positivity)).trans
          (by nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg M)])
  have hint_cross : Integrable (fun y ↦ deriv (fun τ ↦ w τ y) s * ψ y *
      ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) := by
    have hgψ : Continuous (∇ ψ) :=
      (toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
    refine integrable_cont_gaussianWeight' (C := B ^ 2 * M ^ 2) (k := 1)
      ((hdt1s.continuous.mul hψ.continuous).mul (hgws.inner hgψ)) fun y ↦ ?_
    rw [abs_mul, abs_mul, pow_one]
    have h1 := mul_le_mul (hB_pt s hs_cc y).2.2.2.2.2.1 (hM y).1 (abs_nonneg _) (by positivity)
    have h2 : |⟪∇ (w s) y, ∇ ψ y⟫_ℝ| ≤ B * M :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hB_pt s hs_cc y).2.1 (hM y).2 (norm_nonneg _) hB_pos.le)
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hint_wdt : Integrable (fun y ↦ w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 *
      gaussianWeight y) :=
    integrable_cont_gaussianWeight' (C := B ^ 2 * M ^ 2) (k := 1)
      ((hw3s.continuous.mul hdt1s.continuous).mul (hψ.continuous.pow 2)) fun y ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_one]
        exact (mul_le_mul (mul_le_mul (hB_pt s hs_cc y).1 (hB_pt s hs_cc y).2.2.2.2.2.1
          (abs_nonneg _) hB_pos.le) (hψ_sq y) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hint_rem : ∀ c : ℝ, Integrable (fun y ↦ (potential p a (scalingPhi p a s * w s y) -
      scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / c) *
      (ψ y) ^ 2 * gaussianWeight y) := fun c ↦ by
    have hU : Continuous (fun y ↦ scalingPhi p a s * w s y) := continuous_const.mul hw3s.continuous
    refine integrable_cont_gaussianWeight'
      (C := (MF + Mphi * B * MF * |c|⁻¹) * M ^ 2) (k := 0)
      ((((continuous_potential hp a).comp hU).sub
        ((hU.mul ((continuous_nonlinearity hp a).comp hU)).div_const c)).mul
        (hψ.continuous.pow 2)) fun y ↦ ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ y)), pow_zero]
    have hUf : |scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y)| ≤
        Mphi * B * MF := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hMphi s hs_cc) (hB_pt s hs_cc y).1 (abs_nonneg _)
        (by positivity)) (hf_bd s hs_cc y) (abs_nonneg _) (by positivity)
    have hsub_c : |potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / c| ≤
        MF + Mphi * B * MF * |c|⁻¹ := by
      refine (abs_sub _ _).trans ?_; rw [div_eq_mul_inv, abs_mul, abs_inv]
      linarith [hF_bd s hs_cc y, mul_le_mul_of_nonneg_right hUf (inv_nonneg.mpr (abs_nonneg c))]
    calc |potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / c| * (ψ y) ^ 2
        ≤ (MF + Mphi * B * MF * |c|⁻¹) * M ^ 2 :=
          mul_le_mul hsub_c (hψ_sq y) (sq_nonneg _) (by positivity)
      _ ≤ (MF + Mphi * B * MF * |c|⁻¹) * M ^ 2 * (1 + 1) :=
          le_mul_of_one_le_right (by positivity) (by norm_num)
  have hpde_pt : ∀ y, F' s y =
      (⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y +
        (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y) -
        (deriv (fun τ ↦ w τ y) s) ^ 2 * (ψ y) ^ 2 * gaussianWeight y -
        2 * (deriv (fun τ ↦ w τ y) s * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) +
        a / ((p - 1) * s) * (w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 * gaussianWeight y) +
        (p + 1) / (p - 1) * W s *
          ((potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            (ψ y) ^ 2 * gaussianWeight y) -
        2 * a / ((p - 1) * s) * W s *
          ((potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
            (ψ y) ^ 2 * gaussianWeight y) := fun y ↦ by
    have hpde := deriv_similarityTransform_eq hp x₀ hu hs0 hsT y
    have hgs : ⟪∇ (w s) y, ∇ (fun z ↦ deriv (fun r ↦ w r z) s) y⟫_ℝ * (ψ y) ^ 2 *
        gaussianWeight y =
        ⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y -
          2 * (deriv (fun r ↦ w r y) s * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) := by
      dsimp only [φ]
      rw [hasGradientAt_mul_sq hdt1s hψ y, inner_add_right, inner_smul_right, inner_smul_right]
      ring
    dsimp only [F', φ] at hgs ⊢
    have hpm_ne : p - 1 ≠ 0 := hpm.ne'
    have hs_ne : s ≠ 0 := hs0.ne'
    have halg : (1 / (p - 1) * w s y * deriv (fun r ↦ w r y) s -
        Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a s * w s y) * deriv (fun r ↦ w r y) s) =
        (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * deriv (fun r ↦ w r y) s -
          (deriv (fun r ↦ w r y) s) ^ 2 +
          a / ((p - 1) * s) * (w s y * deriv (fun r ↦ w r y) s) := by
      have hpde_mul : (deriv (fun r ↦ w r y) s -
          (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ - 1 / (p - 1) * (1 - a / s) * w s y +
            Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
              nonlinearity p a (scalingPhi p a s * w s y))) * deriv (fun r ↦ w r y) s = 0 := by
        rw [hpde, sub_self, zero_mul]
      field_simp [hpm_ne, hs_ne] at hpde_mul ⊢; linarith
    linear_combination hgs + ((ψ y) ^ 2 * gaussianWeight y) * halg
  simp_rw [hpde_pt]
  have h12 : Integrable (fun y ↦ ⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y +
      (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y) := hint_gφ.add hint_ou
  have h123 : Integrable (fun y ↦ ⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y +
      (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
      (deriv (fun τ ↦ w τ y) s) ^ 2 * (ψ y) ^ 2 * gaussianWeight y) := h12.sub hint_dt2
  have h1234 : Integrable (fun y ↦ ⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y +
      (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
      (deriv (fun τ ↦ w τ y) s) ^ 2 * (ψ y) ^ 2 * gaussianWeight y -
      2 * (deriv (fun τ ↦ w τ y) s * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y)) :=
    h123.sub (hint_cross.const_mul 2)
  have h12345 : Integrable (fun y ↦ ⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y +
      (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
      (deriv (fun τ ↦ w τ y) s) ^ 2 * (ψ y) ^ 2 * gaussianWeight y -
      2 * (deriv (fun τ ↦ w τ y) s * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) +
      a / ((p - 1) * s) * (w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 * gaussianWeight y)) :=
    h1234.add (hint_wdt.const_mul (a / ((p - 1) * s)))
  have h123456 : Integrable (fun y ↦ ⟪∇ (w s) y, ∇ φ y⟫_ℝ * gaussianWeight y +
      (Δ (w s) y - 1 / 2 * ⟪y, ∇ (w s) y⟫_ℝ) * φ y * gaussianWeight y -
      (deriv (fun τ ↦ w τ y) s) ^ 2 * (ψ y) ^ 2 * gaussianWeight y -
      2 * (deriv (fun τ ↦ w τ y) s * ψ y * ⟪∇ (w s) y, ∇ ψ y⟫_ℝ * gaussianWeight y) +
      a / ((p - 1) * s) * (w s y * deriv (fun τ ↦ w τ y) s * (ψ y) ^ 2 * gaussianWeight y) +
      (p + 1) / (p - 1) * W s *
        ((potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          (ψ y) ^ 2 * gaussianWeight y)) :=
    h12345.add ((hint_rem (p + 1)).const_mul ((p + 1) / (p - 1) * W s))
  rw [integral_sub h123456 ((hint_rem 2).const_mul (2 * a / ((p - 1) * s) * W s)),
    integral_add h12345 ((hint_rem (p + 1)).const_mul ((p + 1) / (p - 1) * W s)),
    integral_add h1234 (hint_wdt.const_mul (a / ((p - 1) * s))),
    integral_sub h123 (hint_cross.const_mul 2),
    integral_sub h12 hint_dt2, integral_add hint_gφ hint_ou, hibp,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  dsimp only [W]; ring

/-- Exact similarity-time derivative of the global natural weighted energy
`naturalEnergy p a τ (w τ)`. -/
theorem hasDerivAt_naturalEnergy {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun τ ↦ naturalEnergy p a τ (w τ))
      (-(∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
        a / ((p - 1) * s) * (∫ y, w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) +
        (p + 1) / (p - 1) * Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          (∫ y, (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            gaussianWeight y) -
        2 * a / ((p - 1) * s) * Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          (∫ y, (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
            gaussianWeight y)) s := by
  intro w
  have hg1 : ∀ y : EuclideanSpace ℝ (Fin N),
      ∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) y = 0 := fun y ↦ by simp [gradient]
  have hloc := hasDerivAt_localEnergy hp x₀ hu (ψ := fun _ ↦ 1) contDiff_const
    ⟨1, zero_le_one, fun y ↦ ⟨by norm_num, by simp [hg1]⟩⟩ hs0 hsT
  have heq : (fun τ ↦ naturalEnergy p a τ (w τ)) =
      fun τ ↦ localEnergy p a τ (fun _ ↦ 1) (w τ) :=
    funext fun τ ↦ by rw [naturalEnergy_def, localEnergy_def]; simp
  rw [heq]
  refine hloc.congr_deriv ?_
  simp only [hg1, one_pow, mul_one, mul_zero, zero_mul, inner_zero_right]
  rw [integral_zero, mul_zero, sub_zero]

/-- Classical differential inequality for the similarity natural energy $E(w(s), s)$
(Lemma 2.2, `\label{lem22}`). -/
theorem exists_deriv_naturalEnergy_le {N : ℕ} {p a : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, 1 ≤ s → -Real.log T < s →
        let w := similarityTransform p a T x₀ u
        DifferentiableAt ℝ (fun τ ↦ naturalEnergy p a τ (w τ)) s ∧
        deriv (fun τ ↦ naturalEnergy p a τ (w τ)) s ≤
          -(1 / 2) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
          C / s ^ (a + 1) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
          C / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) +
          C * Real.exp (-s) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  obtain ⟨C₀, hC₀, hpot_eq⟩ := exists_scaled_potential_equiv_bounds hp a
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  have hMρ_pos : 0 < Mρ := by dsimp only [Mρ]; positivity
  let C : ℝ := max 1 (max ((a / (p - 1)) ^ 2 / 2)
    ((p + 1) / (p - 1) * C_sub * Mρ + 2 * |a| / (p - 1) * (C₀ + 1 / 2) +
      2 * |a| / (p - 1) * C₀ * Mρ))
  refine ⟨C, by dsimp only [C]; positivity, fun {T u} hu x₀ {s} hs1 hsT ↦ ?_⟩
  intro w
  have hs0 : 0 < s := by linarith
  have hder := hasDerivAt_naturalEnergy hp x₀ hu hs0 hsT
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]
  have hint_dt2 := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT
  have hint_wdt : Integrable (fun y ↦ w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) := by
    obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
    obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
    exact integrable_cont_gaussianWeight' (C := B ^ 2) (k := 1)
      ((contDiff_three_similarityTransform hp x₀ hu hsT).continuous.mul
        (contDiff_one_deriv_similarityTransform hp x₀ hu hs0 hsT).continuous) fun y ↦ by
        rw [abs_mul, pow_one]
        exact (mul_le_mul (hB_pt s ⟨le_rfl, le_rfl⟩ y).1
          (hB_pt s ⟨le_rfl, le_rfl⟩ y).2.2.2.2.2.1 (abs_nonneg _) hB.le).trans_eq (by ring)
  have hterm1 : a / ((p - 1) * s) * (∫ y, w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) ≤
      1 / 2 * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
      ((a / (p - 1)) ^ 2 / 2) / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_dt2.const_mul _) (hint_w2.const_mul _)]
    refine integral_mono (hint_wdt.const_mul _)
      ((hint_dt2.const_mul _).add (hint_w2.const_mul _)) fun y ↦ ?_
    have hsq : 0 ≤ 1 / 2 * (deriv (fun τ ↦ w τ y) s - a / ((p - 1) * s) * w s y) ^ 2 := by
      positivity
    have hid : 1 / 2 * (deriv (fun τ ↦ w τ y) s) ^ 2 +
        ((a / (p - 1)) ^ 2 / 2) / s ^ 2 * (w s y) ^ 2 -
        a / ((p - 1) * s) * (w s y * deriv (fun τ ↦ w τ y) s) =
        1 / 2 * (deriv (fun τ ↦ w τ y) s - a / ((p - 1) * s) * w s y) ^ 2 := by
      field_simp [hpm.ne', hs0.ne']; ring
    have hpt : a / ((p - 1) * s) * (w s y * deriv (fun τ ↦ w τ y) s) ≤
        1 / 2 * (deriv (fun τ ↦ w τ y) s) ^ 2 + ((a / (p - 1)) ^ 2 / 2) / s ^ 2 * (w s y) ^ 2 := by
      linarith
    have hg := (gaussianWeight_pos y).le
    calc a / ((p - 1) * s) * (w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y)
        = (a / ((p - 1) * s) * (w s y * deriv (fun τ ↦ w τ y) s)) * gaussianWeight y := by ring
      _ ≤ (1 / 2 * (deriv (fun τ ↦ w τ y) s) ^ 2 +
          ((a / (p - 1)) ^ 2 / 2) / s ^ 2 * (w s y) ^ 2) * gaussianWeight y :=
          mul_le_mul_of_nonneg_right hpt hg
      _ = _ := by ring
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hterm2 : (p + 1) / (p - 1) * W *
      (∫ y, (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
        gaussianWeight y) ≤
      ((p + 1) / (p - 1) * C_sub * Mρ) * Real.exp (-s) +
      ((p + 1) / (p - 1) * C_sub) / s ^ (a + 1) *
        (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) := by
    have hcoeff : 0 ≤ (p + 1) / (p - 1) := (div_pos hp1 hpm).le
    have hρ_int : ∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z ≤ Mρ := le_max_right 1 _
    have h_const2 : ((p + 1) / (p - 1) * C_sub) * Real.exp (-s) *
        (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤
        ((p + 1) / (p - 1) * C_sub * Mρ) * Real.exp (-s) := by
      have := mul_le_mul_of_nonneg_left hρ_int
        (by positivity : 0 ≤ ((p + 1) / (p - 1) * C_sub) * Real.exp (-s))
      linarith
    have hmono2 : ∫ y, (p + 1) / (p - 1) * W *
        ((potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          gaussianWeight y) ≤
        ((p + 1) / (p - 1) * C_sub) * Real.exp (-s) *
          (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) +
        ((p + 1) / (p - 1) * C_sub) / s ^ (a + 1) *
          (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) := by
      rw [← integral_const_mul (μ := volume) (((p + 1) / (p - 1) * C_sub) * Real.exp (-s)),
        ← integral_const_mul (μ := volume) (((p + 1) / (p - 1) * C_sub) / s ^ (a + 1)),
        ← integral_add (integrable_gaussianWeight.const_mul _) (hint_nl.const_mul _)]
      refine integral_mono
        ((integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT).const_mul _)
        ((integrable_gaussianWeight.const_mul _).add (hint_nl.const_mul _)) fun y ↦ ?_
      have h1 : W * (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) ≤
          C_sub * Real.exp (-s) + C_sub / s ^ (a + 1) * |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hW_nn).trans (hsub_bd s hs1 (w s y))
      have h2 := mul_le_mul_of_nonneg_left h1 hcoeff
      have h3 := mul_le_mul_of_nonneg_right h2 (gaussianWeight_pos y).le
      linarith [show (p + 1) / (p - 1) * W *
          ((potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            gaussianWeight y) =
          (p + 1) / (p - 1) * (W * (potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1))) *
            gaussianWeight y by ring,
        show (p + 1) / (p - 1) * (C_sub * Real.exp (-s) + C_sub / s ^ (a + 1) *
            |w s y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) *
            gaussianWeight y =
          ((p + 1) / (p - 1) * C_sub) * Real.exp (-s) * gaussianWeight y +
          ((p + 1) / (p - 1) * C_sub) / s ^ (a + 1) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) by ring]
    rw [← integral_const_mul (μ := volume) ((p + 1) / (p - 1) * W)]
    linarith [hmono2, h_const2]
  have hterm3 : -(2 * a / ((p - 1) * s) * W *
      (∫ y, (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
        gaussianWeight y)) ≤
      (2 * |a| / (p - 1) * (C₀ + 1 / 2)) / s ^ (a + 1) *
        (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
      (2 * |a| / (p - 1) * C₀) * Mρ * Real.exp (-s) := by
    rw [← integral_const_mul, ← integral_neg]
    have hrem2_int : Integrable (fun y ↦ -(2 * a / ((p - 1) * s) * W *
        ((potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
          gaussianWeight y))) := by
      obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
      obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
      let Umax : ℝ := |scalingPhi p a s| * B
      obtain ⟨MF, hMF⟩ := (isCompact_Icc (a := -Umax) (b := Umax)).exists_bound_of_continuousOn
        (((continuous_potential hp a).sub ((continuous_id.mul
          (continuous_nonlinearity hp a)).div_const 2)).continuousOn)
      have hint_base : Integrable (fun z ↦ (2 * a / ((p - 1) * s) * W *
          (potential p a (scalingPhi p a s * w s z) -
            scalingPhi p a s * w s z * nonlinearity p a (scalingPhi p a s * w s z) / 2)) *
          gaussianWeight z) :=
        integrable_cont_gaussianWeight' (C := 2 * |a| / ((p - 1) * s) * W * max 1 MF) (k := 0)
          (continuous_const.mul (((continuous_potential hp a).comp (continuous_const.mul
            (contDiff_three_similarityTransform hp x₀ hu hsT).continuous)).sub
            (((continuous_const.mul
                (contDiff_three_similarityTransform hp x₀ hu hsT).continuous).mul
              ((continuous_nonlinearity hp a).comp (continuous_const.mul
                (contDiff_three_similarityTransform hp x₀ hu hsT).continuous))).div_const 2)))
          fun z ↦ by
            rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_mul, abs_of_pos hpm, abs_of_pos hs0, abs_of_nonneg hW_nn, pow_zero]
            have hmem : scalingPhi p a s * w s z ∈ Icc (-Umax) Umax := abs_le.mp (by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hB_pt s ⟨le_rfl, le_rfl⟩ z).1 (abs_nonneg _))
            have hmf : 2 * |a| / ((p - 1) * s) * W * |potential p a (scalingPhi p a s * w s z) -
                scalingPhi p a s * w s z * nonlinearity p a (scalingPhi p a s * w s z) / 2| ≤
                2 * |a| / ((p - 1) * s) * W * max 1 MF :=
              mul_le_mul_of_nonneg_left
                ((Real.norm_eq_abs _ ▸ hMF _ hmem).trans (le_max_right _ _)) (by positivity)
            exact hmf.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
      exact (hint_base.neg).congr (ae_of_all _ fun z ↦ by
        change -(2 * a / ((p - 1) * s) * W *
            (potential p a (scalingPhi p a s * w s z) -
              scalingPhi p a s * w s z * nonlinearity p a (scalingPhi p a s * w s z) / 2) *
            gaussianWeight z) = _
        ring)
    have hMρ_ge1 : 1 ≤ Mρ := le_max_left 1 _
    have hρ_int : ∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z ≤ Mρ := le_max_right 1 _
    have h_const_term : (2 * |a| / (p - 1) * C₀) * Real.exp (-s) *
        (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤
        (2 * |a| / (p - 1) * C₀) * Mρ * Real.exp (-s) := by
      have := mul_le_mul_of_nonneg_left hρ_int
        (by positivity : 0 ≤ (2 * |a| / (p - 1) * C₀) * Real.exp (-s))
      linarith
    have hmono : ∫ y, -(2 * a / ((p - 1) * s) * W *
        ((potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
          gaussianWeight y)) ≤
        (2 * |a| / (p - 1) * (C₀ + 1 / 2)) / s ^ (a + 1) *
          (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
        (2 * |a| / (p - 1) * C₀) * Real.exp (-s) *
          (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_nl.const_mul _) (integrable_gaussianWeight.const_mul _)]
      refine integral_mono hrem2_int
        ((hint_nl.const_mul _).add (integrable_gaussianWeight.const_mul _)) fun y ↦ ?_
      let U := scalingPhi p a s * w s y
      have hUf : 0 ≤ U * nonlinearity p a U := mul_nonlinearity_nonneg p a U
      have hF_nn : 0 ≤ potential p a U := potential_nonneg p a U
      have hF_hi : W * potential p a U ≤ C₀ * Real.exp (-s) +
          C₀ * (s ^ (-a) * |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) :=
        (hpot_eq s hs1 (w s y)).2
      have hW_pos : 0 < W := by dsimp only [W]; positivity
      have habs : W * |potential p a U - U * nonlinearity p a U / 2| ≤
          W * potential p a U + 1 / 2 * (W * (U * nonlinearity p a U)) := by
        rw [← abs_of_pos hW_pos, ← abs_mul, abs_of_pos hW_pos]
        have h_eq : W * (potential p a U - U * nonlinearity p a U / 2) =
            W * potential p a U - 1 / 2 * (W * (U * nonlinearity p a U)) := by ring
        rw [h_eq]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (mul_nonneg hW_pos.le hF_nn),
          abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hW_pos.le hUf))]
      have hsc := scaling_nonlinearity_identity hp a hs0 (w s y)
      have hs_pow : s ^ (-a) / s = (s ^ (a + 1))⁻¹ := by
        rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le, div_eq_mul_inv, mul_inv]
      have hF_hi' : W * potential p a U ≤ C₀ * (W * (U * nonlinearity p a U)) +
          C₀ * Real.exp (-s) := by
        dsimp only [W, U] at hF_hi hsc ⊢
        calc (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
              potential p a (scalingPhi p a s * w s y)
            ≤ C₀ * Real.exp (-s) + C₀ * (s ^ (-a) * |w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) := hF_hi
          _ = C₀ * ((Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
                (scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y))) +
              C₀ * Real.exp (-s) := by rw [hsc]; ring
      have hpt_bound : -(2 * a / ((p - 1) * s) * W *
          (potential p a U - U * nonlinearity p a U / 2)) ≤
          (2 * |a| / (p - 1) * (C₀ + 1 / 2)) / s ^ (a + 1) *
            (|w s y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) +
          (2 * |a| / (p - 1) * C₀) * Real.exp (-s) := by
        have h1 : -(2 * a / ((p - 1) * s) * W * (potential p a U - U * nonlinearity p a U / 2)) ≤
            |2 * a / ((p - 1) * s) * W * (potential p a U - U * nonlinearity p a U / 2)| :=
          neg_le_abs _
        have h2 : |2 * a / ((p - 1) * s) * W * (potential p a U - U * nonlinearity p a U / 2)| =
            2 * |a| / ((p - 1) * s) * (W * |potential p a U - U * nonlinearity p a U / 2|) := by
          rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_mul, abs_of_pos hpm, abs_of_pos hs0, abs_of_nonneg hW_nn]; ring
        have h4 : 2 * |a| / ((p - 1) * s) * (C₀ * Real.exp (-s)) ≤
            (2 * |a| / (p - 1) * C₀) * Real.exp (-s) := by
          have heq4 : 2 * |a| / ((p - 1) * s) * (C₀ * Real.exp (-s)) =
              ((2 * |a| / (p - 1) * C₀) * Real.exp (-s)) / s := by
            field_simp [hpm.ne', hs0.ne']
          rw [heq4]
          exact div_le_self (by positivity) hs1
        have h5 : 2 * |a| / ((p - 1) * s) * ((C₀ + 1 / 2) * (W * (U * nonlinearity p a U))) =
            (2 * |a| / (p - 1) * (C₀ + 1 / 2)) / s ^ (a + 1) *
              (|w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) := by
          dsimp only [W, U] at hsc ⊢
          rw [hsc]
          calc 2 * |a| / ((p - 1) * s) * ((C₀ + 1 / 2) *
                (s ^ (-a) * |w s y| ^ (p + 1) *
                  (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a))
              = (2 * |a| / (p - 1) * (C₀ + 1 / 2)) * (s ^ (-a) / s) *
                  (|w s y| ^ (p + 1) *
                    (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) := by
                  field_simp [hpm.ne', hs0.ne']
            _ = _ := by rw [hs_pow, ← div_eq_mul_inv]
        have h_comb : W * potential p a U + 1 / 2 * (W * (U * nonlinearity p a U)) ≤
            (C₀ + 1 / 2) * (W * (U * nonlinearity p a U)) + C₀ * Real.exp (-s) := by linarith
        have h3' := mul_le_mul_of_nonneg_left (habs.trans h_comb)
          (by positivity : 0 ≤ 2 * |a| / ((p - 1) * s))
        rw [mul_add] at h3'
        linarith
      have hm := mul_le_mul_of_nonneg_right hpt_bound (gaussianWeight_pos y).le
      linarith [show -(2 * a / ((p - 1) * s) * W * ((potential p a U - U * nonlinearity p a U / 2) *
          gaussianWeight y)) = -(2 * a / ((p - 1) * s) * W *
          (potential p a U - U * nonlinearity p a U / 2)) * gaussianWeight y by ring]
    linarith [hmono, h_const_term]
  dsimp only [W] at hterm2 hterm3
  have hre_eq : -(∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
      a / ((p - 1) * s) * (∫ y, w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) +
      (p + 1) / (p - 1) * (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
        (∫ y, (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          gaussianWeight y) -
      2 * a / ((p - 1) * s) * (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
        (∫ y, (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
          gaussianWeight y) ≤
      -(1 / 2) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
        C / s ^ (a + 1) * (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
        C / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) +
        C * Real.exp (-s) := by
    have hC1 : (a / (p - 1)) ^ 2 / 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC2 : (p + 1) / (p - 1) * C_sub + 2 * |a| / (p - 1) * (C₀ + 1 / 2) ≤ C := by
      have h1 : (p + 1) / (p - 1) * C_sub ≤ (p + 1) / (p - 1) * C_sub * Mρ :=
        le_mul_of_one_le_right (by positivity) (le_max_left 1 _)
      have h2 : (p + 1) / (p - 1) * C_sub * Mρ + 2 * |a| / (p - 1) * (C₀ + 1 / 2) +
          2 * |a| / (p - 1) * C₀ * Mρ ≤ C :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith [show 0 ≤ 2 * |a| / (p - 1) * C₀ * Mρ by positivity]
    have hC3 : (p + 1) / (p - 1) * C_sub * Mρ + 2 * |a| / (p - 1) * C₀ * Mρ ≤ C := by
      have h2 : (p + 1) / (p - 1) * C_sub * Mρ + 2 * |a| / (p - 1) * (C₀ + 1 / 2) +
          2 * |a| / (p - 1) * C₀ * Mρ ≤ C :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith [show 0 ≤ 2 * |a| / (p - 1) * (C₀ + 1 / 2) by positivity]
    have hnl_nn : 0 ≤ ∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y :=
      integral_nonneg fun y ↦ by
        have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := by
          rw [← mul_pow]; exact (log_two_add_sq_pos'' _).le
        have := gaussianWeight_pos y; positivity
    have hw2_nn : 0 ≤ ∫ y, (w s y) ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hnl_le : ((p + 1) / (p - 1) * C_sub + 2 * |a| / (p - 1) * (C₀ + 1 / 2)) / s ^ (a + 1) *
          (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) ≤
        C / s ^ (a + 1) * (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hC2 (Real.rpow_nonneg hs0.le _)) hnl_nn
    have hw2_le : ((a / (p - 1)) ^ 2 / 2) / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) ≤
        C / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC1 (sq_nonneg s)) hw2_nn
    have hexp_le : ((p + 1) / (p - 1) * C_sub * Mρ + 2 * |a| / (p - 1) * C₀ * Mρ) *
        Real.exp (-s) ≤ C * Real.exp (-s) :=
      mul_le_mul_of_nonneg_right hC3 (Real.exp_pos (-s)).le
    calc -(∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
          a / ((p - 1) * s) * (∫ y, w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) +
          (p + 1) / (p - 1) * (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
            (∫ y, (potential p a (scalingPhi p a s * w s y) -
              scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
              gaussianWeight y) -
          2 * a / ((p - 1) * s) * (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
            (∫ y, (potential p a (scalingPhi p a s * w s y) -
              scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
              gaussianWeight y)
        ≤ -(∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
            (1 / 2 * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
              ((a / (p - 1)) ^ 2 / 2) / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y)) +
            (((p + 1) / (p - 1) * C_sub * Mρ) * Real.exp (-s) +
              ((p + 1) / (p - 1) * C_sub) / s ^ (a + 1) *
                (∫ y, |w s y| ^ (p + 1) *
                  (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y)) +
            ((2 * |a| / (p - 1) * (C₀ + 1 / 2)) / s ^ (a + 1) *
              (∫ y, |w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
              (2 * |a| / (p - 1) * C₀) * Mρ * Real.exp (-s)) := by
            linarith [hterm1, hterm2, hterm3]
      _ = -(1 / 2) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
            ((p + 1) / (p - 1) * C_sub + 2 * |a| / (p - 1) * (C₀ + 1 / 2)) / s ^ (a + 1) *
              (∫ y, |w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
            ((a / (p - 1)) ^ 2 / 2) / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) +
            ((p + 1) / (p - 1) * C_sub * Mρ + 2 * |a| / (p - 1) * C₀ * Mρ) *
              Real.exp (-s) := by ring
      _ ≤ _ := by linarith [hnl_le, hw2_le, hexp_le]
  dsimp only [w] at hre_eq ⊢
  rw [← mul_assoc ((p + 1) / (p - 1)), ← mul_assoc (2 * a / ((p - 1) * s))] at hre_eq
  exact hre_eq

/-- Exact similarity-time derivative of the auxiliary weighted quadratic functional
$J(w(s), s) = -\frac{1}{2s} \int w^2 \rho\,dy$ (`\eqref{j2}`). -/
theorem hasDerivAt_quadraticFunctional {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun τ ↦ quadraticFunctional τ (w τ))
      (1 / s * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
        1 / ((p - 1) * s) * (∫ y, (w s y) ^ 2 * gaussianWeight y) -
        1 / s ^ (a + 1) * (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
        1 / (2 * s ^ 2) * (1 - 2 * a / (p - 1)) * ∫ y, (w s y) ^ 2 * gaussianWeight y) s := by
  intro w
  have hpm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hs_ne : s ≠ 0 := hs0.ne'
  have hcoef : HasDerivAt (fun τ : ℝ ↦ -(1 / (2 * τ))) (1 / (2 * s ^ 2)) s := by
    have hd : HasDerivAt (fun τ : ℝ ↦ -(1 / 2 : ℝ) * τ⁻¹) (-(1 / 2 : ℝ) * (-1 / s ^ 2)) s := by
      simpa using ((hasDerivAt_id s).inv hs_ne).const_mul (-(1 / 2 : ℝ))
    have heq_fn : (fun τ : ℝ ↦ -(1 / 2 : ℝ) * τ⁻¹) =ᶠ[𝓝 s] fun τ ↦ -(1 / (2 * τ)) :=
      Eventually.of_forall fun τ ↦ by ring
    refine (hd.congr_of_eventuallyEq heq_fn.symm).congr_deriv ?_
    field_simp [hs_ne]
  have hint := hasDerivAt_integral_sq_mul_gaussianWeight hp x₀ hu hs0 hsT
  have heq : (fun τ ↦ quadraticFunctional τ (w τ)) =
      fun τ ↦ -(1 / (2 * τ)) * ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
    funext fun τ ↦ quadraticFunctional_def τ (w τ)
  rw [heq]
  refine (hcoef.mul hint).congr_deriv ?_
  rw [integral_mul_deriv_similarityTransform_gaussianWeight_eq hp x₀ hu hs0 hsT]
  have hs_pow : 1 / s * s ^ (-a) = 1 / s ^ (a + 1) := by
    rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]; field_simp [hs_ne]
  calc 1 / (2 * s ^ 2) * (∫ y, (w s y) ^ 2 * gaussianWeight y) +
      -(1 / (2 * s)) * (2 * (-(∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
        1 / (p - 1) * (1 - a / s) * (∫ y, (w s y) ^ 2 * gaussianWeight y) +
        s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y))
      = 1 / s * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
        1 / ((p - 1) * s) * (∫ y, (w s y) ^ 2 * gaussianWeight y) -
        (1 / s * s ^ (-a)) * (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
        1 / (2 * s ^ 2) * (1 - 2 * a / (p - 1)) * ∫ y, (w s y) ^ 2 * gaussianWeight y := by
        field_simp [hpm, hs_ne]; ring
    _ = _ := by rw [hs_pow]

/-- Classical differential inequality for the auxiliary quadratic functional $J(w(s), s)$
(Lemma 2.3, `\label{LemJ_0}`). -/
theorem exists_deriv_quadraticFunctional_le {N : ℕ} {p a : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, 1 ≤ s → -Real.log T < s →
        let w := similarityTransform p a T x₀ u
        DifferentiableAt ℝ (fun τ ↦ quadraticFunctional τ (w τ)) s ∧
        deriv (fun τ ↦ quadraticFunctional τ (w τ)) s ≤
          (p + 3) / (2 * s) * naturalEnergy p a s (w s) -
          (p - 1) / (4 * s) * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
          1 / (4 * s) * (∫ y, (w s y) ^ 2 * gaussianWeight y) -
          (p - 1) / (2 * (p + 1) * s ^ (a + 1)) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
          C / s ^ (a + 2) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
          C / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) +
          C * Real.exp (-s) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  have hMρ_pos : 0 < Mρ := by dsimp only [Mρ]; positivity
  let C : ℝ := max 1 (max ((p + 3) / 2 * C_sub * Mρ) (|1 - 2 * a / (p - 1)| / 2))
  refine ⟨C, by dsimp only [C]; positivity, fun {T u} hu x₀ {s} hs1 hsT ↦ ?_⟩
  intro w
  have hs0 : 0 < s := by linarith
  have hder := hasDerivAt_quadraticFunctional hp x₀ hu hs0 hsT
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]
  have hint_gw2 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hint_F := integrable_potential_gaussianWeight hp x₀ hu hs0 hsT
  have hint_rem := integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT
  have hE_split : naturalEnergy p a s (w s) =
      1 / 2 * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
      1 / (2 * (p - 1)) * (∫ y, (w s y) ^ 2 * gaussianWeight y) -
      1 / (p + 1) * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) -
      W * ∫ y, (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
        gaussianWeight y := by
    rw [naturalEnergy_def]
    have hpt : ∀ y, (1 / 2 * ‖∇ (w s) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s y) ^ 2 -
        W * potential p a (scalingPhi p a s * w s y)) * gaussianWeight y =
        (1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y)) -
          (1 / (p + 1) * s ^ (-a)) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) -
          W * ((potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            gaussianWeight y) := fun y ↦ by
      have hsc := scaling_nonlinearity_identity hp a hs0 (w s y)
      dsimp only [W] at hsc ⊢
      calc (1 / 2 * ‖∇ (w s) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s y) ^ 2 -
            (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
              potential p a (scalingPhi p a s * w s y)) * gaussianWeight y
          = (1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
              1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y)) -
              1 / (p + 1) * ((Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
                (scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y))) *
                gaussianWeight y -
              (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
        ((potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            gaussianWeight y) := by field_simp [hp1.ne']; ring
        _ = _ := by rw [hsc]; ring
    dsimp only [W] at hpt ⊢
    rw [integral_congr_ae (ae_of_all _ hpt)]
    have h12 : Integrable (fun y ↦ 1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
        1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y)) :=
      (hint_gw2.const_mul _).add (hint_w2.const_mul _)
    have h123 : Integrable (fun y ↦ (1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
        1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y)) -
        (1 / (p + 1) * s ^ (-a)) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y)) :=
      h12.sub (hint_nl.const_mul _)
    have hs1 := integral_sub h123 (hint_rem.const_mul W)
    have hlhs1 : (∫ y, ((1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y)) -
          (1 / (p + 1) * s ^ (-a)) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) -
          W * ((potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            gaussianWeight y))) =
        (∫ y, ((1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y)) -
          (1 / (p + 1) * s ^ (-a)) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y))) -
        ∫ y, W * ((potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          gaussianWeight y) := by convert hs1 using 1
    have hs2 := integral_sub h12 (hint_nl.const_mul (1 / (p + 1) * s ^ (-a)))
    have ha3 := integral_add (hint_gw2.const_mul (1 / 2 : ℝ))
      (hint_w2.const_mul (1 / (2 * (p - 1))))
    have hlhs2 : (∫ y, ((1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y)) -
          (1 / (p + 1) * s ^ (-a)) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y))) =
        (∫ y, (1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y))) -
        ∫ y, (1 / (p + 1) * s ^ (-a)) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) := by
      convert hs2 using 1
    have hlhs3 : (∫ y, (1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y))) =
        (∫ y, 1 / 2 * (‖∇ (w s) y‖ ^ 2 * gaussianWeight y)) +
        ∫ y, 1 / (2 * (p - 1)) * ((w s y) ^ 2 * gaussianWeight y) := by
      convert ha3 using 1
    rw [hlhs1, hlhs2, hlhs3]
    rw [integral_const_mul (μ := volume) (1 / 2 : ℝ),
      integral_const_mul (μ := volume) (1 / (2 * (p - 1))),
      integral_const_mul (μ := volume) (1 / (p + 1) * s ^ (-a)),
      integral_const_mul (μ := volume) W]
  have hid : 1 / s * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) +
      1 / ((p - 1) * s) * (∫ y, (w s y) ^ 2 * gaussianWeight y) -
      1 / s ^ (a + 1) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) =
      (p + 3) / (2 * s) * naturalEnergy p a s (w s) -
      (p - 1) / (4 * s) * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
      1 / (4 * s) * (∫ y, (w s y) ^ 2 * gaussianWeight y) -
      (p - 1) / (2 * (p + 1) * s ^ (a + 1)) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
      (p + 3) / (2 * s) * W * ∫ y, (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
        gaussianWeight y := by
    rw [hE_split]
    have hs_pow : s ^ (-a) / s = 1 / s ^ (a + 1) := by
      rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]; field_simp [hs0.ne']
    have h1 : (p + 3) / (2 * s) * (-(1 / (p + 1) * s ^ (-a))) -
        (p - 1) / (2 * (p + 1) * s ^ (a + 1)) = -(1 / s ^ (a + 1)) := by
      calc (p + 3) / (2 * s) * (-(1 / (p + 1) * s ^ (-a))) -
            (p - 1) / (2 * (p + 1) * s ^ (a + 1))
          = -(p + 3) / (2 * (p + 1)) * (s ^ (-a) / s) -
              (p - 1) / (2 * (p + 1)) * (1 / s ^ (a + 1)) := by
              field_simp [hp1.ne', hs0.ne']
        _ = -(2 * (p + 1)) / (2 * (p + 1)) * (1 / s ^ (a + 1)) := by rw [hs_pow]; ring
        _ = _ := by field_simp [hp1.ne', hs0.ne']
    have h2 : (p + 3) / (2 * s) * (1 / (2 * (p - 1))) - 1 / (4 * s) = 1 / ((p - 1) * s) := by
      field_simp [hpm.ne', hs0.ne']; ring
    have h3 : (p + 3) / (2 * s) * (1 / 2) - (p - 1) / (4 * s) = 1 / s := by
      field_simp [hs0.ne']; ring
    set I_gw := ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y
    set I_w := ∫ y, (w s y) ^ 2 * gaussianWeight y
    set I_nl := ∫ y, |w s y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y
    set I_rem := ∫ y, (potential p a (scalingPhi p a s * w s y) -
      scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
      gaussianWeight y
    calc 1 / s * I_gw + 1 / ((p - 1) * s) * I_w - 1 / s ^ (a + 1) * I_nl
        = ((p + 3) / (2 * s) * (1 / 2) - (p - 1) / (4 * s)) * I_gw +
            ((p + 3) / (2 * s) * (1 / (2 * (p - 1))) - 1 / (4 * s)) * I_w +
            ((p + 3) / (2 * s) * (-(1 / (p + 1) * s ^ (-a))) -
              (p - 1) / (2 * (p + 1) * s ^ (a + 1))) * I_nl := by
            rw [h1, h2, h3]; ring
      _ = _ := by dsimp only [W]; ring
  have h_rem_bd : (p + 3) / (2 * s) * W *
      (∫ y, (potential p a (scalingPhi p a s * w s y) -
        scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
        gaussianWeight y) ≤
      C / s ^ (a + 2) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
      C * Real.exp (-s) := by
    have hcoeff : 0 ≤ (p + 3) / (2 * s) * W := by positivity
    rw [← integral_const_mul (μ := volume) ((p + 3) / (2 * s) * W),
      ← integral_const_mul (μ := volume) (C / s ^ (a + 2))]
    have h_const_c : (∫ z : EuclideanSpace ℝ (Fin N), (C * Real.exp (-s)) * gaussianWeight z) ≤
        C * Mρ * Real.exp (-s) := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)).trans_eq (by ring)
    have hC_ge1 : (p + 3) / 2 * C_sub * Mρ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hρ_bd : ∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z ≤ Mρ := le_max_right 1 _
    have h_fin_c : (C * Real.exp (-s)) * (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤
        C * Real.exp (-s) * Mρ :=
      mul_le_mul_of_nonneg_left hρ_bd (by positivity)
    have h_const_rem : ((p + 3) / (2 * s) * C_sub) * Real.exp (-s) *
        (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤ C * Real.exp (-s) := by
      have h1 : (p + 3) / (2 * s) * C_sub ≤ (p + 3) / 2 * C_sub := by
        rw [show (p + 3) / (2 * s) * C_sub = ((p + 3) / 2 * C_sub) / s by ring]
        exact div_le_self (by positivity) hs1
      have h2 := mul_le_mul h1 hρ_bd integral_gaussianWeight_pos.le (by positivity)
      have h3 : (p + 3) / 2 * C_sub * Mρ ≤ C := hC_ge1
      nlinarith [Real.exp_pos (-s)]
    have hmono : ∫ y, (p + 3) / (2 * s) * W *
          ((potential p a (scalingPhi p a s * w s y) -
            scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
            gaussianWeight y) ≤
        (∫ y, C / s ^ (a + 2) * (|w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y)) +
        ((p + 3) / (2 * s) * C_sub) * Real.exp (-s) *
          (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) := by
      have h_rhs_eq : (∫ y, C / s ^ (a + 2) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y)) +
          ((p + 3) / (2 * s) * C_sub) * Real.exp (-s) *
            (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) =
          ∫ y, C / s ^ (a + 2) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
          ((p + 3) / (2 * s) * C_sub) * Real.exp (-s) * gaussianWeight y := by
        rw [← integral_const_mul (μ := volume) (((p + 3) / (2 * s) * C_sub) * Real.exp (-s)),
          integral_add (hint_nl.const_mul _) (integrable_gaussianWeight.const_mul _)]
      rw [h_rhs_eq]
      refine integral_mono (hint_rem.const_mul _)
        ((hint_nl.const_mul _).add (integrable_gaussianWeight.const_mul _)) fun y ↦ ?_
      have h1 := (le_abs_self (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)))
      have h1' := mul_le_mul_of_nonneg_left h1 hW_nn
      have h1'' := h1'.trans (hsub_bd s hs1 (w s y))
      have hs_a2 : 1 / (s * s ^ (a + 1)) = 1 / s ^ (a + 2) := by
        congr 1
        calc s * s ^ (a + 1) = s ^ (1 : ℝ) * s ^ (a + 1) := by rw [Real.rpow_one]
          _ = s ^ (1 + (a + 1)) := (Real.rpow_add hs0 1 (a + 1)).symm
          _ = s ^ (a + 2) := by congr 1; ring
      have h1M : 1 ≤ Mρ := le_max_left 1 _
      have hnl_y : 0 ≤ |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a := by
        have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := by
          rw [← mul_pow]; exact (log_two_add_sq_pos'' _).le
        positivity
      have ht2 : (p + 3) / (2 * s) * (C_sub / s ^ (a + 1) * |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) ≤
          C / s ^ (a + 2) * (|w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) := by
        have h_c_le : (p + 3) / 2 * C_sub ≤ C :=
          (le_mul_of_one_le_right (by positivity) h1M).trans hC_ge1
        have hcs : ((p + 3) / 2 * C_sub) / s ^ (a + 2) ≤ C / s ^ (a + 2) :=
          div_le_div_of_nonneg_right h_c_le (Real.rpow_nonneg hs0.le _)
        calc (p + 3) / (2 * s) * (C_sub / s ^ (a + 1) * |w s y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a)
            = ((p + 3) / 2 * C_sub) * (1 / (s * s ^ (a + 1))) *
              (|w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) := by ring
          _ = ((p + 3) / 2 * C_sub) / s ^ (a + 2) *
              (|w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a) := by
              rw [hs_a2]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcs hnl_y
      have hmul1 := mul_le_mul_of_nonneg_left h1'' (by positivity : 0 ≤ (p + 3) / (2 * s))
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (gaussianWeight_pos y).le
      have hmul3 := mul_le_mul_of_nonneg_right ht2 (gaussianWeight_pos y).le
      linarith [show (p + 3) / (2 * s) * W *
        ((potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
          gaussianWeight y) =
        (p + 3) / (2 * s) * (W * (potential p a (scalingPhi p a s * w s y) -
          scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1))) *
          gaussianWeight y by ring]
    linarith
  have hw2_bd : 1 / (2 * s ^ 2) * (1 - 2 * a / (p - 1)) * (∫ y, (w s y) ^ 2 * gaussianWeight y) ≤
      C / s ^ 2 * ∫ y, (w s y) ^ 2 * gaussianWeight y := by
    have hw2_nn : 0 ≤ ∫ y, (w s y) ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hc : 1 / (2 * s ^ 2) * (1 - 2 * a / (p - 1)) ≤ C / s ^ 2 := by
      have h1 : 1 - 2 * a / (p - 1) ≤ |1 - 2 * a / (p - 1)| := le_abs_self _
      have h2 : |1 - 2 * a / (p - 1)| / 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      rw [show 1 / (2 * s ^ 2) * (1 - 2 * a / (p - 1)) = (1 - 2 * a / (p - 1)) / 2 / s ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
    exact mul_le_mul_of_nonneg_right hc hw2_nn
  linarith

end Papers.arxiv_2102_00768

end
