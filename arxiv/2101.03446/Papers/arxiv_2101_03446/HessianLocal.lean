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

public import Papers.arxiv_2101_03446.GlobalGrowthBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Local Second-Order Gradient Estimate Under a Lipschitz Hessian (Appendix D.1, Part 1)

Formalizes the second-order local error constants and the Lipschitz-Hessian gradient deviation
estimate (`thm:fx_hessian_estimate`) from Appendix D.1 (`\subsection{The Hessian of f is
Lipschitz}`, `.tex` lines 1914–1980) of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* `constC7Rep`, `constC8LamRep`, `constC8YRep`: repaired local error constants restoring the
  `σ` factor in `constC4Rep` / `constCAbsWVRep`, using `constCX` in Term 2 (`x_s - x_{t_n}`) and
  `constCWX` in Term 4 (`\wx_s - x_{t_n}`), and replacing the misnumbered `2 u C_6` (`L2022`) and
  `C_7` (`L2036`, `L2053`) with `2 u C_7^{rep}` and `C_8^{rep}`.
* **Lipschitz-Hessian gradient deviation estimate (`thm:fx_hessian_estimate`)**:
  `lpNorm_grad_arcX_sub_uldX_integral_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section HessianConstants

/-- Dimension scaling identity `(d : ℝ) ^ (-(1 / 2)) * (d : ℝ) = √(d : ℝ)` for all `d : ℕ`
(including `d = 0`). -/
lemma natCast_rpow_neg_half_mul_self (d : ℕ) :
    (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) = √(d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hd_pos.ne']
    congr 1; norm_num

/-- Repaired constant `C_7^{rep}` for `thm:fx_hessian_estimate` (`L1931–1932`):
restores `constC4Rep` / `constCAbsWVRep` (retaining `σ`), uses `constCX` on `x_s - x_{t_n}` in
Term 2 (`L1954`), and uses `constCWX` on `\wx_s - x_{t_n}` in Term 4
(`grad_arcX_sub_uldX_integral_expansion`). -/
noncomputable def constC7Rep (d : ℕ) (γ u M M₂ h : ℝ) : ℝ :=
  M₂ * ((1 / 6) * constC3 d 4 γ u M h * constCAbsWVRep d 4 γ u M h +
      (4 / 35) * constC4Rep d 4 γ u M h * constCX d 4 u +
      (1 / 6) * sigmaVal γ u * constCWX d 4 γ u M h * constCK d 4) +
    M * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((8 / 105) * γ * constC4Rep d 2 γ u M h +
      (1 / 6) * γ * sigmaVal γ u * constCK d 2 +
      (1 / 24) * u * M * constC3 d 2 γ u M h * h)

/-- Repaired constant `C_8^{rep}(λ)` for `thm:second_local_estimate` (`L1989`). -/
noncomputable def constC8LamRep (d : ℕ) (γ u M M₂ lam h : ℝ) : ℝ :=
  u * constC7Rep d γ u M M₂ h +
    (γ - lam) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((4 / 35) * γ ^ 2 * constC2 d 2 γ u M h + (1 / 6) * u * M * constC3 d 2 γ u M h +
        (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 24) * γ * u * M * constC3 d 2 γ u M h * h)

/-- Repaired constant `C_8^{rep}` for `thm:second_local_estimate_y` (`L2022`, replacing the
misnumbered `2 u C_6` with `2 u C_7^{rep}`). -/
noncomputable def constC8YRep (d : ℕ) (γ u M M₂ h : ℝ) : ℝ :=
  2 * u * constC7Rep d γ u M M₂ h +
    (1 / 6) * γ * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
      (γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
        γ ^ 2 * sigmaVal γ u * constCK d 2 +
        (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h)

lemma constC7Rep_def (d : ℕ) (γ u M M₂ h : ℝ) :
    constC7Rep d γ u M M₂ h =
      M₂ * ((1 / 6) * constC3 d 4 γ u M h * constCAbsWVRep d 4 γ u M h +
          (4 / 35) * constC4Rep d 4 γ u M h * constCX d 4 u +
          (1 / 6) * sigmaVal γ u * constCWX d 4 γ u M h * constCK d 4) +
        M * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((8 / 105) * γ * constC4Rep d 2 γ u M h +
          (1 / 6) * γ * sigmaVal γ u * constCK d 2 +
          (1 / 24) * u * M * constC3 d 2 γ u M h * h) := rfl

lemma constC8LamRep_def (d : ℕ) (γ u M M₂ lam h : ℝ) :
    constC8LamRep d γ u M M₂ lam h =
      u * constC7Rep d γ u M M₂ h +
        (γ - lam) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((4 / 35) * γ ^ 2 * constC2 d 2 γ u M h + (1 / 6) * u * M * constC3 d 2 γ u M h +
            (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d 2 +
            (1 / 24) * γ * u * M * constC3 d 2 γ u M h * h) := rfl

lemma constC8YRep_def (d : ℕ) (γ u M M₂ h : ℝ) :
    constC8YRep d γ u M M₂ h =
      2 * u * constC7Rep d γ u M M₂ h +
        (1 / 6) * γ * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          (γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
            γ ^ 2 * sigmaVal γ u * constCK d 2 +
            (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h) := rfl

lemma constC7Rep_nonneg (d : ℕ) {γ u M M₂ h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hh : 0 ≤ h) :
    0 ≤ constC7Rep d γ u M M₂ h := by
  unfold constC7Rep
  have hC3_4 := constC3_nonneg d 4 hγ hu hM hh
  have hC3_2 := constC3_nonneg d 2 hγ hu hM hh
  have hC4_4 := constC4Rep_nonneg d 4 hγ hu hM hh
  have hC4_2 := constC4Rep_nonneg d 2 hγ hu hM hh
  have hAbsWV := constCAbsWVRep_nonneg d 4 hγ hu hM hh
  have hCX := constCX_nonneg d 4 (u := u)
  have hCWX := constCWX_nonneg d 4 hγ hu hM hh
  have hCK4 := constCK_nonneg d 4
  have hCK2 := constCK_nonneg d 2
  have hσ := sigmaVal_nonneg γ u
  have hd : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  positivity

lemma constC8LamRep_nonneg (d : ℕ) {γ u M M₂ lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hlam : lam ≤ γ) (hh : 0 ≤ h) :
    0 ≤ constC8LamRep d γ u M M₂ lam h := by
  unfold constC8LamRep
  have hC7 := constC7Rep_nonneg d hγ hu hM hM₂ hh
  have hC2 := constC2_nonneg d 2 hγ hu hM hh
  have hC3 := constC3_nonneg d 2 hγ hu hM hh
  have hCK := constCK_nonneg d 2
  have hσ := sigmaVal_nonneg γ u
  have hη : 0 ≤ γ - lam := sub_nonneg.mpr hlam
  have hd : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  positivity

lemma constC8YRep_nonneg (d : ℕ) {γ u M M₂ h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hh : 0 ≤ h) :
    0 ≤ constC8YRep d γ u M M₂ h := by
  unfold constC8YRep
  have hC7 := constC7Rep_nonneg d hγ hu hM hM₂ hh
  have hC2 := constC2_nonneg d 2 hγ hu hM hh
  have hC3 := constC3_nonneg d 2 hγ hu hM hh
  have hCK := constCK_nonneg d 2
  have hσ := sigmaVal_nonneg γ u
  have hd : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  positivity

lemma constC8LamRep_add_eta_le (d : ℕ) {γ u M M₂ lam h : ℝ}
    (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M) (hh : 0 ≤ h) :
    constC8LamRep d γ u M M₂ lam h + constC8LamRep d γ u M M₂ (etaVal γ lam) h ≤
      constC8YRep d γ u M M₂ h := by
  let a1 := u * constC7Rep d γ u M M₂ h
  let b1 := (d : ℝ) ^ (-(1 / 2 : ℝ)) *
    ((4 / 35) * γ ^ 2 * constC2 d 2 γ u M h + (1 / 6) * u * M * constC3 d 2 γ u M h +
      (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d 2 +
      (1 / 24) * γ * u * M * constC3 d 2 γ u M h * h)
  have hc1 : constC8LamRep d γ u M M₂ lam h = a1 + (γ - lam) * b1 := by
    dsimp [constC8LamRep, a1, b1]; ring
  have hc2 : constC8LamRep d γ u M M₂ (etaVal γ lam) h = a1 + (γ - etaVal γ lam) * b1 := by
    dsimp [constC8LamRep, a1, b1]; ring
  have hsum : (γ - lam) + (γ - etaVal γ lam) = γ := by rw [etaVal_def]; ring
  have hRHS : constC8YRep d γ u M M₂ h = 2 * a1 + γ * b1 +
      (11 / 210) * γ ^ 3 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * constC2 d 2 γ u M h := by
    dsimp [constC8YRep, a1, b1]; ring
  have hrem : 0 ≤ (11 / 210 : ℝ) * γ ^ 3 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * constC2 d 2 γ u M h := by
    have hc2_nn := constC2_nonneg d 2 hγ hu hM hh
    have hd : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
    positivity
  calc constC8LamRep d γ u M M₂ lam h + constC8LamRep d γ u M M₂ (etaVal γ lam) h
      = 2 * a1 + ((γ - lam) + (γ - etaVal γ lam)) * b1 := by rw [hc1, hc2]; ring
    _ = 2 * a1 + γ * b1 := by rw [hsum]
    _ ≤ 2 * a1 + γ * b1 +
          (11 / 210) * γ ^ 3 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * constC2 d 2 γ u M h :=
        le_add_of_nonneg_right hrem
    _ = constC8YRep d γ u M M₂ h := hRHS.symm

end HessianConstants

section HessianLocalEstimate

/-- Measurability of `brownianH (fun τ ↦ W τ ω) s t` for `s < t`. -/
lemma measurable_brownianH_of_lt {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hlt : s < t) :
    Measurable (fun ω ↦ brownianH (fun τ ↦ W τ ω) s t) := by
  let rPt : ℕ → ℕ → ℝ := fun N k ↦ s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
  let S : ℕ → Ω → Euc d := fun N ω ↦ (1 / (t - s)) •
    (((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
      ((W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)))
  have hwb : Measurable (fun ω ↦ W t ω - W s ω) :=
    (hW.measurable_eval t).sub (hW.measurable_eval s)
  have hSm : ∀ N, Measurable (S N) := fun N ↦ by
    have hterm : ∀ k ∈ Finset.range (N + 1), Measurable (fun ω ↦
        (W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)) := fun k _ ↦
      ((hW.measurable_eval (rPt N k)).sub (hW.measurable_eval s)).sub
        (hwb.const_smul ((rPt N k - s) / (t - s)))
    exact ((Finset.measurable_sum (Finset.range (N + 1)) hterm).const_smul
      ((t - s) / (N + 1 : ℝ))).const_smul (1 / (t - s))
  exact measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 fun ω ↦ by
    have hc : ContinuousOn (fun r ↦ (W r ω - W s ω) -
        ((r - s) / (t - s)) • (W t ω - W s ω)) (Icc s t) :=
      (((hW.continuous_path ω).sub continuous_const).sub
        (((continuous_id.sub continuous_const).div_const _).smul continuous_const)).continuousOn
    simpa only [S, brownianH_def, rPt] using
      (tendsto_riemannSum_integral hlt hc).const_smul (1 / (t - s)))

/-- Measurability of `brownianK (fun τ ↦ W τ ω) s t` for `s < t`. -/
lemma measurable_brownianK_of_lt {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hlt : s < t) :
    Measurable (fun ω ↦ brownianK (fun τ ↦ W τ ω) s t) := by
  let rPt : ℕ → ℕ → ℝ := fun N k ↦ s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
  let S : ℕ → Ω → Euc d := fun N ω ↦ (1 / (t - s) ^ 2) •
    (((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
      ((1 / 2 : ℝ) * (t - s) - (rPt N k - s)) •
        ((W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)))
  have hwb : Measurable (fun ω ↦ W t ω - W s ω) :=
    (hW.measurable_eval t).sub (hW.measurable_eval s)
  have hSm : ∀ N, Measurable (S N) := fun N ↦ by
    have hterm : ∀ k ∈ Finset.range (N + 1), Measurable (fun ω ↦
        ((1 / 2 : ℝ) * (t - s) - (rPt N k - s)) •
          ((W (rPt N k) ω - W s ω) -
            ((rPt N k - s) / (t - s)) • (W t ω - W s ω))) := fun k _ ↦
      (((hW.measurable_eval (rPt N k)).sub (hW.measurable_eval s)).sub
        (hwb.const_smul ((rPt N k - s) / (t - s)))).const_smul
          ((1 / 2 : ℝ) * (t - s) - (rPt N k - s))
    exact ((Finset.measurable_sum (Finset.range (N + 1)) hterm).const_smul
      ((t - s) / (N + 1 : ℝ))).const_smul (1 / (t - s) ^ 2)
  exact measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 fun ω ↦ by
    have hc : ContinuousOn (fun r ↦ ((1 / 2 : ℝ) * (t - s) - (r - s)) •
        ((W r ω - W s ω) - ((r - s) / (t - s)) • (W t ω - W s ω))) (Icc s t) :=
      ((continuous_const.sub (continuous_id.sub continuous_const)).smul
        (((hW.continuous_path ω).sub continuous_const).sub
          (((continuous_id.sub continuous_const).div_const _).smul continuous_const))).continuousOn
    simpa only [S, brownianK_def, rPt] using
      (tendsto_riemannSum_integral hlt hc).const_smul (1 / (t - s) ^ 2))

/-- Strong measurability of `H_n + 6 K_n`. -/
lemma stronglyMeasurable_brownianHK_step {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {t : ℕ → ℝ} (ht : IsTimeGrid t) (n : ℕ) :
    StronglyMeasurable (fun ω ↦
      brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
        (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) :=
  ((measurable_brownianH_of_lt hW (ht.strictMono n)).add
    ((measurable_brownianK_of_lt hW (ht.strictMono n)).const_smul (6 : ℝ))).stronglyMeasurable

lemma iterated2_linear_bound {a b C : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_le : ∀ s ∈ Icc a b, φ s ≤ C * (s - a)) :
    (∫ r₁ in a..b, ∫ s in a..r₁, φ s) ≤ (1 / 6) * C * (b - a) ^ 3 := by
  have hstep1 : ∀ r₁ ∈ Icc a b, ∫ s in a..r₁, φ s ≤ (1 / 2) * C * (r₁ - a) ^ 2 :=
    fun r₁ hr₁ ↦ by
      have hm := intervalIntegral.integral_mono_on hr₁.1
        ((hφ_cont.mono (Icc_subset_Icc_right hr₁.2)).intervalIntegrable_of_Icc hr₁.1)
        (((continuous_id.sub continuous_const).const_mul C).intervalIntegrable
          (μ := volume) a r₁)
        fun s hs ↦ hφ_le s ⟨hs.1, hs.2.trans hr₁.2⟩
      have hrhs : (∫ s in a..r₁, C * (s - a)) = (1 / 2) * C * (r₁ - a) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_sub_const_one]; ring
      exact hm.trans_eq hrhs
  let J : ℝ → ℝ := fun r₁ ↦ ∫ s in a..r₁, φ s
  have hJ_cont : ContinuousOn J (Icc a b) := by
    let fext : ℝ → ℝ := fun s ↦ φ (projIcc a b hab s)
    have hc : Continuous fext :=
      hφ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (projIcc a b hab s).2
    refine (continuous_iterated_one hc a).continuousOn.congr fun r₁ hr₁ ↦
      intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr₁.1] at hs
    simp [fext, projIcc_of_mem hab ⟨hs.1, hs.2.trans hr₁.2⟩]
  have hm2 := intervalIntegral.integral_mono_on hab (hJ_cont.intervalIntegrable_of_Icc hab)
    ((((continuous_id.sub continuous_const).pow 2).const_mul ((1 / 2) * C)).intervalIntegrable
      (μ := volume) a b) hstep1
  have hrhs2 : (∫ r₁ in a..b, ((1 / 2) * C) * (r₁ - a) ^ 2) = (1 / 6) * C * (b - a) ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_sub_const_two]; ring
  exact hm2.trans_eq hrhs2

lemma iterated2_three_halves_bound {a b C : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_le : ∀ s ∈ Icc a b, φ s ≤ C * (s - a) ^ ((3 : ℝ) / 2)) :
    (∫ r₁ in a..b, ∫ s in a..r₁, φ s) ≤ (4 / 35) * C * (b - a) ^ ((7 : ℝ) / 2) := by
  have hstep1 : ∀ r₁ ∈ Icc a b,
      ∫ s in a..r₁, φ s ≤ (2 / 5) * C * (r₁ - a) ^ ((5 : ℝ) / 2) := fun r₁ hr₁ ↦ by
    have hc_r : ContinuousOn (fun s ↦ C * (s - a) ^ ((3 : ℝ) / 2)) (Icc a b) :=
      continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    have hm := intervalIntegral.integral_mono_on hr₁.1
      ((hφ_cont.mono (Icc_subset_Icc_right hr₁.2)).intervalIntegrable_of_Icc hr₁.1)
      ((hc_r.mono (Icc_subset_Icc_right hr₁.2)).intervalIntegrable_of_Icc (μ := volume) hr₁.1)
      fun s hs ↦ hφ_le s ⟨hs.1, hs.2.trans hr₁.2⟩
    rw [intervalIntegral.integral_const_mul, integral_sub_three_halves hr₁.1] at hm
    linarith
  let J : ℝ → ℝ := fun r₁ ↦ ∫ s in a..r₁, φ s
  have hJ_cont : ContinuousOn J (Icc a b) := by
    let fext : ℝ → ℝ := fun s ↦ φ (projIcc a b hab s)
    have hc : Continuous fext :=
      hφ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (projIcc a b hab s).2
    refine (continuous_iterated_one hc a).continuousOn.congr fun r₁ hr₁ ↦
      intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr₁.1] at hs
    simp [fext, projIcc_of_mem hab ⟨hs.1, hs.2.trans hr₁.2⟩]
  have hc_out : ContinuousOn (fun r₁ ↦ ((2 / 5) * C) * (r₁ - a) ^ ((5 : ℝ) / 2)) (Icc a b) :=
    continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hm2 := intervalIntegral.integral_mono_on hab (hJ_cont.intervalIntegrable_of_Icc hab)
    (hc_out.intervalIntegrable_of_Icc (μ := volume) hab) hstep1
  rw [intervalIntegral.integral_const_mul, integral_sub_five_halves hab] at hm2
  linarith

lemma iterated3_sqrt_bound {a b C : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_le : ∀ r ∈ Icc a b, φ r ≤ C * √(r - a)) :
    (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, φ r₃) ≤
      (8 / 105) * C * (b - a) ^ ((7 : ℝ) / 2) := by
  have hstep1 : ∀ r₂ ∈ Icc a b,
      ∫ r₃ in a..r₂, φ r₃ ≤ (2 / 3) * C * (r₂ - a) ^ ((3 : ℝ) / 2) := fun r₂ hr₂ ↦ by
    have hc_r : ContinuousOn (fun r₃ ↦ C * (r₃ - a) ^ ((1 : ℝ) / 2)) (Icc a b) :=
      continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    have hm := intervalIntegral.integral_mono_on hr₂.1
      ((hφ_cont.mono (Icc_subset_Icc_right hr₂.2)).intervalIntegrable_of_Icc hr₂.1)
      ((hc_r.mono (Icc_subset_Icc_right hr₂.2)).intervalIntegrable_of_Icc (μ := volume) hr₂.1)
      fun r₃ hr₃ ↦ by
        rw [← Real.sqrt_eq_rpow]
        exact hφ_le r₃ ⟨hr₃.1, hr₃.2.trans hr₂.2⟩
    rw [intervalIntegral.integral_const_mul, integral_sub_half hr₂.1] at hm
    linarith
  let J₁ : ℝ → ℝ := fun r₂ ↦ ∫ r₃ in a..r₂, φ r₃
  have hJ₁_cont : ContinuousOn J₁ (Icc a b) := by
    let fext : ℝ → ℝ := fun s ↦ φ (projIcc a b hab s)
    have hc : Continuous fext :=
      hφ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (projIcc a b hab s).2
    refine (continuous_iterated_one hc a).continuousOn.congr fun r₂ hr₂ ↦
      intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr₂.1] at hs
    simp [fext, projIcc_of_mem hab ⟨hs.1, hs.2.trans hr₂.2⟩]
  have hm2 := iterated2_three_halves_bound hab hJ₁_cont hstep1
  linarith

lemma smul_clm_uncurry_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {T₁ T₂ : ℝ × Ω → (Euc d →L[ℝ] Euc d)} {Y : ℝ × Ω → Euc d}
    (hT₁ : StronglyMeasurable T₁) (hT₂ : StronglyMeasurable T₂) (hY : StronglyMeasurable Y) :
    StronglyMeasurable (fun p ↦ (T₁ p - T₂ p) (Y p)) :=
  (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable ((hT₁.sub hT₂).prodMk hY)

private lemma j3_path_eq {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {W : ℝ → Euc d} (hW : Continuous W)
    (z₀ : Euc2 d) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let a := t n
    let b := t (n + 1)
    let h_n := stepSize t n
    let σ := sigmaVal γ u
    let HK := brownianH W a b + (6 : ℝ) • brownianK W a b
    (∫ r₁ in a..b, ∫ r₂ in a..r₁,
        hessianOperator f (uldX γ u f W z₀ a)
          (arcV hf1 γ u t W z₀ n r₂ - uldV γ u f W z₀ r₂ +
            σ • (shiftedBrownianBridge W a b r₂ - shiftedBrownianBridge W a b a))) =
      hessianOperator f (uldX γ u f W z₀ a)
        (γ • (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂,
            (uldV γ u f W z₀ r₃ - arcV hf1 γ u t W z₀ n r₃)) +
          ((-((1 / 6 : ℝ) * γ * σ * h_n ^ 3)) • HK +
            u • (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂,
              (gradient f (uldX γ u f W z₀ r₃) - gradient f (arcX hf1 γ u t W z₀ n r₃))))) := by
  intro hf1 a b h_n σ HK
  have hab : a ≤ b := ht.le_succ n
  let L₀ := hessianOperator f (uldX γ u f W z₀ a)
  let dv : ℝ → Euc d := fun r ↦ uldV γ u f W z₀ r - arcV hf1 γ u t W z₀ n r
  let dg : ℝ → Euc d := fun r ↦
    gradient f (uldX γ u f W z₀ r) - gradient f (arcX hf1 γ u t W z₀ n r)
  let Iv : ℝ → Euc d := fun s ↦ ∫ r in a..s, dv r
  let Ig : ℝ → Euc d := fun s ↦ ∫ r in a..s, dg r
  let linHK : ℝ → Euc d := fun s ↦ (-((γ * σ) * (s - a))) • HK
  have hdv_c : Continuous dv :=
    (continuous_uldV hf1 γ u hW z₀).sub (continuous_arcV hf1 γ u t W z₀ n)
  have hdg_c : Continuous dg :=
    (hf1.lipschitzWith_gradient.continuous.comp (continuous_uldX hf1 γ u hW z₀)).sub
      (hf1.lipschitzWith_gradient.continuous.comp (continuous_arcX hf1 γ u t W z₀ n))
  have hIv_c : Continuous Iv := continuous_iterated_one hdv_c a
  have hIg_c : Continuous Ig := continuous_iterated_one hdg_c a
  have hlin_c : Continuous linHK :=
    (((continuous_id.sub continuous_const).const_mul (γ * σ)).neg).smul continuous_const
  let bt : ℝ → Euc d := fun r₂ ↦ shiftedBrownianBridge W a b r₂ - shiftedBrownianBridge W a b a
  have hbt_c : Continuous bt := by
    have hpt : bt = fun r₂ ↦ (W r₂ - W a) - ((r₂ - a) / (b - a)) • (W b - W a) +
        ((12 : ℝ) * ((r₂ - a) / (b - a))) • brownianK W a b := by
      funext r₂
      simp only [bt, shiftedBrownianBridge_def, brownianBridgePiecewise_def, sub_self, zero_div,
        mul_zero, zero_smul, add_zero, sub_zero]
      abel
    rw [hpt]
    have hc_lin : Continuous fun r₂ ↦ (r₂ - a) / (b - a) :=
      (continuous_id.sub continuous_const).div_const (b - a)
    exact ((hW.sub continuous_const).sub (hc_lin.smul continuous_const)).add
      ((hc_lin.const_smul (12 : ℝ)).smul continuous_const)
  have hBtilde_c : Continuous fun r₂ ↦
      arcV hf1 γ u t W z₀ n r₂ - uldV γ u f W z₀ r₂ + σ • bt r₂ :=
    ((continuous_arcV hf1 γ u t W z₀ n).sub (continuous_uldV hf1 γ u hW z₀)).add
      (hbt_c.const_smul σ)
  change (∫ r₁ in a..b, ∫ r₂ in a..r₁,
      L₀ (arcV hf1 γ u t W z₀ n r₂ - uldV γ u f W z₀ r₂ + σ • bt r₂)) = _
  rw [← clm_integral_iterated2 L₀ hBtilde_c a b]
  congr 1
  have hident : ∀ s ∈ Icc a b,
      arcV hf1 γ u t W z₀ n s - uldV γ u f W z₀ s + σ • bt s =
        γ • Iv s + (linHK s + u • Ig s) := fun s hs ↦ by
    have hvsub := uldV_sub_arcV_eq_integral hf1 γ u ht hW z₀ n hs
    have hsplit : ∫ r in a..s, (arcV hf1 γ u t W z₀ n r - uldV γ u f W z₀ r + σ • HK) =
        -Iv s + ((s - a) * σ) • HK := by
      have hi : IntervalIntegrable (fun r ↦ arcV hf1 γ u t W z₀ n r - uldV γ u f W z₀ r)
          volume a s :=
        (hdv_c.neg.congr fun r ↦ by simp [dv]).intervalIntegrable (μ := volume) a s
      rw [intervalIntegral.integral_add hi (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, smul_smul]
      have hneg_iv : ∫ r in a..s, (arcV hf1 γ u t W z₀ n r - uldV γ u f W z₀ r) = -Iv s := by
        dsimp [Iv, dv]
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun r _ ↦ by abel
      rw [hneg_iv]
    have hg_neg : ∫ r in a..s,
        (gradient f (arcX hf1 γ u t W z₀ n r) - gradient f (uldX γ u f W z₀ r)) = -Ig s := by
      dsimp [Ig, dg]
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun r _ ↦ by abel
    have h1 : arcV hf1 γ u t W z₀ n s - uldV γ u f W z₀ s + σ • bt s =
        -(uldV γ u f W z₀ s - arcV hf1 γ u t W z₀ n s - σ • bt s) := by abel
    rw [h1]
    dsimp only [bt, a, b, σ, HK] at hvsub hsplit hg_neg ⊢
    rw [hvsub, hsplit, hg_neg]
    dsimp only [linHK, a, b, σ, HK]
    module
  have hcongr : (∫ r₁ in a..b, ∫ r₂ in a..r₁,
        (arcV hf1 γ u t W z₀ n r₂ - uldV γ u f W z₀ r₂ + σ • bt r₂)) =
      ∫ r₁ in a..b, ∫ r₂ in a..r₁, (γ • Iv r₂ + (linHK r₂ + u • Ig r₂)) := by
    refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
    rw [uIcc_of_le hab] at hr₁
    refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
    rw [uIcc_of_le hr₁.1] at hr₂
    exact hident r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩
  have hlin_int : ∫ r₁ in a..b, ∫ r₂ in a..r₁, linHK r₂ =
      (-((1 / 6 : ℝ) * γ * σ * h_n ^ 3)) • HK := by
    have hpt : linHK = fun s ↦ (-(γ * σ)) • ((s - a) • HK) := by
      funext s; dsimp [linHK]; rw [smul_smul]; congr 1; ring
    rw [hpt, iterated2_smul]
    simp_rw [integral_sub_one_smul]
    rw [integral_sub_two_half_smul, smul_smul]
    congr 1; dsimp [a, b, h_n]; rw [stepSize_def]; ring
  have ha1 := iterated2_add (g₁ := fun r₂ ↦ γ • Iv r₂) (g₂ := fun r₂ ↦ linHK r₂ + u • Ig r₂)
    (hIv_c.const_smul γ) (hlin_c.add (hIg_c.const_smul u)) a b
  have ha2 := iterated2_add (g₁ := linHK) (g₂ := fun r₂ ↦ u • Ig r₂)
    hlin_c (hIg_c.const_smul u) a b
  rw [hcongr, ha1, ha2, iterated2_smul γ Iv a b, iterated2_smul u Ig a b, hlin_int]

/-- Shared `L_2` step-integral bounds on `Iv3`, `Ig2`, and `Ig3` on `[t_n, t_{n+1}]`. -/
lemma step_iterated_l2_bounds {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    {f : Euc d → ℝ} (hf1 : HasC1ULDBounds m M f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    let h_n := stepSize t n
    let zv : ℝ → Ω → Euc d := fun s ω ↦
      uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
    let zg : ℝ → Ω → Euc d := fun s ω ↦
      gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)) -
        gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s)
    let Iv3 : Ω → Euc d := fun ω ↦
      ∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂, zv r₃ ω
    let Ig2 : Ω → Euc d := fun ω ↦
      ∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, zg r₂ ω
    let Ig3 : Ω → Euc d := fun ω ↦
      ∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂, zg r₃ ω
    MemLp Iv3 (ENNReal.ofReal 2) P ∧
    MemLp Ig2 (ENNReal.ofReal 2) P ∧
    MemLp Ig3 (ENNReal.ofReal 2) P ∧
    lpNorm P 2 Iv3 ≤ (4 / 35) * constC2 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) ∧
    lpNorm P 2 Iv3 ≤ (8 / 105) * constC4Rep d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) ∧
    lpNorm P 2 Ig2 ≤ (1 / 6) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) ∧
    lpNorm P 2 Ig3 ≤ (1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2) := by
  intro h_n zv zg Iv3 Ig2 Ig3
  have hP := hW.isProbabilityMeasure
  have hM : 0 ≤ M := hf1.hM
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf1 γ u ht hz₀ one_le_two hz₀_mem n
  obtain ⟨hC2_bound, hC3_bound, hC4_bound⟩ :=
    lpNorm_inside_estimate hW hf1 hγ hu ht hz₀ (Or.inl rfl) hz₀_mem n
  obtain ⟨hzv_unc, hzx_unc⟩ := stronglyMeasurable_uncurry_uld_sub_arc hW hf1 γ u ht hz₀ n
  let zx : ℝ → Ω → Euc d := fun s ω ↦
    uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
  have hzg_unc : StronglyMeasurable (Function.uncurry zg) := by
    have hu_uldX := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uncurry_uldFlow hW hf1 γ u hz₀)
    have hu_arcX := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uncurry_arcFlow hW hf1 γ u ht hz₀ n)
    exact (hf1.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hu_uldX).sub
      (hf1.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hu_arcX)
  have hzv_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zv r ω‖ ≤ 2 * B ω := fun r hr ω ↦ by
    have ⟨h1, h2⟩ := hB_bd r hr ω
    dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hr.1)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_snd_le_vec2 _) (norm_snd_le_vec2 _)).trans (by linarith))
  have hzx_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zx r ω‖ ≤ 2 * B ω := fun r hr ω ↦ by
    have ⟨h1, h2⟩ := hB_bd r hr ω
    dsimp [zx]; rw [max_eq_right ((ht.nonneg n).trans hr.1)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_fst_le_vec2 _) (norm_fst_le_vec2 _)).trans (by linarith))
  have hzg_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zg r ω‖ ≤ 2 * M * B ω := fun r hr ω ↦
    (hf1.norm_gradient_sub_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hzx_bd r hr ω) hM).trans_eq (by ring))
  have hzv_cont : ∀ ω, ContinuousOn (fun s ↦ zv s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    (((continuous_uldV hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).continuousOn
  have hzg_cont : ∀ ω, ContinuousOn (fun s ↦ zg s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    ((hf1.lipschitzWith_gradient.continuous.comp
      ((continuous_uldX hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id))).sub
      (hf1.lipschitzWith_gradient.continuous.comp
        (continuous_arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n))).continuousOn
  have hzv_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zv r) (ENNReal.ofReal 2) P := fun r hr ↦
    (hB_mem.const_mul 2).mono'
      (hzv_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzv_bd r hr ω)
  have hzx_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zx r) (ENNReal.ofReal 2) P := fun r hr ↦
    (hB_mem.const_mul 2).mono'
      (hzx_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzx_bd r hr ω)
  have hzg_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zg r) (ENNReal.ofReal 2) P := fun r hr ↦
    (hB_mem.const_mul (2 * M)).mono'
      (hzg_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzg_bd r hr ω)
  have hzg_lp_le : ∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm P 2 (zg r) ≤ (M * constC3 d 2 γ u M h_n * √(d : ℝ) * √h_n) * (r - t n) :=
    fun r hr ↦ by
      have hXi_int : Integrable (fun ω ↦ ‖(M • zx r) ω‖ ^ (2 : ℝ)) P := by
        simpa [ENNReal.toReal_ofReal zero_le_two] using
          ((hzx_mem r hr).const_smul M).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      have h1 := lpNorm_le_of_norm_le_ae (by norm_num : (0 : ℝ) < 2) (Y := fun ω ↦ M • zx r ω)
        (ae_of_all P fun ω ↦ by
          rw [norm_smul, Real.norm_of_nonneg hM]; exact hf1.norm_gradient_sub_le _ _)
        hXi_int (hzg_mem r hr).aestronglyMeasurable
      rw [lpNorm_smul P (by norm_num) M, abs_of_nonneg hM] at h1
      have hzx_r : lpNorm P 2 (zx r) = lpNorm P 2 (fun ω ↦
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) :=
        lpNorm_congr_ae 2 (ae_of_all P fun ω ↦ by
          dsimp [zx]; rw [max_eq_right ((ht.nonneg n).trans hr.1)])
      exact h1.trans
        ((mul_le_mul_of_nonneg_left (hzx_r ▸ hC3_bound r hr) hM).trans_eq (by ring))
  obtain ⟨hIv3_mem, hIv3_int⟩ := memLp_and_lpNorm_iterated3_le hab one_le_two hzv_unc hzv_cont
    hzv_mem (hB_mem.const_mul 2) hzv_bd
  obtain ⟨hIg2_mem, hIg2_int⟩ := memLp_and_lpNorm_iterated2_le hab one_le_two hzg_unc hzg_cont
    hzg_mem (hB_mem.const_mul (2 * M)) hzg_bd
  obtain ⟨hIg3_mem, hIg3_int⟩ := memLp_and_lpNorm_iterated3_le hab one_le_two hzg_unc hzg_cont
    hzg_mem (hB_mem.const_mul (2 * M)) hzg_bd
  have hzv_lp_cont : ContinuousOn (fun r ↦ lpNorm P 2 (zv r)) (Icc (t n) (t (n + 1))) :=
    continuousOn_lpNorm_of_dominated hab one_le_two hzv_cont
      (fun r hr ↦ (hzv_mem r hr).aestronglyMeasurable) (hB_mem.const_mul 2) hzv_bd
  have hzg_lp_cont : ContinuousOn (fun r ↦ lpNorm P 2 (zg r)) (Icc (t n) (t (n + 1))) :=
    continuousOn_lpNorm_of_dominated hab one_le_two hzg_cont
      (fun r hr ↦ (hzg_mem r hr).aestronglyMeasurable) (hB_mem.const_mul (2 * M)) hzg_bd
  have hba : t (n + 1) - t n = h_n := by dsimp [h_n]; rw [stepSize_def]
  have hIv3_c2 : lpNorm P 2 Iv3 ≤
      (4 / 35) * constC2 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
    let φ1 : ℝ → ℝ := fun r₂ ↦ ∫ r₃ in (t n)..r₂, lpNorm P 2 (zv r₃)
    have hφ1_cont : ContinuousOn φ1 (Icc (t n) (t (n + 1))) := by
      let fext : ℝ → ℝ := fun s ↦ lpNorm P 2 (zv (projIcc (t n) (t (n + 1)) hab s))
      have hc : Continuous fext :=
        hzv_lp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (projIcc (t n) (t (n + 1)) hab s).2
      refine (continuous_iterated_one hc (t n)).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hs.1] at hw
      simp [fext, projIcc_of_mem hab ⟨hw.1, hw.2.trans hs.2⟩]
    have hφ1_le : ∀ r₂ ∈ Icc (t n) (t (n + 1)),
        φ1 r₂ ≤ (constC2 d 2 γ u M h_n * √(d : ℝ)) * (r₂ - t n) ^ ((3 : ℝ) / 2) :=
      fun r₂ hr₂ ↦ by
        have hcongr : φ1 r₂ = ∫ s in (t n)..r₂, lpNorm P 2 (fun ω ↦
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s - arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hr₂.1] at hs
          exact lpNorm_congr_ae 2 (ae_of_all P fun ω ↦ by
            dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)])
        rw [hcongr]
        exact (hC2_bound r₂ hr₂).trans_eq (by ring)
    have hm := iterated2_three_halves_bound hab hφ1_cont hφ1_le
    rw [hba] at hm
    exact hIv3_int.trans (by linarith [hm])
  have hIv3_c4 : lpNorm P 2 Iv3 ≤
      (8 / 105) * constC4Rep d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
    have hle : ∀ r ∈ Icc (t n) (t (n + 1)),
        lpNorm P 2 (zv r) ≤ (constC4Rep d 2 γ u M h_n * √(d : ℝ)) * √(r - t n) := fun r hr ↦ by
      have hcongr : zv r = fun ω ↦
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r := by
        funext ω; dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hr.1)]
      rw [hcongr]
      exact (hC4_bound r hr).trans_eq (by ring)
    have hm := iterated3_sqrt_bound hab hzv_lp_cont hle
    rw [hba] at hm
    exact hIv3_int.trans (by linarith [hm])
  have hh72 : √h_n * h_n ^ 3 = h_n ^ ((7 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 3,
      ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hh92 : √h_n * h_n ^ 4 = h_n ^ ((9 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 4,
      ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hIg2_bd : lpNorm P 2 Ig2 ≤
      (1 / 6) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
    have hm := iterated2_linear_bound hab hzg_lp_cont hzg_lp_le
    rw [hba] at hm
    calc lpNorm P 2 Ig2
        ≤ (1 / 6) * (M * constC3 d 2 γ u M h_n * √(d : ℝ) * √h_n) * h_n ^ 3 := hIg2_int.trans hm
      _ = (1 / 6) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * (√h_n * h_n ^ 3) := by ring
      _ = (1 / 6) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by rw [hh72]
  have hIg3_bd : lpNorm P 2 Ig3 ≤
      (1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2) := by
    let c3d := M * constC3 d 2 γ u M h_n * √(d : ℝ) * √h_n
    have hstep2 : ∀ r₁ ∈ Icc (t n) (t (n + 1)),
        ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂, lpNorm P 2 (zg r₃) ≤
          (1 / 6) * c3d * (r₁ - t n) ^ 3 :=
      fun r₁ hr₁ ↦ iterated2_linear_bound hr₁.1 (hzg_lp_cont.mono (Icc_subset_Icc_right hr₁.2))
        fun r hr ↦ hzg_lp_le r ⟨hr.1, hr.2.trans hr₁.2⟩
    let Jg₂ : ℝ → ℝ := fun r₁ ↦ ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂, lpNorm P 2 (zg r₃)
    have hJg₂_cont : ContinuousOn Jg₂ (Icc (t n) (t (n + 1))) := by
      let fext : ℝ → ℝ := fun s ↦ lpNorm P 2 (zg (projIcc (t n) (t (n + 1)) hab s))
      have hc1 : Continuous fext :=
        hzg_lp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (projIcc (t n) (t (n + 1)) hab s).2
      refine (continuous_iterated_two hc1 (t n)).continuousOn.congr fun r₁ hr₁ ↦ ?_
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
      rw [uIcc_of_le hr₂.1] at hr₃
      simp [fext, projIcc_of_mem hab ⟨hr₃.1, (hr₃.2.trans hr₂.2).trans hr₁.2⟩]
    have hm := intervalIntegral.integral_mono_on hab (hJg₂_cont.intervalIntegrable_of_Icc hab)
      ((((continuous_id.sub continuous_const).pow 3).const_mul ((1 / 6) * c3d)).intervalIntegrable
        (μ := volume) (t n) (t (n + 1))) hstep2
    have hrhs : (∫ r₁ in (t n)..(t (n + 1)), ((1 / 6) * c3d) * (r₁ - t n) ^ 3) =
        (1 / 24) * c3d * h_n ^ 4 := by
      rw [intervalIntegral.integral_const_mul, integral_sub_const_three, hba]; ring
    calc lpNorm P 2 Ig3 ≤ (1 / 24) * c3d * h_n ^ 4 := hIg3_int.trans (hm.trans_eq hrhs)
      _ = (1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * (√h_n * h_n ^ 4) := by
          dsimp [c3d]; ring
      _ = (1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2) := by rw [hh92]
  exact ⟨hIv3_mem, hIg2_mem, hIg3_mem, hIv3_c2, hIv3_c4, hIg2_bd, hIg3_bd⟩

/-- **Lipschitz-Hessian gradient deviation estimate (`thm:fx_hessian_estimate`, repaired with
`constC7Rep`)**:
For stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `f` satisfying `HasULDBounds m M f` and
`HasLipschitzHessian M₂ f`, and step `n ≥ 0`,
`‖∫_{t_n}^{t_{n+1}} (∇f(\wx_t) - ∇f(x_t)) dt‖_{L_2} ≤ constC7Rep d γ u M M₂ h_n * d * h_n^{7/2}`. -/
theorem lpNorm_grad_arcX_sub_uldX_integral_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    lpNorm P 2 (fun ω ↦ ∫ r in (t n)..(t (n + 1)),
      (gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
        gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r))) ≤
      constC7Rep d γ u M M₂ h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
  intro hf1 h_n
  have hP := hW.isProbabilityMeasure
  have hM : 0 ≤ M := hf.hM
  have hM₂ : 0 ≤ M₂ := hf2.hM₂
  have hσ : 0 ≤ sigmaVal γ u := sigmaVal_nonneg γ u
  let a := t n
  let b := t (n + 1)
  let σ := sigmaVal γ u
  have hab : a ≤ b := ht.le_succ n
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  have hz₀_mem2 : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  have hz₀_mem4 : MemLp z₀ (ENNReal.ofReal 4) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf1 γ u ht hz₀ one_le_two hz₀_mem2 n
  obtain ⟨_, hC3_4, hC4_4⟩ :=
    lpNorm_inside_estimate hW hf1 hγ.le hu.le ht hz₀ (Or.inr (Or.inl rfl)) hz₀_mem4 n
  obtain ⟨hIv₃_mem, _, hIg₃_mem, _, hIv₃_bd, _, hIg₃_bd⟩ :=
    step_iterated_l2_bounds hW hγ.le hu.le hf1 ht hz₀ hz₀_mem2 n
  have hu_uld := stronglyMeasurable_uncurry_uldFlow hW hf1 γ u hz₀
  have hu_arc := stronglyMeasurable_uncurry_arcFlow hW hf1 γ u ht hz₀ n
  have hu_x : StronglyMeasurable
      (Function.uncurry fun s ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable hu_uld
  have hu_v : StronglyMeasurable
      (Function.uncurry fun s ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hu_uld
  have hu_wx : StronglyMeasurable
      (Function.uncurry fun s ω ↦ arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable hu_arc
  have hu_wv : StronglyMeasurable
      (Function.uncurry fun s ω ↦ arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hu_arc
  have hxa_sm : StronglyMeasurable (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uldFlow_nonneg hW hf1 γ u hz₀ (ht.nonneg n))
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) a b + (6 : ℝ) • brownianK (fun τ ↦ W τ ω) a b
  have hHK_sm : StronglyMeasurable HK := stronglyMeasurable_brownianHK_step hW ht n
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
  have hHK_mem2 : MemLp HK (ENNReal.ofReal 2) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal 2) (by simp)
  have hHK_mem4 : MemLp HK (ENNReal.ofReal 4) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal 4) (by simp)
  have hHK_le2 : lpNorm P 2 HK ≤ constCK d 2 * √(d : ℝ) * √h_n :=
    (lpNorm_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
      (Or.inl rfl)).le
  have hHK_le4 : lpNorm P 4 HK ≤ constCK d 4 * √(d : ℝ) * √h_n :=
    (lpNorm_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
      (Or.inr (Or.inl rfl))).le
  have hhess_cont : Continuous (hessianOperator f) := hf.continuous_hessianOperator
  have hhess_sub_le : ∀ y₁ y₂ : Euc d, ‖hessianOperator f y₁ - hessianOperator f y₂‖ ≤ 2 * M :=
    fun y₁ y₂ ↦ by
      have h1 := hf.norm_hessianOperator_le y₁
      have h2 := hf.norm_hessianOperator_le y₂
      exact (norm_sub_le _ _).trans (by linarith)
  let g₁ : ℝ → Ω → Euc d := fun s ω ↦
    (hessianOperator f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
      hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)))
      (arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s)
  let g₂ : ℝ → Ω → Euc d := fun s ω ↦
    (hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)) -
      hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a))
      (arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s))
  let g₄ : ℝ → Ω → Euc d := fun s ω ↦
    (hessianOperator f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
      hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)) (σ • HK ω)
  have hg₁_unc : StronglyMeasurable (Function.uncurry g₁) :=
    smul_clm_uncurry_measurable (hhess_cont.comp_stronglyMeasurable hu_wx)
      (hhess_cont.comp_stronglyMeasurable hu_x) hu_wv
  have hg₂_unc : StronglyMeasurable (Function.uncurry g₂) :=
    smul_clm_uncurry_measurable (hhess_cont.comp_stronglyMeasurable hu_x)
      ((hhess_cont.comp_stronglyMeasurable hxa_sm).comp_measurable measurable_snd)
      (hu_wv.sub hu_v)
  have hg₄_unc : StronglyMeasurable (Function.uncurry g₄) :=
    smul_clm_uncurry_measurable (hhess_cont.comp_stronglyMeasurable hu_wx)
      ((hhess_cont.comp_stronglyMeasurable hxa_sm).comp_measurable measurable_snd)
      ((hHK_sm.const_smul σ).comp_measurable measurable_snd)
  have hg₁_cont : ∀ ω, ContinuousOn (fun s ↦ g₁ s ω) (Icc a b) := fun ω ↦
    (((hhess_cont.comp (continuous_arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).sub
      (hhess_cont.comp ((continuous_uldX hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id)))).clm_apply
      (continuous_arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).continuousOn
  have hg₂_cont : ∀ ω, ContinuousOn (fun s ↦ g₂ s ω) (Icc a b) := fun ω ↦
    (((hhess_cont.comp ((continuous_uldX hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id))).sub continuous_const).clm_apply
      ((continuous_arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n).sub
        ((continuous_uldV hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
          (continuous_const.max continuous_id)))).continuousOn
  have hg₄_cont : ∀ ω, ContinuousOn (fun s ↦ g₄ s ω) (Icc a b) := fun ω ↦
    (((hhess_cont.comp (continuous_arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).sub
      continuous_const).clm_apply continuous_const).continuousOn
  have hg₁_bd : ∀ s ∈ Icc a b, ∀ ω, ‖g₁ s ω‖ ≤ (2 * M) * B ω := fun s hs ω ↦ by
    have hwv_le : ‖arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖ ≤ B ω :=
      (norm_snd_le_vec2 _).trans (hB_bd s hs ω).2
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hhess_sub_le _ _) hwv_le (norm_nonneg _) (by positivity))
  have hg₂_bd : ∀ s ∈ Icc a b, ∀ ω, ‖g₂ s ω‖ ≤ (4 * M) * B ω := fun s hs ω ↦ by
    have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1
    have hwv_le : ‖arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖ ≤ B ω :=
      (norm_snd_le_vec2 _).trans (hB_bd s hs ω).2
    have hv_le : ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)‖ ≤ B ω := by
      rw [max_eq_right hs0]; exact (norm_snd_le_vec2 _).trans (hB_bd s hs ω).1
    have hsub_le : ‖arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)‖ ≤ 2 * B ω :=
      (norm_sub_le _ _).trans (by linarith)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul (hhess_sub_le _ _) hsub_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
  let B₄ : Ω → ℝ := fun ω ↦ (2 * M * σ) * ‖HK ω‖
  have hB₄_mem : MemLp B₄ (ENNReal.ofReal 2) P := hHK_mem2.norm.const_mul (2 * M * σ)
  have hg₄_bd : ∀ s ∈ Icc a b, ∀ ω, ‖g₄ s ω‖ ≤ B₄ ω := fun s _ ω ↦ by
    calc ‖g₄ s ω‖ ≤ (2 * M) * ‖σ • HK ω‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hhess_sub_le _ _) (norm_nonneg _))
      _ = B₄ ω := by rw [norm_smul, Real.norm_of_nonneg hσ]; ring
  have hg₁_mem : ∀ s ∈ Icc a b, MemLp (g₁ s) (ENNReal.ofReal 2) P := fun s hs ↦
    (hB_mem.const_mul (2 * M)).mono'
      (hg₁_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hg₁_bd s hs ω)
  have hg₂_mem : ∀ s ∈ Icc a b, MemLp (g₂ s) (ENNReal.ofReal 2) P := fun s hs ↦
    (hB_mem.const_mul (4 * M)).mono'
      (hg₂_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hg₂_bd s hs ω)
  have hg₄_mem : ∀ s ∈ Icc a b, MemLp (g₄ s) (ENNReal.ofReal 2) P := fun s hs ↦
    hB₄_mem.mono'
      (hg₄_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hg₄_bd s hs ω)
  let J₁ : Ω → Euc d := fun ω ↦ ∫ r₁ in a..b, ∫ s in a..r₁, g₁ s ω
  let J₂ : Ω → Euc d := fun ω ↦ ∫ r₁ in a..b, ∫ s in a..r₁, g₂ s ω
  let J₄ : Ω → Euc d := fun ω ↦ ∫ r₁ in a..b, ∫ s in a..r₁, g₄ s ω
  obtain ⟨hJ₁_mem, hJ₁_int⟩ := memLp_and_lpNorm_iterated2_le hab one_le_two hg₁_unc hg₁_cont
    hg₁_mem (hB_mem.const_mul (2 * M)) hg₁_bd
  obtain ⟨hJ₂_mem, hJ₂_int⟩ := memLp_and_lpNorm_iterated2_le hab one_le_two hg₂_unc hg₂_cont
    hg₂_mem (hB_mem.const_mul (4 * M)) hg₂_bd
  obtain ⟨hJ₄_mem, hJ₄_int⟩ := memLp_and_lpNorm_iterated2_le hab one_le_two hg₄_unc hg₄_cont
    hg₄_mem hB₄_mem hg₄_bd
  have hsqrt_d_sq : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hh3_sqrt : √h_n * h_n ^ 3 = h_n ^ ((7 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 3,
      ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hg₁_lp : ∀ s ∈ Icc a b,
      lpNorm P 2 (g₁ s) ≤
        (M₂ * constC3 d 4 γ u M h_n * constCAbsWVRep d 4 γ u M h_n * (d : ℝ) * √h_n) *
          (s - a) := fun s hs ↦ by
    have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1
    have hwx_m4 := memLp_arcX hW hf1 γ u ht hz₀ (by norm_num) hz₀_mem4 n s
    have hx_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
      ⟨hs0, hs.2⟩ hz₀_mem4
    have hwv_m4 := memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_mem4 n s
    have hpt : g₁ s = fun ω ↦
        (hessianOperator f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
          hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s))
          (arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) := by
      funext ω; dsimp [g₁]; rw [max_eq_right hs0]
    rw [hpt]
    have hlip := lpNorm_hessian_sub_mul_le (P := P) (p := 2) (by norm_num) hf2
      hwx_m4.aestronglyMeasurable hx_m4.aestronglyMeasurable
      (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hwx_m4.sub hx_m4)
      (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hwv_m4) hhess_cont
    rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num] at hlip
    have hneg_x : lpNorm P 4 (fun ω ↦ arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
        uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s) =
        lpNorm P 4 (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
          arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) := by
      rw [← lpNorm_neg]
      exact lpNorm_congr_ae 4 (ae_of_all P fun _ ↦ by simp)
    have hwv_bd := lpNorm_arcV_le_of_hasLaw_uldGibbs_filtered hW hγ hu hf1 ht hz₀ hz₀_law
      (Or.inr (Or.inl rfl)) n hs
    dsimp only at hwv_bd
    have hwx_bd_le : lpNorm P 4 (fun ω ↦ arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
        uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s) ≤
        constC3 d 4 γ u M h_n * √(d : ℝ) * √h_n * (s - a) := hneg_x ▸ hC3_4 s hs
    have hmul := mul_le_mul hwx_bd_le hwv_bd (lpNorm_nonneg _ _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg (constC3_nonneg d 4 hγ.le hu.le hM hh_nn)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (sub_nonneg.mpr hs.1))
    calc lpNorm P 2 _ ≤ M₂ * ((constC3 d 4 γ u M h_n * √(d : ℝ) * √h_n * (s - a)) *
            (constCAbsWVRep d 4 γ u M h_n * √(d : ℝ))) :=
          hlip.trans ((mul_assoc M₂ _ _).le.trans (mul_le_mul_of_nonneg_left hmul hM₂))
      _ = (M₂ * constC3 d 4 γ u M h_n * constCAbsWVRep d 4 γ u M h_n *
            (√(d : ℝ) * √(d : ℝ)) * √h_n) * (s - a) := by ring
      _ = (M₂ * constC3 d 4 γ u M h_n * constCAbsWVRep d 4 γ u M h_n * (d : ℝ) * √h_n) *
            (s - a) := by rw [hsqrt_d_sq]
  have hJ₁_bd : lpNorm P 2 J₁ ≤
      (1 / 6) * M₂ * constC3 d 4 γ u M h_n * constCAbsWVRep d 4 γ u M h_n * (d : ℝ) *
        h_n ^ ((7 : ℝ) / 2) := by
    have hc := continuousOn_lpNorm_of_dominated hab one_le_two hg₁_cont
      (fun s hs ↦ (hg₁_mem s hs).aestronglyMeasurable) (hB_mem.const_mul (2 * M)) hg₁_bd
    have hint := hJ₁_int.trans (iterated2_linear_bound hab hc hg₁_lp)
    have hba : b - a = h_n := by dsimp [a, b, h_n]; rw [stepSize_def]
    rw [hba] at hint
    calc lpNorm P 2 J₁ ≤ (1 / 6) *
            (M₂ * constC3 d 4 γ u M h_n * constCAbsWVRep d 4 γ u M h_n * (d : ℝ) * √h_n) *
            h_n ^ 3 := hint
      _ = (1 / 6) * M₂ * constC3 d 4 γ u M h_n * constCAbsWVRep d 4 γ u M h_n * (d : ℝ) *
            (√h_n * h_n ^ 3) := by ring
      _ = (1 / 6) * M₂ * constC3 d 4 γ u M h_n * constCAbsWVRep d 4 γ u M h_n * (d : ℝ) *
            h_n ^ ((7 : ℝ) / 2) := by rw [hh3_sqrt]
  have hg₂_lp : ∀ s ∈ Icc a b,
      lpNorm P 2 (g₂ s) ≤
        (M₂ * constC4Rep d 4 γ u M h_n * constCX d 4 u * (d : ℝ)) *
          (s - a) ^ ((3 : ℝ) / 2) := fun s hs ↦ by
    have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1
    have hx_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
      ⟨hs0, hs.2⟩ hz₀_mem4
    have hxa_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
      ⟨ht.nonneg n, hab⟩ hz₀_mem4
    have hwv_m4 := memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_mem4 n s
    have hv_m4 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
      ⟨hs0, hs.2⟩ hz₀_mem4
    have hpt : g₂ s = fun ω ↦
        (hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s) -
          hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a))
          (arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) := by
      funext ω; dsimp [g₂]; rw [max_eq_right hs0]
    rw [hpt]
    have hlip := lpNorm_hessian_sub_mul_le (P := P) (p := 2) (by norm_num) hf2
      hx_m4.aestronglyMeasurable hxa_m4.aestronglyMeasurable
      (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hx_m4.sub hxa_m4)
      (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hwv_m4.sub hv_m4) hhess_cont
    have hx_bd := lpNorm_uldX_sub_le_filtered hW hγ hu hf1 ht hz₀ hz₀_law
      (Or.inr (Or.inl rfl)) n hs
    have hneg_v : lpNorm P 4 (fun ω ↦ arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) =
        lpNorm P 4 (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
          arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) := by
      rw [← lpNorm_neg]
      exact lpNorm_congr_ae 4 (ae_of_all P fun _ ↦ by simp)
    have hv_bd : lpNorm P 4 (fun ω ↦ arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s -
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) ≤
        constC4Rep d 4 γ u M h_n * √(d : ℝ) * √(s - a) := hneg_v ▸ hC4_4 s hs
    rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num] at hlip
    have hmul := mul_le_mul hx_bd hv_bd (lpNorm_nonneg _ _ _)
      (mul_nonneg (mul_nonneg (constCX_nonneg d 4) (Real.sqrt_nonneg _)) (sub_nonneg.mpr hs.1))
    have hsa_rpow : (s - a) * √(s - a) = (s - a) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (sub_nonneg.mpr hs.1) (by norm_num)]
      congr 1; norm_num
    calc lpNorm P 2 _ ≤ M₂ * ((constCX d 4 u * √(d : ℝ) * (s - a)) *
            (constC4Rep d 4 γ u M h_n * √(d : ℝ) * √(s - a))) :=
          hlip.trans ((mul_assoc M₂ _ _).le.trans (mul_le_mul_of_nonneg_left hmul hM₂))
      _ = (M₂ * constC4Rep d 4 γ u M h_n * constCX d 4 u * (√(d : ℝ) * √(d : ℝ))) *
            ((s - a) * √(s - a)) := by ring
      _ = (M₂ * constC4Rep d 4 γ u M h_n * constCX d 4 u * (d : ℝ)) *
            (s - a) ^ ((3 : ℝ) / 2) := by rw [hsqrt_d_sq, hsa_rpow]
  have hJ₂_bd : lpNorm P 2 J₂ ≤
      (4 / 35) * M₂ * constC4Rep d 4 γ u M h_n * constCX d 4 u * (d : ℝ) *
        h_n ^ ((7 : ℝ) / 2) := by
    have hc := continuousOn_lpNorm_of_dominated hab one_le_two hg₂_cont
      (fun s hs ↦ (hg₂_mem s hs).aestronglyMeasurable) (hB_mem.const_mul (4 * M)) hg₂_bd
    have hint := hJ₂_int.trans (iterated2_three_halves_bound hab hc hg₂_lp)
    have hba : b - a = h_n := by dsimp [a, b, h_n]; rw [stepSize_def]
    rw [hba] at hint
    linarith [hint]
  have hg₄_lp : ∀ s ∈ Icc a b,
      lpNorm P 2 (g₄ s) ≤
        (M₂ * σ * constCWX d 4 γ u M h_n * constCK d 4 * (d : ℝ) * √h_n) * (s - a) :=
    fun s hs ↦ by
      have hwx_m4 := memLp_arcX hW hf1 γ u ht hz₀ (by norm_num) hz₀_mem4 n s
      have hxa_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨ht.nonneg n, hab⟩ hz₀_mem4
      have hlip := lpNorm_hessian_sub_mul_le (P := P) (p := 2) (by norm_num) hf2
        hwx_m4.aestronglyMeasurable hxa_m4.aestronglyMeasurable
        (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hwx_m4.sub hxa_m4)
        (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hHK_mem4.const_smul σ) hhess_cont
      rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num] at hlip
      have hwx_bd := lpNorm_arcX_sub_le_filtered hW hγ hu hf1 ht hz₀ hz₀_law
        (Or.inr (Or.inl rfl)) n hs
      dsimp only at hwx_bd
      have hHK_smul_bd : lpNorm P 4 (fun ω ↦ σ • HK ω) ≤ σ * constCK d 4 * √(d : ℝ) * √h_n := by
        rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 4) σ HK, abs_of_nonneg hσ]
        exact (mul_le_mul_of_nonneg_left hHK_le4 hσ).trans_eq (by ring)
      have hmul := mul_le_mul hwx_bd hHK_smul_bd (lpNorm_nonneg _ _ _)
        (mul_nonneg (mul_nonneg (constCWX_nonneg d 4 hγ.le hu.le hM hh_nn) (Real.sqrt_nonneg _))
          (sub_nonneg.mpr hs.1))
      calc lpNorm P 2 (g₄ s)
          ≤ M₂ * ((constCWX d 4 γ u M h_n * √(d : ℝ) * (s - a)) *
              (σ * constCK d 4 * √(d : ℝ) * √h_n)) :=
            hlip.trans ((mul_assoc M₂ _ _).le.trans (mul_le_mul_of_nonneg_left hmul hM₂))
        _ = (M₂ * σ * constCWX d 4 γ u M h_n * constCK d 4 * (√(d : ℝ) * √(d : ℝ)) * √h_n) *
              (s - a) := by ring
        _ = (M₂ * σ * constCWX d 4 γ u M h_n * constCK d 4 * (d : ℝ) * √h_n) * (s - a) := by
            rw [hsqrt_d_sq]
  have hJ₄_bd : lpNorm P 2 J₄ ≤
      (1 / 6) * M₂ * σ * constCWX d 4 γ u M h_n * constCK d 4 * (d : ℝ) *
        h_n ^ ((7 : ℝ) / 2) := by
    have hc := continuousOn_lpNorm_of_dominated hab one_le_two hg₄_cont
      (fun s hs ↦ (hg₄_mem s hs).aestronglyMeasurable) hB₄_mem hg₄_bd
    have hint := hJ₄_int.trans (iterated2_linear_bound hab hc hg₄_lp)
    have hba : b - a = h_n := by dsimp [a, b, h_n]; rw [stepSize_def]
    rw [hba] at hint
    calc lpNorm P 2 J₄ ≤ (1 / 6) *
            (M₂ * σ * constCWX d 4 γ u M h_n * constCK d 4 * (d : ℝ) * √h_n) * h_n ^ 3 := hint
      _ = (1 / 6) * M₂ * σ * constCWX d 4 γ u M h_n * constCK d 4 * (d : ℝ) *
            (√h_n * h_n ^ 3) := by ring
      _ = (1 / 6) * M₂ * σ * constCWX d 4 γ u M h_n * constCK d 4 * (d : ℝ) *
            h_n ^ ((7 : ℝ) / 2) := by rw [hh3_sqrt]
  let zv : ℝ → Ω → Euc d := fun r ω ↦
    uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 r) - arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r
  let zg : ℝ → Ω → Euc d := fun r ω ↦
    gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 r)) -
      gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r)
  let Iv₃ : Ω → Euc d := fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, zv r₃ ω
  let Ig₃ : Ω → Euc d := fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, zg r₃ ω
  let U₃ : Ω → Euc d := fun ω ↦
    γ • Iv₃ ω + ((-((1 / 6 : ℝ) * γ * σ * h_n ^ 3)) • HK ω + u • Ig₃ ω)
  let J₃ : Ω → Euc d := fun ω ↦
    hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a) (U₃ ω)
  have hU₃_mem : MemLp U₃ (ENNReal.ofReal 2) P :=
    (hIv₃_mem.const_smul γ).add
      ((hHK_mem2.const_smul (-((1 / 6 : ℝ) * γ * σ * h_n ^ 3))).add (hIg₃_mem.const_smul u))
  have hJ₃_aem : AEStronglyMeasurable J₃ P :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hhess_cont.comp_stronglyMeasurable hxa_sm).aestronglyMeasurable.prodMk
        hU₃_mem.aestronglyMeasurable)
  have hJ₃_mem : MemLp J₃ (ENNReal.ofReal 2) P :=
    (hU₃_mem.norm.const_mul M).mono' hJ₃_aem (ae_of_all P fun ω ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hf.norm_hessianOperator_le _) (norm_nonneg _)))
  have hU₃_bd : lpNorm P 2 U₃ ≤
      ((8 / 105) * γ * constC4Rep d 2 γ u M h_n +
        (1 / 6) * γ * σ * constCK d 2 +
        (1 / 24) * u * M * constC3 d 2 γ u M h_n * h_n) * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
    have htri1 := lpNorm_add_le one_le_two (hIv₃_mem.const_smul γ)
      ((hHK_mem2.const_smul (-((1 / 6 : ℝ) * γ * σ * h_n ^ 3))).add (hIg₃_mem.const_smul u))
    have htri2 := lpNorm_add_le one_le_two
      (hHK_mem2.const_smul (-((1 / 6 : ℝ) * γ * σ * h_n ^ 3))) (hIg₃_mem.const_smul u)
    have hb_v : lpNorm P 2 (fun ω ↦ γ • Iv₃ ω) ≤
        γ * ((8 / 105) * constC4Rep d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := by
      rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 2), abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left hIv₃_bd hγ.le
    have hb_hk : lpNorm P 2 (fun ω ↦ (-((1 / 6 : ℝ) * γ * σ * h_n ^ 3)) • HK ω) ≤
        ((1 / 6) * γ * σ * h_n ^ 3) * (constCK d 2 * √(d : ℝ) * √h_n) := by
      rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 2), abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hHK_le2 (by positivity)
    have hb_g : lpNorm P 2 (fun ω ↦ u • Ig₃ ω) ≤
        u * ((1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2)) := by
      rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 2), abs_of_pos hu]
      exact mul_le_mul_of_nonneg_left hIg₃_bd hu.le
    have hh92_split : h_n ^ ((9 : ℝ) / 2) = h_n * h_n ^ ((7 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hh_nn (by norm_num)]
      congr 1; norm_num
    calc lpNorm P 2 U₃
        ≤ lpNorm P 2 (fun ω ↦ γ • Iv₃ ω) +
            (lpNorm P 2 (fun ω ↦ (-((1 / 6 : ℝ) * γ * σ * h_n ^ 3)) • HK ω) +
              lpNorm P 2 (fun ω ↦ u • Ig₃ ω)) := htri1.trans (add_le_add_right htri2 _)
      _ ≤ γ * ((8 / 105) * constC4Rep d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) +
            (((1 / 6) * γ * σ * h_n ^ 3) * (constCK d 2 * √(d : ℝ) * √h_n) +
              u * ((1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2))) := by
          linarith [hb_v, hb_hk, hb_g]
      _ = ((8 / 105) * γ * constC4Rep d 2 γ u M h_n +
            (1 / 6) * γ * σ * constCK d 2 +
            (1 / 24) * u * M * constC3 d 2 γ u M h_n * h_n) * √(d : ℝ) *
            h_n ^ ((7 : ℝ) / 2) := by
          rw [hh92_split]
          linear_combination ((1 / 6) * γ * σ * constCK d 2 * √(d : ℝ)) * hh3_sqrt
  have hJ₃_bd : lpNorm P 2 J₃ ≤
      M * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((8 / 105) * γ * constC4Rep d 2 γ u M h_n +
        (1 / 6) * γ * σ * constCK d 2 +
        (1 / 24) * u * M * constC3 d 2 γ u M h_n * h_n) * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
    have hYi : Integrable (fun ω ↦ ‖(M • U₃) ω‖ ^ (2 : ℝ)) P := by
      simpa [ENNReal.toReal_ofReal zero_le_two] using
        (hU₃_mem.const_smul M).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    have hle := lpNorm_le_of_norm_le_ae (by norm_num : (0 : ℝ) < 2) (Y := fun ω ↦ M • U₃ ω)
      (ae_of_all P fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg hM]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hf.norm_hessianOperator_le _) (norm_nonneg _)))
      hYi hJ₃_aem
    rw [lpNorm_smul P (by norm_num) M, abs_of_nonneg hM] at hle
    calc lpNorm P 2 J₃ ≤ M * lpNorm P 2 U₃ := hle
      _ ≤ M * (((8 / 105) * γ * constC4Rep d 2 γ u M h_n +
            (1 / 6) * γ * σ * constCK d 2 +
            (1 / 24) * u * M * constC3 d 2 γ u M h_n * h_n) * √(d : ℝ) *
            h_n ^ ((7 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hU₃_bd hM
      _ = M * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((8 / 105) * γ * constC4Rep d 2 γ u M h_n +
            (1 / 6) * γ * σ * constCK d 2 +
            (1 / 24) * u * M * constC3 d 2 γ u M h_n * h_n) * (d : ℝ) *
            h_n ^ ((7 : ℝ) / 2) := by
          rw [← natCast_rpow_neg_half_mul_self d]; ring
  have heq_main : (fun ω ↦ ∫ r in a..b,
        (gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r))) =
      fun ω ↦ J₁ ω + (J₂ ω + (J₃ ω + J₄ ω)) := by
    funext ω
    have hexp := grad_arcX_sub_uldX_integral_expansion hf γ u ht (hW.continuous_path ω) (z₀ ω) n
    have hj1 : (∫ r₁ in a..b, ∫ r₂ in a..r₁,
        (hessianOperator f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₂) -
          hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r₂))
          (arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₂)) = J₁ ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      dsimp [J₁, g₁]; rw [max_eq_right ((ht.nonneg n).trans hr₂.1)]
    have hj2 : (∫ r₁ in a..b, ∫ r₂ in a..r₁,
        (hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r₂) -
          hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a))
          (arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₂ -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r₂)) = J₂ ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      dsimp [J₂, g₂]; rw [max_eq_right ((ht.nonneg n).trans hr₂.1)]
    have hj3 : (∫ r₁ in a..b, ∫ r₂ in a..r₁,
        hessianOperator f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)
          (arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₂ -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r₂ +
            σ • (shiftedBrownianBridge (fun τ ↦ W τ ω) a b r₂ -
              shiftedBrownianBridge (fun τ ↦ W τ ω) a b a))) = J₃ ω := by
      rw [j3_path_eq hf γ u ht (hW.continuous_path ω) (z₀ ω) n]
      dsimp [J₃, U₃, Iv₃, Ig₃, zv, zg, a, b, h_n, σ, HK]
      congr 1; congr 1
      · congr 1
        refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
        rw [uIcc_of_le hab] at hr₁
        refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
        rw [uIcc_of_le hr₁.1] at hr₂
        refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
        rw [uIcc_of_le hr₂.1] at hr₃
        rw [max_eq_right ((ht.nonneg n).trans hr₃.1)]
      · congr 1; congr 1
        refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
        rw [uIcc_of_le hab] at hr₁
        refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
        rw [uIcc_of_le hr₁.1] at hr₂
        refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
        rw [uIcc_of_le hr₂.1] at hr₃
        rw [max_eq_right ((ht.nonneg n).trans hr₃.1)]
    dsimp only [a, b, σ, hf1] at hexp hj1 hj2 hj3 ⊢
    rw [hexp, hj1, hj2, hj3]
    dsimp only [J₄, g₄, a, b, σ, HK]
    abel
  rw [heq_main]
  have tri1 := lpNorm_add_le one_le_two hJ₁_mem (hJ₂_mem.add (hJ₃_mem.add hJ₄_mem))
  have tri2 := lpNorm_add_le one_le_two hJ₂_mem (hJ₃_mem.add hJ₄_mem)
  have tri3 := lpNorm_add_le one_le_two hJ₃_mem hJ₄_mem
  calc lpNorm P 2 (fun ω ↦ J₁ ω + (J₂ ω + (J₃ ω + J₄ ω)))
      ≤ lpNorm P 2 J₁ + (lpNorm P 2 J₂ + (lpNorm P 2 J₃ + lpNorm P 2 J₄)) :=
        tri1.trans (add_le_add_right (tri2.trans (add_le_add_right tri3 _)) _)
    _ ≤ (1 / 6) * M₂ * constC3 d 4 γ u M h_n * constCAbsWVRep d 4 γ u M h_n * (d : ℝ) *
          h_n ^ ((7 : ℝ) / 2) +
        ((4 / 35) * M₂ * constC4Rep d 4 γ u M h_n * constCX d 4 u * (d : ℝ) *
          h_n ^ ((7 : ℝ) / 2) +
        (M * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((8 / 105) * γ * constC4Rep d 2 γ u M h_n +
          (1 / 6) * γ * σ * constCK d 2 +
          (1 / 24) * u * M * constC3 d 2 γ u M h_n * h_n) * (d : ℝ) *
          h_n ^ ((7 : ℝ) / 2) +
        (1 / 6) * M₂ * σ * constCWX d 4 γ u M h_n * constCK d 4 * (d : ℝ) *
          h_n ^ ((7 : ℝ) / 2))) := by
        linarith [hJ₁_bd, hJ₂_bd, hJ₃_bd, hJ₄_bd]
    _ = constC7Rep d γ u M M₂ h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
        dsimp [constC7Rep, σ]; ring

end HessianLocalEstimate

end Papers.arxiv_2101_03446
