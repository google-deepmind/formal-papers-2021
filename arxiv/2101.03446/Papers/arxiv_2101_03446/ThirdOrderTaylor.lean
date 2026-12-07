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

public import Papers.arxiv_2101_03446.HessianEstimates

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Third-Order Taylor Remainders and Conditional Gradient Estimates (Appendix D.2, Part 1)

Formalizes the first half of Appendix D.2 (`\subsection{Both the Hessian and third derivative of f
are Lipschitz}`, `.tex` lines 2069–2174) of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* `gradRemUld` (`R_n(t)`) and `gradRemArc` (`\wideparen{R}_n(t)`): third-order gradient Taylor
  remainders on `[t_n, t_{n+1}]`.
* **High-order Taylor expansion and remainder bounds (`thm:high_order_taylor`)**:
  `grad_uldX_high_order_taylor`, `grad_arcX_high_order_taylor`, `lpNorm_gradRemUld_le`, and
  `lpNorm_gradRemArc_le`.
* `constC9Rep`: repaired conditional gradient deviation constant (`L2136–2137`), restoring `σ` on
  `constCK d 4`, using `constCWVRep`, and correcting the arithmetic coefficients `(14/25 → 2/3)`
  and `(1/6 → 2/9)`.
* **Conditional mean gradient deviation estimate (`thm:fx_third_estimate`)**:
  `lpNorm_condExp_grad_arcX_sub_uldX_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section ThirdOrderLocalConstants

/-- Dimension scaling `(√d * √d) * √d = d^{3/2}` for all `d : ℕ` (including `d = 0`). -/
lemma sqrt_mul_sqrt_mul_sqrt (d : ℕ) :
    √(d : ℝ) * √(d : ℝ) * √(d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [Real.mul_self_sqrt (Nat.cast_nonneg d), Real.sqrt_eq_rpow,
    ← Real.rpow_one_add' (Nat.cast_nonneg d) (by norm_num)]
  congr 1; norm_num

lemma constC8_1_nonneg (d : ℕ) {u M₃ : ℝ} (hM₃ : 0 ≤ M₃) :
    0 ≤ constC8_1 d u M₃ := by
  rw [constC8_1_def]
  have hcx := constCX_nonneg d 4 (u := u)
  positivity

lemma constC8_2_nonneg (d : ℕ) {γ u M M₃ h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hM₃ : 0 ≤ M₃) (hh : 0 ≤ h) :
    0 ≤ constC8_2 d γ u M M₃ h := by
  rw [constC8_2_def]
  have hcwx := constCWX_nonneg d 4 hγ hu hM hh
  positivity

lemma constC8Third_nonneg (d : ℕ) {γ u M M₃ h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hM₃ : 0 ≤ M₃) (hh : 0 ≤ h) :
    0 ≤ constC8Third d γ u M M₃ h := by
  rw [constC8Third_def]
  exact add_nonneg (constC8_1_nonneg d hM₃) (constC8_2_nonneg d hγ hu hM hM₃ hh)

/-- Repaired constant `C_9^{rep}` for `thm:fx_third_estimate` (`L2136–2137`):
restores `sigmaVal γ u` on `constCK d 4`, uses `constCWVRep d 4`, and repairs `(2/5 + 4/15 = 2/3)`
(printed as `14/25`) and `((1/3)*(2/3) = 2/9)` on `constCV d 4 ^ 2` (printed as `1/6`). -/
noncomputable def constC9Rep (d : ℕ) (γ u M M₂ h : ℝ) : ℝ :=
  M₂ * ((2 / 9) * constCWVRep d 4 γ u M h ^ 2 +
      (2 / 3) * constCWVRep d 4 γ u M h * (sigmaVal γ u * constCK d 4) +
      (1 / 2) * (sigmaVal γ u * constCK d 4) ^ 2 +
      (2 / 9) * constCV d 4 γ u M h ^ 2) +
    (1 / 3) * M * constC5 d 2 γ u M h * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h +
    (1 / 3) * M₂ * constC5 d 4 γ u M h * constCAbsV d 4 u * h ^ ((3 : ℝ) / 2)

lemma constC9Rep_def (d : ℕ) (γ u M M₂ h : ℝ) :
    constC9Rep d γ u M M₂ h =
      M₂ * ((2 / 9) * constCWVRep d 4 γ u M h ^ 2 +
          (2 / 3) * constCWVRep d 4 γ u M h * (sigmaVal γ u * constCK d 4) +
          (1 / 2) * (sigmaVal γ u * constCK d 4) ^ 2 +
          (2 / 9) * constCV d 4 γ u M h ^ 2) +
        (1 / 3) * M * constC5 d 2 γ u M h * (d : ℝ) ^ (-(1 / 2 : ℝ)) * √h +
        (1 / 3) * M₂ * constC5 d 4 γ u M h * constCAbsV d 4 u * h ^ ((3 : ℝ) / 2) := rfl

lemma constC9Rep_nonneg (d : ℕ) {γ u M M₂ h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hh : 0 ≤ h) :
    0 ≤ constC9Rep d γ u M M₂ h := by
  unfold constC9Rep
  have hcwv := constCWVRep_nonneg d 4 hγ hu hM hh
  have hck := constCK_nonneg d 4
  have hσ := sigmaVal_nonneg γ u
  have hc5_2 := constC5_nonneg d 2 hγ hu hM hh
  have hc5_4 := constC5_nonneg d 4 hγ hu hM hh
  have habsv := constCAbsV_nonneg d 4 (u := u)
  have hd : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  positivity

/-- True-diffusion third-order gradient Taylor remainder `R_n(r)` (`thm:high_order_taylor`,
`L2086, L2110`). -/
noncomputable def gradRemUld {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (t : ℕ → ℝ)
    (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (r : ℝ) : Euc d :=
  ∫ s in (t n)..r, ∫ q in (t n)..s,
    (thirdDerivMap f (uldX γ u f W z₀ q) - thirdDerivMap f (uldX γ u f W z₀ (t n)))
      (uldV γ u f W z₀ q) (uldV γ u f W z₀ s)

/-- Shifted-ODE third-order gradient Taylor remainder `\wideparen{R}_n(r)`
(`thm:high_order_taylor`, `L2087, L2119`). -/
noncomputable def gradRemArc {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf1 : HasC1ULDBounds m M f) (γ u : ℝ) (t : ℕ → ℝ)
    (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (r : ℝ) : Euc d :=
  let wv' : ℝ → Euc d := fun τ ↦
    arcV hf1 γ u t W z₀ n τ +
      sigmaVal γ u • (brownianH W (t n) (t (n + 1)) + (6 : ℝ) • brownianK W (t n) (t (n + 1)))
  ∫ s in (t n)..r, ∫ q in (t n)..s,
    (thirdDerivMap f (arcX hf1 γ u t W z₀ n q) - thirdDerivMap f (uldX γ u f W z₀ (t n)))
      (wv' q) (wv' s)

end ThirdOrderLocalConstants

section TriangularIntegralAndCondExpHelpers

/-- Continuity of `s ↦ ∫ q in a..s, F q s` on `Icc a b` for bounded separately continuous `F`. -/
private lemma continuousOn_diag_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b C : ℝ} (hab : a ≤ b) (_hC : 0 ≤ C) {F : ℝ → ℝ → E}
    (hFq : ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ F q s) (Icc a b))
    (hFs : ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ F q s) (Icc a b))
    (hF_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ‖F q s‖ ≤ C) :
    ContinuousOn (fun s ↦ ∫ q in a..s, F q s) (Icc a b) := by
  intro s₀ hs₀
  have hint_on : ∀ s ∈ Icc a b, ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b →
      IntervalIntegrable (fun q ↦ F q s) volume u v := fun s hs u v hu hv ↦ by
    have hsub : uIcc u v ⊆ Icc a b := uIcc_subset_Icc hu hv
    exact ((hFq s hs).mono hsub).intervalIntegrable
  have h1 : ContinuousWithinAt (fun s ↦ ∫ q in a..s₀, F q s) (Icc a b) s₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ C)
      (eventually_nhdsWithin_of_forall fun s hs ↦
        ((hFq s hs).mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hab⟩ hs₀))
          ).aestronglyMeasurable measurableSet_uIoc)
      (eventually_nhdsWithin_of_forall fun s hs ↦ ae_of_all volume fun q hq ↦
        hF_bd q (uIcc_subset_Icc ⟨le_rfl, hab⟩ hs₀ (uIoc_subset_uIcc hq)) s hs)
      intervalIntegrable_const
      (ae_of_all volume fun q hq ↦
        hFs q (uIcc_subset_Icc ⟨le_rfl, hab⟩ hs₀ (uIoc_subset_uIcc hq)) s₀ hs₀)
  have h2 : Tendsto (fun s ↦ ∫ q in s₀..s, F q s) (𝓝[Icc a b] s₀) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ C * |s - s₀|)
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_) ?_
    · exact intervalIntegral.norm_integral_le_of_norm_le_const fun q hq ↦
        hF_bd q (uIcc_subset_Icc hs₀ hs (uIoc_subset_uIcc hq)) s hs
    · have ht : Tendsto (fun s : ℝ ↦ C * |s - s₀|) (𝓝 s₀) (𝓝 (C * |s₀ - s₀|)) :=
        ((continuous_id.sub continuous_const).abs.const_mul C).continuousAt
      simpa using ht.mono_left nhdsWithin_le_nhds
  have hsum := h1.tendsto.add h2
  rw [add_zero] at hsum
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_) hsum
  exact intervalIntegral.integral_add_adjacent_intervals
    (hint_on s hs a s₀ ⟨le_rfl, hab⟩ hs₀) (hint_on s hs s₀ s hs₀ hs)

/-- Strong measurability of `ω ↦ ∫ q in a..s, g q ω` from joint strong measurability and pathwise
continuity on `Icc a s`. -/
private lemma stronglyMeasurable_intervalIntegral_of_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a s : ℝ} (has : a ≤ s)
    {g : ℝ → Ω → E}
    (hg_unc : StronglyMeasurable (Function.uncurry g))
    (hg_cont : ∀ ω, ContinuousOn (fun q ↦ g q ω) (Icc a s)) :
    StronglyMeasurable (fun ω ↦ ∫ q in a..s, g q ω) := by
  rcases eq_or_lt_of_le has with rfl | hlt
  · simp [stronglyMeasurable_const]
  let rPt : ℕ → ℕ → ℝ := fun N k ↦ a + (k : ℝ) * ((s - a) / (N + 1 : ℝ))
  let S : ℕ → Ω → E := fun N ω ↦
    (((s - a) / (N + 1 : ℝ) : ℝ)) • ∑ k ∈ Finset.range (N + 1), g (rPt N k) ω
  have hSm : ∀ N, StronglyMeasurable (S N) := fun N ↦ by
    have hterm : ∀ k ∈ Finset.range (N + 1),
        StronglyMeasurable (fun ω ↦ g (rPt N k) ω) := fun k _ ↦
      hg_unc.comp_measurable (measurable_const.prodMk measurable_id)
    have hsum := (Finset.stronglyMeasurable_sum (Finset.range (N + 1)) hterm).const_smul
      ((s - a) / (N + 1 : ℝ))
    have heq : S N =
        (((s - a) / (N + 1 : ℝ)) • ∑ i ∈ Finset.range (N + 1), fun ω ↦ g (rPt N i) ω) :=
      funext fun ω ↦ by simp [S, Finset.sum_apply]
    rwa [heq]
  exact stronglyMeasurable_of_tendsto atTop hSm (tendsto_pi_nhds.2 fun ω ↦
    tendsto_riemannSum_integral hlt (hg_cont ω))

/-- Unconditional `L_2` membership and triangular Minkowski bound on
`∫ s in a..r, ∫ q in a..s, G`. -/
lemma memLp_and_lpNorm_triIntegral_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b r : ℝ} (hab : a ≤ b) (hr : r ∈ Icc a b)
    {G : ℝ → ℝ → Ω → E}
    (hG_unc : ∀ s ∈ Icc a b, StronglyMeasurable (Function.uncurry fun q ω ↦ G q s ω))
    (hG_cont_q : ∀ ω, ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ G q s ω) (Icc a b))
    (hG_cont_s : ∀ ω, ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ G q s ω) (Icc a b))
    {BG : Ω → ℝ} (hBG : MemLp BG (ENNReal.ofReal 2) P)
    (hG_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ω, ‖G q s ω‖ ≤ BG ω)
    {ψ : ℝ → ℝ → ℝ}
    (hψ_cont_q : ∀ s ∈ Icc a r, ContinuousOn (fun q ↦ ψ q s) (Icc a r))
    (hψ_cont_s : ContinuousOn (fun s ↦ ∫ q in a..s, ψ q s) (Icc a r))
    (hψ_bd : ∀ s ∈ Icc a r, ∀ q ∈ Icc a s, lpNorm P 2 (G q s) ≤ ψ q s) :
    MemLp (fun ω ↦ ∫ s in a..r, ∫ q in a..s, G q s ω) (ENNReal.ofReal 2) P ∧
    lpNorm P 2 (fun ω ↦ ∫ s in a..r, ∫ q in a..s, G q s ω) ≤
      ∫ s in a..r, ∫ q in a..s, ψ q s := by
  have hBG_nn : ∀ ω, 0 ≤ BG ω := fun ω ↦
    (norm_nonneg _).trans (hG_bd a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩ ω)
  let pr := projIcc a b hab
  let J : ℝ → Ω → E := fun s ω ↦ ∫ q in a..(pr s : ℝ), G q (pr s : ℝ) ω
  have hJ_eq : ∀ s ∈ Icc a b, ∀ ω, J s ω = ∫ q in a..s, G q s ω := fun s hs ω ↦ by
    simp [J, pr, projIcc_of_mem hab hs]
  have hJ_cont : ∀ ω, Continuous (fun s ↦ J s ω) := fun ω ↦ by
    have hc_on : ContinuousOn (fun u ↦ ∫ q in a..u, G q u ω) (Icc a b) :=
      continuousOn_diag_intervalIntegral hab (hBG_nn ω) (hG_cont_q ω) (hG_cont_s ω)
        (fun q hq s hs ↦ hG_bd q hq s hs ω)
    exact hc_on.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (pr s).2
  have hJ_sm : ∀ s : ℝ, StronglyMeasurable (J s) := fun s ↦
    stronglyMeasurable_intervalIntegral_of_le (pr s).2.1 (hG_unc (pr s) (pr s).2)
      fun ω ↦ (hG_cont_q ω (pr s) (pr s).2).mono (Icc_subset_Icc_right (pr s).2.2)
  have hJ_unc : StronglyMeasurable (Function.uncurry J) :=
    stronglyMeasurable_uncurry_of_continuous hJ_cont hJ_sm
  have hG_mem : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, MemLp (G q s) (ENNReal.ofReal 2) P :=
    fun q hq s hs ↦ hBG.mono'
      ((hG_unc s hs).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hG_bd q hq s hs ω)
  have hJ_bd : ∀ s ∈ Icc a b, ∀ ω, ‖J s ω‖ ≤ (b - a) * BG ω := fun s hs ω ↦ by
    rw [hJ_eq s hs ω]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := BG ω) fun q hq ↦
      hG_bd q (uIcc_subset_Icc ⟨le_rfl, hab⟩ hs (uIoc_subset_uIcc hq)) s hs ω
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
    exact h1.trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) (hBG_nn ω)).trans_eq (mul_comm _ _))
  have hJ_mem : ∀ s ∈ Icc a b, MemLp (J s) (ENNReal.ofReal 2) P := fun s hs ↦
    (hBG.const_mul (b - a)).mono' (hJ_sm s).aestronglyMeasurable (ae_of_all P fun ω ↦ hJ_bd s hs ω)
  obtain ⟨hZ_mem, hZ_le⟩ := memLp_and_lpNorm_intervalIntegral_le hab hr one_le_two hJ_unc
    (fun ω ↦ (hJ_cont ω).continuousOn) hJ_mem (hBG.const_mul (b - a)) hJ_bd
  have hZ_congr : (fun ω ↦ ∫ s in a..r, J s ω) =
      fun ω ↦ ∫ s in a..r, ∫ q in a..s, G q s ω :=
    funext fun ω ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs
      exact hJ_eq s ⟨hs.1, hs.2.trans hr.2⟩ ω
  rw [hZ_congr] at hZ_mem hZ_le
  refine ⟨hZ_mem, hZ_le.trans ?_⟩
  have hJ_lp_cont : ContinuousOn (fun s ↦ lpNorm P 2 (J s)) (Icc a r) :=
    (continuousOn_lpNorm_of_dominated hab one_le_two (fun ω ↦ (hJ_cont ω).continuousOn)
      (fun s hs ↦ (hJ_mem s hs).aestronglyMeasurable) (hBG.const_mul (b - a)) hJ_bd).mono
      (Icc_subset_Icc_right hr.2)
  refine intervalIntegral.integral_mono_on hr.1 (hJ_lp_cont.intervalIntegrable_of_Icc hr.1)
    (hψ_cont_s.intervalIntegrable_of_Icc hr.1) fun s hs ↦ ?_
  have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
  have hpt : J s = fun ω ↦ ∫ q in a..s, G q s ω := funext (hJ_eq s hs_ab)
  rw [hpt]
  obtain ⟨_, hJs_le⟩ := memLp_and_lpNorm_intervalIntegral_le hab hs_ab one_le_two
    (hG_unc s hs_ab) (fun ω ↦ hG_cont_q ω s hs_ab) (fun q hq ↦ hG_mem q hq s hs_ab)
    hBG (fun q hq ω ↦ hG_bd q hq s hs_ab ω)
  have hlp_q_cont : ContinuousOn (fun q ↦ lpNorm P 2 (G q s)) (Icc a s) :=
    (continuousOn_lpNorm_of_dominated hab one_le_two (fun ω ↦ hG_cont_q ω s hs_ab)
      (fun q hq ↦ (hG_mem q hq s hs_ab).aestronglyMeasurable) hBG
      (fun q hq ω ↦ hG_bd q hq s hs_ab ω)).mono (Icc_subset_Icc_right hs_ab.2)
  exact hJs_le.trans (intervalIntegral.integral_mono_on hs.1
    (hlp_q_cont.intervalIntegrable_of_Icc hs.1)
    (((hψ_cont_q s hs).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    (hψ_bd s hs))

/-- Conditional `L_2` triangular Minkowski bound on `P[∫ s in a..r, ∫ q in a..s, G | m]`. -/
lemma lpNorm_condExp_triIntegral_le {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {a b r : ℝ} (hab : a ≤ b)
    (hr : r ∈ Icc a b) {G : ℝ → ℝ → Ω → E}
    (hG_unc : ∀ s ∈ Icc a b, StronglyMeasurable (Function.uncurry fun q ω ↦ G q s ω))
    (hG_cont_q : ∀ ω, ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ G q s ω) (Icc a b))
    (hG_cont_s : ∀ ω, ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ G q s ω) (Icc a b))
    {BG : Ω → ℝ} (hBG : MemLp BG (ENNReal.ofReal 2) P)
    (hG_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ω, ‖G q s ω‖ ≤ BG ω)
    {ψ : ℝ → ℝ → ℝ}
    (hψ_cont_q : ∀ s ∈ Icc a r, ContinuousOn (fun q ↦ ψ q s) (Icc a r))
    (hψ_cont_s : ContinuousOn (fun s ↦ ∫ q in a..s, ψ q s) (Icc a r))
    (hψ_bd : ∀ s ∈ Icc a r, ∀ q ∈ Icc a s, lpNorm P 2 (P[G q s | m]) ≤ ψ q s) :
    lpNorm P 2 (P[fun ω ↦ ∫ s in a..r, ∫ q in a..s, G q s ω | m]) ≤
      ∫ s in a..r, ∫ q in a..s, ψ q s := by
  have hBG_nn : ∀ ω, 0 ≤ BG ω := fun ω ↦
    (norm_nonneg _).trans (hG_bd a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩ ω)
  let pr := projIcc a b hab
  let J : ℝ → Ω → E := fun s ω ↦ ∫ q in a..(pr s : ℝ), G q (pr s : ℝ) ω
  have hJ_eq : ∀ s ∈ Icc a b, ∀ ω, J s ω = ∫ q in a..s, G q s ω := fun s hs ω ↦ by
    simp [J, pr, projIcc_of_mem hab hs]
  have hJ_cont : ∀ ω, Continuous (fun s ↦ J s ω) := fun ω ↦ by
    have hc_on : ContinuousOn (fun u ↦ ∫ q in a..u, G q u ω) (Icc a b) :=
      continuousOn_diag_intervalIntegral hab (hBG_nn ω) (hG_cont_q ω) (hG_cont_s ω)
        (fun q hq s hs ↦ hG_bd q hq s hs ω)
    exact hc_on.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (pr s).2
  have hJ_sm : ∀ s : ℝ, StronglyMeasurable (J s) := fun s ↦
    stronglyMeasurable_intervalIntegral_of_le (pr s).2.1 (hG_unc (pr s) (pr s).2)
      fun ω ↦ (hG_cont_q ω (pr s) (pr s).2).mono (Icc_subset_Icc_right (pr s).2.2)
  have hJ_unc : StronglyMeasurable (Function.uncurry J) :=
    stronglyMeasurable_uncurry_of_continuous hJ_cont hJ_sm
  have hG_mem : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, MemLp (G q s) (ENNReal.ofReal 2) P :=
    fun q hq s hs ↦ hBG.mono'
      ((hG_unc s hs).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hG_bd q hq s hs ω)
  have hJ_bd : ∀ s ∈ Icc a b, ∀ ω, ‖J s ω‖ ≤ (b - a) * BG ω := fun s hs ω ↦ by
    rw [hJ_eq s hs ω]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := BG ω) fun q hq ↦
      hG_bd q (uIcc_subset_Icc ⟨le_rfl, hab⟩ hs (uIoc_subset_uIcc hq)) s hs ω
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
    exact h1.trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) (hBG_nn ω)).trans_eq (mul_comm _ _))
  have hJ_mem : ∀ s ∈ Icc a b, MemLp (J s) (ENNReal.ofReal 2) P := fun s hs ↦
    (hBG.const_mul (b - a)).mono' (hJ_sm s).aestronglyMeasurable (ae_of_all P fun ω ↦ hJ_bd s hs ω)
  have hZ_congr : (fun ω ↦ ∫ s in a..r, ∫ q in a..s, G q s ω) =
      fun ω ↦ ∫ s in a..r, J s ω :=
    funext fun ω ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs
      exact (hJ_eq s ⟨hs.1, hs.2.trans hr.2⟩ ω).symm
  rw [hZ_congr]
  refine lpNorm_condExp_intervalIntegral_le hm hab hr one_le_two hJ_unc
    (fun ω ↦ (hJ_cont ω).continuousOn) hJ_mem (hBG.const_mul (b - a)) hJ_bd hψ_cont_s fun s hs ↦ ?_
  have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
  have hpt : J s = fun ω ↦ ∫ q in a..s, G q s ω := funext (hJ_eq s hs_ab)
  rw [hpt]
  exact lpNorm_condExp_intervalIntegral_le hm hab hs_ab one_le_two
    (hG_unc s hs_ab) (fun ω ↦ hG_cont_q ω s hs_ab) (fun q hq ↦ hG_mem q hq s hs_ab)
    hBG (fun q hq ω ↦ hG_bd q hq s hs_ab ω)
    ((hψ_cont_q s hs).mono (Icc_subset_Icc_right hs.2)) (hψ_bd s hs)

private lemma euc_eq_sum_single {d : ℕ} (v : Euc d) :
    v = ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma clm_apply_eq_double_sum {d : ℕ} (L : Euc d →L[ℝ] Euc d) (v : Euc d) :
    L v = ∑ k : Fin d, ∑ j : Fin d,
      ((L (EuclideanSpace.single j 1) k) * (v j)) • EuclideanSpace.single k (1 : ℝ) := by
  conv_lhs => rw [euc_eq_sum_single v]
  rw [map_sum]
  have h1 : ∀ j : Fin d, L ((v j) • EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin d, ((L (EuclideanSpace.single j 1) k) * (v j)) • EuclideanSpace.single k 1 :=
    fun j ↦ by
      conv_lhs => rw [map_smul, euc_eq_sum_single (L (EuclideanSpace.single j 1)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_comm]
  simp_rw [h1]
  exact Finset.sum_comm

private lemma condExp_smul_const_euc {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {d : ℕ} {φ : Ω → ℝ}
    (hφ : Integrable φ P) (e : Euc d) :
    P[fun ω ↦ φ ω • e | m] =ᵐ[P] fun ω ↦ P[φ | m] ω • e :=
  (ae_eq_condExp_of_forall_setIntegral_eq hm (hφ.smul_const e)
    (fun _ _ _ ↦ (integrable_condExp.smul_const e).integrableOn)
    (fun s hs _ ↦ by simp only [integral_smul_const, setIntegral_condExp hm hφ hs])
    (stronglyMeasurable_condExp.smul_const e).aestronglyMeasurable).symm

private lemma integrable_finset_sum_euc {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (s : Finset ι) (X : ι → Ω → Euc d)
    (hX : ∀ i ∈ s, Integrable (X i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = fun ω ↦ X a ω + ∑ i ∈ s, X i ω := by
        funext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hX a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

private lemma condExp_finset_sum_euc {Ω ι : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (s : Finset ι) (X : ι → Ω → Euc d)
    (hX : ∀ i ∈ s, Integrable (X i) P) :
    P[fun ω ↦ ∑ i ∈ s, X i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[X i | m] ω := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact Filter.EventuallyEq.of_eq condExp_zero
  | insert a s ha ih =>
      have hint_rest : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
        integrable_finset_sum_euc s X fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = X a + fun ω ↦ ∑ i ∈ s, X i ω := by
        funext ω; simp [Finset.sum_insert ha]
      rw [heq]
      filter_upwards [condExp_add (hX a (Finset.mem_insert_self a s)) hint_rest m,
        ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)] with ω h1 h2
      rw [Pi.add_apply] at h1
      rw [h1, h2, Finset.sum_insert ha]

private lemma condExp_coord_euc {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {d : ℕ} {Z : Ω → Euc d}
    (hZ : Integrable Z P) (j : Fin d) :
    P[fun ω ↦ Z ω j | m] =ᵐ[P] fun ω ↦ P[Z | m] ω j := by
  have hZj : ∀ i : Fin d, Integrable (fun ω ↦ Z ω i) P := fun i ↦
    hZ.norm.mono'
      (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable))
      (ae_of_all P fun ω ↦ PiLp.norm_apply_le (Z ω) i)
  have hexp : Z = fun ω ↦ ∑ i : Fin d, (Z ω i) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun ω ↦ euc_eq_sum_single (Z ω)
  have hsum := (Filter.EventuallyEq.of_eq (congrArg (fun f ↦ P[f | m]) hexp)).trans
    (condExp_finset_sum_euc Finset.univ
      (fun i ω ↦ (Z ω i) • EuclideanSpace.single i (1 : ℝ))
      fun i _ ↦ (hZj i).smul_const _)
  have hterm : ∀ i : Fin d,
      P[fun ω ↦ (Z ω i) • EuclideanSpace.single i (1 : ℝ) | m] =ᵐ[P]
        fun ω ↦ P[fun ω' ↦ Z ω' i | m] ω • EuclideanSpace.single i (1 : ℝ) :=
    fun i ↦ condExp_smul_const_euc hm (hZj i) _
  filter_upwards [hsum, ae_all_iff.2 hterm] with ω hω ht
  have hsum_eq : (∑ i : Fin d, P[fun ω' ↦ (Z ω' i) • EuclideanSpace.single i (1 : ℝ) | m] ω) =
      ∑ i : Fin d, P[fun ω' ↦ Z ω' i | m] ω • EuclideanSpace.single i (1 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ ht i
  have h1 : P[Z | m] ω j =
      (∑ i : Fin d, P[fun ω' ↦ Z ω' i | m] ω • EuclideanSpace.single i (1 : ℝ)) j := by
    rw [hω, hsum_eq]
  rw [h1]
  simp [Pi.single_apply]

/-- Pulling an `m`-measurable random operator `L : Ω → (Euc d →L[ℝ] Euc d)` out of `P[· | m]`. -/
lemma condExp_clm_apply_of_stronglyMeasurable {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {d : ℕ}
    {L : Ω → (Euc d →L[ℝ] Euc d)} {Z : Ω → Euc d}
    (hL_sm : ∀ j k : Fin d, StronglyMeasurable[m] (fun ω ↦ L ω (EuclideanSpace.single j 1) k))
    (hZ_int : Integrable Z P)
    (hLZ_int : ∀ j k : Fin d,
      Integrable (fun ω ↦ (L ω (EuclideanSpace.single j 1) k) * (Z ω j)) P) :
    P[fun ω ↦ L ω (Z ω) | m] =ᵐ[P] fun ω ↦ L ω (P[Z | m] ω) := by
  have hZj_int : ∀ j : Fin d, Integrable (fun ω ↦ Z ω j) P := fun j ↦
    hZ_int.norm.mono'
      ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hZ_int.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ PiLp.norm_apply_le (Z ω) j)
  have hexp : (fun ω ↦ L ω (Z ω)) = fun ω ↦ ∑ k : Fin d, ∑ j : Fin d,
      ((L ω (EuclideanSpace.single j 1) k) * (Z ω j)) • EuclideanSpace.single k (1 : ℝ) :=
    funext fun ω ↦ clm_apply_eq_double_sum (L ω) (Z ω)
  rw [hexp]
  have hout := condExp_finset_sum_euc (m := m) Finset.univ
    (fun k ω ↦ ∑ j : Fin d,
      ((L ω (EuclideanSpace.single j 1) k) * (Z ω j)) • EuclideanSpace.single k (1 : ℝ))
    fun k _ ↦ integrable_finset_sum_euc Finset.univ _ fun j _ ↦ (hLZ_int j k).smul_const _
  have hin : ∀ k : Fin d,
      P[fun ω ↦ ∑ j : Fin d,
          ((L ω (EuclideanSpace.single j 1) k) * (Z ω j)) • EuclideanSpace.single k (1 : ℝ) | m]
        =ᵐ[P]
      fun ω ↦ ∑ j : Fin d,
        P[fun ω' ↦ ((L ω' (EuclideanSpace.single j 1) k) * (Z ω' j)) •
          EuclideanSpace.single k (1 : ℝ) | m] ω :=
    fun k ↦ condExp_finset_sum_euc Finset.univ _ fun j _ ↦ (hLZ_int j k).smul_const _
  have hsmul : ∀ j k : Fin d,
      P[fun ω ↦ ((L ω (EuclideanSpace.single j 1) k) * (Z ω j)) •
          EuclideanSpace.single k (1 : ℝ) | m] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ (L ω' (EuclideanSpace.single j 1) k) * (Z ω' j) | m] ω •
          EuclideanSpace.single k (1 : ℝ) :=
    fun j k ↦ condExp_smul_const_euc hm (hLZ_int j k) _
  have hmul : ∀ j k : Fin d,
      P[fun ω ↦ (L ω (EuclideanSpace.single j 1) k) * (Z ω j) | m] =ᵐ[P]
      fun ω ↦ (L ω (EuclideanSpace.single j 1) k) * P[fun ω' ↦ Z ω' j | m] ω :=
    fun j k ↦ condExp_mul_of_stronglyMeasurable_left (hL_sm j k) (hLZ_int j k) (hZj_int j)
  have hcoord : ∀ j : Fin d, P[fun ω ↦ Z ω j | m] =ᵐ[P] fun ω ↦ P[Z | m] ω j :=
    condExp_coord_euc hm hZ_int
  filter_upwards [hout, ae_all_iff.2 hin,
    ae_all_iff.2 fun j ↦ ae_all_iff.2 (hsmul j),
    ae_all_iff.2 fun j ↦ ae_all_iff.2 (hmul j),
    ae_all_iff.2 hcoord] with ω hω_out hω_in hω_sm hω_mul hω_c
  rw [hω_out, clm_apply_eq_double_sum (L ω) (P[Z | m] ω)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hω_in k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hω_sm j k, hω_mul j k, hω_c j]

end TriangularIntegralAndCondExpHelpers

section HighOrderTaylorAndThirdEstimate

/-- **High-order Taylor expansion of the exact gradient (`thm:high_order_taylor`, `L2086`)**:
Third-order Taylor expansion of `∇f(x_r)` around `x_{t_n}` with remainder `gradRemUld`. -/
theorem grad_uldX_high_order_taylor {d : ℕ} {m M M₃ : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : HasLipschitzThirdDeriv M₃ f) (γ u : ℝ)
    (t : ℕ → ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) (r : ℝ) :
    gradient f (uldX γ u f W z₀ r) =
      gradient f (uldX γ u f W z₀ (t n)) +
        hessianOperator f (uldX γ u f W z₀ (t n)) (uldX γ u f W z₀ r - uldX γ u f W z₀ (t n)) +
        (∫ s in (t n)..r,
          thirdDerivMap f (uldX γ u f W z₀ (t n))
            (uldX γ u f W z₀ s - uldX γ u f W z₀ (t n)) (uldV γ u f W z₀ s)) +
        gradRemUld γ u f t W z₀ n r :=
  grad_uldX_expansion hf hf3.contDiff γ u hW z₀ n r

/-- **High-order Taylor expansion of the shifted-ODE gradient (`thm:high_order_taylor`, `L2087`)**:
Third-order Taylor expansion of `∇f(\wx_r)` around `x_{t_n}` with remainder `gradRemArc`. -/
theorem grad_arcX_high_order_taylor {d : ℕ} {m M M₃ : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : HasLipschitzThirdDeriv M₃ f) (γ u : ℝ)
    (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (r : ℝ) :
    let hf1 := hf.toHasC1ULDBounds
    gradient f (arcX hf1 γ u t W z₀ n r) =
      gradient f (uldX γ u f W z₀ (t n)) +
        hessianOperator f (uldX γ u f W z₀ (t n))
          (arcX hf1 γ u t W z₀ n r - uldX γ u f W z₀ (t n)) +
        (∫ s in (t n)..r,
          thirdDerivMap f (uldX γ u f W z₀ (t n))
            (arcX hf1 γ u t W z₀ n s - uldX γ u f W z₀ (t n))
            (arcV hf1 γ u t W z₀ n s +
              sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
                (6 : ℝ) • brownianK W (t n) (t (n + 1))))) +
        gradRemArc hf1 γ u t W z₀ n r :=
  grad_arcX_expansion hf hf3.contDiff γ u t W z₀ n r

/-- **High-order Taylor remainder bound for the exact gradient (`thm:high_order_taylor`,
`eq:small_remainder_r`, `L2091`)**:
`‖R_n(r)‖_{L_2} ≤ constC8_1 d u M₃ * d^{3/2} * (r - t_n)^3` for `r ∈ [t_n, t_{n+1}]`. -/
theorem memLp_and_lpNorm_gradRemUld_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₃ γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf3 : HasLipschitzThirdDeriv M₃ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (t n) (t (n + 1))) :
    MemLp (fun ω ↦ gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r) (ENNReal.ofReal 2) P ∧
    lpNorm P 2 (fun ω ↦ gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
      constC8_1 d u M₃ * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - t n) ^ 3 := by
  have hP := hW.isProbabilityMeasure
  let hf1 := hf.toHasC1ULDBounds
  let a := t n
  let b := t (n + 1)
  have hab : a ≤ b := ht.le_succ n
  have hM₃ : 0 ≤ M₃ := hf3.hM₃
  have hz₀_m4 := memLp_of_hasLaw_uldGibbs (p := 4) hu hf1 hz₀_law
  have hz₀_m8 := memLp_of_hasLaw_uldGibbs (p := 8) hu hf1 hz₀_law
  obtain ⟨B, hB_mem8, hB_bd⟩ := exists_step_lp_envelope hW hf1 γ u ht hz₀ (by norm_num) hz₀_m8 n
  have hB3_mem : MemLp (fun ω ↦ M₃ * B ω ^ 3) (ENNReal.ofReal 2) P := by
    have hB6 : MemLp (fun ω ↦ B ω ^ 3) (ENNReal.ofReal 2) P := by
      refine memLp_iff_lpNorm_lt_top (by norm_num)
        ((hB_mem8.aestronglyMeasurable.pow 3)) ?_
      have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦
        (norm_nonneg _).trans (hB_bd a ⟨le_rfl, hab⟩ ω).1
      have hB6_mem : MemLp B (ENNReal.ofReal 6) P :=
        hB_mem8.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num))
      have hi : Integrable (fun ω ↦ ‖B ω‖ ^ (6 : ℝ)) P := by
        simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6)] using
          hB6_mem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      refine hi.congr (ae_of_all P fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (pow_nonneg (hB_nn ω) 3), Real.norm_of_nonneg (hB_nn ω),
        ← Real.rpow_natCast (B ω) 3, ← Real.rpow_mul (hB_nn ω)]
      congr 1; norm_num
    exact hB6.const_mul M₃
  have hu_uld := stronglyMeasurable_uncurry_uldFlow hW hf1 γ u hz₀
  have hu_x : StronglyMeasurable
      (Function.uncurry fun q ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 q)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable hu_uld
  have hu_v : StronglyMeasurable
      (Function.uncurry fun q ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 q)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hu_uld
  have hxa_sm : StronglyMeasurable (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uldFlow_nonneg hW hf1 γ u hz₀ (ht.nonneg n))
  have hd3_cont := hf3.continuous_thirdDerivMap
  let G : ℝ → ℝ → Ω → Euc d := fun q s ω ↦
    (thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 q)) -
      thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a))
      (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 q))
      (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s))
  have hG_unc : ∀ s ∈ Icc a b, StronglyMeasurable (Function.uncurry fun q ω ↦ G q s ω) :=
    fun s _ ↦ by
      have hvs : StronglyMeasurable
          (fun p : ℝ × Ω ↦ uldV γ u f (fun τ ↦ W τ p.2) (z₀ p.2) (max 0 s)) :=
        (hu_v.comp_measurable (measurable_const.prodMk measurable_id)).comp_measurable
          measurable_snd
      have hclm1 : StronglyMeasurable (fun p : ℝ × Ω ↦
          (thirdDerivMap f (uldX γ u f (fun τ ↦ W τ p.2) (z₀ p.2) (max 0 p.1)) -
            thirdDerivMap f (uldX γ u f (fun τ ↦ W τ p.2) (z₀ p.2) a))
            (uldV γ u f (fun τ ↦ W τ p.2) (z₀ p.2) (max 0 p.1))) :=
        (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
          (((hd3_cont.comp_stronglyMeasurable hu_x).sub
            ((hd3_cont.comp_stronglyMeasurable hxa_sm).comp_measurable measurable_snd)).prodMk hu_v)
      exact (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hclm1.prodMk hvs)
  have hG_cont_q : ∀ ω, ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ G q s ω) (Icc a b) := fun ω s _ ↦
    ((((hd3_cont.comp ((continuous_uldX hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id))).sub continuous_const).clm_apply
      ((continuous_uldV hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id))).clm_apply continuous_const).continuousOn
  have hG_cont_s : ∀ ω, ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ G q s ω) (Icc a b) := fun ω q _ ↦
    (continuous_const.clm_apply ((continuous_uldV hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id))).continuousOn
  have hG_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ω, ‖G q s ω‖ ≤ 2 * M₃ * B ω ^ 3 :=
    fun q hq s hs ω ↦ by
      have hq0 : 0 ≤ q := (ht.nonneg n).trans hq.1
      have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1
      have hB_nn : 0 ≤ B ω := (norm_nonneg _).trans (hB_bd a ⟨le_rfl, hab⟩ ω).1
      have hdx : ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) q - uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤
          2 * B ω := by
        have h1 : ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) q‖ ≤ B ω :=
          (norm_fst_le_vec2 _).trans (hB_bd q hq ω).1
        have h2 : ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤ B ω :=
          (norm_fst_le_vec2 _).trans (hB_bd a ⟨le_rfl, hab⟩ ω).1
        exact (norm_sub_le _ _).trans (by linarith)
      have hvq : ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) q‖ ≤ B ω :=
        (norm_snd_le_vec2 _).trans (hB_bd q hq ω).1
      have hvs : ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s‖ ≤ B ω :=
        (norm_snd_le_vec2 _).trans (hB_bd s hs ω).1
      dsimp only [G]
      rw [max_eq_right hq0, max_eq_right hs0]
      calc ‖(thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) q) -
              thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a))
              (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) q) (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s)‖
          ≤ ‖thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) q) -
              thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)‖ *
              ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) q‖ * ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (M₃ * (2 * B ω)) * B ω * B ω := by
            have hl := (hf3.lipThird _ _).trans (mul_le_mul_of_nonneg_left hdx hM₃)
            exact mul_le_mul (mul_le_mul hl hvq (norm_nonneg _) (by positivity)) hvs
              (norm_nonneg _) (by positivity)
        _ = 2 * (M₃ * B ω ^ 3) := by ring
        _ = 2 * M₃ * B ω ^ 3 := by ring
  let K₁ : ℝ := M₃ * constCX d 4 u * constCAbsV d 8 u ^ 2 * (d : ℝ) ^ ((3 : ℝ) / 2)
  have hψ_bd : ∀ s ∈ Icc a r, ∀ q ∈ Icc a s, lpNorm P 2 (G q s) ≤ K₁ * (q - a) :=
    fun s hs q hq ↦ by
      have hq_ab : q ∈ Icc a b := ⟨hq.1, (hq.2.trans hs.2).trans hr.2⟩
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
      have hq0 : 0 ≤ q := (ht.nonneg n).trans hq.1
      have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1
      have hpt : G q s = fun ω ↦
          (thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) q) -
            thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a))
            (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) q) (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) := by
        funext ω; dsimp [G]; rw [max_eq_right hq0, max_eq_right hs0]
      rw [hpt]
      have hxq_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨hq0, hq_ab.2⟩ hz₀_m4
      have hxa_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨ht.nonneg n, hab⟩ hz₀_m4
      have hvq_m8 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨hq0, hq_ab.2⟩ hz₀_m8
      have hvs_m8 := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨hs0, hs_ab.2⟩ hz₀_m8
      have hlip := lpNorm_thirdDeriv_sub_apply_le (P := P) (p := 2) (by norm_num) hf3
        hxq_m4.aestronglyMeasurable hxa_m4.aestronglyMeasurable
        (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hxq_m4.sub hxa_m4)
        (by rw [show (4 : ℝ) * 2 = 8 by norm_num]; exact hvq_m8)
        (by rw [show (4 : ℝ) * 2 = 8 by norm_num]; exact hvs_m8)
      rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num,
        show (4 : ℝ) * 2 = (8 : ℕ) by norm_num] at hlip
      have hx_bd := lpNorm_uldX_sub_le_filtered hW hγ hu hf1 ht hz₀ hz₀_law
        (Or.inr (Or.inl rfl)) n hq_ab
      have hvq_eq := lpNorm_uldV_eq_filtered hγ hu hf1 hW hz₀ hz₀_law hq0 (Or.inr (Or.inr rfl))
      have hvs_eq := lpNorm_uldV_eq_filtered hγ hu hf1 hW hz₀ hz₀_law hs0 (Or.inr (Or.inr rfl))
      rw [hvq_eq, hvs_eq] at hlip
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_bd hM₃)
          (mul_nonneg (constCAbsV_nonneg d 8 (u := u)) (Real.sqrt_nonneg (d : ℝ))))
        (mul_nonneg (constCAbsV_nonneg d 8 (u := u)) (Real.sqrt_nonneg (d : ℝ)))
      calc lpNorm P 2 _
          ≤ M₃ * (constCX d 4 u * √(d : ℝ) * (q - a)) *
              (constCAbsV d 8 u * √(d : ℝ)) * (constCAbsV d 8 u * √(d : ℝ)) :=
            hlip.trans hmul
        _ = M₃ * constCX d 4 u * constCAbsV d 8 u ^ 2 *
              (√(d : ℝ) * √(d : ℝ) * √(d : ℝ)) * (q - a) := by ring
        _ = K₁ * (q - a) := by rw [sqrt_mul_sqrt_mul_sqrt d]
  have hψ_int_s : ∀ s : ℝ, ∫ q in a..s, K₁ * (q - a) = ((1 / 2) * K₁) * (s - a) ^ 2 := fun s ↦ by
    rw [intervalIntegral.integral_const_mul, integral_sub_const_one]; ring
  have hψ_cont_s : ContinuousOn (fun s ↦ ∫ q in a..s, K₁ * (q - a)) (Icc a r) := by
    simp_rw [hψ_int_s]
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
  obtain ⟨hmem, hle⟩ := memLp_and_lpNorm_triIntegral_le (ψ := fun q _ ↦ K₁ * (q - a))
    hab hr hG_unc hG_cont_q hG_cont_s
    (by simpa [mul_assoc] using hB3_mem.const_mul 2) hG_bd
    (fun _ _ ↦ continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    hψ_cont_s hψ_bd
  have hrem_eq : (fun ω ↦ gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r) =
      fun ω ↦ ∫ s in a..r, ∫ q in a..s, G q s ω := by
    funext ω; dsimp [gradRemUld, a]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [uIcc_of_le hs.1] at hq
    dsimp [G, a]
    rw [max_eq_right ((ht.nonneg n).trans hq.1), max_eq_right ((ht.nonneg n).trans hs.1)]
  rw [← hrem_eq] at hmem hle
  refine ⟨hmem, hle.trans_eq ?_⟩
  rw [intervalIntegral.integral_congr fun s _ ↦ hψ_int_s s]
  rw [intervalIntegral.integral_const_mul, integral_sub_const_two]
  dsimp [K₁, a]; rw [constC8_1_def]; ring

theorem lpNorm_gradRemUld_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₃ γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf3 : HasLipschitzThirdDeriv M₃ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (t n) (t (n + 1))) :
    lpNorm P 2 (fun ω ↦ gradRemUld γ u f t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
      constC8_1 d u M₃ * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - t n) ^ 3 :=
  (memLp_and_lpNorm_gradRemUld_le hW hγ hu hf hf3 ht hz₀ hz₀_law n hr).2

/-- **High-order Taylor remainder bound for the shifted-ODE gradient (`thm:high_order_taylor`,
`eq:small_remainder_wr`, `L2092`)**:
`‖\wideparen{R}_n(r)‖_{L_2} ≤ constC8_2 d γ u M M₃ h_n * d^{3/2} * (r - t_n)^3` for
`r ∈ [t_n, t_{n+1}]`. -/
theorem memLp_and_lpNorm_gradRemArc_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₃ γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf3 : HasLipschitzThirdDeriv M₃ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (t n) (t (n + 1))) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    MemLp (fun ω ↦ gradRemArc hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) (ENNReal.ofReal 2) P ∧
    lpNorm P 2 (fun ω ↦ gradRemArc hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
      constC8_2 d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - t n) ^ 3 := by
  intro hf1 h_n
  have hP := hW.isProbabilityMeasure
  let a := t n
  let b := t (n + 1)
  let σ := sigmaVal γ u
  have hab : a ≤ b := ht.le_succ n
  have hM : 0 ≤ M := hf.hM
  have hM₃ : 0 ≤ M₃ := hf3.hM₃
  have hσ : 0 ≤ σ := sigmaVal_nonneg γ u
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  have hz₀_m4 := memLp_of_hasLaw_uldGibbs (p := 4) hu hf1 hz₀_law
  have hz₀_m8 := memLp_of_hasLaw_uldGibbs (p := 8) hu hf1 hz₀_law
  obtain ⟨B, hB_mem8, hB_bd⟩ := exists_step_lp_envelope hW hf1 γ u ht hz₀ (by norm_num) hz₀_m8 n
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) a b + (6 : ℝ) • brownianK (fun τ ↦ W τ ω) a b
  have hHK_sm : StronglyMeasurable HK := stronglyMeasurable_brownianHK_step hW ht n
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
  have hHK_m8 : MemLp HK (ENNReal.ofReal 8) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal 8) (by simp)
  have hHK_le8 : lpNorm P 8 HK ≤ constCK d 8 * √(d : ℝ) * √h_n :=
    (lpNorm_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
      (Or.inr (Or.inr rfl))).le
  let E_env : Ω → ℝ := fun ω ↦ B ω + σ * ‖HK ω‖
  have hE_mem8 : MemLp E_env (ENNReal.ofReal 8) P := hB_mem8.add (hHK_m8.norm.const_mul σ)
  have hE3_mem : MemLp (fun ω ↦ 2 * M₃ * E_env ω ^ 3) (ENNReal.ofReal 2) P := by
    have hE6 : MemLp (fun ω ↦ E_env ω ^ 3) (ENNReal.ofReal 2) P := by
      refine memLp_iff_lpNorm_lt_top (by norm_num) (hE_mem8.aestronglyMeasurable.pow 3) ?_
      have hE_nn : ∀ ω, 0 ≤ E_env ω := fun ω ↦
        add_nonneg ((norm_nonneg _).trans (hB_bd a ⟨le_rfl, hab⟩ ω).1) (by positivity)
      have hE6_mem : MemLp E_env (ENNReal.ofReal 6) P :=
        hE_mem8.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num))
      have hi : Integrable (fun ω ↦ ‖E_env ω‖ ^ (6 : ℝ)) P := by
        simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6)] using
          hE6_mem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      refine hi.congr (ae_of_all P fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (pow_nonneg (hE_nn ω) 3), Real.norm_of_nonneg (hE_nn ω),
        ← Real.rpow_natCast (E_env ω) 3, ← Real.rpow_mul (hE_nn ω)]
      congr 1; norm_num
    exact hE6.const_mul (2 * M₃)
  have hu_arc := stronglyMeasurable_uncurry_arcFlow hW hf1 γ u ht hz₀ n
  have hu_wx : StronglyMeasurable
      (Function.uncurry fun q ω ↦ arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n q) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable hu_arc
  have hu_wv : StronglyMeasurable
      (Function.uncurry fun q ω ↦ arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n q) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hu_arc
  have hxa_sm : StronglyMeasurable (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uldFlow_nonneg hW hf1 γ u hz₀ (ht.nonneg n))
  let wv' : ℝ → Ω → Euc d := fun q ω ↦
    arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n q + σ • HK ω
  have hu_wv' : StronglyMeasurable (Function.uncurry wv') :=
    hu_wv.add ((hHK_sm.const_smul σ).comp_measurable measurable_snd)
  have hd3_cont := hf3.continuous_thirdDerivMap
  let G : ℝ → ℝ → Ω → Euc d := fun q s ω ↦
    (thirdDerivMap f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n q) -
      thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a))
      (wv' q ω) (wv' s ω)
  have hG_unc : ∀ s ∈ Icc a b, StronglyMeasurable (Function.uncurry fun q ω ↦ G q s ω) :=
    fun s _ ↦ by
      have hwvs : StronglyMeasurable (fun p : ℝ × Ω ↦ wv' s p.2) :=
        (hu_wv'.comp_measurable (measurable_const.prodMk measurable_id)).comp_measurable
          measurable_snd
      have hclm1 : StronglyMeasurable (fun p : ℝ × Ω ↦
          (thirdDerivMap f (arcX hf1 γ u t (fun τ ↦ W τ p.2) (z₀ p.2) n p.1) -
            thirdDerivMap f (uldX γ u f (fun τ ↦ W τ p.2) (z₀ p.2) a)) (wv' p.1 p.2)) :=
        (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
          (((hd3_cont.comp_stronglyMeasurable hu_wx).sub
            ((hd3_cont.comp_stronglyMeasurable hxa_sm).comp_measurable measurable_snd)).prodMk
            hu_wv')
      exact (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hclm1.prodMk hwvs)
  have hG_cont_q : ∀ ω, ∀ s ∈ Icc a b, ContinuousOn (fun q ↦ G q s ω) (Icc a b) := fun ω s _ ↦
    ((((hd3_cont.comp (continuous_arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).sub
        continuous_const).clm_apply
      ((continuous_arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n).add continuous_const)).clm_apply
      continuous_const).continuousOn
  have hG_cont_s : ∀ ω, ∀ q ∈ Icc a b, ContinuousOn (fun s ↦ G q s ω) (Icc a b) := fun ω q _ ↦
    (continuous_const.clm_apply
      ((continuous_arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n).add continuous_const)).continuousOn
  have hG_bd : ∀ q ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ω, ‖G q s ω‖ ≤ 2 * M₃ * E_env ω ^ 3 :=
    fun q hq s hs ω ↦ by
      have hB_nn : 0 ≤ B ω := (norm_nonneg _).trans (hB_bd a ⟨le_rfl, hab⟩ ω).1
      have hE_nn : 0 ≤ E_env ω := add_nonneg hB_nn (by positivity)
      have hdx : ‖arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n q -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤ 2 * E_env ω := by
        have h1 : ‖arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n q‖ ≤ B ω :=
          (norm_fst_le_vec2 _).trans (hB_bd q hq ω).2
        have h2 : ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a‖ ≤ B ω :=
          (norm_fst_le_vec2 _).trans (hB_bd a ⟨le_rfl, hab⟩ ω).1
        have : 0 ≤ σ * ‖HK ω‖ := by positivity
        exact (norm_sub_le _ _).trans (by dsimp [E_env]; linarith)
      have hwvq : ‖wv' q ω‖ ≤ E_env ω := by
        dsimp [wv', E_env]
        have h1 : ‖arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n q‖ ≤ B ω :=
          (norm_snd_le_vec2 _).trans (hB_bd q hq ω).2
        exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hσ]; linarith)
      have hwvs : ‖wv' s ω‖ ≤ E_env ω := by
        dsimp [wv', E_env]
        have h1 : ‖arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖ ≤ B ω :=
          (norm_snd_le_vec2 _).trans (hB_bd s hs ω).2
        exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hσ]; linarith)
      calc ‖G q s ω‖
          ≤ ‖thirdDerivMap f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n q) -
              thirdDerivMap f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) a)‖ *
              ‖wv' q ω‖ * ‖wv' s ω‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (M₃ * (2 * E_env ω)) * E_env ω * E_env ω := by
            have hl := (hf3.lipThird _ _).trans (mul_le_mul_of_nonneg_left hdx hM₃)
            exact mul_le_mul (mul_le_mul hl hwvq (norm_nonneg _) (by positivity)) hwvs
              (norm_nonneg _) (by positivity)
        _ = 2 * M₃ * E_env ω ^ 3 := by ring
  let cV8 : ℝ := constCAbsWVRep d 8 γ u M h_n + σ * constCK d 8 * √h_n
  have hcV8_nn : 0 ≤ cV8 := add_nonneg (constCAbsWVRep_nonneg d 8 hγ.le hu.le hM hh_nn)
    (by have := constCK_nonneg d 8; positivity)
  have hwv'_lp : ∀ τ ∈ Icc a b, lpNorm P 8 (wv' τ) ≤ cV8 * √(d : ℝ) := fun τ hτ ↦ by
    have hwv_m8 := memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_m8 n τ
    have htri := lpNorm_add_le (by norm_num : (1 : ℝ) ≤ 8) hwv_m8 (hHK_m8.const_smul σ)
    have hb1 := lpNorm_arcV_le_of_hasLaw_uldGibbs_filtered hW hγ hu hf1 ht hz₀ hz₀_law
      (Or.inr (Or.inr rfl)) n hτ
    dsimp only at hb1
    have hb2 : lpNorm P 8 (fun ω ↦ σ • HK ω) ≤ σ * constCK d 8 * √(d : ℝ) * √h_n := by
      rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 8) σ HK, abs_of_nonneg hσ]
      exact (mul_le_mul_of_nonneg_left hHK_le8 hσ).trans_eq (by ring)
    exact htri.trans ((add_le_add hb1 hb2).trans_eq (by dsimp [cV8]; ring))
  let K₂ : ℝ := M₃ * constCWX d 4 γ u M h_n * cV8 ^ 2 * (d : ℝ) ^ ((3 : ℝ) / 2)
  have hψ_bd : ∀ s ∈ Icc a r, ∀ q ∈ Icc a s, lpNorm P 2 (G q s) ≤ K₂ * (q - a) :=
    fun s hs q hq ↦ by
      have hq_ab : q ∈ Icc a b := ⟨hq.1, (hq.2.trans hs.2).trans hr.2⟩
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
      have hwx_m4 := memLp_arcX hW hf1 γ u ht hz₀ (by norm_num) hz₀_m4 n q
      have hxa_m4 := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ (by norm_num) (ht.nonneg (n + 1))
        ⟨ht.nonneg n, hab⟩ hz₀_m4
      have hwvq_m8 : MemLp (wv' q) (ENNReal.ofReal 8) P :=
        (memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_m8 n q).add (hHK_m8.const_smul σ)
      have hwvs_m8 : MemLp (wv' s) (ENNReal.ofReal 8) P :=
        (memLp_arcV hW hf1 γ u ht hz₀ (by norm_num) hz₀_m8 n s).add (hHK_m8.const_smul σ)
      have hlip := lpNorm_thirdDeriv_sub_apply_le (P := P) (p := 2) (by norm_num) hf3
        hwx_m4.aestronglyMeasurable hxa_m4.aestronglyMeasurable
        (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hwx_m4.sub hxa_m4)
        (by rw [show (4 : ℝ) * 2 = 8 by norm_num]; exact hwvq_m8)
        (by rw [show (4 : ℝ) * 2 = 8 by norm_num]; exact hwvs_m8)
      rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num,
        show (4 : ℝ) * 2 = (8 : ℕ) by norm_num] at hlip
      have hwx_bd := lpNorm_arcX_sub_le_filtered hW hγ hu hf1 ht hz₀ hz₀_law
        (Or.inr (Or.inl rfl)) n hq_ab
      dsimp only at hwx_bd
      have hq8 := hwv'_lp q hq_ab
      have hs8 := hwv'_lp s hs_ab
      have hm1 := mul_le_mul hwx_bd hq8 (lpNorm_nonneg _ _ _)
        (mul_nonneg (mul_nonneg (constCWX_nonneg d 4 hγ.le hu.le hM hh_nn) (Real.sqrt_nonneg _))
          (sub_nonneg.mpr hq.1))
      have hm2 := mul_le_mul hm1 hs8 (lpNorm_nonneg _ _ _)
        (mul_nonneg (mul_nonneg (mul_nonneg (constCWX_nonneg d 4 hγ.le hu.le hM hh_nn)
          (Real.sqrt_nonneg _)) (sub_nonneg.mpr hq.1))
          (mul_nonneg hcV8_nn (Real.sqrt_nonneg _)))
      have hm3 := mul_le_mul_of_nonneg_left hm2 hM₃
      calc lpNorm P 2 (G q s)
          ≤ M₃ * (((constCWX d 4 γ u M h_n * √(d : ℝ) * (q - a)) * (cV8 * √(d : ℝ))) *
              (cV8 * √(d : ℝ))) :=
            hlip.trans ((by ring_nf :
              M₃ * lpNorm P 4 _ * lpNorm P 8 (wv' q) * lpNorm P 8 (wv' s) =
              M₃ * ((lpNorm P 4 _ * lpNorm P 8 (wv' q)) * lpNorm P 8 (wv' s))).le.trans hm3)
        _ = M₃ * constCWX d 4 γ u M h_n * cV8 ^ 2 *
              (√(d : ℝ) * √(d : ℝ) * √(d : ℝ)) * (q - a) := by ring
        _ = K₂ * (q - a) := by rw [sqrt_mul_sqrt_mul_sqrt d]
  have hψ_int_s : ∀ s : ℝ, ∫ q in a..s, K₂ * (q - a) = ((1 / 2) * K₂) * (s - a) ^ 2 := fun s ↦ by
    rw [intervalIntegral.integral_const_mul, integral_sub_const_one]; ring
  have hψ_cont_s : ContinuousOn (fun s ↦ ∫ q in a..s, K₂ * (q - a)) (Icc a r) := by
    simp_rw [hψ_int_s]
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
  obtain ⟨hmem, hle⟩ := memLp_and_lpNorm_triIntegral_le (ψ := fun q _ ↦ K₂ * (q - a))
    hab hr hG_unc hG_cont_q hG_cont_s
    hE3_mem hG_bd
    (fun _ _ ↦ continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    hψ_cont_s hψ_bd
  refine ⟨hmem, hle.trans_eq ?_⟩
  rw [intervalIntegral.integral_congr fun s _ ↦ hψ_int_s s]
  rw [intervalIntegral.integral_const_mul, integral_sub_const_two]
  dsimp [K₂, cV8, σ, a]; rw [constC8_2_def]; ring

theorem lpNorm_gradRemArc_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₃ γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf3 : HasLipschitzThirdDeriv M₃ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc (t n) (t (n + 1))) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    lpNorm P 2 (fun ω ↦ gradRemArc hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
      constC8_2 d γ u M M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * (r - t n) ^ 3 :=
  (memLp_and_lpNorm_gradRemArc_le hW hγ hu hf hf3 ht hz₀ hz₀_law n hr).2

end HighOrderTaylorAndThirdEstimate

end Papers.arxiv_2101_03446
