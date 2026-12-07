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

public import Papers.arxiv_2101_03446.ErrorPropagation

import TauCeti.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# First-Order Local and Global Error Estimates (Appendix C)

Formalizes Appendix C of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* **Step-interval inside estimates (`thm:inside_estimate`)**: local step-interval unconditional
  `L_p` and conditional `L_p^n` estimates (`p ∈ {2, 4, 8}`) on `∫_{t_n}^t ‖v_s - \wv_s‖ ds`,
  `‖x_t - \wx_t‖`, and `‖v_t - \wv_t‖` with `constC2`, `constC3`, and repaired `constC4Rep`
  (restoring the factor `σ` on `C_B(p)` omitted between `L1589` and `L1590`).
* **Conditional-mean inside estimates (`thm:inside_mean_estimate`)**: local conditional-mean `L_p`
  estimates (`p ∈ {2, 4, 8}`) on `‖𝔼_n[v_t - \wv_t]‖_{L_p}` and `‖𝔼_n[x_t - \wx_t]‖_{L_p}` with
  `constC5`.
* **First-order local linear-combination estimate (`thm:first_local_estimate`)**: local `L_p` and
  `L_p^n` bounds (`p ∈ {2, 4, 8}`) on
  `(λ x_{t_{n+1}} + v_{t_{n+1}}) - (λ x'_{n+1} + v'_{n+1})` with `constC6Lam`.
* **First-order local coordinate estimate (`thm:first_local_estimate_y`)**: local `L_2` and
  `L_2^n` bounds on `y'_{n+1}` with `constC6`.
* **Constant-step first-order global estimate (`thm:const_step_low_estimate`)** & **Lipschitz-
  gradient convergence order (`cor:lipschitz_order`)**: constant-step global `L_2` error estimate
  under standard strongly convex / Lipschitz-gradient assumptions (with sharp contraction rate
  `alphaValRep`), together with the repaired condition-number leading constant `constLeadC1Rep`
  (`L759`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section StepEnvelopeAndUnconditionalInside

/-- Continuity in `r ∈ [s, t]` of `lpNorm P p (z r)` for a pathwise-continuous process
dominated by an `L_p` envelope. -/
lemma continuousOn_lpNorm_of_dominated {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {s t p : ℝ} (hst : s ≤ t) (hp : 1 ≤ p)
    {z : ℝ → Ω → E} (hz_cont : ∀ ω, ContinuousOn (fun r ↦ z r ω) (Icc s t))
    (hz_meas : ∀ r ∈ Icc s t, AEStronglyMeasurable (z r) P)
    {B : Ω → ℝ} (hB_mem : MemLp B (ENNReal.ofReal p) P)
    (hz_bd : ∀ r ∈ Icc s t, ∀ ω, ‖z r ω‖ ≤ B ω) :
    ContinuousOn (fun r ↦ lpNorm P p (z r)) (Icc s t) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦ (norm_nonneg (z s ω)).trans (hz_bd s ⟨le_rfl, hst⟩ ω)
  have hBp_int : Integrable (fun ω ↦ B ω ^ p) P := by
    have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hi : Integrable (fun ω ↦ ‖B ω‖ ^ p) P := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        hB_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    refine hi.congr (ae_of_all P fun ω ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (hB_nn ω)]
  have hint_cont : ContinuousOn (fun r ↦ ∫ ω, ‖z r ω‖ ^ p ∂P) (Icc s t) := fun r hr ↦
    continuousWithinAt_of_dominated (F := fun r' ω ↦ ‖z r' ω‖ ^ p) (bound := fun ω ↦ B ω ^ p)
      (eventually_nhdsWithin_of_forall fun r' hr' ↦
        ((hz_meas r' hr').norm.aemeasurable.pow_const p).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun r' hr' ↦ ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hz_bd r' hr' ω) hp_pos.le)
      hBp_int
      (ae_of_all P fun ω ↦ (hz_cont ω r hr).norm.rpow_const (Or.inr hp_pos.le))
  exact hint_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)

/-- Explicit `L_p` dominating envelope on `[t_n, t_{n+1}]` for `(x_r, v_r)` and `(\wx_r, \wv_r)`. -/
lemma exists_step_lp_envelope {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (_hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℝ} (hp : 1 ≤ p)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    ∃ B : Ω → ℝ, MemLp B (ENNReal.ofReal p) P ∧
      (∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω,
        ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ ≤ B ω ∧
        ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ ≤ B ω) := by
  have hP := hW.isProbabilityMeasure
  let T := t (n + 1)
  have hT : 0 ≤ T := ht.nonneg (n + 1)
  let L : ℝ := 1 + |γ| + |u| * M
  have hL_nn : 0 ≤ L := by have := hf.hM; positivity
  let C0 : ℝ := ‖uldDrift γ u f 0‖
  have hrm_mem : MemLp (brownianRunningMax W T) (ENNReal.ofReal p) P :=
    memLp_brownianRunningMax hW.toIsStandardBrownianVec hT hp
  let B_uld : Ω → ℝ := fun ω ↦
    Real.exp (L * T) * (‖z₀ ω‖ + C0 * T + 2 * sigmaVal γ u * brownianRunningMax W T ω)
  have hB_uld_mem : MemLp B_uld (ENNReal.ofReal p) P :=
    ((hz₀_mem.norm.add (memLp_const (C0 * T))).add
      (hrm_mem.const_mul (2 * sigmaVal γ u))).const_mul (Real.exp (L * T))
  have h_uld_bd : ∀ r ∈ Icc (0 : ℝ) T, ∀ ω,
      ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ ≤ B_uld ω := fun r hr ω ↦ by
    have hgrowth := ProbabilityTheory.norm_pathwiseFlow_le (lipschitzWith_uldDrift hf γ u)
      (continuous_uldNoisePath γ u (hW.continuous_path ω))
      (M_w := 2 * sigmaVal γ u * brownianRunningMax W T ω) hr.1 (fun s hs ↦ by
        rw [norm_uldNoisePath_sub]
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
        have hs_bd := norm_le_brownianRunningMax hW.continuous_path hT ω hsT
        have h0_bd := norm_le_brownianRunningMax hW.continuous_path hT ω ⟨le_rfl, hT⟩
        have htri : ‖W s ω - W 0 ω‖ ≤ ‖W s ω‖ + ‖W 0 ω‖ := norm_sub_le _ _
        calc sigmaVal γ u * ‖W s ω - W 0 ω‖
            ≤ sigmaVal γ u * (brownianRunningMax W T ω + brownianRunningMax W T ω) :=
              mul_le_mul_of_nonneg_left (by linarith) (sigmaVal_nonneg γ u)
          _ = 2 * sigmaVal γ u * brownianRunningMax W T ω := by ring)
      (z₀ ω)
    have hexp_le : Real.exp (L * r) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hL_nn)
    have hlin_le : ‖z₀ ω‖ + C0 * r + 2 * sigmaVal γ u * brownianRunningMax W T ω ≤
        ‖z₀ ω‖ + C0 * T + 2 * sigmaVal γ u * brownianRunningMax W T ω := by
      have : C0 * r ≤ C0 * T := mul_le_mul_of_nonneg_left hr.2 (norm_nonneg _)
      linarith
    have hrm_nn : 0 ≤ brownianRunningMax W T ω :=
      (norm_nonneg (W 0 ω)).trans (norm_le_brownianRunningMax hW.continuous_path hT ω ⟨le_rfl, hT⟩)
    calc ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖
        ≤ (‖z₀ ω‖ + C0 * r + 2 * sigmaVal γ u * brownianRunningMax W T ω) *
            Real.exp (L * r) := hgrowth
      _ ≤ (‖z₀ ω‖ + C0 * T + 2 * sigmaVal γ u * brownianRunningMax W T ω) *
            Real.exp (L * T) :=
          mul_le_mul hlin_le hexp_le (Real.exp_pos _).le
            (by have := sigmaVal_nonneg γ u; positivity)
      _ = B_uld ω := mul_comm _ _
  let h_n := stepSize t n
  have hh_pos : 0 < h_n := ht.stepSize_pos n
  obtain ⟨hW_law, hH_law, hK_law, _⟩ :=
    hk_st_laws_and_indep hW.toIsStandardBrownianVec (ht.nonneg n) (ht.le_succ n)
  have hW_mem : MemLp (fun ω ↦ W (t (n + 1)) ω - W (t n) ω) (ENNReal.ofReal p) P :=
    hW_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hH_mem : MemLp (fun ω ↦ brownianH (fun r ↦ W r ω) (t n) (t (n + 1))) (ENNReal.ofReal p) P :=
    hH_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hK_mem : MemLp (fun ω ↦ brownianK (fun r ↦ W r ω) (t n) (t (n + 1))) (ENNReal.ofReal p) P :=
    hK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  let B_arc : Ω → ℝ := fun ω ↦
    Real.exp (L * h_n) * (B_uld ω + h_n * (C0 +
      (1 + |γ|) * sigmaVal γ u *
        (‖brownianH (fun r ↦ W r ω) (t n) (t (n + 1))‖ +
          6 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖) +
      (|sigmaVal γ u / h_n|) *
        (‖W (t (n + 1)) ω - W (t n) ω‖ +
          12 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖)))
  have hB_arc_mem : MemLp B_arc (ENNReal.ofReal p) P := by
    have hHK : MemLp (fun ω ↦ (1 + |γ|) * sigmaVal γ u *
        (‖brownianH (fun r ↦ W r ω) (t n) (t (n + 1))‖ +
          6 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖)) (ENNReal.ofReal p) P :=
      (hH_mem.norm.add (hK_mem.norm.const_mul 6)).const_mul _
    have hWK : MemLp (fun ω ↦ (|sigmaVal γ u / h_n|) *
        (‖W (t (n + 1)) ω - W (t n) ω‖ +
          12 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖)) (ENNReal.ofReal p) P :=
      (hW_mem.norm.add (hK_mem.norm.const_mul 12)).const_mul _
    exact (hB_uld_mem.add (((memLp_const C0).add hHK |>.add hWK).const_mul h_n)).const_mul _
  refine ⟨fun ω ↦ B_uld ω + B_arc ω, hB_uld_mem.add hB_arc_mem, fun r hr ω ↦ ?_⟩
  have hBuld_nn : 0 ≤ B_uld ω :=
    (norm_nonneg _).trans (h_uld_bd (t n) ⟨ht.nonneg n, ht.le_succ n⟩ ω)
  have hBarc_nn : 0 ≤ B_arc ω := by
    dsimp [B_arc]; have := sigmaVal_nonneg γ u; positivity
  constructor
  · exact (h_uld_bd r ⟨(ht.nonneg n).trans hr.1, hr.2⟩ ω).trans (le_add_of_nonneg_right hBarc_nn)
  · have htau_nn : 0 ≤ r - t n := sub_nonneg.mpr hr.1
    have htau_le : r - t n ≤ h_n := sub_le_sub_right hr.2 (t n)
    have h1 := norm_arcFlowFrom_le hf γ u hh_pos.ne'
      (W (t (n + 1)) ω - W (t n) ω)
      (brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)))
      (brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1)))
      (uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) (r - t n)
    rw [abs_of_nonneg htau_nn] at h1
    have hexp_le : Real.exp (L * (r - t n)) ≤ Real.exp (L * h_n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htau_le hL_nn)
    have hz_le := h_uld_bd (t n) ⟨ht.nonneg n, ht.le_succ n⟩ ω
    let K_ω := C0 + (1 + |γ|) * sigmaVal γ u *
        (‖brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1))‖ +
          6 * ‖brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))‖) +
      (|sigmaVal γ u / h_n|) *
        (‖W (t (n + 1)) ω - W (t n) ω‖ +
          12 * ‖brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))‖)
    have hK_nn : 0 ≤ K_ω := by dsimp [K_ω, C0]; have := sigmaVal_nonneg γ u; positivity
    have hlin_le : ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)‖ + (r - t n) * K_ω ≤
        B_uld ω + h_n * K_ω := add_le_add hz_le (mul_le_mul_of_nonneg_right htau_le hK_nn)
    have h2 : ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ ≤ B_arc ω :=
      h1.trans (mul_le_mul hexp_le hlin_le (by positivity) (Real.exp_pos _).le)
    exact h2.trans (le_add_of_nonneg_left hBuld_nn)

/-- Joint strong measurability on `ℝ × Ω` of `v_{max 0 s} - \wv_s` and `x_{max 0 s} - \wx_s`. -/
lemma stronglyMeasurable_uncurry_uld_sub_arc {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (n : ℕ) :
    StronglyMeasurable (Function.uncurry fun s ω ↦
      uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) ∧
    StronglyMeasurable (Function.uncurry fun s ω ↦
      uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) := by
  have hu_uld := stronglyMeasurable_uncurry_uldFlow hW hf γ u hz₀
  have hu_arc := stronglyMeasurable_uncurry_arcFlow hW hf γ u ht hz₀ n
  have hdiff : StronglyMeasurable (Function.uncurry fun s ω ↦
      uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) -
        arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) :=
    hu_uld.sub hu_arc
  constructor
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hdiff
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable hdiff

/-- Minkowski integral inequality and `L_p` membership for a pathwise-continuous, jointly
strongly measurable process dominated by an `L_p` envelope on `[a, b]`. -/
lemma memLp_and_lpNorm_intervalIntegral_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b r p : ℝ} (hab : a ≤ b) (hr : r ∈ Icc a b)
    (hp : 1 ≤ p) {g : ℝ → Ω → E} (hg_unc : StronglyMeasurable (Function.uncurry g))
    (hg_cont : ∀ ω, ContinuousOn (fun s ↦ g s ω) (Icc a b))
    (hg_mem : ∀ s ∈ Icc a b, MemLp (g s) (ENNReal.ofReal p) P)
    {Bg : Ω → ℝ} (hBg : MemLp Bg (ENNReal.ofReal p) P)
    (hg_bd : ∀ s ∈ Icc a b, ∀ ω, ‖g s ω‖ ≤ Bg ω) :
    MemLp (fun ω ↦ ∫ s in a..r, g s ω) (ENNReal.ofReal p) P ∧
    lpNorm P p (fun ω ↦ ∫ s in a..r, g s ω) ≤ ∫ s in a..r, lpNorm P p (g s) := by
  have hlp_cont : ContinuousOn (fun s ↦ lpNorm P p (g s)) (Icc a r) :=
    (continuousOn_lpNorm_of_dominated hab hp hg_cont
      (fun s hs ↦ (hg_mem s hs).aestronglyMeasurable) hBg hg_bd).mono (Icc_subset_Icc_right hr.2)
  have hZ_mem : MemLp (fun ω ↦ ∫ s in a..r, g s ω) (ENNReal.ofReal p) P := by
    refine (hBg.const_mul (r - a)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
    · have heq : (fun ω ↦ ∫ s in a..r, g s ω) = fun ω ↦ ∫ s in Ioc a r, g s ω := by
        ext ω; exact intervalIntegral.integral_of_le hr.1
      rw [heq]
      exact (hg_unc.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
    · have h1 := intervalIntegral.norm_integral_le_integral_norm hr.1 (f := fun s ↦ g s ω)
        (μ := volume)
      have h2 : ∫ s in a..r, ‖g s ω‖ ≤ ∫ _s in a..r, Bg ω :=
        intervalIntegral.integral_mono_on hr.1
          ((hg_cont ω).mono (Icc_subset_Icc_right hr.2) |>.intervalIntegrable_of_Icc hr.1).norm
          (intervalIntegrable_const (μ := volume))
          (fun s hs ↦ hg_bd s ⟨hs.1, hs.2.trans hr.2⟩ ω)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h1.trans h2
  refine ⟨hZ_mem, lpNorm_integral_le hr.1 hp hg_unc.aestronglyMeasurable
    (ae_of_all P fun ω ↦
      ((hg_cont ω).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
    hZ_mem (fun s hs ↦ hg_mem s ⟨hs.1.le, hs.2.trans hr.2⟩)
    (hlp_cont.intervalIntegrable_of_Icc hr.1)⟩

/-- Measure-parametric core of the **step-interval inside estimate** (`thm:inside_estimate`):
holds for any probability measure `Q` (both `P` and the regular conditional kernel
`condExpKernel P (ℱ_{t_n}) ω`) under which the step envelope, `H_n + 6 K_n`, and the shifted
Brownian bridge satisfy the Gaussian moment bounds. -/
lemma lpNorm_inside_estimate_of_measure {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) (n : ℕ)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    {B : Ω → ℝ} (hB_mem : MemLp B (ENNReal.ofReal p) Q)
    (hB_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω,
      ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ ≤ B ω ∧
      ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ ≤ B ω)
    (hHK_mem : MemLp (fun ω ↦ brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) (ENNReal.ofReal p) Q)
    (hHK_le : lpNorm Q p (fun ω ↦ brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) ≤
      constCK d p * √(d : ℝ) * √(stepSize t n))
    (hSB_mem : ∀ s ∈ Icc (t n) (t (n + 1)),
      MemLp (fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) s)
        (ENNReal.ofReal p) Q)
    (hSB_le : ∀ s ∈ Icc (t n) (t (n + 1)),
      lpNorm Q p (fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) s) ≤
        constCB d p * √(d : ℝ) * √(s - t n)) :
    let h_n := stepSize t n
    (∀ r ∈ Icc (t n) (t (n + 1)),
      ∫ s in (t n)..r,
        lpNorm Q p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
          arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) ≤
        constC2 d p γ u M h_n * √(d : ℝ) * (r - t n) ^ ((3 : ℝ) / 2)) ∧
    (∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm Q p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
        constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n)) ∧
    (∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm Q p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
        constC4Rep d p γ u M h_n * √(d : ℝ) * √(r - t n)) := by
  intro h_n
  have hM : 0 ≤ M := hf.hM
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp_ge
  have hh_pos : 0 < h_n := ht.stepSize_pos n
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  let σ := sigmaVal γ u
  have hσ : 0 ≤ σ := sigmaVal_nonneg γ u
  obtain ⟨hzv_unc, hzx_unc⟩ := stronglyMeasurable_uncurry_uld_sub_arc hW hf γ u ht hz₀ n
  let zv : ℝ → Ω → Euc d := fun s ω ↦
    uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
  let zx : ℝ → Ω → Euc d := fun s ω ↦
    uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
  have hzv_eq : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω,
      zv s ω = uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s := fun s hs ω ↦ by
    dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  have hzx_eq : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω,
      zx s ω = uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
        arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s := fun s hs ω ↦ by
    dsimp [zx]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))
  have hzv_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zv r ω‖ ≤ 2 * B ω := fun r hr ω ↦ by
    have ⟨h1, h2⟩ := hB_bd r hr ω
    rw [hzv_eq r hr ω]
    calc ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖
        ≤ ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ +
            ‖arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ := norm_sub_le _ _
      _ ≤ ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ +
          ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ :=
          add_le_add (norm_snd_le_vec2 _) (norm_snd_le_vec2 _)
      _ ≤ 2 * B ω := by linarith
  have hzx_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zx r ω‖ ≤ 2 * B ω := fun r hr ω ↦ by
    have ⟨h1, h2⟩ := hB_bd r hr ω
    rw [hzx_eq r hr ω]
    calc ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖
        ≤ ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ +
            ‖arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ := norm_sub_le _ _
      _ ≤ ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ +
          ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ :=
          add_le_add (norm_fst_le_vec2 _) (norm_fst_le_vec2 _)
      _ ≤ 2 * B ω := by linarith
  have hzv_cont : ∀ ω, ContinuousOn (fun s ↦ zv s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    (((continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).continuousOn
  have hzx_cont : ∀ ω, ContinuousOn (fun s ↦ zx s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    (((continuous_uldX hf γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).continuousOn
  have hzv_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zv r) (ENNReal.ofReal p) Q := fun r hr ↦
    (hB_mem.const_mul 2).mono'
      (hzv_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all Q fun ω ↦ hzv_bd r hr ω)
  have hzx_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zx r) (ENNReal.ofReal p) Q := fun r hr ↦
    (hB_mem.const_mul 2).mono'
      (hzx_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all Q fun ω ↦ hzx_bd r hr ω)
  let φ : ℝ → ℝ := fun r ↦ lpNorm Q p (zv r)
  let ψx : ℝ → ℝ := fun r ↦ lpNorm Q p (zx r)
  have hφ_cont : ContinuousOn φ (Icc (t n) (t (n + 1))) :=
    continuousOn_lpNorm_of_dominated hab hp_ge hzv_cont
      (fun r hr ↦ (hzv_mem r hr).aestronglyMeasurable) (hB_mem.const_mul 2) hzv_bd
  have hψx_cont : ContinuousOn ψx (Icc (t n) (t (n + 1))) :=
    continuousOn_lpNorm_of_dominated hab hp_ge hzx_cont
      (fun r hr ↦ (hzx_mem r hr).aestronglyMeasurable) (hB_mem.const_mul 2) hzx_bd
  have hzx_le_int : ∀ r ∈ Icc (t n) (t (n + 1)),
      ψx r ≤ (∫ s in (t n)..r, φ s) + σ * constCK d p * √(d : ℝ) * √h_n * (r - t n) := by
    intro r hr
    have hx_id : ∀ ω, zx r ω = (∫ s in (t n)..r, zv s ω) - ((r - t n) * σ) • HK ω := fun ω ↦ by
      rw [hzx_eq r hr ω]
      have h1 := uldX_sub_eq_integral hf γ u (hW.continuous_path ω) (z₀ ω) (t n) r
      have h2 := arcX_sub_eq_integral hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n (t n) r
      have hstart : uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n) =
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n (t n) := (arcX_start hf γ u t _ _ n).symm
      have hsub : uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r =
          (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) -
          (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n (t n)) := by
        rw [hstart]; abel
      rw [hsub, h1, h2]
      have hi1 := (continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω)).intervalIntegrable
        (μ := volume) (t n) r
      have hi2 := (continuous_arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n).intervalIntegrable
        (μ := volume) (t n) r
      rw [intervalIntegral.integral_add hi2 (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, smul_smul, sub_add_eq_sub_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      exact (hzv_eq s ⟨hs.1, hs.2.trans hr.2⟩ ω).symm
    obtain ⟨hIv_mem, hIv_le⟩ := memLp_and_lpNorm_intervalIntegral_le hab hr hp_ge hzv_unc
      hzv_cont hzv_mem (hB_mem.const_mul 2) hzv_bd
    have htri := lpNorm_add_le hp_ge hIv_mem (hHK_mem.const_smul (-((r - t n) * σ)))
    have hcongr : ψx r = lpNorm Q p (fun ω ↦ (∫ s in (t n)..r, zv s ω) +
        (-((r - t n) * σ)) • HK ω) :=
      lpNorm_congr_ae p (ae_of_all Q fun ω ↦ by
        dsimp only; rw [hx_id ω, neg_smul, sub_eq_add_neg])
    have hHK_s : lpNorm Q p (fun ω ↦ (-((r - t n) * σ)) • HK ω) ≤
        σ * constCK d p * √(d : ℝ) * √h_n * (r - t n) := by
      rw [lpNorm_smul Q hp_pos, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hr.1) hσ)]
      calc (r - t n) * σ * lpNorm Q p HK
          ≤ (r - t n) * σ * (constCK d p * √(d : ℝ) * √h_n) :=
            mul_le_mul_of_nonneg_left hHK_le (mul_nonneg (sub_nonneg.mpr hr.1) hσ)
        _ = σ * constCK d p * √(d : ℝ) * √h_n * (r - t n) := by ring
    change ψx r ≤ _
    rw [hcongr]
    exact htri.trans (add_le_add hIv_le hHK_s)
  let zg : ℝ → Ω → Euc d := fun s ω ↦
    gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
      gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s))
  have hzg_unc : StronglyMeasurable (Function.uncurry zg) := by
    have h1 := hf.lipschitzWith_gradient.continuous.comp_stronglyMeasurable
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
        (stronglyMeasurable_uncurry_arcFlow hW hf γ u ht hz₀ n))
    have h2 := hf.lipschitzWith_gradient.continuous.comp_stronglyMeasurable
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
        (stronglyMeasurable_uncurry_uldFlow hW hf γ u hz₀))
    exact h1.sub h2
  have hzg_cont : ∀ ω, ContinuousOn (fun s ↦ zg s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    ((hf.lipschitzWith_gradient.continuous.comp
      (continuous_arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).sub
      (hf.lipschitzWith_gradient.continuous.comp
        ((continuous_uldX hf γ u (hW.continuous_path ω) (z₀ ω)).comp
          (continuous_const.max continuous_id)))).continuousOn
  have hzg_bd : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zg s ω‖ ≤ (2 * M) * B ω := fun s hs ω ↦ by
    calc ‖zg s ω‖ ≤ M * ‖zx s ω‖ := by
          dsimp [zg, zx]; rw [norm_sub_rev]; exact hf.norm_gradient_sub_le _ _
      _ ≤ M * (2 * B ω) := mul_le_mul_of_nonneg_left (hzx_bd s hs ω) hM
      _ = (2 * M) * B ω := by ring
  have hzg_mem : ∀ s ∈ Icc (t n) (t (n + 1)), MemLp (zg s) (ENNReal.ofReal p) Q := fun s hs ↦
    (hB_mem.const_mul (2 * M)).mono'
      (hzg_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all Q fun ω ↦ hzg_bd s hs ω)
  have hzg_lp_le : ∀ s ∈ Icc (t n) (t (n + 1)), lpNorm Q p (zg s) ≤ M * ψx s := fun s hs ↦ by
    have hXi := (hzx_mem s hs).const_smul M
    have hXi_int : Integrable (fun ω ↦ ‖(M • zx s) ω‖ ^ (p : ℝ)) Q := by
      have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        hXi.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    have h1 := lpNorm_le_of_norm_le_ae hp_pos (Y := fun ω ↦ M • zx s ω)
      (ae_of_all Q fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg hM, norm_sub_rev]
        exact hf.norm_gradient_sub_le _ _)
      hXi_int (hzg_mem s hs).aestronglyMeasurable
    rwa [lpNorm_smul Q hp_pos M, abs_of_nonneg hM] at h1
  have hφ_pt_bound : ∀ s ∈ Icc (t n) (t (n + 1)),
      φ s ≤ γ * (∫ r in (t n)..s, φ r) +
        γ * σ * constCK d p * √(d : ℝ) * √h_n * (s - t n) +
        u * M * (∫ r in (t n)..s, ψx r) +
        σ * constCB d p * √(d : ℝ) * √(s - t n) := by
    intro s hs
    obtain ⟨hIv_mem, hIv_le⟩ := memLp_and_lpNorm_intervalIntegral_le hab hs hp_ge hzv_unc
      hzv_cont hzv_mem (hB_mem.const_mul 2) hzv_bd
    obtain ⟨hIg_mem, hIg_le⟩ := memLp_and_lpNorm_intervalIntegral_le hab hs hp_ge hzg_unc
      hzg_cont hzg_mem (hB_mem.const_mul (2 * M)) hzg_bd
    let SB : Ω → Euc d := fun ω ↦
      shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) s
    have hSB_m : MemLp SB (ENNReal.ofReal p) Q := hSB_mem s hs
    have hv_id : ∀ ω, zv s ω = ((-γ) • ∫ r in (t n)..s, zv r ω) +
        ((γ * σ * (s - t n)) • HK ω + ((u • ∫ r in (t n)..s, zg r ω) + σ • SB ω)) := fun ω ↦ by
      rw [hzv_eq s hs ω]
      have hexp := uldV_sub_arcV_eq_integral hf γ u ht (hW.continuous_path ω) (z₀ ω) n hs
      rw [shiftedBrownianBridge_sub_left] at hexp
      have hi_v : IntervalIntegrable
          (fun r ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) volume (t n) s :=
        ((continuous_arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n).sub
          (continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω))).intervalIntegrable
          (μ := volume) _ _
      have hsplit : ∫ r in (t n)..s, (arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r + σ • HK ω) =
          -(∫ r in (t n)..s, zv r ω) + ((s - t n) * σ) • HK ω := by
        rw [intervalIntegral.integral_add hi_v (intervalIntegrable_const (μ := volume)),
          intervalIntegral.integral_const, smul_smul, ← intervalIntegral.integral_neg]
        congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr
        rw [hzv_eq r ⟨hr.1, hr.2.trans hs.2⟩ ω]
        abel
      have hg_congr : ∫ r in (t n)..s, (gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r)) =
          ∫ r in (t n)..s, zg r ω := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr
        dsimp [zg]
        rw [max_eq_right ((ht.nonneg n).trans hr.1)]
      rw [hexp, hg_congr]
      change γ • (∫ r in t n..s, (arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r + σ • HK ω)) +
        u • (∫ r in t n..s, zg r ω) + σ • SB ω = _
      rw [hsplit]
      module
    have hcongr := lpNorm_congr_ae (P := Q) p (ae_of_all Q hv_id)
    let T1 : Ω → Euc d := fun ω ↦ (-γ) • ∫ r in (t n)..s, zv r ω
    let T2 : Ω → Euc d := fun ω ↦ (γ * σ * (s - t n)) • HK ω
    let T3 : Ω → Euc d := fun ω ↦ u • ∫ r in (t n)..s, zg r ω
    let T4 : Ω → Euc d := fun ω ↦ σ • SB ω
    have hT1_m : MemLp T1 (ENNReal.ofReal p) Q := hIv_mem.const_smul (-γ)
    have hT2_m : MemLp T2 (ENNReal.ofReal p) Q := hHK_mem.const_smul (γ * σ * (s - t n))
    have hT3_m : MemLp T3 (ENNReal.ofReal p) Q := hIg_mem.const_smul u
    have hT4_m : MemLp T4 (ENNReal.ofReal p) Q := hSB_m.const_smul σ
    have htri1 := lpNorm_add_le hp_ge hT1_m (hT2_m.add (hT3_m.add hT4_m))
    have htri2 := lpNorm_add_le hp_ge hT2_m (hT3_m.add hT4_m)
    have htri3 := lpNorm_add_le hp_ge hT3_m hT4_m
    have ht1 : lpNorm Q p T1 ≤ γ * ∫ r in (t n)..s, φ r := by
      dsimp [T1]
      rw [lpNorm_smul Q hp_pos, abs_neg, abs_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left hIv_le hγ
    have ht2 : lpNorm Q p T2 ≤ γ * σ * constCK d p * √(d : ℝ) * √h_n * (s - t n) := by
      dsimp [T2]
      rw [lpNorm_smul Q hp_pos, abs_of_nonneg (mul_nonneg (mul_nonneg hγ hσ) (sub_nonneg.mpr hs.1))]
      calc γ * σ * (s - t n) * lpNorm Q p HK
          ≤ γ * σ * (s - t n) * (constCK d p * √(d : ℝ) * √h_n) :=
            mul_le_mul_of_nonneg_left hHK_le (mul_nonneg (mul_nonneg hγ hσ) (sub_nonneg.mpr hs.1))
        _ = γ * σ * constCK d p * √(d : ℝ) * √h_n * (s - t n) := by ring
    have ht3 : lpNorm Q p T3 ≤ u * M * ∫ r in (t n)..s, ψx r := by
      dsimp [T3]
      rw [lpNorm_smul Q hp_pos, abs_of_nonneg hu]
      have hzg_lp_c : ContinuousOn (fun r ↦ lpNorm Q p (zg r)) (Icc (t n) s) :=
        (continuousOn_lpNorm_of_dominated hab hp_ge hzg_cont
          (fun r hr ↦ (hzg_mem r hr).aestronglyMeasurable) (hB_mem.const_mul (2 * M)) hzg_bd).mono
          (Icc_subset_Icc_right hs.2)
      have hi_zg : IntervalIntegrable (fun r ↦ lpNorm Q p (zg r)) volume (t n) s :=
        hzg_lp_c.intervalIntegrable_of_Icc hs.1
      have hi_ψx : IntervalIntegrable (fun r ↦ M * ψx r) volume (t n) s :=
        ((hψx_cont.const_mul M).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      have hmono := intervalIntegral.integral_mono_on hs.1 hi_zg hi_ψx
        (fun r hr ↦ hzg_lp_le r ⟨hr.1, hr.2.trans hs.2⟩)
      rw [intervalIntegral.integral_const_mul] at hmono
      calc u * lpNorm Q p (fun ω ↦ ∫ r in (t n)..s, zg r ω)
          ≤ u * (∫ r in (t n)..s, lpNorm Q p (zg r)) := mul_le_mul_of_nonneg_left hIg_le hu
        _ ≤ u * (M * ∫ r in (t n)..s, ψx r) := mul_le_mul_of_nonneg_left hmono hu
        _ = u * M * ∫ r in (t n)..s, ψx r := by ring
    have ht4 : lpNorm Q p T4 ≤ σ * constCB d p * √(d : ℝ) * √(s - t n) := by
      dsimp [T4]
      rw [lpNorm_smul Q hp_pos, abs_of_nonneg hσ]
      calc σ * lpNorm Q p SB ≤ σ * (constCB d p * √(d : ℝ) * √(s - t n)) :=
            mul_le_mul_of_nonneg_left (hSB_le s hs) hσ
        _ = σ * constCB d p * √(d : ℝ) * √(s - t n) := by ring
    change lpNorm Q p (zv s) ≤ _
    rw [hcongr]
    have htri1' : lpNorm Q p (T1 + (T2 + (T3 + T4))) ≤
        lpNorm Q p T1 + lpNorm Q p (T2 + (T3 + T4)) := htri1
    have htri2' : lpNorm Q p (T2 + (T3 + T4)) ≤
        lpNorm Q p T2 + lpNorm Q p (T3 + T4) := htri2
    have htri3' : lpNorm Q p (T3 + T4) ≤ lpNorm Q p T3 + lpNorm Q p T4 := htri3
    change lpNorm Q p (T1 + (T2 + (T3 + T4))) ≤ _
    linarith [htri1', htri2', htri3', ht1, ht2, ht3, ht4]
  let A_coef := σ * ((2 / 3) * constCB d p + (1 / 2) * γ * constCK d p * h_n +
    (1 / 6) * u * M * constCK d p * h_n ^ 2) * √(d : ℝ)
  have hA_nn : 0 ≤ A_coef := by
    dsimp [A_coef]; have := constCB_nonneg d p; have := constCK_nonneg d p; positivity
  have hΦ_gronwall : ∀ r ∈ Icc (t n) (t (n + 1)),
      ∫ s in (t n)..r, φ s ≤ A_coef * (r - t n) ^ ((3 : ℝ) / 2) +
        ∫ s in (t n)..r, (γ + u * M * (s - t n)) * ∫ w in (t n)..s, φ w := by
    intro r hr
    let Iv : ℝ → ℝ := fun s ↦ ∫ w in (t n)..s, φ w
    have hIv_cont : ContinuousOn Iv (Icc (t n) (t (n + 1))) := by
      let φ_ext : ℝ → ℝ := fun x ↦ φ (projIcc (t n) (t (n + 1)) hab x)
      have hc : Continuous φ_ext :=
        hφ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun x ↦ (projIcc (t n) (t (n + 1)) hab x).2
      refine (continuous_iterated_one hc (t n)).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hs.1] at hw
      simp [φ_ext, projIcc_of_mem hab ⟨hw.1, hw.2.trans hs.2⟩]
    let Ix : ℝ → ℝ := fun s ↦ ∫ w in (t n)..s, ψx w
    have hIx_cont : ContinuousOn Ix (Icc (t n) (t (n + 1))) := by
      let ψ_ext : ℝ → ℝ := fun x ↦ ψx (projIcc (t n) (t (n + 1)) hab x)
      have hc : Continuous ψ_ext :=
        hψx_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun x ↦ (projIcc (t n) (t (n + 1)) hab x).2
      refine (continuous_iterated_one hc (t n)).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hs.1] at hw
      simp [ψ_ext, projIcc_of_mem hab ⟨hw.1, hw.2.trans hs.2⟩]
    have hIx_le : ∀ s ∈ Icc (t n) r,
        Ix s ≤ (s - t n) * Iv s +
          (1 / 2) * σ * constCK d p * √(d : ℝ) * √h_n * (s - t n) ^ 2 := fun s hs ↦ by
      have hs_full : s ∈ Icc (t n) (t (n + 1)) := ⟨hs.1, hs.2.trans hr.2⟩
      have hi_iv : IntervalIntegrable Iv volume (t n) s :=
        (hIv_cont.mono (Icc_subset_Icc_right hs_full.2)).intervalIntegrable_of_Icc hs.1
      have hi_ψs : IntervalIntegrable ψx volume (t n) s :=
        (hψx_cont.mono (Icc_subset_Icc_right hs_full.2)).intervalIntegrable_of_Icc hs.1
      have hi_φs : IntervalIntegrable φ volume (t n) s :=
        (hφ_cont.mono (Icc_subset_Icc_right hs_full.2)).intervalIntegrable_of_Icc hs.1
      let C_lin : ℝ := σ * constCK d p * √(d : ℝ) * √h_n
      have hi_lin : IntervalIntegrable (fun w ↦ C_lin * (w - t n)) volume (t n) s :=
        ((continuous_id.sub continuous_const).const_mul C_lin).intervalIntegrable (μ := volume) _ _
      have h1 : ∫ w in (t n)..s, ψx w ≤
          ∫ w in (t n)..s, (Iv w + C_lin * (w - t n)) :=
        intervalIntegral.integral_mono_on hs.1 hi_ψs (hi_iv.add hi_lin)
          (fun w hw ↦ hzx_le_int w ⟨hw.1, hw.2.trans hs_full.2⟩)
      rw [intervalIntegral.integral_add hi_iv hi_lin,
        intervalIntegral.integral_const_mul, integral_sub_const_one] at h1
      have hIv_mono : ∫ w in (t n)..s, Iv w ≤ (s - t n) * Iv s := by
        have hm := intervalIntegral.integral_mono_on hs.1 hi_iv
          (intervalIntegrable_const (μ := volume)) (fun w hw ↦
            intervalIntegral.integral_mono_interval le_rfl hw.1 hw.2
              (ae_of_all _ fun _ ↦ lpNorm_nonneg _ _ _) hi_φs)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
      have hprod : C_lin * (1 / 2 * (s - t n) ^ 2) =
          (1 / 2) * σ * constCK d p * √(d : ℝ) * √h_n * (s - t n) ^ 2 := by
        dsimp [C_lin]; ring
      rw [hprod] at h1
      dsimp [Ix]
      linarith [h1, hIv_mono]
    have hφ_on_r : ∀ s ∈ Icc (t n) r,
        φ s ≤ ((γ + u * M * (s - t n)) * Iv s) +
          (γ * σ * constCK d p * √(d : ℝ) * √h_n * (s - t n) +
            (1 / 2) * u * M * σ * constCK d p * √(d : ℝ) * √h_n * (s - t n) ^ 2 +
            σ * constCB d p * √(d : ℝ) * (s - t n) ^ ((1 : ℝ) / 2)) := fun s hs ↦ by
      have hs_full : s ∈ Icc (t n) (t (n + 1)) := ⟨hs.1, hs.2.trans hr.2⟩
      have hp1 := hφ_pt_bound s hs_full
      have hp2 := mul_le_mul_of_nonneg_left (hIx_le s hs) (mul_nonneg hu hM)
      rw [Real.sqrt_eq_rpow (s - t n)] at hp1
      dsimp [Iv, Ix] at hp2 ⊢
      linarith
    have hi_g1 : IntervalIntegrable (fun s ↦ (γ + u * M * (s - t n)) * Iv s) volume (t n) r :=
      (((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).const_mul (u * M))).mul
        (hIv_cont.mono (Icc_subset_Icc_right hr.2)))).intervalIntegrable_of_Icc hr.1
    let C_p1 : ℝ := γ * σ * constCK d p * √(d : ℝ) * √h_n
    let C_p2 : ℝ := (1 / 2) * u * M * σ * constCK d p * √(d : ℝ) * √h_n
    let C_p3 : ℝ := σ * constCB d p * √(d : ℝ)
    have hi_p1 : IntervalIntegrable (fun s ↦ C_p1 * (s - t n)) volume (t n) r :=
      ((continuous_id.sub continuous_const).const_mul C_p1).intervalIntegrable (μ := volume) _ _
    have hi_p2 : IntervalIntegrable (fun s ↦ C_p2 * (s - t n) ^ 2) volume (t n) r :=
      (((continuous_id.sub continuous_const).pow 2).const_mul C_p2).intervalIntegrable
        (μ := volume) _ _
    have hi_p3 : IntervalIntegrable (fun s ↦ C_p3 * (s - t n) ^ ((1 : ℝ) / 2)) volume (t n) r := by
      have hc : ContinuousOn (fun s ↦ (s - t n) ^ ((1 : ℝ) / 2)) (Icc (t n) r) :=
        (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity)
      exact (hc.const_mul C_p3).intervalIntegrable_of_Icc hr.1
    have hmono := intervalIntegral.integral_mono_on hr.1
      ((hφ_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
      (hi_g1.add ((hi_p1.add hi_p2).add hi_p3)) hφ_on_r
    rw [intervalIntegral.integral_add hi_g1 ((hi_p1.add hi_p2).add hi_p3),
      intervalIntegral.integral_add (hi_p1.add hi_p2) hi_p3,
      intervalIntegral.integral_add hi_p1 hi_p2,
      intervalIntegral.integral_const_mul, integral_sub_const_one,
      intervalIntegral.integral_const_mul, integral_sub_const_two,
      intervalIntegral.integral_const_mul, integral_sub_half hr.1] at hmono
    have hlen_nn : 0 ≤ r - t n := sub_nonneg.mpr hr.1
    have hlen_le : r - t n ≤ h_n := sub_le_sub_right hr.2 (t n)
    have hsq_len : √(r - t n) ≤ √h_n := Real.sqrt_le_sqrt hlen_le
    have hrpow_32 : (r - t n) * √(r - t n) = (r - t n) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlen_nn (by norm_num)]
      congr 1; norm_num
    have h_p1_le : √h_n * ((1 / 2) * (r - t n) ^ 2) ≤
        (1 / 2) * h_n * (r - t n) ^ ((3 : ℝ) / 2) := by
      have h1 : (r - t n) ^ 2 * √h_n = ((r - t n) * √(r - t n)) * (√(r - t n) * √h_n) := by
        calc (r - t n) ^ 2 * √h_n = (r - t n) * (r - t n) * √h_n := by ring
          _ = (r - t n) * (√(r - t n) * √(r - t n)) * √h_n := by rw [Real.mul_self_sqrt hlen_nn]
          _ = ((r - t n) * √(r - t n)) * (√(r - t n) * √h_n) := by ring
      have h2 : √(r - t n) * √h_n ≤ √h_n * √h_n :=
        mul_le_mul_of_nonneg_right hsq_len (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hh_pos.le] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hlen_nn ((3 : ℝ) / 2))
      rw [← hrpow_32] at h3
      have h4 : (r - t n) ^ 2 * √h_n ≤ (r - t n) ^ ((3 : ℝ) / 2) * h_n := by
        rw [h1, ← hrpow_32]; exact h3
      linarith
    have h_p2_le : √h_n * ((1 / 3) * (r - t n) ^ 3) ≤
        (1 / 3) * h_n ^ 2 * (r - t n) ^ ((3 : ℝ) / 2) := by
      have h1 : (r - t n) ^ 3 * √h_n =
          ((r - t n) * √(r - t n)) * ((r - t n) * (√(r - t n) * √h_n)) := by
        calc (r - t n) ^ 3 * √h_n = (r - t n) * (r - t n) * (r - t n) * √h_n := by ring
          _ = (r - t n) * (r - t n) * (√(r - t n) * √(r - t n)) * √h_n := by
              rw [Real.mul_self_sqrt hlen_nn]
          _ = ((r - t n) * √(r - t n)) * ((r - t n) * (√(r - t n) * √h_n)) := by ring
      have h2 : (r - t n) * (√(r - t n) * √h_n) ≤ h_n * h_n := by
        have ha : √(r - t n) * √h_n ≤ h_n := by
          calc √(r - t n) * √h_n ≤ √h_n * √h_n :=
                mul_le_mul_of_nonneg_right hsq_len (Real.sqrt_nonneg _)
            _ = h_n := Real.mul_self_sqrt hh_pos.le
        exact mul_le_mul hlen_le ha (by positivity) hh_pos.le
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hlen_nn ((3 : ℝ) / 2))
      rw [← hrpow_32] at h3
      have h4 : (r - t n) ^ 3 * √h_n ≤ (r - t n) ^ ((3 : ℝ) / 2) * (h_n * h_n) := by
        rw [h1, ← hrpow_32]; exact h3
      nlinarith
    have hc1_nn : 0 ≤ γ * σ * constCK d p * √(d : ℝ) := by
      have := constCK_nonneg d p; positivity
    have hc2_nn : 0 ≤ (1 / 2) * u * M * σ * constCK d p * √(d : ℝ) := by
      have := constCK_nonneg d p; positivity
    have hm1 := mul_le_mul_of_nonneg_left h_p1_le hc1_nn
    have hm2 := mul_le_mul_of_nonneg_left h_p2_le hc2_nn
    dsimp [A_coef, Iv, C_p1, C_p2, C_p3] at hmono ⊢
    linarith [hmono, hm1, hm2]
  have hC2_bound : ∀ r ∈ Icc (t n) (t (n + 1)),
      ∫ s in (t n)..r, φ s ≤ constC2 d p γ u M h_n * √(d : ℝ) * (r - t n) ^ ((3 : ℝ) / 2) := by
    intro r hr
    have hgr := gronwall_linear_rate_rpow hab hφ_cont hA_nn hγ (mul_nonneg hu hM)
      (by norm_num) hΦ_gronwall r hr
    have heq : A_coef * Real.exp (γ * (t (n + 1) - t n) +
        (1 / 2) * (u * M) * (t (n + 1) - t n) ^ 2) = constC2 d p γ u M h_n * √(d : ℝ) := by
      have hexp_arg : γ * (t (n + 1) - t n) + (1 / 2) * (u * M) * (t (n + 1) - t n) ^ 2 =
          γ * h_n + (1 / 2) * u * M * h_n ^ 2 := by simp only [h_n, stepSize_def]; ring
      rw [hexp_arg]
      simp only [A_coef, constC2_def, σ]; ring
    rwa [heq] at hgr
  have hC3_bound : ∀ r ∈ Icc (t n) (t (n + 1)),
      ψx r ≤ constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n) := by
    intro r hr
    have hlen_nn : 0 ≤ r - t n := sub_nonneg.mpr hr.1
    have hsq_len : √(r - t n) ≤ √h_n := Real.sqrt_le_sqrt (sub_le_sub_right hr.2 (t n))
    have hr32 : (r - t n) ^ ((3 : ℝ) / 2) ≤ √h_n * (r - t n) := by
      have hid : (r - t n) ^ ((3 : ℝ) / 2) = √(r - t n) * (r - t n) := by
        rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlen_nn (by norm_num)]
        congr 1; norm_num
      rw [hid]; exact mul_le_mul_of_nonneg_right hsq_len hlen_nn
    have hc2 := (hzx_le_int r hr).trans (add_le_add (hC2_bound r hr) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left hr32
      (mul_nonneg (constC2_nonneg d p hγ hu hM hh_pos.le) (Real.sqrt_nonneg (d : ℝ)))
    simp only [constC3_def, σ] at hc2 ⊢
    linarith [hc2, hmul]
  have hC4_bound : ∀ r ∈ Icc (t n) (t (n + 1)),
      φ r ≤ constC4Rep d p γ u M h_n * √(d : ℝ) * √(r - t n) := by
    intro r hr
    have hlen_nn : 0 ≤ r - t n := sub_nonneg.mpr hr.1
    have hlen_le : r - t n ≤ h_n := sub_le_sub_right hr.2 (t n)
    have hsq_len : √(r - t n) ≤ √h_n := Real.sqrt_le_sqrt hlen_le
    have h1 := hφ_pt_bound r hr
    let C_zx : ℝ := constC3 d p γ u M h_n * √(d : ℝ) * √h_n
    have h_int_zx : ∫ s in (t n)..r, ψx s ≤ (1 / 2) * C_zx * (r - t n) ^ 2 := by
      have hi_lin : IntervalIntegrable (fun s ↦ C_zx * (s - t n)) volume (t n) r :=
        ((continuous_id.sub continuous_const).const_mul C_zx).intervalIntegrable (μ := volume) _ _
      have hm := intervalIntegral.integral_mono_on hr.1
        ((hψx_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
        hi_lin (fun s hs ↦ hC3_bound s ⟨hs.1, hs.2.trans hr.2⟩)
      rw [intervalIntegral.integral_const_mul, integral_sub_const_one] at hm
      linarith
    have hc2_r := hC2_bound r hr
    have hv_part : γ * (∫ s in (t n)..r, φ s) +
        γ * σ * constCK d p * √(d : ℝ) * √h_n * (r - t n) ≤
        γ * constC3 d p γ u M h_n * √(d : ℝ) * h_n * √(r - t n) := by
      have hr32 : (r - t n) ^ ((3 : ℝ) / 2) ≤ h_n * √(r - t n) := by
        have hid : (r - t n) ^ ((3 : ℝ) / 2) = (r - t n) * √(r - t n) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlen_nn (by norm_num)]
          congr 1; norm_num
        rw [hid]; exact mul_le_mul_of_nonneg_right hlen_le (Real.sqrt_nonneg _)
      have hr1 : √h_n * (r - t n) ≤ h_n * √(r - t n) := by
        calc √h_n * (r - t n) = √h_n * (√(r - t n) * √(r - t n)) := by
              rw [Real.mul_self_sqrt hlen_nn]
          _ = (√h_n * √(r - t n)) * √(r - t n) := by ring
          _ ≤ (√h_n * √h_n) * √(r - t n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_len (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
          _ = h_n * √(r - t n) := by rw [Real.mul_self_sqrt hh_pos.le]
      have hm_c2 := mul_le_mul_of_nonneg_left hr32
        (mul_nonneg (constC2_nonneg d p hγ hu hM hh_pos.le) (Real.sqrt_nonneg (d : ℝ)))
      have hm_ck := mul_le_mul_of_nonneg_left hr1
        (by have := constCK_nonneg d p; positivity : 0 ≤ γ * σ * constCK d p * √(d : ℝ))
      have hm_g := mul_le_mul_of_nonneg_left (hc2_r.trans hm_c2) hγ
      simp only [constC3_def, σ]
      linarith [hm_g, hm_ck]
    have hx_part : u * M * (∫ s in (t n)..r, ψx s) ≤
        (1 / 2) * u * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ 2 * √(r - t n) := by
      have hr2 : √h_n * (r - t n) ^ 2 ≤ h_n ^ 2 * √(r - t n) := by
        calc √h_n * (r - t n) ^ 2
            = (r - t n) * (√h_n * √(r - t n)) * √(r - t n) := by
                have := Real.mul_self_sqrt hlen_nn
                calc √h_n * (r - t n) ^ 2 = √h_n * ((r - t n) * (r - t n)) := by ring
                  _ = √h_n * ((r - t n) * (√(r - t n) * √(r - t n))) := by rw [this]
                  _ = (r - t n) * (√h_n * √(r - t n)) * √(r - t n) := by ring
          _ ≤ h_n * (√h_n * √h_n) * √(r - t n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hlen_le (mul_le_mul_of_nonneg_left hsq_len (Real.sqrt_nonneg _))
                  (by positivity) hh_pos.le)
                (Real.sqrt_nonneg _)
          _ = h_n ^ 2 * √(r - t n) := by rw [Real.mul_self_sqrt hh_pos.le]; ring
      have hc3_nn : 0 ≤ (1 / 2) * u * M * constC3 d p γ u M h_n * √(d : ℝ) := by
        have := constC3_nonneg d p hγ hu hM hh_pos.le; positivity
      have hm_uM := mul_le_mul_of_nonneg_left h_int_zx (mul_nonneg hu hM)
      have hm_r2 := mul_le_mul_of_nonneg_left hr2 hc3_nn
      dsimp [C_zx] at hm_uM
      linarith
    simp only [constC4Rep_def]
    linarith [h1, hv_part, hx_part]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hcongr : ∫ s in (t n)..r,
        lpNorm Q p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
          arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) =
        ∫ s in (t n)..r, φ s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      exact lpNorm_congr_ae p (ae_of_all Q fun ω ↦ (hzv_eq s ⟨hs.1, hs.2.trans hr.2⟩ ω).symm)
    rw [hcongr]; exact hC2_bound r hr
  · have hcongr : lpNorm Q p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) = ψx r :=
      lpNorm_congr_ae p (ae_of_all Q fun ω ↦ (hzx_eq r hr ω).symm)
    rw [hcongr]; exact hC3_bound r hr
  · have hcongr : lpNorm Q p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) = φ r :=
      lpNorm_congr_ae p (ae_of_all Q fun ω ↦ (hzv_eq r hr ω).symm)
    rw [hcongr]; exact hC4_bound r hr

/-- **Step-interval inside estimate (`thm:inside_estimate`, unconditional `L_p` form, `Remark`
`L1593`)**:
for `p ∈ {2, 4, 8}`, `n ≥ 0`, and `r ∈ [t_n, t_{n+1}]`:
1. `∫ s in t_n..r, ‖v_s - \wv_s‖_{L_p} ≤ C_2(p) √d (r - t_n)^{3/2}`,
2. `‖x_r - \wx_r‖_{L_p} ≤ C_3(p) √d √h_n (r - t_n)`,
3. `‖v_r - \wv_r‖_{L_p} ≤ C_4^{rep}(p) √d √(r - t_n)`. -/
theorem lpNorm_inside_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    let h_n := stepSize t n
    (∀ r ∈ Icc (t n) (t (n + 1)),
      ∫ s in (t n)..r,
        lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
          arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) ≤
        constC2 d p γ u M h_n * √(d : ℝ) * (r - t n) ^ ((3 : ℝ) / 2)) ∧
    (∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm P p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
        constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n)) ∧
    (∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
        constC4Rep d p γ u M h_n * √(d : ℝ) * √(r - t n)) := by
  have hP := hW.isProbabilityMeasure
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf γ u ht hz₀ hp_ge hz₀_mem n
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
  have hHK_mem : MemLp (fun ω ↦ brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) (ENNReal.ofReal p) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hHK_le : lpNorm P p (fun ω ↦ brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) ≤
      constCK d p * √(d : ℝ) * √(stepSize t n) :=
    (lpNorm_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n) hp).le
  have hSB_mem : ∀ s ∈ Icc (t n) (t (n + 1)),
      MemLp (fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) s)
        (ENNReal.ofReal p) P := fun s hs ↦ by
    have hB_l := hasLaw_brownianBridgePiecewise hW.toIsStandardBrownianVec (ht.nonneg n)
      (ht.strictMono n) hs.1 hs.2
    obtain ⟨_, _, hK_l, _⟩ :=
      hk_st_laws_and_indep hW.toIsStandardBrownianVec (ht.nonneg n) (ht.le_succ n)
    have h1 : MemLp (fun ω ↦ brownianBridgePiecewise (fun τ ↦ W τ ω) (t n) (t (n + 1)) s)
        (ENNReal.ofReal p) P :=
      hB_l.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
    have hK_m : MemLp (fun ω ↦ brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1)))
        (ENNReal.ofReal p) P := hK_l.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
    have h2 : MemLp (fun ω ↦ ((12 : ℝ) * ((s - t n) / (t (n + 1) - t n))) •
        brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) (ENNReal.ofReal p) P :=
      hK_m.const_smul ((12 : ℝ) * ((s - t n) / (t (n + 1) - t n)))
    have hsum := h1.add h2
    simpa only [shiftedBrownianBridge_def, Pi.add_def] using hsum
  have hSB_le : ∀ s ∈ Icc (t n) (t (n + 1)),
      lpNorm P p (fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) s) ≤
        constCB d p * √(d : ℝ) * √(s - t n) := fun s hs ↦ by
    have h := lpNorm_shiftedBrownianBridge_le hW.toIsStandardBrownianVec (ht.nonneg n)
      (ht.strictMono n) hs.1 hs.2 hp
    simpa only [shiftedBrownianBridge_sub_left] using h
  exact lpNorm_inside_estimate_of_measure hW hf hγ hu ht hz₀ hp n P hB_mem hB_bd hHK_mem hHK_le
    hSB_mem hSB_le

/-- Almost-sure step-interval conditional-kernel data on a standard Borel space:
for a.e. `ω ∂P`, the regular conditional kernel `Q = condExpKernel P (ℱ_{t_n}) ω` satisfies the
dominating envelope, `H_n + 6 K_n`, and shifted-bridge moment hypotheses of
`lpNorm_inside_estimate_of_measure`. -/
lemma exists_condKernel_step_data {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    ∃ B : Ω → ℝ,
      (∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω,
        ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ ≤ B ω ∧
        ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ ≤ B ω) ∧
      ∀ᵐ ω ∂P,
        let Q := ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω
        MemLp B (ENNReal.ofReal p) Q ∧
        MemLp (fun ω' ↦ brownianH (fun τ ↦ W τ ω') (t n) (t (n + 1)) +
          (6 : ℝ) • brownianK (fun τ ↦ W τ ω') (t n) (t (n + 1))) (ENNReal.ofReal p) Q ∧
        lpNorm Q p (fun ω' ↦ brownianH (fun τ ↦ W τ ω') (t n) (t (n + 1)) +
          (6 : ℝ) • brownianK (fun τ ↦ W τ ω') (t n) (t (n + 1))) ≤
          constCK d p * √(d : ℝ) * √(stepSize t n) ∧
        (∀ s ∈ Icc (t n) (t (n + 1)),
          MemLp (fun ω' ↦ shiftedBrownianBridge (fun τ ↦ W τ ω') (t n) (t (n + 1)) s)
            (ENNReal.ofReal p) Q) ∧
        (∀ s ∈ Icc (t n) (t (n + 1)),
          lpNorm Q p (fun ω' ↦ shiftedBrownianBridge (fun τ ↦ W τ ω') (t n) (t (n + 1)) s) ≤
            constCB d p * √(d : ℝ) * √(s - t n)) := by
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp_ge
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  have hlt : t n < t (n + 1) := ht.strictMono n
  have h_n_pos : 0 < stepSize t n := ht.stepSize_pos n
  have hmn : ℱ (t n).toNNReal ≤ mΩ := ℱ.le (t n).toNNReal
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf γ u ht hz₀ hp_ge hz₀_mem n
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦
    (norm_nonneg _).trans (hB_bd (t n) ⟨le_rfl, hab⟩ ω).1
  have hBp_int : Integrable (fun ω ↦ B ω ^ (p : ℝ)) P := by
    have hi : Integrable (fun ω ↦ ‖B ω‖ ^ (p : ℝ)) P := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        hB_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    exact hi.congr (ae_of_all P fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hB_nn ω)])
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) hlt
  have hHK_mem : MemLp HK (ENNReal.ofReal p) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hHKp_int : Integrable (fun ω ↦ ‖HK ω‖ ^ (p : ℝ)) P := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hHK_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hHK_ker_eq : (fun ω ↦ lpNorm (ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω)
      p HK) =ᵐ[P] fun _ ↦ lpNorm P p HK := by
    have hker := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hmn hHKp_int
    have hnn := condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) (p : ℝ) HK
    have hind := hW.condLpNorm_brownianH_add_K_eq (ht.nonneg n) hab hp_pos
    filter_upwards [hker, hnn, hind] with ω h1 h2 h3
    change (∫ y, ‖HK y‖ ^ (p : ℝ) ∂(ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω)) ^
      (1 / (p : ℝ)) = lpNorm P p HK
    rw [← h1, h2, h3]
  let SB : ℝ → Ω → Euc d := fun s ω ↦
    shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) s
  obtain ⟨_, _, hK_law, _⟩ := hk_st_laws_and_indep hW.toIsStandardBrownianVec (ht.nonneg n) hab
  have hK_mem : MemLp (fun ω ↦ brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1)))
      (ENNReal.ofReal p) P := hK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hrm_mem := memLp_brownianRunningMax hW.toIsStandardBrownianVec (ht.nonneg (n + 1)) hp_ge
  let B_sb : Ω → ℝ := fun ω ↦ 4 * brownianRunningMax W (t (n + 1)) ω +
    12 * ‖brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))‖
  have hBsb_mem : MemLp B_sb (ENNReal.ofReal p) P :=
    (hrm_mem.const_mul 4).add (hK_mem.norm.const_mul 12)
  have hSB_bd : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖SB s ω‖ ≤ B_sb ω := fun s hs ω ↦ by
    have hfrac_nn : 0 ≤ (s - t n) / stepSize t n := div_nonneg (sub_nonneg.mpr hs.1) h_n_pos.le
    have hfrac_le : (s - t n) / stepSize t n ≤ 1 :=
      (div_le_one h_n_pos).mpr (sub_le_sub_right hs.2 (t n))
    have hW_s := norm_le_brownianRunningMax hW.continuous_path (ht.nonneg (n + 1)) ω
      ⟨(ht.nonneg n).trans hs.1, hs.2⟩
    have hW_a := norm_le_brownianRunningMax hW.continuous_path (ht.nonneg (n + 1)) ω
      ⟨ht.nonneg n, hab⟩
    have hW_b := norm_le_brownianRunningMax hW.continuous_path (ht.nonneg (n + 1)) ω
      ⟨ht.nonneg (n + 1), le_rfl⟩
    have hrm_nn : 0 ≤ brownianRunningMax W (t (n + 1)) ω := (norm_nonneg _).trans hW_a
    have h1 : ‖W s ω - W (t n) ω‖ ≤ 2 * brownianRunningMax W (t (n + 1)) ω := by
      calc ‖W s ω - W (t n) ω‖ ≤ ‖W s ω‖ + ‖W (t n) ω‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have h2 : ‖((s - t n) / stepSize t n) • (W (t (n + 1)) ω - W (t n) ω)‖ ≤
        2 * brownianRunningMax W (t (n + 1)) ω := by
      rw [norm_smul, Real.norm_of_nonneg hfrac_nn]
      have hwb : ‖W (t (n + 1)) ω - W (t n) ω‖ ≤ 2 * brownianRunningMax W (t (n + 1)) ω := by
        calc ‖W (t (n + 1)) ω - W (t n) ω‖ ≤ ‖W (t (n + 1)) ω‖ + ‖W (t n) ω‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      calc (s - t n) / stepSize t n * ‖W (t (n + 1)) ω - W (t n) ω‖
          ≤ 1 * (2 * brownianRunningMax W (t (n + 1)) ω) :=
            mul_le_mul hfrac_le hwb (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h3 : ‖(12 * ((s - t n) / stepSize t n)) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))‖ ≤
        12 * ‖brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) hfrac_nn)]
      have : 12 * ((s - t n) / stepSize t n) ≤ 12 := by linarith
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have hSB_eq : SB s ω = (W s ω - W (t n) ω) -
        ((s - t n) / stepSize t n) • (W (t (n + 1)) ω - W (t n) ω) +
        (12 * ((s - t n) / stepSize t n)) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1)) := by
      simp only [SB, shiftedBrownianBridge_def, brownianBridgePiecewise_def, stepSize_def]
      abel
    rw [hSB_eq]
    calc ‖(W s ω - W (t n) ω) -
            ((s - t n) / stepSize t n) • (W (t (n + 1)) ω - W (t n) ω) +
            (12 * ((s - t n) / stepSize t n)) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))‖
        ≤ ‖(W s ω - W (t n) ω) -
            ((s - t n) / stepSize t n) • (W (t (n + 1)) ω - W (t n) ω)‖ +
          ‖(12 * ((s - t n) / stepSize t n)) •
            brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))‖ := norm_add_le _ _
      _ ≤ (‖W s ω - W (t n) ω‖ +
            ‖((s - t n) / stepSize t n) • (W (t (n + 1)) ω - W (t n) ω)‖) +
          ‖(12 * ((s - t n) / stepSize t n)) •
            brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ B_sb ω := by dsimp [B_sb]; linarith
  have hBsb_nn : ∀ ω, 0 ≤ B_sb ω := fun ω ↦
    (norm_nonneg _).trans (hSB_bd (t n) ⟨le_rfl, hab⟩ ω)
  have hBsbp_int : Integrable (fun ω ↦ B_sb ω ^ (p : ℝ)) P := by
    have hi : Integrable (fun ω ↦ ‖B_sb ω‖ ^ (p : ℝ)) P := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        hBsb_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    exact hi.congr (ae_of_all P fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hBsb_nn ω)])
  have hSB_sm : ∀ s ∈ Icc (t n) (t (n + 1)), StronglyMeasurable (SB s) := fun s _ ↦ by
    have hm_ws : Measurable (fun ω ↦ W s ω - W (t n) ω) :=
      (hW.measurable_eval s).sub (hW.measurable_eval (t n))
    have hm_wb : Measurable (fun ω ↦ W (t (n + 1)) ω - W (t n) ω) :=
      (hW.measurable_eval (t (n + 1))).sub (hW.measurable_eval (t n))
    have hm1 : Measurable (fun ω ↦
        (W s ω - W (t n) ω) -
          ((s - t n) / (t (n + 1) - t n)) • (W (t (n + 1)) ω - W (t n) ω)) :=
      hm_ws.sub (hm_wb.const_smul ((s - t n) / (t (n + 1) - t n)))
    have hm2 : Measurable (fun ω ↦
        ((12 : ℝ) * ((s - t n) / (t (n + 1) - t n))) •
          brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) := by
      let rPt : ℕ → ℕ → ℝ := fun N k ↦ t n + (k : ℝ) * ((t (n + 1) - t n) / (N + 1 : ℝ))
      let S : ℕ → Ω → Euc d := fun N ω ↦ (1 / (t (n + 1) - t n) ^ 2) •
        (((t (n + 1) - t n) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
          ((1 / 2 : ℝ) * (t (n + 1) - t n) - (rPt N k - t n)) •
            ((W (rPt N k) ω - W (t n) ω) -
              ((rPt N k - t n) / (t (n + 1) - t n)) • (W (t (n + 1)) ω - W (t n) ω)))
      have hSm : ∀ N, Measurable (S N) := fun N ↦ by
        have hterm : ∀ k ∈ Finset.range (N + 1), Measurable (fun ω ↦
            ((1 / 2 : ℝ) * (t (n + 1) - t n) - (rPt N k - t n)) •
              ((W (rPt N k) ω - W (t n) ω) -
                ((rPt N k - t n) / (t (n + 1) - t n)) • (W (t (n + 1)) ω - W (t n) ω))) := by
          intro k _
          have hm_wk : Measurable (fun ω ↦ W (rPt N k) ω - W (t n) ω) :=
            (hW.measurable_eval (rPt N k)).sub (hW.measurable_eval (t n))
          exact (hm_wk.sub (hm_wb.const_smul ((rPt N k - t n) / (t (n + 1) - t n)))).const_smul
            ((1 / 2 : ℝ) * (t (n + 1) - t n) - (rPt N k - t n))
        exact ((Finset.measurable_sum (Finset.range (N + 1)) hterm).const_smul
          ((t (n + 1) - t n) / (N + 1 : ℝ))).const_smul (1 / (t (n + 1) - t n) ^ 2)
      have hK_m : Measurable (fun ω ↦ brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) :=
        measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 fun ω ↦ by
          have hc : ContinuousOn (fun r ↦ ((1 / 2 : ℝ) * (t (n + 1) - t n) - (r - t n)) •
              ((W r ω - W (t n) ω) -
                ((r - t n) / (t (n + 1) - t n)) • (W (t (n + 1)) ω - W (t n) ω)))
              (Icc (t n) (t (n + 1))) :=
            ((continuous_const.sub (continuous_id.sub continuous_const)).smul
              (((hW.continuous_path ω).sub continuous_const).sub
                (((continuous_id.sub continuous_const).div_const _).smul
                  continuous_const))).continuousOn
          simpa only [S, brownianK_def, rPt] using
            (tendsto_riemannSum_integral hlt hc).const_smul (1 / (t (n + 1) - t n) ^ 2))
      exact hK_m.const_smul ((12 : ℝ) * ((s - t n) / (t (n + 1) - t n)))
    have hsum := (hm1.add hm2).stronglyMeasurable
    have heq : SB s = fun ω ↦
        ((W s ω - W (t n) ω) -
          ((s - t n) / (t (n + 1) - t n)) • (W (t (n + 1)) ω - W (t n) ω)) +
        ((12 : ℝ) * ((s - t n) / (t (n + 1) - t n))) •
          brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1)) := funext fun ω ↦ by
      simp only [SB, shiftedBrownianBridge_def, brownianBridgePiecewise_def]
      abel
    rwa [heq]
  have hSB_cont : ∀ ω, ContinuousOn (fun s ↦ SB s ω) (Icc (t n) (t (n + 1))) := fun ω ↦ by
    have hc : Continuous (fun s ↦
        ((W s ω - W (t n) ω) -
          ((s - t n) / (t (n + 1) - t n)) • (W (t (n + 1)) ω - W (t n) ω)) +
        ((12 : ℝ) * ((s - t n) / (t (n + 1) - t n))) •
          brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))) :=
      (((hW.continuous_path ω).sub continuous_const).sub
        (((continuous_id.sub continuous_const).div_const _).smul continuous_const)).add
        ((((continuous_id.sub continuous_const).div_const _).const_mul 12).smul continuous_const)
    refine hc.continuousOn.congr fun s _ ↦ ?_
    simp only [SB, shiftedBrownianBridge_def, brownianBridgePiecewise_def]
    abel
  have hSB_rat_ae : ∀ᵐ ω ∂P, ∀ q : {q : ℚ // (q : ℝ) ∈ Icc (t n) (t (n + 1))},
      lpNorm (ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω) p (SB q.1) ≤
        constCB d p * √(d : ℝ) * √((q.1 : ℝ) - t n) := by
    rw [ae_all_iff]
    intro q
    have hSBq_mem : MemLp (SB q.1) (ENNReal.ofReal p) P :=
      hBsb_mem.mono' (hSB_sm q.1 q.2).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by simpa [Real.norm_of_nonneg (hBsb_nn ω)] using hSB_bd q.1 q.2 ω)
    have hSBq_int : Integrable (fun ω ↦ ‖SB q.1 ω‖ ^ (p : ℝ)) P := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        hSBq_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    have hker := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hmn hSBq_int
    have hnn := condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) (p : ℝ) (SB q.1)
    have hind := hW.condLpNorm_shiftedBrownianBridge_eq (ht.nonneg n) q.2.1 q.2.2 hp_pos
    filter_upwards [hker, hnn, hind] with ω h1 h2 h3
    have hkeq : lpNorm (ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω) p (SB q.1) =
        lpNorm P p (SB q.1) := by
      change (∫ y, ‖SB q.1 y‖ ^ (p : ℝ) ∂(ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω)) ^
        (1 / (p : ℝ)) = lpNorm P p (SB q.1)
      rw [← h1, h2, h3]
    rw [hkeq]
    have hbd := lpNorm_shiftedBrownianBridge_le hW.toIsStandardBrownianVec (ht.nonneg n) hlt
      q.2.1 q.2.2 hp
    simpa only [SB, shiftedBrownianBridge_sub_left] using hbd
  refine ⟨B, hB_bd, ?_⟩
  filter_upwards [hBp_int.condExpKernel_ae (m := ℱ (t n).toNNReal),
    ae_of_ae_trim hmn
      (ProbabilityTheory.aestronglyMeasurable_trim_condExpKernel hmn hB_mem.aestronglyMeasurable),
    hHKp_int.condExpKernel_ae (m := ℱ (t n).toNNReal),
    ae_of_ae_trim hmn
      (ProbabilityTheory.aestronglyMeasurable_trim_condExpKernel hmn hHK_mem.aestronglyMeasurable),
    hHK_ker_eq,
    hBsbp_int.condExpKernel_ae (m := ℱ (t n).toNNReal),
    ae_of_ae_trim hmn
      (ProbabilityTheory.aestronglyMeasurable_trim_condExpKernel hmn hBsb_mem.aestronglyMeasurable),
    hSB_rat_ae]
    with ω hB_ker hB_Q_m hHK_ker hHK_Q_m hHK_eq hBsb_ker hBsb_Q_m hSB_q
  let Q := ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω
  have hB_Q_mem : MemLp B (ENNReal.ofReal p) Q := by
    have hm : AEStronglyMeasurable B Q :=
      (hB_mem.aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable.congr hB_Q_m.symm
    exact memLp_iff_lpNorm_lt_top hp_pos hm
      (hB_ker.congr (ae_of_all Q fun ω' ↦ by dsimp only; rw [Real.norm_of_nonneg (hB_nn ω')]))
  have hHK_Q_mem : MemLp HK (ENNReal.ofReal p) Q :=
    memLp_iff_lpNorm_lt_top hp_pos
      ((hHK_mem.aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable.congr hHK_Q_m.symm)
      hHK_ker
  have hHK_Q_le : lpNorm Q p HK ≤ constCK d p * √(d : ℝ) * √(stepSize t n) := by
    rw [hHK_eq, lpNorm_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) hlt hp, stepSize_def]
  have hBsb_Q_mem : MemLp B_sb (ENNReal.ofReal p) Q := by
    have hm : AEStronglyMeasurable B_sb Q :=
      (hBsb_mem.aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable.congr
        hBsb_Q_m.symm
    exact memLp_iff_lpNorm_lt_top hp_pos hm
      (hBsb_ker.congr (ae_of_all Q fun ω' ↦ by dsimp only; rw [Real.norm_of_nonneg (hBsb_nn ω')]))
  have hSB_Q_mem : ∀ s ∈ Icc (t n) (t (n + 1)), MemLp (SB s) (ENNReal.ofReal p) Q := fun s hs ↦
    hBsb_Q_mem.mono' (hSB_sm s hs).aestronglyMeasurable
      (ae_of_all Q fun ω' ↦ by simpa [Real.norm_of_nonneg (hBsb_nn ω')] using hSB_bd s hs ω')
  have hSB_kcont : ContinuousOn (fun s ↦ lpNorm Q p (SB s)) (Icc (t n) (t (n + 1))) :=
    continuousOn_lpNorm_of_dominated hab hp_ge hSB_cont
      (fun s hs ↦ (hSB_sm s hs).aestronglyMeasurable) hBsb_Q_mem hSB_bd
  have hSB_Q_le : ∀ s ∈ Icc (t n) (t (n + 1)),
      lpNorm Q p (SB s) ≤ constCB d p * √(d : ℝ) * √(s - t n) := by
    intro s hs
    have hq_ex : ∀ k : ℕ, ∃ q : {q : ℚ // (q : ℝ) ∈ Icc (t n) (t (n + 1))},
        |(q.1 : ℝ) - s| < 1 / ((k : ℝ) + 1) := fun k ↦ by
      let ε := 1 / ((k : ℝ) + 2)
      have hε : 0 < ε := by positivity
      let a := max (t n) (s - ε)
      let b := min (t (n + 1)) (s + ε)
      have hab' : a < b :=
        max_lt (lt_min hlt (by linarith [hs.1, hε])) (lt_min (by linarith [hs.2, hε]) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab'
      have hq_mem : (q : ℝ) ∈ Icc (t n) (t (n + 1)) :=
        ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
      refine ⟨⟨q, hq_mem⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
      · have h1 : s - ε < q := lt_of_le_of_lt (le_max_right _ _) hq1
        have h2 : ε < 1 / ((k : ℝ) + 1) := by
          dsimp [ε]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      · have h1 : (q : ℝ) < s + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
        have h2 : ε < 1 / ((k : ℝ) + 1) := by
          dsimp [ε]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
    choose qseq hqseq using hq_ex
    have htend_s : Tendsto (fun k ↦ ((qseq k).1 : ℝ)) atTop (𝓝[Icc (t n) (t (n + 1))] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ (qseq k).2)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hqseq k).trans_le ((one_div_le_one_div (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hk 1) |>.trans hN.le)
    have hlhs : Tendsto (fun k ↦ lpNorm Q p (SB (qseq k).1)) atTop (𝓝 (lpNorm Q p (SB s))) :=
      (hSB_kcont s hs).tendsto.comp htend_s
    have hrhs_cont : Continuous (fun x ↦ constCB d p * √(d : ℝ) * √(x - t n)) := by fun_prop
    have hrhs : Tendsto (fun k ↦ constCB d p * √(d : ℝ) * √(((qseq k).1 : ℝ) - t n)) atTop
        (𝓝 (constCB d p * √(d : ℝ) * √(s - t n))) :=
      (hrhs_cont.tendsto s).comp (tendsto_nhds_of_tendsto_nhdsWithin htend_s)
    exact le_of_tendsto_of_tendsto' hlhs hrhs fun k ↦ hSB_q (qseq k)
  exact ⟨hB_Q_mem, hHK_Q_mem, hHK_Q_le, hSB_Q_mem, hSB_Q_le⟩

/-- **Step-interval inside estimate (`thm:inside_estimate`, regular conditional kernel `L_p^n`
form)**:
for `p ∈ {2, 4, 8}`, `n ≥ 0`, almost surely for all `r ∈ [t_n, t_{n+1}]`,
1. `∫ s in t_n..r, ‖v_s - \wv_s‖_{L_p^n} ≤ C_2(p) √d (r - t_n)^{3/2}`,
2. `‖x_r - \wx_r‖_{L_p^n} ≤ C_3(p) √d √h_n (r - t_n)`,
3. `‖v_r - \wv_r‖_{L_p^n} ≤ C_4^{rep}(p) √d √(r - t_n)`. -/
theorem condKernelLpNorm_inside_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) {t : ℕ → ℝ}
    (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    let h_n := stepSize t n
    ∀ᵐ ω ∂P,
      let Q := ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω
      (∀ r ∈ Icc (t n) (t (n + 1)),
        ∫ s in (t n)..r,
          lpNorm Q p
            (fun ω' ↦ uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') s -
              arcV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') n s) ≤
          constC2 d p γ u M h_n * √(d : ℝ) * (r - t n) ^ ((3 : ℝ) / 2)) ∧
      (∀ r ∈ Icc (t n) (t (n + 1)),
        lpNorm Q p
          (fun ω' ↦ uldX γ u f (fun τ ↦ W τ ω') (z₀ ω') r -
            arcX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') n r) ≤
          constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n)) ∧
      (∀ r ∈ Icc (t n) (t (n + 1)),
        lpNorm Q p
          (fun ω' ↦ uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') r -
            arcV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') n r) ≤
          constC4Rep d p γ u M h_n * √(d : ℝ) * √(r - t n)) := by
  obtain ⟨B, hB_bd, hae⟩ := exists_condKernel_step_data hW hf γ u ht hz₀ hp hz₀_mem n
  filter_upwards [hae] with ω ⟨hB_Q, hHK_Q, hHK_le, hSB_Q, hSB_le⟩
  exact lpNorm_inside_estimate_of_measure hW hf hγ hu ht hz₀ hp n
    (ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω)
    hB_Q hB_bd hHK_Q hHK_le hSB_Q hSB_le

/-- **Step-interval inside estimate (`thm:inside_estimate`, `condLpNorm` `L_p^n` form for
`r ∈ [t_n, t_{n+1}]`)**:
1. `‖x_r - \wx_r‖_{L_p^n} ≤ᵐ[P] C_3(p) √d √h_n (r - t_n)`,
2. `‖v_r - \wv_r‖_{L_p^n} ≤ᵐ[P] C_4^{rep}(p) √d √(r - t_n)`. -/
theorem condLpNorm_inside_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) {t : ℕ → ℝ}
    (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ)
    {r : ℝ} (hr : r ∈ Icc (t n) (t (n + 1))) :
    let h_n := stepSize t n
    (condLpNorm P (ℱ (t n).toNNReal) p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤ᵐ[P]
      fun _ ↦ constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n)) ∧
    (condLpNorm P (ℱ (t n).toNNReal) p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤ᵐ[P]
      fun _ ↦ constC4Rep d p γ u M h_n * √(d : ℝ) * √(r - t n)) := by
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp_ge
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hmn : ℱ (t n).toNNReal ≤ mΩ := ℱ.le (t n).toNNReal
  let zx_r : Ω → Euc d := fun ω ↦
    uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r
  let zv_r : Ω → Euc d := fun ω ↦
    uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r
  have hzx_mem : MemLp zx_r (ENNReal.ofReal p) P :=
    (memLp_uldX_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
      ⟨(ht.nonneg n).trans hr.1, hr.2⟩ hz₀_mem).sub (memLp_arcX hW hf γ u ht hz₀ hp_ge hz₀_mem n r)
  have hzv_mem : MemLp zv_r (ENNReal.ofReal p) P :=
    (memLp_uldV_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
      ⟨(ht.nonneg n).trans hr.1, hr.2⟩ hz₀_mem).sub (memLp_arcV hW hf γ u ht hz₀ hp_ge hz₀_mem n r)
  have hzx_int : Integrable (fun ω ↦ ‖zx_r ω‖ ^ (p : ℝ)) P := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hzx_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hzv_int : Integrable (fun ω ↦ ‖zv_r ω‖ ^ (p : ℝ)) P := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hzv_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hker := condKernelLpNorm_inside_estimate hW hf hγ hu ht hz₀ hp hz₀_mem n
  constructor
  · filter_upwards [ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hmn hzx_int,
      condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) (p : ℝ) zx_r, hker]
      with ω h1 h2 ⟨_, hx, _⟩
    change condLpNorm P (ℱ (t n).toNNReal) (p : ℝ) zx_r ω ≤ _
    rw [← h2, h1]
    exact hx r hr
  · filter_upwards [ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hmn hzv_int,
      condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) (p : ℝ) zv_r, hker]
      with ω h1 h2 ⟨_, _, hv⟩
    change condLpNorm P (ℱ (t n).toNNReal) (p : ℝ) zv_r ω ≤ _
    rw [← h2, h1]
    exact hv r hr

end StepEnvelopeAndUnconditionalInside

end Papers.arxiv_2101_03446
