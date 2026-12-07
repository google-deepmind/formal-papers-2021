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

public import Papers.arxiv_2101_03446.HessianLocal

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Global Second-Order (Lipschitz-Hessian) Convergence Estimates (Appendix D.1, Part 2)

Formalizes the second-order local and global convergence estimates (`.tex` lines 1982–2068) of
Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* **Second-order local linear-combination estimate (`thm:second_local_estimate`)**:
  `lpNorm_second_local_estimate`.
* **Second-order local coordinate estimate (`thm:second_local_estimate_y`)**:
  `lpNorm_second_local_estimate_y`.
* **Constant-step second-order global estimate (`thm:const_step_med_estimate`)**:
  `lpNorm_yErr_constGrid_med_le`.
* **Lipschitz-Hessian convergence order (`cor:hessian_order`)**:
  `lpNorm_yErr_constGrid_med_order_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section HessianGlobalEstimates

/-- **Second-order local linear-combination estimate (`thm:second_local_estimate`, repaired with
`constC8LamRep`)**:
For stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `λ ≤ γ`, and step `n ≥ 0`,
`‖(λ x_{t_{n+1}} + v_{t_{n+1}}) - (λ x'_{n+1} + v'_{n+1})‖_{L_2} ≤`
`constC8LamRep d γ u M M₂ lam h_n * d * h_n^{7/2}`. -/
theorem lpNorm_second_local_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ γ u lam : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hlam : lam ≤ γ) {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    lpNorm P 2 (fun ω ↦
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
        (lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
          primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))) ≤
      constC8LamRep d γ u M M₂ lam h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
  intro hf1 h_n
  have hP := hW.isProbabilityMeasure
  have hM : 0 ≤ M := hf.hM
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  have hη_nn : 0 ≤ γ - lam := sub_nonneg.mpr hlam
  have hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf1 γ u ht hz₀ one_le_two hz₀_mem n
  obtain ⟨hIv3_mem, hIg2_mem, hIg3_mem, hIv3_bd, _, hIg2_bd, hIg3_bd⟩ :=
    step_iterated_l2_bounds hW hγ.le hu.le hf1 ht hz₀ hz₀_mem n
  let zv : ℝ → Ω → Euc d := fun s ω ↦
    uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
  let zg : ℝ → Ω → Euc d := fun s ω ↦
    gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)) -
      gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s)
  let zg_rev : ℝ → Ω → Euc d := fun s ω ↦ -zg s ω
  have hzg_unc : StronglyMeasurable (Function.uncurry zg) := by
    have hu_uldX := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uncurry_uldFlow hW hf1 γ u hz₀)
    have hu_arcX := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uncurry_arcFlow hW hf1 γ u ht hz₀ n)
    exact (hf1.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hu_uldX).sub
      (hf1.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hu_arcX)
  have hzg_rev_unc : StronglyMeasurable (Function.uncurry zg_rev) := hzg_unc.neg
  have hzg_rev_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zg_rev r ω‖ ≤ 2 * M * B ω :=
    fun r hr ω ↦ by
      have ⟨h1, h2⟩ := hB_bd r hr ω
      dsimp [zg_rev, zg]; rw [norm_neg, max_eq_right ((ht.nonneg n).trans hr.1)]
      have hdx : ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ ≤ 2 * B ω :=
        (norm_sub_le _ _).trans
          ((add_le_add (norm_fst_le_vec2 _) (norm_fst_le_vec2 _)).trans (by linarith))
      exact (hf1.norm_gradient_sub_le _ _).trans
        ((mul_le_mul_of_nonneg_left hdx hM).trans_eq (by ring))
  have hzg_rev_cont : ∀ ω, ContinuousOn (fun s ↦ zg_rev s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    (((hf1.lipschitzWith_gradient.continuous.comp
      ((continuous_uldX hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id))).sub
      (hf1.lipschitzWith_gradient.continuous.comp
        (continuous_arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n))).continuousOn).neg
  have hzg_rev_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zg_rev r) (ENNReal.ofReal 2) P :=
    fun r hr ↦ (hB_mem.const_mul (2 * M)).mono'
      (hzg_rev_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzg_rev_bd r hr ω)
  let Iv3 : Ω → Euc d := fun ω ↦
    ∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂, zv r₃ ω
  let Ig2 : Ω → Euc d := fun ω ↦
    ∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, zg r₂ ω
  let Ig3 : Ω → Euc d := fun ω ↦
    ∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂, zg r₃ ω
  let Igr1 : Ω → Euc d := fun ω ↦ ∫ r in (t n)..(t (n + 1)), zg_rev r ω
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) (t n) (t (n + 1)) +
      (6 : ℝ) • brownianK (fun τ ↦ W τ ω) (t n) (t (n + 1))
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
  have hHK_mem : MemLp HK (ENNReal.ofReal 2) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal 2) (by simp)
  have hHK_le : lpNorm P 2 HK ≤ constCK d 2 * √(d : ℝ) * √h_n :=
    (lpNorm_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
      (Or.inl rfl)).le
  obtain ⟨hIgr1_mem, _⟩ := memLp_and_lpNorm_intervalIntegral_le hab ⟨hab, le_rfl⟩ one_le_two
    hzg_rev_unc hzg_rev_cont hzg_rev_mem (hB_mem.const_mul (2 * M)) hzg_rev_bd
  have hIgr1_bd : lpNorm P 2 Igr1 ≤ constC7Rep d γ u M M₂ h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
    have hcongr : Igr1 = fun ω ↦ ∫ r in (t n)..(t (n + 1)),
        (gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r)) := by
      funext ω
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hab] at hr
      dsimp [zg_rev, zg]; rw [max_eq_right ((ht.nonneg n).trans hr.1)]; abel
    rw [hcongr]
    exact lpNorm_grad_arcX_sub_uldX_integral_le hW hγ hu hf hf2 ht hz₀ hz₀_law n
  have heq_main : (fun ω ↦
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
        (lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
          primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))) =
      fun ω ↦ (-((γ - lam) * γ ^ 2)) • Iv3 ω + (((γ - lam) * u) • Ig2 ω +
        (((γ - lam) * ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * h_n ^ 3)) • HK ω +
          ((-((γ - lam) * (γ * u))) • Ig3 ω + u • Igr1 ω))) := by
    funext ω
    have hke := key_expansion hf1 γ u lam ht (hW.continuous_path ω) (z₀ ω) n
    have hiv3_eq : (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
        (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r₃ -
          arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₃)) = Iv3 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
      rw [uIcc_of_le hr₂.1] at hr₃
      dsimp [Iv3, zv]; rw [max_eq_right ((ht.nonneg n).trans hr₃.1)]
    have hig2_eq : (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁,
        (gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r₂) -
          gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₂))) = Ig2 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      dsimp [Ig2, zg]; rw [max_eq_right ((ht.nonneg n).trans hr₂.1)]
    have hig3_eq : (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
        (gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r₃) -
          gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₃))) = Ig3 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
      rw [uIcc_of_le hr₂.1] at hr₃
      dsimp [Ig3, zg]; rw [max_eq_right ((ht.nonneg n).trans hr₃.1)]
    have higr1_eq : (∫ r in (t n)..(t (n + 1)),
        (gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r))) = Igr1 ω := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hab] at hr
      dsimp [Igr1, zg_rev, zg]; rw [max_eq_right ((ht.nonneg n).trans hr.1)]; abel
    rw [hke, hiv3_eq, hig2_eq, hig3_eq, higr1_eq]
    dsimp only [HK, h_n]
    module
  rw [heq_main]
  let T1 := (-((γ - lam) * γ ^ 2)) • Iv3
  let T2 := ((γ - lam) * u) • Ig2
  let T3 := ((γ - lam) * ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * h_n ^ 3)) • HK
  let T4 := (-((γ - lam) * (γ * u))) • Ig3
  let T5 := u • Igr1
  have hT1 : MemLp T1 (ENNReal.ofReal 2) P := hIv3_mem.const_smul _
  have hT2 : MemLp T2 (ENNReal.ofReal 2) P := hIg2_mem.const_smul _
  have hT3 : MemLp T3 (ENNReal.ofReal 2) P := hHK_mem.const_smul _
  have hT4 : MemLp T4 (ENNReal.ofReal 2) P := hIg3_mem.const_smul _
  have hT5 : MemLp T5 (ENNReal.ofReal 2) P := hIgr1_mem.const_smul _
  have tri1 := lpNorm_add_le one_le_two hT1 (hT2.add (hT3.add (hT4.add hT5)))
  have tri2 := lpNorm_add_le one_le_two hT2 (hT3.add (hT4.add hT5))
  have tri3 := lpNorm_add_le one_le_two hT3 (hT4.add hT5)
  have tri4 := lpNorm_add_le one_le_two hT4 hT5
  have hb1 : lpNorm P 2 T1 ≤ (γ - lam) * γ ^ 2 *
      ((4 / 35) * constC2 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := by
    change lpNorm P 2 (fun ω ↦ (-((γ - lam) * γ ^ 2)) • Iv3 ω) ≤ _
    rw [lpNorm_smul P (by norm_num), abs_neg, abs_of_nonneg (mul_nonneg hη_nn (sq_nonneg γ))]
    exact mul_le_mul_of_nonneg_left hIv3_bd (mul_nonneg hη_nn (sq_nonneg γ))
  have hb2 : lpNorm P 2 T2 ≤ (γ - lam) * u *
      ((1 / 6) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := by
    change lpNorm P 2 (fun ω ↦ ((γ - lam) * u) • Ig2 ω) ≤ _
    rw [lpNorm_smul P (by norm_num), abs_of_nonneg (mul_nonneg hη_nn hu.le)]
    exact mul_le_mul_of_nonneg_left hIg2_bd (mul_nonneg hη_nn hu.le)
  have hb3 : lpNorm P 2 T3 ≤ (γ - lam) * ((1 / 6) * γ ^ 2 * sigmaVal γ u * h_n ^ 3) *
      (constCK d 2 * √(d : ℝ) * √h_n) := by
    change lpNorm P 2 (fun ω ↦
        ((γ - lam) * ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * h_n ^ 3)) • HK ω) ≤ _
    have hσ := sigmaVal_nonneg γ u
    rw [lpNorm_smul P (by norm_num), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hHK_le (by positivity)
  have hb4 : lpNorm P 2 T4 ≤ (γ - lam) * (γ * u) *
      ((1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2)) := by
    change lpNorm P 2 (fun ω ↦ (-((γ - lam) * (γ * u))) • Ig3 ω) ≤ _
    rw [lpNorm_smul P (by norm_num), abs_neg,
      abs_of_nonneg (mul_nonneg hη_nn (mul_nonneg hγ.le hu.le))]
    exact mul_le_mul_of_nonneg_left hIg3_bd (mul_nonneg hη_nn (mul_nonneg hγ.le hu.le))
  have hb5 : lpNorm P 2 T5 ≤
      u * (constC7Rep d γ u M M₂ h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := by
    change lpNorm P 2 (fun ω ↦ u • Igr1 ω) ≤ _
    rw [lpNorm_smul P (by norm_num), abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left hIgr1_bd hu.le
  have hh92_eq : h_n ^ ((9 : ℝ) / 2) = h_n * h_n ^ ((7 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hh_nn (by norm_num)]
    congr 1; norm_num
  have hh3_eq : h_n ^ 3 * √h_n = h_n ^ ((7 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 3,
      ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
    congr 1; norm_num
  calc lpNorm P 2 (T1 + (T2 + (T3 + (T4 + T5))))
      ≤ lpNorm P 2 T1 + (lpNorm P 2 T2 + (lpNorm P 2 T3 + (lpNorm P 2 T4 + lpNorm P 2 T5))) :=
        tri1.trans (add_le_add_right (tri2.trans (add_le_add_right
          (tri3.trans (add_le_add_right tri4 _)) _)) _)
    _ ≤ (γ - lam) * γ ^ 2 *
          ((4 / 35) * constC2 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) +
        (γ - lam) * u *
          ((1 / 6) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) +
        (γ - lam) * ((1 / 6) * γ ^ 2 * sigmaVal γ u * h_n ^ 3) *
          (constCK d 2 * √(d : ℝ) * √h_n) +
        (γ - lam) * (γ * u) *
          ((1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2)) +
        u * (constC7Rep d γ u M M₂ h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := by
          linarith [hb1, hb2, hb3, hb4, hb5]
    _ = constC8LamRep d γ u M M₂ lam h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
        rw [constC8LamRep_def, hh92_eq, ← natCast_rpow_neg_half_mul_self d]
        linear_combination
          ((γ - lam) * ((1 / 6) * γ ^ 2 * sigmaVal γ u) * constCK d 2 *
            ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ))) * hh3_eq

/-- **Second-order local coordinate estimate (`thm:second_local_estimate_y`, repaired `y'_{n+1}`
and `constC8YRep`)**:
For stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `0 ≤ λ ≤ γ`, and step `n ≥ 0`,
`‖y'_{n+1}‖_{L_2} ≤ constC8YRep d γ u M M₂ h_n * d * h_n^{7/2}`. -/
theorem lpNorm_second_local_estimate_y {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ γ u lam : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ γ) {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    lpNorm P 2 (fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) ≤
      constC8YRep d γ u M M₂ h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
  intro hf1 h_n
  have hP := hW.isProbabilityMeasure
  have hη_le : etaVal γ lam ≤ γ := by rw [etaVal_def]; linarith
  have hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  have hx_m := memLp_uldX_of_memLp_init hW hf1 γ u hz₀ one_le_two (ht.nonneg (n + 1))
    ⟨ht.nonneg (n + 1), le_rfl⟩ hz₀_mem
  have hv_m := memLp_uldV_of_memLp_init hW hf1 γ u hz₀ one_le_two (ht.nonneg (n + 1))
    ⟨ht.nonneg (n + 1), le_rfl⟩ hz₀_mem
  have hp_m := memLp_primeApprox hW hf1 γ u ht hz₀ one_le_two hz₀_mem (n + 1)
  have hpx_m : MemLp (fun ω ↦ primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))
      (ENNReal.ofReal 2) P :=
    hp_m.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
        ((stronglyMeasurable_primeApprox hW hf1 γ u ht hz₀ (n + 1)).mono (ℱ.le _))
      ).aestronglyMeasurable
      (ae_of_all P fun _ ↦ norm_fst_le_vec2 _)
  have hpv_m : MemLp (fun ω ↦ primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))
      (ENNReal.ofReal 2) P :=
    hp_m.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable
        ((stronglyMeasurable_primeApprox hW hf1 γ u ht hz₀ (n + 1)).mono (ℱ.le _))
      ).aestronglyMeasurable
      (ae_of_all P fun _ ↦ norm_snd_le_vec2 _)
  let A : Ω → Euc d := fun ω ↦
    (lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
        primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) -
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)))
  let B : Ω → Euc d := fun ω ↦
    (etaVal γ lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
        primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) -
      (etaVal γ lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)))
  have hA_mem : MemLp A (ENNReal.ofReal 2) P :=
    ((hpx_m.const_smul lam).add hpv_m).sub ((hx_m.const_smul lam).add hv_m)
  have hB_mem : MemLp B (ENNReal.ofReal 2) P :=
    ((hpx_m.const_smul (etaVal γ lam)).add hpv_m).sub
      ((hx_m.const_smul (etaVal γ lam)).add hv_m)
  have hy_eq : (fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) =
      fun ω ↦ vec2 (A ω) (B ω) :=
    funext fun ω ↦ by
      apply vec2_ext <;>
      · simp [A, B, yPrimeErr_def, coordTransform_def, primeX_def, primeV_def, uldX_def, uldV_def,
          smul_sub]
        abel
  have htri := lpNorm_vec2_le_add one_le_two hA_mem hB_mem
  have hA_bd := lpNorm_second_local_estimate hW hγ hu hlam hf hf2 ht hz₀ hz₀_law n
  have hB_bd := lpNorm_second_local_estimate hW hγ hu hη_le hf hf2 ht hz₀ hz₀_law n
  dsimp only at hA_bd hB_bd
  have hA_neg : lpNorm P 2 A ≤
      constC8LamRep d γ u M M₂ lam h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
    rw [← lpNorm_neg P 2 A]
    have hneg : (fun ω ↦ -A ω) = fun ω ↦
        (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
          (lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
            primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) :=
      funext fun ω ↦ by simp [A]
    change lpNorm P 2 (fun ω ↦ -A ω) ≤ _
    rw [hneg]; exact hA_bd
  have hB_neg : lpNorm P 2 B ≤
      constC8LamRep d γ u M M₂ (etaVal γ lam) h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
    rw [← lpNorm_neg P 2 B]
    have hneg : (fun ω ↦ -B ω) = fun ω ↦
        (etaVal γ lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
          (etaVal γ lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
            primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) :=
      funext fun ω ↦ by simp [B]
    change lpNorm P 2 (fun ω ↦ -B ω) ≤ _
    rw [hneg]; exact hB_bd
  have hc8 := constC8LamRep_add_eta_le d (M₂ := M₂) (lam := lam) hγ.le hu.le hf.hM
    (ht.stepSize_pos n).le
  have hmul := mul_le_mul_of_nonneg_right hc8
    (mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg (ht.stepSize_pos n).le ((7 : ℝ) / 2)))
  rw [hy_eq]
  calc lpNorm P 2 (fun ω ↦ vec2 (A ω) (B ω))
      ≤ lpNorm P 2 A + lpNorm P 2 B := htri
    _ ≤ (constC8LamRep d γ u M M₂ lam h_n + constC8LamRep d γ u M M₂ (etaVal γ lam) h_n) *
          ((d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := by linarith
    _ ≤ constC8YRep d γ u M M₂ h_n * ((d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := hmul
    _ = constC8YRep d γ u M M₂ h_n * (d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by ring

/-- **Constant-step second-order global estimate (`thm:const_step_med_estimate`, repaired with
`alphaValRep` and `constC8YRep`)**:
Constant-step global `L_2` error estimate under `HasULDBounds m M f` and `HasLipschitzHessian M₂ f`:
for `h > 0` and `0 < alphaValRep γ u m M lam`,
`‖y_n‖_{L_2} ≤ e^{-n α^{rep} h} ‖y_0‖_{L_2} +`
`(1 - e^{-n α^{rep} h}) / (1 - e^{-α^{rep} h}) * constC8YRep d γ u M M₂ h * d * h^{7/2}`. -/
theorem lpNorm_yErr_constGrid_med_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ γ u lam h : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let α := alphaValRep γ u m M lam
    lpNorm P 2 (fun ω ↦
        yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) ≤
      Real.exp (-(n : ℝ) * α * h) *
        lpNorm P 2 (fun ω ↦ yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) 0) +
      ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
        constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((7 : ℝ) / 2) := by
  intro hf1 α
  have hP := hW.isProbabilityMeasure
  let t := constGrid h
  have ht : IsTimeGrid t := isTimeGrid_constGrid hh
  have hlam_le : lam ≤ γ := by linarith
  have hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  let B := constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((7 : ℝ) / 2)
  let a : ℕ → ℝ := fun k ↦
    lpNorm P 2 (fun ω ↦ yErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) k)
  have hstep : ∀ k : ℕ, a (k + 1) ≤ Real.exp (-α * h) * a k + B := fun k ↦ by
    have hy_eq : (fun ω ↦ yErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) (k + 1)) =
        fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (k + 1) +
          yTildeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) (k + 1) :=
      funext fun ω ↦ yErr_eq_yPrimeErr_add_yTildeErr hf1 γ u t lam
        (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) (k + 1)
    have hp_mem : MemLp (fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (k + 1))
        (ENNReal.ofReal 2) P :=
      memLp_yPrimeErr hW hf1 γ u ht lam hz₀ one_le_two hz₀_mem (k + 1)
    have ht_mem : MemLp
        (fun ω ↦ yTildeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) (k + 1))
        (ENNReal.ofReal 2) P :=
      memLp_yTildeErr hW hf1 γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem (k + 1)
    have htri := lpNorm_add_le one_le_two hp_mem ht_mem
    have hloc := lpNorm_second_local_estimate_y hW hγ hu hlam0 hlam_le hf hf2 ht hz₀ hz₀_law k
    have hcon := lpNorm_yTildeErr_succ_le hW hf hu.le hlam0 hlam ht hz₀ hzTilde₀ hz₀_mem
      hzTilde₀_mem k
    dsimp only at hloc
    rw [stepSize_constGrid] at hloc hcon
    dsimp [a, B]
    rw [hy_eq]
    linarith [htri, hloc, hcon]
  have hden : 0 < 1 - Real.exp (-α * h) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hsum_bd : ∀ k : ℕ,
      a k ≤ Real.exp (-(k : ℝ) * α * h) * a 0 +
        ((1 - Real.exp (-(k : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * B := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        have hexp0 : 0 ≤ Real.exp (-α * h) := (Real.exp_pos _).le
        have hstep_m := hstep m
        have hmul := mul_le_mul_of_nonneg_left ih hexp0
        have hexp_add : Real.exp (-α * h) * Real.exp (-(m : ℝ) * α * h) =
            Real.exp (-((m + 1 : ℕ) : ℝ) * α * h) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have h1 : Real.exp (-α * h) *
              ((1 - Real.exp (-(m : ℝ) * α * h)) / (1 - Real.exp (-α * h))) + 1 =
            (1 - Real.exp (-((m + 1 : ℕ) : ℝ) * α * h)) / (1 - Real.exp (-α * h)) := by
          rw [mul_div_assoc', div_add_one hden.ne']
          have hnum_eq : Real.exp (-α * h) * (1 - Real.exp (-(m : ℝ) * α * h)) +
                (1 - Real.exp (-α * h)) =
              1 - Real.exp (-((m + 1 : ℕ) : ℝ) * α * h) := by
            rw [← hexp_add]; ring
          rw [hnum_eq]
        have hcomb : Real.exp (-α * h) * (Real.exp (-(m : ℝ) * α * h) * a 0 +
              ((1 - Real.exp (-(m : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * B) + B =
            Real.exp (-((m + 1 : ℕ) : ℝ) * α * h) * a 0 +
              ((1 - Real.exp (-((m + 1 : ℕ) : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * B := by
          calc Real.exp (-α * h) * (Real.exp (-(m : ℝ) * α * h) * a 0 +
                ((1 - Real.exp (-(m : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * B) + B
              = (Real.exp (-α * h) * Real.exp (-(m : ℝ) * α * h)) * a 0 +
                  (Real.exp (-α * h) * ((1 - Real.exp (-(m : ℝ) * α * h)) /
                    (1 - Real.exp (-α * h))) + 1) * B := by ring
            _ = Real.exp (-((m + 1 : ℕ) : ℝ) * α * h) * a 0 +
                  ((1 - Real.exp (-((m + 1 : ℕ) : ℝ) * α * h)) /
                    (1 - Real.exp (-α * h))) * B := by rw [hexp_add, h1]
        linarith
  simpa only [a, B, mul_assoc] using hsum_bd n

/-- **Lipschitz-Hessian convergence order (`cor:hessian_order`, repaired with `alphaValRep` and
`constC8YRep`)**:
Global `O(d h^{5/2})` `L_2` error estimate under `HasULDBounds m M f`, `HasLipschitzHessian M₂ f`,
stationary ULD initialization, and matched initial velocities (`\widetilde{v}_0 = v_0`). -/
theorem lpNorm_yErr_constGrid_med_order_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ γ u lam h : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let α := alphaValRep γ u m M lam
    lpNorm P 2 (fun ω ↦
        yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) ≤
      √(lam ^ 2 + (γ - lam) ^ 2) * Real.exp (-(n : ℝ) * α * h) *
        lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
      (1 / α + h) * constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((5 : ℝ) / 2) := by
  intro hf1 α
  have hmain := lpNorm_yErr_constGrid_med_le hW hγ hu hlam0 hlam hh hα hf hf2 hz₀ hzTilde₀
    hz₀_law hzTilde₀_mem n
  dsimp only at hmain
  have hy0 := lpNorm_yErr_zero_of_vel_eq hf1 γ u lam (constGrid h) (P := P)
    (by simp [constGrid_def]) (fun r ω ↦ W r ω) hvel
  have hgeom := one_sub_exp_div_one_sub_exp_le hα hh n
  have hc8_nn : 0 ≤ constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((5 : ℝ) / 2) :=
    mul_nonneg (mul_nonneg (constC8YRep_nonneg d hγ.le hu.le hf.hM hf2.hM₂ hh.le)
      (Nat.cast_nonneg d)) (Real.rpow_nonneg hh.le _)
  have hh72 : h ^ ((7 : ℝ) / 2) = h * h ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hh.le (by norm_num)]
    congr 1; norm_num
  have htail : ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
        constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((7 : ℝ) / 2) ≤
      (1 / α + h) * constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((5 : ℝ) / 2) := by
    calc ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
            constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((7 : ℝ) / 2)
        = (((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * h) *
            (constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((5 : ℝ) / 2)) := by
          rw [hh72]; ring
      _ ≤ (1 / α + h) * (constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((5 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hgeom hc8_nn
      _ = (1 / α + h) * constC8YRep d γ u M M₂ h * (d : ℝ) * h ^ ((5 : ℝ) / 2) := by ring
  rw [hy0, ← mul_assoc] at hmain
  have h0_eq : Real.exp (-(n : ℝ) * α * h) * √(lam ^ 2 + (γ - lam) ^ 2) =
      √(lam ^ 2 + (γ - lam) ^ 2) * Real.exp (-(n : ℝ) * α * h) := mul_comm _ _
  rw [h0_eq] at hmain
  linarith [hmain, htail]

end HessianGlobalEstimates

end Papers.arxiv_2101_03446
