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

public import Papers.arxiv_2101_03446.ThirdOrderLocal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Third-Order Local Mean and Global Convergence Estimates (Appendix D.2, Part 2)

Formalizes the third-order local mean and global convergence estimates (`.tex` lines 2175–2312)
of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* `constC10LamRep`, `constC10Rep`, `constC11FullRep`: repaired third-order error constants
  incorporating `constC9Rep`, `constC8YRep`, `constC1Rep`, and `alphaValRep`.
* **Third-order local linear-combination mean estimate (`thm:third_local_estimate`)**:
  `lpNorm_condExp_third_local_estimate`.
* **Third-order local coordinate mean estimate (`thm:third_local_estimate_y`)**:
  `lpNorm_condExp_third_local_estimate_y`.
* **Constant-step third-order global estimate (`thm:const_step_high_estimate`)**:
  `lpNorm_yErr_constGrid_high_sq_le`.
* **Lipschitz-third-derivative convergence order (`cor:third_order`)**:
  `lpNorm_yErr_constGrid_high_order_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section ThirdOrderGlobalConstants

/-- `(d : ℝ) ^ (-(1 / 2)) * (d : ℝ) ^ (3 / 2) = (d : ℝ)` for all `d : ℕ` (including `d = 0`). -/
lemma natCast_rpow_neg_half_mul_three_halves (d : ℕ) :
    (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [← Real.rpow_add hd_pos]
    norm_num

/-- `(d : ℝ)⁻¹ * (d : ℝ) ^ (3 / 2) = √(d : ℝ)` for all `d : ℕ` (including `d = 0`). -/
lemma natCast_inv_mul_rpow_three_halves (d : ℕ) :
    (d : ℝ)⁻¹ * (d : ℝ) ^ ((3 : ℝ) / 2) = √(d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hinv : (d : ℝ)⁻¹ = (d : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (d : ℝ)).symm
    rw [hinv, ← Real.rpow_add hd_pos, Real.sqrt_eq_rpow]
    congr 1; norm_num

/-- `(d : ℝ)⁻¹ * (d : ℝ) ^ 3 = (d : ℝ) ^ 2` for all `d : ℕ` (including `d = 0`). -/
lemma natCast_inv_mul_cube (d : ℕ) :
    (d : ℝ)⁻¹ * (d : ℝ) ^ 3 = (d : ℝ) ^ 2 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    field_simp [hd_ne]

/-- Repaired constant `C_{10}^{rep}(λ)` for `thm:third_local_estimate` (`L2182–2183`), using
`constC9Rep`. -/
noncomputable def constC10LamRep (d : ℕ) (γ u M M₂ M₃ lam h : ℝ) : ℝ :=
  let c8 := constC8Third d γ u M M₃ h
  let c9 := constC9Rep d γ u M M₂ h
  (1 / 4) * u * c8 + (1 / 3) * u * c9 * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
    (1 / 24) * γ * u * M * (γ - lam) * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h +
    u * (γ - lam) * ((1 / 20) * c8 + (1 / 12) * c9 * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h +
    (1 / 60) * γ ^ 2 * (γ - lam) * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2)

/-- Repaired constant `C_{10}^{rep}` for `thm:third_local_estimate_y` (`L2217–2218`), using
`constC9Rep`. -/
noncomputable def constC10Rep (d : ℕ) (γ u M M₂ M₃ h : ℝ) : ℝ :=
  let c8 := constC8Third d γ u M M₃ h
  let c9 := constC9Rep d γ u M M₂ h
  (1 / 2) * u * c8 + (2 / 3) * u * c9 * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
    (1 / 24) * γ ^ 2 * u * M * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h +
    u * γ * ((1 / 20) * c8 + (1 / 12) * c9 * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h +
    (1 / 60) * γ ^ 3 * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2)

/-- Fully repaired global constant `C_{11}^{full, rep}` for `thm:const_step_high_estimate`
(`L2237, L2277`), using `alphaValRep`, `constC8YRep`, `constC10Rep`, and `constC1Rep` (including
the `(C_8^{rep})^2` factor omitted in `L2237` from `L2277`). -/
noncomputable def constC11FullRep (d : ℕ) (γ u m M M₂ M₃ lam h : ℝ) : ℝ :=
  let α := alphaValRep γ u m M lam
  let c8 := constC8YRep d γ u M M₂ h
  let c10 := constC10Rep d γ u M M₂ M₃ h
  let c1 := constC1Rep γ u M lam h
  (2 / α) * c10 ^ 2 + c8 ^ 2 * (d : ℝ)⁻¹ +
    (2 / α) * Real.exp (2 * α * h) * c1 ^ 2 * c8 ^ 2 * h * (d : ℝ)⁻¹

lemma constC10LamRep_def (d : ℕ) (γ u M M₂ M₃ lam h : ℝ) :
    constC10LamRep d γ u M M₂ M₃ lam h =
      (1 / 4) * u * constC8Third d γ u M M₃ h +
        (1 / 3) * u * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * γ * u * M * (γ - lam) * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h +
        u * (γ - lam) * ((1 / 20) * constC8Third d γ u M M₃ h +
          (1 / 12) * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h +
        (1 / 60) * γ ^ 2 * (γ - lam) * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2) := rfl

lemma constC10Rep_def (d : ℕ) (γ u M M₂ M₃ h : ℝ) :
    constC10Rep d γ u M M₂ M₃ h =
      (1 / 2) * u * constC8Third d γ u M M₃ h +
        (2 / 3) * u * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * γ ^ 2 * u * M * constC3 d 2 γ u M h * (d : ℝ)⁻¹ * √h +
        u * γ * ((1 / 20) * constC8Third d γ u M M₃ h +
          (1 / 12) * constC9Rep d γ u M M₂ h * (d : ℝ) ^ (-(1 / 2 : ℝ))) * h +
        (1 / 60) * γ ^ 3 * constC5 d 2 γ u M h * (d : ℝ)⁻¹ * h ^ ((3 : ℝ) / 2) := rfl

lemma constC11FullRep_def (d : ℕ) (γ u m M M₂ M₃ lam h : ℝ) :
    constC11FullRep d γ u m M M₂ M₃ lam h =
      (2 / alphaValRep γ u m M lam) * constC10Rep d γ u M M₂ M₃ h ^ 2 +
        constC8YRep d γ u M M₂ h ^ 2 * (d : ℝ)⁻¹ +
        (2 / alphaValRep γ u m M lam) * Real.exp (2 * alphaValRep γ u m M lam * h) *
          constC1Rep γ u M lam h ^ 2 * constC8YRep d γ u M M₂ h ^ 2 * h * (d : ℝ)⁻¹ := rfl

lemma constC10LamRep_add_eta_eq (d : ℕ) (γ u M M₂ M₃ lam h : ℝ) :
    constC10LamRep d γ u M M₂ M₃ lam h + constC10LamRep d γ u M M₂ M₃ (etaVal γ lam) h =
      constC10Rep d γ u M M₂ M₃ h := by
  dsimp [constC10LamRep, constC10Rep, etaVal_def]
  ring

lemma constC10Rep_nonneg (d : ℕ) {γ u M M₂ M₃ h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hh : 0 ≤ h) :
    0 ≤ constC10Rep d γ u M M₂ M₃ h := by
  unfold constC10Rep
  have hc8 := constC8Third_nonneg d hγ hu hM hM₃ hh
  have hc9 := constC9Rep_nonneg d hγ hu hM hM₂ hh
  have hc3 := constC3_nonneg d 2 hγ hu hM hh
  have hc5 := constC5_nonneg d 2 hγ hu hM hh
  have hd : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  positivity

lemma constC11FullRep_nonneg (d : ℕ) {γ u m M M₂ M₃ lam h : ℝ}
    (hα : 0 < alphaValRep γ u m M lam) (hh : 0 ≤ h) :
    0 ≤ constC11FullRep d γ u m M M₂ M₃ lam h := by
  unfold constC11FullRep
  positivity

private lemma integral_sub_const_four (a b : ℝ) :
    (∫ s in a..b, (s - a) ^ 4) = (1 / 5) * (b - a) ^ 5 := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun z ↦ (1 / 5 : ℝ) * (z - a) ^ 5) ((x - a) ^ 4) x :=
    fun x _ ↦ by
      have hs1 : HasDerivAt (fun z : ℝ ↦ z - a) 1 x := (hasDerivAt_id x).sub_const a
      exact ((hs1.fun_pow 5).const_mul (1 / 5 : ℝ)).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 4).intervalIntegrable a b)]
  simp

end ThirdOrderGlobalConstants

section ThirdOrderLocalAndGlobalTheorems

/-- **Third-order local linear-combination mean estimate (`thm:third_local_estimate`, repaired
with `constC10LamRep`)**:
For stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `λ ≤ γ`, and step `n ≥ 0`,
`‖𝔼_n[(λ x_{t_{n+1}} + v_{t_{n+1}}) - (λ x'_{n+1} + v'_{n+1})]‖_{L_2} ≤`
`constC10LamRep d γ u M M₂ M₃ lam h_n * d^{3/2} * h_n^4`. -/
theorem lpNorm_condExp_third_local_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ M₃ γ u lam : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hlam : lam ≤ γ) {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    (hf2 : HasLipschitzHessian M₂ f) (hf3 : HasLipschitzThirdDeriv M₃ f)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    lpNorm P 2 (P[fun ω ↦
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
        (lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
          primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) | ℱ (t n).toNNReal]) ≤
      constC10LamRep d γ u M M₂ M₃ lam h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * h_n ^ 4 := by
  intro hf1 h_n
  have hP := hW.isProbabilityMeasure
  let a := t n
  let b := t (n + 1)
  let tn : ℝ≥0 := (t n).toNNReal
  have hmn : ℱ tn ≤ mΩ := ℱ.le tn
  have hab : a ≤ b := ht.le_succ n
  have hba : b - a = h_n := by dsimp [a, b, h_n]; rw [stepSize_def]
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  have hM : 0 ≤ M := hf.hM
  have hη_nn : 0 ≤ γ - lam := sub_nonneg.mpr hlam
  have hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf1 γ u ht hz₀ one_le_two hz₀_mem n
  obtain ⟨hIv3_mem, hIg2_mem, hIg3_mem, _, _, _, hIg3_bd⟩ :=
    step_iterated_l2_bounds hW hγ.le hu.le hf1 ht hz₀ hz₀_mem n
  obtain ⟨hc5_v2, _⟩ := lpNorm_condExp_inside_estimate hW hf1 hγ.le hu.le ht hz₀
    (Or.inl rfl) hz₀_mem n
  obtain ⟨_, _, hHK_ce0, _⟩ := condExp_brownian_increments_zero hW ht n
  obtain ⟨hzv_unc, hzx_unc⟩ := stronglyMeasurable_uncurry_uld_sub_arc hW hf1 γ u ht hz₀ n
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
  have hzv_bd : ∀ s ∈ Icc a b, ∀ ω, ‖zv s ω‖ ≤ 2 * B ω := fun s hs ω ↦ by
    have ⟨h1, h2⟩ := hB_bd s hs ω
    dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_snd_le_vec2 _) (norm_snd_le_vec2 _)).trans (by linarith))
  have hzg_bd : ∀ s ∈ Icc a b, ∀ ω, ‖zg s ω‖ ≤ 2 * M * B ω := fun s hs ω ↦ by
    have ⟨h1, h2⟩ := hB_bd s hs ω
    dsimp [zg]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
    have hdx : ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
        arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s‖ ≤ 2 * B ω :=
      (norm_sub_le _ _).trans
        ((add_le_add (norm_fst_le_vec2 _) (norm_fst_le_vec2 _)).trans (by linarith))
    exact (hf1.norm_gradient_sub_le _ _).trans
      ((mul_le_mul_of_nonneg_left hdx hM).trans_eq (by ring))
  have hzg_rev_bd : ∀ s ∈ Icc a b, ∀ ω, ‖zg_rev s ω‖ ≤ 2 * M * B ω := fun s hs ω ↦ by
    dsimp [zg_rev]; rw [norm_neg]; exact hzg_bd s hs ω
  have hzv_cont : ∀ ω, ContinuousOn (fun s ↦ zv s ω) (Icc a b) := fun ω ↦
    (((continuous_uldV hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).continuousOn
  have hzg_cont : ∀ ω, ContinuousOn (fun s ↦ zg s ω) (Icc a b) := fun ω ↦
    ((hf1.lipschitzWith_gradient.continuous.comp
      ((continuous_uldX hf1 γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id))).sub
      (hf1.lipschitzWith_gradient.continuous.comp
        (continuous_arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n))).continuousOn
  have hzg_rev_cont : ∀ ω, ContinuousOn (fun s ↦ zg_rev s ω) (Icc a b) := fun ω ↦
    (hzg_cont ω).neg
  have hzv_mem : ∀ s ∈ Icc a b, MemLp (zv s) (ENNReal.ofReal 2) P := fun s hs ↦
    (hB_mem.const_mul 2).mono'
      (hzv_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzv_bd s hs ω)
  have hzg_mem : ∀ s ∈ Icc a b, MemLp (zg s) (ENNReal.ofReal 2) P := fun s hs ↦
    (hB_mem.const_mul (2 * M)).mono'
      (hzg_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hzg_bd s hs ω)
  have hzg_rev_mem : ∀ s ∈ Icc a b, MemLp (zg_rev s) (ENNReal.ofReal 2) P := fun s hs ↦
    (hzg_mem s hs).neg
  let Iv3 : Ω → Euc d := fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, zv r₃ ω
  let Ig2 : Ω → Euc d := fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, zg r₂ ω
  let Ig3 : Ω → Euc d := fun ω ↦ ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, zg r₃ ω
  let Igr1 : Ω → Euc d := fun ω ↦ ∫ r in a..b, zg_rev r ω
  let HK : Ω → Euc d := fun ω ↦
    brownianH (fun τ ↦ W τ ω) a b + (6 : ℝ) • brownianK (fun τ ↦ W τ ω) a b
  have hHK_law := hasLaw_H_add_six_K hW.toIsStandardBrownianVec (ht.nonneg n) (ht.strictMono n)
  have hHK_mem : MemLp HK (ENNReal.ofReal 2) P :=
    hHK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal 2) (by simp)
  obtain ⟨hIgr1_mem, _⟩ := memLp_and_lpNorm_intervalIntegral_le hab ⟨hab, le_rfl⟩ one_le_two
    hzg_rev_unc hzg_rev_cont hzg_rev_mem (hB_mem.const_mul (2 * M)) hzg_rev_bd
  -- 1. Conditional expectation bound on Iv3
  have hIv3_ce_bd : lpNorm P 2 (P[Iv3 | ℱ tn]) ≤
      (1 / 60) * constC5 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((11 : ℝ) / 2) := by
    let kv : ℝ → Ω → Euc d := fun s ω ↦ ((1 / 2 : ℝ) * (b - s) ^ 2) • zv s ω
    have hkv_unc : StronglyMeasurable (Function.uncurry kv) :=
      (((((continuous_const.sub continuous_id).pow 2).const_mul (1 / 2 : ℝ)).stronglyMeasurable
        ).comp_measurable measurable_fst).smul hzv_unc
    have hkv_cont : ∀ ω, ContinuousOn (fun s ↦ kv s ω) (Icc a b) := fun ω ↦
      (((continuousOn_const.sub continuousOn_id).pow 2).const_mul (1 / 2 : ℝ)).smul (hzv_cont ω)
    have hkv_mem : ∀ s ∈ Icc a b, MemLp (kv s) (ENNReal.ofReal 2) P := fun s hs ↦
      (hzv_mem s hs).const_smul ((1 / 2 : ℝ) * (b - s) ^ 2)
    have hkv_bd : ∀ s ∈ Icc a b, ∀ ω, ‖kv s ω‖ ≤ ((1 / 2 : ℝ) * (b - a) ^ 2) * (2 * B ω) :=
      fun s hs ω ↦ by
        dsimp [kv]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hsq : (b - s) ^ 2 ≤ (b - a) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_sub_left hs.1 b) 2
        exact mul_le_mul (by linarith) (hzv_bd s hs ω) (norm_nonneg _) (by positivity)
    have hid_ω : Iv3 = fun ω ↦ ∫ s in a..b, kv s ω :=
      funext fun ω ↦ iterated3_eq_weighted_integral hab (hzv_cont ω)
    rw [hid_ω]
    let c5d := constC5 d 2 γ u M h_n * √(d : ℝ) * √h_n
    let ψv : ℝ → ℝ := fun s ↦ ((1 / 2 : ℝ) * (b - s) ^ 2) * (c5d * (s - a) ^ 2)
    have hψv_cont : ContinuousOn ψv (Icc a b) :=
      (((continuousOn_const.sub continuousOn_id).pow 2).const_mul _).mul
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
    have hle := lpNorm_condExp_intervalIntegral_le hmn hab ⟨hab, le_rfl⟩ one_le_two
      hkv_unc hkv_cont hkv_mem ((hB_mem.const_mul 2).const_mul _) hkv_bd hψv_cont
      fun s hs ↦ by
        have hsm := condExp_smul ((1 / 2 : ℝ) * (b - s) ^ 2) (zv s) (ℱ tn) (μ := P)
        change lpNorm P 2 (P[((1 / 2 : ℝ) * (b - s) ^ 2) • zv s | ℱ tn]) ≤ ψv s
        rw [lpNorm_congr_ae 2 hsm]
        change lpNorm P 2 (fun ω ↦ ((1 / 2 : ℝ) * (b - s) ^ 2) • P[zv s | ℱ tn] ω) ≤ ψv s
        rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by positivity)]
        have hzv_eq : zv s = fun ω ↦
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s - arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s := by
          funext ω; dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
        rw [hzv_eq]
        exact mul_le_mul_of_nonneg_left (hc5_v2 s hs) (by positivity)
    have hpoly : (fun s ↦ ψv s) = fun s ↦ ((1 / 2) * c5d) *
        (h_n ^ 2 * (s - a) ^ 2 - 2 * h_n * (s - a) ^ 3 + (s - a) ^ 4) := by
      funext s; dsimp [ψv]; rw [← hba]; ring
    have hi2 : IntervalIntegrable (fun s ↦ h_n ^ 2 * (s - a) ^ 2) volume a b :=
      (((continuous_id.sub continuous_const).pow 2).const_mul _).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun s ↦ 2 * h_n * (s - a) ^ 3) volume a b :=
      (((continuous_id.sub continuous_const).pow 3).const_mul _).intervalIntegrable a b
    have hi4 : IntervalIntegrable (fun s ↦ (s - a) ^ 4) volume a b :=
      ((continuous_id.sub continuous_const).pow 4).intervalIntegrable a b
    have hint_eq : ∫ s in a..b, ψv s = (1 / 60) * c5d * h_n ^ 5 := by
      rw [hpoly, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hi2.sub hi3) hi4,
        intervalIntegral.integral_sub hi2 hi3,
        intervalIntegral.integral_const_mul, integral_sub_const_two,
        intervalIntegral.integral_const_mul, integral_sub_const_three,
        integral_sub_const_four, hba]
      ring
    have hh112 : √h_n * h_n ^ 5 = h_n ^ ((11 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 5,
        ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
      congr 1; norm_num
    calc lpNorm P 2 (P[fun ω ↦ ∫ s in a..b, kv s ω | ℱ tn])
        ≤ (1 / 60) * c5d * h_n ^ 5 := hle.trans_eq hint_eq
      _ = (1 / 60) * constC5 d 2 γ u M h_n * √(d : ℝ) * (√h_n * h_n ^ 5) := by dsimp [c5d]; ring
      _ = (1 / 60) * constC5 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((11 : ℝ) / 2) := by rw [hh112]
  -- 2. Pointwise-in-time conditional gradient bound on zg_rev and zg
  let c8 := constC8Third d γ u M M₃ h_n
  let c9 := constC9Rep d γ u M M₂ h_n
  let ψg : ℝ → ℝ := fun s ↦
    c8 * (d : ℝ) ^ ((3 : ℝ) / 2) * (s - a) ^ 3 + c9 * (d : ℝ) * h_n * (s - a) ^ 2
  have hψg_cont : ContinuousOn ψg (Icc a b) :=
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 3)).add
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have hzg_rev_ce : ∀ s ∈ Icc a b, lpNorm P 2 (P[zg_rev s | ℱ tn]) ≤ ψg s := fun s hs ↦ by
    have hpt : zg_rev s = fun ω ↦
        gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s) := by
      funext ω; dsimp [zg_rev, zg]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]; abel
    rw [hpt]
    exact lpNorm_condExp_grad_arcX_sub_uldX_le hW hγ hu hf hf2 hf3 ht hz₀ hz₀_law n hs
  -- 3. Conditional expectation bound on Igr1
  have hIgr1_ce_bd : lpNorm P 2 (P[Igr1 | ℱ tn]) ≤
      ((1 / 4) * c8 * (d : ℝ) ^ ((3 : ℝ) / 2) + (1 / 3) * c9 * (d : ℝ)) * h_n ^ 4 := by
    have hle := lpNorm_condExp_intervalIntegral_le hmn hab ⟨hab, le_rfl⟩ one_le_two
      hzg_rev_unc hzg_rev_cont hzg_rev_mem (hB_mem.const_mul (2 * M)) hzg_rev_bd hψg_cont
      hzg_rev_ce
    have hi3 : IntervalIntegrable
        (fun s ↦ (c8 * (d : ℝ) ^ ((3 : ℝ) / 2)) * (s - a) ^ 3) volume a b :=
      (((continuous_id.sub continuous_const).pow 3).const_mul _).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun s ↦ (c9 * (d : ℝ) * h_n) * (s - a) ^ 2) volume a b :=
      (((continuous_id.sub continuous_const).pow 2).const_mul _).intervalIntegrable a b
    have hint_eq : ∫ s in a..b, ψg s =
        ((1 / 4) * c8 * (d : ℝ) ^ ((3 : ℝ) / 2) + (1 / 3) * c9 * (d : ℝ)) * h_n ^ 4 := by
      dsimp [ψg]
      rw [intervalIntegral.integral_add hi3 hi2,
        intervalIntegral.integral_const_mul, integral_sub_const_three,
        intervalIntegral.integral_const_mul, integral_sub_const_two, hba]
      ring
    exact hle.trans_eq hint_eq
  -- 4. Conditional expectation bound on Ig2
  have hIg2_ce_bd : lpNorm P 2 (P[Ig2 | ℱ tn]) ≤
      ((1 / 20) * c8 * (d : ℝ) ^ ((3 : ℝ) / 2) + (1 / 12) * c9 * (d : ℝ)) * h_n ^ 5 := by
    let kg : ℝ → Ω → Euc d := fun s ω ↦ (b - s) • zg s ω
    have hkg_unc : StronglyMeasurable (Function.uncurry kg) :=
      (((continuous_const.sub continuous_id).stronglyMeasurable).comp_measurable
        measurable_fst).smul hzg_unc
    have hkg_cont : ∀ ω, ContinuousOn (fun s ↦ kg s ω) (Icc a b) := fun ω ↦
      (continuousOn_const.sub continuousOn_id).smul (hzg_cont ω)
    have hkg_mem : ∀ s ∈ Icc a b, MemLp (kg s) (ENNReal.ofReal 2) P := fun s hs ↦
      (hzg_mem s hs).const_smul (b - s)
    have hkg_bd : ∀ s ∈ Icc a b, ∀ ω, ‖kg s ω‖ ≤ (b - a) * (2 * M * B ω) := fun s hs ω ↦ by
      dsimp [kg]; rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul (sub_le_sub_left hs.1 b) (hzg_bd s hs ω) (norm_nonneg _)
        (sub_nonneg.mpr hab)
    have hid_ω : Ig2 = fun ω ↦ ∫ s in a..b, kg s ω :=
      funext fun ω ↦ iterated2_eq_weighted_integral hab (hzg_cont ω)
    rw [hid_ω]
    let ψkg : ℝ → ℝ := fun s ↦ (b - s) * ψg s
    have hψkg_cont : ContinuousOn ψkg (Icc a b) :=
      (continuousOn_const.sub continuousOn_id).mul hψg_cont
    have hle := lpNorm_condExp_intervalIntegral_le hmn hab ⟨hab, le_rfl⟩ one_le_two
      hkg_unc hkg_cont hkg_mem ((hB_mem.const_mul (2 * M)).const_mul _) hkg_bd hψkg_cont
      fun s hs ↦ by
        have hsm := condExp_smul (b - s) (zg s) (ℱ tn) (μ := P)
        change lpNorm P 2 (P[(b - s) • zg s | ℱ tn]) ≤ ψkg s
        rw [lpNorm_congr_ae 2 hsm]
        change lpNorm P 2 (fun ω ↦ (b - s) • P[zg s | ℱ tn] ω) ≤ ψkg s
        rw [lpNorm_smul P (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sub_nonneg.mpr hs.2)]
        have hneg_zg : lpNorm P 2 (P[zg s | ℱ tn]) = lpNorm P 2 (P[zg_rev s | ℱ tn]) := by
          have heq_n : zg_rev s = -zg s := rfl
          rw [heq_n, lpNorm_condExp_neg]
        rw [hneg_zg]
        exact mul_le_mul_of_nonneg_left (hzg_rev_ce s hs) (sub_nonneg.mpr hs.2)
    have hpoly : (fun s ↦ ψkg s) = fun s ↦
        (c8 * (d : ℝ) ^ ((3 : ℝ) / 2) * h_n) * (s - a) ^ 3 -
        (c8 * (d : ℝ) ^ ((3 : ℝ) / 2)) * (s - a) ^ 4 +
        ((c9 * (d : ℝ) * h_n ^ 2) * (s - a) ^ 2 - (c9 * (d : ℝ) * h_n) * (s - a) ^ 3) := by
      funext s; dsimp [ψkg, ψg]; rw [← hba]; ring
    have ha3 : IntervalIntegrable
        (fun s ↦ (c8 * (d : ℝ) ^ ((3 : ℝ) / 2) * h_n) * (s - a) ^ 3) volume a b :=
      (((continuous_id.sub continuous_const).pow 3).const_mul _).intervalIntegrable a b
    have ha4 : IntervalIntegrable
        (fun s ↦ (c8 * (d : ℝ) ^ ((3 : ℝ) / 2)) * (s - a) ^ 4) volume a b :=
      (((continuous_id.sub continuous_const).pow 4).const_mul _).intervalIntegrable a b
    have hb2 : IntervalIntegrable (fun s ↦ (c9 * (d : ℝ) * h_n ^ 2) * (s - a) ^ 2) volume a b :=
      (((continuous_id.sub continuous_const).pow 2).const_mul _).intervalIntegrable a b
    have hb3 : IntervalIntegrable (fun s ↦ (c9 * (d : ℝ) * h_n) * (s - a) ^ 3) volume a b :=
      (((continuous_id.sub continuous_const).pow 3).const_mul _).intervalIntegrable a b
    have hint_eq : ∫ s in a..b, ψkg s =
        ((1 / 20) * c8 * (d : ℝ) ^ ((3 : ℝ) / 2) + (1 / 12) * c9 * (d : ℝ)) * h_n ^ 5 := by
      rw [hpoly, intervalIntegral.integral_add (ha3.sub ha4) (hb2.sub hb3),
        intervalIntegral.integral_sub ha3 ha4, intervalIntegral.integral_sub hb2 hb3,
        intervalIntegral.integral_const_mul, integral_sub_const_three,
        intervalIntegral.integral_const_mul, integral_sub_const_four,
        intervalIntegral.integral_const_mul, integral_sub_const_two,
        intervalIntegral.integral_const_mul, integral_sub_const_three, hba]
      ring
    exact hle.trans_eq hint_eq
  -- 5. Conditional expectation bound on Ig3
  have hIg3_ce_bd : lpNorm P 2 (P[Ig3 | ℱ tn]) ≤
      (1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2) :=
    (lpNorm_condExp_le hmn one_le_two hIg3_mem).trans hIg3_bd
  -- 6. Assemble key_expansion under P[· | ℱ tn]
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
    have hiv3_eq : (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂,
        (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r₃ -
          arcV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₃)) = Iv3 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
      rw [uIcc_of_le hr₂.1] at hr₃
      dsimp [Iv3, zv]; rw [max_eq_right ((ht.nonneg n).trans hr₃.1)]
    have hig2_eq : (∫ r₁ in a..b, ∫ r₂ in a..r₁,
        (gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r₂) -
          gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₂))) = Ig2 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      dsimp [Ig2, zg]; rw [max_eq_right ((ht.nonneg n).trans hr₂.1)]
    have hig3_eq : (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂,
        (gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r₃) -
          gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₃))) = Ig3 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
      rw [uIcc_of_le hr₂.1] at hr₃
      dsimp [Ig3, zg]; rw [max_eq_right ((ht.nonneg n).trans hr₃.1)]
    have higr1_eq : (∫ r in a..b,
        (gradient f (arcX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r))) = Igr1 ω := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hab] at hr
      dsimp [Igr1, zg_rev, zg]; rw [max_eq_right ((ht.nonneg n).trans hr.1)]; abel
    dsimp only [a, b] at hiv3_eq hig2_eq hig3_eq higr1_eq
    rw [hke, hiv3_eq, hig2_eq, hig3_eq, higr1_eq]
    dsimp only [HK, a, b, h_n]
    module
  rw [heq_main]
  let k1 := -((γ - lam) * γ ^ 2)
  let k2 := (γ - lam) * u
  let k3 := (γ - lam) * ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * h_n ^ 3)
  let k4 := -((γ - lam) * (γ * u))
  have hsum_tri := lpNorm_condExp_smul5_zero3_le (m := ℱ tn) k1 k2 k3 k4 u
    hIv3_mem hIg2_mem hHK_mem hIg3_mem hIgr1_mem hHK_ce0
  have hb1 : |k1| * lpNorm P 2 (P[Iv3 | ℱ tn]) ≤
      ((γ - lam) * γ ^ 2) *
        ((1 / 60) * constC5 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((11 : ℝ) / 2)) := by
    have hk1 : |k1| = (γ - lam) * γ ^ 2 := by
      dsimp [k1]; rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [hk1]
    exact mul_le_mul_of_nonneg_left hIv3_ce_bd (mul_nonneg hη_nn (sq_nonneg γ))
  have hb2 : |k2| * lpNorm P 2 (P[Ig2 | ℱ tn]) ≤
      ((γ - lam) * u) *
        (((1 / 20) * c8 * (d : ℝ) ^ ((3 : ℝ) / 2) + (1 / 12) * c9 * (d : ℝ)) * h_n ^ 5) := by
    rw [abs_of_nonneg (mul_nonneg hη_nn hu.le)]
    exact mul_le_mul_of_nonneg_left hIg2_ce_bd (mul_nonneg hη_nn hu.le)
  have hb4 : |k4| * lpNorm P 2 (P[Ig3 | ℱ tn]) ≤
      ((γ - lam) * (γ * u)) *
        ((1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2)) := by
    have hk4 : |k4| = (γ - lam) * (γ * u) := by
      dsimp [k4]; rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [hk4]
    exact mul_le_mul_of_nonneg_left hIg3_ce_bd (mul_nonneg hη_nn (mul_nonneg hγ.le hu.le))
  have hb5 : |u| * lpNorm P 2 (P[Igr1 | ℱ tn]) ≤
      u * (((1 / 4) * c8 * (d : ℝ) ^ ((3 : ℝ) / 2) + (1 / 3) * c9 * (d : ℝ)) * h_n ^ 4) := by
    rw [abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left hIgr1_ce_bd hu.le
  have hh92 : h_n ^ ((9 : ℝ) / 2) = √h_n * h_n ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 4,
      ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hh112 : h_n ^ ((11 : ℝ) / 2) = h_n ^ ((3 : ℝ) / 2) * h_n ^ 4 := by
    rw [← Real.rpow_natCast h_n 4,
      ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
    congr 1; norm_num
  calc lpNorm P 2 _
      ≤ |k1| * lpNorm P 2 (P[Iv3 | ℱ tn]) + (|k2| * lpNorm P 2 (P[Ig2 | ℱ tn]) +
          (|k4| * lpNorm P 2 (P[Ig3 | ℱ tn]) + |u| * lpNorm P 2 (P[Igr1 | ℱ tn]))) := hsum_tri
    _ ≤ ((γ - lam) * γ ^ 2) *
          ((1 / 60) * constC5 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((11 : ℝ) / 2)) +
        (((γ - lam) * u) *
          (((1 / 20) * c8 * (d : ℝ) ^ ((3 : ℝ) / 2) + (1 / 12) * c9 * (d : ℝ)) * h_n ^ 5) +
        (((γ - lam) * (γ * u)) *
          ((1 / 24) * M * constC3 d 2 γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2)) +
        u * (((1 / 4) * c8 * (d : ℝ) ^ ((3 : ℝ) / 2) + (1 / 3) * c9 * (d : ℝ)) * h_n ^ 4))) := by
          linarith [hb1, hb2, hb4, hb5]
    _ = constC10LamRep d γ u M M₂ M₃ lam h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * h_n ^ 4 := by
        rw [hh92, hh112, ← natCast_inv_mul_rpow_three_halves d]
        conv_lhs =>
          rw [show (1 / 12 : ℝ) * c9 * (d : ℝ) =
            (1 / 12) * c9 * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ ((3 : ℝ) / 2)) by
              rw [natCast_rpow_neg_half_mul_three_halves]]
          rw [show (1 / 3 : ℝ) * c9 * (d : ℝ) =
            (1 / 3) * c9 * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ ((3 : ℝ) / 2)) by
              rw [natCast_rpow_neg_half_mul_three_halves]]
        dsimp [constC10LamRep, c8, c9]
        ring

/-- **Third-order local coordinate mean estimate (`thm:third_local_estimate_y`, repaired with
`constC10Rep`)**:
For stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `0 ≤ λ ≤ γ`, and step `n ≥ 0`,
`‖𝔼_n[y'_{n+1}]‖_{L_2} ≤ constC10Rep d γ u M M₂ M₃ h_n * d^{3/2} * h_n^4`. -/
theorem lpNorm_condExp_third_local_estimate_y {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ M₃ γ u lam : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ γ) {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    (hf3 : HasLipschitzThirdDeriv M₃ f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    lpNorm P 2 (P[fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1) |
        ℱ (t n).toNNReal]) ≤
      constC10Rep d γ u M M₂ M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * h_n ^ 4 := by
  intro hf1 h_n
  have hP := hW.isProbabilityMeasure
  let tn : ℝ≥0 := (t n).toNNReal
  have hmn : ℱ tn ≤ mΩ := ℱ.le tn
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
  have hce_vec2 : P[fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1) | ℱ tn] =ᵐ[P]
      fun ω ↦ vec2 (P[A | ℱ tn] ω) (P[B | ℱ tn] ω) := by
    let YP : Ω → Euc2 d := fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1)
    have hYP_int : Integrable YP P :=
      (memLp_yPrimeErr hW hf1 γ u ht lam hz₀ one_le_two hz₀_mem (n + 1)).integrable (by norm_num)
    have hYP_eq : ∀ ω, YP ω = vec2 (A ω) (B ω) := fun ω ↦ by
      apply vec2_ext <;>
      · simp [YP, A, B, yPrimeErr_def, coordTransform_def, primeX_def, primeV_def, uldX_def,
          uldV_def, smul_sub]
        abel
    let inl0 : Euc d →L[ℝ] Euc2 d :=
      { toLinearMap :=
          { toFun := fun x ↦ vec2 x 0
            map_add' := fun x y ↦ by apply vec2_ext <;> simp
            map_smul' := fun c x ↦ by apply vec2_ext <;> simp }
        cont := continuous_vec2.comp (continuous_id.prodMk continuous_const) }
    let inl1 : Euc d →L[ℝ] Euc2 d :=
      { toLinearMap :=
          { toFun := fun y ↦ vec2 0 y
            map_add' := fun x y ↦ by apply vec2_ext <;> simp
            map_smul' := fun c x ↦ by apply vec2_ext <;> simp }
        cont := continuous_vec2.comp (continuous_const.prodMk continuous_id) }
    have hsplit : YP = (fun ω ↦ inl0 (A ω)) + fun ω ↦ inl1 (B ω) := funext fun ω ↦ by
      rw [hYP_eq ω]; apply vec2_ext <;> simp [inl0, inl1]
    have h12_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two
    have hiA : Integrable A P := hA_mem.integrable h12_enn
    have hiB : Integrable B P := hB_mem.integrable h12_enn
    have hce0 : P[fun ω ↦ inl0 (A ω) | ℱ tn] =ᵐ[P] fun ω ↦ inl0 (P[A | ℱ tn] ω) :=
      (ae_eq_condExp_of_forall_setIntegral_eq hmn (inl0.integrable_comp hiA)
        (fun _ _ _ ↦ (inl0.integrable_comp integrable_condExp).integrableOn)
        (fun s hs _ ↦ by
          rw [inl0.integral_comp_comm integrable_condExp.integrableOn,
            inl0.integral_comp_comm hiA.integrableOn, setIntegral_condExp hmn hiA hs])
        (inl0.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
      ).symm
    have hce1 : P[fun ω ↦ inl1 (B ω) | ℱ tn] =ᵐ[P] fun ω ↦ inl1 (P[B | ℱ tn] ω) :=
      (ae_eq_condExp_of_forall_setIntegral_eq hmn (inl1.integrable_comp hiB)
        (fun _ _ _ ↦ (inl1.integrable_comp integrable_condExp).integrableOn)
        (fun s hs _ ↦ by
          rw [inl1.integral_comp_comm integrable_condExp.integrableOn,
            inl1.integral_comp_comm hiB.integrableOn, setIntegral_condExp hmn hiB hs])
        (inl1.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
      ).symm
    change P[YP | ℱ tn] =ᵐ[P] _
    rw [hsplit]
    filter_upwards [condExp_add (inl0.integrable_comp hiA) (inl1.integrable_comp hiB) (ℱ tn),
      hce0, hce1] with ω hadd h0 h1
    change P[(fun ω' ↦ inl0 (A ω')) + fun ω' ↦ inl1 (B ω') | ℱ tn] ω = _ at hadd
    rw [Pi.add_apply] at hadd
    rw [hadd, h0, h1]
    apply vec2_ext <;> simp [inl0, inl1]
  rw [lpNorm_congr_ae 2 hce_vec2]
  have h12_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two
  have htri := lpNorm_vec2_le_add one_le_two (hA_mem.condExp (m := ℱ tn) h12_enn)
    (hB_mem.condExp (m := ℱ tn) h12_enn)
  have hA_bd := lpNorm_condExp_third_local_estimate hW hγ hu hlam hf hf2 hf3 ht hz₀ hz₀_law n
  have hB_bd := lpNorm_condExp_third_local_estimate hW hγ hu hη_le hf hf2 hf3 ht hz₀ hz₀_law n
  dsimp only at hA_bd hB_bd
  have hA_neg : lpNorm P 2 (P[A | ℱ tn]) ≤
      constC10LamRep d γ u M M₂ M₃ lam h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * h_n ^ 4 := by
    have hneg : A = -fun ω ↦
        (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
          (lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
            primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) := by funext ω; simp [A]
    rw [hneg, lpNorm_condExp_neg]
    exact hA_bd
  have hB_neg : lpNorm P 2 (P[B | ℱ tn]) ≤
      constC10LamRep d γ u M M₂ M₃ (etaVal γ lam) h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * h_n ^ 4 := by
    have hneg : B = -fun ω ↦
        (etaVal γ lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
          (etaVal γ lam • primeX hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
            primeV hf1 γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) := by funext ω; simp [B]
    rw [hneg, lpNorm_condExp_neg]
    exact hB_bd
  calc lpNorm P 2 (fun ω ↦ vec2 (P[A | ℱ tn] ω) (P[B | ℱ tn] ω))
      ≤ lpNorm P 2 (P[A | ℱ tn]) + lpNorm P 2 (P[B | ℱ tn]) := htri
    _ ≤ (constC10LamRep d γ u M M₂ M₃ lam h_n +
          constC10LamRep d γ u M M₂ M₃ (etaVal γ lam) h_n) *
          (d : ℝ) ^ ((3 : ℝ) / 2) * h_n ^ 4 := by linarith
    _ = constC10Rep d γ u M M₂ M₃ h_n * (d : ℝ) ^ ((3 : ℝ) / 2) * h_n ^ 4 := by
          rw [constC10LamRep_add_eta_eq]

/-- **Constant-step third-order global estimate (`thm:const_step_high_estimate`, repaired with
`alphaValRep` and `constC11FullRep`)**:
Constant-step global `L_2^2` error estimate under `HasULDBounds m M f`, `HasLipschitzHessian M₂ f`,
and `HasLipschitzThirdDeriv M₃ f`:
`‖y_n‖_{L_2}^2 ≤ e^{-n α^{rep} h} ‖y_0‖_{L_2}^2 +`
`(1 - e^{-n α^{rep} h}) / (1 - e^{-α^{rep} h}) *`
`constC11FullRep d γ u m M M₂ M₃ lam h * d^3 * h^7`. -/
theorem lpNorm_yErr_constGrid_high_sq_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ M₃ γ u lam h : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    (hf3 : HasLipschitzThirdDeriv M₃ f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let α := alphaValRep γ u m M lam
    lpNorm P 2 (fun ω ↦
        yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) ^ 2 ≤
      Real.exp (-(n : ℝ) * α * h) *
        lpNorm P 2 (fun ω ↦
          yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) 0) ^ 2 +
      ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
        constC11FullRep d γ u m M M₂ M₃ lam h * (d : ℝ) ^ 3 * h ^ 7 := by
  intro hf1 α
  have hP := hW.isProbabilityMeasure
  let t := constGrid h
  have ht : IsTimeGrid t := isTimeGrid_constGrid hh
  have hlam_le : lam ≤ γ := by linarith
  have hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P := memLp_of_hasLaw_uldGibbs hu hf1 hz₀_law
  let c := 2 / α
  let c_tilde := (2 / α) * Real.exp (2 * α * h)
  have hc_pos : 0 < c := div_pos zero_lt_two hα
  have hct_pos : 0 < c_tilde := mul_pos hc_pos (Real.exp_pos _)
  let c8 := constC8YRep d γ u M M₂ h
  let c10 := constC10Rep d γ u M M₂ M₃ h
  let c1 := constC1Rep γ u M lam h
  have hc1_nn : 0 ≤ c1 := constC1Rep_nonneg hγ.le hu.le hf.hM hlam hh.le
  have hc8_nn : 0 ≤ c8 := constC8YRep_nonneg d hγ.le hu.le hf.hM hf2.hM₂ hh.le
  have hc10_nn : 0 ≤ c10 := constC10Rep_nonneg d hγ.le hu.le hf.hM hf2.hM₂ hf3.hM₃ hh.le
  let B := constC11FullRep d γ u m M M₂ M₃ lam h * (d : ℝ) ^ 3 * h ^ 7
  let a : ℕ → ℝ := fun k ↦
    lpNorm P 2 (fun ω ↦ yErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) k) ^ 2
  have hstep : ∀ k : ℕ, a (k + 1) ≤ Real.exp (-α * h) * a k + B := fun k ↦ by
    have hrec := lpNorm_yErr_succ_sq_le hW hf hγ.le hu.le hlam0 hlam hc_pos ht hz₀ hzTilde₀
      hz₀_mem hzTilde₀_mem k
    dsimp only at hrec
    have hyp := lpNorm_second_local_estimate_y hW hγ hu hlam0 hlam_le hf hf2 ht hz₀ hz₀_law k
    have hce := lpNorm_condExp_third_local_estimate_y hW hγ hu hlam0 hlam_le hf hf2 hf3 ht hz₀
      hz₀_law k
    dsimp only at hyp hce
    rw [stepSize_constGrid] at hrec hyp hce
    let Yk := lpNorm P 2 (fun ω ↦ yErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) k)
    have hYk_nn : 0 ≤ Yk := lpNorm_nonneg _ _ _
    have hh72_sq : (h ^ ((7 : ℝ) / 2)) ^ 2 = h ^ 7 := by
      rw [← Real.rpow_natCast (h ^ ((7 : ℝ) / 2)) 2, ← Real.rpow_mul hh.le]
      norm_num
    have hd32_sq : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg d)]
      norm_num
    have hyp_sq : lpNorm P 2
          (fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (k + 1)) ^ 2 ≤
        c8 ^ 2 * (d : ℝ) ^ 2 * h ^ 7 := by
      have h1 := pow_le_pow_left₀ (lpNorm_nonneg _ _ _) hyp 2
      calc lpNorm P 2 _ ^ 2 ≤ (c8 * (d : ℝ) * h ^ ((7 : ℝ) / 2)) ^ 2 := h1
        _ = c8 ^ 2 * (d : ℝ) ^ 2 * (h ^ ((7 : ℝ) / 2)) ^ 2 := by ring
        _ = c8 ^ 2 * (d : ℝ) ^ 2 * h ^ 7 := by rw [hh72_sq]
    have hce_sq : (c / h) * lpNorm P 2
          (P[fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (k + 1) |
            ℱ (t k).toNNReal]) ^ 2 ≤
        c * c10 ^ 2 * (d : ℝ) ^ 3 * h ^ 7 := by
      have h1 := pow_le_pow_left₀ (lpNorm_nonneg _ _ _) hce 2
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hc_pos hh).le
      calc (c / h) * lpNorm P 2 _ ^ 2
          ≤ (c / h) * (c10 * (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 4) ^ 2 := h2
        _ = (c / h) * (c10 ^ 2 * ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 * h ^ 8) := by ring
        _ = c * c10 ^ 2 * (d : ℝ) ^ 3 * h ^ 7 := by
            rw [hd32_sq]; field_simp [hh.ne']
    have hcross : 2 * c1 * h *
          lpNorm P 2 (fun ω ↦ yPrimeErr hf1 γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (k + 1)) * Yk ≤
        c_tilde * c1 ^ 2 * c8 ^ 2 * (d : ℝ) ^ 2 * h ^ 8 + (h / c_tilde) * Yk ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hyp (by positivity : 0 ≤ 2 * c1 * h)) hYk_nn
      have hh_split : h * h ^ ((7 : ℝ) / 2) = h ^ 4 * √h := by
        have hl : h * h ^ ((7 : ℝ) / 2) = h ^ ((9 : ℝ) / 2) := by
          rw [← Real.rpow_one_add' hh.le (by norm_num)]; congr 1; norm_num
        have hr' : h ^ 4 * √h = h ^ ((9 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h 4,
            ← Real.rpow_add_of_nonneg hh.le (by norm_num) (by norm_num)]
          congr 1; norm_num
        rw [hl, hr']
      have hyoung : 2 * (c1 * c8 * (d : ℝ) * h ^ 4) * (√h * Yk) ≤
          c_tilde * (c1 * c8 * (d : ℝ) * h ^ 4) ^ 2 + (h / c_tilde) * Yk ^ 2 := by
        let U := c1 * c8 * (d : ℝ) * h ^ 4
        have hsq : 0 ≤ (√c_tilde * U - (√h / √c_tilde) * Yk) ^ 2 := sq_nonneg _
        have hct_sq : (√c_tilde) ^ 2 = c_tilde := Real.sq_sqrt hct_pos.le
        have hdiv_sq : (√h / √c_tilde) ^ 2 = h / c_tilde := by
          rw [div_pow, Real.sq_sqrt hh.le, hct_sq]
        have hcancel : √c_tilde * (√h / √c_tilde) = √h :=
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr hct_pos).ne'
        have h1_sq : (√c_tilde * U) ^ 2 = c_tilde * U ^ 2 := by rw [mul_pow, hct_sq]
        have h2_sq : ((√h / √c_tilde) * Yk) ^ 2 = (h / c_tilde) * Yk ^ 2 := by
          rw [mul_pow, hdiv_sq]
        have hmid : 2 * (√c_tilde * U) * ((√h / √c_tilde) * Yk) = 2 * U * (√h * Yk) := by
          linear_combination (2 * U * Yk) * hcancel
        rw [sub_sq, h1_sq, h2_sq, hmid] at hsq
        linarith
      calc 2 * c1 * h * lpNorm P 2 _ * Yk
          ≤ 2 * c1 * h * (c8 * (d : ℝ) * h ^ ((7 : ℝ) / 2)) * Yk := hm
        _ = 2 * (c1 * c8 * (d : ℝ) * (h * h ^ ((7 : ℝ) / 2))) * Yk := by ring
        _ = 2 * (c1 * c8 * (d : ℝ) * h ^ 4) * (√h * Yk) := by rw [hh_split]; ring
        _ ≤ c_tilde * (c1 * c8 * (d : ℝ) * h ^ 4) ^ 2 + (h / c_tilde) * Yk ^ 2 := hyoung
        _ = c_tilde * c1 ^ 2 * c8 ^ 2 * (d : ℝ) ^ 2 * h ^ 8 + (h / c_tilde) * Yk ^ 2 := by ring
    have hcoeff_y : (1 + h / c) * Real.exp (-2 * α * h) + h / c_tilde ≤ Real.exp (-α * h) := by
      have h1 : h / c = (1 / 2) * α * h := by
        dsimp [c]; rw [div_div_eq_mul_div]; ring
      have h2 : h / c_tilde = ((1 / 2) * α * h) * Real.exp (-2 * α * h) := by
        change h / (c * Real.exp (2 * α * h)) = _
        rw [div_mul_eq_div_div, h1, div_eq_mul_inv ((1 / 2) * α * h) (Real.exp (2 * α * h)),
          show -2 * α * h = -(2 * α * h) by ring, Real.exp_neg]
      rw [h1, h2]
      calc (1 + (1 / 2) * α * h) * Real.exp (-2 * α * h) +
              ((1 / 2) * α * h) * Real.exp (-2 * α * h)
          = (1 + α * h) * Real.exp (-2 * α * h) := by ring
        _ ≤ Real.exp (-α * h) := one_add_mul_exp_neg_two_le
    have hB_eq : c8 ^ 2 * (d : ℝ) ^ 2 * h ^ 7 +
          c_tilde * c1 ^ 2 * c8 ^ 2 * (d : ℝ) ^ 2 * h ^ 8 +
          c * c10 ^ 2 * (d : ℝ) ^ 3 * h ^ 7 = B := by
      dsimp [B, constC11FullRep, c, c_tilde, c8, c10, c1, α]
      rw [← natCast_inv_mul_cube d]
      ring
    have hy_term := mul_le_mul_of_nonneg_right hcoeff_y (sq_nonneg Yk)
    dsimp [a, Yk] at hrec hyp_sq hce_sq hcross hy_term ⊢
    linarith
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

/-- **Lipschitz-third-derivative convergence order (`cor:third_order`, repaired with `alphaValRep`
and `constC11FullRep`)**:
Global `O(d^{3/2} h^3)` `L_2` error estimate under `HasULDBounds m M f`,
`HasLipschitzHessian M₂ f`, `HasLipschitzThirdDeriv M₃ f`, stationary ULD initialization, and
matched initial velocities (`\widetilde{v}_0 = v_0`). -/
theorem lpNorm_yErr_constGrid_high_order_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M M₂ M₃ γ u lam h : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hα : 0 < alphaValRep γ u m M lam)
    {f : Euc d → ℝ} (hf : HasULDBounds m M f) (hf2 : HasLipschitzHessian M₂ f)
    (hf3 : HasLipschitzThirdDeriv M₃ f)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let α := alphaValRep γ u m M lam
    lpNorm P 2 (fun ω ↦
        yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) ≤
      √(lam ^ 2 + (γ - lam) ^ 2) * Real.exp (-(1 / 2) * (n : ℝ) * α * h) *
        lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
      √((1 / α + h) * constC11FullRep d γ u m M M₂ M₃ lam h) *
        (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3 := by
  intro hf1 α
  have hmain := lpNorm_yErr_constGrid_high_sq_le hW hγ hu hlam0 hlam hh hα hf hf2 hf3 hz₀ hzTilde₀
    hz₀_law hzTilde₀_mem n
  dsimp only at hmain
  have hy0 := lpNorm_yErr_zero_of_vel_eq hf1 γ u lam (constGrid h) (P := P)
    (by simp [constGrid_def]) (fun r ω ↦ W r ω) hvel
  have hgeom := one_sub_exp_div_one_sub_exp_le hα hh n
  let c11 := constC11FullRep d γ u m M M₂ M₃ lam h
  have hc11_nn : 0 ≤ c11 := constC11FullRep_nonneg d hα hh.le
  have htail : ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
        c11 * (d : ℝ) ^ 3 * h ^ 7 ≤
      (1 / α + h) * c11 * (d : ℝ) ^ 3 * h ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right hgeom
      (mul_nonneg (mul_nonneg hc11_nn (pow_nonneg (Nat.cast_nonneg d) 3)) (pow_nonneg hh.le 6))
    calc ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
            c11 * (d : ℝ) ^ 3 * h ^ 7
        = (((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * h) *
            (c11 * (d : ℝ) ^ 3 * h ^ 6) := by ring
      _ ≤ (1 / α + h) * (c11 * (d : ℝ) ^ 3 * h ^ 6) := h1
      _ = (1 / α + h) * c11 * (d : ℝ) ^ 3 * h ^ 6 := by ring
  let T1 := √(lam ^ 2 + (γ - lam) ^ 2) * Real.exp (-(1 / 2) * (n : ℝ) * α * h) *
    lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0)
  let T2 := √((1 / α + h) * c11) * (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3
  have hT1_nn : 0 ≤ T1 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (lpNorm_nonneg _ _ _)
  have hT2_nn : 0 ≤ T2 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
      (pow_nonneg hh.le 3)
  have hT1_sq : T1 ^ 2 = Real.exp (-(n : ℝ) * α * h) *
      (√(lam ^ 2 + (γ - lam) ^ 2) * lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0)) ^ 2 := by
    dsimp [T1]
    have hexp2 : Real.exp (-(1 / 2) * (n : ℝ) * α * h) ^ 2 = Real.exp (-(n : ℝ) * α * h) := by
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      congr 1; ring
    calc (√(lam ^ 2 + (γ - lam) ^ 2) * Real.exp (-(1 / 2) * (n : ℝ) * α * h) *
            lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0)) ^ 2
        = Real.exp (-(1 / 2) * (n : ℝ) * α * h) ^ 2 *
            (√(lam ^ 2 + (γ - lam) ^ 2) * lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0)) ^ 2 := by
          ring
      _ = Real.exp (-(n : ℝ) * α * h) *
            (√(lam ^ 2 + (γ - lam) ^ 2) * lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0)) ^ 2 := by
          rw [hexp2]
  have hT2_sq : T2 ^ 2 = (1 / α + h) * c11 * (d : ℝ) ^ 3 * h ^ 6 := by
    dsimp [T2]
    have hsq_c : (√((1 / α + h) * c11)) ^ 2 = (1 / α + h) * c11 :=
      Real.sq_sqrt (mul_nonneg (by positivity) hc11_nn)
    have hd_sq : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg d)]
      norm_num
    calc (√((1 / α + h) * c11) * (d : ℝ) ^ ((3 : ℝ) / 2) * h ^ 3) ^ 2
        = (√((1 / α + h) * c11)) ^ 2 * ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 * h ^ 6 := by ring
      _ = (1 / α + h) * c11 * (d : ℝ) ^ 3 * h ^ 6 := by rw [hsq_c, hd_sq]
  rw [hy0] at hmain
  have hsq_tot : lpNorm P 2
      (fun ω ↦ yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) ^ 2 ≤
      (T1 + T2) ^ 2 := by
    calc lpNorm P 2 _ ^ 2
        ≤ T1 ^ 2 + T2 ^ 2 := by linarith [hmain, htail, hT1_sq, hT2_sq]
      _ ≤ (T1 + T2) ^ 2 := by nlinarith [mul_nonneg hT1_nn hT2_nn]
  exact le_of_sq_le_sq hsq_tot (add_nonneg hT1_nn hT2_nn)

end ThirdOrderLocalAndGlobalTheorems

end Papers.arxiv_2101_03446
