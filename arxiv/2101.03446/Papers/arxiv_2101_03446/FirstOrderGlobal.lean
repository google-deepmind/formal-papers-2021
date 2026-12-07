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

public import Papers.arxiv_2101_03446.FirstOrderMean

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Local and Global First-Order Estimates (Appendix C)

Formalizes the remainder of Appendix C of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* `constC6LamRep`, `constC6Rep`: repaired local error constants (`(1 / 6) u M C_3(p)` in `L1662`
  and `u M C_3(2)` / `(1 / 6) γ ... C_3(2)` in `L1672`, because `x_s - \wx_s` is bounded by
  `C_3(p)` rather than `C_2(p)`).
* `uld_sub_prime_linear_combination`, `key_expansion` (`eq:key_expansion`).
* **First-order local linear-combination estimate (`thm:first_local_estimate`)**: unconditional
  `L_p`, regular conditional kernel `condKernelLpNorm`, and `condLpNorm` bounds (`p ∈ {2, 4, 8}`)
  on `(λ x_{t_{n+1}} + v_{t_{n+1}}) - (λ x'_{n+1} + v'_{n+1})`.
* **First-order local coordinate estimate (`thm:first_local_estimate_y`)**: local `L_2` and
  `L_2^n` bounds on `y'_{n+1}`.
* **Constant-step first-order global estimate (`thm:const_step_low_estimate`)** and **Lipschitz-
  gradient convergence order (`cor:lipschitz_order`)**: constant-step global `L_2` error estimate
  with sharp contraction rate `alphaValRep`, plus the repaired condition-number leading constant
  `constLeadC1Rep` (`L759`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section FirstLocalEstimates

/-- Repaired constant `C_6^{rep}(p, λ)` for `thm:first_local_estimate` (`L1642`, `L1659–1662`):
in `L1662`, `u M (γ - λ) ∫_{t_n}^{t_{n+1}} ∫_{t_n}^t ‖x_s - \wx_s‖ ds dt` evaluates to
`(1 / 6) u M (γ - λ) C_3(p) √d h_n^{7/2}` rather than `C_2(p)` (because `x_s - \wx_s` is bounded
by `C_3(p)` rather than `C_2(p)`). -/
noncomputable def constC6LamRep (d p : ℕ) (γ u M lam h : ℝ) : ℝ :=
  (1 / 2) * u * M * constC3 d p γ u M h +
    (γ - lam) * ((4 / 35) * γ ^ 2 * constC2 d p γ u M h +
      (1 / 6) * u * M * constC3 d p γ u M h +
      (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d p) * h +
    (1 / 24) * γ * u * M * (γ - lam) * constC3 d p γ u M h * h ^ 2

/-- Repaired constant `C_6^{rep}` for `thm:first_local_estimate_y` (`L1672`, replacing
`C_2(2)` with `C_3(2)` on the `u M` term inside the `γ` factor). -/
noncomputable def constC6Rep (d : ℕ) (γ u M h : ℝ) : ℝ :=
  u * M * constC3 d 2 γ u M h +
    (1 / 6) * γ * (γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
      γ ^ 2 * sigmaVal γ u * constCK d 2 +
      (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h) * h

lemma constC6LamRep_def (d p : ℕ) (γ u M lam h : ℝ) :
    constC6LamRep d p γ u M lam h =
      (1 / 2) * u * M * constC3 d p γ u M h +
        (γ - lam) * ((4 / 35) * γ ^ 2 * constC2 d p γ u M h +
          (1 / 6) * u * M * constC3 d p γ u M h +
          (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d p) * h +
        (1 / 24) * γ * u * M * (γ - lam) * constC3 d p γ u M h * h ^ 2 := rfl

lemma constC6Rep_def (d : ℕ) (γ u M h : ℝ) :
    constC6Rep d γ u M h =
      u * M * constC3 d 2 γ u M h +
        (1 / 6) * γ * (γ ^ 2 * constC2 d 2 γ u M h + u * M * constC3 d 2 γ u M h +
          γ ^ 2 * sigmaVal γ u * constCK d 2 +
          (1 / 4) * γ * u * M * constC3 d 2 γ u M h * h) * h := rfl

lemma constC6LamRep_nonneg (d p : ℕ) {γ u M lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hlam : lam ≤ γ) (hh : 0 ≤ h) :
    0 ≤ constC6LamRep d p γ u M lam h := by
  unfold constC6LamRep
  have h1 := constC2_nonneg d p hγ hu hM hh
  have h2 := constC3_nonneg d p hγ hu hM hh
  have h3 := constCK_nonneg d p
  have h4 := sigmaVal_nonneg γ u
  have h5 : 0 ≤ γ - lam := sub_nonneg.mpr hlam
  positivity

lemma constC6Rep_nonneg (d : ℕ) {γ u M h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hh : 0 ≤ h) :
    0 ≤ constC6Rep d γ u M h := by
  unfold constC6Rep
  have h1 := constC2_nonneg d 2 hγ hu hM hh
  have h2 := constC3_nonneg d 2 hγ hu hM hh
  have h3 := constCK_nonneg d 2
  have h4 := sigmaVal_nonneg γ u
  positivity

lemma constC6LamRep_add_eta_le (d : ℕ) {γ u M lam h : ℝ}
    (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M) (hh : 0 ≤ h) :
    constC6LamRep d 2 γ u M lam h + constC6LamRep d 2 γ u M (etaVal γ lam) h ≤
      constC6Rep d γ u M h := by
  let a1 := (1 / 2 : ℝ) * u * M * constC3 d 2 γ u M h
  let b1 := ((4 / 35 : ℝ) * γ ^ 2 * constC2 d 2 γ u M h +
    (1 / 6) * u * M * constC3 d 2 γ u M h +
    (1 / 6) * γ ^ 2 * sigmaVal γ u * constCK d 2) * h +
    (1 / 24) * γ * u * M * constC3 d 2 γ u M h * h ^ 2
  have hc1 : constC6LamRep d 2 γ u M lam h = a1 + (γ - lam) * b1 := by
    dsimp [constC6LamRep, a1, b1]; ring
  have hc2 : constC6LamRep d 2 γ u M (etaVal γ lam) h = a1 + (γ - etaVal γ lam) * b1 := by
    dsimp [constC6LamRep, a1, b1]; ring
  have h_sum : (γ - lam) + (γ - etaVal γ lam) = γ := by rw [etaVal_def]; ring
  have hRHS : constC6Rep d γ u M h = 2 * a1 + γ * b1 +
      (11 / 210) * γ ^ 3 * constC2 d 2 γ u M h * h := by
    dsimp [constC6Rep, a1, b1]; ring
  have h4 : 0 ≤ (11 / 210 : ℝ) * γ ^ 3 * constC2 d 2 γ u M h * h := by
    have := constC2_nonneg d 2 hγ hu hM hh; positivity
  calc constC6LamRep d 2 γ u M lam h + constC6LamRep d 2 γ u M (etaVal γ lam) h
      = 2 * a1 + ((γ - lam) + (γ - etaVal γ lam)) * b1 := by rw [hc1, hc2]; ring
    _ = 2 * a1 + γ * b1 := by rw [h_sum]
    _ ≤ 2 * a1 + γ * b1 + (11 / 210) * γ ^ 3 * constC2 d 2 γ u M h * h := le_add_of_nonneg_right h4
    _ = constC6Rep d γ u M h := hRHS.symm

lemma norm_vec2_split_le {d : ℕ} (a b : Euc d) : ‖vec2 a b‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖vec2 a b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    rw [norm_vec2_sq]
    nlinarith [norm_nonneg a, norm_nonneg b]
  exact le_of_sq_le_sq hsq (by positivity)

lemma lpNorm_vec2_le_add {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) {A B : Ω → Euc d} (hA : MemLp A (ENNReal.ofReal p) Q)
    (hB : MemLp B (ENNReal.ofReal p) Q) :
    lpNorm Q p (fun ω ↦ vec2 (A ω) (B ω)) ≤ lpNorm Q p A + lpNorm Q p B := by
  let VA : Ω → Euc2 d := fun ω ↦ vec2 (A ω) 0
  let VB : Ω → Euc2 d := fun ω ↦ vec2 0 (B ω)
  have hVA_m : AEStronglyMeasurable VA Q :=
    continuous_vec2.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk aestronglyMeasurable_const)
  have hVB_m : AEStronglyMeasurable VB Q :=
    continuous_vec2.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hB.aestronglyMeasurable)
  have hVA_norm : ∀ ω, ‖VA ω‖ = ‖A ω‖ := fun ω ↦ by
    have hsq : ‖VA ω‖ ^ 2 = ‖A ω‖ ^ 2 := by simp [VA, norm_vec2_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hVB_norm : ∀ ω, ‖VB ω‖ = ‖B ω‖ := fun ω ↦ by
    have hsq : ‖VB ω‖ ^ 2 = ‖B ω‖ ^ 2 := by simp [VB, norm_vec2_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hVA_mem : MemLp VA (ENNReal.ofReal p) Q :=
    hA.norm.mono' hVA_m (ae_of_all Q fun ω ↦ by simp [hVA_norm ω])
  have hVB_mem : MemLp VB (ENNReal.ofReal p) Q :=
    hB.norm.mono' hVB_m (ae_of_all Q fun ω ↦ by simp [hVB_norm ω])
  have hsum : (fun ω ↦ vec2 (A ω) (B ω)) = fun ω ↦ VA ω + VB ω := by
    funext ω; apply vec2_ext <;> simp [VA, VB]
  have htri := lpNorm_add_le hp hVA_mem hVB_mem
  have hA_eq : lpNorm Q p VA = lpNorm Q p A := by
    simp_rw [lpNorm_def, hVA_norm]
  have hB_eq : lpNorm Q p VB = lpNorm Q p B := by
    simp_rw [lpNorm_def, hVB_norm]
  rw [hsum]
  exact htri.trans (by rw [hA_eq, hB_eq])

lemma condLpNorm_vec2_le_add {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} (hm : m ≤ m₀) {p : ℝ} (hp : 1 ≤ p)
    {A B : Ω → Euc d} (hA : MemLp A (ENNReal.ofReal p) P)
    (hB : MemLp B (ENNReal.ofReal p) P) :
    condLpNorm P m p (fun ω ↦ vec2 (A ω) (B ω)) ≤ᵐ[P]
      fun ω ↦ condLpNorm P m p A ω + condLpNorm P m p B ω := by
  let VA : Ω → Euc2 d := fun ω ↦ vec2 (A ω) 0
  let VB : Ω → Euc2 d := fun ω ↦ vec2 0 (B ω)
  have hVA_m : AEStronglyMeasurable VA P :=
    continuous_vec2.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk aestronglyMeasurable_const)
  have hVB_m : AEStronglyMeasurable VB P :=
    continuous_vec2.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hB.aestronglyMeasurable)
  have hVA_norm : ∀ ω, ‖VA ω‖ = ‖A ω‖ := fun ω ↦ by
    have hsq : ‖VA ω‖ ^ 2 = ‖A ω‖ ^ 2 := by simp [VA, norm_vec2_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hVB_norm : ∀ ω, ‖VB ω‖ = ‖B ω‖ := fun ω ↦ by
    have hsq : ‖VB ω‖ ^ 2 = ‖B ω‖ ^ 2 := by simp [VB, norm_vec2_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hVA_mem : MemLp VA (ENNReal.ofReal p) P :=
    hA.norm.mono' hVA_m (ae_of_all P fun ω ↦ by simp [hVA_norm ω])
  have hVB_mem : MemLp VB (ENNReal.ofReal p) P :=
    hB.norm.mono' hVB_m (ae_of_all P fun ω ↦ by simp [hVB_norm ω])
  have htri := condLpNorm_add_le hm hp hVA_mem hVB_mem
  have hsum : (fun ω ↦ vec2 (A ω) (B ω)) = fun ω ↦ VA ω + VB ω := by
    funext ω; apply vec2_ext <;> simp [VA, VB]
  have hA_eq : ∀ ω, condLpNorm P m p VA ω = condLpNorm P m p A ω := fun ω ↦ by
    simp_rw [condLpNorm_def, hVA_norm]
  have hB_eq : ∀ ω, condLpNorm P m p VB ω = condLpNorm P m p B ω := fun ω ↦ by
    simp_rw [condLpNorm_def, hVB_norm]
  rw [hsum]
  filter_upwards [htri] with ω hω
  simpa only [hA_eq ω, hB_eq ω] using hω

/-- Exact key one-step coordinate expansion (`eq:key_expansion`, `L493` & `L1649`):
`(λ • x_{t_{n+1}} + v_{t_{n+1}}) - (λ • x'_{n+1} + v'_{n+1})` equals
`(γ - λ) • ((∫ r in t_n..t_{n+1}, (\wv_r - v_r)) + (σ * h_n) • (H_n + 6 • K_n))`
`+ u • ∫ r in t_n..t_{n+1}, (∇f(\wx_r) - ∇f(x_r))`. -/
theorem uld_sub_prime_linear_combination {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u lam : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) :
    (lam • uldX γ u f W z₀ (t (n + 1)) + uldV γ u f W z₀ (t (n + 1))) -
      (lam • primeX hf γ u t W z₀ (n + 1) + primeV hf γ u t W z₀ (n + 1)) =
      (γ - lam) • ((∫ r in (t n)..(t (n + 1)),
          (arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r)) +
        (sigmaVal γ u * stepSize t n) • (brownianH W (t n) (t (n + 1)) +
          (6 : ℝ) • brownianK W (t n) (t (n + 1)))) +
      u • (∫ r in (t n)..(t (n + 1)),
        (gradient f (arcX hf γ u t W z₀ n r) - gradient f (uldX γ u f W z₀ r))) := by
  let H_n := brownianH W (t n) (t (n + 1))
  let K_n := brownianK W (t n) (t (n + 1))
  let σ := sigmaVal γ u
  let h_n := stepSize t n
  have hpx : primeX hf γ u t W z₀ (n + 1) = arcX hf γ u t W z₀ n (t (n + 1)) := by
    simp [primeX_def, primeApprox_succ, arcX_def]
  have hpv : primeV hf γ u t W z₀ (n + 1) =
      arcV hf γ u t W z₀ n (t (n + 1)) + ((12 : ℝ) * σ) • K_n := by
    simp [primeV_def, primeApprox_succ, arcV_def, σ, K_n]
  have hx_diff : uldX γ u f W z₀ (t (n + 1)) - primeX hf γ u t W z₀ (n + 1) =
      -((∫ r in (t n)..(t (n + 1)), (arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r)) +
        (σ * h_n) • (H_n + (6 : ℝ) • K_n)) := by
    rw [hpx]
    have h1 := uldX_sub_eq_integral hf γ u hW z₀ (t n) (t (n + 1))
    have h2 := arcX_sub_eq_integral hf γ u t W z₀ n (t n) (t (n + 1))
    have hstart : uldX γ u f W z₀ (t n) = arcX hf γ u t W z₀ n (t n) :=
      (arcX_start hf γ u t W z₀ n).symm
    have hsub : uldX γ u f W z₀ (t (n + 1)) - arcX hf γ u t W z₀ n (t (n + 1)) =
        (uldX γ u f W z₀ (t (n + 1)) - uldX γ u f W z₀ (t n)) -
        (arcX hf γ u t W z₀ n (t (n + 1)) - arcX hf γ u t W z₀ n (t n)) := by
      rw [hstart]; abel
    rw [hsub, h1, h2]
    have hi1 := (continuous_uldV hf γ u hW z₀).intervalIntegrable (μ := volume) (t n) (t (n + 1))
    have hi2 :=
      (continuous_arcV hf γ u t W z₀ n).intervalIntegrable (μ := volume) (t n) (t (n + 1))
    have hadd := intervalIntegral.integral_add
      (f := arcV hf γ u t W z₀ n) (g := fun _ ↦ σ • (H_n + (6 : ℝ) • K_n))
      hi2 (intervalIntegrable_const (μ := volume))
    have hsubi := intervalIntegral.integral_sub
      (f := arcV hf γ u t W z₀ n) (g := uldV γ u f W z₀) hi2 hi1
    change (∫ s in t n..t (n + 1), uldV γ u f W z₀ s) -
        (∫ s in t n..t (n + 1),
          (arcV hf γ u t W z₀ n s + σ • (H_n + (6 : ℝ) • K_n))) = _
    rw [hadd, intervalIntegral.integral_const, smul_smul, hsubi,
      show (t (n + 1) - t n) * σ = σ * h_n by dsimp [h_n]; rw [stepSize_def]; ring]
    abel
  have hv_diff : uldV γ u f W z₀ (t (n + 1)) - primeV hf γ u t W z₀ (n + 1) =
      γ • ((∫ r in (t n)..(t (n + 1)), (arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r)) +
        (σ * h_n) • (H_n + (6 : ℝ) • K_n)) +
      u • (∫ r in (t n)..(t (n + 1)),
        (gradient f (arcX hf γ u t W z₀ n r) - gradient f (uldX γ u f W z₀ r))) := by
    rw [hpv]
    have hexp := uldV_sub_arcV_eq_integral hf γ u ht hW z₀ n ⟨ht.le_succ n, le_rfl⟩
    have hsb_end : shiftedBrownianBridge W (t n) (t (n + 1)) (t (n + 1)) -
        shiftedBrownianBridge W (t n) (t (n + 1)) (t n) = (12 : ℝ) • K_n := by
      have hne : t n ≠ t (n + 1) := (ht.strictMono n).ne
      have hdiv : (t (n + 1) - t n) / (t (n + 1) - t n) = 1 :=
        div_self (sub_ne_zero.mpr hne.symm)
      rw [shiftedBrownianBridge_sub_left, shiftedBrownianBridge_def,
        brownianBridgePiecewise_self_right W hne, zero_add, hdiv, mul_one]
    have hi_sub := ((continuous_arcV hf γ u t W z₀ n).sub
      (continuous_uldV hf γ u hW z₀)).intervalIntegrable (μ := volume) (t n) (t (n + 1))
    have hsplit : ∫ s in (t n)..(t (n + 1)),
        (arcV hf γ u t W z₀ n s - uldV γ u f W z₀ s + σ • (H_n + (6 : ℝ) • K_n)) =
        (∫ s in (t n)..(t (n + 1)), (arcV hf γ u t W z₀ n s - uldV γ u f W z₀ s)) +
        (σ * h_n) • (H_n + (6 : ℝ) • K_n) := by
      have hadd := intervalIntegral.integral_add
        (f := fun s ↦ arcV hf γ u t W z₀ n s - uldV γ u f W z₀ s)
        (g := fun _ ↦ σ • (H_n + (6 : ℝ) • K_n))
        hi_sub (intervalIntegrable_const (μ := volume))
      rw [hadd, intervalIntegral.integral_const, smul_smul,
        show (t (n + 1) - t n) * σ = σ * h_n by dsimp [h_n]; rw [stepSize_def]; ring]
    have hsub : uldV γ u f W z₀ (t (n + 1)) -
        (arcV hf γ u t W z₀ n (t (n + 1)) + ((12 : ℝ) * σ) • K_n) =
        (uldV γ u f W z₀ (t (n + 1)) - arcV hf γ u t W z₀ n (t (n + 1))) -
          ((12 : ℝ) * σ) • K_n := by abel
    rw [hsub, hexp]
    change γ • (∫ s in t n..t (n + 1),
        (arcV hf γ u t W z₀ n s - uldV γ u f W z₀ s + σ • (H_n + (6 : ℝ) • K_n))) +
      u • (∫ s in t n..t (n + 1),
        (gradient f (arcX hf γ u t W z₀ n s) - gradient f (uldX γ u f W z₀ s))) +
      σ • (shiftedBrownianBridge W (t n) (t (n + 1)) (t (n + 1)) -
        shiftedBrownianBridge W (t n) (t (n + 1)) (t n)) -
      ((12 : ℝ) * σ) • K_n = _
    rw [hsplit, hsb_end]
    module
  have hlhs : (lam • uldX γ u f W z₀ (t (n + 1)) + uldV γ u f W z₀ (t (n + 1))) -
      (lam • primeX hf γ u t W z₀ (n + 1) + primeV hf γ u t W z₀ (n + 1)) =
      lam • (uldX γ u f W z₀ (t (n + 1)) - primeX hf γ u t W z₀ (n + 1)) +
        (uldV γ u f W z₀ (t (n + 1)) - primeV hf γ u t W z₀ (n + 1)) := by
    rw [smul_sub]; abel
  rw [hlhs, hx_diff, hv_diff]
  module

/-- Full expanded form of `eq:key_expansion` (`L1651–1653`), combining
`uld_sub_prime_linear_combination` with `arcV_sub_uldV_integral_expansion`. -/
theorem key_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u lam : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) :
    (lam • uldX γ u f W z₀ (t (n + 1)) + uldV γ u f W z₀ (t (n + 1))) -
      (lam • primeX hf γ u t W z₀ (n + 1) + primeV hf γ u t W z₀ (n + 1)) =
      (γ - lam) •
        ((-γ ^ 2) • (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
            (uldV γ u f W z₀ r₃ - arcV hf γ u t W z₀ n r₃)) +
          u • (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁,
            (gradient f (uldX γ u f W z₀ r₂) -
              gradient f (arcX hf γ u t W z₀ n r₂))) +
          ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * stepSize t n ^ 3) •
            (brownianH W (t n) (t (n + 1)) + (6 : ℝ) • brownianK W (t n) (t (n + 1))) -
          (γ * u) • (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
            (gradient f (uldX γ u f W z₀ r₃) -
              gradient f (arcX hf γ u t W z₀ n r₃)))) +
      u • (∫ r in (t n)..(t (n + 1)),
        (gradient f (arcX hf γ u t W z₀ n r) - gradient f (uldX γ u f W z₀ r))) := by
  have h1 := uld_sub_prime_linear_combination hf γ u lam ht hW z₀ n
  have h2 := arcV_sub_uldV_integral_expansion hf γ u ht hW z₀ n
  rw [h1, h2]

/-- Measure-parametric core of the **first-order local linear-combination estimate**
(`thm:first_local_estimate`, repaired with `constC6LamRep`): holds for any probability measure `Q`
satisfying the step envelope, `H_n + 6 K_n`, and `lpNorm_inside_estimate_of_measure` moment
hypotheses. -/
lemma lpNorm_first_local_estimate_of_measure {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam : lam ≤ γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) (n : ℕ)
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
    lpNorm Q p (fun ω ↦
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
        (lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
          primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))) ≤
      constC6LamRep d p γ u M lam h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
  intro h_n
  have hM : 0 ≤ M := hf.hM
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp_ge
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hab : t n ≤ t (n + 1) := ht.le_succ n
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  have hη_nn : 0 ≤ γ - lam := sub_nonneg.mpr hlam
  obtain ⟨hC2_bound, hC3_bound, _⟩ := lpNorm_inside_estimate_of_measure hW hf hγ hu ht hz₀ hp n
    Q hB_mem hB_bd hHK_mem hHK_le hSB_mem hSB_le
  obtain ⟨hzv_unc, hzx_unc⟩ := stronglyMeasurable_uncurry_uld_sub_arc hW hf γ u ht hz₀ n
  let zv : ℝ → Ω → Euc d := fun s ω ↦
    uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
  let zx : ℝ → Ω → Euc d := fun s ω ↦
    uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s) - arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s
  let zg : ℝ → Ω → Euc d := fun s ω ↦
    gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)) -
      gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s)
  let zg_rev : ℝ → Ω → Euc d := fun s ω ↦ -zg s ω
  have hzv_eq : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω,
      zv s ω = uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s := fun s hs ω ↦ by
    dsimp [zv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  have hzx_eq : ∀ s ∈ Icc (t n) (t (n + 1)), ∀ ω,
      zx s ω = uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s -
        arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s := fun s hs ω ↦ by
    dsimp [zx]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  have hzv_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zv r ω‖ ≤ 2 * B ω := fun r hr ω ↦ by
    have ⟨h1, h2⟩ := hB_bd r hr ω
    rw [hzv_eq r hr ω]
    calc ‖uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖
        ≤ ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ +
            ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_snd_le_vec2 _) (norm_snd_le_vec2 _))
      _ ≤ 2 * B ω := by linarith
  have hzx_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zx r ω‖ ≤ 2 * B ω := fun r hr ω ↦ by
    have ⟨h1, h2⟩ := hB_bd r hr ω
    rw [hzx_eq r hr ω]
    calc ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖
        ≤ ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) r‖ +
            ‖arcFlow hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_fst_le_vec2 _) (norm_fst_le_vec2 _))
      _ ≤ 2 * B ω := by linarith
  have hzg_unc : StronglyMeasurable (Function.uncurry zg) := by
    have hu_uldX := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uncurry_uldFlow hW hf γ u hz₀)
    have hu_arcX := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      (stronglyMeasurable_uncurry_arcFlow hW hf γ u ht hz₀ n)
    exact (hf.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hu_uldX).sub
      (hf.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hu_arcX)
  have hzg_rev_unc : StronglyMeasurable (Function.uncurry zg_rev) := hzg_unc.neg
  have hzg_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zg r ω‖ ≤ 2 * M * B ω := fun r hr ω ↦ by
    calc ‖zg r ω‖ ≤ M * ‖zx r ω‖ := hf.norm_gradient_sub_le _ _
      _ ≤ M * (2 * B ω) := mul_le_mul_of_nonneg_left (hzx_bd r hr ω) hM
      _ = 2 * M * B ω := by ring
  have hzg_rev_bd : ∀ r ∈ Icc (t n) (t (n + 1)), ∀ ω, ‖zg_rev r ω‖ ≤ 2 * M * B ω :=
    fun r hr ω ↦ by simpa [zg_rev] using hzg_bd r hr ω
  have hzv_cont : ∀ ω, ContinuousOn (fun s ↦ zv s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    (((continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).sub
      (continuous_arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n)).continuousOn
  have hzg_cont : ∀ ω, ContinuousOn (fun s ↦ zg s ω) (Icc (t n) (t (n + 1))) := fun ω ↦
    ((hf.lipschitzWith_gradient.continuous.comp
      ((continuous_uldX hf γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id))).sub
      (hf.lipschitzWith_gradient.continuous.comp
        (continuous_arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n))).continuousOn
  have hzg_rev_cont : ∀ ω, ContinuousOn (fun s ↦ zg_rev s ω) (Icc (t n) (t (n + 1))) :=
    fun ω ↦ (hzg_cont ω).neg
  have hzv_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zv r) (ENNReal.ofReal p) Q := fun r hr ↦
    (hB_mem.const_mul 2).mono'
      (hzv_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all Q fun ω ↦ hzv_bd r hr ω)
  have hzx_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zx r) (ENNReal.ofReal p) Q := fun r hr ↦
    (hB_mem.const_mul 2).mono'
      (hzx_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all Q fun ω ↦ hzx_bd r hr ω)
  have hzg_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zg r) (ENNReal.ofReal p) Q := fun r hr ↦
    (hB_mem.const_mul (2 * M)).mono'
      (hzg_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all Q fun ω ↦ hzg_bd r hr ω)
  have hzg_rev_mem : ∀ r ∈ Icc (t n) (t (n + 1)), MemLp (zg_rev r) (ENNReal.ofReal p) Q :=
    fun r hr ↦ (hzg_mem r hr).neg
  have hzg_lp_le : ∀ r ∈ Icc (t n) (t (n + 1)),
      lpNorm Q p (zg r) ≤ M * constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n) := by
    intro r hr
    have hXi_int : Integrable (fun ω ↦ ‖(M • zx r) ω‖ ^ (p : ℝ)) Q := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        ((hzx_mem r hr).const_smul M).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    have h1 := lpNorm_le_of_norm_le_ae hp_pos (Y := fun ω ↦ M • zx r ω)
      (ae_of_all Q fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg hM]
        exact hf.norm_gradient_sub_le _ _)
      hXi_int (hzg_mem r hr).aestronglyMeasurable
    rw [lpNorm_smul Q hp_pos M, abs_of_nonneg hM] at h1
    have hzx_r : lpNorm Q p (zx r) = lpNorm Q p (fun ω ↦
        uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r - arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) :=
      lpNorm_congr_ae p (ae_of_all Q fun ω ↦ hzx_eq r hr ω)
    calc lpNorm Q p (zg r) ≤ M * lpNorm Q p (zx r) := h1
      _ ≤ M * (constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n)) :=
          mul_le_mul_of_nonneg_left (hzx_r ▸ hC3_bound r hr) hM
      _ = M * constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n) := by ring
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
  obtain ⟨hIv3_mem, hIv3_int⟩ := memLp_and_lpNorm_iterated3_le hab hp_ge hzv_unc hzv_cont hzv_mem
    (hB_mem.const_mul 2) hzv_bd
  obtain ⟨hIg2_mem, hIg2_int⟩ := memLp_and_lpNorm_iterated2_le hab hp_ge hzg_unc hzg_cont hzg_mem
    (hB_mem.const_mul (2 * M)) hzg_bd
  obtain ⟨hIg3_mem, hIg3_int⟩ := memLp_and_lpNorm_iterated3_le hab hp_ge hzg_unc hzg_cont hzg_mem
    (hB_mem.const_mul (2 * M)) hzg_bd
  obtain ⟨hIgr1_mem, hIgr1_int⟩ := memLp_and_lpNorm_intervalIntegral_le hab ⟨hab, le_rfl⟩ hp_ge
    hzg_rev_unc hzg_rev_cont hzg_rev_mem (hB_mem.const_mul (2 * M)) hzg_rev_bd
  have hzv_lp_cont : ContinuousOn (fun r ↦ lpNorm Q p (zv r)) (Icc (t n) (t (n + 1))) :=
    continuousOn_lpNorm_of_dominated hab hp_ge hzv_cont
      (fun r hr ↦ (hzv_mem r hr).aestronglyMeasurable) (hB_mem.const_mul 2) hzv_bd
  have hzg_lp_cont : ContinuousOn (fun r ↦ lpNorm Q p (zg r)) (Icc (t n) (t (n + 1))) :=
    continuousOn_lpNorm_of_dominated hab hp_ge hzg_cont
      (fun r hr ↦ (hzg_mem r hr).aestronglyMeasurable) (hB_mem.const_mul (2 * M)) hzg_bd
  have hIv3_bd : lpNorm Q p Iv3 ≤ (4 / 35) * constC2 d p γ u M h_n * √(d : ℝ) *
      h_n ^ ((7 : ℝ) / 2) := by
    let φ1 : ℝ → ℝ := fun r₂ ↦ ∫ r₃ in (t n)..r₂, lpNorm Q p (zv r₃)
    have hφ1_cont : ContinuousOn φ1 (Icc (t n) (t (n + 1))) := by
      let fext : ℝ → ℝ := fun s ↦ lpNorm Q p (zv (projIcc (t n) (t (n + 1)) hab s))
      have hc : Continuous fext :=
        hzv_lp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (projIcc (t n) (t (n + 1)) hab s).2
      refine (continuous_iterated_one hc (t n)).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hs.1] at hw
      simp [fext, projIcc_of_mem hab ⟨hw.1, hw.2.trans hs.2⟩]
    have hφ1_le : ∀ r₂ ∈ Icc (t n) (t (n + 1)),
        φ1 r₂ ≤ constC2 d p γ u M h_n * √(d : ℝ) * (r₂ - t n) ^ ((3 : ℝ) / 2) := by
      intro r₂ hr₂
      have hcongr : φ1 r₂ = ∫ s in (t n)..r₂, lpNorm Q p (fun ω ↦
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s - arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr₂.1] at hs
        exact lpNorm_congr_ae p (ae_of_all Q fun ω ↦ hzv_eq s ⟨hs.1, hs.2.trans hr₂.2⟩ ω)
      rw [hcongr]
      exact hC2_bound r₂ hr₂
    let c2d := constC2 d p γ u M h_n * √(d : ℝ)
    have hinner : ∀ r₁ ∈ Icc (t n) (t (n + 1)),
        ∫ r₂ in (t n)..r₁, φ1 r₂ ≤ (2 / 5) * c2d * (r₁ - t n) ^ ((5 : ℝ) / 2) := by
      intro r₁ hr₁
      have hi_l : IntervalIntegrable φ1 volume (t n) r₁ :=
        (hφ1_cont.mono (Icc_subset_Icc_right hr₁.2)).intervalIntegrable_of_Icc hr₁.1
      have hc_r : ContinuousOn (fun r₂ ↦ c2d * (r₂ - t n) ^ ((3 : ℝ) / 2))
          (Icc (t n) (t (n + 1))) :=
        continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by norm_num))
      have hi_r : IntervalIntegrable (fun r₂ ↦ c2d * (r₂ - t n) ^ ((3 : ℝ) / 2))
          volume (t n) r₁ :=
        (hc_r.mono (Icc_subset_Icc_right hr₁.2)).intervalIntegrable_of_Icc hr₁.1
      have hm := intervalIntegral.integral_mono_on hr₁.1 hi_l hi_r
        fun r₂ hr₂ ↦ hφ1_le r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩
      rw [intervalIntegral.integral_const_mul, integral_sub_three_halves hr₁.1] at hm
      linarith
    let Iφ1 : ℝ → ℝ := fun r₁ ↦ ∫ r₂ in (t n)..r₁, φ1 r₂
    have hIφ1_cont : ContinuousOn Iφ1 (Icc (t n) (t (n + 1))) := by
      let fext : ℝ → ℝ := fun s ↦ φ1 (projIcc (t n) (t (n + 1)) hab s)
      have hc : Continuous fext :=
        hφ1_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (projIcc (t n) (t (n + 1)) hab s).2
      refine (continuous_iterated_one hc (t n)).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hs.1] at hw
      simp [fext, projIcc_of_mem hab ⟨hw.1, hw.2.trans hs.2⟩]
    have hc_outer : ContinuousOn (fun r₁ ↦ (2 / 5) * c2d * (r₁ - t n) ^ ((5 : ℝ) / 2))
        (Icc (t n) (t (n + 1))) :=
      continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    have hm_out := intervalIntegral.integral_mono_on hab (hIφ1_cont.intervalIntegrable_of_Icc hab)
      ((hc_outer.intervalIntegrable_of_Icc hab) :
        IntervalIntegrable (fun r₁ ↦ (2 / 5) * c2d * (r₁ - t n) ^ ((5 : ℝ) / 2))
          volume (t n) (t (n + 1)))
      hinner
    rw [intervalIntegral.integral_const_mul, integral_sub_five_halves hab] at hm_out
    have hid : (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
        lpNorm Q p (zv r₃)) = ∫ r₁ in (t n)..(t (n + 1)), Iφ1 r₁ := rfl
    calc lpNorm Q p Iv3
        ≤ ∫ r₁ in (t n)..(t (n + 1)), Iφ1 r₁ := hid ▸ hIv3_int
      _ ≤ (2 / 5) * c2d * ((2 / 7) * (t (n + 1) - t n) ^ ((7 : ℝ) / 2)) := hm_out
      _ = (4 / 35) * constC2 d p γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by
          simp only [c2d, h_n, stepSize_def]; ring
  let c3d := M * constC3 d p γ u M h_n * √(d : ℝ) * √h_n
  have hIg_step1 : ∀ r₂ ∈ Icc (t n) (t (n + 1)),
      ∫ r₃ in (t n)..r₂, lpNorm Q p (zg r₃) ≤ (1 / 2) * c3d * (r₂ - t n) ^ 2 := fun r₂ hr₂ ↦ by
    have hm := intervalIntegral.integral_mono_on hr₂.1
      ((hzg_lp_cont.mono (Icc_subset_Icc_right hr₂.2)).intervalIntegrable_of_Icc hr₂.1)
      ((continuous_const.mul (continuous_id.sub continuous_const) :
        Continuous fun r : ℝ ↦ c3d * (r - t n)).intervalIntegrable (μ := volume) (t n) r₂)
      fun r₃ hr₃ ↦ hzg_lp_le r₃ ⟨hr₃.1, hr₃.2.trans hr₂.2⟩
    have hrhs : (∫ r in (t n)..r₂, c3d * (r - t n)) = (1 / 2) * c3d * (r₂ - t n) ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_sub_const_one]; ring
    exact hm.trans_eq hrhs
  have hIg_step2 : ∀ r₁ ∈ Icc (t n) (t (n + 1)),
      ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂, lpNorm Q p (zg r₃) ≤
        (1 / 6) * c3d * (r₁ - t n) ^ 3 := by
    intro r₁ hr₁
    let Jg : ℝ → ℝ := fun r₂ ↦ ∫ r₃ in (t n)..r₂, lpNorm Q p (zg r₃)
    have hJg_cont : ContinuousOn Jg (Icc (t n) (t (n + 1))) := by
      let fext : ℝ → ℝ := fun s ↦ lpNorm Q p (zg (projIcc (t n) (t (n + 1)) hab s))
      have hc : Continuous fext :=
        hzg_lp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (projIcc (t n) (t (n + 1)) hab s).2
      refine (continuous_iterated_one hc (t n)).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hs.1] at hw
      simp [fext, projIcc_of_mem hab ⟨hw.1, hw.2.trans hs.2⟩]
    have hm := intervalIntegral.integral_mono_on hr₁.1
      ((hJg_cont.mono (Icc_subset_Icc_right hr₁.2)).intervalIntegrable_of_Icc hr₁.1)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2) :
        Continuous fun r : ℝ ↦ ((1 / 2 : ℝ) * c3d) * (r - t n) ^ 2).intervalIntegrable
          (μ := volume) (t n) r₁)
      fun r₂ hr₂ ↦ hIg_step1 r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩
    have hrhs : (∫ r in (t n)..r₁, ((1 / 2 : ℝ) * c3d) * (r - t n) ^ 2) =
        (1 / 6) * c3d * (r₁ - t n) ^ 3 := by
      rw [intervalIntegral.integral_const_mul, integral_sub_const_two]; ring
    exact hm.trans_eq hrhs
  have hIgr1_bd : lpNorm Q p Igr1 ≤ (1 / 2) * M * constC3 d p γ u M h_n * √(d : ℝ) *
      h_n ^ ((5 : ℝ) / 2) := by
    have hcongr : ∫ r in (t n)..(t (n + 1)), lpNorm Q p (zg_rev r) =
        ∫ r in (t n)..(t (n + 1)), lpNorm Q p (zg r) :=
      intervalIntegral.integral_congr fun r _ ↦ lpNorm_neg Q p (zg r)
    rw [hcongr] at hIgr1_int
    have hh52 : √h_n * h_n ^ 2 = h_n ^ ((5 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 2,
        ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
      congr 1; norm_num
    calc lpNorm Q p Igr1
        ≤ ∫ r in (t n)..(t (n + 1)), lpNorm Q p (zg r) := hIgr1_int
      _ ≤ (1 / 2) * c3d * h_n ^ 2 := hIg_step1 (t (n + 1)) ⟨hab, le_rfl⟩
      _ = (1 / 2) * M * constC3 d p γ u M h_n * √(d : ℝ) * (√h_n * h_n ^ 2) := by
          simp only [c3d, h_n, stepSize_def]; ring
      _ = (1 / 2) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by rw [hh52]
  have hIg2_bd : lpNorm Q p Ig2 ≤ (1 / 6) * M * constC3 d p γ u M h_n * √(d : ℝ) *
      h_n ^ ((7 : ℝ) / 2) := by
    have hh72 : √h_n * h_n ^ 3 = h_n ^ ((7 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 3,
        ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
      congr 1; norm_num
    calc lpNorm Q p Ig2
        ≤ ∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, lpNorm Q p (zg r₂) := hIg2_int
      _ ≤ (1 / 6) * c3d * h_n ^ 3 := hIg_step2 (t (n + 1)) ⟨hab, le_rfl⟩
      _ = (1 / 6) * M * constC3 d p γ u M h_n * √(d : ℝ) * (√h_n * h_n ^ 3) := by
          simp only [c3d, h_n, stepSize_def]; ring
      _ = (1 / 6) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2) := by rw [hh72]
  have hIg3_bd : lpNorm Q p Ig3 ≤ (1 / 24) * M * constC3 d p γ u M h_n * √(d : ℝ) *
      h_n ^ ((9 : ℝ) / 2) := by
    let Jg2 : ℝ → ℝ := fun r₁ ↦ ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂, lpNorm Q p (zg r₃)
    have hJg2_cont : ContinuousOn Jg2 (Icc (t n) (t (n + 1))) := by
      let Jg : ℝ → ℝ := fun r₂ ↦ ∫ r₃ in (t n)..r₂, lpNorm Q p (zg r₃)
      have hJg_cont : ContinuousOn Jg (Icc (t n) (t (n + 1))) := by
        let fext : ℝ → ℝ := fun s ↦ lpNorm Q p (zg (projIcc (t n) (t (n + 1)) hab s))
        have hc : Continuous fext :=
          hzg_lp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
            fun s ↦ (projIcc (t n) (t (n + 1)) hab s).2
        refine (continuous_iterated_one hc (t n)).continuousOn.congr fun s hs ↦
          intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le hs.1] at hw
        simp [fext, projIcc_of_mem hab ⟨hw.1, hw.2.trans hs.2⟩]
      let gext : ℝ → ℝ := fun s ↦ Jg (projIcc (t n) (t (n + 1)) hab s)
      have hc2 : Continuous gext :=
        hJg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (projIcc (t n) (t (n + 1)) hab s).2
      refine (continuous_iterated_one hc2 (t n)).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hs.1] at hw
      simp [gext, Jg, projIcc_of_mem hab ⟨hw.1, hw.2.trans hs.2⟩]
    have hm := intervalIntegral.integral_mono_on hab (hJg2_cont.intervalIntegrable_of_Icc hab)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 3) :
        Continuous fun r : ℝ ↦ ((1 / 6 : ℝ) * c3d) * (r - t n) ^ 3).intervalIntegrable
          (μ := volume) (t n) (t (n + 1)))
      hIg_step2
    have hrhs : (∫ r in (t n)..(t (n + 1)), ((1 / 6 : ℝ) * c3d) * (r - t n) ^ 3) =
        (1 / 24) * c3d * h_n ^ 4 := by
      rw [intervalIntegral.integral_const_mul, integral_sub_const_three]
      simp only [h_n, stepSize_def]; ring
    have hm' := hm.trans_eq hrhs
    have hh92 : √h_n * h_n ^ 4 = h_n ^ ((9 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 4,
        ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
      congr 1; norm_num
    calc lpNorm Q p Ig3
        ≤ ∫ r₁ in (t n)..(t (n + 1)), Jg2 r₁ := hIg3_int
      _ ≤ (1 / 24) * c3d * h_n ^ 4 := by dsimp [Jg2] at hm' ⊢; exact hm'
      _ = (1 / 24) * M * constC3 d p γ u M h_n * √(d : ℝ) * (√h_n * h_n ^ 4) := by
          dsimp [c3d]; ring
      _ = (1 / 24) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2) := by rw [hh92]
  have heq_main : (fun ω ↦
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
        (lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
          primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))) =
      fun ω ↦ (-((γ - lam) * γ ^ 2)) • Iv3 ω + (((γ - lam) * u) • Ig2 ω +
        (((γ - lam) * ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * h_n ^ 3)) • HK ω +
          ((-((γ - lam) * (γ * u))) • Ig3 ω + u • Igr1 ω))) := by
    funext ω
    have hke := key_expansion hf γ u lam ht (hW.continuous_path ω) (z₀ ω) n
    have hiv3_eq : (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
        (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r₃ -
          arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₃)) = Iv3 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
      rw [uIcc_of_le hr₂.1] at hr₃
      exact (hzv_eq r₃ ⟨hr₃.1, (hr₃.2.trans hr₂.2).trans hr₁.2⟩ ω).symm
    have hig2_eq : (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁,
        (gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r₂) -
          gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₂))) = Ig2 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      dsimp [Ig2, zg]
      rw [max_eq_right ((ht.nonneg n).trans hr₂.1)]
    have hig3_eq : (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
        (gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r₃) -
          gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r₃))) = Ig3 ω := by
      refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
      rw [uIcc_of_le hab] at hr₁
      refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hr₁.1] at hr₂
      refine intervalIntegral.integral_congr fun r₃ hr₃ ↦ ?_
      rw [uIcc_of_le hr₂.1] at hr₃
      dsimp [Ig3, zg]
      rw [max_eq_right ((ht.nonneg n).trans hr₃.1)]
    have higr1_eq : (∫ r in (t n)..(t (n + 1)),
        (gradient f (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) -
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r))) = Igr1 ω := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hab] at hr
      dsimp [Igr1, zg_rev, zg]
      rw [max_eq_right ((ht.nonneg n).trans hr.1)]
      abel
    rw [hke, hiv3_eq, hig2_eq, hig3_eq, higr1_eq]
    dsimp only [HK]
    module
  rw [heq_main]
  let T1 := (-((γ - lam) * γ ^ 2)) • Iv3
  let T2 := ((γ - lam) * u) • Ig2
  let T3 := ((γ - lam) * ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * h_n ^ 3)) • HK
  let T4 := (-((γ - lam) * (γ * u))) • Ig3
  let T5 := u • Igr1
  have hT1 : MemLp T1 (ENNReal.ofReal p) Q := hIv3_mem.const_smul _
  have hT2 : MemLp T2 (ENNReal.ofReal p) Q := hIg2_mem.const_smul _
  have hT3 : MemLp T3 (ENNReal.ofReal p) Q := hHK_mem.const_smul _
  have hT4 : MemLp T4 (ENNReal.ofReal p) Q := hIg3_mem.const_smul _
  have hT5 : MemLp T5 (ENNReal.ofReal p) Q := hIgr1_mem.const_smul _
  have tri1 := lpNorm_add_le hp_ge hT1 (hT2.add (hT3.add (hT4.add hT5)))
  have tri2 := lpNorm_add_le hp_ge hT2 (hT3.add (hT4.add hT5))
  have tri3 := lpNorm_add_le hp_ge hT3 (hT4.add hT5)
  have tri4 := lpNorm_add_le hp_ge hT4 hT5
  have hb1 : lpNorm Q p T1 ≤ (γ - lam) * γ ^ 2 *
      ((4 / 35) * constC2 d p γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := by
    change lpNorm Q p (fun ω ↦ (-((γ - lam) * γ ^ 2)) • Iv3 ω) ≤ _
    rw [lpNorm_smul Q hp_pos, abs_neg, abs_of_nonneg (mul_nonneg hη_nn (sq_nonneg γ))]
    exact mul_le_mul_of_nonneg_left hIv3_bd (mul_nonneg hη_nn (sq_nonneg γ))
  have hb2 : lpNorm Q p T2 ≤ (γ - lam) * u *
      ((1 / 6) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) := by
    change lpNorm Q p (fun ω ↦ ((γ - lam) * u) • Ig2 ω) ≤ _
    rw [lpNorm_smul Q hp_pos, abs_of_nonneg (mul_nonneg hη_nn hu)]
    exact mul_le_mul_of_nonneg_left hIg2_bd (mul_nonneg hη_nn hu)
  have hb3 : lpNorm Q p T3 ≤ (γ - lam) * ((1 / 6) * γ ^ 2 * sigmaVal γ u * h_n ^ 3) *
      (constCK d p * √(d : ℝ) * √h_n) := by
    change lpNorm Q p (fun ω ↦
        ((γ - lam) * ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * h_n ^ 3)) • HK ω) ≤ _
    have hσ := sigmaVal_nonneg γ u
    rw [lpNorm_smul Q hp_pos, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hHK_le (by positivity)
  have hb4 : lpNorm Q p T4 ≤ (γ - lam) * (γ * u) *
      ((1 / 24) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2)) := by
    change lpNorm Q p (fun ω ↦ (-((γ - lam) * (γ * u))) • Ig3 ω) ≤ _
    rw [lpNorm_smul Q hp_pos, abs_neg, abs_of_nonneg (mul_nonneg hη_nn (mul_nonneg hγ hu))]
    exact mul_le_mul_of_nonneg_left hIg3_bd (mul_nonneg hη_nn (mul_nonneg hγ hu))
  have hb5 : lpNorm Q p T5 ≤
      u * ((1 / 2) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2)) := by
    change lpNorm Q p (fun ω ↦ u • Igr1 ω) ≤ _
    rw [lpNorm_smul Q hp_pos, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hIgr1_bd hu
  have hh72_eq : h_n ^ ((7 : ℝ) / 2) = h_n * h_n ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hh_nn (by norm_num)]
    congr 1; norm_num
  have hh92_eq : h_n ^ ((9 : ℝ) / 2) = h_n ^ 2 * h_n ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast h_n 2, ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hh3_eq : h_n ^ 3 * √h_n = h_n * h_n ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h_n 3,
      ← Real.rpow_add_of_nonneg hh_nn (by norm_num) (by norm_num),
      ← Real.rpow_one_add' hh_nn (by norm_num)]
    congr 1; norm_num
  have hcomb : lpNorm Q p (T1 + (T2 + (T3 + (T4 + T5)))) ≤
      constC6LamRep d p γ u M lam h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
    calc lpNorm Q p (T1 + (T2 + (T3 + (T4 + T5))))
        ≤ lpNorm Q p T1 + lpNorm Q p (T2 + (T3 + (T4 + T5))) := tri1
      _ ≤ lpNorm Q p T1 + (lpNorm Q p T2 + lpNorm Q p (T3 + (T4 + T5))) :=
          add_le_add_right tri2 _
      _ ≤ lpNorm Q p T1 + (lpNorm Q p T2 + (lpNorm Q p T3 + lpNorm Q p (T4 + T5))) :=
          add_le_add_right (add_le_add_right tri3 _) _
      _ ≤ lpNorm Q p T1 + (lpNorm Q p T2 + (lpNorm Q p T3 + (lpNorm Q p T4 + lpNorm Q p T5))) :=
          add_le_add_right (add_le_add_right (add_le_add_right tri4 _) _) _
      _ ≤ (γ - lam) * γ ^ 2 *
            ((4 / 35) * constC2 d p γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) +
          (γ - lam) * u *
            ((1 / 6) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((7 : ℝ) / 2)) +
          (γ - lam) * ((1 / 6) * γ ^ 2 * sigmaVal γ u * h_n ^ 3) *
            (constCK d p * √(d : ℝ) * √h_n) +
          (γ - lam) * (γ * u) *
            ((1 / 24) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((9 : ℝ) / 2)) +
          u * ((1 / 2) * M * constC3 d p γ u M h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2)) := by
            linarith [hb1, hb2, hb3, hb4, hb5]
      _ = constC6LamRep d p γ u M lam h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
          dsimp [constC6LamRep]
          rw [hh72_eq, hh92_eq]
          linear_combination
            ((γ - lam) * ((1 / 6) * γ ^ 2 * sigmaVal γ u) * constCK d p * √(d : ℝ)) * hh3_eq
  exact hcomb

/-- **First-order local linear-combination estimate (`thm:first_local_estimate`, unconditional `L_p`
form, repaired with `constC6LamRep`)**: for `p ∈ {2, 4, 8}` and `λ ≤ γ`,
`‖(λ x_{t_{n+1}} + v_{t_{n+1}}) - (λ x'_{n+1} + v'_{n+1})‖_{L_p} ≤ C_6^{rep}(p, λ) √d h_n^{5/2}`. -/
theorem lpNorm_first_local_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam : lam ≤ γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    let h_n := stepSize t n
    lpNorm P p (fun ω ↦
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
        (lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
          primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))) ≤
      constC6LamRep d p γ u M lam h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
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
    simpa only [shiftedBrownianBridge_def, Pi.add_def] using h1.add h2
  have hSB_le : ∀ s ∈ Icc (t n) (t (n + 1)),
      lpNorm P p (fun ω ↦ shiftedBrownianBridge (fun τ ↦ W τ ω) (t n) (t (n + 1)) s) ≤
        constCB d p * √(d : ℝ) * √(s - t n) := fun s hs ↦ by
    have h := lpNorm_shiftedBrownianBridge_le hW.toIsStandardBrownianVec (ht.nonneg n)
      (ht.strictMono n) hs.1 hs.2 hp
    simpa only [shiftedBrownianBridge_sub_left] using h
  exact lpNorm_first_local_estimate_of_measure hW hf hγ hu hlam ht hz₀ hp n P
    hB_mem hB_bd hHK_mem hHK_le hSB_mem hSB_le

/-- **First-order local linear-combination estimate (`thm:first_local_estimate`, regular conditional
kernel `L_p^n` form)**:
almost surely,
`lpNorm (condExpKernel P (ℱ_{t_n}) ω) p ((λ x_{t_{n+1}} + v_{t_{n+1}}) - (λ x'_{n+1} + v'_{n+1}))`
`≤ C_6^{rep}(p, λ) √d h_n^{5/2}`. -/
theorem condKernelLpNorm_first_local_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam : lam ≤ γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    let h_n := stepSize t n
    ∀ᵐ ω ∂P,
      let Q := ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω
      lpNorm Q p (fun ω' ↦
        (lam • uldX γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1))) -
          (lam • primeX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1) +
            primeV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1))) ≤
        constC6LamRep d p γ u M lam h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
  obtain ⟨B, hB_bd, hae⟩ := exists_condKernel_step_data hW hf γ u ht hz₀ hp hz₀_mem n
  filter_upwards [hae] with ω ⟨hB_Q, hHK_Q, hHK_le, hSB_Q, hSB_le⟩
  exact lpNorm_first_local_estimate_of_measure hW hf hγ hu hlam ht hz₀ hp n
    (ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω)
    hB_Q hB_bd hHK_Q hHK_le hSB_Q hSB_le

/-- **First-order local linear-combination estimate (`thm:first_local_estimate`, `condLpNorm`
`L_p^n` form)**. -/
theorem condLpNorm_first_local_estimate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam : lam ≤ γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    let h_n := stepSize t n
    condLpNorm P (ℱ (t n).toNNReal) p (fun ω ↦
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
        (lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
          primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))) ≤ᵐ[P]
      fun _ ↦ constC6LamRep d p γ u M lam h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp_ge
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hmn : ℱ (t n).toNNReal ≤ mΩ := ℱ.le (t n).toNNReal
  let Z : Ω → Euc d := fun ω ↦
    (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
      (lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
        primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))
  have hx_m := memLp_uldX_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
    ⟨ht.nonneg (n + 1), le_rfl⟩ hz₀_mem
  have hv_m := memLp_uldV_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
    ⟨ht.nonneg (n + 1), le_rfl⟩ hz₀_mem
  have hp_m := memLp_primeApprox hW hf γ u ht hz₀ hp_ge hz₀_mem (n + 1)
  have hpx_m : MemLp (fun ω ↦ primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))
      (ENNReal.ofReal p) P :=
    hp_m.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
        ((stronglyMeasurable_primeApprox hW hf γ u ht hz₀ (n + 1)).mono (ℱ.le _))
      ).aestronglyMeasurable
      (ae_of_all P fun ω ↦ norm_fst_le_vec2 _)
  have hpv_m : MemLp (fun ω ↦ primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))
      (ENNReal.ofReal p) P :=
    hp_m.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable
        ((stronglyMeasurable_primeApprox hW hf γ u ht hz₀ (n + 1)).mono (ℱ.le _))
      ).aestronglyMeasurable
      (ae_of_all P fun ω ↦ norm_snd_le_vec2 _)
  have hZ_mem : MemLp Z (ENNReal.ofReal p) P :=
    ((hx_m.const_smul lam).add hv_m).sub ((hpx_m.const_smul lam).add hpv_m)
  have hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ (p : ℝ)) P := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hZ_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hker := condKernelLpNorm_first_local_estimate hW hf hγ hu hlam ht hz₀ hp hz₀_mem n
  filter_upwards [ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hmn hZ_int,
    condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) (p : ℝ) Z, hker]
    with ω h1 h2 hk
  change condLpNorm P (ℱ (t n).toNNReal) (p : ℝ) Z ω ≤ _
  rw [← h2, h1]
  exact hk

private lemma yPrimeErr_succ_coord_eq {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u lam : ℝ) (t : ℕ → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (n : ℕ) :
    yPrimeErr hf γ u t lam W z₀ (n + 1) =
      vec2
        ((lam • primeX hf γ u t W z₀ (n + 1) + primeV hf γ u t W z₀ (n + 1)) -
          (lam • uldX γ u f W z₀ (t (n + 1)) + uldV γ u f W z₀ (t (n + 1))))
        ((etaVal γ lam • primeX hf γ u t W z₀ (n + 1) + primeV hf γ u t W z₀ (n + 1)) -
          (etaVal γ lam • uldX γ u f W z₀ (t (n + 1)) + uldV γ u f W z₀ (t (n + 1)))) := by
  apply vec2_ext
  · simp [yPrimeErr_def, coordTransform_def, primeX_def, primeV_def, uldX_def, uldV_def, smul_sub]
    abel
  · simp [yPrimeErr_def, coordTransform_def, primeX_def, primeV_def, uldX_def, uldV_def, smul_sub]
    abel

/-- **First-order local coordinate estimate (`thm:first_local_estimate_y`, unconditional `L_2`
form, repaired with `constC6Rep`)**:
`‖y'_{n+1}‖_{L_2} ≤ constC6Rep d γ u M h_n * √d * h_n^{5/2}`. -/
theorem lpNorm_first_local_estimate_y {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ γ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    let h_n := stepSize t n
    lpNorm P 2 (fun ω ↦ yPrimeErr hf γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) ≤
      constC6Rep d γ u M h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
  intro h_n
  have hP := hW.isProbabilityMeasure
  have hη_le : etaVal γ lam ≤ γ := by rw [etaVal_def]; linarith
  have hx_m := memLp_uldX_of_memLp_init hW hf γ u hz₀ one_le_two (ht.nonneg (n + 1))
    ⟨ht.nonneg (n + 1), le_rfl⟩ hz₀_mem
  have hv_m := memLp_uldV_of_memLp_init hW hf γ u hz₀ one_le_two (ht.nonneg (n + 1))
    ⟨ht.nonneg (n + 1), le_rfl⟩ hz₀_mem
  have hp_m := memLp_primeApprox hW hf γ u ht hz₀ one_le_two hz₀_mem (n + 1)
  have hpx_m : MemLp (fun ω ↦ primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))
      (ENNReal.ofReal 2) P :=
    hp_m.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
        ((stronglyMeasurable_primeApprox hW hf γ u ht hz₀ (n + 1)).mono (ℱ.le _))
      ).aestronglyMeasurable
      (ae_of_all P fun ω ↦ norm_fst_le_vec2 _)
  have hpv_m : MemLp (fun ω ↦ primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1))
      (ENNReal.ofReal 2) P :=
    hp_m.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable
        ((stronglyMeasurable_primeApprox hW hf γ u ht hz₀ (n + 1)).mono (ℱ.le _))
      ).aestronglyMeasurable
      (ae_of_all P fun ω ↦ norm_snd_le_vec2 _)
  let A : Ω → Euc d := fun ω ↦
    (lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
        primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) -
      (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)))
  let B : Ω → Euc d := fun ω ↦
    (etaVal γ lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
        primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) -
      (etaVal γ lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)))
  have hA_mem : MemLp A (ENNReal.ofReal 2) P :=
    ((hpx_m.const_smul lam).add hpv_m).sub ((hx_m.const_smul lam).add hv_m)
  have hB_mem : MemLp B (ENNReal.ofReal 2) P :=
    ((hpx_m.const_smul (etaVal γ lam)).add hpv_m).sub
      ((hx_m.const_smul (etaVal γ lam)).add hv_m)
  have hy_eq : (fun ω ↦ yPrimeErr hf γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) =
      fun ω ↦ vec2 (A ω) (B ω) :=
    funext fun ω ↦ yPrimeErr_succ_coord_eq hf γ u lam t (fun τ ↦ W τ ω) (z₀ ω) n
  have htri := lpNorm_vec2_le_add one_le_two hA_mem hB_mem
  have hA_bd := lpNorm_first_local_estimate hW hf hγ hu hlam ht hz₀ (Or.inl rfl) hz₀_mem n
  have hB_bd := lpNorm_first_local_estimate hW hf hγ hu hη_le ht hz₀ (Or.inl rfl) hz₀_mem n
  have hA_neg :
      lpNorm P 2 A ≤ constC6LamRep d 2 γ u M lam h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
    rw [← lpNorm_neg P 2 A]
    have hneg : (fun ω ↦ -A ω) = fun ω ↦
        (lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
          (lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
            primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) := by
      ext ω; simp [A]
    change lpNorm P 2 (fun ω ↦ -A ω) ≤ _
    rw [hneg]
    exact hA_bd
  have hB_neg : lpNorm P 2 B ≤
      constC6LamRep d 2 γ u M (etaVal γ lam) h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
    rw [← lpNorm_neg P 2 B]
    have hneg : (fun ω ↦ -B ω) = fun ω ↦
        (etaVal γ lam • uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t (n + 1))) -
          (etaVal γ lam • primeX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1) +
            primeV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) := by
      ext ω; simp [B]
    change lpNorm P 2 (fun ω ↦ -B ω) ≤ _
    rw [hneg]
    exact hB_bd
  have hc6 := constC6LamRep_add_eta_le d (lam := lam) hγ hu hf.hM (ht.stepSize_pos n).le
  have hmul := mul_le_mul_of_nonneg_right hc6
    (mul_nonneg (Real.sqrt_nonneg (d : ℝ))
      (Real.rpow_nonneg (ht.stepSize_pos n).le ((5 : ℝ) / 2)))
  rw [hy_eq]
  calc lpNorm P 2 (fun ω ↦ vec2 (A ω) (B ω))
      ≤ lpNorm P 2 A + lpNorm P 2 B := htri
    _ ≤ (constC6LamRep d 2 γ u M lam h_n + constC6LamRep d 2 γ u M (etaVal γ lam) h_n) *
          (√(d : ℝ) * h_n ^ ((5 : ℝ) / 2)) := by
        linarith
    _ ≤ constC6Rep d γ u M h_n * (√(d : ℝ) * h_n ^ ((5 : ℝ) / 2)) := hmul
    _ = constC6Rep d γ u M h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by ring

/-- **First-order local coordinate estimate (`thm:first_local_estimate_y`, regular conditional
kernel `L_2^n` form)**. -/
theorem condKernelLpNorm_first_local_estimate_y {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ γ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    let h_n := stepSize t n
    ∀ᵐ ω ∂P,
      let Q := ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω
      lpNorm Q 2 (fun ω' ↦ yPrimeErr hf γ u t lam (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) ≤
        constC6Rep d γ u M h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
  let h_n := stepSize t n
  have hη_le : etaVal γ lam ≤ γ := by rw [etaVal_def]; linarith
  obtain ⟨B, hB_bd, hae⟩ := exists_condKernel_step_data hW hf γ u ht hz₀ (Or.inl rfl) hz₀_mem n
  filter_upwards [hae] with ω ⟨hB_Q, hHK_Q, hHK_le, hSB_Q, hSB_le⟩
  let Q := ProbabilityTheory.condExpKernel P (ℱ (t n).toNNReal) ω
  have hA_le := lpNorm_first_local_estimate_of_measure hW hf hγ hu hlam ht hz₀ (Or.inl rfl) n
    Q hB_Q hB_bd hHK_Q hHK_le hSB_Q hSB_le
  have hB_le := lpNorm_first_local_estimate_of_measure hW hf hγ hu hη_le ht hz₀ (Or.inl rfl) n
    Q hB_Q hB_bd hHK_Q hHK_le hSB_Q hSB_le
  have hm_u : StronglyMeasurable
      (fun ω' ↦ uldFlow γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1))) :=
    stronglyMeasurable_uldFlow_nonneg hW hf γ u hz₀ (ht.nonneg (n + 1))
  have hm_ux : StronglyMeasurable
      (fun ω' ↦ uldX γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1))) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable hm_u
  have hm_uv : StronglyMeasurable
      (fun ω' ↦ uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1))) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hm_u
  have hm_p : StronglyMeasurable
      (fun ω' ↦ primeApprox hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) :=
    (stronglyMeasurable_primeApprox hW hf γ u ht hz₀ (n + 1)).mono (ℱ.le _)
  have hm_px : StronglyMeasurable
      (fun ω' ↦ primeX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable hm_p
  have hm_pv : StronglyMeasurable
      (fun ω' ↦ primeV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hm_p
  have hQ_ux : MemLp (fun ω' ↦ uldX γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)))
      (ENNReal.ofReal 2) Q :=
    hB_Q.mono' hm_ux.aestronglyMeasurable (ae_of_all Q fun ω' ↦
      (norm_fst_le_vec2 _).trans (hB_bd (t (n + 1)) ⟨ht.le_succ n, le_rfl⟩ ω').1)
  have hQ_uv : MemLp (fun ω' ↦ uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)))
      (ENNReal.ofReal 2) Q :=
    hB_Q.mono' hm_uv.aestronglyMeasurable (ae_of_all Q fun ω' ↦
      (norm_snd_le_vec2 _).trans (hB_bd (t (n + 1)) ⟨ht.le_succ n, le_rfl⟩ ω').1)
  have hQ_px : MemLp (fun ω' ↦ primeX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1))
      (ENNReal.ofReal 2) Q :=
    hB_Q.mono' hm_px.aestronglyMeasurable (ae_of_all Q fun ω' ↦ by
      have hpx_eq : primeX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1) =
          arcX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') n (t (n + 1)) := by
        simp [primeX_def, primeApprox_succ, arcX_def]
      rw [hpx_eq]
      exact (norm_fst_le_vec2 _).trans (hB_bd (t (n + 1)) ⟨ht.le_succ n, le_rfl⟩ ω').2)
  have hQ_av : MemLp (fun ω' ↦ arcV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') n (t (n + 1)))
      (ENNReal.ofReal 2) Q := by
    have hm_av : StronglyMeasurable
        (fun ω' ↦ arcV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') n (t (n + 1))) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable
        ((stronglyMeasurable_arcFlow hW hf γ u ht hz₀ n (t (n + 1))).mono (ℱ.le _))
    exact hB_Q.mono' hm_av.aestronglyMeasurable (ae_of_all Q fun ω' ↦
      (norm_snd_le_vec2 _).trans (hB_bd (t (n + 1)) ⟨ht.le_succ n, le_rfl⟩ ω').2)
  have hSB_end : ∀ ω',
      shiftedBrownianBridge (fun τ ↦ W τ ω') (t n) (t (n + 1)) (t (n + 1)) =
        (12 : ℝ) • brownianK (fun τ ↦ W τ ω') (t n) (t (n + 1)) := fun ω' ↦ by
    have hne : t n ≠ t (n + 1) := (ht.strictMono n).ne
    have hdiv : (t (n + 1) - t n) / (t (n + 1) - t n) = 1 :=
      div_self (sub_ne_zero.mpr hne.symm)
    rw [shiftedBrownianBridge_def, brownianBridgePiecewise_self_right _ hne, zero_add, hdiv,
      mul_one]
  have hQ_pv : MemLp (fun ω' ↦ primeV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1))
      (ENNReal.ofReal 2) Q := by
    have hK_sb := (hSB_Q (t (n + 1)) ⟨ht.le_succ n, le_rfl⟩).const_smul (sigmaVal γ u)
    have hsum_eq : (fun ω' ↦ primeV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) = fun ω' ↦
        arcV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') n (t (n + 1)) +
        sigmaVal γ u •
          shiftedBrownianBridge (fun τ ↦ W τ ω') (t n) (t (n + 1)) (t (n + 1)) := by
      ext ω'
      rw [hSB_end ω', smul_smul, mul_comm (sigmaVal γ u) 12]
      simp [primeV_def, primeApprox_succ, arcV_def]
    rw [hsum_eq]
    exact hQ_av.add hK_sb
  let A : Ω → Euc d := fun ω' ↦
    (lam • primeX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1) +
        primeV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) -
      (lam • uldX γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)) +
        uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)))
  let B' : Ω → Euc d := fun ω' ↦
    (etaVal γ lam • primeX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1) +
        primeV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) -
      (etaVal γ lam • uldX γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)) +
        uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)))
  have hA_mem : MemLp A (ENNReal.ofReal 2) Q :=
    ((hQ_px.const_smul lam).add hQ_pv).sub ((hQ_ux.const_smul lam).add hQ_uv)
  have hB'_mem : MemLp B' (ENNReal.ofReal 2) Q :=
    ((hQ_px.const_smul (etaVal γ lam)).add hQ_pv).sub
      ((hQ_ux.const_smul (etaVal γ lam)).add hQ_uv)
  have hy_eq : (fun ω' ↦ yPrimeErr hf γ u t lam (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) =
      fun ω' ↦ vec2 (A ω') (B' ω') :=
    funext fun ω' ↦ yPrimeErr_succ_coord_eq hf γ u lam t (fun τ ↦ W τ ω') (z₀ ω') n
  have htri := lpNorm_vec2_le_add one_le_two hA_mem hB'_mem
  have hA_neg :
      lpNorm Q 2 A ≤ constC6LamRep d 2 γ u M lam h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
    rw [← lpNorm_neg Q 2 A]
    have hneg_eq : (fun ω' ↦ -A ω') = fun ω' ↦
        (lam • uldX γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1))) -
          (lam • primeX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1) +
            primeV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) := by
      ext ω'; simp [A]
    change lpNorm Q 2 (fun ω' ↦ -A ω') ≤ _
    rw [hneg_eq]
    exact hA_le
  have hB_neg : lpNorm Q 2 B' ≤
      constC6LamRep d 2 γ u M (etaVal γ lam) h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
    rw [← lpNorm_neg Q 2 B']
    have hneg_eq : (fun ω' ↦ -B' ω') = fun ω' ↦
        (etaVal γ lam • uldX γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1)) +
            uldV γ u f (fun τ ↦ W τ ω') (z₀ ω') (t (n + 1))) -
          (etaVal γ lam • primeX hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1) +
            primeV hf γ u t (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) := by
      ext ω'; simp [B']
    change lpNorm Q 2 (fun ω' ↦ -B' ω') ≤ _
    rw [hneg_eq]
    exact hB_le
  have hc6 := constC6LamRep_add_eta_le d (lam := lam) hγ hu hf.hM (ht.stepSize_pos n).le
  have hmul := mul_le_mul_of_nonneg_right hc6
    (mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (Real.rpow_nonneg (ht.stepSize_pos n).le ((5 : ℝ) / 2)))
  dsimp only [Q] at htri hA_neg hB_neg
  change lpNorm Q 2 (fun ω' ↦ yPrimeErr hf γ u t lam (fun τ ↦ W τ ω') (z₀ ω') (n + 1)) ≤ _
  rw [hy_eq]
  calc lpNorm Q 2 (fun ω' ↦ vec2 (A ω') (B' ω'))
      ≤ lpNorm Q 2 A + lpNorm Q 2 B' := htri
    _ ≤ (constC6LamRep d 2 γ u M lam h_n + constC6LamRep d 2 γ u M (etaVal γ lam) h_n) *
          (√(d : ℝ) * h_n ^ ((5 : ℝ) / 2)) := by
        linarith
    _ ≤ constC6Rep d γ u M h_n * (√(d : ℝ) * h_n ^ ((5 : ℝ) / 2)) := hmul
    _ = constC6Rep d γ u M h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by ring

/-- **First-order local coordinate estimate (`thm:first_local_estimate_y`, `condLpNorm` `L_2^n`
form)**. -/
theorem condLpNorm_first_local_estimate_y {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ γ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    let h_n := stepSize t n
    condLpNorm P (ℱ (t n).toNNReal) 2
      (fun ω ↦ yPrimeErr hf γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1)) ≤ᵐ[P]
      fun _ ↦ constC6Rep d γ u M h_n * √(d : ℝ) * h_n ^ ((5 : ℝ) / 2) := by
  have hmn : ℱ (t n).toNNReal ≤ mΩ := ℱ.le (t n).toNNReal
  let Y := fun ω ↦ yPrimeErr hf γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (n + 1)
  have hY_mem : MemLp Y 2 P := by
    have h := memLp_yPrimeErr hW hf γ u ht lam hz₀ one_le_two hz₀_mem (n + 1)
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hY_int : Integrable (fun ω ↦ ‖Y ω‖ ^ (2 : ℝ)) P := by
    simpa using hY_mem.integrable_norm_pow two_ne_zero
  have hker := condKernelLpNorm_first_local_estimate_y hW hf hγ hu hlam0 hlam ht hz₀ hz₀_mem n
  filter_upwards [ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hmn hY_int,
    condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) (2 : ℝ) Y, hker]
    with ω h1 h2 hk
  change condLpNorm P (ℱ (t n).toNNReal) (2 : ℝ) Y ω ≤ _
  rw [← h2, h1]
  exact hk

end FirstLocalEstimates

section FirstGlobalEstimate

/-- Geometric-series helper used in `cor:lipschitz_order` (`L1714`): for `α > 0`, `h > 0`, and `n`,
`(1 - exp (-n α h)) / (1 - exp (-α h)) * h ≤ 1 / α + h`. -/
lemma one_sub_exp_div_one_sub_exp_le {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (n : ℕ) :
    ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * h ≤ 1 / α + h := by
  have hden : 0 < 1 - Real.exp (-α * h) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hnum : 1 - Real.exp (-(n : ℝ) * α * h) ≤ 1 := by
    linarith [Real.exp_pos (-(n : ℝ) * α * h)]
  have hexp_ge : 1 + α * h ≤ Real.exp (α * h) := by
    linarith [Real.add_one_le_exp (α * h)]
  have hkey : α * h ≤ (1 + α * h) * (1 - Real.exp (-α * h)) := by
    have hmul : (1 + α * h) * Real.exp (-α * h) ≤ 1 := by
      calc (1 + α * h) * Real.exp (-α * h)
          ≤ Real.exp (α * h) * Real.exp (-α * h) :=
            mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
        _ = Real.exp (α * h + (-α * h)) := (Real.exp_add _ _).symm
        _ = Real.exp 0 := by ring_nf
        _ = 1 := Real.exp_zero
    linarith
  have hinv : h / (1 - Real.exp (-α * h)) ≤ 1 / α + h := by
    rw [div_le_iff₀ hden]
    have hmul : h ≤ (1 / α) * ((1 + α * h) * (1 - Real.exp (-α * h))) := by
      calc h = (1 / α) * (α * h) := by field_simp [hα.ne']
        _ ≤ (1 / α) * ((1 + α * h) * (1 - Real.exp (-α * h))) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
    calc h ≤ (1 / α) * ((1 + α * h) * (1 - Real.exp (-α * h))) := hmul
      _ = (1 / α + h) * (1 - Real.exp (-α * h)) := by field_simp [hα.ne']
  calc ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * h
      ≤ (1 / (1 - Real.exp (-α * h))) * h :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hden.le) hh.le
    _ = h / (1 - Real.exp (-α * h)) := by ring
    _ ≤ 1 / α + h := hinv

/-- **Constant-step first-order global estimate (`thm:const_step_low_estimate`, repaired with
`alphaValRep` and `constC6Rep`)**:
for a constant step size `h > 0` (`t k = k * h`) and `0 < alphaValRep γ u m M lam`,
`‖y_n‖_{L_2} ≤ e^{-n α^{rep} h} ‖y_0‖_{L_2} +
(1 - e^{-n α^{rep} h}) / (1 - e^{-α^{rep} h}) * C_6^{rep} √d h^{5/2}`. -/
theorem lpNorm_yErr_constGrid_low_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    {γ u lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hα : 0 < alphaValRep γ u m M lam)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let α := alphaValRep γ u m M lam
    lpNorm P 2 (fun ω ↦
        yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) ≤
      Real.exp (-(n : ℝ) * α * h) *
        lpNorm P 2 (fun ω ↦ yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) 0) +
      ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
        constC6Rep d γ u M h * √(d : ℝ) * h ^ ((5 : ℝ) / 2) := by
  intro hf1 α
  have hP := hW.isProbabilityMeasure
  let t := constGrid h
  have ht : IsTimeGrid t := isTimeGrid_constGrid hh
  have hlam_le : lam ≤ γ := by linarith
  let B := constC6Rep d γ u M h * √(d : ℝ) * h ^ ((5 : ℝ) / 2)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (constC6Rep_nonneg d hγ hu hf.hM hh.le) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hh.le _)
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
    have hloc := lpNorm_first_local_estimate_y hW hf1 hγ hu hlam0 hlam_le ht hz₀ hz₀_mem k
    have hcon := lpNorm_yTildeErr_succ_le hW hf hu hlam0 hlam ht hz₀ hzTilde₀ hz₀_mem
      hzTilde₀_mem k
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
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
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

/-- Helper for initial velocity-matched error norm (`cor:lipschitz_order`, `L1719–1723`):
when `zTilde₀ 1 = z₀ 1`,
`‖yErr ... 0‖_{L_2} = √(lam ^ 2 + (γ - lam) ^ 2) * ‖zTilde₀ 0 - z₀ 0‖_{L_2}`. -/
lemma lpNorm_yErr_zero_of_vel_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f) (γ u lam : ℝ) (t : ℕ → ℝ)
    (ht0 : t 0 = 0) (W : ℝ → Ω → Euc d) {z₀ zTilde₀ : Ω → Euc2 d}
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) :
    lpNorm P 2 (fun ω ↦
        yErr hf γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) 0) =
      √(lam ^ 2 + (γ - lam) ^ 2) * lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) := by
  have hnorm_sq : ∀ ω, ‖yErr hf γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) 0‖ ^ 2 =
      (lam ^ 2 + (γ - lam) ^ 2) * ‖zTilde₀ ω 0 - z₀ ω 0‖ ^ 2 := fun ω ↦ by
    have hy0 : yErr hf γ u t lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) 0 =
        coordTransform γ lam (zTilde₀ ω - z₀ ω) := by
      simp [yErr_def, shiftedApprox_zero, uldFlow_zero, ht0]
    rw [hy0, coordTransform_def, norm_vec2_sq]
    have h1 : lam • (zTilde₀ ω - z₀ ω) 0 + (zTilde₀ ω - z₀ ω) 1 =
        lam • (zTilde₀ ω 0 - z₀ ω 0) := by
      have : (zTilde₀ ω - z₀ ω) 1 = 0 := by simp [hvel ω]
      simp [this]
    have h2 : etaVal γ lam • (zTilde₀ ω - z₀ ω) 0 + (zTilde₀ ω - z₀ ω) 1 =
        (γ - lam) • (zTilde₀ ω 0 - z₀ ω 0) := by
      have : (zTilde₀ ω - z₀ ω) 1 = 0 := by simp [hvel ω]
      simp [this, etaVal_def]
    rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  rw [lpNorm_eq_sqrt_integral, lpNorm_eq_sqrt_integral]
  simp_rw [hnorm_sq, integral_const_mul,
    Real.sqrt_mul (by positivity : 0 ≤ lam ^ 2 + (γ - lam) ^ 2)]

/-- **Lipschitz-gradient convergence order (`cor:lipschitz_order`, repaired)**: global
`O(√d h^{3/2})` `L_2` error estimate for the shifted ODE under standard `C^2` strongly convex +
Lipschitz-gradient assumptions when initial velocities match (`\widetilde{v}_0 = v_0`). -/
theorem lpNorm_yErr_constGrid_low_order_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    {γ u lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hh : 0 < h) (hα : 0 < alphaValRep γ u m M lam)
    {z₀ zTilde₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P)
    (hvel : ∀ ω, zTilde₀ ω 1 = z₀ ω 1) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let α := alphaValRep γ u m M lam
    lpNorm P 2 (fun ω ↦
        yErr hf1 γ u (constGrid h) lam (fun τ ↦ W τ ω) (z₀ ω) (zTilde₀ ω) n) ≤
      √(lam ^ 2 + (γ - lam) ^ 2) * Real.exp (-(n : ℝ) * α * h) *
        lpNorm P 2 (fun ω ↦ zTilde₀ ω 0 - z₀ ω 0) +
      (1 / α + h) * constC6Rep d γ u M h * √(d : ℝ) * h ^ ((3 : ℝ) / 2) := by
  intro hf1 α
  have hmain := lpNorm_yErr_constGrid_low_le hW hf hγ hu hlam0 hlam hh hα hz₀ hzTilde₀
    hz₀_mem hzTilde₀_mem n
  have hy0 := lpNorm_yErr_zero_of_vel_eq hf1 γ u lam (constGrid h) (P := P)
    (by simp [constGrid_def]) (fun r ω ↦ W r ω) hvel
  have hgeom := one_sub_exp_div_one_sub_exp_le hα hh n
  have hc6_nn : 0 ≤ constC6Rep d γ u M h * √(d : ℝ) :=
    mul_nonneg (constC6Rep_nonneg d hγ hu hf.hM hh.le) (Real.sqrt_nonneg _)
  have hh52 : h ^ ((5 : ℝ) / 2) = h * h ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hh.le] <;> norm_num
  have hterm : ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
        constC6Rep d γ u M h * √(d : ℝ) * h ^ ((5 : ℝ) / 2) ≤
      (1 / α + h) * constC6Rep d γ u M h * √(d : ℝ) * h ^ ((3 : ℝ) / 2) := by
    rw [hh52]
    calc ((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) *
          constC6Rep d γ u M h * √(d : ℝ) * (h * h ^ ((3 : ℝ) / 2))
        = (((1 - Real.exp (-(n : ℝ) * α * h)) / (1 - Real.exp (-α * h))) * h) *
            (constC6Rep d γ u M h * √(d : ℝ) * h ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ (1 / α + h) * (constC6Rep d γ u M h * √(d : ℝ) * h ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hgeom (mul_nonneg hc6_nn (Real.rpow_nonneg hh.le _))
      _ = (1 / α + h) * constC6Rep d γ u M h * √(d : ℝ) * h ^ ((3 : ℝ) / 2) := by ring
  dsimp only [hf1, α] at hmain ⊢
  rw [hy0] at hmain
  linarith

/-- Repaired leading condition-number asymptotic constant `c_1^{(0), rep}` (`L759`):
replaces `max ((γ - lam)^2 - u * M) (u * m - lam^2)` with
`min ((γ - lam)^2 - u * M) (u * m - lam^2)` matching `alphaValRep`. -/
noncomputable def constLeadC1Rep (γ u m M lam : ℝ) : ℝ :=
  2 * sigmaVal γ u * u * M * (√2 / 3 + (√10 + √15) / 15) /
    min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2)

lemma constLeadC1Rep_eq (d : ℕ) {γ u m M lam : ℝ} (hlam : 2 * lam < γ)
    (hmin : min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) ≠ 0) :
    (√2 / (γ - 2 * lam)) * (1 / alphaValRep γ u m M lam) * constC6Rep d γ u M 0 =
      constLeadC1Rep γ u m M lam := by
  have h2lam : γ - 2 * lam ≠ 0 := by intro h; linarith
  have hc6 : constC6Rep d γ u M 0 =
      u * M * (sigmaVal γ u * ((2 / 3) * (1 + √5 / 5) + √30 / 15)) := by
    simp only [constC6Rep, constC3_def, constC2_def, constCB_def, constCK_def, constC_two,
      mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero, mul_one]
    ring
  have hsqrt10 : √2 * √5 = √10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsqrt15 : √2 * √30 = 2 * √15 := by
    rw [← Real.sqrt_mul (by norm_num)]
    calc √(2 * 30) = √(2 ^ 2 * 15) := by norm_num
      _ = 2 * √15 := by rw [Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  have hfac : √2 * ((2 / 3 : ℝ) * (1 + √5 / 5) + √30 / 15) =
      2 * (√2 / 3 + (√10 + √15) / 15) := by
    linear_combination (2 / 15 : ℝ) * hsqrt10 + (1 / 15 : ℝ) * hsqrt15
  rw [hc6, alphaValRep_def, constLeadC1Rep]
  calc (√2 / (γ - 2 * lam)) *
          (1 / (min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) / (γ - 2 * lam))) *
          (u * M * (sigmaVal γ u * ((2 / 3) * (1 + √5 / 5) + √30 / 15)))
      = sigmaVal γ u * u * M * (√2 * ((2 / 3) * (1 + √5 / 5) + √30 / 15)) /
          min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) := by
        field_simp [h2lam, hmin]
    _ = 2 * sigmaVal γ u * u * M * (√2 / 3 + (√10 + √15) / 15) /
          min ((γ - lam) ^ 2 - u * M) (u * m - lam ^ 2) := by
        rw [hfac]; ring

end FirstGlobalEstimate

end Papers.arxiv_2101_03446

