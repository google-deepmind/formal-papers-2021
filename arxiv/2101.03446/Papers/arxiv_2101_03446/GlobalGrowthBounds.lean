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

public import Papers.arxiv_2101_03446.FirstOrderGlobal
public import Papers.arxiv_2101_03446.StationaryGibbs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Global Energy and Local Step Growth Bounds (`thm:global_bounds` and `thm:growth_bounds`)

Formalizes the stationary global `L_p` bounds on `\wv_t` (`thm:global_bounds`, `eq:global_wv_bound`)
and the local step growth estimates (`thm:growth_bounds`) for the true underdamped Langevin
diffusion `(x_t, v_t)` and the shifted ODE arc `(\wx_t, \wv_t)` on `[t_n, t_{n+1}]`:

* `lpNorm_arcV_le_of_hasLaw_uldGibbs_filtered`:
  `‖\wv_r‖_{L_p} ≤ C_{|\wv|}^{rep}(p) √d` for `p ∈ {2, 4, 8}` (`eq:global_wv_bound`).
* `lpNorm_uldX_sub_le_filtered` (`eq:growth_bounds_x`, `p ∈ {2, 4, 8}`).
* `lpNorm_arcX_sub_le_filtered` (`eq:growth_bounds_wx`, `p ∈ {2, 4, 8}`).
* `lpNorm_uldV_sub_le_filtered` (`eq:growth_bounds_v`, `p ∈ {2, 4}`).
* `lpNorm_arcV_sub_le_filtered` (`eq:growth_bounds_wv`, `p ∈ {2, 4}`,
  repaired with `constCWVRep` using `constC4Rep`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section GlobalAndGrowthBounds

private lemma indep_of_stronglyMeasurable_zero {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {Z₀ : Ω → Euc2 d} (hZ₀ : StronglyMeasurable[ℱ 0] Z₀) :
    IndepFun Z₀ (fun a (s : ℝ≥0) ↦ W s a) P := by
  have hshift := (hW.indepFun_comp_shift 0 measurable_id hZ₀.measurable).symm
  refine hshift.congr Filter.EventuallyEq.rfl (.of_forall fun a ↦ ?_)
  ext s
  simp [hW.init_zero a]

lemma constCAbsV_nonneg (d p : ℕ) {u : ℝ} : 0 ≤ constCAbsV d p u := by
  rw [constCAbsV_def]
  exact mul_nonneg (constC_nonneg d p) (Real.sqrt_nonneg u)

lemma constCAbsWVRep_nonneg (d p : ℕ) {γ u M h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hh : 0 ≤ h) :
    0 ≤ constCAbsWVRep d p γ u M h := by
  rw [constCAbsWVRep_def]
  exact add_nonneg (constCAbsV_nonneg d p)
    (mul_nonneg (constC4Rep_nonneg d p hγ hu hM hh) (Real.sqrt_nonneg h))

lemma constCX_nonneg (d p : ℕ) {u : ℝ} : 0 ≤ constCX d p u := by
  rw [constCX_def]
  exact mul_nonneg (constC_nonneg d p) (Real.sqrt_nonneg u)

lemma constCWX_nonneg (d p : ℕ) {γ u M h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh : 0 ≤ h) :
    0 ≤ constCWX d p γ u M h := by
  rw [constCWX_def]
  exact add_nonneg (constCX_nonneg d p)
    (mul_nonneg (constC3_nonneg d p hγ hu hM hh) (Real.sqrt_nonneg h))

lemma constCV_nonneg (d p : ℕ) {γ u M h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (_hM : 0 ≤ M)
    (_hh : 0 ≤ h) :
    0 ≤ constCV d p γ u M h := by
  rw [constCV_def]
  have hC2 := constC_nonneg d 2
  have hCp := constC_nonneg d p
  have hCV2 := constCAbsV_nonneg d 2 (u := u)
  have hCVp := constCAbsV_nonneg d p (u := u)
  have hσ := sigmaVal_nonneg γ u
  split_ifs <;> positivity

lemma constCWVRep_nonneg (d p : ℕ) {γ u M h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hh : 0 ≤ h) :
    0 ≤ constCWVRep d p γ u M h := by
  rw [constCWVRep_def]
  exact add_nonneg (constCV_nonneg d p hγ hu hM hh) (constC4Rep_nonneg d p hγ hu hM hh)

/-- Measurability helper: `memLp_z₀` from `HasLaw z₀ (uldGibbs u f) P` for all `p ≥ 1`. -/
lemma memLp_of_hasLaw_uldGibbs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M u p : ℝ} (hu : 0 < u) {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {z₀ : Ω → Euc2 d}
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) :
    MemLp z₀ (ENNReal.ofReal p) P :=
  (memLp_init_of_hasLaw_uldGibbs hu hf hz₀_law (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top).1

/-- **Global energy bound for `\wv_r` (`thm:global_bounds`, `eq:global_wv_bound`, repaired with
`constCAbsWVRep`)**: for stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `n ≥ 0`,
`r ∈ [t_n, t_{n+1}]`, and `p ∈ {2, 4, 8}`, `‖\wv_r‖_{L_p} ≤ C_{|\wv|}^{rep}(p) √d`. -/
theorem lpNorm_arcV_le_of_hasLaw_uldGibbs_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc (t n) (t (n + 1))) :
    let h_n := stepSize t n
    lpNorm P p (fun ω ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
      constCAbsWVRep d p γ u M h_n * √(d : ℝ) := by
  intro h_n
  have hP := hW.isProbabilityMeasure
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hz₀_mem := memLp_of_hasLaw_uldGibbs (p := (p : ℝ)) hu hf hz₀_law
  have hv_mem : MemLp (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) (ENNReal.ofReal p) P :=
    memLp_uldV_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
      ⟨(ht.nonneg n).trans hr.1, hr.2⟩ hz₀_mem
  have hwv_mem : MemLp (fun ω ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r)
      (ENNReal.ofReal p) P :=
    memLp_arcV hW hf γ u ht hz₀ hp_ge hz₀_mem n r
  have heq : (fun ω ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) = fun ω ↦
      uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r +
        (arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) :=
    funext fun _ ↦ (add_sub_cancel _ _).symm
  have htri := lpNorm_add_le hp_ge hv_mem (hwv_mem.sub hv_mem)
  have hneg : lpNorm P p (fun ω ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
      uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) =
      lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) := by
    rw [← lpNorm_neg P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
      arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r)]
    congr 1; funext ω; simp
  have hv_eq := lpNorm_uldV_eq_filtered hγ hu hf hW hz₀ hz₀_law ((ht.nonneg n).trans hr.1) hp
  obtain ⟨_, _, hC4⟩ := lpNorm_inside_estimate hW hf hγ.le hu.le ht hz₀ hp hz₀_mem n
  have hr_bd := hC4 r hr
  have hsqrt_le : √(r - t n) ≤ √h_n := Real.sqrt_le_sqrt (sub_le_sub_right hr.2 (t n))
  have hc4_nn : 0 ≤ constC4Rep d p γ u M h_n * √(d : ℝ) :=
    mul_nonneg (constC4Rep_nonneg d p hγ.le hu.le hf.hM (ht.stepSize_pos n).le)
      (Real.sqrt_nonneg _)
  have h2 : lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) ≤
      constC4Rep d p γ u M h_n * √(d : ℝ) * √h_n :=
    hr_bd.trans (mul_le_mul_of_nonneg_left hsqrt_le hc4_nn)
  rw [heq]
  calc lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r +
          (arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r))
      ≤ lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) +
          lpNorm P p (fun ω ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) := htri
    _ = constCAbsV d p u * √(d : ℝ) +
          lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
            arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) := by rw [hv_eq, hneg]
    _ ≤ constCAbsV d p u * √(d : ℝ) + constC4Rep d p γ u M h_n * √(d : ℝ) * √h_n := by linarith
    _ = constCAbsWVRep d p γ u M h_n * √(d : ℝ) := by simp only [constCAbsWVRep_def]; ring

/-- **Local position growth bound for `x_r` (`thm:growth_bounds`, `eq:growth_bounds_x`)**:
for stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `r ∈ [t_n, t_{n+1}]`, and `p ∈ {2, 4, 8}`,
`‖x_r - x_{t_n}‖_{L_p} ≤ C_x(p) √d (r - t_n)`. -/
theorem lpNorm_uldX_sub_le_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc (t n) (t (n + 1))) :
    lpNorm P p (fun ω ↦
        uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r - uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) ≤
      constCX d p u * √(d : ℝ) * (r - t n) := by
  have hP := hW.isProbabilityMeasure
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hz₀_mem := memLp_of_hasLaw_uldGibbs (p := (p : ℝ)) hu hf hz₀_law
  have heq : (fun ω ↦
        uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r - uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) =
      fun ω ↦ ∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s :=
    funext fun ω ↦ uldX_sub_eq_integral hf γ u (hW.continuous_path ω) (z₀ ω) (t n) r
  have hu_unc := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable
    (stronglyMeasurable_uncurry_uldFlow hW hf γ u hz₀)
  let gv : ℝ → Ω → Euc d := fun s ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)
  have hgv_eq : ∀ s ∈ Icc (t n) r, ∀ ω,
      gv s ω = uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s := fun s hs ω ↦ by
    dsimp [gv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf γ u ht hz₀ hp_ge hz₀_mem n
  have hgv_bd : ∀ s ∈ Icc (t n) r, ∀ ω, ‖gv s ω‖ ≤ B ω := fun s hs ω ↦
    (norm_snd_le_vec2 _).trans (by
      change ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)‖ ≤ B ω
      rw [max_eq_right ((ht.nonneg n).trans hs.1)]
      exact (hB_bd s ⟨hs.1, hs.2.trans hr.2⟩ ω).1)
  have hgv_cont : ∀ ω, ContinuousOn (fun s ↦ gv s ω) (Icc (t n) r) := fun ω ↦
    ((continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).continuousOn
  have hgv_mem : ∀ s ∈ Icc (t n) r, MemLp (gv s) (ENNReal.ofReal p) P := fun s hs ↦
    (memLp_uldV_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
      ⟨(ht.nonneg n).trans hs.1, hs.2.trans hr.2⟩ hz₀_mem).ae_eq
      (ae_of_all P fun ω ↦ (hgv_eq s hs ω).symm)
  obtain ⟨_, hMink⟩ := memLp_and_lpNorm_intervalIntegral_le hr.1 ⟨hr.1, le_rfl⟩ hp_ge hu_unc
    hgv_cont hgv_mem hB_mem hgv_bd
  have hint_congr : (fun ω ↦ ∫ s in (t n)..r, gv s ω) =
      fun ω ↦ ∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s :=
    funext fun ω ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs
      exact hgv_eq s hs ω
  have hrhs_congr : (∫ s in (t n)..r, lpNorm P p (gv s)) =
      ∫ s in (t n)..r, constCX d p u * √(d : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    have hpt : gv s = fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s :=
      funext (hgv_eq s hs)
    rw [hpt, lpNorm_uldV_eq_filtered hγ hu hf hW hz₀ hz₀_law ((ht.nonneg n).trans hs.1) hp]
    rfl
  rw [heq, ← hint_congr]
  calc lpNorm P p (fun ω ↦ ∫ s in (t n)..r, gv s ω)
      ≤ ∫ s in (t n)..r, lpNorm P p (gv s) := hMink
    _ = ∫ s in (t n)..r, constCX d p u * √(d : ℝ) := hrhs_congr
    _ = (r - t n) * (constCX d p u * √(d : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = constCX d p u * √(d : ℝ) * (r - t n) := by ring

/-- **Local position growth bound for `\wx_r` (`thm:growth_bounds`, `eq:growth_bounds_wx`)**:
for stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `r ∈ [t_n, t_{n+1}]`, and `p ∈ {2, 4, 8}`,
`‖\wx_r - x_{t_n}‖_{L_p} ≤ C_{\wx}(p) √d (r - t_n)`. -/
theorem lpNorm_arcX_sub_le_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc (t n) (t (n + 1))) :
    let h_n := stepSize t n
    lpNorm P p (fun ω ↦
        arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r - uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) ≤
      constCWX d p γ u M h_n * √(d : ℝ) * (r - t n) := by
  intro h_n
  have hP := hW.isProbabilityMeasure
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hz₀_mem := memLp_of_hasLaw_uldGibbs (p := (p : ℝ)) hu hf hz₀_law
  have hx_m := memLp_uldX_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
    ⟨(ht.nonneg n).trans hr.1, hr.2⟩ hz₀_mem
  have hx0_m := memLp_uldX_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
    ⟨ht.nonneg n, ht.le_succ n⟩ hz₀_mem
  have hwx_m := memLp_arcX hW hf γ u ht hz₀ hp_ge hz₀_mem n r
  have heq : (fun ω ↦ arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
        uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) =
      fun ω ↦ (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) +
        (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
          uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r) := by
    funext _; abel_nf
  have htri := lpNorm_add_le hp_ge (hx_m.sub hx0_m) (hwx_m.sub hx_m)
  have hneg : lpNorm P p (fun ω ↦ arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
      uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r) =
      lpNorm P p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) := by
    rw [← lpNorm_neg P p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
      arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r)]
    congr 1; funext ω; simp
  have hx_bd := lpNorm_uldX_sub_le_filtered hW hγ hu hf ht hz₀ hz₀_law hp n hr
  obtain ⟨_, hC3, _⟩ := lpNorm_inside_estimate hW hf hγ.le hu.le ht hz₀ hp hz₀_mem n
  have hwx_bd := hC3 r hr
  rw [heq]
  calc lpNorm P p (fun ω ↦ (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) +
          (arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r))
      ≤ lpNorm P p (fun ω ↦ uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) +
          lpNorm P p (fun ω ↦ arcX hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) r) := htri
    _ ≤ constCX d p u * √(d : ℝ) * (r - t n) +
          constC3 d p γ u M h_n * √(d : ℝ) * √h_n * (r - t n) := by
        rw [hneg]; linarith
    _ = constCWX d p γ u M h_n * √(d : ℝ) * (r - t n) := by simp only [constCWX_def]; ring

/-- **Local velocity growth bound for `v_r` (`thm:growth_bounds`, `eq:growth_bounds_v`)**:
for stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `r ∈ [t_n, t_{n+1}]`, and `p ∈ {2, 4}`,
`‖v_r - v_{t_n}‖_{L_p} ≤ C_v(p) √d √(r - t_n)`. -/
theorem lpNorm_uldV_sub_le_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) {p : ℕ} (hp : p = 2 ∨ p = 4)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc (t n) (t (n + 1))) :
    let h_n := stepSize t n
    lpNorm P p (fun ω ↦
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) ≤
      constCV d p γ u M h_n * √(d : ℝ) * √(r - t n) := by
  intro h_n
  have hP := hW.isProbabilityMeasure
  have hM : 0 ≤ M := hf.hM
  have hp8 : p = 2 ∨ p = 4 ∨ p = 8 := hp.imp id Or.inl
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hz₀_mem := memLp_of_hasLaw_uldGibbs (p := (p : ℝ)) hu hf hz₀_law
  have heq : (fun ω ↦
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) =
      fun ω ↦ (-γ) • (∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) +
        ((-u) • (∫ s in (t n)..r, gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)) +
          sigmaVal γ u • (W r ω - W (t n) ω)) := by
    funext ω
    have h1 := uldV_sub_eq_integral hf γ u (hW.continuous_path ω) (z₀ ω) (t n) r
    rw [h1]
    simp only [neg_smul]
    abel_nf
  obtain ⟨B, hB_mem, hB_bd⟩ := exists_step_lp_envelope hW hf γ u ht hz₀ hp_ge hz₀_mem n
  have hu_unc := stronglyMeasurable_uncurry_uldFlow hW hf γ u hz₀
  have hv_unc := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable hu_unc
  have hx_unc := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable hu_unc
  have hg_unc := hf.lipschitzWith_gradient.continuous.comp_stronglyMeasurable hx_unc
  let gv : ℝ → Ω → Euc d := fun s ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)
  let gg : ℝ → Ω → Euc d := fun s ω ↦ gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s))
  have hgv_eq : ∀ s ∈ Icc (t n) r, ∀ ω,
      gv s ω = uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s := fun s hs ω ↦ by
    dsimp [gv]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  have hgg_eq : ∀ s ∈ Icc (t n) r, ∀ ω,
      gg s ω = gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s) := fun s hs ω ↦ by
    dsimp [gg]; rw [max_eq_right ((ht.nonneg n).trans hs.1)]
  have hgv_bd : ∀ s ∈ Icc (t n) r, ∀ ω, ‖gv s ω‖ ≤ B ω := fun s hs ω ↦
    (norm_snd_le_vec2 _).trans (by
      change ‖uldFlow γ u f (fun τ ↦ W τ ω) (z₀ ω) (max 0 s)‖ ≤ B ω
      rw [max_eq_right ((ht.nonneg n).trans hs.1)]
      exact (hB_bd s ⟨hs.1, hs.2.trans hr.2⟩ ω).1)
  let Bg : Ω → ℝ := fun ω ↦ ‖gradient f 0‖ + M * B ω
  have hBg_mem : MemLp Bg (ENNReal.ofReal p) P :=
    (memLp_const ‖gradient f 0‖).add (hB_mem.const_mul M)
  have hgg_bd : ∀ s ∈ Icc (t n) r, ∀ ω, ‖gg s ω‖ ≤ Bg ω := fun s hs ω ↦ by
    rw [hgg_eq s hs ω]
    have hx_bd : ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s‖ ≤ B ω :=
      (norm_fst_le_vec2 _).trans (hB_bd s ⟨hs.1, hs.2.trans hr.2⟩ ω).1
    calc ‖gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)‖
        ≤ ‖gradient f 0‖ + M * ‖uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s‖ :=
          hf.norm_gradient_le_linear _
      _ ≤ ‖gradient f 0‖ + M * B ω := add_le_add_right (mul_le_mul_of_nonneg_left hx_bd hM) _
  have hgv_cont : ∀ ω, ContinuousOn (fun s ↦ gv s ω) (Icc (t n) r) := fun ω ↦
    ((continuous_uldV hf γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id)).continuousOn
  have hgg_cont : ∀ ω, ContinuousOn (fun s ↦ gg s ω) (Icc (t n) r) := fun ω ↦
    (hf.lipschitzWith_gradient.continuous.comp
      ((continuous_uldX hf γ u (hW.continuous_path ω) (z₀ ω)).comp
        (continuous_const.max continuous_id))).continuousOn
  have hgv_mem : ∀ s ∈ Icc (t n) r, MemLp (gv s) (ENNReal.ofReal p) P := fun s hs ↦
    (memLp_uldV_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
      ⟨(ht.nonneg n).trans hs.1, hs.2.trans hr.2⟩ hz₀_mem).ae_eq
      (ae_of_all P fun ω ↦ (hgv_eq s hs ω).symm)
  have hgg_mem : ∀ s ∈ Icc (t n) r, MemLp (gg s) (ENNReal.ofReal p) P := fun s hs ↦
    hBg_mem.mono'
      (hg_unc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ hgg_bd s hs ω)
  obtain ⟨hIv_mem, hIv_mink⟩ := memLp_and_lpNorm_intervalIntegral_le hr.1 ⟨hr.1, le_rfl⟩ hp_ge
    hv_unc hgv_cont hgv_mem hB_mem hgv_bd
  obtain ⟨hIg_mem, hIg_mink⟩ := memLp_and_lpNorm_intervalIntegral_le hr.1 ⟨hr.1, le_rfl⟩ hp_ge
    hg_unc hgg_cont hgg_mem hBg_mem hgg_bd
  have hW_law := hW.toIsStandardBrownianVec.hasLaw_sub (ht.nonneg n) hr.1
  have hW_mem : MemLp (fun ω ↦ W r ω - W (t n) ω) (ENNReal.ofReal p) P :=
    hW_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hv_int_eq : (fun ω ↦ ∫ s in (t n)..r, gv s ω) =
      fun ω ↦ ∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s := funext fun ω ↦
    intervalIntegral.integral_congr fun s hs ↦
      hgv_eq s (by rw [uIcc_of_le hr.1] at hs; exact hs) ω
  have hg_int_eq : (fun ω ↦ ∫ s in (t n)..r, gg s ω) =
      fun ω ↦ ∫ s in (t n)..r, gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s) :=
    funext fun ω ↦ intervalIntegral.integral_congr fun s hs ↦
      hgg_eq s (by rw [uIcc_of_le hr.1] at hs; exact hs) ω
  have hIv_mem' : MemLp (fun ω ↦ ∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s)
      (ENNReal.ofReal p) P := hv_int_eq ▸ hIv_mem
  have hIg_mem' : MemLp
      (fun ω ↦ ∫ s in (t n)..r, gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s))
      (ENNReal.ofReal p) P := hg_int_eq ▸ hIg_mem
  have htri1 := lpNorm_add_le hp_ge (hIv_mem'.const_smul (-γ))
    ((hIg_mem'.const_smul (-u)).add (hW_mem.const_smul (sigmaVal γ u)))
  have htri2 := lpNorm_add_le hp_ge (hIg_mem'.const_smul (-u)) (hW_mem.const_smul (sigmaVal γ u))
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp_ge
  have hIv_bd : lpNorm P p (fun ω ↦ ∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) ≤
      constCAbsV d p u * √(d : ℝ) * (r - t n) := by
    rw [← hv_int_eq]
    have hrhs : (∫ s in (t n)..r, lpNorm P p (gv s)) =
        ∫ s in (t n)..r, constCAbsV d p u * √(d : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      have hpt : gv s = fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s := funext (hgv_eq s hs)
      rw [hpt, lpNorm_uldV_eq_filtered hγ hu hf hW hz₀ hz₀_law ((ht.nonneg n).trans hs.1) hp8]
    calc lpNorm P p (fun ω ↦ ∫ s in (t n)..r, gv s ω)
        ≤ ∫ s in (t n)..r, lpNorm P p (gv s) := hIv_mink
      _ = ∫ s in (t n)..r, constCAbsV d p u * √(d : ℝ) := hrhs
      _ = (r - t n) * (constCAbsV d p u * √(d : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = constCAbsV d p u * √(d : ℝ) * (r - t n) := by ring
  have hW_bd : lpNorm P p (fun ω ↦ W r ω - W (t n) ω) ≤ constC d p * √(d : ℝ) * √(r - t n) := by
    have hlaw : HasLaw (fun ω ↦ W r ω - W (t n) ω)
        (multivariateGaussian 0 ((((r - t n) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)))) P := by
      simpa [NNReal.coe_mk] using hW_law
    rcases hp with rfl | rfl
    · have hm := lpNorm_multivariateGaussian_scale (sub_nonneg.mpr hr.1) hlaw (Or.inl rfl)
      linarith [hm]
    · have hm := lpNorm_multivariateGaussian_scale (sub_nonneg.mpr hr.1) hlaw (Or.inr (Or.inl rfl))
      linarith [hm]
  have hrt_nn : 0 ≤ r - t n := sub_nonneg.mpr hr.1
  have hsqrt_le : √(r - t n) ≤ √h_n := Real.sqrt_le_sqrt (sub_le_sub_right hr.2 (t n))
  have hrt_eq : r - t n = √(r - t n) * √(r - t n) := (Real.mul_self_sqrt hrt_nn).symm
  have hrt_le : r - t n ≤ √h_n * √(r - t n) := by
    calc r - t n = √(r - t n) * √(r - t n) := hrt_eq
      _ ≤ √h_n * √(r - t n) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (r - t n))
  have hIg_bd : u * lpNorm P p
        (fun ω ↦ ∫ s in (t n)..r, gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)) ≤
      (if p = 2 then u * √M else (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M) * √(d : ℝ) * (r - t n) := by
    rw [← hg_int_eq]
    have hmink_mul : u * lpNorm P p (fun ω ↦ ∫ s in (t n)..r, gg s ω) ≤
        u * ∫ s in (t n)..r, lpNorm P p (gg s) :=
      mul_le_mul_of_nonneg_left hIg_mink hu.le
    rcases hp with rfl | rfl
    · have h2_eq : ∀ s ∈ Icc (t n) r, lpNorm P 2 (gg s) ≤ √(M * (d : ℝ)) := fun s hs ↦ by
        have hpt : gg s = fun ω ↦ gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s) :=
          funext (hgg_eq s hs)
        rw [hpt]
        exact lpNorm_grad_uldX_two_le_filtered hγ hu hf hW hz₀ hz₀_law
          ((ht.nonneg n).trans hs.1)
      have h_int_cont : ContinuousOn (fun s ↦ lpNorm P 2 (gg s)) (Icc (t n) r) :=
        continuousOn_lpNorm_of_dominated hr.1 one_le_two hgg_cont
          (fun s hs ↦ (hgg_mem s hs).aestronglyMeasurable) hBg_mem hgg_bd
      have hmono := intervalIntegral.integral_mono_on hr.1
        (h_int_cont.intervalIntegrable_of_Icc hr.1) (intervalIntegrable_const (μ := volume)) h2_eq
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hsq : √(M * (d : ℝ)) = √M * √(d : ℝ) := Real.sqrt_mul hM _
      simp only [ite_true]
      calc u * lpNorm P (↑2) (fun ω ↦ ∫ s in (t n)..r, gg s ω)
          ≤ u * ((r - t n) * √(M * (d : ℝ))) :=
            hmink_mul.trans (mul_le_mul_of_nonneg_left hmono hu.le)
        _ = u * √M * √(d : ℝ) * (r - t n) := by rw [hsq]; ring
    · have h4_eq : ∀ s ∈ Icc (t n) r,
          lpNorm P 4 (gg s) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) * √(M * (d : ℝ)) := fun s hs ↦ by
        have hpt : gg s = fun ω ↦ gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s) :=
          funext (hgg_eq s hs)
        rw [hpt]
        exact lpNorm_grad_uldX_four_le_filtered hγ hu hf hW hz₀ hz₀_law
          ((ht.nonneg n).trans hs.1)
      have h_int_cont : ContinuousOn (fun s ↦ lpNorm P 4 (gg s)) (Icc (t n) r) :=
        continuousOn_lpNorm_of_dominated hr.1 (by norm_num) hgg_cont
          (fun s hs ↦ (hgg_mem s hs).aestronglyMeasurable) hBg_mem hgg_bd
      have hmono := intervalIntegral.integral_mono_on hr.1
        (h_int_cont.intervalIntegrable_of_Icc hr.1) (intervalIntegrable_const (μ := volume)) h4_eq
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hsq : √(M * (d : ℝ)) = √M * √(d : ℝ) := Real.sqrt_mul hM _
      have h42 : (4 : ℕ) ≠ 2 := by decide
      simp only [h42, ite_false]
      calc u * lpNorm P (↑4) (fun ω ↦ ∫ s in (t n)..r, gg s ω)
          ≤ u * ((r - t n) * ((3 : ℝ) ^ ((1 : ℝ) / 4) * √(M * (d : ℝ)))) :=
            hmink_mul.trans (mul_le_mul_of_nonneg_left hmono hu.le)
        _ = (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M * √(d : ℝ) * (r - t n) := by rw [hsq]; ring
  have hb1 : lpNorm P p (fun ω ↦ (-γ) • ∫ s in (t n)..r,
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) ≤
      γ * constCAbsV d p u * √(d : ℝ) * (√h_n * √(r - t n)) := by
    rw [lpNorm_smul P hp_pos, abs_neg, abs_of_pos hγ]
    calc γ * lpNorm P p (fun ω ↦ ∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s)
        ≤ γ * (constCAbsV d p u * √(d : ℝ) * (r - t n)) := mul_le_mul_of_nonneg_left hIv_bd hγ.le
      _ ≤ γ * (constCAbsV d p u * √(d : ℝ) * (√h_n * √(r - t n))) := by
          gcongr; exact mul_nonneg (constCAbsV_nonneg d p) (Real.sqrt_nonneg _)
      _ = γ * constCAbsV d p u * √(d : ℝ) * (√h_n * √(r - t n)) := by ring
  have hb2 : lpNorm P p (fun ω ↦ (-u) • ∫ s in (t n)..r,
        gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)) ≤
      (if p = 2 then u * √M else (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M) * √(d : ℝ) *
        (√h_n * √(r - t n)) := by
    rw [lpNorm_smul P hp_pos, abs_neg, abs_of_pos hu]
    have hcoeff_nn : 0 ≤
        (if p = 2 then u * √M else (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M) * √(d : ℝ) := by
      split_ifs <;> positivity
    calc u * lpNorm P p (fun ω ↦ ∫ s in (t n)..r, gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s))
        ≤ (if p = 2 then u * √M else (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M) * √(d : ℝ) * (r - t n) :=
          hIg_bd
      _ ≤ (if p = 2 then u * √M else (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M) * √(d : ℝ) *
            (√h_n * √(r - t n)) :=
          mul_le_mul_of_nonneg_left hrt_le hcoeff_nn
  have hb3 : lpNorm P p (fun ω ↦ sigmaVal γ u • (W r ω - W (t n) ω)) ≤
      sigmaVal γ u * constC d p * √(d : ℝ) * √(r - t n) := by
    rw [lpNorm_smul P hp_pos, abs_of_nonneg (sigmaVal_nonneg γ u)]
    have hmul : sigmaVal γ u * lpNorm P p (fun ω ↦ W r ω - W (t n) ω) ≤
        sigmaVal γ u * (constC d p * √(d : ℝ) * √(r - t n)) :=
      mul_le_mul_of_nonneg_left hW_bd (sigmaVal_nonneg γ u)
    exact hmul.trans_eq (by ring)
  rw [heq]
  have hsum_tri : lpNorm P p (fun ω ↦ (-γ) • (∫ s in (t n)..r,
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) +
        ((-u) • (∫ s in (t n)..r, gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)) +
          sigmaVal γ u • (W r ω - W (t n) ω))) ≤
      lpNorm P p (fun ω ↦ (-γ) • ∫ s in (t n)..r, uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) +
        (lpNorm P p (fun ω ↦ (-u) • ∫ s in (t n)..r,
          gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)) +
        lpNorm P p (fun ω ↦ sigmaVal γ u • (W r ω - W (t n) ω))) :=
    htri1.trans (add_le_add_right htri2 _)
  have hfin : lpNorm P p (fun ω ↦ (-γ) • (∫ s in (t n)..r,
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) s) +
        ((-u) • (∫ s in (t n)..r, gradient f (uldX γ u f (fun τ ↦ W τ ω) (z₀ ω) s)) +
          sigmaVal γ u • (W r ω - W (t n) ω))) ≤
      γ * constCAbsV d p u * √(d : ℝ) * (√h_n * √(r - t n)) +
        ((if p = 2 then u * √M else (3 : ℝ) ^ ((1 : ℝ) / 4) * u * √M) * √(d : ℝ) *
          (√h_n * √(r - t n)) +
        sigmaVal γ u * constC d p * √(d : ℝ) * √(r - t n)) := by
    linarith [hsum_tri, hb1, hb2, hb3]
  refine hfin.trans_eq ?_
  rcases hp with rfl | rfl
  · simp only [constCV_def, ite_true]; ring
  · have h42 : (4 : ℕ) ≠ 2 := by decide
    simp only [constCV_def, h42, ite_false]; ring

/-- **Local velocity growth bound for `\wv_r` (`thm:growth_bounds`, `eq:growth_bounds_wv`, repaired
with `constCWVRep`)**: for stationary `Z₀ ~ uldGibbs u f`, `γ > 0`, `u > 0`, `r ∈ [t_n, t_{n+1}]`,
and `p ∈ {2, 4}`, `‖\wv_r - v_{t_n}‖_{L_p} ≤ C_{\wv}^{rep}(p) √d √(r - t_n)`. -/
theorem lpNorm_arcV_sub_le_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_law : HasLaw z₀ (uldGibbs u f) P) {p : ℕ} (hp : p = 2 ∨ p = 4)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc (t n) (t (n + 1))) :
    let h_n := stepSize t n
    lpNorm P p (fun ω ↦
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r - uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) ≤
      constCWVRep d p γ u M h_n * √(d : ℝ) * √(r - t n) := by
  intro h_n
  have hP := hW.isProbabilityMeasure
  have hp8 : p = 2 ∨ p = 4 ∨ p = 8 := hp.imp id Or.inl
  have hp_ge : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hz₀_mem := memLp_of_hasLaw_uldGibbs (p := (p : ℝ)) hu hf hz₀_law
  have hv_m := memLp_uldV_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
    ⟨(ht.nonneg n).trans hr.1, hr.2⟩ hz₀_mem
  have hv0_m := memLp_uldV_of_memLp_init hW hf γ u hz₀ hp_ge (ht.nonneg (n + 1))
    ⟨ht.nonneg n, ht.le_succ n⟩ hz₀_mem
  have hwv_m := memLp_arcV hW hf γ u ht hz₀ hp_ge hz₀_mem n r
  have heq : (fun ω ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
        uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) =
      fun ω ↦ (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) +
        (arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
          uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) := by
    funext _; abel_nf
  have htri := lpNorm_add_le hp_ge (hv_m.sub hv0_m) (hwv_m.sub hv_m)
  have hneg : lpNorm P p (fun ω ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
      uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) =
      lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
        arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r) := by
    rw [← lpNorm_neg P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
      arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r)]
    congr 1; funext ω; simp
  have hv_bd := lpNorm_uldV_sub_le_filtered hW hγ hu hf ht hz₀ hz₀_law hp n hr
  obtain ⟨_, _, hC4⟩ := lpNorm_inside_estimate hW hf hγ.le hu.le ht hz₀ hp8 hz₀_mem n
  have hwv_bd := hC4 r hr
  rw [heq]
  calc lpNorm P p (fun ω ↦ (uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) +
          (arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r))
      ≤ lpNorm P p (fun ω ↦ uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) (t n)) +
          lpNorm P p (fun ω ↦ arcV hf γ u t (fun τ ↦ W τ ω) (z₀ ω) n r -
            uldV γ u f (fun τ ↦ W τ ω) (z₀ ω) r) := htri
    _ ≤ constCV d p γ u M h_n * √(d : ℝ) * √(r - t n) +
          constC4Rep d p γ u M h_n * √(d : ℝ) * √(r - t n) := by
        rw [hneg]; linarith
    _ = constCWVRep d p γ u M h_n * √(d : ℝ) * √(r - t n) := by
        simp only [constCWVRep_def]; ring

end GlobalAndGrowthBounds

end Papers.arxiv_2101_03446
