module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2103_15154.RayleighSISO
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Asymptotic SNR Analysis of Active vs. Passive RIS

Formalizes the SU-SISO Rayleigh-fading asymptotic SNR laws and power-budget limits:
1. strong-law proofs of **Lemma 1** (`tendsto_sisoPassiveSNR_div_sq_ae`, Eq. (4)) and
   **Lemma 2** (`tendsto_sisoActiveSNR_div_ae`, Eq. (5)), together with a concrete
   `Measure.infinitePi` joint witness (`infinitePi_rayleigh_joint_witness`);
2. **Remark 3** asymptotic power-budget limits (`P_BS^max → ∞`, `P_A^max → ∞`) and strict
   finite-budget upper bounds.

## Main declarations

* `asympPassiveSNR`, `asympActiveSNR`, `tendsto_avg_norm_mul_ae`, `tendsto_avg_norm_sq_ae`,
  `tendsto_sisoPassiveSNR_div_sq_ae`, `tendsto_sisoActiveSNR_div_ae`,
  `infinitePi_rayleigh_joint_witness`
* `tendsto_asympActiveSNR_bs_atTop`, `asympActiveSNR_lt_bsLimit`,
  `tendsto_asympActiveSNR_a_atTop`, `asympActiveSNR_lt_aLimit`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section III-A: Lemma 1 Eq. (4), Lemma 2
  Eq. (5), and Remark 3 power-budget limits.
* Appendix A: law-of-large-numbers step completing the proof of Lemma 2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

/-! ### 1. Asymptotic SNR Laws (Eqs. (4)-(5), Appendix A) and `Measure.infinitePi` Witness -/

/-- Asymptotic SNR of a passive RIS aided SU-SISO system:
`N^2 * P_BS^max * π^2 * ϱ_f^2 * ϱ_g^2 / (16 * σ^2)`. -/
def asympPassiveSNR (N : ℕ) (P_bs_max σsq ϱf ϱg : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * (P_bs_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * σsq))

lemma asympPassiveSNR_def :
    asympPassiveSNR =
      fun (N : ℕ) (P_bs_max σsq ϱf ϱg : ℝ) ↦
        (N : ℝ) ^ 2 * (P_bs_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * σsq)) := by
  rfl

@[simp] lemma asympPassiveSNR_apply (N : ℕ) (P_bs_max σsq ϱf ϱg : ℝ) :
    asympPassiveSNR N P_bs_max σsq ϱf ϱg =
      (N : ℝ) ^ 2 * (P_bs_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * σsq)) := by
  rfl

/-- Asymptotic SNR of an active RIS aided SU-SISO system:
`N * P_BS^max * P_A^max * π^2 * ϱ_f^2 * ϱ_g^2 /
(16 * (P_A^max σ_v^2 ϱ_f^2 + P_BS^max σ^2 ϱ_g^2 + σ^2 σ_v^2))`. -/
def asympActiveSNR (N : ℕ) (P_bs_max P_a_max σsq σvsq ϱf ϱg : ℝ) : ℝ :=
  (N : ℝ) * (P_bs_max * P_a_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 /
    (16 * (P_a_max * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq)))

lemma asympActiveSNR_def :
    asympActiveSNR =
      fun (N : ℕ) (P_bs_max P_a_max σsq σvsq ϱf ϱg : ℝ) ↦
        (N : ℝ) * (P_bs_max * P_a_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 /
          (16 * (P_a_max * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq))) := by
  rfl

@[simp] lemma asympActiveSNR_apply (N : ℕ) (P_bs_max P_a_max σsq σvsq ϱf ϱg : ℝ) :
    asympActiveSNR N P_bs_max P_a_max σsq σvsq ϱf ϱg =
      (N : ℝ) * (P_bs_max * P_a_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 /
        (16 * (P_a_max * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq))) := by
  rfl

/-- Strong law of large numbers for `N⁻¹ ∑_{n < N} ‖f_n‖ ‖g_n‖ → π ϱ_f ϱ_g / 4` a.e. -/
theorem tendsto_avg_norm_mul_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℂ} {ϱf ϱg : ℝ}
    (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg)
    (hpair : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f j ω, g j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f 0 ω, g 0 ω)) P P)
    (hfg0 : IndepFun (f 0) (g 0) P)
    (hf_law : HasLaw (f 0) (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱf : ℂ) * z)) P)
    (hg_law : HasLaw (g 0) (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱg : ℂ) * z)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ n : Fin N, ‖f n.val ω‖ * ‖g n.val ω‖) / (N : ℝ))
      atTop (𝓝 (Real.pi * ϱf * ϱg / 4)) := by
  let φ : ℂ × ℂ → ℝ := fun p ↦ ‖p.1‖ * ‖p.2‖
  have hφ : Measurable φ := (by fun_prop : Continuous φ).measurable
  let X : ℕ → Ω → ℝ := fun i ω ↦ φ (f i ω, g i ω)
  have hX_ind : Pairwise fun i j ↦ IndepFun (X i) (X j) P :=
    hpair.mono fun i j h ↦ h.comp hφ hφ
  have hX_id : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (hident i).comp hφ
  have hf_int : Integrable (fun ω ↦ ‖f 0 ω‖) P :=
    hf_law.integrable_comp (integrable_norm_map_mul_stdComplexGaussianMeasure ϱf)
  have hg_int : Integrable (fun ω ↦ ‖g 0 ω‖) P :=
    hg_law.integrable_comp (integrable_norm_map_mul_stdComplexGaussianMeasure ϱg)
  have hnorm_ind : IndepFun (fun ω ↦ ‖f 0 ω‖) (fun ω ↦ ‖g 0 ω‖) P :=
    hfg0.comp continuous_norm.measurable continuous_norm.measurable
  have hX0_int : Integrable (X 0) P := hnorm_ind.integrable_mul hf_int hg_int
  have hmean : ∫ ω, X 0 ω ∂P = Real.pi * ϱf * ϱg / 4 := by
    have hmul := hnorm_ind.integral_fun_mul_eq_mul_integral
      hf_int.aestronglyMeasurable hg_int.aestronglyMeasurable
    have hmf : ∫ ω, ‖f 0 ω‖ ∂P = ϱf * Real.sqrt Real.pi / 2 := by
      change ∫ ω, ((fun z : ℂ ↦ ‖z‖) ∘ f 0) ω ∂P = ϱf * Real.sqrt Real.pi / 2
      rw [hf_law.integral_comp continuous_norm.aestronglyMeasurable,
        integral_norm_map_mul_stdComplexGaussianMeasure hϱf]
    have hmg : ∫ ω, ‖g 0 ω‖ ∂P = ϱg * Real.sqrt Real.pi / 2 := by
      change ∫ ω, ((fun z : ℂ ↦ ‖z‖) ∘ g 0) ω ∂P = ϱg * Real.sqrt Real.pi / 2
      rw [hg_law.integral_comp continuous_norm.aestronglyMeasurable,
        integral_norm_map_mul_stdComplexGaussianMeasure hϱg]
    rw [show X 0 = fun ω ↦ ‖f 0 ω‖ * ‖g 0 ω‖ from rfl, hmul, hmf, hmg]
    calc
      (ϱf * Real.sqrt Real.pi / 2) * (ϱg * Real.sqrt Real.pi / 2)
          = (Real.sqrt Real.pi * Real.sqrt Real.pi) * ϱf * ϱg / 4 := by ring
      _ = Real.pi * ϱf * ϱg / 4 := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  filter_upwards [strong_law_ae_real X hX0_int hX_ind hX_id] with ω hω
  rw [hmean] at hω
  refine hω.congr fun N ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ ‖f n ω‖ * ‖g n ω‖) N]

/-- Strong law of large numbers for `N⁻¹ ∑_{n < N} ‖z_n‖^2 → ϱ^2` a.e. -/
theorem tendsto_avg_norm_sq_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ℕ → Ω → ℂ} (ϱ : ℝ)
    (hpair : Pairwise fun i j ↦ IndepFun (z i) (z j) P)
    (hident : ∀ i, IdentDistrib (z i) (z 0) P P)
    (hlaw : HasLaw (z 0) (stdComplexGaussianMeasure.map (fun w : ℂ ↦ (ϱ : ℂ) * w)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ n : Fin N, ‖z n.val ω‖ ^ 2) / (N : ℝ))
      atTop (𝓝 (ϱ ^ 2)) := by
  let ψ : ℂ → ℝ := fun w ↦ ‖w‖ ^ 2
  have hψ : Measurable ψ := (by fun_prop : Continuous ψ).measurable
  let Y : ℕ → Ω → ℝ := fun i ω ↦ ψ (z i ω)
  have hY_ind : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P := hpair.mono fun i j h ↦ h.comp hψ hψ
  have hY_id : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦ (hident i).comp hψ
  have hY0_int : Integrable (Y 0) P :=
    hlaw.integrable_comp (integrable_norm_sq_map_mul_stdComplexGaussianMeasure ϱ)
  have hmean : ∫ ω, Y 0 ω ∂P = ϱ ^ 2 := by
    change ∫ ω, (ψ ∘ z 0) ω ∂P = ϱ ^ 2
    rw [hlaw.integral_comp (by fun_prop : Continuous ψ).aestronglyMeasurable,
      integral_norm_sq_map_mul_stdComplexGaussianMeasure ϱ]
  filter_upwards [strong_law_ae_real Y hY0_int hY_ind hY_id] with ω hω
  rw [hmean] at hω
  refine hω.congr fun N ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ ‖z n ω‖ ^ 2) N]

/-- Almost-sure asymptotic SNR law for passive RISs:
`γ_passive(N) / N^2 → P_BS^max * π^2 * ϱ_f^2 * ϱ_g^2 / (16 * σ^2)`. -/
theorem tendsto_sisoPassiveSNR_div_sq_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℂ} {P_bs_max σsq ϱf ϱg : ℝ}
    (hP_bs : 0 ≤ P_bs_max) (hσ : 0 < σsq) (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg)
    (hpair : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f j ω, g j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f 0 ω, g 0 ω)) P P)
    (hfg0 : IndepFun (f 0) (g 0) P)
    (hf_law : HasLaw (f 0) (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱf : ℂ) * z)) P)
    (hg_law : HasLaw (g 0) (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱg : ℂ) * z)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        sisoPassiveSNR (fun n : Fin N ↦ f n.val ω) (fun n : Fin N ↦ g n.val ω) σsq
          (sisoOptW P_bs_max)
          (sisoOptTheta (fun n : Fin N ↦ f n.val ω) (fun n : Fin N ↦ g n.val ω)) / (N : ℝ) ^ 2)
      atTop (𝓝 (P_bs_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * σsq))) := by
  filter_upwards [tendsto_avg_norm_mul_ae hϱf hϱg hpair hident hfg0 hf_law hg_law] with ω hω
  have hpow : Tendsto
      (fun N : ℕ ↦
        P_bs_max * ((∑ n : Fin N, ‖f n.val ω‖ * ‖g n.val ω‖) / (N : ℝ)) ^ 2 / σsq)
      atTop (𝓝 (P_bs_max * (Real.pi * ϱf * ϱg / 4) ^ 2 / σsq)) :=
    ((hω.pow 2).const_mul P_bs_max).div tendsto_const_nhds hσ.ne'
  rw [show P_bs_max * (Real.pi * ϱf * ϱg / 4) ^ 2 / σsq =
      P_bs_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * σsq) by ring] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [sisoPassiveSNR_opt_eq _ _ σsq hP_bs]
  field_simp [hN0, hσ.ne']

/-- Almost-sure asymptotic SNR law for active RISs:
`γ_active(N) / N` converges to
`P_BS^max P_A^max π^2 ϱ_f^2 ϱ_g^2 / (16 (P_A^max σ_v^2 ϱ_f^2 + P_BS^max σ^2 ϱ_g^2 + σ^2 σ_v^2))`.
-/
theorem tendsto_sisoActiveSNR_div_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℂ} {P_bs_max P_a_max σsq σvsq ϱf ϱg : ℝ}
    (hP_bs : 0 ≤ P_bs_max) (hP_a : 0 ≤ P_a_max) (hσ : 0 < σsq) (hσv : 0 < σvsq)
    (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg)
    (hpair : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f j ω, g j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f 0 ω, g 0 ω)) P P)
    (hfg0 : IndepFun (f 0) (g 0) P)
    (hf_law : HasLaw (f 0) (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱf : ℂ) * z)) P)
    (hg_law : HasLaw (g 0) (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱg : ℂ) * z)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        sisoActiveSNR (fun n : Fin N ↦ f n.val ω) (fun n : Fin N ↦ g n.val ω) σsq σvsq
          (sisoOptW P_bs_max)
          (sisoOptP (fun n : Fin N ↦ g n.val ω) σvsq P_bs_max P_a_max)
          (sisoOptTheta (fun n : Fin N ↦ f n.val ω) (fun n : Fin N ↦ g n.val ω)) / (N : ℝ))
      atTop (𝓝 (P_bs_max * P_a_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 /
        (16 * (P_a_max * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq)))) := by
  have hf_pair : Pairwise fun i j ↦ IndepFun (f i) (f j) P :=
    hpair.mono fun i j h ↦ h.comp measurable_fst measurable_fst
  have hg_pair : Pairwise fun i j ↦ IndepFun (g i) (g j) P :=
    hpair.mono fun i j h ↦ h.comp measurable_snd measurable_snd
  have hf_id : ∀ i, IdentDistrib (f i) (f 0) P P := fun i ↦ (hident i).comp measurable_fst
  have hg_id : ∀ i, IdentDistrib (g i) (g 0) P P := fun i ↦ (hident i).comp measurable_snd
  filter_upwards [tendsto_avg_norm_mul_ae hϱf hϱg hpair hident hfg0 hf_law hg_law,
    tendsto_avg_norm_sq_ae ϱf hf_pair hf_id hf_law,
    tendsto_avg_norm_sq_ae ϱg hg_pair hg_id hg_law] with ω hfg hf hg
  have hnum : Tendsto
      (fun N : ℕ ↦
        P_bs_max * P_a_max * ((∑ n : Fin N, ‖f n.val ω‖ * ‖g n.val ω‖) / (N : ℝ)) ^ 2)
      atTop (𝓝 (P_bs_max * P_a_max * (Real.pi * ϱf * ϱg / 4) ^ 2)) :=
    (hfg.pow 2).const_mul (P_bs_max * P_a_max)
  have hden : Tendsto
      (fun N : ℕ ↦
        P_a_max * σvsq * ((∑ n : Fin N, ‖f n.val ω‖ ^ 2) / (N : ℝ)) +
          σsq * (P_bs_max * ((∑ n : Fin N, ‖g n.val ω‖ ^ 2) / (N : ℝ)) + σvsq))
      atTop (𝓝 (P_a_max * σvsq * ϱf ^ 2 + σsq * (P_bs_max * ϱg ^ 2 + σvsq))) :=
    (hf.const_mul (P_a_max * σvsq)).add (((hg.const_mul P_bs_max).add_const σvsq).const_mul σsq)
  have hden_pos : 0 < P_a_max * σvsq * ϱf ^ 2 + σsq * (P_bs_max * ϱg ^ 2 + σvsq) := by
    positivity
  have hdiv := hnum.div hden hden_pos.ne'
  have hlim_eq : P_bs_max * P_a_max * (Real.pi * ϱf * ϱg / 4) ^ 2 /
      (P_a_max * σvsq * ϱf ^ 2 + σsq * (P_bs_max * ϱg ^ 2 + σvsq)) =
      P_bs_max * P_a_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 /
        (16 * (P_a_max * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq)) := by
    have hden_pos' : 0 < P_a_max * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq := by
      positivity
    field_simp [hden_pos.ne', hden_pos'.ne']
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hf_sum : 0 ≤ ∑ n : Fin N, ‖f n.val ω‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_sum : 0 ≤ ∑ n : Fin N, ‖g n.val ω‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden1 : 0 < P_a_max * σvsq * (∑ n : Fin N, ‖f n.val ω‖ ^ 2) +
      σsq * (P_bs_max * (∑ n : Fin N, ‖g n.val ω‖ ^ 2) + (N : ℝ) * σvsq) :=
    add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos hσ (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hN_pos hσv)))
  have hden2 : 0 < P_a_max * σvsq * ((∑ n : Fin N, ‖f n.val ω‖ ^ 2) / (N : ℝ)) +
      σsq * (P_bs_max * ((∑ n : Fin N, ‖g n.val ω‖ ^ 2) / (N : ℝ)) + σvsq) :=
    add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos hσ (add_pos_of_nonneg_of_pos (by positivity) hσv))
  rw [sisoActiveSNR_opt_eq _ _ hσ hσv hP_bs hP_a]
  simp only [vecNormSq_apply, Pi.div_apply, div_pow]
  field_simp [hN0, hden1.ne', hden2.ne']

/-- Canonical concrete `Measure.infinitePi` joint witness on `ℕ → ℂ × ℂ` satisfying the
Rayleigh strong-law hypotheses together with the finite-prefix `properComplexGaussianMeasure` laws
and finite-prefix independence of `f` and `g`. -/
theorem infinitePi_rayleigh_joint_witness (ϱf ϱg : ℝ) :
    let μf : Measure ℂ := stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱf : ℂ) * z)
    let μg : Measure ℂ := stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱg : ℂ) * z)
    let P : Measure (ℕ → ℂ × ℂ) := Measure.infinitePi fun _ : ℕ ↦ μf.prod μg
    let f : ℕ → (ℕ → ℂ × ℂ) → ℂ := fun n ω ↦ (ω n).1
    let g : ℕ → (ℕ → ℂ × ℂ) → ℂ := fun n ω ↦ (ω n).2
    IsProbabilityMeasure P ∧
      (Pairwise fun i j ↦ IndepFun (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f j ω, g j ω)) P) ∧
      (∀ i, IdentDistrib (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f 0 ω, g 0 ω)) P P) ∧
      IndepFun (f 0) (g 0) P ∧
      HasLaw (f 0) μf P ∧
      HasLaw (g 0) μg P ∧
      (∀ N : ℕ,
        HasLaw (fun ω (n : Fin N) ↦ f n.val ω)
          (properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱf ^ 2 : ℂ) • 1)) P ∧
        HasLaw (fun ω (n : Fin N) ↦ g n.val ω)
          (properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱg ^ 2 : ℂ) • 1)) P ∧
        IndepFun (fun ω (n : Fin N) ↦ f n.val ω) (fun ω (n : Fin N) ↦ g n.val ω) P) := by
  intro μf μg P f g
  have hμf : IsProbabilityMeasure μf :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_mul (ϱf : ℂ)).measurable.aemeasurable).mpr inferInstance
  have hμg : IsProbabilityMeasure μg :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_mul (ϱg : ℂ)).measurable.aemeasurable).mpr inferInstance
  have heval (i : ℕ) : HasLaw (fun ω : ℕ → ℂ × ℂ ↦ ω i) (μf.prod μg) P :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μf.prod μg) i).map_eq⟩
  have hf0 : HasLaw (f 0) μf P :=
    (HasLaw.mk measurable_fst.aemeasurable
      (by rw [Measure.map_fst_prod, hμg.measure_univ, one_smul])).comp (heval 0)
  have hg0 : HasLaw (g 0) μg P :=
    (HasLaw.mk measurable_snd.aemeasurable
      (by rw [Measure.map_snd_prod, hμf.measure_univ, one_smul])).comp (heval 0)
  have hfg0 : IndepFun (f 0) (g 0) P := (indepFun_iff_hasLaw_prodMk_prod hf0 hg0).mpr (heval 0)
  refine ⟨inferInstance, fun i j hij ↦ (iIndepFun_eval_infinitePi _).indepFun hij,
    fun i ↦ Measure.identDistrib_eval_infinitePi (μf.prod μg) i 0, hfg0, hf0, hg0, fun N ↦ ?_⟩
  have hfin_ind : iIndepFun (fun (n : Fin N) (ω : ℕ → ℂ × ℂ) ↦ ω n.val) P :=
    (iIndepFun_eval_infinitePi _).precomp Fin.val_injective
  have hpi : HasLaw (fun ω (n : Fin N) ↦ ω n.val) (Measure.pi fun _ : Fin N ↦ μf.prod μg) P :=
    hfin_ind.hasLaw_pi fun n ↦ heval n.val
  have hmp := measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin N)
    (fun _ : Fin N ↦ μf) (fun _ : Fin N ↦ μg)
  have hprod : HasLaw
      (fun ω : ℕ → ℂ × ℂ ↦ (fun n : Fin N ↦ f n.val ω, fun n : Fin N ↦ g n.val ω))
      ((Measure.pi fun _ : Fin N ↦ μf).prod (Measure.pi fun _ : Fin N ↦ μg)) P :=
    (HasLaw.mk hmp.measurable.aemeasurable hmp.map_eq).comp hpi
  have hpi_f_univ : (Measure.pi fun _ : Fin N ↦ μf) Set.univ = 1 := by
    rw [Measure.pi_univ]; simp [hμf.measure_univ]
  have hpi_g_univ : (Measure.pi fun _ : Fin N ↦ μg) Set.univ = 1 := by
    rw [Measure.pi_univ]; simp [hμg.measure_univ]
  have hfN_pi : HasLaw (fun ω (n : Fin N) ↦ f n.val ω) (Measure.pi fun _ : Fin N ↦ μf) P :=
    (HasLaw.mk measurable_fst.aemeasurable
      (by rw [Measure.map_fst_prod, hpi_g_univ, one_smul])).comp hprod
  have hgN_pi : HasLaw (fun ω (n : Fin N) ↦ g n.val ω) (Measure.pi fun _ : Fin N ↦ μg) P :=
    (HasLaw.mk measurable_snd.aemeasurable
      (by rw [Measure.map_snd_prod, hpi_f_univ, one_smul])).comp hprod
  have hfN : HasLaw (fun ω (n : Fin N) ↦ f n.val ω)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱf ^ 2 : ℂ) • 1)) P := by
    rwa [properComplexGaussianMeasure_sq_smul_one_eq_pi]
  have hgN : HasLaw (fun ω (n : Fin N) ↦ g n.val ω)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱg ^ 2 : ℂ) • 1)) P := by
    rwa [properComplexGaussianMeasure_sq_smul_one_eq_pi]
  have hfgN : IndepFun (fun ω (n : Fin N) ↦ f n.val ω) (fun ω (n : Fin N) ↦ g n.val ω) P :=
    (indepFun_iff_hasLaw_prodMk_prod hfN_pi hgN_pi).mpr hprod
  exact ⟨hfN, hgN, hfgN⟩

/-! ### 2. Power-Budget Limits and Upper Bounds (Remark 3) -/

/-- BS power limit: as `P_BS^max → ∞`, `asympActiveSNR` converges to
`N * (P_A^max π^2 ϱ_f^2 / (16 σ^2))`. -/
theorem tendsto_asympActiveSNR_bs_atTop (N : ℕ) {P_a_max σsq σvsq ϱf ϱg : ℝ}
    (hσ : 0 < σsq) (hϱg : 0 < ϱg) :
    Tendsto (fun P_bs_max : ℝ ↦ asympActiveSNR N P_bs_max P_a_max σsq σvsq ϱf ϱg)
      atTop (𝓝 ((N : ℝ) * (P_a_max * Real.pi ^ 2 * ϱf ^ 2 / (16 * σsq)))) := by
  have hinv : Tendsto (fun P_bs_max : ℝ ↦ (P_a_max * σvsq * ϱf ^ 2 + σsq * σvsq) / P_bs_max)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto
      (fun P_bs_max : ℝ ↦
        16 * (σsq * ϱg ^ 2 + (P_a_max * σvsq * ϱf ^ 2 + σsq * σvsq) / P_bs_max))
      atTop (𝓝 (16 * (σsq * ϱg ^ 2 + 0))) :=
    (hinv.const_add (σsq * ϱg ^ 2)).const_mul 16
  have hden0 : 16 * (σsq * ϱg ^ 2 + 0) ≠ 0 := by positivity
  have hlim := ((tendsto_const_nhds (x := P_a_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2)).div
    hden hden0).const_mul (N : ℝ)
  have hlim_eq :
      (N : ℝ) * (P_a_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * (σsq * ϱg ^ 2 + 0))) =
      (N : ℝ) * (P_a_max * Real.pi ^ 2 * ϱf ^ 2 / (16 * σsq)) := by
    have hϱg0 : ϱg ≠ 0 := hϱg.ne'
    rw [add_zero]
    field_simp [hσ.ne', hϱg0]
  rw [hlim_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hden.eventually_ne hden0] with P_bs hP_bs hdenP
  have hdenP2 : P_a_max * σvsq * ϱf ^ 2 + P_bs * σsq * ϱg ^ 2 + σsq * σvsq ≠ 0 := by
    intro h0
    apply hdenP
    have hmul : 16 * (σsq * ϱg ^ 2 + (P_a_max * σvsq * ϱf ^ 2 + σsq * σvsq) / P_bs) =
        16 * (P_a_max * σvsq * ϱf ^ 2 + P_bs * σsq * ϱg ^ 2 + σsq * σvsq) / P_bs := by
      field_simp [hP_bs.ne']
      ring
    rw [hmul, h0, mul_zero, zero_div]
  rw [asympActiveSNR_apply]
  congr 1
  dsimp only [Pi.div_apply]
  field_simp [hP_bs.ne', hdenP, hdenP2]
  ring

/-- BS power strict upper bound: for finite `P_BS^max`, `asympActiveSNR` is strictly below its
`P_BS^max → ∞` limit. -/
theorem asympActiveSNR_lt_bsLimit {N : ℕ} (hN : 1 ≤ N) {P_bs_max P_a_max σsq σvsq ϱf ϱg : ℝ}
    (hP_bs : 0 ≤ P_bs_max) (hP_a : 0 < P_a_max) (hσ : 0 < σsq) (hσv : 0 < σvsq)
    (hϱf : 0 < ϱf) :
    asympActiveSNR N P_bs_max P_a_max σsq σvsq ϱf ϱg <
      (N : ℝ) * (P_a_max * Real.pi ^ 2 * ϱf ^ 2 / (16 * σsq)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [asympActiveSNR_apply]
  refine mul_lt_mul_of_pos_left ?_ hN_pos
  have hden1 : 0 < 16 * (P_a_max * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq) := by
    positivity
  have hden2 : 0 < 16 * σsq := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hpos :
      0 < 16 * P_a_max * Real.pi ^ 2 * ϱf ^ 2 * (P_a_max * σvsq * ϱf ^ 2 + σsq * σvsq) := by
    positivity
  linarith

/-- Active RIS power limit: as `P_A^max → ∞`, `asympActiveSNR` converges to
`N * (P_BS^max π^2 ϱ_g^2 / (16 σ_v^2))`. -/
theorem tendsto_asympActiveSNR_a_atTop (N : ℕ) {P_bs_max σsq σvsq ϱf ϱg : ℝ}
    (hσv : 0 < σvsq) (hϱf : 0 < ϱf) :
    Tendsto (fun P_a_max : ℝ ↦ asympActiveSNR N P_bs_max P_a_max σsq σvsq ϱf ϱg)
      atTop (𝓝 ((N : ℝ) * (P_bs_max * Real.pi ^ 2 * ϱg ^ 2 / (16 * σvsq)))) := by
  have hinv : Tendsto (fun P_a_max : ℝ ↦ (P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq) / P_a_max)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto
      (fun P_a_max : ℝ ↦
        16 * (σvsq * ϱf ^ 2 + (P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq) / P_a_max))
      atTop (𝓝 (16 * (σvsq * ϱf ^ 2 + 0))) :=
    (hinv.const_add (σvsq * ϱf ^ 2)).const_mul 16
  have hden0 : 16 * (σvsq * ϱf ^ 2 + 0) ≠ 0 := by positivity
  have hlim := ((tendsto_const_nhds (x := P_bs_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2)).div
    hden hden0).const_mul (N : ℝ)
  have hlim_eq :
      (N : ℝ) * (P_bs_max * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * (σvsq * ϱf ^ 2 + 0))) =
      (N : ℝ) * (P_bs_max * Real.pi ^ 2 * ϱg ^ 2 / (16 * σvsq)) := by
    have hϱf0 : ϱf ≠ 0 := hϱf.ne'
    rw [add_zero]
    field_simp [hσv.ne', hϱf0]
  rw [hlim_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hden.eventually_ne hden0] with P_a hP_a hdenP
  have hdenP2 : P_a * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq ≠ 0 := by
    intro h0
    apply hdenP
    have hmul : 16 * (σvsq * ϱf ^ 2 + (P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq) / P_a) =
        16 * (P_a * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq) / P_a := by
      field_simp [hP_a.ne']
      ring
    rw [hmul, h0, mul_zero, zero_div]
  rw [asympActiveSNR_apply]
  congr 1
  dsimp only [Pi.div_apply]
  field_simp [hP_a.ne', hdenP, hdenP2]
  ring

/-- Active RIS power strict upper bound: for finite `P_A^max`, `asympActiveSNR` is strictly below
its `P_A^max → ∞` limit. -/
theorem asympActiveSNR_lt_aLimit {N : ℕ} (hN : 1 ≤ N) {P_bs_max P_a_max σsq σvsq ϱf ϱg : ℝ}
    (hP_bs : 0 < P_bs_max) (hP_a : 0 ≤ P_a_max) (hσ : 0 < σsq) (hσv : 0 < σvsq)
    (hϱg : 0 < ϱg) :
    asympActiveSNR N P_bs_max P_a_max σsq σvsq ϱf ϱg <
      (N : ℝ) * (P_bs_max * Real.pi ^ 2 * ϱg ^ 2 / (16 * σvsq)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [asympActiveSNR_apply]
  refine mul_lt_mul_of_pos_left ?_ hN_pos
  have hden1 : 0 < 16 * (P_a_max * σvsq * ϱf ^ 2 + P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq) := by
    positivity
  have hden2 : 0 < 16 * σvsq := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hpos :
      0 < 16 * P_bs_max * Real.pi ^ 2 * ϱg ^ 2 * (P_bs_max * σsq * ϱg ^ 2 + σsq * σvsq) := by
    positivity
  linarith

end Papers.arxiv_2103_15154
