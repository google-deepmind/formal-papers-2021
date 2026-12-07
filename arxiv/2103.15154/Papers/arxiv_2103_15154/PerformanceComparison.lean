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
public import Papers.arxiv_2103_15154.AsymptoticSNR
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Active vs. Passive RIS Performance Comparisons

Formalizes the analytical and numerical comparisons between passive and active RISs:
1. **Lemma 3**: element-count crossover threshold `finitePassiveThresholdN` and
   `passiveThresholdN`, exact finite-`N` and asymptotic dominance equivalences, strong-law
   convergence of the finite-`N` threshold, and Section III-B dB/threshold checks;
2. **Lemma 4**: far-field spherical-wave path-loss model `farFieldPathLoss`, forward and exact
   distance dominance conditions, and Section III-C numerical distance threshold verification.

## Main declarations

* `finitePassiveThresholdN`, `passiveThresholdN`, `sisoPassiveSNR_ge_sisoActiveSNR_iff`,
  `asympPassiveSNR_ge_asympActiveSNR_iff`, `tendsto_finitePassiveThresholdN_ae`,
  `section3b_numerical_values`
* `farFieldPathLoss`, `asympActiveSNR_ge_asympPassiveSNR_imp`,
  `asympActiveSNR_ge_asympPassiveSNR_iff`, `section3c_numerical_values`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section III-B: Lemma 3 Eq. (6) and numerical check.
* Section III-C: path-loss model Eq. (7),
  Lemma 4 Eq. (8), and numerical distance threshold.
* Appendix B: finite-`N` crossover derivation Eqs. (42b)-(43).

## Formalization Notes

* **Lemma 4 (Eq. (8))**: the converse `asympActiveSNR_ge_asympPassiveSNR_iff` includes the explicit
  positivity guard `4 * N * σ^2 < P^max` (also proved necessary by
  `asympActiveSNR_ge_asympPassiveSNR_imp`), because when `P^max < 4 * N * σ^2` dividing by
  `P^max - 4 * N * σ^2 < 0` flips the inequality.
* **Section III-C distance threshold**: for the printed parameters, the exact far-field threshold
  lies in `(1.43, 1.44)` (approx. `1.4348 m`) rather than the rounded value `1.43 m`;
  `section3c_numerical_values` proves the exact `(1.43, 1.44)` bracket and dominance for
  `d_r ≥ 1.44 m`.
* **Appendix B Eq. (43)**: minor subscript typo where the inner `P_BS^max` stands for `P_BS-A^max`
  as in Eqs. (6) and (42b).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

/-! ### 1. Element-Count Crossover Threshold (Lemma 3, Eq. (6), Eqs. (42)-(43), Section III-B) -/

/-- Exact finite-`N` element-count crossover threshold with active-RIS BS budget `P_bs_a` in the
denominator. -/
def finitePassiveThresholdN {N : ℕ} (f g : Fin N → ℂ)
    (P_bs_a P_bs_p P_a σsq σvsq : ℝ) : ℝ :=
  (P_bs_a / P_bs_p) * (P_a * σsq /
    (P_a * σvsq * (vecNormSq f / (N : ℝ)) + σsq * (P_bs_a * (vecNormSq g / (N : ℝ)) + σvsq)))

lemma finitePassiveThresholdN_def {N : ℕ} :
    finitePassiveThresholdN (N := N) =
      fun f g P_bs_a P_bs_p P_a σsq σvsq ↦
        (P_bs_a / P_bs_p) * (P_a * σsq /
          (P_a * σvsq * (vecNormSq f / (N : ℝ)) +
            σsq * (P_bs_a * (vecNormSq g / (N : ℝ)) + σvsq))) := by
  rfl

@[simp] lemma finitePassiveThresholdN_apply {N : ℕ} (f g : Fin N → ℂ)
    (P_bs_a P_bs_p P_a σsq σvsq : ℝ) :
    finitePassiveThresholdN f g P_bs_a P_bs_p P_a σsq σvsq =
      (P_bs_a / P_bs_p) * (P_a * σsq /
        (P_a * σvsq * (vecNormSq f / (N : ℝ)) +
          σsq * (P_bs_a * (vecNormSq g / (N : ℝ)) + σvsq))) := by
  rfl

/-- Asymptotic element-count crossover threshold separating passive and active RIS SNR dominance. -/
def passiveThresholdN (P_bs_a P_bs_p P_a σsq σvsq ϱf ϱg : ℝ) : ℝ :=
  (P_bs_a / P_bs_p) * (P_a * σsq /
    (P_a * σvsq * ϱf ^ 2 + P_bs_a * σsq * ϱg ^ 2 + σsq * σvsq))

lemma passiveThresholdN_def :
    passiveThresholdN =
      fun P_bs_a P_bs_p P_a σsq σvsq ϱf ϱg ↦
        (P_bs_a / P_bs_p) * (P_a * σsq /
          (P_a * σvsq * ϱf ^ 2 + P_bs_a * σsq * ϱg ^ 2 + σsq * σvsq)) := by
  rfl

@[simp] lemma passiveThresholdN_apply (P_bs_a P_bs_p P_a σsq σvsq ϱf ϱg : ℝ) :
    passiveThresholdN P_bs_a P_bs_p P_a σsq σvsq ϱf ϱg =
      (P_bs_a / P_bs_p) * (P_a * σsq /
        (P_a * σvsq * ϱf ^ 2 + P_bs_a * σsq * ϱg ^ 2 + σsq * σvsq)) := by
  rfl

/-- Finite-`N` exact crossover equivalence: when `1 ≤ N` and `0 < ∑ n, ‖f n‖ ‖g n‖`,
`γ_passive ≥ γ_active` holds iff `N ≥ finitePassiveThresholdN`. -/
theorem sisoPassiveSNR_ge_sisoActiveSNR_iff {N : ℕ} (hN : 1 ≤ N)
    {f g : Fin N → ℂ} (hfg : 0 < ∑ n : Fin N, ‖f n‖ * ‖g n‖)
    {P_bs_a P_bs_p P_a σsq σvsq : ℝ}
    (hP_bs_a : 0 < P_bs_a) (hP_bs_p : 0 < P_bs_p) (hP_a : 0 < P_a)
    (hσ : 0 < σsq) (hσv : 0 < σvsq) :
    sisoActiveSNR f g σsq σvsq (sisoOptW P_bs_a) (sisoOptP g σvsq P_bs_a P_a)
        (sisoOptTheta f g) ≤
      sisoPassiveSNR f g σsq (sisoOptW P_bs_p) (sisoOptTheta f g) ↔
      finitePassiveThresholdN f g P_bs_a P_bs_p P_a σsq σvsq ≤ (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [sisoActiveSNR_opt_eq f g hσ hσv hP_bs_a.le hP_a.le,
    sisoPassiveSNR_opt_eq f g σsq hP_bs_p.le, finitePassiveThresholdN_apply]
  set S2 : ℝ := (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2
  have hS2 : 0 < S2 := sq_pos_of_pos hfg
  set D_N : ℝ := P_a * σvsq * vecNormSq f + σsq * (P_bs_a * vecNormSq g + (N : ℝ) * σvsq)
  have hD_N : 0 < D_N := by
    have : 0 < σsq * ((N : ℝ) * σvsq) := mul_pos hσ (mul_pos hN_pos hσv)
    have : 0 ≤ P_a * σvsq * vecNormSq f := mul_nonneg (by positivity) (vecNormSq_nonneg f)
    have : 0 ≤ σsq * (P_bs_a * vecNormSq g) :=
      mul_nonneg hσ.le (mul_nonneg hP_bs_a.le (vecNormSq_nonneg g))
    linarith
  set D_avg : ℝ := P_a * σvsq * (vecNormSq f / (N : ℝ)) +
      σsq * (P_bs_a * (vecNormSq g / (N : ℝ)) + σvsq)
  have hD_avg : D_avg = D_N / (N : ℝ) := by
    simp only [D_avg, D_N]
    field_simp [hN_pos.ne']
  have hD_avg_pos : 0 < D_avg := by
    rw [hD_avg]
    exact div_pos hD_N hN_pos
  rw [div_le_div_iff₀ hD_N hσ]
  have hmul :
      P_bs_a * P_a * S2 * σsq ≤ P_bs_p * S2 * D_N ↔ P_bs_a * P_a * σsq ≤ P_bs_p * D_N := by
    calc
      P_bs_a * P_a * S2 * σsq ≤ P_bs_p * S2 * D_N
          ↔ (P_bs_a * P_a * σsq) * S2 ≤ (P_bs_p * D_N) * S2 := by ring_nf
      _ ↔ P_bs_a * P_a * σsq ≤ P_bs_p * D_N := mul_le_mul_iff_left₀ hS2
  rw [hmul, div_mul_div_comm, div_le_iff₀ (mul_pos hP_bs_p hD_avg_pos), hD_avg]
  have hrhs : (N : ℝ) * (P_bs_p * (D_N / (N : ℝ))) = P_bs_p * D_N := by
    field_simp [hN_pos.ne']
  rw [hrhs, mul_assoc P_bs_a P_a σsq]

/-- Asymptotic crossover threshold equivalence: for `1 ≤ N` and positive parameters,
`asympPassiveSNR ≥ asympActiveSNR` holds iff `N ≥ passiveThresholdN`. -/
theorem asympPassiveSNR_ge_asympActiveSNR_iff {N : ℕ} (hN : 1 ≤ N)
    {P_bs_a P_bs_p P_a σsq σvsq ϱf ϱg : ℝ}
    (hP_bs_a : 0 < P_bs_a) (hP_bs_p : 0 < P_bs_p) (hP_a : 0 < P_a)
    (hσ : 0 < σsq) (hσv : 0 < σvsq) (hϱf : 0 < ϱf) (hϱg : 0 < ϱg) :
    asympActiveSNR N P_bs_a P_a σsq σvsq ϱf ϱg ≤
      asympPassiveSNR N P_bs_p σsq ϱf ϱg ↔
      passiveThresholdN P_bs_a P_bs_p P_a σsq σvsq ϱf ϱg ≤ (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [asympActiveSNR_apply, asympPassiveSNR_apply, passiveThresholdN_apply]
  set D : ℝ := P_a * σvsq * ϱf ^ 2 + P_bs_a * σsq * ϱg ^ 2 + σsq * σvsq
  have hD : 0 < D := by positivity
  set C : ℝ := (N : ℝ) * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / 16
  have hC : 0 < C := by positivity
  have hlhs : (N : ℝ) * (P_bs_a * P_a * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * D)) =
      C * (P_bs_a * P_a / D) := by
    simp only [C]; field_simp [hD.ne']
  have hrhs : (N : ℝ) ^ 2 * (P_bs_p * Real.pi ^ 2 * ϱf ^ 2 * ϱg ^ 2 / (16 * σsq)) =
      C * ((N : ℝ) * P_bs_p / σsq) := by
    simp only [C]; field_simp [hσ.ne']
  rw [hlhs, hrhs, mul_le_mul_iff_right₀ hC, div_le_div_iff₀ hD hσ,
    div_mul_div_comm, div_le_iff₀ (mul_pos hP_bs_p hD)]
  rw [mul_assoc P_bs_a P_a σsq, mul_assoc (N : ℝ) P_bs_p D]

/-- Almost-sure convergence of the finite-`N` threshold `finitePassiveThresholdN` to the
asymptotic threshold `passiveThresholdN`. -/
theorem tendsto_finitePassiveThresholdN_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℂ} {P_bs_a P_bs_p P_a σsq σvsq ϱf ϱg : ℝ}
    (hP_bs_a : 0 ≤ P_bs_a) (hP_a : 0 ≤ P_a) (hσ : 0 < σsq) (hσv : 0 < σvsq)
    (hpair : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f j ω, g j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f 0 ω, g 0 ω)) P P)
    (hf_law : HasLaw (f 0) (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱf : ℂ) * z)) P)
    (hg_law : HasLaw (g 0) (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱg : ℂ) * z)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        finitePassiveThresholdN (fun n : Fin N ↦ f n.val ω) (fun n : Fin N ↦ g n.val ω)
          P_bs_a P_bs_p P_a σsq σvsq)
      atTop (𝓝 (passiveThresholdN P_bs_a P_bs_p P_a σsq σvsq ϱf ϱg)) := by
  have hf_pair : Pairwise fun i j ↦ IndepFun (f i) (f j) P :=
    hpair.mono fun i j h ↦ h.comp measurable_fst measurable_fst
  have hg_pair : Pairwise fun i j ↦ IndepFun (g i) (g j) P :=
    hpair.mono fun i j h ↦ h.comp measurable_snd measurable_snd
  have hf_id : ∀ i, IdentDistrib (f i) (f 0) P P := fun i ↦ (hident i).comp measurable_fst
  have hg_id : ∀ i, IdentDistrib (g i) (g 0) P P := fun i ↦ (hident i).comp measurable_snd
  filter_upwards [tendsto_avg_norm_sq_ae ϱf hf_pair hf_id hf_law,
    tendsto_avg_norm_sq_ae ϱg hg_pair hg_id hg_law] with ω hf hg
  have hden : Tendsto
      (fun N : ℕ ↦
        P_a * σvsq * ((∑ n : Fin N, ‖f n.val ω‖ ^ 2) / (N : ℝ)) +
          σsq * (P_bs_a * ((∑ n : Fin N, ‖g n.val ω‖ ^ 2) / (N : ℝ)) + σvsq))
      atTop (𝓝 (P_a * σvsq * ϱf ^ 2 + P_bs_a * σsq * ϱg ^ 2 + σsq * σvsq)) := by
    have hlim := (hf.const_mul (P_a * σvsq)).add
      (((hg.const_mul P_bs_a).add_const σvsq).const_mul σsq)
    simpa only [add_assoc, show σsq * (P_bs_a * ϱg ^ 2 + σvsq) =
      P_bs_a * σsq * ϱg ^ 2 + σsq * σvsq by ring] using hlim
  have hden_pos : P_a * σvsq * ϱf ^ 2 + P_bs_a * σsq * ϱg ^ 2 + σsq * σvsq ≠ 0 := by
    have : 0 < P_a * σvsq * ϱf ^ 2 + P_bs_a * σsq * ϱg ^ 2 + σsq * σvsq := by positivity
    exact this.ne'
  have hres := ((tendsto_const_nhds (x := P_a * σsq)).div hden hden_pos).const_mul
    (P_bs_a / P_bs_p)
  simpa only [finitePassiveThresholdN_apply, vecNormSq_apply, passiveThresholdN_apply,
    Pi.div_apply] using hres

private lemma logb10_gt_of_pow_gt {x a : ℝ} {k m : ℕ} (hx : 0 < x) (hk : 1 ≤ k)
    (ha : a = (m : ℝ) / (k : ℝ)) (hpow : (10 : ℝ) ^ m < x ^ k) :
    a < Real.logb 10 x := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx, ha]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr : ((10 : ℝ) ^ m) ^ ((1 : ℝ) / k) < (x ^ k) ^ ((1 : ℝ) / k) :=
    Real.rpow_lt_rpow (by positivity) hpow (one_div_pos.mpr hk_pos)
  rw [← Real.rpow_natCast (10 : ℝ) m, ← Real.rpow_natCast x k,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hx.le] at hr
  simpa only [mul_one_div, div_self hk_pos.ne', Real.rpow_one] using hr

private lemma logb10_lt_of_pow_lt {x b : ℝ} {k m : ℕ} (hx : 0 < x) (hk : 1 ≤ k)
    (hb : b = (m : ℝ) / (k : ℝ)) (hpow : x ^ k < (10 : ℝ) ^ m) :
    Real.logb 10 x < b := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx, hb]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr : (x ^ k) ^ ((1 : ℝ) / k) < ((10 : ℝ) ^ m) ^ ((1 : ℝ) / k) :=
    Real.rpow_lt_rpow (by positivity) hpow (one_div_pos.mpr hk_pos)
  rw [← Real.rpow_natCast x k, ← Real.rpow_natCast (10 : ℝ) m,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul (by norm_num)] at hr
  simpa only [mul_one_div, div_self hk_pos.ne', Real.rpow_one] using hr

/-- Numerical threshold and dB SNR verification (`P_bs_p = 2`, `P_bs_a = 1`, `P_a = 1`,
`σ^2 = σ_v^2 = 1e-13`, `ϱ_f^2 = ϱ_g^2 = 1e-7`):
crossover threshold in `(2.49e6, 2.5e6]` and `N = 256` dB SNRs (`≈ 39.0` dB vs `≈ 79.0` dB). -/
theorem section3b_numerical_values :
    let ϱ := Real.sqrt 1e-7
    let Nth := passiveThresholdN 1 2 1 1e-13 1e-13 ϱ ϱ
    let γp := asympPassiveSNR 256 2 1e-13 ϱ ϱ
    let γa := asympActiveSNR 256 1 1 1e-13 1e-13 ϱ ϱ
    ((2.49e6 : ℝ) < Nth ∧ Nth ≤ 2.5e6) ∧
      ((38.9 : ℝ) < 10 * Real.logb 10 γp ∧ 10 * Real.logb 10 γp < 39.2) ∧
      ((78.9 : ℝ) < 10 * Real.logb 10 γa ∧ 10 * Real.logb 10 γa < 79.2) := by
  intro ϱ Nth γp γa
  have hϱ2 : ϱ ^ 2 = 1e-7 := Real.sq_sqrt (by norm_num)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := sq_lt_sq' (by linarith) hpi_lo
  have hpi2_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) hpi_hi
  have hNth : (2.49e6 : ℝ) < Nth ∧ Nth ≤ 2.5e6 := by
    simp only [Nth, passiveThresholdN_apply, hϱ2]; norm_num
  have hγp_eq : γp = (819.2 : ℝ) * Real.pi ^ 2 := by
    simp only [γp, asympPassiveSNR_apply, hϱ2]; norm_num; ring
  have hγp_lo : (8000 : ℝ) < γp := by rw [hγp_eq]; nlinarith
  have hγp_hi : γp < (8086 : ℝ) := by rw [hγp_eq]; nlinarith
  have hγp_pos : 0 < γp := lt_trans (by norm_num) hγp_lo
  have hγp_db : (38.9 : ℝ) < 10 * Real.logb 10 γp ∧ 10 * Real.logb 10 γp < 39.2 := by
    have hlog_lo : (3.9 : ℝ) < Real.logb 10 γp :=
      logb10_gt_of_pow_gt hγp_pos (k := 10) (m := 39) (by norm_num) (by norm_num)
        (lt_trans (by norm_num : (10 : ℝ) ^ 39 < 8000 ^ 10)
          (pow_lt_pow_left₀ hγp_lo (by norm_num) (by norm_num)))
    have hlog_hi : Real.logb 10 γp < (3.92 : ℝ) :=
      logb10_lt_of_pow_lt hγp_pos (k := 25) (m := 98) (by norm_num) (by norm_num)
        (lt_trans (pow_lt_pow_left₀ hγp_hi hγp_pos.le (by norm_num))
          (by norm_num : (8086 : ℝ) ^ 25 < 10 ^ 98))
    constructor <;> linarith
  have hγa_eq : γa = (16000000000000 / 2000001 : ℝ) * Real.pi ^ 2 := by
    simp only [γa, asympActiveSNR_apply, hϱ2]; norm_num; ring
  have hγa_lo : (78950000 : ℝ) < γa := by rw [hγa_eq]; nlinarith
  have hγa_hi : γa < (80000000 : ℝ) := by rw [hγa_eq]; nlinarith
  have hγa_pos : 0 < γa := lt_trans (by norm_num) hγa_lo
  have hγa_db : (78.9 : ℝ) < 10 * Real.logb 10 γa ∧ 10 * Real.logb 10 γa < 79.2 := by
    have hlog_lo : (7.89 : ℝ) < Real.logb 10 γa := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hγa_pos]
      have h10_89 : (10 : ℝ) ^ (89 : ℕ) < (9 * 10 ^ 8 : ℝ) ^ (10 : ℕ) := by
        calc
          (10 : ℝ) ^ (89 : ℕ) = (10 : ℝ) ^ (9 : ℕ) * (10 : ℝ) ^ (80 : ℕ) := by rw [← pow_add]
          _ < (9 : ℝ) ^ (10 : ℕ) * (10 : ℝ) ^ (80 : ℕ) :=
            mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          _ = (9 * 10 ^ 8 : ℝ) ^ (10 : ℕ) := by rw [mul_pow, ← pow_mul]
      have h89_100 : (10 : ℝ) ^ ((89 : ℝ) / 100) < (9 * 10 ^ 8 : ℝ) ^ ((1 : ℝ) / 10) := by
        have hr := Real.rpow_lt_rpow (by positivity) h10_89 (by norm_num : (0 : ℝ) < 1 / 100)
        rw [← Real.rpow_natCast (10 : ℝ) 89, ← Real.rpow_natCast (9 * 10 ^ 8 : ℝ) 10,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
        push_cast at hr
        simpa only [show (89 : ℝ) * (1 / 100) = 89 / 100 by norm_num,
          show (10 : ℝ) * (1 / 100) = 1 / 10 by norm_num] using hr
      have h9_7895 : (9 * 10 ^ 8 : ℝ) ^ ((1 : ℝ) / 10) < (7.895 : ℝ) := by
        have hpow : (9 * 10 ^ 8 : ℝ) < (7.895 : ℝ) ^ (10 : ℕ) := by norm_num
        have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 10)
        rw [← Real.rpow_natCast (7.895 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at hr
        push_cast at hr
        simpa only [show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] using hr
      have hrpow_789 :
          (10 : ℝ) ^ (7.89 : ℝ) = (10 : ℝ) ^ (7 : ℝ) * (10 : ℝ) ^ ((89 : ℝ) / 100) := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      have h10_lt : (10 : ℝ) ^ (7.89 : ℝ) < 78950000 := by
        rw [hrpow_789, show (78950000 : ℝ) = (10 : ℝ) ^ (7 : ℝ) * 7.895 by norm_num]
        exact mul_lt_mul_of_pos_left (lt_trans h89_100 h9_7895) (by positivity)
      exact lt_trans h10_lt hγa_lo
    have hlog_hi : Real.logb 10 γa < (7.92 : ℝ) :=
      logb10_lt_of_pow_lt hγa_pos (k := 25) (m := 198) (by norm_num) (by norm_num)
        (lt_trans (pow_lt_pow_left₀ hγa_hi hγa_pos.le (by norm_num))
          (by norm_num : (80000000 : ℝ) ^ 25 < 10 ^ 198))
    constructor <;> linarith
  exact ⟨hNth, hγp_db, hγa_db⟩

/-! ### 2. Far-Field Path-Loss Distance Threshold (Lemma 4, Eqs. (7)-(8), Section III-C) -/

/-- Far-field spherical-wave path-loss model `ϱ^2 = L_0 d^{-α}`. -/
def farFieldPathLoss (L0 d alpha : ℝ) : ℝ :=
  L0 * d ^ (-alpha)

lemma farFieldPathLoss_def :
    farFieldPathLoss = fun L0 d alpha ↦ L0 * d ^ (-alpha) := by
  rfl

@[simp] lemma farFieldPathLoss_apply (L0 d alpha : ℝ) :
    farFieldPathLoss L0 d alpha = L0 * d ^ (-alpha) := by
  rfl

private lemma asympActive_vs_passive_cross {N : ℕ} (hN : 1 ≤ N)
    {L0 dt dr alpha beta P_max σsq : ℝ}
    (hL0 : 0 < L0) (hdt : 0 < dt) (hdr : 0 < dr) (hP : 0 < P_max) (hσ : 0 < σsq) :
    (asympPassiveSNR N P_max σsq
        (Real.sqrt (farFieldPathLoss L0 dr beta))
        (Real.sqrt (farFieldPathLoss L0 dt alpha)) ≤
      asympActiveSNR N (P_max / 2) (P_max / 2) σsq σsq
        (Real.sqrt (farFieldPathLoss L0 dr beta))
        (Real.sqrt (farFieldPathLoss L0 dt alpha))) ↔
      2 * (N : ℝ) * P_max * L0 * (dt ^ (-alpha) + dr ^ (-beta)) ≤
        P_max - 4 * (N : ℝ) * σsq := by
  have hϱf_pos : 0 < farFieldPathLoss L0 dr beta :=
    mul_pos hL0 (Real.rpow_pos_of_pos hdr (-beta))
  have hϱg_pos : 0 < farFieldPathLoss L0 dt alpha :=
    mul_pos hL0 (Real.rpow_pos_of_pos hdt (-alpha))
  have hϱf2 : Real.sqrt (farFieldPathLoss L0 dr beta) ^ 2 = farFieldPathLoss L0 dr beta :=
    Real.sq_sqrt hϱf_pos.le
  have hϱg2 : Real.sqrt (farFieldPathLoss L0 dt alpha) ^ 2 = farFieldPathLoss L0 dt alpha :=
    Real.sq_sqrt hϱg_pos.le
  rw [asympPassiveSNR_apply, asympActiveSNR_apply, hϱf2, hϱg2]
  set ϱf2 : ℝ := farFieldPathLoss L0 dr beta
  set ϱg2 : ℝ := farFieldPathLoss L0 dt alpha
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set C : ℝ := (N : ℝ) * P_max * Real.pi ^ 2 * ϱf2 * ϱg2 / 16
  have hC : 0 < C := by positivity
  set D : ℝ := P_max / 2 * σsq * ϱf2 + P_max / 2 * σsq * ϱg2 + σsq * σsq
  have hD : 0 < D := by positivity
  have hlhs : (N : ℝ) ^ 2 * (P_max * Real.pi ^ 2 * ϱf2 * ϱg2 / (16 * σsq)) =
      C * ((N : ℝ) / σsq) := by
    simp only [C]; field_simp [hσ.ne']
  have hrhs : (N : ℝ) * ((P_max / 2) * (P_max / 2) * Real.pi ^ 2 * ϱf2 * ϱg2 / (16 * D)) =
      C * (P_max / (4 * D)) := by
    simp only [C]; field_simp [hD.ne']; ring
  rw [hlhs, hrhs, mul_le_mul_iff_right₀ hC, div_le_div_iff₀ hσ (mul_pos (by norm_num) hD)]
  have hD_exp :
      4 * D = 2 * P_max * σsq * (dt ^ (-alpha) + dr ^ (-beta)) * L0 + 4 * σsq ^ 2 := by
    simp only [D, ϱf2, ϱg2, farFieldPathLoss_apply]; ring
  constructor
  · intro hle
    have hfactor :
        (2 * (N : ℝ) * P_max * L0 * (dt ^ (-alpha) + dr ^ (-beta)) + 4 * (N : ℝ) * σsq) * σsq ≤
          P_max * σsq := by
      linarith [hle, show (N : ℝ) * (4 * D) =
        (N : ℝ) * (2 * P_max * σsq * (dt ^ (-alpha) + dr ^ (-beta)) * L0 + 4 * σsq ^ 2) by
        rw [hD_exp]]
    exact le_sub_iff_add_le.mpr ((mul_le_mul_iff_left₀ hσ).mp hfactor)
  · intro hcomb
    have hfactor :
        (2 * (N : ℝ) * P_max * L0 * (dt ^ (-alpha) + dr ^ (-beta)) + 4 * (N : ℝ) * σsq) * σsq ≤
          P_max * σsq :=
      (mul_le_mul_iff_left₀ hσ).mpr (le_sub_iff_add_le.mp hcomb)
    linarith [hfactor, show (N : ℝ) * (4 * D) =
      (N : ℝ) * (2 * P_max * σsq * (dt ^ (-alpha) + dr ^ (-beta)) * L0 + 4 * σsq ^ 2) by
      rw [hD_exp]]

/-- Unconditional forward implication for far-field dominance:
if `asympPassiveSNR ≤ asympActiveSNR` under the equal-power far-field split
(`P_bs_p = P_max`, `P_bs_a = P_a = P_max / 2`, `σ_v^2 = σ^2`), then `4 N σ^2 < P_max` and
`1 / (d_t^{-α} + d_r^{-β}) ≥ 2 N P_max L_0 / (P_max - 4 N σ^2)`. -/
theorem asympActiveSNR_ge_asympPassiveSNR_imp {N : ℕ} (hN : 1 ≤ N)
    {L0 dt dr alpha beta P_max σsq : ℝ}
    (hL0 : 0 < L0) (hdt : 0 < dt) (hdr : 0 < dr) (hP : 0 < P_max) (hσ : 0 < σsq)
    (hle :
      asympPassiveSNR N P_max σsq
        (Real.sqrt (farFieldPathLoss L0 dr beta))
        (Real.sqrt (farFieldPathLoss L0 dt alpha)) ≤
      asympActiveSNR N (P_max / 2) (P_max / 2) σsq σsq
        (Real.sqrt (farFieldPathLoss L0 dr beta))
        (Real.sqrt (farFieldPathLoss L0 dt alpha))) :
    4 * (N : ℝ) * σsq < P_max ∧
      2 * (N : ℝ) * P_max * L0 / (P_max - 4 * (N : ℝ) * σsq) ≤
        1 / (dt ^ (-alpha) + dr ^ (-beta)) := by
  have hcomb := (asympActive_vs_passive_cross hN hL0 hdt hdr hP hσ).mp hle
  have hsum_pos : 0 < dt ^ (-alpha) + dr ^ (-beta) :=
    add_pos (Real.rpow_pos_of_pos hdt (-alpha)) (Real.rpow_pos_of_pos hdr (-beta))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hprod_pos : 0 < 2 * (N : ℝ) * P_max * L0 * (dt ^ (-alpha) + dr ^ (-beta)) := by
    positivity
  have hgap : 0 < P_max - 4 * (N : ℝ) * σsq := lt_of_lt_of_le hprod_pos hcomb
  refine ⟨sub_pos.mp hgap, ?_⟩
  rwa [div_le_div_iff₀ hgap hsum_pos, one_mul]

/-- Exact equivalence for far-field dominance under `4 N σ^2 < P_max`:
`asympPassiveSNR ≤ asympActiveSNR` iff
`1 / (d_t^{-α} + d_r^{-β}) ≥ 2 N P_max L_0 / (P_max - 4 N σ^2)`. -/
theorem asympActiveSNR_ge_asympPassiveSNR_iff {N : ℕ} (hN : 1 ≤ N)
    {L0 dt dr alpha beta P_max σsq : ℝ}
    (hL0 : 0 < L0) (hdt : 0 < dt) (hdr : 0 < dr) (hP : 0 < P_max) (hσ : 0 < σsq)
    (hgap : 4 * (N : ℝ) * σsq < P_max) :
    asympPassiveSNR N P_max σsq
        (Real.sqrt (farFieldPathLoss L0 dr beta))
        (Real.sqrt (farFieldPathLoss L0 dt alpha)) ≤
      asympActiveSNR N (P_max / 2) (P_max / 2) σsq σsq
        (Real.sqrt (farFieldPathLoss L0 dr beta))
        (Real.sqrt (farFieldPathLoss L0 dt alpha)) ↔
      2 * (N : ℝ) * P_max * L0 / (P_max - 4 * (N : ℝ) * σsq) ≤
        1 / (dt ^ (-alpha) + dr ^ (-beta)) := by
  have hsum_pos : 0 < dt ^ (-alpha) + dr ^ (-beta) :=
    add_pos (Real.rpow_pos_of_pos hdt (-alpha)) (Real.rpow_pos_of_pos hdr (-beta))
  rw [asympActive_vs_passive_cross hN hL0 hdt hdr hP hσ,
    div_le_div_iff₀ (sub_pos.mpr hgap) hsum_pos, one_mul]

/-- Numerical distance-threshold validation (`d_t = 20`, `L_0 = 1e-3`, `α = β = 2`, `P_max = 2`,
`σ^2 = 1e-13`, `N = 1024`): the distance threshold lies in `(1.43, 1.44)`, and active RIS
dominates for every `d_r ≥ 1.44`. -/
theorem section3c_numerical_values :
    let drThresh : ℝ :=
      (((2 : ℝ) - 4 * (1024 : ℝ) * 1e-13) / (2 * (1024 : ℝ) * 2 * 1e-3) -
          (20 : ℝ) ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ))
    ((1.43 : ℝ) < drThresh ∧ drThresh < 1.44) ∧
      ∀ dr : ℝ, (1.44 : ℝ) ≤ dr →
        2 * (1024 : ℝ) * 2 * 1e-3 / (2 - 4 * (1024 : ℝ) * 1e-13) ≤
          1 / ((20 : ℝ) ^ (-2 : ℝ) + dr ^ (-2 : ℝ)) ∧
        asympPassiveSNR 1024 2 1e-13
            (Real.sqrt (farFieldPathLoss 1e-3 dr 2))
            (Real.sqrt (farFieldPathLoss 1e-3 20 2)) ≤
          asympActiveSNR 1024 1 1 1e-13 1e-13
            (Real.sqrt (farFieldPathLoss 1e-3 dr 2))
            (Real.sqrt (farFieldPathLoss 1e-3 20 2)) := by
  intro drThresh
  set base : ℝ :=
    ((2 : ℝ) - 4 * (1024 : ℝ) * 1e-13) / (2 * (1024 : ℝ) * 2 * 1e-3) - (20 : ℝ) ^ (-2 : ℝ)
  have hbase_val : base = 0.4857812499 := by
    simp only [base]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hbase_pos : 0 < base := by rw [hbase_val]; norm_num
  have hthresh_eq : drThresh = Real.sqrt (base⁻¹) := by
    change base ^ (-(1 / 2 : ℝ)) = Real.sqrt (base⁻¹)
    rw [Real.rpow_neg hbase_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  have hthresh_bounds : (1.43 : ℝ) < drThresh ∧ drThresh < 1.44 := by
    rw [hthresh_eq]
    constructor
    · rw [Real.lt_sqrt (by norm_num), hbase_val]
      norm_num
    · rw [Real.sqrt_lt' (by norm_num), hbase_val]
      norm_num
  refine ⟨hthresh_bounds, fun dr hdr ↦ ?_⟩
  have hdr_pos : 0 < dr := lt_of_lt_of_le (by norm_num) hdr
  have hdr_pow : dr ^ (-2 : ℝ) ≤ (1.44 : ℝ) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdr_pos.le,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hdr 2)
  have hdr_pow_lt : (20 : ℝ) ^ (-2 : ℝ) + dr ^ (-2 : ℝ) <
      ((2 : ℝ) - 4 * (1024 : ℝ) * 1e-13) / (2 * (1024 : ℝ) * 2 * 1e-3) := by
    have h144 : (20 : ℝ) ^ (-2 : ℝ) + (1.44 : ℝ) ^ (-2 : ℝ) <
        ((2 : ℝ) - 4 * (1024 : ℝ) * 1e-13) / (2 * (1024 : ℝ) * 2 * 1e-3) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    linarith
  have hsum_pos : 0 < (20 : ℝ) ^ (-2 : ℝ) + dr ^ (-2 : ℝ) :=
    add_pos (Real.rpow_pos_of_pos (by norm_num) (-2)) (Real.rpow_pos_of_pos hdr_pos (-2))
  have heq9 : 2 * (1024 : ℝ) * 2 * 1e-3 / (2 - 4 * (1024 : ℝ) * 1e-13) ≤
      1 / ((20 : ℝ) ^ (-2 : ℝ) + dr ^ (-2 : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hsum_pos, one_mul]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (1024 : ℝ) * 2 * 1e-3)] at hdr_pow_lt
    linarith
  have hiff := (asympActiveSNR_ge_asympPassiveSNR_iff (N := 1024) (by norm_num)
    (L0 := 1e-3) (dt := 20) (dr := dr) (alpha := 2) (beta := 2) (P_max := 2) (σsq := 1e-13)
    (by norm_num) (by norm_num) hdr_pos (by norm_num) (by norm_num) (by norm_num)).2 heq9
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at hiff
  exact ⟨heq9, hiff⟩

end Papers.arxiv_2103_15154
