module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yampolsky, N. L. Harshman, Vanja
   Dunjko, Zaijong Hwang, Maxim Olshanii, "Quantum Chirikov criterion: Two particles in a box as
   a toy model for a quantum gas", arXiv:2104.12193 (v4), https://arxiv.org/abs/2104.12193, DOI:
   https://doi.org/10.21468/SciPostPhys.12.1.035. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12193.ClassicalAveraging
public import Mathlib.NumberTheory.Real.Irrational
import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Irrational-Slope Averaging and Classical Resonant Hamiltonian

Formalization of irrational-slope Cesàro time averages (via Weyl equidistribution) and the
rotated classical resonant Hamiltonian and separatrix criterion from Appendix A.2 of Yampolsky,
Harshman, Dunjko, Hwang, and Olshanii (`arXiv:2104.12193v4`) under standard Lean axioms.

## Main declarations

- `hasGreyProbability_irrational`, `hasTimeAveragedV_irrational`: irrational-slope Cesàro
  averages ($\mathrm{Prob}_{\mathrm{grey}} = 1 / 2$ and $\overline{V} = 0$).
- `rotatedCoord`, `rotatedMomentum`, `rotatedCoord_trajectoryPoint`,
  `classicalH0_rotatedMomentum`, `rotatedTransform_symplectic`: rotated resonant canonical
  coordinates (`\eqref{resonant_trajectory}`).
- `resonantKinetic_trueHalfPeriod_eq`, `resonantKinetic_paperHalfPeriod_ne`: exact canonical
  inertia matching for `trueHalfPeriod` and failure for `paperHalfPeriod` (line 852).
- `separatrix_bound_iff`, `separatrix_unbounded_iff`: classical resonance trapping and
  unbounded-motion criteria (`\eqref{calH_classical}`).

## Source correspondence

- Appendix A.2 (`\eqref{resonant_trajectory}`–`\eqref{calH_classical}`): irrational-slope
  averaging, rotated canonical coordinates, and separatrix criterion.

## Formalization Notes

- `qc_arXiv_v011.tex:852`: `l(p, q) = (p + q) L / \sqrt{p^2 + q^2}` (`paperHalfPeriod`) fails
  canonical inertia matching (`resonantKinetic_paperHalfPeriod_ne`), repaired by
  `trueHalfPeriod` (`resonantKinetic_trueHalfPeriod_eq`).
-/

public section

namespace Papers.arxiv_2104_12193

open Real MeasureTheory intervalIntegral
open scoped Matrix

/-! ### Irrational Slopes -/

private lemma offsetMod_eq_mul_fract_sub_one {L : ℝ} (hL : 0 < L) (y : ℝ) :
    offsetMod y (-L) (2 * L) = L * (2 * Int.fract ((y + L) / (2 * L)) - 1) := by
  rw [offsetMod_def, Int.fract, show y - -L = y + L by ring]; field_simp [hL.ne']; ring

private lemma offsetMod_mul_left {L : ℝ} (hL : 0 < L) (u : ℝ) :
    offsetMod (L * u) (-L) (2 * L) = L * offsetMod u (-1) 2 := by
  rw [offsetMod_def, offsetMod_def, show (L * u - -L) / (2 * L) = (u - -1) / 2 by
    field_simp [hL.ne']]; ring

private lemma measurable_sawWave : Measurable sawWave :=
  (funext sawWave_def : sawWave = fun ξ ↦ 1 - 2 * |offsetMod ξ (-1) 2|) ▸ measurable_const.sub
    (measurable_const.mul (continuous_abs.measurable.comp (measurable_offsetMod_comp
      measurable_id (-1) 2)))

private lemma abs_sawWave_le_one (ξ : ℝ) : |sawWave ξ| ≤ 1 := by
  have h := abs_offsetMod_neg_self_le ξ zero_lt_one; norm_num at h
  rw [sawWave_def]; exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (offsetMod ξ (-1) 2)]⟩

private lemma integral_sawWave_affine (c : ℝ) : ∫ τ in (0 : ℝ)..1, sawWave (2 * τ + c) = 0 := by
  have hi := intervalIntegrable_of_measurable_bounded measurable_sawWave abs_sawWave_le_one
  have h1 : ∫ τ in (0 : ℝ)..1, sawWave (2 * τ + c) =
      (2 : ℝ)⁻¹ * ∫ u in c..(c + 2), sawWave u := by
    rw [show (fun τ ↦ sawWave (2 * τ + c)) = fun τ ↦ sawWave (c + 2 * τ) by ext τ; ring,
      intervalIntegral.integral_comp_mul_left (fun u ↦ sawWave (c + u)) two_ne_zero,
      mul_zero, mul_one, intervalIntegral.integral_comp_add_left sawWave c, add_zero, smul_eq_mul]
  have h12 : ∫ u in (1 : ℝ)..2, sawWave u = -(∫ u in (0 : ℝ)..1, sawWave u) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      (intervalIntegral.integral_comp_add_right sawWave 1 (a := (0 : ℝ)) (b := 1)).symm
  rw [h1, ← sawWave_periodic.intervalIntegral_add_eq 0 c, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2), h12, add_neg_cancel,
    mul_zero]

/-- Irrational-slope time average: when $0 < p_1$ with $p_2 / p_1 \notin \mathbb{Q}$, the
grey-square probability is $1 / 2$ for every intercept $x_0$. -/
theorem hasGreyProbability_irrational {L p₁ p₂ : ℝ} (hL : 0 < L) (hp₁ : 0 < p₁)
    (hirr : Irrational (p₂ / p₁)) (x₀ : ℝ) : HasGreyProbability L p₁ p₂ x₀ (1 / 2) := by
  classical
  let r := Real.sqrt (p₁ ^ 2 + p₂ ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let P₁ := 2 * L * r / p₁; have hP₁ : 0 < P₁ := by positivity
  let S : Set ℝ := {s : ℝ | let x := trajectoryPoint p₁ p₂ x₀ s; isGreyPoint L x.1 x.2}
  have hS := measurableSet_isGreyPoint_traj L p₁ p₂ x₀
  let ρ₁ : ℝ → ℝ := fun τ ↦ offsetMod (x₀ * (p₂ / r) + 2 * L * τ) (-L) (2 * L)
  let A : ℝ → ℝ := fun τ ↦ |ρ₁ τ| / L
  let s : ℝ → ℕ → ℝ :=
    fun τ n ↦ (n : ℝ) * (p₂ / p₁) + (x₀ * (-p₁ / r) + 2 * L * τ * (p₂ / p₁) + L) / (2 * L)
  have hA_le (τ : ℝ) : A τ ≤ 1 := (div_le_one hL).mpr (abs_offsetMod_neg_self_le _ hL)
  have hnotS (τ : ℝ) (n : ℕ) : P₁ * ((n : ℝ) + τ) ∉ S ↔
      (1 - A τ) / 2 ≤ Int.fract (s τ n) ∧ Int.fract (s τ n) ≤ (1 + A τ) / 2 := by
    have hx1 :
        offsetMod (trajectoryPoint p₁ p₂ x₀ (P₁ * ((n : ℝ) + τ))).1 (-L) (2 * L) = ρ₁ τ := by
      rw [trajectoryPoint_def]; dsimp only
      rw [show x₀ * (p₂ / r) + P₁ * ((n : ℝ) + τ) * (p₁ / r) = x₀ * (p₂ / r) + 2 * L * τ +
        ((n : ℤ) : ℝ) * (2 * L) by dsimp [r, P₁]; push_cast; field_simp [hp₁.ne', hr.ne']; ring,
        offsetMod_add_int_mul]
    have h2 : offsetMod (trajectoryPoint p₁ p₂ x₀ (P₁ * ((n : ℝ) + τ))).2 (-L) (2 * L) =
        L * (2 * Int.fract (s τ n) - 1) := by
      rw [offsetMod_eq_mul_fract_sub_one hL, trajectoryPoint_def]; dsimp [r, P₁, s]
      congr 2; field_simp [hL.ne', hp₁.ne', hr.ne']; ring
    change ¬ isGreyPoint L _ _ ↔ _; rw [isGreyPoint_def, hx1, h2, not_lt, abs_mul,
      abs_of_pos hL, mul_comm L, ← le_div_iff₀ hL, abs_le]; dsimp [A]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let F : ℕ → ℝ → ℝ := fun N τ ↦
    (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, S.indicator (fun _ ↦ (1 : ℝ)) (P₁ * ((n : ℝ) + τ))
  have hF_meas (N : ℕ) : Measurable (F N) := measurable_const.mul (Finset.measurable_sum _
    fun _ _ ↦ (measurable_const.indicator hS).comp
      (measurable_const.mul (measurable_const.add measurable_id)))
  have hF_bd (N : ℕ) (τ : ℝ) : ‖F N τ‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [F]
    have hs : ∑ n ∈ Finset.range N, S.indicator (fun _ ↦ (1 : ℝ)) (P₁ * ((n : ℝ) + τ)) ≤ N := by
      simpa using Finset.sum_le_sum (s := Finset.range N) fun n _ ↦
        Set.indicator_apply_le' (s := S) (a := P₁ * ((n : ℝ) + τ)) (y := (1 : ℝ))
          (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp)
  have hae_rho : ∀ᵐ τ : ℝ ∂volume, ρ₁ τ ≠ 0 := by
    let pt : ℤ → ℝ := fun k ↦ ((k : ℝ) * (2 * L) - x₀ * (p₂ / r)) / (2 * L)
    have hsub : {τ : ℝ | ρ₁ τ = 0} ⊆ ⋃ k : ℤ, ({pt k} : Set ℝ) := fun τ hτ ↦ by
      rw [Set.mem_ofPred_eq] at hτ
      refine Set.mem_iUnion.mpr ⟨⌊(x₀ * (p₂ / r) + 2 * L * τ - -L) / (2 * L)⌋, ?_⟩
      dsimp [ρ₁] at hτ; rw [offsetMod_def] at hτ; rw [Set.mem_singleton_iff]
      dsimp [pt]; rw [eq_div_iff (by positivity)]; linarith
    simpa [ae_iff] using ((Set.countable_iUnion fun k : ℤ ↦
      Set.countable_singleton (pt k)).mono hsub).measure_zero volume
  have hF_lim : ∀ᵐ τ : ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      Filter.Tendsto (fun N ↦ F N τ) Filter.atTop (nhds (1 - A τ)) := by
    filter_upwards [ae_restrict_of_ae hae_rho] with τ hτ
    have heq := (Real.isEquidistributedModOne_iff_range (s τ)).mp
      ((Real.isEquidistributedModOne_nat_mul_add_iff (p₂ / p₁)
        ((x₀ * (-p₁ / r) + 2 * L * τ * (p₂ / p₁) + L) / (2 * L))).mpr hirr) ((1 - A τ) / 2)
      ((1 + A τ) / 2) (by linarith [hA_le τ]) (by linarith [div_pos (abs_pos.mpr hτ) hL])
      (by linarith [hA_le τ])
    rw [show (1 + A τ) / 2 - (1 - A τ) / 2 = A τ by ring] at heq
    refine (tendsto_const_nhds.sub heq).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    let q : ℕ → Prop := fun n ↦ P₁ * ((n : ℝ) + τ) ∈ S
    have hc : (((Finset.range N).filter q).card +
        ((Finset.range N).filter fun n ↦ ¬q n).card : ℝ) = N := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.range N) q).trans
        (Finset.card_range N)
    simp only [q, hnotS] at hc; dsimp [F]; simp_rw [Set.indicator_apply]
    rw [Finset.sum_boole q, eq_sub_of_add_eq hc, mul_sub,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), one_div, mul_comm ((N : ℝ)⁻¹),
      ← div_eq_mul_inv]
  have hI_lim :
      Filter.Tendsto (fun N ↦ ∫ τ in (0 : ℝ)..1, F N τ) Filter.atTop (nhds (1 / 2)) := by
    have hA_saw :
        (fun τ : ℝ ↦ 1 - A τ) = fun τ ↦ (1 + sawWave (2 * τ + x₀ * (p₂ / r) / L)) / 2 := by
      ext τ; dsimp [A, ρ₁]
      rw [show x₀ * (p₂ / r) + 2 * L * τ = L * (2 * τ + x₀ * (p₂ / r) / L) by
          field_simp [hL.ne']; ring,
        offsetMod_mul_left hL, abs_mul, abs_of_pos hL, mul_div_cancel_left₀ _ hL.ne', sawWave_def]
      ring
    have hi_saw :
        IntervalIntegrable (fun τ : ℝ ↦ sawWave (2 * τ + x₀ * (p₂ / r) / L)) volume 0 1 :=
      intervalIntegrable_of_measurable_bounded (measurable_sawWave.comp
        ((measurable_const.mul measurable_id).add measurable_const))
        (fun _ ↦ abs_sawWave_le_one _) 0 1
    have hintA : ∫ τ in (0 : ℝ)..1, (1 - A τ) = 1 / 2 := by
      rw [hA_saw, intervalIntegral.integral_div, intervalIntegral.integral_add
        intervalIntegrable_const hi_saw, integral_sawWave_affine, add_zero,
        intervalIntegral.integral_const]; norm_num
    have hdc := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (fun N ↦ (hF_meas N).aestronglyMeasurable.restrict)
      (integrableOn_const (μ := volume) (s := Set.Ioc (0 : ℝ) 1) (C := 1) measure_Ioc_lt_top.ne)
      (fun N ↦ ae_of_all _ fun τ ↦ hF_bd N τ) hF_lim
    simp_rw [← intervalIntegral.integral_of_le zero_le_one] at hdc; rwa [hintA] at hdc
  have hiS := intervalIntegrable_indicator_one hS
  have hI_eq (N : ℕ) : ∫ τ in (0 : ℝ)..1, F N τ =
      (1 / (P₁ * (N : ℝ))) * ∫ t in (0 : ℝ)..(P₁ * (N : ℝ)), S.indicator (fun _ ↦ (1 : ℝ)) t := by
    have hfi (n : ℕ) : IntervalIntegrable
        (fun τ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (P₁ * ((n : ℝ) + τ))) volume 0 1 :=
      intervalIntegrable_of_measurable_bounded ((measurable_const.indicator hS).comp
        (measurable_const.mul (measurable_const.add measurable_id))) (C := 1) (fun _ ↦ by
        dsimp only [Function.comp_def]; rw [Set.indicator_apply]; split_ifs <;> norm_num) 0 1
    have hcov (n : ℕ) : ∫ τ in (0 : ℝ)..1, S.indicator (fun _ ↦ (1 : ℝ)) (P₁ * ((n : ℝ) + τ)) =
        P₁⁻¹ * ∫ t in (P₁ * (n : ℝ))..(P₁ * ((n + 1 : ℕ) : ℝ)),
          S.indicator (fun _ ↦ (1 : ℝ)) t := by
      have h1 := intervalIntegral.integral_comp_mul_left
        (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) (P₁ * (n : ℝ) + x)) hP₁.ne' (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_comp_add_left
        (S.indicator fun _ ↦ (1 : ℝ)) (P₁ * n), add_zero,
        show P₁ * (n : ℝ) + P₁ = P₁ * ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h1
      rw [← h1]; congr 1; ext τ; congr 1; ring
    dsimp [F]; rw [intervalIntegral.integral_const_mul,
      (intervalIntegral_finset_sum fun n _ ↦ hfi n).2, Finset.sum_congr rfl (fun n _ ↦ hcov n),
      ← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hiS _ _,
      Nat.cast_zero, mul_zero]; ring
  let I : ℕ → ℝ := fun N ↦ ∫ τ in (0 : ℝ)..1, F N τ
  have hfl_tend : Filter.Tendsto (fun T : ℝ ↦ ⌊T / P₁⌋₊) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr
      ⟨P₁ * (N : ℝ), fun T hT ↦ Nat.le_floor ((le_div_iff₀ hP₁).mpr (by linarith))⟩
  have hI_T := hI_lim.comp hfl_tend
  have hnat : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
        (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine hsub.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with N _
    field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]; ring
  have hsqz : ∀ᶠ T : ℝ in Filter.atTop,
      ((⌊T / P₁⌋₊ : ℝ) / ((⌊T / P₁⌋₊ : ℝ) + 1)) * I ⌊T / P₁⌋₊ ≤
        (1 / T) * ∫ t in (0 : ℝ)..T, S.indicator (fun _ ↦ (1 : ℝ)) t ∧
      (1 / T) * ∫ t in (0 : ℝ)..T, S.indicator (fun _ ↦ (1 : ℝ)) t ≤ I ⌊T / P₁⌋₊ + P₁ / T := by
    filter_upwards [Filter.eventually_ge_atTop P₁] with T hT
    let N := ⌊T / P₁⌋₊; have hN1 : 1 ≤ N := Nat.le_floor (by simpa using (one_le_div hP₁).mpr hT)
    have hT0 : 0 < T := hP₁.trans_le hT
    have hPN : P₁ * (N : ℝ) ≤ T := by
      linarith [(le_div_iff₀ hP₁).mp (Nat.floor_le (div_nonneg hT0.le hP₁.le))]
    have hTlt : T < P₁ * ((N : ℝ) + 1) := by
      linarith [(div_lt_iff₀ hP₁).mp (Nat.lt_floor_add_one (T / P₁))]
    have hnn (a b : ℝ) (hab : a ≤ b) :
        0 ≤ ∫ t in a..b, S.indicator (fun _ ↦ (1 : ℝ)) t :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hspl :=
      intervalIntegral.integral_add_adjacent_intervals (hiS 0 (P₁ * N)) (hiS (P₁ * N) T)
    have hlo : ((N : ℝ) / ((N : ℝ) + 1)) * I N ≤
        (1 / T) * ∫ t in (0 : ℝ)..T, S.indicator (fun _ ↦ (1 : ℝ)) t := by
      rw [show ((N : ℝ) / ((N : ℝ) + 1)) * I N = (1 / (P₁ * ((N : ℝ) + 1))) *
          ∫ t in (0 : ℝ)..(P₁ * (N : ℝ)), S.indicator (fun _ ↦ (1 : ℝ)) t by
          dsimp only [I]; rw [hI_eq N]; field_simp [hP₁.ne', show (N : ℝ) ≠ 0 by positivity]]
      exact mul_le_mul (one_div_le_one_div_of_le hT0 hTlt.le)
        (by linarith [hnn (P₁ * N) T hPN]) (hnn 0 (P₁ * N) (by positivity)) (by positivity)
    have htail :
        (1 / T) * ∫ t in (P₁ * (N : ℝ))..T, S.indicator (fun _ ↦ (1 : ℝ)) t ≤ P₁ / T := by
      have hm := intervalIntegral.integral_mono hPN (hiS _ T) intervalIntegrable_const
        fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
      exact (mul_le_mul_of_nonneg_left (show ∫ t in (P₁ * (N : ℝ))..T,
        S.indicator (fun _ ↦ (1 : ℝ)) t ≤ P₁ by linarith) (by positivity)).trans_eq (by ring)
    have hb1 : (1 / T) * ∫ t in (0 : ℝ)..(P₁ * N), S.indicator (fun _ ↦ (1 : ℝ)) t ≤ I N := by
      dsimp only [I]; rw [hI_eq N]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hPN)
        (hnn 0 (P₁ * N) (by positivity))
    exact ⟨hlo, by rw [← hspl, mul_add]; linarith⟩
  rw [hasGreyProbability_def]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (hnat.comp hfl_tend).mul hI_T)
    (by simpa using hI_T.add ((tendsto_const_nhds (x := P₁)).div_atTop Filter.tendsto_id))
    (hsqz.mono fun _ h ↦ h.1) (hsqz.mono fun _ h ↦ h.2)

/-- Vanishing time-averaged perturbation potential in the irrational-slope case. -/
theorem hasTimeAveragedV_irrational (sys : TwoParticleSystem) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₁₂ : p₁ < p₂) (hirr : Irrational (p₂ / p₁)) (x₀ : ℝ) :
    HasTimeAveragedV sys p₁ p₂ x₀ 0 := by
  simpa using (hasGreyProbability_iff_hasTimeAveragedV sys hp₁ hp₁₂ x₀ (1 / 2)).mp
    (hasGreyProbability_irrational sys.boxLength_pos hp₁ hirr x₀)

/-! ### Classical Resonant Hamiltonian and Separatrix Criterion -/

/-- Rotated configuration coordinates $(\mathfrak{x}_1', \mathfrak{x}_2')$ aligned with the
$p : q$ resonance direction. -/
noncomputable def rotatedCoord (p q : ℤ) (x₁ x₂ : ℝ) : ℝ × ℝ :=
  let r := Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
  (((p : ℝ) * x₁ - (q : ℝ) * x₂) / r, ((q : ℝ) * x₁ + (p : ℝ) * x₂) / r)

/-- Definitional formula for `rotatedCoord`. -/
lemma rotatedCoord_def (p q : ℤ) (x₁ x₂ : ℝ) :
    rotatedCoord p q x₁ x₂ = let r := Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
      (((p : ℝ) * x₁ - (q : ℝ) * x₂) / r, ((q : ℝ) * x₁ + (p : ℝ) * x₂) / r) := by rfl

/-- Rotated momentum coordinates $(\mathfrak{p}_1', \mathfrak{p}_2')$ aligned with the
$p : q$ resonance direction. -/
noncomputable def rotatedMomentum (p q : ℤ) (p₁ p₂ : ℝ) : ℝ × ℝ :=
  let r := Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
  (((p : ℝ) * p₁ - (q : ℝ) * p₂) / r, ((q : ℝ) * p₁ + (p : ℝ) * p₂) / r)

/-- Definitional formula for `rotatedMomentum`. -/
lemma rotatedMomentum_def (p q : ℤ) (p₁ p₂ : ℝ) :
    rotatedMomentum p q p₁ p₂ = let r := Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
      (((p : ℝ) * p₁ - (q : ℝ) * p₂) / r, ((q : ℝ) * p₁ + (p : ℝ) * p₂) / r) := by rfl

private lemma cast_sq_add_pos {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    (0 : ℝ) < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
  exact_mod_cast lt_of_le_of_ne (by positivity : (0 : ℤ) ≤ p ^ 2 + q ^ 2) hpq.symm

/-- Along a resonant trajectory with $p_2 / p_1 = p / q$ ($0 < p_1$, $0 < q$), the rotated
coordinates reduce identically to $(x_0, t)$. -/
theorem rotatedCoord_trajectoryPoint {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) {p q : ℤ} (hq : 0 < q)
    (hratio : p₂ / p₁ = (p : ℝ) / q) (x₀ t : ℝ) :
    let traj := trajectoryPoint p₁ p₂ x₀ t
    rotatedCoord p q traj.1 traj.2 = (x₀, t) := by
  have hq' : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have hp₂ : p₂ = p₁ * (p : ℝ) / q := by field_simp [hp₁.ne', hq'.ne'] at hratio ⊢; linarith
  have hr : Real.sqrt (p₁ ^ 2 + p₂ ^ 2) = (p₁ / q) * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    rw [show p₁ ^ 2 + p₂ ^ 2 = (p₁ / q) ^ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) by
        rw [hp₂]; field_simp [hq'.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hp₁ hq').le]
  have hR := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (p : ℝ) ^ 2 + (q : ℝ) ^ 2)).ne'
  dsimp only; rw [rotatedCoord_def, trajectoryPoint_def]; dsimp only; rw [hr, hp₂]
  ext <;> dsimp only <;> field_simp [hp₁.ne', hq'.ne', hR] <;>
    rw [Real.sq_sqrt (by positivity)] <;> ring

/-- Unperturbed kinetic energy invariance under rotation to resonant coordinates. -/
theorem classicalH0_rotatedMomentum (sys : TwoParticleSystem) {p q : ℤ}
    (hpq : p ^ 2 + q ^ 2 ≠ 0) (p₁ p₂ : ℝ) :
    let p' := rotatedMomentum p q p₁ p₂
    sys.classicalH0 p'.1 p'.2 = sys.classicalH0 p₁ p₂ := by
  have hpqr := cast_sq_add_pos hpq; have hR := (Real.sqrt_pos.mpr hpqr).ne'
  dsimp only; rw [rotatedMomentum_def, sys.classicalH0_def, sys.classicalH0_def]
  dsimp only; field_simp [hR]; rw [Real.sq_sqrt hpqr.le]; ring

/-- Orthonormality and orientation preservation ($O^T O = I_2$ and $\det O = 1$) of the
resonant rotation matrix. -/
theorem rotatedTransform_symplectic {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    let r := Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (p : ℝ) / r | 0, 1 => -(q : ℝ) / r
      | 1, 0 => (q : ℝ) / r | 1, 1 => (p : ℝ) / r
    Oᵀ * O = 1 ∧ O.det = 1 := by
  have hpqr := cast_sq_add_pos hpq; have hR := (Real.sqrt_pos.mpr hpqr).ne'
  dsimp only; constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hR] <;> rw [Real.sq_sqrt hpqr.le] <;> ring
  · rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]; field_simp [hR]
    rw [Real.sq_sqrt hpqr.le]; ring

/-- Exact matching between $\mathcal{I}^2 / (2\mathcal{J})$ with
$1/(2\mathcal{J}) = T_0(p^2 + q^2)/\hbar^2$ and $\mathfrak{p}_1'^2 / (2 M_0)$ under
$\mathcal{I} = \mathfrak{p}_1' l_{\mathrm{true}}(p, q) / \pi$. -/
theorem resonantKinetic_trueHalfPeriod_eq (sys : TwoParticleSystem) {p q : ℤ}
    (hpq : p ^ 2 + q ^ 2 ≠ 0) (p₁' : ℝ) :
    let invTwoJ := sys.energyScale * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / sys.hbar ^ 2
    let calI := p₁' * trueHalfPeriod sys.boxLength p q / π
    invTwoJ * calI ^ 2 = p₁' ^ 2 / (2 * sys.reducedMass) := by
  have hpqr := cast_sq_add_pos hpq; dsimp only; rw [trueHalfPeriod_def, sys.energyScale_def]
  field_simp [sys.hbar_pos.ne', sys.reducedMass_pos.ne', sys.boxLength_pos.ne', pi_ne_zero,
    (Real.sqrt_pos.mpr hpqr).ne']; rw [Real.sq_sqrt hpqr.le]; ring

/-- Failure of canonical inertia matching for `paperHalfPeriod`
whenever $|p + q| \neq 1$, $p_1' \neq 0$, and $p^2 + q^2 \neq 0$. -/
theorem resonantKinetic_paperHalfPeriod_ne (sys : TwoParticleSystem) {p q : ℤ}
    (hpq : p ^ 2 + q ^ 2 ≠ 0) (hne : |(p : ℝ) + q| ≠ 1) {p₁' : ℝ} (hp₁' : p₁' ≠ 0) :
    let invTwoJ := sys.energyScale * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / sys.hbar ^ 2
    let calI_paper := p₁' * paperHalfPeriod sys.boxLength p q / π
    invTwoJ * calI_paper ^ 2 ≠ p₁' ^ 2 / (2 * sys.reducedMass) := by
  have hpqr := cast_sq_add_pos hpq; dsimp only; rw [paperHalfPeriod_def, sys.energyScale_def]
  have heq : (sys.hbar ^ 2 * π ^ 2 / (2 * sys.reducedMass * sys.boxLength ^ 2) *
        ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / sys.hbar ^ 2) *
      (p₁' * (((p : ℝ) + q) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * sys.boxLength) / π) ^ 2 =
      ((p : ℝ) + q) ^ 2 * (p₁' ^ 2 / (2 * sys.reducedMass)) := by
    field_simp [sys.hbar_pos.ne', sys.reducedMass_pos.ne', sys.boxLength_pos.ne', pi_ne_zero,
      (Real.sqrt_pos.mpr hpqr).ne']; rw [Real.sq_sqrt hpqr.le]; ring
  rw [heq]; intro h; exact hne ((abs_eq zero_le_one).mpr (sq_eq_one_iff.mp (mul_right_cancel₀
    (div_pos (sq_pos_of_ne_zero hp₁') (mul_pos two_pos sys.reducedMass_pos)).ne'
    (h.trans (one_mul _).symm))))

private lemma separatrix_sq_helper (sys : TwoParticleSystem) {Ebar : ℝ} (hEbar : 0 ≤ Ebar)
    {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    let rhs := 2 * Real.sqrt sys.massDefect * Real.sqrt (sys.reducedMass * Ebar) /
      Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
    0 ≤ rhs ∧ ∀ p₁' : ℝ, p₁' ^ 2 / (2 * sys.reducedMass) +
        sys.massDefect * (-(Ebar / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))) -
      sys.massDefect * (Ebar / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) =
      (p₁' ^ 2 - rhs ^ 2) / (2 * sys.reducedMass) := by
  have hpqr := cast_sq_add_pos hpq; have hM := sys.reducedMass_pos
  have hε := sys.massDefect_mem_Ioo.1; dsimp only; refine ⟨by positivity, fun p₁' ↦ ?_⟩
  rw [show (2 * Real.sqrt sys.massDefect * Real.sqrt (sys.reducedMass * Ebar) /
        Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) ^ 2 =
      4 * sys.massDefect * (sys.reducedMass * Ebar) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hε.le,
      Real.sq_sqrt (mul_nonneg hM.le hEbar), Real.sq_sqrt hpqr.le]; ring]
  field_simp [hM.ne', hpqr.ne']; ring

/-- Classical resonance trapping (separatrix) criterion:
$|\mathfrak{p}_1'| < 2 \sqrt{\epsilon} \sqrt{M_0 \bar{E}} / \sqrt{p^2 + q^2}$
iff the minimum-potential effective energy is below $\epsilon \bar{E} / (p^2 + q^2)$. -/
theorem separatrix_bound_iff (sys : TwoParticleSystem) {Ebar : ℝ} (hEbar : 0 ≤ Ebar)
    {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) (p₁' : ℝ) :
    |p₁'| < 2 * Real.sqrt sys.massDefect * Real.sqrt (sys.reducedMass * Ebar) /
        Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ↔
      p₁' ^ 2 / (2 * sys.reducedMass) + sys.massDefect * (-(Ebar / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))) <
        sys.massDefect * (Ebar / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) := by
  obtain ⟨hrhs, hdiff⟩ := separatrix_sq_helper sys hEbar hpq; conv_rhs => rw [← sub_neg]
  rw [hdiff p₁', div_lt_iff₀ (mul_pos two_pos sys.reducedMass_pos), zero_mul, sub_lt_zero,
    sq_lt_sq, abs_of_nonneg hrhs]

/-- Classical unbounded-motion criterion:
$|\mathfrak{p}_1'| > 2 \sqrt{\epsilon} \sqrt{M_0 \bar{E}} / \sqrt{p^2 + q^2}$
iff the minimum-potential effective energy is above $\epsilon \bar{E} / (p^2 + q^2)$. -/
theorem separatrix_unbounded_iff (sys : TwoParticleSystem) {Ebar : ℝ} (hEbar : 0 ≤ Ebar)
    {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) (p₁' : ℝ) :
    2 * Real.sqrt sys.massDefect * Real.sqrt (sys.reducedMass * Ebar) /
        Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) < |p₁'| ↔
      sys.massDefect * (Ebar / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) <
        p₁' ^ 2 / (2 * sys.reducedMass) +
          sys.massDefect * (-(Ebar / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))) := by
  obtain ⟨hrhs, hdiff⟩ := separatrix_sq_helper sys hEbar hpq; conv_rhs => rw [← sub_pos]
  rw [hdiff p₁', lt_div_iff₀ (mul_pos two_pos sys.reducedMass_pos), zero_mul, sub_pos,
    sq_lt_sq, abs_of_nonneg hrhs]

end Papers.arxiv_2104_12193
