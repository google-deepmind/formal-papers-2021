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

public import Papers.arxiv_2104_12193.ClassicalUnfolding
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Classical Rational Time Averaging and Half-Period Erratum

Rational-slope Cesàro averages from Appendix A.2 of Yampolsky, Harshman, Dunjko, Hwang, and
Olshanii (`arXiv:2104.12193v4`) under standard Lean axioms, and the refutation of `l(p, q)`.

## Main declarations

- `trueHalfPeriod`, `paperHalfPeriod`, `hasGreyProbability_sameParity`,
  `hasTimeAveragedV_sameParity`, `hasGreyProbability_oppositeParity`,
  `hasGreyProbability_oppositeParity_even_halfPeriod`,
  `hasGreyProbability_oppositeParity_odd_halfPeriod`,
  `hasGreyProbability_oppositeParity_linear_interp`, `hasTimeAveragedV_oppositeParity`,
  `paperHalfPeriod_erratum_counterexample`.

## Source correspondence

- Appendix A.2 (`\eqref{time-averaged_potential}`): same-parity and opposite-parity Cesàro
  time averages (`hasGreyProbability_*`, `hasTimeAveragedV_*`).

## Formalization Notes

- `qc_arXiv_v011.tex:852`: `l(p, q) = (p + q) L / \sqrt{p^2 + q^2}` (`paperHalfPeriod`) fails
  opposite-parity rational averaging (`paperHalfPeriod_erratum_counterexample`), repaired by
  `trueHalfPeriod`.
-/

public section

namespace Papers.arxiv_2104_12193

open Real MeasureTheory intervalIntegral

/-! ### Resonant Half-Periods and Same-Parity Rational Slopes -/

/-- True resonant half-period $l_{\mathrm{true}}(p, q) = L / \sqrt{p^2 + q^2}$. -/
noncomputable def trueHalfPeriod (L : ℝ) (p q : ℤ) : ℝ :=
  L / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- Definitional formula for `trueHalfPeriod`. -/
lemma trueHalfPeriod_def (L : ℝ) (p q : ℤ) :
    trueHalfPeriod L p q = L / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by rfl

/-- Erroneous half-period formula $(p + q) L / \sqrt{p^2 + q^2}$ (containing an extraneous
$p + q$ factor relative to `trueHalfPeriod`). -/
noncomputable def paperHalfPeriod (L : ℝ) (p q : ℤ) : ℝ :=
  ((p : ℝ) + q) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * L

/-- Definitional formula for `paperHalfPeriod`. -/
lemma paperHalfPeriod_def (L : ℝ) (p q : ℤ) :
    paperHalfPeriod L p q = ((p : ℝ) + q) / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * L := by rfl

private lemma tendsto_cesaro_of_periodic {h : ℝ → ℝ} (hper : Function.Periodic h 1)
    (hm : Measurable h) (hb : ∀ τ, |h τ| ≤ 1) {P₀ : ℝ} (hP₀ : 0 < P₀) :
    Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, h (t / P₀))
      Filter.atTop (nhds (∫ τ in (0 : ℝ)..1, h τ)) := by
  have hint := intervalIntegrable_of_measurable_bounded hm hb 0 1
  let C₁ := sInf ((fun t ↦ ∫ x in (0 : ℝ)..t, h x) '' Set.Icc 0 1)
  let C₂ := sSup ((fun t ↦ ∫ x in (0 : ℝ)..t, h x) '' Set.Icc 0 1)
  let I₀ := ∫ x in (0 : ℝ)..1, h x
  have hdiv : Filter.Tendsto (fun T : ℝ ↦ P₀ / T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hfloor : Filter.Tendsto (fun T : ℝ ↦ (P₀ / T) * (⌊T / P₀⌋ : ℝ)) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv) tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    · exact (mul_lt_mul_of_pos_left (Int.sub_one_lt_floor (T / P₀))
        (div_pos hP₀ hT)).le.trans_eq' (by field_simp)
    · exact (mul_le_mul_of_nonneg_left (Int.floor_le (T / P₀))
        (div_pos hP₀ hT).le).trans_eq (by field_simp)
  have hlim (C : ℝ) : Filter.Tendsto (fun T : ℝ ↦ (P₀ / T) * C + (P₀ / T) * (⌊T / P₀⌋ : ℝ) * I₀)
      Filter.atTop (nhds I₀) := by simpa using (hdiv.mul_const C).add (hfloor.mul_const I₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim C₁) (hlim C₂) ?_ ?_ <;>
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT <;>
    rw [show (1 / T) * ∫ t in (0 : ℝ)..T, h (t / P₀) = (P₀ / T) * ∫ τ in (0 : ℝ)..(T / P₀), h τ by
      rw [intervalIntegral.integral_comp_div h hP₀.ne', zero_div, smul_eq_mul]; ring]
  · have hlo := hper.sInf_add_zsmul_le_integral_of_pos hint zero_lt_one (T / P₀)
    simp only [div_one, zsmul_eq_mul] at hlo
    linarith [mul_le_mul_of_nonneg_left hlo (div_pos hP₀ hT).le]
  · have hhi := hper.integral_le_sSup_add_zsmul_of_pos hint zero_lt_one (T / P₀)
    simp only [div_one, zsmul_eq_mul] at hhi
    linarith [mul_le_mul_of_nonneg_left hhi (div_pos hP₀ hT).le]

private lemma sign_neg_one_zpow (k : ℤ) : Real.sign ((-1 : ℝ) ^ k) = (-1 : ℝ) ^ k := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, (even_two_mul m).neg_one_zpow, Real.sign_one]
  · rw [Odd.neg_one_zpow ⟨m, rfl⟩, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]

private lemma neg_one_zpow_add_eq {a b : ℤ} (h : Odd (a + b)) :
    (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; rcases h with ⟨m, hm⟩
  rw [hm]; exact Odd.neg_one_zpow ⟨m, rfl⟩

private noncomputable def sgnSin (u : ℝ) : ℝ := Real.sign (Real.sin (π * u))

private lemma sgnSin_abs_le_one (u : ℝ) : |sgnSin u| ≤ 1 := abs_sign_le_one _

private lemma sgnSin_add_int (u : ℝ) (k : ℤ) : sgnSin (u + k) = (-1 : ℝ) ^ k * sgnSin u := by
  rw [sgnSin, sgnSin, show π * (u + (k : ℝ)) = π * u + (k : ℝ) * π by ring,
    Real.sin_add_int_mul_pi, real_sign_mul, sign_neg_one_zpow]

private lemma sgnSin_neg (u : ℝ) : sgnSin (-u) = -sgnSin u := by
  simp only [sgnSin, mul_neg, Real.sin_neg, Real.sign_neg]

private lemma measurable_sgnSin_affine (c m : ℝ) : Measurable (fun τ : ℝ ↦ sgnSin (m * τ + c)) :=
  measurable_sign_comp (Real.continuous_sin.measurable.comp
    (measurable_const.mul ((measurable_const.mul measurable_id).add measurable_const)))

private lemma sgnSin_eq_of_mem_Ioo {u : ℝ} {k : ℤ} (hu : u ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    sgnSin u = (-1 : ℝ) ^ k := by
  have hs : sgnSin (u - k) = 1 := Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos pi_pos (sub_pos.mpr hu.1))
    ((mul_lt_iff_lt_one_right pi_pos).mpr (by linarith [hu.2])))
  rw [show u = (u - k) + k by ring, sgnSin_add_int, hs, mul_one]

private lemma p1_lt_p2_of_ratio {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hratio : p₂ / p₁ = (p : ℝ) / q) : p₁ < p₂ := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp₂ : p₂ = p₁ * ((p : ℝ) / q) := by field_simp [hp₁.ne'] at hratio ⊢; linarith
  nlinarith [(one_lt_div hq').mpr (Nat.cast_lt.mpr hqp)]

private noncomputable def oppKernel (a b : ℕ) (R2 ξ τ : ℝ) : ℝ :=
  sgnSin ((a : ℝ) * τ + (b : ℝ) * ξ / (2 * R2)) * sgnSin ((b : ℝ) * τ - (a : ℝ) * ξ / (2 * R2))

private noncomputable def oppInt (a b : ℕ) (R2 ξ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, oppKernel a b R2 ξ τ

private lemma oppKernel_periodic {a b : ℕ} (hab : Even (a + b)) (R2 ξ : ℝ) :
    Function.Periodic (oppKernel a b R2 ξ) 1 := fun τ ↦ by
  simp only [oppKernel]; rw [show (a : ℝ) * (τ + 1) + (b : ℝ) * ξ / (2 * R2) =
      ((a : ℝ) * τ + (b : ℝ) * ξ / (2 * R2)) + (a : ℤ) by push_cast; ring,
    show (b : ℝ) * (τ + 1) - (a : ℝ) * ξ / (2 * R2) =
      ((b : ℝ) * τ - (a : ℝ) * ξ / (2 * R2)) + (b : ℤ) by push_cast; ring,
    sgnSin_add_int, sgnSin_add_int, mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  rcases hab with ⟨m, _⟩
  rw [show (a : ℤ) + b = 2 * (m : ℤ) by omega, (even_two_mul _).neg_one_zpow, one_mul]

private lemma oppKernel_measurable (a b : ℕ) (R2 ξ : ℝ) : Measurable (oppKernel a b R2 ξ) :=
  (measurable_sgnSin_affine _ _).mul (measurable_sgnSin_affine _ _)

private lemma oppKernel_bound (a b : ℕ) (R2 ξ τ : ℝ) : |oppKernel a b R2 ξ τ| ≤ 1 := by
  rw [oppKernel, abs_mul]; exact (mul_le_mul (sgnSin_abs_le_one _) (sgnSin_abs_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma rational_sign_traj_eq {L p₁ p₂ : ℝ} (hL : 0 < L) (hp₁ : 0 < p₁)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hratio : p₂ / p₁ = (p : ℝ) / q) (x₀ t : ℝ) :
    Real.sign (|offsetMod (trajectoryPoint p₁ p₂ x₀ t).2 (-L) (2 * L)| -
        |offsetMod (trajectoryPoint p₁ p₂ x₀ t).1 (-L) (2 * L)|) =
      oppKernel (p + q) (p - q) ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) (x₀ / trueHalfPeriod L p q)
        (t / (2 * L * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))) := by
  rw [sign_abs_offsetMod_sub_eq_sign_sin_mul hL, trajectoryPoint_def, oppKernel]
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq; let R := Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
  have hp₂ : p₂ = p₁ * (p : ℝ) / q := by field_simp [hp₁.ne', hq'.ne'] at hratio ⊢; linarith
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hr_eq : Real.sqrt (p₁ ^ 2 + p₂ ^ 2) = (p₁ / q) * R := by
    rw [show p₁ ^ 2 + p₂ ^ 2 = (p₁ / q) ^ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) by
        rw [hp₂]; field_simp [hq'.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hp₁ hq').le]
  have h1 : p₁ / Real.sqrt (p₁ ^ 2 + p₂ ^ 2) = q / R := by
    rw [hr_eq]; field_simp [hp₁.ne', hq'.ne', hR.ne']
  have h2 : p₂ / Real.sqrt (p₁ ^ 2 + p₂ ^ 2) = p / R := by
    rw [hr_eq, hp₂]; field_simp [hp₁.ne', hq'.ne', hR.ne']
  have hξ : x₀ / trueHalfPeriod L p q = x₀ * R / L := by
    rw [trueHalfPeriod_def]; simp only [Int.cast_natCast]; dsimp [R]; field_simp [hL.ne', hR.ne']
  simp only [neg_div, h1, h2, sgnSin]; congr 2 <;> congr 1 <;>
    rw [Nat.cast_add, Nat.cast_sub hqp.le, hξ] <;> dsimp [R] <;>
    field_simp [hL.ne', hR.ne'] <;> rw [Real.sq_sqrt (by positivity)] <;> ring

private lemma hasTimeAveragedSign_rational {L p₁ p₂ : ℝ} (hL : 0 < L) (hp₁ : 0 < p₁)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hratio : p₂ / p₁ = (p : ℝ) / q) (x₀ : ℝ) :
    HasTimeAveragedSign L p₁ p₂ x₀
      (oppInt (p + q) (p - q) ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) (x₀ / trueHalfPeriod L p q)) := by
  rw [hasTimeAveragedSign_def]
  refine (tendsto_cesaro_of_periodic (P₀ := 2 * L * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
    (oppKernel_periodic ⟨p, by omega⟩ _ _) (oppKernel_measurable _ _ _ _)
    (oppKernel_bound _ _ _ _) (by positivity)).congr fun T ↦ by
    congr 1; exact (intervalIntegral.integral_congr fun t _ ↦
      rational_sign_traj_eq hL hp₁ hq hqp hratio x₀ t).symm

/-- Same-parity rational resonance: for coprime $0 < q < p$ with $p + q$ even
(both $p, q$ odd), the grey-square probability is $1 / 2$ for every intercept $x_0$. -/
theorem hasGreyProbability_sameParity {L p₁ p₂ : ℝ} (hL : 0 < L) (hp₁ : 0 < p₁)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) (heven : Even (p + q))
    (hratio : p₂ / p₁ = (p : ℝ) / q) (x₀ : ℝ) : HasGreyProbability L p₁ p₂ x₀ (1 / 2) := by
  rw [hasGreyProbability_iff_hasTimeAveragedSign hL hp₁
    (p1_lt_p2_of_ratio hp₁ hq hqp hratio) x₀ (1 / 2)]; norm_num only
  have hp_odd : Odd p := Nat.not_even_iff_odd.mp fun hp ↦ by
    have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp hp)
      (even_iff_two_dvd.mp ((Nat.even_add.mp heven).mp hp))
    rw [hcop] at h2; omega
  obtain ⟨k₁, hk₁⟩ := even_iff_two_dvd.mp heven
  let R2 := (p : ℝ) ^ 2 + (q : ℝ) ^ 2; let ξ := x₀ / trueHalfPeriod L p q
  let h := oppKernel (p + q) (p - q) R2 ξ
  have hhalf (τ : ℝ) : h (τ + 1 / 2) = -h τ := by
    dsimp [h, oppKernel]
    rw [show ((p + q : ℕ) : ℝ) * (τ + 1 / 2) + ((p - q : ℕ) : ℝ) * ξ / (2 * R2) =
        (((p + q : ℕ) : ℝ) * τ + ((p - q : ℕ) : ℝ) * ξ / (2 * R2)) + ((k₁ : ℤ) : ℝ) by
        rw [Nat.cast_add, show (p : ℝ) + q = 2 * ((k₁ : ℤ) : ℝ) from
          by exact_mod_cast (by omega : (p : ℤ) + q = 2 * k₁)]; ring,
      show ((p - q : ℕ) : ℝ) * (τ + 1 / 2) - ((p + q : ℕ) : ℝ) * ξ / (2 * R2) =
        (((p - q : ℕ) : ℝ) * τ - ((p + q : ℕ) : ℝ) * ξ / (2 * R2)) +
          (((k₁ : ℤ) - q : ℤ) : ℝ) by
        rw [Nat.cast_sub hqp.le, show (p : ℝ) - q = 2 * (((k₁ : ℤ) - q : ℤ) : ℝ) from
          by exact_mod_cast (by omega : (p : ℤ) - q = 2 * ((k₁ : ℤ) - q))]; ring,
      sgnSin_add_int, sgnSin_add_int, mul_mul_mul_comm, neg_one_zpow_add_eq (by
        rw [show (k₁ : ℤ) + ((k₁ : ℤ) - q) = (p : ℤ) by omega]
        rcases hp_odd with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩)]; ring
  have hs := intervalIntegral.integral_comp_add_right h (1 / 2) (a := 0) (b := 1 / 2)
  simp only [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hs
  have hi := intervalIntegrable_of_measurable_bounded
    (oppKernel_measurable (p + q) (p - q) R2 ξ) (oppKernel_bound (p + q) (p - q) R2 ξ)
  have hint0 : oppInt (p + q) (p - q) R2 ξ = 0 := by
    rw [oppInt, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1),
      ← hs]; simp_rw [hhalf, intervalIntegral.integral_neg]; ring
  have hres := hasTimeAveragedSign_rational hL hp₁ hq hqp hratio x₀; rwa [hint0] at hres

/-- Vanishing time-averaged perturbation potential in the same-parity rational case. -/
theorem hasTimeAveragedV_sameParity (sys : TwoParticleSystem) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) (heven : Even (p + q))
    (hratio : p₂ / p₁ = (p : ℝ) / q) (x₀ : ℝ) : HasTimeAveragedV sys p₁ p₂ x₀ 0 := by
  simpa using (hasGreyProbability_iff_hasTimeAveragedV sys hp₁
    (p1_lt_p2_of_ratio hp₁ hq hqp hratio) x₀ (1 / 2)).mp
    (hasGreyProbability_sameParity sys.boxLength_pos hp₁ hq hqp hcop heven hratio x₀)

/-! ### Opposite-Parity Rational Slopes -/

private lemma sum_neg_one_pow_div_add {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hcop : Nat.Coprime a b) : ∑ j ∈ Finset.Icc 1 (a - 1), (-1 : ℝ) ^ ((j * b) / a + j) = 0 := by
  have hterm (j : ℕ) : (-1 : ℝ) ^ ((j * b) / a + j) = (-1 : ℝ) ^ ((j * b) % a) := by
    have h1 : (-1 : ℝ) ^ (a * ((j * b) / a) + (j * b) % a) = (-1 : ℝ) ^ (b * j) := by
      rw [Nat.div_add_mod (j * b) a, mul_comm]
    rw [pow_add, pow_mul, ha.neg_one_pow, pow_mul, hb.neg_one_pow] at h1
    rw [pow_add, ← h1, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hdvd {x y : ℕ} (hx : x ∈ Finset.Icc 1 (a - 1)) (hy : y ∈ Finset.Icc 1 (a - 1))
      (hle : y ≤ x) (heq : (x * b) % a = (y * b) % a) : x = y := by
    rw [Finset.mem_Icc] at hx hy
    have := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right (Nat.sub_mul x y b ▸
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right b hle)).mp heq.symm)) (by omega); omega
  have hinj : Set.InjOn (fun j ↦ (j * b) % a) (Finset.Icc 1 (a - 1) : Set ℕ) :=
    fun j₁ hj₁ j₂ hj₂ heq ↦ by
      simp only [Finset.mem_coe] at hj₁ hj₂; rcases le_total j₂ j₁ with h | h <;>
        [exact hdvd hj₁ hj₂ h heq; exact (hdvd hj₂ hj₁ h heq.symm).symm]
  have him : (Finset.Icc 1 (a - 1)).image (fun j ↦ (j * b) % a) = Finset.Icc 1 (a - 1) := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn hinj).ge
    intro r hr; rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩; rw [Finset.mem_Icc] at hj ⊢
    refine ⟨Nat.pos_of_ne_zero fun hz ↦ ?_, Nat.le_sub_one_of_lt (Nat.mod_lt _ ha.pos)⟩
    have := Nat.eq_zero_of_dvd_of_lt
      (hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz)) (by omega); omega
  suffices h0 : ∀ m : ℕ, ∑ x ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ x = 0 by
    simp_rw [hterm]
    rw [← Finset.sum_image (f := fun r ↦ (-1 : ℝ) ^ r) fun x hx y hy h ↦ hinj hx hy h, him]
    rcases ha with ⟨m, rfl⟩; rw [Nat.add_sub_cancel]; exact h0 m
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]; norm_num

private lemma oppInt_add_one {a b : ℕ} (ha : Odd a) (hb : Odd b) (hcop : Nat.Coprime a b)
    {R2 : ℝ} (hR2 : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 2 * R2) (ξ : ℝ) :
    oppInt a b R2 (ξ + 1) = -oppInt a b R2 ξ := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.pos
  have hR2_pos : 0 < R2 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
  let Δ₁ : ℤ := Int.gcdB (a : ℤ) (b : ℤ); let Δ₂ : ℤ := -Int.gcdA (a : ℤ) (b : ℤ)
  have hcomb : (b : ℤ) * Δ₁ - (a : ℤ) * Δ₂ = 1 := by
    have hbez : (1 : ℤ) = (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) +
        (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) := by
      simpa [show Int.gcd (a : ℤ) (b : ℤ) = 1 from by exact_mod_cast hcop] using
        Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
    dsimp only [Δ₁, Δ₂]; linarith
  have hcomb_r : (b : ℝ) * (Δ₁ : ℝ) - (a : ℝ) * (Δ₂ : ℝ) = 1 := by exact_mod_cast hcomb
  have hodd_sum : Odd (Δ₁ + Δ₂) := by
    rcases ha with ⟨ka, hka⟩; rcases hb with ⟨kb, hkb⟩; refine ⟨Δ₂ - kb * Δ₁ + ka * Δ₂, ?_⟩
    linear_combination hcomb + Δ₂ * (by exact_mod_cast hka : (a : ℤ) = 2 * ka + 1) -
      Δ₁ * (by exact_mod_cast hkb : (b : ℤ) = 2 * kb + 1)
  let δτ : ℝ := ((Δ₁ : ℝ) - (b : ℝ) / (2 * R2)) / (a : ℝ)
  have hshift (τ : ℝ) : oppKernel a b R2 (ξ + 1) (τ + δτ) = -oppKernel a b R2 ξ τ := by
    dsimp only [oppKernel]; rw [show (a : ℝ) * (τ + δτ) + (b : ℝ) * (ξ + 1) / (2 * R2) =
        ((a : ℝ) * τ + (b : ℝ) * ξ / (2 * R2)) + Δ₁ by
        dsimp only [δτ]; field_simp [ha_pos.ne', hR2_pos.ne']; ring,
      show (b : ℝ) * (τ + δτ) - (a : ℝ) * (ξ + 1) / (2 * R2) =
        ((b : ℝ) * τ - (a : ℝ) * ξ / (2 * R2)) + Δ₂ by
        dsimp only [δτ]; field_simp [ha_pos.ne', hR2_pos.ne']
        linear_combination 2 * R2 * hcomb_r - hR2,
      sgnSin_add_int, sgnSin_add_int, mul_mul_mul_comm, neg_one_zpow_add_eq hodd_sum]; ring
  have hper := (oppKernel_periodic (ha.add_odd hb) R2 (ξ + 1)).intervalIntegral_add_eq 0 δτ
  have hc := intervalIntegral.integral_comp_add_right (oppKernel a b R2 (ξ + 1)) δτ
    (a := (0 : ℝ)) (b := 1); simp only [zero_add, add_comm (1 : ℝ) δτ] at hper hc
  rw [oppInt, oppInt, hper, ← hc]; simp_rw [hshift, intervalIntegral.integral_neg]

private lemma oppInt_neg {a b : ℕ} (ha : Odd a) (hb : Odd b) (R2 ξ : ℝ) :
    oppInt a b R2 (-ξ) = oppInt a b R2 ξ := by
  have hper := (oppKernel_periodic (ha.add_odd hb) R2 (-ξ)).intervalIntegral_add_eq 0 (-1)
  have hc := intervalIntegral.integral_comp_neg (f := oppKernel a b R2 (-ξ)) (a := 0) (b := 1)
  simp only [zero_add, show (-1 : ℝ) + 1 = 0 by norm_num, neg_zero] at hper hc
  rw [oppInt, oppInt, hper, ← hc]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [oppKernel, show (a : ℝ) * (-τ) + (b : ℝ) * (-ξ) / (2 * R2) =
      -((a : ℝ) * τ + (b : ℝ) * ξ / (2 * R2)) by ring, show (b : ℝ) * (-τ) - (a : ℝ) * (-ξ) /
      (2 * R2) = -((b : ℝ) * τ - (a : ℝ) * ξ / (2 * R2)) by ring, sgnSin_neg, neg_mul_neg]

private lemma tendsto_sign_of_ne_zero {g : ℕ → ℝ} {L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds L)) (hL : L ≠ 0) :
    Filter.Tendsto (fun n ↦ Real.sign (g n)) Filter.atTop (nhds (Real.sign L)) := by
  rcases lt_or_gt_of_ne hL with h | h <;> refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  · filter_upwards [hg.eventually (Iio_mem_nhds h)] with n hn
    rw [Real.sign_of_neg h, Real.sign_of_neg hn]
  · filter_upwards [hg.eventually (Ioi_mem_nhds h)] with n hn
    rw [Real.sign_of_pos h, Real.sign_of_pos hn]

private lemma oppInt_continuous {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {R2 : ℝ} :
    Continuous (oppInt a b R2) := by
  rw [continuous_iff_seqContinuous]; intro u ξ₀ hu
  simp only [Function.comp_def, oppInt, intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (fun n ↦ (oppKernel_measurable a b R2 (u n)).aestronglyMeasurable.restrict)
    (integrableOn_const (μ := volume) (s := Set.Ioc (0 : ℝ) 1) (C := 1) measure_Ioc_lt_top.ne)
    (fun n ↦ ae_of_all _ fun τ ↦
      by simpa [Real.norm_eq_abs] using oppKernel_bound a b R2 (u n) τ) ?_
  filter_upwards [ae_restrict_of_ae (ae_sin_affine_ne_zero (c := (b : ℝ) * ξ₀ / (2 * R2))
      (Nat.cast_pos.mpr ha).ne'), ae_restrict_of_ae (ae_sin_affine_ne_zero
      (c := -((a : ℝ) * ξ₀ / (2 * R2))) (Nat.cast_pos.mpr hb).ne')] with τ hτ1 hτ2
  exact (tendsto_sign_of_ne_zero (Real.continuous_sin.continuousAt.tendsto.comp
      ((((hu.const_mul (b : ℝ)).div_const (2 * R2)).const_add ((a : ℝ) * τ)).const_mul π))
      (by simpa [add_comm] using hτ1)).mul
    (tendsto_sign_of_ne_zero (Real.continuous_sin.continuousAt.tendsto.comp (((tendsto_const_nhds
      (x := (b : ℝ) * τ)).sub ((hu.const_mul (a : ℝ)).div_const (2 * R2))).const_mul π))
      (by simpa [sub_eq_add_neg, add_comm] using hτ2))

private lemma sgnSin_diff_pointwise {m : ℕ} (hm : 0 < m) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h12 : c₁ ≤ c₂) (hc₂ : c₂ < 1) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hne : ∀ j ∈ Finset.Icc 1 m, τ ≠ ((j : ℝ) - c₂) / m ∧ τ ≠ ((j : ℝ) - c₁) / m) :
    sgnSin ((m : ℝ) * τ + c₂) - sgnSin ((m : ℝ) * τ + c₁) =
      ∑ j ∈ Finset.Icc 1 m, (Set.Ioo (((j : ℝ) - c₂) / m) (((j : ℝ) - c₁) / m)).indicator
        (fun _ ↦ 2 * (-1 : ℝ) ^ j) τ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hex : ∃ j ∈ Finset.Icc 1 m, ((j : ℝ) - c₂) / m < τ ∧ τ < ((j : ℝ) - c₁) / m
  · rcases hex with ⟨j₀, hj₀, hlt1, hlt2⟩
    have hsum : ∑ j ∈ Finset.Icc 1 m, (Set.Ioo (((j : ℝ) - c₂) / m)
        (((j : ℝ) - c₁) / m)).indicator (fun _ ↦ 2 * (-1 : ℝ) ^ j) τ = 2 * (-1 : ℝ) ^ j₀ := by
      rw [Finset.sum_eq_single j₀]
      · exact Set.indicator_of_mem
          (s := Set.Ioo (((j₀ : ℝ) - c₂) / m) (((j₀ : ℝ) - c₁) / m)) ⟨hlt1, hlt2⟩ _
      · intro j _ hne_j; rw [Set.indicator_of_notMem]; intro hmem
        rcases lt_or_gt_of_ne hne_j with hlt | hlt
        · have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast hlt
          linarith [div_lt_div_of_pos_right (by linarith : (j : ℝ) - c₁ < j₀ - c₂) hm_pos, hmem.2]
        · have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast hlt
          linarith [div_lt_div_of_pos_right (by linarith : (j₀ : ℝ) - c₁ < j - c₂) hm_pos, hmem.1]
      · exact fun h ↦ absurd hj₀ h
    have ht1 := (div_lt_iff₀ hm_pos).mp hlt1; have ht2 := (lt_div_iff₀ hm_pos).mp hlt2
    have h0 : (-1 : ℝ) ^ j₀ = -((-1 : ℝ) ^ ((j₀ : ℤ) - 1)) := by
      rw [← zpow_natCast, show (j₀ : ℤ) = ((j₀ : ℤ) - 1) + 1 by ring,
        zpow_add_one₀ (by norm_num)]; ring
    rw [hsum, show sgnSin ((m : ℝ) * τ + c₂) = (-1 : ℝ) ^ j₀ by
        simpa [zpow_natCast] using sgnSin_eq_of_mem_Ioo (k := (j₀ : ℤ))
          ⟨by push_cast; linarith, by push_cast; linarith⟩,
      sgnSin_eq_of_mem_Ioo (k := (j₀ : ℤ) - 1)
        ⟨by push_cast; linarith, by push_cast; linarith⟩, h0]; ring
  · push Not at hex
    have hsum : ∑ j ∈ Finset.Icc 1 m, (Set.Ioo (((j : ℝ) - c₂) / m)
        (((j : ℝ) - c₁) / m)).indicator (fun _ ↦ 2 * (-1 : ℝ) ^ j) τ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Set.indicator_of_notMem]; intro hmem; exact (not_le.mpr hmem.2) (hex j hj hmem.1)
    let k : ℤ := ⌊(m : ℝ) * τ + c₁⌋; have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
    have hkm : k ≤ (m : ℤ) := Int.lt_add_one_iff.mp (Int.cast_lt (R := ℝ).mp
      (by push_cast; nlinarith [Int.floor_le ((m : ℝ) * τ + c₁)]))
    have hk_lt1 : (k : ℝ) < (m : ℝ) * τ + c₁ := by
      refine lt_of_le_of_ne (Int.floor_le _) fun heq ↦ ?_
      by_cases hkz : k = 0; · rw [hkz, Int.cast_zero] at heq; linarith [mul_pos hm_pos hτ0]
      · have : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
        exact (hne k.toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
          (by field_simp [hm_pos.ne']; linarith)
    have hk_lt2 : (m : ℝ) * τ + c₂ < (k : ℝ) + 1 := by
      by_cases hkeq : k = (m : ℤ); · rw [hkeq]; push_cast; nlinarith
      have hjmem : (k + 1).toNat ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hjc : ((k + 1).toNat : ℝ) = (k : ℝ) + 1 := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hlt_u : τ < (((k + 1).toNat : ℝ) - c₁) / m := by
        rw [lt_div_iff₀ hm_pos, hjc]; linarith [Int.lt_floor_add_one ((m : ℝ) * τ + c₁)]
      have hle_l : τ ≤ (((k + 1).toNat : ℝ) - c₂) / m :=
        le_of_not_gt fun hgt ↦ (not_le.mpr hlt_u) (hex _ hjmem hgt)
      linarith [(lt_div_iff₀ hm_pos).mp (lt_of_le_of_ne hle_l (hne _ hjmem).1)]
    rw [hsum, sgnSin_eq_of_mem_Ioo (k := k) ⟨hk_lt1, by linarith⟩,
      sgnSin_eq_of_mem_Ioo (k := k) ⟨by linarith, hk_lt2⟩, sub_self]

/-- Interval integrability and linearity of the interval integral for finite sums. -/
lemma intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ j ∈ s, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b ∧
      ∫ x in a..b, ∑ j ∈ s, f j x = ∑ j ∈ s, ∫ x in a..b, f j x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    have hfj := hf j (Finset.mem_insert_self j s)
    have hfs := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    refine ⟨by simpa [Finset.sum_insert hj] using hfj.add hfs.1, ?_⟩
    simp_rw [Finset.sum_insert hj]; rw [intervalIntegral.integral_add hfj hfs.1, hfs.2]

private lemma integral_sgnSin_diff_mul {m : ℕ} (hm : 0 < m) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h12 : c₁ ≤ c₂) (hc₂ : c₂ < 1) {g : ℝ → ℝ} (v : ℕ → ℝ)
    (hv : ∀ j ∈ Finset.Icc 1 m,
      ∀ τ ∈ Set.Ioo (((j : ℝ) - c₂) / m) (((j : ℝ) - c₁) / m), g τ = v j) :
    ∫ τ in (0 : ℝ)..1, (sgnSin ((m : ℝ) * τ + c₂) - sgnSin ((m : ℝ) * τ + c₁)) * g τ =
      ((c₂ - c₁) / m) * ∑ j ∈ Finset.Icc 1 m, 2 * (-1 : ℝ) ^ j * v j := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let l : ℕ → ℝ := fun j ↦ ((j : ℝ) - c₂) / m; let u : ℕ → ℝ := fun j ↦ ((j : ℝ) - c₁) / m
  have haeE : ∀ᵐ τ : ℝ ∂volume, τ ∉ ({0, 1} ∪ ⋃ j ∈ Finset.Icc 1 m, ({l j, u j} : Set ℝ)) := by
    have hE : ({0, 1} ∪ ⋃ j ∈ Finset.Icc 1 m, ({l j, u j} : Set ℝ)).Finite :=
      (Set.Finite.insert _ (Set.finite_singleton _)).union
        ((Finset.finite_toSet _).biUnion fun _ _ ↦ Set.Finite.insert _ (Set.finite_singleton _))
    rw [ae_iff, show {τ : ℝ | ¬ τ ∉ ({0, 1} ∪ ⋃ j ∈ Finset.Icc 1 m, ({l j, u j} : Set ℝ))} =
        {0, 1} ∪ ⋃ j ∈ Finset.Icc 1 m, ({l j, u j} : Set ℝ) by ext; exact not_not]
    exact hE.countable.measure_zero volume
  have hcongr : ∫ τ in (0 : ℝ)..1, (sgnSin ((m : ℝ) * τ + c₂) - sgnSin ((m : ℝ) * τ + c₁)) * g τ =
      ∫ τ in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 m,
        (Set.Ioo (l j) (u j)).indicator (fun _ ↦ 2 * (-1 : ℝ) ^ j * v j) τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [haeE] with τ hτ hIoc; rw [Set.uIoc_of_le zero_le_one] at hIoc
    have hne : ∀ j ∈ Finset.Icc 1 m, τ ≠ l j ∧ τ ≠ u j := fun j hj ↦
      ⟨fun h ↦ hτ (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, Or.inl h⟩)),
       fun h ↦ hτ (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, Or.inr h⟩))⟩
    rw [sgnSin_diff_pointwise hm hc₁ h12 hc₂ hIoc.1
      (lt_of_le_of_ne hIoc.2 fun h1 ↦ hτ (Or.inl (Or.inr h1))) hne, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; by_cases hmem : τ ∈ Set.Ioo (l j) (u j)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hv j hj τ hmem]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
  have hint : ∀ j ∈ Finset.Icc 1 m, IntervalIntegrable (fun τ ↦ (Set.Ioo (l j) (u j)).indicator
      (fun _ ↦ 2 * (-1 : ℝ) ^ j * v j) τ) volume 0 1 := fun j _ ↦
    intervalIntegrable_of_measurable_bounded (measurable_const.indicator measurableSet_Ioo)
      (C := |2 * (-1 : ℝ) ^ j * v j|)
      (fun τ ↦ by by_cases h : τ ∈ Set.Ioo (l j) (u j) <;> simp [h]) 0 1
  rw [hcongr, (intervalIntegral_finset_sum hint).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
  have hlu : l j ≤ u j := div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioo (l j) (u j) = Set.Ioo (l j) (u j) :=
    Set.inter_eq_right.mpr fun _ h ↦ ⟨(div_nonneg (by
      linarith [show (1 : ℝ) ≤ j from by exact_mod_cast hj.1]) hm_pos.le).trans_lt h.1,
      h.2.le.trans ((div_le_one hm_pos).mpr
        (by linarith [show (j : ℝ) ≤ m from by exact_mod_cast hj.2]))⟩
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, smul_eq_mul,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hlu),
    show u j - l j = (c₂ - c₁) / m by dsimp [l, u]; ring]

private lemma intervalIntegrable_sgnSin_diff_mul (m n c₁ c₂ d : ℝ) :
    IntervalIntegrable (fun τ ↦ (sgnSin (m * τ + c₂) - sgnSin (m * τ + c₁)) *
      sgnSin (n * τ + d)) volume 0 1 := intervalIntegrable_of_measurable_bounded
    (((measurable_sgnSin_affine _ _).sub (measurable_sgnSin_affine _ _)).mul
      (measurable_sgnSin_affine _ _)) (C := 2) (fun τ ↦ by
    change |(sgnSin (m * τ + c₂) - sgnSin (m * τ + c₁)) * sgnSin (n * τ + d)| ≤ 2; rw [abs_mul]
    exact (mul_le_mul ((abs_sub _ _).trans ((add_le_add (sgnSin_abs_le_one _)
      (sgnSin_abs_le_one _)).trans_eq (by norm_num)))
      (sgnSin_abs_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 2)) 0 1

private lemma sgnSin_of_div_Ioo {N D : ℕ} (hD : 0 < D) {y : ℝ}
    (hlo : (N : ℝ) / D < y) (hhi : y < ((N : ℝ) + 1) / D) : sgnSin y = (-1 : ℝ) ^ (N / D) := by
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD; have h1 : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / D :=
    (le_div_iff₀ hD').mpr (by exact_mod_cast Nat.div_mul_le_self N D)
  have h2 : ((N : ℝ) + 1) / D ≤ ((N / D : ℕ) : ℝ) + 1 := (div_le_iff₀ hD').mpr (by
    have hdm : (N / D) * D + N % D = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N D
    have := Nat.mod_lt N hD
    exact_mod_cast (by rw [Nat.add_mul, one_mul]; omega : N + 1 ≤ (N / D + 1) * D))
  have hs := sgnSin_eq_of_mem_Ioo (k := ((N / D : ℕ) : ℤ))
    ⟨by push_cast; exact h1.trans_lt hlo, by push_cast; exact hhi.trans_le h2⟩
  rwa [zpow_natCast] at hs

private lemma oppInt_sub_eq_of_Ioo {a b : ℕ} (ha : Odd a) (hb : Odd b) (hcop : Nat.Coprime a b)
    {R2 : ℝ} (hR2 : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 2 * R2)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (h12 : ξ₁ ≤ ξ₂) (hξ₂ : ξ₂ < 1) :
    oppInt a b R2 ξ₂ - oppInt a b R2 ξ₁ = -2 / ((a : ℝ) * b) * (ξ₂ - ξ₁) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.pos
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb.pos
  have hR2_pos : 0 < R2 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
  have h2R2 : 0 < 2 * R2 := by linarith
  have ha_le : (a : ℝ) ≤ a ^ 2 := by nlinarith [show (1 : ℝ) ≤ a from by exact_mod_cast ha.pos]
  have hb_le : (b : ℝ) ≤ b ^ 2 := by nlinarith [show (1 : ℝ) ≤ b from by exact_mod_cast hb.pos]
  let α₁ := (b : ℝ) * ξ₁ / (2 * R2); let α₂ := (b : ℝ) * ξ₂ / (2 * R2)
  let β₂ := -((a : ℝ) * ξ₂ / (2 * R2))
  let d₁ := 1 - (a : ℝ) * ξ₂ / (2 * R2); let d₂ := 1 - (a : ℝ) * ξ₁ / (2 * R2)
  have hα₁ : 0 < α₁ := div_pos (mul_pos hb_pos hξ₁) h2R2
  have hα12 : α₁ ≤ α₂ := by dsimp [α₁, α₂]; gcongr
  have hα₂ : α₂ < 1 := (div_lt_one h2R2).mpr (by nlinarith)
  have hd₁ : 0 < d₁ := by dsimp [d₁]; rw [sub_pos, div_lt_one h2R2]; nlinarith
  have hd12 : d₁ ≤ d₂ := by dsimp [d₁, d₂]; gcongr
  have hd₂ : d₂ < 1 := by dsimp [d₂]; linarith [div_pos (mul_pos ha_pos hξ₁) h2R2]
  have hs (τ ξ : ℝ) : sgnSin ((b : ℝ) * τ - (a : ℝ) * ξ / (2 * R2)) =
      -sgnSin ((b : ℝ) * τ + (1 - (a : ℝ) * ξ / (2 * R2))) := by
    rw [show (b : ℝ) * τ - (a : ℝ) * ξ / (2 * R2) = ((b : ℝ) * τ + (1 - (a : ℝ) * ξ / (2 * R2))) +
      (-1 : ℤ) by push_cast; ring, sgnSin_add_int]; norm_num
  have hker_diff (τ : ℝ) : oppKernel a b R2 ξ₂ τ - oppKernel a b R2 ξ₁ τ =
      (sgnSin ((a : ℝ) * τ + α₂) - sgnSin ((a : ℝ) * τ + α₁)) * sgnSin ((b : ℝ) * τ + β₂) +
        (sgnSin ((b : ℝ) * τ + d₂) - sgnSin ((b : ℝ) * τ + d₁)) * sgnSin ((a : ℝ) * τ + α₁) := by
    dsimp [oppKernel, α₁, α₂, β₂, d₁, d₂]; rw [show (b : ℝ) * τ + -((a : ℝ) * ξ₂ / (2 * R2)) =
        (b : ℝ) * τ - (a : ℝ) * ξ₂ / (2 * R2) by ring, hs τ ξ₁, hs τ ξ₂]; ring
  let v₁ : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ ((j * b - 1) / a)
  have hv₁ : ∀ j ∈ Finset.Icc 1 a, ∀ τ ∈ Set.Ioo (((j : ℝ) - α₂) / a) (((j : ℝ) - α₁) / a),
      sgnSin ((b : ℝ) * τ + β₂) = v₁ j := fun j hj τ hτ ↦ by
    have hjb : 1 ≤ j * b := Nat.mul_pos (Finset.mem_Icc.mp hj).1 hb.pos
    have hid : (b : ℝ) * j - b * α₂ + a * β₂ = (j : ℝ) * b - ξ₂ := by
      dsimp [α₂, β₂]; field_simp [hR2_pos.ne']; linear_combination -ξ₂ * hR2
    have hpos : 0 < (b : ℝ) * α₁ - a * β₂ := by
      rw [show (b : ℝ) * α₁ - a * β₂ = ((b : ℝ) ^ 2 * ξ₁ + (a : ℝ) ^ 2 * ξ₂) / (2 * R2) by
        dsimp [α₁, β₂]; ring]; exact div_pos (by nlinarith) h2R2
    have := mul_lt_mul_of_pos_left ((div_lt_iff₀ ha_pos).mp hτ.1) hb_pos
    have := mul_lt_mul_of_pos_left ((lt_div_iff₀ ha_pos).mp hτ.2) hb_pos
    exact sgnSin_of_div_Ioo ha.pos
      (by rw [Nat.cast_sub hjb, Nat.cast_mul, Nat.cast_one, div_lt_iff₀ ha_pos]; linarith)
      (by rw [Nat.cast_sub hjb, Nat.cast_mul, Nat.cast_one, sub_add_cancel, lt_div_iff₀ ha_pos]
          linarith)
  let v₂ : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (((j - 1) * a) / b)
  have hv₂ : ∀ j ∈ Finset.Icc 1 b, ∀ τ ∈ Set.Ioo (((j : ℝ) - d₂) / b) (((j : ℝ) - d₁) / b),
      sgnSin ((a : ℝ) * τ + α₁) = v₂ j := fun j hj τ hτ ↦ by
    have hj1 := (Finset.mem_Icc.mp hj).1
    have ht1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hb_pos).mp hτ.1) ha_pos
    have ht2 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hb_pos).mp hτ.2) ha_pos
    have hid1 : (a : ℝ) * ((j : ℝ) - 1 + (a : ℝ) * ξ₁ / (2 * R2)) + b * α₁ =
        ((j : ℝ) - 1) * a + ξ₁ := by
      dsimp [α₁]; field_simp [hR2_pos.ne']; linear_combination ξ₁ * hR2
    have hid2 : (a : ℝ) * ((j : ℝ) - 1 + (a : ℝ) * ξ₂ / (2 * R2)) + b * α₁ =
        ((j : ℝ) - 1) * a + ((a : ℝ) ^ 2 * ξ₂ + (b : ℝ) ^ 2 * ξ₁) / (2 * R2) := by
      dsimp [α₁]; field_simp [hR2_pos.ne']; ring
    have hbound : ((a : ℝ) ^ 2 * ξ₂ + (b : ℝ) ^ 2 * ξ₁) / (2 * R2) < 1 :=
      (div_lt_one h2R2).mpr (by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)])
    exact sgnSin_of_div_Ioo hb.pos
      (by simp only [Nat.cast_mul, Nat.cast_sub hj1, Nat.cast_one, div_lt_iff₀ hb_pos]
          dsimp [d₂] at ht1; nlinarith)
      (by simp only [Nat.cast_mul, Nat.cast_sub hj1, Nat.cast_one, lt_div_iff₀ hb_pos]
          dsimp [d₁] at ht2; nlinarith)
  have int1 := integral_sgnSin_diff_mul ha.pos hα₁ hα12 hα₂ v₁ hv₁
  have int2 := integral_sgnSin_diff_mul hb.pos hd₁ hd12 hd₂ v₂ hv₂
  have hsum1 : ∑ j ∈ Finset.Icc 1 a, 2 * (-1 : ℝ) ^ j * v₁ j = -2 := by
    have ha1 := ha.pos; have hb1 := hb.pos
    rw [← Nat.sub_add_cancel ha1, Finset.sum_Icc_succ_top (by omega), Nat.sub_add_cancel ha1]
    have hcon : ∑ j ∈ Finset.Icc 1 (a - 1), 2 * (-1 : ℝ) ^ j * v₁ j =
        2 * ∑ j ∈ Finset.Icc 1 (a - 1), (-1 : ℝ) ^ ((j * b) / a + j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
      have hrem : 0 < (j * b) % a := Nat.pos_of_ne_zero fun hz ↦ by
        have := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz))
          (by omega : j < a); omega
      have := Nat.div_add_mod (j * b) a; have := Nat.mod_lt (j * b) ha1
      dsimp [v₁]; rw [show (j * b - 1) / a = (j * b) / a by
        rw [show j * b - 1 = ((j * b) % a - 1) + a * ((j * b) / a) by omega,
          Nat.add_mul_div_left _ _ ha1, Nat.div_eq_of_lt (by omega), zero_add], pow_add]; ring
    rw [hcon, sum_neg_one_pow_div_add ha hb hcop, mul_zero, zero_add]; dsimp [v₁]
    rw [show (a * b - 1) / a = b - 1 by
        rw [show a * b - 1 = (a - 1) + a * (b - 1) by zify [Nat.mul_pos ha1 hb1, ha1, hb1]; ring,
          Nat.add_mul_div_left _ _ ha1, Nat.div_eq_of_lt (by omega), zero_add],
      ha.neg_one_pow, show (-1 : ℝ) ^ (b - 1) = 1 by rcases hb with ⟨kb, rfl⟩; simp [pow_mul]]
    ring
  have hsum2 : ∑ j ∈ Finset.Icc 1 b, 2 * (-1 : ℝ) ^ j * v₂ j = -2 := by
    have hb1 := hb.pos; rw [show Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega, Finset.sum_insert (by simp)]
    have hshift : ∑ j ∈ Finset.Icc 2 b, 2 * (-1 : ℝ) ^ j * v₂ j =
        (-2) * ∑ k ∈ Finset.Icc 1 (b - 1), (-1 : ℝ) ^ ((k * a) / b + k) := by
      rw [show Finset.Icc 2 b = (Finset.Icc 1 (b - 1)).image (· + 1) by
          ext j; simp only [Finset.mem_image, Finset.mem_Icc]
          exact ⟨fun _ ↦ ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩, fun ⟨k, _, hk⟩ ↦ by omega⟩,
        Finset.sum_image (fun x _ y _ h ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [v₂]; rw [pow_add]; ring
    rw [hshift, sum_neg_one_pow_div_add hb ha hcop.symm, mul_zero, add_zero]; dsimp [v₂]; norm_num
  rw [hsum1] at int1; rw [hsum2] at int2
  have hi := fun ξ ↦ intervalIntegrable_of_measurable_bounded (oppKernel_measurable a b R2 ξ)
    (oppKernel_bound a b R2 ξ) 0 1
  rw [oppInt, oppInt, ← intervalIntegral.integral_sub (hi ξ₂) (hi ξ₁),
    intervalIntegral.integral_congr (fun τ _ ↦ hker_diff τ),
    intervalIntegral.integral_add (intervalIntegrable_sgnSin_diff_mul _ _ _ _ _)
      (intervalIntegrable_sgnSin_diff_mul _ _ _ _ _), int1, int2]
  dsimp [α₁, α₂, d₁, d₂]; field_simp [ha_pos.ne', hb_pos.ne', hR2_pos.ne']
  linear_combination (ξ₁ - ξ₂) * hR2

private lemma oppInt_eq_sawWave {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (hodd : Odd (p + q)) (ξ : ℝ) :
    oppInt (p + q) (p - q) ((p : ℝ) ^ 2 + q ^ 2) ξ = sawWave ξ / ((p : ℝ) ^ 2 - q ^ 2) := by
  let a := p + q; let b := p - q; let R2 : ℝ := (p : ℝ) ^ 2 + (q : ℝ) ^ 2
  have ha : Odd a := hodd; have hb : Odd b := by rcases hodd with ⟨m, _⟩; exact ⟨m - q, by omega⟩
  have hcop_ab : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd2 := Nat.coprime_two_right.mpr (ha.of_dvd_nat (Nat.gcd_dvd_left a b))
    exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd
      (hd2.dvd_of_dvd_mul_left ((show a + b = 2 * p by omega) ▸
        Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)))
      (hd2.dvd_of_dvd_mul_left ((show a - b = 2 * q by omega) ▸
        Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))))
  have hR2 : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 2 * R2 := by
    dsimp [a, b, R2]; rw [Nat.cast_add, Nat.cast_sub hqp.le]; ring
  have hab_eq : (a : ℝ) * b = (p : ℝ) ^ 2 - q ^ 2 := by
    dsimp [a, b]; rw [Nat.cast_add, Nat.cast_sub hqp.le]; ring
  have hcont : Continuous (oppInt a b R2) := oppInt_continuous ha.pos hb.pos
  have hdiff_Icc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      oppInt a b R2 t - oppInt a b R2 s = -2 / ((a : ℝ) * b) * (t - s) := by
    rcases eq_or_lt_of_le hst with rfl | hlt; · simp
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (t - s) / ((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_nhds_unique (((hcont.continuousAt.tendsto.comp
        (by simpa using (tendsto_const_nhds (x := t)).sub hinv)).sub
      (hcont.continuousAt.tendsto.comp
        (by simpa using (tendsto_const_nhds (x := s)).add hinv))).congr fun n ↦ ?_)
      (by simpa using (((tendsto_const_nhds (x := t - s)).sub (hinv.const_mul 2)).const_mul
        (-2 / ((a : ℝ) * b)))); have h2le : (2 : ℝ) / ((n : ℝ) + 3) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have h2d : 2 * ((t - s) / ((n : ℝ) + 3)) ≤ t - s := by
      rw [show 2 * ((t - s) / ((n : ℝ) + 3)) = (t - s) * (2 / ((n : ℝ) + 3)) by ring]; nlinarith
    have hd_pos : 0 < (t - s) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hlt) (by positivity)
    dsimp only [Function.comp_def]
    rw [oppInt_sub_eq_of_Ioo ha hb hcop_ab hR2 (by linarith) (by linarith) (by linarith)]; ring
  have h01_icc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      oppInt a b R2 t = (1 - 2 * t) / ((a : ℝ) * b) := by
    have h01 := hdiff_Icc 0 1 le_rfl zero_le_one le_rfl
    have h1_neg : oppInt a b R2 1 = -oppInt a b R2 0 := by
      simpa using oppInt_add_one ha hb hcop_ab hR2 0
    have h0_val : oppInt a b R2 0 = 1 / ((a : ℝ) * b) := by
      rw [h1_neg, sub_zero, mul_one] at h01
      linarith [show (-2 : ℝ) / ((a : ℝ) * b) = -2 * (1 / ((a : ℝ) * b)) by ring]
    have h := hdiff_Icc 0 t le_rfl ht.1 ht.2; rw [h0_val, sub_zero] at h
    linarith [show (1 - 2 * t) / ((a : ℝ) * b) = 1 / ((a : ℝ) * b) + -2 / ((a : ℝ) * b) * t
      by ring]
  have hIcc (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      oppInt a b R2 t = sawWave t / ((a : ℝ) * b) := by
    rw [sawWave_eq_of_mem_Icc ht]; by_cases ht0 : 0 ≤ t
    · rw [h01_icc t ⟨ht0, ht.2⟩, abs_of_nonneg ht0]
    · rw [← oppInt_neg ha hb R2 t, h01_icc (-t) ⟨by linarith, by linarith [ht.1]⟩,
        abs_of_neg (lt_of_not_ge ht0)]
  have hp : Function.Periodic (oppInt a b R2) 2 := fun y ↦ by
    rw [show y + 2 = (y + 1) + 1 by ring, oppInt_add_one ha hb hcop_ab hR2,
      oppInt_add_one ha hb hcop_ab hR2, neg_neg]
  let r := offsetMod ξ (-1) 2; let k : ℤ := ⌊(ξ - -1) / 2⌋
  have hdecomp : ξ = r + (k : ℝ) * 2 := by dsimp [r, k]; rw [offsetMod_def]; ring
  conv_lhs => rw [hdecomp]
  simpa [zsmul_eq_mul] using (hp.zsmul k r).trans (by
    rw [hIcc r ⟨(offsetMod_mem_Ico ξ (-1) two_pos).1,
      by linarith [(offsetMod_mem_Ico ξ (-1) two_pos).2]⟩,
      ← sawWave_add_int_mul_two r k, ← hdecomp, hab_eq])

/-- Opposite-parity rational resonance: when $p, q$ are coprime positive integers
with $q < p$ and $p + q$ odd, the grey-square probability equals
$\frac{1}{2} + \frac{\mathrm{saw}(x_0 / l_{\mathrm{true}}(p, q))}{2(p^2 - q^2)}$. -/
theorem hasGreyProbability_oppositeParity {L p₁ p₂ : ℝ} (hL : 0 < L) (hp₁ : 0 < p₁)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) (hodd : Odd (p + q))
    (hratio : p₂ / p₁ = (p : ℝ) / q) (x₀ : ℝ) :
    HasGreyProbability L p₁ p₂ x₀
      (1 / 2 + sawWave (x₀ / trueHalfPeriod L p q) / (2 * ((p : ℝ) ^ 2 - q ^ 2))) := by
  rw [hasGreyProbability_iff_hasTimeAveragedSign hL hp₁ (p1_lt_p2_of_ratio hp₁ hq hqp hratio)]
  have hne : (p : ℝ) ^ 2 - q ^ 2 ≠ 0 := by nlinarith [show (q : ℝ) < p from Nat.cast_lt.mpr hqp]
  rw [show 2 * (1 / 2 + sawWave (x₀ / trueHalfPeriod L p q) / (2 * ((p : ℝ) ^ 2 - q ^ 2))) - 1 =
      sawWave (x₀ / trueHalfPeriod L p q) / ((p : ℝ) ^ 2 - q ^ 2) by field_simp [hne]; ring,
    ← oppInt_eq_sawWave hq hqp hcop hodd]
  exact hasTimeAveragedSign_rational hL hp₁ hq hqp hratio x₀

private lemma hasGreyProbability_oppositeParity_shift {L p₁ p₂ : ℝ} (hL : 0 < L) (hp₁ : 0 < p₁)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) (hodd : Odd (p + q))
    (hratio : p₂ / p₁ = (p : ℝ) / q) (k : ℤ) (δ P : ℝ)
    (hP : 1 / 2 + sawWave (2 * δ) / (2 * ((p : ℝ) ^ 2 - q ^ 2)) = P) :
    HasGreyProbability L p₁ p₂ (2 * trueHalfPeriod L p q * ((k : ℝ) + δ)) P := by
  have h := hasGreyProbability_oppositeParity hL hp₁ hq hqp hcop hodd hratio
    (2 * trueHalfPeriod L p q * ((k : ℝ) + δ))
  have hne : trueHalfPeriod L p q ≠ 0 := by
    rw [trueHalfPeriod_def]; exact div_ne_zero hL.ne' (Real.sqrt_ne_zero'.mpr (by positivity))
  rwa [show 2 * trueHalfPeriod L p q * ((k : ℝ) + δ) / trueHalfPeriod L p q =
      2 * δ + (k : ℝ) * 2 by field_simp [hne]; ring, sawWave_add_int_mul_two, hP] at h

/-- Opposite-parity rational resonance at even multiples $x_0 = 2 l_{\mathrm{true}}(p, q) k$
($k \in \mathbb{Z}$): $\mathrm{Prob}_{\mathrm{grey}} = \frac{1}{2} + \frac{1}{2(p^2 - q^2)}$. -/
theorem hasGreyProbability_oppositeParity_even_halfPeriod {L p₁ p₂ : ℝ} (hL : 0 < L)
    (hp₁ : 0 < p₁) {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hodd : Odd (p + q)) (hratio : p₂ / p₁ = (p : ℝ) / q) (k : ℤ) :
    HasGreyProbability L p₁ p₂ (2 * trueHalfPeriod L p q * k)
      (1 / 2 + 1 / (2 * ((p : ℝ) ^ 2 - q ^ 2))) := by
  simpa using
    hasGreyProbability_oppositeParity_shift hL hp₁ hq hqp hcop hodd hratio k 0 _ (by norm_num)

/-- Opposite-parity rational resonance at half-integer shifts
$x_0 = 2 l_{\mathrm{true}}(p, q) (k + \frac{1}{2})$ ($k \in \mathbb{Z}$):
$\mathrm{Prob}_{\mathrm{grey}} = \frac{1}{2} - \frac{1}{2(p^2 - q^2)}$. -/
theorem hasGreyProbability_oppositeParity_odd_halfPeriod {L p₁ p₂ : ℝ} (hL : 0 < L)
    (hp₁ : 0 < p₁) {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hodd : Odd (p + q)) (hratio : p₂ / p₁ = (p : ℝ) / q) (k : ℤ) :
    HasGreyProbability L p₁ p₂ (2 * trueHalfPeriod L p q * ((k : ℝ) + 1 / 2))
      (1 / 2 - 1 / (2 * ((p : ℝ) ^ 2 - q ^ 2))) :=
  hasGreyProbability_oppositeParity_shift hL hp₁ hq hqp hcop hodd hratio k (1 / 2) _
    (by norm_num [neg_div, sub_eq_add_neg])

/-- Opposite-parity linear interpolation: at $x_0 = 2 l_{\mathrm{true}}(p, q) (k + \theta / 2)$
($\theta \in [0, 1]$), $\mathrm{Prob}_{\mathrm{grey}} = (1 - \theta) P_a + \theta P_b$. -/
theorem hasGreyProbability_oppositeParity_linear_interp {L p₁ p₂ : ℝ} (hL : 0 < L)
    (hp₁ : 0 < p₁) {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hodd : Odd (p + q)) (hratio : p₂ / p₁ = (p : ℝ) / q) (k : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let Pa := 1 / 2 + 1 / (2 * ((p : ℝ) ^ 2 - q ^ 2))
    let Pb := 1 / 2 - 1 / (2 * ((p : ℝ) ^ 2 - q ^ 2))
    HasGreyProbability L p₁ p₂ (2 * trueHalfPeriod L p q * ((k : ℝ) + θ / 2))
      ((1 - θ) * Pa + θ * Pb) :=
  hasGreyProbability_oppositeParity_shift hL hp₁ hq hqp hcop hodd hratio k (θ / 2) _ (by
    rw [show 2 * (θ / 2) = θ by ring, sawWave_eq_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩,
      abs_of_nonneg hθ.1]; ring)

/-- Time-averaged perturbation potential in the opposite-parity rational case, with
$\bar{E} = \eta^{(0)} (p_1^2 + p_2^2)$. -/
theorem hasTimeAveragedV_oppositeParity (sys : TwoParticleSystem) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) (hodd : Odd (p + q))
    (hratio : p₂ / p₁ = (p : ℝ) / q) (x₀ : ℝ) :
    let Ebar := sys.etaZero * (p₁ ^ 2 + p₂ ^ 2)
    HasTimeAveragedV sys p₁ p₂ x₀
      (-(Ebar / ((p : ℝ) ^ 2 + q ^ 2)) * sawWave (x₀ / trueHalfPeriod sys.boxLength p q)) := by
  have h := (hasGreyProbability_iff_hasTimeAveragedV sys hp₁
    (p1_lt_p2_of_ratio hp₁ hq hqp hratio) x₀ _).mp
    (hasGreyProbability_oppositeParity sys.boxLength_pos hp₁ hq hqp hcop hodd hratio x₀)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp₂ : p₂ = p₁ * (p : ℝ) / q := by field_simp [hp₁.ne', hq'.ne'] at hratio ⊢; linarith
  have hpq1 : (p : ℝ) ^ 2 - q ^ 2 ≠ 0 := by nlinarith [show (q : ℝ) < p from Nat.cast_lt.mpr hqp]
  rwa [show -sys.etaZero * (p₂ ^ 2 - p₁ ^ 2) * (2 * (1 / 2 +
      sawWave (x₀ / trueHalfPeriod sys.boxLength p q) / (2 * ((p : ℝ) ^ 2 - q ^ 2))) - 1) =
    -(sys.etaZero * (p₁ ^ 2 + p₂ ^ 2) / ((p : ℝ) ^ 2 + q ^ 2)) *
      sawWave (x₀ / trueHalfPeriod sys.boxLength p q) by
    rw [hp₂]; field_simp [hq'.ne', hpq1, show (p : ℝ) ^ 2 + q ^ 2 ≠ 0 by positivity]; ring] at h

/-! ### Erratum Counterexample for `paperHalfPeriod` -/

/-- Counterexample refuting `paperHalfPeriod`: at $L = 1$, $(p, q) = (2, 1)$,
$(p_1, p_2) = (1, 2)$, $x_0 = 2 / \sqrt{5}$, the formula yields $4 / 9$ whereas the true Cesàro
grey-square probability is $2 / 3$. -/
theorem paperHalfPeriod_erratum_counterexample :
    let x₀ : ℝ := 2 / Real.sqrt 5
    paperHalfPeriod 1 2 1 = 3 / Real.sqrt 5 ∧
      1 / 2 + sawWave (x₀ / paperHalfPeriod 1 2 1) / (2 * ((2 : ℝ) ^ 2 - (1 : ℝ) ^ 2)) = 4 / 9 ∧
      HasGreyProbability 1 1 2 x₀ (2 / 3) ∧ ¬ HasGreyProbability 1 1 2 x₀ (4 / 9) := by
  have h5 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)
  have hpp : paperHalfPeriod 1 2 1 = 3 / Real.sqrt 5 := by rw [paperHalfPeriod_def]; norm_num
  have htrue : HasGreyProbability 1 1 2 (2 / Real.sqrt 5) (2 / 3) := by
    have h := hasGreyProbability_oppositeParity_even_halfPeriod (L := 1) (p₁ := 1) (p₂ := 2)
      zero_lt_one zero_lt_one (p := 2) (q := 1) zero_lt_one one_lt_two (by decide) ⟨1, rfl⟩
      (by norm_num) 1
    rw [trueHalfPeriod_def] at h; norm_num [div_eq_mul_inv] at h; simpa [div_eq_mul_inv] using h
  refine ⟨hpp, ?_, htrue, fun hf ↦ ?_⟩
  · rw [hpp, show (2 / Real.sqrt 5) / (3 / Real.sqrt 5) = 2 / 3 by field_simp [h5],
      sawWave_eq_of_mem_Icc (by norm_num), abs_of_nonneg (by norm_num)]; norm_num
  · have := tendsto_nhds_unique ((hasGreyProbability_def _ _ _ _ _).mp htrue)
      ((hasGreyProbability_def _ _ _ _ _).mp hf); norm_num at this

end Papers.arxiv_2104_12193
