module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circle Measure, Trigonometric Orthogonality, and `L²(S¹, dφ/π)` Embeddings

This module formalizes the normalized circle measure `dν(φ) = dφ / π` on `[0, 2π)`, trigonometric
orthogonality identities, and `L²`/`L∞` embeddings used in Section 3.2 of Beneduci, Frion, and
Gazeau, *Quantum Description of Angles in the Plane* (`arXiv:2111.11501v2`), under standard Lean
axioms.

## Main declarations

- `circleMeasure`, `circleMeasure_univ`, `isFiniteMeasure_circleMeasure`: the measure `dφ / π`
  restricted to `[0, 2π)` (total mass `2`).
- `integral_circleMeasure_eq_intervalIntegral`, `integral_circleMeasure_eq_haarAddCircle`:
  identifications with interval integrals and normalized Haar measure on `AddCircle (2π)`.
- `integral_circleMeasure_cos_mul_cos`, `integral_circleMeasure_sin_mul_sin`,
  `integral_circleMeasure_cos_mul_sin`: trigonometric orthogonality relations on `[0, 2π)`.
- `circleL2`, `circleLinfty`, `inner_toLp_circle`, `inner_circleL2_eq`: continuous-function
  embeddings into `Lp ℝ 2 circleMeasure` and `Lp ℝ ∞ circleMeasure`.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 3.2:
normalized integration `∫₀^{2π} (·) dφ / π` and Fourier orthogonality on `S¹`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2111_11501

section CircleMeasureAndTrig

/-- Normalized circle measure `dν(φ) = dφ / π` on `[0, 2π)` (Section 3.2). -/
noncomputable def circleMeasure : Measure ℝ :=
  ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Set.Ico 0 (2 * Real.pi))

theorem circleMeasure_def :
    circleMeasure = ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Set.Ico 0 (2 * Real.pi)) := by rfl

@[simp]
theorem circleMeasure_univ : circleMeasure Set.univ = 2 := by
  rw [circleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    show Real.pi⁻¹ * (2 * Real.pi) = 2 by field_simp [Real.pi_pos.ne']]
  norm_num

@[simp]
theorem circleMeasure_real_univ : circleMeasure.real Set.univ = 2 := by
  rw [measureReal_def, circleMeasure_univ]; norm_num

instance isFiniteMeasure_circleMeasure : IsFiniteMeasure circleMeasure :=
  ⟨by rw [circleMeasure_univ]; exact ENNReal.ofNat_lt_top⟩

theorem integral_circleMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ φ, g φ ∂circleMeasure = Real.pi⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
  rw [circleMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]

/-- Connection between `circleMeasure` on `[0, 2π)` and the normalized Haar measure on
`AddCircle (2 * Real.pi)`. -/
theorem integral_circleMeasure_eq_haarAddCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : AddCircle (2 * Real.pi) → E) :
    ∫ φ, g (φ : AddCircle (2 * Real.pi)) ∂circleMeasure =
      (2 : ℝ) • ∫ θ : AddCircle (2 * Real.pi), g θ
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  rw [integral_circleMeasure_eq_intervalIntegral,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hpre := @AddCircle.integral_preimage (2 * Real.pi) ⟨Real.two_pi_pos⟩ E _ _ 0 g
  rw [zero_add] at hpre
  have hhaar := @AddCircle.integral_haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ E _ _ g
  rw [hpre, hhaar, smul_smul,
    show Real.pi⁻¹ = 2 * (2 * Real.pi)⁻¹ by field_simp [Real.pi_pos.ne']]

theorem integrable_circleMeasure_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g circleMeasure := by
  rw [circleMeasure_def, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr
    (inv_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top]
  exact ((hg.continuousOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self)

theorem memLp_top_circleMeasure_of_bound {g : ℝ → ℝ} (hg : AEStronglyMeasurable g circleMeasure)
    (C : ℝ) (hC : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ‖g φ‖ ≤ C) :
    MemLp g ∞ circleMeasure := by
  refine MemLp.of_bound hg C ?_
  rw [ae_iff, circleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ico]
  have hemp : {a | ¬‖g a‖ ≤ C} ∩ Set.Ico 0 (2 * Real.pi) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨hx, hmem⟩ ↦ hx (hC x hmem)
  rw [hemp, measure_empty, mul_zero]

theorem memLp_circleMeasure_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (p : ℝ≥0∞) :
    MemLp g p circleMeasure := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le) (hg.norm.continuousOn)
  refine MemLp.of_bound hg.aestronglyMeasurable ‖g x₀‖ ?_
  rw [ae_iff, circleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ico]
  have hemp : {a | ¬‖g a‖ ≤ ‖g x₀‖} ∩ Set.Ico 0 (2 * Real.pi) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨hlt, hx⟩ ↦ hlt (hx₀ (Set.Ico_subset_Icc_self hx))
  rw [hemp, measure_empty, mul_zero]

theorem intervalIntegral_cos_nat_mul_add {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * φ + α) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hprim : ∀ φ ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin ((n : ℝ) * t + α) / n)
        (Real.cos ((n : ℝ) * φ + α)) φ := by
    intro φ _
    have hd : HasDerivAt (fun t ↦ (n : ℝ) * t + α) n φ := by
      simpa using ((hasDerivAt_id φ).const_mul (n : ℝ)).add_const α
    have hsin := (Real.hasDerivAt_sin ((n : ℝ) * φ + α)).comp φ hd
    simpa only [Function.comp_def, mul_div_cancel_right₀ _ hnR] using hsin.div_const (n : ℝ)
  have hint : IntervalIntegrable (fun φ ↦ Real.cos ((n : ℝ) * φ + α)) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun φ ↦ Real.cos ((n : ℝ) * φ + α)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  have h2pi : (n : ℝ) * (2 * Real.pi) + α = ((n : ℝ) * 0 + α) + n * (2 * Real.pi) := by ring
  rw [h2pi, Real.sin_add_nat_mul_two_pi, sub_self]

theorem intervalIntegral_sin_nat_mul_add {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * φ + α) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hprim : ∀ φ ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun t ↦ -Real.cos ((n : ℝ) * t + α) / n)
        (Real.sin ((n : ℝ) * φ + α)) φ := by
    intro φ _
    have hd : HasDerivAt (fun t ↦ (n : ℝ) * t + α) n φ := by
      simpa using ((hasDerivAt_id φ).const_mul (n : ℝ)).add_const α
    have hcos := (Real.hasDerivAt_cos ((n : ℝ) * φ + α)).comp φ hd
    have hc := (hcos.neg).div_const (n : ℝ)
    simpa only [Function.comp_def, Pi.neg_apply, neg_mul, neg_neg,
      mul_div_cancel_right₀ _ hnR] using hc
  have hint : IntervalIntegrable (fun φ ↦ Real.sin ((n : ℝ) * φ + α)) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun φ ↦ Real.sin ((n : ℝ) * φ + α)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  have h2pi : (n : ℝ) * (2 * Real.pi) + α = ((n : ℝ) * 0 + α) + n * (2 * Real.pi) := by ring
  rw [h2pi, Real.cos_add_nat_mul_two_pi, sub_self]

theorem integral_circleMeasure_cos_nat_mul_add {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    ∫ φ, Real.cos ((n : ℝ) * φ + α) ∂circleMeasure = 0 := by
  rw [integral_circleMeasure_eq_intervalIntegral, smul_eq_mul,
    intervalIntegral_cos_nat_mul_add hn α, mul_zero]

theorem integral_circleMeasure_sin_nat_mul_add {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    ∫ φ, Real.sin ((n : ℝ) * φ + α) ∂circleMeasure = 0 := by
  rw [integral_circleMeasure_eq_intervalIntegral, smul_eq_mul,
    intervalIntegral_sin_nat_mul_add hn α, mul_zero]

theorem integral_circleMeasure_cos_mul_cos {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (α β : ℝ) :
    ∫ φ, Real.cos ((a : ℝ) * φ + α) * Real.cos ((b : ℝ) * φ + β) ∂circleMeasure =
      if a = b then Real.cos (α - β) else 0 := by
  have heq : (fun φ ↦ Real.cos ((a : ℝ) * φ + α) * Real.cos ((b : ℝ) * φ + β)) =
      fun φ ↦ (1 / 2 : ℝ) * Real.cos (((a + b : ℕ) : ℝ) * φ + (α + β)) +
        (1 / 2 : ℝ) * Real.cos (((a : ℝ) - b) * φ + (α - β)) := by
    ext φ
    have h := Real.two_mul_cos_mul_cos ((a : ℝ) * φ + α) ((b : ℝ) * φ + β)
    rw [show ((a : ℝ) * φ + α) + ((b : ℝ) * φ + β) = ((a + b : ℕ) : ℝ) * φ + (α + β) by
        push_cast; ring,
      show ((a : ℝ) * φ + α) - ((b : ℝ) * φ + β) = ((a : ℝ) - b) * φ + (α - β) by ring] at h
    linarith
  rw [heq, integral_add
    (integrable_circleMeasure_of_continuous (by fun_prop))
    (integrable_circleMeasure_of_continuous (by fun_prop)),
    integral_const_mul, integral_const_mul,
    integral_circleMeasure_cos_nat_mul_add (Nat.add_pos_left (Nat.pos_of_ne_zero ha) b).ne'
      (α + β),
    mul_zero, zero_add]
  split_ifs with hab
  · subst hab
    simp only [sub_self, zero_mul, zero_add, integral_const, circleMeasure_real_univ, smul_eq_mul]
    ring
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hcos : (fun φ ↦ Real.cos (((a : ℝ) - b) * φ + (α - β))) =
          fun φ ↦ Real.cos (((b - a : ℕ) : ℝ) * φ + (β - α)) := by
        ext φ
        rw [← Real.cos_neg, Nat.cast_sub hlt.le]
        congr 1; ring
      rw [hcos, integral_circleMeasure_cos_nat_mul_add (Nat.sub_ne_zero_of_lt hlt) (β - α),
        mul_zero]
    · have hcos : (fun φ ↦ Real.cos (((a : ℝ) - b) * φ + (α - β))) =
          fun φ ↦ Real.cos (((a - b : ℕ) : ℝ) * φ + (α - β)) := by
        ext φ; rw [Nat.cast_sub hgt.le]
      rw [hcos, integral_circleMeasure_cos_nat_mul_add (Nat.sub_ne_zero_of_lt hgt) (α - β),
        mul_zero]

theorem integral_circleMeasure_sin_mul_sin {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (α β : ℝ) :
    ∫ φ, Real.sin ((a : ℝ) * φ + α) * Real.sin ((b : ℝ) * φ + β) ∂circleMeasure =
      if a = b then Real.cos (α - β) else 0 := by
  have heq : (fun φ ↦ Real.sin ((a : ℝ) * φ + α) * Real.sin ((b : ℝ) * φ + β)) =
      fun φ ↦ (1 / 2 : ℝ) * Real.cos (((a : ℝ) - b) * φ + (α - β)) -
        (1 / 2 : ℝ) * Real.cos (((a + b : ℕ) : ℝ) * φ + (α + β)) := by
    ext φ
    have h := Real.two_mul_sin_mul_sin ((a : ℝ) * φ + α) ((b : ℝ) * φ + β)
    rw [show ((a : ℝ) * φ + α) + ((b : ℝ) * φ + β) = ((a + b : ℕ) : ℝ) * φ + (α + β) by
        push_cast; ring,
      show ((a : ℝ) * φ + α) - ((b : ℝ) * φ + β) = ((a : ℝ) - b) * φ + (α - β) by ring] at h
    linarith
  rw [heq, integral_sub
    (integrable_circleMeasure_of_continuous (by fun_prop))
    (integrable_circleMeasure_of_continuous (by fun_prop)),
    integral_const_mul, integral_const_mul,
    integral_circleMeasure_cos_nat_mul_add (Nat.add_pos_left (Nat.pos_of_ne_zero ha) b).ne'
      (α + β),
    mul_zero, sub_zero]
  split_ifs with hab
  · subst hab
    simp only [sub_self, zero_mul, zero_add, integral_const, circleMeasure_real_univ, smul_eq_mul]
    ring
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hcos : (fun φ ↦ Real.cos (((a : ℝ) - b) * φ + (α - β))) =
          fun φ ↦ Real.cos (((b - a : ℕ) : ℝ) * φ + (β - α)) := by
        ext φ
        rw [← Real.cos_neg, Nat.cast_sub hlt.le]
        congr 1; ring
      rw [hcos, integral_circleMeasure_cos_nat_mul_add (Nat.sub_ne_zero_of_lt hlt) (β - α),
        mul_zero]
    · have hcos : (fun φ ↦ Real.cos (((a : ℝ) - b) * φ + (α - β))) =
          fun φ ↦ Real.cos (((a - b : ℕ) : ℝ) * φ + (α - β)) := by
        ext φ; rw [Nat.cast_sub hgt.le]
      rw [hcos, integral_circleMeasure_cos_nat_mul_add (Nat.sub_ne_zero_of_lt hgt) (α - β),
        mul_zero]

theorem integral_circleMeasure_cos_mul_sin {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (α β : ℝ) :
    ∫ φ, Real.cos ((a : ℝ) * φ + α) * Real.sin ((b : ℝ) * φ + β) ∂circleMeasure =
      if a = b then -Real.sin (α - β) else 0 := by
  have heq : (fun φ ↦ Real.cos ((a : ℝ) * φ + α) * Real.sin ((b : ℝ) * φ + β)) =
      fun φ ↦ (1 / 2 : ℝ) * Real.sin (((a + b : ℕ) : ℝ) * φ + (α + β)) -
        (1 / 2 : ℝ) * Real.sin (((a : ℝ) - b) * φ + (α - β)) := by
    ext φ
    have h := Real.two_mul_sin_mul_cos ((b : ℝ) * φ + β) ((a : ℝ) * φ + α)
    have hsub : Real.sin (((b : ℝ) * φ + β) - ((a : ℝ) * φ + α)) =
        -Real.sin (((a : ℝ) - b) * φ + (α - β)) := by
      rw [← Real.sin_neg]; congr 1; ring
    have hadd : Real.sin (((b : ℝ) * φ + β) + ((a : ℝ) * φ + α)) =
        Real.sin (((a + b : ℕ) : ℝ) * φ + (α + β)) := by
      push_cast; congr 1; ring
    rw [hsub, hadd] at h
    linarith
  rw [heq, integral_sub
    (integrable_circleMeasure_of_continuous (by fun_prop))
    (integrable_circleMeasure_of_continuous (by fun_prop)),
    integral_const_mul, integral_const_mul,
    integral_circleMeasure_sin_nat_mul_add (Nat.add_pos_left (Nat.pos_of_ne_zero ha) b).ne'
      (α + β),
    mul_zero, zero_sub]
  split_ifs with hab
  · subst hab
    simp only [sub_self, zero_mul, zero_add, integral_const, circleMeasure_real_univ, smul_eq_mul]
    ring
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hsin : (fun φ ↦ Real.sin (((a : ℝ) - b) * φ + (α - β))) =
          fun φ ↦ -Real.sin (((b - a : ℕ) : ℝ) * φ + (β - α)) := by
        ext φ
        rw [← Real.sin_neg, Nat.cast_sub hlt.le]
        congr 1; ring
      rw [hsin, integral_neg,
        integral_circleMeasure_sin_nat_mul_add (Nat.sub_ne_zero_of_lt hlt) (β - α),
        neg_zero, mul_zero, neg_zero]
    · have hsin : (fun φ ↦ Real.sin (((a : ℝ) - b) * φ + (α - β))) =
          fun φ ↦ Real.sin (((a - b : ℕ) : ℝ) * φ + (α - β)) := by
        ext φ; rw [Nat.cast_sub hgt.le]
      rw [hsin, integral_circleMeasure_sin_nat_mul_add (Nat.sub_ne_zero_of_lt hgt) (α - β),
        mul_zero, neg_zero]

lemma circleMeasure_shift_integral {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
    (φ₀ : ℝ) :
    ∫ φ, g (φ + φ₀) ∂circleMeasure = ∫ φ, g φ ∂circleMeasure := by
  rw [integral_circleMeasure_eq_intervalIntegral, integral_circleMeasure_eq_intervalIntegral,
    smul_eq_mul, smul_eq_mul]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right g φ₀
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi) φ₀, hg.intervalIntegral_add_eq φ₀ 0, zero_add] at hshift
  exact hshift

/-- Embed a continuous function `g : ℝ → ℝ` into `Lp ℝ 2 circleMeasure`. -/
noncomputable def circleL2 {g : ℝ → ℝ} (hg : Continuous g) : Lp ℝ 2 circleMeasure :=
  (memLp_circleMeasure_of_continuous hg 2).toLp g

lemma circleL2_coeFn {g : ℝ → ℝ} (hg : Continuous g) :
    (circleL2 hg : ℝ → ℝ) =ᵐ[circleMeasure] g :=
  (memLp_circleMeasure_of_continuous hg 2).coeFn_toLp

/-- Embed a continuous function `g : ℝ → ℝ` into `Lp ℝ ∞ circleMeasure`. -/
noncomputable def circleLinfty {g : ℝ → ℝ} (hg : Continuous g) : Lp ℝ ∞ circleMeasure :=
  (memLp_circleMeasure_of_continuous hg ∞).toLp g

lemma circleLinfty_coeFn {g : ℝ → ℝ} (hg : Continuous g) :
    (circleLinfty hg : ℝ → ℝ) =ᵐ[circleMeasure] g :=
  (memLp_circleMeasure_of_continuous hg ∞).coeFn_toLp

lemma inner_toLp_circle {f g : ℝ → ℝ} (hf : MemLp f 2 circleMeasure)
    (hg : MemLp g 2 circleMeasure) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ φ, f φ * g φ ∂circleMeasure := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with φ hφ1 hφ2
  rw [hφ1, hφ2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  ring

lemma inner_circleL2_eq {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ⟪circleL2 hg₁, circleL2 hg₂⟫_ℝ = ∫ φ, g₁ φ * g₂ φ ∂circleMeasure := by
  simpa [circleL2] using
    inner_toLp_circle (memLp_circleMeasure_of_continuous hg₁ 2)
      (memLp_circleMeasure_of_continuous hg₂ 2)

end CircleMeasureAndTrig

end Papers.arxiv_2111_11501
