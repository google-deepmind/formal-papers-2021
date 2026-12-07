module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02059.RampApproximation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Equivalence of Optimal Values Between Problems `(P1)` and `(P2)`

This module proves that every `(P1)`-admissible trajectory can be approximated arbitrarily closely
in terminal Mayer objective by a `(P2)`-admissible trajectory with any prescribed initial heading
`θ0`, establishing sublevel and infimum equivalence between Problems `(P1)` and `(P2)` from
C. Yalçın Kaya, *Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`, Section 2).

## Main declarations

* `Papers.arxiv_2103_02059.approx_P2_of_isAdmissibleP1`: approximation of `(P1)`-admissible
  trajectories by `(P2)`-admissible trajectories with prescribed initial heading `θ0`.
* `Papers.arxiv_2103_02059.sublevel_P2_iff_P1`,
  `Papers.arxiv_2103_02059.nonempty_admissible_P2_iff_P1`,
  `Papers.arxiv_2103_02059.bddBelow_mayerObjective_P2_iff_P1`: sublevel, admissibility, and
  lower-boundedness equivalences between `(P2)` and `(P1)`.
* `Papers.arxiv_2103_02059.inf_mayerObjective_P2_eq_P1`: equality of Mayer objective infima
  for `(P2)` and `(P1)`.

## Source correspondence

* `bot6.tex`, Section 2 (relationship between `(P1)` and `(P2)`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2103_02059

section ProblemEquivalence

/-- **Approximation of `(P1)` by `(P2)`**: every `(P1)`-admissible trajectory can be approximated
arbitrarily closely in terminal Mayer objective by a `(P2)`-admissible trajectory starting at any
prescribed initial heading `θ0`. -/
theorem approx_P2_of_isAdmissibleP1 {tf v x0 y0 θ0 : ℝ} {st : Fin 5 → W12Interval tf}
    {θ : L2Interval tf} (h : IsAdmissibleP1 tf v x0 y0 st θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Fin 6 → W12Interval tf) (u : LinfInterval tf),
      IsAdmissibleP2 tf v x0 y0 θ0 s u ∧
      |mayerObjectiveP3 tf s - mayerObjectiveP1 tf st| < ε := by
  obtain ⟨htf, hv, h0, hnc, hode⟩ := h
  have hsol1 := ((isAdmissibleP1_iff_integral tf v x0 y0 st θ).mp
    ⟨htf, hv, h0, hnc, hode⟩).2.2.2.2
  set rep₁ := w12VecRep htf st
  let x₁ : ℝ → ℝ := fun t ↦ rep₁ t 0
  let y₁ : ℝ → ℝ := fun t ↦ rep₁ t 1
  have hx₁_cont : ContinuousOn x₁ (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf st)
  have hy₁_cont : ContinuousOn y₁ (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf st)
  let r₁ : ℝ → ℝ := fun t ↦ √(x₁ t ^ 2 + y₁ t ^ 2)
  have hr₁_cont : ContinuousOn r₁ (Icc 0 tf) :=
    ((hx₁_cont.pow 2).add (hy₁_cont.pow 2)).sqrt
  obtain ⟨tmin, htmin_mem, htmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr htf.le⟩ hr₁_cont
  set m : ℝ := r₁ tmin
  have hm : 0 < m := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity)
    (Ne.symm (hnc tmin htmin_mem)))
  have hm_le : ∀ t ∈ Icc 0 tf, m ≤ r₁ t := fun t ht ↦ htmin ht
  set R : ℝ := |x0| + |y0| + v * tf + 1
  have hR_pos : 0 < R := by positivity
  have hsol_xy : ∀ t ∈ Icc 0 tf,
      rep₁ t 0 = x0 + ∫ τ in (0 : ℝ)..t, v * Real.cos (θ τ) ∧
      rep₁ t 1 = y0 + ∫ τ in (0 : ℝ)..t, v * Real.sin (θ τ) := by
    intro t ht
    have hxt := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 0) (hsol1 t ht)
    have hyt := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 1) (hsol1 t ht)
    have hint_t : IntervalIntegrable (fun τ ↦ dynP1 v (rep₁ τ) (θ τ)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_dynP1 htf v st θ hnc).mono_set (Icc_subset_Icc_right ht.2))
    have hpx := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) hint_t
    have hpy := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) hint_t
    simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.add_apply, dynP1_0, dynP1_1]
      at hpx hpy hxt hyt
    rw [← hpx] at hxt; rw [← hpy] at hyt
    exact ⟨by simpa using hxt, by simpa using hyt⟩
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
  have htrig_bd : ∀ {f : ℝ → ℝ},
      (AEStronglyMeasurable f (volume.restrict (Icc 0 tf))) → (∀ τ, |f τ| ≤ 1) →
      ∀ t ∈ Icc 0 tf, ∀ c0 : ℝ, |c0| ≤ |x0| + |y0| →
      |c0 + ∫ τ in (0 : ℝ)..t, v * f τ| ≤ R := by
    intro f hf hbd t ht c0 hc0
    have hi : IntervalIntegrable (fun τ ↦ v * f τ) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      have hm := (hf.mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)).const_mul v
      exact Integrable.mono' (integrable_const v) hm (Eventually.of_forall fun τ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hv]
        exact mul_le_of_le_one_right hv.le (hbd τ))
    calc |c0 + ∫ τ in (0 : ℝ)..t, v * f τ|
      _ ≤ |c0| + |∫ τ in (0 : ℝ)..t, v * f τ| := abs_add_le _ _
      _ ≤ |c0| + ∫ τ in (0 : ℝ)..t, |v * f τ| :=
          add_le_add_right (intervalIntegral.abs_integral_le_integral_abs ht.1) _
      _ ≤ |c0| + ∫ _ in (0 : ℝ)..t, v := add_le_add_right (intervalIntegral.integral_mono_on ht.1
          hi.abs _root_.intervalIntegrable_const fun τ _ ↦ by
            rw [abs_mul, abs_of_pos hv]; exact mul_le_of_le_one_right hv.le (hbd τ)) _
      _ = |c0| + v * t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ R := by nlinarith [ht.2]
  have hx₁_le : ∀ t ∈ Icc 0 tf, |x₁ t| ≤ R := fun t ht ↦ by
    change |rep₁ t 0| ≤ R; rw [(hsol_xy t ht).1]
    exact htrig_bd (Real.continuous_cos.comp_aestronglyMeasurable (Lp.aestronglyMeasurable θ))
      (fun τ ↦ Real.abs_cos_le_one (θ τ)) t ht x0 (le_add_of_nonneg_right (abs_nonneg y0))
  have hy₁_le : ∀ t ∈ Icc 0 tf, |y₁ t| ≤ R := fun t ht ↦ by
    change |rep₁ t 1| ≤ R; rw [(hsol_xy t ht).2]
    exact htrig_bd (Real.continuous_sin.comp_aestronglyMeasurable (Lp.aestronglyMeasurable θ))
      (fun τ ↦ Real.abs_sin_le_one (θ τ)) t ht y0 (le_add_of_nonneg_left (abs_nonneg x0))
  set m₀ : ℝ := m / 2
  have hm₀ : 0 < m₀ := by positivity
  set D₀ : ℝ := m₀ ^ 4
  have hD₀ : 0 < D₀ := by positivity
  set K_z : ℝ := tf * (2 * R / D₀ + 16 * R ^ 5 / D₀ ^ 2) * v
  have hK_z : 0 ≤ K_z := by positivity
  set M_z : ℝ := tf * (R ^ 2 / D₀) + 1
  have hM_z : 0 < M_z := by positivity
  let η : ℝ := min (m / (4 * v)) (min 1 (ε / (8 * M_z * (K_z + 1))))
  have hη : 0 < η := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hη_m : 2 * v * η ≤ m / 2 := by
    have h1 : η ≤ m / (4 * v) := min_le_left _ _
    calc 2 * v * η ≤ 2 * v * (m / (4 * v)) := by gcongr
      _ = m / 2 := by field_simp [hv.ne']; norm_num
  obtain ⟨θ₂, w₂, M_w, hM_w, hw₂_bnd, hw₂_meas, hθ₂_sol, hθ₂_L1⟩ :=
    exists_smooth_ramp_approx htf (θ0 := θ0) θ hη
  have hθ₂_cont : ContinuousOn θ₂ (Icc 0 tf) := by
    have hw₂_int : IntegrableOn w₂ (Icc 0 tf) :=
      (integrable_const M_w).mono' hw₂_meas (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa [Real.norm_eq_abs] using hw₂_bnd t ht)
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le htf.le ▸ hw₂_int)
    rw [uIcc_of_le htf.le] at hprim
    exact (continuousOn_const.add hprim).congr fun t ht ↦ hθ₂_sol t ht
  let x₂ : ℝ → ℝ := fun t ↦ x0 + ∫ τ in (0 : ℝ)..t, v * Real.cos (θ₂ τ)
  let y₂ : ℝ → ℝ := fun t ↦ y0 + ∫ τ in (0 : ℝ)..t, v * Real.sin (θ₂ τ)
  have hx₂_cont : ContinuousOn x₂ (Icc 0 tf) := by
    have hint : IntegrableOn (fun τ ↦ v * Real.cos (θ₂ τ)) (uIcc 0 tf) := by
      rw [uIcc_of_le htf.le]
      exact (continuousOn_const.mul
        (Real.continuous_cos.comp_continuousOn hθ₂_cont)).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le htf.le] at hprim
    exact continuousOn_const.add hprim
  have hy₂_cont : ContinuousOn y₂ (Icc 0 tf) := by
    have hint : IntegrableOn (fun τ ↦ v * Real.sin (θ₂ τ)) (uIcc 0 tf) := by
      rw [uIcc_of_le htf.le]
      exact (continuousOn_const.mul
        (Real.continuous_sin.comp_continuousOn hθ₂_cont)).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le htf.le] at hprim
    exact continuousOn_const.add hprim
  have hxy_close : ∀ t ∈ Icc 0 tf, |x₂ t - x₁ t| ≤ v * η ∧ |y₂ t - y₁ t| ≤ v * η := by
    intro t ht
    have htr := abs_trig_int_sub_le hv hθ₂_cont hθ₂_L1 ht
    constructor
    · change |(x0 + ∫ τ in (0 : ℝ)..t, v * Real.cos (θ₂ τ)) - rep₁ t 0| ≤ v * η
      rw [(hsol_xy t ht).1, add_sub_add_left_eq_sub]
      exact htr.1
    · change |(y0 + ∫ τ in (0 : ℝ)..t, v * Real.sin (θ₂ τ)) - rep₁ t 1| ≤ v * η
      rw [(hsol_xy t ht).2, add_sub_add_left_eq_sub]
      exact htr.2
  have hr₂_lb : ∀ t ∈ Icc 0 tf, m₀ ≤ √(x₂ t ^ 2 + y₂ t ^ 2) := by
    intro t ht
    have hdiff : √(x₁ t ^ 2 + y₁ t ^ 2) - √(x₂ t ^ 2 + y₂ t ^ 2) ≤
        |x₂ t - x₁ t| + |y₂ t - y₁ t| := by
      have hvec : ‖!₂[x₁ t, y₁ t] - !₂[x₂ t, y₂ t]‖ ≤ |x₂ t - x₁ t| + |y₂ t - y₁ t| := by
        have hsq : ‖!₂[x₁ t, y₁ t] - !₂[x₂ t, y₂ t]‖ ^ 2 ≤ (|x₂ t - x₁ t| + |y₂ t - y₁ t|) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [add_sq]
          nlinarith [sq_abs (x₂ t - x₁ t), sq_abs (y₂ t - y₁ t), abs_sub_comm (x₁ t) (x₂ t),
            abs_sub_comm (y₁ t) (y₂ t), abs_nonneg (x₂ t - x₁ t), abs_nonneg (y₂ t - y₁ t)]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hn1 : ‖(!₂[x₁ t, y₁ t] : EuclideanSpace ℝ (Fin 2))‖ = √(x₁ t ^ 2 + y₁ t ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
      have hn2 : ‖(!₂[x₂ t, y₂ t] : EuclideanSpace ℝ (Fin 2))‖ = √(x₂ t ^ 2 + y₂ t ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
      have hrev := norm_sub_norm_le (!₂[x₁ t, y₁ t] : EuclideanSpace ℝ (Fin 2)) !₂[x₂ t, y₂ t]
      rw [hn1, hn2] at hrev
      exact hrev.trans hvec
    have h1 := (hxy_close t ht).1
    have h2 := (hxy_close t ht).2
    have hm_t : m ≤ √(x₁ t ^ 2 + y₁ t ^ 2) := hm_le t ht
    have hm0_eq : m₀ = m / 2 := rfl
    linarith
  have hnc₂ : ∀ t ∈ Icc 0 tf, x₂ t ^ 2 + y₂ t ^ 2 ≠ 0 := fun t ht ↦ by
    have hpos : 0 < √(x₂ t ^ 2 + y₂ t ^ 2) := hm₀.trans_le (hr₂_lb t ht)
    exact (Real.sqrt_pos.mp hpos).ne'
  have hD_lb : ∀ t ∈ Icc 0 tf, D₀ ≤ (x₂ t ^ 2 + y₂ t ^ 2) ^ 2 := fun t ht ↦ by
    have hm2 : m₀ ^ 2 ≤ x₂ t ^ 2 + y₂ t ^ 2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ x₂ t ^ 2 + y₂ t ^ 2)
      nlinarith [hr₂_lb t ht]
    simpa only [D₀, show (m₀ ^ 2) ^ 2 = m₀ ^ 4 by ring] using pow_le_pow_left₀ (by positivity) hm2 2
  have hD₁_lb : ∀ t ∈ Icc 0 tf, D₀ ≤ (x₁ t ^ 2 + y₁ t ^ 2) ^ 2 := fun t ht ↦ by
    have hm1 : m₀ ^ 2 ≤ x₁ t ^ 2 + y₁ t ^ 2 := by
      have hm_le_t : m₀ ≤ r₁ t := by
        have hmt : m ≤ r₁ t := hm_le t ht
        have hm0_eq : m₀ = m / 2 := rfl
        linarith
      have := Real.sq_sqrt (by positivity : 0 ≤ x₁ t ^ 2 + y₁ t ^ 2)
      nlinarith
    simpa only [D₀, show (m₀ ^ 2) ^ 2 = m₀ ^ 4 by ring] using pow_le_pow_left₀ (by positivity) hm1 2
  have hx₂_le : ∀ t ∈ Icc 0 tf, |x₂ t| ≤ R := fun t ht ↦
    htrig_bd ((Real.continuous_cos.comp_continuousOn hθ₂_cont).aestronglyMeasurable
      measurableSet_Icc) (fun τ ↦ Real.abs_cos_le_one (θ₂ τ)) t ht x0
      (le_add_of_nonneg_right (abs_nonneg y0))
  have hy₂_le : ∀ t ∈ Icc 0 tf, |y₂ t| ≤ R := fun t ht ↦
    htrig_bd ((Real.continuous_sin.comp_continuousOn hθ₂_cont).aestronglyMeasurable
      measurableSet_Icc) (fun τ ↦ Real.abs_sin_le_one (θ₂ τ)) t ht y0
      (le_add_of_nonneg_left (abs_nonneg x0))
  let z₁₂ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, x₂ τ ^ 2 / (x₂ τ ^ 2 + y₂ τ ^ 2) ^ 2
  let z₂₂ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, y₂ τ ^ 2 / (x₂ τ ^ 2 + y₂ τ ^ 2) ^ 2
  let z₃₂ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, x₂ τ * y₂ τ / (x₂ τ ^ 2 + y₂ τ ^ 2) ^ 2
  let X₂ : ℝ → EuclideanSpace ℝ (Fin 6) :=
    fun t ↦ !₂[x₂ t, y₂ t, θ₂ t, z₁₂ t, z₂₂ t, z₃₂ t]
  let u₂_fun : ℝ → ℝ := fun t ↦ v * w₂ t
  let G : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ dynP3 v (X₂ t) (u₂_fun t)
  have hden2 : ContinuousOn (fun t ↦ (x₂ t ^ 2 + y₂ t ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx₂_cont.pow 2).add (hy₂_cont.pow 2)).pow 2
  have hden2_ne : ∀ t ∈ Icc 0 tf, (x₂ t ^ 2 + y₂ t ^ 2) ^ 2 ≠ 0 :=
    fun t ht ↦ pow_ne_zero 2 (hnc₂ t ht)
  have hu₂_memLp : MemLp u₂_fun ⊤ (volume.restrict (Icc 0 tf)) :=
    memLp_top_of_bound (hw₂_meas.const_mul v) (v * M_w) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hv]
      exact mul_le_mul_of_nonneg_left (hw₂_bnd t ht) hv.le)
  have hG_memLp : MemLp G 2 (volume.restrict (Icc 0 tf)) := by
    have hG_meas : AEStronglyMeasurable G (volume.restrict (Icc 0 tf)) := by
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)
      have hcoord : ∀ i : Fin 6,
          AEStronglyMeasurable (fun t ↦ G t i) (volume.restrict (Icc 0 tf)) := by
        intro i
        fin_cases i
        · exact ((continuousOn_const.mul
            (Real.continuous_cos.comp_continuousOn hθ₂_cont)).aestronglyMeasurable
            measurableSet_Icc)
        · exact ((continuousOn_const.mul
            (Real.continuous_sin.comp_continuousOn hθ₂_cont)).aestronglyMeasurable
            measurableSet_Icc)
        · simpa [G, dynP3_2, u₂_fun, mul_div_cancel_left₀ _ hv.ne'] using hw₂_meas
        · exact ((hx₂_cont.pow 2).div hden2 hden2_ne).aestronglyMeasurable measurableSet_Icc
        · exact ((hy₂_cont.pow 2).div hden2 hden2_ne).aestronglyMeasurable measurableSet_Icc
        · exact ((hx₂_cont.mul hy₂_cont).div hden2 hden2_ne).aestronglyMeasurable measurableSet_Icc
      have hpi : AEStronglyMeasurable (fun t i ↦ G t i) (volume.restrict (Icc 0 tf)) :=
        aestronglyMeasurable_iff_aemeasurable_separable.mpr
          ⟨aemeasurable_pi_iff.mpr fun i ↦ (hcoord i).aemeasurable,
            ⟨univ, TopologicalSpace.isSeparable_univ_iff.mpr inferInstance,
              Eventually.of_forall fun _ ↦ mem_univ _⟩⟩
      exact e.symm.continuous.comp_aestronglyMeasurable hpi
    refine MemLp.of_bound hG_meas (√(2 * v ^ 2 + M_w ^ 2 + 3 * (R ^ 2 / D₀) ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
    have hx2t : |X₂ t 0| ≤ R := hx₂_le t ht
    have hy2t : |X₂ t 1| ≤ R := hy₂_le t ht
    have hDt : D₀ ≤ (X₂ t 0 ^ 2 + X₂ t 1 ^ 2) ^ 2 := hD_lb t ht
    have h0 : G t 0 ^ 2 ≤ v ^ 2 := by
      simp only [G, dynP3_0, mul_pow]
      nlinarith [Real.sin_sq_add_cos_sq (X₂ t 2), sq_nonneg (Real.sin (X₂ t 2))]
    have h1 : G t 1 ^ 2 ≤ v ^ 2 := by
      simp only [G, dynP3_1, mul_pow]
      nlinarith [Real.sin_sq_add_cos_sq (X₂ t 2), sq_nonneg (Real.cos (X₂ t 2))]
    have h2 : G t 2 ^ 2 ≤ M_w ^ 2 := by
      simp only [G, dynP3_2, u₂_fun, mul_div_cancel_left₀ _ hv.ne']
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM_w] using hw₂_bnd t ht)
    have h3 : G t 3 ^ 2 ≤ (R ^ 2 / D₀) ^ 2 := by
      simp only [G, dynP3_3]; refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), abs_of_nonneg (by positivity)]
      exact div_le_div₀ (by positivity)
        (sq_le_sq.mpr (hx2t.trans_eq (abs_of_pos hR_pos).symm)) hD₀ hDt
    have h4 : G t 4 ^ 2 ≤ (R ^ 2 / D₀) ^ 2 := by
      simp only [G, dynP3_4]; refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), abs_of_nonneg (by positivity)]
      exact div_le_div₀ (by positivity)
        (sq_le_sq.mpr (hy2t.trans_eq (abs_of_pos hR_pos).symm)) hD₀ hDt
    have h5 : G t 5 ^ 2 ≤ (R ^ 2 / D₀) ^ 2 := by
      simp only [G, dynP3_5]; refine sq_le_sq.mpr ?_
      have hnum : |X₂ t 0 * X₂ t 1| ≤ R ^ 2 := by
        rw [abs_mul, sq R]; exact mul_le_mul hx2t hy2t (abs_nonneg _) hR_pos.le
      rw [abs_div, abs_of_nonneg (sq_nonneg (X₂ t 0 ^ 2 + X₂ t 1 ^ 2)),
        abs_of_nonneg (div_nonneg (sq_nonneg R) hD₀.le)]
      exact div_le_div₀ (sq_nonneg R) hnum hD₀ hDt
    linarith
  have hX₂_sol : ∀ t ∈ Icc 0 tf, X₂ t = X₂ 0 + ∫ τ in (0 : ℝ)..t, G τ := fun t ht ↦ by
    have hG_int : IntegrableOn G (Icc 0 tf) := hG_memLp.integrable one_le_two
    have hint_t : IntervalIntegrable G volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hG_int.mono_set (Icc_subset_Icc_right ht.2))
    ext i
    have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) i) hint_t
    simp only [PiLp.add_apply, EuclideanSpace.proj, PiLp.proj_apply] at hproj ⊢
    rw [← hproj]
    fin_cases i
    · simp [X₂, G, x₂]
    · simp [X₂, G, y₂]
    · simp only [X₂, G, u₂_fun]
      change θ₂ t = θ₂ 0 + ∫ τ in (0 : ℝ)..t, dynP3 v (X₂ τ) (v * w₂ τ) 2
      have hd2 : (fun τ ↦ dynP3 v (X₂ τ) (v * w₂ τ) 2) = w₂ := by
        ext τ; simp [dynP3_2, mul_div_cancel_left₀ _ hv.ne']
      rw [hd2, show θ₂ 0 = θ0 by simpa using hθ₂_sol 0 (left_mem_Icc.mpr htf.le)]
      exact hθ₂_sol t ht
    · simp [X₂, G, z₁₂]
    · simp [X₂, G, z₂₂]
    · simp [X₂, G, z₃₂]
  obtain ⟨s, hs_rep, -⟩ := exists_w12Vec_of_eq_add_intervalIntegral htf hG_memLp hX₂_sol
  let u₂ : LinfInterval tf := hu₂_memLp.toLp u₂_fun
  have hX0 : X₂ 0 = !₂[x0, y0, θ0, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [X₂, x₂, y₂, z₁₂, z₂₂, z₃₂]
    simpa using hθ₂_sol 0 (left_mem_Icc.mpr htf.le)
  have hs_adm : IsAdmissibleP2 tf v x0 y0 θ0 s u₂ := by
    refine ⟨htf, hv, by rw [hs_rep 0 (left_mem_Icc.mpr htf.le), hX0],
      fun t ht ↦ by rw [hs_rep t ht]; exact hnc₂ t ht, ?_⟩
    have hX_ae :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        htf.le (hG_memLp.integrable one_le_two)).mpr fun t ht ↦ hX₂_sol t ht).2
    have heq_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 tf),
        HasDerivAt (w12VecRep htf s) (dynP3 v (w12VecRep htf s t) (u₂ t)) t := by
      have hX_Ioo := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hX_ae
      have hu_Ioo :=
        ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hu₂_memLp.coeFn_toLp
      filter_upwards [hX_Ioo, hu_Ioo, ae_restrict_mem measurableSet_Ioo] with t htX htu hmem
      have htIcc := Ioo_subset_Icc_self hmem
      have hev : X₂ =ᶠ[𝓝 t] w12VecRep htf s := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
        exact (hs_rep r (Ioo_subset_Icc_self hr)).symm
      have hd_t := htX.congr_of_eventuallyEq hev.symm
      rw [hs_rep t htIcc]; dsimp only [G] at hd_t
      change HasDerivAt (w12VecRep htf s) (dynP3 v (X₂ t) (u₂ t)) t
      have htu' : (u₂ t : ℝ) = u₂_fun t := htu
      rw [htu']; exact hd_t
    exact ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) heq_Ioo
  refine ⟨s, u₂, hs_adm, ?_⟩
  rw [mayerObjectiveP3_of_pos htf, mayerObjectiveP1_of_pos htf,
    hs_rep tf (right_mem_Icc.mpr htf.le)]
  change |mayerObjective (z₁₂ tf) (z₂₂ tf) (z₃₂ tf) -
      mayerObjective (rep₁ tf 2) (rep₁ tf 3) (rep₁ tf 4)| < ε
  have hz1_eq : rep₁ tf 2 = ∫ τ in (0 : ℝ)..tf, x₁ τ ^ 2 / (x₁ τ ^ 2 + y₁ τ ^ 2) ^ 2 := by
    have := (det_fisherMatrix_eq_aux (σ := 1) ⟨htf, hv, h0, hnc, hode⟩).2.1
    simpa [rep₁, x₁, y₁, fisherIntegrand22_def, fisherMatrix_11] using this.symm
  have hz2_eq : rep₁ tf 3 = ∫ τ in (0 : ℝ)..tf, y₁ τ ^ 2 / (x₁ τ ^ 2 + y₁ τ ^ 2) ^ 2 := by
    have := (det_fisherMatrix_eq_aux (σ := 1) ⟨htf, hv, h0, hnc, hode⟩).1
    simpa [rep₁, x₁, y₁, fisherIntegrand11_def, fisherMatrix_00] using this.symm
  have hz3_eq : rep₁ tf 4 = ∫ τ in (0 : ℝ)..tf, x₁ τ * y₁ τ / (x₁ τ ^ 2 + y₁ τ ^ 2) ^ 2 := by
    have := (det_fisherMatrix_eq_aux (σ := 1) ⟨htf, hv, h0, hnc, hode⟩).2.2.1
    rw [fisherMatrix_01'] at this
    simp only [one_pow, inv_one, one_mul, neg_inj] at this
    exact this.symm
  have hz_diff : |z₁₂ tf - rep₁ tf 2| ≤ K_z * η ∧ |z₂₂ tf - rep₁ tf 3| ≤ K_z * η ∧
      |z₃₂ tf - rep₁ tf 4| ≤ K_z * η := by
    have hK_eq : tf * (2 * R / D₀ + 16 * R ^ 5 / D₀ ^ 2) * (v * η) = K_z * η := by
      simp only [K_z]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hz1_eq, ← hK_eq]
      exact abs_integral_sq_div_sub_le htf hD₀ hR_pos.le (mul_nonneg hv.le hη.le)
        hx₁_cont hy₁_cont hx₂_cont hy₂_cont hnc hnc₂ hx₁_le hy₁_le hx₂_le hy₂_le
        hD₁_lb hD_lb hxy_close
    · rw [hz2_eq, ← hK_eq]
      have hnc' : ∀ τ ∈ Icc 0 tf, y₁ τ ^ 2 + x₁ τ ^ 2 ≠ 0 :=
        fun τ hτ ↦ by simpa only [add_comm] using hnc τ hτ
      have hnc₂' : ∀ τ ∈ Icc 0 tf, y₂ τ ^ 2 + x₂ τ ^ 2 ≠ 0 :=
        fun τ hτ ↦ by simpa only [add_comm] using hnc₂ τ hτ
      have hD1' : ∀ τ ∈ Icc 0 tf, D₀ ≤ (y₁ τ ^ 2 + x₁ τ ^ 2) ^ 2 :=
        fun τ hτ ↦ by simpa only [add_comm] using hD₁_lb τ hτ
      have hD2' : ∀ τ ∈ Icc 0 tf, D₀ ≤ (y₂ τ ^ 2 + x₂ τ ^ 2) ^ 2 :=
        fun τ hτ ↦ by simpa only [add_comm] using hD_lb τ hτ
      simpa only [add_comm (y₂ _ ^ 2), add_comm (y₁ _ ^ 2)] using
        abs_integral_sq_div_sub_le htf hD₀ hR_pos.le (mul_nonneg hv.le hη.le)
          hy₁_cont hx₁_cont hy₂_cont hx₂_cont hnc' hnc₂' hy₁_le hx₁_le hy₂_le hx₂_le
          hD1' hD2' (fun τ hτ ↦ ⟨(hxy_close τ hτ).2, (hxy_close τ hτ).1⟩)
    · rw [hz3_eq, ← hK_eq]
      exact abs_integral_mul_div_sub_le htf hD₀ hR_pos.le (mul_nonneg hv.le hη.le)
        hx₁_cont hy₁_cont hx₂_cont hy₂_cont hnc hnc₂ hx₁_le hy₁_le hx₂_le hy₂_le
        hD₁_lb hD_lb hxy_close
  have hz_bnd : ∀ {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 tf)),
      (∀ τ ∈ Icc 0 tf, |f τ| ≤ R ^ 2 / D₀) → |∫ τ in (0 : ℝ)..tf, f τ| ≤ M_z := by
    intro f hf hbd
    have hi : IntervalIntegrable f volume 0 tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hf.integrableOn_Icc
    calc |∫ τ in (0 : ℝ)..tf, f τ|
      _ ≤ ∫ τ in (0 : ℝ)..tf, |f τ| := intervalIntegral.abs_integral_le_integral_abs htf.le
      _ ≤ ∫ _ in (0 : ℝ)..tf, R ^ 2 / D₀ :=
          intervalIntegral.integral_mono_on htf.le hi.abs
            _root_.intervalIntegrable_const hbd
      _ = tf * (R ^ 2 / D₀) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ M_z := by simp only [M_z]; exact le_add_of_nonneg_right zero_le_one
  have hden1c : ContinuousOn (fun τ ↦ (x₁ τ ^ 2 + y₁ τ ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx₁_cont.pow 2).add (hy₁_cont.pow 2)).pow 2
  have hden1_ne : ∀ τ ∈ Icc 0 tf, (x₁ τ ^ 2 + y₁ τ ^ 2) ^ 2 ≠ 0 :=
    fun τ hτ ↦ pow_ne_zero 2 (hnc τ hτ)
  have hsq_R : ∀ z : ℝ, |z| ≤ R → |z ^ 2| ≤ R ^ 2 := fun z hz ↦ by
    rw [abs_of_nonneg (sq_nonneg z), ← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hmul_R : ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |a * b| ≤ R ^ 2 := fun a b ha hb ↦ by
    rw [abs_mul, sq R]
    exact mul_le_mul ha hb (abs_nonneg b) hR_pos.le
  have hdiv_bd : ∀ {a D : ℝ}, |a| ≤ R ^ 2 → D₀ ≤ D → |a / D| ≤ R ^ 2 / D₀ := by
    intro a D ha hD
    rw [abs_div, abs_of_pos (hD₀.trans_le hD)]
    exact div_le_div₀ (sq_nonneg R) ha hD₀ hD
  have hM2 : |rep₁ tf 3| ≤ M_z := by
    rw [hz2_eq]
    exact hz_bnd ((hy₁_cont.pow 2).div hden1c hden1_ne) fun τ hτ ↦
      hdiv_bd (hsq_R (y₁ τ) (hy₁_le τ hτ)) (hD₁_lb τ hτ)
  have hM3 : |rep₁ tf 4| ≤ M_z := by
    rw [hz3_eq]
    exact hz_bnd ((hx₁_cont.mul hy₁_cont).div hden1c hden1_ne) fun τ hτ ↦
      hdiv_bd (hmul_R (x₁ τ) (y₁ τ) (hx₁_le τ hτ) (hy₁_le τ hτ)) (hD₁_lb τ hτ)
  have hM1' : |z₁₂ tf| ≤ M_z :=
    hz_bnd ((hx₂_cont.pow 2).div hden2 hden2_ne) fun τ hτ ↦
      hdiv_bd (hsq_R (x₂ τ) (hx₂_le τ hτ)) (hD_lb τ hτ)
  have hM3' : |z₃₂ tf| ≤ M_z :=
    hz_bnd ((hx₂_cont.mul hy₂_cont).div hden2 hden2_ne) fun τ hτ ↦
      hdiv_bd (hmul_R (x₂ τ) (y₂ τ) (hx₂_le τ hτ) (hy₂_le τ hτ)) (hD_lb τ hτ)
  have hcost := norm_mayerObjective_sub_le (rep₁ tf 2) (rep₁ tf 3) (rep₁ tf 4)
    (z₁₂ tf) (z₂₂ tf) (z₃₂ tf) M_z hM2 hM3 hM1' hM3' (mul_nonneg hK_z hη.le)
    hz_diff.1 hz_diff.2.1 hz_diff.2.2
  have hη_eps : η ≤ ε / (8 * M_z * (K_z + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hmul_le : 4 * M_z * (K_z * η) ≤ 4 * M_z * ((K_z + 1) * (ε / (8 * M_z * (K_z + 1)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) hη_eps hη.le (add_nonneg hK_z zero_le_one))
      (mul_nonneg (by norm_num) hM_z.le)
  have hhalf : 4 * M_z * ((K_z + 1) * (ε / (8 * M_z * (K_z + 1)))) = ε / 2 := by
    have hm_ne : M_z ≠ 0 := hM_z.ne'
    have hk_ne : K_z + 1 ≠ 0 := add_pos_of_nonneg_of_pos hK_z one_pos |>.ne'
    field_simp [hm_ne, hk_ne]; ring
  exact (hcost.trans (hmul_le.trans_eq hhalf)).trans_lt (half_lt_self hε)

/-- Sublevel equivalence between `(P1)` and `(P2)`: for every threshold `c : ℝ`, there exists a
`(P2)`-admissible pair with Mayer cost `< c` if and only if there exists a `(P1)`-admissible pair
with Mayer cost `< c`. -/
theorem sublevel_P2_iff_P1 (tf v x0 y0 θ0 c : ℝ) :
    (∃ (s : Fin 6 → W12Interval tf) (u : LinfInterval tf),
      IsAdmissibleP2 tf v x0 y0 θ0 s u ∧ mayerObjectiveP3 tf s < c) ↔
    (∃ (st : Fin 5 → W12Interval tf) (θ : L2Interval tf),
      IsAdmissibleP1 tf v x0 y0 st θ ∧ mayerObjectiveP1 tf st < c) := by
  constructor
  · rintro ⟨s, u, hs, hlt⟩
    obtain ⟨st, θ, hst, heq, -⟩ := isAdmissibleP1_of_isAdmissibleP2 hs
    exact ⟨st, θ, hst, heq ▸ hlt⟩
  · rintro ⟨st, θ, hst, hlt⟩
    obtain ⟨s, u, hs, hclose⟩ := approx_P2_of_isAdmissibleP1 (θ0 := θ0) hst (sub_pos.mpr hlt)
    refine ⟨s, u, hs, ?_⟩
    linarith [(abs_lt.mp hclose).2]

/-- Nonemptiness equivalence between `(P2)` and `(P1)`: for any prescribed initial heading `θ0`,
there exists a `(P2)`-admissible trajectory if and only if there exists a `(P1)`-admissible
trajectory. -/
theorem nonempty_admissible_P2_iff_P1 (tf v x0 y0 θ0 : ℝ) :
    (∃ s u, IsAdmissibleP2 tf v x0 y0 θ0 s u) ↔ (∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ) := by
  constructor
  · rintro ⟨s, u, hs⟩
    obtain ⟨st, θ, hst, -, -⟩ := isAdmissibleP1_of_isAdmissibleP2 hs
    exact ⟨st, θ, hst⟩
  · rintro ⟨st, θ, hst⟩
    obtain ⟨s, u, hs, -⟩ := approx_P2_of_isAdmissibleP1 (θ0 := θ0) hst one_pos
    exact ⟨s, u, hs⟩

/-- Lower-boundedness equivalence between `(P2)` and `(P1)`: the terminal Mayer objective is
bounded below over `(P2)`-admissible trajectories if and only if it is bounded below over
`(P1)`-admissible trajectories. -/
theorem bddBelow_mayerObjective_P2_iff_P1 (tf v x0 y0 θ0 : ℝ) :
    BddBelow {r : ℝ | ∃ s u, IsAdmissibleP2 tf v x0 y0 θ0 s u ∧ r = mayerObjectiveP3 tf s} ↔
      BddBelow {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st} := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun r1 ⟨st, θ, hst, hr1⟩ ↦ ?_⟩
    subst hr1
    by_contra! hlt
    obtain ⟨s, u, hs, hlt2⟩ := (sublevel_P2_iff_P1 tf v x0 y0 θ0 m).mpr ⟨st, θ, hst, hlt⟩
    exact (hm ⟨s, u, hs, rfl⟩).not_gt hlt2
  · exact fun hbdd ↦ hbdd.mono fun _ ⟨s, u, hs, hr⟩ ↦ by
      obtain ⟨st, θ, hst, heq, -⟩ := isAdmissibleP1_of_isAdmissibleP2 hs
      exact ⟨st, θ, hst, hr.trans heq.symm⟩

/-- **`(P1)`–`(P2)` infimum equivalence**: whenever the `(P1)` Mayer objective set is nonempty and
bounded below, the infima of the Mayer objective over `(P2)`-admissible and `(P1)`-admissible
trajectories are equal. -/
theorem inf_mayerObjective_P2_eq_P1 (tf v x0 y0 θ0 : ℝ)
    (hne1 :
      {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}.Nonempty)
    (hbdd1 :
      BddBelow {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}) :
    sInf {r : ℝ | ∃ s u, IsAdmissibleP2 tf v x0 y0 θ0 s u ∧ r = mayerObjectiveP3 tf s} =
      sInf {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st} := by
  set S2 : Set ℝ := {r : ℝ | ∃ s u, IsAdmissibleP2 tf v x0 y0 θ0 s u ∧ r = mayerObjectiveP3 tf s}
  set S1 : Set ℝ := {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}
  have hsub : S2 ⊆ S1 := by
    rintro r ⟨s, u, hs, rfl⟩
    obtain ⟨st, θ, hst, heq, -⟩ := isAdmissibleP1_of_isAdmissibleP2 hs
    exact ⟨st, θ, hst, heq.symm⟩
  have hne2 : S2.Nonempty := by
    obtain ⟨r1, st, θ, hst, rfl⟩ := hne1
    obtain ⟨s, u, hs, -⟩ := approx_P2_of_isAdmissibleP1 (θ0 := θ0) hst one_pos
    exact ⟨mayerObjectiveP3 tf s, s, u, hs, rfl⟩
  have hbdd2 : BddBelow S2 := hbdd1.mono hsub
  refine le_antisymm ?_ (csInf_le_csInf hbdd1 hne2 hsub)
  refine le_csInf hne1 fun r1 hr1 ↦ ?_
  obtain ⟨st, θ, hst, rfl⟩ := hr1
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨s, u, hs, hclose⟩ := approx_P2_of_isAdmissibleP1 (θ0 := θ0) hst hε
  have hle : sInf S2 ≤ mayerObjectiveP3 tf s := csInf_le hbdd2 ⟨s, u, hs, rfl⟩
  linarith [(abs_lt.mp hclose).2]

end ProblemEquivalence

end Papers.arxiv_2103_02059
