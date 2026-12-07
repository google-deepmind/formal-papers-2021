module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Camilli, Adriano Festa, "A system of
   of Hamilton-Jacobi equations characterizing geodesic centroidal tessellations",
   arXiv:2106.10663 (v3), https://arxiv.org/abs/2106.10663. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10663.OneDimGCVTHelpers
public import Papers.arxiv_2106_10663.VoronoiAndPower

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples to Literal Proposition 2.2

Explicit counterexamples for Section 2 of Camilli–Festa (`arXiv:2106.10663v3`) refuting the literal
equivalence between critical points of the $L^2$ geodesic $K$-means energy
`\eqref{eq:gendist_functional}` (`kMeansGeodesicEnergy`) and solutions of the $L^1$ coupled
Hamilton–Jacobi system `\eqref{eq:gendist_MFG}` (`IsGCVTHJSolution`), building on the 1D measure,
interval-integral, Fréchet-derivative, and Remark 2.2 discrepancy results in
`OneDimGCVTHelpers.lean`.

## Main declarations

* `prop_gendist_equivalence_standing_nonvacuity`: unconditional joint non-vacuity of all standing
  hypotheses of Proposition 2.2 and Theorem 2.3.
* `prop_gendist_equivalence_dir1_counterexample`: disproof of literal Proposition 2.2(i)
  with `K = 2` distinct generators on `Ω = [0, 2]` and `ρ(x) = 3/8 + 3/8 * (x₀ - 1)^2`.
* `prop_gendist_equivalence_dir2_counterexample`: disproof of literal Proposition 2.2(ii)
  on the same `(C, Ω, ρ)` with `K = 2` distinct generators.
* `prop_gendist_equivalence_printed_counterexample`: combined refutation of literal Proposition 2.2
  for both `K = 1` and `K = 2` distinct generators under all standing hypotheses.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section Proposition22Counterexamples

private lemma l1_centroid_median_1d
    {Ω S : Set (EuclideanSpace ℝ (Fin 1))} {ρ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {a b m : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hS_sub : S ⊆ Ω)
    (hS_eq : S = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b})
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x)
    (hm_med : ∫ t in a..m, ρ (pt1 t) = ∫ t in m..b, ρ (pt1 t))
    (z : EuclideanSpace ℝ (Fin 1)) :
    ∫ x in S, geodesicDist euclideanControlField (pt1 m) x ∂(densityMeasure Ω ρ) ≤
      ∫ x in S, geodesicDist euclideanControlField z x ∂(densityMeasure Ω ρ) := by
  have hab : a ≤ b := ham.trans hmb
  rw [setIntegral_densityMeasure_1d hab hS_sub hS_eq hρ_cont hρ_nn,
    setIntegral_densityMeasure_1d hab hS_sub hS_eq hρ_cont hρ_nn]
  have hcongr_m : ∫ t in a..b, ρ (pt1 t) * geodesicDist euclideanControlField (pt1 m) (pt1 t) =
      ∫ t in a..b, ρ (pt1 t) * |m - t| :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [geodesicDist_euclidean_1d, pt1_apply,
      pt1_apply]
  have hcongr_z : ∫ t in a..b, ρ (pt1 t) * geodesicDist euclideanControlField z (pt1 t) =
      ∫ t in a..b, ρ (pt1 t) * |z 0 - t| :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [geodesicDist_euclidean_1d, pt1_apply]
  rw [hcongr_m, hcongr_z]
  have hr_cont : Continuous (fun t ↦ ρ (pt1 t)) := hρ_cont.comp continuous_pt1
  have hint_m : IntervalIntegrable (fun t ↦ ρ (pt1 t) * |m - t|) volume a b :=
    (hr_cont.mul (continuous_const.sub continuous_id).abs).intervalIntegrable a b
  have hint_z : IntervalIntegrable (fun t ↦ ρ (pt1 t) * |z 0 - t|) volume a b :=
    (hr_cont.mul (continuous_const.sub continuous_id).abs).intervalIntegrable a b
  have hdiff_split :
      (∫ t in a..b, ρ (pt1 t) * |z 0 - t|) - (∫ t in a..b, ρ (pt1 t) * |m - t|) =
        (∫ t in a..m, ρ (pt1 t) * (|z 0 - t| - |m - t|)) +
          (∫ t in m..b, ρ (pt1 t) * (|z 0 - t| - |m - t|)) := by
    rw [← intervalIntegral.integral_sub hint_z hint_m]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hint_z.sub hint_m).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ham,
        hmb⟩))))
      ((hint_z.sub hint_m).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ham,
        hmb⟩))))
    rw [← h1]
    congr 1 <;> exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hmono_pt : ∀ {u v : ℝ} (huv : u ≤ v) (hu : a ≤ u) (hv : v ≤ b) (c : ℝ)
      (hc : ∀ t ∈ Set.Icc u v, c ≤ |z 0 - t| - |m - t|),
      (∫ t in u..v, ρ (pt1 t)) * c ≤ ∫ t in u..v, ρ (pt1 t) * (|z 0 - t| - |m - t|) := by
    intro u v huv hu hv c hc
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on huv ((hr_cont.mul continuous_const).intervalIntegrable
      u v) ((hr_cont.mul ((continuous_const.sub continuous_id).abs.sub
        (continuous_const.sub continuous_id).abs)).intervalIntegrable u v) fun t ht ↦ ?_
    have htS : pt1 t ∈ S := by rw [hS_eq]; exact ⟨hu.trans ht.1, ht.2.trans hv⟩
    exact mul_le_mul_of_nonneg_left (hc t ht) (hρ_nn (pt1 t) htS)
  have hI_diff_nonneg : 0 ≤ (∫ t in a..b, ρ (pt1 t) * |z 0 - t|) -
      (∫ t in a..b, ρ (pt1 t) * |m - t|) := by
    rw [hdiff_split]
    rcases le_total (z 0) m with hzm | hmz
    · have hleft := hmono_pt ham le_rfl hmb (-(m - z 0)) fun t _ ↦ by
        have htri := abs_sub_abs_le_abs_sub (m - t) (z 0 - t)
        rw [show (m - t) - (z 0 - t) = m - z 0 by ring,
          abs_of_nonneg (sub_nonneg.mpr hzm)] at htri
        linarith
      have hright := hmono_pt hmb ham le_rfl (m - z 0) fun t ht ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (hzm.trans ht.1)),
          abs_of_nonpos (sub_nonpos.mpr ht.1)]
        linarith
      rw [hm_med] at hleft
      linarith
    · have hleft := hmono_pt ham le_rfl hmb (z 0 - m) fun t ht ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (ht.2.trans hmz)), abs_of_nonneg (sub_nonneg.mpr ht.2)]
        linarith
      have hright := hmono_pt hmb ham le_rfl (-(z 0 - m)) fun t _ ↦ by
        have htri := abs_sub_abs_le_abs_sub (m - t) (z 0 - t)
        rw [show (m - t) - (z 0 - t) = m - z 0 by ring,
          abs_of_nonpos (sub_nonpos.mpr hmz)] at htri
        linarith
      rw [hm_med] at hleft
      linarith
  linarith

private lemma rho2_standing_hypotheses :
    let C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
      euclideanControlField
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2
    IsAdmissibleControlField C 1 1 ∧
      IsCentrallySymmetricControl C ∧
      IsCompact Ω ∧
      Convex ℝ Ω ∧
      (interior Ω).Nonempty ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) ρ ∧
      (∀ x ∈ Ω, 0 < ρ x) ∧
      (densityMeasure Ω ρ).real Ω = 1 := by
  intro C Ω ρ
  have hadm := (isAdmissible_euclideanControlField (d := 1)).1
  have hsym := (isAdmissible_euclideanControlField (d := 1)).2
  have hΩ_comp : IsCompact Ω := isCompact_icc_1d 0 2
  have hΩ_conv : Convex ℝ Ω := convex_icc_1d 0 2
  have hΩ_int : (interior Ω).Nonempty :=
    ⟨pt1 1, by rw [interior_icc_1d 0 2]; exact ⟨zero_lt_one, one_lt_two⟩⟩
  have hρ_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) ρ :=
    contDiff_const.add (contDiff_const.mul ((contDiff_pt1_coord0.sub contDiff_const).pow 2))
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x _ ↦ by
    change 0 < 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2; nlinarith [sq_nonneg (x 0 - 1)]
  have hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x := fun x hx ↦ (hρ_pos x hx).le
  have hmass : (densityMeasure Ω ρ).real Ω = 1 := by
    rw [densityMeasure_real_1d (by norm_num) Subset.rfl rfl hρ_smooth.continuous hρ_nn]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * t - (3 / 8 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t ^ 3)
          (3 / 8 + 3 / 8 * (s - 1) ^ 2) s := fun s _ ↦
      (((hasDerivAt_const_mul (3 / 4 : ℝ)).sub
        ((hasDerivAt_pow 2 s).const_mul (3 / 8 : ℝ))).add
        ((hasDerivAt_pow 3 s).const_mul (1 / 8 : ℝ))).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ 3 / 8 + 3 / 8 * (s - 1) ^ 2) volume 0 2 :=
      (continuous_const.add (continuous_const.mul
        ((continuous_id.sub continuous_const).pow 2))).intervalIntegrable 0 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [ρ] using hftc.trans (by norm_num)
  exact ⟨hadm, hsym, hΩ_comp, hΩ_conv, hΩ_int, hρ_smooth, hρ_pos, hmass⟩

private lemma rho2_integral_eval (a b : ℝ) :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2
    ∫ t in a..b, ρ (pt1 t) =
      ((3 / 4 : ℝ) * b - (3 / 8 : ℝ) * b ^ 2 + (1 / 8 : ℝ) * b ^ 3) -
      ((3 / 4 : ℝ) * a - (3 / 8 : ℝ) * a ^ 2 + (1 / 8 : ℝ) * a ^ 3) := by
  intro ρ
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * t - (3 / 8 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t ^ 3)
        (3 / 8 + 3 / 8 * (s - 1) ^ 2) s := fun s _ ↦
    (((hasDerivAt_const_mul (3 / 4 : ℝ)).sub
      ((hasDerivAt_pow 2 s).const_mul (3 / 8 : ℝ))).add
      ((hasDerivAt_pow 3 s).const_mul (1 / 8 : ℝ))).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ 3 / 8 + 3 / 8 * (s - 1) ^ 2) volume a b :=
    (continuous_const.add (continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2))).intervalIntegrable a b
  simpa [ρ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma rho2_moment_eval (a b : ℝ) :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2
    ∫ t in a..b, ρ (pt1 t) * t =
      ((3 / 8 : ℝ) * b ^ 2 - (1 / 4 : ℝ) * b ^ 3 + (3 / 32 : ℝ) * b ^ 4) -
      ((3 / 8 : ℝ) * a ^ 2 - (1 / 4 : ℝ) * a ^ 3 + (3 / 32 : ℝ) * a ^ 4) := by
  intro ρ
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (3 / 8 : ℝ) * t ^ 2 - (1 / 4 : ℝ) * t ^ 3 + (3 / 32 : ℝ) * t ^ 4)
        ((3 / 8 + 3 / 8 * (s - 1) ^ 2) * s) s := fun s _ ↦
    (((hasDerivAt_pow 2 s).const_mul (3 / 8 : ℝ)).sub
      ((hasDerivAt_pow 3 s).const_mul (1 / 4 : ℝ)) |>.add
      ((hasDerivAt_pow 4 s).const_mul (3 / 32 : ℝ))).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ (3 / 8 + 3 / 8 * (s - 1) ^ 2) * s) volume a b :=
    ((continuous_const.add (continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2))).mul continuous_id).intervalIntegrable a b
  simpa [ρ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma l2_hj_system_1d_k2
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | x 0 ∈ Set.Icc (0 : ℝ) 2})
    {ρ : EuclideanSpace ℝ (Fin 1) → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2) (hmid : (a + b) / 2 = 1)
    (hM0_pos : 0 < ∫ t in (0 : ℝ)..1, ρ (pt1 t))
    (hM1_pos : 0 < ∫ t in (1 : ℝ)..2, ρ (pt1 t))
    (ha_eq : a = (∫ t in (0 : ℝ)..1, ρ (pt1 t))⁻¹ * ∫ t in (0 : ℝ)..1, ρ (pt1 t) * t)
    (hb_eq : b = (∫ t in (1 : ℝ)..2, ρ (pt1 t))⁻¹ * ∫ t in (1 : ℝ)..2, ρ (pt1 t) * t) :
    let C := euclideanControlField
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1 a, pt1 b]
    IsL2GCVT C Ω ρ y ∧
      IsL2GCVTHJSolution C Ω ρ (fun k x ↦ geodesicDist C (y k) x) y
        (geodesicVoronoiCell C Ω y) := by
  intro C y
  have hadm := (isAdmissible_euclideanControlField (d := 1)).1
  have hΩ_comp : IsCompact Ω := hΩ ▸ isCompact_icc_1d 0 2
  have hΩ_conv : Convex ℝ Ω := hΩ ▸ convex_icc_1d 0 2
  have hyΩ : ∀ k : Fin 2, y k ∈ Ω := fun k ↦ by
    rw [hΩ]; fin_cases k
    · change a ∈ Set.Icc (0 : ℝ) 2; exact ⟨ha0, hab.le.trans hb2⟩
    · change b ∈ Set.Icc (0 : ℝ) 2; exact ⟨ha0.trans hab.le, hb2⟩
  obtain ⟨hS0, hS1⟩ := voronoiCell_1d_two_eq hΩ hab hmid
  have hS0_sub : geodesicVoronoiCell C Ω y 0 ⊆ Ω := fun x hx ↦ by
    rw [hS0] at hx; rw [hΩ]; exact ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hS1_sub : geodesicVoronoiCell C Ω y 1 ⊆ Ω := fun x hx ↦ by
    rw [hS1] at hx; rw [hΩ]; exact ⟨(by norm_num : (0 : ℝ) ≤ 1).trans hx.1, hx.2⟩
  have hV_meas : ∀ k : Fin 2, MeasurableSet (geodesicVoronoiCell C Ω y k) := fun k ↦
    geodesicVoronoiCell_measurableSet hadm hΩ_comp.measurableSet y k
  have hM_pos : ∀ k : Fin 2, 0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell C Ω y k) :=
    fun k ↦ by
      fin_cases k
      · change 0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell C Ω y 0)
        rwa [densityMeasure_real_1d (by norm_num) hS0_sub hS0 hρ_cont
          (fun x hx ↦ hρ_nn x (hS0_sub hx))]
      · change 0 < (densityMeasure Ω ρ).real (geodesicVoronoiCell C Ω y 1)
        rwa [densityMeasure_real_1d (by norm_num) hS1_sub hS1 hρ_cont
          (fun x hx ↦ hρ_nn x (hS1_sub hx))]
  have hid_int : ∀ k : Fin 2, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ x)
      (geodesicVoronoiCell C Ω y k) (densityMeasure Ω ρ) := fun k ↦ by
    fin_cases k
    · exact integrableOn_icc_1d (by norm_num) hS0_sub hS0 hρ_cont
        (fun x hx ↦ hρ_nn x (hS0_sub hx)) continuous_id
    · exact integrableOn_icc_1d (by norm_num) hS1_sub hS1 hρ_cont
        (fun x hx ↦ hρ_nn x (hS1_sub hx)) continuous_id
  have hsq_int : ∀ (k : Fin 2) (z : EuclideanSpace ℝ (Fin 1)),
      IntegrableOn (fun x ↦ ‖z - x‖ ^ 2)
        (geodesicVoronoiCell C Ω y k) (densityMeasure Ω ρ) := fun k z ↦ by
    fin_cases k
    · exact integrableOn_icc_1d (by norm_num) hS0_sub hS0 hρ_cont
        (fun x hx ↦ hρ_nn x (hS0_sub hx)) ((continuous_const.sub continuous_id).norm.pow 2)
    · exact integrableOn_icc_1d (by norm_num) hS1_sub hS1 hρ_cont
        (fun x hx ↦ hρ_nn x (hS1_sub hx)) ((continuous_const.sub continuous_id).norm.pow 2)
  have hhjsys : ∀ k : Fin 2,
      IsEikonalValueSol C (y k) 0 (fun x ↦ geodesicDist C (y k) x) ∧
      geodesicVoronoiCell C Ω y k = Ω ∩ ProbabilityTheory.genVoronoiCellSet
        (fun x j ↦ geodesicDist C (y j) x) id k ∧
      y k = ((densityMeasure Ω ρ).real (geodesicVoronoiCell C Ω y k))⁻¹ •
        ∫ x in geodesicVoronoiCell C Ω y k, x ∂(densityMeasure Ω ρ) := fun k ↦ by
    refine ⟨by simpa using isEikonalValueSol_geodesicDist hadm (y k) 0,
      by ext x; simp [mem_geodesicVoronoiCell_iff], ?_⟩
    ext i; fin_cases i; fin_cases k
    · change a = ((densityMeasure Ω ρ).real (geodesicVoronoiCell C Ω y 0))⁻¹ *
        (∫ x in geodesicVoronoiCell C Ω y 0, x ∂(densityMeasure Ω ρ)) 0
      rw [densityMeasure_real_1d (by norm_num) hS0_sub hS0 hρ_cont
          (fun x hx ↦ hρ_nn x (hS0_sub hx)),
        setIntegral_vec1_coord0 (by norm_num) hS0_sub hS0 hρ_cont
          (fun x hx ↦ hρ_nn x (hS0_sub hx))]
      exact ha_eq
    · change b = ((densityMeasure Ω ρ).real (geodesicVoronoiCell C Ω y 1))⁻¹ *
        (∫ x in geodesicVoronoiCell C Ω y 1, x ∂(densityMeasure Ω ρ)) 0
      rw [densityMeasure_real_1d (by norm_num) hS1_sub hS1 hρ_cont
          (fun x hx ↦ hρ_nn x (hS1_sub hx)),
        setIntegral_vec1_coord0 (by norm_num) hS1_sub hS1 hρ_cont
          (fun x hx ↦ hρ_nn x (hS1_sub hx))]
      exact hb_eq
  exact (euclidean_hj_system_iff_l2_gcvt hΩ_conv hV_meas hM_pos hid_int hsq_int hyΩ).mp hhjsys

private lemma rho2_l1_eval {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2
    ∫ t in (0 : ℝ)..1, ρ (pt1 t) * |z - t| =
      ((3 / 4 * z) * z - (3 / 8 * (1 + z)) * z ^ 2 +
        (1 / 4 + 1 / 8 * z) * z ^ 3 - (3 / 32) * z ^ 4) +
      (-((3 / 4 * z) * 1 - (3 / 8 * (1 + z)) * 1 ^ 2 +
          (1 / 4 + 1 / 8 * z) * 1 ^ 3 - (3 / 32) * 1 ^ 4) +
        ((3 / 4 * z) * z - (3 / 8 * (1 + z)) * z ^ 2 +
          (1 / 4 + 1 / 8 * z) * z ^ 3 - (3 / 32) * z ^ 4)) := by
  intro ρ
  let F : ℝ → ℝ := fun s ↦ (3 / 4 * z) * s - (3 / 8 * (1 + z)) * s ^ 2 +
    (1 / 4 + 1 / 8 * z) * s ^ 3 - (3 / 32) * s ^ 4
  have hr_cont : Continuous (fun t ↦ ρ (pt1 t)) :=
    (continuous_const.add (continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2)))
  have hderiv : ∀ s : ℝ, HasDerivAt F (ρ (pt1 s) * (z - s)) s := fun s ↦
    ((((hasDerivAt_const_mul (3 / 4 * z)).sub
      ((hasDerivAt_pow 2 s).const_mul (3 / 8 * (1 + z)))).add
      ((hasDerivAt_pow 3 s).const_mul (1 / 4 + 1 / 8 * z))).sub
      ((hasDerivAt_pow 4 s).const_mul (3 / 32 : ℝ))).congr_deriv
      (by change _ = (3 / 8 + 3 / 8 * (s - 1) ^ 2) * (z - s); ring)
  have hint_f : ∀ u v : ℝ, IntervalIntegrable (fun s ↦ ρ (pt1 s) * (z - s)) volume u v :=
    fun u v ↦ (hr_cont.mul (continuous_const.sub continuous_id)).intervalIntegrable u v
  have hleft : ∫ t in (0 : ℝ)..z, ρ (pt1 t) * (z - t) = F z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) (hint_f 0 z)]; simp [F]
  have hright : ∫ t in z..1, ρ (pt1 t) * (t - z) = -F 1 + F z := by
    have hneg : ∫ t in z..1, ρ (pt1 t) * (t - z) = -∫ t in z..1, ρ (pt1 t) * (z - t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hneg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) (hint_f z 1)]
    ring
  exact intervalIntegral_abs_sub_poly hz0 hz1 hr_cont hleft hright

private lemma rho2_lin_integral (u v c : ℝ) :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2
    ∫ t in u..v, ρ (pt1 t) * (c - t) =
      (c * ∫ t in u..v, ρ (pt1 t)) - (∫ t in u..v, ρ (pt1 t) * t) := by
  intro ρ
  have hr_cont : Continuous (fun t ↦ ρ (pt1 t)) :=
    continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hi1 : IntervalIntegrable (fun t ↦ c * ρ (pt1 t)) volume u v :=
    (continuous_const.mul hr_cont).intervalIntegrable u v
  have hi2 : IntervalIntegrable (fun t ↦ ρ (pt1 t) * t) volume u v :=
    (hr_cont.mul continuous_id).intervalIntegrable u v
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Unconditional joint non-vacuity witness for all standing hypotheses of Proposition 2.2 and
Theorem 2.3 in dimension `d = 1` with `K = 2` distinct generators, smooth positive probability
density `ρ ≡ 1/2` on `Ω = [0, 2]`, and a simultaneous `IsGCVT`, `IsGCVTHJSolution`, `IsL2GCVT`,
and `IsL2GCVTHJSolution`. -/
theorem prop_gendist_equivalence_standing_nonvacuity :
    ∃ (C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)))
      (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (ρ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (y : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1))),
      IsAdmissibleControlField C 1 1 ∧
        IsCentrallySymmetricControl C ∧
        IsCompact Ω ∧
        Convex ℝ Ω ∧
        (interior Ω).Nonempty ∧
        ContDiff ℝ (⊤ : WithTop ℕ∞) ρ ∧
        (∀ x ∈ Ω, 0 < ρ x) ∧
        (densityMeasure Ω ρ).real Ω = 1 ∧
        (∀ k : Fin 2, y k ∈ Ω) ∧
        y 0 ≠ y 1 ∧
        IsGCVT C Ω ρ y ∧
        IsGCVTHJSolution C Ω ρ u y S ∧
        IsL2GCVT C Ω ρ y ∧
        IsL2GCVTHJSolution C Ω ρ u y S := by
  let C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)) := euclideanControlField
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}
  let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 2
  let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1 (1 / 2), pt1 (3 / 2)]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun k x ↦ geodesicDist C (y k) x
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := geodesicVoronoiCell C Ω y
  have hadm := (isAdmissible_euclideanControlField (d := 1)).1
  have hsym := (isAdmissible_euclideanControlField (d := 1)).2
  have hΩ_comp : IsCompact Ω := isCompact_icc_1d 0 2
  have hΩ_conv : Convex ℝ Ω := convex_icc_1d 0 2
  have hΩ_int : (interior Ω).Nonempty :=
    ⟨pt1 1, by rw [interior_icc_1d 0 2]; exact ⟨zero_lt_one, one_lt_two⟩⟩
  have hρ_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) ρ := contDiff_const
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun _ _ ↦ by norm_num [ρ]
  have hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x := fun x hx ↦ (hρ_pos x hx).le
  have hmass : (densityMeasure Ω ρ).real Ω = 1 := by
    rw [densityMeasure_real_1d (by norm_num) Subset.rfl rfl hρ_smooth.continuous hρ_nn]
    norm_num [ρ]
  have hyΩ : ∀ k : Fin 2, y k ∈ Ω := fun k ↦ by
    fin_cases k
    · change (1 / 2 : ℝ) ∈ Set.Icc 0 2; norm_num
    · change (3 / 2 : ℝ) ∈ Set.Icc 0 2; norm_num
  have hy_ne : y 0 ≠ y 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    change (1 / 2 : ℝ) = 3 / 2 at h0; norm_num at h0
  obtain ⟨hS0, hS1⟩ := voronoiCell_1d_two_eq (rfl : Ω = _) (by norm_num : (1 / 2 : ℝ) < 3 / 2)
    (by norm_num)
  have hS0' : S 0 = {x | x 0 ∈ Set.Icc (0 : ℝ) 1} := hS0
  have hS1' : S 1 = {x | x 0 ∈ Set.Icc (1 : ℝ) 2} := hS1
  have hS0_sub : S 0 ⊆ Ω := fun x hx ↦ by rw [hS0'] at hx; exact ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hS1_sub : S 1 ⊆ Ω := fun x hx ↦ by
    rw [hS1'] at hx; exact ⟨(by norm_num : (0 : ℝ) ≤ 1).trans hx.1, hx.2⟩
  have hgcvt : IsGCVT C Ω ρ y := fun k ↦ by
    refine ⟨(mem_geodesicVoronoiCell_iff _ _ _ _ _).mpr ⟨hyΩ k, fun j ↦ ?_⟩, fun z _ ↦ ?_⟩
    · rw [geodesicDist_self (hadm.2.2.1 (y k))]; exact geodesicDist_nonneg C (y j) (y k)
    · fin_cases k
      · exact l1_centroid_median_1d (by norm_num) (by norm_num) hS0_sub hS0'
          hρ_smooth.continuous (fun _ _ ↦ by norm_num [ρ]) (by norm_num [ρ]) z
      · exact l1_centroid_median_1d (by norm_num) (by norm_num) hS1_sub hS1'
          hρ_smooth.continuous (fun _ _ ↦ by norm_num [ρ]) (by norm_num [ρ]) z
  have hhj := prop_gendist_equivalence_forward hadm Ω ρ y hgcvt
  have ha_eq : (1 / 2 : ℝ) =
      (∫ t in (0 : ℝ)..1, ρ (pt1 t))⁻¹ * ∫ t in (0 : ℝ)..1, ρ (pt1 t) * t := by
    have hi : ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * t = 1 / 4 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    change (1 / 2 : ℝ) = (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ))⁻¹ * ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * t
    rw [hi]; norm_num
  have hb_eq : (3 / 2 : ℝ) =
      (∫ t in (1 : ℝ)..2, ρ (pt1 t))⁻¹ * ∫ t in (1 : ℝ)..2, ρ (pt1 t) * t := by
    have hi : ∫ t in (1 : ℝ)..2, (1 / 2 : ℝ) * t = 3 / 4 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    change (3 / 2 : ℝ) = (∫ t in (1 : ℝ)..2, (1 / 2 : ℝ))⁻¹ * ∫ t in (1 : ℝ)..2, (1 / 2 : ℝ) * t
    rw [hi]; norm_num
  obtain ⟨hl2, hl2hj⟩ := l2_hj_system_1d_k2 (rfl : Ω = _) hρ_smooth.continuous hρ_nn (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [ρ]) (by norm_num [ρ]) ha_eq hb_eq
  exact ⟨C, Ω, ρ, y, u, S, hadm, hsym, hΩ_comp, hΩ_conv, hΩ_int, hρ_smooth, hρ_pos, hmass,
    hyΩ, hy_ne, hgcvt, hhj, hl2, hl2hj⟩

/-- Explicit counterexample to literal Proposition 2.2(i) (`K = 2` distinct generators): on
`Ω = [0, 2]` with smooth strictly positive probability density `ρ(x) = 3/8 + 3/8 * (x 0 - 1)^2`
and Euclidean control field `C`, the symmetric $L^2$ critical configuration
`y = ![7/16, 25/16]` (`fderiv ℝ Φ₂ y = 0`, `IsL2GCVT`, `IsL2GCVTHJSolution`) fails `IsGCVT` and
admits no `IsGCVTHJSolution`, because `∫ t in 0..7/16, ρ (pt1 t) = 8743/32768 > 1/4` and
`z = pt1 (2/5) ∈ V(y_0) = [0, 1]` achieves a strictly smaller $L^1$ integral. -/
theorem prop_gendist_equivalence_dir1_counterexample :
    let C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
      euclideanControlField
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 fun _ : Fin 1 ↦ (7 / 16 : ℝ),
        WithLp.toLp 2 fun _ : Fin 1 ↦ (25 / 16 : ℝ)]
    (IsAdmissibleControlField C 1 1 ∧ IsCentrallySymmetricControl C ∧
      IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
      (densityMeasure Ω ρ).real Ω = 1) ∧
      (∀ k : Fin 2, y k ∈ Ω) ∧
      y 0 ≠ y 1 ∧
      ∫ t in (0 : ℝ)..(7 / 16 : ℝ), ρ (WithLp.toLp 2 fun _ : Fin 1 ↦ t) = 8743 / 32768 ∧
      (1 / 4 : ℝ) < 8743 / 32768 ∧
      fderiv ℝ (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure Ω ρ)) y = 0 ∧
      IsL2GCVT C Ω ρ y ∧
      IsL2GCVTHJSolution C Ω ρ (fun k x ↦ geodesicDist C (y k) x) y
        (geodesicVoronoiCell C Ω y) ∧
      ¬ IsGCVT C Ω ρ y ∧
      ¬ IsGCVTHJSolution C Ω ρ (fun k x ↦ geodesicDist C (y k) x) y
        (geodesicVoronoiCell C Ω y) ∧
      (∀ (u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
        (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1))),
        ¬ IsGCVTHJSolution C Ω ρ u y S) := by
  intro C Ω ρ y
  obtain ⟨hadm, hsym, hΩ_comp, hΩ_conv, hΩ_int, hρ_smooth, hρ_pos, hmass⟩ :=
    rho2_standing_hypotheses
  have hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x := fun x hx ↦ (hρ_pos x hx).le
  have hyΩ : ∀ k : Fin 2, y k ∈ Ω := fun k ↦ by
    fin_cases k
    · change (7 / 16 : ℝ) ∈ Set.Icc 0 2; norm_num
    · change (25 / 16 : ℝ) ∈ Set.Icc 0 2; norm_num
  have hy_ne : y 0 ≠ y 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    change (7 / 16 : ℝ) = 25 / 16 at h0; norm_num at h0
  have hhalf_mass : ∫ t in (0 : ℝ)..(7 / 16 : ℝ), ρ (pt1 t) = 8743 / 32768 := by
    change ∫ t in (0 : ℝ)..(7 / 16 : ℝ),
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) = _
    rw [rho2_integral_eval]; norm_num
  have hm0 : ∫ t in (0 : ℝ)..1, ρ (pt1 t) = 1 / 2 := by
    change ∫ t in (0 : ℝ)..1,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) = _
    rw [rho2_integral_eval]; norm_num
  have hm1 : ∫ t in (1 : ℝ)..2, ρ (pt1 t) = 1 / 2 := by
    change ∫ t in (1 : ℝ)..2,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) = _
    rw [rho2_integral_eval]; norm_num
  have hmom0 : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * t = 7 / 32 := by
    change ∫ t in (0 : ℝ)..1,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * t = _
    rw [rho2_moment_eval]; norm_num
  have hmom1 : ∫ t in (1 : ℝ)..2, ρ (pt1 t) * t = 25 / 32 := by
    change ∫ t in (1 : ℝ)..2,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * t = _
    rw [rho2_moment_eval]; norm_num
  have hc0 : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * (7 / 16 - t) = 0 := by
    change ∫ t in (0 : ℝ)..1,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * (7 / 16 - t) =
      0
    rw [rho2_lin_integral 0 1 (7 / 16)]
    rw [show (∫ t in (0 : ℝ)..1,
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t)) =
      1 / 2 by rw [rho2_integral_eval]; norm_num]
    rw [show (∫ t in (0 : ℝ)..1,
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * t) =
      7 / 32 by rw [rho2_moment_eval]; norm_num]
    norm_num
  have hc1 : ∫ t in (1 : ℝ)..2, ρ (pt1 t) * (25 / 16 - t) = 0 := by
    change ∫ t in (1 : ℝ)..2,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * (25 / 16 - t) =
      0
    rw [rho2_lin_integral 1 2 (25 / 16)]
    rw [show (∫ t in (1 : ℝ)..2,
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t)) =
      1 / 2 by rw [rho2_integral_eval]; norm_num]
    rw [show (∫ t in (1 : ℝ)..2,
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * t) =
      25 / 32 by rw [rho2_moment_eval]; norm_num]
    norm_num
  have hfd_zero : fderiv ℝ (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
        ∂(densityMeasure Ω ρ)) y = 0 := by
    have hfd := hasFDerivAt_kMeansEnergy_1d_k2 (rfl : Ω = _) hρ_smooth.continuous hρ_nn
      (by norm_num : (0 : ℝ) < 7 / 16) (by norm_num : (7 / 16 : ℝ) < 25 / 16)
      (by norm_num : (25 / 16 : ℝ) < 2) (by norm_num)
    have hc0' : (2 * ∫ t in (0 : ℝ)..1, ρ (pt1 t) * (7 / 16 - t)) = 0 := by rw [hc0, mul_zero]
    have hc1' : (2 * ∫ t in (1 : ℝ)..2, ρ (pt1 t) * (25 / 16 - t)) = 0 := by rw [hc1, mul_zero]
    change HasFDerivAt _ _ y at hfd
    rw [hfd.fderiv]
    dsimp only
    rw [hc0', hc1', zero_smul, zero_smul, zero_add]
  obtain ⟨hl2, hl2hj⟩ := l2_hj_system_1d_k2 (rfl : Ω = _) hρ_smooth.continuous hρ_nn
    (by norm_num : (0 : ℝ) ≤ 7 / 16) (by norm_num : (7 / 16 : ℝ) < 25 / 16)
    (by norm_num : (25 / 16 : ℝ) ≤ 2) (by norm_num)
    (by rw [hm0]; norm_num) (by rw [hm1]; norm_num)
    (by rw [hm0, hmom0]; norm_num) (by rw [hm1, hmom1]; norm_num)
  have hl2' : IsL2GCVT C Ω ρ y := hl2
  have hl2hj' : IsL2GCVTHJSolution C Ω ρ (fun k x ↦ geodesicDist C (y k) x) y
      (geodesicVoronoiCell C Ω y) := hl2hj
  obtain ⟨hV0, _⟩ := voronoiCell_1d_two_eq (rfl : Ω = _) (by norm_num : (7 / 16 : ℝ) < 25 / 16)
    (by norm_num)
  have hV0' : geodesicVoronoiCell C Ω y 0 = {x | x 0 ∈ Set.Icc (0 : ℝ) 1} := hV0
  have hV0_sub : geodesicVoronoiCell C Ω y 0 ⊆ Ω := fun x hx ↦ by
    rw [hV0'] at hx; exact ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hnot_gcvt : ¬ IsGCVT C Ω ρ y := by
    intro hgcvt
    have hmin0 := (hgcvt 0).2 (pt1 (2 / 5)) (by rw [hV0']; exact ⟨by norm_num, by norm_num⟩)
    change ∫ x in geodesicVoronoiCell C Ω y 0, geodesicDist C (y 0) x ∂(densityMeasure Ω ρ) ≤
      ∫ x in geodesicVoronoiCell C Ω y 0, geodesicDist C (pt1 (2 / 5)) x ∂(densityMeasure Ω ρ)
      at hmin0
    rw [setIntegral_densityMeasure_1d (by norm_num) hV0_sub hV0' hρ_smooth.continuous
        (fun x hx ↦ hρ_nn x (hV0_sub hx)),
      setIntegral_densityMeasure_1d (by norm_num) hV0_sub hV0' hρ_smooth.continuous
        (fun x hx ↦ hρ_nn x (hV0_sub hx))] at hmin0
    have hy0_l1 : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * geodesicDist C (y 0) (pt1 t) =
        130977 / 1048576 := by
      have hcongr : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * geodesicDist C (y 0) (pt1 t) =
          ∫ t in (0 : ℝ)..1,
            (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) *
              |(7 / 16 : ℝ) - t| :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [geodesicDist_euclidean_1d]; rfl
      rw [hcongr, rho2_l1_eval (by norm_num) (by norm_num)]; norm_num
    have hz_l1 : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * geodesicDist C (pt1 (2 / 5)) (pt1 t) =
        2487 / 20000 := by
      have hcongr : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * geodesicDist C (pt1 (2 / 5)) (pt1 t) =
          ∫ t in (0 : ℝ)..1,
            (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) *
              |(2 / 5 : ℝ) - t| :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [geodesicDist_euclidean_1d]; rfl
      rw [hcongr, rho2_l1_eval (by norm_num) (by norm_num)]; norm_num
    rw [hy0_l1, hz_l1] at hmin0; norm_num at hmin0
  have hnot_all : ∀ (u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1))), ¬ IsGCVTHJSolution C Ω ρ u y S :=
    fun u S hsol ↦ hnot_gcvt (prop_gendist_equivalence_backward hadm hsol).1
  exact ⟨⟨hadm, hsym, hΩ_comp, hΩ_conv, hΩ_int, hρ_smooth, hρ_pos, hmass⟩,
    hyΩ, hy_ne, hhalf_mass, by norm_num, hfd_zero, hl2', hl2hj',
    hnot_gcvt, hnot_all _ _, hnot_all⟩

/-- Explicit counterexample to literal Proposition 2.2(ii) (`K = 2` distinct generators): on
`Ω = [0, 2]` with `ρ(x) = 3/8 + 3/8 * (x 0 - 1)^2` and `C = euclideanControlField`, the
intermediate value theorem yields `m₀ ∈ (0, 7/16)` with `∫ t in 0..m₀, ρ(pt1 t) = 1/4`; then
`m = ![pt1 m₀, pt1 (2 - m₀)]`, `u_k(x) = d_C(m_k, x)`, `S_k = V(m_k)` solves `IsGCVTHJSolution`
and `IsGCVT`, yet fails `IsL2GCVT` and has nonvanishing $L^2$ $K$-means Fréchet derivative
`fderiv ℝ Φ₂ m ≠ 0`. -/
theorem prop_gendist_equivalence_dir2_counterexample :
    let C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
      euclideanControlField
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2
    (IsAdmissibleControlField C 1 1 ∧ IsCentrallySymmetricControl C ∧
      IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
      (densityMeasure Ω ρ).real Ω = 1) ∧
      ∃ m₀ ∈ Set.Ioo (0 : ℝ) (7 / 16),
        let m : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
          ![WithLp.toLp 2 fun _ : Fin 1 ↦ m₀,
            WithLp.toLp 2 fun _ : Fin 1 ↦ 2 - m₀]
        let u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun k x ↦ geodesicDist C (m k) x
        let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := geodesicVoronoiCell C Ω m
        (∫ s in (0 : ℝ)..m₀, ρ (WithLp.toLp 2 fun _ : Fin 1 ↦ s) = 1 / 4) ∧
          (∀ k : Fin 2, m k ∈ Ω) ∧
          m 0 ≠ m 1 ∧
          IsGCVT C Ω ρ m ∧
          IsGCVTHJSolution C Ω ρ u m S ∧
          ¬ IsL2GCVT C Ω ρ m ∧
          ¬ IsL2GCVTHJSolution C Ω ρ u m S ∧
          fderiv ℝ (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
            ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
              ∂(densityMeasure Ω ρ)) m ≠ 0 := by
  intro C Ω ρ
  obtain ⟨hadm, hsym, hΩ_comp, hΩ_conv, hΩ_int, hρ_smooth, hρ_pos, hmass⟩ :=
    rho2_standing_hypotheses
  have hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x := fun x hx ↦ (hρ_pos x hx).le
  let M : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ρ (pt1 s)
  have hM_cont : Continuous M :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (hρ_smooth.continuous.comp continuous_pt1).intervalIntegrable a b) 0
  have hM0 : M 0 = 0 := intervalIntegral.integral_same
  have hM7 : M (7 / 16) = 8743 / 32768 := by
    dsimp only [M]
    change ∫ s in (0 : ℝ)..(7 / 16 : ℝ),
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 s) = _
    rw [rho2_integral_eval]; norm_num
  have hmem_Icc : (1 / 4 : ℝ) ∈ Set.Icc (M 0) (M (7 / 16)) := by rw [hM0, hM7]; norm_num
  obtain ⟨m₀, hm₀_Icc, hm₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 7 / 16) hM_cont.continuousOn hmem_Icc
  have hm₀_pos : 0 < m₀ := by
    rcases eq_or_lt_of_le hm₀_Icc.1 with h0 | hpos
    · rw [← h0, hM0] at hm₀_eq; norm_num at hm₀_eq
    · exact hpos
  have hm₀_lt : m₀ < 7 / 16 := by
    rcases eq_or_lt_of_le hm₀_Icc.2 with h7 | hlt
    · rw [h7, hM7] at hm₀_eq; norm_num at hm₀_eq
    · exact hlt
  refine ⟨⟨hadm, hsym, hΩ_comp, hΩ_conv, hΩ_int, hρ_smooth, hρ_pos, hmass⟩,
    m₀, ⟨hm₀_pos, hm₀_lt⟩, ?_⟩
  let m : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1 m₀, pt1 (2 - m₀)]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun k x ↦ geodesicDist C (m k) x
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := geodesicVoronoiCell C Ω m
  have hmΩ : ∀ k : Fin 2, m k ∈ Ω := fun k ↦ by
    fin_cases k
    · change m₀ ∈ Set.Icc (0 : ℝ) 2; exact ⟨hm₀_pos.le, by linarith⟩
    · change 2 - m₀ ∈ Set.Icc (0 : ℝ) 2; exact ⟨by linarith, by linarith⟩
  have hm_ne : m 0 ≠ m 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    change m₀ = 2 - m₀ at h0; linarith
  obtain ⟨hS0, hS1⟩ := voronoiCell_1d_two_eq (rfl : Ω = _) (by linarith : m₀ < 2 - m₀) (by ring)
  have hS0' : S 0 = {x | x 0 ∈ Set.Icc (0 : ℝ) 1} := hS0
  have hS1' : S 1 = {x | x 0 ∈ Set.Icc (1 : ℝ) 2} := hS1
  have hS0_sub : S 0 ⊆ Ω := fun x hx ↦ by rw [hS0'] at hx; exact ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hS1_sub : S 1 ⊆ Ω := fun x hx ↦ by
    rw [hS1'] at hx; exact ⟨(by norm_num : (0 : ℝ) ≤ 1).trans hx.1, hx.2⟩
  have hm0 : ∫ t in (0 : ℝ)..1, ρ (pt1 t) = 1 / 2 := by
    change ∫ t in (0 : ℝ)..1,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) = _
    rw [rho2_integral_eval]; norm_num
  have hm1 : ∫ t in (1 : ℝ)..2, ρ (pt1 t) = 1 / 2 := by
    change ∫ t in (1 : ℝ)..2,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) = _
    rw [rho2_integral_eval]; norm_num
  have hmed0 : ∫ t in (0 : ℝ)..m₀, ρ (pt1 t) = ∫ t in m₀..1, ρ (pt1 t) := by
    have hsplit : (∫ t in (0 : ℝ)..m₀, ρ (pt1 t)) + ∫ t in m₀..1, ρ (pt1 t) =
        ∫ t in (0 : ℝ)..1, ρ (pt1 t) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hρ_smooth.continuous.comp continuous_pt1).intervalIntegrable (μ := volume) 0 m₀)
        ((hρ_smooth.continuous.comp continuous_pt1).intervalIntegrable (μ := volume) m₀ 1)
    have hm₀_val : ∫ t in (0 : ℝ)..m₀, ρ (pt1 t) = 1 / 4 := hm₀_eq
    linarith
  have hmed1 : ∫ t in (1 : ℝ)..(2 - m₀), ρ (pt1 t) = ∫ t in (2 - m₀)..2, ρ (pt1 t) := by
    have hsym_rho : ∀ t : ℝ, ρ (pt1 (2 - t)) = ρ (pt1 t) := fun t ↦ by
      change 3 / 8 + 3 / 8 * (2 - t - 1) ^ 2 = 3 / 8 + 3 / 8 * (t - 1) ^ 2; ring
    have h1 : ∫ t in (2 - m₀)..2, ρ (pt1 t) = ∫ t in (0 : ℝ)..m₀, ρ (pt1 t) := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ ρ (pt1 t)) (a := 0) (b := m₀) 2
      simp only [sub_zero] at hcomp
      rw [← hcomp]; exact intervalIntegral.integral_congr fun t _ ↦ hsym_rho t
    have hsplit : (∫ t in (1 : ℝ)..(2 - m₀), ρ (pt1 t)) + ∫ t in (2 - m₀)..2, ρ (pt1 t) =
        ∫ t in (1 : ℝ)..2, ρ (pt1 t) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hρ_smooth.continuous.comp continuous_pt1).intervalIntegrable (μ := volume) 1 (2 - m₀))
        ((hρ_smooth.continuous.comp continuous_pt1).intervalIntegrable (μ := volume) (2 - m₀) 2)
    have hm₀_val : ∫ t in (0 : ℝ)..m₀, ρ (pt1 t) = 1 / 4 := hm₀_eq
    linarith
  have hgcvt : IsGCVT C Ω ρ m := fun k ↦ by
    refine ⟨(mem_geodesicVoronoiCell_iff _ _ _ _ _).mpr ⟨hmΩ k, fun j ↦ ?_⟩, fun z _ ↦ ?_⟩
    · rw [geodesicDist_self (hadm.2.2.1 (m k))]; exact geodesicDist_nonneg C (m j) (m k)
    · fin_cases k
      · exact l1_centroid_median_1d hm₀_pos.le (by linarith) hS0_sub hS0'
          hρ_smooth.continuous (fun x hx ↦ hρ_nn x (hS0_sub hx)) hmed0 z
      · exact l1_centroid_median_1d (by linarith) (by linarith) hS1_sub hS1'
          hρ_smooth.continuous (fun x hx ↦ hρ_nn x (hS1_sub hx)) hmed1 z
  have hhj := prop_gendist_equivalence_forward hadm Ω ρ m hgcvt
  have hM0 : (densityMeasure Ω ρ).real (S 0) = 1 / 2 := by
    rw [densityMeasure_real_1d (by norm_num) hS0_sub hS0' hρ_smooth.continuous
      (fun x hx ↦ hρ_nn x (hS0_sub hx)), hm0]
  have hc0 : ∫ t in (0 : ℝ)..1, ρ (pt1 t) * (m₀ - t) = (1 / 2) * (m₀ - 7 / 16) := by
    change ∫ t in (0 : ℝ)..1,
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * (m₀ - t) = _
    rw [rho2_lin_integral 0 1 m₀]
    rw [show (∫ t in (0 : ℝ)..1,
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t)) =
      1 / 2 by rw [rho2_integral_eval]; norm_num]
    rw [show (∫ t in (0 : ℝ)..1,
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * t) =
      7 / 32 by rw [rho2_moment_eval]; norm_num]
    ring
  have hnot_l2 : ¬ IsL2GCVT C Ω ρ m := by
    intro hl2
    have hmin := (hl2 0).2 (pt1 (7 / 16))
      (by change pt1 (7 / 16) ∈ S 0; rw [hS0']; exact ⟨by norm_num, by norm_num⟩)
    change ∫ x in S 0, geodesicDist C x (m 0) ^ 2 ∂(densityMeasure Ω ρ) ≤
      ∫ x in S 0, geodesicDist C x (pt1 (7 / 16)) ^ 2 ∂(densityMeasure Ω ρ) at hmin
    have hS0_meas : MeasurableSet (S 0) :=
      geodesicVoronoiCell_measurableSet hadm hΩ_comp.measurableSet m 0
    have hid_int := integrableOn_icc_1d (by norm_num) hS0_sub hS0' hρ_smooth.continuous
      (fun x hx ↦ hρ_nn x (hS0_sub hx)) continuous_id
    have hsq_int : ∀ z : EuclideanSpace ℝ (Fin 1),
        IntegrableOn (fun x ↦ ‖z - x‖ ^ 2) (S 0) (densityMeasure Ω ρ) := fun z ↦
      integrableOn_icc_1d (by norm_num) hS0_sub hS0' hρ_smooth.continuous
        (fun x hx ↦ hρ_nn x (hS0_sub hx)) ((continuous_const.sub continuous_id).norm.pow 2)
    have horth := euclidean_centroid_eq_center_of_mass hS0_meas (by rw [hM0]; norm_num)
      hid_int hsq_int (m 0)
    dsimp only at horth
    have hybar_eq : ((densityMeasure Ω ρ).real (S 0))⁻¹ • ∫ x in S 0, x ∂(densityMeasure Ω ρ) =
        pt1 (7 / 16) := by
      ext i; fin_cases i
      change ((densityMeasure Ω ρ).real (S 0))⁻¹ *
        (∫ x in S 0, x ∂(densityMeasure Ω ρ)) 0 = 7 / 16
      rw [hM0, setIntegral_vec1_coord0 (by norm_num) hS0_sub hS0' hρ_smooth.continuous
        (fun x hx ↦ hρ_nn x (hS0_sub hx))]
      change (1 / 2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2) (pt1 t) * t = 7 / 16
      rw [rho2_moment_eval]; norm_num
    rw [hybar_eq] at horth
    have hcomm1 : ∫ x in S 0, geodesicDist C x (m 0) ^ 2 ∂(densityMeasure Ω ρ) =
        ∫ x in S 0, geodesicDist C (m 0) x ^ 2 ∂(densityMeasure Ω ρ) :=
      setIntegral_congr_fun hS0_meas fun x _ ↦ by rw [geodesicDist_comm hsym x (m 0)]
    have hcomm2 : ∫ x in S 0, geodesicDist C x (pt1 (7 / 16)) ^ 2 ∂(densityMeasure Ω ρ) =
        ∫ x in S 0, geodesicDist C (pt1 (7 / 16)) x ^ 2 ∂(densityMeasure Ω ρ) :=
      setIntegral_congr_fun hS0_meas fun x _ ↦ by rw [geodesicDist_comm hsym x (pt1 (7 / 16))]
    have horth' : ∫ x in S 0, geodesicDist C (m 0) x ^ 2 ∂(densityMeasure Ω ρ) =
        (∫ x in S 0, geodesicDist C (pt1 (7 / 16)) x ^ 2 ∂(densityMeasure Ω ρ)) +
          (densityMeasure Ω ρ).real (S 0) * ‖m 0 - pt1 (7 / 16)‖ ^ 2 := horth
    have hmul_le : (densityMeasure Ω ρ).real (S 0) * ‖m 0 - pt1 (7 / 16)‖ ^ 2 ≤ 0 := by linarith
    have hpos : 0 < (densityMeasure Ω ρ).real (S 0) * ‖m 0 - pt1 (7 / 16)‖ ^ 2 := by
      rw [hM0, norm_sub_pt1, pt1_apply]
      change 0 < (1 / 2 : ℝ) * |m₀ - 7 / 16| ^ 2
      rw [sq_abs]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hm₀_lt.ne))
    linarith
  have hnot_l2_hj : ¬ IsL2GCVTHJSolution C Ω ρ u m S :=
    fun hl2hj ↦ hnot_l2 (prop_l2_gendist_equivalence_backward hadm hl2hj).1
  have hfd_ne : fderiv ℝ (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
        ∂(densityMeasure Ω ρ)) m ≠ 0 := by
    have hfd := hasFDerivAt_kMeansEnergy_1d_k2 (rfl : Ω = _) hρ_smooth.continuous hρ_nn
      hm₀_pos (by linarith : m₀ < 2 - m₀) (by linarith : 2 - m₀ < 2) (by ring)
    change HasFDerivAt _ _ m at hfd
    rw [hfd.fderiv]
    intro h0
    have hev := congrArg (fun L : (Fin 2 → EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ ↦
      L ![pt1 1, 0]) h0
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, zero_apply] at hev
    change (2 * ∫ t in (0 : ℝ)..1, ρ (pt1 t) * (m₀ - t)) * 1 +
      (2 * ∫ t in (1 : ℝ)..2, ρ (pt1 t) * (2 - m₀ - t)) * 0 = 0 at hev
    rw [hc0, mul_zero, add_zero, mul_one] at hev
    linarith
  exact ⟨hm₀_eq, hmΩ, hm_ne, hgcvt, hhj, hnot_l2, hnot_l2_hj, hfd_ne⟩

/-- Combined refutation of literal Proposition 2.2 under all
standing hypotheses (smooth strictly positive probability density `ρ`, compact convex domain `Ω`
with nonempty interior, centrally symmetric `(1, 1)`-admissible Euclidean control field `C`),
covering both `K = 1` (on `[0, 1]` with `ρ(x) = 1/2 + x₀`) and `K = 2` distinct generators
(both directions on `[0, 2]` with `ρ(x) = 3/8 + 3/8 * (x₀ - 1)^2`). -/
theorem prop_gendist_equivalence_printed_counterexample :
    let C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
      euclideanControlField
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let ρ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 / 2 + x 0
    let y₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 fun _ : Fin 1 ↦ (7 / 12 : ℝ)]
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}
    let ρ₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 / 8 + 3 / 8 * (x 0 - 1) ^ 2
    let y₂ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 fun _ : Fin 1 ↦ (7 / 16 : ℝ),
        WithLp.toLp 2 fun _ : Fin 1 ↦ (25 / 16 : ℝ)]
    (IsAdmissibleControlField C 1 1 ∧ IsCentrallySymmetricControl C ∧
      IsCompact V ∧ Convex ℝ V ∧ (interior V).Nonempty ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) ρ₁ ∧ (∀ x ∈ V, 0 < ρ₁ x) ∧
      (densityMeasure V ρ₁).real V = 1 ∧ y₁ 0 ∈ V ∧
      fderiv ℝ (fun w : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        ∫ x in V, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 1 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure V ρ₁)) y₁ = 0 ∧
      IsL2GCVT C V ρ₁ y₁ ∧
      ¬ IsGCVT C V ρ₁ y₁ ∧
      ∀ (u : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
        (S : Fin 1 → Set (EuclideanSpace ℝ (Fin 1))),
        ¬ IsGCVTHJSolution C V ρ₁ u y₁ S) ∧
    (IsAdmissibleControlField C 1 1 ∧ IsCentrallySymmetricControl C ∧
      IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) ρ₂ ∧ (∀ x ∈ Ω, 0 < ρ₂ x) ∧
      (densityMeasure Ω ρ₂).real Ω = 1 ∧
      (∀ k : Fin 2, y₂ k ∈ Ω) ∧ y₂ 0 ≠ y₂ 1 ∧
      fderiv ℝ (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure Ω ρ₂)) y₂ = 0 ∧
      IsL2GCVT C Ω ρ₂ y₂ ∧
      ¬ IsGCVT C Ω ρ₂ y₂ ∧
      ∀ (u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
        (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1))),
        ¬ IsGCVTHJSolution C Ω ρ₂ u y₂ S) ∧
    (∃ m₀ ∈ Set.Ioo (0 : ℝ) (7 / 16),
      let m : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
        ![WithLp.toLp 2 fun _ : Fin 1 ↦ m₀,
          WithLp.toLp 2 fun _ : Fin 1 ↦ 2 - m₀]
      let u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun k x ↦ geodesicDist C (m k) x
      let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := geodesicVoronoiCell C Ω m
      (∀ k : Fin 2, m k ∈ Ω) ∧ m 0 ≠ m 1 ∧
      IsGCVT C Ω ρ₂ m ∧ IsGCVTHJSolution C Ω ρ₂ u m S ∧
      ¬ IsL2GCVT C Ω ρ₂ m ∧
      fderiv ℝ (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
        ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure Ω ρ₂)) m ≠ 0) := by
  intro C V ρ₁ y₁ Ω ρ₂ y₂
  have hk1 :
      IsAdmissibleControlField C 1 1 ∧ IsCentrallySymmetricControl C ∧
      IsCompact V ∧ Convex ℝ V ∧ (interior V).Nonempty ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) ρ₁ ∧ (∀ x ∈ V, 0 < ρ₁ x) ∧
      (densityMeasure V ρ₁).real V = 1 ∧ y₁ 0 ∈ V ∧
      fderiv ℝ (fun w : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        ∫ x in V, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 1 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure V ρ₁)) y₁ = 0 ∧
      IsL2GCVT C V ρ₁ y₁ ∧
      ¬ IsGCVT C V ρ₁ y₁ ∧
      ∀ (u : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
        (S : Fin 1 → Set (EuclideanSpace ℝ (Fin 1))),
        ¬ IsGCVTHJSolution C V ρ₁ u y₁ S := by
    obtain ⟨hρ₁_smooth, hρ₁_pos, hmass₁, hybar0, hybarV, hz₀V, hl2_strict, hl1_lt⟩ :=
      euclidean_center_of_mass_not_l1_centroid
    have hadm := (isAdmissible_euclideanControlField (d := 1)).1
    have hsym := (isAdmissible_euclideanControlField (d := 1)).2
    have hybar_eq : ((densityMeasure V ρ₁).real V)⁻¹ • ∫ x in V, x ∂(densityMeasure V ρ₁) =
        y₁ 0 := by ext i; fin_cases i; exact hybar0
    have hV_cell : geodesicVoronoiCell C V y₁ 0 = V := by
      ext x; simp only [mem_geodesicVoronoiCell_iff]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun j ↦ by fin_cases j; exact le_rfl⟩⟩
    have hmin_global : ∀ w : Fin 1 → EuclideanSpace ℝ (Fin 1),
        (∫ x in V, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 1 ↦ dist x (y₁ k) ^ 2)
          ∂(densityMeasure V ρ₁)) ≤
        (∫ x in V, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 1 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure V ρ₁)) := fun w ↦ by
      have hinf_eq : ∀ u : Fin 1 → EuclideanSpace ℝ (Fin 1), ∀ x : EuclideanSpace ℝ (Fin 1),
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 1 ↦ dist x (u k) ^ 2) =
            ‖u 0 - x‖ ^ 2 := fun u x ↦ by
        refine le_antisymm
          ((Finset.inf'_le (fun k : Fin 1 ↦ dist x (u k) ^ 2) (Finset.mem_univ 0)).trans_eq
            (by rw [dist_comm x (u 0), dist_eq_norm]))
          (Finset.le_inf' Finset.univ_nonempty (fun k : Fin 1 ↦ dist x (u k) ^ 2) fun k _ ↦ by
            fin_cases k; change ‖u 0 - x‖ ^ 2 ≤
              dist x (u 0) ^ 2; rw [dist_comm x (u 0), dist_eq_norm])
      simp_rw [hinf_eq]
      by_cases hw : w 0 = y₁ 0
      · rw [hw]
      · rw [← hybar_eq] at hw ⊢; exact (hl2_strict (w 0) hw).le
    have hloc : IsLocalMin (fun w : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        ∫ x in V, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 1 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure V ρ₁)) y₁ := Filter.Eventually.of_forall hmin_global
    have hfd1 : fderiv ℝ (fun w : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        ∫ x in V, Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 1 ↦ dist x (w k) ^ 2)
          ∂(densityMeasure V ρ₁)) y₁ = 0 := hloc.fderiv_eq_zero
    have hy₁V : y₁ 0 ∈ V := by rw [← hybar_eq]; exact hybarV
    have hl2_1 : IsL2GCVT C V ρ₁ y₁ := fun k ↦ by
      fin_cases k
      refine ⟨(mem_geodesicVoronoiCell_iff _ _ _ _ _).mpr ⟨hy₁V,
        fun j ↦ by fin_cases j; exact le_rfl⟩, fun z _ ↦ ?_⟩
      change ∫ x in geodesicVoronoiCell C V y₁ 0,
        geodesicDist C x (y₁ 0) ^ 2 ∂(densityMeasure V ρ₁) ≤
        ∫ x in geodesicVoronoiCell C V y₁ 0, geodesicDist C x z ^ 2 ∂(densityMeasure V ρ₁)
      rw [hV_cell]
      have hdist_sq : ∀ u x : EuclideanSpace ℝ (Fin 1),
          geodesicDist C x u ^ 2 = ‖u - x‖ ^ 2 := fun u x ↦ by
        rw [(geodesicDist_euclidean x u).1, dist_comm x u, dist_eq_norm]
      simp_rw [hdist_sq]
      by_cases hz : z = y₁ 0
      · rw [hz]
      · rw [← hybar_eq] at hz ⊢; exact (hl2_strict z hz).le
    have hnot_gcvt1 : ¬ IsGCVT C V ρ₁ y₁ := by
      intro hgcvt
      let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (3 / 5 : ℝ)
      have hmin0 := (hgcvt 0).2 z₀ (by rw [hV_cell]; exact hz₀V)
      change ∫ x in geodesicVoronoiCell C V y₁ 0, geodesicDist C (y₁ 0) x ∂(densityMeasure V ρ₁) ≤
        ∫ x in geodesicVoronoiCell C V y₁ 0, geodesicDist C z₀ x ∂(densityMeasure V ρ₁) at hmin0
      rw [hV_cell] at hmin0
      have hdist : ∀ u x : EuclideanSpace ℝ (Fin 1), geodesicDist C u x = ‖u - x‖ := fun u x ↦ by
        rw [(geodesicDist_euclidean u x).1, dist_eq_norm]
      simp_rw [hdist, ← hybar_eq] at hmin0; linarith
    exact ⟨hadm, hsym, isCompact_icc_1d 0 1, convex_icc_1d 0 1,
      ⟨pt1 (1 / 2), by rw [interior_icc_1d 0 1]; exact ⟨by norm_num, by norm_num⟩⟩,
      hρ₁_smooth, hρ₁_pos, hmass₁, hy₁V, hfd1, hl2_1, hnot_gcvt1,
      fun u S hsol ↦ hnot_gcvt1 (prop_gendist_equivalence_backward hadm hsol).1⟩
  obtain ⟨⟨hadm, hsym, hΩ_comp, hΩ_conv, hΩ_int, hρ₂_smooth, hρ₂_pos, hmass₂⟩,
    hyΩ, hy_ne, _, _, hfd₂, hl2₂, _, hnot_gcvt₂, _, hnot_all₂⟩ :=
    prop_gendist_equivalence_dir1_counterexample
  obtain ⟨_, m₀, hm₀, _, hmΩ, hm_ne, hgcvt_m, hhj_m, hnot_l2_m, _, hfd_m⟩ :=
    prop_gendist_equivalence_dir2_counterexample
  exact ⟨hk1, ⟨hadm, hsym, hΩ_comp, hΩ_conv, hΩ_int, hρ₂_smooth, hρ₂_pos, hmass₂, hyΩ, hy_ne,
    hfd₂, hl2₂, hnot_gcvt₂, hnot_all₂⟩,
    ⟨m₀, hm₀, hmΩ, hm_ne, hgcvt_m, hhj_m, hnot_l2_m, hfd_m⟩⟩

end Proposition22Counterexamples

end Papers.arxiv_2106_10663
