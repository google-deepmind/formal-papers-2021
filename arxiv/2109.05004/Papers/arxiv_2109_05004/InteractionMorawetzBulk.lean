module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moini,
   "Kinetic interaction Morawetz and concentration estimates",
   arXiv:2109.05004 (v1), https://arxiv.org/abs/2109.05004.
   Original paper copyright (c) 2021 Nima Moini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2109_05004.Mesoscopic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Two-Particle Radial Angular Dissipation Bulk Estimate

Formalization of the regularized two-particle radial angular dissipation estimate along
characteristics from Section 2 of `main.tex` (`arXiv:2109.05004v1`) on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrableOn_twoParticleRadialBulk_Ioi`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleRadialBulk_Ioi_le`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleRadialBulk_Ioi_lt`:
  space-time integrability and sharp a priori bounds `≤ (M(0) + E(0))²` (and `<` for `M(0) > 0`)
  for the two-particle radial angular dissipation integral on `ℝ^{4n} × (0, ∞)`.
* `Papers.arxiv_2109_05004.integrableOn_twoParticleRadialBulk_twoSol_Ioi`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.interactionMorawetzBall_Ioc_le`:
  two-solution radial dissipation bound (for shifted-observer arguments) and finite-horizon
  regularized Morawetz ball bound used in Theorem 2.1.
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_2109_05004

private abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Phase (n : ℕ) := RVec n × RVec n
private abbrev TwoPhase (n : ℕ) := Phase n × Phase n
private abbrev KOp (n : ℕ) := (RVec n → RVec n → ℝ → ℝ) → RVec n → RVec n → ℝ → ℝ
private noncomputable abbrev ProdIoc (n : ℕ) (T : ℝ) : Measure (TwoPhase n × ℝ) :=
  volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))
private noncomputable abbrev ProdIoi (n : ℕ) : Measure (TwoPhase n × ℝ) :=
  volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))
private noncomputable abbrev MassEnergy {n : ℕ} (f : RVec n → RVec n → ℝ → ℝ) : ℝ :=
  totalMass f 0 + totalEnergy f 0

private lemma norm_sub_le_one_add_sq_mul {n : ℕ} (ξ ξ₀ : RVec n) :
    ‖ξ - ξ₀‖ + 1 / 2 ≤ (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ₀‖ ^ 2) := by
  have := norm_sub_le ξ ξ₀
  nlinarith [sq_nonneg (‖ξ‖ - 1 / 2), sq_nonneg (‖ξ₀‖ - 1 / 2),
    mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖ξ₀‖)]

private lemma norm_sub_sq_le_two_mul_one_add_sq {n : ℕ} (ξ ξ₀ : RVec n) :
    ‖ξ - ξ₀‖ ^ 2 ≤ 2 * ((1 + ‖ξ‖ ^ 2) * (1 + ‖ξ₀‖ ^ 2)) := by
  have : ‖ξ - ξ₀‖ ^ 2 ≤ (‖ξ‖ + ‖ξ₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ξ ξ₀) 2
  nlinarith [sq_nonneg (‖ξ‖ - ‖ξ₀‖), mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖ξ₀‖)]

private lemma integrable_twoPhase_prod {n : ℕ} {g₁ g₂ : Phase n → ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
    Integrable (fun q : TwoPhase n ↦ g₁ q.2 * g₂ q.1) volume :=
  ((Measure.measurePreserving_swap (μ := (volume : Measure (Phase n)))
    (ν := (volume : Measure (Phase n)))).integrable_comp_emb
    (Homeomorph.prodComm (Phase n) (Phase n)).measurableEmbedding).mpr (hg₁.mul_prod hg₂)

private lemma integral_twoPhase_prod {n : ℕ} (g₁ g₂ : Phase n → ℝ) :
    (∫ q : TwoPhase n, g₁ q.2 * g₂ q.1) = (∫ p : Phase n, g₁ p) * (∫ p : Phase n, g₂ p) := by
  rw [← integral_prod_mul, Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (Phase n)))
    (ν := (volume : Measure (Phase n)))).integral_comp
    (Homeomorph.prodComm (Phase n) (Phase n)).measurableEmbedding (fun r ↦ g₁ r.1 * g₂ r.2)

private lemma integrable_mass_plus_energy_slice {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : Phase n ↦ f p.1 p.2 t * (1 + ‖p.2‖ ^ 2)) volume :=
  ((hsol.integrable_timeSlice ht).add (hsol.integrable_timeSlice_energy ht)).congr
    (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)

private def charShiftHomeomorph {n : ℕ} (t : ℝ) : Phase n ≃ₜ Phase n :=
  ⟨⟨fun p ↦ (p.1 + t • p.2, p.2), fun p ↦ (p.1 + (-t) • p.2, p.2),
    fun p ↦ by ext <;> simp [add_assoc], fun p ↦ by ext <;> simp [add_assoc]⟩,
    by fun_prop, by fun_prop⟩

private lemma measurePreserving_charShift {n : ℕ} (t : ℝ) :
    MeasurePreserving (charShiftHomeomorph t : Phase n → Phase n) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (RVec n)))
    (ν := (volume : Measure (RVec n)))).comp
    (((MeasurePreserving.id volume).skew_product (g := fun ξ x ↦ x + t • ξ) (by fun_prop)
      (Filter.Eventually.of_forall fun ξ ↦
        (measurePreserving_add_right volume (t • ξ)).map_eq)).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (RVec n)))
        (ν := (volume : Measure (RVec n)))))

private def twoCharShiftHomeomorph {n : ℕ} (t : ℝ) : TwoPhase n ≃ₜ TwoPhase n :=
  (charShiftHomeomorph t).prodCongr (charShiftHomeomorph t)

private lemma measurePreserving_twoCharShift {n : ℕ} (t : ℝ) :
    MeasurePreserving (twoCharShiftHomeomorph t : TwoPhase n → TwoPhase n) volume volume :=
  (measurePreserving_charShift t).prod (measurePreserving_charShift t)

private lemma integrable_comp_twoCharShift_iff {n : ℕ} (t : ℝ) {g : TwoPhase n → ℝ} :
    Integrable (fun q : TwoPhase n ↦
      g ((q.1.1 + t • q.1.2, q.1.2), (q.2.1 + t • q.2.2, q.2.2))) volume ↔ Integrable g volume :=
  (measurePreserving_twoCharShift t).integrable_comp_emb
    (twoCharShiftHomeomorph t).measurableEmbedding

private lemma integral_comp_twoCharShift {n : ℕ} (t : ℝ) (g : TwoPhase n → ℝ) :
    (∫ q : TwoPhase n, g ((q.1.1 + t • q.1.2, q.1.2), (q.2.1 + t • q.2.2, q.2.2))) =
      ∫ q : TwoPhase n, g q :=
  (measurePreserving_twoCharShift t).integral_comp (twoCharShiftHomeomorph t).measurableEmbedding g

private lemma measurePreserving_fiberProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (φ : β → α → α) (h_meas : Measurable fun p : α × β ↦ (φ p.2 p.1, p.2))
    (h_mp : ∀ t, MeasurePreserving (φ t) μ μ) :
    MeasurePreserving (fun p : α × β ↦ (φ p.2 p.1, p.2)) (μ.prod ν) (μ.prod ν) := by
  refine ⟨h_meas, (Measure.prod_eq (μ := μ) (ν := ν) fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply h_meas (hA.prod hB), Measure.prod_apply_symm (h_meas (hA.prod hB))]
  have h_sec : ∀ t : β, μ ((fun x : α ↦ (x, t)) ⁻¹'
      ((fun p : α × β ↦ (φ p.2 p.1, p.2)) ⁻¹' (A ×ˢ B))) = B.indicator (fun _ ↦ μ A) t := fun t ↦ by
    by_cases htB : t ∈ B
    · rw [show (fun x : α ↦ (x, t)) ⁻¹' _ = φ t ⁻¹' A by ext x; simp [htB],
        (h_mp t).measure_preimage hA.nullMeasurableSet, Set.indicator_of_mem htB]
    · rw [show (fun x : α ↦ (x, t)) ⁻¹' _ = ∅ by ext x; simp [htB],
        measure_empty, Set.indicator_of_notMem htB]
  simp_rw [h_sec]; rw [lintegral_indicator hB, setLIntegral_const, mul_comm]

private noncomputable def regRadialInner {n : ℕ} (ε : ℝ) (u w : RVec n) : ℝ :=
  (√(‖u‖ ^ 2 + ε ^ 2))⁻¹ * inner ℝ u w

private noncomputable def regDerivWeight {n : ℕ} (ε : ℝ) (u w : RVec n) : ℝ :=
  (‖u‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2 + ε ^ 2 * ‖w‖ ^ 2) /
    (√(‖u‖ ^ 2 + ε ^ 2)) ^ 3

private noncomputable def bulkWeight {n : ℕ} (u w : RVec n) : ℝ :=
  ‖u‖⁻¹ * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2

private lemma abs_regRadialInner_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u w : RVec n) :
    |regRadialInner ε u w| ≤ ‖w‖ := by
  dsimp only [regRadialInner]
  have hr_pos : 0 < √(‖u‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu_le : ‖u‖ ≤ √(‖u‖ ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u w) (inv_nonneg.mpr hr_pos.le)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le (norm_nonneg w))
      (inv_nonneg.mpr hr_pos.le))).trans_eq (by field_simp [hr_pos.ne'])

private lemma abs_regRadialInner_le_one_add_sq_mul {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (u ξ ξ₀ : RVec n) : |regRadialInner ε u (ξ - ξ₀)| ≤ (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ₀‖ ^ 2) := by
  linarith [abs_regRadialInner_le hε u (ξ - ξ₀), norm_sub_le_one_add_sq_mul ξ ξ₀]

private lemma bulkWeight_nonneg {n : ℕ} (u w : RVec n) : 0 ≤ bulkWeight u w := by
  dsimp only [bulkWeight]; positivity

private lemma regDerivWeight_nonneg {n : ℕ} (ε : ℝ) (u w : RVec n) : 0 ≤ regDerivWeight ε u w := by
  dsimp only [regDerivWeight]; positivity

private lemma regDerivWeight_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u w : RVec n) :
    regDerivWeight ε u w ≤ ε⁻¹ * ‖w‖ ^ 2 := by
  dsimp only [regDerivWeight]
  have hr_pos : 0 < √(‖u‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hε_le : ε ≤ √(‖u‖ ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u‖])
  have hr_sq : √(‖u‖ ^ 2 + ε ^ 2) ^ 2 = ‖u‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have h_sin_le : Real.sin (InnerProductGeometry.angle u w) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have h_num : ‖u‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2 + ε ^ 2 * ‖w‖ ^ 2 ≤
      √(‖u‖ ^ 2 + ε ^ 2) ^ 2 * ‖w‖ ^ 2 := by
    rw [hr_sq]; nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖w‖)]
  exact ((div_le_div_of_nonneg_right h_num (pow_nonneg hr_pos.le 3)).trans_eq
    (by field_simp [hr_pos.ne'])).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hε hε_le) (sq_nonneg ‖w‖))

private lemma regDerivWeight_ball_le {n : ℕ} {R : ℝ} (hR : 0 < R) {u : RVec n}
    (hu : ‖u‖ < R) (w : RVec n) : R⁻¹ * ‖w‖ ^ 2 ≤ 8 * regDerivWeight R u w := by
  have h_u2 : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu.le 2
  have hr_pos : 0 < √(‖u‖ ^ 2 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr_le : √(‖u‖ ^ 2 + R ^ 2) ≤ 2 * R :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg R]⟩
  have hr_cube : √(‖u‖ ^ 2 + R ^ 2) ^ 3 ≤ 8 * R ^ 3 :=
    (pow_le_pow_left₀ hr_pos.le hr_le 3).trans_eq (by ring)
  have h_num : R ^ 2 * ‖w‖ ^ 2 ≤
      ‖u‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2 + R ^ 2 * ‖w‖ ^ 2 := by
    linarith [show 0 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2 by
      positivity]
  calc R⁻¹ * ‖w‖ ^ 2 = 8 * (R ^ 2 * ‖w‖ ^ 2 / (8 * R ^ 3)) := by field_simp [hR.ne']
    _ ≤ 8 * (R ^ 2 * ‖w‖ ^ 2 / √(‖u‖ ^ 2 + R ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hr_pos 3) hr_cube) (by norm_num)
    _ ≤ 8 * regDerivWeight R u w :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_num (pow_nonneg hr_pos.le 3))
          (by norm_num)

private lemma hasDerivAt_regRadialInner {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u w : RVec n) (t : ℝ) :
    HasDerivAt (fun s ↦ regRadialInner ε (u + s • w) w) (regDerivWeight ε (u + t • w) w) t := by
  set g : ℝ → RVec n := fun s ↦ u + s • w; set r : ℝ → ℝ := fun s ↦ √(‖g s‖ ^ 2 + ε ^ 2)
  have hr_pos : 0 < r t := Real.sqrt_pos.mpr (by positivity)
  have hg_deriv : HasDerivAt g w t := by
    simpa [g, one_smul] using ((hasDerivAt_id t).smul_const w).const_add u
  have h_r : HasDerivAt r (inner ℝ (g t) w / r t) t := by
    convert (hg_deriv.norm_sq.add_const (ε ^ 2)).sqrt (by positivity) using 1
    dsimp only [r]; field_simp [hr_pos.ne']
  have h_inn : HasDerivAt (fun s ↦ inner ℝ (g s) w) (‖w‖ ^ 2) t := by
    convert hg_deriv.inner ℝ (hasDerivAt_const t w) using 1; simp
  have h_prod := (h_r.inv hr_pos.ne').mul h_inn
  change HasDerivAt (fun s ↦ (r s)⁻¹ * inner ℝ (g s) w) (regDerivWeight ε (g t) w) t
  convert h_prod using 1
  have h_cs : 0 ≤ inner ℝ (g t) (g t) * inner ℝ w w - inner ℝ (g t) w * inner ℝ (g t) w :=
    sub_nonneg.mpr (real_inner_mul_inner_self_le (g t) w)
  have h_sin_sq : (Real.sin (InnerProductGeometry.angle (g t) w) * (‖g t‖ * ‖w‖)) ^ 2 =
      ‖g t‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ (g t) w ^ 2 := by
    rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, Real.sq_sqrt h_cs,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  have hr_sq : r t ^ 2 = ‖g t‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  dsimp only [regDerivWeight]
  calc (‖g t‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle (g t) w) ^ 2 +
        ε ^ 2 * ‖w‖ ^ 2) / r t ^ 3 =
      ((Real.sin (InnerProductGeometry.angle (g t) w) * (‖g t‖ * ‖w‖)) ^ 2 +
        ε ^ 2 * ‖w‖ ^ 2) / r t ^ 3 := by ring
    _ = (r t ^ 2 * ‖w‖ ^ 2 - inner ℝ (g t) w ^ 2) / r t ^ 3 := by rw [h_sin_sq, hr_sq]; ring
    _ = -(inner ℝ (g t) w / r t) / r t ^ 2 * inner ℝ (g t) w + (r t)⁻¹ * ‖w‖ ^ 2 := by
      field_simp [hr_pos.ne']; ring

private lemma measurable_angle_of_measurable {n : ℕ} {α : Type*} [MeasurableSpace α]
    {u v : α → RVec n} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ InnerProductGeometry.angle (u a) (v a)) :=
  Real.continuous_arccos.measurable.comp
    ((isBoundedBilinearMap_inner.continuous.measurable.comp (hu.prodMk hv)).div
      (hu.norm.mul hv.norm))

private lemma measurable_sin_sq_angle {n : ℕ} {α : Type*} [MeasurableSpace α]
    {u v : α → RVec n} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ Real.sin (InnerProductGeometry.angle (u a) (v a)) ^ 2) :=
  (Real.continuous_sin.measurable.comp (measurable_angle_of_measurable hu hv)).pow_const 2

private lemma measurable_regRadialInner_of_measurable {n : ℕ} {α : Type*} [MeasurableSpace α]
    (ε : ℝ) {u v : α → RVec n} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ regRadialInner ε (u a) (v a)) :=
  (Real.continuous_sqrt.measurable.comp ((hu.norm.pow_const 2).add measurable_const)).inv.mul
    (isBoundedBilinearMap_inner.continuous.measurable.comp (hu.prodMk hv))

private lemma measurable_regDerivWeight_of_measurable {n : ℕ} {α : Type*} [MeasurableSpace α]
    (ε : ℝ) {u v : α → RVec n} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ regDerivWeight ε (u a) (v a)) :=
  ((((hu.norm.pow_const 2).mul (hv.norm.pow_const 2)).mul (measurable_sin_sq_angle hu hv)).add
    (measurable_const.mul (hv.norm.pow_const 2))).div
    ((Real.continuous_sqrt.measurable.comp ((hu.norm.pow_const 2).add measurable_const)).pow_const
      3)

private lemma measurable_bulkWeight_of_measurable {n : ℕ} {α : Type*} [MeasurableSpace α]
    {u v : α → RVec n} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ bulkWeight (u a) (v a)) :=
  (hu.norm.inv.mul (hv.norm.pow_const 2)).mul (measurable_sin_sq_angle hu hv)

private lemma intervalIntegrable_of_bound_const {g : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 T)))
    (hb : ∀ s ∈ Set.Ioc 0 T, ‖g s‖ ≤ C) : IntervalIntegrable g volume 0 T := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ C) intervalIntegrable_const
    (by rwa [Set.uIoc_of_le hT]) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Set.uIoc_of_le hT] at hs; exact hb s hs

private lemma char_trajectory_le {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) {G : Phase n → ℝ}
    (hG_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) T, |I f (p.1 + s • p.2) p.2 s| ≤ G p)
    (p : Phase n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    f (p.1 + s • p.2) p.2 s ≤ f p.1 p.2 0 + T * G p := by
  have hint : IntervalIntegrable (fun r ↦ I f (p.1 + r • p.2) p.2 r) volume 0 s :=
    intervalIntegrable_of_bound_const hs.1
      (hsol.2.2.2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      fun r hr ↦ by rw [Real.norm_eq_abs]; exact hG_bound p r ⟨hr.1.le, hr.2.trans hs.2⟩
  rw [hsol.2.2.1.integral_eq p.1 p.2 hs.1 hint]
  have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
    (C := G p) fun r hr ↦ by
      rw [Set.uIoc_of_le hs.1] at hr; rw [Real.norm_eq_abs]
      exact hG_bound p r ⟨hr.1.le, hr.2.trans hs.2⟩
  rw [sub_zero, abs_of_nonneg hs.1, Real.norm_eq_abs] at h_norm
  linarith [(le_abs_self _).trans h_norm,
    mul_le_mul_of_nonneg_right hs.2 ((abs_nonneg _).trans (hG_bound p 0 ⟨le_rfl, hT⟩))]

private lemma aestronglyMeasurable_charShift_prod {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun q : Phase n × ℝ ↦ f (q.1.1 + q.2 • q.1.2) q.1.2 q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  obtain ⟨G₁, _, _, hG₁_bound⟩ := hsol.2.2.2.2.1 T hT
  have h_ind_meas : Measurable (fun r : (Phase n × ℝ) × ℝ ↦
      (Set.Ioc (0 : ℝ) r.1.2).indicator (fun s ↦ I f (r.1.1.1 + s • r.1.1.2) r.1.1.2 s) r.2) :=
    (hsol.2.2.2.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
  refine (hsol.2.2.2.2.2.1.aestronglyMeasurable.comp_fst.add
    (h_ind_meas.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable).congr
    ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono fun q hq ↦ ?_)
  dsimp only [Pi.add_apply]
  have hint : IntervalIntegrable (fun s ↦ I f (q.1.1 + s • q.1.2) q.1.2 s) volume 0 q.2 :=
    intervalIntegrable_of_bound_const hq.1.le
      (hsol.2.2.2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      fun s hs ↦ by rw [Real.norm_eq_abs]; exact hG₁_bound q.1 s ⟨hs.1.le, hs.2.trans hq.2⟩
  rw [hsol.2.2.1.integral_eq q.1.1 q.1.2 hq.1.le hint,
    intervalIntegral.integral_of_le hq.1.le, integral_indicator measurableSet_Ioc]

private lemma aestronglyMeasurable_eval_prod {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun q : Phase n × ℝ ↦ f q.1.1 q.1.2 q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  have h_mp := measurePreserving_fiberProd (ν := volume.restrict (Set.Ioc (0 : ℝ) T))
    (fun (t : ℝ) (p : Phase n) ↦ (p.1 + (-t) • p.2, p.2)) (by fun_prop)
    (fun t ↦ measurePreserving_charShift (-t))
  exact ((aestronglyMeasurable_charShift_prod hsol hT).comp_measurePreserving h_mp).congr
    (Filter.Eventually.of_forall fun q ↦ by simp [neg_smul])

private lemma aestronglyMeasurable_lift_twoPhase {n : ℕ} {g : Phase n × ℝ → ℝ} {T : ℝ}
    {proj : TwoPhase n → Phase n} (hproj : QuasiMeasurePreserving proj volume volume)
    (hg : AEStronglyMeasurable g (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T)))) :
    AEStronglyMeasurable (fun r : TwoPhase n × ℝ ↦ g (proj r.1, r.2))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) :=
  hg.comp_quasiMeasurePreserving (hproj.prodMap (QuasiMeasurePreserving.id _))

private lemma integrable_mul_one_add_norm_sq {n : ℕ} {G : Phase n → ℝ}
    (hG : Integrable G volume) (hG_en : Integrable (fun p : Phase n ↦ G p * ‖p.2‖ ^ 2) volume) :
    Integrable (fun p : Phase n ↦ G p * (1 + ‖p.2‖ ^ 2)) volume :=
  (hG.add hG_en).congr (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)

private lemma integrable_twoPhase_charMajorant {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) :
    ∃ H : Phase n → ℝ, Integrable (fun p : Phase n ↦ H p * (1 + ‖p.2‖ ^ 2)) volume ∧
      ∀ (p : Phase n) (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
        0 ≤ f (p.1 + s • p.2) p.2 s ∧ f (p.1 + s • p.2) p.2 s ≤ H p := by
  obtain ⟨G, hG, hG_en, hG_bound⟩ := hsol.2.2.2.2.1 T hT
  refine ⟨fun p ↦ f p.1 p.2 0 + T * G p, ?_, fun p s hs ↦
    ⟨hsol.1 (p.1 + s • p.2) p.2 s hs.1, char_trajectory_le hsol hT hG_bound p hs⟩⟩
  exact ((integrable_mass_plus_energy_slice hsol le_rfl).add
    ((integrable_mul_one_add_norm_sq hG hG_en).const_mul T)).congr
    (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)

/-- Joint measurability of a two-particle density product over phase space and `(0, T]`. -/
lemma aestronglyMeasurable_twoPhase_prod_eval_Ioc {n : ℕ}
    {I₁ I₂ : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun r : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) × ℝ ↦
      f₂ r.1.2.1 r.1.2.2 r.2 * f₁ r.1.1.1 r.1.1.2 r.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) :=
  (aestronglyMeasurable_lift_twoPhase Measure.quasiMeasurePreserving_snd
    (aestronglyMeasurable_eval_prod hsol₂ hT)).mul
    (aestronglyMeasurable_lift_twoPhase Measure.quasiMeasurePreserving_fst
      (aestronglyMeasurable_eval_prod hsol₁ hT))

private noncomputable def regInterSnd {n : ℕ} (I₂ : KOp n) (f₂ f₁ : RVec n → RVec n → ℝ → ℝ)
    (ε : ℝ) (q : TwoPhase n) (s : ℝ) : ℝ :=
  I₂ f₂ (q.2.1 + s • q.2.2) q.2.2 s * f₁ (q.1.1 + s • q.1.2) q.1.2 s *
    regRadialInner ε ((q.2.1 - q.1.1) + s • (q.2.2 - q.1.2)) (q.2.2 - q.1.2)

private noncomputable def regInterFst {n : ℕ} (f₂ : RVec n → RVec n → ℝ → ℝ)
    (I₁ : KOp n) (f₁ : RVec n → RVec n → ℝ → ℝ) (ε : ℝ) (q : TwoPhase n) (s : ℝ) : ℝ :=
  f₂ (q.2.1 + s • q.2.2) q.2.2 s * I₁ f₁ (q.1.1 + s • q.1.2) q.1.2 s *
    regRadialInner ε ((q.2.1 - q.1.1) + s • (q.2.2 - q.1.2)) (q.2.2 - q.1.2)

private noncomputable def regBulkTerm {n : ℕ} (f₂ f₁ : RVec n → RVec n → ℝ → ℝ)
    (ε : ℝ) (q : TwoPhase n) (s : ℝ) : ℝ :=
  f₂ (q.2.1 + s • q.2.2) q.2.2 s * f₁ (q.1.1 + s • q.1.2) q.1.2 s *
    regDerivWeight ε ((q.2.1 - q.1.1) + s • (q.2.2 - q.1.2)) (q.2.2 - q.1.2)

private noncomputable def regFluxTerm {n : ℕ} (f₂ f₁ : RVec n → RVec n → ℝ → ℝ)
    (ε : ℝ) (q : TwoPhase n) (s : ℝ) : ℝ :=
  f₂ (q.2.1 + s • q.2.2) q.2.2 s * f₁ (q.1.1 + s • q.1.2) q.1.2 s *
    regRadialInner ε ((q.2.1 - q.1.1) + s • (q.2.2 - q.1.2)) (q.2.2 - q.1.2)

private lemma regInterSnd_integral_eq_zero {n : ℕ} {I₁ I₂ : KOp n} {f₁ f₂ : RVec n → RVec n → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    Integrable (fun r : TwoPhase n × ℝ ↦ regInterSnd I₂ f₂ f₁ ε r.1 r.2) (ProdIoc n T) ∧
    (∫ q : TwoPhase n, ∫ s in Set.Ioc (0 : ℝ) T, regInterSnd I₂ f₂ f₁ ε q s) = 0 := by
  obtain ⟨G₂, hG₂, hG₂_en, hG₂_bound⟩ := hsol₂.2.2.2.2.1 T hT.le
  obtain ⟨H₁, hH₁_int, hH₁_bound⟩ := integrable_twoPhase_charMajorant hsol₁ hT.le
  have hG₂_me := integrable_mul_one_add_norm_sq hG₂ hG₂_en
  have h_dom := integrable_twoPhase_prod hG₂_me hH₁_int
  have h_pt : ∀ q s, s ∈ Set.Ioc (0 : ℝ) T →
      ‖regInterSnd I₂ f₂ f₁ ε q s‖ ≤ (G₂ q.2 * (1 + ‖q.2.2‖ ^ 2)) * (H₁ q.1 * (1 + ‖q.1.2‖ ^ 2)) :=
    fun q s hs ↦ by
      obtain ⟨hf_nn, hf_le⟩ := hH₁_bound q.1 s (Set.Ioc_subset_Icc_self hs)
      have hG_b := hG₂_bound q.2 s (Set.Ioc_subset_Icc_self hs)
      dsimp only [regInterSnd]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf_nn]
      exact (mul_le_mul (mul_le_mul hG_b hf_le hf_nn ((abs_nonneg _).trans hG_b))
        (abs_regRadialInner_le_one_add_sq_mul hε _ q.2.2 q.1.2) (abs_nonneg _)
        (mul_nonneg ((abs_nonneg _).trans hG_b) (hf_nn.trans hf_le))).trans_eq (by ring)
  have h_joint : Integrable (fun r : TwoPhase n × ℝ ↦ regInterSnd I₂ f₂ f₁ ε r.1 r.2)
      (ProdIoc n T) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (h_dom.mul_prod (integrable_const (1 : ℝ))).mono'
      (((hsol₂.2.2.2.1.comp (measurable_fst.snd.prodMk measurable_snd)).aestronglyMeasurable.mul
        (aestronglyMeasurable_lift_twoPhase Measure.quasiMeasurePreserving_fst
          (aestronglyMeasurable_charShift_prod hsol₁ hT.le))).mul
        (measurable_regRadialInner_of_measurable ε
          (by fun_prop) (by fun_prop)).aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun r hr ↦ by rw [mul_one]; exact h_pt r.1 r.2 hr)
  refine ⟨h_joint, ?_⟩
  rw [integral_integral_swap (f := fun (q : TwoPhase n) (s : ℝ) ↦ regInterSnd I₂ f₂ f₁ ε q s)
    h_joint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have h_shift_eq : (fun q : TwoPhase n ↦ regInterSnd I₂ f₂ f₁ ε q s) = fun q : TwoPhase n ↦
      I₂ f₂ (q.2.1 + s • q.2.2) q.2.2 s * f₁ (q.1.1 + s • q.1.2) q.1.2 s *
        regRadialInner ε ((q.2.1 + s • q.2.2) - (q.1.1 + s • q.1.2)) (q.2.2 - q.1.2) :=
    funext fun q ↦ by dsimp only [regInterSnd]; rw [show (q.2.1 - q.1.1) + s • (q.2.2 - q.1.2) =
      (q.2.1 + s • q.2.2) - (q.1.1 + s • q.1.2) by module]
  rw [h_shift_eq, integral_comp_twoCharShift s (fun q : TwoPhase n ↦
    I₂ f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s * regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2))]
  have h_sl : Integrable (fun q : TwoPhase n ↦ I₂ f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s *
      regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2)) volume := by
    refine (integrable_comp_twoCharShift_iff s).mp ?_; rw [← h_shift_eq]
    have h_f0 : AEStronglyMeasurable (fun q : TwoPhase n ↦ f₁ (q.1.1 + s • q.1.2) q.1.2 s)
        volume := (((measurePreserving_charShift s).integrable_comp_emb
      (charShiftHomeomorph s).measurableEmbedding).mpr (hsol₁.integrable_timeSlice
      hs.1.le)).aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h_dom.mono' (((hsol₂.2.2.2.1.comp (measurable_snd.prodMk
      measurable_const)).aestronglyMeasurable.mul h_f0).mul (measurable_regRadialInner_of_measurable
        ε (by fun_prop) (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q ↦ h_pt q s hs)
  rw [Measure.volume_eq_prod, integral_prod _ h_sl]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p₀ ↦ ?_)
  have h_p₁_int : Integrable (fun p₁ : Phase n ↦ I₂ f₂ p₁.1 p₁.2 s * f₁ p₀.1 p₀.2 s *
      regRadialInner ε (p₁.1 - p₀.1) (p₁.2 - p₀.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine ((measurePreserving_charShift s).integrable_comp_emb
      (charShiftHomeomorph s).measurableEmbedding).mp ?_
    refine (hG₂_me.const_mul (f₁ p₀.1 p₀.2 s * (1 + ‖p₀.2‖ ^ 2))).mono'
      (((hsol₂.2.2.2.1.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul
        aestronglyMeasurable_const).mul (measurable_regRadialInner_of_measurable ε
          (by fun_prop) (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p₁ ↦ by
        have hf₀_nn := hsol₁.1 p₀.1 p₀.2 s hs.1.le
        have hG_b := hG₂_bound p₁ s (Set.Ioc_subset_Icc_self hs)
        change ‖I₂ f₂ (p₁.1 + s • p₁.2) p₁.2 s * f₁ p₀.1 p₀.2 s *
          regRadialInner ε ((p₁.1 + s • p₁.2) - p₀.1) (p₁.2 - p₀.2)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf₀_nn]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hG_b hf₀_nn)
          (abs_regRadialInner_le_one_add_sq_mul hε _ p₁.2 p₀.2) (abs_nonneg _)
          (mul_nonneg ((abs_nonneg _).trans hG_b) hf₀_nn)).trans_eq (by ring))
  change (∫ y : Phase n, I₂ f₂ y.1 y.2 s * f₁ p₀.1 p₀.2 s *
    regRadialInner ε (y.1 - p₀.1) (y.2 - p₀.2) ∂(volume.prod volume)) = 0
  rw [integral_prod _ h_p₁_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp_rw [show (fun ξ : RVec n ↦
      I₂ f₂ x ξ s * f₁ p₀.1 p₀.2 s * regRadialInner ε (x - p₀.1) (ξ - p₀.2)) = fun ξ ↦
      (f₁ p₀.1 p₀.2 s * (√(‖x - p₀.1‖ ^ 2 + ε ^ 2))⁻¹) *
        (I₂ f₂ x ξ s * inner ℝ (x - p₀.1) ξ - inner ℝ (x - p₀.1) p₀.2 * I₂ f₂ x ξ s) by
    ext ξ; dsimp only [regRadialInner]; rw [inner_sub_right]; ring]
  rw [integral_const_mul, integral_sub (hsol₂.2.1.integrable_inner x (x - p₀.1) hs.1.le)
      ((hsol₂.2.1.integrable_mass x hs.1.le).const_mul _),
    integral_const_mul, hsol₂.2.1.integral_inner_eq_zero x (x - p₀.1) hs.1.le,
    hsol₂.2.1.integral_mass_eq_zero x hs.1.le]; simp

private lemma regInterFst_integral_eq_zero {n : ℕ} {I₁ I₂ : KOp n} {f₁ f₂ : RVec n → RVec n → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    Integrable (fun r : TwoPhase n × ℝ ↦ regInterFst f₂ I₁ f₁ ε r.1 r.2) (ProdIoc n T) ∧
    (∫ q : TwoPhase n, ∫ s in Set.Ioc (0 : ℝ) T, regInterFst f₂ I₁ f₁ ε q s) = 0 := by
  obtain ⟨h_snd, h_zero⟩ := regInterSnd_integral_eq_zero hsol₂ hsol₁ hε hT
  have h_swap_pt : ∀ (q : TwoPhase n) (s : ℝ),
      regInterFst f₂ I₁ f₁ ε q s = regInterSnd I₁ f₁ f₂ ε (q.2, q.1) s := fun ⟨p₀, p₁⟩ s ↦ by
    dsimp only [regInterFst, regInterSnd, regRadialInner]
    rw [show (p₀.1 - p₁.1) + s • (p₀.2 - p₁.2) = -((p₁.1 - p₀.1) + s • (p₁.2 - p₀.2)) by module,
      show p₀.2 - p₁.2 = -(p₁.2 - p₀.2) by module,
      norm_neg, inner_neg_left, inner_neg_right, neg_neg]; ring
  let swapHomeo : TwoPhase n × ℝ ≃ₜ TwoPhase n × ℝ :=
    (Homeomorph.prodComm (Phase n) (Phase n)).prodCongr (Homeomorph.refl ℝ)
  have h_mp : MeasurePreserving swapHomeo (ProdIoc n T) (ProdIoc n T) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure (Phase n)))
      (ν := (volume : Measure (Phase n)))).prod (MeasurePreserving.id _)
  refine ⟨(h_mp.integrable_comp_emb swapHomeo.measurableEmbedding).mpr h_snd |>.congr
    (Filter.Eventually.of_forall fun r ↦ (h_swap_pt r.1 r.2).symm), ?_⟩
  simp_rw [h_swap_pt]; rw [Measure.volume_eq_prod]
  exact ((Measure.measurePreserving_swap (μ := (volume : Measure (Phase n)))
    (ν := (volume : Measure (Phase n)))).integral_comp
    (Homeomorph.prodComm (Phase n) (Phase n)).measurableEmbedding
    (fun q : TwoPhase n ↦ ∫ s in Set.Ioc (0 : ℝ) T, regInterSnd I₁ f₁ f₂ ε q s)).trans h_zero

private lemma sqrt_eight_cube_mul_le {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) :
    √(8 * M ^ 3 * E) ≤ (M + E) ^ 2 := by
  have h_id : (M + E) ^ 4 - 8 * M ^ 3 * E = (M - E) ^ 4 + 8 * M * E ^ 3 := by ring
  have h_sq : 8 * M ^ 3 * E ≤ ((M + E) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ((M - E) ^ 2), mul_nonneg hM (pow_nonneg hE 3)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h_sq⟩

private lemma sqrt_eight_cube_mul_lt {M E : ℝ} (hM : 0 < M) (hE : 0 ≤ E) :
    √(8 * M ^ 3 * E) < (M + E) ^ 2 := by
  rcases eq_or_lt_of_le hE with rfl | hE_pos
  · simp [pow_pos hM 2]
  · have h_id : (M + E) ^ 4 - 8 * M ^ 3 * E = (M - E) ^ 4 + 8 * M * E ^ 3 := by ring
    have h_lt : 8 * M ^ 3 * E < ((M + E) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((M - E) ^ 2), mul_pos hM (pow_pos hE_pos 3)]
    exact Real.sqrt_lt' (by positivity) |>.mpr h_lt

private lemma twoPhase_relEnergy_le {n : ℕ} {I₁ I₂ : KOp n} {f₁ f₂ : RVec n → RVec n → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    (hM : totalMass f₁ 0 = totalMass f₂ 0) (hE : totalEnergy f₁ 0 = totalEnergy f₂ 0)
    (hV : ∀ i, totalMomentum f₁ 0 i = totalMomentum f₂ 0 i) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun q : TwoPhase n ↦ f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s * ‖q.2.2 - q.1.2‖ ^ 2)
      volume ∧
    (∫ q : TwoPhase n, f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s * ‖q.2.2 - q.1.2‖ ^ 2) ≤
      2 * totalMass f₂ 0 * totalEnergy f₂ 0 := by
  have h1 := integrable_twoPhase_prod (hsol₂.integrable_timeSlice_energy hs)
    (hsol₁.integrable_timeSlice hs)
  have h2 := integrable_twoPhase_prod (hsol₂.integrable_timeSlice hs)
    (hsol₁.integrable_timeSlice_energy hs)
  have h_sum : ∀ u : Finset (Fin n),
      Integrable (fun q : TwoPhase n ↦
        ∑ i ∈ u, (f₂ q.2.1 q.2.2 s * q.2.2 i) * (f₁ q.1.1 q.1.2 s * q.1.2 i)) volume ∧
      (∫ q : TwoPhase n,
        ∑ i ∈ u, (f₂ q.2.1 q.2.2 s * q.2.2 i) * (f₁ q.1.1 q.1.2 s * q.1.2 i)) =
        ∑ i ∈ u, totalMomentum f₂ 0 i ^ 2 := by
    intro u; induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hi_int := integrable_twoPhase_prod (hsol₂.integrable_timeSlice_momentum hs i)
        (hsol₁.integrable_timeSlice_momentum hs i)
      refine ⟨hi_int.add ih.1, ?_⟩
      rw [integral_add hi_int ih.1, ih.2,
        integral_twoPhase_prod (fun p : Phase n ↦ f₂ p.1 p.2 s * p.2 i)
          (fun p ↦ f₁ p.1 p.2 s * p.2 i),
        ← totalMomentum_def, ← totalMomentum_def, hsol₂.totalMomentum_eq hs i,
        hsol₁.totalMomentum_eq hs i, hV i, sq]
  let e₁ : TwoPhase n → ℝ := fun q ↦ (f₂ q.2.1 q.2.2 s * ‖q.2.2‖ ^ 2) * f₁ q.1.1 q.1.2 s
  let e₂ : TwoPhase n → ℝ := fun q ↦ f₂ q.2.1 q.2.2 s * (f₁ q.1.1 q.1.2 s * ‖q.1.2‖ ^ 2)
  let e₃ : TwoPhase n → ℝ :=
    fun q ↦ 2 * ∑ i : Fin n, (f₂ q.2.1 q.2.2 s * q.2.2 i) * (f₁ q.1.1 q.1.2 s * q.1.2 i)
  have h_eq : (fun q : TwoPhase n ↦ f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s * ‖q.2.2 - q.1.2‖ ^ 2) =
      fun q ↦ (e₁ q + e₂ q) - e₃ q := funext fun q ↦ by
    rw [norm_sub_sq_real, PiLp.inner_apply, Finset.mul_sum]
    simp only [e₁, e₂, e₃, RCLike.inner_apply, conj_trivial]; simp_rw [mul_comm (q.1.2.ofLp _)]
    have h_m : ∑ i : Fin n, f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s *
        (2 * (q.2.2.ofLp i * q.1.2.ofLp i)) =
        2 * ∑ i : Fin n, (f₂ q.2.1 q.2.2 s * q.2.2.ofLp i) * (f₁ q.1.1 q.1.2 s * q.1.2.ofLp i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mul_add, mul_sub, Finset.mul_sum, h_m]; ring
  have h12 : Integrable (fun q ↦ e₁ q + e₂ q) volume := h1.add h2
  refine ⟨h_eq ▸ h12.sub ((h_sum Finset.univ).1.const_mul 2), ?_⟩
  rw [h_eq, integral_sub h12 ((h_sum Finset.univ).1.const_mul 2), integral_add h1 h2]
  dsimp only [e₁, e₂, e₃]
  rw [integral_const_mul, (h_sum Finset.univ).2,
    integral_twoPhase_prod (fun p : Phase n ↦ f₂ p.1 p.2 s * ‖p.2‖ ^ 2) (fun p ↦ f₁ p.1 p.2 s),
    integral_twoPhase_prod (fun p : Phase n ↦ f₂ p.1 p.2 s) (fun p ↦ f₁ p.1 p.2 s * ‖p.2‖ ^ 2),
    ← totalMass_def, ← totalMass_def, ← totalEnergy_def, ← totalEnergy_def,
    hsol₂.totalEnergy_eq hs, hsol₁.totalMass_eq hs, hsol₂.totalMass_eq hs, hsol₁.totalEnergy_eq hs,
    hM, hE]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (totalMomentum f₂ 0 i)]

private lemma regFluxTerm_slice_bound {n : ℕ} {I₁ I₂ : KOp n} {f₁ f₂ : RVec n → RVec n → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    (hM : totalMass f₁ 0 = totalMass f₂ 0) (hE : totalEnergy f₁ 0 = totalEnergy f₂ 0)
    (hV : ∀ i, totalMomentum f₁ 0 i = totalMomentum f₂ 0 i)
    {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun q : TwoPhase n ↦ regFluxTerm f₂ f₁ ε q s) volume ∧
      2 * |∫ q : TwoPhase n, regFluxTerm f₂ f₁ ε q s| ≤
        √(8 * totalMass f₂ 0 ^ 3 * totalEnergy f₂ 0) := by
  have h_dom := integrable_twoPhase_prod (integrable_mass_plus_energy_slice hsol₂ hs)
    (integrable_mass_plus_energy_slice hsol₁ hs)
  have h_unshifted : Integrable (fun q : TwoPhase n ↦ f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s *
      regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2)) volume :=
    h_dom.mono' ((integrable_twoPhase_prod (hsol₂.integrable_timeSlice hs)
      (hsol₁.integrable_timeSlice hs)).aestronglyMeasurable.mul
      (measurable_regRadialInner_of_measurable ε (by fun_prop) (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q ↦ by
        have hf_nn := mul_nonneg (hsol₂.1 q.2.1 q.2.2 s hs) (hsol₁.1 q.1.1 q.1.2 s hs)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
        exact (mul_le_mul_of_nonneg_left
          (abs_regRadialInner_le_one_add_sq_mul hε _ q.2.2 q.1.2) hf_nn).trans_eq (by ring))
  have h_eq : (fun q : TwoPhase n ↦ regFluxTerm f₂ f₁ ε q s) = fun q : TwoPhase n ↦
      f₂ (q.2.1 + s • q.2.2) q.2.2 s * f₁ (q.1.1 + s • q.1.2) q.1.2 s *
        regRadialInner ε ((q.2.1 + s • q.2.2) - (q.1.1 + s • q.1.2)) (q.2.2 - q.1.2) :=
    funext fun q ↦ by dsimp only [regFluxTerm]; rw [show (q.2.1 - q.1.1) + s • (q.2.2 - q.1.2) =
      (q.2.1 + s • q.2.2) - (q.1.1 + s • q.1.2) by module]
  refine ⟨by rw [h_eq]; exact (integrable_comp_twoCharShift_iff s).mpr h_unshifted, ?_⟩
  rw [h_eq, integral_comp_twoCharShift s (fun q : TwoPhase n ↦
    f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s * regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2))]
  obtain ⟨h_rel_int, h_rel_le⟩ := twoPhase_relEnergy_le hsol₁ hsol₂ hM hE hV hs
  have h_mass_int := integrable_twoPhase_prod (hsol₂.integrable_timeSlice hs)
    (hsol₁.integrable_timeSlice hs)
  have h_quad : ∀ a : ℝ, 0 ≤ a →
      2 * a * |∫ q : TwoPhase n, f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s *
        regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2)| ≤
        a ^ 2 * totalMass f₂ 0 ^ 2 + 2 * totalMass f₂ 0 * totalEnergy f₂ 0 := fun a ha ↦ by
    have h_abs : 2 * a * |∫ q : TwoPhase n, f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s *
        regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2)| ≤
        ∫ q : TwoPhase n, 2 * a * ‖f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s *
          regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2)‖ := by
      rw [integral_const_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    refine h_abs.trans ((integral_mono (h_unshifted.norm.const_mul _)
      ((h_mass_int.const_mul (a ^ 2)).add h_rel_int) fun q ↦ ?_).trans ?_)
    · have hf_nn := mul_nonneg (hsol₂.1 q.2.1 q.2.2 s hs) (hsol₁.1 q.1.1 q.1.2 s hs)
      rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      have h_am : 2 * a * |regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2)| ≤
          a ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 := by
        nlinarith [abs_regRadialInner_le hε (q.2.1 - q.1.1) (q.2.2 - q.1.2),
          sq_nonneg (a - ‖q.2.2 - q.1.2‖)]
      nlinarith
    · dsimp only [Pi.add_apply]
      rw [integral_add (h_mass_int.const_mul _) h_rel_int, integral_const_mul,
        integral_twoPhase_prod (fun p : Phase n ↦ f₂ p.1 p.2 s) (fun p ↦ f₁ p.1 p.2 s),
        ← totalMass_def, ← totalMass_def, hsol₂.totalMass_eq hs, hsol₁.totalMass_eq hs, hM, ← sq]
      linarith
  set J := |∫ q : TwoPhase n, f₂ q.2.1 q.2.2 s * f₁ q.1.1 q.1.2 s *
    regRadialInner ε (q.2.1 - q.1.1) (q.2.2 - q.1.2)|
  rcases eq_or_lt_of_le (hsol₂.nonneg_totalMass le_rfl) with hM0 | hM_pos
  · have hq := h_quad 1 zero_le_one; rw [← hM0] at hq
    rw [← hM0]; norm_num; nlinarith [abs_nonneg J]
  · rcases eq_or_lt_of_le (hsol₂.nonneg_totalEnergy le_rfl) with hE0 | hE_pos
    · by_contra hne
      have hJ_pos : 0 < J := lt_of_le_of_ne (abs_nonneg _) (Ne.symm fun h ↦ hne (by simp [h]))
      set a := J / (totalMass f₂ 0 ^ 2 + 1)
      have ha_pos : 0 < a := div_pos hJ_pos (by positivity)
      have hq := h_quad a ha_pos.le; rw [← hE0, mul_zero, add_zero] at hq
      have h_eq : a * (totalMass f₂ 0 ^ 2 + 1) = J := div_mul_cancel₀ _ (by positivity)
      nlinarith
    · set a := √(2 * totalEnergy f₂ 0 / totalMass f₂ 0)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have ha_sq : a ^ 2 = 2 * totalEnergy f₂ 0 / totalMass f₂ 0 := Real.sq_sqrt (by positivity)
      have hq := h_quad a ha_pos.le
      rw [show a ^ 2 * totalMass f₂ 0 ^ 2 + 2 * totalMass f₂ 0 * totalEnergy f₂ 0 =
        4 * totalMass f₂ 0 * totalEnergy f₂ 0 by rw [ha_sq]; field_simp [hM_pos.ne']; ring] at hq
      have h_4j : (2 * J) ^ 2 * a ^ 2 ≤ (4 * totalMass f₂ 0 * totalEnergy f₂ 0) ^ 2 := by
        nlinarith [pow_le_pow_left₀ (by positivity) hq 2,
          show (2 * a * J) ^ 2 = (2 * J) ^ 2 * a ^ 2 by ring]
      have h_mul : a ^ 2 * (2 * J) ^ 2 ≤ a ^ 2 * (8 * totalMass f₂ 0 ^ 3 * totalEnergy f₂ 0) := by
        have : a ^ 2 * (8 * totalMass f₂ 0 ^ 3 * totalEnergy f₂ 0) =
            (4 * totalMass f₂ 0 * totalEnergy f₂ 0) ^ 2 := by
          rw [ha_sq]; field_simp [hM_pos.ne']; ring
        linarith
      exact Real.le_sqrt_of_sq_le (le_of_mul_le_mul_left h_mul (sq_pos_of_pos ha_pos))

private def unshiftProdHomeomorph {n : ℕ} : TwoPhase n × ℝ ≃ₜ TwoPhase n × ℝ where
  toFun r := (((r.1.1.1 + (-r.2) • r.1.1.2, r.1.1.2), (r.1.2.1 + (-r.2) • r.1.2.2, r.1.2.2)), r.2)
  invFun r := (((r.1.1.1 + r.2 • r.1.1.2, r.1.1.2), (r.1.2.1 + r.2 • r.1.2.2, r.1.2.2)), r.2)
  left_inv r := by ext <;> simp [add_assoc]
  right_inv r := by ext <;> simp [add_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_unshiftProd {n : ℕ} (T : ℝ) :
    MeasurePreserving (unshiftProdHomeomorph (n := n) : TwoPhase n × ℝ → TwoPhase n × ℝ)
      (ProdIoc n T) (ProdIoc n T) :=
  measurePreserving_fiberProd (fun t : ℝ ↦ (twoCharShiftHomeomorph (-t) : TwoPhase n → TwoPhase n))
    unshiftProdHomeomorph.continuous.measurable (fun t ↦ measurePreserving_twoCharShift (-t))

private lemma aestronglyMeasurable_char_Ioc {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (p : Phase n) (T : ℝ) :
    AEStronglyMeasurable (fun s ↦ f (p.1 + s • p.2) p.2 s)
      (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
  (ContinuousOn.aestronglyMeasurable (fun s (hs : s ∈ Set.Icc 0 T) ↦
    (hsol.2.2.1 p.1 p.2 s hs.1).continuousAt.continuousWithinAt)
    measurableSet_Icc).mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

private lemma intervalIntegrable_mul₃_of_bound {a b c : ℝ → ℝ} {T A B C : ℝ} (hT : 0 ≤ T)
    (ha_m : AEStronglyMeasurable a (volume.restrict (Set.Ioc 0 T)))
    (hb_m : AEStronglyMeasurable b (volume.restrict (Set.Ioc 0 T)))
    (hc_m : AEStronglyMeasurable c (volume.restrict (Set.Ioc 0 T)))
    (ha : ∀ s ∈ Set.Ioc 0 T, |a s| ≤ A) (hb : ∀ s ∈ Set.Ioc 0 T, |b s| ≤ B)
    (hc : ∀ s ∈ Set.Ioc 0 T, |c s| ≤ C) :
    IntervalIntegrable (fun s ↦ a s * b s * c s) volume 0 T :=
  intervalIntegrable_of_bound_const hT ((ha_m.mul hb_m).mul hc_m) fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (ha s hs) (hb s hs) (abs_nonneg _)
      ((abs_nonneg _).trans (ha s hs))) (hc s hs) (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans (ha s hs)) ((abs_nonneg _).trans (hb s hs)))

private lemma regBulkTerm_ftc {n : ℕ} {I₁ I₂ : KOp n} {f₁ f₂ : RVec n → RVec n → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {G₁ G₂ H₁ H₂ : Phase n → ℝ}
    (hG₁ : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) T, |I₁ f₁ (p.1 + s • p.2) p.2 s| ≤ G₁ p)
    (hG₂ : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) T, |I₂ f₂ (p.1 + s • p.2) p.2 s| ≤ G₂ p)
    (hH₁ : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) T,
      0 ≤ f₁ (p.1 + s • p.2) p.2 s ∧ f₁ (p.1 + s • p.2) p.2 s ≤ H₁ p)
    (hH₂ : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) T,
      0 ≤ f₂ (p.1 + s • p.2) p.2 s ∧ f₂ (p.1 + s • p.2) p.2 s ≤ H₂ p) (q : TwoPhase n) :
    (∫ s in Set.Ioc (0 : ℝ) T, regBulkTerm f₂ f₁ ε q s) =
      (regFluxTerm f₂ f₁ ε q T - regFluxTerm f₂ f₁ ε q 0) -
        (∫ s in Set.Ioc (0 : ℝ) T, regInterSnd I₂ f₂ f₁ ε q s) -
        (∫ s in Set.Ioc (0 : ℝ) T, regInterFst f₂ I₁ f₁ ε q s) := by
  have h_m₁ := aestronglyMeasurable_char_Ioc hsol₁ q.1 T
  have h_m₂ := aestronglyMeasurable_char_Ioc hsol₂ q.2 T
  have h_u : Measurable fun s : ℝ ↦ (q.2.1 - q.1.1) + s • (q.2.2 - q.1.2) := by fun_prop
  have h_ri_m : AEStronglyMeasurable (fun s : ℝ ↦
      regRadialInner ε ((q.2.1 - q.1.1) + s • (q.2.2 - q.1.2)) (q.2.2 - q.1.2))
      (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    (measurable_regRadialInner_of_measurable ε h_u measurable_const).aestronglyMeasurable
  have h_nn₁ : ∀ s ∈ Set.Ioc 0 T, |f₁ (q.1.1 + s • q.1.2) q.1.2 s| ≤ H₁ q.1 := fun s hs ↦ by
    obtain ⟨nn, _⟩ := hH₁ q.1 s (Set.Ioc_subset_Icc_self hs); rwa [abs_of_nonneg nn]
  have h_nn₂ : ∀ s ∈ Set.Ioc 0 T, |f₂ (q.2.1 + s • q.2.2) q.2.2 s| ≤ H₂ q.2 := fun s hs ↦ by
    obtain ⟨nn, _⟩ := hH₂ q.2 s (Set.Ioc_subset_Icc_self hs); rwa [abs_of_nonneg nn]
  have h_ii_snd := intervalIntegrable_mul₃_of_bound hT.le
    (hsol₂.2.2.2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable h_m₁ h_ri_m
    (fun s hs ↦ hG₂ q.2 s (Set.Ioc_subset_Icc_self hs)) h_nn₁
    (fun _ _ ↦ abs_regRadialInner_le hε _ _)
  have h_ii_fst := intervalIntegrable_mul₃_of_bound hT.le h_m₂
    (hsol₁.2.2.2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable h_ri_m
    h_nn₂ (fun s hs ↦ hG₁ q.1 s (Set.Ioc_subset_Icc_self hs))
    (fun _ _ ↦ abs_regRadialInner_le hε _ _)
  have h_ii_bulk := intervalIntegrable_mul₃_of_bound hT.le h_m₂ h_m₁
    (measurable_regDerivWeight_of_measurable ε h_u
      (measurable_const (a := q.2.2 - q.1.2))).aestronglyMeasurable h_nn₂ h_nn₁
    (fun s _ ↦ by rw [abs_of_nonneg (regDerivWeight_nonneg ε _ _)]; exact regDerivWeight_le hε _ _)
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
    rw [Set.uIcc_of_le hT.le] at hs
    convert ((hsol₂.2.2.1 q.2.1 q.2.2 s hs.1).mul (hsol₁.2.2.1 q.1.1 q.1.2 s hs.1)).mul
      (hasDerivAt_regRadialInner hε (q.2.1 - q.1.1) (q.2.2 - q.1.2) s) using 1
    simp only [Function.comp_apply, id_eq, Pi.mul_apply]; ring)
    ((h_ii_snd.add h_ii_fst).add h_ii_bulk)
  rw [intervalIntegral.integral_add (h_ii_snd.add h_ii_fst) h_ii_bulk,
    intervalIntegral.integral_add h_ii_snd h_ii_fst, intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le] at h_ftc
  change (∫ s in Set.Ioc 0 T, regInterSnd I₂ f₂ f₁ ε q s) +
      (∫ s in Set.Ioc 0 T, regInterFst f₂ I₁ f₁ ε q s) +
      (∫ s in Set.Ioc 0 T, regBulkTerm f₂ f₁ ε q s) =
    regFluxTerm f₂ f₁ ε q T - regFluxTerm f₂ f₁ ε q 0 at h_ftc
  linarith

private noncomputable def twoPhaseRegDerivIntegrand {n : ℕ}
    (f₂ f₁ : RVec n → RVec n → ℝ → ℝ) (ε : ℝ) (r : TwoPhase n × ℝ) : ℝ :=
  f₂ r.1.2.1 r.1.2.2 r.2 * f₁ r.1.1.1 r.1.1.2 r.2 *
    regDerivWeight ε (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2)

private lemma regDerivBulk_integral_le {n : ℕ} {I₁ I₂ : KOp n} {f₁ f₂ : RVec n → RVec n → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    (hM : totalMass f₁ 0 = totalMass f₂ 0) (hE : totalEnergy f₁ 0 = totalEnergy f₂ 0)
    (hV : ∀ i, totalMomentum f₁ 0 i = totalMomentum f₂ 0 i) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    Integrable (twoPhaseRegDerivIntegrand f₂ f₁ ε) (ProdIoc n T) ∧
    (∫ r : TwoPhase n × ℝ, twoPhaseRegDerivIntegrand f₂ f₁ ε r ∂(ProdIoc n T)) ≤
      √(8 * totalMass f₂ 0 ^ 3 * totalEnergy f₂ 0) := by
  obtain ⟨G₁, _, _, hG₁⟩ := hsol₁.2.2.2.2.1 T hT.le
  obtain ⟨G₂, _, _, hG₂⟩ := hsol₂.2.2.2.2.1 T hT.le
  obtain ⟨hSnd_int, hSnd_zero⟩ := regInterSnd_integral_eq_zero hsol₁ hsol₂ hε hT
  obtain ⟨hFst_int, hFst_zero⟩ := regInterFst_integral_eq_zero hsol₁ hsol₂ hε hT
  obtain ⟨H₁, hH₁_int, hH₁⟩ := integrable_twoPhase_charMajorant hsol₁ hT.le
  obtain ⟨H₂, hH₂_int, hH₂⟩ := integrable_twoPhase_charMajorant hsol₂ hT.le
  have hΦT := regFluxTerm_slice_bound hsol₁ hsol₂ hM hE hV hε hT.le
  have hΦ0 := regFluxTerm_slice_bound hsol₁ hsol₂ hM hE hV hε le_rfl
  have hB_joint : Integrable (fun r : TwoPhase n × ℝ ↦ regBulkTerm f₂ f₁ ε r.1 r.2)
      (ProdIoc n T) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (((integrable_twoPhase_prod hH₂_int hH₁_int).const_mul (2 * ε⁻¹)).mul_prod
      (integrable_const (1 : ℝ))).mono'
      (((aestronglyMeasurable_lift_twoPhase Measure.quasiMeasurePreserving_snd
          (aestronglyMeasurable_charShift_prod hsol₂ hT.le)).mul
        (aestronglyMeasurable_lift_twoPhase Measure.quasiMeasurePreserving_fst
          (aestronglyMeasurable_charShift_prod hsol₁ hT.le))).mul
        (measurable_regDerivWeight_of_measurable ε
          (by fun_prop) (by fun_prop)).aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun r hr ↦ by
          obtain ⟨hf₂_nn, hf₂_le⟩ := hH₂ r.1.2 r.2 (Set.Ioc_subset_Icc_self hr)
          obtain ⟨hf₁_nn, hf₁_le⟩ := hH₁ r.1.1 r.2 (Set.Ioc_subset_Icc_self hr)
          let u := (r.1.2.1 - r.1.1.1) + r.2 • (r.1.2.2 - r.1.1.2); let w := r.1.2.2 - r.1.1.2
          change ‖f₂ _ _ _ * f₁ _ _ _ * regDerivWeight ε u w‖ ≤ _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf₂_nn, abs_of_nonneg hf₁_nn,
            abs_of_nonneg (regDerivWeight_nonneg ε u w), mul_one]
          have h_w : regDerivWeight ε u w ≤
              2 * ε⁻¹ * ((1 + ‖r.1.2.2‖ ^ 2) * (1 + ‖r.1.1.2‖ ^ 2)) :=
            (regDerivWeight_le hε u w).trans ((mul_le_mul_of_nonneg_left
              (norm_sub_sq_le_two_mul_one_add_sq r.1.2.2 r.1.1.2)
              (inv_nonneg.mpr hε.le)).trans_eq (by ring))
          exact (mul_le_mul (mul_le_mul hf₂_le hf₁_le hf₁_nn (hf₂_nn.trans hf₂_le)) h_w
            (regDerivWeight_nonneg ε u w)
            (mul_nonneg (hf₂_nn.trans hf₂_le) (hf₁_nn.trans hf₁_le))).trans_eq (by ring))
  have h_sh_le : (∫ r : TwoPhase n × ℝ, regBulkTerm f₂ f₁ ε r.1 r.2 ∂(ProdIoc n T)) ≤
      √(8 * totalMass f₂ 0 ^ 3 * totalEnergy f₂ 0) := by
    rw [integral_prod _ hB_joint]; simp_rw [regBulkTerm_ftc hsol₁ hsol₂ hε hT hG₁ hG₂ hH₁ hH₂]
    have hΦ_diff := hΦT.1.sub hΦ0.1
    have h_s1 := integral_sub (hΦ_diff.sub hSnd_int.integral_prod_left) hFst_int.integral_prod_left
    have h_s2 := integral_sub hΦ_diff hSnd_int.integral_prod_left
    have h_s3 := integral_sub hΦT.1 hΦ0.1
    simp only [Pi.sub_apply] at h_s1 h_s2
    linarith [h_s1, h_s2, h_s3, hSnd_zero, hFst_zero,
      le_abs_self (∫ q : TwoPhase n, regFluxTerm f₂ f₁ ε q T),
      neg_le_abs (∫ q : TwoPhase n, regFluxTerm f₂ f₁ ε q 0), hΦT.2, hΦ0.2]
  have hψ_mp := measurePreserving_unshiftProd (n := n) T
  have hψ_comp : ∀ r : TwoPhase n × ℝ,
      regBulkTerm f₂ f₁ ε (unshiftProdHomeomorph r).1 (unshiftProdHomeomorph r).2 =
        twoPhaseRegDerivIntegrand f₂ f₁ ε r := fun r ↦ by
    change regBulkTerm f₂ f₁ ε
      ((r.1.1.1 + (-r.2) • r.1.1.2, r.1.1.2), (r.1.2.1 + (-r.2) • r.1.2.2, r.1.2.2)) r.2 = _
    dsimp only [regBulkTerm, twoPhaseRegDerivIntegrand]
    rw [show (r.1.1.1 + (-r.2) • r.1.1.2) + r.2 • r.1.1.2 = r.1.1.1 by module,
      show (r.1.2.1 + (-r.2) • r.1.2.2) + r.2 • r.1.2.2 = r.1.2.1 by module,
      show (r.1.2.1 + (-r.2) • r.1.2.2 - (r.1.1.1 + (-r.2) • r.1.1.2)) +
        r.2 • (r.1.2.2 - r.1.1.2) = r.1.2.1 - r.1.1.1 by module]
  have hB_pull : Integrable (twoPhaseRegDerivIntegrand f₂ f₁ ε) (ProdIoc n T) :=
    ((hψ_mp.integrable_comp_emb unshiftProdHomeomorph.measurableEmbedding).mpr hB_joint).congr
      (Filter.Eventually.of_forall hψ_comp)
  refine ⟨hB_pull, le_trans (le_of_eq ?_) h_sh_le⟩
  rw [← hψ_mp.integral_comp unshiftProdHomeomorph.measurableEmbedding
    (fun r : TwoPhase n × ℝ ↦ regBulkTerm f₂ f₁ ε r.1 r.2)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ (hψ_comp r).symm)

private lemma ae_twoPhase_ne_diag {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ q : TwoPhase n ∂volume, q.2.1 ≠ q.1.1 := by
  have h_bot : (⊥ : Submodule ℝ (RVec n)) ≠ ⊤ := fun h_top ↦ by
    have h_rank : Module.finrank ℝ (⊥ : Submodule ℝ (RVec n)) = 0 := finrank_bot ℝ _
    rw [h_top, finrank_top, finrank_euclideanSpace_fin] at h_rank; omega
  have h_pt : ∀ x₀ : RVec n, volume ({x₀} : Set (RVec n)) = 0 := fun x₀ ↦ by
    rw [← show ((fun x : RVec n ↦ x + -x₀) ⁻¹' ({(0 : RVec n)} : Set _)) = {x₀} by
      ext x; simp [eq_comm], measure_preimage_add_right]
    simpa using Measure.addHaar_submodule volume (⊥ : Submodule ℝ (RVec n)) h_bot
  rw [ae_iff]; simp only [ne_eq, Decidable.not_not]
  rw [Measure.volume_eq_prod, Measure.prod_apply
    ((isClosed_eq continuous_snd.fst continuous_fst.fst).measurableSet)]
  refine (lintegral_congr_ae (Filter.Eventually.of_forall fun p₀ : Phase n ↦ ?_)).trans
    lintegral_zero
  rw [show Prod.mk p₀ ⁻¹' {q : TwoPhase n | q.2.1 = q.1.1} =
      ({p₀.1} : Set (RVec n)) ×ˢ (Set.univ : Set (RVec n)) by ext p₁; simp,
    Measure.volume_eq_prod, Measure.prod_prod, h_pt p₀.1, zero_mul]

private lemma tendsto_regDerivWeight_zero {n : ℕ} {u : RVec n} (hu : u ≠ 0) (w : RVec n) :
    Tendsto (fun k : ℕ ↦ regDerivWeight (((k : ℝ) + 1)⁻¹) u w) atTop (nhds (bulkWeight u w)) := by
  have h_eps : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_sq : Tendsto (fun k : ℕ ↦ ‖u‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2) atTop (nhds (‖u‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add (h_eps.pow 2)
  have h_sqrt : Tendsto (fun k : ℕ ↦ √(‖u‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2)) atTop (nhds ‖u‖) := by
    have h_s := (Real.continuous_sqrt.tendsto (‖u‖ ^ 2)).comp h_sq
    rwa [Real.sqrt_sq (norm_nonneg u)] at h_s
  have h_num : Tendsto (fun k : ℕ ↦
      ‖u‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2 +
        (((k : ℝ) + 1)⁻¹) ^ 2 * ‖w‖ ^ 2) atTop
      (nhds (‖u‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2)) := by
    simpa using tendsto_const_nhds.add ((h_eps.pow 2).mul_const (‖w‖ ^ 2))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h_div : Tendsto (fun k : ℕ ↦ regDerivWeight (((k : ℝ) + 1)⁻¹) u w) atTop
      (nhds (‖u‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2 / ‖u‖ ^ 3)) :=
    h_num.div (h_sqrt.pow 3) (pow_ne_zero 3 hu_pos.ne')
  convert h_div using 2; dsimp only [bulkWeight]; field_simp [hu_pos.ne']

private lemma restrict_univ_prod_twoPhase {n : ℕ} (s : Set ℝ) :
    (volume.restrict (Set.univ ×ˢ s) : Measure (TwoPhase n × ℝ)) =
      volume.prod (volume.restrict s) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma iUnion_Ioc_nat_add_one :
    (⋃ m : ℕ, Set.Ioc (0 : ℝ) ((m : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
  ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ let ⟨m, hm⟩ := exists_nat_gt t; ⟨m, ht, by linarith⟩⟩

private lemma aestronglyMeasurable_twoPhase_Ioi_of_Ioc {n : ℕ} {g : TwoPhase n × ℝ → ℝ}
    (hg : ∀ m : ℕ, AEStronglyMeasurable g (ProdIoc n ((m : ℝ) + 1))) :
    AEStronglyMeasurable g (ProdIoi n) := by
  dsimp only [ProdIoi]
  rw [← restrict_univ_prod_twoPhase, ← iUnion_Ioc_nat_add_one, Set.prod_iUnion,
    aestronglyMeasurable_iUnion_iff]
  intro m; rw [restrict_univ_prod_twoPhase]; exact hg m

private noncomputable def twoPhaseBulkIntegrand {n : ℕ}
    (f₂ f₁ : RVec n → RVec n → ℝ → ℝ) (r : TwoPhase n × ℝ) : ℝ :=
  f₂ r.1.2.1 r.1.2.2 r.2 * f₁ r.1.1.1 r.1.1.2 r.2 *
    bulkWeight (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2)

private lemma aestronglyMeasurable_twoPhase_bulk_Ioi {n : ℕ} {I₁ I₂ : KOp n}
    {f₁ f₂ : RVec n → RVec n → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂) :
    AEStronglyMeasurable (twoPhaseBulkIntegrand f₂ f₁) (ProdIoi n) :=
  aestronglyMeasurable_twoPhase_Ioi_of_Ioc fun _ ↦
    (aestronglyMeasurable_twoPhase_prod_eval_Ioc hsol₁ hsol₂ (by positivity)).mul
      (measurable_bulkWeight_of_measurable (by fun_prop) (by fun_prop)).aestronglyMeasurable

private lemma lintegral_ofReal_restrict_eq_iSup {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {s : ℕ → Set α}
    (hs_m : ∀ m, MeasurableSet (s m)) (hs_mono : Monotone s) (hs_sub : ∀ m, s m ⊆ S)
    (hs_eq : (⋃ m, s m) = S) {g : α → ℝ} (hg : AEMeasurable g (μ.restrict S)) :
    (∫⁻ x in S, ENNReal.ofReal (g x) ∂μ) = ⨆ m : ℕ, ∫⁻ x in s m, ENNReal.ofReal (g x) ∂μ := by
  have hS_m : MeasurableSet S := hs_eq ▸ MeasurableSet.iUnion hs_m
  have h_sup : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[μ.restrict S]
      fun x ↦ ⨆ m : ℕ, (s m).indicator (ENNReal.ofReal ∘ g) x :=
    (ae_restrict_mem hS_m).mono fun x hx ↦ by
      rw [← hs_eq, Set.mem_iUnion] at hx; obtain ⟨m, hm⟩ := hx
      have h_le : ENNReal.ofReal (g x) ≤ ⨆ k : ℕ, (s k).indicator (ENNReal.ofReal ∘ g) x := by
        simpa [hm] using le_iSup (fun k : ℕ ↦ (s k).indicator (ENNReal.ofReal ∘ g) x) m
      exact le_antisymm h_le (iSup_le fun k ↦ by by_cases hk : x ∈ s k <;> simp [hk])
  rw [lintegral_congr_ae h_sup, lintegral_iSup'
    (fun m ↦ (ENNReal.measurable_ofReal.comp_aemeasurable hg).indicator (hs_m m))
    (Filter.Eventually.of_forall fun x m k hmk ↦ by
      by_cases hm : x ∈ s m <;> simp [hm, fun h ↦ hs_mono hmk h])]
  refine iSup_congr fun m ↦ ?_
  rw [lintegral_indicator (hs_m m), Measure.restrict_restrict (hs_m m),
    Set.inter_eq_left.mpr (hs_sub m)]; rfl

/-- Two-solution space-time integrability and sharp `√(8 M³ E)` bound for the two-particle radial
angular dissipation integral on `ℝ^{4n} × (0, ∞)`. -/
lemma integrableOn_twoParticleRadialBulk_twoSol_Ioi {n : ℕ}
    {I₁ I₂ : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    (hM : totalMass f₁ 0 = totalMass f₂ 0) (hE : totalEnergy f₁ 0 = totalEnergy f₂ 0)
    (hV : ∀ i, totalMomentum f₁ 0 i = totalMomentum f₂ 0 i) :
    IntegrableOn (fun r : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) × ℝ ↦
      f₂ r.1.2.1 r.1.2.2 r.2 * f₁ r.1.1.1 r.1.1.2 r.2 *
        (‖r.1.2.1 - r.1.1.1‖⁻¹ * ‖r.1.2.2 - r.1.1.2‖ ^ 2 *
          Real.sin (InnerProductGeometry.angle (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2)) ^ 2))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) volume ∧
    (∫ r : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) × ℝ
        in Set.univ ×ˢ Set.Ioi (0 : ℝ),
      f₂ r.1.2.1 r.1.2.2 r.2 * f₁ r.1.1.1 r.1.1.2 r.2 *
        (‖r.1.2.1 - r.1.1.1‖⁻¹ * ‖r.1.2.2 - r.1.1.2‖ ^ 2 *
          Real.sin (InnerProductGeometry.angle (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2)) ^ 2)) ≤
      √(8 * totalMass f₂ 0 ^ 3 * totalEnergy f₂ 0) := by
  let g := twoPhaseBulkIntegrand f₂ f₁
  have h_meas : AEStronglyMeasurable g (volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := by
    rw [restrict_univ_prod_twoPhase]; exact aestronglyMeasurable_twoPhase_bulk_Ioi hsol₁ hsol₂
  have h_nn : ∀ᵐ r : TwoPhase n × ℝ ∂(volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))), 0 ≤ g r :=
    (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)).mono fun r hr ↦
      mul_nonneg (mul_nonneg (hsol₂.1 r.1.2.1 r.1.2.2 r.2 hr.2.le)
        (hsol₁.1 r.1.1.1 r.1.1.2 r.2 hr.2.le)) (bulkWeight_nonneg _ _)
  have h_lint : (∫⁻ r in Set.univ ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal (g r)) ≤
      ENNReal.ofReal (√(8 * totalMass f₂ 0 ^ 3 * totalEnergy f₂ 0)) := by
    by_cases hn : 1 ≤ n
    · rw [lintegral_ofReal_restrict_eq_iSup
        (s := fun m : ℕ ↦ (Set.univ : Set (TwoPhase n)) ×ˢ Set.Ioc (0 : ℝ) ((m : ℝ) + 1))
        (fun _ ↦ MeasurableSet.univ.prod measurableSet_Ioc)
        (fun m k hmk ↦ Set.prod_mono_right (Set.Ioc_subset_Ioc_right (by gcongr)))
        (fun _ ↦ Set.prod_mono_right Set.Ioc_subset_Ioi_self)
        (by rw [← Set.prod_iUnion, iUnion_Ioc_nat_add_one]) h_meas.aemeasurable]
      refine iSup_le fun m ↦ ?_
      rw [restrict_univ_prod_twoPhase]
      let T : ℝ := (m : ℝ) + 1; have hT : 0 < T := by positivity
      let B_k : ℕ → TwoPhase n × ℝ → ℝ := fun k ↦ twoPhaseRegDerivIntegrand f₂ f₁ (((k : ℝ) + 1)⁻¹)
      have h_ae_lim : ∀ᵐ r ∂(ProdIoc n T),
          Tendsto (fun k : ℕ ↦ ENNReal.ofReal (B_k k r)) atTop (nhds (ENNReal.ofReal (g r))) :=
        ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (TwoPhase n)))
          (ν := volume.restrict (Set.Ioc (0 : ℝ) T))).ae (ae_twoPhase_ne_diag hn)).mono
          fun r hr_ne ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul (tendsto_regDerivWeight_zero (sub_ne_zero.mpr hr_ne) _))
      rw [lintegral_congr_ae (h_ae_lim.mono fun r hr ↦ hr.liminf_eq.symm)]
      refine (lintegral_liminf_le' fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (regDerivBulk_integral_le hsol₁ hsol₂ hM hE hV (inv_pos.mpr (Nat.cast_add_one_pos k))
          hT).1.aemeasurable).trans
        (liminf_le_of_le ⟨⊥, Filter.Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_)
      obtain ⟨k, hk⟩ := hb.exists
      obtain ⟨hBk_int, hBk_le⟩ :=
        regDerivBulk_integral_le hsol₁ hsol₂ hM hE hV (inv_pos.mpr (Nat.cast_add_one_pos k)) hT
      refine hk.trans ?_
      change (∫⁻ r, ENNReal.ofReal (twoPhaseRegDerivIntegrand f₂ f₁ (((k : ℝ) + 1)⁻¹) r)
        ∂ProdIoc n T) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal hBk_int
        ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
          fun r hr ↦ mul_nonneg (mul_nonneg (hsol₂.1 r.1.2.1 r.1.2.2 r.2 hr.1.le)
            (hsol₁.1 r.1.1.1 r.1.1.2 r.2 hr.1.le)) (regDerivWeight_nonneg _ _ _))]
      exact ENNReal.ofReal_le_ofReal hBk_le
    · have h_zero : ∀ r : TwoPhase n × ℝ, g r = 0 := fun r ↦ by
        have hw : r.1.2.2 - r.1.1.2 = 0 := by ext i; exact Fin.elim0 ((by omega : n = 0) ▸ i)
        simp [g, twoPhaseBulkIntegrand, bulkWeight, hw]
      simp [h_zero]
  have h_int : IntegrableOn g (Set.univ ×ˢ Set.Ioi (0 : ℝ)) volume := ⟨h_meas, by
    rw [HasFiniteIntegral, lintegral_congr_ae (h_nn.mono fun r hr ↦ Real.eNorm_of_nonneg hr)]
    exact lt_of_le_of_lt h_lint ENNReal.ofReal_lt_top⟩
  refine ⟨h_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)]
  change ENNReal.ofReal (∫ r in Set.univ ×ˢ Set.Ioi (0 : ℝ), g r) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  exact h_lint

/-- Space-time integrability on `ℝ^{4n} × (0, ∞)` of the two-particle radial angular dissipation
integrand. -/
theorem IsMesoscopicSolution.integrableOn_twoParticleRadialBulk_Ioi {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) :
    IntegrableOn (fun r : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) × ℝ ↦
      f r.1.2.1 r.1.2.2 r.2 * f r.1.1.1 r.1.1.2 r.2 *
        (‖r.1.2.1 - r.1.1.1‖⁻¹ * ‖r.1.2.2 - r.1.1.2‖ ^ 2 *
          Real.sin (InnerProductGeometry.angle (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2)) ^ 2))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_twoParticleRadialBulk_twoSol_Ioi hsol hsol rfl rfl fun _ ↦ rfl).1

/-- Global a priori bound `≤ (M(0) + E(0))²` for the two-particle radial angular dissipation
integral on `ℝ^{4n} × (0, ∞)`. -/
theorem IsMesoscopicSolution.twoParticleRadialBulk_Ioi_le {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) :
    (∫ r : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) × ℝ
        in Set.univ ×ˢ Set.Ioi (0 : ℝ),
      f r.1.2.1 r.1.2.2 r.2 * f r.1.1.1 r.1.1.2 r.2 *
        (‖r.1.2.1 - r.1.1.1‖⁻¹ * ‖r.1.2.2 - r.1.1.2‖ ^ 2 *
          Real.sin (InnerProductGeometry.angle (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2)) ^ 2)) ≤
      (totalMass f 0 + totalEnergy f 0) ^ 2 :=
  (integrableOn_twoParticleRadialBulk_twoSol_Ioi hsol hsol rfl rfl fun _ ↦ rfl).2.trans
    (sqrt_eight_cube_mul_le (hsol.nonneg_totalMass le_rfl) (hsol.nonneg_totalEnergy le_rfl))

/-- Strict global a priori bound `< (M(0) + E(0))²` for the two-particle radial angular dissipation
integral on `ℝ^{4n} × (0, ∞)` when `0 < M(0)`. -/
theorem IsMesoscopicSolution.twoParticleRadialBulk_Ioi_lt {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hM : 0 < totalMass f 0) :
    (∫ r : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) × ℝ
        in Set.univ ×ˢ Set.Ioi (0 : ℝ),
      f r.1.2.1 r.1.2.2 r.2 * f r.1.1.1 r.1.1.2 r.2 *
        (‖r.1.2.1 - r.1.1.1‖⁻¹ * ‖r.1.2.2 - r.1.1.2‖ ^ 2 *
          Real.sin (InnerProductGeometry.angle (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2)) ^ 2)) <
      (totalMass f 0 + totalEnergy f 0) ^ 2 :=
  (integrableOn_twoParticleRadialBulk_twoSol_Ioi hsol hsol rfl rfl fun _ ↦ rfl).2.trans_lt
    (sqrt_eight_cube_mul_lt hM (hsol.nonneg_totalEnergy le_rfl))

/-- Finite-horizon regularized Morawetz ball bound used in low spatial dimension `n < 2`. -/
lemma IsMesoscopicSolution.interactionMorawetzBall_Ioc_le {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {R : ℝ} (hR : 0 < R) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ R⁻¹ *
        ∫ q in {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
            q.2.1 ∈ Metric.ball q.1.1 R},
          f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2)
      (Set.Ioc (0 : ℝ) ((m : ℝ) + 1)) volume ∧
    (∫ t in Set.Ioc (0 : ℝ) ((m : ℝ) + 1), R⁻¹ *
        ∫ q in {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
            q.2.1 ∈ Metric.ball q.1.1 R},
          f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2) ≤
      8 * (totalMass f 0 + totalEnergy f 0) ^ 2 := by
  let T : ℝ := (m : ℝ) + 1; have hT : 0 < T := by positivity
  obtain ⟨hD_int, hD_le⟩ := regDerivBulk_integral_le hsol hsol rfl rfl (fun _ ↦ rfl) hR hT
  let B_set : Set (TwoPhase n) := {q | q.2.1 ∈ Metric.ball q.1.1 R}
  have hB_meas : MeasurableSet B_set :=
    (isOpen_lt (continuous_snd.fst.dist continuous_fst.fst) continuous_const).measurableSet
  let B_ind : TwoPhase n × ℝ → ℝ := fun r ↦
    R⁻¹ * (B_set.indicator 1 r.1 *
      (f r.1.2.1 r.1.2.2 r.2 * f r.1.1.1 r.1.1.2 r.2 * ‖r.1.2.2 - r.1.1.2‖ ^ 2))
  have h_le : ∀ᵐ r ∂(ProdIoc n T), B_ind r ≤ 8 * twoPhaseRegDerivIntegrand f f R r :=
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono fun r hr ↦ by
      have hf_nn := mul_nonneg (hsol.1 r.1.2.1 r.1.2.2 r.2 hr.1.le)
        (hsol.1 r.1.1.1 r.1.1.2 r.2 hr.1.le)
      dsimp only [B_ind, twoPhaseRegDerivIntegrand]
      by_cases hq : r.1 ∈ B_set
      · rw [Set.indicator_of_mem hq, Pi.one_apply, one_mul]
        have h_b := mul_le_mul_of_nonneg_left (regDerivWeight_ball_le hR
          (by simpa [B_set, Metric.mem_ball, dist_eq_norm] using hq) (r.1.2.2 - r.1.1.2)) hf_nn
        linarith
      · rw [Set.indicator_of_notMem hq, zero_mul, mul_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg hf_nn (regDerivWeight_nonneg _ _ _))
  have h_meas : AEStronglyMeasurable B_ind (ProdIoc n T) :=
    aestronglyMeasurable_const.mul
      ((((measurable_const : Measurable (1 : TwoPhase n → ℝ)).indicator hB_meas).comp
        measurable_fst).aestronglyMeasurable.mul
        ((aestronglyMeasurable_twoPhase_prod_eval_Ioc hsol hsol hT.le).mul
          ((by fun_prop : Measurable fun r : TwoPhase n × ℝ ↦
            ‖r.1.2.2 - r.1.1.2‖ ^ 2).aestronglyMeasurable)))
  have h_int : Integrable B_ind (ProdIoc n T) := (hD_int.const_mul 8).mono' h_meas
    (((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).and
      h_le).mono fun r ⟨hr, _⟩ ↦ by
        have h_nn : 0 ≤ B_ind r := mul_nonneg (inv_nonneg.mpr hR.le)
          (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (mul_nonneg (mul_nonneg (hsol.1 r.1.2.1 r.1.2.2 r.2 hr.1.le)
              (hsol.1 r.1.1.1 r.1.1.2 r.2 hr.1.le)) (sq_nonneg _)))
        rwa [Real.norm_eq_abs, abs_of_nonneg h_nn])
  have h_sl : ∀ t, (∫ q : TwoPhase n, B_ind (q, t)) = R⁻¹ * ∫ q in B_set,
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2 := fun t ↦ by
    dsimp only [B_ind]; rw [integral_const_mul, ← integral_indicator hB_meas]
    refine congrArg (R⁻¹ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_))
    by_cases hq : q ∈ B_set <;> simp [hq]
  refine ⟨h_int.integral_prod_right.congr (Filter.Eventually.of_forall h_sl), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (h_sl t).symm,
    ← integral_prod_symm B_ind h_int]
  have h_m : (∫ r, B_ind r ∂ProdIoc n T) ≤
      8 * ∫ r, twoPhaseRegDerivIntegrand f f R r ∂ProdIoc n T :=
    (integral_mono_ae h_int (hD_int.const_mul 8) h_le).trans_eq (integral_const_mul _ _)
  exact h_m.trans (mul_le_mul_of_nonneg_left (hD_le.trans (sqrt_eight_cube_mul_le
    (hsol.nonneg_totalMass le_rfl) (hsol.nonneg_totalEnergy le_rfl))) (by norm_num))

end Papers.arxiv_2109_05004
