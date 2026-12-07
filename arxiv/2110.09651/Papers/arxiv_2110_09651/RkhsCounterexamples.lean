module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09651.RkhsConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Closed-Ball KKT Optimality and Section 4.3 / Appendix E Boundary Counterexamples

Formalizes the closed-ball KKT optimality theorem and two Section 4.3 / Appendix E errata
witnesses for Song Liu, *Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding
the Maximal AUC* (`arXiv:2110.09651v3`, `neurips_2022.tex`):

* **Closed-ball KKT optimality (`isMinOn_closedBall_kkt`)**: general Hilbert-space first-order
  variational inequality and sphere-normal Lagrange multiplier characterization on
  `Metric.closedBall`.
* **Theorem 1 radius-bound inversion (`thmBase_radius_bound_discrepancy`)**: Section 4.3
  (line 730) states `δ ≤ 4 / max(B₊, B₋)` in place of Appendix E (line 1284)
  `δ ≤ (4 * max(B₊, B₋))⁻¹`, separated at `δ = 1 / 2` on the `Bool` witness
  (`boolTwoMeasure`, `boolTwoFeature`, `boolTwoTarget`) at `lam = 1 / 200`.
* **Appendix E boundary-activity counterexample
  (`exists_appE_constrained_minimizer_boundary_whp`)**:
  on `(boolTwoMeasure, boolTwoMeasure, boolTwoFeature, boolTwoTarget)` (satisfying Assumptions 1–3
  with `β = 1`, `B = 1`), choosing `lam n = n ^ (-1 / 4)` and `δ n = n ^ (-1 / 4)` gives
  `‖ṽ - v*‖ = δ n` (constraint active on the boundary) with probability `≥ 1 - ε` for large `n`.

## Main declarations

- `isMinOn_closedBall_kkt`: first-order KKT optimality on a Hilbert-space closed ball.
- `inv_four_mul_lt_four_div`, `thmBase_radius_bound_discrepancy`: witness separating
  `4 / max B₊ B₋` from `(4 * max B₊ B₋)⁻¹`.
- `exists_appE_constrained_minimizer_boundary_whp`: counterexample to Appendix E line 1378
  claiming `ṽ` is strictly interior to `closedBall v* δ` with high probability.

## Source correspondence

`neurips_2022.tex`: Sec. 4.3 (`\label{thm:base}`, line 730),
App. E (`\label{sec:proof.them.1}`, lines 1284, 1378).

## Formalization notes

- Section 4.3 (`arXiv:2110.09651v3`, line 730): `4 / max(B₊, B₋)` instead of
  `(4 * max(B₊, B₋))⁻¹` (line 1284).
- Appendix E (`arXiv:2110.09651v3`, line 1378): `‖ũ‖ = o_p(1)` does not imply
  `‖ṽ - v*‖ < δ_{n_{\min}}` whp when `δ_{n_{\min}} ≥ K n_{\min}^{-\beta / 4}`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2110_09651

/-! ### General Hilbert-space closed-ball KKT theorem -/

section ClosedBallKkt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isMinOn_closedBall_varIneq {f : H → ℝ} {g c v₀ : H} {r : ℝ}
    (hf : HasGradientAt f g v₀) (hv₀ : v₀ ∈ Metric.closedBall c r)
    (hmin : IsMinOn f (Metric.closedBall c r) v₀) {w : H} (hw : w ∈ Metric.closedBall c r) :
    0 ≤ ⟪g, w - v₀⟫_ℝ := by
  let d : H := w - v₀
  have hpath : HasDerivAt (fun t : ℝ ↦ v₀ + t • d) d 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add v₀
  have hgrad0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H g) (v₀ + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt.mp hf
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (v₀ + t • d)) ⟪g, d⟫_ℝ 0 := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad0.comp_hasDerivAt 0 hpath
  have hslope_nn : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ slope (fun t : ℝ ↦ f (v₀ + t • d)) 0 t := by
    intro t ht
    have ht_mem : v₀ + t • d ∈ Metric.closedBall c r := by
      have heq : v₀ + t • d = (1 - t) • v₀ + t • w := by dsimp [d]; module
      rw [heq]
      exact (convex_closedBall c r) hv₀ hw (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    rw [slope_def_field, sub_zero]
    exact div_nonneg (by simpa using sub_nonneg.mpr (hmin ht_mem)) ht.1.le
  have htend : Tendsto (slope (fun t : ℝ ↦ f (v₀ + t • d)) 0) (𝓝[>] 0) (𝓝 ⟪g, d⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono _ (by simp))
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact hslope_nn t ⟨ht.1, ht.2.le⟩

private lemma sphere_tangent_inner_eq_zero {f : H → ℝ} {g c v₀ : H} {r : ℝ}
    (hr : 0 < r) (hf : HasGradientAt f g v₀) (hsph : ‖v₀ - c‖ = r)
    (hmin : IsMinOn f (Metric.closedBall c r) v₀) {w : H} (hw : ⟪w, v₀ - c⟫_ℝ = 0) :
    ⟪g, w⟫_ℝ = 0 := by
  let u : H := v₀ - c
  let p : ℝ → ℝ := fun t ↦ r ^ 2 + t ^ 2 * ‖w‖ ^ 2
  have hp_pos : ∀ t : ℝ, 0 < p t := fun t ↦ by dsimp [p]; positivity
  have hnorm_sq : ∀ t : ℝ, ‖u + t • w‖ ^ 2 = p t := fun t ↦ by
    have hwu : ⟪u, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, hwu,
      mul_zero, hsph]
    dsimp [p]; ring
  let α : ℝ → ℝ := fun t ↦ r / Real.sqrt (p t)
  have hα0 : α 0 = 1 := by
    dsimp [α, p]; rw [zero_pow two_ne_zero, zero_mul, add_zero, Real.sqrt_sq hr.le, div_self hr.ne']
  have hp_deriv0 : HasDerivAt p 0 0 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 :=
      ((hasDerivAt_id (0 : ℝ)).fun_pow 2).congr_deriv (by simp)
    simpa [p] using (hsq.mul_const (‖w‖ ^ 2)).const_add (r ^ 2)
  have hα_deriv0 : HasDerivAt α 0 0 := by
    have hrt : HasDerivAt (fun t ↦ Real.sqrt (p t)) (0 / (2 * Real.sqrt (p 0))) 0 :=
      hp_deriv0.sqrt (hp_pos 0).ne'
    have hinv := (hrt.inv (Real.sqrt_pos.mpr (hp_pos 0)).ne').const_mul r
    simpa [α, div_eq_mul_inv] using hinv
  let z : ℝ → H := fun t ↦ c + α t • (u + t • w)
  have hz0 : z 0 = v₀ := by
    simp only [z, hα0, one_smul, zero_smul, add_zero, u]; abel
  have hz_mem : ∀ t : ℝ, z t ∈ Metric.closedBall c r := fun t ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, show z t - c = α t • (u + t • w) by dsimp [z]; abel,
      norm_smul, Real.norm_of_nonneg (by dsimp [α]; positivity)]
    have hnorm_eq : ‖u + t • w‖ = Real.sqrt (p t) := by
      rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
    dsimp [α]; rw [hnorm_eq, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp_pos t)).ne']
  have hz_deriv0 : HasDerivAt z w 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
    have hsm := HasDerivAt.smul hα_deriv0 hlin
    rw [zero_smul, add_zero, hα0, one_smul] at hsm
    exact hsm.const_add c
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (z t)) ⟪g, w⟫_ℝ 0 := by
    have hgrad := hasGradientAt_iff_hasFDerivAt.mp hf
    rw [← hz0] at hgrad
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad.comp_hasDerivAt 0 hz_deriv0
  have hlocal : IsLocalMin (fun t : ℝ ↦ f (z t)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by change f (z 0) ≤ f (z t); rw [hz0]; exact hmin (hz_mem t)
  exact hlocal.hasDerivAt_eq_zero hcomp

/-- **Hilbert-space closed-ball KKT optimality**: if `v₀` minimizes `f` over `Metric.closedBall c r`
(`r > 0`) and `HasGradientAt f g v₀`, then `∀ w ∈ closedBall c r, 0 ≤ ⟪g, w - v₀⟫_ℝ`, and
whenever `g ≠ 0`, `‖v₀ - c‖ = r` and `∃ ν > 0, g = -(2 * ν) • (v₀ - c)`. -/
theorem isMinOn_closedBall_kkt {f : H → ℝ} {g c v₀ : H} {r : ℝ} (hr : 0 < r)
    (hf : HasGradientAt f g v₀) (hv₀ : v₀ ∈ Metric.closedBall c r)
    (hmin : IsMinOn f (Metric.closedBall c r) v₀) :
    (∀ w ∈ Metric.closedBall c r, 0 ≤ ⟪g, w - v₀⟫_ℝ) ∧
      (g ≠ 0 → ‖v₀ - c‖ = r ∧ ∃ ν : ℝ, 0 < ν ∧ g = -(2 * ν) • (v₀ - c)) := by
  refine ⟨fun w hw ↦ isMinOn_closedBall_varIneq hf hv₀ hmin hw, fun hg ↦ ?_⟩
  have hle : ‖v₀ - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv₀
  have hsph : ‖v₀ - c‖ = r := by
    by_contra hne
    have hlt : ‖v₀ - c‖ < r := lt_of_le_of_ne hle hne
    let ε : ℝ := (r - ‖v₀ - c‖) / (2 * ‖g‖)
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (mul_pos two_pos (norm_pos_iff.mpr hg))
    have hw : v₀ - ε • g ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, show v₀ - ε • g - c = (v₀ - c) - ε • g by abel]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hε.le,
        show ε * ‖g‖ = (r - ‖v₀ - c‖) / 2 by dsimp [ε]; field_simp [(norm_pos_iff.mpr hg).ne']]
      linarith
    have hkkt := isMinOn_closedBall_varIneq hf hv₀ hmin hw
    rw [show (v₀ - ε • g) - v₀ = (-ε) • g by module, inner_smul_right,
      real_inner_self_eq_norm_sq] at hkkt
    have hneg : (-ε) * ‖g‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε) (sq_pos_of_pos (norm_pos_iff.mpr hg))
    linarith
  refine ⟨hsph, ?_⟩
  let u : H := v₀ - c
  let w : H := g - (⟪g, u⟫_ℝ / r ^ 2) • u
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    dsimp [w]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hsph,
      div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne'), sub_self]
  have hgw : ⟪g, w⟫_ℝ = 0 := sphere_tangent_inner_eq_zero hr hf hsph hmin hwu
  have huw : ⟪u, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwu
  have hw_norm_sq : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪w, w⟫_ℝ = ⟪g - (⟪g, u⟫_ℝ / r ^ 2) • u, w⟫_ℝ := rfl
      _ = ⟪g, w⟫_ℝ - (⟪g, u⟫_ℝ / r ^ 2) * ⟪u, w⟫_ℝ := by
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      _ = 0 := by rw [hgw, huw, mul_zero, sub_zero]
  have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm_sq)
  have hg_eq : g = (⟪g, u⟫_ℝ / r ^ 2) • u := sub_eq_zero.mp hw0
  have hc_mem : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hc_ineq := isMinOn_closedBall_varIneq hf hv₀ hmin hc_mem
  have hgu_le : ⟪g, u⟫_ℝ ≤ 0 := by
    have hcu : c - v₀ = -u := by dsimp [u]; abel
    rw [hcu, inner_neg_right] at hc_ineq
    linarith
  have hgu_ne : ⟪g, u⟫_ℝ ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_smul] at hg_eq
    exact hg hg_eq
  have hgu_lt : ⟪g, u⟫_ℝ < 0 := lt_of_le_of_ne hgu_le hgu_ne
  refine ⟨-⟪g, u⟫_ℝ / (2 * r ^ 2), div_pos (neg_pos.mpr hgu_lt) (by positivity), ?_⟩
  nth_rw 1 [hg_eq]
  congr 1; field_simp [hr.ne']

end ClosedBallKkt

/-! ### Section 4.3 Erratum E3: Theorem 1 radius bound `4 / max B₊ B₋` vs `(4 * max B₊ B₋)⁻¹` -/

section RadiusBoundDiscrepancy

/-- Algebraic inversion gap: for any `M > 0`, `(4 * M)⁻¹ < 4 / M` (`4 / M = 16 * (4 * M)⁻¹`). -/
theorem inv_four_mul_lt_four_div {M : ℝ} (hM : 0 < M) : (4 * M)⁻¹ < 4 / M := by
  have hid : 4 / M = 16 * (4 * M)⁻¹ := by field_simp [hM.ne']; norm_num
  have hpos : 0 < (4 * M)⁻¹ := by positivity
  linarith

private lemma boolTwo_expFeature :
    ∫ b : Bool, boolTwoFeature b ∂boolTwoMeasure = WithLp.toLp 2 ![1 / 10, 0] := by
  rw [integral_fintype .of_finite]
  have hr (b : Bool) : boolTwoMeasure.real {b} = (1 / 2 : ℝ) := by
    rw [measureReal_def, boolTwoMeasure_apply_singleton b]; simp
  simp only [hr]
  ext i; fin_cases i
  · simp [boolTwoFeature_apply]; norm_num
  · simp [boolTwoFeature_apply]

private lemma boolTwo_resolvent_eq {lam : ℝ} (hlam : 0 < lam) :
    let denom : ℝ := Real.sqrt 2 / 100 + lam
    let c : ℝ := (1 / 10 : ℝ) / denom
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, 0]
    let H := hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget +
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    H b = ∫ x, boolTwoFeature x ∂boolTwoMeasure ∧ ‖b‖ = c ∧ 0 < ‖b‖ := by
  intro denom c b H
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hb_norm : ‖b‖ = c := by
    have hsq : ‖b‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [b, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg b), hsq, Real.sqrt_sq hc_pos.le]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hhess_e0 : hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget e₀ =
      (Real.sqrt 2 / 100) • e₀ := by
    have hr (x : Bool) : boolTwoMeasure.real {x} = (1 / 2 : ℝ) := by
      rw [measureReal_def, boolTwoMeasure_apply_singleton x]; simp
    have hsin (x : Bool) : Real.sin ⟪boolTwoTarget, boolTwoFeature x⟫_ℝ = Real.sqrt 2 / 2 := by
      rw [inner_boolTwoTarget_boolTwoFeature x, Real.sin_pi_div_four]
    have hcos (x : Bool) : Real.cos ⟪boolTwoTarget, boolTwoFeature x⟫_ℝ = Real.sqrt 2 / 2 := by
      rw [inner_boolTwoTarget_boolTwoFeature x, Real.cos_pi_div_four]
    have hPos : ∫ x : Bool, Real.sin ⟪boolTwoTarget, boolTwoFeature x⟫_ℝ •
        InnerProductSpace.rankOne ℝ (boolTwoFeature x) (boolTwoFeature x) ∂boolTwoMeasure =
        (Real.sqrt 2 / 4) •
          (InnerProductSpace.rankOne ℝ (boolTwoFeature true) (boolTwoFeature true) +
            InnerProductSpace.rankOne ℝ (boolTwoFeature false) (boolTwoFeature false)) := by
      rw [integral_fintype .of_finite]
      simp_rw [hr, hsin, Fintype.sum_bool]
      module
    have hNeg : ∫ x : Bool, Real.cos ⟪boolTwoTarget, boolTwoFeature x⟫_ℝ •
        InnerProductSpace.rankOne ℝ (boolTwoFeature x) (boolTwoFeature x) ∂boolTwoMeasure =
        (Real.sqrt 2 / 4) •
          (InnerProductSpace.rankOne ℝ (boolTwoFeature true) (boolTwoFeature true) +
            InnerProductSpace.rankOne ℝ (boolTwoFeature false) (boolTwoFeature false)) := by
      rw [integral_fintype .of_finite]
      simp_rw [hr, hcos, Fintype.sum_bool]
      module
    rw [hessianOp_def, hPos, hNeg]
    simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply]
    have hip (x : Bool) : ⟪boolTwoFeature x, e₀⟫_ℝ = 1 / 10 := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [e₀, boolTwoFeature_apply]
    rw [hip true, hip false]
    ext i; fin_cases i <;> simp [e₀, boolTwoFeature_apply]; ring
  have hb_eq_smul : b = c • e₀ := by
    ext i; fin_cases i <;> simp [b, e₀]
  have hsm : (hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget) (c • e₀) =
      c • (hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget) e₀ :=
    ContinuousLinearMap.map_smul _ _ _
  have hsolve : H b = ∫ x, boolTwoFeature x ∂boolTwoMeasure := by
    have hH_apply : H (c • e₀) =
        hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget (c • e₀) +
        lam • (c • e₀) := rfl
    rw [hb_eq_smul, hH_apply, hsm, hhess_e0, boolTwo_expFeature]
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀]
      dsimp [c, denom]; field_simp [hdenom_pos.ne']
    · simp [e₀]
  exact ⟨hsolve, hb_norm, hb_norm ▸ hc_pos⟩

/-- **Witness to the Section 4.3 line 730 vs Appendix E line 1284 radius discrepancy**:
on the `Bool` witness (`boolTwoMeasure`, `boolTwoFeature`, `boolTwoTarget`) satisfying
Assumptions 1, 2, and 3, at `lam = 1 / 200`, the resolvent vectors
`bPos = (hessianOp + lam • I)⁻¹ E₊[φ]` and `bNeg = (hessianOp + lam • I)⁻¹ E₋[φ]` satisfy
`(4 * max ‖bPos‖ ‖bNeg‖)⁻¹ < 1 / 2 ≤ 4 / max ‖bPos‖ ‖bNeg‖`, so `δ = 1 / 2` satisfies
Theorem 1 line 730 while violating Appendix E line 1284. -/
theorem thmBase_radius_bound_discrepancy :
    let lam : ℝ := 1 / 200
    let H := hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget +
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ bPos bNeg : EuclideanSpace ℝ (Fin 2),
      H bPos = (∫ x, boolTwoFeature x ∂boolTwoMeasure) ∧
      H bNeg = (∫ x, boolTwoFeature x ∂boolTwoMeasure) ∧
      (4 * max ‖bPos‖ ‖bNeg‖)⁻¹ < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ 4 / max ‖bPos‖ ‖bNeg‖ := by
  intro lam H
  have hlam : 0 < lam := by dsimp [lam]; positivity
  obtain ⟨hsolve, hb_norm, hb_pos⟩ := boolTwo_resolvent_eq hlam
  set denom : ℝ := Real.sqrt 2 / 100 + lam
  set c : ℝ := (1 / 10 : ℝ) / denom
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, 0]
  have hdenom_pos : 0 < denom := by dsimp [denom, lam]; positivity
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hdenom_lo : (3 / 200 : ℝ) < denom := by dsimp [denom, lam]; linarith
  have hdenom_hi : denom < 1 / 50 := by dsimp [denom, lam]; linarith
  have hc_gt : (5 : ℝ) < c := by dsimp [c]; rw [lt_div_iff₀ hdenom_pos]; linarith
  have hc_lt : c < 20 / 3 := by dsimp [c]; rw [div_lt_iff₀ hdenom_pos]; linarith
  refine ⟨b, b, hsolve, hsolve, ?_, ?_⟩
  · rw [max_self, hb_norm]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  · rw [max_self, le_div_iff₀ hb_pos, hb_norm]
    linarith

end RadiusBoundDiscrepancy

/-! ### Appendix E Erratum E5: Boundary-activity counterexample for `‖ũ‖ = o_p(1)` -/

section BoundaryWhpCounterexample

private lemma gradEmpiricalArcLoss_boolTwo_coord0_lip {nPos nNeg : ℕ}
    (xPos : Fin nPos → Bool) (xNeg : Fin nNeg → Bool) (u v : EuclideanSpace ℝ (Fin 2)) :
    |gradEmpiricalArcLoss boolTwoFeature xPos xNeg u 0 -
        gradEmpiricalArcLoss boolTwoFeature xPos xNeg v 0| ≤ (1 / 5 : ℝ) * ‖u - v‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  have hL (z : EuclideanSpace ℝ (Fin 2)) : L z = z 0 := by
    simp [L, e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hc0 (b : Bool) : L (boolTwoFeature b) = 1 / 10 := by
    rw [hL]; simp [boolTwoFeature_apply]
  have hcos_lip (i : Fin nPos) :
      |Real.cos ⟪u, boolTwoFeature (xPos i)⟫_ℝ -
        Real.cos ⟪v, boolTwoFeature (xPos i)⟫_ℝ| ≤ ‖u - v‖ := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (u - v) (boolTwoFeature (xPos i))).trans
      (by rw [norm_boolTwoFeature, mul_one])
  have hsin_lip (j : Fin nNeg) :
      |Real.sin ⟪u, boolTwoFeature (xNeg j)⟫_ℝ -
        Real.sin ⟪v, boolTwoFeature (xNeg j)⟫_ℝ| ≤ ‖u - v‖ := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (u - v) (boolTwoFeature (xNeg j))).trans
      (by rw [norm_boolTwoFeature, mul_one])
  have havg_cos :
      |((nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          (Real.cos ⟪v, boolTwoFeature (xPos i)⟫_ℝ -
            Real.cos ⟪u, boolTwoFeature (xPos i)⟫_ℝ))| ≤ ‖u - v‖ := by
    rcases Nat.eq_zero_or_pos nPos with rfl | hn
    · simp
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nPos))]
      refine ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr (Nat.cast_nonneg nPos)))).trans ?_
      have hsum : ∑ i : Fin nPos,
          |Real.cos ⟪v, boolTwoFeature (xPos i)⟫_ℝ -
            Real.cos ⟪u, boolTwoFeature (xPos i)⟫_ℝ| ≤ (nPos : ℝ) * ‖u - v‖ := by
        calc ∑ i : Fin nPos,
              |Real.cos ⟪v, boolTwoFeature (xPos i)⟫_ℝ -
                Real.cos ⟪u, boolTwoFeature (xPos i)⟫_ℝ|
            ≤ ∑ _i : Fin nPos, ‖u - v‖ := Finset.sum_le_sum fun i _ ↦ by
                rw [abs_sub_comm]; exact hcos_lip i
          _ = (nPos : ℝ) * ‖u - v‖ := by simp [Finset.sum_const, nsmul_eq_mul]
      calc (nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
              |Real.cos ⟪v, boolTwoFeature (xPos i)⟫_ℝ -
                Real.cos ⟪u, boolTwoFeature (xPos i)⟫_ℝ|
          ≤ (nPos : ℝ)⁻¹ * ((nPos : ℝ) * ‖u - v‖) := by gcongr
        _ = ‖u - v‖ := by field_simp [(Nat.cast_pos.mpr hn).ne']
  have havg_sin :
      |((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          (Real.sin ⟪u, boolTwoFeature (xNeg j)⟫_ℝ -
            Real.sin ⟪v, boolTwoFeature (xNeg j)⟫_ℝ))| ≤ ‖u - v‖ := by
    rcases Nat.eq_zero_or_pos nNeg with rfl | hn
    · simp
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nNeg))]
      refine ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr (Nat.cast_nonneg nNeg)))).trans ?_
      have hsum : ∑ j : Fin nNeg,
          |Real.sin ⟪u, boolTwoFeature (xNeg j)⟫_ℝ -
            Real.sin ⟪v, boolTwoFeature (xNeg j)⟫_ℝ| ≤ (nNeg : ℝ) * ‖u - v‖ := by
        calc ∑ j : Fin nNeg,
              |Real.sin ⟪u, boolTwoFeature (xNeg j)⟫_ℝ -
                Real.sin ⟪v, boolTwoFeature (xNeg j)⟫_ℝ|
            ≤ ∑ _j : Fin nNeg, ‖u - v‖ := Finset.sum_le_sum fun j _ ↦ hsin_lip j
          _ = (nNeg : ℝ) * ‖u - v‖ := by simp [Finset.sum_const, nsmul_eq_mul]
      calc (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
              |Real.sin ⟪u, boolTwoFeature (xNeg j)⟫_ℝ -
                Real.sin ⟪v, boolTwoFeature (xNeg j)⟫_ℝ|
          ≤ (nNeg : ℝ)⁻¹ * ((nNeg : ℝ) * ‖u - v‖) := by gcongr
        _ = ‖u - v‖ := by field_simp [(Nat.cast_pos.mpr hn).ne']
  have hdiff : gradEmpiricalArcLoss boolTwoFeature xPos xNeg u 0 -
      gradEmpiricalArcLoss boolTwoFeature xPos xNeg v 0 =
      (1 / 10 : ℝ) * (((nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          (Real.cos ⟪v, boolTwoFeature (xPos i)⟫_ℝ -
            Real.cos ⟪u, boolTwoFeature (xPos i)⟫_ℝ)) +
        ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          (Real.sin ⟪u, boolTwoFeature (xNeg j)⟫_ℝ -
            Real.sin ⟪v, boolTwoFeature (xNeg j)⟫_ℝ))) := by
    rw [← hL, ← hL, ← map_sub]
    simp only [gradEmpiricalArcLoss_apply, map_sub, map_add, map_neg, map_smul, map_sum,
      hc0, smul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  calc (1 / 10 : ℝ) * |((nPos : ℝ)⁻¹ * _) + ((nNeg : ℝ)⁻¹ * _)|
      ≤ (1 / 10 : ℝ) * (|((nPos : ℝ)⁻¹ * _)| + |((nNeg : ℝ)⁻¹ * _)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ (1 / 10 : ℝ) * (‖u - v‖ + ‖u - v‖) := by linarith
    _ = (1 / 5 : ℝ) * ‖u - v‖ := by ring

private lemma boolTwo_resolvent_norm_lt_eight {lam : ℝ} (hlam : 0 < lam) :
    let H := hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget +
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ b : EuclideanSpace ℝ (Fin 2),
      H b = ∫ x, boolTwoFeature x ∂boolTwoMeasure ∧ 0 < ‖b‖ ∧ ‖b‖ < 8 := by
  intro H
  obtain ⟨hsolve, hb_norm, hb_pos⟩ := boolTwo_resolvent_eq hlam
  set denom : ℝ := Real.sqrt 2 / 100 + lam
  set c : ℝ := (1 / 10 : ℝ) / denom
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, 0]
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  have hsqrt2_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_lt : c < 8 := by
    have hd : (1 / 80 : ℝ) < denom := by dsimp [denom]; linarith
    dsimp [c]; rw [div_lt_iff₀ hdenom_pos]; linarith
  exact ⟨b, hsolve, hb_pos, hb_norm ▸ hc_lt⟩

/-- **Counterexample to Appendix E (`\label{sec:proof.them.1}`, line 1378)**:
on `(boolTwoMeasure, boolTwoMeasure, boolTwoFeature, boolTwoTarget)` (which satisfies
Assumptions 1, 2, and 3 with `β = 1`, `B = 1`), choose `lam n = n ^ (-1 / 4 : ℝ)` (`T = 1`)
and `δ n = n ^ (-1 / 4 : ℝ)` (`K = 1`, so `K * n ^ (-β / 4) ≤ δ n`). For every `ε > 0`,
there exists `N > 0` such that for all `nPos, nNeg ≥ N` (`m := min nPos nNeg`),
- `δ m ≤ (4 * max ‖bPos‖ ‖bNeg‖)⁻¹` (satisfying line 1284's radius bound), and
- with probability at least `1 - ε`, the unique constrained minimizer `ṽ` of `regArcObj` over
  `Metric.closedBall boolTwoTarget (δ m)` lies on the **boundary** `‖ṽ - boolTwoTarget‖ = δ m`
  (never strictly in the interior `‖ṽ - boolTwoTarget‖ < δ m`). -/
theorem exists_appE_constrained_minimizer_boundary_whp :
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / 4 : ℝ)
    let δ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / 4 : ℝ)
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ {nPos nNeg : ℕ}, N ≤ nPos → N ≤ nNeg →
      let m := min nPos nNeg
      let H := hessianOp boolTwoMeasure boolTwoMeasure boolTwoFeature boolTwoTarget +
        lam m • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      (∃ bPos bNeg : EuclideanSpace ℝ (Fin 2),
        H bPos = (∫ x, boolTwoFeature x ∂boolTwoMeasure) ∧
        H bNeg = (∫ x, boolTwoFeature x ∂boolTwoMeasure) ∧
        δ m ≤ (4 * max ‖bPos‖ ‖bNeg‖)⁻¹) ∧
      1 - ε ≤ (sampleProdMeasure boolTwoMeasure boolTwoMeasure nPos nNeg).real
        {ω : (Fin nPos → Bool) × (Fin nNeg → Bool) |
          ∃! vTilde : EuclideanSpace ℝ (Fin 2),
            vTilde ∈ Metric.closedBall boolTwoTarget (δ m) ∧
            IsMinOn (regArcObj boolTwoFeature ω.1 ω.2 (lam m))
              (Metric.closedBall boolTwoTarget (δ m)) vTilde ∧
            ‖vTilde - boolTwoTarget‖ = δ m} := by
  intro lam δ ε hε
  have hneg4 : (-1 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
  have htend1 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ (m : ℝ) ^ (-1 / 4 : ℝ)) = fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 4 : ℝ)) by
      ext m; rw [hneg4]]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (htend1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  have hsqrt_tend : Tendsto (fun m : ℕ ↦ 4 * Real.exp (-((m : ℝ) ^ (1 / 2 : ℝ)) / 128))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun m : ℕ ↦ -((m : ℝ) ^ (1 / 2 : ℝ)) / 128) atTop atBot := by
      have hmul := (tendsto_neg_atTop_atBot.comp hpow).atBot_mul_const
        (by norm_num : (0 : ℝ) < (128 : ℝ)⁻¹)
      exact hmul.congr fun m ↦ by simp [div_eq_mul_inv]
    have hexp := (Real.tendsto_exp_atBot.comp hdiv).const_mul 4
    rw [mul_zero] at hexp
    exact hexp.congr fun _ ↦ rfl
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hsqrt_tend.eventually (eventually_le_nhds hε))
  let N : ℕ := max 1 (max N₁ N₂)
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨N, hN_pos, fun {nPos nNeg} hnPos hnNeg ↦ ?_⟩
  intro m H
  have hm_ge1 : 1 ≤ m := (le_max_left 1 _).trans (le_min hnPos hnNeg)
  have hm_ge_N1 : N₁ ≤ m := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans
    (le_min hnPos hnNeg)
  have hm_ge_N2 : N₂ ≤ m := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans
    (le_min hnPos hnNeg)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
  have hnPos_pos : 0 < nPos := hm_ge1.trans (min_le_left _ _)
  have hnNeg_pos : 0 < nNeg := hm_ge1.trans (min_le_right _ _)
  have hlam_pos : 0 < lam m := Real.rpow_pos_of_pos hm_pos _
  have hδ_le_32 : δ m ≤ 1 / 32 := hN₁ m hm_ge_N1
  obtain ⟨b, hb_eq, hb_pos, hb_lt⟩ := boolTwo_resolvent_norm_lt_eight hlam_pos
  have hres_conj : ∃ bPos bNeg : EuclideanSpace ℝ (Fin 2),
      H bPos = (∫ x, boolTwoFeature x ∂boolTwoMeasure) ∧
      H bNeg = (∫ x, boolTwoFeature x ∂boolTwoMeasure) ∧
      δ m ≤ (4 * max ‖bPos‖ ‖bNeg‖)⁻¹ := by
    refine ⟨b, b, hb_eq, hb_eq, ?_⟩
    rw [max_self]
    have h32 : (1 / 32 : ℝ) = (32 : ℝ)⁻¹ := by norm_num
    exact hδ_le_32.trans (h32 ▸ (inv_le_inv₀ (by norm_num)
      (mul_pos (by norm_num) hb_pos)).mpr (by linarith))
  refine ⟨hres_conj, ?_⟩
  let Good : Set ((Fin nPos → Bool) × (Fin nNeg → Bool)) :=
    {ω | ‖gradEmpiricalArcLoss boolTwoFeature ω.1 ω.2 boolTwoTarget‖ < lam m}
  have htail := gradEmpiricalArcLoss_ge_tail_le boolTwoMeasure boolTwoMeasure
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
    (B := 1) zero_lt_one (fun b' ↦ (norm_boolTwoFeature b').le)
    isStationaryScoreTarget_boolTwo.1 hnPos_pos hnNeg_pos hlam_pos.le
  have hexp_eq : -((min nPos nNeg : ℝ) * (lam m) ^ 2) / (128 * (1 : ℝ) ^ 2) =
      -((m : ℝ) ^ (1 / 2 : ℝ)) / 128 := by
    have hpow : (m : ℝ) * (lam m) ^ 2 = (m : ℝ) ^ (1 / 2 : ℝ) := by
      calc (m : ℝ) * (lam m) ^ 2
          = (m : ℝ) ^ (1 : ℝ) * ((m : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 := by
              dsimp [lam]; rw [Real.rpow_one]
        _ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ ((-1 / 4 : ℝ) * (2 : ℕ)) := by
              rw [← Real.rpow_natCast ((m : ℝ) ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul hm_pos.le]
        _ = (m : ℝ) ^ ((1 : ℝ) + (-1 / 4 : ℝ) * (2 : ℕ)) := (Real.rpow_add hm_pos _ _).symm
        _ = (m : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    rw [Nat.cast_min, show min (nPos : ℝ) (nNeg : ℝ) = (m : ℝ) by simp [m, Nat.cast_min],
      hpow]
    norm_num
  have hGood_prob : 1 - ε ≤ (sampleProdMeasure boolTwoMeasure boolTwoMeasure nPos nNeg).real Good :=
    by
    have hcomp : Goodᶜ = {ω : (Fin nPos → Bool) × (Fin nNeg → Bool) |
        lam m ≤ ‖gradEmpiricalArcLoss boolTwoFeature ω.1 ω.2 boolTwoTarget‖} := by
      ext ω; simp [Good]
    have hcompl_le :
        (sampleProdMeasure boolTwoMeasure boolTwoMeasure nPos nNeg).real Goodᶜ ≤ ε := by
      rw [hcomp]
      exact htail.trans ((hexp_eq ▸ hN₂ m hm_ge_N2))
    have hmeas : MeasurableSet Good := by
      change MeasurableSet {ω : (Fin nPos → Bool) × (Fin nNeg → Bool) | _}
      exact measurableSet_lt (continuous_of_discreteTopology (α := (Fin nPos → Bool) ×
        (Fin nNeg → Bool))).measurable.norm measurable_const
    have hsum := measureReal_add_measureReal_compl
      (μ := sampleProdMeasure boolTwoMeasure boolTwoMeasure nPos nNeg) hmeas
    rw [probReal_univ] at hsum
    linarith
  have hsub : Good ⊆ {ω : (Fin nPos → Bool) × (Fin nNeg → Bool) |
      ∃! vTilde : EuclideanSpace ℝ (Fin 2),
        vTilde ∈ Metric.closedBall boolTwoTarget (δ m) ∧
        IsMinOn (regArcObj boolTwoFeature ω.1 ω.2 (lam m))
          (Metric.closedBall boolTwoTarget (δ m)) vTilde ∧
        ‖vTilde - boolTwoTarget‖ = δ m} := by
    intro ω hω
    simp only [Good, Set.mem_ofPred_eq] at hω
    have hsub_feas : Metric.closedBall boolTwoTarget (δ m) ⊆
        arcFeasibleSet boolTwoFeature ω.1 ω.2 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have hdiff : ∀ b' : Bool, |⟪v, boolTwoFeature b'⟫_ℝ - Real.pi / 4| ≤ 1 / 32 := fun b' ↦ by
        rw [← inner_boolTwoTarget_boolTwoFeature b', ← inner_sub_left]
        exact (abs_real_inner_le_norm (v - boolTwoTarget) (boolTwoFeature b')).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_boolTwoFeature b').le).trans
            (hv.trans hδ_le_32))
      rw [mem_arcFeasibleSet_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have := abs_le.mp (hdiff (ω.1 i))
        exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      · have := abs_le.mp (hdiff (ω.2 j))
        exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hcomp : IsCompact (Metric.closedBall boolTwoTarget (δ m)) :=
      isCompact_closedBall boolTwoTarget (δ m)
    have hcont : ContinuousOn (regArcObj boolTwoFeature ω.1 ω.2 (lam m))
        (Metric.closedBall boolTwoTarget (δ m)) := by
      apply Continuous.continuousOn
      simp only [regArcObj_def, empiricalArcLoss_def]
      fun_prop
    obtain ⟨vTilde, hvT_mem, hvT_min⟩ :=
      hcomp.exists_isMinOn ⟨boolTwoTarget, Metric.mem_closedBall_self hlam_pos.le⟩ hcont
    have hsc : StrictConvexOn ℝ (Metric.closedBall boolTwoTarget (δ m))
        (regArcObj boolTwoFeature ω.1 ω.2 (lam m)) :=
      (strictConvexOn_regArcObj_arcFeasibleSet boolTwoFeature ω.1 ω.2 hlam_pos).subset
        hsub_feas (convex_closedBall boolTwoTarget (δ m))
    have hg_ne0 : gradEmpiricalArcLoss boolTwoFeature ω.1 ω.2 vTilde + lam m • vTilde ≠ 0 := by
      have hgrad0_abs : |gradEmpiricalArcLoss boolTwoFeature ω.1 ω.2 boolTwoTarget 0| ≤
          ‖gradEmpiricalArcLoss boolTwoFeature ω.1 ω.2 boolTwoTarget‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (gradEmpiricalArcLoss boolTwoFeature ω.1 ω.2 boolTwoTarget) (0 : Fin 2)
      have hlip := gradEmpiricalArcLoss_boolTwo_coord0_lip ω.1 ω.2 vTilde boolTwoTarget
      have hvT_dist : ‖vTilde - boolTwoTarget‖ ≤ δ m := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hvT_mem
      have hvT0_ge : 6 < vTilde 0 := by
        have h1 : |vTilde 0 - boolTwoTarget 0| ≤ ‖vTilde - boolTwoTarget‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vTilde - boolTwoTarget) (0 : Fin 2)
        have hbt0 : boolTwoTarget 0 = 10 * Real.pi / 4 := by rw [boolTwoTarget_def]; simp
        have hpi := Real.pi_gt_three
        have := (abs_le.mp (h1.trans (hvT_dist.trans hδ_le_32))).1
        linarith
      have hgrad_pos : 0 < (gradEmpiricalArcLoss boolTwoFeature ω.1 ω.2 vTilde +
          lam m • vTilde) 0 := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 := (abs_le.mp (hgrad0_abs.trans_lt hω).le).1
        have h2 := (abs_le.mp (hlip.trans (mul_le_mul_of_nonneg_left (hvT_dist.trans
          (le_refl (δ m))) (by norm_num)))).1
        have h3 : 6 * lam m < lam m * vTilde 0 := by
          nlinarith [mul_lt_mul_of_pos_left hvT0_ge hlam_pos]
        dsimp [δ, lam] at *
        linarith
      intro h0
      rw [h0, PiLp.zero_apply] at hgrad_pos
      exact hgrad_pos.false
    have hkkt := isMinOn_closedBall_kkt hlam_pos
      (hasGradientAt_regArcObj boolTwoFeature ω.1 ω.2 (lam m) vTilde) hvT_mem hvT_min
    have hsph := (hkkt.2 hg_ne0).1
    refine ⟨vTilde, ⟨hvT_mem, hvT_min, hsph⟩, fun y ⟨hy_mem, hy_min, _⟩ ↦
      hsc.eq_of_isMinOn hy_min hvT_min hy_mem hvT_mem⟩
  exact hGood_prob.trans (measureReal_mono hsub)

end BoundaryWhpCounterexample

end Papers.arxiv_2110_09651
