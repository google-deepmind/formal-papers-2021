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

public import Papers.arxiv_2110_09651.RkhsConcentration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# KKT Optimality and Global Trigonometric Curvature for the Empirical RKHS Estimator

Formalizes the deterministic variational inequality, interior stationarity conditions, global
trigonometric curvature lower bound, and second-order Taylor remainder bounds for
`empiricalArcEstimator` and `gradEmpiricalArcLoss` in support of Section 4.3
(Theorem 1, `\label{thm:base}`) of Song Liu, *Estimating the Arc Length of the Optimal ROC Curve
and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`):

* **KKT optimality (`RKHS`)**: first-order variational inequality on `arcFeasibleSet` and
  interior stationarity `gradEmpiricalArcLoss + lam • vhat = 0` when all sample inner products lie
  strictly in `(0, π / 2)`.
* **Global trigonometric curvature & Taylor remainders (`RKHS`)**: global quadratic lower bound
  `(1 / 2) * ⟪empHessianOp φ xPos xNeg v (u - v), u - v⟫_ℝ ≤ ⟪grad u - grad v, u - v⟫_ℝ` across
  `arcFeasibleSet`, unweighted rank-one remainder bound, and direct `empHessianOp` quadratic-form
  remainder bound on feasible balls `Metric.closedBall vStar r ⊆ arcFeasibleSet φ xPos xNeg`.

## Main declarations

- `empiricalArcEstimator_kkt_ineq`: first-order KKT variational inequality on
  `arcFeasibleSet`.
- `gradEmpiricalArcLoss_add_smul_eq_zero_of_interior`: interior KKT stationarity.
- `inner_gradEmpiricalArcLoss_sub_ge_half_empHessianOp`: global trigonometric curvature
  lower bound across `arcFeasibleSet`.
- `inner_gradEmpiricalArcLoss_sub_sub_empHessianOp_le`: global quadratic Taylor remainder
  bound for `gradEmpiricalArcLoss` against unweighted rank-one operators.
- `abs_inner_gradEmpiricalArcLoss_rem_le_empHessianOp`: quadratic Taylor remainder bound
  for `gradEmpiricalArcLoss` directly against `empHessianOp` on feasible balls.

## Source correspondence

`neurips_2022.tex`: Sec. 4.2 (`\label{eq:obj_rkhs}`), Sec. 4.3
(`\label{thm:base}`), App. E (`\label{sec:proof.them.1}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2110_09651

section KktAndCurvature

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **First-order KKT variational inequality** for `empiricalArcEstimator` on the convex
feasible set `arcFeasibleSet`. -/
theorem empiricalArcEstimator_kkt_ineq [CompleteSpace H] {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) {w : H}
    (hw : w ∈ arcFeasibleSet φ xPos xNeg) :
    0 ≤ ⟪gradEmpiricalArcLoss φ xPos xNeg (empiricalArcEstimator φ xPos xNeg lam) +
      lam • empiricalArcEstimator φ xPos xNeg lam,
      w - empiricalArcEstimator φ xPos xNeg lam⟫_ℝ := by
  set vhat := empiricalArcEstimator φ xPos xNeg lam
  obtain ⟨hv_mem, hv_min⟩ := empiricalArcEstimator_spec φ xPos xNeg hlam
  let d : H := w - vhat
  let g : H := gradEmpiricalArcLoss φ xPos xNeg vhat + lam • vhat
  have hgrad := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_regArcObj φ xPos xNeg lam vhat)
  have hpath : HasDerivAt (fun t : ℝ ↦ vhat + t • d) d 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add vhat
  have hgrad0 : HasFDerivAt (regArcObj φ xPos xNeg lam) (InnerProductSpace.toDual ℝ H g)
      (vhat + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero, g] using
      hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_regArcObj φ xPos xNeg lam vhat)
  have hcomp : HasDerivAt (fun t : ℝ ↦ regArcObj φ xPos xNeg lam (vhat + t • d)) ⟪g, d⟫_ℝ 0 := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad0.comp_hasDerivAt 0 hpath
  have hslope_nn : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ slope (fun t : ℝ ↦ regArcObj φ xPos xNeg lam (vhat + t • d)) 0 t := by
    intro t ht
    have ht_mem : vhat + t • d ∈ arcFeasibleSet φ xPos xNeg := by
      have heq : vhat + t • d = (1 - t) • vhat + t • w := by dsimp [d]; module
      rw [heq]
      exact convex_arcFeasibleSet φ xPos xNeg hv_mem hw (sub_nonneg.mpr ht.2) ht.1.le
        (sub_add_cancel 1 t)
    rw [slope_def_field, sub_zero]
    exact div_nonneg (by simpa using sub_nonneg.mpr (hv_min ht_mem)) ht.1.le
  have htend : Tendsto (slope (fun t : ℝ ↦ regArcObj φ xPos xNeg lam (vhat + t • d)) 0)
      (𝓝[>] 0) (𝓝 ⟪g, d⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono _ (by simp))
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact hslope_nn t ⟨ht.1, ht.2.le⟩

/-- **Interior KKT stationarity**: if `0 < lam` and every sample inner product of
`empiricalArcEstimator` lies strictly in `(0, π / 2)`, then the regularized gradient
vanishes at `empiricalArcEstimator`. -/
theorem gradEmpiricalArcLoss_add_smul_eq_zero_of_interior [CompleteSpace H] {nPos nNeg : ℕ}
    (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam)
    (hPos : ∀ i, ⟪empiricalArcEstimator φ xPos xNeg lam, φ (xPos i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))
    (hNeg : ∀ j, ⟪empiricalArcEstimator φ xPos xNeg lam, φ (xNeg j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) :
    gradEmpiricalArcLoss φ xPos xNeg (empiricalArcEstimator φ xPos xNeg lam) +
      lam • empiricalArcEstimator φ xPos xNeg lam = 0 := by
  classical
  set vhat := empiricalArcEstimator φ xPos xNeg lam
  set g : H := gradEmpiricalArcLoss φ xPos xNeg vhat + lam • vhat
  by_contra hg_ne
  let sPos : Finset ℝ := Finset.univ.image
    (fun i ↦ min ⟪vhat, φ (xPos i)⟫_ℝ (Real.pi / 2 - ⟪vhat, φ (xPos i)⟫_ℝ))
  let sNeg : Finset ℝ := Finset.univ.image
    (fun j ↦ min ⟪vhat, φ (xNeg j)⟫_ℝ (Real.pi / 2 - ⟪vhat, φ (xNeg j)⟫_ℝ))
  let m : ℝ := min (sPos.fold min 1 id) (sNeg.fold min 1 id)
  have hfold_pos : ∀ s : Finset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.fold min 1 id := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact lt_min (hs a (Finset.mem_insert_self a t))
        (ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
  have hm_pos : 0 < m := lt_min
    (hfold_pos sPos fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      exact lt_min (hPos i).1 (sub_pos.mpr (hPos i).2))
    (hfold_pos sNeg fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      exact lt_min (hNeg j).1 (sub_pos.mpr (hNeg j).2))
  let sGPos : Finset ℝ := Finset.univ.image (fun i ↦ |⟪g, φ (xPos i)⟫_ℝ|)
  let sGNeg : Finset ℝ := Finset.univ.image (fun j ↦ |⟪g, φ (xNeg j)⟫_ℝ|)
  let M : ℝ := max 1 (max (sGPos.fold max 0 id) (sGNeg.fold max 0 id))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε : ℝ := m / (2 * M)
  have hε_pos : 0 < ε := div_pos hm_pos (by positivity)
  have hfold_min_le : ∀ (s : Finset ℝ) (r : ℝ), r ∈ s → s.fold min 1 id ≤ r := by
    intro s r hr
    induction s using Finset.induction with
    | empty => simp at hr
    | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hr with rfl | hrt
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hrt)
  have hfold_max_le : ∀ (s : Finset ℝ) (r : ℝ), r ∈ s → r ≤ s.fold max 0 id := by
    intro s r hr
    induction s using Finset.induction with
    | empty => simp at hr
    | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hr with rfl | hrt
      · exact le_max_left _ _
      · exact (ih hrt).trans (le_max_right _ _)
  have hfeas : vhat - ε • g ∈ arcFeasibleSet φ xPos xNeg := by
    rw [mem_arcFeasibleSet_iff]
    have hstep : ∀ x, m ≤ min ⟪vhat, φ x⟫_ℝ (Real.pi / 2 - ⟪vhat, φ x⟫_ℝ) →
        |⟪g, φ x⟫_ℝ| ≤ M → ⟪vhat - ε • g, φ x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2) := by
      intro x hmx hMx
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hbd : ε * |⟪g, φ x⟫_ℝ| ≤ m / 2 := by
        calc ε * |⟪g, φ x⟫_ℝ| ≤ (m / (2 * M)) * M := mul_le_mul_of_nonneg_left hMx hε_pos.le
          _ = m / 2 := by field_simp [hM_pos.ne']
      have habs : |ε * ⟪g, φ x⟫_ℝ| ≤ m / 2 := by rwa [abs_mul, abs_of_pos hε_pos]
      rw [abs_le] at habs
      have h1 : m ≤ ⟪vhat, φ x⟫_ℝ := hmx.trans (min_le_left _ _)
      have h2 : m ≤ Real.pi / 2 - ⟪vhat, φ x⟫_ℝ := hmx.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    refine ⟨fun i ↦ hstep (xPos i) ?_ ?_, fun j ↦ hstep (xNeg j) ?_ ?_⟩
    · exact (min_le_left _ _).trans
        (hfold_min_le sPos _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact ((hfold_max_le sGPos _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans
        (le_max_left _ _)).trans (le_max_right _ _)
    · exact (min_le_right _ _).trans
        (hfold_min_le sNeg _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · exact ((hfold_max_le sGNeg _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).trans
        (le_max_right _ _)).trans (le_max_right _ _)
  have hkkt := empiricalArcEstimator_kkt_ineq φ xPos xNeg hlam hfeas
  have hsub : (vhat - ε • g) - vhat = (-ε) • g := by module
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq] at hkkt
  have hpos : 0 < ε * ‖g‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos (norm_pos_iff.mpr hg_ne))
  linarith

private lemma sin_sub_mul_cos_nonneg_of_Icc {a : ℝ} (ha : a ∈ Set.Icc 0 (Real.pi / 2)) :
    0 ≤ Real.sin a - a * Real.cos a := by
  let ψ : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (t * Real.sin t) t := fun t ↦ by
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.cos x) (1 * Real.cos t + t * -Real.sin t) t :=
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn ψ (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) (by dsimp [ψ]; fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have htI := interior_subset ht
    rw [(hderiv t).deriv]
    exact mul_nonneg htI.1 (Real.sin_nonneg_of_nonneg_of_le_pi htI.1
      (htI.2.trans (half_le_self Real.pi_pos.le)))
  simpa [ψ] using hmono ⟨le_rfl, Real.pi_div_two_pos.le⟩ ha ha.1

private lemma half_sin_mul_sub_sq_le_cos_sub_cos_mul {a b : ℝ}
    (ha : a ∈ Set.Icc 0 (Real.pi / 2)) (hb : b ∈ Set.Icc 0 (Real.pi / 2)) :
    (1 / 2 : ℝ) * Real.sin a * (b - a) ^ 2 ≤ (Real.cos a - Real.cos b) * (b - a) := by
  rcases le_total a b with hab | hba
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ -Real.cos t) Real.sin hlt
        (by fun_prop) (fun t _ ↦ (Real.hasDerivAt_cos t).neg.congr_deriv (by ring))
      have hsin_le : Real.sin a ≤ Real.sin c :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ha.1, ha.2⟩
          ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (ha.1.trans hc.1.le),
            hc.2.le.trans hb.2⟩ hc.1.le
      have hsin_nn : 0 ≤ Real.sin a :=
        Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (ha.2.trans (half_le_self Real.pi_pos.le))
      have hhalf : (1 / 2 : ℝ) * Real.sin a ≤ (-Real.cos b - -Real.cos a) / (b - a) := by
        rw [← hslope]; linarith
      have hba_pos : 0 < b - a := sub_pos.mpr hlt
      have hmul := mul_le_mul_of_nonneg_right hhalf (sq_nonneg (b - a))
      have h1 : ((-Real.cos b - -Real.cos a) / (b - a)) * (b - a) ^ 2 =
          (Real.cos a - Real.cos b) * (b - a) := by
        field_simp [hba_pos.ne']; ring
      linarith [hmul, h1]
  · let ψ : ℝ → ℝ := fun t ↦ Real.cos b - Real.cos t - (1 / 2 : ℝ) * (t - b) * Real.sin t
    have hderiv : ∀ t : ℝ,
        HasDerivAt ψ ((1 / 2 : ℝ) * (Real.sin t - t * Real.cos t + b * Real.cos t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.cos b - Real.cos x) (0 - -Real.sin t) t :=
        (hasDerivAt_const t (Real.cos b)).fun_sub (Real.hasDerivAt_cos t)
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - b) * Real.sin x)
          ((1 / 2 : ℝ) * 1 * Real.sin t + (1 / 2 : ℝ) * (t - b) * Real.cos t) t :=
        (((hasDerivAt_id t).sub_const b).const_mul (1 / 2 : ℝ)).fun_mul (Real.hasDerivAt_sin t)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn ψ (Set.Icc b (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc b (Real.pi / 2)) (by dsimp [ψ]; fun_prop)
        (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc 0 (Real.pi / 2) :=
        ⟨hb.1.trans (interior_subset ht).1, (interior_subset ht).2⟩
      rw [(hderiv t).deriv]
      have hcos_nn : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans htIcc.1, htIcc.2⟩
      nlinarith [sin_sub_mul_cos_nonneg_of_Icc htIcc, hb.1, hcos_nn]
    have hψ_nn : 0 ≤ ψ a := by simpa [ψ] using hmono ⟨le_rfl, hb.2⟩ ⟨hba, ha.2⟩ hba
    have hprod := mul_le_mul_of_nonneg_right hψ_nn (sub_nonneg.mpr hba)
    rw [zero_mul] at hprod
    have hdiff_id : ψ a * (a - b) =
        (Real.cos b - Real.cos a) * (a - b) - (1 / 2 : ℝ) * Real.sin a * (b - a) ^ 2 := by
      dsimp [ψ]; ring
    linarith [hprod, hdiff_id]

private lemma half_cos_mul_sub_sq_le_sin_sub_sin_mul {a b : ℝ}
    (ha : a ∈ Set.Icc 0 (Real.pi / 2)) (hb : b ∈ Set.Icc 0 (Real.pi / 2)) :
    (1 / 2 : ℝ) * Real.cos a * (b - a) ^ 2 ≤ (Real.sin b - Real.sin a) * (b - a) := by
  have h := half_sin_mul_sub_sq_le_cos_sub_cos_mul
    (a := Real.pi / 2 - a) (b := Real.pi / 2 - b)
    ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩ ⟨sub_nonneg.mpr hb.2, sub_le_self _ hb.1⟩
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cos_pi_div_two_sub] at h
  linarith [show ((Real.pi / 2 - b) - (Real.pi / 2 - a)) ^ 2 = (b - a) ^ 2 by ring,
    show (Real.sin a - Real.sin b) * ((Real.pi / 2 - b) - (Real.pi / 2 - a)) =
      (Real.sin b - Real.sin a) * (b - a) by ring]

/-- **Global trigonometric curvature inequality**: for any `u, v ∈ arcFeasibleSet φ xPos xNeg`,
`(1 / 2) * ⟪empHessianOp φ xPos xNeg v (u - v), u - v⟫_ℝ ≤`
`⟪gradEmpiricalArcLoss φ xPos xNeg u - gradEmpiricalArcLoss φ xPos xNeg v, u - v⟫_ℝ`. -/
theorem inner_gradEmpiricalArcLoss_sub_ge_half_empHessianOp {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {u v : H}
    (hu : u ∈ arcFeasibleSet φ xPos xNeg) (hv : v ∈ arcFeasibleSet φ xPos xNeg) :
    (1 / 2 : ℝ) * ⟪empHessianOp φ xPos xNeg v (u - v), u - v⟫_ℝ ≤
      ⟪gradEmpiricalArcLoss φ xPos xNeg u - gradEmpiricalArcLoss φ xPos xNeg v, u - v⟫_ℝ := by
  rw [mem_arcFeasibleSet_iff] at hu hv
  have hL : ⟪gradEmpiricalArcLoss φ xPos xNeg u - gradEmpiricalArcLoss φ xPos xNeg v, u - v⟫_ℝ =
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          (Real.cos ⟪v, φ (xPos i)⟫_ℝ - Real.cos ⟪u, φ (xPos i)⟫_ℝ) *
            (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ) +
        (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          (Real.sin ⟪u, φ (xNeg j)⟫_ℝ - Real.sin ⟪v, φ (xNeg j)⟫_ℝ) *
            (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) := by
    simp only [gradEmpiricalArcLoss_apply, inner_sub_left, inner_add_left, inner_neg_left,
      inner_smul_left, sum_inner, RCLike.conj_to_real]
    simp_rw [real_inner_comm (u - v) (φ _), inner_sub_left]
    rw [show -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.cos ⟪u, φ (xPos i)⟫_ℝ *
            (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ)) +
          (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.sin ⟪u, φ (xNeg j)⟫_ℝ *
            (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) -
        (-((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.cos ⟪v, φ (xPos i)⟫_ℝ *
            (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ)) +
          (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.sin ⟪v, φ (xNeg j)⟫_ℝ *
            (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ)) =
      (nPos : ℝ)⁻¹ * (∑ i : Fin nPos, Real.cos ⟪v, φ (xPos i)⟫_ℝ *
            (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ) -
          ∑ i : Fin nPos, Real.cos ⟪u, φ (xPos i)⟫_ℝ *
            (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ)) +
        (nNeg : ℝ)⁻¹ * (∑ j : Fin nNeg, Real.sin ⟪u, φ (xNeg j)⟫_ℝ *
            (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) -
          ∑ j : Fin nNeg, Real.sin ⟪v, φ (xNeg j)⟫_ℝ *
            (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ)) by ring]
    congr 1
    · rw [← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · rw [← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hR : (1 / 2 : ℝ) * ⟪empHessianOp φ xPos xNeg v (u - v), u - v⟫_ℝ =
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          (1 / 2 : ℝ) * Real.sin ⟪v, φ (xPos i)⟫_ℝ *
            (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ) ^ 2 +
        (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          (1 / 2 : ℝ) * Real.cos ⟪v, φ (xNeg j)⟫_ℝ *
            (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) ^ 2 := by
    simp only [empHessianOp_apply, inner_add_left, inner_smul_left, sum_inner, RCLike.conj_to_real]
    simp_rw [real_inner_comm (u - v) (φ _), inner_sub_left]
    rw [mul_add]
    congr 1 <;> rw [mul_left_comm (1 / 2 : ℝ), Finset.mul_sum] <;> congr 1 <;>
      refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> ring
  rw [hL, hR]
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity))
  · exact half_sin_mul_sub_sq_le_cos_sub_cos_mul (hv.1 i) (hu.1 i)
  · exact half_cos_mul_sub_sq_le_sin_sub_sin_mul (hv.2 j) (hu.2 j)

/-- First-order Taylor remainder bound for `Real.sin`. -/
theorem abs_sin_sub_sub_cos_mul_le (x y : ℝ) :
    |Real.sin y - Real.sin x - Real.cos x * (y - x)| ≤ (1 / 2 : ℝ) * (y - x) ^ 2 := by
  let f : ℝ → ℝ :=
    fun t ↦ (1 / 2 : ℝ) * (t - x) ^ 2 - (Real.sin t - Real.sin x - Real.cos x * (t - x))
  let g : ℝ → ℝ :=
    fun t ↦ (1 / 2 : ℝ) * (t - x) ^ 2 + (Real.sin t - Real.sin x - Real.cos x * (t - x))
  have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - x) ^ 2) (t - x) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2) (2 * (t - x) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const x).pow 2
    exact (h1.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hs : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sin t - Real.sin x - Real.cos x * (t - x))
      (Real.cos t - Real.cos x) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t - Real.sin x) (Real.cos t) t :=
      (Real.hasDerivAt_sin t).sub_const (Real.sin x)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos x * (t - x)) (Real.cos x * 1) t :=
      ((hasDerivAt_id t).sub_const x).const_mul (Real.cos x)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hdf : ∀ t : ℝ, HasDerivAt f ((t - x) - (Real.cos t - Real.cos x)) t :=
    fun t ↦ (hq t).fun_sub (hs t)
  have hdg : ∀ t : ℝ, HasDerivAt g ((t - x) + (Real.cos t - Real.cos x)) t :=
    fun t ↦ (hq t).fun_add (hs t)
  rcases le_total x y with hxy | hyx
  · have hmono {ψ ψ' : ℝ → ℝ} (hd : ∀ t, HasDerivAt ψ (ψ' t) t) (hc : Continuous ψ)
        (hnn : ∀ t ∈ Set.Ioo x y, 0 ≤ ψ' t) : ψ x ≤ ψ y :=
      monotoneOn_of_deriv_nonneg (convex_Icc x y) hc.continuousOn
        (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hd t).deriv ▸ hnn t (by rwa [interior_Icc] at ht))
        ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    have hf0 : 0 ≤ f y := by
      simpa [f] using hmono hdf (by dsimp [f]; fun_prop) fun t ht ↦ by
        have hlip := Real.abs_cos_sub_cos_le t x
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), abs_le] at hlip; linarith
    have hg0 : 0 ≤ g y := by
      simpa [g] using hmono hdg (by dsimp [g]; fun_prop) fun t ht ↦ by
        have hlip := Real.abs_cos_sub_cos_le t x
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), abs_le] at hlip; linarith
    exact abs_le.mpr ⟨by dsimp [g] at hg0; linarith, by dsimp [f] at hf0; linarith⟩
  · have hanti {ψ ψ' : ℝ → ℝ} (hd : ∀ t, HasDerivAt ψ (ψ' t) t) (hc : Continuous ψ)
        (hnp : ∀ t ∈ Set.Ioo y x, ψ' t ≤ 0) : ψ x ≤ ψ y :=
      antitoneOn_of_deriv_nonpos (convex_Icc y x) hc.continuousOn
        (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hd t).deriv ▸ hnp t (by rwa [interior_Icc] at ht))
        ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
    have hf0 : 0 ≤ f y := by
      simpa [f] using hanti hdf (by dsimp [f]; fun_prop) fun t ht ↦ by
        have hlip := Real.abs_cos_sub_cos_le t x
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le), abs_le] at hlip; linarith
    have hg0 : 0 ≤ g y := by
      simpa [g] using hanti hdg (by dsimp [g]; fun_prop) fun t ht ↦ by
        have hlip := Real.abs_cos_sub_cos_le t x
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le), abs_le] at hlip; linarith
    exact abs_le.mpr ⟨by dsimp [g] at hg0; linarith, by dsimp [f] at hf0; linarith⟩

/-- First-order Taylor remainder bound for `-Real.cos`. -/
theorem abs_cos_sub_add_sin_mul_le (x y : ℝ) :
    |-Real.cos y + Real.cos x - Real.sin x * (y - x)| ≤ (1 / 2 : ℝ) * (y - x) ^ 2 := by
  have h := abs_sin_sub_sub_cos_mul_le (Real.pi / 2 - x) (Real.pi / 2 - y)
  rw [Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at h
  have hsq : ((Real.pi / 2 - y) - (Real.pi / 2 - x)) ^ 2 = (y - x) ^ 2 := by ring
  have hid : Real.cos y - Real.cos x - Real.sin x * ((Real.pi / 2 - y) - (Real.pi / 2 - x)) =
      -(-Real.cos y + Real.cos x - Real.sin x * (y - x)) := by ring
  rwa [hsq, hid, abs_neg] at h

/-- **Quadratic Taylor remainder bound for the empirical gradient** against unweighted empirical
rank-one covariance operators `empRankOneOp φ (fun _ ↦ 1)`. -/
theorem inner_gradEmpiricalArcLoss_sub_sub_empHessianOp_le {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {B : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    (u v s : H) :
    |⟪s, gradEmpiricalArcLoss φ xPos xNeg u - gradEmpiricalArcLoss φ xPos xNeg v -
        empHessianOp φ xPos xNeg v (u - v)⟫_ℝ| ≤
      (B / 2) * ‖s‖ *
        (⟪empRankOneOp φ (fun _ ↦ 1) xPos (u - v), u - v⟫_ℝ +
         ⟪empRankOneOp φ (fun _ ↦ 1) xNeg (u - v), u - v⟫_ℝ) := by
  have habs_term : ∀ x, |⟪s, φ x⟫_ℝ| ≤ ‖s‖ * B := fun x ↦
    (abs_real_inner_le_norm s (φ x)).trans (mul_le_mul_of_nonneg_left (hφ_bd x) (norm_nonneg s))
  have hexpand : ⟪s, gradEmpiricalArcLoss φ xPos xNeg u - gradEmpiricalArcLoss φ xPos xNeg v -
        empHessianOp φ xPos xNeg v (u - v)⟫_ℝ =
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          (-Real.cos ⟪u, φ (xPos i)⟫_ℝ + Real.cos ⟪v, φ (xPos i)⟫_ℝ -
            Real.sin ⟪v, φ (xPos i)⟫_ℝ * (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ)) *
          ⟪s, φ (xPos i)⟫_ℝ +
        (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          (Real.sin ⟪u, φ (xNeg j)⟫_ℝ - Real.sin ⟪v, φ (xNeg j)⟫_ℝ -
            Real.cos ⟪v, φ (xNeg j)⟫_ℝ * (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ)) *
          ⟪s, φ (xNeg j)⟫_ℝ := by
    simp only [gradEmpiricalArcLoss_apply, empHessianOp_apply, inner_sub_right, inner_add_right,
      inner_neg_right, inner_smul_right, inner_sum]
    simp_rw [real_inner_comm u (φ _), real_inner_comm v (φ _)]
    rw [show -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.cos ⟪u, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ) +
          (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.sin ⟪u, φ (xNeg j)⟫_ℝ * ⟪s, φ (xNeg j)⟫_ℝ -
        (-((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.cos ⟪v, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ) +
          (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.sin ⟪v, φ (xNeg j)⟫_ℝ * ⟪s, φ (xNeg j)⟫_ℝ) -
        ((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin ⟪v, φ (xPos i)⟫_ℝ *
            (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ) * ⟪s, φ (xPos i)⟫_ℝ +
          (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos ⟪v, φ (xNeg j)⟫_ℝ *
            (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) * ⟪s, φ (xNeg j)⟫_ℝ) =
      (nPos : ℝ)⁻¹ * (∑ i : Fin nPos, Real.cos ⟪v, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ -
          ∑ i : Fin nPos, Real.cos ⟪u, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ -
          ∑ i : Fin nPos, Real.sin ⟪v, φ (xPos i)⟫_ℝ *
            (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ) * ⟪s, φ (xPos i)⟫_ℝ) +
        (nNeg : ℝ)⁻¹ * (∑ j : Fin nNeg, Real.sin ⟪u, φ (xNeg j)⟫_ℝ * ⟪s, φ (xNeg j)⟫_ℝ -
          ∑ j : Fin nNeg, Real.sin ⟪v, φ (xNeg j)⟫_ℝ * ⟪s, φ (xNeg j)⟫_ℝ -
          ∑ j : Fin nNeg, Real.cos ⟪v, φ (xNeg j)⟫_ℝ *
            (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) * ⟪s, φ (xNeg j)⟫_ℝ) by ring]
    congr 1
    · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hcov (n : ℕ) (x : Fin n → 𝒳) :
      ⟪empRankOneOp φ (fun _ ↦ 1) x (u - v), u - v⟫_ℝ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (⟪u, φ (x i)⟫_ℝ - ⟪v, φ (x i)⟫_ℝ) ^ 2 := by
    simp only [empRankOneOp_apply, one_mul, inner_smul_left, sum_inner,
      RCLike.conj_to_real]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (u - v) (φ (x i)), inner_sub_left, sq]
  rw [hexpand, hcov nPos xPos, hcov nNeg xNeg]
  refine (abs_add_le _ _).trans ?_
  have habs_inv (n : ℕ) (r : ℝ) : |(n : ℝ)⁻¹ * r| = (n : ℝ)⁻¹ * |r| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  rw [habs_inv, habs_inv]
  have hpos_sum : (nPos : ℝ)⁻¹ * |∑ i : Fin nPos,
        (-Real.cos ⟪u, φ (xPos i)⟫_ℝ + Real.cos ⟪v, φ (xPos i)⟫_ℝ -
          Real.sin ⟪v, φ (xPos i)⟫_ℝ * (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ)) *
        ⟪s, φ (xPos i)⟫_ℝ| ≤
      (B / 2) * ‖s‖ *
        ((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ) ^ 2) := by
    rw [show (B / 2) * ‖s‖ * ((nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ) ^ 2) =
        (nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          ((1 / 2 : ℝ) * (⟪u, φ (xPos i)⟫_ℝ - ⟪v, φ (xPos i)⟫_ℝ) ^ 2) * (‖s‖ * B) by
      rw [mul_left_comm (B / 2 * ‖s‖), Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
    rw [abs_mul]
    exact mul_le_mul (abs_cos_sub_add_sin_mul_le _ _) (habs_term (xPos i)) (abs_nonneg _)
      (by positivity)
  have hneg_sum : (nNeg : ℝ)⁻¹ * |∑ j : Fin nNeg,
        (Real.sin ⟪u, φ (xNeg j)⟫_ℝ - Real.sin ⟪v, φ (xNeg j)⟫_ℝ -
          Real.cos ⟪v, φ (xNeg j)⟫_ℝ * (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ)) *
        ⟪s, φ (xNeg j)⟫_ℝ| ≤
      (B / 2) * ‖s‖ *
        ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) ^ 2) := by
    rw [show (B / 2) * ‖s‖ * ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) ^ 2) =
        (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          ((1 / 2 : ℝ) * (⟪u, φ (xNeg j)⟫_ℝ - ⟪v, φ (xNeg j)⟫_ℝ) ^ 2) * (‖s‖ * B) by
      rw [mul_left_comm (B / 2 * ‖s‖), Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
    rw [abs_mul]
    exact mul_le_mul (abs_sin_sub_sub_cos_mul_le _ _) (habs_term (xNeg j)) (abs_nonneg _)
      (by positivity)
  linarith

private lemma mul_norm_le_sin_and_cos_of_ball_mem {vStar y : H} {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ w ∈ Metric.closedBall vStar r, ⟪w, y⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) :
    (2 / Real.pi) * r * ‖y‖ ≤ Real.sin ⟪vStar, y⟫_ℝ ∧
      (2 / Real.pi) * r * ‖y‖ ≤ Real.cos ⟪vStar, y⟫_ℝ := by
  have hv0 := hball vStar (Metric.mem_closedBall_self hr)
  have hmargin : r * ‖y‖ ≤ ⟪vStar, y⟫_ℝ ∧ r * ‖y‖ ≤ Real.pi / 2 - ⟪vStar, y⟫_ℝ := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [Real.pi_div_two_pos.le]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmem_sub : vStar - (r / ‖y‖) • y ∈ Metric.closedBall vStar r := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
      have hmem_add : vStar + (r / ‖y‖) • y ∈ Metric.closedBall vStar r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
      have h1 := (hball _ hmem_sub).1
      have h2 := (hball _ hmem_add).2
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h1
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h2
      have hsq : r / ‖y‖ * ‖y‖ ^ 2 = r * ‖y‖ := by field_simp [hy_pos.ne']
      rw [hsq] at h1 h2
      exact ⟨by linarith, by linarith⟩
  have hpi_pos := Real.pi_pos
  constructor
  · calc (2 / Real.pi) * r * ‖y‖ = 2 / Real.pi * (r * ‖y‖) := by ring
      _ ≤ 2 / Real.pi * ⟪vStar, y⟫_ℝ := mul_le_mul_of_nonneg_left hmargin.1 (by positivity)
      _ ≤ Real.sin ⟪vStar, y⟫_ℝ := Real.mul_le_sin hv0.1 hv0.2
  · rw [← Real.sin_pi_div_two_sub]
    calc (2 / Real.pi) * r * ‖y‖ = 2 / Real.pi * (r * ‖y‖) := by ring
      _ ≤ 2 / Real.pi * (Real.pi / 2 - ⟪vStar, y⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hmargin.2 (by positivity)
      _ ≤ Real.sin (Real.pi / 2 - ⟪vStar, y⟫_ℝ) :=
          Real.mul_le_sin (sub_nonneg.mpr hv0.2) (sub_le_self _ hv0.1)

/-- **Quadratic Taylor remainder bound for `gradEmpiricalArcLoss` directly against `empHessianOp`**
whenever `Metric.closedBall vStar r ⊆ arcFeasibleSet φ xPos xNeg` (`0 < r`). -/
theorem abs_inner_gradEmpiricalArcLoss_rem_le_empHessianOp {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {vStar : H} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall vStar r ⊆ arcFeasibleSet φ xPos xNeg) (u s : H) :
    |⟪s, gradEmpiricalArcLoss φ xPos xNeg (vStar + u) - gradEmpiricalArcLoss φ xPos xNeg vStar -
        empHessianOp φ xPos xNeg vStar u⟫_ℝ| ≤
      (Real.pi * ‖s‖ / (4 * r)) * ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ := by
  have hpi_pos := Real.pi_pos
  have hexpand : ⟪s, gradEmpiricalArcLoss φ xPos xNeg (vStar + u) -
        gradEmpiricalArcLoss φ xPos xNeg vStar - empHessianOp φ xPos xNeg vStar u⟫_ℝ =
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          (-Real.cos ⟪vStar + u, φ (xPos i)⟫_ℝ + Real.cos ⟪vStar, φ (xPos i)⟫_ℝ -
            Real.sin ⟪vStar, φ (xPos i)⟫_ℝ *
              (⟪vStar + u, φ (xPos i)⟫_ℝ - ⟪vStar, φ (xPos i)⟫_ℝ)) *
          ⟪s, φ (xPos i)⟫_ℝ +
        (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          (Real.sin ⟪vStar + u, φ (xNeg j)⟫_ℝ - Real.sin ⟪vStar, φ (xNeg j)⟫_ℝ -
            Real.cos ⟪vStar, φ (xNeg j)⟫_ℝ *
              (⟪vStar + u, φ (xNeg j)⟫_ℝ - ⟪vStar, φ (xNeg j)⟫_ℝ)) *
          ⟪s, φ (xNeg j)⟫_ℝ := by
    simp only [gradEmpiricalArcLoss_apply, empHessianOp_apply, inner_sub_right, inner_add_right,
      inner_neg_right, inner_smul_right, inner_sum]
    simp_rw [real_inner_comm u (φ _)]
    rw [show -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.cos ⟪vStar + u, φ (xPos i)⟫_ℝ *
            ⟪s, φ (xPos i)⟫_ℝ) +
          (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.sin ⟪vStar + u, φ (xNeg j)⟫_ℝ *
            ⟪s, φ (xNeg j)⟫_ℝ -
        (-((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.cos ⟪vStar, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ) +
          (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.sin ⟪vStar, φ (xNeg j)⟫_ℝ * ⟪s, φ (xNeg j)⟫_ℝ) -
        ((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin ⟪vStar, φ (xPos i)⟫_ℝ *
            ⟪u, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ +
          (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos ⟪vStar, φ (xNeg j)⟫_ℝ *
            ⟪u, φ (xNeg j)⟫_ℝ * ⟪s, φ (xNeg j)⟫_ℝ) =
      (nPos : ℝ)⁻¹ * (∑ i : Fin nPos, Real.cos ⟪vStar, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ -
          ∑ i : Fin nPos, Real.cos ⟪vStar + u, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ -
          ∑ i : Fin nPos, Real.sin ⟪vStar, φ (xPos i)⟫_ℝ *
            ⟪u, φ (xPos i)⟫_ℝ * ⟪s, φ (xPos i)⟫_ℝ) +
        (nNeg : ℝ)⁻¹ * (∑ j : Fin nNeg, Real.sin ⟪vStar + u, φ (xNeg j)⟫_ℝ *
            ⟪s, φ (xNeg j)⟫_ℝ -
          ∑ j : Fin nNeg, Real.sin ⟪vStar, φ (xNeg j)⟫_ℝ * ⟪s, φ (xNeg j)⟫_ℝ -
          ∑ j : Fin nNeg, Real.cos ⟪vStar, φ (xNeg j)⟫_ℝ *
            ⟪u, φ (xNeg j)⟫_ℝ * ⟪s, φ (xNeg j)⟫_ℝ) by ring]
    congr 1
    · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_add_left]; ring
    · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_add_left]; ring
  have hhess : (Real.pi * ‖s‖ / (4 * r)) * ⟪empHessianOp φ xPos xNeg vStar u, u⟫_ℝ =
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos,
          (Real.pi * ‖s‖ / (4 * r)) * Real.sin ⟪vStar, φ (xPos i)⟫_ℝ *
            ⟪u, φ (xPos i)⟫_ℝ ^ 2 +
        (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg,
          (Real.pi * ‖s‖ / (4 * r)) * Real.cos ⟪vStar, φ (xNeg j)⟫_ℝ *
            ⟪u, φ (xNeg j)⟫_ℝ ^ 2 := by
    simp only [empHessianOp_apply, inner_add_left, inner_smul_left, sum_inner, RCLike.conj_to_real]
    simp_rw [real_inner_comm u (φ _)]
    rw [mul_add]
    congr 1 <;> rw [mul_left_comm (Real.pi * ‖s‖ / (4 * r)), Finset.mul_sum] <;> congr 1 <;>
      refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> ring
  rw [hexpand, hhess]
  refine (abs_add_le _ _).trans ?_
  have habs_inv (n : ℕ) (t : ℝ) : |(n : ℝ)⁻¹ * t| = (n : ℝ)⁻¹ * |t| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  rw [habs_inv, habs_inv]
  refine add_le_add (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity))
    (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity))
  · rw [abs_mul]
    have ht := abs_cos_sub_add_sin_mul_le ⟪vStar, φ (xPos i)⟫_ℝ ⟪vStar + u, φ (xPos i)⟫_ℝ
    rw [inner_add_left, add_sub_cancel_left] at ht ⊢
    have hm := (mul_norm_le_sin_and_cos_of_ball_mem hr.le fun w hw ↦
      (mem_arcFeasibleSet_iff.mp (hball hw)).1 i).1
    have hnorm_le : (1 / 2 : ℝ) * ‖s‖ * ‖φ (xPos i)‖ ≤
        (Real.pi * ‖s‖ / (4 * r)) * Real.sin ⟪vStar, φ (xPos i)⟫_ℝ := by
      have h1 := mul_le_mul_of_nonneg_left hm (div_nonneg (mul_nonneg hpi_pos.le (norm_nonneg s))
        (by positivity : (0 : ℝ) ≤ 4 * r))
      have heq : (Real.pi * ‖s‖ / (4 * r)) * ((2 / Real.pi) * r * ‖φ (xPos i)‖) =
          (1 / 2 : ℝ) * ‖s‖ * ‖φ (xPos i)‖ := by field_simp [hpi_pos.ne', hr.ne']; ring
      linarith [h1, heq]
    calc |-Real.cos (⟪vStar, φ (xPos i)⟫_ℝ + ⟪u, φ (xPos i)⟫_ℝ) +
            Real.cos ⟪vStar, φ (xPos i)⟫_ℝ -
            Real.sin ⟪vStar, φ (xPos i)⟫_ℝ * ⟪u, φ (xPos i)⟫_ℝ| * |⟪s, φ (xPos i)⟫_ℝ|
        ≤ ((1 / 2 : ℝ) * ⟪u, φ (xPos i)⟫_ℝ ^ 2) * (‖s‖ * ‖φ (xPos i)‖) :=
          mul_le_mul ht (abs_real_inner_le_norm s _) (abs_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ) * ‖s‖ * ‖φ (xPos i)‖) * ⟪u, φ (xPos i)⟫_ℝ ^ 2 := by ring
      _ ≤ (Real.pi * ‖s‖ / (4 * r)) * Real.sin ⟪vStar, φ (xPos i)⟫_ℝ *
            ⟪u, φ (xPos i)⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg _)
  · rw [abs_mul]
    have ht := abs_sin_sub_sub_cos_mul_le ⟪vStar, φ (xNeg j)⟫_ℝ ⟪vStar + u, φ (xNeg j)⟫_ℝ
    rw [inner_add_left, add_sub_cancel_left] at ht ⊢
    have hm := (mul_norm_le_sin_and_cos_of_ball_mem hr.le fun w hw ↦
      (mem_arcFeasibleSet_iff.mp (hball hw)).2 j).2
    have hnorm_le : (1 / 2 : ℝ) * ‖s‖ * ‖φ (xNeg j)‖ ≤
        (Real.pi * ‖s‖ / (4 * r)) * Real.cos ⟪vStar, φ (xNeg j)⟫_ℝ := by
      have h1 := mul_le_mul_of_nonneg_left hm (div_nonneg (mul_nonneg hpi_pos.le (norm_nonneg s))
        (by positivity : (0 : ℝ) ≤ 4 * r))
      have heq : (Real.pi * ‖s‖ / (4 * r)) * ((2 / Real.pi) * r * ‖φ (xNeg j)‖) =
          (1 / 2 : ℝ) * ‖s‖ * ‖φ (xNeg j)‖ := by field_simp [hpi_pos.ne', hr.ne']; ring
      linarith [h1, heq]
    calc |Real.sin (⟪vStar, φ (xNeg j)⟫_ℝ + ⟪u, φ (xNeg j)⟫_ℝ) -
            Real.sin ⟪vStar, φ (xNeg j)⟫_ℝ -
            Real.cos ⟪vStar, φ (xNeg j)⟫_ℝ * ⟪u, φ (xNeg j)⟫_ℝ| * |⟪s, φ (xNeg j)⟫_ℝ|
        ≤ ((1 / 2 : ℝ) * ⟪u, φ (xNeg j)⟫_ℝ ^ 2) * (‖s‖ * ‖φ (xNeg j)‖) :=
          mul_le_mul ht (abs_real_inner_le_norm s _) (abs_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ) * ‖s‖ * ‖φ (xNeg j)‖) * ⟪u, φ (xNeg j)⟫_ℝ ^ 2 := by ring
      _ ≤ (Real.pi * ‖s‖ / (4 * r)) * Real.cos ⟪vStar, φ (xNeg j)⟫_ℝ *
            ⟪u, φ (xNeg j)⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg _)

end KktAndCurvature

end Papers.arxiv_2110_09651
