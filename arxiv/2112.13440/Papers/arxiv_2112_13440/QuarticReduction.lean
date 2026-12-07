module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13440.CyclicMomentum
public import Papers.arxiv_2112_13440.QuarticExample

import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quartic Higher-Derivative Lagrangian Cyclic Reduction (Section 4.2, Part II)

Cyclic-coordinate reduction for the `c₁ = 1` symmetry of the quartic Lagrangian
`L = \dot{x}^4 + 3 x^2 \ddot{x}^2` (`varsym.tex:369–386`), transformed Lagrangian `L'`, cyclic
gauge function `F`, equivalent cyclic Lagrangian `\tilde{L}'`, Euler–Lagrange equivalence, primed
conjugate momentum `p' = 3 I_1`, and a joint non-vacuity witness.

## Main declarations

* Coordinate transformation: `Papers.arxiv_2112_13440.quarticCoordX`,
  `Papers.arxiv_2112_13440.quarticCoordT`,
  `Papers.arxiv_2112_13440.contDiffAt_quarticCoordX`,
  `Papers.arxiv_2112_13440.contDiffAt_quarticCoordT`,
  `Papers.arxiv_2112_13440.quarticCoord_generators`.
* Transformed & cyclic Lagrangians: `Papers.arxiv_2112_13440.quarticTransformedLagrangian`,
  `Papers.arxiv_2112_13440.quarticTransformedLagrangian_eq`,
  `Papers.arxiv_2112_13440.quarticPrimedGauge`,
  `Papers.arxiv_2112_13440.quarticCyclicGaugeF`,
  `Papers.arxiv_2112_13440.neg_jetPartial_quarticCyclicGaugeF_eq_primed`,
  `Papers.arxiv_2112_13440.quarticCyclicLagrangian`,
  `Papers.arxiv_2112_13440.quarticCyclicLagrangian_eq_gaugeShift`,
  `Papers.arxiv_2112_13440.isCyclicCoord2_quarticCyclicLagrangian`,
  `Papers.arxiv_2112_13440.eulerLagrange2_quarticCyclicLagrangian_eq_orig`,
  `Papers.arxiv_2112_13440.isEulerLagrange2On_quarticCyclicLagrangian_iff`.
* Cyclic momentum & witness: `Papers.arxiv_2112_13440.quarticCyclicMomentum_eq`,
  `Papers.arxiv_2112_13440.quarticCyclicMomentum_eq_three_mul_quarticIntegral1`,
  `Papers.arxiv_2112_13440.quarticCyclicMomentum_eq_conservedCharge2_transformed`,
  `Papers.arxiv_2112_13440.quarticCyclicMomentum_const`,
  `Papers.arxiv_2112_13440.quartic_nonvacuity_witness`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`,
Section 4.2, lines 369–386): eqs. `(371)` (`t = -1/x'`, `x = t' x'^(-3/2)`), `(375)`
(`G = 3 x^2 \dot{x}^2`), `(379)` (`F`), `(383)` (`\tilde{L}'`), and line 385 (`p'` recovering `I_1`
up to the factor `3` from `conservedCharge2_quarticFamily`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma qr_rpow_half (k : ℤ) {u : ℝ} (hu : 0 < u) :
    u ^ ((k : ℝ) / 2) = Real.sqrt u ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast (u ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul hu.le,
    show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring]

private lemma qr_cdAt_proj0 {M : ℕ} (k : Fin M) {m : WithTop ℕ∞} {K : Fin M → Fin 1 → ℝ}
    {t : ℝ} : ContDiffAt ℝ m (fun p : (Fin M → Fin 1 → ℝ) × ℝ ↦ p.1 k 0) (K, t) :=
  ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp ((ContinuousLinearMap.proj (R := ℝ)
    k).comp (ContinuousLinearMap.fst ℝ (Fin M → Fin 1 → ℝ) ℝ))).contDiff.contDiffAt.of_le le_top

private lemma qr_cdAt_q0 {m : WithTop ℕ∞} {q : Fin 1 → ℝ} {t : ℝ} :
    ContDiffAt ℝ m (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 0) (q, t) :=
  ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).contDiff.contDiffAt.of_le le_top

private lemma qr_cdAt_curve1D_iff {m : WithTop ℕ∞} {x : ℝ → ℝ} {t : ℝ} :
    ContDiffAt ℝ m (curve1D x) t ↔ ContDiffAt ℝ m x t :=
  ⟨fun h ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt.comp
    t h).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (curve1D_apply x s 0).symm),
    contDiffAt_curve1D⟩

private lemma qr_hd_iter {k m : ℕ} {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t)
    (hm : k + 1 ≤ m) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_of_contDiffAt (hf.of_le (by exact_mod_cast hm))).hasDerivAt

private lemma qr_hd_deriv {m : ℕ} {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t)
    (hm : 2 ≤ m) : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using qr_hd_iter (k := 1) hf hm

private lemma qr_hd0 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 1 f t) :
    HasDerivAt f (deriv f t) t := (hf.differentiableAt one_ne_zero).hasDerivAt

private lemma qr_deriv_curve1D_zero {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 1 f t) :
    deriv (curve1D f) t 0 = deriv f t := by
  have hd : HasDerivAt (curve1D f) (fun _ : Fin 1 ↦ deriv f t) t :=
    (hasDerivAt_pi.2 fun _ : Fin 1 ↦ qr_hd0 hf).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ funext fun i ↦ curve1D_apply f s i)
  exact congrFun hd.deriv 0

private lemma qr_hd_pow (k : ℕ) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ k) ((k : ℝ) * f t ^ (k - 1) * f') t :=
  ((hasDerivAt_pow k (f t)).comp t hf).congr_deriv (by ring)

/-! ### 1. Coordinate Transformation (`varsym.tex:371`) -/
section CoordTransform

/-- Transformed spatial coordinate `x(x', t') = t' x' ^ (-3/2)` (`varsym.tex:371`). -/
noncomputable def quarticCoordX (q' : Fin 1 → ℝ) (t' : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ t' * (q' 0) ^ (-(3 / 2 : ℝ))

/-- Definitional unfolding of `quarticCoordX`. -/
theorem quarticCoordX_def :
    quarticCoordX = fun (q' : Fin 1 → ℝ) (t' : ℝ) (_ : Fin 1) ↦ t' * (q' 0) ^ (-(3 / 2 : ℝ)) :=
  (rfl)

/-- Pointwise evaluation of `quarticCoordX`. -/
@[simp] theorem quarticCoordX_apply (q' : Fin 1 → ℝ) (t' : ℝ) (i : Fin 1) :
    quarticCoordX q' t' i = t' * (q' 0) ^ (-(3 / 2 : ℝ)) := (rfl)

/-- Transformed time coordinate `t(x', t') = -1 / x'` (`varsym.tex:371`). -/
noncomputable def quarticCoordT (q' : Fin 1 → ℝ) (_ : ℝ) : ℝ := -1 / q' 0

/-- Definitional unfolding of `quarticCoordT`. -/
theorem quarticCoordT_def : quarticCoordT = fun (q' : Fin 1 → ℝ) (_ : ℝ) ↦ -1 / q' 0 := (rfl)

/-- Pointwise evaluation of `quarticCoordT`. -/
@[simp] theorem quarticCoordT_apply (q' : Fin 1 → ℝ) (t' : ℝ) :
    quarticCoordT q' t' = -1 / q' 0 := (rfl)

/-- Smoothness of `Function.uncurry quarticCoordX` away from `q' 0 = 0`. -/
theorem contDiffAt_quarticCoordX {m : WithTop ℕ∞} {q' : Fin 1 → ℝ} {t' : ℝ} (hq' : q' 0 ≠ 0) :
    ContDiffAt ℝ m (Function.uncurry quarticCoordX) (q', t') :=
  contDiffAt_pi.2 fun _ ↦ contDiffAt_snd.mul ((qr_cdAt_q0 (m := m)).rpow_const_of_ne hq')

/-- Smoothness of `Function.uncurry quarticCoordT` away from `q' 0 = 0`. -/
theorem contDiffAt_quarticCoordT {m : WithTop ℕ∞} {q' : Fin 1 → ℝ} {t' : ℝ} (hq' : q' 0 ≠ 0) :
    ContDiffAt ℝ m (Function.uncurry quarticCoordT) (q', t') := by
  simp only [Function.uncurry_def, quarticCoordT_apply]
  exact contDiffAt_const.div qr_cdAt_q0 hq'

/-- Spatial partial derivative `∂x/∂x'` away from `q' 0 = 0`. -/
theorem spacePartial_quarticCoordX {q' : Fin 1 → ℝ} (hq' : q' 0 ≠ 0) (t' : ℝ) :
    spacePartial (fun q s ↦ quarticCoordX q s 0) 0 q' t' =
      -(3 / 2 : ℝ) * t' * (q' 0) ^ (-(5 / 2 : ℝ)) := by
  rw [spacePartial_def, show (fun v ↦ quarticCoordX (Function.update q' 0 v) t' 0) =
    fun v ↦ t' * v ^ (-(3 / 2 : ℝ)) from funext fun v ↦ by simp]
  exact (((Real.hasDerivAt_rpow_const (Or.inl hq')).const_mul t').congr_deriv (by
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)).deriv

/-- Spatial partial derivative `∂t/∂x' = 1 / x'^2` away from `q' 0 = 0`. -/
theorem spacePartial_quarticCoordT {q' : Fin 1 → ℝ} (hq' : q' 0 ≠ 0) (t' : ℝ) :
    spacePartial quarticCoordT 0 q' t' = 1 / q' 0 ^ 2 := by
  rw [spacePartial_def, show (fun v ↦ quarticCoordT (Function.update q' 0 v) t') =
    fun v ↦ -1 / v from funext fun v ↦ by simp]
  exact (((hasDerivAt_const (q' 0) (-1 : ℝ)).fun_div (hasDerivAt_id' (q' 0)) hq').congr_deriv
    (by field_simp [hq']; ring)).deriv

/-- Infinitesimal generator verification on `0 < q' 0`: `∂x/∂x' = η` and `∂t/∂x' = ζ` (`c₁ = 1`).
-/
theorem quarticCoord_generators {q' : Fin 1 → ℝ} (hq' : 0 < q' 0) (t' : ℝ) :
    (fun i : Fin 1 ↦ spacePartial (fun q s ↦ quarticCoordX q s i) 0 q' t') =
        quarticEta 1 0 0 0 0 0 (quarticCoordX q' t') (quarticCoordT q' t') ∧
      spacePartial quarticCoordT 0 q' t' =
        quarticZeta 1 0 0 (quarticCoordX q' t') (quarticCoordT q' t') := by
  refine ⟨funext fun i ↦ ?_, by
    rw [spacePartial_quarticCoordT hq'.ne', quarticZeta_apply]; simp; ring⟩
  fin_cases i; dsimp; rw [spacePartial_quarticCoordX hq'.ne', quarticEta_apply, quarticCoordX_apply,
    quarticCoordT_apply, show -(5 / 2 : ℝ) = ((-5 : ℤ) : ℝ) / 2 by norm_num,
    show -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) / 2 by norm_num, qr_rpow_half (-5) hq',
    qr_rpow_half (-3) hq', show (-1 / q' 0 : ℝ) = -1 / Real.sqrt (q' 0) ^ 2 by
      rw [Real.sq_sqrt hq'.le]]
  have hs : Real.sqrt (q' 0) ≠ 0 := (Real.sqrt_pos.mpr hq').ne'
  simp only [zero_mul, add_zero, zero_div, zpow_neg, zpow_ofNat]
  field_simp [hs]; ring

/-- Total `t'`-derivative `dt/dt' = x'̇ / x'^2` away from `q' 0 = 0`. -/
theorem quartic_coordTimeDeriv {q' v' : Fin 1 → ℝ} (hq' : q' 0 ≠ 0) (t' : ℝ) :
    coordTimeDeriv quarticCoordT q' v' t' = v' 0 / q' 0 ^ 2 := by
  rw [coordTimeDeriv_def, Fin.sum_univ_one, spacePartial_quarticCoordT hq',
    show deriv (fun s ↦ quarticCoordT q' s) t' = 0 from by simp [quarticCoordT]]; ring

/-- Transformed first velocity `dx/dt = √x'/x'̇ - (3/2) t'/√x'` on `0 < K' 0 0`, `K' 1 0 ≠ 0`. -/
theorem quartic_coordVel1 {K' : Fin 2 → Fin 1 → ℝ} (hK0 : 0 < K' 0 0) (hK1 : K' 1 0 ≠ 0)
    (t' : ℝ) : coordVel1 quarticCoordX quarticCoordT K' t' 0 =
      Real.sqrt (K' 0 0) / K' 1 0 - (3 / 2 : ℝ) * t' / Real.sqrt (K' 0 0) := by
  have hd_t : deriv (fun r ↦ quarticCoordX (K' 0) r 0) t' = K' 0 0 ^ (-(3 / 2 : ℝ)) := by
    rw [show (fun r ↦ quarticCoordX (K' 0) r 0) = fun r ↦ r * K' 0 0 ^ (-(3 / 2 : ℝ)) from
      funext fun r ↦ quarticCoordX_apply (K' 0) r 0]
    exact ((hasDerivAt_id' t').mul_const _).deriv.trans (one_mul _)
  rw [coordVel1_apply, coordSpaceDeriv_def, Fin.sum_univ_one, hd_t,
    spacePartial_quarticCoordX hK0.ne', quartic_coordTimeDeriv hK0.ne',
    show -(5 / 2 : ℝ) = ((-5 : ℤ) : ℝ) / 2 by norm_num,
    show -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) / 2 by norm_num, qr_rpow_half (-5) hK0,
    qr_rpow_half (-3) hK0, show K' 0 0 ^ 2 = Real.sqrt (K' 0 0) ^ 4 by
      nth_rw 1 [← Real.sq_sqrt hK0.le]; ring]
  have hs : Real.sqrt (K' 0 0) ≠ 0 := (Real.sqrt_pos.mpr hK0).ne'
  simp only [zpow_neg, zpow_ofNat]; field_simp [hs, hK1]; ring

/-- Transformed second derivative `d²x/dt²` on `0 < J' 0 0`, `J' 1 0 ≠ 0`. -/
theorem quartic_coordAcc {J' : Fin 3 → Fin 1 → ℝ} (hJ0 : 0 < J' 0 0) (hJ1 : J' 1 0 ≠ 0)
    (t' : ℝ) : coordAcc quarticCoordX quarticCoordT J' t' 0 =
      -(Real.sqrt (J' 0 0) ^ 3 / J' 1 0) + (3 / 4 : ℝ) * t' * Real.sqrt (J' 0 0) -
        Real.sqrt (J' 0 0) ^ 5 * J' 2 0 / J' 1 0 ^ 3 := by
  let V : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ := fun K u ↦ coordVel1 quarticCoordX quarticCoordT K u 0
  let K' := jetTrunc 2 J'
  have hs : Real.sqrt (J' 0 0) ≠ 0 := (Real.sqrt_pos.mpr hJ0).ne'
  have hK0 : K' 0 0 = J' 0 0 := jetTrunc_apply 2 J' 0 0
  have hK1 : K' 1 0 = J' 1 0 := jetTrunc_apply 2 J' 1 0
  have hT : timePartial V K' t' = -(3 / 2 : ℝ) / Real.sqrt (J' 0 0) := by
    rw [timePartial_def, show (fun s ↦ V K' s) = fun s ↦ Real.sqrt (J' 0 0) / J' 1 0 -
      (3 / 2 : ℝ) * s / Real.sqrt (J' 0 0) from funext fun s ↦ by
        simpa [V, hK0, hK1] using quartic_coordVel1 (K' := K') (by simpa [hK0] using hJ0)
          (by simpa [hK1] using hJ1) s]
    exact (((hasDerivAt_const t' _).sub (((hasDerivAt_id' t').const_mul _).div_const _)).congr_deriv
      (by ring)).deriv
  have hjp0 : jetPartial V 0 0 K' t' =
      1 / (2 * Real.sqrt (J' 0 0) * J' 1 0) + (3 / 4 : ℝ) * t' / Real.sqrt (J' 0 0) ^ 3 := by
    have hev : (fun v ↦ V (patchJet K' 0 0 v) t') =ᶠ[𝓝 (J' 0 0)] fun v ↦
        Real.sqrt v / J' 1 0 - (3 / 2 : ℝ) * t' / Real.sqrt v := by
      filter_upwards [isOpen_Ioi.mem_nhds (hJ0 : J' 0 0 ∈ Set.Ioi 0)] with v (hv : 0 < v)
      simpa [V, patchJet_apply, hK1] using quartic_coordVel1 (K' := patchJet K' 0 0 v)
        (by simpa [patchJet_apply] using hv) (by simpa [patchJet_apply, hK1] using hJ1) t'
    have hsq := Real.hasDerivAt_sqrt hJ0.ne'
    have hd := (hsq.div_const (J' 1 0)).fun_sub ((hasDerivAt_const (J' 0 0) ((3 / 2 : ℝ) *
      t')).fun_div hsq hs)
    rw [jetPartial_def, hK0, hev.deriv_eq, hd.deriv]; field_simp [hs, hJ1]; ring
  have hjp1 : jetPartial V 1 0 K' t' = -Real.sqrt (J' 0 0) / J' 1 0 ^ 2 := by
    have hev : (fun v ↦ V (patchJet K' 1 0 v) t') =ᶠ[𝓝 (J' 1 0)] fun v ↦
        Real.sqrt (J' 0 0) / v - (3 / 2 : ℝ) * t' / Real.sqrt (J' 0 0) := by
      filter_upwards [isOpen_ne.mem_nhds (hJ1 : J' 1 0 ∈ {v : ℝ | v ≠ 0})] with v (hv : v ≠ 0)
      simpa [V, patchJet_apply, hK0] using quartic_coordVel1 (K' := patchJet K' 1 0 v)
        (by simpa [patchJet_apply, hK0] using hJ0) (by simpa [patchJet_apply] using hv) t'
    have hd := ((hasDerivAt_const (J' 1 0) (Real.sqrt (J' 0 0))).fun_div
      (hasDerivAt_id' (J' 1 0)) hJ1).sub_const ((3 / 2 : ℝ) * t' / Real.sqrt (J' 0 0))
    rw [jetPartial_def, hK1, hev.deriv_eq]; exact hd.deriv.trans (by ring)
  rw [coordAcc_apply, quartic_coordTimeDeriv hJ0.ne', totalDeriv1_def, Fin.sum_univ_one,
    Fin.sum_univ_one]
  change (timePartial V K' t' + jetPartial V 0 0 K' t' * J' 1 0 + jetPartial V 1 0 K' t' * J' 2
    0) / _ = _
  rw [hT, hjp0, hjp1, show J' 0 0 ^ 2 = Real.sqrt (J' 0 0) ^ 4 by
    nth_rw 1 [← Real.sq_sqrt hJ0.le]; ring]
  field_simp [hs, hJ1]; ring

end CoordTransform

/-! ### 2. Transformed & Cyclic Lagrangians, Gauge `F` (`varsym.tex:375–385`) -/
section QuarticCyclic

/-- Transformed second-order Lagrangian `L'` under `(quarticCoordX, quarticCoordT)`. -/
noncomputable def quarticTransformedLagrangian : (Fin 3 → Fin 1 → ℝ) → ℝ → ℝ :=
  transformedLagrangian2 quarticLagrangian quarticCoordX quarticCoordT

/-- Definitional unfolding of `quarticTransformedLagrangian`. -/
theorem quarticTransformedLagrangian_def : quarticTransformedLagrangian =
    transformedLagrangian2 quarticLagrangian quarticCoordX quarticCoordT := (rfl)

/-- Rational closed form for `quarticTransformedLagrangian` on `0 < J' 0 0`, `J' 1 0 ≠ 0`. -/
theorem quarticTransformedLagrangian_eq {J' : Fin 3 → Fin 1 → ℝ} {t' : ℝ}
    (hJ0 : 0 < J' 0 0) (hJ1 : J' 1 0 ≠ 0) :
    quarticTransformedLagrangian J' t' =
      (27 * t' ^ 4 * J' 1 0 ^ 6 - 72 * t' ^ 3 * J' 1 0 ^ 5 * J' 0 0 -
        18 * t' ^ 3 * J' 1 0 ^ 3 * J' 2 0 * J' 0 0 ^ 2 +
        66 * t' ^ 2 * J' 1 0 ^ 4 * J' 0 0 ^ 2 +
        24 * t' ^ 2 * J' 1 0 ^ 2 * J' 2 0 * J' 0 0 ^ 3 +
        12 * t' ^ 2 * J' 2 0 ^ 2 * J' 0 0 ^ 4 -
        24 * t' * J' 1 0 ^ 3 * J' 0 0 ^ 3 + 4 * J' 1 0 ^ 2 * J' 0 0 ^ 4) /
        (4 * J' 1 0 ^ 5 * J' 0 0 ^ 4) := by
  have hs : Real.sqrt (J' 0 0) ≠ 0 := (Real.sqrt_pos.mpr hJ0).ne'
  rw [quarticTransformedLagrangian_def, transformedLagrangian2_def, quarticLagrangian_apply,
    coordJet2_zero, coordJet2_one, coordJet2_two, quartic_coordTimeDeriv hJ0.ne',
    quartic_coordVel1 (by simp [jetTrunc_apply, hJ0]) (by simp [jetTrunc_apply, hJ1]),
    quartic_coordAcc hJ0 hJ1, quarticCoordX_apply,
    show -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) / 2 by norm_num, qr_rpow_half (-3) hJ0]
  simp only [jetTrunc_apply, Fin.castSucc_zero, Fin.castSucc_one, zpow_neg, zpow_ofNat]
  set s := Real.sqrt (J' 0 0)
  have hJ0_sq : J' 0 0 = s ^ 2 := (Real.sq_sqrt hJ0.le).symm
  rw [hJ0_sq]; field_simp [hs, hJ1]; ring

/-- Smoothness of `Function.uncurry quarticTransformedLagrangian` on `0 < J' 0 0`, `J' 1 0 ≠ 0`. -/
theorem contDiffAt_quarticTransformedLagrangian {m : ℕ} {J' : Fin 3 → Fin 1 → ℝ} {t' : ℝ}
    (hJ0 : 0 < J' 0 0) (hJ1 : J' 1 0 ≠ 0) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry quarticTransformedLagrangian) (J', t') := by
  have hτ : coordTimeDeriv quarticCoordT (J' 0) (J' 1) t' ≠ 0 := by
    rw [quartic_coordTimeDeriv hJ0.ne']; exact div_ne_zero hJ1 (pow_ne_zero 2 hJ0.ne')
  have h1 := contDiffAt_coordJet2 (m := m) (J' := J') (u := t')
    (contDiffAt_quarticCoordX hJ0.ne') (contDiffAt_quarticCoordT hJ0.ne') hτ
  change ContDiffAt ℝ (m : WithTop ℕ∞)
    (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ coordJet2 quarticCoordX quarticCoordT p.1 p.2) (J', t')
    at h1
  have h2 : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ quarticCoordT (p.1 0) p.2) (J', t') := by
    change ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ (-1 : ℝ) / p.1 0 0) (J', t')
    exact contDiffAt_const.div ((contDiff_jetProj_coord 3 1 0 0).contDiffAt.of_le le_top) hJ0.ne'
  have h3 := contDiffAt_coordTimeDeriv3 (m := m) (J' := J') (u := t')
    (contDiffAt_quarticCoordT hJ0.ne')
  have hL : ContDiffAt ℝ (m : WithTop ℕ∞) (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦
      quarticLagrangian (coordJet2 quarticCoordX quarticCoordT p.1 p.2)
        (quarticCoordT (p.1 0) p.2)) (J', t') := by
    change ContDiffAt ℝ (m : WithTop ℕ∞)
      (Function.uncurry quarticLagrangian ∘ fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦
        (coordJet2 quarticCoordX quarticCoordT p.1 p.2, quarticCoordT (p.1 0) p.2)) (J', t')
    exact ((contDiff_quarticLagrangian.contDiffAt (x := (coordJet2 quarticCoordX quarticCoordT
      J' t', quarticCoordT (J' 0) t'))).of_le le_top).comp (J', t') (h1.prodMk h2)
  simpa only [Function.uncurry_def, quarticTransformedLagrangian_def, transformedLagrangian2_def]
    using hL.mul h3

/-- Old-coordinate gauge `G = 3 x^2 ẋ^2` (`varsym.tex:375`) pulled back to primed 1-jets. -/
noncomputable def quarticPrimedGauge (K' : Fin 2 → Fin 1 → ℝ) (t' : ℝ) : ℝ :=
  quarticGauge 1 0 0 0 0
    ![quarticCoordX (K' 0) t', coordVel1 quarticCoordX quarticCoordT K' t']
    (quarticCoordT (K' 0) t')

/-- Definitional unfolding of `quarticPrimedGauge`. -/
theorem quarticPrimedGauge_def : quarticPrimedGauge = fun K' t' ↦ quarticGauge 1 0 0 0 0
    ![quarticCoordX (K' 0) t', coordVel1 quarticCoordX quarticCoordT K' t']
    (quarticCoordT (K' 0) t') := (rfl)

/-- Rational closed form for `quarticPrimedGauge` on `0 < K' 0 0`, `K' 1 0 ≠ 0`. -/
theorem quarticPrimedGauge_eq {K' : Fin 2 → Fin 1 → ℝ} {t' : ℝ}
    (hK0 : 0 < K' 0 0) (hK1 : K' 1 0 ≠ 0) :
    quarticPrimedGauge K' t' = 3 * t' ^ 2 / (K' 1 0 ^ 2 * K' 0 0 ^ 2) -
      9 * t' ^ 3 / (K' 1 0 * K' 0 0 ^ 3) + (27 / 4 : ℝ) * t' ^ 4 / K' 0 0 ^ 4 := by
  have hs : Real.sqrt (K' 0 0) ≠ 0 := (Real.sqrt_pos.mpr hK0).ne'
  rw [quarticPrimedGauge_def]; dsimp only; rw [quarticGauge_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, quarticCoordX_apply,
    quartic_coordVel1 hK0 hK1, show -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) / 2 by norm_num,
    qr_rpow_half (-3) hK0, zpow_neg, zpow_ofNat]
  conv_rhs => rw [show K' 0 0 = Real.sqrt (K' 0 0) ^ 2 from (Real.sq_sqrt hK0.le).symm]
  field_simp [hs, hK1]; ring

/-- Cyclic gauge function `F(x', x'̇; t')` (`varsym.tex:379`). -/
noncomputable def quarticCyclicGaugeF (K' : Fin 2 → Fin 1 → ℝ) (t' : ℝ) : ℝ :=
  3 * t' ^ 2 / (K' 1 0 ^ 2 * K' 0 0) - (9 / 2 : ℝ) * t' ^ 3 / (K' 1 0 * K' 0 0 ^ 2) +
    (9 / 4 : ℝ) * t' ^ 4 / K' 0 0 ^ 3

/-- Definitional unfolding of `quarticCyclicGaugeF`. -/
theorem quarticCyclicGaugeF_def : quarticCyclicGaugeF = fun K' t' ↦
    3 * t' ^ 2 / (K' 1 0 ^ 2 * K' 0 0) - (9 / 2 : ℝ) * t' ^ 3 / (K' 1 0 * K' 0 0 ^ 2) +
      (9 / 4 : ℝ) * t' ^ 4 / K' 0 0 ^ 3 := (rfl)

/-- Pointwise evaluation of `quarticCyclicGaugeF`. -/
@[simp] theorem quarticCyclicGaugeF_apply (K' : Fin 2 → Fin 1 → ℝ) (t' : ℝ) :
    quarticCyclicGaugeF K' t' = 3 * t' ^ 2 / (K' 1 0 ^ 2 * K' 0 0) -
      (9 / 2 : ℝ) * t' ^ 3 / (K' 1 0 * K' 0 0 ^ 2) + (9 / 4 : ℝ) * t' ^ 4 / K' 0 0 ^ 3 := (rfl)

/-- Smoothness of `Function.uncurry quarticCyclicGaugeF` away from `K' 0 0 = 0`, `K' 1 0 = 0`. -/
theorem contDiffAt_quarticCyclicGaugeF {m : WithTop ℕ∞} {K' : Fin 2 → Fin 1 → ℝ} {t' : ℝ}
    (hK0 : K' 0 0 ≠ 0) (hK1 : K' 1 0 ≠ 0) :
    ContDiffAt ℝ m (Function.uncurry quarticCyclicGaugeF) (K', t') := by
  have hk0 := qr_cdAt_proj0 (0 : Fin 2) (m := m) (K := K') (t := t')
  have hk1 := qr_cdAt_proj0 (1 : Fin 2) (m := m) (K := K') (t := t')
  have ht0 : ContDiffAt ℝ m (fun p : (Fin 2 → Fin 1 → ℝ) × ℝ ↦ p.2) (K', t') := contDiffAt_snd
  simp only [Function.uncurry_def, quarticCyclicGaugeF_apply]
  fun_prop (disch := first | exact mul_ne_zero (pow_ne_zero 2 hK1) hK0 |
    exact mul_ne_zero hK1 (pow_ne_zero 2 hK0) | exact pow_ne_zero 3 hK0)

/-- Spatial partial `∂F/∂x'` away from `K' 0 0 = 0`, `K' 1 0 = 0`. -/
theorem jetPartial_quarticCyclicGaugeF_zero {K' : Fin 2 → Fin 1 → ℝ} {t' : ℝ}
    (hK0 : K' 0 0 ≠ 0) (hK1 : K' 1 0 ≠ 0) :
    jetPartial quarticCyclicGaugeF 0 0 K' t' = -3 * t' ^ 2 / (K' 1 0 ^ 2 * K' 0 0 ^ 2) +
      9 * t' ^ 3 / (K' 1 0 * K' 0 0 ^ 3) - (27 / 4 : ℝ) * t' ^ 4 / K' 0 0 ^ 4 := by
  rw [jetPartial_def, show (fun v ↦ quarticCyclicGaugeF (patchJet K' 0 0 v) t') = fun v ↦
      3 * t' ^ 2 / (K' 1 0 ^ 2 * v) - (9 / 2 : ℝ) * t' ^ 3 / (K' 1 0 * v ^ 2) +
        (9 / 4 : ℝ) * t' ^ 4 / v ^ 3 from funext fun v ↦ by simp [patchJet_apply]]
  have d1 := (hasDerivAt_const (K' 0 0) (3 * t' ^ 2)).fun_div
    ((hasDerivAt_id' (K' 0 0)).const_mul (K' 1 0 ^ 2)) (mul_ne_zero (pow_ne_zero 2 hK1) hK0)
  have d2 := (hasDerivAt_const (K' 0 0) ((9 / 2 : ℝ) * t' ^ 3)).fun_div
    ((hasDerivAt_pow 2 (K' 0 0)).const_mul (K' 1 0)) (mul_ne_zero hK1 (pow_ne_zero 2 hK0))
  have d3 := (hasDerivAt_const (K' 0 0) ((9 / 4 : ℝ) * t' ^ 4)).fun_div
    (hasDerivAt_pow 3 (K' 0 0)) (pow_ne_zero 3 hK0)
  exact (((d1.fun_sub d2).fun_add d3).congr_deriv (by field_simp [hK0, hK1]; ring)).deriv

/-- Velocity partial `∂F/∂x'̇` away from `K' 0 0 = 0`, `K' 1 0 = 0`. -/
theorem jetPartial_quarticCyclicGaugeF_one {K' : Fin 2 → Fin 1 → ℝ} {t' : ℝ}
    (hK0 : K' 0 0 ≠ 0) (hK1 : K' 1 0 ≠ 0) :
    jetPartial quarticCyclicGaugeF 1 0 K' t' =
      -6 * t' ^ 2 / (K' 1 0 ^ 3 * K' 0 0) + (9 / 2 : ℝ) * t' ^ 3 / (K' 1 0 ^ 2 * K' 0 0 ^ 2) := by
  rw [jetPartial_def, show (fun v ↦ quarticCyclicGaugeF (patchJet K' 1 0 v) t') = fun v ↦
      3 * t' ^ 2 / (v ^ 2 * K' 0 0) - (9 / 2 : ℝ) * t' ^ 3 / (v * K' 0 0 ^ 2) +
        (9 / 4 : ℝ) * t' ^ 4 / K' 0 0 ^ 3 from funext fun v ↦ by simp [patchJet_apply]]
  have d1 := (hasDerivAt_const (K' 1 0) (3 * t' ^ 2)).fun_div
    ((hasDerivAt_pow 2 (K' 1 0)).mul_const (K' 0 0)) (mul_ne_zero (pow_ne_zero 2 hK1) hK0)
  have d2 := (hasDerivAt_const (K' 1 0) ((9 / 2 : ℝ) * t' ^ 3)).fun_div
    ((hasDerivAt_id' (K' 1 0)).mul_const (K' 0 0 ^ 2)) (mul_ne_zero hK1 (pow_ne_zero 2 hK0))
  exact (((d1.fun_sub d2).add_const _).congr_deriv (by field_simp [hK0, hK1]; ring)).deriv

/-- Time partial `∂F/∂t'` away from `K' 0 0 = 0`, `K' 1 0 = 0`. -/
theorem timePartial_quarticCyclicGaugeF (K' : Fin 2 → Fin 1 → ℝ) (t' : ℝ) :
    timePartial quarticCyclicGaugeF K' t' = 6 * t' / (K' 1 0 ^ 2 * K' 0 0) -
      (27 / 2 : ℝ) * t' ^ 2 / (K' 1 0 * K' 0 0 ^ 2) + 9 * t' ^ 3 / K' 0 0 ^ 3 := by
  rw [timePartial_def]
  have d1 := ((hasDerivAt_pow 2 t').const_mul 3).div_const (K' 1 0 ^ 2 * K' 0 0)
  have d2 := ((hasDerivAt_pow 3 t').const_mul (9 / 2 : ℝ)).div_const (K' 1 0 * K' 0 0 ^ 2)
  have d3 := ((hasDerivAt_pow 4 t').const_mul (9 / 4 : ℝ)).div_const (K' 0 0 ^ 3)
  exact (((d1.fun_sub d2).fun_add d3).congr_deriv (by ring)).deriv

/-- Cyclic gauge PDE verification: `-∂F/∂x' = G'` on `0 < K' 0 0`, `K' 1 0 ≠ 0`. -/
theorem neg_jetPartial_quarticCyclicGaugeF_eq_primed {K' : Fin 2 → Fin 1 → ℝ} {t' : ℝ}
    (hK0 : 0 < K' 0 0) (hK1 : K' 1 0 ≠ 0) :
    -jetPartial quarticCyclicGaugeF 0 0 K' t' = quarticPrimedGauge K' t' := by
  rw [jetPartial_quarticCyclicGaugeF_zero hK0.ne' hK1, quarticPrimedGauge_eq hK0 hK1]; ring

/-- Cyclic gauge PDE along a pushed-forward `C¹` curve: `-∂F/∂x' = G(x, ẋ, t)`. -/
theorem neg_jetPartial_quarticCyclicGaugeF_eq_quarticGauge {x' x : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 1 x' t') (hx'pos : 0 < x' t') (hx'd : deriv x' t' ≠ 0)
    (hx : ContDiffAt ℝ 1 x (quarticCoordT (curve1D x' t') t'))
    (hcomp : ∀ᶠ r in 𝓝 t', x (quarticCoordT (curve1D x' r) r) =
      quarticCoordX (curve1D x' r) r 0) :
    -jetPartial quarticCyclicGaugeF 0 0 (jetTrunc 2 (jetVec 2 (curve1D x') t')) t' =
      quarticGauge 1 0 0 0 0
        (jetTrunc 2 (jetVec 2 (curve1D x) (quarticCoordT (curve1D x' t') t')))
        (quarticCoordT (curve1D x' t') t') := by
  have ht1 := contDiffAt_quarticCoordT (m := 1) (q' := curve1D x' t') (t' := t')
    (by simpa [curve1D_apply] using hx'pos.ne')
  have hx1 := contDiffAt_quarticCoordX (m := 1) (q' := curve1D x' t') (t' := t')
    (by simpa [curve1D_apply] using hx'pos.ne')
  have hdt := hasDerivAt_time_coord ht1 (contDiffAt_curve1D hx')
  have hdx := hasDerivAt_space_coord hx1 (contDiffAt_curve1D hx') 0
  have hx_t : ContDiffAt ℝ 1 x (quarticCoordT (curve1D x' t') t') := by
    simpa [quarticCoordT_apply] using hx
  have hd_x : HasDerivAt (fun r ↦ quarticCoordX (curve1D x' r) r 0)
      (deriv x (quarticCoordT (curve1D x' t') t') *
        coordTimeDeriv quarticCoordT (curve1D x' t') (deriv (curve1D x') t') t') t' :=
    ((qr_hd0 hx_t).comp (h := fun r ↦ quarticCoordT (curve1D x' r) r) t'
      hdt).congr_of_eventuallyEq (hcomp.mono fun _ h ↦ h.symm)
  have hdx_val : deriv x (quarticCoordT (curve1D x' t') t') =
      coordVel1 quarticCoordX quarticCoordT (jetTrunc 2 (jetVec 2 (curve1D x') t')) t' 0 := by
    have hτ : coordTimeDeriv quarticCoordT (curve1D x' t') (deriv (curve1D x') t') t' ≠ 0 := by
      rw [quartic_coordTimeDeriv (by simpa [curve1D_apply] using hx'pos.ne')]
      exact div_ne_zero (by rw [qr_deriv_curve1D_zero (hx'.of_le (by norm_num))]; exact hx'd)
        (pow_ne_zero 2 (by simpa [curve1D_apply] using hx'pos.ne'))
    have huniq := hd_x.unique hdx
    rw [coordSpaceDeriv_eq_coordTimeDeriv] at huniq
    rw [coordVel1_apply, coordSpaceDeriv_eq_coordTimeDeriv, jetTrunc_zero, jetTrunc_one,
      jetVec_zero, jetVec_one (contDiffAt_curve1D hx' |>.differentiableAt one_ne_zero)]
    exact eq_div_of_mul_eq hτ huniq
  have hx_cd1 : ContDiffAt ℝ 1 (curve1D x) (quarticCoordT (curve1D x' t') t') :=
    contDiffAt_curve1D hx_t
  rw [neg_jetPartial_quarticCyclicGaugeF_eq_primed (by simp [hx'pos])
    (by simp [jetTrunc_apply, jetVec_apply, curve1D_apply, iteratedDeriv_one, hx'd]),
    quarticPrimedGauge_def]; dsimp only; rw [quarticGauge_apply, quarticGauge_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, jetTrunc_zero, jetTrunc_one,
    jetVec_zero, jetVec_one (hx_cd1.differentiableAt one_ne_zero)]
  rw [show deriv (curve1D x) (quarticCoordT (curve1D x' t') t') 0 =
      deriv x (quarticCoordT (curve1D x' t') t') from qr_deriv_curve1D_zero hx_t,
    hdx_val, show curve1D x (quarticCoordT (curve1D x' t') t') 0 =
      quarticCoordX (curve1D x' t') t' 0 from
      (curve1D_apply _ _ _).trans (mem_of_mem_nhds hcomp)]

/-- Equivalent cyclic Lagrangian `\tilde{L}' = 3 x'̈² t'² / x'̇⁵ + 1 / x'̇³` (`varsym.tex:383`). -/
noncomputable def quarticCyclicLagrangian (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) : ℝ :=
  3 * J' 2 0 ^ 2 * t' ^ 2 / J' 1 0 ^ 5 + 1 / J' 1 0 ^ 3

/-- Definitional unfolding of `quarticCyclicLagrangian`. -/
theorem quarticCyclicLagrangian_def : quarticCyclicLagrangian =
    fun (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) ↦
      3 * J' 2 0 ^ 2 * t' ^ 2 / J' 1 0 ^ 5 + 1 / J' 1 0 ^ 3 := (rfl)

/-- Pointwise evaluation of `quarticCyclicLagrangian`. -/
@[simp] theorem quarticCyclicLagrangian_apply (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) :
    quarticCyclicLagrangian J' t' =
      3 * J' 2 0 ^ 2 * t' ^ 2 / J' 1 0 ^ 5 + 1 / J' 1 0 ^ 3 := (rfl)

/-- Smoothness of `Function.uncurry quarticCyclicLagrangian` away from `J' 1 0 = 0`. -/
theorem contDiffAt_quarticCyclicLagrangian {m : WithTop ℕ∞} {J' : Fin 3 → Fin 1 → ℝ} {t' : ℝ}
    (hJ1 : J' 1 0 ≠ 0) :
    ContDiffAt ℝ m (Function.uncurry quarticCyclicLagrangian) (J', t') := by
  have hj1 := qr_cdAt_proj0 (1 : Fin 3) (m := m) (K := J') (t := t')
  have hj2 := qr_cdAt_proj0 (2 : Fin 3) (m := m) (K := J') (t := t')
  have ht0 : ContDiffAt ℝ m (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ p.2) (J', t') := contDiffAt_snd
  simp only [Function.uncurry_def, quarticCyclicLagrangian_apply]
  fun_prop (disch := first | exact pow_ne_zero 5 hJ1 | exact pow_ne_zero 3 hJ1)

/-- Cyclic check: `∂\tilde{L}'/∂x' = 0` everywhere on jet space. -/
@[simp] theorem jetPartial_quarticCyclicLagrangian_zero (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) :
    jetPartial quarticCyclicLagrangian 0 0 J' t' = 0 := by simp [jetPartial_def, patchJet_apply]

/-- Coordinate `0` (`x'`) is cyclic for `quarticCyclicLagrangian`. -/
theorem isCyclicCoord2_quarticCyclicLagrangian : IsCyclicCoord2 quarticCyclicLagrangian 0 :=
  (isCyclicCoord2_iff _ _).mpr jetPartial_quarticCyclicLagrangian_zero

/-- Velocity partial `∂\tilde{L}'/∂x'̇` away from `J' 1 0 = 0`. -/
theorem jetPartial_quarticCyclicLagrangian_one {J' : Fin 3 → Fin 1 → ℝ} {t' : ℝ}
    (hJ1 : J' 1 0 ≠ 0) :
    jetPartial quarticCyclicLagrangian 1 0 J' t' =
      -15 * J' 2 0 ^ 2 * t' ^ 2 / J' 1 0 ^ 6 - 3 / J' 1 0 ^ 4 := by
  rw [jetPartial_def, show (fun v ↦ quarticCyclicLagrangian (patchJet J' 1 0 v) t') = fun v ↦
      3 * J' 2 0 ^ 2 * t' ^ 2 / v ^ 5 + 1 / v ^ 3 from funext fun v ↦ by simp [patchJet_apply]]
  have d1 := (hasDerivAt_const (J' 1 0) (3 * J' 2 0 ^ 2 * t' ^ 2)).fun_div
    (hasDerivAt_pow 5 (J' 1 0)) (pow_ne_zero 5 hJ1)
  have d2 := (hasDerivAt_const (J' 1 0) (1 : ℝ)).fun_div (hasDerivAt_pow 3 (J' 1 0))
    (pow_ne_zero 3 hJ1)
  exact ((d1.fun_add d2).congr_deriv (by field_simp [hJ1]; ring)).deriv

/-- Acceleration partial `∂\tilde{L}'/∂x'̈` away from `J' 1 0 = 0`. -/
theorem jetPartial_quarticCyclicLagrangian_two {J' : Fin 3 → Fin 1 → ℝ} {t' : ℝ}
    (_hJ1 : J' 1 0 ≠ 0) :
    jetPartial quarticCyclicLagrangian 2 0 J' t' = 6 * J' 2 0 * t' ^ 2 / J' 1 0 ^ 5 := by
  rw [jetPartial_def, show (fun v ↦ quarticCyclicLagrangian (patchJet J' 2 0 v) t') = fun v ↦
      3 * v ^ 2 * t' ^ 2 / J' 1 0 ^ 5 + 1 / J' 1 0 ^ 3 from funext fun v ↦ by
        simp [patchJet_apply]]
  have hd := ((((hasDerivAt_pow 2 (J' 2 0)).const_mul 3).mul_const (t' ^ 2)).div_const
    (J' 1 0 ^ 5)).add_const (1 / J' 1 0 ^ 3)
  exact hd.deriv.trans (by ring)

/-- Jet-space identity `\tilde{L}' = L' + dF/dt'` on `0 < J' 0 0`, `J' 1 0 ≠ 0`. -/
theorem quarticCyclicLagrangian_eq_gaugeShift {J' : Fin 3 → Fin 1 → ℝ} {t' : ℝ}
    (hJ0 : 0 < J' 0 0) (hJ1 : J' 1 0 ≠ 0) :
    quarticCyclicLagrangian J' t' =
      gaugeShiftLagrangian2 quarticTransformedLagrangian quarticCyclicGaugeF J' t' := by
  rw [gaugeShiftLagrangian2_def, totalDeriv1_def, Fin.sum_univ_one, Fin.sum_univ_one,
    quarticCyclicLagrangian_apply, quarticTransformedLagrangian_eq hJ0 hJ1,
    timePartial_quarticCyclicGaugeF, jetPartial_quarticCyclicGaugeF_zero (by simp [hJ0.ne'])
    (by simp [hJ1]), jetPartial_quarticCyclicGaugeF_one (by simp [hJ0.ne']) (by simp [hJ1])]
  simp only [jetTrunc_apply, Fin.castSucc_zero, Fin.castSucc_one]
  field_simp [hJ0.ne', hJ1]; ring

/-- Total-derivative Lagrangian equivalence `\tilde{L}' = L' + dF/dt'` along `C^3` curves. -/
theorem quarticCyclicLagrangian_eq_transformed_add_deriv {x' : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 3 x' t') (hx'pos : 0 < x' t') (hx'd : deriv x' t' ≠ 0) :
    quarticCyclicLagrangian (jetVec 2 (curve1D x') t') t' =
      quarticTransformedLagrangian (jetVec 2 (curve1D x') t') t' +
        deriv (fun s ↦ quarticCyclicGaugeF (jetTrunc 2 (jetVec 2 (curve1D x') s)) s) t' := by
  have hF := contDiffAt_quarticCyclicGaugeF (m := 1)
    (K' := jetTrunc 2 (jetVec 2 (curve1D x') t')) (t' := t')
    (by simp [jetTrunc_apply, jetVec_apply, curve1D_apply, hx'pos.ne'])
    (by simp [jetTrunc_apply, jetVec_apply, curve1D_apply, iteratedDeriv_one, hx'd])
  rw [← totalDeriv1_eq_deriv hF (contDiffAt_curve1D hx'), ← gaugeShiftLagrangian2_def]
  exact quarticCyclicLagrangian_eq_gaugeShift (by simp [hx'pos])
    (by simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd])

/-- Explicit formula for the primed conjugate momentum `p'` (`varsym.tex:385`). -/
theorem quarticCyclicMomentum_eq {x' : ℝ → ℝ} {t' : ℝ} (hx' : ContDiffAt ℝ 3 x' t')
    (hx'd : deriv x' t' ≠ 0) :
    conjugateMomentum2 quarticCyclicLagrangian (curve1D x') t' 0 =
      3 * (5 * t' ^ 2 * iteratedDeriv 2 x' t' ^ 2 -
        2 * t' * (t' * iteratedDeriv 3 x' t' + 2 * iteratedDeriv 2 x' t') * deriv x' t' -
        deriv x' t' ^ 2) / deriv x' t' ^ 6 := by
  have hdx_c : ContinuousAt (deriv x') t' :=
    (qr_hd_deriv hx' (by norm_num)).continuousAt
  have hev : (fun s ↦ jetPartial quarticCyclicLagrangian 2 0 (jetVec 2 (curve1D x') s) s) =ᶠ[𝓝
      t'] fun s ↦ 6 * iteratedDeriv 2 x' s * s ^ 2 / deriv x' s ^ 5 :=
    (hdx_c.eventually_ne hx'd).mono fun s hs ↦ by
      dsimp only
      rw [jetPartial_quarticCyclicLagrangian_two (by
        simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hs])]
      simp [jetVec_apply, curve1D_apply]
  have hd_num := ((qr_hd_iter (k := 2) hx' le_rfl).const_mul 6).fun_mul (hasDerivAt_pow 2 t')
  have hd_den := qr_hd_pow 5 (qr_hd_deriv hx' (by norm_num))
  have hd := (hd_num.fun_div hd_den (pow_ne_zero 5 hx'd)).deriv
  rw [conjugateMomentum2_def, jetPartial_quarticCyclicLagrangian_one (by
      simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd]), hev.deriv_eq, hd]
  simp only [jetVec_apply, Fin.val_one, Fin.val_two, iteratedDeriv_one, curve1D_apply]
  field_simp [hx'd]; ring

private lemma quartic_reparam_derivs {x' x : ℝ → ℝ} {t' : ℝ} (hx' : ContDiffAt ℝ 3 x' t')
    (hx'pos : 0 < x' t') (hx'd : deriv x' t' ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 t', x (-1 / x' r) = r * x' r ^ (-(3 / 2 : ℝ))) :
    let s := Real.sqrt (x' t'); let t := -1 / x' t'
    let dx := deriv x' t'; let d2x := iteratedDeriv 2 x' t'; let d3x := iteratedDeriv 3 x' t'
    ContDiffAt ℝ 3 x t ∧
    x t = t' / (s ^ 3) ∧
    deriv x t = s / dx - (3 / 2 : ℝ) * t' / s ∧
    iteratedDeriv 2 x t = -(s ^ 3 / dx) + (3 / 4 : ℝ) * t' * s - s ^ 5 * d2x / dx ^ 3 ∧
    iteratedDeriv 3 x t = -(3 / 4 : ℝ) * s ^ 5 / dx + (3 / 8 : ℝ) * t' * s ^ 3 -
      (3 / 2 : ℝ) * s ^ 7 * d2x / dx ^ 3 - s ^ 9 * d3x / dx ^ 4 +
      3 * s ^ 9 * d2x ^ 2 / dx ^ 5 := by
  intro s t dx d2x d3x
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hx'pos).ne'
  have ht1 := contDiffAt_quarticCoordT (m := 3) (q' := curve1D x' t') (t' := t')
    (by simpa [curve1D_apply] using hx'pos.ne')
  have hX1 := contDiffAt_quarticCoordX (m := 3) (q' := curve1D x' t') (t' := t')
    (by simpa [curve1D_apply] using hx'pos.ne')
  have hτ : coordTimeDeriv quarticCoordT (curve1D x' t') (deriv (curve1D x') t') t' ≠ 0 := by
    rw [quartic_coordTimeDeriv (by simpa [curve1D_apply] using hx'pos.ne')]
    exact div_ne_zero (by rw [qr_deriv_curve1D_zero (hx'.of_le (by norm_num))]; exact hx'd)
      (pow_ne_zero 2 (by simpa [curve1D_apply] using hx'pos.ne'))
  have hcomp_pi : ∀ᶠ r in 𝓝 t',
      curve1D x (quarticCoordT (curve1D x' r) r) = quarticCoordX (curve1D x' r) r :=
    hcomp.mono fun r hr ↦ funext fun _ ↦ by simpa [quarticCoordX_apply] using hr
  have hx3 : ContDiffAt ℝ 3 x t := qr_cdAt_curve1D_iff.mp (by
    have hre : ContDiffAt ℝ 3 (curve1D x) (quarticCoordT (curve1D x' t') t') := by
      exact_mod_cast contDiffAt_of_reparam (m := 3) (by norm_num) hX1 ht1
        (contDiffAt_curve1D hx') hτ hcomp_pi
    simpa [quarticCoordT_apply, curve1D_apply] using hre)
  have hjet := coordJet2_jetVec (hX1.of_le (by norm_num)) (ht1.of_le (by norm_num))
    (contDiffAt_curve1D hx') hτ
    (contDiffAt_curve1D (show ContDiffAt ℝ 2 x (quarticCoordT (curve1D x' t') t') by
      simpa [quarticCoordT_apply, curve1D_apply] using hx3.of_le (by norm_num)))
    hcomp_pi
  have hx0 : x t = t' / s ^ 3 := by
    have h0 : x (-1 / x' t') = t' * x' t' ^ (-(3 / 2 : ℝ)) := mem_of_mem_nhds hcomp
    rwa [show -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) / 2 by norm_num, qr_rpow_half (-3) hx'pos,
      zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at h0
  have hx1 : deriv x t = s / dx - (3 / 2 : ℝ) * t' / s := by
    have h1 := congrFun (congrFun hjet 1) 0
    rw [coordJet2_one, quartic_coordVel1 (by simp [hx'pos]) (by
      simp [jetTrunc_apply, jetVec_apply, curve1D_apply, iteratedDeriv_one, hx'd])] at h1
    simpa [jetTrunc_apply, jetVec_apply, curve1D_apply, iteratedDeriv_one, quarticCoordT_apply]
      using h1.symm
  have hx2 : iteratedDeriv 2 x t = -(s ^ 3 / dx) + (3 / 4 : ℝ) * t' * s -
      s ^ 5 * d2x / dx ^ 3 := by
    have h2 := congrFun (congrFun hjet 2) 0
    rw [coordJet2_two, quartic_coordAcc (by simp [hx'pos]) (by
      simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd])] at h2
    simpa [jetVec_apply, curve1D_apply, iteratedDeriv_one, quarticCoordT_apply] using h2.symm
  refine ⟨hx3, hx0, hx1, hx2, ?_⟩
  have hdx_c : ContinuousAt (deriv x') t' := (qr_hd_deriv hx' (by norm_num)).continuousAt
  have hev_i2 : (fun r ↦ iteratedDeriv 2 x (-1 / x' r)) =ᶠ[𝓝 t'] fun r ↦
      -(Real.sqrt (x' r) ^ 3 / deriv x' r) + (3 / 4 : ℝ) * r * Real.sqrt (x' r) -
        Real.sqrt (x' r) ^ 5 * iteratedDeriv 2 x' r / deriv x' r ^ 3 := by
    filter_upwards [hx'.eventually (by simp), hx'.continuousAt.eventually (isOpen_Ioi.mem_nhds
      hx'pos), hdx_c.eventually_ne hx'd, hcomp.eventually_nhds] with r hr hrp hrd hcr
    have hrτ : coordTimeDeriv quarticCoordT (curve1D x' r) (deriv (curve1D x') r) r ≠ 0 := by
      rw [quartic_coordTimeDeriv (by simpa [curve1D_apply] using hrp.ne')]
      exact div_ne_zero (by rw [qr_deriv_curve1D_zero (hr.of_le (by norm_num))]; exact hrd)
        (pow_ne_zero 2 (by simpa [curve1D_apply] using hrp.ne'))
    have hr_pi : ∀ᶠ q in 𝓝 r,
        curve1D x (quarticCoordT (curve1D x' q) q) = quarticCoordX (curve1D x' q) q :=
      hcr.mono fun q hq ↦ funext fun _ ↦ by simpa [quarticCoordX_apply] using hq
    have hx3r := qr_cdAt_curve1D_iff.mp (by
      exact_mod_cast contDiffAt_of_reparam (m := 3) (by norm_num)
        (contDiffAt_quarticCoordX (by simpa [curve1D_apply] using hrp.ne'))
        (contDiffAt_quarticCoordT (by simpa [curve1D_apply] using hrp.ne'))
        (contDiffAt_curve1D hr) hrτ hr_pi)
    have hjr := coordJet2_jetVec
      (contDiffAt_quarticCoordX (by simpa [curve1D_apply] using hrp.ne'))
      (contDiffAt_quarticCoordT (by simpa [curve1D_apply] using hrp.ne'))
      (contDiffAt_curve1D hr) hrτ (contDiffAt_curve1D (hx3r.of_le (by norm_num))) hr_pi
    have h2r := congrFun (congrFun hjr 2) 0
    rw [coordJet2_two, quartic_coordAcc (by simp [hrp]) (by
      simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hrd])] at h2r
    simpa [jetVec_apply, curve1D_apply, iteratedDeriv_one, quarticCoordT_apply] using h2r.symm
  have ht_d : HasDerivAt (fun r ↦ -1 / x' r) (dx / x' t' ^ 2) t' :=
    ((hasDerivAt_const t' (-1 : ℝ)).fun_div (qr_hd0 (hx'.of_le (by norm_num)))
      hx'pos.ne').congr_deriv (by field_simp [hx'pos.ne']; ring)
  have hLHS := (qr_hd_iter (k := 2) hx3 le_rfl).comp (h := fun r ↦ -1 / x' r) t' ht_d
  have hs_d : HasDerivAt (fun r ↦ Real.sqrt (x' r)) (dx / (2 * s)) t' :=
    ((Real.hasDerivAt_sqrt hx'pos.ne').comp t' (qr_hd0 (hx'.of_le (by norm_num)))).congr_deriv
      (by ring)
  have hdx_d : HasDerivAt (deriv x') d2x t' := qr_hd_deriv hx' (by norm_num)
  have hd2x_d : HasDerivAt (iteratedDeriv 2 x') d3x t' := qr_hd_iter (k := 2) hx' le_rfl
  have hRHS := (((qr_hd_pow 3 hs_d).fun_div hdx_d hx'd).fun_neg.fun_add
    (((hasDerivAt_id' t').const_mul (3 / 4 : ℝ)).fun_mul hs_d)).fun_sub
    (((qr_hd_pow 5 hs_d).fun_mul hd2x_d).fun_div (qr_hd_pow 3 hdx_d) (pow_ne_zero 3 hx'd))
  have heq := hLHS.unique (hRHS.congr_of_eventuallyEq hev_i2)
  have h_s4 : x' t' ^ 2 = s ^ 4 := by nth_rw 1 [← Real.sq_sqrt hx'pos.le]; ring
  rw [h_s4] at heq
  have hmul : dx / s ^ 4 ≠ 0 := div_ne_zero hx'd (pow_ne_zero 4 hs)
  have heq' := eq_div_of_mul_eq hmul heq
  change iteratedDeriv 3 x t = _ at heq'
  rw [heq']; dsimp only [s, dx, d2x, d3x]; norm_num; field_simp [hs, hx'd]; ring

/-- Recovery of `I_1` (`varsym.tex:385`): `p' = 3 I_1` along any reparametrized `C^3` curve. -/
theorem quarticCyclicMomentum_eq_three_mul_quarticIntegral1 {x' x : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 3 x' t') (hx'pos : 0 < x' t') (hx'd : deriv x' t' ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 t', x (-1 / x' r) = r * x' r ^ (-(3 / 2 : ℝ))) :
    conjugateMomentum2 quarticCyclicLagrangian (curve1D x') t' 0 =
      3 * quarticIntegral1 x (-1 / x' t') := by
  obtain ⟨_, hx0, hx1, hx2, hx3⟩ := quartic_reparam_derivs hx' hx'pos hx'd hcomp
  have hs : Real.sqrt (x' t') ≠ 0 := (Real.sqrt_pos.mpr hx'pos).ne'
  rw [quarticCyclicMomentum_eq hx' hx'd, quarticIntegral1_apply, hx0, hx1, hx2, hx3,
    show -1 / x' t' = -1 / Real.sqrt (x' t') ^ 2 by rw [Real.sq_sqrt hx'pos.le]]
  field_simp [hs, hx'd]; ring

/-- Bridge via `CyclicMomentum`: `p'` equals `conservedCharge2` of `c₁ = 1` symmetry. -/
theorem quarticCyclicMomentum_eq_conservedCharge2_transformed {x' x : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 3 x' t') (hx'pos : 0 < x' t') (hx'd : deriv x' t' ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 t', x (-1 / x' r) = r * x' r ^ (-(3 / 2 : ℝ))) :
    conjugateMomentum2 quarticCyclicLagrangian (curve1D x') t' 0 =
      conservedCharge2 quarticLagrangian (quarticEta 1 0 0 0 0 0) (quarticZeta 1 0 0)
        (quarticGauge 1 0 0 0 0) (curve1D x) (-1 / x' t') := by
  have ht1 := contDiffAt_quarticCoordT (m := 3) (q' := curve1D x' t') (t' := t')
    (by simpa [curve1D_apply] using hx'pos.ne')
  have hx1 := contDiffAt_quarticCoordX (m := 3) (q' := curve1D x' t') (t' := t')
    (by simpa [curve1D_apply] using hx'pos.ne')
  have hcomp_pi : ∀ᶠ r in 𝓝 t',
      curve1D x (quarticCoordT (curve1D x' r) r) = quarticCoordX (curve1D x' r) r :=
    hcomp.mono fun r hr ↦ funext fun _ ↦ by simpa [quarticCoordX_apply] using hr
  have hτ : coordTimeDeriv quarticCoordT (curve1D x' t') (deriv (curve1D x') t') t' ≠ 0 := by
    rw [quartic_coordTimeDeriv (by simpa [curve1D_apply] using hx'pos.ne')]
    exact div_ne_zero (by rw [qr_deriv_curve1D_zero (hx'.of_le (by norm_num))]; exact hx'd)
      (pow_ne_zero 2 (by simpa [curve1D_apply] using hx'pos.ne'))
  have hx3 := qr_cdAt_curve1D_iff.mp (by
    exact_mod_cast contDiffAt_of_reparam (m := 3) (by norm_num) hx1 ht1
      (contDiffAt_curve1D hx') hτ hcomp_pi)
  have hcyc_ev : (fun K : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ quarticCyclicLagrangian K.1 K.2) =ᶠ[𝓝
      (jetVec 2 (curve1D x') t', t')] fun K ↦
      gaugeShiftLagrangian2 quarticTransformedLagrangian quarticCyclicGaugeF K.1 K.2 := by
    have hc0 : Continuous (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ p.1 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_fst)
    have hc1 : Continuous (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ p.1 1 0) :=
      (continuous_apply 0).comp ((continuous_apply 1).comp continuous_fst)
    have hO : IsOpen {p : (Fin 3 → Fin 1 → ℝ) × ℝ | 0 < p.1 0 0 ∧ p.1 1 0 ≠ 0} :=
      (isOpen_lt continuous_const hc0).inter (isOpen_ne_fun hc1 continuous_const)
    have hmem : ∀ᶠ p : (Fin 3 → Fin 1 → ℝ) × ℝ in 𝓝 (jetVec 2 (curve1D x') t', t'),
        0 < p.1 0 0 ∧ p.1 1 0 ≠ 0 :=
      hO.mem_nhds ⟨by simp [hx'pos],
        by simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd]⟩
    filter_upwards [hmem] with p hp
    exact quarticCyclicLagrangian_eq_gaugeShift hp.1 hp.2
  have hcm_eq : conjugateMomentum2 quarticCyclicLagrangian (curve1D x') t' 0 =
      conjugateMomentum2 (gaugeShiftLagrangian2 quarticTransformedLagrangian
        quarticCyclicGaugeF) (curve1D x') t' 0 := by
    have hL2_ev : (fun s ↦ jetPartial quarticCyclicLagrangian 2 0 (jetVec 2 (curve1D x') s) s)
        =ᶠ[𝓝 t'] fun s ↦ jetPartial (gaugeShiftLagrangian2 quarticTransformedLagrangian
        quarticCyclicGaugeF) 2 0 (jetVec 2 (curve1D x') s) s := by
      have hjc : ContinuousAt (fun s ↦ (jetVec 2 (curve1D x') s, s)) t' :=
        ((by exact_mod_cast contDiffAt_jetVec (N := 2) (m := 1) (contDiffAt_curve1D hx') :
          ContDiffAt ℝ 1 (jetVec 2 (curve1D x')) t').continuousAt).prodMk continuousAt_id
      filter_upwards [hjc.eventually hcyc_ev.eventually_nhds] with s hs
      rw [jetPartial_def, jetPartial_def]
      have hpe : (fun v ↦ quarticCyclicLagrangian (patchJet (jetVec 2 (curve1D x') s) 2 0 v) s)
          =ᶠ[𝓝 (jetVec 2 (curve1D x') s 2 0)] fun v ↦ gaugeShiftLagrangian2
          quarticTransformedLagrangian quarticCyclicGaugeF
          (patchJet (jetVec 2 (curve1D x') s) 2 0 v) s := by
        have hp_c : ContinuousAt (fun v ↦ (patchJet (jetVec 2 (curve1D x') s) 2 0 v, s))
            (jetVec 2 (curve1D x') s 2 0) :=
          ((continuous_pi fun m ↦ continuous_pi fun i ↦ by
            simp only [patchJet_apply]; split_ifs <;> [exact continuous_id;
              exact continuous_const]).continuousAt).prodMk continuousAt_const
        rw [ContinuousAt, patchJet_self] at hp_c; exact hp_c.eventually hs
      exact hpe.deriv_eq
    have h1 : jetPartial quarticCyclicLagrangian 1 0 (jetVec 2 (curve1D x') t') t' =
        jetPartial (gaugeShiftLagrangian2 quarticTransformedLagrangian quarticCyclicGaugeF)
          1 0 (jetVec 2 (curve1D x') t') t' := by
      rw [jetPartial_def, jetPartial_def]
      have hp_c : ContinuousAt (fun v ↦ (patchJet (jetVec 2 (curve1D x') t') 1 0 v, t'))
          (jetVec 2 (curve1D x') t' 1 0) :=
        ((continuous_pi fun m ↦ continuous_pi fun i ↦ by
          simp only [patchJet_apply]; split_ifs <;> [exact continuous_id;
            exact continuous_const]).continuousAt).prodMk continuousAt_const
      rw [ContinuousAt, patchJet_self] at hp_c
      have hpe : (fun v ↦ quarticCyclicLagrangian (patchJet (jetVec 2 (curve1D x') t') 1 0 v) t')
          =ᶠ[𝓝 (jetVec 2 (curve1D x') t' 1 0)] fun v ↦ gaugeShiftLagrangian2
          quarticTransformedLagrangian quarticCyclicGaugeF
          (patchJet (jetVec 2 (curve1D x') t') 1 0 v) t' := hp_c.eventually hcyc_ev
      exact hpe.deriv_eq
    rw [conjugateMomentum2_def, conjugateMomentum2_def, h1, hL2_ev.deriv_eq]
  have hL'_cd : ContDiffAt ℝ 2 (Function.uncurry quarticTransformedLagrangian)
      (jetVec 2 (curve1D x') t', t') :=
    contDiffAt_quarticTransformedLagrangian (by simp [hx'pos])
      (by simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd])
  have hF_cd : ContDiffAt ℝ 2 (Function.uncurry quarticCyclicGaugeF)
      (jetTrunc 2 (jetVec 2 (curve1D x') t'), t') :=
    contDiffAt_quarticCyclicGaugeF
      (by simp [jetTrunc_apply, jetVec_apply, curve1D_apply, hx'pos.ne'])
      (by simp [jetTrunc_apply, jetVec_apply, curve1D_apply, iteratedDeriv_one, hx'd])
  have hgs := conjugateMomentum2_gaugeShiftLagrangian2 hL'_cd hF_cd (contDiffAt_curve1D hx') 0
  have hcm := conjugateMomentum2_transformed_eq_conservedCharge2 (L := quarticLagrangian)
    (x_tr := quarticCoordX) (t_tr := quarticCoordT) (η := quarticEta 1 0 0 0 0 0)
    (ζ := quarticZeta 1 0 0) (x' := curve1D x') (x := curve1D x) (u := t') 0
    hx1 ht1 (contDiffAt_curve1D hx') hτ hcomp_pi
    (contDiff_quarticLagrangian.contDiffAt.of_le le_top)
    ((hx'.continuousAt.eventually (isOpen_Ioi.mem_nhds hx'pos)).and hcomp |>.mono
      fun r ⟨hrp, hrc⟩ ↦ by
        rw [show curve1D x (quarticCoordT (curve1D x' r) r) = quarticCoordX (curve1D x' r) r
          from funext fun _ ↦ by simpa [quarticCoordX_apply] using hrc]
        exact (quarticCoord_generators (by simp [hrp]) r).1.symm)
    ((hx'.continuousAt.eventually (isOpen_Ioi.mem_nhds hx'pos)).and hcomp |>.mono
      fun r ⟨hrp, hrc⟩ ↦ by
        rw [show curve1D x (quarticCoordT (curve1D x' r) r) = quarticCoordX (curve1D x' r) r
          from funext fun _ ↦ by simpa [quarticCoordX_apply] using hrc]
        exact (quarticCoord_generators (by simp [hrp]) r).2.symm)
  have hcomp0 : ∀ᶠ r in 𝓝 t',
      x (quarticCoordT (curve1D x' r) r) = quarticCoordX (curve1D x' r) r 0 :=
    hcomp.mono fun r hr ↦ by
      simpa [quarticCoordT_apply, quarticCoordX_apply, curve1D_apply] using hr
  have hG := neg_jetPartial_quarticCyclicGaugeF_eq_quarticGauge (hx'.of_le (by norm_num)) hx'pos
    hx'd (hx3.of_le (by norm_num)) hcomp0
  rw [quarticCoordT_apply, curve1D_apply] at hG hcm
  rw [quarticTransformedLagrangian_def] at hcm_eq hgs
  rw [hcm_eq, hgs, hcm, conservedCharge2_def, conservedCharge2_def, sub_zero, ← hG]
  ring

/-- Conservation of `quarticCyclicMomentum` along `C^4` cyclic E–L trajectories (`x'̇ ≠ 0`). -/
theorem quarticCyclicMomentum_const {I' : Set ℝ} (hI' : IsOpen I') (hI'c : IsPreconnected I')
    {x' : ℝ → ℝ} (hEL : IsEulerLagrange2On quarticCyclicLagrangian I' (curve1D x'))
    (hx'd : ∀ t' ∈ I', deriv x' t' ≠ 0) {t₁' t₂' : ℝ} (ht₁ : t₁' ∈ I') (ht₂ : t₂' ∈ I') :
    conjugateMomentum2 quarticCyclicLagrangian (curve1D x') t₁' 0 =
      conjugateMomentum2 quarticCyclicLagrangian (curve1D x') t₂' 0 :=
  conjugateMomentum2_const_of_cyclic hI' hI'c hEL 0 isCyclicCoord2_quarticCyclicLagrangian
    (fun t' ht' ↦ (contDiffAt_quarticCyclicLagrangian (by
      simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd t' ht'])).of_le le_top)
    ht₁ ht₂

private lemma hasDerivAt_quarticIntegral1 {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 4 x t) :
    HasDerivAt (quarticIntegral1 x)
      (-((1 / 2 : ℝ) * x t * t - (1 / 3 : ℝ) * deriv x t * t ^ 2) *
        eulerLagrange2 quarticLagrangian (curve1D x) t 0) t := by
  have hx0 := qr_hd0 (hx.of_le (by norm_num)); have hx1 := qr_hd_deriv hx (by norm_num)
  have hx2 := qr_hd_iter (k := 2) hx (by norm_num); have hx3 := qr_hd_iter (k := 3) hx le_rfl
  have hid := hasDerivAt_id' t; have hid2 := hasDerivAt_pow 2 t
  have h1 := ((qr_hd_pow 3 hx0).const_mul 3).fun_mul hx2
  have h2 := (qr_hd_pow 2 hx0).fun_mul (qr_hd_pow 2 hx1)
  have ht1 := ((((hx0.fun_mul (qr_hd_pow 3 hx1)).const_mul 2).fun_sub
    ((((qr_hd_pow 2 hx0).const_mul 7).fun_mul hx1).fun_mul hx2)).fun_sub
    (((qr_hd_pow 3 hx0).const_mul 3).fun_mul hx3)).fun_mul hid
  have ht2 := ((((qr_hd_pow 4 hx1).fun_neg.fun_sub ((qr_hd_pow 2 hx0).fun_mul
    (qr_hd_pow 2 hx2))).fun_add (((hx0.const_mul 4).fun_mul (qr_hd_pow 2 hx1)).fun_mul hx2)).fun_add
    ((((qr_hd_pow 2 hx0).const_mul 2).fun_mul hx1).fun_mul hx3)).fun_mul hid2
  rw [show quarticIntegral1 x = fun s ↦ 3 * x s ^ 3 * iteratedDeriv 2 x s - x s ^ 2 * deriv x s ^
    2 + (2 * x s * deriv x s ^ 3 - 7 * x s ^ 2 * deriv x s * iteratedDeriv 2 x s - 3 * x s ^ 3 *
    iteratedDeriv 3 x s) * s + (-(deriv x s ^ 4) - x s ^ 2 * iteratedDeriv 2 x s ^ 2 + 4 * x s *
    deriv x s ^ 2 * iteratedDeriv 2 x s + 2 * x s ^ 2 * deriv x s * iteratedDeriv 3 x s) * s ^ 2
    from funext (quarticIntegral1_apply x)]
  refine ((((h1.fun_sub h2).fun_add ht1).fun_add ht2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by ring)).congr_deriv ?_
  rw [eulerLagrange2_quarticLagrangian hx]; ring

/-- Euler–Lagrange relation `E_{x'}(\tilde{L}') = -x' ^ (-7/2) * E_x(L)` along reparametrized
`C^4` curves (`0 < x'`, `x'̇ ≠ 0`). -/
theorem eulerLagrange2_quarticCyclicLagrangian_eq_orig {x' x : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 4 x' t') (hx'pos : 0 < x' t') (hx'd : deriv x' t' ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 t', x (-1 / x' r) = r * x' r ^ (-(3 / 2 : ℝ))) :
    eulerLagrange2 quarticCyclicLagrangian (curve1D x') t' 0 =
      -(x' t' ^ (-(7 / 2 : ℝ))) * eulerLagrange2 quarticLagrangian (curve1D x) (-1 / x' t') 0 := by
  have ht1 := contDiffAt_quarticCoordT (m := 4) (q' := curve1D x' t') (t' := t')
    (by simpa [curve1D_apply] using hx'pos.ne')
  have hx1 := contDiffAt_quarticCoordX (m := 4) (q' := curve1D x' t') (t' := t')
    (by simpa [curve1D_apply] using hx'pos.ne')
  have hτ : coordTimeDeriv quarticCoordT (curve1D x' t') (deriv (curve1D x') t') t' ≠ 0 := by
    rw [quartic_coordTimeDeriv (by simpa [curve1D_apply] using hx'pos.ne')]
    exact div_ne_zero (by rw [qr_deriv_curve1D_zero (hx'.of_le (by norm_num))]; exact hx'd)
      (pow_ne_zero 2 (by simpa [curve1D_apply] using hx'pos.ne'))
  have hcomp_pi : ∀ᶠ r in 𝓝 t',
      curve1D x (quarticCoordT (curve1D x' r) r) = quarticCoordX (curve1D x' r) r :=
    hcomp.mono fun r hr ↦ funext fun _ ↦ by simpa [quarticCoordX_apply] using hr
  have hx4 := qr_cdAt_curve1D_iff.mp (by
    exact_mod_cast contDiffAt_of_reparam (m := 4) (by norm_num) hx1 ht1
      (contDiffAt_curve1D hx') hτ hcomp_pi)
  have hdx_c : ContinuousAt (deriv x') t' := (qr_hd_deriv hx' (by norm_num)).continuousAt
  have hev : (fun r ↦ conjugateMomentum2 quarticCyclicLagrangian (curve1D x') r 0) =ᶠ[𝓝 t']
      fun r ↦ 3 * quarticIntegral1 x (-1 / x' r) := by
    filter_upwards [hx'.eventually (by simp), hx'.continuousAt.eventually (isOpen_Ioi.mem_nhds
      hx'pos), hdx_c.eventually_ne hx'd, hcomp.eventually_nhds] with r hr hrp hrd hcr
    exact quarticCyclicMomentum_eq_three_mul_quarticIntegral1 (hr.of_le (by norm_num)) hrp hrd hcr
  have hp_d := hasDerivAt_conjugateMomentum2 ((contDiffAt_quarticCyclicLagrangian (by
    simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd])).of_le le_top)
    (contDiffAt_curve1D hx') 0
  rw [jetPartial_quarticCyclicLagrangian_zero, zero_sub] at hp_d
  have ht_d : HasDerivAt (fun r ↦ -1 / x' r) (deriv x' t' / x' t' ^ 2) t' :=
    ((hasDerivAt_const t' (-1 : ℝ)).fun_div (qr_hd0 (hx'.of_le (by norm_num)))
      hx'pos.ne').congr_deriv (by field_simp [hx'pos.ne']; ring)
  have hx4' : ContDiffAt ℝ 4 x (-1 / x' t') := by simpa [quarticCoordT_apply] using hx4
  have hI_d := ((hasDerivAt_quarticIntegral1 hx4').comp t' ht_d).const_mul 3
  have heq := (hp_d.congr_of_eventuallyEq hev.symm).unique hI_d
  obtain ⟨_, hx0, hx1_val, _, _⟩ := quartic_reparam_derivs (hx'.of_le (by norm_num)) hx'pos hx'd
    hcomp
  have hs : Real.sqrt (x' t') ≠ 0 := (Real.sqrt_pos.mpr hx'pos).ne'
  rw [hx0, hx1_val] at heq
  rw [show -(7 / 2 : ℝ) = ((-7 : ℤ) : ℝ) / 2 by norm_num, qr_rpow_half (-7) hx'pos]
  rw [show -1 / x' t' = -1 / Real.sqrt (x' t') ^ 2 by rw [Real.sq_sqrt hx'pos.le]] at heq ⊢
  rw [show x' t' ^ 2 = Real.sqrt (x' t') ^ 4 by
    nth_rw 1 [← Real.sq_sqrt hx'pos.le]; ring] at heq
  simp only [zpow_neg, zpow_ofNat] at heq ⊢
  have hsim : -(3 * -((1 / 2 * (t' / Real.sqrt (x' t') ^ 3) * (-1 / Real.sqrt (x' t') ^ 2) -
      1 / 3 * (Real.sqrt (x' t') / deriv x' t' - 3 / 2 * t' / Real.sqrt (x' t')) *
      (-1 / Real.sqrt (x' t') ^ 2) ^ 2) * eulerLagrange2 quarticLagrangian (curve1D x)
      (-1 / Real.sqrt (x' t') ^ 2) 0) * (deriv x' t' / Real.sqrt (x' t') ^ 4)) =
      -(Real.sqrt (x' t') ^ 7)⁻¹ * eulerLagrange2 quarticLagrangian (curve1D x)
      (-1 / Real.sqrt (x' t') ^ 2) 0 := by field_simp [hs, hx'd]; ring
  linarith [heq, hsim]

/-- Equivalence of `C^4` Euler–Lagrange solutions between `quarticCyclicLagrangian` and
`quarticLagrangian` under the coordinate reparametrization `(quarticCoordX, quarticCoordT)`. -/
theorem isEulerLagrange2On_quarticCyclicLagrangian_iff {I' I : Set ℝ} (hI' : IsOpen I')
    (x' x : ℝ → ℝ) (hx'_cd : ∀ t' ∈ I', ContDiffAt ℝ 1 x' t')
    (hx'_pos : ∀ t' ∈ I', 0 < x' t') (hx'_d : ∀ t' ∈ I', deriv x' t' ≠ 0)
    (hmap : ∀ t' ∈ I', -1 / x' t' ∈ I) (hinv : ∀ t ∈ I, ∃ t' ∈ I', -1 / x' t' = t)
    (hcomp : ∀ t' ∈ I', x (-1 / x' t') = t' * x' t' ^ (-(3 / 2 : ℝ))) :
    IsEulerLagrange2On quarticCyclicLagrangian I' (curve1D x') ↔
      IsEulerLagrange2On quarticLagrangian I (curve1D x) := by
  rw [isEulerLagrange2On_iff_high, isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff,
    isEulerLagrangeOn_iff]
  constructor
  · rintro ⟨hreg', hel'⟩
    refine ⟨fun t ht ↦ ?_, fun t ht i ↦ ?_⟩
    · obtain ⟨t', ht', rfl⟩ := hinv t ht
      have hx'4 := qr_cdAt_curve1D_iff.mp (hreg' t' ht')
      have hτ : coordTimeDeriv quarticCoordT (curve1D x' t') (deriv (curve1D x') t') t' ≠ 0 := by
        rw [quartic_coordTimeDeriv (by simpa [curve1D_apply] using (hx'_pos t' ht').ne')]
        exact div_ne_zero
          (by rw [qr_deriv_curve1D_zero (hx'4.of_le (by norm_num))]; exact hx'_d t' ht')
          (pow_ne_zero 2 (by simpa [curve1D_apply] using (hx'_pos t' ht').ne'))
      have hcp : ∀ᶠ r in 𝓝 t',
          curve1D x (quarticCoordT (curve1D x' r) r) = quarticCoordX (curve1D x' r) r :=
        Eventually.mono (hI'.mem_nhds ht') fun r hr ↦ funext fun _ ↦ by
          simpa [quarticCoordX_apply] using hcomp r hr
      have hc4 := contDiffAt_of_reparam (m := 4) (by norm_num)
        (contDiffAt_quarticCoordX (by simpa [curve1D_apply] using (hx'_pos t' ht').ne'))
        (contDiffAt_quarticCoordT (by simpa [curve1D_apply] using (hx'_pos t' ht').ne'))
        (contDiffAt_curve1D hx'4) hτ hcp
      simpa [quarticCoordT_apply] using hc4
    · fin_cases i; obtain ⟨t', ht', rfl⟩ := hinv t ht
      have hx'4 := qr_cdAt_curve1D_iff.mp (hreg' t' ht')
      have hcp : ∀ᶠ r in 𝓝 t', x (-1 / x' r) = r * x' r ^ (-(3 / 2 : ℝ)) :=
        Eventually.mono (hI'.mem_nhds ht') fun r hr ↦ hcomp r hr
      have h0 := hel' t' ht' 0
      rw [← eulerLagrange2_eq_high, eulerLagrange2_quarticCyclicLagrangian_eq_orig hx'4
        (hx'_pos t' ht') (hx'_d t' ht') hcp, mul_eq_zero] at h0
      rw [← eulerLagrange2_eq_high]
      exact h0.resolve_left (neg_ne_zero.mpr (Real.rpow_pos_of_pos (hx'_pos t' ht') _).ne')
  · rintro ⟨hreg, hel⟩
    have hx'4_at : ∀ t' ∈ I', ContDiffAt ℝ 4 x' t' := fun t' ht' ↦ by
      let t₀ := -1 / x' t'
      have ht₀ : t₀ ∈ I := hmap t' ht'
      have ht₀_neg : t₀ < 0 := div_neg_of_neg_of_pos (by norm_num) (hx'_pos t' ht')
      have h_inv_pos : 0 < -1 / t₀ := div_pos_iff.mpr (Or.inr ⟨by norm_num, ht₀_neg⟩)
      have hx4 : ContDiffAt ℝ 4 x t₀ := qr_cdAt_curve1D_iff.mp (hreg t₀ ht₀)
      let t_inv : ℝ → ℝ := fun s ↦ x s * (-1 / s) ^ (3 / 2 : ℝ)
      have ht_inv_cd : ContDiffAt ℝ 4 t_inv t₀ :=
        hx4.mul ((contDiffAt_const.div contDiffAt_id ht₀_neg.ne).rpow_const_of_ne h_inv_pos.ne')
      have hphi_d : HasDerivAt (fun r ↦ -1 / x' r) (deriv x' t' / x' t' ^ 2) t' :=
        ((hasDerivAt_const t' (-1 : ℝ)).fun_div (qr_hd0 (hx'_cd t' ht'))
          (hx'_pos t' ht').ne').congr_deriv (by field_simp [(hx'_pos t' ht').ne']; ring)
      have ht_inv_ev : (fun r ↦ t_inv (-1 / x' r)) =ᶠ[𝓝 t'] id :=
        Eventually.mono (hI'.mem_nhds ht') fun r hr ↦ by
          have hrp := hx'_pos r hr
          have h1 : -1 / (-1 / x' r) = x' r := by field_simp [hrp.ne']
          dsimp [t_inv, id]; rw [hcomp r hr, h1, mul_assoc, ← Real.rpow_add hrp]
          norm_num
      have h_one := ((qr_hd0 (ht_inv_cd.of_le (by norm_num))).comp t' hphi_d).congr_of_eventuallyEq
        ht_inv_ev.symm |>.unique (hasDerivAt_id' t')
      have hd_tinv_ne : deriv t_inv t₀ ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h_one; norm_num at h_one
      let c := deriv t_inv t₀
      let e : ℝ ≃L[ℝ] ℝ :=
        { toFun := (c * ·), invFun := (c⁻¹ * ·), map_add' := mul_add c,
          map_smul' := fun a b ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring,
          left_inv := fun v ↦ by simp [c, hd_tinv_ne],
          right_inv := fun v ↦ by simp [c, hd_tinv_ne],
          continuous_toFun := continuous_const.mul continuous_id,
          continuous_invFun := continuous_const.mul continuous_id }
      have hf' : HasFDerivAt t_inv (e : ℝ →L[ℝ] ℝ) t₀ := by
        convert (qr_hd0 (ht_inv_cd.of_le (by norm_num))).hasFDerivAt using 1
        ext; simp [e, c]
      have ht_inv_val : t_inv t₀ = t' := mem_of_mem_nhds ht_inv_ev
      let σ := ht_inv_cd.localInverse hf' (by norm_num)
      have hσ_cd : ContDiffAt ℝ 4 σ t' := by
        simpa [ht_inv_val] using ht_inv_cd.to_localInverse hf' (by norm_num)
      have hσ_left : ∀ᶠ s in 𝓝 t₀, σ (t_inv s) = s :=
        (ht_inv_cd.hasStrictFDerivAt hf' (by norm_num)).eventually_left_inverse
      have hφ_c : ContinuousAt (fun r ↦ -1 / x' r) t' := hphi_d.continuousAt
      have heq_x' : x' =ᶠ[𝓝 t'] fun r ↦ -1 / σ r := by
        filter_upwards [hφ_c.eventually hσ_left, ht_inv_ev,
          Eventually.mono (hI'.mem_nhds ht') fun r hr ↦ hx'_pos r hr] with r hL hti hrp
        dsimp [id] at hti
        have hσr : σ r = -1 / x' r := (congrArg σ hti.symm).trans hL
        rw [hσr]; field_simp [hrp.ne']
      have hσ_val : σ t' = t₀ := by simpa [ht_inv_val] using
        ht_inv_cd.localInverse_apply_image hf' (by norm_num)
      exact (contDiffAt_const.div hσ_cd (hσ_val ▸ ht₀_neg.ne)).congr_of_eventuallyEq heq_x'
    refine ⟨fun t' ht' ↦ contDiffAt_curve1D (hx'4_at t' ht'), fun t' ht' i ↦ ?_⟩
    fin_cases i; dsimp
    have hcp : ∀ᶠ r in 𝓝 t', x (-1 / x' r) = r * x' r ^ (-(3 / 2 : ℝ)) :=
      Eventually.mono (hI'.mem_nhds ht') fun r hr ↦ hcomp r hr
    rw [← eulerLagrange2_eq_high, eulerLagrange2_quarticCyclicLagrangian_eq_orig (hx'4_at t' ht')
      (hx'_pos t' ht') (hx'_d t' ht') hcp]
    have h0 := hel (-1 / x' t') (hmap t' ht') 0
    rw [← eulerLagrange2_eq_high] at h0; rw [h0, mul_zero]

end QuarticCyclic

/-! ### 3. Joint Non-Vacuity Witness -/
section NonVacuity

private lemma qr_sqrt_poly3_el {I : Set ℝ} (hI : IsOpen I) {P : ℝ → ℝ}
    (hP_cd : ContDiff ℝ ⊤ P) (hP_pos : ∀ t ∈ I, 0 < P t)
    (hP4 : ∀ t ∈ I, iteratedDeriv 4 P t = 0) :
    let x : ℝ → ℝ := fun t ↦ Real.sqrt (P t)
    (∀ t ∈ I, ContDiffAt ℝ 4 x t) ∧
      ∀ t ∈ I, 3 * iteratedDeriv 2 x t ^ 2 + x t * iteratedDeriv 4 x t +
        4 * deriv x t * iteratedDeriv 3 x t = 0 := by
  intro x
  have hx_cd : ∀ t ∈ I, ContDiffAt ℝ 4 x t := fun t ht ↦
    ((hP_cd.contDiffAt (x := t)).sqrt (hP_pos t ht).ne').of_le (by norm_num)
  refine ⟨hx_cd, fun t ht ↦ ?_⟩
  have hev : (fun s ↦ x s * x s) =ᶠ[𝓝 t] P :=
    Eventually.mono (hI.mem_nhds ht) fun s hs ↦ Real.mul_self_sqrt (hP_pos s hs).le
  have h4 := hev.iteratedDeriv_eq 4
  rw [iteratedDeriv_fun_mul (hx_cd t ht) (hx_cd t ht), hP4 t ht] at h4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h4
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.choose_one_right, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self, Nat.sub_self,
    Nat.choose_succ_self_right] at h4
  norm_num [Nat.choose] at h4; linarith

private lemma qr_sqrt_poly3_jet_at {P : ℝ → ℝ} {t : ℝ} (hP_pos : 0 < P t)
    (hP_cd : ContDiff ℝ ⊤ P) :
    let x : ℝ → ℝ := fun s ↦ Real.sqrt (P s)
    x t ^ 2 = P t ∧
    2 * x t * deriv x t = deriv P t ∧
    2 * x t * iteratedDeriv 2 x t + 2 * deriv x t ^ 2 = iteratedDeriv 2 P t ∧
    2 * x t * iteratedDeriv 3 x t + 6 * deriv x t * iteratedDeriv 2 x t = iteratedDeriv 3 P t := by
  intro x
  have hPc : ContinuousAt P t := hP_cd.continuous.continuousAt
  have hev : (fun s ↦ x s * x s) =ᶠ[𝓝 t] P :=
    (hPc.eventually (isOpen_Ioi.mem_nhds hP_pos)).mono fun s hs ↦ Real.mul_self_sqrt hs.le
  have hcd : ContDiffAt ℝ 3 x t := ((hP_cd.contDiffAt (x := t)).sqrt hP_pos.ne').of_le (by norm_num)
  refine ⟨Real.sq_sqrt hP_pos.le, ?_, ?_, ?_⟩
  · have h1 := hev.deriv_eq
    rw [((qr_hd0 (hcd.of_le (by norm_num))).fun_mul (qr_hd0 (hcd.of_le (by norm_num)))).deriv]
      at h1
    linarith
  · have h2 := hev.iteratedDeriv_eq 2
    rw [iteratedDeriv_fun_mul (hcd.of_le (by norm_num)) (hcd.of_le (by norm_num)),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
      Nat.choose_one_right, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self, Nat.sub_self] at h2
    norm_num [Nat.choose] at h2; linarith
  · have h3 := hev.iteratedDeriv_eq 3
    rw [iteratedDeriv_fun_mul hcd hcd, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h3
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
      Nat.choose_one_right, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self, Nat.sub_self,
      Nat.choose_succ_self_right] at h3
    norm_num [Nat.choose] at h3; linarith

/-- **Joint non-vacuity witness** for the quartic example (`varsym.tex:319–386`):
1. Cyclic-reduction trajectory `x'(t') = t'` on `(0, ∞)` pushes forward to `x₁(t) = √(-t)` on
   `(-∞, 0)`: both satisfy their Euler–Lagrange equations, `x₁` satisfies the `c₁ = 1` symmetry,
   and `p' = -3 ≠ 0`, `I_1 = -1 ≠ 0` (`p' = 3 I_1`).
2. Trajectory `x₂(t) = √(1 - t + t^2 - t^3)` on `(-∞, 0)` satisfies `IsEulerLagrange2On`,
   the full 8-parameter symmetry family, and nonzero constant values `[2, 8, 2, 3, 1, 1, -3]` for
   all seven integrals `I_1..I_7`. -/
theorem quartic_nonvacuity_witness :
    let x' : ℝ → ℝ := fun t' ↦ t'
    let x₁ : ℝ → ℝ := fun t ↦ Real.sqrt (-t)
    let x₂ : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t + t ^ 2 - t ^ 3)
    IsEulerLagrange2On quarticCyclicLagrangian (Set.Ioi 0) (curve1D x') ∧
      IsEulerLagrange2On quarticLagrangian (Set.Iio 0) (curve1D x₁) ∧
      VariationalSymmetryCond2 quarticLagrangian (quarticEta 1 0 0 0 0 0) (quarticZeta 1 0 0)
        (quarticGauge 1 0 0 0 0) (Set.Iio 0) (curve1D x₁) ∧
      (∀ t' ∈ Set.Ioi 0,
        conjugateMomentum2 quarticCyclicLagrangian (curve1D x') t' 0 = -3 ∧
        quarticIntegral1 x₁ (-1 / x' t') = -1) ∧
      IsEulerLagrange2On quarticLagrangian (Set.Iio 0) (curve1D x₂) ∧
      (∀ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ, VariationalSymmetryCond2 quarticLagrangian
        (quarticEta c₁ c₂ c₄ c₅ c₆ c₇) (quarticZeta c₁ c₂ c₃)
        (fun J s ↦ quarticGauge c₁ c₄ c₅ c₆ c₇ J s + c₀) (Set.Iio 0) (curve1D x₂)) ∧
      ∀ t ∈ Set.Iio 0, quarticIntegral1 x₂ t = 2 ∧ quarticIntegral2 x₂ t = 8 ∧
        quarticIntegral3 x₂ t = 2 ∧ quarticIntegral4 x₂ t = 3 ∧ quarticIntegral5 x₂ t = 1 ∧
        quarticIntegral6 x₂ t = 1 ∧ quarticIntegral7 x₂ t = -3 := by
  intro x' x₁ x₂
  have hx'd : deriv x' = fun _ ↦ 1 := funext fun t' ↦ (hasDerivAt_id' t').deriv
  have hx'd2 : iteratedDeriv 2 x' = fun _ ↦ 0 := funext fun t' ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hx'd]; simp
  have hx'd3 : iteratedDeriv 3 x' = fun _ ↦ 0 := funext fun t' ↦ by
    rw [iteratedDeriv_succ, hx'd2]; simp
  have hEL' : IsEulerLagrange2On quarticCyclicLagrangian (Set.Ioi 0) (curve1D x') := by
    rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
    refine ⟨fun t' _ ↦ contDiffAt_curve1D (by dsimp [x']; fun_prop), fun t' ht' i ↦ ?_⟩
    fin_cases i; dsimp; rw [← eulerLagrange2_eq_high, eulerLagrange2_def,
      jetPartial_quarticCyclicLagrangian_zero]
    have hp1 : (fun s ↦ jetPartial quarticCyclicLagrangian 1 0 (jetVec 2 (curve1D x') s) s) =
        fun _ ↦ (-3 : ℝ) := funext fun s ↦ by
      rw [jetPartial_quarticCyclicLagrangian_one (by
        simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd])]
      simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd, hx'd2]
    have hp2 : (fun s ↦ jetPartial quarticCyclicLagrangian 2 0 (jetVec 2 (curve1D x') s) s) =
        fun _ ↦ (0 : ℝ) := funext fun s ↦ by
      rw [jetPartial_quarticCyclicLagrangian_two (by
        simp [jetVec_apply, iteratedDeriv_one, curve1D_apply, hx'd])]
      simp [jetVec_apply, curve1D_apply, hx'd2]
    rw [hp1, hp2, deriv_const, iteratedDeriv_const]; simp
  let P₁ : ℝ → ℝ := fun t ↦ -t
  have hP₁_pos : ∀ t ∈ Set.Iio (0 : ℝ), 0 < P₁ t := fun t ht ↦ neg_pos.mpr ht
  have hP₁1 : deriv P₁ = fun _ ↦ -1 := funext fun t ↦ (hasDerivAt_id' t).neg.deriv
  have hP₁2 : iteratedDeriv 2 P₁ = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hP₁1]; simp
  have hP₁3 : iteratedDeriv 3 P₁ = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hP₁2]; simp
  have hP₁4 : ∀ t ∈ Set.Iio (0 : ℝ), iteratedDeriv 4 P₁ t = 0 := fun t _ ↦ by
    rw [iteratedDeriv_succ, hP₁3]; simp
  obtain ⟨hx₁_cd, hx₁_el⟩ := qr_sqrt_poly3_el isOpen_Iio (contDiff_neg) hP₁_pos hP₁4
  have hx₁_ne : ∀ t ∈ Set.Iio (0 : ℝ), x₁ t ≠ 0 := fun t ht ↦
    (Real.sqrt_pos.mpr (hP₁_pos t ht)).ne'
  have hEL₁ : IsEulerLagrange2On quarticLagrangian (Set.Iio 0) (curve1D x₁) :=
    (isEulerLagrange2On_quarticLagrangian_iff (Set.Iio 0) x₁ hx₁_ne).mpr ⟨hx₁_cd, hx₁_el⟩
  have hSym₁ : VariationalSymmetryCond2 quarticLagrangian (quarticEta 1 0 0 0 0 0)
      (quarticZeta 1 0 0) (quarticGauge 1 0 0 0 0) (Set.Iio 0) (curve1D x₁) := by
    simpa using variationalSymmetryCond2_quarticFamily 0 1 0 0 0 0 0 0 (Set.Iio 0) fun t ht ↦
      ⟨(hx₁_cd t ht).of_le (by norm_num), hx₁_ne t ht⟩
  have hp'_val : ∀ t' ∈ Set.Ioi (0 : ℝ),
      conjugateMomentum2 quarticCyclicLagrangian (curve1D x') t' 0 = -3 := fun t' ht' ↦ by
    rw [quarticCyclicMomentum_eq (by dsimp [x']; fun_prop) (by rw [hx'd]; norm_num),
      hx'd, hx'd2, hx'd3]; norm_num
  have hI₁_val : ∀ t' ∈ Set.Ioi (0 : ℝ), quarticIntegral1 x₁ (-1 / x' t') = -1 := fun t' ht' ↦ by
    have ht'_pos : 0 < t' := ht'
    have heq := quarticCyclicMomentum_eq_three_mul_quarticIntegral1 (x' := x') (x := x₁)
      (t' := t') (by dsimp [x']; fun_prop) ht'_pos (by rw [hx'd]; norm_num)
      (Eventually.mono (isOpen_Ioi.mem_nhds ht') fun r (hr : 0 < r) ↦ by
        have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
        dsimp [x', x₁]; rw [show -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) / 2 by norm_num,
          qr_rpow_half (-3) hr, zpow_neg, zpow_ofNat, show -(-1 / r) = r⁻¹ by ring,
          Real.sqrt_inv]
        set s := Real.sqrt r
        rw [show r = s ^ 2 from (Real.sq_sqrt hr.le).symm]; field_simp [hs])
    linarith [heq, hp'_val t' ht']
  let P₂ : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 - t ^ 3
  have hP₂_pos : ∀ t ∈ Set.Iio (0 : ℝ), 0 < P₂ t := fun t (ht : t < 0) ↦ by
    dsimp [P₂]; nlinarith [sq_nonneg t]
  have hP₂_cd : ContDiff ℝ ⊤ P₂ := by dsimp [P₂]; fun_prop
  have hP₂1 : deriv P₂ = fun t ↦ -1 + 2 * t - 3 * t ^ 2 := funext fun t ↦
    ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add (hasDerivAt_pow 2 t)).sub
      (hasDerivAt_pow 3 t))).congr_deriv (by ring)).deriv
  have hP₂2 : iteratedDeriv 2 P₂ = fun t ↦ 2 - 6 * t := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hP₂1]
    exact ((((hasDerivAt_const t (-1 : ℝ)).add ((hasDerivAt_id' t).const_mul 2)).sub
      ((hasDerivAt_pow 2 t).const_mul 3)).congr_deriv (by ring)).deriv
  have hP₂3 : iteratedDeriv 3 P₂ = fun _ ↦ -6 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hP₂2]
    exact (((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id' t).const_mul 6)).congr_deriv
      (by ring)).deriv
  have hP₂4 : ∀ t ∈ Set.Iio (0 : ℝ), iteratedDeriv 4 P₂ t = 0 := fun t _ ↦ by
    rw [iteratedDeriv_succ, hP₂3]; simp
  obtain ⟨hx₂_cd, hx₂_el⟩ := qr_sqrt_poly3_el isOpen_Iio hP₂_cd hP₂_pos hP₂4
  have hx₂_ne : ∀ t ∈ Set.Iio (0 : ℝ), x₂ t ≠ 0 := fun t ht ↦
    (Real.sqrt_pos.mpr (hP₂_pos t ht)).ne'
  have hEL₂ : IsEulerLagrange2On quarticLagrangian (Set.Iio 0) (curve1D x₂) :=
    (isEulerLagrange2On_quarticLagrangian_iff (Set.Iio 0) x₂ hx₂_ne).mpr ⟨hx₂_cd, hx₂_el⟩
  have hSym₂ : ∀ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ, VariationalSymmetryCond2 quarticLagrangian
      (quarticEta c₁ c₂ c₄ c₅ c₆ c₇) (quarticZeta c₁ c₂ c₃)
      (fun J s ↦ quarticGauge c₁ c₄ c₅ c₆ c₇ J s + c₀) (Set.Iio 0) (curve1D x₂) :=
    fun c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ ↦ variationalSymmetryCond2_quarticFamily c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇
      (Set.Iio 0) fun t ht ↦ ⟨(hx₂_cd t ht).of_le (by norm_num), hx₂_ne t ht⟩
  refine ⟨hEL', hEL₁, hSym₁, fun t' ht' ↦ ⟨hp'_val t' ht', hI₁_val t' ht'⟩, hEL₂, hSym₂,
    fun t ht ↦ ?_⟩
  obtain ⟨_, hd1, hd2, hd3⟩ := qr_sqrt_poly3_jet_at (t := (-1 : ℝ)) (hP₂_pos (-1) (by norm_num))
    hP₂_cd
  have hx₂_m1 : x₂ (-1) = 2 := by
    dsimp [x₂]; rw [show (1 - (-1 : ℝ) + (-1 : ℝ) ^ 2 - (-1 : ℝ) ^ 3 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [show (fun s ↦ Real.sqrt (P₂ s)) = x₂ from rfl, hx₂_m1] at hd1 hd2 hd3
  rw [hP₂1] at hd1; rw [hP₂2] at hd2; rw [hP₂3] at hd3
  norm_num at hd1 hd2 hd3
  have hdx1 : deriv x₂ (-1) = -(3 / 2 : ℝ) := by linarith
  rw [hdx1] at hd2; norm_num at hd2
  have hdx2 : iteratedDeriv 2 x₂ (-1) = 7 / 8 := by linarith
  rw [hdx1, hdx2] at hd3; norm_num at hd3
  have hdx3 : iteratedDeriv 3 x₂ (-1) = 15 / 32 := by linarith
  have hm1 : (-1 : ℝ) ∈ Set.Iio (0 : ℝ) := by norm_num
  rw [quarticIntegral1_const isOpen_Iio (convex_Iio 0).isPreconnected hEL₂ hx₂_ne ht hm1,
    quarticIntegral2_const isOpen_Iio (convex_Iio 0).isPreconnected hEL₂ hx₂_ne ht hm1,
    quarticIntegral3_const isOpen_Iio (convex_Iio 0).isPreconnected hEL₂ hx₂_ne ht hm1,
    quarticIntegral4_const isOpen_Iio (convex_Iio 0).isPreconnected hEL₂ hx₂_ne ht hm1,
    quarticIntegral5_const isOpen_Iio (convex_Iio 0).isPreconnected hEL₂ hx₂_ne ht hm1,
    quarticIntegral6_const isOpen_Iio (convex_Iio 0).isPreconnected hEL₂ hx₂_ne ht hm1,
    quarticIntegral7_const isOpen_Iio (convex_Iio 0).isPreconnected hEL₂ hx₂_ne ht hm1]
  simp only [quarticIntegral1_apply, quarticIntegral2_apply, quarticIntegral3_apply,
    quarticIntegral4_apply, quarticIntegral5_apply, quarticIntegral6_apply, quarticIntegral7_apply,
    hx₂_m1, hdx1, hdx2, hdx3]
  norm_num

end NonVacuity

end Papers.arxiv_2112_13440

