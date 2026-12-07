module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Ghilli, Dirk A. Lorenz,
   and Elena Resmerita, "Nonconvex flexible sparsity regularization: theory and
   monotone numerical schemes", arXiv:2111.06281 (2021-11-11),
   https://arxiv.org/abs/2111.06281. Original paper copyright (c) 2021 Daria Ghilli,
   Dirk A. Lorenz, and Elena Resmerita, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Monotone Iteratively Reweighted Algorithm for Flexible Sparsity Regularization

Formalization of the smoothed iteratively reweighted `ℓ²` scheme for nonconvex flexible sparsity
regularization with variable exponents `p_k ∈ (0, 1)` bounded away from `0`.

## Main declarations

* `psiEps`, `psiEpsDeriv`: smoothed concave penalty on `[0, ∞)` and its derivative, with
  continuity, concavity, tangent bounds, and quadratic/power estimates.
* `regObjEps`, `regObjZero`, `MemFlexLp`: smoothed and unsmoothed Tikhonov functionals on `ℓ²`.
* `weightSeq`, `weightOp`, `IsOptCondEps`, `monotoneStep`, `monotoneIter`: diagonal reweighting
  operator, Fréchet differentiability, first-order optimality, global minimizer existence, and
  Lax–Milgram well-posedness of the iteration.
* `monotoneIter_descent`, `monotoneIter_strict_mono_or_optCond`,
  `monotoneIter_isOptCondEps_of_mapClusterPt_weak`: weighted descent, strict monotonicity until
  stationarity, summability of squared increments, weak cluster point existence, and stationarity.
* `minimizer_exists_subseq_tendsto_strong`, `minimizer_isMin_regObjZero_of_mapClusterPt_weak`:
  strong `ℓ²` convergence and optimality of cluster points of global minimizers as `ε → 0⁺`.

## Source correspondence (`arXiv:2111.06281v1`, Section 5)

* `\label{optprob2m}`, `\label{J_e}`: `MemFlexLp`,
  `regObjZero`, `regObjEps`, `psiEps`.
* `\label{optcondeps2m}`, `\label{iter2m}`: `IsOptCondEps`, `isOptCondEps_of_isLocalMin`,
  `exists_isMin_regObjEps`, `monotoneStep`, `monotoneIter`.
* `\label{monotdec2m}`, `\label{eq111}`–`\label{46}`: `psiEpsDeriv_sq`, `psiEps_sq_sub_le`,
  `monotoneIter_descent_weighted`, `monotoneIter_descent`,
  `monotoneIter_strict_mono_or_optCond`, `monotoneIter_summable_diff`,
  `monotoneIter_exists_weakClusterPt`, `monotoneIter_isOptCondEps_of_mapClusterPt_weak`.
* Lines 834–838 (`ε → 0⁺`): `minimizers_bounded_of_tendsto_zero`,
  `minimizer_tendsto_zero_of_tendsto_weak`, `minimizer_exists_subseq_tendsto_strong`,
  `minimizer_isMin_regObjZero_of_mapClusterPt_weak`.

## Formalization Notes

* Line 738: splitting the sum into `|x_k| ≥ ε` and `|x_k| ≤ ε` counts `|x_k| = ε`
  twice (`Ψ_{ε, p_k}(ε^2) = (p_k / 2) ε^{p_k} > 0`); `regObjEps` uses the exact single sum.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2111_06281

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℝ) 2

/-! ### Smoothed penalty `psiEps` and its properties -/

section SmoothedPenalty

private lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (q : ℝ) : (x ^ 2) ^ (q / 2) = x ^ q := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]

/-- Lower bound `min ε (ε^2) ≤ ε^(2 - p)` for `0 < ε` and `p ∈ (0, 1)`. -/
theorem min_eps_sq_le_rpow {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) :
    min ε (ε ^ 2) ≤ ε ^ (2 - p) := by
  rcases le_or_gt ε 1 with h1 | h1
  · exact (min_le_right _ _).trans
      ((Real.rpow_two ε).symm ▸ Real.rpow_le_rpow_of_exponent_ge hε h1 (by linarith [hp.1]))
  · have h := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [hp.2] : (1 : ℝ) ≤ 2 - p)
    rw [Real.rpow_one] at h; exact (min_le_left _ _).trans h

private lemma rpow_two_sub_le_max {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) :
    ε ^ (2 - p) ≤ max ε (ε ^ 2) := by
  rcases le_or_gt ε 1 with h1 | h1
  · have h := Real.rpow_le_rpow_of_exponent_ge hε h1 (by linarith [hp.2] : (1 : ℝ) ≤ 2 - p)
    rw [Real.rpow_one] at h; exact h.trans (le_max_left _ _)
  · have h := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [hp.1] : 2 - p ≤ 2)
    rw [Real.rpow_two] at h; exact h.trans (le_max_right _ _)

/-- Smoothed concave penalty on `[0, ∞)` matching value and slope of `t^{p/2}` at `t = ε^2`. -/
noncomputable def psiEps (ε p t : ℝ) : ℝ :=
  if t ≤ ε ^ 2 then (p / 2) * (t / ε ^ (2 - p)) else t ^ (p / 2) - (1 - p / 2) * ε ^ p

/-- Definitional unfolding of `psiEps`. -/
theorem psiEps_def (ε p t : ℝ) : psiEps ε p t =
    if t ≤ ε ^ 2 then (p / 2) * (t / ε ^ (2 - p)) else t ^ (p / 2) - (1 - p / 2) * ε ^ p := rfl

/-- Below `ε ^ 2`, `psiEps` equals its linear branch. -/
theorem psiEps_of_le {ε p t : ℝ} (ht : t ≤ ε ^ 2) : psiEps ε p t = (p / 2) * (t / ε ^ (2 - p)) :=
  by simp [psiEps_def, ht]

/-- At `t = ε ^ 2`, both branches of `psiEps` agree and equal `(p / 2) * ε ^ p`. -/
theorem psiEps_sq_eq {ε : ℝ} (hε : 0 < ε) (p : ℝ) : psiEps ε p (ε ^ 2) = (p / 2) * ε ^ p := by
  rw [psiEps_of_le le_rfl, ← Real.rpow_natCast ε 2, Nat.cast_ofNat, ← Real.rpow_sub hε,
    sub_sub_cancel]

/-- For `ε ^ 2 ≤ t`, `psiEps` equals its power branch. -/
theorem psiEps_of_ge {ε p t : ℝ} (hε : 0 < ε) (ht : ε ^ 2 ≤ t) :
    psiEps ε p t = t ^ (p / 2) - (1 - p / 2) * ε ^ p := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [psiEps_sq_eq hε p, sq_rpow_half hε.le p]; ring
  · simp [psiEps_def, not_le.mpr hlt]

/-- `psiEps ε p 0 = 0`. -/
@[simp] theorem psiEps_zero (ε p : ℝ) : psiEps ε p 0 = 0 := by rw [psiEps_of_le (sq_nonneg ε)]; simp

/-- Nonnegativity of `psiEps ε p t` for `0 < ε`, `p ∈ (0, 1)`, and `0 ≤ t`. -/
theorem psiEps_nonneg {ε p t : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    0 ≤ psiEps ε p t := by
  rcases le_or_gt t (ε ^ 2) with hle | hgt
  · rw [psiEps_of_le hle]; have := hp.1
    have : 0 < ε ^ (2 - p) := Real.rpow_pos_of_pos hε _; positivity
  · rw [psiEps_of_ge hε hgt.le]
    have := (sq_rpow_half hε.le p) ▸ Real.rpow_le_rpow (sq_nonneg ε) hgt.le (half_pos hp.1).le
    linarith [mul_pos (half_pos hp.1) (Real.rpow_pos_of_pos hε p)]

/-- Continuity of `psiEps ε p` on `ℝ` when `0 < ε` and `p ∈ (0, 1)`. -/
theorem continuous_psiEps {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) :
    Continuous (psiEps ε p) := by
  have hc₁ : ContinuousOn (psiEps ε p) (Set.Iic (ε ^ 2)) :=
    (by fun_prop : Continuous fun t ↦ (p / 2) * (t / ε ^ (2 - p))).continuousOn.congr
      fun _ ht ↦ psiEps_of_le ht
  have hc₂ : ContinuousOn (psiEps ε p) (Set.Ici (ε ^ 2)) :=
    ((Real.continuous_rpow_const (half_pos hp.1).le).sub continuous_const).continuousOn.congr
      fun _ ht ↦ psiEps_of_ge hε ht
  rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic (ε ^ 2) ∪ Set.Ici (ε ^ 2) from
    (Set.Iic_union_Ici_of_le le_rfl).symm]
  exact hc₁.union_of_isClosed hc₂ isClosed_Iic isClosed_Ici

/-- The derivative formula for `psiEps ε p` on `[0, ∞)`. -/
noncomputable def psiEpsDeriv (ε p t : ℝ) : ℝ := (p / 2) / max (ε ^ (2 - p)) (t ^ ((2 - p) / 2))

/-- Definitional unfolding of `psiEpsDeriv`. -/
theorem psiEpsDeriv_def (ε p t : ℝ) :
    psiEpsDeriv ε p t = (p / 2) / max (ε ^ (2 - p)) (t ^ ((2 - p) / 2)) := rfl

/-- Positivity of `psiEpsDeriv ε p t` for `0 < ε` and `p ∈ (0, 1)`. -/
theorem psiEpsDeriv_pos {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) (t : ℝ) :
    0 < psiEpsDeriv ε p t := by
  rw [psiEpsDeriv_def]; have := hp.1
  have : 0 < max (ε ^ (2 - p)) (t ^ ((2 - p) / 2)) := lt_max_of_lt_left (Real.rpow_pos_of_pos hε _)
  positivity

/-- Value of `psiEpsDeriv ε p t` on `[0, ε ^ 2]`. -/
theorem psiEpsDeriv_of_le {ε p t : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1)
    (ht0 : 0 ≤ t) (ht : t ≤ ε ^ 2) : psiEpsDeriv ε p t = (p / 2) / ε ^ (2 - p) := by
  rw [psiEpsDeriv_def, max_eq_left
    ((sq_rpow_half hε.le (2 - p)) ▸ Real.rpow_le_rpow ht0 ht (by linarith [hp.2]))]

/-- Value of `psiEpsDeriv ε p t` on `[ε ^ 2, ∞)`. -/
theorem psiEpsDeriv_of_ge {ε p t : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) (ht : ε ^ 2 ≤ t) :
    psiEpsDeriv ε p t = (p / 2) * t ^ (p / 2 - 1) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hε) ht
  have hge := (sq_rpow_half hε.le (2 - p)) ▸ Real.rpow_le_rpow (sq_nonneg ε) ht (by linarith [hp.2])
  rw [psiEpsDeriv_def, max_eq_right hge, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]; congr 2; ring

/-- Expression for `psiEpsDeriv ε p (|x| ^ 2)`. -/
theorem psiEpsDeriv_sq {ε p : ℝ} (x : ℝ) :
    psiEpsDeriv ε p (|x| ^ 2) = (p / 2) / max (ε ^ (2 - p)) (|x| ^ (2 - p)) := by
  rw [psiEpsDeriv_def, sq_rpow_half (abs_nonneg x) (2 - p)]

/-- `psiEps ε p` is differentiable at every `t ≥ 0` with derivative `psiEpsDeriv ε p t`. -/
theorem hasDerivAt_psiEps {ε p t : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    HasDerivAt (psiEps ε p) (psiEpsDeriv ε p t) t := by
  have h1 (s : ℝ) : HasDerivAt (fun u ↦ (p / 2) * (u / ε ^ (2 - p))) ((p / 2) / ε ^ (2 - p)) s := by
    rw [show (fun u ↦ (p / 2) * (u / ε ^ (2 - p))) = fun u ↦ ((p / 2) / ε ^ (2 - p)) * u from
      funext fun u ↦ by ring]; simpa using (hasDerivAt_id s).const_mul ((p / 2) / ε ^ (2 - p))
  rcases lt_trichotomy t (ε ^ 2) with hlt | rfl | hgt
  · rw [psiEpsDeriv_of_le hε hp ht hlt.le]; exact (h1 t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun _ hu ↦ psiEps_of_le (le_of_lt hu))
  · rw [psiEpsDeriv_of_le hε hp (sq_nonneg ε) le_rfl]
    have h2 : HasDerivAt (fun u ↦ u ^ (p / 2) - (1 - p / 2) * ε ^ p)
        ((p / 2) / ε ^ (2 - p)) (ε ^ 2) := by
      convert (Real.hasDerivAt_rpow_const (x := ε ^ 2) (p := p / 2)
        (Or.inl (sq_pos_of_pos hε).ne')).sub_const ((1 - p / 2) * ε ^ p) using 1
      rw [← Real.rpow_natCast ε 2, Nat.cast_ofNat, ← Real.rpow_mul hε.le,
        show (2 : ℝ) * (p / 2 - 1) = -(2 - p) by ring, Real.rpow_neg hε.le, div_eq_mul_inv]
    rw [← hasDerivWithinAt_univ, show (Set.univ : Set ℝ) = Set.Iic (ε ^ 2) ∪ Set.Ici (ε ^ 2) from
      (Set.Iic_union_Ici_of_le le_rfl).symm]
    exact ((h1 (ε ^ 2)).hasDerivWithinAt.congr (fun _ hu ↦ psiEps_of_le hu)
      (psiEps_of_le le_rfl)).union (h2.hasDerivWithinAt.congr (fun _ hu ↦ psiEps_of_ge hε hu)
        (psiEps_of_ge hε le_rfl))
  · rw [psiEpsDeriv_of_ge hε hp hgt.le]
    have h2 := (Real.hasDerivAt_rpow_const (p := p / 2)
      (Or.inl ((sq_pos_of_pos hε).trans hgt).ne')).sub_const ((1 - p / 2) * ε ^ p)
    exact h2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun _ hu ↦ psiEps_of_ge hε hu.le)

/-- `psiEps ε p` has derivative `psiEpsDeriv ε p t` within `[0, ∞)`. -/
theorem hasDerivWithinAt_psiEps_Ici {ε p t : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1)
    (ht : 0 ≤ t) : HasDerivWithinAt (psiEps ε p) (psiEpsDeriv ε p t) (Set.Ici 0) t :=
  (hasDerivAt_psiEps hε hp ht).hasDerivWithinAt

/-- Concavity of `psiEps ε p` on `[0, ∞)` for `0 < ε` and `p ∈ (0, 1)`. -/
theorem concaveOn_psiEps {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) :
    ConcaveOn ℝ (Set.Ici 0) (psiEps ε p) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (continuous_psiEps hε hp).continuousOn ?_ ?_
  · rw [interior_Ici]
    exact fun t ht ↦ (hasDerivAt_psiEps hε hp (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro x hx y hy hxy
    rw [(hasDerivAt_psiEps hε hp (le_of_lt hx)).deriv,
      (hasDerivAt_psiEps hε hp (le_of_lt hy)).deriv]
    have hpow := Real.rpow_le_rpow (le_of_lt hx) hxy (by linarith [hp.2] : 0 ≤ (2 - p) / 2)
    exact div_le_div_of_nonneg_left (half_pos hp.1).le
      (lt_max_of_lt_left (Real.rpow_pos_of_pos hε _)) (max_le (le_max_left _ _)
        (hpow.trans (le_max_right _ _)))

/-- Concave tangent inequality for `psiEps` on `[0, ∞)`. -/
theorem psiEps_sub_le_mul {ε p u v : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : psiEps ε p v - psiEps ε p u ≤ psiEpsDeriv ε p u * (v - u) := by
  have hconc := concaveOn_psiEps hε hp; have hd := hasDerivAt_psiEps hε hp hu
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hs := hconc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv) huv hd
    rw [slope_def_field] at hs; exact (div_le_iff₀ (sub_pos.mpr huv)).mp hs
  · simp
  · have hs := hconc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hv) (Set.mem_Ici.mpr hu) hvu hd
    rw [slope_def_field] at hs; linarith [(le_div_iff₀ (sub_pos.mpr hvu)).mp hs]

/-- Concave tangent inequality for `psiEps` evaluated at squared magnitudes. -/
theorem psiEps_sq_sub_le {ε p a b : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) :
    psiEps ε p (|b| ^ 2) - psiEps ε p (|a| ^ 2) ≤
      ((1 / 2) * p / max (ε ^ (2 - p)) (|a| ^ (2 - p))) * (|b| ^ 2 - |a| ^ 2) := by
  have h := psiEps_sub_le_mul hε hp (sq_nonneg |a|) (sq_nonneg |b|)
  rwa [psiEpsDeriv_sq, show p / 2 = (1 / 2) * p by ring] at h

/-- Quadratic upper bound `psiEps ε p (|x| ^ 2) ≤ (p / 2) * |x| ^ 2 / ε ^ (2 - p)`. -/
theorem psiEps_sq_le_quad {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    psiEps ε p (|x| ^ 2) ≤ (p / 2) * |x| ^ 2 / ε ^ (2 - p) := by
  have h := psiEps_sub_le_mul hε hp le_rfl (sq_nonneg |x|)
  rw [psiEps_zero, sub_zero, sub_zero, psiEpsDeriv_of_le hε hp le_rfl (sq_nonneg ε)] at h
  simpa [div_mul_eq_mul_div] using h

/-- Power upper bound `psiEps ε p (|x| ^ 2) ≤ |x| ^ p` for all `ε > 0`, `p ∈ (0, 1)`. -/
theorem psiEps_sq_le_rpow {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    psiEps ε p (|x| ^ 2) ≤ |x| ^ p := by
  rcases le_or_gt |x| ε with hle | hgt
  · rw [psiEps_of_le (pow_le_pow_left₀ (abs_nonneg x) hle 2)]
    rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hxpos
    · simp [← hx0, Real.zero_rpow hp.1.ne']
    · have hpow := Real.rpow_le_rpow hxpos.le hle (by linarith [hp.2] : 0 ≤ 2 - p)
      have hdiv : |x| ^ 2 / ε ^ (2 - p) ≤ |x| ^ p := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hε _)]
        calc |x| ^ 2 = |x| ^ (p + (2 - p)) := by
              rw [← Real.rpow_natCast |x| 2, Nat.cast_ofNat, add_sub_cancel]
          _ = |x| ^ p * |x| ^ (2 - p) := Real.rpow_add hxpos p (2 - p)
          _ ≤ |x| ^ p * ε ^ (2 - p) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hxpos.le p)
      exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hε.le _))
        (by linarith [hp.2])).trans hdiv
  · rw [psiEps_of_ge hε (pow_le_pow_left₀ hε.le hgt.le 2), sq_rpow_half (abs_nonneg x) p]
    linarith [mul_nonneg (by linarith [hp.2] : 0 ≤ 1 - p / 2) (Real.rpow_nonneg hε.le p)]

/-- Lower bound `|x| ^ p - ε ^ p ≤ psiEps ε p (|x| ^ 2)` valid for all `x : ℝ`. -/
theorem rpow_sub_le_psiEps_sq {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    |x| ^ p - ε ^ p ≤ psiEps ε p (|x| ^ 2) := by
  rcases le_or_gt |x| ε with hle | hgt
  · exact (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg x) hle hp.1.le)).trans
      (psiEps_nonneg hε hp (sq_nonneg |x|))
  · rw [psiEps_of_ge hε (pow_le_pow_left₀ hε.le hgt.le 2), sq_rpow_half (abs_nonneg x) p]
    linarith [mul_le_of_le_one_left (Real.rpow_nonneg hε.le p) (by linarith [hp.1] : 1 - p / 2 ≤ 1)]

/-- Coercivity lower bound on `|x| ≤ ε` for general `ε > 0`. -/
theorem psiEps_sq_ge_of_le_eps {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) {x : ℝ}
    (hx : |x| ≤ ε) : (p / (2 * max ε (ε ^ 2))) * |x| ^ 2 ≤ psiEps ε p (|x| ^ 2) := by
  rw [psiEps_of_le (pow_le_pow_left₀ (abs_nonneg x) hx 2)]
  calc (p / (2 * max ε (ε ^ 2))) * |x| ^ 2 = (p / 2) * (|x| ^ 2 / max ε (ε ^ 2)) := by ring
    _ ≤ (p / 2) * (|x| ^ 2 / ε ^ (2 - p)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        (sq_nonneg _) (Real.rpow_pos_of_pos hε _) (rpow_two_sub_le_max hε hp)) (half_pos hp.1).le

/-- Uniform `ε ∈ (0, 1]` lower bound on `|x| ≤ ε`: `(p / 2) * |x| ^ 2 ≤ psiEps ε p (|x| ^ 2)`. -/
theorem psiEps_sq_ge_of_le_eps_unit {ε p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hp : p ∈ Set.Ioo 0 1) {x : ℝ} (hx : |x| ≤ ε) :
    (p / 2) * |x| ^ 2 ≤ psiEps ε p (|x| ^ 2) := by
  have hmax : max ε (ε ^ 2) ≤ 1 := max_le hε1 (by nlinarith)
  have hle : p / 2 ≤ p / (2 * max ε (ε ^ 2)) := by
    rw [div_le_div_iff₀ two_pos (mul_pos two_pos (lt_max_of_lt_left hε))]; nlinarith [hp.1]
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg |x|)).trans (psiEps_sq_ge_of_le_eps hε hp hx)

/-- Coercivity lower bound on `ε ≤ |x|`: `(p / 2) * |x| ^ p ≤ psiEps ε p (|x| ^ 2)`. -/
theorem psiEps_sq_ge_of_ge_eps {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) {x : ℝ}
    (hx : ε ≤ |x|) : (p / 2) * |x| ^ p ≤ psiEps ε p (|x| ^ 2) := by
  rw [psiEps_of_ge hε (pow_le_pow_left₀ hε.le hx 2), sq_rpow_half (abs_nonneg x) p]
  have heps_le : ε ^ p ≤ |x| ^ p := Real.rpow_le_rpow hε.le hx hp.1.le
  nlinarith [show 0 ≤ 1 - p / 2 by linarith [hp.2]]

/-- Coordinate-level uniform `ℓ²`-coercivity bound when `psiEps ε p (|x| ^ 2) ≤ C`. -/
theorem sq_le_const_mul_psiEps_sq {ε p₀ p C x : ℝ} (hε : 0 < ε) (hp₀ : 0 < p₀)
    (hp_lo : p₀ ≤ p) (hp_hi : p < 1) (hψ : psiEps ε p (|x| ^ 2) ≤ C) :
    |x| ^ 2 ≤ (2 * max (max 1 ((2 * C / p₀) ^ (1 / p₀)) ^ 2) (max ε (ε ^ 2)) / p₀) *
      psiEps ε p (|x| ^ 2) := by
  have hp : p ∈ Set.Ioo 0 1 := ⟨hp₀.trans_le hp_lo, hp_hi⟩
  set R : ℝ := max 1 ((2 * C / p₀) ^ (1 / p₀)); have hR1 : 1 ≤ R := le_max_left _ _
  have hnonneg : 0 ≤ psiEps ε p (|x| ^ 2) := psiEps_nonneg hε hp (sq_nonneg |x|)
  rcases le_or_gt |x| ε with hle | hgt
  · have hden_pos : 0 < max ε (ε ^ 2) := lt_max_of_lt_left hε
    have h1 := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp_lo (by positivity))
      (sq_nonneg _)).trans (psiEps_sq_ge_of_le_eps hε hp hle)
    have hcoeff : |x| ^ 2 ≤ (2 * max ε (ε ^ 2) / p₀) * psiEps ε p (|x| ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1; linarith
    exact hcoeff.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le) hp₀.le) hnonneg)
  · have h1 : (p₀ / 2) * |x| ^ p ≤ psiEps ε p (|x| ^ 2) :=
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg x) _)).trans
        (psiEps_sq_ge_of_ge_eps hε hp hgt.le)
    have hx_le_R : |x| ≤ R := by
      rcases le_or_gt |x| 1 with hx1 | hx1
      · exact hx1.trans hR1
      · have hx_p0 : |x| ^ p₀ ≤ 2 * C / p₀ := (Real.rpow_le_rpow_of_exponent_le hx1.le hp_lo).trans
          ((le_div_iff₀ hp₀).mpr (by linarith [h1.trans hψ]))
        calc |x| = (|x| ^ p₀) ^ (1 / p₀) := by
              rw [← Real.rpow_mul (abs_nonneg x), mul_one_div_cancel hp₀.ne', Real.rpow_one]
          _ ≤ (2 * C / p₀) ^ (1 / p₀) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg x) _) hx_p0 (by positivity)
          _ ≤ R := le_max_right _ _
    have h1_le := Real.rpow_le_rpow (abs_nonneg x) hx_le_R (by linarith [hp.2] : 0 ≤ 2 - p)
    have h2_le : R ^ (2 - p) ≤ R ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [hp.1] : 2 - p ≤ 2)
      rwa [Real.rpow_two] at this
    have hsq_rpow : |x| ^ 2 ≤ R ^ 2 * |x| ^ p := by
      rw [← Real.rpow_natCast |x| 2, Nat.cast_ofNat, show (2 : ℝ) = (2 - p) + p by ring,
        Real.rpow_add (hε.trans hgt)]
      exact mul_le_mul_of_nonneg_right (h1_le.trans h2_le) (Real.rpow_nonneg (abs_nonneg x) _)
    have hcoeff : |x| ^ 2 ≤ (2 * R ^ 2 / p₀) * psiEps ε p (|x| ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp₀]; nlinarith
    exact hcoeff.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) two_pos.le) hp₀.le) hnonneg)

private lemma abs_psiEpsDeriv_sq_sub_le {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) (a b : ℝ) :
    |psiEpsDeriv ε p (|b| ^ 2) - psiEpsDeriv ε p (|a| ^ 2)| ≤
      max (ε ^ (-2 : ℝ)) (ε ^ (-3 : ℝ)) * |b - a| := by
  let g : ℝ → ℝ := fun r ↦ (p / 2) * r ^ (p - 2)
  set L : ℝ := max (ε ^ (-2 : ℝ)) (ε ^ (-3 : ℝ))
  have hL : 0 ≤ L := le_max_of_le_left (Real.rpow_nonneg hε.le _)
  have hg_diff : ∀ r ∈ Set.Ici ε,
      HasDerivWithinAt g ((p / 2) * (p - 2) * r ^ (p - 3)) (Set.Ici ε) r := fun r hr ↦ by
    convert ((Real.hasDerivAt_rpow_const (x := r) (p := p - 2)
      (Or.inl (lt_of_lt_of_le hε hr).ne')).const_mul (p / 2)).hasDerivWithinAt using 1; ring_nf
  have hbound : ∀ r ∈ Set.Ici ε, ‖(p / 2) * (p - 2) * r ^ (p - 3)‖₊ ≤ L.toNNReal := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hε hr
    have hp_prod : |(p / 2) * (p - 2)| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hp.1, hp.2]
    have hrpow_le : r ^ (p - 3) ≤ ε ^ (p - 3) := by
      rw [show p - 3 = -(3 - p) by ring, Real.rpow_neg hr_pos.le, Real.rpow_neg hε.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε _) (Real.rpow_le_rpow hε.le hr (by linarith [hp.2]))
    have heps_le : ε ^ (p - 3) ≤ L := by
      rcases le_or_gt ε 1 with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_ge hε h1 (by linarith [hp.1])).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [hp.2])).trans (le_max_left _ _)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal L hL]; change |(p / 2) * (p - 2) * r ^ (p - 3)| ≤ L
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hr_pos.le _) hp_prod).trans
      (hrpow_le.trans heps_le)
  have hval (x : ℝ) : psiEpsDeriv ε p (|x| ^ 2) = g (max ε |x|) := by
    rw [psiEpsDeriv_sq]
    have hmax_rpow : max (ε ^ (2 - p)) (|x| ^ (2 - p)) = (max ε |x|) ^ (2 - p) := by
      rcases le_or_gt ε |x| with h | h
      · rw [max_eq_right (Real.rpow_le_rpow hε.le h (by linarith [hp.2])), max_eq_right h]
      · have hle := Real.rpow_le_rpow (abs_nonneg x) h.le (by linarith [hp.2] : 0 ≤ 2 - p)
        rw [max_eq_left hle, max_eq_left h.le]
    rw [hmax_rpow, div_eq_mul_inv, ← Real.rpow_neg (le_max_of_le_left hε.le)]
    simp [g, sub_eq_neg_add, add_comm]
  rw [hval b, hval a, ← Real.dist_eq]
  have hlip := (convex_Ici ε).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hg_diff hbound
  refine (hlip.dist_le_mul (max ε |b|) (le_max_left _ _) (max ε |a|) (le_max_left _ _)).trans ?_
  rw [Real.coe_toNNReal L hL, Real.dist_eq]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (abs_abs_sub_abs_le_abs_sub b a)) hL
  have hna := neg_le_abs (|b| - |a|); have hla := le_abs_self (|b| - |a|)
  rcases le_total ε |b| with hb | hb <;> rcases le_total ε |a| with ha | ha
  · rw [max_eq_right hb, max_eq_right ha]
  · rw [max_eq_right hb, max_eq_left ha]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left hb, max_eq_right ha]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left hb, max_eq_left ha, sub_self, abs_zero]; exact abs_nonneg _

end SmoothedPenalty

/-! ### Regularized functional, diagonal weights, optimality condition, and iteration -/

section Functional

private lemma l2_summable_sq (x : ℓ²) : Summable fun k ↦ |x k| ^ 2 := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using
    (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma l2_norm_sq_eq_tsum (x : ℓ²) : ‖x‖ ^ 2 = ∑' k, |x k| ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma psiEpsDeriv_sq_le_bound {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p ∧ p < 1) (x : ℝ) :
    psiEpsDeriv ε p (|x| ^ 2) ≤ 1 / (2 * min ε (ε ^ 2)) := by
  rw [psiEpsDeriv_sq]; have hmin_pos : 0 < min ε (ε ^ 2) := lt_min hε (sq_pos_of_pos hε)
  calc (p / 2) / max (ε ^ (2 - p)) (|x| ^ (2 - p)) ≤ (1 / 2) / min ε (ε ^ 2) :=
        div_le_div₀ (by norm_num) (by linarith [hp.2]) hmin_pos
          ((min_eps_sq_le_rpow hε hp).trans (le_max_left _ _))
    _ = 1 / (2 * min ε (ε ^ 2)) := by ring

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The flexible sparsity domain consisting of `ℓ²` sequences with `∑_k |x_k|^{p_k} < ∞`. -/
def MemFlexLp (p : ℕ → ℝ) (x : ℓ²) : Prop := Summable fun k ↦ |x k| ^ (p k)

/-- Definitional unfolding of `MemFlexLp`. -/
theorem memFlexLp_def (p : ℕ → ℝ) (x : ℓ²) :
    MemFlexLp p x ↔ Summable fun k ↦ |x k| ^ (p k) := Iff.rfl

/-- Zero belongs to `MemFlexLp p` whenever `∀ k, p k ≠ 0`. -/
theorem memFlexLp_zero {p : ℕ → ℝ} (hp : ∀ k, p k ≠ 0) : MemFlexLp p (0 : ℓ²) := by
  rw [memFlexLp_def]; simp [Real.zero_rpow (hp _), summable_zero]

/-- Any sequence `u : ℕ → ℝ` with `∑_k |u_k|^{p_k} < ∞` and `p_k ∈ (0, 2]` lies in `ℓ²`. -/
theorem memℓp_two_of_summable_rpow {p u : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k ≤ 2)
    (hu : Summable fun k ↦ |u k| ^ (p k)) : Memℓp u 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  rw [← summable_nat_add_iff N] at hu ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hu
  have hle1 : |u (k + N)| ≤ 1 := by
    by_contra! hgt
    linarith [Real.one_le_rpow hgt.le (hp (k + N)).1.le, hN (k + N) (Nat.le_add_left N k)]
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using
    Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (u (k + N))) hle1 (hp (k + N)).1.le (hp (k + N)).2

/-- Summability of `k ↦ psiEps ε (p k) (|x k| ^ 2)` for every `x ∈ ℓ²`. -/
theorem summable_psiEps_sq {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) : Summable fun k ↦ psiEps ε (p k) (|x k| ^ 2) := by
  have hmin_pos : 0 < min ε (ε ^ 2) := lt_min hε (sq_pos_of_pos hε)
  refine Summable.of_nonneg_of_le (fun k ↦ psiEps_nonneg hε (hp k) (sq_nonneg _)) (fun k ↦ ?_)
    ((l2_summable_sq x).mul_left (1 / (2 * min ε (ε ^ 2))))
  calc psiEps ε (p k) (|x k| ^ 2) ≤ (p k / 2) * |x k| ^ 2 / ε ^ (2 - p k) :=
        psiEps_sq_le_quad hε (hp k) (x k)
    _ ≤ (1 / 2) * |x k| ^ 2 / min ε (ε ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [(hp k).2]) (sq_nonneg _))
          (inv_anti₀ hmin_pos (min_eps_sq_le_rpow hε (hp k))) (by positivity) (by positivity)
    _ = (1 / (2 * min ε (ε ^ 2))) * |x k| ^ 2 := by ring

section RegObjs
variable (A : ℓ² →L[ℝ] Y) (y : Y)

/-- The smoothed regularized objective `J_ε(x) = (1/2) ‖Ax - y‖² + α ∑' k, Ψ_{ε, p_k}(|x_k|²)`. -/
noncomputable def regObjEps (α ε : ℝ) (p : ℕ → ℝ) (x : ℓ²) : ℝ :=
  (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑' k, psiEps ε (p k) (|x k| ^ 2)

/-- Definitional unfolding of `regObjEps`. -/
theorem regObjEps_def (α ε : ℝ) (p : ℕ → ℝ) (x : ℓ²) : regObjEps A y α ε p x =
    (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑' k, psiEps ε (p k) (|x k| ^ 2) := rfl

/-- Evaluation of `regObjEps` at `0`. -/
@[simp] theorem regObjEps_zero (α ε : ℝ) (p : ℕ → ℝ) :
    regObjEps A y α ε p 0 = (1 / 2) * ‖y‖ ^ 2 := by simp [regObjEps_def]

/-- Nonnegativity of `regObjEps`. -/
theorem regObjEps_nonneg {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) : 0 ≤ regObjEps A y α ε p x := by
  rw [regObjEps_def]
  have : 0 ≤ ∑' k, psiEps ε (p k) (|x k| ^ 2) :=
    tsum_nonneg fun k ↦ psiEps_nonneg hε (hp k) (sq_nonneg _)
  positivity

/-- The unsmoothed flexible sparsity Tikhonov functional. -/
noncomputable def regObjZero (α : ℝ) (p : ℕ → ℝ) (x : ℓ²) : ℝ :=
  (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑' k, |x k| ^ (p k)

/-- Definitional unfolding of `regObjZero`. -/
theorem regObjZero_def (α : ℝ) (p : ℕ → ℝ) (x : ℓ²) :
    regObjZero A y α p x = (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑' k, |x k| ^ (p k) := rfl

/-- For `x ∈ MemFlexLp p`, `regObjEps` is bounded above by `regObjZero`. -/
theorem regObjEps_le_regObjZero {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) {x : ℓ²} (hx : MemFlexLp p x) :
    regObjEps A y α ε p x ≤ regObjZero A y α p x := by
  rw [regObjEps_def, regObjZero_def]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((summable_psiEps_sq hε hp x).tsum_le_tsum (fun k ↦ psiEps_sq_le_rpow hε (hp k) (x k)) hx) hα)

private lemma regObjEps_norm_le_of_sublevel {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {p : ℕ → ℝ}
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {M : ℝ} {x : ℓ²}
    (hx : regObjEps A y α ε p x ≤ M) :
    ‖x‖ ≤ √((2 * max (max 1 ((2 * max 0 (M / α) / p₀) ^ (1 / p₀)) ^ 2) (max ε (ε ^ 2)) / p₀) *
      max 0 (M / α)) := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  set C : ℝ := max 0 (M / α)
  set K : ℝ := 2 * max (max 1 ((2 * C / p₀) ^ (1 / p₀)) ^ 2) (max ε (ε ^ 2)) / p₀
  have hK : 0 ≤ K := div_nonneg (mul_nonneg two_pos.le (le_max_of_le_left (sq_nonneg _))) hp₀.le
  have hsum : ∑' k, psiEps ε (p k) (|x k| ^ 2) ≤ C := by
    have : 0 ≤ (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 := by positivity
    exact ((le_div_iff₀' hα).mpr (by linarith [regObjEps_def A y α ε p x])).trans (le_max_right _ _)
  have hsumm := summable_psiEps_sq hε hp' x
  have hnorm_sq : ‖x‖ ^ 2 ≤ K * C := calc
    ‖x‖ ^ 2 = ∑' k, |x k| ^ 2 := l2_norm_sq_eq_tsum x
    _ ≤ ∑' k, K * psiEps ε (p k) (|x k| ^ 2) := (l2_summable_sq x).tsum_le_tsum (fun k ↦
        sq_le_const_mul_psiEps_sq hε hp₀ (hp k).1 (hp k).2
          ((hsumm.le_tsum k fun j _ ↦ psiEps_nonneg hε (hp' j) (sq_nonneg _)).trans hsum))
        (hsumm.mul_left K)
    _ = K * ∑' k, psiEps ε (p k) (|x k| ^ 2) := tsum_mul_left
    _ ≤ K * C := mul_le_mul_of_nonneg_left hsum hK
  rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hnorm_sq

/-- Uniform `ℓ²` sublevel boundedness of `regObjEps` for `ε ∈ (0, 1]`. -/
theorem regObjEps_coercive_l2_uniform {α : ℝ} (hα : 0 < α) {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℓ², regObjEps A y α ε p x ≤ M → ‖x‖ ≤ R := by
  set C : ℝ := max 0 (M / α); set R₀ : ℝ := max 1 ((2 * C / p₀) ^ (1 / p₀))
  refine ⟨√((2 * R₀ ^ 2 / p₀) * C), Real.sqrt_nonneg _, fun ε hε x hx ↦
    (regObjEps_norm_le_of_sublevel A y hα hε.1 hp₀ hp hx).trans (Real.sqrt_le_sqrt ?_)⟩
  have hmax_eps : max ε (ε ^ 2) ≤ 1 := max_le hε.2 (by nlinarith [hε.1, hε.2])
  rw [max_eq_left (hmax_eps.trans (one_le_pow₀ (le_max_left _ _)))]

/-- Sublevel sets of `regObjEps` are bounded in `ℓ²` for every `ε > 0`. -/
theorem regObjEps_coercive_l2 {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (M : ℝ) :
    Bornology.IsBounded {x : ℓ² | regObjEps A y α ε p x ≤ M} :=
  isBounded_iff_forall_norm_le.mpr ⟨_, fun _ hx ↦ regObjEps_norm_le_of_sublevel A y hα hε hp₀ hp hx⟩

end RegObjs

/-- Componentwise diagonal reweighting sequence `α p_k / max(ε^{2-p_k}, |x_k|^{2-p_k})`. -/
noncomputable def weightSeq (α ε : ℝ) (p : ℕ → ℝ) (x : ℓ²) (k : ℕ) : ℝ :=
  α * p k / max (ε ^ (2 - p k)) (|x k| ^ (2 - p k))

/-- Definitional unfolding of `weightSeq`. -/
theorem weightSeq_def (α ε : ℝ) (p : ℕ → ℝ) (x : ℓ²) (k : ℕ) :
    weightSeq α ε p x k = α * p k / max (ε ^ (2 - p k)) (|x k| ^ (2 - p k)) := rfl

/-- Nonnegativity of `weightSeq`. -/
theorem weightSeq_nonneg {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) (k : ℕ) : 0 ≤ weightSeq α ε p x k := by
  rw [weightSeq_def]; have : 0 < max (ε ^ (2 - p k)) (|x k| ^ (2 - p k)) :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos hε _)
  have : 0 ≤ p k := (hp k).1.le; positivity

/-- Uniform upper bound on `|weightSeq α ε p x k|` independent of `x` and `k`. -/
theorem abs_weightSeq_le (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1)
    (x : ℓ²) (k : ℕ) : |weightSeq α ε p x k| ≤ |α| / min ε (ε ^ 2) := by
  rw [weightSeq_def, abs_div, abs_mul]
  have hden_pos : 0 < max (ε ^ (2 - p k)) (|x k| ^ (2 - p k)) :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos hε _)
  exact div_le_div₀ (abs_nonneg α)
    (mul_le_of_le_one_right (abs_nonneg α) (abs_le.mpr ⟨by linarith [(hp k).1], (hp k).2.le⟩))
    (lt_min hε (sq_pos_of_pos hε))
    ((abs_of_pos hden_pos).symm ▸ (min_eps_sq_le_rpow hε (hp k)).trans (le_max_left _ _))

/-- Uniform strictly positive lower bound on `weightSeq α ε p x k` when `‖x‖ ≤ B`. -/
theorem weightSeq_ge_of_norm_le {α ε B : ℝ} (hα : 0 < α) (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℓ²} (hxB : ‖x‖ ≤ B) (k : ℕ) :
    α * p₀ / max (max 1 (ε ^ 2)) (max 1 B ^ 2) ≤ weightSeq α ε p x k := by
  rw [weightSeq_def]; have h2p : 2 - p k ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨by linarith [(hp k).2], by linarith [hp₀.trans_le (hp k).1]⟩
  have heps_le : ε ^ (2 - p k) ≤ max 1 (ε ^ 2) := by
    rcases le_or_gt ε 1 with h1 | h1
    · exact ((Real.rpow_le_rpow hε.le h1 (by linarith [h2p.1])).trans_eq (Real.one_rpow _)).trans
        (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le h1.le h2p.2).trans_eq (Real.rpow_two ε)).trans
        (le_max_right _ _)
  have hx_le : |x k| ^ (2 - p k) ≤ max 1 B ^ 2 := by
    have hxk : |x k| ≤ max 1 B := by simpa [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x k).trans (hxB.trans (le_max_right 1 B))
    calc |x k| ^ (2 - p k) ≤ (max 1 B) ^ (2 - p k) :=
          Real.rpow_le_rpow (abs_nonneg _) hxk (by linarith [h2p.1])
      _ ≤ (max 1 B) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 B) h2p.2
      _ = max 1 B ^ 2 := Real.rpow_two _
  exact div_le_div₀ (mul_nonneg hα.le (hp₀.trans_le (hp k).1).le)
    (mul_le_mul_of_nonneg_left (hp k).1 hα.le) (lt_max_of_lt_left (Real.rpow_pos_of_pos hε _))
    (max_le (heps_le.trans (le_max_left _ _)) (hx_le.trans (le_max_right _ _)))

/-- The weight sequence bundled in `ℓ^∞(ℕ, ℝ)`. -/
noncomputable def weightLinf (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨weightSeq α ε p x, memℓp_infty ⟨|α| / min ε (ε ^ 2), by
    rintro _ ⟨k, rfl⟩; simpa [Real.norm_eq_abs] using abs_weightSeq_le α hε hp x k⟩⟩

/-- Coordinate evaluation of `weightLinf`. -/
@[simp] theorem weightLinf_apply (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) (k : ℕ) :
    weightLinf α hε hp x k = weightSeq α ε p x k := rfl

/-- The bounded diagonal reweighting operator on `ℓ²` associated with `x`. -/
noncomputable def weightOp (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) : ℓ² →L[ℝ] ℓ² := lp.diagonalCLM (weightLinf α hε hp x)

/-- Coordinate evaluation of `weightOp`. -/
@[simp] theorem weightOp_apply (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x u : ℓ²) (k : ℕ) :
    weightOp α hε hp x u k = weightSeq α ε p x k * u k := by simp [weightOp]

/-- Inner product representation of `weightOp`. -/
theorem inner_weightOp_apply (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x u v : ℓ²) :
    ⟪weightOp α hε hp x u, v⟫_ℝ = ∑' k, weightSeq α ε p x k * u k * v k := by
  rw [lp.inner_eq_tsum]; exact tsum_congr fun k ↦ by simp [mul_comm, mul_assoc]

end Functional

section OptimalityAndIteration

private lemma data_fidelity_weak_lsc {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : ℓ² →L[ℝ] Y) (y : Y) {F : Filter ℕ} {u : ℕ → ℓ²} {x : ℓ²}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ ℓ² (u n)) F (𝓝 (toWeakSpace ℝ ℓ² x))) :
    ∀ δ > 0, ∀ᶠ n in F, (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 - δ ≤ (1 / 2 : ℝ) * ‖A (u n) - y‖ ^ 2 := by
  have hweak : Tendsto (fun n ↦ ⟪A x - y, A (u n) - A x⟫_ℝ) F (𝓝 0) := by
    have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
      ((innerSL ℝ (E := Y) (A x - y)).comp A)
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_right, inner_sub_left]
      using h.sub_const ⟪A x - y, A x⟫_ℝ
  intro δ hδ; filter_upwards [hweak.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ))] with n hn
  rw [show A (u n) - y = (A x - y) + (A (u n) - A x) by abel, norm_add_sq_real]
  linarith [mem_Ioi.mp hn, show 0 ≤ (1 / 2 : ℝ) * ‖A (u n) - A x‖ ^ 2 by positivity]

private lemma psiEps_sum_weak_lsc {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1)
    {u : ℕ → ℓ²} {x : ℓ²}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ ℓ² (u n)) atTop (𝓝 (toWeakSpace ℝ ℓ² x))) :
    ∀ δ > 0, ∀ᶠ n in atTop,
      ∑' k, psiEps ε (p k) (|x k| ^ 2) - δ ≤ ∑' k, psiEps ε (p k) (|u n k| ^ 2) := fun δ hδ ↦ by
  have hcoord (k : ℕ) : Tendsto (fun n ↦ u n k) atTop (𝓝 (x k)) := by
    simpa [lp.evalCLM_apply] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((summable_psiEps_sq hε hp x).hasSum.tendsto_sum_nat.eventually
      (Ioi_mem_nhds (sub_lt_self (∑' k, psiEps ε (p k) (|x k| ^ 2)) (half_pos hδ))))
  have hfin_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, psiEps ε (p k) (|u n k| ^ 2)) atTop
      (𝓝 (∑ k ∈ Finset.range K, psiEps ε (p k) (|x k| ^ 2))) :=
    tendsto_finsetSum _ fun k _ ↦
      ((continuous_psiEps hε (hp k)).comp (continuous_abs.pow 2)).tendsto _ |>.comp (hcoord k)
  filter_upwards [hfin_lim.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hδ)))] with n hn
  have := mem_Ioi.mp (hK K le_rfl)
  have := (summable_psiEps_sq hε hp (u n)).sum_le_tsum (Finset.range K)
    fun _ _ ↦ psiEps_nonneg hε (hp _) (sq_nonneg _)
  linarith [mem_Ioi.mp hn]

private lemma isCoercive_normalAddDiag {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : ℓ² →L[ℝ] Y) (D : ℓ² →L[ℝ] ℓ²) {c : ℝ} (hc : 0 < c)
    (hD : ∀ u : ℓ², c * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ) :
    IsCoercive ((innerSL ℝ (E := Y)).bilinearComp A A +
      (innerSL ℝ (E := ℓ²)).bilinearComp D (ContinuousLinearMap.id ℝ _)) := by
  refine ⟨c, hc, fun u ↦ ?_⟩; change c * ‖u‖ * ‖u‖ ≤ ⟪A u, A u⟫_ℝ + ⟪D u, u⟫_ℝ
  have : 0 ≤ ⟪A u, A u⟫_ℝ := real_inner_self_nonneg
  linarith [hD u, show c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 by ring]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Continuous bilinear form defining the weighted quadratic step. -/
noncomputable def iterBilinForm (A : ℓ² →L[ℝ] Y) (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) : ℓ² →L[ℝ] ℓ² →L[ℝ] ℝ :=
  (innerSL ℝ (E := Y)).bilinearComp A A +
    (innerSL ℝ (E := ℓ²)).bilinearComp (weightOp α hε hp x) (ContinuousLinearMap.id ℝ _)

/-- Evaluation of `iterBilinForm`. -/
@[simp] theorem iterBilinForm_apply (A : ℓ² →L[ℝ] Y) (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1) (x u v : ℓ²) :
    iterBilinForm A α hε hp x u v = ⟪A u, A v⟫_ℝ + ⟪weightOp α hε hp x u, v⟫_ℝ := by
  simp [iterBilinForm]

/-- Coercivity of `iterBilinForm` via the uniform lower bound on `weightSeq`. -/
theorem isCoercive_iterBilinForm (A : ℓ² →L[ℝ] Y) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x : ℓ²) :
    IsCoercive (iterBilinForm A α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) x) := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  set c : ℝ := α * p₀ / max (max 1 (ε ^ 2)) (max 1 ‖x‖ ^ 2)
  have hc_pos : 0 < c := by
    have : 0 < max (max 1 (ε ^ 2)) (max 1 ‖x‖ ^ 2) := lt_max_of_lt_left (lt_max_of_lt_left one_pos)
    positivity
  refine isCoercive_normalAddDiag A (weightOp α hε hp' x) hc_pos fun u ↦ ?_
  rw [inner_weightOp_apply, l2_norm_sq_eq_tsum u, ← tsum_mul_left]
  refine ((l2_summable_sq u).mul_left c).tsum_le_tsum (fun k ↦ ?_)
    ((lp.summable_inner (weightOp α hε hp' x u) u).congr fun k ↦ by
      change ⟪(weightOp α hε hp' x u) k, u k⟫_ℝ = _; simp [RCLike.inner_apply, mul_comm])
  rw [sq_abs, sq]
  exact (mul_le_mul_of_nonneg_right (weightSeq_ge_of_norm_le hα hε hp₀ hp (le_refl ‖x‖) k)
    (mul_self_nonneg (u k))).trans_eq (by ring)

section OptTheorems
variable (A : ℓ² →L[ℝ] Y) (y : Y)

/-- Existence of a global minimizer of `regObjEps` on `ℓ²`. -/
theorem exists_isMin_regObjEps {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) :
    ∃ x : ℓ², IsMinOn (regObjEps A y α ε p) Set.univ x := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  set m : ℝ := sInf (Set.range (regObjEps A y α ε p))
  have hbddBelow : BddBelow (Set.range (regObjEps A y α ε p)) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact regObjEps_nonneg A y hα.le hε hp' u⟩
  have hex (n : ℕ) : ∃ u : ℓ², regObjEps A y α ε p u < m + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (lt_add_of_pos_right m (by positivity : 0 < 1 / ((n : ℝ) + 1))); exact ⟨u, hu⟩
  choose u hu using hex
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (regObjEps_coercive_l2 A y hα hε hp₀ hp (m + 1))
  have hu_bdd (n : ℕ) : ‖u n‖ ≤ B := hB (u n) <| by
    have : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    change regObjEps A y α ε p (u n) ≤ m + 1; linarith [hu n]
  obtain ⟨x, -, φ, hφ, hweak⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hu_bdd
  refine ⟨x, isMinOn_iff.mpr fun z _ ↦ (le_of_forall_pos_le_add fun δ hδ ↦ ?_).trans
    (csInf_le hbddBelow (Set.mem_range_self z))⟩
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (data_fidelity_weak_lsc A y hweak (δ / 3) (by positivity))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (psiEps_sum_weak_lsc hε hp' hweak (δ / (3 * α)) (by positivity))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (3 / δ); set k := max N₁ (max N₂ N₃)
  have := hN₁ k (le_max_left _ _)
  have hpen_k : α * ∑' j, psiEps ε (p j) (|x j| ^ 2) - δ / 3 ≤
      α * ∑' j, psiEps ε (p j) (|u (φ k) j| ^ 2) := by
    have := mul_le_mul_of_nonneg_left
      (hN₂ k (le_trans (le_max_left _ _) (le_max_right _ _))) hα.le
    have : α * (δ / (3 * α)) = δ / 3 := by field_simp [hα.ne']
    linarith
  have hu_k : regObjEps A y α ε p (u (φ k)) < m + δ / 3 := by
    have : (N₃ : ℝ) ≤ φ N₃ := by exact_mod_cast hφ.id_le N₃
    have : (φ N₃ : ℝ) ≤ φ k := by
      exact_mod_cast hφ.monotone (le_trans (le_max_right _ _) (le_max_right _ _))
    have h3 : 3 / δ < (φ k : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ] at h3
    have : 1 / ((φ k : ℝ) + 1) < δ / 3 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith [hu (φ k)]
  rw [regObjEps_def] at hu_k ⊢; linarith

variable [CompleteSpace Y]

/-- First-order necessary optimality condition for `regObjEps`. -/
def IsOptCondEps (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1)
    (x : ℓ²) : Prop := A.adjoint (A x) + weightOp α hε hp x x = A.adjoint y

/-- Definitional unfolding of `IsOptCondEps`. -/
theorem isOptCondEps_def (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1)
    (x : ℓ²) :
    IsOptCondEps A y α hε hp x ↔ A.adjoint (A x) + weightOp α hε hp x x = A.adjoint y := Iff.rfl

private lemma psiEps_sq_taylor_bound {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p ∧ p < 1)
    (x₀ h₀ R : ℝ) (hx₀ : |x₀| ≤ R) :
    |psiEps ε p (|x₀ + h₀| ^ 2) - psiEps ε p (|x₀| ^ 2) -
        2 * psiEpsDeriv ε p (|x₀| ^ 2) * x₀ * h₀| ≤
      (1 / (2 * min ε (ε ^ 2)) + 2 * max (ε ^ (-2 : ℝ)) (ε ^ (-3 : ℝ)) * R) * |h₀| ^ 2 := by
  set C₁ : ℝ := 1 / (2 * min ε (ε ^ 2)); set C₂ : ℝ := max (ε ^ (-2 : ℝ)) (ε ^ (-3 : ℝ))
  have hupper := psiEps_sub_le_mul hε hp (sq_nonneg |x₀|) (sq_nonneg |x₀ + h₀|)
  have hlower := psiEps_sub_le_mul hε hp (sq_nonneg |x₀ + h₀|) (sq_nonneg |x₀|)
  rw [show |x₀ + h₀| ^ 2 - |x₀| ^ 2 = 2 * x₀ * h₀ + h₀ ^ 2 by simp only [sq_abs]; ring] at hupper
  rw [show |x₀| ^ 2 - |x₀ + h₀| ^ 2 = -(2 * x₀ * h₀ + h₀ ^ 2) by simp only [sq_abs]; ring] at hlower
  have hmul : psiEpsDeriv ε p (|x₀| ^ 2) * h₀ ^ 2 ≤ C₁ * |h₀| ^ 2 := by
    rw [← sq_abs h₀]
    exact mul_le_mul_of_nonneg_right (psiEpsDeriv_sq_le_bound hε hp x₀) (sq_nonneg _)
  have hC₂0 : 0 ≤ C₂ := le_max_of_le_left (Real.rpow_nonneg hε.le _)
  have hlip : |psiEpsDeriv ε p (|x₀ + h₀| ^ 2) - psiEpsDeriv ε p (|x₀| ^ 2)| ≤ C₂ * |h₀| := by
    simpa [C₂, add_sub_cancel_left] using abs_psiEpsDeriv_sq_sub_le hε hp x₀ (x₀ + h₀)
  have hcross : |(psiEpsDeriv ε p (|x₀ + h₀| ^ 2) - psiEpsDeriv ε p (|x₀| ^ 2)) * x₀ * h₀| ≤
      C₂ * R * |h₀| ^ 2 := by
    rw [abs_mul, abs_mul]; exact (by gcongr : _ ≤ C₂ * |h₀| * R * |h₀|).trans_eq (by ring)
  have hpos_d : 0 ≤ psiEpsDeriv ε p (|x₀ + h₀| ^ 2) * h₀ ^ 2 :=
    mul_nonneg (psiEpsDeriv_pos hε hp _).le (sq_nonneg _)
  have hlow_abs := neg_abs_le
    ((psiEpsDeriv ε p (|x₀ + h₀| ^ 2) - psiEpsDeriv ε p (|x₀| ^ 2)) * x₀ * h₀)
  have : 0 ≤ R := (abs_nonneg x₀).trans hx₀
  have : 0 ≤ 2 * C₂ * R * |h₀| ^ 2 := by positivity
  have : 0 < min ε (ε ^ 2) := lt_min hε (sq_pos_of_pos hε)
  have : 0 ≤ C₁ * |h₀| ^ 2 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Fréchet differentiability of `regObjEps` on `ℓ²`. -/
theorem hasFDerivAt_regObjEps (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) : HasFDerivAt (regObjEps A y α ε p)
      (InnerProductSpace.toDual ℝ ℓ² (A.adjoint (A x - y) + weightOp α hε hp x x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  set C₁ : ℝ := 1 / (2 * min ε (ε ^ 2)); set C₂ : ℝ := max (ε ^ (-2 : ℝ)) (ε ^ (-3 : ℝ))
  set C : ℝ := (1 / 2) * ‖A‖ ^ 2 + |α| * (C₁ + 2 * C₂ * ‖x‖)
  have hC₁ : 0 < C₁ := by have := lt_min hε (sq_pos_of_pos hε); positivity
  have hC₂ : 0 ≤ C₂ := le_max_of_le_left (Real.rpow_nonneg hε.le _)
  have hC_nn : 0 ≤ C := by positivity
  have hC_pos : 0 < C + 1 := by positivity
  intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℓ²)
    (by positivity : 0 < c / (C + 1))] with h hh
  have hnorm_h : ‖h‖ < c / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hquad : (1 / 2 : ℝ) * ‖A (x + h) - y‖ ^ 2 - (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 -
      ⟪A.adjoint (A x - y), h⟫_ℝ = (1 / 2 : ℝ) * ‖A h‖ ^ 2 := by
    rw [show A (x + h) - y = (A x - y) + A h by rw [map_add]; abel, norm_add_sq_real,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm (A h)]; ring
  have hx2 := summable_psiEps_sq hε hp (x + h); have hx1 := summable_psiEps_sq hε hp x
  have hlin : Summable fun k ↦ 2 * psiEpsDeriv ε (p k) (|x k| ^ 2) * x k * h k := by
    have hmul : Summable fun k ↦ |x k| * |h k| := by
      simpa [Real.norm_eq_abs] using
        lp.summable_mul (Real.holderConjugate_iff.mpr (by norm_num)) x h
    refine Summable.of_norm_bounded (hmul.mul_left (2 * C₁)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (psiEpsDeriv_pos hε (hp k) _)]
    have := psiEpsDeriv_sq_le_bound hε (hp k) (x k)
    exact (by gcongr : 2 * psiEpsDeriv ε (p k) (|x k| ^ 2) * |x k| * |h k| ≤
      2 * C₁ * |x k| * |h k|).trans_eq (by ring)
  have hlin_sum : α * ∑' k, 2 * psiEpsDeriv ε (p k) (|x k| ^ 2) * x k * h k =
      ⟪weightOp α hε hp x x, h⟫_ℝ := by
    rw [inner_weightOp_apply, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [weightSeq_def, psiEpsDeriv_sq]; ring
  have hdiff_sum := (hx2.sub hx1).sub hlin
  have hrem_tsum : |∑' k, (psiEps ε (p k) (|(x + h) k| ^ 2) - psiEps ε (p k) (|x k| ^ 2) -
      2 * psiEpsDeriv ε (p k) (|x k| ^ 2) * x k * h k)| ≤ (C₁ + 2 * C₂ * ‖x‖) * ‖h‖ ^ 2 := by
    calc |∑' k, _| ≤ ∑' k, |psiEps ε (p k) (|(x + h) k| ^ 2) - psiEps ε (p k) (|x k| ^ 2) -
            2 * psiEpsDeriv ε (p k) (|x k| ^ 2) * x k * h k| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_sum.norm
      _ ≤ ∑' k, (C₁ + 2 * C₂ * ‖x‖) * |h k| ^ 2 :=
          hdiff_sum.abs.tsum_le_tsum (fun k ↦ psiEps_sq_taylor_bound hε (hp k) (x k) (h k) ‖x‖
            (by simpa [Real.norm_eq_abs] using
              lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x k))
            ((l2_summable_sq h).mul_left _)
      _ = (C₁ + 2 * C₂ * ‖x‖) * ‖h‖ ^ 2 := by rw [tsum_mul_left, l2_norm_sq_eq_tsum]
  have htot_eq : regObjEps A y α ε p (x + h) - regObjEps A y α ε p x -
        (InnerProductSpace.toDual ℝ ℓ² (A.adjoint (A x - y) + weightOp α hε hp x x)) h =
        (1 / 2 : ℝ) * ‖A h‖ ^ 2 + α * ∑' k,
          (psiEps ε (p k) (|(x + h) k| ^ 2) - psiEps ε (p k) (|x k| ^ 2) -
            2 * psiEpsDeriv ε (p k) (|x k| ^ 2) * x k * h k) := by
    simp only [InnerProductSpace.toDual_apply_apply, inner_add_left, regObjEps_def]
    rw [← hlin_sum, (hx2.sub hx1).tsum_sub hlin, hx2.tsum_sub hx1]; linarith
  rw [Real.norm_eq_abs, htot_eq]
  have hbig : |(1 / 2 : ℝ) * ‖A h‖ ^ 2 + α * ∑' k,
      (psiEps ε (p k) (|(x + h) k| ^ 2) - psiEps ε (p k) (|x k| ^ 2) -
        2 * psiEpsDeriv ε (p k) (|x k| ^ 2) * x k * h k)| ≤ C * ‖h‖ ^ 2 := by
    calc |(1 / 2 : ℝ) * ‖A h‖ ^ 2 + α * ∑' k, _|
        ≤ |(1 / 2 : ℝ) * ‖A h‖ ^ 2| + |α * ∑' k, _| := abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (‖A‖ * ‖h‖) ^ 2 + |α| * ((C₁ + 2 * C₂ * ‖x‖) * ‖h‖ ^ 2) := by
          rw [abs_of_nonneg (by positivity), abs_mul]; gcongr; exact A.le_opNorm h
      _ = C * ‖h‖ ^ 2 := by simp [C]; ring
  have h1 : C * ‖h‖ ≤ (C + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
  have h2 : (C + 1) * ‖h‖ ≤ c := by rw [← le_div_iff₀' hC_pos]; exact hnorm_h.le
  exact hbig.trans (by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg h))

/-- Every local minimizer of `regObjEps` satisfies the first-order optimality condition. -/
theorem isOptCondEps_of_isLocalMin (α : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) {x : ℓ²} (hmin : IsLocalMin (regObjEps A y α ε p) x) :
    IsOptCondEps A y α hε hp x := by
  have heq : A.adjoint (A x - y) + weightOp α hε hp x x = 0 :=
    (InnerProductSpace.toDual ℝ ℓ²).injective
      (by simpa using hmin.hasFDerivAt_eq_zero (hasFDerivAt_regObjEps A y α hε hp x))
  rw [isOptCondEps_def, ← sub_eq_zero]; rw [← heq, map_sub]; abel

end OptTheorems

section IterDefs
variable [CompleteSpace Y] (A : ℓ² →L[ℝ] Y) (y : Y)

/-- One step of the monotone iteratively reweighted `ℓ²` scheme, defined via Lax–Milgram. -/
noncomputable def monotoneStep {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x : ℓ²) : ℓ² :=
  (isCoercive_iterBilinForm A hα hε hp₀ hp x).continuousLinearEquivOfBilin.symm (A.adjoint y)

/-- `monotoneStep` solves the linear reweighted optimality equation. -/
theorem monotoneStep_spec {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x : ℓ²) :
    A.adjoint (A (monotoneStep A y hα hε hp₀ hp x)) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) x
        (monotoneStep A y hα hε hp₀ hp x) = A.adjoint y := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hbilin := (isCoercive_iterBilinForm A hα hε hp₀ hp x).continuousLinearEquivOfBilin_apply
    (monotoneStep A y hα hε hp₀ hp x) v
  have happ : (isCoercive_iterBilinForm A hα hε hp₀ hp x).continuousLinearEquivOfBilin
      (monotoneStep A y hα hε hp₀ hp x) = A.adjoint y := by simp [monotoneStep]
  rw [happ, iterBilinForm_apply] at hbilin
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]; exact hbilin.symm

/-- Uniqueness of the solution to the linear reweighted optimality equation. -/
theorem monotoneStep_eq {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x u : ℓ²}
    (hu : A.adjoint (A u) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) x u = A.adjoint y) :
    u = monotoneStep A y hα hε hp₀ hp x := by
  rw [monotoneStep, ContinuousLinearEquiv.eq_symm_apply]
  refine ((isCoercive_iterBilinForm A hα hε hp₀ hp x).unique_continuousLinearEquivOfBilin
    fun v ↦ ?_).symm
  rw [iterBilinForm_apply, ← ContinuousLinearMap.adjoint_inner_left, ← inner_add_left, hu]

/-- Existence and uniqueness of the next iterate solving the linear reweighted equation. -/
theorem existsUnique_monotoneStep {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x : ℓ²) :
    ∃! u : ℓ², A.adjoint (A u) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) x u = A.adjoint y :=
  ⟨monotoneStep A y hα hε hp₀ hp x, monotoneStep_spec A y hα hε hp₀ hp x,
    fun _ hu ↦ monotoneStep_eq A y hα hε hp₀ hp hu⟩

/-- The sequence generated by the monotone algorithm starting from `x₀ : ℓ²`. -/
noncomputable def monotoneIter {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x₀ : ℓ²) : ℕ → ℓ² :=
  Nat.rec x₀ fun _ prev ↦ monotoneStep A y hα hε hp₀ hp prev

/-- Initial iterate of `monotoneIter`. -/
@[simp] theorem monotoneIter_zero {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x₀ : ℓ²) :
    monotoneIter A y hα hε hp₀ hp x₀ 0 = x₀ := rfl

/-- Successor step of `monotoneIter`. -/
@[simp] theorem monotoneIter_succ {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x₀ : ℓ²) (i : ℕ) :
    monotoneIter A y hα hε hp₀ hp x₀ (i + 1) =
      monotoneStep A y hα hε hp₀ hp (monotoneIter A y hα hε hp₀ hp x₀ i) := rfl

/-- Every consecutive pair in `monotoneIter` solves the linear reweighted equation. -/
theorem monotoneIter_spec {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x₀ : ℓ²) (i : ℕ) :
    A.adjoint (A (monotoneIter A y hα hε hp₀ hp x₀ (i + 1))) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩)
        (monotoneIter A y hα hε hp₀ hp x₀ i)
        (monotoneIter A y hα hε hp₀ hp x₀ (i + 1)) = A.adjoint y :=
  monotoneStep_spec A y hα hε hp₀ hp (monotoneIter A y hα hε hp₀ hp x₀ i)

end IterDefs

end OptimalityAndIteration

/-! ### Convergence of the monotone algorithm -/

section Convergence

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma neBot_atTop_inf_comap {α : Type*} [TopologicalSpace α] {a : α} {g : ℕ → α}
    (hclust : MapClusterPt a atTop g) : (atTop ⊓ comap g (𝓝 a)).NeBot := by
  rw [Filter.neBot_iff]; intro hbot
  obtain ⟨S, hS, T, hT, hdis⟩ := Filter.inf_eq_bot_iff.mp hbot
  obtain ⟨U, hU, hUT⟩ := Filter.mem_comap.mp hT
  obtain ⟨n, hnU, hnS⟩ := ((mapClusterPt_iff_frequently.mp hclust U hU).and_eventually hS).exists
  exact Set.eq_empty_iff_forall_notMem.mp hdis n ⟨hnS, hUT hnU⟩

private lemma weight_sq_identity (w a b : ℝ) :
    w * b * (b - a) = (1 / 2) * w * (b ^ 2 - a ^ 2) + (1 / 2) * w * (b - a) ^ 2 := by ring

private lemma summable_weightSeq_mul_sq {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (u w : ℓ²) :
    Summable fun k ↦ weightSeq α ε p u k * (w k) ^ 2 := by
  have hmax : ∀ k, weightSeq α ε p u k * (w k) ^ 2 ≤ (α / min ε (ε ^ 2)) * (w k) ^ 2 := fun k ↦ by
    have hle := (le_abs_self _).trans (abs_weightSeq_le α hε hp u k)
    rw [abs_of_nonneg hα] at hle; exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (weightSeq_nonneg hα hε hp u k) (sq_nonneg _))
    hmax ((l2_summable_sq w).congr (fun k ↦ by simp [sq_abs]) |>.mul_left _)

section ConvTheorems
variable (A : ℓ² →L[ℝ] Y) (y : Y)

/-- Weighted one-step descent inequality for any sequence solving the reweighted step. -/
theorem monotoneIter_descent_weighted {α : ℝ} (hα : 0 ≤ α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hx : ∀ i, A.adjoint (A (x (i + 1))) + weightOp α hε hp (x i) (x (i + 1)) = A.adjoint y)
    (i : ℕ) : regObjEps A y α ε p (x (i + 1)) + (1 / 2) * ‖A (x (i + 1) - x i)‖ ^ 2 +
      (1 / 2) * ∑' k, weightSeq α ε p (x i) k * (x (i + 1) k - x i k) ^ 2 ≤
        regObjEps A y α ε p (x i) := by
  have htest := congrArg (fun z ↦ ⟪z, x (i + 1) - x i⟫_ℝ) (hx i)
  simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left] at htest
  have hdata : (1 / 2 : ℝ) * ‖A (x (i + 1)) - y‖ ^ 2 - (1 / 2 : ℝ) * ‖A (x i) - y‖ ^ 2 +
      (1 / 2 : ℝ) * ‖A (x (i + 1) - x i)‖ ^ 2 =
      -⟪weightOp α hε hp (x i) (x (i + 1)), x (i + 1) - x i⟫_ℝ := by
    have heq : A (x i) - y = (A (x (i + 1)) - y) - A (x (i + 1) - x i) := by rw [map_sub]; abel
    rw [heq, norm_sub_sq_real (A (x (i + 1)) - y) (A (x (i + 1) - x i))]
    rw [inner_sub_left]; linarith
  have hs_sq : Summable fun k ↦ (1 / 2 : ℝ) * weightSeq α ε p (x i) k * (x (i + 1) k - x i k) ^ 2 :=
    ((summable_weightSeq_mul_sq hα hε hp (x i) (x (i + 1) - x i)).mul_left (1 / 2)).congr
      fun k ↦ by simp only [lp.coeFn_sub, Pi.sub_apply]; ring
  have hs_inner : Summable fun k ↦
      weightSeq α ε p (x i) k * x (i + 1) k * (x (i + 1) k - x i k) :=
    (lp.summable_inner (weightOp α hε hp (x i) (x (i + 1))) (x (i + 1) - x i)).congr fun k ↦ by
      simp only [weightOp_apply, lp.coeFn_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  have hs_diff : Summable fun k ↦
      (1 / 2 : ℝ) * weightSeq α ε p (x i) k * (|x (i + 1) k| ^ 2 - |x i k| ^ 2) :=
    (hs_inner.sub hs_sq).congr fun k ↦ by rw [sq_abs, sq_abs, weight_sq_identity]; ring
  have hwt : ⟪weightOp α hε hp (x i) (x (i + 1)), x (i + 1) - x i⟫_ℝ =
      (1 / 2) * ∑' k, weightSeq α ε p (x i) k * (|x (i + 1) k| ^ 2 - |x i k| ^ 2) +
      (1 / 2) * ∑' k, weightSeq α ε p (x i) k * (x (i + 1) k - x i k) ^ 2 := by
    rw [lp.inner_eq_tsum, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs_diff.congr fun k ↦ by ring).tsum_add (hs_sq.congr fun k ↦ by ring)]
    refine tsum_congr fun k ↦ ?_
    simp only [weightOp_apply, lp.coeFn_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq_abs]
    linarith [weight_sq_identity (weightSeq α ε p (x i) k) (x i k) (x (i + 1) k)]
  have hconc_tsum : α * (∑' k, psiEps ε (p k) (|x (i + 1) k| ^ 2) -
      ∑' k, psiEps ε (p k) (|x i k| ^ 2)) ≤
      (1 / 2 : ℝ) * ∑' k, weightSeq α ε p (x i) k * (|x (i + 1) k| ^ 2 - |x i k| ^ 2) := by
    have h1 := summable_psiEps_sq hε hp (x (i + 1)); have h2 := summable_psiEps_sq hε hp (x i)
    rw [← h1.tsum_sub h2, ← tsum_mul_left, ← tsum_mul_left]
    refine ((h1.sub h2).mul_left α).tsum_le_tsum (fun k ↦ (mul_le_mul_of_nonneg_left
      (psiEps_sq_sub_le hε (hp k) (a := x i k) (b := x (i + 1) k)) hα).trans_eq
        (by rw [weightSeq_def]; ring)) (hs_diff.congr fun k ↦ by ring)
  rw [hwt] at hdata; rw [regObjEps_def, regObjEps_def]; linarith

/-- Uniform `ℓ²` boundedness of any sequence satisfying the reweighted step. -/
theorem monotoneIter_bounded {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hx : ∀ i, A.adjoint (A (x (i + 1))) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) (x i) (x (i + 1)) = A.adjoint y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖x i‖ ≤ B := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  have hmono : Antitone (fun i ↦ regObjEps A y α ε p (x i)) := antitone_nat_of_succ_le fun i ↦ by
    have := monotoneIter_descent_weighted A y hα.le hε hp' hx i
    have : 0 ≤ (1 / 2 : ℝ) * ‖A (x (i + 1) - x i)‖ ^ 2 := by positivity
    have : 0 ≤ (1 / 2 : ℝ) * ∑' k, weightSeq α ε p (x i) k * (x (i + 1) k - x i k) ^ 2 :=
      mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ mul_nonneg (weightSeq_nonneg hα.le hε hp' (x i) k) (sq_nonneg _))
    linarith
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (regObjEps_coercive_l2 A y hα hε hp₀ hp (regObjEps A y α ε p (x 0)))
  exact ⟨max B 0, le_max_right _ _,
    fun i ↦ (hB (x i) (hmono (Nat.zero_le i))).trans (le_max_left _ _)⟩

/-- Strict-descent inequality with uniform constant `κ > 0`. -/
theorem monotoneIter_descent {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hx : ∀ i, A.adjoint (A (x (i + 1))) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) (x i) (x (i + 1)) = A.adjoint y) :
    ∃ κ > 0, ∀ i, regObjEps A y α ε p (x (i + 1)) + (1 / 2) * ‖A (x (i + 1) - x i)‖ ^ 2 +
        κ * ‖x (i + 1) - x i‖ ^ 2 ≤ regObjEps A y α ε p (x i) := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  obtain ⟨B, -, hB⟩ := monotoneIter_bounded A y hα hε hp₀ hp hx
  set c : ℝ := α * p₀ / max (max 1 (ε ^ 2)) (max 1 B ^ 2)
  have hc_pos : 0 < c := by
    have : 0 < max (max 1 (ε ^ 2)) (max 1 B ^ 2) := lt_max_of_lt_left (lt_max_of_lt_left one_pos)
    positivity
  refine ⟨c / 2, half_pos hc_pos, fun i ↦ ?_⟩
  have := monotoneIter_descent_weighted A y hα.le hε hp' hx i
  have htsum_ge : c * ‖x (i + 1) - x i‖ ^ 2 ≤
      ∑' k, weightSeq α ε p (x i) k * (x (i + 1) k - x i k) ^ 2 := by
    rw [l2_norm_sq_eq_tsum (x (i + 1) - x i), ← tsum_mul_left]
    refine ((l2_summable_sq (x (i + 1) - x i)).mul_left c).tsum_le_tsum (fun k ↦ by
      simp only [lp.coeFn_sub, Pi.sub_apply, sq_abs]
      exact mul_le_mul_of_nonneg_right (weightSeq_ge_of_norm_le hα hε hp₀ hp (hB i) k)
        (sq_nonneg _)) (summable_weightSeq_mul_sq hα.le hε hp' (x i) (x (i + 1) - x i))
  linarith

/-- Strict monotonicity along iterates unless a fixed (and stationary) point is reached. -/
theorem monotoneIter_strict_mono_or_optCond {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hx : ∀ i, A.adjoint (A (x (i + 1))) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) (x i) (x (i + 1)) = A.adjoint y)
    (i : ℕ) : regObjEps A y α ε p (x (i + 1)) < regObjEps A y α ε p (x i) ∨
      (x i = x (i + 1) ∧
        IsOptCondEps A y α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) (x i)) := by
  obtain ⟨κ, hκ, hd⟩ := monotoneIter_descent A y hα hε hp₀ hp hx
  by_cases heq : x i = x (i + 1)
  · exact Or.inr ⟨heq, by rw [isOptCondEps_def]; simpa only [← heq] using hx i⟩
  · left
    have : 0 < κ * ‖x (i + 1) - x i‖ ^ 2 :=
      mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))))
    have : 0 ≤ (1 / 2 : ℝ) * ‖A (x (i + 1) - x i)‖ ^ 2 := by positivity
    linarith [hd i]

/-- Summability of squared step increments and convergence `‖x^{i+1} - x^i‖ → 0`. -/
theorem monotoneIter_summable_diff {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hx : ∀ i, A.adjoint (A (x (i + 1))) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) (x i) (x (i + 1)) = A.adjoint y) :
    ∃ κ > 0, Summable (fun i ↦ ‖A (x (i + 1) - x i)‖ ^ 2 + κ * ‖x (i + 1) - x i‖ ^ 2) ∧
      Tendsto (fun i ↦ ‖x (i + 1) - x i‖) atTop (𝓝 0) := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  obtain ⟨κ, hκ, hd⟩ := monotoneIter_descent A y hα hε hp₀ hp hx
  let d : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) * ‖A (x (i + 1) - x i)‖ ^ 2 + κ * ‖x (i + 1) - x i‖ ^ 2
  have hd_sum : Summable d := by
    refine summable_of_sum_range_le (c := regObjEps A y α ε p (x 0))
      (fun _ ↦ by dsimp [d]; positivity) fun N ↦ ?_
    have htele := Finset.sum_le_sum (s := Finset.range N) fun i _ ↦
      show d i ≤ regObjEps A y α ε p (x i) - regObjEps A y α ε p (x (i + 1)) by
        dsimp [d]; linarith [hd i]
    rw [Finset.sum_range_sub' (fun i ↦ regObjEps A y α ε p (x i)) N] at htele
    linarith [regObjEps_nonneg A y hα.le hε hp' (x N)]
  have hsum2 : Summable (fun i ↦ ‖A (x (i + 1) - x i)‖ ^ 2 + κ * ‖x (i + 1) - x i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ by
      dsimp [d]; linarith [sq_nonneg ‖A (x (i + 1) - x i)‖,
        mul_nonneg hκ.le (sq_nonneg ‖x (i + 1) - x i‖)]) (hd_sum.mul_left 2)
  have hle0 : Tendsto (fun i ↦ κ * ‖x (i + 1) - x i‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun i ↦ by dsimp [d]; linarith [sq_nonneg ‖A (x (i + 1) - x i)‖]) hd_sum.tendsto_atTop_zero
  have hdiff_sq : Tendsto (fun i ↦ ‖x (i + 1) - x i‖ ^ 2) atTop (𝓝 0) := by
    simpa [hκ.ne'] using hle0.const_mul (κ⁻¹)
  exact ⟨κ, hκ, hsum2, by
    simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hdiff_sq⟩

/-- Existence of at least one weak cluster point of `(x^i)` in `ℓ²`. -/
theorem monotoneIter_exists_weakClusterPt {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hx : ∀ i, A.adjoint (A (x (i + 1))) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) (x i) (x (i + 1)) = A.adjoint y) :
    ∃ x_bar : ℓ², ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun l ↦ toWeakSpace ℝ ℓ² (x (φ l))) atTop (𝓝 (toWeakSpace ℝ ℓ² x_bar)) := by
  obtain ⟨B, -, hB⟩ := monotoneIter_bounded A y hα hε hp₀ hp hx
  obtain ⟨x_bar, -, φ, hφ, hlim⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hB
  exact ⟨x_bar, φ, hφ, hlim⟩

/-- Every weak cluster point `x_bar` of `(x^i)` satisfies the first-order optimality condition. -/
theorem monotoneIter_isOptCondEps_of_mapClusterPt_weak {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hx : ∀ i, A.adjoint (A (x (i + 1))) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) (x i) (x (i + 1)) = A.adjoint y)
    {x_bar : ℓ²}
    (hclust : MapClusterPt (toWeakSpace ℝ ℓ² x_bar) atTop (fun i ↦ toWeakSpace ℝ ℓ² (x i))) :
    IsOptCondEps A y α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) x_bar := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  obtain ⟨-, -, -, hdiff⟩ := monotoneIter_summable_diff A y hα hε hp₀ hp hx
  let F : Filter ℕ := atTop ⊓ comap (fun i ↦ toWeakSpace ℝ ℓ² (x i)) (𝓝 (toWeakSpace ℝ ℓ² x_bar))
  have hF_ne : F.NeBot := neBot_atTop_inf_comap hclust
  have hFx : Tendsto (fun i ↦ toWeakSpace ℝ ℓ² (x i)) F (𝓝 (toWeakSpace ℝ ℓ² x_bar)) :=
    tendsto_comap.mono_left inf_le_right
  have hFx1 : Tendsto (fun i ↦ toWeakSpace ℝ ℓ² (x (i + 1))) F (𝓝 (toWeakSpace ℝ ℓ² x_bar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    have hmul0 : Tendsto (fun i ↦ ‖f‖ * ‖x (i + 1) - x i‖) F (𝓝 0) := by
      simpa using (hdiff.mono_left (inf_le_left : F ≤ atTop)).const_mul ‖f‖
    have hdiff_F : Tendsto (fun i ↦ f (x (i + 1)) - f (x i)) F (𝓝 0) := by
      refine squeeze_zero_norm (fun i ↦ ?_) hmul0; rw [← map_sub]; exact f.le_opNorm _
    simpa using ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hFx) f).add hdiff_F
  rw [isOptCondEps_def]; ext k; let e_k : ℓ² := lp.single 2 k 1
  have hcoord_x : Tendsto (fun i ↦ x i k) F (𝓝 (x_bar k)) := by
    simpa [lp.evalCLM_apply] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hFx)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
  have hcoord_x1 : Tendsto (fun i ↦ x (i + 1) k) F (𝓝 (x_bar k)) := by
    simpa [lp.evalCLM_apply] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hFx1)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
  have h1 : Tendsto (fun i ↦ ⟪A.adjoint (A (x (i + 1))), e_k⟫_ℝ) F
      (𝓝 (⟪A.adjoint (A x_bar), e_k⟫_ℝ)) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hFx1)
      (InnerProductSpace.toDual ℝ ℓ² (A.adjoint (A e_k)))
    refine heval.congr' (Eventually.of_forall fun i ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_) <;>
      simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm]
  have h2 : Tendsto (fun i ↦ ⟪weightOp α hε hp' (x i) (x (i + 1)), e_k⟫_ℝ) F
      (𝓝 (⟪weightOp α hε hp' x_bar x_bar, e_k⟫_ℝ)) := by
    have heq (u v : ℓ²) : ⟪weightOp α hε hp' u v, e_k⟫_ℝ = weightSeq α ε p u k * v k := by
      simp [e_k, lp.inner_single_right]
    simp_rw [heq, weightSeq_def]
    have hden_lim : Tendsto (fun i ↦ max (ε ^ (2 - p k)) (|x i k| ^ (2 - p k))) F
        (𝓝 (max (ε ^ (2 - p k)) (|x_bar k| ^ (2 - p k)))) := tendsto_const_nhds.max
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith [(hp' k).2])).tendsto _ |>.comp
        hcoord_x)
    exact (tendsto_const_nhds.div hden_lim
      (lt_max_of_lt_left (Real.rpow_pos_of_pos hε _)).ne').mul hcoord_x1
  have hlim_eq : ⟪A.adjoint (A x_bar) + weightOp α hε hp' x_bar x_bar, e_k⟫_ℝ = (A.adjoint y) k :=
    tendsto_nhds_unique (by simpa [inner_add_left] using h1.add h2)
      (tendsto_const_nhds.congr fun i ↦ by
        have := congrArg (fun z ↦ ⟪z, e_k⟫_ℝ) (hx i)
        simpa [e_k, lp.inner_single_right] using this.symm)
  simpa [e_k, lp.inner_single_right] using hlim_eq

/-- Subsequential weak-limit corollary of the monotone convergence theorem. -/
theorem monotoneIter_isOptCondEps_of_tendsto_weak_subseq {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hx : ∀ i, A.adjoint (A (x (i + 1))) +
      weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) (x i) (x (i + 1)) = A.adjoint y)
    {x_bar : ℓ²} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun l ↦ toWeakSpace ℝ ℓ² (x (φ l))) atTop (𝓝 (toWeakSpace ℝ ℓ² x_bar))) :
    IsOptCondEps A y α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) x_bar :=
  monotoneIter_isOptCondEps_of_mapClusterPt_weak A y hα hε hp₀ hp hx
    ((atTop_neBot.map _).mono (le_inf hlim (Filter.map_mono hφ.tendsto_atTop)))

end ConvTheorems

end Convergence

/-! ### Convergence of `J_ε` minimizers as `ε → 0⁺` -/

section EpsToZero

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma tsum_tail_lt_of_prefix {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    {K₁ K : ℕ} (hK₁ : K₁ ≤ K) {τ : ℝ} (hpref : (∑' k, f k) - τ < ∑ k ∈ Finset.range K₁, f k) :
    ∑' k, f (k + K) < τ := by
  have hsum_eq := hf.sum_add_tsum_nat_add K
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.range_mono hK₁)
    fun _ _ _ ↦ hf0 _
  linarith

private lemma l2_tail_diff_sq_le (u v : ℓ²) (K : ℕ) :
    ∑' k, |(u - v) (k + K)| ^ 2 ≤ 2 * ∑' k, |u (k + K)| ^ 2 + 2 * ∑' k, |v (k + K)| ^ 2 := by
  let f₁ : ℕ → ℝ := fun k ↦ 2 * |u (k + K)| ^ 2; let f₂ : ℕ → ℝ := fun k ↦ 2 * |v (k + K)| ^ 2
  have hf₁ : Summable f₁ := ((l2_summable_sq u).comp_injective (add_left_injective K)).mul_left 2
  have hf₂ : Summable f₂ := ((l2_summable_sq v).comp_injective (add_left_injective K)).mul_left 2
  have hle := ((l2_summable_sq (u - v)).comp_injective (add_left_injective K)).tsum_le_tsum
    (fun k ↦ by
      simp only [f₁, f₂, Function.comp_apply, lp.coeFn_sub, Pi.sub_apply, sq_abs]
      nlinarith [sq_nonneg (u (k + K) + v (k + K))]) (hf₁.add hf₂)
  rw [hf₁.tsum_add hf₂] at hle; simpa [f₁, f₂, tsum_mul_left] using hle

section EpsTheorems
variable (A : ℓ² →L[ℝ] Y) (y : Y)

/-- Uniform `ℓ²` boundedness of global minimizers `(x n)` of `regObjEps` when `ε n → 0⁺`. -/
theorem minimizers_bounded_of_tendsto_zero {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hmin : ∀ n, IsMinOn (regObjEps A y α (ε n) p) Set.univ (x n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖x n‖ ≤ B := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hε_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨R, hR0, hR⟩ := regObjEps_coercive_l2_uniform A y hα hp₀ hp ((1 / 2 : ℝ) * ‖y‖ ^ 2)
  have hle_y (n : ℕ) : regObjEps A y α (ε n) p (x n) ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    simpa [regObjEps_zero] using isMinOn_iff.mp (hmin n) 0 (Set.mem_univ 0)
  by_cases hN0 : N = 0
  · exact ⟨R, hR0, fun n ↦ hR (ε n) ⟨hε_pos n, hN n (hN0 ▸ Nat.zero_le n)⟩ (x n) (hle_y n)⟩
  · let finMax : ℝ := (Finset.range N).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩
      fun n ↦ ‖x n‖
    refine ⟨max R finMax, le_max_of_le_left hR0, fun n ↦ ?_⟩
    rcases lt_or_ge n N with hn | hn
    · exact (Finset.le_sup' (fun m ↦ ‖x m‖) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · exact (hR (ε n) ⟨hε_pos n, hN n hn⟩ (x n) (hle_y n)).trans (le_max_left _ _)

private lemma minimizer_filter_convergence {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hmin : ∀ n, IsMinOn (regObjEps A y α (ε n) p) Set.univ (x n))
    {F : Filter ℕ} [F.NeBot] (hF_top : F ≤ atTop) {x_bar : ℓ²}
    (hF_weak : Tendsto (fun n ↦ toWeakSpace ℝ ℓ² (x n)) F (𝓝 (toWeakSpace ℝ ℓ² x_bar))) :
    MemFlexLp p x_bar ∧
      (∀ u : ℓ², MemFlexLp p u → regObjZero A y α p x_bar ≤ regObjZero A y α p u) ∧
      Tendsto x F (𝓝 x_bar) ∧
      Tendsto (fun n ↦ regObjEps A y α (ε n) p (x n)) F (𝓝 (regObjZero A y α p x_bar)) := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  have hε_F : Tendsto ε F (𝓝 0) := hε_lim.mono_left hF_top
  have hcoord (k : ℕ) : Tendsto (fun n ↦ x n k) F (𝓝 (x_bar k)) := by
    simpa [lp.evalCLM_apply] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hF_weak)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
  have hsum_ub (n : ℕ) : ∑' k, psiEps (ε n) (p k) (|x n k| ^ 2) ≤ ((1 / 2 : ℝ) * ‖y‖ ^ 2) / α := by
    have h0 := isMinOn_iff.mp (hmin n) 0 (Set.mem_univ 0); rw [regObjEps_zero, regObjEps_def] at h0
    have hA0 : 0 ≤ (1 / 2 : ℝ) * ‖A (x n) - y‖ ^ 2 := by positivity
    exact (le_div_iff₀' hα).mpr (by linarith)
  have hlow_lim (k : ℕ) :
      Tendsto (fun n ↦ max 0 (|x n k| ^ (p k) - (ε n) ^ (p k))) F (𝓝 (|x_bar k| ^ (p k))) := by
    have hx_p := ((continuous_abs.rpow_const fun _ ↦ Or.inr (hp' k).1.le).tendsto _).comp (hcoord k)
    have he_p : Tendsto (fun n ↦ (ε n) ^ (p k)) F (𝓝 0) := (Real.zero_rpow (hp' k).1.ne') ▸
      ((Real.continuous_rpow_const (hp' k).1.le).tendsto 0).comp hε_F
    simpa [max_eq_right (Real.rpow_nonneg (abs_nonneg (x_bar k)) (p k))] using
      (tendsto_const_nhds (x := (0 : ℝ))).max (hx_p.sub he_p)
  have hterm_le (n k : ℕ) :
      max 0 (|x n k| ^ (p k) - (ε n) ^ (p k)) ≤ psiEps (ε n) (p k) (|x n k| ^ 2) :=
    max_le (psiEps_nonneg (hε_pos n) (hp' k) (sq_nonneg _))
      (rpow_sub_le_psiEps_sq (hε_pos n) (hp' k) (x n k))
  have hxbar_flex : MemFlexLp p x_bar := by
    rw [memFlexLp_def]; refine summable_of_sum_range_le (c := ((1 / 2 : ℝ) * ‖y‖ ^ 2) / α)
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun K ↦
      le_of_tendsto (tendsto_finsetSum _ fun k _ ↦ hlow_lim k) (Eventually.of_forall fun n ↦
        (Finset.sum_le_sum fun k _ ↦ hterm_le n k).trans <|
          ((summable_psiEps_sq (hε_pos n) hp' (x n)).sum_le_tsum (Finset.range K)
            fun _ _ ↦ psiEps_nonneg (hε_pos n) (hp' _) (sq_nonneg _)).trans (hsum_ub n))
  have hpen_lsc : ∀ δ > 0, ∀ᶠ n in F,
      ∑' k, |x_bar k| ^ (p k) - δ ≤ ∑' k, psiEps (ε n) (p k) (|x n k| ^ 2) := fun δ hδ ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hxbar_flex.hasSum.tendsto_sum_nat.eventually
      (Ioi_mem_nhds (sub_lt_self (∑' k, |x_bar k| ^ (p k)) (half_pos hδ))))
    filter_upwards [(tendsto_finsetSum _ fun k _ ↦ hlow_lim k).eventually
      (Ioi_mem_nhds (sub_lt_self (∑ k ∈ Finset.range K, |x_bar k| ^ (p k)) (half_pos hδ)))]
      with n hn
    have hK_le := mem_Ioi.mp (hK K le_rfl)
    have hsum_le := (Finset.sum_le_sum fun k _ ↦ hterm_le n k).trans
      ((summable_psiEps_sq (hε_pos n) hp' (x n)).sum_le_tsum (Finset.range K)
        fun _ _ ↦ psiEps_nonneg (hε_pos n) (hp' _) (sq_nonneg _))
    linarith [mem_Ioi.mp hn]
  have hobj_lsc : ∀ δ > 0, ∀ᶠ n in F,
      regObjZero A y α p x_bar - δ ≤ regObjEps A y α (ε n) p (x n) := fun δ hδ ↦ by
    filter_upwards [data_fidelity_weak_lsc A y hF_weak (δ / 2) (half_pos hδ),
      hpen_lsc (δ / (2 * α)) (by positivity)] with n hA hn
    rw [regObjZero_def, regObjEps_def]; have := mul_le_mul_of_nonneg_left hn hα.le
    have : α * (δ / (2 * α)) = δ / 2 := by field_simp [hα.ne']
    linarith
  have hmin_zero (u : ℓ²) (hu : MemFlexLp p u) : regObjZero A y α p x_bar ≤ regObjZero A y α p u :=
    le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨n, hn⟩ := (hobj_lsc δ hδ).exists
      have := (isMinOn_iff.mp (hmin n) u (Set.mem_univ u)).trans
        (regObjEps_le_regObjZero A y hα.le (hε_pos n) hp' hu); linarith
  have hobj_lim : Tendsto (fun n ↦ regObjEps A y α (ε n) p (x n)) F
      (𝓝 (regObjZero A y α p x_bar)) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [hobj_lsc (δ / 2) (half_pos hδ)] with n hn
    have := (isMinOn_iff.mp (hmin n) x_bar (Set.mem_univ x_bar)).trans
      (regObjEps_le_regObjZero A y hα.le (hε_pos n) hp' hxbar_flex)
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  have hpen_lim : Tendsto (fun n ↦ ∑' k, psiEps (ε n) (p k) (|x n k| ^ 2)) F
      (𝓝 (∑' k, |x_bar k| ^ (p k))) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [data_fidelity_weak_lsc A y hF_weak (α * δ / 4) (by positivity),
      hobj_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (by positivity : 0 < α * δ / 4))),
      hpen_lsc (δ / 2) (half_pos hδ)] with n hAn hobjn hpenn
    have hub := mem_Iio.mp hobjn; rw [regObjEps_def, regObjZero_def] at hub
    have hlt := (mul_lt_mul_iff_right₀ hα).mp (by linarith :
      α * ∑' k, psiEps (ε n) (p k) (|x n k| ^ 2) < α * (∑' k, |x_bar k| ^ (p k) + δ / 2))
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  have hpsi_coord (k : ℕ) :
      Tendsto (fun n ↦ psiEps (ε n) (p k) (|x n k| ^ 2)) F (𝓝 (|x_bar k| ^ (p k))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hlow_lim k)
      (((continuous_abs.rpow_const fun _ ↦ Or.inr (hp' k).1.le).tendsto _).comp (hcoord k))
      (fun n ↦ hterm_le n k) (fun n ↦ psiEps_sq_le_rpow (hε_pos n) (hp' k) (x n k))
  have hstrong : Tendsto x F (𝓝 x_bar) := by
    rw [Metric.tendsto_nhds]; intro η hη
    set C₀ : ℝ := ((1 / 2 : ℝ) * ‖y‖ ^ 2) / α; set R₀ : ℝ := max 1 ((2 * C₀ / p₀) ^ (1 / p₀))
    set C₂ : ℝ := 2 * R₀ ^ 2 / p₀; set τ : ℝ := η ^ 2 / (8 * (C₂ + 1))
    have hC₂_pos : 0 < C₂ := by have := le_max_left 1 ((2 * C₀ / p₀) ^ (1 / p₀)); positivity
    have hτ : 0 < τ := by positivity
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hxbar_flex.hasSum.tendsto_sum_nat.eventually
      (Ioi_mem_nhds (sub_lt_self (∑' k, |x_bar k| ^ (p k)) hτ)))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      ((l2_summable_sq x_bar).hasSum.tendsto_sum_nat.eventually
        (Ioi_mem_nhds (sub_lt_self (∑' k, |x_bar k| ^ 2) hτ)))
    set K := max K₁ K₂
    have htail_2 := tsum_tail_lt_of_prefix (l2_summable_sq x_bar) (fun _ ↦ sq_nonneg _)
      (le_max_right K₁ K₂) (mem_Ioi.mp (hK₂ K₂ le_rfl))
    have htail_p := tsum_tail_lt_of_prefix hxbar_flex (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (le_max_left K₁ K₂) (mem_Ioi.mp (hK₁ K₁ le_rfl))
    have hpref_sq : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, (x n k - x_bar k) ^ 2) F (𝓝 0) := by
      simpa using
        tendsto_finsetSum (Finset.range K) fun k _ ↦ ((hcoord k).sub_const (x_bar k)).pow 2
    have htail_psi_lim : Tendsto (fun n ↦ ∑' k, psiEps (ε n) (p (k + K)) (|x n (k + K)| ^ 2)) F
        (𝓝 (∑' k, |x_bar (k + K)| ^ (p (k + K)))) := by
      have hdiff (n : ℕ) : ∑' k, psiEps (ε n) (p (k + K)) (|x n (k + K)| ^ 2) =
          ∑' k, psiEps (ε n) (p k) (|x n k| ^ 2) -
            ∑ k ∈ Finset.range K, psiEps (ε n) (p k) (|x n k| ^ 2) := by
        linarith [(summable_psiEps_sq (hε_pos n) hp' (x n)).sum_add_tsum_nat_add K]
      simp_rw [hdiff]
      rw [show ∑' k, |x_bar (k + K)| ^ (p (k + K)) =
        ∑' k, |x_bar k| ^ (p k) - ∑ k ∈ Finset.range K, |x_bar k| ^ (p k) by
          linarith [hxbar_flex.sum_add_tsum_nat_add K]]
      exact hpen_lim.sub (tendsto_finsetSum _ fun k _ ↦ hpsi_coord k)
    filter_upwards [hε_F.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hpref_sq.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η ^ 2 / 4)),
      htail_psi_lim.eventually (Iio_mem_nhds
        (by linarith : ∑' k, |x_bar (k + K)| ^ (p (k + K)) < 2 * τ))]
      with n hε1 hpref_n htail_n
    have htail_xn : ∑' k, |x n (k + K)| ^ 2 ≤ C₂ * (2 * τ) := by
      have hsumm_n := summable_psiEps_sq (hε_pos n) hp' (x n)
      have h1 := ((l2_summable_sq (x n)).comp_injective (add_left_injective K)).tsum_le_tsum
        (fun k ↦ by
          have hleC := (hsumm_n.le_tsum (k + K) fun j _ ↦
            psiEps_nonneg (hε_pos n) (hp' j) (sq_nonneg _)).trans (hsum_ub n)
          have hmax_eps : max (ε n) ((ε n) ^ 2) ≤ 1 :=
            max_le hε1 (by nlinarith [hε_pos n, mem_Iic.mp hε1])
          simpa [C₂, R₀, max_eq_left (hmax_eps.trans (one_le_pow₀ (le_max_left 1 _)))] using
            sq_le_const_mul_psiEps_sq (hε_pos n) hp₀ (hp (k + K)).1 (hp (k + K)).2 hleC)
        ((hsumm_n.comp_injective (add_left_injective K)).mul_left C₂)
      rw [tsum_mul_left] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mem_Iio.mp htail_n).le hC₂_pos.le)
    have hdist_sq : dist (x n) x_bar ^ 2 < η ^ 2 := by
      rw [dist_eq_norm, l2_norm_sq_eq_tsum (x n - x_bar),
        ← (l2_summable_sq (x n - x_bar)).sum_add_tsum_nat_add K]
      have hpref_lt : ∑ k ∈ Finset.range K, |(x n - x_bar) k| ^ 2 < η ^ 2 / 4 := by
        simpa [lp.coeFn_sub, Pi.sub_apply, sq_abs] using mem_Iio.mp hpref_n
      have htail_diff := l2_tail_diff_sq_le (x n) x_bar K
      have htail_lt : ∑' k, |(x n - x_bar) (k + K)| ^ 2 < η ^ 2 / 2 := by
        calc ∑' k, |(x n - x_bar) (k + K)| ^ 2 ≤ 2 * (C₂ * (2 * τ)) + 2 * τ := by linarith
          _ < 4 * (C₂ + 1) * τ := by nlinarith [hτ]
          _ = η ^ 2 / 2 := by dsimp [τ]; field_simp [(by positivity : C₂ + 1 ≠ 0)]; ring
      linarith [sq_pos_of_pos hη]
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hη.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdist_sq
  exact ⟨hxbar_flex, hmin_zero, hstrong, hobj_lim⟩

/-- Every weakly convergent subsequence of global minimizers `(x n)` of `regObjEps` converges
strongly in `ℓ²` to a global minimizer of `regObjZero` over `MemFlexLp p`. -/
theorem minimizer_tendsto_zero_of_tendsto_weak {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hmin : ∀ n, IsMinOn (regObjEps A y α (ε n) p) Set.univ (x n))
    {sub : ℕ → ℕ} (hsub : StrictMono sub) {x_bar : ℓ²}
    (hweak : Tendsto (fun j ↦ toWeakSpace ℝ ℓ² (x (sub j))) atTop (𝓝 (toWeakSpace ℝ ℓ² x_bar))) :
    MemFlexLp p x_bar ∧
      (∀ u : ℓ², MemFlexLp p u → regObjZero A y α p x_bar ≤ regObjZero A y α p u) ∧
      Tendsto (fun j ↦ x (sub j)) atTop (𝓝 x_bar) ∧
      Tendsto (fun j ↦ regObjEps A y α (ε (sub j)) p (x (sub j))) atTop
        (𝓝 (regObjZero A y α p x_bar)) :=
  minimizer_filter_convergence A y hα (fun j ↦ hε_pos (sub j))
    (hε_lim.comp hsub.tendsto_atTop) hp₀ hp (fun j ↦ hmin (sub j)) le_rfl hweak

/-- Existence of a strongly `ℓ²`-convergent subsequence of global minimizers `(x n)` as `ε_n → 0⁺`
converging to a global minimizer of `regObjZero` over `MemFlexLp p`. -/
theorem minimizer_exists_subseq_tendsto_strong {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hmin : ∀ n, IsMinOn (regObjEps A y α (ε n) p) Set.univ (x n)) :
    ∃ x_bar : ℓ², ∃ sub : ℕ → ℕ, StrictMono sub ∧ MemFlexLp p x_bar ∧
      (∀ u : ℓ², MemFlexLp p u → regObjZero A y α p x_bar ≤ regObjZero A y α p u) ∧
      Tendsto (fun j ↦ x (sub j)) atTop (𝓝 x_bar) := by
  obtain ⟨B, -, hB⟩ := minimizers_bounded_of_tendsto_zero A y hα hε_pos hε_lim hp₀ hp hmin
  obtain ⟨x_bar, -, sub, hsub, hweak⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hB
  obtain ⟨hflex, hopt, hstrong, -⟩ :=
    minimizer_tendsto_zero_of_tendsto_weak A y hα hε_pos hε_lim hp₀ hp hmin hsub hweak
  exact ⟨x_bar, sub, hsub, hflex, hopt, hstrong⟩

/-- Every weak (and hence every strong `ℓ²`) cluster point `x_bar` of global minimizers `(x n)` as
`ε_n → 0⁺` lies in `MemFlexLp p`, globally minimizes `regObjZero A y α p` on `MemFlexLp p`, and is
a strong `ℓ²` cluster point. -/
theorem minimizer_isMin_regObjZero_of_mapClusterPt_weak {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) {x : ℕ → ℓ²}
    (hmin : ∀ n, IsMinOn (regObjEps A y α (ε n) p) Set.univ (x n)) {x_bar : ℓ²}
    (hclust : MapClusterPt (toWeakSpace ℝ ℓ² x_bar) atTop (fun n ↦ toWeakSpace ℝ ℓ² (x n))) :
    MemFlexLp p x_bar ∧
      (∀ u : ℓ², MemFlexLp p u → regObjZero A y α p x_bar ≤ regObjZero A y α p u) ∧
      MapClusterPt x_bar atTop x := by
  let F : Filter ℕ := atTop ⊓ comap (fun n ↦ toWeakSpace ℝ ℓ² (x n)) (𝓝 (toWeakSpace ℝ ℓ² x_bar))
  have hF_ne : F.NeBot := neBot_atTop_inf_comap hclust
  have hF_weak : Tendsto (fun n ↦ toWeakSpace ℝ ℓ² (x n)) F (𝓝 (toWeakSpace ℝ ℓ² x_bar)) :=
    tendsto_comap.mono_left inf_le_right
  obtain ⟨hflex, hopt, hstrong, -⟩ :=
    minimizer_filter_convergence A y hα hε_pos hε_lim hp₀ hp hmin inf_le_left hF_weak
  exact ⟨hflex, hopt, (hF_ne.map x).mono (le_inf hstrong (Filter.map_mono inf_le_left))⟩

end EpsTheorems

end EpsToZero

end Papers.arxiv_2111_06281
