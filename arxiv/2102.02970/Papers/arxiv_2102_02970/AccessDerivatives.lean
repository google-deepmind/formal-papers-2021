module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein A. Ammar, Raviraj Adve, Shahram
   Shahbazpanahi, Gary Boudreau, "Optimizing RRH Placement Under a Noise-Limited Point-to-Point
   Wireless Backhaul", arXiv:2102.02970 (v2), https://arxiv.org/abs/2102.02970. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2102_02970.PlacementOptimization

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spatial Derivatives and Leibniz Integral Rules for Access Spectral Efficiency

Formalizes the spatial derivatives of backhaul distance and access spectral efficiency, uniform
gradient and rate bounds, continuity and measurability properties, and Lebesgue-measure Leibniz
differentiation under the integral sign for `cellAvgAccessRate` (`Section IV.A`, eqs. 12, 17–19)
of Ammar et al. (`arXiv:2102.02970v2`), together with a concrete hotspot traffic witness.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2102_02970

/-! ### Deployment updates and backhaul distance derivatives -/

/-- Updating the same RRH `(q, m)` twice overwrites the first update. -/
theorem updateRRH_updateRRH_self {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) (m : Fin N) (u v : PlanePoint) :
    (dep.updateRRH q m u).updateRRH q m v = dep.updateRRH q m v := by
  ext q' n'
  · simp
  · by_cases hq : q' = q
    · subst hq
      by_cases hm : n' = m
      · subst hm; simp
      · simp [NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh _ _ hm]
    · simp [NetworkDeployment.updateRRH_rrhLoc_of_ne_cell _ hq]

private lemma sqrt_sub_sq_add_hasDerivAt {a b c : ℝ} (hpos : 0 < (a - b) ^ 2 + c) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t - b) ^ 2 + c))
      ((a - b) / Real.sqrt ((a - b) ^ 2 + c)) a := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - b) 1 a := (hasDerivAt_id a).sub_const b
  have hpoly : HasDerivAt (fun t : ℝ ↦ (t - b) ^ 2 + c) (2 * (a - b)) a :=
    ((h1.pow 2).congr_deriv (by ring)).add_const c
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp a hpoly).congr_deriv ?_
  have hsq : Real.sqrt ((a - b) ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsq]

private lemma backhaulDist_eq_sqrt {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) (m : Fin N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y) :
    backhaulDist dep q m = Real.sqrt ((x - dep.cuLoc q 0) ^ 2 + (y - dep.cuLoc q 1) ^ 2) := by
  rw [backhaulDist_def, hloc, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero,
    mkPlanePoint_apply_one]

/-- Partial derivative of $\bar{d}_{qm}$ with respect to $x_{qm}$ when $u_{qm} \ne \bar{u}_q$. -/
theorem backhaulDist_hasDerivAt_x {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) (m : Fin N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) :
    HasDerivAt (fun t : ℝ ↦ backhaulDist (dep.updateRRH q m (mkPlanePoint t y)) q m)
      ((x - dep.cuLoc q 0) / backhaulDist dep q m) x := by
  have hd_pos : 0 < backhaulDist dep q m := by
    rw [backhaulDist_def, hloc]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdist := backhaulDist_eq_sqrt dep q m hloc
  have heq : (fun t : ℝ ↦ backhaulDist (dep.updateRRH q m (mkPlanePoint t y)) q m) =
      fun t : ℝ ↦ Real.sqrt ((t - dep.cuLoc q 0) ^ 2 + (y - dep.cuLoc q 1) ^ 2) := by
    ext t
    rw [backhaulDist_def, NetworkDeployment.updateRRH_rrhLoc_self,
      NetworkDeployment.updateRRH_cuLoc, planePoint_dist_eq_sqrt,
      mkPlanePoint_apply_zero, mkPlanePoint_apply_one]
  simpa only [heq, hdist] using sqrt_sub_sq_add_hasDerivAt (Real.sqrt_pos.mp (hdist ▸ hd_pos))

/-- Partial derivative of $\bar{d}_{qm}$ with respect to $y_{qm}$ when $u_{qm} \ne \bar{u}_q$. -/
theorem backhaulDist_hasDerivAt_y {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) (m : Fin N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) :
    HasDerivAt (fun t : ℝ ↦ backhaulDist (dep.updateRRH q m (mkPlanePoint x t)) q m)
      ((y - dep.cuLoc q 1) / backhaulDist dep q m) y := by
  have hd_pos : 0 < backhaulDist dep q m := by
    rw [backhaulDist_def, hloc]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdist := backhaulDist_eq_sqrt dep q m hloc
  have hsq_pos : 0 < (y - dep.cuLoc q 1) ^ 2 + (x - dep.cuLoc q 0) ^ 2 := by
    rw [add_comm]; exact Real.sqrt_pos.mp (hdist ▸ hd_pos)
  have heq : (fun t : ℝ ↦ backhaulDist (dep.updateRRH q m (mkPlanePoint x t)) q m) =
      fun t : ℝ ↦ Real.sqrt ((t - dep.cuLoc q 1) ^ 2 + (x - dep.cuLoc q 0) ^ 2) := by
    ext t
    rw [backhaulDist_def, NetworkDeployment.updateRRH_rrhLoc_self,
      NetworkDeployment.updateRRH_cuLoc, planePoint_dist_eq_sqrt,
      mkPlanePoint_apply_zero, mkPlanePoint_apply_one, add_comm]
  simpa only [heq, hdist, add_comm] using sqrt_sub_sq_add_hasDerivAt hsq_pos

/-! ### Uniform gradient and rate bounds, continuity, and measurability -/

private lemma abs_a1Weight_mul_coord_le (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) (u_k : PlanePoint) {c : ℝ}
    (hc : |c| ≤ accessDist (dep.rrhLoc q m) u_k) :
    |a1Weight P dep μ cellDomain traffic q m u_k * c| ≤ 1 := by
  rw [a1Weight_def]
  set d := accessDist (dep.rrhLoc q m) u_k
  set γ_inv := (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹
  have hd_nonneg : 0 ≤ d := by dsimp [d]; rw [accessDist_def]; exact norm_nonneg _
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · simp [← hd0]
  · have hγ_pos : 0 < γ_inv :=
      inv_pos.mpr (gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k)
    have hrpow_le : (1 + d / P.d₀) ^ (-1 - P.α) ≤ accessPathLoss P (dep.rrhLoc q m) u_k := by
      rw [accessPathLoss_def, pathLoss_def]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg hd_nonneg P.hd₀.le])
        (by linarith)
    have hsingle := Finset.single_le_sum
      (f := fun n : Fin P.N ↦ accessPathLoss P (dep.rrhLoc q n) u_k)
      (fun n _ ↦ (accessPathLoss_pos P _ _).le) (Finset.mem_univ m)
    set num := γ_inv * (1 + d / P.d₀) ^ (-1 - P.α)
    set den := 1 + γ_inv * ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k
    have hnum_nonneg : 0 ≤ num := mul_nonneg hγ_pos.le (Real.rpow_nonneg
      (by linarith [div_nonneg hd_nonneg P.hd₀.le]) _)
    have hnum_le : num ≤ den := by
      have h1 := mul_le_mul_of_nonneg_left (hrpow_le.trans hsingle) hγ_pos.le
      dsimp [num, den]; linarith
    have hden_pos : 0 < den := by
      have hs : 0 ≤ ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k :=
        Finset.sum_nonneg fun n _ ↦ (accessPathLoss_pos P _ _).le
      dsimp [den]; linarith [mul_nonneg hγ_pos.le hs]
    have hfrac1 : |num / den| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le), div_le_one hden_pos]; exact hnum_le
    have hfrac2 : |c / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]; exact hc
    rw [show (num / (d * den)) * c = (num / den) * (c / d) by ring, abs_mul]
    simpa only [one_mul] using mul_le_mul hfrac1 hfrac2 (abs_nonneg _) zero_le_one

/-- Uniform spatial gradient bound $|A_1(\tilde{x}_k, \tilde{y}_k)(x_{qm} - \tilde{x}_k)| \le 1$. -/
theorem abs_a1Weight_mul_sub_x_le (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (u_k : PlanePoint) :
    |a1Weight P dep μ cellDomain traffic q m u_k * (x - u_k 0)| ≤ 1 := by
  refine abs_a1Weight_mul_coord_le P dep μ cellDomain traffic htraffic q m u_k ?_
  rw [accessDist_def, hloc, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero,
    mkPlanePoint_apply_one, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Uniform spatial gradient bound $|A_1(\tilde{x}_k, \tilde{y}_k)(y_{qm} - \tilde{y}_k)| \le 1$. -/
theorem abs_a1Weight_mul_sub_y_le (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (u_k : PlanePoint) :
    |a1Weight P dep μ cellDomain traffic q m u_k * (y - u_k 1)| ≤ 1 := by
  refine abs_a1Weight_mul_coord_le P dep μ cellDomain traffic htraffic q m u_k ?_
  rw [accessDist_def, hloc, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero,
    mkPlanePoint_apply_one, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

@[fun_prop]
private lemma continuous_accessPathLoss (P : NetworkParams) (v : PlanePoint) :
    Continuous (fun u_k : PlanePoint ↦ accessPathLoss P v u_k) := by
  simp_rw [accessPathLoss_def, pathLoss_def, accessDist_def]
  refine Continuous.rpow_const ?_ (fun u_k ↦ Or.inl ?_)
  · exact continuous_const.add ((continuous_const.sub continuous_id).norm.div_const P.d₀)
  · linarith [div_nonneg (norm_nonneg (v - u_k)) P.hd₀.le]

/-- Continuity of $\mathrm{ICI}_{q'k}$ in user location $u_k$. -/
theorem continuous_iciTerm (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q' : Fin P.Q) :
    Continuous (fun u_k : PlanePoint ↦ iciTerm P dep μ cellDomain traffic q' u_k) := by
  simp_rw [iciTerm_def]; fun_prop

/-- Continuity of $\gamma_k(\mathbf{x}_{-q}, \mathbf{y}_{-q})$ in user location $u_k$. -/
theorem continuous_gammaFactor (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) :
    Continuous (fun u_k : PlanePoint ↦ gammaFactor P dep μ cellDomain traffic q u_k) := by
  simp_rw [gammaFactor_def]
  have hici : ∀ q', Continuous (fun u_k : PlanePoint ↦
      iciTerm P dep μ cellDomain traffic q' u_k) :=
    continuous_iciTerm P dep μ cellDomain traffic
  fun_prop

/-- Continuity of the user access spectral efficiency lower bound $R_{qk}^{(a)}$ in $u_k$. -/
theorem continuous_userAccessRate (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) :
    Continuous (fun u_k : PlanePoint ↦ userAccessRate P dep μ cellDomain traffic q u_k) := by
  simp_rw [userAccessRate_def]
  have hγ_inv : Continuous (fun u_k : PlanePoint ↦
      (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹) :=
    (continuous_gammaFactor P dep μ cellDomain traffic q).inv₀ fun u_k ↦
      (gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k).ne'
  have hsum : Continuous (fun u_k : PlanePoint ↦
      ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k) := by fun_prop
  refine (continuous_const.add (hγ_inv.mul hsum)).log fun u_k ↦ ?_
  dsimp only [Pi.add_apply, Pi.mul_apply]
  have h1 := inv_pos.mpr (gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k)
  have h2 : 0 ≤ ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k :=
    Finset.sum_nonneg fun n _ ↦ (accessPathLoss_pos P _ _).le
  linarith [mul_nonneg h1.le h2]

/-- Uniform upper bound on the user access spectral efficiency lower bound $R_{qk}^{(a)}$. -/
theorem userAccessRate_le_bound (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (u_k : PlanePoint) :
    userAccessRate P dep μ cellDomain traffic q u_k ≤
      Real.log (1 + (((P.N : ℝ) * (P.M : ℝ) - (P.K : ℝ)) * P.accessSNR /
        ((P.N : ℝ) * (P.K : ℝ))) * (P.N : ℝ)) := by
  rw [userAccessRate_def]
  have hNMK : (P.K : ℝ) < (P.N : ℝ) * (P.M : ℝ) := by exact_mod_cast P.hNMK
  have hN : (0 : ℝ) < P.N := Nat.cast_pos.mpr P.hN
  have hK : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
  set c : ℝ := ((P.N : ℝ) * (P.K : ℝ)) / (((P.N : ℝ) * (P.M : ℝ) - (P.K : ℝ)) * P.accessSNR)
  have hc_pos : 0 < c := div_pos (mul_pos hN hK) (mul_pos (sub_pos.mpr hNMK) P.accessSNR_pos)
  have hc_le_γ : c ≤ gammaFactor P dep μ cellDomain traffic q u_k := by
    rw [gammaFactor_def]
    have hsum : 0 ≤ ∑ q' ∈ Finset.univ.erase q, iciTerm P dep μ cellDomain traffic q' u_k :=
      Finset.sum_nonneg fun q' _ ↦ iciTerm_nonneg P dep μ cellDomain traffic htraffic q' u_k
    have hcoeff : 0 ≤ (P.M : ℝ) * P.accessSNR / (P.K : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) P.accessSNR_pos.le) hK.le
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * (((P.M : ℝ) * P.accessSNR / (P.K : ℝ)) *
          ∑ q' ∈ Finset.univ.erase q, iciTerm P dep μ cellDomain traffic q' u_k + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hcoeff hsum]) hc_pos.le
  have hγ_inv_le : (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ ≤
      (((P.N : ℝ) * (P.M : ℝ) - (P.K : ℝ)) * P.accessSNR / ((P.N : ℝ) * (P.K : ℝ))) := by
    simpa [c, inv_div] using (inv_le_inv₀ (hc_pos.trans_le hc_le_γ) hc_pos).mpr hc_le_γ
  have hsum_le : ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k ≤ (P.N : ℝ) := by
    calc ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k
        ≤ ∑ _n : Fin P.N, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
          rw [accessPathLoss_def,
            accessDist_def]; exact pathLoss_le_one P.hd₀ P.hα.le (norm_nonneg _)
      _ = (P.N : ℝ) := by simp
  have hsum_nonneg : 0 ≤ ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k :=
    Finset.sum_nonneg fun n _ ↦ (accessPathLoss_pos P _ _).le
  have hγ_inv_nonneg : 0 ≤ (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ :=
    inv_nonneg.mpr (gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k).le
  have hpre_nonneg : 0 ≤ ((P.N : ℝ) * (P.M : ℝ) - (P.K : ℝ)) * P.accessSNR /
      ((P.N : ℝ) * (P.K : ℝ)) :=
    (div_pos (mul_pos (sub_pos.mpr hNMK) P.accessSNR_pos) (mul_pos hN hK)).le
  refine Real.log_le_log (by linarith [mul_nonneg hγ_inv_nonneg hsum_nonneg]) ?_
  linarith [mul_le_mul hγ_inv_le hsum_le hsum_nonneg hpre_nonneg]

private lemma measurable_a1Weight (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) (m : Fin P.N) :
    Measurable (fun u_k : PlanePoint ↦ a1Weight P dep μ cellDomain traffic q m u_k) := by
  simp_rw [a1Weight_def, accessDist_def]
  have hd : Measurable (fun u_k : PlanePoint ↦ ‖dep.rrhLoc q m - u_k‖) :=
    (continuous_const.sub continuous_id).norm.measurable
  have hγ_inv : Measurable (fun u_k : PlanePoint ↦
      (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹) :=
    (continuous_gammaFactor P dep μ cellDomain traffic q).measurable.inv
  have hrpow : Measurable (fun u_k : PlanePoint ↦
      (1 + ‖dep.rrhLoc q m - u_k‖ / P.d₀) ^ (-1 - P.α)) := by
    refine (Continuous.rpow_const ?_ (fun u_k ↦ Or.inl ?_)).measurable
    · exact continuous_const.add ((continuous_const.sub continuous_id).norm.div_const P.d₀)
    · linarith [div_nonneg (norm_nonneg (dep.rrhLoc q m - u_k)) P.hd₀.le]
  have hsum : Measurable (fun u_k : PlanePoint ↦
      ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k) := by
    have hc : Continuous (fun u_k : PlanePoint ↦
        ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k) := by fun_prop
    exact hc.measurable
  exact (hγ_inv.mul hrpow).div (hd.mul (measurable_const.add (hγ_inv.mul hsum)))

private lemma integrable_userAccessRate_mul_traffic (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (μ : Measure PlanePoint)
    (cellDomain : Fin P.Q → Set PlanePoint) (traffic : Fin P.Q → PlanePoint → ℝ)
    (htraffic : ∀ q' u, 0 ≤ traffic q' u) (q : Fin P.Q)
    (hT_int : Integrable (traffic q) (μ.restrict (cellDomain q))) :
    Integrable (fun u_k ↦ userAccessRate P dep μ cellDomain traffic q u_k * traffic q u_k)
      (μ.restrict (cellDomain q)) := by
  set R_max := Real.log (1 + (((P.N : ℝ) * (P.M : ℝ) - (P.K : ℝ)) * P.accessSNR /
    ((P.N : ℝ) * (P.K : ℝ))) * (P.N : ℝ))
  refine hT_int.bdd_mul (c := R_max)
    (continuous_userAccessRate P dep μ cellDomain traffic htraffic q).aestronglyMeasurable
    (ae_of_all _ fun u_k ↦ ?_)
  rw [Real.norm_of_nonneg (userAccessRate_nonneg P dep μ cellDomain traffic htraffic q u_k)]
  exact userAccessRate_le_bound P dep μ cellDomain traffic htraffic q u_k

/-! ### Leibniz differentiation under the integral sign -/

/-- Differentiation under the integral sign for the cell-averaged access spectral efficiency
with respect to $x_{qm}$ (`Section IV.A`, `eqs. 12, 17, 19`). -/
theorem integral_userAccessRate_hasDerivAt_x (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (μ : Measure PlanePoint)
    (cellDomain : Fin P.Q → Set PlanePoint) (traffic : Fin P.Q → PlanePoint → ℝ)
    (htraffic : ∀ q' u, 0 ≤ traffic q' u) (q : Fin P.Q) (m : Fin P.N) {x y ε : ℝ}
    (hloc : dep.rrhLoc q m = mkPlanePoint x y) (hε : 0 < ε) (bound : PlanePoint → ℝ)
    (hF_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable
      (fun u_k ↦ userAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
        μ cellDomain traffic q u_k * traffic q u_k) (μ.restrict (cellDomain q)))
    (hF_int : Integrable
      (fun u_k ↦ userAccessRate P dep μ cellDomain traffic q u_k * traffic q u_k)
      (μ.restrict (cellDomain q)))
    (hF'_meas : AEStronglyMeasurable
      (fun u_k ↦ -(P.α / P.d₀) * a1Weight P dep μ cellDomain traffic q m u_k *
        (x - u_k 0) * traffic q u_k) (μ.restrict (cellDomain q)))
    (h_bound : ∀ᵐ u_k ∂μ.restrict (cellDomain q), ∀ t ∈ Metric.ball x ε,
      ‖-(P.α / P.d₀) * a1Weight P (dep.updateRRH q m (mkPlanePoint t y))
        μ cellDomain traffic q m u_k * (t - u_k 0) * traffic q u_k‖ ≤ bound u_k)
    (bound_int : Integrable bound (μ.restrict (cellDomain q)))
    (hne_ae : ∀ᵐ u_k ∂μ.restrict (cellDomain q), ∀ t ∈ Metric.ball x ε,
      mkPlanePoint t y ≠ u_k) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ u_k in cellDomain q,
        userAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
          μ cellDomain traffic q u_k * traffic q u_k ∂μ)
      (-(P.α / P.d₀) * ∫ u_k in cellDomain q,
        a1Weight P dep μ cellDomain traffic q m u_k * (x - u_k 0) * traffic q u_k ∂μ) x := by
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict (cellDomain q))
    (F := fun t u_k ↦ userAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
      μ cellDomain traffic q u_k * traffic q u_k)
    (F' := fun t u_k ↦ -(P.α / P.d₀) *
      a1Weight P (dep.updateRRH q m (mkPlanePoint t y)) μ cellDomain traffic q m u_k *
      (t - u_k 0) * traffic q u_k)
    (x₀ := x) (s := Metric.ball x ε) (bound := bound)
    (Metric.ball_mem_nhds x hε) hF_meas (by simpa [hdep_eq] using hF_int)
    (by simpa [hdep_eq] using hF'_meas) h_bound bound_int
    (by
      filter_upwards [hne_ae] with u_k hu_k t ht
      have hd := userAccessRate_hasDerivAt_x P (dep.updateRRH q m (mkPlanePoint t y))
        μ cellDomain traffic htraffic q m (by simp) (hu_k t ht)
      have hcongr : (fun s : ℝ ↦ userAccessRate P ((dep.updateRRH q m (mkPlanePoint t y)).updateRRH
          q m (mkPlanePoint s y)) μ cellDomain traffic q u_k) =
          fun s : ℝ ↦ userAccessRate P (dep.updateRRH q m (mkPlanePoint s y))
            μ cellDomain traffic q u_k := by ext s; rw [updateRRH_updateRRH_self]
      rw [hcongr] at hd
      exact hd.mul_const (traffic q u_k))
  refine hmain.2.congr_deriv ?_
  rw [hdep_eq, ← integral_const_mul]; congr 1; ext u_k; ring

/-- Differentiation under the integral sign for the cell-averaged access spectral efficiency
with respect to $y_{qm}$ (`Section IV.A`, `eqs. 12, 18, 19`). -/
theorem integral_userAccessRate_hasDerivAt_y (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (μ : Measure PlanePoint)
    (cellDomain : Fin P.Q → Set PlanePoint) (traffic : Fin P.Q → PlanePoint → ℝ)
    (htraffic : ∀ q' u, 0 ≤ traffic q' u) (q : Fin P.Q) (m : Fin P.N) {x y ε : ℝ}
    (hloc : dep.rrhLoc q m = mkPlanePoint x y) (hε : 0 < ε) (bound : PlanePoint → ℝ)
    (hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable
      (fun u_k ↦ userAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
        μ cellDomain traffic q u_k * traffic q u_k) (μ.restrict (cellDomain q)))
    (hF_int : Integrable
      (fun u_k ↦ userAccessRate P dep μ cellDomain traffic q u_k * traffic q u_k)
      (μ.restrict (cellDomain q)))
    (hF'_meas : AEStronglyMeasurable
      (fun u_k ↦ -(P.α / P.d₀) * a1Weight P dep μ cellDomain traffic q m u_k *
        (y - u_k 1) * traffic q u_k) (μ.restrict (cellDomain q)))
    (h_bound : ∀ᵐ u_k ∂μ.restrict (cellDomain q), ∀ t ∈ Metric.ball y ε,
      ‖-(P.α / P.d₀) * a1Weight P (dep.updateRRH q m (mkPlanePoint x t))
        μ cellDomain traffic q m u_k * (t - u_k 1) * traffic q u_k‖ ≤ bound u_k)
    (bound_int : Integrable bound (μ.restrict (cellDomain q)))
    (hne_ae : ∀ᵐ u_k ∂μ.restrict (cellDomain q), ∀ t ∈ Metric.ball y ε,
      mkPlanePoint x t ≠ u_k) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ u_k in cellDomain q,
        userAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
          μ cellDomain traffic q u_k * traffic q u_k ∂μ)
      (-(P.α / P.d₀) * ∫ u_k in cellDomain q,
        a1Weight P dep μ cellDomain traffic q m u_k * (y - u_k 1) * traffic q u_k ∂μ) y := by
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict (cellDomain q))
    (F := fun t u_k ↦ userAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
      μ cellDomain traffic q u_k * traffic q u_k)
    (F' := fun t u_k ↦ -(P.α / P.d₀) *
      a1Weight P (dep.updateRRH q m (mkPlanePoint x t)) μ cellDomain traffic q m u_k *
      (t - u_k 1) * traffic q u_k)
    (x₀ := y) (s := Metric.ball y ε) (bound := bound)
    (Metric.ball_mem_nhds y hε) hF_meas (by simpa [hdep_eq] using hF_int)
    (by simpa [hdep_eq] using hF'_meas) h_bound bound_int
    (by
      filter_upwards [hne_ae] with u_k hu_k t ht
      have hd := userAccessRate_hasDerivAt_y P (dep.updateRRH q m (mkPlanePoint x t))
        μ cellDomain traffic htraffic q m (by simp) (hu_k t ht)
      have hcongr : (fun s : ℝ ↦ userAccessRate P ((dep.updateRRH q m (mkPlanePoint x t)).updateRRH
          q m (mkPlanePoint x s)) μ cellDomain traffic q u_k) =
          fun s : ℝ ↦ userAccessRate P (dep.updateRRH q m (mkPlanePoint x s))
            μ cellDomain traffic q u_k := by ext s; rw [updateRRH_updateRRH_self]
      rw [hcongr] at hd
      exact hd.mul_const (traffic q u_k))
  refine hmain.2.congr_deriv ?_
  rw [hdep_eq, ← integral_const_mul]; congr 1; ext u_k; ring

private lemma volume_coord_eq_zero (i : Fin 2) (c : ℝ) :
    (volume : Measure PlanePoint) {u : PlanePoint | u i = c} = 0 := by
  let S : Submodule ℝ PlanePoint := LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : mkPlanePoint 1 1 ∈ S := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, PiLp.proj_apply] at hmem
    fin_cases i <;> simp at hmem
  have hS_vol : volume (S : Set PlanePoint) = 0 := Measure.addHaar_submodule volume S hS_ne
  have hset : {u : PlanePoint | u i = c} =
      (fun u ↦ u + (-mkPlanePoint c c)) ⁻¹' (S : Set PlanePoint) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, PiLp.proj_apply, S]
    fin_cases i <;> simp [add_neg_eq_zero]
  rw [hset, measure_preimage_add_right volume (-mkPlanePoint c c) (S : Set PlanePoint), hS_vol]

private lemma norm_deriv_integrand_le (P : NetworkParams) {w : ℝ} (hw : |w| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : ‖-(P.α / P.d₀) * w * t‖ ≤ (P.α / P.d₀) * t := by
  have hc_pos : 0 ≤ P.α / P.d₀ := div_nonneg P.hα.le P.hd₀.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hc_pos, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hc_pos) ht

private lemma aesm_userAccessRate_mul_traffic (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u) (q : Fin P.Q)
    (hT_int : Integrable (traffic q) (volume.restrict (cellDomain q))) :
    AEStronglyMeasurable
      (fun u_k ↦ userAccessRate P dep volume cellDomain traffic q u_k * traffic q u_k)
      (volume.restrict (cellDomain q)) :=
  (continuous_userAccessRate P dep volume cellDomain traffic htraffic q).aestronglyMeasurable.mul
    hT_int.aestronglyMeasurable

private lemma ae_coord_ne (i : Fin 2) (c : ℝ) :
    ∀ᵐ u_k ∂(volume : Measure PlanePoint), u_k i ≠ c :=
  ae_iff.mpr (by simpa using volume_coord_eq_zero i c)

private lemma aesm_deriv_integrand (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) (m : Fin P.N)
    (i : Fin 2) (c : ℝ) (hT_int : Integrable (traffic q) (volume.restrict (cellDomain q))) :
    AEStronglyMeasurable
      (fun u_k ↦ -(P.α / P.d₀) * a1Weight P dep volume cellDomain traffic q m u_k *
        (c - u_k i) * traffic q u_k) (volume.restrict (cellDomain q)) :=
  ((measurable_const.mul (measurable_a1Weight P dep volume cellDomain traffic q m)).mul
    (continuous_const.sub (EuclideanSpace.proj i).continuous).measurable).aestronglyMeasurable.mul
    hT_int.aestronglyMeasurable

/-- Leibniz differentiation under `volume` for `cellAvgAccessRate` with respect to $x_{qm}$. -/
theorem cellAvgAccessRate_hasDerivAt_x_volume (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hT_int : Integrable (traffic q) (volume.restrict (cellDomain q))) :
    HasDerivAt
      (fun t : ℝ ↦ cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
        volume cellDomain traffic q)
      (-(P.α / P.d₀) * ∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * (x - u_k 0) * traffic q u_k ∂volume)
      x := by
  simp_rw [cellAvgAccessRate_def]
  let bound : PlanePoint → ℝ := fun u_k ↦ (P.α / P.d₀) * traffic q u_k
  refine integral_userAccessRate_hasDerivAt_x P dep volume cellDomain traffic htraffic q m hloc
    zero_lt_one bound (Filter.Eventually.of_forall fun t ↦
      aesm_userAccessRate_mul_traffic P _ cellDomain traffic htraffic q hT_int)
    (integrable_userAccessRate_mul_traffic P dep volume cellDomain traffic htraffic q hT_int)
    (aesm_deriv_integrand P dep cellDomain traffic q m 0 x hT_int)
    (ae_of_all _ fun u_k t _ ↦ by
      simpa only [mul_assoc, bound] using norm_deriv_integrand_le P
        (abs_a1Weight_mul_sub_x_le P (dep.updateRRH q m (mkPlanePoint t y))
          volume cellDomain traffic htraffic q m (x := t) (y := y) (by simp) u_k) (htraffic q u_k))
    (hT_int.const_mul (P.α / P.d₀)) ?_
  filter_upwards [ae_restrict_of_ae (ae_coord_ne 1 y)] with u_k hu_k t _ heq
  exact hu_k (by rw [← heq, mkPlanePoint_apply_one])

/-- Leibniz differentiation under `volume` for `cellAvgAccessRate` with respect to $y_{qm}$. -/
theorem cellAvgAccessRate_hasDerivAt_y_volume (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hT_int : Integrable (traffic q) (volume.restrict (cellDomain q))) :
    HasDerivAt
      (fun t : ℝ ↦ cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
        volume cellDomain traffic q)
      (-(P.α / P.d₀) * ∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * (y - u_k 1) * traffic q u_k ∂volume)
      y := by
  simp_rw [cellAvgAccessRate_def]
  let bound : PlanePoint → ℝ := fun u_k ↦ (P.α / P.d₀) * traffic q u_k
  refine integral_userAccessRate_hasDerivAt_y P dep volume cellDomain traffic htraffic q m hloc
    zero_lt_one bound (Filter.Eventually.of_forall fun t ↦
      aesm_userAccessRate_mul_traffic P _ cellDomain traffic htraffic q hT_int)
    (integrable_userAccessRate_mul_traffic P dep volume cellDomain traffic htraffic q hT_int)
    (aesm_deriv_integrand P dep cellDomain traffic q m 1 y hT_int)
    (ae_of_all _ fun u_k t _ ↦ by
      simpa only [mul_assoc, bound] using norm_deriv_integrand_le P
        (abs_a1Weight_mul_sub_y_le P (dep.updateRRH q m (mkPlanePoint x t))
          volume cellDomain traffic htraffic q m (x := x) (y := t) (by simp) u_k) (htraffic q u_k))
    (hT_int.const_mul (P.α / P.d₀)) ?_
  filter_upwards [ae_restrict_of_ae (ae_coord_ne 0 x)] with u_k hu_k t _ heq
  exact hu_k (by rw [← heq, mkPlanePoint_apply_zero])

/-! ### Concrete hotspot traffic non-vacuity witness -/

private lemma userAccessRate_pos (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (u_k : PlanePoint) :
    0 < userAccessRate P dep μ cellDomain traffic q u_k := by
  rw [userAccessRate_def]
  refine Real.log_pos ?_
  have hγ := inv_pos.mpr (gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k)
  have hne : (Finset.univ : Finset (Fin P.N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp P.hN)
  have hs : 0 < ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k :=
    Finset.sum_pos (fun n _ ↦ accessPathLoss_pos P _ _) hne
  linarith [mul_pos hγ hs]

/-- Concrete hotspot traffic configuration with two Gaussian clusters and uniform background. -/
@[expose] def sampleHotspotConfig : HotspotConfig where
  Nh := 2
  hNh := by norm_num
  centers := fun i ↦ if i.val = 0 then mkPlanePoint 50 25 else mkPlanePoint (-50) (-25)
  σh := 50
  hσh := by norm_num
  P₀ := 1 / 2
  hP₀_nonneg := by norm_num
  hP₀_le := by norm_num
  cellArea := 1
  hArea := by norm_num
  normConst := 1
  hNorm := by norm_num

/-- Concrete cell coverage regions defined as closed disks of radius $500$ around each CU. -/
@[expose] def sampleCellDomain (q : Fin sampleNetworkParams.Q) : Set PlanePoint :=
  Metric.closedBall (sampleNetworkDeployment.cuLoc q) 500

/-- Non-vacuity witness for `cellAvgAccessRate_hasDerivAt_x_volume` on `sampleHotspotConfig` and
`sampleCellDomain`. -/
theorem sampleCell_accessRate_pos_and_hasDerivAt :
    let q0 : Fin sampleNetworkParams.Q := ⟨0, sampleNetworkParams.hQ⟩
    let m0 : Fin sampleNetworkParams.N := ⟨0, sampleNetworkParams.hN⟩
    let traffic : Fin sampleNetworkParams.Q → PlanePoint → ℝ :=
      fun _ ↦ trafficPDF sampleHotspotConfig
    (∀ q' u, 0 ≤ traffic q' u) ∧
      Integrable (traffic q0) (volume.restrict (sampleCellDomain q0)) ∧
      0 < cellAvgAccessRate sampleNetworkParams sampleNetworkDeployment
        volume sampleCellDomain traffic q0 ∧
      HasDerivAt
        (fun t : ℝ ↦ cellAvgAccessRate sampleNetworkParams
          (sampleNetworkDeployment.updateRRH q0 m0 (mkPlanePoint t 50))
          volume sampleCellDomain traffic q0)
        (-(sampleNetworkParams.α / sampleNetworkParams.d₀) *
          ∫ u_k in sampleCellDomain q0,
            a1Weight sampleNetworkParams sampleNetworkDeployment
              volume sampleCellDomain traffic q0 m0 u_k * (100 - u_k 0) * traffic q0 u_k ∂volume)
        100 := by
  intro q0 m0 traffic
  have htraffic : ∀ q' u, 0 ≤ traffic q' u := fun _ u ↦ trafficPDF_nonneg sampleHotspotConfig u
  have hT_int : Integrable (traffic q0) (volume.restrict (sampleCellDomain q0)) :=
    (continuous_trafficPDF sampleHotspotConfig).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hpos : 0 < cellAvgAccessRate sampleNetworkParams sampleNetworkDeployment
      volume sampleCellDomain traffic q0 := by
    rw [cellAvgAccessRate_def]
    set f : PlanePoint → ℝ := fun u_k ↦
      userAccessRate sampleNetworkParams sampleNetworkDeployment
        volume sampleCellDomain traffic q0 u_k * traffic q0 u_k
    have hf_pos : ∀ u_k, 0 < f u_k := fun u_k ↦ mul_pos (userAccessRate_pos sampleNetworkParams
      sampleNetworkDeployment volume sampleCellDomain traffic htraffic q0 u_k)
      (trafficPDF_pos sampleHotspotConfig u_k)
    have hf_int := integrable_userAccessRate_mul_traffic sampleNetworkParams
      sampleNetworkDeployment volume sampleCellDomain traffic htraffic q0 hT_int
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u ↦ (hf_pos u).le) hf_int]
    have hsupp : Function.support f ∩ sampleCellDomain q0 = sampleCellDomain q0 := by
      ext u; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      exact fun _ ↦ (hf_pos u).ne'
    rw [hsupp]
    have hball_pos : 0 < volume (Metric.ball (sampleNetworkDeployment.cuLoc q0) 500) :=
      Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self (by norm_num)⟩
    exact hball_pos.trans_le (measure_mono Metric.ball_subset_closedBall)
  exact ⟨htraffic, hT_int, hpos, cellAvgAccessRate_hasDerivAt_x_volume sampleNetworkParams
    sampleNetworkDeployment sampleCellDomain traffic htraffic q0 m0 rfl hT_int⟩

end Papers.arxiv_2102_02970
