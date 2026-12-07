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

public import Papers.arxiv_2102_02970.AccessDerivatives

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chain-Rule Derivatives and Stationarity of the Direct Lagrangian

Formalizes the full chain-rule partial derivatives of the Marcum-$Q$ argument factors
$J_{2_{qm}}$, $J_{3_q}$, and $J_{1_{qn}}$, the backhaul outage probability $P_{qn}$, and the
direct Lagrangian `directLagrangian` with respect to RRH coordinates $(x_{qm}, y_{qm})$, together
with both the abstract and integral-wired fixed-point stationarity equations on
`cellAvgAccessRate` (`Section IV.A`, eqs. 15–22) of Ammar et al. (`arXiv:2102.02970v2`).

## Main declarations

* `j2Factor_hasDerivAt_x`, `j2Factor_hasDerivAt_y`, `j3Factor_hasDerivAt`,
  `j1Factor_hasDerivAt_x_self`, `j1Factor_hasDerivAt_y_self`, `j1Factor_hasDerivAt_x_ne`,
  `j1Factor_hasDerivAt_y_ne`: chain-rule derivatives of $J_{2_{qm}}$, $J_{3_q}$, and $J_{1_{qn}}$
  (`eq. 15`).
* `a4Coeff_eq_sum_a2Coeff`, `backhaulOutageProb_hasDerivAt_x_self`,
  `backhaulOutageProb_hasDerivAt_y_self`, `backhaulOutageProb_hasDerivAt_x_ne`,
  `backhaulOutageProb_hasDerivAt_y_ne`: coordinate derivatives of $P_{qn}(\mathbf{x}, \mathbf{y})$
  in terms of $A_2$, $A_3$, and $A_4$ (`eqs. 20–22`).
* `directLagrangian_hasDerivAt_x`, `directLagrangian_hasDerivAt_y`,
  `directLagrangian_deriv_eq_zero_iff_x`, `directLagrangian_deriv_eq_zero_iff_y`: exact partial
  derivatives and fixed-point stationarity equivalences for `directLagrangian` (`eqs. 16–18`).
* `directLagrangian_cellAvgAccessRate_stationary_x_iff`,
  `directLagrangian_cellAvgAccessRate_stationary_y_iff`: end-to-end Lebesgue-integral stationarity
  equivalences on `cellAvgAccessRate` (`eqs. 17–18`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2102_02970

/-! ### Private analytic helpers -/

private lemma j2Factor_eq_rpow (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) :
    j2Factor P dep q n =
      (1 / P.η₂) * Real.sqrt (2 / P.backhaulSNR) *
        (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2) := by
  rw [j2Factor_def, backhaulPathLoss_def, pathLoss_def]
  have hd : 0 ≤ backhaulDist dep q n := backhaulDist_nonneg dep q n
  have hbase : 0 < 1 + backhaulDist dep q n / P.d₀ := by linarith [div_nonneg hd P.hd₀.le]
  have hdiv :
      2 / (P.backhaulSNR * (1 + backhaulDist dep q n / P.d₀) ^ (-P.α)) =
      (2 / P.backhaulSNR) * (1 + backhaulDist dep q n / P.d₀) ^ P.α := by
    rw [Real.rpow_neg hbase.le, div_mul_eq_div_div, div_inv_eq_mul]
  rw [hdiv, Real.sqrt_mul (by positivity [P.backhaulSNR_pos]),
    Real.sqrt_eq_rpow ((1 + backhaulDist dep q n / P.d₀) ^ P.α),
    ← Real.rpow_mul hbase.le, mul_assoc]
  congr 2
  ring

private lemma j2Factor_pos (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) : 0 < j2Factor P dep q n := by
  rw [j2Factor_def]
  have hden : 0 < P.backhaulSNR * backhaulPathLoss P dep q n :=
    mul_pos P.backhaulSNR_pos (backhaulPathLoss_pos P dep q n)
  positivity [P.hη₂]

private lemma j3Factor_pos (P : NetworkParams) {R_bar : ℝ} (hR : 0 < R_bar) :
    0 < j3Factor P R_bar := by
  rw [j3Factor_def]
  have hK : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
  have hexp : 1 < Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) :=
    Real.one_lt_exp_iff.mpr (by positivity [P.hω, P.hωc, hR])
  exact Real.sqrt_pos.mpr (sub_pos.mpr hexp)

private lemma j1Factor_pos (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ} (hR : 0 < R_bar) :
    0 < j1Factor P dep q n R_bar := by
  rw [j1Factor_def]
  exact mul_pos (j2Factor_pos P dep q n) (j3Factor_pos P hR)

private lemma sqrt_two_div_half_eq (P : NetworkParams) :
    Real.sqrt (2 / P.backhaulSNR) / 2 = 1 / Real.sqrt (2 * P.backhaulSNR) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hneρ : Real.sqrt P.backhaulSNR ≠ 0 := (Real.sqrt_pos.mpr P.backhaulSNR_pos).ne'
  field_simp [hne2, hneρ]
  linarith

private lemma j2_mul_j3_deriv (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ} (hR : 0 < R_bar) :
    j2Factor P dep q n *
      (((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)) /
        (2 * Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) =
      ((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)) /
        (P.η₂ * Real.sqrt (2 * P.backhaulSNR *
          (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) *
        (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2) := by
  rw [j2Factor_eq_rpow]
  have hK : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
  have he_pos : 0 < Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity [P.hω, P.hωc, hR]))
  have hsqrt : Real.sqrt (2 / P.backhaulSNR) / (2 * Real.sqrt (Real.exp
      ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1)) =
      1 / Real.sqrt (2 * P.backhaulSNR *
        (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1)) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by positivity [P.backhaulSNR_pos]),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hneρ : Real.sqrt P.backhaulSNR ≠ 0 := (Real.sqrt_pos.mpr P.backhaulSNR_pos).ne'
    have hnee : Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) ≠ 0 :=
      (Real.sqrt_pos.mpr he_pos).ne'
    field_simp [hne2, hneρ, hnee]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (1 / P.η₂) * Real.sqrt (2 / P.backhaulSNR) *
        (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2) *
        (((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)) /
          (2 * Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1)))
      = (1 / P.η₂) * (Real.sqrt (2 / P.backhaulSNR) /
          (2 * Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) *
        ((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)) *
        (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2) := by ring
    _ = ((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)) /
        (P.η₂ * Real.sqrt (2 * P.backhaulSNR *
          (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) *
        (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2) := by rw [hsqrt]; ring

private lemma marcumQOne_sub_hasDerivAt (P : NetworkParams) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂) s)
      (b * Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + b ^ 2 / 2)) *
        Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * b)) b := by
  have h := (Real.hasDerivAt_marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂) hb).const_sub 1
  refine h.congr_deriv ?_
  have hexp : -((Real.sqrt 2 * P.η₁ / P.η₂) ^ 2 + b ^ 2) / 2 =
      -((P.η₁ ^ 2 / P.η₂ ^ 2) + b ^ 2 / 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hexp]
  ring

/-! ### Chain-rule derivatives of $J_2$, $J_3$, $J_1$, and $P_{qn}$ -/

/-- Partial derivative of $J_{2_{qm}}$ with respect to $x_{qm}$ (`eq. 15`). -/
theorem j2Factor_hasDerivAt_x (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) :
    HasDerivAt (fun t : ℝ ↦ j2Factor P (dep.updateRRH q m (mkPlanePoint t y)) q m)
      ((P.α / P.d₀) * (1 / (P.η₂ * Real.sqrt (2 * P.backhaulSNR))) *
        ((1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) / backhaulDist dep q m) *
        (x - dep.cuLoc q 0)) x := by
  have hd_pos : 0 < backhaulDist dep q m := by
    rw [backhaulDist_def, hloc]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hbase_pos : 0 < 1 + backhaulDist dep q m / P.d₀ := by
    linarith [div_nonneg hd_pos.le P.hd₀.le]
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hlin : HasDerivAt
      (fun t : ℝ ↦ 1 + backhaulDist (dep.updateRRH q m (mkPlanePoint t y)) q m / P.d₀)
      (((x - dep.cuLoc q 0) / backhaulDist dep q m) / P.d₀) x :=
    ((backhaulDist_hasDerivAt_x dep q m hloc hne).div_const P.d₀).const_add 1
  have hrpow : HasDerivAt
      (fun t : ℝ ↦
        (1 + backhaulDist (dep.updateRRH q m (mkPlanePoint t y)) q m / P.d₀) ^ (P.α / 2))
      ((P.α / 2) * (1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) *
        (((x - dep.cuLoc q 0) / backhaulDist dep q m) / P.d₀)) x := by
    have hpt : HasDerivAt (fun s : ℝ ↦ s ^ (P.α / 2))
        ((P.α / 2) *
          (1 + backhaulDist (dep.updateRRH q m (mkPlanePoint x y)) q m / P.d₀) ^ (P.α / 2 - 1))
        (1 + backhaulDist (dep.updateRRH q m (mkPlanePoint x y)) q m / P.d₀) := by
      rw [hdep_eq]
      exact Real.hasDerivAt_rpow_const (Or.inl hbase_pos.ne')
    have hc := HasDerivAt.comp (h₂ := fun s : ℝ ↦ s ^ (P.α / 2)) x hpt hlin
    rw [hdep_eq] at hc
    exact hc
  have hmul := hrpow.const_mul ((1 / P.η₂) * Real.sqrt (2 / P.backhaulSNR))
  have heq : (fun t : ℝ ↦ j2Factor P (dep.updateRRH q m (mkPlanePoint t y)) q m) =
      fun t : ℝ ↦ (1 / P.η₂) * Real.sqrt (2 / P.backhaulSNR) *
        (1 + backhaulDist (dep.updateRRH q m (mkPlanePoint t y)) q m / P.d₀) ^ (P.α / 2) := by
    ext t
    exact j2Factor_eq_rpow P _ q m
  rw [heq]
  refine hmul.congr_deriv ?_
  calc
    (1 / P.η₂) * Real.sqrt (2 / P.backhaulSNR) *
        ((P.α / 2) * (1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) *
          (((x - dep.cuLoc q 0) / backhaulDist dep q m) / P.d₀))
      = (P.α / P.d₀) * ((1 / P.η₂) * (Real.sqrt (2 / P.backhaulSNR) / 2)) *
        ((1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) / backhaulDist dep q m) *
        (x - dep.cuLoc q 0) := by ring
    _ = (P.α / P.d₀) * (1 / (P.η₂ * Real.sqrt (2 * P.backhaulSNR))) *
        ((1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) / backhaulDist dep q m) *
        (x - dep.cuLoc q 0) := by rw [sqrt_two_div_half_eq P]; ring

/-- Partial derivative of $J_{2_{qm}}$ with respect to $y_{qm}$ (`eq. 15`). -/
theorem j2Factor_hasDerivAt_y (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) :
    HasDerivAt (fun t : ℝ ↦ j2Factor P (dep.updateRRH q m (mkPlanePoint x t)) q m)
      ((P.α / P.d₀) * (1 / (P.η₂ * Real.sqrt (2 * P.backhaulSNR))) *
        ((1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) / backhaulDist dep q m) *
        (y - dep.cuLoc q 1)) y := by
  have hd_pos : 0 < backhaulDist dep q m := by
    rw [backhaulDist_def, hloc]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hbase_pos : 0 < 1 + backhaulDist dep q m / P.d₀ := by
    linarith [div_nonneg hd_pos.le P.hd₀.le]
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hlin : HasDerivAt
      (fun t : ℝ ↦ 1 + backhaulDist (dep.updateRRH q m (mkPlanePoint x t)) q m / P.d₀)
      (((y - dep.cuLoc q 1) / backhaulDist dep q m) / P.d₀) y :=
    ((backhaulDist_hasDerivAt_y dep q m hloc hne).div_const P.d₀).const_add 1
  have hrpow : HasDerivAt
      (fun t : ℝ ↦
        (1 + backhaulDist (dep.updateRRH q m (mkPlanePoint x t)) q m / P.d₀) ^ (P.α / 2))
      ((P.α / 2) * (1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) *
        (((y - dep.cuLoc q 1) / backhaulDist dep q m) / P.d₀)) y := by
    have hpt : HasDerivAt (fun s : ℝ ↦ s ^ (P.α / 2))
        ((P.α / 2) *
          (1 + backhaulDist (dep.updateRRH q m (mkPlanePoint x y)) q m / P.d₀) ^ (P.α / 2 - 1))
        (1 + backhaulDist (dep.updateRRH q m (mkPlanePoint x y)) q m / P.d₀) := by
      rw [hdep_eq]
      exact Real.hasDerivAt_rpow_const (Or.inl hbase_pos.ne')
    have hc := HasDerivAt.comp (h₂ := fun s : ℝ ↦ s ^ (P.α / 2)) y hpt hlin
    rw [hdep_eq] at hc
    exact hc
  have hmul := hrpow.const_mul ((1 / P.η₂) * Real.sqrt (2 / P.backhaulSNR))
  have heq : (fun t : ℝ ↦ j2Factor P (dep.updateRRH q m (mkPlanePoint x t)) q m) =
      fun t : ℝ ↦ (1 / P.η₂) * Real.sqrt (2 / P.backhaulSNR) *
        (1 + backhaulDist (dep.updateRRH q m (mkPlanePoint x t)) q m / P.d₀) ^ (P.α / 2) := by
    ext t
    exact j2Factor_eq_rpow P _ q m
  rw [heq]
  refine hmul.congr_deriv ?_
  calc
    (1 / P.η₂) * Real.sqrt (2 / P.backhaulSNR) *
        ((P.α / 2) * (1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) *
          (((y - dep.cuLoc q 1) / backhaulDist dep q m) / P.d₀))
      = (P.α / P.d₀) * ((1 / P.η₂) * (Real.sqrt (2 / P.backhaulSNR) / 2)) *
        ((1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) / backhaulDist dep q m) *
        (y - dep.cuLoc q 1) := by ring
    _ = (P.α / P.d₀) * (1 / (P.η₂ * Real.sqrt (2 * P.backhaulSNR))) *
        ((1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) / backhaulDist dep q m) *
        (y - dep.cuLoc q 1) := by rw [sqrt_two_div_half_eq P]; ring

/-- Derivative of $J_{3_q}(\bar{R}_q)$ with respect to $\bar{R}_q > 0$ (`eq. 15`). -/
theorem j3Factor_hasDerivAt (P : NetworkParams) {R_bar : ℝ} (hR : 0 < R_bar) :
    HasDerivAt (j3Factor P)
      (((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)) /
        (2 * Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) R_bar := by
  let c : ℝ := (P.K : ℝ) * (P.ω / P.ωc)
  have hc : 0 < c := by
    have hK : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
    dsimp [c]
    positivity [P.hω, P.hωc]
  have hsub_pos : 0 < Real.exp (c * R_bar) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hR))
  have hlin : HasDerivAt (fun r : ℝ ↦ c * r) c R_bar := by
    simpa using (hasDerivAt_id R_bar).const_mul c
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r) - 1) (Real.exp (c * R_bar) * c) R_bar :=
    ((Real.hasDerivAt_exp (c * R_bar)).comp R_bar hlin).sub_const 1
  have hsqrt := (Real.hasDerivAt_sqrt hsub_pos.ne').comp R_bar hexp
  have heq : j3Factor P = fun r : ℝ ↦ Real.sqrt (Real.exp (c * r) - 1) := by
    ext r
    exact j3Factor_def P r
  rw [heq]
  refine hsqrt.congr_deriv ?_
  dsimp [c]
  ring

/-- Relation between $A_4$ and the off-index sum of $A_2$ coefficients (`eqs. 20, 22`). -/
theorem a4Coeff_eq_sum_a2Coeff (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam : Fin P.N → ℝ) :
    a4Coeff P dep q m R_bar lam =
      ∑ n ∈ Finset.univ.erase m, a2Coeff P dep q n R_bar (lam n) := by
  rw [a4Coeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [a2Coeff_def]
  dsimp only
  ring

/-- Partial derivative of $J_{1_{qm}}$ with respect to $x_{qm}$ (`eq. 15`). -/
theorem j1Factor_hasDerivAt_x_self (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (Rbar_fn : ℝ → ℝ) (dR : ℝ)
    (hR_pos : 0 < Rbar_fn x) (hR_deriv : HasDerivAt Rbar_fn dR x) :
    HasDerivAt
      (fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint t y)) q m (Rbar_fn t))
      ((P.α / P.d₀) * (1 / (P.η₂ * Real.sqrt (2 * P.backhaulSNR))) *
          ((1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) / backhaulDist dep q m) *
          (x - dep.cuLoc q 0) * j3Factor P (Rbar_fn x) +
        j2Factor P dep q m *
          (((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * Rbar_fn x)) /
            (2 * Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * Rbar_fn x) - 1)) * dR)) x := by
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hj2 := j2Factor_hasDerivAt_x P dep q m hloc hne
  have hj3 := (j3Factor_hasDerivAt P hR_pos).comp x hR_deriv
  have heq : (fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint t y)) q m (Rbar_fn t)) =
      fun t : ℝ ↦ j2Factor P (dep.updateRRH q m (mkPlanePoint t y)) q m *
        j3Factor P (Rbar_fn t) := by
    ext t
    exact j1Factor_def P _ q m _
  rw [heq]
  have hmul := hj2.mul hj3
  rw [hdep_eq] at hmul
  exact hmul

/-- Partial derivative of $J_{1_{qm}}$ with respect to $y_{qm}$ (`eq. 15`). -/
theorem j1Factor_hasDerivAt_y_self (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (Rbar_fn : ℝ → ℝ) (dR : ℝ)
    (hR_pos : 0 < Rbar_fn y) (hR_deriv : HasDerivAt Rbar_fn dR y) :
    HasDerivAt
      (fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint x t)) q m (Rbar_fn t))
      ((P.α / P.d₀) * (1 / (P.η₂ * Real.sqrt (2 * P.backhaulSNR))) *
          ((1 + backhaulDist dep q m / P.d₀) ^ (P.α / 2 - 1) / backhaulDist dep q m) *
          (y - dep.cuLoc q 1) * j3Factor P (Rbar_fn y) +
        j2Factor P dep q m *
          (((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * Rbar_fn y)) /
            (2 * Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * Rbar_fn y) - 1)) * dR)) y := by
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hj2 := j2Factor_hasDerivAt_y P dep q m hloc hne
  have hj3 := (j3Factor_hasDerivAt P hR_pos).comp y hR_deriv
  have heq : (fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint x t)) q m (Rbar_fn t)) =
      fun t : ℝ ↦ j2Factor P (dep.updateRRH q m (mkPlanePoint x t)) q m *
        j3Factor P (Rbar_fn t) := by
    ext t
    exact j1Factor_def P _ q m _
  rw [heq]
  have hmul := hj2.mul hj3
  rw [hdep_eq] at hmul
  exact hmul

/-- Partial derivative of $J_{1_{qn}}$ ($n \ne m$) with respect to $x_{qm}$ (`eq. 15`). -/
theorem j1Factor_hasDerivAt_x_ne (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) {m n : Fin P.N} (hnm : n ≠ m) (x y : ℝ) (Rbar_fn : ℝ → ℝ) (dR : ℝ)
    (hR_pos : 0 < Rbar_fn x) (hR_deriv : HasDerivAt Rbar_fn dR x) :
    HasDerivAt
      (fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint t y)) q n (Rbar_fn t))
      (j2Factor P dep q n *
        (((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * Rbar_fn x)) /
          (2 * Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * Rbar_fn x) - 1)) * dR)) x := by
  have hj2_eq : ∀ t : ℝ, j2Factor P (dep.updateRRH q m (mkPlanePoint t y)) q n =
      j2Factor P dep q n := by
    intro t
    rw [j2Factor_def, j2Factor_def, backhaulPathLoss_def, backhaulPathLoss_def,
      backhaulDist_def, backhaulDist_def,
      NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh dep q hnm,
      NetworkDeployment.updateRRH_cuLoc]
  have heq : (fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint t y)) q n (Rbar_fn t)) =
      fun t : ℝ ↦ j2Factor P dep q n * j3Factor P (Rbar_fn t) := by
    ext t
    rw [j1Factor_def, hj2_eq t]
  rw [heq]
  exact ((j3Factor_hasDerivAt P hR_pos).comp x hR_deriv).const_mul (j2Factor P dep q n)

/-- Partial derivative of $J_{1_{qn}}$ ($n \ne m$) with respect to $y_{qm}$ (`eq. 15`). -/
theorem j1Factor_hasDerivAt_y_ne (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) {m n : Fin P.N} (hnm : n ≠ m) (x y : ℝ) (Rbar_fn : ℝ → ℝ) (dR : ℝ)
    (hR_pos : 0 < Rbar_fn y) (hR_deriv : HasDerivAt Rbar_fn dR y) :
    HasDerivAt
      (fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint x t)) q n (Rbar_fn t))
      (j2Factor P dep q n *
        (((P.K : ℝ) * (P.ω / P.ωc) * Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * Rbar_fn y)) /
          (2 * Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * Rbar_fn y) - 1)) * dR)) y := by
  have hj2_eq : ∀ t : ℝ, j2Factor P (dep.updateRRH q m (mkPlanePoint x t)) q n =
      j2Factor P dep q n := by
    intro t
    rw [j2Factor_def, j2Factor_def, backhaulPathLoss_def, backhaulPathLoss_def,
      backhaulDist_def, backhaulDist_def,
      NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh dep q hnm,
      NetworkDeployment.updateRRH_cuLoc]
  have heq : (fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint x t)) q n (Rbar_fn t)) =
      fun t : ℝ ↦ j2Factor P dep q n * j3Factor P (Rbar_fn t) := by
    ext t
    rw [j1Factor_def, hj2_eq t]
  rw [heq]
  exact ((j3Factor_hasDerivAt P hR_pos).comp y hR_deriv).const_mul (j2Factor P dep q n)

/-- Partial derivative of $P_{qm}$ with respect to $x_{qm}$ (`Section IV.A`, `eqs. 20, 21`). -/
theorem backhaulOutageProb_hasDerivAt_x_self (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) (m : Fin P.N) {x y : ℝ}
    (hloc : dep.rrhLoc q m = mkPlanePoint x y) (hne : mkPlanePoint x y ≠ dep.cuLoc q)
    (Rbar_fn : ℝ → ℝ) (Ix : ℝ) (hR_pos : 0 < Rbar_fn x)
    (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Ix) x) :
    HasDerivAt
      (fun t : ℝ ↦ backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint t y)) q m (Rbar_fn t))
      ((P.α / P.d₀) *
        (-a2Coeff P dep q m (Rbar_fn x) 1 * Ix +
          a3Coeff P dep q m (Rbar_fn x) 1 * (x - dep.cuLoc q 0))) x := by
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hj1 := j1Factor_hasDerivAt_x_self P dep q m hloc hne Rbar_fn
    (-(P.α / P.d₀) * Ix) hR_pos hR_deriv
  have hcomp := HasDerivAt.comp
    (h₂ := fun s : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂) s)
    (h := fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint t y)) q m (Rbar_fn t))
    x (by simpa [hdep_eq] using marcumQOne_sub_hasDerivAt P (j1Factor_pos P dep q m hR_pos)) hj1
  have hev : (fun t : ℝ ↦ backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint t y)) q m
      (Rbar_fn t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
        (j1Factor P (dep.updateRRH q m (mkPlanePoint t y)) q m (Rbar_fn t)) := by
    filter_upwards [hR_deriv.continuousAt.eventually (lt_mem_nhds hR_pos)] with t ht
    rw [backhaulOutageProb_def, ← j1Factor_eq P _ q m ht.le]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [a2Coeff_def, a3Coeff_def]
  dsimp only
  have hmul_j := congrArg (· * (-(P.α / P.d₀) * Ix)) (j2_mul_j3_deriv P dep q m hR_pos)
  rw [mul_assoc] at hmul_j
  have hexp_comm : -(j1Factor P dep q m (Rbar_fn x) ^ 2 / 2) + -(P.η₁ ^ 2 / P.η₂ ^ 2) =
      -((P.η₁ ^ 2 / P.η₂ ^ 2) + j1Factor P dep q m (Rbar_fn x) ^ 2 / 2) := by ring
  rw [hmul_j, j3Factor_def, hexp_comm]
  ring

/-- Partial derivative of $P_{qm}$ with respect to $y_{qm}$ (`Section IV.A`, `eqs. 20, 21`). -/
theorem backhaulOutageProb_hasDerivAt_y_self (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) (m : Fin P.N) {x y : ℝ}
    (hloc : dep.rrhLoc q m = mkPlanePoint x y) (hne : mkPlanePoint x y ≠ dep.cuLoc q)
    (Rbar_fn : ℝ → ℝ) (Iy : ℝ) (hR_pos : 0 < Rbar_fn y)
    (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Iy) y) :
    HasDerivAt
      (fun t : ℝ ↦ backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint x t)) q m (Rbar_fn t))
      ((P.α / P.d₀) *
        (-a2Coeff P dep q m (Rbar_fn y) 1 * Iy +
          a3Coeff P dep q m (Rbar_fn y) 1 * (y - dep.cuLoc q 1))) y := by
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hj1 := j1Factor_hasDerivAt_y_self P dep q m hloc hne Rbar_fn
    (-(P.α / P.d₀) * Iy) hR_pos hR_deriv
  have hcomp := HasDerivAt.comp
    (h₂ := fun s : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂) s)
    (h := fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint x t)) q m (Rbar_fn t))
    y (by simpa [hdep_eq] using marcumQOne_sub_hasDerivAt P (j1Factor_pos P dep q m hR_pos)) hj1
  have hev : (fun t : ℝ ↦ backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint x t)) q m
      (Rbar_fn t)) =ᶠ[𝓝 y]
      fun t : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
        (j1Factor P (dep.updateRRH q m (mkPlanePoint x t)) q m (Rbar_fn t)) := by
    filter_upwards [hR_deriv.continuousAt.eventually (lt_mem_nhds hR_pos)] with t ht
    rw [backhaulOutageProb_def, ← j1Factor_eq P _ q m ht.le]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [a2Coeff_def, a3Coeff_def]
  dsimp only
  have hmul_j := congrArg (· * (-(P.α / P.d₀) * Iy)) (j2_mul_j3_deriv P dep q m hR_pos)
  rw [mul_assoc] at hmul_j
  have hexp_comm : -(j1Factor P dep q m (Rbar_fn y) ^ 2 / 2) + -(P.η₁ ^ 2 / P.η₂ ^ 2) =
      -((P.η₁ ^ 2 / P.η₂ ^ 2) + j1Factor P dep q m (Rbar_fn y) ^ 2 / 2) := by ring
  rw [hmul_j, j3Factor_def, hexp_comm]
  ring

/-- Partial derivative of $P_{qn}$ ($n \ne m$) with respect to $x_{qm}$ (`Section IV.A`,
`eq. 22`). -/
theorem backhaulOutageProb_hasDerivAt_x_ne (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) {m n : Fin P.N} (hnm : n ≠ m)
    (x y : ℝ) (Rbar_fn : ℝ → ℝ) (Ix : ℝ) (hR_pos : 0 < Rbar_fn x)
    (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Ix) x) :
    HasDerivAt
      (fun t : ℝ ↦ backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint t y)) q n (Rbar_fn t))
      (-(P.α / P.d₀) * a2Coeff P dep q n (Rbar_fn x) 1 * Ix) x := by
  have hj1_at : j1Factor P (dep.updateRRH q m (mkPlanePoint x y)) q n (Rbar_fn x) =
      j1Factor P dep q n (Rbar_fn x) := by
    rw [j1Factor_def, j1Factor_def, j2Factor_def, j2Factor_def,
      backhaulPathLoss_def, backhaulPathLoss_def, backhaulDist_def, backhaulDist_def,
      NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh dep q hnm,
      NetworkDeployment.updateRRH_cuLoc]
  have hj1 := j1Factor_hasDerivAt_x_ne P dep q hnm x y Rbar_fn (-(P.α / P.d₀) * Ix) hR_pos hR_deriv
  have hcomp := HasDerivAt.comp
    (h₂ := fun s : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂) s)
    (h := fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint t y)) q n (Rbar_fn t))
    x (by simpa [hj1_at] using marcumQOne_sub_hasDerivAt P (j1Factor_pos P dep q n hR_pos)) hj1
  have hev : (fun t : ℝ ↦ backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint t y)) q n
      (Rbar_fn t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
        (j1Factor P (dep.updateRRH q m (mkPlanePoint t y)) q n (Rbar_fn t)) := by
    filter_upwards [hR_deriv.continuousAt.eventually (lt_mem_nhds hR_pos)] with t ht
    rw [backhaulOutageProb_def, ← j1Factor_eq P _ q n ht.le]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [a2Coeff_def]
  dsimp only
  have hmul_j := congrArg (· * (-(P.α / P.d₀) * Ix)) (j2_mul_j3_deriv P dep q n hR_pos)
  rw [mul_assoc] at hmul_j
  have hexp_comm : -(j1Factor P dep q n (Rbar_fn x) ^ 2 / 2) + -(P.η₁ ^ 2 / P.η₂ ^ 2) =
      -((P.η₁ ^ 2 / P.η₂ ^ 2) + j1Factor P dep q n (Rbar_fn x) ^ 2 / 2) := by ring
  rw [hmul_j, hexp_comm]
  ring

/-- Partial derivative of $P_{qn}$ ($n \ne m$) with respect to $y_{qm}$ (`Section IV.A`,
`eq. 22`). -/
theorem backhaulOutageProb_hasDerivAt_y_ne (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) {m n : Fin P.N} (hnm : n ≠ m)
    (x y : ℝ) (Rbar_fn : ℝ → ℝ) (Iy : ℝ) (hR_pos : 0 < Rbar_fn y)
    (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Iy) y) :
    HasDerivAt
      (fun t : ℝ ↦ backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint x t)) q n (Rbar_fn t))
      (-(P.α / P.d₀) * a2Coeff P dep q n (Rbar_fn y) 1 * Iy) y := by
  have hj1_at : j1Factor P (dep.updateRRH q m (mkPlanePoint x y)) q n (Rbar_fn y) =
      j1Factor P dep q n (Rbar_fn y) := by
    rw [j1Factor_def, j1Factor_def, j2Factor_def, j2Factor_def,
      backhaulPathLoss_def, backhaulPathLoss_def, backhaulDist_def, backhaulDist_def,
      NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh dep q hnm,
      NetworkDeployment.updateRRH_cuLoc]
  have hj1 := j1Factor_hasDerivAt_y_ne P dep q hnm x y Rbar_fn (-(P.α / P.d₀) * Iy) hR_pos hR_deriv
  have hcomp := HasDerivAt.comp
    (h₂ := fun s : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂) s)
    (h := fun t : ℝ ↦ j1Factor P (dep.updateRRH q m (mkPlanePoint x t)) q n (Rbar_fn t))
    y (by simpa [hj1_at] using marcumQOne_sub_hasDerivAt P (j1Factor_pos P dep q n hR_pos)) hj1
  have hev : (fun t : ℝ ↦ backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint x t)) q n
      (Rbar_fn t)) =ᶠ[𝓝 y]
      fun t : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
        (j1Factor P (dep.updateRRH q m (mkPlanePoint x t)) q n (Rbar_fn t)) := by
    filter_upwards [hR_deriv.continuousAt.eventually (lt_mem_nhds hR_pos)] with t ht
    rw [backhaulOutageProb_def, ← j1Factor_eq P _ q n ht.le]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [a2Coeff_def]
  dsimp only
  have hmul_j := congrArg (· * (-(P.α / P.d₀) * Iy)) (j2_mul_j3_deriv P dep q n hR_pos)
  rw [mul_assoc] at hmul_j
  have hexp_comm : -(j1Factor P dep q n (Rbar_fn y) ^ 2 / 2) + -(P.η₁ ^ 2 / P.η₂ ^ 2) =
      -((P.η₁ ^ 2 / P.η₂ ^ 2) + j1Factor P dep q n (Rbar_fn y) ^ 2 / 2) := by ring
  rw [hmul_j, hexp_comm]
  ring

/-! ### Full chain-rule derivatives of `directLagrangian` and stationarity (`Section IV.A`) -/

/-- Exact partial derivative of `directLagrangian` with respect to $x_{qm}$ (`Section IV.A`,
`eqs. 16, 17, 20–22`). -/
theorem directLagrangian_hasDerivAt_x (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (Rbar_fn : ℝ → ℝ) (Ix : ℝ)
    (hR_pos : 0 < Rbar_fn x) (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Ix) x)
    (lam : Fin P.N → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ directLagrangian P (dep.updateRRH q m (mkPlanePoint t y)) q (Rbar_fn t) lam)
      ((P.α / P.d₀) *
        ((1 - a2Coeff P dep q m (Rbar_fn x) (lam m) - a4Coeff P dep q m (Rbar_fn x) lam) * Ix +
          a3Coeff P dep q m (Rbar_fn x) (lam m) * (x - dep.cuLoc q 0))) x := by
  have heq : (fun t : ℝ ↦ directLagrangian P (dep.updateRRH q m (mkPlanePoint t y)) q
      (Rbar_fn t) lam) =
      fun t : ℝ ↦ -Rbar_fn t +
        (lam m * (backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint t y)) q m (Rbar_fn t) -
          P.ε) +
        ∑ n ∈ Finset.univ.erase m,
          lam n * (backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint t y)) q n (Rbar_fn t) -
            P.ε)) := by
    ext t
    rw [directLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  rw [heq]
  have hm := ((backhaulOutageProb_hasDerivAt_x_self P dep q m hloc hne Rbar_fn Ix hR_pos
    hR_deriv).sub_const P.ε).const_mul (lam m)
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ n ∈ Finset.univ.erase m,
        lam n * (backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint t y)) q n (Rbar_fn t) -
          P.ε))
      (∑ n ∈ Finset.univ.erase m,
        lam n * (-(P.α / P.d₀) * a2Coeff P dep q n (Rbar_fn x) 1 * Ix)) x :=
    HasDerivAt.fun_sum fun n hn ↦
      ((backhaulOutageProb_hasDerivAt_x_ne P dep q (Finset.mem_erase.mp hn).1 x y Rbar_fn Ix
        hR_pos hR_deriv).sub_const P.ε).const_mul (lam n)
  refine (hR_deriv.neg.add (hm.add hsum)).congr_deriv ?_
  have hsum_eq :
      ∑ n ∈ Finset.univ.erase m,
        lam n * (-(P.α / P.d₀) * a2Coeff P dep q n (Rbar_fn x) 1 * Ix) =
      -(P.α / P.d₀) * a4Coeff P dep q m (Rbar_fn x) lam * Ix := by
    rw [a4Coeff_eq_sum_a2Coeff, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [a2Coeff_def, a2Coeff_def]
    dsimp only
    ring
  have ha2_scale : lam m * a2Coeff P dep q m (Rbar_fn x) 1 =
      a2Coeff P dep q m (Rbar_fn x) (lam m) := by
    rw [a2Coeff_def, a2Coeff_def]; dsimp only; ring
  have ha3_scale : lam m * a3Coeff P dep q m (Rbar_fn x) 1 =
      a3Coeff P dep q m (Rbar_fn x) (lam m) := by
    rw [a3Coeff_def, a3Coeff_def]; dsimp only; ring
  rw [hsum_eq, ← ha2_scale, ← ha3_scale]
  ring

/-- Exact partial derivative of `directLagrangian` with respect to $y_{qm}$ (`Section IV.A`,
`eqs. 16, 18, 20–22`). -/
theorem directLagrangian_hasDerivAt_y (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (Rbar_fn : ℝ → ℝ) (Iy : ℝ)
    (hR_pos : 0 < Rbar_fn y) (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Iy) y)
    (lam : Fin P.N → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ directLagrangian P (dep.updateRRH q m (mkPlanePoint x t)) q (Rbar_fn t) lam)
      ((P.α / P.d₀) *
        ((1 - a2Coeff P dep q m (Rbar_fn y) (lam m) - a4Coeff P dep q m (Rbar_fn y) lam) * Iy +
          a3Coeff P dep q m (Rbar_fn y) (lam m) * (y - dep.cuLoc q 1))) y := by
  have heq : (fun t : ℝ ↦ directLagrangian P (dep.updateRRH q m (mkPlanePoint x t)) q
      (Rbar_fn t) lam) =
      fun t : ℝ ↦ -Rbar_fn t +
        (lam m * (backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint x t)) q m (Rbar_fn t) -
          P.ε) +
        ∑ n ∈ Finset.univ.erase m,
          lam n * (backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint x t)) q n (Rbar_fn t) -
            P.ε)) := by
    ext t
    rw [directLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  rw [heq]
  have hm := ((backhaulOutageProb_hasDerivAt_y_self P dep q m hloc hne Rbar_fn Iy hR_pos
    hR_deriv).sub_const P.ε).const_mul (lam m)
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ n ∈ Finset.univ.erase m,
        lam n * (backhaulOutageProb P (dep.updateRRH q m (mkPlanePoint x t)) q n (Rbar_fn t) -
          P.ε))
      (∑ n ∈ Finset.univ.erase m,
        lam n * (-(P.α / P.d₀) * a2Coeff P dep q n (Rbar_fn y) 1 * Iy)) y :=
    HasDerivAt.fun_sum fun n hn ↦
      ((backhaulOutageProb_hasDerivAt_y_ne P dep q (Finset.mem_erase.mp hn).1 x y Rbar_fn Iy
        hR_pos hR_deriv).sub_const P.ε).const_mul (lam n)
  refine (hR_deriv.neg.add (hm.add hsum)).congr_deriv ?_
  have hsum_eq :
      ∑ n ∈ Finset.univ.erase m,
        lam n * (-(P.α / P.d₀) * a2Coeff P dep q n (Rbar_fn y) 1 * Iy) =
      -(P.α / P.d₀) * a4Coeff P dep q m (Rbar_fn y) lam * Iy := by
    rw [a4Coeff_eq_sum_a2Coeff, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [a2Coeff_def, a2Coeff_def]
    dsimp only
    ring
  have ha2_scale : lam m * a2Coeff P dep q m (Rbar_fn y) 1 =
      a2Coeff P dep q m (Rbar_fn y) (lam m) := by
    rw [a2Coeff_def, a2Coeff_def]; dsimp only; ring
  have ha3_scale : lam m * a3Coeff P dep q m (Rbar_fn y) 1 =
      a3Coeff P dep q m (Rbar_fn y) (lam m) := by
    rw [a3Coeff_def, a3Coeff_def]; dsimp only; ring
  rw [hsum_eq, ← ha2_scale, ← ha3_scale]
  ring

/-- First-order stationarity of `directLagrangian` with respect to $x_{qm}$ is equivalent to the
fixed-point update equation (`Section IV.A`, `eq. 17`). -/
theorem directLagrangian_deriv_eq_zero_iff_x (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) (m : Fin P.N) {x y : ℝ}
    (hloc : dep.rrhLoc q m = mkPlanePoint x y) (hne : mkPlanePoint x y ≠ dep.cuLoc q)
    (Rbar_fn : ℝ → ℝ) (Ix Ix_num Ix_den : ℝ) (hIx : Ix = x * Ix_den - Ix_num)
    (hR_pos : 0 < Rbar_fn x) (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Ix) x)
    (lam : Fin P.N → ℝ)
    (hden : (1 - a2Coeff P dep q m (Rbar_fn x) (lam m) - a4Coeff P dep q m (Rbar_fn x) lam) *
      Ix_den + a3Coeff P dep q m (Rbar_fn x) (lam m) ≠ 0) :
    deriv (fun t : ℝ ↦
        directLagrangian P (dep.updateRRH q m (mkPlanePoint t y)) q (Rbar_fn t) lam) x = 0 ↔
      x = ((1 - a2Coeff P dep q m (Rbar_fn x) (lam m) - a4Coeff P dep q m (Rbar_fn x) lam) *
          Ix_num + a3Coeff P dep q m (Rbar_fn x) (lam m) * dep.cuLoc q 0) /
        ((1 - a2Coeff P dep q m (Rbar_fn x) (lam m) - a4Coeff P dep q m (Rbar_fn x) lam) *
          Ix_den + a3Coeff P dep q m (Rbar_fn x) (lam m)) := by
  rw [(directLagrangian_hasDerivAt_x P dep q m hloc hne Rbar_fn Ix hR_pos hR_deriv lam).deriv, hIx]
  exact directLagrangian_stationary_x_iff P _ _ _ Ix_num Ix_den x (dep.cuLoc q 0) hden

/-- First-order stationarity of `directLagrangian` with respect to $y_{qm}$ is equivalent to the
fixed-point update equation (`Section IV.A`, `eq. 18`). -/
theorem directLagrangian_deriv_eq_zero_iff_y (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) (m : Fin P.N) {x y : ℝ}
    (hloc : dep.rrhLoc q m = mkPlanePoint x y) (hne : mkPlanePoint x y ≠ dep.cuLoc q)
    (Rbar_fn : ℝ → ℝ) (Iy Iy_num Iy_den : ℝ) (hIy : Iy = y * Iy_den - Iy_num)
    (hR_pos : 0 < Rbar_fn y) (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Iy) y)
    (lam : Fin P.N → ℝ)
    (hden : (1 - a2Coeff P dep q m (Rbar_fn y) (lam m) - a4Coeff P dep q m (Rbar_fn y) lam) *
      Iy_den + a3Coeff P dep q m (Rbar_fn y) (lam m) ≠ 0) :
    deriv (fun t : ℝ ↦
        directLagrangian P (dep.updateRRH q m (mkPlanePoint x t)) q (Rbar_fn t) lam) y = 0 ↔
      y = ((1 - a2Coeff P dep q m (Rbar_fn y) (lam m) - a4Coeff P dep q m (Rbar_fn y) lam) *
          Iy_num + a3Coeff P dep q m (Rbar_fn y) (lam m) * dep.cuLoc q 1) /
        ((1 - a2Coeff P dep q m (Rbar_fn y) (lam m) - a4Coeff P dep q m (Rbar_fn y) lam) *
          Iy_den + a3Coeff P dep q m (Rbar_fn y) (lam m)) := by
  rw [(directLagrangian_hasDerivAt_y P dep q m hloc hne Rbar_fn Iy hR_pos hR_deriv lam).deriv, hIy]
  exact directLagrangian_stationary_y_iff P _ _ _ Iy_num Iy_den y (dep.cuLoc q 1) hden

/-! ### Integral-wired direct Lagrangian stationarity on `cellAvgAccessRate` -/

/-- End-to-end first-order stationarity equivalence for `directLagrangian` evaluated on
`cellAvgAccessRate` with respect to $x_{qm}$ under Lebesgue measure (`Section IV.A`, `eq. 17`). -/
theorem directLagrangian_cellAvgAccessRate_stationary_x_iff (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (lam : Fin P.N → ℝ)
    (hT_int : Integrable (traffic q) (volume.restrict (cellDomain q)))
    (hR_pos : 0 < cellAvgAccessRate P dep volume cellDomain traffic q)
    (hden_int : Integrable
      (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (volume.restrict (cellDomain q)))
    (hnum_int : Integrable
      (fun u_k ↦ u_k 0 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (volume.restrict (cellDomain q)))
    (hden :
      (1 - a2Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) -
        a4Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) lam) *
        (∫ u_k in cellDomain q,
          a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
        a3Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) ≠ 0) :
    deriv (fun t : ℝ ↦
        directLagrangian P (dep.updateRRH q m (mkPlanePoint t y)) q
          (cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
            volume cellDomain traffic q) lam) x = 0 ↔
      x = ((1 - a2Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) -
            a4Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) lam) *
          (∫ u_k in cellDomain q,
            u_k 0 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
          a3Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) *
            dep.cuLoc q 0) /
        ((1 - a2Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) -
            a4Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) lam) *
          (∫ u_k in cellDomain q,
            a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
          a3Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m)) := by
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hR_deriv :=
    cellAvgAccessRate_hasDerivAt_x_volume P dep cellDomain traffic htraffic q m hloc hT_int
  have hIx :
      (∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * (x - u_k 0) * traffic q u_k ∂volume) =
      x * (∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) -
      (∫ u_k in cellDomain q,
        u_k 0 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) := by
    have hfn :
        (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * (x - u_k 0) * traffic q u_k) =
        fun u_k ↦ x * (a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k) -
          u_k 0 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k := by
      ext u_k
      ring
    rw [hfn, integral_sub (hden_int.const_mul x) hnum_int, integral_const_mul]
  simpa only [hdep_eq] using
    directLagrangian_deriv_eq_zero_iff_x P dep q m hloc hne
      (fun t ↦ cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
        volume cellDomain traffic q)
      _ _ _ hIx (by simpa only [hdep_eq] using hR_pos) hR_deriv lam
      (by simpa only [hdep_eq] using hden)

/-- End-to-end first-order stationarity equivalence for `directLagrangian` evaluated on
`cellAvgAccessRate` with respect to $y_{qm}$ under Lebesgue measure (`Section IV.A`, `eq. 18`). -/
theorem directLagrangian_cellAvgAccessRate_stationary_y_iff (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (lam : Fin P.N → ℝ)
    (hT_int : Integrable (traffic q) (volume.restrict (cellDomain q)))
    (hR_pos : 0 < cellAvgAccessRate P dep volume cellDomain traffic q)
    (hden_int : Integrable
      (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (volume.restrict (cellDomain q)))
    (hnum_int : Integrable
      (fun u_k ↦ u_k 1 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (volume.restrict (cellDomain q)))
    (hden :
      (1 - a2Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) -
        a4Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) lam) *
        (∫ u_k in cellDomain q,
          a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
        a3Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) ≠ 0) :
    deriv (fun t : ℝ ↦
        directLagrangian P (dep.updateRRH q m (mkPlanePoint x t)) q
          (cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
            volume cellDomain traffic q) lam) y = 0 ↔
      y = ((1 - a2Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) -
            a4Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) lam) *
          (∫ u_k in cellDomain q,
            u_k 1 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
          a3Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) *
            dep.cuLoc q 1) /
        ((1 - a2Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m) -
            a4Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) lam) *
          (∫ u_k in cellDomain q,
            a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
          a3Coeff P dep q m (cellAvgAccessRate P dep volume cellDomain traffic q) (lam m)) := by
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hR_deriv :=
    cellAvgAccessRate_hasDerivAt_y_volume P dep cellDomain traffic htraffic q m hloc hT_int
  have hIy :
      (∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * (y - u_k 1) * traffic q u_k ∂volume) =
      y * (∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) -
      (∫ u_k in cellDomain q,
        u_k 1 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) := by
    have hfn :
        (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * (y - u_k 1) * traffic q u_k) =
        fun u_k ↦ y * (a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k) -
          u_k 1 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k := by
      ext u_k
      ring
    rw [hfn, integral_sub (hden_int.const_mul y) hnum_int, integral_const_mul]
  simpa only [hdep_eq] using
    directLagrangian_deriv_eq_zero_iff_y P dep q m hloc hne
      (fun t ↦ cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
        volume cellDomain traffic q)
      _ _ _ hIy (by simpa only [hdep_eq] using hR_pos) hR_deriv lam
      (by simpa only [hdep_eq] using hden)

end Papers.arxiv_2102_02970
