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

public import Papers.arxiv_2102_02970.LagrangianDerivatives

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Distance-Based Backhaul Calibration, Stationarity, and Non-Vacuity

Formalizes the existence and uniqueness of the calibrated maximum backhaul distance
$\bar{d}_{\mathrm{out}}$ (`Section IV.B`, lines 511–512; `Section V`, line 648), the full
chain-rule partial derivatives and Lebesgue-integral stationarity equivalences for the
distance-constrained Lagrangian `distLagrangian` (`Section IV.B`, eqs. 25–27), the concrete
counterexample showing that the printed copy-paste substitution in $A_4$ (`eq. 22`) differs from
the chain-rule coefficient, automatic $\mathbb{R}^2$ integrability of the $A_1$-weighted traffic
integrands, and joint non-vacuity witnesses for Ammar et al. (`arXiv:2102.02970v2`).

## Main declarations

* `outageProbAtDist`, `outageProbAtDist_def`, `backhaulOutageProb_eq_outageProbAtDist`,
  `continuousOn_outageProbAtDist`, `strictMonoOn_outageProbAtDist`,
  `tendsto_outageProbAtDist_atTop`, `existsUnique_outageDist`,
  `backhaulOutageProb_gt_of_colocated_ge`, `exists_rate_existsUnique_outageDist`: continuity,
  strict monotonicity, asymptotic limit, existence and uniqueness of the calibrated outage distance
  $\bar{d}_{\mathrm{out}}$, and colocated infeasibility.
* `distLagrangian_hasDerivAt_x`, `distLagrangian_hasDerivAt_y`,
  `distLagrangian_deriv_eq_zero_iff_x`, `distLagrangian_deriv_eq_zero_iff_y`,
  `distLagrangian_cellAvgAccessRate_stationary_x_iff`,
  `distLagrangian_cellAvgAccessRate_stationary_y_iff`: chain-rule derivatives and integral-wired
  stationarity equivalences for `distLagrangian` (`eqs. 25–27`).
* `a4CoeffPrinted_ne_a4Coeff`: concrete counterexample separating the printed $A_4$ formula
  (`eq. 22`) from the chain-rule coefficient `a4Coeff`.
* `integrableOn_a1Weight_mul_traffic`, `integrableOn_coord_mul_a1Weight_mul_traffic`: automatic
  integrability of $A_1 f_q$ and $u_k^{(i)} A_1 f_q$ on bounded measurable cells in $\mathbb{R}^2$.
* `sampleCell_directLagrangian_stationary_nonvacuity`,
  `sampleCell_distLagrangian_stationary_nonvacuity`, `sampleNetwork_existsUnique_outageDist`:
  concrete non-degenerate witnesses discharging all stationarity and calibration hypotheses.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2102_02970

/-! ### Calibrated backhaul outage distance $\bar{d}_{\mathrm{out}}$ (`Section IV.B`) -/

/-- Backhaul outage probability as a function of link distance $d \ge 0$ for fixed cell average
access rate $\bar{R}_q$ (`Section IV.B`, `eqs. 13–14, 25b`). -/
def outageProbAtDist (P : NetworkParams) (R_bar d : ℝ) : ℝ :=
  1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
    (Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d)) *
      (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) / P.η₂)

theorem outageProbAtDist_def (P : NetworkParams) (R_bar d : ℝ) :
    outageProbAtDist P R_bar d =
      1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
        (Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d)) *
          (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) / P.η₂) := by
  unfold outageProbAtDist
  rfl

/-- `backhaulOutageProb` depends on the RRH and CU locations solely through `backhaulDist`. -/
theorem backhaulOutageProb_eq_outageProbAtDist (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) :
    backhaulOutageProb P dep q n R_bar = outageProbAtDist P R_bar (backhaulDist dep q n) := by
  rw [backhaulOutageProb_def, outageProbAtDist_def, backhaulThreshold_def, backhaulPathLoss_def]

private lemma exp_rate_sub_one_pos (P : NetworkParams) {R_bar : ℝ} (hR : 0 < R_bar) :
    0 < Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1 := by
  have hK : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity [P.hω, P.hωc, hR]))

private lemma marcumArg_pos (P : NetworkParams) {R_bar d : ℝ} (hR : 0 < R_bar) (hd : 0 ≤ d) :
    0 < Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d)) *
      (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) / P.η₂ := by
  have hc := exp_rate_sub_one_pos P hR
  have hden : 0 < P.backhaulSNR * pathLoss P.d₀ P.α d :=
    mul_pos P.backhaulSNR_pos (pathLoss_pos (α := P.α) P.hd₀ hd)
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) P.hη₂

/-- Continuity of `outageProbAtDist P R_bar` on `[0, ∞)` when $\bar{R}_q > 0$. -/
theorem continuousOn_outageProbAtDist (P : NetworkParams) {R_bar : ℝ} (hR : 0 < R_bar) :
    ContinuousOn (outageProbAtDist P R_bar) (Ici 0) := by
  have hpl_cont : ContinuousOn (pathLoss P.d₀ P.α) (Ici 0) := by
    rw [show pathLoss P.d₀ P.α = fun d : ℝ ↦ (1 + d / P.d₀) ^ (-P.α) from
      funext (pathLoss_def P.d₀ P.α)]
    refine ContinuousOn.rpow_const
      (continuousOn_const.add (continuousOn_id.div_const P.d₀)) fun d hd ↦ Or.inl ?_
    linarith [div_nonneg hd P.hd₀.le]
  let b : ℝ → ℝ := fun d ↦
    Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d)) *
      (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) / P.η₂
  have hb_cont : ContinuousOn b (Ici 0) := by
    have hinv_cont : ContinuousOn
        (fun d : ℝ ↦ 1 / (P.backhaulSNR * pathLoss P.d₀ P.α d)) (Ici 0) :=
      continuousOn_const.div (continuousOn_const.mul hpl_cont) fun d hd ↦
        (mul_pos P.backhaulSNR_pos (pathLoss_pos (α := P.α) P.hd₀ hd)).ne'
    exact ((continuousOn_const.mul (hinv_cont.mul continuousOn_const)).sqrt).div_const P.η₂
  have hQ_cont : ContinuousOn (Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)) (Ioi 0) :=
    fun _ hs ↦ (Real.hasDerivAt_marcumQOne _ hs).continuousAt.continuousWithinAt
  have heq : outageProbAtDist P R_bar =
      fun d : ℝ ↦ 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂) (b d) :=
    funext (outageProbAtDist_def P R_bar)
  rw [heq]
  exact continuousOn_const.sub (hQ_cont.comp hb_cont fun _ hd ↦ marcumArg_pos P hR hd)

/-- Strict monotonicity of `outageProbAtDist P R_bar` in distance $d \ge 0$ when $\bar{R}_q > 0$. -/
theorem strictMonoOn_outageProbAtDist (P : NetworkParams) {R_bar : ℝ} (hR : 0 < R_bar) :
    StrictMonoOn (outageProbAtDist P R_bar) (Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  rw [outageProbAtDist_def, outageProbAtDist_def]
  have hc := exp_rate_sub_one_pos P hR
  have h1 : 0 < P.backhaulSNR * pathLoss P.d₀ P.α d₁ :=
    mul_pos P.backhaulSNR_pos (pathLoss_pos P.hd₀ hd₁)
  have h2 : 0 < P.backhaulSNR * pathLoss P.d₀ P.α d₂ :=
    mul_pos P.backhaulSNR_pos (pathLoss_pos P.hd₀ hd₂)
  have hinv : 1 / (P.backhaulSNR * pathLoss P.d₀ P.α d₁) <
      1 / (P.backhaulSNR * pathLoss P.d₀ P.α d₂) :=
    (one_div_lt_one_div h1 h2).mpr
      (mul_lt_mul_of_pos_left (pathLoss_strictAntiOn P.hd₀ P.hα hd₁ hd₂ hlt) P.backhaulSNR_pos)
  have harg : 2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d₁)) *
      (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1)) <
      2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d₂)) *
      (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1)) := by
    linarith [mul_lt_mul_of_pos_right hinv hc]
  have hb_lt := div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity) harg) P.hη₂
  have hQ_lt := Real.strictAntiOn_marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
    (marcumArg_pos P hR hd₁).le (marcumArg_pos P hR hd₂).le hb_lt
  linarith

/-- As backhaul distance $d \to \infty$, the outage probability tends to $1$ for $\bar{R}_q > 0$. -/
theorem tendsto_outageProbAtDist_atTop (P : NetworkParams) {R_bar : ℝ} (hR : 0 < R_bar) :
    Tendsto (outageProbAtDist P R_bar) atTop (𝓝 1) := by
  have hc := exp_rate_sub_one_pos P hR
  let k : ℝ := 2 * (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) / P.backhaulSNR
  have hk : 0 < k := by dsimp [k]; positivity [P.backhaulSNR_pos]
  have hrpow : Tendsto (fun d : ℝ ↦ (1 + d / P.d₀) ^ P.α) atTop atTop :=
    (tendsto_rpow_atTop P.hα).comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const P.hd₀))
  have hb_aux : Tendsto (fun d : ℝ ↦ Real.sqrt (k * (1 + d / P.d₀) ^ P.α) / P.η₂) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (hrpow.const_mul_atTop hk)).atTop_div_const P.hη₂
  have hb_tend : Tendsto (fun d : ℝ ↦
      Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d)) *
        (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) / P.η₂) atTop atTop := by
    refine hb_aux.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    rw [pathLoss_def]
    have hbase : 0 ≤ 1 + d / P.d₀ := by linarith [div_nonneg hd P.hd₀.le]
    congr 2
    rw [Real.rpow_neg hbase P.α]
    dsimp [k]
    field_simp [P.backhaulSNR_pos.ne']
  have hQ_tend : Tendsto (fun d : ℝ ↦
      1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
        (Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d)) *
          (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) / P.η₂)) atTop (𝓝 1) := by
    simpa using ((tendsto_marcumQOne_atTop (Real.sqrt 2 * P.η₁ / P.η₂)).comp hb_tend).const_sub 1
  exact hQ_tend.congr fun d ↦ (outageProbAtDist_def P R_bar d).symm

/-- Existence and uniqueness of the calibrated maximum backhaul distance
$\bar{d}_{\mathrm{out}} > 0$ achieving outage probability $\epsilon$ when the colocated outage
probability at $d = 0$ is strictly below $\epsilon$ (`Section IV.B`, lines 511–512; `Section V`,
line 648). -/
theorem existsUnique_outageDist (P : NetworkParams) {R_bar : ℝ} (hR : 0 < R_bar)
    (h0 : outageProbAtDist P R_bar 0 < P.ε) :
    ∃! d_out : ℝ, 0 < d_out ∧ outageProbAtDist P R_bar d_out = P.ε := by
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp
    ((tendsto_outageProbAtDist_atTop P hR) (Ioi_mem_nhds P.hε_lt))
  let D : ℝ := max D₀ 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  have hD_gt : P.ε < outageProbAtDist P R_bar D := hD₀ D (le_max_left D₀ 1)
  obtain ⟨d_out, hd_mem, hd_eq⟩ := intermediate_value_Icc hD_pos.le
    ((continuousOn_outageProbAtDist P hR).mono Icc_subset_Ici_self) ⟨h0.le, hD_gt.le⟩
  have hd_pos : 0 < d_out := by
    rcases eq_or_lt_of_le hd_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨d_out, ⟨hd_pos, hd_eq⟩, fun d' ⟨hd'_pos, hd'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_outageProbAtDist P hR).injOn hd'_pos.le hd_pos.le (hd'_eq.trans hd_eq.symm)

/-- When the colocated outage probability at $d = 0$ already satisfies $\epsilon \le P(0)$, every
RRH at strictly positive distance from its CU violates $P_{qn} \le \epsilon$. -/
theorem backhaulOutageProb_gt_of_colocated_ge (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ}
    (hR : 0 < R_bar) (h0 : P.ε ≤ outageProbAtDist P R_bar 0)
    (hpos : 0 < backhaulDist dep q n) :
    P.ε < backhaulOutageProb P dep q n R_bar := by
  rw [backhaulOutageProb_eq_outageProbAtDist]
  exact lt_of_le_of_lt h0 (strictMonoOn_outageProbAtDist P hR le_rfl hpos.le hpos)

/-! ### Chain-rule derivatives and integral-wired stationarity for `distLagrangian` -/

/-- Exact partial derivative of `distLagrangian` with respect to $x_{qm}$ (`Section IV.B`,
`eqs. 25–26`). -/
theorem distLagrangian_hasDerivAt_x (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (Rbar_fn : ℝ → ℝ) (Ix : ℝ)
    (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Ix) x)
    (d_out : ℝ) (lam : Fin P.N → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        distLagrangian P (dep.updateRRH q m (mkPlanePoint t y)) q (Rbar_fn t) d_out lam)
      ((P.α / P.d₀) * Ix +
        (lam m / (d_out * backhaulDist dep q m)) * (x - dep.cuLoc q 0)) x := by
  let c0 : ℝ := ∑ n ∈ Finset.univ.erase m, lam n * (backhaulDist dep q n / d_out - 1)
  have heq : (fun t : ℝ ↦
      distLagrangian P (dep.updateRRH q m (mkPlanePoint t y)) q (Rbar_fn t) d_out lam) =
      fun t : ℝ ↦ -Rbar_fn t +
        (lam m * (backhaulDist (dep.updateRRH q m (mkPlanePoint t y)) q m / d_out - 1) + c0) := by
    ext t
    rw [distLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    congr 2
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [backhaulDist_def, backhaulDist_def,
      NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh dep q (Finset.mem_erase.mp hn).1,
      NetworkDeployment.updateRRH_cuLoc]
  rw [heq]
  have hm := (((backhaulDist_hasDerivAt_x dep q m hloc hne).div_const d_out).sub_const 1).const_mul
    (lam m)
  refine (hR_deriv.neg.add (hm.add_const c0)).congr_deriv ?_
  ring

/-- Exact partial derivative of `distLagrangian` with respect to $y_{qm}$ (`Section IV.B`,
`eqs. 25, 27`). -/
theorem distLagrangian_hasDerivAt_y (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (Rbar_fn : ℝ → ℝ) (Iy : ℝ)
    (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Iy) y)
    (d_out : ℝ) (lam : Fin P.N → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        distLagrangian P (dep.updateRRH q m (mkPlanePoint x t)) q (Rbar_fn t) d_out lam)
      ((P.α / P.d₀) * Iy +
        (lam m / (d_out * backhaulDist dep q m)) * (y - dep.cuLoc q 1)) y := by
  let c0 : ℝ := ∑ n ∈ Finset.univ.erase m, lam n * (backhaulDist dep q n / d_out - 1)
  have heq : (fun t : ℝ ↦
      distLagrangian P (dep.updateRRH q m (mkPlanePoint x t)) q (Rbar_fn t) d_out lam) =
      fun t : ℝ ↦ -Rbar_fn t +
        (lam m * (backhaulDist (dep.updateRRH q m (mkPlanePoint x t)) q m / d_out - 1) + c0) := by
    ext t
    rw [distLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    congr 2
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [backhaulDist_def, backhaulDist_def,
      NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh dep q (Finset.mem_erase.mp hn).1,
      NetworkDeployment.updateRRH_cuLoc]
  rw [heq]
  have hm := (((backhaulDist_hasDerivAt_y dep q m hloc hne).div_const d_out).sub_const 1).const_mul
    (lam m)
  refine (hR_deriv.neg.add (hm.add_const c0)).congr_deriv ?_
  ring

/-- First-order stationarity of `distLagrangian` with respect to $x_{qm}$ is equivalent to the
distance-based fixed-point update (`Section IV.B`, `eq. 26`). -/
theorem distLagrangian_deriv_eq_zero_iff_x (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) (m : Fin P.N) {x y : ℝ}
    (hloc : dep.rrhLoc q m = mkPlanePoint x y) (hne : mkPlanePoint x y ≠ dep.cuLoc q)
    (Rbar_fn : ℝ → ℝ) (Ix Ix_num Ix_den : ℝ) (hIx : Ix = x * Ix_den - Ix_num)
    (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Ix) x)
    (d_out : ℝ) (lam : Fin P.N → ℝ)
    (hden : (P.α / P.d₀) * Ix_den + lam m / (d_out * backhaulDist dep q m) ≠ 0) :
    deriv (fun t : ℝ ↦
        distLagrangian P (dep.updateRRH q m (mkPlanePoint t y)) q (Rbar_fn t) d_out lam) x = 0 ↔
      x = ((P.α / P.d₀) * Ix_num +
          (lam m / (d_out * backhaulDist dep q m)) * dep.cuLoc q 0) /
        ((P.α / P.d₀) * Ix_den + lam m / (d_out * backhaulDist dep q m)) := by
  rw [(distLagrangian_hasDerivAt_x P dep q m hloc hne Rbar_fn Ix hR_deriv d_out lam).deriv, hIx]
  exact distLagrangian_stationary_x_iff P Ix_num Ix_den x (dep.cuLoc q 0) (lam m) d_out
    (backhaulDist dep q m) hden

/-- First-order stationarity of `distLagrangian` with respect to $y_{qm}$ is equivalent to the
distance-based fixed-point update (`Section IV.B`, `eq. 27`). -/
theorem distLagrangian_deriv_eq_zero_iff_y (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (q : Fin P.Q) (m : Fin P.N) {x y : ℝ}
    (hloc : dep.rrhLoc q m = mkPlanePoint x y) (hne : mkPlanePoint x y ≠ dep.cuLoc q)
    (Rbar_fn : ℝ → ℝ) (Iy Iy_num Iy_den : ℝ) (hIy : Iy = y * Iy_den - Iy_num)
    (hR_deriv : HasDerivAt Rbar_fn (-(P.α / P.d₀) * Iy) y)
    (d_out : ℝ) (lam : Fin P.N → ℝ)
    (hden : (P.α / P.d₀) * Iy_den + lam m / (d_out * backhaulDist dep q m) ≠ 0) :
    deriv (fun t : ℝ ↦
        distLagrangian P (dep.updateRRH q m (mkPlanePoint x t)) q (Rbar_fn t) d_out lam) y = 0 ↔
      y = ((P.α / P.d₀) * Iy_num +
          (lam m / (d_out * backhaulDist dep q m)) * dep.cuLoc q 1) /
        ((P.α / P.d₀) * Iy_den + lam m / (d_out * backhaulDist dep q m)) := by
  rw [(distLagrangian_hasDerivAt_y P dep q m hloc hne Rbar_fn Iy hR_deriv d_out lam).deriv, hIy]
  exact distLagrangian_stationary_y_iff P Iy_num Iy_den y (dep.cuLoc q 1) (lam m) d_out
    (backhaulDist dep q m) hden

/-- End-to-end first-order stationarity equivalence for `distLagrangian` evaluated on
`cellAvgAccessRate` with respect to $x_{qm}$ under Lebesgue measure (`Section IV.B`, `eq. 26`). -/
theorem distLagrangian_cellAvgAccessRate_stationary_x_iff (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (d_out : ℝ) (lam : Fin P.N → ℝ)
    (hT_int : Integrable (traffic q) (volume.restrict (cellDomain q)))
    (hden_int : Integrable
      (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (volume.restrict (cellDomain q)))
    (hnum_int : Integrable
      (fun u_k ↦ u_k 0 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (volume.restrict (cellDomain q)))
    (hden :
      (P.α / P.d₀) * (∫ u_k in cellDomain q,
          a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
        lam m / (d_out * backhaulDist dep q m) ≠ 0) :
    deriv (fun t : ℝ ↦
        distLagrangian P (dep.updateRRH q m (mkPlanePoint t y)) q
          (cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
            volume cellDomain traffic q) d_out lam) x = 0 ↔
      x = ((P.α / P.d₀) * (∫ u_k in cellDomain q,
            u_k 0 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
          (lam m / (d_out * backhaulDist dep q m)) * dep.cuLoc q 0) /
        ((P.α / P.d₀) * (∫ u_k in cellDomain q,
            a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
          lam m / (d_out * backhaulDist dep q m)) := by
  have hIx :
      (∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * (x - u_k 0) * traffic q u_k ∂volume) =
      x * (∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) -
      (∫ u_k in cellDomain q,
        u_k 0 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) := by
    rw [show (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * (x - u_k 0) *
          traffic q u_k) = fun u_k ↦ x * (a1Weight P dep volume cellDomain traffic q m u_k *
          traffic q u_k) - u_k 0 * a1Weight P dep volume cellDomain traffic q m u_k *
          traffic q u_k from funext fun _ ↦ by ring,
      integral_sub (hden_int.const_mul x) hnum_int, integral_const_mul]
  exact distLagrangian_deriv_eq_zero_iff_x P dep q m hloc hne
    (fun t ↦ cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
      volume cellDomain traffic q) _ _ _ hIx
    (cellAvgAccessRate_hasDerivAt_x_volume P dep cellDomain traffic htraffic q m hloc hT_int)
    d_out lam hden

/-- End-to-end first-order stationarity equivalence for `distLagrangian` evaluated on
`cellAvgAccessRate` with respect to $y_{qm}$ under Lebesgue measure (`Section IV.B`, `eq. 27`). -/
theorem distLagrangian_cellAvgAccessRate_stationary_y_iff (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    (hne : mkPlanePoint x y ≠ dep.cuLoc q) (d_out : ℝ) (lam : Fin P.N → ℝ)
    (hT_int : Integrable (traffic q) (volume.restrict (cellDomain q)))
    (hden_int : Integrable
      (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (volume.restrict (cellDomain q)))
    (hnum_int : Integrable
      (fun u_k ↦ u_k 1 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (volume.restrict (cellDomain q)))
    (hden :
      (P.α / P.d₀) * (∫ u_k in cellDomain q,
          a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
        lam m / (d_out * backhaulDist dep q m) ≠ 0) :
    deriv (fun t : ℝ ↦
        distLagrangian P (dep.updateRRH q m (mkPlanePoint x t)) q
          (cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
            volume cellDomain traffic q) d_out lam) y = 0 ↔
      y = ((P.α / P.d₀) * (∫ u_k in cellDomain q,
            u_k 1 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
          (lam m / (d_out * backhaulDist dep q m)) * dep.cuLoc q 1) /
        ((P.α / P.d₀) * (∫ u_k in cellDomain q,
            a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) +
          lam m / (d_out * backhaulDist dep q m)) := by
  have hIy :
      (∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * (y - u_k 1) * traffic q u_k ∂volume) =
      y * (∫ u_k in cellDomain q,
        a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) -
      (∫ u_k in cellDomain q,
        u_k 1 * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k ∂volume) := by
    rw [show (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * (y - u_k 1) *
          traffic q u_k) = fun u_k ↦ y * (a1Weight P dep volume cellDomain traffic q m u_k *
          traffic q u_k) - u_k 1 * a1Weight P dep volume cellDomain traffic q m u_k *
          traffic q u_k from funext fun _ ↦ by ring,
      integral_sub (hden_int.const_mul y) hnum_int, integral_const_mul]
  exact distLagrangian_deriv_eq_zero_iff_y P dep q m hloc hne
    (fun t ↦ cellAvgAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
      volume cellDomain traffic q) _ _ _ hIy
    (cellAvgAccessRate_hasDerivAt_y_volume P dep cellDomain traffic htraffic q m hloc hT_int)
    d_out lam hden

/-! ### Case-1 counterexample for the copy-paste typo in printed $A_4$ (`eq. 22`) -/

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx
  have h2 : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos x)) h1).mpr h2

/-- Counterexample showing that the printed copy-paste formula `a4CoeffPrinted` (`main.tex`,
lines 412–416, `eq. 22`) disagrees with the exact chain-rule coefficient `a4Coeff`. -/
theorem a4CoeffPrinted_ne_a4Coeff :
    let q0 : Fin sampleNetworkParams.Q := ⟨0, sampleNetworkParams.hQ⟩
    let m0 : Fin sampleNetworkParams.N := ⟨0, sampleNetworkParams.hN⟩
    a4CoeffPrinted sampleNetworkParams sampleNetworkDeployment q0 m0 4 (fun _ ↦ 1) ≠
      a4Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 4 (fun _ ↦ 1) := by
  intro q0 m0
  rw [a4CoeffPrinted_def, a4Coeff_def]
  dsimp only
  let c : ℝ := (sampleNetworkParams.K : ℝ) * (sampleNetworkParams.ω / sampleNetworkParams.ωc)
  have hc_val : c = 1 / 2 := by
    change ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 / 2
    norm_num
  have hK_val : sampleNetworkParams.η₁ ^ 2 / sampleNetworkParams.η₂ ^ 2 = 4 := by
    change (2 : ℝ) ^ 2 / (1 : ℝ) ^ 2 = 4
    norm_num
  let j1m : ℝ := j1Factor sampleNetworkParams sampleNetworkDeployment q0 m0 4
  let u1 : ℝ := Real.exp (c * 4)
  let misp : ℝ := Real.exp (-((sampleNetworkParams.η₁ ^ 2 / sampleNetworkParams.η₂ ^ 2) +
    j1m ^ 2 / 2))
  let u2 : ℝ := Real.exp (c * misp)
  have hu1_eq : u1 = Real.exp 2 := by dsimp [u1]; rw [hc_val]; norm_num
  have hu1_ge4 : 4 ≤ u1 := by
    rw [hu1_eq]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    exact h2
  have hu1_lt12 : u1 < 12 := by
    rw [hu1_eq]
    have h1 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have := exp_le_inv_one_sub (by norm_num : (1 / 3 : ℝ) < 1)
      linarith [show (1 - (1 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num]
    have hpow : (Real.exp (1 / 3 : ℝ)) ^ 6 ≤ (3 / 2 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 6
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (1 / 3 : ℝ) = 2 by norm_num] at hpow
    linarith [show (3 / 2 : ℝ) ^ 6 < 12 by norm_num]
  have hmisp_le : misp ≤ Real.exp (-4) := by
    dsimp [misp]; rw [hK_val]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg j1m])
  have hexp4_ge : (6561 : ℝ) / 256 ≤ Real.exp 4 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hpow : (3 / 2 : ℝ) ^ 8 ≤ (Real.exp (1 / 2 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) h1 8
    rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 / 2 : ℝ) = 4 by norm_num] at hpow
    linarith [show (3 / 2 : ℝ) ^ 8 = 6561 / 256 by norm_num]
  have harg2_pos : 0 < c * misp := by rw [hc_val]; positivity [Real.exp_pos]
  have harg2_lt : c * misp < 1 / 51 := by
    have hexp_neg4 : Real.exp (-4) ≤ 256 / 6561 := by
      rw [Real.exp_neg]
      have h := (inv_le_inv₀ (Real.exp_pos 4) (by norm_num : (0 : ℝ) < 6561 / 256)).mpr hexp4_ge
      linarith [show ((6561 : ℝ) / 256)⁻¹ = 256 / 6561 by norm_num]
    rw [hc_val]; linarith
  have hu2_gt1 : 1 < u2 := Real.one_lt_exp_iff.mpr harg2_pos
  have hu2_lt : u2 < 51 / 50 := by
    have h1 : u2 ≤ (1 - c * misp)⁻¹ := exp_le_inv_one_sub (by linarith)
    have h2 : (1 - c * misp)⁻¹ < (1 - (1 / 51 : ℝ))⁻¹ :=
      (inv_lt_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith [show (1 - (1 / 51 : ℝ))⁻¹ = 51 / 50 by norm_num]
  have hratio : u1 / Real.sqrt (u1 - 1) < u2 / Real.sqrt (u2 - 1) := by
    have hsq1 : u1 ^ 2 / (u1 - 1) < 48 := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    have hsq2 : 50 < u2 ^ 2 / (u2 - 1) := (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
    have h1_pos : 0 < u1 / Real.sqrt (u1 - 1) :=
      div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    have h2_pos : 0 < u2 / Real.sqrt (u2 - 1) :=
      div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    have hsq_lt : (u1 / Real.sqrt (u1 - 1)) ^ 2 < (u2 / Real.sqrt (u2 - 1)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; linarith
    nlinarith
  let S : ℝ := ∑ n ∈ Finset.univ.erase m0,
    (1 : ℝ) * j1Factor sampleNetworkParams sampleNetworkDeployment q0 n 4 *
      Real.exp (-((sampleNetworkParams.η₁ ^ 2 / sampleNetworkParams.η₂ ^ 2) +
        (j1Factor sampleNetworkParams sampleNetworkDeployment q0 n 4) ^ 2 / 2)) *
      Real.besselI 0 ((Real.sqrt 2 * sampleNetworkParams.η₁ / sampleNetworkParams.η₂) *
        j1Factor sampleNetworkParams sampleNetworkDeployment q0 n 4) *
      (1 + backhaulDist sampleNetworkDeployment q0 n / sampleNetworkParams.d₀) ^
        (sampleNetworkParams.α / 2)
  have hterm_pos : ∀ n : Fin sampleNetworkParams.N,
      0 < (1 : ℝ) * j1Factor sampleNetworkParams sampleNetworkDeployment q0 n 4 *
        Real.exp (-((sampleNetworkParams.η₁ ^ 2 / sampleNetworkParams.η₂ ^ 2) +
          (j1Factor sampleNetworkParams sampleNetworkDeployment q0 n 4) ^ 2 / 2)) *
        Real.besselI 0 ((Real.sqrt 2 * sampleNetworkParams.η₁ / sampleNetworkParams.η₂) *
          j1Factor sampleNetworkParams sampleNetworkDeployment q0 n 4) *
        (1 + backhaulDist sampleNetworkDeployment q0 n / sampleNetworkParams.d₀) ^
          (sampleNetworkParams.α / 2) := fun n ↦ by
    have hj1 : 0 < j1Factor sampleNetworkParams sampleNetworkDeployment q0 n 4 := by
      rw [j1Factor_def, j2Factor_def, j3Factor_def]
      have hden := mul_pos sampleNetworkParams.backhaulSNR_pos
        (backhaulPathLoss_pos sampleNetworkParams sampleNetworkDeployment q0 n)
      have he := exp_rate_sub_one_pos sampleNetworkParams (by norm_num : (0 : ℝ) < 4)
      exact mul_pos (mul_pos (by positivity [sampleNetworkParams.hη₂])
        (Real.sqrt_pos.mpr (by positivity))) (Real.sqrt_pos.mpr he)
    have hbase : 0 < 1 + backhaulDist sampleNetworkDeployment q0 n / sampleNetworkParams.d₀ := by
      linarith [div_nonneg (backhaulDist_nonneg sampleNetworkDeployment q0 n)
        sampleNetworkParams.hd₀.le]
    have hrp : 0 < (1 + backhaulDist sampleNetworkDeployment q0 n / sampleNetworkParams.d₀) ^
        (sampleNetworkParams.α / 2) := Real.rpow_pos_of_pos hbase _
    exact mul_pos (mul_pos (mul_pos (by linarith) (Real.exp_pos _))
      (Real.besselI_zero_left_pos _)) hrp
  have hS_pos : 0 < S :=
    Finset.sum_pos' (fun n _ ↦ (hterm_pos n).le)
      ⟨⟨1, by decide⟩, by simp [m0, Fin.ext_iff], hterm_pos ⟨1, by decide⟩⟩
  have hpre_pos : 0 < c / (sampleNetworkParams.η₂ *
      Real.sqrt (2 * sampleNetworkParams.backhaulSNR)) := by
    rw [hc_val]
    exact div_pos (by norm_num) (mul_pos sampleNetworkParams.hη₂
      (Real.sqrt_pos.mpr (by positivity [sampleNetworkParams.backhaulSNR_pos])))
  have hfac : ∀ u : ℝ,
      (c * u) / (sampleNetworkParams.η₂ * Real.sqrt (2 * sampleNetworkParams.backhaulSNR *
        (u - 1))) =
      (c / (sampleNetworkParams.η₂ * Real.sqrt (2 * sampleNetworkParams.backhaulSNR))) *
        (u / Real.sqrt (u - 1)) := fun u ↦ by
    rw [Real.sqrt_mul (by positivity [sampleNetworkParams.backhaulSNR_pos])]
    ring
  change (c * u2) / (sampleNetworkParams.η₂ * Real.sqrt (2 * sampleNetworkParams.backhaulSNR *
      (u2 - 1))) * S ≠
    (c * u1) / (sampleNetworkParams.η₂ * Real.sqrt (2 * sampleNetworkParams.backhaulSNR *
      (u1 - 1))) * S
  rw [hfac u2, hfac u1]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hratio hpre_pos) hS_pos).ne'

/-! ### Automatic $\mathbb{R}^2$ integrability of $A_1 \cdot f_q$ and joint non-vacuity -/

private lemma measurable_a1Weight_local (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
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
    refine (Continuous.rpow_const ?_ fun u_k ↦ Or.inl ?_).measurable
    · exact continuous_const.add ((continuous_const.sub continuous_id).norm.div_const P.d₀)
    · linarith [div_nonneg (norm_nonneg (dep.rrhLoc q m - u_k)) P.hd₀.le]
  have hsum : Measurable (fun u_k : PlanePoint ↦
      ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k) := by
    refine Finset.measurable_sum Finset.univ fun n _ ↦ ?_
    change Measurable (fun u_k : PlanePoint ↦ accessPathLoss P (dep.rrhLoc q n) u_k)
    simp_rw [accessPathLoss_def, pathLoss_def, accessDist_def]
    refine (Continuous.rpow_const ?_ fun u_k ↦ Or.inl ?_).measurable
    · exact continuous_const.add ((continuous_const.sub continuous_id).norm.div_const P.d₀)
    · linarith [div_nonneg (norm_nonneg (dep.rrhLoc q n - u_k)) P.hd₀.le]
  exact (hγ_inv.mul hrpow).div (hd.mul (measurable_const.add (hγ_inv.mul hsum)))

private lemma norm_a1Weight_le_norm_rpow (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) (u_k : PlanePoint) :
    ‖a1Weight P dep μ cellDomain traffic q m u_k‖ ≤ ‖dep.rrhLoc q m - u_k‖ ^ (-1 : ℝ) := by
  rw [a1Weight_def, accessDist_def, Real.norm_eq_abs]
  set d := ‖dep.rrhLoc q m - u_k‖
  set γ_inv := (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹
  rcases eq_or_lt_of_le (norm_nonneg (dep.rrhLoc q m - u_k)) with hd0 | hd_pos
  · simp [show d = 0 from hd0.symm]
  · have hγ_pos : 0 < γ_inv :=
      inv_pos.mpr (gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k)
    have hrpow_le : (1 + d / P.d₀) ^ (-1 - P.α) ≤ accessPathLoss P (dep.rrhLoc q m) u_k := by
      rw [accessPathLoss_def, pathLoss_def, accessDist_def]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg hd_pos.le P.hd₀.le])
        (by linarith)
    have hsingle := Finset.single_le_sum
      (f := fun n : Fin P.N ↦ accessPathLoss P (dep.rrhLoc q n) u_k)
      (fun _ _ ↦ (accessPathLoss_pos P _ _).le) (Finset.mem_univ m)
    set num := γ_inv * (1 + d / P.d₀) ^ (-1 - P.α)
    set den := 1 + γ_inv * ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k
    have hnum_nonneg : 0 ≤ num := mul_nonneg hγ_pos.le
      (Real.rpow_nonneg (by linarith [div_nonneg hd_pos.le P.hd₀.le]) _)
    have hden_pos : 0 < den := by
      have hs : 0 ≤ ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k :=
        Finset.sum_nonneg fun _ _ ↦ (accessPathLoss_pos P _ _).le
      dsimp [den]; linarith [mul_nonneg hγ_pos.le hs]
    have hdiv_le : num / den ≤ 1 := (div_le_one hden_pos).mpr <| by
      have := mul_le_mul_of_nonneg_left (hrpow_le.trans hsingle) hγ_pos.le
      dsimp [num, den]; linarith
    rw [abs_of_nonneg (div_nonneg hnum_nonneg (mul_nonneg hd_pos.le hden_pos.le)),
      Real.rpow_neg_one]
    calc num / (d * den) = (num / den) * d⁻¹ := by field_simp [hd_pos.ne', hden_pos.ne']
      _ ≤ 1 * d⁻¹ := mul_le_mul_of_nonneg_right hdiv_le (inv_nonneg.mpr hd_pos.le)
      _ = d⁻¹ := one_mul _

private lemma integrableOn_norm_sub_neg_one (x : PlanePoint) {s : Set PlanePoint}
    (hbdd : Bornology.IsBounded s) :
    IntegrableOn (fun u_k : PlanePoint ↦ ‖x - u_k‖ ^ (-1 : ℝ)) s volume := by
  obtain ⟨R, hsub⟩ := hbdd.subset_ball x
  have hfin : -(Module.finrank ℝ PlanePoint : ℝ) < (-1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  exact (TauCeti.integrableOn_norm_sub_rpow_ball hfin x (R := R) (mu := volume)).mono_set hsub

/-- Automatic $\mathbb{R}^2$ integrability of $A_1(\tilde{x}_k, \tilde{y}_k) f_q(\tilde{x}_k,
\tilde{y}_k)$ on any bounded measurable cell domain for bounded measurable traffic density. -/
theorem integrableOn_a1Weight_mul_traffic (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N)
    (hbdd : Bornology.IsBounded (cellDomain q)) (hmeas : MeasurableSet (cellDomain q))
    (hT_meas : AEStronglyMeasurable (traffic q) (volume.restrict (cellDomain q)))
    {C : ℝ} (hT_bdd : ∀ u ∈ cellDomain q, |traffic q u| ≤ C) :
    IntegrableOn
      (fun u_k ↦ a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (cellDomain q) volume := by
  refine ((integrableOn_norm_sub_neg_one (dep.rrhLoc q m) hbdd).mul_const |C|).mono'
    ((measurable_a1Weight_local P dep volume cellDomain traffic q m).aestronglyMeasurable.mul
      hT_meas) ?_
  filter_upwards [ae_restrict_mem hmeas] with u_k hu_k
  rw [norm_mul, Real.norm_eq_abs (traffic q u_k)]
  exact mul_le_mul (norm_a1Weight_le_norm_rpow P dep volume cellDomain traffic htraffic q m u_k)
    ((hT_bdd u_k hu_k).trans (le_abs_self C)) (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Automatic $\mathbb{R}^2$ integrability of $u_k^{(i)} A_1(\tilde{x}_k, \tilde{y}_k)
f_q(\tilde{x}_k, \tilde{y}_k)$ on any bounded measurable cell domain for bounded measurable traffic
density. -/
theorem integrableOn_coord_mul_a1Weight_mul_traffic (P : NetworkParams)
    (dep : NetworkDeployment P.Q P.N) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) (i : Fin 2)
    (hbdd : Bornology.IsBounded (cellDomain q)) (hmeas : MeasurableSet (cellDomain q))
    (hT_meas : AEStronglyMeasurable (traffic q) (volume.restrict (cellDomain q)))
    {C : ℝ} (hT_bdd : ∀ u ∈ cellDomain q, |traffic q u| ≤ C) :
    IntegrableOn
      (fun u_k ↦ u_k i * a1Weight P dep volume cellDomain traffic q m u_k * traffic q u_k)
      (cellDomain q) volume := by
  obtain ⟨R, hsub⟩ := hbdd.subset_ball (0 : PlanePoint)
  refine (((integrableOn_norm_sub_neg_one (dep.rrhLoc q m) hbdd).mul_const |C|).const_mul
    (max R 0)).mono' (((EuclideanSpace.proj i).continuous.aestronglyMeasurable.mul
      (measurable_a1Weight_local P dep volume cellDomain traffic q m).aestronglyMeasurable).mul
      hT_meas) ?_
  filter_upwards [ae_restrict_mem hmeas] with u_k hu_k
  have hu_norm : ‖u_k i‖ ≤ max R 0 := by
    have h2 : ‖u_k‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hsub hu_k
    exact (PiLp.norm_apply_le u_k i).trans (h2.le.trans (le_max_left R 0))
  rw [mul_assoc, norm_mul, norm_mul, Real.norm_eq_abs (traffic q u_k)]
  exact mul_le_mul hu_norm
    (mul_le_mul (norm_a1Weight_le_norm_rpow P dep volume cellDomain traffic htraffic q m u_k)
      ((hT_bdd u_k hu_k).trans (le_abs_self C)) (abs_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _))
    (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (le_max_right R 0)

private lemma sampleCell_a1_integral_pos :
    let q0 : Fin sampleNetworkParams.Q := ⟨0, sampleNetworkParams.hQ⟩
    let m0 : Fin sampleNetworkParams.N := ⟨0, sampleNetworkParams.hN⟩
    let tf : Fin sampleNetworkParams.Q → PlanePoint → ℝ := fun _ ↦ trafficPDF sampleHotspotConfig
    IntegrableOn (fun u_k ↦ a1Weight sampleNetworkParams sampleNetworkDeployment
        volume sampleCellDomain tf q0 m0 u_k * tf q0 u_k) (sampleCellDomain q0) volume ∧
    IntegrableOn (fun u_k ↦ u_k 0 * a1Weight sampleNetworkParams sampleNetworkDeployment
        volume sampleCellDomain tf q0 m0 u_k * tf q0 u_k) (sampleCellDomain q0) volume ∧
    0 < ∫ u_k in sampleCellDomain q0,
      a1Weight sampleNetworkParams sampleNetworkDeployment
        volume sampleCellDomain tf q0 m0 u_k * tf q0 u_k ∂volume := by
  intro q0 m0 tf
  have htraffic : ∀ q' u, 0 ≤ tf q' u := fun _ u ↦ trafficPDF_nonneg sampleHotspotConfig u
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (sampleNetworkDeployment.cuLoc q0) 500).exists_bound_of_continuousOn
      (continuous_trafficPDF sampleHotspotConfig).continuousOn
  have hT_bdd : ∀ u ∈ sampleCellDomain q0, |tf q0 u| ≤ C := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hC u hu
  have hT_meas : AEStronglyMeasurable (tf q0) (volume.restrict (sampleCellDomain q0)) :=
    (continuous_trafficPDF sampleHotspotConfig).aestronglyMeasurable
  have hden_int := integrableOn_a1Weight_mul_traffic sampleNetworkParams sampleNetworkDeployment
    sampleCellDomain tf htraffic q0 m0 Metric.isBounded_closedBall measurableSet_closedBall
    hT_meas hT_bdd
  have hnum_int := integrableOn_coord_mul_a1Weight_mul_traffic sampleNetworkParams
    sampleNetworkDeployment sampleCellDomain tf htraffic q0 m0 0 Metric.isBounded_closedBall
    measurableSet_closedBall hT_meas hT_bdd
  refine ⟨hden_int, hnum_int, ?_⟩
  set f : PlanePoint → ℝ := fun u_k ↦
    a1Weight sampleNetworkParams sampleNetworkDeployment
      volume sampleCellDomain tf q0 m0 u_k * tf q0 u_k
  have hf_nonneg : ∀ u_k, 0 ≤ f u_k := fun u_k ↦ by
    refine mul_nonneg ?_ (htraffic q0 u_k)
    rw [a1Weight_def, accessDist_def]
    have hγ := inv_pos.mpr (gammaFactor_pos sampleNetworkParams sampleNetworkDeployment
      volume sampleCellDomain tf htraffic q0 u_k)
    have hsum : 0 ≤ ∑ n : Fin sampleNetworkParams.N,
        accessPathLoss sampleNetworkParams (sampleNetworkDeployment.rrhLoc q0 n) u_k :=
      Finset.sum_nonneg fun _ _ ↦ (accessPathLoss_pos sampleNetworkParams _ _).le
    have hd : 0 ≤ ‖sampleNetworkDeployment.rrhLoc q0 m0 - u_k‖ := norm_nonneg _
    have hrp : 0 ≤ (1 + ‖sampleNetworkDeployment.rrhLoc q0 m0 - u_k‖ / sampleNetworkParams.d₀) ^
        (-1 - sampleNetworkParams.α) :=
      Real.rpow_nonneg (by linarith [div_nonneg hd sampleNetworkParams.hd₀.le]) _
    exact div_nonneg (mul_nonneg hγ.le hrp)
      (mul_nonneg hd (by linarith [mul_nonneg hγ.le hsum]))
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hf_nonneg) hden_int]
  have hsub_supp : sampleCellDomain q0 \ {sampleNetworkDeployment.rrhLoc q0 m0} ⊆
      Function.support f ∩ sampleCellDomain q0 := fun u_k ⟨hu_mem, hu_ne⟩ ↦ by
    refine ⟨?_, hu_mem⟩
    simp only [Function.mem_support, ne_eq]
    have hd_pos : 0 < ‖sampleNetworkDeployment.rrhLoc q0 m0 - u_k‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hu_ne (Set.mem_singleton_iff.mpr h.symm))
    have hγ := inv_pos.mpr (gammaFactor_pos sampleNetworkParams sampleNetworkDeployment
      volume sampleCellDomain tf htraffic q0 u_k)
    have hsum : 0 ≤ ∑ n : Fin sampleNetworkParams.N,
        accessPathLoss sampleNetworkParams (sampleNetworkDeployment.rrhLoc q0 n) u_k :=
      Finset.sum_nonneg fun _ _ ↦ (accessPathLoss_pos sampleNetworkParams _ _).le
    have hrp : 0 < (1 + ‖sampleNetworkDeployment.rrhLoc q0 m0 - u_k‖ / sampleNetworkParams.d₀) ^
        (-1 - sampleNetworkParams.α) :=
      Real.rpow_pos_of_pos (by linarith [div_nonneg hd_pos.le sampleNetworkParams.hd₀.le]) _
    have ha1_pos : 0 < a1Weight sampleNetworkParams sampleNetworkDeployment
        volume sampleCellDomain tf q0 m0 u_k := by
      rw [a1Weight_def, accessDist_def]
      exact div_pos (mul_pos hγ hrp) (mul_pos hd_pos (by linarith [mul_nonneg hγ.le hsum]))
    exact (mul_pos ha1_pos (trafficPDF_pos sampleHotspotConfig u_k)).ne'
  have hvol_pos : 0 < volume (sampleCellDomain q0 \ {sampleNetworkDeployment.rrhLoc q0 m0}) := by
    rw [measure_sdiff_null (measure_singleton _)]
    have hball : 0 < volume (Metric.ball (sampleNetworkDeployment.cuLoc q0) 500) :=
      Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self (by norm_num)⟩
    exact hball.trans_le (measure_mono Metric.ball_subset_closedBall)
  exact hvol_pos.trans_le (measure_mono hsub_supp)

private lemma sampleNetwork_rrh0_ne_cu0 :
    mkPlanePoint 100 50 ≠ sampleNetworkDeployment.cuLoc ⟨0, sampleNetworkParams.hQ⟩ := by
  intro h
  have hcu : sampleNetworkDeployment.cuLoc ⟨0, sampleNetworkParams.hQ⟩ = mkPlanePoint 0 0 := rfl
  rw [hcu] at h
  have h0 := congrArg (fun p : PlanePoint ↦ p 0) h
  rw [mkPlanePoint_apply_zero, mkPlanePoint_apply_zero] at h0
  norm_num at h0

/-- Joint non-vacuity witness discharging all hypotheses of
`directLagrangian_cellAvgAccessRate_stationary_x_iff` on `sampleNetworkParams`,
`sampleNetworkDeployment`, `sampleHotspotConfig`, and `sampleCellDomain` with strictly positive
Lagrange multipliers $\lambda_n > 0$. -/
theorem sampleCell_directLagrangian_stationary_nonvacuity :
    let q0 : Fin sampleNetworkParams.Q := ⟨0, sampleNetworkParams.hQ⟩
    let m0 : Fin sampleNetworkParams.N := ⟨0, sampleNetworkParams.hN⟩
    let traffic : Fin sampleNetworkParams.Q → PlanePoint → ℝ :=
      fun _ ↦ trafficPDF sampleHotspotConfig
    ∃ lam : Fin sampleNetworkParams.N → ℝ,
      (∀ n, 0 < lam n) ∧
      (∀ q' u, 0 ≤ traffic q' u) ∧
      sampleNetworkDeployment.rrhLoc q0 m0 = mkPlanePoint 100 50 ∧
      mkPlanePoint 100 50 ≠ sampleNetworkDeployment.cuLoc q0 ∧
      Integrable (traffic q0) (volume.restrict (sampleCellDomain q0)) ∧
      0 < cellAvgAccessRate sampleNetworkParams sampleNetworkDeployment
        volume sampleCellDomain traffic q0 ∧
      Integrable
        (fun u_k ↦ a1Weight sampleNetworkParams sampleNetworkDeployment
          volume sampleCellDomain traffic q0 m0 u_k * traffic q0 u_k)
        (volume.restrict (sampleCellDomain q0)) ∧
      Integrable
        (fun u_k ↦ u_k 0 * a1Weight sampleNetworkParams sampleNetworkDeployment
          volume sampleCellDomain traffic q0 m0 u_k * traffic q0 u_k)
        (volume.restrict (sampleCellDomain q0)) ∧
      (1 - a2Coeff sampleNetworkParams sampleNetworkDeployment q0 m0
          (cellAvgAccessRate sampleNetworkParams sampleNetworkDeployment
            volume sampleCellDomain traffic q0) (lam m0) -
        a4Coeff sampleNetworkParams sampleNetworkDeployment q0 m0
          (cellAvgAccessRate sampleNetworkParams sampleNetworkDeployment
            volume sampleCellDomain traffic q0) lam) *
        (∫ u_k in sampleCellDomain q0,
          a1Weight sampleNetworkParams sampleNetworkDeployment
            volume sampleCellDomain traffic q0 m0 u_k * traffic q0 u_k ∂volume) +
        a3Coeff sampleNetworkParams sampleNetworkDeployment q0 m0
          (cellAvgAccessRate sampleNetworkParams sampleNetworkDeployment
            volume sampleCellDomain traffic q0) (lam m0) ≠ 0 := by
  intro q0 m0 traffic
  obtain ⟨htraffic, hT_int, hR_pos, _⟩ := sampleCell_accessRate_pos_and_hasDerivAt
  obtain ⟨hden_int, hnum_int, hint_pos⟩ := sampleCell_a1_integral_pos
  set R_bar := cellAvgAccessRate sampleNetworkParams sampleNetworkDeployment
    volume sampleCellDomain traffic q0
  set I_a1 := ∫ u_k in sampleCellDomain q0,
    a1Weight sampleNetworkParams sampleNetworkDeployment
      volume sampleCellDomain traffic q0 m0 u_k * traffic q0 u_k ∂volume
  set a2₁ := a2Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar 1
  set a3₁ := a3Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar 1
  set a4₁ := a4Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar (fun _ ↦ 1)
  set D := a3₁ - (a2₁ + a4₁) * I_a1
  let c : ℝ := if 0 ≤ D then 1 else I_a1 / (-(2 * D))
  have hc_pos : 0 < c := by
    dsimp [c]
    split_ifs with hD
    · norm_num
    · have hDneg : D < 0 := not_le.mp hD
      exact div_pos hint_pos (by linarith)
  refine ⟨fun _ ↦ c, fun _ ↦ hc_pos, htraffic, rfl, sampleNetwork_rrh0_ne_cu0, hT_int, hR_pos,
    hden_int, hnum_int, ?_⟩
  have ha2 : a2Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar c = c * a2₁ := by
    dsimp only [a2₁]; rw [a2Coeff_def, a2Coeff_def]; dsimp only; ring
  have ha3 : a3Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar c = c * a3₁ := by
    dsimp only [a3₁]; rw [a3Coeff_def, a3Coeff_def]; dsimp only; ring
  have ha4 : a4Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar (fun _ ↦ c) =
      c * a4₁ := by
    dsimp only [a4₁]; rw [a4Coeff_eq_sum_a2Coeff, a4Coeff_eq_sum_a2Coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [a2Coeff_def, a2Coeff_def]; dsimp only; ring
  have hlin : (1 - a2Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar c -
        a4Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar (fun _ ↦ c)) * I_a1 +
      a3Coeff sampleNetworkParams sampleNetworkDeployment q0 m0 R_bar c = I_a1 + c * D := by
    rw [ha2, ha3, ha4]; dsimp [D]; ring
  rw [hlin]
  have hpos : 0 < I_a1 + c * D := by
    dsimp [c]
    split_ifs with hD
    · linarith
    · have hDneg : D < 0 := not_le.mp hD
      have hne : D ≠ 0 := hDneg.ne
      have hval : I_a1 / (-(2 * D)) * D = -(I_a1 / 2) := by field_simp [hne]
      linarith
  exact hpos.ne'

/-- Joint non-vacuity witness discharging all hypotheses of
`distLagrangian_cellAvgAccessRate_stationary_x_iff` on `sampleNetworkParams`,
`sampleNetworkDeployment`, `sampleHotspotConfig`, and `sampleCellDomain` with strictly positive
Lagrange multipliers $\lambda_n = 1$ and $\bar{d}_{\mathrm{out}} = 200$. -/
theorem sampleCell_distLagrangian_stationary_nonvacuity :
    let q0 : Fin sampleNetworkParams.Q := ⟨0, sampleNetworkParams.hQ⟩
    let m0 : Fin sampleNetworkParams.N := ⟨0, sampleNetworkParams.hN⟩
    let traffic : Fin sampleNetworkParams.Q → PlanePoint → ℝ :=
      fun _ ↦ trafficPDF sampleHotspotConfig
    let lam : Fin sampleNetworkParams.N → ℝ := fun _ ↦ 1
    (∀ n, 0 < lam n) ∧
      (∀ q' u, 0 ≤ traffic q' u) ∧
      sampleNetworkDeployment.rrhLoc q0 m0 = mkPlanePoint 100 50 ∧
      mkPlanePoint 100 50 ≠ sampleNetworkDeployment.cuLoc q0 ∧
      Integrable (traffic q0) (volume.restrict (sampleCellDomain q0)) ∧
      Integrable
        (fun u_k ↦ a1Weight sampleNetworkParams sampleNetworkDeployment
          volume sampleCellDomain traffic q0 m0 u_k * traffic q0 u_k)
        (volume.restrict (sampleCellDomain q0)) ∧
      Integrable
        (fun u_k ↦ u_k 0 * a1Weight sampleNetworkParams sampleNetworkDeployment
          volume sampleCellDomain traffic q0 m0 u_k * traffic q0 u_k)
        (volume.restrict (sampleCellDomain q0)) ∧
      (sampleNetworkParams.α / sampleNetworkParams.d₀) *
        (∫ u_k in sampleCellDomain q0,
          a1Weight sampleNetworkParams sampleNetworkDeployment
            volume sampleCellDomain traffic q0 m0 u_k * traffic q0 u_k ∂volume) +
        lam m0 / (200 * backhaulDist sampleNetworkDeployment q0 m0) ≠ 0 := by
  intro q0 m0 traffic lam
  obtain ⟨htraffic, hT_int, _, _⟩ := sampleCell_accessRate_pos_and_hasDerivAt
  obtain ⟨hden_int, hnum_int, hint_pos⟩ := sampleCell_a1_integral_pos
  refine ⟨fun _ ↦ zero_lt_one, htraffic, rfl, sampleNetwork_rrh0_ne_cu0, hT_int, hden_int,
    hnum_int, ?_⟩
  have hd_pos : 0 < backhaulDist sampleNetworkDeployment q0 m0 := by
    rw [backhaulDist_def]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr sampleNetwork_rrh0_ne_cu0)
  have hterm1 : 0 < (sampleNetworkParams.α / sampleNetworkParams.d₀) *
      (∫ u_k in sampleCellDomain q0,
        a1Weight sampleNetworkParams sampleNetworkDeployment
          volume sampleCellDomain traffic q0 m0 u_k * traffic q0 u_k ∂volume) :=
    mul_pos (div_pos sampleNetworkParams.hα sampleNetworkParams.hd₀) hint_pos
  have hterm2 : 0 < lam m0 / (200 * backhaulDist sampleNetworkDeployment q0 m0) := by
    dsimp [lam]; positivity
  exact (add_pos hterm1 hterm2).ne'

private lemma besselI_zero_le_exp {κ : ℝ} (hκ : 0 ≤ κ) : Real.besselI 0 κ ≤ Real.exp κ := by
  have hint := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hint
  have hcont : Continuous (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)) := by fun_prop
  have hmono : (∫ θ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos θ)) ≤
      ∫ _ in (-Real.pi)..Real.pi, Real.exp κ :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ _ ↦
        Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one θ])
  rw [hint, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  nlinarith

/-- For every valid network configuration `P`, there exists a positive average access rate
$\bar{R} > 0$ admitting a unique calibrated maximum backhaul distance $\bar{d}_{\mathrm{out}} > 0$
achieving outage probability $\epsilon$. -/
theorem exists_rate_existsUnique_outageDist (P : NetworkParams) :
    ∃ R_bar : ℝ, 0 < R_bar ∧
      ∃! d_out : ℝ, 0 < d_out ∧ outageProbAtDist P R_bar d_out = P.ε := by
  let c : ℝ := (P.K : ℝ) * (P.ω / P.ωc)
  have hc : 0 < c := by
    have hK : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
    dsimp [c]; positivity [P.hω, P.hωc]
  let t : ℝ := min (1 / 2) (P.ε * P.η₂ ^ 2 * P.backhaulSNR / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity [P.hε_pos, P.hη₂, P.backhaulSNR_pos])
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_rhs : t ≤ P.ε * P.η₂ ^ 2 * P.backhaulSNR / 4 := min_le_right _ _
  let R_bar : ℝ := t / c
  have hR_pos : 0 < R_bar := div_pos ht_pos hc
  refine ⟨R_bar, hR_pos, existsUnique_outageDist P hR_pos ?_⟩
  let ζ₀ : ℝ := (1 / (P.backhaulSNR * pathLoss P.d₀ P.α 0)) *
    (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1)
  have hpl0 : pathLoss P.d₀ P.α 0 = 1 := by rw [pathLoss_def]; simp
  have hζ₀_eq : ζ₀ = (Real.exp t - 1) / P.backhaulSNR := by
    dsimp [ζ₀, R_bar, c]
    rw [hpl0, mul_one, mul_div_cancel₀ t hc.ne']
    ring
  have hζ₀_nonneg : 0 ≤ ζ₀ := by
    rw [hζ₀_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp ht_pos.le)) P.backhaulSNR_pos.le
  have hexp_sub_le : Real.exp t - 1 ≤ 2 * t := by
    have h1 : Real.exp t ≤ (1 - t)⁻¹ := exp_le_inv_one_sub (by linarith)
    have h2 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have hζ₀_le : ζ₀ / P.η₂ ^ 2 ≤ P.ε / 2 := by
    rw [hζ₀_eq, div_div, div_le_iff₀ (mul_pos P.backhaulSNR_pos (sq_pos_of_pos P.hη₂))]
    nlinarith
  have hout_eq : outageProbAtDist P R_bar 0 = ∫ δ in (0 : ℝ)..ζ₀, ricianPowerPDF P.η₁ P.η₂ δ := by
    rw [outageProbAtDist_def]
    exact (integral_zero_to_ricianPowerPDF_eq P.hη₁ P.hη₂ hζ₀_nonneg).symm
  rw [hout_eq]
  have hraw_cont : Continuous (fun δ : ℝ ↦
      (1 / P.η₂ ^ 2) * Real.exp (-(P.η₁ ^ 2 + δ) / P.η₂ ^ 2) *
        Real.besselI 0 (2 * P.η₁ / P.η₂ ^ 2 * Real.sqrt δ)) := by
    have hb : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    fun_prop
  have hint_pdf : IntervalIntegrable (ricianPowerPDF P.η₁ P.η₂) volume 0 ζ₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hζ₀_nonneg]
    exact ((hraw_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun δ hδ ↦ (ricianPowerPDF_of_pos P.η₁ P.η₂ hδ.1).symm) measurableSet_Ioc
  have hmono : (∫ δ in (0 : ℝ)..ζ₀, ricianPowerPDF P.η₁ P.η₂ δ) ≤
      ∫ _ in (0 : ℝ)..ζ₀, (1 / P.η₂ ^ 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on hζ₀_nonneg hint_pdf intervalIntegrable_const
      fun δ hδ ↦ ?_
    rcases eq_or_lt_of_le hδ.1 with rfl | hpos
    · rw [ricianPowerPDF_of_nonpos P.η₁ P.η₂ le_rfl]
      positivity [P.hη₂]
    · rw [ricianPowerPDF_of_pos P.η₁ P.η₂ hpos]
      have harg_nonneg : 0 ≤ 2 * P.η₁ / P.η₂ ^ 2 * Real.sqrt δ :=
        mul_nonneg (div_nonneg (mul_nonneg (by norm_num) P.hη₁) (sq_nonneg P.η₂))
          (Real.sqrt_nonneg δ)
      have hb_le := besselI_zero_le_exp harg_nonneg
      have hprod : Real.exp (-(P.η₁ ^ 2 + δ) / P.η₂ ^ 2) *
          Real.besselI 0 (2 * P.η₁ / P.η₂ ^ 2 * Real.sqrt δ) ≤ 1 := by
        calc Real.exp (-(P.η₁ ^ 2 + δ) / P.η₂ ^ 2) *
              Real.besselI 0 (2 * P.η₁ / P.η₂ ^ 2 * Real.sqrt δ)
            ≤ Real.exp (-(P.η₁ ^ 2 + δ) / P.η₂ ^ 2) *
              Real.exp (2 * P.η₁ / P.η₂ ^ 2 * Real.sqrt δ) :=
              mul_le_mul_of_nonneg_left hb_le (Real.exp_nonneg _)
          _ = Real.exp (-(P.η₁ ^ 2 + δ) / P.η₂ ^ 2 + 2 * P.η₁ / P.η₂ ^ 2 * Real.sqrt δ) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr <| by
              have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hpos.le
              have hnum : -(P.η₁ ^ 2 + δ) + 2 * P.η₁ * Real.sqrt δ ≤ 0 := by
                nlinarith [sq_nonneg (P.η₁ - Real.sqrt δ)]
              have heq : -(P.η₁ ^ 2 + δ) / P.η₂ ^ 2 + 2 * P.η₁ / P.η₂ ^ 2 * Real.sqrt δ =
                  (-(P.η₁ ^ 2 + δ) + 2 * P.η₁ * Real.sqrt δ) / P.η₂ ^ 2 := by ring
              rw [heq]
              exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg P.η₂)
          _ = 1 := Real.exp_zero
      rw [mul_assoc]
      calc (1 / P.η₂ ^ 2) * (Real.exp (-(P.η₁ ^ 2 + δ) / P.η₂ ^ 2) *
            Real.besselI 0 (2 * P.η₁ / P.η₂ ^ 2 * Real.sqrt δ))
          ≤ (1 / P.η₂ ^ 2) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity [P.hη₂])
        _ = 1 / P.η₂ ^ 2 := mul_one _
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div] at hmono
  linarith [P.hε_pos]

/-- Concrete non-vacuity witness for `existsUnique_outageDist` on `sampleNetworkParams`: there
exists a positive access rate $\bar{R} > 0$ admitting a unique calibrated backhaul distance
$\bar{d}_{\mathrm{out}} > 0$ achieving outage probability $\epsilon = 1 / 5$. -/
theorem sampleNetwork_existsUnique_outageDist :
    ∃ R_bar : ℝ, 0 < R_bar ∧
      ∃! d_out : ℝ, 0 < d_out ∧
        outageProbAtDist sampleNetworkParams R_bar d_out = sampleNetworkParams.ε :=
  exists_rate_existsUnique_outageDist sampleNetworkParams

end Papers.arxiv_2102_02970
