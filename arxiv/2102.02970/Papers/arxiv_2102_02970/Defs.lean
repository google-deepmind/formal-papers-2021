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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for RRH Placement Under Wireless Backhaul

Extracts the planar coordinate representation, network configuration parameters, CU/RRH spatial
deployment structure, Euclidean access/backhaul distances, large-scale path-loss law, and
hotspot traffic mixture parameters from Ammar et al. (`arXiv:2102.02970v2`, `Section II` and
`Section III.A`).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2102_02970

/-- Planar Euclidean coordinates $\mathbb{R}^2$ represented on `EuclideanSpace ℝ (Fin 2)`. -/
abbrev PlanePoint := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `PlanePoint`. -/
def mkPlanePoint (x y : ℝ) : PlanePoint :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPlanePoint_apply_zero (x y : ℝ) : mkPlanePoint x y 0 = x := by
  unfold mkPlanePoint
  rfl

@[simp]
theorem mkPlanePoint_apply_one (x y : ℝ) : mkPlanePoint x y 1 = y := by
  unfold mkPlanePoint
  rfl

/-- Squared Euclidean norm of `u : PlanePoint` in terms of its two coordinates. -/
theorem planePoint_norm_sq (u : PlanePoint) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean distance between `u, v : PlanePoint` in Cartesian coordinates. -/
theorem planePoint_dist_eq_sqrt (u v : PlanePoint) :
    ‖u - v‖ = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  have hsq : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [planePoint_norm_sq]; simp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Network, channel, fading, and bandwidth parameters for the coordinated distributed RRH
system (`Section II` and `Section III`). -/
structure NetworkParams where
  /-- Number of cells $Q \ge 1$. -/
  Q : ℕ
  /-- Number of RRHs per cell $N \ge 1$. -/
  N : ℕ
  /-- Number of antennas per RRH $M \ge 1$. -/
  M : ℕ
  /-- Number of simultaneously served users per cell $K \ge 1$. -/
  K : ℕ
  hQ : 0 < Q
  hN : 0 < N
  hM : 0 < M
  hK : 0 < K
  /-- Zero-forcing feasibility condition $NM > K$. -/
  hNMK : K < N * M
  /-- Path-loss reference distance $d_0 > 0$. -/
  d₀ : ℝ
  /-- Path-loss exponent $\alpha > 0$. -/
  α : ℝ
  hd₀ : 0 < d₀
  hα : 0 < α
  /-- Total access power budget $p > 0$ per cell. -/
  p : ℝ
  /-- Access channel AWGN noise power $\sigma_z^2 > 0$. -/
  σzSq : ℝ
  hp : 0 < p
  hσzSq : 0 < σzSq
  /-- Backhaul transmit power $p_c > 0$. -/
  pc : ℝ
  /-- Backhaul AWGN noise power $\sigma^2 > 0$. -/
  σSq : ℝ
  hpc : 0 < pc
  hσSq : 0 < σSq
  /-- Rician line-of-sight amplitude parameter $\eta_1 \ge 0$. -/
  η₁ : ℝ
  /-- Rician non-line-of-sight scale parameter $\eta_2 > 0$. -/
  η₂ : ℝ
  hη₁ : 0 ≤ η₁
  hη₂ : 0 < η₂
  /-- Access channel bandwidth $\omega > 0$. -/
  ω : ℝ
  /-- Backhaul channel bandwidth $\omega_c > 0$. -/
  ωc : ℝ
  /-- Target backhaul outage probability threshold $\epsilon \in (0, 1)$. -/
  ε : ℝ
  hω : 0 < ω
  hωc : 0 < ωc
  hε_pos : 0 < ε
  hε_lt : ε < 1

namespace NetworkParams

/-- Access channel transmit SNR $\rho = p / \sigma_z^2$. -/
def accessSNR (P : NetworkParams) : ℝ := P.p / P.σzSq

theorem accessSNR_pos (P : NetworkParams) : 0 < P.accessSNR := div_pos P.hp P.hσzSq

/-- Backhaul channel transmit SNR $\rho_c = p_c / \sigma^2$. -/
def backhaulSNR (P : NetworkParams) : ℝ := P.pc / P.σSq

theorem backhaulSNR_pos (P : NetworkParams) : 0 < P.backhaulSNR := div_pos P.hpc P.hσSq

/-- Rician $K$-factor $\mathcal{K} = \eta_1^2 / \eta_2^2$. -/
def ricianKFactor (P : NetworkParams) : ℝ := P.η₁ ^ 2 / P.η₂ ^ 2

theorem ricianKFactor_def (P : NetworkParams) : P.ricianKFactor = P.η₁ ^ 2 / P.η₂ ^ 2 := by
  unfold ricianKFactor
  rfl

theorem ricianKFactor_nonneg (P : NetworkParams) : 0 ≤ P.ricianKFactor :=
  div_nonneg (sq_nonneg P.η₁) (sq_nonneg P.η₂)

end NetworkParams

/-- Spatial deployment of CUs and RRHs across $Q$ cells with $N$ RRHs per cell. -/
@[ext]
structure NetworkDeployment (Q N : ℕ) where
  /-- Central unit coordinates $(\bar{x}_q, \bar{y}_q)$ in each cell $q$. -/
  cuLoc : Fin Q → PlanePoint
  /-- Remote radio head coordinates $(x_{qn}, y_{qn})$ in each cell $q$ and index $n$. -/
  rrhLoc : Fin Q → Fin N → PlanePoint

/-- Replace the location of RRH `m` in cell `q` with `u`. -/
def NetworkDeployment.updateRRH {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) (m : Fin N) (u : PlanePoint) : NetworkDeployment Q N where
  cuLoc := dep.cuLoc
  rrhLoc := Function.update dep.rrhLoc q (Function.update (dep.rrhLoc q) m u)

@[simp]
theorem NetworkDeployment.updateRRH_cuLoc {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) (m : Fin N) (u : PlanePoint) :
    (dep.updateRRH q m u).cuLoc = dep.cuLoc := by
  unfold NetworkDeployment.updateRRH
  rfl

@[simp]
theorem NetworkDeployment.updateRRH_rrhLoc_self {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) (m : Fin N) (u : PlanePoint) :
    (dep.updateRRH q m u).rrhLoc q m = u := by
  simp [NetworkDeployment.updateRRH]

theorem NetworkDeployment.updateRRH_rrhLoc_of_ne_cell {Q N : ℕ} (dep : NetworkDeployment Q N)
    {q q' : Fin Q} (hq : q' ≠ q) (m : Fin N) (u : PlanePoint) :
    (dep.updateRRH q m u).rrhLoc q' = dep.rrhLoc q' := by
  simp [NetworkDeployment.updateRRH, hq]

theorem NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) {m n : Fin N} (hn : n ≠ m) (u : PlanePoint) :
    (dep.updateRRH q m u).rrhLoc q n = dep.rrhLoc q n := by
  simp [NetworkDeployment.updateRRH, hn]

@[simp]
theorem NetworkDeployment.updateRRH_self {Q N : ℕ} (dep : NetworkDeployment Q N)
    (q : Fin Q) (m : Fin N) :
    dep.updateRRH q m (dep.rrhLoc q m) = dep := by
  ext q' n' <;> simp [NetworkDeployment.updateRRH]

/-- Euclidean distance $d_{qn, qk} = \|u_{qn} - \tilde{u}_k\|$ between an RRH and a user. -/
def accessDist (u v : PlanePoint) : ℝ := ‖u - v‖

theorem accessDist_def (u v : PlanePoint) : accessDist u v = ‖u - v‖ := by
  unfold accessDist
  rfl

/-- Euclidean backhaul distance $\bar{d}_{qn} = \|u_{qn} - \bar{u}_q\|$ between RRH $n$ and
CU $q$. -/
def backhaulDist {Q N : ℕ} (dep : NetworkDeployment Q N) (q : Fin Q) (n : Fin N) : ℝ :=
  ‖dep.rrhLoc q n - dep.cuLoc q‖

theorem backhaulDist_def {Q N : ℕ} (dep : NetworkDeployment Q N) (q : Fin Q) (n : Fin N) :
    backhaulDist dep q n = ‖dep.rrhLoc q n - dep.cuLoc q‖ := by
  unfold backhaulDist
  rfl

theorem backhaulDist_nonneg {Q N : ℕ} (dep : NetworkDeployment Q N) (q : Fin Q) (n : Fin N) :
    0 ≤ backhaulDist dep q n := norm_nonneg _

/-- Large-scale path-loss law $\ell(d) = (1 + d / d_0)^{-\alpha}$. -/
def pathLoss (d₀ α d : ℝ) : ℝ := (1 + d / d₀) ^ (-α)

theorem pathLoss_def (d₀ α d : ℝ) : pathLoss d₀ α d = (1 + d / d₀) ^ (-α) := by
  unfold pathLoss
  rfl

/-- Access link path loss $\ell_k(x_{qn}, y_{qn}) = (1 + d_{qn, qk} / d_0)^{-\alpha}$. -/
def accessPathLoss (P : NetworkParams) (u v : PlanePoint) : ℝ :=
  pathLoss P.d₀ P.α (accessDist u v)

theorem accessPathLoss_def (P : NetworkParams) (u v : PlanePoint) :
    accessPathLoss P u v = pathLoss P.d₀ P.α (accessDist u v) := by
  unfold accessPathLoss
  rfl

/-- Backhaul link path loss $\bar{\ell}_q(x_{qn}, y_{qn}) = (1 + \bar{d}_{qn} / d_0)^{-\alpha}$. -/
def backhaulPathLoss (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) : ℝ :=
  pathLoss P.d₀ P.α (backhaulDist dep q n)

theorem backhaulPathLoss_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) :
    backhaulPathLoss P dep q n = pathLoss P.d₀ P.α (backhaulDist dep q n) := by
  unfold backhaulPathLoss
  rfl

theorem pathLoss_pos {d₀ α d : ℝ} (hd₀ : 0 < d₀) (hd : 0 ≤ d) : 0 < pathLoss d₀ α d := by
  unfold pathLoss
  exact Real.rpow_pos_of_pos (by linarith [div_nonneg hd hd₀.le]) _

theorem accessPathLoss_pos (P : NetworkParams) (u v : PlanePoint) : 0 < accessPathLoss P u v :=
  pathLoss_pos P.hd₀ (norm_nonneg _)

theorem backhaulPathLoss_pos (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) : 0 < backhaulPathLoss P dep q n :=
  pathLoss_pos P.hd₀ (norm_nonneg _)

/-- Mixture traffic distribution parameters (`Section III.A`, eq. 5): uniform density
weight $P_0 \in [0, 1]$, cell area $B_q > 0$, $N_h \ge 1$ bivariate normal hotspot centers with
isotropic variance $\sigma_h^2 > 0$, and normalizing factor $f_0 > 0$. -/
structure HotspotConfig where
  /-- Number of hotspot clusters $N_h \ge 1$. -/
  Nh : ℕ
  hNh : 0 < Nh
  /-- Hotspot center coordinates $(\tilde{x}_{h_i}, \tilde{y}_{h_i})$. -/
  centers : Fin Nh → PlanePoint
  /-- Isotropic hotspot standard deviation $\sigma_h > 0$. -/
  σh : ℝ
  hσh : 0 < σh
  /-- Uniform background traffic weight $P_0 \in [0, 1]$. -/
  P₀ : ℝ
  hP₀_nonneg : 0 ≤ P₀
  hP₀_le : P₀ ≤ 1
  /-- Cell coverage area $B_q > 0$. -/
  cellArea : ℝ
  hArea : 0 < cellArea
  /-- Density normalizing factor $f_0 > 0$. -/
  normConst : ℝ
  hNorm : 0 < normConst

end Papers.arxiv_2102_02970
