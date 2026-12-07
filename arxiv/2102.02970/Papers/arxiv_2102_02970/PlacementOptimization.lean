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

public import Papers.arxiv_2102_02970.BackhaulOutage

/-!
# RRH Placement Optimization Under Backhaul Constraints

Formalizes Section IV (``, eqs. 15–27) of Ammar et al.
(`arXiv:2102.02970v2`), covering both the direct Lagrangian optimization scheme (`Section IV.A`)
and the equivalent backhaul distance-threshold scheme (`Section IV.B`), together with a
non-degenerate intended-domain witness verifying joint satisfiability of all network and
constraint hypotheses.

## Main declarations

* `j2Factor`, `j3Factor`, `j1Factor`, `j1Factor_eq`: auxiliary Marcum-$Q$ argument
  decomposition $J_{1_{qn}} = J_{2_{qn}}(x_{qn}, y_{qn}) \cdot J_{3_q}(\bar{R}_q) =
  \sqrt{2\zeta_{qn}} / \eta_2$ (`eq. 15`).
* `directLagrangian`, `directLagrangian_hasDerivAt_lambda`, `lambdaUpdate`,
  `lambdaUpdate_nonneg`: Lagrangian $\mathcal{L}(\mathbf{x}, \mathbf{y}, \bm{\lambda})$
  (`eq. 16`), multiplier partial derivative (`eq. 23`), and projected gradient ascent update
  (`eq. 24`).
* `hypergeometric0F1_one_eq_besselI`: confluent hypergeometric identity
  $\mathrm{Re}\,{}_0\tilde{F}_1(; 1; z) = I_0(2\sqrt{z})$ (`Section IV.A`, line 439).
* `a1Weight`, `a2Coeff`, `a3Coeff`, `a4Coeff`, `a4CoeffPrinted`, `userAccessRate_hasDerivAt_x`,
  `userAccessRate_hasDerivAt_y`, `directLagrangian_stationary_x_iff`,
  `directLagrangian_stationary_y_iff`: exact coordinate derivatives of access spectral efficiency
  and backhaul outage probability (`eqs. 19–22`) and fixed-point stationarity equations
  (`eqs. 17–18`).
* `backhaulOutageProb_le_iff_dist_le`, `distLagrangian`, `distLagrangian_stationary_x_iff`,
  `distLagrangian_stationary_y_iff`: equivalence between the outage probability constraint
  $P_{qn} \le \epsilon$ and the distance ratio constraint $\bar{d}_{qn} / \bar{d}_{\mathrm{out}}
  \le 1$ (`eq. 25b`), and fixed-point stationarity equations (`eqs. 26–27`) for the
  distance-based approach (`Section IV.B`).
* `sampleNetworkParams`, `sampleNetworkDeployment`, `sampleNetwork_joint_nonvacuity`: concrete
  non-degenerate 2-cell network ($Q = 2, N = 2, M = 3, K = 2$) verifying joint consistency of all
  hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2102.02970v2`):
  - Section IV.A (eqs. 15–24, line 439): `j2Factor`, `j3Factor`, `j1Factor`, `j1Factor_eq`,
    `directLagrangian`, `directLagrangian_hasDerivAt_lambda`, `lambdaUpdate`,
    `hypergeometric0F1_one_eq_besselI`, `a1Weight`, `a2Coeff`, `a3Coeff`, `a4Coeff`,
    `userAccessRate_hasDerivAt_x`, `userAccessRate_hasDerivAt_y`,
    `directLagrangian_stationary_x_iff`, `directLagrangian_stationary_y_iff`.
  - Section IV.B (eqs. 25–27): `backhaulOutageProb_le_iff_dist_le`, `distLagrangian`,
    `distLagrangian_stationary_x_iff`, `distLagrangian_stationary_y_iff`.

## Formalization notes

* In `main.tex` lines 412–416 (`eq. 22`), the numerator and denominator of $A_4$ contain a
  copy-paste typographical substitution where $\mathbb{E}_{\tilde{x}_k, \tilde{y}_k}
  \{R_{qk}^{(a)}(\mathbf{x}, \mathbf{y})\}$ was overwritten by
  $\exp(-(\eta_1^2/\eta_2^2 + (J_{1_{qm}}(\mathbf{x}, \mathbf{y}))^2/2))$. Here `a4Coeff`
  formalizes the exact chain-rule coefficient matching $A_2$ (`eq. 20`), while
  `a4CoeffPrinted` records the printed formula for comparison.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2102_02970

/-- Backhaul-distance factor $J_{2_{qn}}(x_{qn}, y_{qn}) =
\frac{1}{\eta_2}\sqrt{\frac{2}{\rho_c \bar{\ell}_q(x_{qn}, y_{qn})}}$ (`eq. 15`). -/
def j2Factor (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) : ℝ :=
  (1 / P.η₂) * Real.sqrt (2 / (P.backhaulSNR * backhaulPathLoss P dep q n))

theorem j2Factor_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) :
    j2Factor P dep q n =
      (1 / P.η₂) * Real.sqrt (2 / (P.backhaulSNR * backhaulPathLoss P dep q n)) := by
  unfold j2Factor
  rfl

/-- Access-rate factor $J_{3_q}(\bar{R}_q) = \sqrt{\exp(K\frac{\omega}{\omega_c}\bar{R}_q) - 1}$
(`eq. 15`). -/
def j3Factor (P : NetworkParams) (R_bar : ℝ) : ℝ :=
  Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1)

theorem j3Factor_def (P : NetworkParams) (R_bar : ℝ) :
    j3Factor P R_bar = Real.sqrt (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) := by
  unfold j3Factor
  rfl

/-- Combined Marcum-$Q$ second argument $J_{1_{qn}} = J_{2_{qn}} \cdot J_{3_q}$ (`eq. 15`). -/
def j1Factor (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) : ℝ :=
  j2Factor P dep q n * j3Factor P R_bar

theorem j1Factor_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) :
    j1Factor P dep q n R_bar = j2Factor P dep q n * j3Factor P R_bar := by
  unfold j1Factor
  rfl

/-- Identity $J_{1_{qn}} = \sqrt{2\zeta_{qn}} / \eta_2$ for $\bar{R}_q \ge 0$ (`eq. 15`). -/
theorem j1Factor_eq (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ} (hR : 0 ≤ R_bar) :
    j1Factor P dep q n R_bar =
      Real.sqrt (2 * backhaulThreshold P dep q n R_bar) / P.η₂ := by
  unfold j1Factor j2Factor j3Factor
  rw [backhaulThreshold_def]
  have h1 : 0 ≤ 2 / (P.backhaulSNR * backhaulPathLoss P dep q n) := by
    have : 0 < P.backhaulSNR * backhaulPathLoss P dep q n :=
      mul_pos P.backhaulSNR_pos (backhaulPathLoss_pos P dep q n)
    positivity
  have h2 : 0 ≤ Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity [P.hω, P.hωc, hR]))
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, ← Real.sqrt_mul h1]
  congr 2
  ring

/-- Lagrangian $\mathcal{L}(\mathbf{x}, \mathbf{y}, \bm{\lambda}) = -\bar{R}_q +
\sum_{n=1}^N \lambda_n (P_{qn} - \epsilon)$ for cell $q$ (`eq. 16`). -/
def directLagrangian (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (R_bar : ℝ) (lam : Fin P.N → ℝ) : ℝ :=
  -R_bar + ∑ n : Fin P.N, lam n * (backhaulOutageProb P dep q n R_bar - P.ε)

theorem directLagrangian_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (R_bar : ℝ) (lam : Fin P.N → ℝ) :
    directLagrangian P dep q R_bar lam =
      -R_bar + ∑ n : Fin P.N, lam n * (backhaulOutageProb P dep q n R_bar - P.ε) := by
  unfold directLagrangian
  rfl

/-- Partial derivative of $\mathcal{L}$ with respect to multiplier $\lambda_m$ (`eq. 23`). -/
theorem directLagrangian_hasDerivAt_lambda (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (R_bar : ℝ) (lam : Fin P.N → ℝ) (m : Fin P.N) :
    HasDerivAt (fun t : ℝ ↦ directLagrangian P dep q R_bar (Function.update lam m t))
      (backhaulOutageProb P dep q m R_bar - P.ε) (lam m) := by
  let c0 : ℝ := -R_bar + ∑ n ∈ Finset.univ.erase m,
    lam n * (backhaulOutageProb P dep q n R_bar - P.ε)
  have heq : (fun t : ℝ ↦ directLagrangian P dep q R_bar (Function.update lam m t)) =
      fun t : ℝ ↦ c0 + t * (backhaulOutageProb P dep q m R_bar - P.ε) := by
    ext t
    unfold directLagrangian
    dsimp [c0]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self]
    have hsum :
        ∑ n ∈ Finset.univ.erase m,
          Function.update lam m t n * (backhaulOutageProb P dep q n R_bar - P.ε) =
        ∑ n ∈ Finset.univ.erase m,
          lam n * (backhaulOutageProb P dep q n R_bar - P.ε) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hn).1]
    rw [hsum]
    ring
  rw [heq]
  simpa using ((hasDerivAt_id (lam m)).mul_const
    (backhaulOutageProb P dep q m R_bar - P.ε)).const_add c0

/-- Projected gradient ascent update $\lambda_m^{(i+1)} = [\lambda_m^{(i)} + \nu
\mathcal{L}_{\lambda_m}]^+$ (`eq. 24`). -/
def lambdaUpdate (lam ν grad : ℝ) : ℝ := max (lam + ν * grad) 0

theorem lambdaUpdate_nonneg (lam ν grad : ℝ) : 0 ≤ lambdaUpdate lam ν grad :=
  le_max_right _ _

/-- Confluent hypergeometric function identity $\mathrm{Re}\,{}_0\tilde{F}_1(; 1; z) =
I_0(2\sqrt{z})$ for $z \ge 0$ (`Section IV.A`, line 439). -/
theorem hypergeometric0F1_one_eq_besselI {z : ℝ} (hz : 0 ≤ z) :
    (Complex.regularizedHGFun 0 {1} (z : ℂ)).re = Real.besselI 0 (2 * Real.sqrt z) :=
  Real.regularizedHGFun_zero_one_re_eq_besselI hz

/-- Spatial gradient weight $A_1(\tilde{x}_k, \tilde{y}_k)$ (`eq. 19`). -/
def a1Weight (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) (m : Fin P.N)
    (u_k : PlanePoint) : ℝ :=
  let d_qm := accessDist (dep.rrhLoc q m) u_k
  let γ_inv := (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹
  (γ_inv * (1 + d_qm / P.d₀) ^ (-1 - P.α)) /
    (d_qm * (1 + γ_inv * ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k))

theorem a1Weight_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) (m : Fin P.N)
    (u_k : PlanePoint) :
    a1Weight P dep μ cellDomain traffic q m u_k =
      let d_qm := accessDist (dep.rrhLoc q m) u_k
      let γ_inv := (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹
      (γ_inv * (1 + d_qm / P.d₀) ^ (-1 - P.α)) /
        (d_qm * (1 + γ_inv * ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k)) := by
  unfold a1Weight
  rfl

/-- Spatial derivative of the access spectral efficiency $R_{qk}^{(a)}$ with respect to $x_{qm}$
when $u_{qm} \ne u_k$ (`Section IV.A`, `eqs. 17, 19`). -/
theorem userAccessRate_hasDerivAt_x (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    {u_k : PlanePoint} (hne : mkPlanePoint x y ≠ u_k) :
    HasDerivAt
      (fun t : ℝ ↦ userAccessRate P (dep.updateRRH q m (mkPlanePoint t y))
        μ cellDomain traffic q u_k)
      (-(P.α / P.d₀) * a1Weight P dep μ cellDomain traffic q m u_k * (x - u_k 0)) x := by
  have hd_pos : 0 < accessDist (mkPlanePoint x y) u_k := by
    rw [accessDist_def]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hγ_pos : 0 < gammaFactor P dep μ cellDomain traffic q u_k :=
    gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k
  have hsum_pos : 0 < 1 + (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ *
      ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k := by
    have hs : 0 ≤ ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k :=
      Finset.sum_nonneg fun n _ ↦ (accessPathLoss_pos P _ _).le
    linarith [mul_nonneg (inv_nonneg.mpr hγ_pos.le) hs]
  have hsum_deriv :
      HasDerivAt
        (fun t : ℝ ↦ ∑ n : Fin P.N,
          accessPathLoss P ((dep.updateRRH q m (mkPlanePoint t y)).rrhLoc q n) u_k)
        (-P.α / P.d₀ * (1 + accessDist (mkPlanePoint x y) u_k / P.d₀) ^ (-P.α - 1) *
          ((x - u_k 0) / accessDist (mkPlanePoint x y) u_k)) x := by
    have hsplit :
        (fun t : ℝ ↦ ∑ n : Fin P.N,
          accessPathLoss P ((dep.updateRRH q m (mkPlanePoint t y)).rrhLoc q n) u_k) =
        fun t : ℝ ↦
          (∑ n ∈ Finset.univ.erase m, accessPathLoss P (dep.rrhLoc q n) u_k) +
          accessPathLoss P (mkPlanePoint t y) u_k := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
      simp only [NetworkDeployment.updateRRH_rrhLoc_self]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh dep q (Finset.mem_erase.mp hn).1]
    rw [hsplit]
    exact (hasDerivAt_accessPathLoss_x P hne).const_add _
  have hinside :
      HasDerivAt
        (fun t : ℝ ↦ 1 +
          (gammaFactor P (dep.updateRRH q m (mkPlanePoint t y)) μ cellDomain traffic q u_k)⁻¹ *
          ∑ n : Fin P.N,
            accessPathLoss P ((dep.updateRRH q m (mkPlanePoint t y)).rrhLoc q n) u_k)
        ((gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ *
          (-P.α / P.d₀ * (1 + accessDist (mkPlanePoint x y) u_k / P.d₀) ^ (-P.α - 1) *
            ((x - u_k 0) / accessDist (mkPlanePoint x y) u_k))) x := by
    have hcongr :
        (fun t : ℝ ↦ 1 +
          (gammaFactor P (dep.updateRRH q m (mkPlanePoint t y)) μ cellDomain traffic q u_k)⁻¹ *
          ∑ n : Fin P.N,
            accessPathLoss P ((dep.updateRRH q m (mkPlanePoint t y)).rrhLoc q n) u_k) =
        fun t : ℝ ↦ 1 +
          (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ *
          ∑ n : Fin P.N,
            accessPathLoss P ((dep.updateRRH q m (mkPlanePoint t y)).rrhLoc q n) u_k := by
      ext t
      rw [gammaFactor_updateRRH_same_cell]
    rw [hcongr]
    exact (hsum_deriv.const_mul _).const_add 1
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hlog_pt : HasDerivAt Real.log
      (1 + (gammaFactor P (dep.updateRRH q m (mkPlanePoint x y)) μ cellDomain traffic q u_k)⁻¹ *
        ∑ n : Fin P.N,
          accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x y)).rrhLoc q n) u_k)⁻¹
      (1 + (gammaFactor P (dep.updateRRH q m (mkPlanePoint x y)) μ cellDomain traffic q u_k)⁻¹ *
        ∑ n : Fin P.N,
          accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x y)).rrhLoc q n) u_k) := by
    rw [hdep_eq]
    exact Real.hasDerivAt_log hsum_pos.ne'
  have hlog := HasDerivAt.comp (h₂ := Real.log)
    (h := fun t : ℝ ↦ 1 +
      (gammaFactor P (dep.updateRRH q m (mkPlanePoint t y)) μ cellDomain traffic q u_k)⁻¹ *
      ∑ n : Fin P.N,
        accessPathLoss P ((dep.updateRRH q m (mkPlanePoint t y)).rrhLoc q n) u_k)
    x hlog_pt hinside
  simp_rw [userAccessRate_def]
  refine hlog.congr_deriv ?_
  rw [hdep_eq]
  unfold a1Weight
  dsimp only
  rw [hloc]
  have hexp : -1 - P.α = -P.α - 1 := by ring
  rw [hexp]
  field_simp [hd_pos.ne', hsum_pos.ne']

/-- Spatial derivative of the access spectral efficiency $R_{qk}^{(a)}$ with respect to $y_{qm}$
when $u_{qm} \ne u_k$ (`Section IV.A`, `eqs. 18, 19`). -/
theorem userAccessRate_hasDerivAt_y (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (htraffic : ∀ q' u, 0 ≤ traffic q' u)
    (q : Fin P.Q) (m : Fin P.N) {x y : ℝ} (hloc : dep.rrhLoc q m = mkPlanePoint x y)
    {u_k : PlanePoint} (hne : mkPlanePoint x y ≠ u_k) :
    HasDerivAt
      (fun t : ℝ ↦ userAccessRate P (dep.updateRRH q m (mkPlanePoint x t))
        μ cellDomain traffic q u_k)
      (-(P.α / P.d₀) * a1Weight P dep μ cellDomain traffic q m u_k * (y - u_k 1)) y := by
  have hd_pos : 0 < accessDist (mkPlanePoint x y) u_k := by
    rw [accessDist_def]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hγ_pos : 0 < gammaFactor P dep μ cellDomain traffic q u_k :=
    gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k
  have hsum_pos : 0 < 1 + (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ *
      ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k := by
    have hs : 0 ≤ ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k :=
      Finset.sum_nonneg fun n _ ↦ (accessPathLoss_pos P _ _).le
    linarith [mul_nonneg (inv_nonneg.mpr hγ_pos.le) hs]
  have hsum_deriv :
      HasDerivAt
        (fun t : ℝ ↦ ∑ n : Fin P.N,
          accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x t)).rrhLoc q n) u_k)
        (-P.α / P.d₀ * (1 + accessDist (mkPlanePoint x y) u_k / P.d₀) ^ (-P.α - 1) *
          ((y - u_k 1) / accessDist (mkPlanePoint x y) u_k)) y := by
    have hsplit :
        (fun t : ℝ ↦ ∑ n : Fin P.N,
          accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x t)).rrhLoc q n) u_k) =
        fun t : ℝ ↦
          (∑ n ∈ Finset.univ.erase m, accessPathLoss P (dep.rrhLoc q n) u_k) +
          accessPathLoss P (mkPlanePoint x t) u_k := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
      simp only [NetworkDeployment.updateRRH_rrhLoc_self]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [NetworkDeployment.updateRRH_rrhLoc_of_ne_rrh dep q (Finset.mem_erase.mp hn).1]
    rw [hsplit]
    exact (hasDerivAt_accessPathLoss_y P hne).const_add _
  have hinside :
      HasDerivAt
        (fun t : ℝ ↦ 1 +
          (gammaFactor P (dep.updateRRH q m (mkPlanePoint x t)) μ cellDomain traffic q u_k)⁻¹ *
          ∑ n : Fin P.N,
            accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x t)).rrhLoc q n) u_k)
        ((gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ *
          (-P.α / P.d₀ * (1 + accessDist (mkPlanePoint x y) u_k / P.d₀) ^ (-P.α - 1) *
            ((y - u_k 1) / accessDist (mkPlanePoint x y) u_k))) y := by
    have hcongr :
        (fun t : ℝ ↦ 1 +
          (gammaFactor P (dep.updateRRH q m (mkPlanePoint x t)) μ cellDomain traffic q u_k)⁻¹ *
          ∑ n : Fin P.N,
            accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x t)).rrhLoc q n) u_k) =
        fun t : ℝ ↦ 1 +
          (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ *
          ∑ n : Fin P.N,
            accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x t)).rrhLoc q n) u_k := by
      ext t
      rw [gammaFactor_updateRRH_same_cell]
    rw [hcongr]
    exact (hsum_deriv.const_mul _).const_add 1
  have hdep_eq : dep.updateRRH q m (mkPlanePoint x y) = dep := by
    rw [← hloc, NetworkDeployment.updateRRH_self]
  have hlog_pt : HasDerivAt Real.log
      (1 + (gammaFactor P (dep.updateRRH q m (mkPlanePoint x y)) μ cellDomain traffic q u_k)⁻¹ *
        ∑ n : Fin P.N,
          accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x y)).rrhLoc q n) u_k)⁻¹
      (1 + (gammaFactor P (dep.updateRRH q m (mkPlanePoint x y)) μ cellDomain traffic q u_k)⁻¹ *
        ∑ n : Fin P.N,
          accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x y)).rrhLoc q n) u_k) := by
    rw [hdep_eq]
    exact Real.hasDerivAt_log hsum_pos.ne'
  have hlog := HasDerivAt.comp (h₂ := Real.log)
    (h := fun t : ℝ ↦ 1 +
      (gammaFactor P (dep.updateRRH q m (mkPlanePoint x t)) μ cellDomain traffic q u_k)⁻¹ *
      ∑ n : Fin P.N,
        accessPathLoss P ((dep.updateRRH q m (mkPlanePoint x t)).rrhLoc q n) u_k)
    y hlog_pt hinside
  simp_rw [userAccessRate_def]
  refine hlog.congr_deriv ?_
  rw [hdep_eq]
  unfold a1Weight
  dsimp only
  rw [hloc]
  have hexp : -1 - P.α = -P.α - 1 := by ring
  rw [hexp]
  field_simp [hd_pos.ne', hsum_pos.ne']

/-- Coefficient $A_2$ (`eq. 20`). -/
def a2Coeff (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam_m : ℝ) : ℝ :=
  let j1 := j1Factor P dep q m R_bar
  let dbar := backhaulDist dep q m
  let expTerm := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)
  ((P.K : ℝ) * (P.ω / P.ωc) * lam_m * j1 * expTerm) /
    (P.η₂ * Real.sqrt (2 * P.backhaulSNR * (expTerm - 1))) *
    Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + j1 ^ 2 / 2)) *
    Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * j1) *
    (1 + dbar / P.d₀) ^ (P.α / 2)

theorem a2Coeff_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam_m : ℝ) :
    a2Coeff P dep q m R_bar lam_m =
      let j1 := j1Factor P dep q m R_bar
      let dbar := backhaulDist dep q m
      let expTerm := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)
      ((P.K : ℝ) * (P.ω / P.ωc) * lam_m * j1 * expTerm) /
        (P.η₂ * Real.sqrt (2 * P.backhaulSNR * (expTerm - 1))) *
        Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + j1 ^ 2 / 2)) *
        Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * j1) *
        (1 + dbar / P.d₀) ^ (P.α / 2) := by
  unfold a2Coeff
  rfl

/-- Coefficient $A_3$ (`eq. 21`). -/
def a3Coeff (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam_m : ℝ) : ℝ :=
  let j1 := j1Factor P dep q m R_bar
  let dbar := backhaulDist dep q m
  let expTerm := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)
  (lam_m * j1 * Real.sqrt (expTerm - 1)) / (P.η₂ * Real.sqrt (2 * P.backhaulSNR)) *
    Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + j1 ^ 2 / 2)) *
    Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * j1) *
    ((1 + dbar / P.d₀) ^ (P.α / 2 - 1) / dbar)

theorem a3Coeff_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam_m : ℝ) :
    a3Coeff P dep q m R_bar lam_m =
      let j1 := j1Factor P dep q m R_bar
      let dbar := backhaulDist dep q m
      let expTerm := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)
      (lam_m * j1 * Real.sqrt (expTerm - 1)) / (P.η₂ * Real.sqrt (2 * P.backhaulSNR)) *
        Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + j1 ^ 2 / 2)) *
        Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * j1) *
        ((1 + dbar / P.d₀) ^ (P.α / 2 - 1) / dbar) := by
  unfold a3Coeff
  rfl

/-- Corrected chain-rule coefficient $A_4$ (`eq. 22` with $\bar{R}_q$ in place of the
copy-paste typo). -/
def a4Coeff (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam : Fin P.N → ℝ) : ℝ :=
  let expTerm := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)
  ((P.K : ℝ) * (P.ω / P.ωc) * expTerm) /
    (P.η₂ * Real.sqrt (2 * P.backhaulSNR * (expTerm - 1))) *
    ∑ n ∈ Finset.univ.erase m,
      lam n * j1Factor P dep q n R_bar *
        Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + (j1Factor P dep q n R_bar) ^ 2 / 2)) *
        Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * j1Factor P dep q n R_bar) *
        (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2)

theorem a4Coeff_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam : Fin P.N → ℝ) :
    a4Coeff P dep q m R_bar lam =
      let expTerm := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar)
      ((P.K : ℝ) * (P.ω / P.ωc) * expTerm) /
        (P.η₂ * Real.sqrt (2 * P.backhaulSNR * (expTerm - 1))) *
        ∑ n ∈ Finset.univ.erase m,
          lam n * j1Factor P dep q n R_bar *
            Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + (j1Factor P dep q n R_bar) ^ 2 / 2)) *
            Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * j1Factor P dep q n R_bar) *
            (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2) := by
  unfold a4Coeff
  rfl

/-- Printed formula for $A_4$ in `main.tex` (`eq. 22`, lines 412–416), preserved for
comparison with the chain-rule coefficient `a4Coeff`. -/
def a4CoeffPrinted (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam : Fin P.N → ℝ) : ℝ :=
  let j1m := j1Factor P dep q m R_bar
  let misprintArg := Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + j1m ^ 2 / 2))
  let expTerm := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * misprintArg)
  ((P.K : ℝ) * (P.ω / P.ωc) * expTerm) /
    (P.η₂ * Real.sqrt (2 * P.backhaulSNR * (expTerm - 1))) *
    ∑ n ∈ Finset.univ.erase m,
      lam n * j1Factor P dep q n R_bar *
        Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + (j1Factor P dep q n R_bar) ^ 2 / 2)) *
        Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * j1Factor P dep q n R_bar) *
        (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2)

theorem a4CoeffPrinted_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (m : Fin P.N) (R_bar : ℝ) (lam : Fin P.N → ℝ) :
    a4CoeffPrinted P dep q m R_bar lam =
      let j1m := j1Factor P dep q m R_bar
      let misprintArg := Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + j1m ^ 2 / 2))
      let expTerm := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * misprintArg)
      ((P.K : ℝ) * (P.ω / P.ωc) * expTerm) /
        (P.η₂ * Real.sqrt (2 * P.backhaulSNR * (expTerm - 1))) *
        ∑ n ∈ Finset.univ.erase m,
          lam n * j1Factor P dep q n R_bar *
            Real.exp (-((P.η₁ ^ 2 / P.η₂ ^ 2) + (j1Factor P dep q n R_bar) ^ 2 / 2)) *
            Real.besselI 0 ((Real.sqrt 2 * P.η₁ / P.η₂) * j1Factor P dep q n R_bar) *
            (1 + backhaulDist dep q n / P.d₀) ^ (P.α / 2) := by
  unfold a4CoeffPrinted
  rfl

/-- Fixed-point stationarity equivalence for the $x_{qm}$ update (`Section IV.A`, `eq. 17`):
when $\alpha / d_0 \ne 0$ and the denominator $D_x \ne 0$, the Lagrangian stationarity condition
$\frac{\alpha}{d_0}\bigl((1 - A_2 - A_4) I_x + A_3(x_{qm} - \bar{x}_q)\bigr) = 0$ holds if and
only if $x_{qm}$ equals the weighted-average update formula (`eq. 17`). -/
theorem directLagrangian_stationary_x_iff (P : NetworkParams)
    (A2 A3 A4 Ix_num Ix_den x_qm x_bar_q : ℝ)
    (hden : (1 - A2 - A4) * Ix_den + A3 ≠ 0) :
    (P.α / P.d₀) * ((1 - A2 - A4) * (x_qm * Ix_den - Ix_num) + A3 * (x_qm - x_bar_q)) = 0 ↔
      x_qm = ((1 - A2 - A4) * Ix_num + A3 * x_bar_q) / ((1 - A2 - A4) * Ix_den + A3) := by
  have hpre : P.α / P.d₀ ≠ 0 := div_ne_zero P.hα.ne' P.hd₀.ne'
  simp only [mul_eq_zero, hpre, false_or]
  rw [eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Fixed-point stationarity equivalence for the $y_{qm}$ update (`Section IV.A`, `eq. 18`). -/
theorem directLagrangian_stationary_y_iff (P : NetworkParams)
    (A2 A3 A4 Iy_num Iy_den y_qm y_bar_q : ℝ)
    (hden : (1 - A2 - A4) * Iy_den + A3 ≠ 0) :
    (P.α / P.d₀) * ((1 - A2 - A4) * (y_qm * Iy_den - Iy_num) + A3 * (y_qm - y_bar_q)) = 0 ↔
      y_qm = ((1 - A2 - A4) * Iy_num + A3 * y_bar_q) / ((1 - A2 - A4) * Iy_den + A3) :=
  directLagrangian_stationary_x_iff P A2 A3 A4 Iy_num Iy_den y_qm y_bar_q hden

/-- Distance-based backhaul outage equivalence (`Section IV.B`, `eq. 25b`): when $\bar{R}_q > 0$
and $\bar{d}_{\mathrm{out}} > 0$ is calibrated so that a link at distance
$\bar{d}_{\mathrm{out}}$ achieves outage probability $\epsilon$, any RRH link at distance
$\bar{d}_{qn}$ satisfies $P_{qn} \le \epsilon$ if and only if
$\bar{d}_{qn} / \bar{d}_{\mathrm{out}} \le 1$. -/
theorem backhaulOutageProb_le_iff_dist_le (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar d_out : ℝ} (hR : 0 < R_bar) (hd_out : 0 < d_out)
    (hcal : 1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
      (Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d_out)) *
        (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1))) / P.η₂) = P.ε) :
    backhaulOutageProb P dep q n R_bar ≤ P.ε ↔ backhaulDist dep q n / d_out ≤ 1 := by
  rw [div_le_one hd_out, ← hcal, backhaulOutageProb_def, backhaulThreshold_def,
    backhaulPathLoss_def]
  set a : ℝ := Real.sqrt 2 * P.η₁ / P.η₂
  set c : ℝ := Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by
    have hK : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
    positivity [P.hω, P.hωc, hR]))
  let b1 : ℝ :=
    Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α (backhaulDist dep q n))) * c)) / P.η₂
  let b2 : ℝ :=
    Real.sqrt (2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d_out)) * c)) / P.η₂
  have hb1 : 0 ≤ b1 := div_nonneg (Real.sqrt_nonneg _) P.hη₂.le
  have hb2 : 0 ≤ b2 := div_nonneg (Real.sqrt_nonneg _) P.hη₂.le
  change 1 - Real.marcumQOne a b1 ≤ 1 - Real.marcumQOne a b2 ↔ backhaulDist dep q n ≤ d_out
  rw [sub_le_sub_iff_left, (Real.strictAntiOn_marcumQOne a).le_iff_ge hb2 hb1]
  have hb_iff : b1 ≤ b2 ↔ backhaulDist dep q n ≤ d_out := by
    dsimp [b1, b2]
    have h1 : 0 < P.backhaulSNR * pathLoss P.d₀ P.α (backhaulDist dep q n) :=
      mul_pos P.backhaulSNR_pos (pathLoss_pos P.hd₀ (backhaulDist_nonneg dep q n))
    have h2 : 0 < P.backhaulSNR * pathLoss P.d₀ P.α d_out :=
      mul_pos P.backhaulSNR_pos (pathLoss_pos P.hd₀ hd_out.le)
    have hnonneg2 : 0 ≤ 2 * ((1 / (P.backhaulSNR * pathLoss P.d₀ P.α d_out)) * c) :=
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) hc.le)
    rw [div_le_div_iff_of_pos_right P.hη₂, Real.sqrt_le_sqrt_iff hnonneg2]
    constructor
    · intro h
      have hdiv : 1 / (P.backhaulSNR * pathLoss P.d₀ P.α (backhaulDist dep q n)) ≤
          1 / (P.backhaulSNR * pathLoss P.d₀ P.α d_out) := by nlinarith
      rw [one_div_le_one_div h1 h2] at hdiv
      have hpl : pathLoss P.d₀ P.α d_out ≤ pathLoss P.d₀ P.α (backhaulDist dep q n) :=
        le_of_mul_le_mul_left hdiv P.backhaulSNR_pos
      exact ((pathLoss_strictAntiOn P.hd₀ P.hα).le_iff_ge
        hd_out.le (backhaulDist_nonneg dep q n)).mp hpl
    · intro hd
      have hpl : pathLoss P.d₀ P.α d_out ≤ pathLoss P.d₀ P.α (backhaulDist dep q n) :=
        ((pathLoss_strictAntiOn P.hd₀ P.hα).le_iff_ge
          hd_out.le (backhaulDist_nonneg dep q n)).mpr hd
      have hmul : P.backhaulSNR * pathLoss P.d₀ P.α d_out ≤
          P.backhaulSNR * pathLoss P.d₀ P.α (backhaulDist dep q n) :=
        mul_le_mul_of_nonneg_left hpl P.backhaulSNR_pos.le
      have hdiv : 1 / (P.backhaulSNR * pathLoss P.d₀ P.α (backhaulDist dep q n)) ≤
          1 / (P.backhaulSNR * pathLoss P.d₀ P.α d_out) :=
        (one_div_le_one_div h1 h2).mpr hmul
      nlinarith
  exact hb_iff

/-- Distance-constrained Lagrangian (`Section IV.B`, `eqs. 25a–25b`):
$\mathcal{L}_{\mathrm{dist}}(\mathbf{x}, \mathbf{y}, \bm{\lambda}) = -\bar{R}_q +
\sum_{n=1}^N \lambda_n (\bar{d}_{qn} / \bar{d}_{\mathrm{out}} - 1)$. -/
def distLagrangian (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (R_bar d_out : ℝ) (lam : Fin P.N → ℝ) : ℝ :=
  -R_bar + ∑ n : Fin P.N, lam n * (backhaulDist dep q n / d_out - 1)

theorem distLagrangian_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (R_bar d_out : ℝ) (lam : Fin P.N → ℝ) :
    distLagrangian P dep q R_bar d_out lam =
      -R_bar + ∑ n : Fin P.N, lam n * (backhaulDist dep q n / d_out - 1) := by
  unfold distLagrangian
  rfl

/-- Fixed-point stationarity equivalence for the distance-based $x_{qm}$ update
(`Section IV.B`, `eq. 26`). -/
theorem distLagrangian_stationary_x_iff (P : NetworkParams)
    (Ix_num Ix_den x_qm x_bar_q lam_m d_out dbar_qm : ℝ)
    (hden : (P.α / P.d₀) * Ix_den + lam_m / (d_out * dbar_qm) ≠ 0) :
    (P.α / P.d₀) * (x_qm * Ix_den - Ix_num) +
      (lam_m / (d_out * dbar_qm)) * (x_qm - x_bar_q) = 0 ↔
      x_qm = ((P.α / P.d₀) * Ix_num + (lam_m / (d_out * dbar_qm)) * x_bar_q) /
        ((P.α / P.d₀) * Ix_den + lam_m / (d_out * dbar_qm)) := by
  rw [eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Fixed-point stationarity equivalence for the distance-based $y_{qm}$ update
(`Section IV.B`, `eq. 27`). -/
theorem distLagrangian_stationary_y_iff (P : NetworkParams)
    (Iy_num Iy_den y_qm y_bar_q lam_m d_out dbar_qm : ℝ)
    (hden : (P.α / P.d₀) * Iy_den + lam_m / (d_out * dbar_qm) ≠ 0) :
    (P.α / P.d₀) * (y_qm * Iy_den - Iy_num) +
      (lam_m / (d_out * dbar_qm)) * (y_qm - y_bar_q) = 0 ↔
      y_qm = ((P.α / P.d₀) * Iy_num + (lam_m / (d_out * dbar_qm)) * y_bar_q) /
        ((P.α / P.d₀) * Iy_den + lam_m / (d_out * dbar_qm)) :=
  distLagrangian_stationary_x_iff P Iy_num Iy_den y_qm y_bar_q lam_m d_out dbar_qm hden

/-- Concrete non-degenerate intended-domain network parameters ($Q = 2$ cells, $N = 2$ RRHs/cell,
$M = 3$ antennas/RRH, $K = 2$ users/cell, $NM = 6 > 2$). -/
@[expose] def sampleNetworkParams : NetworkParams where
  Q := 2
  N := 2
  M := 3
  K := 2
  hQ := by norm_num
  hN := by norm_num
  hM := by norm_num
  hK := by norm_num
  hNMK := by norm_num
  d₀ := 1
  α := 4
  hd₀ := by norm_num
  hα := by norm_num
  p := 1
  σzSq := 1
  hp := by norm_num
  hσzSq := by norm_num
  pc := 10
  σSq := 1
  hpc := by norm_num
  hσSq := by norm_num
  η₁ := 2
  η₂ := 1
  hη₁ := by norm_num
  hη₂ := by norm_num
  ω := 1
  ωc := 4
  ε := 1 / 5
  hω := by norm_num
  hωc := by norm_num
  hε_pos := by norm_num
  hε_lt := by norm_num

/-- Concrete non-degenerate 2-cell deployment with distinct CU and RRH coordinates. -/
@[expose] def sampleNetworkDeployment :
    NetworkDeployment sampleNetworkParams.Q sampleNetworkParams.N where
  cuLoc q := if q.val = 0 then mkPlanePoint 0 0 else mkPlanePoint 1000 0
  rrhLoc q n :=
    if q.val = 0 then
      if n.val = 0 then mkPlanePoint 100 50 else mkPlanePoint (-100) (-50)
    else
      if n.val = 0 then mkPlanePoint 1100 50 else mkPlanePoint 900 (-50)

/-- Joint non-vacuity sanity check: on `sampleNetworkParams` and `sampleNetworkDeployment`, the
backhaul SNR, Rician $K$-factor, backhaul path loss, and backhaul outage probability are all
strictly positive and well-behaved. -/
theorem sampleNetwork_joint_nonvacuity :
    let q0 : Fin sampleNetworkParams.Q := ⟨0, sampleNetworkParams.hQ⟩
    let n0 : Fin sampleNetworkParams.N := ⟨0, sampleNetworkParams.hN⟩
    0 < sampleNetworkParams.backhaulSNR ∧
      0 < sampleNetworkParams.ricianKFactor ∧
      0 < backhaulPathLoss sampleNetworkParams sampleNetworkDeployment q0 n0 ∧
      0 ≤ backhaulOutageProb sampleNetworkParams sampleNetworkDeployment q0 n0 1 ∧
      backhaulOutageProb sampleNetworkParams sampleNetworkDeployment q0 n0 1 ≤ 1 := by
  intro q0 n0
  refine ⟨sampleNetworkParams.backhaulSNR_pos, ?_,
    backhaulPathLoss_pos sampleNetworkParams sampleNetworkDeployment q0 n0,
    backhaulOutageProb_nonneg _ _ _ _ _, backhaulOutageProb_le_one _ _ _ _ _⟩
  rw [NetworkParams.ricianKFactor_def]
  have hη₂ : 0 < sampleNetworkParams.η₂ := sampleNetworkParams.hη₂
  have hη₁ : 0 < sampleNetworkParams.η₁ := by
    have : sampleNetworkParams.η₁ = 2 := rfl
    linarith
  positivity

end Papers.arxiv_2102_02970
