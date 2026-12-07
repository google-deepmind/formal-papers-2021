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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2102_02970.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# System Model, Zero-Forcing Beamforming, and Access Spectral Efficiency

Formalizes Section II (``) and Sections III.A–B (``)
of Ammar et al. (`arXiv:2102.02970v2`), building on `Defs` with path-loss monotonicity and spatial
derivatives, zero-forcing beamforming (ZF-BF) intra-cluster interference cancellation, hotspot
traffic probability density, and access channel spectral efficiency lower bound.

## Main declarations

* `pathLoss_le_one`, `pathLoss_strictAntiOn`, `hasDerivAt_pathLoss`,
  `hasDerivAt_accessPathLoss_x`, `hasDerivAt_accessPathLoss_y`: monotonicity and distance/coordinate
  derivatives of the large-scale path-loss law $(1 + d / d_0)^{-\alpha}$.
* `zfPrecoder`, `zfPrecoderCoeff`, `zfPrecoderCoeff_sq`, `zfPrecoder_expected_trace_eq`,
  `zfPrecoder_conjTranspose_mul`, `zfPrecoder_intraCluster_cancellation`: zero-forcing beamforming
  precoder $\mathbf{W}_q = \mathbf{H}_q (\mathbf{H}_q^H \mathbf{H}_q)^{-1} \bm{\mu}_q$, average
  power normalization coefficient $\mu_{qk}$ satisfying $\sum_{k=1}^K \mu_{qk}^2 v_k = p$, and
  proof that $\mathbf{H}_q^H \mathbf{W}_q = \mathrm{diag}(\mu_q)$.
* `desiredAccessSignal`, `intraClusterInterference`, `interClusterInterference`,
  `receivedAccessSignal`, `intraClusterInterference_zfPrecoder_eq_zero`,
  `receivedAccessSignal_zfPrecoder_eq`: downlink access received signal decomposition and
  intra-cluster interference cancellation.
* `trafficPDF`, `trafficPDF_def`, `trafficPDF_nonneg`, `trafficPDF_pos`, `continuous_trafficPDF`:
  mixture traffic probability density combining uniform background traffic and isotropic Gaussian
  hotspots.
* `largeScaleDiagMatrix`, `trace_largeScaleDiagMatrix`, `xiTerm`, `iciTermEmpirical`,
  `iciTermEmpirical_nonneg`, `iciTerm`, `gammaFactor`, `userAccessRate`, `cellAvgAccessRate`,
  `gammaFactor_pos`, `userAccessRate_nonneg`, `gammaFactor_updateRRH_same_cell`: diagonal
  large-scale fading matrix $\mathbf{D}_{q, u_k}$, its trace $\xi(q, u_k)$, empirical and
  traffic-averaged inter-cell interference, effective inverse SINR factor
  $\gamma_k(\mathbf{x}_{-q}, \mathbf{y}_{-q})$, user access spectral efficiency lower bound
  $R_{qk}^{(a)}$, and cell-averaged access rate.

## Source correspondence

* `main.tex` (`arXiv:2102.02970v2`):
  - Section II.A–B (``, eqs. 1–3): `largeScaleDiagMatrix`,
    `desiredAccessSignal`, `intraClusterInterference`, `interClusterInterference`,
    `receivedAccessSignal`, `zfPrecoder`, `zfPrecoderCoeff`, `zfPrecoderCoeff_sq`,
    `zfPrecoder_expected_trace_eq`, `zfPrecoder_conjTranspose_mul`,
    `zfPrecoder_intraCluster_cancellation`.
  - Section III.A (``, eq. 5): `trafficPDF`, `trafficPDF_nonneg`,
    `trafficPDF_pos`, `continuous_trafficPDF`.
  - Section III.B–C (eqs. 6–10, 12): `intraClusterInterference_zfPrecoder_eq_zero`,
    `receivedAccessSignal_zfPrecoder_eq`, `trace_largeScaleDiagMatrix`, `xiTerm`,
    `iciTermEmpirical`, `iciTermEmpirical_nonneg`, `iciTerm`, `gammaFactor`, `userAccessRate`,
    `cellAvgAccessRate`, `gammaFactor_pos`, `userAccessRate_nonneg`,
    `gammaFactor_updateRRH_same_cell`.

## Formalization notes

* In `main.tex` line 101, the per-RRH precoding vector ${\bf w}_{qnk}$ is printed as lying in
  $\mathbb{C}^N$ instead of $\mathbb{C}^M$, whereas line 95 and the concatenated column
  ${\bf v}_{qk} \in \mathbb{C}^{NM}$ require ${\bf w}_{qnk} \in \mathbb{C}^M$. Here
  $\mathbf{W}_q$ is typed directly on `Matrix (Fin (N * M)) (Fin K) ℂ`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2102_02970

theorem pathLoss_le_one {d₀ α d : ℝ} (hd₀ : 0 < d₀) (hα : 0 ≤ α) (hd : 0 ≤ d) :
    pathLoss d₀ α d ≤ 1 := by
  rw [pathLoss_def]
  have hbase : 1 ≤ 1 + d / d₀ := by linarith [div_nonneg hd hd₀.le]
  calc (1 + d / d₀) ^ (-α)
      ≤ (1 + d / d₀) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    _ = 1 := Real.rpow_zero _

/-- For `0 < d₀` and `0 < α`, `pathLoss d₀ α` is strictly antitone on `[0, ∞)`. -/
theorem pathLoss_strictAntiOn {d₀ α : ℝ} (hd₀ : 0 < d₀) (hα : 0 < α) :
    StrictAntiOn (pathLoss d₀ α) (Ici 0) := by
  intro d₁ hd₁ d₂ _ hlt
  rw [pathLoss_def, pathLoss_def]
  have hb1 : 0 < 1 + d₁ / d₀ := by linarith [div_nonneg hd₁ hd₀.le]
  have hb2 : 1 + d₁ / d₀ < 1 + d₂ / d₀ := by gcongr
  exact Real.rpow_lt_rpow_of_neg hb1 hb2 (by linarith)

/-- Derivative of `pathLoss d₀ α` with respect to distance `d ≥ 0`. -/
theorem hasDerivAt_pathLoss {d₀ α d : ℝ} (hd₀ : 0 < d₀) (hd : 0 ≤ d) :
    HasDerivAt (pathLoss d₀ α) (-α / d₀ * (1 + d / d₀) ^ (-α - 1)) d := by
  have hbase : 0 < 1 + d / d₀ := by linarith [div_nonneg hd hd₀.le]
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / d₀) (1 / d₀) d := by
    simpa using ((hasDerivAt_id d).div_const d₀).const_add 1
  have hrpow :
      HasDerivAt (fun t : ℝ ↦ (1 + t / d₀) ^ (-α))
        (-α * (1 + d / d₀) ^ (-α - 1) * (1 / d₀)) d :=
    HasDerivAt.comp (h₂ := fun y : ℝ ↦ y ^ (-α)) (h := fun t : ℝ ↦ 1 + t / d₀) d
      (Real.hasDerivAt_rpow_const (Or.inl hbase.ne')) hlin
  have heq : pathLoss d₀ α = fun t : ℝ ↦ (1 + t / d₀) ^ (-α) := funext (pathLoss_def d₀ α)
  rw [heq]
  refine hrpow.congr_deriv ?_
  ring

/-- Partial derivative of `x ↦ accessPathLoss P (mkPlanePoint x y) u` when `(x, y) ≠ u`. -/
theorem hasDerivAt_accessPathLoss_x (P : NetworkParams) {x y : ℝ} {u : PlanePoint}
    (hne : mkPlanePoint x y ≠ u) :
    HasDerivAt (fun t : ℝ ↦ accessPathLoss P (mkPlanePoint t y) u)
      (-P.α / P.d₀ * (1 + accessDist (mkPlanePoint x y) u / P.d₀) ^ (-P.α - 1) *
        ((x - u 0) / accessDist (mkPlanePoint x y) u)) x := by
  have hd_pos : 0 < accessDist (mkPlanePoint x y) u := by
    rw [accessDist_def]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq_pos : 0 < (x - u 0) ^ 2 + (y - u 1) ^ 2 := by
    rw [accessDist_def, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero,
      mkPlanePoint_apply_one] at hd_pos
    exact Real.sqrt_pos.mp hd_pos
  have hpoly : HasDerivAt (fun t : ℝ ↦ (t - u 0) ^ 2 + (y - u 1) ^ 2) (2 * (x - u 0)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - u 0) 1 x := (hasDerivAt_id x).sub_const (u 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - u 0) ^ 2) (2 * (x - u 0)) x := by
      have hm : HasDerivAt (fun t : ℝ ↦ (t - u 0) * (t - u 0))
          (1 * (x - u 0) + (x - u 0) * 1) x := h1.mul h1
      simpa [sq] using hm.congr_deriv (by ring)
    exact h2.add_const _
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t - u 0) ^ 2 + (y - u 1) ^ 2))
      ((x - u 0) / accessDist (mkPlanePoint x y) u) x := by
    have hs := (Real.hasDerivAt_sqrt hsq_pos.ne').comp x hpoly
    refine hs.congr_deriv ?_
    have hdist : Real.sqrt ((x - u 0) ^ 2 + (y - u 1) ^ 2) = accessDist (mkPlanePoint x y) u := by
      rw [accessDist_def, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero, mkPlanePoint_apply_one]
    rw [hdist]
    field_simp [hd_pos.ne']
  have hd_eq : (fun t : ℝ ↦ accessDist (mkPlanePoint t y) u) =
      fun t : ℝ ↦ Real.sqrt ((t - u 0) ^ 2 + (y - u 1) ^ 2) := by
    ext t
    rw [accessDist_def, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero, mkPlanePoint_apply_one]
  have hd_deriv : HasDerivAt (fun t : ℝ ↦ accessDist (mkPlanePoint t y) u)
      ((x - u 0) / accessDist (mkPlanePoint x y) u) x :=
    hd_eq ▸ hsqrt
  have hcomp :
      HasDerivAt (fun t : ℝ ↦ pathLoss P.d₀ P.α (accessDist (mkPlanePoint t y) u))
        (-P.α / P.d₀ * (1 + accessDist (mkPlanePoint x y) u / P.d₀) ^ (-P.α - 1) *
          ((x - u 0) / accessDist (mkPlanePoint x y) u)) x :=
    HasDerivAt.comp (h₂ := pathLoss P.d₀ P.α)
      (h := fun t : ℝ ↦ accessDist (mkPlanePoint t y) u) x
      (hasDerivAt_pathLoss (α := P.α) P.hd₀ hd_pos.le) hd_deriv
  simpa only [accessPathLoss_def] using hcomp

/-- Partial derivative of `y ↦ accessPathLoss P (mkPlanePoint x y) u` when `(x, y) ≠ u`. -/
theorem hasDerivAt_accessPathLoss_y (P : NetworkParams) {x y : ℝ} {u : PlanePoint}
    (hne : mkPlanePoint x y ≠ u) :
    HasDerivAt (fun t : ℝ ↦ accessPathLoss P (mkPlanePoint x t) u)
      (-P.α / P.d₀ * (1 + accessDist (mkPlanePoint x y) u / P.d₀) ^ (-P.α - 1) *
        ((y - u 1) / accessDist (mkPlanePoint x y) u)) y := by
  have hd_pos : 0 < accessDist (mkPlanePoint x y) u := by
    rw [accessDist_def]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq_pos : 0 < (x - u 0) ^ 2 + (y - u 1) ^ 2 := by
    rw [accessDist_def, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero,
      mkPlanePoint_apply_one] at hd_pos
    exact Real.sqrt_pos.mp hd_pos
  have hpoly : HasDerivAt (fun t : ℝ ↦ (x - u 0) ^ 2 + (t - u 1) ^ 2) (2 * (y - u 1)) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - u 1) 1 y := (hasDerivAt_id y).sub_const (u 1)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - u 1) ^ 2) (2 * (y - u 1)) y := by
      have hm : HasDerivAt (fun t : ℝ ↦ (t - u 1) * (t - u 1))
          (1 * (y - u 1) + (y - u 1) * 1) y := h1.mul h1
      simpa [sq] using hm.congr_deriv (by ring)
    exact h2.const_add _
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((x - u 0) ^ 2 + (t - u 1) ^ 2))
      ((y - u 1) / accessDist (mkPlanePoint x y) u) y := by
    have hs := (Real.hasDerivAt_sqrt hsq_pos.ne').comp y hpoly
    refine hs.congr_deriv ?_
    have hdist : Real.sqrt ((x - u 0) ^ 2 + (y - u 1) ^ 2) = accessDist (mkPlanePoint x y) u := by
      rw [accessDist_def, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero, mkPlanePoint_apply_one]
    rw [hdist]
    field_simp [hd_pos.ne']
  have hd_eq : (fun t : ℝ ↦ accessDist (mkPlanePoint x t) u) =
      fun t : ℝ ↦ Real.sqrt ((x - u 0) ^ 2 + (t - u 1) ^ 2) := by
    ext t
    rw [accessDist_def, planePoint_dist_eq_sqrt, mkPlanePoint_apply_zero, mkPlanePoint_apply_one]
  have hd_deriv : HasDerivAt (fun t : ℝ ↦ accessDist (mkPlanePoint x t) u)
      ((y - u 1) / accessDist (mkPlanePoint x y) u) y :=
    hd_eq ▸ hsqrt
  have hcomp :
      HasDerivAt (fun t : ℝ ↦ pathLoss P.d₀ P.α (accessDist (mkPlanePoint x t) u))
        (-P.α / P.d₀ * (1 + accessDist (mkPlanePoint x y) u / P.d₀) ^ (-P.α - 1) *
          ((y - u 1) / accessDist (mkPlanePoint x y) u)) y :=
    HasDerivAt.comp (h₂ := pathLoss P.d₀ P.α)
      (h := fun t : ℝ ↦ accessDist (mkPlanePoint x t) u) y
      (hasDerivAt_pathLoss (α := P.α) P.hd₀ hd_pos.le) hd_deriv
  simpa only [accessPathLoss_def] using hcomp

/-- Zero-forcing beamforming (ZF-BF) precoding matrix
$\mathbf{W}_q = \mathbf{H}_q (\mathbf{H}_q^H \mathbf{H}_q)^{-1} \bm{\mu}_q$ (`eq. 2`). -/
def zfPrecoder {m k : ℕ} (H : Matrix (Fin m) (Fin k) ℂ) (μ : Fin k → ℂ) :
    Matrix (Fin m) (Fin k) ℂ :=
  H * (Hᴴ * H)⁻¹ * Matrix.diagonal μ

/-- Effective channel-precoder product $\mathbf{H}_q^H \mathbf{W}_q = \mathrm{diag}(\mu_q)$ when
$\mathbf{H}_q^H \mathbf{H}_q$ is nonsingular. -/
theorem zfPrecoder_conjTranspose_mul {m k : ℕ} (H : Matrix (Fin m) (Fin k) ℂ) (μ : Fin k → ℂ)
    (hGram : IsUnit (Hᴴ * H).det) :
    Hᴴ * zfPrecoder H μ = Matrix.diagonal μ := by
  unfold zfPrecoder
  calc Hᴴ * (H * (Hᴴ * H)⁻¹ * Matrix.diagonal μ)
      = ((Hᴴ * H) * (Hᴴ * H)⁻¹) * Matrix.diagonal μ := by simp [Matrix.mul_assoc]
    _ = 1 * Matrix.diagonal μ := by rw [Matrix.mul_nonsing_inv _ hGram]
    _ = Matrix.diagonal μ := one_mul _

/-- Complete intra-cluster interference cancellation (`Section III.B`, line 158):
$(\mathbf{H}_q^H \mathbf{W}_q)_{k, k'} = 0$ for $k' \ne k$, while the desired signal gain is
$(\mathbf{H}_q^H \mathbf{W}_q)_{k, k} = \mu_{qk}$. -/
theorem zfPrecoder_intraCluster_cancellation {m k : ℕ} (H : Matrix (Fin m) (Fin k) ℂ)
    (μ : Fin k → ℂ) (hGram : IsUnit (Hᴴ * H).det) (i j : Fin k) :
    (Hᴴ * zfPrecoder H μ) i j = if i = j then μ i else 0 := by
  rw [zfPrecoder_conjTranspose_mul H μ hGram, Matrix.diagonal_apply]

/-- ZF-BF average power normalization coefficient
$\mu_{qk} = \sqrt{p K^{-1} \mathbb{E}\{\|\tilde{\mathbf{v}}_{qk}\|^2\}^{-1}}$ (`eq. 3`). -/
def zfPrecoderCoeff (p : ℝ) (K : ℕ) (expectedNormSq : ℝ) : ℝ :=
  Real.sqrt (p * (K : ℝ)⁻¹ * expectedNormSq⁻¹)

/-- Squared ZF-BF power normalization coefficient $\mu_{qk}^2 = p / (K v)$ for $p \ge 0$,
$K > 0$, and $v > 0$. -/
theorem zfPrecoderCoeff_sq {p : ℝ} (hp : 0 ≤ p) {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : 0 < v) :
    (zfPrecoderCoeff p K v) ^ 2 = p / ((K : ℝ) * v) := by
  unfold zfPrecoderCoeff
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnonneg : 0 ≤ p * (K : ℝ)⁻¹ * v⁻¹ := by positivity
  rw [Real.sq_sqrt hnonneg]
  field_simp [hK'.ne', hv.ne']

/-- Average total cell transmit power constraint
$\mathbb{E}\{\mathrm{tr}\{\mathbf{W}_q \mathbf{W}_q^H\}\} = \sum_{k=1}^K \mu_{qk}^2 v_k = p$
(`Section II.B`, eq. 3). -/
theorem zfPrecoder_expected_trace_eq {p : ℝ} (hp : 0 ≤ p) {K : ℕ} (hK : 0 < K)
    (v : Fin K → ℝ) (hv : ∀ k : Fin K, 0 < v k) :
    ∑ k : Fin K, (zfPrecoderCoeff p K (v k)) ^ 2 * v k = p := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hterm : ∀ k : Fin K, (zfPrecoderCoeff p K (v k)) ^ 2 * v k = p / (K : ℝ) := by
    intro k
    rw [zfPrecoderCoeff_sq hp hK (hv k)]
    field_simp [hK'.ne', (hv k).ne']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ p hK'.ne'

/-- Desired downlink access signal component $(\mathbf{H}_{qq}^H \mathbf{W}_q)_{k,k} s_{qk}$
for user $k$ in cell $q$ (`eq. 1`). -/
def desiredAccessSignal {Q N M K : ℕ}
    (H_cross : Fin Q → Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (W : Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (s : Fin Q → Fin K → ℂ) (q : Fin Q) (k : Fin K) : ℂ :=
  ((H_cross q q)ᴴ * W q) k k * s q k

/-- Intra-cluster interference $\sum_{k' \ne k} (\mathbf{H}_{qq}^H \mathbf{W}_q)_{k,k'} s_{qk'}$
experienced by user $k$ in cell $q$ (`eq. 1`). -/
def intraClusterInterference {Q N M K : ℕ}
    (H_cross : Fin Q → Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (W : Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (s : Fin Q → Fin K → ℂ) (q : Fin Q) (k : Fin K) : ℂ :=
  ∑ k' ∈ Finset.univ.erase k, ((H_cross q q)ᴴ * W q) k k' * s q k'

/-- Inter-cluster interference
$\sum_{q' \ne q} \sum_{k'=1}^K (\mathbf{H}_{q'q}^H \mathbf{W}_{q'})_{k,k'} s_{q'k'}$
experienced by user $k$ in cell $q$ (`eq. 1`). -/
def interClusterInterference {Q N M K : ℕ}
    (H_cross : Fin Q → Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (W : Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (s : Fin Q → Fin K → ℂ) (q : Fin Q) (k : Fin K) : ℂ :=
  ∑ q' ∈ Finset.univ.erase q, ∑ k' : Fin K, ((H_cross q' q)ᴴ * W q') k k' * s q' k'

/-- Total received downlink access signal $r_{qk}$ at user $k$ in cell $q$ decomposed into
desired signal, intra-cluster interference, inter-cluster interference, and AWGN (`eq. 1`). -/
def receivedAccessSignal {Q N M K : ℕ}
    (H_cross : Fin Q → Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (W : Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (s : Fin Q → Fin K → ℂ) (z : Fin Q → Fin K → ℂ) (q : Fin Q) (k : Fin K) : ℂ :=
  desiredAccessSignal H_cross W s q k + intraClusterInterference H_cross W s q k +
    interClusterInterference H_cross W s q k + z q k

/-- Under ZF-BF precoding in cell $q$, intra-cluster interference vanishes identically
(`Section III.B`, line 158). -/
theorem intraClusterInterference_zfPrecoder_eq_zero {Q N M K : ℕ}
    (H_cross : Fin Q → Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (W : Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (s : Fin Q → Fin K → ℂ) (μ : Fin K → ℂ) (q : Fin Q) (k : Fin K)
    (hW : W q = zfPrecoder (H_cross q q) μ)
    (hGram : IsUnit ((H_cross q q)ᴴ * H_cross q q).det) :
    intraClusterInterference H_cross W s q k = 0 := by
  unfold intraClusterInterference
  refine Finset.sum_eq_zero fun k' hk' ↦ ?_
  have hne : k ≠ k' := (Finset.mem_erase.mp hk').1.symm
  rw [hW, zfPrecoder_intraCluster_cancellation (H_cross q q) μ hGram k k',
    ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]

/-- Under ZF-BF precoding in cell $q$, the received access signal reduces to desired signal
plus inter-cluster interference and AWGN (`Section III.B`, line 158). -/
theorem receivedAccessSignal_zfPrecoder_eq {Q N M K : ℕ}
    (H_cross : Fin Q → Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (W : Fin Q → Matrix (Fin (N * M)) (Fin K) ℂ)
    (s : Fin Q → Fin K → ℂ) (z : Fin Q → Fin K → ℂ) (μ : Fin K → ℂ) (q : Fin Q) (k : Fin K)
    (hW : W q = zfPrecoder (H_cross q q) μ)
    (hGram : IsUnit ((H_cross q q)ᴴ * H_cross q q).det) :
    receivedAccessSignal H_cross W s z q k =
      μ k * s q k + interClusterInterference H_cross W s q k + z q k := by
  unfold receivedAccessSignal
  rw [intraClusterInterference_zfPrecoder_eq_zero H_cross W s μ q k hW hGram, add_zero]
  unfold desiredAccessSignal
  rw [hW, zfPrecoder_intraCluster_cancellation (H_cross q q) μ hGram k k]
  simp

/-- Cell traffic probability density function $f_q(\tilde{x}, \tilde{y})$ (`eq. 5`). -/
def trafficPDF (cfg : HotspotConfig) (u : PlanePoint) : ℝ :=
  cfg.normConst *
    (cfg.P₀ * (1 / cfg.cellArea) +
      (1 - cfg.P₀) *
        (1 / ((cfg.Nh : ℝ) * 2 * Real.pi * cfg.σh ^ 2) *
          ∑ i : Fin cfg.Nh, Real.exp (-‖u - cfg.centers i‖ ^ 2 / (2 * cfg.σh ^ 2))))

theorem trafficPDF_def (cfg : HotspotConfig) (u : PlanePoint) :
    trafficPDF cfg u =
      cfg.normConst *
        (cfg.P₀ * (1 / cfg.cellArea) +
          (1 - cfg.P₀) *
            (1 / ((cfg.Nh : ℝ) * 2 * Real.pi * cfg.σh ^ 2) *
              ∑ i : Fin cfg.Nh, Real.exp (-‖u - cfg.centers i‖ ^ 2 / (2 * cfg.σh ^ 2)))) := by
  unfold trafficPDF
  rfl

theorem trafficPDF_nonneg (cfg : HotspotConfig) (u : PlanePoint) : 0 ≤ trafficPDF cfg u := by
  unfold trafficPDF
  have h1 : 0 ≤ cfg.P₀ * (1 / cfg.cellArea) := by positivity [cfg.hP₀_nonneg, cfg.hArea]
  have h2 : 0 ≤ 1 - cfg.P₀ := sub_nonneg.mpr cfg.hP₀_le
  have h3 : 0 < (cfg.Nh : ℝ) * 2 * Real.pi * cfg.σh ^ 2 := by
    have : (0 : ℝ) < cfg.Nh := Nat.cast_pos.mpr cfg.hNh
    positivity [Real.pi_pos, cfg.hσh]
  have hsum : 0 ≤ ∑ i : Fin cfg.Nh, Real.exp (-‖u - cfg.centers i‖ ^ 2 / (2 * cfg.σh ^ 2)) :=
    Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  exact mul_nonneg cfg.hNorm.le (add_nonneg h1 (mul_nonneg h2 (mul_nonneg (by positivity) hsum)))

theorem trafficPDF_pos (cfg : HotspotConfig) (u : PlanePoint) : 0 < trafficPDF cfg u := by
  unfold trafficPDF
  have h1 : 0 < 1 / cfg.cellArea := by positivity [cfg.hArea]
  have h3 : 0 < (cfg.Nh : ℝ) * 2 * Real.pi * cfg.σh ^ 2 := by
    have : (0 : ℝ) < cfg.Nh := Nat.cast_pos.mpr cfg.hNh
    positivity [Real.pi_pos, cfg.hσh]
  have hne : (Finset.univ : Finset (Fin cfg.Nh)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp cfg.hNh)
  have hsum : 0 < ∑ i : Fin cfg.Nh, Real.exp (-‖u - cfg.centers i‖ ^ 2 / (2 * cfg.σh ^ 2)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
  have h2 : 0 < 1 / ((cfg.Nh : ℝ) * 2 * Real.pi * cfg.σh ^ 2) *
      ∑ i : Fin cfg.Nh, Real.exp (-‖u - cfg.centers i‖ ^ 2 / (2 * cfg.σh ^ 2)) :=
    mul_pos (by positivity) hsum
  have hmix : 0 < cfg.P₀ * (1 / cfg.cellArea) +
      (1 - cfg.P₀) * (1 / ((cfg.Nh : ℝ) * 2 * Real.pi * cfg.σh ^ 2) *
        ∑ i : Fin cfg.Nh, Real.exp (-‖u - cfg.centers i‖ ^ 2 / (2 * cfg.σh ^ 2))) := by
    rcases eq_or_lt_of_le cfg.hP₀_nonneg with h0 | hpos
    · rw [← h0]; linarith
    · linarith [mul_pos hpos h1, mul_nonneg (sub_nonneg.mpr cfg.hP₀_le) h2.le]
  exact mul_pos cfg.hNorm hmix

theorem continuous_trafficPDF (cfg : HotspotConfig) : Continuous (trafficPDF cfg) := by
  unfold trafficPDF
  fun_prop

/-- Total large-scale path-loss trace $\xi(q', j) = M \sum_{m=1}^N \ell_j(x_{q'm}, y_{q'm})$
(`Section III.B`, line 204). -/
def xiTerm (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q' : Fin P.Q) (u_j : PlanePoint) : ℝ :=
  (P.M : ℝ) * ∑ m : Fin P.N, accessPathLoss P (dep.rrhLoc q' m) u_j

theorem xiTerm_pos (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q' : Fin P.Q) (u_j : PlanePoint) : 0 < xiTerm P dep q' u_j := by
  unfold xiTerm
  have hM : (0 : ℝ) < P.M := Nat.cast_pos.mpr P.hM
  have hne : (Finset.univ : Finset (Fin P.N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp P.hN)
  have hsum : 0 < ∑ m : Fin P.N, accessPathLoss P (dep.rrhLoc q' m) u_j :=
    Finset.sum_pos (fun m _ ↦ accessPathLoss_pos P _ _) hne
  exact mul_pos hM hsum

/-- Diagonal large-scale fading matrix $\mathbf{D}_{q, u_k} \in \mathbb{C}^{NM \times NM}$
whose diagonal entry at antenna index $m \in \{0, \dots, NM - 1\}$ is the path loss from
RRH $n = \lfloor m / M \rfloor$ in cell $q$ to user location $u_k$ (`Section II.B`, line 99). -/
def largeScaleDiagMatrix (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (u_k : PlanePoint) : Matrix (Fin (P.N * P.M)) (Fin (P.N * P.M)) ℂ :=
  Matrix.diagonal fun idx : Fin (P.N * P.M) ↦
    ((accessPathLoss P (dep.rrhLoc q idx.divNat) u_k : ℝ) : ℂ)

/-- Trace identity $\mathrm{tr}\{\mathbf{D}_{q, u_k}\} = \xi(q, u_k)$ (`Section III.B`,
line 204). -/
theorem trace_largeScaleDiagMatrix (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (u_k : PlanePoint) :
    Matrix.trace (largeScaleDiagMatrix P dep q u_k) = (xiTerm P dep q u_k : ℂ) := by
  unfold largeScaleDiagMatrix xiTerm
  rw [Matrix.trace_diagonal, ← Equiv.sum_comp finProdFinEquiv]
  have hidx : ∀ (n : Fin P.N) (a : Fin P.M), (finProdFinEquiv (n, a)).divNat = n := by
    intro n a
    exact (finProdFinEquiv.symm_apply_apply (n, a) |> congrArg Prod.fst)
  simp_rw [Fintype.sum_prod_type, hidx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  rfl

/-- Finite-user-set empirical inter-cell interference
$\mathrm{ICI}_{q'k}(\mathbf{x}_{q'}, \mathbf{y}_{q'}) =
\sum_{l=1}^N \ell_k(x_{q'l}, y_{q'l}) \sum_{j=1}^K \frac{\ell_j(x_{q'l}, y_{q'l})}{\xi(q', j)}$
prior to traffic-distribution averaging (`eq. 9`). -/
def iciTermEmpirical (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q' : Fin P.Q) (u_users : Fin P.K → PlanePoint) (u_k : PlanePoint) : ℝ :=
  ∑ l : Fin P.N,
    accessPathLoss P (dep.rrhLoc q' l) u_k *
      ∑ j : Fin P.K,
        accessPathLoss P (dep.rrhLoc q' l) (u_users j) / xiTerm P dep q' (u_users j)

theorem iciTermEmpirical_nonneg (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q' : Fin P.Q) (u_users : Fin P.K → PlanePoint) (u_k : PlanePoint) :
    0 ≤ iciTermEmpirical P dep q' u_users u_k := by
  unfold iciTermEmpirical
  refine Finset.sum_nonneg fun l _ ↦ ?_
  refine mul_nonneg (accessPathLoss_pos P (dep.rrhLoc q' l) u_k).le ?_
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact div_nonneg (accessPathLoss_pos P (dep.rrhLoc q' l) (u_users j)).le
    (xiTerm_pos P dep q' (u_users j)).le

/-- Traffic-averaged inter-cell interference $\mathrm{ICI}_{q'k}(\mathbf{x}_{q'}, \mathbf{y}_{q'})$
contributed by interfering cell $q'$ to user location $u_k$ (`eq. 10`). -/
def iciTerm (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q' : Fin P.Q) (u_k : PlanePoint) : ℝ :=
  ∑ l : Fin P.N,
    accessPathLoss P (dep.rrhLoc q' l) u_k * (P.K : ℝ) *
      ∫ u_j in cellDomain q',
        (accessPathLoss P (dep.rrhLoc q' l) u_j / xiTerm P dep q' u_j) * traffic q' u_j ∂μ

theorem iciTerm_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q' : Fin P.Q) (u_k : PlanePoint) :
    iciTerm P dep μ cellDomain traffic q' u_k =
      ∑ l : Fin P.N,
        accessPathLoss P (dep.rrhLoc q' l) u_k * (P.K : ℝ) *
          ∫ u_j in cellDomain q',
            (accessPathLoss P (dep.rrhLoc q' l) u_j / xiTerm P dep q' u_j) * traffic q' u_j ∂μ := by
  unfold iciTerm
  rfl

theorem iciTerm_nonneg (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ)
    (htraffic : ∀ q' u, 0 ≤ traffic q' u) (q' : Fin P.Q) (u_k : PlanePoint) :
    0 ≤ iciTerm P dep μ cellDomain traffic q' u_k := by
  unfold iciTerm
  refine Finset.sum_nonneg fun l _ ↦ ?_
  have h1 : 0 ≤ accessPathLoss P (dep.rrhLoc q' l) u_k * (P.K : ℝ) :=
    mul_nonneg (accessPathLoss_pos P _ _).le (Nat.cast_nonneg _)
  have h2 : 0 ≤ ∫ u_j in cellDomain q',
      (accessPathLoss P (dep.rrhLoc q' l) u_j / xiTerm P dep q' u_j) * traffic q' u_j ∂μ := by
    refine integral_nonneg_of_ae (ae_of_all _ fun u ↦ ?_)
    exact mul_nonneg (div_nonneg (accessPathLoss_pos P _ _).le
      (xiTerm_pos P dep q' u).le) (htraffic q' u)
  exact mul_nonneg h1 h2

/-- Effective noise-plus-interference inverse SINR factor
$\gamma_k(\mathbf{x}_{-q}, \mathbf{y}_{-q})$ (`eq. 8`). -/
def gammaFactor (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) (u_k : PlanePoint) : ℝ :=
  ((P.N : ℝ) * (P.K : ℝ)) / (((P.N : ℝ) * (P.M : ℝ) - (P.K : ℝ)) * P.accessSNR) *
    (((P.M : ℝ) * P.accessSNR / (P.K : ℝ)) *
        ∑ q' ∈ Finset.univ.erase q, iciTerm P dep μ cellDomain traffic q' u_k + 1)

theorem gammaFactor_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) (u_k : PlanePoint) :
    gammaFactor P dep μ cellDomain traffic q u_k =
      ((P.N : ℝ) * (P.K : ℝ)) / (((P.N : ℝ) * (P.M : ℝ) - (P.K : ℝ)) * P.accessSNR) *
        (((P.M : ℝ) * P.accessSNR / (P.K : ℝ)) *
            ∑ q' ∈ Finset.univ.erase q, iciTerm P dep μ cellDomain traffic q' u_k + 1) := by
  unfold gammaFactor
  rfl

theorem gammaFactor_pos (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ)
    (htraffic : ∀ q' u, 0 ≤ traffic q' u) (q : Fin P.Q) (u_k : PlanePoint) :
    0 < gammaFactor P dep μ cellDomain traffic q u_k := by
  unfold gammaFactor
  have hNMK : (P.K : ℝ) < (P.N : ℝ) * (P.M : ℝ) := by exact_mod_cast P.hNMK
  have hnum : 0 < (P.N : ℝ) * (P.K : ℝ) := by
    have : (0 : ℝ) < P.N := Nat.cast_pos.mpr P.hN
    have : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
    positivity
  have hden : 0 < ((P.N : ℝ) * (P.M : ℝ) - (P.K : ℝ)) * P.accessSNR :=
    mul_pos (sub_pos.mpr hNMK) P.accessSNR_pos
  have hsum : 0 ≤ ∑ q' ∈ Finset.univ.erase q, iciTerm P dep μ cellDomain traffic q' u_k :=
    Finset.sum_nonneg fun q' _ ↦ iciTerm_nonneg P dep μ cellDomain traffic htraffic q' u_k
  have hbr : 0 < ((P.M : ℝ) * P.accessSNR / (P.K : ℝ)) *
      ∑ q' ∈ Finset.univ.erase q, iciTerm P dep μ cellDomain traffic q' u_k + 1 := by
    have hc : 0 ≤ (P.M : ℝ) * P.accessSNR / (P.K : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) P.accessSNR_pos.le) (Nat.cast_nonneg _)
    linarith [mul_nonneg hc hsum]
  exact mul_pos (div_pos hnum hden) hbr

/-- `gammaFactor` for cell `q` is invariant under moving RRH `m` inside the same cell `q`. -/
theorem gammaFactor_updateRRH_same_cell (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ)
    (q : Fin P.Q) (m : Fin P.N) (u : PlanePoint) (u_k : PlanePoint) :
    gammaFactor P (dep.updateRRH q m u) μ cellDomain traffic q u_k =
      gammaFactor P dep μ cellDomain traffic q u_k := by
  unfold gammaFactor
  congr 3
  refine Finset.sum_congr rfl fun q' hq' ↦ ?_
  have hne : q' ≠ q := (Finset.mem_erase.mp hq').1
  unfold iciTerm xiTerm
  simp [NetworkDeployment.updateRRH_rrhLoc_of_ne_cell dep hne]

/-- Lower bound on the mean achievable access spectral efficiency $R_{qk}^{(a)}(\mathbf{x},
\mathbf{y})$ (`eq. 7`). -/
def userAccessRate (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) (u_k : PlanePoint) : ℝ :=
  Real.log (1 + (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ *
    ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k)

theorem userAccessRate_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) (u_k : PlanePoint) :
    userAccessRate P dep μ cellDomain traffic q u_k =
      Real.log (1 + (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ *
        ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k) := by
  unfold userAccessRate
  rfl

theorem userAccessRate_nonneg (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ)
    (htraffic : ∀ q' u, 0 ≤ traffic q' u) (q : Fin P.Q) (u_k : PlanePoint) :
    0 ≤ userAccessRate P dep μ cellDomain traffic q u_k := by
  unfold userAccessRate
  refine Real.log_nonneg ?_
  have hg : 0 ≤ (gammaFactor P dep μ cellDomain traffic q u_k)⁻¹ :=
    inv_nonneg.mpr (gammaFactor_pos P dep μ cellDomain traffic htraffic q u_k).le
  have hs : 0 ≤ ∑ n : Fin P.N, accessPathLoss P (dep.rrhLoc q n) u_k :=
    Finset.sum_nonneg fun n _ ↦ (accessPathLoss_pos P _ _).le
  linarith [mul_nonneg hg hs]

/-- Traffic-averaged access channel spectral efficiency
$\mathbb{E}_{\tilde{x}_k, \tilde{y}_k}\{R_{qk}^{(a)}(\mathbf{x}, \mathbf{y})\}$ (`eq. 12`). -/
def cellAvgAccessRate (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) : ℝ :=
  ∫ u_k in cellDomain q, userAccessRate P dep μ cellDomain traffic q u_k * traffic q u_k ∂μ

theorem cellAvgAccessRate_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (μ : Measure PlanePoint) (cellDomain : Fin P.Q → Set PlanePoint)
    (traffic : Fin P.Q → PlanePoint → ℝ) (q : Fin P.Q) :
    cellAvgAccessRate P dep μ cellDomain traffic q =
      ∫ u_k in cellDomain q,
        userAccessRate P dep μ cellDomain traffic q u_k * traffic q u_k ∂μ := by
  unfold cellAvgAccessRate
  rfl

end Papers.arxiv_2102_02970
