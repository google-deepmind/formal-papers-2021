module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Piotrowski, Renato L. G. Cavalcante,
   "The fixed point iteration of positive concave mappings converges geometrically if a fixed
   point exists: implications to wireless systems", arXiv:2110.11055 (v6),
   https://arxiv.org/abs/2110.11055, DOI: https://doi.org/10.1109/TSP.2022.3207291. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11055.Defs
public import Papers.arxiv_2110_11055.AsymptoticSpectrum
public import Papers.arxiv_2110_11055.LocalContractivity
public import Papers.arxiv_2110_11055.GeometricConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# OFDMA Network Load Estimation

Formalization of Section 4.2 (`p19.tex`, lines 770–845) of Piotrowski and Cavalcante
(`arXiv:2110.11055v6`, DOI `10.1109/TSP.2022.3207291`) under standard Lean axioms:

1. **OFDMA system model (`p19.tex:774–827`)**:
   `OfdmaNetwork`, `ofdmaInterf`, `ofdmaRate`, `ofdmaMap` (`eq.load_mapping`, `eq.load_est`), and
   the load coupling matrix `ofdmaMatrix`.
2. **Concavity and continuity (`p19.tex:817`)**:
   `invLogOneAddInv`, its first and second derivatives on `Set.Ioi (0 : ℝ)`,
   `two_mul_le_log_one_add_div_one_sub`, `invLogOneAddInv_concaveOn`,
   `invLogOneAddInv_continuousOn`, `ofdmaMap_isPositiveConcave`, and `ofdmaMap_continuousOn`.
3. **Asymptotic mapping, Perron root, and properties (i)–(iv) (`p19.tex:818–836`)**:
   `ofdmaMap_asymptoticMap`, `ofdmaMap_nonlinearSpectralRadius_eq`, `ofdmaMap_fixedPoint_unique`,
   `ofdmaMap_exists_fixedPoint_iff`, `ofdmaMap_iterate_tendsto`,
   `ofdmaMap_localContraction_and_convergesGeometrically`, and `ofdmaMap_convergesGeometrically`.
4. **Remark `842–844` and concrete `Fin 2` witnesses**:
   `ofdmaFinTwoNet`, `ofdma_finTwo_subcritical_witness`, and
   `ofdma_load_exceeds_one_remark_witness`.
-/

public section

open Filter Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2110_11055

/-! ### 1. OFDMA System Model (`p19.tex:774–827`) -/

section SystemModel

/-- Downlink OFDMA network parameters for load estimation (`p19.tex:774–785`). -/
structure OfdmaNetwork (B U : Type*) [Fintype B] [Fintype U] where
  /-- Set `U_b` of users connected to base station `b`. -/
  U_b : B → Finset U
  /-- Each base station serves at least one user (`U_b ≠ ∅`). -/
  U_b_nonempty : ∀ b, (U_b b).Nonempty
  /-- Bandwidth `B` of each resource block. -/
  bw : ℝ
  /-- Positivity of resource-block bandwidth. -/
  bw_pos : 0 < bw
  /-- Total number of resource blocks `R` in the OFDMA system. -/
  R : ℝ
  /-- Positivity of the number of resource blocks. -/
  R_pos : 0 < R
  /-- Traffic requested by each user (`d[u]`). -/
  d : U → ℝ
  /-- Positivity of requested traffic. -/
  d_pos : ∀ u, 0 < d u
  /-- Pathloss `g[u, b]` between user `u` and base station `b`. -/
  g : U → B → ℝ
  /-- Strict positivity of pathlosses (`g[u, b] > 0`). -/
  g_pos : ∀ u b, 0 < g u b
  /-- Transmit power per resource block `p[b]` of base station `b`. -/
  p : B → ℝ
  /-- Positivity of transmit power. -/
  p_pos : ∀ b, 0 < p b
  /-- Noise power per resource block `σ²`. -/
  σsq : ℝ
  /-- Positivity of noise power. -/
  σsq_pos : 0 < σsq

/-- Intercell interference plus noise for user `u` served by base station `b` at load `x`
(`p19.tex:791`). -/
noncomputable def ofdmaInterf {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (x : B → ℝ) (u : U) (b : B) : ℝ :=
  (∑ j ∈ Finset.univ.erase b, x j * net.p j * net.g u j) + net.σsq

/-- Definitional expansion of `ofdmaInterf`. -/
theorem ofdmaInterf_def {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) :
    ofdmaInterf net =
      fun x u b ↦ (∑ j ∈ Finset.univ.erase b, x j * net.p j * net.g u j) + net.σsq := by
  rfl

/-- Pointwise evaluation of `ofdmaInterf`. -/
@[simp]
theorem ofdmaInterf_apply {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (x : B → ℝ) (u : U) (b : B) :
    ofdmaInterf net x u b =
      (∑ j ∈ Finset.univ.erase b, x j * net.p j * net.g u j) + net.σsq := by
  rfl

/-- Modified Shannon capacity `r_{u, b}(x)` per resource block (`p19.tex:788–792`). -/
noncomputable def ofdmaRate {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (u : U) (b : B) (x : B → ℝ) : ℝ :=
  net.bw * (Real.log (1 + net.p b * net.g u b / ofdmaInterf net x u b) / Real.log 2)

/-- Definitional expansion of `ofdmaRate`. -/
theorem ofdmaRate_def {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (u : U) (b : B) :
    ofdmaRate net u b =
      fun x ↦ net.bw *
        (Real.log (1 + net.p b * net.g u b / ofdmaInterf net x u b) / Real.log 2) := by
  rfl

/-- Pointwise evaluation of `ofdmaRate`. -/
@[simp]
theorem ofdmaRate_apply {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (u : U) (b : B) (x : B → ℝ) :
    ofdmaRate net u b x =
      net.bw * (Real.log (1 + net.p b * net.g u b / ofdmaInterf net x u b) / Real.log 2) := by
  rfl

/-- OFDMA load-estimation fixed-point mapping `f` (`eq.load_mapping`, `eq.load_est`). -/
noncomputable def ofdmaMap {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (x : B → ℝ) (b : B) : ℝ :=
  (1 / net.R) * ∑ u ∈ net.U_b b, net.d u / ofdmaRate net u b x

/-- Definitional expansion of `ofdmaMap`. -/
theorem ofdmaMap_def {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) :
    ofdmaMap net = fun x b ↦ (1 / net.R) * ∑ u ∈ net.U_b b, net.d u / ofdmaRate net u b x := by
  rfl

/-- Coordinatewise evaluation of `ofdmaMap`. -/
@[simp]
theorem ofdmaMap_apply {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (x : B → ℝ) (b : B) :
    ofdmaMap net x b = (1 / net.R) * ∑ u ∈ net.U_b b, net.d u / ofdmaRate net u b x := by
  rfl

/-- Nonnegative coupling matrix `M` governing the OFDMA asymptotic mapping (`p19.tex:824–827`). -/
noncomputable def ofdmaMatrix {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) : Matrix B B ℝ :=
  Matrix.of fun i b ↦
    if i = b then 0
    else ∑ u ∈ net.U_b i, (Real.log 2 * net.d u * net.g u b) / (net.R * net.bw * net.g u i)

/-- Definitional expansion of `ofdmaMatrix`. -/
theorem ofdmaMatrix_def {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) :
    ofdmaMatrix net =
      Matrix.of fun i b ↦
        if i = b then 0
        else ∑ u ∈ net.U_b i,
          (Real.log 2 * net.d u * net.g u b) / (net.R * net.bw * net.g u i) := by
  rfl

/-- Entrywise evaluation of `ofdmaMatrix`. -/
@[simp]
theorem ofdmaMatrix_apply {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (i b : B) :
    ofdmaMatrix net i b =
      if i = b then 0
      else ∑ u ∈ net.U_b i,
        (Real.log 2 * net.d u * net.g u b) / (net.R * net.bw * net.g u i) := by
  rfl

/-- All entries of `ofdmaMatrix net` are nonnegative. -/
theorem ofdmaMatrix_nonneg {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (i b : B) : 0 ≤ ofdmaMatrix net i b := by
  rw [ofdmaMatrix_apply]
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun u _ ↦ div_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (Real.log_nonneg one_le_two) (net.d_pos u).le)
        (net.g_pos u b).le
    · exact mul_nonneg (mul_nonneg net.R_pos.le net.bw_pos.le) (net.g_pos u i).le

end SystemModel

/-! ### 2. Concavity and Continuity (`p19.tex:817`) -/

section ConcavityAndContinuity

/-- Reciprocal logarithm kernel `z ↦ 1 / log (1 + 1 / z)` underlying OFDMA load concavity. -/
noncomputable def invLogOneAddInv (z : ℝ) : ℝ :=
  1 / Real.log (1 + 1 / z)

/-- Definitional expansion of `invLogOneAddInv`. -/
theorem invLogOneAddInv_def :
    invLogOneAddInv = fun z : ℝ ↦ 1 / Real.log (1 + 1 / z) := by
  rfl

/-- Pointwise evaluation of `invLogOneAddInv`. -/
@[simp]
theorem invLogOneAddInv_apply (z : ℝ) :
    invLogOneAddInv z = 1 / Real.log (1 + 1 / z) := by
  rfl

/-- First derivative of `invLogOneAddInv` on `(0, ∞)`. -/
noncomputable def invLogOneAddInvDeriv (z : ℝ) : ℝ :=
  1 / (z * (z + 1) * Real.log (1 + 1 / z) ^ 2)

/-- Definitional expansion of `invLogOneAddInvDeriv`. -/
theorem invLogOneAddInvDeriv_def :
    invLogOneAddInvDeriv =
      fun z : ℝ ↦ 1 / (z * (z + 1) * Real.log (1 + 1 / z) ^ 2) := by
  rfl

/-- Pointwise evaluation of `invLogOneAddInvDeriv`. -/
@[simp]
theorem invLogOneAddInvDeriv_apply (z : ℝ) :
    invLogOneAddInvDeriv z = 1 / (z * (z + 1) * Real.log (1 + 1 / z) ^ 2) := by
  rfl

/-- Second derivative of `invLogOneAddInv` on `(0, ∞)`. -/
noncomputable def invLogOneAddInvDeriv2 (z : ℝ) : ℝ :=
  (2 - (2 * z + 1) * Real.log (1 + 1 / z)) /
    (z ^ 2 * (z + 1) ^ 2 * Real.log (1 + 1 / z) ^ 3)

/-- Definitional expansion of `invLogOneAddInvDeriv2`. -/
theorem invLogOneAddInvDeriv2_def :
    invLogOneAddInvDeriv2 =
      fun z : ℝ ↦
        (2 - (2 * z + 1) * Real.log (1 + 1 / z)) /
          (z ^ 2 * (z + 1) ^ 2 * Real.log (1 + 1 / z) ^ 3) := by
  rfl

/-- Pointwise evaluation of `invLogOneAddInvDeriv2`. -/
@[simp]
theorem invLogOneAddInvDeriv2_apply (z : ℝ) :
    invLogOneAddInvDeriv2 z =
      (2 - (2 * z + 1) * Real.log (1 + 1 / z)) /
        (z ^ 2 * (z + 1) ^ 2 * Real.log (1 + 1 / z) ^ 3) := by
  rfl

/-- Logarithmic inequality `2 * u ≤ Real.log ((1 + u) / (1 - u))` on `[0, 1)`, proved via
monotonicity of `t ↦ Real.log ((1 + t) / (1 - t)) - 2 * t`. -/
theorem two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let φ : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - 2 * t
  have hderiv : ∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) 1 →
      HasDerivAt φ (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
    have hq_pos : 0 < (1 + t) / (1 - t) := div_pos ht1 h1mt
    have hq : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h1mt.ne'
    have hlog := hq.log hq_pos.ne'
    have hsub := hlog.sub ((hasDerivAt_id t).const_mul 2)
    have heq : (1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2 / ((1 + t) / (1 - t)) - 2 * 1 =
        2 * t ^ 2 / (1 - t ^ 2) := by
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1mt.ne', ht1.ne', hsq]
      ring
    rwa [heq] at hsub
  have hcont : ContinuousOn φ (Set.Ico 0 1) := fun t ht ↦
    (hderiv ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Ico 0 1)) := fun t ht ↦
    (hderiv (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ deriv φ t := by
    intro t ht
    rw [interior_Ico] at ht
    rw [(hderiv ⟨ht.1.le, ht.2⟩).deriv]
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact div_nonneg (by positivity) hden.le
  have hmono : MonotoneOn φ (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont hdiff hnonneg
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hle := hmono h0_mem hu hu.1
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hle
  dsimp [φ] at hle
  linarith

/-- Lower bound `2 ≤ (2 * z + 1) * Real.log (1 + 1 / z)` for all `z > 0`. -/
theorem two_le_two_mul_add_one_mul_log_one_add_inv {z : ℝ} (hz : 0 < z) :
    2 ≤ (2 * z + 1) * Real.log (1 + 1 / z) := by
  let u : ℝ := 1 / (2 * z + 1)
  have h2z1 : 1 < 2 * z + 1 := by linarith
  have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr h2z1⟩
  have hineq := two_mul_le_log_one_add_div_one_sub hu_mem
  have harg : (1 + u) / (1 - u) = 1 + 1 / z := by
    dsimp [u]
    field_simp [hz.ne', (by linarith : 2 * z + 1 ≠ 0)]
    ring
  rw [harg] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (by linarith : 0 ≤ 2 * z + 1)
  have hlhs : (2 * z + 1) * (2 * u) = 2 := by
    dsimp [u]
    field_simp [(by linarith : 2 * z + 1 ≠ 0)]
  rwa [hlhs] at hmul

private lemma log_one_add_inv_pos {z : ℝ} (hz : 0 < z) : 0 < Real.log (1 + 1 / z) :=
  Real.log_pos (by linarith [div_pos one_pos hz])

private lemma hasDerivAt_log_one_add_inv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t)) (-1 / (z * (z + 1))) z := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (-(z ^ 2)⁻¹) z := by
    have h := (hasDerivAt_inv hz.ne').const_add 1
    simpa only [one_div] using h
  have harg_pos : 0 < 1 + 1 / z := by positivity
  have hlog := hinv.log harg_pos.ne'
  have hzp1 : z + 1 ≠ 0 := by linarith
  have heq : -(z ^ 2)⁻¹ / (1 + 1 / z) = -1 / (z * (z + 1)) := by
    field_simp [hz.ne', hzp1]
  rwa [heq] at hlog

/-- First derivative of `invLogOneAddInv` on `Set.Ioi (0 : ℝ)`. -/
theorem hasDerivAt_invLogOneAddInv {z : ℝ} (hz : 0 < z) :
    HasDerivAt invLogOneAddInv (invLogOneAddInvDeriv z) z := by
  have hlog_deriv := hasDerivAt_log_one_add_inv hz
  have hlog_pos : 0 < Real.log (1 + 1 / z) := log_one_add_inv_pos hz
  have hq := (hasDerivAt_const z (1 : ℝ)).fun_div hlog_deriv hlog_pos.ne'
  have hzp1 : z + 1 ≠ 0 := by linarith
  have heq :
      (0 * Real.log (1 + 1 / z) - 1 * (-1 / (z * (z + 1)))) / Real.log (1 + 1 / z) ^ 2 =
        invLogOneAddInvDeriv z := by
    rw [invLogOneAddInvDeriv_apply]
    field_simp [hz.ne', hzp1, hlog_pos.ne']
    ring
  rw [heq] at hq
  rwa [← invLogOneAddInv_def] at hq

/-- Second derivative of `invLogOneAddInv` on `Set.Ioi (0 : ℝ)`. -/
theorem hasDerivAt_invLogOneAddInvDeriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt invLogOneAddInvDeriv (invLogOneAddInvDeriv2 z) z := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ t * (t + 1)) (1 * (z + 1) + z * 1) z :=
    (hasDerivAt_id z).mul ((hasDerivAt_id z).add_const 1)
  have hlog_deriv := hasDerivAt_log_one_add_inv hz
  have hlog_sq : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t) ^ 2)
      ((2 : ℕ) * Real.log (1 + 1 / z) ^ (2 - 1) * (-1 / (z * (z + 1)))) z :=
    hlog_deriv.fun_pow 2
  have hden : HasDerivAt (fun t : ℝ ↦ t * (t + 1) * Real.log (1 + 1 / t) ^ 2)
      ((1 * (z + 1) + z * 1) * Real.log (1 + 1 / z) ^ 2 +
        z * (z + 1) *
          ((2 : ℕ) * Real.log (1 + 1 / z) ^ (2 - 1) * (-1 / (z * (z + 1))))) z :=
    hpoly.mul hlog_sq
  have hlog_pos : 0 < Real.log (1 + 1 / z) := log_one_add_inv_pos hz
  have hden_ne : z * (z + 1) * Real.log (1 + 1 / z) ^ 2 ≠ 0 := by positivity
  have hq := (hasDerivAt_const z (1 : ℝ)).fun_div hden hden_ne
  have hzp1 : z + 1 ≠ 0 := by linarith
  have heq :
      (0 * (z * (z + 1) * Real.log (1 + 1 / z) ^ 2) -
          1 * ((1 * (z + 1) + z * 1) * Real.log (1 + 1 / z) ^ 2 +
            z * (z + 1) *
              (↑(2 : ℕ) * Real.log (1 + 1 / z) ^ (2 - 1) * (-1 / (z * (z + 1)))))) /
          (z * (z + 1) * Real.log (1 + 1 / z) ^ 2) ^ 2 =
        invLogOneAddInvDeriv2 z := by
    rw [invLogOneAddInvDeriv2_apply]
    norm_num
    field_simp [hz.ne', hzp1, hlog_pos.ne']
    ring
  rw [heq] at hq
  rwa [← invLogOneAddInvDeriv_def] at hq

/-- The second derivative of `invLogOneAddInv` is nonpositive on `(0, ∞)`. -/
theorem invLogOneAddInvDeriv2_nonpos {z : ℝ} (hz : 0 < z) :
    invLogOneAddInvDeriv2 z ≤ 0 := by
  rw [invLogOneAddInvDeriv2_apply]
  have hnum : 2 - (2 * z + 1) * Real.log (1 + 1 / z) ≤ 0 :=
    sub_nonpos.mpr (two_le_two_mul_add_one_mul_log_one_add_inv hz)
  have hlog_pos : 0 < Real.log (1 + 1 / z) := log_one_add_inv_pos hz
  have hden : 0 < z ^ 2 * (z + 1) ^ 2 * Real.log (1 + 1 / z) ^ 3 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- Continuity of `invLogOneAddInv` on `Set.Ioi (0 : ℝ)`. -/
theorem invLogOneAddInv_continuousOn : ContinuousOn invLogOneAddInv (Set.Ioi (0 : ℝ)) :=
  fun _ hz ↦ (hasDerivAt_invLogOneAddInv hz).continuousAt.continuousWithinAt

/-- Concavity of `invLogOneAddInv` on `Set.Ioi (0 : ℝ)` via `concaveOn_of_deriv2_nonpos`. -/
theorem invLogOneAddInv_concaveOn : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) invLogOneAddInv := by
  have hderiv_eq : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (deriv invLogOneAddInv) (invLogOneAddInvDeriv2 z) z := by
    intro z hz
    have hev : deriv invLogOneAddInv =ᶠ[𝓝 z] invLogOneAddInvDeriv := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with t ht
      exact (hasDerivAt_invLogOneAddInv ht).deriv
    exact (hasDerivAt_invLogOneAddInvDeriv hz).congr_of_eventuallyEq hev
  refine concaveOn_of_deriv2_nonpos (convex_Ioi (0 : ℝ)) invLogOneAddInv_continuousOn ?_ ?_ ?_
  · rw [interior_Ioi]
    exact fun z hz ↦ (hasDerivAt_invLogOneAddInv hz).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    exact fun z hz ↦ (hderiv_eq z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    change deriv (deriv invLogOneAddInv) z ≤ 0
    rw [(hderiv_eq z hz).deriv]
    exact invLogOneAddInvDeriv2_nonpos hz

private lemma ofdmaInterf_pos {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) {x : B → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant B)
    (u : U) (b : B) : 0 < ofdmaInterf net x u b := by
  rw [ofdmaInterf_apply]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase b, x j * net.p j * net.g u j :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hx j) (net.p_pos j).le) (net.g_pos u j).le
  linarith [net.σsq_pos]

private lemma ofdmaRate_pos {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) {x : B → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant B)
    (u : U) (b : B) : 0 < ofdmaRate net u b x := by
  rw [ofdmaRate_apply]
  have hint_pos : 0 < ofdmaInterf net x u b := ofdmaInterf_pos net hx u b
  have hdiv_pos : 0 < net.p b * net.g u b / ofdmaInterf net x u b :=
    div_pos (mul_pos (net.p_pos b) (net.g_pos u b)) hint_pos
  have hlog_pos : 0 < Real.log (1 + net.p b * net.g u b / ofdmaInterf net x u b) :=
    Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact mul_pos net.bw_pos (div_pos hlog_pos hlog2_pos)

private lemma ofdma_term_eq_invLogOneAddInv {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (x : B → ℝ) (u : U) (b : B) :
    net.d u / ofdmaRate net u b x =
      (net.d u * Real.log 2 / net.bw) *
        invLogOneAddInv (ofdmaInterf net x u b / (net.p b * net.g u b)) := by
  rw [ofdmaRate_apply, invLogOneAddInv_apply, one_div_div]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private lemma ofdmaInterf_affine {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) (u : U) (b : B) {x y : B → ℝ} {a t : ℝ} (hat : a + t = 1) :
    ofdmaInterf net (a • x + t • y) u b =
      a * ofdmaInterf net x u b + t * ofdmaInterf net y u b := by
  simp only [ofdmaInterf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      ∑ j ∈ Finset.univ.erase b, (a * x j + t * y j) * net.p j * net.g u j =
        a * ∑ j ∈ Finset.univ.erase b, x j * net.p j * net.g u j +
          t * ∑ j ∈ Finset.univ.erase b, y j * net.p j * net.g u j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  calc
    a * ∑ j ∈ Finset.univ.erase b, x j * net.p j * net.g u j +
        t * ∑ j ∈ Finset.univ.erase b, y j * net.p j * net.g u j + net.σsq
        = a * ∑ j ∈ Finset.univ.erase b, x j * net.p j * net.g u j +
            t * ∑ j ∈ Finset.univ.erase b, y j * net.p j * net.g u j +
            (a + t) * net.σsq := by rw [hat, one_mul]
    _ = a * ((∑ j ∈ Finset.univ.erase b, x j * net.p j * net.g u j) + net.σsq) +
          t * ((∑ j ∈ Finset.univ.erase b, y j * net.p j * net.g u j) + net.σsq) := by ring

/-- The OFDMA load mapping `ofdmaMap net` is a positive concave mapping on `nonnegOrthant B`
(`p19.tex:817`). -/
theorem ofdmaMap_isPositiveConcave {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) : Optimization.IsPositiveConcave (ofdmaMap net) := by
  refine ⟨fun x hx b ↦ ?_, fun b ↦ ?_⟩
  · rw [ofdmaMap_apply]
    have hterm_pos : ∀ u ∈ net.U_b b, 0 < net.d u / ofdmaRate net u b x := fun u _ ↦
      div_pos (net.d_pos u) (ofdmaRate_pos net hx u b)
    have hsum_pos : 0 < ∑ u ∈ net.U_b b, net.d u / ofdmaRate net u b x :=
      Finset.sum_pos hterm_pos (net.U_b_nonempty b)
    exact mul_pos (div_pos one_pos net.R_pos) hsum_pos
  · have hconv : Convex ℝ (OrthantMonotone.nonnegOrthant B) :=
      fun x hx y hy a t ha ht _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg ht (hy i))
    refine ⟨hconv, fun x hx y hy a t ha ht hat ↦ ?_⟩
    simp only [ofdmaMap_apply, smul_eq_mul]
    have hsum_le :
        a * ∑ u ∈ net.U_b b, net.d u / ofdmaRate net u b x +
            t * ∑ u ∈ net.U_b b, net.d u / ofdmaRate net u b y ≤
          ∑ u ∈ net.U_b b, net.d u / ofdmaRate net u b (a • x + t • y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [ofdma_term_eq_invLogOneAddInv, ofdma_term_eq_invLogOneAddInv,
        ofdma_term_eq_invLogOneAddInv]
      let c : ℝ := net.d u * Real.log 2 / net.bw
      have hc_nn : 0 ≤ c := div_nonneg
        (mul_nonneg (net.d_pos u).le (Real.log_nonneg one_le_two)) net.bw_pos.le
      let zx : ℝ := ofdmaInterf net x u b / (net.p b * net.g u b)
      let zy : ℝ := ofdmaInterf net y u b / (net.p b * net.g u b)
      have hzx_pos : zx ∈ Set.Ioi (0 : ℝ) :=
        div_pos (ofdmaInterf_pos net hx u b) (mul_pos (net.p_pos b) (net.g_pos u b))
      have hzy_pos : zy ∈ Set.Ioi (0 : ℝ) :=
        div_pos (ofdmaInterf_pos net hy u b) (mul_pos (net.p_pos b) (net.g_pos u b))
      have hz_comb :
          ofdmaInterf net (a • x + t • y) u b / (net.p b * net.g u b) =
            a • zx + t • zy := by
        rw [ofdmaInterf_affine net u b hat]
        simp only [zx, zy, smul_eq_mul]
        ring
      have hconc := invLogOneAddInv_concaveOn.2 hzx_pos hzy_pos ha ht hat
      rw [← hz_comb, smul_eq_mul, smul_eq_mul] at hconc
      have hmul := mul_le_mul_of_nonneg_left hconc hc_nn
      calc
        a * (c * invLogOneAddInv zx) + t * (c * invLogOneAddInv zy)
            = c * (a * invLogOneAddInv zx + t * invLogOneAddInv zy) := by ring
        _ ≤ c * invLogOneAddInv (ofdmaInterf net (a • x + t • y) u b / (net.p b * net.g u b)) :=
            hmul
    have hR_nn : 0 ≤ (1 / net.R) := (div_pos one_pos net.R_pos).le
    have hmul := mul_le_mul_of_nonneg_left hsum_le hR_nn
    linarith

/-- Continuity of `ofdmaMap net` on `OrthantMonotone.nonnegOrthant B` (`p19.tex:817`). -/
theorem ofdmaMap_continuousOn {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) :
    ContinuousOn (ofdmaMap net) (OrthantMonotone.nonnegOrthant B) := by
  rw [continuousOn_pi]
  intro b
  simp only [ofdmaMap_apply]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun u _ ↦ ?_)
  refine continuousOn_const.div ?_ fun x hx ↦ (ofdmaRate_pos net hx u b).ne'
  rw [ofdmaRate_def]
  have hint_cont : Continuous (fun x : B → ℝ ↦ ofdmaInterf net x u b) := by
    simp only [ofdmaInterf_apply]
    refine Continuous.add (continuous_finsetSum _ fun j _ ↦ ?_) continuous_const
    exact ((continuous_apply j).mul continuous_const).mul continuous_const
  have harg_cont : ContinuousOn
      (fun x : B → ℝ ↦ 1 + net.p b * net.g u b / ofdmaInterf net x u b)
      (OrthantMonotone.nonnegOrthant B) :=
    continuousOn_const.add
      (continuousOn_const.div hint_cont.continuousOn fun x hx ↦
        (ofdmaInterf_pos net hx u b).ne')
  have hlog_cont : ContinuousOn
      (fun x : B → ℝ ↦ Real.log (1 + net.p b * net.g u b / ofdmaInterf net x u b))
      (OrthantMonotone.nonnegOrthant B) :=
    Real.continuousOn_log.comp harg_cont fun x hx ↦ by
      have hpos : 0 < net.p b * net.g u b / ofdmaInterf net x u b :=
        div_pos (mul_pos (net.p_pos b) (net.g_pos u b)) (ofdmaInterf_pos net hx u b)
      exact ne_of_gt (by linarith)
  exact continuousOn_const.mul (hlog_cont.div_const _)

end ConcavityAndContinuity

/-! ### 3. Asymptotic Mapping, Perron Root, and Properties (i)–(iv) (`p19.tex:818–836`) -/

section AsymptoticAndProperties

private lemma tendsto_log_one_add_div :
    Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hderiv : HasDerivAt Real.log 1 1 := by
    simpa only [inv_one] using Real.hasDerivAt_log one_ne_zero
  have hslope : Tendsto (slope Real.log 1) (𝓝[≠] (1 : ℝ)) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hshift : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun t : ℝ ↦ 1 + t) := continuous_const.add continuous_id
      have h0 : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝 (0 : ℝ)) (𝓝 1) := by
        simpa only [add_zero] using hcont.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using add_ne_left.mpr ht
  refine (hslope.comp hshift).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t _
  simp only [Function.comp_def, slope_def_field, Real.log_one, sub_zero, add_sub_cancel_left]

private lemma ofdma_coord_tendsto {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    (net : OfdmaNetwork B U) {x : B → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant B)
    (u : U) (i : B) :
    Tendsto (fun q : ℝ ↦ q⁻¹ * (net.d u / ofdmaRate net u i (q • x))) atTop
      (𝓝 ((Real.log 2 * net.d u) / (net.bw * net.p i * net.g u i) *
        ∑ j ∈ Finset.univ.erase i, x j * net.p j * net.g u j)) := by
  let s : ℝ := ∑ j ∈ Finset.univ.erase i, x j * net.p j * net.g u j
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hx j) (net.p_pos j).le) (net.g_pos u j).le
  let a : ℝ := net.p i * net.g u i
  have ha_pos : 0 < a := mul_pos (net.p_pos i) (net.g_pos u i)
  have hinterf_eq : ∀ q : ℝ, ofdmaInterf net (q • x) u i = q * s + net.σsq := fun q ↦ by
    simp only [ofdmaInterf_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have hrate_const : ∀ q : ℝ,
        ofdmaRate net u i (q • x) =
          net.bw * (Real.log (1 + a / net.σsq) / Real.log 2) := fun q ↦ by
      rw [ofdmaRate_apply, hinterf_eq, ← hs0, mul_zero, zero_add]
    have hc_ne : net.bw * (Real.log (1 + a / net.σsq) / Real.log 2) ≠ 0 := by
      have hlog_pos : 0 < Real.log (1 + a / net.σsq) :=
        Real.log_pos (by linarith [div_pos ha_pos net.σsq_pos])
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact (mul_pos net.bw_pos (div_pos hlog_pos hlog2_pos)).ne'
    have hconst_tend :
        Tendsto (fun q : ℝ ↦ q⁻¹ * (net.d u /
            (net.bw * (Real.log (1 + a / net.σsq) / Real.log 2))))
          atTop (𝓝 0) := by
      simpa only [zero_mul] using
        tendsto_inv_atTop_zero.mul_const
          (net.d u / (net.bw * (Real.log (1 + a / net.σsq) / Real.log 2)))
    have htarget :
        (Real.log 2 * net.d u) / (net.bw * net.p i * net.g u i) * s = 0 := by
      rw [← hs0, mul_zero]
    rw [htarget]
    refine hconst_tend.congr' (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [hrate_const q]
  · have hden_top : Tendsto (fun q : ℝ ↦ q * s + net.σsq) atTop atTop :=
      (tendsto_id.atTop_mul_const hs_pos).atTop_add tendsto_const_nhds
    have ht_zero : Tendsto (fun q : ℝ ↦ a / (q * s + net.σsq)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have ht_nhds : Tendsto (fun q : ℝ ↦ a / (q * s + net.σsq)) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      have hden_pos : 0 < q * s + net.σsq := add_pos (mul_pos hq hs_pos) net.σsq_pos
      exact (div_pos ha_pos hden_pos).ne'
    have hlog_ratio : Tendsto
        (fun q : ℝ ↦ Real.log (1 + a / (q * s + net.σsq)) / (a / (q * s + net.σsq)))
        atTop (𝓝 1) :=
      tendsto_log_one_add_div.comp ht_nhds
    have hinv_tend : Tendsto (fun q : ℝ ↦ s + net.σsq / q) atTop (𝓝 s) := by
      have hdiv0 : Tendsto (fun q : ℝ ↦ net.σsq / q) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa only [add_zero] using tendsto_const_nhds.add hdiv0
    have hpref : Tendsto (fun q : ℝ ↦ a / (s + net.σsq / q)) atTop (𝓝 (a / s)) :=
      tendsto_const_nhds.div hinv_tend hs_pos.ne'
    have hprod_tend : Tendsto
        (fun q : ℝ ↦
          (a / (s + net.σsq / q)) *
            (Real.log (1 + a / (q * s + net.σsq)) / (a / (q * s + net.σsq))))
        atTop (𝓝 ((a / s) * 1)) :=
      hpref.mul hlog_ratio
    rw [mul_one] at hprod_tend
    have hcoef_tend : Tendsto
        (fun q : ℝ ↦ (net.d u * Real.log 2 / net.bw) /
          ((a / (s + net.σsq / q)) *
            (Real.log (1 + a / (q * s + net.σsq)) / (a / (q * s + net.σsq)))))
        atTop (𝓝 ((net.d u * Real.log 2 / net.bw) / (a / s))) :=
      tendsto_const_nhds.div hprod_tend (div_pos ha_pos hs_pos).ne'
    have hlim_eq :
        (net.d u * Real.log 2 / net.bw) / (a / s) =
          (Real.log 2 * net.d u) / (net.bw * net.p i * net.g u i) * s := by
      dsimp [a]
      field_simp [net.bw_pos.ne', (net.p_pos i).ne', (net.g_pos u i).ne', hs_pos.ne']
    rw [hlim_eq] at hcoef_tend
    refine hcoef_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hden_pos : 0 < q * s + net.σsq := add_pos (mul_pos hq hs_pos) net.σsq_pos
    have hden_ne' : s * q + net.σsq ≠ 0 := by linarith
    have hdiv_pos : 0 < s + net.σsq / q := add_pos hs_pos (div_pos net.σsq_pos hq)
    have ht_pos : 0 < a / (q * s + net.σsq) := div_pos ha_pos hden_pos
    have hlog_pos : 0 < Real.log (1 + a / (q * s + net.σsq)) := Real.log_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [ofdmaRate_apply, hinterf_eq]
    change (net.d u * Real.log 2 / net.bw) /
        ((a / (s + net.σsq / q)) *
          (Real.log (1 + a / (q * s + net.σsq)) / (a / (q * s + net.σsq)))) =
      q⁻¹ * (net.d u / (net.bw * (Real.log (1 + a / (q * s + net.σsq)) / Real.log 2)))
    field_simp [net.bw_pos.ne', hq.ne', hden_pos.ne', hden_ne', hdiv_pos.ne', ht_pos.ne',
      hlog_pos.ne', hlog2_pos.ne', ha_pos.ne']

/-- Exact linear formula for the asymptotic mapping `asymptoticMap (ofdmaMap net)`
(`p19.tex:820–827`):
`f_∞(x) = diag(p)⁻¹ * M * diag(p) * x` for all `x ∈ nonnegOrthant B`. -/
theorem ofdmaMap_asymptoticMap {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B] [Nonempty B]
    (net : OfdmaNetwork B U) {x : B → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant B) :
    asymptoticMap (ofdmaMap net) x =
      (Matrix.diagonal (fun b ↦ (net.p b)⁻¹) * ofdmaMatrix net * Matrix.diagonal net.p) *ᵥ x := by
  have hsi := (ofdmaMap_isPositiveConcave net).isStandardInterference
  have htend_asym := tendsto_asymptoticMap hsi hx
  rw [tendsto_pi_nhds] at htend_asym
  ext i
  have htend_i := htend_asym i
  have hsum_tend : Tendsto
      (fun q : ℝ ↦ (1 / net.R) *
        ∑ u ∈ net.U_b i, q⁻¹ * (net.d u / ofdmaRate net u i (q • x)))
      atTop
      (𝓝 ((1 / net.R) *
        ∑ u ∈ net.U_b i,
          (Real.log 2 * net.d u) / (net.bw * net.p i * net.g u i) *
            ∑ j ∈ Finset.univ.erase i, x j * net.p j * net.g u j)) :=
    (tendsto_finsetSum _ fun u _ ↦ ofdma_coord_tendsto net hx u i).const_mul (1 / net.R)
  have heq_seq :
      (fun q : ℝ ↦ (q⁻¹ • ofdmaMap net (q • x)) i) =
        (fun q : ℝ ↦ (1 / net.R) *
          ∑ u ∈ net.U_b i, q⁻¹ * (net.d u / ofdmaRate net u i (q • x))) := by
    ext q
    simp only [Pi.smul_apply, smul_eq_mul, ofdmaMap_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  rw [heq_seq] at htend_i
  have huniq := tendsto_nhds_unique htend_i hsum_tend
  rw [huniq]
  have hmat_eval :
      ((Matrix.diagonal (fun b ↦ (net.p b)⁻¹) * ofdmaMatrix net *
          Matrix.diagonal net.p) *ᵥ x) i =
        ∑ j : B, (net.p i)⁻¹ * ofdmaMatrix net i j * net.p j * x j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero, Finset.sum_ite_eq']
  rw [hmat_eval]
  have hzero_diag : (net.p i)⁻¹ * ofdmaMatrix net i i * net.p i * x i = 0 := by
    simp [ofdmaMatrix_apply]
  have herase :
      ∑ j : B, (net.p i)⁻¹ * ofdmaMatrix net i j * net.p j * x j =
        ∑ j ∈ Finset.univ.erase i,
          (net.p i)⁻¹ *
            (∑ u ∈ net.U_b i,
              (Real.log 2 * net.d u * net.g u j) / (net.R * net.bw * net.g u i)) *
            net.p j * x j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hzero_diag, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [ofdmaMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rw [herase]
  have hswap :
      ∑ j ∈ Finset.univ.erase i,
          (net.p i)⁻¹ *
            (∑ u ∈ net.U_b i,
              (Real.log 2 * net.d u * net.g u j) / (net.R * net.bw * net.g u i)) *
            net.p j * x j =
        ∑ u ∈ net.U_b i, ∑ j ∈ Finset.univ.erase i,
          (net.p i)⁻¹ *
            ((Real.log 2 * net.d u * net.g u j) / (net.R * net.bw * net.g u i)) *
            net.p j * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hR : net.R ≠ 0 := net.R_pos.ne'
  have hbw : net.bw ≠ 0 := net.bw_pos.ne'
  have hpi : net.p i ≠ 0 := (net.p_pos i).ne'
  have hgui : net.g u i ≠ 0 := (net.g_pos u i).ne'
  field_simp [hR, hbw, hpi, hgui]

/-- The nonlinear spectral radius of `ofdmaMap net` equals `Matrix.perronRoot (ofdmaMatrix net)`
(`p19.tex:829`). -/
theorem ofdmaMap_nonlinearSpectralRadius_eq {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    [Nonempty B] (net : OfdmaNetwork B U) :
    nonlinearSpectralRadius (ofdmaMap net) = Matrix.perronRoot (ofdmaMatrix net) := by
  let A : Matrix B B ℝ :=
    Matrix.diagonal (fun b ↦ (net.p b)⁻¹) * ofdmaMatrix net * Matrix.diagonal net.p
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    have hA_eq : A i j = (net.p i)⁻¹ * ofdmaMatrix net i j * net.p j := by
      simp only [A, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    rw [hA_eq]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (net.p_pos i).le) (ofdmaMatrix_nonneg net i j))
      (net.p_pos j).le
  have hspec := nonlinearSpectralRadius_of_asymptotic_eq_mulVec hA_nn
    (fun x hx ↦ ofdmaMap_asymptoticMap net hx)
  rw [hspec]
  exact perronRoot_diag_conj_eq net.p_pos (ofdmaMatrix net)

/-- **Property (i) (`p19.tex:819`)**: the OFDMA load fixed-point problem (`eq.load_est`) has at
most one solution in `OrthantMonotone.nonnegOrthant B`. -/
theorem ofdmaMap_fixedPoint_unique {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    [Nonempty B] (net : OfdmaNetwork B U) {x y : B → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant B) (hy : y ∈ OrthantMonotone.nonnegOrthant B)
    (hfx : ofdmaMap net x = x) (hfy : ofdmaMap net y = y) : x = y :=
  fixedPoint_unique (ofdmaMap_isPositiveConcave net).isStandardInterference hx hy hfx hfy

/-- **Property (ii) (`p19.tex:820–833`)**: a nonnegative OFDMA load vector `x` solving
`ofdmaMap net x = x` exists if and only if `Matrix.perronRoot (ofdmaMatrix net) < 1`. -/
theorem ofdmaMap_exists_fixedPoint_iff {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    [Nonempty B] (net : OfdmaNetwork B U) :
    (∃ x ∈ OrthantMonotone.nonnegOrthant B, ofdmaMap net x = x) ↔
      Matrix.perronRoot (ofdmaMatrix net) < 1 := by
  rw [← ofdmaMap_nonlinearSpectralRadius_eq net]
  exact exists_fixedPoint_iff_nonlinearSpectralRadius_lt_one
    (ofdmaMap_isPositiveConcave net).isStandardInterference (ofdmaMap_continuousOn net)

/-- **Property (iii) (`p19.tex:834`, Fact `yates`)**: whenever `Fix(ofdmaMap net) ≠ ∅`, the
unique fixed point `xStar` lies in `Metric.PosOrthant B` and is the limit of the fixed-point
iteration `(ofdmaMap net)^[n] x₁` from every `x₁ ∈ OrthantMonotone.nonnegOrthant B` under every
definite vector norm. -/
theorem ofdmaMap_iterate_tendsto {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    [Nonempty B] (net : OfdmaNetwork B U)
    (hfix : ∃ x ∈ OrthantMonotone.nonnegOrthant B, ofdmaMap net x = x) :
    ∃ xStar ∈ Metric.PosOrthant B,
      ofdmaMap net xStar = xStar ∧
        (∀ y ∈ OrthantMonotone.nonnegOrthant B, ofdmaMap net y = y → y = xStar) ∧
        ∀ x₁ ∈ OrthantMonotone.nonnegOrthant B,
          ∀ (norm : Seminorm ℝ (B → ℝ)), IsVectorNorm norm →
            Tendsto (fun n ↦ norm ((ofdmaMap net)^[n] x₁ - xStar)) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar_nn, hxStar_fix⟩ := hfix
  have hpc := ofdmaMap_isPositiveConcave net
  have hsi := hpc.isStandardInterference
  have hxStar_pos : xStar ∈ Metric.PosOrthant B := fun b ↦ by
    rw [← congrFun hxStar_fix b]
    exact hpc.pos xStar hxStar_nn b
  refine ⟨xStar, hxStar_pos, hxStar_fix,
    fun y hy hfy ↦ ofdmaMap_fixedPoint_unique net hy hxStar_nn hfy hxStar_fix,
    fun x₁ hx₁ norm _ ↦
      iterate_tendsto_seminorm_of_isFixedPt hsi hxStar_nn hxStar_fix hx₁ norm⟩

/-- **Property (iv) — compact neighborhood form (`p19.tex:835`)**: on any compact neighborhood
`U ⊆ Metric.PosOrthant B` of a fixed point `xStar` of `ofdmaMap net`, there exists a local
Thompson contraction factor `c ∈ Set.Ico (Matrix.perronRoot (ofdmaMatrix net)) 1` (with
`c ∈ Set.Ioo 0 1`) under which `(ofdmaMap net)^[n] x₁` converges geometrically to `xStar` from
every `x₁ ∈ OrthantMonotone.nonnegOrthant B` under every definite vector norm. -/
theorem ofdmaMap_localContraction_and_convergesGeometrically {B U : Type*} [Fintype B] [Fintype U]
    [DecidableEq B] [Nonempty B] (net : OfdmaNetwork B U)
    {xStar : B → ℝ} (hxStar_nn : xStar ∈ OrthantMonotone.nonnegOrthant B)
    (hfix : ofdmaMap net xStar = xStar) {K : Set (B → ℝ)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Metric.PosOrthant B) (hK_nhds : K ∈ 𝓝 xStar) :
    ∃ c ∈ Set.Ico (Matrix.perronRoot (ofdmaMatrix net)) 1,
      c ∈ Set.Ioo (0 : ℝ) 1 ∧
        IsLocalThompsonContraction (ofdmaMap net) K c ∧
        ∀ x₁ ∈ OrthantMonotone.nonnegOrthant B,
          ∀ (norm : Seminorm ℝ (B → ℝ)), IsVectorNorm norm →
            ConvergesGeometrically norm (fun n ↦ (ofdmaMap net)^[n] x₁) xStar c := by
  have hpc := ofdmaMap_isPositiveConcave net
  have hcont := ofdmaMap_continuousOn net
  obtain ⟨V, hV_sub, hV_open, hxStar_V⟩ := mem_nhds_iff.mp hK_nhds
  have hK_open : ∃ W : Set (B → ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ K :=
    ⟨V, hV_open, ⟨xStar, hxStar_V⟩, hV_sub⟩
  obtain ⟨c, hc_Ioo, hcontr⟩ :=
    IsPositiveConcave.isLocalThompsonContraction hpc hcont hK_comp hK_sub hK_open
  have hrho_le : Matrix.perronRoot (ofdmaMatrix net) ≤ c := by
    rw [← ofdmaMap_nonlinearSpectralRadius_eq net]
    exact nonlinearSpectralRadius_le_localContractionFactor hpc hcont hxStar_nn hfix hK_sub
      hK_nhds hcontr
  refine ⟨c, ⟨hrho_le, hc_Ioo.2⟩, hc_Ioo, hcontr, fun x₁ hx₁ norm hn ↦ ?_⟩
  exact (local_thompsonContraction_convergesGeometrically hpc.isStandardInterference hcont
    hxStar_nn hfix hK_sub hK_nhds hcontr hx₁ norm hn).1 hc_Ioo.1

/-- **Property (iv) (`p19.tex:835`)**: whenever `Matrix.perronRoot (ofdmaMatrix net) < 1`,
`ofdmaMap net` has a unique nonnegative fixed point `xStar ∈ Metric.PosOrthant B` and there
exists `c ∈ Set.Ico (Matrix.perronRoot (ofdmaMatrix net)) 1` (with `c ∈ Set.Ioo 0 1`) such that
the fixed-point iteration `(ofdmaMap net)^[n] x₁` converges geometrically to `xStar` with factor
`c` from every `x₁ ∈ OrthantMonotone.nonnegOrthant B` under every definite vector norm. -/
theorem ofdmaMap_convergesGeometrically {B U : Type*} [Fintype B] [Fintype U] [DecidableEq B]
    [Nonempty B] (net : OfdmaNetwork B U) (hrho : Matrix.perronRoot (ofdmaMatrix net) < 1) :
    ∃ xStar ∈ Metric.PosOrthant B,
      ofdmaMap net xStar = xStar ∧
        (∀ y ∈ OrthantMonotone.nonnegOrthant B, ofdmaMap net y = y → y = xStar) ∧
        ∃ c ∈ Set.Ico (Matrix.perronRoot (ofdmaMatrix net)) 1,
          c ∈ Set.Ioo (0 : ℝ) 1 ∧
            ∀ x₁ ∈ OrthantMonotone.nonnegOrthant B,
              ∀ (norm : Seminorm ℝ (B → ℝ)), IsVectorNorm norm →
                ConvergesGeometrically norm (fun n ↦ (ofdmaMap net)^[n] x₁) xStar c := by
  obtain ⟨xStar, hxStar_nn, hfix⟩ := (ofdmaMap_exists_fixedPoint_iff net).mpr hrho
  have hpc := ofdmaMap_isPositiveConcave net
  have hxStar_pos : xStar ∈ Metric.PosOrthant B := fun b ↦ by
    rw [← congrFun hfix b]
    exact hpc.pos xStar hxStar_nn b
  let K : Set (B → ℝ) := Metric.closedThompsonBall xStar 1
  have hK_comp : IsCompact K := Metric.isCompact_closedThompsonBall hxStar_pos 1
  have hK_sub : K ⊆ Metric.PosOrthant B := fun x hx ↦
    (Metric.mem_closedThompsonBall_iff.mp hx).1
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.exists_thompsonDist_lt_of_dist_lt hxStar_pos zero_lt_one
  have hball_sub : Metric.ball xStar δ ⊆ K := fun x hx ↦ by
    obtain ⟨hx_pos, hx_lt⟩ := hδ_sub x (Metric.mem_ball.mp hx)
    refine Metric.mem_closedThompsonBall_iff.mpr ⟨hx_pos, ?_⟩
    rw [Metric.thompsonDist_comm]
    exact hx_lt.le
  have hK_nhds : K ∈ 𝓝 xStar :=
    Filter.mem_of_superset (Metric.ball_mem_nhds xStar hδ_pos) hball_sub
  obtain ⟨c, hc_Ico, hc_Ioo, _, hgeom⟩ :=
    ofdmaMap_localContraction_and_convergesGeometrically net hxStar_nn hfix hK_comp hK_sub hK_nhds
  exact ⟨xStar, hxStar_pos, hfix,
    fun y hy hfy ↦ ofdmaMap_fixedPoint_unique net hy hxStar_nn hfy hfix,
    c, hc_Ico, hc_Ioo, hgeom⟩

end AsymptoticAndProperties

/-! ### 4. Remark `842–844` and Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Symmetric 2-base-station, 2-user OFDMA network (`U_b b = {b}`, `B = 1`, `R = 4`, `d = 1`,
`g = 1`, `p = 1`) parameterized by noise power `σsq > 0`. -/
def ofdmaFinTwoNet (σsq : ℝ) (hσ : 0 < σsq) : OfdmaNetwork (Fin 2) (Fin 2) where
  U_b b := {b}
  U_b_nonempty b := ⟨b, Finset.mem_singleton_self b⟩
  bw := 1
  bw_pos := zero_lt_one
  R := 4
  R_pos := by norm_num
  d _ := 1
  d_pos _ := zero_lt_one
  g _ _ := 1
  g_pos _ _ := zero_lt_one
  p _ := 1
  p_pos _ := zero_lt_one
  σsq := σsq
  σsq_pos := hσ

/-- Definitional characterization of `ofdmaFinTwoNet`. -/
theorem ofdmaFinTwoNet_def (σsq : ℝ) (hσ : 0 < σsq) :
    ofdmaFinTwoNet σsq hσ =
      { U_b := fun b ↦ {b}
        U_b_nonempty := fun b ↦ ⟨b, Finset.mem_singleton_self b⟩
        bw := 1
        bw_pos := zero_lt_one
        R := 4
        R_pos := by norm_num
        d := fun _ ↦ 1
        d_pos := fun _ ↦ zero_lt_one
        g := fun _ _ ↦ 1
        g_pos := fun _ _ ↦ zero_lt_one
        p := fun _ ↦ 1
        p_pos := fun _ ↦ zero_lt_one
        σsq := σsq
        σsq_pos := hσ } := by
  rfl

@[simp]
theorem ofdmaFinTwoNet_U_b (σsq : ℝ) (hσ : 0 < σsq) (b : Fin 2) :
    (ofdmaFinTwoNet σsq hσ).U_b b = {b} := by rfl

@[simp]
theorem ofdmaFinTwoNet_bw (σsq : ℝ) (hσ : 0 < σsq) :
    (ofdmaFinTwoNet σsq hσ).bw = 1 := by rfl

@[simp]
theorem ofdmaFinTwoNet_R (σsq : ℝ) (hσ : 0 < σsq) :
    (ofdmaFinTwoNet σsq hσ).R = 4 := by rfl

@[simp]
theorem ofdmaFinTwoNet_d (σsq : ℝ) (hσ : 0 < σsq) (u : Fin 2) :
    (ofdmaFinTwoNet σsq hσ).d u = 1 := by rfl

@[simp]
theorem ofdmaFinTwoNet_g (σsq : ℝ) (hσ : 0 < σsq) (u b : Fin 2) :
    (ofdmaFinTwoNet σsq hσ).g u b = 1 := by rfl

@[simp]
theorem ofdmaFinTwoNet_p (σsq : ℝ) (hσ : 0 < σsq) (b : Fin 2) :
    (ofdmaFinTwoNet σsq hσ).p b = 1 := by rfl

@[simp]
theorem ofdmaFinTwoNet_σsq (σsq : ℝ) (hσ : 0 < σsq) :
    (ofdmaFinTwoNet σsq hσ).σsq = σsq := by rfl

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp (1 / 2) < 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right h1 hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

private lemma perronRoot_ofdmaFinTwoNet_lt_one (σsq : ℝ) (hσ : 0 < σsq) :
    Matrix.perronRoot (ofdmaMatrix (ofdmaFinTwoNet σsq hσ)) < 1 := by
  let net := ofdmaFinTwoNet σsq hσ
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (ofdmaMatrix net ^ 1) i j < 1 := by
    intro i
    rw [pow_one, Fin.sum_univ_two]
    fin_cases i <;>
    · simp [net, ofdmaMatrix_apply]
      linarith [log_two_lt_one]
  have hpow := Matrix.perronRoot_lt_of_pow_rowSum_lt (ofdmaMatrix_nonneg net) zero_lt_one hrow
  simpa only [pow_one] using hpow

/-- Concrete subcritical 2-base-station, 2-user OFDMA network (`σ² = 1/10`):
`Matrix.perronRoot (ofdmaMatrix net) < 1`, the unique fixed point `xStar` satisfies `xStar i < 1`
(physically feasible load), and iterations converge geometrically with factor
`c ∈ [ρ(M), 1)`. -/
theorem ofdma_finTwo_subcritical_witness :
    let net := ofdmaFinTwoNet (1 / 10) (by norm_num)
    Matrix.perronRoot (ofdmaMatrix net) < 1 ∧
      ∃ xStar ∈ Metric.PosOrthant (Fin 2),
        ofdmaMap net xStar = xStar ∧
          (∀ i : Fin 2, xStar i < 1) ∧
          (∀ y ∈ OrthantMonotone.nonnegOrthant (Fin 2), ofdmaMap net y = y → y = xStar) ∧
          ∃ c ∈ Set.Ico (Matrix.perronRoot (ofdmaMatrix net)) 1,
            c ∈ Set.Ioo (0 : ℝ) 1 ∧
              ∀ x₁ ∈ OrthantMonotone.nonnegOrthant (Fin 2),
                ∀ (norm : Seminorm ℝ (Fin 2 → ℝ)), IsVectorNorm norm →
                  ConvergesGeometrically norm (fun n ↦ (ofdmaMap net)^[n] x₁) xStar c := by
  intro net
  have hrho : Matrix.perronRoot (ofdmaMatrix net) < 1 :=
    perronRoot_ofdmaFinTwoNet_lt_one (1 / 10) (by norm_num)
  obtain ⟨xStar, hxStar_pos, hfix, huniq, c, hc_Ico, hc_Ioo, hgeom⟩ :=
    ofdmaMap_convergesGeometrically net hrho
  have hsub : ∀ i : Fin 2, xStar i < 1 := by
    let qBar : Fin 2 → ℝ := fun _ ↦ 1
    have hqBar_nn : qBar ∈ OrthantMonotone.nonnegOrthant (Fin 2) := fun _ ↦ zero_le_one
    have hqBar_lt : ∀ i : Fin 2, ofdmaMap net qBar i < 1 := by
      intro i
      have harg_eq : ofdmaInterf net qBar i i = 11 / 10 := by
        rw [ofdmaInterf_apply]
        fin_cases i <;> simp [qBar, net] <;> norm_num
      have hmap_eq : ofdmaMap net qBar i = Real.log 2 / (4 * Real.log (21 / 11)) := by
        rw [ofdmaMap_apply]
        simp only [net, ofdmaFinTwoNet_U_b, Finset.sum_singleton, ofdmaFinTwoNet_d,
          ofdmaFinTwoNet_R, ofdmaRate_apply, ofdmaFinTwoNet_bw, ofdmaFinTwoNet_p,
          ofdmaFinTwoNet_g, mul_one, one_mul]
        rw [harg_eq]
        have hval : (1 : ℝ) + 1 / (11 / 10 : ℝ) = 21 / 11 := by norm_num
        rw [hval]
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        ring
      rw [hmap_eq]
      have hlog_pos : 0 < Real.log (21 / 11) := Real.log_pos (by norm_num)
      have hpow_lt : (2 : ℝ) < (21 / 11 : ℝ) ^ (4 : ℕ) := by norm_num
      have hlog_lt : Real.log 2 < 4 * Real.log (21 / 11) := by
        have h := Real.log_lt_log (by norm_num) hpow_lt
        rw [Real.log_pow] at h
        linarith
      exact (div_lt_one (by linarith)).mpr hlog_lt
    have hqBar_le : ofdmaMap net qBar ≤ qBar := fun i ↦ (hqBar_lt i).le
    have hsi := (ofdmaMap_isPositiveConcave net).isStandardInterference
    obtain ⟨yStar, hyStar_pos, hyStar_fix, hyStar_min⟩ :=
      hsi.exists_fixedPoint_le_of_subinvariant ⟨qBar, hqBar_nn, hqBar_le⟩
    have hyStar_le : yStar ≤ qBar := hyStar_min qBar hqBar_nn hqBar_le
    have hy_eq : yStar = xStar :=
      huniq yStar (fun i ↦ (hyStar_pos i).le) hyStar_fix
    rw [hy_eq] at hyStar_le
    intro i
    have hx_mono := hsi.mono qBar xStar (fun j ↦ (hxStar_pos j).le) hyStar_le i
    rw [hfix] at hx_mono
    exact hx_mono.trans_lt (hqBar_lt i)
  exact ⟨hrho, xStar, hxStar_pos, hfix, hsub, huniq, c, hc_Ico, hc_Ioo, hgeom⟩

/-- **Remark `842–844` witness (`p19.tex:842–844`)**: for `σ² = 100`, the asymptotic matrix
`ofdmaMatrix net` is unchanged so `Matrix.perronRoot (ofdmaMatrix net) < 1`, guaranteeing
existence, uniqueness, and geometric convergence of the fixed point `xStar` with factor
`c ∈ [ρ(M), 1)`, yet `1 < xStar 0` (exceeding physical load `1`, signaling unserved traffic). -/
theorem ofdma_load_exceeds_one_remark_witness :
    let net := ofdmaFinTwoNet 100 (by norm_num)
    Matrix.perronRoot (ofdmaMatrix net) < 1 ∧
      ∃ xStar ∈ Metric.PosOrthant (Fin 2),
        ofdmaMap net xStar = xStar ∧
          1 < xStar 0 ∧
          (∀ y ∈ OrthantMonotone.nonnegOrthant (Fin 2), ofdmaMap net y = y → y = xStar) ∧
          ∃ c ∈ Set.Ico (Matrix.perronRoot (ofdmaMatrix net)) 1,
            c ∈ Set.Ioo (0 : ℝ) 1 ∧
              ∀ x₁ ∈ OrthantMonotone.nonnegOrthant (Fin 2),
                ∀ (norm : Seminorm ℝ (Fin 2 → ℝ)), IsVectorNorm norm →
                  ConvergesGeometrically norm (fun n ↦ (ofdmaMap net)^[n] x₁) xStar c := by
  intro net
  have hrho : Matrix.perronRoot (ofdmaMatrix net) < 1 :=
    perronRoot_ofdmaFinTwoNet_lt_one 100 (by norm_num)
  obtain ⟨xStar, hxStar_pos, hfix, huniq, c, hc_Ico, hc_Ioo, hgeom⟩ :=
    ofdmaMap_convergesGeometrically net hrho
  have hgt_one : 1 < xStar 0 := by
    have hsi := (ofdmaMap_isPositiveConcave net).isStandardInterference
    have h0_nn : (0 : Fin 2 → ℝ) ∈ OrthantMonotone.nonnegOrthant (Fin 2) :=
      OrthantMonotone.zero_mem_nonnegOrthant (Fin 2)
    have hmono := hsi.mono xStar 0 h0_nn (fun i ↦ (hxStar_pos i).le) 0
    rw [hfix] at hmono
    have hinterf0 : ofdmaInterf net 0 0 0 = 100 := by
      rw [ofdmaInterf_apply]
      simp [net]
    have hmap0 : ofdmaMap net 0 0 = Real.log 2 / (4 * Real.log (1 + 1 / 100)) := by
      rw [ofdmaMap_apply]
      simp only [net, ofdmaFinTwoNet_U_b, Finset.sum_singleton, ofdmaFinTwoNet_d,
        ofdmaFinTwoNet_R, ofdmaRate_apply, ofdmaFinTwoNet_bw, ofdmaFinTwoNet_p,
        ofdmaFinTwoNet_g, mul_one, one_mul]
      rw [hinterf0]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have hlog_pos : 0 < Real.log (1 + 1 / 100) := Real.log_pos (by norm_num)
    have hlog_le : Real.log (1 + 1 / 100) ≤ (1 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 100)
      linarith
    have hden_le : 4 * Real.log (1 + 1 / 100) ≤ 1 / 25 := by linarith
    have hden_pos : 0 < 4 * Real.log (1 + 1 / 100) := by positivity
    have hdiv_ge : Real.log 2 / (1 / 25 : ℝ) ≤ Real.log 2 / (4 * Real.log (1 + 1 / 100)) :=
      div_le_div_of_nonneg_left (Real.log_nonneg one_le_two) hden_pos hden_le
    have h1_lt : (1 : ℝ) < Real.log 2 / (1 / 25 : ℝ) := by
      have h25 : (1 : ℝ) < 25 * Real.log 2 := by linarith [half_lt_log_two]
      linarith [show Real.log 2 / (1 / 25 : ℝ) = 25 * Real.log 2 by ring]
    rw [← hmap0] at hdiv_ge
    exact h1_lt.trans_le (hdiv_ge.trans hmono)
  exact ⟨hrho, xStar, hxStar_pos, hfix, hgt_one, huniq, c, hc_Ico, hc_Ioo, hgeom⟩

end Witnesses

end Papers.arxiv_2110_11055
