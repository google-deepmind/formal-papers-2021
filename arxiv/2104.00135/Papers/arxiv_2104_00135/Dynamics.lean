module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amie Albrecht, Phil Howlett, Peter Pudney
   (compiled TeX header order: Phil Howlett, Peter Pudney, Amie Albrecht), "Optimal driving
   strategies for a fleet of trains on level track with prescribed intermediate signal times and
   safe separation", arXiv:2104.00135v4, https://arxiv.org/abs/2104.00135.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Track Geometry, Point-Mass Train Equations of Motion, and Auxiliary Speed Functions

This module formalizes the physical and analytical foundations of point-mass train control on a
partitioned track from `arXiv:2104.00135v4` under standard Lean axioms: track partitions and
overlapping signal segments ($\mathfrak{S}_j = [x_{j-1}, x_{j+1}]$), general convex-power
resistance $r(v)$ with auxiliary functions $\varphi(v) = v r(v)$, $\psi(v) = v^2 r'(v)$ and optimal
speeds $U_b, U_s, U_s^\dag$, full train performance models $(r, H, K)$ with limiting speed
$V_{\sup}$ and concrete rolling stock (`class385Train`, `altTrain`, `glasgowEdinburghTrack`),
piecewise-smooth point-mass equations of motion (`RealisticTrajectory`, `tractiveCost`,
speed-domain phase integrals), and the position-to-time bijection `elapsedTimeProfile`.

## Main declarations

* `Papers.arxiv_2104_00135.TrackPartition`, `glasgowEdinburghTrack`
* `Papers.arxiv_2104_00135.TrainResistance`, `TrainResistance.phi`, `psi`, `phiDeriv`,
  `brakingSpeed`, `switchingSpeed`, `rapidSwitchingSpeed`
* `Papers.arxiv_2104_00135.TrainPerformance`, `TrainPerformance.vSup`, `davisResistance`,
  `powerLimitedTrain`, `class385Train`, `altTrain`
* `Papers.arxiv_2104_00135.RealisticTrajectory`, `tractiveCost`, `elapsedTimeProfile`

## Source correspondence

* `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`):
  * §1.1–§1.2 (lines 154–163), §10 Table 3 (lines 611–630): `TrackPartition`,
    `TrackPartition.trackLength`, `TrackPartition.sectionLength`, `TrackPartition.signalSegment`,
    `TrackPartition.signalSegment_eq_union`, `glasgowEdinburghTrack`.
  * §1.3 (lines 164–180), Eqs. (1)–(3): `TrainResistance`, `TrainResistance.phi`,
    `TrainResistance.psi`, `TrainResistance.strictMonoOn_resistance`,
    `TrainResistance.strictMonoOn_psi`, `RealisticTrajectory`, `tractiveCost`.
  * §1.4 (lines 181–240), Eqs. (6)–(13), Appendix A.1 (lines 1328–1411), Eqs. (59)–(61):
    `TrainResistance.brakingSpeed`, `TrainResistance.switchingSpeed`,
    `TrainResistance.rapidSwitchingSpeed`, `TrainResistance.rapidSwitchingSpeed_brakingSpeed`,
    `TrainResistance.psi_eq_rapidTransit_iff`, `TrainResistance.lt_rapidTransit_drivingSpeed_iff`,
    `accelTimeIntegrand`, `accelDistIntegrand`, `accelCostIntegrand`, `coastTimeIntegrand`,
    `coastDistIntegrand`, `brakeTimeIntegrand`, `brakeDistIntegrand`.
  * §1.10 (lines 317–334), §10 (lines 606–645): `TrainPerformance`,
    `TrainPerformance.vSup`, `davisResistance`, `powerLimitedBound`, `powerLimitedTrain`,
    `class385Train`, `altTrain`, `class385Train_vSup_bounds`,
    `class385Train_brakingSpeed_thirty_bounds`.
  * §11.1 (lines 1124–1147), Eq. (42): `elapsedTimeProfile`,
    `hasDerivWithinAt_elapsedTimeProfile`, `strictMonoOn_elapsedTimeProfile`,
    `bijOn_elapsedTimeProfile`, `RealisticTrajectory.elapsed_eq_elapsedTimeProfile` (piecewise
    phase integrals and inverse speed profiles in `SectionProfile.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_00135

/-! ### Track Partition and Signal-Location Segments -/

/-- Partition of a level track of length $X = x_n$ by $n + 1$ strictly ordered signals
$0 = x_0 < x_1 < \dots < x_n$. -/
@[ext]
structure TrackPartition (n : ℕ) where
  /-- Signal coordinate $x_j$ in metres for signal index $j \in \{0, \dots, n\}$. -/
  signalPos : Fin (n + 1) → ℝ
  /-- The origin of the track is placed at the initial signal $x_0 = 0$. -/
  signalPos_zero : signalPos 0 = 0
  /-- Signal coordinates increase strictly along the direction of travel. -/
  strictMono_signalPos : StrictMono signalPos

attribute [simp] TrackPartition.signalPos_zero

/-- Left endpoint index (zero-based $j$) in `Fin (n + 1)` of interior signal segment `j`. -/
def segmentStartIdx {n : ℕ} (j : Fin (n - 1)) : Fin (n + 1) := ⟨j.val, by omega⟩
/-- Interior signal index (zero-based $j + 1$) in `Fin (n + 1)` of interior signal segment `j`. -/
def segmentMidIdx {n : ℕ} (j : Fin (n - 1)) : Fin (n + 1) := ⟨j.val + 1, by omega⟩
/-- Right endpoint index (zero-based $j + 2$) in `Fin (n + 1)` of interior signal segment `j`. -/
def segmentEndIdx {n : ℕ} (j : Fin (n - 1)) : Fin (n + 1) := ⟨j.val + 2, by omega⟩

@[simp, grind =]
theorem val_segmentStartIdx {n : ℕ} (j : Fin (n - 1)) : (segmentStartIdx j).val = j.val := by rfl
@[simp, grind =]
theorem val_segmentMidIdx {n : ℕ} (j : Fin (n - 1)) : (segmentMidIdx j).val = j.val + 1 := by rfl
@[simp, grind =]
theorem val_segmentEndIdx {n : ℕ} (j : Fin (n - 1)) : (segmentEndIdx j).val = j.val + 2 := by rfl

/-- Strict ordering between the start and midpoint indices of an interior signal segment. -/
theorem segmentStartIdx_lt_mid {n : ℕ} (j : Fin (n - 1)) :
    segmentStartIdx j < segmentMidIdx j := by change j.val < j.val + 1; omega
/-- Strict ordering between the midpoint and end indices of an interior signal segment. -/
theorem segmentMidIdx_lt_end {n : ℕ} (j : Fin (n - 1)) :
    segmentMidIdx j < segmentEndIdx j := by change j.val + 1 < j.val + 2; omega

namespace TrackPartition
variable {n : ℕ}

/-- Monotonicity of signal coordinates on `Fin (n + 1)`. -/
theorem monotone_signalPos (P : TrackPartition n) : Monotone P.signalPos :=
  P.strictMono_signalPos.monotone
/-- Every signal location on a `TrackPartition` is non-negative. -/
theorem signalPos_nonneg (P : TrackPartition n) (j : Fin (n + 1)) : 0 ≤ P.signalPos j :=
  P.signalPos_zero ▸ P.monotone_signalPos (Fin.zero_le j)
/-- Every signal strictly after the initial signal has a strictly positive coordinate. -/
theorem signalPos_pos_of_ne_zero (P : TrackPartition n) {j : Fin (n + 1)} (hj : j ≠ 0) :
    0 < P.signalPos j := P.signalPos_zero ▸ P.strictMono_signalPos (Fin.pos_of_ne_zero hj)
/-- Adjacent signal coordinates satisfy $x_j < x_{j+1}$. -/
theorem signalPos_castSucc_lt_succ (P : TrackPartition n) (j : Fin n) :
    P.signalPos j.castSucc < P.signalPos j.succ := P.strictMono_signalPos Fin.castSucc_lt_succ

/-- Total track length $X = x_n$ of the partitioned corridor. -/
def trackLength (P : TrackPartition n) : ℝ := P.signalPos (Fin.last n)
/-- Unfolding lemma for `TrackPartition.trackLength`. -/
theorem trackLength_def (P : TrackPartition n) : P.trackLength = P.signalPos (Fin.last n) := by rfl
/-- Total track length is always non-negative. -/
theorem trackLength_nonneg (P : TrackPartition n) : 0 ≤ P.trackLength :=
  P.signalPos_nonneg (Fin.last n)
/-- Total track length is strictly positive whenever the track has at least one section. -/
theorem trackLength_pos (P : TrackPartition n) (hn : 1 ≤ n) : 0 < P.trackLength := by
  refine P.signalPos_pos_of_ne_zero fun h ↦ ?_
  have hval : (Fin.last n).val = 0 := congrArg Fin.val h
  simp only [Fin.val_last] at hval; omega
/-- Every signal coordinate is bounded above by the total track length. -/
theorem signalPos_le_trackLength (P : TrackPartition n) (j : Fin (n + 1)) :
    P.signalPos j ≤ P.trackLength := P.monotone_signalPos (Fin.le_last j)

/-- Length $x_{j+1} - x_j$ of the $j$-th track section $[x_j, x_{j+1}]$. -/
def sectionLength (P : TrackPartition n) (j : Fin n) : ℝ :=
  P.signalPos j.succ - P.signalPos j.castSucc
/-- Unfolding lemma for `TrackPartition.sectionLength`. -/
theorem sectionLength_def (P : TrackPartition n) (j : Fin n) :
    P.sectionLength j = P.signalPos j.succ - P.signalPos j.castSucc := by rfl
/-- Every track section has strictly positive length. -/
theorem sectionLength_pos (P : TrackPartition n) (j : Fin n) : 0 < P.sectionLength j :=
  sub_pos.mpr (P.signalPos_castSucc_lt_succ j)

/-- The sum of all $n$ section lengths equals the total track length $X = x_n$. -/
theorem sum_sectionLength (P : TrackPartition n) :
    ∑ j : Fin n, P.sectionLength j = P.trackLength := by
  have htel {m : ℕ} (f : Fin (m + 1) → ℝ) :
      ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp_rw [← Fin.castSucc_succ]
      rw [ih (fun i ↦ f i.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring
  rw [show ∑ j : Fin n, P.sectionLength j = P.signalPos (Fin.last n) - P.signalPos 0 from
    htel P.signalPos, P.signalPos_zero, sub_zero, P.trackLength_def]

/-- Closed spatial interval $[x_j, x_{j+1}]$ of the $j$-th track section. -/
def sectionInterval (P : TrackPartition n) (j : Fin n) : Set ℝ :=
  Set.Icc (P.signalPos j.castSucc) (P.signalPos j.succ)
/-- Two-section signal-location segment $[x_{j-1}, x_{j+1}]$ around interior signal $j + 1$. -/
def signalSegment (P : TrackPartition n) (j : Fin (n - 1)) : Set ℝ :=
  Set.Icc (P.signalPos (segmentStartIdx j)) (P.signalPos (segmentEndIdx j))
/-- Unfolding lemma for `TrackPartition.signalSegment`. -/
theorem signalSegment_def (P : TrackPartition n) (j : Fin (n - 1)) :
    P.signalSegment j =
      Set.Icc (P.signalPos (segmentStartIdx j)) (P.signalPos (segmentEndIdx j)) := by rfl

/-- Decomposition $[x_{j-1}, x_j] \cup [x_j, x_{j+1}] = [x_{j-1}, x_{j+1}]$ of each interior
signal-location segment into its two constituent adjacent track sections. -/
theorem signalSegment_eq_union (P : TrackPartition n) (j : Fin (n - 1)) :
    Set.Icc (P.signalPos (segmentStartIdx j)) (P.signalPos (segmentMidIdx j)) ∪
      Set.Icc (P.signalPos (segmentMidIdx j)) (P.signalPos (segmentEndIdx j)) =
      P.signalSegment j :=
  Set.Icc_union_Icc_eq_Icc (P.strictMono_signalPos (segmentStartIdx_lt_mid j)).le
    (P.strictMono_signalPos (segmentMidIdx_lt_end j)).le
end TrackPartition

/-- Nominal station coordinates (in metres) on the Glasgow Queen Street to Edinburgh Waverley
corridor: GLQ ($0$), BBG ($5140$), LNZ ($9980$), CRO ($18350$), FKK ($34820$), PMT ($40250$),
LIN ($47590$), WGJ ($55610$), HYM ($73010$), and EDB ($75700$). -/
@[expose] def glasgowEdinburghPos : Fin 10 → ℝ :=
  ![0, 5140, 9980, 18350, 34820, 40250, 47590, 55610, 73010, 75700]

/-- Concrete 9-section `TrackPartition` for the Glasgow Queen Street to Edinburgh Waverley
corridor. -/
@[expose] def glasgowEdinburghTrack : TrackPartition 9 where
  signalPos := glasgowEdinburghPos
  signalPos_zero := by simp [glasgowEdinburghPos]
  strictMono_signalPos := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    fin_cases j <;> norm_num [glasgowEdinburghPos]

@[grind =] theorem glasgowEdinburghTrack_signalPos_zero :
    glasgowEdinburghTrack.signalPos 0 = 0 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_one :
    glasgowEdinburghTrack.signalPos 1 = 5140 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_two :
    glasgowEdinburghTrack.signalPos 2 = 9980 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_three :
    glasgowEdinburghTrack.signalPos 3 = 18350 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_four :
    glasgowEdinburghTrack.signalPos 4 = 34820 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_five :
    glasgowEdinburghTrack.signalPos 5 = 40250 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_six :
    glasgowEdinburghTrack.signalPos 6 = 47590 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_seven :
    glasgowEdinburghTrack.signalPos 7 = 55610 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_eight :
    glasgowEdinburghTrack.signalPos 8 = 73010 := by rfl
@[simp, grind =] theorem glasgowEdinburghTrack_signalPos_nine :
    glasgowEdinburghTrack.signalPos 9 = 75700 := by rfl
/-- Total length of the Glasgow Queen Street to Edinburgh Waverley corridor ($75\,700\text{ m}$). -/
@[simp, grind =] theorem glasgowEdinburghTrack_trackLength :
    glasgowEdinburghTrack.trackLength = 75700 := by rfl

/-! ### General Resistance Model and Auxiliary Speed Functions -/

/-- General speed-dependent mechanical resistance per unit mass $r(v)$, assuming differentiability
on $[0, \infty)$, non-negative static resistance $r(0) \ge 0$, strict convexity of resistive power
per unit mass $\varphi(v) = v r(v)$ on $[0, \infty)$, and $r(v) \to \infty$ as $v \to \infty$. -/
@[ext]
structure TrainResistance where
  /-- Specific mechanical resistance per unit mass $r(v)$ as a function of speed $v$. -/
  resistance : ℝ → ℝ
  /-- Differentiability of $r$ at every non-negative speed $v \ge 0$. -/
  differentiableOn_resistance : ∀ v : ℝ, 0 ≤ v → DifferentiableAt ℝ resistance v
  /-- Non-negativity of static resistance $r(0) \ge 0$ at rest. -/
  nonneg_resistance_zero : 0 ≤ resistance 0
  /-- Strict convexity of $\varphi(v) = v r(v)$ on $[0, \infty)$. -/
  strictConvexOn_phi : StrictConvexOn ℝ (Set.Ici 0) (fun v ↦ v * resistance v)
  /-- Unbounded growth $r(v) \to \infty$ as $v \to \infty$. -/
  tendsto_resistance_atTop : Filter.Tendsto resistance Filter.atTop Filter.atTop

namespace TrainResistance

/-- Resistive tractive power per unit mass $\varphi(v) = v r(v)$. -/
def phi (R : TrainResistance) (v : ℝ) : ℝ := v * R.resistance v
/-- Auxiliary cost-sensitivity function $\psi(v) = v^2 r'(v)$. -/
noncomputable def psi (R : TrainResistance) (v : ℝ) : ℝ := v ^ 2 * deriv R.resistance v
/-- Derivative $\varphi'(v)$ of $\varphi(v) = v r(v)$. -/
noncomputable def phiDeriv (R : TrainResistance) (v : ℝ) : ℝ := deriv R.phi v
/-- Unfolding lemma for `TrainResistance.phi`. -/
theorem phi_def (R : TrainResistance) (v : ℝ) : R.phi v = v * R.resistance v := by rfl
/-- Unfolding lemma for `TrainResistance.psi`. -/
theorem psi_def (R : TrainResistance) (v : ℝ) : R.psi v = v ^ 2 * deriv R.resistance v := by rfl
/-- Unfolding lemma for `TrainResistance.phiDeriv`. -/
theorem phiDeriv_def (R : TrainResistance) (v : ℝ) : R.phiDeriv v = deriv R.phi v := by rfl
@[simp, grind =] theorem phi_zero (R : TrainResistance) : R.phi 0 = 0 := by simp [phi]
@[simp, grind =] theorem psi_zero (R : TrainResistance) : R.psi 0 = 0 := by simp [psi]
/-- Continuity of $r$ on $[0, \infty)$. -/
theorem continuousOn_resistance (R : TrainResistance) : ContinuousOn R.resistance (Set.Ici 0) :=
  fun v hv ↦ (R.differentiableOn_resistance v hv).continuousAt.continuousWithinAt
/-- Exact derivative formula $\varphi'(v) = r(v) + v r'(v)$ via `HasDerivAt` for $v \ge 0$. -/
theorem hasDerivAt_phi (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt R.phi (R.resistance v + v * deriv R.resistance v) v := by
  have hd := (hasDerivAt_id v).fun_mul (R.differentiableOn_resistance v hv).hasDerivAt
  rw [id_eq, one_mul] at hd; exact hd
/-- Differentiability of $\varphi$ at every non-negative speed $v \ge 0$. -/
theorem differentiableAt_phi (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) :
    DifferentiableAt ℝ R.phi v := (R.hasDerivAt_phi hv).differentiableAt
/-- Product-rule formula $\varphi'(v) = r(v) + v r'(v)$ for all $v \ge 0$. -/
theorem phiDeriv_eq (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) :
    R.phiDeriv v = R.resistance v + v * deriv R.resistance v := (R.hasDerivAt_phi hv).deriv
@[simp, grind =]
theorem phiDeriv_zero (R : TrainResistance) : R.phiDeriv 0 = R.resistance 0 := by
  rw [R.phiDeriv_eq le_rfl]; ring
/-- Legendre-type identity $\psi(v) = v \varphi'(v) - \varphi(v)$ for all $v \ge 0$. -/
theorem psi_eq_mul_phiDeriv_sub_phi (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) :
    R.psi v = v * R.phiDeriv v - R.phi v := by rw [R.phiDeriv_eq hv, phi, psi]; ring
/-- Additive decomposition $\varphi(v) + \psi(v) = v \varphi'(v)$ for all $v \ge 0$. -/
theorem phi_add_psi (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) :
    R.phi v + R.psi v = v * R.phiDeriv v := by rw [R.psi_eq_mul_phiDeriv_sub_phi hv]; ring
private lemma slope_phi_zero (R : TrainResistance) {v : ℝ} (hv : 0 < v) :
    slope R.phi 0 v = R.resistance v := by
  rw [slope_def_field, R.phi_zero, sub_zero, sub_zero, phi, mul_div_cancel_left₀ _ hv.ne']
/-- Strict convexity of `R.phi` on $[0, \infty)$. -/
theorem strictConvexOn_phi' (R : TrainResistance) : StrictConvexOn ℝ (Set.Ici 0) R.phi :=
  R.strictConvexOn_phi
/-- Strict monotonicity of $r(v)$ on $[0, \infty)$, deduced from strict convexity of $\varphi$. -/
theorem strictMonoOn_resistance (R : TrainResistance) : StrictMonoOn R.resistance (Set.Ici 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  rcases eq_or_lt_of_le (show 0 ≤ v₁ from hv₁) with rfl | hv₁_pos
  · have hslope := R.strictConvexOn_phi'.deriv_lt_slope h0 hv₂ hlt (R.differentiableAt_phi le_rfl)
    rwa [← phiDeriv_def, R.phiDeriv_zero, R.slope_phi_zero hlt] at hslope
  · have hv₂_pos : 0 < v₂ := hv₁_pos.trans hlt
    have hsec := R.strictConvexOn_phi'.secant_strict_mono h0 hv₁ hv₂ hv₁_pos.ne' hv₂_pos.ne' hlt
    rwa [← slope_def_field, ← slope_def_field, R.slope_phi_zero hv₁_pos,
      R.slope_phi_zero hv₂_pos] at hsec
/-- Monotonicity of $r(v)$ on $[0, \infty)$. -/
theorem monotoneOn_resistance (R : TrainResistance) : MonotoneOn R.resistance (Set.Ici 0) :=
  R.strictMonoOn_resistance.monotoneOn
/-- Non-negativity $r(v) \ge 0$ for all $v \ge 0$. -/
theorem resistance_nonneg (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ R.resistance v :=
  R.nonneg_resistance_zero.trans (R.monotoneOn_resistance le_rfl hv hv)
/-- Strict positivity $r(v) > 0$ for every positive speed $v > 0$. -/
theorem resistance_pos (R : TrainResistance) {v : ℝ} (hv : 0 < v) : 0 < R.resistance v :=
  R.nonneg_resistance_zero.trans_lt (R.strictMonoOn_resistance le_rfl hv.le hv)
/-- Non-negativity $\varphi(v) \ge 0$ for all $v \ge 0$. -/
theorem phi_nonneg (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ R.phi v :=
  mul_nonneg hv (R.resistance_nonneg hv)
/-- Strict positivity $\varphi(v) > 0$ for every positive speed $v > 0$. -/
theorem phi_pos (R : TrainResistance) {v : ℝ} (hv : 0 < v) : 0 < R.phi v :=
  mul_pos hv (R.resistance_pos hv)
/-- Strict monotonicity of $\varphi(v) = v r(v)$ on $[0, \infty)$. -/
theorem strictMonoOn_phi (R : TrainResistance) : StrictMonoOn R.phi (Set.Ici 0) :=
  fun _ hv₁ _ _ hlt ↦ (mul_le_mul_of_nonneg_left (R.monotoneOn_resistance hv₁
    (hv₁.trans hlt.le) hlt.le) hv₁).trans_lt (mul_lt_mul_of_pos_right hlt
    (R.resistance_pos (lt_of_le_of_lt hv₁ hlt)))
/-- Strict monotonicity of $\varphi'(v)$ on $[0, \infty)$. -/
theorem strictMonoOn_phiDeriv (R : TrainResistance) : StrictMonoOn R.phiDeriv (Set.Ici 0) :=
  R.strictConvexOn_phi'.strictMonoOn_deriv fun _ hv ↦ R.differentiableAt_phi hv
/-- Monotonicity of $\varphi'(v)$ on $[0, \infty)$. -/
theorem monotoneOn_phiDeriv (R : TrainResistance) : MonotoneOn R.phiDeriv (Set.Ici 0) :=
  R.strictMonoOn_phiDeriv.monotoneOn
/-- Non-negativity $\varphi'(v) \ge 0$ for all $v \ge 0$. -/
theorem phiDeriv_nonneg (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ R.phiDeriv v :=
  (R.phiDeriv_zero ▸ R.nonneg_resistance_zero).trans (R.monotoneOn_phiDeriv le_rfl hv hv)
/-- Strict positivity $\varphi'(v) > 0$ for every positive speed $v > 0$. -/
theorem phiDeriv_pos (R : TrainResistance) {v : ℝ} (hv : 0 < v) : 0 < R.phiDeriv v :=
  (R.phiDeriv_zero ▸ R.nonneg_resistance_zero).trans_lt (R.strictMonoOn_phiDeriv le_rfl hv.le hv)
/-- Lower difference inequality $v_1 (\varphi'(v_2) - \varphi'(v_1)) < \psi(v_2) - \psi(v_1)$ for
$0 \le v_1 < v_2$. -/
theorem mul_phiDeriv_sub_lt_psi_sub (R : TrainResistance) {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hlt : v₁ < v₂) :
    v₁ * (R.phiDeriv v₂ - R.phiDeriv v₁) < R.psi v₂ - R.psi v₁ := by
  have hv₂ : 0 ≤ v₂ := hv₁.trans hlt.le
  have hslope := R.strictConvexOn_phi'.slope_lt_deriv hv₁ hv₂ hlt (R.differentiableAt_phi hv₂)
  rw [← phiDeriv_def, slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), mul_comm] at hslope
  rw [R.psi_eq_mul_phiDeriv_sub_phi hv₁, R.psi_eq_mul_phiDeriv_sub_phi hv₂]; linarith
/-- Upper difference inequality $\psi(v_2) - \psi(v_1) < v_2 (\varphi'(v_2) - \varphi'(v_1))$ for
$0 \le v_1 < v_2$. -/
theorem psi_sub_lt_mul_phiDeriv_sub (R : TrainResistance) {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hlt : v₁ < v₂) :
    R.psi v₂ - R.psi v₁ < v₂ * (R.phiDeriv v₂ - R.phiDeriv v₁) := by
  have hv₂ : 0 ≤ v₂ := hv₁.trans hlt.le
  have hslope := R.strictConvexOn_phi'.deriv_lt_slope hv₁ hv₂ hlt (R.differentiableAt_phi hv₁)
  rw [← phiDeriv_def, slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt), mul_comm] at hslope
  rw [R.psi_eq_mul_phiDeriv_sub_phi hv₁, R.psi_eq_mul_phiDeriv_sub_phi hv₂]; linarith
/-- Strict monotonicity of $\psi(v) = v^2 r'(v)$ on $[0, \infty)$. -/
theorem strictMonoOn_psi (R : TrainResistance) : StrictMonoOn R.psi (Set.Ici 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hdiff_pos : 0 < R.phiDeriv v₂ - R.phiDeriv v₁ :=
    sub_pos.mpr (R.strictMonoOn_phiDeriv hv₁ hv₂ hlt)
  linarith [R.mul_phiDeriv_sub_lt_psi_sub hv₁ hlt, mul_nonneg hv₁ hdiff_pos.le]
/-- Monotonicity of $\psi(v)$ on $[0, \infty)$. -/
theorem monotoneOn_psi (R : TrainResistance) : MonotoneOn R.psi (Set.Ici 0) :=
  R.strictMonoOn_psi.monotoneOn
/-- Non-negativity $\psi(v) \ge 0$ for all $v \ge 0$. -/
theorem psi_nonneg (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ R.psi v := by
  rw [← R.psi_zero]; exact R.monotoneOn_psi le_rfl hv hv
/-- Strict positivity $\psi(v) > 0$ for every positive speed $v > 0$. -/
theorem psi_pos (R : TrainResistance) {v : ℝ} (hv : 0 < v) : 0 < R.psi v := by
  rw [← R.psi_zero]; exact R.strictMonoOn_psi le_rfl hv.le hv
/-- Strict positivity $r'(v) > 0$ of the resistance derivative at every positive speed $v > 0$. -/
theorem deriv_resistance_pos (R : TrainResistance) {v : ℝ} (hv : 0 < v) :
    0 < deriv R.resistance v := pos_of_mul_pos_right (R.psi_pos hv) (sq_nonneg v)

/-! #### Optimal Braking, Switching, and Rapid-Transit Switching Speeds -/

/-- Optimal braking speed $U_b(v) = \psi(v) / \varphi'(v)$ at which a long-haul optimal strategy
switches from coasting to maximum braking. -/
noncomputable def brakingSpeed (R : TrainResistance) (v : ℝ) : ℝ :=
  if v = 0 then 0 else R.psi v / R.phiDeriv v
/-- Unfolding lemma for `TrainResistance.brakingSpeed`. -/
theorem brakingSpeed_def (R : TrainResistance) (v : ℝ) :
    R.brakingSpeed v = if v = 0 then 0 else R.psi v / R.phiDeriv v := by rfl
/-- Positive-speed quotient formula $U_b(v) = \psi(v) / \varphi'(v)$ for $v > 0$. -/
theorem brakingSpeed_of_pos (R : TrainResistance) {v : ℝ} (hv : 0 < v) :
    R.brakingSpeed v = R.psi v / R.phiDeriv v := by rw [R.brakingSpeed_def]; simp [hv.ne']
@[simp, grind =]
theorem brakingSpeed_zero (R : TrainResistance) : R.brakingSpeed 0 = 0 := by
  rw [R.brakingSpeed_def]; simp
/-- Non-negativity $U_b(v) \ge 0$ for all $v \ge 0$. -/
theorem brakingSpeed_nonneg (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ R.brakingSpeed v := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  · rw [R.brakingSpeed_of_pos hv_pos]
    exact div_nonneg (R.psi_nonneg hv) (R.phiDeriv_nonneg hv)
/-- Strict positivity $U_b(v) > 0$ for every positive driving speed $v > 0$. -/
theorem brakingSpeed_pos (R : TrainResistance) {v : ℝ} (hv : 0 < v) : 0 < R.brakingSpeed v := by
  rw [R.brakingSpeed_of_pos hv]
  exact div_pos (R.psi_pos hv) (R.phiDeriv_pos hv)
/-- Exact gap formula $v - U_b(v) = \varphi(v) / \varphi'(v)$ for $v > 0$. -/
theorem sub_brakingSpeed (R : TrainResistance) {v : ℝ} (hv : 0 < v) :
    v - R.brakingSpeed v = R.phi v / R.phiDeriv v := by
  rw [R.brakingSpeed_of_pos hv, sub_div' (R.phiDeriv_pos hv).ne', ← R.phi_add_psi hv.le]; ring
/-- The optimal braking speed is strictly below the driving speed: $U_b(v) < v$ for $v > 0$. -/
theorem brakingSpeed_lt_self (R : TrainResistance) {v : ℝ} (hv : 0 < v) :
    R.brakingSpeed v < v := by
  linarith [show 0 < v - R.brakingSpeed v from
    R.sub_brakingSpeed hv ▸ div_pos (R.phi_pos hv) (R.phiDeriv_pos hv)]
/-- First-order optimality cancellation $\varphi'(v) U_b(v) - \psi(v) = 0$ for $v > 0$. -/
theorem phiDeriv_mul_brakingSpeed_sub_psi (R : TrainResistance) {v : ℝ} (hv : 0 < v) :
    R.phiDeriv v * R.brakingSpeed v - R.psi v = 0 := by
  rw [R.brakingSpeed_of_pos hv, mul_div_cancel₀ _ (R.phiDeriv_pos hv).ne', sub_self]
/-- Reciprocal gap identity $\varphi(v) / (v - U_b(v)) = \varphi'(v)$ for $v > 0$. -/
theorem phi_div_sub_brakingSpeed (R : TrainResistance) {v : ℝ} (hv : 0 < v) :
    R.phi v / (v - R.brakingSpeed v) = R.phiDeriv v := by
  rw [R.sub_brakingSpeed hv, div_div_eq_mul_div, mul_div_cancel_left₀ _ (R.phi_pos hv).ne']

/-- Optimal section-transition speed $U_s(v, w) = (\psi(v) - \psi(w)) / (\varphi'(v) - \varphi'(w))$
for $v \ne w$ (with continuous diagonal value $U_s(v, v) = v$ when no speed transition occurs at an
unconstrained intermediate signal). -/
noncomputable def switchingSpeed (R : TrainResistance) (v w : ℝ) : ℝ :=
  if v = w then v else (R.psi v - R.psi w) / (R.phiDeriv v - R.phiDeriv w)
/-- Unfolding lemma for `TrainResistance.switchingSpeed`. -/
theorem switchingSpeed_def (R : TrainResistance) (v w : ℝ) :
    R.switchingSpeed v w =
      if v = w then v else (R.psi v - R.psi w) / (R.phiDeriv v - R.phiDeriv w) := by rfl
/-- Diagonal identity $U_s(v, v) = v$. -/
@[simp, grind =] theorem switchingSpeed_self (R : TrainResistance) (v : ℝ) :
    R.switchingSpeed v v = v := by simp [switchingSpeed]
/-- Distinct-speed quotient formula for `TrainResistance.switchingSpeed`. -/
theorem switchingSpeed_of_ne (R : TrainResistance) {v w : ℝ} (hvw : v ≠ w) :
    R.switchingSpeed v w = (R.psi v - R.psi w) / (R.phiDeriv v - R.phiDeriv w) := by
  rw [R.switchingSpeed_def]; simp [hvw]
/-- Symmetry $U_s(v, w) = U_s(w, v)$ of the section-transition switching speed. -/
theorem switchingSpeed_comm (R : TrainResistance) (v w : ℝ) :
    R.switchingSpeed v w = R.switchingSpeed w v := by
  by_cases hvw : v = w
  · subst hvw; rfl
  · rw [R.switchingSpeed_of_ne hvw, R.switchingSpeed_of_ne (Ne.symm hvw),
      ← neg_sub (R.psi v), ← neg_sub (R.phiDeriv v), neg_div_neg_eq]
/-- Non-vanishing denominator $\varphi'(v) - \varphi'(w) \ne 0$ for distinct non-negative speeds. -/
theorem phiDeriv_sub_ne_zero (R : TrainResistance) {v w : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hvw : v ≠ w) : R.phiDeriv v - R.phiDeriv w ≠ 0 :=
  sub_ne_zero.mpr (R.strictMonoOn_phiDeriv.injOn.ne hv hw hvw)
/-- Strict betweenness $v < U_s(v, w) < w$ whenever $0 \le v < w$. -/
theorem lt_switchingSpeed_and_lt (R : TrainResistance) {v w : ℝ} (hv : 0 ≤ v) (hvw : v < w) :
    v < R.switchingSpeed v w ∧ R.switchingSpeed v w < w := by
  have hden : 0 < R.phiDeriv w - R.phiDeriv v :=
    sub_pos.mpr (R.strictMonoOn_phiDeriv hv (hv.trans hvw.le) hvw)
  rw [R.switchingSpeed_comm v w, R.switchingSpeed_of_ne hvw.ne']
  exact ⟨(lt_div_iff₀ hden).mpr (R.mul_phiDeriv_sub_lt_psi_sub hv hvw),
    (div_lt_iff₀ hden).mpr (R.psi_sub_lt_mul_phiDeriv_sub hv hvw)⟩
/-- Strict positivity $U_s(v, w) > 0$ whenever $0 \le v$, $0 \le w$, and $v \ne w$. -/
theorem switchingSpeed_pos (R : TrainResistance) {v w : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hvw : v ≠ w) : 0 < R.switchingSpeed v w := by
  rcases lt_or_gt_of_ne hvw with hlt | hgt
  · exact lt_of_le_of_lt hv (R.lt_switchingSpeed_and_lt hv hlt).1
  · rw [R.switchingSpeed_comm]; exact lt_of_le_of_lt hw (R.lt_switchingSpeed_and_lt hw hgt).1
/-- Unconditional strict positivity $U_s(v, w) > 0$ whenever $0 < v$ and $0 < w$. -/
theorem switchingSpeed_pos_of_pos (R : TrainResistance) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    0 < R.switchingSpeed v w := by
  by_cases hvw : v = w
  · subst hvw; simpa using hv
  · exact R.switchingSpeed_pos hv.le hw.le hvw
/-- Upper bound $U_s(v, w) < z$ whenever $0 \le v < z$ and $0 \le w < z$. -/
theorem switchingSpeed_lt_of_lt (R : TrainResistance) {v w z : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hvz : v < z) (hwz : w < z) : R.switchingSpeed v w < z := by
  rcases lt_trichotomy v w with hlt | rfl | hgt
  · exact (R.lt_switchingSpeed_and_lt hv hlt).2.trans hwz
  · simpa using hvz
  · rw [R.switchingSpeed_comm]; exact (R.lt_switchingSpeed_and_lt hw hgt).2.trans hvz
/-- Linear optimality cancellation $(\varphi'(w) - \varphi'(v)) U_s(v, w) + \psi(v) - \psi(w) = 0$
for all non-negative speeds $v, w \ge 0$ (including $v = w$). -/
theorem switchingSpeed_linear_cancel (R : TrainResistance) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (R.phiDeriv w - R.phiDeriv v) * R.switchingSpeed v w + R.psi v - R.psi w = 0 := by
  by_cases hvw : v = w
  · subst hvw; ring
  · rw [R.switchingSpeed_comm v w, R.switchingSpeed_of_ne (Ne.symm hvw),
      mul_div_cancel₀ _ (R.phiDeriv_sub_ne_zero hw hv (Ne.symm hvw))]; ring

/-- Rapid-transit switching speed
$U_s^\dag(u, v, w) = (\varphi(w) u / (w - u) - \psi(v)) / (\varphi(w) / (w - u) - \varphi'(v))$
at the penultimate signal when the final section uses a rapid-transit phase without speedhold. -/
noncomputable def rapidSwitchingSpeed (R : TrainResistance) (u v w : ℝ) : ℝ :=
  (R.phi w * u / (w - u) - R.psi v) / (R.phi w / (w - u) - R.phiDeriv v)
/-- Unfolding lemma for `TrainResistance.rapidSwitchingSpeed`. -/
theorem rapidSwitchingSpeed_def (R : TrainResistance) (u v w : ℝ) :
    R.rapidSwitchingSpeed u v w =
      (R.phi w * u / (w - u) - R.psi v) / (R.phi w / (w - u) - R.phiDeriv v) := by rfl
/-- Strict positivity of the denominator $\varphi(w) / (w - u) - \varphi'(v) > 0$ when
$0 \le v < w$ and $U_b(w) \le u < w$. -/
theorem rapidSwitchingSpeed_denom_pos (R : TrainResistance) {u v w : ℝ}
    (hv : 0 ≤ v) (hvw : v < w) (hu_lo : R.brakingSpeed w ≤ u) (hu_hi : u < w) :
    0 < R.phi w / (w - u) - R.phiDeriv v := by
  have hw : 0 < w := lt_of_le_of_lt hv hvw
  have hquot_ge : R.phiDeriv w ≤ R.phi w / (w - u) := by
    rw [← R.phi_div_sub_brakingSpeed hw]
    exact div_le_div_of_nonneg_left (R.phi_pos hw).le (sub_pos.mpr hu_hi) (sub_le_sub_left hu_lo w)
  linarith [R.strictMonoOn_phiDeriv hv hw.le hvw]
/-- Strict positivity of the denominator $\varphi(w) / (w - u) - \varphi'(v) > 0$ when
$0 \le v \le w$ and $U_b(w) < u < w$. -/
theorem rapidSwitchingSpeed_denom_pos_of_brakingSpeed_lt (R : TrainResistance) {u v w : ℝ}
    (hv : 0 ≤ v) (hvw : v ≤ w) (hu_lo : R.brakingSpeed w < u) (hu_hi : u < w) :
    0 < R.phi w / (w - u) - R.phiDeriv v := by
  have hw : 0 < w := by
    by_contra hw_not_pos
    have hw_eq : w = 0 := le_antisymm (not_lt.mp hw_not_pos) (hv.trans hvw)
    subst hw_eq; rw [R.brakingSpeed_zero] at hu_lo; linarith
  have hwu_pos : 0 < w - u := sub_pos.mpr hu_hi
  have hwu_lt : w - u < w - R.brakingSpeed w := sub_lt_sub_left hu_lo w
  have hquot_gt : R.phiDeriv w < R.phi w / (w - u) := by
    rw [← R.phi_div_sub_brakingSpeed hw]
    exact (div_lt_div_iff_of_pos_left (R.phi_pos hw) (hwu_pos.trans hwu_lt) hwu_pos).mpr hwu_lt
  linarith [R.monotoneOn_phiDeriv hv hw.le hvw]
/-- At the boundary braking speed $u = U_b(w)$ with $w > 0$ and $v \ne w$, the rapid-transit
switching speed $U_s^\dag(U_b(w), v, w)$ reduces identically to $U_s(v, w)$. -/
theorem rapidSwitchingSpeed_brakingSpeed (R : TrainResistance) {v w : ℝ} (hw : 0 < w)
    (hvw : v ≠ w) : R.rapidSwitchingSpeed (R.brakingSpeed w) v w = R.switchingSpeed v w := by
  have hnum : R.phi w * R.brakingSpeed w / (w - R.brakingSpeed w) = R.psi w := by
    calc R.phi w * R.brakingSpeed w / (w - R.brakingSpeed w)
        = (R.phi w / (w - R.brakingSpeed w)) * R.brakingSpeed w := by ring
      _ = R.phiDeriv w * (R.psi w / R.phiDeriv w) := by
          rw [R.phi_div_sub_brakingSpeed hw, R.brakingSpeed_of_pos hw]
      _ = R.psi w := mul_div_cancel₀ _ (R.phiDeriv_pos hw).ne'
  rw [rapidSwitchingSpeed, hnum, R.phi_div_sub_brakingSpeed hw, R.switchingSpeed_comm v w,
    R.switchingSpeed_of_ne hvw.symm]
/-- Linear optimality cancellation for $U_s^\dag(u, v, w)$ whenever its denominator is nonzero. -/
theorem rapidSwitchingSpeed_linear_cancel (R : TrainResistance) {u v w : ℝ}
    (hden : R.phi w / (w - u) - R.phiDeriv v ≠ 0) :
    (R.phi w / (w - u) - R.phiDeriv v) * R.rapidSwitchingSpeed u v w =
      R.phi w * u / (w - u) - R.psi v := by rw [R.rapidSwitchingSpeed_def, mul_div_cancel₀ _ hden]
/-- Algebraic equivalence characterizing the optimal driving speed $V > 0$ of a rapid-transit
strategy with peak speed $v_{\max}$ and braking-onset speed $u \in (0, v_{\max})$. -/
theorem psi_eq_rapidTransit_iff (R : TrainResistance) {u vMax V : ℝ}
    (hu : 0 < u) (huv : u < vMax) (hV : 0 < V) :
    R.psi V = R.phi vMax * u / (vMax - u) ↔
      u = vMax - vMax * R.phi vMax / (R.psi V + R.phi vMax) := by
  have hsub : vMax - u ≠ 0 := (sub_pos.mpr huv).ne'
  have hsum : R.psi V + R.phi vMax ≠ 0 := (add_pos (R.psi_pos hV) (R.phi_pos (hu.trans huv))).ne'
  rw [eq_div_iff hsub]
  constructor <;> intro h
  · have h' : vMax * R.phi vMax / (R.psi V + R.phi vMax) = vMax - u :=
      (div_eq_iff hsum).mpr (by linarith)
    linarith
  · have h' : vMax - u = vMax * R.phi vMax / (R.psi V + R.phi vMax) := by linarith
    rw [eq_div_iff hsum] at h'; linarith
/-- Under the rapid-transit driving-speed relation $\psi(V) = \varphi(v_{\max}) u / (v_{\max} - u)$
with $0 < u < v_{\max}$ and $V > 0$, the optimal driving speed exceeds $v_{\max}$ if and only if
the coast-to-brake speed exceeds $U_b(v_{\max})$. -/
theorem lt_rapidTransit_drivingSpeed_iff (R : TrainResistance) {u vMax V : ℝ}
    (hu : 0 < u) (huv : u < vMax) (hV : 0 < V)
    (hpsi : R.psi V = R.phi vMax * u / (vMax - u)) : vMax < V ↔ R.brakingSpeed vMax < u := by
  have hvMax : 0 < vMax := hu.trans huv
  rw [← R.strictMonoOn_psi.lt_iff_lt hvMax.le hV.le, hpsi, lt_div_iff₀ (sub_pos.mpr huv),
    R.brakingSpeed_of_pos hvMax, div_lt_iff₀ (R.phiDeriv_pos hvMax)]
  have hident := R.phi_add_psi hvMax.le
  constructor <;> intro h
  · exact lt_of_mul_lt_mul_left (a := vMax) (by nlinarith) hvMax.le
  · have hmul := mul_lt_mul_of_pos_left h hvMax; nlinarith

end TrainResistance

/-! ### Full Train Performance Model, Limiting Speed, and Concrete Rolling Stock -/

/-- Complete point-mass train performance specification $(r, H, K)$ combining a convex-power
resistance model with continuous, positive, antitone traction and braking force-per-unit-mass
bounds $H(v)$ and $K(v)$ on $[0, \infty)$ that vanish as $v \to \infty$ and satisfy
$r(0) < H(0)$. -/
@[ext]
structure TrainPerformance extends TrainResistance where
  /-- Maximum tractive force per unit mass $H(v) > 0$ at speed $v \ge 0$. -/
  tractionBound : ℝ → ℝ
  /-- Maximum braking force magnitude per unit mass $K(v) > 0$ at speed $v \ge 0$, so admissible
  applied controls satisfy $-K(v) \le u \le H(v)$. -/
  brakingBound : ℝ → ℝ
  /-- Continuity of the traction bound $H$ on $[0, \infty)$. -/
  continuousOn_tractionBound : ContinuousOn tractionBound (Set.Ici 0)
  /-- Continuity of the braking bound $K$ on $[0, \infty)$. -/
  continuousOn_brakingBound : ContinuousOn brakingBound (Set.Ici 0)
  /-- Strict positivity of maximum tractive acceleration $H(v) > 0$ for all $v \ge 0$. -/
  tractionBound_pos : ∀ {v : ℝ}, 0 ≤ v → 0 < tractionBound v
  /-- Strict positivity of maximum braking magnitude $K(v) > 0$ for all $v \ge 0$. -/
  brakingBound_pos : ∀ {v : ℝ}, 0 ≤ v → 0 < brakingBound v
  /-- Antitone (non-increasing) dependence of $H(v)$ on $[0, \infty)$. -/
  antitoneOn_tractionBound : AntitoneOn tractionBound (Set.Ici 0)
  /-- Antitone (non-increasing) dependence of $K(v)$ on $[0, \infty)$. -/
  antitoneOn_brakingBound : AntitoneOn brakingBound (Set.Ici 0)
  /-- Asymptotic vanishing $H(v) \to 0$ as $v \to \infty$. -/
  tendsto_tractionBound_atTop : Filter.Tendsto tractionBound Filter.atTop (nhds 0)
  /-- Asymptotic vanishing $K(v) \to 0$ as $v \to \infty$. -/
  tendsto_brakingBound_atTop : Filter.Tendsto brakingBound Filter.atTop (nhds 0)
  /-- Positive net starting acceleration $r(0) < H(0)$ at rest. -/
  resistance_zero_lt_tractionBound_zero : resistance 0 < tractionBound 0

namespace TrainPerformance

/-- Strict antitonicity of net maximum acceleration $H(v) - r(v)$ on $[0, \infty)$. -/
theorem strictAntiOn_netMaxAccel (M : TrainPerformance) :
    StrictAntiOn (fun v ↦ M.tractionBound v - M.resistance v) (Set.Ici 0) :=
  fun _ hv₁ _ hv₂ hlt ↦ by
    linarith [M.antitoneOn_tractionBound hv₁ hv₂ hlt.le, M.strictMonoOn_resistance hv₁ hv₂ hlt]
/-- Continuity of net maximum acceleration $H(v) - r(v)$ on $[0, \infty)$. -/
theorem continuousOn_netMaxAccel (M : TrainPerformance) :
    ContinuousOn (fun v ↦ M.tractionBound v - M.resistance v) (Set.Ici 0) :=
  M.continuousOn_tractionBound.sub M.continuousOn_resistance
/-- Continuity of total braking retardation $K(v) + r(v)$ on $[0, \infty)$. -/
theorem continuousOn_brakingPlusResistance (M : TrainPerformance) :
    ContinuousOn (fun v ↦ M.brakingBound v + M.resistance v) (Set.Ici 0) :=
  M.continuousOn_brakingBound.add M.continuousOn_resistance
/-- Existence and uniqueness of the limiting speed $V_{\sup} > 0$ at which maximum tractive
force balances resistance: $H(V_{\sup}) = r(V_{\sup})$. -/
theorem existsUnique_vSup (M : TrainPerformance) :
    ∃! v : ℝ, 0 < v ∧ M.tractionBound v = M.resistance v := by
  let f : ℝ → ℝ := fun v ↦ M.tractionBound v - M.resistance v
  have hf0 : 0 < f 0 := sub_pos.mpr M.resistance_zero_lt_tractionBound_zero
  obtain ⟨V₁, hrV₁, hV₁_ge⟩ := ((M.tendsto_resistance_atTop.eventually_gt_atTop
    (M.tractionBound 0)).and (Filter.eventually_ge_atTop (1 : ℝ))).exists
  have hV₁_nonneg : 0 ≤ V₁ := by linarith
  have hHV₁ : M.tractionBound V₁ ≤ M.tractionBound 0 :=
    M.antitoneOn_tractionBound le_rfl hV₁_nonneg hV₁_nonneg
  have hfV₁ : f V₁ < 0 := by change M.tractionBound V₁ - M.resistance V₁ < 0; linarith
  obtain ⟨v₀, hv₀_mem, hfv₀⟩ := intermediate_value_Icc' hV₁_nonneg
    (M.continuousOn_netMaxAccel.mono Set.Icc_subset_Ici_self) ⟨hfV₁.le, hf0.le⟩
  have hv₀_pos : 0 < v₀ := by
    rcases eq_or_lt_of_le hv₀_mem.1 with rfl | hpos; · linarith
    · exact hpos
  refine ⟨v₀, ⟨hv₀_pos, sub_eq_zero.mp hfv₀⟩, fun w ⟨hw_pos, hfw⟩ ↦ ?_⟩
  exact M.strictAntiOn_netMaxAccel.injOn hw_pos.le hv₀_mem.1
    ((sub_eq_zero.mpr hfw).trans hfv₀.symm)
/-- Unique limiting speed $V_{\sup} > 0$ solving $H(v) = r(v)$. -/
noncomputable def vSup (M : TrainPerformance) : ℝ := M.existsUnique_vSup.choose
/-- Strict positivity $V_{\sup} > 0$ of the limiting speed. -/
theorem vSup_pos (M : TrainPerformance) : 0 < M.vSup := M.existsUnique_vSup.choose_spec.1.1
/-- Non-negativity $V_{\sup} \ge 0$ of the limiting speed. -/
theorem vSup_nonneg (M : TrainPerformance) : 0 ≤ M.vSup := M.vSup_pos.le
/-- Defining force-balance equation $H(V_{\sup}) = r(V_{\sup})$. -/
@[simp, grind =]
theorem tractionBound_vSup (M : TrainPerformance) :
    M.tractionBound M.vSup = M.resistance M.vSup := M.existsUnique_vSup.choose_spec.1.2
/-- Any non-negative speed solving $H(v) = r(v)$ equals $V_{\sup}$. -/
theorem eq_vSup_of_tractionBound_eq (M : TrainPerformance) {v : ℝ}
    (hv : 0 ≤ v) (heq : M.tractionBound v = M.resistance v) : v = M.vSup := by
  rcases eq_or_lt_of_le hv with rfl | hpos
  · exact False.elim (M.resistance_zero_lt_tractionBound_zero.ne heq.symm)
  · exact M.existsUnique_vSup.choose_spec.2 v ⟨hpos, heq⟩
/-- Characterization $v < V_{\sup} \iff r(v) < H(v)$ for all $v \ge 0$. -/
theorem lt_vSup_iff (M : TrainPerformance) {v : ℝ} (hv : 0 ≤ v) :
    v < M.vSup ↔ M.resistance v < M.tractionBound v := by
  have hanti := (M.strictAntiOn_netMaxAccel.lt_iff_gt M.vSup_nonneg hv).symm
  change v < M.vSup ↔
    M.tractionBound M.vSup - M.resistance M.vSup < M.tractionBound v - M.resistance v at hanti
  rw [hanti, M.tractionBound_vSup, sub_self, sub_pos]
/-- Characterization $V_{\sup} < v \iff H(v) < r(v)$ for all $v \ge 0$. -/
theorem vSup_lt_iff (M : TrainPerformance) {v : ℝ} (hv : 0 ≤ v) :
    M.vSup < v ↔ M.tractionBound v < M.resistance v := by
  have hanti := (M.strictAntiOn_netMaxAccel.lt_iff_gt hv M.vSup_nonneg).symm
  change M.vSup < v ↔
    M.tractionBound v - M.resistance v < M.tractionBound M.vSup - M.resistance M.vSup at hanti
  rw [hanti, M.tractionBound_vSup, sub_self, sub_neg]
/-- For every speed $v \in [0, V_{\sup})$, maximum tractive force strictly exceeds resistance. -/
theorem resistance_lt_tractionBound (M : TrainPerformance) {v : ℝ}
    (hv : 0 ≤ v) (hlt : v < M.vSup) : M.resistance v < M.tractionBound v :=
  (M.lt_vSup_iff hv).mp hlt
/-- Above the limiting speed $V_{\sup} < v$, resistance strictly exceeds maximum tractive force. -/
theorem tractionBound_lt_resistance (M : TrainPerformance) {v : ℝ} (hlt : M.vSup < v) :
    M.tractionBound v < M.resistance v := (M.vSup_lt_iff (M.vSup_pos.trans hlt).le).mp hlt
/-- Strict positivity $H(v) - r(v) > 0$ on $[0, V_{\sup})$. -/
theorem tractionBound_sub_resistance_pos (M : TrainPerformance) {v : ℝ}
    (hv : 0 ≤ v) (hlt : v < M.vSup) : 0 < M.tractionBound v - M.resistance v :=
  sub_pos.mpr (M.resistance_lt_tractionBound hv hlt)
/-- Strict positivity $K(v) + r(v) > 0$ for all $v \ge 0$. -/
theorem brakingBound_add_resistance_pos (M : TrainPerformance) {v : ℝ} (hv : 0 ≤ v) :
    0 < M.brakingBound v + M.resistance v :=
  add_pos_of_pos_of_nonneg (M.brakingBound_pos hv) (M.resistance_nonneg hv)
/-- Existence of a positive speed with strictly positive net acceleration $H(v) - r(v) > 0$. -/
theorem exists_netAccel_pos (M : TrainPerformance) :
    ∃ v > 0, M.resistance v < M.tractionBound v :=
  ⟨M.vSup / 2, half_pos M.vSup_pos,
    M.resistance_lt_tractionBound (half_pos M.vSup_pos).le (half_lt_self M.vSup_pos)⟩

end TrainPerformance

private lemma deriv_davis_phi (r₀ r₁ r₂ z : ℝ) :
    deriv (fun v ↦ v * (r₀ + r₁ * v + r₂ * v ^ 2)) z = r₀ + 2 * r₁ * z + 3 * r₂ * z ^ 2 := by
  have hphi : (fun v ↦ v * (r₀ + r₁ * v + r₂ * v ^ 2)) =
      (fun v ↦ r₀ * v + r₁ * v ^ 2 + r₂ * v ^ 3) := by ext v; ring
  have h1 : HasDerivAt (fun v : ℝ ↦ r₀ * v) r₀ z := by simpa using (hasDerivAt_id z).const_mul r₀
  have h2 : HasDerivAt (fun v : ℝ ↦ r₁ * v ^ 2) (2 * r₁ * z) z := by
    convert (hasDerivAt_pow 2 z).const_mul r₁ using 1; ring
  have h3 : HasDerivAt (fun v : ℝ ↦ r₂ * v ^ 3) (3 * r₂ * z ^ 2) z := by
    convert (hasDerivAt_pow 3 z).const_mul r₂ using 1; ring
  rw [hphi]; exact ((h1.fun_add h2).fun_add h3).deriv

/-- Traditional quadratic Davis mechanical resistance $r(v) = r_0 + r_1 v + r_2 v^2$ with
$r_0 \ge 0$, $r_1 \ge 0$, and $r_2 > 0$. -/
@[expose] def davisResistance (r₀ r₁ r₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) :
    TrainResistance where
  resistance v := r₀ + r₁ * v + r₂ * v ^ 2
  differentiableOn_resistance v _ := by fun_prop
  nonneg_resistance_zero := by simpa using hr₀
  strictConvexOn_phi := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) (by fun_prop) fun x hx y hy hxy ↦ ?_
    rw [interior_Ici] at hx hy; rw [deriv_davis_phi, deriv_davis_phi]
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.out, hy.out]
    nlinarith
  tendsto_resistance_atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop
      (f₁ := fun v ↦ r₂ * v) ?_ (Filter.Tendsto.const_mul_atTop hr₂ Filter.tendsto_id)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with v hv
    have hv_sq : v ≤ v ^ 2 := by nlinarith
    have hr₁v : 0 ≤ r₁ * v := by positivity
    nlinarith

@[simp, grind =]
theorem davisResistance_apply (r₀ r₁ r₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂)
    (v : ℝ) :
    (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).resistance v = r₀ + r₁ * v + r₂ * v ^ 2 := by rfl
/-- Exact derivative $r'(v) = r_1 + 2 r_2 v$ of the quadratic Davis resistance formula. -/
@[simp, grind =]
theorem deriv_davisResistance (r₀ r₁ r₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂)
    (v : ℝ) :
    deriv (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).resistance v = r₁ + 2 * r₂ * v := by
  have h1 : HasDerivAt (fun w : ℝ ↦ r₀ + r₁ * w) r₁ v := by
    simpa using ((hasDerivAt_id v).const_mul r₁).const_add r₀
  have h2 : HasDerivAt (fun w : ℝ ↦ r₂ * w ^ 2) (2 * r₂ * v) v := by
    convert (hasDerivAt_pow 2 v).const_mul r₂ using 1; ring
  exact (h1.fun_add h2).deriv
@[simp, grind =]
theorem davisResistance_psi (r₀ r₁ r₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂)
    (v : ℝ) :
    (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).psi v = v ^ 2 * (r₁ + 2 * r₂ * v) := by
  rw [TrainResistance.psi_def, deriv_davisResistance]
/-- Exact derivative $\varphi'(v) = r_0 + 2 r_1 v + 3 r_2 v^2$ for quadratic Davis resistance. -/
@[simp, grind =]
theorem davisResistance_phiDeriv (r₀ r₁ r₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂)
    (v : ℝ) :
    (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).phiDeriv v = r₀ + 2 * r₁ * v + 3 * r₂ * v ^ 2 :=
  deriv_davis_phi r₀ r₁ r₂ v

/-- Continuous extension of the power-limited force-per-unit-mass envelope $\min(P_0, P_1 / v)$:
equals $P_0$ for $v \le 0$ and $\min(P_0, P_1 / v)$ for $v > 0$. -/
@[expose] noncomputable def powerLimitedBound (P₀ P₁ v : ℝ) : ℝ :=
  if v ≤ 0 then P₀ else min P₀ (P₁ / v)
@[simp, grind =]
theorem powerLimitedBound_of_nonpos {P₀ P₁ v : ℝ} (hv : v ≤ 0) :
    powerLimitedBound P₀ P₁ v = P₀ := ite_eq_left_iff.mpr fun h ↦ absurd hv h
@[simp, grind =]
theorem powerLimitedBound_of_pos {P₀ P₁ v : ℝ} (hv : 0 < v) :
    powerLimitedBound P₀ P₁ v = min P₀ (P₁ / v) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hv)
/-- Below the corner speed $P_1 / P_0$, `powerLimitedBound` is identically $P_0$. -/
theorem powerLimitedBound_eq_left {P₀ P₁ v : ℝ} (hP₀ : 0 < P₀) (hv : v ≤ P₁ / P₀) :
    powerLimitedBound P₀ P₁ v = P₀ := by
  by_cases hle : v ≤ 0
  · exact powerLimitedBound_of_nonpos hle
  · push Not at hle; rw [powerLimitedBound_of_pos hle, min_eq_left]
    rwa [le_div_iff₀ hle, mul_comm, ← le_div_iff₀ hP₀]
/-- Global continuity of `powerLimitedBound P₀ P₁` on $\mathbb{R}$ when $P_0, P_1 > 0$. -/
theorem continuous_powerLimitedBound {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) :
    Continuous (powerLimitedBound P₀ P₁) := by
  rw [continuous_iff_continuousAt]; intro v
  by_cases hv : v < P₁ / P₀
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ P₀) v).congr ?_
    filter_upwards [Iio_mem_nhds hv] with w hw using (powerLimitedBound_eq_left hP₀ hw.le).symm
  · push Not at hv
    have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hP₁ hP₀) hv
    have hcont : ContinuousAt (fun w ↦ min P₀ (P₁ / w)) v :=
      continuousAt_const.min (continuousAt_const.div continuousAt_id hv_pos.ne')
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hv_pos] with w hw using (powerLimitedBound_of_pos hw).symm
/-- Global antitonicity of `powerLimitedBound P₀ P₁` on $\mathbb{R}$ when $P_1 > 0$. -/
theorem antitone_powerLimitedBound {P₀ P₁ : ℝ} (hP₁ : 0 < P₁) :
    Antitone (powerLimitedBound P₀ P₁) := by
  intro v₁ v₂ hle
  by_cases hv₂ : v₂ ≤ 0
  · rw [powerLimitedBound_of_nonpos hv₂, powerLimitedBound_of_nonpos (hle.trans hv₂)]
  · push Not at hv₂
    by_cases hv₁ : v₁ ≤ 0
    · rw [powerLimitedBound_of_nonpos hv₁, powerLimitedBound_of_pos hv₂]; exact min_le_left _ _
    · push Not at hv₁; rw [powerLimitedBound_of_pos hv₁, powerLimitedBound_of_pos hv₂]
      exact min_le_min_left P₀ (div_le_div_of_nonneg_left hP₁.le hv₁ hle)
/-- Strict positivity of `powerLimitedBound P₀ P₁` on $\mathbb{R}$ when $P_0, P_1 > 0$. -/
theorem powerLimitedBound_pos {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (v : ℝ) :
    0 < powerLimitedBound P₀ P₁ v := by
  by_cases hv : v ≤ 0
  · simpa [hv] using hP₀
  · push Not at hv; rw [powerLimitedBound_of_pos hv]; exact lt_min hP₀ (div_pos hP₁ hv)
/-- Asymptotic decay `powerLimitedBound P₀ P₁ v → 0` as $v \to \infty$. -/
theorem tendsto_powerLimitedBound_atTop {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) :
    Filter.Tendsto (powerLimitedBound P₀ P₁) Filter.atTop (nhds 0) := by
  have heq : powerLimitedBound P₀ P₁ =ᶠ[Filter.atTop] fun v ↦ P₁ / v := by
    filter_upwards [Filter.eventually_ge_atTop (P₁ / P₀)] with v hv
    have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hP₁ hP₀) hv
    rw [powerLimitedBound_of_pos hv_pos, min_eq_right]
    rwa [div_le_iff₀ hv_pos, ← div_le_iff₀' hP₀]
  exact (tendsto_const_nhds.div_atTop Filter.tendsto_id).congr' heq.symm

/-- Standard locomotive / electric-multiple-unit performance model with power-limited traction
$H(v) = \min(P_0, P_1 / v)$, power-limited braking $K(v) = \min(Q_0, Q_1 / v)$, and quadratic
Davis resistance $r(v) = r_0 + r_1 v + r_2 v^2$. -/
@[expose] noncomputable def powerLimitedTrain (P₀ P₁ Q₀ Q₁ r₀ r₁ r₂ : ℝ)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hQ₀ : 0 < Q₀) (hQ₁ : 0 < Q₁)
    (hr₀P₀ : r₀ < P₀) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) :
    TrainPerformance where
  toTrainResistance := davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂
  tractionBound := powerLimitedBound P₀ P₁
  brakingBound := powerLimitedBound Q₀ Q₁
  continuousOn_tractionBound := (continuous_powerLimitedBound hP₀ hP₁).continuousOn
  continuousOn_brakingBound := (continuous_powerLimitedBound hQ₀ hQ₁).continuousOn
  tractionBound_pos _ := powerLimitedBound_pos hP₀ hP₁ _
  brakingBound_pos _ := powerLimitedBound_pos hQ₀ hQ₁ _
  antitoneOn_tractionBound := (antitone_powerLimitedBound hP₁).antitoneOn _
  antitoneOn_brakingBound := (antitone_powerLimitedBound hQ₁).antitoneOn _
  tendsto_tractionBound_atTop := tendsto_powerLimitedBound_atTop hP₀ hP₁
  tendsto_brakingBound_atTop := tendsto_powerLimitedBound_atTop hQ₀ hQ₁
  resistance_zero_lt_tractionBound_zero := by simpa using hr₀P₀

/-- Concrete `TrainPerformance` for the Class 385 AT 200 Hitachi electric multiple unit operated
on the Glasgow–Edinburgh shuttle ($P_0 = 0.84$, $P_1 = 9.10$, $Q_0 = 1.00$, $Q_1 = 10.83$,
$r_0 = 0.12$, $r_1 = 0.0001$, $r_2 = 0.00004$). -/
@[expose] noncomputable def class385Train : TrainPerformance :=
  powerLimitedTrain (84 / 100) (91 / 10) 1 (1083 / 100) (12 / 100) (1 / 10000) (4 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Concrete `TrainPerformance` for the alternative non-identical fleet train model
($P_0 = 1.00$, $P_1 = 7.00$, $Q_0 = 1.50$, $Q_1 = 9.00$, $r_0 = 0.070$, $r_1 = 0$,
$r_2 = 0.00005$). -/
@[expose] noncomputable def altTrain : TrainPerformance :=
  powerLimitedTrain 1 7 (3 / 2) 9 (7 / 100) 0 (5 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Tight enclosure $44.601 < V_{\sup} < 44.602$ for the Class 385 electric multiple unit. -/
theorem class385Train_vSup_bounds :
    44601 / 1000 < class385Train.vSup ∧ class385Train.vSup < 44602 / 1000 := by
  refine ⟨(class385Train.lt_vSup_iff (by norm_num)).mpr ?_,
    (class385Train.vSup_lt_iff (by norm_num)).mpr ?_⟩ <;>
    (simp only [class385Train, powerLimitedTrain]; norm_num [powerLimitedBound])
/-- Tight enclosure $9.61 < U_b(30) < 9.63$ (with exact value $125 / 13 \approx 9.6154$) for the
Class 385 electric multiple unit at typical driving speed $30\text{ m s}^{-1}$. -/
theorem class385Train_brakingSpeed_thirty_bounds :
    961 / 100 < class385Train.brakingSpeed 30 ∧ class385Train.brakingSpeed 30 < 963 / 100 := by
  simp only [class385Train, powerLimitedTrain, TrainResistance.brakingSpeed,
    davisResistance_psi, davisResistance_phiDeriv]; norm_num
/-- Strict betweenness $20 < U_s(20, 30) < 30$ for the Class 385 switching speed between driving
speeds $20\text{ m s}^{-1}$ and $30\text{ m s}^{-1}$. -/
theorem class385Train_switchingSpeed_twenty_thirty_bounds :
    20 < class385Train.switchingSpeed 20 30 ∧ class385Train.switchingSpeed 20 30 < 30 :=
  class385Train.lt_switchingSpeed_and_lt (by norm_num) (by norm_num)

/-! ### Speed-Space Differential Integrands and Regularity -/

/-- Time differential integrand $dt_a / dv = 1 / (H(v) - r(v))$ on a maximum-acceleration phase. -/
@[expose] noncomputable def accelTimeIntegrand (M : TrainPerformance) (v : ℝ) : ℝ :=
  1 / (M.tractionBound v - M.resistance v)
/-- Distance differential integrand $dx_a / dv = v / (H(v) - r(v))$ on maximum acceleration. -/
@[expose] noncomputable def accelDistIntegrand (M : TrainPerformance) (v : ℝ) : ℝ :=
  v / (M.tractionBound v - M.resistance v)
/-- Tractive energy differential integrand $dJ_a / dv = v H(v) / (H(v) - r(v))$ on max accel. -/
@[expose] noncomputable def accelCostIntegrand (M : TrainPerformance) (v : ℝ) : ℝ :=
  v * M.tractionBound v / (M.tractionBound v - M.resistance v)
/-- Positive magnitude $|dt_c / dv| = 1 / r(v)$ of the time differential integrand on coasting. -/
@[expose] noncomputable def coastTimeIntegrand (R : TrainResistance) (v : ℝ) : ℝ :=
  1 / R.resistance v
/-- Positive magnitude $|dx_c / dv| = v / r(v)$ of the distance integrand on coasting. -/
@[expose] noncomputable def coastDistIntegrand (R : TrainResistance) (v : ℝ) : ℝ :=
  v / R.resistance v
/-- Signed time differential integrand $dt_c / dv = -1 / r(v)$ on a coasting phase. -/
@[expose] noncomputable def signedCoastTimeIntegrand (R : TrainResistance) (v : ℝ) : ℝ :=
  -1 / R.resistance v
/-- Signed distance differential integrand $dx_c / dv = -v / r(v)$ on a coasting phase. -/
@[expose] noncomputable def signedCoastDistIntegrand (R : TrainResistance) (v : ℝ) : ℝ :=
  -v / R.resistance v
/-- Positive magnitude $|dt_b / dv| = 1 / (K(v) + r(v))$ of the time integrand on maximum brake. -/
@[expose] noncomputable def brakeTimeIntegrand (M : TrainPerformance) (v : ℝ) : ℝ :=
  1 / (M.brakingBound v + M.resistance v)
/-- Positive magnitude $|dx_b / dv| = v / (K(v) + r(v))$ of distance integrand on maximum brake. -/
@[expose] noncomputable def brakeDistIntegrand (M : TrainPerformance) (v : ℝ) : ℝ :=
  v / (M.brakingBound v + M.resistance v)

/-- Differential kinematic relation $dx_a(v) = v \, dt_a(v)$. -/
theorem accelDistIntegrand_eq_mul (M : TrainPerformance) (v : ℝ) :
    accelDistIntegrand M v = v * accelTimeIntegrand M v := by
  change v / (M.tractionBound v - M.resistance v) =
    v * (1 / (M.tractionBound v - M.resistance v))
  ring
/-- Differential cost relation $dJ_a(v) = H(v) \, dx_a(v)$. -/
theorem accelCostIntegrand_eq_mul (M : TrainPerformance) (v : ℝ) :
    accelCostIntegrand M v = M.tractionBound v * accelDistIntegrand M v := by
  change v * M.tractionBound v / (M.tractionBound v - M.resistance v) =
    M.tractionBound v * (v / (M.tractionBound v - M.resistance v))
  ring
/-- Differential kinematic relation $|dx_c(v)| = v \, |dt_c(v)|$. -/
theorem coastDistIntegrand_eq_mul (R : TrainResistance) (v : ℝ) :
    coastDistIntegrand R v = v * coastTimeIntegrand R v := by
  change v / R.resistance v = v * (1 / R.resistance v); ring
/-- Differential kinematic relation $|dx_b(v)| = v \, |dt_b(v)|$. -/
theorem brakeDistIntegrand_eq_mul (M : TrainPerformance) (v : ℝ) :
    brakeDistIntegrand M v = v * brakeTimeIntegrand M v := by
  change v / (M.brakingBound v + M.resistance v) =
    v * (1 / (M.brakingBound v + M.resistance v))
  ring

/-- Continuity of `accelTimeIntegrand` on $[0, V_{\sup})$. -/
theorem continuousOn_accelTimeIntegrand (M : TrainPerformance) :
    ContinuousOn (accelTimeIntegrand M) (Set.Ico 0 M.vSup) :=
  continuousOn_const.div (M.continuousOn_netMaxAccel.mono Set.Ico_subset_Ici_self)
    fun _ hv ↦ (M.tractionBound_sub_resistance_pos hv.1 hv.2).ne'
/-- Continuity of `accelDistIntegrand` on $[0, V_{\sup})$. -/
theorem continuousOn_accelDistIntegrand (M : TrainPerformance) :
    ContinuousOn (accelDistIntegrand M) (Set.Ico 0 M.vSup) :=
  continuousOn_id.div (M.continuousOn_netMaxAccel.mono Set.Ico_subset_Ici_self)
    fun _ hv ↦ (M.tractionBound_sub_resistance_pos hv.1 hv.2).ne'
/-- Continuity of `accelCostIntegrand` on $[0, V_{\sup})$. -/
theorem continuousOn_accelCostIntegrand (M : TrainPerformance) :
    ContinuousOn (accelCostIntegrand M) (Set.Ico 0 M.vSup) :=
  (continuousOn_id.mul (M.continuousOn_tractionBound.mono Set.Ico_subset_Ici_self)).div
    (M.continuousOn_netMaxAccel.mono Set.Ico_subset_Ici_self)
    fun _ hv ↦ (M.tractionBound_sub_resistance_pos hv.1 hv.2).ne'
/-- Continuity of `coastTimeIntegrand` on $(0, \infty)$. -/
theorem continuousOn_coastTimeIntegrand (R : TrainResistance) :
    ContinuousOn (coastTimeIntegrand R) (Set.Ioi 0) :=
  continuousOn_const.div (R.continuousOn_resistance.mono Set.Ioi_subset_Ici_self)
    fun _ hv ↦ (R.resistance_pos hv).ne'
/-- Continuity of `coastDistIntegrand` on $(0, \infty)$. -/
theorem continuousOn_coastDistIntegrand (R : TrainResistance) :
    ContinuousOn (coastDistIntegrand R) (Set.Ioi 0) :=
  continuousOn_id.div (R.continuousOn_resistance.mono Set.Ioi_subset_Ici_self)
    fun _ hv ↦ (R.resistance_pos hv).ne'
/-- Continuity of `brakeTimeIntegrand` on $[0, \infty)$. -/
theorem continuousOn_brakeTimeIntegrand (M : TrainPerformance) :
    ContinuousOn (brakeTimeIntegrand M) (Set.Ici 0) :=
  continuousOn_const.div M.continuousOn_brakingPlusResistance
    fun _ hv ↦ (M.brakingBound_add_resistance_pos hv).ne'
/-- Continuity of `brakeDistIntegrand` on $[0, \infty)$. -/
theorem continuousOn_brakeDistIntegrand (M : TrainPerformance) :
    ContinuousOn (brakeDistIntegrand M) (Set.Ici 0) :=
  continuousOn_id.div M.continuousOn_brakingPlusResistance
    fun _ hv ↦ (M.brakingBound_add_resistance_pos hv).ne'

private lemma uIcc_subset_Ico {a b S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haS : a < S) (hbS : b < S) :
    Set.uIcc a b ⊆ Set.Ico 0 S := fun _ hv ↦ by
  rcases Set.mem_uIcc.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
private lemma uIcc_subset_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.uIcc a b ⊆ Set.Ioi 0 := fun _ hv ↦ by
  rcases Set.mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact lt_of_lt_of_le ha h1
  · exact lt_of_lt_of_le hb h1
private lemma uIcc_subset_Ici {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Set.uIcc a b ⊆ Set.Ici 0 := fun _ hv ↦ by
  rcases Set.mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ha.trans h1
  · exact hb.trans h1

/-- Interval integrability of `accelTimeIntegrand` across any subinterval of $[0, V_{\sup})$. -/
theorem intervalIntegrable_accelTimeIntegrand (M : TrainPerformance) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha_sup : a < M.vSup) (hb_sup : b < M.vSup) :
    IntervalIntegrable (accelTimeIntegrand M) MeasureTheory.volume a b :=
  ((continuousOn_accelTimeIntegrand M).mono
    (uIcc_subset_Ico ha hb ha_sup hb_sup)).intervalIntegrable
/-- Interval integrability of `accelDistIntegrand` across any subinterval of $[0, V_{\sup})$. -/
theorem intervalIntegrable_accelDistIntegrand (M : TrainPerformance) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha_sup : a < M.vSup) (hb_sup : b < M.vSup) :
    IntervalIntegrable (accelDistIntegrand M) MeasureTheory.volume a b :=
  ((continuousOn_accelDistIntegrand M).mono
    (uIcc_subset_Ico ha hb ha_sup hb_sup)).intervalIntegrable
/-- Interval integrability of `accelCostIntegrand` across any subinterval of $[0, V_{\sup})$. -/
theorem intervalIntegrable_accelCostIntegrand (M : TrainPerformance) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha_sup : a < M.vSup) (hb_sup : b < M.vSup) :
    IntervalIntegrable (accelCostIntegrand M) MeasureTheory.volume a b :=
  ((continuousOn_accelCostIntegrand M).mono
    (uIcc_subset_Ico ha hb ha_sup hb_sup)).intervalIntegrable
/-- Interval integrability of `coastTimeIntegrand` across any positive speed interval. -/
theorem intervalIntegrable_coastTimeIntegrand (R : TrainResistance) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (coastTimeIntegrand R) MeasureTheory.volume a b :=
  ((continuousOn_coastTimeIntegrand R).mono (uIcc_subset_Ioi ha hb)).intervalIntegrable
/-- Interval integrability of `coastDistIntegrand` across any positive speed interval. -/
theorem intervalIntegrable_coastDistIntegrand (R : TrainResistance) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (coastDistIntegrand R) MeasureTheory.volume a b :=
  ((continuousOn_coastDistIntegrand R).mono (uIcc_subset_Ioi ha hb)).intervalIntegrable
/-- Interval integrability of `brakeTimeIntegrand` across any non-negative speed interval. -/
theorem intervalIntegrable_brakeTimeIntegrand (M : TrainPerformance) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (brakeTimeIntegrand M) MeasureTheory.volume a b :=
  ((continuousOn_brakeTimeIntegrand M).mono (uIcc_subset_Ici ha hb)).intervalIntegrable
/-- Interval integrability of `brakeDistIntegrand` across any non-negative speed interval. -/
theorem intervalIntegrable_brakeDistIntegrand (M : TrainPerformance) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (brakeDistIntegrand M) MeasureTheory.volume a b :=
  ((continuousOn_brakeDistIntegrand M).mono (uIcc_subset_Ici ha hb)).intervalIntegrable

/-! ### Equations of Motion, Tractive Energy Cost, and Phase Integral Identities -/

/-- A realistic piecewise-smooth point-mass train trajectory on the track interval $[x_0, x_1]$
($x_0 < x_1$) with performance model `M`, track gradient acceleration `g`, and a finite set
`switchingPoints : Finset ℝ` of interior control-switching locations where `control` may jump
between optimal modes (`maxAccel`, `speedhold`, `coast`, `maxBrake`). -/
structure RealisticTrajectory (M : TrainPerformance) (g : ℝ → ℝ) (x₀ x₁ : ℝ) where
  /-- Strictly positive length $x_0 < x_1$ of the journey interval. -/
  lt_endpoints : x₀ < x₁
  /-- Speed profile $v(x)$ as a function of position $x$. -/
  speed : ℝ → ℝ
  /-- Elapsed journey time $t(x)$ as a function of position $x$. -/
  elapsed : ℝ → ℝ
  /-- Applied acceleration / force per unit mass $u(x)$ as a function of position $x$. -/
  control : ℝ → ℝ
  /-- Finite set of interior positions where the applied control mode switches. -/
  switchingPoints : Finset ℝ
  /-- Continuity of the speed profile $v(x)$ on $[x_0, x_1]$. -/
  continuousOn_speed : ContinuousOn speed (Set.Icc x₀ x₁)
  /-- Continuity of the elapsed time $t(x)$ on $[x_0, x_1]$. -/
  continuousOn_elapsed : ContinuousOn elapsed (Set.Icc x₀ x₁)
  /-- Strict positivity of speed $v(x) > 0$ on the open interior $(x_0, x_1)$. -/
  speed_pos : ∀ x ∈ Set.Ioo x₀ x₁, 0 < speed x
  /-- Control admissibility $-K(v(x)) \le u(x) \le H(v(x))$ off `switchingPoints`. -/
  control_mem_Icc : ∀ x ∈ Set.Ioo x₀ x₁ \ (switchingPoints : Set ℝ),
    control x ∈ Set.Icc (-M.brakingBound (speed x)) (M.tractionBound (speed x))
  /-- Speed differential equation $v'(x) = (u(x) - r(v(x)) + g(x)) / v(x)$ off `switchingPoints`. -/
  hasDerivAt_speed : ∀ x ∈ Set.Ioo x₀ x₁ \ (switchingPoints : Set ℝ),
    HasDerivAt speed ((control x - M.resistance (speed x) + g x) / speed x) x
  /-- Elapsed-time differential equation $t'(x) = 1 / v(x)$ on $(x_0, x_1)$. -/
  hasDerivAt_elapsed : ∀ x ∈ Set.Ioo x₀ x₁, HasDerivAt elapsed (1 / speed x) x

/-- Speed is non-negative everywhere on the closed journey interval $[x_0, x_1]$, including at
stops $x_0$ and $x_1$. -/
theorem RealisticTrajectory.speed_nonneg {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) {x : ℝ} (hx : x ∈ Set.Icc x₀ x₁) : 0 ≤ T.speed x := by
  have hcl : x ∈ closure (Set.Ioo x₀ x₁) := by rwa [closure_Ioo T.lt_endpoints.ne]
  have hnb : (nhdsWithin x (Set.Ioo x₀ x₁)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact ge_of_tendsto ((T.continuousOn_speed x hx).mono Set.Ioo_subset_Icc_self)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (T.speed_pos y hy).le)

/-- Net mechanical tractive energy usage per unit mass
$J = \int_{x_0}^{x_1} \frac{1}{2} (u(x) + |u(x)|) \, dx$ without regenerative braking recovery. -/
noncomputable def tractiveCost (u : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  ∫ x in x₀..x₁, (1 / 2 : ℝ) * (u x + |u x|)
/-- Unfolding lemma for `tractiveCost`. -/
theorem tractiveCost_def (u : ℝ → ℝ) (x₀ x₁ : ℝ) :
    tractiveCost u x₀ x₁ = ∫ x in x₀..x₁, (1 / 2 : ℝ) * (u x + |u x|) := by rfl

/-- Pointwise identity $\frac{1}{2} (z + |z|) = \max(z, 0)$ for real controls. -/
theorem half_add_abs_eq_max (z : ℝ) : (1 / 2 : ℝ) * (z + |z|) = max z 0 := by
  rcases le_or_gt z 0 with hz | hz
  · rw [abs_of_nonpos hz, max_eq_right hz]; ring
  · rw [abs_of_pos hz, max_eq_left hz.le]; ring

/-- Equivalent positive-part integral representation $J = \int_{x_0}^{x_1} \max(u(x), 0) \, dx$. -/
theorem tractiveCost_eq_integral_max (u : ℝ → ℝ) (x₀ x₁ : ℝ) :
    tractiveCost u x₀ x₁ = ∫ x in x₀..x₁, max (u x) 0 := by
  simp_rw [tractiveCost, half_add_abs_eq_max]

/-- Additivity of `tractiveCost` across adjacent track intervals $[x_0, x_1]$ and $[x_1, x_2]$. -/
theorem tractiveCost_add_adjacent {u : ℝ → ℝ} {x₀ x₁ x₂ : ℝ}
    (h₁ : IntervalIntegrable (fun x ↦ max (u x) 0) MeasureTheory.volume x₀ x₁)
    (h₂ : IntervalIntegrable (fun x ↦ max (u x) 0) MeasureTheory.volume x₁ x₂) :
    tractiveCost u x₀ x₁ + tractiveCost u x₁ x₂ = tractiveCost u x₀ x₂ := by
  simp_rw [tractiveCost_eq_integral_max]
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂

/-- Non-negativity of tractive energy cost over any oriented interval $x_0 \le x_1$. -/
theorem tractiveCost_nonneg (u : ℝ → ℝ) {x₀ x₁ : ℝ} (hle : x₀ ≤ x₁) : 0 ≤ tractiveCost u x₀ x₁ :=
  (tractiveCost_eq_integral_max u x₀ x₁) ▸
    intervalIntegral.integral_nonneg hle fun x _ ↦ le_max_right (u x) 0

private lemma ae_eq_on_Ioc_of_Ioo {α : Type*} {a b : ℝ} {f₁ f₂ : ℝ → α} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioo a b, f₁ x = f₂ x) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b → f₁ x = f₂ x := by
  rw [Set.uIoc_of_le hab]
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume b] with x hxb hx_mem
  exact h x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩

/-- Any phase with non-positive applied control $u(x) \le 0$ on $(a, b)$ (such as coasting or
braking) consumes zero tractive energy. -/
theorem tractiveCost_eq_zero_of_nonpos {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ x ∈ Set.Ioo a b, u x ≤ 0) : tractiveCost u a b = 0 := by
  rw [tractiveCost_eq_integral_max]
  have hae := ae_eq_on_Ioc_of_Ioo (f₁ := fun x ↦ max (u x) 0) (f₂ := fun _ ↦ (0 : ℝ)) hab
    fun x hx ↦ max_eq_right (hu x hx)
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- On an interval $[a, b]$ ($a \le b$) where $u(x) = r(V)$ for a constant speed $V \ge 0$,
tractive energy cost equals $r(V) (b - a)$. -/
theorem tractiveCost_const_resistance (R : TrainResistance) {u : ℝ → ℝ} {a b V : ℝ}
    (hab : a ≤ b) (hV : 0 ≤ V) (hu : ∀ x ∈ Set.Ioo a b, u x = R.resistance V) :
    tractiveCost u a b = R.resistance V * (b - a) := by
  rw [tractiveCost_eq_integral_max]
  have hae := ae_eq_on_Ioc_of_Ioo (f₁ := fun x ↦ max (u x) 0) (f₂ := fun _ ↦ R.resistance V) hab
    fun x hx ↦ by rw [hu x hx, max_eq_left (R.resistance_nonneg hV)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

private lemma eq_sub_of_hasDerivAt_zero {Φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Φ (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt Φ 0 x) : Φ b - Φ a = 0 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · ring
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) hlt hcont hderiv
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hlt).ne'

private lemma clamped_primitive_props {p q : ℝ} (hpq : p ≤ q) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc p q)) :
    let F : ℝ → ℝ := fun z ↦ ∫ w in p..z, φ (max p (min q w))
    (∀ z, HasDerivAt F (φ (max p (min q z))) z) ∧ Continuous F ∧
      (∀ z₀ z₁, IntervalIntegrable (fun w ↦ φ (max p (min q w))) MeasureTheory.volume z₀ z₁) ∧
      ∀ {z}, z ∈ Set.Icc p q → F z = ∫ w in p..z, φ w := by
  let clamp : ℝ → ℝ := fun w ↦ max p (min q w)
  have hclamp_mem : ∀ w, clamp w ∈ Set.Icc p q :=
    fun w ↦ ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩
  have hclamp_id : ∀ {w}, w ∈ Set.Icc p q → clamp w = w := fun hw ↦ by
    simp only [clamp, min_eq_right hw.2, max_eq_right hw.1]
  have hcont : Continuous (fun w ↦ φ (clamp w)) :=
    hφ.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hF_deriv : ∀ z, HasDerivAt (fun z ↦ ∫ w in p..z, φ (clamp w)) (φ (clamp z)) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) p z)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds z)) hcont.continuousAt
  refine ⟨hF_deriv, continuous_iff_continuousAt.mpr fun z ↦ (hF_deriv z).continuousAt,
    fun z₀ z₁ ↦ hcont.intervalIntegrable z₀ z₁, fun hz ↦ ?_⟩
  refine intervalIntegral.integral_congr fun w hw ↦ ?_
  rw [Set.uIcc_of_le hz.1] at hw
  exact congrArg φ (hclamp_id ⟨hw.1, hw.2.trans hz.2⟩)

/-! ### Position-to-Elapsed-Time Integral Map and Bijection -/

/-- Elapsed journey time profile $t(x) = t_0 + \int_{x_0}^x \frac{1}{v(\xi)} \, d\xi$ generated by
a speed profile $v(\xi)$ starting from time $t_0$ at position $x_0$. -/
noncomputable def elapsedTimeProfile (t₀ x₀ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  t₀ + ∫ ξ in x₀..x, 1 / v ξ
/-- Unfolding lemma for `elapsedTimeProfile`. -/
theorem elapsedTimeProfile_def (t₀ x₀ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    elapsedTimeProfile t₀ x₀ v x = t₀ + ∫ ξ in x₀..x, 1 / v ξ := by rfl
@[simp, grind =]
theorem elapsedTimeProfile_self (t₀ x₀ : ℝ) (v : ℝ → ℝ) :
    elapsedTimeProfile t₀ x₀ v x₀ = t₀ := by simp [elapsedTimeProfile]

private lemma exists_clamped_elapsedTime (t₀ : ℝ) {x₀ x₁ : ℝ} {v : ℝ → ℝ}
    (hle : x₀ ≤ x₁) (hv_cont : ContinuousOn v (Set.Icc x₀ x₁))
    (hv_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < v x) :
    ∃ G : ℝ → ℝ,
      (∀ x ∈ Set.Icc x₀ x₁, G x = elapsedTimeProfile t₀ x₀ v x) ∧
      (∀ x, HasDerivAt G (1 / v (max x₀ (min x₁ x))) x) ∧ StrictMono G ∧ Continuous G := by
  have hinv_cont : ContinuousOn (fun ξ ↦ 1 / v ξ) (Set.Icc x₀ x₁) :=
    continuousOn_const.div hv_cont fun ξ hξ ↦ (hv_pos ξ hξ).ne'
  obtain ⟨hG_deriv, hG_cont, _, hG_eq⟩ := clamped_primitive_props hle hinv_cont
  let G : ℝ → ℝ := fun x ↦ t₀ + ∫ ξ in x₀..x, 1 / v (max x₀ (min x₁ ξ))
  have hG_deriv' : ∀ x, HasDerivAt G (1 / v (max x₀ (min x₁ x))) x :=
    fun x ↦ (hG_deriv x).const_add t₀
  have hG_strictMono : StrictMono G := strictMono_of_deriv_pos fun x ↦ by
    rw [(hG_deriv' x).deriv]
    exact one_div_pos.mpr (hv_pos _ ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩)
  refine ⟨G, fun x hx ↦ ?_, hG_deriv', hG_strictMono, continuous_const.add hG_cont⟩
  change t₀ + (fun z ↦ ∫ w in x₀..z, 1 / v (max x₀ (min x₁ w))) x = elapsedTimeProfile t₀ x₀ v x
  rw [hG_eq hx, elapsedTimeProfile]

/-- Within $[x_0, x_1]$, `elapsedTimeProfile t₀ x₀ v` has derivative $1 / v(x)$ at every point
$x \in [x_0, x_1]$ whenever $v$ is continuous and strictly positive on $[x_0, x_1]$. -/
theorem hasDerivWithinAt_elapsedTimeProfile (t₀ : ℝ) {x₀ x₁ : ℝ} {v : ℝ → ℝ}
    (hle : x₀ ≤ x₁) (hv_cont : ContinuousOn v (Set.Icc x₀ x₁))
    (hv_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < v x) {x : ℝ} (hx : x ∈ Set.Icc x₀ x₁) :
    HasDerivWithinAt (elapsedTimeProfile t₀ x₀ v) (1 / v x) (Set.Icc x₀ x₁) x := by
  obtain ⟨G, hG_eq, hG_deriv, _, _⟩ := exists_clamped_elapsedTime t₀ hle hv_cont hv_pos
  have hclamp_x : max x₀ (min x₁ x) = x := by simp only [min_eq_right hx.2, max_eq_right hx.1]
  exact ((hG_deriv x).hasDerivWithinAt.congr_deriv (by rw [hclamp_x])).congr
    (fun y hy ↦ (hG_eq y hy).symm) (hG_eq x hx).symm

/-- Continuity of `elapsedTimeProfile t₀ x₀ v` on $[x_0, x_1]$ for continuous positive $v$. -/
theorem continuousOn_elapsedTimeProfile (t₀ : ℝ) {x₀ x₁ : ℝ} {v : ℝ → ℝ}
    (hle : x₀ ≤ x₁) (hv_cont : ContinuousOn v (Set.Icc x₀ x₁))
    (hv_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < v x) :
    ContinuousOn (elapsedTimeProfile t₀ x₀ v) (Set.Icc x₀ x₁) := by
  obtain ⟨G, hG_eq, _, _, hG_cont⟩ := exists_clamped_elapsedTime t₀ hle hv_cont hv_pos
  exact hG_cont.continuousOn.congr fun y hy ↦ (hG_eq y hy).symm

/-- Strict monotonicity of `elapsedTimeProfile t₀ x₀ v` on $[x_0, x_1]$ for positive $v$. -/
theorem strictMonoOn_elapsedTimeProfile (t₀ : ℝ) {x₀ x₁ : ℝ} {v : ℝ → ℝ}
    (hle : x₀ ≤ x₁) (hv_cont : ContinuousOn v (Set.Icc x₀ x₁))
    (hv_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < v x) :
    StrictMonoOn (elapsedTimeProfile t₀ x₀ v) (Set.Icc x₀ x₁) := by
  obtain ⟨G, hG_eq, _, hG_mono, _⟩ := exists_clamped_elapsedTime t₀ hle hv_cont hv_pos
  intro y₁ hy₁ y₂ hy₂ hlt; rw [← hG_eq y₁ hy₁, ← hG_eq y₂ hy₂]; exact hG_mono hlt

/-- For any continuous positive speed profile $v$ on $[x_0, x_1]$ ($x_0 \le x_1$), the elapsed-time
map $x \mapsto t_0 + \int_{x_0}^x d\xi / v(\xi)$ restricts to a bijection from $[x_0, x_1]$ onto
$[t_0, t(x_1)]$. -/
theorem bijOn_elapsedTimeProfile (t₀ : ℝ) {x₀ x₁ : ℝ} {v : ℝ → ℝ}
    (hle : x₀ ≤ x₁) (hv_cont : ContinuousOn v (Set.Icc x₀ x₁))
    (hv_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < v x) :
    Set.BijOn (elapsedTimeProfile t₀ x₀ v) (Set.Icc x₀ x₁)
      (Set.Icc t₀ (elapsedTimeProfile t₀ x₀ v x₁)) := by
  have hmono := strictMonoOn_elapsedTimeProfile t₀ hle hv_cont hv_pos
  have hcont := continuousOn_elapsedTimeProfile t₀ hle hv_cont hv_pos
  refine ⟨fun x hx ↦ ⟨?_, hmono.monotoneOn hx ⟨hle, le_rfl⟩ hx.2⟩, hmono.injOn, fun t ht ↦ ?_⟩
  · simpa [elapsedTimeProfile_self] using hmono.monotoneOn ⟨le_rfl, hle⟩ hx hx.1
  · exact intermediate_value_Icc hle hcont (by rwa [elapsedTimeProfile_self])

/-- Along a realistic trajectory whose speed stays positive on $[a, b] \subseteq [x_0, x_1]$,
the trajectory's `elapsed` state agrees with `elapsedTimeProfile`. -/
theorem RealisticTrajectory.elapsed_eq_elapsedTimeProfile {M : TrainPerformance} {g : ℝ → ℝ}
    {x₀ x₁ a b : ℝ} (T : RealisticTrajectory M g x₀ x₁)
    (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < T.speed x) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    T.elapsed x = elapsedTimeProfile (T.elapsed a) a T.speed x := by
  have hsub := Set.Icc_subset_Icc hx₀a hbx₁
  obtain ⟨G, hG_eq, hG_deriv, _, hG_cont⟩ :=
    exists_clamped_elapsedTime (T.elapsed a) hab (T.continuousOn_speed.mono hsub) hpos
  let Φ : ℝ → ℝ := fun y ↦ T.elapsed y - G y
  have hΦ_deriv : ∀ y ∈ Set.Ioo a x, HasDerivAt Φ 0 y := fun y hy ↦ by
    have hy_ab : y ∈ Set.Ioo a b := ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩
    have hy_cc := Set.Ioo_subset_Icc_self hy_ab
    have hy₀ : y ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hy_ab.1, lt_of_lt_of_le hy_ab.2 hbx₁⟩
    have hclamp_y : max a (min b y) = y := by simp only [min_eq_right hy_cc.2, max_eq_right hy_cc.1]
    have hd := (T.hasDerivAt_elapsed y hy₀).fun_sub (by simpa [hclamp_y] using hG_deriv y)
    simpa [sub_self] using hd
  have hzero := eq_sub_of_hasDerivAt_zero hx.1
    ((T.continuousOn_elapsed.mono ((Set.Icc_subset_Icc_right hx.2).trans hsub)).sub
      hG_cont.continuousOn) hΦ_deriv
  have hGa : G a = T.elapsed a := by rw [hG_eq a ⟨le_rfl, hab⟩, elapsedTimeProfile_self]
  have hGx : G x = elapsedTimeProfile (T.elapsed a) a T.speed x := hG_eq x hx
  change (T.elapsed x - G x) - (T.elapsed a - G a) = 0 at hzero; linarith

end Papers.arxiv_2104_00135
