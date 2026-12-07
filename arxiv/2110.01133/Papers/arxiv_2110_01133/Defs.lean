module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Tang, Hongying Tang, Tho Le-Ngoc,
   Baoqing Li, and Xiaobing Yuan, "Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT
   Networks: Joint Location, Power, and Decoding Order Optimization", arXiv:2110.01133 (v2),
   https://arxiv.org/abs/2110.01133. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# System Model, Problem Formulations, and Equivalence Transformations

Core definitions and elementary problem transformations for the UAV-enabled cognitive-NOMA IoT
uplink lifetime maximization problem in `arXiv:2110.01133v2` (Na Tang, Hongying Tang, Tho Le-Ngoc,
Baoqing Li, and Xiaobing Yuan):

1. **System model quantities**: squared distance `distSq`, 3D distance `dist3D`, LoS free-space
   channel power gain `channelGain`, NOMA uplink interference `interferencePower`, SINR `sinr`,
   battery lifetime `lifetime`, outage-based allowable power `allowablePower`, and geometric
   power coefficients `powerCoeff` / `barPower`.
2. **Optimization problem predicates**: max-min lifetime formulation `IsFeasibleP1`, inverted
   epigraph minimization `IsFeasibleP2`, fixed-order `IsFeasibleP2Lin`, location-only
   `IsFeasibleP2Loc`, and binary-order reformulation `IsFeasibleP3` with `IsBinaryOrder` and
   `sinrBinary`.
3. **Elementary equivalences & non-vacuity**: channel-gain vs. distance vs. linearized sorting
   (`isChannelSorted_iff_isDistSorted`, `isDistSorted_iff_isLinearDistSorted`), QoS log-to-linear
   reformulation (`qos_iff_linear`), lifetime inversion (`isFeasibleP1_iff_isFeasibleP2`), and
   concrete non-vacuous two-device intended-domain witnesses.

## Main declarations

* `Papers.arxiv_2110_01133.distSq`, `dist3D`, `channelGain`, `interferencePower`, `sinr`,
  `lifetime`, `allowablePower`, `powerCoeff`, `barPower`.
* `Papers.arxiv_2110_01133.IsChannelSorted`, `IsDistSorted`, `IsLinearDistSorted`,
  `IsFeasibleP1`, `IsFeasibleP2`, `IsFeasibleP2Lin`, `IsFeasibleP2Loc`, `IsBinaryOrder`,
  `sinrBinary`, `IsFeasibleP3`.
* `Papers.arxiv_2110_01133.isChannelSorted_iff_isDistSorted`,
  `isDistSorted_iff_isLinearDistSorted`, `qos_iff_linear`, `isFeasibleP1_iff_isFeasibleP2`,
  `exists_intended_feasible_fin2`.

## Source correspondence

Read against `IEEEtran.tex` (`arXiv:2110.01133v2`):

* Eq. (1) (`IEEEtran.tex:311–313`): `channelGain`, `distSq`, `dist3D`.
* Eq. (2)–(3) (`IEEEtran.tex:324–327`): `IsChannelSorted`.
* Eq. (5) (`IEEEtran.tex:336–338`): `lifetime`.
* Eq. (9) (`IEEEtran.tex:412`), Problem (11) (`IEEEtran.tex:420–428`): `allowablePower`,
  `IsFeasibleP1`, `IsFeasibleP2`, `isFeasibleP1_iff_isFeasibleP2`.
* Problem (12) (`IEEEtran.tex:445–452`), Problem (16) (`IEEEtran.tex:479–485`): `IsDistSorted`,
  `IsLinearDistSorted`, `IsFeasibleP2Lin`, `isDistSorted_iff_isLinearDistSorted`, `qos_iff_linear`.
* Lemma 1 (`IEEEtran.tex:494–499`), Problem (19) (`IEEEtran.tex:504–512`): `powerCoeff`,
  `barPower`, `IsFeasibleP2Loc`.
* Problem (24) (`IEEEtran.tex:634–645`): `IsBinaryOrder`, `sinrBinary`, `IsFeasibleP3`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for discrepancies in later sections).
-/

public section
noncomputable section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2110_01133

/-! ### 1. Physical Model Quantities -/

section ModelQuantities

/-- Squared 3D Euclidean distance `‖q - w_k‖² + H²` between a UAV at horizontal position `q` and
altitude `H` and a ground IoT device at horizontal position `w_k`. -/
def distSq (q w_k : EuclideanSpace ℝ (Fin 2)) (H : ℝ) : ℝ :=
  ‖q - w_k‖ ^ 2 + H ^ 2

/-- Defining formula for `distSq`. -/
theorem distSq_def (q w_k : EuclideanSpace ℝ (Fin 2)) (H : ℝ) :
    distSq q w_k H = ‖q - w_k‖ ^ 2 + H ^ 2 := by rfl

/-- Evaluation lemma for `distSq`. -/
@[simp, grind =]
theorem distSq_apply (q w_k : EuclideanSpace ℝ (Fin 2)) (H : ℝ) :
    distSq q w_k H = ‖q - w_k‖ ^ 2 + H ^ 2 := by rfl

/-- Squared 3D distance is strictly positive whenever the UAV altitude `H` is positive. -/
theorem distSq_pos {q w_k : EuclideanSpace ℝ (Fin 2)} {H : ℝ} (hH : 0 < H) :
    0 < distSq q w_k H := by
  rw [distSq_apply]
  positivity

/-- Three-dimensional Euclidean distance `√(‖q - w_k‖² + H²)` between UAV and ground device. -/
def dist3D (q w_k : EuclideanSpace ℝ (Fin 2)) (H : ℝ) : ℝ :=
  Real.sqrt (distSq q w_k H)

/-- Defining formula for `dist3D`. -/
theorem dist3D_def (q w_k : EuclideanSpace ℝ (Fin 2)) (H : ℝ) :
    dist3D q w_k H = Real.sqrt (distSq q w_k H) := by rfl

/-- Evaluation lemma for `dist3D`. -/
@[simp, grind =]
theorem dist3D_apply (q w_k : EuclideanSpace ℝ (Fin 2)) (H : ℝ) :
    dist3D q w_k H = Real.sqrt (distSq q w_k H) := by rfl

/-- Three-dimensional distance is strictly positive whenever `H > 0`. -/
theorem dist3D_pos {q w_k : EuclideanSpace ℝ (Fin 2)} {H : ℝ} (hH : 0 < H) :
    0 < dist3D q w_k H := by
  rw [dist3D_apply]
  exact Real.sqrt_pos.mpr (distSq_pos hH)

/-- Free-space LoS channel power gain `ρ₀ / (‖q - w_k‖² + H²)` from a ground device to the UAV. -/
def channelGain (ρ₀ H : ℝ) (q w_k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ρ₀ / distSq q w_k H

/-- Defining formula for `channelGain`. -/
theorem channelGain_def (ρ₀ H : ℝ) (q w_k : EuclideanSpace ℝ (Fin 2)) :
    channelGain ρ₀ H q w_k = ρ₀ / distSq q w_k H := by rfl

/-- Evaluation lemma for `channelGain`. -/
@[simp, grind =]
theorem channelGain_apply (ρ₀ H : ℝ) (q w_k : EuclideanSpace ℝ (Fin 2)) :
    channelGain ρ₀ H q w_k = ρ₀ / distSq q w_k H := by rfl

/-- Channel power gain is strictly positive whenever `ρ₀ > 0` and `H > 0`. -/
theorem channelGain_pos {ρ₀ H : ℝ} {q w_k : EuclideanSpace ℝ (Fin 2)}
    (hρ : 0 < ρ₀) (hH : 0 < H) : 0 < channelGain ρ₀ H q w_k := by
  rw [channelGain_apply]
  exact div_pos hρ (distSq_pos hH)

/-- Multi-user NOMA interference power experienced when decoding the `m`-th signal under decoding
permutation `π` (sum of received powers from devices decoded strictly later, i.e., `m < n`). -/
def interferencePower {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (m : Fin K) : ℝ :=
  ∑ n : Fin K, if m < n then p (π n) * channelGain ρ₀ H q (w (π n)) else 0

/-- Defining formula for `interferencePower`. -/
theorem interferencePower_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) :
    interferencePower w H ρ₀ q p π =
      fun m ↦ ∑ n : Fin K, if m < n then p (π n) * channelGain ρ₀ H q (w (π n)) else 0 := by
  rfl

/-- Evaluation lemma for `interferencePower`. -/
@[simp, grind =]
theorem interferencePower_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (m : Fin K) :
    interferencePower w H ρ₀ q p π m =
      ∑ n : Fin K, if m < n then p (π n) * channelGain ρ₀ H q (w (π n)) else 0 := by rfl

/-- Interference power is non-negative when device transmit powers, `ρ₀`, and `H` are
non-negative / positive. -/
theorem interferencePower_nonneg {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ} {π : Equiv.Perm (Fin K)}
    (hH : 0 < H) (hρ : 0 < ρ₀) (hp : ∀ k, 0 ≤ p k) (m : Fin K) :
    0 ≤ interferencePower w H ρ₀ q p π m := by
  rw [interferencePower_apply]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hp (π n)) (channelGain_pos hρ hH).le
  · exact le_rfl

/-- Signal-to-interference-plus-noise ratio (SINR) for the `m`-th decoded device `π m` under
uplink NOMA decoding permutation `π`. -/
def sinr {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (m : Fin K) : ℝ :=
  (p (π m) * channelGain ρ₀ H q (w (π m))) / (interferencePower w H ρ₀ q p π m + sigmaSq)

/-- Defining formula for `sinr`. -/
theorem sinr_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) :
    sinr w H ρ₀ sigmaSq q p π = fun m ↦
      (p (π m) * channelGain ρ₀ H q (w (π m))) / (interferencePower w H ρ₀ q p π m + sigmaSq) := by
  rfl

/-- Evaluation lemma for `sinr`. -/
@[simp, grind =]
theorem sinr_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (m : Fin K) :
    sinr w H ρ₀ sigmaSq q p π m =
      (p (π m) * channelGain ρ₀ H q (w (π m))) / (interferencePower w H ρ₀ q p π m + sigmaSq) := by
  rfl

/-- Uplink transmission lifetime `E_k / (p_k + P_c)` of an IoT device with battery energy `E_k`,
transmit power `p_k`, and circuit power `P_c`. -/
def lifetime (E_k P_c p_k : ℝ) : ℝ :=
  E_k / (p_k + P_c)

/-- Defining formula for `lifetime`. -/
theorem lifetime_def (E_k P_c p_k : ℝ) :
    lifetime E_k P_c p_k = E_k / (p_k + P_c) := by rfl

/-- Evaluation lemma for `lifetime`. -/
@[simp, grind =]
theorem lifetime_apply (E_k P_c p_k : ℝ) :
    lifetime E_k P_c p_k = E_k / (p_k + P_c) := by rfl

/-- Allowable transmit power bound `min P_max (I_th / (z_k - ε_sq * log ϱ))` induced by the
maximum device power `P_max` and the interference outage constraint. -/
def allowablePower (P_max I_th ε_sq ϱ z_k : ℝ) : ℝ :=
  min P_max (I_th / (z_k - ε_sq * Real.log ϱ))

/-- Defining formula for `allowablePower`. -/
theorem allowablePower_def (P_max I_th ε_sq ϱ z_k : ℝ) :
    allowablePower P_max I_th ε_sq ϱ z_k =
      min P_max (I_th / (z_k - ε_sq * Real.log ϱ)) := by rfl

/-- Evaluation lemma for `allowablePower`. -/
@[simp, grind =]
theorem allowablePower_apply (P_max I_th ε_sq ϱ z_k : ℝ) :
    allowablePower P_max I_th ε_sq ϱ z_k =
      min P_max (I_th / (z_k - ε_sq * Real.log ϱ)) := by rfl

/-- Geometric closed-form power coefficient
`c_m = ((2^r* - 1) * sigmaSq / ρ₀) * 2^((K - 1 - m) * r*)` at 0-based decoding rank `m : Fin K`. -/
def powerCoeff (K : ℕ) (r_star sigmaSq ρ₀ : ℝ) (m : Fin K) : ℝ :=
  (((2 : ℝ) ^ r_star - 1) * sigmaSq / ρ₀) * (2 : ℝ) ^ (((K - 1 - m.val : ℕ) : ℝ) * r_star)

/-- Defining formula for `powerCoeff`. -/
theorem powerCoeff_def (K : ℕ) (r_star sigmaSq ρ₀ : ℝ) :
    powerCoeff K r_star sigmaSq ρ₀ = fun m : Fin K ↦
      (((2 : ℝ) ^ r_star - 1) * sigmaSq / ρ₀) *
        (2 : ℝ) ^ (((K - 1 - m.val : ℕ) : ℝ) * r_star) := by rfl

/-- Evaluation lemma for `powerCoeff`. -/
@[simp, grind =]
theorem powerCoeff_apply (K : ℕ) (r_star sigmaSq ρ₀ : ℝ) (m : Fin K) :
    powerCoeff K r_star sigmaSq ρ₀ m =
      (((2 : ℝ) ^ r_star - 1) * sigmaSq / ρ₀) *
        (2 : ℝ) ^ (((K - 1 - m.val : ℕ) : ℝ) * r_star) := by rfl

/-- `powerCoeff` is strictly positive when `r_star > 0`, `sigmaSq > 0`, and `ρ₀ > 0`. -/
theorem powerCoeff_pos {K : ℕ} {r_star sigmaSq ρ₀ : ℝ}
    (hr : 0 < r_star) (hσ : 0 < sigmaSq) (hρ : 0 < ρ₀) (m : Fin K) :
    0 < powerCoeff K r_star sigmaSq ρ₀ m := by
  rw [powerCoeff_apply]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ r_star :=
    Real.one_lt_rpow (by norm_num) hr
  have h1 : 0 < (2 : ℝ) ^ r_star - 1 := sub_pos.mpr hpow
  have h2 : 0 < (2 : ℝ) ^ (((K - 1 - m.val : ℕ) : ℝ) * r_star) :=
    Real.rpow_pos_of_pos (by norm_num) _
  exact mul_pos (div_pos (mul_pos h1 hσ) hρ) h2

/-- Normalized allowable squared-distance threshold `P̃_{π(m)} / c_m` appearing in the reduced
location-optimization subproblem. -/
def barPower (K : ℕ) (r_star sigmaSq ρ₀ : ℝ) (P_tilde : Fin K → ℝ)
    (π : Equiv.Perm (Fin K)) (m : Fin K) : ℝ :=
  P_tilde (π m) / powerCoeff K r_star sigmaSq ρ₀ m

/-- Defining formula for `barPower`. -/
theorem barPower_def (K : ℕ) (r_star sigmaSq ρ₀ : ℝ) (P_tilde : Fin K → ℝ)
    (π : Equiv.Perm (Fin K)) :
    barPower K r_star sigmaSq ρ₀ P_tilde π =
      fun m ↦ P_tilde (π m) / powerCoeff K r_star sigmaSq ρ₀ m := by rfl

/-- Evaluation lemma for `barPower`. -/
@[simp, grind =]
theorem barPower_apply (K : ℕ) (r_star sigmaSq ρ₀ : ℝ) (P_tilde : Fin K → ℝ)
    (π : Equiv.Perm (Fin K)) (m : Fin K) :
    barPower K r_star sigmaSq ρ₀ P_tilde π m =
      P_tilde (π m) / powerCoeff K r_star sigmaSq ρ₀ m := by rfl

end ModelQuantities

/-! ### 2. Decoding Order and Problem Feasibility Predicates -/

section ProblemDefinitions

/-- Decoding-order monotonicity in channel gains: `m ≤ n` implies `h_{π(m)} ≥ h_{π(n)}`. -/
def IsChannelSorted {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) : Prop :=
  ∀ m n : Fin K, m ≤ n → channelGain ρ₀ H q (w (π n)) ≤ channelGain ρ₀ H q (w (π m))

/-- Defining condition for `IsChannelSorted`. -/
theorem isChannelSorted_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) :
    IsChannelSorted w H ρ₀ q π ↔
      ∀ m n : Fin K, m ≤ n → channelGain ρ₀ H q (w (π n)) ≤ channelGain ρ₀ H q (w (π m)) := by
  rfl

/-- Decoding-order monotonicity in 3D distances: `m ≤ n` implies `d_{π(m)} ≤ d_{π(n)}`. -/
def IsDistSorted {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) : Prop :=
  ∀ m n : Fin K, m ≤ n → dist3D q (w (π m)) H ≤ dist3D q (w (π n)) H

/-- Defining condition for `IsDistSorted`. -/
theorem isDistSorted_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) :
    IsDistSorted w H q π ↔
      ∀ m n : Fin K, m ≤ n → dist3D q (w (π m)) H ≤ dist3D q (w (π n)) H := by rfl

/-- Linearized adjacent decoding-order constraints:
`2 ⟪w_{π(m+1)} - w_{π(m)}, q⟫ ≤ ‖w_{π(m+1)}‖² - ‖w_{π(m)}‖²` for all `m + 1 < K`. -/
def IsLinearDistSorted {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) : Prop :=
  ∀ (m : ℕ) (hm : m + 1 < K),
    2 * ⟪w (π ⟨m + 1, hm⟩) - w (π ⟨m, Nat.lt_of_succ_lt hm⟩), q⟫_ℝ ≤
      ‖w (π ⟨m + 1, hm⟩)‖ ^ 2 - ‖w (π ⟨m, Nat.lt_of_succ_lt hm⟩)‖ ^ 2

/-- Defining condition for `IsLinearDistSorted`. -/
theorem isLinearDistSorted_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) :
    IsLinearDistSorted w q π ↔
      ∀ (m : ℕ) (hm : m + 1 < K),
        2 * ⟪w (π ⟨m + 1, hm⟩) - w (π ⟨m, Nat.lt_of_succ_lt hm⟩), q⟫_ℝ ≤
          ‖w (π ⟨m + 1, hm⟩)‖ ^ 2 - ‖w (π ⟨m, Nat.lt_of_succ_lt hm⟩)‖ ^ 2 := by rfl

/-- Channel-gain sorting is equivalent to 3D distance sorting whenever `ρ₀ > 0` and `H > 0`. -/
theorem isChannelSorted_iff_isDistSorted {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {π : Equiv.Perm (Fin K)}
    (hH : 0 < H) (hρ : 0 < ρ₀) :
    IsChannelSorted w H ρ₀ q π ↔ IsDistSorted w H q π := by
  rw [isChannelSorted_def, isDistSorted_def]
  refine forall₂_congr fun m n ↦ imp_congr_right fun _ ↦ ?_
  rw [channelGain_apply, channelGain_apply, dist3D_apply, dist3D_apply]
  have hdm : 0 < distSq q (w (π m)) H := distSq_pos hH
  have hdn : 0 < distSq q (w (π n)) H := distSq_pos hH
  rw [div_le_div_iff_of_pos_left hρ hdn hdm, Real.sqrt_le_sqrt_iff hdn.le]

/-- Squared-distance expansion identity `‖q - u‖² - ‖q - v‖² = 2 ⟪v - u, q⟫ + ‖u‖² - ‖v‖²`. -/
theorem norm_sub_sq_sub_norm_sub_sq (q u v : EuclideanSpace ℝ (Fin 2)) :
    ‖q - u‖ ^ 2 - ‖q - v‖ ^ 2 = 2 * ⟪v - u, q⟫_ℝ + ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real q u, norm_sub_sq_real q v, inner_sub_left, real_inner_comm q u,
    real_inner_comm q v]
  ring

/-- 3D distance sorting is equivalent to the linearized adjacent inequalities
`IsLinearDistSorted`. -/
theorem isDistSorted_iff_isLinearDistSorted {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {π : Equiv.Perm (Fin K)} (hH : 0 < H) :
    IsDistSorted w H q π ↔ IsLinearDistSorted w q π := by
  rw [isDistSorted_def, isLinearDistSorted_def]
  have hadj : ∀ m n : Fin K, m ≤ n →
      (∀ (i : ℕ) (hi : i + 1 < K), dist3D q (w (π ⟨i, Nat.lt_of_succ_lt hi⟩)) H ≤
        dist3D q (w (π ⟨i + 1, hi⟩)) H) →
      dist3D q (w (π m)) H ≤ dist3D q (w (π n)) H := by
    intro ⟨m, hm⟩ ⟨n, hn⟩ hmn hstep
    induction n with
    | zero =>
      have hm0 : m = 0 := Nat.le_zero.mp hmn
      subst hm0; exact le_rfl
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        exact (ih (Nat.lt_of_succ_lt hn) hle).trans (hstep n hn)
  have hsq : ∀ a b : Fin K, dist3D q (w (π a)) H ≤ dist3D q (w (π b)) H ↔
      2 * ⟪w (π b) - w (π a), q⟫_ℝ ≤ ‖w (π b)‖ ^ 2 - ‖w (π a)‖ ^ 2 := by
    intro a b
    rw [dist3D_apply, dist3D_apply, Real.sqrt_le_sqrt_iff (distSq_pos hH).le, distSq_apply,
      distSq_apply]
    have hexp := norm_sub_sq_sub_norm_sub_sq q (w (π a)) (w (π b))
    constructor <;> intro h <;> linarith
  constructor
  · intro h i hi
    exact (hsq ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩).mp
      (h ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.le_succ i))
  · intro h m n hmn
    exact hadj m n hmn (fun i hi ↦ (hsq ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩).mpr (h i hi))

/-- Logarithmic QoS constraint `r* ≤ log₂(1 + num / den)` is equivalent to the bilinear form
`(2^r* - 1) * den ≤ num` whenever `0 ≤ num` and `0 < den`. -/
theorem qos_iff_linear {num den r_star : ℝ} (hnum : 0 ≤ num) (hden : 0 < den) :
    r_star ≤ Real.logb 2 (1 + num / den) ↔ ((2 : ℝ) ^ r_star - 1) * den ≤ num := by
  have hpos : 0 < 1 + num / den := by
    have : 0 ≤ num / den := div_nonneg hnum hden.le
    linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, ← sub_le_iff_le_add']
  have hrhs : num / den * den = num := div_mul_cancel₀ num hden.ne'
  constructor
  · intro h
    calc
      ((2 : ℝ) ^ r_star - 1) * den ≤ (num / den) * den :=
        mul_le_mul_of_nonneg_right h hden.le
      _ = num := hrhs
  · intro h
    exact (le_div_iff₀ hden).mpr h

/-- Max-min lifetime problem feasibility (after replacing the outage bound by the deterministic
allowable power `P_tilde`): `(η, q, p, π)` satisfies `E_k / (p_k + P_c) ≥ η`,
`0 ≤ p_k ≤ P_tilde_k`, QoS `log₂(1 + γ) ≥ r*`, and channel-gain sorting. -/
def IsFeasibleP1 {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ)
    (η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) : Prop :=
  (∀ m : Fin K, η ≤ lifetime (E (π m)) P_c (p (π m))) ∧
    (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_tilde (π m)) ∧
    (∀ m : Fin K, r_star ≤ Real.logb 2 (1 + sinr w H ρ₀ sigmaSq q p π m)) ∧
    IsChannelSorted w H ρ₀ q π

/-- Defining condition for `IsFeasibleP1`. -/
theorem isFeasibleP1_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ)
    (π : Equiv.Perm (Fin K)) :
    IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star η q p π ↔
      (∀ m : Fin K, η ≤ lifetime (E (π m)) P_c (p (π m))) ∧
      (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_tilde (π m)) ∧
      (∀ m : Fin K, r_star ≤ Real.logb 2 (1 + sinr w H ρ₀ sigmaSq q p π m)) ∧
      IsChannelSorted w H ρ₀ q π := by rfl

/-- Epigraph-inverted minimization problem feasibility (`ζ = 1 / η`): `(ζ, q, p, π)` satisfies
`p_k + P_c ≤ ζ * E_k`, `0 ≤ p_k ≤ P_tilde_k`, QoS, and distance sorting. -/
def IsFeasibleP2 {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) : Prop :=
  (∀ m : Fin K, p (π m) + P_c ≤ ζ * E (π m)) ∧
    (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_tilde (π m)) ∧
    (∀ m : Fin K, r_star ≤ Real.logb 2 (1 + sinr w H ρ₀ sigmaSq q p π m)) ∧
    IsDistSorted w H q π

/-- Defining condition for `IsFeasibleP2`. -/
theorem isFeasibleP2_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ)
    (π : Equiv.Perm (Fin K)) :
    IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π ↔
      (∀ m : Fin K, p (π m) + P_c ≤ ζ * E (π m)) ∧
      (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_tilde (π m)) ∧
      (∀ m : Fin K, r_star ≤ Real.logb 2 (1 + sinr w H ρ₀ sigmaSq q p π m)) ∧
      IsDistSorted w H q π := by rfl

/-- Exact feasibility equivalence between the max-min lifetime problem `IsFeasibleP1` (with `η > 0`)
and its inverted epigraph minimization `IsFeasibleP2` (via `ζ = η⁻¹`) when `P_c > 0`. -/
theorem isFeasibleP1_iff_isFeasibleP2 {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ₀) (hE : ∀ k, 0 < E k) (hPc : 0 < P_c)
    {η : ℝ} (hη : 0 < η) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ)
    (π : Equiv.Perm (Fin K)) :
    IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star η q p π ↔
      IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star η⁻¹ q p π := by
  rw [isFeasibleP1_def, isFeasibleP2_def, isChannelSorted_iff_isDistSorted hH hρ]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun m ↦ ?_, h2, h3, h4⟩
    have hlife := h1 m
    rw [lifetime_apply] at hlife
    have hden : 0 < p (π m) + P_c := add_pos_of_nonneg_of_pos (h2 m).1 hPc
    have hmul : η * (p (π m) + P_c) ≤ E (π m) := (le_div_iff₀ hden).mp hlife
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hη.le)
    rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hinv
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun m ↦ ?_, h2, h3, h4⟩
    have hlin := h1 m
    rw [lifetime_apply]
    have hden : 0 < p (π m) + P_c := add_pos_of_nonneg_of_pos (h2 m).1 hPc
    refine (le_div_iff₀ hden).mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hlin hη.le
    rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at hmul
    have hEpos := hE (π m)
    linarith

/-- Linearized fixed-order problem feasibility: replaces log-QoS with its bilinear inequality
and distance sorting with `IsLinearDistSorted`. -/
def IsFeasibleP2Lin {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) : Prop :=
  (∀ m : Fin K, p (π m) + P_c ≤ ζ * E (π m)) ∧
    (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_tilde (π m)) ∧
    (∀ m : Fin K, ((2 : ℝ) ^ r_star - 1) * (interferencePower w H ρ₀ q p π m + sigmaSq) ≤
      p (π m) * channelGain ρ₀ H q (w (π m))) ∧
    IsLinearDistSorted w q π

/-- Defining condition for `IsFeasibleP2Lin`. -/
theorem isFeasibleP2Lin_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ)
    (π : Equiv.Perm (Fin K)) :
    IsFeasibleP2Lin w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π ↔
      (∀ m : Fin K, p (π m) + P_c ≤ ζ * E (π m)) ∧
      (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_tilde (π m)) ∧
      (∀ m : Fin K, ((2 : ℝ) ^ r_star - 1) * (interferencePower w H ρ₀ q p π m + sigmaSq) ≤
        p (π m) * channelGain ρ₀ H q (w (π m))) ∧
      IsLinearDistSorted w q π := by rfl

/-- Fixed-order problem `IsFeasibleP2` is equivalent to its linearized reformulation
`IsFeasibleP2Lin` under physical positivity assumptions. -/
theorem isFeasibleP2_iff_isFeasibleP2Lin {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) :
    IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π ↔
      IsFeasibleP2Lin w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π := by
  rw [isFeasibleP2_def, isFeasibleP2Lin_def, isDistSorted_iff_isLinearDistSorted hH]
  constructor
  · rintro ⟨h1, hp, hqos, hsort⟩
    refine ⟨h1, hp, fun m ↦ ?_, hsort⟩
    have hp_all : ∀ k, 0 ≤ p k := fun k ↦ by simpa using (hp (π.symm k)).1
    have hden : 0 < interferencePower w H ρ₀ q p π m + sigmaSq := by
      linarith [interferencePower_nonneg (w := w) (q := q) (π := π) hH hρ hp_all m]
    have hnum : 0 ≤ p (π m) * channelGain ρ₀ H q (w (π m)) :=
      mul_nonneg (hp m).1 (channelGain_pos hρ hH).le
    exact (qos_iff_linear hnum hden).mp (by simpa [sinr_apply] using hqos m)
  · rintro ⟨h1, hp, hlin, hsort⟩
    refine ⟨h1, hp, fun m ↦ ?_, hsort⟩
    have hp_all : ∀ k, 0 ≤ p k := fun k ↦ by simpa using (hp (π.symm k)).1
    have hden : 0 < interferencePower w H ρ₀ q p π m + sigmaSq := by
      linarith [interferencePower_nonneg (w := w) (q := q) (π := π) hH hρ hp_all m]
    have hnum : 0 ≤ p (π m) * channelGain ρ₀ H q (w (π m)) :=
      mul_nonneg (hp m).1 (channelGain_pos hρ hH).le
    simpa [sinr_apply] using (qos_iff_linear hnum hden).mpr (hlin m)

/-- Reduced convex UAV-location optimization problem feasibility (after eliminating `p` via the
closed-form minimal QoS power allocation). -/
def IsFeasibleP2Loc {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) : Prop :=
  (∀ m : Fin K, P_c + powerCoeff K r_star sigmaSq ρ₀ m * distSq q (w (π m)) H ≤ ζ * E (π m)) ∧
    (∀ m : Fin K, distSq q (w (π m)) H ≤ barPower K r_star sigmaSq ρ₀ P_tilde π m) ∧
    IsLinearDistSorted w q π

/-- Defining condition for `IsFeasibleP2Loc`. -/
theorem isFeasibleP2Loc_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin K)) :
    IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π ↔
      (∀ m : Fin K,
        P_c + powerCoeff K r_star sigmaSq ρ₀ m * distSq q (w (π m)) H ≤ ζ * E (π m)) ∧
      (∀ m : Fin K, distSq q (w (π m)) H ≤ barPower K r_star sigmaSq ρ₀ P_tilde π m) ∧
      IsLinearDistSorted w q π := by rfl

/-- Binary SIC decoding-order matrix constraints: strict distance-gap monotonicity off the
diagonal, zero diagonal, pairwise complementarity, and linear transitivity. -/
def IsBinaryOrder {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) : Prop :=
  (∀ k j : Fin K, k ≠ j →
    (dist3D q (w j) H < dist3D q (w k) H → α k j = 0) ∧
    (dist3D q (w k) H < dist3D q (w j) H → α k j = 1) ∧
    (dist3D q (w k) H = dist3D q (w j) H → α k j = 0 ∨ α k j = 1)) ∧
  (∀ k : Fin K, α k k = 0) ∧
  (∀ k j : Fin K, k ≠ j → α k j + α j k = 1) ∧
  (∀ k j i : Fin K, α k j + α j i - 1 ≤ α k i)

/-- Defining condition for `IsBinaryOrder`. -/
theorem isBinaryOrder_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) :
    IsBinaryOrder w H q α ↔
      (∀ k j : Fin K, k ≠ j →
        (dist3D q (w j) H < dist3D q (w k) H → α k j = 0) ∧
        (dist3D q (w k) H < dist3D q (w j) H → α k j = 1) ∧
        (dist3D q (w k) H = dist3D q (w j) H → α k j = 0 ∨ α k j = 1)) ∧
      (∀ k : Fin K, α k k = 0) ∧
      (∀ k j : Fin K, k ≠ j → α k j + α j k = 1) ∧
      (∀ k j i : Fin K, α k j + α j i - 1 ≤ α k i) := by rfl

/-- Every entry of a matrix satisfying `IsBinaryOrder` belongs to `{0, 1}`. -/
theorem isBinaryOrder_zero_or_one {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k j : Fin K) :
    α k j = 0 ∨ α k j = 1 := by
  by_cases hkj : k = j
  · subst hkj; exact Or.inl (hα.2.1 k)
  · rcases lt_trichotomy (dist3D q (w k) H) (dist3D q (w j) H) with hlt | heq | hgt
    · exact Or.inr ((hα.1 k j hkj).2.1 hlt)
    · exact (hα.1 k j hkj).2.2 heq
    · exact Or.inl ((hα.1 k j hkj).1 hgt)

/-- SINR of device `k` under binary interference matrix `α`. -/
def sinrBinary {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (α : Fin K → Fin K → ℝ) (k : Fin K) : ℝ :=
  (p k * channelGain ρ₀ H q (w k)) /
    ((∑ j : Fin K, if j ≠ k then α k j * p j * channelGain ρ₀ H q (w j) else 0) + sigmaSq)

/-- Defining formula for `sinrBinary`. -/
theorem sinrBinary_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (α : Fin K → Fin K → ℝ) :
    sinrBinary w H ρ₀ sigmaSq q p α = fun k ↦
      (p k * channelGain ρ₀ H q (w k)) /
        ((∑ j : Fin K, if j ≠ k then α k j * p j * channelGain ρ₀ H q (w j) else 0) +
          sigmaSq) :=
  by rfl

/-- Evaluation lemma for `sinrBinary`. -/
@[simp, grind =]
theorem sinrBinary_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (α : Fin K → Fin K → ℝ) (k : Fin K) :
    sinrBinary w H ρ₀ sigmaSq q p α k =
      (p k * channelGain ρ₀ H q (w k)) /
        ((∑ j : Fin K, if j ≠ k then α k j * p j * channelGain ρ₀ H q (w j) else 0) +
          sigmaSq) :=
  by rfl

/-- Feasibility predicate for the binary decoding-order reformulation. -/
def IsFeasibleP3 {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (α : Fin K → Fin K → ℝ) : Prop :=
  (∀ k : Fin K, p k + P_c ≤ ζ * E k) ∧
    (∀ k : Fin K, 0 ≤ p k ∧ p k ≤ P_tilde k) ∧
    (∀ k : Fin K, r_star ≤ Real.logb 2 (1 + sinrBinary w H ρ₀ sigmaSq q p α k)) ∧
    IsBinaryOrder w H q α

/-- Defining condition for `IsFeasibleP3`. -/
theorem isFeasibleP3_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (p : Fin K → ℝ) (α : Fin K → Fin K → ℝ) :
    IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α ↔
      (∀ k : Fin K, p k + P_c ≤ ζ * E k) ∧
      (∀ k : Fin K, 0 ≤ p k ∧ p k ≤ P_tilde k) ∧
      (∀ k : Fin K, r_star ≤ Real.logb 2 (1 + sinrBinary w H ρ₀ sigmaSq q p α k)) ∧
      IsBinaryOrder w H q α := by rfl

end ProblemDefinitions

/-! ### 3. Concrete Non-Vacuity Witness on `Fin 2` -/

section NonVacuity

private def witnessPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma witnessPt_zero : witnessPt 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [witnessPt]

private lemma witnessPt_norm_sq (x₀ y₀ x₁ y₁ : ℝ) :
    ‖witnessPt x₀ y₀ - witnessPt x₁ y₁‖ ^ 2 = (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [witnessPt, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Non-vacuous intended-domain witness with two distinct ground devices (`w 0 = (0, 0)`,
`w 1 = (1, 0)`), strictly positive parameters, and a feasible tuple for `IsFeasibleP1`,
`IsFeasibleP2`, and `IsFeasibleP2Loc`. -/
theorem exists_intended_feasible_fin2 :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star η q₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin 2 → ℝ)
      (π : Equiv.Perm (Fin 2)),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ 0 < P_c ∧ 0 < r_star ∧
      0 < η ∧ IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star η q p π ∧
      IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star η⁻¹ q p π ∧
      IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star q₀ q π := by
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![witnessPt 0 0, witnessPt 1 0]
  let q : EuclideanSpace ℝ (Fin 2) := witnessPt 0 0
  let E : Fin 2 → ℝ := ![10, 10]
  let P_tilde : Fin 2 → ℝ := ![1, 1]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let π : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  refine ⟨w, 1, 10, 1, E, P_tilde, 1 / 2, 1, 1, 1, q, p, π, ?_, by norm_num, by norm_num,
    by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro h
    have h0 : ‖w 0 - w 1‖ ^ 2 = (0 : ℝ) := by simp [h]
    have h1 : ‖w 0 - w 1‖ ^ 2 = (1 : ℝ) := by
      dsimp [w]
      rw [witnessPt_norm_sq]
      norm_num
    linarith
  · intro k; fin_cases k <;> norm_num [E]
  have hsq0 : ‖q - w 0‖ ^ 2 = 0 := by
    dsimp [q, w]; rw [witnessPt_norm_sq]; norm_num
  have hsq1 : ‖q - w 1‖ ^ 2 = 1 := by
    dsimp [q, w]; rw [witnessPt_norm_sq]; norm_num
  have hP2Loc : IsFeasibleP2Loc w 1 10 1 E P_tilde (1 / 2) 1 1 q π := by
    rw [isFeasibleP2Loc_def]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_, ?_⟩
    · fin_cases m
      · dsimp; simp [π, E, distSq_apply, hsq0]; norm_num
      · dsimp; simp [π, E, distSq_apply, hsq1]; norm_num
    · fin_cases m
      · dsimp; simp [π, P_tilde, barPower_apply, distSq_apply, hsq0]; norm_num
      · dsimp; simp [π, P_tilde, barPower_apply, distSq_apply, hsq1]; norm_num
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      have hq0 : q = 0 := witnessPt_zero
      have hw0 : ‖w 0‖ ^ 2 = 0 := by
        change ‖witnessPt 0 0‖ ^ 2 = 0
        rw [witnessPt_zero, norm_zero, sq, mul_zero]
      have hw1 : ‖w 1‖ ^ 2 = 1 := by
        change ‖witnessPt 1 0‖ ^ 2 = 1
        simpa [witnessPt_zero] using witnessPt_norm_sq 1 0 0 0
      simp only [π, Equiv.refl_apply]
      rw [show (⟨0 + 1, hm⟩ : Fin 2) = 1 from rfl,
        show (⟨0, Nat.lt_of_succ_lt hm⟩ : Fin 2) = 0 from rfl, hq0, inner_zero_right, hw0, hw1]
      norm_num
  have hP2 : IsFeasibleP2 w 1 10 1 E P_tilde (1 / 2) 1 (1 : ℝ)⁻¹ q p π := by
    rw [isFeasibleP2_iff_isFeasibleP2Lin (by norm_num) (by norm_num) (by norm_num)]
    rw [isFeasibleP2Lin_def]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, hP2Loc.2.2⟩
    · fin_cases m <;> norm_num [π, p, E]
    · fin_cases m <;> norm_num [π, p, P_tilde]
    · fin_cases m
      · have h0 : interferencePower w 1 10 q p π 0 = 5 / 2 := by
          rw [interferencePower_apply, Fin.sum_univ_two]
          simp [π, p, channelGain_apply, distSq_apply, hsq1]
          norm_num
        dsimp
        rw [h0]
        simp [π, p, channelGain_apply, distSq_apply, hsq0]
        norm_num
      · have h1 : interferencePower w 1 10 q p π 1 = 0 := by
          rw [interferencePower_apply, Fin.sum_univ_two]
          simp
        dsimp
        rw [h1]
        simp [π, p, channelGain_apply, distSq_apply, hsq1]
        norm_num
  have hP1 : IsFeasibleP1 w 1 10 1 E P_tilde (1 / 2) 1 1 q p π :=
    (isFeasibleP1_iff_isFeasibleP2 (by norm_num) (by norm_num)
      (fun k ↦ by fin_cases k <;> norm_num [E]) (by norm_num) (by norm_num) q p π).mpr hP2
  exact ⟨hP1, hP2, hP2Loc⟩

end NonVacuity

end Papers.arxiv_2110_01133
