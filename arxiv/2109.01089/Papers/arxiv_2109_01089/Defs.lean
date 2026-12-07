module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianping Ye, Caleb Wan, Samy Wu Fung,
   "Adaptive Uncertainty-Weighted ADMM for Distributed Optimization", arXiv:2109.01089v3,
   https://arxiv.org/abs/2109.01089. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AugmentedLagrangian.ConsensusState
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AUQ-ADMM Stopping Criteria, Penalty Adaptation, and UQ Weight Constructions

Core definitions and structural properties from Sections 2, 3, and 4 of Jianping Ye, Caleb Wan,
and Samy Wu Fung, *Adaptive Uncertainty-Weighted ADMM for Distributed Optimization*
(`arXiv:2109.01089v3`, `mainJANO_revised.tex`), formalized under standard Lean axioms:

1. **Stopping criteria and adaptive scalar/worker penalty rules** (Section 2.1, Eqs. (2.8)–(2.10),
   Sections 2.1.1–2.1.2): primal and dual residual norms, stopping tolerances, residual-balancing
   (RB-ADMM) penalty updates, and spectral safeguarding (AC-ADMM) penalty updates.
2. **Low-rank Hessian diagonal and affine restriction scaling** (Section 3, Eqs. (3.2)–(3.3)):
   symmetric rank-`r` reconstruction `V D Vᵀ`, diagonal extraction `diag(V D Vᵀ)`,
   totalization-free coordinatewise affine scaling `σ_{[a,b]}`, and scaled UQ weight diagonals.
3. **Algorithm 1 shrinking restriction intervals and AUQ-ADMM weight sequences** (Sections 3–4,
   Algorithms 1–2, Eq. (4.8)): shrinking factor `γ_k`, interval endpoints `[a_i, b_i]`, scalar
   growth sequence `c^(k)`, block-diagonal weight matrices `W^(k)` and `(W^(k))⁻¹`,
   `IsAUQWeightSeq`, and the low-rank weight sequence constructor `auqWeightSeq`.

## Main declarations

- **Stopping criteria, RB-ADMM, and AC-ADMM (`§2.1`)**:
  `Papers.arxiv_2109_01089.primalResidualSq`, `Papers.arxiv_2109_01089.dualResidualSq`,
  `Papers.arxiv_2109_01089.primalResidualNorm`, `Papers.arxiv_2109_01089.dualResidualNorm`,
  `Papers.arxiv_2109_01089.primalTol`, `Papers.arxiv_2109_01089.dualTol`,
  `Papers.arxiv_2109_01089.meetsStoppingCriteria`,
  `Papers.arxiv_2109_01089.rbPenaltyUpdate`, `Papers.arxiv_2109_01089.rbPenaltyUpdate_pos`,
  `Papers.arxiv_2109_01089.acRawPenalty`, `Papers.arxiv_2109_01089.acRawPenalty_pos`,
  `Papers.arxiv_2109_01089.acPenaltyUpdate`,
  `Papers.arxiv_2109_01089.acPenaltyUpdate_pos`,
  `Papers.arxiv_2109_01089.acPenaltyUpdate_mem_Icc`.
- **Low-rank UQ weights and affine scaling (`§3`)**:
  `Papers.arxiv_2109_01089.lowRankApprox`, `Papers.arxiv_2109_01089.lowRankDiag`,
  `Papers.arxiv_2109_01089.affineScale`, `Papers.arxiv_2109_01089.affineScale_mem_Icc`,
  `Papers.arxiv_2109_01089.affineScale_eq_linear_of_exists_ne`,
  `Papers.arxiv_2109_01089.affineScale_attains_bounds`,
  `Papers.arxiv_2109_01089.uqWeightDiag`, `Papers.arxiv_2109_01089.uqWeightDiag_mem_Icc`,
  `Papers.arxiv_2109_01089.uqWeightDiag_pos`.
- **Shrinking restriction intervals and weight sequences (`§3–§4`)**:
  `Papers.arxiv_2109_01089.shrinkingFactor`, `Papers.arxiv_2109_01089.intervalLower`,
  `Papers.arxiv_2109_01089.intervalUpper`, `Papers.arxiv_2109_01089.weightGrowthCoeff`,
  `Papers.arxiv_2109_01089.blockWeightMatrix`, `Papers.arxiv_2109_01089.invBlockWeightMatrix`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq`, `Papers.arxiv_2109_01089.auqWeightSeq`.

## Source correspondence

Anchored to `mainJANO_revised.tex` (`arXiv:2109.01089v3`):

- Section 2.1 (Eqs. (2.8)–(2.10), Sections 2.1.1–2.1.2):
  `primalResidualSq`, `dualResidualSq`, `primalResidualNorm`, `dualResidualNorm`, `primalTol`,
  `dualTol`, `meetsStoppingCriteria`, `rbPenaltyUpdate`, `rbPenaltyUpdate_pos`, `acRawPenalty`,
  `acRawPenalty_pos`, `acPenaltyUpdate`, `acPenaltyUpdate_pos`, `acPenaltyUpdate_mem_Icc`.
- Sections 3–4 (Eqs. (3.2)–(3.3), Algorithms 1–2, Eqs. (4.3) and (4.8)):
  `lowRankApprox`, `lowRankDiag`, `affineScale`, `uqWeightDiag`, `shrinkingFactor`,
  `intervalLower`, `intervalUpper`, `weightGrowthCoeff`, `blockWeightMatrix`,
  `invBlockWeightMatrix`, `IsAUQWeightSeq`, `auqWeightSeq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_01089

open Finset Optimization.ConsensusADMM

/-! ### Section 2.1: Stopping Residuals, RB-ADMM, and AC-ADMM -/

section StoppingAndPenalty

variable {N n : ℕ}

/-- Squared Euclidean norm of the consensus primal residual
`‖r^(k)‖₂² = ∑_{j=1}^N ‖u_j^(k) - v^(k)‖₂²`. -/
def primalResidualSq (u : Fin N → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ j : Fin N, ∑ d : Fin n, (u j d - v d) ^ 2

theorem primalResidualSq_def (u : Fin N → Fin n → ℝ) (v : Fin n → ℝ) :
    primalResidualSq u v = ∑ j : Fin N, ∑ d : Fin n, (u j d - v d) ^ 2 := by rfl

/-- Squared Euclidean norm of the consensus dual residual
`‖s^(k)‖₂² = ∑_{j=1}^N ‖v^(k) - v^(k-1)‖₂²`. -/
def dualResidualSq (N : ℕ) (vCur vPrev : Fin n → ℝ) : ℝ :=
  ∑ _j : Fin N, ∑ d : Fin n, (vCur d - vPrev d) ^ 2

theorem dualResidualSq_def (N : ℕ) (vCur vPrev : Fin n → ℝ) :
    dualResidualSq N vCur vPrev = ∑ _j : Fin N, ∑ d : Fin n, (vCur d - vPrev d) ^ 2 := by rfl

/-- Simplify `dualResidualSq` to `N * ∑_d (vCur d - vPrev d)²`. -/
@[simp, grind =]
theorem dualResidualSq_eq_mul (N : ℕ) (vCur vPrev : Fin n → ℝ) :
    dualResidualSq N vCur vPrev = (N : ℝ) * ∑ d : Fin n, (vCur d - vPrev d) ^ 2 := by
  simp [dualResidualSq]

/-- Nonnegativity of `primalResidualSq`. -/
theorem primalResidualSq_nonneg (u : Fin N → Fin n → ℝ) (v : Fin n → ℝ) :
    0 ≤ primalResidualSq u v := by
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `primalResidualSq u v = 0` iff every local iterate equals the global iterate (`u_j = v`). -/
@[simp, grind =]
theorem primalResidualSq_eq_zero_iff (u : Fin N → Fin n → ℝ) (v : Fin n → ℝ) :
    primalResidualSq u v = 0 ↔ ∀ j d, u j d = v d := by
  simp only [primalResidualSq]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h j d ↦ ?_,
    fun h j _ ↦ Finset.sum_eq_zero fun d _ ↦ by rw [h j d, sub_self, zero_pow two_ne_zero]⟩
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
    (h j (Finset.mem_univ j))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hj d (Finset.mem_univ d)))

/-- Euclidean norm of the consensus primal residual `‖r^(k)‖₂`. -/
def primalResidualNorm (u : Fin N → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (primalResidualSq u v)

theorem primalResidualNorm_def (u : Fin N → Fin n → ℝ) (v : Fin n → ℝ) :
    primalResidualNorm u v = Real.sqrt (primalResidualSq u v) := by rfl

/-- Euclidean norm of the consensus dual residual `‖s^(k)‖₂`. -/
def dualResidualNorm (N : ℕ) (vCur vPrev : Fin n → ℝ) : ℝ :=
  Real.sqrt (dualResidualSq N vCur vPrev)

theorem dualResidualNorm_def (N : ℕ) (vCur vPrev : Fin n → ℝ) :
    dualResidualNorm N vCur vPrev = Real.sqrt (dualResidualSq N vCur vPrev) := by rfl

/-- Primal stopping tolerance `ε_primal` combining absolute and relative residual thresholds. -/
def primalTol (epsAbs epsRel : ℝ) (u : Fin N → Fin n → ℝ) (vCur vPrev : Fin n → ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * epsAbs +
    epsRel * max (Real.sqrt (∑ j : Fin N, ∑ d : Fin n, (u j d) ^ 2))
      (Real.sqrt ((N : ℝ) * ∑ d : Fin n, (vCur d - vPrev d) ^ 2))

theorem primalTol_def (epsAbs epsRel : ℝ) (u : Fin N → Fin n → ℝ) (vCur vPrev : Fin n → ℝ) :
    primalTol epsAbs epsRel u vCur vPrev =
      Real.sqrt (n : ℝ) * epsAbs +
        epsRel * max (Real.sqrt (∑ j : Fin N, ∑ d : Fin n, (u j d) ^ 2))
          (Real.sqrt ((N : ℝ) * ∑ d : Fin n, (vCur d - vPrev d) ^ 2)) := by rfl

/-- Dual stopping tolerance `ε_dual` combining absolute and relative multiplier thresholds. -/
def dualTol (epsAbs epsRel : ℝ) (lam : Fin N → Fin n → ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * epsAbs +
    epsRel * Real.sqrt (∑ j : Fin N, ∑ d : Fin n, (lam j d) ^ 2)

theorem dualTol_def (epsAbs epsRel : ℝ) (lam : Fin N → Fin n → ℝ) :
    dualTol epsAbs epsRel lam =
      Real.sqrt (n : ℝ) * epsAbs +
        epsRel * Real.sqrt (∑ j : Fin N, ∑ d : Fin n, (lam j d) ^ 2) := by rfl

/-- Stopping criteria predicate `‖r^(k)‖₂ ≤ ε_primal ∧ ‖s^(k)‖₂ ≤ ε_dual`. -/
def meetsStoppingCriteria (epsAbs epsRel : ℝ) (yCur yPrev : State (Fin N) (Fin n)) : Prop :=
  primalResidualNorm yCur.u yCur.v ≤ primalTol epsAbs epsRel yCur.u yCur.v yPrev.v ∧
    dualResidualNorm N yCur.v yPrev.v ≤ dualTol epsAbs epsRel yCur.lam

@[simp, grind =]
theorem meetsStoppingCriteria_iff (epsAbs epsRel : ℝ) (yCur yPrev : State (Fin N) (Fin n)) :
    meetsStoppingCriteria epsAbs epsRel yCur yPrev ↔
      primalResidualNorm yCur.u yCur.v ≤ primalTol epsAbs epsRel yCur.u yCur.v yPrev.v ∧
        dualResidualNorm N yCur.v yPrev.v ≤ dualTol epsAbs epsRel yCur.lam := by rfl

/-- Residual-balancing penalty parameter update scaling `ρ` by `τ` or `τ⁻¹` when primal and dual
residual norms differ by more than a factor of `μ`. -/
def rbPenaltyUpdate (mu tau rho rNorm sNorm : ℝ) : ℝ :=
  if mu * sNorm < rNorm then tau * rho
  else if mu * rNorm < sNorm then rho / tau
  else rho

theorem rbPenaltyUpdate_def (mu tau rho rNorm sNorm : ℝ) :
    rbPenaltyUpdate mu tau rho rNorm sNorm =
      if mu * sNorm < rNorm then tau * rho
      else if mu * rNorm < sNorm then rho / tau
      else rho := by rfl

/-- Mutual exclusivity of the two residual-balancing scaling branches when `1 ≤ μ` and residual
norms are nonnegative. -/
theorem rbPenaltyUpdate_not_both {mu rNorm sNorm : ℝ}
    (hmu : 1 ≤ mu) (hr : 0 ≤ rNorm) (hs : 0 ≤ sNorm) :
    ¬ (mu * sNorm < rNorm ∧ mu * rNorm < sNorm) := by
  rintro ⟨h1, h2⟩
  have hsum : mu * (rNorm + sNorm) < rNorm + sNorm := by linarith
  have hge : rNorm + sNorm ≤ mu * (rNorm + sNorm) := by nlinarith
  linarith

/-- Residual balancing preserves strict positivity of `ρ > 0` whenever `τ > 0`. -/
theorem rbPenaltyUpdate_pos {mu tau rho rNorm sNorm : ℝ} (htau : 0 < tau) (hrho : 0 < rho) :
    0 < rbPenaltyUpdate mu tau rho rNorm sNorm := by
  simp only [rbPenaltyUpdate]
  split_ifs
  · exact mul_pos htau hrho
  · exact div_pos hrho htau
  · exact hrho

/-- Raw curvature-based spectral penalty proposal `ρ̂_j^(k+1)` in AC-ADMM selected according to
local curvature estimates `(γ_j^(k), σ_j^(k), β_j^(k))` and correlation thresholds
`(γ_{j,cor}^(k), σ_{j,cor}^(k))` against `ε_cor`. -/
def acRawPenalty (epsCor gamma sigma beta rho gammaCor sigmaCor : ℝ) : ℝ :=
  if epsCor < gammaCor ∧ epsCor < sigmaCor then Real.sqrt (gamma * sigma)
  else if epsCor < gammaCor ∧ sigmaCor ≤ epsCor then gamma
  else if gammaCor ≤ epsCor ∧ epsCor < sigmaCor then beta
  else rho

theorem acRawPenalty_def (epsCor gamma sigma beta rho gammaCor sigmaCor : ℝ) :
    acRawPenalty epsCor gamma sigma beta rho gammaCor sigmaCor =
      if epsCor < gammaCor ∧ epsCor < sigmaCor then Real.sqrt (gamma * sigma)
      else if epsCor < gammaCor ∧ sigmaCor ≤ epsCor then gamma
      else if gammaCor ≤ epsCor ∧ epsCor < sigmaCor then beta
      else rho := by rfl

/-- Strict positivity of `acRawPenalty` whenever the curvature candidates `γ, σ, β` and current
penalty `ρ` are strictly positive. -/
theorem acRawPenalty_pos {epsCor gamma sigma beta rho gammaCor sigmaCor : ℝ}
    (hgamma : 0 < gamma) (hsigma : 0 < sigma) (hbeta : 0 < beta) (hrho : 0 < rho) :
    0 < acRawPenalty epsCor gamma sigma beta rho gammaCor sigmaCor := by
  simp only [acRawPenalty]
  split_ifs
  · exact Real.sqrt_pos.mpr (mul_pos hgamma hsigma)
  · exact hgamma
  · exact hbeta
  · exact hrho

/-- Safeguarded spectral penalty update in AC-ADMM clamping `ρ̂_j^(k+1)` to the multiplicative
trust interval `[ρ_j^(k) / (1 + C_g / k²), (1 + C_g / k²) ρ_j^(k)]`. -/
def acPenaltyUpdate (Cg : ℝ) (k : ℕ) (rho rhoHat : ℝ) : ℝ :=
  let gFactor : ℝ := 1 + Cg / ((k : ℝ) ^ 2)
  max (min rhoHat (gFactor * rho)) (rho / gFactor)

theorem acPenaltyUpdate_def (Cg : ℝ) (k : ℕ) (rho rhoHat : ℝ) :
    acPenaltyUpdate Cg k rho rhoHat =
      let gFactor : ℝ := 1 + Cg / ((k : ℝ) ^ 2)
      max (min rhoHat (gFactor * rho)) (rho / gFactor) := by rfl

/-- Every safeguarded AC-ADMM penalty iterate at step `k ≥ 1` lies in
`[ρ / (1 + C_g / k²), (1 + C_g / k²) ρ]` when `C_g ≥ 0` and `ρ ≥ 0`. -/
theorem acPenaltyUpdate_mem_Icc {Cg rho : ℝ} (hCg : 0 ≤ Cg) (hrho : 0 ≤ rho) {k : ℕ}
    (hk : 1 ≤ k) (rhoHat : ℝ) :
    acPenaltyUpdate Cg k rho rhoHat ∈
      Set.Icc (rho / (1 + Cg / ((k : ℝ) ^ 2))) ((1 + Cg / ((k : ℝ) ^ 2)) * rho) := by
  simp only [acPenaltyUpdate]
  have hk_sq : (0 : ℝ) < (k : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)) 2
  set gFactor : ℝ := 1 + Cg / ((k : ℝ) ^ 2)
  have hg1 : 1 ≤ gFactor := by
    have hdiv : 0 ≤ Cg / ((k : ℝ) ^ 2) := div_nonneg hCg hk_sq.le
    linarith
  have hg_pos : 0 < gFactor := by linarith
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) ?_⟩
  rw [div_le_iff₀ hg_pos]
  have hg_sq : 1 ≤ gFactor * gFactor := by nlinarith
  calc rho = 1 * rho := (one_mul rho).symm
    _ ≤ (gFactor * gFactor) * rho := mul_le_mul_of_nonneg_right hg_sq hrho
    _ = gFactor * rho * gFactor := by ring

/-- Safeguarded AC-ADMM penalty updates at step `k ≥ 1` preserve strict positivity of `ρ > 0`
when `C_g ≥ 0`. -/
theorem acPenaltyUpdate_pos {Cg rho : ℝ} (hCg : 0 ≤ Cg) (hrho : 0 < rho) {k : ℕ}
    (hk : 1 ≤ k) (rhoHat : ℝ) :
    0 < acPenaltyUpdate Cg k rho rhoHat := by
  have hmem := (acPenaltyUpdate_mem_Icc hCg hrho.le hk rhoHat).1
  have hk_sq : (0 : ℝ) < (k : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)) 2
  have hg_pos : 0 < 1 + Cg / ((k : ℝ) ^ 2) := by
    have : 0 ≤ Cg / ((k : ℝ) ^ 2) := div_nonneg hCg hk_sq.le
    linarith
  exact lt_of_lt_of_le (div_pos hrho hg_pos) hmem

end StoppingAndPenalty

/-! ### Section 3: Low-Rank UQ Weights, Affine Scaling, and Restriction Intervals -/

section UQWeights

variable {N n r : ℕ}

/-- Rank-`r` symmetric matrix approximation `V D Vᵀ ∈ ℝ^{n × n}` constructed from `V ∈ ℝ^{n × r}`
and diagonal eigenvalue vector `d : Fin r → ℝ`. -/
def lowRankApprox (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  V * Matrix.diagonal d * V.transpose

theorem lowRankApprox_def (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) :
    lowRankApprox V d = V * Matrix.diagonal d * V.transpose := by rfl

/-- Diagonal vector `diag(V D Vᵀ) ∈ ℝⁿ` extracted from a rank-`r` symmetric approximation. -/
def lowRankDiag (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) : Fin n → ℝ :=
  Matrix.diag (lowRankApprox V d)

theorem lowRankDiag_def (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) :
    lowRankDiag V d = Matrix.diag (lowRankApprox V d) := by rfl

/-- Explicit sum-of-squares formula `(lowRankDiag V d)_i = ∑_{l=1}^r d_l (V_{i,l})²`. -/
@[simp, grind =]
theorem lowRankDiag_apply (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) (i : Fin n) :
    lowRankDiag V d i = ∑ l : Fin r, d l * (V i l) ^ 2 := by
  simp only [lowRankDiag, lowRankApprox, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Nonnegativity of `lowRankDiag V d` whenever the retained eigenvalues `d` are nonnegative. -/
theorem lowRankDiag_nonneg (V : Matrix (Fin n) (Fin r) ℝ) {d : Fin r → ℝ}
    (hd : ∀ l, 0 ≤ d l) (i : Fin n) :
    0 ≤ lowRankDiag V d i := by
  rw [lowRankDiag_apply]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hd l) (sq_nonneg _)

/-- Coordinatewise affine restriction scaling `σ_{[a,b]}(x)` on a nonempty finite coordinate space
(`n > 0`): maps non-constant vectors onto `[a, b]` via `p x + q` with nonzero denominator
`max(x) - min(x) > 0`, and explicitly maps constant vectors to the constant vector `a`. -/
def affineScale [NeZero n] (a b : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  let hne : (Finset.univ.image x).Nonempty := Finset.univ_nonempty.image x
  let xmax : ℝ := (Finset.univ.image x).max' hne
  let xmin : ℝ := (Finset.univ.image x).min' hne
  if xmax = xmin then fun _ ↦ a
  else
    let p : ℝ := (b - a) / (xmax - xmin)
    let q : ℝ := a - p * xmin
    fun i ↦ p * x i + q

theorem affineScale_def [NeZero n] (a b : ℝ) (x : Fin n → ℝ) :
    affineScale a b x =
      let hne : (Finset.univ.image x).Nonempty := Finset.univ_nonempty.image x
      let xmax : ℝ := (Finset.univ.image x).max' hne
      let xmin : ℝ := (Finset.univ.image x).min' hne
      if xmax = xmin then fun _ ↦ a
      else
        let p : ℝ := (b - a) / (xmax - xmin)
        let q : ℝ := a - p * xmin
        fun i ↦ p * x i + q := by rfl

/-- When `x` is non-constant (`∃ i₁ i₂, x i₁ ≠ x i₂`), `max(x) > min(x)` holds strictly and
`affineScale a b x` agrees with the exact affine formula `p x + q` without division by zero. -/
theorem affineScale_eq_linear_of_exists_ne [NeZero n] (a b : ℝ) {x : Fin n → ℝ}
    (hnc : ∃ i₁ i₂ : Fin n, x i₁ ≠ x i₂) :
    let hne : (Finset.univ.image x).Nonempty := Finset.univ_nonempty.image x
    let xmax : ℝ := (Finset.univ.image x).max' hne
    let xmin : ℝ := (Finset.univ.image x).min' hne
    0 < xmax - xmin ∧
      ∀ i : Fin n, affineScale a b x i =
        ((b - a) / (xmax - xmin)) * x i + (a - ((b - a) / (xmax - xmin)) * xmin) := by
  obtain ⟨i₁, i₂, hne_ij⟩ := hnc
  set hne : (Finset.univ.image x).Nonempty := Finset.univ_nonempty.image x
  set xmax : ℝ := (Finset.univ.image x).max' hne
  set xmin : ℝ := (Finset.univ.image x).min' hne
  have h1min : xmin ≤ x i₁ := Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i₁))
  have h1max : x i₁ ≤ xmax := Finset.le_max' _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i₁))
  have h2min : xmin ≤ x i₂ := Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i₂))
  have h2max : x i₂ ≤ xmax := Finset.le_max' _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i₂))
  have hne_mm : xmax ≠ xmin := fun heq ↦ hne_ij (by linarith)
  have hpos : 0 < xmax - xmin := sub_pos.mpr (lt_of_le_of_ne (h1min.trans h1max) (Ne.symm hne_mm))
  refine ⟨hpos, fun i ↦ ?_⟩
  simp only [affineScale, show (Finset.univ.image x).max' hne = xmax from rfl,
    show (Finset.univ.image x).min' hne = xmin from rfl, hne_mm, ↓reduceIte]

/-- Every coordinate of `affineScale a b x` lies in `[a, b]` whenever `a ≤ b`. -/
theorem affineScale_mem_Icc [NeZero n] {a b : ℝ} (hab : a ≤ b) (x : Fin n → ℝ) (i : Fin n) :
    affineScale a b x i ∈ Set.Icc a b := by
  simp only [affineScale]
  set hne : (Finset.univ.image x).Nonempty := Finset.univ_nonempty.image x
  set xmax : ℝ := (Finset.univ.image x).max' hne
  set xmin : ℝ := (Finset.univ.image x).min' hne
  by_cases heq : xmax = xmin
  · simp [heq, hab]
  · simp only [heq, ↓reduceIte]
    have hmem : x i ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hmin : xmin ≤ x i := Finset.min'_le _ _ hmem
    have hmax : x i ≤ xmax := Finset.le_max' _ _ hmem
    have hpos : 0 < xmax - xmin := sub_pos.mpr (lt_of_le_of_ne (hmin.trans hmax) (Ne.symm heq))
    have hrew : (b - a) / (xmax - xmin) * x i + (a - (b - a) / (xmax - xmin) * xmin) =
        a + (b - a) * ((x i - xmin) / (xmax - xmin)) := by ring
    rw [hrew]
    have h0 : 0 ≤ (x i - xmin) / (xmax - xmin) := div_nonneg (sub_nonneg.mpr hmin) hpos.le
    have h1 : (x i - xmin) / (xmax - xmin) ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hmax xmin)
    exact ⟨by nlinarith, by nlinarith⟩

/-- When `x` is non-constant, `affineScale a b x` attains both endpoints `a` and `b`. -/
theorem affineScale_attains_bounds [NeZero n] (a b : ℝ) {x : Fin n → ℝ}
    (hnc : ∃ i₁ i₂ : Fin n, x i₁ ≠ x i₂) :
    (∃ iMin : Fin n, affineScale a b x iMin = a) ∧
      (∃ iMax : Fin n, affineScale a b x iMax = b) := by
  have hlin := affineScale_eq_linear_of_exists_ne a b hnc
  set hne : (Finset.univ.image x).Nonempty := Finset.univ_nonempty.image x
  set xmax : ℝ := (Finset.univ.image x).max' hne
  set xmin : ℝ := (Finset.univ.image x).min' hne
  obtain ⟨iMin, _, hiMin⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image x) hne)
  obtain ⟨iMax, _, hiMax⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image x) hne)
  have hdiff_ne : xmax - xmin ≠ 0 := hlin.1.ne'
  refine ⟨⟨iMin, ?_⟩, ⟨iMax, ?_⟩⟩
  · rw [hlin.2 iMin, hiMin]; ring
  · rw [hlin.2 iMax, hiMax]
    calc ((b - a) / (xmax - xmin)) * xmax + (a - ((b - a) / (xmax - xmin)) * xmin)
        = a + (b - a) * ((xmax - xmin) / (xmax - xmin)) := by ring
      _ = b := by rw [div_self hdiff_ne]; ring

/-- Scaled low-rank uncertainty-quantification weight diagonal
`W_j^(k) = σ_{[a,b]}(diag(V_j^(k) D_j^(k) (V_j^(k))ᵀ))`. -/
def uqWeightDiag [NeZero n] (a b : ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) : Fin n → ℝ :=
  affineScale a b (lowRankDiag V d)

theorem uqWeightDiag_def [NeZero n] (a b : ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) :
    uqWeightDiag a b V d = affineScale a b (lowRankDiag V d) := by rfl

/-- Every entry of `uqWeightDiag a b V d` lies in `[a, b]` whenever `a ≤ b`. -/
theorem uqWeightDiag_mem_Icc [NeZero n] {a b : ℝ} (hab : a ≤ b)
    (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) (i : Fin n) :
    uqWeightDiag a b V d i ∈ Set.Icc a b := by
  exact affineScale_mem_Icc hab (lowRankDiag V d) i

/-- Every entry of `uqWeightDiag a b V d` is strictly positive whenever `0 < a ≤ b`. -/
theorem uqWeightDiag_pos [NeZero n] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) (i : Fin n) :
    0 < uqWeightDiag a b V d i := by
  exact lt_of_lt_of_le ha (uqWeightDiag_mem_Icc hab V d i).1

/-- Shrinking factor `γ_k = (1 / (k + 1)²) (b₁ / a₁) + 1 - 1 / (k + 1)²` for Algorithm 1. -/
def shrinkingFactor (a₁ b₁ : ℝ) (k : ℕ) : ℝ :=
  (1 / ((k + 1 : ℝ) ^ 2)) * (b₁ / a₁) + 1 - 1 / ((k + 1 : ℝ) ^ 2)

theorem shrinkingFactor_def (a₁ b₁ : ℝ) (k : ℕ) :
    shrinkingFactor a₁ b₁ k =
      (1 / ((k + 1 : ℝ) ^ 2)) * (b₁ / a₁) + 1 - 1 / ((k + 1 : ℝ) ^ 2) := by rfl

/-- Lower endpoint `a_i` of the `i`-th restriction interval `[a_i, b_i]` (`i ≥ 1`), held constant
at `a₁`. -/
def intervalLower (a₁ : ℝ) (_i : ℕ) : ℝ := a₁

@[simp, grind =]
theorem intervalLower_apply (a₁ : ℝ) (i : ℕ) : intervalLower a₁ i = a₁ := by rfl

/-- Upper endpoint `b_i` of the `i`-th restriction interval `[a_i, b_i]` (`i ≥ 1`): `b_1 = b₁` and
`b_{k+1} = γ_k a₁` for `k ≥ 1`. -/
def intervalUpper (a₁ b₁ : ℝ) : ℕ → ℝ
  | 0 => b₁
  | 1 => b₁
  | k + 2 => shrinkingFactor a₁ b₁ (k + 1) * a₁

@[simp, grind =]
theorem intervalUpper_one (a₁ b₁ : ℝ) : intervalUpper a₁ b₁ 1 = b₁ := by rfl

/-- Restriction-interval update relation `b_{k+1} = shrinkingFactor a₁ b₁ k * a₁` for `k ≥ 1`. -/
theorem intervalUpper_succ_of_pos (a₁ b₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    intervalUpper a₁ b₁ (k + 1) = shrinkingFactor a₁ b₁ k * a₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + m + 1 = m + 2 by omega, show 1 + m = m + 1 by omega]
  rfl

/-- Scalar weight-growth sequence `c^(k)`: `c^(1) = b₁ / a₁ - 1` and
`c^(k) = b_{k-1} / a_{k-1} - 1` for `k > 1` (with `c^(0) = 0` at unused index `0`). -/
def weightGrowthCoeff (a₁ b₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => b₁ / a₁ - 1
  | k + 2 => intervalUpper a₁ b₁ (k + 1) / intervalLower a₁ (k + 1) - 1

@[simp, grind =]
theorem weightGrowthCoeff_one (a₁ b₁ : ℝ) :
    weightGrowthCoeff a₁ b₁ 1 = b₁ / a₁ - 1 := by rfl

/-- Evaluation of `weightGrowthCoeff` for `k > 1`: `c^(k) = b_{k-1} / a_{k-1} - 1`. -/
theorem weightGrowthCoeff_of_gt_one (a₁ b₁ : ℝ) {k : ℕ} (hk : 1 < k) :
    weightGrowthCoeff a₁ b₁ k =
      intervalUpper a₁ b₁ (k - 1) / intervalLower a₁ (k - 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m = m + 2 by omega]
  rfl

/-- Block-diagonal weight matrix `W = diag(W_1, …, W_N)` on `Fin N × Fin n`. -/
def blockWeightMatrix (w : Fin N → Fin n → ℝ) : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.diagonal fun p ↦ w p.1 p.2

theorem blockWeightMatrix_def (w : Fin N → Fin n → ℝ) :
    blockWeightMatrix w = Matrix.diagonal fun p ↦ w p.1 p.2 := by rfl

/-- Inverse block-diagonal weight matrix `W⁻¹ = diag(W_1⁻¹, …, W_N⁻¹)` on `Fin N × Fin n`. -/
def invBlockWeightMatrix (w : Fin N → Fin n → ℝ) : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.diagonal fun p ↦ (w p.1 p.2)⁻¹

theorem invBlockWeightMatrix_def (w : Fin N → Fin n → ℝ) :
    invBlockWeightMatrix w = Matrix.diagonal fun p ↦ (w p.1 p.2)⁻¹ := by rfl

/-- Predicate characterizing any sequence of AUQ-ADMM diagonal weight matrices `{W^(k)}_{k=0}^∞`
with initial restriction interval `[a₁, b₁]`: `W^(0) = W^(1)` and for every iteration `k ≥ 1`,
every diagonal entry of `W^(k)` lies in `[a_k, b_k]`. -/
structure IsAUQWeightSeq (a₁ b₁ : ℝ) (w : ℕ → Fin N → Fin n → ℝ) : Prop where
  /-- Initial weight convention `W^(0) = W^(1)`. -/
  zero_eq_one : w 0 = w 1
  /-- At iteration `k ≥ 1`, every diagonal entry `w_{j,d}^(k)` belongs to `[a_k, b_k]`. -/
  mem_interval : ∀ k ≥ 1, ∀ j d,
    w k j d ∈ Set.Icc (intervalLower a₁ k) (intervalUpper a₁ b₁ k)

/-- Concrete AUQ-ADMM weight sequence generated by Algorithm 2 from per-step low-rank factors
`(V k j, d k j)` via `uqWeightDiag` and the shrinking restriction intervals `[a_k, b_k]`. -/
def auqWeightSeq [NeZero n] (a₁ b₁ : ℝ)
    (V : ℕ → Fin N → Matrix (Fin n) (Fin r) ℝ) (d : ℕ → Fin N → Fin r → ℝ) :
    ℕ → Fin N → Fin n → ℝ
  | 0 => fun j ↦ uqWeightDiag (intervalLower a₁ 1) (intervalUpper a₁ b₁ 1) (V 1 j) (d 1 j)
  | k + 1 => fun j ↦
      uqWeightDiag (intervalLower a₁ (k + 1)) (intervalUpper a₁ b₁ (k + 1))
        (V (k + 1) j) (d (k + 1) j)

@[simp, grind =]
theorem auqWeightSeq_zero [NeZero n] (a₁ b₁ : ℝ)
    (V : ℕ → Fin N → Matrix (Fin n) (Fin r) ℝ) (d : ℕ → Fin N → Fin r → ℝ) (j : Fin N) :
    auqWeightSeq a₁ b₁ V d 0 j =
      uqWeightDiag (intervalLower a₁ 1) (intervalUpper a₁ b₁ 1) (V 1 j) (d 1 j) := by rfl

@[simp, grind =]
theorem auqWeightSeq_succ [NeZero n] (a₁ b₁ : ℝ)
    (V : ℕ → Fin N → Matrix (Fin n) (Fin r) ℝ) (d : ℕ → Fin N → Fin r → ℝ) (k : ℕ) (j : Fin N) :
    auqWeightSeq a₁ b₁ V d (k + 1) j =
      uqWeightDiag (intervalLower a₁ (k + 1)) (intervalUpper a₁ b₁ (k + 1))
        (V (k + 1) j) (d (k + 1) j) := by rfl

end UQWeights

end Papers.arxiv_2109_01089
