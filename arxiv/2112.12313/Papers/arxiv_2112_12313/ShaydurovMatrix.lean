module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Petrakova, Olga Krivorotko,
   "Mean field game for modeling of COVID-19 spread", arXiv:2112.12313 (v1),
   https://arxiv.org/abs/2112.12313, DOI: https://doi.org/10.1016/j.jmaa.2022.126271. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumericalAnalysis.FiniteDifference.CentralDifference
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Shaydurov Finite-Difference Matrices, M-Matrix Stability, and Grid Operators

Uniform space-time finite-difference grid, homogeneous Neumann ghost extension, piecewise-linear
spatial reconstruction, discrete $L^1$ and $L^\infty$ grid norms, Shaydurov advection-diffusion
matrices $\mathbb{A}$, $\mathbb{B}_k^i$, and $\mathfrak{A}^i$, M-matrix and Volkov-Varah inverse
$\ell_\infty$ bounds under the CFL conditions, and $O(\tau + h^2)$ Taylor consistency from
Section 4 of Petrakova and Krivorotko, *Mean field game for modeling of COVID-19 spread*
(`arXiv:2112.12313`).

## Main declarations

- **Grid, ghost extension, reconstruction, and norms**: `timeStep`, `timeNode`, `spaceStep`,
  `spaceInterface`, `cellCenter`, `neumannExtend`, `reconSpace`, `continuous_reconSpace`,
  `integral_reconSpace_eq_sum`, `integral_reconSpace_eq_gridL1Norm`, `gridInner`, `gridL1Norm`,
  `gridLinftyNorm`.
- **Shaydurov coefficients and stencil matrices**: `shaydurovGamma1`, `shaydurovGamma2`,
  `shaydurovGamma3`, `shaydurovGamma_shifted_sum`, `discDiffusion`, `shaydurovA`, `shaydurovB`,
  `shaydurovBlockMatrix`, `shaydurovSpaceTimeMatrix`.
- **M-matrix properties, mass conservation, Volkov-Varah bounds, and CFL sharpness**:
  `isZMatrix_shaydurovA`, `rowDomMargin_shaydurovA`, `isStrictlyRowDiagDominant_shaydurovA`,
  `isNonsingularMMatrix_shaydurovA`, `isMMatrix_shaydurovA`, `inv_shaydurovA_isEntrywiseNonneg`,
  `gridLinftyNorm_inv_shaydurovA_mulVec_le`, `linftyOpNorm_inv_shaydurovA`,
  `isEntrywiseNonneg_shaydurovB`, `sum_shaydurovB_mulVec`,
  `colSum_shaydurovB_of_zero_boundary`, `gridLinftyNorm_transpose_shaydurovB_mulVec_le`,
  `isNonsingularMMatrix_shaydurovBlockMatrix`, `isNonsingularMMatrix_shaydurovSpaceTimeMatrix`,
  `not_isMMatrix_shaydurovA_of_lt`, `not_isEntrywiseNonneg_shaydurovB_of_lt`.
- **Discrete $O(\tau + h^2)$ Taylor consistency**: `fpkLinearOp`, `shaydurovLinearScheme`,
  `shaydurovLinearScheme_eq_matrix_stencil`, `exists_shaydurovLinearScheme_sub_fpkLinearOp_le`,
  `exists_shaydurovFPKResidual_le`.

## Source correspondence

- `ArticleMFG_COVID.tex`, Section 4:
  grid & ghost cells (Eq. (30)), discrete norms (Eq. (50), Propositions 2–3),
  Shaydurov matrices & CFL M-matrix Remark 1 (Eqs. (34)–(43)),
  and Remark 3 consistency (Eqs. (8), (34)–(35), (49)).

## Formalization Notes

None.
-/

public section

open scoped Matrix ContDiff Topology

namespace Papers.arxiv_2112_12313

/-! ### 1. Uniform Space-Time Grid, Neumann Ghost Extension, and Grid Norms -/

section GridAndNorms

/-- Uniform time step $\tau = T / M$ for horizon $T \in \mathbb{R}$ and $M \in \mathbb{N}$. -/
noncomputable def timeStep (T : ℝ) (M : ℕ) : ℝ := T / (M : ℝ)
@[simp, grind =] theorem timeStep_def (T : ℝ) (M : ℕ) : timeStep T M = T / (M : ℝ) := by rfl
/-- Uniform time grid node $t_k = k \tau$ for $T \in \mathbb{R}$ and $M, k \in \mathbb{N}$. -/
noncomputable def timeNode (T : ℝ) (M k : ℕ) : ℝ := (k : ℝ) * timeStep T M
theorem timeNode_def (T : ℝ) (M k : ℕ) : timeNode T M k = (k : ℝ) * timeStep T M := by rfl
@[simp, grind =] theorem timeNode_zero (T : ℝ) (M : ℕ) : timeNode T M 0 = 0 := by
  simp [timeNode_def]
/-- Right endpoint identity $t_M = T$ when $M > 0$. -/
theorem timeNode_last (T : ℝ) {M : ℕ} [NeZero M] : timeNode T M M = T := by
  rw [timeNode_def, timeStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]
/-- Uniform spatial mesh width $h = 1 / N$ on $[0, 1]$. -/
noncomputable def spaceStep (N : ℕ) : ℝ := 1 / (N : ℝ)
theorem spaceStep_def (N : ℕ) : spaceStep N = 1 / (N : ℝ) := by rfl
/-- Strict positivity $h > 0$ of `spaceStep` when $N > 0$. -/
theorem spaceStep_pos (N : ℕ) [NeZero N] : 0 < spaceStep N :=
  one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
/-- Spatial cell-interface coordinate $x_j = j h$ for $N, j \in \mathbb{N}$. -/
noncomputable def spaceInterface (N j : ℕ) : ℝ := (j : ℝ) * spaceStep N
theorem spaceInterface_def (N j : ℕ) : spaceInterface N j = (j : ℝ) * spaceStep N := by rfl
@[simp, grind =] theorem spaceInterface_zero (N : ℕ) : spaceInterface N 0 = 0 := by
  simp [spaceInterface_def]
/-- Right boundary identity $x_N = 1$ when $N > 0$. -/
theorem spaceInterface_last (N : ℕ) [NeZero N] : spaceInterface N N = 1 := by
  rw [spaceInterface_def, spaceStep_def, mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))]
/-- Staggered cell-center coordinate $x_{j + 1/2} = (j + 1/2) h$ indexed by $j \in \mathbb{Z}$. -/
noncomputable def cellCenter (N : ℕ) (j : ℤ) : ℝ := ((j : ℝ) + 1 / 2) * spaceStep N
theorem cellCenter_def (N : ℕ) (j : ℤ) : cellCenter N j = ((j : ℝ) + 1 / 2) * spaceStep N := by rfl
/-- Shifting the integer cell index by $1$ advances `cellCenter` by $h$. -/
theorem cellCenter_add_one (N : ℕ) (j : ℤ) :
    cellCenter N (j + 1) = cellCenter N j + spaceStep N := by
  rw [cellCenter_def, cellCenter_def]; push_cast; ring
/-- Shifting the integer cell index by $-1$ retreats `cellCenter` by $h$. -/
theorem cellCenter_sub_one (N : ℕ) (j : ℤ) :
    cellCenter N (j - 1) = cellCenter N j - spaceStep N := by
  rw [cellCenter_def, cellCenter_def]; push_cast; ring
/-- Clamped left neighbor index $\max(j - 1, 0)$ in `Fin N`. -/
@[expose] def leftCellIdx {N : ℕ} (j : Fin N) : Fin N :=
  ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
theorem leftCellIdx_def {N : ℕ} (j : Fin N) :
    leftCellIdx j = ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ := by rfl
@[simp, grind =] theorem val_leftCellIdx {N : ℕ} (j : Fin N) : (leftCellIdx j).1 = j.1 - 1 := by rfl
/-- Clamped right neighbor index $\min(j + 1, N - 1)$ in `Fin N`. -/
@[expose] def rightCellIdx {N : ℕ} [NeZero N] (j : Fin N) : Fin N :=
  ⟨min (j.1 + 1) (N - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N) Nat.one_pos)⟩
theorem rightCellIdx_def {N : ℕ} [NeZero N] (j : Fin N) :
    rightCellIdx j = ⟨min (j.1 + 1) (N - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N) Nat.one_pos)⟩ := by rfl
@[simp, grind =] theorem val_rightCellIdx {N : ℕ} [NeZero N] (j : Fin N) :
    (rightCellIdx j).1 = min (j.1 + 1) (N - 1) := by rfl
/-- Homogeneous Neumann ghost extension of $u : \mathrm{Fin}\,N \to \mathbb{R}$ to $\mathbb{Z}$. -/
def neumannExtend {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : ℤ) : ℝ :=
  u ⟨min (max j 0).toNat (N - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N) Nat.one_pos)⟩
theorem neumannExtend_def {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : ℤ) :
    neumannExtend u j = u ⟨min (max j 0).toNat (N - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N) Nat.one_pos)⟩ := by rfl
@[simp, grind =] theorem neumannExtend_coe {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    neumannExtend u (j : ℤ) = u j := by rw [neumannExtend_def]; congr 1; ext; dsimp; omega
/-- Left homogeneous Neumann ghost condition $u_{-1/2} = u_{1/2}$. -/
@[simp, grind =] theorem neumannExtend_neg_one {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    neumannExtend u (-1) = u ⟨0, NeZero.pos N⟩ := by
  rw [neumannExtend_def]; apply congrArg u; ext; simp
/-- Right homogeneous Neumann ghost condition $u_{N + 1/2} = u_{N - 1/2}$. -/
@[simp, grind =] theorem neumannExtend_natCast_self {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    neumannExtend u (N : ℤ) = u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
  have _ := NeZero.pos N; rw [neumannExtend_def]; apply congrArg u; ext; dsimp; omega
/-- Left-neighbor compatibility between `neumannExtend` and `leftCellIdx`. -/
theorem neumannExtend_sub_one_eq {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    neumannExtend u ((j : ℤ) - 1) = u (leftCellIdx j) := by
  rw [neumannExtend_def]; apply congrArg u; ext; simp only [val_leftCellIdx]; omega
/-- Right-neighbor compatibility between `neumannExtend` and `rightCellIdx`. -/
theorem neumannExtend_add_one_eq {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    neumannExtend u ((j : ℤ) + 1) = u (rightCellIdx j) := by
  rw [neumannExtend_def]; apply congrArg u; ext; simp only [val_rightCellIdx]; omega
/-- Piecewise-linear spatial reconstruction of $u : \mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def reconSpace {N : ℕ} [NeZero N] (u : Fin N → ℝ) (x : ℝ) : ℝ :=
  let s : ℝ := x * (N : ℝ) - 1 / 2
  let k : ℤ := ⌊s⌋
  let θ : ℝ := s - (k : ℝ)
  (1 - θ) * neumannExtend u k + θ * neumannExtend u (k + 1)
theorem reconSpace_def {N : ℕ} [NeZero N] (u : Fin N → ℝ) (x : ℝ) :
    reconSpace u x =
      (1 - (x * (N : ℝ) - 1 / 2 - (⌊x * (N : ℝ) - 1 / 2⌋ : ℝ))) *
          neumannExtend u ⌊x * (N : ℝ) - 1 / 2⌋ +
        (x * (N : ℝ) - 1 / 2 - (⌊x * (N : ℝ) - 1 / 2⌋ : ℝ)) *
          neumannExtend u (⌊x * (N : ℝ) - 1 / 2⌋ + 1) := by rfl
/-- Pointwise evaluation of `EpidemicMFG.reconSpace` at $x_{j + 1/2}$ recovers $u_j$. -/
@[simp, grind =] theorem reconSpace_cellCenter {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    reconSpace u (cellCenter N (j : ℤ)) = u j := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hs : cellCenter N (j : ℤ) * (N : ℝ) - 1 / 2 = ((j : ℤ) : ℝ) := by
    rw [cellCenter_def, spaceStep_def]; field_simp [hN]; ring
  rw [reconSpace_def, hs, Int.floor_intCast, sub_self, sub_zero, one_mul, zero_mul, add_zero,
    neumannExtend_coe]
/-- On $(-\infty, x_{1/2}]$, `EpidemicMFG.reconSpace` is constant and equal to $u_0$. -/
theorem reconSpace_of_le_first_cellCenter {N : ℕ} [NeZero N] (u : Fin N → ℝ) {x : ℝ}
    (hx : x ≤ cellCenter N 0) : reconSpace u x = u ⟨0, NeZero.pos N⟩ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hs_le : x * (N : ℝ) - 1 / 2 ≤ 0 := by
    have hc0 : cellCenter N 0 * (N : ℝ) = 1 / 2 := by
      rw [cellCenter_def, spaceStep_def]; field_simp [hNpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hx hNpos.le]
  rcases eq_or_lt_of_le hs_le with hs0 | hslt
  · rw [reconSpace_def, hs0, Int.floor_zero]; simpa using neumannExtend_coe u ⟨0, NeZero.pos N⟩
  · have hfl : ⌊x * (N : ℝ) - 1 / 2⌋ < (0 : ℤ) := Int.floor_lt.mpr (by simpa using hslt)
    have hk0 : neumannExtend u ⌊x * (N : ℝ) - 1 / 2⌋ = u ⟨0, NeZero.pos N⟩ := by
      rw [neumannExtend_def]; apply congrArg u; ext; dsimp; omega
    have hk1 : neumannExtend u (⌊x * (N : ℝ) - 1 / 2⌋ + 1) = u ⟨0, NeZero.pos N⟩ := by
      rw [neumannExtend_def]; apply congrArg u; ext; dsimp; omega
    rw [reconSpace_def, hk0, hk1]; ring
/-- On $[x_{N - 1/2}, +\infty)$, `EpidemicMFG.reconSpace` is constant and equal to $u_{N - 1}$. -/
theorem reconSpace_of_last_cellCenter_le {N : ℕ} [NeZero N] (u : Fin N → ℝ) {x : ℝ}
    (hx : cellCenter N ((N : ℤ) - 1) ≤ x) :
    reconSpace u x = u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
  have hN : 0 < N := NeZero.pos N; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs_ge : (((N : ℤ) - 1 : ℤ) : ℝ) ≤ x * (N : ℝ) - 1 / 2 := by
    have hcN : cellCenter N ((N : ℤ) - 1) * (N : ℝ) = (N : ℝ) - 1 / 2 := by
      rw [cellCenter_def, spaceStep_def]; push_cast; field_simp [hNpos.ne']; ring
    push_cast; linarith [mul_le_mul_of_nonneg_right hx hNpos.le]
  have hfl : (N : ℤ) - 1 ≤ ⌊x * (N : ℝ) - 1 / 2⌋ := Int.le_floor.mpr hs_ge
  have hk0 : neumannExtend u ⌊x * (N : ℝ) - 1 / 2⌋ = u ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    rw [neumannExtend_def]; apply congrArg u; ext; dsimp; omega
  have hk1 : neumannExtend u (⌊x * (N : ℝ) - 1 / 2⌋ + 1) =
      u ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    rw [neumannExtend_def]; apply congrArg u; ext; dsimp; omega
  rw [reconSpace_def, hk0, hk1]; ring

/-- On $[x_{j - 1/2}, x_{j + 1/2}]$ ($1 \le j < N$), `EpidemicMFG.reconSpace` is linear. -/
theorem reconSpace_eq_linear_on_segment {N : ℕ} [NeZero N] (u : Fin N → ℝ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjN : j < N) {x : ℝ}
    (hxL : cellCenter N ((j : ℤ) - 1) ≤ x) (hxR : x ≤ cellCenter N (j : ℤ)) :
    reconSpace u x = u ⟨j - 1, by omega⟩ * ((cellCenter N (j : ℤ) - x) / spaceStep N) +
      u ⟨j, hjN⟩ * ((x - cellCenter N ((j : ℤ) - 1)) / spaceStep N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hstep : spaceStep N = ((N : ℝ))⁻¹ := one_div (N : ℝ)
  have hsL : (((j : ℤ) - 1 : ℤ) : ℝ) ≤ x * (N : ℝ) - 1 / 2 := by
    have hc : cellCenter N ((j : ℤ) - 1) * (N : ℝ) = (j : ℝ) - 1 / 2 := by
      rw [cellCenter_def, spaceStep_def]; push_cast; field_simp [hNpos.ne']; ring
    push_cast; linarith [mul_le_mul_of_nonneg_right hxL hNpos.le]
  have hsR : x * (N : ℝ) - 1 / 2 ≤ (j : ℝ) := by
    have hc : cellCenter N (j : ℤ) * (N : ℝ) = (j : ℝ) + 1 / 2 := by
      rw [cellCenter_def, spaceStep_def]; push_cast; field_simp [hNpos.ne']
    linarith [mul_le_mul_of_nonneg_right hxR hNpos.le]
  have hθR : (cellCenter N (j : ℤ) - x) / spaceStep N = (j : ℝ) - (x * (N : ℝ) - 1 / 2) := by
    rw [cellCenter_def, hstep, div_inv_eq_mul]; push_cast; field_simp [hNpos.ne']; ring
  have hθL : (x - cellCenter N ((j : ℤ) - 1)) / spaceStep N =
      (x * (N : ℝ) - 1 / 2) - ((j : ℝ) - 1) := by
    rw [cellCenter_def, hstep, div_inv_eq_mul]; push_cast; field_simp [hNpos.ne']; ring
  rw [hθR, hθL]
  rcases eq_or_lt_of_le hsR with hs_eq | hs_lt
  · have hc : cellCenter N (j : ℤ) * (N : ℝ) - 1 / 2 = (j : ℝ) := by
      rw [cellCenter_def, spaceStep_def]; push_cast; field_simp [hNpos.ne']; ring
    have hxe : x = cellCenter N (j : ℤ) := mul_right_cancel₀ hNpos.ne' (by linarith)
    subst hxe
    rw [show cellCenter N (j : ℤ) = cellCenter N ((⟨j, hjN⟩ : Fin N) : ℤ) from rfl,
      reconSpace_cellCenter u ⟨j, hjN⟩]
    change u ⟨j, hjN⟩ = u ⟨j - 1, _⟩ * ((j : ℝ) - (cellCenter N (j : ℤ) * (N : ℝ) - 1 / 2)) +
      u ⟨j, hjN⟩ * ((cellCenter N (j : ℤ) * (N : ℝ) - 1 / 2) - ((j : ℝ) - 1))
    rw [hs_eq]; ring
  · have hfl : ⌊x * (N : ℝ) - 1 / 2⌋ = (j : ℤ) - 1 :=
      Int.floor_eq_iff.mpr ⟨hsL, by push_cast; linarith⟩
    have huL : neumannExtend u ((j : ℤ) - 1) = u ⟨j - 1, by omega⟩ := by
      simpa [leftCellIdx_def] using neumannExtend_sub_one_eq u ⟨j, hjN⟩
    have huR : neumannExtend u (((j : ℤ) - 1) + 1) = u ⟨j, hjN⟩ := by
      rw [show ((j : ℤ) - 1) + 1 = ((⟨j, hjN⟩ : Fin N) : ℤ) by simp, neumannExtend_coe]
    rw [reconSpace_def, hfl, huL, huR]; push_cast; ring

/-- Global continuity of `EpidemicMFG.reconSpace`. -/
theorem continuous_reconSpace {N : ℕ} [NeZero N] (u : Fin N → ℝ) : Continuous (reconSpace u) := by
  let g : ℝ → ℝ := fun s ↦
    (1 - (s - (⌊s⌋ : ℝ))) * neumannExtend u ⌊s⌋ + (s - (⌊s⌋ : ℝ)) * neumannExtend u (⌊s⌋ + 1)
  refine (continuous_iff_continuousAt.mpr fun s₀ ↦ ?_ : Continuous g).comp
    (by fun_prop : Continuous fun x : ℝ ↦ x * (N : ℝ) - 1 / 2)
  by_cases hint : ∃ m : ℤ, s₀ = (m : ℝ)
  · obtain ⟨m, rfl⟩ := hint
    have hL : ContinuousWithinAt g (Set.Iio (m : ℝ)) (m : ℝ) := by
      let gL : ℝ → ℝ := fun s ↦ (1 - (s - ((m - 1 : ℤ) : ℝ))) * neumannExtend u (m - 1) +
        (s - ((m - 1 : ℤ) : ℝ)) * neumannExtend u m
      refine (by fun_prop : ContinuousAt gL (m : ℝ)).continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp only [gL, g, Int.floor_intCast, sub_self, sub_zero, one_mul, zero_mul, add_zero]
            push_cast; ring)
      filter_upwards [Ioo_mem_nhdsLT (by push_cast; linarith : ((m - 1 : ℤ) : ℝ) < (m : ℝ))]
        with s hs
      simp only [g, gL, Int.floor_eq_iff.mpr ⟨hs.1.le, by push_cast; linarith [hs.2]⟩,
        sub_add_cancel]
    have hR : ContinuousWithinAt g (Set.Ioi (m : ℝ)) (m : ℝ) := by
      let gR : ℝ → ℝ := fun s ↦
        (1 - (s - (m : ℝ))) * neumannExtend u m + (s - (m : ℝ)) * neumannExtend u (m + 1)
      refine (by fun_prop : ContinuousAt gR (m : ℝ)).continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp only [gR, g, Int.floor_intCast])
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (m : ℝ) < (m : ℝ) + 1)] with s hs
      simp only [g, gR, Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩]
    exact continuousAt_iff_continuous_left'_right'.mpr ⟨hL, hR⟩
  · push Not at hint
    have hgt : (⌊s₀⌋ : ℝ) < s₀ := lt_of_le_of_ne (Int.floor_le s₀) (hint ⌊s₀⌋).symm
    let gM : ℝ → ℝ := fun s ↦ (1 - (s - (⌊s₀⌋ : ℝ))) * neumannExtend u ⌊s₀⌋ +
      (s - (⌊s₀⌋ : ℝ)) * neumannExtend u (⌊s₀⌋ + 1)
    refine (by fun_prop : ContinuousAt gM s₀).congr (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds hgt (Int.lt_floor_add_one s₀)) fun s hs ↦ ?_)
    simp only [g, gM, Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩]

/-- Nonnegativity preservation of `EpidemicMFG.reconSpace`. -/
theorem reconSpace_nonneg {N : ℕ} [NeZero N] {u : Fin N → ℝ} (hu : ∀ j, 0 ≤ u j) (x : ℝ) :
    0 ≤ reconSpace u x := by
  rw [reconSpace_def]; set s := x * (N : ℝ) - 1 / 2
  exact add_nonneg (mul_nonneg (by linarith [Int.lt_floor_add_one s]) (hu _))
    (mul_nonneg (sub_nonneg.mpr (Int.floor_le s)) (hu _))

private lemma integral_affine_seg (a₀ h uL uR : ℝ) (hh : h ≠ 0) :
    ∫ x in a₀..(a₀ + h), ((1 - (x - a₀) / h) * uL + ((x - a₀) / h) * uR) =
      (h / 2) * (uL + uR) := by
  let P : ℝ → ℝ := fun x ↦ uL * (x - a₀) + (uR - uL) * ((x - a₀) * (x - a₀)) / (2 * h)
  have hderiv : ∀ x ∈ Set.uIcc a₀ (a₀ + h),
      HasDerivAt P ((1 - (x - a₀) / h) * uL + ((x - a₀) / h) * uR) x := fun x _ ↦ by
    have hdx : HasDerivAt (fun s : ℝ ↦ s - a₀) 1 x := (hasDerivAt_id x).sub_const a₀
    refine ((hdx.const_mul uL).add
      (((hdx.mul hdx).const_mul (uR - uL)).div_const (2 * h))).congr_deriv ?_
    field_simp [hh]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦
      (1 - (x - a₀) / h) * uL + ((x - a₀) / h) * uR).intervalIntegrable _ _)]
  dsimp [P]; field_simp [hh]; ring

/-- Exact quadrature identity $\int_0^1 \mathrm{reconSpace}\,u(x)\,dx = h \sum_j u_j$. -/
theorem integral_reconSpace_eq_sum {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    ∫ x in (0 : ℝ)..1, reconSpace u x = spaceStep N * ∑ j : Fin N, u j := by
  have hN : 0 < N := NeZero.pos N; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint : ∀ a b : ℝ, IntervalIntegrable (reconSpace u) MeasureTheory.volume a b :=
    fun a b ↦ (continuous_reconSpace u).intervalIntegrable a b
  have hsplit : ∫ x in (0 : ℝ)..1, reconSpace u x =
      (∫ x in (0 : ℝ)..(cellCenter N 0), reconSpace u x) +
        (∑ k ∈ Finset.Ico 1 N,
          ∫ x in (cellCenter N ((k : ℤ) - 1))..(cellCenter N (k : ℤ)), reconSpace u x) +
        (∫ x in (cellCenter N ((N : ℤ) - 1))..1, reconSpace u x) := by
    by_cases hN1 : N = 1
    · subst hN1; simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.cast_one, sub_self]
      exact (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    · have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ cellCenter N (k : ℤ)) (n := N - 1) (fun k _ ↦ hint _ _)
      have hsum_ico : (∑ k ∈ Finset.Ico 1 N,
            ∫ x in (cellCenter N ((k : ℤ) - 1))..(cellCenter N (k : ℤ)), reconSpace u x) =
          ∫ x in (cellCenter N 0)..(cellCenter N ((N : ℤ) - 1)), reconSpace u x := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl fun k _ ↦ by
          rw [show (((1 + k : ℕ) : ℤ) - 1) = (k : ℤ) by omega,
            show ((1 + k : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) by omega], hadj]
        simp [show (((N - 1 : ℕ) : ℤ)) = (N : ℤ) - 1 by omega]
      rw [hsum_ico, intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hleft_int : ∫ x in (0 : ℝ)..(cellCenter N 0), reconSpace u x =
      (spaceStep N / 2) * u ⟨0, hN⟩ := by
    have hc0 : 0 ≤ cellCenter N 0 := by
      rw [cellCenter_def]; exact mul_nonneg (by norm_num) (spaceStep_pos N).le
    rw [intervalIntegral.integral_congr (g := fun _ ↦ u ⟨0, hN⟩)
      (by rw [Set.uIcc_of_le hc0]; exact fun x hx ↦ reconSpace_of_le_first_cellCenter u hx.2),
      intervalIntegral.integral_const, cellCenter_def]
    simp only [Int.cast_zero, zero_add, sub_zero, smul_eq_mul]; ring
  have hright_int : ∫ x in (cellCenter N ((N : ℤ) - 1))..1, reconSpace u x =
      (spaceStep N / 2) * u ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    have hcN : cellCenter N ((N : ℤ) - 1) ≤ 1 := by
      rw [cellCenter_def, spaceStep_def]; push_cast; rw [mul_one_div, div_le_one hNpos]; linarith
    rw [intervalIntegral.integral_congr (g := fun _ ↦ u ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
      (by rw [Set.uIcc_of_le hcN]; exact fun x hx ↦ reconSpace_of_last_cellCenter_le u hx.1),
      intervalIntegral.integral_const, cellCenter_def, spaceStep_def]
    push_cast; simp only [smul_eq_mul]; field_simp [hNpos.ne']; ring
  have hmid_int : ∀ k ∈ Finset.Ico 1 N,
      ∫ x in (cellCenter N ((k : ℤ) - 1))..(cellCenter N (k : ℤ)), reconSpace u x =
        (spaceStep N / 2) * (neumannExtend u ((k : ℤ) - 1) + neumannExtend u (k : ℤ)) := by
    intro k hk; obtain ⟨hk1, hkN⟩ := Finset.mem_Ico.mp hk; have hstep := spaceStep_pos N
    have hlen : cellCenter N (k : ℤ) = cellCenter N ((k : ℤ) - 1) + spaceStep N := by
      simpa using cellCenter_add_one N ((k : ℤ) - 1)
    have huL : u ⟨k - 1, by omega⟩ = neumannExtend u ((k : ℤ) - 1) := by
      simpa [leftCellIdx_def] using (neumannExtend_sub_one_eq u ⟨k, hkN⟩).symm
    have huR : u ⟨k, hkN⟩ = neumannExtend u (k : ℤ) := (neumannExtend_coe u ⟨k, hkN⟩).symm
    rw [intervalIntegral.integral_congr (g := fun x ↦
      (1 - (x - cellCenter N ((k : ℤ) - 1)) / spaceStep N) * neumannExtend u ((k : ℤ) - 1) +
        ((x - cellCenter N ((k : ℤ) - 1)) / spaceStep N) * neumannExtend u (k : ℤ))
      (by rw [Set.uIcc_of_le (by linarith)]; intro x hx
          rw [reconSpace_eq_linear_on_segment u hk1 hkN hx.1 hx.2, huL, huR, hlen]
          field_simp [hstep.ne']; ring), hlen]
    exact integral_affine_seg _ _ _ _ hstep.ne'
  rw [hsplit, hleft_int, hright_int, Finset.sum_congr rfl hmid_int]
  let f : ℕ → ℝ := fun k ↦ neumannExtend u (k : ℤ)
  have hf_sum : (∑ j : Fin N, u j) = ∑ k ∈ Finset.range N, f k := by
    rw [Finset.sum_congr rfl fun j _ ↦ (neumannExtend_coe u j).symm, Fin.sum_univ_eq_sum_range f]
  have hmid_f : (∑ k ∈ Finset.Ico 1 N,
        (spaceStep N / 2) * (neumannExtend u ((k : ℤ) - 1) + neumannExtend u (k : ℤ))) =
      (spaceStep N / 2) * ((∑ k ∈ Finset.range (N - 1), f k) + ∑ k ∈ Finset.Ico 1 N, f k) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 1; congr 1
    rw [Finset.sum_Ico_eq_sum_range]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [f, show (((1 + m : ℕ) : ℤ) - 1) = (m : ℤ) by omega]
  have hsplit_L : (∑ k ∈ Finset.range (N - 1), f k) = (∑ k ∈ Finset.range N, f k) - f (N - 1) := by
    have hs : (∑ k ∈ Finset.range N, f k) = (∑ k ∈ Finset.range (N - 1), f k) + f (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
    linarith
  have hsplit_R : (∑ k ∈ Finset.Ico 1 N, f k) = (∑ k ∈ Finset.range N, f k) - f 0 := by
    have hs := Finset.sum_range_add_sum_Ico f hN; rw [Finset.sum_range_one] at hs; linarith
  rw [hf_sum, hmid_f, (neumannExtend_coe u ⟨0, hN⟩).symm,
    (neumannExtend_coe u ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).symm, hsplit_L, hsplit_R]; ring
/-- Discrete spatial $L^2$ inner product $\langle a, b \rangle = h \sum_{j=0}^{N-1} a_j b_j$. -/
def gridInner (h : ℝ) {N : ℕ} (a b : Fin N → ℝ) : ℝ := h * ∑ j : Fin N, a j * b j
/-- Definitional unfolding of `EpidemicMFG.gridInner`. -/
theorem gridInner_def (h : ℝ) {N : ℕ} (a b : Fin N → ℝ) :
    gridInner h a b = h * ∑ j : Fin N, a j * b j := by rfl
@[simp, grind =] theorem gridInner_eq_mul_dotProduct (h : ℝ) {N : ℕ} (a b : Fin N → ℝ) :
    gridInner h a b = h * (a ⬝ᵥ b) := by rfl
/-- Symmetry of `EpidemicMFG.gridInner`. -/
theorem gridInner_comm (h : ℝ) {N : ℕ} (a b : Fin N → ℝ) :
    gridInner h a b = gridInner h b a := by
  rw [gridInner_eq_mul_dotProduct, gridInner_eq_mul_dotProduct, dotProduct_comm]
/-- Transpose-adjoint identity $\langle B a, b \rangle = \langle a, B^{\mathsf{T}} b \rangle$. -/
theorem gridInner_mulVec_left (h : ℝ) {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N → ℝ) :
    gridInner h (B *ᵥ a) b = gridInner h a (Bᵀ *ᵥ b) := by
  rw [gridInner_eq_mul_dotProduct, gridInner_eq_mul_dotProduct, ← Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec]
/-- Discrete $L^1(0, 1)$ grid norm $\|u\|_{1,h} = \sum_{j=0}^{N-1} |u_j| h$. -/
def gridL1Norm (h : ℝ) {N : ℕ} (u : Fin N → ℝ) : ℝ := ∑ j : Fin N, |u j| * h
/-- Definitional unfolding of `EpidemicMFG.gridL1Norm`. -/
theorem gridL1Norm_def (h : ℝ) {N : ℕ} (u : Fin N → ℝ) :
    gridL1Norm h u = ∑ j : Fin N, |u j| * h := by rfl
@[simp] theorem gridL1Norm_zero (h : ℝ) (N : ℕ) : gridL1Norm h (0 : Fin N → ℝ) = 0 := by
  simp [gridL1Norm_def]
/-- Nonnegativity of `EpidemicMFG.gridL1Norm` when $h \ge 0$. -/
theorem gridL1Norm_nonneg {h : ℝ} (hh : 0 ≤ h) {N : ℕ} (u : Fin N → ℝ) : 0 ≤ gridL1Norm h u :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg (u j)) hh
/-- Triangle inequality for `EpidemicMFG.gridL1Norm` when $h \ge 0$. -/
theorem gridL1Norm_add_le {h : ℝ} (hh : 0 ≤ h) {N : ℕ} (u v : Fin N → ℝ) :
    gridL1Norm h (u + v) ≤ gridL1Norm h u + gridL1Norm h v := by
  rw [gridL1Norm_def, gridL1Norm_def, gridL1Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc |u j + v j| * h ≤ (|u j| + |v j|) * h :=
      mul_le_mul_of_nonneg_right (abs_add_le (u j) (v j)) hh
    _ = |u j| * h + |v j| * h := add_mul _ _ _
/-- For entrywise nonnegative grid functions, $\|u\|_{1,h} = h \sum_{j=0}^{N-1} u_j$. -/
theorem gridL1Norm_of_nonneg (h : ℝ) {N : ℕ} {u : Fin N → ℝ} (hu : ∀ j, 0 ≤ u j) :
    gridL1Norm h u = h * ∑ j : Fin N, u j := by
  rw [gridL1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hu j), mul_comm]
/-- For $u \ge 0$, $\int_0^1 \mathrm{reconSpace}\,u(x)\,dx = \|u\|_{1,h}$ with $h = 1 / N$. -/
theorem integral_reconSpace_eq_gridL1Norm {N : ℕ} [NeZero N] {u : Fin N → ℝ}
    (hu : ∀ j, 0 ≤ u j) :
    ∫ x in (0 : ℝ)..1, reconSpace u x = gridL1Norm (spaceStep N) u := by
  rw [integral_reconSpace_eq_sum, gridL1Norm_of_nonneg _ hu]
/-- Discrete $L^\infty(0, 1)$ grid norm $\|v\|_{\infty,h} = \max_{0 \le j < N} |v_j|$. -/
def gridLinftyNorm {N : ℕ} (v : Fin N → ℝ) : ℝ := ‖v‖
@[simp, grind =] theorem gridLinftyNorm_def {N : ℕ} (v : Fin N → ℝ) : gridLinftyNorm v = ‖v‖ :=
  by rfl
/-- On a nonempty grid, `EpidemicMFG.gridLinftyNorm` equals $\max_{j \in \mathrm{Fin}\,N} |v_j|$. -/
theorem gridLinftyNorm_eq_sup' {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    gridLinftyNorm v = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |v j|) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  rw [gridLinftyNorm_def]; refine le_antisymm ((pi_norm_le_iff_of_nonneg ?_).mpr fun j ↦ ?_) ?_
  · exact (abs_nonneg (v ⟨0, NeZero.pos N⟩)).trans
      (Finset.le_sup' (f := fun i : Fin N ↦ |v i|) (Finset.mem_univ _))
  · rw [Real.norm_eq_abs]; exact Finset.le_sup' (f := fun i : Fin N ↦ |v i|) (Finset.mem_univ j)
  · rw [Finset.sup'_le_iff]; intro j _; simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
/-- Coordinatewise bound $|v_j| \le \|v\|_{\infty,h}$. -/
theorem abs_le_gridLinftyNorm {N : ℕ} (v : Fin N → ℝ) (j : Fin N) :
    |v j| ≤ gridLinftyNorm v := by
  simpa only [Real.norm_eq_abs, gridLinftyNorm_def] using norm_le_pi_norm v j
/-- Upper-bound characterization of `EpidemicMFG.gridLinftyNorm` for $C \ge 0$. -/
theorem gridLinftyNorm_le_iff {N : ℕ} (v : Fin N → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    gridLinftyNorm v ≤ C ↔ ∀ j : Fin N, |v j| ≤ C := by
  rw [gridLinftyNorm_def, pi_norm_le_iff_of_nonneg hC]; simp only [Real.norm_eq_abs]
/-- Pointwise maximum-norm bound $|\mathrm{reconSpace}\,v(x)| \le \|v\|_{\infty,h}$. -/
theorem abs_reconSpace_le_gridLinftyNorm {N : ℕ} [NeZero N] (v : Fin N → ℝ) (x : ℝ) :
    |reconSpace v x| ≤ gridLinftyNorm v := by
  rw [reconSpace_def]; set s := x * (N : ℝ) - 1 / 2
  have hθ0 : 0 ≤ s - (⌊s⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le s)
  have hθ1 : 0 ≤ 1 - (s - (⌊s⌋ : ℝ)) := by linarith [Int.lt_floor_add_one s]
  calc |(1 - (s - (⌊s⌋ : ℝ))) * neumannExtend v ⌊s⌋ +
          (s - (⌊s⌋ : ℝ)) * neumannExtend v (⌊s⌋ + 1)|
      ≤ (1 - (s - (⌊s⌋ : ℝ))) * |neumannExtend v ⌊s⌋| +
          (s - (⌊s⌋ : ℝ)) * |neumannExtend v (⌊s⌋ + 1)| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0])
    _ ≤ (1 - (s - (⌊s⌋ : ℝ))) * gridLinftyNorm v + (s - (⌊s⌋ : ℝ)) * gridLinftyNorm v :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_le_gridLinftyNorm v _) hθ1)
          (mul_le_mul_of_nonneg_left (abs_le_gridLinftyNorm v _) hθ0)
    _ = gridLinftyNorm v := by ring
end GridAndNorms

/-! ### 2. Shaydurov Transport Coefficients and Stencil Matrices -/

section StencilMatrices
/-- Left Shaydurov weight $\gamma_1(\tau, h, \alpha_L) = \frac{1}{8\tau}(1 + \frac{4\tau}{h}
\alpha_L)$. -/
noncomputable def shaydurovGamma1 (τ h αL : ℝ) : ℝ := (1 / (8 * τ)) * (1 + 4 * τ / h * αL)
/-- Definitional unfolding of `EpidemicMFG.shaydurovGamma1`. -/
theorem shaydurovGamma1_def (τ h αL : ℝ) :
    shaydurovGamma1 τ h αL = (1 / (8 * τ)) * (1 + 4 * τ / h * αL) := by rfl
/-- Central Shaydurov weight $\gamma_2(\tau, h, \alpha_L, \alpha_R)$. -/
noncomputable def shaydurovGamma2 (τ h αL αR : ℝ) : ℝ :=
  (1 / (8 * τ)) * (3 + 4 * τ / h * αL) + (1 / (8 * τ)) * (3 - 4 * τ / h * αR)
/-- Definitional unfolding of `EpidemicMFG.shaydurovGamma2`. -/
theorem shaydurovGamma2_def (τ h αL αR : ℝ) :
    shaydurovGamma2 τ h αL αR =
      (1 / (8 * τ)) * (3 + 4 * τ / h * αL) + (1 / (8 * τ)) * (3 - 4 * τ / h * αR) := by rfl
/-- Right Shaydurov weight $\gamma_3(\tau, h, \alpha_R) = \frac{1}{8\tau}(1 - \frac{4\tau}{h}
\alpha_R)$. -/
noncomputable def shaydurovGamma3 (τ h αR : ℝ) : ℝ := (1 / (8 * τ)) * (1 - 4 * τ / h * αR)
/-- Definitional unfolding of `EpidemicMFG.shaydurovGamma3`. -/
theorem shaydurovGamma3_def (τ h αR : ℝ) :
    shaydurovGamma3 τ h αR = (1 / (8 * τ)) * (1 - 4 * τ / h * αR) := by rfl
/-- Nonnegativity of `EpidemicMFG.shaydurovGamma1` under $\tau |\alpha_L| \le h / 4$. -/
theorem shaydurovGamma1_nonneg {τ h αL : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (hcfl : τ * |αL| ≤ h / 4) : 0 ≤ shaydurovGamma1 τ h αL := by
  rw [shaydurovGamma1_def]; refine mul_nonneg (by positivity) ?_
  have hdiv : -1 ≤ 4 * τ / h * αL := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]; nlinarith [neg_abs_le αL]
  linarith
/-- Strict positivity of `EpidemicMFG.shaydurovGamma2` under $\tau |\alpha_L|, \tau |\alpha_R| \le
h / 4$. -/
theorem shaydurovGamma2_pos {τ h αL αR : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (hcflL : τ * |αL| ≤ h / 4) (hcflR : τ * |αR| ≤ h / 4) :
    0 < shaydurovGamma2 τ h αL αR := by
  rw [shaydurovGamma2_def, ← mul_add]; refine mul_pos (by positivity) ?_
  have hL : -1 ≤ 4 * τ / h * αL := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]; nlinarith [neg_abs_le αL]
  have hR : 4 * τ / h * αR ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]; nlinarith [le_abs_self αR]
  linarith
/-- Nonnegativity of `EpidemicMFG.shaydurovGamma3` under $\tau |\alpha_R| \le h / 4$. -/
theorem shaydurovGamma3_nonneg {τ h αR : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (hcfl : τ * |αR| ≤ h / 4) : 0 ≤ shaydurovGamma3 τ h αR := by
  rw [shaydurovGamma3_def]; refine mul_nonneg (by positivity) ?_
  have hdiv : 4 * τ / h * αR ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]; nlinarith [le_abs_self αR]
  linarith
/-- Shifted conservation identity $\gamma_3(\alpha_L) + \gamma_2(\alpha_L, \alpha_R) +
\gamma_1(\alpha_R) = 1 / \tau$. -/
@[simp, grind =] theorem shaydurovGamma_shifted_sum (τ h αL αR : ℝ) :
    shaydurovGamma3 τ h αL + shaydurovGamma2 τ h αL αR + shaydurovGamma1 τ h αR = 1 / τ := by
  rw [shaydurovGamma3_def, shaydurovGamma2_def, shaydurovGamma1_def]; ring
/-- Same-cell sum identity $\gamma_1 + \gamma_2 + \gamma_3 = 1 / \tau + (\alpha_L - \alpha_R) / h$
for $\tau \ne 0$. -/
theorem shaydurovGamma_cell_sum {τ : ℝ} (hτ : τ ≠ 0) (h αL αR : ℝ) :
    shaydurovGamma1 τ h αL + shaydurovGamma2 τ h αL αR + shaydurovGamma3 τ h αR =
      1 / τ + (αL - αR) / h := by
  rw [shaydurovGamma1_def, shaydurovGamma2_def, shaydurovGamma3_def]
  have h8 : 8 * τ ≠ 0 := mul_ne_zero (by norm_num) hτ
  by_cases hh : h = 0
  · subst hh; simp; ring
  · field_simp [hτ, h8, hh]; ring

/-- Discrete diffusion stencil with homogeneous Neumann ghost reflections. -/
noncomputable def discDiffusion (h σ : ℝ) {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  -(σ ^ 2 / (2 * h ^ 2)) * (u (leftCellIdx j) - 2 * u j + u (rightCellIdx j))
/-- Definitional unfolding of `EpidemicMFG.discDiffusion`. -/
theorem discDiffusion_def (h σ : ℝ) {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    discDiffusion h σ u j =
      -(σ ^ 2 / (2 * h ^ 2)) * (u (leftCellIdx j) - 2 * u j + u (rightCellIdx j)) := by rfl

/-- Implicit Shaydurov mass-diffusion matrix $\mathbb{A} \in \mathbb{R}^{N \times N}$ with
homogeneous Neumann ghost reflections. -/
noncomputable def shaydurovA {N : ℕ} [NeZero N] (τ h σ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j l ↦
    (if l = leftCellIdx j then 1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2) else 0) +
      (if l = j then 3 / (4 * τ) + σ ^ 2 / h ^ 2 else 0) +
      (if l = rightCellIdx j then 1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2) else 0)
/-- Definitional unfolding of `EpidemicMFG.shaydurovA`. -/
theorem shaydurovA_def {N : ℕ} [NeZero N] (τ h σ : ℝ) :
    shaydurovA (N := N) τ h σ = Matrix.of fun j l ↦
      (if l = leftCellIdx j then 1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2) else 0) +
        (if l = j then 3 / (4 * τ) + σ ^ 2 / h ^ 2 else 0) +
        (if l = rightCellIdx j then 1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2) else 0) := by rfl
@[simp, grind =] theorem shaydurovA_apply {N : ℕ} [NeZero N] (τ h σ : ℝ) (j l : Fin N) :
    shaydurovA τ h σ j l =
      (if l = leftCellIdx j then 1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2) else 0) +
        (if l = j then 3 / (4 * τ) + σ ^ 2 / h ^ 2 else 0) +
        (if l = rightCellIdx j then 1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2) else 0) := by rfl
/-- Exact stencil action of `EpidemicMFG.shaydurovA` on $u : \mathrm{Fin}\,N \to \mathbb{R}$. -/
@[simp, grind =] theorem shaydurovA_mulVec {N : ℕ} [NeZero N] (τ h σ : ℝ) (u : Fin N → ℝ)
    (j : Fin N) :
    (shaydurovA τ h σ *ᵥ u) j =
      (1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2)) * u (leftCellIdx j) +
        (3 / (4 * τ) + σ ^ 2 / h ^ 2) * u j +
        (1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2)) * u (rightCellIdx j) := by
  simp [Matrix.mulVec, dotProduct, shaydurovA_apply, add_mul, Finset.sum_add_distrib]
/-- Decomposition of `EpidemicMFG.shaydurovA` into the `(1/8, 3/4, 1/8)` mass stencil plus
`EpidemicMFG.discDiffusion`. -/
theorem shaydurovA_mulVec_eq_mass_add_discDiffusion {N : ℕ} [NeZero N] (τ h σ : ℝ)
    (u : Fin N → ℝ) (j : Fin N) :
    (shaydurovA τ h σ *ᵥ u) j =
      (1 / (8 * τ)) * (u (leftCellIdx j) + 6 * u j + u (rightCellIdx j)) +
        discDiffusion h σ u j := by
  rw [shaydurovA_mulVec, discDiffusion_def]; ring
/-- Top-left boundary diagonal entry $\mathbb{A}_{0,0} = \frac{7}{8\tau} + \frac{\sigma^2}{2 h^2}$
when $N \ge 2$. -/
theorem shaydurovA_zero_zero {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (τ h σ : ℝ) :
    shaydurovA (N := N) τ h σ ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩ =
      7 / (8 * τ) + σ ^ 2 / (2 * h ^ 2) := by
  have hL : (⟨0, NeZero.pos N⟩ : Fin N) = leftCellIdx ⟨0, NeZero.pos N⟩ := by ext; simp
  have hR : (⟨0, NeZero.pos N⟩ : Fin N) ≠ rightCellIdx ⟨0, NeZero.pos N⟩ := by
    intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
  simp only [shaydurovA_apply, ← hL, hR, ↓reduceIte]; ring
/-- Bottom-right boundary diagonal entry
$\mathbb{A}_{N-1,N-1} = \frac{7}{8\tau} + \frac{\sigma^2}{2 h^2}$ when $N \ge 2$. -/
theorem shaydurovA_last_last {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (τ h σ : ℝ) :
    shaydurovA (N := N) τ h σ
      ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ =
      7 / (8 * τ) + σ ^ 2 / (2 * h ^ 2) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hL : last ≠ leftCellIdx last := by
    intro heq; have hv := congrArg Fin.val heq; simp [last] at hv; omega
  have hR : last = rightCellIdx last := by ext; simp [last]
  change shaydurovA τ h σ last last = _
  simp only [shaydurovA_apply, hL, ← hR, ↓reduceIte]; ring
/-- Symmetry of `EpidemicMFG.shaydurovA` ($\mathbb{A}^{\mathsf{T}} = \mathbb{A}$). -/
theorem isSymm_shaydurovA {N : ℕ} [NeZero N] (τ h σ : ℝ) :
    (shaydurovA (N := N) τ h σ).IsSymm := by
  ext j l; rw [Matrix.transpose_apply]
  by_cases hjl : j = l
  · subst hjl; rfl
  · have hlj : l ≠ j := Ne.symm hjl
    have hLR : (j = leftCellIdx l) ↔ (l = rightCellIdx j) := by
      simp only [Fin.ext_iff, val_leftCellIdx, val_rightCellIdx]
      have _ := j.2; have _ := l.2; have _ := Fin.val_ne_of_ne hjl; omega
    have hRL : (j = rightCellIdx l) ↔ (l = leftCellIdx j) := by
      simp only [Fin.ext_iff, val_leftCellIdx, val_rightCellIdx]
      have _ := j.2; have _ := l.2; have _ := Fin.val_ne_of_ne hjl; omega
    simp only [shaydurovA_apply, hjl, hlj, ↓reduceIte, hLR, hRL]; ring

/-- Explicit Shaydurov transport matrix $\mathbb{B}_k^i \in \mathbb{R}^{N \times N}$ associated to
interface drift values $\alpha : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$. -/
noncomputable def shaydurovB {N : ℕ} [NeZero N] (τ h : ℝ) (α : Fin (N + 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j l ↦
    (if l = leftCellIdx j then shaydurovGamma1 τ h (α j.castSucc) else 0) +
      (if l = j then shaydurovGamma2 τ h (α j.castSucc) (α j.succ) else 0) +
      (if l = rightCellIdx j then shaydurovGamma3 τ h (α j.succ) else 0)
/-- Definitional unfolding of `EpidemicMFG.shaydurovB`. -/
theorem shaydurovB_def {N : ℕ} [NeZero N] (τ h : ℝ) (α : Fin (N + 1) → ℝ) :
    shaydurovB τ h α = Matrix.of fun j l ↦
      (if l = leftCellIdx j then shaydurovGamma1 τ h (α j.castSucc) else 0) +
        (if l = j then shaydurovGamma2 τ h (α j.castSucc) (α j.succ) else 0) +
        (if l = rightCellIdx j then shaydurovGamma3 τ h (α j.succ) else 0) := by rfl
@[simp, grind =] theorem shaydurovB_apply {N : ℕ} [NeZero N] (τ h : ℝ) (α : Fin (N + 1) → ℝ)
    (j l : Fin N) :
    shaydurovB τ h α j l =
      (if l = leftCellIdx j then shaydurovGamma1 τ h (α j.castSucc) else 0) +
        (if l = j then shaydurovGamma2 τ h (α j.castSucc) (α j.succ) else 0) +
        (if l = rightCellIdx j then shaydurovGamma3 τ h (α j.succ) else 0) := by rfl
/-- Exact stencil action of `EpidemicMFG.shaydurovB` on $u : \mathrm{Fin}\,N \to \mathbb{R}$. -/
@[simp, grind =] theorem shaydurovB_mulVec {N : ℕ} [NeZero N] (τ h : ℝ) (α : Fin (N + 1) → ℝ)
    (u : Fin N → ℝ) (j : Fin N) :
    (shaydurovB τ h α *ᵥ u) j =
      shaydurovGamma1 τ h (α j.castSucc) * u (leftCellIdx j) +
        shaydurovGamma2 τ h (α j.castSucc) (α j.succ) * u j +
        shaydurovGamma3 τ h (α j.succ) * u (rightCellIdx j) := by
  simp [Matrix.mulVec, dotProduct, shaydurovB_apply, add_mul, Finset.sum_add_distrib]
/-- Conservative finite-volume flux decomposition of `EpidemicMFG.shaydurovB` when $\tau \ne 0$. -/
theorem shaydurovB_mulVec_eq_mass_sub_flux {N : ℕ} [NeZero N] {τ : ℝ} (hτ : τ ≠ 0) (h : ℝ)
    (α : Fin (N + 1) → ℝ) (u : Fin N → ℝ) (j : Fin N) :
    (shaydurovB τ h α *ᵥ u) j =
      (1 / (8 * τ)) * (u (leftCellIdx j) + 6 * u j + u (rightCellIdx j)) +
        (α j.castSucc * ((u (leftCellIdx j) + u j) / 2) -
          α j.succ * ((u j + u (rightCellIdx j)) / 2)) / h := by
  rw [shaydurovB_mulVec, shaydurovGamma1_def, shaydurovGamma2_def, shaydurovGamma3_def]
  have h8 : 8 * τ ≠ 0 := mul_ne_zero (by norm_num) hτ
  by_cases hh : h = 0
  · subst hh; simp; ring
  · field_simp [hτ, h8, hh]; ring

/-- Block lower-bidiagonal space-time matrix $\mathfrak{A}^i$ with diagonal blocks $A$ and
subdiagonal blocks $-B_k$. -/
def shaydurovBlockMatrix {M N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin M → Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then A p.2 q.2 else if p.1.1 = q.1.1 + 1 then -B p.1 p.2 q.2 else 0
/-- Definitional unfolding of `EpidemicMFG.shaydurovBlockMatrix`. -/
theorem shaydurovBlockMatrix_def {M N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin M → Matrix (Fin N) (Fin N) ℝ) :
    shaydurovBlockMatrix A B = Matrix.of fun p q ↦
      if p.1 = q.1 then A p.2 q.2 else if p.1.1 = q.1.1 + 1 then -B p.1 p.2 q.2 else 0 := by rfl
@[simp, grind =] theorem shaydurovBlockMatrix_apply {M N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin M → Matrix (Fin N) (Fin N) ℝ) (p q : Fin M × Fin N) :
    shaydurovBlockMatrix A B p q =
      if p.1 = q.1 then A p.2 q.2 else if p.1.1 = q.1.1 + 1 then -B p.1 p.2 q.2 else 0 := by rfl
/-- Space-time Shaydurov FPK matrix $\mathfrak{A}^i$. -/
noncomputable def shaydurovSpaceTimeMatrix {M N : ℕ} [NeZero N] (τ h σ : ℝ)
    (α : Fin M → Fin (N + 1) → ℝ) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  shaydurovBlockMatrix (shaydurovA τ h σ) (fun k ↦ shaydurovB τ h (α k))
/-- Definitional unfolding of `EpidemicMFG.shaydurovSpaceTimeMatrix`. -/
theorem shaydurovSpaceTimeMatrix_def {M N : ℕ} [NeZero N] (τ h σ : ℝ)
    (α : Fin M → Fin (N + 1) → ℝ) :
    shaydurovSpaceTimeMatrix τ h σ α =
      shaydurovBlockMatrix (shaydurovA τ h σ) (fun k ↦ shaydurovB τ h (α k)) := by rfl
/-- Action of `EpidemicMFG.shaydurovBlockMatrix` at the initial time block $k = 0$. -/
theorem shaydurovBlockMatrix_mulVec_zero {M N : ℕ} [NeZero M] (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin M → Matrix (Fin N) (Fin N) ℝ) (w : Fin M × Fin N → ℝ) (j : Fin N) :
    (shaydurovBlockMatrix A B *ᵥ w) (⟨0, NeZero.pos M⟩, j) =
      (A *ᵥ fun l ↦ w (⟨0, NeZero.pos M⟩, l)) j := by
  let k0 : Fin M := ⟨0, NeZero.pos M⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k0]
  · simp [shaydurovBlockMatrix_apply, Matrix.mulVec, dotProduct, k0]
  · intro k' _ hk'; refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [shaydurovBlockMatrix_apply]; split_ifs with h1 h2
    · exact (hk' h1.symm).elim
    · simp at h2
    · ring
  · intro hmem; exact (hmem (Finset.mem_univ k0)).elim
/-- Action of `EpidemicMFG.shaydurovBlockMatrix` at any successor time block $k + 1$. -/
theorem shaydurovBlockMatrix_mulVec_succ {M N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin M → Matrix (Fin N) (Fin N) ℝ) (w : Fin M × Fin N → ℝ)
    {p : ℕ} (hp : p + 1 < M) (j : Fin N) :
    (shaydurovBlockMatrix A B *ᵥ w) (⟨p + 1, hp⟩, j) =
      (A *ᵥ fun l ↦ w (⟨p + 1, hp⟩, l)) j -
        (B ⟨p + 1, hp⟩ *ᵥ fun l ↦ w (⟨p, Nat.lt_of_succ_lt hp⟩, l)) j := by
  let k1 : Fin M := ⟨p + 1, hp⟩; let k0 : Fin M := ⟨p, Nat.lt_of_succ_lt hp⟩
  have hk_ne : k1 ≠ k0 := by intro h; have hv := congrArg Fin.val h; simp [k1, k0] at hv
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k0⟩)]
  have hrest : (∑ x ∈ (Finset.univ.erase k1).erase k0,
        ∑ y : Fin N, shaydurovBlockMatrix A B (k1, j) (x, y) * w (x, y)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun l _ ↦ by
      have hx1 : x ≠ k1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hx0 : x ≠ k0 := (Finset.mem_erase.mp hx).1
      rw [shaydurovBlockMatrix_apply]; split_ifs with h1 h2
      · exact (hx1 h1.symm).elim
      · exfalso; apply hx0; ext; simp [k1, k0] at h2 ⊢; omega
      · ring
  have hA : (∑ y : Fin N, shaydurovBlockMatrix A B (k1, j) (k1, y) * w (k1, y)) =
      (A *ᵥ fun l ↦ w (k1, l)) j := by simp [shaydurovBlockMatrix_apply, Matrix.mulVec, dotProduct]
  have hB : (∑ y : Fin N, shaydurovBlockMatrix A B (k1, j) (k0, y) * w (k0, y)) =
      -(B k1 *ᵥ fun l ↦ w (k0, l)) j := by
    have hk1_sub : k1.1 = k0.1 + 1 := rfl
    simp [shaydurovBlockMatrix_apply, hk_ne, hk1_sub, Matrix.mulVec, dotProduct, neg_mul,
      Finset.sum_neg_distrib]
  rw [hrest, add_zero, hA, hB, sub_eq_add_neg]
end StencilMatrices

/-! ### 3. M-Matrix Stability, Conservation Laws, and Volkov-Varah Bounds -/

section MMatrixAndBounds
private lemma offDiagCoeff_nonpos {τ h σ : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) : 1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2) ≤ 0 := by
  have hle : 1 / (8 * τ) ≤ σ ^ 2 / (2 * h ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith
/-- Under $h^2 \le 4 \tau \sigma^2$, `EpidemicMFG.shaydurovA` is a Z-matrix. -/
theorem isZMatrix_shaydurovA {N : ℕ} [NeZero N] {τ h σ : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) : (shaydurovA (N := N) τ h σ).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro j l hjl; have hoff := offDiagCoeff_nonpos hτ hh hcfl
  simp only [shaydurovA_apply, Ne.symm hjl, ↓reduceIte]; split_ifs <;> linarith
/-- Every diagonal entry of `EpidemicMFG.shaydurovA` is strictly positive for $\tau, h > 0$. -/
theorem diag_shaydurovA_pos {N : ℕ} [NeZero N] {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h) (σ : ℝ)
    (j : Fin N) : 0 < shaydurovA τ h σ j j := by
  simp only [shaydurovA_apply, ↓reduceIte]
  have hτinv : 0 < 1 / τ := one_div_pos.mpr hτ
  have hσnonneg : 0 ≤ σ ^ 2 / (2 * h ^ 2) := div_nonneg (sq_nonneg σ) (by positivity)
  rw [show 1 / (8 * τ) = (1 / 8) * (1 / τ) by ring, show 3 / (4 * τ) = (3 / 4) * (1 / τ) by ring,
    show σ ^ 2 / h ^ 2 = 2 * (σ ^ 2 / (2 * h ^ 2)) by ring]
  split_ifs <;> linarith
/-- Constant-vector eigenrelation $\mathbb{A} \mathbf{1} = (1 / \tau) \mathbf{1}$. -/
@[simp] theorem shaydurovA_mulVec_ones {N : ℕ} [NeZero N] (τ h σ : ℝ) :
    shaydurovA (N := N) τ h σ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 / τ := by
  ext j; rw [shaydurovA_mulVec]; ring
/-- Every row sum of `EpidemicMFG.shaydurovA` equals $1 / \tau$. -/
theorem rowSum_shaydurovA {N : ℕ} [NeZero N] (τ h σ : ℝ) (j : Fin N) :
    (∑ l : Fin N, shaydurovA τ h σ j l) = 1 / τ := by
  simpa [Matrix.mulVec, dotProduct] using congrFun (shaydurovA_mulVec_ones (N := N) τ h σ) j
/-- Every column sum of `EpidemicMFG.shaydurovA` equals $1 / \tau$. -/
theorem colSum_shaydurovA {N : ℕ} [NeZero N] (τ h σ : ℝ) (l : Fin N) :
    (∑ j : Fin N, shaydurovA τ h σ j l) = 1 / τ := by
  simp_rw [(isSymm_shaydurovA τ h σ).apply l]; exact rowSum_shaydurovA τ h σ l
/-- Sum identity $\sum_{j=0}^{N-1} (\mathbb{A} u)_j = (1 / \tau) \sum_{j=0}^{N-1} u_j$. -/
theorem sum_shaydurovA_mulVec {N : ℕ} [NeZero N] (τ h σ : ℝ) (u : Fin N → ℝ) :
    (∑ j : Fin N, (shaydurovA τ h σ *ᵥ u) j) = (1 / τ) * ∑ j : Fin N, u j := by
  simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, colSum_shaydurovA, ← Finset.mul_sum]
/-- Discrete Neumann conservation of `EpidemicMFG.discDiffusion`. -/
@[simp] theorem sum_discDiffusion_eq_zero (h σ : ℝ) {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    (∑ j : Fin N, discDiffusion h σ u j) = 0 := by
  have heq : ∀ j, discDiffusion h σ u j =
      (shaydurovA 1 h σ *ᵥ u) j - (shaydurovA 1 h 0 *ᵥ u) j := fun j ↦ by
    rw [shaydurovA_mulVec_eq_mass_add_discDiffusion, shaydurovA_mulVec_eq_mass_add_discDiffusion,
      discDiffusion_def, discDiffusion_def]; ring
  simp_rw [heq, Finset.sum_sub_distrib, sum_shaydurovA_mulVec, sub_self]
/-- Under $h^2 \le 4 \tau \sigma^2$, every row diagonal-dominance margin of
`EpidemicMFG.shaydurovA` equals $1 / \tau$. -/
@[simp] theorem rowDomMargin_shaydurovA {N : ℕ} [NeZero N] {τ h σ : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) (j : Fin N) :
    (shaydurovA (N := N) τ h σ).rowDomMargin j = 1 / τ := by
  have hZ := isZMatrix_shaydurovA (N := N) hτ hh hcfl
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def,
    Real.norm_of_nonneg (diag_shaydurovA_pos hτ hh σ j).le]
  have hoff : (∑ l ∈ Finset.univ.erase j, ‖shaydurovA τ h σ j l‖) =
      -(∑ l ∈ Finset.univ.erase j, shaydurovA τ h σ j l) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (hZ.offDiag_nonpos (Finset.mem_erase.mp hl).1.symm)]
  rw [hoff, sub_neg_eq_add, Finset.add_sum_erase _ _ (Finset.mem_univ j), rowSum_shaydurovA]
/-- Strict row diagonal dominance of `EpidemicMFG.shaydurovA` under $h^2 \le 4 \tau \sigma^2$. -/
theorem isStrictlyRowDiagDominant_shaydurovA {N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) :
    (shaydurovA (N := N) τ h σ).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (one_div_pos.mpr hτ) fun j ↦
    (rowDomMargin_shaydurovA hτ hh hcfl j).ge
/-- `EpidemicMFG.shaydurovA` is a nonsingular M-matrix under $h^2 \le 4 \tau \sigma^2$. -/
theorem isNonsingularMMatrix_shaydurovA {N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) :
    (shaydurovA (N := N) τ h σ).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_shaydurovA hτ hh hcfl, Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
      (isStrictlyRowDiagDominant_shaydurovA hτ hh hcfl) (diag_shaydurovA_pos hτ hh σ)⟩
/-- `EpidemicMFG.shaydurovA` is an M-matrix under $h^2 \le 4 \tau \sigma^2$. -/
theorem isMMatrix_shaydurovA {N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) :
    (shaydurovA (N := N) τ h σ).IsMMatrix :=
  (isNonsingularMMatrix_shaydurovA hτ hh hcfl).isMMatrix
private lemma inv_isEntrywiseNonneg_of_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) : A⁻¹.IsEntrywiseNonneg := by
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := Matrix.isNonsingularMMatrix_iff.mp hA
  exact Matrix.inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hN hρ
/-- Entrywise nonnegativity of $(\mathbb{A})^{-1}$ under $h^2 \le 4 \tau \sigma^2$. -/
theorem inv_shaydurovA_isEntrywiseNonneg {N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) :
    (shaydurovA (N := N) τ h σ)⁻¹.IsEntrywiseNonneg :=
  inv_isEntrywiseNonneg_of_isNonsingularMMatrix (isNonsingularMMatrix_shaydurovA hτ hh hcfl)
/-- Constant-vector eigenrelation $(\mathbb{A})^{-1} \mathbf{1} = \tau \mathbf{1}$ under
$h^2 \le 4 \tau \sigma^2$. -/
theorem inv_shaydurovA_mulVec_ones {N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) :
    (shaydurovA (N := N) τ h σ)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ τ := by
  let A := shaydurovA (N := N) τ h σ
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (isNonsingularMMatrix_shaydurovA (N := N) hτ hh hcfl).det_ne_zero
  have hA1 : A *ᵥ (fun _ ↦ τ) = fun _ ↦ (1 : ℝ) := by
    rw [show (fun _ : Fin N ↦ τ) = τ • (fun _ : Fin N ↦ (1 : ℝ)) by ext; simp,
      Matrix.mulVec_smul, shaydurovA_mulVec_ones]; ext; simp [mul_inv_cancel₀ hτ.ne']
  calc A⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) = A⁻¹ *ᵥ (A *ᵥ fun _ ↦ τ) := by rw [hA1]
    _ = (A⁻¹ * A) *ᵥ fun _ ↦ τ := by rw [Matrix.mulVec_mulVec]
    _ = fun _ ↦ τ := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
/-- Varah-Volkov discrete $L^\infty$ inverse bound $\|\mathbb{A}^{-1} y\|_{\infty,h} \le \tau
\|y\|_{\infty,h}$ under $h^2 \le 4 \tau \sigma^2$. -/
theorem gridLinftyNorm_inv_shaydurovA_mulVec_le {N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) (y : Fin N → ℝ) :
    gridLinftyNorm ((shaydurovA (N := N) τ h σ)⁻¹ *ᵥ y) ≤ τ * gridLinftyNorm y := by
  rw [gridLinftyNorm_def, gridLinftyNorm_def]
  have hbound := Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin
    (A := shaydurovA (N := N) τ h σ) (one_div_pos.mpr hτ)
    (fun j ↦ (rowDomMargin_shaydurovA hτ hh hcfl j).ge) y
  rwa [one_div, inv_inv] at hbound
section OperatorNorm
open scoped Matrix.Norms.Operator
/-- Exact Volkov $\ell_\infty$ operator-norm identity $\|\mathbb{A}^{-1}\|_\infty = \tau$ under
$h^2 \le 4 \tau \sigma^2$. -/
theorem linftyOpNorm_inv_shaydurovA {N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl : h ^ 2 ≤ 4 * τ * σ ^ 2) :
    ‖(shaydurovA (N := N) τ h σ)⁻¹‖ = τ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.linfty_opNorm_def]
    have hsup : (Finset.univ.sup fun j : Fin N ↦ ∑ l : Fin N, ‖(shaydurovA τ h σ)⁻¹ j l‖₊) ≤
        Real.toNNReal τ := Finset.sup_le fun j _ ↦ NNReal.coe_le_coe.mp <| by
      have hnn := inv_shaydurovA_isEntrywiseNonneg (N := N) hτ hh hcfl
      have hsum : (∑ l : Fin N, (shaydurovA τ h σ)⁻¹ j l) = τ := by
        simpa [Matrix.mulVec, dotProduct] using
          congrFun (inv_shaydurovA_mulVec_ones (N := N) hτ hh hcfl) j
      rw [NNReal.coe_sum, Real.coe_toNNReal τ hτ.le]
      exact (Finset.sum_congr rfl fun l _ ↦ by
        rw [coe_nnNorm, Real.norm_of_nonneg (hnn.apply j l)]).trans_le hsum.le
    exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal τ hτ.le)
  · have _ : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
    have hones : ‖(fun _ : Fin N ↦ (1 : ℝ))‖ = 1 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
        (by simpa only [Real.norm_eq_abs, abs_one] using
          norm_le_pi_norm (fun _ : Fin N ↦ (1 : ℝ)) ⟨0, NeZero.pos N⟩)
    have htau : ‖(fun _ : Fin N ↦ τ)‖ = τ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg hτ.le).mpr fun _ ↦ by rw [Real.norm_of_nonneg hτ.le])
        (by simpa only [Real.norm_of_nonneg hτ.le] using
          norm_le_pi_norm (fun _ : Fin N ↦ τ) ⟨0, NeZero.pos N⟩)
    have hmul := Matrix.linfty_opNorm_mulVec ((shaydurovA (N := N) τ h σ)⁻¹) (fun _ ↦ (1 : ℝ))
    rwa [inv_shaydurovA_mulVec_ones hτ hh hcfl, hones, htau, mul_one] at hmul
end OperatorNorm
/-- Entrywise nonnegativity of `EpidemicMFG.shaydurovB` under $\tau |\alpha_r| \le h / 4$. -/
theorem isEntrywiseNonneg_shaydurovB {N : ℕ} [NeZero N] {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    {α : Fin (N + 1) → ℝ} (hcfl : ∀ r : Fin (N + 1), τ * |α r| ≤ h / 4) :
    (shaydurovB τ h α).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]; intro j l; rw [shaydurovB_apply]
  have h1 := shaydurovGamma1_nonneg hτ hh (hcfl j.castSucc)
  have h2 := (shaydurovGamma2_pos hτ hh (hcfl j.castSucc) (hcfl j.succ)).le
  have h3 := shaydurovGamma3_nonneg hτ hh (hcfl j.succ)
  have s1 : 0 ≤ if l = leftCellIdx j then shaydurovGamma1 τ h (α j.castSucc) else 0 := by
    split_ifs <;> linarith
  have s2 : 0 ≤ if l = j then shaydurovGamma2 τ h (α j.castSucc) (α j.succ) else 0 := by
    split_ifs <;> linarith
  have s3 : 0 ≤ if l = rightCellIdx j then shaydurovGamma3 τ h (α j.succ) else 0 := by
    split_ifs <;> linarith
  linarith
/-- Exact spatial sum identity for `EpidemicMFG.shaydurovB` when $\tau \ne 0$. -/
theorem sum_shaydurovB_mulVec {N : ℕ} [NeZero N] {τ : ℝ} (hτ : τ ≠ 0) (h : ℝ)
    (α : Fin (N + 1) → ℝ) (u : Fin N → ℝ) :
    (∑ j : Fin N, (shaydurovB τ h α *ᵥ u) j) =
      (1 / τ) * (∑ j : Fin N, u j) +
        (α 0 * u ⟨0, NeZero.pos N⟩ -
          α (Fin.last N) * u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) / h := by
  have hcongr : (∑ j : Fin N, (shaydurovB τ h α *ᵥ u) j) =
      (∑ j : Fin N, (shaydurovA τ 1 0 *ᵥ u) j) +
        ∑ j : Fin N, (α j.castSucc * ((u (leftCellIdx j) + u j) / 2) -
          α j.succ * ((u j + u (rightCellIdx j)) / 2)) / h := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [shaydurovB_mulVec_eq_mass_sub_flux hτ h α u j,
      shaydurovA_mulVec_eq_mass_add_discDiffusion, discDiffusion_def]; ring
  let αIdx : ℕ → Fin (N + 1) := fun k ↦ ⟨min k N, Nat.lt_succ_of_le (Nat.min_le_right k N)⟩
  let F : ℕ → ℝ := fun k ↦
    α (αIdx k) * ((neumannExtend u ((k : ℤ) - 1) + neumannExtend u (k : ℤ)) / 2)
  have hflux : (∑ j : Fin N, (α j.castSucc * ((u (leftCellIdx j) + u j) / 2) -
        α j.succ * ((u j + u (rightCellIdx j)) / 2)) / h) = (F 0 - F N) / h := by
    rw [← Finset.sum_div]; congr 1
    have hterm : ∀ j : Fin N,
        α j.castSucc * ((u (leftCellIdx j) + u j) / 2) -
          α j.succ * ((u j + u (rightCellIdx j)) / 2) = F j.1 - F (j.1 + 1) := fun j ↦ by
      have hα0 : αIdx j.1 = j.castSucc := by ext; simp [αIdx, j.2.le]
      have hα1 : αIdx (j.1 + 1) = j.succ := by ext; simp [αIdx, Nat.succ_le_of_lt j.2]
      rw [← neumannExtend_sub_one_eq u j, ← neumannExtend_add_one_eq u j, ← neumannExtend_coe u j]
      simp only [F, hα0, hα1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
      Fin.sum_univ_eq_sum_range (fun k ↦ F k - F (k + 1)), Finset.sum_range_sub']
  have hF0 : F 0 = α 0 * u ⟨0, NeZero.pos N⟩ := by
    have hu0 : neumannExtend u 0 = u ⟨0, NeZero.pos N⟩ := neumannExtend_coe u ⟨0, NeZero.pos N⟩
    simp only [F, show αIdx 0 = 0 by ext; simp [αIdx], Nat.cast_zero, zero_sub,
      neumannExtend_neg_one, hu0]; ring
  have hFN : F N = α (Fin.last N) * u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
    have huN1 : neumannExtend u ((N : ℤ) - 1) =
        u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
      rw [show ((N : ℤ) - 1) = ((⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ : Fin N) : ℤ) by
        have _ := NeZero.pos N; simp; omega, neumannExtend_coe]
    simp only [F, show αIdx N = Fin.last N by ext; simp [αIdx], huN1, neumannExtend_natCast_self]
    ring
  rw [hcongr, sum_shaydurovA_mulVec, hflux, hF0, hFN]
/-- Under zero boundary drift $\alpha_0 = \alpha_N = 0$, `EpidemicMFG.shaydurovB` conserves total
grid mass: $\sum_{j=0}^{N-1} (\mathbb{B} u)_j = (1 / \tau) \sum_{j=0}^{N-1} u_j$. -/
theorem sum_shaydurovB_mulVec_of_zero_boundary {N : ℕ} [NeZero N] {τ : ℝ} (hτ : τ ≠ 0) (h : ℝ)
    {α : Fin (N + 1) → ℝ} (hα0 : α 0 = 0) (hαN : α (Fin.last N) = 0) (u : Fin N → ℝ) :
    (∑ j : Fin N, (shaydurovB τ h α *ᵥ u) j) = (1 / τ) * ∑ j : Fin N, u j := by
  rw [sum_shaydurovB_mulVec hτ h α u, hα0, hαN]; ring
/-- Under zero boundary drift $\alpha_0 = \alpha_N = 0$, every column sum of
`EpidemicMFG.shaydurovB` equals $1 / \tau$. -/
theorem colSum_shaydurovB_of_zero_boundary {N : ℕ} [NeZero N] {τ : ℝ} (hτ : τ ≠ 0) (h : ℝ)
    {α : Fin (N + 1) → ℝ} (hα0 : α 0 = 0) (hαN : α (Fin.last N) = 0) (l : Fin N) :
    (∑ j : Fin N, shaydurovB τ h α j l) = 1 / τ := by
  have hcol := sum_shaydurovB_mulVec_of_zero_boundary hτ h hα0 hαN (Pi.single l (1 : ℝ))
  have hlhs : (∑ j : Fin N, (shaydurovB τ h α *ᵥ Pi.single l (1 : ℝ)) j) =
      ∑ j : Fin N, shaydurovB τ h α j l :=
    Finset.sum_congr rfl fun j _ ↦ congrFun (Matrix.mulVec_single_one (shaydurovB τ h α) l) j
  have hrhs : (∑ j : Fin N, (Pi.single l (1 : ℝ) : Fin N → ℝ) j) = 1 := by simp
  rwa [hlhs, hrhs, mul_one] at hcol
/-- Adjoint discrete $L^\infty$ transport bound $\|(\mathbb{B}_k^i)^{\mathsf{T}} v\|_{\infty,h}
\le (1 / \tau) \|v\|_{\infty,h}$ under $\tau |\alpha_r| \le h / 4$ and $\alpha_0 = \alpha_N = 0$. -/
theorem gridLinftyNorm_transpose_shaydurovB_mulVec_le {N : ℕ} [NeZero N] {τ h : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) {α : Fin (N + 1) → ℝ}
    (hcfl : ∀ r : Fin (N + 1), τ * |α r| ≤ h / 4)
    (hα0 : α 0 = 0) (hαN : α (Fin.last N) = 0) (v : Fin N → ℝ) :
    gridLinftyNorm ((shaydurovB τ h α)ᵀ *ᵥ v) ≤ (1 / τ) * gridLinftyNorm v := by
  have hBnn := (isEntrywiseNonneg_shaydurovB hτ hh hcfl).transpose
  have hC : 0 ≤ (1 / τ) * gridLinftyNorm v :=
    mul_nonneg (one_div_pos.mpr hτ).le (by rw [gridLinftyNorm_def]; exact norm_nonneg v)
  rw [gridLinftyNorm_le_iff _ hC]; intro l; rw [Matrix.mulVec, dotProduct]
  calc |∑ j : Fin N, (shaydurovB τ h α)ᵀ l j * v j|
      ≤ ∑ j : Fin N, |(shaydurovB τ h α)ᵀ l j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, (shaydurovB τ h α)ᵀ l j * |v j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hBnn.apply l j)]
    _ ≤ ∑ j : Fin N, (shaydurovB τ h α)ᵀ l j * gridLinftyNorm v :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (abs_le_gridLinftyNorm v j) (hBnn.apply l j)
    _ = (∑ j : Fin N, (shaydurovB τ h α)ᵀ l j) * gridLinftyNorm v := (Finset.sum_mul _ _ _).symm
    _ = (1 / τ) * gridLinftyNorm v := by
        rw [show (∑ j : Fin N, (shaydurovB τ h α)ᵀ l j) = 1 / τ from
          colSum_shaydurovB_of_zero_boundary hτ.ne' h hα0 hαN l]

private lemma isZMatrix_shaydurovBlockMatrix {M N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsZMatrix) {B : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ k, (B k).IsEntrywiseNonneg) : (shaydurovBlockMatrix A B).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro p q hpq; rw [shaydurovBlockMatrix_apply]
  split_ifs with hk hsub
  · exact hA.offDiag_nonpos fun h ↦ hpq (Prod.ext hk h)
  · exact neg_nonpos.mpr ((hB p.1).apply p.2 q.2)
  · exact le_rfl
private lemma isPMatrix_shaydurovBlockMatrix {M N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsPMatrix) (B : Fin M → Matrix (Fin N) (Fin N) ℝ) :
    (shaydurovBlockMatrix A B).IsPMatrix := by
  refine Matrix.isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hx
  let S : Finset (Fin M) := Finset.univ.filter fun k ↦ ∃ j : Fin N, x (k, j) ≠ 0
  have hS_ne : S.Nonempty := ⟨p₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₀.2, hp₀⟩⟩
  let k₀ : Fin M := S.min' hS_ne
  obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hslice_ne : (fun j : Fin N ↦ x (k₀, j)) ≠ 0 := Function.ne_iff.mpr ⟨j₁, hj₁⟩
  have hzero_lt : ∀ k' : Fin M, k' < k₀ → ∀ l : Fin N, x (k', l) = 0 := fun k' hk' l ↦ by
    by_contra hxl
    exact not_le_of_gt hk' (Finset.min'_le S k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hxl⟩))
  have hblock_eq : ∀ j : Fin N,
      (shaydurovBlockMatrix A B *ᵥ x) (k₀, j) = (A *ᵥ fun l ↦ x (k₀, l)) j := fun j ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k₀]
    · simp [shaydurovBlockMatrix_apply, Matrix.mulVec, dotProduct]
    · intro k' _ hk'; refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases h2 : k₀.1 = k'.1 + 1
      · rw [hzero_lt k' (Fin.lt_def.mpr (by omega)) l, mul_zero]
      · simp [shaydurovBlockMatrix_apply, Ne.symm hk', h2]
    · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim
  obtain ⟨j₀, hj₀⟩ := hA.exists_mul_mulVec_pos hslice_ne
  exact ⟨(k₀, j₀), by rwa [hblock_eq j₀]⟩
/-- If $A$ is a nonsingular M-matrix and every $B_k$ is entrywise nonnegative, then
`EpidemicMFG.shaydurovBlockMatrix` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_shaydurovBlockMatrix {M N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsNonsingularMMatrix) {B : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ k, (B k).IsEntrywiseNonneg) : (shaydurovBlockMatrix A B).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_shaydurovBlockMatrix hA.isZMatrix hB, isPMatrix_shaydurovBlockMatrix hA.isPMatrix B⟩
/-- Under $h^2 \le 4 \tau \sigma^2$ and $\tau |\alpha_{k,r}| \le h / 4$,
`EpidemicMFG.shaydurovSpaceTimeMatrix` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_shaydurovSpaceTimeMatrix {M N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl_diff : h ^ 2 ≤ 4 * τ * σ ^ 2)
    {α : Fin M → Fin (N + 1) → ℝ}
    (hcfl_adv : ∀ k : Fin M, ∀ r : Fin (N + 1), τ * |α k r| ≤ h / 4) :
    (shaydurovSpaceTimeMatrix τ h σ α).IsNonsingularMMatrix :=
  isNonsingularMMatrix_shaydurovBlockMatrix (isNonsingularMMatrix_shaydurovA hτ hh hcfl_diff)
    (fun k ↦ isEntrywiseNonneg_shaydurovB hτ hh (hcfl_adv k))
/-- Under $h^2 \le 4 \tau \sigma^2$ and $\tau |\alpha_{k,r}| \le h / 4$,
$(\mathfrak{A}^i)^{-1}$ is entrywise nonnegative. -/
theorem inv_shaydurovSpaceTimeMatrix_isEntrywiseNonneg {M N : ℕ} [NeZero N] {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hcfl_diff : h ^ 2 ≤ 4 * τ * σ ^ 2)
    {α : Fin M → Fin (N + 1) → ℝ}
    (hcfl_adv : ∀ k : Fin M, ∀ r : Fin (N + 1), τ * |α k r| ≤ h / 4) :
    (shaydurovSpaceTimeMatrix τ h σ α)⁻¹.IsEntrywiseNonneg :=
  inv_isEntrywiseNonneg_of_isNonsingularMMatrix
    (isNonsingularMMatrix_shaydurovSpaceTimeMatrix hτ hh hcfl_diff hcfl_adv)
/-- Sharpness of $h^2 \le 4 \tau \sigma^2$: for $N \ge 2$ and $4 \tau \sigma^2 < h^2$,
`EpidemicMFG.shaydurovA` fails `Matrix.IsMMatrix`. -/
theorem not_isMMatrix_shaydurovA_of_lt {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {τ h σ : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hviol : 4 * τ * σ ^ 2 < h ^ 2) :
    ¬(shaydurovA (N := N) τ h σ).IsMMatrix := by
  intro hM; let i0 : Fin N := ⟨0, NeZero.pos N⟩; let i1 : Fin N := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro heq; have hv := congrArg Fin.val heq; simp [i0, i1] at hv
  have hL : i1 ≠ leftCellIdx i0 := by
    intro heq; have hv := congrArg Fin.val heq; simp [i0, i1] at hv
  have hR : i1 = rightCellIdx i0 := by ext; simp [i0, i1]; omega
  have hle0 : shaydurovA τ h σ i0 i1 ≤ 0 := hM.isZMatrix.offDiag_nonpos hne
  simp only [shaydurovA_apply, hL, hne.symm, ← hR, ↓reduceIte] at hle0
  have hgt : σ ^ 2 / (2 * h ^ 2) < 1 / (8 * τ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith
/-- Sharpness of $\tau |\alpha_r| \le h / 4$: for $N \ge 2$ and $h / 4 < \tau \alpha_1$,
`EpidemicMFG.shaydurovB` fails `Matrix.IsEntrywiseNonneg`. -/
theorem not_isEntrywiseNonneg_shaydurovB_of_lt {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {τ h : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) {α : Fin (N + 1) → ℝ}
    (hviol : h / 4 < τ * α ⟨1, by omega⟩) : ¬(shaydurovB τ h α).IsEntrywiseNonneg := by
  intro hnn; let i0 : Fin N := ⟨0, NeZero.pos N⟩; let i1 : Fin N := ⟨1, by omega⟩
  have hL : i1 ≠ leftCellIdx i0 := by
    intro heq; have hv := congrArg Fin.val heq; simp [i0, i1] at hv
  have hM : i1 ≠ i0 := by intro heq; have hv := congrArg Fin.val heq; simp [i0, i1] at hv
  have hR : i1 = rightCellIdx i0 := by ext; simp [i0, i1]; omega
  have hge0 : 0 ≤ shaydurovB τ h α i0 i1 := hnn.apply i0 i1
  have hsucc : i0.succ = (⟨1, by omega⟩ : Fin (N + 1)) := rfl
  simp only [shaydurovB_apply, hL, hM, ← hR, ↓reduceIte, zero_add, hsucc, shaydurovGamma3_def]
    at hge0
  have hgt : 1 < 4 * τ / h * α ⟨1, by omega⟩ := by
    rw [div_mul_eq_mul_div, one_lt_div hh]; linarith
  linarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 1 / (8 * τ))
    (by linarith : 1 - 4 * τ / h * α ⟨1, by omega⟩ < 0)]
end MMatrixAndBounds
/-! ### 4. Discrete $O(\tau + h^2)$ Taylor Consistency -/
section Consistency
/-- Continuous linear Fokker-Planck-Kolmogorov operator
$\mathcal{L}_{\mathrm{FPK}} u(t, x) = \partial_t u + \partial_x (\alpha u) - \frac{\sigma^2}{2}
\partial_{xx} u$. -/
noncomputable def fpkLinearOp (σ : ℝ) (u α : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t + deriv (fun y ↦ α t y * u t y) x - (σ ^ 2 / 2) * iteratedDeriv 2 (u t) x
/-- Definitional unfolding of `EpidemicMFG.fpkLinearOp`. -/
theorem fpkLinearOp_def (σ : ℝ) (u α : ℝ → ℝ → ℝ) (t x : ℝ) :
    fpkLinearOp σ u α t x = deriv (fun s ↦ u s x) t + deriv (fun y ↦ α t y * u t y) x -
      (σ ^ 2 / 2) * iteratedDeriv 2 (u t) x := by rfl
/-- Interior discrete Shaydurov FPK stencil operator at $(t, x)$ with step sizes $(\tau, h)$. -/
noncomputable def shaydurovLinearScheme (τ h σ : ℝ) (u α : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ((1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2)) * (u t (x - h) + u t (x + h)) +
      (3 / (4 * τ) + σ ^ 2 / h ^ 2) * u t x) -
    (shaydurovGamma1 τ h (α t (x - h / 2)) * u (t - τ) (x - h) +
      shaydurovGamma2 τ h (α t (x - h / 2)) (α t (x + h / 2)) * u (t - τ) x +
      shaydurovGamma3 τ h (α t (x + h / 2)) * u (t - τ) (x + h))
/-- Definitional unfolding of `shaydurovLinearScheme`. -/
theorem shaydurovLinearScheme_def (τ h σ : ℝ) (u α : ℝ → ℝ → ℝ) (t x : ℝ) :
    shaydurovLinearScheme τ h σ u α t x =
      ((1 / (8 * τ) - σ ^ 2 / (2 * h ^ 2)) * (u t (x - h) + u t (x + h)) +
          (3 / (4 * τ) + σ ^ 2 / h ^ 2) * u t x) -
        (shaydurovGamma1 τ h (α t (x - h / 2)) * u (t - τ) (x - h) +
          shaydurovGamma2 τ h (α t (x - h / 2)) (α t (x + h / 2)) * u (t - τ) x +
          shaydurovGamma3 τ h (α t (x + h / 2)) * u (t - τ) (x + h)) := by rfl
/-- At every interior cell $1 \le j < N - 1$, $(\mathbb{A} u_t)_j - (\mathbb{B}_t
u_{t - \tau})_j$ coincides with `shaydurovLinearScheme` at $x_{j + 1/2}$. -/
theorem shaydurovLinearScheme_eq_matrix_stencil {N : ℕ} [NeZero N] (τ σ : ℝ)
    (u α : ℝ → ℝ → ℝ) (t : ℝ) {j : Fin N} (hjL : 1 ≤ j.1) (hjR : j.1 + 1 < N) :
    (shaydurovA τ (spaceStep N) σ *ᵥ fun l ↦ u t (cellCenter N (l : ℤ))) j -
      (shaydurovB τ (spaceStep N) (fun r ↦ α t (spaceInterface N r.1)) *ᵥ
        fun l ↦ u (t - τ) (cellCenter N (l : ℤ))) j =
      shaydurovLinearScheme τ (spaceStep N) σ u α t (cellCenter N (j : ℤ)) := by
  have hL : cellCenter N ((leftCellIdx j : Fin N) : ℤ) = cellCenter N (j : ℤ) - spaceStep N := by
    rw [show ((leftCellIdx j : Fin N) : ℤ) = (j : ℤ) - 1 by simp; omega, cellCenter_sub_one]
  have hR : cellCenter N ((rightCellIdx j : Fin N) : ℤ) = cellCenter N (j : ℤ) + spaceStep N := by
    rw [show ((rightCellIdx j : Fin N) : ℤ) = (j : ℤ) + 1 by simp; omega, cellCenter_add_one]
  have hI0 : spaceInterface N j.castSucc.1 = cellCenter N (j : ℤ) - spaceStep N / 2 := by
    rw [Fin.val_castSucc, spaceInterface_def, cellCenter_def]; push_cast; ring
  have hI1 : spaceInterface N j.succ.1 = cellCenter N (j : ℤ) + spaceStep N / 2 := by
    rw [Fin.val_succ, spaceInterface_def, cellCenter_def]; push_cast; ring
  rw [shaydurovA_mulVec, shaydurovB_mulVec, shaydurovLinearScheme_def]
  simp only [hL, hR, hI0, hI1]; ring

private lemma iteratedDeriv_two_real (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  funext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
private lemma iteratedDeriv_three_real (g : ℝ → ℝ) :
    iteratedDeriv 3 g = deriv (deriv (deriv g)) := by
  funext x; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_two_real]
private lemma iteratedDeriv_four_real (g : ℝ → ℝ) :
    iteratedDeriv 4 g = deriv (deriv (deriv (deriv g))) := by
  funext x; rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_three_real]
private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_mvt_le {g : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hg : ContDiff ℝ 1 g) (hbd : ∀ r ∈ Set.Icc a b, |deriv g r| ≤ B) :
    |g b - g a| ≤ B * (b - a) := by
  simpa only [Real.norm_eq_abs] using CentralDifference.norm_sub_le_of_continuousOn_hasDerivAt
    (C := B) hab hB hg.continuous.continuousOn
    (fun r _ ↦ (hg.differentiable one_ne_zero r).hasDerivAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hbd r (Set.Ioo_subset_Icc_self hr))

private lemma abs_eval_le_of_deriv_le (G G' : ℝ → ℝ) (δ C : ℝ) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hG0 : G 0 = 0) (hcont : ContinuousOn G (Set.Icc 0 δ))
    (hderiv : ∀ r ∈ Set.Ioo 0 δ, HasDerivAt G (G' r) r)
    (hbd : ∀ r ∈ Set.Ioo 0 δ, |G' r| ≤ C) : |G δ| ≤ C * δ := by
  have hm := CentralDifference.norm_sub_le_of_continuousOn_hasDerivAt (C := C) hδ hC hcont hderiv
    fun r hr ↦ by simpa only [Real.norm_eq_abs] using hbd r hr
  rwa [hG0, sub_zero, sub_zero, Real.norm_eq_abs] at hm
private lemma abs_backward_euler_le {g : ℝ → ℝ} {t τ B₂ : ℝ} (hτ : 0 < τ) (hB₂ : 0 ≤ B₂)
    (hg : ContDiff ℝ 2 g) (hbd : ∀ r ∈ Set.Icc (t - τ) t, |iteratedDeriv 2 g r| ≤ B₂) :
    |(g t - g (t - τ)) / τ - deriv g t| ≤ B₂ * τ := by
  have hdg : ContDiff ℝ 1 (deriv g) := ((show (2 : WithTop ℕ∞) = 1 + 1 from rfl) ▸ hg).deriv'
  have hm := abs_eval_le_of_deriv_le (fun r ↦ g t - g (t - r) - r * deriv g t)
    (fun r ↦ deriv g (t - r) - deriv g t) τ (B₂ * τ) hτ.le (by positivity) (by simp)
    (((continuous_const.sub (hg.continuous.comp (by fun_prop))).sub (by fun_prop)).continuousOn)
    (fun r _ ↦ (((hasDerivAt_const r (g t)).sub (((hg.of_le one_le_two).differentiable one_ne_zero
      (t - r)).hasDerivAt.comp_const_sub t r)).sub
      ((hasDerivAt_id r).mul_const (deriv g t))).congr_deriv (by ring))
    fun r hr ↦ by
      rw [abs_sub_comm]
      refine (abs_mvt_le (a := t - r) (b := t) (by linarith [hr.1]) hB₂ hdg fun s hs ↦ ?_).trans
        (by nlinarith [hr.2])
      rw [← congrFun (iteratedDeriv_two_real g) s]; exact hbd s ⟨by linarith [hs.1, hr.2], hs.2⟩
  rwa [div_sub' hτ.ne', abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
private lemma abs_stencil2_le {g : ℝ → ℝ} {x δ B₂ : ℝ} (hδ : 0 < δ) (hB₂ : 0 ≤ B₂)
    (hg : ContDiff ℝ 2 g) (hbd : ∀ r ∈ Set.Icc (x - δ) (x + δ), |iteratedDeriv 2 g r| ≤ B₂) :
    |g (x + δ) - 2 * g x + g (x - δ)| ≤ 2 * B₂ * δ ^ 2 := by
  have hdg : ContDiff ℝ 1 (deriv g) := ((show (2 : WithTop ℕ∞) = 1 + 1 from rfl) ▸ hg).deriv'
  refine (abs_eval_le_of_deriv_le (fun r ↦ g (x + r) - 2 * g x + g (x - r))
    (fun r ↦ deriv g (x + r) - deriv g (x - r)) δ (2 * B₂ * δ) hδ.le (by positivity)
    (by simp; ring) ((((hg.continuous.comp (by fun_prop)).sub continuous_const).add
      (hg.continuous.comp (by fun_prop))).continuousOn)
    (fun r _ ↦ (((((hg.of_le one_le_two).differentiable one_ne_zero
      (x + r)).hasDerivAt.comp_const_add x r).sub_const (2 * g x)).add
      (((hg.of_le one_le_two).differentiable one_ne_zero
        (x - r)).hasDerivAt.comp_const_sub x r)).congr_deriv (by ring)) fun r hr ↦ ?_).trans_eq
    (by ring)
  refine (abs_mvt_le (a := x - r) (b := x + r) (by linarith [hr.1]) hB₂ hdg fun s hs ↦ ?_).trans
    (by nlinarith [hr.2])
  rw [← congrFun (iteratedDeriv_two_real g) s]
  exact hbd s ⟨by linarith [hs.1, hr.2], by linarith [hs.2, hr.2]⟩
private lemma abs_central1_le {g : ℝ → ℝ} {x δ B₃ : ℝ} (hδ : 0 < δ) (hB₃ : 0 ≤ B₃)
    (hg : ContDiff ℝ 3 g) (hbd : ∀ r ∈ Set.Icc (x - δ) (x + δ), |iteratedDeriv 3 g r| ≤ B₃) :
    |(g (x + δ) - g (x - δ)) / (2 * δ) - deriv g x| ≤ B₃ * δ ^ 2 := by
  have hdg : ContDiff ℝ 2 (deriv g) := ((show (3 : WithTop ℕ∞) = 2 + 1 from rfl) ▸ hg).deriv'
  have hm := abs_eval_le_of_deriv_le (fun r ↦ g (x + r) - g (x - r) - 2 * r * deriv g x)
    (fun r ↦ deriv g (x + r) - 2 * deriv g x + deriv g (x - r)) δ (2 * B₃ * δ ^ 2) hδ.le
    (by positivity) (by simp) ((((hg.continuous.comp (by fun_prop)).sub
      (hg.continuous.comp (by fun_prop))).sub (by fun_prop)).continuousOn)
    (fun r _ ↦ (((((hg.of_le (by norm_num)).differentiable one_ne_zero
      (x + r)).hasDerivAt.comp_const_add x r).sub
      (((hg.of_le (by norm_num)).differentiable one_ne_zero
        (x - r)).hasDerivAt.comp_const_sub x r)).sub
      (((hasDerivAt_id r).const_mul 2).mul_const (deriv g x))).congr_deriv (by ring))
    fun r hr ↦ by
      refine (abs_stencil2_le hr.1 hB₃ hdg fun s hs ↦ ?_).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le 2) (by positivity))
      rw [congrFun (iteratedDeriv_two_real (deriv g)) s, ← congrFun (iteratedDeriv_three_real g) s]
      exact hbd s ⟨by linarith [hs.1, hr.2], by linarith [hs.2, hr.2]⟩
  have h2δ : (0 : ℝ) < 2 * δ := by positivity
  rw [div_sub' h2δ.ne', abs_div, abs_of_pos h2δ, div_le_iff₀ h2δ]; linarith
private lemma abs_central2_le {g : ℝ → ℝ} {x δ B₄ : ℝ} (hδ : 0 < δ) (hB₄ : 0 ≤ B₄)
    (hg : ContDiff ℝ 4 g) (hbd : ∀ r ∈ Set.Icc (x - δ) (x + δ), |iteratedDeriv 4 g r| ≤ B₄) :
    |(g (x + δ) - 2 * g x + g (x - δ)) / δ ^ 2 - iteratedDeriv 2 g x| ≤ 2 * B₄ * δ ^ 2 := by
  have hdg : ContDiff ℝ 3 (deriv g) := ((show (4 : WithTop ℕ∞) = 3 + 1 from rfl) ▸ hg).deriv'
  have hm := abs_eval_le_of_deriv_le
    (fun r ↦ g (x + r) - 2 * g x + g (x - r) - r ^ 2 * iteratedDeriv 2 g x)
    (fun r ↦ deriv g (x + r) - deriv g (x - r) - 2 * r * deriv (deriv g) x) δ (2 * B₄ * δ ^ 3)
    hδ.le (by positivity) (by simp; ring)
    (((((hg.continuous.comp (by fun_prop)).sub continuous_const).add
      (hg.continuous.comp (by fun_prop))).sub (by fun_prop)).continuousOn)
    (fun r _ ↦ by
      have ha :=
        ((hg.of_le (by norm_num)).differentiable one_ne_zero (x + r)).hasDerivAt.comp_const_add x r
      have hs :=
        ((hg.of_le (by norm_num)).differentiable one_ne_zero (x - r)).hasDerivAt.comp_const_sub x r
      have hsq : HasDerivAt (fun u : ℝ ↦ (u * u) * iteratedDeriv 2 g x)
          ((1 * r + r * 1) * deriv (deriv g) x) r := by
        rw [← congrFun (iteratedDeriv_two_real g) x]
        exact ((hasDerivAt_id r).mul (hasDerivAt_id r)).mul_const _
      have hsq' : (fun u : ℝ ↦ u ^ 2 * iteratedDeriv 2 g x) =
          fun u ↦ (u * u) * iteratedDeriv 2 g x := by ext u; ring
      exact (((ha.sub_const (2 * g x)).add hs).sub (hsq' ▸ hsq)).congr_deriv (by ring))
    fun r hr ↦ by
      have hm1 := abs_central1_le hr.1 hB₄ hdg fun s hs ↦ by
        rw [congrFun (iteratedDeriv_three_real (deriv g)) s,
          ← congrFun (iteratedDeriv_four_real g) s]
        exact hbd s ⟨by linarith [hs.1, hr.2], by linarith [hs.2, hr.2]⟩
      have h2r : (0 : ℝ) < 2 * r := mul_pos two_pos hr.1
      rw [show deriv g (x + r) - deriv g (x - r) - 2 * r * deriv (deriv g) x =
        (2 * r) * ((deriv g (x + r) - deriv g (x - r)) / (2 * r) - deriv (deriv g) x) by
          have hr_ne : r ≠ 0 := hr.1.ne'; field_simp [hr_ne], abs_mul, abs_of_pos h2r]
      exact (mul_le_mul_of_nonneg_left hm1 h2r.le).trans
        (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le 3) hB₄])
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [div_sub' hδ2.ne', abs_div, abs_of_pos hδ2, div_le_iff₀ hδ2]; linarith
private lemma contDiff_slice_fst {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (y : ℝ) : ContDiff ℝ n (fun s ↦ u s y) :=
  hu.comp (contDiff_id.prodMk contDiff_const)
private lemma contDiff_slice_snd {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (s : ℝ) : ContDiff ℝ n (u s) :=
  hu.comp (contDiff_const.prodMk contDiff_id)
private lemma contDiff_deriv_fst {n : ℕ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F (s, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F (s, p.2)) p.1) = fun p ↦ fderiv ℝ F p (1, 0) := by
    ext ⟨t, x⟩
    exact (((hF.of_le (by exact_mod_cast Nat.le_add_left 1 n)).differentiable one_ne_zero
      (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hF.fderiv_right (by exact_mod_cast le_rfl))
private lemma contDiff_iteratedDeriv_fst :
    ∀ (m n : ℕ) {F : ℝ × ℝ → ℝ}, ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) F →
      ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ iteratedDeriv m (fun s ↦ F (s, p.2)) p.1)
  | 0, _, _, hF => by simpa only [iteratedDeriv_zero, zero_add, Prod.mk.eta] using hF
  | m + 1, n, _, hF => by
      simpa only [iteratedDeriv_succ] using contDiff_deriv_fst
        (contDiff_iteratedDeriv_fst m (n + 1) (by convert hF using 2; omega))
private lemma contDiff_iteratedDeriv_snd (m n : ℕ) {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) F) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ iteratedDeriv m (fun y ↦ F (p.1, y)) p.2) :=
  (contDiff_iteratedDeriv_fst m n (hF.comp (contDiff_snd.prodMk contDiff_fst))).comp
    (contDiff_snd.prodMk contDiff_fst)
private lemma exists_abs_le_on_box (T : ℝ) {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∃ B ≥ 0, ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1, |F p| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max B 0, le_max_right _ _,
    fun p hp ↦ (Real.norm_eq_abs (F p) ▸ hB p hp).trans (le_max_left _ _)⟩
private lemma shaydurovLinearScheme_sub_fpkLinearOp_eq {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (σ : ℝ) (u α : ℝ → ℝ → ℝ) (t x : ℝ)
    (ht_deriv : deriv (fun y ↦ α t y * u t y) x =
      deriv (α t) x * u t x + α t x * deriv (u t) x) :
    shaydurovLinearScheme τ h σ u α t x - fpkLinearOp σ u α t x =
      ((1 / 8) * ((u t (x - h) - u (t - τ) (x - h)) / τ - deriv (fun s ↦ u s (x - h)) t) +
        (6 / 8) * ((u t x - u (t - τ) x) / τ - deriv (fun s ↦ u s x) t) +
        (1 / 8) * ((u t (x + h) - u (t - τ) (x + h)) / τ - deriv (fun s ↦ u s (x + h)) t) +
        (deriv (fun s ↦ u s (x + h)) t - 2 * deriv (fun s ↦ u s x) t +
          deriv (fun s ↦ u s (x - h)) t) / 8) +
      (-(σ ^ 2 / 2) * ((u t (x + h) - 2 * u t x + u t (x - h)) / h ^ 2 - iteratedDeriv 2 (u t) x)) +
      (((α t (x + h / 2) - α t (x - h / 2)) / h - deriv (α t) x) *
          ((u (t - τ) (x - h) + 2 * u (t - τ) x + u (t - τ) (x + h)) / 4) +
        deriv (α t) x * ((u (t - τ) (x + h) - 2 * u (t - τ) x + u (t - τ) (x - h)) / 4) +
        ((α t (x + h / 2) - 2 * α t x + α t (x - h / 2)) / 2) *
          ((u (t - τ) (x + h) - u (t - τ) (x - h)) / (2 * h)) +
        α t x * ((u (t - τ) (x + h) - u (t - τ) (x - h)) / (2 * h) -
          deriv (u (t - τ)) x)) +
      (deriv (α t) x * (u (t - τ) x - u t x) +
        α t x * (deriv (u (t - τ)) x - deriv (u t) x)) := by
  rw [shaydurovLinearScheme_def, fpkLinearOp_def, shaydurovGamma1_def, shaydurovGamma2_def,
    shaydurovGamma3_def, ht_deriv]
  field_simp [hτ.ne', hh.ne', (by positivity : 8 * τ ≠ 0), (by positivity : 2 * h ≠ 0),
    (by positivity : h ^ 2 ≠ 0)]; ring

/-- Uniform $O(\tau + h^2)$ consistency of `shaydurovLinearScheme` for `fpkLinearOp` on
$[0, T] \times [0, 1]$ whenever $u \in C^4(\mathbb{R}^2)$ and $\alpha \in C^3(\mathbb{R}^2)$. -/
theorem exists_shaydurovLinearScheme_sub_fpkLinearOp_le (σ T : ℝ) {u α : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hα : ContDiff ℝ 3 (Function.uncurry α)) :
    ∃ C ≥ 0, ∀ {τ h t x : ℝ}, 0 < τ → 0 < h →
      t - τ ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T →
      x - h ∈ Set.Icc 0 1 → x + h ∈ Set.Icc 0 1 →
      |shaydurovLinearScheme τ h σ u α t x - fpkLinearOp σ u α t x| ≤ C * (τ + h ^ 2) := by
  let ut : ℝ → ℝ → ℝ := fun s y ↦ deriv (fun θ ↦ u θ y) s
  have hut : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) (Function.uncurry ut) :=
    contDiff_deriv_fst (n := 3) hu
  let ux : ℝ → ℝ → ℝ := fun s y ↦ deriv (u s) y
  have hux : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) (Function.uncurry ux) := by
    convert contDiff_iteratedDeriv_snd 1 3 hu using 1; ext ⟨s, y⟩; simp [ux, iteratedDeriv_one]
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_abs_le_on_box T <|
    ((contDiff_iteratedDeriv_fst 2 2 hu).continuous.abs.add
      (contDiff_iteratedDeriv_snd 2 1 hut).continuous.abs).add
      (contDiff_iteratedDeriv_snd 4 0 hu).continuous.abs
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_abs_le_on_box T <|
    ((hu.continuous.abs.add (contDiff_iteratedDeriv_snd 1 3 hu).continuous.abs).add
      (contDiff_iteratedDeriv_snd 2 2 hu).continuous.abs).add
      (contDiff_iteratedDeriv_snd 3 1 hu).continuous.abs
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_abs_le_on_box T <|
    ((hα.continuous.abs.add (contDiff_iteratedDeriv_snd 1 2 hα).continuous.abs).add
      (contDiff_iteratedDeriv_snd 2 1 hα).continuous.abs).add
      (contDiff_iteratedDeriv_snd 3 0 hα).continuous.abs
  obtain ⟨B₄, hB₄0, hB₄⟩ := exists_abs_le_on_box T <|
    hut.continuous.abs.add (contDiff_deriv_fst (n := 2) hux).continuous.abs
  let M : ℝ := max (max B₁ B₂) (max B₃ B₄)
  have hM0 : 0 ≤ M := le_trans hB₁0 ((le_max_left _ _).trans (le_max_left _ _))
  have hm1 : B₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hm2 : B₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hm3 : B₃ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm4 : B₄ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M + 2 * M ^ 2 + (M / 4 + σ ^ 2 * M + 2 * M ^ 2), by positivity,
    fun {τ h t x} hτ hh htL htR hxL hxR ↦ ?_⟩
  have hmem : ∀ {s y}, s ∈ Set.Icc (t - τ) t → y ∈ Set.Icc (x - h) (x + h) →
      (s, y) ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := fun hs hy ↦
    ⟨⟨by linarith [htL.1, hs.1], by linarith [htR.2, hs.2]⟩,
     ⟨by linarith [hxL.1, hy.1], by linarith [hxR.2, hy.2]⟩⟩
  have ht0 : t - τ ∈ Set.Icc (t - τ) t := ⟨le_rfl, by linarith⟩
  have ht1 : t ∈ Set.Icc (t - τ) t := ⟨by linarith, le_rfl⟩
  have hx0 : x ∈ Set.Icc (x - h) (x + h) := ⟨by linarith, by linarith⟩
  let w := u (t - τ); let b := α t
  have hb1 : ∀ {s y}, s ∈ Set.Icc (t - τ) t → y ∈ Set.Icc (x - h) (x + h) →
      |iteratedDeriv 2 (fun θ ↦ u θ y) s| + |iteratedDeriv 2 (ut s) y| +
        |iteratedDeriv 4 (u s) y| ≤ M := fun {s y} hs hy ↦ by
    have h := (le_abs_self _).trans ((hB₁ (s, y) (hmem hs hy)).trans hm1)
    simpa only [Pi.add_apply, Function.uncurry] using h
  have hbe : ∀ y ∈ Set.Icc (x - h) (x + h),
      |(u t y - w y) / τ - deriv (fun s ↦ u s y) t| ≤ M * τ := fun y hy ↦
    abs_backward_euler_le hτ hM0 ((contDiff_slice_fst hu y).of_le (by norm_num)) fun s hs ↦ by
      linarith [hb1 hs hy, abs_nonneg (iteratedDeriv 2 (ut s) y),
        abs_nonneg (iteratedDeriv 4 (u s) y)]
  have hmass_x : |deriv (fun s ↦ u s (x + h)) t - 2 * deriv (fun s ↦ u s x) t +
      deriv (fun s ↦ u s (x - h)) t| ≤ 2 * M * h ^ 2 :=
    abs_stencil2_le hh hM0 ((contDiff_slice_snd hut t).of_le (by norm_num)) fun y hy ↦ by
      linarith [hb1 ht1 hy, abs_nonneg (iteratedDeriv 2 (fun θ ↦ u θ y) t),
        abs_nonneg (iteratedDeriv 4 (u t) y)]
  have hdiff : |(u t (x + h) - 2 * u t x + u t (x - h)) / h ^ 2 - iteratedDeriv 2 (u t) x| ≤
      2 * M * h ^ 2 :=
    abs_central2_le hh hM0 (contDiff_slice_snd hu t) fun y hy ↦ by
      linarith [hb1 ht1 hy, abs_nonneg (iteratedDeriv 2 (fun θ ↦ u θ y) t),
        abs_nonneg (iteratedDeriv 2 (ut t) y)]
  have hw_cd : ContDiff ℝ 3 w := (contDiff_slice_snd hu (t - τ)).of_le (by norm_num)
  have hb_cd : ContDiff ℝ 3 b := contDiff_slice_snd hα t
  have hw_bd : ∀ y ∈ Set.Icc (x - h) (x + h),
      |w y| + |deriv w y| + |iteratedDeriv 2 w y| + |iteratedDeriv 3 w y| ≤ M := fun y hy ↦ by
    have h := (le_abs_self _).trans ((hB₂ (t - τ, y) (hmem ht0 hy)).trans hm2)
    simpa only [Pi.add_apply, Function.uncurry, w, iteratedDeriv_one] using h
  have hb_bd : ∀ y ∈ Set.Icc (x - h) (x + h),
      |b y| + |deriv b y| + |iteratedDeriv 2 b y| + |iteratedDeriv 3 b y| ≤ M := fun y hy ↦ by
    have h := (le_abs_self _).trans ((hB₃ (t, y) (hmem ht1 hy)).trans hm3)
    simpa only [Pi.add_apply, Function.uncurry, b, iteratedDeriv_one] using h
  have hDb : |(b (x + h / 2) - b (x - h / 2)) / h - deriv b x| ≤ M * (h / 2) ^ 2 := by
    rw [show (b (x + h / 2) - b (x - h / 2)) / h =
      (b (x + h / 2) - b (x - h / 2)) / (2 * (h / 2)) by ring]
    exact abs_central1_le (by positivity) hM0 hb_cd fun y hy ↦ by
      linarith [hb_bd y ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        abs_nonneg (b y), abs_nonneg (deriv b y), abs_nonneg (iteratedDeriv 2 b y)]
  have hAb : |b (x + h / 2) - 2 * b x + b (x - h / 2)| ≤ 2 * M * (h / 2) ^ 2 :=
    abs_stencil2_le (by positivity) hM0 (hb_cd.of_le (by norm_num)) fun y hy ↦ by
      linarith [hb_bd y ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        abs_nonneg (b y), abs_nonneg (deriv b y), abs_nonneg (iteratedDeriv 3 b y)]
  have hDw : |(w (x + h) - w (x - h)) / (2 * h) - deriv w x| ≤ M * h ^ 2 :=
    abs_central1_le hh hM0 hw_cd fun y hy ↦ by
      linarith [hw_bd y hy, abs_nonneg (w y), abs_nonneg (deriv w y),
        abs_nonneg (iteratedDeriv 2 w y)]
  have hAw : |w (x + h) - 2 * w x + w (x - h)| ≤ 2 * M * h ^ 2 :=
    abs_stencil2_le hh hM0 (hw_cd.of_le (by norm_num)) fun y hy ↦ by
      linarith [hw_bd y hy, abs_nonneg (w y), abs_nonneg (deriv w y),
        abs_nonneg (iteratedDeriv 3 w y)]
  have hAw_bd : |(w (x - h) + 2 * w x + w (x + h)) / 4| ≤ M := by
    have hw0 : ∀ y ∈ Set.Icc (x - h) (x + h), |w y| ≤ M := fun y hy ↦ by
      linarith [hw_bd y hy, abs_nonneg (deriv w y), abs_nonneg (iteratedDeriv 2 w y),
        abs_nonneg (iteratedDeriv 3 w y)]
    have w1 := hw0 (x - h) ⟨le_rfl, by linarith⟩
    have w2 := hw0 x hx0; have w3 := hw0 (x + h) ⟨by linarith, le_rfl⟩
    rw [abs_le] at w1 w2 w3 ⊢; constructor <;> linarith
  have hDw_bd : |(w (x + h) - w (x - h)) / (2 * h)| ≤ M := by
    have hm := abs_mvt_le (a := x - h) (b := x + h) (by linarith) hM0
      (hw_cd.of_le (by norm_num)) fun y hy ↦ by
        linarith [hw_bd y hy, abs_nonneg (w y), abs_nonneg (iteratedDeriv 2 w y),
          abs_nonneg (iteratedDeriv 3 w y)]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * h), div_le_iff₀ (by positivity)]; linarith
  have ht_deriv : deriv (fun y ↦ b y * u t y) x = deriv b x * u t x + b x * deriv (u t) x :=
    ((((hb_cd.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt).mul
      ((((contDiff_slice_snd hu t).of_le (by norm_num)).differentiable
        one_ne_zero x).hasDerivAt)).deriv
  have hbx : |b x| ≤ M := by
    linarith [hb_bd x hx0, abs_nonneg (deriv b x), abs_nonneg (iteratedDeriv 2 b x),
      abs_nonneg (iteratedDeriv 3 b x)]
  have hdbx : |deriv b x| ≤ M := by
    linarith [hb_bd x hx0, abs_nonneg (b x), abs_nonneg (iteratedDeriv 2 b x),
      abs_nonneg (iteratedDeriv 3 b x)]
  have hb4 : ∀ {s}, s ∈ Set.Icc (t - τ) t → |ut s x| + |deriv (fun θ ↦ ux θ x) s| ≤ M := by
    intro s hs; simpa only [Pi.add_apply, Function.uncurry] using
      (le_abs_self _).trans ((hB₄ (s, x) (hmem hs hx0)).trans hm4)
  have hu_t : |w x - u t x| ≤ M * τ := by
    rw [abs_sub_comm]
    refine (abs_mvt_le (a := t - τ) (b := t) (by linarith) hM0 ((contDiff_slice_fst hu x).of_le
      (by norm_num)) fun s hs ↦ ?_).trans_eq (by ring)
    linarith [hb4 hs, abs_nonneg (deriv (fun θ ↦ ux θ x) s)]
  have hux_t : |deriv w x - deriv (u t) x| ≤ M * τ := by
    rw [abs_sub_comm]
    refine (abs_mvt_le (a := t - τ) (b := t) (by linarith) hM0 ((contDiff_slice_fst hux x).of_le
      (by norm_num)) fun s hs ↦ ?_).trans_eq (by ring)
    linarith [hb4 hs, abs_nonneg (ut s x)]
  let E_mass := (1 / 8) * ((u t (x - h) - w (x - h)) / τ - deriv (fun s ↦ u s (x - h)) t) +
    (6 / 8) * ((u t x - w x) / τ - deriv (fun s ↦ u s x) t) +
    (1 / 8) * ((u t (x + h) - w (x + h)) / τ - deriv (fun s ↦ u s (x + h)) t) +
    (deriv (fun s ↦ u s (x + h)) t - 2 * deriv (fun s ↦ u s x) t +
      deriv (fun s ↦ u s (x - h)) t) / 8
  let E_diff := -(σ ^ 2 / 2) *
    ((u t (x + h) - 2 * u t x + u t (x - h)) / h ^ 2 - iteratedDeriv 2 (u t) x)
  let E_flux := ((b (x + h / 2) - b (x - h / 2)) / h - deriv b x) *
      ((w (x - h) + 2 * w x + w (x + h)) / 4) +
    deriv b x * ((w (x + h) - 2 * w x + w (x - h)) / 4) +
    ((b (x + h / 2) - 2 * b x + b (x - h / 2)) / 2) * ((w (x + h) - w (x - h)) / (2 * h)) +
    b x * ((w (x + h) - w (x - h)) / (2 * h) - deriv w x)
  let E_adv := deriv b x * (w x - u t x) + b x * (deriv w x - deriv (u t) x)
  have hEmass : |E_mass| ≤ M * τ + (M / 4) * h ^ 2 := by
    dsimp only [E_mass]
    have htri := abs_add4_le ((1 / 8) * ((u t (x - h) - w (x - h)) / τ -
      deriv (fun s ↦ u s (x - h)) t)) ((6 / 8) * ((u t x - w x) / τ - deriv (fun s ↦ u s x) t))
      ((1 / 8) * ((u t (x + h) - w (x + h)) / τ - deriv (fun s ↦ u s (x + h)) t))
      ((deriv (fun s ↦ u s (x + h)) t - 2 * deriv (fun s ↦ u s x) t +
        deriv (fun s ↦ u s (x - h)) t) / 8)
    simp only [abs_mul, abs_div] at htri; norm_num at htri ⊢
    linarith [hbe (x - h) ⟨le_rfl, by linarith⟩, hbe x hx0, hbe (x + h) ⟨by linarith, le_rfl⟩]
  have hEdiff : |E_diff| ≤ σ ^ 2 * M * h ^ 2 := by
    dsimp only [E_diff]; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
    nlinarith [sq_nonneg σ]
  have hEflux : |E_flux| ≤ 2 * M ^ 2 * h ^ 2 := by
    have p1 : |((b (x + h / 2) - b (x - h / 2)) / h - deriv b x) *
        ((w (x - h) + 2 * w x + w (x + h)) / 4)| ≤ (M / 4) * M * h ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hDb hAw_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have p2 : |deriv b x * ((w (x + h) - 2 * w x + w (x - h)) / 4)| ≤ M * ((M / 2) * h ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul hdbx (by linarith) (by positivity) hM0
    have p3 : |((b (x + h / 2) - 2 * b x + b (x - h / 2)) / 2) *
        ((w (x + h) - w (x - h)) / (2 * h))| ≤ ((M / 4) * h ^ 2) * M := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (by linarith) hDw_bd (abs_nonneg _) (by positivity)
    have p4 : |b x * ((w (x + h) - w (x - h)) / (2 * h) - deriv w x)| ≤ M * (M * h ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hbx hDw (abs_nonneg _) hM0
    dsimp only [E_flux]
    exact ((abs_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add p1 p2) p3)
      p4)).trans_eq (by ring)
  have hEadv : |E_adv| ≤ 2 * M ^ 2 * τ := by
    have p1 := mul_le_mul hdbx hu_t (abs_nonneg _) hM0
    have p2 := mul_le_mul hbx hux_t (abs_nonneg _) hM0
    rw [← abs_mul] at p1 p2
    exact (abs_add_le _ _).trans (by linarith)
  rw [shaydurovLinearScheme_sub_fpkLinearOp_eq hτ hh σ u α t x ht_deriv]
  change |E_mass + E_diff + E_flux + E_adv| ≤ _
  have htri := abs_add4_le E_mass E_diff E_flux E_adv
  nlinarith [hτ.le, sq_nonneg h, (by positivity : 0 ≤ M / 4 + σ ^ 2 * M + 2 * M ^ 2),
    (by positivity : 0 ≤ M + 2 * M ^ 2)]
/-- Uniform $O(\tau + h^2)$ residual bound for any smooth solution $u$ of `fpkLinearOp σ u α = f`
on $[0, T] \times [0, 1]$. -/
theorem exists_shaydurovFPKResidual_le (σ T : ℝ) {u α f : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hα : ContDiff ℝ 3 (Function.uncurry α))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hpde : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 1, fpkLinearOp σ u α t x = f t x) :
    ∃ C ≥ 0, ∀ {τ h t x : ℝ}, 0 < τ → 0 < h →
      t - τ ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T →
      x - h ∈ Set.Icc 0 1 → x + h ∈ Set.Icc 0 1 →
      |shaydurovLinearScheme τ h σ u α t x - f (t - τ) x| ≤ C * (τ + h ^ 2) := by
  obtain ⟨C₁, hC₁, hscheme⟩ := exists_shaydurovLinearScheme_sub_fpkLinearOp_le σ T hu hα
  obtain ⟨C₂, hC₂, hf_bd⟩ := exists_abs_le_on_box T (contDiff_deriv_fst (n := 0) hf).continuous
  refine ⟨C₁ + C₂, by positivity, fun {τ h t x} hτ hh htL htR hxL hxR ↦ ?_⟩
  have hx_in : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hxL.1], by linarith [hxR.2]⟩
  have h1 := hscheme hτ hh htL htR hxL hxR; rw [hpde t htR x hx_in] at h1
  have h2 : |f t x - f (t - τ) x| ≤ C₂ * τ :=
    (abs_mvt_le (a := t - τ) (b := t) (by linarith) hC₂ (contDiff_slice_fst hf x) fun s hs ↦
      hf_bd (s, x) ⟨⟨by linarith [htL.1, hs.1], by linarith [htR.2, hs.2]⟩, hx_in⟩).trans_eq
      (by ring)
  have htri : |shaydurovLinearScheme τ h σ u α t x - f (t - τ) x| ≤
      |shaydurovLinearScheme τ h σ u α t x - f t x| + |f t x - f (t - τ) x| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (shaydurovLinearScheme τ h σ u α t x - f t x) (f t x - f (t - τ) x)
  nlinarith [sq_nonneg h]
/-- Second-order $O(h^2)$ consistency of $((v(x + h/2) - v(x - h/2)) / h)^2 - (v'(x))^2$. -/
theorem abs_hjbGradError_le {v : ℝ → ℝ} {x h M₁ M₃ : ℝ} (hh : 0 < h) (hv : ContDiff ℝ 3 v)
    (hM₁ : ∀ y ∈ Set.Icc (x - h / 2) (x + h / 2), |deriv v y| ≤ M₁)
    (hM₃ : ∀ y ∈ Set.Icc (x - h / 2) (x + h / 2), |iteratedDeriv 3 v y| ≤ M₃) :
    |((v (x + h / 2) - v (x - h / 2)) / h) ^ 2 - (deriv v x) ^ 2| ≤ (M₁ * M₃ / 2) * h ^ 2 := by
  have hx0 : x ∈ Set.Icc (x - h / 2) (x + h / 2) := ⟨by linarith, by linarith⟩
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ x hx0)
  have hM₃_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ x hx0)
  have hdiff : |(v (x + h / 2) - v (x - h / 2)) / h - deriv v x| ≤ M₃ * (h / 2) ^ 2 := by
    rw [show (v (x + h / 2) - v (x - h / 2)) / h =
      (v (x + h / 2) - v (x - h / 2)) / (2 * (h / 2)) by ring]
    exact abs_central1_le (by positivity) hM₃_nn hv hM₃
  have hquot : |(v (x + h / 2) - v (x - h / 2)) / h| ≤ M₁ := by
    have hm := abs_mvt_le (a := x - h / 2) (b := x + h / 2) (by linarith) hM₁_nn
      (hv.of_le (by norm_num)) hM₁
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]; linarith
  have hsum : |(v (x + h / 2) - v (x - h / 2)) / h + deriv v x| ≤ 2 * M₁ :=
    (abs_add_le _ _).trans (by linarith [hM₁ x hx0])
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)
/-- Second-order $O(h^2)$ consistency of $\frac{1}{2}(g(x - h/2) + g(x + h/2)) - g(x)$. -/
theorem abs_runningCostMidpointError_le {g : ℝ → ℝ} {x h M₂ : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 2 g)
    (hM₂ : ∀ y ∈ Set.Icc (x - h / 2) (x + h / 2), |iteratedDeriv 2 g y| ≤ M₂) :
    |(g (x - h / 2) + g (x + h / 2)) / 2 - g x| ≤ (M₂ / 4) * h ^ 2 := by
  have hst := abs_stencil2_le (by positivity : 0 < h / 2)
    ((abs_nonneg _).trans (hM₂ x ⟨by linarith, by linarith⟩)) hg hM₂
  rw [show (g (x - h / 2) + g (x + h / 2)) / 2 - g x =
    (g (x + h / 2) - 2 * g x + g (x - h / 2)) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
end Consistency
end Papers.arxiv_2112_12313
