module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas M. Mikhaeil, Zahra Monfared, Daniel
   Durstewitz, "On the difficulty of learning chaotic dynamics with RNNs", arXiv:2110.07238
   (v1), https://arxiv.org/abs/2110.07238. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07238.ChaosAndGeneralCriteria
public import Papers.arxiv_2110_07238.SparseForcing

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Max
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Discrepancies #3, #4, and #5 (Wedderburn, Unitary RNNs, and Loss Truncation)

This module establishes compiling Lean 4 counterexamples on genuine 2-dimensional RNN carriers
(`M = 2`) for Discrepancies #3, #4, and #5 documented in `Papers/arxiv_2110_07238/README.md` for
Mikhaeil, Monfared, and Durstewitz (`arXiv:2110.07238v3`):

1. **Discrepancy #3 — Theorem 4(ii) (`neurips_2022.tex` lines 2046--2062,
   2139--2150)**:
   On `cePLRNNWedderburn : PLRNN 1 2` (`A = 0`, `W = 1`, `C = 0`, `h = (1, 1)`), the autonomous
   orbit starting from `z₁ = (-1, -1)` avoids switching hyperplanes at every step (`(-1, -1)` at
   `t = 0` and `(t, t)` for `t ≥ 1`), has `regionMatrix z₁ = 0` and `regionMatrix z_t = 1` for all
   `t ≥ 1`, and satisfies `∑' t, ‖J_t - 1‖ = 1 < ∞` in both matrix and operator norms. Yet the
   single singular factor `J_0 = 0` annihilates every finite product: `matProd J T = 0` and
   `fderiv ℝ ((cePLRNNWedderburn.step 0)^[T]) z₁ = 0` for all `T ≥ 1`, so the Jacobian vanishes
   identically rather than converging to a nonzero limit.
2. **Discrepancy #4 — Proposition 2 (`neurips_2022.tex` lines
   1369--1418)**:
   On `ceUnitaryRNN : UnitaryRNN 1 2` (`W = 1 ∈ U(2)`, `V = !![1; 1]`, positive bias
   `b = (1, 1)`), with `ω = (3 + 4i)/5` (`‖ω‖ = 1`), initial state `z₀ = (2, 2)`, and bounded
   forcing `s_k = ω^(k+1) - 2 ω^k` (`‖s_k‖ ≤ 3`), the trajectory `z_k = (2 ω^k, 2 ω^k)` has
   constant norm `2 √2`, is not asymptotically periodic (`¬ ∃ p ≥ 1, ‖z_{t+p} - z_t‖ → 0`), has
   real Fréchet step Jacobians of operator norm `‖J_k‖ = 2 > 1` (refuting `‖D_t‖ = 1`), and has
   strictly positive top Lyapunov exponent `Real.log 2 / 2 > 0` (refuting `λ_max ≤ 0`).
3. **Discrepancy #5 — Appendix A.7 (`neurips_2022.tex` lines
   2469--2476)**:
   On `ceTruncRNN : StandardRNN 1 2` (`W = diag(2, 1)`, `B_in = 0`, `h = 0`, `act = id`) under
   periodic sparse teacher forcing `τ = 2` (`forcingSet 2 = {0, 2, 4, ...}`, corresponding to
   1-based `forcingSetOne 2 = {1, 3, 5, ...}`) with full-rank readout `B = 1` and target `0`, at
   forced step `t = 2 ∈ forcingSet 2` (1-based `t = 3 ∈ forcingSetOne 2`), the true parameter
   derivative of `L_2` w.r.t. `w_{00}` at `w_{00} = 2` is `32` (matching `lastForcedStrict
   (forcingSet 2) 2 = 1`), whereas the non-strict boundary `max {s ∈ forcingSet 2 | s ≤ 2} = 2`
   retains only the immediate term `16 ≠ 32`; over `horizon = 3` (`t = 0, 1, 2`), the true
   cumulative `totalLoss` derivative is `36` (matching
   `hasFDerivAt_sparseForcedTotalLoss_truncated`), whereas the non-strict boundary yields
   `20 ≠ 36`.

## Main declarations

- `Papers.arxiv_2110_07238.cePLRNNWedderburn`,
  `Papers.arxiv_2110_07238.erratum3_wedderburn_singular_step`:
  Theorem 4(ii) counterexample on `PLRNN 1 2` with a singular initial Jacobian factor.
- `Papers.arxiv_2110_07238.ceUnitaryRNN`,
  `Papers.arxiv_2110_07238.erratum4_unitaryRNN_positive_bias_chaos`:
  Proposition 2 counterexample on `UnitaryRNN 1 2` with positive biases `b_i = 1 > 0` and
  positive top Lyapunov exponent `Real.log 2 / 2 > 0`.
- `Papers.arxiv_2110_07238.ceTruncRNN`,
  `Papers.arxiv_2110_07238.forcedFinsetLe`,
  `Papers.arxiv_2110_07238.maxForcedLe`,
  `Papers.arxiv_2110_07238.erratum5_loss_truncation_nonstrict_mismatch`:
  Appendix A.7 counterexample on `StandardRNN 1 2` showing the `32` vs. `16` single-step and
  `36` vs. `20` cumulative gradient mismatch of non-strict `≤ t` truncation.

## Source correspondence

- `neurips_2022.tex` Appendix A.3.2 Theorem 4(ii) (lines 2046--2062,
  2139--2150).
- `neurips_2022.tex` Appendix A.1.6 Proposition 2 (lines 1369--1418).
- `neurips_2022.tex` Appendix A.7 (lines 2469--2476).

## Formalization notes

Provides the compiling counterexamples for Discrepancies #3, #4, and #5 recorded in
`Papers/arxiv_2110_07238/README.md`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix Set Topology
open scoped Matrix.Norms.L2Operator

/-! ### Section 1: Discrepancy #3 — Singular Factor in Theorem 4(ii) -/

section Erratum3Wedderburn

/-- Concrete 2D `PLRNN` (`A = 0`, `W = 1`, `C = 0`, `h = (1, 1)`) whose orbit from
`z₁ = (-1, -1)` avoids switching hyperplanes at every step (`(-1, -1)` at `t = 0` and `(t, t)` for
`t ≥ 1`), has `regionMatrix z₁ = 0` and `regionMatrix z_t = 1` for `t ≥ 1` (so
`∑' t, ‖J_t - 1‖ = 1 < ∞`), yet has `fderiv ℝ ((step 0)^[T]) z₁ = 0` for every `T ≥ 1`. -/
noncomputable def cePLRNNWedderburn : PLRNN 1 2 where
  autoDiag := 0
  connWeight := 1
  inputWeight := 0
  bias := fun _ ↦ 1

private lemma cePLRNNWedderburn_autoMatrix : cePLRNNWedderburn.autoMatrix = 0 := by
  rw [PLRNN.autoMatrix_def]
  ext i j
  simp [cePLRNNWedderburn]

private lemma cePLRNNWedderburn_step_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    cePLRNNWedderburn.step 0 z i = max (z i) 0 + 1 := by
  rw [PLRNN.step_def, cePLRNNWedderburn_autoMatrix, map_zero, zero_apply, zero_add]
  have hconn : Matrix.toEuclideanCLM (𝕜 := ℝ) cePLRNNWedderburn.connWeight =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = _
    ext v j
    simp
  rw [hconn, ContinuousLinearMap.id_apply, PiLp.add_apply, vecAct_apply, NeuralNetwork.relu_def]
  have hbias : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (cePLRNNWedderburn.inputWeight.mulVec 0 + cePLRNNWedderburn.bias)) i = 1 := by
    change (cePLRNNWedderburn.inputWeight.mulVec 0 + cePLRNNWedderburn.bias) i = 1
    simp [cePLRNNWedderburn]
  rw [hbias]

private lemma cePLRNNWedderburn_iterate_apply (t : ℕ) (i : Fin 2) :
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
    ((cePLRNNWedderburn.step 0)^[t] z₁) i = if t = 0 then -1 else (t : ℝ) := by
  intro z₁
  induction t generalizing i with
  | zero =>
    fin_cases i <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', cePLRNNWedderburn_step_apply, ih i]
    cases k with
    | zero => norm_num
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [max_eq_left (Nat.cast_nonneg (m + 1))]
      push_cast
      ring

private lemma cePLRNNWedderburn_orbit_ne_zero (t : ℕ) (i : Fin 2) :
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
    ((cePLRNNWedderburn.step 0)^[t] z₁) i ≠ 0 := by
  intro z₁
  rw [cePLRNNWedderburn_iterate_apply t i]
  split_ifs with ht
  · norm_num
  · exact Nat.cast_ne_zero.mpr ht

private lemma cePLRNNWedderburn_regionMatrix_zero :
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
    cePLRNNWedderburn.regionMatrix z₁ = 0 := by
  intro z₁
  rw [PLRNN.regionMatrix_def, cePLRNNWedderburn_autoMatrix, zero_add, PLRNN.activeDiag_def]
  have h1 : cePLRNNWedderburn.connWeight = 1 := rfl
  rw [h1, Matrix.one_mul]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hi : z₁ i = -1 := by fin_cases i <;> rfl
    simp [PLRNN.activeIndicator_apply, hi]
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma cePLRNNWedderburn_regionMatrix_pos {t : ℕ} (ht : 1 ≤ t) :
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
    cePLRNNWedderburn.regionMatrix ((cePLRNNWedderburn.step 0)^[t] z₁) = 1 := by
  intro z₁
  rw [PLRNN.regionMatrix_def, cePLRNNWedderburn_autoMatrix, zero_add, PLRNN.activeDiag_def]
  have h1 : cePLRNNWedderburn.connWeight = 1 := rfl
  rw [h1, Matrix.one_mul]
  ext i j
  by_cases hij : i = j
  · subst hij
    have ht0 : t ≠ 0 := by omega
    have hpos : 0 < ((cePLRNNWedderburn.step 0)^[t] z₁) i := by
      rw [cePLRNNWedderburn_iterate_apply t i]
      simp only [ht0, ↓reduceIte]
      exact Nat.cast_pos.mpr (by omega)
    simp [PLRNN.activeIndicator_apply, hpos]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- **Discrepancy #3 (`neurips_2022.tex` Theorem 4(ii), lines 2046--2062,
2139--2150)**: on `cePLRNNWedderburn : PLRNN 1 2` from `z₁ = (-1, -1)`:
1. Every orbit point avoids the switching hyperplanes (`z_t i ≠ 0`), so `cePLRNNWedderburn.step 0`
   is Fréchet-differentiable along the entire orbit with `fderiv = toEuclideanCLM (regionMatrix)`.
2. `regionMatrix z₁ = 0` at `t = 0` and `regionMatrix z_t = 1` for all `t ≥ 1`.
3. `∑' t, ‖regionMatrix z_t - 1‖ = 1 < ∞` (and likewise in operator norm on `E →L[ℝ] E`).
4. Yet for every `T ≥ 1`, `matProd J T = 0` and `fderiv ℝ ((step 0)^[T]) z₁ = 0`, so
   `‖fderiv ℝ ((step 0)^[T]) z₁‖ → 0` (violating `0 < lim ‖∂z_T / ∂z_1‖`). -/
theorem erratum3_wedderburn_singular_step :
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
    let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (cePLRNNWedderburn.step 0)^[t] z₁
    let J_mat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ cePLRNNWedderburn.regionMatrix (z t)
    let J_clm : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ fderiv ℝ (cePLRNNWedderburn.step 0) (z t)
    (∀ t : ℕ, ∀ i : Fin 2, z t i ≠ 0) ∧
    (∀ t : ℕ, DifferentiableAt ℝ (cePLRNNWedderburn.step 0) (z t) ∧
      J_clm t = Matrix.toEuclideanCLM (𝕜 := ℝ) (J_mat t)) ∧
    (J_mat 0 = 0 ∧ ∀ t ≥ 1, J_mat t = 1) ∧
    (Summable (fun t : ℕ ↦ ‖J_mat t - 1‖) ∧ (∑' t : ℕ, ‖J_mat t - 1‖) = 1 ∧
      Summable (fun t : ℕ ↦ ‖J_clm t - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖) ∧
      (∑' t : ℕ, ‖J_clm t - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖) = 1) ∧
    (∀ T ≥ 1, matProd J_mat T = 0 ∧ fderiv ℝ ((cePLRNNWedderburn.step 0)^[T]) z₁ = 0) ∧
    Tendsto (fun T : ℕ ↦ ‖fderiv ℝ ((cePLRNNWedderburn.step 0)^[T]) z₁‖) atTop (𝓝 0) := by
  intro z₁ z J_mat J_clm
  have hoff : ∀ t : ℕ, ∀ i : Fin 2, z t i ≠ 0 := cePLRNNWedderburn_orbit_ne_zero
  have hfd : ∀ t : ℕ, HasFDerivAt (cePLRNNWedderburn.step 0)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (J_mat t)) (z t) :=
    fun t ↦ cePLRNNWedderburn.hasFDerivAt_step_of_ne_zero 0 (hoff t)
  have hdiff : ∀ t : ℕ, DifferentiableAt ℝ (cePLRNNWedderburn.step 0) (z t) ∧
      J_clm t = Matrix.toEuclideanCLM (𝕜 := ℝ) (J_mat t) :=
    fun t ↦ ⟨(hfd t).differentiableAt, (hfd t).fderiv⟩
  have hJ0 : J_mat 0 = 0 := cePLRNNWedderburn_regionMatrix_zero
  have hJpos : ∀ t ≥ 1, J_mat t = 1 := fun t ht ↦ cePLRNNWedderburn_regionMatrix_pos ht
  have hterm_mat : (fun t : ℕ ↦ ‖J_mat t - 1‖) = fun t ↦ if t = 0 then (1 : ℝ) else 0 := by
    ext t
    cases t with
    | zero => simp [hJ0]
    | succ k => simp [hJpos (k + 1) (Nat.le_add_left 1 k)]
  have hhas_mat : HasSum (fun t : ℕ ↦ ‖J_mat t - 1‖) 1 := by
    rw [hterm_mat]
    exact hasSum_ite_eq 0 (1 : ℝ)
  have hid_eq : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext v i
    simp
  have hterm_clm :
      (fun t : ℕ ↦ ‖J_clm t - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖) =
        fun t ↦ ‖J_mat t - 1‖ := by
    ext t
    rw [(hdiff t).2, hid_eq, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
  have hhas_clm :
      HasSum (fun t : ℕ ↦ ‖J_clm t - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖) 1 := by
    rwa [hterm_clm]
  have hprod_zero : ∀ T ≥ 1, matProd J_mat T = 0 := by
    intro T hT
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
    induction m with
    | zero => simpa [matProd_one] using hJ0
    | succ k ih => rw [matProd_succ, ih (Nat.le_add_left 1 k), Matrix.mul_zero]
  have hvanish : ∀ T ≥ 1,
      matProd J_mat T = 0 ∧ fderiv ℝ ((cePLRNNWedderburn.step 0)^[T]) z₁ = 0 := by
    intro T hT
    refine ⟨hprod_zero T hT, ?_⟩
    rw [fderiv_iterate_eq_clmProd (cePLRNNWedderburn.step 0) z₁ T fun k _ ↦ (hdiff k).1]
    have hclm_eq : (fun k ↦ fderiv ℝ (cePLRNNWedderburn.step 0) ((cePLRNNWedderburn.step 0)^[k] z₁))
        = fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_mat k) :=
      funext fun k ↦ (hdiff k).2
    rw [hclm_eq, ← toEuclideanCLM_matProd, hprod_zero T hT, map_zero]
  have htend :
      Tendsto (fun T : ℕ ↦ ‖fderiv ℝ ((cePLRNNWedderburn.step 0)^[T]) z₁‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    simp [(hvanish T hT).2]
  exact ⟨hoff, hdiff, ⟨hJ0, hJpos⟩,
    ⟨hhas_mat.summable, hhas_mat.tsum_eq, hhas_clm.summable, hhas_clm.tsum_eq⟩,
    hvanish, htend⟩

end Erratum3Wedderburn

/-! ### Section 2: Discrepancy #4 — Positive-Bias Chaos in Unitary RNNs (Proposition 2) -/

section Erratum4UnitaryRNN

/-- Concrete 2D unitary evolution RNN (`W = 1 ∈ U(2)`, `V = !![1; 1] ∈ ℂ^{2 × 1}`, positive bias
`b = (1, 1)`) admitting a bounded, smooth, non-asymptotically-periodic trajectory under bounded
forcing with step Jacobian norm `‖J_k‖ = 2` and positive top Lyapunov exponent
`Real.log 2 / 2 > 0`. -/
def ceUnitaryRNN : UnitaryRNN 1 2 where
  recWeight := 1
  inputWeight := Matrix.of ![![1], ![1]]
  bias := fun _ ↦ 1

private noncomputable def ceOmega : ℂ := (3 + 4 * Complex.I) / 5

private lemma ceOmega_re : ceOmega.re = 3 / 5 := by
  simp [ceOmega]

private lemma ceOmega_im : ceOmega.im = 4 / 5 := by
  simp [ceOmega]

private lemma norm_sq_ceOmega : ‖ceOmega‖ ^ 2 = 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ceOmega_re, ceOmega_im]
  norm_num

private lemma norm_ceOmega : ‖ceOmega‖ = 1 := by
  have h := norm_sq_ceOmega
  nlinarith [norm_nonneg ceOmega]

private lemma norm_ceOmega_pow (n : ℕ) : ‖ceOmega ^ n‖ = 1 := by
  rw [norm_pow, norm_ceOmega, one_pow]

private lemma star_ceOmega_mul_self : star ceOmega * ceOmega = 1 := by
  apply Complex.ext <;> simp [ceOmega] <;> norm_num

private lemma norm_unit_mul_star_self {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : Complex.normSq u = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
    rw [hu, one_pow, Complex.normSq_apply] at h1
    nlinarith
  apply Complex.ext <;> simp
  · nlinarith
  · ring

private lemma star_mul_self_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [mul_comm, norm_unit_mul_star_self hu]

private lemma modReLUScalar_one_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    modReLUScalar 1 u = 2 * u := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  rw [modReLUScalar_eq_of_pos hu0 (by linarith), hu]
  push_cast
  ring

private lemma ceUnitaryRNN_step_apply (s₀ : Fin 1 → ℂ) (z : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) :
    ceUnitaryRNN.step s₀ z i = modReLUScalar 1 (z i + s₀ 0) := by
  rw [UnitaryRNN.step_def, modReLU_apply]
  have hb : ceUnitaryRNN.bias i = 1 := rfl
  have hrec : Matrix.UnitaryGroup.toLinearIsometryEquiv ceUnitaryRNN.recWeight z = z := by
    change Matrix.UnitaryGroup.toLinearIsometryEquiv (1 : Matrix.unitaryGroup (Fin 2) ℂ) z = z
    simp
  have hin : ((EuclideanSpace.equiv (Fin 2) ℂ).symm (ceUnitaryRNN.inputWeight.mulVec s₀)) i =
      s₀ 0 := by
    change (ceUnitaryRNN.inputWeight.mulVec s₀) i = s₀ 0
    fin_cases i <;> simp [ceUnitaryRNN, Matrix.mulVec, dotProduct]
  rw [hb, hrec, PiLp.add_apply, hin]

private lemma ceUnitaryRNN_orbit_eq (k : ℕ) :
    let z₀ : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm fun _ ↦ (2 : ℂ)
    let s : ℕ → Fin 1 → ℂ := fun t _ ↦ ceOmega ^ (t + 1) - 2 * ceOmega ^ t
    seqOrbit (fun t ↦ ceUnitaryRNN.step (s t)) z₀ k =
      (EuclideanSpace.equiv (Fin 2) ℂ).symm fun _ ↦ 2 * ceOmega ^ k := by
  intro z₀ s
  induction k with
  | zero =>
    ext i
    simp [z₀]
  | succ m ih =>
    rw [seqOrbit_succ, ih]
    ext i
    rw [ceUnitaryRNN_step_apply]
    have hpre : ((EuclideanSpace.equiv (Fin 2) ℂ).symm fun _ : Fin 2 ↦ 2 * ceOmega ^ m) i +
        s m 0 = ceOmega ^ (m + 1) := by
      change 2 * ceOmega ^ m + (ceOmega ^ (m + 1) - 2 * ceOmega ^ m) = ceOmega ^ (m + 1)
      ring
    rw [hpre, modReLUScalar_one_of_norm_eq_one (norm_ceOmega_pow (m + 1))]
    rfl

private lemma norm_symm_const_fin2 (c : ℂ) :
    ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (fun _ : Fin 2 ↦ c)‖ = Real.sqrt 2 * ‖c‖ := by
  have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (fun _ : Fin 2 ↦ c)‖ ^ 2 =
      (Real.sqrt 2 * ‖c‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
    change ‖c‖ ^ 2 + ‖c‖ ^ 2 = 2 * ‖c‖ ^ 2
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma three_add_four_I_pow_mod_five (n : ℕ) :
    ∃ a b : ℤ,
      (3 + 4 * Complex.I) ^ (n + 1) = (a : ℂ) + (b : ℂ) * Complex.I ∧
      a % 5 = 3 ∧ b % 5 = 4 := by
  induction n with
  | zero =>
    exact ⟨3, 4, by norm_num, by decide, by decide⟩
  | succ m ih =>
    rcases ih with ⟨a, b, hab, ha, hb⟩
    refine ⟨3 * a - 4 * b, 4 * a + 3 * b, ?_, by omega, by omega⟩
    rw [pow_succ, hab]
    push_cast
    linear_combination (4 * (b : ℂ)) * Complex.I_sq

private lemma ceOmega_pow_ne_one {p : ℕ} (hp : 1 ≤ p) : ceOmega ^ p ≠ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rcases three_add_four_I_pow_mod_five n with ⟨a, b, hab, _, hb5⟩
  have hb_ne : (b : ℝ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 by omega)
  have hpow : ceOmega ^ (n + 1) =
      ((a : ℂ) + (b : ℂ) * Complex.I) / (((5 : ℝ) ^ (n + 1)) : ℝ) := by
    rw [ceOmega, div_pow, hab]
    push_cast
    rfl
  intro h1
  have him := congrArg Complex.im h1
  rw [hpow] at him
  simp only [Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
    Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
    Complex.one_im] at him
  exact div_ne_zero hb_ne (pow_ne_zero _ (by norm_num)) him

/-- Real-linear multiplication operator `w ↦ u * w` on `ℂ`. -/
private noncomputable def rotCLM (u : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ u

private lemma rotCLM_apply (u w : ℂ) : rotCLM u w = u * w := rfl

private lemma rotCLM_one : rotCLM 1 = ContinuousLinearMap.id ℝ ℂ := by
  ext w
  simp [rotCLM_apply]

private lemma rotCLM_comp (u v : ℂ) : (rotCLM u).comp (rotCLM v) = rotCLM (u * v) := by
  ext w
  simp [rotCLM_apply, mul_assoc]

private lemma norm_rotCLM_apply_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    ‖rotCLM u w‖ = ‖w‖ := by
  rw [rotCLM_apply, norm_mul, hu, one_mul]

private lemma opNorm_rotCLM_comp_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (T : ℂ →L[ℝ] ℂ) :
    ‖(rotCLM u).comp T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ((rotCLM u).comp T).opNorm_le_bound (norm_nonneg T) fun z ↦ ?_
    rw [ContinuousLinearMap.comp_apply, norm_rotCLM_apply_of_norm_eq_one hu]
    exact T.le_opNorm z
  · refine T.opNorm_le_bound (norm_nonneg _) fun z ↦ ?_
    rw [← norm_rotCLM_apply_of_norm_eq_one hu (T z)]
    exact ((rotCLM u).comp T).le_opNorm z

/-- Real Fréchet derivative `x + y i ↦ x + 2 y i` (`z ↦ z + z.im • i`) of `modReLUScalar 1` at
`1 : ℂ`. -/
private noncomputable def dfBase : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + Complex.imCLM.smulRight Complex.I

private lemma dfBase_apply (z : ℂ) : dfBase z = z + (z.im : ℂ) * Complex.I := by
  simp [dfBase, Algebra.smul_def]

private lemma dfBase_re (z : ℂ) : (dfBase z).re = z.re := by
  simp [dfBase_apply]

private lemma dfBase_im (z : ℂ) : (dfBase z).im = 2 * z.im := by
  simp [dfBase_apply]
  ring

private lemma opNorm_dfBase : ‖dfBase‖ = 2 := by
  refine le_antisymm ?_ ?_
  · refine dfBase.opNorm_le_bound (by norm_num) fun z ↦ ?_
    have hsq : ‖dfBase z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      have h1 : ‖dfBase z‖ ^ 2 = (dfBase z).re ^ 2 + (dfBase z).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [h1, dfBase_re, dfBase_im, mul_pow, mul_pow, h2]
      nlinarith [sq_nonneg z.re]
    nlinarith [norm_nonneg (dfBase z), norm_nonneg z]
  · have hI : ‖dfBase Complex.I‖ = 2 := by
      have heq : dfBase Complex.I = (2 : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [dfBase_re, dfBase_im]
      rw [heq, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hle := dfBase.le_opNorm Complex.I
    rw [hI, Complex.norm_I, mul_one] at hle
    exact hle

/-- Real Fréchet derivative `(rotCLM u) ∘ dfBase ∘ (rotCLM (star u))` of `modReLUScalar 1` at any
unit-modulus point `u ∈ ℂ`. -/
private noncomputable def dfScalar (u : ℂ) : ℂ →L[ℝ] ℂ :=
  (rotCLM u).comp (dfBase.comp (rotCLM (star u)))

private lemma opNorm_dfScalar_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : ‖dfScalar u‖ = 2 := by
  rw [dfScalar, opNorm_rotCLM_comp_of_norm_eq_one hu]
  refine le_antisymm ?_ ?_
  · refine (dfBase.comp (rotCLM (star u))).opNorm_le_bound (by norm_num) fun z ↦ ?_
    have hsu : ‖star u‖ = 1 := by simpa using hu
    calc ‖dfBase (rotCLM (star u) z)‖
        ≤ ‖dfBase‖ * ‖rotCLM (star u) z‖ := dfBase.le_opNorm _
      _ = 2 * ‖z‖ := by rw [opNorm_dfBase, norm_rotCLM_apply_of_norm_eq_one hsu]
  · have hval : ‖(dfBase.comp (rotCLM (star u))) (u * Complex.I)‖ = 2 := by
      have hmul : rotCLM (star u) (u * Complex.I) = Complex.I := by
        rw [rotCLM_apply, ← mul_assoc, star_mul_self_of_norm_eq_one hu, one_mul]
      have heq : dfBase Complex.I = (2 : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [dfBase_re, dfBase_im]
      rw [ContinuousLinearMap.comp_apply, hmul, heq, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one]
    have hle := (dfBase.comp (rotCLM (star u))).le_opNorm (u * Complex.I)
    rw [hval, norm_mul, hu, Complex.norm_I, mul_one, mul_one] at hle
    exact hle

private lemma hasFDerivAt_norm_at_one :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖) Complex.reCLM (1 : ℂ) := by
  let g : ℂ → ℝ := fun w ↦ Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w
  have hg_eq : ∀ w : ℂ, Real.sqrt (g w) = ‖w‖ := fun w ↦ by
    have hsq : g w = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rfl
    rw [hsq, Real.sqrt_sq (norm_nonneg w)]
  have hg : HasFDerivAt g (2 • Complex.reCLM) (1 : ℂ) := by
    have hre := Complex.reCLM.hasFDerivAt (x := (1 : ℂ))
    have him := Complex.imCLM.hasFDerivAt (x := (1 : ℂ))
    refine ((hre.fun_mul hre).add (him.fun_mul him)).congr_fderiv ?_
    ext z
    simp
    ring
  have hsqrt := hg.sqrt (show g 1 ≠ 0 by simp [g])
  have heq_fn : (fun w : ℂ ↦ ‖w‖) = fun w ↦ Real.sqrt (g w) := funext fun w ↦ (hg_eq w).symm
  rw [heq_fn]
  refine hsqrt.congr_fderiv ?_
  ext z
  simp [g]

private lemma hasFDerivAt_modReLUScalar_at_one :
    HasFDerivAt (modReLUScalar 1) dfBase (1 : ℂ) := by
  have hinv : HasFDerivAt (fun w : ℂ ↦ (‖w‖)⁻¹) (-Complex.reCLM) (1 : ℂ) := by
    have hd := (hasDerivAt_inv (by simp : ‖(1 : ℂ)‖ ≠ 0)).comp_hasFDerivAt
      (1 : ℂ) hasFDerivAt_norm_at_one
    refine hd.congr_fderiv ?_
    ext z
    simp
  have hsmul : HasFDerivAt (fun w : ℂ ↦ w + (‖w‖⁻¹ : ℝ) • w) dfBase (1 : ℂ) := by
    have hs := (hasFDerivAt_id (1 : ℂ)).add (hinv.smul (hasFDerivAt_id (1 : ℂ)))
    refine hs.congr_fderiv ?_
    ext z
    apply Complex.ext <;> simp [dfBase_re, dfBase_im]; ring
  have hev : modReLUScalar 1 =ᶠ[𝓝 (1 : ℂ)] fun w ↦ w + (‖w‖⁻¹ : ℝ) • w := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have htri : (1 : ℝ) ≤ ‖w‖ + ‖w - 1‖ := by
      simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' (1 : ℂ) w
    have hw_pos : (1 / 2 : ℝ) < ‖w‖ := by linarith
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [modReLUScalar_eq_of_pos hw0 (by linarith), Complex.real_smul]
    have hnorm_c : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast
    rw [add_mul, one_mul, mul_div_cancel₀ w hnorm_c, div_eq_inv_mul]
  exact hsmul.congr_of_eventuallyEq hev

private lemma modReLUScalar_equivariant_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    modReLUScalar 1 z = rotCLM u (modReLUScalar 1 (rotCLM (star u) z)) := by
  let w := star u * z
  have hz : z = u * w := by
    dsimp only [w]
    rw [← mul_assoc, norm_unit_mul_star_self hu, one_mul]
  have hnorm_z : ‖z‖ = ‖w‖ := by
    rw [hz, norm_mul, hu, one_mul]
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; norm_num at hu
  change modReLUScalar 1 z = u * modReLUScalar 1 w
  by_cases hw0 : w = 0
  · have hz0 : z = 0 := by rw [hz, hw0, mul_zero]
    simp [hw0, hz0]
  · have hz0 : z ≠ 0 := by rw [hz]; exact mul_ne_zero hu0 hw0
    by_cases hwb : 0 ≤ ‖w‖ + 1
    · have hzb : 0 ≤ ‖z‖ + 1 := by rwa [hnorm_z]
      rw [modReLUScalar_eq_of_pos hz0 hzb, modReLUScalar_eq_of_pos hw0 hwb, hnorm_z, hz]
      ring
    · have hzb : ‖z‖ + 1 < 0 := by rw [hnorm_z]; exact not_le.mp hwb
      rw [modReLUScalar_eq_of_neg hzb, modReLUScalar_eq_of_neg (not_le.mp hwb), mul_zero]

private lemma hasFDerivAt_modReLUScalar_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    HasFDerivAt (modReLUScalar 1) (dfScalar u) u := by
  have h1 : rotCLM (star u) u = 1 := by
    rw [rotCLM_apply, star_mul_self_of_norm_eq_one hu]
  have hbase : HasFDerivAt (modReLUScalar 1) dfBase (rotCLM (star u) u) := by
    rw [h1]
    exact hasFDerivAt_modReLUScalar_at_one
  have hcomp := (rotCLM u).hasFDerivAt.comp u (hbase.comp u (rotCLM (star u)).hasFDerivAt)
  have heq : modReLUScalar 1 = fun z ↦ rotCLM u (modReLUScalar 1 (rotCLM (star u) z)) :=
    funext (modReLUScalar_equivariant_of_norm_eq_one hu)
  rw [heq]
  exact hcomp

/-- Real-linear diagonal lifting of `L : ℂ →L[ℝ] ℂ` to `EuclideanSpace ℂ (Fin 2)`. -/
private noncomputable def diagComplexCLM (L : ℂ →L[ℝ] ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  let e : EuclideanSpace ℂ (Fin 2) ≃L[ℝ] (Fin 2 → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin 2 ↦
        L.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i)).comp
      e.toContinuousLinearMap)

private lemma diagComplexCLM_apply (L : ℂ →L[ℝ] ℂ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagComplexCLM L v i = L (v i) := rfl

private lemma opNorm_diagComplexCLM (L : ℂ →L[ℝ] ℂ) : ‖diagComplexCLM L‖ = ‖L‖ := by
  refine le_antisymm ?_ ?_
  · refine (diagComplexCLM L).opNorm_le_bound (norm_nonneg L) fun v ↦ ?_
    have hsq : ‖diagComplexCLM L v‖ ^ 2 ≤ (‖L‖ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := L.le_opNorm (v i)
      rw [diagComplexCLM_apply]
      nlinarith [norm_nonneg (L (v i)), norm_nonneg (v i), norm_nonneg L]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg L) (norm_nonneg v))).mp hsq
  · refine L.opNorm_le_bound (norm_nonneg _) fun w ↦ ?_
    let v : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![w, 0]
    have hv : ‖v‖ = ‖w‖ := by
      have hsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]
      exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg w)).mp hsq
    have hLv : ‖diagComplexCLM L v‖ = ‖L w‖ := by
      have hsq : ‖diagComplexCLM L v‖ ^ 2 = ‖L w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : v 0 = w := rfl
        have h1 : v 1 = 0 := rfl
        simp [diagComplexCLM_apply, h0, h1]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hle := (diagComplexCLM L).le_opNorm v
    rwa [hLv, hv] at hle

private lemma clmProd_diagComplexCLM (L : ℕ → ℂ →L[ℝ] ℂ) (n : ℕ) :
    clmProd (fun k ↦ diagComplexCLM (L k)) n = diagComplexCLM (clmProd L n) := by
  induction n with
  | zero =>
    ext v i
    rfl
  | succ k ih =>
    rw [clmProd_succ, clmProd_succ, ih]
    ext v i
    rfl

private lemma hasFDerivAt_ceUnitaryRNN_step {s₀ : Fin 1 → ℂ} {z : EuclideanSpace ℂ (Fin 2)}
    {u : ℂ} (hu : ‖u‖ = 1) (hz : ∀ i : Fin 2, z i + s₀ 0 = u) :
    HasFDerivAt (ceUnitaryRNN.step s₀) (diagComplexCLM (dfScalar u)) z := by
  let e : EuclideanSpace ℂ (Fin 2) ≃L[ℝ] (Fin 2 → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)
  have hpi : HasFDerivAt (fun v : Fin 2 → ℂ ↦ fun i : Fin 2 ↦ modReLUScalar 1 (v i + s₀ 0))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        (dfScalar u).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i))
      (e z) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hshift : HasFDerivAt (fun v : Fin 2 → ℂ ↦ v i + s₀ 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i) (e z) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i).hasFDerivAt.add_const (s₀ 0)
    have hm : HasFDerivAt (modReLUScalar 1) (dfScalar u) (e z i + s₀ 0) := by
      have hi : e z i + s₀ 0 = u := hz i
      rw [hi]
      exact hasFDerivAt_modReLUScalar_of_norm_eq_one hu
    exact hm.comp (e z) hshift
  have hcomp := (e.symm.toContinuousLinearMap.hasFDerivAt.comp _ hpi).comp z
    e.toContinuousLinearMap.hasFDerivAt
  have heq : ceUnitaryRNN.step s₀ =
      fun w ↦ e.symm (fun i : Fin 2 ↦ modReLUScalar 1 (e w i + s₀ 0)) := by
    ext w i
    exact ceUnitaryRNN_step_apply s₀ w i
  rw [heq]
  exact hcomp

private noncomputable def ceCocycleGen : ℂ →L[ℝ] ℂ :=
  dfBase.comp (rotCLM (star ceOmega))

private lemma ceCocycleGen_re (z : ℂ) :
    (ceCocycleGen z).re = (3 * z.re + 4 * z.im) / 5 := by
  simp only [ceCocycleGen, ContinuousLinearMap.comp_apply, dfBase_re, rotCLM_apply,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, ceOmega_re, ceOmega_im]
  ring

private lemma ceCocycleGen_im (z : ℂ) :
    (ceCocycleGen z).im = (-8 * z.re + 6 * z.im) / 5 := by
  simp only [ceCocycleGen, ContinuousLinearMap.comp_apply, dfBase_im, rotCLM_apply,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, ceOmega_re, ceOmega_im]
  ring

private lemma clmProd_dfScalar_ceOmega (n : ℕ) :
    clmProd (fun k ↦ dfScalar (ceOmega ^ (k + 1))) n =
      (rotCLM (ceOmega ^ n)).comp (clmProd (fun _ ↦ ceCocycleGen) n) := by
  induction n with
  | zero =>
    simp [rotCLM_one]
  | succ k ih =>
    rw [clmProd_succ, clmProd_succ, ih]
    have hmid : (rotCLM (star (ceOmega ^ (k + 1)))).comp (rotCLM (ceOmega ^ k)) =
        rotCLM (star ceOmega) := by
      rw [rotCLM_comp]
      congr 1
      rw [star_pow, pow_succ', mul_assoc]
      have hcancel : (star ceOmega) ^ k * ceOmega ^ k = 1 := by
        rw [← mul_pow, star_ceOmega_mul_self, one_pow]
      rw [hcancel, mul_one]
    ext z
    simp only [dfScalar, ContinuousLinearMap.comp_apply]
    have hm := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L ((clmProd (fun _ ↦ ceCocycleGen) k) z)) hmid
    dsimp only [ContinuousLinearMap.comp_apply] at hm
    rw [hm]
    rfl

private def ceQuadForm (z : ℂ) : ℝ :=
  8 * z.re ^ 2 - 3 * z.re * z.im + 4 * z.im ^ 2

private lemma ceQuadForm_ceCocycleGen (z : ℂ) :
    ceQuadForm (ceCocycleGen z) = 2 * ceQuadForm z := by
  simp only [ceQuadForm, ceCocycleGen_re, ceCocycleGen_im]
  ring

private lemma ceQuadForm_bounds (z : ℂ) :
    (7 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ceQuadForm z ∧ ceQuadForm z ≤ 10 * ‖z‖ ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm, ceQuadForm]
  constructor
  · nlinarith [sq_nonneg (3 * z.re - z.im)]
  · nlinarith [sq_nonneg (2 * z.re + (3 / 2 : ℝ) * z.im), sq_nonneg z.im]

private lemma ceQuadForm_clmProd_ceCocycleGen (n : ℕ) (z : ℂ) :
    ceQuadForm (clmProd (fun _ ↦ ceCocycleGen) n z) = (2 : ℝ) ^ n * ceQuadForm z := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [clmProd_succ, ContinuousLinearMap.comp_apply, ceQuadForm_ceCocycleGen, ih, pow_succ']
    ring

private lemma norm_sq_clmProd_ceCocycleGen_bounds (n : ℕ) :
    (7 / 20 : ℝ) * (2 : ℝ) ^ n ≤ ‖clmProd (fun _ ↦ ceCocycleGen) n‖ ^ 2 ∧
    ‖clmProd (fun _ ↦ ceCocycleGen) n‖ ^ 2 ≤ (20 / 7 : ℝ) * (2 : ℝ) ^ n := by
  let M_n := clmProd (fun _ ↦ ceCocycleGen) n
  constructor
  · have h1 := (ceQuadForm_bounds (M_n 1)).2
    rw [ceQuadForm_clmProd_ceCocycleGen] at h1
    have hq1 : ceQuadForm 1 = 8 := by simp [ceQuadForm]
    rw [hq1] at h1
    have hle := M_n.le_opNorm (1 : ℂ)
    rw [norm_one, mul_one] at hle
    have hsq : ‖M_n 1‖ ^ 2 ≤ ‖M_n‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
    have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  · let B : ℝ := Real.sqrt ((20 / 7 : ℝ) * (2 : ℝ) ^ n)
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hle : ‖M_n‖ ≤ B := by
      refine M_n.opNorm_le_bound hB_nn fun z ↦ ?_
      have hlow := (ceQuadForm_bounds (M_n z)).1
      have hup := (ceQuadForm_bounds z).2
      rw [ceQuadForm_clmProd_ceCocycleGen] at hlow
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      have hsq : ‖M_n z‖ ^ 2 ≤ (B * ‖z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB_nn (norm_nonneg z))).mp hsq
    calc ‖M_n‖ ^ 2 ≤ B ^ 2 := sq_le_sq₀ (norm_nonneg _) hB_nn |>.mpr hle
      _ = (20 / 7 : ℝ) * (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)

private lemma hasTopLyapunovExpCLM_of_norm_sq_two_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : ℕ → E →L[ℝ] E}
    (hb : ∀ n : ℕ, (7 / 20 : ℝ) * (2 : ℝ) ^ n ≤ ‖clmProd J n‖ ^ 2 ∧
      ‖clmProd J n‖ ^ 2 ≤ (20 / 7 : ℝ) * (2 : ℝ) ^ n) :
    HasTopLyapunovExpCLM J (Real.log 2 / 2) := by
  have hpos : ∀ n : ℕ, 0 < ‖clmProd J n‖ := fun n ↦ by
    have hlow : (0 : ℝ) < (7 / 20 : ℝ) * (2 : ℝ) ^ n := by positivity
    have hsq := hlow.trans_le (hb n).1
    nlinarith [norm_nonneg (clmProd J n)]
  rw [hasTopLyapunovExpCLM_iff]
  refine ⟨Eventually.of_forall hpos, ?_⟩
  let low : ℕ → ℝ := fun n ↦ Real.log (7 / 20 : ℝ) / (2 * (n : ℝ)) + Real.log 2 / 2
  let high : ℕ → ℝ := fun n ↦ Real.log (20 / 7 : ℝ) / (2 * (n : ℝ)) + Real.log 2 / 2
  have hinv : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have hlow_lim : Tendsto low atTop (𝓝 (Real.log 2 / 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.log (7 / 20 : ℝ) * (2 * (n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (Real.log (7 / 20 : ℝ))
    simpa [low, div_eq_mul_inv] using h0.add_const (Real.log 2 / 2)
  have hhigh_lim : Tendsto high atTop (𝓝 (Real.log 2 / 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.log (20 / 7 : ℝ) * (2 * (n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (Real.log (20 / 7 : ℝ))
    simpa [high, div_eq_mul_inv] using h0.add_const (Real.log 2 / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog := Real.log_le_log (by positivity) (hb n).1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow 2 n,
      Real.log_pow ‖clmProd J n‖ 2, Nat.cast_ofNat] at hlog
    dsimp only [low]
    rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ hn_pos]
    have h1 :
        (Real.log (7 / 20 : ℝ) * 2 + 2 * (n : ℝ) * Real.log 2) / (2 * (n : ℝ) * 2) * (n : ℝ) =
          (Real.log (7 / 20 : ℝ) + (n : ℝ) * Real.log 2) / 2 := by
      field_simp [hn_pos.ne']
    rw [h1]
    linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog := Real.log_le_log (sq_pos_of_pos (hpos n)) (hb n).2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow 2 n,
      Real.log_pow ‖clmProd J n‖ 2, Nat.cast_ofNat] at hlog
    dsimp only [high]
    rw [div_add_div _ _ (by positivity) two_ne_zero, div_le_iff₀ hn_pos]
    have h1 :
        (Real.log (20 / 7 : ℝ) * 2 + 2 * (n : ℝ) * Real.log 2) / (2 * (n : ℝ) * 2) * (n : ℝ) =
          (Real.log (20 / 7 : ℝ) + (n : ℝ) * Real.log 2) / 2 := by
      field_simp [hn_pos.ne']
    rw [h1]
    linarith

/-- **Discrepancy #4 (`neurips_2022.tex` Proposition 2, lines
1369--1418)**:
on `ceUnitaryRNN : UnitaryRNN 1 2` (`W = 1 ∈ U(2)`, `V = !![1; 1]`, positive bias `b = (1, 1)`),
with `ω = (3 + 4i)/5` (`‖ω‖ = 1`), `z₀ = (2, 2)`, and bounded inputs `s_k = ω^(k+1) - 2 ω^k`:
1. `∀ i, 0 < ceUnitaryRNN.bias i` and `∀ k j, ‖s k j‖ ≤ 3`.
2. The orbit `z_k = seqOrbit (fun t ↦ ceUnitaryRNN.step (s t)) z₀ k` equals `(2 ω^k, 2 ω^k)` with
   constant bounded norm `‖z_k‖ = 2 √2`.
3. `z` is not asymptotically periodic (`¬ ∃ p ≥ 1, Tendsto (fun t ↦ ‖z (t + p) - z t‖) atTop
   (𝓝 0)`).
4. Along the entire orbit, `ceUnitaryRNN.step (s k)` is `ℝ`-Fréchet differentiable with step
   Jacobian norm `‖J_k‖ = 2 > 1` (refuting `‖D_t‖ = 1` in `neurips_2022.tex` line 1408).
5. The product Jacobians satisfy `(7 / 20) * 2^n ≤ ‖clmProd J n‖^2 ≤ (20 / 7) * 2^n`, yielding
   `HasTopLyapunovExpCLM J (Real.log 2 / 2)` with `0 < Real.log 2 / 2` (refuting `λ_max ≤ 0` in
   `neurips_2022.tex` line 1414) and `‖fderiv ℝ (fun w ↦ seqOrbit ... w n) z₀‖ → ∞`. -/
theorem erratum4_unitaryRNN_positive_bias_chaos :
    let ω : ℂ := (3 + 4 * Complex.I) / 5
    let z₀ : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm fun _ ↦ (2 : ℂ)
    let s : ℕ → Fin 1 → ℂ := fun k _ ↦ ω ^ (k + 1) - 2 * ω ^ k
    let z : ℕ → EuclideanSpace ℂ (Fin 2) := seqOrbit (fun t ↦ ceUnitaryRNN.step (s t)) z₀
    let J : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
      fun k ↦ fderiv ℝ (ceUnitaryRNN.step (s k)) (z k)
    (∀ i : Fin 2, 0 < ceUnitaryRNN.bias i) ∧
    (‖ω‖ = 1 ∧ ∀ k : ℕ, ∀ j : Fin 1, ‖s k j‖ ≤ 3) ∧
    (∀ k : ℕ, z k = (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun _ ↦ 2 * ω ^ k) ∧
      ‖z k‖ = 2 * Real.sqrt 2) ∧
    (¬ ∃ p ≥ 1, Tendsto (fun t ↦ ‖z (t + p) - z t‖) atTop (𝓝 0)) ∧
    (∀ k : ℕ, DifferentiableAt ℝ (ceUnitaryRNN.step (s k)) (z k) ∧ ‖J k‖ = 2) ∧
    (∀ n : ℕ, (7 / 20 : ℝ) * (2 : ℝ) ^ n ≤ ‖clmProd J n‖ ^ 2 ∧
      ‖clmProd J n‖ ^ 2 ≤ (20 / 7 : ℝ) * (2 : ℝ) ^ n) ∧
    (0 < Real.log 2 / 2 ∧ HasTopLyapunovExpCLM J (Real.log 2 / 2) ∧
      Tendsto (fun n : ℕ ↦ ‖fderiv ℝ (fun w ↦ seqOrbit (fun t ↦ ceUnitaryRNN.step (s t)) w n) z₀‖)
        atTop atTop) := by
  intro ω z₀ s z J
  have hω_eq : ω = ceOmega := rfl
  have hb_pos : ∀ i : Fin 2, 0 < ceUnitaryRNN.bias i := fun _ ↦ zero_lt_one
  have hs_bd : ∀ k : ℕ, ∀ j : Fin 1, ‖s k j‖ ≤ 3 := fun k _ ↦ by
    dsimp only [s]
    rw [hω_eq]
    calc ‖ceOmega ^ (k + 1) - 2 * ceOmega ^ k‖
        ≤ ‖ceOmega ^ (k + 1)‖ + ‖(2 : ℂ) * ceOmega ^ k‖ := norm_sub_le _ _
      _ = 1 + 2 * 1 := by
          rw [norm_ceOmega_pow, norm_mul, Complex.norm_ofNat, norm_ceOmega_pow]
      _ = 3 := by norm_num
  have horb : ∀ k : ℕ, z k = (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun _ ↦ 2 * ω ^ k) ∧
      ‖z k‖ = 2 * Real.sqrt 2 := fun k ↦ by
    have heq : z k = (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun _ ↦ 2 * ceOmega ^ k) :=
      ceUnitaryRNN_orbit_eq k
    refine ⟨heq, ?_⟩
    rw [heq, norm_symm_const_fin2, norm_mul, Complex.norm_ofNat, norm_ceOmega_pow, mul_one,
      mul_comm]
  have hnot_per : ¬ ∃ p ≥ 1, Tendsto (fun t ↦ ‖z (t + p) - z t‖) atTop (𝓝 0) := by
    rintro ⟨p, hp, htend⟩
    let c : ℝ := 2 * Real.sqrt 2 * ‖ceOmega ^ p - 1‖
    have hc_pos : 0 < c := by
      have hne : ceOmega ^ p - 1 ≠ 0 := sub_ne_zero.mpr (ceOmega_pow_ne_one hp)
      exact mul_pos (by positivity) (norm_pos_iff.mpr hne)
    have hconst : ∀ t : ℕ, ‖z (t + p) - z t‖ = c := fun t ↦ by
      have hdiff : z (t + p) - z t =
          (EuclideanSpace.equiv (Fin 2) ℂ).symm
            (fun _ : Fin 2 ↦ 2 * ceOmega ^ t * (ceOmega ^ p - 1)) := by
        rw [(horb (t + p)).1, (horb t).1]
        ext i
        simp only [PiLp.sub_apply, hω_eq, pow_add]
        change 2 * (ceOmega ^ t * ceOmega ^ p) - 2 * ceOmega ^ t =
          2 * ceOmega ^ t * (ceOmega ^ p - 1)
        ring
      rw [hdiff, norm_symm_const_fin2, norm_mul, norm_mul, Complex.norm_ofNat, norm_ceOmega_pow,
        mul_one]
      dsimp only [c]
      ring
    have hlim_c : Tendsto (fun t ↦ ‖z (t + p) - z t‖) atTop (𝓝 c) :=
      tendsto_const_nhds.congr fun t ↦ (hconst t).symm
    exact hc_pos.ne' (tendsto_nhds_unique hlim_c htend)
  have hfd : ∀ k : ℕ,
      HasFDerivAt (ceUnitaryRNN.step (s k)) (diagComplexCLM (dfScalar (ceOmega ^ (k + 1))))
        (z k) := fun k ↦ by
    refine hasFDerivAt_ceUnitaryRNN_step (norm_ceOmega_pow (k + 1)) fun i ↦ ?_
    rw [(horb k).1]
    change 2 * ceOmega ^ k + (ceOmega ^ (k + 1) - 2 * ceOmega ^ k) = ceOmega ^ (k + 1)
    ring
  have hJ_eq : ∀ k : ℕ, J k = diagComplexCLM (dfScalar (ceOmega ^ (k + 1))) :=
    fun k ↦ (hfd k).fderiv
  have hJ_step : ∀ k : ℕ, DifferentiableAt ℝ (ceUnitaryRNN.step (s k)) (z k) ∧ ‖J k‖ = 2 :=
    fun k ↦ ⟨(hfd k).differentiableAt, by
      rw [hJ_eq k, opNorm_diagComplexCLM, opNorm_dfScalar_of_norm_eq_one (norm_ceOmega_pow _)]⟩
  have hnorm_prod : ∀ n : ℕ, ‖clmProd J n‖ = ‖clmProd (fun _ ↦ ceCocycleGen) n‖ := fun n ↦ by
    have hfun : J = fun k ↦ diagComplexCLM (dfScalar (ceOmega ^ (k + 1))) := funext hJ_eq
    rw [hfun, clmProd_diagComplexCLM, opNorm_diagComplexCLM, clmProd_dfScalar_ceOmega,
      opNorm_rotCLM_comp_of_norm_eq_one (norm_ceOmega_pow n)]
  have hb_prod : ∀ n : ℕ,
      (7 / 20 : ℝ) * (2 : ℝ) ^ n ≤ ‖clmProd J n‖ ^ 2 ∧
      ‖clmProd J n‖ ^ 2 ≤ (20 / 7 : ℝ) * (2 : ℝ) ^ n := fun n ↦ by
    rw [hnorm_prod n]
    exact norm_sq_clmProd_ceCocycleGen_bounds n
  have hlyap : HasTopLyapunovExpCLM J (Real.log 2 / 2) :=
    hasTopLyapunovExpCLM_of_norm_sq_two_pow hb_prod
  have hlam_pos : 0 < Real.log 2 / 2 := half_pos (Real.log_pos one_lt_two)
  have hseq_fd : ∀ n : ℕ,
      fderiv ℝ (fun w ↦ seqOrbit (fun t ↦ ceUnitaryRNN.step (s t)) w n) z₀ = clmProd J n :=
    fun n ↦ (hasFDerivAt_seqOrbit (fun t ↦ ceUnitaryRNN.step (s t)) J z₀ n fun k _ ↦
      hJ_eq k ▸ hfd k).fderiv
  have hdiv : Tendsto (fun n : ℕ ↦
      ‖fderiv ℝ (fun w ↦ seqOrbit (fun t ↦ ceUnitaryRNN.step (s t)) w n) z₀‖) atTop atTop := by
    have h1 := hlyap.tendsto_norm_clmSubProd_atTop hlam_pos 0
    refine h1.congr fun n ↦ ?_
    rw [clmSubProd_zero, hseq_fd n]
  exact ⟨hb_pos, ⟨norm_ceOmega, hs_bd⟩, horb, hnot_per, hJ_step, hb_prod,
    ⟨hlam_pos, hlyap, hdiv⟩⟩

end Erratum4UnitaryRNN

/-! ### Section 3: Discrepancy #5 — Non-Strict Boundary in Sparse Loss Truncation (Appendix A.7) -/

section Erratum5LossTruncation

/-- Concrete 2D linear `StandardRNN 1 2` (`W = diag(2, 1)`, `B_in = 0`, `h = 0`, `act = id`)
showing that the non-strict boundary `t̃ := max {t' ∈ T : t' ≤ t}` in Appendix A.7
(`neurips_2022.tex` lines 2469--2476) drops the unforced history prior to a forced step `t ∈ T`. -/
noncomputable def ceTruncRNN : StandardRNN 1 2 where
  weight := Matrix.diagonal ![2, 1]
  inputWeight := 0
  bias := 0
  act := id

/-- Finite set of forcing indices `s ≤ t` belonging to `T` (the non-strict counterpart of
`forcedFinsetBelow T t`). -/
noncomputable def forcedFinsetLe (T : Set ℕ) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (t + 1)).filter (· ∈ T)

/-- Membership in `forcedFinsetLe T t` holds iff `s ≤ t` and `s ∈ T`. -/
@[simp]
lemma mem_forcedFinsetLe {T : Set ℕ} {t s : ℕ} :
    s ∈ forcedFinsetLe T t ↔ s ≤ t ∧ s ∈ T := by
  classical
  simp only [forcedFinsetLe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- Largest forcing index `s ∈ T` satisfying non-strict `s ≤ t` (`0` if none exists), matching the
0-based shift `t̃ - 1` of `t̃ := max {t' ∈ T : t' ≤ t}` in `neurips_2022.tex` line 2469. -/
noncomputable def maxForcedLe (T : Set ℕ) (t : ℕ) : ℕ :=
  if h : (forcedFinsetLe T t).Nonempty then (forcedFinsetLe T t).max' h else 0

/-- Unfolded definition of `maxForcedLe`. -/
lemma maxForcedLe_def (T : Set ℕ) (t : ℕ) :
    maxForcedLe T t =
      if h : (forcedFinsetLe T t).Nonempty then
        (forcedFinsetLe T t).max' h
      else 0 := by rfl

private lemma one_notMem_forcingSet_two : 1 ∉ forcingSet 2 := by
  rw [mem_forcingSet_iff]
  rintro ⟨n, hn⟩
  omega

private lemma lastForcedStrict_forcingSet_two_at_two :
    lastForcedStrict (forcingSet 2) 2 = 1 := by
  have h0 : 0 ∈ forcedFinsetBelow (forcingSet 2) 2 :=
    mem_forcedFinsetBelow.mpr ⟨by omega, zero_mem_forcingSet 2⟩
  have hne : (forcedFinsetBelow (forcingSet 2) 2).Nonempty := ⟨0, h0⟩
  have hmax : ∀ h : (forcedFinsetBelow (forcingSet 2) 2).Nonempty,
      (forcedFinsetBelow (forcingSet 2) 2).max' h = 0 := fun h ↦ by
    refine le_antisymm (Finset.max'_le _ _ _ fun s hs ↦ ?_) (Nat.zero_le _)
    rcases mem_forcedFinsetBelow.mp hs with ⟨hlt, hmem⟩
    by_contra hpos
    have hs1 : s = 1 := by omega
    subst hs1
    exact one_notMem_forcingSet_two hmem
  rw [lastForcedStrict_def]
  split_ifs
  rw [hmax hne]

private lemma maxForcedLe_forcingSet_two_at_one :
    maxForcedLe (forcingSet 2) 1 = 0 := by
  have h0 : 0 ∈ forcedFinsetLe (forcingSet 2) 1 :=
    mem_forcedFinsetLe.mpr ⟨by omega, zero_mem_forcingSet 2⟩
  have hne : (forcedFinsetLe (forcingSet 2) 1).Nonempty := ⟨0, h0⟩
  have hmax : ∀ h : (forcedFinsetLe (forcingSet 2) 1).Nonempty,
      (forcedFinsetLe (forcingSet 2) 1).max' h = 0 := fun h ↦ by
    refine le_antisymm (Finset.max'_le _ _ _ fun s hs ↦ ?_) (Nat.zero_le _)
    rcases mem_forcedFinsetLe.mp hs with ⟨hle, hmem⟩
    by_contra hpos
    have hs1 : s = 1 := by omega
    subst hs1
    exact one_notMem_forcingSet_two hmem
  rw [maxForcedLe_def]
  split_ifs
  exact hmax hne

private lemma maxForcedLe_forcingSet_two_at_two :
    maxForcedLe (forcingSet 2) 2 = 2 := by
  have h2 : 2 ∈ forcedFinsetLe (forcingSet 2) 2 :=
    mem_forcedFinsetLe.mpr ⟨le_rfl, mul_mem_forcingSet 1 2⟩
  have hne : (forcedFinsetLe (forcingSet 2) 2).Nonempty := ⟨2, h2⟩
  have hmax : ∀ h : (forcedFinsetLe (forcingSet 2) 2).Nonempty,
      (forcedFinsetLe (forcingSet 2) 2).max' h = 2 := fun h ↦
    le_antisymm (Finset.max'_le _ _ _ fun s hs ↦ (mem_forcedFinsetLe.mp hs).1)
      (Finset.le_max' _ 2 h2)
  rw [maxForcedLe_def]
  split_ifs
  exact hmax hne

private lemma ceTruncRNN_step_withWeightEntry (w : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (ceTruncRNN.withWeightEntry 0 0 w).step 0 z =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w * z 0, z 1] := by
  ext i
  rw [StandardRNN.step_apply, StandardRNN.preact_apply]
  simp only [StandardRNN.withWeightEntry_act, StandardRNN.withWeightEntry_inputWeight,
    StandardRNN.withWeightEntry_bias]
  have hact : ceTruncRNN.act = id := rfl
  have hin : ceTruncRNN.inputWeight = 0 := rfl
  have hbias : ceTruncRNN.bias = 0 := rfl
  rw [hact, hin, hbias]
  simp only [id_eq, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ceTruncRNN]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ceTruncRNN]

private lemma ceTruncRNN_sparseOrbit_first_three (w : ℝ) :
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d z ↦ (ceTruncRNN.withWeightEntry 0 0 d).step 0 z
    let zTilde : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let z₀ : EuclideanSpace ℝ (Fin 2) := zTilde 0
    sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 0 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] ∧
    sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 1 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w, 0] ∧
    sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 2 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w ^ 2, 0] := by
  intro F zTilde z₀
  have h0 : sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 0 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] := by simp [z₀, zTilde]
  have h1 : sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 1 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w, 0] := by
    rw [sparseForcedParamOrbit_succ, sparseForcedStep_of_mem _ _ (zero_mem_forcingSet 2)]
    dsimp only [F, zTilde]
    rw [ceTruncRNN_step_withWeightEntry]
    ext i; fin_cases i <;> simp
  have h2 : sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 2 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w ^ 2, 0] := by
    rw [sparseForcedParamOrbit_succ, h1, sparseForcedStep_of_notMem _ _ one_notMem_forcingSet_two]
    dsimp only [F]
    rw [ceTruncRNN_step_withWeightEntry]
    ext i; fin_cases i <;> simp [sq]
  exact ⟨h0, h1, h2⟩

private lemma mseStepLoss_one_zero_symm_fst (a : ℝ) :
    mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0]) = a ^ 2 := by
  rw [mseStepLoss_def, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (matrixRectCLM (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0])) 0 = a := by
    simp [matrixRectCLM_apply]
  have h1 : (matrixRectCLM (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0])) 1 = 0 := by
    simp [matrixRectCLM_apply]
  rw [h0, h1, Real.norm_eq_abs, sq_abs]
  norm_num

private lemma ceTruncRNN_hasFDerivAt_joint (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (ceTruncRNN.withWeightEntry 0 0 p.1).step 0 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
          (z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).coprod
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![2, 1])))
      (ceTruncRNN.weight 0 0, z) := by
  have hf := ceTruncRNN.hasFDerivAt_withWeightEntry (f' := fun _ ↦ 1) 0 0 0 z
    (fun i ↦ hasDerivAt_id (ceTruncRNN.preact 0 z i))
  have hjac : ceTruncRNN.jacobianMatrix (fun _ ↦ 1) 0 z = Matrix.diagonal ![2, 1] := by
    rw [StandardRNN.jacobianMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceTruncRNN]
  simpa only [mul_one, hjac] using hf

private lemma ceTruncRNN_hasFDerivAt_param (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : ℝ ↦ (ceTruncRNN.withWeightEntry 0 0 w).step 0 z)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (ceTruncRNN.weight 0 0) := by
  let w₀ := ceTruncRNN.weight 0 0
  have hpair : HasFDerivAt (fun w : ℝ ↦ (w, z))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) w₀ :=
    (hasFDerivAt_id w₀).prodMk (hasFDerivAt_const z w₀)
  refine ((ceTruncRNN_hasFDerivAt_joint z).comp w₀ hpair).congr_fderiv ?_
  ext d
  simp

private lemma ceTruncRNN_hasFDerivAt_state (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
        (ceTruncRNN.withWeightEntry 0 0 (ceTruncRNN.weight 0 0)).step 0 v)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![2, 1])) z := by
  let w₀ := ceTruncRNN.weight 0 0
  have hpair : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (w₀, v))
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) z :=
    (hasFDerivAt_const w₀ z).prodMk (hasFDerivAt_id z)
  refine ((ceTruncRNN_hasFDerivAt_joint z).comp z hpair).congr_fderiv ?_
  ext v
  simp

/-- **Discrepancy #5 (`neurips_2022.tex` Appendix A.7, lines
2469--2476)**:
on `ceTruncRNN : StandardRNN 1 2` (`W = diag(2, 1)`, `B_in = 0`, `h = 0`, `act = id`) under
periodic sparse forcing `τ = 2` (`forcingSet 2 = {0, 2, 4, ...}`, corresponding to 1-based
`forcingSetOne 2 = {1, 3, 5, ...}`) with full-rank readout `B = 1` and target `0`:
1. `2 ∈ forcingSet 2`, `3 ∈ forcingSetOne 2`, `lastForcedStrict (forcingSet 2) 2 = 1`, and
   `maxForcedLe (forcingSet 2) 2 = 2`.
2. At forced step `t = 2` (paper's `L_3`), the true derivative w.r.t. `w_{00}` at `w_{00} = 2` is
   `32` (matching the repaired `lastForcedStrict` formula `32`), whereas the non-strict `≤ 2`
   formula retains only the immediate term `DL 2 (Dθ 1) = 16 ≠ 32`.
3. Over `horizon = 3` (`t = 0, 1, 2`), the true cumulative `totalLoss` derivative is `36` (matching
   `hasFDerivAt_sparseForcedTotalLoss_truncated`), whereas summing with the non-strict `≤ t`
   boundary yields `20 ≠ 36`. -/
theorem erratum5_loss_truncation_nonstrict_mismatch :
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ w z ↦ (ceTruncRNN.withWeightEntry 0 0 w).step 0 z
    let zTilde : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let z₀ : EuclideanSpace ℝ (Fin 2) := zTilde 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w₀ : ℝ := ceTruncRNN.weight 0 0
    let z_orb : ℕ → EuclideanSpace ℝ (Fin 2) :=
      sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w₀
    let Dθ : ℕ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ fderiv ℝ (fun w ↦ sparseForcedStep F zTilde (forcingSet 2) k w (z_orb k)) w₀
    let Dz : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ fderiv ℝ (F k w₀) (z_orb k)
    let DL : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun t ↦ fderiv ℝ (mseStepLoss B 0) (z_orb t)
    (w₀ = 2 ∧ Function.Injective B.mulVec ∧ 2 ∈ forcingSet 2 ∧ 3 ∈ forcingSetOne 2) ∧
    (lastForcedStrict (forcingSet 2) 2 = 1 ∧ maxForcedLe (forcingSet 2) 2 = 2) ∧
    (deriv (fun w ↦ mseStepLoss B 0 (sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 2))
        w₀ = 32 ∧
      ((DL 2).comp (Dθ 1 +
        ∑ k ∈ Finset.Ico (lastForcedStrict (forcingSet 2) 2 - 1) 1,
          (clmSubProd Dz (k + 1) 2).comp (Dθ k))) 1 = 32 ∧
      (∑ k ∈ Finset.Ico (maxForcedLe (forcingSet 2) 2 - 1) 2,
        (DL 2).comp ((clmSubProd Dz (k + 1) 2).comp (Dθ k))) 1 = 16 ∧
      ((DL 2).comp (Dθ 1)) 1 = 16) ∧
    (deriv (fun w ↦ totalLoss (fun _ ↦ mseStepLoss B 0)
        (sparseForcedStep F zTilde (forcingSet 2)) z₀ w 3) w₀ = 36 ∧
      (∑ t ∈ Finset.Ico 1 3,
        (DL t).comp (Dθ (t - 1) +
          ∑ k ∈ Finset.Ico (lastForcedStrict (forcingSet 2) t - 1) (t - 1),
            (clmSubProd Dz (k + 1) t).comp (Dθ k))) 1 = 36 ∧
      (∑ t ∈ Finset.Ico 1 3,
        ∑ k ∈ Finset.Ico (maxForcedLe (forcingSet 2) t - 1) t,
          (DL t).comp ((clmSubProd Dz (k + 1) t).comp (Dθ k))) 1 = 20) := by
  intro F zTilde z₀ B w₀ z_orb Dθ Dz DL
  have hw₀ : w₀ = 2 := by simp [w₀, ceTruncRNN]
  have hB_inj : Function.Injective B.mulVec := fun u v huv ↦ by simpa [B] using huv
  have hstep2_loss : (fun w ↦ mseStepLoss B 0
      (sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 2)) = fun w ↦ w ^ 4 := by
    ext w
    rw [(ceTruncRNN_sparseOrbit_first_three w).2.2, mseStepLoss_one_zero_symm_fst]
    ring
  have hderiv_step2 : deriv (fun w ↦ mseStepLoss B 0
      (sparseForcedParamOrbit F zTilde (forcingSet 2) z₀ w 2)) w₀ = 32 := by
    rw [hstep2_loss, hw₀, (hasDerivAt_pow 4 (2 : ℝ)).deriv]
    norm_num
  have htot_loss : (fun w ↦ totalLoss (fun _ ↦ mseStepLoss B 0)
      (sparseForcedStep F zTilde (forcingSet 2)) z₀ w 3) = fun w ↦ 1 + w ^ 2 + w ^ 4 := by
    ext w
    simp only [totalLoss_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp_rw [← sparseForcedParamOrbit_def]
    have horb := ceTruncRNN_sparseOrbit_first_three w
    rw [horb.1, horb.2.1, horb.2.2, mseStepLoss_one_zero_symm_fst,
      mseStepLoss_one_zero_symm_fst, mseStepLoss_one_zero_symm_fst]
    ring
  have hderiv_tot : deriv (fun w ↦ totalLoss (fun _ ↦ mseStepLoss B 0)
      (sparseForcedStep F zTilde (forcingSet 2)) z₀ w 3) w₀ = 36 := by
    rw [htot_loss, hw₀]
    have hd := ((hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (2 : ℝ))).fun_add
      (hasDerivAt_pow 4 (2 : ℝ))
    rw [hd.deriv]
    norm_num
  have hdθ_mem : ∀ k : ℕ, k ∈ forcingSet 2 → Dθ k =
      ContinuousLinearMap.toSpanSingleton ℝ
        ((zTilde k 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := fun k hk ↦ by
    have heq : (fun w ↦ sparseForcedStep F zTilde (forcingSet 2) k w (z_orb k)) =
        fun w ↦ F k w (zTilde k) := funext fun w ↦ sparseForcedStep_of_mem _ _ hk w _
    dsimp only [Dθ]
    rw [heq]
    exact (ceTruncRNN_hasFDerivAt_param (zTilde k)).fderiv
  have hdθ_notMem : ∀ k : ℕ, k ∉ forcingSet 2 → Dθ k =
      ContinuousLinearMap.toSpanSingleton ℝ
        ((z_orb k 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := fun k hk ↦ by
    have heq : (fun w ↦ sparseForcedStep F zTilde (forcingSet 2) k w (z_orb k)) =
        fun w ↦ F k w (z_orb k) := funext fun w ↦ sparseForcedStep_of_notMem _ _ hk w _
    dsimp only [Dθ]
    rw [heq]
    exact (ceTruncRNN_hasFDerivAt_param (z_orb k)).fderiv
  have hDz_eq : ∀ k : ℕ, Dz k = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![2, 1]) :=
    fun k ↦ (ceTruncRNN_hasFDerivAt_state (z_orb k)).fderiv
  have htrunc_tot := hasFDerivAt_sparseForcedTotalLoss_truncated
    (fun _ ↦ mseStepLoss B 0) F zTilde (forcingSet 2) z₀ w₀ 3 Dθ Dz DL
    (fun k _ hk ↦ by rw [hdθ_mem k hk]; exact ceTruncRNN_hasFDerivAt_param (zTilde k))
    (fun k _ hk ↦ by
      rw [hdθ_notMem k hk, hDz_eq k]; exact ceTruncRNN_hasFDerivAt_joint (z_orb k))
    (fun t _ ↦ by
      have hm := hasFDerivAt_mseStepLoss B 0 (z_orb t)
      rwa [show DL t = _ from hm.fderiv])
  have htot_rep : (∑ t ∈ Finset.Ico 1 3,
      (DL t).comp (Dθ (t - 1) +
        ∑ k ∈ Finset.Ico (lastForcedStrict (forcingSet 2) t - 1) (t - 1),
          (clmSubProd Dz (k + 1) t).comp (Dθ k))) 1 = 36 := by
    have hd := htrunc_tot.hasDerivAt.deriv
    rw [hderiv_tot] at hd
    exact hd.symm
  have horb1_0 : z_orb 1 0 = 2 := by
    dsimp only [z_orb]
    rw [(ceTruncRNN_sparseOrbit_first_three w₀).2.1, hw₀]
    rfl
  have horb2_0 : z_orb 2 0 = 4 := by
    dsimp only [z_orb]
    rw [(ceTruncRNN_sparseOrbit_first_three w₀).2.2, hw₀]
    norm_num
  have hdθ0 : Dθ 0 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    have hz0 : zTilde 0 0 = 1 := rfl
    simp [hdθ_mem 0 (zero_mem_forcingSet 2), hz0]
  have hdθ1 : Dθ 1 1 = (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp [hdθ_notMem 1 one_notMem_forcingSet_two, horb1_0]
  have hDL_eval : ∀ t : ℕ, ∀ c : ℝ,
      DL t (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 2 * z_orb t 0 * c := by
    intro t c
    dsimp only [DL]
    rw [(hasFDerivAt_mseStepLoss B 0 (z_orb t)).fderiv]
    have hmB : ∀ v : EuclideanSpace ℝ (Fin 2), matrixRectCLM B v = v := fun v ↦ by
      ext i; simp [B, matrixRectCLM_apply]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hmB, sub_zero,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [EuclideanSpace.single]
    ring
  have hDL1_dθ0 : ((DL 1).comp (Dθ 0)) 1 = 4 := by
    change DL 1 (Dθ 0 1) = 4
    rw [hdθ0, ← one_smul ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)), hDL_eval 1 1, horb1_0]
    norm_num
  have hDL2_dθ1 : ((DL 2).comp (Dθ 1)) 1 = 16 := by
    change DL 2 (Dθ 1 1) = 16
    rw [hdθ1, hDL_eval 2 2, horb2_0]
    norm_num
  have hico01 : Finset.Ico 0 1 = {0} := rfl
  have hstep2_rep : ((DL 2).comp (Dθ 1 +
      ∑ k ∈ Finset.Ico (lastForcedStrict (forcingSet 2) 2 - 1) 1,
        (clmSubProd Dz (k + 1) 2).comp (Dθ k))) 1 = 32 := by
    rw [lastForcedStrict_forcingSet_two_at_two, Nat.sub_self, hico01, Finset.sum_singleton]
    have hsub : clmSubProd Dz 1 2 (Dθ 0 1) =
        (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [clmSubProd_succ_left Dz (by omega), clmSubProd_self, ContinuousLinearMap.id_comp,
        hdθ0, hDz_eq 1]
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    simp only [ContinuousLinearMap.comp_apply, add_apply]
    rw [hdθ1, hsub, ← add_smul, hDL_eval 2 (2 + 2), horb2_0]
    norm_num
  have hstep2_ns : (∑ k ∈ Finset.Ico (maxForcedLe (forcingSet 2) 2 - 1) 2,
      (DL 2).comp ((clmSubProd Dz (k + 1) 2).comp (Dθ k))) 1 = 16 := by
    rw [maxForcedLe_forcingSet_two_at_two]
    have hico12 : Finset.Ico 1 2 = {1} := rfl
    rw [show (2 - 1 : ℕ) = 1 from rfl, hico12, Finset.sum_singleton, clmSubProd_self,
      ContinuousLinearMap.id_comp]
    exact hDL2_dθ1
  have htot_ns : (∑ t ∈ Finset.Ico 1 3,
      ∑ k ∈ Finset.Ico (maxForcedLe (forcingSet 2) t - 1) t,
        (DL t).comp ((clmSubProd Dz (k + 1) t).comp (Dθ k))) 1 = 20 := by
    have hico13 : Finset.Ico 1 3 = {1, 2} := rfl
    rw [hico13, Finset.sum_pair (by decide), add_apply, hstep2_ns]
    rw [maxForcedLe_forcingSet_two_at_one, show (0 - 1 : ℕ) = 0 from rfl,
      hico01, Finset.sum_singleton, clmSubProd_self, ContinuousLinearMap.id_comp, hDL1_dθ0]
    norm_num
  exact ⟨⟨hw₀, hB_inj, mem_forcingSet_iff.mpr ⟨1, rfl⟩, mem_forcingSetOne_iff.mpr ⟨1, rfl⟩⟩,
    ⟨lastForcedStrict_forcingSet_two_at_two, maxForcedLe_forcingSet_two_at_two⟩,
    ⟨hderiv_step2, hstep2_rep, hstep2_ns, hDL2_dθ1⟩,
    ⟨hderiv_tot, htot_rep, htot_ns⟩⟩

end Erratum5LossTruncation

end Papers.arxiv_2110_07238
