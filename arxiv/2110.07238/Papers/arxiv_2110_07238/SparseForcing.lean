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

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2110_07238.DynamicalSystems

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Sparse Teacher Forcing, Observation Inversion, and Exact BPTT Loss Truncation

This module formalizes sparse teacher forcing, observation-model inversion, predictability-time
calibration, and exact gradient truncation from Section 4.1 and Appendix A.7 of Mikhaeil,
Monfared, and Durstewitz (`arXiv:2110.07238v3`):

- **Observation-model inversion (Eq. (15))**: normal-equation pseudo-inverse
  `normalEquationInverse B = (Bᵀ * B)⁻¹ * Bᵀ`, positive definiteness and invertibility of
  `Bᵀ * B` under full column rank (`Function.Injective B.mulVec`), exact left-inversion,
  normal equations, orthogonal decomposition, and least-squares optimality of
  `invertObservationVec`.
- **Sparse teacher forcing dynamics (Eq. (16))**: periodic forcing sets
  `forcingSet` (0-based step indices) and `forcingSetOne` (1-based indices), forced transition
  maps `sparseForcedStep`, trajectories `sparseForcedOrbit` and `sparseForcedParamOrbit`, and
  the pre-forcing MSE step loss `mseStepLoss` together with its exact Fréchet derivative.
- **Predictability-time calibration (Eq. (18))**: the doubling relation
  `Real.exp (predictabilityTime lam * lam) = 2` and the one-interval amplification bound
  `Real.exp (τ * lam) ≤ 2` for `τ ≤ predictabilityTime lam`.
- **Exact BPTT loss truncation (Appendix A.7)**: vanishing Jacobians at forced steps
  (Eq. (124)), subproduct annihilation across any forced step, single-step loss
  truncation (Eq. (125)), the exact general BPTT truncation identity (Discrepancy
  #5 repair: defining the preceding forced boundary using strict `< t` instead of `≤ t`, so that
  loss terms at a forced step `t ∈ T` retain their unforced history back to the preceding forcing
  time), exact cumulative loss gradient truncation, and uniform boundedness of BPTT tangents under
  periodic forcing.

## Main declarations

- `Papers.arxiv_2110_07238.normalEquationInverse`,
  `Papers.arxiv_2110_07238.invertObservation`,
  `Papers.arxiv_2110_07238.invertObservationVec`,
  `Papers.arxiv_2110_07238.norm_sq_invertObservationVec_le`:
  normal-equation pseudo-inverse and least-squares optimality.
- `Papers.arxiv_2110_07238.forcingSet`, `Papers.arxiv_2110_07238.forcingSetOne`,
  `Papers.arxiv_2110_07238.sparseForcedStep`,
  `Papers.arxiv_2110_07238.sparseForcedParamOrbit`,
  `Papers.arxiv_2110_07238.mseStepLoss`,
  `Papers.arxiv_2110_07238.hasFDerivAt_mseStepLoss`:
  sparse teacher forcing dynamics and pre-forcing MSE loss.
- `Papers.arxiv_2110_07238.exp_predictabilityTime_mul`,
  `Papers.arxiv_2110_07238.exp_mul_le_two_of_le_predictabilityTime`:
  predictability-time doubling identity and amplification bound.
- `Papers.arxiv_2110_07238.lastForcedStrict`,
  `Papers.arxiv_2110_07238.bpttTangent_eq_truncated_sum`,
  `Papers.arxiv_2110_07238.hasFDerivAt_sparseForcedTotalLoss_truncated`,
  `Papers.arxiv_2110_07238.norm_bpttTangent_le_of_periodic_forcing`,
  `Papers.arxiv_2110_07238.norm_bpttTangent_le_of_predictabilityTime`,
  `Papers.arxiv_2110_07238.norm_clmProd_le_two_mul_of_envelope_le_predictabilityTime`,
  `Papers.arxiv_2110_07238.HasTopLyapunovExpCLM.exists_envelope_and_predictabilityTime_bound`,
  `Papers.arxiv_2110_07238.norm_bpttTangent_le_of_predictabilityTime_blockBound`,
  `Papers.arxiv_2110_07238.norm_bpttTangent_le_of_subproductEnvelope_predictabilityTime`:
  repaired BPTT loss truncation and uniform/asymptotic-envelope gradient bounds.

## Source correspondence

- `neurips_2022.tex` Section 4.1 (Eq. (15),
  Eq. (16), Eq. (18), lines 658--725).
- `neurips_2022.tex` Appendix A.7 (Eq. (124),
  Eq. (125), lines 2456--2477).

## Formalization notes

Appendix A.7 defines `t̃ = max {t' ∈ T : t' ≤ t}`, which drops unforced history prior to a forced
step `t ∈ T` (`t > 1`); `lastForcedStrict` uses strict `t' < t`. See `README.md` and
`ErrataUnitaryAndTruncation.lean`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix Set Topology

/-! ### Observation-Model Inversion (Eq. (15)) -/

section ObservationInversion

open scoped ComplexOrder RealInnerProductSpace

/-- Normal-equation left pseudo-inverse `(Bᵀ * B)⁻¹ * Bᵀ` of a rectangular observation matrix
`B : Matrix (Fin N) (Fin M) ℝ`. -/
noncomputable def normalEquationInverse {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  (Bᵀ * B)⁻¹ * Bᵀ

lemma normalEquationInverse_def {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ) :
    normalEquationInverse B = (Bᵀ * B)⁻¹ * Bᵀ := by rfl

/-- Observation-space inversion map `x ↦ ((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ x` on `Fin N → ℝ`. -/
noncomputable def invertObservation {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (x : Fin N → ℝ) : Fin M → ℝ :=
  (normalEquationInverse B).mulVec x

lemma invertObservation_def {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ) (x : Fin N → ℝ) :
    invertObservation B x = (normalEquationInverse B).mulVec x := by rfl

@[simp, grind =]
lemma invertObservation_apply {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ) (x : Fin N → ℝ)
    (i : Fin M) :
    invertObservation B x i = ((normalEquationInverse B).mulVec x) i := by rfl

/-- Euclidean-space wrapper `invertObservationVec` mapping `EuclideanSpace ℝ (Fin N)` to
`EuclideanSpace ℝ (Fin M)` via `normalEquationInverse B`. -/
noncomputable def invertObservationVec {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  (EuclideanSpace.equiv (Fin M) ℝ).symm (invertObservation B x.ofLp)

lemma invertObservationVec_def {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    invertObservationVec B x =
      (EuclideanSpace.equiv (Fin M) ℝ).symm (invertObservation B x.ofLp) := by rfl

lemma invertObservationVec_eq_matrixRectCLM {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    invertObservationVec B x = matrixRectCLM (normalEquationInverse B) x := by
  rw [invertObservationVec_def, invertObservation_def, matrixRectCLM_apply]

/-- When `B.mulVec` is injective (full column rank), `Bᵀ * B` is positive definite. -/
theorem posDef_transpose_mul_self {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) : (Bᵀ * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self B hB

/-- When `B.mulVec` is injective, `Bᵀ * B` is a unit in `Matrix (Fin M) (Fin M) ℝ`. -/
theorem isUnit_transpose_mul_self {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) : IsUnit (Bᵀ * B) :=
  (posDef_transpose_mul_self B hB).isUnit

/-- When `B.mulVec` is injective, `0 < (Bᵀ * B).det` (so `(Bᵀ * B).det ≠ 0`). -/
theorem det_transpose_mul_self_pos {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) : 0 < (Bᵀ * B).det :=
  (posDef_transpose_mul_self B hB).det_pos

/-- Left-inverse identity `((Bᵀ * B)⁻¹ * Bᵀ) * B = 1` under full column rank. -/
theorem normalEquationInverse_mul_self {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) : normalEquationInverse B * B = 1 := by
  rw [normalEquationInverse_def, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ (det_transpose_mul_self_pos B hB).ne')

/-- Exact reconstruction `invertObservation B (B *ᵥ z) = z` under full column rank. -/
theorem invertObservation_mulVec {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) (z : Fin M → ℝ) :
    invertObservation B (B.mulVec z) = z := by
  rw [invertObservation_def, Matrix.mulVec_mulVec, normalEquationInverse_mul_self B hB,
    Matrix.one_mulVec]

/-- Exact Euclidean reconstruction `invertObservationVec B (matrixRectCLM B z) = z` under full
column rank. -/
theorem invertObservationVec_matrixRectCLM {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) (z : EuclideanSpace ℝ (Fin M)) :
    invertObservationVec B (matrixRectCLM B z) = z := by
  rw [invertObservationVec_def, matrixRectCLM_apply]
  exact congrArg (EuclideanSpace.equiv (Fin M) ℝ).symm (invertObservation_mulVec B hB z.ofLp)

/-- Normal equations `Bᵀ *ᵥ (B *ᵥ (invertObservation B x) - x) = 0` under full column rank. -/
theorem transpose_mulVec_sub_invertObservation {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) (x : Fin N → ℝ) :
    Bᵀ.mulVec (B.mulVec (invertObservation B x) - x) = 0 := by
  have hmul : (Bᵀ * B) * normalEquationInverse B = Bᵀ := by
    rw [normalEquationInverse_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (det_transpose_mul_self_pos B hB).ne'),
      Matrix.one_mul]
  rw [Matrix.mulVec_sub, invertObservation_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hmul, sub_self]

/-- Adjoint identity `⟪matrixRectCLM B w, y⟫ = ⟪w, symm (Bᵀ *ᵥ y)⟫` in Euclidean space. -/
lemma inner_matrixRectCLM_left {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin N)) :
    ⟪matrixRectCLM B w, y⟫ =
      ⟪w, (EuclideanSpace.equiv (Fin M) ℝ).symm (Bᵀ.mulVec y.ofLp)⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matrixRectCLM_apply]
  change y.ofLp ⬝ᵥ B.mulVec w.ofLp = Bᵀ.mulVec y.ofLp ⬝ᵥ w.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Orthogonality of the observation residual `B z̃ - x` to the range of `B`. -/
theorem inner_matrixRectCLM_residual_eq_zero {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) (x : EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin M)) :
    ⟪matrixRectCLM B w, matrixRectCLM B (invertObservationVec B x) - x⟫ = 0 := by
  rw [inner_matrixRectCLM_left]
  have hnorm : Bᵀ.mulVec (matrixRectCLM B (invertObservationVec B x) - x).ofLp = 0 := by
    change Bᵀ.mulVec (B.mulVec (invertObservation B x.ofLp) - x.ofLp) = 0
    exact transpose_mulVec_sub_invertObservation B hB x.ofLp
  have hzero : (EuclideanSpace.equiv (Fin M) ℝ).symm
      (Bᵀ.mulVec (matrixRectCLM B (invertObservationVec B x) - x).ofLp) = 0 := by
    rw [hnorm]; rfl
  rw [hzero, inner_zero_right]

/-- Pythagorean decomposition of the squared observation error around
`invertObservationVec B x`. -/
theorem norm_sq_sub_eq_add_invertObservationVec {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) (x : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin M)) :
    ‖matrixRectCLM B z - x‖ ^ 2 =
      ‖matrixRectCLM B (z - invertObservationVec B x)‖ ^ 2 +
        ‖matrixRectCLM B (invertObservationVec B x) - x‖ ^ 2 := by
  have hsplit : matrixRectCLM B z - x =
      matrixRectCLM B (z - invertObservationVec B x) +
        (matrixRectCLM B (invertObservationVec B x) - x) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [hsplit, norm_add_sq_real, inner_matrixRectCLM_residual_eq_zero B hB x]
  ring

/-- Least-squares optimality: `invertObservationVec B x` minimizes `‖matrixRectCLM B z - x‖ ^ 2`
over all `z : EuclideanSpace ℝ (Fin M)`. -/
theorem norm_sq_invertObservationVec_le {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) (x : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin M)) :
    ‖matrixRectCLM B (invertObservationVec B x) - x‖ ^ 2 ≤ ‖matrixRectCLM B z - x‖ ^ 2 := by
  rw [norm_sq_sub_eq_add_invertObservationVec B hB x z]
  exact le_add_of_nonneg_left (sq_nonneg _)

end ObservationInversion

/-! ### Sparse Teacher Forcing Dynamics (Eq. (16)) and MSE Step Loss -/

section SparseForcingDynamics

/-- Zero-based periodic forcing index set `{t : ℕ | ∃ n : ℕ, t = n * τ}` (`t = 0` corresponds
to the first latent state `z₁` in 1-based indexing). -/
def forcingSet (τ : ℕ) : Set ℕ := {t : ℕ | ∃ n : ℕ, t = n * τ}

lemma forcingSet_def (τ : ℕ) : forcingSet τ = {t : ℕ | ∃ n : ℕ, t = n * τ} := by rfl

@[simp, grind =]
lemma mem_forcingSet_iff {τ t : ℕ} : t ∈ forcingSet τ ↔ ∃ n : ℕ, t = n * τ := Iff.rfl

/-- One-based periodic forcing time set `\mathcal{T} = {n * τ + 1 | n : ℕ}` from
Eq. (16). -/
def forcingSetOne (τ : ℕ) : Set ℕ := {t : ℕ | ∃ n : ℕ, t = n * τ + 1}

lemma forcingSetOne_def (τ : ℕ) : forcingSetOne τ = {t : ℕ | ∃ n : ℕ, t = n * τ + 1} := by rfl

@[simp, grind =]
lemma mem_forcingSetOne_iff {τ t : ℕ} : t ∈ forcingSetOne τ ↔ ∃ n : ℕ, t = n * τ + 1 := Iff.rfl

lemma zero_mem_forcingSet (τ : ℕ) : 0 ∈ forcingSet τ := ⟨0, (zero_mul τ).symm⟩

lemma mul_mem_forcingSet (n τ : ℕ) : n * τ ∈ forcingSet τ := ⟨n, rfl⟩

lemma mem_forcingSet_iff_dvd {τ t : ℕ} : t ∈ forcingSet τ ↔ τ ∣ t := by
  simp [mem_forcingSet_iff, dvd_iff_exists_eq_mul_left]

/-- Equivalence between 1-based forcing membership `t ∈ forcingSetOne τ` and 0-based forcing
membership `t - 1 ∈ forcingSet τ` for `1 ≤ t`. -/
theorem mem_forcingSetOne_iff_sub_one {τ t : ℕ} (ht : 1 ≤ t) :
    t ∈ forcingSetOne τ ↔ t - 1 ∈ forcingSet τ := by
  simp only [mem_forcingSetOne_iff, mem_forcingSet_iff]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n, by omega⟩, fun ⟨n, h⟩ ↦ ⟨n, by omega⟩⟩

/-- Shift equivalence `t + 1 ∈ forcingSetOne τ ↔ t ∈ forcingSet τ`. -/
theorem succ_mem_forcingSetOne_iff {τ t : ℕ} :
    t + 1 ∈ forcingSetOne τ ↔ t ∈ forcingSet τ :=
  mem_forcingSetOne_iff_sub_one (Nat.le_add_left 1 t)

/-- Sparse teacher-forced non-autonomous transition map: at steps `k ∈ T`, the evolving state
`z` is replaced by `zTilde k`. -/
noncomputable def sparseForcedSeqStep {E : Type*} (F : ℕ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (k : ℕ) (z : E) : E := by
  classical
  exact if k ∈ T then F k (zTilde k) else F k z

lemma sparseForcedSeqStep_def {E : Type*} (F : ℕ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (k : ℕ) (z : E) :
    sparseForcedSeqStep F zTilde T k z =
      @ite E (k ∈ T) (Classical.propDecidable _) (F k (zTilde k)) (F k z) := by rfl

@[simp, grind =]
lemma sparseForcedSeqStep_of_mem {E : Type*} (F : ℕ → E → E) (zTilde : ℕ → E)
    {T : Set ℕ} {k : ℕ} (hk : k ∈ T) (z : E) :
    sparseForcedSeqStep F zTilde T k z = F k (zTilde k) := by
  rw [sparseForcedSeqStep_def]; split_ifs; rfl

@[simp, grind =]
lemma sparseForcedSeqStep_of_notMem {E : Type*} (F : ℕ → E → E) (zTilde : ℕ → E)
    {T : Set ℕ} {k : ℕ} (hk : k ∉ T) (z : E) :
    sparseForcedSeqStep F zTilde T k z = F k z := by
  rw [sparseForcedSeqStep_def]; split_ifs; rfl

/-- Sparse teacher-forced trajectory `sparseForcedOrbit` generated by `seqOrbit`. -/
noncomputable def sparseForcedOrbit {E : Type*} (F : ℕ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (z₀ : E) : ℕ → E :=
  seqOrbit (sparseForcedSeqStep F zTilde T) z₀

lemma sparseForcedOrbit_def {E : Type*} (F : ℕ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (z₀ : E) :
    sparseForcedOrbit F zTilde T z₀ = seqOrbit (sparseForcedSeqStep F zTilde T) z₀ := by rfl

@[simp, grind =]
lemma sparseForcedOrbit_zero {E : Type*} (F : ℕ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (z₀ : E) : sparseForcedOrbit F zTilde T z₀ 0 = z₀ := seqOrbit_zero _ _

@[simp, grind =]
lemma sparseForcedOrbit_succ {E : Type*} (F : ℕ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (z₀ : E) (k : ℕ) :
    sparseForcedOrbit F zTilde T z₀ (k + 1) =
      sparseForcedSeqStep F zTilde T k (sparseForcedOrbit F zTilde T z₀ k) := seqOrbit_succ _ _ _

/-- Sparse teacher-forced parameterized step map from Eq. (16): at forced steps
`k ∈ T`, the step evaluates `F k θ (zTilde k)` instead of `F k θ z`. -/
noncomputable def sparseForcedStep {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (k : ℕ) (θ : Θ) (z : E) : E := by
  classical
  exact if k ∈ T then F k θ (zTilde k) else F k θ z

lemma sparseForcedStep_def {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (k : ℕ) (θ : Θ) (z : E) :
    sparseForcedStep F zTilde T k θ z =
      @ite E (k ∈ T) (Classical.propDecidable _) (F k θ (zTilde k)) (F k θ z) := by rfl

@[simp, grind =]
lemma sparseForcedStep_of_mem {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    {T : Set ℕ} {k : ℕ} (hk : k ∈ T) (θ : Θ) (z : E) :
    sparseForcedStep F zTilde T k θ z = F k θ (zTilde k) := by
  rw [sparseForcedStep_def]; split_ifs; rfl

@[simp, grind =]
lemma sparseForcedStep_of_notMem {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    {T : Set ℕ} {k : ℕ} (hk : k ∉ T) (θ : Θ) (z : E) :
    sparseForcedStep F zTilde T k θ z = F k θ z := by
  rw [sparseForcedStep_def]; split_ifs; rfl

/-- Parameterized trajectory `sparseForcedParamOrbit` under sparse teacher forcing. -/
noncomputable def sparseForcedParamOrbit {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (z₀ : E) (θ : Θ) : ℕ → E :=
  paramOrbit (sparseForcedStep F zTilde T) z₀ θ

lemma sparseForcedParamOrbit_def {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (z₀ : E) (θ : Θ) :
    sparseForcedParamOrbit F zTilde T z₀ θ =
      paramOrbit (sparseForcedStep F zTilde T) z₀ θ := by rfl

@[simp, grind =]
lemma sparseForcedParamOrbit_zero {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (z₀ : E) (θ : Θ) :
    sparseForcedParamOrbit F zTilde T z₀ θ 0 = z₀ := paramOrbit_zero _ _ _

@[simp, grind =]
lemma sparseForcedParamOrbit_succ {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    (T : Set ℕ) (z₀ : E) (θ : Θ) (k : ℕ) :
    sparseForcedParamOrbit F zTilde T z₀ θ (k + 1) =
      sparseForcedStep F zTilde T k θ (sparseForcedParamOrbit F zTilde T z₀ θ k) :=
  paramOrbit_succ _ _ _ _

/-- Pre-forcing mean-squared observation loss `L_t(z) = ‖x - B z‖ ^ 2` at a single time step. -/
noncomputable def mseStepLoss {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ‖x - matrixRectCLM B z‖ ^ 2

lemma mseStepLoss_def {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin M)) :
    mseStepLoss B x z = ‖x - matrixRectCLM B z‖ ^ 2 := by rfl

lemma mseStepLoss_nonneg {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin M)) :
    0 ≤ mseStepLoss B x z := sq_nonneg _

/-- Exact Fréchet derivative of `mseStepLoss B x` at `z`:
`v ↦ 2 * ⟪matrixRectCLM B z - x, matrixRectCLM B v⟫`. -/
theorem hasFDerivAt_mseStepLoss {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin M)) :
    HasFDerivAt (mseStepLoss B x)
      (2 • (innerSL ℝ (matrixRectCLM B z - x)).comp (matrixRectCLM B)) z := by
  have heq : mseStepLoss B x = fun w ↦ ‖matrixRectCLM B w - x‖ ^ 2 := by
    ext w
    rw [mseStepLoss_def, norm_sub_rev]
  rw [heq]
  exact ((matrixRectCLM B).hasFDerivAt.sub_const x).norm_sq

/-- `invertObservationVec B x` is a critical point of `mseStepLoss B x` under full column rank. -/
theorem fderiv_mseStepLoss_invertObservationVec {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ)
    (hB : Function.Injective B.mulVec) (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (mseStepLoss B x) (invertObservationVec B x) = 0 := by
  rw [(hasFDerivAt_mseStepLoss B x (invertObservationVec B x)).fderiv]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply, nsmul_eq_mul,
    Nat.cast_ofNat, zero_apply]
  rw [real_inner_comm, inner_matrixRectCLM_residual_eq_zero B hB x v, mul_zero]

end SparseForcingDynamics

/-! ### Predictability-Time Calibration (Eq. (18)) -/

section PredictabilityCalibration

/-- Doubling identity `exp (predictabilityTime lam * lam) = 2` for `lam ≠ 0`
(Eq. (18)). -/
theorem exp_predictabilityTime_mul {lam : ℝ} (hlam : lam ≠ 0) :
    Real.exp (predictabilityTime lam * lam) = 2 := by
  rw [predictabilityTime_def, div_mul_cancel₀ _ hlam, Real.exp_log (by norm_num)]

/-- One-interval exponential amplification bound: whenever `0 < lam` and
`τ ≤ predictabilityTime lam`, `exp (τ * lam) ≤ 2`. -/
theorem exp_mul_le_two_of_le_predictabilityTime {lam τ : ℝ} (hlam : 0 < lam)
    (hτ : τ ≤ predictabilityTime lam) :
    Real.exp (τ * lam) ≤ 2 := by
  calc
    Real.exp (τ * lam) ≤ Real.exp (predictabilityTime lam * lam) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτ hlam.le)
    _ = 2 := exp_predictabilityTime_mul hlam.ne'

end PredictabilityCalibration

/-! ### Exact BPTT Loss Truncation (Appendix A.7) -/

section LossTruncation

/-- At any forced time `t ∈ T`, `sparseForcedStep F zTilde T t θ` is constant in `z`. -/
theorem sparseForcedStep_eq_const_of_mem {Θ E : Type*} (F : ℕ → Θ → E → E) (zTilde : ℕ → E)
    {T : Set ℕ} {t : ℕ} (ht : t ∈ T) (θ : Θ) :
    sparseForcedStep F zTilde T t θ = fun _ ↦ F t θ (zTilde t) := by
  ext z
  exact sparseForcedStep_of_mem F zTilde ht θ z

/-- Vanishing state Jacobian Eq. (124): at any forced time `t ∈ T`, the sparse
forced step map has zero Fréchet derivative with respect to `z`. -/
theorem hasFDerivAt_sparseForcedStep_of_mem {Θ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → Θ → E → E) (zTilde : ℕ → E) {T : Set ℕ} {t : ℕ} (ht : t ∈ T) (θ : Θ) (z : E) :
    HasFDerivAt (sparseForcedStep F zTilde T t θ) (0 : E →L[ℝ] E) z := by
  rw [sparseForcedStep_eq_const_of_mem F zTilde ht θ]
  exact hasFDerivAt_const (F t θ (zTilde t)) z

/-- Vanishing `fderiv` at any forced step `t ∈ T`. -/
theorem fderiv_sparseForcedStep_of_mem {Θ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → Θ → E → E) (zTilde : ℕ → E) {T : Set ℕ} {t : ℕ} (ht : t ∈ T) (θ : Θ) (z : E) :
    fderiv ℝ (sparseForcedStep F zTilde T t θ) z = 0 :=
  (hasFDerivAt_sparseForcedStep_of_mem F zTilde ht θ z).fderiv

/-- Joint `(θ, z)` Fréchet derivative of `sparseForcedStep` at a forced step `t ∈ T`, showing
that the state component `Dz t` vanishes (`0 : E →L[ℝ] E`). -/
theorem hasFDerivAt_sparseForcedStep_prod_of_mem {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → Θ → E → E) (zTilde : ℕ → E) {T : Set ℕ} {t : ℕ} (ht : t ∈ T)
    {θ : Θ} {Dθ : Θ →L[ℝ] E}
    (hθ : HasFDerivAt (fun θ' ↦ F t θ' (zTilde t)) Dθ θ) (z : E) :
    HasFDerivAt (fun p : Θ × E ↦ sparseForcedStep F zTilde T t p.1 p.2)
      (Dθ.coprod (0 : E →L[ℝ] E)) (θ, z) := by
  have heq : (fun p : Θ × E ↦ sparseForcedStep F zTilde T t p.1 p.2) =
      fun p ↦ F t p.1 (zTilde t) := by
    ext p
    exact sparseForcedStep_of_mem F zTilde ht p.1 p.2
  rw [heq]
  have hcomp := hθ.comp (θ, z) (hasFDerivAt_fst (𝕜 := ℝ) (E := Θ) (F := E))
  have hmap : Dθ.comp (ContinuousLinearMap.fst ℝ Θ E) = Dθ.coprod (0 : E →L[ℝ] E) := by
    ext <;> simp
  rwa [hmap] at hcomp

private lemma clmSubProd_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J₁ J₂ : ℕ → E →L[ℝ] E} {r t : ℕ} (h : ∀ s ∈ Finset.Ico r t, J₁ s = J₂ s) :
    clmSubProd J₁ r t = clmSubProd J₂ r t := by
  rw [clmSubProd_def, clmSubProd_def]
  have hgen : ∀ n, n ≤ t - r →
      clmProd (fun k ↦ J₁ (r + k)) n = clmProd (fun k ↦ J₂ (r + k)) n := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [clmProd_succ, clmProd_succ, ih (Nat.le_of_succ_le hn),
        h (r + m) (Finset.mem_Ico.mpr ⟨Nat.le_add_right r m, by omega⟩)]
  exact hgen (t - r) le_rfl

/-- Subproduct annihilation: if `Dz s = 0` for some `s ∈ Finset.Ico k n`, then the ordered
Jacobian product `clmSubProd Dz k n` vanishes. -/
theorem clmSubProd_eq_zero_of_exists_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dz : ℕ → E →L[ℝ] E) {k n : ℕ} (h : ∃ s ∈ Finset.Ico k n, Dz s = 0) :
    clmSubProd Dz k n = 0 := by
  rcases h with ⟨s, hs, hDz⟩
  rw [Finset.mem_Ico] at hs
  rw [clmSubProd_comp Dz hs.1 hs.2.le, clmSubProd_succ_left Dz hs.2, hDz,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]

/-- Single-step BPTT tangent truncation Eq. (125): when `Dz t = 0`, all
history prior to step `t` is annihilated, leaving only `bpttTangent Dθ Dz (t + 1) = Dθ t`. -/
theorem bpttTangent_succ_of_eq_zero {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) {t : ℕ} (hDz : Dz t = 0) :
    bpttTangent Dθ Dz (t + 1) = Dθ t := by
  rw [bpttTangent_succ, hDz, ContinuousLinearMap.zero_comp, add_zero]

/-- Single-step loss gradient truncation Eq. (125) immediately after a forced
step (`Dz t = 0`). -/
theorem lossGrad_succ_of_eq_zero {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (DL : E →L[ℝ] ℝ) {t : ℕ} (hDz : Dz t = 0) :
    DL.comp (bpttTangent Dθ Dz (t + 1)) = DL.comp (Dθ t) := by
  rw [bpttTangent_succ_of_eq_zero Dθ Dz hDz]

/-- Finite set of forcing times `s < t` belonging to `T`. -/
noncomputable def forcedFinsetBelow (T : Set ℕ) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter (· ∈ T)

@[simp]
lemma mem_forcedFinsetBelow {T : Set ℕ} {t s : ℕ} :
    s ∈ forcedFinsetBelow T t ↔ s < t ∧ s ∈ T := by
  classical
  simp [forcedFinsetBelow, Finset.mem_filter, Finset.mem_range]

@[simp]
lemma forcedFinsetBelow_zero (T : Set ℕ) : forcedFinsetBelow T 0 = ∅ := by
  ext s; simp

/-- Strict preceding forcing boundary `lastForcedStrict T t`: equal to `0` if no `s ∈ T`
satisfies `s < t`, and equal to `s_max + 1` where `s_max = max {s ∈ T | s < t}` otherwise.
Using strict `< t` (rather than `≤ t` in `neurips_2022.tex` Appendix A.7) ensures that at a forced
step `t ∈ T` (`t ≥ 1`), the unforced history prior to `t` back to the preceding forced step is
preserved. -/
noncomputable def lastForcedStrict (T : Set ℕ) (t : ℕ) : ℕ :=
  if h : (forcedFinsetBelow T t).Nonempty then (forcedFinsetBelow T t).max' h + 1 else 0

lemma lastForcedStrict_def (T : Set ℕ) (t : ℕ) :
    lastForcedStrict T t =
      if h : (forcedFinsetBelow T t).Nonempty then
        (forcedFinsetBelow T t).max' h + 1
      else 0 := by rfl

@[simp]
lemma lastForcedStrict_zero (T : Set ℕ) : lastForcedStrict T 0 = 0 := by
  simp [lastForcedStrict_def]

theorem lastForcedStrict_le (T : Set ℕ) (t : ℕ) : lastForcedStrict T t ≤ t := by
  rw [lastForcedStrict_def]
  split_ifs with h
  · exact Nat.succ_le_of_lt (mem_forcedFinsetBelow.mp (Finset.max'_mem _ h)).1
  · exact Nat.zero_le t

theorem lastForcedStrict_eq_zero_iff {T : Set ℕ} {t : ℕ} :
    lastForcedStrict T t = 0 ↔ ∀ s < t, s ∉ T := by
  rw [lastForcedStrict_def]
  split_ifs with h
  · refine ⟨fun h0 ↦ h0.elim, fun hnone ↦ ?_⟩
    rcases h with ⟨s, hs⟩
    rw [mem_forcedFinsetBelow] at hs
    exact absurd hs.2 (hnone s hs.1)
  · exact ⟨fun _ s hs hm ↦ h ⟨s, mem_forcedFinsetBelow.mpr ⟨hs, hm⟩⟩, fun _ ↦ rfl⟩

theorem lastForcedStrict_pos_iff {T : Set ℕ} {t : ℕ} :
    0 < lastForcedStrict T t ↔ ∃ s < t, s ∈ T := by
  rw [Nat.pos_iff_ne_zero, ne_eq, lastForcedStrict_eq_zero_iff]
  push Not
  rfl

/-- Every index `u` in the unforced segment `[lastForcedStrict T t, t)` lies outside `T`. -/
theorem notMem_of_lastForcedStrict_le {T : Set ℕ} {t u : ℕ}
    (hle : lastForcedStrict T t ≤ u) (hlt : u < t) : u ∉ T := by
  intro hu
  have hne : (forcedFinsetBelow T t).Nonempty := ⟨u, mem_forcedFinsetBelow.mpr ⟨hlt, hu⟩⟩
  have hval : lastForcedStrict T t = (forcedFinsetBelow T t).max' hne + 1 := by
    rw [lastForcedStrict_def]; split_ifs; rfl
  have hle_max : u ≤ (forcedFinsetBelow T t).max' hne :=
    Finset.le_max' _ u (mem_forcedFinsetBelow.mpr ⟨hlt, hu⟩)
  omega

/-- When some forcing time `s < t` belongs to `T`, `s_max = lastForcedStrict T t - 1` is the
largest forcing time strictly less than `t`. -/
theorem lastForcedStrict_spec {T : Set ℕ} {t : ℕ} (h : ∃ s < t, s ∈ T) :
    lastForcedStrict T t - 1 ∈ T ∧ lastForcedStrict T t - 1 < t ∧
      ∀ u, lastForcedStrict T t ≤ u → u < t → u ∉ T := by
  have hne : (forcedFinsetBelow T t).Nonempty := by
    rcases h with ⟨s, hst, hs⟩
    exact ⟨s, mem_forcedFinsetBelow.mpr ⟨hst, hs⟩⟩
  have hval : lastForcedStrict T t = (forcedFinsetBelow T t).max' hne + 1 := by
    rw [lastForcedStrict_def]; split_ifs; rfl
  have hmem := mem_forcedFinsetBelow.mp (Finset.max'_mem (forcedFinsetBelow T t) hne)
  refine ⟨?_, ?_, fun u hle hlt ↦ notMem_of_lastForcedStrict_le hle hlt⟩
  · simpa [hval] using hmem.2
  · simpa [hval] using hmem.1

private lemma lastForcedStrict_sub_one_mem_Ico {T : Set ℕ} {t k : ℕ}
    (hk : k < lastForcedStrict T t - 1) :
    lastForcedStrict T t - 1 ∈ T ∧ lastForcedStrict T t - 1 ∈ Finset.Ico (k + 1) t := by
  have hpos : 0 < lastForcedStrict T t := by omega
  obtain ⟨hsT, hst, _⟩ := lastForcedStrict_spec (lastForcedStrict_pos_iff.mp hpos)
  exact ⟨hsT, Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt hk, hst⟩⟩

/-- **Exact truncated BPTT tangent identity** (repaired Appendix A.7 truncation): whenever
`Dz s = 0` for all `s ∈ T`, every summand with `k < lastForcedStrict T t - 1` has
`lastForcedStrict T t - 1 ∈ Finset.Ico (k + 1) t` and therefore vanishes identically. -/
theorem bpttTangent_eq_truncated_sum {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (T : Set ℕ)
    (hDz : ∀ s ∈ T, Dz s = 0) (t : ℕ) :
    bpttTangent Dθ Dz t =
      if t = 0 then 0
      else Dθ (t - 1) +
        ∑ k ∈ Finset.Ico (lastForcedStrict T t - 1) (t - 1),
          (clmSubProd Dz (k + 1) t).comp (Dθ k) := by
  cases t with
  | zero => simp [bpttTangent_zero]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [bpttTangent_eq_sum]
    congr 1
    have hsub : Finset.Ico (lastForcedStrict T (n + 1) - 1) n ⊆ Finset.range n :=
      fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    refine (Finset.sum_subset hsub fun k hk hknot ↦ ?_).symm
    have hkn : k < n := Finset.mem_range.mp hk
    have hklt : k < lastForcedStrict T (n + 1) - 1 := by
      rw [Finset.mem_Ico] at hknot
      omega
    obtain ⟨hsT, hsIco⟩ := lastForcedStrict_sub_one_mem_Ico hklt
    rw [clmSubProd_eq_zero_of_exists_eq_zero Dz ⟨_, hsIco, hDz _ hsT⟩,
      ContinuousLinearMap.zero_comp]

/-- Exact truncated cumulative BPTT loss gradient (Appendix A.7 repaired with
strict `< t`). -/
theorem bpttTotalLossGrad_eq_truncated_sum {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (DL : ℕ → E →L[ℝ] ℝ)
    (T : Set ℕ) (hDz : ∀ s ∈ T, Dz s = 0) (horizon : ℕ) :
    ∑ t ∈ Finset.range horizon, (DL t).comp (bpttTangent Dθ Dz t) =
      ∑ t ∈ Finset.Ico 1 horizon,
        (DL t).comp (Dθ (t - 1) +
          ∑ k ∈ Finset.Ico (lastForcedStrict T t - 1) (t - 1),
            (clmSubProd Dz (k + 1) t).comp (Dθ k)) := by
  cases horizon with
  | zero => simp
  | succ m =>
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m),
      bpttTangent_zero, ContinuousLinearMap.comp_zero, zero_add]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : t ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp ht).1
    rw [bpttTangent_eq_truncated_sum Dθ Dz T hDz t, ite_eq_right_iff.mpr fun h ↦ absurd h ht0]

/-- Complete Fréchet derivative of `totalLoss` along a `sparseForcedParamOrbit`, automatically
incorporating vanishing Jacobians at forced steps `k ∈ T` and truncating every time step `t`
at `lastForcedStrict T t - 1`. -/
theorem hasFDerivAt_sparseForcedTotalLoss_truncated {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ → E → ℝ) (F : ℕ → Θ → E → E) (zTilde : ℕ → E) (T : Set ℕ)
    (z₀ : E) (θ : Θ) (horizon : ℕ)
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (DL : ℕ → E →L[ℝ] ℝ)
    (hF_mem : ∀ k < horizon, k ∈ T →
      HasFDerivAt (fun θ' ↦ F k θ' (zTilde k)) (Dθ k) θ)
    (hF_notMem : ∀ k < horizon, k ∉ T →
      HasFDerivAt (fun p : Θ × E ↦ F k p.1 p.2) ((Dθ k).coprod (Dz k))
        (θ, sparseForcedParamOrbit F zTilde T z₀ θ k))
    (hL : ∀ t < horizon, HasFDerivAt (L t) (DL t) (sparseForcedParamOrbit F zTilde T z₀ θ t)) :
    HasFDerivAt (fun θ' ↦ totalLoss L (sparseForcedStep F zTilde T) z₀ θ' horizon)
      (∑ t ∈ Finset.Ico 1 horizon,
        (DL t).comp (Dθ (t - 1) +
          ∑ k ∈ Finset.Ico (lastForcedStrict T t - 1) (t - 1),
            (clmSubProd Dz (k + 1) t).comp (Dθ k))) θ := by
  classical
  let Dz_eff : ℕ → E →L[ℝ] E := fun k ↦ if k ∈ T then 0 else Dz k
  have hF_eff : ∀ k < horizon,
      HasFDerivAt (fun p : Θ × E ↦ sparseForcedStep F zTilde T k p.1 p.2)
        ((Dθ k).coprod (Dz_eff k)) (θ, paramOrbit (sparseForcedStep F zTilde T) z₀ θ k) := by
    intro k hk
    by_cases hkT : k ∈ T
    · simp only [Dz_eff, hkT, ↓reduceIte]
      exact hasFDerivAt_sparseForcedStep_prod_of_mem F zTilde hkT (hF_mem k hk hkT) _
    · simp only [Dz_eff, hkT, ↓reduceIte]
      have heq : (fun p : Θ × E ↦ sparseForcedStep F zTilde T k p.1 p.2) =
          fun p ↦ F k p.1 p.2 := by
        ext p; exact sparseForcedStep_of_notMem F zTilde hkT p.1 p.2
      rw [heq]; exact hF_notMem k hk hkT
  have htot := hasFDerivAt_totalLoss L (sparseForcedStep F zTilde T) z₀ θ horizon
    Dθ Dz_eff DL hF_eff hL
  have hDz_zero : ∀ s ∈ T, Dz_eff s = 0 := fun s hs ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hs hn
  rw [bpttTotalLossGrad_eq_truncated_sum Dθ Dz_eff DL T hDz_zero horizon] at htot
  refine htot.congr_fderiv (Finset.sum_congr rfl fun t _ ↦ ?_)
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : lastForcedStrict T t - 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hsub_eq : clmSubProd Dz_eff (k + 1) t = clmSubProd Dz (k + 1) t := by
    refine clmSubProd_congr fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    have hnot : s ∉ T := notMem_of_lastForcedStrict_le (by omega) hs.2
    exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot
  rw [hsub_eq]

/-- Under periodic forcing every `τ ≥ 1` steps (`T = forcingSet τ`), for every `t ≥ 1` the
unforced segment length satisfies `t - lastForcedStrict (forcingSet τ) t ≤ τ - 1` and
`0 < lastForcedStrict (forcingSet τ) t`. -/
theorem forcingSet_lastForcedStrict_bound {τ t : ℕ} (hτ : 1 ≤ τ) (ht : 1 ≤ t) :
    0 < lastForcedStrict (forcingSet τ) t ∧
      t - lastForcedStrict (forcingSet τ) t ≤ τ - 1 := by
  refine ⟨lastForcedStrict_pos_iff.mpr ⟨0, ht, zero_mem_forcingSet τ⟩, ?_⟩
  let q := ((t - 1) / τ) * τ
  have hq_mem : q ∈ forcingSet τ := mul_mem_forcingSet ((t - 1) / τ) τ
  have hq_lt : q < t :=
    lt_of_le_of_lt (Nat.div_mul_le_self (t - 1) τ) (Nat.sub_lt ht Nat.zero_lt_one)
  have hq_rem : t - 1 - q < τ := by
    have hmod : (t - 1) / τ * τ + (t - 1) % τ = t - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (t - 1) τ
    have hlt_mod : (t - 1) % τ < τ := Nat.mod_lt _ hτ
    omega
  have hne : (forcedFinsetBelow (forcingSet τ) t).Nonempty :=
    ⟨q, mem_forcedFinsetBelow.mpr ⟨hq_lt, hq_mem⟩⟩
  have hq_le_max : q ≤ (forcedFinsetBelow (forcingSet τ) t).max' hne :=
    Finset.le_max' _ q (mem_forcedFinsetBelow.mpr ⟨hq_lt, hq_mem⟩)
  have hlfs : lastForcedStrict (forcingSet τ) t =
      (forcedFinsetBelow (forcingSet τ) t).max' hne + 1 := by
    rw [lastForcedStrict_def]; split_ifs; rfl
  omega

/-- Uniform boundedness of BPTT tangents under periodic sparse teacher forcing (`1 ≤ τ`):
gradients stay bounded by `ξ * ∑ m ∈ Finset.range τ, K ^ m` uniformly for all `t : ℕ`,
preventing exponential blowup as `t → ∞`. -/
theorem norm_bpttTangent_le_of_periodic_forcing {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) {τ : ℕ} (hτ : 1 ≤ τ) {K ξ : ℝ}
    (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (hDz_zero : ∀ s ∈ forcingSet τ, Dz s = 0)
    (hDz_bound : ∀ s ∉ forcingSet τ, ‖Dz s‖ ≤ K)
    (hDθ_bound : ∀ k, ‖Dθ k‖ ≤ ξ) (t : ℕ) :
    ‖bpttTangent Dθ Dz t‖ ≤ ξ * ∑ m ∈ Finset.range τ, K ^ m := by
  have hsum_nonneg : 0 ≤ ξ * ∑ m ∈ Finset.range τ, K ^ m :=
    mul_nonneg hξ (Finset.sum_nonneg fun m _ ↦ pow_nonneg hK m)
  cases t with
  | zero => simpa [bpttTangent_zero] using hsum_nonneg
  | succ n =>
    rw [bpttTangent_eq_truncated_sum Dθ Dz (forcingSet τ) hDz_zero (n + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    obtain ⟨hpos, hdist⟩ := forcingSet_lastForcedStrict_bound hτ hn1
    set a := lastForcedStrict (forcingSet τ) (n + 1) - 1
    have ha_add : a + 1 = lastForcedStrict (forcingSet τ) (n + 1) := Nat.sub_add_cancel hpos
    have ha_le : a ≤ n := by
      have hle := lastForcedStrict_le (forcingSet τ) (n + 1)
      omega
    have hsub_le : ∀ k ∈ Finset.Ico a n,
        ‖(clmSubProd Dz (k + 1) (n + 1)).comp (Dθ k)‖ ≤ K ^ (n - k) * ξ := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hnorm : ‖clmSubProd Dz (k + 1) (n + 1)‖ ≤ K ^ (n - k) := by
        rw [clmSubProd_def]
        have hlen : n + 1 - (k + 1) = n - k := by omega
        rw [hlen]
        calc
          ‖clmProd (fun j ↦ Dz (k + 1 + j)) (n - k)‖
              ≤ ∏ j ∈ Finset.range (n - k), ‖Dz (k + 1 + j)‖ := norm_clmProd_le _ _
          _ ≤ ∏ _j ∈ Finset.range (n - k), K := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j hj ↦ ?_
              have hjlt : k + 1 + j < n + 1 := by
                have := Finset.mem_range.mp hj
                omega
              exact hDz_bound _ (notMem_of_lastForcedStrict_le (by omega) hjlt)
          _ = K ^ (n - k) := by simp
      exact ((clmSubProd Dz (k + 1) (n + 1)).opNorm_comp_le (Dθ k)).trans
        (mul_le_mul hnorm (hDθ_bound k) (norm_nonneg _) (pow_nonneg hK _))
    have htri : ‖Dθ n + ∑ k ∈ Finset.Ico a n, (clmSubProd Dz (k + 1) (n + 1)).comp (Dθ k)‖ ≤
        ξ + ∑ k ∈ Finset.Ico a n, K ^ (n - k) * ξ :=
      (norm_add_le _ _).trans (add_le_add (hDθ_bound n)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum hsub_le)))
    have hsum_eq :
        ∑ k ∈ Finset.Ico a n, K ^ (n - k) * ξ =
          ∑ m ∈ Finset.Ico 1 (n - a + 1), K ^ m * ξ := by
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hreindex :
        ξ + ∑ k ∈ Finset.Ico a n, K ^ (n - k) * ξ =
          ξ * ∑ m ∈ Finset.range (n - a + 1), K ^ m := by
      rw [hsum_eq, ← Finset.sum_mul, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n - a)),
        pow_zero, mul_add, mul_one, Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    have hlen_le : n - a + 1 ≤ τ := by omega
    calc
      ‖Dθ n + ∑ k ∈ Finset.Ico a n, (clmSubProd Dz (k + 1) (n + 1)).comp (Dθ k)‖
          ≤ ξ + ∑ k ∈ Finset.Ico a n, K ^ (n - k) * ξ := htri
      _ = ξ * ∑ m ∈ Finset.range (n - a + 1), K ^ m := hreindex
      _ ≤ ξ * ∑ m ∈ Finset.range τ, K ^ m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono hlen_le) fun m _ _ ↦ pow_nonneg hK m) hξ

/-- Predictability-time gradient bound under a uniform step-Jacobian bound: if `1 ≤ τ`,
`τ ≤ predictabilityTime lam` (`0 < lam`), and every unforced step satisfies `‖Dz s‖ ≤ Real.exp lam`,
then `‖bpttTangent Dθ Dz t‖ ≤ 2 * (τ : ℝ) * ξ` uniformly for all `t`. For the general unforced
subproduct envelope and asymptotic `HasTopLyapunovExpCLM` versions (with pre-asymptotic constant
`C ≥ 1` fixed independently of `τ`), see
`HasTopLyapunovExpCLM.exists_envelope_and_predictabilityTime_bound`,
`norm_bpttTangent_le_of_predictabilityTime_blockBound`, and
`norm_bpttTangent_le_of_subproductEnvelope_predictabilityTime` below. -/
theorem norm_bpttTangent_le_of_predictabilityTime {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) {τ : ℕ} (hτ : 1 ≤ τ) {lam ξ : ℝ}
    (hlam : 0 < lam) (hτ_pred : (τ : ℝ) ≤ predictabilityTime lam) (hξ : 0 ≤ ξ)
    (hDz_zero : ∀ s ∈ forcingSet τ, Dz s = 0)
    (hDz_bound : ∀ s ∉ forcingSet τ, ‖Dz s‖ ≤ Real.exp lam)
    (hDθ_bound : ∀ k, ‖Dθ k‖ ≤ ξ) (t : ℕ) :
    ‖bpttTangent Dθ Dz t‖ ≤ 2 * (τ : ℝ) * ξ := by
  have hbase := norm_bpttTangent_le_of_periodic_forcing Dθ Dz hτ (Real.exp_pos lam).le hξ
    hDz_zero hDz_bound hDθ_bound t
  have hexp_le : ∀ m ∈ Finset.range τ, (Real.exp lam) ^ m ≤ 2 := by
    intro m hm
    have hm_le : (m : ℝ) ≤ τ := Nat.cast_le.mpr (Finset.mem_range.mp hm).le
    calc
      (Real.exp lam) ^ m = Real.exp ((m : ℝ) * lam) := (Real.exp_nat_mul lam m).symm
      _ ≤ Real.exp ((τ : ℝ) * lam) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm_le hlam.le)
      _ ≤ 2 := exp_mul_le_two_of_le_predictabilityTime hlam hτ_pred
  calc
    ‖bpttTangent Dθ Dz t‖ ≤ ξ * ∑ m ∈ Finset.range τ, (Real.exp lam) ^ m := hbase
    _ ≤ ξ * ∑ _m ∈ Finset.range τ, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hexp_le) hξ
    _ = 2 * (τ : ℝ) * ξ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Asymptotic Lyapunov upper envelope: if `J : ℕ → E →L[ℝ] E` has top Lyapunov exponent `lam`,
then for every `ε > 0` there exists `C ≥ 1` such that `‖clmProd J n‖ ≤ C * exp ((lam + ε) * n)`
for all `n : ℕ`. -/
theorem HasTopLyapunovExpCLM.exists_norm_clmProd_le_mul_exp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ → E →L[ℝ] E} {lam : ℝ}
    (hlyap : HasTopLyapunovExpCLM J lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ‖clmProd J n‖ ≤ C * Real.exp ((lam + ε) * (n : ℝ)) := by
  have hev_lt : ∀ᶠ n : ℕ in atTop, Real.log ‖clmProd J n‖ / (n : ℝ) < lam + ε :=
    hlyap.2 (Iio_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := (hev_lt.and hlyap.1).exists_forall_of_atTop
  let N : ℕ := max 1 N₀
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖clmProd J k‖ / Real.exp ((lam + ε) * (k : ℝ))
  have hC : 1 ≤ C := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N,
        ‖clmProd J k‖ / Real.exp ((lam + ε) * (k : ℝ)) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (Real.exp_pos _).le
    linarith
  refine ⟨C, hC, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hterm : ‖clmProd J n‖ / Real.exp ((lam + ε) * (n : ℝ)) ≤ C := by
      have hsingle := Finset.single_le_sum
        (f := fun k ↦ ‖clmProd J k‖ / Real.exp ((lam + ε) * (k : ℝ)))
        (fun k _ ↦ div_nonneg (norm_nonneg _) (Real.exp_pos _).le) hmem
      linarith
    exact (div_le_iff₀ (Real.exp_pos _)).mp hterm
  · have hN_le : N₀ ≤ n := le_trans (le_max_right 1 N₀) (Nat.le_of_not_lt hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have h1 : 1 ≤ n := le_trans (le_max_left 1 N₀) (Nat.le_of_not_lt hn)
      exact_mod_cast h1
    obtain ⟨hlt, hnorm_pos⟩ := hN₀ n hN_le
    have hlog : Real.log ‖clmProd J n‖ < (lam + ε) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlt
    have hexp : ‖clmProd J n‖ ≤ Real.exp ((lam + ε) * (n : ℝ)) := by
      calc
        ‖clmProd J n‖ = Real.exp (Real.log ‖clmProd J n‖) := (Real.exp_log hnorm_pos).symm
        _ ≤ Real.exp ((lam + ε) * (n : ℝ)) := Real.exp_le_exp.mpr hlog.le
    calc
      ‖clmProd J n‖ ≤ 1 * Real.exp ((lam + ε) * (n : ℝ)) := by simpa using hexp
      _ ≤ C * Real.exp ((lam + ε) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

/-- Doubling bound from an exponential envelope: if `0 < lam_eff`, `0 ≤ C`, and
`‖clmProd J n‖ ≤ C * Real.exp (lam_eff * (n : ℝ))` for all `n : ℕ`, then for every interval
`τ : ℕ` with `(τ : ℝ) ≤ predictabilityTime lam_eff` and every `j ≤ τ`,
`‖clmProd J j‖ ≤ 2 * C`. -/
theorem norm_clmProd_le_two_mul_of_envelope_le_predictabilityTime {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ → E →L[ℝ] E} {lam_eff C : ℝ}
    (hlam : 0 < lam_eff) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, ‖clmProd J n‖ ≤ C * Real.exp (lam_eff * (n : ℝ)))
    {τ : ℕ} (hτ_pred : (τ : ℝ) ≤ predictabilityTime lam_eff)
    {j : ℕ} (hj : j ≤ τ) :
    ‖clmProd J j‖ ≤ 2 * C := by
  have hj_le : (j : ℝ) ≤ (τ : ℝ) := Nat.cast_le.mpr hj
  calc
    ‖clmProd J j‖ ≤ C * Real.exp (lam_eff * (j : ℝ)) := henv j
    _ ≤ C * Real.exp ((τ : ℝ) * lam_eff) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hj_le hlam.le
    _ ≤ C * 2 :=
        mul_le_mul_of_nonneg_left (exp_mul_le_two_of_le_predictabilityTime hlam hτ_pred) hC
    _ = 2 * C := by ring

/-- Coupled asymptotic Lyapunov envelope and predictability-time doubling bound: if
`HasTopLyapunovExpCLM J lam` holds and `ε > 0` with `0 < lam + ε`, then there exists a single
constant `C ≥ 1` (from `HasTopLyapunovExpCLM.exists_norm_clmProd_le_mul_exp`) such that
`‖clmProd J n‖ ≤ C * Real.exp ((lam + ε) * (n : ℝ))` for all `n : ℕ` and `‖clmProd J j‖ ≤ 2 * C`
for every `τ : ℕ` with `(τ : ℝ) ≤ predictabilityTime (lam + ε)` and every `j ≤ τ`. -/
theorem HasTopLyapunovExpCLM.exists_envelope_and_predictabilityTime_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ → E →L[ℝ] E} {lam : ℝ}
    (hlyap : HasTopLyapunovExpCLM J lam) {ε : ℝ} (hε : 0 < ε) (hlam_eff : 0 < lam + ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ n : ℕ, ‖clmProd J n‖ ≤ C * Real.exp ((lam + ε) * (n : ℝ))) ∧
      (∀ τ : ℕ, (τ : ℝ) ≤ predictabilityTime (lam + ε) →
        ∀ j ≤ τ, ‖clmProd J j‖ ≤ 2 * C) := by
  obtain ⟨C, hC, henv⟩ := hlyap.exists_norm_clmProd_le_mul_exp hε
  refine ⟨C, hC, henv, fun τ hτ_pred j hj ↦ ?_⟩
  exact norm_clmProd_le_two_mul_of_envelope_le_predictabilityTime hlam_eff (by linarith) henv
    hτ_pred hj

/-- Predictability-time gradient bound from unforced subproduct envelopes: if `1 ≤ τ`,
`0 < lam_eff`, `(τ : ℝ) ≤ predictabilityTime lam_eff`, `1 ≤ C`, `Dz s = 0` at forced steps
`s ∈ forcingSet τ`, `‖Dθ k‖ ≤ ξ`, and unforced block subproducts satisfy
`‖clmSubProd Dz (k + 1) (n + 1)‖ ≤ C * Real.exp (((n - k : ℕ) : ℝ) * lam_eff)`, then
`‖bpttTangent Dθ Dz t‖ ≤ 2 * C * (τ : ℝ) * ξ` uniformly for all `t : ℕ`. -/
theorem norm_bpttTangent_le_of_predictabilityTime_blockBound {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) {τ : ℕ} (hτ : 1 ≤ τ) {lam_eff C ξ : ℝ}
    (hlam : 0 < lam_eff) (hτ_pred : (τ : ℝ) ≤ predictabilityTime lam_eff)
    (hC : 1 ≤ C) (hξ : 0 ≤ ξ)
    (hDz_zero : ∀ s ∈ forcingSet τ, Dz s = 0)
    (hblock : ∀ n k : ℕ, lastForcedStrict (forcingSet τ) (n + 1) - 1 ≤ k → k < n →
      ‖clmSubProd Dz (k + 1) (n + 1)‖ ≤ C * Real.exp (((n - k : ℕ) : ℝ) * lam_eff))
    (hDθ_bound : ∀ k, ‖Dθ k‖ ≤ ξ) (t : ℕ) :
    ‖bpttTangent Dθ Dz t‖ ≤ 2 * C * (τ : ℝ) * ξ := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hRHS_nonneg : 0 ≤ 2 * C * (τ : ℝ) * ξ := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hτ_pos.le) hξ
  cases t with
  | zero => simpa [bpttTangent_zero] using hRHS_nonneg
  | succ n =>
    rw [bpttTangent_eq_truncated_sum Dθ Dz (forcingSet τ) hDz_zero (n + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    obtain ⟨hpos, hdist⟩ := forcingSet_lastForcedStrict_bound hτ hn1
    set a := lastForcedStrict (forcingSet τ) (n + 1) - 1
    have ha_le : a ≤ n := by
      have hle := lastForcedStrict_le (forcingSet τ) (n + 1)
      omega
    have hsub_le : ∀ k ∈ Finset.Ico a n,
        ‖(clmSubProd Dz (k + 1) (n + 1)).comp (Dθ k)‖ ≤ (2 * C) * ξ := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hnk_le : ((n - k : ℕ) : ℝ) ≤ (τ : ℝ) := by exact_mod_cast (by omega : n - k ≤ τ)
      have hexp2 : Real.exp (((n - k : ℕ) : ℝ) * lam_eff) ≤ 2 := by
        calc
          Real.exp (((n - k : ℕ) : ℝ) * lam_eff) ≤ Real.exp ((τ : ℝ) * lam_eff) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnk_le hlam.le)
          _ ≤ 2 := exp_mul_le_two_of_le_predictabilityTime hlam hτ_pred
      have hsub_k := hblock n k hk.1 hk.2
      have hsub_2C : ‖clmSubProd Dz (k + 1) (n + 1)‖ ≤ 2 * C := by
        calc
          ‖clmSubProd Dz (k + 1) (n + 1)‖ ≤ C * Real.exp (((n - k : ℕ) : ℝ) * lam_eff) := hsub_k
          _ ≤ C * 2 := mul_le_mul_of_nonneg_left hexp2 (by linarith)
          _ = 2 * C := by ring
      exact ((clmSubProd Dz (k + 1) (n + 1)).opNorm_comp_le (Dθ k)).trans
        (mul_le_mul hsub_2C (hDθ_bound k) (norm_nonneg _) (by linarith))
    have htri : ‖Dθ n + ∑ k ∈ Finset.Ico a n, (clmSubProd Dz (k + 1) (n + 1)).comp (Dθ k)‖ ≤
        ξ + ∑ _k ∈ Finset.Ico a n, (2 * C) * ξ :=
      (norm_add_le _ _).trans (add_le_add (hDθ_bound n)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum hsub_le)))
    have hcard_le : ((Finset.Ico a n).card : ℝ) ≤ (τ : ℝ) - 1 := by
      rw [Nat.card_Ico]
      have hsub_le_nat : n - a ≤ τ - 1 := by omega
      have hsub_le_real : ((n - a : ℕ) : ℝ) ≤ ((τ - 1 : ℕ) : ℝ) := by exact_mod_cast hsub_le_nat
      simpa [Nat.cast_sub hτ] using hsub_le_real
    calc
      ‖Dθ n + ∑ k ∈ Finset.Ico a n, (clmSubProd Dz (k + 1) (n + 1)).comp (Dθ k)‖
          ≤ ξ + ∑ _k ∈ Finset.Ico a n, (2 * C) * ξ := htri
      _ = ξ + ((Finset.Ico a n).card : ℝ) * ((2 * C) * ξ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ξ + ((τ : ℝ) - 1) * ((2 * C) * ξ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by linarith) hξ))
      _ = 2 * C * (τ : ℝ) * ξ + (1 - 2 * C) * ξ := by ring
      _ ≤ 2 * C * (τ : ℝ) * ξ := by
          have hnonpos : (1 - 2 * C) * ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hξ
          linarith

/-- Predictability-time BPTT gradient bound on non-periodic orbits from a uniform subproduct
envelope: if `1 ≤ τ`, `0 < lam_eff`, `(τ : ℝ) ≤ predictabilityTime lam_eff`, `1 ≤ C` (fixed
independently of `τ`), `J : ℕ → E →L[ℝ] E` satisfies
`‖clmSubProd J a b‖ ≤ C * Real.exp (((b - a : ℕ) : ℝ) * lam_eff)` for all `a ≤ b`,
`Dz s = 0` at forced steps `s ∈ forcingSet τ`, `Dz s = J s` on unforced steps `s ∉ forcingSet τ`,
and `‖Dθ k‖ ≤ ξ`, then `‖bpttTangent Dθ Dz t‖ ≤ 2 * C * (τ : ℝ) * ξ` uniformly for all `t : ℕ`.
-/
theorem norm_bpttTangent_le_of_subproductEnvelope_predictabilityTime {Θ E : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz J : ℕ → E →L[ℝ] E) {τ : ℕ} (hτ : 1 ≤ τ) {lam_eff C ξ : ℝ}
    (hlam : 0 < lam_eff) (hτ_pred : (τ : ℝ) ≤ predictabilityTime lam_eff)
    (hC : 1 ≤ C) (hξ : 0 ≤ ξ)
    (henv : ∀ a b : ℕ, a ≤ b →
      ‖clmSubProd J a b‖ ≤ C * Real.exp (((b - a : ℕ) : ℝ) * lam_eff))
    (hDz_zero : ∀ s ∈ forcingSet τ, Dz s = 0)
    (hDz_unforced : ∀ s ∉ forcingSet τ, Dz s = J s)
    (hDθ_bound : ∀ k, ‖Dθ k‖ ≤ ξ) (t : ℕ) :
    ‖bpttTangent Dθ Dz t‖ ≤ 2 * C * (τ : ℝ) * ξ := by
  have hblock : ∀ n k : ℕ, lastForcedStrict (forcingSet τ) (n + 1) - 1 ≤ k → k < n →
      ‖clmSubProd Dz (k + 1) (n + 1)‖ ≤ C * Real.exp (((n - k : ℕ) : ℝ) * lam_eff) := by
    intro n k hak hkn
    have hsub_eq : clmSubProd Dz (k + 1) (n + 1) = clmSubProd J (k + 1) (n + 1) := by
      refine clmSubProd_congr fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      exact hDz_unforced s (notMem_of_lastForcedStrict_le (by omega) hs.2)
    rw [hsub_eq, show n - k = n + 1 - (k + 1) by omega]
    exact henv (k + 1) (n + 1) (by omega)
  exact norm_bpttTangent_le_of_predictabilityTime_blockBound Dθ Dz hτ hlam hτ_pred hC hξ
    hDz_zero hblock hDθ_bound t

private lemma clmProd_smul_id (c : ℝ) (n : ℕ) :
    clmProd (fun _ : ℕ ↦ c • ContinuousLinearMap.id ℝ ℝ) n =
      (c ^ n) • ContinuousLinearMap.id ℝ ℝ := by
  induction n with
  | zero =>
    rw [clmProd_zero]
    simp
  | succ k ih =>
    rw [clmProd_succ, ih]
    ext
    simp [pow_succ', mul_smul, mul_comm]

-- Non-vacuity witness for `HasTopLyapunovExpCLM.exists_envelope_and_predictabilityTime_bound`.
example :
    let lam : ℝ := Real.log 2 / 4
    let ε : ℝ := Real.log 2 / 4
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ Real.exp lam • ContinuousLinearMap.id ℝ ℝ
    HasTopLyapunovExpCLM J lam ∧ 0 < ε ∧ 0 < lam + ε ∧ (2 : ℝ) ≤ predictabilityTime (lam + ε) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnorm_prod : ∀ n : ℕ,
      ‖clmProd (fun _ : ℕ ↦ Real.exp (Real.log 2 / 4) • ContinuousLinearMap.id ℝ ℝ) n‖ =
        Real.exp ((Real.log 2 / 4) * (n : ℝ)) := by
    intro n
    rw [clmProd_smul_id, norm_smul, Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le n),
      ContinuousLinearMap.norm_id, mul_one, ← Real.exp_nat_mul, mul_comm]
  refine ⟨⟨Eventually.of_forall fun n ↦ ?_, ?_⟩, by positivity, by positivity, ?_⟩
  · rw [hnorm_prod n]
    exact Real.exp_pos _
  · refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) tendsto_const_nhds
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [hnorm_prod n, Real.log_exp, mul_div_cancel_right₀ _ hn_pos]
  · rw [predictabilityTime_def]
    have hsum : Real.log 2 / 4 + Real.log 2 / 4 = Real.log 2 / 2 := by ring
    rw [hsum, div_div_eq_mul_div, mul_div_cancel_left₀ _ hlog2.ne']

-- Non-vacuity witness for `norm_bpttTangent_le_of_subproductEnvelope_predictabilityTime`.
example :
    let τ : ℕ := 2
    let lam_eff : ℝ := Real.log 2 / 2
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ Real.exp lam_eff • ContinuousLinearMap.id ℝ ℝ
    let Dz : ℕ → ℝ →L[ℝ] ℝ := by classical exact fun s ↦ if s ∈ forcingSet τ then 0 else J s
    let Dθ : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    ∀ t : ℕ, ‖bpttTangent Dθ Dz t‖ ≤ 2 * (1 : ℝ) * (τ : ℝ) * 1 := by
  classical
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine norm_bpttTangent_le_of_subproductEnvelope_predictabilityTime
    (lam_eff := Real.log 2 / 2) (C := 1) (ξ := 1)
    (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (fun s ↦ if s ∈ forcingSet 2 then 0 else Real.exp (Real.log 2 / 2) •
      ContinuousLinearMap.id ℝ ℝ)
    (fun _ ↦ Real.exp (Real.log 2 / 2) • ContinuousLinearMap.id ℝ ℝ)
    (by decide) (by positivity) ?_ le_rfl zero_le_one ?_ ?_ ?_ ?_
  · rw [predictabilityTime_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hlog2.ne']; norm_num
  · intro a b hab
    rw [clmSubProd_def, clmProd_smul_id, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le _), ContinuousLinearMap.norm_id,
      mul_one, ← Real.exp_nat_mul, one_mul, mul_comm]
  · intro s hs; simp [hs]
  · intro s hs; simp [hs]
  · intro k; simp [ContinuousLinearMap.norm_id]


end LossTruncation

end Papers.arxiv_2110_07238
