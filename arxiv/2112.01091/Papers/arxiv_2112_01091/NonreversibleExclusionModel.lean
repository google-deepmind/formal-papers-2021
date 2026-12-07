module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2112_01091.ClausiusInequality

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exclusion Process with Non-Reversible Boundary Conditions

This module formalizes Section 11 (`\label{sap4}`, lines 2696–2858) of Angèle Bouley and Claudio
Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak contact with boundary
reservoirs* (`arXiv:2112.01091v2`) under standard Lean axioms:

1. **Microscopic configuration space and range-`ℓ` boundary generator**: `{0, 1}` occupation
   values `occVal`, single-site flips `flipSite`, nearest-neighbor swaps `swapSites`, boundary
   window restrictions `leftBdWindow`, `rightBdWindow`, bulk and range-`ℓ` boundary generators
   `nonrevExclBulkGen`, `nonrevExclBdGen`, `nonrevExclGen`, and `ℓ = 1` specialization to the
   reversible Glauber exclusion boundary (`revExclRate`, `nonrevExclBdGen_one_eq_revExcl`).
2. **Bulk canonical uniform and product Bernoulli stationarity vs. non-reversible boundary**:
   reversibility and invariance of pure bulk symmetric exclusion with respect to both
   `fixedCountUniformMeasure` and `bernoulliProdMeasure`, reversibility of the `ℓ = 1`
   homogeneous reservoir model (`isJumpReversible_nonrevExclRate_one`), and non-invariance of
   every homogeneous product Bernoulli measure for the explicit `ℓ = 2` neighbor-dependent
   boundary rate `cL_ex` (`not_isJumpInvariant_bernoulliProdMeasure_nonrevExclBdRate`,
   `not_isJumpInvariant_bernoulliProdMeasure_nonrevExclRate`).
3. **Macroscopic medium, bulk Hamiltonian, two-point boundary Hamiltonian, and factorization**:
   `nonrevExclMedium` on `MeasureTheory.euclideanInterval 0 1` satisfying `IsDiffusiveMedium`,
   `nonrevBdMomentLeft`, `nonrevBdMomentRight`, `RPlusLeft`, `RMinusLeft`, `RPlusRight`,
   `RMinusRight`, product-measure factorization (`nonrevBdMomentLeft_eq`,
   `nonrevBdMomentRight_eq`), and two-endpoint surface-integral evaluation
   (`bdHamiltonian_nonrevExclMedium_eq`, `nonrevBdHamiltonian_eq_endpoints`).
4. **Failure of equilibrium boundary identities and Clausius Taylor rewrite**: exact discrepancy
   factorization `nonrevBdMomentLeft_at_freeEnergyDeriv_sub` and explicit refutation on `cL_ex` of
   `ℳ^{bd}_ρ(f'(ρ) - λ) = 0` (`not_forall_nonrevBdMoment_eq_zero`,
   `not_isEquilibriumBoundary_nonrevExclMedium`), zero-flux chemical-potential matching
   (`nonrev_equilibrium_boundary_mismatch`), and the boundary Taylor rewrite step in the Clausius
   inequality (`nonrev_boundary_taylor_rewrite_fails`).

As noted in Section 11 (lines 2782–2784 and 2854–2857), a rigorous proof of the large deviations
principle and an explicit formula for the quasi-potential remain open problems for this model.

## Source correspondence

* `main.tex`, Section 11 (`\label{sap4}`, lines 2696–2858):
  - Lines 2707–2750 (`\eqref{3-23}`) — `occVal`, `flipSite`, `swapSites`, `nonrevExclBulkGen`,
    `nonrevExclBdGen`, `nonrevExclGen`, `revExclRate`, `nonrevExclBdGen_one_eq_revExcl`.
  - Lines 2751–2794 — `fixedCountUniformMeasure`, `bernoulliProdMeasure`,
    `isJumpReversible_fixedCountUniformMeasure`,
    `isJumpReversible_bernoulliProdMeasure_symmExclWindow`, `cL_ex`,
    `not_isJumpInvariant_bernoulliProdMeasure_nonrevExclBdRate`,
    `not_isJumpInvariant_bernoulliProdMeasure_nonrevExclRate`.
  - Lines 2795–2838 (`\eqref{3-00c}`, `\eqref{3-03d}`) — `nonrevExclMedium`,
    `isDiffusiveMedium_nonrevExclMedium`, `bulkHamiltonian_nonrevExclMedium`,
    `nonrevBdMomentLeft`, `nonrevBdMomentRight`, `RPlusLeft`, `RMinusLeft`, `RPlusRight`,
    `RMinusRight`, `nonrevBdMomentLeft_eq`, `nonrevBdMomentRight_eq`,
    `bdHamiltonian_nonrevExclMedium_eq`, `nonrevBdHamiltonian`,
    `nonrevBdHamiltonian_eq_endpoints`.
  - Lines 2839–2853 — `nonrevBdMomentLeft_at_freeEnergyDeriv_sub`,
    `not_forall_nonrevBdMoment_eq_zero`, `not_isEquilibriumBoundary_nonrevExclMedium`,
    `nonrev_equilibrium_boundary_mismatch`, `nonrev_boundary_taylor_rewrite_fails`.

## Formalization Notes

None for Section 11.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology unitInterval

namespace Papers.arxiv_2112_01091

/-! ### 1. Microscopic Configuration Space, Flip/Swap Operators, and Generators -/

section MicroscopicDynamics

/-- Real-valued `{0, 1}` occupation indicator associated with a Boolean site state. -/
def occVal (b : Bool) : ℝ := if b then 1 else 0
/-- Definitional expansion of `occVal`. -/
theorem occVal_def : occVal = fun b : Bool ↦ if b then (1 : ℝ) else 0 := by rfl
/-- Conditional expansion of `occVal`. -/
theorem occVal_apply (b : Bool) : occVal b = if b then 1 else 0 := by rfl
/-- Occupation value of an occupied site (`true`) is `1`. -/
@[simp, grind =] theorem occVal_true : occVal true = 1 := by rfl
/-- Occupation value of an empty site (`false`) is `0`. -/
@[simp, grind =] theorem occVal_false : occVal false = 0 := by rfl

/-- Negating a Boolean occupation state sends `occVal b` to `1 - occVal b`. -/
@[simp, grind =] theorem occVal_not (b : Bool) : occVal (!b) = 1 - occVal b := by
  cases b <;> norm_num

/-- Occupation values are nonnegative. -/
theorem occVal_nonneg (b : Bool) : 0 ≤ occVal b := by cases b <;> norm_num
/-- Occupation values are bounded above by `1`. -/
theorem occVal_le_one (b : Bool) : occVal b ≤ 1 := by cases b <;> norm_num

/-- Single-site occupation flip `σ^k η` toggling coordinate `k` and preserving all other sites. -/
def flipSite {S : Type*} [DecidableEq S] (k : S) (eta : S → Bool) : S → Bool :=
  Function.update eta k (!eta k)
/-- Definitional expansion of `flipSite`. -/
theorem flipSite_def {S : Type*} [DecidableEq S] (k : S) (eta : S → Bool) :
    flipSite k eta = Function.update eta k (!eta k) := by rfl
/-- Pointwise evaluation of `flipSite`. -/
@[simp, grind =] theorem flipSite_apply {S : Type*} [DecidableEq S] (k : S) (eta : S → Bool)
    (j : S) : flipSite k eta j = if j = k then !eta k else eta j := by
  rw [flipSite_def, Function.update_apply]

/-- Occupation-number formula for `flipSite`: `1 - η_k` at `k` and `η_j` off `k`. -/
theorem occVal_flipSite {S : Type*} [DecidableEq S] (k : S) (eta : S → Bool) (j : S) :
    occVal (flipSite k eta j) = if j = k then 1 - occVal (eta k) else occVal (eta j) := by
  rw [flipSite_apply]; split_ifs <;> simp

/-- Flipping the same site twice returns the original configuration. -/
@[simp, grind =] theorem flipSite_flipSite {S : Type*} [DecidableEq S] (k : S) (eta : S → Bool) :
    flipSite k (flipSite k eta) = eta := by ext j; by_cases h : j = k <;> simp [h]

/-- Flipping any site produces a distinct configuration. -/
theorem flipSite_ne_self {S : Type*} [DecidableEq S] (k : S) (eta : S → Bool) :
    flipSite k eta ≠ eta := fun h ↦ by simpa using congrFun h k

/-- Two-site exchange operator `σ^{x, y} η` swapping the occupation states at `x` and `y`. -/
def swapSites {S : Type*} [DecidableEq S] (x y : S) (eta : S → Bool) : S → Bool :=
  fun z ↦ eta (Equiv.swap x y z)
/-- Definitional expansion of `swapSites`. -/
theorem swapSites_def {S : Type*} [DecidableEq S] (x y : S) (eta : S → Bool) :
    swapSites x y eta = fun z ↦ eta (Equiv.swap x y z) := by rfl
/-- Pointwise evaluation of `swapSites`. -/
@[simp, grind =] theorem swapSites_apply {S : Type*} [DecidableEq S] (x y : S) (eta : S → Bool)
    (z : S) : swapSites x y eta z = eta (Equiv.swap x y z) := by rfl

/-- Symmetry of `swapSites` in the swapped site pair. -/
theorem swapSites_comm {S : Type*} [DecidableEq S] (x y : S) (eta : S → Bool) :
    swapSites x y eta = swapSites y x eta := by ext z; simp [Equiv.swap_comm]
/-- Involution property of `swapSites`. -/
@[simp, grind =] theorem swapSites_swapSites {S : Type*} [DecidableEq S] (x y : S)
    (eta : S → Bool) : swapSites x y (swapSites x y eta) = eta := by ext z; simp

/-- When `eta x = true` and `eta y = false` with `x ≠ y`, `swapSites x y eta` moves one particle
from `x` (`η_x - 1`) to `y` (`η_y + 1`) while leaving all other sites unchanged. -/
theorem occVal_swapSites_of_true_of_false {S : Type*} [DecidableEq S] {x y : S} (hxy : x ≠ y)
    {eta : S → Bool} (hx : eta x = true) (hy : eta y = false) (z : S) :
    occVal (swapSites x y eta z) =
      if z = x then occVal (eta z) - 1
      else if z = y then occVal (eta z) + 1 else occVal (eta z) := by
  by_cases hzx : z = x
  · subst hzx; simp [hx, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hxy.symm, hx, hy]
    · simp [hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- Left-boundary site embedding `{0, ..., ℓ - 1} → {0, ..., N - 2}` representing `{1, ..., ℓ}` in
`Ω_N = {1/N, ..., (N - 1)/N}`. -/
def leftBdIdx {N ℓ : ℕ} (hℓ : ℓ < N) (j : Fin ℓ) : Fin (N - 1) := ⟨j.1, by omega⟩
/-- Underlying natural-number index of `leftBdIdx`. -/
@[simp, grind =] theorem val_leftBdIdx {N ℓ : ℕ} (hℓ : ℓ < N) (j : Fin ℓ) :
    (leftBdIdx hℓ j).1 = j.1 := by rfl

/-- Right-boundary site embedding sending `j` (representing `-(j + 1) ∈ {-ℓ, ..., -1}`) to site
`(N - 1) - (j + 1)` (representing `N - (j + 1)` in `{1, ..., N - 1}`). -/
def rightBdIdx {N ℓ : ℕ} (hℓ : ℓ < N) (j : Fin ℓ) : Fin (N - 1) := ⟨N - 1 - (j.1 + 1), by omega⟩
/-- Underlying natural-number index of `rightBdIdx`. -/
@[simp, grind =] theorem val_rightBdIdx {N ℓ : ℕ} (hℓ : ℓ < N) (j : Fin ℓ) :
    (rightBdIdx hℓ j).1 = N - 1 - (j.1 + 1) := by rfl

/-- Restriction of a configuration `eta` on `Ω_N` to the left-boundary window of length `ℓ`. -/
def leftBdWindow {N ℓ : ℕ} (hℓ : ℓ < N) (eta : Fin (N - 1) → Bool) : Fin ℓ → Bool :=
  fun j ↦ eta (leftBdIdx hℓ j)
/-- Definitional expansion of `leftBdWindow`. -/
theorem leftBdWindow_def {N ℓ : ℕ} (hℓ : ℓ < N) (eta : Fin (N - 1) → Bool) :
    leftBdWindow hℓ eta = fun j ↦ eta (leftBdIdx hℓ j) := by rfl
/-- Pointwise evaluation of `leftBdWindow`. -/
@[simp, grind =] theorem leftBdWindow_apply {N ℓ : ℕ} (hℓ : ℓ < N) (eta : Fin (N - 1) → Bool)
    (j : Fin ℓ) : leftBdWindow hℓ eta j = eta (leftBdIdx hℓ j) := by rfl

/-- Restriction `(τ_N η)|_{-ℓ, ..., -1}` of `eta` on `Ω_N` to the right-boundary window. -/
def rightBdWindow {N ℓ : ℕ} (hℓ : ℓ < N) (eta : Fin (N - 1) → Bool) : Fin ℓ → Bool :=
  fun j ↦ eta (rightBdIdx hℓ j)
/-- Definitional expansion of `rightBdWindow`. -/
theorem rightBdWindow_def {N ℓ : ℕ} (hℓ : ℓ < N) (eta : Fin (N - 1) → Bool) :
    rightBdWindow hℓ eta = fun j ↦ eta (rightBdIdx hℓ j) := by rfl
/-- Pointwise evaluation of `rightBdWindow`. -/
@[simp, grind =] theorem rightBdWindow_apply {N ℓ : ℕ} (hℓ : ℓ < N) (eta : Fin (N - 1) → Bool)
    (j : Fin ℓ) : rightBdWindow hℓ eta j = eta (rightBdIdx hℓ j) := by rfl

/-- Unscaled nearest-neighbor symmetric simple exclusion rate kernel on a finite `m`-site window
with zero particle exchange across the window endpoints. -/
def symmExclWindowRate (m : ℕ) (eta eta' : Fin m → Bool) : ℝ :=
  ∑ x : Fin m, ∑ y : Fin m,
    if (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ eta x = true ∧ eta y = false ∧ eta' = swapSites x y eta
    then 1 else 0
/-- Definitional expansion of `symmExclWindowRate`. -/
theorem symmExclWindowRate_def (m : ℕ) : symmExclWindowRate m = fun eta eta' : Fin m → Bool ↦
    ∑ x : Fin m, ∑ y : Fin m,
      if (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ eta x = true ∧ eta y = false ∧ eta' = swapSites x y eta
      then 1 else 0 := by rfl
/-- Pointwise evaluation of `symmExclWindowRate`. -/
@[simp, grind =] theorem symmExclWindowRate_apply (m : ℕ) (eta eta' : Fin m → Bool) :
    symmExclWindowRate m eta eta' = ∑ x : Fin m, ∑ y : Fin m,
      if (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ eta x = true ∧ eta y = false ∧ eta' = swapSites x y eta
      then 1 else 0 := by rfl

/-- Nonnegativity of `symmExclWindowRate`. -/
theorem symmExclWindowRate_nonneg (m : ℕ) (eta eta' : Fin m → Bool) :
    0 ≤ symmExclWindowRate m eta eta' :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Off-diagonal nonnegativity of `symmExclWindowRate`. -/
theorem hasNonnegOffDiag_symmExclWindowRate (m : ℕ) :
    ProbabilityTheory.HasNonnegOffDiag (symmExclWindowRate m) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg (symmExclWindowRate_nonneg m)

/-- Exact symmetry `q(η, η') = q(η', η)` of the field-free symmetric exclusion window rate. -/
theorem symmExclWindowRate_symm (m : ℕ) (eta eta' : Fin m → Bool) :
    symmExclWindowRate m eta eta' = symmExclWindowRate m eta' eta := by
  rw [symmExclWindowRate_apply, symmExclWindowRate_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1; apply propext; constructor <;> rintro ⟨hadj, h1, h2, rfl⟩
  · have hxy : x ≠ y := fun h ↦ by rcases hadj with ha | ha <;> omega
    exact ⟨hadj.symm, by simp [h1], by simp [h2], by rw [swapSites_comm, swapSites_swapSites]⟩
  · have hyx : y ≠ x := fun h ↦ by rcases hadj with ha | ha <;> omega
    exact ⟨hadj.symm, by simp [h1], by simp [h2], by rw [swapSites_comm, swapSites_swapSites]⟩

/-- Explicit nearest-neighbor hop representation of `jumpGenerator (symmExclWindowRate m)`. -/
theorem jumpGenerator_symmExclWindowRate (m : ℕ) (f : (Fin m → Bool) → ℝ) (eta : Fin m → Bool) :
    ProbabilityTheory.jumpGenerator (symmExclWindowRate m) f eta =
      ∑ x : Fin m, ∑ y : Fin m,
        if x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 then
          occVal (eta x) * (1 - occVal (eta y)) * (f (swapSites x y eta) - f eta)
        else 0 := by
  rw [ProbabilityTheory.jumpGenerator_apply]
  simp_rw [symmExclWindowRate_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsum :
      (∑ eta' : Fin m → Bool,
        (if (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ eta x = true ∧ eta y = false ∧
            eta' = swapSites x y eta then (1 : ℝ) else 0) * (f eta' - f eta)) =
      if (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ eta x = true ∧ eta y = false then
        f (swapSites x y eta) - f eta else 0 := by
    by_cases hcond : (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ eta x = true ∧ eta y = false
    · simp [hcond]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      refine Finset.sum_eq_zero fun eta' _ ↦ ?_
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hcond
      · simp
  rw [hsum]
  by_cases hadj : x.1 + 1 = y.1 ∨ y.1 + 1 = x.1
  · cases eta x <;> cases eta y <;> simp [hadj]
  · simp [hadj]

/-- Diffusively accelerated bulk rate kernel `N^2 q^{bulk}` on `Ω_N` with zero external field. -/
def nonrevExclBulkRate (N : ℕ) : (Fin (N - 1) → Bool) → (Fin (N - 1) → Bool) → ℝ :=
  ((N : ℝ) ^ 2) • symmExclWindowRate (N - 1)
/-- Definitional expansion of `nonrevExclBulkRate`. -/
theorem nonrevExclBulkRate_def (N : ℕ) :
    nonrevExclBulkRate N = ((N : ℝ) ^ 2) • symmExclWindowRate (N - 1) := by rfl
/-- Pointwise evaluation of `nonrevExclBulkRate`. -/
@[simp, grind =] theorem nonrevExclBulkRate_apply (N : ℕ) (eta eta' : Fin (N - 1) → Bool) :
    nonrevExclBulkRate N eta eta' = (N : ℝ) ^ 2 * symmExclWindowRate (N - 1) eta eta' := by rfl

/-- Bulk Markov generator `L^{bulk}_N` of the field-free 1D exclusion process on `Ω_N`. -/
def nonrevExclBulkGen (N : ℕ) (f : (Fin (N - 1) → Bool) → ℝ) (eta : Fin (N - 1) → Bool) : ℝ :=
  ProbabilityTheory.jumpGenerator (nonrevExclBulkRate N) f eta
/-- Definitional expansion of `nonrevExclBulkGen`. -/
theorem nonrevExclBulkGen_def (N : ℕ) (f : (Fin (N - 1) → Bool) → ℝ) :
    nonrevExclBulkGen N f = ProbabilityTheory.jumpGenerator (nonrevExclBulkRate N) f := by rfl

/-- Explicit nearest-neighbor hop formula for `nonrevExclBulkGen`. -/
@[simp, grind =] theorem nonrevExclBulkGen_apply (N : ℕ) (f : (Fin (N - 1) → Bool) → ℝ)
    (eta : Fin (N - 1) → Bool) :
    nonrevExclBulkGen N f eta =
      (N : ℝ) ^ 2 * ∑ x : Fin (N - 1), ∑ y : Fin (N - 1),
        if x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 then
          occVal (eta x) * (1 - occVal (eta y)) * (f (swapSites x y eta) - f eta)
        else 0 := by
  rw [nonrevExclBulkGen_def, nonrevExclBulkRate_def, ProbabilityTheory.jumpGenerator_smul_left,
    Pi.smul_apply, smul_eq_mul, jumpGenerator_symmExclWindowRate]

/-- Range-`ℓ` boundary jump rate kernel on `Ω_N` accelerated by `N`, driven by left rates `cL` on
`{1, ..., ℓ}` and right rates `cR` on `{-ℓ, ..., -1}` via `τ_N η`. -/
def nonrevExclBdRate {N ℓ : ℕ} (hℓ : ℓ < N) (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (eta eta' : Fin (N - 1) → Bool) : ℝ :=
  (N : ℝ) * (∑ j : Fin ℓ,
      if eta' = flipSite (rightBdIdx hℓ j) eta then cR j (rightBdWindow hℓ eta) else 0) +
    (N : ℝ) * (∑ j : Fin ℓ,
      if eta' = flipSite (leftBdIdx hℓ j) eta then cL j (leftBdWindow hℓ eta) else 0)
/-- Definitional expansion of `nonrevExclBdRate`. -/
theorem nonrevExclBdRate_def {N ℓ : ℕ} (hℓ : ℓ < N) (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) :
    nonrevExclBdRate hℓ cL cR = fun eta eta' ↦
      (N : ℝ) * (∑ j : Fin ℓ,
          if eta' = flipSite (rightBdIdx hℓ j) eta then cR j (rightBdWindow hℓ eta) else 0) +
        (N : ℝ) * (∑ j : Fin ℓ,
          if eta' = flipSite (leftBdIdx hℓ j) eta then cL j (leftBdWindow hℓ eta) else 0) := by
  rfl
/-- Pointwise evaluation of `nonrevExclBdRate`. -/
@[simp, grind =] theorem nonrevExclBdRate_apply {N ℓ : ℕ} (hℓ : ℓ < N)
    (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (eta eta' : Fin (N - 1) → Bool) :
    nonrevExclBdRate hℓ cL cR eta eta' =
      (N : ℝ) * (∑ j : Fin ℓ,
          if eta' = flipSite (rightBdIdx hℓ j) eta then cR j (rightBdWindow hℓ eta) else 0) +
        (N : ℝ) * (∑ j : Fin ℓ,
          if eta' = flipSite (leftBdIdx hℓ j) eta then cL j (leftBdWindow hℓ eta) else 0) := by
  rfl

/-- Nonnegativity of `nonrevExclBdRate` whenever `cL` and `cR` are nonnegative. -/
theorem hasNonnegOffDiag_nonrevExclBdRate {N ℓ : ℕ} (hℓ : ℓ < N)
    {cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ}
    (hcL : ∀ j w, 0 ≤ cL j w) (hcR : ∀ j w, 0 ≤ cR j w) :
    ProbabilityTheory.HasNonnegOffDiag (nonrevExclBdRate hℓ cL cR) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg fun _ _ ↦ add_nonneg
    (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> [exact hcR j _; exact le_rfl]))
    (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> [exact hcL j _; exact le_rfl]))

/-- Range-`ℓ` boundary Markov generator `L^{bd}_N` of the non-reversible boundary exclusion
process. -/
def nonrevExclBdGen {N ℓ : ℕ} (hℓ : ℓ < N) (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (f : (Fin (N - 1) → Bool) → ℝ) (eta : Fin (N - 1) → Bool) : ℝ :=
  ProbabilityTheory.jumpGenerator (nonrevExclBdRate hℓ cL cR) f eta
/-- Definitional expansion of `nonrevExclBdGen`. -/
theorem nonrevExclBdGen_def {N ℓ : ℕ} (hℓ : ℓ < N) (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (f : (Fin (N - 1) → Bool) → ℝ) :
    nonrevExclBdGen hℓ cL cR f =
      ProbabilityTheory.jumpGenerator (nonrevExclBdRate hℓ cL cR) f := by rfl

/-- Explicit sum representation of `nonrevExclBdGen` over right and left boundary flips. -/
@[simp, grind =] theorem nonrevExclBdGen_apply {N ℓ : ℕ} (hℓ : ℓ < N)
    (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (f : (Fin (N - 1) → Bool) → ℝ)
    (eta : Fin (N - 1) → Bool) :
    nonrevExclBdGen hℓ cL cR f eta =
      (N : ℝ) * (∑ j : Fin ℓ,
          cR j (rightBdWindow hℓ eta) * (f (flipSite (rightBdIdx hℓ j) eta) - f eta)) +
        (N : ℝ) * (∑ j : Fin ℓ,
          cL j (leftBdWindow hℓ eta) * (f (flipSite (leftBdIdx hℓ j) eta) - f eta)) := by
  rw [nonrevExclBdGen_def, ProbabilityTheory.jumpGenerator_apply]
  simp_rw [nonrevExclBdRate_apply, add_mul]; rw [Finset.sum_add_distrib]
  congr 1 <;> (simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp)

/-- Total rate kernel `q_N = q^{bulk}_N + q^{bd}_N` on `Ω_N`. -/
def nonrevExclRate {N ℓ : ℕ} (hℓ : ℓ < N) (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) :
    (Fin (N - 1) → Bool) → (Fin (N - 1) → Bool) → ℝ :=
  nonrevExclBulkRate N + nonrevExclBdRate hℓ cL cR
/-- Definitional expansion of `nonrevExclRate`. -/
theorem nonrevExclRate_def {N ℓ : ℕ} (hℓ : ℓ < N) (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) :
    nonrevExclRate hℓ cL cR = nonrevExclBulkRate N + nonrevExclBdRate hℓ cL cR := by rfl
/-- Pointwise evaluation of `nonrevExclRate`. -/
@[simp, grind =] theorem nonrevExclRate_apply {N ℓ : ℕ} (hℓ : ℓ < N)
    (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (eta eta' : Fin (N - 1) → Bool) :
    nonrevExclRate hℓ cL cR eta eta' =
       nonrevExclBulkRate N eta eta' + nonrevExclBdRate hℓ cL cR eta eta' := by rfl

/-- Total Markov generator `L_N = L^{bulk}_N + L^{bd}_N` on `Ω_N`. -/
def nonrevExclGen {N ℓ : ℕ} (hℓ : ℓ < N) (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (f : (Fin (N - 1) → Bool) → ℝ) (eta : Fin (N - 1) → Bool) : ℝ :=
  ProbabilityTheory.jumpGenerator (nonrevExclRate hℓ cL cR) f eta
/-- Definitional expansion of `nonrevExclGen`. -/
theorem nonrevExclGen_def {N ℓ : ℕ} (hℓ : ℓ < N) (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (f : (Fin (N - 1) → Bool) → ℝ) :
    nonrevExclGen hℓ cL cR f = ProbabilityTheory.jumpGenerator (nonrevExclRate hℓ cL cR) f := by
  rfl

/-- Additive decomposition `L_N = L^{bulk}_N + L^{bd}_N` into bulk and boundary generators. -/
@[simp, grind =] theorem nonrevExclGen_eq_add {N ℓ : ℕ} (hℓ : ℓ < N)
    (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (f : (Fin (N - 1) → Bool) → ℝ)
    (eta : Fin (N - 1) → Bool) :
    nonrevExclGen hℓ cL cR f eta =
      nonrevExclBulkGen N f eta + nonrevExclBdGen hℓ cL cR f eta := by
  rw [nonrevExclGen_def, nonrevExclRate_def, ProbabilityTheory.jumpGenerator_add_left,
    Pi.add_apply, ← nonrevExclBulkGen_def, ← nonrevExclBdGen_def]

/-- Standard 1-site reversible Glauber reservoir rate parameterized by chemical potential `l`. -/
def revExclRate (l : ℝ) : Fin 1 → (Fin 1 → Bool) → ℝ :=
  fun _ w ↦ if w 0 then 1 / (1 + Real.exp l) else Real.exp l / (1 + Real.exp l)
/-- Definitional expansion of `revExclRate`. -/
theorem revExclRate_def (l : ℝ) : revExclRate l = fun (_ : Fin 1) (w : Fin 1 → Bool) ↦
    if w 0 then 1 / (1 + Real.exp l) else Real.exp l / (1 + Real.exp l) := by rfl
/-- Pointwise evaluation of `revExclRate`. -/
@[simp, grind =] theorem revExclRate_apply (l : ℝ) (j : Fin 1) (w : Fin 1 → Bool) :
    revExclRate l j w = if w 0 then 1 / (1 + Real.exp l) else Real.exp l / (1 + Real.exp l) := by
  rfl

/-- When `ℓ = 1`, `nonrevExclBdGen` with `revExclRate lL` and `revExclRate lR` specializes to the
reversible 1-site birth-and-death exclusion boundary generator at `x = 1/N` and `x = 1 - 1/N`. -/
theorem nonrevExclBdGen_one_eq_revExcl {N : ℕ} (h1 : 1 < N) (lL lR : ℝ)
    (f : (Fin (N - 1) → Bool) → ℝ) (eta : Fin (N - 1) → Bool) :
    nonrevExclBdGen h1 (revExclRate lL) (revExclRate lR) f eta =
      (N : ℝ) *
        (occVal (eta (rightBdIdx h1 0)) * (1 / (1 + Real.exp lR)) *
            (f (Function.update eta (rightBdIdx h1 0) false) - f eta) +
          (1 - occVal (eta (rightBdIdx h1 0))) * (Real.exp lR / (1 + Real.exp lR)) *
            (f (Function.update eta (rightBdIdx h1 0) true) - f eta)) +
      (N : ℝ) *
        (occVal (eta (leftBdIdx h1 0)) * (1 / (1 + Real.exp lL)) *
            (f (Function.update eta (leftBdIdx h1 0) false) - f eta) +
          (1 - occVal (eta (leftBdIdx h1 0))) * (Real.exp lL / (1 + Real.exp lL)) *
            (f (Function.update eta (leftBdIdx h1 0) true) - f eta)) := by
  rw [nonrevExclBdGen_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  congr 1
  · cases hR : eta (rightBdIdx h1 0) <;> simp [flipSite_def, hR]
  · cases hL : eta (leftBdIdx h1 0) <;> simp [flipSite_def, hL]

end MicroscopicDynamics

/-! ### 2. Bulk Canonical Uniform & Product Bernoulli Measures vs. Non-Reversible Boundary -/

section BulkVsBoundaryMeasures

/-- Total number of occupied sites in a Boolean configuration `eta : Fin m → Bool`. -/
def particleCount {m : ℕ} (eta : Fin m → Bool) : ℕ := ∑ i : Fin m, if eta i then 1 else 0
/-- Definitional expansion of `particleCount`. -/
theorem particleCount_def {m : ℕ} (eta : Fin m → Bool) :
    particleCount eta = ∑ i : Fin m, if eta i then 1 else 0 := by rfl

/-- Nearest-neighbor exchanges preserve total particle number. -/
@[simp, grind =] theorem particleCount_swapSites {m : ℕ} (x y : Fin m) (eta : Fin m → Bool) :
    particleCount (swapSites x y eta) = particleCount eta := by
  rw [particleCount_def, particleCount_def]
  exact Equiv.Perm.sum_comp (Equiv.swap x y) Finset.univ
    (fun i ↦ if eta i then 1 else 0) (by simp)

/-- Finite set of all `m`-site exclusion configurations containing exactly `M` particles. -/
def fixedCountFinset (m M : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun eta ↦ particleCount eta = M
/-- Definitional expansion of `fixedCountFinset`. -/
theorem fixedCountFinset_def (m M : ℕ) :
    fixedCountFinset m M = Finset.univ.filter fun eta ↦ particleCount eta = M := by rfl
/-- Membership characterization for `fixedCountFinset`. -/
@[simp, grind =] theorem mem_fixedCountFinset {m M : ℕ} {eta : Fin m → Bool} :
    eta ∈ fixedCountFinset m M ↔ particleCount eta = M := by simp [fixedCountFinset_def]

/-- Canonical uniform measure on `m`-site configurations with fixed particle count `M`. -/
def fixedCountUniformMeasure (m M : ℕ) : Measure (Fin m → Bool) :=
  ENNReal.ofReal (((fixedCountFinset m M).card : ℝ)⁻¹) •
    Measure.count.restrict (fixedCountFinset m M : Set (Fin m → Bool))
/-- Definitional expansion of `fixedCountUniformMeasure`. -/
theorem fixedCountUniformMeasure_def (m M : ℕ) :
    fixedCountUniformMeasure m M = ENNReal.ofReal (((fixedCountFinset m M).card : ℝ)⁻¹) •
      Measure.count.restrict (fixedCountFinset m M : Set (Fin m → Bool)) := by rfl

/-- Every `fixedCountUniformMeasure m M` is a finite measure. -/
instance isFiniteMeasure_fixedCountUniformMeasure (m M : ℕ) :
    IsFiniteMeasure (fixedCountUniformMeasure m M) := by
  rw [fixedCountUniformMeasure_def]
  exact (Measure.count.restrict _).smul_finite ENNReal.ofReal_ne_top

private lemma particleCount_prefix {m M : ℕ} (hM : M ≤ m) :
    particleCount (fun i : Fin m ↦ decide (i.1 < M)) = M := by
  rw [particleCount_def]
  have hbij : (Finset.univ.filter fun i : Fin m ↦ i.1 < M).card =
      (Finset.univ : Finset (Fin M)).card := by
    refine Finset.card_bij
      (fun (i : Fin m) (hi : i ∈ Finset.univ.filter fun i : Fin m ↦ i.1 < M) ↦
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin M))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
  rw [Finset.card_fin] at hbij
  simpa [Finset.sum_boole] using hbij

/-- Whenever `M ≤ m`, `fixedCountUniformMeasure m M` is a probability measure. -/
theorem isProbabilityMeasure_fixedCountUniformMeasure {m M : ℕ} (hM : M ≤ m) :
    IsProbabilityMeasure (fixedCountUniformMeasure m M) := by
  refine ⟨?_⟩
  have hmem : (fun i : Fin m ↦ decide (i.1 < M)) ∈ fixedCountFinset m M :=
    mem_fixedCountFinset.mpr (particleCount_prefix hM)
  have hpos : (0 : ℝ) < (fixedCountFinset m M).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  rw [fixedCountUniformMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.count_apply_finset, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

private lemma measureReal_singleton_fixedCountUniformMeasure (m M : ℕ) (eta : Fin m → Bool) :
    (fixedCountUniformMeasure m M).real {eta} =
      if particleCount eta = M then ((fixedCountFinset m M).card : ℝ)⁻¹ else 0 := by
  rw [Measure.real_def, fixedCountUniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton eta)]
  by_cases h : eta ∈ fixedCountFinset m M
  · have hinter : ({eta} ∩ (fixedCountFinset m M : Set (Fin m → Bool))) = {eta} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)
    rw [hinter, Measure.count_singleton, mul_one,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_fixedCountFinset.mp h) hnot]
  · have hinter : ({eta} ∩ (fixedCountFinset m M : Set (Fin m → Bool))) = ∅ :=
      Set.singleton_inter_eq_empty.mpr h
    rw [hinter, measure_empty, mul_zero, ENNReal.toReal_zero,
      ite_eq_right_iff.mpr fun hmem ↦ absurd (mem_fixedCountFinset.mpr hmem) h]

/-- Homogeneous product Bernoulli measure on `m`-site configurations with marginal density `p`. -/
def bernoulliProdMeasure (m : ℕ) (p : unitInterval) : Measure (Fin m → Bool) :=
  Measure.pi fun _ : Fin m ↦ ProbabilityTheory.bernoulliMeasure true false p
/-- Definitional expansion of `bernoulliProdMeasure`. -/
theorem bernoulliProdMeasure_def (m : ℕ) (p : unitInterval) :
    bernoulliProdMeasure m p =
      Measure.pi fun _ : Fin m ↦ ProbabilityTheory.bernoulliMeasure true false p := by rfl

/-- Every homogeneous product Bernoulli measure `bernoulliProdMeasure m p` is a probability
measure. -/
instance isProbabilityMeasure_bernoulliProdMeasure (m : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliProdMeasure m p) := by
  rw [bernoulliProdMeasure_def]; infer_instance

private lemma measureReal_singleton_bernoulliMeasure (p : unitInterval) (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {b} =
      if b then (p : ℝ) else 1 - (p : ℝ) := by
  rw [Measure.real_def]
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
      (measurableSet_singleton false) (by simp) (by simp)]; simp [unitInterval.coe_symm_eq]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton true) (by simp) (by simp)]; simp

/-- Singleton probability mass of `bernoulliProdMeasure m p`. -/
theorem measureReal_singleton_bernoulliProdMeasure (m : ℕ) (p : unitInterval)
    (eta : Fin m → Bool) :
    (bernoulliProdMeasure m p).real {eta} =
      ∏ i : Fin m, (if eta i then (p : ℝ) else 1 - (p : ℝ)) := by
  rw [Measure.real_def, bernoulliProdMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.real_def, measureReal_singleton_bernoulliMeasure]

/-- Swapping two coordinates leaves singleton masses of `bernoulliProdMeasure m p` unchanged. -/
theorem measureReal_singleton_bernoulliProdMeasure_swapSites (m : ℕ) (p : unitInterval)
    (x y : Fin m) (eta : Fin m → Bool) :
    (bernoulliProdMeasure m p).real {swapSites x y eta} =
      (bernoulliProdMeasure m p).real {eta} := by
  rw [measureReal_singleton_bernoulliProdMeasure, measureReal_singleton_bernoulliProdMeasure]
  exact Equiv.Perm.prod_comp (Equiv.swap x y) Finset.univ
    (fun i ↦ if eta i then (p : ℝ) else 1 - (p : ℝ)) (by simp)

private lemma exists_swapSites_of_symmExclWindowRate_ne_zero {m : ℕ} {eta eta' : Fin m → Bool}
    (hne : symmExclWindowRate m eta eta' ≠ 0) :
    ∃ x y : Fin m, eta' = swapSites x y eta := by
  rw [symmExclWindowRate_apply] at hne
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  split_ifs at hy with h <;> [exact ⟨x, y, h.2.2.2⟩; exact absurd rfl hy]

/-- Pure bulk symmetric exclusion on a finite `k`-site window is reversible with respect to every
fixed-particle-count canonical uniform measure `fixedCountUniformMeasure k M`. -/
theorem isJumpReversible_fixedCountUniformMeasure (k M : ℕ) :
    ProbabilityTheory.IsJumpReversible (fixedCountUniformMeasure k M) (symmExclWindowRate k) := by
  rw [ProbabilityTheory.isJumpReversible_iff]
  intro eta eta' _
  by_cases h0 : symmExclWindowRate k eta eta' = 0
  · have h0' : symmExclWindowRate k eta' eta = 0 := by rw [← symmExclWindowRate_symm, h0]
    rw [h0, h0', mul_zero, mul_zero]
  · obtain ⟨x, y, rfl⟩ := exists_swapSites_of_symmExclWindowRate_ne_zero h0
    rw [measureReal_singleton_fixedCountUniformMeasure,
      measureReal_singleton_fixedCountUniformMeasure, particleCount_swapSites,
      symmExclWindowRate_symm]

/-- Pure bulk symmetric exclusion on a finite `k`-site window is invariant with respect to every
fixed-particle-count canonical uniform measure `fixedCountUniformMeasure k M`. -/
theorem isJumpInvariant_fixedCountUniformMeasure (k M : ℕ) :
    ProbabilityTheory.IsJumpInvariant (fixedCountUniformMeasure k M) (symmExclWindowRate k) :=
  (isJumpReversible_fixedCountUniformMeasure k M).isJumpInvariant

/-- Pure bulk symmetric exclusion on a finite `k`-site window is reversible with respect to every
homogeneous product Bernoulli measure `bernoulliProdMeasure k p`. -/
theorem isJumpReversible_bernoulliProdMeasure_symmExclWindow (k : ℕ) (p : unitInterval) :
    ProbabilityTheory.IsJumpReversible (bernoulliProdMeasure k p) (symmExclWindowRate k) := by
  rw [ProbabilityTheory.isJumpReversible_iff]
  intro eta eta' _
  by_cases h0 : symmExclWindowRate k eta eta' = 0
  · have h0' : symmExclWindowRate k eta' eta = 0 := by rw [← symmExclWindowRate_symm, h0]
    rw [h0, h0', mul_zero, mul_zero]
  · obtain ⟨x, y, rfl⟩ := exists_swapSites_of_symmExclWindowRate_ne_zero h0
    rw [measureReal_singleton_bernoulliProdMeasure_swapSites, symmExclWindowRate_symm]

/-- Pure bulk symmetric exclusion on a finite `k`-site window is invariant with respect to every
homogeneous product Bernoulli measure `bernoulliProdMeasure k p`. -/
theorem isJumpInvariant_bernoulliProdMeasure_symmExclWindow (k : ℕ) (p : unitInterval) :
    ProbabilityTheory.IsJumpInvariant (bernoulliProdMeasure k p) (symmExclWindowRate k) :=
  (isJumpReversible_bernoulliProdMeasure_symmExclWindow k p).isJumpInvariant

/-- `nonrevExclBulkRate N` is reversible with respect to `bernoulliProdMeasure (N - 1) p`. -/
theorem isJumpReversible_bernoulliProdMeasure_nonrevExclBulkRate (N : ℕ) (p : unitInterval) :
    ProbabilityTheory.IsJumpReversible
      (bernoulliProdMeasure (N - 1) p) (nonrevExclBulkRate N) := by
  rw [nonrevExclBulkRate_def]
  exact (isJumpReversible_bernoulliProdMeasure_symmExclWindow (N - 1) p).smul ((N : ℝ) ^ 2)

/-- `nonrevExclBulkRate N` is invariant with respect to `bernoulliProdMeasure (N - 1) p`. -/
theorem isJumpInvariant_bernoulliProdMeasure_nonrevExclBulkRate (N : ℕ) (p : unitInterval) :
    ProbabilityTheory.IsJumpInvariant (bernoulliProdMeasure (N - 1) p) (nonrevExclBulkRate N) :=
  (isJumpReversible_bernoulliProdMeasure_nonrevExclBulkRate N p).isJumpInvariant

/-- Equilibrium Fermi–Dirac reservoir density `e^l / (1 + e^l) ∈ [0, 1]`. -/
def logisticDensity (l : ℝ) : unitInterval :=
  ⟨Real.exp l / (1 + Real.exp l), by
    have hexp : 0 < Real.exp l := Real.exp_pos l
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
/-- Real coercion of `logisticDensity`. -/
@[simp, grind =] theorem coe_logisticDensity (l : ℝ) :
    ((logisticDensity l : unitInterval) : ℝ) = Real.exp l / (1 + Real.exp l) := by rfl

private lemma single_site_glauber_balance {m : ℕ} (l : ℝ) (k : Fin m) (eta : Fin m → Bool) :
    (bernoulliProdMeasure m (logisticDensity l)).real {eta} *
        (if eta k then 1 / (1 + Real.exp l) else Real.exp l / (1 + Real.exp l)) =
      (bernoulliProdMeasure m (logisticDensity l)).real {flipSite k eta} *
        (if flipSite k eta k then 1 / (1 + Real.exp l) else Real.exp l / (1 + Real.exp l)) := by
  rw [measureReal_singleton_bernoulliProdMeasure, measureReal_singleton_bernoulliProdMeasure,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest :
      (∏ i ∈ Finset.univ.erase k,
          (if flipSite k eta i then ((logisticDensity l : unitInterval) : ℝ)
            else 1 - ((logisticDensity l : unitInterval) : ℝ))) =
        ∏ i ∈ Finset.univ.erase k,
          (if eta i then ((logisticDensity l : unitInterval) : ℝ)
            else 1 - ((logisticDensity l : unitInterval) : ℝ)) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hrest, coe_logisticDensity]
  have hden : 1 + Real.exp l ≠ 0 := by linarith [Real.exp_pos l]
  cases hk : eta k <;> (simp [hk]; field_simp [hden]; ring)

/-- For `ℓ = 1` and equal left/right chemical potentials `l`, the full exclusion generator
`nonrevExclRate` is reversible under `bernoulliProdMeasure (N - 1) (logisticDensity l)`. -/
theorem isJumpReversible_nonrevExclRate_one {N : ℕ} (h1 : 1 < N) (l : ℝ) :
    ProbabilityTheory.IsJumpReversible
      (bernoulliProdMeasure (N - 1) (logisticDensity l))
      (nonrevExclRate h1 (revExclRate l) (revExclRate l)) := by
  rw [nonrevExclRate_def]
  refine (isJumpReversible_bernoulliProdMeasure_nonrevExclBulkRate N (logisticDensity l)).add ?_
  rw [ProbabilityTheory.isJumpReversible_iff]
  intro eta eta' _
  simp only [nonrevExclBdRate_apply, Fin.sum_univ_one, revExclRate_apply, rightBdWindow_apply,
    leftBdWindow_apply]
  have hflip (k : Fin (N - 1)) :
      (bernoulliProdMeasure (N - 1) (logisticDensity l)).real {eta} *
          (if eta' = flipSite k eta then
            if eta k then 1 / (1 + Real.exp l) else Real.exp l / (1 + Real.exp l) else 0) =
        (bernoulliProdMeasure (N - 1) (logisticDensity l)).real {eta'} *
          (if eta = flipSite k eta' then
            if eta' k then 1 / (1 + Real.exp l) else Real.exp l / (1 + Real.exp l) else 0) := by
    by_cases heq : eta' = flipSite k eta
    · subst heq
      have hsymm : eta = flipSite k (flipSite k eta) := (flipSite_flipSite _ _).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hsymm h]
      exact single_site_glauber_balance l k eta
    · have heq' : eta ≠ flipSite k eta' := fun h ↦ heq (by rw [h, flipSite_flipSite])
      simp [heq, heq']
  linear_combination (N : ℝ) * hflip (rightBdIdx h1 0) + (N : ℝ) * hflip (leftBdIdx h1 0)

/-- Coordinate-splitting expectation formula on `bernoulliProdMeasure m p`. -/
private theorem integral_bernoulliProdMeasure_split_coord {m : ℕ} (j : Fin m) (p : unitInterval)
    (F : (Fin m → Bool) → ℝ) :
    ∫ eta, F eta ∂(bernoulliProdMeasure m p) =
      (p : ℝ) * (∫ eta, F (Function.update eta j true) ∂(bernoulliProdMeasure m p)) +
        (1 - (p : ℝ)) * (∫ eta, F (Function.update eta j false) ∂(bernoulliProdMeasure m p)) := by
  have hint (G : (Fin m → Bool) → ℝ) : Integrable G (bernoulliProdMeasure m p) :=
    Integrable.of_finite
  rw [integral_fintype (hint F), integral_fintype (hint _), integral_fintype (hint _)]
  simp only [smul_eq_mul, measureReal_singleton_bernoulliProdMeasure]
  let wRest : (Fin m → Bool) → ℝ := fun eta ↦
    ∏ i ∈ Finset.univ.erase j, (if eta i then (p : ℝ) else 1 - (p : ℝ))
  have hw (eta : Fin m → Bool) :
      (∏ i : Fin m, (if eta i then (p : ℝ) else 1 - (p : ℝ))) =
        (if eta j then (p : ℝ) else 1 - (p : ℝ)) * wRest eta :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  have hwRest_upd (eta : Fin m → Bool) (b : Bool) :
      wRest (Function.update eta j b) = wRest eta :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hpart (G : (Fin m → Bool) → ℝ) :
      (∑ eta : Fin m → Bool,
          (∏ i : Fin m, (if eta i then (p : ℝ) else 1 - (p : ℝ))) * G eta) =
        ∑ eta ∈ Finset.univ.filter (fun eta : Fin m → Bool ↦ eta j = false),
          wRest eta * ((p : ℝ) * G (Function.update eta j true) +
            (1 - (p : ℝ)) * G (Function.update eta j false)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun eta : Fin m → Bool ↦ eta j = false)]
    have hbij :
        (∑ eta ∈ Finset.univ.filter (fun eta : Fin m → Bool ↦ ¬ eta j = false),
            (∏ i : Fin m, (if eta i then (p : ℝ) else 1 - (p : ℝ))) * G eta) =
          ∑ eta ∈ Finset.univ.filter (fun eta : Fin m → Bool ↦ eta j = false),
            (p : ℝ) * wRest eta * G (Function.update eta j true) := by
      refine Finset.sum_bij (fun eta _ ↦ Function.update eta j false) (fun _ _ ↦ by simp) ?_ ?_ ?_
      · intro eta₁ h₁ eta₂ h₂ heq
        have ht₁ : eta₁ j = true := by simpa using (Finset.mem_filter.mp h₁).2
        have ht₂ : eta₂ j = true := by simpa using (Finset.mem_filter.mp h₂).2
        ext i; by_cases hij : i = j
        · subst hij; rw [ht₁, ht₂]
        · simpa [hij] using congrFun heq i
      · intro eta₀ h₀
        have hf₀ : eta₀ j = false := (Finset.mem_filter.mp h₀).2
        refine ⟨Function.update eta₀ j true, by simp, ?_⟩
        ext i; by_cases hij : i = j
        · subst hij; simp [hf₀]
        · simp [hij]
      · intro eta heta
        have ht : eta j = true := by simpa using (Finset.mem_filter.mp heta).2
        have heq_eta : Function.update (Function.update eta j false) j true = eta := by
          ext i; by_cases hij : i = j
          · subst hij; simp [ht]
          · simp [hij]
        rw [hw eta, ht]; simp only [↓reduceIte]; rw [hwRest_upd, heq_eta, mul_assoc]
    have hfalse :
        (∑ eta ∈ Finset.univ.filter (fun eta : Fin m → Bool ↦ eta j = false),
            (∏ i : Fin m, (if eta i then (p : ℝ) else 1 - (p : ℝ))) * G eta) =
          ∑ eta ∈ Finset.univ.filter (fun eta : Fin m → Bool ↦ eta j = false),
            (1 - (p : ℝ)) * wRest eta * G (Function.update eta j false) := by
      refine Finset.sum_congr rfl fun eta heta ↦ ?_
      have hf : eta j = false := (Finset.mem_filter.mp heta).2
      have heq_eta : Function.update eta j false = eta := by
        ext i; by_cases hij : i = j
        · subst hij; simp [hf]
        · simp [hij]
      have hG : G eta = G (Function.update eta j false) := congrArg G heq_eta.symm
      rw [hw eta, hf, hG]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfalse, hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpart F, hpart (fun eta ↦ F (Function.update eta j true)),
    hpart (fun eta ↦ F (Function.update eta j false)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Function.update_idem]; ring

/-- Explicit range-`2` neighbor-dependent boundary jump rate `cL_ex`: site `0` flips `1 → 0` at
rate `1` and `0 → 1` at rate `1 + η_1` depending on its neighbor, while site `1` never flips. -/
def cL_ex : Fin 2 → (Fin 2 → Bool) → ℝ :=
  fun j eta ↦ if j = 0 then (if eta 0 then 1 else 1 + occVal (eta 1)) else 0
/-- Definitional expansion of `cL_ex`. -/
theorem cL_ex_def : cL_ex = fun (j : Fin 2) (eta : Fin 2 → Bool) ↦
    if j = 0 then (if eta 0 then 1 else 1 + occVal (eta 1)) else 0 := by rfl
/-- Evaluation of `cL_ex` at site `0`. -/
@[simp, grind =] theorem cL_ex_zero (eta : Fin 2 → Bool) :
    cL_ex 0 eta = if eta 0 then 1 else 1 + occVal (eta 1) := by rfl
/-- Evaluation of `cL_ex` at site `1`. -/
@[simp, grind =] theorem cL_ex_one (eta : Fin 2 → Bool) : cL_ex 1 eta = 0 := by rfl

/-- Nonnegativity of `cL_ex` on all indices and configurations. -/
theorem cL_ex_nonneg (j : Fin 2) (eta : Fin 2 → Bool) : 0 ≤ cL_ex j eta := by
  fin_cases j
  · simp only [Fin.zero_eta, cL_ex_zero]
    split_ifs <;> [norm_num; linarith [occVal_nonneg (eta 1)]]
  · simp

private lemma integral_bdGen_cL_ex_site0 {N : ℕ} (h2 : 2 < N) (p : unitInterval) :
    ∫ eta, nonrevExclBdGen h2 cL_ex 0 (fun w ↦ occVal (w (leftBdIdx h2 0))) eta
      ∂(bernoulliProdMeasure (N - 1) p) = (N : ℝ) * (1 - (p : ℝ) - (p : ℝ) ^ 2) := by
  have hx01 : leftBdIdx h2 0 ≠ leftBdIdx h2 1 := fun h ↦ by simpa using congrArg Fin.val h
  let g : (Fin (N - 1) → Bool) → ℝ := fun w ↦ occVal (w (leftBdIdx h2 0))
  rw [integral_bernoulliProdMeasure_split_coord (leftBdIdx h2 0) p,
    integral_bernoulliProdMeasure_split_coord (leftBdIdx h2 1) p
      (fun eta ↦ nonrevExclBdGen h2 cL_ex 0 g (Function.update eta (leftBdIdx h2 0) true)),
    integral_bernoulliProdMeasure_split_coord (leftBdIdx h2 1) p
      (fun eta ↦ nonrevExclBdGen h2 cL_ex 0 g (Function.update eta (leftBdIdx h2 0) false))]
  have hval (b0 b1 : Bool) (eta : Fin (N - 1) → Bool) :
      nonrevExclBdGen h2 cL_ex 0 g
          (Function.update (Function.update eta (leftBdIdx h2 1) b1) (leftBdIdx h2 0) b0) =
        (N : ℝ) * ((if b0 then 1 else 1 + occVal b1) * (occVal (!b0) - occVal b0)) := by
    rw [nonrevExclBdGen_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [g, hx01.symm]
  simp_rw [hval]
  simp [integral_const]
  ring

private lemma integral_bdGen_cL_ex_corr {N : ℕ} (h2 : 2 < N) (p : unitInterval) :
    ∫ eta, nonrevExclBdGen h2 cL_ex 0
        (fun w ↦ occVal (w (leftBdIdx h2 0)) * occVal (w (leftBdIdx h2 1))) eta
      ∂(bernoulliProdMeasure (N - 1) p) = (N : ℝ) * (p : ℝ) * (2 - 3 * (p : ℝ)) := by
  have hx01 : leftBdIdx h2 0 ≠ leftBdIdx h2 1 := fun h ↦ by simpa using congrArg Fin.val h
  let g : (Fin (N - 1) → Bool) → ℝ :=
    fun w ↦ occVal (w (leftBdIdx h2 0)) * occVal (w (leftBdIdx h2 1))
  rw [integral_bernoulliProdMeasure_split_coord (leftBdIdx h2 0) p,
    integral_bernoulliProdMeasure_split_coord (leftBdIdx h2 1) p
      (fun eta ↦ nonrevExclBdGen h2 cL_ex 0 g (Function.update eta (leftBdIdx h2 0) true)),
    integral_bernoulliProdMeasure_split_coord (leftBdIdx h2 1) p
      (fun eta ↦ nonrevExclBdGen h2 cL_ex 0 g (Function.update eta (leftBdIdx h2 0) false))]
  have hval (b0 b1 : Bool) (eta : Fin (N - 1) → Bool) :
      nonrevExclBdGen h2 cL_ex 0 g
          (Function.update (Function.update eta (leftBdIdx h2 1) b1) (leftBdIdx h2 0) b0) =
        (N : ℝ) *
          ((if b0 then 1 else 1 + occVal b1) * ((occVal (!b0) - occVal b0) * occVal b1)) := by
    rw [nonrevExclBdGen_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    cases b0 <;> cases b1 <;> simp [g, hx01.symm]
  simp_rw [hval]
  simp [integral_const]
  ring

/-- Bulk-vs-boundary stationary-state conflict: for `N > 2` and ANY density `p ∈ [0, 1]`,
`bernoulliProdMeasure (N - 1) p` is NOT invariant for `nonrevExclBdRate h2 cL_ex 0`. -/
theorem not_isJumpInvariant_bernoulliProdMeasure_nonrevExclBdRate {N : ℕ} (h2 : 2 < N)
    (p : unitInterval) :
    ¬ ProbabilityTheory.IsJumpInvariant
        (bernoulliProdMeasure (N - 1) p) (nonrevExclBdRate h2 cL_ex 0) := by
  rw [ProbabilityTheory.isJumpInvariant_iff]
  intro hinv
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := hinv (fun w ↦ occVal (w (leftBdIdx h2 0)))
  simp_rw [← nonrevExclBdGen_def] at h1; rw [integral_bdGen_cL_ex_site0 h2 p] at h1
  have h2_eq := hinv (fun w ↦ occVal (w (leftBdIdx h2 0)) * occVal (w (leftBdIdx h2 1)))
  simp_rw [← nonrevExclBdGen_def] at h2_eq; rw [integral_bdGen_cL_ex_corr h2 p] at h2_eq
  have hp1 : 1 - (p : ℝ) - (p : ℝ) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hN
  have hNprod : (N : ℝ) * ((p : ℝ) * (2 - 3 * (p : ℝ))) = 0 := by linarith
  have hp2 : (p : ℝ) * (2 - 3 * (p : ℝ)) = 0 := (mul_eq_zero.mp hNprod).resolve_left hN
  rcases mul_eq_zero.mp hp2 with hp0 | hp23 <;> nlinarith

/-- Consequently, for `N > 2` and ANY density `p ∈ [0, 1]`, no homogeneous product Bernoulli
measure is invariant for the full generator `nonrevExclRate h2 cL_ex 0`. -/
theorem not_isJumpInvariant_bernoulliProdMeasure_nonrevExclRate {N : ℕ} (h2 : 2 < N)
    (p : unitInterval) :
    ¬ ProbabilityTheory.IsJumpInvariant
        (bernoulliProdMeasure (N - 1) p) (nonrevExclRate h2 cL_ex 0) := by
  intro hinv
  apply not_isJumpInvariant_bernoulliProdMeasure_nonrevExclBdRate h2 p
  rw [ProbabilityTheory.isJumpInvariant_iff]; intro g
  have htot := hinv.integral_jumpGenerator_eq_zero g
  have hbulk := (isJumpInvariant_bernoulliProdMeasure_nonrevExclBulkRate N p)
    |>.integral_jumpGenerator_eq_zero g
  have hadd : (fun x ↦ ProbabilityTheory.jumpGenerator (nonrevExclRate h2 cL_ex 0) g x) =
      fun x ↦ ProbabilityTheory.jumpGenerator (nonrevExclBulkRate N) g x +
        ProbabilityTheory.jumpGenerator (nonrevExclBdRate h2 cL_ex 0) g x := by
    ext x; rw [nonrevExclRate_def, ProbabilityTheory.jumpGenerator_add_left, Pi.add_apply]
  rw [hadd, integral_add Integrable.of_finite Integrable.of_finite, hbulk, zero_add] at htot
  exact htot

end BulkVsBoundaryMeasures

/-! ### 3. Macroscopic Medium, Bulk Hamiltonian, and Boundary Moment Factorization -/

section MacroscopicHamiltonians

/-- Left-boundary moment functional `ℳ^{bd, 0}_ρ(p)` under `bernoulliProdMeasure ℓ rho`. -/
def nonrevBdMomentLeft {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval)
    (p : ℝ) : ℝ :=
  ∑ j : Fin ℓ, ∫ eta,
    cL j eta * (Real.exp (p * (1 - 2 * occVal (eta j))) - 1) ∂(bernoulliProdMeasure ℓ rho)
/-- Definitional expansion of `nonrevBdMomentLeft`. -/
theorem nonrevBdMomentLeft_def {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval)
    (p : ℝ) : nonrevBdMomentLeft cL rho p = ∑ j : Fin ℓ, ∫ eta,
      cL j eta * (Real.exp (p * (1 - 2 * occVal (eta j))) - 1) ∂(bernoulliProdMeasure ℓ rho) := by
  rfl
/-- Vanishing of `nonrevBdMomentLeft` at zero momentum `p = 0`. -/
@[simp, grind =] theorem nonrevBdMomentLeft_zero {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (rho : unitInterval) : nonrevBdMomentLeft cL rho 0 = 0 := by simp [nonrevBdMomentLeft_def]

/-- Right-boundary moment functional `ℳ^{bd, 1}_ρ(p)` under `bernoulliProdMeasure ℓ rho`. -/
def nonrevBdMomentRight {ℓ : ℕ} (cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval)
    (p : ℝ) : ℝ :=
  ∑ j : Fin ℓ, ∫ eta,
    cR j eta * (Real.exp (p * (1 - 2 * occVal (eta j))) - 1) ∂(bernoulliProdMeasure ℓ rho)
/-- Definitional expansion of `nonrevBdMomentRight`. -/
theorem nonrevBdMomentRight_def {ℓ : ℕ} (cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval)
    (p : ℝ) : nonrevBdMomentRight cR rho p = ∑ j : Fin ℓ, ∫ eta,
      cR j eta * (Real.exp (p * (1 - 2 * occVal (eta j))) - 1) ∂(bernoulliProdMeasure ℓ rho) := by
  rfl
/-- Vanishing of `nonrevBdMomentRight` at zero momentum `p = 0`. -/
@[simp, grind =] theorem nonrevBdMomentRight_zero {ℓ : ℕ} (cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (rho : unitInterval) : nonrevBdMomentRight cR rho 0 = 0 := by simp [nonrevBdMomentRight_def]

/-- Effective left-boundary creation rate `R^+_0(ρ)` with site `j` pinned to `false`. -/
def RPlusLeft {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval) : ℝ :=
  ∑ j : Fin ℓ, ∫ eta, cL j (Function.update eta j false) ∂(bernoulliProdMeasure ℓ rho)
/-- Definitional expansion of `RPlusLeft`. -/
theorem RPlusLeft_def {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval) :
    RPlusLeft cL rho = ∑ j : Fin ℓ,
      ∫ eta, cL j (Function.update eta j false) ∂(bernoulliProdMeasure ℓ rho) := by rfl

/-- Effective left-boundary annihilation rate `R^-_0(ρ)` with site `j` pinned to `true`. -/
def RMinusLeft {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval) : ℝ :=
  ∑ j : Fin ℓ, ∫ eta, cL j (Function.update eta j true) ∂(bernoulliProdMeasure ℓ rho)
/-- Definitional expansion of `RMinusLeft`. -/
theorem RMinusLeft_def {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval) :
    RMinusLeft cL rho = ∑ j : Fin ℓ,
      ∫ eta, cL j (Function.update eta j true) ∂(bernoulliProdMeasure ℓ rho) := by rfl

/-- Effective right-boundary creation rate `R^+_1(ρ)` with site `j` pinned to `false`. -/
def RPlusRight {ℓ : ℕ} (cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval) : ℝ :=
  ∑ j : Fin ℓ, ∫ eta, cR j (Function.update eta j false) ∂(bernoulliProdMeasure ℓ rho)
/-- Definitional expansion of `RPlusRight`. -/
theorem RPlusRight_def {ℓ : ℕ} (cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval) :
    RPlusRight cR rho = ∑ j : Fin ℓ,
      ∫ eta, cR j (Function.update eta j false) ∂(bernoulliProdMeasure ℓ rho) := by rfl

/-- Effective right-boundary annihilation rate `R^-_1(ρ)` with site `j` pinned to `true`. -/
def RMinusRight {ℓ : ℕ} (cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval) : ℝ :=
  ∑ j : Fin ℓ, ∫ eta, cR j (Function.update eta j true) ∂(bernoulliProdMeasure ℓ rho)
/-- Definitional expansion of `RMinusRight`. -/
theorem RMinusRight_def {ℓ : ℕ} (cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval) :
    RMinusRight cR rho = ∑ j : Fin ℓ,
      ∫ eta, cR j (Function.update eta j true) ∂(bernoulliProdMeasure ℓ rho) := by rfl

/-- Nonnegativity of `RPlusLeft` for nonnegative rate functions `cL`. -/
theorem RPlusLeft_nonneg {ℓ : ℕ} {cL : Fin ℓ → (Fin ℓ → Bool) → ℝ}
    (hcL : ∀ j w, 0 ≤ cL j w) (rho : unitInterval) : 0 ≤ RPlusLeft cL rho :=
  Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ hcL j _

/-- Nonnegativity of `RMinusLeft` for nonnegative rate functions `cL`. -/
theorem RMinusLeft_nonneg {ℓ : ℕ} {cL : Fin ℓ → (Fin ℓ → Bool) → ℝ}
    (hcL : ∀ j w, 0 ≤ cL j w) (rho : unitInterval) : 0 ≤ RMinusLeft cL rho :=
  Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ hcL j _

/-- Exact birth–death factorization of `nonrevBdMomentLeft` via product-measure independence. -/
theorem nonrevBdMomentLeft_eq {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval)
    (p : ℝ) :
    nonrevBdMomentLeft cL rho p =
      (1 - (rho : ℝ)) * RPlusLeft cL rho * (Real.exp p - 1) +
        (rho : ℝ) * RMinusLeft cL rho * (Real.exp (-p) - 1) := by
  rw [nonrevBdMomentLeft_def, RPlusLeft_def, RMinusLeft_def]
  have hterm (j : Fin ℓ) :
      (∫ eta, cL j eta * (Real.exp (p * (1 - 2 * occVal (eta j))) - 1)
          ∂(bernoulliProdMeasure ℓ rho)) =
        (1 - (rho : ℝ)) * (∫ eta, cL j (Function.update eta j false)
            ∂(bernoulliProdMeasure ℓ rho)) * (Real.exp p - 1) +
          (rho : ℝ) * (∫ eta, cL j (Function.update eta j true)
            ∂(bernoulliProdMeasure ℓ rho)) * (Real.exp (-p) - 1) := by
    rw [integral_bernoulliProdMeasure_split_coord j rho]
    simp only [Function.update_self, occVal_true, occVal_false]
    rw [show p * (1 - 2 * (1 : ℝ)) = -p by ring, show p * (1 - 2 * (0 : ℝ)) = p by ring,
      integral_mul_const, integral_mul_const]
    ring
  simp_rw [hterm]; rw [Finset.sum_add_distrib]; simp only [Finset.mul_sum, Finset.sum_mul]

/-- Exact birth–death factorization of `nonrevBdMomentRight` via product-measure independence. -/
theorem nonrevBdMomentRight_eq {ℓ : ℕ} (cR : Fin ℓ → (Fin ℓ → Bool) → ℝ) (rho : unitInterval)
    (p : ℝ) :
    nonrevBdMomentRight cR rho p =
      (1 - (rho : ℝ)) * RPlusRight cR rho * (Real.exp p - 1) +
        (rho : ℝ) * RMinusRight cR rho * (Real.exp (-p) - 1) :=
  nonrevBdMomentLeft_eq cR rho p

/-- Two-Dirac boundary jump measure `(1 - r) R^+(r) δ_1 + r R^-(r) δ_{-1}` on `[0, 1]`. -/
def nonrevBdJumpMeasure {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ) (r : ℝ) : Measure ℝ :=
  if hr : r ∈ Set.Icc (0 : ℝ) 1 then
    ENNReal.ofReal ((1 - r) * RPlusLeft c ⟨r, hr⟩) • Measure.dirac 1 +
      ENNReal.ofReal (r * RMinusLeft c ⟨r, hr⟩) • Measure.dirac (-1)
  else 0
/-- Definitional expansion of `nonrevBdJumpMeasure`. -/
theorem nonrevBdJumpMeasure_def {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ) (r : ℝ) :
    nonrevBdJumpMeasure c r = if hr : r ∈ Set.Icc (0 : ℝ) 1 then
      ENNReal.ofReal ((1 - r) * RPlusLeft c ⟨r, hr⟩) • Measure.dirac 1 +
        ENNReal.ofReal (r * RMinusLeft c ⟨r, hr⟩) • Measure.dirac (-1) else 0 := by rfl

/-- Evaluation of `nonrevBdJumpMeasure` on `[0, 1]`. -/
theorem nonrevBdJumpMeasure_of_mem {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    nonrevBdJumpMeasure c r =
      ENNReal.ofReal ((1 - r) * RPlusLeft c ⟨r, hr⟩) • Measure.dirac 1 +
        ENNReal.ofReal (r * RMinusLeft c ⟨r, hr⟩) • Measure.dirac (-1) := by
  rw [nonrevBdJumpMeasure_def]; simp [hr]

/-- Every `nonrevBdJumpMeasure c r` is a finite measure. -/
instance isFiniteMeasure_nonrevBdJumpMeasure {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ) (r : ℝ) :
    IsFiniteMeasure (nonrevBdJumpMeasure c r) := by
  rw [nonrevBdJumpMeasure_def]; split_ifs
  · have h1 : IsFiniteMeasure (ENNReal.ofReal ((1 - r) * RPlusLeft c ⟨r, ‹_›⟩) •
        Measure.dirac (1 : ℝ)) := (Measure.dirac 1).smul_finite ENNReal.ofReal_ne_top
    have h2 : IsFiniteMeasure (ENNReal.ofReal (r * RMinusLeft c ⟨r, ‹_›⟩) •
        Measure.dirac (-1 : ℝ)) := (Measure.dirac (-1)).smul_finite ENNReal.ofReal_ne_top
    infer_instance
  · infer_instance

/-- Macroscopic 1D continuum `DiffusiveMedium 1` on `Ω = (0, 1)` associated with exclusion bulk
transport and range-`ℓ` boundary rate family `c` with coupling `kappa`. -/
def nonrevExclMedium {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) : DiffusiveMedium 1 where
  domain := MeasureTheory.euclideanInterval 0 1
  densityRange := Set.Ioo 0 1
  potentialRange := Set.univ
  kappa := kappa
  diffusivity _ := 1
  mobility r := (r * (1 - r)) • 1
  freeEnergy r := r * Real.log r + (1 - r) * Real.log (1 - r)
  bdJumpMeasure _ r := nonrevBdJumpMeasure c r

/-- Definitional expansion of `nonrevExclMedium`. -/
theorem nonrevExclMedium_def {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) :
    nonrevExclMedium c kappa =
      { domain := MeasureTheory.euclideanInterval 0 1, densityRange := Set.Ioo 0 1,
        potentialRange := Set.univ, kappa := kappa, diffusivity := fun _ ↦ 1,
        mobility := fun r ↦ (r * (1 - r)) • 1,
        freeEnergy := fun r ↦ r * Real.log r + (1 - r) * Real.log (1 - r),
        bdJumpMeasure := fun _ r ↦ nonrevBdJumpMeasure c r } := by rfl

private lemma hasDerivAt_exclFreeEnergy {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ s * Real.log s + (1 - s) * Real.log (1 - s))
      (Real.log (r / (1 - r))) r := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log r + r * r⁻¹) r :=
    (hasDerivAt_id r).mul (Real.hasDerivAt_log hr0)
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := HasDerivAt.const_sub 1 (hasDerivAt_id r)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s))
      ((-1) * Real.log (1 - r) + (1 - r) * ((1 - r)⁻¹ * (-1))) r :=
    hsub.mul ((Real.hasDerivAt_log hr1).comp r hsub)
  convert h1.add h2 using 1
  rw [Real.log_div hr0 hr1, mul_inv_cancel₀ hr0]
  have hcancel : (1 - r) * ((1 - r)⁻¹ * (-1)) = -1 := by field_simp [hr1]
  linarith

/-- On `(0, 1)`, `freeEnergyDeriv (nonrevExclMedium c kappa) r = log (r / (1 - r))`. -/
theorem freeEnergyDeriv_nonrevExclMedium {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    freeEnergyDeriv (nonrevExclMedium c kappa) r = Real.log (r / (1 - r)) := by
  rw [freeEnergyDeriv_def, nonrevExclMedium_def]; exact (hasDerivAt_exclFreeEnergy hr).deriv

/-- On `(0, 1)`, `freeEnergySecondDeriv (nonrevExclMedium c kappa) r = 1 / (r * (1 - r))`. -/
theorem freeEnergySecondDeriv_nonrevExclMedium {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    freeEnergySecondDeriv (nonrevExclMedium c kappa) r = 1 / (r * (1 - r)) := by
  rw [freeEnergySecondDeriv_def, nonrevExclMedium_def]
  have heq : deriv (fun s : ℝ ↦ s * Real.log s + (1 - s) * Real.log (1 - s)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ Real.log s - Real.log (1 - s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [(hasDerivAt_exclFreeEnergy hs).deriv, Real.log_div hs.1.ne' (sub_pos.mpr hs.2).ne']
  rw [Filter.EventuallyEq.deriv_eq heq]
  have hr0 : r ≠ 0 := hr.1.ne'
  have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := HasDerivAt.const_sub 1 (hasDerivAt_id r)
  have hd : HasDerivAt (fun s : ℝ ↦ Real.log s - Real.log (1 - s))
      (r⁻¹ - (1 - r)⁻¹ * (-1)) r :=
    (Real.hasDerivAt_log hr0).sub ((Real.hasDerivAt_log hr1).comp r hsub)
  rw [hd.deriv]; field_simp [hr0, hr1]; ring

/-- `nonrevExclMedium c kappa` satisfies the Einstein relation `D(r) = f''(r) • σ(r)`. -/
theorem hasEinsteinRelation_nonrevExclMedium {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) :
    HasEinsteinRelation (nonrevExclMedium c kappa) := by
  rw [hasEinsteinRelation_iff]; intro r hr
  rw [freeEnergySecondDeriv_nonrevExclMedium c kappa hr]; simp only [nonrevExclMedium_def]
  ext i j
  have hr0 : r ≠ 0 := hr.1.ne'
  have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  simp only [Matrix.smul_apply, smul_eq_mul]; field_simp [hr0, hr1]

private lemma posDef_smul_one_fin1 {s : ℝ} (hs : 0 < s) :
    (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
  rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Fin.sum_univ_one]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_one, star_trivial, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
  nlinarith [mul_self_pos.mpr hx0]

/-- `nonrevExclMedium c kappa` satisfies all bulk/medium regularity conditions of
`IsDiffusiveMedium`. -/
theorem isDiffusiveMedium_nonrevExclMedium {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    {kappa : EuclideanSpace ℝ (Fin 1) → ℝ} (hkappa_cont : Continuous kappa)
    (hkappa_pos : ∀ x, 0 < kappa x) :
    IsDiffusiveMedium (nonrevExclMedium c kappa) := by
  rw [isDiffusiveMedium_iff, nonrevExclMedium_def]
  refine ⟨MeasureTheory.isBoundedLipschitzDomain_euclideanInterval zero_lt_one,
    ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), by simp; norm_num⟩,
    isOpen_Ioo, ⟨1 / 2, by norm_num⟩, isOpen_univ, ⟨0, trivial⟩,
    hkappa_cont, hkappa_pos, ?_, fun _ _ ↦ contDiffOn_const, ?_, ?_,
    hasEinsteinRelation_nonrevExclMedium c kappa, fun _ _ _ _ ↦ inferInstance⟩
  · intro r hr
    exact ⟨by simpa using posDef_smul_one_fin1 zero_lt_one,
      posDef_smul_one_fin1 (mul_pos hr.1 (sub_pos.mpr hr.2))⟩
  · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]
    exact (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).mul contDiffOn_const
  · have hlog1 : ContDiffOn ℝ 2 Real.log (Set.Ioo 0 1) :=
      Real.contDiffOn_log.mono fun r hr ↦ Set.mem_compl_singleton_iff.mpr hr.1.ne'
    have hlog2 : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.log (1 - r)) (Set.Ioo 0 1) :=
      Real.contDiffOn_log.comp (contDiffOn_const.sub contDiffOn_id) fun r hr ↦
        Set.mem_compl_singleton_iff.mpr (sub_pos.mpr hr.2).ne'
    exact (contDiffOn_id.mul hlog1).add ((contDiffOn_const.sub contDiffOn_id).mul hlog2)

/-- Bulk Hamiltonian formula for `nonrevExclMedium` on `Ω = (0, 1)`. -/
theorem bulkHamiltonian_nonrevExclMedium {ℓ : ℕ} (c : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ)
    (E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (rho F : EuclideanSpace ℝ (Fin 1) → ℝ) :
    bulkHamiltonian (nonrevExclMedium c kappa) E rho F =
      ∫ x in MeasureTheory.euclideanInterval 0 1,
        (-⟪∇ rho x, ∇ F x⟫_ℝ + rho x * (1 - rho x) * ⟪E x + ∇ F x, ∇ F x⟫_ℝ) := by
  have hone (v : EuclideanSpace ℝ (Fin 1)) :
      Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v := by
    ext i; simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [bulkHamiltonian_def, nonrevExclMedium_def]
  have hmeas := (MeasureTheory.isOpen_euclideanInterval 0 1).measurableSet
  refine setIntegral_congr_fun hmeas fun x _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, hone, real_inner_smul_left]

/-- Boundary moment evaluation for `nonrevExclMedium` when `c` is nonnegative and `r ∈ [0, 1]`. -/
theorem bdMoment_nonrevExclMedium_eq {ℓ : ℕ} {c : Fin ℓ → (Fin ℓ → Bool) → ℝ}
    (hc : ∀ j w, 0 ≤ c j w) (kappa : EuclideanSpace ℝ (Fin 1) → ℝ)
    (l : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) :
    bdMoment (nonrevExclMedium c kappa) l r p = nonrevBdMomentLeft c ⟨r, hr⟩ p := by
  have hC : 0 ≤ (1 - r) * RPlusLeft c ⟨r, hr⟩ :=
    mul_nonneg (sub_nonneg.mpr hr.2) (RPlusLeft_nonneg hc ⟨r, hr⟩)
  have hA : 0 ≤ r * RMinusLeft c ⟨r, hr⟩ := mul_nonneg hr.1 (RMinusLeft_nonneg hc ⟨r, hr⟩)
  have hmeas : (nonrevExclMedium c kappa).bdJumpMeasure l r =
      ENNReal.ofReal ((1 - r) * RPlusLeft c ⟨r, hr⟩) • Measure.dirac 1 +
        ENNReal.ofReal (r * RMinusLeft c ⟨r, hr⟩) • Measure.dirac (-1) := by
    rw [nonrevExclMedium_def]; exact nonrevBdJumpMeasure_of_mem c hr
  rw [bdMoment_dirac_pair (nonrevExclMedium c kappa) l r p _ _ hC hA hmeas, nonrevBdMomentLeft_eq]

/-- Surface integral evaluation of `bdHamiltonian` on `Ω = (0, 1)` at endpoints `0` and `1`. -/
theorem bdHamiltonian_nonrevExclMedium_eq {ℓ : ℕ} {c : Fin ℓ → (Fin ℓ → Bool) → ℝ}
    (hc : ∀ j w, 0 ≤ c j w) (kappa : EuclideanSpace ℝ (Fin 1) → ℝ)
    (lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ)
    (h0 : rho (EuclideanSpace.single (0 : Fin 1) 0) ∈ Set.Icc (0 : ℝ) 1)
    (h1 : rho (EuclideanSpace.single (0 : Fin 1) 1) ∈ Set.Icc (0 : ℝ) 1) :
    bdHamiltonian (nonrevExclMedium c kappa) lam rho F =
      nonrevBdMomentLeft c ⟨rho (EuclideanSpace.single (0 : Fin 1) 0), h0⟩
          (F (EuclideanSpace.single (0 : Fin 1) 0)) *
        kappa (EuclideanSpace.single (0 : Fin 1) 0) +
      nonrevBdMomentRight c ⟨rho (EuclideanSpace.single (0 : Fin 1) 1), h1⟩
          (F (EuclideanSpace.single (0 : Fin 1) 1)) *
        kappa (EuclideanSpace.single (0 : Fin 1) 1) := by
  have hdom : (nonrevExclMedium c kappa).domain = MeasureTheory.euclideanInterval 0 1 := by
    rw [nonrevExclMedium_def]
  have hk : (nonrevExclMedium c kappa).kappa = kappa := by rw [nonrevExclMedium_def]
  rw [bdHamiltonian_def, hdom, hk, TauCeti.PDE.euclideanSurfaceMeasure_def,
    MeasureTheory.setIntegral_frontier_euclideanInterval zero_lt_one,
    bdMoment_nonrevExclMedium_eq hc kappa _ h0, bdMoment_nonrevExclMedium_eq hc kappa _ h1,
    nonrevBdMomentLeft_def, nonrevBdMomentLeft_def, nonrevBdMomentRight_def]

/-- General asymmetric two-reservoir surface boundary Hamiltonian on `Ω = (0, 1)`. -/
def nonrevBdHamiltonian {ℓ : ℕ} (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) (rho : EuclideanSpace ℝ (Fin 1) → unitInterval)
    (F : EuclideanSpace ℝ (Fin 1) → ℝ) : ℝ :=
  ∫ y, (if y = EuclideanSpace.single (0 : Fin 1) 0 then nonrevBdMomentLeft cL (rho y) (F y)
      else nonrevBdMomentRight cR (rho y) (F y)) * kappa y
    ∂TauCeti.PDE.euclideanSurfaceMeasure (MeasureTheory.euclideanInterval 0 1)

/-- Definitional expansion of `nonrevBdHamiltonian`. -/
theorem nonrevBdHamiltonian_def {ℓ : ℕ} (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) (rho : EuclideanSpace ℝ (Fin 1) → unitInterval)
    (F : EuclideanSpace ℝ (Fin 1) → ℝ) :
    nonrevBdHamiltonian cL cR kappa rho F =
      ∫ y, (if y = EuclideanSpace.single (0 : Fin 1) 0 then nonrevBdMomentLeft cL (rho y) (F y)
          else nonrevBdMomentRight cR (rho y) (F y)) * kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure (MeasureTheory.euclideanInterval 0 1) := by rfl

/-- Surface integral evaluation of `nonrevBdHamiltonian` at endpoints `0` and `1`. -/
theorem nonrevBdHamiltonian_eq_endpoints {ℓ : ℕ} (cL cR : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) (rho : EuclideanSpace ℝ (Fin 1) → unitInterval)
    (F : EuclideanSpace ℝ (Fin 1) → ℝ) :
    nonrevBdHamiltonian cL cR kappa rho F =
      nonrevBdMomentLeft cL (rho (EuclideanSpace.single (0 : Fin 1) 0))
          (F (EuclideanSpace.single (0 : Fin 1) 0)) *
        kappa (EuclideanSpace.single (0 : Fin 1) 0) +
      nonrevBdMomentRight cR (rho (EuclideanSpace.single (0 : Fin 1) 1))
          (F (EuclideanSpace.single (0 : Fin 1) 1)) *
        kappa (EuclideanSpace.single (0 : Fin 1) 1) := by
  have hne : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠
      EuclideanSpace.single (0 : Fin 1) (0 : ℝ) := fun h ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num at hv
  rw [nonrevBdHamiltonian_def, TauCeti.PDE.euclideanSurfaceMeasure_def,
    MeasureTheory.setIntegral_frontier_euclideanInterval zero_lt_one,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

end MacroscopicHamiltonians

/-! ### 4. Failure of Equilibrium Boundary Compatibility and Clausius Boundary Rewrite -/

section WhatDoesNotHold

/-- Exact factorization of `nonrevBdMomentLeft cL rho (log (ρ / (1 - ρ)) - l)` on `(0, 1)`. -/
theorem nonrevBdMomentLeft_at_freeEnergyDeriv_sub {ℓ : ℕ} (cL : Fin ℓ → (Fin ℓ → Bool) → ℝ)
    {rho : unitInterval} (h0 : 0 < (rho : ℝ)) (h1 : (rho : ℝ) < 1) (l : ℝ) :
    nonrevBdMomentLeft cL rho (Real.log ((rho : ℝ) / (1 - (rho : ℝ))) - l) =
      ((rho : ℝ) * Real.exp (-l) - (1 - (rho : ℝ))) *
        (RPlusLeft cL rho - Real.exp l * RMinusLeft cL rho) := by
  set r : ℝ := (rho : ℝ)
  have hr1 : 0 < 1 - r := sub_pos.mpr h1
  have hexp1 : Real.exp (Real.log (r / (1 - r)) - l) = (r / (1 - r)) * Real.exp (-l) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos h0 hr1)]
  have hexp2 : Real.exp (-(Real.log (r / (1 - r)) - l)) = ((1 - r) / r) * Real.exp l := by
    have hneg : -(Real.log (r / (1 - r)) - l) = Real.log ((1 - r) / r) + l := by
      rw [Real.log_div h0.ne' hr1.ne', Real.log_div hr1.ne' h0.ne']; ring
    rw [hneg, Real.exp_add, Real.exp_log (div_pos hr1 h0)]
  rw [nonrevBdMomentLeft_eq, hexp1, hexp2]
  have hel1 : Real.exp l * Real.exp (-l) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul1 : (1 - r) * ((r / (1 - r)) * Real.exp (-l) - 1) = r * Real.exp (-l) - (1 - r) := by
    field_simp [hr1.ne']
  have hmul2 : r * (((1 - r) / r) * Real.exp l - 1) =
      -Real.exp l * (r * Real.exp (-l) - (1 - r)) := by
    have h2 : r * (((1 - r) / r) * Real.exp l - 1) = (1 - r) * Real.exp l - r := by
      field_simp [h0.ne']
    rw [h2]; linear_combination r * hel1
  calc
    (1 - r) * RPlusLeft cL rho * ((r / (1 - r)) * Real.exp (-l) - 1) +
        r * RMinusLeft cL rho * (((1 - r) / r) * Real.exp l - 1) =
      ((1 - r) * ((r / (1 - r)) * Real.exp (-l) - 1)) * RPlusLeft cL rho +
        (r * (((1 - r) / r) * Real.exp l - 1)) * RMinusLeft cL rho := by ring
    _ = (r * Real.exp (-l) - (1 - r)) * (RPlusLeft cL rho - Real.exp l * RMinusLeft cL rho) := by
      rw [hmul1, hmul2]; ring

/-- Effective creation rate `R^+_0(ρ) = 1 + ρ` for `cL_ex`. -/
@[simp, grind =] theorem RPlusLeft_cL_ex (rho : unitInterval) :
    RPlusLeft cL_ex rho = 1 + (rho : ℝ) := by
  rw [RPlusLeft_def, Fin.sum_univ_two]
  simp only [Fin.isValue, cL_ex_zero, cL_ex_one, integral_zero, add_zero]
  rw [integral_bernoulliProdMeasure_split_coord 1 rho]
  simp [integral_const]; ring

/-- Effective annihilation rate `R^-_0(ρ) = 1` for `cL_ex`. -/
@[simp, grind =] theorem RMinusLeft_cL_ex (rho : unitInterval) : RMinusLeft cL_ex rho = 1 := by
  rw [RMinusLeft_def, Fin.sum_univ_two]; simp [integral_const]

/-- Momentum derivative `(ℳ^{bd}_r)'(0) = 1 - r - r^2` of `nonrevExclMedium cL_ex kappa`. -/
theorem bdMomentDerivP_cL_ex_zero (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) (l : ℝ)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    bdMomentDerivP (nonrevExclMedium cL_ex kappa) l r 0 = 1 - r - r ^ 2 := by
  have hfun : bdMoment (nonrevExclMedium cL_ex kappa) l r =
      fun p : ℝ ↦ (1 - r) * (1 + r) * (Real.exp p - 1) + r * (Real.exp (-p) - 1) := by
    ext p
    rw [bdMoment_nonrevExclMedium_eq cL_ex_nonneg kappa l (Set.Ioo_subset_Icc_self hr) p,
      nonrevBdMomentLeft_eq, RPlusLeft_cL_ex, RMinusLeft_cL_ex]; ring
  rw [bdMomentDerivP_def, hfun]
  have hd1 : HasDerivAt (fun p : ℝ ↦ (1 - r) * (1 + r) * (Real.exp p - 1))
      ((1 - r) * (1 + r) * 1) 0 := by
    simpa using ((Real.hasDerivAt_exp 0).sub_const 1).const_mul ((1 - r) * (1 + r))
  have hd2 : HasDerivAt (fun p : ℝ ↦ r * (Real.exp (-p) - 1)) (r * (-1)) 0 := by
    have hexp_neg : HasDerivAt (fun p : ℝ ↦ Real.exp (-p)) (Real.exp (-0) * (-1)) 0 :=
      (Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id 0).neg
    simpa using (hexp_neg.sub_const 1).const_mul r
  have hd : HasDerivAt
      (fun p : ℝ ↦ (1 - r) * (1 + r) * (Real.exp p - 1) + r * (Real.exp (-p) - 1))
      ((1 - r) * (1 + r) * 1 + r * (-1)) 0 := hd1.add hd2
  rw [hd.deriv]; ring

/-- Failure of the universal equilibrium boundary moment identity: there exists NO chemical
potential `l` such that `nonrevBdMomentLeft cL_ex ρ (log(ρ / (1 - ρ)) - l) = 0` on `(0, 1)`. -/
theorem not_forall_nonrevBdMoment_eq_zero :
    ¬ ∃ l : ℝ, ∀ (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1),
      nonrevBdMomentLeft cL_ex ⟨r, Set.Ioo_subset_Icc_self hr⟩
        (Real.log (r / (1 - r)) - l) = 0 := by
  rintro ⟨l, hl⟩
  have h14 := hl (1 / 4) (by norm_num)
  have h12 := hl (1 / 2) (by norm_num)
  rw [nonrevBdMomentLeft_at_freeEnergyDeriv_sub cL_ex (by norm_num) (by norm_num) l,
    RPlusLeft_cL_ex, RMinusLeft_cL_ex] at h14
  rw [nonrevBdMomentLeft_at_freeEnergyDeriv_sub cL_ex (by norm_num) (by norm_num) l,
    RPlusLeft_cL_ex, RMinusLeft_cL_ex] at h12
  have hexp : Real.exp l * Real.exp (-l) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rcases mul_eq_zero.mp h14 with h14a | h14b <;> rcases mul_eq_zero.mp h12 with h12a | h12b <;>
    nlinarith [Real.exp_pos l, Real.exp_pos (-l)]

/-- Although `nonrevExclMedium cL_ex kappa` satisfies `IsDiffusiveMedium`, it NEVER satisfies
`IsEquilibriumBoundary`. -/
theorem not_isEquilibriumBoundary_nonrevExclMedium (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ¬ IsEquilibriumBoundary (nonrevExclMedium cL_ex kappa) := by
  rw [isEquilibriumBoundary_iff]; intro hbd; apply not_forall_nonrevBdMoment_eq_zero
  refine ⟨0, fun r hr ↦ ?_⟩
  have hm := (hbd 0 (by rw [nonrevExclMedium_def]; trivial) r
    (by rw [nonrevExclMedium_def]; exact hr)).2.1
  rwa [freeEnergyDeriv_nonrevExclMedium cL_ex kappa hr,
    bdMoment_nonrevExclMedium_eq cL_ex_nonneg kappa 0 (Set.Ioo_subset_Icc_self hr)] at hm

/-- Unique zero-flux boundary density `ρ_* = (√5 - 1) / 2 ∈ (0, 1)` for `cL_ex`. -/
def nonrevZeroFluxDensity : ℝ := (Real.sqrt 5 - 1) / 2
/-- Definitional expansion of `nonrevZeroFluxDensity`. -/
theorem nonrevZeroFluxDensity_def : nonrevZeroFluxDensity = (Real.sqrt 5 - 1) / 2 := by rfl

/-- `nonrevZeroFluxDensity` lies in `(0, 1)` and solves `1 - ρ_* - ρ_*^2 = 0`. -/
theorem nonrevZeroFluxDensity_mem_Ioo_and_quadratic :
    nonrevZeroFluxDensity ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 - nonrevZeroFluxDensity - nonrevZeroFluxDensity ^ 2 = 0 := by
  rw [nonrevZeroFluxDensity_def]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hlt : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  exact ⟨⟨by linarith, by linarith⟩, by nlinarith⟩

/-- Failure of equilibrium chemical-potential matching and vanishing criterion for `cL_ex`:
zero boundary flux occurs uniquely at `rStar = (√5 - 1) / 2`, mismatching `f'(rStar) = l` for all
`l ≠ lStar`, while even at `lStar = f'(rStar)` the moment identity fails strictly on
`(0, 1) \ {rStar}`. -/
theorem nonrev_equilibrium_boundary_mismatch (kappa : EuclideanSpace ℝ (Fin 1) → ℝ) :
    let M := nonrevExclMedium cL_ex kappa
    let rStar := nonrevZeroFluxDensity
    let lStar := freeEnergyDeriv M rStar
    rStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ l : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, bdMomentDerivP M l r 0 = 0 ↔ r = rStar) ∧
      (∀ l : ℝ, l ≠ lStar → bdMomentDerivP M l rStar 0 = 0 ∧ freeEnergyDeriv M rStar ≠ l) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, r ≠ rStar →
        0 < bdMoment M lStar r (freeEnergyDeriv M r - lStar)) := by
  intro M rStar lStar
  obtain ⟨hrStar, hquad⟩ := nonrevZeroFluxDensity_mem_Ioo_and_quadratic
  change rStar ∈ Set.Ioo (0 : ℝ) 1 at hrStar
  change 1 - rStar - rStar ^ 2 = 0 at hquad
  have hzero_iff : ∀ l : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, bdMomentDerivP M l r 0 = 0 ↔ r = rStar := by
    intro l r hr
    rw [bdMomentDerivP_cL_ex_zero kappa l hr,
      show 1 - r - r ^ 2 = (rStar - r) * (r + rStar + 1) by linear_combination hquad, mul_eq_zero,
      or_iff_left (by linarith [hr.1, hrStar.1] : r + rStar + 1 ≠ 0), sub_eq_zero]
    exact eq_comm
  refine ⟨hrStar, hzero_iff, fun l hl ↦ ⟨(hzero_iff l rStar hrStar).mpr rfl, hl.symm⟩, ?_⟩
  intro r hr hne
  rw [bdMoment_nonrevExclMedium_eq cL_ex_nonneg kappa lStar (Set.Ioo_subset_Icc_self hr),
    freeEnergyDeriv_nonrevExclMedium cL_ex kappa hr,
    nonrevBdMomentLeft_at_freeEnergyDeriv_sub cL_ex hr.1 hr.2 lStar,
    RPlusLeft_cL_ex, RMinusLeft_cL_ex]
  have hlStar_eq : lStar = Real.log (rStar / (1 - rStar)) :=
    freeEnergyDeriv_nonrevExclMedium cL_ex kappa hrStar
  have hrStar1 : 0 < 1 - rStar := sub_pos.mpr hrStar.2
  have hexp_pos : Real.exp lStar = 1 + rStar := by
    rw [hlStar_eq, Real.exp_log (div_pos hrStar.1 hrStar1),
      show 1 - rStar = rStar ^ 2 by linarith]
    field_simp [hrStar.1.ne']; linarith
  have hexp_neg : Real.exp (-lStar) = (1 - rStar) / rStar := by
    rw [hlStar_eq, ← Real.log_inv, inv_div, Real.exp_log (div_pos hrStar1 hrStar.1)]
  rw [hexp_pos, hexp_neg,
    show (r * ((1 - rStar) / rStar) - (1 - r)) * (1 + r - (1 + rStar) * 1) =
      (r - rStar) ^ 2 / rStar by field_simp [hrStar.1.ne']; ring]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hrStar.1

/-- Failure of the boundary Taylor rewrite step in the Clausius inequality on `cL_ex`. -/
theorem nonrev_boundary_taylor_rewrite_fails {kappa : EuclideanSpace ℝ (Fin 1) → ℝ}
    {y : EuclideanSpace ℝ (Fin 1)} (hky : 0 < kappa y) (l : ℝ) :
    let M := nonrevExclMedium cL_ex kappa
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      -(l - freeEnergyDeriv M r) * (-bdHamiltonianDerivF M (fun _ ↦ l) (fun _ ↦ r) 0 y) ≠
        bdTaylorFunctional M y l r (freeEnergyDeriv M r - l) := by
  intro M
  by_contra h_all; push Not at h_all
  apply not_forall_nonrevBdMoment_eq_zero
  refine ⟨l, fun r hr ↦ ?_⟩
  have heq := h_all r hr
  have hzero : (0 : EuclideanSpace ℝ (Fin 1) → ℝ) y = 0 := rfl
  rw [bdHamiltonianDerivF_def, bdTaylorFunctional_eq_sub, hzero] at heq
  have hdiff : M.kappa y * bdMoment M l r (freeEnergyDeriv M r - l) = 0 := by
    linear_combination -heq
  have hkm : M.kappa y = kappa y := by
    change (nonrevExclMedium cL_ex kappa).kappa y = kappa y; rw [nonrevExclMedium_def]
  rw [hkm] at hdiff
  have hmom0 : bdMoment M l r (freeEnergyDeriv M r - l) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hky.ne'
  rwa [freeEnergyDeriv_nonrevExclMedium cL_ex kappa hr,
    bdMoment_nonrevExclMedium_eq cL_ex_nonneg kappa l (Set.Ioo_subset_Icc_self hr)] at hmom0

end WhatDoesNotHold

end Papers.arxiv_2112_01091
