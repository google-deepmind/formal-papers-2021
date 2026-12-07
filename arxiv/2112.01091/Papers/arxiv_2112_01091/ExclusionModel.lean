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
public import Papers.arxiv_2112_01091.ClausiusInequality
public import Papers.arxiv_2112_01091.MicroscopicBoundary
public import Papers.arxiv_2112_01091.QuasiPotentialFormula

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exclusion Processes: Microscopic Dynamics, Macroscopic Hamiltonians, and 1D Quasi-Potential

This module formalizes Section 9 (`\label{sap2}`, *Exclusion processes*, lines 2392–2533) of
Angèle Bouley and Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in
weak contact with boundary reservoirs* (`arXiv:2112.01091v2`), proved under standard Lean axioms:

1. **Microscopic exclusion generator and equilibrium Bernoulli product stationarity** (`exclOcc`,
   `exclSwap`, `exclCreate`, `exclAnnihilate`, `exclExtNeighbors`, `exclBulkRate`, `exclBdRate`,
   `exclTotalRate`, `exclBulkGen`, `exclBdGen`, `exclGen`, `exclDensity`,
   `exclBernoulliProdMeasure`, `excl_isJumpReversible_totalRate_equilibrium`,
   `excl_isJumpInvariant_totalRate_equilibrium`).
2. **Macroscopic exclusion medium, bulk Hamiltonian, and boundary Hamiltonian**
   (`exclReservoirDensity`, `exclChemPot`, `exclFreeEnergy`, `exclusionMedium`,
   `isDiffusiveMedium_exclusionMedium`, `isEquilibriumBoundary_exclusionMedium`,
   `hasQuadraticBoundaryTaylor_exclusionMedium`, `hasScalarDiffusivity_exclusionMedium`,
   `excl_bulkHamiltonian_eq`, `excl_microGenerator_zero`, `excl_microGenerator_one`,
   `excl_isMicroReversible_site`, `excl_bdMoment_eq`, `excl_bdMomentDerivP_zero`).
3. **Boundary coincidence, 1D auxiliary boundary-value problem, and nonequilibrium witness**
   (`excl_hasBoundaryCoincidenceRelation`, `SolvesExclAuxODE`,
   `solvesExclAuxODE_iff_endpoint_deriv`, `excl_solvesAuxQuasiPotentialPDE_of_solvesExclAuxODE`,
   `solvesAuxQuasiPotentialPDE_iff_solvesExclAuxODE`,
   `excl_solvesHamiltonJacobi_of_solvesExclAuxODE`, `exclStationaryProfile`,
   `excl_isStationaryProfile_exclStationaryProfile`,
   `excl_not_isEquilibriumState_exclStationaryProfile`,
   `excl_solvesExclAuxODE_exclStationaryProfile`).

## Source correspondence

* `main.tex`, Section 9 (`\label{sap2}`, lines 2392–2533):
  - Lines 2395–2465 (`\eqref{3-23}`, `\eqref{9-01}`, `\eqref{9-02}`) — microscopic generator and
    equilibrium product Bernoulli reversibility and stationarity.
  - Lines 2466–2506 (`\eqref{3-00c}`, `\eqref{3-03c}`) — `exclusionMedium`, Einstein relation,
    bulk Hamiltonian, boundary generator, and boundary moment functional.
  - Lines 2507–2533 (`\eqref{3-13c}`) — boundary coincidence, 1D auxiliary ODE reduction,
    Hamilton–Jacobi representation, and nonequilibrium stationary profile witness.

## Formalization Notes

None for Section 9.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Matrix Topology unitInterval

namespace Papers.arxiv_2112_01091

/-! ### 1. Microscopic Exclusion Generator and Equilibrium Bernoulli Product Stationarity -/

section MicroscopicExclusion

variable {d : ℕ}

/-- Real-valued `{0, 1}` occupation indicator of a Boolean site state in an exclusion process. -/
def exclOcc (b : Bool) : ℝ := if b then 1 else 0
/-- Conditional evaluation of `exclOcc`. -/
theorem exclOcc_apply (b : Bool) : exclOcc b = if b then 1 else 0 := by rfl
/-- Occupation value of an occupied site (`true`) is `1`. -/
@[simp, grind =] theorem exclOcc_true : exclOcc true = 1 := by rfl
/-- Occupation value of an empty site (`false`) is `0`. -/
@[simp, grind =] theorem exclOcc_false : exclOcc false = 0 := by rfl
/-- Negating a Boolean occupation state sends `exclOcc b` to `1 - exclOcc b`. -/
@[simp, grind =] theorem exclOcc_not (b : Bool) : exclOcc (!b) = 1 - exclOcc b := by
  cases b <;> norm_num
/-- Two-site occupation exchange `σ^{x, y} η` swapping the Boolean states at sites `x` and `y`. -/
def exclSwap {S : Type*} [DecidableEq S] (x y : S) (eta : S → Bool) : S → Bool :=
  fun z ↦ eta (Equiv.swap x y z)
/-- Pointwise evaluation of `exclSwap`. -/
@[simp, grind =] theorem exclSwap_apply {S : Type*} [DecidableEq S] (x y : S) (eta : S → Bool)
    (z : S) : exclSwap x y eta z = eta (Equiv.swap x y z) := by rfl
/-- Symmetry of `exclSwap` in the site pair. -/
theorem exclSwap_comm {S : Type*} [DecidableEq S] (x y : S) (eta : S → Bool) :
    exclSwap x y eta = exclSwap y x eta := by ext z; simp [Equiv.swap_comm]
/-- Involution property of `exclSwap`. -/
@[simp, grind =] theorem exclSwap_exclSwap {S : Type*} [DecidableEq S] (x y : S)
    (eta : S → Bool) : exclSwap x y (exclSwap x y eta) = eta := by ext z; simp
/-- When `eta x = true` and `eta y = false` with `x ≠ y`, `exclSwap x y eta` decrements `x` by
`1`, increments `y` by `1`, and leaves other sites unchanged. -/
theorem exclOcc_exclSwap_of_true_of_false {S : Type*} [DecidableEq S] {x y : S} (hxy : x ≠ y)
    {eta : S → Bool} (hx : eta x = true) (hy : eta y = false) (z : S) :
    exclOcc (exclSwap x y eta z) = if z = x then exclOcc (eta z) - 1
      else if z = y then exclOcc (eta z) + 1 else exclOcc (eta z) := by
  by_cases hzx : z = x
  · subst hzx; simp [hx, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hxy.symm, hx, hy]
    · simp [hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]
/-- Boundary particle creation operator `σ^{x, +} η` setting site `x` to `true`. -/
def exclCreate {S : Type*} [DecidableEq S] (x : S) (eta : S → Bool) : S → Bool :=
  Function.update eta x true
/-- Definitional expansion of `exclCreate`. -/
theorem exclCreate_def {S : Type*} [DecidableEq S] (x : S) (eta : S → Bool) :
    exclCreate x eta = Function.update eta x true := by rfl
/-- Pointwise evaluation of `exclCreate`. -/
@[simp, grind =] theorem exclCreate_apply {S : Type*} [DecidableEq S] (x : S) (eta : S → Bool)
    (z : S) : exclCreate x eta z = if z = x then true else eta z := by
  rw [exclCreate_def, Function.update_apply]
/-- When `eta x = false`, `exclCreate x eta` adds `1` particle at `x` and preserves other
sites. -/
theorem exclOcc_exclCreate_of_false {S : Type*} [DecidableEq S] {x : S} {eta : S → Bool}
    (hx : eta x = false) (z : S) : exclOcc (exclCreate x eta z) =
      if z = x then exclOcc (eta z) + 1 else exclOcc (eta z) := by
  by_cases hzx : z = x <;> simp [hzx, hx]
/-- Boundary particle annihilation operator `σ^{x, -} η` setting site `x` to `false`. -/
def exclAnnihilate {S : Type*} [DecidableEq S] (x : S) (eta : S → Bool) : S → Bool :=
  Function.update eta x false
/-- Definitional expansion of `exclAnnihilate`. -/
theorem exclAnnihilate_def {S : Type*} [DecidableEq S] (x : S) (eta : S → Bool) :
    exclAnnihilate x eta = Function.update eta x false := by rfl
/-- Pointwise evaluation of `exclAnnihilate`. -/
@[simp, grind =] theorem exclAnnihilate_apply {S : Type*} [DecidableEq S] (x : S)
    (eta : S → Bool) (z : S) : exclAnnihilate x eta z = if z = x then false else eta z := by
  rw [exclAnnihilate_def, Function.update_apply]
/-- When `eta x = true`, `exclAnnihilate x eta` removes `1` particle at `x` and preserves other
sites. -/
theorem exclOcc_exclAnnihilate_of_true {S : Type*} [DecidableEq S] {x : S} {eta : S → Bool}
    (hx : eta x = true) (z : S) : exclOcc (exclAnnihilate x eta z) =
      if z = x then exclOcc (eta z) - 1 else exclOcc (eta z) := by
  by_cases hzx : z = x <;> simp [hzx, hx]
/-- Finite set of exterior nearest-neighbor grid points `y ∉ Ω_N` at Euclidean distance `1 / N`
from `x ∈ ℝ^d` along the coordinate axes. -/
def exclExtNeighbors (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((Finset.univ : Finset (Fin d)).biUnion fun i ↦ {x + (1 / (N : ℝ)) • EuclideanSpace.single i 1,
    x - (1 / (N : ℝ)) • EuclideanSpace.single i 1}).filter
    fun y ↦ y ∉ Ω_N ∧ ‖y - x‖ = 1 / (N : ℝ)
/-- Definitional expansion of `exclExtNeighbors`. -/
theorem exclExtNeighbors_def (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    exclExtNeighbors Ω_N N x = ((Finset.univ : Finset (Fin d)).biUnion fun i ↦
      {x + (1 / (N : ℝ)) • EuclideanSpace.single i 1,
        x - (1 / (N : ℝ)) • EuclideanSpace.single i 1}).filter
      fun y ↦ y ∉ Ω_N ∧ ‖y - x‖ = 1 / (N : ℝ) := by rfl
private lemma int_sum_sq_eq_one_iff {m : Fin d → ℤ} :
    (∑ i : Fin d, m i ^ 2 = 1) ↔
      ∃ i : Fin d, (m i = 1 ∨ m i = -1) ∧ ∀ j : Fin d, j ≠ i → m j = 0 := by
  constructor
  · intro hsum
    obtain ⟨i, hi⟩ : ∃ i : Fin d, m i ^ 2 ≠ 0 := by
      by_contra h0; push Not at h0
      have : ∑ i : Fin d, m i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i; omega
    have hpart := Finset.add_sum_erase Finset.univ (fun j ↦ m j ^ 2) (Finset.mem_univ i)
    have hmi : 1 ≤ m i ^ 2 := by have := sq_nonneg (m i); omega
    have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, m j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (m j)
    have hrest : ∑ j ∈ Finset.univ.erase i, m j ^ 2 = 0 := by omega
    refine ⟨i, sq_eq_one_iff.mp (by omega), fun j hj ↦ sq_eq_zero_iff.mp ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (m k)).mp
      hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  · rintro ⟨i, hi, hj⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Finset.sum_eq_zero fun j hmem ↦ by simp [hj j (Finset.ne_of_mem_erase hmem)], add_zero]
    rcases hi with h1 | h1 <;> simp [h1]
/-- For `N ≥ 1` and points `x, y` on `(ℤ / N)^d`, `y ∈ exclExtNeighbors Ω_N N x` holds iff
`y ∉ Ω_N` and `‖y - x‖ = 1 / N`. -/
theorem mem_exclExtNeighbors_iff {Ω_N : Finset (EuclideanSpace ℝ (Fin d))} {N : ℕ} (hN : 0 < N)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ scaledLattice d N) (hy : y ∈ scaledLattice d N) :
    y ∈ exclExtNeighbors Ω_N N x ↔ y ∉ Ω_N ∧ ‖y - x‖ = 1 / (N : ℝ) := by
  rw [exclExtNeighbors_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨hnot, hnorm⟩ ↦ ⟨?_, hnot, hnorm⟩⟩
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  choose kx hkx using mem_scaledLattice.mp hx; choose ky hky using mem_scaledLattice.mp hy
  let m : Fin d → ℤ := fun i ↦ ky i - kx i
  have hdiff (i : Fin d) : y i - x i = (m i : ℝ) / (N : ℝ) := by
    simp only [hky i, hkx i, m, Int.cast_sub, sub_div]
  have hsq : ‖y - x‖ ^ 2 = (∑ i : Fin d, ((m i ^ 2 : ℤ) : ℝ)) / (N : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hdiff,
      div_pow, ← Finset.sum_div, Int.cast_pow]
  have hsum_int : ∑ i : Fin d, m i ^ 2 = 1 := by
    have h1 : (∑ i : Fin d, ((m i ^ 2 : ℤ) : ℝ)) / (N : ℝ) ^ 2 = 1 / (N : ℝ) ^ 2 := by
      rw [← hsq, hnorm, div_pow, one_pow]
    exact_mod_cast (div_left_inj₀ (pow_ne_zero 2 hN_ne)).mp h1
  obtain ⟨i, hi, hj⟩ := int_sum_sq_eq_one_iff.mp hsum_int
  rw [Finset.mem_biUnion]; refine ⟨i, Finset.mem_univ i, Finset.mem_insert.mpr ?_⟩
  rcases hi with h1 | h1
  · left; ext k; by_cases hki : k = i
    · subst hki; have hk := hdiff k; rw [h1, Int.cast_one, one_div] at hk; simp; linarith
    · have hk := hdiff k; rw [hj k hki, Int.cast_zero, zero_div] at hk; simp [hki]; linarith
  · right; rw [Finset.mem_singleton]; ext k; by_cases hki : k = i
    · subst hki; have hk := hdiff k
      rw [h1, Int.cast_neg, Int.cast_one, neg_div, one_div] at hk; simp; linarith
    · have hk := hdiff k; rw [hj k hki, Int.cast_zero, zero_div] at hk; simp [hki]; linarith
/-- Diffusively accelerated bulk rate kernel of the driven exclusion process on `Ω_N`. -/
def exclBulkRate (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (eta eta' : Ω_N → Bool) : ℝ :=
  (N : ℝ) ^ 2 * ∑ x : Ω_N, ∑ y : Ω_N,
    if ‖(y : EuclideanSpace ℝ (Fin d)) - (x : EuclideanSpace ℝ (Fin d))‖ = 1 / (N : ℝ) ∧
        eta x = true ∧ eta y = false ∧ eta' = exclSwap x y eta
    then Real.exp ((1 / 2 : ℝ) * ⟪E x, (y : EuclideanSpace ℝ (Fin d)) - x⟫_ℝ) else 0
/-- Pointwise evaluation of `exclBulkRate`. -/
@[simp, grind =] theorem exclBulkRate_apply (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (eta eta' : Ω_N → Bool) :
    exclBulkRate Ω_N N E eta eta' = (N : ℝ) ^ 2 * ∑ x : Ω_N, ∑ y : Ω_N,
      if ‖(y : EuclideanSpace ℝ (Fin d)) - (x : EuclideanSpace ℝ (Fin d))‖ = 1 / (N : ℝ) ∧
          eta x = true ∧ eta y = false ∧ eta' = exclSwap x y eta
      then Real.exp ((1 / 2 : ℝ) * ⟪E x, (y : EuclideanSpace ℝ (Fin d)) - x⟫_ℝ) else 0 := by rfl
/-- Boundary birth–death rate kernel of the driven exclusion process on `Ω_N` speeded up by
`N`. -/
def exclBdRate (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (eta eta' : Ω_N → Bool) : ℝ :=
  (N : ℝ) * ∑ x : Ω_N, ∑ y ∈ exclExtNeighbors Ω_N N x,
    ((if eta x = true ∧ eta' = exclAnnihilate x eta then (1 / (1 + Real.exp (lam y))) *
        Real.exp ((1 / 2 : ℝ) * ⟪E x, y - (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) else 0) +
     (if eta x = false ∧ eta' = exclCreate x eta then
        (Real.exp (lam y) / (1 + Real.exp (lam y))) *
          Real.exp ((1 / 2 : ℝ) * ⟪E y, (x : EuclideanSpace ℝ (Fin d)) - y⟫_ℝ) else 0))
/-- Pointwise evaluation of `exclBdRate`. -/
@[simp, grind =] theorem exclBdRate_apply (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (eta eta' : Ω_N → Bool) :
    exclBdRate Ω_N N E lam eta eta' = (N : ℝ) * ∑ x : Ω_N, ∑ y ∈ exclExtNeighbors Ω_N N x,
      ((if eta x = true ∧ eta' = exclAnnihilate x eta then (1 / (1 + Real.exp (lam y))) *
          Real.exp ((1 / 2 : ℝ) * ⟪E x, y - (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) else 0) +
       (if eta x = false ∧ eta' = exclCreate x eta then
          (Real.exp (lam y) / (1 + Real.exp (lam y))) *
            Real.exp ((1 / 2 : ℝ) * ⟪E y, (x : EuclideanSpace ℝ (Fin d)) - y⟫_ℝ) else 0)) := by
  rfl
/-- Total jump rate kernel `q^{bulk}_N + q^{bd}_N` of the driven exclusion process on `Ω_N`. -/
def exclTotalRate (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) : (Ω_N → Bool) → (Ω_N → Bool) → ℝ :=
  exclBulkRate Ω_N N E + exclBdRate Ω_N N E lam
/-- Definitional expansion of `exclTotalRate`. -/
theorem exclTotalRate_def (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) :
    exclTotalRate Ω_N N E lam = exclBulkRate Ω_N N E + exclBdRate Ω_N N E lam := by rfl
/-- Pointwise evaluation of `exclTotalRate`. -/
@[simp, grind =] theorem exclTotalRate_apply (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (eta eta' : Ω_N → Bool) :
    exclTotalRate Ω_N N E lam eta eta' =
      exclBulkRate Ω_N N E eta eta' + exclBdRate Ω_N N E lam eta eta' := by rfl
/-- Off-diagonal nonnegativity of `exclBulkRate`. -/
theorem hasNonnegOffDiag_exclBulkRate (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.HasNonnegOffDiag (exclBulkRate Ω_N N E) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
/-- Off-diagonal nonnegativity of `exclBdRate`. -/
theorem hasNonnegOffDiag_exclBdRate (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) :
    ProbabilityTheory.HasNonnegOffDiag (exclBdRate Ω_N N E lam) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg N)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (by split_ifs <;> [exact mul_nonneg (by positivity) (Real.exp_pos _).le; exact le_rfl])
      (by split_ifs <;> [exact mul_nonneg (by positivity) (Real.exp_pos _).le; exact le_rfl]))
/-- Off-diagonal nonnegativity of `exclTotalRate`. -/
theorem hasNonnegOffDiag_exclTotalRate (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) :
    ProbabilityTheory.HasNonnegOffDiag (exclTotalRate Ω_N N E lam) := by
  rw [exclTotalRate_def]
  exact (hasNonnegOffDiag_exclBulkRate Ω_N N E).add (hasNonnegOffDiag_exclBdRate Ω_N N E lam)
/-- Bulk Markov jump generator `L^{bulk}_N` of the driven exclusion process on `Ω_N`. -/
def exclBulkGen (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : (Ω_N → Bool) → ℝ) (eta : Ω_N → Bool) : ℝ :=
  ProbabilityTheory.jumpGenerator (exclBulkRate Ω_N N E) f eta
/-- Definitional expansion of `exclBulkGen`. -/
theorem exclBulkGen_def (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (f : (Ω_N → Bool) → ℝ) :
    exclBulkGen Ω_N N E f = ProbabilityTheory.jumpGenerator (exclBulkRate Ω_N N E) f := by rfl
/-- Explicit nearest-neighbor hop formula for `exclBulkGen`. -/
@[simp, grind =] theorem exclBulkGen_apply (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : (Ω_N → Bool) → ℝ) (eta : Ω_N → Bool) :
    exclBulkGen Ω_N N E f eta = (N : ℝ) ^ 2 * ∑ x : Ω_N, ∑ y : Ω_N,
      if ‖(y : EuclideanSpace ℝ (Fin d)) - (x : EuclideanSpace ℝ (Fin d))‖ = 1 / (N : ℝ) then
        exclOcc (eta x) * (1 - exclOcc (eta y)) *
          Real.exp ((1 / 2 : ℝ) * ⟪E x, (y : EuclideanSpace ℝ (Fin d)) - x⟫_ℝ) *
          (f (exclSwap x y eta) - f eta) else 0 := by
  rw [exclBulkGen_def, ProbabilityTheory.jumpGenerator_apply]
  simp_rw [exclBulkRate_apply, mul_assoc, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hdist : ‖(y : EuclideanSpace ℝ (Fin d)) - (x : EuclideanSpace ℝ (Fin d))‖ = 1 / (N : ℝ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdist h]
    have hsum : (∑ z, (if ‖(y : EuclideanSpace ℝ (Fin d)) - (x : EuclideanSpace ℝ (Fin d))‖ =
          1 / (N : ℝ) ∧ eta x = true ∧ eta y = false ∧ z = exclSwap x y eta
        then Real.exp ((1 / 2 : ℝ) * ⟪E x, (y : EuclideanSpace ℝ (Fin d)) - x⟫_ℝ) else 0) *
        (f z - f eta)) =
        ∑ z, if eta x = true ∧ eta y = false ∧ z = exclSwap x y eta then
          Real.exp ((1 / 2 : ℝ) * ⟪E x, (y : EuclideanSpace ℝ (Fin d)) - x⟫_ℝ) * (f z - f eta)
        else 0 := Finset.sum_congr rfl fun z _ ↦ by rw [hdist]; simp [ite_mul]
    rw [hsum]; cases eta x <;> cases eta y <;> simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdist]
    exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs with h <;> [exact absurd h.1 hdist; simp]
/-- Boundary Markov jump generator `L^{bd}_N` of the driven exclusion process on `Ω_N`. -/
def exclBdGen (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → Bool) → ℝ) (eta : Ω_N → Bool) : ℝ :=
  ProbabilityTheory.jumpGenerator (exclBdRate Ω_N N E lam) f eta
/-- Definitional expansion of `exclBdGen`. -/
theorem exclBdGen_def (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → Bool) → ℝ) :
    exclBdGen Ω_N N E lam f =
      ProbabilityTheory.jumpGenerator (exclBdRate Ω_N N E lam) f := by rfl
/-- Explicit creation-and-annihilation sum formula for `exclBdGen`. -/
@[simp, grind =] theorem exclBdGen_apply (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → Bool) → ℝ) (eta : Ω_N → Bool) :
    exclBdGen Ω_N N E lam f eta =
      (N : ℝ) * ∑ x : Ω_N, ∑ y ∈ exclExtNeighbors Ω_N N x,
        (exclOcc (eta x) * (1 / (1 + Real.exp (lam y))) *
            Real.exp ((1 / 2 : ℝ) * ⟪E x, y - (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
            (f (exclAnnihilate x eta) - f eta) +
          (1 - exclOcc (eta x)) * (Real.exp (lam y) / (1 + Real.exp (lam y))) *
            Real.exp ((1 / 2 : ℝ) * ⟪E y, (x : EuclideanSpace ℝ (Fin d)) - y⟫_ℝ) *
            (f (exclCreate x eta) - f eta)) := by
  rw [exclBdGen_def, ProbabilityTheory.jumpGenerator_apply]
  simp_rw [exclBdRate_apply, mul_assoc, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [add_mul]; rw [Finset.sum_add_distrib]; cases eta x <;> simp [ite_mul, mul_assoc]
/-- Total Markov jump generator `L_N = L^{bulk}_N + L^{bd}_N` of the driven exclusion process. -/
def exclGen (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → Bool) → ℝ) (eta : Ω_N → Bool) : ℝ :=
  ProbabilityTheory.jumpGenerator (exclTotalRate Ω_N N E lam) f eta
/-- Definitional expansion of `exclGen`. -/
theorem exclGen_def (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → Bool) → ℝ) :
    exclGen Ω_N N E lam f =
      ProbabilityTheory.jumpGenerator (exclTotalRate Ω_N N E lam) f := by rfl
/-- Additive decomposition `L_N = L^{bulk}_N + L^{bd}_N` of the exclusion generator. -/
@[simp, grind =] theorem exclGen_eq_add (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → Bool) → ℝ) (eta : Ω_N → Bool) :
    exclGen Ω_N N E lam f eta = exclBulkGen Ω_N N E f eta + exclBdGen Ω_N N E lam f eta := by
  rw [exclGen_def, exclTotalRate_def, ProbabilityTheory.jumpGenerator_add_left, Pi.add_apply,
    exclBulkGen_def, exclBdGen_def]
/-- Equilibrium Fermi–Dirac marginal density `e^{l₀} / (1 + e^{l₀}) ∈ [0, 1]`. -/
def exclDensity (l₀ : ℝ) : unitInterval :=
  ⟨Real.exp l₀ / (1 + Real.exp l₀), by
    have hexp : 0 < Real.exp l₀ := Real.exp_pos l₀
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
/-- Real coercion of `exclDensity`. -/
@[simp, grind =] theorem coe_exclDensity (l₀ : ℝ) :
    ((exclDensity l₀ : unitInterval) : ℝ) = Real.exp l₀ / (1 + Real.exp l₀) := by rfl
/-- Every equilibrium density `exclDensity l₀` lies strictly inside `(0, 1)`. -/
theorem exclDensity_mem_Ioo (l₀ : ℝ) : ((exclDensity l₀ : unitInterval) : ℝ) ∈ Set.Ioo 0 1 := by
  rw [coe_exclDensity]; have := Real.exp_pos l₀
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
/-- Homogeneous product Bernoulli probability measure on `Ω_N → Bool` with marginal density
`p`. -/
def exclBernoulliProdMeasure (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (p : unitInterval) : Measure (Ω_N → Bool) :=
  Measure.pi fun _ : Ω_N ↦ ProbabilityTheory.bernoulliMeasure true false p
/-- Definitional expansion of `exclBernoulliProdMeasure`. -/
theorem exclBernoulliProdMeasure_def (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (p : unitInterval) : exclBernoulliProdMeasure Ω_N p =
      Measure.pi fun _ : Ω_N ↦ ProbabilityTheory.bernoulliMeasure true false p := by rfl
/-- Every homogeneous product Bernoulli measure on `Ω_N → Bool` is a probability measure. -/
instance isProbabilityMeasure_exclBernoulliProdMeasure
    (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (p : unitInterval) :
    IsProbabilityMeasure (exclBernoulliProdMeasure Ω_N p) := by
  rw [exclBernoulliProdMeasure_def]; infer_instance
private lemma measureReal_singleton_exclBernoulliProdMeasure
    (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (p : unitInterval) (eta : Ω_N → Bool) :
    (exclBernoulliProdMeasure Ω_N p).real {eta} =
      ∏ x : Ω_N, (if eta x then (p : ℝ) else 1 - (p : ℝ)) := by
  rw [Measure.real_def, exclBernoulliProdMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  cases eta x
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
      (measurableSet_singleton false) (by simp) (by simp)]; simp [unitInterval.coe_symm_eq]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton true) (by simp) (by simp)]; simp
private lemma exclBulkRate_zero_symm (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (eta eta' : Ω_N → Bool) : exclBulkRate Ω_N N 0 eta eta' = exclBulkRate Ω_N N 0 eta' eta := by
  rw [exclBulkRate_apply, exclBulkRate_apply]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.zero_apply, inner_zero_left, mul_zero, Real.exp_zero]
  congr 1; apply propext; constructor <;> rintro ⟨hdist, h1, h2, rfl⟩ <;>
    exact ⟨by rwa [norm_sub_rev], by simpa [exclSwap_apply] using h1,
      by simpa [exclSwap_apply] using h2, by rw [exclSwap_comm, exclSwap_exclSwap]⟩
/-- At vanishing external field `E = 0`, `exclBulkRate` is reversible with respect to every
homogeneous product Bernoulli measure `exclBernoulliProdMeasure Ω_N p`. -/
theorem excl_isJumpReversible_bulk_zero_field (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (p : unitInterval) :
    ProbabilityTheory.IsJumpReversible
      (exclBernoulliProdMeasure Ω_N p) (exclBulkRate Ω_N N 0) := by
  rw [ProbabilityTheory.isJumpReversible_iff]; intro eta eta' _
  by_cases h0 : exclBulkRate Ω_N N 0 eta eta' = 0
  · rw [h0, show exclBulkRate Ω_N N 0 eta' eta = 0 by rw [← exclBulkRate_zero_symm, h0],
      mul_zero, mul_zero]
  · rw [exclBulkRate_apply] at h0
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h0)
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    split_ifs at hy with hcond
    · rcases hcond with ⟨_, _, _, rfl⟩
      have hmass : (exclBernoulliProdMeasure Ω_N p).real {exclSwap x y eta} =
          (exclBernoulliProdMeasure Ω_N p).real {eta} := by
        rw [measureReal_singleton_exclBernoulliProdMeasure,
          measureReal_singleton_exclBernoulliProdMeasure]
        exact Fintype.prod_equiv (Equiv.swap x y) _ _ fun z ↦ by simp [exclSwap_apply]
      rw [hmass, exclBulkRate_zero_symm]
    · exact absurd rfl hy
private lemma excl_single_site_balance (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (l₀ : ℝ)
    (x : Ω_N) {eta eta' : Ω_N → Bool} :
    (exclBernoulliProdMeasure Ω_N (exclDensity l₀)).real {eta} *
        ((if eta x = true ∧ eta' = exclAnnihilate x eta then 1 / (1 + Real.exp l₀) else 0) +
         (if eta x = false ∧ eta' = exclCreate x eta then
           Real.exp l₀ / (1 + Real.exp l₀) else 0)) =
      (exclBernoulliProdMeasure Ω_N (exclDensity l₀)).real {eta'} *
        ((if eta' x = true ∧ eta = exclAnnihilate x eta' then 1 / (1 + Real.exp l₀) else 0) +
         (if eta' x = false ∧ eta = exclCreate x eta' then
           Real.exp l₀ / (1 + Real.exp l₀) else 0)) := by
  have hden : 1 + Real.exp l₀ ≠ 0 := by linarith [Real.exp_pos l₀]
  have hmass_prod (τ : Ω_N → Bool) :
      (exclBernoulliProdMeasure Ω_N (exclDensity l₀)).real {τ} =
        (if τ x then ((exclDensity l₀ : unitInterval) : ℝ)
          else 1 - ((exclDensity l₀ : unitInterval) : ℝ)) *
          ∏ z ∈ Finset.univ.erase x,
            (if τ z then ((exclDensity l₀ : unitInterval) : ℝ)
              else 1 - ((exclDensity l₀ : unitInterval) : ℝ)) := by
    rw [measureReal_singleton_exclBernoulliProdMeasure,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  by_cases hswap : eta' = Function.update eta x (!eta x)
  · subst hswap
    have hrest : (∏ z ∈ Finset.univ.erase x,
          (if Function.update eta x (!eta x) z then ((exclDensity l₀ : unitInterval) : ℝ)
            else 1 - ((exclDensity l₀ : unitInterval) : ℝ))) =
        ∏ z ∈ Finset.univ.erase x, (if eta z then ((exclDensity l₀ : unitInterval) : ℝ)
          else 1 - ((exclDensity l₀ : unitInterval) : ℝ)) :=
      Finset.prod_congr rfl fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
    cases hx : eta x
    · have ha : eta = exclAnnihilate x (exclCreate x eta) := by
        ext z; by_cases hzx : z = x <;> simp [exclAnnihilate_apply, exclCreate_apply, hzx, hx]
      have hupd : Function.update eta x (!false) = exclCreate x eta := rfl
      rw [hx] at hrest; rw [hupd] at hrest ⊢
      rw [hmass_prod eta, hmass_prod (exclCreate x eta), hrest, coe_exclDensity]
      simp only [hx, exclCreate_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        true_and, false_and, add_zero, zero_add]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]; field_simp [hden]; ring
    · have hc : eta = exclCreate x (exclAnnihilate x eta) := by
        ext z; by_cases hzx : z = x <;> simp [exclCreate_apply, exclAnnihilate_apply, hzx, hx]
      have hupd : Function.update eta x (!true) = exclAnnihilate x eta := rfl
      rw [hx] at hrest; rw [hupd] at hrest ⊢
      rw [hmass_prod eta, hmass_prod (exclAnnihilate x eta), hrest, coe_exclDensity]
      simp only [hx, exclAnnihilate_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        true_and, false_and, add_zero, zero_add]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; field_simp [hden]; ring
  · have hn1 : ¬(eta x = true ∧ eta' = exclAnnihilate x eta) :=
      fun ⟨h1, h2⟩ ↦ hswap (by rw [h2, exclAnnihilate_def, h1]; rfl)
    have hn2 : ¬(eta x = false ∧ eta' = exclCreate x eta) :=
      fun ⟨h1, h2⟩ ↦ hswap (by rw [h2, exclCreate_def, h1]; rfl)
    have hn3 : ¬(eta' x = true ∧ eta = exclAnnihilate x eta') := fun ⟨h1, h2⟩ ↦ hswap (by
      ext z; by_cases hzx : z = x <;> simp [h2, exclAnnihilate_apply, h1, hzx])
    have hn4 : ¬(eta' x = false ∧ eta = exclCreate x eta') := fun ⟨h1, h2⟩ ↦ hswap (by
      ext z; by_cases hzx : z = x <;> simp [h2, exclCreate_apply, h1, hzx])
    simp [hn1, hn2, hn3, hn4]
/-- At `E = 0` and `λ ≡ l₀`, `exclBdRate` is reversible under
`exclBernoulliProdMeasure Ω_N (exclDensity l₀)`. -/
theorem excl_isJumpReversible_bd_equilibrium (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (l₀ : ℝ) : ProbabilityTheory.IsJumpReversible
      (exclBernoulliProdMeasure Ω_N (exclDensity l₀)) (exclBdRate Ω_N N 0 (fun _ ↦ l₀)) := by
  rw [ProbabilityTheory.isJumpReversible_iff]; intro eta eta' _
  simp only [exclBdRate_apply, Pi.zero_apply, inner_zero_left, mul_zero, Real.exp_zero, mul_one]
  rw [← mul_assoc, mul_comm _ (N : ℝ), mul_assoc, ← mul_assoc _ (N : ℝ),
    mul_comm ((exclBernoulliProdMeasure Ω_N (exclDensity l₀)).real {eta'}) (N : ℝ), mul_assoc]
  congr 1; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun _ _ ↦
    excl_single_site_balance Ω_N l₀ x
/-- Equilibrium reversibility theorem: when `E = 0` and `λ ≡ l₀`, `exclTotalRate` satisfies
detailed balance with respect to `exclBernoulliProdMeasure Ω_N (exclDensity l₀)`. -/
theorem excl_isJumpReversible_totalRate_equilibrium
    (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ) (l₀ : ℝ) :
    ProbabilityTheory.IsJumpReversible
      (exclBernoulliProdMeasure Ω_N (exclDensity l₀)) (exclTotalRate Ω_N N 0 (fun _ ↦ l₀)) := by
  rw [exclTotalRate_def]
  exact (excl_isJumpReversible_bulk_zero_field Ω_N N (exclDensity l₀)).add
    (excl_isJumpReversible_bd_equilibrium Ω_N N l₀)
/-- Equilibrium stationarity theorem: when `E = 0` and `λ ≡ l₀`,
`exclBernoulliProdMeasure Ω_N (exclDensity l₀)` is jump-invariant for `exclTotalRate`. -/
theorem excl_isJumpInvariant_totalRate_equilibrium
    (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ) (l₀ : ℝ) :
    ProbabilityTheory.IsJumpInvariant
      (exclBernoulliProdMeasure Ω_N (exclDensity l₀)) (exclTotalRate Ω_N N 0 (fun _ ↦ l₀)) :=
  (excl_isJumpReversible_totalRate_equilibrium Ω_N N l₀).isJumpInvariant
end MicroscopicExclusion

/-! ### 2. Macroscopic Exclusion Medium, Bulk Hamiltonian, and Boundary Hamiltonian -/

section MacroscopicExclusion
variable {d : ℕ}

/-- Logistic reservoir density `R(λ) = ϱ(λ) = e^λ / (1 + e^λ)`. -/
def exclReservoirDensity (l : ℝ) : ℝ := Real.exp l / (1 + Real.exp l)
/-- Pointwise evaluation of `exclReservoirDensity`. -/
@[simp, grind =] theorem exclReservoirDensity_apply (l : ℝ) :
    exclReservoirDensity l = Real.exp l / (1 + Real.exp l) := by rfl
/-- Strict positivity of `exclReservoirDensity`. -/
theorem exclReservoirDensity_pos (l : ℝ) : 0 < exclReservoirDensity l := by
  rw [exclReservoirDensity_apply]; have := Real.exp_pos l; positivity
/-- Strict upper bound `exclReservoirDensity l < 1`. -/
theorem exclReservoirDensity_lt_one (l : ℝ) : exclReservoirDensity l < 1 := by
  rw [exclReservoirDensity_apply]
  exact (div_lt_one (by linarith [Real.exp_pos l])).mpr (by linarith)
/-- Membership `exclReservoirDensity l ∈ (0, 1)`. -/
theorem exclReservoirDensity_mem_Ioo (l : ℝ) : exclReservoirDensity l ∈ Set.Ioo 0 1 :=
  ⟨exclReservoirDensity_pos l, exclReservoirDensity_lt_one l⟩
/-- Complementary vacancy density `1 - R(λ) = 1 / (1 + e^λ)`. -/
theorem one_sub_exclReservoirDensity (l : ℝ) :
    1 - exclReservoirDensity l = 1 / (1 + Real.exp l) := by
  rw [exclReservoirDensity_apply]
  have hden : 1 + Real.exp l ≠ 0 := by linarith [Real.exp_pos l]
  field_simp [hden]; ring
/-- Strict monotonicity of `exclReservoirDensity` on `ℝ`. -/
theorem strictMono_exclReservoirDensity : StrictMono exclReservoirDensity := by
  intro a b hab
  have ha : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
  have hb : 0 < 1 + Real.exp b := by linarith [Real.exp_pos b]
  rw [exclReservoirDensity_apply, exclReservoirDensity_apply, div_lt_div_iff₀ ha hb]
  linarith [Real.exp_lt_exp.mpr hab]
/-- Inverse chemical potential `Ξ(ρ) = log(ρ / (1 - ρ))` for exclusion processes on `(0, 1)`. -/
def exclChemPot (r : ℝ) : ℝ := Real.log (r / (1 - r))
/-- Pointwise evaluation of `exclChemPot`. -/
@[simp, grind =] theorem exclChemPot_apply (r : ℝ) :
    exclChemPot r = Real.log (r / (1 - r)) := by rfl
/-- Left-inverse identity `Ξ(R(λ)) = λ` for all `λ ∈ ℝ`. -/
theorem exclChemPot_exclReservoirDensity (l : ℝ) :
    exclChemPot (exclReservoirDensity l) = l := by
  rw [exclChemPot_apply, one_sub_exclReservoirDensity, exclReservoirDensity_apply]
  have hden : 1 + Real.exp l ≠ 0 := by linarith [Real.exp_pos l]
  have hdiv : (Real.exp l / (1 + Real.exp l)) / (1 / (1 + Real.exp l)) = Real.exp l := by
    field_simp [hden]
  rw [hdiv, Real.log_exp]
/-- Odds-ratio identity `exp(Ξ(r)) = r / (1 - r)` on `(0, 1)`. -/
theorem exp_exclChemPot {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Real.exp (exclChemPot r) = r / (1 - r) := by
  rw [exclChemPot_apply]; exact Real.exp_log (div_pos hr.1 (sub_pos.mpr hr.2))
/-- Right-inverse identity `R(Ξ(r)) = r` on `(0, 1)`. -/
theorem exclReservoirDensity_exclChemPot {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    exclReservoirDensity (exclChemPot r) = r := by
  rw [exclReservoirDensity_apply, exp_exclChemPot hr]
  have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'; field_simp [hr1]; ring
/-- Homogeneous Bernoulli mixing free energy `f(r) = r log r + (1 - r) log(1 - r)`. -/
def exclFreeEnergy (r : ℝ) : ℝ := r * Real.log r + (1 - r) * Real.log (1 - r)
/-- Definitional expansion of `exclFreeEnergy`. -/
theorem exclFreeEnergy_def :
    exclFreeEnergy = fun r : ℝ ↦ r * Real.log r + (1 - r) * Real.log (1 - r) := by rfl
/-- Pointwise evaluation of `exclFreeEnergy`. -/
@[simp, grind =] theorem exclFreeEnergy_apply (r : ℝ) :
    exclFreeEnergy r = r * Real.log r + (1 - r) * Real.log (1 - r) := by rfl
/-- First derivative `f'(r) = log(r / (1 - r))` of `exclFreeEnergy` on `(0, 1)`. -/
theorem hasDerivAt_exclFreeEnergy {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt exclFreeEnergy (exclChemPot r) r := by
  rw [exclFreeEnergy_def, exclChemPot_apply]
  have hr0 : r ≠ 0 := hr.1.ne'; have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1 := (hasDerivAt_id r).mul (Real.hasDerivAt_log hr0)
  have hsub := HasDerivAt.const_sub 1 (hasDerivAt_id r)
  have h2 := hsub.mul ((Real.hasDerivAt_log hr1).comp r hsub)
  refine (h1.add h2).congr_deriv ?_
  rw [Real.log_div hr0 hr1]; simp only [id_eq, Function.comp_apply]; field_simp [hr0, hr1]; ring
/-- Derivative `(r(1 - r))⁻¹` of `exclChemPot` on `(0, 1)`. -/
theorem hasDerivAt_exclChemPot {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt exclChemPot ((r * (1 - r))⁻¹) r := by
  have hr0 : r ≠ 0 := hr.1.ne'; have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have heq : exclChemPot =ᶠ[𝓝 r] fun s : ℝ ↦ Real.log s - Real.log (1 - s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [exclChemPot_apply, Real.log_div hs.1.ne' (sub_pos.mpr hs.2).ne']
  have hsub := HasDerivAt.const_sub 1 (hasDerivAt_id r)
  refine (((Real.hasDerivAt_log hr0).sub
    ((Real.hasDerivAt_log hr1).comp r hsub)).congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hr0, hr1]; ring
/-- Strict monotonicity of `exclChemPot` on `(0, 1)`. -/
theorem strictMonoOn_exclChemPot : StrictMonoOn exclChemPot (Set.Ioo 0 1) := by
  intro a ha b hb hab; rw [exclChemPot_apply, exclChemPot_apply]
  refine Real.log_lt_log (div_pos ha.1 (sub_pos.mpr ha.2)) ?_
  rw [div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]; linarith
/-- Smoothness (`C^∞`) of `exclChemPot` on `(0, 1)`. -/
theorem contDiffOn_exclChemPot {n : ℕ∞} : ContDiffOn ℝ n exclChemPot (Set.Ioo 0 1) :=
  Real.contDiffOn_log.comp (contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id)
    fun _ hr ↦ (sub_pos.mpr hr.2).ne')
    fun _ hr ↦ Set.mem_compl_singleton_iff.mpr (div_pos hr.1 (sub_pos.mpr hr.2)).ne'
/-- `C²` regularity of `exclFreeEnergy` on `(0, 1)`. -/
theorem contDiffOn_exclFreeEnergy : ContDiffOn ℝ 2 exclFreeEnergy (Set.Ioo 0 1) := by
  rw [exclFreeEnergy_def]
  have hlog1 : ContDiffOn ℝ 2 Real.log (Set.Ioo 0 1) :=
    Real.contDiffOn_log.mono fun r hr ↦ Set.mem_compl_singleton_iff.mpr hr.1.ne'
  have hlog2 : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.log (1 - r)) (Set.Ioo 0 1) :=
    Real.contDiffOn_log.comp (contDiffOn_const.sub contDiffOn_id) fun r hr ↦
      Set.mem_compl_singleton_iff.mpr (sub_pos.mpr hr.2).ne'
  exact (contDiffOn_id.mul hlog1).add ((contDiffOn_const.sub contDiffOn_id).mul hlog2)
/-- Macroscopic continuum `DiffusiveMedium d` associated with the exclusion process on `Ω` with
boundary coupling `kappa`, diffusivity `D(ρ) = 1`, mobility `σ(ρ) = ρ(1 - ρ) I`, free energy
`exclFreeEnergy`, and nearest-neighbor birth–death boundary jump measure. -/
def exclusionMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : DiffusiveMedium d where
  domain := Ω; densityRange := Set.Ioo 0 1; potentialRange := Set.univ; kappa := kappa
  diffusivity _ := 1; mobility r := (r * (1 - r)) • 1; freeEnergy := exclFreeEnergy
  bdJumpMeasure l r := ENNReal.ofReal ((1 - r) * exclReservoirDensity l) • Measure.dirac 1 +
    ENNReal.ofReal (r * (1 - exclReservoirDensity l)) • Measure.dirac (-1)
/-- Spatial domain of `exclusionMedium`. -/
@[simp, grind =] theorem exclusionMedium_domain (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : (exclusionMedium Ω kappa).domain = Ω := by rfl
/-- Admissible density range `(0, 1)` of `exclusionMedium`. -/
@[simp, grind =] theorem exclusionMedium_densityRange (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    (exclusionMedium Ω kappa).densityRange = Set.Ioo 0 1 := by rfl
/-- Admissible potential range `ℝ` of `exclusionMedium`. -/
@[simp, grind =] theorem exclusionMedium_potentialRange (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    (exclusionMedium Ω kappa).potentialRange = Set.univ := by rfl
/-- Boundary coupling function of `exclusionMedium`. -/
@[simp, grind =] theorem exclusionMedium_kappa (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : (exclusionMedium Ω kappa).kappa = kappa := by rfl
/-- Unit diffusivity matrix of `exclusionMedium`. -/
@[simp, grind =] theorem exclusionMedium_diffusivity (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    (exclusionMedium Ω kappa).diffusivity r = 1 := by rfl
/-- Mobility matrix `r(1 - r) • 1` of `exclusionMedium`. -/
@[simp, grind =] theorem exclusionMedium_mobility (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    (exclusionMedium Ω kappa).mobility r = (r * (1 - r)) • 1 := by rfl
/-- Free energy density of `exclusionMedium`. -/
@[simp, grind =] theorem exclusionMedium_freeEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    (exclusionMedium Ω kappa).freeEnergy = exclFreeEnergy := by rfl
/-- Boundary jump measure of `exclusionMedium`. -/
@[simp, grind =] theorem exclusionMedium_bdJumpMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (l r : ℝ) :
    (exclusionMedium Ω kappa).bdJumpMeasure l r =
      ENNReal.ofReal ((1 - r) * exclReservoirDensity l) • Measure.dirac 1 +
        ENNReal.ofReal (r * (1 - exclReservoirDensity l)) • Measure.dirac (-1) := by rfl
/-- First derivative `freeEnergyDeriv (exclusionMedium Ω kappa) r = exclChemPot r` on `(0, 1)`. -/
theorem freeEnergyDeriv_exclusionMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    freeEnergyDeriv (exclusionMedium Ω kappa) r = exclChemPot r := by
  rw [freeEnergyDeriv_def, exclusionMedium_freeEnergy]; exact (hasDerivAt_exclFreeEnergy hr).deriv
/-- Second derivative `freeEnergySecondDeriv (exclusionMedium Ω kappa) r = (r(1 - r))⁻¹` on
`(0, 1)`. -/
theorem freeEnergySecondDeriv_exclusionMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    freeEnergySecondDeriv (exclusionMedium Ω kappa) r = (r * (1 - r))⁻¹ := by
  rw [freeEnergySecondDeriv_def, exclusionMedium_freeEnergy]
  have heq : deriv exclFreeEnergy =ᶠ[𝓝 r] exclChemPot := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using (hasDerivAt_exclFreeEnergy hs).deriv
  rw [Filter.EventuallyEq.deriv_eq heq]; exact (hasDerivAt_exclChemPot hr).deriv
/-- Local Einstein relation `D(r) = f''(r) • σ(r)` for `exclusionMedium`. -/
theorem hasEinsteinRelation_exclusionMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : HasEinsteinRelation (exclusionMedium Ω kappa) := by
  rw [hasEinsteinRelation_iff]; intro r hr; rw [exclusionMedium_densityRange] at hr
  rw [exclusionMedium_diffusivity, exclusionMedium_mobility,
    freeEnergySecondDeriv_exclusionMedium Ω kappa hr, smul_smul,
    inv_mul_cancel₀ (mul_pos hr.1 (sub_pos.mpr hr.2)).ne', one_smul]
private instance isFiniteMeasure_exclusionMedium_bdJumpMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (l r : ℝ) :
    IsFiniteMeasure ((exclusionMedium Ω kappa).bdJumpMeasure l r) := by
  rw [exclusionMedium_bdJumpMeasure]
  have h1 := (Measure.dirac (1 : ℝ)).smul_finite
    (ENNReal.ofReal_ne_top (r := (1 - r) * exclReservoirDensity l))
  have h2 := (Measure.dirac (-1 : ℝ)).smul_finite
    (ENNReal.ofReal_ne_top (r := r * (1 - exclReservoirDensity l)))
  infer_instance
/-- For any nonempty bounded Lipschitz domain `Ω` and continuous strictly positive `kappa`,
`exclusionMedium Ω kappa` satisfies `IsDiffusiveMedium`. -/
theorem isDiffusiveMedium_exclusionMedium {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty)
    {kappa : EuclideanSpace ℝ (Fin d) → ℝ} (hκ_cont : Continuous kappa)
    (hκ_pos : ∀ x, 0 < kappa x) : IsDiffusiveMedium (exclusionMedium Ω kappa) := by
  rw [isDiffusiveMedium_iff]
  refine ⟨hΩ, hne, isOpen_Ioo, ⟨1 / 2, by norm_num⟩, isOpen_univ, ⟨0, trivial⟩,
    hκ_cont, hκ_pos, ?_, fun _ _ ↦ contDiffOn_const, ?_, contDiffOn_exclFreeEnergy,
    hasEinsteinRelation_exclusionMedium Ω kappa, fun _ _ _ _ ↦ inferInstance⟩
  · intro r hr; rw [exclusionMedium_densityRange] at hr
    rw [exclusionMedium_diffusivity, exclusionMedium_mobility]
    exact ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (mul_pos hr.1 (sub_pos.mpr hr.2))⟩
  · intro i j
    simp only [exclusionMedium_mobility, Matrix.smul_apply, smul_eq_mul,
      exclusionMedium_densityRange]
    exact (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).mul contDiffOn_const
/-- `exclusionMedium Ω kappa` has scalar diffusivity `1`, mobility `r(1 - r)`, and `d(r) = r`. -/
theorem hasScalarDiffusivity_exclusionMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasScalarDiffusivity (exclusionMedium Ω kappa) (fun _ ↦ 1) (fun r ↦ r * (1 - r)) id := by
  rw [hasScalarDiffusivity_iff]
  exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun r _ ↦ hasDerivAt_id r⟩
/-- Bulk Hamiltonian formula for `exclusionMedium Ω kappa`. -/
theorem excl_bulkHamiltonian_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    bulkHamiltonian (exclusionMedium Ω kappa) E rho F =
      ∫ x in Ω, (-⟪∇ rho x, ∇ F x⟫_ℝ + rho x * (1 - rho x) * ⟪E x + ∇ F x, ∇ F x⟫_ℝ) := by
  have hone (v : EuclideanSpace ℝ (Fin d)) :
      Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [bulkHamiltonian_def, exclusionMedium_domain]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [exclusionMedium_diffusivity, exclusionMedium_mobility, map_smul,
    LinearMap.smul_apply, hone, real_inner_smul_left]
/-- Split two-integral representation of the exclusion bulk Hamiltonian on `Ω`. -/
theorem excl_bulkHamiltonian_eq_sub_add (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ)
    (h1 : IntegrableOn (fun x ↦ ⟪∇ rho x, ∇ F x⟫_ℝ) Ω)
    (h2 : IntegrableOn (fun x ↦ rho x * (1 - rho x) * ⟪E x + ∇ F x, ∇ F x⟫_ℝ) Ω) :
    bulkHamiltonian (exclusionMedium Ω kappa) E rho F =
      -(∫ x in Ω, ⟪∇ rho x, ∇ F x⟫_ℝ) +
        ∫ x in Ω, rho x * (1 - rho x) * ⟪E x + ∇ F x, ∇ F x⟫_ℝ := by
  rw [excl_bulkHamiltonian_eq,
    integral_add (f := fun x ↦ -⟪∇ rho x, ∇ F x⟫_ℝ) h1.neg h2, integral_neg]
/-- Single-site boundary jump rate measure `r_λ(x, dy)` of the exclusion reservoir on `{0, 1}`. -/
def exclSiteJumpMeasure (l x : ℝ) : Measure ℝ :=
  if x = 0 then ENNReal.ofReal (exclReservoirDensity l) • Measure.dirac 1
  else if x = 1 then ENNReal.ofReal (1 - exclReservoirDensity l) • Measure.dirac 0 else 0
/-- Definitional expansion of `exclSiteJumpMeasure`. -/
theorem exclSiteJumpMeasure_def (l x : ℝ) : exclSiteJumpMeasure l x =
    if x = 0 then ENNReal.ofReal (exclReservoirDensity l) • Measure.dirac 1
    else if x = 1 then ENNReal.ofReal (1 - exclReservoirDensity l) • Measure.dirac 0 else 0 := by
  rfl
/-- Single-site Bernoulli reservoir measure `(1 - R(λ)) δ_0 + R(λ) δ_1` on `ℝ`. -/
def exclSiteBernoulliMeasure (l : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - exclReservoirDensity l) • Measure.dirac 0 +
    ENNReal.ofReal (exclReservoirDensity l) • Measure.dirac 1
/-- Definitional expansion of `exclSiteBernoulliMeasure`. -/
theorem exclSiteBernoulliMeasure_def (l : ℝ) : exclSiteBernoulliMeasure l =
    ENNReal.ofReal (1 - exclReservoirDensity l) • Measure.dirac 0 +
      ENNReal.ofReal (exclReservoirDensity l) • Measure.dirac 1 := by rfl
/-- Evaluation `(ℒ_λ f)(0) = (e^λ / (1 + e^λ)) (f(1) - f(0))` of the boundary generator at `0`. -/
theorem excl_microGenerator_zero (l : ℝ) (f : ℝ → ℝ) :
    microGenerator (exclSiteJumpMeasure l) f 0 =
      (Real.exp l / (1 + Real.exp l)) * (f 1 - f 0) := by
  rw [microGenerator_apply, exclSiteJumpMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (exclReservoirDensity_pos l).le,
    smul_eq_mul, exclReservoirDensity_apply]
/-- Evaluation `(ℒ_λ f)(1) = (1 / (1 + e^λ)) (f(0) - f(1))` of the boundary generator at `1`. -/
theorem excl_microGenerator_one (l : ℝ) (f : ℝ → ℝ) :
    microGenerator (exclSiteJumpMeasure l) f 1 = (1 / (1 + Real.exp l)) * (f 0 - f 1) := by
  have hnn : 0 ≤ 1 - exclReservoirDensity l := sub_nonneg.mpr (exclReservoirDensity_lt_one l).le
  rw [microGenerator_apply, exclSiteJumpMeasure_def, ite_eq_right_iff.mpr (by norm_num),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hnn, smul_eq_mul, one_sub_exclReservoirDensity]
/-- Reversibility of `exclSiteJumpMeasure l` under `exclSiteBernoulliMeasure l`. -/
theorem excl_isMicroReversible_site (l : ℝ) :
    IsMicroReversible (exclSiteBernoulliMeasure l) (exclSiteJumpMeasure l) := by
  rw [isMicroReversible_iff]; intro Φ _ _
  have hR0 : 0 ≤ exclReservoirDensity l := (exclReservoirDensity_pos l).le
  have hR1 : 0 ≤ 1 - exclReservoirDensity l := sub_nonneg.mpr (exclReservoirDensity_lt_one l).le
  have eval_int (Ψ : ℝ → ℝ → ℝ) :
      ∫ x, ∫ y, Ψ x y ∂(exclSiteJumpMeasure l x) ∂(exclSiteBernoulliMeasure l) =
        (1 - exclReservoirDensity l) * (exclReservoirDensity l * Ψ 0 1) +
          exclReservoirDensity l * ((1 - exclReservoirDensity l) * Ψ 1 0) := by
    rw [exclSiteBernoulliMeasure_def, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      exclSiteJumpMeasure_def, exclSiteJumpMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hR0, ENNReal.toReal_ofReal hR1,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [eval_int Φ, eval_int (fun x y ↦ Φ y x)]; ring
/-- Stationarity of `exclSiteBernoulliMeasure l` under `exclSiteJumpMeasure l`. -/
theorem excl_isMicroInvariant_site (l : ℝ) :
    IsMicroInvariant (exclSiteBernoulliMeasure l) (exclSiteJumpMeasure l) :=
  (excl_isMicroReversible_site l).isMicroInvariant
/-- Closed-form boundary moment formula `ℳ^{bd}_{λ, ρ}(p) = (1 - ρ) R(λ)(e^p - 1) +
ρ (1 - R(λ))(e^{-p} - 1)` for `exclusionMedium` when `ρ ∈ [0, 1]`. -/
theorem excl_bdMoment_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ) {r : ℝ} (hr : r ∈ Set.Icc 0 1) (p : ℝ) :
    bdMoment (exclusionMedium Ω kappa) l r p =
      (1 - r) * exclReservoirDensity l * (Real.exp p - 1) +
        r * (1 - exclReservoirDensity l) * (Real.exp (-p) - 1) :=
  bdMoment_dirac_pair (exclusionMedium Ω kappa) l r p _ _
    (mul_nonneg (sub_nonneg.mpr hr.2) (exclReservoirDensity_pos l).le)
    (mul_nonneg hr.1 (sub_nonneg.mpr (exclReservoirDensity_lt_one l).le))
    (exclusionMedium_bdJumpMeasure Ω kappa l r)
/-- Extended-real boundary moment evaluation for `exclusionMedium` when `ρ ∈ [0, 1]`. -/
theorem excl_bdMomentExt_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ) {r : ℝ} (hr : r ∈ Set.Icc 0 1) (p : ℝ) :
    bdMomentExt (exclusionMedium Ω kappa) l r p =
      (((1 - r) * exclReservoirDensity l * (Real.exp p - 1) +
        r * (1 - exclReservoirDensity l) * (Real.exp (-p) - 1) : ℝ) : EReal) :=
  bdMomentExt_dirac_pair (exclusionMedium Ω kappa) l r p _ _
    (mul_nonneg (sub_nonneg.mpr hr.2) (exclReservoirDensity_pos l).le)
    (mul_nonneg hr.1 (sub_nonneg.mpr (exclReservoirDensity_lt_one l).le))
    (exclusionMedium_bdJumpMeasure Ω kappa l r)
/-- Momentum derivative of `bdMoment (exclusionMedium Ω kappa) l r` for `r ∈ [0, 1]`. -/
theorem excl_hasDerivAt_bdMoment (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ) {r : ℝ} (hr : r ∈ Set.Icc 0 1) (p : ℝ) :
    HasDerivAt (bdMoment (exclusionMedium Ω kappa) l r)
      ((1 - r) * exclReservoirDensity l * Real.exp p -
        r * (1 - exclReservoirDensity l) * Real.exp (-p)) p := by
  have hfun : bdMoment (exclusionMedium Ω kappa) l r =
      fun q ↦ (1 - r) * exclReservoirDensity l * (Real.exp q - 1) +
        r * (1 - exclReservoirDensity l) * (Real.exp (-q) - 1) :=
    funext fun q ↦ excl_bdMoment_eq Ω kappa l hr q
  rw [hfun]
  have h1 := ((Real.hasDerivAt_exp p).sub_const 1).const_mul ((1 - r) * exclReservoirDensity l)
  have h2 := (((Real.hasDerivAt_exp (-p)).comp p (hasDerivAt_id p).neg).sub_const 1).const_mul
    (r * (1 - exclReservoirDensity l))
  exact (h1.add h2).congr_deriv (by ring)
/-- Zero-momentum derivative `(ℳ^{bd}_{λ, ρ})'(0) = R(λ) - ρ` for `exclusionMedium` on
`[0, 1]`. -/
@[simp, grind =] theorem excl_bdMomentDerivP_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (l : ℝ) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    bdMomentDerivP (exclusionMedium Ω kappa) l r 0 = exclReservoirDensity l - r := by
  rw [bdMomentDerivP_def, (excl_hasDerivAt_bdMoment Ω kappa l hr 0).deriv]; simp; ring
private lemma integrable_exp_exclusionMedium_bdJumpMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (kappa : EuclideanSpace ℝ (Fin d) → ℝ) (l r p : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (p * x)) ((exclusionMedium Ω kappa).bdJumpMeasure l r) := by
  rw [exclusionMedium_bdJumpMeasure]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
/-- `exclusionMedium Ω kappa` satisfies `IsEquilibriumBoundary`. -/
theorem isEquilibriumBoundary_exclusionMedium (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) : IsEquilibriumBoundary (exclusionMedium Ω kappa) := by
  rw [isEquilibriumBoundary_iff]; intro l _ r hr; rw [exclusionMedium_densityRange] at hr
  have hr_Icc : r ∈ Set.Icc 0 1 := Ioo_subset_Icc_self hr
  refine ⟨integrable_exp_exclusionMedium_bdJumpMeasure Ω kappa l r _, ?_,
    ⟨-1, 1, by norm_num, by norm_num,
      integrable_exp_exclusionMedium_bdJumpMeasure Ω kappa l r (-1),
      integrable_exp_exclusionMedium_bdJumpMeasure Ω kappa l r 1⟩, ?_, ?_⟩
  · rw [freeEnergyDeriv_exclusionMedium Ω kappa hr, excl_bdMoment_eq Ω kappa l hr_Icc]
    have hr0 : r ≠ 0 := hr.1.ne'; have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
    have hden : 1 + Real.exp l ≠ 0 := by linarith [Real.exp_pos l]
    have hexp : Real.exp l ≠ 0 := (Real.exp_pos l).ne'
    have hexp_pos : Real.exp (exclChemPot r - l) =
        (r * (1 - exclReservoirDensity l)) / ((1 - r) * exclReservoirDensity l) := by
      rw [Real.exp_sub, exp_exclChemPot hr]; simp only [exclReservoirDensity_apply]
      field_simp [hr1, hden, hexp]; ring
    have hexp_neg : Real.exp (-(exclChemPot r - l)) =
        ((1 - r) * exclReservoirDensity l) / (r * (1 - exclReservoirDensity l)) := by
      rw [Real.exp_neg, hexp_pos, inv_div]
    have hR0 : exclReservoirDensity l ≠ 0 := (exclReservoirDensity_pos l).ne'
    have hR1 : 1 - exclReservoirDensity l ≠ 0 := (sub_pos.mpr (exclReservoirDensity_lt_one l)).ne'
    rw [hexp_pos, hexp_neg]; field_simp [hr0, hr1, hR0, hR1]; ring
  · rw [freeEnergyDeriv_exclusionMedium Ω kappa hr, excl_bdMomentDerivP_zero Ω kappa l hr_Icc]
    have hR_mem : exclReservoirDensity l ∈ Set.Ioo 0 1 := exclReservoirDensity_mem_Ioo l
    rcases lt_trichotomy r (exclReservoirDensity l) with hlt | rfl | hgt
    · have h1 := strictMonoOn_exclChemPot hr hR_mem hlt
      rw [exclChemPot_exclReservoirDensity] at h1
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · simp
    · have h1 := strictMonoOn_exclChemPot hR_mem hr hgt
      rw [exclChemPot_exclReservoirDensity] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · rw [freeEnergyDeriv_exclusionMedium Ω kappa hr, excl_bdMomentDerivP_zero Ω kappa l hr_Icc,
      sub_eq_zero]
    refine ⟨by rintro ⟨⟩; exact exclChemPot_exclReservoirDensity l, fun h ↦ ?_⟩
    have hR := congrArg exclReservoirDensity h
    rw [exclReservoirDensity_exclChemPot hr] at hR; exact hR.symm
/-- For any bounded Lipschitz domain `Ω` and continuous nonnegative `kappa`, `exclusionMedium Ω
kappa` satisfies `HasQuadraticBoundaryTaylor`. -/
theorem hasQuadraticBoundaryTaylor_exclusionMedium {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) {kappa : EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ_cont : Continuous kappa) (hκ_nn : ∀ x, 0 ≤ kappa x) :
    HasQuadraticBoundaryTaylor (exclusionMedium Ω kappa) := by
  have hident (y : EuclideanSpace ℝ (Fin d)) (l : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (p : ℝ) :
      bdTaylorFunctional (exclusionMedium Ω kappa) y l r p =
        kappa y * ((1 - r) * exclReservoirDensity l * (Real.exp p - 1 - p) +
          r * (1 - exclReservoirDensity l) * (Real.exp (-p) - 1 - (-p))) := by
    have hr_Icc : r ∈ Set.Icc 0 1 := Ioo_subset_Icc_self hr
    rw [bdTaylorFunctional_eq_sub, exclusionMedium_kappa, excl_bdMoment_eq Ω kappa l hr_Icc p,
      excl_bdMomentDerivP_zero Ω kappa l hr_Icc]; ring
  rw [hasQuadraticBoundaryTaylor_iff]
  refine ⟨fun y l r p _ hr _ ↦ ?_, fun K_l _ _ K_r hKr _ ↦ ?_⟩
  · rw [exclusionMedium_densityRange] at hr; rw [hident y l hr p]
    have hC := mul_nonneg (sub_nonneg.mpr hr.2.le) (exclReservoirDensity_pos l).le
    have hA := mul_nonneg hr.1.le (sub_nonneg.mpr (exclReservoirDensity_lt_one l).le)
    have hp1 : 0 ≤ Real.exp p - 1 - p := by linarith [Real.add_one_le_exp p]
    have hp2 : 0 ≤ Real.exp (-p) - 1 - (-p) := by linarith [Real.add_one_le_exp (-p)]
    exact mul_nonneg (hκ_nn y) (add_nonneg (mul_nonneg hC hp1) (mul_nonneg hA hp2))
  · rw [exclusionMedium_domain]
    have hcomp : IsCompact (frontier Ω) := isCompact_of_isClosed_isBounded isClosed_frontier
      ((isBoundedLipschitzDomain_iff.mp hΩ).1.closure.subset frontier_subset_closure)
    by_cases hfr : (frontier Ω).Nonempty
    · obtain ⟨y₀, _, hmax⟩ := hcomp.exists_isMaxOn hfr hκ_cont.continuousOn
      refine ⟨1, zero_lt_one, kappa y₀ * 2, mul_nonneg (hκ_nn y₀) zero_le_two,
        fun y hy l _ r hr_K p hp ↦ ?_⟩
      have hr : r ∈ Set.Ioo 0 1 := hKr hr_K; rw [hident y l hr p]
      have hC_le : (1 - r) * exclReservoirDensity l ≤ 1 := by
        nlinarith [hr.1, hr.2, exclReservoirDensity_pos l, exclReservoirDensity_lt_one l]
      have hA_le : r * (1 - exclReservoirDensity l) ≤ 1 := by
        nlinarith [hr.1, hr.2, exclReservoirDensity_pos l, exclReservoirDensity_lt_one l]
      have hp1 : Real.exp p - 1 - p ≤ p ^ 2 :=
        (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hp)
      have hp2 : Real.exp (-p) - 1 - (-p) ≤ p ^ 2 := by
        simpa [abs_neg] using (le_abs_self _).trans
          (Real.abs_exp_sub_one_sub_id_le (x := -p) (by simpa using hp))
      have hnn1 : 0 ≤ Real.exp p - 1 - p := by linarith [Real.add_one_le_exp p]
      have hnn2 : 0 ≤ Real.exp (-p) - 1 - (-p) := by linarith [Real.add_one_le_exp (-p)]
      have hsum_le : (1 - r) * exclReservoirDensity l * (Real.exp p - 1 - p) +
          r * (1 - exclReservoirDensity l) * (Real.exp (-p) - 1 - (-p)) ≤ 2 * p ^ 2 := by
        nlinarith [mul_le_mul hC_le hp1 hnn1 zero_le_one, mul_le_mul hA_le hp2 hnn2 zero_le_one]
      have hsum_nn : 0 ≤ (1 - r) * exclReservoirDensity l * (Real.exp p - 1 - p) +
          r * (1 - exclReservoirDensity l) * (Real.exp (-p) - 1 - (-p)) :=
        add_nonneg
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) (exclReservoirDensity_pos l).le) hnn1)
          (mul_nonneg
            (mul_nonneg hr.1.le (sub_nonneg.mpr (exclReservoirDensity_lt_one l).le)) hnn2)
      linarith [mul_le_mul (hmax hy) hsum_le hsum_nn (hκ_nn y₀)]
    · rw [Set.not_nonempty_iff_eq_empty] at hfr
      exact ⟨1, zero_lt_one, 0, le_rfl, fun y hy ↦ False.elim (by simp [hfr] at hy)⟩
end MacroscopicExclusion

/-! ### 3. Boundary Coincidence, 1D Quasi-Potential ODE, and Nonequilibrium Witness -/

section QuasiPotential1D
/-- Boundary coincidence `σ(p) ℳ^{bd}_{μ, ϱ}(f'(ϱ) - f'(p)) = (ϱ - p) (ℳ^{bd}_{μ, p})'(0)` for
`exclusionMedium Ω kappa` with `σ(r) = r(1 - r)` and `d(r) = r`. -/
theorem excl_hasBoundaryCoincidenceRelation {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundaryCoincidenceRelation (exclusionMedium Ω kappa) (fun r ↦ r * (1 - r)) id := by
  rw [hasBoundaryCoincidenceRelation_iff]; intro μ _ ϱ hϱ p hp
  rw [exclusionMedium_densityRange] at hϱ hp
  rw [freeEnergyDeriv_exclusionMedium Ω kappa hϱ, freeEnergyDeriv_exclusionMedium Ω kappa hp,
    excl_bdMoment_eq Ω kappa μ (Ioo_subset_Icc_self hϱ),
    excl_bdMomentDerivP_zero Ω kappa μ (Ioo_subset_Icc_self hp)]
  have hϱ0 : ϱ ≠ 0 := hϱ.1.ne'; have hϱ1 : 1 - ϱ ≠ 0 := (sub_pos.mpr hϱ.2).ne'
  have hp0 : p ≠ 0 := hp.1.ne'; have hp1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hexp_pos : Real.exp (exclChemPot ϱ - exclChemPot p) = (ϱ * (1 - p)) / ((1 - ϱ) * p) := by
    rw [Real.exp_sub, exp_exclChemPot hϱ, exp_exclChemPot hp]; field_simp [hϱ1, hp0, hp1]
  have hexp_neg : Real.exp (-(exclChemPot ϱ - exclChemPot p)) =
      ((1 - ϱ) * p) / (ϱ * (1 - p)) := by rw [Real.exp_neg, hexp_pos, inv_div]
  rw [hexp_pos, hexp_neg, id_eq, id_eq]; field_simp [hϱ0, hϱ1, hp0, hp1]; ring
/-- Explicit 1D auxiliary boundary-value problem on `Ω = (0, 1)` for the exclusion process at
vanishing external field. -/
def SolvesExclAuxODE (kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ) : Prop :=
  (∀ x ∈ MeasureTheory.euclideanInterval 0 1,
    (Δ F) x = (rho x - F x) * ‖∇ F x‖ ^ 2 / (F x * (1 - F x))) ∧
  (⟪∇ F (EuclideanSpace.single 0 0),
      outerUnitNormal (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single 0 0)⟫_ℝ =
    kappa (EuclideanSpace.single 0 0) *
      (exclReservoirDensity (lam (EuclideanSpace.single 0 0)) - F (EuclideanSpace.single 0 0))) ∧
  (⟪∇ F (EuclideanSpace.single 0 1),
      outerUnitNormal (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single 0 1)⟫_ℝ =
    kappa (EuclideanSpace.single 0 1) *
      (exclReservoirDensity (lam (EuclideanSpace.single 0 1)) - F (EuclideanSpace.single 0 1)))
/-- Characterization of `SolvesExclAuxODE`. -/
@[simp, grind =] theorem solvesExclAuxODE_iff {kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ} :
    SolvesExclAuxODE kappa lam rho F ↔
      (∀ x ∈ MeasureTheory.euclideanInterval 0 1,
        (Δ F) x = (rho x - F x) * ‖∇ F x‖ ^ 2 / (F x * (1 - F x))) ∧
      (⟪∇ F (EuclideanSpace.single 0 0),
          outerUnitNormal (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single 0 0)⟫_ℝ =
        kappa (EuclideanSpace.single 0 0) *
          (exclReservoirDensity (lam (EuclideanSpace.single 0 0)) -
            F (EuclideanSpace.single 0 0))) ∧
      (⟪∇ F (EuclideanSpace.single 0 1),
          outerUnitNormal (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single 0 1)⟫_ℝ =
        kappa (EuclideanSpace.single 0 1) *
          (exclReservoirDensity (lam (EuclideanSpace.single 0 1)) -
            F (EuclideanSpace.single 0 1))) := by rfl
private lemma inner_grad_single_one_eq_deriv {F : EuclideanSpace ℝ (Fin 1) → ℝ} {a : ℝ}
    (hF : DifferentiableAt ℝ F (EuclideanSpace.single 0 a)) :
    ⟪∇ F (EuclideanSpace.single 0 a), EuclideanSpace.single 0 1⟫_ℝ =
      deriv (fun s ↦ F (EuclideanSpace.single 0 s)) a := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) 1)
  have hfun : ∀ s : ℝ, L s = EuclideanSpace.single (0 : Fin 1) s := fun s ↦ by
    ext i; fin_cases i; simp [L]
  have hd : HasDerivAt (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) s)
      (EuclideanSpace.single (0 : Fin 1) 1) a := by
    have := L.hasDerivAt (x := a); rw [hfun 1] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hfun s).symm)
  have hval := (hF.hasGradientAt.hasFDerivAt.comp_hasDerivAt a hd).deriv
  rw [InnerProductSpace.toDual_apply_apply] at hval; exact hval.symm
/-- Left-endpoint outer-normal derivative identity `-F'(0) = ∇F(0) · n(0)` on `(0, 1)`. -/
theorem excl_inner_grad_outerUnitNormal_left {F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF : DifferentiableAt ℝ F (EuclideanSpace.single 0 0)) :
    ⟪∇ F (EuclideanSpace.single 0 0),
        outerUnitNormal (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single 0 0)⟫_ℝ =
      -deriv (fun s ↦ F (EuclideanSpace.single 0 s)) 0 := by
  rw [outerUnitNormal_def, MeasureTheory.outerNormal_euclideanInterval_left zero_lt_one,
    inner_neg_right, inner_grad_single_one_eq_deriv hF]
/-- Right-endpoint outer-normal derivative identity `F'(1) = ∇F(1) · n(1)` on `(0, 1)`. -/
theorem excl_inner_grad_outerUnitNormal_right {F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF : DifferentiableAt ℝ F (EuclideanSpace.single 0 1)) :
    ⟪∇ F (EuclideanSpace.single 0 1),
        outerUnitNormal (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single 0 1)⟫_ℝ =
      deriv (fun s ↦ F (EuclideanSpace.single 0 s)) 1 := by
  rw [outerUnitNormal_def, MeasureTheory.outerNormal_euclideanInterval_right zero_lt_one,
    inner_grad_single_one_eq_deriv hF]
/-- Scalar endpoint-derivative characterization of `SolvesExclAuxODE`: `-F'(0) = κ(0)(ϱ(λ(0)) -
F(0))` and `F'(1) = κ(1)(ϱ(λ(1)) - F(1))`. -/
theorem solvesExclAuxODE_iff_endpoint_deriv {kappa lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF0 : DifferentiableAt ℝ F (EuclideanSpace.single 0 0))
    (hF1 : DifferentiableAt ℝ F (EuclideanSpace.single 0 1)) :
    SolvesExclAuxODE kappa lam rho F ↔
      (∀ x ∈ MeasureTheory.euclideanInterval 0 1,
        (Δ F) x = (rho x - F x) * ‖∇ F x‖ ^ 2 / (F x * (1 - F x))) ∧
      (-deriv (fun s ↦ F (EuclideanSpace.single 0 s)) 0 =
        kappa (EuclideanSpace.single 0 0) *
          (exclReservoirDensity (lam (EuclideanSpace.single 0 0)) -
            F (EuclideanSpace.single 0 0))) ∧
      (deriv (fun s ↦ F (EuclideanSpace.single 0 s)) 1 =
        kappa (EuclideanSpace.single 0 1) *
          (exclReservoirDensity (lam (EuclideanSpace.single 0 1)) -
            F (EuclideanSpace.single 0 1))) := by
  rw [solvesExclAuxODE_iff, excl_inner_grad_outerUnitNormal_left hF0,
    excl_inner_grad_outerUnitNormal_right hF1]
private lemma excl_grad_freeEnergyDeriv_comp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hr : F x ∈ Set.Ioo 0 1) :
    ∇ (fun z ↦ freeEnergyDeriv (exclusionMedium Ω kappa) (F z)) x =
      (F x * (1 - F x))⁻¹ • ∇ F x := by
  have heq : freeEnergyDeriv (exclusionMedium Ω kappa) =ᶠ[𝓝 (F x)] exclChemPot := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with r hmem
    exact freeEnergyDeriv_exclusionMedium Ω kappa hmem
  have hg : HasGradientAt (fun w ↦ freeEnergyDeriv (exclusionMedium Ω kappa) (F w))
      ((F x * (1 - F x))⁻¹ • ∇ F x) x := by
    rw [HasGradientAt, HasGradientAtFilter, map_smul]
    exact ((hasDerivAt_exclChemPot hr).congr_of_eventuallyEq heq).comp_hasFDerivAt
      x hF.hasGradientAt.hasFDerivAt
  exact hg.gradient
private lemma excl_laplacian_freeEnergyDeriv_comp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hmaps : MapsTo F U (Set.Ioo 0 1)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    (Δ (fun z ↦ freeEnergyDeriv (exclusionMedium Ω kappa) (F z))) x =
      (Δ F) x / (F x * (1 - F x)) + (2 * F x - 1) * ‖∇ F x‖ ^ 2 / (F x * (1 - F x)) ^ 2 := by
  let X := EuclideanSpace ℝ (Fin d); let φ_inv : ℝ → ℝ := fun r ↦ (r * (1 - r))⁻¹
  have hgrad_eq : ∇ (fun z ↦ freeEnergyDeriv (exclusionMedium Ω kappa) (F z)) =ᶠ[𝓝 x]
      ((φ_inv ∘ F) • ∇ F) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact excl_grad_freeEnergyDeriv_comp Ω kappa
      ((hF.differentiableOn (by norm_num) z hz).differentiableAt (hU.mem_nhds hz)) (hmaps hz)
  have hr : F x ∈ Set.Ioo 0 1 := hmaps hx
  have hr_ne : F x * (1 - F x) ≠ 0 := (mul_pos hr.1 (sub_pos.mpr hr.2)).ne'
  have hd_inv : HasDerivAt φ_inv ((2 * F x - 1) / (F x * (1 - F x)) ^ 2) (F x) := by
    have hmul : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 * (1 - F x) + F x * (-1)) (F x) :=
      (hasDerivAt_id (F x)).mul (HasDerivAt.const_sub 1 (hasDerivAt_id (F x)))
    refine (hmul.inv hr_ne).congr_deriv ?_; ring
  have hF_diff : DifferentiableAt ℝ F x :=
    (hF.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have hφ_fderiv := hd_inv.comp_hasFDerivAt x hF_diff.hasGradientAt.hasFDerivAt
  have hgradF_cd : ContDiffOn ℝ 1 (∇ F) U :=
    ((InnerProductSpace.toDual ℝ X).symm.toContinuousLinearMap.contDiff).comp_contDiffOn
      (hF.fderiv_of_isOpen hU (by norm_num))
  have hV_diff : DifferentiableAt ℝ (∇ F) x :=
    (hgradF_cd.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  rw [laplacian_eq_divergence_gradient, divergence_def, Filter.EventuallyEq.fderiv_eq hgrad_eq,
    (hφ_fderiv.smul hV_diff.hasFDerivAt).fderiv]
  let b := stdOrthonormalBasis ℝ X; rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.add_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    inner_add_right, real_inner_smul_right, Finset.sum_add_distrib]
  have hterm1 : (∑ i, (φ_inv ∘ F) x * ⟪b i, (fderiv ℝ (∇ F) x) (b i)⟫_ℝ) =
      (Δ F) x / (F x * (1 - F x)) := by
    rw [← Finset.mul_sum, laplacian_eq_divergence_gradient, divergence_def,
      LinearMap.trace_eq_sum_inner (fderiv ℝ (∇ F) x : X →ₗ[ℝ] X) b]
    dsimp [φ_inv]; rw [inv_mul_eq_div]
  have hterm2 : (∑ i, ((2 * F x - 1) / (F x * (1 - F x)) ^ 2 *
        (InnerProductSpace.toDual ℝ X (∇ F x)) (b i)) * ⟪b i, ∇ F x⟫_ℝ) =
      (2 * F x - 1) * ‖∇ F x‖ ^ 2 / (F x * (1 - F x)) ^ 2 := by
    have hsum : (∑ i, ((2 * F x - 1) / (F x * (1 - F x)) ^ 2 *
          (InnerProductSpace.toDual ℝ X (∇ F x)) (b i)) * ⟪b i, ∇ F x⟫_ℝ) =
        ((2 * F x - 1) / (F x * (1 - F x)) ^ 2) * ∑ i, ⟪∇ F x, b i⟫_ℝ * ⟪b i, ∇ F x⟫_ℝ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [InnerProductSpace.toDual_apply_apply]; ring
    rw [hsum, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]; ring
  rw [hterm1, hterm2]
private lemma excl_auxBulk_lhs_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hmaps : MapsTo F U (Set.Ioo 0 1)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    (id (rho x) - id (F x)) *
        (Δ (fun z ↦ freeEnergyDeriv (exclusionMedium Ω kappa) (F z))) x +
      ((rho x * (1 - rho x)) - (F x * (1 - F x))) *
        ‖∇ (fun z ↦ freeEnergyDeriv (exclusionMedium Ω kappa) (F z)) x‖ ^ 2 =
      ((rho x - F x) / (F x * (1 - F x))) *
        ((Δ F) x - (rho x - F x) * ‖∇ F x‖ ^ 2 / (F x * (1 - F x))) := by
  have hr : F x ∈ Set.Ioo 0 1 := hmaps hx
  have hr_pos : 0 < F x * (1 - F x) := mul_pos hr.1 (sub_pos.mpr hr.2)
  have hF_diff : DifferentiableAt ℝ F x :=
    (hF.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  rw [excl_laplacian_freeEnergyDeriv_comp Ω kappa hU hF hmaps hx,
    excl_grad_freeEnergyDeriv_comp Ω kappa hF_diff hr, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, id_eq, id_eq]
  have hf0 : F x ≠ 0 := hr.1.ne'; have hf1 : 1 - F x ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hs : F x * (1 - F x) ≠ 0 := hr_pos.ne'; field_simp [hs, hf0, hf1]; ring
private lemma excl_auxBoundary_diff_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (kappa : EuclideanSpace ℝ (Fin d) → ℝ) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : ContDiffOn ℝ 1 F U)
    (hmaps_F : MapsTo F U (Set.Ioo 0 1)) {y : EuclideanSpace ℝ (Fin d)} (hyU : y ∈ U)
    (hrho : rho y ∈ Set.Ioo 0 1) :
    (id (rho y) - id (F y)) *
        ⟪∇ (fun z ↦ freeEnergyDeriv (exclusionMedium Ω kappa) (F z)) y, outerUnitNormal Ω y⟫_ℝ -
      kappa y * bdMoment (exclusionMedium Ω kappa) (lam y) (rho y)
        (freeEnergyDeriv (exclusionMedium Ω kappa) (rho y) -
          freeEnergyDeriv (exclusionMedium Ω kappa) (F y)) =
      ((rho y - F y) / (F y * (1 - F y))) *
        (⟪∇ F y, outerUnitNormal Ω y⟫_ℝ - kappa y * (exclReservoirDensity (lam y) - F y)) := by
  have hFy : F y ∈ Set.Ioo 0 1 := hmaps_F hyU
  have hFy_ne : F y * (1 - F y) ≠ 0 := (mul_pos hFy.1 (sub_pos.mpr hFy.2)).ne'
  have hF_diff : DifferentiableAt ℝ F y :=
    (hF.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
  have hcoinc := hasBoundaryCoincidenceRelation_iff.mp
    (excl_hasBoundaryCoincidenceRelation Ω kappa) (lam y) trivial (rho y) hrho (F y) hFy
  rw [excl_bdMomentDerivP_zero Ω kappa (lam y) (Ioo_subset_Icc_self hFy), id_eq, id_eq] at hcoinc
  have hbm : bdMoment (exclusionMedium Ω kappa) (lam y) (rho y)
      (freeEnergyDeriv (exclusionMedium Ω kappa) (rho y) -
        freeEnergyDeriv (exclusionMedium Ω kappa) (F y)) =
      (rho y - F y) * (exclReservoirDensity (lam y) - F y) / (F y * (1 - F y)) := by
    rw [eq_div_iff hFy_ne]; linarith
  rw [excl_grad_freeEnergyDeriv_comp Ω kappa hF_diff hFy, real_inner_smul_left, hbm, id_eq, id_eq]
  field_simp [hFy_ne]
/-- Unconditional implication from `SolvesExclAuxODE` to `SolvesAuxQuasiPotentialPDE` on
`(0, 1)`. -/
theorem excl_solvesAuxQuasiPotentialPDE_of_solvesExclAuxODE
    {kappa : EuclideanSpace ℝ (Fin 1) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (MeasureTheory.euclideanInterval 0 1) ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hrho_bd : MapsTo rho (frontier (MeasureTheory.euclideanInterval 0 1)) (Set.Ioo 0 1))
    (hF : ContDiffOn ℝ 2 F U) (hmaps_F : MapsTo F U (Set.Ioo 0 1))
    (hode : SolvesExclAuxODE kappa lam rho F) :
    SolvesAuxQuasiPotentialPDE (exclusionMedium (MeasureTheory.euclideanInterval 0 1) kappa)
      (fun r ↦ r * (1 - r)) id lam rho F := by
  obtain ⟨hbulk, hbc0, hbc1⟩ := solvesExclAuxODE_iff.mp hode
  rw [solvesAuxQuasiPotentialPDE_iff]; refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [exclusionMedium_domain] at hx
    rw [excl_auxBulk_lhs_eq _ kappa hU hF hmaps_F (hΩU (subset_closure hx)), hbulk x hx,
      sub_self, mul_zero]
  · rw [exclusionMedium_domain] at hy; rw [exclusionMedium_domain, exclusionMedium_kappa]
    have hdiff := excl_auxBoundary_diff_eq (MeasureTheory.euclideanInterval 0 1) kappa hU lam rho
      F (hF.of_le (by norm_num)) hmaps_F (hΩU (frontier_subset_closure hy)) (hrho_bd hy)
    rcases (by simpa [MeasureTheory.frontier_euclideanInterval zero_lt_one] using hy :
        y = EuclideanSpace.single 0 0 ∨ y = EuclideanSpace.single 0 1) with rfl | rfl
    · rw [hbc0, sub_self, mul_zero] at hdiff; linarith
    · rw [hbc1, sub_self, mul_zero] at hdiff; linarith
/-- Equivalence between `SolvesAuxQuasiPotentialPDE` and `SolvesExclAuxODE` on `(0, 1)` for `C²`
functions `F` valued in `(0, 1)` when `rho x ≠ F x` on `closure (0, 1)`. -/
theorem solvesAuxQuasiPotentialPDE_iff_solvesExclAuxODE
    {kappa : EuclideanSpace ℝ (Fin 1) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (MeasureTheory.euclideanInterval 0 1) ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hrho_bd : MapsTo rho (frontier (MeasureTheory.euclideanInterval 0 1)) (Set.Ioo 0 1))
    (hF : ContDiffOn ℝ 2 F U) (hmaps_F : MapsTo F U (Set.Ioo 0 1))
    (hne_dom : ∀ x ∈ MeasureTheory.euclideanInterval 0 1, rho x ≠ F x)
    (hne_bd : ∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1), rho y ≠ F y) :
    SolvesAuxQuasiPotentialPDE (exclusionMedium (MeasureTheory.euclideanInterval 0 1) kappa)
        (fun r ↦ r * (1 - r)) id lam rho F ↔ SolvesExclAuxODE kappa lam rho F := by
  refine ⟨fun hpde ↦ ?_,
    excl_solvesAuxQuasiPotentialPDE_of_solvesExclAuxODE hU hΩU hrho_bd hF hmaps_F⟩
  obtain ⟨hbulk, hbc⟩ := solvesAuxQuasiPotentialPDE_iff.mp hpde; rw [solvesExclAuxODE_iff]
  have hbc_pt (a : ℝ) (ha : EuclideanSpace.single 0 a ∈
      frontier (MeasureTheory.euclideanInterval 0 1)) :
      ⟪∇ F (EuclideanSpace.single 0 a),
          outerUnitNormal (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single 0 a)⟫_ℝ =
        kappa (EuclideanSpace.single 0 a) *
          (exclReservoirDensity (lam (EuclideanSpace.single 0 a)) -
            F (EuclideanSpace.single 0 a)) := by
    let y := EuclideanSpace.single (0 : Fin 1) a
    have hyU : y ∈ U := hΩU (frontier_subset_closure ha)
    have hFy : F y ∈ Set.Ioo 0 1 := hmaps_F hyU
    have hcoef_ne : (rho y - F y) / (F y * (1 - F y)) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (hne_bd y ha)) (mul_pos hFy.1 (sub_pos.mpr hFy.2)).ne'
    have hdiff := excl_auxBoundary_diff_eq (MeasureTheory.euclideanInterval 0 1) kappa hU lam rho
      F (hF.of_le (by norm_num)) hmaps_F hyU (hrho_bd ha)
    have hb := hbc y ha; rw [exclusionMedium_domain, exclusionMedium_kappa] at hb
    have h0 : ((rho y - F y) / (F y * (1 - F y))) *
        (⟪∇ F y, outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ -
          kappa y * (exclReservoirDensity (lam y) - F y)) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left hcoef_ne]
  have h0_mem : EuclideanSpace.single 0 0 ∈ frontier (MeasureTheory.euclideanInterval 0 1) := by
    rw [MeasureTheory.frontier_euclideanInterval zero_lt_one]; simp
  have h1_mem : EuclideanSpace.single 0 1 ∈ frontier (MeasureTheory.euclideanInterval 0 1) := by
    rw [MeasureTheory.frontier_euclideanInterval zero_lt_one]; simp
  refine ⟨fun x hx ↦ ?_, hbc_pt 0 h0_mem, hbc_pt 1 h1_mem⟩
  have hxU : x ∈ U := hΩU (subset_closure hx); have hFx : F x ∈ Set.Ioo 0 1 := hmaps_F hxU
  have hcoef_ne : (rho x - F x) / (F x * (1 - F x)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (hne_dom x hx)) (mul_pos hFx.1 (sub_pos.mpr hFx.2)).ne'
  have hb := hbulk x hx; rw [excl_auxBulk_lhs_eq _ kappa hU hF hmaps_F hxU] at hb
  linarith [(mul_eq_zero.mp hb).resolve_left hcoef_ne]
/-- Equivalence between `SolvesAuxQuasiPotentialPDEDiv` and `SolvesExclAuxODE` when `rho x ≠ F x`
on `(0, 1)` and its endpoints. -/
theorem solvesAuxQuasiPotentialPDEDiv_iff_solvesExclAuxODE
    {kappa : EuclideanSpace ℝ (Fin 1) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (MeasureTheory.euclideanInterval 0 1) ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hrho_bd : MapsTo rho (frontier (MeasureTheory.euclideanInterval 0 1)) (Set.Ioo 0 1))
    (hF : ContDiffOn ℝ 2 F U) (hmaps_F : MapsTo F U (Set.Ioo 0 1))
    (hne_dom : ∀ x ∈ MeasureTheory.euclideanInterval 0 1, rho x ≠ F x)
    (hne_bd : ∀ y ∈ frontier (MeasureTheory.euclideanInterval 0 1), rho y ≠ F y) :
    SolvesAuxQuasiPotentialPDEDiv (exclusionMedium (MeasureTheory.euclideanInterval 0 1) kappa)
        (fun r ↦ r * (1 - r)) id lam rho F ↔ SolvesExclAuxODE kappa lam rho F := by
  rw [solvesAuxQuasiPotentialPDEDiv_iff_solvesAuxQuasiPotentialPDE hne_dom,
    solvesAuxQuasiPotentialPDE_iff_solvesExclAuxODE hU hΩU hrho_bd hF hmaps_F hne_dom hne_bd]
private lemma hamiltonian_congr_of_eqOn_open {d : ℕ} (M : DiffusiveMedium d)
    (hΩ_open : IsOpen M.domain) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho Γ₁ Γ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (heq : EqOn Γ₁ Γ₂ U) : hamiltonian M E lam rho Γ₁ = hamiltonian M E lam rho Γ₂ := by
  have hbulk : bulkHamiltonian M E rho Γ₁ = bulkHamiltonian M E rho Γ₂ := by
    rw [bulkHamiltonian_def, bulkHamiltonian_def]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    have hev : Γ₁ =ᶠ[𝓝 x] Γ₂ := by
      filter_upwards [hU.mem_nhds (hΩU (subset_closure hx))] with z hz using heq hz
    have hgrad : ∇ Γ₁ x = ∇ Γ₂ x := by simp only [gradient, Filter.EventuallyEq.fderiv_eq hev]
    rw [hgrad]
  have hbd : bdHamiltonian M lam rho Γ₁ = bdHamiltonian M lam rho Γ₂ := by
    rw [bdHamiltonian_def, bdHamiltonian_def]
    have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    exact integral_congr_ae (hfr_ae.mono fun y hy ↦ by
      dsimp only; rw [heq (hΩU (frontier_subset_closure hy))])
  rw [hamiltonian_def, hamiltonian_def, hbulk, hbd]
/-- Main 1D exclusion quasi-potential theorem: in dimension `1` with no external field (`E = 0`),
whenever `F` solves `SolvesExclAuxODE kappa lam rho F`, `VDeriv rho x = exclChemPot (rho x) -
exclChemPot (F x)` solves `SolvesHamiltonJacobi`. -/
theorem excl_solvesHamiltonJacobi_of_solvesExclAuxODE
    {kappa : EuclideanSpace ℝ (Fin 1) → ℝ} (hκ_cont : Continuous kappa)
    (hκ_pos : ∀ x, 0 < kappa x) {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (MeasureTheory.euclideanInterval 0 1) ⊆ U)
    {lam rho F : EuclideanSpace ℝ (Fin 1) → ℝ}
    {VDeriv : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps_rho : MapsTo rho U (Set.Ioo 0 1))
    (hF : ContDiffOn ℝ 2 F U) (hmaps_F : MapsTo F U (Set.Ioo 0 1))
    (hode : SolvesExclAuxODE kappa lam rho F)
    (hV : VDeriv rho = fun x ↦ exclChemPot (rho x) - exclChemPot (F x)) :
    SolvesHamiltonJacobi
      (exclusionMedium (MeasureTheory.euclideanInterval 0 1) kappa) 0 lam VDeriv rho := by
  let Ω := MeasureTheory.euclideanInterval 0 1; let M := exclusionMedium Ω kappa
  have hM := isDiffusiveMedium_exclusionMedium
    (MeasureTheory.isBoundedLipschitzDomain_euclideanInterval zero_lt_one)
    ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), by
      rw [MeasureTheory.mem_euclideanInterval]; simp; norm_num⟩ hκ_cont hκ_pos
  have hpde := excl_solvesAuxQuasiPotentialPDE_of_solvesExclAuxODE hU hΩU
    (fun y hy ↦ hmaps_rho (hΩU (frontier_subset_closure hy))) hF hmaps_F hode
  have hfF : ContDiffOn ℝ 2 (fun z ↦ freeEnergyDeriv M (F z)) U :=
    (contDiffOn_exclChemPot.comp hF hmaps_F).congr fun z hz ↦
      freeEnergyDeriv_exclusionMedium Ω kappa (hmaps_F hz)
  have h0 := hamiltonian_eq_zero_of_solvesAuxQuasiPotentialPDE M hM
    (hasScalarDiffusivity_exclusionMedium Ω kappa) hU hΩU hrho hmaps_rho
    (hF.of_le (by norm_num)) hmaps_F hfF hpde
  rw [solvesHamiltonJacobi_iff, hV,
    hamiltonian_congr_of_eqOn_open M (MeasureTheory.isOpen_euclideanInterval 0 1) 0 lam rho
      (fun x ↦ exclChemPot (rho x) - exclChemPot (F x))
      (fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (F x)) hU hΩU fun z hz ↦ by
        dsimp only
        rw [freeEnergyDeriv_exclusionMedium Ω kappa (hmaps_rho hz),
          freeEnergyDeriv_exclusionMedium Ω kappa (hmaps_F hz)]]
  exact h0
/-- Affine slope of the exact 1D stationary profile on `(0, 1)` at `E = 0`. -/
def exclStationarySlope (kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ) : ℝ :=
  let κ₀ := kappa (EuclideanSpace.single 0 0); let κ₁ := kappa (EuclideanSpace.single 0 1)
  let r₀ := exclReservoirDensity (lam (EuclideanSpace.single 0 0))
  let r₁ := exclReservoirDensity (lam (EuclideanSpace.single 0 1))
  (κ₀ * κ₁ * (r₁ - r₀)) / (κ₀ * κ₁ + κ₀ + κ₁)
/-- Definitional expansion of `exclStationarySlope`. -/
theorem exclStationarySlope_def (kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ) :
    exclStationarySlope kappa lam =
      (kappa (EuclideanSpace.single 0 0) * kappa (EuclideanSpace.single 0 1) *
        (exclReservoirDensity (lam (EuclideanSpace.single 0 1)) -
          exclReservoirDensity (lam (EuclideanSpace.single 0 0)))) /
      (kappa (EuclideanSpace.single 0 0) * kappa (EuclideanSpace.single 0 1) +
        kappa (EuclideanSpace.single 0 0) + kappa (EuclideanSpace.single 0 1)) := by rfl
/-- Left-endpoint intercept of the exact 1D stationary profile on `(0, 1)` at `E = 0`. -/
def exclStationaryIntercept (kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ) : ℝ :=
  let κ₀ := kappa (EuclideanSpace.single 0 0); let κ₁ := kappa (EuclideanSpace.single 0 1)
  let r₀ := exclReservoirDensity (lam (EuclideanSpace.single 0 0))
  let r₁ := exclReservoirDensity (lam (EuclideanSpace.single 0 1))
  ((κ₀ * κ₁ + κ₀) * r₀ + κ₁ * r₁) / (κ₀ * κ₁ + κ₀ + κ₁)
/-- Definitional expansion of `exclStationaryIntercept`. -/
theorem exclStationaryIntercept_def (kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ) :
    exclStationaryIntercept kappa lam =
      ((kappa (EuclideanSpace.single 0 0) * kappa (EuclideanSpace.single 0 1) +
          kappa (EuclideanSpace.single 0 0)) *
          exclReservoirDensity (lam (EuclideanSpace.single 0 0)) +
        kappa (EuclideanSpace.single 0 1) *
          exclReservoirDensity (lam (EuclideanSpace.single 0 1))) /
      (kappa (EuclideanSpace.single 0 0) * kappa (EuclideanSpace.single 0 1) +
        kappa (EuclideanSpace.single 0 0) + kappa (EuclideanSpace.single 0 1)) := by rfl
/-- Exact affine stationary density profile `rhoBar(x) = a * x 0 + b` on `(0, 1)` for the 1D
exclusion process with zero external field and arbitrary boundary couplings and potentials. -/
def exclStationaryProfile (kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  exclStationarySlope kappa lam * x 0 + exclStationaryIntercept kappa lam
/-- Pointwise evaluation of `exclStationaryProfile`. -/
@[simp, grind =] theorem exclStationaryProfile_apply (kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : exclStationaryProfile kappa lam x =
      exclStationarySlope kappa lam * x 0 + exclStationaryIntercept kappa lam := by rfl
private lemma gradient_exclStationaryProfile (kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : ∇ (exclStationaryProfile kappa lam) x =
      EuclideanSpace.single 0 (exclStationarySlope kappa lam) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single 0 (exclStationarySlope kappa lam))
  have hfun (z : EuclideanSpace ℝ (Fin 1)) :
      L z + exclStationaryIntercept kappa lam = exclStationaryProfile kappa lam z := by
    dsimp only [L]; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
      exclStationaryProfile_apply, conj_trivial, mul_comm]
  have hg : HasGradientAt (exclStationaryProfile kappa lam)
      (EuclideanSpace.single 0 (exclStationarySlope kappa lam)) x := by
    rw [HasGradientAt, HasGradientAtFilter]
    exact ((L.hasFDerivAt (x := x)).add_const _).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (hfun z).symm)
  exact hg.gradient
private lemma current_zero_exclStationaryProfile (kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    current (exclusionMedium (MeasureTheory.euclideanInterval 0 1) kappa) 0
        (exclStationaryProfile kappa lam) x =
      -EuclideanSpace.single 0 (exclStationarySlope kappa lam) := by
  have hone (v : EuclideanSpace ℝ (Fin 1)) :
      Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [current_apply, Pi.zero_apply, map_zero, add_zero, exclusionMedium_diffusivity, hone,
    gradient_exclStationaryProfile]
/-- Whenever `κ(0), κ(1) > 0`, `exclStationaryProfile kappa lam` maps every `x` with
`x 0 ∈ [0, 1]` strictly into `(0, 1)`. -/
theorem exclStationaryProfile_mem_Ioo {kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hκ0 : 0 < kappa (EuclideanSpace.single 0 0)) (hκ1 : 0 < kappa (EuclideanSpace.single 0 1))
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Set.Icc (0 : ℝ) 1) :
    exclStationaryProfile kappa lam x ∈ Set.Ioo 0 1 := by
  let κ₀ := kappa (EuclideanSpace.single 0 0); let κ₁ := kappa (EuclideanSpace.single 0 1)
  let r₀ := exclReservoirDensity (lam (EuclideanSpace.single 0 0))
  let r₁ := exclReservoirDensity (lam (EuclideanSpace.single 0 1))
  have hr₀ := exclReservoirDensity_mem_Ioo (lam (EuclideanSpace.single 0 0))
  have hr₁ := exclReservoirDensity_mem_Ioo (lam (EuclideanSpace.single 0 1))
  have hD : 0 < κ₀ * κ₁ + κ₀ + κ₁ := by positivity
  let u := exclStationaryIntercept kappa lam
  let v := exclStationarySlope kappa lam + exclStationaryIntercept kappa lam
  have hu0 : 0 < u := by
    rw [show u = exclStationaryIntercept kappa lam from rfl, exclStationaryIntercept_def]
    exact div_pos (by nlinarith [hr₀.1, hr₁.1, mul_pos hκ0 hκ1]) hD
  have hu1 : u < 1 := by
    rw [show u = exclStationaryIntercept kappa lam from rfl, exclStationaryIntercept_def,
      div_lt_one hD]; nlinarith [hr₀.2, hr₁.2, mul_pos hκ0 hκ1]
  have hv_eq : v = (κ₀ * r₀ + (κ₀ * κ₁ + κ₁) * r₁) / (κ₀ * κ₁ + κ₀ + κ₁) := by
    dsimp only [v, κ₀, κ₁, r₀, r₁]; rw [exclStationarySlope_def, exclStationaryIntercept_def]
    field_simp [hD.ne']; ring
  have hv0 : 0 < v := by
    rw [hv_eq]; exact div_pos (by nlinarith [hr₀.1, hr₁.1, mul_pos hκ0 hκ1]) hD
  have hv1 : v < 1 := by
    rw [hv_eq, div_lt_one hD]; nlinarith [hr₀.2, hr₁.2, mul_pos hκ0 hκ1]
  rw [show exclStationaryProfile kappa lam x = (1 - x 0) * u + x 0 * v by
    dsimp only [u, v]; rw [exclStationaryProfile_apply]; ring]
  have hlo1 := mul_le_mul_of_nonneg_left (min_le_left u v) (sub_nonneg.mpr hx.2)
  have hlo2 := mul_le_mul_of_nonneg_left (min_le_right u v) hx.1
  have hhi1 := mul_le_mul_of_nonneg_left (le_max_left u v) (sub_nonneg.mpr hx.2)
  have hhi2 := mul_le_mul_of_nonneg_left (le_max_right u v) hx.1
  exact ⟨by linarith [lt_min hu0 hv0], by linarith [max_lt hu1 hv1]⟩
private lemma exclStationaryProfile_robin_boundary {kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hκ0 : 0 < kappa (EuclideanSpace.single 0 0)) (hκ1 : 0 < kappa (EuclideanSpace.single 0 1))
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ frontier (MeasureTheory.euclideanInterval 0 1)) :
    ⟪∇ (exclStationaryProfile kappa lam) y,
        outerUnitNormal (MeasureTheory.euclideanInterval 0 1) y⟫_ℝ =
      kappa y * (exclReservoirDensity (lam y) - exclStationaryProfile kappa lam y) := by
  have hD : kappa (EuclideanSpace.single 0 0) * kappa (EuclideanSpace.single 0 1) +
      kappa (EuclideanSpace.single 0 0) + kappa (EuclideanSpace.single 0 1) ≠ 0 :=
    (add_pos (add_pos (mul_pos hκ0 hκ1) hκ0) hκ1).ne'
  rw [gradient_exclStationaryProfile, outerUnitNormal_def]
  rcases (by simpa [MeasureTheory.frontier_euclideanInterval zero_lt_one] using hy :
      y = EuclideanSpace.single 0 0 ∨ y = EuclideanSpace.single 0 1) with rfl | rfl
  · rw [MeasureTheory.outerNormal_euclideanInterval_left zero_lt_one, inner_neg_right,
      EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp only [↓reduceIte, mul_one, conj_trivial, exclStationaryProfile_apply, PiLp.single_apply,
      mul_zero, zero_add, exclStationarySlope_def, exclStationaryIntercept_def]
    field_simp [hD]; ring
  · rw [MeasureTheory.outerNormal_euclideanInterval_right zero_lt_one,
      EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp only [↓reduceIte, mul_one, conj_trivial, exclStationaryProfile_apply, PiLp.single_apply,
      exclStationarySlope_def, exclStationaryIntercept_def]
    field_simp [hD]; ring
/-- The affine profile `exclStationaryProfile kappa lam` satisfies `IsStationaryProfile` on
`(0, 1)` at `E = 0`. -/
theorem excl_isStationaryProfile_exclStationaryProfile
    {kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hκ0 : 0 < kappa (EuclideanSpace.single 0 0)) (hκ1 : 0 < kappa (EuclideanSpace.single 0 1)) :
    IsStationaryProfile (exclusionMedium (MeasureTheory.euclideanInterval 0 1) kappa)
      0 lam (exclStationaryProfile kappa lam) := by
  let Ω := MeasureTheory.euclideanInterval 0 1; let M := exclusionMedium Ω kappa
  have hcur_eq : current M 0 (exclStationaryProfile kappa lam) =
      fun _ ↦ -EuclideanSpace.single 0 (exclStationarySlope kappa lam) :=
    funext (current_zero_exclStationaryProfile kappa lam)
  rw [isStationaryProfile_iff]; refine ⟨fun x _ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [divergence_def, hcur_eq, fderiv_const_apply, ContinuousLinearMap.toLinearMap_zero,
      map_zero]
  · rw [exclusionMedium_domain] at hy; rw [exclusionMedium_domain, bdHamiltonianDerivF_def,
      exclusionMedium_kappa, Pi.zero_apply]
    have hmem : exclStationaryProfile kappa lam y ∈ Set.Icc 0 1 := by
      rcases (by simpa [MeasureTheory.frontier_euclideanInterval zero_lt_one] using hy :
          y = EuclideanSpace.single 0 0 ∨ y = EuclideanSpace.single 0 1) with rfl | rfl <;>
        exact Ioo_subset_Icc_self (exclStationaryProfile_mem_Ioo hκ0 hκ1 (by simp))
    rw [excl_bdMomentDerivP_zero Ω kappa _ hmem, current_zero_exclStationaryProfile,
      inner_neg_left, ← gradient_exclStationaryProfile kappa lam y,
      exclStationaryProfile_robin_boundary hκ0 hκ1 hy]
/-- Whenever `λ(0) ≠ λ(1)` and `κ(0), κ(1) > 0`, `exclStationaryProfile kappa lam` carries a
strictly nonzero steady current and therefore fails `IsEquilibriumState`. -/
theorem excl_not_isEquilibriumState_exclStationaryProfile
    {kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hκ0 : 0 < kappa (EuclideanSpace.single 0 0)) (hκ1 : 0 < kappa (EuclideanSpace.single 0 1))
    (hlam : lam (EuclideanSpace.single 0 0) ≠ lam (EuclideanSpace.single 0 1)) :
    ¬ IsEquilibriumState (exclusionMedium (MeasureTheory.euclideanInterval 0 1) kappa)
        0 lam (exclStationaryProfile kappa lam) := by
  intro heq
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hx₀ : x₀ ∈ (exclusionMedium (MeasureTheory.euclideanInterval 0 1) kappa).domain := by
    simp [x₀, MeasureTheory.mem_euclideanInterval]; norm_num
  have hcur := heq.current_eq_zero_domain hx₀
  rw [current_zero_exclStationaryProfile, neg_eq_zero] at hcur
  have ha0 : exclStationarySlope kappa lam = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcur
  rw [exclStationarySlope_def] at ha0
  have hD : 0 < kappa (EuclideanSpace.single 0 0) * kappa (EuclideanSpace.single 0 1) +
      kappa (EuclideanSpace.single 0 0) + kappa (EuclideanSpace.single 0 1) := by positivity
  have hnum := (div_eq_zero_iff.mp ha0).resolve_right hD.ne'
  have hsub := (mul_eq_zero.mp hnum).resolve_left (mul_pos hκ0 hκ1).ne'
  exact hlam (strictMono_exclReservoirDensity.injective (sub_eq_zero.mp hsub).symm)
/-- At `rho = exclStationaryProfile kappa lam`, `F = exclStationaryProfile kappa lam` solves
`SolvesExclAuxODE`. -/
theorem excl_solvesExclAuxODE_exclStationaryProfile
    {kappa lam : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hκ0 : 0 < kappa (EuclideanSpace.single 0 0)) (hκ1 : 0 < kappa (EuclideanSpace.single 0 1)) :
    SolvesExclAuxODE kappa lam
      (exclStationaryProfile kappa lam) (exclStationaryProfile kappa lam) := by
  have hgrad_eq : ∇ (exclStationaryProfile kappa lam) =
      fun _ ↦ EuclideanSpace.single 0 (exclStationarySlope kappa lam) :=
    funext (gradient_exclStationaryProfile kappa lam)
  rw [solvesExclAuxODE_iff]
  refine ⟨fun x _ ↦ ?_,
    exclStationaryProfile_robin_boundary hκ0 hκ1 (by
      rw [MeasureTheory.frontier_euclideanInterval zero_lt_one]; simp),
    exclStationaryProfile_robin_boundary hκ0 hκ1 (by
      rw [MeasureTheory.frontier_euclideanInterval zero_lt_one]; simp)⟩
  rw [laplacian_eq_divergence_gradient, divergence_def, hgrad_eq, fderiv_const_apply,
    ContinuousLinearMap.toLinearMap_zero, map_zero, sub_self, zero_mul, zero_div]
end QuasiPotential1D
end Papers.arxiv_2112_01091
end
