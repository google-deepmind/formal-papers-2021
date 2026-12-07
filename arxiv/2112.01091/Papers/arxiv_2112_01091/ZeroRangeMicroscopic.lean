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

public import Papers.arxiv_2112_01091.MicroscopicBoundary

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Zero-Range Microscopic Dynamics and Stationary Product Measures

Formalization of the microscopic generator and De Masi–Ferrari product stationary measures from
Section 8 (`\label{sec2}`, *Zero range dynamics*, lines 2139–2285) of Angèle Bouley and Claudio
Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak contact with boundary
reservoirs* (`arXiv:2112.01091v2`), proved under standard Lean axioms:

1. **Microscopic operators and generators** (`zrMove`, `zrAdd`, `zrRemove`, `zrBulkGen`,
   `zrBdGen`, `zrGen`, `\eqref{9-01}`, `\eqref{9-02}`).
2. **Stationary product measures** (`zrProdG`, `zrPartition`, `zrCriticalPotential`,
   `zrSingleWeight`, `zrSingleMeasure`, `zrRefMeasure`, `SolvesZREllipticEq`, `zrProdWeight`,
   `zrGen_invariant_of_solvesZREllipticEq`, `zrGibbsHamiltonian`, `zrProdWeight_const_eq_gibbs`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2112_01091

/-! ### 1. Microscopic Configuration Operators and Zero-Range Generators -/

section MicroscopicOperators

section SiteOps
variable {α : Type*} [DecidableEq α]

/-- Particle jump configuration operator `σ^{x, y} η` moving one particle from `x` to `y`. -/
def zrMove (x y : α) (eta : α → ℕ) : α → ℕ :=
  Function.update (Function.update eta x (eta x - 1)) y (eta y + 1)

/-- Definitional expansion of `zrMove`. -/
theorem zrMove_def (x y : α) (eta : α → ℕ) :
    zrMove x y eta = Function.update (Function.update eta x (eta x - 1)) y (eta y + 1) := by rfl

/-- Pointwise evaluation of `zrMove`. -/
@[simp, grind =]
theorem zrMove_apply (x y : α) (eta : α → ℕ) (z : α) :
    zrMove x y eta z = if z = y then eta y + 1 else if z = x then eta x - 1 else eta z := by
  rw [zrMove_def, Function.update_apply, Function.update_apply]

/-- Three-branch evaluation of `zrMove` for distinct sites `x ≠ y`. -/
theorem zrMove_apply_of_ne {x y : α} (hxy : x ≠ y) (eta : α → ℕ) (z : α) :
    zrMove x y eta z = if z = x then eta x - 1 else if z = y then eta y + 1 else eta z := by
  rw [zrMove_apply]; split_ifs <;> simp_all [Ne.symm]

/-- Boundary particle creation operator `σ^{x, +} η` adding one particle at site `x`. -/
def zrAdd (x : α) (eta : α → ℕ) : α → ℕ := Function.update eta x (eta x + 1)

/-- Definitional expansion of `zrAdd`. -/
theorem zrAdd_def (x : α) (eta : α → ℕ) :
    zrAdd x eta = Function.update eta x (eta x + 1) := by rfl

/-- Pointwise evaluation of `zrAdd`. -/
@[simp, grind =]
theorem zrAdd_apply (x : α) (eta : α → ℕ) (z : α) :
    zrAdd x eta z = if z = x then eta x + 1 else eta z := by rw [zrAdd_def, Function.update_apply]

/-- Boundary particle annihilation operator `σ^{x, -} η` removing one particle at site `x`. -/
def zrRemove (x : α) (eta : α → ℕ) : α → ℕ := Function.update eta x (eta x - 1)

/-- Definitional expansion of `zrRemove`. -/
theorem zrRemove_def (x : α) (eta : α → ℕ) :
    zrRemove x eta = Function.update eta x (eta x - 1) := by rfl

/-- Pointwise evaluation of `zrRemove`. -/
@[simp, grind =]
theorem zrRemove_apply (x : α) (eta : α → ℕ) (z : α) :
    zrRemove x eta z = if z = x then eta x - 1 else eta z := by
  rw [zrRemove_def, Function.update_apply]

/-- Removing after adding at the same site `x` recovers `eta`. -/
@[simp, grind =]
theorem zrRemove_zrAdd (x : α) (eta : α → ℕ) : zrRemove x (zrAdd x eta) = eta := by
  ext z; by_cases hz : z = x <;> simp [hz]

/-- Adding after removing at site `x` recovers `eta` whenever `1 ≤ eta x`. -/
theorem zrAdd_zrRemove {x : α} {eta : α → ℕ} (hx : 1 ≤ eta x) :
    zrAdd x (zrRemove x eta) = eta := by
  ext z; simp only [zrAdd_apply, zrRemove_apply]; split_ifs with hz
  · subst hz; omega
  · rfl

/-- Reversing a particle jump from `x` to `y` (`x ≠ y`) recovers `eta` whenever `1 ≤ eta x`. -/
theorem zrMove_zrMove {x y : α} (hxy : x ≠ y) {eta : α → ℕ} (hx : 1 ≤ eta x) :
    zrMove y x (zrMove x y eta) = eta := by
  ext z; by_cases hzx : z = x
  · subst hzx; simp [hxy]; omega
  · by_cases hzy : z = y <;> simp [hzx, hzy, hxy.symm]

end SiteOps

section Generators
variable {d : ℕ} (N : ℕ) (Ω_N B_N : Finset (EuclideanSpace ℝ (Fin d))) (g : ℕ → ℝ)
  (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Bulk Markov generator `L^{bulk}_{t, N}` of the zero-range process on `Ω_N ⊆ ℝ^d`. -/
def zrBulkGen (f : (Ω_N → ℕ) → ℝ) (eta : Ω_N → ℕ) : ℝ :=
  (N : ℝ) ^ 2 * ∑ x : Ω_N,
    ∑ y ∈ @Finset.filter Ω_N (fun y : Ω_N ↦ ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ))
        (Classical.decPred _) Finset.univ,
      g (eta x) * Real.exp ((1 / 2 : ℝ) * ⟪E x, (y : EuclideanSpace ℝ (Fin d)) - x⟫_ℝ) *
        (f (zrMove x y eta) - f eta)

/-- Definitional expansion of `zrBulkGen`. -/
theorem zrBulkGen_def (f : (Ω_N → ℕ) → ℝ) (eta : Ω_N → ℕ) :
    zrBulkGen N Ω_N g E f eta = (N : ℝ) ^ 2 * ∑ x : Ω_N,
      ∑ y ∈ @Finset.filter Ω_N (fun y : Ω_N ↦ ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ))
          (Classical.decPred _) Finset.univ,
        g (eta x) * Real.exp ((1 / 2 : ℝ) * ⟪E x, (y : EuclideanSpace ℝ (Fin d)) - x⟫_ℝ) *
          (f (zrMove x y eta) - f eta) := by rfl

/-- Boundary Markov generator `L^{bd}_{t, N}` of the zero-range process on `Ω_N` coupled to
exterior lattice neighbor sites `B_N`. -/
def zrBdGen (f : (Ω_N → ℕ) → ℝ) (eta : Ω_N → ℕ) : ℝ :=
  (N : ℝ) * ∑ x : Ω_N,
    ∑ y ∈ @Finset.filter (EuclideanSpace ℝ (Fin d))
        (fun y ↦ ‖y - (x : EuclideanSpace ℝ (Fin d))‖ = 1 / (N : ℝ)) (Classical.decPred _) B_N,
      (g (eta x) * Real.exp ((1 / 2 : ℝ) * ⟪E x, y - (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
          (f (zrRemove x eta) - f eta) +
        Real.exp (lam y) * Real.exp ((1 / 2 : ℝ) * ⟪E y, (x : EuclideanSpace ℝ (Fin d)) - y⟫_ℝ) *
          (f (zrAdd x eta) - f eta))

/-- Definitional expansion of `zrBdGen`. -/
theorem zrBdGen_def (f : (Ω_N → ℕ) → ℝ) (eta : Ω_N → ℕ) :
    zrBdGen N Ω_N B_N g E lam f eta = (N : ℝ) * ∑ x : Ω_N,
      ∑ y ∈ @Finset.filter (EuclideanSpace ℝ (Fin d))
          (fun y ↦ ‖y - (x : EuclideanSpace ℝ (Fin d))‖ = 1 / (N : ℝ)) (Classical.decPred _) B_N,
        (g (eta x) * Real.exp ((1 / 2 : ℝ) * ⟪E x, y - (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
            (f (zrRemove x eta) - f eta) +
          Real.exp (lam y) * Real.exp ((1 / 2 : ℝ) * ⟪E y, (x : EuclideanSpace ℝ (Fin d)) - y⟫_ℝ) *
            (f (zrAdd x eta) - f eta)) := by rfl

/-- Total microscopic Markov generator `L_{t, N} = L^{bulk}_{t, N} + L^{bd}_{t, N}`. -/
def zrGen (f : (Ω_N → ℕ) → ℝ) (eta : Ω_N → ℕ) : ℝ :=
  zrBulkGen N Ω_N g E f eta + zrBdGen N Ω_N B_N g E lam f eta

/-- Definitional expansion of `zrGen`. -/
theorem zrGen_def (f : (Ω_N → ℕ) → ℝ) :
    zrGen N Ω_N B_N g E lam f =
      fun eta ↦ zrBulkGen N Ω_N g E f eta + zrBdGen N Ω_N B_N g E lam f eta := by rfl

/-- Pointwise evaluation of `zrGen`. -/
@[simp, grind =]
theorem zrGen_apply (f : (Ω_N → ℕ) → ℝ) (eta : Ω_N → ℕ) :
    zrGen N Ω_N B_N g E lam f eta =
      zrBulkGen N Ω_N g E f eta + zrBdGen N Ω_N B_N g E lam f eta := by rfl

/-- The zero-range generator annihilates constant observables. -/
theorem zrGen_const (c : ℝ) (eta : Ω_N → ℕ) :
    zrGen N Ω_N B_N g E lam (fun _ ↦ c) eta = 0 := by
  simp [zrGen_apply, zrBulkGen_def, zrBdGen_def]

end Generators

end MicroscopicOperators

/-! ### 2. Partition Function, Single-Site Measure, and De Masi–Ferrari Product Invariance -/

section StationaryProductMeasure

section SingleSite
variable (g : ℕ → ℝ)

/-- Factorial-like jump-rate product `g(1) ⋯ g(k)` on `Finset.Icc 1 k`. -/
def zrProdG (k : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 k, g j

/-- Definitional expansion of `zrProdG`. -/
theorem zrProdG_def (k : ℕ) : zrProdG g k = ∏ j ∈ Finset.Icc 1 k, g j := by rfl

/-- Empty-product value `zrProdG g 0 = 1`. -/
@[simp, grind =]
theorem zrProdG_zero : zrProdG g 0 = 1 := by simp [zrProdG_def]

/-- Step recursion `zrProdG g (k + 1) = zrProdG g k * g (k + 1)`. -/
@[simp, grind =]
theorem zrProdG_succ (k : ℕ) : zrProdG g (k + 1) = zrProdG g k * g (k + 1) := by
  rw [zrProdG_def, zrProdG_def, Finset.prod_Icc_succ_top (by omega)]

/-- Single-site Gibbs Hamiltonian `H(k) = ∑_{j=1}^k log g(j)`. -/
def zrSiteHamiltonian (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, Real.log (g j)

/-- Definitional expansion of `zrSiteHamiltonian`. -/
theorem zrSiteHamiltonian_def (k : ℕ) :
    zrSiteHamiltonian g k = ∑ j ∈ Finset.Icc 1 k, Real.log (g j) := by rfl

/-- Vanishing of `zrSiteHamiltonian` at `k = 0`. -/
@[simp, grind =]
theorem zrSiteHamiltonian_zero : zrSiteHamiltonian g 0 = 0 := by simp [zrSiteHamiltonian_def]

/-- Grand-canonical single-site partition function `Z(λ) = ∑_{k ≥ 0} e^{λ k} / (g(1) ⋯ g(k))`. -/
def zrPartition (l : ℝ) : ℝ := ∑' k : ℕ, Real.exp (l * (k : ℝ)) / zrProdG g k

/-- Definitional expansion of `zrPartition`. -/
theorem zrPartition_def (l : ℝ) :
    zrPartition g l = ∑' k : ℕ, Real.exp (l * (k : ℝ)) / zrProdG g k := by rfl

/-- Critical chemical potential `λ_c ∈ [-∞, +∞]` governing convergence of `zrPartition g`. -/
def zrCriticalPotential : EReal :=
  sSup ((fun l : ℝ ↦ (l : EReal)) ''
    {l : ℝ | Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k})

/-- Definitional expansion of `zrCriticalPotential`. -/
theorem zrCriticalPotential_def :
    zrCriticalPotential g = sSup ((fun l : ℝ ↦ (l : EReal)) ''
      {l : ℝ | Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k}) := by rfl

/-- Single-site zero-range probability weight `m_λ(k) = Z(λ)⁻¹ e^{λ k} / (g(1) ⋯ g(k))`. -/
def zrSingleWeight (l : ℝ) (k : ℕ) : ℝ :=
  (zrPartition g l)⁻¹ * (Real.exp (l * (k : ℝ)) / zrProdG g k)

/-- Definitional expansion of `zrSingleWeight`. -/
theorem zrSingleWeight_def (l : ℝ) :
    zrSingleWeight g l =
      fun k : ℕ ↦ (zrPartition g l)⁻¹ * (Real.exp (l * (k : ℝ)) / zrProdG g k) := by rfl

/-- Pointwise evaluation of `zrSingleWeight`. -/
@[simp, grind =]
theorem zrSingleWeight_apply (l : ℝ) (k : ℕ) :
    zrSingleWeight g l k = (zrPartition g l)⁻¹ * (Real.exp (l * (k : ℝ)) / zrProdG g k) := by rfl

/-- Single-site probability measure `m_λ` on `ℕ` with point masses `zrSingleWeight g l k`. -/
def zrSingleMeasure (l : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (zrSingleWeight g l k) • Measure.dirac k

/-- Definitional expansion of `zrSingleMeasure`. -/
theorem zrSingleMeasure_def (l : ℝ) :
    zrSingleMeasure g l =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (zrSingleWeight g l k) • Measure.dirac k := by rfl

/-- Reference measure `ν₀ = ∑_{k ∈ ℕ} e^{-H(k)} δ_k` on `ℝ` embedding into Section 7. -/
def zrRefMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (Real.exp (-zrSiteHamiltonian g k)) • Measure.dirac (k : ℝ)

/-- Definitional expansion of `zrRefMeasure`. -/
theorem zrRefMeasure_def :
    zrRefMeasure g = Measure.sum fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (-zrSiteHamiltonian g k)) • Measure.dirac (k : ℝ) := by rfl

end SingleSite

section SingleSiteProps
variable {g : ℕ → ℝ}

/-- Strict positivity of `zrProdG g k` when `g(j) > 0` for all `j ≥ 1`. -/
theorem zrProdG_pos (hgp : ∀ j ≥ 1, 0 < g j) (k : ℕ) : 0 < zrProdG g k := by
  induction k with
  | zero => simp
  | succ m ih => rw [zrProdG_succ]; exact mul_pos ih (hgp (m + 1) (by omega))

/-- Exponential identity `exp(-H(k)) = (g(1) ⋯ g(k))⁻¹` when `g(j) > 0` for `j ≥ 1`. -/
theorem exp_neg_zrSiteHamiltonian (hgp : ∀ j ≥ 1, 0 < g j) (k : ℕ) :
    Real.exp (-zrSiteHamiltonian g k) = (zrProdG g k)⁻¹ := by
  have hpos : 0 < ∏ j ∈ Finset.Icc 1 k, g j := by simpa [zrProdG_def] using zrProdG_pos hgp k
  rw [zrSiteHamiltonian_def, zrProdG_def,
    ← Real.log_prod (s := Finset.Icc 1 k) (fun j hj ↦ (hgp j (Finset.mem_Icc.mp hj).1).ne'),
    Real.exp_neg, Real.exp_log hpos]

/-- Decomposition `Z(λ) = 1 + ∑_{k ≥ 1} e^{λ k} / (g(1) ⋯ g(k))` when summable. -/
theorem zrPartition_eq_one_add_tsum {l : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) :
    zrPartition g l = 1 + ∑' k : ℕ, Real.exp (l * ((k + 1 : ℕ) : ℝ)) / zrProdG g (k + 1) := by
  rw [zrPartition_def, hsum.tsum_eq_zero_add]; simp

/-- Lower bound `1 ≤ Z(λ)` when `g > 0` on `ℕ₊` and summable. -/
theorem one_le_zrPartition {l : ℝ} (hgp : ∀ j ≥ 1, 0 < g j)
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) : 1 ≤ zrPartition g l := by
  rw [zrPartition_eq_one_add_tsum hsum]
  exact le_add_of_nonneg_right (tsum_nonneg fun k : ℕ ↦
    div_nonneg (Real.exp_pos (l * ((k + 1 : ℕ) : ℝ))).le (zrProdG_pos hgp (k + 1)).le)

/-- Strict positivity `0 < zrPartition g l` on the convergence domain. -/
theorem zrPartition_pos {l : ℝ} (hgp : ∀ j ≥ 1, 0 < g j)
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) : 0 < zrPartition g l :=
  lt_of_lt_of_le zero_lt_one (one_le_zrPartition hgp hsum)

/-- Every chemical potential `l < λ_c` yields a convergent partition series `zrPartition g l`. -/
theorem summable_zrPartition_of_lt_zrCriticalPotential (hgp : ∀ j ≥ 1, 0 < g j) {l : ℝ}
    (hl : (l : EReal) < zrCriticalPotential g) :
    Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k := by
  rw [zrCriticalPotential_def, lt_sSup_iff] at hl; rcases hl with ⟨_, ⟨l', hl'_sum, rfl⟩, hll'⟩
  exact Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (Real.exp_pos _).le (zrProdG_pos hgp k).le)
    (fun k ↦ div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (EReal.coe_lt_coe_iff.mp hll').le (Nat.cast_nonneg k))) (zrProdG_pos hgp k).le) hl'_sum

/-- Nonnegativity of `zrSingleWeight g l k` when `g(j) > 0` for `j ≥ 1`. -/
theorem zrSingleWeight_nonneg (hgp : ∀ j ≥ 1, 0 < g j) (l : ℝ) (k : ℕ) :
    0 ≤ zrSingleWeight g l k :=
  mul_nonneg (inv_nonneg.mpr (tsum_nonneg fun m ↦
    div_nonneg (Real.exp_pos _).le (zrProdG_pos hgp m).le))
    (div_nonneg (Real.exp_pos _).le (zrProdG_pos hgp k).le)

/-- Normalization `∑_{k ≥ 0} m_λ(k) = 1` when the partition function series converges. -/
theorem tsum_zrSingleWeight {l : ℝ} (hgp : ∀ j ≥ 1, 0 < g j)
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) :
    ∑' k : ℕ, zrSingleWeight g l k = 1 := by
  simp_rw [zrSingleWeight_apply]
  rw [tsum_mul_left, ← zrPartition_def, inv_mul_cancel₀ (zrPartition_pos hgp hsum).ne']

/-- Summability of `zrSingleWeight g l` when `zrPartition g l` converges. -/
theorem summable_zrSingleWeight {l : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) :
    Summable (zrSingleWeight g l) := hsum.mul_left (zrPartition g l)⁻¹

/-- Fundamental zero-range recursion `m_λ(k + 1) g(k + 1) = m_λ(k) e^λ`. -/
theorem zrSingleWeight_succ_mul_g (hgp : ∀ j ≥ 1, 0 < g j) (l : ℝ) (k : ℕ) :
    zrSingleWeight g l (k + 1) * g (k + 1) = zrSingleWeight g l k * Real.exp l := by
  rw [zrSingleWeight_apply, zrSingleWeight_apply, zrProdG_succ, Nat.cast_add, Nat.cast_one,
    mul_add, mul_one, Real.exp_add]
  field_simp [(hgp (k + 1) (by omega)).ne', (zrProdG_pos hgp k).ne']

/-- Zero-range step identity `m_λ(k) g(k) = m_λ(k - 1) e^λ` for `k ≥ 1`. -/
theorem zrSingleWeight_mul_g (hgp : ∀ j ≥ 1, 0 < g j) (l : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    zrSingleWeight g l k * g k = zrSingleWeight g l (k - 1) * Real.exp l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simpa using zrSingleWeight_succ_mul_g hgp l m

/-- Summability of `k ↦ m_λ(k) g(k)` on the partition convergence domain. -/
theorem summable_zrSingleWeight_mul_g (hgp : ∀ j ≥ 1, 0 < g j) {l : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) :
    Summable fun k : ℕ ↦ zrSingleWeight g l k * g k := by
  rw [← summable_nat_add_iff 1, show (fun k : ℕ ↦ zrSingleWeight g l (k + 1) * g (k + 1)) =
    fun k ↦ zrSingleWeight g l k * Real.exp l from funext (zrSingleWeight_succ_mul_g hgp l)]
  exact (summable_zrSingleWeight hsum).mul_right (Real.exp l)

/-- Mean jump-rate identity `∑_{k ≥ 0} m_λ(k) g(k) = e^λ` when `g(0) = 0`. -/
theorem tsum_zrSingleWeight_mul_g (hg0 : g 0 = 0) (hgp : ∀ j ≥ 1, 0 < g j) {l : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) :
    ∑' k : ℕ, zrSingleWeight g l k * g k = Real.exp l := by
  rw [(summable_zrSingleWeight_mul_g hgp hsum).tsum_eq_zero_add, hg0, mul_zero, zero_add]
  simp_rw [zrSingleWeight_succ_mul_g hgp l]
  rw [tsum_mul_right, tsum_zrSingleWeight hgp hsum, one_mul]

/-- `zrSingleMeasure g l` is a probability measure whenever `zrPartition g l` converges. -/
theorem isProbabilityMeasure_zrSingleMeasure (hgp : ∀ j ≥ 1, 0 < g j) {l : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) :
    IsProbabilityMeasure (zrSingleMeasure g l) := ⟨by
  rw [zrSingleMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (zrSingleWeight_nonneg hgp l)
      (summable_zrSingleWeight hsum), tsum_zrSingleWeight hgp hsum, ENNReal.ofReal_one]⟩

/-- Agreement between `partitionFun (zrRefMeasure g) l` and `zrPartition g l`. -/
theorem partitionFun_zrRefMeasure_eq (hgp : ∀ j ≥ 1, 0 < g j) (l : ℝ) :
    partitionFun (zrRefMeasure g) l = zrPartition g l := by
  rw [partitionFun_apply, ProbabilityTheory.mgf]
  change (∫ x : ℝ, Real.exp (l * x) ∂(zrRefMeasure g)) = zrPartition g l
  rw [zrRefMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), zrPartition_def]
  exact tsum_congr fun k ↦ by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, exp_neg_zrSiteHamiltonian hgp k,
      div_eq_inv_mul]

/-- Pushing `zrSingleMeasure g l` forward along `ℕ → ℝ` gives
`expFamilyMeasure (zrRefMeasure g) l`. -/
theorem zrSingleMeasure_map_eq_expFamilyMeasure (hgp : ∀ j ≥ 1, 0 < g j) (l : ℝ) :
    (zrSingleMeasure g l).map (Nat.cast : ℕ → ℝ) = expFamilyMeasure (zrRefMeasure g) l := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hpart : ∫ x : ℝ, Real.exp (l * id x) ∂(zrRefMeasure g) = zrPartition g l := by
    simpa [partitionFun_apply, ProbabilityTheory.mgf] using partitionFun_zrRefMeasure_eq hgp l
  rw [zrSingleMeasure_def, Measure.map_sum hcast.aemeasurable, lintegral_sum_measure,
    expFamilyMeasure_def, lintegral_tilted, zrRefMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.map_smul, Measure.map_dirac' hcast, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, lintegral_dirac' _ (by fun_prop), ← zrRefMeasure_def, hpart, id_eq,
    zrSingleWeight_apply, exp_neg_zrSiteHamiltonian hgp k, div_eq_inv_mul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc _ (ENNReal.ofReal (Real.exp (l * (k : ℝ)) / zrPartition g l)) (f ↑k),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (zrProdG_pos hgp k).le)]
  · congr 2; rw [← div_eq_inv_mul, ← div_eq_inv_mul]; ring
  · exact hcast.aemeasurable

/-- Integral of `g` under `zrSingleMeasure g l` equals `e^λ`. -/
theorem integral_zrSingleMeasure_rate (hg0 : g 0 = 0) (hgp : ∀ j ≥ 1, 0 < g j) {l : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (l * (k : ℝ)) / zrProdG g k) :
    ∫ k, g k ∂(zrSingleMeasure g l) = Real.exp l := by
  rw [zrSingleMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
    ← tsum_zrSingleWeight_mul_g hg0 hgp hsum]
  exact tsum_congr fun k ↦ by
    rw [ENNReal.toReal_ofReal (zrSingleWeight_nonneg hgp l k), smul_eq_mul]

end SingleSiteProps

/-- Discrete elliptic boundary-value problem on `Ω_N` with exterior boundary values
`φ_N(z) = e^{λ(z)}` on `B_N` governing the stationary zero-range fugacity profile `φ_N`. -/
def SolvesZREllipticEq {d : ℕ} (N : ℕ) (Ω_N B_N : Finset (EuclideanSpace ℝ (Fin d)))
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam φ_N : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω_N, 0 < φ_N x) ∧ (∀ z ∈ B_N, φ_N z = Real.exp (lam z)) ∧ ∀ x ∈ Ω_N,
    (N : ℝ) ^ 2 * (∑ y ∈ @Finset.filter (EuclideanSpace ℝ (Fin d))
        (fun y ↦ ‖y - x‖ = 1 / (N : ℝ)) (Classical.decPred _) Ω_N,
      (φ_N y * Real.exp ((1 / 2 : ℝ) * ⟪E y, x - y⟫_ℝ) -
        φ_N x * Real.exp ((1 / 2 : ℝ) * ⟪E x, y - x⟫_ℝ))) +
    (N : ℝ) * (∑ y ∈ @Finset.filter (EuclideanSpace ℝ (Fin d))
        (fun y ↦ ‖y - x‖ = 1 / (N : ℝ)) (Classical.decPred _) B_N,
      (φ_N y * Real.exp ((1 / 2 : ℝ) * ⟪E y, x - y⟫_ℝ) -
        φ_N x * Real.exp ((1 / 2 : ℝ) * ⟪E x, y - x⟫_ℝ))) = 0

/-- Characterization of `SolvesZREllipticEq`. -/
@[simp, grind =]
theorem solvesZREllipticEq_iff {d : ℕ} {N : ℕ} {Ω_N B_N : Finset (EuclideanSpace ℝ (Fin d))}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam φ_N : EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesZREllipticEq N Ω_N B_N E lam φ_N ↔
      (∀ x ∈ Ω_N, 0 < φ_N x) ∧ (∀ z ∈ B_N, φ_N z = Real.exp (lam z)) ∧ ∀ x ∈ Ω_N,
        (N : ℝ) ^ 2 * (∑ y ∈ @Finset.filter (EuclideanSpace ℝ (Fin d))
            (fun y ↦ ‖y - x‖ = 1 / (N : ℝ)) (Classical.decPred _) Ω_N,
          (φ_N y * Real.exp ((1 / 2 : ℝ) * ⟪E y, x - y⟫_ℝ) -
            φ_N x * Real.exp ((1 / 2 : ℝ) * ⟪E x, y - x⟫_ℝ))) +
        (N : ℝ) * (∑ y ∈ @Finset.filter (EuclideanSpace ℝ (Fin d))
            (fun y ↦ ‖y - x‖ = 1 / (N : ℝ)) (Classical.decPred _) B_N,
          (φ_N y * Real.exp ((1 / 2 : ℝ) * ⟪E y, x - y⟫_ℝ) -
            φ_N x * Real.exp ((1 / 2 : ℝ) * ⟪E x, y - x⟫_ℝ))) = 0 := by exact Iff.rfl

section ProdWeightDefs
variable {d : ℕ} (g : ℕ → ℝ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
  (φ_N : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Product stationary weight `μ^{\lambda, E}_N(η) = ∏_{x ∈ Ω_N} m_{\log φ_N(x)}(η_x)`. -/
def zrProdWeight (eta : Ω_N → ℕ) : ℝ := ∏ x : Ω_N, zrSingleWeight g (Real.log (φ_N x)) (eta x)

/-- Definitional expansion of `zrProdWeight`. -/
theorem zrProdWeight_def :
    zrProdWeight g Ω_N φ_N = fun eta ↦ ∏ x : Ω_N, zrSingleWeight g (Real.log (φ_N x)) (eta x) := by
  rfl

/-- Pointwise evaluation of `zrProdWeight`. -/
@[simp, grind =]
theorem zrProdWeight_apply (eta : Ω_N → ℕ) :
    zrProdWeight g Ω_N φ_N eta = ∏ x : Ω_N, zrSingleWeight g (Real.log (φ_N x)) (eta x) := by rfl

end ProdWeightDefs

private lemma fintype_prod_tsum_eq {ι : Type*} [Fintype ι] (w : ι → ℕ → ℝ)
    (hw_nn : ∀ i k, 0 ≤ w i k) (hw_sum : ∀ i, Summable (w i)) :
    Summable (fun eta : ι → ℕ ↦ ∏ i : ι, w i (eta i)) ∧
    ∑' eta : ι → ℕ, (∏ i : ι, w i (eta i)) = ∏ i : ι, ∑' k : ℕ, w i k := by
  refine Fintype.induction_empty_option (P := fun ι _ ↦
      ∀ w : ι → ℕ → ℝ, (∀ i k, 0 ≤ w i k) → (∀ i, Summable (w i)) →
        Summable (fun eta : ι → ℕ ↦ ∏ i : ι, w i (eta i)) ∧
        ∑' eta : ι → ℕ, (∏ i : ι, w i (eta i)) = ∏ i : ι, ∑' k : ℕ, w i k)
    ?_ ?_ ?_ ι w hw_nn hw_sum
  · intro α β hβ e ih w' hw_nn' hw_sum'
    let _ : Fintype α := @Fintype.ofEquiv α β hβ e.symm
    rcases ih (fun a ↦ w' (e a)) (fun a k ↦ hw_nn' (e a) k) (fun a ↦ hw_sum' (e a)) with ⟨hs, ht⟩
    let efun : (α → ℕ) ≃ (β → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
    have hp (f : α → ℕ) : (∏ b : β, w' b (efun f b)) = ∏ a : α, w' (e a) (f a) :=
      Fintype.prod_equiv e.symm _ _ fun _ ↦ by simp [efun]
    refine ⟨efun.summable_iff.mp (hs.congr fun f ↦ (hp f).symm), ?_⟩
    rw [← efun.tsum_eq (fun eta ↦ ∏ b : β, w' b (eta b)), tsum_congr hp, ht,
      Fintype.prod_equiv e (fun a ↦ ∑' k, w' (e a) k) (fun b ↦ ∑' k, w' b k) fun _ ↦ rfl]
  · intro _ _ _
    let _ : Unique (PEmpty → ℕ) := ⟨⟨fun x ↦ PEmpty.elim x⟩, fun _ ↦ funext fun x ↦ PEmpty.elim x⟩
    exact ⟨Summable.of_finite, by simp⟩
  · intro α _ ih w' hw_nn' hw_sum'
    rcases ih (fun a ↦ w' (some a)) (fun a k ↦ hw_nn' (some a) k) (fun a ↦ hw_sum' (some a)) with
      ⟨hs, ht⟩
    let eqv : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd
    have hterm (p : ℕ × (α → ℕ)) :
        (∏ x : Option α, w' x (eqv.symm p x)) = w' none p.1 * ∏ a : α, w' (some a) (p.2 a) := by
      simp [eqv]
    have hn0 : Summable fun k : ℕ ↦ ‖w' none k‖ := (hw_sum' none).norm
    have hn1 : Summable fun f : α → ℕ ↦ ‖∏ a : α, w' (some a) (f a)‖ :=
      hs.congr fun f ↦ by rw [Real.norm_of_nonneg (Finset.prod_nonneg fun a _ ↦ hw_nn' _ _)]
    refine ⟨eqv.symm.summable_iff.mp ((summable_mul_of_summable_norm hn0 hn1).congr fun p ↦
        (hterm p).symm), ?_⟩
    rw [← eqv.symm.tsum_eq, tsum_congr hterm, ← tsum_mul_tsum_of_summable_norm hn0 hn1, ht,
      Fintype.prod_option]

/-- Normalization `∑_{η : Ω_N → ℕ} zrProdWeight g Ω_N φ_N η = 1` of the product weight. -/
theorem tsum_zrProdWeight {d : ℕ} {g : ℕ → ℝ} (hgp : ∀ j ≥ 1, 0 < g j)
    (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) {φ_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ x : Ω_N,
      Summable fun k : ℕ ↦ Real.exp (Real.log (φ_N x) * (k : ℝ)) / zrProdG g k) :
    ∑' eta : Ω_N → ℕ, zrProdWeight g Ω_N φ_N eta = 1 := by
  have h := fintype_prod_tsum_eq (fun x : Ω_N ↦ zrSingleWeight g (Real.log (φ_N x)))
    (fun x k ↦ zrSingleWeight_nonneg hgp _ k) (fun x ↦ summable_zrSingleWeight (hsum x))
  simp_rw [zrProdWeight_apply]; rw [h.2]
  exact Finset.prod_eq_one fun x _ ↦ tsum_zrSingleWeight hgp (hsum x)

/-- Marginal identity `μ^{\lambda, E}_N {η : η_x = k} = m_{\log φ_N(x)}(k)`. -/
theorem zrProdWeight_marginal {d : ℕ} {g : ℕ → ℝ} (hgp : ∀ j ≥ 1, 0 < g j)
    (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) {φ_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ z : Ω_N,
      Summable fun m : ℕ ↦ Real.exp (Real.log (φ_N z) * (m : ℝ)) / zrProdG g m)
    (x : Ω_N) (k : ℕ) :
    (∑' eta : Ω_N → ℕ, if eta x = k then zrProdWeight g Ω_N φ_N eta else 0) =
      zrSingleWeight g (Real.log (φ_N x)) k := by
  let w (z : Ω_N) (m : ℕ) : ℝ := zrSingleWeight g (Real.log (φ_N z)) m
  let w' (z : Ω_N) (m : ℕ) : ℝ := if z = x then (if m = k then w x k else 0) else w z m
  have hprod := (fintype_prod_tsum_eq w'
    (fun z m ↦ by dsimp only [w']; split_ifs <;> [exact zrSingleWeight_nonneg hgp _ _; exact le_rfl;
      exact zrSingleWeight_nonneg hgp _ _])
    fun z ↦ by
      dsimp only [w']; split_ifs
      · exact summable_of_ne_finset_zero (s := {k}) fun m hm ↦ by simp at hm; simp [hm]
      · exact summable_zrSingleWeight (hsum z)).2
  have heq (eta : Ω_N → ℕ) :
      (if eta x = k then zrProdWeight g Ω_N φ_N eta else 0) = ∏ z : Ω_N, w' z (eta z) := by
    split_ifs with hx
    · rw [zrProdWeight_apply]; refine Finset.prod_congr rfl fun z _ ↦ ?_
      dsimp only [w, w']; split_ifs with hzx <;> simp_all
    · exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [w', hx])).symm
  rw [tsum_congr heq, hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    Finset.prod_eq_one fun z hz ↦ by
      simp only [w', Finset.ne_of_mem_erase hz, ↓reduceIte]; exact tsum_zrSingleWeight hgp (hsum z),
    mul_one]
  simp only [w', ↓reduceIte]; exact tsum_ite_eq k (fun _ ↦ w x k)

section ProdWeightHelpers
variable {d : ℕ} {g : ℕ → ℝ} {Ω_N : Finset (EuclideanSpace ℝ (Fin d))}
  {φ_N : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma zrProdWeight_zrAdd_mul_g (hgp : ∀ j ≥ 1, 0 < g j) (hφ : ∀ z ∈ Ω_N, 0 < φ_N z)
    (x : Ω_N) (eta : Ω_N → ℕ) :
    zrProdWeight g Ω_N φ_N (zrAdd x eta) * g (eta x + 1) =
      zrProdWeight g Ω_N φ_N eta * φ_N x := by
  have hprod_eq :
      (∏ z ∈ Finset.univ.erase x, zrSingleWeight g (Real.log (φ_N z)) (zrAdd x eta z)) =
        ∏ z ∈ Finset.univ.erase x, zrSingleWeight g (Real.log (φ_N z)) (eta z) :=
    Finset.prod_congr rfl fun z hz ↦ by
      simp only [zrAdd_apply, Finset.ne_of_mem_erase hz, ↓reduceIte]
  rw [zrProdWeight_apply, zrProdWeight_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), hprod_eq]
  have hstep := zrSingleWeight_succ_mul_g hgp (Real.log (φ_N x)) (eta x)
  rw [Real.exp_log (hφ x x.2)] at hstep
  simp only [zrAdd_apply, ↓reduceIte]; rw [mul_right_comm, hstep, mul_right_comm]

private lemma zrProdWeight_zrRemove_eq (hgp : ∀ j ≥ 1, 0 < g j) (hφ : ∀ z ∈ Ω_N, 0 < φ_N z)
    (x : Ω_N) {ζ : Ω_N → ℕ} (hx : 1 ≤ ζ x) :
    zrProdWeight g Ω_N φ_N (zrRemove x ζ) = zrProdWeight g Ω_N φ_N ζ * (g (ζ x) / φ_N x) := by
  have hid := zrProdWeight_zrAdd_mul_g hgp hφ x (zrRemove x ζ)
  rw [zrAdd_zrRemove hx, show zrRemove x ζ x + 1 = ζ x by simp; omega] at hid
  rw [← mul_div_assoc, eq_div_iff (hφ x x.2).ne', hid]

private lemma zrProdWeight_zrMove_mul_g (hgp : ∀ j ≥ 1, 0 < g j) (hφ : ∀ z ∈ Ω_N, 0 < φ_N z)
    {u v : Ω_N} (huv : u ≠ v) {ζ : Ω_N → ℕ} (hv : 1 ≤ ζ v) :
    zrProdWeight g Ω_N φ_N (zrMove v u ζ) * g (ζ u + 1) =
      zrProdWeight g Ω_N φ_N ζ * g (ζ v) * (φ_N u / φ_N v) := by
  have hmove_eq : zrMove v u ζ = zrAdd u (zrRemove v ζ) := by
    ext z; simp only [zrMove_apply, zrAdd_apply, zrRemove_apply]; split_ifs <;> simp_all [Ne.symm]
  rw [hmove_eq, show ζ u = zrRemove v ζ u by simp [huv],
    zrProdWeight_zrAdd_mul_g hgp hφ u (zrRemove v ζ),
    zrProdWeight_zrRemove_eq hgp hφ v hv]; ring

end ProdWeightHelpers

section PreimageHelpers
variable {α : Type*} [DecidableEq α] {s : Set (α → ℕ)}

private lemma finite_preimage_zrAdd (x : α) (hs : s.Finite) :
    {eta : α → ℕ | zrAdd x eta ∈ s}.Finite :=
  (hs.image (zrRemove x)).subset fun eta heta ↦ ⟨zrAdd x eta, heta, zrRemove_zrAdd x eta⟩

private lemma finite_preimage_zrRemove (x : α) (hs : s.Finite) :
    {eta : α → ℕ | zrRemove x eta ∈ s}.Finite :=
  ((hs.image (zrAdd x)).union (hs.image fun ζ ↦ Function.update ζ x 0)).subset fun eta heta ↦ by
    rcases Nat.eq_zero_or_pos (eta x) with h0 | hx
    · exact Or.inr ⟨zrRemove x eta, heta, by ext z; by_cases hz : z = x <;> simp [hz, h0]⟩
    · exact Or.inl ⟨zrRemove x eta, heta, zrAdd_zrRemove hx⟩

private lemma finite_preimage_zrMove {x y : α} (hxy : x ≠ y) (hs : s.Finite) :
    {eta : α → ℕ | zrMove x y eta ∈ s}.Finite :=
  ((hs.image (zrMove y x)).union
    (hs.image fun ζ ↦ Function.update (zrMove y x ζ) x 0)).subset fun eta heta ↦ by
    rcases Nat.eq_zero_or_pos (eta x) with h0 | hx
    · refine Or.inr ⟨zrMove x y eta, heta, ?_⟩
      ext z; simp only [Function.update_apply, zrMove_apply]; split_ifs <;> simp_all [Ne.symm]
    · exact Or.inl ⟨zrMove x y eta, heta, zrMove_zrMove hxy hx⟩

end PreimageHelpers

/-- **De Masi–Ferrari Product Stationarity Theorem**: if `φ_N` solves `SolvesZREllipticEq`, then
the inhomogeneous product weight `zrProdWeight g Ω_N φ_N` is invariant under `zrGen` on all
finitely supported observables `f : (Ω_N → ℕ) → ℝ`. -/
theorem zrGen_invariant_of_solvesZREllipticEq {d : ℕ} {N : ℕ}
    {Ω_N B_N : Finset (EuclideanSpace ℝ (Fin d))} {g : ℕ → ℝ}
    (hg0 : g 0 = 0) (hgp : ∀ j ≥ 1, 0 < g j)
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam φ_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hell : SolvesZREllipticEq N Ω_N B_N E lam φ_N)
    {f : (Ω_N → ℕ) → ℝ} (hf : (Function.support f).Finite) :
    Summable (fun eta ↦ zrProdWeight g Ω_N φ_N eta * zrGen N Ω_N B_N g E lam f eta) ∧
    (∑' eta : Ω_N → ℕ, zrProdWeight g Ω_N φ_N eta * zrGen N Ω_N B_N g E lam f eta) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show (fun eta : Ω_N → ℕ ↦
        zrProdWeight g Ω_N φ_N eta * zrGen 0 Ω_N B_N g E lam f eta) = 0 from
      funext fun _ ↦ by simp [zrGen_apply, zrBulkGen_def, zrBdGen_def]]
    exact ⟨summable_zero, tsum_zero⟩
  obtain ⟨hφ_pos, hφ_bd, hell_eq⟩ := solvesZREllipticEq_iff.mp hell
  let c (u v : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp ((1 / 2 : ℝ) * ⟪E u, v - u⟫_ℝ)
  let N_int (x : Ω_N) : Finset Ω_N :=
    Finset.univ.filter fun y : Ω_N ↦ ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ)
  let N_ext (x : Ω_N) : Finset (EuclideanSpace ℝ (Fin d)) :=
    B_N.filter fun y ↦ ‖y - (x : EuclideanSpace ℝ (Fin d))‖ = 1 / (N : ℝ)
  have hne_int {x y : Ω_N} (hy : y ∈ N_int x) : x ≠ y := fun hxy ↦ by
    subst hxy; have hd := (Finset.mem_filter.mp hy).2
    simp only [sub_self, norm_zero, one_div] at hd
    exact (inv_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).ne' hd.symm
  have hswap_int (F : Ω_N → Ω_N → ℝ) :
      (∑ x : Ω_N, ∑ y ∈ N_int x, F x y) = ∑ x : Ω_N, ∑ y ∈ N_int x, F y x := by
    simp_rw [N_int, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      rw [norm_sub_rev (y : EuclideanSpace ℝ (Fin d)) x]
  let W : (Ω_N → ℕ) → ℝ := zrProdWeight g Ω_N φ_N
  let S : Finset (Ω_N → ℕ) := hf.toFinset
  have htsum_S (A : (Ω_N → ℕ) → ℝ) : (∑' ζ, A ζ * f ζ) = ∑ ζ ∈ S, A ζ * f ζ :=
    tsum_eq_sum fun ζ hζ ↦ by
      rw [Function.notMem_support.mp fun h ↦ hζ (hf.mem_toFinset.mpr h), mul_zero]
  have hfin_supp (T : (Ω_N → ℕ) → (Ω_N → ℕ)) (hT : {eta | T eta ∈ Function.support f}.Finite)
      (A : (Ω_N → ℕ) → ℝ) : Summable (fun eta ↦ A eta * f (T eta)) :=
    summable_of_ne_finset_zero (s := hT.toFinset) fun eta heta ↦ by
      rw [Function.notMem_support.mp fun h ↦ heta (hT.mem_toFinset.mpr h), mul_zero]
  have hfin_sub (T : (Ω_N → ℕ) → (Ω_N → ℕ)) (hT : {eta | T eta ∈ Function.support f}.Finite)
      (A : (Ω_N → ℕ) → ℝ) : Summable fun eta ↦ A eta * (f (T eta) - f eta) := by
    simpa [mul_sub] using (hfin_supp T hT A).sub (hfin_supp (fun eta ↦ eta) hf A)
  have htsum_shift {P Q : Set (Ω_N → ℕ)} (e : P ≃ Q) (T : (Ω_N → ℕ) → (Ω_N → ℕ))
      (hT : {eta | T eta ∈ Function.support f}.Finite) (A B : (Ω_N → ℕ) → ℝ)
      (hP : Function.support (fun eta ↦ A eta * f (T eta)) ⊆ P)
      (hQ : Function.support (fun ζ ↦ B ζ * f ζ) ⊆ Q)
      (hAB : ∀ q : Q, A (e.symm q).1 * f (T (e.symm q).1) = B q.1 * f q.1) :
      (∑' eta, A eta * (f (T eta) - f eta)) = ∑ ζ ∈ S, (B ζ - A ζ) * f ζ := by
    rw [tsum_congr (fun _ ↦ by ring : ∀ eta, _ = A eta * f (T eta) - A eta * f eta),
      (hfin_supp T hT A).tsum_sub (hfin_supp (fun eta ↦ eta) hf A),
      ← tsum_subtype_eq_of_support_subset hP, ← e.symm.tsum_eq,
      tsum_congr hAB, tsum_subtype_eq_of_support_subset hQ, htsum_S, htsum_S,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_bulk (x y : Ω_N) (hy : y ∈ N_int x) : Summable fun eta ↦
      W eta * (g (eta x) * c x y * (f (zrMove x y eta) - f eta)) := by
    simpa [mul_assoc] using hfin_sub (zrMove x y) (finite_preimage_zrMove (hne_int hy) hf)
      (fun eta ↦ W eta * (g (eta x) * c x y))
  have hsum_bd (x : Ω_N) (y : EuclideanSpace ℝ (Fin d)) : Summable fun eta ↦
      W eta * (g (eta x) * c x y * (f (zrRemove x eta) - f eta) +
        Real.exp (lam y) * c y x * (f (zrAdd x eta) - f eta)) := by
    simpa [mul_add, mul_assoc] using (hfin_sub (zrRemove x) (finite_preimage_zrRemove x hf)
      (fun eta ↦ W eta * (g (eta x) * c x y))).add
      (hfin_sub (zrAdd x) (finite_preimage_zrAdd x hf)
        (fun eta ↦ W eta * (Real.exp (lam y) * c y x)))
  have hgen_eq (eta : Ω_N → ℕ) : W eta * zrGen N Ω_N B_N g E lam f eta =
      ((N : ℝ) ^ 2 * ∑ x : Ω_N, ∑ y ∈ N_int x,
          W eta * (g (eta x) * c x y * (f (zrMove x y eta) - f eta))) +
        ((N : ℝ) * ∑ x : Ω_N, ∑ y ∈ N_ext x, W eta * (g (eta x) * c x y * (f (zrRemove x eta) -
          f eta) + Real.exp (lam y) * c y x * (f (zrAdd x eta) - f eta))) := by
    dsimp only [W, c, N_int, N_ext]; rw [zrGen_apply, zrBulkGen_def, zrBdGen_def, mul_add]
    congr 1 <;> rw [mul_left_comm] <;> exact congrArg (_ * ·) (by simp_rw [Finset.mul_sum])
  have hsum_bulk_all :=
    (summable_sum (s := Finset.univ) fun x _ ↦
      summable_sum fun y hy ↦ hsum_bulk x y hy).mul_left ((N : ℝ) ^ 2)
  have hsum_bd_all :=
    (summable_sum (s := Finset.univ) fun x _ ↦
      summable_sum (s := N_ext x) fun y _ ↦ hsum_bd x y).mul_left (N : ℝ)
  refine ⟨(funext hgen_eq : _).symm ▸ hsum_bulk_all.add hsum_bd_all, ?_⟩
  have hshift_move (x y : Ω_N) (hy : y ∈ N_int x) :
      (∑' eta, W eta * (g (eta x) * c x y * (f (zrMove x y eta) - f eta))) =
        ∑ ζ ∈ S, (W ζ * f ζ) * (g (ζ y) * (φ_N x / φ_N y) * c x y - g (ζ x) * c x y) := by
    have hxy := hne_int hy
    let e_mv : {eta : Ω_N → ℕ | 1 ≤ eta x} ≃ {ζ : Ω_N → ℕ | 1 ≤ ζ y} :=
      ⟨fun ⟨eta, _⟩ ↦ ⟨zrMove x y eta, by change 1 ≤ zrMove x y eta y; simp⟩,
       fun ⟨ζ, _⟩ ↦ ⟨zrMove y x ζ, by change 1 ≤ zrMove y x ζ x; simp⟩,
       fun ⟨_, h⟩ ↦ Subtype.ext (zrMove_zrMove hxy h),
       fun ⟨_, h⟩ ↦ Subtype.ext (zrMove_zrMove hxy.symm h)⟩
    have h := htsum_shift e_mv (zrMove x y) (finite_preimage_zrMove hxy hf)
      (fun eta ↦ W eta * (g (eta x) * c x y)) (fun ζ ↦ W ζ * (g (ζ y) * (φ_N x / φ_N y) * c x y))
      (fun _ h ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h (by simp [h0, hg0]))
      (fun _ h ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h (by simp [h0, hg0]))
      fun ⟨ζ, hζ⟩ ↦ by
        dsimp only [e_mv, Equiv.coe_fn_symm_mk]
        rw [zrMove_zrMove hxy.symm hζ, show zrMove y x ζ x = ζ x + 1 by simp,
          show W (zrMove y x ζ) * (g (ζ x + 1) * c x y) * f ζ =
            (W (zrMove y x ζ) * g (ζ x + 1)) * c x y * f ζ by ring,
          zrProdWeight_zrMove_mul_g hgp hφ_pos hxy hζ]; ring
    have heq : (∑' eta, W eta * (g (eta x) * c x y * (f (zrMove x y eta) - f eta))) =
        ∑' eta, W eta * (g (eta x) * c x y) * (f (zrMove x y eta) - f eta) :=
      tsum_congr fun _ ↦ by ring
    rw [heq, h]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hshift_bd (x : Ω_N) (y : EuclideanSpace ℝ (Fin d)) :
      (∑' eta, W eta * (g (eta x) * c x y * (f (zrRemove x eta) - f eta) +
          Real.exp (lam y) * c y x * (f (zrAdd x eta) - f eta))) =
        ∑ ζ ∈ S, (W ζ * f ζ) * (φ_N x * c x y - g (ζ x) * c x y +
          (g (ζ x) / φ_N x) * Real.exp (lam y) * c y x - Real.exp (lam y) * c y x) := by
    let e_rem : {eta : Ω_N → ℕ | 1 ≤ eta x} ≃ (Set.univ : Set (Ω_N → ℕ)) :=
      ⟨fun ⟨eta, _⟩ ↦ ⟨zrRemove x eta, trivial⟩,
       fun ⟨ζ, _⟩ ↦ ⟨zrAdd x ζ, by change 1 ≤ zrAdd x ζ x; simp⟩,
       fun ⟨_, h⟩ ↦ Subtype.ext (zrAdd_zrRemove h), fun ⟨_, _⟩ ↦ Subtype.ext (zrRemove_zrAdd x _)⟩
    have hrem := htsum_shift e_rem (zrRemove x) (finite_preimage_zrRemove x hf)
      (fun eta ↦ W eta * (g (eta x) * c x y)) (fun ζ ↦ W ζ * (φ_N x * c x y))
      (fun _ h ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h (by simp [h0, hg0])) (Set.subset_univ _)
      fun ⟨ζ, _⟩ ↦ by
        dsimp only [e_rem, Equiv.coe_fn_symm_mk]
        rw [zrRemove_zrAdd, show zrAdd x ζ x = ζ x + 1 by simp,
          show W (zrAdd x ζ) * (g (ζ x + 1) * c x y) * f ζ =
            (W (zrAdd x ζ) * g (ζ x + 1)) * c x y * f ζ by ring,
          zrProdWeight_zrAdd_mul_g hgp hφ_pos x ζ]; ring
    have hadd := htsum_shift e_rem.symm (zrAdd x) (finite_preimage_zrAdd x hf)
      (fun eta ↦ W eta * (Real.exp (lam y) * c y x))
      (fun ζ ↦ W ζ * ((g (ζ x) / φ_N x) * Real.exp (lam y) * c y x)) (Set.subset_univ _)
      (fun _ h ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h (by simp [h0, hg0]))
      fun ⟨ζ, hζ⟩ ↦ by
        dsimp only [e_rem, Equiv.symm_symm, Equiv.coe_fn_mk]
        rw [zrAdd_zrRemove hζ]
        change zrProdWeight g Ω_N φ_N (zrRemove x ζ) * (Real.exp (lam y) * c y x) * f ζ =
          zrProdWeight g Ω_N φ_N ζ * ((g (ζ x) / φ_N x) * Real.exp (lam y) * c y x) * f ζ
        rw [zrProdWeight_zrRemove_eq hgp hφ_pos x hζ]; ring
    rw [tsum_congr (fun _ ↦ by ring : ∀ eta, _ = W eta * (g (eta x) * c x y) *
          (f (zrRemove x eta) - f eta) + W eta * (Real.exp (lam y) * c y x) *
            (f (zrAdd x eta) - f eta)),
      (hfin_sub (zrRemove x) (finite_preimage_zrRemove x hf) _).tsum_add
        (hfin_sub (zrAdd x) (finite_preimage_zrAdd x hf) _),
      hrem, hadd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hN_ell (x : Ω_N) :
      (N : ℝ) ^ 2 * ∑ y ∈ N_int x, (φ_N y * c y x - φ_N x * c x y) +
        (N : ℝ) * ∑ y ∈ N_ext x, (Real.exp (lam y) * c y x - φ_N x * c x y) = 0 := by
    have h1 := Finset.sum_bij (s := Ω_N.filter fun y ↦ ‖y - (x : EuclideanSpace ℝ (Fin d))‖ =
        1 / (N : ℝ)) (t := N_int x) (f := fun y ↦ φ_N y * c y x - φ_N x * c x y)
      (g := fun y ↦ φ_N y * c y x - φ_N x * c x y) (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).1⟩)
      (fun _ hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
      fun _ _ ↦ rfl
    have h2 := Finset.sum_congr (s₁ := N_ext x) rfl fun y hy ↦
      show φ_N y * c y x - φ_N x * c x y = Real.exp (lam y) * c y x - φ_N x * c x y by
        rw [hφ_bd y (Finset.mem_filter.mp hy).1]
    have hx := hell_eq x x.2; dsimp only [c, N_ext] at h1 h2 ⊢; rwa [h1, h2] at hx
  have htot_bd :
      (N : ℝ) * ∑ x : Ω_N, ∑ y ∈ N_ext x, (φ_N x * c x y - Real.exp (lam y) * c y x) = 0 := by
    have hsum := Finset.sum_eq_zero (s := Finset.univ) fun x _ ↦ hN_ell x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      show (∑ x : Ω_N, ∑ y ∈ N_int x, (φ_N y * c y x - φ_N x * c x y)) = 0 by
        simp_rw [Finset.sum_sub_distrib]; rw [sub_eq_zero, hswap_int],
      mul_zero, zero_add, ← Finset.mul_sum] at hsum
    rw [show (∑ x : Ω_N, ∑ y ∈ N_ext x, (φ_N x * c x y - Real.exp (lam y) * c y x)) =
      -(∑ x : Ω_N, ∑ y ∈ N_ext x, (Real.exp (lam y) * c y x - φ_N x * c x y)) by
        simp_rw [← Finset.sum_neg_distrib, neg_sub], mul_neg, hsum, neg_zero]
  have htsum_bulk_eq :
      (∑' eta, ∑ x : Ω_N, ∑ y ∈ N_int x,
          W eta * (g (eta x) * c x y * (f (zrMove x y eta) - f eta))) =
        ∑ ζ ∈ S, W ζ * f ζ * ∑ x : Ω_N, ∑ y ∈ N_int x,
          (g (ζ y) * (φ_N x / φ_N y) * c x y - g (ζ x) * c x y) := by
    rw [Summable.tsum_finsetSum (s := Finset.univ)
      (fun x _ ↦ summable_sum (s := N_int x) fun y hy ↦ hsum_bulk x y hy)]
    trans ∑ x : Ω_N, ∑ ζ ∈ S, W ζ * f ζ * ∑ y ∈ N_int x,
        (g (ζ y) * (φ_N x / φ_N y) * c x y - g (ζ x) * c x y)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Summable.tsum_finsetSum (s := N_int x) (fun y hy ↦ hsum_bulk x y hy),
        Finset.sum_congr rfl (fun y hy ↦ hshift_move x y hy), Finset.sum_comm]
      exact Finset.sum_congr rfl fun ζ _ ↦ (Finset.mul_sum _ _ _).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ζ _ ↦ (Finset.mul_sum _ _ _).symm
  have htsum_bd_eq :
      (∑' eta, ∑ x : Ω_N, ∑ y ∈ N_ext x,
          W eta * (g (eta x) * c x y * (f (zrRemove x eta) - f eta) +
            Real.exp (lam y) * c y x * (f (zrAdd x eta) - f eta))) =
        ∑ ζ ∈ S, W ζ * f ζ * ∑ x : Ω_N, ∑ y ∈ N_ext x,
          (φ_N x * c x y - g (ζ x) * c x y +
            (g (ζ x) / φ_N x) * Real.exp (lam y) * c y x - Real.exp (lam y) * c y x) := by
    rw [Summable.tsum_finsetSum (s := Finset.univ)
      (fun x _ ↦ summable_sum (s := N_ext x) fun y _ ↦ hsum_bd x y)]
    trans ∑ x : Ω_N, ∑ ζ ∈ S, W ζ * f ζ * ∑ y ∈ N_ext x,
        (φ_N x * c x y - g (ζ x) * c x y +
          (g (ζ x) / φ_N x) * Real.exp (lam y) * c y x - Real.exp (lam y) * c y x)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Summable.tsum_finsetSum (s := N_ext x) (fun y _ ↦ hsum_bd x y),
        Finset.sum_congr rfl (fun y _ ↦ hshift_bd x y), Finset.sum_comm]
      exact Finset.sum_congr rfl fun ζ _ ↦ (Finset.mul_sum _ _ _).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ζ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [tsum_congr hgen_eq, hsum_bulk_all.tsum_add hsum_bd_all, tsum_mul_left, tsum_mul_left,
    htsum_bulk_eq, htsum_bd_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ζ _ ↦ ?_
  rw [mul_left_comm ((N : ℝ) ^ 2), mul_left_comm (N : ℝ), ← mul_add]
  refine mul_eq_zero_of_right _ ?_
  rw [show (∑ x : Ω_N, ∑ y ∈ N_ext x, (φ_N x * c x y - g (ζ x) * c x y +
        (g (ζ x) / φ_N x) * Real.exp (lam y) * c y x - Real.exp (lam y) * c y x)) =
      (∑ x : Ω_N, ∑ y ∈ N_ext x, (φ_N x * c x y - Real.exp (lam y) * c y x)) +
      ∑ x : Ω_N, (g (ζ x) / φ_N x) * ∑ y ∈ N_ext x, (Real.exp (lam y) * c y x - φ_N x * c x y) by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by field_simp [(hφ_pos x x.2).ne']; ring,
    mul_add, htot_bd, zero_add]
  have hbulk_sub :
      (∑ x : Ω_N, ∑ y ∈ N_int x, (g (ζ y) * (φ_N x / φ_N y) * c x y - g (ζ x) * c x y)) =
        ∑ x : Ω_N, (g (ζ x) / φ_N x) * ∑ y ∈ N_int x, (φ_N y * c y x - φ_N x * c x y) := by
    trans (∑ x : Ω_N, ∑ y ∈ N_int x, g (ζ y) * (φ_N x / φ_N y) * c x y) -
        ∑ x : Ω_N, ∑ y ∈ N_int x, g (ζ x) * c x y
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_sub_distrib]
    · rw [hswap_int (fun x y ↦ g (ζ y) * (φ_N x / φ_N y) * c x y), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by field_simp [(hφ_pos x x.2).ne']
  rw [hbulk_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [mul_left_comm ((N : ℝ) ^ 2), mul_left_comm (N : ℝ), ← mul_add, hN_ell x, mul_zero]

/-- Homogeneous equilibrium Gibbs Hamiltonian
`H_N(η) = ∑_{x ∈ Ω_N} ∑_{k = 1}^{η_x} log g(k)`. -/
def zrGibbsHamiltonian {d : ℕ} (g : ℕ → ℝ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (eta : Ω_N → ℕ) : ℝ := ∑ x : Ω_N, zrSiteHamiltonian g (eta x)

/-- Definitional expansion of `zrGibbsHamiltonian`. -/
theorem zrGibbsHamiltonian_def {d : ℕ} (g : ℕ → ℝ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (eta : Ω_N → ℕ) :
    zrGibbsHamiltonian g Ω_N eta =
      ∑ x : Ω_N, ∑ k ∈ Finset.Icc 1 (eta x), Real.log (g k) := by rfl

/-- At vanishing external field `E = 0` and constant boundary chemical potential `l₀`, the
constant fugacity profile `φ_N = exp l₀` solves `SolvesZREllipticEq`. -/
theorem solvesZREllipticEq_const_of_zero_field {d : ℕ} (N : ℕ)
    (Ω_N B_N : Finset (EuclideanSpace ℝ (Fin d)))
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} {l₀ : ℝ} (hlam : ∀ z ∈ B_N, lam z = l₀) :
    SolvesZREllipticEq N Ω_N B_N 0 lam (fun _ ↦ Real.exp l₀) := by
  rw [solvesZREllipticEq_iff]
  exact ⟨fun _ _ ↦ Real.exp_pos l₀, fun z hz ↦ by rw [hlam z hz], fun _ _ ↦ by simp⟩

/-- In the homogeneous equilibrium state `φ_N = exp l₀`, `zrProdWeight` takes the Gibbs form. -/
theorem zrProdWeight_const_eq_gibbs {d : ℕ} {g : ℕ → ℝ} (hgp : ∀ j ≥ 1, 0 < g j)
    (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (l₀ : ℝ) (eta : Ω_N → ℕ) :
    zrProdWeight g Ω_N (fun _ ↦ Real.exp l₀) eta =
      ((zrPartition g l₀) ^ Ω_N.card)⁻¹ *
        Real.exp (l₀ * (∑ x : Ω_N, (eta x : ℝ)) - zrGibbsHamiltonian g Ω_N eta) := by
  rw [zrProdWeight_apply, zrGibbsHamiltonian]
  simp_rw [Real.log_exp, zrSingleWeight_apply, div_eq_mul_inv, ← exp_neg_zrSiteHamiltonian hgp,
    ← Real.exp_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, inv_pow, ← Real.exp_sum, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, Finset.sum_add_distrib]

end StationaryProductMeasure

end Papers.arxiv_2112_01091

end
