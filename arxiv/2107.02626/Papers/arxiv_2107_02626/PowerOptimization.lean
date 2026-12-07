module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Cunhua Pan,
   Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas, "Asymptotic Analysis of
   Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments",
   arXiv:2107.02626 (v1), https://arxiv.org/abs/2107.02626. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2107_02626.DEFixedPointAnalysis
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Optimal Uplink Power Allocation and Perron–Frobenius Convergence (Proposition 2)

This module formalizes Proposition 2 from
Anastasios Papazafeiropoulos, Cunhua Pan, Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, and
Symeon Chatzinotas, *Asymptotic Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems
with Hardware Impairments* (`arXiv:2107.02626v1`).

All definitions and proofs are carried out under standard Lean axioms on canonical real vector
and matrix spaces, building on `SystemModel`, `ReceiverAndDE`, `DEFixedPointAnalysis`,
`HilbertContraction`, `TauCeti`'s Perron–Frobenius theory for positive and primitive matrices
(`Matrix.exists_mulVec_eq_smul_of_pos`, `Matrix.IsPrimitive.norm_lt_of_mem_spectrum`), and Gelfand's
spectral radius formula.

## Main declarations

- `vecHadamard`, `onesVec`, `uVec`, `onesMulTranspose`: Entrywise real vector Hadamard product
  $\mathbf{a} \circ \mathbf{b}$, all-ones vector $\mathbf{1}$, inverse trace-parameter vector
  $\mathbf{u} = [1/\delta_1, \ldots, 1/\delta_K]^{\mathsf{T}}$, and rank-one outer product
  $\mathbf{1}\boldsymbol{\beta}^{\mathsf{T}}$.
- `proposition2_hadamard_denom_apply`, `proposition2_deWeightedSINR_eq_hadamard_form`,
  `powerFixedPointMatrix`, `powerFixedPointMatrixUnitBudget`, `proposition2_fixed_point_iff`,
  `proposition2_fixed_point_unit_budget_iff`: Hadamard reformulation of the DE weighted SINR and
  necessary and sufficient fixed-point optimality equations under both general sum-power budget
  $M p_{\max}$ and unit-normalized budget $M p_{\max} = 1$.
- `optimalPowerClosedForm`, `powerFixedPointIterStep`,
  `proposition2_fixed_point_iter_geometric_convergence`: Unique positive closed-form power
  allocation for fixed $\tau$ and exact geometric contraction $(\kappa_{\mathrm{UE}} \tau \eta_j)^t$
  of the fixed-$\tau$ affine iteration.
- `proposition2_existsUnique_optimal_power_fixedDelta`,
  `proposition2_normalized_power_iter_geometric_convergence_fixedDelta`: Fixed-$\boldsymbol{\delta}$
  Proposition 2 existence, uniqueness, global max-min optimality, and Perron–Frobenius geometric
  convergence matching the fixed-$\boldsymbol{\delta}$ derivation.
- `coupledDeDelta`, `coupledPowerFixedPointMatrix`, `coupledNormalizedPowerIterTauEst`,
  `coupledNormalizedPowerIterStep`, `proposition2_existsUnique_optimal_power`,
  `proposition2_normalized_power_iter_geometric_convergence`: Fully coupled Proposition 2 with
  $\boldsymbol{\delta}(\mathbf{p})$ determined self-consistently by `deDeltaTrueFixedPoint`,
  proving existence, uniqueness, global max-min optimality, and geometric convergence of the coupled
  normalized power iteration via Hilbert's projective metric contraction (`HilbertContraction`).
- `errata_proposition2_unnormalized_budget_counterexample`: Concrete $M = 2, K = 2, p_{\max} = 1$
  counterexample showing the missing $\frac{1}{M p_{\max}}$ budget normalization in Eq. (18).

## Source correspondence

- Section IV, Proposition 2 (Eq. (18) and proof display):
  `vecHadamard`, `onesVec`, `uVec`, `onesMulTranspose`,
  `proposition2_deWeightedSINR_eq_hadamard_form`, `powerFixedPointMatrix`,
  `powerFixedPointMatrixUnitBudget`, `proposition2_fixed_point_iff`,
  `proposition2_fixed_point_unit_budget_iff`, `optimalPowerClosedForm`,
  `powerFixedPointIterStep`, `proposition2_fixed_point_iter_geometric_convergence`,
  `proposition2_existsUnique_optimal_power_fixedDelta`, `powerFixedPointMatrix_isPrimitive`,
  `normalizedPowerIterStep`, `proposition2_normalized_power_iter_geometric_convergence_fixedDelta`,
  `coupledDeDelta`, `coupledPowerFixedPointMatrix`, `coupledNormalizedPowerIterTauEst`,
  `coupledNormalizedPowerIterStep`, `proposition2_existsUnique_optimal_power`,
  `proposition2_normalized_power_iter_geometric_convergence`.

## Formalization notes

- In Proposition 2, substituting the active sum-power constraint
  $\frac{1}{M}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p}^\star = p_{\max}$ from Eq. (10) as
  $1 = \frac{1}{M p_{\max}}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p}^\star$ requires the factor
  $\frac{1}{M p_{\max}}$ multiplying $\mathbf{1}\boldsymbol{\beta}^{\mathsf{T}}$; see
  `errata_proposition2_unnormalized_budget_counterexample`.
-/

public section

namespace Papers.arxiv_2107_02626

open Matrix BigOperators
open scoped ComplexOrder

/-! ## Section 1: Hadamard Reformulation and Fixed-Point Optimality Equations -/

/-- Entrywise Hadamard product $\mathbf{a} \circ \mathbf{b}$ of two real vectors. -/
def vecHadamard {k : Type*} (a b : k → ℝ) : k → ℝ :=
  fun i ↦ a i * b i

/-- Definitional unfolding of `vecHadamard`. -/
theorem vecHadamard_def {k : Type*} (a b : k → ℝ) :
    vecHadamard a b = fun i ↦ a i * b i := by
  rfl

/-- Component evaluation of `vecHadamard`. -/
@[simp, grind =]
theorem vecHadamard_apply {k : Type*} (a b : k → ℝ) (i : k) :
    vecHadamard a b i = a i * b i := by
  rfl

/-- The all-ones real vector $\mathbf{1} = [1, \ldots, 1]^{\mathsf{T}} \in \mathbb{R}^K$. -/
def onesVec {k : Type*} : k → ℝ :=
  fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def {k : Type*} :
    (onesVec : k → ℝ) = fun _ ↦ 1 := by
  rfl

/-- Component evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply {k : Type*} (i : k) :
    (onesVec : k → ℝ) i = 1 := by
  rfl

/-- Inverse trace-parameter vector
$\mathbf{u} = [1/\delta_1, \ldots, 1/\delta_K]^{\mathsf{T}} \in \mathbb{R}^K$. -/
noncomputable def uVec {k : Type*} (δ : k → ℝ) : k → ℝ :=
  fun i ↦ 1 / δ i

/-- Definitional unfolding of `uVec`. -/
theorem uVec_def {k : Type*} (δ : k → ℝ) :
    uVec δ = fun i ↦ 1 / δ i := by
  rfl

/-- Component evaluation of `uVec`. -/
@[simp, grind =]
theorem uVec_apply {k : Type*} (δ : k → ℝ) (i : k) :
    uVec δ i = 1 / δ i := by
  rfl

/-- Rank-one matrix $\mathbf{1}\boldsymbol{\beta}^{\mathsf{T}} \in \mathbb{R}^{K \times K}$ whose
$(i, j)$ entry equals $\beta_j$. -/
def onesMulTranspose {k : Type*} (β : k → ℝ) : Matrix k k ℝ :=
  Matrix.of fun _ j ↦ β j

/-- Definitional unfolding of `onesMulTranspose`. -/
theorem onesMulTranspose_def {k : Type*} (β : k → ℝ) :
    onesMulTranspose β = Matrix.of fun _ j ↦ β j := by
  rfl

/-- Entry evaluation of `onesMulTranspose`. -/
@[simp, grind =]
theorem onesMulTranspose_apply {k : Type*} (β : k → ℝ) (i j : k) :
    onesMulTranspose β i j = β j := by
  rfl

/-- Matrix-vector product $(\mathbf{1}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p})_i =
\sum_{j} \beta_j p_j$. -/
theorem onesMulTranspose_mulVec {k : Type*} [Fintype k] (β p : k → ℝ) (i : k) :
    (onesMulTranspose β *ᵥ p) i = ∑ j : k, β j * p j := by
  simp [Matrix.mulVec, dotProduct]

/-- Evaluation of the Hadamard denominator vector
$(\boldsymbol{\eta} \circ \mathbf{u} \circ (\kappa_{\mathrm{UE}}\boldsymbol{\delta} \circ
\mathbf{p} + \mathbf{1}))_j$. -/
theorem proposition2_hadamard_denom_apply {k : Type*} (κUE : ℝ) (η p δ : k → ℝ) (j : k) :
    vecHadamard η (vecHadamard (uVec δ)
      (vecHadamard (vecHadamard (fun _ ↦ κUE) δ) p + onesVec)) j =
      η j * (1 / δ j) * (κUE * δ j * p j + 1) := by
  simp only [vecHadamard_apply, uVec_apply, Pi.add_apply, onesVec_apply]
  ring

/-- Hadamard vector reformulation of the deterministic equivalent weighted SINR:
$\mathrm{deWeightedSINR}(\kappa_{\mathrm{UE}}, \boldsymbol{\eta}, \mathbf{p},
\boldsymbol{\delta}, j) = \frac{p_j}{(\boldsymbol{\eta} \circ \mathbf{u} \circ
(\kappa_{\mathrm{UE}}\boldsymbol{\delta} \circ \mathbf{p} + \mathbf{1}))_j}$. -/
theorem proposition2_deWeightedSINR_eq_hadamard_form {k : Type*} (κUE : ℝ) (η p δ : k → ℝ)
    (j : k) :
    deWeightedSINR κUE η p δ j =
      p j / vecHadamard η (vecHadamard (uVec δ)
        (vecHadamard (vecHadamard (fun _ ↦ κUE) δ) p + onesVec)) j := by
  rw [deWeightedSINR_def, deSINR_def, proposition2_hadamard_denom_apply]
  have h1 : η j * (1 / δ j) * (κUE * δ j * p j + 1) =
      (η j * (1 + κUE * p j * δ j)) / δ j := by ring
  rw [h1, div_div_eq_mul_div, ← mul_div_assoc, div_div, mul_comm (1 + κUE * p j * δ j) (η j)]

/-- Budget-normalized power allocation fixed-point matrix
$\mathrm{diag}(\boldsymbol{\eta} \circ \mathbf{u})(\mathrm{diag}(\kappa_{\mathrm{UE}}
\boldsymbol{\delta}) + \frac{1}{M p_{\max}}\mathbf{1}\boldsymbol{\beta}^{\mathsf{T}})$. -/
noncomputable def powerFixedPointMatrix {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β : k → ℝ) : Matrix k k ℝ :=
  Matrix.diagonal (vecHadamard η (uVec δ)) *
    (Matrix.diagonal (vecHadamard (fun _ ↦ κUE) δ) +
      (1 / ((M : ℝ) * pmax)) • onesMulTranspose β)

/-- Definitional unfolding of `powerFixedPointMatrix`. -/
theorem powerFixedPointMatrix_def {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β : k → ℝ) :
    powerFixedPointMatrix κUE M pmax η δ β =
      Matrix.diagonal (vecHadamard η (uVec δ)) *
        (Matrix.diagonal (vecHadamard (fun _ ↦ κUE) δ) +
          (1 / ((M : ℝ) * pmax)) • onesMulTranspose β) := by
  rfl

/-- Entry evaluation of `powerFixedPointMatrix`. -/
theorem powerFixedPointMatrix_apply {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β : k → ℝ) (i j : k) :
    powerFixedPointMatrix κUE M pmax η δ β i j =
      (η i * (1 / δ i)) *
        ((if i = j then κUE * δ i else 0) + (1 / ((M : ℝ) * pmax)) * β j) := by
  rw [powerFixedPointMatrix_def, Matrix.diagonal_mul]
  simp [Matrix.diagonal_apply, vecHadamard_apply, uVec_apply, onesMulTranspose_apply]

/-- Unnormalized power allocation fixed-point matrix
$\mathrm{diag}(\boldsymbol{\eta} \circ \mathbf{u})(\mathrm{diag}(\kappa_{\mathrm{UE}}
\boldsymbol{\delta}) + \mathbf{1}\boldsymbol{\beta}^{\mathsf{T}})$ for $M p_{\max} = 1$. -/
noncomputable def powerFixedPointMatrixUnitBudget {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (η δ β : k → ℝ) : Matrix k k ℝ :=
  Matrix.diagonal (vecHadamard η (uVec δ)) *
    (Matrix.diagonal (vecHadamard (fun _ ↦ κUE) δ) + onesMulTranspose β)

/-- Definitional unfolding of `powerFixedPointMatrixUnitBudget`. -/
theorem powerFixedPointMatrixUnitBudget_def {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (η δ β : k → ℝ) :
    powerFixedPointMatrixUnitBudget κUE η δ β =
      Matrix.diagonal (vecHadamard η (uVec δ)) *
        (Matrix.diagonal (vecHadamard (fun _ ↦ κUE) δ) + onesMulTranspose β) := by
  rfl

/-- Component evaluation of `powerFixedPointMatrix` applied to $\mathbf{p}$. -/
theorem powerFixedPointMatrix_mulVec_apply {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β p : k → ℝ) (j : k) :
    (powerFixedPointMatrix κUE M pmax η δ β *ᵥ p) j =
      (η j * (1 / δ j)) *
        (κUE * δ j * p j + (1 / ((M : ℝ) * pmax)) * ∑ i : k, β i * p i) := by
  rw [powerFixedPointMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
    Pi.smul_apply, onesMulTranspose_mulVec, smul_eq_mul]
  simp [vecHadamard_apply, uVec_apply]

/-- Component evaluation of `powerFixedPointMatrixUnitBudget` applied to $\mathbf{p}$. -/
theorem powerFixedPointMatrixUnitBudget_mulVec_apply {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (η δ β p : k → ℝ) (j : k) :
    (powerFixedPointMatrixUnitBudget κUE η δ β *ᵥ p) j =
      (η j * (1 / δ j)) * (κUE * δ j * p j + ∑ i : k, β i * p i) := by
  rw [powerFixedPointMatrixUnitBudget_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, onesMulTranspose_mulVec]
  simp [vecHadamard_apply, uVec_apply]

/-- Scalar equivalence helper for a single user's equalized DE weighted SINR condition. -/
private theorem deWeightedSINR_eq_tau_iff {κUE ηj pj δj τstar : ℝ}
    (hη : 0 < ηj) (hδ : 0 < δj) (hτ : 0 < τstar) :
    (pj * (δj / (1 + κUE * pj * δj))) / ηj = τstar ↔
      (1 / τstar) * pj = (ηj * (1 / δj)) * (κUE * δj * pj + 1) := by
  have hη_ne : ηj ≠ 0 := hη.ne'
  have hδ_ne : δj ≠ 0 := hδ.ne'
  have hτ_ne : τstar ≠ 0 := hτ.ne'
  constructor
  · intro h
    have hdenom : 1 + κUE * pj * δj ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero, mul_zero, zero_div] at h
      exact hτ_ne h.symm
    have h1 : pj * δj = τstar * ηj * (1 + κUE * pj * δj) := by
      have h' : pj * (δj / (1 + κUE * pj * δj)) = τstar * ηj := (div_eq_iff hη_ne).mp h
      rw [← mul_div_assoc] at h'
      exact (div_eq_iff hdenom).mp h'
    calc
      (1 / τstar) * pj = (pj * δj) / (τstar * δj) := by field_simp
      _ = (τstar * ηj * (1 + κUE * pj * δj)) / (τstar * δj) := by rw [h1]
      _ = (ηj * (1 / δj)) * (κUE * δj * pj + 1) := by field_simp; ring
  · intro h
    have hdenom : 1 + κUE * pj * δj ≠ 0 := fun h0 ↦ by
      have h0' : κUE * δj * pj + 1 = 0 := by linear_combination h0
      rw [h0', mul_zero] at h
      have hpj : pj = 0 := (mul_eq_zero.mp h).resolve_left (one_div_ne_zero hτ_ne)
      rw [hpj] at h0
      norm_num at h0
    have h1 : pj * δj = τstar * ηj * (1 + κUE * pj * δj) := by
      have h' := congrArg (· * (τstar * δj)) h
      have hl : (1 / τstar) * pj * (τstar * δj) = pj * δj := by field_simp
      have hr : (ηj * (1 / δj)) * (κUE * δj * pj + 1) * (τstar * δj) =
          τstar * ηj * (1 + κUE * pj * δj) := by field_simp; ring
      linarith
    rw [div_eq_iff hη_ne, ← mul_div_assoc, div_eq_iff hdenom]
    linarith

/-- Necessary and sufficient fixed-point optimality characterization for the power allocation
vector $\mathbf{p}^\star$ under the active sum-power constraint
$\frac{1}{M}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p}^\star = p_{\max}$. -/
theorem proposition2_fixed_point_iff {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax τstar : ℝ) (η δ β pstar : k → ℝ)
    (hη : ∀ j : k, 0 < η j) (hδ : ∀ j : k, 0 < δ j) (hτ : 0 < τstar)
    (hMp : 0 < (M : ℝ) * pmax)
    (hbudget : (1 / (M : ℝ)) * (∑ i : k, β i * pstar i) = pmax) :
    (∀ j : k, deWeightedSINR κUE η pstar δ j = τstar) ↔
      (1 / τstar) • pstar = powerFixedPointMatrix κUE M pmax η δ β *ᵥ pstar := by
  have hM_ne : (M : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hMp; exact lt_irrefl 0 hMp
  have hsum : ∑ i : k, β i * pstar i = (M : ℝ) * pmax := by
    calc
      ∑ i : k, β i * pstar i = (M : ℝ) * ((1 / (M : ℝ)) * (∑ i : k, β i * pstar i)) := by
        field_simp
      _ = (M : ℝ) * pmax := by rw [hbudget]
  have hnorm : (1 / ((M : ℝ) * pmax)) * (∑ i : k, β i * pstar i) = 1 := by
    rw [hsum, one_div_mul_cancel hMp.ne']
  rw [funext_iff]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, powerFixedPointMatrix_mulVec_apply, hnorm]
    have hj := h j
    rw [deWeightedSINR_def, deSINR_def] at hj
    exact (deWeightedSINR_eq_tau_iff (hη j) (hδ j) hτ).mp hj
  · have hj := h j
    rw [Pi.smul_apply, smul_eq_mul, powerFixedPointMatrix_mulVec_apply, hnorm] at hj
    rw [deWeightedSINR_def, deSINR_def]
    exact (deWeightedSINR_eq_tau_iff (hη j) (hδ j) hτ).mpr hj

/-- Unit-budget specialization ($M p_{\max} = 1$) of `proposition2_fixed_point_iff`. -/
theorem proposition2_fixed_point_unit_budget_iff {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax τstar : ℝ) (η δ β pstar : k → ℝ)
    (hη : ∀ j : k, 0 < η j) (hδ : ∀ j : k, 0 < δ j) (hτ : 0 < τstar)
    (hunit : (M : ℝ) * pmax = 1)
    (hbudget : (1 / (M : ℝ)) * (∑ i : k, β i * pstar i) = pmax) :
    (∀ j : k, deWeightedSINR κUE η pstar δ j = τstar) ↔
      (1 / τstar) • pstar = powerFixedPointMatrixUnitBudget κUE η δ β *ᵥ pstar := by
  have hMp : 0 < (M : ℝ) * pmax := by rw [hunit]; exact zero_lt_one
  have hmat : powerFixedPointMatrix κUE M pmax η δ β =
      powerFixedPointMatrixUnitBudget κUE η δ β := by
    rw [powerFixedPointMatrix_def, powerFixedPointMatrixUnitBudget_def, hunit, div_one, one_smul]
  rw [proposition2_fixed_point_iff κUE M pmax τstar η δ β pstar hη hδ hτ hMp hbudget, hmat]

/-! ## Section 2: Closed-Form Power, Fixed-Point Contraction, and Global Max-Min Optimality -/

/-- Unique closed-form positive power allocation $p_j^\star(\tau) =
\frac{\tau \eta_j}{\delta_j (1 - \kappa_{\mathrm{UE}} \tau \eta_j)}$ achieving weighted DE SINR
$\bar{\gamma}_j / \eta_j = \tau$ for fixed $\delta_j > 0$. -/
noncomputable def optimalPowerClosedForm {k : Type*} (κUE τ : ℝ) (η δ : k → ℝ) (j : k) : ℝ :=
  (τ * η j) / (δ j * (1 - κUE * τ * η j))

/-- Definitional unfolding of `optimalPowerClosedForm`. -/
theorem optimalPowerClosedForm_def {k : Type*} (κUE τ : ℝ) (η δ : k → ℝ) (j : k) :
    optimalPowerClosedForm κUE τ η δ j = (τ * η j) / (δ j * (1 - κUE * τ * η j)) := by
  rfl

/-- Strict positivity of `optimalPowerClosedForm` when $\tau, \eta_j, \delta_j > 0$ and
$\kappa_{\mathrm{UE}} \tau \eta_j < 1$. -/
theorem optimalPowerClosedForm_pos {k : Type*} {κUE τ : ℝ} {η δ : k → ℝ} {j : k}
    (hτ : 0 < τ) (hη : 0 < η j) (hδ : 0 < δ j) (hκ : κUE * τ * η j < 1) :
    0 < optimalPowerClosedForm κUE τ η δ j := by
  rw [optimalPowerClosedForm_def]
  exact div_pos (mul_pos hτ hη) (mul_pos hδ (sub_pos.mpr hκ))

/-- `optimalPowerClosedForm` achieves deterministic equivalent weighted SINR equal to $\tau$. -/
theorem deWeightedSINR_optimalPowerClosedForm {k : Type*} {κUE τ : ℝ} {η δ : k → ℝ} {j : k}
    (hη : 0 < η j) (hδ : 0 < δ j) (hκ : κUE * τ * η j < 1) :
    deWeightedSINR κUE η (optimalPowerClosedForm κUE τ η δ) δ j = τ := by
  have hη_ne : η j ≠ 0 := hη.ne'
  have hδ_ne : δ j ≠ 0 := hδ.ne'
  have hsub_ne : 1 - κUE * τ * η j ≠ 0 := (sub_pos.mpr hκ).ne'
  have hsub_ne' : 1 - τ * η j * κUE ≠ 0 := by
    have hpos : 0 < 1 - κUE * τ * η j := sub_pos.mpr hκ
    linarith
  rw [deWeightedSINR_def, deSINR_def, optimalPowerClosedForm_def]
  have hdenom : 1 + κUE * (τ * η j / (δ j * (1 - κUE * τ * η j))) * δ j =
      1 / (1 - κUE * τ * η j) := by
    field_simp
    ring
  rw [hdenom]
  field_simp

/-- Single-step fixed-$\tau$ affine power update operator
$T_\tau(\mathbf{p})_j = \tau (\boldsymbol{\eta} \circ \mathbf{u} \circ
(\kappa_{\mathrm{UE}}\boldsymbol{\delta} \circ \mathbf{p} + \mathbf{1}))_j$. -/
noncomputable def powerFixedPointIterStep {k : Type*} (κUE τ : ℝ) (η δ p : k → ℝ) : k → ℝ :=
  fun j ↦ τ * vecHadamard η (vecHadamard (uVec δ)
    (vecHadamard (vecHadamard (fun _ ↦ κUE) δ) p + onesVec)) j

/-- Definitional unfolding of `powerFixedPointIterStep`. -/
theorem powerFixedPointIterStep_def {k : Type*} (κUE τ : ℝ) (η δ p : k → ℝ) :
    powerFixedPointIterStep κUE τ η δ p =
      fun j ↦ τ * vecHadamard η (vecHadamard (uVec δ)
        (vecHadamard (vecHadamard (fun _ ↦ κUE) δ) p + onesVec)) j := by
  rfl

/-- Simplified component formula for `powerFixedPointIterStep` when $\delta_j \neq 0$:
$T_\tau(\mathbf{p})_j = \tau \eta_j (\kappa_{\mathrm{UE}} p_j + 1/\delta_j)$. -/
theorem powerFixedPointIterStep_apply {k : Type*} (κUE τ : ℝ) (η δ p : k → ℝ) (j : k)
    (hδ : δ j ≠ 0) :
    powerFixedPointIterStep κUE τ η δ p j = τ * η j * (κUE * p j + 1 / δ j) := by
  rw [powerFixedPointIterStep_def]
  dsimp only
  rw [proposition2_hadamard_denom_apply]
  field_simp

/-- `optimalPowerClosedForm` is a fixed point of `powerFixedPointIterStep`. -/
theorem powerFixedPointIterStep_optimalPowerClosedForm {k : Type*} {κUE τ : ℝ} {η δ : k → ℝ}
    {j : k} (hδ : δ j ≠ 0) (hκ : κUE * τ * η j < 1) :
    powerFixedPointIterStep κUE τ η δ (optimalPowerClosedForm κUE τ η δ) j =
      optimalPowerClosedForm κUE τ η δ j := by
  have hsub_ne : 1 - κUE * τ * η j ≠ 0 := (sub_pos.mpr hκ).ne'
  have hsub_ne' : 1 - τ * η j * κUE ≠ 0 := by
    have hpos : 0 < 1 - κUE * τ * η j := sub_pos.mpr hκ
    linarith
  rw [powerFixedPointIterStep_apply κUE τ η δ _ j hδ, optimalPowerClosedForm_def]
  field_simp
  ring

/-- Geometric convergence of the fixed-$\tau$ affine power iteration:
$|p^{(t)}_j - p^\star_j| = (\kappa_{\mathrm{UE}} \tau \eta_j)^t |p^{(0)}_j - p^\star_j|$. -/
theorem proposition2_fixed_point_iter_geometric_convergence {k : Type*}
    {κUE τ : ℝ} (η δ : k → ℝ) (p : ℕ → k → ℝ) (pstar : k → ℝ) (j : k)
    (hδ : δ j ≠ 0) (hρ_nonneg : 0 ≤ κUE * τ * η j)
    (hiter : ∀ t : ℕ, p (t + 1) = powerFixedPointIterStep κUE τ η δ (p t))
    (hfix : pstar = powerFixedPointIterStep κUE τ η δ pstar) (t : ℕ) :
    |p t j - pstar j| = (κUE * τ * η j) ^ t * |p 0 j - pstar j| := by
  have hdiff : ∀ n : ℕ, p n j - pstar j = (κUE * τ * η j) ^ n * (p 0 j - pstar j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep_n : p (n + 1) j = τ * η j * (κUE * p n j + 1 / δ j) := by
        rw [hiter n, powerFixedPointIterStep_apply κUE τ η δ (p n) j hδ]
      have hstep_star : pstar j = τ * η j * (κUE * pstar j + 1 / δ j) := by
        conv_lhs => rw [hfix]
        exact powerFixedPointIterStep_apply κUE τ η δ pstar j hδ
      calc
        p (n + 1) j - pstar j =
            τ * η j * (κUE * p n j + 1 / δ j) - τ * η j * (κUE * pstar j + 1 / δ j) :=
          congr_arg₂ Sub.sub hstep_n hstep_star
        _ = (κUE * τ * η j) * (p n j - pstar j) := by ring
        _ = (κUE * τ * η j) * ((κUE * τ * η j) ^ n * (p 0 j - pstar j)) := by rw [ih]
        _ = (κUE * τ * η j) ^ (n + 1) * (p 0 j - pstar j) := by rw [pow_succ']; ring
  rw [hdiff t, abs_mul, abs_of_nonneg (pow_nonneg hρ_nonneg t)]

/-- Exact algebraic difference identity for single-user `deWeightedSINR` as a function of power. -/
private theorem deWeightedSINR_sub_eq {κUE ηj δj x₁ x₂ : ℝ}
    (hκ : 0 ≤ κUE) (hη : 0 < ηj) (hδ : 0 < δj) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₂ * (δj / (1 + κUE * x₂ * δj))) / ηj - (x₁ * (δj / (1 + κUE * x₁ * δj))) / ηj =
      (δj / ηj) * ((x₂ - x₁) / ((1 + κUE * x₂ * δj) * (1 + κUE * x₁ * δj))) := by
  have hd1 : 0 < 1 + κUE * x₁ * δj := by positivity
  have hd2 : 0 < 1 + κUE * x₂ * δj := by positivity
  have hη' : ηj ≠ 0 := hη.ne'
  have hd1' : 1 + κUE * x₁ * δj ≠ 0 := hd1.ne'
  have hd2' : 1 + κUE * x₂ * δj ≠ 0 := hd2.ne'
  field_simp
  ring

/-- Strict monotonicity of single-user `deWeightedSINR` in positive power `x`. -/
private theorem deWeightedSINR_le_iff {κUE ηj δj x₁ x₂ : ℝ}
    (hκ : 0 ≤ κUE) (hη : 0 < ηj) (hδ : 0 < δj) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₁ * (δj / (1 + κUE * x₁ * δj))) / ηj ≤ (x₂ * (δj / (1 + κUE * x₂ * δj))) / ηj ↔
      x₁ ≤ x₂ := by
  have hc : 0 < δj / ηj := div_pos hδ hη
  have hd : 0 < (1 + κUE * x₂ * δj) * (1 + κUE * x₁ * δj) := by positivity
  rw [← sub_nonneg, deWeightedSINR_sub_eq hκ hη hδ hx₁ hx₂, mul_nonneg_iff_of_pos_left hc,
    div_nonneg_iff, sub_nonneg]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact h
    · exact absurd h (not_le.mpr hd)
  · intro h; exact Or.inl ⟨h, hd.le⟩

/-- Strict-inequality monotonicity of single-user `deWeightedSINR` in positive power `x`. -/
private theorem deWeightedSINR_lt_iff {κUE ηj δj x₁ x₂ : ℝ}
    (hκ : 0 ≤ κUE) (hη : 0 < ηj) (hδ : 0 < δj) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₁ * (δj / (1 + κUE * x₁ * δj))) / ηj < (x₂ * (δj / (1 + κUE * x₂ * δj))) / ηj ↔
      x₁ < x₂ := by
  rw [lt_iff_le_not_ge, deWeightedSINR_le_iff hκ hη hδ hx₁ hx₂,
    deWeightedSINR_le_iff hκ hη hδ hx₂ hx₁, ← lt_iff_le_not_ge]

/-- Fixed-$\boldsymbol{\delta}$ existence, uniqueness, fixed-point characterization, and global
max-min optimality of $(\bar{\tau}^\star, \mathbf{p}^\star)$ in Proposition 2 (treating
$\boldsymbol{\delta}$ as fixed): over all strictly positive power vectors satisfying
$\frac{1}{M}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p} \le p_{\max}$, the unique solution
$(\bar{\tau}^\star, \mathbf{p}^\star)$ saturates the sum-power budget, equalizes weighted DE
SINRs to $\bar{\tau}^\star$, satisfies the fixed-point equation, and uniquely maximizes
$\min_j \bar{\gamma}_j / \eta_j$. -/
theorem proposition2_existsUnique_optimal_power_fixedDelta
    {k : Type*} [Fintype k] [Nonempty k] [DecidableEq k]
    {κUE : ℝ} (hκ : 0 ≤ κUE) {M : ℕ} (hM : 1 ≤ M) {pmax : ℝ} (hpmax : 0 < pmax)
    {η δ β : k → ℝ} (hη : ∀ j, 0 < η j) (hδ : ∀ j, 0 < δ j) (hβ : ∀ j, 0 < β j) :
    ∃ τstar : ℝ, ∃ pstar : k → ℝ,
      0 < τstar ∧
      (∀ j, 0 < pstar j) ∧
      (1 / (M : ℝ)) * (∑ i : k, β i * pstar i) = pmax ∧
      (∀ j, deWeightedSINR κUE η pstar δ j = τstar) ∧
      (1 / τstar) • pstar = powerFixedPointMatrix κUE M pmax η δ β *ᵥ pstar ∧
      (∀ p : k → ℝ, (∀ j, 0 < p j) → (1 / (M : ℝ)) * (∑ i : k, β i * p i) ≤ pmax →
        minWeightedSINR η (deSINR κUE p δ) ≤ τstar ∧
          (minWeightedSINR η (deSINR κUE p δ) = τstar ↔ p = pstar)) ∧
      (∀ τ' : ℝ, ∀ p' : k → ℝ, 0 < τ' → (∀ j, 0 < p' j) →
        (1 / (M : ℝ)) * (∑ i : k, β i * p' i) = pmax →
        (∀ j, deWeightedSINR κUE η p' δ j = τ') →
        τ' = τstar ∧ p' = pstar) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hMp : 0 < (M : ℝ) * pmax := mul_pos hMpos hpmax
  -- Step 1: Existence of τstar > 0 with κUE * τstar * η j < 1 and budget equality via secular eq.
  have hexists_τ : ∃ τstar : ℝ, 0 < τstar ∧ (∀ j, κUE * τstar * η j < 1) ∧
      (1 / (M : ℝ)) * (∑ j : k, β j * optimalPowerClosedForm κUE τstar η δ j) = pmax := by
    by_cases hκ0 : κUE = 0
    · subst hκ0
      let S : ℝ := (1 / (M : ℝ)) * ∑ j : k, β j * (η j / δ j)
      have hSpos : 0 < S := mul_pos (one_div_pos.mpr hMpos)
        (Finset.sum_pos (fun j _ ↦ mul_pos (hβ j) (div_pos (hη j) (hδ j))) Finset.univ_nonempty)
      refine ⟨pmax / S, div_pos hpmax hSpos, fun j ↦ by norm_num, ?_⟩
      have hterm : ∀ j : k, β j * optimalPowerClosedForm 0 (pmax / S) η δ j =
          (pmax / S) * (β j * (η j / δ j)) := fun j ↦ by
        rw [optimalPowerClosedForm_def]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      calc
        (1 / (M : ℝ)) * ((pmax / S) * ∑ j : k, β j * (η j / δ j)) =
            (pmax / S) * S := by dsimp only [S]; ring
        _ = pmax := div_mul_cancel₀ pmax hSpos.ne'
    · have hκpos : 0 < κUE := lt_of_le_of_ne hκ (Ne.symm hκ0)
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty η
      have hηmax : ∀ j : k, η j ≤ η j₀ := fun j ↦
        (Finset.le_sup' η (Finset.mem_univ j)).trans_eq hj₀
      let A : ℝ := pmax * (M : ℝ) * δ j₀
      let B : ℝ := β j₀ * η j₀
      let D : ℝ := κUE * η j₀
      have hA : 0 < A := mul_pos (mul_pos hpmax hMpos) (hδ j₀)
      have hB : 0 < B := mul_pos (hβ j₀) (hη j₀)
      have hD : 0 < D := mul_pos hκpos (hη j₀)
      have hBAD : 0 < B + A * D := add_pos hB (mul_pos hA hD)
      let b : ℝ := A / (B + A * D)
      have hb_pos : 0 < b := div_pos hA hBAD
      have hDb_lt : D * b < 1 := by
        dsimp only [b]
        rw [mul_div_assoc', div_lt_one hBAD]
        linarith
      have hκ_le : ∀ τ ∈ Set.Icc (0 : ℝ) b, ∀ j : k, κUE * τ * η j < 1 := fun τ hτ j ↦ by
        calc
          κUE * τ * η j ≤ κUE * b * η j₀ := by
            have h1 : κUE * τ ≤ κUE * b := mul_le_mul_of_nonneg_left hτ.2 hκ
            have h2 : κUE * τ * η j ≤ κUE * b * η j := mul_le_mul_of_nonneg_right h1 (hη j).le
            have h3 : κUE * b * η j ≤ κUE * b * η j₀ :=
              mul_le_mul_of_nonneg_left (hηmax j) (mul_nonneg hκ hb_pos.le)
            exact h2.trans h3
          _ = D * b := by dsimp only [D]; ring
          _ < 1 := hDb_lt
      let g : ℝ → ℝ := fun τ ↦ (1 / (M : ℝ)) * ∑ j : k, β j * optimalPowerClosedForm κUE τ η δ j
      have hg_term_cont : ∀ j : k,
          ContinuousOn (fun τ : ℝ ↦ β j * optimalPowerClosedForm κUE τ η δ j) (Set.Icc 0 b) := by
        intro j
        refine continuousOn_const.mul ?_
        have hnum : ContinuousOn (fun τ : ℝ ↦ τ * η j) (Set.Icc 0 b) :=
          continuousOn_id.mul continuousOn_const
        have hden : ContinuousOn (fun τ : ℝ ↦ δ j * (1 - κUE * τ * η j)) (Set.Icc 0 b) :=
          continuousOn_const.mul (continuousOn_const.sub
            ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
        refine hnum.div hden fun τ hτ ↦ ?_
        exact (mul_pos (hδ j) (sub_pos.mpr (hκ_le τ hτ j))).ne'
      have hg_sum_cont : ∀ s : Finset k,
          ContinuousOn (fun τ : ℝ ↦ ∑ j ∈ s, β j * optimalPowerClosedForm κUE τ η δ j)
            (Set.Icc 0 b) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert j s hj ih =>
          have heq : (fun τ : ℝ ↦ ∑ i ∈ insert j s, β i * optimalPowerClosedForm κUE τ η δ i) =
              fun τ : ℝ ↦ β j * optimalPowerClosedForm κUE τ η δ j +
                ∑ i ∈ s, β i * optimalPowerClosedForm κUE τ η δ i := by
            funext τ; exact Finset.sum_insert hj
          rw [heq]
          exact (hg_term_cont j).add ih
      have hg_cont : ContinuousOn g (Set.Icc 0 b) :=
        continuousOn_const.mul (hg_sum_cont Finset.univ)
      have hg0 : g 0 = 0 := by
        simp [g, optimalPowerClosedForm_def]
      have hgb_term : (1 / (M : ℝ)) * (β j₀ * optimalPowerClosedForm κUE b η δ j₀) = pmax := by
        have hsub : 1 - κUE * b * η j₀ = B / (B + A * D) := by
          have h1 : κUE * b * η j₀ = (A * D) / (B + A * D) := by
            dsimp only [b, D]; ring
          rw [h1, eq_div_iff hBAD.ne', sub_mul, one_mul, div_mul_cancel₀ _ hBAD.ne']
          ring
        have hfrac : optimalPowerClosedForm κUE b η δ j₀ = (M : ℝ) * pmax / β j₀ := by
          rw [optimalPowerClosedForm_def, hsub,
            div_eq_iff (mul_pos (hδ j₀) (div_pos hB hBAD)).ne']
          have h1 : (M : ℝ) * pmax / β j₀ * (δ j₀ * (B / (B + A * D))) =
              ((M : ℝ) * pmax * δ j₀) * (η j₀ / (B + A * D)) := by
            have hβ' : β j₀ ≠ 0 := (hβ j₀).ne'
            dsimp only [B]; field_simp
          rw [h1]
          dsimp only [b, A]; ring
        rw [hfrac]
        have hM' : (M : ℝ) ≠ 0 := hMpos.ne'
        have hβ' : β j₀ ≠ 0 := (hβ j₀).ne'
        field_simp
      have hgb : pmax ≤ g b := by
        rw [← hgb_term]
        refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hMpos.le)
        exact Finset.single_le_sum (fun j _ ↦
          mul_nonneg (hβ j).le (optimalPowerClosedForm_pos hb_pos (hη j) (hδ j)
            (hκ_le b ⟨hb_pos.le, le_rfl⟩ j)).le) (Finset.mem_univ j₀)
      obtain ⟨τstar, hτmem, hτeq⟩ := intermediate_value_Icc hb_pos.le hg_cont
        ⟨by rw [hg0]; exact hpmax.le, hgb⟩
      have hτpos : 0 < τstar := lt_of_le_of_ne hτmem.1 fun h0 ↦ by
        rw [← h0, hg0] at hτeq
        exact hpmax.ne hτeq
      exact ⟨τstar, hτpos, hκ_le τstar hτmem, hτeq⟩
  -- Step 2: Construct pstar and derive fixed-point, global optimality, and uniqueness.
  obtain ⟨τstar, hτpos, hκτ, hbudget⟩ := hexists_τ
  let pstar : k → ℝ := optimalPowerClosedForm κUE τstar η δ
  have hpstar_pos : ∀ j, 0 < pstar j := fun j ↦
    optimalPowerClosedForm_pos hτpos (hη j) (hδ j) (hκτ j)
  have hsinr : ∀ j, deWeightedSINR κUE η pstar δ j = τstar := fun j ↦
    deWeightedSINR_optimalPowerClosedForm (hη j) (hδ j) (hκτ j)
  have hfp : (1 / τstar) • pstar = powerFixedPointMatrix κUE M pmax η δ β *ᵥ pstar :=
    (proposition2_fixed_point_iff κUE M pmax τstar η δ β pstar hη hδ hτpos hMp hbudget).mp hsinr
  have hglob : ∀ p : k → ℝ, (∀ j, 0 < p j) → (1 / (M : ℝ)) * (∑ i : k, β i * p i) ≤ pmax →
      minWeightedSINR η (deSINR κUE p δ) ≤ τstar ∧
        (minWeightedSINR η (deSINR κUE p δ) = τstar ↔ p = pstar) := by
    intro p hp_pos hp_bud
    have hle : minWeightedSINR η (deSINR κUE p δ) ≤ τstar := by
      by_contra hlt
      push Not at hlt
      have hpgt : ∀ j : k, pstar j < p j := fun j ↦ by
        have hmin_le : minWeightedSINR η (deSINR κUE p δ) ≤ deWeightedSINR κUE η p δ j := by
          rw [minWeightedSINR_def, ← weightedSINR_deSINR]
          exact Finset.inf'_le _ (Finset.mem_univ j)
        have hstrict : deWeightedSINR κUE η pstar δ j < deWeightedSINR κUE η p δ j :=
          (hsinr j).symm ▸ hlt.trans_le hmin_le
        rw [deWeightedSINR_def, deSINR_def, deWeightedSINR_def, deSINR_def] at hstrict
        exact (deWeightedSINR_lt_iff hκ (hη j) (hδ j) (hpstar_pos j) (hp_pos j)).mp hstrict
      have hsum_lt : ∑ i : k, β i * pstar i < ∑ i : k, β i * p i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          mul_lt_mul_of_pos_left (hpgt i) (hβ i)
      have hbud_lt : pmax < (1 / (M : ℝ)) * (∑ i : k, β i * p i) := by
        rw [← hbudget]
        exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hMpos)
      linarith
    refine ⟨hle, ⟨fun heq ↦ ?_, fun hpeq ↦ ?_⟩⟩
    · have hple : ∀ j : k, pstar j ≤ p j := fun j ↦ by
        have hmin_le : τstar ≤ deWeightedSINR κUE η p δ j := by
          rw [← heq, minWeightedSINR_def, ← weightedSINR_deSINR]
          exact Finset.inf'_le _ (Finset.mem_univ j)
        rw [← hsinr j, deWeightedSINR_def, deSINR_def, deWeightedSINR_def, deSINR_def] at hmin_le
        exact (deWeightedSINR_le_iff hκ (hη j) (hδ j) (hpstar_pos j) (hp_pos j)).mp hmin_le
      by_contra hne
      have hex : ∃ j₀ : k, pstar j₀ < p j₀ := by
        by_contra hall
        push Not at hall
        exact hne (funext fun j ↦ le_antisymm (hall j) (hple j))
      obtain ⟨j₀, hj₀⟩ := hex
      have hsum_lt : ∑ i : k, β i * pstar i < ∑ i : k, β i * p i :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hple i) (hβ i).le)
          ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left hj₀ (hβ j₀)⟩
      have hbud_lt : pmax < (1 / (M : ℝ)) * (∑ i : k, β i * p i) := by
        rw [← hbudget]
        exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hMpos)
      linarith
    · rw [hpeq]
      exact (equalized_weightedSINR_characterization hη τstar fun j ↦ by
        rw [weightedSINR_deSINR]; exact hsinr j).1
  have huniq : ∀ τ' : ℝ, ∀ p' : k → ℝ, 0 < τ' → (∀ j, 0 < p' j) →
      (1 / (M : ℝ)) * (∑ i : k, β i * p' i) = pmax →
      (∀ j, deWeightedSINR κUE η p' δ j = τ') → τ' = τstar ∧ p' = pstar := by
    intro τ' p' _ hp'_pos hp'_bud hp'_sinr
    have hmin' : minWeightedSINR η (deSINR κUE p' δ) = τ' :=
      (equalized_weightedSINR_characterization hη τ' fun j ↦ by
        rw [weightedSINR_deSINR]; exact hp'_sinr j).1
    have hτ'_le : τ' ≤ τstar := hmin' ▸ (hglob p' hp'_pos hp'_bud.le).1
    have hτ'_ge : τstar ≤ τ' := by
      by_contra hlt
      push Not at hlt
      have hplt : ∀ j : k, p' j < pstar j := fun j ↦ by
        have hstrict : deWeightedSINR κUE η p' δ j < deWeightedSINR κUE η pstar δ j := by
          rw [hp'_sinr j, hsinr j]; exact hlt
        rw [deWeightedSINR_def, deSINR_def, deWeightedSINR_def, deSINR_def] at hstrict
        exact (deWeightedSINR_lt_iff hκ (hη j) (hδ j) (hp'_pos j) (hpstar_pos j)).mp hstrict
      have hsum_lt : ∑ i : k, β i * p' i < ∑ i : k, β i * pstar i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          mul_lt_mul_of_pos_left (hplt i) (hβ i)
      have hbud_lt : (1 / (M : ℝ)) * (∑ i : k, β i * p' i) < pmax := by
        rw [← hbudget]
        exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hMpos)
      linarith
    have hτeq : τ' = τstar := le_antisymm hτ'_le hτ'_ge
    exact ⟨hτeq, (hglob p' hp'_pos hp'_bud.le).2.mp (hmin'.trans hτeq)⟩
  exact ⟨τstar, pstar, hτpos, hpstar_pos, hbudget, hsinr, hfp, hglob, huniq⟩

/-- Source discrepancy counterexample for the unnormalized sum-power budget in Proposition 2:
on an explicit $M = 2$-antenna, $K = 2$-user system with $p_{\max} = 1$ ($M p_{\max} = 2 \neq 1$),
the active power constraint and equalized weighted DE SINR condition hold, and the
budget-normalized fixed-point equation holds, whereas the unnormalized equation fails. -/
theorem errata_proposition2_unnormalized_budget_counterexample :
    let M : ℕ := 2
    let pmax : ℝ := 1
    let κUE : ℝ := 0
    let τstar : ℝ := 1
    let η : Fin 2 → ℝ := fun _ ↦ 1
    let δ : Fin 2 → ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let pstar : Fin 2 → ℝ := fun _ ↦ 1
    (∀ j : Fin 2, 0 < η j) ∧
      (∀ j : Fin 2, 0 < δ j) ∧
      (∀ j : Fin 2, 0 < β j) ∧
      (∀ j : Fin 2, 0 < pstar j) ∧
      (1 / (M : ℝ)) * (∑ i : Fin 2, β i * pstar i) = pmax ∧
      (∀ j : Fin 2, deWeightedSINR κUE η pstar δ j = τstar) ∧
      (1 / τstar) • pstar = powerFixedPointMatrix κUE M pmax η δ β *ᵥ pstar ∧
      (1 / τstar) • pstar ≠ powerFixedPointMatrixUnitBudget κUE η δ β *ᵥ pstar := by
  dsimp only
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, by simp, fun j ↦ by simp [deWeightedSINR_def, deSINR_def], ?_, ?_⟩
  · ext j
    rw [Pi.smul_apply, smul_eq_mul, powerFixedPointMatrix_mulVec_apply]
    simp
  · intro hEq
    have h0 := congr_fun hEq 0
    rw [Pi.smul_apply, smul_eq_mul, powerFixedPointMatrixUnitBudget_mulVec_apply] at h0
    simp at h0

/-! ## Section 3: Normalized Perron–Frobenius Power Iteration Convergence -/

/-- Every entry of `powerFixedPointMatrix` is strictly positive under standard positivity
assumptions. -/
theorem powerFixedPointMatrix_pos {k : Type*} [Fintype k] [DecidableEq k]
    {κUE : ℝ} (hκ : 0 ≤ κUE) {M : ℕ} (hM : 1 ≤ M) {pmax : ℝ} (hpmax : 0 < pmax)
    {η δ β : k → ℝ} (hη : ∀ j, 0 < η j) (hδ : ∀ j, 0 < δ j) (hβ : ∀ j, 0 < β j) (i j : k) :
    0 < powerFixedPointMatrix κUE M pmax η δ β i j := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  rw [powerFixedPointMatrix_apply]
  have h1 : 0 < η i * (1 / δ i) := mul_pos (hη i) (one_div_pos.mpr (hδ i))
  have h2 : 0 ≤ if i = j then κUE * δ i else 0 := by
    split_ifs
    · exact mul_nonneg hκ (hδ i).le
    · exact le_rfl
  have h3 : 0 < (1 / ((M : ℝ) * pmax)) * β j :=
    mul_pos (one_div_pos.mpr (mul_pos hMpos hpmax)) (hβ j)
  exact mul_pos h1 (add_pos_of_nonneg_of_pos h2 h3)

/-- `powerFixedPointMatrix` is primitive (`Matrix.IsPrimitive`) because all its entries are
strictly positive. -/
theorem powerFixedPointMatrix_isPrimitive {k : Type*} [Fintype k] [DecidableEq k]
    {κUE : ℝ} (hκ : 0 ≤ κUE) {M : ℕ} (hM : 1 ≤ M) {pmax : ℝ} (hpmax : 0 < pmax)
    {η δ β : k → ℝ} (hη : ∀ j, 0 < η j) (hδ : ∀ j, 0 < δ j) (hβ : ∀ j, 0 < β j) :
    (powerFixedPointMatrix κUE M pmax η δ β).IsPrimitive := by
  have hpos := powerFixedPointMatrix_pos hκ hM hpmax hη hδ hβ
  exact ⟨fun i j ↦ (hpos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hpos i j⟩

/-- Rayleigh-budget estimate of $\bar{\tau}^\star$ computed at each step of the normalized power
iteration without prior knowledge of $\bar{\tau}^\star$:
$\hat{\tau}(\mathbf{p}) =
\frac{M p_{\max}}{\boldsymbol{\beta}^{\mathsf{T}}(\mathbf{A}\mathbf{p})}$. -/
noncomputable def normalizedPowerIterTauEst {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β p : k → ℝ) : ℝ :=
  ((M : ℝ) * pmax) / (∑ i : k, β i * (powerFixedPointMatrix κUE M pmax η δ β *ᵥ p) i)

/-- Definitional unfolding of `normalizedPowerIterTauEst`. -/
theorem normalizedPowerIterTauEst_def {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β p : k → ℝ) :
    normalizedPowerIterTauEst κUE M pmax η δ β p =
      ((M : ℝ) * pmax) / (∑ i : k, β i * (powerFixedPointMatrix κUE M pmax η δ β *ᵥ p) i) := by
  rfl

/-- Budget-normalized Perron–Frobenius power iteration step (which does not require knowing
$\bar{\tau}^\star$ in advance):
$\mathbf{p}^{(t+1)} = \frac{M p_{\max}}{\boldsymbol{\beta}^{\mathsf{T}}(\mathbf{A}\mathbf{p}^{(t)})}
(\mathbf{A}\mathbf{p}^{(t)})$. -/
noncomputable def normalizedPowerIterStep {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β p : k → ℝ) : k → ℝ :=
  (((M : ℝ) * pmax) / (∑ i : k, β i * (powerFixedPointMatrix κUE M pmax η δ β *ᵥ p) i)) •
    (powerFixedPointMatrix κUE M pmax η δ β *ᵥ p)

/-- Definitional unfolding of `normalizedPowerIterStep`. -/
theorem normalizedPowerIterStep_def {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β p : k → ℝ) :
    normalizedPowerIterStep κUE M pmax η δ β p =
      (((M : ℝ) * pmax) / (∑ i : k, β i * (powerFixedPointMatrix κUE M pmax η δ β *ᵥ p) i)) •
        (powerFixedPointMatrix κUE M pmax η δ β *ᵥ p) := by
  rfl

/-- `normalizedPowerIterStep` scales `A *ᵥ p` by `normalizedPowerIterTauEst`. -/
theorem normalizedPowerIterStep_eq_tauEst_smul {k : Type*} [Fintype k] [DecidableEq k]
    (κUE : ℝ) (M : ℕ) (pmax : ℝ) (η δ β p : k → ℝ) :
    normalizedPowerIterStep κUE M pmax η δ β p =
      normalizedPowerIterTauEst κUE M pmax η δ β p •
        (powerFixedPointMatrix κUE M pmax η δ β *ᵥ p) := by
  rfl

private lemma map_ofReal_pow_eq {k : Type*} [Fintype k] [DecidableEq k] (B : Matrix k k ℝ)
    (t : ℕ) : (B.map Complex.ofReal) ^ t = (B ^ t).map Complex.ofReal := by
  induction t with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ t ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma linfty_opNorm_real_eq_map_ofReal {k : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix k k ℝ) :
    (let _ : NormedRing (Matrix k k ℝ) := Matrix.linftyOpNormedRing
     ‖B‖) =
      (let _ : NormedRing (Matrix k k ℂ) := Matrix.linftyOpNormedRing
       ‖B.map Complex.ofReal‖) := by
  let _ : NormedRing (Matrix k k ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedRing (Matrix k k ℂ) := Matrix.linftyOpNormedRing
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext
  simp [coe_nnNorm]

private lemma positive_perronProjection_exp_bound {k : Type*} [Fintype k] [Nonempty k]
    [DecidableEq k] {A : Matrix k k ℝ} (hApos : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v : k → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    ∃ w' : k → ℝ, (∀ i, 0 < w' i) ∧ Aᵀ *ᵥ w' = r • w' ∧ w' ⬝ᵥ v = 1 ∧
      ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
        ∀ t ≥ 1, ∀ i j, |((r⁻¹ • A) ^ t) i j - vecMulVec v w' i j| ≤ C * ρ ^ t := by
  have hAposT : ∀ i j, 0 < Aᵀ i j := fun i j ↦ hApos j i
  obtain ⟨r', _, w, hw, hAw⟩ := Matrix.exists_mulVec_eq_smul_of_pos hAposT
  have hwp_pos : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hv i)) Finset.univ_nonempty
  have hr'_eq : r' = r := by
    have h1 : w ⬝ᵥ (A *ᵥ v) = r * (w ⬝ᵥ v) := by
      rw [hAv, dotProduct_smul, smul_eq_mul]
    have h2 : w ⬝ᵥ (A *ᵥ v) = r' * (w ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hAw, smul_dotProduct, smul_eq_mul]
    exact mul_right_cancel₀ hwp_pos.ne' (h2.symm.trans h1)
  let w' : k → ℝ := (w ⬝ᵥ v)⁻¹ • w
  have hw' : ∀ i, 0 < w' i := fun i ↦ mul_pos (inv_pos.mpr hwp_pos) (hw i)
  have hAw' : Aᵀ *ᵥ w' = r • w' := by
    dsimp only [w']
    rw [Matrix.mulVec_smul, hAw, hr'_eq, smul_comm]
  have hw'v : w' ⬝ᵥ v = 1 := by
    dsimp only [w']
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hwp_pos.ne']
  let P : Matrix k k ℝ := vecMulVec v w'
  let Q : Matrix k k ℝ := r⁻¹ • A - P
  have hPP : P * P = P := by
    dsimp only [P]
    rw [vecMulVec_mul_vecMulVec, hw'v, one_smul]
  have hQP : Q * P = 0 := by
    dsimp only [Q, P]
    rw [sub_mul, smul_mul_assoc, Matrix.mul_vecMulVec, hAv, vecMulVec_mul_vecMulVec, hw'v,
      one_smul, smul_vecMulVec, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, sub_self]
  have hPQ : P * Q = 0 := by
    dsimp only [Q, P]
    have hw'A : w' ᵥ* A = r • w' := by
      simpa only [← mulVec_transpose] using hAw'
    rw [mul_sub, mul_smul_comm, vecMulVec_mul, hw'A, vecMulVec_mul_vecMulVec, hw'v, one_smul,
      vecMulVec_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, sub_self]
  have hpow_decomp : ∀ t ≥ 1, (r⁻¹ • A) ^ t = P + Q ^ t := by
    intro t ht
    have hdecomp : r⁻¹ • A = P + Q := (add_sub_cancel P (r⁻¹ • A)).symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    rw [add_comm 1 m]
    induction m with
    | zero => rw [zero_add, pow_one, pow_one, hdecomp]
    | succ m ih =>
      have hpowQP : Q ^ (m + 1) * P = 0 := by
        rw [pow_succ, Matrix.mul_assoc, hQP, Matrix.mul_zero]
      rw [Nat.add_right_comm, pow_succ, ih, hdecomp, add_mul, mul_add, mul_add, hPP, hPQ, hpowQP,
        add_zero, zero_add, ← pow_succ]
  have hAprim : A.IsPrimitive :=
    ⟨fun i j ↦ (hApos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hApos i j⟩
  have hQspec : ∀ μ ∈ spectrum ℂ (Q.map Complex.ofReal), ‖μ‖ < 1 := by
    intro μ hμ
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · obtain ⟨z, hz, hQz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      have hPQ_map : P.map Complex.ofReal * Q.map Complex.ofReal = 0 := by
        ext i j
        have hij := congrFun₂ hPQ i j
        simpa [Matrix.mul_apply] using congrArg Complex.ofReal hij
      have hPz : P.map Complex.ofReal *ᵥ z = 0 := by
        have hmul : P.map Complex.ofReal *ᵥ (Q.map Complex.ofReal *ᵥ z) = 0 := by
          rw [mulVec_mulVec, hPQ_map, zero_mulVec]
        rw [hQz, mulVec_smul, smul_eq_zero] at hmul
        exact hmul.resolve_left hμ0
      have hrA_z : (r⁻¹ • A).map Complex.ofReal *ᵥ z = μ • z := by
        have hadd : (r⁻¹ • A).map Complex.ofReal = Q.map Complex.ofReal + P.map Complex.ofReal := by
          ext i j; simp [Q]
        rw [hadd, add_mulVec, hQz, hPz, add_zero]
      have hAz : A.map Complex.ofReal *ᵥ z = ((r : ℂ) * μ) • z := by
        have hsmul : (r⁻¹ • A).map Complex.ofReal = ((r : ℂ)⁻¹) • A.map Complex.ofReal := by
          ext i j; simp
        rw [hsmul, smul_mulVec] at hrA_z
        have h := congrArg ((r : ℂ) • ·) hrA_z
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        simpa [smul_smul, mul_inv_cancel₀ hrC] using h
      have hne : (r : ℂ) * μ ≠ (r : ℂ) := by
        intro heq
        rw [heq] at hAz
        have hre : A *ᵥ (fun i ↦ (z i).re) = r • fun i ↦ (z i).re := by
          ext i
          simpa [mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun hAz i)
        have him : A *ᵥ (fun i ↦ (z i).im) = r • fun i ↦ (z i).im := by
          ext i
          simpa [mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (congrFun hAz i)
        obtain ⟨a, ha⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul hApos hv hAv hre
        obtain ⟨b, hb⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul hApos hv hAv him
        have hz_eq : z = (⟨a, b⟩ : ℂ) • fun i ↦ (v i : ℂ) := by
          ext i
          apply Complex.ext
          · simpa [Pi.smul_apply] using congrFun ha i
          · simpa [Pi.smul_apply] using congrFun hb i
        have hPv_real : P *ᵥ v = v := by
          simp [P, vecMulVec_mulVec, hw'v]
        have hPv : P.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) = fun i ↦ (v i : ℂ) := by
          ext i
          simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hPv_real i)
        rw [hz_eq, mulVec_smul, hPv] at hPz
        exact hz (hz_eq ▸ hPz)
      have hmem : (r : ℂ) * μ ∈ spectrum ℂ (A.map Complex.ofReal) :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hAz⟩
      have hlt : ‖(r : ℂ) * μ‖ < r := hAprim.norm_lt_of_mem_spectrum hv hAv hmem hne
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hlt
      exact (mul_lt_iff_lt_one_right hr).mp hlt
  let _ : NormedRing (Matrix k k ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedRing (Matrix k k ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix k k ℂ) := Matrix.linftyOpNormedAlgebra
  have hsrad : spectralRadius ℂ (Q.map Complex.ofReal) < ((1 : NNReal) : ENNReal) :=
    spectrum.spectralRadius_lt_of_forall_lt (Q.map Complex.ofReal) fun μ hμ ↦ by
      rw [← NNReal.coe_lt_coe, coe_nnNorm]
      exact hQspec μ hμ
  have hg_lt_one : gelfandRadius (Q.map Complex.ofReal) < 1 := by
    simpa [spectrum.spectralRadius_eq_gelfandRadius] using hsrad
  have hg_nn : 0 ≤ gelfandRadius (Q.map Complex.ofReal) := gelfandRadius_nonneg _
  let ρ : ℝ := (gelfandRadius (Q.map Complex.ofReal) + 1) / 2
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [ρ]; linarith, by dsimp only [ρ]; linarith⟩
  have hg_lt_ρ : gelfandRadius (Q.map Complex.ofReal) < ρ := by dsimp only [ρ]; linarith
  obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (Q.map Complex.ofReal) hg_lt_ρ
  refine ⟨w', hw', hAw', hw'v, ρ, hρ_mem, C, hC, fun t ht i j ↦ ?_⟩
  have hsub : (r⁻¹ • A) ^ t - P = Q ^ t := by
    rw [hpow_decomp t ht, add_sub_cancel_left]
  have hop : ‖(r⁻¹ • A) ^ t - P‖ ≤ C * ρ ^ t := by
    rw [hsub, linfty_opNorm_real_eq_map_ofReal, ← map_ofReal_pow_eq]
    exact hbound t
  calc
    |((r⁻¹ • A) ^ t) i j - P i j| = ‖((r⁻¹ • A) ^ t - P) i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(r⁻¹ • A) ^ t - P‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
    _ ≤ C * ρ ^ t := hop

/-- Fixed-$\boldsymbol{\delta}$ quantitative geometric convergence of the budget-normalized
Perron–Frobenius power iteration (Proposition 2, treating $\boldsymbol{\delta}$ as fixed,
following [Krause2001, Thm. 1 remark]): starting from ANY strictly positive initial power vector
$\mathbf{p}^{(0)} > \mathbf{0}$, the normalized iterates converge geometrically fast to
$(\mathbf{p}^\star, \bar{\tau}^\star)$. -/
theorem proposition2_normalized_power_iter_geometric_convergence_fixedDelta
    {k : Type*} [Fintype k] [Nonempty k] [DecidableEq k]
    {κUE : ℝ} (hκ : 0 ≤ κUE) {M : ℕ} (hM : 1 ≤ M) {pmax : ℝ} (hpmax : 0 < pmax)
    {η δ β : k → ℝ} (hη : ∀ j, 0 < η j) (hδ : ∀ j, 0 < δ j) (hβ : ∀ j, 0 < β j)
    {τstar : ℝ} {pstar : k → ℝ} (hτ : 0 < τstar) (hpstar : ∀ j, 0 < pstar j)
    (hbudget : (1 / (M : ℝ)) * (∑ i : k, β i * pstar i) = pmax)
    (hsinr : ∀ j : k, deWeightedSINR κUE η pstar δ j = τstar)
    {p : ℕ → k → ℝ} (hp0 : ∀ j, 0 < p 0 j)
    (hiter : ∀ t : ℕ, p (t + 1) = normalizedPowerIterStep κUE M pmax η δ β (p t)) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ C' > 0,
      ∀ t ≥ 1,
        (∀ j : k, |p t j - pstar j| ≤ C * ρ ^ t) ∧
          |normalizedPowerIterTauEst κUE M pmax η δ β (p t) - τstar| ≤ C' * ρ ^ t := by
  let A : Matrix k k ℝ := powerFixedPointMatrix κUE M pmax η δ β
  let B : ℝ := (M : ℝ) * pmax
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hBpos : 0 < B := mul_pos hMpos hpmax
  have hβpstar : β ⬝ᵥ pstar = B := by
    change ∑ i : k, β i * pstar i = (M : ℝ) * pmax
    have hM' : (M : ℝ) ≠ 0 := hMpos.ne'
    calc
      ∑ i : k, β i * pstar i = (M : ℝ) * ((1 / (M : ℝ)) * ∑ i : k, β i * pstar i) := by field_simp
      _ = (M : ℝ) * pmax := by rw [hbudget]
  have hApstar : A *ᵥ pstar = (1 / τstar) • pstar :=
    ((proposition2_fixed_point_iff κUE M pmax τstar η δ β pstar hη hδ hτ hBpos hbudget).mp
      hsinr).symm
  have hApos : ∀ i j, 0 < A i j := powerFixedPointMatrix_pos hκ hM hpmax hη hδ hβ
  let r : ℝ := 1 / τstar
  have hr : 0 < r := one_div_pos.mpr hτ
  have hr_eq : r = 1 / τstar := rfl
  obtain ⟨w', hw'_pos, _, hw'p, ρ, hρ, C0, hC0, hexp⟩ :=
    positive_perronProjection_exp_bound hApos hr hpstar hApstar
  -- Define scaled power iterates q t = ((r⁻¹ • A) ^ t) *ᵥ p 0 and establish uniform lower bound.
  let S : Matrix k k ℝ := r⁻¹ • A
  have hS_nn : ∀ i j, 0 ≤ S i j := fun i j ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hApos i j).le
  have hSpstar : S *ᵥ pstar = pstar := by
    dsimp only [S]
    rw [Matrix.smul_mulVec, hApstar, ← hr_eq, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let q : ℕ → k → ℝ := fun t ↦ (S ^ t) *ᵥ p 0
  let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ p 0 j / pstar j
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ div_pos (hp0 j) (hpstar j)
  have hq_lower : ∀ t : ℕ, ∀ j : k, m₀ * pstar j ≤ q t j := by
    intro t
    induction t with
    | zero =>
      intro j
      have hj : m₀ ≤ p 0 j / pstar j := Finset.inf'_le _ (Finset.mem_univ j)
      simpa only [q, pow_zero, Matrix.one_mulVec] using (le_div_iff₀ (hpstar j)).mp hj
    | succ t ih =>
      intro j
      have hstep : q (t + 1) = S *ᵥ q t := by
        dsimp only [q]
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hstep]
      calc
        m₀ * pstar j = (S *ᵥ (m₀ • pstar)) j := by
          rw [Matrix.mulVec_smul, hSpstar, Pi.smul_apply, smul_eq_mul]
        _ ≤ (S *ᵥ q t) j := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (ih l) (hS_nn j l)
  have hβq_lower : ∀ t : ℕ, m₀ * B ≤ β ⬝ᵥ q t := fun t ↦ by
    calc
      m₀ * B = ∑ i : k, β i * (m₀ * pstar i) := by
        rw [← hβpstar]
        change m₀ * ∑ i : k, β i * pstar i = ∑ i : k, β i * (m₀ * pstar i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ β ⬝ᵥ q t :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hq_lower t i) (hβ i).le
  have hβq_pos : ∀ t : ℕ, 0 < β ⬝ᵥ q t := fun t ↦
    lt_of_lt_of_le (mul_pos hm₀_pos hBpos) (hβq_lower t)
  -- Express normalized iterates p t in terms of q t for all t ≥ 1.
  have hAq : ∀ t : ℕ, A *ᵥ q t = r • q (t + 1) := fun t ↦ by
    have hstep : q (t + 1) = S *ᵥ q t := by
      dsimp only [q]
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hstep]
    dsimp only [S]
    rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hp_eq_q : ∀ t ≥ 1, p t = (B / (β ⬝ᵥ q t)) • q t := by
    intro t ht
    induction t with
    | zero => exact absurd ht (by omega)
    | succ t ih =>
      rw [hiter t, normalizedPowerIterStep_def]
      by_cases ht0 : t = 0
      · subst ht0
        have hA0 : A *ᵥ p 0 = r • q 1 := by
          simpa only [q, pow_zero, Matrix.one_mulVec] using hAq 0
        change (B / (β ⬝ᵥ (A *ᵥ p 0))) • (A *ᵥ p 0) = (B / (β ⬝ᵥ q 1)) • q 1
        rw [hA0, dotProduct_smul, smul_eq_mul, smul_smul]
        congr 1
        have hβ1 : β ⬝ᵥ q 1 ≠ 0 := (hβq_pos 1).ne'
        have hr' : r ≠ 0 := hr.ne'
        field_simp
      · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
        change (B / (β ⬝ᵥ (A *ᵥ p t))) • (A *ᵥ p t) = (B / (β ⬝ᵥ q (t + 1))) • q (t + 1)
        rw [ih ht1, Matrix.mulVec_smul, hAq t]
        simp only [dotProduct_smul, smul_eq_mul, smul_smul]
        congr 1
        have hβt : β ⬝ᵥ q t ≠ 0 := (hβq_pos t).ne'
        have hβt1 : β ⬝ᵥ q (t + 1) ≠ 0 := (hβq_pos (t + 1)).ne'
        have hB' : B ≠ 0 := hBpos.ne'
        have hr' : r ≠ 0 := hr.ne'
        field_simp
  -- Compute the limit vector q_inf = α₀ • pstar and geometric error bounds on q t and β ⬝ᵥ q t.
  let α₀ : ℝ := w' ⬝ᵥ p 0
  have hα₀_pos : 0 < α₀ :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw'_pos i) (hp0 i)) Finset.univ_nonempty
  have hP_mul : vecMulVec pstar w' *ᵥ p 0 = α₀ • pstar := by
    ext j
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, α₀]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  let s0 : ℝ := ∑ l : k, p 0 l
  have hs0_pos : 0 < s0 := Finset.sum_pos (fun l _ ↦ hp0 l) Finset.univ_nonempty
  let C1 : ℝ := s0 * C0
  have hC1_pos : 0 < C1 := mul_pos hs0_pos hC0
  have hq_err : ∀ t ≥ 1, ∀ j : k, |q t j - α₀ * pstar j| ≤ C1 * ρ ^ t := by
    intro t ht j
    have hsub : q t j - α₀ * pstar j =
        ∑ l : k, ((S ^ t) j l - vecMulVec pstar w' j l) * p 0 l := by
      have h1 : (vecMulVec pstar w' *ᵥ p 0) j = α₀ * pstar j := by
        rw [hP_mul, Pi.smul_apply, smul_eq_mul]
      rw [← h1]
      simp only [q, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
    rw [hsub]
    calc
      |∑ l : k, ((S ^ t) j l - vecMulVec pstar w' j l) * p 0 l| ≤
          ∑ l : k, |((S ^ t) j l - vecMulVec pstar w' j l) * p 0 l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : k, (C0 * ρ ^ t) * p 0 l := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_of_pos (hp0 l)]
        exact mul_le_mul_of_nonneg_right (hexp t ht j l) (hp0 l).le
      _ = C1 * ρ ^ t := by rw [← Finset.mul_sum]; dsimp only [C1, s0]; ring
  let sβ : ℝ := ∑ i : k, β i
  have hsβ_pos : 0 < sβ := Finset.sum_pos (fun i _ ↦ hβ i) Finset.univ_nonempty
  let C2 : ℝ := sβ * C1
  have hC2_pos : 0 < C2 := mul_pos hsβ_pos hC1_pos
  have hβq_err : ∀ t ≥ 1, |β ⬝ᵥ q t - α₀ * B| ≤ C2 * ρ ^ t := by
    intro t ht
    have hsub : β ⬝ᵥ q t - α₀ * B = ∑ i : k, β i * (q t i - α₀ * pstar i) := by
      rw [← hβpstar]
      change (∑ i : k, β i * q t i) - α₀ * (∑ i : k, β i * pstar i) = _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub]
    calc
      |∑ i : k, β i * (q t i - α₀ * pstar i)| ≤
          ∑ i : k, |β i * (q t i - α₀ * pstar i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : k, β i * (C1 * ρ ^ t) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_pos (hβ i)]
        exact mul_le_mul_of_nonneg_left (hq_err t ht i) (hβ i).le
      _ = C2 * ρ ^ t := by rw [← Finset.sum_mul]; dsimp only [C2, sβ]; ring
  -- Combine bounds for p t and normalizedPowerIterTauEst.
  let pmax_star : ℝ := Finset.univ.sup' Finset.univ_nonempty pstar
  have hpmax_star_pos : 0 < pmax_star := by
    obtain ⟨j₀⟩ := ‹Nonempty k›
    exact (hpstar j₀).trans_le (Finset.le_sup' pstar (Finset.mem_univ j₀))
  let C : ℝ := (B * C1 + pmax_star * C2) / (m₀ * B)
  let C' : ℝ := (τstar * (2 * C2)) / (m₀ * B)
  have hC_pos : 0 < C := div_pos (add_pos (mul_pos hBpos hC1_pos) (mul_pos hpmax_star_pos hC2_pos))
    (mul_pos hm₀_pos hBpos)
  have hC'_pos : 0 < C' := div_pos (mul_pos hτ (mul_pos two_pos hC2_pos)) (mul_pos hm₀_pos hBpos)
  refine ⟨ρ, hρ, C, hC_pos, C', hC'_pos, fun t ht ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · have hβt_pos : 0 < β ⬝ᵥ q t := hβq_pos t
    have hρ_pow_nn : 0 ≤ ρ ^ t := pow_nonneg hρ.1.le t
    have hdiff_p : p t j - pstar j =
        (B * (q t j - α₀ * pstar j) + pstar j * (α₀ * B - β ⬝ᵥ q t)) / (β ⬝ᵥ q t) := by
      rw [hp_eq_q t ht, Pi.smul_apply, smul_eq_mul]
      have hβt' : β ⬝ᵥ q t ≠ 0 := hβt_pos.ne'
      field_simp
      ring
    rw [hdiff_p, abs_div, abs_of_pos hβt_pos]
    have hnum : |B * (q t j - α₀ * pstar j) + pstar j * (α₀ * B - β ⬝ᵥ q t)| ≤
        (B * C1 + pmax_star * C2) * ρ ^ t := by
      have hpj_le : pstar j ≤ pmax_star := Finset.le_sup' pstar (Finset.mem_univ j)
      calc
        |B * (q t j - α₀ * pstar j) + pstar j * (α₀ * B - β ⬝ᵥ q t)| ≤
            |B * (q t j - α₀ * pstar j)| + |pstar j * (α₀ * B - β ⬝ᵥ q t)| := abs_add_le _ _
        _ = B * |q t j - α₀ * pstar j| + pstar j * |β ⬝ᵥ q t - α₀ * B| := by
          rw [abs_mul, abs_of_pos hBpos, abs_mul, abs_of_pos (hpstar j), abs_sub_comm (α₀ * B)]
        _ ≤ B * (C1 * ρ ^ t) + pmax_star * (C2 * ρ ^ t) := by
          gcongr
          · exact hq_err t ht j
          · exact hβq_err t ht
        _ = (B * C1 + pmax_star * C2) * ρ ^ t := by ring
    calc
      |B * (q t j - α₀ * pstar j) + pstar j * (α₀ * B - β ⬝ᵥ q t)| / (β ⬝ᵥ q t) ≤
          ((B * C1 + pmax_star * C2) * ρ ^ t) / (m₀ * B) :=
        div_le_div₀ (mul_nonneg (add_nonneg (mul_nonneg hBpos.le hC1_pos.le)
          (mul_nonneg hpmax_star_pos.le hC2_pos.le)) hρ_pow_nn) hnum
          (mul_pos hm₀_pos hBpos) (hβq_lower t)
      _ = C * ρ ^ t := by dsimp only [C]; ring
  · have hβt_pos : 0 < β ⬝ᵥ q t := hβq_pos t
    have hβt1_pos : 0 < β ⬝ᵥ q (t + 1) := hβq_pos (t + 1)
    have hρ_pow_nn : 0 ≤ ρ ^ t := pow_nonneg hρ.1.le t
    have htau_eq : normalizedPowerIterTauEst κUE M pmax η δ β (p t) =
        τstar * (β ⬝ᵥ q t) / (β ⬝ᵥ q (t + 1)) := by
      rw [normalizedPowerIterTauEst_def]
      change B / (β ⬝ᵥ (A *ᵥ p t)) = τstar * (β ⬝ᵥ q t) / (β ⬝ᵥ q (t + 1))
      rw [hp_eq_q t ht, Matrix.mulVec_smul, hAq t]
      simp only [dotProduct_smul, smul_eq_mul, hr_eq]
      have hB' : B ≠ 0 := hBpos.ne'
      have hβt' : β ⬝ᵥ q t ≠ 0 := hβt_pos.ne'
      have hβt1' : β ⬝ᵥ q (t + 1) ≠ 0 := hβt1_pos.ne'
      have hτ' : τstar ≠ 0 := hτ.ne'
      field_simp
    have hdiff_τ : normalizedPowerIterTauEst κUE M pmax η δ β (p t) - τstar =
        (τstar * ((β ⬝ᵥ q t - α₀ * B) - (β ⬝ᵥ q (t + 1) - α₀ * B))) / (β ⬝ᵥ q (t + 1)) := by
      rw [htau_eq]
      have hβt1' : β ⬝ᵥ q (t + 1) ≠ 0 := hβt1_pos.ne'
      field_simp
      ring
    rw [hdiff_τ, abs_div, abs_of_pos hβt1_pos, abs_mul, abs_of_pos hτ]
    have hρ_pow : ρ ^ (t + 1) ≤ ρ ^ t := by
      rw [pow_succ]
      exact mul_le_of_le_one_right hρ_pow_nn hρ.2.le
    have hsub_le : |(β ⬝ᵥ q t - α₀ * B) - (β ⬝ᵥ q (t + 1) - α₀ * B)| ≤ (2 * C2) * ρ ^ t := by
      calc
        |(β ⬝ᵥ q t - α₀ * B) - (β ⬝ᵥ q (t + 1) - α₀ * B)| ≤
            |β ⬝ᵥ q t - α₀ * B| + |β ⬝ᵥ q (t + 1) - α₀ * B| := abs_sub _ _
        _ ≤ C2 * ρ ^ t + C2 * ρ ^ (t + 1) :=
          add_le_add (hβq_err t ht) (hβq_err (t + 1) (by omega))
        _ ≤ C2 * ρ ^ t + C2 * ρ ^ t := by gcongr
        _ = (2 * C2) * ρ ^ t := by ring
    calc
      τstar * |(β ⬝ᵥ q t - α₀ * B) - (β ⬝ᵥ q (t + 1) - α₀ * B)| / (β ⬝ᵥ q (t + 1)) ≤
          (τstar * ((2 * C2) * ρ ^ t)) / (m₀ * B) :=
        div_le_div₀ (mul_nonneg hτ.le (mul_nonneg (mul_nonneg two_pos.le hC2_pos.le) hρ_pow_nn))
          (mul_le_mul_of_nonneg_left hsub_le hτ.le)
          (mul_pos hm₀_pos hBpos) (hβq_lower (t + 1))
      _ = C' * ρ ^ t := by dsimp only [C']; ring

/-! ## Section 4: Coupled Proposition 2 with Power-Dependent Fixed-Point `δ(p)` -/

/-- Coupled power-allocation fixed-point matrix evaluated at $\boldsymbol{\delta}(\mathbf{p}) =
\mathrm{coupledDeDelta}(\kappa_{\mathrm{UE}}, \kappa_{\mathrm{BS}}, \sigma^2, \mathbf{R},
\mathbf{p})$. -/
noncomputable def coupledPowerFixedPointMatrix {M K : ℕ} (κUE κBS σSq pmax : ℝ)
    (η : Fin K → ℝ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (β p : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  powerFixedPointMatrix κUE M pmax η (coupledDeDelta κUE κBS σSq R p) β

/-- Definitional unfolding of `coupledPowerFixedPointMatrix`. -/
theorem coupledPowerFixedPointMatrix_def {M K : ℕ} (κUE κBS σSq pmax : ℝ)
    (η : Fin K → ℝ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (β p : Fin K → ℝ) :
    coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β p =
      powerFixedPointMatrix κUE M pmax η (coupledDeDelta κUE κBS σSq R p) β := by
  rfl

/-- Coupled Rayleigh-budget estimate $\hat{\tau}(\mathbf{p}) =
\frac{M p_{\max}}{\boldsymbol{\beta}^{\mathsf{T}}(\mathbf{A}(\mathbf{p})\mathbf{p})}$. -/
noncomputable def coupledNormalizedPowerIterTauEst {M K : ℕ} (κUE κBS σSq pmax : ℝ)
    (η : Fin K → ℝ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (β p : Fin K → ℝ) : ℝ :=
  normalizedPowerIterTauEst κUE M pmax η (coupledDeDelta κUE κBS σSq R p) β p

/-- Definitional unfolding of `coupledNormalizedPowerIterTauEst`. -/
theorem coupledNormalizedPowerIterTauEst_def {M K : ℕ} (κUE κBS σSq pmax : ℝ)
    (η : Fin K → ℝ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (β p : Fin K → ℝ) :
    coupledNormalizedPowerIterTauEst κUE κBS σSq pmax η R β p =
      normalizedPowerIterTauEst κUE M pmax η (coupledDeDelta κUE κBS σSq R p) β p := by
  rfl

/-- Coupled budget-normalized power iteration step recomputing
$\boldsymbol{\delta}(\mathbf{p}^{(t)})$ at each iteration:
$\mathbf{p}^{(t+1)} = \frac{M p_{\max}}{\boldsymbol{\beta}^{\mathsf{T}}
(\mathbf{A}(\mathbf{p}^{(t)})\mathbf{p}^{(t)})}\mathbf{A}(\mathbf{p}^{(t)})\mathbf{p}^{(t)}$. -/
noncomputable def coupledNormalizedPowerIterStep {M K : ℕ} (κUE κBS σSq pmax : ℝ)
    (η : Fin K → ℝ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (β p : Fin K → ℝ) : Fin K → ℝ :=
  normalizedPowerIterStep κUE M pmax η (coupledDeDelta κUE κBS σSq R p) β p

/-- Definitional unfolding of `coupledNormalizedPowerIterStep`. -/
theorem coupledNormalizedPowerIterStep_def {M K : ℕ} (κUE κBS σSq pmax : ℝ)
    (η : Fin K → ℝ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (β p : Fin K → ℝ) :
    coupledNormalizedPowerIterStep κUE κBS σSq pmax η R β p =
      normalizedPowerIterStep κUE M pmax η (coupledDeDelta κUE κBS σSq R p) β p := by
  rfl

/-- Fully coupled Proposition 2 (Section IV): with $\delta_j(\mathbf{p}) =
\mathrm{deDeltaTrueFixedPoint}(\kappa_{\mathrm{UE}}, \kappa_{\mathrm{BS}}, \sigma^2, \mathbf{p},
\mathbf{R}, j, j)$ determined self-consistently by the DE resolvent fixed-point equation, there
exists a unique strictly positive optimal power allocation $(\bar{\tau}^\star, \mathbf{p}^\star)$
that saturates $\frac{1}{M}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p}^\star = p_{\max}$, equalizes
all users' coupled DE weighted SINRs to $\bar{\tau}^\star$, solves the fixed-point equation
$\frac{1}{\bar{\tau}^\star}\mathbf{p}^\star =
\mathrm{coupledPowerFixedPointMatrix}(\mathbf{p}^\star)\mathbf{p}^\star$, and strictly uniquely
maximizes $\min_j \bar{\gamma}_j(\mathbf{p}, \boldsymbol{\delta}(\mathbf{p})) / \eta_j$ over all
strictly positive budget-feasible power vectors. -/
theorem proposition2_existsUnique_optimal_power {M K : ℕ} (hM : 1 ≤ M) [NeZero K]
    {κUE κBS σSq pmax : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq) (hpmax : 0 < pmax)
    {η β : Fin K → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ j, (R j).PosSemidef) (hRne : ∀ j, R j ≠ 0) :
    let δ := coupledDeDelta κUE κBS σSq R
    ∃ τstar : ℝ, ∃ pstar : Fin K → ℝ,
      0 < τstar ∧
      (∀ j, 0 < pstar j) ∧
      (1 / (M : ℝ)) * (∑ i : Fin K, β i * pstar i) = pmax ∧
      (∀ j, deWeightedSINR κUE η pstar (δ pstar) j = τstar) ∧
      (1 / τstar) • pstar = coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β pstar *ᵥ pstar ∧
      (∀ p : Fin K → ℝ, (∀ j, 0 < p j) → (1 / (M : ℝ)) * (∑ i : Fin K, β i * p i) ≤ pmax →
        minWeightedSINR η (deSINR κUE p (δ p)) ≤ τstar ∧
          (minWeightedSINR η (deSINR κUE p (δ p)) = τstar ↔ p = pstar)) ∧
      (∀ τ' : ℝ, ∀ p' : Fin K → ℝ, 0 < τ' → (∀ j, 0 < p' j) →
        (1 / (M : ℝ)) * (∑ i : Fin K, β i * p' i) = pmax →
        (∀ j, deWeightedSINR κUE η p' (δ p') j = τ') →
        τ' = τstar ∧ p' = pstar) := by
  intro δ
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hBpos : 0 < (M : ℝ) * pmax := mul_pos hMpos hpmax
  obtain ⟨pstar, hpstar_pos, hpstar_sum, hTpstar, _⟩ :=
    coupledDeDelta_hilbert_fixed_point hM hκUE hκBS hσ hpmax hη hβ hR hRne
  let F : (Fin K → ℝ) → (Fin K → ℝ) := fun p j ↦ η j * (κUE * p j + 1 / δ p j)
  have hδ_pos : ∀ j, 0 < δ pstar j := fun j ↦ by
    dsimp only [δ]; rw [coupledDeDelta_def]
    exact deDeltaTrueFixedPoint_pos hM hκUE hκBS hσ (fun i ↦ (hpstar_pos i).le) hR (hRne j)
  have hF_pos : ∀ j, 0 < F pstar j := fun j ↦
    mul_pos (hη j) (add_pos_of_nonneg_of_pos (mul_nonneg hκUE (hpstar_pos j).le)
      (one_div_pos.mpr (hδ_pos j)))
  have hS_pos : 0 < ∑ i : Fin K, β i * F pstar i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hF_pos i)) Finset.univ_nonempty
  let τstar : ℝ := ((M : ℝ) * pmax) / ∑ i : Fin K, β i * F pstar i
  have hτ_pos : 0 < τstar := div_pos hBpos hS_pos
  have hbudget : (1 / (M : ℝ)) * ∑ i : Fin K, β i * pstar i = pmax := by
    rw [hpstar_sum]; have hM' := hMpos.ne'; field_simp
  have hApstar_eq_F : coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β pstar *ᵥ pstar =
      F pstar := by
    ext j
    rw [coupledPowerFixedPointMatrix_def, powerFixedPointMatrix_mulVec_apply, hpstar_sum]
    have hMp' := hBpos.ne'; have hδ' := (hδ_pos j).ne'
    dsimp only [F, δ] at hδ' ⊢; field_simp
  have hfp : (1 / τstar) • pstar =
      coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β pstar *ᵥ pstar := by
    have hpstar_eq_τF : pstar = τstar • F pstar := hTpstar.symm
    calc (1 / τstar) • pstar = (1 / τstar) • (τstar • F pstar) := by rw [← hpstar_eq_τF]
      _ = F pstar := by rw [smul_smul, one_div_mul_cancel hτ_pos.ne', one_smul]
      _ = coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β pstar *ᵥ pstar :=
          hApstar_eq_F.symm
  have hsinr : ∀ j, deWeightedSINR κUE η pstar (δ pstar) j = τstar :=
    (proposition2_fixed_point_iff κUE M pmax τstar η (δ pstar) β pstar hη hδ_pos hτ_pos hBpos
      hbudget).mpr hfp
  obtain ⟨hglob, huniq⟩ :=
    coupledDeDelta_glob_and_uniq hM hκUE hκBS hσ hη hβ hR hRne hpstar_pos hbudget hsinr
  exact ⟨τstar, pstar, hτ_pos, hpstar_pos, hbudget, hsinr, hfp, hglob, huniq⟩

/-- Fully coupled quantitative geometric convergence of the normalized power iteration in
Proposition 2 (Section IV, following [Krause2001, Thm. 1 remark]): recomputing
$\boldsymbol{\delta}(\mathbf{p}^{(t)})$ via `deDeltaTrueFixedPoint` at every step from ANY
strictly positive initial power vector $\mathbf{p}^{(0)} > \mathbf{0}$, both $\mathbf{p}^{(t)}$
and $\hat{\tau}(\mathbf{p}^{(t)})$ converge geometrically fast to $(\mathbf{p}^\star,
\bar{\tau}^\star)$. -/
theorem proposition2_normalized_power_iter_geometric_convergence {M K : ℕ} (hM : 1 ≤ M)
    [NeZero K] {κUE κBS σSq pmax : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    (hpmax : 0 < pmax) {η β : Fin K → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ j, (R j).PosSemidef) (hRne : ∀ j, R j ≠ 0)
    {τstar : ℝ} {pstar : Fin K → ℝ} (hpstar : ∀ j, 0 < pstar j)
    (hbudget : (1 / (M : ℝ)) * (∑ i : Fin K, β i * pstar i) = pmax)
    (hsinr : ∀ j, deWeightedSINR κUE η pstar (coupledDeDelta κUE κBS σSq R pstar) j = τstar)
    {p : ℕ → Fin K → ℝ} (hp0 : ∀ j, 0 < p 0 j)
    (hiter : ∀ t : ℕ, p (t + 1) = coupledNormalizedPowerIterStep κUE κBS σSq pmax η R β (p t)) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ C' > 0,
      ∀ t ≥ 1,
        (∀ j, |p t j - pstar j| ≤ C * ρ ^ t) ∧
          |coupledNormalizedPowerIterTauEst κUE κBS σSq pmax η R β (p t) - τstar| ≤ C' * ρ ^ t := by
  let δ := coupledDeDelta κUE κBS σSq R
  let F : (Fin K → ℝ) → (Fin K → ℝ) := fun x j ↦ η j * (κUE * x j + 1 / δ x j)
  let B_bud : ℝ := (M : ℝ) * pmax
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hBpos : 0 < B_bud := mul_pos hMpos hpmax
  obtain ⟨pstar_hc, hpstar_hc_pos, hpstar_hc_sum, hTpstar_hc, hconv⟩ :=
    coupledDeDelta_hilbert_fixed_point hM hκUE hκBS hσ hpmax hη hβ hR hRne
  have hpstar_hc_eq : pstar_hc = pstar ∧ B_bud / ∑ i : Fin K, β i * F pstar_hc i = τstar := by
    have hδ_hc : ∀ j, 0 < δ pstar_hc j := fun j ↦ by
      dsimp only [δ]; rw [coupledDeDelta_def]
      exact deDeltaTrueFixedPoint_pos hM hκUE hκBS hσ (fun i ↦ (hpstar_hc_pos i).le) hR (hRne j)
    have hF_hc_pos : 0 < ∑ i : Fin K, β i * F pstar_hc i :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (mul_pos (hη i)
        (add_pos_of_nonneg_of_pos (mul_nonneg hκUE (hpstar_hc_pos i).le)
          (one_div_pos.mpr (hδ_hc i))))) Finset.univ_nonempty
    let τ_hc : ℝ := B_bud / ∑ i : Fin K, β i * F pstar_hc i
    have hτ_hc_pos : 0 < τ_hc := div_pos hBpos hF_hc_pos
    have hbud_hc : (1 / (M : ℝ)) * ∑ i : Fin K, β i * pstar_hc i = pmax := by
      rw [hpstar_hc_sum]; have hM' := hMpos.ne'; field_simp
    have hfp_hc : (1 / τ_hc) • pstar_hc =
        coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β pstar_hc *ᵥ pstar_hc := by
      have hA : coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β pstar_hc *ᵥ pstar_hc =
          F pstar_hc := by
        ext j
        rw [coupledPowerFixedPointMatrix_def, powerFixedPointMatrix_mulVec_apply, hpstar_hc_sum]
        have h1 := hBpos.ne'; have h2 := (hδ_hc j).ne'
        dsimp only [F, δ] at h2 ⊢; field_simp
      have hpstar_hc_eq_τF : pstar_hc = τ_hc • F pstar_hc := hTpstar_hc.symm
      calc (1 / τ_hc) • pstar_hc = (1 / τ_hc) • (τ_hc • F pstar_hc) := by rw [← hpstar_hc_eq_τF]
        _ = F pstar_hc := by rw [smul_smul, one_div_mul_cancel hτ_hc_pos.ne', one_smul]
        _ = coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β pstar_hc *ᵥ pstar_hc := hA.symm
    have hsinr_hc : ∀ j, deWeightedSINR κUE η pstar_hc (δ pstar_hc) j = τ_hc :=
      (proposition2_fixed_point_iff κUE M pmax τ_hc η (δ pstar_hc) β pstar_hc hη hδ_hc hτ_hc_pos
        hBpos hbud_hc).mpr hfp_hc
    obtain ⟨_, huniq⟩ :=
      coupledDeDelta_glob_and_uniq hM hκUE hκBS hσ hη hβ hR hRne hpstar hbudget hsinr
    obtain ⟨hτeq, hpeq⟩ := huniq τ_hc pstar_hc hτ_hc_pos hpstar_hc_pos hbud_hc hsinr_hc
    exact ⟨hpeq, hτeq⟩
  have hstep_pos_sum : ∀ x : Fin K → ℝ, (∀ j, 0 < x j) →
      (∀ j, 0 < coupledNormalizedPowerIterStep κUE κBS σSq pmax η R β x j) ∧
        (∑ i : Fin K, β i * coupledNormalizedPowerIterStep κUE κBS σSq pmax η R β x i = B_bud) := by
    intro x hx
    have hδx : ∀ j, 0 < δ x j := fun j ↦ by
      dsimp only [δ]; rw [coupledDeDelta_def]
      exact deDeltaTrueFixedPoint_pos hM hκUE hκBS hσ (fun i ↦ (hx i).le) hR (hRne j)
    have hApos : ∀ i j, 0 < coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x i j :=
      powerFixedPointMatrix_pos hκUE hM hpmax hη hδx hβ
    have hAx_pos : ∀ j, 0 < (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x *ᵥ x) j :=
      fun j ↦ Finset.sum_pos (fun i _ ↦ mul_pos (hApos j i) (hx i)) Finset.univ_nonempty
    have hS_pos : 0 < ∑ i : Fin K,
        β i * (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x *ᵥ x) i :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hAx_pos i)) Finset.univ_nonempty
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [coupledNormalizedPowerIterStep_def, normalizedPowerIterStep_def,
        ← coupledPowerFixedPointMatrix_def]
      exact mul_pos (div_pos hBpos hS_pos) (hAx_pos j)
    · rw [coupledNormalizedPowerIterStep_def, normalizedPowerIterStep_def,
        ← coupledPowerFixedPointMatrix_def]
      change ∑ i : Fin K, β i * ((B_bud / ∑ l : Fin K, β l *
        (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x *ᵥ x) l) *
        (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x *ᵥ x) i) = B_bud
      have hfactor : ∀ i : Fin K, β i * ((B_bud / ∑ l : Fin K, β l *
          (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x *ᵥ x) l) *
          (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x *ᵥ x) i) =
          (B_bud / ∑ l : Fin K, β l *
            (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x *ᵥ x) l) *
          (β i * (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β x *ᵥ x) i) :=
        fun i ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      exact div_mul_cancel₀ B_bud hS_pos.ne'
  let q : ℕ → Fin K → ℝ := fun t ↦ p (t + 1)
  have hq_prop : ∀ t : ℕ, (∀ j, 0 < q t j) ∧ ∑ i : Fin K, β i * q t i = B_bud := by
    intro t
    induction t with
    | zero =>
      change (∀ j, 0 < p 1 j) ∧ ∑ i : Fin K, β i * p 1 i = B_bud
      rw [hiter 0]; exact hstep_pos_sum (p 0) hp0
    | succ t ih =>
      change (∀ j, 0 < p (t + 2) j) ∧ ∑ i : Fin K, β i * p (t + 2) i = B_bud
      rw [hiter (t + 1)]; exact hstep_pos_sum (q t) ih.1
  have hA_eq_F : ∀ t : ℕ,
      coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β (q t) *ᵥ q t = F (q t) := by
    intro t; ext j
    have hδq : 0 < δ (q t) j := by
      dsimp only [δ]; rw [coupledDeDelta_def]
      exact deDeltaTrueFixedPoint_pos hM hκUE hκBS hσ (fun i ↦ ((hq_prop t).1 i).le) hR (hRne j)
    rw [coupledPowerFixedPointMatrix_def, powerFixedPointMatrix_mulVec_apply, (hq_prop t).2]
    have h1 := hBpos.ne'; have h2 := hδq.ne'
    dsimp only [F, δ] at h2 ⊢; field_simp; ring
  have hq_iter : ∀ t : ℕ, q (t + 1) = (B_bud / ∑ i : Fin K, β i * F (q t) i) • F (q t) := by
    intro t
    change p (t + 2) = _
    rw [hiter (t + 1), coupledNormalizedPowerIterStep_def, normalizedPowerIterStep_def,
      ← coupledPowerFixedPointMatrix_def]
    change (B_bud / ∑ i : Fin K, β i *
      (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β (q t) *ᵥ q t) i) •
      (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β (q t) *ᵥ q t) = _
    rw [hA_eq_F t]
  obtain ⟨ρ, hρ, Cq, hCq, Cq', hCq', hq_err⟩ := hconv q (hq_prop 0).1 hq_iter
  let d₁ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin K ↦ |p 1 j - pstar j|
  let C : ℝ := max (Cq / ρ) (d₁ / ρ)
  let C' : ℝ := max (Cq' / ρ)
    (|coupledNormalizedPowerIterTauEst κUE κBS σSq pmax η R β (p 1) - τstar| / ρ)
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos hCq hρ.1) (le_max_left _ _)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (div_pos hCq' hρ.1) (le_max_left _ _)
  refine ⟨ρ, hρ, C, hC_pos, C', hC'_pos, fun t ht ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · refine ⟨fun j ↦ ?_, ?_⟩
    · calc |p 1 j - pstar j| ≤ d₁ := Finset.le_sup' (fun j ↦ |p 1 j - pstar j|) (Finset.mem_univ j)
        _ = (d₁ / ρ) * ρ ^ 1 := by rw [pow_one, div_mul_cancel₀ _ hρ.1.ne']
        _ ≤ C * ρ ^ 1 := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le 1)
    · calc |coupledNormalizedPowerIterTauEst κUE κBS σSq pmax η R β (p 1) - τstar| =
            (|coupledNormalizedPowerIterTauEst κUE κBS σSq pmax η R β (p 1) - τstar| / ρ) *
              ρ ^ 1 := by rw [pow_one, div_mul_cancel₀ _ hρ.1.ne']
        _ ≤ C' * ρ ^ 1 := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le 1)
  · obtain ⟨u, hu, rfl⟩ : ∃ u ≥ 1, t = u + 1 := ⟨t - 1, by omega, by omega⟩
    obtain ⟨hqu, hτu⟩ := hq_err u hu
    have hpow : ρ ^ u = ρ⁻¹ * ρ ^ (u + 1) := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hρ.1.ne', one_mul]
    have hτ_eq : coupledNormalizedPowerIterTauEst κUE κBS σSq pmax η R β (p (u + 1)) =
        B_bud / ∑ i : Fin K, β i * F (q u) i := by
      rw [coupledNormalizedPowerIterTauEst_def, normalizedPowerIterTauEst_def,
        ← coupledPowerFixedPointMatrix_def]
      change B_bud / ∑ i : Fin K, β i *
        (coupledPowerFixedPointMatrix κUE κBS σSq pmax η R β (q u) *ᵥ q u) i = _
      rw [hA_eq_F u]
    refine ⟨fun j ↦ ?_, ?_⟩
    · calc |p (u + 1) j - pstar j| = |q u j - pstar_hc j| := by rw [hpstar_hc_eq.1]
        _ ≤ Cq * ρ ^ u := hqu j
        _ = (Cq / ρ) * ρ ^ (u + 1) := by rw [hpow]; ring
        _ ≤ C * ρ ^ (u + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.1.le _)
    · calc |coupledNormalizedPowerIterTauEst κUE κBS σSq pmax η R β (p (u + 1)) - τstar| =
            |B_bud / ∑ i : Fin K, β i * F (q u) i -
              B_bud / ∑ i : Fin K, β i * F pstar_hc i| := by rw [hτ_eq, hpstar_hc_eq.2]
        _ ≤ Cq' * ρ ^ u := hτu
        _ = (Cq' / ρ) * ρ ^ (u + 1) := by rw [hpow]; ring
        _ ≤ C' * ρ ^ (u + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.1.le _)

end Papers.arxiv_2107_02626
