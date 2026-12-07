module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Marc A. Schweitzer, Lukas
   Troska, "A Dimension-Oblivious Domain Decomposition Method Based on Space-Filling Curves",
   arXiv:2110.11211, https://arxiv.org/abs/2110.11211, DOI: https://doi.org/10.1137/21m1454481.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2110_11211.PreconditionerWeights

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One- and Two-Level SFC Schwarz Preconditioners, Half-Integer Equivalence, and Non-Symmetry

Formalizes the unweighted, multiplicity-weighted (`D_i`), and scalar-weighted (`ω_i`) one-level
and two-level additive, deflated, and Mandel balanced space-filling curve Schwarz preconditioners,
their symmetry and positive definiteness, coarse constant reproduction, half-integer fine-level
rescaling and balanced Rayleigh condition-ratio equivalence, and a concrete non-half-integer
non-symmetry counterexample from Sections 3 and 4 (`method.tex` and `experiments.tex`) of
M. Griebel, M. A. Schweitzer, and L. Troska, *"A dimension-oblivious domain decomposition method
based on space-filling curves"*, SISC 2023 (`arXiv:2110.11211v3`) under standard Lean axioms:

1. **One- and two-level SFC Schwarz operators**: unweighted (`sfcOneLevelUnweightedInv`), general
   weighted (`sfcOneLevelWeightedInv`), multiplicity-weighted (`sfcOneLevelMultiplicityInv`), and
   scalar-weighted (`sfcOneLevelScalarInv`) one-level inverses, together with the two-level
   additive (`sfcTwoLevelAdditiveInv`), deflated (`sfcTwoLevelDeflatedInv`), and balanced
   (`sfcTwoLevelBalancedInv`) operators and their parallel Bank–Holst action formulas.
2. **Symmetry, positive definiteness, and coarse unit-eigenvalue reproduction**: symmetry and
   positive definiteness of unweighted and `ω_i`-weighted one- and two-level additive and balanced
   SFC operators for all `γ : ℝ`, plus exact constant-vector reproduction
   `(C_{(2), D, bal}^{-1} * A) *ᵥ 1 = 1`.
3. **Half-integer rescaling, balanced condition-ratio invariance, and non-half-integer
   non-symmetry**: at `γ = n / 2` (`n ≤ P - 1`), `D_i`-weighted and `ω_i`-weighted one- and
   two-level operators coincide and rescale the unweighted fine level by `(2 * γ + 1)⁻¹`, regaining
   symmetry and positive definiteness and preserving the exact balanced extreme Rayleigh quotient
   ratio across unweighted, `ω_i`-weighted, and `D_i`-weighted variants; by contrast, at
   `γ = 1 / 4` (`N = 6`, `P = 3`, `q = 1`, 1D Dirichlet Laplacian), all three `D_i`-weighted
   operators fail symmetry.

## Main declarations

- `sfcOneLevelUnweightedInv`, `sfcOneLevelWeightedInv`, `sfcOneLevelWeightedInv_one`,
  `sfcOneLevelMultiplicityInv`, `sfcOneLevelScalarInv`
- `sfcTwoLevelAdditiveInv`, `sfcTwoLevelAdditiveInv_mulVec`, `sfcTwoLevelDeflatedInv`,
  `sfcTwoLevelBalancedInv`, `sfcTwoLevelBalancedInv_mulVec`
- `posDef_sfcOneLevelUnweightedInv`, `posDef_sfcOneLevelScalarInv`,
  `posDef_sfcTwoLevelAdditiveInv_unweighted`, `posDef_sfcTwoLevelAdditiveInv_scalar`,
  `posDef_sfcTwoLevelBalancedInv_unweighted`, `posDef_sfcTwoLevelBalancedInv_scalar`,
  `sfcTwoLevelBalancedInv_mul_mulVec_one`
- `sfcOneLevelMultiplicityInv_half_nat`, `sfcOneLevelScalarInv_eq_multiplicity_half_nat`,
  `sfcTwoLevelAdditiveInv_multiplicity_half_nat`,
  `sfcTwoLevelAdditiveInv_scalar_eq_multiplicity_half_nat`,
  `sfcTwoLevelBalancedInv_multiplicity_half_nat`,
  `sfcTwoLevelBalancedInv_scalar_eq_multiplicity_half_nat`,
  `sfcTwoLevelBalancedInv_half_nat_rayleigh_ratio_eq`, `not_isSymm_sfcMultiplicityInv_quarter`

## Source correspondence

- `method.tex`:
  - Lines 29–42, 75–83, 317–353, 401–416, ``, ``, ``,
    ``, ``, ``, ``,
    ``: `sfcOneLevelUnweightedInv`, `sfcOneLevelWeightedInv`,
    `sfcOneLevelMultiplicityInv`, `sfcOneLevelScalarInv`, `sfcTwoLevelAdditiveInv`,
    `sfcTwoLevelAdditiveInv_mulVec`, `sfcTwoLevelDeflatedInv`, `sfcTwoLevelBalancedInv`,
    `sfcTwoLevelBalancedInv_mulVec`, `posDef_sfcTwoLevelAdditiveInv_unweighted`,
    `posDef_sfcTwoLevelAdditiveInv_scalar`, `posDef_sfcTwoLevelBalancedInv_unweighted`,
    `posDef_sfcTwoLevelBalancedInv_scalar`, `sfcTwoLevelBalancedInv_mul_mulVec_one`,
    `not_isSymm_sfcMultiplicityInv_quarter`.
  - Lines 466–480: `sfcOneLevelMultiplicityInv_half_nat`,
    `sfcOneLevelScalarInv_eq_multiplicity_half_nat`, `isSymm_sfcOneLevelMultiplicityInv_half_nat`,
    `posDef_sfcOneLevelMultiplicityInv_half_nat`, `sfcTwoLevelAdditiveInv_multiplicity_half_nat`,
    `sfcTwoLevelAdditiveInv_scalar_eq_multiplicity_half_nat`,
    `isSymm_sfcTwoLevelAdditiveInv_multiplicity_half_nat`,
    `posDef_sfcTwoLevelAdditiveInv_multiplicity_half_nat`,
    `sfcTwoLevelBalancedInv_multiplicity_half_nat`,
    `sfcTwoLevelBalancedInv_scalar_eq_multiplicity_half_nat`,
    `isSymm_sfcTwoLevelBalancedInv_multiplicity_half_nat`,
    `posDef_sfcTwoLevelBalancedInv_multiplicity_half_nat`.
- `experiments.tex` (lines 55–108):
  `sfcTwoLevelBalancedInv_half_nat_rayleigh_ratio_eq`, `not_isSymm_sfcMultiplicityInv_quarter`.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2110_11211

private lemma dotProduct_mulVec_left_real {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) :
    dotProduct (M *ᵥ u) y = dotProduct u (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M,
    Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]

/-! ### 1. One- and Two-Level SFC Additive, Deflated, and Balanced Preconditioners -/

section SFCPreconditioners

section Definitions
variable {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Unweighted one-level SFC additive Schwarz preconditioner inverse `∑ i, R_iᵀ * A_i⁻¹ * R_i`. -/
noncomputable def sfcOneLevelUnweightedInv (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.additiveSchwarzPrecondInv (sfcFineRestriction σ P hP γ) (sfcLocalMatrix σ P hP γ A)
theorem sfcOneLevelUnweightedInv_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (A : Matrix V V ℝ) : sfcOneLevelUnweightedInv σ P hP γ A =
      Matrix.additiveSchwarzPrecondInv (sfcFineRestriction σ P hP γ)
        (sfcLocalMatrix σ P hP γ A) := by rfl

/-- Weighted one-level SFC Schwarz preconditioner inverse `∑ i, R_iᵀ * D_i * A_i⁻¹ * R_i`. -/
noncomputable def sfcOneLevelWeightedInv (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.weightedAdditiveSchwarzPrecondInv (sfcFineRestriction σ P hP γ) D
    (sfcLocalMatrix σ P hP γ A)
theorem sfcOneLevelWeightedInv_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) : sfcOneLevelWeightedInv σ P hP γ D A =
      Matrix.weightedAdditiveSchwarzPrecondInv (sfcFineRestriction σ P hP γ) D
        (sfcLocalMatrix σ P hP γ A) := by rfl
@[simp, grind =] theorem sfcOneLevelWeightedInv_one (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (A : Matrix V V ℝ) :
    sfcOneLevelWeightedInv σ P hP γ (fun _ ↦ 1) A = sfcOneLevelUnweightedInv σ P hP γ A := by
  rw [sfcOneLevelWeightedInv_def, sfcOneLevelUnweightedInv_def,
    Matrix.weightedAdditiveSchwarzPrecondInv_one_weight]

/-- Multiplicity-weighted (`D_i`) one-level SFC preconditioner inverse. -/
noncomputable def sfcOneLevelMultiplicityInv (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  sfcOneLevelWeightedInv σ P hP γ (sfcMultiplicityWeight σ P hP γ) A
theorem sfcOneLevelMultiplicityInv_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (A : Matrix V V ℝ) : sfcOneLevelMultiplicityInv σ P hP γ A =
      sfcOneLevelWeightedInv σ P hP γ (sfcMultiplicityWeight σ P hP γ) A := by rfl

/-- Scalar-weighted (`ω_i • 1`) one-level SFC preconditioner inverse (`1 ≤ P`, `P ≤ N`). -/
noncomputable def sfcOneLevelScalarInv (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N)
    (γ : ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  sfcOneLevelWeightedInv σ P hP γ (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A
theorem sfcOneLevelScalarInv_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) (γ : ℝ)
    (A : Matrix V V ℝ) : sfcOneLevelScalarInv σ P hP hPN γ A =
      sfcOneLevelWeightedInv σ P hP γ (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A := by rfl

/-- Two-level additive SFC Schwarz preconditioner inverse `R_0ᵀ * A_0⁻¹ * R_0 + C_{(1), D}^{-1}`. -/
noncomputable def sfcTwoLevelAdditiveInv (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (q : ℕ) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.twoLevelAdditiveSchwarzInv (sfcCoarseRestriction σ P q) A
    (sfcOneLevelWeightedInv σ P hP γ D A)
theorem sfcTwoLevelAdditiveInv_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (q : ℕ) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) : sfcTwoLevelAdditiveInv σ P hP q γ D A =
      Matrix.twoLevelAdditiveSchwarzInv (sfcCoarseRestriction σ P q) A
        (sfcOneLevelWeightedInv σ P hP γ D A) := by rfl
/-- **Parallel Bank–Holst coarse-plus-fine operator evaluation** for `sfcTwoLevelAdditiveInv`. -/
theorem sfcTwoLevelAdditiveInv_mulVec (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (q : ℕ) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) (g : V → ℝ) :
    sfcTwoLevelAdditiveInv σ P hP q γ D A *ᵥ g =
      (sfcCoarseRestriction σ P q)ᵀ *ᵥ
        ((sfcCoarseMatrix σ P q A)⁻¹ *ᵥ (sfcCoarseRestriction σ P q *ᵥ g)) +
      ∑ i : Fin P, (sfcFineRestriction σ P hP γ i)ᵀ *ᵥ
        (D i *ᵥ ((sfcLocalMatrix σ P hP γ A i)⁻¹ *ᵥ (sfcFineRestriction σ P hP γ i *ᵥ g))) := by
  rw [sfcTwoLevelAdditiveInv_def, Matrix.twoLevelAdditiveSchwarzInv_def, Matrix.add_mulVec,
    Matrix.galerkinCoarseInv_def, ← sfcCoarseMatrix_def, sfcOneLevelWeightedInv_def,
    Matrix.weightedAdditiveSchwarzPrecondInv_def, Matrix.sum_mulVec]
  congr 1
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Two-level deflated SFC Schwarz preconditioner inverse `Gᵀ * C_{(1), D}^{-1} + F`. -/
noncomputable def sfcTwoLevelDeflatedInv (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (q : ℕ) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.twoLevelDeflatedSchwarzInv (sfcCoarseRestriction σ P q) A
    (sfcOneLevelWeightedInv σ P hP γ D A)
theorem sfcTwoLevelDeflatedInv_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (q : ℕ) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) : sfcTwoLevelDeflatedInv σ P hP q γ D A =
      Matrix.twoLevelDeflatedSchwarzInv (sfcCoarseRestriction σ P q) A
        (sfcOneLevelWeightedInv σ P hP γ D A) := by rfl

/-- Mandel's two-level balanced SFC Schwarz inverse `Gᵀ * C_{(1), D}^{-1} * G + F`. -/
noncomputable def sfcTwoLevelBalancedInv (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (q : ℕ) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.balancedSchwarzPrecondInv (sfcCoarseRestriction σ P q) A
    (sfcOneLevelWeightedInv σ P hP γ D A)
theorem sfcTwoLevelBalancedInv_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (q : ℕ) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) : sfcTwoLevelBalancedInv σ P hP q γ D A =
      Matrix.balancedSchwarzPrecondInv (sfcCoarseRestriction σ P q) A
        (sfcOneLevelWeightedInv σ P hP γ D A) := by rfl
/-- **Deflated fine-plus-coarse operator evaluation** for `sfcTwoLevelBalancedInv`. -/
theorem sfcTwoLevelBalancedInv_mulVec (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (q : ℕ) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    (A : Matrix V V ℝ) (g : V → ℝ) :
    (sfcTwoLevelBalancedInv σ P hP q γ D A) *ᵥ g =
      (Matrix.coarseDeflationProj (sfcCoarseRestriction σ P q) A)ᵀ *ᵥ
        (sfcOneLevelWeightedInv σ P hP γ D A *ᵥ
          (Matrix.coarseDeflationProj (sfcCoarseRestriction σ P q) A *ᵥ g)) +
      (sfcCoarseRestriction σ P q)ᵀ *ᵥ
        ((sfcCoarseMatrix σ P q A)⁻¹ *ᵥ (sfcCoarseRestriction σ P q *ᵥ g)) := by
  rw [sfcTwoLevelBalancedInv_def, Matrix.balancedSchwarzPrecondInv_def, Matrix.add_mulVec,
    Matrix.galerkinCoarseInv_def, ← sfcCoarseMatrix_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
end Definitions

private lemma posDef_twoLevelAdditiveSchwarzInv {m₀ V : Type*} [Fintype m₀] [DecidableEq m₀]
    [Fintype V] {R₀ : Matrix m₀ V ℝ} {A M₁ : Matrix V V ℝ}
    (hA : A.PosDef) (hR₀ : Function.Injective R₀ᵀ.mulVec) (hM₁ : M₁.PosDef) :
    (Matrix.twoLevelAdditiveSchwarzInv R₀ A M₁).PosDef := by
  have hF_psd := Matrix.posSemidef_galerkinCoarseInv hA hR₀
  have hsym : (Matrix.twoLevelAdditiveSchwarzInv R₀ A M₁).IsSymm := by
    rw [Matrix.twoLevelAdditiveSchwarzInv_def]
    exact (Matrix.isSymm_galerkinCoarseInv R₀ hA.isHermitian.isSymm).add hM₁.isHermitian.isSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun x hx ↦ ?_
  rw [star_trivial, Matrix.twoLevelAdditiveSchwarzInv_def, Matrix.add_mulVec, dotProduct_add]
  have h1 : 0 ≤ dotProduct x (Matrix.galerkinCoarseInv R₀ A *ᵥ x) := by
    simpa only [star_trivial] using hF_psd.dotProduct_mulVec_nonneg x
  have h2 : 0 < dotProduct x (M₁ *ᵥ x) := by
    simpa only [star_trivial] using hM₁.dotProduct_mulVec_pos hx
  linarith

/-! ### 2. Symmetry, Positive Definiteness, and Coarse Constant Reproduction -/

section SymmetryAndPositivity
variable {N P q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
/-- Symmetry of `sfcOneLevelWeightedInv` for scalar subdomain weights `ω : Fin P → ℝ`. -/
theorem isSymm_sfcOneLevelWeightedInv_scalar (hP : 1 ≤ P) (σ : Fin N ≃ V) (γ : ℝ)
    (ω : Fin P → ℝ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcOneLevelWeightedInv σ P hP γ (fun i ↦ ω i • 1) A).IsSymm := by
  rw [sfcOneLevelWeightedInv_def]
  exact Matrix.isSymm_weightedAdditiveSchwarzPrecondInv_scalar ω (isSymm_sfcLocalMatrix σ P hP γ hA)
/-- Positive definiteness of `sfcOneLevelWeightedInv` for `0 < ω i` and positive definite `A`. -/
theorem posDef_sfcOneLevelWeightedInv_scalar (hP : 1 ≤ P) (σ : Fin N ≃ V) (γ : ℝ)
    {ω : Fin P → ℝ} (hω : ∀ i, 0 < ω i) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcOneLevelWeightedInv σ P hP γ (fun i ↦ ω i • 1) A).PosDef := by
  rw [sfcOneLevelWeightedInv_def]
  exact Matrix.posDef_weightedAdditiveSchwarzPrecondInv_scalar hω
    (posDef_sfcLocalMatrix σ P hP γ hA) (sfcFineRestriction_joint_ker_eq_zero hP σ γ)
/-- Symmetry of `sfcOneLevelUnweightedInv` for every `γ : ℝ` when `A` is symmetric. -/
theorem isSymm_sfcOneLevelUnweightedInv (hP : 1 ≤ P) (σ : Fin N ≃ V) (γ : ℝ)
    {A : Matrix V V ℝ} (hA : A.IsSymm) : (sfcOneLevelUnweightedInv σ P hP γ A).IsSymm := by
  simpa using isSymm_sfcOneLevelWeightedInv_scalar hP σ γ (fun _ ↦ (1 : ℝ)) hA
/-- Positive definiteness of `sfcOneLevelUnweightedInv` for every `γ : ℝ` when `A > 0`. -/
theorem posDef_sfcOneLevelUnweightedInv (hP : 1 ≤ P) (σ : Fin N ≃ V) (γ : ℝ)
    {A : Matrix V V ℝ} (hA : A.PosDef) : (sfcOneLevelUnweightedInv σ P hP γ A).PosDef := by
  simpa using posDef_sfcOneLevelWeightedInv_scalar hP σ γ (fun _ ↦ zero_lt_one) hA
/-- Symmetry of `sfcOneLevelScalarInv` (`ω_i`-weighted) for every `γ : ℝ` when `A` is symmetric. -/
theorem isSymm_sfcOneLevelScalarInv (hP : 1 ≤ P) (hPN : P ≤ N) (σ : Fin N ≃ V) (γ : ℝ)
    {A : Matrix V V ℝ} (hA : A.IsSymm) : (sfcOneLevelScalarInv σ P hP hPN γ A).IsSymm := by
  rw [sfcOneLevelScalarInv_def]; exact isSymm_sfcOneLevelWeightedInv_scalar hP σ γ _ hA
/-- Positive definiteness of `sfcOneLevelScalarInv` (`ω_i`-weighted) for every `γ : ℝ` (`A > 0`). -/
theorem posDef_sfcOneLevelScalarInv (hP : 1 ≤ P) (hPN : P ≤ N) (σ : Fin N ≃ V) (γ : ℝ)
    {A : Matrix V V ℝ} (hA : A.PosDef) : (sfcOneLevelScalarInv σ P hP hPN γ A).PosDef := by
  rw [sfcOneLevelScalarInv_def]
  exact posDef_sfcOneLevelWeightedInv_scalar hP σ γ (sfcScalarWeight_pos σ P hP hPN γ) hA
/-- Symmetry of the unweighted two-level additive SFC operator for every `γ : ℝ`. -/
theorem isSymm_sfcTwoLevelAdditiveInv_unweighted (hP : 1 ≤ P) (σ : Fin N ≃ V) (q : ℕ) (γ : ℝ)
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcTwoLevelAdditiveInv σ P hP q γ (fun _ ↦ 1) A).IsSymm := by
  rw [sfcTwoLevelAdditiveInv_def, Matrix.twoLevelAdditiveSchwarzInv_def, sfcOneLevelWeightedInv_one]
  exact (Matrix.isSymm_galerkinCoarseInv _ hA).add (isSymm_sfcOneLevelUnweightedInv hP σ γ hA)
/-- Positive definiteness of the unweighted two-level additive SFC operator for every `γ : ℝ`. -/
theorem posDef_sfcTwoLevelAdditiveInv_unweighted (hP : 1 ≤ P) (hq : 1 ≤ q) (hqN : q ≤ N / P)
    (σ : Fin N ≃ V) (γ : ℝ) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcTwoLevelAdditiveInv σ P hP q γ (fun _ ↦ 1) A).PosDef := by
  rw [sfcTwoLevelAdditiveInv_def, sfcOneLevelWeightedInv_one]
  exact posDef_twoLevelAdditiveSchwarzInv hA
    (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ)
    (posDef_sfcOneLevelUnweightedInv hP σ γ hA)
/-- Symmetry of the `ω_i`-weighted two-level additive SFC operator for every `γ : ℝ`. -/
theorem isSymm_sfcTwoLevelAdditiveInv_scalar (hP : 1 ≤ P) (hPN : P ≤ N) (σ : Fin N ≃ V) (q : ℕ)
    (γ : ℝ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcTwoLevelAdditiveInv σ P hP q γ
      (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A).IsSymm := by
  rw [sfcTwoLevelAdditiveInv_def, Matrix.twoLevelAdditiveSchwarzInv_def, ← sfcOneLevelScalarInv_def]
  exact (Matrix.isSymm_galerkinCoarseInv _ hA).add (isSymm_sfcOneLevelScalarInv hP hPN σ γ hA)
/-- Positive definiteness of the `ω_i`-weighted two-level additive SFC operator (`γ : ℝ`). -/
theorem posDef_sfcTwoLevelAdditiveInv_scalar (hP : 1 ≤ P) (hPN : P ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N / P) (σ : Fin N ≃ V) (γ : ℝ) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcTwoLevelAdditiveInv σ P hP q γ
      (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A).PosDef := by
  rw [sfcTwoLevelAdditiveInv_def, ← sfcOneLevelScalarInv_def]
  exact posDef_twoLevelAdditiveSchwarzInv hA
    (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ)
    (posDef_sfcOneLevelScalarInv hP hPN σ γ hA)
/-- Symmetry of the unweighted two-level balanced SFC operator for every `γ : ℝ`. -/
theorem isSymm_sfcTwoLevelBalancedInv_unweighted (hP : 1 ≤ P) (σ : Fin N ≃ V) (q : ℕ) (γ : ℝ)
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcTwoLevelBalancedInv σ P hP q γ (fun _ ↦ 1) A).IsSymm := by
  rw [sfcTwoLevelBalancedInv_def, sfcOneLevelWeightedInv_one]
  exact Matrix.isSymm_balancedSchwarzPrecondInv _ hA (isSymm_sfcOneLevelUnweightedInv hP σ γ hA)
/-- Positive definiteness of the unweighted two-level balanced SFC operator for every `γ : ℝ`. -/
theorem posDef_sfcTwoLevelBalancedInv_unweighted (hP : 1 ≤ P) (hq : 1 ≤ q) (hqN : q ≤ N / P)
    (σ : Fin N ≃ V) (γ : ℝ) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcTwoLevelBalancedInv σ P hP q γ (fun _ ↦ 1) A).PosDef := by
  rw [sfcTwoLevelBalancedInv_def, sfcOneLevelWeightedInv_one]
  exact Matrix.posDef_balancedSchwarzPrecondInv hA
    (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ)
    (posDef_sfcOneLevelUnweightedInv hP σ γ hA)
/-- Symmetry of the `ω_i`-weighted two-level balanced SFC operator for every `γ : ℝ`. -/
theorem isSymm_sfcTwoLevelBalancedInv_scalar (hP : 1 ≤ P) (hPN : P ≤ N) (σ : Fin N ≃ V) (q : ℕ)
    (γ : ℝ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcTwoLevelBalancedInv σ P hP q γ
      (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A).IsSymm := by
  rw [sfcTwoLevelBalancedInv_def, ← sfcOneLevelScalarInv_def]
  exact Matrix.isSymm_balancedSchwarzPrecondInv _ hA (isSymm_sfcOneLevelScalarInv hP hPN σ γ hA)
/-- Positive definiteness of the `ω_i`-weighted two-level balanced SFC operator (`γ : ℝ`). -/
theorem posDef_sfcTwoLevelBalancedInv_scalar (hP : 1 ≤ P) (hPN : P ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N / P) (σ : Fin N ≃ V) (γ : ℝ) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcTwoLevelBalancedInv σ P hP q γ
      (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A).PosDef := by
  rw [sfcTwoLevelBalancedInv_def, ← sfcOneLevelScalarInv_def]
  exact Matrix.posDef_balancedSchwarzPrecondInv hA
    (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ)
    (posDef_sfcOneLevelScalarInv hP hPN σ γ hA)
/-- Coarse constant unit-eigenvalue reproduction for `sfcTwoLevelBalancedInv`. -/
theorem sfcTwoLevelBalancedInv_mul_mulVec_one (hP : 1 ≤ P) (hq : 1 ≤ q) (hqN : q ≤ N / P)
    (σ : Fin N ≃ V) (γ : ℝ)
    (D : ∀ i : Fin P, Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)
    {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcTwoLevelBalancedInv σ P hP q γ D A * A) *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  rw [← sfcCoarseRestriction_transpose_mulVec_one hP hq σ, sfcTwoLevelBalancedInv_def]
  exact Matrix.balancedSchwarzPrecondInv_mul_mulVec_restriction_transpose hA
    (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ) _ _
end SymmetryAndPositivity

/-! ### 3. Half-Integer Rescaling and Balanced Rayleigh Condition-Ratio Equivalence -/

section HalfIntegerRescaling
variable {N P q n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
/-- **Half-integer rescaling of one-level `D_i`-weighted SFC Schwarz**: for `1 ≤ P` and
`n ≤ P - 1`, at `γ = n / 2` one has `C_{(1), D}^{-1} = (2 * γ + 1)⁻¹ • C_{(1)}^{-1}`. -/
theorem sfcOneLevelMultiplicityInv_half_nat (hP : 1 ≤ P) (hn : n ≤ P - 1) (σ : Fin N ≃ V)
    (A : Matrix V V ℝ) : sfcOneLevelMultiplicityInv σ P hP ((n : ℝ) / 2) A =
      (2 * ((n : ℝ) / 2) + 1)⁻¹ • sfcOneLevelUnweightedInv σ P hP ((n : ℝ) / 2) A := by
  rw [sfcOneLevelMultiplicityInv_def, sfcOneLevelWeightedInv_def,
    funext (sfcMultiplicityWeight_half_nat hP hn σ),
    Matrix.weightedAdditiveSchwarzPrecondInv_smul_one_weight, ← sfcOneLevelUnweightedInv_def]
/-- At `γ = n / 2` (`n ≤ P - 1`), `ω_i`-weighted and `D_i`-weighted one-level SFC coincide. -/
theorem sfcOneLevelScalarInv_eq_multiplicity_half_nat (hP : 1 ≤ P) (hPN : P ≤ N) (hn : n ≤ P - 1)
    (σ : Fin N ≃ V) (A : Matrix V V ℝ) :
    sfcOneLevelScalarInv σ P hP hPN ((n : ℝ) / 2) A =
      sfcOneLevelMultiplicityInv σ P hP ((n : ℝ) / 2) A := by
  rw [sfcOneLevelScalarInv_def, sfcOneLevelMultiplicityInv_def]; congr 1; funext i
  exact (sfcMultiplicityWeight_eq_sfcScalarWeight_half_nat hP hPN hn σ i).1.symm
/-- At `γ = n / 2` (`n ≤ P - 1`), `sfcOneLevelMultiplicityInv` is symmetric (`A.IsSymm`). -/
theorem isSymm_sfcOneLevelMultiplicityInv_half_nat (hP : 1 ≤ P) (hn : n ≤ P - 1) (σ : Fin N ≃ V)
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcOneLevelMultiplicityInv σ P hP ((n : ℝ) / 2) A).IsSymm := by
  rw [sfcOneLevelMultiplicityInv_half_nat hP hn σ A]
  exact (isSymm_sfcOneLevelUnweightedInv hP σ ((n : ℝ) / 2) hA).smul _
/-- At `γ = n / 2` (`n ≤ P - 1`), `sfcOneLevelMultiplicityInv` is positive definite (`A > 0`). -/
theorem posDef_sfcOneLevelMultiplicityInv_half_nat (hP : 1 ≤ P) (hn : n ≤ P - 1) (σ : Fin N ≃ V)
    {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcOneLevelMultiplicityInv σ P hP ((n : ℝ) / 2) A).PosDef := by
  rw [sfcOneLevelMultiplicityInv_half_nat hP hn σ A]
  exact (posDef_sfcOneLevelUnweightedInv hP σ ((n : ℝ) / 2) hA).smul (by positivity)
/-- **Half-integer rescaling of two-level additive `D_i`-weighted SFC Schwarz** (`n ≤ P - 1`). -/
theorem sfcTwoLevelAdditiveInv_multiplicity_half_nat (hP : 1 ≤ P) (hn : n ≤ P - 1)
    (σ : Fin N ≃ V) (q : ℕ) (A : Matrix V V ℝ) :
    sfcTwoLevelAdditiveInv σ P hP q ((n : ℝ) / 2) (sfcMultiplicityWeight σ P hP ((n : ℝ) / 2)) A =
      Matrix.galerkinCoarseInv (sfcCoarseRestriction σ P q) A +
        (2 * ((n : ℝ) / 2) + 1)⁻¹ • sfcOneLevelUnweightedInv σ P hP ((n : ℝ) / 2) A := by
  rw [sfcTwoLevelAdditiveInv_def, Matrix.twoLevelAdditiveSchwarzInv_def,
    ← sfcOneLevelMultiplicityInv_def, sfcOneLevelMultiplicityInv_half_nat hP hn σ A]
/-- At `γ = n / 2` (`n ≤ P - 1`), `ω_i`-weighted and `D_i`-weighted additive SFC coincide. -/
theorem sfcTwoLevelAdditiveInv_scalar_eq_multiplicity_half_nat (hP : 1 ≤ P) (hPN : P ≤ N)
    (hn : n ≤ P - 1) (σ : Fin N ≃ V) (q : ℕ) (A : Matrix V V ℝ) :
    sfcTwoLevelAdditiveInv σ P hP q ((n : ℝ) / 2)
        (fun i ↦ sfcScalarWeight σ P hP hPN ((n : ℝ) / 2) i • 1) A =
      sfcTwoLevelAdditiveInv σ P hP q ((n : ℝ) / 2)
        (sfcMultiplicityWeight σ P hP ((n : ℝ) / 2)) A := by
  rw [sfcTwoLevelAdditiveInv_def, sfcTwoLevelAdditiveInv_def, ← sfcOneLevelScalarInv_def,
    ← sfcOneLevelMultiplicityInv_def, sfcOneLevelScalarInv_eq_multiplicity_half_nat hP hPN hn σ A]
/-- Symmetry of two-level additive `D_i`-weighted SFC at `γ = n / 2` (`n ≤ P - 1`). -/
theorem isSymm_sfcTwoLevelAdditiveInv_multiplicity_half_nat (hP : 1 ≤ P) (hn : n ≤ P - 1)
    (σ : Fin N ≃ V) (q : ℕ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcTwoLevelAdditiveInv σ P hP q ((n : ℝ) / 2)
      (sfcMultiplicityWeight σ P hP ((n : ℝ) / 2)) A).IsSymm := by
  rw [sfcTwoLevelAdditiveInv_multiplicity_half_nat hP hn σ q A]
  exact (Matrix.isSymm_galerkinCoarseInv _ hA).add
    ((isSymm_sfcOneLevelUnweightedInv hP σ ((n : ℝ) / 2) hA).smul _)
/-- At `γ = n / 2` (`n ≤ P - 1`), two-level additive `D_i`-weighted SFC is positive definite. -/
theorem posDef_sfcTwoLevelAdditiveInv_multiplicity_half_nat (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hqN : q ≤ N / P) (hn : n ≤ P - 1) (σ : Fin N ≃ V) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcTwoLevelAdditiveInv σ P hP q ((n : ℝ) / 2)
      (sfcMultiplicityWeight σ P hP ((n : ℝ) / 2)) A).PosDef := by
  rw [sfcTwoLevelAdditiveInv_def, ← sfcOneLevelMultiplicityInv_def]
  exact posDef_twoLevelAdditiveSchwarzInv hA
    (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ)
    (posDef_sfcOneLevelMultiplicityInv_half_nat hP hn σ hA)
/-- **Half-integer rescaling of two-level balanced `D_i`-weighted SFC Schwarz** (`n ≤ P - 1`). -/
theorem sfcTwoLevelBalancedInv_multiplicity_half_nat (hP : 1 ≤ P) (hn : n ≤ P - 1)
    (σ : Fin N ≃ V) (q : ℕ) (A : Matrix V V ℝ) :
    sfcTwoLevelBalancedInv σ P hP q ((n : ℝ) / 2) (sfcMultiplicityWeight σ P hP ((n : ℝ) / 2)) A =
      (2 * ((n : ℝ) / 2) + 1)⁻¹ •
        ((Matrix.coarseDeflationProj (sfcCoarseRestriction σ P q) A)ᵀ *
          sfcOneLevelUnweightedInv σ P hP ((n : ℝ) / 2) A *
          Matrix.coarseDeflationProj (sfcCoarseRestriction σ P q) A) +
      Matrix.galerkinCoarseInv (sfcCoarseRestriction σ P q) A := by
  rw [sfcTwoLevelBalancedInv_def, ← sfcOneLevelMultiplicityInv_def,
    sfcOneLevelMultiplicityInv_half_nat hP hn σ A, Matrix.balancedSchwarzPrecondInv_smul_fine]
/-- At `γ = n / 2` (`n ≤ P - 1`), `ω_i`-weighted and `D_i`-weighted balanced SFC coincide. -/
theorem sfcTwoLevelBalancedInv_scalar_eq_multiplicity_half_nat (hP : 1 ≤ P) (hPN : P ≤ N)
    (hn : n ≤ P - 1) (σ : Fin N ≃ V) (q : ℕ) (A : Matrix V V ℝ) :
    sfcTwoLevelBalancedInv σ P hP q ((n : ℝ) / 2)
        (fun i ↦ sfcScalarWeight σ P hP hPN ((n : ℝ) / 2) i • 1) A =
      sfcTwoLevelBalancedInv σ P hP q ((n : ℝ) / 2)
        (sfcMultiplicityWeight σ P hP ((n : ℝ) / 2)) A := by
  rw [sfcTwoLevelBalancedInv_def, sfcTwoLevelBalancedInv_def, ← sfcOneLevelScalarInv_def,
    ← sfcOneLevelMultiplicityInv_def, sfcOneLevelScalarInv_eq_multiplicity_half_nat hP hPN hn σ A]
/-- Symmetry of two-level balanced `D_i`-weighted SFC at `γ = n / 2` (`n ≤ P - 1`). -/
theorem isSymm_sfcTwoLevelBalancedInv_multiplicity_half_nat (hP : 1 ≤ P) (hn : n ≤ P - 1)
    (σ : Fin N ≃ V) (q : ℕ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcTwoLevelBalancedInv σ P hP q ((n : ℝ) / 2)
      (sfcMultiplicityWeight σ P hP ((n : ℝ) / 2)) A).IsSymm := by
  rw [sfcTwoLevelBalancedInv_def, ← sfcOneLevelMultiplicityInv_def]
  exact Matrix.isSymm_balancedSchwarzPrecondInv _ hA
    (isSymm_sfcOneLevelMultiplicityInv_half_nat hP hn σ hA)
/-- At `γ = n / 2` (`n ≤ P - 1`), two-level balanced `D_i`-weighted SFC is positive definite. -/
theorem posDef_sfcTwoLevelBalancedInv_multiplicity_half_nat (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hqN : q ≤ N / P) (hn : n ≤ P - 1) (σ : Fin N ≃ V) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (sfcTwoLevelBalancedInv σ P hP q ((n : ℝ) / 2)
      (sfcMultiplicityWeight σ P hP ((n : ℝ) / 2)) A).PosDef := by
  rw [sfcTwoLevelBalancedInv_def, ← sfcOneLevelMultiplicityInv_def]
  exact Matrix.posDef_balancedSchwarzPrecondInv hA
    (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ)
    (posDef_sfcOneLevelMultiplicityInv_half_nat hP hn σ hA)

/-- **Balanced condition-ratio equivalence across unweighted, `ω_i`-weighted, and `D_i`-weighted
SFC Schwarz at `γ = n / 2`**: when `0 < μ_min ≤ 1` and `1 ≤ (n + 1)⁻¹ * μ_max` on `ker(R_0 * A)`,
all three balanced variants share the exact extreme Rayleigh quotient ratio `μ_max / μ_min`. -/
theorem sfcTwoLevelBalancedInv_half_nat_rayleigh_ratio_eq (hP : 1 ≤ P) (hPN : P ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N / P) (hn : n ≤ P - 1) (σ : Fin N ≃ V) {A : Matrix V V ℝ} (hA : A.PosDef)
    {μ_min μ_max : ℝ} (hμ_pos : 0 < μ_min) (hμ_min_le : μ_min ≤ 1)
    (hμ_max_ge : 1 ≤ ((n : ℝ) + 1)⁻¹ * μ_max)
    (hlo : ∀ w : V → ℝ, (sfcCoarseRestriction σ P q * A) *ᵥ w = 0 →
      μ_min * dotProduct w (A *ᵥ w) ≤
        dotProduct (A *ᵥ w) (sfcOneLevelUnweightedInv σ P hP ((n : ℝ) / 2) A *ᵥ (A *ᵥ w)))
    (hhi : ∀ w : V → ℝ, (sfcCoarseRestriction σ P q * A) *ᵥ w = 0 →
      dotProduct (A *ᵥ w) (sfcOneLevelUnweightedInv σ P hP ((n : ℝ) / 2) A *ᵥ (A *ᵥ w)) ≤
        μ_max * dotProduct w (A *ᵥ w))
    {w_min w_max : V → ℝ} (hw_min : w_min ≠ 0)
    (hker_min : (sfcCoarseRestriction σ P q * A) *ᵥ w_min = 0)
    (hatt_min : dotProduct (A *ᵥ w_min)
        (sfcOneLevelUnweightedInv σ P hP ((n : ℝ) / 2) A *ᵥ (A *ᵥ w_min)) =
      μ_min * dotProduct w_min (A *ᵥ w_min))
    (hw_max : w_max ≠ 0) (hker_max : (sfcCoarseRestriction σ P q * A) *ᵥ w_max = 0)
    (hatt_max : dotProduct (A *ᵥ w_max)
        (sfcOneLevelUnweightedInv σ P hP ((n : ℝ) / 2) A *ᵥ (A *ᵥ w_max)) =
      μ_max * dotProduct w_max (A *ᵥ w_max)) :
    let γ := (n : ℝ) / 2
    let S_unw := Matrix.precondRayleighQuotient
      (sfcTwoLevelBalancedInv σ P hP q γ (fun _ ↦ 1) A) A '' {x | x ≠ 0}
    let S_om := Matrix.precondRayleighQuotient
      (sfcTwoLevelBalancedInv σ P hP q γ
        (fun i ↦ sfcScalarWeight σ P hP hPN γ i • 1) A) A '' {x | x ≠ 0}
    let S_mul := Matrix.precondRayleighQuotient
      (sfcTwoLevelBalancedInv σ P hP q γ (sfcMultiplicityWeight σ P hP γ) A) A '' {x | x ≠ 0}
    sSup S_mul / sInf S_mul = μ_max / μ_min ∧
      sSup S_om / sInf S_om = μ_max / μ_min ∧
      sSup S_unw / sInf S_unw = μ_max / μ_min := by
  intro γ S_unw S_om S_mul; have : Nonempty (Fin P × Fin q) := ⟨(⟨0, hP⟩, ⟨0, hq⟩)⟩
  let α : ℝ := (2 * γ + 1)⁻¹
  have hα_eq : α = ((n : ℝ) + 1)⁻¹ := by dsimp [α, γ]; congr 1; ring
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_le_one : α ≤ 1 := by
    rw [hα_eq]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmin1 : max μ_min (α * μ_min) ≤ 1 :=
    max_le hμ_min_le ((mul_le_of_le_one_left hμ_pos.le hα_le_one).trans hμ_min_le)
  have hmax1 : 1 ≤ min μ_max (α * μ_max) := by
    have hα_max : 1 ≤ α * μ_max := by rwa [hα_eq]
    exact le_min (hα_max.trans (mul_le_of_le_one_left (by nlinarith) hα_le_one)) hα_max
  have ⟨_, _, _, _, _, hrat_mul, hrat_eq⟩ :=
    Matrix.balancedSchwarzPrecondInv_smul_rayleigh_extremes_and_ratio (α := α)
      hA (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ) hμ_pos hα_pos hmin1 hmax1
      hlo hhi hw_min hker_min hatt_min hw_max hker_max hatt_max
  have hM_mul : sfcTwoLevelBalancedInv σ P hP q γ (sfcMultiplicityWeight σ P hP γ) A =
      Matrix.balancedSchwarzPrecondInv (sfcCoarseRestriction σ P q) A
        (α • sfcOneLevelUnweightedInv σ P hP γ A) := by
    rw [sfcTwoLevelBalancedInv_def, ← sfcOneLevelMultiplicityInv_def,
      sfcOneLevelMultiplicityInv_half_nat hP hn σ A]
  have hM_unw : sfcTwoLevelBalancedInv σ P hP q γ (fun _ ↦ 1) A =
      Matrix.balancedSchwarzPrecondInv (sfcCoarseRestriction σ P q) A
        (sfcOneLevelUnweightedInv σ P hP γ A) := by
    rw [sfcTwoLevelBalancedInv_def, sfcOneLevelWeightedInv_one]
  have hSmul_eq : S_mul = Matrix.precondRayleighQuotient
      (Matrix.balancedSchwarzPrecondInv (sfcCoarseRestriction σ P q) A
        (α • sfcOneLevelUnweightedInv σ P hP γ A)) A '' {x | x ≠ 0} := by simp only [S_mul, hM_mul]
  have hSunw_eq : S_unw = Matrix.precondRayleighQuotient
      (Matrix.balancedSchwarzPrecondInv (sfcCoarseRestriction σ P q) A
        (sfcOneLevelUnweightedInv σ P hP γ A)) A '' {x | x ≠ 0} := by simp only [S_unw, hM_unw]
  have hSom_eq : S_om = S_mul := by
    dsimp only [S_om, S_mul]
    rw [sfcTwoLevelBalancedInv_scalar_eq_multiplicity_half_nat hP hPN hn σ q A]
  rw [hSom_eq, hSmul_eq, hSunw_eq]
  exact ⟨hrat_mul, hrat_mul, hrat_eq.symm.trans hrat_mul⟩

end HalfIntegerRescaling

/-! ### 4. Non-Half-Integer Non-Symmetry Counterexample (`γ = 1 / 4`) -/

section NonHalfIntegerNonSymmetry

private lemma balancedBlock_and_overlap_six_three :
    balancedBlock 6 3 0 = {0, 1} ∧ balancedBlock 6 3 1 = {2, 3} ∧ balancedBlock 6 3 2 = {4, 5} ∧
      sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) 0 = {0, 1, 5} ∧
      sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) 1 = {1, 2, 3} ∧
      sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) 2 = {3, 4, 5} := by
  have hs : ∀ k : Fin 3, balancedBlockSize 6 3 k = 2 := balancedBlockSize_of_dvd (by decide)
  have ho1 : balancedBlockOffset 6 3 1 = 2 := by
    rw [balancedBlockOffset_def,
      show (Finset.univ.filter fun j : Fin 3 ↦ j < 1) = {0} by decide, Finset.sum_singleton, hs 0]
  have ho2 : balancedBlockOffset 6 3 2 = 4 := by
    rw [balancedBlockOffset_def,
      show (Finset.univ.filter fun j : Fin 3 ↦ j < 2) = {0, 1} by decide,
      Finset.sum_pair (by decide), hs 0, hs 1]
  have hb0 : balancedBlock 6 3 0 = {0, 1} := by
    ext x; rw [mem_balancedBlock, balancedBlockOffset_zero, hs 0]; fin_cases x <;> decide
  have hb1 : balancedBlock 6 3 1 = {2, 3} := by
    ext x; rw [mem_balancedBlock, ho1, hs 1]; fin_cases x <;> decide
  have hb2 : balancedBlock 6 3 2 = {4, 5} := by
    ext x; rw [mem_balancedBlock, ho2, hs 2]; fin_cases x <;> decide
  have hfq : ⌊(1 / 4 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hfm : ⌊(1 / 4 : ℝ) * (2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hcm : ⌈(1 / 4 : ℝ) * (2 : ℝ)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by decide)]; push_cast; norm_num
  have hhd : ∀ k : Fin 3, balancedBlockHead 6 3 k (1 / 4) = ∅ := fun k ↦ by
    ext x; rw [mem_balancedBlockHead, hs k, Nat.cast_ofNat, hfm, Nat.zero_min, add_zero,
      mem_balancedBlock]; simp; omega
  have ht0 : balancedBlockTail 6 3 0 (1 / 4) = {1} := by
    ext x; rw [mem_balancedBlockTail, hb0, balancedBlockOffset_zero, hs 0, Nat.cast_ofNat, hcm]
    fin_cases x <;> decide
  have ht1 : balancedBlockTail 6 3 1 (1 / 4) = {3} := by
    ext x; rw [mem_balancedBlockTail, hb1, ho1, hs 1, Nat.cast_ofNat, hcm]; fin_cases x <;> decide
  have ht2 : balancedBlockTail 6 3 2 (1 / 4) = {5} := by
    ext x; rw [mem_balancedBlockTail, hb2, ho2, hs 2, Nat.cast_ofNat, hcm]; fin_cases x <;> decide
  have hsub : ∀ i : Fin 3, sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) i =
      balancedBlock 6 3 i ∪ balancedBlockTail 6 3 (sfcCyclicShift (by decide) i (-1)) (1 / 4) :=
    fun i ↦ by ext x; simp only [mem_sfcOverlapSubdomain, Equiv.refl_symm, Equiv.refl_apply,
      sfcOverlapBlock_def, hfq, show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide,
      Finset.biUnion_empty, Finset.union_empty, Nat.cast_zero, neg_zero, zero_sub, sub_zero, hhd]
  refine ⟨hb0, hb1, hb2, ?_, ?_, ?_⟩
  · rw [hsub 0, hb0, show sfcCyclicShift (by decide) (0 : Fin 3) (-1) = 2 from
      Fin.ext (Int.natCast_inj.mp (by rw [val_sfcCyclicShift]; decide)), ht2]; decide
  · rw [hsub 1, hb1, show sfcCyclicShift (by decide) (1 : Fin 3) (-1) = 0 from
      Fin.ext (Int.natCast_inj.mp (by rw [val_sfcCyclicShift]; decide)), ht0]; decide
  · rw [hsub 2, hb2, show sfcCyclicShift (by decide) (2 : Fin 3) (-1) = 1 from
      Fin.ext (Int.natCast_inj.mp (by rw [val_sfcCyclicShift]; decide)), ht1]; decide

private noncomputable def quarterSubdomain1Equiv :
    Fin 3 ≃ sfcOverlapSubdomain (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4) 1 where
  toFun k := match k with
    | ⟨0, _⟩ => ⟨1, by rw [balancedBlock_and_overlap_six_three.2.2.2.2.1]; decide⟩
    | ⟨1, _⟩ => ⟨2, by rw [balancedBlock_and_overlap_six_three.2.2.2.2.1]; decide⟩
    | ⟨2, _⟩ => ⟨3, by rw [balancedBlock_and_overlap_six_three.2.2.2.2.1]; decide⟩
  invFun u := if u.1 = 1 then 0 else if u.1 = 2 then 1 else 2
  left_inv k := by fin_cases k <;> decide
  right_inv := fun ⟨v, hv⟩ ↦ by
    apply Subtype.ext; rw [balancedBlock_and_overlap_six_three.2.2.2.2.1] at hv
    fin_cases v <;> simp_all

/-- **Non-symmetry of `D_i`-weighted one-level, two-level additive, and two-level balanced SFC
Schwarz operators at non-half-integer `γ = 1 / 4`** (`V = Fin 6`, `P = 3`, `q = 1`,
`A = Matrix.dirichletLaplacian1D 6 1`). -/
theorem not_isSymm_sfcMultiplicityInv_quarter :
    let hP : 1 ≤ 3 := by decide
    let σ := Equiv.refl (Fin 6)
    let A := Matrix.dirichletLaplacian1D 6 1
    let D := sfcMultiplicityWeight σ 3 hP (1 / 4)
    A.PosDef ∧
      ¬ (sfcOneLevelMultiplicityInv σ 3 hP (1 / 4) A).IsSymm ∧
      ¬ (sfcTwoLevelAdditiveInv σ 3 hP 1 (1 / 4) D A).IsSymm ∧
      ¬ (sfcTwoLevelBalancedInv σ 3 hP 1 (1 / 4) D A).IsSymm := by
  let σ := Equiv.refl (Fin 6); let A := Matrix.dirichletLaplacian1D 6 1
  let R := sfcFineRestriction σ 3 (by decide) (1 / 4)
  let D := sfcMultiplicityWeight σ 3 (by decide) (1 / 4)
  let R₀ := sfcCoarseRestriction σ 3 1
  let M₁ := sfcOneLevelMultiplicityInv σ 3 (by decide) (1 / 4) A
  have hA_pd : A.PosDef := Matrix.posDef_dirichletLaplacian1D 6 one_ne_zero
  have ⟨hblk0, hblk1, hblk2, hΩ0, hΩ1, hΩ2⟩ := balancedBlock_and_overlap_six_three
  let y₁ : Fin 6 → ℝ := ![1, -1, 0, 0, 0, 0]; let y₂ : Fin 6 → ℝ := ![0, 0, 1, -1, 0, 0]
  have hR0_y2 : R 0 *ᵥ y₂ = 0 := by
    ext ⟨v, hv⟩; rw [sfcFineRestriction_mulVec_apply, Pi.zero_apply]; rw [hΩ0] at hv
    fin_cases v <;> simp [y₂] at hv ⊢
  have hR2_y1 : R 2 *ᵥ y₁ = 0 := by
    ext ⟨v, hv⟩; rw [sfcFineRestriction_mulVec_apply, Pi.zero_apply]; rw [hΩ2] at hv
    fin_cases v <;> simp [y₁] at hv ⊢
  have hcnt : ∀ (v : Fin 6) (S : Finset (Fin 3)),
      (v ∈ ({0, 1, 5} : Finset (Fin 6)) ↔ (0 : Fin 3) ∈ S) →
      (v ∈ ({1, 2, 3} : Finset (Fin 6)) ↔ (1 : Fin 3) ∈ S) →
      (v ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ (2 : Fin 3) ∈ S) →
      sfcOverlapCount σ 3 (by decide) (1 / 4) v = S.card := fun v S h0 h1 h2 ↦ by
    rw [sfcOverlapCount_def]; congr 1; ext i; fin_cases i
    · rw [Finset.mem_filter]; change _ ∧ v ∈ sfcOverlapSubdomain _ 3 _ (1 / 4) 0 ↔ _
      rw [hΩ0]; simp [h0]
    · rw [Finset.mem_filter]; change _ ∧ v ∈ sfcOverlapSubdomain _ 3 _ (1 / 4) 1 ↔ _
      rw [hΩ1]; simp [h1]
    · rw [Finset.mem_filter]; change _ ∧ v ∈ sfcOverlapSubdomain _ 3 _ (1 / 4) 2 ↔ _
      rw [hΩ2]; simp [h2]
  have hc1 : sfcOverlapCount σ 3 (by decide) (1 / 4) 1 = 2 :=
    hcnt 1 {0, 1} (by decide) (by decide) (by decide)
  have hc2 : sfcOverlapCount σ 3 (by decide) (1 / 4) 2 = 1 :=
    hcnt 2 {1} (by decide) (by decide) (by decide)
  have hc3 : sfcOverlapCount σ 3 (by decide) (1 / 4) 3 = 2 :=
    hcnt 3 {1, 2} (by decide) (by decide) (by decide)
  let P3inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => 3 / 4 | ⟨0, _⟩, ⟨1, _⟩ => 1 / 2 | ⟨0, _⟩, ⟨2, _⟩ => 1 / 4
    | ⟨1, _⟩, ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩, ⟨1, _⟩ => 1     | ⟨1, _⟩, ⟨2, _⟩ => 1 / 2
    | ⟨2, _⟩, ⟨0, _⟩ => 1 / 4 | ⟨2, _⟩, ⟨1, _⟩ => 1 / 2 | ⟨2, _⟩, ⟨2, _⟩ => 3 / 4
  have hP_pos : 1 ≤ 3 := by decide
  have hA1_inv : (sfcLocalMatrix σ 3 hP_pos (1 / 4) A 1)⁻¹ =
      P3inv.submatrix quarterSubdomain1Equiv.symm quarterSubdomain1Equiv.symm := by
    refine Matrix.inv_eq_right_inv ?_; ext u w
    obtain ⟨a, rfl⟩ := quarterSubdomain1Equiv.surjective u
    obtain ⟨b, rfl⟩ := quarterSubdomain1Equiv.surjective w
    rw [Matrix.mul_apply, Matrix.one_apply, ← quarterSubdomain1Equiv.sum_comp]
    simp_rw [sfcLocalMatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    fin_cases a <;> fin_cases b <;>
      norm_num [Fin.sum_univ_three, quarterSubdomain1Equiv, P3inv, A,
        Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hdot_M1 : ∀ u v : Fin 6 → ℝ, dotProduct u (M₁ *ᵥ v) =
      ∑ i : Fin 3, dotProduct (R i *ᵥ u)
        ((D i * (sfcLocalMatrix σ 3 hP_pos (1 / 4) A i)⁻¹) *ᵥ (R i *ᵥ v)) := fun u v ↦ by
    dsimp only [M₁, R, D]
    rw [sfcOneLevelMultiplicityInv_def, sfcOneLevelWeightedInv_def,
      Matrix.weightedAdditiveSchwarzPrecondInv_def, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_assoc ((sfcFineRestriction _ _ _ _ i)ᵀ),
      Matrix.mul_assoc ((sfcFineRestriction _ _ _ _ i)ᵀ), ← Matrix.mulVec_mulVec,
      dotProduct_comm, dotProduct_mulVec_left_real, Matrix.transpose_transpose,
      dotProduct_comm, Matrix.mulVec_mulVec]
  have hR1_app : ∀ (u : Fin 6 → ℝ) (k : Fin 3),
      (R 1 *ᵥ u) (quarterSubdomain1Equiv k) = u (quarterSubdomain1Equiv k).1 :=
    fun u _ ↦ sfcFineRestriction_mulVec_apply _ _ _ _ _ u _
  have heval1 : ∀ u v : Fin 6 → ℝ,
      dotProduct (R 1 *ᵥ u) ((D 1 * (sfcLocalMatrix σ 3 hP_pos (1 / 4) A 1)⁻¹) *ᵥ (R 1 *ᵥ v)) =
        ∑ k : Fin 3, u (quarterSubdomain1Equiv k).1 *
          ((sfcOverlapCount σ 3 hP_pos (1 / 4) (quarterSubdomain1Equiv k).1 : ℝ)⁻¹ *
            ∑ m : Fin 3, P3inv k m * v (quarterSubdomain1Equiv m).1) := fun u v ↦ by
    rw [hA1_inv, ← Matrix.mulVec_mulVec]
    have hD_vec : ∀ w : sfcOverlapSubdomain σ 3 hP_pos (1 / 4) 1 → ℝ,
        (D 1 *ᵥ w) = fun z ↦ (sfcOverlapCount σ 3 hP_pos (1 / 4) z.1 : ℝ)⁻¹ * w z :=
      fun w ↦ by funext z; dsimp only [D]; rw [sfcMultiplicityWeight_def, Matrix.mulVec_diagonal]
    rw [hD_vec, dotProduct, ← quarterSubdomain1Equiv.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hR1_app, Matrix.mulVec, dotProduct, ← quarterSubdomain1Equiv.sum_comp]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hR1_app]
  have hval12 : dotProduct y₁ (M₁ *ᵥ y₂) = -1 / 8 := by
    rw [hdot_M1, Fin.sum_univ_three, hR0_y2, hR2_y1, Matrix.mulVec_zero, dotProduct_zero,
      zero_dotProduct, zero_add, add_zero, heval1]
    simp only [Fin.sum_univ_three, quarterSubdomain1Equiv, Equiv.coe_fn_mk, P3inv,
      Matrix.of_apply, y₁, y₂, hc1, hc2, hc3]
    norm_num
  have hval21 : dotProduct y₂ (M₁ *ᵥ y₁) = -3 / 8 := by
    rw [hdot_M1, Fin.sum_univ_three, hR0_y2, hR2_y1, Matrix.mulVec_zero, dotProduct_zero,
      zero_dotProduct, zero_add, add_zero, heval1]
    simp only [Fin.sum_univ_three, quarterSubdomain1Equiv, Equiv.coe_fn_mk, P3inv,
      Matrix.of_apply, y₁, y₂, hc1, hc2, hc3]
    norm_num
  have hcoarse_ker : ∀ y : Fin 6 → ℝ, y 0 + y 1 = 0 → y 2 + y 3 = 0 → y 4 + y 5 = 0 →
      R₀ *ᵥ y = 0 := fun y h01 h23 h45 ↦ by
    dsimp only [R₀, σ]
    ext ⟨i, m⟩; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]; fin_cases m; fin_cases i
    · change ∑ v : Fin 6, sfcCoarseRestriction _ 3 1 (0, 0) v * y v = 0
      simp only [sfcCoarseRestriction_apply, sfcCoarseSubdomain_one, mem_sfcDisjointSubdomain,
        Equiv.refl_symm, hblk0, Fin.sum_univ_six]; simp; linarith
    · change ∑ v : Fin 6, sfcCoarseRestriction _ 3 1 (1, 0) v * y v = 0
      simp only [sfcCoarseRestriction_apply, sfcCoarseSubdomain_one, mem_sfcDisjointSubdomain,
        Equiv.refl_symm, hblk1, Fin.sum_univ_six]; simp; linarith
    · change ∑ v : Fin 6, sfcCoarseRestriction _ 3 1 (2, 0) v * y v = 0
      simp only [sfcCoarseRestriction_apply, sfcCoarseSubdomain_one, mem_sfcDisjointSubdomain,
        Equiv.refl_symm, hblk2, Fin.sum_univ_six]; simp; linarith
  have hker1 : R₀ *ᵥ y₁ = 0 := hcoarse_ker y₁ (by simp [y₁]) (by simp [y₁]) (by simp [y₁])
  have hker2 : R₀ *ᵥ y₂ = 0 := hcoarse_ker y₂ (by simp [y₂]) (by simp [y₂]) (by simp [y₂])
  have hF_zero : ∀ {y : Fin 6 → ℝ}, R₀ *ᵥ y = 0 →
      Matrix.galerkinCoarseInv R₀ A *ᵥ y = 0 ∧ Matrix.coarseDeflationProj R₀ A *ᵥ y = y :=
    fun {y} hy ↦ by
      have hFy : Matrix.galerkinCoarseInv R₀ A *ᵥ y = 0 := by
        rw [Matrix.galerkinCoarseInv_def, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
      exact ⟨hFy, by rw [Matrix.coarseDeflationProj_def, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hFy, Matrix.mulVec_zero, sub_zero]⟩
  have hF_symm : (Matrix.galerkinCoarseInv R₀ A).IsSymm :=
    Matrix.isSymm_galerkinCoarseInv _ hA_pd.isHermitian.isSymm
  refine ⟨hA_pd, fun hs1 ↦ ?_, fun hs2 ↦ ?_, fun hs_bal ↦ ?_⟩
  · have hcomm : dotProduct y₁ (M₁ *ᵥ y₂) = dotProduct y₂ (M₁ *ᵥ y₁) := hs1.dotProduct_mulVec_comm
    linarith [hval12, hval21]
  · rw [sfcTwoLevelAdditiveInv_def, Matrix.twoLevelAdditiveSchwarzInv_def,
      ← sfcOneLevelMultiplicityInv_def] at hs2
    have hcomm : dotProduct y₁ ((Matrix.galerkinCoarseInv R₀ A + M₁) *ᵥ y₂) =
      dotProduct y₂ ((Matrix.galerkinCoarseInv R₀ A + M₁) *ᵥ y₁) := hs2.dotProduct_mulVec_comm
    have hF_comm : dotProduct y₁ (Matrix.galerkinCoarseInv R₀ A *ᵥ y₂) =
        dotProduct y₂ (Matrix.galerkinCoarseInv R₀ A *ᵥ y₁) := hF_symm.dotProduct_mulVec_comm
    simp only [Matrix.add_mulVec, dotProduct_add] at hcomm; linarith [hval12, hval21, hF_comm]
  · have hcomm : dotProduct y₁ (sfcTwoLevelBalancedInv σ 3 (by decide) 1 (1 / 4) D A *ᵥ y₂) =
      dotProduct y₂ (sfcTwoLevelBalancedInv σ 3 (by decide) 1 (1 / 4) D A *ᵥ y₁) :=
      hs_bal.dotProduct_mulVec_comm
    have ⟨hFy1, hGy1⟩ := hF_zero hker1; have ⟨hFy2, hGy2⟩ := hF_zero hker2
    have hbal_eval : ∀ {u v : Fin 6 → ℝ},
        Matrix.galerkinCoarseInv R₀ A *ᵥ v = 0 → Matrix.coarseDeflationProj R₀ A *ᵥ u = u →
        Matrix.coarseDeflationProj R₀ A *ᵥ v = v →
        dotProduct u (sfcTwoLevelBalancedInv σ 3 (by decide) 1 (1 / 4) D A *ᵥ v) =
          dotProduct u (M₁ *ᵥ v) := fun {u v} hFv hGu hGv ↦ by
      dsimp only [M₁, R₀, D]
      rw [sfcTwoLevelBalancedInv_def, ← sfcOneLevelMultiplicityInv_def,
        Matrix.balancedSchwarzPrecondInv_def, Matrix.add_mulVec, hFv, add_zero, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec_left_real,
        Matrix.transpose_transpose, dotProduct_comm, hGu, ← Matrix.mulVec_mulVec, hGv]
    linarith [hcomm, hbal_eval hFy2 hGy1 hGy2, hbal_eval hFy1 hGy2 hGy1, hval12, hval21]

end NonHalfIntegerNonSymmetry
end SFCPreconditioners

end Papers.arxiv_2110_11211
