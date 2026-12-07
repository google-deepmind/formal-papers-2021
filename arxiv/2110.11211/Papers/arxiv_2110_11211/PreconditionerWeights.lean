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

public import PaperLib.NumericalAnalysis.LinearAlgebra.BalancedSchwarz
public import Papers.arxiv_2110_11211.SFCOverlap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subdomain Restrictions, Galerkin Matrices, and Partition-of-Unity Weightings

Formalizes the algebraic subdomain restriction and extension operators, fine and coarse Galerkin
stiffness matrices, the Nicolaides `q = 1` coarse-space identification, the multiplicity and
scalar subdomain weightings `D_i` and `ω_i`, half-integer uniformity of both weight families
(Lemma 3.1), and loss of the partition-of-unity property for scalar weights at non-half-integer
overlap from Section 3 (`method.tex`) of M. Griebel, M. A. Schweitzer, and L. Troska, *"A
dimension-oblivious domain decomposition method based on space-filling curves"*, SISC 2023
(`arXiv:2110.11211v3`) under standard Lean axioms:

1. **Subdomain restrictions, Galerkin subproblems, and Nicolaides `q = 1` bridge**: canonical
   binary restriction `Papers.arxiv_2110_11211.subdomainRestriction`, fine-level SFC restriction
   `Papers.arxiv_2110_11211.sfcFineRestriction` with trivial joint kernel, positive definite
   local and coarse Galerkin matrices `Papers.arxiv_2110_11211.sfcLocalMatrix` and
   `Papers.arxiv_2110_11211.sfcCoarseMatrix`, disjoint partition of unity on non-overlapping SFC
   subdomains, and entrywise/submatrix recovery of `Matrix.nicolaidesCoarseRestriction` at `q = 1`.
2. **Multiplicity weights `D_i` and scalar weights `ω_i`**: diagonal multiplicity weights
   `Papers.arxiv_2110_11211.sfcMultiplicityWeight` forming an exact algebraic partition of unity
   for every `γ : ℝ` and bijection `σ`, together with per-subdomain maximal scalar weights
   `Papers.arxiv_2110_11211.sfcScalarWeight` dominating `D_i` entrywise and lying in `[P⁻¹, 1]`.
3. **Half-integer uniformity and non-half-integer partition-of-unity loss**: uniform coincidence
   `D_i = ω_i • 1 = (2 * γ + 1)⁻¹ • 1` at every half-integer overlap `γ = n / 2` (`n ≤ P - 1`)
   retaining the exact partition of unity for `ω_i • 1`, contrasted with strict partition-of-unity
   failure whenever a single subdomain has non-uniform overlap counts (witnessed at `γ = 1 / 4`).

## Main declarations

- `Papers.arxiv_2110_11211.subdomainRestriction`,
  `Papers.arxiv_2110_11211.subdomainRestriction_mulVec_apply`,
  `Papers.arxiv_2110_11211.subdomainRestriction_transpose_mulVec_apply`,
  `Papers.arxiv_2110_11211.subdomainRestriction_transpose_mulVec_injective`,
  `Papers.arxiv_2110_11211.subdomainRestriction_transpose_mul_self`,
  `Papers.arxiv_2110_11211.subdomainRestriction_mul_transpose`,
  `Papers.arxiv_2110_11211.subdomainRestriction_galerkin_apply`,
  `Papers.arxiv_2110_11211.posDef_subdomainGalerkin`
- `Papers.arxiv_2110_11211.sfcFineRestriction`,
  `Papers.arxiv_2110_11211.sfcFineRestriction_joint_ker_eq_zero`,
  `Papers.arxiv_2110_11211.sfcLocalMatrix`, `Papers.arxiv_2110_11211.isSymm_sfcLocalMatrix`,
  `Papers.arxiv_2110_11211.posDef_sfcLocalMatrix`,
  `Papers.arxiv_2110_11211.sfcCoarseMatrix`, `Papers.arxiv_2110_11211.isSymm_sfcCoarseMatrix`,
  `Papers.arxiv_2110_11211.posDef_sfcCoarseMatrix`
- `Papers.arxiv_2110_11211.isAlgebraicPartitionOfUnity_sfcDisjointSubdomain`,
  `Papers.arxiv_2110_11211.sfcCoarseSubdomain_one`,
  `Papers.arxiv_2110_11211.sfcCoarseRestriction_one_eq_nicolaides`,
  `Papers.arxiv_2110_11211.sfcCoarseRestriction_one_submatrix_eq_nicolaides`
- `Papers.arxiv_2110_11211.sfcMultiplicityWeight`,
  `Papers.arxiv_2110_11211.posDef_sfcMultiplicityWeight`,
  `Papers.arxiv_2110_11211.isAlgebraicPartitionOfUnity_sfcMultiplicityWeight`,
  `Papers.arxiv_2110_11211.sfcScalarWeight`,
  `Papers.arxiv_2110_11211.exists_mem_sfcMultiplicityWeight_eq_sfcScalarWeight`,
  `Papers.arxiv_2110_11211.sfcMultiplicityWeight_le_sfcScalarWeight`
- `Papers.arxiv_2110_11211.sfcMultiplicityWeight_half_nat`,
  `Papers.arxiv_2110_11211.sfcMultiplicityWeight_half_nat_eq_inv_add_one`,
  `Papers.arxiv_2110_11211.sfcScalarWeight_half_nat`,
  `Papers.arxiv_2110_11211.sfcMultiplicityWeight_eq_sfcScalarWeight_half_nat`,
  `Papers.arxiv_2110_11211.isAlgebraicPartitionOfUnity_sfcScalarWeight_half_nat`,
  `Papers.arxiv_2110_11211.not_isAlgebraicPartitionOfUnity_sfcScalarWeight_of_count_ne`,
  `Papers.arxiv_2110_11211.not_isAlgebraicPartitionOfUnity_sfcScalarWeight_quarter`

## Source correspondence

- `method.tex`:
  - Lines 29–42 & 311–315, ``, ``, ``: `subdomainRestriction`,
    `subdomainRestriction_mulVec_apply`, `subdomainRestriction_transpose_mulVec_apply`,
    `subdomainRestriction_mul_transpose`, `subdomainRestriction_transpose_mulVec_injective`,
    `subdomainRestriction_transpose_mul_self`, `subdomainRestriction_galerkin_apply`,
    `posDef_subdomainGalerkin`, `sfcFineRestriction`, `sfcFineRestriction_joint_ker_eq_zero`,
    `sfcLocalMatrix`, `isSymm_sfcLocalMatrix`, `posDef_sfcLocalMatrix`, `sfcCoarseMatrix`,
    `isSymm_sfcCoarseMatrix`, `posDef_sfcCoarseMatrix`.
  - Lines 68–73 & 284–308: `isAlgebraicPartitionOfUnity_sfcDisjointSubdomain`,
    `sfcCoarseSubdomain_one`, `sfcCoarseRestriction_one_eq_nicolaides`,
    `sfcCoarseRestriction_one_submatrix_eq_nicolaides`.
  - Lines 317–351, ``, ``, ``: `sfcMultiplicityWeight`,
    `isAlgebraicPartitionOfUnity_sfcMultiplicityWeight`, `sfcScalarWeight`,
    `exists_mem_sfcMultiplicityWeight_eq_sfcScalarWeight`,
    `sfcMultiplicityWeight_le_sfcScalarWeight`,
    `not_isAlgebraicPartitionOfUnity_sfcScalarWeight_of_count_ne`,
    `not_isAlgebraicPartitionOfUnity_sfcScalarWeight_quarter`.
  - Lines 458–466, ``: `sfcMultiplicityWeight_half_nat`,
    `sfcMultiplicityWeight_half_nat_eq_inv_add_one`, `sfcScalarWeight_half_nat`,
    `sfcMultiplicityWeight_eq_sfcScalarWeight_half_nat`,
    `isAlgebraicPartitionOfUnity_sfcScalarWeight_half_nat`.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2110_11211

/-! ### 1. Subdomain Restriction, Galerkin Subproblems, and Nicolaides `q = 1` Bridge -/

section SubdomainRestriction

section BasicRestriction
variable {V : Type*} [DecidableEq V]

/-- Canonical binary restriction matrix `R_S : Matrix S V ℝ` onto a finite subset `S : Finset V`. -/
def subdomainRestriction (S : Finset V) : Matrix S V ℝ :=
  Matrix.of fun u v ↦ if u.1 = v then 1 else 0

/-- Definitional unfolding of `subdomainRestriction`. -/
theorem subdomainRestriction_def (S : Finset V) :
    subdomainRestriction S = Matrix.of fun u v ↦ if u.1 = v then 1 else 0 := by rfl

@[simp, grind =] theorem subdomainRestriction_apply (S : Finset V) (u : S) (v : V) :
    subdomainRestriction S u v = if u.1 = v then 1 else 0 := by rfl

/-- Extension-by-zero action of `(subdomainRestriction S)ᵀ` on local vectors `y : S → ℝ`. -/
@[simp, grind =] theorem subdomainRestriction_transpose_mulVec_apply (S : Finset V) (y : S → ℝ)
    (v : V) : ((subdomainRestriction S)ᵀ *ᵥ y) v = if hv : v ∈ S then y ⟨v, hv⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceDIte]
    exact (Finset.sum_eq_single ⟨v, hv⟩
      (fun u _ huv ↦ by have hne : u.1 ≠ v := fun h ↦ huv (Subtype.ext h); simp [hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
  · simp only [hv, ↓reduceDIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : u.1 ≠ v := fun h ↦ hv (h ▸ u.2)
    simp [hne]

/-- Full column rank of `(subdomainRestriction S)ᵀ`: extension by zero is injective on `S → ℝ`. -/
theorem subdomainRestriction_transpose_mulVec_injective (S : Finset V) :
    Function.Injective (subdomainRestriction S)ᵀ.mulVec := by
  intro y₁ y₂ heq
  exact funext fun u ↦ by simpa [u.2] using congr_fun heq u.1

private lemma subdomainRestriction_transpose_mul_diagonal_mul (S : Finset V) (d : S → ℝ) :
    (subdomainRestriction S)ᵀ * Matrix.diagonal d * subdomainRestriction S =
      Matrix.diagonal fun v ↦ if hv : v ∈ S then d ⟨v, hv⟩ else 0 := by
  have hleft : (subdomainRestriction S)ᵀ * Matrix.diagonal d =
      Matrix.of fun v u ↦ if u.1 = v then d u else 0 := by
    ext v u; rw [Matrix.mul_diagonal]; simp
  rw [hleft]; ext v₁ v₂
  by_cases hv : v₁ = v₂
  · subst hv; rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    by_cases hmem : v₁ ∈ S
    · simp only [hmem, ↓reduceDIte, Matrix.of_apply, subdomainRestriction_apply]
      exact (Finset.sum_eq_single ⟨v₁, hmem⟩
        (fun u _ hu ↦ by have hne : u.1 ≠ v₁ := fun h ↦ hu (Subtype.ext h); simp [hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
    · simp only [hmem, ↓reduceDIte, Matrix.of_apply, subdomainRestriction_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : u.1 ≠ v₁ := fun h ↦ hmem (h ▸ u.2)
      simp [hne]
  · rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ hv]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Matrix.of_apply, subdomainRestriction_apply]
    by_cases hu : u.1 = v₁ <;> simp [hu, hv]

/-- Diagonal projection identity `R_Sᵀ * R_S = diag(1_S)`. -/
theorem subdomainRestriction_transpose_mul_self (S : Finset V) :
    (subdomainRestriction S)ᵀ * subdomainRestriction S =
      Matrix.diagonal fun v ↦ if v ∈ S then 1 else 0 := by
  rw [← Matrix.mul_one (subdomainRestriction S)ᵀ, ← Matrix.diagonal_one,
    subdomainRestriction_transpose_mul_diagonal_mul]
  congr 1

end BasicRestriction

section FintypeRestriction
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restriction action `(subdomainRestriction S *ᵥ x) u = x u.1` on global vectors `x : V → ℝ`. -/
@[simp, grind =] theorem subdomainRestriction_mulVec_apply (S : Finset V) (x : V → ℝ) (u : S) :
    (subdomainRestriction S *ᵥ x) u = x u.1 := by
  simp [Matrix.mulVec, dotProduct]

/-- Row-orthonormality `R_S * R_Sᵀ = 1` of `subdomainRestriction`. -/
@[simp] theorem subdomainRestriction_mul_transpose (S : Finset V) :
    subdomainRestriction S * (subdomainRestriction S)ᵀ = 1 := by
  ext u w; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases huw : u = w
  · subst huw; simp
  · have hne : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
    simp only [huw, ↓reduceIte, subdomainRestriction_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : u.1 = v
    · subst hv; simp [Ne.symm hne]
    · simp [hv]

/-- Principal-submatrix identity: `(R_S * A * R_Sᵀ) u w = A u.1 w.1`. -/
@[simp, grind =] theorem subdomainRestriction_galerkin_apply (S : Finset V) (A : Matrix V V ℝ)
    (u w : S) : (subdomainRestriction S * A * (subdomainRestriction S)ᵀ) u w = A u.1 w.1 := by
  rw [Matrix.mul_apply]; simp [Matrix.mul_apply]

/-- Positive definiteness of any principal Galerkin submatrix `R_S * A * R_Sᵀ` when `A > 0`. -/
theorem posDef_subdomainGalerkin (S : Finset V) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (subdomainRestriction S * A * (subdomainRestriction S)ᵀ).PosDef := by
  exact Matrix.posDef_galerkinLocalMatrix hA (subdomainRestriction_transpose_mulVec_injective S)

end FintypeRestriction

section SFCFineBasic
variable {N : ℕ} {V : Type*} [DecidableEq V] (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
  (i : Fin P)

/-- Fine-level restriction matrix `R_i : Matrix (sfcOverlapSubdomain σ P hP γ i) V ℝ` onto `Ω_i`. -/
noncomputable def sfcFineRestriction : Matrix (sfcOverlapSubdomain σ P hP γ i) V ℝ :=
  subdomainRestriction (sfcOverlapSubdomain σ P hP γ i)

/-- Definitional unfolding of `sfcFineRestriction`. -/
theorem sfcFineRestriction_def :
    sfcFineRestriction σ P hP γ i = subdomainRestriction (sfcOverlapSubdomain σ P hP γ i) := by
  rfl

@[simp, grind =] theorem sfcFineRestriction_apply (u : sfcOverlapSubdomain σ P hP γ i) (v : V) :
    sfcFineRestriction σ P hP γ i u v = if u.1 = v then 1 else 0 := by rfl

@[simp, grind =] theorem sfcFineRestriction_transpose_mulVec_apply
    (y : sfcOverlapSubdomain σ P hP γ i → ℝ) (v : V) :
    ((sfcFineRestriction σ P hP γ i)ᵀ *ᵥ y) v =
      if hv : v ∈ sfcOverlapSubdomain σ P hP γ i then y ⟨v, hv⟩ else 0 := by
  exact subdomainRestriction_transpose_mulVec_apply _ y v

/-- Extension by zero from any enlarged SFC subdomain `Ω_i` is injective. -/
theorem sfcFineRestriction_transpose_mulVec_injective :
    Function.Injective (sfcFineRestriction σ P hP γ i)ᵀ.mulVec := by
  exact subdomainRestriction_transpose_mulVec_injective _

end SFCFineBasic

section SFCFineFintype
variable {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

@[simp, grind =] theorem sfcFineRestriction_mulVec_apply (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P)
    (γ : ℝ) (i : Fin P) (x : V → ℝ) (u : sfcOverlapSubdomain σ P hP γ i) :
    (sfcFineRestriction σ P hP γ i *ᵥ x) u = x u.1 := by
  exact subdomainRestriction_mulVec_apply _ x u

@[simp] theorem sfcFineRestriction_mul_transpose (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (i : Fin P) : sfcFineRestriction σ P hP γ i * (sfcFineRestriction σ P hP γ i)ᵀ = 1 := by
  exact subdomainRestriction_mul_transpose _

/-- **Trivial joint kernel of SFC fine restrictions**: for `1 ≤ P`, any global vector `x : V → ℝ`
whose restriction to every enlarged SFC subdomain `Ω_i` vanishes is identically zero. -/
theorem sfcFineRestriction_joint_ker_eq_zero {P : ℕ} (hP : 1 ≤ P) (σ : Fin N ≃ V) (γ : ℝ)
    (x : V → ℝ) (hx : ∀ i : Fin P, sfcFineRestriction σ P hP γ i *ᵥ x = 0) : x = 0 := by
  funext v
  have hv : v ∈ Finset.univ.biUnion (sfcOverlapSubdomain σ P hP γ) := by
    rw [biUnion_sfcOverlapSubdomain hP σ γ]; exact Finset.mem_univ v
  rcases Finset.mem_biUnion.mp hv with ⟨i, -, hvi⟩
  simpa using congr_fun (hx i) ⟨v, hvi⟩

/-- Local Galerkin stiffness matrix `A_i = R_i * A * R_iᵀ` on the `i`-th enlarged SFC subdomain. -/
noncomputable def sfcLocalMatrix (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (A : Matrix V V ℝ)
    (i : Fin P) : Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ :=
  sfcFineRestriction σ P hP γ i * A * (sfcFineRestriction σ P hP γ i)ᵀ

/-- Definitional unfolding of `sfcLocalMatrix`. -/
theorem sfcLocalMatrix_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (A : Matrix V V ℝ)
    (i : Fin P) : sfcLocalMatrix σ P hP γ A i =
      sfcFineRestriction σ P hP γ i * A * (sfcFineRestriction σ P hP γ i)ᵀ := by rfl

@[simp, grind =] theorem sfcLocalMatrix_apply (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (A : Matrix V V ℝ) (i : Fin P) (u w : sfcOverlapSubdomain σ P hP γ i) :
    sfcLocalMatrix σ P hP γ A i u w = A u.1 w.1 := by
  exact subdomainRestriction_galerkin_apply _ A u w

/-- Every local Galerkin matrix `sfcLocalMatrix σ P hP γ A i` is symmetric when `A` is symmetric. -/
theorem isSymm_sfcLocalMatrix (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) {A : Matrix V V ℝ}
    (hA : A.IsSymm) (i : Fin P) : (sfcLocalMatrix σ P hP γ A i).IsSymm := by
  rw [Matrix.IsSymm, sfcLocalMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Every local Galerkin matrix `sfcLocalMatrix σ P hP γ A i` is positive definite when `A > 0`. -/
theorem posDef_sfcLocalMatrix (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) {A : Matrix V V ℝ}
    (hA : A.PosDef) (i : Fin P) : (sfcLocalMatrix σ P hP γ A i).PosDef := by
  exact posDef_subdomainGalerkin _ hA

/-- Algebraic coarse Galerkin stiffness matrix `A_0 = R_0 * A * R_0ᵀ` on `Fin P × Fin q`. -/
def sfcCoarseMatrix (σ : Fin N ≃ V) (P q : ℕ) (A : Matrix V V ℝ) :
    Matrix (Fin P × Fin q) (Fin P × Fin q) ℝ :=
  sfcCoarseRestriction σ P q * A * (sfcCoarseRestriction σ P q)ᵀ

/-- Definitional unfolding of `sfcCoarseMatrix`. -/
theorem sfcCoarseMatrix_def (σ : Fin N ≃ V) (P q : ℕ) (A : Matrix V V ℝ) :
    sfcCoarseMatrix σ P q A = sfcCoarseRestriction σ P q * A * (sfcCoarseRestriction σ P q)ᵀ := by
  rfl

@[simp, grind =] theorem sfcCoarseMatrix_zero (σ : Fin N ≃ V) (P q : ℕ) :
    sfcCoarseMatrix σ P q 0 = 0 := by
  simp [sfcCoarseMatrix_def]

/-- Symmetry of `sfcCoarseMatrix` when `A` is symmetric. -/
theorem isSymm_sfcCoarseMatrix (σ : Fin N ≃ V) (P q : ℕ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (sfcCoarseMatrix σ P q A).IsSymm := by
  rw [Matrix.IsSymm, sfcCoarseMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Positive definiteness of `sfcCoarseMatrix` when `1 ≤ P`, `1 ≤ q`, `q ≤ N / P`, and `A > 0`. -/
theorem posDef_sfcCoarseMatrix {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) (hqN : q ≤ N / P)
    (σ : Fin N ≃ V) {A : Matrix V V ℝ} (hA : A.PosDef) : (sfcCoarseMatrix σ P q A).PosDef := by
  exact Matrix.posDef_galerkinLocalMatrix hA
    (sfcCoarseRestriction_transpose_mulVec_injective hP hq hqN σ)

end SFCFineFintype

section NicolaidesBridge

/-- For `1 ≤ P`, the non-overlapping SFC restrictions onto `sfcDisjointSubdomain σ P i` with unit
weights `fun _ ↦ 1` form an algebraic partition of unity on `V`. -/
theorem isAlgebraicPartitionOfUnity_sfcDisjointSubdomain {N P : ℕ} {V : Type*} [DecidableEq V]
    (hP : 1 ≤ P) (σ : Fin N ≃ V) :
    Matrix.IsAlgebraicPartitionOfUnity
      (fun i : Fin P ↦ subdomainRestriction (sfcDisjointSubdomain σ P i))
      (fun i ↦ (1 : Matrix (sfcDisjointSubdomain σ P i) (sfcDisjointSubdomain σ P i) ℝ)) := by
  rw [Matrix.isAlgebraicPartitionOfUnity_iff]
  have hterm : ∀ i : Fin P,
      (subdomainRestriction (sfcDisjointSubdomain σ P i))ᵀ *
        (1 : Matrix (sfcDisjointSubdomain σ P i) (sfcDisjointSubdomain σ P i) ℝ) *
        subdomainRestriction (sfcDisjointSubdomain σ P i) =
      Matrix.diagonal fun v ↦ if v ∈ sfcDisjointSubdomain σ P i then (1 : ℝ) else 0 := fun i ↦ by
    rw [Matrix.mul_one, subdomainRestriction_transpose_mul_self]
  simp_rw [hterm]; ext v₁ v₂; rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hv : v₁ = v₂
  · subst hv; simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
    obtain ⟨i₀, hi₀, -⟩ := existsUnique_mem_balancedBlock hP (σ.symm v₁)
    have hmem : v₁ ∈ sfcDisjointSubdomain σ P i₀ := mem_sfcDisjointSubdomain.mpr hi₀
    rw [Finset.sum_eq_single i₀]
    · simp [hmem]
    · intro i _ hne; simp [Finset.disjoint_left.mp (disjoint_sfcDisjointSubdomain σ hne.symm) hmem]
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  · simp [hv]

/-- At `q = 1` coarse DOF per subdomain, `Ω̃_{i, 0}` coincides with `sfcDisjointSubdomain σ P i`. -/
@[simp, grind =] theorem sfcCoarseSubdomain_one {N P : ℕ} {V : Type*} (σ : Fin N ≃ V) (i : Fin P)
    (m : Fin 1) : sfcCoarseSubdomain σ P 1 i m = sfcDisjointSubdomain σ P i := by
  classical
  have hm : m = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _; subst hm
  have hbi := biUnion_sfcCoarseSubdomain_subblock (le_rfl : 1 ≤ 1) σ i
  have huniv : (Finset.univ : Finset (Fin 1)) = {⟨0, Nat.zero_lt_one⟩} := by
    ext x; simp [Subsingleton.elim x ⟨0, Nat.zero_lt_one⟩]
  rwa [huniv, Finset.singleton_biUnion] at hbi

/-- **Nicolaides `q = 1` coarse-space bridge (entrywise)**: row `(i, 0)` of
`sfcCoarseRestriction σ P 1` equals row `i` of `Matrix.nicolaidesCoarseRestriction` on `{Ω̃_i}`. -/
theorem sfcCoarseRestriction_one_eq_nicolaides {N P : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Fin N ≃ V) (i : Fin P) (v : V) :
    sfcCoarseRestriction σ P 1 (i, ⟨0, Nat.zero_lt_one⟩) v =
      Matrix.nicolaidesCoarseRestriction
        (fun k : Fin P ↦ subdomainRestriction (sfcDisjointSubdomain σ P k))
        (fun k ↦ (1 : Matrix (sfcDisjointSubdomain σ P k) (sfcDisjointSubdomain σ P k) ℝ))
        i v := by
  rw [sfcCoarseRestriction_apply, sfcCoarseSubdomain_one, Matrix.nicolaidesCoarseRestriction_apply,
    Matrix.mul_one, subdomainRestriction_transpose_mul_self, Matrix.mulVec_diagonal]
  simp

/-- **Nicolaides `q = 1` coarse-space bridge (submatrix form)**: reindexing rows of
`sfcCoarseRestriction σ P 1` along `i ↦ (i, 0)` recovers `Matrix.nicolaidesCoarseRestriction`. -/
theorem sfcCoarseRestriction_one_submatrix_eq_nicolaides {N P : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (σ : Fin N ≃ V) :
    (sfcCoarseRestriction σ P 1).submatrix (fun i : Fin P ↦ (i, ⟨0, Nat.zero_lt_one⟩)) id =
      Matrix.nicolaidesCoarseRestriction
        (fun k : Fin P ↦ subdomainRestriction (sfcDisjointSubdomain σ P k))
        (fun k ↦ (1 : Matrix (sfcDisjointSubdomain σ P k) (sfcDisjointSubdomain σ P k) ℝ)) := by
  ext i v; exact sfcCoarseRestriction_one_eq_nicolaides σ i v

end NicolaidesBridge
end SubdomainRestriction

/-! ### 2. Multiplicity Weights `D_i`, Scalar Weights `ω_i`, and Half-Integer Uniformity -/

section PartitionWeights

section MultiplicityWeight
variable {N : ℕ} {V : Type*} [DecidableEq V]

/-- Diagonal multiplicity weight matrix `D_i : Matrix Ω_i Ω_i ℝ` with diagonal entries equal to
`(sfcOverlapCount σ P hP γ u.1)⁻¹`. -/
noncomputable def sfcMultiplicityWeight (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) :
    Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ :=
  Matrix.diagonal fun u ↦ (sfcOverlapCount σ P hP γ u.1 : ℝ)⁻¹

/-- Definitional unfolding of `sfcMultiplicityWeight`. -/
theorem sfcMultiplicityWeight_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) :
    sfcMultiplicityWeight σ P hP γ i =
      Matrix.diagonal fun u ↦ (sfcOverlapCount σ P hP γ u.1 : ℝ)⁻¹ := by rfl

@[simp, grind =] theorem sfcMultiplicityWeight_apply_same (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P)
    (γ : ℝ) (i : Fin P) (u : sfcOverlapSubdomain σ P hP γ i) :
    sfcMultiplicityWeight σ P hP γ i u u = (sfcOverlapCount σ P hP γ u.1 : ℝ)⁻¹ := by
  simp [sfcMultiplicityWeight_def]

/-- Off-diagonal entries of `sfcMultiplicityWeight` vanish. -/
theorem sfcMultiplicityWeight_apply_of_ne (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (i : Fin P) {u w : sfcOverlapSubdomain σ P hP γ i} (huw : u ≠ w) :
    sfcMultiplicityWeight σ P hP γ i u w = 0 := by
  simp [sfcMultiplicityWeight_def, huw]

/-- Every diagonal entry of `sfcMultiplicityWeight` is strictly positive (`sfcOverlapCount ≥ 1`). -/
theorem sfcMultiplicityWeight_diag_pos (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (i : Fin P) (u : sfcOverlapSubdomain σ P hP γ i) :
    0 < sfcMultiplicityWeight σ P hP γ i u u := by
  rw [sfcMultiplicityWeight_apply_same]
  exact inv_pos.mpr (Nat.cast_pos.mpr (sfcOverlapCount_pos σ P hP γ u.1))

/-- Every diagonal entry of `sfcMultiplicityWeight` is bounded below by `P⁻¹`. -/
theorem inv_le_sfcMultiplicityWeight_diag (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (i : Fin P) (u : sfcOverlapSubdomain σ P hP γ i) :
    (P : ℝ)⁻¹ ≤ sfcMultiplicityWeight σ P hP γ i u u := by
  rw [sfcMultiplicityWeight_apply_same]
  exact inv_anti₀ (Nat.cast_pos.mpr (sfcOverlapCount_pos σ P hP γ u.1))
    (Nat.cast_le.mpr (sfcOverlapCount_le σ P hP γ u.1))

/-- Every diagonal entry of `sfcMultiplicityWeight` is at most `1`. -/
theorem sfcMultiplicityWeight_diag_le_one (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ)
    (i : Fin P) (u : sfcOverlapSubdomain σ P hP γ i) :
    sfcMultiplicityWeight σ P hP γ i u u ≤ 1 := by
  rw [sfcMultiplicityWeight_apply_same]
  exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (sfcOverlapCount_pos σ P hP γ u.1))

/-- `sfcMultiplicityWeight σ P hP γ i` is symmetric. -/
theorem isSymm_sfcMultiplicityWeight (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) :
    (sfcMultiplicityWeight σ P hP γ i).IsSymm := by
  rw [sfcMultiplicityWeight_def]; exact Matrix.isSymm_diagonal _

/-- `sfcMultiplicityWeight σ P hP γ i` is symmetric positive definite. -/
theorem posDef_sfcMultiplicityWeight (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (γ : ℝ) (i : Fin P) :
    (sfcMultiplicityWeight σ P hP γ i).PosDef := by
  rw [sfcMultiplicityWeight_def, Matrix.posDef_diagonal_iff]
  exact fun u ↦ inv_pos.mpr (Nat.cast_pos.mpr (sfcOverlapCount_pos σ P hP γ u.1))

/-- **Exact fine-level partition of unity**: for all `1 ≤ P`, all real overlap parameters `γ : ℝ`,
and every bijection `σ : Fin N ≃ V`, `∑ i, R_iᵀ * D_i * R_i = 1`. -/
theorem isAlgebraicPartitionOfUnity_sfcMultiplicityWeight {P : ℕ} (hP : 1 ≤ P) (σ : Fin N ≃ V)
    (γ : ℝ) :
    Matrix.IsAlgebraicPartitionOfUnity (sfcFineRestriction σ P hP γ)
      (sfcMultiplicityWeight σ P hP γ) := by
  rw [Matrix.isAlgebraicPartitionOfUnity_iff]
  have hterm : ∀ i : Fin P,
      (sfcFineRestriction σ P hP γ i)ᵀ * sfcMultiplicityWeight σ P hP γ i *
        sfcFineRestriction σ P hP γ i =
      Matrix.diagonal fun v ↦
        if v ∈ sfcOverlapSubdomain σ P hP γ i then (sfcOverlapCount σ P hP γ v : ℝ)⁻¹ else 0 :=
    fun i ↦ by
      rw [sfcFineRestriction_def, sfcMultiplicityWeight_def,
        subdomainRestriction_transpose_mul_diagonal_mul]
      congr 1
  simp_rw [hterm]; ext v₁ v₂; rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hv : v₁ = v₂
  · subst hv; simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
    have hsum : (∑ i : Fin P,
          if v₁ ∈ sfcOverlapSubdomain σ P hP γ i then (sfcOverlapCount σ P hP γ v₁ : ℝ)⁻¹
          else 0) =
        ((Finset.univ.filter fun i : Fin P ↦ v₁ ∈ sfcOverlapSubdomain σ P hP γ i).card : ℝ) *
          (sfcOverlapCount σ P hP γ v₁ : ℝ)⁻¹ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hne : (sfcOverlapCount σ P hP γ v₁ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := sfcOverlapCount_pos σ P hP γ v₁; omega)
    rw [hsum, ← sfcOverlapCount_def, mul_inv_cancel₀ hne]
  · simp [hv]

end MultiplicityWeight

section ScalarWeight
variable {N : ℕ} {V : Type*} [DecidableEq V]

/-- Scalar per-subdomain weight `ω_i = max_{v ∈ Ω_i} (sfcOverlapCount σ P hP γ v)⁻¹` (`P ≤ N`). -/
noncomputable def sfcScalarWeight (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) (γ : ℝ)
    (i : Fin P) : ℝ :=
  ((sfcOverlapSubdomain σ P hP γ i).image (fun v ↦ (sfcOverlapCount σ P hP γ v : ℝ)⁻¹)).max'
    ((sfcOverlapSubdomain_nonempty hP hPN σ γ i).image _)

/-- Definitional unfolding of `sfcScalarWeight`. -/
theorem sfcScalarWeight_def (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) (γ : ℝ)
    (i : Fin P) :
    sfcScalarWeight σ P hP hPN γ i =
      ((sfcOverlapSubdomain σ P hP γ i).image (fun v ↦ (sfcOverlapCount σ P hP γ v : ℝ)⁻¹)).max'
        ((sfcOverlapSubdomain_nonempty hP hPN σ γ i).image _) := by rfl

/-- Attainment of `sfcScalarWeight`: some local node `u ∈ Ω_i` satisfies `(D_i)_{u, u} = ω_i`. -/
theorem exists_mem_sfcMultiplicityWeight_eq_sfcScalarWeight (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P)
    (hPN : P ≤ N) (γ : ℝ) (i : Fin P) :
    ∃ u : sfcOverlapSubdomain σ P hP γ i,
      sfcMultiplicityWeight σ P hP γ i u u = sfcScalarWeight σ P hP hPN γ i := by
  rcases Finset.mem_image.mp (Finset.max'_mem _
    ((sfcOverlapSubdomain_nonempty hP hPN σ γ i).image
      (fun v ↦ (sfcOverlapCount σ P hP γ v : ℝ)⁻¹))) with ⟨v, hv, hval⟩
  exact ⟨⟨v, hv⟩, by rw [sfcMultiplicityWeight_apply_same, hval, ← sfcScalarWeight_def]⟩

/-- Diagonal dominance `(D_i)_{u, u} ≤ ω_i` for every local node `u ∈ Ω_i`. -/
theorem sfcMultiplicityWeight_diag_le_sfcScalarWeight (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P)
    (hPN : P ≤ N) (γ : ℝ) (i : Fin P) (u : sfcOverlapSubdomain σ P hP γ i) :
    sfcMultiplicityWeight σ P hP γ i u u ≤ sfcScalarWeight σ P hP hPN γ i := by
  rw [sfcMultiplicityWeight_apply_same, sfcScalarWeight_def]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun v ↦ (sfcOverlapCount σ P hP γ v : ℝ)⁻¹) u.2)

/-- Strict positivity `0 < ω_i` of `sfcScalarWeight`. -/
theorem sfcScalarWeight_pos (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) (γ : ℝ)
    (i : Fin P) : 0 < sfcScalarWeight σ P hP hPN γ i := by
  obtain ⟨u, hu⟩ := exists_mem_sfcMultiplicityWeight_eq_sfcScalarWeight σ P hP hPN γ i
  rw [← hu]; exact sfcMultiplicityWeight_diag_pos σ P hP γ i u

/-- Lower bound `P⁻¹ ≤ ω_i` on `sfcScalarWeight`. -/
theorem inv_le_sfcScalarWeight (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) (γ : ℝ)
    (i : Fin P) : (P : ℝ)⁻¹ ≤ sfcScalarWeight σ P hP hPN γ i := by
  obtain ⟨u, hu⟩ := exists_mem_sfcMultiplicityWeight_eq_sfcScalarWeight σ P hP hPN γ i
  rw [← hu]; exact inv_le_sfcMultiplicityWeight_diag σ P hP γ i u

/-- Upper bound `ω_i ≤ 1` on `sfcScalarWeight`. -/
theorem sfcScalarWeight_le_one (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) (γ : ℝ)
    (i : Fin P) : sfcScalarWeight σ P hP hPN γ i ≤ 1 := by
  rw [sfcScalarWeight_def]; refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
  simpa using sfcMultiplicityWeight_diag_le_one σ P hP γ i ⟨v, hv⟩

/-- Entrywise dominance `D_i u w ≤ (ω_i • 1) u w` on every enlarged SFC subdomain `Ω_i`. -/
theorem sfcMultiplicityWeight_le_sfcScalarWeight (σ : Fin N ≃ V) (P : ℕ) (hP : 1 ≤ P)
    (hPN : P ≤ N) (γ : ℝ) (i : Fin P) (u w : sfcOverlapSubdomain σ P hP γ i) :
    sfcMultiplicityWeight σ P hP γ i u w ≤
      (sfcScalarWeight σ P hP hPN γ i •
        (1 : Matrix (sfcOverlapSubdomain σ P hP γ i) (sfcOverlapSubdomain σ P hP γ i) ℝ)) u w := by
  by_cases huw : u = w
  · subst huw; simpa using sfcMultiplicityWeight_diag_le_sfcScalarWeight σ P hP hPN γ i u
  · rw [sfcMultiplicityWeight_apply_of_ne σ P hP γ i huw]; simp [huw]

end ScalarWeight

section HalfIntegerWeights
variable {N P n : ℕ} {V : Type*} [DecidableEq V]

/-- **Half-integer uniformity of `D_i`**: for `1 ≤ P` and `n ≤ P - 1`, at `γ = n / 2` every
multiplicity weight matrix equals `(2 * (n / 2) + 1)⁻¹ • 1` independently of `σ` and `i`. -/
theorem sfcMultiplicityWeight_half_nat (hP : 1 ≤ P) (hn : n ≤ P - 1) (σ : Fin N ≃ V) (i : Fin P) :
    sfcMultiplicityWeight σ P hP ((n : ℝ) / 2) i = (2 * ((n : ℝ) / 2) + 1)⁻¹ • 1 := by
  ext u w
  by_cases huw : u = w
  · subst huw; rw [sfcMultiplicityWeight_apply_same, sfcOverlapCount_half_nat hP hn σ u.1]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    congr 1; push_cast; ring
  · rw [sfcMultiplicityWeight_apply_of_ne _ _ _ _ _ huw]; simp [huw]

/-- Equivalent `((n : ℝ) + 1)⁻¹ • 1` form of `sfcMultiplicityWeight_half_nat`. -/
theorem sfcMultiplicityWeight_half_nat_eq_inv_add_one (hP : 1 ≤ P) (hn : n ≤ P - 1)
    (σ : Fin N ≃ V) (i : Fin P) :
    sfcMultiplicityWeight σ P hP ((n : ℝ) / 2) i = ((n : ℝ) + 1)⁻¹ • 1 := by
  rw [sfcMultiplicityWeight_half_nat hP hn σ i]; congr 2; ring

/-- **Half-integer uniformity of `ω_i`**: for `1 ≤ P`, `P ≤ N`, and `n ≤ P - 1`, at `γ = n / 2`
every scalar subdomain weight equals `(2 * (n / 2) + 1)⁻¹`. -/
theorem sfcScalarWeight_half_nat (hP : 1 ≤ P) (hPN : P ≤ N) (hn : n ≤ P - 1) (σ : Fin N ≃ V)
    (i : Fin P) : sfcScalarWeight σ P hP hPN ((n : ℝ) / 2) i = (2 * ((n : ℝ) / 2) + 1)⁻¹ := by
  obtain ⟨u, hu⟩ := exists_mem_sfcMultiplicityWeight_eq_sfcScalarWeight σ P hP hPN ((n : ℝ) / 2) i
  rw [← hu, sfcMultiplicityWeight_half_nat hP hn σ i]; simp

/-- **Three-way half-integer weight coincidence**: for `1 ≤ P`, `P ≤ N`, and `n ≤ P - 1`, at
`γ = n / 2` one has `D_i = ω_i • 1 = (2 * γ + 1)⁻¹ • 1` for all `i : Fin P` and `σ : Fin N ≃ V`. -/
theorem sfcMultiplicityWeight_eq_sfcScalarWeight_half_nat (hP : 1 ≤ P) (hPN : P ≤ N)
    (hn : n ≤ P - 1) (σ : Fin N ≃ V) (i : Fin P) :
    sfcMultiplicityWeight σ P hP ((n : ℝ) / 2) i =
        sfcScalarWeight σ P hP hPN ((n : ℝ) / 2) i • 1 ∧
      sfcScalarWeight σ P hP hPN ((n : ℝ) / 2) i •
          (1 : Matrix (sfcOverlapSubdomain σ P hP ((n : ℝ) / 2) i)
            (sfcOverlapSubdomain σ P hP ((n : ℝ) / 2) i) ℝ) =
        (2 * ((n : ℝ) / 2) + 1)⁻¹ • 1 := by
  rw [sfcMultiplicityWeight_half_nat hP hn σ i, sfcScalarWeight_half_nat hP hPN hn σ i]
  exact ⟨rfl, rfl⟩

/-- At every half-integer overlap `γ = n / 2` (`n ≤ P - 1`), the scalar weights `ω_i • 1` retain the
exact fine-level partition-of-unity property. -/
theorem isAlgebraicPartitionOfUnity_sfcScalarWeight_half_nat (hP : 1 ≤ P) (hPN : P ≤ N)
    (hn : n ≤ P - 1) (σ : Fin N ≃ V) :
    Matrix.IsAlgebraicPartitionOfUnity (sfcFineRestriction σ P hP ((n : ℝ) / 2))
      (fun i ↦ sfcScalarWeight σ P hP hPN ((n : ℝ) / 2) i • 1) := by
  have heq : (fun i ↦ sfcScalarWeight σ P hP hPN ((n : ℝ) / 2) i •
      (1 : Matrix (sfcOverlapSubdomain σ P hP ((n : ℝ) / 2) i)
        (sfcOverlapSubdomain σ P hP ((n : ℝ) / 2) i) ℝ)) =
      sfcMultiplicityWeight σ P hP ((n : ℝ) / 2) :=
    funext fun i ↦ (sfcMultiplicityWeight_eq_sfcScalarWeight_half_nat hP hPN hn σ i).1.symm
  rw [heq]; exact isAlgebraicPartitionOfUnity_sfcMultiplicityWeight hP σ ((n : ℝ) / 2)

end HalfIntegerWeights

/-- Whenever some enlarged SFC subdomain `Ω_i` contains two nodes with distinct overlap counts, the
scalar weights `ω_i • 1` strictly overshoot `1` and fail `Matrix.IsAlgebraicPartitionOfUnity`. -/
theorem not_isAlgebraicPartitionOfUnity_sfcScalarWeight_of_count_ne {N P : ℕ} {V : Type*}
    [DecidableEq V] (hP : 1 ≤ P) (hPN : P ≤ N) (σ : Fin N ≃ V) (γ : ℝ)
    (hne : ∃ (i : Fin P) (u w : V), u ∈ sfcOverlapSubdomain σ P hP γ i ∧
      w ∈ sfcOverlapSubdomain σ P hP γ i ∧
      sfcOverlapCount σ P hP γ u ≠ sfcOverlapCount σ P hP γ w) :
    ¬ Matrix.IsAlgebraicPartitionOfUnity (sfcFineRestriction σ P hP γ)
      (fun k ↦ sfcScalarWeight σ P hP hPN γ k •
        (1 : Matrix (sfcOverlapSubdomain σ P hP γ k) (sfcOverlapSubdomain σ P hP γ k) ℝ)) := by
  rcases hne with ⟨i₀, u, w, hu, hw, hcount⟩
  have hstrict : ∃ (z : V) (hz : z ∈ sfcOverlapSubdomain σ P hP γ i₀),
      sfcMultiplicityWeight σ P hP γ i₀ ⟨z, hz⟩ ⟨z, hz⟩ < sfcScalarWeight σ P hP hPN γ i₀ := by
    rcases lt_or_gt_of_ne hcount with hlt | hgt
    · refine ⟨w, hw, (?_ : _ < sfcMultiplicityWeight σ P hP γ i₀ ⟨u, hu⟩ ⟨u, hu⟩).trans_le
        (sfcMultiplicityWeight_diag_le_sfcScalarWeight σ P hP hPN γ i₀ ⟨u, hu⟩)⟩
      simp only [sfcMultiplicityWeight_apply_same]
      exact inv_strictAnti₀ (Nat.cast_pos.mpr (sfcOverlapCount_pos σ P hP γ u))
        (Nat.cast_lt.mpr hlt)
    · refine ⟨u, hu, (?_ : _ < sfcMultiplicityWeight σ P hP γ i₀ ⟨w, hw⟩ ⟨w, hw⟩).trans_le
        (sfcMultiplicityWeight_diag_le_sfcScalarWeight σ P hP hPN γ i₀ ⟨w, hw⟩)⟩
      simp only [sfcMultiplicityWeight_apply_same]
      exact inv_strictAnti₀ (Nat.cast_pos.mpr (sfcOverlapCount_pos σ P hP γ w))
        (Nat.cast_lt.mpr hgt)
  rcases hstrict with ⟨z, hz, hz_lt⟩; intro hpou
  rw [Matrix.isAlgebraicPartitionOfUnity_iff] at hpou
  have hsum_mult := congr_fun (congr_fun
    (Matrix.isAlgebraicPartitionOfUnity_iff.mp
      (isAlgebraicPartitionOfUnity_sfcMultiplicityWeight hP σ γ)) z) z
  have hsum_scal := congr_fun (congr_fun hpou z) z
  rw [Matrix.sum_apply, Matrix.one_apply_eq] at hsum_mult hsum_scal
  let R := sfcFineRestriction σ P hP γ
  let D := sfcMultiplicityWeight σ P hP γ
  let W : ∀ k : Fin P,
      Matrix (sfcOverlapSubdomain σ P hP γ k) (sfcOverlapSubdomain σ P hP γ k) ℝ :=
    fun k ↦ sfcScalarWeight σ P hP hPN γ k • 1
  have hdiag_mult : ∀ k : Fin P, ((R k)ᵀ * D k * R k) z z =
      if hzk : z ∈ sfcOverlapSubdomain σ P hP γ k then D k ⟨z, hzk⟩ ⟨z, hzk⟩ else 0 := fun k ↦ by
    dsimp only [R, D]
    rw [sfcFineRestriction_def, sfcMultiplicityWeight_def,
      subdomainRestriction_transpose_mul_diagonal_mul, Matrix.diagonal_apply_eq]
    by_cases hzk : z ∈ sfcOverlapSubdomain σ P hP γ k <;> simp [hzk]
  have hdiag_scal : ∀ k : Fin P, ((R k)ᵀ * W k * R k) z z =
      if z ∈ sfcOverlapSubdomain σ P hP γ k then sfcScalarWeight σ P hP hPN γ k else 0 := fun k ↦ by
    dsimp only [R, W]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, sfcFineRestriction_def,
      subdomainRestriction_transpose_mul_self, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul]
    by_cases hzk : z ∈ sfcOverlapSubdomain σ P hP γ k <;> simp [hzk]
  have hlt_sum : (∑ k : Fin P, ((R k)ᵀ * D k * R k) z z) < ∑ k : Fin P, ((R k)ᵀ * W k * R k) z z :=
    Finset.sum_lt_sum
      (fun k _ ↦ by
        rw [hdiag_mult k, hdiag_scal k]
        by_cases hzk : z ∈ sfcOverlapSubdomain σ P hP γ k
        · simp only [hzk, ↓reduceDIte, ↓reduceIte]
          exact sfcMultiplicityWeight_diag_le_sfcScalarWeight σ P hP hPN γ k ⟨z, hzk⟩
        · simp [hzk])
      ⟨i₀, Finset.mem_univ i₀, by
        rw [hdiag_mult i₀, hdiag_scal i₀]
        simp only [hz, ↓reduceDIte, ↓reduceIte, D]; exact hz_lt⟩
  linarith

/-- **Loss of partition of unity for `ω_i` at non-half-integer `γ = 1 / 4`** (`N = 6`, `P = 3`). -/
theorem not_isAlgebraicPartitionOfUnity_sfcScalarWeight_quarter :
    ¬ Matrix.IsAlgebraicPartitionOfUnity
        (sfcFineRestriction (Equiv.refl (Fin 6)) 3 (by decide) (1 / 4))
        (fun i ↦ sfcScalarWeight (Equiv.refl (Fin 6)) 3 (by decide) (by decide) (1 / 4) i • 1) := by
  exact not_isAlgebraicPartitionOfUnity_sfcScalarWeight_of_count_ne (by decide) (by decide)
    (Equiv.refl (Fin 6)) (1 / 4) exists_sfcOverlapSubdomain_quarter_count_ne

end PartitionWeights

end Papers.arxiv_2110_11211
