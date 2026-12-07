module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2111_05616.Defs

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Five-Block Unitary Staircase Form for Linear dHDAE Systems

Formalization under standard Lean axioms of the five-block unitary staircase reduction (Lemma
1, equations (2.5)--(2.6)) for constant-coefficient linear dissipative
Hamiltonian differential-algebraic systems from Candan Güdücü, Jörg Liesen, Volker Mehrmann, and
Daniel B. Szyld, *On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from
Dissipative Hamiltonian DAEs* (`arXiv:2111.05616v3`):

1. **Five-block staircase index and block constructors**: `StaircaseIdx`, `staircaseFinEquiv`,
   `staircaseVec`, `staircaseProj₁`--`staircaseProj₅`, `staircaseFlow`, `staircaseSkew`,
   `staircaseDissip`, and `staircaseDrift`.
2. **Unitary staircase form (`DHDAESystem.StaircaseForm`) and constructive existence**: positive
   definiteness of the leading `(1, 2) × (1, 2)` flow block and of `E₂₂` when `n₁ = n₄ = 0`
   (`posDef_E₂₂`, `flowMatrix_mulVec_of_n₁_eq_zero`), orthogonal flow-kernel decomposition of
   $E = E^* \ge 0$, common-kernel orthogonal splitting on $\ker E$ for $J - R$, and rectangular
   singular-value decomposition of the off-diagonal coupling block (`exists_staircaseForm` and
   `exists_unitary_staircaseForm`).

## Source correspondence

- `glms.tex`:
  - Section 2, lines 203--238: Lemma 1 and five-block staircase equations (2.5)--(2.6).
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2111_05616

/-! ### 1. Five-block staircase index, vectors, and block matrix constructors -/

/-- Five-block index type `((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ (Fin n₄ ⊕ Fin n₅)` for the staircase
coordinate partition of a linear dHDAE system. -/
abbrev StaircaseIdx (n₁ n₂ n₃ n₄ n₅ : ℕ) : Type :=
  ((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ (Fin n₄ ⊕ Fin n₅)

/-- Cardinality of `StaircaseIdx n₁ n₂ n₃ n₄ n₅`. -/
theorem card_staircaseIdx (n₁ n₂ n₃ n₄ n₅ : ℕ) :
    Fintype.card (StaircaseIdx n₁ n₂ n₃ n₄ n₅) = n₁ + n₂ + n₃ + n₄ + n₅ := by
  simp only [StaircaseIdx, Fintype.card_sum, Fintype.card_fin]; omega

/-- Order-preserving equivalence between `StaircaseIdx n₁ n₂ n₃ n₄ n₅` and `Fin n` when
`n₁ + n₂ + n₃ + n₄ + n₅ = n`. -/
def staircaseFinEquiv {n₁ n₂ n₃ n₄ n₅ n : ℕ} (h : n₁ + n₂ + n₃ + n₄ + n₅ = n) :
    StaircaseIdx n₁ n₂ n₃ n₄ n₅ ≃ Fin n :=
  (((Equiv.sumCongr (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin n₃))) finSumFinEquiv).trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (n₄ + n₅))))).trans finSumFinEquiv).trans
    (finCongr (by omega))

section StaircaseVec
variable {n₁ n₂ n₃ n₄ n₅ : ℕ} {α : Type*}

/-- Assemble a five-block vector `[x₁; x₂; x₃; x₄; x₅]` on `StaircaseIdx n₁ n₂ n₃ n₄ n₅`. -/
def staircaseVec (x₁ : Fin n₁ → α) (x₂ : Fin n₂ → α) (x₃ : Fin n₃ → α) (x₄ : Fin n₄ → α)
    (x₅ : Fin n₅ → α) : StaircaseIdx n₁ n₂ n₃ n₄ n₅ → α :=
  Sum.elim (Sum.elim (Sum.elim x₁ x₂) x₃) (Sum.elim x₄ x₅)

/-- Definitional formula for `staircaseVec`. -/
theorem staircaseVec_def (x₁ : Fin n₁ → α) (x₂ : Fin n₂ → α) (x₃ : Fin n₃ → α) (x₄ : Fin n₄ → α)
    (x₅ : Fin n₅ → α) :
    staircaseVec x₁ x₂ x₃ x₄ x₅ = Sum.elim (Sum.elim (Sum.elim x₁ x₂) x₃) (Sum.elim x₄ x₅) := by
  rfl

/-- First block component `x₁ : Fin n₁ → α` of a staircase vector. -/
def staircaseProj₁ (v : StaircaseIdx n₁ n₂ n₃ n₄ n₅ → α) : Fin n₁ → α :=
  fun i ↦ v (Sum.inl (Sum.inl (Sum.inl i)))

/-- Second block component `x₂ : Fin n₂ → α` of a staircase vector. -/
def staircaseProj₂ (v : StaircaseIdx n₁ n₂ n₃ n₄ n₅ → α) : Fin n₂ → α :=
  fun i ↦ v (Sum.inl (Sum.inl (Sum.inr i)))

/-- Third block component `x₃ : Fin n₃ → α` of a staircase vector. -/
def staircaseProj₃ (v : StaircaseIdx n₁ n₂ n₃ n₄ n₅ → α) : Fin n₃ → α :=
  fun i ↦ v (Sum.inl (Sum.inr i))

/-- Fourth block component `x₄ : Fin n₄ → α` of a staircase vector. -/
def staircaseProj₄ (v : StaircaseIdx n₁ n₂ n₃ n₄ n₅ → α) : Fin n₄ → α :=
  fun i ↦ v (Sum.inr (Sum.inl i))

/-- Fifth block component `x₅ : Fin n₅ → α` of a staircase vector. -/
def staircaseProj₅ (v : StaircaseIdx n₁ n₂ n₃ n₄ n₅ → α) : Fin n₅ → α :=
  fun i ↦ v (Sum.inr (Sum.inr i))

section VecProj
variable (x₁ : Fin n₁ → α) (x₂ : Fin n₂ → α) (x₃ : Fin n₃ → α) (x₄ : Fin n₄ → α) (x₅ : Fin n₅ → α)

/-- Projecting block `1` of `staircaseVec`. -/
@[simp, grind =] theorem staircaseProj₁_vec :
    staircaseProj₁ (staircaseVec x₁ x₂ x₃ x₄ x₅) = x₁ := by rfl

/-- Projecting block `2` of `staircaseVec`. -/
@[simp, grind =] theorem staircaseProj₂_vec :
    staircaseProj₂ (staircaseVec x₁ x₂ x₃ x₄ x₅) = x₂ := by rfl

/-- Projecting block `3` of `staircaseVec`. -/
@[simp, grind =] theorem staircaseProj₃_vec :
    staircaseProj₃ (staircaseVec x₁ x₂ x₃ x₄ x₅) = x₃ := by rfl

/-- Projecting block `4` of `staircaseVec`. -/
@[simp, grind =] theorem staircaseProj₄_vec :
    staircaseProj₄ (staircaseVec x₁ x₂ x₃ x₄ x₅) = x₄ := by rfl

/-- Projecting block `5` of `staircaseVec`. -/
@[simp, grind =] theorem staircaseProj₅_vec :
    staircaseProj₅ (staircaseVec x₁ x₂ x₃ x₄ x₅) = x₅ := by rfl
end VecProj

/-- Reassembling the five projections of any staircase vector yields the original vector. -/
@[simp, grind =] theorem staircaseVec_proj (v : StaircaseIdx n₁ n₂ n₃ n₄ n₅ → α) :
    staircaseVec (staircaseProj₁ v) (staircaseProj₂ v) (staircaseProj₃ v)
      (staircaseProj₄ v) (staircaseProj₅ v) = v := by
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) <;> rfl

/-- Zero staircase vector equals `0`. -/
@[simp, grind =] theorem staircaseVec_zero [Zero α] :
    staircaseVec (0 : Fin n₁ → α) (0 : Fin n₂ → α) (0 : Fin n₃ → α)
      (0 : Fin n₄ → α) (0 : Fin n₅ → α) = 0 := by
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) <;> rfl

/-- A staircase vector vanishes iff all five block components vanish. -/
@[simp, grind =] theorem staircaseVec_eq_zero_iff [Zero α] {x₁ : Fin n₁ → α} {x₂ : Fin n₂ → α}
    {x₃ : Fin n₃ → α} {x₄ : Fin n₄ → α} {x₅ : Fin n₅ → α} :
    staircaseVec x₁ x₂ x₃ x₄ x₅ = 0 ↔ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0 := by
  refine ⟨fun h ↦ ⟨congr_arg staircaseProj₁ h, congr_arg staircaseProj₂ h,
    congr_arg staircaseProj₃ h, congr_arg staircaseProj₄ h, congr_arg staircaseProj₅ h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; exact staircaseVec_zero

end StaircaseVec

section StaircaseMatrices
variable {n₁ n₂ n₃ n₄ n₅ : ℕ} {𝕜 : Type*}

section FlowZero
variable [Zero 𝕜] (E₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (E₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
  (E₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜) (E₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)

/-- Five-block staircase flow matrix with nonzero blocks restricted to `(1, 2) × (1, 2)`. -/
def staircaseFlow : Matrix (StaircaseIdx n₁ n₂ n₃ n₄ n₅) (StaircaseIdx n₁ n₂ n₃ n₄ n₅) 𝕜 :=
  Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks E₁₁ E₁₂ E₂₁ E₂₂) 0 0 0) 0 0 0

/-- Definitional expansion of `staircaseFlow`. -/
theorem staircaseFlow_def :
    staircaseFlow (n₃ := n₃) (n₄ := n₄) (n₅ := n₅) E₁₁ E₁₂ E₂₁ E₂₂ =
      Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks E₁₁ E₁₂ E₂₁ E₂₂) 0 0 0) 0 0 0 := by
  rfl
end FlowZero

section SkewZero
variable [Zero 𝕜] (J₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (J₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
  (J₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜) (J₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜)
  (J₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜) (J₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜)
  (J₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜) (J₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜)
  (J₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜) (J₁₄ : Matrix (Fin n₁) (Fin n₄) 𝕜)
  (J₄₁ : Matrix (Fin n₄) (Fin n₁) 𝕜)

/-- Five-block staircase skew-Hermitian structure matrix with `3 × 3` top-left blocks `J₁₁..J₃₃`
and off-diagonal coupling blocks `J₁₄` and `J₄₁`. -/
def staircaseSkew : Matrix (StaircaseIdx n₁ n₂ n₃ n₄ n₅) (StaircaseIdx n₁ n₂ n₃ n₄ n₅) 𝕜 :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)
      (Matrix.fromRows J₁₃ J₂₃) (Matrix.fromCols J₃₁ J₃₂) J₃₃)
    (Matrix.fromRows (Matrix.fromBlocks J₁₄ 0 0 0) 0)
    (Matrix.fromCols (Matrix.fromBlocks J₄₁ 0 0 0) 0) 0

/-- Definitional expansion of `staircaseSkew`. -/
theorem staircaseSkew_def :
    staircaseSkew (n₅ := n₅) J₁₁ J₁₂ J₁₃ J₂₁ J₂₂ J₂₃ J₃₁ J₃₂ J₃₃ J₁₄ J₄₁ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)
          (Matrix.fromRows J₁₃ J₂₃) (Matrix.fromCols J₃₁ J₃₂) J₃₃)
        (Matrix.fromRows (Matrix.fromBlocks J₁₄ 0 0 0) 0)
        (Matrix.fromCols (Matrix.fromBlocks J₄₁ 0 0 0) 0) 0 := by rfl
end SkewZero

section DissipZero
variable [Zero 𝕜] (R₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (R₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
  (R₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜) (R₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜)
  (R₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜) (R₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜)
  (R₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜) (R₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜)
  (R₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜)

/-- Five-block staircase dissipation matrix with `3 × 3` top-left blocks `R₁₁..R₃₃` and zero rows
and columns on blocks `4` and `5`. -/
def staircaseDissip : Matrix (StaircaseIdx n₁ n₂ n₃ n₄ n₅) (StaircaseIdx n₁ n₂ n₃ n₄ n₅) 𝕜 :=
  Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks R₁₁ R₁₂ R₂₁ R₂₂)
    (Matrix.fromRows R₁₃ R₂₃) (Matrix.fromCols R₃₁ R₃₂) R₃₃) 0 0 0

/-- Definitional expansion of `staircaseDissip`. -/
theorem staircaseDissip_def :
    staircaseDissip (n₄ := n₄) (n₅ := n₅) R₁₁ R₁₂ R₁₃ R₂₁ R₂₂ R₂₃ R₃₁ R₃₂ R₃₃ =
      Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks R₁₁ R₁₂ R₂₁ R₂₂)
        (Matrix.fromRows R₁₃ R₂₃) (Matrix.fromCols R₃₁ R₃₂) R₃₃) 0 0 0 := by rfl
end DissipZero

section DriftSubZero
variable [Sub 𝕜] [Zero 𝕜] (J₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (J₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
  (J₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜) (J₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜)
  (J₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜) (J₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜)
  (J₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜) (J₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜)
  (J₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜) (J₁₄ : Matrix (Fin n₁) (Fin n₄) 𝕜)
  (J₄₁ : Matrix (Fin n₄) (Fin n₁) 𝕜) (R₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜)
  (R₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜) (R₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜)
  (R₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜) (R₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
  (R₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜) (R₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜)
  (R₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜) (R₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜)

/-- Five-block staircase drift matrix `J - R` with `3 × 3` top-left blocks `Jᵢⱼ - Rᵢⱼ` and
off-diagonal coupling blocks `J₁₄` and `J₄₁`. -/
def staircaseDrift : Matrix (StaircaseIdx n₁ n₂ n₃ n₄ n₅) (StaircaseIdx n₁ n₂ n₃ n₄ n₅) 𝕜 :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.fromBlocks (J₁₁ - R₁₁) (J₁₂ - R₁₂) (J₂₁ - R₂₁) (J₂₂ - R₂₂))
      (Matrix.fromRows (J₁₃ - R₁₃) (J₂₃ - R₂₃)) (Matrix.fromCols (J₃₁ - R₃₁) (J₃₂ - R₃₂))
      (J₃₃ - R₃₃))
    (Matrix.fromRows (Matrix.fromBlocks J₁₄ 0 0 0) 0)
    (Matrix.fromCols (Matrix.fromBlocks J₄₁ 0 0 0) 0) 0

/-- Definitional expansion of `staircaseDrift`. -/
theorem staircaseDrift_def :
    staircaseDrift (n₅ := n₅) J₁₁ J₁₂ J₁₃ J₂₁ J₂₂ J₂₃ J₃₁ J₃₂ J₃₃ J₁₄ J₄₁
        R₁₁ R₁₂ R₁₃ R₂₁ R₂₂ R₂₃ R₃₁ R₃₂ R₃₃ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.fromBlocks (J₁₁ - R₁₁) (J₁₂ - R₁₂) (J₂₁ - R₂₁) (J₂₂ - R₂₂))
          (Matrix.fromRows (J₁₃ - R₁₃) (J₂₃ - R₂₃)) (Matrix.fromCols (J₃₁ - R₃₁) (J₃₂ - R₃₂))
          (J₃₃ - R₃₃))
        (Matrix.fromRows (Matrix.fromBlocks J₁₄ 0 0 0) 0)
        (Matrix.fromCols (Matrix.fromBlocks J₄₁ 0 0 0) 0) 0 := by rfl
end DriftSubZero

/-- Exact block subtraction `staircaseSkew - staircaseDissip = staircaseDrift`. -/
@[simp, grind =] theorem staircaseSkew_sub_staircaseDissip [AddGroup 𝕜]
    (J₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (J₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
    (J₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜) (J₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜)
    (J₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜) (J₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜)
    (J₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜) (J₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜)
    (J₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜) (J₁₄ : Matrix (Fin n₁) (Fin n₄) 𝕜)
    (J₄₁ : Matrix (Fin n₄) (Fin n₁) 𝕜) (R₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜)
    (R₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜) (R₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜)
    (R₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜) (R₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    (R₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜) (R₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜)
    (R₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜) (R₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜) :
    staircaseSkew (n₅ := n₅) J₁₁ J₁₂ J₁₃ J₂₁ J₂₂ J₂₃ J₃₁ J₃₂ J₃₃ J₁₄ J₄₁ -
      staircaseDissip (n₄ := n₄) (n₅ := n₅) R₁₁ R₁₂ R₁₃ R₂₁ R₂₂ R₂₃ R₃₁ R₃₂ R₃₃ =
      staircaseDrift (n₅ := n₅) J₁₁ J₁₂ J₁₃ J₂₁ J₂₂ J₂₃ J₃₁ J₃₂ J₃₃ J₁₄ J₄₁
        R₁₁ R₁₂ R₁₃ R₂₁ R₂₂ R₂₃ R₃₁ R₃₂ R₃₃ := by
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) (((j₁ | j₂) | j₃) | (j₄ | j₅)) <;>
    simp [staircaseSkew, staircaseDissip, staircaseDrift]

/-- Block-vector action of `staircaseFlow`. -/
@[simp, grind =] theorem staircaseFlow_mulVec_staircaseVec [NonUnitalNonAssocSemiring 𝕜]
    (E₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (E₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
    (E₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜) (E₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    (x₁ : Fin n₁ → 𝕜) (x₂ : Fin n₂ → 𝕜) (x₃ : Fin n₃ → 𝕜) (x₄ : Fin n₄ → 𝕜) (x₅ : Fin n₅ → 𝕜) :
    staircaseFlow E₁₁ E₁₂ E₂₁ E₂₂ *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅ =
      staircaseVec (E₁₁ *ᵥ x₁ + E₁₂ *ᵥ x₂) (E₂₁ *ᵥ x₁ + E₂₂ *ᵥ x₂) 0 0 0 := by
  simp [staircaseFlow, staircaseVec, fromBlocks_mulVec]

/-- Block-vector action of `staircaseSkew`. -/
@[simp, grind =] theorem staircaseSkew_mulVec_staircaseVec [NonUnitalNonAssocSemiring 𝕜]
    (J₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (J₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
    (J₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜) (J₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜)
    (J₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜) (J₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜)
    (J₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜) (J₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜)
    (J₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜) (J₁₄ : Matrix (Fin n₁) (Fin n₄) 𝕜)
    (J₄₁ : Matrix (Fin n₄) (Fin n₁) 𝕜)
    (x₁ : Fin n₁ → 𝕜) (x₂ : Fin n₂ → 𝕜) (x₃ : Fin n₃ → 𝕜) (x₄ : Fin n₄ → 𝕜) (x₅ : Fin n₅ → 𝕜) :
    staircaseSkew J₁₁ J₁₂ J₁₃ J₂₁ J₂₂ J₂₃ J₃₁ J₃₂ J₃₃ J₁₄ J₄₁ *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅ =
      staircaseVec (J₁₁ *ᵥ x₁ + J₁₂ *ᵥ x₂ + J₁₃ *ᵥ x₃ + J₁₄ *ᵥ x₄)
        (J₂₁ *ᵥ x₁ + J₂₂ *ᵥ x₂ + J₂₃ *ᵥ x₃) (J₃₁ *ᵥ x₁ + J₃₂ *ᵥ x₂ + J₃₃ *ᵥ x₃) (J₄₁ *ᵥ x₁) 0 := by
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) <;>
    simp [staircaseSkew, staircaseVec, mulVec, dotProduct, add_assoc]

/-- Block-vector action of `staircaseDissip`. -/
@[simp, grind =] theorem staircaseDissip_mulVec_staircaseVec [NonUnitalNonAssocSemiring 𝕜]
    (R₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (R₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
    (R₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜) (R₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜)
    (R₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜) (R₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜)
    (R₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜) (R₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜)
    (R₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (x₁ : Fin n₁ → 𝕜) (x₂ : Fin n₂ → 𝕜) (x₃ : Fin n₃ → 𝕜) (x₄ : Fin n₄ → 𝕜) (x₅ : Fin n₅ → 𝕜) :
    staircaseDissip R₁₁ R₁₂ R₁₃ R₂₁ R₂₂ R₂₃ R₃₁ R₃₂ R₃₃ *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅ =
      staircaseVec (R₁₁ *ᵥ x₁ + R₁₂ *ᵥ x₂ + R₁₃ *ᵥ x₃) (R₂₁ *ᵥ x₁ + R₂₂ *ᵥ x₂ + R₂₃ *ᵥ x₃)
        (R₃₁ *ᵥ x₁ + R₃₂ *ᵥ x₂ + R₃₃ *ᵥ x₃) 0 0 := by
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) <;>
    simp [staircaseDissip, staircaseVec, mulVec, dotProduct, add_assoc]

/-- Block-vector action of `staircaseDrift`. -/
@[simp, grind =] theorem staircaseDrift_mulVec_staircaseVec [NonUnitalNonAssocRing 𝕜]
    (J₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (J₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜)
    (J₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜) (J₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜)
    (J₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜) (J₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜)
    (J₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜) (J₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜)
    (J₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜) (J₁₄ : Matrix (Fin n₁) (Fin n₄) 𝕜)
    (J₄₁ : Matrix (Fin n₄) (Fin n₁) 𝕜) (R₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜)
    (R₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜) (R₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜)
    (R₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜) (R₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    (R₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜) (R₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜)
    (R₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜) (R₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (x₁ : Fin n₁ → 𝕜) (x₂ : Fin n₂ → 𝕜) (x₃ : Fin n₃ → 𝕜) (x₄ : Fin n₄ → 𝕜) (x₅ : Fin n₅ → 𝕜) :
    staircaseDrift J₁₁ J₁₂ J₁₃ J₂₁ J₂₂ J₂₃ J₃₁ J₃₂ J₃₃ J₁₄ J₄₁
        R₁₁ R₁₂ R₁₃ R₂₁ R₂₂ R₂₃ R₃₁ R₃₂ R₃₃ *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅ =
      staircaseVec ((J₁₁ - R₁₁) *ᵥ x₁ + (J₁₂ - R₁₂) *ᵥ x₂ + (J₁₃ - R₁₃) *ᵥ x₃ + J₁₄ *ᵥ x₄)
        ((J₂₁ - R₂₁) *ᵥ x₁ + (J₂₂ - R₂₂) *ᵥ x₂ + (J₂₃ - R₂₃) *ᵥ x₃)
        ((J₃₁ - R₃₁) *ᵥ x₁ + (J₃₂ - R₃₂) *ᵥ x₂ + (J₃₃ - R₃₃) *ᵥ x₃) (J₄₁ *ᵥ x₁) 0 := by
  rw [← staircaseSkew_sub_staircaseDissip, sub_mulVec,
    staircaseSkew_mulVec_staircaseVec, staircaseDissip_mulVec_staircaseVec]
  ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) <;> simp [staircaseVec, sub_mulVec] <;> abel

end StaircaseMatrices

/-! ### 2. Unitary staircase form and constructive existence -/

namespace DHDAESystem
section StaircaseForm
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Unitary five-block staircase decomposition of a constant-coefficient linear dHDAE system
`sys : DHDAESystem I 𝕜`. -/
structure StaircaseForm (sys : DHDAESystem I 𝕜) where
  /-- Dimension `n₁` of the first differential-algebraic coupling block. -/
  n₁ : ℕ
  /-- Dimension `n₂` of the purely differential positive-definite block. -/
  n₂ : ℕ
  /-- Dimension `n₃` of the index-one algebraic dissipation/skew block. -/
  n₃ : ℕ
  /-- Dimension `n₄` of the index-two algebraic constraint block (`n₁ = n₄`). -/
  n₄ : ℕ
  /-- Dimension `n₅` of the common nullspace block of `E`, `J`, and `R`. -/
  n₅ : ℕ
  /-- Equality `n₁ = n₄` of the coupled off-diagonal constraint dimensions. -/
  eq_n₁_n₄ : n₁ = n₄
  /-- Unitary basis transformation `V : Matrix I (StaircaseIdx n₁ n₂ n₃ n₄ n₅) 𝕜`. -/
  V : Matrix I (StaircaseIdx n₁ n₂ n₃ n₄ n₅) 𝕜
  /-- Orthonormality `Vᴴ * V = 1` of the columns of `V`. -/
  conjTranspose_mul_V : Vᴴ * V = 1
  /-- Completeness `V * Vᴴ = 1` of the columns of `V`. -/
  V_mul_conjTranspose : V * Vᴴ = 1
  /-- `(1, 1)` block of the transformed flow matrix. -/
  E₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜
  /-- `(1, 2)` block of the transformed flow matrix. -/
  E₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜
  /-- `(2, 1)` block of the transformed flow matrix. -/
  E₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜
  /-- `(2, 2)` block of the transformed flow matrix. -/
  E₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜
  /-- `(1, 1)` block of the transformed skew-Hermitian matrix. -/
  J₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜
  /-- `(1, 2)` block of the transformed skew-Hermitian matrix. -/
  J₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜
  /-- `(1, 3)` block of the transformed skew-Hermitian matrix. -/
  J₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜
  /-- `(2, 1)` block of the transformed skew-Hermitian matrix. -/
  J₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜
  /-- `(2, 2)` block of the transformed skew-Hermitian matrix. -/
  J₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜
  /-- `(2, 3)` block of the transformed skew-Hermitian matrix. -/
  J₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜
  /-- `(3, 1)` block of the transformed skew-Hermitian matrix. -/
  J₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜
  /-- `(3, 2)` block of the transformed skew-Hermitian matrix. -/
  J₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜
  /-- `(3, 3)` block of the transformed skew-Hermitian matrix. -/
  J₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜
  /-- `(1, 4)` coupling block of the transformed skew-Hermitian matrix. -/
  J₁₄ : Matrix (Fin n₁) (Fin n₄) 𝕜
  /-- `(4, 1)` coupling block of the transformed skew-Hermitian matrix. -/
  J₄₁ : Matrix (Fin n₄) (Fin n₁) 𝕜
  /-- `(1, 1)` block of the transformed dissipation matrix. -/
  R₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜
  /-- `(1, 2)` block of the transformed dissipation matrix. -/
  R₁₂ : Matrix (Fin n₁) (Fin n₂) 𝕜
  /-- `(1, 3)` block of the transformed dissipation matrix. -/
  R₁₃ : Matrix (Fin n₁) (Fin n₃) 𝕜
  /-- `(2, 1)` block of the transformed dissipation matrix. -/
  R₂₁ : Matrix (Fin n₂) (Fin n₁) 𝕜
  /-- `(2, 2)` block of the transformed dissipation matrix. -/
  R₂₂ : Matrix (Fin n₂) (Fin n₂) 𝕜
  /-- `(2, 3)` block of the transformed dissipation matrix. -/
  R₂₃ : Matrix (Fin n₂) (Fin n₃) 𝕜
  /-- `(3, 1)` block of the transformed dissipation matrix. -/
  R₃₁ : Matrix (Fin n₃) (Fin n₁) 𝕜
  /-- `(3, 2)` block of the transformed dissipation matrix. -/
  R₃₂ : Matrix (Fin n₃) (Fin n₂) 𝕜
  /-- `(3, 3)` block of the transformed dissipation matrix. -/
  R₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜
  /-- Positive definiteness of the `2 × 2` leading flow submatrix. -/
  posDef_E₁₂ : (Matrix.fromBlocks E₁₁ E₁₂ E₂₁ E₂₂).PosDef
  /-- Nonsingularity of the `(3, 3)` algebraic block `J₃₃ - R₃₃`. -/
  isUnit_J₃₃_sub_R₃₃ : IsUnit (J₃₃ - R₃₃)
  /-- Skew-adjoint coupling relation `J₄₁ = -J₁₄ᴴ`. -/
  J₄₁_eq : J₄₁ = -J₁₄ᴴ
  /-- Nonsingularity of `J₄₁` (viewed as a square matrix on `Fin n₁` via `eq_n₁_n₄`). -/
  isUnit_J₄₁ : IsUnit (J₄₁.submatrix (finCongr eq_n₁_n₄) id)
  /-- Unitary conjugation of `sys.E` into five-block staircase flow form. -/
  conj_E : Vᴴ * sys.E * V = staircaseFlow E₁₁ E₁₂ E₂₁ E₂₂
  /-- Unitary conjugation of `sys.J` into five-block staircase skew-Hermitian form. -/
  conj_J : Vᴴ * sys.J * V =
    staircaseSkew J₁₁ J₁₂ J₁₃ J₂₁ J₂₂ J₂₃ J₃₁ J₃₂ J₃₃ J₁₄ J₄₁
  /-- Unitary conjugation of `sys.R` into five-block staircase dissipation form. -/
  conj_R : Vᴴ * sys.R * V =
    staircaseDissip R₁₁ R₁₂ R₁₃ R₂₁ R₂₂ R₂₃ R₃₁ R₃₂ R₃₃

namespace StaircaseForm
variable {sys : DHDAESystem I 𝕜} (st : sys.StaircaseForm)

/-- Transformed flow matrix `staircaseFlow st.E₁₁ st.E₁₂ st.E₂₁ st.E₂₂`. -/
def flowMatrix :
    Matrix (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅)
      (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅) 𝕜 :=
  staircaseFlow st.E₁₁ st.E₁₂ st.E₂₁ st.E₂₂

/-- Definitional formula for `StaircaseForm.flowMatrix`. -/
theorem flowMatrix_def : st.flowMatrix = staircaseFlow st.E₁₁ st.E₁₂ st.E₂₁ st.E₂₂ := by rfl

/-- Transformed skew-Hermitian matrix `staircaseSkew ...`. -/
def skewMatrix :
    Matrix (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅)
      (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅) 𝕜 :=
  staircaseSkew st.J₁₁ st.J₁₂ st.J₁₃ st.J₂₁ st.J₂₂ st.J₂₃ st.J₃₁ st.J₃₂ st.J₃₃ st.J₁₄ st.J₄₁

/-- Definitional formula for `StaircaseForm.skewMatrix`. -/
theorem skewMatrix_def :
    st.skewMatrix = staircaseSkew st.J₁₁ st.J₁₂ st.J₁₃ st.J₂₁ st.J₂₂ st.J₂₃
      st.J₃₁ st.J₃₂ st.J₃₃ st.J₁₄ st.J₄₁ := by rfl

/-- Transformed dissipation matrix `staircaseDissip ...`. -/
def dissipMatrix :
    Matrix (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅)
      (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅) 𝕜 :=
  staircaseDissip st.R₁₁ st.R₁₂ st.R₁₃ st.R₂₁ st.R₂₂ st.R₂₃ st.R₃₁ st.R₃₂ st.R₃₃

/-- Definitional formula for `StaircaseForm.dissipMatrix`. -/
theorem dissipMatrix_def :
    st.dissipMatrix =
      staircaseDissip st.R₁₁ st.R₁₂ st.R₁₃ st.R₂₁ st.R₂₂ st.R₂₃ st.R₃₁ st.R₃₂ st.R₃₃ := by rfl

/-- Transformed drift matrix `staircaseDrift ...`. -/
def driftMatrix :
    Matrix (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅)
      (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅) 𝕜 :=
  staircaseDrift st.J₁₁ st.J₁₂ st.J₁₃ st.J₂₁ st.J₂₂ st.J₂₃ st.J₃₁ st.J₃₂ st.J₃₃ st.J₁₄ st.J₄₁
    st.R₁₁ st.R₁₂ st.R₁₃ st.R₂₁ st.R₂₂ st.R₂₃ st.R₃₁ st.R₃₂ st.R₃₃

/-- Definitional formula for `StaircaseForm.driftMatrix`. -/
theorem driftMatrix_def :
    st.driftMatrix = staircaseDrift st.J₁₁ st.J₁₂ st.J₁₃ st.J₂₁ st.J₂₂ st.J₂₃ st.J₃₁ st.J₃₂ st.J₃₃
      st.J₁₄ st.J₄₁ st.R₁₁ st.R₁₂ st.R₁₃ st.R₂₁ st.R₂₂ st.R₂₃ st.R₃₁ st.R₃₂ st.R₃₃ := by rfl

/-- Partition dimension identity `n₁ + n₂ + n₃ + n₄ + n₅ = Fintype.card I`. -/
theorem card_eq : st.n₁ + st.n₂ + st.n₃ + st.n₄ + st.n₅ = Fintype.card I := by
  have htr := Matrix.trace_mul_comm st.Vᴴ st.V
  rw [st.conjTranspose_mul_V, st.V_mul_conjTranspose, Matrix.trace_one, Matrix.trace_one,
    card_staircaseIdx] at htr
  exact_mod_cast htr

/-- Positive definiteness of the `(1, 1)` flow subblock `E₁₁`. -/
theorem posDef_E₁₁ : st.E₁₁.PosDef := st.posDef_E₁₂.submatrix Sum.inl_injective

/-- Positive definiteness of the `(2, 2)` flow subblock `E₂₂` (the entire active flow block when
`n₁ = n₄ = 0`). -/
theorem posDef_E₂₂ : st.E₂₂.PosDef := st.posDef_E₁₂.submatrix Sum.inr_injective

/-- Nonsingularity of `J₁₄` (viewed as a square matrix on `Fin n₁` via `eq_n₁_n₄`). -/
theorem isUnit_J₁₄ : IsUnit (st.J₁₄.submatrix id (finCongr st.eq_n₁_n₄)) := by
  have hsub : st.J₄₁.submatrix (finCongr st.eq_n₁_n₄) id =
      -(st.J₁₄.submatrix id (finCongr st.eq_n₁_n₄))ᴴ := by rw [st.J₄₁_eq]; ext i j; simp
  have hu : IsUnit (-(st.J₁₄.submatrix id (finCongr st.eq_n₁_n₄))ᴴ) := hsub ▸ st.isUnit_J₄₁
  rw [IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det, det_conjTranspose, isUnit_iff_ne_zero,
    star_ne_zero] at hu
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)

/-- `st.J₄₁ *ᵥ x = 0` iff `x = 0`. -/
@[simp, grind =] theorem mulVec_J₄₁_eq_zero_iff (x : Fin st.n₁ → 𝕜) :
    st.J₄₁ *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp st.isUnit_J₄₁).ne_zero
    (funext fun i ↦ congr_fun hx (finCongr st.eq_n₁_n₄ i)), fun hx ↦ by simp [hx]⟩

/-- `st.J₁₄ *ᵥ x = 0` iff `x = 0`. -/
@[simp, grind =] theorem mulVec_J₁₄_eq_zero_iff (x : Fin st.n₄ → 𝕜) :
    st.J₁₄ *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  let e := finCongr st.eq_n₁_n₄
  have hsub : st.J₁₄.submatrix id e *ᵥ (x ∘ e) = 0 := funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Function.comp_def] using
      Equiv.sum_comp e (fun j ↦ st.J₁₄ i j * x j) |>.trans (congr_fun hx i)
  have hxe := Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp st.isUnit_J₁₄).ne_zero hsub
  ext j; simpa [Function.comp_def] using congr_fun hxe (e.symm j)

/-- Unitary conjugation of the drift matrix `sys.J - sys.R` into `staircaseDrift`. -/
theorem conj_drift :
    st.Vᴴ * (sys.J - sys.R) * st.V =
      staircaseDrift st.J₁₁ st.J₁₂ st.J₁₃ st.J₂₁ st.J₂₂ st.J₂₃ st.J₃₁ st.J₃₂ st.J₃₃
        st.J₁₄ st.J₄₁ st.R₁₁ st.R₁₂ st.R₁₃ st.R₂₁ st.R₂₂ st.R₂₃ st.R₃₁ st.R₃₂ st.R₃₃ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, st.conj_J, st.conj_R, staircaseSkew_sub_staircaseDissip]

private lemma eq_V_mul_of_conj {M : Matrix I I 𝕜}
    {N : Matrix (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅)
      (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅) 𝕜} (h : st.Vᴴ * M * st.V = N) :
    M = st.V * N * st.Vᴴ := by
  rw [← h]; simp only [← Matrix.mul_assoc, st.V_mul_conjTranspose, Matrix.one_mul]
  rw [Matrix.mul_assoc, st.V_mul_conjTranspose, Matrix.mul_one]

/-- Inverse unitary recovery `sys.E = V * flowMatrix * Vᴴ`. -/
theorem eq_V_mul_flowMatrix_mul_conjTranspose : sys.E = st.V * st.flowMatrix * st.Vᴴ :=
  st.eq_V_mul_of_conj (st.conj_E.trans st.flowMatrix_def.symm)

/-- Inverse unitary recovery `sys.J = V * skewMatrix * Vᴴ`. -/
theorem eq_V_mul_skewMatrix_mul_conjTranspose : sys.J = st.V * st.skewMatrix * st.Vᴴ :=
  st.eq_V_mul_of_conj (st.conj_J.trans st.skewMatrix_def.symm)

/-- Inverse unitary recovery `sys.R = V * dissipMatrix * Vᴴ`. -/
theorem eq_V_mul_dissipMatrix_mul_conjTranspose : sys.R = st.V * st.dissipMatrix * st.Vᴴ :=
  st.eq_V_mul_of_conj (st.conj_R.trans st.dissipMatrix_def.symm)

/-- Inverse unitary recovery `sys.J - sys.R = V * driftMatrix * Vᴴ`. -/
theorem eq_V_mul_driftMatrix_mul_conjTranspose : sys.J - sys.R = st.V * st.driftMatrix * st.Vᴴ :=
  st.eq_V_mul_of_conj (st.conj_drift.trans st.driftMatrix_def.symm)

/-- Exact equivalence between the original DAE `E x' = (J - R) x + f` and the five-block
staircase DAE in transformed coordinates `x̃ = Vᴴ x`, `x̃' = Vᴴ x'`, `f̃ = Vᴴ f`. -/
theorem mulVec_dae_iff (x x' f : I → 𝕜) :
    sys.E *ᵥ x' = (sys.J - sys.R) *ᵥ x + f ↔
      st.flowMatrix *ᵥ (st.Vᴴ *ᵥ x') = st.driftMatrix *ᵥ (st.Vᴴ *ᵥ x) + st.Vᴴ *ᵥ f := by
  have hE : st.Vᴴ *ᵥ (sys.E *ᵥ x') = st.flowMatrix *ᵥ (st.Vᴴ *ᵥ x') := by
    simp [st.eq_V_mul_flowMatrix_mul_conjTranspose, mulVec_mulVec, ← Matrix.mul_assoc,
      st.conjTranspose_mul_V]
  have hD : st.Vᴴ *ᵥ ((sys.J - sys.R) *ᵥ x) = st.driftMatrix *ᵥ (st.Vᴴ *ᵥ x) := by
    simp [st.eq_V_mul_driftMatrix_mul_conjTranspose, mulVec_mulVec, ← Matrix.mul_assoc,
      st.conjTranspose_mul_V]
  refine ⟨fun h ↦ by simpa [mulVec_add, hE, hD] using congr_arg (st.Vᴴ *ᵥ ·) h, fun h ↦ ?_⟩
  rw [← hE, ← hD, ← mulVec_add] at h
  simpa [mulVec_mulVec, ← Matrix.mul_assoc, st.V_mul_conjTranspose] using congr_arg (st.V *ᵥ ·) h

/-- When `st.n₁ = 0` (hence `st.n₄ = 0`), the active flow block reduces strictly to the positive
definite `(2, 2)` subblock `st.E₂₂` (`glms.tex`, Lemma 1, line 236). -/
theorem flowMatrix_mulVec_of_n₁_eq_zero (hn₁ : st.n₁ = 0)
    (x₁ : Fin st.n₁ → 𝕜) (x₂ : Fin st.n₂ → 𝕜) (x₃ : Fin st.n₃ → 𝕜)
    (x₄ : Fin st.n₄ → 𝕜) (x₅ : Fin st.n₅ → 𝕜) :
    st.n₄ = 0 ∧ st.E₂₂.PosDef ∧
      st.flowMatrix *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅ =
        staircaseVec 0 (st.E₂₂ *ᵥ x₂) 0 0 0 := by
  refine ⟨st.eq_n₁_n₄.symm.trans hn₁, st.posDef_E₂₂, ?_⟩
  have hx₁ : x₁ = 0 := funext fun i ↦ False.elim (by have := i.isLt; omega)
  have hE₁ : st.E₁₁ *ᵥ x₁ + st.E₁₂ *ᵥ x₂ = 0 :=
    funext fun i ↦ False.elim (by have := i.isLt; omega)
  rw [st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec, hE₁, hx₁, mulVec_zero, zero_add]

end StaircaseForm

/-! #### Constructive existence helpers -/

private lemma isUnit_iff_forall_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} : IsUnit M ↔ ∀ v : ι → 𝕜, M *ᵥ v = 0 → v = 0 := by
  refine ⟨fun hu v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero hv, fun h ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (h v hv0)

private lemma mulVec_injective_of_conjTranspose_mul_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι κ 𝕜} (hA : Aᴴ * A = 1) : Function.Injective A.mulVec :=
  fun x y hxy ↦ by
    calc x = (Aᴴ * A) *ᵥ x := by rw [hA, one_mulVec]
      _ = Aᴴ *ᵥ (A *ᵥ y) := by rw [← mulVec_mulVec, hxy]
      _ = y := by rw [mulVec_mulVec, hA, one_mulVec]

private lemma submatrix_unitary_right {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {A : Matrix ι κ₁ 𝕜} (h1 : Aᴴ * A = 1) (h2 : A * Aᴴ = 1) (e : κ₂ ≃ κ₁) :
    (A.submatrix id e)ᴴ * A.submatrix id e = 1 ∧ A.submatrix id e * (A.submatrix id e)ᴴ = 1 := by
  have hL : (A.submatrix id e)ᴴ * A.submatrix id e = 1 := by
    ext p q; simpa [Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using
      congr_fun₂ h1 (e p) (e q)
  have htr := Matrix.trace_mul_comm Aᴴ A
  rw [h1, h2, Matrix.trace_one, Matrix.trace_one] at htr
  have hc : Fintype.card ι = Fintype.card κ₂ :=
    ((by exact_mod_cast htr.symm : Fintype.card ι = Fintype.card κ₁)).trans
      (Fintype.card_congr e.symm)
  exact ⟨hL, (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mpr hL⟩

private lemma mul_unitary_pair {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {A : Matrix ι κ₁ 𝕜} {B : Matrix κ₁ κ₂ 𝕜}
    (hA1 : Aᴴ * A = 1) (hA2 : A * Aᴴ = 1) (hB1 : Bᴴ * B = 1) (hB2 : B * Bᴴ = 1) :
    (A * B)ᴴ * (A * B) = 1 ∧ (A * B) * (A * B)ᴴ = 1 :=
  ⟨by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA1, Matrix.one_mul, hB1],
    by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB2, Matrix.one_mul, hA2]⟩

private lemma fromCols_conjTranspose_mul_mul {ι κ₁ κ₂ : Type*} [Fintype ι]
    (U₁ : Matrix ι κ₁ 𝕜) (U₂ : Matrix ι κ₂ 𝕜) (M : Matrix ι ι 𝕜) :
    (Matrix.fromCols U₁ U₂)ᴴ * M * Matrix.fromCols U₁ U₂ =
      Matrix.fromBlocks (U₁ᴴ * M * U₁) (U₁ᴴ * M * U₂) (U₂ᴴ * M * U₁) (U₂ᴴ * M * U₂) := by
  ext (i | j) (k | l) <;> simp [Matrix.mul_apply]

private lemma submatrix_conjTranspose_mul_mul {ι κ₁ κ₂ : Type*} [Fintype ι]
    (A : Matrix ι κ₁ 𝕜) (M : Matrix ι ι 𝕜) (f : κ₂ → κ₁) :
    (A.submatrix id f)ᴴ * M * A.submatrix id f = (Aᴴ * M * A).submatrix f f := by
  ext p q; simp [Matrix.mul_apply]

private lemma conj_mul_assoc {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁]
    (A : Matrix ι κ₁ 𝕜) (B : Matrix κ₁ κ₂ 𝕜) (M : Matrix ι ι 𝕜) :
    (A * B)ᴴ * M * (A * B) = Bᴴ * (Aᴴ * M * A) * B := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private lemma skew_conjTranspose_mul_mul {ι κ : Type*} [Fintype ι]
    {S : Matrix ι ι 𝕜} (hS : S = -Sᴴ) (A : Matrix ι κ 𝕜) :
    Aᴴ * S * A = -(Aᴴ * S * A)ᴴ := by
  have hSh : Sᴴ = -S := by conv_lhs => rw [hS]; rw [conjTranspose_neg, conjTranspose_conjTranspose]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hSh]
  simp [Matrix.mul_assoc]

private lemma dotProduct_conjTranspose_mul_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) (M : Matrix ι ι 𝕜) (z : κ → 𝕜) :
    star (A *ᵥ z) ⬝ᵥ M *ᵥ (A *ᵥ z) = star z ⬝ᵥ (Aᴴ * M * A) *ᵥ z := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]

private lemma star_dotProduct_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ Mᴴ *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_eq_zero_of_col_ker {ι κ : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜}
    {U : Matrix ι κ 𝕜} (h : ∀ j : κ, M.toEuclideanLin (WithLp.toLp 2 (fun s ↦ U s j)) = 0) :
    M * U = 0 := by
  ext r j
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    using congr_fun (congr_arg WithLp.ofLp (h j)) r

private lemma exists_orthogonal_split_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    ∃ (m₁ m₂ : ℕ) (U₁ : Matrix ι (Fin m₁) 𝕜) (U₂ : Matrix ι (Fin m₂) 𝕜),
      let U := Matrix.fromCols U₁ U₂
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        (∀ x : Fin m₁ → 𝕜, WithLp.toLp 2 (U₁ *ᵥ x) ∈ Wᗮ) ∧
        (∀ j : Fin m₂, WithLp.toLp 2 (fun r ↦ U₂ r j) ∈ W) := by
  let b₁ := stdOrthonormalBasis 𝕜 Wᗮ
  let b₂ := stdOrthonormalBasis 𝕜 W
  let U₁ : Matrix ι (Fin (Module.finrank 𝕜 Wᗮ)) 𝕜 :=
    Matrix.of fun r i ↦ (b₁ i : EuclideanSpace 𝕜 ι).ofLp r
  let U₂ : Matrix ι (Fin (Module.finrank 𝕜 W)) 𝕜 :=
    Matrix.of fun r j ↦ (b₂ j : EuclideanSpace 𝕜 ι).ofLp r
  let U := Matrix.fromCols U₁ U₂
  have hinner_eq : ∀ u w : EuclideanSpace 𝕜 ι,
      (∑ r : ι, star (u.ofLp r) * w.ofLp r) = ⟪u, w⟫_𝕜 := fun u w ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hUU : Uᴴ * U = 1 := by
    ext (i | j) (k | l) <;>
      simp only [U, U₁, U₂, Matrix.mul_apply, conjTranspose_apply, fromCols_apply_inl,
        fromCols_apply_inr, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        ite_false, Matrix.of_apply, hinner_eq]
    · exact orthonormal_iff_ite.mp b₁.orthonormal i k
    · exact inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal (b₂ l).2 (b₁ i).2)
    · exact Submodule.inner_right_of_mem_orthogonal (b₂ j).2 (b₁ k).2
    · exact orthonormal_iff_ite.mp b₂.orthonormal j l
  have hcard : Fintype.card (Fin (Module.finrank 𝕜 Wᗮ) ⊕ Fin (Module.finrank 𝕜 W)) =
      Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm]
    exact W.finrank_add_finrank_orthogonal.trans (finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι))
  refine ⟨_, _, U₁, U₂, hUU,
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard.symm)).mpr hUU,
    fun x ↦ ?_, fun j ↦ (b₂ j).2⟩
  have hsum : WithLp.toLp 2 (U₁ *ᵥ x) = ∑ i, x i • (b₁ i : EuclideanSpace 𝕜 ι) := by
    apply WithLp.ofLp_injective 2; ext r; simp [U₁, Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum]; exact Submodule.sum_mem Wᗮ fun i _ ↦ Wᗮ.smul_mem (x i) (b₁ i).2

private lemma step1_flow_split (sys : DHDAESystem I 𝕜) :
    ∃ (m₁₂ m₃₄₅ : ℕ) (V₁ : Matrix I (Fin m₁₂ ⊕ Fin m₃₄₅) 𝕜)
      (E_pos : Matrix (Fin m₁₂) (Fin m₁₂) 𝕜),
      V₁ᴴ * V₁ = 1 ∧ V₁ * V₁ᴴ = 1 ∧ E_pos.PosDef ∧
        V₁ᴴ * sys.E * V₁ = Matrix.fromBlocks E_pos 0 0 0 := by
  let W := LinearMap.ker sys.E.toEuclideanLin
  obtain ⟨m₁₂, m₃₄₅, V₁₁, V₁₂, hV₁_mul, hmul_V₁, hmem_orth, hmem_ker⟩ :=
    exists_orthogonal_split_unitary (𝕜 := 𝕜) W
  have hEV₁₂ : sys.E * V₁₂ = 0 := mul_eq_zero_of_col_ker hmem_ker
  have hV₁₂E : V₁₂ᴴ * sys.E = 0 := by
    rw [← sys.isHermitian_E.eq, ← conjTranspose_mul, hEV₁₂, conjTranspose_zero]
  let E_pos := V₁₁ᴴ * sys.E * V₁₁
  have hconj : (Matrix.fromCols V₁₁ V₁₂)ᴴ * sys.E * Matrix.fromCols V₁₁ V₁₂ =
      Matrix.fromBlocks E_pos 0 0 0 := by
    rw [fromCols_conjTranspose_mul_mul,
      show V₁₁ᴴ * sys.E * V₁₂ = 0 by rw [Matrix.mul_assoc, hEV₁₂, Matrix.mul_zero],
      show V₁₂ᴴ * sys.E * V₁₁ = 0 by rw [hV₁₂E, Matrix.zero_mul],
      show V₁₂ᴴ * sys.E * V₁₂ = 0 by rw [hV₁₂E, Matrix.zero_mul]]
  have hpd : E_pos.PosDef := by
    rw [(sys.posSemidef_E.conjTranspose_mul_mul_same V₁₁).posDef_iff_mulVec_injective]
    intro x y hxy
    have h0 : E_pos *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hdot : star (V₁₁ *ᵥ (x - y)) ⬝ᵥ sys.E *ᵥ (V₁₁ *ᵥ (x - y)) = 0 := by
      rw [dotProduct_conjTranspose_mul_mul, show V₁₁ᴴ * sys.E * V₁₁ = E_pos from rfl, h0,
        dotProduct_zero]
    have hz_ker : WithLp.toLp 2 (V₁₁ *ᵥ (x - y)) ∈ W :=
      WithLp.ofLp_injective 2 (sys.posSemidef_E.dotProduct_mulVec_zero_iff.mp hdot)
    have hmem : WithLp.toLp 2 (V₁₁ *ᵥ (x - y)) ∈ W ⊓ Wᗮ := ⟨hz_ker, hmem_orth (x - y)⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    have hV₁₁_id : V₁₁ᴴ * V₁₁ = 1 := by
      ext i k; simpa [Matrix.mul_apply, Matrix.one_apply] using
        congr_fun₂ hV₁_mul (Sum.inl i) (Sum.inl k)
    exact sub_eq_zero.mp (mulVec_injective_of_conjTranspose_mul_one hV₁₁_id
      ((congr_arg WithLp.ofLp hmem).trans (mulVec_zero V₁₁).symm))
  exact ⟨m₁₂, m₃₄₅, Matrix.fromCols V₁₁ V₁₂, E_pos, hV₁_mul, hmul_V₁, hpd, hconj⟩

private lemma re_dotProduct_skew_eq_zero {ι : Type*} [Fintype ι] {S : Matrix ι ι 𝕜}
    (hS : S = -Sᴴ) (v : ι → 𝕜) : RCLike.re (star v ⬝ᵥ S *ᵥ v) = 0 := by
  have hSh : Sᴴ = -S := by conv_lhs => rw [hS]; rw [conjTranspose_neg, conjTranspose_conjTranspose]
  have hre := congr_arg RCLike.re (show star (star v ⬝ᵥ S *ᵥ v) = -(star v ⬝ᵥ S *ᵥ v) by
    rw [star_dotProduct_mulVec, hSh, neg_mulVec, dotProduct_neg])
  rw [RCLike.star_def, RCLike.conj_re, map_neg] at hre; linarith

private lemma step2_alg_split {m₃₄₅ : ℕ} {J_b R_b : Matrix (Fin m₃₄₅) (Fin m₃₄₅) 𝕜}
    (hJ : J_b = -J_bᴴ) (hR : R_b.PosSemidef) :
    ∃ (n₃ m₄₅ : ℕ) (U₂ : Matrix (Fin m₃₄₅) (Fin n₃ ⊕ Fin m₄₅) 𝕜)
      (J₃₃ R₃₃ : Matrix (Fin n₃) (Fin n₃) 𝕜),
      U₂ᴴ * U₂ = 1 ∧ U₂ * U₂ᴴ = 1 ∧ IsUnit (J₃₃ - R₃₃) ∧
        U₂ᴴ * J_b * U₂ = Matrix.fromBlocks J₃₃ 0 0 0 ∧
        U₂ᴴ * R_b * U₂ = Matrix.fromBlocks R₃₃ 0 0 0 := by
  let W₄₅ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m₃₄₅)) :=
    LinearMap.ker J_b.toEuclideanLin ⊓ LinearMap.ker R_b.toEuclideanLin
  obtain ⟨n₃, m₄₅, U_l, U_r, hUU, hUUt, hmem_orth, hmem_ker⟩ :=
    exists_orthogonal_split_unitary (𝕜 := 𝕜) W₄₅
  let U₂ := Matrix.fromCols U_l U_r
  have hJ_Ur : J_b * U_r = 0 := mul_eq_zero_of_col_ker fun j ↦ (hmem_ker j).1
  have hR_Ur : R_b * U_r = 0 := mul_eq_zero_of_col_ker fun j ↦ (hmem_ker j).2
  have hUr_J : U_rᴴ * J_b = 0 := by
    have hJh : J_bᴴ = -J_b := by
      conv_lhs => rw [hJ]; rw [conjTranspose_neg, conjTranspose_conjTranspose]
    simpa [conjTranspose_mul] using (show (J_bᴴ * U_r)ᴴ = 0 by
      rw [hJh, Matrix.neg_mul, hJ_Ur, neg_zero, conjTranspose_zero])
  have hUr_R : U_rᴴ * R_b = 0 := by
    rw [← hR.isHermitian.eq, ← conjTranspose_mul, hR_Ur, conjTranspose_zero]
  let J₃₃ := U_lᴴ * J_b * U_l
  let R₃₃ := U_lᴴ * R_b * U_l
  have hconjJ : U₂ᴴ * J_b * U₂ = Matrix.fromBlocks J₃₃ 0 0 0 := by
    dsimp only [U₂, J₃₃]; rw [fromCols_conjTranspose_mul_mul,
      show U_lᴴ * J_b * U_r = 0 by rw [Matrix.mul_assoc, hJ_Ur, Matrix.mul_zero],
      show U_rᴴ * J_b * U_l = 0 by rw [hUr_J, Matrix.zero_mul],
      show U_rᴴ * J_b * U_r = 0 by rw [hUr_J, Matrix.zero_mul]]
  have hconjR : U₂ᴴ * R_b * U₂ = Matrix.fromBlocks R₃₃ 0 0 0 := by
    dsimp only [U₂, R₃₃]; rw [fromCols_conjTranspose_mul_mul,
      show U_lᴴ * R_b * U_r = 0 by rw [Matrix.mul_assoc, hR_Ur, Matrix.mul_zero],
      show U_rᴴ * R_b * U_l = 0 by rw [hUr_R, Matrix.zero_mul],
      show U_rᴴ * R_b * U_r = 0 by rw [hUr_R, Matrix.zero_mul]]
  have hu : IsUnit (J₃₃ - R₃₃) := by
    rw [isUnit_iff_forall_mulVec_eq_zero]; intro x hx
    let v := U_l *ᵥ x
    have hv_eq : v = U₂ *ᵥ Sum.elim x 0 := by ext r; simp [U₂, v, Matrix.mulVec, dotProduct]
    have hUh_v : U₂ᴴ *ᵥ ((J_b - R_b) *ᵥ v) = 0 := by
      have hconjJR : U₂ᴴ * (J_b - R_b) * U₂ = Matrix.fromBlocks (J₃₃ - R₃₃) 0 0 0 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hconjJ, hconjR]; ext (a | b) (c | d) <;> simp
      rw [hv_eq, mulVec_mulVec, mulVec_mulVec, hconjJR]
      simp [fromBlocks_mulVec, hx]
    have hUUt' : (U₂ᴴ)ᴴ * U₂ᴴ = 1 := by simpa [U₂] using hUUt
    have hJRv : (J_b - R_b) *ᵥ v = 0 :=
      mulVec_injective_of_conjTranspose_mul_one hUUt' (hUh_v.trans (mulVec_zero U₂ᴴ).symm)
    have hRv0 : R_b *ᵥ v = 0 := by
      have hre0 : RCLike.re (star v ⬝ᵥ (J_b - R_b) *ᵥ v) = 0 := by
        rw [hJRv, dotProduct_zero, map_zero]
      rw [sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_skew_eq_zero hJ v, zero_sub,
        neg_eq_zero] at hre0
      have hpsd_im : star (star v ⬝ᵥ R_b *ᵥ v) = star v ⬝ᵥ R_b *ᵥ v := by
        rw [star_dotProduct_mulVec, hR.isHermitian.eq]
      exact hR.dotProduct_mulVec_zero_iff.mp
        (by rw [← RCLike.conj_eq_iff_re.mp hpsd_im, hre0, RCLike.ofReal_zero])
    have hJv0 : J_b *ᵥ v = 0 := by
      rw [sub_mulVec] at hJRv; exact (sub_eq_zero.mp hJRv).trans hRv0
    have hv_ker : WithLp.toLp 2 v ∈ W₄₅ :=
      ⟨WithLp.ofLp_injective 2 hJv0, WithLp.ofLp_injective 2 hRv0⟩
    have hmem : WithLp.toLp 2 v ∈ W₄₅ ⊓ W₄₅ᗮ := ⟨hv_ker, hmem_orth x⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    have hUl_id : U_lᴴ * U_l = 1 := by
      ext i k; simpa [U₂, Matrix.mul_apply, Matrix.one_apply] using
        congr_fun₂ hUU (Sum.inl i) (Sum.inl k)
    exact mulVec_injective_of_conjTranspose_mul_one hUl_id
      ((congr_arg WithLp.ofLp hmem).trans (mulVec_zero U_l).symm)
  exact ⟨n₃, m₄₅, U₂, J₃₃, R₃₃, hUU, hUUt, hu, hconjJ, hconjR⟩

private lemma linearIsometryEquiv_to_unitaryMatrix {m : ℕ}
    (L : EuclideanSpace 𝕜 (Fin m) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin m)) :
    ∃ M : Matrix (Fin m) (Fin m) 𝕜,
      Mᴴ * M = 1 ∧ M * Mᴴ = 1 ∧ ∀ x : EuclideanSpace 𝕜 (Fin m), M.toEuclideanLin x = L x := by
  let e := EuclideanSpace.basisFun (Fin m) 𝕜
  let M : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun r c ↦ (L (e c)).ofLp r
  have hinner_eq : ∀ u w : EuclideanSpace 𝕜 (Fin m),
      (∑ r : Fin m, star (u.ofLp r) * w.ofLp r) = ⟪u, w⟫_𝕜 := fun u w ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hMM : Mᴴ * M = 1 := by
    ext i j
    simp only [M, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      hinner_eq, L.inner_map_map]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  refine ⟨M, hMM, mul_eq_one_comm.mp hMM, fun x ↦ ?_⟩
  have hx : x = ∑ c : Fin m, x.ofLp c • e c := by
    apply WithLp.ofLp_injective 2; ext r
    simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  apply WithLp.ofLp_injective 2; ext r
  simp [M, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]

private lemma step3_svd_split {m₁₂ m₄₅ : ℕ} (B : Matrix (Fin m₁₂) (Fin m₄₅) 𝕜) :
    ∃ (n₁ n₂ n₄ n₅ : ℕ) (heq : n₁ = n₄) (P : Matrix (Fin m₁₂) (Fin n₁ ⊕ Fin n₂) 𝕜)
      (Q : Matrix (Fin m₄₅) (Fin n₄ ⊕ Fin n₅) 𝕜) (J₁₄ : Matrix (Fin n₁) (Fin n₄) 𝕜),
      Pᴴ * P = 1 ∧ P * Pᴴ = 1 ∧ Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
        IsUnit ((-J₁₄ᴴ).submatrix (finCongr heq) id) ∧
        Pᴴ * B * Q = Matrix.fromBlocks J₁₄ 0 0 0 := by
  classical
  let e₄₅ := EuclideanSpace.basisFun (Fin m₄₅) 𝕜
  let e₁₂ := EuclideanSpace.basisFun (Fin m₁₂) 𝕜
  obtain ⟨U_op, W_op, hB_fac⟩ :=
    LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp B.toEuclideanLin e₄₅ e₁₂
  obtain ⟨P₀, hP₀_mul, hmul_P₀, hP₀_act⟩ := linearIsometryEquiv_to_unitaryMatrix U_op
  obtain ⟨Q₀, hQ₀_mul, hmul_Q₀, hQ₀_act⟩ := linearIsometryEquiv_to_unitaryMatrix W_op.symm
  let σ : ℕ → ℝ := B.toEuclideanLin.singularValues
  let D : Matrix (Fin m₁₂) (Fin m₄₅) 𝕜 :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then (σ i : 𝕜) else 0
  have hbasis_coord : ∀ {m : ℕ} (k l : Fin m),
      (EuclideanSpace.basisFun (Fin m) 𝕜 k).ofLp l = if l = k then 1 else 0 := fun k l ↦ by
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  have hPBQ : P₀ᴴ * B * Q₀ = D := by
    ext j i
    let M := P₀ᴴ * B * Q₀
    have hact : M.toEuclideanLin (e₄₅ i) =
        Matrix.toLin e₄₅.toBasis e₁₂.toBasis D (e₄₅ i) := by
      rw [show M.toEuclideanLin (e₄₅ i) =
          P₀ᴴ.toEuclideanLin (B.toEuclideanLin (Q₀.toEuclideanLin (e₄₅ i))) by
        simp [M, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], hQ₀_act, hB_fac]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        W_op.apply_symm_apply, ← hP₀_act]
      apply WithLp.ofLp_injective 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec, hP₀_mul, one_mulVec]
      rfl
    have hval := congr_fun (congr_arg WithLp.ofLp hact) j
    rw [Matrix.toLin_of_ite_val_eq_apply (d := fun k ↦ (σ k : 𝕜))] at hval
    have lhs_eq : (M.toEuclideanLin (e₄₅ i)).ofLp j = M j i := by
      simp [e₄₅, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [lhs_eq] at hval
    change M j i = D j i
    split_ifs at hval with hi
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, e₁₂, hbasis_coord, smul_eq_mul, D,
        Matrix.of_apply] at hval ⊢
      by_cases hji : (j : ℕ) = i
      · have hj_eq : j = ⟨i, hi⟩ := Fin.ext hji; subst hj_eq; simpa using hval
      · have hj_ne : j ≠ ⟨(i : ℕ), hi⟩ := fun h ↦ hji (congr_arg Fin.val h)
        simpa [hji, hj_ne] using hval
    · have hji : (j : ℕ) ≠ i := fun h ↦ hi (h ▸ j.isLt)
      simpa [D, hji] using hval
  have hσ_nonneg : ∀ k, 0 ≤ σ k := B.toEuclideanLin.singularValues_nonneg
  have hσ_anti : Antitone σ := fun a b hab ↦ by
    nlinarith [B.toEuclideanLin.sq_singularValues_antitone hab, hσ_nonneg a, hσ_nonneg b]
  have hσ_end : σ (min m₄₅ m₁₂) = 0 := by
    rcases le_total m₄₅ m₁₂ with hle | hle
    · rw [min_eq_left hle]
      exact B.toEuclideanLin.singularValues_of_finrank_le (by simp [finrank_euclideanSpace])
    · rw [min_eq_right hle]
      exact B.toEuclideanLin.singularValues_of_finrank_le_right (by simp [finrank_euclideanSpace])
  have hex0 : ∃ k, σ k = 0 := ⟨min m₄₅ m₁₂, hσ_end⟩
  let n₁ := Nat.find hex0
  have hn₁_le_min : n₁ ≤ min m₄₅ m₁₂ := Nat.find_min' hex0 hσ_end
  have hn₁_le_12 : n₁ ≤ m₁₂ := le_trans hn₁_le_min (min_le_right _ _)
  have hn₁_le_45 : n₁ ≤ m₄₅ := le_trans hn₁_le_min (min_le_left _ _)
  have hσ_zero : ∀ k, n₁ ≤ k → σ k = 0 := fun k hk ↦
    le_antisymm ((Nat.find_spec hex0) ▸ hσ_anti hk) (hσ_nonneg k)
  let ep : Fin n₁ ⊕ Fin (m₁₂ - n₁) ≃ Fin m₁₂ := finSumFinEquiv.trans (finCongr (by omega))
  let eq : Fin n₁ ⊕ Fin (m₄₅ - n₁) ≃ Fin m₄₅ := finSumFinEquiv.trans (finCongr (by omega))
  let P := P₀.submatrix id ep
  let Q := Q₀.submatrix id eq
  obtain ⟨hPP, hPPt⟩ := submatrix_unitary_right hP₀_mul hmul_P₀ ep
  obtain ⟨hQQ, hQQt⟩ := submatrix_unitary_right hQ₀_mul hmul_Q₀ eq
  let J₁₄ : Matrix (Fin n₁) (Fin n₁) 𝕜 := Matrix.diagonal fun i : Fin n₁ ↦ (σ i : 𝕜)
  have hu : IsUnit ((-J₁₄ᴴ).submatrix (finCongr rfl) id) := by
    rw [finCongr_refl, Equiv.coe_refl, submatrix_id_id, IsUnit.neg_iff,
      Matrix.isUnit_iff_isUnit_det, det_conjTranspose,
      show J₁₄ = Matrix.diagonal (fun i : Fin n₁ ↦ (σ i : 𝕜)) from rfl, det_diagonal,
      isUnit_iff_ne_zero, star_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ RCLike.ofReal_ne_zero.mpr (Nat.find_min hex0 i.isLt)
  have hPBQ' : Pᴴ * B * Q = Matrix.fromBlocks J₁₄ 0 0 0 := by
    rw [show Pᴴ * B * Q = D.submatrix ep eq by rw [← hPBQ]; ext p q; simp [P, Q, Matrix.mul_apply]]
    ext (i₁ | i₂) (j₄ | j₅)
    · by_cases hij : i₁ = j₄
      · subst hij; simp [ep, eq, finSumFinEquiv_apply_left, Fin.val_castAdd, D, J₁₄]
      · simp [ep, eq, finSumFinEquiv_apply_left, Fin.val_castAdd, D, J₁₄, hij,
          show (i₁ : ℕ) ≠ j₄ from fun h ↦ hij (Fin.ext h)]
    · simp [ep, eq, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd, D, show (i₁ : ℕ) ≠ n₁ + j₅ by omega]
    · simp [ep, eq, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd, D, show n₁ + (i₂ : ℕ) ≠ j₄ by omega]
    · simp only [submatrix_apply, ep, eq, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply_coe, Fin.val_natAdd, D, Matrix.of_apply, fromBlocks_apply₂₂,
        Matrix.zero_apply]
      rw [hσ_zero (n₁ + j₅) (by omega)]; simp
  exact ⟨n₁, m₁₂ - n₁, n₁, m₄₅ - n₁, rfl, P, Q, J₁₄, hPP, hPPt, hQQ, hQQt, hu, hPBQ'⟩

/-- Constructive existence of a five-block unitary staircase form for every constant-coefficient
linear dHDAE system. -/
theorem exists_staircaseForm (sys : DHDAESystem I 𝕜) : Nonempty sys.StaircaseForm := by
  obtain ⟨m₁₂, m₃₄₅, V₁, E_pos, hV₁_mul, hmul_V₁, hpd_E, hconj_E₁⟩ := step1_flow_split sys
  let J₁ := V₁ᴴ * sys.J * V₁
  let R₁ := V₁ᴴ * sys.R * V₁
  have hJ₁_skew : J₁ = -J₁ᴴ := skew_conjTranspose_mul_mul sys.skew_J V₁
  have hJb_skew : J₁.toBlocks₂₂ = -J₁.toBlocks₂₂ᴴ :=
    Matrix.ext fun i j ↦ congr_fun₂ hJ₁_skew (Sum.inr i) (Sum.inr j)
  obtain ⟨n₃, m₄₅, U₂, J₃₃, R₃₃, hU₂_mul, hmul_U₂, hu_JR₃₃, hconj_Jb, hconj_Rb⟩ :=
    step2_alg_split hJb_skew (sys.posSemidef_R.conjTranspose_mul_mul_same V₁).toBlocks₂₂
  have hconj_Rb' : U₂ᴴ * R₁.toBlocks₂₂ * U₂ = Matrix.fromBlocks R₃₃ 0 0 0 := hconj_Rb
  let e_ass : (Fin m₁₂ ⊕ Fin n₃) ⊕ Fin m₄₅ ≃ Fin m₁₂ ⊕ (Fin n₃ ⊕ Fin m₄₅) := Equiv.sumAssoc _ _ _
  let W₂_raw : Matrix (Fin m₁₂ ⊕ Fin m₃₄₅) (Fin m₁₂ ⊕ (Fin n₃ ⊕ Fin m₄₅)) 𝕜 :=
    Matrix.fromBlocks 1 0 0 U₂
  let W₂ := W₂_raw.submatrix id e_ass
  let V₂ := V₁ * W₂
  have hW₂_raw_mul : W₂_rawᴴ * W₂_raw = 1 := by
    simp [W₂_raw, fromBlocks_conjTranspose, fromBlocks_multiply, hU₂_mul, ← fromBlocks_one]
  have hmul_W₂_raw : W₂_raw * W₂_rawᴴ = 1 := by
    simp [W₂_raw, fromBlocks_conjTranspose, fromBlocks_multiply, hmul_U₂, ← fromBlocks_one]
  obtain ⟨hW₂_mul, hmul_W₂⟩ := submatrix_unitary_right hW₂_raw_mul hmul_W₂_raw e_ass
  obtain ⟨hV₂_mul, hmul_V₂⟩ := mul_unitary_pair hV₁_mul hmul_V₁ hW₂_mul hmul_W₂
  have hE₂ : V₂ᴴ * sys.E * V₂ = Matrix.fromBlocks (Matrix.fromBlocks E_pos 0 0 0) 0 0 0 := by
    have hsub : V₂ᴴ * sys.E * V₂ =
        (W₂_rawᴴ * Matrix.fromBlocks E_pos 0 0 0 * W₂_raw).submatrix e_ass e_ass := by
      change (V₁ * W₂)ᴴ * sys.E * (V₁ * W₂) = _
      rw [conj_mul_assoc, hconj_E₁]; exact submatrix_conjTranspose_mul_mul W₂_raw _ e_ass
    rw [hsub, show W₂_rawᴴ * Matrix.fromBlocks E_pos 0 0 0 * W₂_raw =
      Matrix.fromBlocks E_pos 0 0 0 by simp [W₂_raw, fromBlocks_conjTranspose, fromBlocks_multiply]]
    ext ((i₁₂ | i₃) | i₄₅) ((j₁₂ | j₃) | j₄₅) <;> rfl
  let R₂ := V₂ᴴ * sys.R * V₂
  have hR₂_psd : R₂.PosSemidef := sys.posSemidef_R.conjTranspose_mul_mul_same V₂
  have hR₂_raw : W₂_rawᴴ * R₁ * W₂_raw =
      Matrix.fromBlocks R₁.toBlocks₁₁ (R₁.toBlocks₁₂ * U₂)
        (U₂ᴴ * R₁.toBlocks₂₁) (Matrix.fromBlocks R₃₃ 0 0 0) := by
    conv_lhs => enter [1, 2]; rw [← Matrix.fromBlocks_toBlocks R₁]
    simp [W₂_raw, fromBlocks_conjTranspose, fromBlocks_multiply, hconj_Rb']
  have hR₂_eq : R₂ = (W₂_rawᴴ * R₁ * W₂_raw).submatrix e_ass e_ass := by
    change (V₁ * W₂)ᴴ * sys.R * (V₁ * W₂) = _
    rw [conj_mul_assoc]; exact submatrix_conjTranspose_mul_mul W₂_raw R₁ e_ass
  have hR₂_22 : R₂.toBlocks₂₂ = 0 := by
    ext i₄₅ j₄₅; simp [hR₂_eq, hR₂_raw, e_ass, Matrix.toBlocks₂₂]
  have hR₂_33 : R₂.toBlocks₁₁.toBlocks₂₂ = R₃₃ := by
    ext i₃ j₃; simp [hR₂_eq, hR₂_raw, e_ass, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
  let J₂ := V₂ᴴ * sys.J * V₂
  have hJ₂_skew : J₂ = -J₂ᴴ := skew_conjTranspose_mul_mul sys.skew_J V₂
  have hJ₂_raw : W₂_rawᴴ * J₁ * W₂_raw =
      Matrix.fromBlocks J₁.toBlocks₁₁ (J₁.toBlocks₁₂ * U₂)
        (U₂ᴴ * J₁.toBlocks₂₁) (Matrix.fromBlocks J₃₃ 0 0 0) := by
    conv_lhs => enter [1, 2]; rw [← Matrix.fromBlocks_toBlocks J₁]
    simp [W₂_raw, fromBlocks_conjTranspose, fromBlocks_multiply, hconj_Jb]
  have hJ₂_eq : J₂ = (W₂_rawᴴ * J₁ * W₂_raw).submatrix e_ass e_ass := by
    change (V₁ * W₂)ᴴ * sys.J * (V₁ * W₂) = _
    rw [conj_mul_assoc]; exact submatrix_conjTranspose_mul_mul W₂_raw J₁ e_ass
  have hJ₂_33 : J₂.toBlocks₁₁.toBlocks₂₂ = J₃₃ := by
    ext i₃ j₃; simp [hJ₂_eq, hJ₂_raw, e_ass, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
  let B : Matrix (Fin m₁₂) (Fin m₄₅) 𝕜 :=
    Matrix.of fun i₁₂ j₄₅ ↦ J₂ (Sum.inl (Sum.inl i₁₂)) (Sum.inr j₄₅)
  obtain ⟨n₁, n₂, n₄, n₅, heq, P, Q, J₁₄, hPP, hPPt, hQQ, hQQt, hu_J₄₁, hPBQ⟩ := step3_svd_split B
  let M₃_P : Matrix (Fin m₁₂ ⊕ Fin n₃) ((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) 𝕜 := Matrix.fromBlocks P 0 0 1
  let W₃ : Matrix ((Fin m₁₂ ⊕ Fin n₃) ⊕ Fin m₄₅) (StaircaseIdx n₁ n₂ n₃ n₄ n₅) 𝕜 :=
    Matrix.fromBlocks M₃_P 0 0 Q
  let V := V₂ * W₃
  have hW₃_mul : W₃ᴴ * W₃ = 1 := by
    simp [W₃, M₃_P, fromBlocks_conjTranspose, fromBlocks_multiply, hPP, hQQ, ← fromBlocks_one]
  have hmul_W₃ : W₃ * W₃ᴴ = 1 := by
    simp [W₃, M₃_P, fromBlocks_conjTranspose, fromBlocks_multiply, hPPt, hQQt, ← fromBlocks_one]
  obtain ⟨hV_mul, hmul_V⟩ := mul_unitary_pair hV₂_mul hmul_V₂ hW₃_mul hmul_W₃
  let E₁₂_blk := Pᴴ * E_pos * P
  have hpd_E₁₂ : (Matrix.fromBlocks E₁₂_blk.toBlocks₁₁ E₁₂_blk.toBlocks₁₂
      E₁₂_blk.toBlocks₂₁ E₁₂_blk.toBlocks₂₂).PosDef := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hpd_E.conjTranspose_mul_mul_same (mulVec_injective_of_conjTranspose_mul_one hPP)
  have hconj_E : Vᴴ * sys.E * V = staircaseFlow E₁₂_blk.toBlocks₁₁ E₁₂_blk.toBlocks₁₂
      E₁₂_blk.toBlocks₂₁ E₁₂_blk.toBlocks₂₂ := by
    rw [show Vᴴ * sys.E * V = W₃ᴴ * (V₂ᴴ * sys.E * V₂) * W₃ from conj_mul_assoc V₂ W₃ sys.E,
      hE₂, staircaseFlow_def, Matrix.fromBlocks_toBlocks]
    simp [W₃, M₃_P, E₁₂_blk, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_assoc]
  let R₁₂₃ := M₃_Pᴴ * R₂.toBlocks₁₁ * M₃_P
  have hR₁₂₃_33 : R₁₂₃.toBlocks₂₂ = R₃₃ := by
    dsimp only [R₁₂₃]; conv_lhs => enter [1, 1, 2]; rw [← Matrix.fromBlocks_toBlocks R₂.toBlocks₁₁]
    simpa [M₃_P, fromBlocks_conjTranspose, fromBlocks_multiply] using hR₂_33
  let R₁₃ := Matrix.of fun i₁ j₃ ↦ R₁₂₃.toBlocks₁₂ (Sum.inl i₁) j₃
  let R₂₃ := Matrix.of fun i₂ j₃ ↦ R₁₂₃.toBlocks₁₂ (Sum.inr i₂) j₃
  let R₃₁ := Matrix.of fun i₃ j₁ ↦ R₁₂₃.toBlocks₂₁ i₃ (Sum.inl j₁)
  let R₃₂ := Matrix.of fun i₃ j₂ ↦ R₁₂₃.toBlocks₂₁ i₃ (Sum.inr j₂)
  have hconj_R : Vᴴ * sys.R * V =
      staircaseDissip R₁₂₃.toBlocks₁₁.toBlocks₁₁ R₁₂₃.toBlocks₁₁.toBlocks₁₂ R₁₃
        R₁₂₃.toBlocks₁₁.toBlocks₂₁ R₁₂₃.toBlocks₁₁.toBlocks₂₂ R₂₃ R₃₁ R₃₂ R₃₃ := by
    have hR₂_blk : R₂ = Matrix.fromBlocks R₂.toBlocks₁₁ 0 0 0 := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks R₂,
        hR₂_psd.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero hR₂_22,
        hR₂_psd.toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero hR₂_22, hR₂_22]
    have hW₃R₂ : W₃ᴴ * R₂ * W₃ = Matrix.fromBlocks R₁₂₃ 0 0 0 := by
      conv_lhs => enter [1, 2]; rw [hR₂_blk]
      simp [W₃, R₁₂₃, fromBlocks_conjTranspose, fromBlocks_multiply]
    rw [show Vᴴ * sys.R * V = W₃ᴴ * R₂ * W₃ from conj_mul_assoc V₂ W₃ sys.R,
      hW₃R₂, ← hR₁₂₃_33, staircaseDissip_def]
    ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) (((j₁ | j₂) | j₃) | (j₄ | j₅)) <;> rfl
  let J₁₂₃ := M₃_Pᴴ * J₂.toBlocks₁₁ * M₃_P
  have hJ₁₂₃_33 : J₁₂₃.toBlocks₂₂ = J₃₃ := by
    dsimp only [J₁₂₃]; conv_lhs => enter [1, 1, 2]; rw [← Matrix.fromBlocks_toBlocks J₂.toBlocks₁₁]
    simpa [M₃_P, fromBlocks_conjTranspose, fromBlocks_multiply] using hJ₂_33
  have hJ₂_blk : J₂ = Matrix.fromBlocks J₂.toBlocks₁₁ (Matrix.fromRows B 0)
      (Matrix.fromCols (-Bᴴ) 0) 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J₂]
    congr 1
    · ext (i₁₂ | i₃) j₄₅; · rfl
      · simp [hJ₂_eq, hJ₂_raw, e_ass, Matrix.toBlocks₁₂]
    · ext i₄₅ (j₁₂ | j₃)
      · simpa [B, Matrix.toBlocks₂₁, conjTranspose_apply] using
          congr_fun₂ hJ₂_skew (Sum.inr i₄₅) (Sum.inl (Sum.inl j₁₂))
      · simp [hJ₂_eq, hJ₂_raw, e_ass, Matrix.toBlocks₂₁]
    · ext i₄₅ j₄₅; simp [hJ₂_eq, hJ₂_raw, e_ass, Matrix.toBlocks₂₂]
  let J₁₃ := Matrix.of fun i₁ j₃ ↦ J₁₂₃.toBlocks₁₂ (Sum.inl i₁) j₃
  let J₂₃ := Matrix.of fun i₂ j₃ ↦ J₁₂₃.toBlocks₁₂ (Sum.inr i₂) j₃
  let J₃₁ := Matrix.of fun i₃ j₁ ↦ J₁₂₃.toBlocks₂₁ i₃ (Sum.inl j₁)
  let J₃₂ := Matrix.of fun i₃ j₂ ↦ J₁₂₃.toBlocks₂₁ i₃ (Sum.inr j₂)
  have hconj_J : Vᴴ * sys.J * V =
      staircaseSkew J₁₂₃.toBlocks₁₁.toBlocks₁₁ J₁₂₃.toBlocks₁₁.toBlocks₁₂ J₁₃
        J₁₂₃.toBlocks₁₁.toBlocks₂₁ J₁₂₃.toBlocks₁₁.toBlocks₂₂ J₂₃ J₃₁ J₃₂ J₃₃ J₁₄ (-J₁₄ᴴ) := by
    have hPBQ_adj : Qᴴ * (-Bᴴ) * P = Matrix.fromBlocks (-J₁₄ᴴ) 0 0 0 := by
      have hc := congr_arg conjTranspose hPBQ
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, fromBlocks_conjTranspose,
        conjTranspose_zero] at hc
      calc Qᴴ * (-Bᴴ) * P = -(Qᴴ * (Bᴴ * P)) := by
            simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Matrix.fromBlocks J₁₄ᴴ 0 0 0) := by rw [hc]
        _ = Matrix.fromBlocks (-J₁₄ᴴ) 0 0 0 := by ext (a | b) (c | d) <;> simp
    have h14_prod : M₃_Pᴴ * Matrix.fromRows B 0 * Q =
        Matrix.fromRows (Matrix.fromBlocks J₁₄ 0 0 0) 0 := by
      rw [← hPBQ]; ext ((i₁ | i₂) | i₃) (j₄ | j₅) <;> simp [M₃_P, Matrix.mul_apply]
    have h41_prod : Qᴴ * Matrix.fromCols (-Bᴴ) 0 * M₃_P =
        Matrix.fromCols (Matrix.fromBlocks (-J₁₄ᴴ) 0 0 0) 0 := by
      rw [← hPBQ_adj]; ext (i₄ | i₅) ((j₁ | j₂) | j₃) <;> simp [M₃_P, Matrix.mul_apply]
    have hW₃J₂ : W₃ᴴ * J₂ * W₃ = Matrix.fromBlocks J₁₂₃
        (Matrix.fromRows (Matrix.fromBlocks J₁₄ 0 0 0) 0)
        (Matrix.fromCols (Matrix.fromBlocks (-J₁₄ᴴ) 0 0 0) 0) 0 := by
      conv_lhs => enter [1, 2]; rw [hJ₂_blk]
      simp only [W₃, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [show (M₃_Pᴴ * J₂.toBlocks₁₁) * M₃_P = J₁₂₃ by rfl, h14_prod, h41_prod]
    rw [show Vᴴ * sys.J * V = W₃ᴴ * J₂ * W₃ from conj_mul_assoc V₂ W₃ sys.J,
      hW₃J₂, ← hJ₁₂₃_33, staircaseSkew_def]
    ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) (((j₁ | j₂) | j₃) | (j₄ | j₅)) <;> rfl
  exact ⟨⟨n₁, n₂, n₃, n₄, n₅, heq, V, hV_mul, hmul_V,
    E₁₂_blk.toBlocks₁₁, E₁₂_blk.toBlocks₁₂, E₁₂_blk.toBlocks₂₁, E₁₂_blk.toBlocks₂₂,
    J₁₂₃.toBlocks₁₁.toBlocks₁₁, J₁₂₃.toBlocks₁₁.toBlocks₁₂, J₁₃,
    J₁₂₃.toBlocks₁₁.toBlocks₂₁, J₁₂₃.toBlocks₁₁.toBlocks₂₂, J₂₃,
    J₃₁, J₃₂, J₃₃, J₁₄, -J₁₄ᴴ,
    R₁₂₃.toBlocks₁₁.toBlocks₁₁, R₁₂₃.toBlocks₁₁.toBlocks₁₂, R₁₃,
    R₁₂₃.toBlocks₁₁.toBlocks₂₁, R₁₂₃.toBlocks₁₁.toBlocks₂₂, R₂₃,
    R₃₁, R₃₂, R₃₃, hpd_E₁₂, hu_JR₃₃, rfl, hu_J₄₁, hconj_E, hconj_J, hconj_R⟩⟩

/-- Unitary-group formulation of the staircase decomposition on `Fin n`: for every
`sys : DHDAESystem (Fin n) 𝕜`, there exist a staircase form `st : sys.StaircaseForm`, an
order-preserving block equivalence `e : StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅ ≃ Fin n`, and an
actual unitary matrix `V_unit : unitaryGroup (Fin n) 𝕜` conjugating `sys.E`, `sys.J`, and `sys.R`
into the reindexed staircase matrices. -/
theorem exists_unitary_staircaseForm {n : ℕ} (sys : DHDAESystem (Fin n) 𝕜) :
    ∃ (st : sys.StaircaseForm) (e : StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅ ≃ Fin n)
      (V_unit : unitaryGroup (Fin n) 𝕜),
      (V_unit : Matrix (Fin n) (Fin n) 𝕜) = st.V.submatrix id e.symm ∧
      ((star V_unit : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * sys.E *
          (V_unit : Matrix (Fin n) (Fin n) 𝕜) = st.flowMatrix.submatrix e.symm e.symm ∧
      ((star V_unit : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * sys.J *
          (V_unit : Matrix (Fin n) (Fin n) 𝕜) = st.skewMatrix.submatrix e.symm e.symm ∧
      ((star V_unit : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * sys.R *
          (V_unit : Matrix (Fin n) (Fin n) 𝕜) = st.dissipMatrix.submatrix e.symm e.symm := by
  obtain ⟨st⟩ := sys.exists_staircaseForm
  let e := staircaseFinEquiv (st.card_eq.trans (Fintype.card_fin n))
  obtain ⟨_, hUUt⟩ := submatrix_unitary_right st.conjTranspose_mul_V st.V_mul_conjTranspose e.symm
  refine ⟨st, e, ⟨st.V.submatrix id e.symm, Matrix.mem_unitaryGroup_iff.mpr hUUt⟩, rfl, ?_, ?_, ?_⟩
  · change (st.V.submatrix id e.symm)ᴴ * sys.E * st.V.submatrix id e.symm = _
    rw [submatrix_conjTranspose_mul_mul, st.conj_E, ← st.flowMatrix_def]
  · change (st.V.submatrix id e.symm)ᴴ * sys.J * st.V.submatrix id e.symm = _
    rw [submatrix_conjTranspose_mul_mul, st.conj_J, ← st.skewMatrix_def]
  · change (st.V.submatrix id e.symm)ᴴ * sys.R * st.V.submatrix id e.symm = _
    rw [submatrix_conjTranspose_mul_mul, st.conj_R, ← st.dissipMatrix_def]

end StaircaseForm

end DHDAESystem

end Papers.arxiv_2111_05616
