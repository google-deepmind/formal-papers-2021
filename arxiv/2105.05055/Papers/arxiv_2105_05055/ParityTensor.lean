module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Parity-Projected Tensor Products and Multiplicative Structure

This module formalizes the parity-graded mode operator algebra, the positive and negative
parity-projected tensor products $\mathcal{P}$ and $\mathcal{N}$, their recursive site-splitting
identities, and their multiplicative product laws from Section 3 (``) of
Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity Susceptibility for Integrable
Spin Chains at Finite Temperature: Exact Results*, New J. Phys. 23, 093033 (2021)
(`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.parityModeMatrix`, `Papers.arxiv_2105_05055.parityPosPart`,
  `Papers.arxiv_2105_05055.parityNegPart`, `Papers.arxiv_2105_05055.modeParitySign`: single-mode
  block-diagonal parity-preserving operators $O_k = O_k^{(p)} \oplus O_k^{(n)}$, their positive and
  negative parity parts, and the single-mode $\mathbb{Z}_2$ grading matrix $I \oplus (-I)$.
* `Papers.arxiv_2105_05055.ParityTensorIdx`, `Papers.arxiv_2105_05055.configParitySign`,
  `Papers.arxiv_2105_05055.totalParityGrading`, `Papers.arxiv_2105_05055.posParityProj`,
  `Papers.arxiv_2105_05055.negParityProj`: multi-mode parity configuration sign, total parity
  grading operator, and positive/negative parity orthogonal projections.
* `Papers.arxiv_2105_05055.posParityTensor`, `Papers.arxiv_2105_05055.negParityTensor`: positive
  and negative parity-projected tensor products $\mathcal{P}(\bigotimes_i O_i)$ and
  $\mathcal{N}(\bigotimes_i O_i)$, sum and difference identities, single-mode base cases
  (`posParityTensor_unique`, `negParityTensor_unique`), and recursive site-splitting decompositions
  (`sitePerm_posParityTensor`, `sitePerm_negParityTensor`).
* `Papers.arxiv_2105_05055.posParityTensor_mul_posParityTensor`,
  `Papers.arxiv_2105_05055.negParityTensor_mul_negParityTensor`,
  `Papers.arxiv_2105_05055.posParityTensor_mul_negParityTensor`,
  `Papers.arxiv_2105_05055.negParityTensor_mul_posParityTensor`: multiplicative and orthogonality
  identities for parity-projected tensor products.

## Source correspondence

* Section 3 (``), ``: `parityModeMatrix`,
  `parityPosPart`, `parityNegPart`, `posParityTensor`, `negParityTensor`,
  `posParityTensor_unique`, `negParityTensor_unique`, `sitePerm_posParityTensor`,
  `sitePerm_negParityTensor`.
* Section 3 (``), Proposition 1 (``):
  `posParityTensor_mul_posParityTensor`, `negParityTensor_mul_negParityTensor`,
  `posParityTensor_mul_negParityTensor`, `negParityTensor_mul_posParityTensor`.

## Formalization Notes

None in this module (see `ParityTensorCalculus` for Proposition 2 ``).
-/

public section
noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2105_05055

/-! ### 1. Single-Mode Parity-Graded Operators -/

section SingleMode
variable {dp dn : Type*}

/-- A single-mode operator $O_k = O_k^{(p)} \oplus O_k^{(n)}$ on the parity-graded mode space
$\mathcal{H}_k = \mathcal{H}_k^{(p)} \oplus \mathcal{H}_k^{(n)}$ indexed by `dp ⊕ dn`, having zero
matrix elements between vectors of different parity. -/
def parityModeMatrix (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    Matrix (dp ⊕ dn) (dp ⊕ dn) ℂ :=
  Matrix.fromBlocks Op 0 0 On

/-- Definitional expansion of `parityModeMatrix`. -/
theorem parityModeMatrix_def (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    parityModeMatrix Op On = Matrix.fromBlocks Op 0 0 On := by rfl

@[simp, grind =]
theorem parityModeMatrix_apply_inl_inl (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) (i j : dp) :
    parityModeMatrix Op On (Sum.inl i) (Sum.inl j) = Op i j := by rfl

@[simp, grind =]
theorem parityModeMatrix_apply_inl_inr (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ)
    (i : dp) (j : dn) :
    parityModeMatrix Op On (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =]
theorem parityModeMatrix_apply_inr_inl (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ)
    (i : dn) (j : dp) :
    parityModeMatrix Op On (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem parityModeMatrix_apply_inr_inr (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) (i j : dn) :
    parityModeMatrix Op On (Sum.inr i) (Sum.inr j) = On i j := by rfl

/-- The positive-parity part $O_k^{(p)}$ of a single-mode operator on $\mathcal{H}_k^{(p)} \oplus
\mathcal{H}_k^{(n)}$, agreeing with $O_k$ on $\mathcal{H}_k^{(p)}$ and vanishing on
$\mathcal{H}_k^{(n)}$. -/
def parityPosPart (Op : Matrix dp dp ℂ) (_On : Matrix dn dn ℂ) :
    Matrix (dp ⊕ dn) (dp ⊕ dn) ℂ :=
  Matrix.fromBlocks Op 0 0 0

/-- Definitional expansion of `parityPosPart`. -/
theorem parityPosPart_def (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    parityPosPart Op On = Matrix.fromBlocks Op 0 0 0 := by rfl

/-- Expresses `parityPosPart Op On` as `parityModeMatrix Op 0`. -/
theorem parityPosPart_eq_parityModeMatrix (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    parityPosPart Op On = parityModeMatrix Op 0 := by rfl

@[simp, grind =]
theorem parityPosPart_apply_inl_inl (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) (i j : dp) :
    parityPosPart Op On (Sum.inl i) (Sum.inl j) = Op i j := by rfl

@[simp, grind =]
theorem parityPosPart_apply_inl_inr (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ)
    (i : dp) (j : dn) :
    parityPosPart Op On (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =]
theorem parityPosPart_apply_inr_inl (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ)
    (i : dn) (j : dp) :
    parityPosPart Op On (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem parityPosPart_apply_inr_inr (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) (i j : dn) :
    parityPosPart Op On (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- The negative-parity part $O_k^{(n)}$ of a single-mode operator on $\mathcal{H}_k^{(p)} \oplus
\mathcal{H}_k^{(n)}$, agreeing with $O_k$ on $\mathcal{H}_k^{(n)}$ and vanishing on
$\mathcal{H}_k^{(p)}$. -/
def parityNegPart (_Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    Matrix (dp ⊕ dn) (dp ⊕ dn) ℂ :=
  Matrix.fromBlocks 0 0 0 On

/-- Definitional expansion of `parityNegPart`. -/
theorem parityNegPart_def (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    parityNegPart Op On = Matrix.fromBlocks 0 0 0 On := by rfl

/-- Expresses `parityNegPart Op On` as `parityModeMatrix 0 On`. -/
theorem parityNegPart_eq_parityModeMatrix (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    parityNegPart Op On = parityModeMatrix 0 On := by rfl

@[simp, grind =]
theorem parityNegPart_apply_inl_inl (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) (i j : dp) :
    parityNegPart Op On (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem parityNegPart_apply_inl_inr (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ)
    (i : dp) (j : dn) :
    parityNegPart Op On (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =]
theorem parityNegPart_apply_inr_inl (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ)
    (i : dn) (j : dp) :
    parityNegPart Op On (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem parityNegPart_apply_inr_inr (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) (i j : dn) :
    parityNegPart Op On (Sum.inr i) (Sum.inr j) = On i j := by rfl

/-- The positive and negative parity parts of a mode operator sum to the full mode operator. -/
@[simp]
theorem parityPosPart_add_parityNegPart (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    parityPosPart Op On + parityNegPart Op On = parityModeMatrix Op On := by
  rw [parityPosPart_def, parityNegPart_def, parityModeMatrix_def, Matrix.fromBlocks_add]
  simp

@[simp]
theorem trace_parityModeMatrix [Fintype dp] [Fintype dn]
    (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    (parityModeMatrix Op On).trace = Op.trace + On.trace := by
  simp [parityModeMatrix_def, Matrix.trace]

@[simp]
theorem trace_parityPosPart [Fintype dp] [Fintype dn]
    (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    (parityPosPart Op On).trace = Op.trace := by
  simp [parityPosPart_def, Matrix.trace]

@[simp]
theorem trace_parityNegPart [Fintype dp] [Fintype dn]
    (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    (parityNegPart Op On).trace = On.trace := by
  simp [parityNegPart_def, Matrix.trace]

/-- The single-mode $\mathbb{Z}_2$ parity grading operator $I \oplus (-I)$ on `dp ⊕ dn`, with
eigenvalue $+1$ on the positive-parity sector `dp` and $-1$ on the negative-parity sector `dn`. -/
def modeParitySign [DecidableEq dp] [DecidableEq dn] : Matrix (dp ⊕ dn) (dp ⊕ dn) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Definitional expansion of `modeParitySign`. -/
theorem modeParitySign_def [DecidableEq dp] [DecidableEq dn] :
    modeParitySign (dp := dp) (dn := dn) = Matrix.fromBlocks 1 0 0 (-1) := by rfl

/-- `modeParitySign` is the diagonal matrix with entry `-1` on `Sum.inr` and `1` on `Sum.inl`. -/
theorem modeParitySign_eq_diagonal [DecidableEq dp] [DecidableEq dn] :
    modeParitySign (dp := dp) (dn := dn) =
      Matrix.diagonal (fun x : dp ⊕ dn ↦ if x.isRight then (-1 : ℂ) else 1) := by
  ext (i | i) (j | j)
  · by_cases h : i = j <;> simp [modeParitySign_def, Matrix.diagonal, h]
  · simp [modeParitySign_def, Matrix.diagonal]
  · simp [modeParitySign_def, Matrix.diagonal]
  · by_cases h : i = j <;> simp [modeParitySign_def, Matrix.diagonal, h]

@[simp, grind =]
theorem modeParitySign_apply [DecidableEq dp] [DecidableEq dn] (x y : dp ⊕ dn) :
    modeParitySign x y = if x = y then (if x.isRight then (-1 : ℂ) else 1) else 0 := by
  rw [modeParitySign_eq_diagonal]
  by_cases h : x = y <;> simp [Matrix.diagonal, h]

@[simp]
theorem modeParitySign_mul_fromBlocks [Fintype dp] [DecidableEq dp] [Fintype dn] [DecidableEq dn]
    (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    modeParitySign * Matrix.fromBlocks Op 0 0 On = Matrix.fromBlocks Op 0 0 (-On) := by
  simp [modeParitySign_def, Matrix.fromBlocks_multiply]

@[simp]
theorem fromBlocks_mul_modeParitySign [Fintype dp] [DecidableEq dp] [Fintype dn] [DecidableEq dn]
    (Op : Matrix dp dp ℂ) (On : Matrix dn dn ℂ) :
    Matrix.fromBlocks Op 0 0 On * modeParitySign = Matrix.fromBlocks Op 0 0 (-On) := by
  simp [modeParitySign_def, Matrix.fromBlocks_multiply]

/-- A block-diagonal mode matrix `Matrix.fromBlocks Op 0 0 On` with positive semidefinite blocks
is positive semidefinite. -/
theorem posSemidef_fromBlocks_zero [Finite dp] [Finite dn]
    {Op : Matrix dp dp ℂ} {On : Matrix dn dn ℂ}
    (hOp : Op.PosSemidef) (hOn : On.PosSemidef) :
    (Matrix.fromBlocks Op 0 0 On).PosSemidef := by
  cases nonempty_fintype dp
  cases nonempty_fintype dn
  classical
  have h1 : (CFC.sqrt Op)ᴴ * CFC.sqrt Op = Op := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Op)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self Op hOp.nonneg]
  have h2 : (CFC.sqrt On)ᴴ * CFC.sqrt On = On := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg On)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self On hOn.nonneg]
  have hfac : (Matrix.fromBlocks (CFC.sqrt Op) 0 0 (CFC.sqrt On))ᴴ *
      Matrix.fromBlocks (CFC.sqrt Op) 0 0 (CFC.sqrt On) = Matrix.fromBlocks Op 0 0 On := by
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h1, h2]
  rw [← hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end SingleMode

/-! ### 2. Multi-Mode Parity Grading, Projectors, and Parity-Projected Tensor Products -/

section ParityTensorIdxDef
variable {ι : Type*} {dp dn : ι → Type*}

/-- The multipartite basis index type $\prod_{i \in \iota} (\mathrm{dp}_i \oplus \mathrm{dn}_i)$
for a family of parity-graded mode spaces $\mathcal{H}_i = \mathcal{H}_i^{(p)} \oplus
\mathcal{H}_i^{(n)}$. -/
abbrev ParityTensorIdx (dp dn : ι → Type*) : Type _ :=
  ∀ i : ι, dp i ⊕ dn i

/-- Canonical index equivalence identifying `ParityTensorIdx dp dn` over a `Unique` mode index type
`ι` with the single mode space `dp default ⊕ dn default`. -/
def parityUniqueEquiv [Unique ι] (dp dn : ι → Type*) :
    ParityTensorIdx dp dn ≃ dp default ⊕ dn default :=
  Equiv.piUnique (fun i ↦ dp i ⊕ dn i)

/-- Definitional expansion of `parityUniqueEquiv`. -/
theorem parityUniqueEquiv_def [Unique ι] (dp dn : ι → Type*) :
    parityUniqueEquiv dp dn = Equiv.piUnique (fun i ↦ dp i ⊕ dn i) := by rfl

@[simp, grind =]
theorem parityUniqueEquiv_apply [Unique ι] (x : ParityTensorIdx dp dn) :
    parityUniqueEquiv dp dn x = x default := by rfl

@[simp, grind =]
theorem parityUniqueEquiv_symm_apply_default [Unique ι] (a : dp default ⊕ dn default) :
    (parityUniqueEquiv dp dn).symm a default = a := by
  simp [parityUniqueEquiv_def]

end ParityTensorIdxDef

section MultiMode
variable {ι : Type*} [Fintype ι] {dp dn : ι → Type*}

/-- The total parity sign $\prod_{i \in \iota} (-1)^{\mathbf{1}_{x_i \in \mathrm{dn}_i}} \in
\{\pm 1\}$ of a multi-mode basis configuration `x : ParityTensorIdx dp dn`, equal to `+1` when an
even number of modes lie in the negative-parity sector `dn i` and `-1` when an odd number of modes
lie in `dn i`. -/
def configParitySign (x : ParityTensorIdx dp dn) : ℂ :=
  ∏ i : ι, (if (x i).isRight then (-1 : ℂ) else 1)

/-- Definitional expansion of `configParitySign`. -/
theorem configParitySign_def (x : ParityTensorIdx dp dn) :
    configParitySign x = ∏ i : ι, (if (x i).isRight then (-1 : ℂ) else 1) := by rfl

@[simp, grind =]
theorem configParitySign_mul_self (x : ParityTensorIdx dp dn) :
    configParitySign x * configParitySign x = 1 := by
  rw [configParitySign_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  by_cases h : (x i).isRight <;> simp [h]

@[simp, grind =]
theorem star_configParitySign (x : ParityTensorIdx dp dn) :
    star (configParitySign x) = configParitySign x := by
  rw [configParitySign_def, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : (x i).isRight <;> simp [h]

section Projectors
variable [∀ i, DecidableEq (dp i)] [∀ i, DecidableEq (dn i)]

/-- The total parity grading operator $\Gamma = \bigotimes_{i \in \iota} (I_i^{(p)} \oplus
(-I_i^{(n)}))$ on the multi-mode tensor space, represented as the diagonal matrix of
`configParitySign`. -/
def totalParityGrading : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ :=
  Matrix.diagonal configParitySign

/-- Definitional expansion of `totalParityGrading`. -/
theorem totalParityGrading_def :
    totalParityGrading (dp := dp) (dn := dn) = Matrix.diagonal configParitySign := by rfl

@[simp, grind =]
theorem totalParityGrading_apply (x y : ParityTensorIdx dp dn) :
    totalParityGrading x y = if x = y then configParitySign x else 0 := by
  by_cases h : x = y <;> simp [totalParityGrading_def, Matrix.diagonal, h]

/-- `totalParityGrading` coincides with the multi-factor Kronecker product of the single-mode
parity grading operators `modeParitySign`. -/
theorem totalParityGrading_eq_piKronecker :
    totalParityGrading (dp := dp) (dn := dn) =
      Matrix.piKronecker (fun i ↦ modeParitySign (dp := dp i) (dn := dn i)) := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [configParitySign_def]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [totalParityGrading_apply, h, ↓reduceIte, Matrix.piKronecker_apply]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- The orthogonal projection matrix $P_+ = \frac{1}{2}(I + \Gamma)$ onto the positive-parity
subspace $\mathcal{P}(\bigotimes_i \mathcal{H}_i)$. -/
def posParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ :=
  Matrix.diagonal (fun x ↦ (1 + configParitySign x) / 2)

/-- Definitional expansion of `posParityProj`. -/
theorem posParityProj_def :
    posParityProj (dp := dp) (dn := dn) =
      Matrix.diagonal (fun x ↦ (1 + configParitySign x) / 2) := by rfl

@[simp, grind =]
theorem posParityProj_apply (x y : ParityTensorIdx dp dn) :
    posParityProj x y = if x = y then (1 + configParitySign x) / 2 else 0 := by
  by_cases h : x = y <;> simp [posParityProj_def, Matrix.diagonal, h]

/-- The orthogonal projection matrix $P_- = \frac{1}{2}(I - \Gamma)$ onto the negative-parity
subspace $\mathcal{N}(\bigotimes_i \mathcal{H}_i)$. -/
def negParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ :=
  Matrix.diagonal (fun x ↦ (1 - configParitySign x) / 2)

/-- Definitional expansion of `negParityProj`. -/
theorem negParityProj_def :
    negParityProj (dp := dp) (dn := dn) =
      Matrix.diagonal (fun x ↦ (1 - configParitySign x) / 2) := by rfl

@[simp, grind =]
theorem negParityProj_apply (x y : ParityTensorIdx dp dn) :
    negParityProj x y = if x = y then (1 - configParitySign x) / 2 else 0 := by
  by_cases h : x = y <;> simp [negParityProj_def, Matrix.diagonal, h]

@[simp]
theorem posParityProj_add_negParityProj :
    (posParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) +
      negParityProj = 1 := by
  ext x y
  by_cases h : x = y <;> simp [posParityProj_apply, negParityProj_apply, Matrix.one_apply, h]
  ring

@[simp]
theorem posParityProj_sub_negParityProj :
    (posParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) -
      negParityProj = totalParityGrading := by
  ext x y
  by_cases h : x = y <;> simp [posParityProj_apply, negParityProj_apply, h]
  ring

/-- Expresses `posParityProj` as `(1 / 2 : ℂ) • (1 + totalParityGrading)`. -/
theorem posParityProj_eq_half_smul :
    (posParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) =
      (1 / 2 : ℂ) • (1 + totalParityGrading) := by
  ext x y
  by_cases h : x = y <;> simp [posParityProj_apply, h]
  ring

/-- Expresses `negParityProj` as `(1 / 2 : ℂ) • (1 - totalParityGrading)`. -/
theorem negParityProj_eq_half_smul :
    (negParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) =
      (1 / 2 : ℂ) • (1 - totalParityGrading) := by
  ext x y
  by_cases h : x = y <;> simp [negParityProj_apply, h]
  ring

@[simp]
theorem posParityProj_conjTranspose :
    (posParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ)ᴴ =
      posParityProj := by
  ext x y
  by_cases h : x = y <;> simp [posParityProj_apply, h, eq_comm]

@[simp]
theorem negParityProj_conjTranspose :
    (negParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ)ᴴ =
      negParityProj := by
  ext x y
  by_cases h : x = y <;> simp [negParityProj_apply, h, eq_comm]

/-- `posParityProj` is Hermitian. -/
theorem isHermitian_posParityProj :
    (posParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ).IsHermitian :=
  posParityProj_conjTranspose

/-- `negParityProj` is Hermitian. -/
theorem isHermitian_negParityProj :
    (negParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ).IsHermitian :=
  negParityProj_conjTranspose

section FintypeModes
variable [DecidableEq ι] [∀ i, Fintype (dp i)] [∀ i, Fintype (dn i)]

@[simp]
theorem totalParityGrading_mul_self :
    (totalParityGrading : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) *
      totalParityGrading = 1 := by
  rw [totalParityGrading_def, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y <;> simp [Matrix.diagonal, Matrix.one_apply, h]

@[simp]
theorem posParityProj_mul_self :
    (posParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) *
      posParityProj = posParityProj := by
  rw [posParityProj_def, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun x ↦ ?_)
  calc
    (1 + configParitySign x) / 2 * ((1 + configParitySign x) / 2) =
        (1 + 2 * configParitySign x + configParitySign x * configParitySign x) / 4 := by ring
    _ = (1 + configParitySign x) / 2 := by rw [configParitySign_mul_self]; ring

@[simp]
theorem negParityProj_mul_self :
    (negParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) *
      negParityProj = negParityProj := by
  rw [negParityProj_def, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun x ↦ ?_)
  calc
    (1 - configParitySign x) / 2 * ((1 - configParitySign x) / 2) =
        (1 - 2 * configParitySign x + configParitySign x * configParitySign x) / 4 := by ring
    _ = (1 - configParitySign x) / 2 := by rw [configParitySign_mul_self]; ring

@[simp]
theorem posParityProj_mul_negParityProj :
    (posParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) *
      negParityProj = 0 := by
  rw [posParityProj_def, negParityProj_def, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
    calc
      (1 + configParitySign x) / 2 * ((1 - configParitySign x) / 2) =
          (1 - configParitySign x * configParitySign x) / 4 := by ring
      _ = 0 := by rw [configParitySign_mul_self]; ring
  · simp [Matrix.diagonal, h]

@[simp]
theorem negParityProj_mul_posParityProj :
    (negParityProj : Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ) *
      posParityProj = 0 := by
  rw [posParityProj_def, negParityProj_def, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
    calc
      (1 - configParitySign x) / 2 * ((1 + configParitySign x) / 2) =
          (1 - configParitySign x * configParitySign x) / 4 := by ring
      _ = 0 := by rw [configParitySign_mul_self]; ring
  · simp [Matrix.diagonal, h]

end FintypeModes
end Projectors

/-! ### 3. Parity-Projected Tensor Products $\mathcal{P}$ and $\mathcal{N}$ -/

section ParityTensor
variable [DecidableEq ι] [∀ i, Fintype (dp i)] [∀ i, Fintype (dn i)]
  [∀ i, DecidableEq (dp i)] [∀ i, DecidableEq (dn i)]

/-- The positive parity-projected tensor product $\mathcal{P}\!\left(\bigotimes_{i \in \iota}
O_i\right)$ of parity-preserving mode operators $O_i = O_i^{(p)} \oplus O_i^{(n)}$. -/
def posParityTensor (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ :=
  posParityProj * Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))

/-- Definitional expansion of `posParityTensor`. -/
theorem posParityTensor_def (Op : ∀ i, Matrix (dp i) (dp i) ℂ)
    (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityTensor Op On =
      posParityProj * Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) := by rfl

@[simp, grind =]
theorem posParityTensor_apply (Op : ∀ i, Matrix (dp i) (dp i) ℂ)
    (On : ∀ i, Matrix (dn i) (dn i) ℂ) (x y : ParityTensorIdx dp dn) :
    posParityTensor Op On x y =
      ((1 + configParitySign x) / 2) *
        ∏ i : ι, Matrix.fromBlocks (Op i) 0 0 (On i) (x i) (y i) := by
  simp [posParityTensor_def, posParityProj_def]

/-- The negative parity-projected tensor product $\mathcal{N}\!\left(\bigotimes_{i \in \iota}
O_i\right)$ of parity-preserving mode operators $O_i = O_i^{(p)} \oplus O_i^{(n)}$. -/
def negParityTensor (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    Matrix (ParityTensorIdx dp dn) (ParityTensorIdx dp dn) ℂ :=
  negParityProj * Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))

/-- Definitional expansion of `negParityTensor`. -/
theorem negParityTensor_def (Op : ∀ i, Matrix (dp i) (dp i) ℂ)
    (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    negParityTensor Op On =
      negParityProj * Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) := by rfl

@[simp, grind =]
theorem negParityTensor_apply (Op : ∀ i, Matrix (dp i) (dp i) ℂ)
    (On : ∀ i, Matrix (dn i) (dn i) ℂ) (x y : ParityTensorIdx dp dn) :
    negParityTensor Op On x y =
      ((1 - configParitySign x) / 2) *
        ∏ i : ι, Matrix.fromBlocks (Op i) 0 0 (On i) (x i) (y i) := by
  simp [negParityTensor_def, negParityProj_def]

/-- Multiplying `Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))` on the left by
`totalParityGrading` negates the negative-parity block of every mode factor. -/
theorem totalParityGrading_mul_piKronecker_fromBlocks
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    totalParityGrading * Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) =
      Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (-On i)) := by
  rw [totalParityGrading_eq_piKronecker, Matrix.piKronecker_mul]
  congr 1; funext i
  exact modeParitySign_mul_fromBlocks (Op i) (On i)

/-- Multiplying `Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))` on the right by
`totalParityGrading` negates the negative-parity block of every mode factor. -/
theorem piKronecker_fromBlocks_mul_totalParityGrading
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) * totalParityGrading =
      Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (-On i)) := by
  rw [totalParityGrading_eq_piKronecker, Matrix.piKronecker_mul]
  congr 1; funext i
  exact fromBlocks_mul_modeParitySign (Op i) (On i)

/-- Every multi-factor Kronecker product of parity-preserving mode operators commutes with the
total parity grading operator `totalParityGrading`. -/
theorem commute_totalParityGrading_piKronecker_fromBlocks
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    Commute totalParityGrading
      (Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))) := by
  rw [Commute, SemiconjBy, totalParityGrading_mul_piKronecker_fromBlocks,
    piKronecker_fromBlocks_mul_totalParityGrading]

/-- Every multi-factor Kronecker product of parity-preserving mode operators commutes with the
positive-parity projector `posParityProj`. -/
theorem commute_posParityProj_piKronecker_fromBlocks
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    Commute posParityProj
      (Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))) := by
  rw [posParityProj_eq_half_smul]
  exact ((Commute.one_left _).add_left
    (commute_totalParityGrading_piKronecker_fromBlocks Op On)).smul_left _

/-- Every multi-factor Kronecker product of parity-preserving mode operators commutes with the
negative-parity projector `negParityProj`. -/
theorem commute_negParityProj_piKronecker_fromBlocks
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    Commute negParityProj
      (Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))) := by
  rw [negParityProj_eq_half_smul]
  exact ((Commute.one_left _).sub_left
    (commute_totalParityGrading_piKronecker_fromBlocks Op On)).smul_left _

/-- The sum of the positive and negative parity-projected tensor products recovers the full
multi-factor Kronecker product $\bigotimes_i (O_i^{(p)} \oplus O_i^{(n)})$. -/
@[simp]
theorem posParityTensor_add_negParityTensor
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityTensor Op On + negParityTensor Op On =
      Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) := by
  rw [posParityTensor_def, negParityTensor_def, ← Matrix.add_mul,
    posParityProj_add_negParityProj, Matrix.one_mul]

/-- The difference of the positive and negative parity-projected tensor products equals the
parity-twisted multi-factor Kronecker product $\bigotimes_i (O_i^{(p)} \oplus (-O_i^{(n)}))$. -/
@[simp]
theorem posParityTensor_sub_negParityTensor
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityTensor Op On - negParityTensor Op On =
      Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (-On i)) := by
  rw [posParityTensor_def, negParityTensor_def, ← Matrix.sub_mul,
    posParityProj_sub_negParityProj, totalParityGrading_mul_piKronecker_fromBlocks]

/-- Decomposition of `posParityTensor` as the half-sum of the untwisted and parity-twisted
multi-factor Kronecker products. -/
theorem posParityTensor_eq_half_smul_add
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityTensor Op On =
      (1 / 2 : ℂ) •
        (Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) +
          Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (-On i))) := by
  rw [posParityTensor_def, posParityProj_eq_half_smul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.one_mul, totalParityGrading_mul_piKronecker_fromBlocks]

/-- Decomposition of `negParityTensor` as the half-difference of the untwisted and parity-twisted
multi-factor Kronecker products. -/
theorem negParityTensor_eq_half_smul_sub
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    negParityTensor Op On =
      (1 / 2 : ℂ) •
        (Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) -
          Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (-On i))) := by
  rw [negParityTensor_def, negParityProj_eq_half_smul, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.one_mul, totalParityGrading_mul_piKronecker_fromBlocks]

@[simp]
theorem posParityProj_mul_posParityTensor
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityProj * posParityTensor Op On = posParityTensor Op On := by
  rw [posParityTensor_def, ← Matrix.mul_assoc, posParityProj_mul_self]

@[simp]
theorem negParityProj_mul_negParityTensor
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    negParityProj * negParityTensor Op On = negParityTensor Op On := by
  rw [negParityTensor_def, ← Matrix.mul_assoc, negParityProj_mul_self]

@[simp]
theorem posParityProj_mul_negParityTensor
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityProj * negParityTensor Op On = 0 := by
  rw [negParityTensor_def, ← Matrix.mul_assoc, posParityProj_mul_negParityProj, Matrix.zero_mul]

@[simp]
theorem negParityProj_mul_posParityTensor
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    negParityProj * posParityTensor Op On = 0 := by
  rw [posParityTensor_def, ← Matrix.mul_assoc, negParityProj_mul_posParityProj, Matrix.zero_mul]

/-! ### 4. Base Case and Recursive Site-Splitting Equations -/

/-- Base case of the positive parity-projected tensor product on a single mode (`[Unique ι]`):
$\mathcal{P}(O_{k_1}) = O_{k_1}^{(p)}$. -/
theorem posParityTensor_unique [Unique ι]
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    (posParityTensor Op On).submatrix
        (parityUniqueEquiv dp dn).symm (parityUniqueEquiv dp dn).symm =
      parityPosPart (Op default) (On default) := by
  ext (i | i) (j | j) <;>
    simp [posParityTensor_apply, configParitySign_def]

/-- Base case of the negative parity-projected tensor product on a single mode (`[Unique ι]`):
$\mathcal{N}(O_{k_1}) = O_{k_1}^{(n)}$. -/
theorem negParityTensor_unique [Unique ι]
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    (negParityTensor Op On).submatrix
        (parityUniqueEquiv dp dn).symm (parityUniqueEquiv dp dn).symm =
      parityNegPart (Op default) (On default) := by
  ext (i | i) (j | j) <;>
    simp [negParityTensor_apply, configParitySign_def]

/-- Recursive site-splitting equation for the positive parity-projected tensor product: isolating
mode `i` decomposes $\mathcal{P}(\bigotimes_j O_j)$ as
$\mathcal{P}(\bigotimes_{j \ne i} O_j) \otimes O_i^{(p)} +
\mathcal{N}(\bigotimes_{j \ne i} O_j) \otimes O_i^{(n)}$. -/
theorem sitePerm_posParityTensor (i : ι)
    (Op : ∀ j, Matrix (dp j) (dp j) ℂ) (On : ∀ j, Matrix (dn j) (dn j) ℂ) :
    Matrix.sitePerm i (posParityTensor Op On) =
      posParityTensor (fun j : {j : ι // j ≠ i} ↦ Op j.1)
          (fun j : {j : ι // j ≠ i} ↦ On j.1) ⊗ₖ parityPosPart (Op i) (On i) +
        negParityTensor (fun j : {j : ι // j ≠ i} ↦ Op j.1)
          (fun j : {j : ι // j ≠ i} ↦ On j.1) ⊗ₖ parityNegPart (Op i) (On i) := by
  rw [posParityTensor_eq_half_smul_add, Matrix.sitePerm_smul, Matrix.sitePerm_add,
    Matrix.sitePerm_piKronecker, Matrix.sitePerm_piKronecker,
    posParityTensor_eq_half_smul_add, negParityTensor_eq_half_smul_sub]
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  rcases a₁ with a₁ | a₁ <;> rcases a₂ with a₂ | a₂ <;>
    simp [parityPosPart_def, parityNegPart_def] <;> ring

/-- Recursive site-splitting equation for the negative parity-projected tensor product: isolating
mode `i` decomposes $\mathcal{N}(\bigotimes_j O_j)$ as
$\mathcal{N}(\bigotimes_{j \ne i} O_j) \otimes O_i^{(p)} +
\mathcal{P}(\bigotimes_{j \ne i} O_j) \otimes O_i^{(n)}$. -/
theorem sitePerm_negParityTensor (i : ι)
    (Op : ∀ j, Matrix (dp j) (dp j) ℂ) (On : ∀ j, Matrix (dn j) (dn j) ℂ) :
    Matrix.sitePerm i (negParityTensor Op On) =
      negParityTensor (fun j : {j : ι // j ≠ i} ↦ Op j.1)
          (fun j : {j : ι // j ≠ i} ↦ On j.1) ⊗ₖ parityPosPart (Op i) (On i) +
        posParityTensor (fun j : {j : ι // j ≠ i} ↦ Op j.1)
          (fun j : {j : ι // j ≠ i} ↦ On j.1) ⊗ₖ parityNegPart (Op i) (On i) := by
  rw [negParityTensor_eq_half_smul_sub, Matrix.sitePerm_smul, Matrix.sitePerm_sub,
    Matrix.sitePerm_piKronecker, Matrix.sitePerm_piKronecker,
    posParityTensor_eq_half_smul_add, negParityTensor_eq_half_smul_sub]
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  rcases a₁ with a₁ | a₁ <;> rcases a₂ with a₂ | a₂ <;>
    simp [parityPosPart_def, parityNegPart_def] <;> ring

/-! ### 5. Products and Adjoints of Parity-Projected Tensor Products -/

/-- Multiplicative identity for positive parity-projected tensor products:
$\mathcal{P}(\bigotimes_i O_i)\,\mathcal{P}(\bigotimes_i R_i) =
\mathcal{P}(\bigotimes_i O_i R_i)$. -/
@[simp]
theorem posParityTensor_mul_posParityTensor
    (Op Rp : ∀ i, Matrix (dp i) (dp i) ℂ) (On Rn : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityTensor Op On * posParityTensor Rp Rn =
      posParityTensor (fun i ↦ Op i * Rp i) (fun i ↦ On i * Rn i) := by
  rw [posParityTensor_def, posParityTensor_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ posParityProj,
    (commute_posParityProj_piKronecker_fromBlocks Op On).symm.eq,
    Matrix.mul_assoc posParityProj, ← Matrix.mul_assoc posParityProj posParityProj,
    posParityProj_mul_self, Matrix.piKronecker_mul]
  congr 1
  refine congrArg Matrix.piKronecker (funext fun i ↦ ?_)
  simp [Matrix.fromBlocks_multiply]

/-- Multiplicative identity for negative parity-projected tensor products:
$\mathcal{N}(\bigotimes_i O_i)\,\mathcal{N}(\bigotimes_i R_i) =
\mathcal{N}(\bigotimes_i O_i R_i)$. -/
@[simp]
theorem negParityTensor_mul_negParityTensor
    (Op Rp : ∀ i, Matrix (dp i) (dp i) ℂ) (On Rn : ∀ i, Matrix (dn i) (dn i) ℂ) :
    negParityTensor Op On * negParityTensor Rp Rn =
      negParityTensor (fun i ↦ Op i * Rp i) (fun i ↦ On i * Rn i) := by
  rw [negParityTensor_def, negParityTensor_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ negParityProj,
    (commute_negParityProj_piKronecker_fromBlocks Op On).symm.eq,
    Matrix.mul_assoc negParityProj, ← Matrix.mul_assoc negParityProj negParityProj,
    negParityProj_mul_self, Matrix.piKronecker_mul]
  congr 1
  refine congrArg Matrix.piKronecker (funext fun i ↦ ?_)
  simp [Matrix.fromBlocks_multiply]

/-- Orthogonality of positive and negative parity-projected tensor products:
$\mathcal{P}(\bigotimes_i O_i)\,\mathcal{N}(\bigotimes_i R_i) = 0$. -/
@[simp]
theorem posParityTensor_mul_negParityTensor
    (Op Rp : ∀ i, Matrix (dp i) (dp i) ℂ) (On Rn : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityTensor Op On * negParityTensor Rp Rn = 0 := by
  rw [posParityTensor_def, negParityTensor_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ negParityProj,
    (commute_negParityProj_piKronecker_fromBlocks Op On).symm.eq,
    Matrix.mul_assoc negParityProj, ← Matrix.mul_assoc posParityProj negParityProj,
    posParityProj_mul_negParityProj, Matrix.zero_mul]

/-- Orthogonality of negative and positive parity-projected tensor products:
$\mathcal{N}(\bigotimes_i O_i)\,\mathcal{P}(\bigotimes_i R_i) = 0$. -/
@[simp]
theorem negParityTensor_mul_posParityTensor
    (Op Rp : ∀ i, Matrix (dp i) (dp i) ℂ) (On Rn : ∀ i, Matrix (dn i) (dn i) ℂ) :
    negParityTensor Op On * posParityTensor Rp Rn = 0 := by
  rw [negParityTensor_def, posParityTensor_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ posParityProj,
    (commute_posParityProj_piKronecker_fromBlocks Op On).symm.eq,
    Matrix.mul_assoc posParityProj, ← Matrix.mul_assoc negParityProj posParityProj,
    negParityProj_mul_posParityProj, Matrix.zero_mul]

@[simp]
theorem posParityTensor_conjTranspose
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    (posParityTensor Op On)ᴴ =
      posParityTensor (fun i ↦ (Op i)ᴴ) (fun i ↦ (On i)ᴴ) := by
  have hblocks :
      (fun i ↦ (Matrix.fromBlocks (Op i) 0 0 (On i))ᴴ) =
        fun i ↦ Matrix.fromBlocks (Op i)ᴴ 0 0 (On i)ᴴ := by
    funext i; simp [Matrix.fromBlocks_conjTranspose]
  rw [posParityTensor_def, Matrix.conjTranspose_mul, posParityProj_conjTranspose,
    Matrix.piKronecker_conjTranspose, hblocks,
    (commute_posParityProj_piKronecker_fromBlocks _ _).symm.eq, posParityTensor_def]

@[simp]
theorem negParityTensor_conjTranspose
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    (negParityTensor Op On)ᴴ =
      negParityTensor (fun i ↦ (Op i)ᴴ) (fun i ↦ (On i)ᴴ) := by
  have hblocks :
      (fun i ↦ (Matrix.fromBlocks (Op i) 0 0 (On i))ᴴ) =
        fun i ↦ Matrix.fromBlocks (Op i)ᴴ 0 0 (On i)ᴴ := by
    funext i; simp [Matrix.fromBlocks_conjTranspose]
  rw [negParityTensor_def, Matrix.conjTranspose_mul, negParityProj_conjTranspose,
    Matrix.piKronecker_conjTranspose, hblocks,
    (commute_negParityProj_piKronecker_fromBlocks _ _).symm.eq, negParityTensor_def]

end ParityTensor
end MultiMode
end Papers.arxiv_2105_05055
