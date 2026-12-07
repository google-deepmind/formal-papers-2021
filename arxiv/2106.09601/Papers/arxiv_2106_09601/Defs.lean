module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Boffo, P. Schupp, "A gravitational
   action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras",
   arXiv:2106.09601 (v1), https://arxiv.org/abs/2106.09601, DOI:
   https://doi.org/10.1007/JHEP12(2021)143. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Geometry.Manifold.LieAlgebroid.Basic

/-!
# Core Carriers, Seiberg–Witten Algebra, and Global Courant Structures

This module establishes the shared linear-algebraic Seiberg–Witten relations and global
section-module Courant and generalized differential-geometric structures for the formalization of
`arXiv:2106.09601v1` (E. Boffo and P. Schupp):

1. **Block-matrix generalized metric and Seiberg–Witten open–closed string relations**:
   the canonical split `O(d, d)` pairing `splitPairingMatrix`, the involutive generalized metric
   `generalizedMetricMatrix`, the open-string inverse metric `openMetricInv`, metric `openMetric`,
   and bivector `openBivector`, the deformation frame `deformationFrame` and its inverse
   `deformationFrameInv`, and the block-diagonal deformed metric `deformedPairingMatrix`, together
   with positivity and invertibility of `g ± B` and `G` for any positive-definite symmetric `g` and
   skew-symmetric `B`.
2. **Global Courant algebroid and generalized differential-geometric structures**:
   directional derivatives along anchored sections `anchorDeriv`, pre-Courant and Courant algebroid
   structures `PreCourantAlgebroid` and `CourantAlgebroid` over `C^∞(M)`-modules of sections
   (instantiating directly on `TauCeti.GeneralizedTangentSection I M`, tangent vector fields,
   differential 1-forms, and arbitrary smooth vector bundles via `bundleAnchorField`),
   skew-symmetric generalized Lie brackets `GeneralizedLieBracket`, anchored affine connections
   `AnchoredConnection`, generalized torsion `generalizedTorsion`, and the generalized Riemann
   operator `generalizedRiemann`.

## Main declarations

- `Papers.arxiv_2106_09601.splitPairingMatrix`,
  `Papers.arxiv_2106_09601.generalizedMetricMatrix`,
  `Papers.arxiv_2106_09601.openMetricInv`, `Papers.arxiv_2106_09601.openMetric`,
  `Papers.arxiv_2106_09601.openBivector`, `Papers.arxiv_2106_09601.deformationFrame`,
  `Papers.arxiv_2106_09601.deformationFrameInv`,
  `Papers.arxiv_2106_09601.deformedPairingMatrix`.
- `Papers.arxiv_2106_09601.PreCourantAlgebroid`,
  `Papers.arxiv_2106_09601.CourantAlgebroid`,
  `Papers.arxiv_2106_09601.GeneralizedLieBracket`,
  `Papers.arxiv_2106_09601.AnchoredConnection`,
  `Papers.arxiv_2106_09601.generalizedTorsion`,
  `Papers.arxiv_2106_09601.generalizedRiemann`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 2.1 Remark (lines 94–106), Section 2.2 (Eq. (2.11)), Section 2.4 (Eqs. (2.22)–(2.26)),
  Section 3.1 (Definition 3.1), Section 4.1 (Definition 4.1), and Section 4.3 (lines 638–640).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Bundle Manifold Matrix TauCeti VectorField
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Split `O(d, d)` pairing, generalized metric, and Seiberg–Witten algebra -/

section SeibergWittenLinearAlgebra

/-- Canonical `2d × 2d` split `O(d, d)` pairing matrix `η = [[0, I], [I, 0]]` on
`(Fin d ⊕ Fin d)`. -/
def splitPairingMatrix (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 1 1 0

theorem splitPairingMatrix_def (d : ℕ) :
    splitPairingMatrix d = Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 1 1 0 := by rfl

@[simp]
theorem splitPairingMatrix_inl_inl (d : ℕ) (i j : Fin d) :
    splitPairingMatrix d (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp]
theorem splitPairingMatrix_inl_inr (d : ℕ) (i j : Fin d) :
    splitPairingMatrix d (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rfl

@[simp]
theorem splitPairingMatrix_inr_inl (d : ℕ) (i j : Fin d) :
    splitPairingMatrix d (Sum.inr i) (Sum.inl j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rfl

@[simp]
theorem splitPairingMatrix_inr_inr (d : ℕ) (i j : Fin d) :
    splitPairingMatrix d (Sum.inr i) (Sum.inr j) = 0 := by rfl

@[simp]
theorem splitPairingMatrix_transpose (d : ℕ) :
    (splitPairingMatrix d)ᵀ = splitPairingMatrix d := by
  simp [splitPairingMatrix, fromBlocks_transpose]

@[simp]
theorem splitPairingMatrix_mul_self (d : ℕ) :
    splitPairingMatrix d * splitPairingMatrix d = 1 := by
  simp [splitPairingMatrix, fromBlocks_multiply, fromBlocks_one]

/-- Involutive generalized metric endomorphism `ℋ = [[g⁻¹ B, g⁻¹], [g - B g⁻¹ B, -B g⁻¹]]`
induced on degree-1 coordinates by the antisymmetric generating function `F(θ̃, θ)`. -/
def generalizedMetricMatrix {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (g⁻¹ * B) g⁻¹ (g - B * g⁻¹ * B) (-B * g⁻¹)

theorem generalizedMetricMatrix_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    generalizedMetricMatrix g B =
      Matrix.fromBlocks (g⁻¹ * B) g⁻¹ (g - B * g⁻¹ * B) (-B * g⁻¹) := by rfl

/-- Involution identity `ℋ² = 1` for `generalizedMetricMatrix g B` whenever `g` is invertible. -/
theorem generalizedMetricMatrix_mul_self {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) : generalizedMetricMatrix g B * generalizedMetricMatrix g B = 1 := by
  rw [generalizedMetricMatrix_def, fromBlocks_multiply]
  have h11 : g⁻¹ * B * (g⁻¹ * B) + g⁻¹ * (g - B * g⁻¹ * B) = 1 := by
    calc
      g⁻¹ * B * (g⁻¹ * B) + g⁻¹ * (g - B * g⁻¹ * B)
          = g⁻¹ * B * g⁻¹ * B + g⁻¹ * g - g⁻¹ * B * g⁻¹ * B := by noncomm_ring
      _ = 1 := by rw [nonsing_inv_mul g hg]; abel
  have h12 : g⁻¹ * B * g⁻¹ + g⁻¹ * (-B * g⁻¹) = 0 := by noncomm_ring
  have h21 : (g - B * g⁻¹ * B) * (g⁻¹ * B) + (-B * g⁻¹) * (g - B * g⁻¹ * B) = 0 := by
    calc
      (g - B * g⁻¹ * B) * (g⁻¹ * B) + (-B * g⁻¹) * (g - B * g⁻¹ * B)
          = (g * g⁻¹) * B - B * (g⁻¹ * g) - B * g⁻¹ * B * g⁻¹ * B +
              B * g⁻¹ * B * g⁻¹ * B := by noncomm_ring
      _ = 0 := by rw [mul_nonsing_inv g hg, nonsing_inv_mul g hg, one_mul, mul_one]; abel
  have h22 : (g - B * g⁻¹ * B) * g⁻¹ + (-B * g⁻¹) * (-B * g⁻¹) = 1 := by
    calc
      (g - B * g⁻¹ * B) * g⁻¹ + (-B * g⁻¹) * (-B * g⁻¹)
          = g * g⁻¹ - B * g⁻¹ * B * g⁻¹ + B * g⁻¹ * B * g⁻¹ := by noncomm_ring
      _ = 1 := by rw [mul_nonsing_inv g hg]; abel
  rw [h11, h12, h21, h22, fromBlocks_one]

/-- Split-pairing preservation `ℋ η ℋᵀ = η` for symmetric invertible `g` and skew-symmetric `B`. -/
theorem generalizedMetricMatrix_preserves_splitPairing {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg_symm : g.IsSymm) (hg : IsUnit g.det) (hB : Bᵀ = -B) :
    generalizedMetricMatrix g B * splitPairingMatrix d * (generalizedMetricMatrix g B)ᵀ =
      splitPairingMatrix d := by
  have hginv_tr : (g⁻¹)ᵀ = g⁻¹ := by rw [transpose_nonsing_inv, hg_symm.eq]
  have htr11 : (g⁻¹ * B)ᵀ = -B * g⁻¹ := by rw [transpose_mul, hB, hginv_tr, neg_mul]
  have htr12 : (-B * g⁻¹)ᵀ = g⁻¹ * B := by
    rw [transpose_mul, transpose_neg, hB, neg_neg, hginv_tr]
  have htr21 : (g - B * g⁻¹ * B)ᵀ = g - B * g⁻¹ * B := by
    simp only [transpose_sub, transpose_mul, hg_symm.eq, hB, hginv_tr, neg_mul, mul_neg, neg_neg,
      mul_assoc]
  rw [generalizedMetricMatrix_def, splitPairingMatrix_def, fromBlocks_transpose, htr11, hginv_tr,
    htr21, htr12, fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_zero, mul_one, add_zero, zero_add]
  have h11 : g⁻¹ * (-B * g⁻¹) + g⁻¹ * B * g⁻¹ = 0 := by noncomm_ring
  have h12 : g⁻¹ * (g - B * g⁻¹ * B) + g⁻¹ * B * (g⁻¹ * B) = 1 := by
    calc
      g⁻¹ * (g - B * g⁻¹ * B) + g⁻¹ * B * (g⁻¹ * B)
          = g⁻¹ * g - g⁻¹ * B * g⁻¹ * B + g⁻¹ * B * g⁻¹ * B := by noncomm_ring
      _ = 1 := by rw [nonsing_inv_mul g hg]; abel
  have h21 : (-B * g⁻¹) * (-B * g⁻¹) + (g - B * g⁻¹ * B) * g⁻¹ = 1 := by
    calc
      (-B * g⁻¹) * (-B * g⁻¹) + (g - B * g⁻¹ * B) * g⁻¹
          = B * g⁻¹ * B * g⁻¹ + g * g⁻¹ - B * g⁻¹ * B * g⁻¹ := by noncomm_ring
      _ = 1 := by rw [mul_nonsing_inv g hg]; abel
  have h22 : (-B * g⁻¹) * (g - B * g⁻¹ * B) + (g - B * g⁻¹ * B) * (g⁻¹ * B) = 0 := by
    calc
      (-B * g⁻¹) * (g - B * g⁻¹ * B) + (g - B * g⁻¹ * B) * (g⁻¹ * B)
          = -B * (g⁻¹ * g) + (g * g⁻¹) * B + B * g⁻¹ * B * g⁻¹ * B -
              B * g⁻¹ * B * g⁻¹ * B := by noncomm_ring
      _ = 0 := by rw [nonsing_inv_mul g hg, mul_nonsing_inv g hg, mul_one, one_mul]; abel
  rw [h11, h12, h21, h22]

/-- Open-string contravariant metric `G⁻¹ = (g + B)⁻¹ g (g - B)⁻¹`. -/
def openMetricInv {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (g + B)⁻¹ * g * (g - B)⁻¹

theorem openMetricInv_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    openMetricInv g B = (g + B)⁻¹ * g * (g - B)⁻¹ := by rfl

/-- Open-string covariant metric `G = g - B g⁻¹ B`. -/
def openMetric {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  g - B * g⁻¹ * B

theorem openMetric_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    openMetric g B = g - B * g⁻¹ * B := by rfl

/-- Open-string antisymmetric bivector `Π = -(g + B)⁻¹ B (g - B)⁻¹`. -/
def openBivector {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(g + B)⁻¹ * B * (g - B)⁻¹

theorem openBivector_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    openBivector g B = -(g + B)⁻¹ * B * (g - B)⁻¹ := by rfl

/-- Local generalized vielbein `ℰ = [[1, (g - B)⁻¹], [-(g + B), 1]]`. -/
def deformationFrame {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 (g - B)⁻¹ (-(g + B)) 1

theorem deformationFrame_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    deformationFrame g B = Matrix.fromBlocks 1 (g - B)⁻¹ (-(g + B)) 1 := by rfl

/-- Inverse local generalized vielbein
`ℰ⁻¹ = [[1/2 g⁻¹(g - B), -1/2 g⁻¹], [1/2 G, 1/2 (g - B) g⁻¹]]`. -/
def deformationFrameInv {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks ((2⁻¹ : ℝ) • (g⁻¹ * (g - B))) (-(2⁻¹ : ℝ) • g⁻¹)
    ((2⁻¹ : ℝ) • openMetric g B) ((2⁻¹ : ℝ) • ((g - B) * g⁻¹))

theorem deformationFrameInv_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    deformationFrameInv g B =
      Matrix.fromBlocks ((2⁻¹ : ℝ) • (g⁻¹ * (g - B))) (-(2⁻¹ : ℝ) • g⁻¹)
        ((2⁻¹ : ℝ) • openMetric g B) ((2⁻¹ : ℝ) • ((g - B) * g⁻¹)) := by rfl

/-- Block-diagonal deformed pairing matrix `𝒢 = diag(-2g, 2G⁻¹)` of signature `(-d, d)`. -/
def deformedPairingMatrix {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks ((-2 : ℝ) • g) 0 0 ((2 : ℝ) • openMetricInv g B)

theorem deformedPairingMatrix_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    deformedPairingMatrix g B =
      Matrix.fromBlocks ((-2 : ℝ) • g) 0 0 ((2 : ℝ) • openMetricInv g B) := by rfl

@[simp]
theorem deformedPairingMatrix_inl_inl {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    deformedPairingMatrix g B (Sum.inl i) (Sum.inl j) = -2 * g i j := by
  simp [deformedPairingMatrix]

@[simp]
theorem deformedPairingMatrix_inl_inr {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    deformedPairingMatrix g B (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp]
theorem deformedPairingMatrix_inr_inl {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    deformedPairingMatrix g B (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp]
theorem deformedPairingMatrix_inr_inr {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    deformedPairingMatrix g B (Sum.inr i) (Sum.inr j) = 2 * openMetricInv g B i j := by
  simp [deformedPairingMatrix]

private lemma dotProduct_skew_self {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = -B)
    (v : Fin d → ℝ) : v ⬝ᵥ (B *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (B *ᵥ v) = -(v ⬝ᵥ (B *ᵥ v)) := by
    calc
      v ⬝ᵥ (B *ᵥ v) = (Bᵀ *ᵥ v) ⬝ᵥ v := by
        rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = -(v ⬝ᵥ (B *ᵥ v)) := by rw [hB, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Any sum `g + B` of a positive-definite real matrix `g` and a skew-symmetric matrix `B` has
invertible determinant. -/
theorem isUnit_det_add_of_posDef_skew {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ} (hg : g.PosDef)
    (hB : Bᵀ = -B) : IsUnit (g + B).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hne
  have hsub : (g + B) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hpos : 0 < (u - v) ⬝ᵥ (g *ᵥ (u - v)) := by
    simpa using hg.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hzero : (u - v) ⬝ᵥ ((g + B) *ᵥ (u - v)) = 0 := by simp [hsub]
  rw [add_mulVec, dotProduct_add, dotProduct_skew_self hB (u - v), add_zero] at hzero
  linarith

/-- Any difference `g - B` of a positive-definite real matrix `g` and a skew-symmetric matrix `B`
has invertible determinant. -/
theorem isUnit_det_sub_of_posDef_skew {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ} (hg : g.PosDef)
    (hB : Bᵀ = -B) : IsUnit (g - B).det := by
  rw [sub_eq_add_neg]
  exact isUnit_det_add_of_posDef_skew hg (by rw [transpose_neg, hB, neg_neg])

/-- Factorization `G = (g - B) g⁻¹ (g + B)` of the open-string covariant metric. -/
theorem openMetric_eq_sub_mul_inv_mul_add {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) : openMetric g B = (g - B) * g⁻¹ * (g + B) := by
  calc
    openMetric g B = g - B * g⁻¹ * B := rfl
    _ = g * g⁻¹ * g + (g * g⁻¹) * B - B * (g⁻¹ * g) - B * g⁻¹ * B := by
      rw [mul_nonsing_inv g hg, nonsing_inv_mul g hg, one_mul, one_mul, mul_one]
      abel
    _ = (g - B) * g⁻¹ * (g + B) := by noncomm_ring

/-- Dual factorization `G = (g + B) g⁻¹ (g - B)` of the open-string covariant metric. -/
theorem openMetric_eq_add_mul_inv_mul_sub {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) : openMetric g B = (g + B) * g⁻¹ * (g - B) := by
  calc
    openMetric g B = g - B * g⁻¹ * B := rfl
    _ = g * g⁻¹ * g - (g * g⁻¹) * B + B * (g⁻¹ * g) - B * g⁻¹ * B := by
      rw [mul_nonsing_inv g hg, nonsing_inv_mul g hg, one_mul, one_mul, mul_one]
      abel
    _ = (g + B) * g⁻¹ * (g - B) := by noncomm_ring

/-- Product identity `openMetric g B * openMetricInv g B = 1`. -/
theorem openMetric_mul_openMetricInv {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgp : IsUnit (g + B).det) (hgm : IsUnit (g - B).det) :
    openMetric g B * openMetricInv g B = 1 := by
  rw [openMetric_eq_sub_mul_inv_mul_add hg, openMetricInv]
  calc
    (g - B) * g⁻¹ * (g + B) * ((g + B)⁻¹ * g * (g - B)⁻¹)
        = (g - B) * g⁻¹ * ((g + B) * (g + B)⁻¹) * g * (g - B)⁻¹ := by noncomm_ring
    _ = (g - B) * (g⁻¹ * g) * (g - B)⁻¹ := by
      rw [mul_nonsing_inv (g + B) hgp, mul_one, mul_assoc ((g - B) : Matrix _ _ ℝ) g⁻¹ g]
    _ = 1 := by rw [nonsing_inv_mul g hg, mul_one, mul_nonsing_inv (g - B) hgm]

/-- Product identity `openMetricInv g B * openMetric g B = 1`. -/
theorem openMetricInv_mul_openMetric {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgp : IsUnit (g + B).det) (hgm : IsUnit (g - B).det) :
    openMetricInv g B * openMetric g B = 1 := by
  rw [openMetric_eq_sub_mul_inv_mul_add hg, openMetricInv]
  calc
    (g + B)⁻¹ * g * (g - B)⁻¹ * ((g - B) * g⁻¹ * (g + B))
        = (g + B)⁻¹ * g * ((g - B)⁻¹ * (g - B)) * g⁻¹ * (g + B) := by noncomm_ring
    _ = (g + B)⁻¹ * (g * g⁻¹) * (g + B) := by
      rw [nonsing_inv_mul (g - B) hgm, mul_one, mul_assoc ((g + B)⁻¹) g g⁻¹]
    _ = 1 := by rw [mul_nonsing_inv g hg, mul_one, nonsing_inv_mul (g + B) hgp]

/-- Inverse relation `(openMetricInv g B)⁻¹ = openMetric g B`. -/
theorem inv_openMetricInv {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgp : IsUnit (g + B).det) (hgm : IsUnit (g - B).det) :
    (openMetricInv g B)⁻¹ = openMetric g B :=
  inv_eq_left_inv (openMetric_mul_openMetricInv hg hgp hgm)

/-- Inverse relation `(openMetric g B)⁻¹ = openMetricInv g B`. -/
theorem inv_openMetric {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgp : IsUnit (g + B).det) (hgm : IsUnit (g - B).det) :
    (openMetric g B)⁻¹ = openMetricInv g B :=
  inv_eq_left_inv (openMetricInv_mul_openMetric hg hgp hgm)

/-- Positive definiteness of the open-string covariant metric `G = g - B g⁻¹ B` for positive
definite `g` and skew-symmetric `B`. -/
theorem posDef_openMetric {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ} (hg : g.PosDef)
    (hB : Bᵀ = -B) : (openMetric g B).PosDef := by
  have hrew : openMetric g B = g + Bᴴ * g⁻¹ * B := by
    simp [openMetric, conjTranspose_eq_transpose_of_trivial, hB, sub_eq_add_neg]
  rw [hrew]
  exact hg.add_posSemidef (hg.inv.posSemidef.conjTranspose_mul_mul_same B)

/-- Positive definiteness of the open-string inverse metric `G⁻¹` for positive definite `g` and
skew-symmetric `B`. -/
theorem posDef_openMetricInv {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ} (hg : g.PosDef)
    (hB : Bᵀ = -B) : (openMetricInv g B).PosDef := by
  have hg_det : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg.isUnit
  have hgp : IsUnit (g + B).det := isUnit_det_add_of_posDef_skew hg hB
  have hgm : IsUnit (g - B).det := isUnit_det_sub_of_posDef_skew hg hB
  rw [← inv_openMetric hg_det hgp hgm]
  exact (posDef_openMetric hg hB).inv

/-- Open–closed string relation `(g - B)⁻¹ = G⁻¹ - Π`. -/
theorem sub_inv_eq_openMetricInv_sub_openBivector {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hgp : IsUnit (g + B).det) : (g - B)⁻¹ = openMetricInv g B - openBivector g B := by
  calc
    (g - B)⁻¹ = (g + B)⁻¹ * (g + B) * (g - B)⁻¹ := by rw [nonsing_inv_mul (g + B) hgp, one_mul]
    _ = (g + B)⁻¹ * g * (g - B)⁻¹ - (-(g + B)⁻¹ * B * (g - B)⁻¹) := by noncomm_ring
    _ = openMetricInv g B - openBivector g B := rfl

/-- Symmetry `(openMetricInv g B)ᵀ = openMetricInv g B`. -/
theorem isSymm_openMetricInv {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) : (openMetricInv g B).IsSymm := by
  have htr_sub : (g - B)ᵀ = g + B := by rw [transpose_sub, hg.eq, hB, sub_neg_eq_add]
  have htr_add : (g + B)ᵀ = g - B := by rw [transpose_add, hg.eq, hB, sub_eq_add_neg]
  rw [Matrix.IsSymm]
  simp only [openMetricInv, transpose_mul, transpose_nonsing_inv, htr_sub, htr_add, hg.eq,
    mul_assoc]

/-- Symmetry `(openMetric g B)ᵀ = openMetric g B`. -/
theorem isSymm_openMetric {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) : (openMetric g B).IsSymm := by
  rw [Matrix.IsSymm]
  simp only [openMetric, transpose_sub, transpose_mul, transpose_nonsing_inv, hg.eq, hB, neg_mul,
    mul_neg, neg_neg, mul_assoc]

/-- Skew-symmetry `(openBivector g B)ᵀ = -openBivector g B`. -/
theorem transpose_openBivector {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) : (openBivector g B)ᵀ = -openBivector g B := by
  have htr_sub : (g - B)ᵀ = g + B := by rw [transpose_sub, hg.eq, hB, sub_neg_eq_add]
  have htr_add : (g + B)ᵀ = g - B := by rw [transpose_add, hg.eq, hB, sub_eq_add_neg]
  simp only [openBivector, neg_mul, transpose_neg, transpose_mul, transpose_nonsing_inv,
    htr_sub, htr_add, hB, mul_neg, neg_neg, mul_assoc]

/-- Transposed open–closed string relation `(g + B)⁻¹ = G⁻¹ + Π`. -/
theorem add_inv_eq_openMetricInv_add_openBivector {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (hgp : IsUnit (g + B).det) :
    (g + B)⁻¹ = openMetricInv g B + openBivector g B := by
  have htr_sub : (g - B)ᵀ = g + B := by rw [transpose_sub, hg.eq, hB, sub_neg_eq_add]
  have h1 := congrArg Matrix.transpose (sub_inv_eq_openMetricInv_sub_openBivector hgp)
  rw [transpose_nonsing_inv, htr_sub, transpose_sub, (isSymm_openMetricInv hg hB).eq,
    transpose_openBivector hg hB, sub_neg_eq_add] at h1
  exact h1

/-- Anchor-lowering identity `openMetricInv g B * (g - B) * g⁻¹ = (g + B)⁻¹`. -/
theorem openMetricInv_mul_sub_mul_inv {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) :
    openMetricInv g B * (g - B) * g⁻¹ = (g + B)⁻¹ := by
  rw [openMetricInv]
  calc
    (g + B)⁻¹ * g * (g - B)⁻¹ * (g - B) * g⁻¹
        = (g + B)⁻¹ * g * ((g - B)⁻¹ * (g - B)) * g⁻¹ := by noncomm_ring
    _ = (g + B)⁻¹ * (g * g⁻¹) := by
      rw [nonsing_inv_mul (g - B) hgm, mul_one, mul_assoc ((g + B)⁻¹) g g⁻¹]
    _ = (g + B)⁻¹ := by rw [mul_nonsing_inv g hg, mul_one]

/-- Right-inverse identity `deformationFrame g B * deformationFrameInv g B = 1`. -/
theorem deformationFrame_mul_inv {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) :
    deformationFrame g B * deformationFrameInv g B = 1 := by
  rw [deformationFrame_def, deformationFrameInv_def, openMetric_eq_sub_mul_inv_mul_add hg,
    fromBlocks_multiply]
  have h11 : 1 * (2⁻¹ : ℝ) • (g⁻¹ * (g - B)) +
      (g - B)⁻¹ * (2⁻¹ : ℝ) • ((g - B) * g⁻¹ * (g + B)) = 1 := by
    rw [one_mul, Matrix.mul_smul]
    have hcancel : (g - B)⁻¹ * ((g - B) * g⁻¹ * (g + B)) = g⁻¹ * (g + B) := by
      calc
        (g - B)⁻¹ * ((g - B) * g⁻¹ * (g + B))
            = ((g - B)⁻¹ * (g - B)) * (g⁻¹ * (g + B)) := by noncomm_ring
        _ = g⁻¹ * (g + B) := by rw [nonsing_inv_mul (g - B) hgm, one_mul]
    rw [hcancel, ← smul_add]
    have hsum : g⁻¹ * (g - B) + g⁻¹ * (g + B) = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      calc
        g⁻¹ * (g - B) + g⁻¹ * (g + B) = g⁻¹ * g + g⁻¹ * g := by noncomm_ring
        _ = (2 : ℝ) • 1 := by rw [nonsing_inv_mul g hg, two_smul]
    rw [hsum, smul_smul]
    norm_num
  have h12 : 1 * (-(2⁻¹ : ℝ) • g⁻¹) + (g - B)⁻¹ * (2⁻¹ : ℝ) • ((g - B) * g⁻¹) = 0 := by
    rw [one_mul, Matrix.mul_smul, ← mul_assoc ((g - B)⁻¹) (g - B),
      nonsing_inv_mul (g - B) hgm, one_mul, neg_smul, neg_add_cancel]
  have h21 : -(g + B) * (2⁻¹ : ℝ) • (g⁻¹ * (g - B)) +
      1 * (2⁻¹ : ℝ) • ((g - B) * g⁻¹ * (g + B)) = 0 := by
    rw [one_mul, neg_mul, Matrix.mul_smul, ← mul_assoc (g + B) g⁻¹,
      ← openMetric_eq_add_mul_inv_mul_sub hg, ← openMetric_eq_sub_mul_inv_mul_add hg]
    abel
  have h22 : -(g + B) * (-(2⁻¹ : ℝ) • g⁻¹) + 1 * (2⁻¹ : ℝ) • ((g - B) * g⁻¹) = 1 := by
    rw [one_mul, neg_smul, mul_neg, neg_mul, neg_neg, Matrix.mul_smul, ← smul_add]
    have hsum : (g + B) * g⁻¹ + (g - B) * g⁻¹ = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      calc
        (g + B) * g⁻¹ + (g - B) * g⁻¹ = g * g⁻¹ + g * g⁻¹ := by noncomm_ring
        _ = (2 : ℝ) • 1 := by rw [mul_nonsing_inv g hg, two_smul]
    rw [hsum, smul_smul]
    norm_num
  rw [h11, h12, h21, h22, fromBlocks_one]

/-- Left-inverse identity `deformationFrameInv g B * deformationFrame g B = 1`. -/
theorem deformationFrameInv_mul_self {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) :
    deformationFrameInv g B * deformationFrame g B = 1 := by
  exact mul_eq_one_comm.mp (deformationFrame_mul_inv hg hgm)

/-- Congruence identity `ℰᵀ η ℰ = 𝒢 = diag(-2g, 2G⁻¹)` sending the split pairing to the
block-diagonal deformed metric. -/
theorem transpose_deformationFrame_mul_splitPairing {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg_symm : g.IsSymm) (hB : Bᵀ = -B) (hgp : IsUnit (g + B).det) (hgm : IsUnit (g - B).det) :
    (deformationFrame g B)ᵀ * splitPairingMatrix d * deformationFrame g B =
      deformedPairingMatrix g B := by
  have htr_sub : (g - B)ᵀ = g + B := by rw [transpose_sub, hg_symm.eq, hB, sub_neg_eq_add]
  have htr_add : (g + B)ᵀ = g - B := by rw [transpose_add, hg_symm.eq, hB, sub_eq_add_neg]
  have htr_inv : ((g - B)⁻¹)ᵀ = (g + B)⁻¹ := by rw [transpose_nonsing_inv, htr_sub]
  rw [deformationFrame_def, splitPairingMatrix_def, deformedPairingMatrix_def,
    fromBlocks_transpose, transpose_one, transpose_neg, htr_add, htr_inv, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [mul_zero, mul_one, one_mul, add_zero, zero_add, neg_mul, mul_neg]
  have h11 : -(g - B) + -(g + B) = (-2 : ℝ) • g := by
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    ring
  have h12 : -((g - B) * (g - B)⁻¹) + 1 = 0 := by
    rw [mul_nonsing_inv (g - B) hgm, neg_add_cancel]
  have h21 : 1 + -((g + B)⁻¹ * (g + B)) = 0 := by
    rw [nonsing_inv_mul (g + B) hgp, add_neg_cancel]
  have h22 : (g - B)⁻¹ + (g + B)⁻¹ = (2 : ℝ) • openMetricInv g B := by
    rw [sub_inv_eq_openMetricInv_sub_openBivector hgp,
      add_inv_eq_openMetricInv_add_openBivector hg_symm hB hgp]
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    ring
  rw [h11, h12, h21, h22]

end SeibergWittenLinearAlgebra

/-! ### 2. Global section-module Courant algebroid and generalized geometry structures -/

section GlobalCourantStructures

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth vector field `ρ(U)` associated with a smooth vector-bundle section `U : Cₛ^∞⟮I; F, V⟯`
via a smooth bundle morphism `ρ : Cₛ^∞⟮I; F →L[ℝ] E, fun x ↦ V x →L[ℝ] TangentSpace I x⟯`. -/
def bundleAnchorField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (anchor : Cₛ^∞⟮I; F →L[ℝ] E, fun x ↦ V x →L[ℝ] TangentSpace I x⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun U :=
    { toFun x := anchor x (U x)
      contMDiff_toFun := anchor.contMDiff.clm_bundle_apply U.contMDiff }
  map_add' U₁ U₂ := by ext x; simp
  map_smul' f U := by ext x; simp

@[simp]
theorem bundleAnchorField_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (anchor : Cₛ^∞⟮I; F →L[ℝ] E, fun x ↦ V x →L[ℝ] TangentSpace I x⟯)
    (U : Cₛ^∞⟮I; F, V⟯) (x : M) :
    bundleAnchorField anchor U x = anchor x (U x) := by rfl

/-- Directional derivative `ρ(U) f : C^∞⟮I, M; ℝ⟯` of a smooth function along an anchored section
`U : Γ` of a `C^∞(M)`-module `Γ`. -/
def anchorDeriv {Γ : Type*} [AddCommGroup Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Γ →ₗ[C^∞⟮I, M; ℝ⟯] Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ where
  toFun U := vectorFieldDerivation (anchor U)
  map_add' U₁ U₂ := by
    ext f x
    simp
  map_smul' g U := by
    ext f x
    simp
    rfl

@[simp]
theorem anchorDeriv_apply {Γ : Type*} [AddCommGroup Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (U : Γ) (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv anchor U f = vectorFieldDerivation (anchor U) f := by rfl

theorem anchorDeriv_apply_point {Γ : Type*} [AddCommGroup Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (U : Γ) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    anchorDeriv anchor U f x = mvfderiv I f x (anchor U x) := by
  simp [anchorDeriv]
  rfl

end GlobalCourantStructures

section CourantAlgebroidStructures

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Pre-Courant algebroid data on a `C^∞(M)`-module `Γ` of smooth vector-bundle sections: a
`C^∞(M)`-linear anchor `ρ : Γ → 𝔛(M)`, a symmetric `C^∞(M)`-bilinear pairing `⟨·, ·⟩`, and an
`ℝ`-bilinear bracket `[·, ·]` satisfying right Leibniz along `ρ`, adjoint pairing invariance
(Axiom 2), and symmetric-part pairing behavior (Axiom 3). -/
structure PreCourantAlgebroid (I : ModelWithCorners ℝ E H) (M Γ : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [AddCommGroup Γ] [Module ℝ Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
    [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Γ] where
  /-- `C^∞(M)`-linear anchor homomorphism `ρ : Γ →ₗ[C^∞(M)] 𝔛(M)`. -/
  anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  /-- Symmetric `C^∞(M)`-bilinear fiberwise pairing `⟨·, ·⟩`. -/
  pairing : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯
  /-- `ℝ`-bilinear bracket `[·, ·]` on sections. -/
  bracket : Γ →ₗ[ℝ] Γ →ₗ[ℝ] Γ
  /-- Symmetry `⟨U, W⟩ = ⟨W, U⟩` of the pairing. -/
  pairing_symm : ∀ U W : Γ, pairing U W = pairing W U
  /-- Right Leibniz rule `[U, f • W] = (ρ(U) f) • W + f • [U, W]`. -/
  leibniz_right : ∀ (U W : Γ) (f : C^∞⟮I, M; ℝ⟯),
    bracket U (f • W) = anchorDeriv anchor U f • W + f • bracket U W
  /-- Adjoint invariance of the pairing: `1/2 ρ(U) ⟨W, W⟩ = ⟨[U, W], W⟩` (Axiom 2). -/
  pairing_adjoint_self : ∀ U W : Γ,
    (2⁻¹ : ℝ) • anchorDeriv anchor U (pairing W W) = pairing (bracket U W) W
  /-- Symmetric part of the bracket: `1/2 ρ(U) ⟨W, W⟩ = ⟨[W, W], U⟩` (Axiom 3). -/
  pairing_bracket_self : ∀ U W : Γ,
    (2⁻¹ : ℝ) • anchorDeriv anchor U (pairing W W) = pairing (bracket W W) U

/-- Courant algebroid on a `C^∞(M)`-module `Γ` of smooth vector-bundle sections, extending
`PreCourantAlgebroid` with the left Leibniz (Loday–Jacobi) identity
`[U, [W₁, W₂]] = [[U, W₁], W₂] + [W₁, [U, W₂]]` (Axiom 1). -/
structure CourantAlgebroid (I : ModelWithCorners ℝ E H) (M Γ : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [AddCommGroup Γ] [Module ℝ Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
    [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Γ]
    extends PreCourantAlgebroid I M Γ where
  /-- Left Leibniz (Jacobi) identity `[U, [W₁, W₂]] = [[U, W₁], W₂] + [W₁, [U, W₂]]` (Axiom 1). -/
  left_leibniz : ∀ U W₁ W₂ : Γ,
    bracket U (bracket W₁ W₂) = bracket (bracket U W₁) W₂ + bracket W₁ (bracket U W₂)

end CourantAlgebroidStructures

section GeneralizedGeometryStructures

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Skew-symmetric generalized Lie (Lie-like) bracket `⟦·, ·⟧` on a `C^∞(M)`-module `Γ` of
sections anchored by `ρ : Γ →ₗ[C^∞(M)] 𝔛(M)`. -/
structure GeneralizedLieBracket {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ]
    [Module C^∞⟮I, M; ℝ⟯ Γ]
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) where
  /-- Underlying `ℝ`-bilinear bracket `⟦·, ·⟧` on sections. -/
  bracket : Γ →ₗ[ℝ] Γ →ₗ[ℝ] Γ
  /-- Skew-symmetry `⟦U, W⟧ = -⟦W, U⟧`. -/
  skew : ∀ U W : Γ, bracket U W = -bracket W U
  /-- Right Leibniz rule `⟦U, f • W⟧ = (ρ(U) f) • W + f • ⟦U, W⟧`. -/
  leibniz_right : ∀ (U W : Γ) (f : C^∞⟮I, M; ℝ⟯),
    bracket U (f • W) = anchorDeriv anchor U f • W + f • bracket U W

/-- Affine connection `∇` on a `C^∞(M)`-module `Γ` of sections anchored by
`ρ : Γ →ₗ[C^∞(M)] 𝔛(M)`. -/
structure AnchoredConnection {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ]
    [Module C^∞⟮I, M; ℝ⟯ Γ] [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) where
  /-- Covariant derivative operator `W ↦ (U ↦ ∇_W U)`, `C^∞(M)`-linear in `W` and `ℝ`-linear in
  `U`. -/
  covDeriv : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[ℝ] Γ
  /-- Anchored Leibniz rule `∇_W (f • U) = (ρ(W) f) • U + f • ∇_W U`. -/
  leibniz : ∀ (W U : Γ) (f : C^∞⟮I, M; ℝ⟯),
    covDeriv W (f • U) = anchorDeriv anchor W f • U + f • covDeriv W U

/-- Metric compatibility of an `AnchoredConnection` with respect to a fiberwise bilinear pairing
`⟨·, ·⟩`: `ρ(W) ⟨U₁, U₂⟩ = ⟨∇_W U₁, U₂⟩ + ⟨U₁, ∇_W U₂⟩`. -/
def AnchoredConnection.IsMetricCompatible {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ]
    [Module C^∞⟮I, M; ℝ⟯ Γ] [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
    {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (conn : AnchoredConnection anchor)
    (pairing : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ W U₁ U₂ : Γ,
    anchorDeriv anchor W (pairing U₁ U₂) =
      pairing (conn.covDeriv W U₁) U₂ + pairing U₁ (conn.covDeriv W U₂)

@[simp]
theorem AnchoredConnection.isMetricCompatible_iff {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ]
    [Module C^∞⟮I, M; ℝ⟯ Γ] [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
    {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (conn : AnchoredConnection anchor)
    (pairing : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) :
    conn.IsMetricCompatible pairing ↔
      ∀ W U₁ U₂ : Γ,
        anchorDeriv anchor W (pairing U₁ U₂) =
          pairing (conn.covDeriv W U₁) U₂ + pairing U₁ (conn.covDeriv W U₂) := by rfl

/-- Generalized torsion operator `T(U, W) = ∇_U W - ∇_W U - ⟦U, W⟧` associated with an
`AnchoredConnection` and a `GeneralizedLieBracket`. -/
def generalizedTorsion {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
    [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
    {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (conn : AnchoredConnection anchor) (genLie : GeneralizedLieBracket anchor)
    (U W : Γ) : Γ :=
  conn.covDeriv U W - conn.covDeriv W U - genLie.bracket U W

@[simp]
theorem generalizedTorsion_apply {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ]
    [Module C^∞⟮I, M; ℝ⟯ Γ] [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
    {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (conn : AnchoredConnection anchor) (genLie : GeneralizedLieBracket anchor)
    (U W : Γ) :
    generalizedTorsion conn genLie U W =
      conn.covDeriv U W - conn.covDeriv W U - genLie.bracket U W := by rfl

/-- Generalized Riemann curvature operator
`Riem(U, W₁, W₂) = ∇_U (∇_{W₁} W₂) - ∇_{W₁} (∇_U W₂) - ∇_{⟦U, W₁⟧} W₂`. -/
def generalizedRiemann {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
    [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
    {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (conn : AnchoredConnection anchor) (genLie : GeneralizedLieBracket anchor)
    (U W₁ W₂ : Γ) : Γ :=
  conn.covDeriv U (conn.covDeriv W₁ W₂) - conn.covDeriv W₁ (conn.covDeriv U W₂) -
    conn.covDeriv (genLie.bracket U W₁) W₂

@[simp]
theorem generalizedRiemann_apply {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ]
    [Module C^∞⟮I, M; ℝ⟯ Γ] [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
    {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (conn : AnchoredConnection anchor) (genLie : GeneralizedLieBracket anchor)
    (U W₁ W₂ : Γ) :
    generalizedRiemann conn genLie U W₁ W₂ =
      conn.covDeriv U (conn.covDeriv W₁ W₂) - conn.covDeriv W₁ (conn.covDeriv U W₂) -
        conn.covDeriv (genLie.bracket U W₁) W₂ := by rfl

end GeneralizedGeometryStructures

end Papers.arxiv_2106_09601
