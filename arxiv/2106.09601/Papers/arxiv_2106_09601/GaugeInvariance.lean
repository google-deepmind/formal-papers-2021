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

public import Papers.arxiv_2106_09601.ExplicitDeformation
public import Papers.arxiv_2106_09601.NSNSAction
public import Papers.arxiv_2106_09601.OpenFluxAction

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gauge Symmetries of `B` and `Π` and Action Invariance (§5.2)

This module formalizes Section 5.2 of `arXiv:2106.09601v1` (E. Boffo and P. Schupp) under standard
Lean axioms:

1. **Kernel graph parametrizations of the deformed anchor**: `kerAnchorTangentGraph`,
   `kerAnchorCotangentGraph`, and `kerAnchorCotangentGraphOpen`, together with exact kernel
   characterizations `deformedAnchor_kerAnchorTangentGraph_eq_zero`,
   `deformedAnchor_kerAnchorCotangentGraph_eq_zero`, `kerAnchor_iff_tangentGraph`, and
   `kerAnchor_iff_cotangentGraph`.
2. **Closed-string `B`-field gauge symmetry and `S_{NS}[g, B]` invariance**:
   `bFieldGaugeFromQExact` deriving the exact 1-form exterior derivative from the `Q`-exact
   degree-2 generator on `kerAnchorTangentGraph`, `exactTwoFormCoord`, coordinate `H`-flux
   invariance `hFluxCoord_add_exactTwoForm`, and global invariance
   `integral_nsRicciContraction_add_exteriorDeriv` of `S_{NS}[g, B]` on compact boundaryless
   Riemannian manifolds.
3. **Open-string `Π`-field gauge transformation**: `openBivectorGaugeVar` and its
   antisymmetrization `openBivectorGaugeVarSkew`, derived from the `(Sum.inr j, Sum.inr m)`
   component of `qExactGenerator` raised by `G⁻¹` (`openBivectorGaugeVar_eq_qExactGenerator`),
   plus its specialization `openBivectorGaugeVar_const_bg` to a constant background.
4. **Non-Hamiltonian `Q̌`-closedness of `Υ`**: `nonHamiltonianQCheckLinear` and exact
   closedness `nonHamiltonianQCheck_kerAnchor_eq_zero`.
5. **Fixed-anchor torsion and flux action gauge invariance**: `rFluxFixedAnchorShift`,
   `qTorsionRaisedShift`, `torsionFixedAnchorShift`, vanishing of the fixed-anchor torsion shift
   on `δΠ` (`torsionFixedAnchorShift_gauge_eq_zero`), and gauge invariance
   `fixedAnchorTorsion_gauge_invariant` and `fixedAnchorFluxActionDensity_gauge_invariant` under
   `Π₁ ↦ Π₁ + δΠ`.

## Main declarations

- `Papers.arxiv_2106_09601.kerAnchorTangentGraph`,
  `Papers.arxiv_2106_09601.kerAnchorCotangentGraph`,
  `Papers.arxiv_2106_09601.kerAnchorCotangentGraphOpen`,
  `Papers.arxiv_2106_09601.kerAnchor_iff_tangentGraph`,
  `Papers.arxiv_2106_09601.kerAnchor_iff_cotangentGraph`.
- `Papers.arxiv_2106_09601.bFieldGaugeFromQExact`,
  `Papers.arxiv_2106_09601.exactTwoFormCoord`,
  `Papers.arxiv_2106_09601.hFluxCoord_add_exactTwoForm`,
  `Papers.arxiv_2106_09601.integral_nsRicciContraction_add_exteriorDeriv`.
- `Papers.arxiv_2106_09601.openBivectorGaugeVar`,
  `Papers.arxiv_2106_09601.openBivectorGaugeVarSkew`,
  `Papers.arxiv_2106_09601.openBivectorGaugeVar_eq_qExactGenerator`,
  `Papers.arxiv_2106_09601.openBivectorGaugeVar_const_bg`.
- `Papers.arxiv_2106_09601.nonHamiltonianQCheckLinear`,
  `Papers.arxiv_2106_09601.nonHamiltonianQCheck_kerAnchor_eq_zero`.
- `Papers.arxiv_2106_09601.rFluxFixedAnchorShift`,
  `Papers.arxiv_2106_09601.qTorsionRaisedShift`,
  `Papers.arxiv_2106_09601.torsionFixedAnchorShift`,
  `Papers.arxiv_2106_09601.torsionFixedAnchorShift_gauge_eq_zero`,
  `Papers.arxiv_2106_09601.fixedAnchorTorsion_gauge_invariant`,
  `Papers.arxiv_2106_09601.fixedAnchorFluxActionDensity`,
  `Papers.arxiv_2106_09601.fixedAnchorFluxActionDensity_gauge_invariant`,
  `Papers.arxiv_2106_09601.erratum_sec5_2_nonconstant_metric_torsion_noninvariance`,
  `Papers.arxiv_2106_09601.erratum_sec5_2_nonconstant_bivector_torsion_noninvariance`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 5.2 (lines 704–735, Eqs. (5.6)–(5.8)).

## Formalization Notes

- Section 5.2 (line 734) asserts fixed-anchor invariance separately for `R` and `𝒳` under
  `Π ↦ Π + δΠ`. On a constant background `(Ginv₀, Pi₀)`, `R` and `𝒳` shift individually with
  nonzero opposite-sign values (`erratum_sec5_2_separate_flux_noninvariance` in
  `ErrataWitnesses.lean`), while their combined torsion `T = 2 R + 4 𝒳` and flux action density
  `-1/48 √(det G⁻¹) T²` are invariant (`fixedAnchorTorsion_gauge_invariant`,
  `fixedAnchorFluxActionDensity_gauge_invariant`).
- When either `G⁻¹(x)` or `Π₀(x)` is non-constant, even the combined fixed-anchor torsion shift
  `2 δR + 4 δ𝒳` generically fails to vanish
  (`erratum_sec5_2_nonconstant_metric_torsion_noninvariance`,
  `erratum_sec5_2_nonconstant_bivector_torsion_noninvariance`), because the coordinate fluxes `Q`
  and `R` use partial derivatives; hence the invariance theorems above specialize to a constant
  anchor background `(Ginv₀, Pi₀)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Bundle Manifold Matrix Riemannian.Tensor TauCeti
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Anchor kernel graph parametrizations -/

section KernelGraphs

variable {d : ℕ}

/-- Tangent graph parametrization `ϱ ↦ (ϱ, -(g - B) ϱ)` into the kernel of the deformed
anchor `(deformedAnchorMatrix g B)ᵀ`. -/
def kerAnchorTangentGraph (g B : Matrix (Fin d) (Fin d) ℝ) (ϱ : Fin d → ℝ) :
    Fin d ⊕ Fin d → ℝ :=
  Sum.elim ϱ (-(g - B) *ᵥ ϱ)

/-- Unapplied definitional unfolding of `kerAnchorTangentGraph`. -/
theorem kerAnchorTangentGraph_def (g B : Matrix (Fin d) (Fin d) ℝ) (ϱ : Fin d → ℝ) :
    kerAnchorTangentGraph g B ϱ = Sum.elim ϱ (-(g - B) *ᵥ ϱ) := by rfl

/-- Left-component evaluation of `kerAnchorTangentGraph`. -/
@[simp]
theorem kerAnchorTangentGraph_inl (g B : Matrix (Fin d) (Fin d) ℝ) (ϱ : Fin d → ℝ)
    (i : Fin d) : kerAnchorTangentGraph g B ϱ (Sum.inl i) = ϱ i := by rfl

/-- Right-component evaluation of `kerAnchorTangentGraph`. -/
@[simp]
theorem kerAnchorTangentGraph_inr (g B : Matrix (Fin d) (Fin d) ℝ) (ϱ : Fin d → ℝ)
    (i : Fin d) : kerAnchorTangentGraph g B ϱ (Sum.inr i) = (-(g - B) *ᵥ ϱ) i := by rfl

/-- Cotangent graph parametrization `ς ↦ (-(g - B)⁻¹ ς, ς)` into the kernel of the deformed
anchor `(deformedAnchorMatrix g B)ᵀ`. -/
def kerAnchorCotangentGraph (g B : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ) :
    Fin d ⊕ Fin d → ℝ :=
  Sum.elim (-((g - B)⁻¹ *ᵥ ς)) ς

/-- Unapplied definitional unfolding of `kerAnchorCotangentGraph`. -/
theorem kerAnchorCotangentGraph_def (g B : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ) :
    kerAnchorCotangentGraph g B ς = Sum.elim (-((g - B)⁻¹ *ᵥ ς)) ς := by rfl

/-- Left-component evaluation of `kerAnchorCotangentGraph`. -/
@[simp]
theorem kerAnchorCotangentGraph_inl (g B : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ)
    (i : Fin d) :
    kerAnchorCotangentGraph g B ς (Sum.inl i) = -((g - B)⁻¹ *ᵥ ς) i := by rfl

/-- Right-component evaluation of `kerAnchorCotangentGraph`. -/
@[simp]
theorem kerAnchorCotangentGraph_inr (g B : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ)
    (i : Fin d) : kerAnchorCotangentGraph g B ς (Sum.inr i) = ς i := by rfl

/-- Open-string cotangent graph parametrization `ς ↦ (-(G⁻¹ + Π) ς, ς)`. -/
def kerAnchorCotangentGraphOpen (Ginv Pi : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ) :
    Fin d ⊕ Fin d → ℝ :=
  Sum.elim (-((Ginv + Pi) *ᵥ ς)) ς

/-- Unapplied definitional unfolding of `kerAnchorCotangentGraphOpen`. -/
theorem kerAnchorCotangentGraphOpen_def (Ginv Pi : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ) :
    kerAnchorCotangentGraphOpen Ginv Pi ς = Sum.elim (-((Ginv + Pi) *ᵥ ς)) ς := by rfl

/-- Left-component evaluation of `kerAnchorCotangentGraphOpen`. -/
@[simp]
theorem kerAnchorCotangentGraphOpen_inl (Ginv Pi : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ)
    (i : Fin d) :
    kerAnchorCotangentGraphOpen Ginv Pi ς (Sum.inl i) = -((Ginv + Pi) *ᵥ ς) i := by rfl

/-- Right-component evaluation of `kerAnchorCotangentGraphOpen`. -/
@[simp]
theorem kerAnchorCotangentGraphOpen_inr (Ginv Pi : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ)
    (i : Fin d) : kerAnchorCotangentGraphOpen Ginv Pi ς (Sum.inr i) = ς i := by rfl

private lemma add_inv_eq_transpose_sub_inv {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) : ((g + B)⁻¹)ᵀ = (g - B)⁻¹ := by
  have htr : (g + B)ᵀ = g - B := by rw [transpose_add, hg.eq, hB, sub_eq_add_neg]
  rw [transpose_nonsing_inv, htr]

/-- Every section `kerAnchorTangentGraph g B ϱ` lies in `ker (deformedAnchorMatrix g B)ᵀ`. -/
theorem deformedAnchor_kerAnchorTangentGraph_eq_zero {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (hgm : IsUnit (g - B).det) (ϱ : Fin d → ℝ) :
    (deformedAnchorMatrix g B)ᵀ *ᵥ kerAnchorTangentGraph g B ϱ = 0 := by
  ext i
  rw [kerAnchorTangentGraph_def, deformedAnchor_action g B ϱ (-(g - B) *ᵥ ϱ) i, Pi.zero_apply]
  have hinv_tr := add_inv_eq_transpose_sub_inv hg hB
  have hsum : (∑ k : Fin d, (-(g - B) *ᵥ ϱ) k * (g + B)⁻¹ k i) = -ϱ i := by
    have hrew : (∑ k : Fin d, (-(g - B) *ᵥ ϱ) k * (g + B)⁻¹ k i) =
        ((g - B)⁻¹ *ᵥ (-(g - B) *ᵥ ϱ)) i := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hent : (g + B)⁻¹ k i = (g - B)⁻¹ i k :=
        congr_fun (congr_fun hinv_tr i) k
      rw [hent, mul_comm]
    rw [hrew, neg_mulVec, mulVec_neg, mulVec_mulVec, nonsing_inv_mul (g - B) hgm, one_mulVec,
      Pi.neg_apply]
  rw [hsum, add_neg_cancel]

/-- Every section `kerAnchorCotangentGraph g B ς` lies in `ker (deformedAnchorMatrix g B)ᵀ`. -/
theorem deformedAnchor_kerAnchorCotangentGraph_eq_zero {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (ς : Fin d → ℝ) :
    (deformedAnchorMatrix g B)ᵀ *ᵥ kerAnchorCotangentGraph g B ς = 0 := by
  ext i
  rw [kerAnchorCotangentGraph_def, deformedAnchor_action g B (-((g - B)⁻¹ *ᵥ ς)) ς i,
    Pi.zero_apply, Pi.neg_apply]
  have hinv_tr := add_inv_eq_transpose_sub_inv hg hB
  have hsum : (∑ k : Fin d, ς k * (g + B)⁻¹ k i) = ((g - B)⁻¹ *ᵥ ς) i := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hent : (g + B)⁻¹ k i = (g - B)⁻¹ i k := congr_fun (congr_fun hinv_tr i) k
    rw [hent, mul_comm]
  rw [hsum, neg_add_cancel]

/-- Equivalence between lying in `ker (deformedAnchorMatrix g B)ᵀ` and being parametrized as
`kerAnchorTangentGraph g B X`. -/
theorem kerAnchor_iff_tangentGraph {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (hgm : IsUnit (g - B).det) (X σ : Fin d → ℝ) :
    (deformedAnchorMatrix g B)ᵀ *ᵥ Sum.elim X σ = 0 ↔
      Sum.elim X σ = kerAnchorTangentGraph g B X := by
  have hinv_tr := add_inv_eq_transpose_sub_inv hg hB
  constructor
  · intro hker
    have hσ : σ = -(g - B) *ᵥ X := by
      have h0 : X + (g - B)⁻¹ *ᵥ σ = 0 := by
        ext i
        have hi := congr_fun hker i
        rw [deformedAnchor_action, Pi.zero_apply] at hi
        have hsum : (∑ k : Fin d, σ k * (g + B)⁻¹ k i) = ((g - B)⁻¹ *ᵥ σ) i := by
          simp only [mulVec, dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hent : (g + B)⁻¹ k i = (g - B)⁻¹ i k := congr_fun (congr_fun hinv_tr i) k
          rw [hent, mul_comm]
        simpa [hsum] using hi
      have h1 : (g - B)⁻¹ *ᵥ σ = -X := eq_neg_of_add_eq_zero_right h0
      have h2 := congrArg ((g - B) *ᵥ ·) h1
      rw [mulVec_mulVec, mul_nonsing_inv (g - B) hgm, one_mulVec, mulVec_neg, ← neg_mulVec] at h2
      exact h2
    rw [kerAnchorTangentGraph_def, hσ]
  · intro h
    rw [h]
    exact deformedAnchor_kerAnchorTangentGraph_eq_zero hg hB hgm X

/-- Equivalence between lying in `ker (deformedAnchorMatrix g B)ᵀ` and being parametrized as
`kerAnchorCotangentGraph g B σ`. -/
theorem kerAnchor_iff_cotangentGraph {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (X σ : Fin d → ℝ) :
    (deformedAnchorMatrix g B)ᵀ *ᵥ Sum.elim X σ = 0 ↔
      Sum.elim X σ = kerAnchorCotangentGraph g B σ := by
  have hinv_tr := add_inv_eq_transpose_sub_inv hg hB
  constructor
  · intro hker
    have hX : X = -((g - B)⁻¹ *ᵥ σ) := by
      ext i
      have hi := congr_fun hker i
      rw [deformedAnchor_action, Pi.zero_apply] at hi
      have hsum : (∑ k : Fin d, σ k * (g + B)⁻¹ k i) = ((g - B)⁻¹ *ᵥ σ) i := by
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hent : (g + B)⁻¹ k i = (g - B)⁻¹ i k := congr_fun (congr_fun hinv_tr i) k
        rw [hent, mul_comm]
      rw [hsum] at hi
      exact eq_neg_of_add_eq_zero_left hi
    rw [kerAnchorCotangentGraph_def, hX]
  · intro h
    rw [h]
    exact deformedAnchor_kerAnchorCotangentGraph_eq_zero hg hB σ

/-- Specialization of `kerAnchorCotangentGraphOpen` to `openMetricInv g B` and `openBivector g B`
yields `Sum.elim (-((g + B)⁻¹ *ᵥ ς)) ς`. -/
theorem kerAnchorCotangentGraphOpen_openMetricInv_openBivector {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (hgp : IsUnit (g + B).det) (ς : Fin d → ℝ) :
    kerAnchorCotangentGraphOpen (openMetricInv g B) (openBivector g B) ς =
      Sum.elim (-((g + B)⁻¹ *ᵥ ς)) ς := by
  rw [kerAnchorCotangentGraphOpen_def, ← add_inv_eq_openMetricInv_add_openBivector hg hB hgp]

/-- Every section `kerAnchorCotangentGraphOpen Ginv Pi ς` satisfies the right-multiplied anchor
kernel equation `X + (G⁻¹ + Π) *ᵥ σ = 0`. -/
theorem kerAnchorCotangentGraphOpen_rightAnchor_eq_zero
    (Ginv Pi : Matrix (Fin d) (Fin d) ℝ) (ς : Fin d → ℝ) :
    (kerAnchorCotangentGraphOpen Ginv Pi ς ∘ Sum.inl) +
        (Ginv + Pi) *ᵥ (kerAnchorCotangentGraphOpen Ginv Pi ς ∘ Sum.inr) = 0 := by
  ext i
  simp [kerAnchorCotangentGraphOpen_def]

/-- Characterization `X + (G⁻¹ + Π) *ᵥ σ = 0 ↔ Sum.elim X σ = kerAnchorCotangentGraphOpen` for
the right-multiplied anchor map. -/
theorem rightAnchor_eq_zero_iff_kerAnchorCotangentGraphOpen
    (Ginv Pi : Matrix (Fin d) (Fin d) ℝ) (X σ : Fin d → ℝ) :
    X + (Ginv + Pi) *ᵥ σ = 0 ↔ Sum.elim X σ = kerAnchorCotangentGraphOpen Ginv Pi σ := by
  constructor
  · intro h
    rw [kerAnchorCotangentGraphOpen_def, eq_neg_of_add_eq_zero_left h]
  · intro h
    have hinl : X = kerAnchorCotangentGraphOpen Ginv Pi σ ∘ Sum.inl := by
      ext i; exact congr_fun h (Sum.inl i)
    have hinr : σ = kerAnchorCotangentGraphOpen Ginv Pi σ ∘ Sum.inr := by
      ext i; exact congr_fun h (Sum.inr i)
    rw [hinl, hinr]
    exact kerAnchorCotangentGraphOpen_rightAnchor_eq_zero Ginv Pi σ

end KernelGraphs

/-! ### 2. Closed-string `B`-field gauge symmetry and invariance of `S_{NS}[g, B]` -/

section BFieldGaugeSymmetry

private lemma sum_mul_matrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (k : Fin d) (F : Fin d → ℝ) :
    (∑ m : Fin d, A k m * ∑ r : Fin d, B m r * F r) =
      ∑ r : Fin d, (A * B) k r * F r := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mat_sum_scaled_mat {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (F : Fin d → Fin d → ℝ) (v : Fin d → ℝ) (k : Fin d) :
    (∑ m : Fin d, A k m * ∑ j : Fin d, (c * ∑ s : Fin d, B m s * F s j) * v j) =
      c * ∑ j : Fin d, (∑ s : Fin d, (A * B) k s * F s j) * v j := by
  have h1 : (∑ m : Fin d, A k m * ∑ j : Fin d, (c * ∑ s : Fin d, B m s * F s j) * v j) =
      ∑ m : Fin d, ∑ j : Fin d, c * (A k m * ∑ s : Fin d, B m s * F s j) * v j := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (∑ m : Fin d, c * (A k m * ∑ s : Fin d, B m s * F s j) * v j) =
      c * (∑ m : Fin d, A k m * ∑ s : Fin d, B m s * F s j) * v j := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [h2, sum_mul_matrix_mul, mul_assoc]

private lemma sum_mat_sum_scaled_mat2 {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (F : Fin d → Fin d → ℝ) (v : Fin d → ℝ) (k : Fin d) :
    (∑ m : Fin d, A k m * ∑ j : Fin d,
      (c * ∑ r : Fin d, ∑ s : Fin d, B m r * C r s * F s j) * v j) =
      c * ∑ j : Fin d, (∑ s : Fin d, (A * B * C) k s * F s j) * v j := by
  have hBC (m j : Fin d) :
      (∑ r : Fin d, ∑ s : Fin d, B m r * C r s * F s j) =
        ∑ s : Fin d, (B * C) m s * F s j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hBC]
  rw [sum_mat_sum_scaled_mat, mul_assoc A B C]

private lemma matrix_mul_coordDeriv_inv {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ A y a b) x) (hdet : IsUnit (A x).det)
    (l k j : Fin d) :
    (∑ r : Fin d, A x k r * coordDeriv l (fun y ↦ (A y)⁻¹ r j) x) =
      -∑ r : Fin d, coordDeriv l (fun y ↦ A y k r) x * (A x)⁻¹ r j := by
  let DA : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ coordDeriv l (fun y ↦ A y a b) x
  let Dinv : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ coordDeriv l (fun y ↦ (A y)⁻¹ a b) x
  have hDinv : Dinv = -((A x)⁻¹ * DA * (A x)⁻¹) := coordDeriv_matrix_inv hA hdet l
  have hmul : A x * Dinv = -(DA * (A x)⁻¹) := by
    have h := congrArg (A x * ·) hDinv
    rwa [mul_neg, ← mul_assoc, ← mul_assoc, mul_nonsing_inv (A x) hdet, one_mul] at h
  simpa [DA, Dinv, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply] using
    congr_fun (congr_fun hmul k) j

private lemma coordDeriv_mul_inv_eq_neg_mul_coordDeriv_inv {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ A y a b) x) (hdet : IsUnit (A x).det)
    (l i k : Fin d) :
    (∑ s : Fin d, coordDeriv l (fun y ↦ A y i s) x * (A x)⁻¹ s k) =
      -∑ m : Fin d, A x i m * coordDeriv l (fun y ↦ (A y)⁻¹ m k) x := by
  rw [matrix_mul_coordDeriv_inv hA hdet l i k, neg_neg]

/-- Derivation of the closed-string `B`-field gauge generator `∂_l (g ϱ)_k` from the
`Sum.inl`-`Sum.inl` block of `qExactGenerator` evaluated on `kerAnchorTangentGraph g B ϱ` and
lowered by `g`. -/
theorem bFieldGaugeFromQExact {d : ℕ}
    {g B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ϱ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ g y a b) x)
    (hB_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ B y a b) x)
    (hϱ_cd : ∀ a, ContDiffAt ℝ 1 (fun y ↦ ϱ y a) x)
    (hg_det : IsUnit (g x).det) (hgm_det : IsUnit (g x - B x).det) (l k : Fin d) :
    ∑ m : Fin d, g x k m *
        qExactGenerator (fun y ↦ deformedAnchorMatrix (g y) (B y))
          (frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)))
          (fun y ↦ kerAnchorTangentGraph (g y) (B y) (ϱ y)) x (Sum.inl l) (Sum.inl m) =
      coordDeriv l (fun y ↦ (g y *ᵥ ϱ y) k) x := by
  have hg_df : ∀ a b, DifferentiableAt ℝ (fun y ↦ g y a b) x :=
    fun a b ↦ (hg_cd a b).differentiableAt one_ne_zero
  have hϱ_df : ∀ a, DifferentiableAt ℝ (fun y ↦ ϱ y a) x :=
    fun a ↦ (hϱ_cd a).differentiableAt one_ne_zero
  have hsub_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ (g y - B y) a b) x :=
    fun a b ↦ (hg_cd a b).sub (hB_cd a b)
  have hq (m : Fin d) :
      qExactGenerator (fun y ↦ deformedAnchorMatrix (g y) (B y))
          (frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)))
          (fun y ↦ kerAnchorTangentGraph (g y) (B y) (ϱ y)) x (Sum.inl l) (Sum.inl m) =
        coordDeriv l (fun y ↦ ϱ y m) x +
          (∑ j : Fin d, frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
              (Sum.inl m) (Sum.inl j) * ϱ x j) +
          (∑ j : Fin d, frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
              (Sum.inl m) (Sum.inr j) * (-(g x - B x) *ᵥ ϱ x) j) := by
    rw [qExactGenerator_def]
    simp only [deformedAnchorMatrix_def, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, kerAnchorTangentGraph_def,
      Sum.elim_inl, Fintype.sum_sum_type, Sum.elim_inr]
    ring
  simp_rw [hq, mul_add, Finset.sum_add_distrib]
  have hterm1 : (∑ m : Fin d, g x k m * coordDeriv l (fun y ↦ ϱ y m) x) +
      ∑ m : Fin d, coordDeriv l (fun y ↦ g y k m) x * ϱ x m =
      coordDeriv l (fun y ↦ (g y *ᵥ ϱ y) k) x := by
    have hrew : (fun y ↦ (g y *ᵥ ϱ y) k) = fun y ↦ ∑ m : Fin d, g y k m * ϱ y m := rfl
    have hfd : ∀ m ∈ Finset.univ, DifferentiableAt ℝ (fun y ↦ g y k m * ϱ y m) x :=
      fun m _ ↦ (hg_df k m).mul (hϱ_df m)
    rw [hrew, coordDeriv_sum Finset.univ l hfd]
    simp_rw [fun m ↦ coordDeriv_mul l (hg_df k m) (hϱ_df m), Finset.sum_add_distrib]
    ring
  have hblocks := fun m j ↦ frameConnMatrix_deformationFrame_blocks hg_det hgm_det l m j
  have hterm2 :
      (∑ m : Fin d, g x k m * ∑ j : Fin d,
        frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l (Sum.inl m) (Sum.inl j) *
          ϱ x j) =
        (2⁻¹ : ℝ) * ∑ j : Fin d, coordDeriv l (fun y ↦ (g y + B y) k j) x * ϱ x j := by
    have hb1 (m j : Fin d) := (hblocks m j).1
    simp_rw [hb1]
    rw [sum_mat_sum_scaled_mat (g x) (g x)⁻¹ (2⁻¹ : ℝ)
      (fun s j ↦ coordDeriv l (fun y ↦ (g y + B y) s j) x) (ϱ x) k,
      mul_nonsing_inv (g x) hg_det]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hterm3 :
      (∑ m : Fin d, g x k m * ∑ j : Fin d,
        frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l (Sum.inl m) (Sum.inr j) *
          (-(g x - B x) *ᵥ ϱ x) j) =
        (2⁻¹ : ℝ) * ∑ r : Fin d, coordDeriv l (fun y ↦ (g y - B y) k r) x * ϱ x r := by
    have hb2 (m j : Fin d) := (hblocks m j).2.1
    simp_rw [hb2]
    rw [sum_mat_sum_scaled_mat2 (g x) (g x)⁻¹ (g x - B x) (2⁻¹ : ℝ)
      (fun r j ↦ coordDeriv l (fun y ↦ (g y - B y)⁻¹ r j) x) (-(g x - B x) *ᵥ ϱ x) k,
      mul_nonsing_inv (g x) hg_det, one_mul]
    congr 1
    simp_rw [matrix_mul_coordDeriv_inv hsub_cd hgm_det l k, neg_mulVec, Pi.neg_apply, neg_mul_neg]
    calc (∑ j : Fin d, (∑ r : Fin d, coordDeriv l (fun y ↦ (g y - B y) k r) x *
            (g x - B x)⁻¹ r j) * ((g x - B x) *ᵥ ϱ x) j)
        = ∑ r : Fin d, coordDeriv l (fun y ↦ (g y - B y) k r) x *
            ∑ j : Fin d, (g x - B x)⁻¹ r j * ((g x - B x) *ᵥ ϱ x) j := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ r : Fin d, coordDeriv l (fun y ↦ (g y - B y) k r) x * ϱ x r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          change ((g x - B x)⁻¹ *ᵥ ((g x - B x) *ᵥ ϱ x)) r = ϱ x r
          rw [mulVec_mulVec, nonsing_inv_mul (g x - B x) hgm_det, one_mulVec]
  have hsum23 :
      (2⁻¹ : ℝ) * ∑ j : Fin d, coordDeriv l (fun y ↦ (g y + B y) k j) x * ϱ x j +
        (2⁻¹ : ℝ) * ∑ r : Fin d, coordDeriv l (fun y ↦ (g y - B y) k r) x * ϱ x r =
        ∑ m : Fin d, coordDeriv l (fun y ↦ g y k m) x * ϱ x m := by
    have hadd_sub (m : Fin d) :
        coordDeriv l (fun y ↦ (g y + B y) k m) x + coordDeriv l (fun y ↦ (g y - B y) k m) x =
          2 * coordDeriv l (fun y ↦ g y k m) x := by
      have hg_d := (hg_cd k m).differentiableAt one_ne_zero
      have hB_d := (hB_cd k m).differentiableAt one_ne_zero
      have hp : (fun y ↦ (g y + B y) k m) = fun y ↦ g y k m + B y k m := rfl
      have hm : (fun y ↦ (g y - B y) k m) = fun y ↦ g y k m - B y k m := rfl
      rw [hp, hm, coordDeriv_add l hg_d hB_d, coordDeriv_sub l hg_d hB_d]
      ring
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← add_mul, hadd_sub m]
    ring
  rw [hterm2, hterm3, add_assoc, hsum23, hterm1]

/-- Coordinate exact 2-form `(dλ)_{ij} = ∂_i λ_j - ∂_j λ_i` associated with a 1-form `λ`. -/
def exactTwoFormCoord {d : ℕ} (lam : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ coordDeriv i (fun y ↦ lam y j) x - coordDeriv j (fun y ↦ lam y i) x

/-- Unapplied definitional unfolding of `exactTwoFormCoord`. -/
theorem exactTwoFormCoord_def {d : ℕ} (lam : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    exactTwoFormCoord lam x =
      Matrix.of fun i j ↦ coordDeriv i (fun y ↦ lam y j) x - coordDeriv j (fun y ↦ lam y i) x :=
  by rfl

/-- Entrywise evaluation of `exactTwoFormCoord`. -/
@[simp]
theorem exactTwoFormCoord_apply {d : ℕ} (lam : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    exactTwoFormCoord lam x i j =
      coordDeriv i (fun y ↦ lam y j) x - coordDeriv j (fun y ↦ lam y i) x := by rfl

/-- Skew-symmetry `(exactTwoFormCoord lam x)ᵀ = -exactTwoFormCoord lam x`. -/
theorem exactTwoFormCoord_transpose {d : ℕ} (lam : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (exactTwoFormCoord lam x)ᵀ = -exactTwoFormCoord lam x := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, exactTwoFormCoord_apply]
  ring

/-- Antisymmetrization of the `B`-field `Q`-exact generator equals `exactTwoFormCoord (g *ᵥ ϱ)`.
-/
theorem bFieldGaugeFromQExact_skew_eq_exactTwoForm {d : ℕ}
    {g B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ϱ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ g y a b) x)
    (hB_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ B y a b) x)
    (hϱ_cd : ∀ a, ContDiffAt ℝ 1 (fun y ↦ ϱ y a) x)
    (hg_det : IsUnit (g x).det) (hgm_det : IsUnit (g x - B x).det) (l k : Fin d) :
    (∑ m : Fin d, g x k m *
        qExactGenerator (fun y ↦ deformedAnchorMatrix (g y) (B y))
          (frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)))
          (fun y ↦ kerAnchorTangentGraph (g y) (B y) (ϱ y)) x (Sum.inl l) (Sum.inl m)) -
      (∑ m : Fin d, g x l m *
        qExactGenerator (fun y ↦ deformedAnchorMatrix (g y) (B y))
          (frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)))
          (fun y ↦ kerAnchorTangentGraph (g y) (B y) (ϱ y)) x (Sum.inl k) (Sum.inl m)) =
      exactTwoFormCoord (fun y i ↦ (g y *ᵥ ϱ y) i) x l k := by
  rw [bFieldGaugeFromQExact hg_cd hB_cd hϱ_cd hg_det hgm_det l k,
    bFieldGaugeFromQExact hg_cd hB_cd hϱ_cd hg_det hgm_det k l, exactTwoFormCoord_apply]

/-- Gauge invariance of coordinate `H`-flux under `B ↦ B + exactTwoFormCoord lam` for `C²`
1-forms `lam`. -/
theorem hFluxCoord_add_exactTwoForm {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hB_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ B y a b) x)
    (hlam_cd : ∀ a, ContDiffAt ℝ 2 (fun y ↦ lam y a) x) (i j k : Fin d) :
    hFluxCoord (fun y ↦ B y + exactTwoFormCoord lam y) x i j k = hFluxCoord B x i j k := by
  have hd_lam : ∀ a b, DifferentiableAt ℝ (coordDeriv a (fun z ↦ lam z b)) x :=
    fun a b ↦ (contDiffAt_coordDeriv (n := 1) (hlam_cd b) a).differentiableAt one_ne_zero
  have hd_ex : ∀ a b, DifferentiableAt ℝ (fun y ↦ exactTwoFormCoord lam y a b) x :=
    fun a b ↦ (hd_lam a b).sub (hd_lam b a)
  have hstep (p q r : Fin d) :
      coordDeriv p (fun y ↦ (B y + exactTwoFormCoord lam y) q r) x =
        coordDeriv p (fun y ↦ B y q r) x +
          (coordDeriv p (coordDeriv q (fun z ↦ lam z r)) x -
            coordDeriv p (coordDeriv r (fun z ↦ lam z q)) x) := by
    have hsum : (fun y ↦ (B y + exactTwoFormCoord lam y) q r) =
        fun y ↦ B y q r + exactTwoFormCoord lam y q r := rfl
    rw [hsum, coordDeriv_add p (hB_diff q r) (hd_ex q r)]
    congr 1
    have hex : (fun y ↦ exactTwoFormCoord lam y q r) =
        fun y ↦ coordDeriv q (fun z ↦ lam z r) y - coordDeriv r (fun z ↦ lam z q) y := rfl
    rw [hex, coordDeriv_sub p (hd_lam q r) (hd_lam r q)]
  rw [hFluxCoord_def, hFluxCoord_def, hstep i j k, hstep j k i, hstep k i j,
    coordDeriv_comm (hlam_cd k) i j, coordDeriv_comm (hlam_cd j) i k,
    coordDeriv_comm (hlam_cd i) j k]
  ring

section GlobalNSNSGaugeInvariance

variable {E Hm M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Hm] {I : ModelWithCorners ℝ E Hm} [TopologicalSpace M] [ChartedSpace Hm M]
  [IsManifold I ∞ M]

/-- Invariance `d(B + dλ) = dB` of the global 3-form `H`-flux under exact `B`-field gauge
transformations on any smooth manifold. -/
theorem mextDeriv_add_mextDeriv_one (B : SmoothForm I M ℝ 2) (lam : SmoothForm I M ℝ 1) :
    mextDerivₗ I 2 (B + mextDerivₗ I 1 lam) = mextDerivₗ I 2 B := by
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 lam) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) lam
  rw [map_add, hd2, add_zero]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]

/-- Global `B`-field gauge invariance of the NS-NS gravitational action `S_{NS}[g, B]`: on any
compact boundaryless Riemannian manifold, shifting `B ↦ B + dλ` leaves
`∫ nsRicciContraction B dV` unchanged. -/
theorem integral_nsRicciContraction_add_exteriorDeriv
    (B : SmoothForm I M ℝ 2) (lam : SmoothForm I M ℝ 1) :
    ∫ x, nsRicciContraction (B + mextDerivₗ I 1 lam) x ∂riemannianVolume I M =
      ∫ x, nsRicciContraction B x ∂riemannianVolume I M := by
  rw [integral_nsRicciContraction_eq (B + mextDerivₗ I 1 lam),
    integral_nsRicciContraction_eq B, mextDeriv_add_mextDeriv_one]

end GlobalNSNSGaugeInvariance

end BFieldGaugeSymmetry

/-! ### 3. Open-string `Π`-field gauge transformation -/

section OpenBivectorGaugeTransformation

variable {d : ℕ}

/-- Un-antisymmetrized open-string bivector gauge variation `δΠ^{jk}` generated by a 1-form `ς`
on a background `(G⁻¹, Π)`. -/
def openBivectorGaugeVar
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) : ℝ :=
  (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x + Pi x) j l *
    ((∑ i : Fin d, ς x i * coordDeriv l (fun y ↦ (Ginv y + Pi y) i k) x) -
      (∑ i : Fin d, ∑ m : Fin d, ((Ginv x + Pi x) *ᵥ ς x) i * (Ginv x - Pi x)⁻¹ i m *
        coordDeriv l (fun y ↦ (Ginv y - Pi y) m k) x) +
      2 * ∑ m : Fin d, Ginv x k m * coordDeriv l (fun y ↦ ς y m) x)

/-- Unapplied definitional unfolding of `openBivectorGaugeVar`. -/
theorem openBivectorGaugeVar_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    openBivectorGaugeVar Ginv Pi ς x j k =
      (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x + Pi x) j l *
        ((∑ i : Fin d, ς x i * coordDeriv l (fun y ↦ (Ginv y + Pi y) i k) x) -
          (∑ i : Fin d, ∑ m : Fin d, ((Ginv x + Pi x) *ᵥ ς x) i * (Ginv x - Pi x)⁻¹ i m *
            coordDeriv l (fun y ↦ (Ginv y - Pi y) m k) x) +
          2 * ∑ m : Fin d, Ginv x k m * coordDeriv l (fun y ↦ ς y m) x) := by rfl

/-- Antisymmetrized open-string bivector gauge variation
`δΠ_skew^{jk} = 1/2 (δΠ^{jk} - δΠ^{kj})`. -/
def openBivectorGaugeVarSkew
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ (2⁻¹ : ℝ) *
    (openBivectorGaugeVar Ginv Pi ς x j k - openBivectorGaugeVar Ginv Pi ς x k j)

/-- Unapplied definitional unfolding of `openBivectorGaugeVarSkew`. -/
theorem openBivectorGaugeVarSkew_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    openBivectorGaugeVarSkew Ginv Pi ς x =
      Matrix.of fun j k ↦ (2⁻¹ : ℝ) *
        (openBivectorGaugeVar Ginv Pi ς x j k - openBivectorGaugeVar Ginv Pi ς x k j) := by
  rfl

/-- Entrywise evaluation of `openBivectorGaugeVarSkew`. -/
@[simp]
theorem openBivectorGaugeVarSkew_apply
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    openBivectorGaugeVarSkew Ginv Pi ς x j k =
      (2⁻¹ : ℝ) *
        (openBivectorGaugeVar Ginv Pi ς x j k - openBivectorGaugeVar Ginv Pi ς x k j) := by
  rfl

/-- Skew-symmetry `(openBivectorGaugeVarSkew Ginv Pi ς x)ᵀ = -openBivectorGaugeVarSkew Ginv Pi ς x`.
-/
theorem openBivectorGaugeVarSkew_transpose
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (openBivectorGaugeVarSkew Ginv Pi ς x)ᵀ = -openBivectorGaugeVarSkew Ginv Pi ς x := by
  ext j k
  simp only [transpose_apply, Matrix.neg_apply, openBivectorGaugeVarSkew_apply]
  ring

/-- Core open-string gauge variation theorem: raising the second index of the
`(Sum.inr j, Sum.inr m)` block of `qExactGenerator` evaluated on
`kerAnchorCotangentGraphOpen (openMetricInv g B) (openBivector g B) ς` via `G⁻¹` reproduces
`openBivectorGaugeVar (openMetricInv g B) (openBivector g B) ς x j k`. -/
theorem openBivectorGaugeVar_eq_qExactGenerator
    {g B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg_symm : ∀ y, (g y).IsSymm) (hB_skew : ∀ y, (B y)ᵀ = -B y)
    (hg_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ g y a b) x)
    (hB_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ B y a b) x)
    (hg_det : IsUnit (g x).det)
    (hgp_det : IsUnit (g x + B x).det) (hgm_det : IsUnit (g x - B x).det) (j k : Fin d) :
    let Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun y ↦ openMetricInv (g y) (B y)
    let Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun y ↦ openBivector (g y) (B y)
    ∑ m : Fin d, Ginv x k m *
        qExactGenerator (fun y ↦ deformedAnchorMatrix (g y) (B y))
          (frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)))
          (fun y ↦ kerAnchorCotangentGraphOpen (Ginv y) (Pi y) (ς y)) x
          (Sum.inr j) (Sum.inr m) =
      openBivectorGaugeVar Ginv Pi ς x j k := by
  intro Ginv Pi
  have hadd_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ (g y + B y) a b) x :=
    fun a b ↦ (hg_cd a b).add (hB_cd a b)
  have hsub_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ (g y - B y) a b) x :=
    fun a b ↦ (hg_cd a b).sub (hB_cd a b)
  have hgp_ev : ∀ᶠ y in 𝓝 x, IsUnit (g y + B y).det :=
    ((contDiffAt_matrix_det hadd_cd).continuousAt.eventually_ne hgp_det.ne_zero).mono
      fun _ h ↦ h.isUnit
  have hGPi_at : (g x + B x)⁻¹ = Ginv x + Pi x :=
    add_inv_eq_openMetricInv_add_openBivector (hg_symm x) (hB_skew x) hgp_det
  have hGsubPi_at : (g x - B x)⁻¹ = Ginv x - Pi x :=
    sub_inv_eq_openMetricInv_sub_openBivector hgp_det
  have hGsubPi_inv : (Ginv x - Pi x)⁻¹ = g x - B x := by
    rw [← hGsubPi_at]
    exact inv_eq_left_inv (mul_nonsing_inv (g x - B x) hgm_det)
  have hGinv_sub_ev (a b : Fin d) :
      (fun y ↦ (g y - B y)⁻¹ a b) =ᶠ[𝓝 x] fun y ↦ (Ginv y - Pi y) a b := by
    filter_upwards [hgp_ev] with y hy
    rw [sub_inv_eq_openMetricInv_sub_openBivector hy]
  have hGinv_add_ev (a b : Fin d) :
      (fun y ↦ (g y - B y)⁻¹ a b) =ᶠ[𝓝 x] fun y ↦ (Ginv y + Pi y) b a := by
    filter_upwards [hgp_ev] with y hy
    rw [sub_inv_eq_openMetricInv_sub_openBivector hy]
    have hGs := (isSymm_openMetricInv (hg_symm y) (hB_skew y)).apply b a
    have hPs := congr_fun (congr_fun (transpose_openBivector (hg_symm y) (hB_skew y)) b) a
    rw [transpose_apply, Matrix.neg_apply] at hPs
    dsimp only [Ginv, Pi]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    linarith
  have hq (m : Fin d) :
      qExactGenerator (fun y ↦ deformedAnchorMatrix (g y) (B y))
          (frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)))
          (fun y ↦ kerAnchorCotangentGraphOpen (Ginv y) (Pi y) (ς y)) x
          (Sum.inr j) (Sum.inr m) =
        ∑ l : Fin d, (Ginv x + Pi x) j l *
          (coordDeriv l (fun y ↦ ς y m) x +
            (∑ i : Fin d, frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
                (Sum.inr m) (Sum.inl i) * (-((Ginv x + Pi x) *ᵥ ς x) i)) +
            (∑ i : Fin d, frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
                (Sum.inr m) (Sum.inr i) * ς x i)) := by
    rw [qExactGenerator_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hρ : deformedAnchorMatrix (g x) (B x) (Sum.inr j) l = (Ginv x + Pi x) j l := by
      simp only [deformedAnchorMatrix_def, Matrix.of_apply]
      exact congr_fun (congr_fun hGPi_at j) l
    rw [hρ]
    congr 1
    have hfn : (fun y ↦ kerAnchorCotangentGraphOpen (Ginv y) (Pi y) (ς y) (Sum.inr m)) =
        fun y ↦ ς y m := rfl
    rw [hfn, Fintype.sum_sum_type]
    simp only [kerAnchorCotangentGraphOpen_inl, kerAnchorCotangentGraphOpen_inr]
    ring
  simp_rw [hq, Finset.mul_sum]
  rw [Finset.sum_comm, openBivectorGaugeVar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hblocks := fun m i ↦ frameConnMatrix_deformationFrame_blocks hg_det hgm_det l m i
  have hsum_m :
      (∑ m : Fin d, Ginv x k m * ((Ginv x + Pi x) j l *
        (coordDeriv l (fun y ↦ ς y m) x +
          (∑ i : Fin d, frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
              (Sum.inr m) (Sum.inl i) * -((Ginv x + Pi x) *ᵥ ς x) i) +
          (∑ i : Fin d, frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
              (Sum.inr m) (Sum.inr i) * ς x i)))) =
        (Ginv x + Pi x) j l *
          ((∑ m : Fin d, Ginv x k m * coordDeriv l (fun y ↦ ς y m) x) +
            (∑ m : Fin d, Ginv x k m * ∑ i : Fin d,
              frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
                (Sum.inr m) (Sum.inl i) * -((Ginv x + Pi x) *ᵥ ς x) i) +
            (∑ m : Fin d, Ginv x k m * ∑ i : Fin d,
              frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
                (Sum.inr m) (Sum.inr i) * ς x i)) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htermB :
      (∑ m : Fin d, Ginv x k m * ∑ i : Fin d,
        frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
          (Sum.inr m) (Sum.inl i) * -((Ginv x + Pi x) *ᵥ ς x) i) =
        -(2⁻¹ : ℝ) * ∑ i : Fin d, ∑ m : Fin d,
          ((Ginv x + Pi x) *ᵥ ς x) i * (Ginv x - Pi x)⁻¹ i m *
            coordDeriv l (fun y ↦ (Ginv y - Pi y) m k) x := by
    have hb3 (m i : Fin d) := (hblocks m i).2.2.1
    simp_rw [hb3]
    rw [sum_mat_sum_scaled_mat2 (Ginv x) (g x - B x) (g x)⁻¹ (-(2⁻¹ : ℝ))
      (fun s i ↦ coordDeriv l (fun y ↦ (g y + B y) s i) x)
      (fun i ↦ -((Ginv x + Pi x) *ᵥ ς x) i) k]
    have hprod : Ginv x * (g x - B x) * (g x)⁻¹ = Ginv x + Pi x := by
      rw [show Ginv x = openMetricInv (g x) (B x) from rfl,
        openMetricInv_mul_sub_mul_inv hg_det hgm_det, hGPi_at]
    rw [hprod]
    have htr : ∀ i s : Fin d,
        (Ginv x + Pi x) k s * coordDeriv l (fun y ↦ (g y + B y) s i) x =
          coordDeriv l (fun y ↦ (g y - B y) i s) x * (g x - B x)⁻¹ s k := fun i s ↦ by
      have hfn : (fun y ↦ (g y + B y) s i) = fun y ↦ (g y - B y) i s := funext fun y ↦ by
        have h1' := (hg_symm y).apply s i
        have h2' := congr_fun (congr_fun (hB_skew y) s) i
        rw [transpose_apply, Matrix.neg_apply] at h2'
        simp only [Matrix.add_apply, Matrix.sub_apply]
        linarith
      have hent : (Ginv x + Pi x) k s = (g x - B x)⁻¹ s k := by
        rw [← hGPi_at]
        exact congr_fun (congr_fun (add_inv_eq_transpose_sub_inv (hg_symm x) (hB_skew x)) s) k
      rw [hfn, hent, mul_comm]
    have hmat (i : Fin d) :
        (∑ s : Fin d, coordDeriv l (fun y ↦ (g y - B y) i s) x * (g x - B x)⁻¹ s k) =
          -∑ m : Fin d, (Ginv x - Pi x)⁻¹ i m * coordDeriv l (fun y ↦ (Ginv y - Pi y) m k) x := by
      rw [coordDeriv_mul_inv_eq_neg_mul_coordDeriv_inv hsub_cd hgm_det l i k, hGsubPi_inv]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [coordDeriv_def, (hGinv_sub_ev m k).fderiv_eq, coordDeriv_def]
    simp_rw [htr, hmat, neg_mul_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have htermC :
      (∑ m : Fin d, Ginv x k m * ∑ i : Fin d,
        frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x l
          (Sum.inr m) (Sum.inr i) * ς x i) =
        (2⁻¹ : ℝ) * ∑ i : Fin d, ς x i * coordDeriv l (fun y ↦ (Ginv y + Pi y) i k) x := by
    have hb4 (m i : Fin d) := (hblocks m i).2.2.2
    simp_rw [hb4]
    rw [sum_mat_sum_scaled_mat (Ginv x) (openMetric (g x) (B x)) (2⁻¹ : ℝ)
      (fun r i ↦ coordDeriv l (fun y ↦ (g y - B y)⁻¹ r i) x) (ς x) k]
    have hGM : Ginv x * openMetric (g x) (B x) = 1 :=
      openMetricInv_mul_openMetric hg_det hgp_det hgm_det
    rw [hGM]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, coordDeriv_def, (hGinv_add_ev k i).fderiv_eq, coordDeriv_def]
  rw [hsum_m, htermB, htermC]
  ring

/-- Constant-background specialization of `openBivectorGaugeVar`: when `Ginv` and `Pi` are
constant, `δΠ^{jk}` simplifies to `∑ l m, (Ginv₀ + Pi₀)^{jl} Ginv₀^{km} ∂_l ς_m`. -/
theorem openBivectorGaugeVar_const_bg (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    openBivectorGaugeVar (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς x j k =
      ∑ l : Fin d, ∑ m : Fin d, (Ginv₀ + Pi₀) j l * Ginv₀ k m * coordDeriv l (fun y ↦ ς y m) x := by
  rw [openBivectorGaugeVar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [coordDeriv_const, mul_zero, Finset.sum_const_zero, sub_self, zero_add]
  have h2 : (2⁻¹ : ℝ) * ((Ginv₀ + Pi₀) j l *
      (2 * ∑ m : Fin d, Ginv₀ k m * coordDeriv l (fun y ↦ ς y m) x)) =
      (Ginv₀ + Pi₀) j l * ∑ m : Fin d, Ginv₀ k m * coordDeriv l (fun y ↦ ς y m) x := by ring
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant-background specialization of `openBivectorGaugeVarSkew`. -/
theorem openBivectorGaugeVarSkew_const_bg (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς x j k =
      (2⁻¹ : ℝ) * ∑ l : Fin d, ∑ m : Fin d,
        ((Ginv₀ + Pi₀) j l * Ginv₀ k m - (Ginv₀ + Pi₀) k l * Ginv₀ j m) *
          coordDeriv l (fun y ↦ ς y m) x := by
  rw [openBivectorGaugeVarSkew_apply, openBivectorGaugeVar_const_bg, openBivectorGaugeVar_const_bg,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

end OpenBivectorGaugeTransformation

/-! ### 4. Non-Hamiltonian `Q̌`-closedness of `Υ` -/

section NonHamiltonianQCheck

variable {d : ℕ}

/-- Action of the non-Hamiltonian odd vector field
`Q̌ = p_i ∂/∂χ_i + A^{ji} p_i ∂/∂θ^j` on a degree-1 linear function `vχ_i χ_i + vθ^j θ^j`. -/
def nonHamiltonianQCheckLinear (A : Matrix (Fin d) (Fin d) ℝ)
    (p vχ vθ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, p i * vχ i + ∑ j : Fin d, ∑ i : Fin d, A j i * p i * vθ j

/-- Unapplied definitional unfolding of `nonHamiltonianQCheckLinear`. -/
theorem nonHamiltonianQCheckLinear_def (A : Matrix (Fin d) (Fin d) ℝ)
    (p vχ vθ : Fin d → ℝ) :
    nonHamiltonianQCheckLinear A p vχ vθ =
      ∑ i : Fin d, p i * vχ i + ∑ j : Fin d, ∑ i : Fin d, A j i * p i * vθ j := by rfl

/-- Exact `Q̌`-closedness `Q̌(Υ) = 0` of `Υ = ς_i (-A^{ij} χ_j + θ^i)`. -/
theorem nonHamiltonianQCheck_kerAnchor_eq_zero (A : Matrix (Fin d) (Fin d) ℝ)
    (p ς : Fin d → ℝ) :
    nonHamiltonianQCheckLinear A p (fun j ↦ -∑ i : Fin d, ς i * A i j) ς = 0 := by
  rw [nonHamiltonianQCheckLinear_def]
  simp_rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ A j i * p i * ς j)]
  have hmatch : (∑ i : Fin d, ∑ j : Fin d, A j i * p i * ς j) =
      ∑ j : Fin d, ∑ i : Fin d, p j * (ς i * A i j) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmatch, neg_add_cancel]

/-- Exact `Q̌`-closedness of the cotangent anchor kernel parametrization
`kerAnchorCotangentGraph g B ς` for `A = (g + B)⁻¹`. -/
theorem nonHamiltonianQCheck_kerAnchorCotangentGraph_eq_zero {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (p ς : Fin d → ℝ) :
    nonHamiltonianQCheckLinear (g + B)⁻¹ p
      (fun j ↦ kerAnchorCotangentGraph g B ς (Sum.inl j))
      (fun j ↦ kerAnchorCotangentGraph g B ς (Sum.inr j)) = 0 := by
  have htr : (g + B)ᵀ = g - B := by rw [transpose_add, hg.eq, hB, sub_eq_add_neg]
  have hinv_tr : ((g + B)⁻¹)ᵀ = (g - B)⁻¹ := by rw [transpose_nonsing_inv, htr]
  have hinl : (fun j ↦ kerAnchorCotangentGraph g B ς (Sum.inl j)) =
      fun j ↦ -∑ i : Fin d, ς i * (g + B)⁻¹ i j := by
    ext j
    simp only [kerAnchorCotangentGraph_inl, mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hent : (g - B)⁻¹ j i = (g + B)⁻¹ i j := (congr_fun (congr_fun hinv_tr j) i).symm
    rw [hent, mul_comm]
  have hinr : (fun j ↦ kerAnchorCotangentGraph g B ς (Sum.inr j)) = ς := by
    ext j; simp
  rw [hinl, hinr]
  exact nonHamiltonianQCheck_kerAnchor_eq_zero (g + B)⁻¹ p ς

end NonHamiltonianQCheck

/-! ### 5. Fixed-anchor torsion and flux action gauge invariance -/

section FixedAnchorGaugeInvariance

variable {d : ℕ}

/-- Fixed-anchor `R`-flux shift `∑_l (Π₀^{il} ∂_l δΠ^{jk} + cyclic)` on a constant background
`Π₀`. -/
def rFluxFixedAnchorShift (Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (δPi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  ∑ l : Fin d,
    (Pi₀ i l * coordDeriv l (fun y ↦ δPi y j k) x +
      Pi₀ j l * coordDeriv l (fun y ↦ δPi y k i) x +
      Pi₀ k l * coordDeriv l (fun y ↦ δPi y i j) x)

/-- Unapplied definitional unfolding of `rFluxFixedAnchorShift`. -/
theorem rFluxFixedAnchorShift_def (Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (δPi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxFixedAnchorShift Pi₀ δPi x i j k =
      ∑ l : Fin d,
        (Pi₀ i l * coordDeriv l (fun y ↦ δPi y j k) x +
          Pi₀ j l * coordDeriv l (fun y ↦ δPi y k i) x +
          Pi₀ k l * coordDeriv l (fun y ↦ δPi y i j) x) := by rfl

/-- Fixed-anchor raised `Q`-torsion shift `∑_p Ginv₀^{kp} 𝒳^{ij}_p(Ginv₀, δΠ)` on a constant
metric background `Ginv₀`. -/
def qTorsionRaisedShift (Ginv₀ : Matrix (Fin d) (Fin d) ℝ)
    (δPi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  ∑ p : Fin d, Ginv₀ k p * qTorsionPart (fun _ ↦ Ginv₀) δPi x i j p

/-- Unapplied definitional unfolding of `qTorsionRaisedShift`. -/
theorem qTorsionRaisedShift_def (Ginv₀ : Matrix (Fin d) (Fin d) ℝ)
    (δPi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    qTorsionRaisedShift Ginv₀ δPi x i j k =
      ∑ p : Fin d, Ginv₀ k p * qTorsionPart (fun _ ↦ Ginv₀) δPi x i j p := by rfl

/-- Fixed-anchor torsion `T_{fixed}^{ijk} = 2 R_{fixed}^{ijk} + 4 𝒳_{fixed}^{ijk}` on a
constant anchor background `(Ginv₀, Π₀)`. -/
def torsionFixedAnchorShift (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (δPi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  2 * rFluxFixedAnchorShift Pi₀ δPi x i j k + 4 * qTorsionRaisedShift Ginv₀ δPi x i j k

/-- Unapplied definitional unfolding of `torsionFixedAnchorShift`. -/
theorem torsionFixedAnchorShift_def (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (δPi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    torsionFixedAnchorShift Ginv₀ Pi₀ δPi x i j k =
      2 * rFluxFixedAnchorShift Pi₀ δPi x i j k +
        4 * qTorsionRaisedShift Ginv₀ δPi x i j k := by rfl

/-- Fixed-anchor quadratic torsion scalar `T_{fixed}^{ijk} G₀_{ia} G₀_{jb} G₀_{kc} T_{fixed}^{abc}`
for `G₀ = Ginv₀⁻¹`. -/
def fixedAnchorTorsionSq (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (Pi₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
    Ginv₀⁻¹ i a * Ginv₀⁻¹ j b * Ginv₀⁻¹ k c *
      torsionFixedAnchorShift Ginv₀ Pi₀ Pi₁ x i j k *
      torsionFixedAnchorShift Ginv₀ Pi₀ Pi₁ x a b c

/-- Unapplied definitional unfolding of `fixedAnchorTorsionSq`. -/
theorem fixedAnchorTorsionSq_def (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (Pi₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fixedAnchorTorsionSq Ginv₀ Pi₀ Pi₁ x =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        Ginv₀⁻¹ i a * Ginv₀⁻¹ j b * Ginv₀⁻¹ k c *
          torsionFixedAnchorShift Ginv₀ Pi₀ Pi₁ x i j k *
          torsionFixedAnchorShift Ginv₀ Pi₀ Pi₁ x a b c := by rfl

/-- Fixed-anchor open-string flux action density `-1/48 √det G⁻¹ T_{fixed}²` on a constant
background `(Ginv₀, Π₀)`. -/
def fixedAnchorFluxActionDensity (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (Pi₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(48⁻¹ : ℝ) * Real.sqrt Ginv₀.det * fixedAnchorTorsionSq Ginv₀ Pi₀ Pi₁ x

/-- Unapplied definitional unfolding of `fixedAnchorFluxActionDensity`. -/
theorem fixedAnchorFluxActionDensity_def (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    (Pi₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fixedAnchorFluxActionDensity Ginv₀ Pi₀ Pi₁ x =
      -(48⁻¹ : ℝ) * Real.sqrt Ginv₀.det * fixedAnchorTorsionSq Ginv₀ Pi₀ Pi₁ x := by rfl

/-- Anchor-cyclic representation of `torsionFixedAnchorShift` for any skew-symmetric `δPi` and
invertible `Ginv₀`. -/
theorem torsionFixedAnchorShift_eq_anchor_cyclic {Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ}
    {δPi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit Ginv₀.det)
    (hδPi_skew : ∀ y, (δPi y)ᵀ = -δPi y) (i j k : Fin d) :
    torsionFixedAnchorShift Ginv₀ Pi₀ δPi x i j k =
      2 * ∑ m : Fin d,
        ((Ginv₀ + Pi₀) i m * coordDeriv m (fun y ↦ δPi y j k) x +
          (Ginv₀ + Pi₀) j m * coordDeriv m (fun y ↦ δPi y k i) x +
          (Ginv₀ + Pi₀) k m * coordDeriv m (fun y ↦ δPi y i j) x) := by
  have hq_swap (a b c : Fin d) : qFluxCoord δPi x b a c = -qFluxCoord δPi x a b c := by
    have hfn : (fun y ↦ δPi y b a) = fun y ↦ -δPi y a b := funext fun y ↦ by
      simpa [transpose_apply] using congr_fun (congr_fun (hδPi_skew y) a) b
    rw [qFluxCoord_def, qFluxCoord_def, hfn, coordDeriv_neg]
  have hmul_inv_left (a : Fin d) (f : Fin d → ℝ) :
      (∑ p : Fin d, Ginv₀ a p * ∑ l : Fin d, Ginv₀⁻¹ p l * f l) = f a := by
    rw [sum_mul_matrix_mul, mul_nonsing_inv Ginv₀ hdet]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hq_col : 4 * qTorsionRaisedShift Ginv₀ δPi x i j k =
      2 * ∑ m : Fin d,
        (Ginv₀ k m * coordDeriv m (fun y ↦ δPi y i j) x +
          Ginv₀ i m * coordDeriv m (fun y ↦ δPi y j k) x +
          Ginv₀ j m * coordDeriv m (fun y ↦ δPi y k i) x) := by
    rw [qTorsionRaisedShift_def]
    simp_rw [qTorsionPart_def, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ p : Fin d, Ginv₀ k p * ((2⁻¹ : ℝ) * qFluxCoord δPi x i j p)) =
        (2⁻¹ : ℝ) * ∑ m : Fin d, Ginv₀ k m * qFluxCoord δPi x i j m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 :
        (∑ p : Fin d, Ginv₀ k p * ((2⁻¹ : ℝ) * ∑ l : Fin d, Ginv₀⁻¹ p l *
          ∑ m : Fin d, (Ginv₀ i m * qFluxCoord δPi x j l m -
            Ginv₀ j m * qFluxCoord δPi x i l m))) =
          (2⁻¹ : ℝ) * ∑ m : Fin d,
            (Ginv₀ i m * qFluxCoord δPi x j k m - Ginv₀ j m * qFluxCoord δPi x i k m) := by
      simp_rw [mul_left_comm (Ginv₀ k _) (2⁻¹ : ℝ), ← Finset.mul_sum]
      rw [hmul_inv_left k]
    have hcomb (a b : ℝ) : (4 : ℝ) * ((2⁻¹ : ℝ) * a + (2⁻¹ : ℝ) * b) = 2 * (a + b) := by ring
    rw [h1, h2, hcomb, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    refine congrArg ((2 : ℝ) * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [hq_swap k i m, qFluxCoord_def, qFluxCoord_def, qFluxCoord_def]
    ring
  rw [torsionFixedAnchorShift_def, rFluxFixedAnchorShift_def, hq_col, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.add_apply]
  ring

/-- Consistency with `contravariantTorsionCoord`: at a point where `Pi₁ x = 0`,
`contravariantTorsionCoord (fun _ ↦ Ginv₀) (fun y ↦ Pi₀ + Pi₁ y) x` agrees with
`torsionFixedAnchorShift Ginv₀ Pi₀ Pi₁ x`. -/
theorem contravariantTorsionCoord_add_eq_torsionFixedAnchorShift
    (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    {Pi₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi₁_at : Pi₁ x = 0)
    (hPi₁_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi₁ y a b) x) (i j k : Fin d) :
    contravariantTorsionCoord (fun _ ↦ Ginv₀) (fun y ↦ Pi₀ + Pi₁ y) x i j k =
      torsionFixedAnchorShift Ginv₀ Pi₀ Pi₁ x i j k := by
  have hd (l a b : Fin d) :
      coordDeriv l (fun y ↦ (Pi₀ + Pi₁ y) a b) x = coordDeriv l (fun y ↦ Pi₁ y a b) x := by
    have hsum : (fun y ↦ (Pi₀ + Pi₁ y) a b) = fun y ↦ Pi₀ a b + Pi₁ y a b := rfl
    rw [hsum, coordDeriv_add l (differentiableAt_const _) (hPi₁_diff a b), coordDeriv_const,
      zero_add]
  have hPi_x (a b : Fin d) : (Pi₀ + Pi₁ x) a b = Pi₀ a b := by
    simp [hPi₁_at]
  rw [contravariantTorsionCoord_def, torsionFixedAnchorShift_def, rFluxCoord_def,
    rFluxFixedAnchorShift_def, qTorsionRaisedShift_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hPi_x, hPi_x, hPi_x, hd l j k, hd l k i, hd l i j]
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    simp only [qTorsionPart_def, qFluxCoord_def, hd]

/-- Vanishing `torsionFixedAnchorShift Ginv₀ Pi₀ δPi x i j k = 0` for the open-string gauge
variation `δPi = openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς`. -/
theorem torsionFixedAnchorShift_gauge_eq_zero
    {Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ}
    {ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit Ginv₀.det)
    (hς_cd : ∀ a, ContDiffAt ℝ 2 (fun y ↦ ς y a) x) (i j k : Fin d) :
    torsionFixedAnchorShift Ginv₀ Pi₀
        (openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς) x i j k = 0 := by
  let A := Ginv₀ + Pi₀
  let δPi := openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς
  have hδPi_skew : ∀ y, (δPi y)ᵀ = -δPi y :=
    openBivectorGaugeVarSkew_transpose (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς
  have hd_ς_df (l r : Fin d) : DifferentiableAt ℝ (coordDeriv l (fun z ↦ ς z r)) x :=
    (contDiffAt_coordDeriv (n := 1) (hς_cd r) l).differentiableAt one_ne_zero
  have hd_δPi (m a b : Fin d) :
      coordDeriv m (fun y ↦ δPi y a b) x =
        (2⁻¹ : ℝ) * ∑ l : Fin d, ∑ r : Fin d,
          (A a l * Ginv₀ b r - A b l * Ginv₀ a r) *
            coordDeriv m (coordDeriv l (fun z ↦ ς z r)) x := by
    have hrew : (fun y ↦ δPi y a b) =
        fun y ↦ (2⁻¹ : ℝ) * ∑ l : Fin d, ∑ r : Fin d,
          (A a l * Ginv₀ b r - A b l * Ginv₀ a r) * coordDeriv l (fun z ↦ ς z r) y := by
      ext y
      exact openBivectorGaugeVarSkew_const_bg Ginv₀ Pi₀ ς y a b
    have hfd_in (l r : Fin d) : DifferentiableAt ℝ (fun y ↦
        (A a l * Ginv₀ b r - A b l * Ginv₀ a r) * coordDeriv l (fun z ↦ ς z r) y) x :=
      (differentiableAt_const _).mul (hd_ς_df l r)
    have hfd_out (l : Fin d) : DifferentiableAt ℝ (fun y ↦ ∑ r : Fin d,
        (A a l * Ginv₀ b r - A b l * Ginv₀ a r) * coordDeriv l (fun z ↦ ς z r) y) x :=
      diff_sum Finset.univ fun r _ ↦ hfd_in l r
    have hfd_sum : DifferentiableAt ℝ (fun y ↦ ∑ l : Fin d, ∑ r : Fin d,
        (A a l * Ginv₀ b r - A b l * Ginv₀ a r) * coordDeriv l (fun z ↦ ς z r) y) x :=
      diff_sum Finset.univ fun l _ ↦ hfd_out l
    rw [hrew]
    have hsmul := coordDeriv_const_smul m (2⁻¹ : ℝ) hfd_sum
    simp only [smul_eq_mul] at hsmul
    rw [hsmul, coordDeriv_sum Finset.univ m fun l _ ↦ hfd_out l]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coordDeriv_sum Finset.univ m fun r _ ↦ hfd_in l r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcs := coordDeriv_const_smul m (A a l * Ginv₀ b r - A b l * Ginv₀ a r) (hd_ς_df l r)
    simpa [smul_eq_mul] using hcs
  let S (a b c r : Fin d) : ℝ := ∑ m : Fin d, ∑ l : Fin d,
    A a m * A b l * Ginv₀ c r * coordDeriv m (coordDeriv l (fun z ↦ ς z r)) x
  have hpair (a b c : Fin d) :
      (∑ m : Fin d, A a m * coordDeriv m (fun y ↦ δPi y b c) x) =
        (2⁻¹ : ℝ) * ∑ r : Fin d, (S a b c r - S a c b r) := by
    simp_rw [hd_δPi, S, ← Finset.sum_sub_distrib]
    trans ∑ m : Fin d, ∑ r : Fin d, ∑ l : Fin d, (2⁻¹ : ℝ) *
      (A a m * A b l * Ginv₀ c r * coordDeriv m (coordDeriv l (fun z ↦ ς z r)) x -
        A a m * A c l * Ginv₀ b r * coordDeriv m (coordDeriv l (fun z ↦ ς z r)) x)
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    · rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have hcomm_sum (a b c r : Fin d) : S a b c r = S b a c r := by
    dsimp only [S]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coordDeriv_comm (hς_cd r) l m]; ring
  rw [torsionFixedAnchorShift_eq_anchor_cyclic hdet hδPi_skew i j k]
  simp_rw [Finset.sum_add_distrib]
  rw [hpair i j k, hpair j k i, hpair k i j, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hzero : (∑ r : Fin d,
      ((S i j k r - S i k j r) + (S j k i r - S j i k r) + (S k i j r - S k j i r))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [hcomm_sum i j k r, hcomm_sum j k i r, hcomm_sum k i j r]; ring
  rw [hzero, mul_zero, mul_zero]

private lemma openBivectorGaugeVarSkew_const_bg_diffAt
    (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    {ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hς_cd : ∀ a, ContDiffAt ℝ 2 (fun y ↦ ς y a) x)
    (a b : Fin d) :
    DifferentiableAt ℝ
      (fun y ↦ openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς y a b) x := by
  have hrew : (fun y ↦ openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς y a b) =
      fun y ↦ (2⁻¹ : ℝ) * ∑ l : Fin d, ∑ m : Fin d,
        ((Ginv₀ + Pi₀) a l * Ginv₀ b m - (Ginv₀ + Pi₀) b l * Ginv₀ a m) *
          coordDeriv l (fun z ↦ ς z m) y :=
    funext fun y ↦ openBivectorGaugeVarSkew_const_bg Ginv₀ Pi₀ ς y a b
  rw [hrew]
  refine (differentiableAt_const _).mul (diff_sum Finset.univ fun l _ ↦
    diff_sum Finset.univ fun m _ ↦ (differentiableAt_const _).mul ?_)
  exact (contDiffAt_coordDeriv (n := 1) (hς_cd m) l).differentiableAt one_ne_zero

private lemma torsionFixedAnchorShift_add
    (Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ)
    {Pi₁ Pi₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hPi₁ : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi₁ y a b) x)
    (hPi₂ : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi₂ y a b) x) (i j k : Fin d) :
    torsionFixedAnchorShift Ginv₀ Pi₀ (fun y ↦ Pi₁ y + Pi₂ y) x i j k =
      torsionFixedAnchorShift Ginv₀ Pi₀ Pi₁ x i j k +
        torsionFixedAnchorShift Ginv₀ Pi₀ Pi₂ x i j k := by
  have hd (l a b : Fin d) : coordDeriv l (fun y ↦ (Pi₁ y + Pi₂ y) a b) x =
      coordDeriv l (fun y ↦ Pi₁ y a b) x + coordDeriv l (fun y ↦ Pi₂ y a b) x := by
    have hsum : (fun y ↦ (Pi₁ y + Pi₂ y) a b) = fun y ↦ Pi₁ y a b + Pi₂ y a b := rfl
    rw [hsum, coordDeriv_add l (hPi₁ a b) (hPi₂ a b)]
  have hr : rFluxFixedAnchorShift Pi₀ (fun y ↦ Pi₁ y + Pi₂ y) x i j k =
      rFluxFixedAnchorShift Pi₀ Pi₁ x i j k + rFluxFixedAnchorShift Pi₀ Pi₂ x i j k := by
    simp only [rFluxFixedAnchorShift_def, hd, mul_add, Finset.sum_add_distrib]
    ring
  have hq : qTorsionRaisedShift Ginv₀ (fun y ↦ Pi₁ y + Pi₂ y) x i j k =
      qTorsionRaisedShift Ginv₀ Pi₁ x i j k + qTorsionRaisedShift Ginv₀ Pi₂ x i j k := by
    simp only [qTorsionRaisedShift_def, qTorsionPart_def, qFluxCoord_def, hd,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hmid : (∑ l : Fin d, Ginv₀⁻¹ p l * ∑ m : Fin d,
        (Ginv₀ i m * (coordDeriv m (fun y ↦ Pi₁ y j l) x + coordDeriv m (fun y ↦ Pi₂ y j l) x) -
          Ginv₀ j m * (coordDeriv m (fun y ↦ Pi₁ y i l) x +
            coordDeriv m (fun y ↦ Pi₂ y i l) x))) =
        (∑ l : Fin d, Ginv₀⁻¹ p l * ∑ m : Fin d,
          (Ginv₀ i m * coordDeriv m (fun y ↦ Pi₁ y j l) x -
            Ginv₀ j m * coordDeriv m (fun y ↦ Pi₁ y i l) x)) +
        (∑ l : Fin d, Ginv₀⁻¹ p l * ∑ m : Fin d,
          (Ginv₀ i m * coordDeriv m (fun y ↦ Pi₂ y j l) x -
            Ginv₀ j m * coordDeriv m (fun y ↦ Pi₂ y i l) x)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmid]; ring
  rw [torsionFixedAnchorShift_def, torsionFixedAnchorShift_def, torsionFixedAnchorShift_def,
    hr, hq]
  ring

/-- Gauge invariance of fixed-anchor torsion `T_{fixed}^{ijk}` under `Π₁ ↦ Π₁ + δΠ`. -/
theorem fixedAnchorTorsion_gauge_invariant
    {Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ}
    {Pi₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit Ginv₀.det)
    (hPi₁ : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi₁ y a b) x)
    (hς_cd : ∀ a, ContDiffAt ℝ 2 (fun y ↦ ς y a) x) (i j k : Fin d) :
    let δPi := openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς
    torsionFixedAnchorShift Ginv₀ Pi₀ (fun y ↦ Pi₁ y + δPi y) x i j k =
      torsionFixedAnchorShift Ginv₀ Pi₀ Pi₁ x i j k := by
  intro δPi
  have hδPi := openBivectorGaugeVarSkew_const_bg_diffAt Ginv₀ Pi₀ hς_cd
  rw [torsionFixedAnchorShift_add Ginv₀ Pi₀ hPi₁ hδPi,
    torsionFixedAnchorShift_gauge_eq_zero hdet hς_cd, add_zero]

/-- Gauge invariance of `-1/48 T_{fixed}²` under `Π₁ ↦ Π₁ + δΠ`. -/
theorem fixedAnchorTorsionSq_gauge_invariant
    {Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ}
    {Pi₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit Ginv₀.det)
    (hPi₁ : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi₁ y a b) x)
    (hς_cd : ∀ a, ContDiffAt ℝ 2 (fun y ↦ ς y a) x) :
    let δPi := openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς;
    -(48⁻¹ : ℝ) * fixedAnchorTorsionSq Ginv₀ Pi₀ (fun y ↦ Pi₁ y + δPi y) x =
      -(48⁻¹ : ℝ) * fixedAnchorTorsionSq Ginv₀ Pi₀ Pi₁ x := by
  intro δPi; congr 1; simp only [fixedAnchorTorsionSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [fixedAnchorTorsion_gauge_invariant hdet hPi₁ hς_cd i j k,
    fixedAnchorTorsion_gauge_invariant hdet hPi₁ hς_cd a b c]

/-- Gauge invariance of the fixed-anchor open-string flux action density `-1/48 √det G⁻¹ T_{fixed}²`
under `Π₁ ↦ Π₁ + δΠ`. -/
theorem fixedAnchorFluxActionDensity_gauge_invariant
    {Ginv₀ Pi₀ : Matrix (Fin d) (Fin d) ℝ}
    {Pi₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit Ginv₀.det)
    (hPi₁ : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi₁ y a b) x)
    (hς_cd : ∀ a, ContDiffAt ℝ 2 (fun y ↦ ς y a) x) :
    let δPi := openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) (fun _ ↦ Pi₀) ς
    fixedAnchorFluxActionDensity Ginv₀ Pi₀ (fun y ↦ Pi₁ y + δPi y) x =
      fixedAnchorFluxActionDensity Ginv₀ Pi₀ Pi₁ x := by
  intro δPi
  have hsq : fixedAnchorTorsionSq Ginv₀ Pi₀ (fun y ↦ Pi₁ y + δPi y) x =
      fixedAnchorTorsionSq Ginv₀ Pi₀ Pi₁ x :=
    mul_left_cancel₀ (by norm_num : (-(48⁻¹ : ℝ)) ≠ 0)
      (fixedAnchorTorsionSq_gauge_invariant (Pi₀ := Pi₀) hdet hPi₁ hς_cd)
  rw [fixedAnchorFluxActionDensity_def, fixedAnchorFluxActionDensity_def, hsq]

end FixedAnchorGaugeInvariance

section NonConstantBackgroundCounterexamples

private abbrev E4G := EuclideanSpace ℝ (Fin 4)

private def ginvNonConst5 (y : E4G) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 + (y 2 + 1) ^ 2, 1, 1, 1]

private def piConst5 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]

private def piNonConst5 (y : E4G) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s : ℝ := 1 + (y 2 + 1) ^ 2
  Matrix.of ![![0, s, 0, 0], ![-s, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]

private def zetaPi5 (y : E4G) (m : Fin 4) : ℝ := if m = 2 then y 0 else 0

private lemma contDiff_coord5 (i : Fin 4) : ContDiff ℝ ∞ (fun y : E4G ↦ y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_sq_nonConst5 : ContDiff ℝ ∞ (fun y : E4G ↦ 1 + (y 2 + 1) ^ 2) :=
  contDiff_const.add (((contDiff_coord5 2).add contDiff_const).pow 2)

private lemma coordDeriv_const_add_mul_sq5 (k c : ℝ) (m : Fin 4) :
    coordDeriv m (fun y : E4G ↦ k + c * (1 + (y 2 + 1) ^ 2)) 0 =
      if m = 2 then 2 * c else 0 := by
  have h2 := (contDiff_coord5 2).differentiable (by simp) (0 : E4G)
  have hlin : DifferentiableAt ℝ (fun z : E4G ↦ z 2 + 1) 0 := h2.fun_add (differentiableAt_const 1)
  have hs := contDiff_sq_nonConst5.differentiable (by simp) (0 : E4G)
  have hds : coordDeriv m (fun z : E4G ↦ 1 + (z 2 + 1) ^ 2) 0 = if m = 2 then 2 else 0 := by
    rw [show (fun z : E4G ↦ 1 + (z 2 + 1) ^ 2) = fun z ↦ 1 + (z 2 + 1) * (z 2 + 1) from
        funext fun z ↦ by ring,
      coordDeriv_add m (differentiableAt_const 1) (hlin.fun_mul hlin), coordDeriv_const, zero_add,
      coordDeriv_mul m hlin hlin, coordDeriv_add m h2 (differentiableAt_const 1), coordDeriv_const,
      add_zero, coordDeriv_coord]
    fin_cases m <;> simp; ring
  rw [coordDeriv_add m (differentiableAt_const k) ((differentiableAt_const c).fun_mul hs),
    coordDeriv_const, zero_add, coordDeriv_mul m (differentiableAt_const c) hs, coordDeriv_const,
    zero_mul, zero_add, hds]
  fin_cases m <;> simp; ring

private lemma block2x2_inv_offdiag {a b c d : ℝ} (hdet : a * d - b * c ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M = Matrix.of ![![a, b, 0, 0], ![c, d, 0, 0], ![0, 0, 1, -1], ![0, 0, 1, 1]])
    {i m : Fin 4} (hi : i = 2 ∨ i = 3) (hm : m = 0 ∨ m = 1) : M⁻¹ i m = 0 := by
  let Δ := a * d - b * c
  have hΔ : Δ ≠ 0 := hdet
  let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![d / Δ, -b / Δ, 0, 0], ![-c / Δ, a / Δ, 0, 0],
    ![0, 0, (2⁻¹ : ℝ), (2⁻¹ : ℝ)], ![0, 0, -(2⁻¹ : ℝ), (2⁻¹ : ℝ)]]
  have h00 : a * (d / Δ) + b * (-c / Δ) = 1 := by field_simp [hΔ]; dsimp only [Δ]; ring
  have h11 : c * (-b / Δ) + d * (a / Δ) = 1 := by field_simp [hΔ]; dsimp only [Δ]; ring
  have h01 : a * (-b / Δ) + b * (a / Δ) = 0 := by ring
  have h10 : c * (d / Δ) + d * (-c / Δ) = 0 := by ring
  have hhalf : (2⁻¹ : ℝ) + (2⁻¹ : ℝ) = 1 := by norm_num
  have hinv : M⁻¹ = N := by
    apply Matrix.inv_eq_right_inv; subst hM; ext r s
    fin_cases r <;> fin_cases s <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_four, h00, h11, h01, h10, hhalf]
  rw [hinv]; rcases hi with rfl | rfl <;> rcases hm with rfl | rfl <;> simp [N]

private lemma openBivectorGaugeVar_zetaPi5 {Ginv Pi : E4G → Matrix (Fin 4) (Fin 4) ℝ}
    (hG2 : ∀ y k, Ginv y k 2 = if k = 2 then 1 else 0)
    (hA2 : ∀ y i, (Ginv y + Pi y) i 2 = if i = 2 then 1 else if i = 3 then -1 else 0)
    (hinv0 : ∀ y (i m : Fin 4), (i = 2 ∨ i = 3) → (m = 0 ∨ m = 1) → (Ginv y - Pi y)⁻¹ i m = 0)
    (hdA2 : ∀ y l k, coordDeriv l (fun z ↦ Ginv z 2 k + Pi z 2 k) y = 0)
    (hdAm23 : ∀ y l m k, (m = 2 ∨ m = 3) → coordDeriv l (fun z ↦ Ginv z m k - Pi z m k) y = 0)
    (y : E4G) (j k : Fin 4) :
    openBivectorGaugeVar Ginv Pi zetaPi5 y j k = if k = 2 then (Ginv y + Pi y) j 0 else 0 := by
  have hdz (l m : Fin 4) :
      coordDeriv l (fun z ↦ zetaPi5 z m) y = if m = 2 ∧ l = 0 then 1 else 0 := by
    fin_cases m <;> fin_cases l <;> simp [zetaPi5, coordDeriv_coord, coordDeriv_const]
  have ht1 (l : Fin 4) :
      (∑ i : Fin 4, zetaPi5 y i * coordDeriv l (fun z ↦ (Ginv z + Pi z) i k) y) = 0 := by
    rw [Fin.sum_univ_four]; simp [zetaPi5, hdA2]
  have ht2 (l : Fin 4) : (∑ i : Fin 4, ∑ m : Fin 4, ((Ginv y + Pi y) *ᵥ zetaPi5 y) i *
      (Ginv y - Pi y)⁻¹ i m * coordDeriv l (fun z ↦ (Ginv z - Pi z) m k) y) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    have hmv : ((Ginv y + Pi y) *ᵥ zetaPi5 y) i = (Ginv y + Pi y) i 2 * y 0 := by
      simp [Matrix.mulVec, dotProduct, zetaPi5]
    rw [hmv, hA2 y i]; fin_cases i <;> fin_cases m <;>
      simp [hinv0 y 2 0, hinv0 y 2 1, hinv0 y 3 0, hinv0 y 3 1, hdAm23 y l 2 k, hdAm23 y l 3 k]
  rw [openBivectorGaugeVar_def]; simp_rw [ht1, ht2, sub_zero, zero_add, hdz]
  rw [Fin.sum_univ_four]; simp [hG2 y k]; split_ifs <;> ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that for a smooth positive-definite
non-constant inverse metric `Ginv(x)` and smooth invertible skew bivector `Π₀`, the fixed-anchor
combined torsion shift `2 δR + 4 δ𝒳` induced by `δΠ = openBivectorGaugeVarSkew Ginv Π₀ ς` does
not vanish identically (whereas `torsionFixedAnchorShift_gauge_eq_zero` proves vanishing on any
constant background `(Ginv₀, Π₀)`). -/
theorem erratum_sec5_2_nonconstant_metric_torsion_noninvariance :
    ∃ (Ginv Pi₀ : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
      (ς : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ),
      (∀ y, (Ginv y).PosDef ∧ (Pi₀ y)ᵀ = -Pi₀ y ∧ IsUnit (Pi₀ y).det) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi₀ y a b)) ∧
      (∀ m, ContDiff ℝ ∞ (fun y ↦ ς y m)) ∧
      (let δPi := openBivectorGaugeVarSkew Ginv Pi₀ ς
       let rShift : ℝ := rFluxFixedAnchorShift (Pi₀ 0) δPi 0 0 2 3
       let xShift : ℝ := ∑ p : Fin 4, Ginv 0 3 p * qTorsionPart Ginv δPi 0 0 2 p
       let tShift : ℝ := 2 * rShift + 4 * xShift
       (∀ y, (δPi y)ᵀ = -δPi y) ∧ rShift = -1 ∧ xShift = 0 ∧
         tShift = -2 ∧ tShift ≠ 0) := by
  refine ⟨ginvNonConst5, fun _ ↦ piConst5, zetaPi5, fun y ↦ ⟨?_, ?_, ?_⟩,
    fun a b ↦ by fin_cases a <;> fin_cases b <;>
      simp [ginvNonConst5, contDiff_sq_nonConst5, contDiff_const],
    fun _ _ ↦ contDiff_const,
    fun m ↦ by fin_cases m <;> simp [zetaPi5, contDiff_coord5, contDiff_const], ?_⟩
  · rw [ginvNonConst5, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> dsimp <;> positivity
  · ext i j; fin_cases i <;> fin_cases j <;> simp [piConst5]
  · have hmul : piConst5 * (-piConst5) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [piConst5, Matrix.mul_apply, Fin.sum_univ_four]
    exact isUnit_iff_exists_inv.mpr
      ⟨(-piConst5).det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  · dsimp only
    have hvar := openBivectorGaugeVar_zetaPi5 (Ginv := ginvNonConst5) (Pi := fun _ ↦ piConst5)
      (fun y k ↦ by fin_cases k <;> simp [ginvNonConst5])
      (fun y i ↦ by fin_cases i <;> simp [ginvNonConst5, piConst5])
      (fun y i m hi hm ↦ block2x2_inv_offdiag
        (a := 1 + (y 2 + 1) ^ 2) (b := -1) (c := 1) (d := 1) (by nlinarith [sq_nonneg (y 2 + 1)])
        (by ext r s; fin_cases r <;> fin_cases s <;> simp [ginvNonConst5, piConst5]) hi hm)
      (fun y l k ↦ by fin_cases k <;> simp [ginvNonConst5, piConst5, coordDeriv_const])
      (fun y l m k hm ↦ by rcases hm with rfl | rfl <;> fin_cases k <;>
        simp [ginvNonConst5, piConst5, coordDeriv_const])
    have hd_dPi (m a b : Fin 4) :
        coordDeriv m (fun y ↦ openBivectorGaugeVarSkew ginvNonConst5 (fun _ ↦ piConst5)
            zetaPi5 y a b) 0 =
          if m = 2 ∧ a = 0 ∧ b = 2 then 1 else if m = 2 ∧ a = 2 ∧ b = 0 then -1 else 0 := by
      let k0 : ℝ := if a = 1 ∧ b = 2 then -(2⁻¹ : ℝ) else if a = 2 ∧ b = 1 then (2⁻¹ : ℝ) else 0
      let c : ℝ := if a = 0 ∧ b = 2 then (2⁻¹ : ℝ) else if a = 2 ∧ b = 0 then -(2⁻¹ : ℝ) else 0
      rw [show (fun y : E4G ↦ openBivectorGaugeVarSkew ginvNonConst5 (fun _ ↦ piConst5)
            zetaPi5 y a b) = fun y ↦ k0 + c * (1 + (y 2 + 1) ^ 2) from
          funext fun y ↦ by
            rw [openBivectorGaugeVarSkew_apply, hvar, hvar]
            fin_cases a <;> fin_cases b <;> simp [ginvNonConst5, piConst5, k0, c]; ring,
        coordDeriv_const_add_mul_sq5 k0 c m]
      fin_cases a <;> fin_cases b <;> fin_cases m <;> simp [c]
    have hginv0_inv : (ginvNonConst5 0)⁻¹ = Matrix.diagonal ![(2⁻¹ : ℝ), 1, 1, 1] := by
      apply Matrix.inv_eq_right_inv; ext i j
      (fin_cases i <;> fin_cases j <;>
        simp [ginvNonConst5, Matrix.mul_apply, Fin.sum_univ_four]); norm_num
    have hr : rFluxFixedAnchorShift piConst5
        (openBivectorGaugeVarSkew ginvNonConst5 (fun _ ↦ piConst5) zetaPi5) 0 0 2 3 = -1 := by
      rw [rFluxFixedAnchorShift_def, Fin.sum_univ_four]; simp_rw [hd_dPi]; simp [piConst5]
    have hx : (∑ p : Fin 4, ginvNonConst5 0 3 p * qTorsionPart ginvNonConst5
        (openBivectorGaugeVarSkew ginvNonConst5 (fun _ ↦ piConst5) zetaPi5) 0 0 2 p) = 0 := by
      rw [Fin.sum_univ_four]; simp_rw [qTorsionPart_def, qFluxCoord_def, hd_dPi, hginv0_inv]
      simp [ginvNonConst5, Fin.sum_univ_four]
    exact ⟨openBivectorGaugeVarSkew_transpose _ _ _, hr, hx,
      by rw [hr, hx]; norm_num, by rw [hr, hx]; norm_num⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that even for constant metric
`Ginv₀ = I₄`, when the smooth invertible skew bivector `Π₀(x)` is non-constant, the fixed-anchor
combined torsion shift `2 δR + 4 δ𝒳` induced by `δΠ = openBivectorGaugeVarSkew (fun _ ↦ Ginv₀)
Π₀ ς` does not vanish identically. -/
theorem erratum_sec5_2_nonconstant_bivector_torsion_noninvariance :
    ∃ (Ginv₀ : Matrix (Fin 4) (Fin 4) ℝ)
      (Pi₀ : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
      (ς : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ),
      Ginv₀.PosDef ∧
      (∀ y, (Pi₀ y)ᵀ = -Pi₀ y ∧ IsUnit (Pi₀ y).det) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi₀ y a b)) ∧
      (∀ m, ContDiff ℝ ∞ (fun y ↦ ς y m)) ∧
      (let δPi := openBivectorGaugeVarSkew (fun _ ↦ Ginv₀) Pi₀ ς
       let rShift : ℝ := rFluxFixedAnchorShift (Pi₀ 0) δPi 0 1 2 3
       let xShift : ℝ := ∑ p : Fin 4, Ginv₀ 3 p * qTorsionPart (fun _ ↦ Ginv₀) δPi 0 1 2 p
       let tShift : ℝ := 2 * rShift + 4 * xShift
       (∀ y, (δPi y)ᵀ = -δPi y) ∧ rShift = 1 ∧ xShift = 0 ∧
         tShift = 2 ∧ tShift ≠ 0) := by
  refine ⟨1, piNonConst5, zetaPi5, Matrix.PosDef.one, fun y ↦ ⟨?_, ?_⟩,
    fun a b ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [piNonConst5] <;>
        first | exact contDiff_const | exact contDiff_sq_nonConst5
              | exact contDiff_sq_nonConst5.neg,
    fun m ↦ by fin_cases m <;> simp [zetaPi5, contDiff_coord5, contDiff_const], ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [piNonConst5]
  · let s : ℝ := 1 + (y 2 + 1) ^ 2; have hs : s ≠ 0 := by positivity
    let invP : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, -s⁻¹, 0, 0], ![s⁻¹, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]
    have hmul : piNonConst5 y * invP = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [piNonConst5, invP, Matrix.mul_apply, Fin.sum_univ_four, show 1 + (y 2 + 1) ^ 2 = s
          from rfl, mul_inv_cancel₀ hs]
    exact isUnit_iff_exists_inv.mpr ⟨invP.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  · dsimp only
    have hvar := openBivectorGaugeVar_zetaPi5 (Ginv := fun _ ↦ 1) (Pi := piNonConst5)
      (fun _ k ↦ by fin_cases k <;> simp [Matrix.one_apply])
      (fun y i ↦ by fin_cases i <;> simp [piNonConst5])
      (fun y i m hi hm ↦ block2x2_inv_offdiag
        (a := 1) (b := -(1 + (y 2 + 1) ^ 2)) (c := 1 + (y 2 + 1) ^ 2) (d := 1)
        (by nlinarith [sq_nonneg (y 2 + 1)])
        (by ext r s; fin_cases r <;> fin_cases s <;> simp [piNonConst5]) hi hm)
      (fun y l k ↦ by fin_cases k <;> simp [piNonConst5, coordDeriv_const])
      (fun y l m k hm ↦ by rcases hm with rfl | rfl <;> fin_cases k <;>
        simp [piNonConst5, coordDeriv_const])
    have hd_dPi (m a b : Fin 4) :
        coordDeriv m (fun y ↦ openBivectorGaugeVarSkew (fun _ ↦ 1) piNonConst5 zetaPi5 y a b) 0 =
          if m = 2 ∧ a = 1 ∧ b = 2 then -1 else if m = 2 ∧ a = 2 ∧ b = 1 then 1 else 0 := by
      let k0 : ℝ := if a = 0 ∧ b = 2 then (2⁻¹ : ℝ) else if a = 2 ∧ b = 0 then -(2⁻¹ : ℝ) else 0
      let c : ℝ := if a = 1 ∧ b = 2 then -(2⁻¹ : ℝ) else if a = 2 ∧ b = 1 then (2⁻¹ : ℝ) else 0
      rw [show (fun y : E4G ↦ openBivectorGaugeVarSkew (fun _ ↦ 1) piNonConst5 zetaPi5 y a b) =
            fun y ↦ k0 + c * (1 + (y 2 + 1) ^ 2) from
          funext fun y ↦ by
            rw [openBivectorGaugeVarSkew_apply, hvar, hvar]
            fin_cases a <;> fin_cases b <;> simp [piNonConst5, k0, c]; ring,
        coordDeriv_const_add_mul_sq5 k0 c m]
      fin_cases a <;> fin_cases b <;> fin_cases m <;> simp [c]
    have hr : rFluxFixedAnchorShift (piNonConst5 0)
        (openBivectorGaugeVarSkew (fun _ ↦ 1) piNonConst5 zetaPi5) 0 1 2 3 = 1 := by
      rw [rFluxFixedAnchorShift_def, Fin.sum_univ_four]; simp_rw [hd_dPi]; simp [piNonConst5]
    have hx : (∑ p : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 p * qTorsionPart (fun _ ↦ 1)
        (openBivectorGaugeVarSkew (fun _ ↦ 1) piNonConst5 zetaPi5) 0 1 2 p) = 0 := by
      rw [Fin.sum_univ_four]; simp_rw [qTorsionPart_def, qFluxCoord_def, hd_dPi]
      simp [Fin.sum_univ_four]
    exact ⟨openBivectorGaugeVarSkew_transpose _ _ _, hr, hx,
      by rw [hr, hx]; norm_num, by rw [hr, hx]; norm_num⟩

end NonConstantBackgroundCounterexamples

end Papers.arxiv_2106_09601
