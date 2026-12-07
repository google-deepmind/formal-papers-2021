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

public import Papers.arxiv_2106_09601.DeformedPoisson
public import Papers.arxiv_2106_09601.FrameConnection
public import Papers.arxiv_2106_09601.GradedPoisson

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gauge Symmetries and Explicit `(g, B, G⁻¹, Π)` Deformation

This module formalizes the `Q`-exact gauge symmetry analysis and the explicit `(g, B, G⁻¹, Π)`
deformation of Sections 2.3 and 2.4 of `arXiv:2106.09601v1` (E. Boffo and P. Schupp), proved
under standard Lean axioms:

1. **Gauge symmetries and `Q`-exact degree-2 generators (§2.3)**: first-order master equation
   preservation `deformed_hamiltonian_first_order_master`, exact invariance
   `qExact_gauge_variation_eq_zero` for `Q`-exact generators `α = {ϱ, Θ}`, explicit quadratic
   generator `qExactGenerator`, and vanishing of the `p_i`-diffeomorphism term iff `ρ(ϱ) = 0`
   (`qExact_bracket_diff_part_eq_zero_iff`).
2. **Explicit `(g, B, G⁻¹, Π)` deformation (§2.4)**: all four blocks of the deformation frame
   connection (`frameConnMatrix_deformationFrame_blocks`), the deformed dual anchor
   `deformedDualAnchorMatrix` and deformed anchor `deformedAnchorMatrix`, pullback and
   lowering identities (`deformationFrameInv_mul_canonicalDualAnchor`,
   `deformedPairingMatrix_mul_deformedDualAnchor`, `deformedAnchor_action`), and verification of
   `SatisfiesDeformedMasterAt` for the explicit deformation
   (`satisfiesDeformedMasterAt_deformationFrame`).

## Main declarations

- `Papers.arxiv_2106_09601.deformed_hamiltonian_first_order_master`,
  `Papers.arxiv_2106_09601.qExact_gauge_variation_eq_zero`,
  `Papers.arxiv_2106_09601.qExactGenerator`,
  `Papers.arxiv_2106_09601.qExact_bracket_diff_part_eq_zero_iff`.
- `Papers.arxiv_2106_09601.frameConnMatrix_deformationFrame_blocks`,
  `Papers.arxiv_2106_09601.deformedDualAnchorMatrix`,
  `Papers.arxiv_2106_09601.deformedAnchorMatrix`,
  `Papers.arxiv_2106_09601.deformationFrameInv_mul_canonicalDualAnchor`,
  `Papers.arxiv_2106_09601.deformedPairingMatrix_mul_deformedDualAnchor`,
  `Papers.arxiv_2106_09601.deformedAnchor_action`,
  `Papers.arxiv_2106_09601.satisfiesDeformedMasterAt_deformationFrame`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 2.3 (lines 250–280) and Section 2.4 (lines 282–354).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Matrix PaperLib.Superalgebra Superalgebra Topology
open scoped Matrix Topology

/-! ### 1. Gauge symmetries and `Q`-exact quadratic generators (§2.3) -/

section GaugeSymmetries

/-- First-order master equation preservation: for `Θ ∈ 𝒜 1` with `B Θ Θ = 0` and an arbitrary
generator `α ∈ 𝒜 0`, the infinitesimal variation `δ_α Θ = B α Θ` satisfies
`B (B α Θ) Θ + B Θ (B α Θ) = 0` (so `{Θ + ε δ_α Θ, Θ + ε δ_α Θ} = O(ε²)`). -/
theorem deformed_hamiltonian_first_order_master {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} [DirectSum.Decomposition 𝒜] {B : A →ₗ[ℝ] A →ₗ[ℝ] A}
    (hB : IsSuperPoissonBracket 𝒜 B) {Θ α : A} (hΘ : Θ ∈ 𝒜 1) (hα : α ∈ 𝒜 0)
    (hmaster : B Θ Θ = 0) :
    B (B α Θ) Θ + B Θ (B α Θ) = 0 := by
  have h1 := (hB.jacobi_adjoint hα hΘ Θ).symm
  rwa [hmaster, map_zero, koszulSign_zero_left, one_smul] at h1

/-- Exact vanishing `B (B ϱ Θ) Θ = 0` for a `Q`-exact degree-2 generator `α = {ϱ, Θ}` when
`Θ ∈ 𝒜 1` satisfies the classical master equation `B Θ Θ = 0` (`ϱ ∈ 𝒜 1`). -/
theorem qExact_gauge_variation_eq_zero {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} [DirectSum.Decomposition 𝒜] {B : A →ₗ[ℝ] A →ₗ[ℝ] A}
    (hB : IsSuperPoissonBracket 𝒜 B) {Θ ϱ : A} (hΘ : Θ ∈ 𝒜 1)
    (hmaster : B Θ Θ = 0) :
    B (B ϱ Θ) Θ = 0 :=
  homologicalVectorField_sq_eq_zero hB hΘ hmaster ϱ

/-- `Q`-exact quadratic degree-2 generator `α^{βγ} = ∑_i ρtilde^{β i} (∂_i ϱ^γ + Γ_{iμ}^γ ϱ^μ)`
(Eq. (2.21) of `arXiv:2106.09601v1`). -/
def qExactGenerator {d : ℕ}
    (ρtilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (ϱ : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (β γ : Fin d ⊕ Fin d) : ℝ :=
  ∑ i : Fin d, ρtilde x β i *
    (coordDeriv i (fun y ↦ ϱ y γ) x + ∑ μ : Fin d ⊕ Fin d, Γ x i γ μ * ϱ x μ)

/-- Definitional unfolding of `qExactGenerator`. -/
theorem qExactGenerator_def {d : ℕ}
    (ρtilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (ϱ : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (β γ : Fin d ⊕ Fin d) :
    qExactGenerator ρtilde Γ ϱ x β γ =
      ∑ i : Fin d, ρtilde x β i *
        (coordDeriv i (fun y ↦ ϱ y γ) x + ∑ μ : Fin d ⊕ Fin d, Γ x i γ μ * ϱ x μ) := by rfl

/-- Decomposition of `{ϱ, Θ}` (for `ϱ = ϱ^μ(x) ξ_μ`, `Θ = ξ_α ρtilde^{α i} p_i` and symmetric
fiber metric `𝒢 x`) into its `p_i`-diffeomorphism coefficient `ρ(ϱ)^i = (ϱ^T 𝒢 ρtilde)^i` and its
quadratic `ξ`-term `qExactGenerator ρtilde Γ ϱ`. The `p_i`-term vanishes identically iff
`ρ(ϱ) = 0` (Eq. (2.20)). -/
theorem qExact_bracket_diff_part_eq_zero_iff {d : ℕ}
    (𝒢 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (ρtilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d) ℝ)
    (ϱ : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (h𝒢 : (𝒢 x).IsSymm) :
    (∀ i : Fin d, ∑ μ : Fin d ⊕ Fin d, ∑ α : Fin d ⊕ Fin d, ϱ x μ * 𝒢 x μ α * ρtilde x α i = 0) ↔
      (ρtilde x)ᵀ *ᵥ (𝒢 x *ᵥ ϱ x) = 0 := by
  have hrow : ∀ i : Fin d,
      ((ρtilde x)ᵀ *ᵥ (𝒢 x *ᵥ ϱ x)) i =
        ∑ μ : Fin d ⊕ Fin d, ∑ α : Fin d ⊕ Fin d, ϱ x μ * 𝒢 x μ α * ρtilde x α i := by
    intro i
    simp only [mulVec, dotProduct, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [h𝒢.apply α μ]
    ring
  constructor
  · intro h; ext i; rw [hrow i]; exact h i
  · intro h i; rw [← hrow i, h]; rfl

end GaugeSymmetries

/-! ### 2. Explicit `(g, B, G⁻¹, Π)` deformation and Hamiltonian (§2.4) -/

section ExplicitDeformation

private lemma det_deformationFrame_eq_one {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) :
    IsUnit (deformationFrame g B).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_exists_inv.mpr ⟨_, deformationFrame_mul_inv hg hgm⟩

private lemma deformationFrame_inv_eq {d : ℕ} {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) :
    (deformationFrame g B)⁻¹ = deformationFrameInv g B :=
  inv_eq_left_inv (deformationFrameInv_mul_self hg hgm)

/-- All four explicit connection blocks of `frameConnMatrix (fun y ↦ deformationFrame (g y) (B y))`
(Eq. (2.27) of `arXiv:2106.09601v1`). -/
theorem frameConnMatrix_deformationFrame_blocks {d : ℕ}
    {g B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg_det : IsUnit (g x).det) (hgm_det : IsUnit (g x - B x).det)
    (i k j : Fin d) :
    frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x i (Sum.inl k) (Sum.inl j) =
        (2⁻¹ : ℝ) * ∑ m : Fin d, (g x)⁻¹ k m * coordDeriv i (fun y ↦ (g y + B y) m j) x ∧
      frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x i (Sum.inl k) (Sum.inr j) =
        (2⁻¹ : ℝ) * ∑ l : Fin d, ∑ m : Fin d,
          (g x)⁻¹ k l * (g x - B x) l m * coordDeriv i (fun y ↦ (g y - B y)⁻¹ m j) x ∧
      frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x i (Sum.inr k) (Sum.inl j) =
        -(2⁻¹ : ℝ) * ∑ l : Fin d, ∑ m : Fin d,
          (g x - B x) k l * (g x)⁻¹ l m * coordDeriv i (fun y ↦ (g y + B y) m j) x ∧
      frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x i (Sum.inr k) (Sum.inr j) =
        (2⁻¹ : ℝ) * ∑ m : Fin d,
          openMetric (g x) (B x) k m * coordDeriv i (fun y ↦ (g y - B y)⁻¹ m j) x := by
  let Dℰ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.of fun α β ↦ coordDeriv i (fun y ↦ deformationFrame (g y) (B y) α β) x
  have hD_blocks : Dℰ = Matrix.fromBlocks 0
      (Matrix.of fun a b ↦ coordDeriv i (fun y ↦ (g y - B y)⁻¹ a b) x)
      (Matrix.of fun a b ↦ -coordDeriv i (fun y ↦ (g y + B y) a b) x) 0 := by
    ext (a | a) (b | b)
    · simp [Dℰ, deformationFrame_def]
    · simp [Dℰ, deformationFrame_def]
    · simp only [Dℰ, deformationFrame_def, Matrix.of_apply, fromBlocks_apply₂₁]
      exact coordDeriv_neg i (fun y ↦ (g y + B y) a b) x
    · simp [Dℰ, deformationFrame_def]
  have hmul : frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)) x i =
      deformationFrameInv (g x) (B x) * Dℰ := by
    rw [frameConnMatrix_def, deformationFrame_inv_eq hg_det hgm_det]
  rw [hmul, deformationFrameInv_def, hD_blocks, fromBlocks_multiply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fromBlocks_apply₁₁, mul_zero, zero_add, neg_smul, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [fromBlocks_apply₁₂, mul_zero, add_zero]
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hsplit : (∑ m : Fin d, (2⁻¹ * ((g x)⁻¹ * (g x - B x)) k m) *
        coordDeriv i (fun y ↦ (g y - B y)⁻¹ m j) x) =
        ∑ m : Fin d, ∑ l : Fin d,
          2⁻¹ * (((g x)⁻¹ k l * (g x - B x) l m) *
            coordDeriv i (fun y ↦ (g y - B y)⁻¹ m j) x) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [hsplit, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
  · simp only [fromBlocks_apply₂₁, mul_zero, zero_add]
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hsplit : (∑ m : Fin d, (2⁻¹ * ((g x - B x) * (g x)⁻¹) k m) *
        -coordDeriv i (fun y ↦ (g y + B y) m j) x) =
        ∑ m : Fin d, ∑ l : Fin d,
          -(2⁻¹ : ℝ) * (((g x - B x) k l * (g x)⁻¹ l m) *
            coordDeriv i (fun y ↦ (g y + B y) m j) x) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsplit, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
  · simp only [fromBlocks_apply₂₂, mul_zero, add_zero, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.of_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Deformed dual anchor matrix `ρtilde^{α i} = (ℰ⁻¹ ρtilde_can)^{α i}` for the canonical
projector `ρtilde_can = [[0], [1]]` (Eqs. (2.29)–(2.30)). -/
def deformedDualAnchorMatrix {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d) ℝ :=
  Matrix.of fun α i ↦ match α with
    | Sum.inl k => -(2⁻¹ : ℝ) * (g⁻¹) k i
    | Sum.inr k => (2⁻¹ : ℝ) * ((g - B) * g⁻¹) k i

/-- Definitional unfolding of `deformedDualAnchorMatrix`. -/
theorem deformedDualAnchorMatrix_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    deformedDualAnchorMatrix g B =
      Matrix.of fun α i ↦ match α with
        | Sum.inl k => -(2⁻¹ : ℝ) * (g⁻¹) k i
        | Sum.inr k => (2⁻¹ : ℝ) * ((g - B) * g⁻¹) k i := by rfl

/-- Deformed anchor matrix `ρ = 𝒢 * ρtilde` (Eq. (2.29)). -/
def deformedAnchorMatrix {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d) ℝ :=
  Matrix.of fun α i ↦ match α with
    | Sum.inl k => (1 : Matrix (Fin d) (Fin d) ℝ) k i
    | Sum.inr k => ((g + B)⁻¹) k i

/-- Definitional unfolding of `deformedAnchorMatrix`. -/
theorem deformedAnchorMatrix_def {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    deformedAnchorMatrix g B =
      Matrix.of fun α i ↦ match α with
        | Sum.inl k => (1 : Matrix (Fin d) (Fin d) ℝ) k i
        | Sum.inr k => ((g + B)⁻¹) k i := by rfl

/-- Frame pullback identity `deformationFrameInv g B * ρtilde_can = deformedDualAnchorMatrix g B`
for `ρtilde_can = canonicalDualAnchor d` (`ρ_can(χ) = 1`, `ρ_can(θ) = 0`). -/
theorem deformationFrameInv_mul_canonicalDualAnchor {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ) :
    deformationFrameInv g B * canonicalDualAnchor d = deformedDualAnchorMatrix g B := by
  ext (k | k) i
  · simp [deformationFrameInv_def, canonicalDualAnchor_def, deformedDualAnchorMatrix_def,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [deformationFrameInv_def, canonicalDualAnchor_def, deformedDualAnchorMatrix_def,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Lowering `deformedDualAnchorMatrix g B` with `deformedPairingMatrix g B` yields
`deformedAnchorMatrix g B` (Eqs. (2.29)–(2.30)). -/
theorem deformedPairingMatrix_mul_deformedDualAnchor {d : ℕ}
    {g B : Matrix (Fin d) (Fin d) ℝ} (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) :
    deformedPairingMatrix g B * deformedDualAnchorMatrix g B = deformedAnchorMatrix g B := by
  ext (k | k) i
  · simp only [deformedDualAnchorMatrix_def, deformedAnchorMatrix_def,
      Matrix.mul_apply, Fintype.sum_sum_type, deformedPairingMatrix_inl_inl,
      deformedPairingMatrix_inl_inr, zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply]
    have hsum : (∑ x : Fin d, (-2 * g k x) * (-(2⁻¹ : ℝ) * g⁻¹ x i)) =
        (g * g⁻¹) k i := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, mul_nonsing_inv g hg]
  · simp only [deformedDualAnchorMatrix_def, deformedAnchorMatrix_def,
      Matrix.mul_apply, Fintype.sum_sum_type, deformedPairingMatrix_inr_inl, zero_mul,
      Finset.sum_const_zero, zero_add, deformedPairingMatrix_inr_inr, Matrix.of_apply]
    have hsum : (∑ x : Fin d, (2 * openMetricInv g B k x) *
        (2⁻¹ * ∑ j : Fin d, (g - B) x j * g⁻¹ j i)) =
        (openMetricInv g B * (g - B) * g⁻¹) k i := by
      rw [mul_assoc (openMetricInv g B) (g - B) g⁻¹, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.mul_apply]
      ring
    rw [hsum, openMetricInv_mul_sub_mul_inv hg hgm]

/-- Explicit action `ρ(X, σ)^i = X^i + ∑_k σ_k ((g + B)⁻¹)^{ki}` of the deformed anchor
(Eq. (2.30)). -/
theorem deformedAnchor_action {d : ℕ} (g B : Matrix (Fin d) (Fin d) ℝ)
    (X σ : Fin d → ℝ) (i : Fin d) :
    ((deformedAnchorMatrix g B)ᵀ *ᵥ Sum.elim X σ) i =
      X i + ∑ k : Fin d, σ k * (g + B)⁻¹ k i := by
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, deformedAnchorMatrix_def,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Verification that the explicit Hamiltonian `Θ` with `deformedDualAnchorMatrix g B` and `C = 0`
satisfies the deformed classical master system `SatisfiesDeformedMasterAt` for
`deformedPairingMatrix g B`, `frameConnMatrix (fun y ↦ deformationFrame (g y) (B y))`, and
zero curvature `0`. -/
theorem satisfiesDeformedMasterAt_deformationFrame {d : ℕ}
    {g B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg_symm : (g x).IsSymm) (hB_skew : (B x)ᵀ = -B x)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ g y a b) x)
    (hB_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ B y a b) x)
    (hg_det : IsUnit (g x).det) (hgp_det : IsUnit (g x + B x).det)
    (hgm_det : IsUnit (g x - B x).det) :
    SatisfiesDeformedMasterAt
      (fun y ↦ deformedPairingMatrix (g y) (B y))
      (frameConnMatrix (fun y ↦ deformationFrame (g y) (B y)))
      (frameCurvature (frameConnMatrix (fun y ↦ deformationFrame (g y) (B y))))
      (fun y ↦ deformedDualAnchorMatrix (g y) (B y))
      0 x := by
  let ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    fun y ↦ deformationFrame (g y) (B y)
  have hℰ : ∀ α β, ContDiffAt ℝ 2 (fun y ↦ ℰ y α β) x := by
    intro α β
    rcases α with a | a <;> rcases β with b | b
    · simpa [ℰ, deformationFrame_def] using contDiffAt_const
    · have hsub : ∀ p q, ContDiffAt ℝ 2 (fun y ↦ (g y - B y) p q) x :=
        fun p q ↦ (hg_cd p q).sub (hB_cd p q)
      simpa [ℰ, deformationFrame_def] using contDiffAt_matrix_inv hsub hgm_det a b
    · simpa [ℰ, deformationFrame_def] using ((hg_cd a b).add (hB_cd a b)).neg
    · simpa [ℰ, deformationFrame_def] using contDiffAt_const
  have hdet : IsUnit (ℰ x).det := det_deformationFrame_eq_one hg_det hgm_det
  have hbase := satisfiesDeformedMasterAt_pullback_zero (canonicalDualAnchor_isotropic d) hℰ hdet
  have h𝒢 : frameMetric (ℰ x) = deformedPairingMatrix (g x) (B x) := by
    rw [frameMetric_def]
    exact transpose_deformationFrame_mul_splitPairing hg_symm hB_skew hgp_det hgm_det
  have hg_ev : ∀ᶠ y in 𝓝 x, IsUnit (g y).det :=
    ((contDiffAt_matrix_det hg_cd).continuousAt.eventually_ne hg_det.ne_zero).mono
      fun _ h ↦ h.isUnit
  have hgm_ev : ∀ᶠ y in 𝓝 x, IsUnit (g y - B y).det :=
    ((contDiffAt_matrix_det fun a b ↦ (hg_cd a b).sub (hB_cd a b)).continuousAt.eventually_ne
      hgm_det.ne_zero).mono fun _ h ↦ h.isUnit
  have hρ_ev : ∀ α k, (fun y ↦ ((ℰ y)⁻¹ * canonicalDualAnchor d) α k) =ᶠ[𝓝 x]
      fun y ↦ deformedDualAnchorMatrix (g y) (B y) α k := fun α k ↦ by
    filter_upwards [hg_ev, hgm_ev] with y hyg hygm
    rw [deformationFrame_inv_eq hyg hygm, deformationFrameInv_mul_canonicalDualAnchor]
  have hρ_at : (ℰ x)⁻¹ * canonicalDualAnchor d = deformedDualAnchorMatrix (g x) (B x) := by
    rw [deformationFrame_inv_eq hg_det hgm_det, deformationFrameInv_mul_canonicalDualAnchor]
  have hdρ : ∀ j α k, coordDeriv j (fun y ↦ ((ℰ y)⁻¹ * canonicalDualAnchor d) α k) x =
      coordDeriv j (fun y ↦ deformedDualAnchorMatrix (g y) (B y) α k) x := fun j α k ↦ by
    rw [coordDeriv_def, (hρ_ev α k).fderiv_eq, coordDeriv_def]
  rw [satisfiesDeformedMasterAt_def] at hbase ⊢
  simp only [h𝒢, hρ_at, hdρ] at hbase
  exact hbase

end ExplicitDeformation

end Papers.arxiv_2106_09601
