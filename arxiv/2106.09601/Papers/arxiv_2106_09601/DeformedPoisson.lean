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

public import Papers.arxiv_2106_09601.FrameConnection
public import Papers.arxiv_2106_09601.GradedPoisson

/-!
# Deformed Graded Poisson Brackets, Jacobi Equivalences, and Master System

This module formalizes the deformed graded Poisson algebra, Jacobi identity equivalences, and
deformed classical master equation system of Section 2.2 of `arXiv:2106.09601v1` (E. Boffo and
P. Schupp), proved under standard Lean axioms:

1. **Covariant derivative, coordinate Lie bracket, and curvature contraction**:
   `fiberCovDeriv`, `coordLieBracket`, `endomorphismCovDeriv`, and `curvaturePair`.
2. **Three deformed Jacobi equivalences and curvature identities**:
   `jacobi_momentum_fiber_iff_metricity`, explicit metric compatibility
   `frameConnMatrix_metric_compatible`, `deformedDegTwoBracket`,
   `jacobi_momenta_iff_lie_and_secondBianchi`, `jacobi_fiber_momenta_iff_curvature_commutator`,
   and `fiberCovDeriv_comm_eq_frameCurvature`.
3. **Deformed classical master system and frame pullback solution**:
   `altFourTensor`, `SatisfiesDeformedMasterAt`, and `satisfiesDeformedMasterAt_pullback_zero`
   (Eqs. (2.18)–(2.19)).

## Main declarations

- `Papers.arxiv_2106_09601.fiberCovDeriv`, `Papers.arxiv_2106_09601.coordLieBracket`,
  `Papers.arxiv_2106_09601.endomorphismCovDeriv`, `Papers.arxiv_2106_09601.curvaturePair`.
- `Papers.arxiv_2106_09601.jacobi_momentum_fiber_iff_metricity`,
  `Papers.arxiv_2106_09601.frameConnMatrix_metric_compatible`,
  `Papers.arxiv_2106_09601.deformedDegTwoBracket`,
  `Papers.arxiv_2106_09601.jacobi_momenta_iff_lie_and_secondBianchi`,
  `Papers.arxiv_2106_09601.jacobi_fiber_momenta_iff_curvature_commutator`,
  `Papers.arxiv_2106_09601.fiberCovDeriv_comm_eq_frameCurvature`.
- `Papers.arxiv_2106_09601.altFourTensor`,
  `Papers.arxiv_2106_09601.SatisfiesDeformedMasterAt`,
  `Papers.arxiv_2106_09601.satisfiesDeformedMasterAt_pullback_zero`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 2.2 (Eqs. (2.13)–(2.19), lines 182–249).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Matrix TauCeti
open scoped Matrix

/-- Local fiber covariant derivative `(∇_υ U)^α(x) = ∑_i υ^i(x) (∂_i U^α(x) + Γ_{iβ}^α(x) U^β(x))`.
-/
def fiberCovDeriv {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (υ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d ⊕ Fin d) : ℝ :=
  ∑ i : Fin d, υ x i * (coordDeriv i (fun y ↦ U y α) x + (Γ x i *ᵥ U x) α)

/-- Definitional unfolding of `fiberCovDeriv`. -/
theorem fiberCovDeriv_def {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (υ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d ⊕ Fin d) :
    fiberCovDeriv Γ υ U x α =
      ∑ i : Fin d, υ x i * (coordDeriv i (fun y ↦ U y α) x + (Γ x i *ᵥ U x) α) := by rfl

/-- Coordinate Lie bracket `[υ, κ]^k(x) = ∑_i (υ^i ∂_i κ^k - κ^i ∂_i υ^k)` of base vector fields. -/
def coordLieBracket {d : ℕ} (υ κ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  ∑ i : Fin d, (υ x i * coordDeriv i (fun y ↦ κ y k) x - κ x i * coordDeriv i (fun y ↦ υ y k) x)

/-- Definitional unfolding of `coordLieBracket`. -/
theorem coordLieBracket_def {d : ℕ} (υ κ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coordLieBracket υ κ x k =
      ∑ i : Fin d,
        (υ x i * coordDeriv i (fun y ↦ κ y k) x - κ x i * coordDeriv i (fun y ↦ υ y k) x) := by
  rfl

/-- Covariant derivative `(∇_υ M)(x) = ∑_i υ^i (∂_i M + [Γ_i, M])` of a fiber endomorphism field. -/
def endomorphismCovDeriv {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (υ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  ∑ i : Fin d, υ x i •
    (Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ M y α β) x) + (Γ x i * M x - M x * Γ x i))

/-- Definitional unfolding of `endomorphismCovDeriv`. -/
theorem endomorphismCovDeriv_def {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (υ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    endomorphismCovDeriv Γ υ M x =
      ∑ i : Fin d, υ x i •
        (Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ M y α β) x) +
          (Γ x i * M x - M x * Γ x i)) := by rfl

/-- Contraction `R(υ, κ)(x) = ∑_{i,j} υ^i(x) κ^j(x) R_{ij}(x)` of a 2-form curvature tensor. -/
def curvaturePair {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (υ κ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (υ x i * κ x j) • R x i j

/-- Definitional unfolding of `curvaturePair`. -/
theorem curvaturePair_def {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (υ κ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    curvaturePair R υ κ x = ∑ i : Fin d, ∑ j : Fin d, (υ x i * κ x j) • R x i j := by rfl

/-- First Jacobi equivalence: `{υ, {U, W}} = {{υ, U}, W} + {U, {υ, W}}` holds for all smooth
sections at `x` iff `∂_i 𝒢 = Γ_iᵀ 𝒢 + 𝒢 Γ_i` (covariant constancy `∇ 𝒢 = 0`). -/
theorem jacobi_momentum_fiber_iff_metricity {d : ℕ}
    {𝒢 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (h𝒢 : ∀ α β, DifferentiableAt ℝ (fun y ↦ 𝒢 y α β) x) :
    (∀ (υ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
        (U W : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ),
      (∀ α, DifferentiableAt ℝ (fun y ↦ U y α) x) →
      (∀ β, DifferentiableAt ℝ (fun y ↦ W y β) x) →
      momentumFuncBracket υ (fun y ↦ U y ⬝ᵥ (𝒢 y *ᵥ W y)) x =
        fiberCovDeriv Γ υ U x ⬝ᵥ (𝒢 x *ᵥ W x) + U x ⬝ᵥ (𝒢 x *ᵥ fiberCovDeriv Γ υ W x)) ↔
      ∀ i : Fin d,
        Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ 𝒢 y α β) x) =
          (Γ x i)ᵀ * 𝒢 x + 𝒢 x * Γ x i := by
  have hexpand : ∀ (i : Fin d) (U W : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ),
      (∀ α, DifferentiableAt ℝ (fun y ↦ U y α) x) →
      (∀ β, DifferentiableAt ℝ (fun y ↦ W y β) x) →
      coordDeriv i (fun y ↦ U y ⬝ᵥ (𝒢 y *ᵥ W y)) x -
        ((fun α ↦ coordDeriv i (fun y ↦ U y α) x + (Γ x i *ᵥ U x) α) ⬝ᵥ (𝒢 x *ᵥ W x) +
          U x ⬝ᵥ (𝒢 x *ᵥ fun β ↦ coordDeriv i (fun y ↦ W y β) x + (Γ x i *ᵥ W x) β)) =
      U x ⬝ᵥ ((Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ 𝒢 y α β) x) -
        ((Γ x i)ᵀ * 𝒢 x + 𝒢 x * Γ x i)) *ᵥ W x) := by
    intro i U W hU hW
    have hd_in : ∀ α, DifferentiableAt ℝ (fun y ↦ ∑ β, 𝒢 y α β * W y β) x :=
      fun α ↦ diff_sum Finset.univ fun β _ ↦ (h𝒢 α β).mul (hW β)
    have hfd_out : ∀ α ∈ Finset.univ,
        DifferentiableAt ℝ (fun y ↦ U y α * ∑ β, 𝒢 y α β * W y β) x :=
      fun α _ ↦ (hU α).mul (hd_in α)
    have hfd_in : ∀ α β, β ∈ Finset.univ →
        DifferentiableAt ℝ (fun y ↦ 𝒢 y α β * W y β) x :=
      fun α β _ ↦ (h𝒢 α β).mul (hW β)
    have h1 : coordDeriv i (fun y ↦ U y ⬝ᵥ (𝒢 y *ᵥ W y)) x =
        ∑ α, (coordDeriv i (fun y ↦ U y α) x * ∑ β, 𝒢 x α β * W x β +
          U x α * ∑ β, (coordDeriv i (fun y ↦ 𝒢 y α β) x * W x β +
            𝒢 x α β * coordDeriv i (fun y ↦ W y β) x)) := by
      simp only [dotProduct, mulVec]
      rw [coordDeriv_sum Finset.univ i hfd_out]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [coordDeriv_mul i (hU α) (hd_in α), coordDeriv_sum Finset.univ i (hfd_in α)]
      congr 2; exact Finset.sum_congr rfl fun β _ ↦ coordDeriv_mul i (h𝒢 α β) (hW β)
    have hswap1 : (∑ α, (Γ x i *ᵥ U x) α * (𝒢 x *ᵥ W x) α) =
        ∑ μ, U x μ * ∑ α, Γ x i α μ * (𝒢 x *ᵥ W x) α := by
      simp_rw [mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    have hswap2 : (∑ α, U x α * ∑ β, 𝒢 x α β * (Γ x i *ᵥ W x) β) =
        ∑ α, U x α * ∑ ν, (∑ β, 𝒢 x α β * Γ x i β ν) * W x ν := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      simp_rw [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    have hrhs : U x ⬝ᵥ ((Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ 𝒢 y α β) x) -
        ((Γ x i)ᵀ * 𝒢 x + 𝒢 x * Γ x i)) *ᵥ W x) =
        (∑ α, U x α * ∑ β, coordDeriv i (fun y ↦ 𝒢 y α β) x * W x β) -
          ((∑ μ, U x μ * ∑ α, Γ x i α μ * (𝒢 x *ᵥ W x) α) +
            ∑ α, U x α * ∑ ν, (∑ β, 𝒢 x α β * Γ x i β ν) * W x ν) := by
      simp only [dotProduct, mulVec, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        transpose_apply, Matrix.of_apply, sub_mul, add_mul, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hrhs, h1]; simp only [dotProduct, add_mul, Finset.sum_add_distrib]
    have hsplit : (∑ α, U x α * ((∑ β, coordDeriv i (fun y ↦ 𝒢 y α β) x * W x β) +
          ∑ β, 𝒢 x α β * coordDeriv i (fun y ↦ W y β) x)) =
        (∑ α, U x α * ∑ β, coordDeriv i (fun y ↦ 𝒢 y α β) x * W x β) +
          ∑ α, U x α * (𝒢 x *ᵥ fun β ↦ coordDeriv i (fun y ↦ W y β) x) α := by
      simp_rw [mul_add, Finset.sum_add_distrib]; rfl
    have h𝒢W : (∑ α, U x α *
        (𝒢 x *ᵥ fun β ↦ coordDeriv i (fun y ↦ W y β) x + (Γ x i *ᵥ W x) β) α) =
        (∑ α, U x α * (𝒢 x *ᵥ fun β ↦ coordDeriv i (fun y ↦ W y β) x) α) +
          ∑ α, U x α * ∑ β, 𝒢 x α β * (Γ x i *ᵥ W x) β := by
      simp only [mulVec, dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hdU : (∑ α, coordDeriv i (fun y ↦ U y α) x * ∑ β, 𝒢 x α β * W x β) =
        ∑ α, coordDeriv i (fun y ↦ U y α) x * (𝒢 x *ᵥ W x) α := rfl
    rw [hsplit, h𝒢W, hswap1, hswap2, hdU]
    ring
  constructor
  · intro h i; ext α β
    have hi := h (fun _ ↦ Pi.single i 1) (fun _ ↦ Pi.single α 1) (fun _ ↦ Pi.single β 1)
      (fun _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _)
    have hdiff : coordDeriv i (fun y ↦ Pi.single α (1 : ℝ) ⬝ᵥ 𝒢 y *ᵥ Pi.single β 1) x -
        ((fun α' ↦ coordDeriv i (fun y ↦ (Pi.single α (1 : ℝ) : Fin d ⊕ Fin d → ℝ) α') x +
            (Γ x i *ᵥ Pi.single α 1) α') ⬝ᵥ (𝒢 x *ᵥ Pi.single β 1) +
          Pi.single α (1 : ℝ) ⬝ᵥ (𝒢 x *ᵥ fun β' ↦
            coordDeriv i (fun y ↦ (Pi.single β (1 : ℝ) : Fin d ⊕ Fin d → ℝ) β') x +
            (Γ x i *ᵥ Pi.single β 1) β')) = 0 := by
      have hi' := sub_eq_zero.mpr hi
      simpa [momentumFuncBracket_def, fiberCovDeriv_def, dotProduct, mulVec,
        Pi.single_apply] using hi'
    have he := hexpand i (fun _ ↦ Pi.single α 1) (fun _ ↦ Pi.single β 1)
      (fun _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _)
    rw [hdiff, Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul,
      Matrix.col_apply, Matrix.sub_apply] at he
    exact sub_eq_zero.mp he.symm
  · intro h υ U W hU hW
    have hlin : momentumFuncBracket υ (fun y ↦ U y ⬝ᵥ (𝒢 y *ᵥ W y)) x -
        (fiberCovDeriv Γ υ U x ⬝ᵥ (𝒢 x *ᵥ W x) + U x ⬝ᵥ (𝒢 x *ᵥ fiberCovDeriv Γ υ W x)) =
        ∑ i : Fin d, υ x i * (coordDeriv i (fun y ↦ U y ⬝ᵥ (𝒢 y *ᵥ W y)) x -
          ((fun α ↦ coordDeriv i (fun y ↦ U y α) x + (Γ x i *ᵥ U x) α) ⬝ᵥ (𝒢 x *ᵥ W x) +
            U x ⬝ᵥ (𝒢 x *ᵥ fun β ↦ coordDeriv i (fun y ↦ W y β) x + (Γ x i *ᵥ W x) β))) := by
      simp only [momentumFuncBracket_def, fiberCovDeriv, dotProduct, mulVec]
      have hA : (∑ α, (∑ i, υ x i * (coordDeriv i (fun y ↦ U y α) x + (Γ x i *ᵥ U x) α)) *
          ∑ β, 𝒢 x α β * W x β) =
          ∑ i, ∑ α, υ x i * ((coordDeriv i (fun y ↦ U y α) x + (Γ x i *ᵥ U x) α) *
            ∑ β, 𝒢 x α β * W x β) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
      have hB : (∑ α, U x α * ∑ β, 𝒢 x α β * ∑ i, υ x i *
          (coordDeriv i (fun y ↦ W y β) x + (Γ x i *ᵥ W x) β)) =
          ∑ i, ∑ α, υ x i * (U x α * ∑ β, 𝒢 x α β *
            (coordDeriv i (fun y ↦ W y β) x + (Γ x i *ᵥ W x) β)) := by
        simp_rw [Finset.mul_sum]
        calc
          (∑ α, ∑ β, ∑ i, U x α * (𝒢 x α β * (υ x i *
              (coordDeriv i (fun y ↦ W y β) x + (Γ x i *ᵥ W x) β))))
              = ∑ α, ∑ i, ∑ β, U x α * (𝒢 x α β * (υ x i *
                  (coordDeriv i (fun y ↦ W y β) x + (Γ x i *ᵥ W x) β))) :=
            Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ α, ∑ β, υ x i * (U x α * (𝒢 x α β *
                  (coordDeriv i (fun y ↦ W y β) x + (Γ x i *ᵥ W x) β))) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦
              Finset.sum_congr rfl fun β _ ↦ by ring
      simp only [mulVec, dotProduct] at hA hB
      rw [hA, hB, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_add]
    apply sub_eq_zero.mp
    rw [hlin]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hexpand i U W hU hW, h i, sub_self, zero_mulVec, dotProduct_zero, mul_zero]

/-- Explicit metric compatibility `∂_i (ℰᵀ η ℰ) = Γ_iᵀ (ℰᵀ η ℰ) + (ℰᵀ η ℰ) Γ_i` of
`frameConnMatrix ℰ` with `frameMetric ℰ = ℰᵀ η ℰ`. -/
theorem frameConnMatrix_metric_compatible {d : ℕ}
    {ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hℰ : ∀ α β, DifferentiableAt ℝ (fun y ↦ ℰ y α β) x) (hdet : IsUnit (ℰ x).det) (i : Fin d) :
    Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ frameMetric (ℰ y) α β) x) =
      (frameConnMatrix ℰ x i)ᵀ * frameMetric (ℰ x) +
        frameMetric (ℰ x) * frameConnMatrix ℰ x i := by
  let Dℰ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.of fun α β ↦ coordDeriv i (fun y ↦ ℰ y α β) x
  have hdiff : Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ frameMetric (ℰ y) α β) x) =
      Dℰᵀ * splitPairingMatrix d * ℰ x + (ℰ x)ᵀ * splitPairingMatrix d * Dℰ := by
    ext α β
    have hrew : (fun y ↦ frameMetric (ℰ y) α β) =
        fun y ↦ ∑ μ, ∑ ν, splitPairingMatrix d μ ν * (ℰ y μ α * ℰ y ν β) := by
      ext y; simp only [frameMetric_def, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    have hfd_out : ∀ μ ∈ Finset.univ,
        DifferentiableAt ℝ (fun y ↦ ∑ ν, splitPairingMatrix d μ ν * (ℰ y μ α * ℰ y ν β)) x :=
      fun μ _ ↦ diff_sum Finset.univ fun ν _ ↦ ((hℰ μ α).mul (hℰ ν β)).const_mul _
    have hfd_in : ∀ μ ν, ν ∈ Finset.univ →
        DifferentiableAt ℝ (fun y ↦ splitPairingMatrix d μ ν * (ℰ y μ α * ℰ y ν β)) x :=
      fun μ ν _ ↦ ((hℰ μ α).mul (hℰ ν β)).const_mul _
    rw [Matrix.of_apply, hrew, coordDeriv_sum Finset.univ i hfd_out]
    have hsum1 :
        (∑ μ, coordDeriv i (fun y ↦ ∑ ν, splitPairingMatrix d μ ν * (ℰ y μ α * ℰ y ν β)) x) =
        ∑ μ, ∑ ν, splitPairingMatrix d μ ν * (coordDeriv i (fun y ↦ ℰ y μ α) x * ℰ x ν β +
          ℰ x μ α * coordDeriv i (fun y ↦ ℰ y ν β) x) :=
      Finset.sum_congr rfl fun μ _ ↦ by
        rw [coordDeriv_sum Finset.univ i (hfd_in μ)]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hprod_d : DifferentiableAt ℝ (fun y ↦ ℰ y μ α * ℰ y ν β) x :=
          (hℰ μ α).mul (hℰ ν β)
        have hsmul := coordDeriv_const_smul i (splitPairingMatrix d μ ν) hprod_d
        simp only [smul_eq_mul] at hsmul
        rw [hsmul, coordDeriv_mul i (hℰ μ α) (hℰ ν β)]
    rw [hsum1]
    simp only [Dℰ, Matrix.add_apply, Matrix.mul_apply, transpose_apply, Matrix.of_apply,
      Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun ν μ ↦ coordDeriv i (fun y ↦ ℰ y μ α) x *
        splitPairingMatrix d μ ν * ℰ x ν β),
      Finset.sum_comm (f := fun ν μ ↦ ℰ x μ α * splitPairingMatrix d μ ν *
        coordDeriv i (fun y ↦ ℰ y ν β) x)]
    congr 1
    · exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    · exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
  have hc : ((ℰ x)⁻¹)ᵀ * (ℰ x)ᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv (ℰ x) hdet, transpose_one]
  have h1 : (frameConnMatrix ℰ x i)ᵀ * frameMetric (ℰ x) =
      Dℰᵀ * splitPairingMatrix d * ℰ x := by
    calc (frameConnMatrix ℰ x i)ᵀ * frameMetric (ℰ x)
        = Dℰᵀ * (((ℰ x)⁻¹)ᵀ * (ℰ x)ᵀ) * splitPairingMatrix d * ℰ x := by
          simp only [frameConnMatrix_def, frameMetric_def, Dℰ, transpose_mul, mul_assoc]
      _ = Dℰᵀ * splitPairingMatrix d * ℰ x := by rw [hc, mul_one]
  have h2 : frameMetric (ℰ x) * frameConnMatrix ℰ x i =
      (ℰ x)ᵀ * splitPairingMatrix d * Dℰ := by
    calc frameMetric (ℰ x) * frameConnMatrix ℰ x i
        = (ℰ x)ᵀ * splitPairingMatrix d * (ℰ x * (ℰ x)⁻¹) * Dℰ := by
          simp only [frameConnMatrix_def, frameMetric_def, Dℰ, mul_assoc]
      _ = (ℰ x)ᵀ * splitPairingMatrix d * Dℰ := by rw [mul_nonsing_inv (ℰ x) hdet, mul_one]
  rw [hdiff, h1, h2]

/-- Deformed degree-2 Poisson bracket on momentum + endomorphism pairs `(υ, M)`. -/
def deformedDegTwoBracket {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (R : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p₁ p₂ : (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ×
      (EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) :
    (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ×
      (EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :=
  (coordLieBracket p₁.1 p₂.1,
    fun x ↦ curvaturePair R p₁.1 p₂.1 x + endomorphismCovDeriv Γ p₁.1 p₂.2 x -
      endomorphismCovDeriv Γ p₂.1 p₁.2 x + (p₁.2 x * p₂.2 x - p₂.2 x * p₁.2 x))

/-- Definitional unfolding of `deformedDegTwoBracket`. -/
theorem deformedDegTwoBracket_def {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (R : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p₁ p₂ : (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ×
      (EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) :
    deformedDegTwoBracket Γ R p₁ p₂ =
      (coordLieBracket p₁.1 p₂.1,
        fun x ↦ curvaturePair R p₁.1 p₂.1 x + endomorphismCovDeriv Γ p₁.1 p₂.2 x -
          endomorphismCovDeriv Γ p₂.1 p₁.2 x + (p₁.2 x * p₂.2 x - p₂.2 x * p₁.2 x)) := by rfl

/-- Second Jacobi equivalence: for a skew-symmetric curvature 2-form `R`, the triplet momentum
Jacobi identity `{υ, {κ, ε}} - {{υ, κ}, ε} - {κ, {υ, ε}} = 0` at `x` is equivalent to the
conjunction of the Lie-bracket Jacobi identity and the covariant second Bianchi identity
`(∇_υ R)(κ, ε) + R(T(υ, κ), ε) + cyclic = 0` (for any base connection `∇^M`). -/
theorem jacobi_momenta_iff_lie_and_secondBianchi {d : ℕ}
    {Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {R : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hR : ∀ y i j, R y j i = -R y i j)
    (baseConn : (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) → (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (υ κ ε : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let B := deformedDegTwoBracket Γ R
    let T := fun u v y k ↦ baseConn u v y k - baseConn v u y k - coordLieBracket u v y k
    let covR := fun u v w y ↦ endomorphismCovDeriv Γ u (curvaturePair R v w) y -
      curvaturePair R (baseConn u v) w y - curvaturePair R v (baseConn u w) y
    ((B (υ, 0) (B (κ, 0) (ε, 0))).1 x - (B (B (υ, 0) (κ, 0)) (ε, 0)).1 x -
        (B (κ, 0) (B (υ, 0) (ε, 0))).1 x = 0 ∧
      (B (υ, 0) (B (κ, 0) (ε, 0))).2 x - (B (B (υ, 0) (κ, 0)) (ε, 0)).2 x -
        (B (κ, 0) (B (υ, 0) (ε, 0))).2 x = 0) ↔
      (coordLieBracket υ (coordLieBracket κ ε) x -
          coordLieBracket (coordLieBracket υ κ) ε x -
          coordLieBracket κ (coordLieBracket υ ε) x = 0 ∧
        (covR υ κ ε x + curvaturePair R (T υ κ) ε x) +
          (covR κ ε υ x + curvaturePair R (T κ ε) υ x) +
          (covR ε υ κ x + curvaturePair R (T ε υ) κ x) = 0) := by
  intro B T covR
  have hskewR : ∀ u v y, curvaturePair R v u y = -curvaturePair R u v y := fun u v y ↦ by
    rw [curvaturePair_def, curvaturePair_def, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR y j i, smul_neg, mul_comm, neg_neg]
  have hskewLie : ∀ (u v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
      coordLieBracket v u = -coordLieBracket u v := fun u v ↦ by
    ext y k
    simp only [coordLieBracket, Pi.neg_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlinL : ∀ u₁ u₂ u₃ w y,
      curvaturePair R (fun z k ↦ u₁ z k - u₂ z k - u₃ z k) w y =
        curvaturePair R u₁ w y - curvaturePair R u₂ w y - curvaturePair R u₃ w y := by
    intro u₁ u₂ u₃ w y; simp only [curvaturePair, sub_mul, sub_smul, Finset.sum_sub_distrib]
  have hnegL : ∀ u w y, curvaturePair R (-u) w y = -curvaturePair R u w y := by
    intro u w y; simp [curvaturePair, neg_mul, neg_smul, Finset.sum_neg_distrib]
  have hend_neg : ∀ u v w, endomorphismCovDeriv Γ u (curvaturePair R w v) x =
      -endomorphismCovDeriv Γ u (curvaturePair R v w) x := fun u v w ↦ by
    have hfun : curvaturePair R w v = -curvaturePair R v w := funext fun y ↦ hskewR v w y
    rw [hfun]
    ext α β
    simp only [endomorphismCovDeriv, Pi.neg_apply, Matrix.neg_apply, coordDeriv_neg,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.sub_apply,
      Matrix.mul_apply, neg_mul, mul_neg, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h0_end : ∀ (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y,
      endomorphismCovDeriv Γ u 0 y = 0 := fun u y ↦ by
    simp [endomorphismCovDeriv,
      show (Matrix.of fun _ _ : Fin d ⊕ Fin d ↦ (0 : ℝ)) = 0 by ext; rfl]
  refine and_congr Iff.rfl ?_
  simp only [B, deformedDegTwoBracket, Pi.zero_apply, mul_zero, zero_mul, sub_self, add_zero,
    h0_end, sub_zero, covR, T, hlinL, hend_neg υ ε κ, hend_neg κ ε υ]
  rw [hskewR (baseConn υ ε) κ, hskewR (baseConn κ υ) ε, hskewR (baseConn ε κ) υ,
    hskewR (coordLieBracket κ ε) υ, hskewR (coordLieBracket υ ε) κ, hskewLie ε υ, hnegL]
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [← h]; abel

/-- Third Jacobi equivalence: `{U, {υ, κ}} - {{U, υ}, κ} - {υ, {U, κ}} = 0` holds iff the
curvature-commutator identity `∇_υ ∇_κ U - ∇_κ ∇_υ U - ∇_{[υ, κ]} U = R(υ, κ) U` holds. -/
theorem jacobi_fiber_momenta_iff_curvature_commutator {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (R : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (υ κ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let act := fun (p : (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ×
        (EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) V y α ↦
      fiberCovDeriv Γ p.1 V y α + (p.2 y *ᵥ V y) α
    (-act (deformedDegTwoBracket Γ R (υ, 0) (κ, 0)) U x -
        act (κ, 0) (act (υ, 0) U) x + act (υ, 0) (act (κ, 0) U) x = 0) ↔
      fiberCovDeriv Γ υ (fiberCovDeriv Γ κ U) x -
          fiberCovDeriv Γ κ (fiberCovDeriv Γ υ U) x -
          fiberCovDeriv Γ (coordLieBracket υ κ) U x =
        curvaturePair R υ κ x *ᵥ U x := by
  intro act
  have hact0 : ∀ u V, act (u, 0) V = fiberCovDeriv Γ u V := by
    intro u V; ext y α; simp [act]
  have h0_end : ∀ (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
      endomorphismCovDeriv Γ u 0 x = 0 := fun u ↦ by
    simp [endomorphismCovDeriv,
      show (Matrix.of fun _ _ : Fin d ⊕ Fin d ↦ (0 : ℝ)) = 0 by ext; rfl]
  simp only [hact0, act, deformedDegTwoBracket, Pi.zero_apply, mul_zero, sub_self, add_zero,
    h0_end, sub_zero]
  constructor
  · intro h; ext α
    have hα := congr_fun h α
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Matrix.zero_mulVec,
      add_zero] at hα ⊢
    linarith
  · intro h; ext α
    have hα := congr_fun h α
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Matrix.zero_mulVec,
      add_zero] at hα ⊢
    linarith

/-- Explicit curvature-commutator theorem: for `R = frameCurvature Γ`, any `C¹` connection `Γ` and
vector fields `υ, κ` and `C²` section `U` satisfy
`∇_υ ∇_κ U - ∇_κ ∇_υ U - ∇_{[υ, κ]} U = (frameCurvature Γ)(υ, κ) U`. -/
theorem fiberCovDeriv_comm_eq_frameCurvature {d : ℕ}
    {Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {υ κ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {U : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hΓ : ∀ j α β, ContDiffAt ℝ 1 (fun y ↦ Γ y j α β) x)
    (hυ : ∀ j, DifferentiableAt ℝ (fun y ↦ υ y j) x)
    (hκ : ∀ j, DifferentiableAt ℝ (fun y ↦ κ y j) x)
    (hU : ∀ α, ContDiffAt ℝ 2 (fun y ↦ U y α) x) :
    fiberCovDeriv Γ υ (fiberCovDeriv Γ κ U) x -
        fiberCovDeriv Γ κ (fiberCovDeriv Γ υ U) x -
        fiberCovDeriv Γ (coordLieBracket υ κ) U x =
      curvaturePair (frameCurvature Γ) υ κ x *ᵥ U x := by
  let nabla : Fin d → (EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ :=
    fun j V y α ↦ coordDeriv j (fun z ↦ V z α) y + (Γ y j *ᵥ V y) α
  have hd_Γ : ∀ j α β, DifferentiableAt ℝ (fun y ↦ Γ y j α β) x :=
    fun j α β ↦ (hΓ j α β).differentiableAt one_ne_zero
  have hd_U : ∀ α, DifferentiableAt ℝ (fun y ↦ U y α) x :=
    fun α ↦ ((hU α).of_le (by norm_num)).differentiableAt one_ne_zero
  have hd_dU : ∀ j α, DifferentiableAt ℝ (fun y ↦ coordDeriv j (fun z ↦ U z α) y) x :=
    fun j α ↦ (contDiffAt_coordDeriv (n := 1) (hU α) j).differentiableAt one_ne_zero
  have hd_nU : ∀ j α, DifferentiableAt ℝ (fun y ↦ nabla j U y α) x := fun j α ↦
    (hd_dU j α).add (diff_sum Finset.univ fun β _ ↦ (hd_Γ j α β).mul (hd_U β))
  have hbasis : ∀ i j α, nabla i (nabla j U) x α - nabla j (nabla i U) x α =
      (frameCurvature Γ x i j *ᵥ U x) α := fun i j α ↦ by
    have hexp : ∀ a b, nabla a (nabla b U) x α =
        coordDeriv a (coordDeriv b fun z ↦ U z α) x +
          (∑ β, coordDeriv a (fun y ↦ Γ y b α β) x * U x β +
            ∑ β, Γ x b α β * coordDeriv a (fun z ↦ U z β) x) +
          (∑ β, Γ x a α β * coordDeriv b (fun z ↦ U z β) x +
            ∑ β, Γ x a α β * ∑ μ, Γ x b β μ * U x μ) := fun a b ↦ by
      have hfd : ∀ β ∈ Finset.univ, DifferentiableAt ℝ (fun y ↦ Γ y b α β * U y β) x :=
        fun β _ ↦ (hd_Γ b α β).mul (hd_U β)
      simp only [nabla, mulVec, dotProduct]
      rw [coordDeriv_add a (hd_dU b α) (diff_sum Finset.univ hfd),
        coordDeriv_sum Finset.univ a hfd]
      simp_rw [fun β ↦ coordDeriv_mul a (hd_Γ b α β) (hd_U β), mul_add, Finset.sum_add_distrib]
    rw [hexp i j, hexp j i, coordDeriv_comm (hU α) i j]
    have hmul : ∀ a b, (∑ β, Γ x a α β * ∑ μ, Γ x b β μ * U x μ) =
        ∑ μ, (Γ x a * Γ x b) α μ * U x μ := fun a b ↦ by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hmul i j, hmul j i]
    simp only [frameCurvature_apply, mulVec, dotProduct, Matrix.sub_apply, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hexp_vec : ∀ (u w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
      (∀ j, DifferentiableAt ℝ (fun y ↦ w y j) x) → ∀ α,
      fiberCovDeriv Γ u (fiberCovDeriv Γ w U) x α =
        (∑ i, ∑ j, u x i * coordDeriv i (fun y ↦ w y j) x * nabla j U x α) +
          ∑ i, ∑ j, u x i * w x j * nabla i (nabla j U) x α := fun u w hw α ↦ by
    have hfw : fiberCovDeriv Γ w U = fun y β ↦ ∑ j, w y j * nabla j U y β := rfl
    rw [hfw, fiberCovDeriv_def]
    have hd_sum : ∀ i, coordDeriv i (fun y ↦ ∑ j, w y j * nabla j U y α) x =
        ∑ j, (coordDeriv i (fun y ↦ w y j) x * nabla j U x α +
          w x j * coordDeriv i (fun y ↦ nabla j U y α) x) := fun i ↦ by
      have hfd : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (fun y ↦ w y j * nabla j U y α) x :=
        fun j _ ↦ (hw j).mul (hd_nU j α)
      rw [coordDeriv_sum Finset.univ i hfd]
      exact Finset.sum_congr rfl fun j _ ↦ coordDeriv_mul i (hw j) (hd_nU j α)
    simp_rw [hd_sum, mulVec, dotProduct]
    have hswapG : ∀ i, (∑ β, Γ x i α β * ∑ j, w x j * nabla j U x β) =
        ∑ j, w x j * ∑ β, Γ x i α β * nabla j U x β := fun i ↦ by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [hswapG]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [nabla]
    simp only [mulVec, dotProduct]
    ring
  ext α
  simp only [Pi.sub_apply]
  rw [hexp_vec υ κ hκ α, hexp_vec κ υ hυ α]
  have hswap1 : (∑ i, ∑ j, κ x i * coordDeriv i (fun y ↦ υ y j) x * nabla j U x α) =
      ∑ j, ∑ i, κ x i * coordDeriv i (fun y ↦ υ y j) x * nabla j U x α := Finset.sum_comm
  have hswap2 : (∑ i, ∑ j, κ x i * υ x j * nabla i (nabla j U) x α) =
      ∑ i, ∑ j, υ x i * κ x j * nabla j (nabla i U) x α := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlie : fiberCovDeriv Γ (coordLieBracket υ κ) U x α =
      ∑ i, ∑ j, υ x i * coordDeriv i (fun y ↦ κ y j) x * nabla j U x α -
        ∑ j, ∑ i, κ x i * coordDeriv i (fun y ↦ υ y j) x * nabla j U x α := by
    simp only [fiberCovDeriv, coordLieBracket, nabla, Finset.sum_mul, sub_mul,
      Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  have hcurv : (curvaturePair (frameCurvature Γ) υ κ x *ᵥ U x) α =
      ∑ i, ∑ j, υ x i * κ x j * (nabla i (nabla j U) x α - nabla j (nabla i U) x α) := by
    simp_rw [hbasis, curvaturePair, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hswap1, hswap2, hlie, hcurv]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Antisymmetrization of a 4-tensor `T : α → β → γ → δ → ℝ` over its 4 indices `(α, β, γ, δ)` as
the sum over `Equiv.Perm (Fin 4)`. -/
def altFourTensor {d : ℕ}
    (T : Fin d ⊕ Fin d → Fin d ⊕ Fin d → Fin d ⊕ Fin d → Fin d ⊕ Fin d → ℝ)
    (α β γ δ : Fin d ⊕ Fin d) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    (let v : Fin 4 → Fin d ⊕ Fin d := ![α, β, γ, δ]
     T (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)))

/-- Definitional unfolding of `altFourTensor`. -/
theorem altFourTensor_def {d : ℕ}
    (T : Fin d ⊕ Fin d → Fin d ⊕ Fin d → Fin d ⊕ Fin d → Fin d ⊕ Fin d → ℝ)
    (α β γ δ : Fin d ⊕ Fin d) :
    altFourTensor T α β γ δ =
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (let v : Fin 4 → Fin d ⊕ Fin d := ![α, β, γ, δ]
         T (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))) := by rfl

/-- Deformed classical master equation system at a point `x` for a fiber metric `𝒢`, connection
`Γ`, curvature `R`, dual anchor `ρtilde^{α i}`, and 3-form/trivector coefficients `C^{α β γ}`
(Eq. (2.18) of `arXiv:2106.09601v1`). -/
def SatisfiesDeformedMasterAt {d : ℕ}
    (𝒢 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (R : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (ρtilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d) ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → Fin d ⊕ Fin d → Fin d ⊕ Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ((ρtilde x)ᵀ * 𝒢 x * ρtilde x = 0) ∧
  (∀ α β : Fin d ⊕ Fin d, ∀ k : Fin d,
    let T := fun α' β' ↦ (∑ γ, ∑ μ, 𝒢 x γ μ * ρtilde x γ k * C x μ α' β') +
      2 * ∑ j : Fin d, ρtilde x β' j *
        (coordDeriv j (fun y ↦ ρtilde y α' k) x + ∑ γ, Γ x j α' γ * ρtilde x γ k)
    T α β - T β α = 0) ∧
  (∀ α β γ δ : Fin d ⊕ Fin d,
    altFourTensor (fun a b c d' ↦
      (3⁻¹ : ℝ) * ∑ i : Fin d, ρtilde x a i *
        (coordDeriv i (fun y ↦ C y b c d') x + 3 * ∑ σ, Γ x i b σ * C x σ c d') +
      (4⁻¹ : ℝ) * ∑ σ, ∑ μ, C x a b σ * 𝒢 x σ μ * C x μ c d' +
      ∑ i, ∑ j, ∑ ρ₁, R x i j c ρ₁ * (𝒢 x)⁻¹ ρ₁ d' * ρtilde x a i * ρtilde x b j) α β γ δ = 0)

/-- Definitional unfolding of `SatisfiesDeformedMasterAt`. -/
theorem satisfiesDeformedMasterAt_def {d : ℕ}
    (𝒢 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (R : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (ρtilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d) ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → Fin d ⊕ Fin d → Fin d ⊕ Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesDeformedMasterAt 𝒢 Γ R ρtilde C x =
      (((ρtilde x)ᵀ * 𝒢 x * ρtilde x = 0) ∧
      (∀ α β : Fin d ⊕ Fin d, ∀ k : Fin d,
        let T := fun α' β' ↦ (∑ γ, ∑ μ, 𝒢 x γ μ * ρtilde x γ k * C x μ α' β') +
          2 * ∑ j : Fin d, ρtilde x β' j *
            (coordDeriv j (fun y ↦ ρtilde y α' k) x + ∑ γ, Γ x j α' γ * ρtilde x γ k)
        T α β - T β α = 0) ∧
      (∀ α β γ δ : Fin d ⊕ Fin d,
        altFourTensor (fun a b c d' ↦
          (3⁻¹ : ℝ) * ∑ i : Fin d, ρtilde x a i *
            (coordDeriv i (fun y ↦ C y b c d') x + 3 * ∑ σ, Γ x i b σ * C x σ c d') +
          (4⁻¹ : ℝ) * ∑ σ, ∑ μ, C x a b σ * 𝒢 x σ μ * C x μ c d' +
          ∑ i, ∑ j, ∑ ρ₁, R x i j c ρ₁ * (𝒢 x)⁻¹ ρ₁ d' * ρtilde x a i * ρtilde x b j)
          α β γ δ = 0)) := by
  rfl

/-- Pullback solution theorem (Eq. (2.19) of `arXiv:2106.09601v1`): for a constant canonical
dual anchor `ρtilde_can` satisfying `ρtilde_canᵀ η ρtilde_can = 0`, any `C²` invertible frame `ℰ`
produces the deformed solution `ρtilde' y = (ℰ y)⁻¹ * ρtilde_can` and `C = 0` solving
`SatisfiesDeformedMasterAt (fun y ↦ frameMetric (ℰ y)) (frameConnMatrix ℰ) (frameCurvature _)
ρtilde' 0 x`. -/
theorem satisfiesDeformedMasterAt_pullback_zero {d : ℕ}
    {ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {ρtilde_can : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ}
    (hcan : ρtilde_canᵀ * splitPairingMatrix d * ρtilde_can = 0)
    {x : EuclideanSpace ℝ (Fin d)}
    (hℰ : ∀ α β, ContDiffAt ℝ 2 (fun y ↦ ℰ y α β) x) (hdet : IsUnit (ℰ x).det) :
    SatisfiesDeformedMasterAt
      (fun y ↦ frameMetric (ℰ y))
      (frameConnMatrix ℰ)
      (frameCurvature (frameConnMatrix ℰ))
      (fun y ↦ (ℰ y)⁻¹ * ρtilde_can)
      0 x := by
  have hℰ1 : ∀ α β, ContDiffAt ℝ 1 (fun y ↦ ℰ y α β) x :=
    fun α β ↦ (hℰ α β).of_le (by norm_num)
  have hd_inv : ∀ α β, DifferentiableAt ℝ (fun y ↦ (ℰ y)⁻¹ α β) x :=
    fun α β ↦ (contDiffAt_matrix_inv hℰ1 hdet α β).differentiableAt one_ne_zero
  have h1 : ((ℰ x)⁻¹ * ρtilde_can)ᵀ * frameMetric (ℰ x) * ((ℰ x)⁻¹ * ρtilde_can) = 0 := by
    have hleft : ((ℰ x)⁻¹)ᵀ * (ℰ x)ᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv (ℰ x) hdet, transpose_one]
    have hright : ℰ x * (ℰ x)⁻¹ = 1 := mul_nonsing_inv (ℰ x) hdet
    calc ((ℰ x)⁻¹ * ρtilde_can)ᵀ * frameMetric (ℰ x) * ((ℰ x)⁻¹ * ρtilde_can)
        = ρtilde_canᵀ * ((((ℰ x)⁻¹)ᵀ * (ℰ x)ᵀ) *
            (splitPairingMatrix d * ((ℰ x * (ℰ x)⁻¹) * ρtilde_can))) := by
          simp only [frameMetric_def, transpose_mul, Matrix.mul_assoc]
      _ = ρtilde_canᵀ * (splitPairingMatrix d * ρtilde_can) := by
          rw [hleft, hright, Matrix.one_mul, Matrix.one_mul]
      _ = ρtilde_canᵀ * splitPairingMatrix d * ρtilde_can := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := hcan
  have hcov : ∀ j α k, coordDeriv j (fun y ↦ ((ℰ y)⁻¹ * ρtilde_can) α k) x +
      ∑ γ, frameConnMatrix ℰ x j α γ * ((ℰ x)⁻¹ * ρtilde_can) γ k = 0 := fun j α k ↦ by
    have hrew : (fun y ↦ ((ℰ y)⁻¹ * ρtilde_can) α k) =
        fun y ↦ ∑ μ, (ℰ y)⁻¹ α μ * ρtilde_can μ k := by ext y; simp [Matrix.mul_apply]
    have hfd : ∀ μ ∈ Finset.univ, DifferentiableAt ℝ (fun y ↦ (ℰ y)⁻¹ α μ * ρtilde_can μ k) x :=
      fun μ _ ↦ (hd_inv α μ).mul (differentiableAt_const _)
    rw [hrew, coordDeriv_sum Finset.univ j hfd]
    have hterm : ∀ μ, coordDeriv j (fun y ↦ (ℰ y)⁻¹ α μ * ρtilde_can μ k) x =
        coordDeriv j (fun y ↦ (ℰ y)⁻¹ α μ) x * ρtilde_can μ k := fun μ ↦ by
      have hm := coordDeriv_mul j (hd_inv α μ) (differentiableAt_const (ρtilde_can μ k))
      rw [coordDeriv_const, mul_zero, add_zero] at hm; exact hm
    simp_rw [hterm]
    have hinv_j : Matrix.of (fun α' μ ↦ coordDeriv j (fun y ↦ (ℰ y)⁻¹ α' μ) x) * ρtilde_can +
        frameConnMatrix ℰ x j * ((ℰ x)⁻¹ * ρtilde_can) = 0 := by
      rw [coordDeriv_matrix_inv hℰ1 hdet j, frameConnMatrix_def, Matrix.neg_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, neg_add_cancel]
    simpa [Matrix.add_apply, Matrix.mul_apply] using congr_fun (congr_fun hinv_j α) k
  refine ⟨h1, fun α β k ↦ ?_, fun α β γ δ ↦ ?_⟩
  · simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hcov, mul_zero, sub_self]
  · simp only [frameCurvature_frameConnMatrix_eq_zero hℰ hdet, Matrix.zero_apply, mul_zero,
      zero_mul, add_zero, Pi.zero_apply, coordDeriv_const, Finset.sum_const_zero, altFourTensor]

end Papers.arxiv_2106_09601
