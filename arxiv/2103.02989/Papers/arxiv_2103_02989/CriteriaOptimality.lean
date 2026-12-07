module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Pázman, Markus Hainy, Werner G.
   Müller, "A convex approach to optimum design of experiments with correlated observations",
   arXiv:2103.02989, https://arxiv.org/abs/2103.02989. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02989.CuttingPlane
public import Papers.arxiv_2103_02989.EquivalenceTheorem

import PaperLib.Statistics.OptimalDesign.AOptimal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global D- and A-Optimality Specializations, Uniqueness, Joint Non-Vacuity, and Counterexamples

This module connects the global nonnegative D-optimality (`dRootCriterion`) and A-optimality
(`invTraceInvCriterion`) criteria directly to the virtual-noise concavity theorem, optimal
information-matrix uniqueness, maximizer existence, the injective `n`-tuple equivalence theorem,
the quantitative `(κ / n) * δ` suboptimality bound, and Kelley's cutting-plane algorithm,
following Pázman, Hainy, and Müller (`arXiv:2103.02989v3`, Sections 2.1, 2.3–2.5, Section 3.1,
Appendix A.2, and Appendix A.6):

1. **Concrete D- and A-optimality theorems on `Ξ` and information-matrix uniqueness**: proves
   closed-form regressor-weighted gradient matrices `equivGMatrix_dRootCriterion` and
   `equivGMatrix_invTraceInvCriterion`, polytope concavity (`concaveOn_dRootCriterion_infoMatrix`,
   `concaveOn_invTraceInvCriterion_infoMatrix`), optimal information-matrix uniqueness for
   strictly concave criteria (`infoMatrix_eq_of_isMaxOn_of_strictConcaveOn_posDef`,
   `kieferInfoMatrix_eq_of_isMaxOn_of_strictConcaveOn`, `infoMatrix_eq_of_isMaxOn_dRootCriterion`,
   `strictConcaveOn_negTraceInvCriterion`, `infoMatrix_eq_of_isMaxOn_invTraceInvCriterion`),
   maximizer existence (`exists_isMaxOn_dRootCriterion_infoMatrix`,
   `exists_isMaxOn_invTraceInvCriterion_infoMatrix`), full equivalence characterizations
   (`isMaxOn_dRootCriterion_infoMatrix_iff`, `isMaxOn_invTraceInvCriterion_infoMatrix_iff`), and
   sharp `(κ / n) * δ` suboptimality bounds (`sSup_dRootCriterion_infoMatrix_sub_smul_le`,
   `sSup_invTraceInvCriterion_infoMatrix_sub_smul_le`).
2. **Joint multi-parameter correlated non-vacuity and cutting-plane LP witness**: proves
   `exists_correlated_dRoot_and_invTraceInv_optimal_designs` and
   `exists_correlated_cuttingPlane_witness` on `X = Fin 4`, `P = Fin 2`, and `n = 2`, exhibiting a
   non-diagonal positive-definite covariance matrix `C`, tuning parameter `0 < κ < minEigenvalue C`,
   and full-rank two-parameter linear regression matrix `F` on which both `dRootCriterion` and
   `invTraceInvCriterion` attain nonsingular positive maxima and the cutting-plane epigraph LP,
   sandwich bounds, stopping guarantee, and D-optimality Taylor formula are jointly realized.
3. **Multi-parameter (`P = Fin 2`, `n = 2`) `dRootCriterion` counterexamples**: proves
   `exists_isMaxOn_dRootCriterion_not_unrestricted_tuple` and
   `exists_dRootCriterion_not_unscaled_suboptimality_bound` on genuine correlated positive-definite
   models with full-column-rank `3 × 2` regressor matrices.

## Main declarations

- `Papers.«arxiv-2103.02989».equivGMatrix_dRootCriterion`,
  `Papers.«arxiv-2103.02989».equivGMatrix_invTraceInvCriterion`.
- `Papers.«arxiv-2103.02989».infoMatrix_eq_of_isMaxOn_of_strictConcaveOn_posDef`,
  `Papers.«arxiv-2103.02989».kieferInfoMatrix_eq_of_isMaxOn_of_strictConcaveOn`,
  `Papers.«arxiv-2103.02989».infoMatrix_eq_of_isMaxOn_dRootCriterion`,
  `Papers.«arxiv-2103.02989».strictConcaveOn_negTraceInvCriterion`,
  `Papers.«arxiv-2103.02989».infoMatrix_eq_of_isMaxOn_invTraceInvCriterion`.
- `Papers.«arxiv-2103.02989».concaveOn_dRootCriterion_infoMatrix`,
  `Papers.«arxiv-2103.02989».exists_isMaxOn_dRootCriterion_infoMatrix`,
  `Papers.«arxiv-2103.02989».isMaxOn_dRootCriterion_infoMatrix_iff`,
  `Papers.«arxiv-2103.02989».sSup_dRootCriterion_infoMatrix_sub_smul_le`.
- `Papers.«arxiv-2103.02989».concaveOn_invTraceInvCriterion_infoMatrix`,
  `Papers.«arxiv-2103.02989».exists_isMaxOn_invTraceInvCriterion_infoMatrix`,
  `Papers.«arxiv-2103.02989».isMaxOn_invTraceInvCriterion_infoMatrix_iff`,
  `Papers.«arxiv-2103.02989».sSup_invTraceInvCriterion_infoMatrix_sub_smul_le`.
- `Papers.«arxiv-2103.02989».exists_correlated_dRoot_and_invTraceInv_optimal_designs`,
  `Papers.«arxiv-2103.02989».exists_correlated_cuttingPlane_witness`,
  `Papers.«arxiv-2103.02989».exists_isMaxOn_dRootCriterion_not_unrestricted_tuple`,
  `Papers.«arxiv-2103.02989».exists_dRootCriterion_not_unscaled_suboptimality_bound`.

## Source correspondence

Corresponds to `phm.tex` (`arXiv:2103.02989v3`):
- Section 2.1 (lines 179–180), Section 2.3, Theorem 1 (`\label{concav}`, lines 289–306),
  Section 2.4 (`\label{subsec:design_algorithm}`, `\label{linear_Taylor_formula}`, lines 320–466),
  Section 2.5, Theorem 2 (`\label{equivt1}`, `\label{equiv1}`, `\label{equiv1_delta}`,
  `\label{equiv1_phi}`, lines 471–508), Section 3.1 (lines 556–562), Appendix A.2 (lines 923–944),
  and Appendix A.6, Example 4 (lines 1400–1404).

## Formalization notes

1. **Distinctness of `n`-tuples (`phm.tex`, lines 489–505, `arXiv:2103.02989v3`)**: even for the
   canonical multi-parameter D-optimality criterion `dRootCriterion` (`p = 2`, `n = 2`) with
   correlated positive-definite `C` and full-column-rank `F`, an optimal design can violate the
   unrestricted `n`-tuple inequality on repeated tuples; see
   `exists_isMaxOn_dRootCriterion_not_unrestricted_tuple`.
2. **Prefactor `κ / n` in the `δ`-bound (`phm.tex`, lines 498–505 and 941–943)**: for
   `dRootCriterion` (`p = 2`, `n = 2`) with `2 < κ < minEigenvalue C`, the unscaled `- δ` bound can
   fail even when the `δ`-relaxed sensitivity bound holds for all `2`-tuples `z : Fin 2 → Fin 3`,
   while the `(κ / n) * δ` bound holds; see
   `exists_dRootCriterion_not_unscaled_suboptimality_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02989

open Filter Set Topology
open scoped Matrix

/-! ### 1. Global D- and A-Optimality Concavity and Equivalence Specializations -/

section GlobalCriteriaTheorems

variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]

/-- Regressor-weighted gradient matrix `G(ξ)` for `dRootCriterion` at any design `ξ` with
positive-definite `infoMatrix C F κ n ξ`:
`G(ξ) = ((card P)⁻¹ * dRootCriterion (M(ξ))) • (F * M(ξ)⁻¹ * Fᵀ)`. -/
theorem equivGMatrix_dRootCriterion {C : Matrix X X ℝ} {F : Matrix X P ℝ} {κ : ℝ} {n : ℕ}
    {ξ : X → ℝ} (hM : (infoMatrix C F κ n ξ).PosDef) :
    equivGMatrix dRootCriterion C F κ n ξ =
      ((Fintype.card P : ℝ)⁻¹ * dRootCriterion (infoMatrix C F κ n ξ)) •
        (F * (infoMatrix C F κ n ξ)⁻¹ * Fᵀ) := by
  rw [equivGMatrix_def, matrixGrad_dRootCriterion hM, Matrix.mul_smul, Matrix.smul_mul]

/-- Regressor-weighted gradient matrix `G(ξ)` for `invTraceInvCriterion` on a nonempty parameter
space `P` at any design `ξ` with positive-definite `infoMatrix C F κ n ξ`. -/
theorem equivGMatrix_invTraceInvCriterion [Nonempty P] {C : Matrix X X ℝ} {F : Matrix X P ℝ}
    {κ : ℝ} {n : ℕ} {ξ : X → ℝ} (hM : (infoMatrix C F κ n ξ).PosDef) :
    equivGMatrix invTraceInvCriterion C F κ n ξ =
      ((((infoMatrix C F κ n ξ)⁻¹).trace)⁻¹ ^ 2) •
        (F * ((infoMatrix C F κ n ξ)⁻¹ * (infoMatrix C F κ n ξ)⁻¹) * Fᵀ) := by
  rw [equivGMatrix_def, matrixGrad_invTraceInvCriterion hM, Matrix.mul_smul, Matrix.smul_mul]

/-- **Concavity of global D-optimality on `Ξ`**: when `0 < κ < minEigenvalue C hC` and `1 ≤ n`,
`ξ ↦ dRootCriterion (infoMatrix C F κ n ξ)` is concave on `designPolytope X n`. -/
theorem concaveOn_dRootCriterion_infoMatrix [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) :
    ConcaveOn ℝ (designPolytope X n) (fun ξ ↦ dRootCriterion (infoMatrix C F κ n ξ)) :=
  concaveOn_comp_infoMatrix_of_nonneg hC F hκ₀ hκ hn concaveOn_dRootCriterion
    fun M _ ↦ dRootCriterion_nonneg M

/-- **Existence of global D-optimal designs on `Ξ`**: when `C.PosDef`, `0 < κ`, and
`1 ≤ n ≤ Fintype.card X`, `dRootCriterion ∘ infoMatrix C F κ n` attains its maximum on
`designPolytope X n`. -/
theorem exists_isMaxOn_dRootCriterion_infoMatrix {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (hcard : n ≤ Fintype.card X) :
    ∃ ξ₀ ∈ designPolytope X n,
      IsMaxOn (fun ξ ↦ dRootCriterion (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₀ :=
  exists_isMaxOn_comp_infoMatrix hC F hκ hn hcard continuousOn_dRootCriterion

/-- **Equivalence theorem for global D-optimality (`dRootCriterion`)**: on nonempty `X` and `P`
with `0 < κ < minEigenvalue C hC`, `1 ≤ n`, and at least one nonsingular design in
`designPolytope X n`, a design `ξ_bar ∈ designPolytope X n` is `dRootCriterion`-optimal on
`designPolytope X n` if and only if `infoMatrix C F κ n ξ_bar` is nonsingular and every injective
`n`-tuple `z : Fin n → X` satisfies the virtual-noise sensitivity bound. -/
theorem isMaxOn_dRootCriterion_infoMatrix_iff [Nonempty X] [Nonempty P] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∃ ξ₀ ∈ designPolytope X n, IsUnit (infoMatrix C F κ n ξ₀))
    {ξ_bar : X → ℝ} (hξ : ξ_bar ∈ designPolytope X n) :
    IsMaxOn (fun ξ ↦ dRootCriterion (infoMatrix C F κ n ξ)) (designPolytope X n) ξ_bar ↔
      IsUnit (infoMatrix C F κ n ξ_bar) ∧
        ∀ z : Fin n → X, Function.Injective z →
          (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity dRootCriterion C F κ n ξ_bar (z i) ≤
            ∑ x : X, ξ_bar x * equivSensitivity dRootCriterion C F κ n ξ_bar x := by
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  have hpos_val : ∃ ξ₀ ∈ designPolytope X n, 0 < dRootCriterion (infoMatrix C F κ n ξ₀) := by
    obtain ⟨ξ₀, hξ₀, hu₀⟩ := hpos
    have hpsd₀ := posSemidef_infoMatrix hC_pd F hκ₀.le hξ₀
    have hpd₀ : (infoMatrix C F κ n ξ₀).PosDef := hpsd₀.posDef_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu₀))
    exact ⟨ξ₀, hξ₀, dRootCriterion_pos hpd₀⟩
  exact isMaxOn_comp_infoMatrix_iff_isUnit_and_forall_injective hC F hκ₀ hκ hn
    concaveOn_dRootCriterion (fun M _ ↦ dRootCriterion_nonneg M)
    (fun _ _ hnot ↦ dRootCriterion_of_not_isUnit hnot)
    (fun _ hM ↦ differentiableAt_dRootCriterion hM) hpos_val hξ

/-- **Quantitative `(κ / n) * δ` suboptimality bound for `dRootCriterion`**: if every injective
`n`-tuple `z : Fin n → X` satisfies the `δ`-relaxed sensitivity inequality at a nonsingular design
`ξ_bar ∈ designPolytope X n`, then `sSup - (κ / n) * δ ≤ dRootCriterion (M(ξ_bar))`. -/
theorem sSup_dRootCriterion_infoMatrix_sub_smul_le [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) {ξ_bar : X → ℝ} (hξ : ξ_bar ∈ designPolytope X n)
    (hM : IsUnit (infoMatrix C F κ n ξ_bar)) {δ : ℝ}
    (hδ : ∀ z : Fin n → X, Function.Injective z →
      (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity dRootCriterion C F κ n ξ_bar (z i) ≤
        ∑ x : X, ξ_bar x * equivSensitivity dRootCriterion C F κ n ξ_bar x + δ) :
    sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F κ n ξ)) '' designPolytope X n) -
        (κ / (n : ℝ)) * δ ≤
      dRootCriterion (infoMatrix C F κ n ξ_bar) :=
  sSup_comp_infoMatrix_sub_smul_le_of_forall_injective hC F hκ₀ hκ hn concaveOn_dRootCriterion
    (fun M _ ↦ dRootCriterion_nonneg M) (fun _ hM ↦ differentiableAt_dRootCriterion hM) hξ hM hδ

/-- **Concavity of global A-optimality on `Ξ`**: when `0 < κ < minEigenvalue C hC` and `1 ≤ n`,
`ξ ↦ invTraceInvCriterion (infoMatrix C F κ n ξ)` is concave on `designPolytope X n`. -/
theorem concaveOn_invTraceInvCriterion_infoMatrix [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) :
    ConcaveOn ℝ (designPolytope X n) (fun ξ ↦ invTraceInvCriterion (infoMatrix C F κ n ξ)) :=
  concaveOn_comp_infoMatrix_of_nonneg hC F hκ₀ hκ hn concaveOn_invTraceInvCriterion
    fun M _ ↦ invTraceInvCriterion_nonneg M

/-- **Existence of global A-optimal designs on `Ξ`**: when `C.PosDef`, `0 < κ`, and
`1 ≤ n ≤ Fintype.card X`, `invTraceInvCriterion ∘ infoMatrix C F κ n` attains its maximum on
`designPolytope X n`. -/
theorem exists_isMaxOn_invTraceInvCriterion_infoMatrix {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (hcard : n ≤ Fintype.card X) :
    ∃ ξ₀ ∈ designPolytope X n,
      IsMaxOn (fun ξ ↦ invTraceInvCriterion (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₀ :=
  exists_isMaxOn_comp_infoMatrix hC F hκ hn hcard continuousOn_invTraceInvCriterion

/-- **Equivalence theorem for global A-optimality (`invTraceInvCriterion`)**: on nonempty `X` and
`P` with `0 < κ < minEigenvalue C hC`, `1 ≤ n`, and at least one nonsingular design in
`designPolytope X n`, a design `ξ_bar ∈ designPolytope X n` is `invTraceInvCriterion`-optimal on
`designPolytope X n` if and only if `infoMatrix C F κ n ξ_bar` is nonsingular and every injective
`n`-tuple `z : Fin n → X` satisfies the virtual-noise sensitivity bound. -/
theorem isMaxOn_invTraceInvCriterion_infoMatrix_iff [Nonempty X] [Nonempty P] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∃ ξ₀ ∈ designPolytope X n, IsUnit (infoMatrix C F κ n ξ₀))
    {ξ_bar : X → ℝ} (hξ : ξ_bar ∈ designPolytope X n) :
    IsMaxOn (fun ξ ↦ invTraceInvCriterion (infoMatrix C F κ n ξ)) (designPolytope X n) ξ_bar ↔
      IsUnit (infoMatrix C F κ n ξ_bar) ∧
        ∀ z : Fin n → X, Function.Injective z →
          (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity invTraceInvCriterion C F κ n ξ_bar (z i) ≤
            ∑ x : X, ξ_bar x * equivSensitivity invTraceInvCriterion C F κ n ξ_bar x := by
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  have hpos_val :
      ∃ ξ₀ ∈ designPolytope X n, 0 < invTraceInvCriterion (infoMatrix C F κ n ξ₀) := by
    obtain ⟨ξ₀, hξ₀, hu₀⟩ := hpos
    have hpsd₀ := posSemidef_infoMatrix hC_pd F hκ₀.le hξ₀
    have hpd₀ : (infoMatrix C F κ n ξ₀).PosDef := hpsd₀.posDef_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu₀))
    exact ⟨ξ₀, hξ₀, invTraceInvCriterion_pos hpd₀⟩
  exact isMaxOn_comp_infoMatrix_iff_isUnit_and_forall_injective hC F hκ₀ hκ hn
    concaveOn_invTraceInvCriterion (fun M _ ↦ invTraceInvCriterion_nonneg M)
    (fun _ _ hnot ↦ invTraceInvCriterion_of_not_isUnit hnot)
    (fun _ hM ↦ differentiableAt_invTraceInvCriterion hM) hpos_val hξ

/-- **Quantitative `(κ / n) * δ` suboptimality bound for `invTraceInvCriterion`**: if every
injective `n`-tuple `z : Fin n → X` satisfies the `δ`-relaxed sensitivity inequality at a
nonsingular design `ξ_bar ∈ designPolytope X n`, then
`sSup - (κ / n) * δ ≤ invTraceInvCriterion (M(ξ_bar))`. -/
theorem sSup_invTraceInvCriterion_infoMatrix_sub_smul_le [Nonempty X] [Nonempty P]
    {C : Matrix X X ℝ} (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hM : IsUnit (infoMatrix C F κ n ξ_bar)) {δ : ℝ}
    (hδ : ∀ z : Fin n → X, Function.Injective z →
      (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity invTraceInvCriterion C F κ n ξ_bar (z i) ≤
        ∑ x : X, ξ_bar x * equivSensitivity invTraceInvCriterion C F κ n ξ_bar x + δ) :
    sSup ((fun ξ ↦ invTraceInvCriterion (infoMatrix C F κ n ξ)) '' designPolytope X n) -
        (κ / (n : ℝ)) * δ ≤
      invTraceInvCriterion (infoMatrix C F κ n ξ_bar) :=
  sSup_comp_infoMatrix_sub_smul_le_of_forall_injective hC F hκ₀ hκ hn
    concaveOn_invTraceInvCriterion (fun M _ ↦ invTraceInvCriterion_nonneg M)
    (fun _ hM ↦ differentiableAt_invTraceInvCriterion hM) hξ hM hδ

end GlobalCriteriaTheorems

section OptimalInfoMatrixUniqueness

/-- **Uniqueness of the optimal information matrix on the positive-definite cone**: if
`0 < κ < minEigenvalue C hC`, `1 ≤ n`, and `Φ` is strictly concave and Loewner-monotone on
`{M : Matrix P P ℝ | M.PosDef}`, then any two maximizers `ξ₁, ξ₂ ∈ designPolytope X n` whose
information matrices are positive definite satisfy `infoMatrix C F κ n ξ₁ = infoMatrix C F κ n ξ₂`.
-/
theorem infoMatrix_eq_of_isMaxOn_of_strictConcaveOn_posDef {X P : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [Finite P] {C : Matrix X X ℝ} (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_strict : StrictConcaveOn ℝ {M : Matrix P P ℝ | M.PosDef} Φ)
    (hΦ_mono : ∀ ⦃A B : Matrix P P ℝ⦄, A.PosDef → B.PosDef → (B - A).PosSemidef → Φ A ≤ Φ B)
    {ξ₁ ξ₂ : X → ℝ} (hξ₁ : ξ₁ ∈ designPolytope X n) (hξ₂ : ξ₂ ∈ designPolytope X n)
    (hM₁ : (infoMatrix C F κ n ξ₁).PosDef) (hM₂ : (infoMatrix C F κ n ξ₂).PosDef)
    (hmax₁ : IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₁)
    (hmax₂ : IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₂) :
    infoMatrix C F κ n ξ₁ = infoMatrix C F κ n ξ₂ := by
  cases nonempty_fintype P
  by_contra hne
  let ξm : X → ℝ := (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hξm : ξm ∈ designPolytope X n :=
    convex_designPolytope X n hξ₁ hξ₂ hhalf_pos.le hhalf_pos.le hhalf_sum
  have hMlin : ((1 / 2 : ℝ) • infoMatrix C F κ n ξ₁ +
      (1 / 2 : ℝ) • infoMatrix C F κ n ξ₂).PosDef :=
    (hM₁.smul hhalf_pos).add (hM₂.smul hhalf_pos)
  have hloew := posSemidef_infoMatrix_combo_sub hC F hκ₀ hκ hn hξ₁ hξ₂
    hhalf_pos.le hhalf_pos.le hhalf_sum
  have hMm : (infoMatrix C F κ n ξm).PosDef := by
    simpa only [add_sub_cancel] using hMlin.add_posSemidef hloew
  have hstrict : (1 / 2 : ℝ) • Φ (infoMatrix C F κ n ξ₁) +
      (1 / 2 : ℝ) • Φ (infoMatrix C F κ n ξ₂) <
      Φ ((1 / 2 : ℝ) • infoMatrix C F κ n ξ₁ + (1 / 2 : ℝ) • infoMatrix C F κ n ξ₂) :=
    hΦ_strict.2 hM₁ hM₂ hne hhalf_pos hhalf_pos hhalf_sum
  have hmono : Φ ((1 / 2 : ℝ) • infoMatrix C F κ n ξ₁ +
      (1 / 2 : ℝ) • infoMatrix C F κ n ξ₂) ≤ Φ (infoMatrix C F κ n ξm) :=
    hΦ_mono hMlin hMm hloew
  have hle₁₂ : Φ (infoMatrix C F κ n ξ₂) ≤ Φ (infoMatrix C F κ n ξ₁) := hmax₁ hξ₂
  have hle₂₁ : Φ (infoMatrix C F κ n ξ₁) ≤ Φ (infoMatrix C F κ n ξ₂) := hmax₂ hξ₁
  have hlem : Φ (infoMatrix C F κ n ξm) ≤ Φ (infoMatrix C F κ n ξ₁) := hmax₁ hξm
  simp only [smul_eq_mul] at hstrict
  linarith

/-- **Uncorrelated Kiefer optimal information-matrix uniqueness**: for any convex set
`S : Set (X → ℝ)` and any criterion `Φ` strictly concave on `{M : Matrix P P ℝ | M.PosDef}`,
any two maximizers `ξ₁, ξ₂ ∈ S` of `fun ξ ↦ Φ (kieferInfoMatrix F ξ)` with positive-definite
information matrices share the exact same information matrix
`kieferInfoMatrix F ξ₁ = kieferInfoMatrix F ξ₂`. -/
theorem kieferInfoMatrix_eq_of_isMaxOn_of_strictConcaveOn {X P : Type*} [Fintype X]
    (F : Matrix X P ℝ) {S : Set (X → ℝ)} (hS : Convex ℝ S) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_strict : StrictConcaveOn ℝ {M : Matrix P P ℝ | M.PosDef} Φ)
    {ξ₁ ξ₂ : X → ℝ} (hξ₁ : ξ₁ ∈ S) (hξ₂ : ξ₂ ∈ S)
    (hM₁ : (kieferInfoMatrix F ξ₁).PosDef) (hM₂ : (kieferInfoMatrix F ξ₂).PosDef)
    (hmax₁ : IsMaxOn (fun ξ ↦ Φ (kieferInfoMatrix F ξ)) S ξ₁)
    (hmax₂ : IsMaxOn (fun ξ ↦ Φ (kieferInfoMatrix F ξ)) S ξ₂) :
    kieferInfoMatrix F ξ₁ = kieferInfoMatrix F ξ₂ := by
  by_contra hne
  let ξm : X → ℝ := (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hξm : ξm ∈ S := hS hξ₁ hξ₂ hhalf_pos.le hhalf_pos.le hhalf_sum
  have hMlin_eq : kieferInfoMatrix F ξm =
      (1 / 2 : ℝ) • kieferInfoMatrix F ξ₁ + (1 / 2 : ℝ) • kieferInfoMatrix F ξ₂ := by
    simp only [ξm, kieferInfoMatrix_add, kieferInfoMatrix_smul]
  have hstrict : (1 / 2 : ℝ) • Φ (kieferInfoMatrix F ξ₁) +
      (1 / 2 : ℝ) • Φ (kieferInfoMatrix F ξ₂) <
      Φ ((1 / 2 : ℝ) • kieferInfoMatrix F ξ₁ + (1 / 2 : ℝ) • kieferInfoMatrix F ξ₂) :=
    hΦ_strict.2 hM₁ hM₂ hne hhalf_pos hhalf_pos hhalf_sum
  rw [← hMlin_eq] at hstrict
  have hle₁₂ : Φ (kieferInfoMatrix F ξ₂) ≤ Φ (kieferInfoMatrix F ξ₁) := hmax₁ hξ₂
  have hle₂₁ : Φ (kieferInfoMatrix F ξ₁) ≤ Φ (kieferInfoMatrix F ξ₂) := hmax₂ hξ₁
  have hlem : Φ (kieferInfoMatrix F ξm) ≤ Φ (kieferInfoMatrix F ξ₁) := hmax₁ hξm
  simp only [smul_eq_mul] at hstrict
  linarith

/-- **Uniqueness of the D-optimal information matrix**: when `0 < κ < minEigenvalue C hC`, `1 ≤ n`,
and `designPolytope X n` contains a nonsingular design, any two `dRootCriterion`-optimal designs
`ξ₁, ξ₂ ∈ designPolytope X n` satisfy `infoMatrix C F κ n ξ₁ = infoMatrix C F κ n ξ₂`. -/
theorem infoMatrix_eq_of_isMaxOn_dRootCriterion {X P : Type*} [Fintype X] [DecidableEq X]
    [Fintype P] [DecidableEq P] [Nonempty X] [Nonempty P] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∃ ξ₀ ∈ designPolytope X n, IsUnit (infoMatrix C F κ n ξ₀))
    {ξ₁ ξ₂ : X → ℝ} (hξ₁ : ξ₁ ∈ designPolytope X n) (hξ₂ : ξ₂ ∈ designPolytope X n)
    (hmax₁ : IsMaxOn (fun ξ ↦ dRootCriterion (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₁)
    (hmax₂ : IsMaxOn (fun ξ ↦ dRootCriterion (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₂) :
    infoMatrix C F κ n ξ₁ = infoMatrix C F κ n ξ₂ := by
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  have hpos_val : ∃ ξ₀ ∈ designPolytope X n, 0 < dRootCriterion (infoMatrix C F κ n ξ₀) := by
    obtain ⟨ξ₀, hξ₀, hu₀⟩ := hpos
    have hpd₀ : (infoMatrix C F κ n ξ₀).PosDef :=
      (posSemidef_infoMatrix hC_pd F hκ₀.le hξ₀).posDef_iff_det_ne_zero.mpr
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu₀))
    exact ⟨ξ₀, hξ₀, dRootCriterion_pos hpd₀⟩
  have hu₁ := isUnit_infoMatrix_of_isMaxOn hC_pd hκ₀.le
    (fun _ _ hnot ↦ dRootCriterion_of_not_isUnit hnot) hpos_val hξ₁ hmax₁
  have hu₂ := isUnit_infoMatrix_of_isMaxOn hC_pd hκ₀.le
    (fun _ _ hnot ↦ dRootCriterion_of_not_isUnit hnot) hpos_val hξ₂ hmax₂
  have hM₁ : (infoMatrix C F κ n ξ₁).PosDef :=
    (posSemidef_infoMatrix hC_pd F hκ₀.le hξ₁).posDef_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu₁))
  have hM₂ : (infoMatrix C F κ n ξ₂).PosDef :=
    (posSemidef_infoMatrix hC_pd F hκ₀.le hξ₂).posDef_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu₂))
  by_contra hne
  have hval_eq : dRootCriterion (infoMatrix C F κ n ξ₁) =
      dRootCriterion (infoMatrix C F κ n ξ₂) :=
    le_antisymm (hmax₂ hξ₁) (hmax₁ hξ₂)
  have hp_pos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hdet_eq : (infoMatrix C F κ n ξ₁).det = (infoMatrix C F κ n ξ₂).det := by
    have hpow := congrArg (fun t : ℝ ↦ t ^ (Fintype.card P : ℝ)) hval_eq
    rw [dRootCriterion_of_posSemidef hM₁.posSemidef, dRootCriterion_of_posSemidef hM₂.posSemidef,
      ← Real.rpow_mul hM₁.det_pos.le, ← Real.rpow_mul hM₂.det_pos.le,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
    exact hpow
  let ξm : X → ℝ := (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂
  let M_avg : Matrix P P ℝ := (1 / 2 : ℝ) • infoMatrix C F κ n ξ₁ +
    (1 / 2 : ℝ) • infoMatrix C F κ n ξ₂
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hξm : ξm ∈ designPolytope X n :=
    convex_designPolytope X n hξ₁ hξ₂ hhalf_pos.le hhalf_pos.le hhalf_sum
  have hM_avg : M_avg.PosDef := (hM₁.smul hhalf_pos).add (hM₂.smul hhalf_pos)
  have hlog_strict : (1 / 2 : ℝ) • logDetCriterion (infoMatrix C F κ n ξ₁) +
      (1 / 2 : ℝ) • logDetCriterion (infoMatrix C F κ n ξ₂) < logDetCriterion M_avg :=
    strictConcaveOn_logDetCriterion.2 hM₁ hM₂ hne hhalf_pos hhalf_pos hhalf_sum
  have hlog_lt : Real.log (infoMatrix C F κ n ξ₁).det < Real.log M_avg.det := by
    simp only [logDetCriterion_def, smul_eq_mul] at hlog_strict
    linarith [congrArg Real.log hdet_eq]
  have hdet_lt : (infoMatrix C F κ n ξ₁).det < M_avg.det :=
    (Real.log_lt_log_iff hM₁.det_pos hM_avg.det_pos).mp hlog_lt
  have hdroot_lt : dRootCriterion (infoMatrix C F κ n ξ₁) < dRootCriterion M_avg := by
    rw [dRootCriterion_of_posSemidef hM₁.posSemidef, dRootCriterion_of_posSemidef hM_avg.posSemidef]
    exact Real.rpow_lt_rpow hM₁.det_pos.le hdet_lt (inv_pos.mpr hp_pos)
  have hdroot_le : dRootCriterion M_avg ≤ dRootCriterion (infoMatrix C F κ n ξm) :=
    loewner_mono_of_concaveOn_nonneg concaveOn_dRootCriterion
      (fun M _ ↦ dRootCriterion_nonneg M) hM_avg.posSemidef
      (posSemidef_infoMatrix_combo_sub hC F hκ₀ hκ hn hξ₁ hξ₂ hhalf_pos.le hhalf_pos.le hhalf_sum)
  have hlem : dRootCriterion (infoMatrix C F κ n ξm) ≤ dRootCriterion (infoMatrix C F κ n ξ₁) :=
    hmax₁ hξm
  linarith

/-- `negTraceInvCriterion` (`M ↦ -(M⁻¹).trace`) is strictly concave on the positive-definite cone
`{M : Matrix P P ℝ | M.PosDef}`. -/
theorem strictConcaveOn_negTraceInvCriterion {P : Type*} [Fintype P] [DecidableEq P] :
    StrictConcaveOn ℝ {M : Matrix P P ℝ | M.PosDef} negTraceInvCriterion := by
  convert (Matrix.strictConvexOn_trace_inv_posDef (ι := P)).neg using 1
  ext M
  exact negTraceInvCriterion_def M

/-- **Uniqueness of the A-optimal information matrix**: when `0 < κ < minEigenvalue C hC`, `1 ≤ n`,
and `designPolytope X n` contains a nonsingular design, any two `invTraceInvCriterion`-optimal
designs `ξ₁, ξ₂ ∈ designPolytope X n` satisfy
`infoMatrix C F κ n ξ₁ = infoMatrix C F κ n ξ₂`. -/
theorem infoMatrix_eq_of_isMaxOn_invTraceInvCriterion {X P : Type*} [Fintype X] [DecidableEq X]
    [Fintype P] [DecidableEq P] [Nonempty X] [Nonempty P] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∃ ξ₀ ∈ designPolytope X n, IsUnit (infoMatrix C F κ n ξ₀))
    {ξ₁ ξ₂ : X → ℝ} (hξ₁ : ξ₁ ∈ designPolytope X n) (hξ₂ : ξ₂ ∈ designPolytope X n)
    (hmax₁ :
      IsMaxOn (fun ξ ↦ invTraceInvCriterion (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₁)
    (hmax₂ :
      IsMaxOn (fun ξ ↦ invTraceInvCriterion (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₂) :
    infoMatrix C F κ n ξ₁ = infoMatrix C F κ n ξ₂ := by
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  have hpos_val :
      ∃ ξ₀ ∈ designPolytope X n, 0 < invTraceInvCriterion (infoMatrix C F κ n ξ₀) := by
    obtain ⟨ξ₀, hξ₀, hu₀⟩ := hpos
    have hpd₀ : (infoMatrix C F κ n ξ₀).PosDef :=
      (posSemidef_infoMatrix hC_pd F hκ₀.le hξ₀).posDef_iff_det_ne_zero.mpr
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu₀))
    exact ⟨ξ₀, hξ₀, invTraceInvCriterion_pos hpd₀⟩
  have hu₁ := isUnit_infoMatrix_of_isMaxOn hC_pd hκ₀.le
    (fun _ _ hnot ↦ invTraceInvCriterion_of_not_isUnit hnot) hpos_val hξ₁ hmax₁
  have hu₂ := isUnit_infoMatrix_of_isMaxOn hC_pd hκ₀.le
    (fun _ _ hnot ↦ invTraceInvCriterion_of_not_isUnit hnot) hpos_val hξ₂ hmax₂
  have hM₁ : (infoMatrix C F κ n ξ₁).PosDef :=
    (posSemidef_infoMatrix hC_pd F hκ₀.le hξ₁).posDef_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu₁))
  have hM₂ : (infoMatrix C F κ n ξ₂).PosDef :=
    (posSemidef_infoMatrix hC_pd F hκ₀.le hξ₂).posDef_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu₂))
  by_contra hne
  have hval_eq : invTraceInvCriterion (infoMatrix C F κ n ξ₁) =
      invTraceInvCriterion (infoMatrix C F κ n ξ₂) :=
    le_antisymm (hmax₂ hξ₁) (hmax₁ hξ₂)
  have htr_eq : ((infoMatrix C F κ n ξ₁)⁻¹).trace = ((infoMatrix C F κ n ξ₂)⁻¹).trace := by
    rw [invTraceInvCriterion_of_posDef hM₁, invTraceInvCriterion_of_posDef hM₂] at hval_eq
    exact inv_inj.mp hval_eq
  let ξm : X → ℝ := (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂
  let M_avg : Matrix P P ℝ := (1 / 2 : ℝ) • infoMatrix C F κ n ξ₁ +
    (1 / 2 : ℝ) • infoMatrix C F κ n ξ₂
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hξm : ξm ∈ designPolytope X n :=
    convex_designPolytope X n hξ₁ hξ₂ hhalf_pos.le hhalf_pos.le hhalf_sum
  have hM_avg : M_avg.PosDef := (hM₁.smul hhalf_pos).add (hM₂.smul hhalf_pos)
  have hneg_strict : (1 / 2 : ℝ) • negTraceInvCriterion (infoMatrix C F κ n ξ₁) +
      (1 / 2 : ℝ) • negTraceInvCriterion (infoMatrix C F κ n ξ₂) <
      negTraceInvCriterion M_avg :=
    strictConcaveOn_negTraceInvCriterion.2 hM₁ hM₂ hne hhalf_pos hhalf_pos hhalf_sum
  have htr_lt : (M_avg⁻¹).trace < ((infoMatrix C F κ n ξ₁)⁻¹).trace := by
    simp only [negTraceInvCriterion_def, htr_eq, smul_eq_mul] at hneg_strict
    linarith
  have htr_avg_pos : 0 < (M_avg⁻¹).trace := by
    have hpos_avg := invTraceInvCriterion_pos hM_avg
    rw [invTraceInvCriterion_of_posDef hM_avg] at hpos_avg
    exact inv_pos.mp hpos_avg
  have hinv_lt : invTraceInvCriterion (infoMatrix C F κ n ξ₁) < invTraceInvCriterion M_avg := by
    rw [invTraceInvCriterion_of_posDef hM₁, invTraceInvCriterion_of_posDef hM_avg]
    exact inv_strictAnti₀ htr_avg_pos htr_lt
  have hinv_le : invTraceInvCriterion M_avg ≤ invTraceInvCriterion (infoMatrix C F κ n ξm) :=
    loewner_mono_of_concaveOn_nonneg concaveOn_invTraceInvCriterion
      (fun M _ ↦ invTraceInvCriterion_nonneg M) hM_avg.posSemidef
      (posSemidef_infoMatrix_combo_sub hC F hκ₀ hκ hn hξ₁ hξ₂ hhalf_pos.le hhalf_pos.le hhalf_sum)
  have hlem : invTraceInvCriterion (infoMatrix C F κ n ξm) ≤
      invTraceInvCriterion (infoMatrix C F κ n ξ₁) := hmax₁ hξm
  linarith

end OptimalInfoMatrixUniqueness

/-! ### 2. Joint Multi-Parameter Non-Vacuity and `dRootCriterion` Counterexamples -/

section WitnessesAndCounterexamples

private lemma posDef_diagAddConst_sub_smul {N : ℕ} {d : Fin N → ℝ} {b μ : ℝ}
    (hd : ∀ i : Fin N, μ < d i) (hb : 0 ≤ b) :
    ((Matrix.of fun i j : Fin N ↦ (if i = j then d i else 0) + b) -
      μ • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ_psd : J.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext; simp [J], fun x ↦ ?_⟩
    have hsq : star x ⬝ᵥ (J *ᵥ x) = (∑ i : Fin N, x i) ^ 2 := by
      simp only [J, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul,
        ← Finset.sum_mul, sq]
    rw [hsq]
    exact sq_nonneg _
  have hdecomp : (Matrix.of fun i j : Fin N ↦ (if i = j then d i else 0) + b) -
      μ • (1 : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.diagonal (fun i ↦ d i - μ) + b • J := by
    ext i j
    by_cases hij : i = j
    · simp [J, hij]; ring
    · simp [J, hij]
  rw [hdecomp]
  exact (Matrix.PosDef.diagonal fun i ↦ sub_pos.mpr (hd i)).add_posSemidef (hJ_psd.smul hb)

private lemma posDef_constDiagAddConst {N : ℕ} {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) :
    (Matrix.of fun i j : Fin N ↦ (if i = j then d else 0) + b).PosDef := by
  simpa using posDef_diagAddConst_sub_smul (N := N) (d := fun _ ↦ d) (b := b) (μ := 0)
    (fun _ ↦ hd) hb

private lemma lt_minEigenvalue_constDiagAddConst {N : ℕ} [NeZero N] {d b κ : ℝ}
    (hC : (Matrix.of fun i j : Fin N ↦ (if i = j then d else 0) + b).PosDef)
    (hκ : κ < d) (hb : 0 ≤ b) :
    κ < minEigenvalue (Matrix.of fun i j : Fin N ↦ (if i = j then d else 0) + b) hC.isHermitian :=
  (posDef_sub_smul_one_iff_lt_minEigenvalue hC.isHermitian).mp
    (posDef_diagAddConst_sub_smul (N := N) (d := fun _ ↦ d) (b := b) (μ := κ)
      (fun _ ↦ hκ) hb)

private lemma rpow_half_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ ((2 : ℝ)⁻¹) = a := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  norm_num

private lemma dRootCriterion_fin2_of_det_eq_sq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) {a : ℝ} (ha : 0 ≤ a) (hdet : M.det = a ^ 2) :
    dRootCriterion M = a := by
  rw [dRootCriterion_of_posSemidef hM, Fintype.card_fin, hdet]
  exact rpow_half_sq ha

private lemma equivSensitivity_dRoot_fin2_eq {C : Matrix (Fin 3) (Fin 3) ℝ}
    {F : Matrix (Fin 3) (Fin 2) ℝ} {κ : ℝ} {n : ℕ} {ξ : Fin 3 → ℝ}
    (hM : (infoMatrix C F κ n ξ).PosDef) (x : Fin 3) :
    equivSensitivity dRootCriterion C F κ n ξ x =
      ((2 : ℝ)⁻¹ * dRootCriterion (infoMatrix C F κ n ξ)) *
        (auxTMatrix C κ n ξ * (F * (infoMatrix C F κ n ξ)⁻¹ * Fᵀ) *
          (auxTMatrix C κ n ξ)ᵀ) x x := by
  rw [equivSensitivity_def, equivGMatrix_dRootCriterion hM, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

private def witnessFin4Cov : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (3 : ℝ) else 0) + 1

private def witnessFin4DesignMat : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ if j = 0 then 1 else (i.val : ℝ)

private lemma injective_witnessFin4DesignMat : Function.Injective witnessFin4DesignMat.mulVec := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp only [witnessFin4DesignMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    one_mul, zero_mul, add_zero] at h0 h1
  rw [funext_iff, Fin.forall_fin_two]
  exact ⟨h0, by linarith⟩

/-- **Joint multi-parameter correlated non-vacuity (`X = Fin 4`, `P = Fin 2`, `n = 2`)**: there
exist a correlated positive-definite covariance matrix `C` (`C 0 1 ≠ 0`), full-column-rank
two-parameter linear regression matrix `F`, and `0 < κ < minEigenvalue C` such that both
`dRootCriterion` and `invTraceInvCriterion` are concave on `designPolytope (Fin 4) 2` and attain
nonsingular strictly positive maxima `ξ_D, ξ_A ∈ designPolytope (Fin 4) 2` satisfying the injective
`2`-tuple sensitivity characterization and bounding all exact `2`-point designs from above. -/
theorem exists_correlated_dRoot_and_invTraceInv_optimal_designs :
    ∃ (C : Matrix (Fin 4) (Fin 4) ℝ) (hC : C.PosDef) (F : Matrix (Fin 4) (Fin 2) ℝ) (κ : ℝ)
      (ξ_D ξ_A : Fin 4 → ℝ),
      C 0 1 ≠ 0 ∧ Function.Injective F.mulVec ∧
      0 < κ ∧ κ < minEigenvalue C hC.isHermitian ∧
      ConcaveOn ℝ (designPolytope (Fin 4) 2) (fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) ∧
      ConcaveOn ℝ (designPolytope (Fin 4) 2)
        (fun ξ ↦ invTraceInvCriterion (infoMatrix C F κ 2 ξ)) ∧
      ξ_D ∈ designPolytope (Fin 4) 2 ∧ IsUnit (infoMatrix C F κ 2 ξ_D) ∧
      0 < dRootCriterion (infoMatrix C F κ 2 ξ_D) ∧
      IsMaxOn (fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) (designPolytope (Fin 4) 2) ξ_D ∧
      (∀ z : Fin 2 → Fin 4, Function.Injective z →
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, equivSensitivity dRootCriterion C F κ 2 ξ_D (z i) ≤
          ∑ x : Fin 4, ξ_D x * equivSensitivity dRootCriterion C F κ 2 ξ_D x) ∧
      (∀ T : Finset (Fin 4), T.card = 2 →
        dRootCriterion (exactInfoMatrix C F T) ≤ dRootCriterion (infoMatrix C F κ 2 ξ_D)) ∧
      ξ_A ∈ designPolytope (Fin 4) 2 ∧ IsUnit (infoMatrix C F κ 2 ξ_A) ∧
      0 < invTraceInvCriterion (infoMatrix C F κ 2 ξ_A) ∧
      IsMaxOn (fun ξ ↦ invTraceInvCriterion (infoMatrix C F κ 2 ξ))
        (designPolytope (Fin 4) 2) ξ_A ∧
      (∀ z : Fin 2 → Fin 4, Function.Injective z →
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, equivSensitivity invTraceInvCriterion C F κ 2 ξ_A (z i) ≤
          ∑ x : Fin 4, ξ_A x * equivSensitivity invTraceInvCriterion C F κ 2 ξ_A x) ∧
      (∀ T : Finset (Fin 4), T.card = 2 →
        invTraceInvCriterion (exactInfoMatrix C F T) ≤
          invTraceInvCriterion (infoMatrix C F κ 2 ξ_A)) := by
  let C : Matrix (Fin 4) (Fin 4) ℝ := witnessFin4Cov
  let F : Matrix (Fin 4) (Fin 2) ℝ := witnessFin4DesignMat
  have hC : C.PosDef := posDef_constDiagAddConst (by norm_num) (by norm_num)
  have hκ_lt : (1 : ℝ) < minEigenvalue C hC.isHermitian :=
    lt_minEigenvalue_constDiagAddConst hC (by norm_num) (by norm_num)
  have hF_inj : Function.Injective F.mulVec := injective_witnessFin4DesignMat
  have hu_pos : uniformDesign (Fin 4) ∈ posDesignSet (Fin 4) 2 :=
    uniformDesign_mem_posDesignSet (by decide) (by decide)
  have hpos_unit : ∃ ξ₀ ∈ designPolytope (Fin 4) 2, IsUnit (infoMatrix C F 1 2 ξ₀) :=
    ⟨uniformDesign (Fin 4), posDesignSet_subset_designPolytope _ _ hu_pos,
      isUnit_infoMatrix_of_mem_posDesignSet hC zero_le_one hu_pos hF_inj⟩
  obtain ⟨ξ_D, hξ_D, hmax_D⟩ :=
    exists_isMaxOn_dRootCriterion_infoMatrix hC F zero_lt_one (n := 2) (by decide) (by decide)
  obtain ⟨ξ_A, hξ_A, hmax_A⟩ :=
    exists_isMaxOn_invTraceInvCriterion_infoMatrix hC F zero_lt_one (n := 2) (by decide)
      (by decide)
  obtain ⟨hu_D, hinj_D⟩ := (isMaxOn_dRootCriterion_infoMatrix_iff hC.isHermitian F zero_lt_one
    hκ_lt (by decide) hpos_unit hξ_D).mp hmax_D
  obtain ⟨hu_A, hinj_A⟩ := (isMaxOn_invTraceInvCriterion_infoMatrix_iff hC.isHermitian F
    zero_lt_one hκ_lt (by decide) hpos_unit hξ_A).mp hmax_A
  have hpd_D : (infoMatrix C F 1 2 ξ_D).PosDef :=
    (posSemidef_infoMatrix hC F zero_le_one hξ_D).posDef_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu_D))
  have hpd_A : (infoMatrix C F 1 2 ξ_A).PosDef :=
    (posSemidef_infoMatrix hC F zero_le_one hξ_A).posDef_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu_A))
  exact ⟨C, hC, F, 1, ξ_D, ξ_A, by simp [C, witnessFin4Cov], hF_inj, zero_lt_one, hκ_lt,
    concaveOn_dRootCriterion_infoMatrix hC.isHermitian F zero_lt_one hκ_lt (by decide),
    concaveOn_invTraceInvCriterion_infoMatrix hC.isHermitian F zero_lt_one hκ_lt (by decide),
    hξ_D, hu_D, dRootCriterion_pos hpd_D, hmax_D, hinj_D,
    fun _ hT ↦ comp_exactInfoMatrix_le_of_isMaxOn (by decide) hmax_D hT,
    hξ_A, hu_A, invTraceInvCriterion_pos hpd_A, hmax_A, hinj_A,
    fun _ hT ↦ comp_exactInfoMatrix_le_of_isMaxOn (by decide) hmax_A hT⟩

/-- **Joint multi-parameter correlated cutting-plane LP witness (`X = Fin 4`, `P = Fin 2`,
`n = 2`)**: exhibits a non-diagonal positive-definite covariance matrix `C` (`C 0 1 ≠ 0`),
full-column-rank two-parameter regressor matrix `F`, `0 < κ < minEigenvalue C`, `ε = 1 / 8 > 0`,
a nonempty finite cut set `Ξ_k ⊆ epsDesignPolytope (Fin 4) 2 ε`, an epigraph LP maximizer
`(t_k, ξ_k)` realizing both sides of `isMaxOn_epigraph_cuttingPlaneModel`, the sandwich bounds
`0 < Ξ_k.sup' hΞk (dRootCriterion ∘ M) ≤ sSup ((dRootCriterion ∘ M) '' Ξ^ε) ≤ t_k`, the explicit
D-optimality Taylor identity `linearTaylorApprox_dRootCriterion`, and positive tolerances `δ, τ`
satisfying both the absolute and relative stopping guarantees. -/
theorem exists_correlated_cuttingPlane_witness :
    ∃ (C : Matrix (Fin 4) (Fin 4) ℝ) (hC : C.PosDef) (F : Matrix (Fin 4) (Fin 2) ℝ) (κ ε : ℝ)
      (Ξ_k : Finset (Fin 4 → ℝ)) (hΞk : Ξ_k.Nonempty) (t_k : ℝ) (ξ_k : Fin 4 → ℝ) (δ τ : ℝ),
      C 0 1 ≠ 0 ∧ Function.Injective F.mulVec ∧
      0 < κ ∧ κ < minEigenvalue C hC.isHermitian ∧
      0 < ε ∧ (↑Ξ_k : Set (Fin 4 → ℝ)) ⊆ epsDesignPolytope (Fin 4) 2 ε ∧
      (∀ μ ∈ Ξ_k,
        IsUnit (infoMatrix C F κ 2 μ) ∧ DifferentiableAt ℝ dRootCriterion (infoMatrix C F κ 2 μ)) ∧
      (let lpFeasible : Set (ℝ × (Fin 4 → ℝ)) :=
        {p | 0 ≤ p.1 ∧
          (∀ μ ∈ Ξ_k, p.1 ≤ linearTaylorApprox dRootCriterion C F κ 2 μ p.2) ∧
          p.2 ∈ epsDesignPolytope (Fin 4) 2 ε};
        ((t_k, ξ_k) ∈ lpFeasible ∧ IsMaxOn Prod.fst lpFeasible (t_k, ξ_k)) ∧
        (ξ_k ∈ epsDesignPolytope (Fin 4) 2 ε ∧
          t_k = cuttingPlaneModel dRootCriterion C F κ 2 Ξ_k hΞk ξ_k ∧
          IsMaxOn (cuttingPlaneModel dRootCriterion C F κ 2 Ξ_k hΞk)
            (epsDesignPolytope (Fin 4) 2 ε) ξ_k)) ∧
      0 < Ξ_k.sup' hΞk (fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) ∧
      Ξ_k.sup' hΞk (fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) ≤
        sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) ''
          epsDesignPolytope (Fin 4) 2 ε) ∧
      sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) '' epsDesignPolytope (Fin 4) 2 ε) ≤
        t_k ∧
      (∀ μ ∈ Ξ_k, ∀ ξ ∈ epsDesignPolytope (Fin 4) 2 ε,
        linearTaylorApprox dRootCriterion C F κ 2 μ ξ =
          ((Fᵀ * (auxHMatrix C κ 2 μ)⁻¹ * F).det ^ (2 : ℝ)⁻¹) *
            (1 + (κ / ((2 : ℝ) * 2)) *
              ∑ x : Fin 4,
                ((auxHMatrix C κ 2 μ)⁻¹ x ⬝ᵥ
                  ((F * (Fᵀ * (auxHMatrix C κ 2 μ)⁻¹ * F)⁻¹ * Fᵀ) *ᵥ
                    (fun y ↦ (auxHMatrix C κ 2 μ)⁻¹ y x))) *
                  ((ξ x - μ x) / (μ x) ^ 2))) ∧
      0 < δ ∧
      sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) '' epsDesignPolytope (Fin 4) 2 ε) -
        Ξ_k.sup' hΞk (fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) < δ ∧
      0 < τ ∧
      sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) '' epsDesignPolytope (Fin 4) 2 ε) -
        Ξ_k.sup' hΞk (fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) ≤
          τ * Ξ_k.sup' hΞk (fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) := by
  let C : Matrix (Fin 4) (Fin 4) ℝ := witnessFin4Cov
  let F : Matrix (Fin 4) (Fin 2) ℝ := witnessFin4DesignMat
  have hC : C.PosDef := posDef_constDiagAddConst (by norm_num) (by norm_num)
  have hκ_lt : (1 : ℝ) < minEigenvalue C hC.isHermitian :=
    lt_minEigenvalue_constDiagAddConst hC (by norm_num) (by norm_num)
  have hF_inj : Function.Injective F.mulVec := injective_witnessFin4DesignMat
  let ε : ℝ := 1 / 8
  have hε : (0 : ℝ) < ε := by norm_num
  let u0 : Fin 4 → ℝ := uniformDesign (Fin 4)
  have hu0_mem : u0 ∈ epsDesignPolytope (Fin 4) 2 ε :=
    mem_epsDesignPolytope_iff.mpr
      ⟨uniformDesign_mem_designPolytope (by decide) (by decide),
        fun _ ↦ by dsimp [u0]; rw [uniformDesign_apply, Fintype.card_fin]; norm_num⟩
  let Ξ_k : Finset (Fin 4 → ℝ) := {u0}
  have hΞk : Ξ_k.Nonempty := Finset.singleton_nonempty u0
  have hΞ_sub : (↑Ξ_k : Set (Fin 4 → ℝ)) ⊆ epsDesignPolytope (Fin 4) 2 ε := by
    intro μ hμ
    rw [Finset.mem_coe, Finset.mem_singleton] at hμ
    exact hμ ▸ hu0_mem
  have hΞ_info : ∀ μ ∈ Ξ_k,
      IsUnit (infoMatrix C F 1 2 μ) ∧ DifferentiableAt ℝ dRootCriterion (infoMatrix C F 1 2 μ) := by
    intro μ hμ
    have hμ_pos : μ ∈ posDesignSet (Fin 4) 2 := epsDesignPolytope_subset_posDesignSet hε (hΞ_sub hμ)
    have hpd : (infoMatrix C F 1 2 μ).PosDef :=
      posDef_infoMatrix_of_mem_posDesignSet hC zero_le_one hμ_pos hF_inj
    exact ⟨hpd.isUnit, differentiableAt_dRootCriterion hpd⟩
  have hΦ_diff : ∀ μ ∈ Ξ_k, DifferentiableAt ℝ dRootCriterion (infoMatrix C F 1 2 μ) :=
    fun μ hμ ↦ (hΞ_info μ hμ).2
  have hne_eps : (epsDesignPolytope (Fin 4) 2 ε).Nonempty := ⟨u0, hu0_mem⟩
  obtain ⟨ξ_k, hξ_k, hmax_cp⟩ :=
    exists_isMaxOn_cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk hne_eps
  let t_k : ℝ := cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk ξ_k
  have hep_iff := isMaxOn_epigraph_cuttingPlaneModel hC.isHermitian F zero_lt_one hκ_lt
    (by decide) concaveOn_dRootCriterion (fun M _ ↦ dRootCriterion_nonneg M) hε hΞk hΞ_sub
    hΦ_diff t_k ξ_k
  have hep_right : ξ_k ∈ epsDesignPolytope (Fin 4) 2 ε ∧
      t_k = cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk ξ_k ∧
      IsMaxOn (cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk)
        (epsDesignPolytope (Fin 4) 2 ε) ξ_k :=
    ⟨hξ_k, rfl, hmax_cp⟩
  have hep_pair :
      (let lpFeasible : Set (ℝ × (Fin 4 → ℝ)) :=
        {p | 0 ≤ p.1 ∧
          (∀ μ ∈ Ξ_k, p.1 ≤ linearTaylorApprox dRootCriterion C F 1 2 μ p.2) ∧
          p.2 ∈ epsDesignPolytope (Fin 4) 2 ε};
      ((t_k, ξ_k) ∈ lpFeasible ∧ IsMaxOn Prod.fst lpFeasible (t_k, ξ_k)) ∧
      (ξ_k ∈ epsDesignPolytope (Fin 4) 2 ε ∧
        t_k = cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk ξ_k ∧
        IsMaxOn (cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk)
          (epsDesignPolytope (Fin 4) 2 ε) ξ_k)) :=
    ⟨hep_iff.mpr hep_right, hep_right⟩
  have hsup_pos : 0 < Ξ_k.sup' hΞk (fun ξ ↦ dRootCriterion (infoMatrix C F 1 2 ξ)) := by
    have hu0_pd : (infoMatrix C F 1 2 u0).PosDef :=
      posDef_infoMatrix_of_mem_posDesignSet hC zero_le_one
        (epsDesignPolytope_subset_posDesignSet hε hu0_mem) hF_inj
    exact lt_of_lt_of_le (dRootCriterion_pos hu0_pd)
      (Finset.le_sup' (fun ξ ↦ dRootCriterion (infoMatrix C F 1 2 ξ))
        (Finset.mem_singleton_self u0))
  have hlower : Ξ_k.sup' hΞk (fun ξ ↦ dRootCriterion (infoMatrix C F 1 2 ξ)) ≤
      sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F 1 2 ξ)) ''
        epsDesignPolytope (Fin 4) 2 ε) :=
    sup_cuts_le_sSup_epsDesignPolytope hC F zero_lt_one (by decide)
      continuousOn_dRootCriterion hΞk hΞ_sub
  have hsSup_cp_eq :
      sSup (cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk '' epsDesignPolytope (Fin 4) 2 ε) =
        t_k := by
    have hbdd_cp : BddAbove
        (cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk '' epsDesignPolytope (Fin 4) 2 ε) :=
      ((isCompact_epsDesignPolytope (Fin 4) 2 ε).image
        (continuous_cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk)).bddAbove
    apply le_antisymm
    · refine csSup_le ⟨t_k, mem_image_of_mem _ hξ_k⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hmax_cp hξ
    · exact le_csSup hbdd_cp (mem_image_of_mem _ hξ_k)
  have hupper :
      sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F 1 2 ξ)) '' epsDesignPolytope (Fin 4) 2 ε) ≤
        t_k := by
    simpa only [hsSup_cp_eq] using
      sSup_epsDesignPolytope_le_sSup_cuttingPlaneModel hC.isHermitian F zero_lt_one hκ_lt
        (by decide) concaveOn_dRootCriterion (fun M _ ↦ dRootCriterion_nonneg M) hε hΞk hΞ_sub
        hΦ_diff
  have htaylor : ∀ μ ∈ Ξ_k, ∀ ξ ∈ epsDesignPolytope (Fin 4) 2 ε,
      linearTaylorApprox dRootCriterion C F 1 2 μ ξ =
        ((Fᵀ * (auxHMatrix C 1 2 μ)⁻¹ * F).det ^ (2 : ℝ)⁻¹) *
          (1 + (1 / ((2 : ℝ) * 2)) *
            ∑ x : Fin 4,
              ((auxHMatrix C 1 2 μ)⁻¹ x ⬝ᵥ
                ((F * (Fᵀ * (auxHMatrix C 1 2 μ)⁻¹ * F)⁻¹ * Fᵀ) *ᵥ
                  (fun y ↦ (auxHMatrix C 1 2 μ)⁻¹ y x))) *
                ((ξ x - μ x) / (μ x) ^ 2)) := by
    intro μ hμ ξ _
    have hμ_pos : μ ∈ posDesignSet (Fin 4) 2 := epsDesignPolytope_subset_posDesignSet hε (hΞ_sub hμ)
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      linearTaylorApprox_dRootCriterion hC zero_le_one hμ_pos hF_inj ξ
  let bestCut : ℝ := Ξ_k.sup' hΞk (fun ξ ↦ dRootCriterion (infoMatrix C F 1 2 ξ))
  let δ : ℝ := (t_k - bestCut) + 1
  have hgap_nn : 0 ≤ t_k - bestCut := sub_nonneg.mpr (hlower.trans hupper)
  have hδ_pos : 0 < δ := by linarith
  have hδ_gap : sSup (cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk ''
      epsDesignPolytope (Fin 4) 2 ε) - bestCut < δ := by
    rw [hsSup_cp_eq]
    dsimp [δ]
    linarith
  have hstop_abs := sSup_epsDesignPolytope_sub_lt_of_gap_lt hC.isHermitian F zero_lt_one hκ_lt
    (by decide) concaveOn_dRootCriterion (fun M _ ↦ dRootCriterion_nonneg M) hε hΞk hΞ_sub
    hΦ_diff hδ_gap
  let τ : ℝ := (t_k - bestCut) / bestCut + 1
  have hτ_pos : 0 < τ := by
    have hdiv_nn : 0 ≤ (t_k - bestCut) / bestCut := div_nonneg hgap_nn hsup_pos.le
    linarith
  have hrel_le : (sSup (cuttingPlaneModel dRootCriterion C F 1 2 Ξ_k hΞk ''
      epsDesignPolytope (Fin 4) 2 ε) - bestCut) / bestCut ≤ τ := by
    rw [hsSup_cp_eq]
    dsimp [τ]
    linarith
  have hstop_rel := sSup_epsDesignPolytope_sub_le_of_rel_gap_le hC.isHermitian F zero_lt_one hκ_lt
    (by decide) concaveOn_dRootCriterion (fun M _ ↦ dRootCriterion_nonneg M) hε hΞk hΞ_sub
    hΦ_diff hsup_pos hrel_le
  exact ⟨C, hC, F, 1, ε, Ξ_k, hΞk, t_k, ξ_k, δ, τ, by simp [C, witnessFin4Cov], hF_inj, zero_lt_one,
    hκ_lt, hε, hΞ_sub, hΞ_info, hep_pair, hsup_pos, hlower, hupper, htaylor, hδ_pos, hstop_abs,
    hτ_pos, hstop_rel⟩

/-- **Multi-parameter `dRootCriterion` counterexample to unrestricted `n`-tuples**: on `X = Fin 3`,
`P = Fin 2`, and `n = 2`, there exist a correlated positive-definite covariance matrix `C`
(`C 0 1 ≠ 0`), full-column-rank `3 × 2` regressor matrix `F`, `0 < κ < minEigenvalue C`, and a
`dRootCriterion`-optimal design `ξ_bar ∈ designPolytope (Fin 3) 2` with nonsingular `M(ξ_bar)` such
that the repeated `2`-tuple `z = (2, 2)` strictly violates
`(1 / 2) ∑ i, h(z i, ξ_bar) ≤ ∑ x, ξ_bar x * h(x, ξ_bar)`. -/
theorem exists_isMaxOn_dRootCriterion_not_unrestricted_tuple :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.PosDef) (F : Matrix (Fin 3) (Fin 2) ℝ)
      (κ : ℝ) (ξ_bar : Fin 3 → ℝ),
      C 0 1 ≠ 0 ∧ Function.Injective F.mulVec ∧
      0 < κ ∧ κ < minEigenvalue C hC.isHermitian ∧
      ξ_bar ∈ designPolytope (Fin 3) 2 ∧ IsUnit (infoMatrix C F κ 2 ξ_bar) ∧
      0 < dRootCriterion (infoMatrix C F κ 2 ξ_bar) ∧
      IsMaxOn (fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) (designPolytope (Fin 3) 2) ξ_bar ∧
      ∃ z : Fin 2 → Fin 3,
        ∑ x : Fin 3, ξ_bar x * equivSensitivity dRootCriterion C F κ 2 ξ_bar x <
          (2 : ℝ)⁻¹ * ∑ i : Fin 2, equivSensitivity dRootCriterion C F κ 2 ξ_bar (z i) := by
  let d : Fin 3 → ℝ := ![4, 4, 1]
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (if i = j then d i else 0) + 1
  let F : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / 3 else 4 / 3)
    else if i = 1 then (if j = 0 then 3 else 0)
    else (if j = 0 then 0 else 3)
  let ξ_bar : Fin 3 → ℝ := exactDesignMeasure 2 ({1, 2} : Finset (Fin 3))
  have hC : C.PosDef := by
    simpa [C] using posDef_diagAddConst_sub_smul (N := 3) (d := d) (b := 1) (μ := 0)
      (fun i ↦ by fin_cases i <;> simp [d]) (by norm_num)
  have hκ_lt : (1 : ℝ) < minEigenvalue C hC.isHermitian := by
    rw [← posDef_sub_smul_one_iff_lt_minEigenvalue hC.isHermitian,
      Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, d], fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ ((C - (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) =
        3 * (x 0) ^ 2 + 3 * (x 1) ^ 2 + (x 0 + x 1 + x 2) ^ 2 := by
      simp [C, d, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [hquad]
    by_contra! hle
    have hsum : (x 0 + x 1 + x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1 + x 2)]
    have hx0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1 + x 2)]
    have hx1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1 + x 2)]
    have hx2 : x 2 = 0 := by nlinarith [sq_eq_zero_iff.mp hsum]
    exact hx (by ext i; fin_cases i <;> dsimp only <;> assumption)
  have hF_inj : Function.Injective F.mulVec := by
    intro u v huv
    have h1 := congrFun huv 1
    have h2 := congrFun huv 2
    simp only [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      one_ne_zero, ↓reduceIte] at h1 h2
    have h2' : (3 : ℝ) * u 1 = 3 * v 1 := by simpa using h2
    rw [funext_iff, Fin.forall_fin_two]
    exact ⟨by linarith, by linarith⟩
  have hξ : ξ_bar ∈ designPolytope (Fin 3) 2 :=
    (exactDesignMeasure_mem_designPolytope_iff (by decide) {1, 2}).mpr (by decide)
  have hT_eq : auxTMatrix C 1 2 ξ_bar = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 2 else if j = 1 then -(2 / 9) else -(8 / 9))
      else if i = 1 then (if j = 0 then 0 else if j = 1 then 4 / 9 else -(2 / 9))
      else (if j = 0 then 0 else if j = 1 then -(2 / 9) else 10 / 9) := by
    rw [auxTMatrix_def]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, d, ξ_bar, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM_eq : infoMatrix C F 1 2 ξ_bar = Matrix.of fun p q : Fin 2 ↦
      if p = 0 then (if q = 0 then 2 else -1) else (if q = 0 then -1 else 5) := by
    rw [← auxLMatrix_eq_infoMatrix_of_lt_minEigenvalue hC.isHermitian F zero_lt_one hκ_lt
      (by decide) hξ, auxLMatrix_def, ← transpose_auxTMatrix hC.isHermitian, hT_eq]
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [F, ξ_bar, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM_pd : (infoMatrix C F 1 2 ξ_bar).PosDef :=
    (posSemidef_infoMatrix hC F zero_le_one hξ).posDef_iff_det_ne_zero.mpr
      (by rw [hM_eq, Matrix.det_fin_two]; norm_num)
  have hM_inv : (infoMatrix C F 1 2 ξ_bar)⁻¹ = Matrix.of fun p q : Fin 2 ↦
      if p = 0 then (if q = 0 then 5 / 9 else 1 / 9) else (if q = 0 then 1 / 9 else 2 / 9) := by
    rw [hM_eq]; refine Matrix.inv_eq_right_inv ?_
    ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdRoot : dRootCriterion (infoMatrix C F 1 2 ξ_bar) = 3 := by
    refine dRootCriterion_fin2_of_det_eq_sq hM_pd.posSemidef (by norm_num) ?_
    rw [hM_eq, Matrix.det_fin_two]; norm_num
  have hh : ∀ x : Fin 3, equivSensitivity dRootCriterion C F 1 2 ξ_bar x =
      (![0, 4 / 3, 10 / 3] : Fin 3 → ℝ) x := by
    intro x
    rw [equivSensitivity_dRoot_fin2_eq hM_pd x, hdRoot, hM_inv, hT_eq]
    fin_cases x <;>
      simp [F, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  have hmax : IsMaxOn (fun ξ ↦ dRootCriterion (infoMatrix C F 1 2 ξ))
      (designPolytope (Fin 3) 2) ξ_bar := by
    rw [isMaxOn_comp_infoMatrix_iff_forall_finset_card hC.isHermitian F zero_lt_one hκ_lt
      (by decide) concaveOn_dRootCriterion (fun M _ ↦ dRootCriterion_nonneg M)
      (fun _ hM ↦ differentiableAt_dRootCriterion hM) hξ hM_pd.isUnit]
    intro T hT
    have hcases : T = {0, 1} ∨ T = {0, 2} ∨ T = {1, 2} := by decide +revert
    rcases hcases with rfl | rfl | rfl <;>
      simp [ξ_bar, Fin.sum_univ_three, hh] <;> norm_num
  refine ⟨C, hC, F, 1, ξ_bar, by simp [C], hF_inj, zero_lt_one, hκ_lt, hξ, hM_pd.isUnit,
    dRootCriterion_pos hM_pd, hmax, ⟨fun _ ↦ 2, ?_⟩⟩
  simp [ξ_bar, Fin.sum_univ_three, hh]; norm_num

/-- **Multi-parameter `dRootCriterion` counterexample to the unscaled `- δ` bound when `κ > n`**:
on `X = Fin 3`, `P = Fin 2`, and `n = 2`, there exist a correlated positive-definite covariance
matrix `C` (`C 0 1 ≠ 0`), full-column-rank `3 × 2` regressor matrix `F`, `κ = 15` with
`2 < κ < minEigenvalue C`, design `ξ_bar ∈ designPolytope (Fin 3) 2` with nonsingular `M(ξ_bar)`,
and `δ = 1 / 30 > 0` satisfying the unrestricted `2`-tuple `δ`-sensitivity bound for every
`z : Fin 2 → Fin 3`, while
`dRootCriterion (M(ξ_bar)) < sSup ((dRootCriterion ∘ M) '' designPolytope (Fin 3) 2) - δ`. -/
theorem exists_dRootCriterion_not_unscaled_suboptimality_bound :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.PosDef) (F : Matrix (Fin 3) (Fin 2) ℝ)
      (κ : ℝ) (ξ_bar : Fin 3 → ℝ) (δ : ℝ),
      C 0 1 ≠ 0 ∧ Function.Injective F.mulVec ∧
      0 < κ ∧ κ < minEigenvalue C hC.isHermitian ∧ ((2 : ℕ) : ℝ) < κ ∧
      ξ_bar ∈ designPolytope (Fin 3) 2 ∧ IsUnit (infoMatrix C F κ 2 ξ_bar) ∧
      0 < dRootCriterion (infoMatrix C F κ 2 ξ_bar) ∧ 0 < δ ∧
      (∀ z : Fin 2 → Fin 3,
        ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, equivSensitivity dRootCriterion C F κ 2 ξ_bar (z i) ≤
          ∑ x : Fin 3, ξ_bar x * equivSensitivity dRootCriterion C F κ 2 ξ_bar x + δ) ∧
      BddAbove ((fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) '' designPolytope (Fin 3) 2) ∧
      dRootCriterion (infoMatrix C F κ 2 ξ_bar) <
        sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F κ 2 ξ)) '' designPolytope (Fin 3) 2) - δ := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (if i = j then (16 : ℝ) else 0) + 10
  let F : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 0 then 0 else 1)
    else (if j = 0 then 0 else 2)
  let ξ_bar : Fin 3 → ℝ := exactDesignMeasure 2 ({0, 1} : Finset (Fin 3))
  let ξ_alt : Fin 3 → ℝ := exactDesignMeasure 2 ({0, 2} : Finset (Fin 3))
  have hC : C.PosDef := posDef_constDiagAddConst (by norm_num) (by norm_num)
  have hκ_pos : (0 : ℝ) < 15 := by norm_num
  have hκ_lt : (15 : ℝ) < minEigenvalue C hC.isHermitian :=
    lt_minEigenvalue_constDiagAddConst hC (by norm_num) (by norm_num)
  have hF_inj : Function.Injective F.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    ext j; fin_cases j <;> assumption
  have hξ : ξ_bar ∈ designPolytope (Fin 3) 2 :=
    (exactDesignMeasure_mem_designPolytope_iff (by decide) {0, 1}).mpr (by decide)
  have hξ_alt : ξ_alt ∈ designPolytope (Fin 3) 2 :=
    (exactDesignMeasure_mem_designPolytope_iff (by decide) {0, 2}).mpr (by decide)
  have hT_eq : auxTMatrix C 15 2 ξ_bar = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 13 / 144 else if j = 1 then -(5 / 144) else 0)
      else if i = 1 then (if j = 0 then -(5 / 144) else if j = 1 then 13 / 144 else 0)
      else (if j = 2 then 2 / 15 else -(1 / 27)) := by
    rw [auxTMatrix_def]; refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, ξ_bar, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hT_alt_eq : auxTMatrix C 15 2 ξ_alt = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 13 / 144 else if j = 2 then -(5 / 144) else 0)
      else if i = 2 then (if j = 0 then -(5 / 144) else if j = 2 then 13 / 144 else 0)
      else (if j = 1 then 2 / 15 else -(1 / 27)) := by
    rw [auxTMatrix_def]; refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, ξ_alt, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM_eq : infoMatrix C F 15 2 ξ_bar = Matrix.of fun p q : Fin 2 ↦
      if p = q then 13 / 288 else -(5 / 288) := by
    rw [← auxLMatrix_eq_infoMatrix_of_lt_minEigenvalue hC.isHermitian F hκ_pos hκ_lt (by decide)
      hξ, auxLMatrix_def, ← transpose_auxTMatrix hC.isHermitian, hT_eq]
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [F, ξ_bar, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM02_eq : exactInfoMatrix C F ({0, 2} : Finset (Fin 3)) = Matrix.of fun p q : Fin 2 ↦
      if p = 0 then (if q = 0 then 13 / 288 else -(10 / 288))
      else (if q = 0 then -(10 / 288) else 52 / 288) := by
    rw [← infoMatrix_exactDesignMeasure (n := 2) (by decide) C F 15 {0, 2},
      ← auxLMatrix_eq_infoMatrix_of_lt_minEigenvalue hC.isHermitian F hκ_pos hκ_lt (by decide)
        hξ_alt,
      auxLMatrix_def, ← transpose_auxTMatrix hC.isHermitian, hT_alt_eq]
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [F, ξ_alt, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM_pd : (infoMatrix C F 15 2 ξ_bar).PosDef :=
    (posSemidef_infoMatrix hC F hκ_pos.le hξ).posDef_iff_det_ne_zero.mpr
      (by rw [hM_eq, Matrix.det_fin_two]; norm_num)
  have hM_inv : (infoMatrix C F 15 2 ξ_bar)⁻¹ = Matrix.of fun p q : Fin 2 ↦
      if p = q then 26 else 10 := by
    rw [hM_eq]; refine Matrix.inv_eq_right_inv ?_
    ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdRoot_bar : dRootCriterion (infoMatrix C F 15 2 ξ_bar) = 1 / 24 := by
    refine dRootCriterion_fin2_of_det_eq_sq hM_pd.posSemidef (by norm_num) ?_
    rw [hM_eq, Matrix.det_fin_two]; norm_num
  have hdRoot_02 : dRootCriterion (exactInfoMatrix C F ({0, 2} : Finset (Fin 3))) = 1 / 12 := by
    refine dRootCriterion_fin2_of_det_eq_sq (posSemidef_exactInfoMatrix hC F {0, 2}) (by norm_num)
      ?_
    rw [hM02_eq, Matrix.det_fin_two]; norm_num
  have hh : ∀ x : Fin 3, equivSensitivity dRootCriterion C F 15 2 ξ_bar x =
      (![13 / 3456, 13 / 3456, 313 / 12150] : Fin 3 → ℝ) x := by
    intro x
    rw [equivSensitivity_dRoot_fin2_eq hM_pd x, hdRoot_bar, hM_inv, hT_eq]
    fin_cases x <;>
      simp [F, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  have hδ_all : ∀ z : Fin 2 → Fin 3,
      ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, equivSensitivity dRootCriterion C F 15 2 ξ_bar (z i) ≤
        ∑ x : Fin 3, ξ_bar x * equivSensitivity dRootCriterion C F 15 2 ξ_bar x + 1 / 30 := by
    intro z
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, hh]
    generalize z 0 = a
    generalize z 1 = b
    fin_cases a <;> fin_cases b <;> simp [ξ_bar] <;> norm_num
  have hbdd := bddAbove_comp_infoMatrix_of_forall_injective hC.isHermitian F hκ_pos hκ_lt
    (by decide) concaveOn_dRootCriterion (fun M _ ↦ dRootCriterion_nonneg M)
    (fun _ hM ↦ differentiableAt_dRootCriterion hM) hξ hM_pd.isUnit (fun z _ ↦ hδ_all z)
  have hsup_ge : 1 / 12 ≤
      sSup ((fun ξ ↦ dRootCriterion (infoMatrix C F 15 2 ξ)) '' designPolytope (Fin 3) 2) := by
    have hle := comp_exactInfoMatrix_le_sSup_designPolytope (C := C) (F := F) (κ := 15) (by decide)
      hbdd (by decide : ({0, 2} : Finset (Fin 3)).card = 2)
    rwa [hdRoot_02] at hle
  refine ⟨C, hC, F, 15, ξ_bar, 1 / 30, by simp [C], hF_inj, by norm_num, hκ_lt, by norm_num, hξ,
    hM_pd.isUnit, dRootCriterion_pos hM_pd, by norm_num, hδ_all, hbdd, ?_⟩
  linarith [hdRoot_bar, hsup_ge]

end WitnessesAndCounterexamples

end Papers.arxiv_2103_02989
