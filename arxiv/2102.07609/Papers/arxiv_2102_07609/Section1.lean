module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shvartsman, "On the Core of a Low
   Dimensional Set-Valued Mapping", arXiv:2102.07609v2, https://arxiv.org/abs/2102.07609
   (published in Rev. Mat. Iberoam. 2022, https://doi.org/10.4171/rmi/1334). Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.LipschitzSelection.Conjectures
public import PaperLib.Analysis.LipschitzSelection.Defs
public import PaperLib.Analysis.LipschitzSelection.Extension

import PaperLib.Analysis.BanachLocalTheory.GrunbaumProjection
import PaperLib.Analysis.LipschitzSelection.FinitenessPrinciple
import PaperLib.Analysis.LipschitzSelection.SegmentSelector

/-!
# Introduction, Definitions, and Finiteness Principles (`arXiv:2102.07609v2`, Section 1)

Transparent 1-to-1 recalls in `namespace Papers.arxiv_2102_07609` of Section 1 and Section 3
(Definition 3.1, Remark 3.2) of Pavel Shvartsman, *On the Core of a Low Dimensional
Set-Valued Mapping*, `arXiv:2102.07609v2`
(`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`). Only
`fefferman_shvartsman_finiteness_principle` and `exists_lipschitzSelection_of_isGammaCore` use
the sole imported allowlisted megatheorem `Metric.fefferman_shvartsman_finiteness_principle`; all
other declarations use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2102_07609

public section

open scoped NNReal ENNReal

/-! ### 1. Compact convex families, finiteness numbers, and Lipschitz selections -/

/-- Family `𝓚_m(X)` of nonempty compact convex subsets of `X` of affine dimension `≤ m`. -/
abbrev compactConvexDimLe (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (Set X) :=
  Metric.compactConvexDimLe m X

/-- Family `𝓚(X)` of all nonempty finite-dimensional compact convex subsets of `X`. -/
abbrev compactConvexFinDim (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (Set X) :=
  Metric.compactConvexFinDim X

/-- Finiteness exponent `ℓ(m, X) = min(m + 1, dim_ℝ X)` (Eq. (1.1)). -/
noncomputable abbrev finitenessExponent (m : ℕ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℕ :=
  Metric.finitenessExponent m X

/-- Finiteness number `N(m, X) = 2 ^ ℓ(m, X)` (Eq. (1.1)). -/
noncomputable abbrev finitenessNumber (m : ℕ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℕ :=
  Metric.finitenessNumber m X

/-- Extended-pseudometric Lipschitz seminorm `‖f‖_{Lip(M, X)}` valued in `ℝ≥0∞`. -/
noncomputable abbrev lipschitzESeminorm {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] (f : M → X) : ℝ≥0∞ :=
  Metric.lipschitzESeminorm f

/-- For every `0 < L`, `lipschitzESeminorm f ≤ L` holds if and only if `LipschitzWith L f`
(unlabelled display at lines 991–994). -/
theorem lipschitzESeminorm_le_iff_lipschitzWith {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] {f : M → X} {L : ℝ≥0} (hL : 0 < L) :
    lipschitzESeminorm f ≤ L ↔ LipschitzWith L f :=
  Metric.lipschitzESeminorm_le_iff_lipschitzWith hL

/-- Predicate that `f : M → X` is a `lam`-Lipschitz selection of `F : M → Set X`. -/
abbrev IsLipschitzSelection {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]
    (F : M → Set X) (lam : ℝ≥0) (f : M → X) : Prop :=
  Metric.IsLipschitzSelection F lam f

/-- Predicate that `F : M → Set X` admits a global `lam`-Lipschitz selection. -/
abbrev HasLipschitzSelection {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]
    (F : M → Set X) (lam : ℝ≥0) : Prop :=
  Metric.HasLipschitzSelection F lam

/-- Predicate that every `≤ N`-point subset of `M` admits a `lam`-Lipschitz selection of `F`. -/
abbrev HasFinsetLipschitzSelection {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]
    (F : M → Set X) (N : ℕ) (lam : ℝ≥0) : Prop :=
  Metric.HasFinsetLipschitzSelection F N lam

/-! ### 2. Cores, Hausdorff distance, balanced refinements, and Finiteness Principle -/

/-- Closed-ball Minkowski thickening `A + closedEBall 0 r` of `A : Set X`. -/
abbrev closedThickening {X : Type*} [NormedAddCommGroup X] (A : Set X) (r : ℝ≥0∞) : Set X :=
  Metric.closedThickening A r

/-- Predicate that `G` is a `γ`-core of `F` in `𝓚_m(X)` (Definition 1.3). -/
abbrev IsGammaCore {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (γ : ℝ≥0) (F G : M → Set X) : Prop :=
  Metric.IsGammaCore m γ F G

/-- Predicate that `G` is a core of `F` in `𝓚_m(X)` for some `γ > 0`. -/
abbrev IsCore {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (F G : M → Set X) : Prop :=
  Metric.IsCore m F G

/-- First-order `lam`-balanced refinement `𝓑_lam(F)` of `F : M → Set X`. -/
noncomputable abbrev balancedRefinement {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] (lam : ℝ≥0) (F : M → Set X) (x : M) : Set X :=
  Metric.balancedRefinement lam F x

/-- Iterated balanced refinement `F^[k]` along `lams` (Definition 1.6, Eq. (1.3)). -/
noncomputable abbrev iteratedBalancedRefinement {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] (lams : List ℝ≥0) (F : M → Set X) : M → Set X :=
  Metric.iteratedBalancedRefinement lams F

/-- Pointwise shrinkage `balancedRefinement lam F x ⊆ F x`. -/
theorem balancedRefinement_subset {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]
    (lam : ℝ≥0) (F : M → Set X) (x : M) : balancedRefinement lam F x ⊆ F x :=
  Metric.balancedRefinement_subset lam F x

/-- Monotonicity chain for iterated balanced refinements (Eq. (1.4)): appending further
refinement steps shrinks the set-valued mapping pointwise. -/
theorem iteratedBalancedRefinement_append_subset {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] (lams₁ lams₂ : List ℝ≥0) (F : M → Set X) (x : M) :
    iteratedBalancedRefinement (lams₁ ++ lams₂) F x ⊆ iteratedBalancedRefinement lams₁ F x :=
  Metric.iteratedBalancedRefinement_append_subset lams₁ lams₂ F x

/-- Every `lam`-Lipschitz selection of `F` takes values in `balancedRefinement lam F`. -/
theorem IsLipschitzSelection.mem_balancedRefinement {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] {F : M → Set X} {lam : ℝ≥0} {f : M → X}
    (hf : IsLipschitzSelection F lam f) (x : M) : f x ∈ balancedRefinement lam F x :=
  Metric.IsLipschitzSelection.mem_balancedRefinement hf x

/-- Every `lam`-Lipschitz selection of `F` takes values in `iteratedBalancedRefinement lams F`
whenever `lam ≤ μ` for every `μ ∈ lams`. -/
theorem IsLipschitzSelection.mem_iteratedBalancedRefinement {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] {F : M → Set X} {lam : ℝ≥0} {f : M → X}
    (hf : IsLipschitzSelection F lam f) {lams : List ℝ≥0} (hlams : ∀ μ ∈ lams, lam ≤ μ)
    (x : M) : f x ∈ iteratedBalancedRefinement lams F x :=
  Metric.IsLipschitzSelection.mem_iteratedBalancedRefinement hf hlams x

/-- **Fefferman–Shvartsman Finiteness Principle** (Theorem 1.2, Eq. (1.1); cites the
sole imported allowlisted megatheorem `Metric.fefferman_shvartsman_finiteness_principle`). -/
theorem fefferman_shvartsman_finiteness_principle.{u, v} (m : ℕ) (hm : 1 ≤ m) :
    ∃ γ : ℝ≥0, 0 < γ ∧
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v)
        [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (F : M → Set X),
        (∀ x, F x ∈ compactConvexDimLe m X) →
          HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
            HasLipschitzSelection F γ :=
  Metric.fefferman_shvartsman_finiteness_principle.{u, v} m hm

/-- **Lipschitz selection from a `γ`-core** (Claim at line `1241`; uses
`Metric.exists_lipschitzSelection_of_isGammaCore`, derived from
`Metric.fefferman_shvartsman_finiteness_principle`). -/
theorem exists_lipschitzSelection_of_isGammaCore.{u, v} (m : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v)
        [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        (γ : ℝ≥0) (F G : M → Set X),
        IsGammaCore m γ F G → HasLipschitzSelection F (C * γ) :=
  Metric.exists_lipschitzSelection_of_isGammaCore.{u, v} m

/-- `γ`-Lipschitz selection from a `0`-dimensional `γ`-core (standard Lean axioms). -/
theorem exists_lipschitzSelection_of_isGammaCore_zero {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {γ : ℝ≥0} {F G : M → Set X}
    (hcore : IsGammaCore 0 γ F G) : HasLipschitzSelection F γ :=
  Metric.exists_lipschitzSelection_of_isGammaCore_zero hcore

/-- `γ`-Lipschitz selection from a `1`-dimensional `γ`-core (standard Lean axioms). -/
theorem exists_lipschitzSelection_of_isGammaCore_one {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {γ : ℝ≥0} {F G : M → Set X}
    (hcore : IsGammaCore 1 γ F G) : HasLipschitzSelection F γ :=
  Metric.exists_lipschitzSelection_of_isGammaCore_one hcore

/-- `(4 * γ)`-Lipschitz selection from a 2D `γ`-core (`dim X ≤ 2`, standard Lean axioms). -/
theorem exists_lipschitzSelection_of_isGammaCore_finrank_le_two {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {γ : ℝ≥0} {F G : M → Set X}
    (hcore : IsGammaCore 2 γ F G) : HasLipschitzSelection F (4 * γ) :=
  Metric.exists_lipschitzSelection_of_isGammaCore_finrank_le_two hdim hcore

/-- `(2 * γ)`-Lipschitz selection from a 2D Hilbert `γ`-core (standard Lean axioms). -/
theorem exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {γ : ℝ≥0} {F G : M → Set X}
    (hcore : IsGammaCore 2 γ F G) : HasLipschitzSelection F (2 * γ) :=
  Metric.exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two hdim hcore

/-- Infimal closed-thickening formula for Hausdorff distance (Eq. (1.2)). -/
theorem hausdorffEDist_eq_sInf_closedThickening {X : Type*} [NormedAddCommGroup X]
    (A B : Set X) :
    Metric.hausdorffEDist A B =
      sInf {r : ℝ≥0∞ | 0 < r ∧ A ⊆ closedThickening B r ∧ B ⊆ closedThickening A r} :=
  Metric.hausdorffEDist_eq_sInf_closedThickening A B

/-! ### 3. Balanced refinement conjectures, stabilization, and norm-equivalence invariance -/

/-- Space-specific balanced-refinement core conjecture (Conjecture 1.8). -/
abbrev BalancedRefinementCoreConjectureFor (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) : Prop :=
  Metric.BalancedRefinementCoreConjectureFor M X m

/-- Global balanced-refinement core conjecture (Conjecture 1.8). -/
abbrev BalancedRefinementCoreConjecture.{u, v} (m : ℕ) : Prop :=
  Metric.BalancedRefinementCoreConjecture.{u, v} m

/-- Space-specific stabilization conjecture (Conjecture 1.12, Eq. (1.14)). -/
abbrev BalancedRefinementStabilizationConjectureFor (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) : Prop :=
  Metric.BalancedRefinementStabilizationConjectureFor M X m

/-- Global stabilization conjecture (Conjecture 1.12, Eq. (1.14)). -/
abbrev BalancedRefinementStabilizationConjecture.{u, v} (m : ℕ) : Prop :=
  Metric.BalancedRefinementStabilizationConjecture.{u, v} m

/-- Quantitative Finiteness Principle predicate for `(M, X, m, γ)`. -/
abbrev HasFinitenessPrinciple (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) (γ : ℝ≥0) : Prop :=
  Metric.HasFinitenessPrinciple M X m γ

/-- Fixed-point characterization of `γ`-cores via `balancedRefinement`. -/
theorem isGammaCore_iff_balancedRefinement_eq_self {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {γ : ℝ≥0} {F G : M → Set X} :
    IsGammaCore m γ F G ↔
      0 < γ ∧ (∀ x, G x ∈ compactConvexDimLe m X) ∧ (∀ x, G x ⊆ F x) ∧
        ∀ x, balancedRefinement γ G x = G x :=
  Metric.isGammaCore_iff_balancedRefinement_eq_self

/-- Stabilization characterization of `γ`-cores for iterated refinements (Eq. (1.13)). -/
theorem isGammaCore_iteratedBalancedRefinement_iff {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {γ : ℝ≥0} (hγ : 0 < γ)
    {lams : List ℝ≥0} {F : M → Set X} (hF : ∀ x, F x ∈ compactConvexDimLe m X) :
    IsGammaCore m γ F (iteratedBalancedRefinement lams F) ↔
      (∀ x, (iteratedBalancedRefinement lams F x).Nonempty) ∧
        ∀ x, iteratedBalancedRefinement (lams ++ [γ]) F x =
          iteratedBalancedRefinement lams F x :=
  Metric.isGammaCore_iteratedBalancedRefinement_iff hγ hF

/-- Space-specific equivalence between the core conjecture and stabilization conjecture. -/
theorem balancedRefinementCoreConjectureFor_iff_stabilization {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} :
    BalancedRefinementCoreConjectureFor M X m ↔
      BalancedRefinementStabilizationConjectureFor M X m :=
  Metric.balancedRefinementCoreConjectureFor_iff_stabilization

/-- Global equivalence between Conjecture 1.8 and Conjecture 1.12. -/
theorem balancedRefinementCoreConjecture_iff_stabilization.{u, v} (m : ℕ) :
    BalancedRefinementCoreConjecture.{u, v} m ↔
      BalancedRefinementStabilizationConjecture.{u, v} m :=
  Metric.balancedRefinementCoreConjecture_iff_stabilization.{u, v} m

/-- Unconditional `m = 0` base case of the balanced-refinement core conjecture. -/
theorem balancedRefinementCoreConjecture_zero.{u, v} :
    BalancedRefinementCoreConjecture.{u, v} 0 :=
  Metric.balancedRefinementCoreConjecture_zero.{u, v}

/-- Unconditional `m = 0` base case of the balanced-refinement stabilization conjecture. -/
theorem balancedRefinementStabilizationConjecture_zero.{u, v} :
    BalancedRefinementStabilizationConjecture.{u, v} 0 :=
  Metric.balancedRefinementStabilizationConjecture_zero.{u, v}

/-- Norm-equivalence invariance of the Finiteness Principle (Remark at line `1543`). -/
theorem hasFinitenessPrinciple_of_continuousLinearEquiv {M X₁ X₂ : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] {m : ℕ} {γ α : ℝ≥0} (e : X₁ ≃L[ℝ] X₂)
    (hα : 0 < α) (he : ∀ x : X₁, ‖e x‖ ≤ (α : ℝ) * ‖x‖)
    (hesym : ∀ y : X₂, ‖e.symm y‖ ≤ (α : ℝ) * ‖y‖)
    (hFP : HasFinitenessPrinciple M X₁ m γ) :
    HasFinitenessPrinciple M X₂ m (α ^ 2 * γ) :=
  Metric.hasFinitenessPrinciple_of_continuousLinearEquiv e hα he hesym hFP

/-! ### 4. Lipschitz extension constant (Definition 3.1) and benchmark bounds (Remark 3.2) -/

/-- Lipschitz extension constant `e(M, X)` of `X` with respect to `M` (Definition 3.1). -/
noncomputable abbrev lipschitzExtConst (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] : ℝ≥0∞ :=
  Metric.lipschitzExtConst M X

/-- McShane–Whitney extension bound `e(M, ℝ) ≤ 1` (Remark 3.2). -/
theorem lipschitzExtConst_real_le_one {M : Type*} [PseudoEMetricSpace M] :
    lipschitzExtConst M ℝ ≤ 1 :=
  Metric.lipschitzExtConst_real_le_one

/-- Exact McShane–Whitney evaluation `e(M, ℝ) = 1` (Remark 3.2) whenever `M` has two
points at strictly positive finite extended distance. -/
theorem lipschitzExtConst_real_eq_one {M : Type*} [PseudoEMetricSpace M]
    (hM : ∃ x y : M, 0 < edist x y ∧ edist x y < ⊤) :
    lipschitzExtConst M ℝ = 1 :=
  Metric.lipschitzExtConst_real_eq_one hM

/-- Coordinatewise McShane–Whitney extension bound `e(M, ℓ_∞^ι) ≤ 1` (Remark 3.2). -/
theorem lipschitzExtConst_piLp_top_le_one {M : Type*} [PseudoEMetricSpace M]
    (ι : Type*) [Fintype ι] :
    lipschitzExtConst M (PiLp ⊤ (fun _ : ι ↦ ℝ)) ≤ 1 :=
  Metric.lipschitzExtConst_piLp_top_le_one ι

/-- Exact coordinatewise McShane–Whitney evaluation `e(M, ℓ_∞^ι) = 1` (Remark 3.2)
for nonempty finite `ι` whenever `M` has two points at strictly positive finite distance. -/
theorem lipschitzExtConst_piLp_top_eq_one {M : Type*} [PseudoEMetricSpace M] {ι : Type*}
    [Fintype ι] [Nonempty ι] (hM : ∃ x y : M, 0 < edist x y ∧ edist x y < ⊤) :
    lipschitzExtConst M (PiLp ⊤ (fun _ : ι ↦ ℝ)) = 1 :=
  Metric.lipschitzExtConst_piLp_top_eq_one hM

/-- Kirszbraun extension bound `e(A, X) ≤ 1` (`A ⊆ E` inner product, `X` Hilbert). -/
theorem lipschitzExtConst_innerProductSpace_subtype_le_one {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (A : Set E) :
    lipschitzExtConst A X ≤ 1 :=
  Metric.lipschitzExtConst_innerProductSpace_subtype_le_one A

/-- Exact Kirszbraun evaluation `e(A, X) = 1` (Remark 3.2) for any nontrivial subset
`A` of a real inner product space `E` and any nontrivial real Hilbert space `X`. -/
theorem lipschitzExtConst_innerProductSpace_subtype_eq_one {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    {A : Set E} (hA : A.Nontrivial) :
    lipschitzExtConst A X = 1 :=
  Metric.lipschitzExtConst_innerProductSpace_subtype_eq_one hA

/-- Chalmers–Lewicki–Rieffel bound `e(M, X) ≤ 4 / 3` (`dim X ≤ 2`, standard Lean axioms). -/
theorem lipschitzExtConst_le_four_thirds_of_finrank_le_two (M X : Type*)
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) :
    lipschitzExtConst M X ≤ ENNReal.ofReal (4 / 3) :=
  le_trans (Metric.lipschitzExtConst_le_projectionConstant M X)
    (NormedSpace.chalmers_lewicki_projectionConstant_le_four_thirds X hdim)

/-- Grünbaum–Rieffel bound `e(M, X) ≤ 4 / π` (`X` Hilbert, `dim X ≤ 2`, standard Lean axioms). -/
theorem lipschitzExtConst_le_four_div_pi_of_innerProductSpace_finrank_le_two (M X : Type*)
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (h : Module.finrank ℝ X ≤ 2) :
    lipschitzExtConst M X ≤ ENNReal.ofReal (4 / Real.pi) :=
  Metric.lipschitzExtConst_le_four_div_pi_of_innerProductSpace_finrank_le_two M X h

end

end Papers.arxiv_2102_07609
