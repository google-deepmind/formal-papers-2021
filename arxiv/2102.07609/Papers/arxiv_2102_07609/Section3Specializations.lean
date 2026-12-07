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

public import Papers.arxiv_2102_07609.Section3Main

import PaperLib.Analysis.BanachLocalTheory.GrunbaumProjection
import PaperLib.Analysis.LipschitzSelection.SegmentSelector
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Constant Specializations and Two-Dimensional Finiteness Principle (`arXiv:2102.07609v2`,
  Section 3.2)

Concrete constant specializations of `Papers.arxiv_2102_07609.Section3Main` (`(4/3, 4, 100)`
for arbitrary two-dimensional Banach spaces via Chalmers–Lewicki, `(4/π, 12/π, 38)` for
two-dimensional Hilbert spaces via Grünbaum–Rieffel, and `(1, 3, 25)` via Kirszbraun), the
stabilization property (Eq. (1.14)), resolution of the two-dimensional core and stabilization
conjectures (Conjecture 1.8, Conjecture 1.12), and recovery of the two-dimensional Finiteness
Principle (Eq. (1.12)) from Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued
Mapping*, `arXiv:2102.07609v2`
(`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `1395–1460`,
`1550–1560`, `1626–1628`, and `3840–3899`).

## Main declarations

- **Two-dimensional Banach `(4/3, 4, 100)` specialization, `𝓚(X)` form, conjectures, and
  Finiteness Principle**:
  `Papers.arxiv_2102_07609.mem_compactConvexDimLe_two_of_mem_compactConvexFinDim`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_banach_compactConvexFinDim`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_four_thirds_four_hundred`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_two_four_thirds_four_hundred_eq`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_two_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_two_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_two_of_finrank_eq_two`.
- **Two-dimensional Hilbert `(4/π, 12/π, 38)` and Kirszbraun `(1, 3, 25)` specializations**:
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_hilbert_four_div_pi`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_two_hilbert_four_div_pi_eq`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_two_innerProductSpace_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609
    .isGammaCore_iteratedBalancedRefinement_two_euclidean_one_three_twentyFive`,
  `Papers.arxiv_2102_07609
    .iteratedBalancedRefinement_two_euclidean_one_three_twentyFive_eq`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_two_euclidean_subtype`.

## Source correspondence

- Theorem 1.9, Eq. (1.14), Conjecture 1.8, Conjecture 1.12, Eq. (1.12):
  `Papers.arxiv_2102_07609.mem_compactConvexDimLe_two_of_mem_compactConvexFinDim`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_banach_compactConvexFinDim`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_four_thirds_four_hundred`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_two_four_thirds_four_hundred_eq`,
  `Papers.arxiv_2102_07609.balancedRefinementCoreConjectureFor_two_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609.balancedRefinementStabilizationConjectureFor_two_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_two_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_hilbert_four_div_pi`,
  `Papers.arxiv_2102_07609.iteratedBalancedRefinement_two_hilbert_four_div_pi_eq`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_two_innerProductSpace_of_finrank_eq_two`,
  `Papers.arxiv_2102_07609
    .isGammaCore_iteratedBalancedRefinement_two_euclidean_one_three_twentyFive`,
  `Papers.arxiv_2102_07609
    .iteratedBalancedRefinement_two_euclidean_one_three_twentyFive_eq`,
  `Papers.arxiv_2102_07609.hasFinitenessPrinciple_two_euclidean_subtype`.
-/

namespace Papers.arxiv_2102_07609

public section

open Metric
open scoped NNReal ENNReal

section BanachSpecializations

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a real normed vector space of dimension at most `2`, every set in `compactConvexFinDim X`
belongs to `compactConvexDimLe 2 X`. -/
theorem mem_compactConvexDimLe_two_of_mem_compactConvexFinDim [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {K : Set X} (hK : K ∈ compactConvexFinDim X) :
    K ∈ compactConvexDimLe 2 X := by
  obtain ⟨_, hKm⟩ := mem_compactConvexFinDim_iff.mp hK
  exact mem_compactConvexDimLe_of_finrank_le hdim hKm.1 hKm.2.1 hKm.2.2.1

/-- **Main two-dimensional Banach core theorem for `F : M → 𝓚(X)`** (Theorem 1.9,
Eq. (1.5), standard Lean axioms): identical to
`isGammaCore_iteratedBalancedRefinement_two_banach` with the target-family hypothesis stated as
`∀ z, F z ∈ compactConvexFinDim X`. -/
theorem isGammaCore_iteratedBalancedRefinement_two_banach_compactConvexFinDim
    [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexFinDim X) (hFS : HasFinsetLipschitzSelection F 4 1)
    {lam₁ lam₂ γ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hext : lipschitzExtConst M X ≤ (lam₁ : ℝ≥0∞)) (hlam₂ : 3 * lam₁ ≤ lam₂)
    (hγ : (lam₂ : ℝ) * (3 * (lam₂ : ℝ) + (lam₁ : ℝ)) ^ 2 /
      ((lam₂ : ℝ) - (lam₁ : ℝ)) ^ 2 ≤ (γ : ℝ)) :
    IsGammaCore 2 γ F (iteratedBalancedRefinement [lam₁, lam₂] F) :=
  isGammaCore_iteratedBalancedRefinement_two_banach hdim
    (fun z ↦ mem_compactConvexDimLe_two_of_mem_compactConvexFinDim hdim (hF z))
    hFS hlam₁ hext hlam₂ hγ

/-- **Arbitrary two-dimensional Banach `(4/3, 4, 100)` core theorem** (Theorem 1.9,
standard Lean axioms): combining `lipschitzExtConst_le_projectionConstant` with the
Chalmers–Lewicki bound `NormedSpace.chalmers_lewicki_projectionConstant_le_four_thirds`, every `F`
in a real normed space of dimension at most `2` satisfies
`IsGammaCore 2 100 F (iteratedBalancedRefinement [4 / 3, 4] F)`. -/
theorem isGammaCore_iteratedBalancedRefinement_two_four_thirds_four_hundred [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) :
    IsGammaCore 2 100 F (iteratedBalancedRefinement [4 / 3, 4] F) := by
  have hext : lipschitzExtConst M X ≤ ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
    refine (lipschitzExtConst_le_projectionConstant M X).trans
      ((NormedSpace.chalmers_lewicki_projectionConstant_le_four_thirds X hdim).trans_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  exact isGammaCore_iteratedBalancedRefinement_two_banach hdim hF hFS (by norm_num) hext
    (by norm_num) (by norm_num)

/-- **Arbitrary two-dimensional Banach stabilization property at `{4/3, 4, 100}`**
(Theorem 1.9, Eq. (1.14), standard Lean axioms):
`iteratedBalancedRefinement [4 / 3, 4, 100] F = iteratedBalancedRefinement [4 / 3, 4] F`. -/
theorem iteratedBalancedRefinement_two_four_thirds_four_hundred_eq [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) :
    iteratedBalancedRefinement [4 / 3, 4, 100] F = iteratedBalancedRefinement [4 / 3, 4] F := by
  have hcore := isGammaCore_iteratedBalancedRefinement_two_four_thirds_four_hundred hdim hF hFS
  have hstab := (isGammaCore_iteratedBalancedRefinement_iff (by norm_num : (0 : ℝ≥0) < 100) hF).mp
    hcore
  funext x
  exact hstab.2 x

/-- **Resolution of `BalancedRefinementCoreConjectureFor M X 2`** (Theorem 1.9,
Conjecture 1.8, standard Lean axioms) for every extended pseudometric space `M` and every
two-dimensional real normed vector space `X` (`Module.finrank ℝ X = 2`). -/
theorem balancedRefinementCoreConjectureFor_two_of_finrank_eq_two
    (hdim : Module.finrank ℝ X = 2) : BalancedRefinementCoreConjectureFor M X 2 := by
  have : FiniteDimensional ℝ X := .of_finrank_pos (by omega)
  refine ⟨100, [4 / 3, 4], by norm_num, ?_, ?_, fun F hF hFS ↦ ?_⟩
  · simp [finitenessExponent_two_of_finrank_eq_two hdim]
  · intro μ hμ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
    rcases hμ with rfl | rfl
    · exact NNReal.coe_le_coe.mp (by norm_num)
    · norm_num
  · rw [finitenessNumber_two_of_finrank_eq_two hdim] at hFS
    exact isGammaCore_iteratedBalancedRefinement_two_four_thirds_four_hundred hdim.le hF hFS

/-- **Resolution of `BalancedRefinementStabilizationConjectureFor M X 2`** (Theorem 1.9,
Conjecture 1.12, standard Lean axioms) for every extended pseudometric space `M` and every
two-dimensional real normed vector space `X` (`Module.finrank ℝ X = 2`). -/
theorem balancedRefinementStabilizationConjectureFor_two_of_finrank_eq_two
    (hdim : Module.finrank ℝ X = 2) : BalancedRefinementStabilizationConjectureFor M X 2 :=
  (balancedRefinementCoreConjectureFor_two_of_finrank_eq_two hdim).stabilization

/-- **Recovery of the two-dimensional Banach Finiteness Principle** (Eq. (1.12), standard Lean
axioms): combining the `(4/3, 4, 100)` core theorem with the `4`-Lipschitz 2D Steiner selector
(`exists_lipschitzSelection_of_isGammaCore_finrank_le_two`) gives
`HasFinitenessPrinciple M X 2 400`. -/
theorem hasFinitenessPrinciple_two_of_finrank_eq_two (hdim : Module.finrank ℝ X = 2) :
    HasFinitenessPrinciple M X 2 400 := by
  have : FiniteDimensional ℝ X := .of_finrank_pos (by omega)
  refine ⟨by norm_num, fun F hF hFS ↦ ?_⟩
  rw [finitenessNumber_two_of_finrank_eq_two hdim] at hFS
  have hcore := isGammaCore_iteratedBalancedRefinement_two_four_thirds_four_hundred hdim.le hF hFS
  simpa only [show (4 : ℝ≥0) * 100 = 400 by norm_num] using
    exists_lipschitzSelection_of_isGammaCore_finrank_le_two hdim.le hcore

end BanachSpecializations

section HilbertAndKirszbraunSpecializations

/-- **Two-dimensional Euclidean `(4/π, 12/π, 38)` core theorem** (Theorem 1.9,
Eq. (1.9), standard Lean axioms via Grünbaum–Rieffel). -/
theorem isGammaCore_iteratedBalancedRefinement_two_hilbert_four_div_pi {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) :
    IsGammaCore 2 38 F (iteratedBalancedRefinement
      [Real.toNNReal (4 / Real.pi), Real.toNNReal (12 / Real.pi)] F) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pi : (0 : ℝ) < 4 / Real.pi := by positivity
  have h12pi : (0 : ℝ) < 12 / Real.pi := by positivity
  have hlam₁_coe : (Real.toNNReal (4 / Real.pi) : ℝ) = 4 / Real.pi := Real.coe_toNNReal _ h4pi.le
  have hlam₂_coe : (Real.toNNReal (12 / Real.pi) : ℝ) = 12 / Real.pi :=
    Real.coe_toNNReal _ h12pi.le
  have hlam₁_pos : 0 < Real.toNNReal (4 / Real.pi) := Real.toNNReal_pos.mpr h4pi
  have hext : lipschitzExtConst M X ≤ (Real.toNNReal (4 / Real.pi) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hlam₁_coe]
    exact lipschitzExtConst_le_four_div_pi_of_innerProductSpace_finrank_le_two M X hdim
  have hlam₂_ge : 3 * Real.toNNReal (4 / Real.pi) ≤ Real.toNNReal (12 / Real.pi) := by
    change (3 : ℝ) * (Real.toNNReal (4 / Real.pi) : ℝ) ≤ (Real.toNNReal (12 / Real.pi) : ℝ)
    rw [hlam₁_coe, hlam₂_coe]; ring_nf; exact le_rfl
  refine isGammaCore_iteratedBalancedRefinement_two_hilbert hdim hF hFS hlam₁_pos hext hlam₂_ge ?_
  rw [hlam₁_coe, hlam₂_coe]
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_lt : Real.sqrt 2 < 1.42 := by nlinarith
  have hsub : (12 / Real.pi) ^ 2 - (4 / Real.pi) ^ 2 = (8 * Real.sqrt 2 / Real.pi) ^ 2 := by
    field_simp [hpi.ne']; nlinarith
  rw [hsub, Real.sqrt_sq (by positivity)]
  have hsimp : (12 / Real.pi) * (1 + 2 * (12 / Real.pi) / (8 * Real.sqrt 2 / Real.pi)) ^ 2 =
      (66 + 36 * Real.sqrt 2) / Real.pi := by
    field_simp [hpi.ne', hrt2_pos.ne']; nlinarith
  rw [hsimp, div_le_iff₀ hpi]
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  norm_num; nlinarith

/-- **Two-dimensional Euclidean stabilization property at `{4/π, 12/π, 38}`** (Theorem 1.9,
Eq. (1.14), Eq. (1.9), standard Lean axioms):
`iteratedBalancedRefinement [4/π, 12/π, 38] F = iteratedBalancedRefinement [4/π, 12/π] F`. -/
theorem iteratedBalancedRefinement_two_hilbert_four_div_pi_eq {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe 2 X)
    (hFS : HasFinsetLipschitzSelection F 4 1) :
    iteratedBalancedRefinement [Real.toNNReal (4 / Real.pi), Real.toNNReal (12 / Real.pi), 38] F =
      iteratedBalancedRefinement
        [Real.toNNReal (4 / Real.pi), Real.toNNReal (12 / Real.pi)] F := by
  have hcore := isGammaCore_iteratedBalancedRefinement_two_hilbert_four_div_pi hdim hF hFS
  have hstab := (isGammaCore_iteratedBalancedRefinement_iff (by norm_num : (0 : ℝ≥0) < 38) hF).mp
    hcore
  funext x
  exact hstab.2 x

/-- **Two-dimensional Euclidean Finiteness Principle (under standard Lean axioms)**
(Eq. (1.12)): combining the `(4/π, 12/π, 38)` Euclidean core theorem with the `2`-Lipschitz
Euclidean Steiner point selector gives `HasFinitenessPrinciple M X 2 76`. -/
theorem hasFinitenessPrinciple_two_innerProductSpace_of_finrank_eq_two {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (hdim : Module.finrank ℝ X = 2) : HasFinitenessPrinciple M X 2 76 := by
  have : FiniteDimensional ℝ X := .of_finrank_pos (by omega)
  refine ⟨by norm_num, fun F hF hFS ↦ ?_⟩
  rw [finitenessNumber_two_of_finrank_eq_two hdim] at hFS
  have hcore := isGammaCore_iteratedBalancedRefinement_two_hilbert_four_div_pi hdim.le hF hFS
  simpa only [show (2 : ℝ≥0) * 38 = 76 by norm_num] using
    exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two hdim.le hcore

/-- **Kirszbraun `(1, 3, 25)` core theorem (under standard Lean axioms)** (Theorem 1.9, line
`1457`): for any subset `A` of a real inner product space `E` and any real inner product space `X`
of dimension at most `2`, every `F : A → compactConvexDimLe 2 X` satisfying the `(4, 1)`-finite
selection condition has `iteratedBalancedRefinement [1, 3] F` as a `25`-core (using the sharp
`L = 3` Hilbert bound `75 / 4 ≤ 25`). -/
theorem isGammaCore_iteratedBalancedRefinement_two_euclidean_one_three_twentyFive {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) (A : Set E) {F : A → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 X) (hFS : HasFinsetLipschitzSelection F 4 1) :
    IsGammaCore 2 25 F (iteratedBalancedRefinement [1, 3] F) := by
  have hext : lipschitzExtConst A X ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    simpa using lipschitzExtConst_innerProductSpace_subtype_le_one (X := X) A
  have hpair : ([1, 3] : List ℝ≥0) = [1, 3 * 1] := by norm_num
  refine ⟨by norm_num,
    fun x ↦ iteratedBalancedRefinement_mem_compactConvexDimLe [1, 3] hF
      (iteratedBalancedRefinement_pair_nonempty_two hdim hF hFS zero_lt_one hext
        (by norm_num) x),
    fun x ↦ iteratedBalancedRefinement_subset [1, 3] F x, fun x y ↦ ?_⟩
  rw [hpair]
  refine (hausdorffEDist_iteratedBalancedRefinement_pair_le_two_hilbert_three
    hdim hF hFS zero_lt_one hext x y).trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Kirszbraun stabilization property at `{1, 3, 25}`** (Theorem 1.9, Eq. (1.14),
standard Lean axioms):
`iteratedBalancedRefinement [1, 3, 25] F = iteratedBalancedRefinement [1, 3] F`. -/
theorem iteratedBalancedRefinement_two_euclidean_one_three_twentyFive_eq {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) (A : Set E) {F : A → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe 2 X) (hFS : HasFinsetLipschitzSelection F 4 1) :
    iteratedBalancedRefinement [1, 3, 25] F = iteratedBalancedRefinement [1, 3] F := by
  have hcore :=
    isGammaCore_iteratedBalancedRefinement_two_euclidean_one_three_twentyFive hdim A hF hFS
  have hstab := (isGammaCore_iteratedBalancedRefinement_iff (by norm_num : (0 : ℝ≥0) < 25) hF).mp
    hcore
  funext x
  exact hstab.2 x

/-- **Kirszbraun two-dimensional Euclidean Finiteness Principle (under standard Lean axioms)**
(Eq. (1.12)): combining the Kirszbraun `(1, 3, 25)` core theorem with the `2`-Lipschitz
Euclidean Steiner point selector gives `HasFinitenessPrinciple A X 2 50` for any subset `A` of a
real inner product space `E` and any two-dimensional real inner product space `X`. -/
theorem hasFinitenessPrinciple_two_euclidean_subtype {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (hdim : Module.finrank ℝ X = 2) (A : Set E) : HasFinitenessPrinciple A X 2 50 := by
  have : FiniteDimensional ℝ X := .of_finrank_pos (by omega)
  refine ⟨by norm_num, fun F hF hFS ↦ ?_⟩
  rw [finitenessNumber_two_of_finrank_eq_two hdim] at hFS
  have hcore :=
    isGammaCore_iteratedBalancedRefinement_two_euclidean_one_three_twentyFive hdim.le A hF hFS
  simpa only [show (2 : ℝ≥0) * 25 = 50 by norm_num] using
    exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two hdim.le hcore

end HilbertAndKirszbraunSpecializations

end

end Papers.arxiv_2102_07609
