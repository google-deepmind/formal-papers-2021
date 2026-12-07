module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chengyuan Wu, "Weighted
   Simplicial Complexes and Weighted Analytic Torsions", arXiv:2103.04252,
   https://arxiv.org/abs/2103.04252. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04252.HodgeLaplacian
public import Papers.arxiv_2103_04252.WeightedHomology
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Scaling Laws and Main Result for Weighted Analytic Torsion

Formalization of the main invariance and scaling theorems in Section 4 (``, lines 719–818)
and the Main Result (`Theorem~\ref{th-main}`, lines 144–167) of Shiquan Ren and Chengyuan Wu,
*Weighted Simplicial Complexes and Weighted Analytic Torsions* (`arXiv:2103.04252v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_04252.weightedAnalyticTorsion_mul_left` (``)
- `Papers.arxiv_2103_04252.weightedAnalyticTorsion_eq_nonvanishingSubcomplex`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_congr_weights`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_eq_div_one`
- `Papers.arxiv_2103_04252.weightedAlternatingBoundaryDim`,
  `Papers.arxiv_2103_04252.weightedAlternatingBoundaryDim_eq_sum_range_of_dimension_le`
- `Papers.arxiv_2103_04252.weightedAnalyticTorsion_smul_left` (``),
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_smul_right` (``)
- `Papers.arxiv_2103_04252.weightedAnalyticTorsion_mul_indicator`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_indicator_smul_right`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_indicator_smul_left` (``)
- `Papers.arxiv_2103_04252.weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_one`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_zero`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_of_isEmpty_three`

## Source correspondence

- `main.tex`:
  - Proposition `` (lines 719–733): `weightedAnalyticTorsion_mul_left`.
  - Proposition `` (``, lines 742–772):
    `weightedAlternatingBoundaryDim`, `weightedAnalyticTorsion_smul_right`.
  - Proposition `` (``, lines 776–807):
    `weightedAnalyticTorsion_smul_left`.
  - Main Result `Theorem~\ref{th-main}` (lines 144–167 & 810–818):
    `weightedAnalyticTorsion_mul_indicator`, `weightedAnalyticTorsion_indicator_smul_right`,
    `weightedAnalyticTorsion_indicator_smul_left`.

## Formalization Notes

- None in these statements; in `` and ``, `N = dim K` agrees with any
  upper dimension bound on `K` (`weightedAlternatingBoundaryDim_eq_sum_range_of_dimension_le`,
  `logWeightedAnalyticTorsion_eq_sum_range_of_dimension_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04252

open scoped InnerProductSpace RealInnerProductSpace

universe u

/-! ### 1. Invariance under common weight rescaling (``) and normalization -/

section ScalingInvariance

variable {V : Type u} [Finite V] [LinearOrder V]

private theorem weightedAnalyticTorsion_eq_of_hodgeLaplacian_conj
    {K₁ K₂ : PreAbstractSimplicialComplex V} {f₁ f₂ g₁ g₂ : V → ℝ}
    (e : (n : ℕ) → WeightedChainInnerSpace K₁ g₁ n ≃ₗᵢ[ℝ] WeightedChainInnerSpace K₂ g₂ n)
    (hlap : ∀ n : ℕ,
      hodgeLaplacian K₂ f₂ g₂ n ∘ₗ (e n).toLinearMap =
        (e n).toLinearMap ∘ₗ hodgeLaplacian K₁ f₁ g₁ n) :
    weightedAnalyticTorsion K₁ f₁ g₁ = weightedAnalyticTorsion K₂ f₂ g₂ := by
  rw [weightedAnalyticTorsion_def, weightedAnalyticTorsion_def]
  congr 1
  rw [logWeightedAnalyticTorsion_def, logWeightedAnalyticTorsion_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  rw [deriv_spectralZeta_zero, deriv_spectralZeta_zero]
  congr 1
  simpa only [← hodgeLaplacianEigenvalues_def] using
    sum_pos_eigenvalues_eq_of_conj (isSymmetric_hodgeLaplacian K₁ f₁ g₁ n)
      (isSymmetric_hodgeLaplacian K₂ f₂ g₂ n) (e n).toLinearEquiv (hlap n) Real.log

omit [Finite V] in
private theorem subcomplexBoundaryInner_mul_right (K : PreAbstractSimplicialComplex V)
    (f g h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    subcomplexBoundaryInner K (f * h) (g * h) n ∘ₗ
        (weightScaleSubcomplexChainIsometry K g h hh (n + 1)).toLinearMap =
      (1 : ℝ) • ((weightScaleSubcomplexChainIsometry K g h hh n).toLinearMap ∘ₗ
        subcomplexBoundaryInner K f g n) := by
  rw [one_smul]
  ext x
  apply (WithFormInner.toLinear _ _).injective
  change WithFormInner.toLinear _ _
      (subcomplexBoundaryInner K (f * h) (g * h) n
        (weightScaleSubcomplexChainIsometry K g h hh (n + 1) x)) =
    WithFormInner.toLinear _ _
      (weightScaleSubcomplexChainIsometry K g h hh n (subcomplexBoundaryInner K f g n x))
  rw [toLinear_subcomplexBoundaryInner_apply, toLinear_weightScaleSubcomplexChainIsometry_apply,
    toLinear_weightScaleSubcomplexChainIsometry_apply, toLinear_subcomplexBoundaryInner_apply,
    subcomplexChainEquivOfEq_apply, subcomplexChainEquivOfEq_apply]
  have hsub := nonvanishingSubcomplex_mul_of_nonvanishing K g hh
  have hcomm := LinearMap.congr_fun
    (subcomplexChainMap_comp_weightedBoundary hsub.symm.le (f * h) n)
    (weightScaleChainEquiv (nonvanishingSubcomplex K g) h hh (n + 1)
      (WithFormInner.toLinear _ _ x))
  simp only [LinearMap.coe_comp, Function.comp_apply] at hcomm
  rw [← hcomm, weightedBoundary_weightScaleChainEquiv_apply]

/-- Proposition ``: for any non-vanishing `h : V → ℝ`,
`T(K, h * f, h * g) = T(K, f, g)`. -/
theorem weightedAnalyticTorsion_mul_left (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    {h : V → ℝ} (hh : ∀ v : V, h v ≠ 0) :
    weightedAnalyticTorsion K (h * f) (h * g) = weightedAnalyticTorsion K f g := by
  rw [mul_comm h f, mul_comm h g]
  refine (weightedAnalyticTorsion_eq_of_hodgeLaplacian_conj
    (weightScaleSubcomplexChainIsometry K g h hh) fun n ↦ ?_).symm
  have hconj := hodgeLaplacian_conj_of_boundary K K f (f * h) g (g * h) 1
    (weightScaleSubcomplexChainIsometry K g h hh) (subcomplexBoundaryInner_mul_right K f g h hh) n
  simpa only [one_pow, one_smul] using hconj

omit [Finite V] [LinearOrder V] in
private theorem nonvanishingSubcomplex_idem (K : PreAbstractSimplicialComplex V) (g : V → ℝ) :
    nonvanishingSubcomplex (nonvanishingSubcomplex K g) g = nonvanishingSubcomplex K g := by
  refine SetLike.ext fun σ ↦ ?_
  simp [mem_nonvanishingSubcomplex_iff]

private noncomputable def nonvanishingIdemChainIsometry
    (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    WeightedChainInnerSpace K g n ≃ₗᵢ[ℝ]
      WeightedChainInnerSpace (nonvanishingSubcomplex K g) g n :=
  WithFormInner.linearIsometryEquivOfFormEq
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K g n)
    (isPosDef_weightedChainForm_nonvanishingSubcomplex (nonvanishingSubcomplex K g) g n)
    (subcomplexChainEquivOfEq (nonvanishingSubcomplex_idem K g).symm n)
    (fun _ _ ↦ by
      simp only [subcomplexChainEquivOfEq_apply, weightedChainForm_subcomplexChainMap])

omit [Finite V] in
private theorem subcomplexBoundaryInner_nonvanishingSubcomplex
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    subcomplexBoundaryInner (nonvanishingSubcomplex K g) f g n ∘ₗ
        (nonvanishingIdemChainIsometry K g (n + 1)).toLinearMap =
      (1 : ℝ) • ((nonvanishingIdemChainIsometry K g n).toLinearMap ∘ₗ
        subcomplexBoundaryInner K f g n) := by
  rw [one_smul]
  ext x
  apply (WithFormInner.toLinear _ _).injective
  change WithFormInner.toLinear _ _
      (subcomplexBoundaryInner (nonvanishingSubcomplex K g) f g n
        (nonvanishingIdemChainIsometry K g (n + 1) x)) =
    WithFormInner.toLinear _ _
      (nonvanishingIdemChainIsometry K g n (subcomplexBoundaryInner K f g n x))
  rw [toLinear_subcomplexBoundaryInner_apply]
  have h1 : WithFormInner.toLinear _ _ (nonvanishingIdemChainIsometry K g (n + 1) x) =
      subcomplexChainMap (nonvanishingSubcomplex_idem K g).symm.le (n + 1)
        (WithFormInner.toLinear _ _ x) := by
    rw [nonvanishingIdemChainIsometry, WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply,
      subcomplexChainEquivOfEq_apply]
  have h2 : WithFormInner.toLinear _ _
      (nonvanishingIdemChainIsometry K g n (subcomplexBoundaryInner K f g n x)) =
      subcomplexChainMap (nonvanishingSubcomplex_idem K g).symm.le n
        (weightedBoundary (nonvanishingSubcomplex K g) f n (WithFormInner.toLinear _ _ x)) := by
    rw [nonvanishingIdemChainIsometry, WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply,
      subcomplexChainEquivOfEq_apply, toLinear_subcomplexBoundaryInner_apply]
  rw [h1, h2]
  exact (LinearMap.congr_fun
    (subcomplexChainMap_comp_weightedBoundary (nonvanishingSubcomplex_idem K g).symm.le f n)
    (WithFormInner.toLinear _ _ x)).symm

/-- Reduction of weighted analytic torsion to the maximal `g`-nonvanishing subcomplex:
`T(K, f, g) = T(K_g^×, f, g)`. -/
theorem weightedAnalyticTorsion_eq_nonvanishingSubcomplex
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    weightedAnalyticTorsion K f g =
      weightedAnalyticTorsion (nonvanishingSubcomplex K g) f g := by
  refine weightedAnalyticTorsion_eq_of_hodgeLaplacian_conj
    (nonvanishingIdemChainIsometry K g) fun n ↦ ?_
  have hconj := hodgeLaplacian_conj_of_boundary K (nonvanishingSubcomplex K g) f f g g 1
    (nonvanishingIdemChainIsometry K g)
    (subcomplexBoundaryInner_nonvanishingSubcomplex K f g) n
  simpa only [one_pow, one_smul] using hconj

/-- Congruence of `weightedAnalyticTorsion` under weight pairs agreeing on all simplices of `K`. -/
theorem weightedAnalyticTorsion_congr_weights (K : PreAbstractSimplicialComplex V)
    {f₁ f₂ g₁ g₂ : V → ℝ} (hf : ∀ σ ∈ K, ∀ v ∈ σ, f₁ v = f₂ v)
    (hg : ∀ σ ∈ K, ∀ v ∈ σ, g₁ v = g₂ v) :
    weightedAnalyticTorsion K f₁ g₁ = weightedAnalyticTorsion K f₂ g₂ := by
  have hsub : nonvanishingSubcomplex K g₁ = nonvanishingSubcomplex K g₂ := by
    refine SetLike.ext fun σ ↦ ?_
    simp only [mem_nonvanishingSubcomplex_iff_forall]
    exact ⟨fun ⟨hσ, h1⟩ ↦ ⟨hσ, fun v hv ↦ by rw [← hg σ hσ v hv]; exact h1 v hv⟩,
      fun ⟨hσ, h2⟩ ↦ ⟨hσ, fun v hv ↦ by rw [hg σ hσ v hv]; exact h2 v hv⟩⟩
  let e : (n : ℕ) → WeightedChainInnerSpace K g₁ n ≃ₗᵢ[ℝ] WeightedChainInnerSpace K g₂ n :=
    fun n ↦ WithFormInner.linearIsometryEquivOfFormEq
      (isPosDef_weightedChainForm_nonvanishingSubcomplex K g₁ n)
      (isPosDef_weightedChainForm_nonvanishingSubcomplex K g₂ n)
      (subcomplexChainEquivOfEq hsub n)
      (fun a b ↦ by
        rw [subcomplexChainEquivOfEq_apply, subcomplexChainEquivOfEq_apply]
        classical
        have hform : weightedChainForm (nonvanishingSubcomplex K g₂) g₂ n
            (subcomplexChainMap hsub.le n a) (subcomplexChainMap hsub.le n b) =
            weightedChainForm (nonvanishingSubcomplex K g₂) g₁ n
            (subcomplexChainMap hsub.le n a) (subcomplexChainMap hsub.le n b) := by
          rw [weightedChainForm_sum_support, weightedChainForm_sum_support]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [simplexWeight_congr fun v hv ↦ (hg τ.1.1 (nonvanishingSubcomplex_le K g₂ τ.1.2)
            v hv).symm]
        rw [hform, weightedChainForm_subcomplexChainMap])
  refine weightedAnalyticTorsion_eq_of_hodgeLaplacian_conj e fun n ↦ ?_
  have hbd : ∀ m : ℕ, subcomplexBoundaryInner K f₂ g₂ m ∘ₗ (e (m + 1)).toLinearMap =
      (1 : ℝ) • ((e m).toLinearMap ∘ₗ subcomplexBoundaryInner K f₁ g₁ m) := by
    intro m
    rw [one_smul]
    ext x
    apply (WithFormInner.toLinear _ _).injective
    change WithFormInner.toLinear _ _ (subcomplexBoundaryInner K f₂ g₂ m (e (m + 1) x)) =
      WithFormInner.toLinear _ _ (e m (subcomplexBoundaryInner K f₁ g₁ m x))
    rw [toLinear_subcomplexBoundaryInner_apply]
    have h1 : WithFormInner.toLinear _ _ (e (m + 1) x) =
        subcomplexChainMap hsub.le (m + 1) (WithFormInner.toLinear _ _ x) := by
      dsimp only [e]
      rw [WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply, subcomplexChainEquivOfEq_apply]
    have h2 : WithFormInner.toLinear _ _ (e m (subcomplexBoundaryInner K f₁ g₁ m x)) =
        subcomplexChainMap hsub.le m
          (weightedBoundary (nonvanishingSubcomplex K g₁) f₁ m
            (WithFormInner.toLinear _ _ x)) := by
      dsimp only [e]
      rw [WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply,
        subcomplexChainEquivOfEq_apply, toLinear_subcomplexBoundaryInner_apply]
    rw [h1, h2]
    have hcomp := LinearMap.congr_fun
      (subcomplexChainMap_comp_weightedBoundary hsub.le f₁ m) (WithFormInner.toLinear _ _ x)
    simp only [LinearMap.coe_comp, Function.comp_apply] at hcomp
    rw [hcomp, weightedBoundary_eq_of_eqOn (nonvanishingSubcomplex K g₂)
      (fun σ hσ v hv ↦ hf σ (nonvanishingSubcomplex_le K g₂ hσ) v hv)]
  have hconj := hodgeLaplacian_conj_of_boundary K K f₁ f₂ g₁ g₂ 1 e hbd n
  simpa only [one_pow, one_smul] using hconj

/-- Normalization of `g` to `1` on the nonvanishing subcomplex:
`T(K, f, g) = T(K_g^×, fun v ↦ f v / g v, 1)`. -/
theorem weightedAnalyticTorsion_eq_div_one (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    weightedAnalyticTorsion K f g =
      weightedAnalyticTorsion (nonvanishingSubcomplex K g) (fun v ↦ f v / g v) 1 := by
  let h : V → ℝ := fun v ↦ by classical exact if g v = 0 then 1 else (g v)⁻¹
  have hh : ∀ v : V, h v ≠ 0 := fun v ↦ by
    classical
    dsimp only [h]
    split_ifs with hv
    · exact one_ne_zero
    · exact inv_ne_zero hv
  rw [weightedAnalyticTorsion_eq_nonvanishingSubcomplex,
    ← weightedAnalyticTorsion_mul_left (nonvanishingSubcomplex K g) f g hh]
  refine weightedAnalyticTorsion_congr_weights (nonvanishingSubcomplex K g) ?_ ?_
  · intro σ hσ v hv
    have hgv : g v ≠ 0 := (mem_nonvanishingSubcomplex_iff_forall.mp hσ).2 v hv
    classical
    simp [h, hgv, div_eq_inv_mul]
  · intro σ hσ v hv
    have hgv : g v ≠ 0 := (mem_nonvanishingSubcomplex_iff_forall.mp hσ).2 v hv
    classical
    simp [h, hgv]

end ScalingInvariance

/-! ### 2. Scalar scaling (``, ``) & Main Result (``) -/

section ScalarScalingAndMain

variable {V : Type u} [LinearOrder V] [Finite V]

/-- Alternating boundary dimension `s(K, ε(g)) = ∑_{n ≥ 0} (-1)^n dim ∂_n C_n(K_g^×; ℝ)`
(`lines 164 & 749`). -/
def weightedAlternatingBoundaryDim (K : PreAbstractSimplicialComplex V) (g : V → ℝ) : ℝ :=
  let _ := Fintype.ofFinite V
  ∑ n ∈ Finset.range (Fintype.card V),
    (-1 : ℝ) ^ n *
      (Module.finrank ℝ (LinearMap.range
        (weightedOutBoundary (nonvanishingSubcomplex K g) (1 : V → ℝ) n)) : ℝ)

theorem weightedAlternatingBoundaryDim_def (K : PreAbstractSimplicialComplex V) (g : V → ℝ) :
    weightedAlternatingBoundaryDim K g =
      ∑ n ∈ Finset.range (Nat.card V),
        (-1 : ℝ) ^ n *
          (Module.finrank ℝ (LinearMap.range
            (weightedOutBoundary (nonvanishingSubcomplex K g) (1 : V → ℝ) n)) : ℝ) := by
  let _ := Fintype.ofFinite V
  rw [weightedAlternatingBoundaryDim, ← Nat.card_eq_fintype_card]

@[simp]
theorem weightedAlternatingBoundaryDim_weightIndicator (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) :
    weightedAlternatingBoundaryDim K (weightIndicator g) = weightedAlternatingBoundaryDim K g := by
  rw [weightedAlternatingBoundaryDim_def, weightedAlternatingBoundaryDim_def,
    nonvanishingSubcomplex_weightIndicator]

theorem weightedAlternatingBoundaryDim_eq_sum_range_of_le (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) {N : ℕ} (hN : ∀ σ ∈ K, σ.card ≤ N + 1) :
    weightedAlternatingBoundaryDim K g =
      ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ n *
          (Module.finrank ℝ (LinearMap.range
            (weightedOutBoundary (nonvanishingSubcomplex K g) (1 : V → ℝ) n)) : ℝ) := by
  rw [weightedAlternatingBoundaryDim_def]
  refine sum_range_card_eq_sum_range_of_vanishes K hN _ fun n hn ↦ ?_
  have hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K g) n) := ⟨fun σ ↦ by
    have hcard := hn σ.1.1 (nonvanishingSubcomplex_le K g σ.1.2)
    have hσ := σ.2
    omega⟩
  have hsub : Subsingleton (SimplicialChain (nonvanishingSubcomplex K g) n) := ⟨fun a b ↦ by
    ext σ; exact (hEmpty.false σ).elim⟩
  have hrg : LinearMap.range
      (weightedOutBoundary (nonvanishingSubcomplex K g) (1 : V → ℝ) n) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact Submodule.zero_mem _
  rw [hrg, finrank_bot, Nat.cast_zero, mul_zero]

theorem weightedAlternatingBoundaryDim_eq_sum_range_of_dimension_le
    (K : PreAbstractSimplicialComplex V) (g : V → ℝ) {N : ℕ}
    (hdim : K.dimension ≤ (N : WithBot ℕ∞)) :
    weightedAlternatingBoundaryDim K g =
      ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ n *
          (Module.finrank ℝ (LinearMap.range
            (weightedOutBoundary (nonvanishingSubcomplex K g) (1 : V → ℝ) n)) : ℝ) := by
  refine weightedAlternatingBoundaryDim_eq_sum_range_of_le K g fun σ hσ ↦ ?_
  have hle := (PreAbstractSimplicialComplex.dimension_le_iff.mp hdim) σ hσ
  have hle' : ((σ.card - 1 : ℕ) : WithBot ℕ∞) ≤ ((N : ℕ) : WithBot ℕ∞) := hle
  have hnat : σ.card - 1 ≤ N := by exact_mod_cast hle'
  omega

private theorem ker_hodgeLaplacian_eq (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) :
    ∀ n : ℕ,
      LinearMap.ker (hodgeLaplacian K f g n) =
        match n with
        | 0 => LinearMap.ker (subcomplexBoundaryInner K f g 0).adjoint
        | m + 1 =>
          LinearMap.ker (subcomplexBoundaryInner K f g m) ⊓
            LinearMap.ker (subcomplexBoundaryInner K f g (m + 1)).adjoint
  | 0 => by
    ext x
    rw [hodgeLaplacian_zero, LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h
      have h0 : ⟪x, hodgeLaplacian K f g 0 x⟫_ℝ = 0 := by
        rw [hodgeLaplacian_zero, h, inner_zero_right]
      rw [hodgeLaplacian_zero, LinearMap.coe_comp, Function.comp_apply,
        ← LinearMap.adjoint_inner_left (subcomplexBoundaryInner K f g 0),
        real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · intro h
      rw [LinearMap.coe_comp, Function.comp_apply, h, map_zero]
  | m + 1 => by
    ext x
    rw [hodgeLaplacian_succ, LinearMap.mem_ker, Submodule.mem_inf, LinearMap.mem_ker,
      LinearMap.mem_ker]
    constructor
    · intro h
      have h0 : ⟪x, (hodgeLaplacian K f g (m + 1)) x⟫_ℝ = 0 := by
        rw [hodgeLaplacian_succ, h, inner_zero_right]
      rw [hodgeLaplacian_succ, LinearMap.add_apply, inner_add_right, LinearMap.coe_comp,
        LinearMap.coe_comp, Function.comp_apply, Function.comp_apply,
        LinearMap.adjoint_inner_right,
        ← LinearMap.adjoint_inner_left (subcomplexBoundaryInner K f g (m + 1)),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h0
      have hd : ‖subcomplexBoundaryInner K f g m x‖ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖(subcomplexBoundaryInner K f g (m + 1)).adjoint x‖])
          (sq_nonneg _)
      have ha : ‖(subcomplexBoundaryInner K f g (m + 1)).adjoint x‖ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖subcomplexBoundaryInner K f g m x‖]) (sq_nonneg _)
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hd), norm_eq_zero.mp (sq_eq_zero_iff.mp ha)⟩
    · rintro ⟨hd, ha⟩
      rw [LinearMap.add_apply, LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply,
        Function.comp_apply, hd, ha, map_zero, map_zero, add_zero]

private theorem card_filter_pos_eigenvalues_hodgeLaplacian
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    (by
      classical
      exact (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i).card) =
      (match n with
      | 0 => Module.finrank ℝ (LinearMap.range (subcomplexBoundaryInner K f g 0))
      | m + 1 =>
        Module.finrank ℝ (LinearMap.range (subcomplexBoundaryInner K f g m)) +
          Module.finrank ℝ (LinearMap.range (subcomplexBoundaryInner K f g (m + 1)))) := by
  classical
  have hT := isSymmetric_hodgeLaplacian K f g n
  have hzero :
      (Finset.univ.filter fun i ↦ hodgeLaplacianEigenvalues K f g n i = 0).card =
        Module.finrank ℝ (LinearMap.ker (hodgeLaplacian K f g n)) := by
    have hcard := hT.card_filter_eigenvalues_eq rfl 0
    rw [Module.End.eigenspace_zero] at hcard
    simpa only [hodgeLaplacianEigenvalues_def, RCLike.ofReal_real_eq_id, id_eq] using hcard
  have hpart :
      (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i).card +
        (Finset.univ.filter fun i ↦ hodgeLaplacianEigenvalues K f g n i = 0).card =
        Module.finrank ℝ (WeightedChainInnerSpace K g n) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i)
        (Finset.univ.filter fun i ↦ hodgeLaplacianEigenvalues K f g n i = 0) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i) ∪
          (Finset.univ.filter fun i ↦ hodgeLaplacianEigenvalues K f g n i = 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hodgeLaplacianEigenvalues_nonneg K f g n i).lt_or_eq'
    rw [hunion, Finset.card_fin]
  have hker := ker_hodgeLaplacian_eq K f g n
  cases n with
  | zero =>
    rw [hker] at hzero
    dsimp only at hzero ⊢
    rw [← LinearMap.orthogonal_range] at hzero
    have horth := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (subcomplexBoundaryInner K f g 0))
    omega
  | succ m =>
    have hle : LinearMap.range (subcomplexBoundaryInner K f g (m + 1)) ≤
        LinearMap.ker (subcomplexBoundaryInner K f g m) := by
      rw [LinearMap.range_le_ker_iff]
      exact subcomplexBoundaryInner_comp_subcomplexBoundaryInner K f g m
    have hsum := Submodule.finrank_add_inf_finrank_orthogonal hle
    have hrk := LinearMap.finrank_range_add_finrank_ker (subcomplexBoundaryInner K f g m)
    have hker' : LinearMap.ker (hodgeLaplacian K f g (m + 1)) =
        (LinearMap.range (subcomplexBoundaryInner K f g (m + 1)))ᗮ ⊓
          LinearMap.ker (subcomplexBoundaryInner K f g m) := by
      rw [hker]
      dsimp only
      rw [← LinearMap.orthogonal_range, inf_comm]
    rw [hker'] at hzero
    dsimp only
    omega

omit [Finite V] in
private theorem finrank_range_subcomplexBoundaryInner_eq
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (hfg : ∀ v : V, g v ≠ 0 → f v ≠ 0) (n : ℕ) :
    Module.finrank ℝ (LinearMap.range (subcomplexBoundaryInner K f g n)) =
      Module.finrank ℝ (LinearMap.range
        (weightedBoundary (nonvanishingSubcomplex K g) (1 : V → ℝ) n)) := by
  let K' := nonvanishingSubcomplex K g
  let e₀ := WithFormInner.toLinear (weightedChainForm K' g n)
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K g n)
  let e₁ := WithFormInner.toLinear (weightedChainForm K' g (n + 1))
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K g (n + 1))
  have hrg1 : Module.finrank ℝ (LinearMap.range (subcomplexBoundaryInner K f g n)) =
      Module.finrank ℝ (LinearMap.range (weightedBoundary K' f n)) := by
    have hmap : LinearMap.range (subcomplexBoundaryInner K f g n) =
        (LinearMap.range (weightedBoundary K' f n)).map e₀.symm.toLinearMap := by
      rw [subcomplexBoundaryInner_def, LinearMap.range_comp, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr e₁.surjective, Submodule.map_top]
    rw [hmap]
    exact (Submodule.equivMapOfInjective e₀.symm.toLinearMap e₀.symm.injective
      (LinearMap.range (weightedBoundary K' f n))).symm.finrank_eq
  let h : V → ℝ := fun v ↦ by classical exact if f v = 0 then 1 else (f v)⁻¹
  have hh : ∀ v : V, h v ≠ 0 := fun v ↦ by
    classical
    dsimp only [h]
    split_ifs with hv
    · exact one_ne_zero
    · exact inv_ne_zero hv
  have hagree : ∀ σ ∈ K', ∀ v ∈ σ, (f * h) v = (1 : V → ℝ) v := by
    intro σ hσ v hv
    have hfv : f v ≠ 0 := hfg v ((mem_nonvanishingSubcomplex_iff_forall.mp hσ).2 v hv)
    classical
    simp [h, hfv]
  have hrg2 : LinearMap.range (weightedBoundary K' (1 : V → ℝ) n) =
      (LinearMap.range (weightedBoundary K' f n)).map
        (weightScaleChainEquiv K' h hh n).toLinearMap := by
    rw [← weightedBoundary_eq_of_eqOn K' hagree n]
    have hcomp := weightedBoundary_comp_weightScaleChainEquiv K' f h hh n
    have hL : LinearMap.range ((weightedBoundary K' (f * h) n).comp
        (weightScaleChainEquiv K' h hh (n + 1)).toLinearMap) =
        LinearMap.range (weightedBoundary K' (f * h) n) := by
      rw [LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (weightScaleChainEquiv K' h hh (n + 1)).surjective,
        Submodule.map_top]
    rw [← hL, hcomp, LinearMap.range_comp]
  rw [hrg1, hrg2]
  exact (Submodule.equivMapOfInjective (weightScaleChainEquiv K' h hh n).toLinearMap
    (weightScaleChainEquiv K' h hh n).injective
    (LinearMap.range (weightedBoundary K' f n))).finrank_eq

private theorem sum_alternating_mul_rank_eq (b : ℕ → ℝ) (M : ℕ) (hb0 : b 0 = 0)
    (hbM : b M = 0) :
    ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * (n : ℝ) * (b n + b (n + 1)) =
      ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * b n := by
  have hsplit :
      ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * (n : ℝ) * (b n + b (n + 1)) =
        ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * (n : ℝ) * b n +
          ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * (n : ℝ) * b (n + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsplit]
  cases M with
  | zero => simp
  | succ K =>
    have hreindex :
        ∑ n ∈ Finset.range (K + 1), (-1 : ℝ) ^ n * (n : ℝ) * b (n + 1) =
          ∑ k ∈ Finset.range (K + 1),
            (if k = 0 then (0 : ℝ) else (-1 : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) * b k) := by
      rw [Finset.sum_range_succ, hbM, mul_zero, add_zero, Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
        add_zero]
    rw [hreindex, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp [hb0]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, pow_succ]
      ring

private theorem sum_pos_eigenvalues_log_smul_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {c : ℝ} (hc : c ≠ 0) :
    ((by
      classical
      exact ∑ i ∈ (Finset.univ.filter
        fun i ↦ 0 < (isSymmetric_smul_real hT (c ^ 2)).eigenvalues rfl i),
        Real.log ((isSymmetric_smul_real hT (c ^ 2)).eigenvalues rfl i)) : ℝ) =
      ((by
        classical
        exact ∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i),
          Real.log (hT.eigenvalues rfl i)) : ℝ) +
        2 * Real.log |c| *
          ((by
            classical
            exact (Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i).card : ℕ) : ℝ) := by
  classical
  have hsq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have heig := eigenvalues_smul_nonneg hT hsq_pos.le
  have hfilter :
      (Finset.univ.filter fun i ↦
          0 < (isSymmetric_smul_real hT (c ^ 2)).eigenvalues rfl i) =
        Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heig]
    exact mul_pos_iff_of_pos_left hsq_pos
  rw [hfilter]
  have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ 0 < hT.eigenvalues rfl i),
      Real.log ((isSymmetric_smul_real hT (c ^ 2)).eigenvalues rfl i) =
        Real.log (hT.eigenvalues rfl i) + 2 * Real.log |c| := by
    intro i hi
    have hpos : 0 < hT.eigenvalues rfl i := (Finset.mem_filter.mp hi).2
    rw [heig, Real.log_mul hsq_pos.ne' hpos.ne', ← sq_abs c, Real.log_pow, Nat.cast_ofNat]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_comm (2 * Real.log |c|)]

private theorem hodgeLaplacian_smul_left (K : PreAbstractSimplicialComplex V) (c : ℝ)
    (f g : V → ℝ) (n : ℕ) :
    hodgeLaplacian K (c • f) g n = (c ^ 2) • hodgeLaplacian K f g n := by
  have hbd : ∀ m : ℕ,
      subcomplexBoundaryInner K (c • f) g m = c • subcomplexBoundaryInner K f g m := by
    intro m
    ext x
    apply (WithFormInner.toLinear _ _).injective
    simp only [toLinear_subcomplexBoundaryInner_apply, map_smul, LinearMap.smul_apply]
    rw [weightedBoundary_smul, LinearMap.smul_apply]
  have hadj : ∀ m : ℕ,
      (subcomplexBoundaryInner K (c • f) g m).adjoint =
        c • (subcomplexBoundaryInner K f g m).adjoint := by
    intro m
    rw [hbd m, linearMap_adjoint_smul_real]
  cases n with
  | zero =>
    rw [hodgeLaplacian_zero, hodgeLaplacian_zero, hadj 0, hbd 0, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, ← sq]
  | succ m =>
    rw [hodgeLaplacian_succ, hodgeLaplacian_succ, hadj m, hbd m, hadj (m + 1), hbd (m + 1),
      LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, smul_smul, ← sq, ← smul_add]

omit [Finite V] in
private theorem finrank_range_weightedOutBoundary_zero (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) :
    Module.finrank ℝ (LinearMap.range (weightedOutBoundary K f 0)) = 0 := by
  rw [weightedOutBoundary_zero, LinearMap.range_zero, finrank_bot]

omit [Finite V] in
private theorem finrank_range_weightedOutBoundary_succ (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n : ℕ) :
    Module.finrank ℝ (LinearMap.range (weightedOutBoundary K f (n + 1))) =
      Module.finrank ℝ (LinearMap.range (weightedBoundary K f n)) := by
  have h : weightedOutBoundary K f (n + 1) = weightedBoundary K f n :=
    weightedOutBoundary_succ K f n
  exact congrArg (fun T : SimplicialChain K (n + 1) →ₗ[ℝ] SimplicialChain K n ↦
    Module.finrank ℝ (LinearMap.range T)) h

private theorem sum_alternating_pos_eigenvalues_card (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (hfg : ∀ v : V, g v ≠ 0 → f v ≠ 0) :
    ∑ n ∈ Finset.range (Nat.card V), (-1 : ℝ) ^ n * (n : ℝ) *
        ((by
          classical
          exact (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i).card :
            ℕ) : ℝ) =
      weightedAlternatingBoundaryDim K g := by
  let b : ℕ → ℝ := fun n ↦
    (Module.finrank ℝ (LinearMap.range
      (weightedOutBoundary (nonvanishingSubcomplex K g) (1 : V → ℝ) n)) : ℝ)
  have hb0 : b 0 = 0 := by simp [b]
  have hbM : b (Nat.card V) = 0 := by
    have hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K g) (Nat.card V)) :=
      isEmpty_simplex_of_card_le _ le_rfl
    have hsub : Subsingleton (SimplicialChain (nonvanishingSubcomplex K g) (Nat.card V)) :=
      ⟨fun a b ↦ by ext σ; exact (hEmpty.false σ).elim⟩
    have hrg : LinearMap.range (weightedOutBoundary (nonvanishingSubcomplex K g)
        (1 : V → ℝ) (Nat.card V)) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero]
      exact Submodule.zero_mem _
    simp [b, hrg]
  have hterm : ∀ n ∈ Finset.range (Nat.card V),
      ((by
        classical
        exact (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i).card : ℕ) :
        ℝ) = b n + b (n + 1) := by
    intro n _
    rw [card_filter_pos_eigenvalues_hodgeLaplacian]
    have hn1 := finrank_range_subcomplexBoundaryInner_eq K f g hfg n
    rcases n with _ | m
    · dsimp only [b]
      rw [finrank_range_weightedOutBoundary_zero, finrank_range_weightedOutBoundary_succ]
      simp only [Nat.cast_zero, zero_add]
      exact_mod_cast hn1
    · dsimp only [b]
      rw [finrank_range_weightedOutBoundary_succ, finrank_range_weightedOutBoundary_succ,
        Nat.cast_add]
      have hm := finrank_range_subcomplexBoundaryInner_eq K f g hfg m
      exact_mod_cast congrArg₂ (· + ·) hm hn1
  calc
    ∑ n ∈ Finset.range (Nat.card V), (-1 : ℝ) ^ n * (n : ℝ) *
        ((by
          classical
          exact (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i).card :
            ℕ) : ℝ)
      = ∑ n ∈ Finset.range (Nat.card V), (-1 : ℝ) ^ n * (n : ℝ) * (b n + b (n + 1)) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [hterm n hn]
    _ = ∑ n ∈ Finset.range (Nat.card V), (-1 : ℝ) ^ n * b n :=
          sum_alternating_mul_rank_eq b (Nat.card V) hb0 hbM
    _ = weightedAlternatingBoundaryDim K g := (weightedAlternatingBoundaryDim_def K g).symm

/-- Proposition `` (``): if `g(v) ≠ 0 → f(v) ≠ 0` for all `v ∈ V`
and `c ≠ 0`, then `T(K, c • f, g) = |c| ^ (-s(K, ε(g))) * T(K, f, g)`. -/
theorem weightedAnalyticTorsion_smul_left (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (hfg : ∀ v : V, g v ≠ 0 → f v ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    weightedAnalyticTorsion K (c • f) g =
      |c| ^ (-weightedAlternatingBoundaryDim K g) * weightedAnalyticTorsion K f g := by
  have hlog : logWeightedAnalyticTorsion K (c • f) g =
      logWeightedAnalyticTorsion K f g - Real.log |c| * weightedAlternatingBoundaryDim K g := by
    rw [logWeightedAnalyticTorsion_def, logWeightedAnalyticTorsion_def]
    have hterm : ∀ n ∈ Finset.range (Nat.card V),
        (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K (c • f) g n) 0 =
        (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0 -
          (2 * Real.log |c|) * ((-1 : ℝ) ^ n * (n : ℝ) *
            ((by
              classical
              exact (Finset.univ.filter
                fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i).card : ℕ) : ℝ)) := by
      intro n _
      rw [deriv_spectralZeta_zero, deriv_spectralZeta_zero]
      have heig :
          ((by
            classical
            exact ∑ i ∈ (Finset.univ.filter
              fun i ↦ 0 < hodgeLaplacianEigenvalues K (c • f) g n i),
              Real.log (hodgeLaplacianEigenvalues K (c • f) g n i)) : ℝ) =
            ((by
              classical
              exact ∑ i ∈ (Finset.univ.filter
                fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i),
                Real.log (hodgeLaplacianEigenvalues K f g n i)) : ℝ) +
              2 * Real.log |c| *
                ((by
                  classical
                  exact (Finset.univ.filter
                    fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i).card : ℕ) : ℝ) := by
        have hlap := hodgeLaplacian_smul_left K c f g n
        have hs := sum_pos_eigenvalues_log_smul_sq (isSymmetric_hodgeLaplacian K f g n) hc
        have hcast :
            ((by
              classical
              exact ∑ i ∈ (Finset.univ.filter
                fun i ↦ 0 < hodgeLaplacianEigenvalues K (c • f) g n i),
                Real.log (hodgeLaplacianEigenvalues K (c • f) g n i)) : ℝ) =
              ((by
                classical
                exact ∑ i ∈ (Finset.univ.filter
                  fun i ↦ 0 < (isSymmetric_smul_real (isSymmetric_hodgeLaplacian K f g n)
                    (c ^ 2)).eigenvalues rfl i),
                  Real.log ((isSymmetric_smul_real (isSymmetric_hodgeLaplacian K f g n)
                    (c ^ 2)).eigenvalues rfl i)) : ℝ) := by
          simpa only [← hodgeLaplacianEigenvalues_def] using
            sum_pos_eigenvalues_eq_of_conj (isSymmetric_hodgeLaplacian K (c • f) g n)
              (isSymmetric_smul_real (isSymmetric_hodgeLaplacian K f g n) (c ^ 2))
              (LinearEquiv.refl ℝ _) (by rw [hlap]; rfl) Real.log
        rw [hcast, hs]
        simp only [hodgeLaplacianEigenvalues_def]
      rw [heig]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_alternating_pos_eigenvalues_card K f g hfg]
    ring
  rw [weightedAnalyticTorsion_def, weightedAnalyticTorsion_def, hlog, sub_eq_add_neg,
    Real.exp_add, mul_comm, Real.rpow_def_of_pos (abs_pos.mpr hc),
    show -(Real.log |c| * weightedAlternatingBoundaryDim K g) =
      Real.log |c| * -weightedAlternatingBoundaryDim K g by ring]

private noncomputable def smulRightChainIsometry (K : PreAbstractSimplicialComplex V)
    {c : ℝ} (hc : c ≠ 0) (g : V → ℝ) (n : ℕ) :
    WeightedChainInnerSpace K g n ≃ₗᵢ[ℝ] WeightedChainInnerSpace K (c • g) n :=
  WithFormInner.linearIsometryEquivOfFormEq
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K g n)
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K (c • g) n)
    ((LinearEquiv.smulOfNeZero ℝ (SimplicialChain (nonvanishingSubcomplex K g) n)
        (|c| ^ (n + 1))⁻¹ (inv_ne_zero (pow_ne_zero (n + 1) (abs_ne_zero.mpr hc)))).trans
      (subcomplexChainEquivOfEq (nonvanishingSubcomplex_smul_of_ne_zero K hc g).symm n))
    (fun a b ↦ by
      simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
        subcomplexChainEquivOfEq_apply]
      rw [weightedChainForm_subcomplexChainMap, weightedChainForm_smul]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hsq : ((|c| ^ (n + 1))⁻¹ * (|c| ^ (n + 1))⁻¹) * c ^ (2 * (n + 1)) = 1 := by
        have habs : c ^ (2 * (n + 1)) = |c| ^ (n + 1) * |c| ^ (n + 1) := by
          rw [pow_mul, ← sq_abs, ← pow_mul, two_mul, pow_add]
        have hpow : |c| ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (abs_ne_zero.mpr hc)
        rw [habs]
        calc ((|c| ^ (n + 1))⁻¹ * (|c| ^ (n + 1))⁻¹) * (|c| ^ (n + 1) * |c| ^ (n + 1))
            = (|c| ^ (n + 1))⁻¹ * ((|c| ^ (n + 1))⁻¹ * |c| ^ (n + 1)) * |c| ^ (n + 1) := by ring
          _ = 1 := by simp [hpow]
      rw [show c ^ (2 * (n + 1)) * ((|c| ^ (n + 1))⁻¹ * ((|c| ^ (n + 1))⁻¹ *
          weightedChainForm (nonvanishingSubcomplex K g) g n a b)) =
          (((|c| ^ (n + 1))⁻¹ * (|c| ^ (n + 1))⁻¹) * c ^ (2 * (n + 1))) *
            weightedChainForm (nonvanishingSubcomplex K g) g n a b by ring, hsq, one_mul])

omit [Finite V] in
private theorem subcomplexBoundaryInner_smul_right (K : PreAbstractSimplicialComplex V)
    {c : ℝ} (hc : c ≠ 0) (f g : V → ℝ) (n : ℕ) :
    subcomplexBoundaryInner K f (c • g) n ∘ₗ
        (smulRightChainIsometry K hc g (n + 1)).toLinearMap =
      |c|⁻¹ • ((smulRightChainIsometry K hc g n).toLinearMap ∘ₗ
        subcomplexBoundaryInner K f g n) := by
  ext x
  apply (WithFormInner.toLinear _ _).injective
  change WithFormInner.toLinear _ _
      (subcomplexBoundaryInner K f (c • g) n (smulRightChainIsometry K hc g (n + 1) x)) =
    WithFormInner.toLinear _ _
      (|c|⁻¹ • smulRightChainIsometry K hc g n (subcomplexBoundaryInner K f g n x))
  rw [toLinear_subcomplexBoundaryInner_apply, map_smul]
  have h1 : WithFormInner.toLinear _ _ (smulRightChainIsometry K hc g (n + 1) x) =
      subcomplexChainMap (nonvanishingSubcomplex_smul_of_ne_zero K hc g).symm.le (n + 1)
        ((|c| ^ (n + 2))⁻¹ • WithFormInner.toLinear _ _ x) := by
    rw [smulRightChainIsometry, WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply,
      LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, subcomplexChainEquivOfEq_apply]
  have h2 : WithFormInner.toLinear _ _
      (smulRightChainIsometry K hc g n (subcomplexBoundaryInner K f g n x)) =
      subcomplexChainMap (nonvanishingSubcomplex_smul_of_ne_zero K hc g).symm.le n
        ((|c| ^ (n + 1))⁻¹ •
          weightedBoundary (nonvanishingSubcomplex K g) f n (WithFormInner.toLinear _ _ x)) := by
    rw [smulRightChainIsometry, WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply,
      LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, subcomplexChainEquivOfEq_apply,
      toLinear_subcomplexBoundaryInner_apply]
  rw [h1, h2, map_smul, map_smul, map_smul]
  have hcomm := LinearMap.congr_fun
    (subcomplexChainMap_comp_weightedBoundary
      (nonvanishingSubcomplex_smul_of_ne_zero K hc g).symm.le f n)
    (WithFormInner.toLinear _ _ x)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hcomm
  rw [← hcomm, smul_smul, pow_succ', mul_inv, mul_comm (|c|⁻¹)]

/-- Proposition `` (``): if `g(v) ≠ 0 → f(v) ≠ 0` for all `v ∈ V`
and `c ≠ 0`, then `T(K, f, c • g) = |c| ^ s(K, ε(g)) * T(K, f, g)`. -/
theorem weightedAnalyticTorsion_smul_right (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (hfg : ∀ v : V, g v ≠ 0 → f v ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    weightedAnalyticTorsion K f (c • g) =
      |c| ^ (weightedAlternatingBoundaryDim K g) * weightedAnalyticTorsion K f g := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hlog : logWeightedAnalyticTorsion K f (c • g) =
      logWeightedAnalyticTorsion K f g + Real.log |c| * weightedAlternatingBoundaryDim K g := by
    rw [logWeightedAnalyticTorsion_def, logWeightedAnalyticTorsion_def]
    have hterm : ∀ n ∈ Finset.range (Nat.card V),
        (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f (c • g) n) 0 =
        (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0 +
          (2 * Real.log |c|) * ((-1 : ℝ) ^ n * (n : ℝ) *
              ((by
                classical
                exact (Finset.univ.filter
                  fun i ↦ 0 < hodgeLaplacianEigenvalues K f g n i).card : ℕ) : ℝ)) := by
      intro n _
      rw [deriv_spectralZeta_zero, deriv_spectralZeta_zero]
      have hlap := hodgeLaplacian_conj_of_boundary K K f f g (c • g) (|c|⁻¹)
        (smulRightChainIsometry K hc g) (subcomplexBoundaryInner_smul_right K hc f g) n
      have hsq : (|c|⁻¹) ^ 2 = (c⁻¹) ^ 2 := by
        rw [inv_pow, sq_abs, ← inv_pow]
      rw [hsq] at hlap
      have hconj :
          ((by
            classical
            exact ∑ i ∈ (Finset.univ.filter
              fun i ↦ 0 < (isSymmetric_smul_real (isSymmetric_hodgeLaplacian K f g n)
                ((c⁻¹) ^ 2)).eigenvalues rfl i),
              Real.log ((isSymmetric_smul_real (isSymmetric_hodgeLaplacian K f g n)
                ((c⁻¹) ^ 2)).eigenvalues rfl i)) : ℝ) =
            ((by
              classical
              exact ∑ j ∈ (Finset.univ.filter
                fun j ↦ 0 < hodgeLaplacianEigenvalues K f (c • g) n j),
                Real.log (hodgeLaplacianEigenvalues K f (c • g) n j)) : ℝ) := by
        simpa only [← hodgeLaplacianEigenvalues_def] using
          sum_pos_eigenvalues_eq_of_conj
            (isSymmetric_smul_real (isSymmetric_hodgeLaplacian K f g n) ((c⁻¹) ^ 2))
            (isSymmetric_hodgeLaplacian K f (c • g) n)
            (smulRightChainIsometry K hc g n).toLinearEquiv hlap Real.log
      have hs := sum_pos_eigenvalues_log_smul_sq (isSymmetric_hodgeLaplacian K f g n) hcinv
      rw [abs_inv, Real.log_inv] at hs
      rw [← hconj, hs]
      simp only [hodgeLaplacianEigenvalues_def]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_alternating_pos_eigenvalues_card K f g hfg]
    ring
  rw [weightedAnalyticTorsion_def, weightedAnalyticTorsion_def, hlog, Real.exp_add, mul_comm,
    Real.rpow_def_of_pos (abs_pos.mpr hc), mul_comm (Real.log |c|)]

/-- Main Result (`Theorem~\ref{th-main}`, part (i)): for any non-vanishing `h : V → ℝ`,
`T(K, ε(g) * f * h, ε(f) * g * h) = T(K, ε(g) * f, ε(f) * g)`. -/
theorem weightedAnalyticTorsion_mul_indicator (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    {h : V → ℝ} (hh : ∀ v : V, h v ≠ 0) :
    weightedAnalyticTorsion K (weightIndicator g * f * h) (weightIndicator f * g * h) =
      weightedAnalyticTorsion K (weightIndicator g * f) (weightIndicator f * g) := by
  rw [mul_comm (weightIndicator g * f) h, mul_comm (weightIndicator f * g) h]
  exact weightedAnalyticTorsion_mul_left K (weightIndicator g * f) (weightIndicator f * g) hh

omit [Finite V] [LinearOrder V] in
private theorem indicator_nonvanishing_imp (f g : V → ℝ) :
    ∀ v : V, (weightIndicator f * g) v ≠ 0 → (weightIndicator g * f) v ≠ 0 := by
  intro v hv
  simp only [Pi.mul_apply, weightIndicator_apply, ne_eq, mul_eq_zero,
    supportIndicator_eq_zero_iff, not_or] at hv ⊢
  exact ⟨hv.2, hv.1⟩

omit [Finite V] [LinearOrder V] in
private theorem nonvanishingSubcomplex_indicator_mul (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) :
    nonvanishingSubcomplex K (weightIndicator f * g) =
      nonvanishingSubcomplex K (weightIndicator f * weightIndicator g) := by
  refine nonvanishingSubcomplex_eq_of_iff K fun v ↦ ?_
  simp [mul_eq_zero]

/-- Main Result (`Theorem~\ref{th-main}`, part (ii), first identity): for any `c ≠ 0`,
`T(K, ε(g) * f, c • (ε(f) * g)) = |c| ^ s(K, ε(f) * ε(g)) * T(K, ε(g) * f, ε(f) * g)`. -/
theorem weightedAnalyticTorsion_indicator_smul_right (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) {c : ℝ} (hc : c ≠ 0) :
    weightedAnalyticTorsion K (weightIndicator g * f) (c • (weightIndicator f * g)) =
      |c| ^ (weightedAlternatingBoundaryDim K (weightIndicator f * weightIndicator g)) *
        weightedAnalyticTorsion K (weightIndicator g * f) (weightIndicator f * g) := by
  have hdim : weightedAlternatingBoundaryDim K (weightIndicator f * g) =
      weightedAlternatingBoundaryDim K (weightIndicator f * weightIndicator g) := by
    rw [weightedAlternatingBoundaryDim_def, weightedAlternatingBoundaryDim_def,
      nonvanishingSubcomplex_indicator_mul]
  rw [← hdim]
  exact weightedAnalyticTorsion_smul_right K (weightIndicator g * f) (weightIndicator f * g)
    (indicator_nonvanishing_imp f g) hc

/-- Main Result (`Theorem~\ref{th-main}`, part (ii), second identity): for any `c ≠ 0`,
`T(K, c • (ε(g) * f), ε(f) * g) = |c| ^ (-s(K, ε(f) * ε(g))) * T(K, ε(g) * f, ε(f) * g)`. -/
theorem weightedAnalyticTorsion_indicator_smul_left (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) {c : ℝ} (hc : c ≠ 0) :
    weightedAnalyticTorsion K (c • (weightIndicator g * f)) (weightIndicator f * g) =
      |c| ^ (-weightedAlternatingBoundaryDim K (weightIndicator f * weightIndicator g)) *
        weightedAnalyticTorsion K (weightIndicator g * f) (weightIndicator f * g) := by
  have hdim : weightedAlternatingBoundaryDim K (weightIndicator f * g) =
      weightedAlternatingBoundaryDim K (weightIndicator f * weightIndicator g) := by
    rw [weightedAlternatingBoundaryDim_def, weightedAlternatingBoundaryDim_def,
      nonvanishingSubcomplex_indicator_mul]
  rw [← hdim]
  exact weightedAnalyticTorsion_smul_left K (weightIndicator g * f) (weightIndicator f * g)
    (indicator_nonvanishing_imp f g) hc

end ScalarScalingAndMain

/-! ### 3. Low-dimensional torsion evaluation formulas -/

section LowDimTorsion

variable {V : Type u} [Finite V] [LinearOrder V]

/-- When `K_g^×` has no `2`-simplices, `T(K, f, g) = √(∏_{λ > 0} λ)` where `λ` ranges over
the positive eigenvalues of `Δ_1^{f,g}`. -/
theorem weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_one
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K g) 2)) :
    weightedAnalyticTorsion K f g =
      Real.sqrt ((by
        classical
        exact ∏ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g 1 i),
          hodgeLaplacianEigenvalues K f g 1 i) : ℝ) := by
  classical
  let P : ℝ :=
    ∏ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g 1 i),
      hodgeLaplacianEigenvalues K f g 1 i
  have hPpos : 0 < P :=
    Finset.prod_pos fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hterm : ∀ n : ℕ, n ≠ 1 →
      (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0 = 0 := by
    intro n hn
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | h2
    · obtain rfl : n = 0 := by omega
      simp
    · exact absurd rfl hn
    · have hEmptyN := isEmpty_simplex_of_le_of_isEmpty (by omega : 2 ≤ n) hEmpty
      rw [deriv_spectralZeta_zero_of_isEmpty K f g hEmptyN, mul_zero]
  have hlog : logWeightedAnalyticTorsion K f g = (1 / 2 : ℝ) * Real.log P := by
    rw [logWeightedAnalyticTorsion_def]
    by_cases hcard : 1 < Nat.card V
    · have h1 : 1 ∈ Finset.range (Nat.card V) := Finset.mem_range.mpr hcard
      rw [Finset.sum_eq_single_of_mem 1 h1 (fun n _ hn ↦ hterm n hn), pow_one, Nat.cast_one,
        neg_one_mul, neg_mul, one_mul, deriv_spectralZeta_zero, neg_neg]
      congr 1
      exact (Real.log_prod fun i hi ↦ (Finset.mem_filter.mp hi).2.ne').symm
    · have hle : Nat.card V ≤ 1 := Nat.not_lt.mp hcard
      have hsum0 : ∑ n ∈ Finset.range (Nat.card V),
          (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0 = 0 :=
        Finset.sum_eq_zero fun n hn ↦ hterm n (by rw [Finset.mem_range] at hn; omega)
      have hEmpty1 : IsEmpty (Simplex (nonvanishingSubcomplex K g) 1) :=
        isEmpty_simplex_of_card_le _ hle
      have hfin0 : Module.finrank ℝ (WeightedChainInnerSpace K g 1) = 0 :=
        finrank_weightedChainInnerSpace_eq_zero_of_isEmpty K g hEmpty1
      have hFin : IsEmpty (Fin (Module.finrank ℝ (WeightedChainInnerSpace K g 1))) := by
        rw [hfin0]; infer_instance
      have hP1 : P = 1 :=
        Finset.prod_eq_one fun i _ ↦ (hFin.false i).elim
      rw [hsum0, mul_zero, hP1, Real.log_one, mul_zero]
  rw [weightedAnalyticTorsion_def, hlog, mul_comm (1 / 2 : ℝ), Real.exp_mul,
    Real.exp_log hPpos, ← Real.sqrt_eq_rpow]

/-- When `K_g^×` has no `2`-simplices, `T(K, f, g) = √(∏_{μ > 0} μ)` where `μ` ranges over
the positive eigenvalues of `Δ_0^{f,g}`. -/
theorem weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_zero
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K g) 2)) :
    weightedAnalyticTorsion K f g =
      Real.sqrt ((by
        classical
        exact ∏ j ∈ (Finset.univ.filter fun j ↦ 0 < hodgeLaplacianEigenvalues K f g 0 j),
          hodgeLaplacianEigenvalues K f g 0 j) : ℝ) := by
  classical
  rw [weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_one K f g hEmpty]
  let A := subcomplexBoundaryInner K f g 0
  have hd1 : subcomplexBoundaryInner K f g 1 = 0 := by
    ext x
    apply (WithFormInner.toLinear _ _).injective
    rw [LinearMap.zero_apply, map_zero, toLinear_subcomplexBoundaryInner_apply]
    have hx : WithFormInner.toLinear _ _ x = 0 := Finsupp.ext fun σ ↦ (hEmpty.false σ).elim
    rw [hx, map_zero]
  have h1 : hodgeLaplacian K f g 1 = A.adjoint ∘ₗ A := by
    rw [hodgeLaplacian_succ, hd1, LinearMap.zero_comp, add_zero]
  have h0 : hodgeLaplacian K f g 0 = A ∘ₗ A.adjoint := hodgeLaplacian_zero K f g
  have hs1 := sum_pos_eigenvalues_eq_of_conj (isSymmetric_hodgeLaplacian K f g 1)
    (LinearMap.isSymmetric_adjoint_comp_self A) (LinearEquiv.refl ℝ _)
    (by rw [h1]; rfl) Real.log
  have hs0 := sum_pos_eigenvalues_eq_of_conj (isSymmetric_hodgeLaplacian K f g 0)
    (LinearMap.isSymmetric_self_comp_adjoint A) (LinearEquiv.refl ℝ _)
    (by rw [h0]; rfl) Real.log
  simp only [← hodgeLaplacianEigenvalues_def] at hs1 hs0
  have heq :
      (∑ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g 1 i),
          Real.log (hodgeLaplacianEigenvalues K f g 1 i)) =
        ∑ j ∈ (Finset.univ.filter fun j ↦ 0 < hodgeLaplacianEigenvalues K f g 0 j),
          Real.log (hodgeLaplacianEigenvalues K f g 0 j) :=
    hs1.trans ((sum_log_pos_eigenvalues_adjoint_comp_eq_comp_adjoint A).trans hs0.symm)
  let P₁ : ℝ :=
    ∏ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g 1 i),
      hodgeLaplacianEigenvalues K f g 1 i
  let P₀ : ℝ :=
    ∏ j ∈ (Finset.univ.filter fun j ↦ 0 < hodgeLaplacianEigenvalues K f g 0 j),
      hodgeLaplacianEigenvalues K f g 0 j
  have hP₁ : 0 < P₁ := Finset.prod_pos fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hP₀ : 0 < P₀ := Finset.prod_pos fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hlog : Real.log P₁ = Real.log P₀ := by
    rw [Real.log_prod fun i hi ↦ (Finset.mem_filter.mp hi).2.ne',
      Real.log_prod fun j hj ↦ (Finset.mem_filter.mp hj).2.ne']
    exact heq
  change Real.sqrt P₁ = Real.sqrt P₀
  rw [← Real.exp_log hP₁, ← Real.exp_log hP₀, hlog]

/-- When `K_g^×` has no `3`-simplices, `T(K, f, g) = √(∏_{λ ∈ spec_+(Δ₁)} λ) /
∏_{μ ∈ spec_+(Δ₂)} μ`. -/
theorem weightedAnalyticTorsion_of_isEmpty_three
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (hEmpty : IsEmpty (Simplex (nonvanishingSubcomplex K g) 3)) :
    weightedAnalyticTorsion K f g =
      Real.sqrt ((by
        classical
        exact ∏ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g 1 i),
          hodgeLaplacianEigenvalues K f g 1 i) : ℝ) /
        ((by
          classical
          exact ∏ j ∈ (Finset.univ.filter fun j ↦ 0 < hodgeLaplacianEigenvalues K f g 2 j),
            hodgeLaplacianEigenvalues K f g 2 j) : ℝ) := by
  classical
  let P₁ : ℝ :=
    ∏ i ∈ (Finset.univ.filter fun i ↦ 0 < hodgeLaplacianEigenvalues K f g 1 i),
      hodgeLaplacianEigenvalues K f g 1 i
  let P₂ : ℝ :=
    ∏ j ∈ (Finset.univ.filter fun j ↦ 0 < hodgeLaplacianEigenvalues K f g 2 j),
      hodgeLaplacianEigenvalues K f g 2 j
  have hP₁ : 0 < P₁ := Finset.prod_pos fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hP₂ : 0 < P₂ := Finset.prod_pos fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hterm : ∀ n : ℕ, n ≠ 1 → n ≠ 2 →
      (-1 : ℝ) ^ n * (n : ℝ) * deriv (spectralZeta K f g n) 0 = 0 := by
    intro n hn1 hn2
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have h3 : 3 ≤ n := by omega
      have hEmptyN := isEmpty_simplex_of_le_of_isEmpty h3 hEmpty
      rw [deriv_spectralZeta_zero_of_isEmpty K f g hEmptyN, mul_zero]
  have hlog : logWeightedAnalyticTorsion K f g =
      (1 / 2 : ℝ) * Real.log P₁ - Real.log P₂ := by
    rw [logWeightedAnalyticTorsion_def]
    have hlog1 : -deriv (spectralZeta K f g 1) 0 = Real.log P₁ := by
      rw [deriv_spectralZeta_zero, neg_neg]
      exact (Real.log_prod fun i hi ↦ (Finset.mem_filter.mp hi).2.ne').symm
    have hlog2 : -deriv (spectralZeta K f g 2) 0 = Real.log P₂ := by
      rw [deriv_spectralZeta_zero, neg_neg]
      exact (Real.log_prod fun j hj ↦ (Finset.mem_filter.mp hj).2.ne').symm
    by_cases hcard3 : 2 < Nat.card V
    · have h1 : 1 ∈ Finset.range (Nat.card V) := Finset.mem_range.mpr (by omega)
      have h2 : 2 ∈ Finset.range (Nat.card V) := Finset.mem_range.mpr hcard3
      let s : Finset ℕ := {1, 2}
      have hs : s ⊆ Finset.range (Nat.card V) := by
        intro x hx
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hs (fun n _ hns ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hns
        exact hterm n hns.1 hns.2)]
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      have hc1 : (-1 : ℝ) ^ 1 * ((1 : ℕ) : ℝ) * deriv (spectralZeta K f g 1) 0 =
          Real.log P₁ := by
        calc (-1 : ℝ) ^ 1 * ((1 : ℕ) : ℝ) * deriv (spectralZeta K f g 1) 0
            = -deriv (spectralZeta K f g 1) 0 := by norm_num
          _ = Real.log P₁ := hlog1
      have hc2 : (-1 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * deriv (spectralZeta K f g 2) 0 =
          -2 * Real.log P₂ := by
        calc (-1 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * deriv (spectralZeta K f g 2) 0
            = 2 * deriv (spectralZeta K f g 2) 0 := by norm_num
          _ = -2 * (-deriv (spectralZeta K f g 2) 0) := by ring
          _ = -2 * Real.log P₂ := by rw [hlog2]
      rw [hc1, hc2]
      ring
    · have hle2 : Nat.card V ≤ 2 := Nat.not_lt.mp hcard3
      have hEmpty2 : IsEmpty (Simplex (nonvanishingSubcomplex K g) 2) :=
        isEmpty_simplex_of_card_le _ hle2
      have hfin2 : Module.finrank ℝ (WeightedChainInnerSpace K g 2) = 0 :=
        finrank_weightedChainInnerSpace_eq_zero_of_isEmpty K g hEmpty2
      have hFin2 : IsEmpty (Fin (Module.finrank ℝ (WeightedChainInnerSpace K g 2))) := by
        rw [hfin2]; infer_instance
      have hP₂1 : P₂ = 1 := Finset.prod_eq_one fun j _ ↦ (hFin2.false j).elim
      rw [hP₂1, Real.log_one, sub_zero]
      have h12 : weightedAnalyticTorsion K f g = Real.sqrt P₁ :=
        weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_one K f g hEmpty2
      rw [weightedAnalyticTorsion_def, ← Real.exp_log (Real.sqrt_pos.mpr hP₁)] at h12
      have hlog_eq := Real.exp_injective h12
      rw [← logWeightedAnalyticTorsion_def, hlog_eq, Real.sqrt_eq_rpow, Real.log_rpow hP₁]
  rw [weightedAnalyticTorsion_def, hlog, Real.exp_sub, mul_comm (1 / 2 : ℝ), Real.exp_mul,
    Real.exp_log hP₁, ← Real.sqrt_eq_rpow, Real.exp_log hP₂]

end LowDimTorsion

end Papers.arxiv_2103_04252
