module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2101_09043.Discretization
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.Sard.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametrized Sard's Theorem and 1D Homotopy Regularity and Boundedness

This module formalizes Section 3.1 of Xuping Zhang and Haimei Huo, *Homotopy Methods for
Eigenvector-Dependent Nonlinear Eigenvalue Problems* (`arXiv:2101.09043v1`), establishing
Parametrized Sard's Theorem and the regularity and boundedness of homotopy paths for the
one-dimensional discretized Gross–Pitaevskii nonlinear eigenvalue problem.

## Main declarations

* `Papers.«arxiv-2101.09043».parametrized_sard_addHaar` and
  `Papers.«arxiv-2101.09043».parametrized_sard_ae`: Theorem 3.1, proving that for a `C^k` map
  `f : E × F → G` on an open product `M ×ˢ P` with `k > max 0 (dim E - dim G)`, if `y` is a
  regular value of `f`, then `y` is a regular value of `f (·, p)` for almost every `p ∈ P`.
* `Papers.«arxiv-2101.09043».randomDiag1D`, `Papers.«arxiv-2101.09043».homotopy1D`, and
  `Papers.«arxiv-2101.09043».extHomotopy1D`: the 1D homotopy `H(φ, λ, t)` (Eq. (40)) and its
  parameter-extended map `\tilde{H}(φ, λ, t, K)` (Eq. (42)), together with boundary
  characterizations at `t = 0` (`homotopy1D_zero_iff`) and `t = 1`
  (`homotopy1D_one_iff_isNonlinearEigenpair1D`).
* `Papers.«arxiv-2101.09043».IsTridiagonal`,
  `Papers.«arxiv-2101.09043».tridiagonal_mulVec_eq_zero_of_zero`, and
  `Papers.«arxiv-2101.09043».bordered_tridiagonal_surjective`: simplicity of eigenvalues for
  tridiagonal matrices with nonzero superdiagonal entries and nonsingularity of the bordered
  homotopy Jacobian.
* `Papers.«arxiv-2101.09043».ae_isRegularValue_homotopy1D` and
  `Papers.«arxiv-2101.09043».homotopy1D_zeroSet_bounded`: Theorem 3.2, proving almost-sure
  regularity of `0` on `[0, 1)` and uniform a priori bounds on `φ` and `λ` along `H⁻¹(0)`.

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Section 3.1, Eq. (40): `randomDiag1D`, `homotopy1D`, `homotopy1D_zero_iff`,
    `homotopy1D_one_iff_isNonlinearEigenpair1D`
  * Theorem 3.1: `parametrized_sard_addHaar`, `parametrized_sard_ae`
  * Section 3.1, Eq. (42): `extHomotopy1D`
  * Theorem 3.2: `ae_isRegularValue_homotopy1D`, `homotopy1D_zeroSet_bounded`

## Formalization notes

None.
-/

public section

open Function Matrix Module Set MeasureTheory WithLp
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_09043

/-! ### 1. Linear-Algebraic Submersion Criterion and Parametrized Sard's Theorem -/

section ParametrizedSard

/-- For a surjective linear map `L : E × F →ₗ[ℝ] G`, the partial map `u ↦ L (u, 0)` is
surjective if and only if the second projection `Prod.snd` restricts surjectively to `ker L`. -/
private theorem surjective_comp_inl_iff_surjective_snd_ker
    {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (L : E × F →ₗ[ℝ] G) (hL : Surjective L) :
    Surjective (L.comp (LinearMap.inl ℝ E F)) ↔
      Surjective ((LinearMap.snd ℝ E F).domRestrict (LinearMap.ker L)) := by
  constructor
  · intro hinl v
    obtain ⟨u, hu⟩ := hinl (L (0, v))
    refine ⟨⟨(-u, v), ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    have hsplit : (-u, v) = -(u, (0 : F)) + ((0 : E), v) := by ext <;> simp
    simp only [LinearMap.comp_apply, LinearMap.inl_apply] at hu
    rw [hsplit, map_add, map_neg, hu, neg_add_cancel]
  · intro hsnd g
    obtain ⟨⟨u₀, v₀⟩, h₀⟩ := hL g
    obtain ⟨⟨⟨u₁, v₁⟩, hker⟩, hv⟩ := hsnd v₀
    dsimp only [LinearMap.domRestrict_apply, LinearMap.snd_apply] at hv
    refine ⟨u₀ - u₁, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.inl_apply]
    have hsplit : (u₀ - u₁, (0 : F)) = (u₀, v₀) - (u₁, v₁) := by
      ext
      · simp
      · simp [hv]
    rw [hsplit, map_sub, LinearMap.mem_ker.mp hker, sub_zero, h₀]

/-- **Theorem 3.1 (Parametrized Sard's Theorem, Haar-measure form)**: let `M ⊆ E` and `P ⊆ F`
be open subsets of finite-dimensional real normed spaces, `G` a finite-dimensional real normed
space, and `f : E × F → G` a `C^k` map on `M ×ˢ P` with `k > max 0 (dim E - dim G)`. If `y : G`
is a regular value of `f` on `M ×ˢ P`, then for any Haar measure `μ` on `F`, the set of
parameters `p ∈ P` for which `y` fails to be a regular value of `f (·, p)` on `M` has `μ`-measure
zero. -/
theorem parametrized_sard_addHaar
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {M : Set E} (hM : IsOpen M) {P : Set F} (hP : IsOpen P)
    {f : E × F → G} {k : ℕ∞ω}
    (hk : ((max 0 (Module.finrank ℝ E - Module.finrank ℝ G) + 1 : ℕ) : ℕ∞ω) ≤ k)
    (hf : ContDiffOn ℝ k f (M ×ˢ P)) {y : G}
    (hreg : ∀ z ∈ M ×ˢ P, f z = y → Surjective (fderiv ℝ f z))
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    μ {p ∈ P | ¬ ∀ x ∈ M, f (x, p) = y → Surjective (fderiv ℝ (fun x' ↦ f (x', p)) x)} = 0 := by
  have hk1 : (1 : ℕ∞ω) ≤ k := by
    have h1 : (1 : ℕ) ≤ max 0 (Module.finrank ℝ E - Module.finrank ℝ G) + 1 := by omega
    exact (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr h1)).trans hk
  have hk0 : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk1
  let U : TopologicalSpace.Opens (E × F) := ⟨M ×ˢ P, hM.prod hP⟩
  let fU : U → G := fun z ↦ f z.1
  have hfU : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, G) k fU :=
    hf.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun z ↦ z.2
  have hregU : TauCeti.IsRegularValue 𝓘(ℝ, E × F) 𝓘(ℝ, G) fU y := by
    rw [TauCeti.isRegularValue_iff]
    intro z hz
    have hfz : TauCeti.IsRegularPoint 𝓘(ℝ, E × F) 𝓘(ℝ, G) f z.1 :=
      (TauCeti.isRegularPoint_iff_surjective_fderiv).mpr (hreg z.1 z.2 hz)
    exact hfz.comp (TauCeti.isRegularPoint_subtype_val z)
  let N : ℕ := Module.finrank ℝ (E × F) - Module.finrank ℝ G
  let := TauCeti.regularLevelChartedSpace (fun z hz ↦ (hfU z).of_le hk1) hregU rfl
  have := TauCeti.isManifold_regularLevel hk1 (fun z _ ↦ hfU z) hregU rfl
  let π : {z : U // fU z = y} → F := fun w ↦ w.1.1.2
  have hcoe : ContMDiff 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, E × F) k
      (Subtype.val : {z : U // fU z = y} → U) :=
    (TauCeti.isSmoothEmbedding_coe_regularLevel hk1 (fun z _ ↦ hfU z) hregU
      rfl).isImmersion.contMDiff
  have hvalU : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) k (Subtype.val : U → E × F) :=
    contMDiff_subtype_val
  have hsnd : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, F) k (Prod.snd : E × F → F) := contDiff_snd.contMDiff
  have hπ : ContMDiff 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, F) k π :=
    hsnd.comp (hvalU.comp hcoe)
  have hdim : ((Module.finrank ℝ (Fin N → ℝ) - Module.finrank ℝ F + 1 : ℕ) : ℕ∞ω) ≤ k := by
    have hsub : Module.finrank ℝ (Fin N → ℝ) - Module.finrank ℝ F ≤
        max 0 (Module.finrank ℝ E - Module.finrank ℝ G) := by
      simp only [N, Module.finrank_fin_fun, Module.finrank_prod]
      omega
    exact (WithTop.coe_le_coe.mpr
      (ENat.natCast_le_natCast.mpr (Nat.add_le_add_right hsub 1))).trans hk
  have hsard : TauCeti.IsNullSet 𝓘(ℝ, F)
      (π '' {w : {z : U // fU z = y} |
        ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, F) π w}) :=
    hπ.isNullSet_image_criticalPoints hdim
  have hnull : μ (π '' {w : {z : U // fU z = y} |
      ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, F) π w}) = 0 := by
    have h0 := hsard.chartwise (0 : F) μ
    have hsrc : (extChartAt 𝓘(ℝ, F) (0 : F)).source = univ := by simp
    have hcoe_eq : ∀ y : F, extChartAt 𝓘(ℝ, F) (0 : F) y = y := fun _ ↦ rfl
    simpa only [hsrc, inter_univ, hcoe_eq, Set.image_id'] using h0
  refine measure_mono_null (fun p hp ↦ ?_) hnull
  rcases hp with ⟨hpP, hnot⟩
  push Not at hnot
  obtain ⟨x, hxM, hfxy, hnsurj⟩ := hnot
  let z : U := ⟨(x, p), ⟨hxM, hpP⟩⟩
  let w : {z : U // fU z = y} := ⟨z, hfxy⟩
  refine ⟨w, fun hregw ↦ hnsurj ?_, rfl⟩
  have hdiff_f : DifferentiableAt ℝ f (x, p) :=
    (hf.differentiableOn hk0).differentiableAt ((hM.prod hP).mem_nhds ⟨hxM, hpP⟩)
  have hslice_eq : (fun x' ↦ f (x', p)) = f ∘ fun x' ↦ (x', p) := rfl
  have hlin_embed : HasFDerivAt (fun x' : E ↦ (x', p)) (ContinuousLinearMap.inl ℝ E F) x := by
    have hp_prod : HasFDerivAt (fun x' : E ↦ (x', p))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
    convert hp_prod using 1
    ext u <;> simp [ContinuousLinearMap.inl]
  have hfderiv_slice : fderiv ℝ (fun x' ↦ f (x', p)) x =
      (fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ E F) := by
    rw [hslice_eq, fderiv_comp x hdiff_f hlin_embed.differentiableAt, hlin_embed.fderiv]
  have hlin_surj : Surjective (fderiv ℝ f (x, p)).toLinearMap := hreg (x, p) ⟨hxM, hpP⟩ hfxy
  rw [hfderiv_slice, ContinuousLinearMap.coe_comp]
  change Surjective ((fderiv ℝ f (x, p)).toLinearMap.comp (LinearMap.inl ℝ E F))
  rw [surjective_comp_inl_iff_surjective_snd_ker _ hlin_surj]
  intro v
  have hmd_val : MDifferentiableAt 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, E × F)
      (Subtype.val : {z : U // fU z = y} → U) w :=
    (hcoe w).mdifferentiableAt hk0
  have hmd_proj : MDifferentiableAt 𝓘(ℝ, E × F) 𝓘(ℝ, F)
      (Prod.snd ∘ (Subtype.val : U → E × F)) z :=
    (hsnd.comp hvalU z).mdifferentiableAt hk0
  have hcomp_mf : mfderiv 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, F) π w =
      (mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, F) (Prod.snd ∘ (Subtype.val : U → E × F)) z).comp
        (mfderiv 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, E × F) (Subtype.val : {z : U // fU z = y} → U) w) :=
    mfderiv_comp w hmd_proj hmd_val
  rw [TauCeti.isRegularPoint_iff, hcomp_mf] at hregw
  obtain ⟨ξ, hξ⟩ := hregw v
  have hmem_range : mfderiv 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, E × F)
      (Subtype.val : {z : U // fU z = y} → U) w ξ ∈
      (mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, G) fU z).ker := by
    rw [← TauCeti.range_mfderiv_coe_regularLevel (fun z hz ↦ (hfU z).of_le hk1) hregU rfl w]
    exact ⟨ξ, rfl⟩
  let η : E × F :=
    mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) (Subtype.val : U → E × F) z
      (mfderiv 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, E × F) (Subtype.val : {z : U // fU z = y} → U) w ξ)
  have hη_ker : η ∈ (fderiv ℝ f (x, p)).toLinearMap.ker := by
    rw [LinearMap.mem_ker]
    change (fderiv ℝ f (x, p)) η = 0
    have hf_comp : fU = f ∘ (Subtype.val : U → E × F) := rfl
    have hmf_fU : mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, G) fU z =
        (mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, G) f z.1).comp
          (mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) (Subtype.val : U → E × F) z) := by
      rw [hf_comp]
      exact mfderiv_comp z hdiff_f.mdifferentiableAt ((hvalU z).mdifferentiableAt hk0)
    rw [LinearMap.mem_ker, hmf_fU] at hmem_range
    have hmf_f : mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, G) f z.1 = fderiv ℝ f (x, p) := by
      rw [mfderiv_eq_fderiv]
      ext u
      rfl
    rw [hmf_f] at hmem_range
    exact hmem_range
  refine ⟨⟨η, hη_ker⟩, ?_⟩
  have hproj_comp : mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, F) (Prod.snd ∘ (Subtype.val : U → E × F)) z =
      (mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, F) Prod.snd z.1).comp
        (mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) (Subtype.val : U → E × F) z) :=
    mfderiv_comp z differentiableAt_snd.mdifferentiableAt ((hvalU z).mdifferentiableAt hk0)
  have hmf_snd : mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, F) Prod.snd z.1 =
      ContinuousLinearMap.snd ℝ E F := by
    rw [mfderiv_eq_fderiv, fderiv_snd]
    ext u
    rfl
  rw [ContinuousLinearMap.coe_comp, Function.comp_apply, hproj_comp,
    ContinuousLinearMap.coe_comp, Function.comp_apply, hmf_snd] at hξ
  exact hξ

/-- **Theorem 3.1 (Parametrized Sard's Theorem, `volume` form)**: specialization of
`parametrized_sard_addHaar` to the ambient measure `MeasureTheory.volume`. -/
theorem parametrized_sard_ae
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {M : Set E} (hM : IsOpen M) {P : Set F} (hP : IsOpen P)
    {f : E × F → G} {k : ℕ∞ω}
    (hk : ((max 0 (Module.finrank ℝ E - Module.finrank ℝ G) + 1 : ℕ) : ℕ∞ω) ≤ k)
    (hf : ContDiffOn ℝ k f (M ×ˢ P)) {y : G}
    (hreg : ∀ z ∈ M ×ˢ P, f z = y → Surjective (fderiv ℝ f z)) :
    volume {p ∈ P | ¬ ∀ x ∈ M, f (x, p) = y → Surjective (fderiv ℝ (fun x' ↦ f (x', p)) x)} = 0 :=
  parametrized_sard_addHaar hM hP hk hf hreg volume

end ParametrizedSard

/-! ### 2. 1D Homotopy Function and Boundary Characterization -/

section Homotopy1DDef

/-- Random diagonal perturbation matrix `A(K) = diag(a_1, …, a_n)` for `K = (a_1, …, a_n)`. -/
@[expose] def randomDiag1D {n : ℕ} (K : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal K

theorem randomDiag1D_def {n : ℕ} (K : Fin n → ℝ) :
    randomDiag1D K = Matrix.diagonal K :=
  rfl

@[simp, grind =]
theorem randomDiag1D_apply {n : ℕ} (K : Fin n → ℝ) (i j : Fin n) :
    randomDiag1D K i j = if i = j then K i else 0 :=
  Matrix.diagonal_apply K i j

/-- One-dimensional homotopy map
`H(φ, λ, t) = ((1 - t) A(K) φ + D φ + t β φ³ - λ φ, (1/2) (1/h - φᵀ φ))`. -/
@[expose] noncomputable def homotopy1D {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (K : Fin n → ℝ) (φ : Fin n → ℝ) (lam t : ℝ) : (Fin n → ℝ) × ℝ :=
  ((1 - t) • (randomDiag1D K *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ,
    (1 / 2 : ℝ) * (1 / h - dotProduct φ φ))

theorem homotopy1D_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (K : Fin n → ℝ) (φ : Fin n → ℝ) (lam t : ℝ) :
    homotopy1D D β h K φ lam t =
      ((1 - t) • (randomDiag1D K *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ,
        (1 / 2 : ℝ) * (1 / h - dotProduct φ φ)) :=
  rfl

@[simp, grind =]
theorem homotopy1D_fst {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (K : Fin n → ℝ) (φ : Fin n → ℝ) (lam t : ℝ) :
    (homotopy1D D β h K φ lam t).1 =
      (1 - t) • (randomDiag1D K *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ :=
  rfl

@[simp, grind =]
theorem homotopy1D_snd {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (K : Fin n → ℝ) (φ : Fin n → ℝ) (lam t : ℝ) :
    (homotopy1D D β h K φ lam t).2 = (1 / 2 : ℝ) * (1 / h - dotProduct φ φ) :=
  rfl

/-- Parameter-extended homotopy map `\tilde{H}((φ, λ, t), K) = H(φ, λ, t)` used for Parametrized
Sard's Theorem. -/
@[expose] noncomputable def extHomotopy1D {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × ℝ :=
  homotopy1D D β h z.2 z.1.1 z.1.2.1 z.1.2.2

theorem extHomotopy1D_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)) :
    extHomotopy1D D β h z = homotopy1D D β h z.2 z.1.1 z.1.2.1 z.1.2.2 :=
  rfl

@[simp, grind =]
theorem extHomotopy1D_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)) :
    extHomotopy1D D β h z = homotopy1D D β h z.2 z.1.1 z.1.2.1 z.1.2.2 :=
  rfl

/-- At `t = 0`, `homotopy1D D β h K φ lam 0 = 0` characterizes normalized eigenpairs of
`randomDiag1D K + D`. -/
theorem homotopy1D_zero_iff {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (K : Fin n → ℝ) (φ : Fin n → ℝ) (lam : ℝ) :
    homotopy1D D β h K φ lam 0 = 0 ↔
      (randomDiag1D K + D) *ᵥ φ - lam • φ = 0 ∧
        (1 / 2 : ℝ) * (1 / h - dotProduct φ φ) = 0 := by
  simp only [homotopy1D_def, Prod.mk_eq_zero, sub_zero, one_smul, zero_mul, zero_smul, add_zero,
    Matrix.add_mulVec]

/-- At `t = 1`, `homotopy1D D β h K φ lam 1 = 0` characterizes solutions of the 1D nonlinear
eigenvalue problem `IsNonlinearEigenpair1D D β h φ lam`. -/
theorem homotopy1D_one_iff_isNonlinearEigenpair1D {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (K : Fin n → ℝ) (φ : Fin n → ℝ) (lam : ℝ) :
    homotopy1D D β h K φ lam 1 = 0 ↔ IsNonlinearEigenpair1D D β h φ lam := by
  simp only [homotopy1D_def, isNonlinearEigenpair1D_iff, Prod.mk_eq_zero, sub_self, zero_smul,
    zero_add, one_mul]

end Homotopy1DDef

/-! ### 3. Tridiagonal Simplicity and Bordered Jacobian Nonsingularity -/

section TridiagonalSimplicity

/-- A square matrix on `Fin n` is *tridiagonal* if all entries outside the main, sub-, and
super-diagonals vanish. -/
def IsTridiagonal {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → T i j = 0

theorem isTridiagonal_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    IsTridiagonal T ↔ ∀ i j : Fin n, i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → T i j = 0 :=
  Iff.rfl

/-- Scalar multiples of a tridiagonal matrix are tridiagonal. -/
theorem IsTridiagonal.smul {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsTridiagonal T) (c : ℝ) :
    IsTridiagonal (c • T) := by
  intro i j hij
  simp [Matrix.smul_apply, hT i j hij]

/-- Sums of tridiagonal matrices are tridiagonal. -/
theorem IsTridiagonal.add {n : ℕ} {T₁ T₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsTridiagonal T₁) (h₂ : IsTridiagonal T₂) :
    IsTridiagonal (T₁ + T₂) := by
  intro i j hij
  simp [Matrix.add_apply, h₁ i j hij, h₂ i j hij]

/-- Diagonal matrices are tridiagonal. -/
theorem isTridiagonal_diagonal {n : ℕ} (d : Fin n → ℝ) :
    IsTridiagonal (Matrix.diagonal d) := by
  intro i j hij
  have hne : i ≠ j := by rintro rfl; omega
  simp [hne]

/-- The 1D discrete Gross–Pitaevskii stiffness matrix `stiffness1D h v` is tridiagonal. -/
theorem isTridiagonal_stiffness1D {n : ℕ} (h : ℝ) (v : Fin n → ℝ) :
    IsTridiagonal (stiffness1D h v) := by
  intro i j hij
  have hne : i ≠ j := by rintro rfl; omega
  rw [stiffness1D_apply, ite_eq_right_iff.mpr (fun h1 ↦ (hne h1).elim), add_zero]
  simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hne' : i.1 ≠ j.1 := fun h1 ↦ hne (Fin.ext h1)
  have hnadj : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  rw [ite_eq_right_iff.mpr (fun h1 ↦ (hne' h1).elim),
    ite_eq_right_iff.mpr (fun h1 ↦ (hnadj h1).elim)]
  ring

/-- **Forward recurrence for tridiagonal matrices**: if `T` is tridiagonal with nonzero
superdiagonal entries, then any vector `u` satisfying `T *ᵥ u = 0` and `u 0 = 0` is identically
zero. -/
theorem tridiagonal_mulVec_eq_zero_of_zero {n : ℕ} (hn : 1 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsTridiagonal T)
    (hsup : ∀ (k : ℕ) (hk : k + 1 < n), T ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0)
    {u : Fin n → ℝ} (hTu : T *ᵥ u = 0) (hu0 : u ⟨0, by omega⟩ = 0) :
    u = 0 := by
  have hcoord : ∀ (m : ℕ) (hm : m < n), u ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => exact hu0
      | succ k =>
        have hrow : (T *ᵥ u) ⟨k, by omega⟩ = 0 := congrFun hTu ⟨k, by omega⟩
        simp only [mulVec, dotProduct] at hrow
        have hsum : ∑ j : Fin n, T ⟨k, by omega⟩ j * u j =
            T ⟨k, by omega⟩ ⟨k + 1, hm⟩ * u ⟨k + 1, hm⟩ := by
          refine Finset.sum_eq_single (⟨k + 1, hm⟩ : Fin n) (fun j _ hj ↦ ?_) (fun hmem ↦ ?_)
          · rcases lt_trichotomy j.1 (k + 1) with hlt | heq | hgt
            · have huj : u j = 0 := ih j.1 hlt j.2
              rw [huj, mul_zero]
            · exact (hj (Fin.ext heq)).elim
            · rw [hT ⟨k, by omega⟩ j (Or.inl hgt), zero_mul]
          · exact (hmem (Finset.mem_univ _)).elim
        rw [hsum] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hsup k hm)
  ext i
  exact hcoord i.1 i.2

/-- **Simplicity of eigenvalues for tridiagonal matrices**: if `T` is tridiagonal with nonzero
superdiagonal entries and `T *ᵥ φ = 0` with `φ ≠ 0`, then `φ 0 ≠ 0` and every `u` with
`T *ᵥ u = 0` is a scalar multiple of `φ`. -/
theorem tridiagonal_ker_smul_eq {n : ℕ} (hn : 1 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsTridiagonal T)
    (hsup : ∀ (k : ℕ) (hk : k + 1 < n), T ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0)
    {φ : Fin n → ℝ} (hTφ : T *ᵥ φ = 0) (hφ : φ ≠ 0)
    {u : Fin n → ℝ} (hTu : T *ᵥ u = 0) :
    u = (u ⟨0, by omega⟩ / φ ⟨0, by omega⟩) • φ := by
  have hφ0 : φ ⟨0, by omega⟩ ≠ 0 := fun h0 ↦
    hφ (tridiagonal_mulVec_eq_zero_of_zero hn hT hsup hTφ h0)
  set c : ℝ := u ⟨0, by omega⟩ / φ ⟨0, by omega⟩
  have hw : u - c • φ = 0 := by
    refine tridiagonal_mulVec_eq_zero_of_zero hn hT hsup ?_ ?_
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hTu, hTφ, smul_zero, sub_zero]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, div_mul_cancel₀ _ hφ0, sub_self]
  exact sub_eq_zero.mp hw

/-- **Bordered Jacobian nonsingularity**: if `T` is a symmetric tridiagonal matrix with nonzero
superdiagonal entries, `T *ᵥ φ = 0`, and `φ ⬝ᵥ φ ≠ 0`, then the bordered linear map
`(u, α) ↦ (T *ᵥ u - α • φ, - (φ ⬝ᵥ u))` is surjective. -/
theorem bordered_tridiagonal_surjective {n : ℕ} (hn : 1 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hSymm : T.IsSymm) (hT : IsTridiagonal T)
    (hsup : ∀ (k : ℕ) (hk : k + 1 < n), T ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0)
    {φ : Fin n → ℝ} (hTφ : T *ᵥ φ = 0) (hφ_norm : dotProduct φ φ ≠ 0) :
    Surjective (fun p : (Fin n → ℝ) × ℝ ↦ (T *ᵥ p.1 - p.2 • φ, -dotProduct φ p.1)) := by
  let B : (Fin n → ℝ) × ℝ →ₗ[ℝ] (Fin n → ℝ) × ℝ :=
    { toFun := fun p ↦ (T *ᵥ p.1 - p.2 • φ, -dotProduct φ p.1)
      map_add' := fun p q ↦ by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [Prod.mk_add_mk, Prod.fst_add, dotProduct_add]
          ring
      map_smul' := fun c p ↦ by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · simp only [Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
          ring
        · simp only [Prod.smul_mk, Prod.smul_fst, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
          ring }
  change Surjective B
  rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero]
  rintro ⟨u, α⟩ hB
  simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, neg_eq_zero] at hB
  rcases hB with ⟨huα, hφu⟩
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hφ_norm (by simp [h0])
  have hdot : dotProduct φ (T *ᵥ u - α • φ) = 0 := by rw [huα, dotProduct_zero]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hSymm.eq, hTφ, zero_dotProduct, zero_sub, neg_eq_zero, mul_eq_zero] at hdot
  have hα : α = 0 := hdot.resolve_right hφ_norm
  have hTu : T *ᵥ u = 0 := by simpa [hα] using huα
  have hu_smul := tridiagonal_ker_smul_eq hn hT hsup hTφ hφ_ne hTu
  rw [hu_smul, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hφu
  have hc : u ⟨0, by omega⟩ / φ ⟨0, by omega⟩ = 0 := hφu.resolve_right hφ_norm
  have hu : u = 0 := by rw [hu_smul, hc, zero_smul]
  exact Prod.ext hu hα

end TridiagonalSimplicity

/-! ### 4. Theorem 3.2: Regularity and Boundedness of the 1D Homotopy -/

section Theorem32

/-- Explicit formula for the Fréchet derivative of `extHomotopy1D D β h` at `((φ, lam, t), K)`. -/
private theorem exists_hasFDerivAt_extHomotopy1D {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (φ : Fin n → ℝ) (lam t : ℝ) (K : Fin n → ℝ) :
    ∃ L : (((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) × ℝ,
      HasFDerivAt (extHomotopy1D D β h) L ((φ, lam, t), K) ∧
      ∀ d : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ),
        L d =
          (((1 - t) • randomDiag1D K + D +
              (3 * t * β) • Matrix.diagonal (fun i ↦ φ i ^ 2) -
              lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ d.1.1 -
            d.1.2.1 • φ +
            d.1.2.2 • (β • vecCube φ - randomDiag1D K *ᵥ φ) +
            (1 - t) • (randomDiag1D φ *ᵥ d.2),
          -dotProduct φ d.1.1) := by
  have h_fst1 : HasFDerivAt (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.1.1)
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × ℝ × ℝ) (Fin n → ℝ)))
      ((φ, lam, t), K) :=
    hasFDerivAt_fst.comp _ hasFDerivAt_fst
  have h_t : HasFDerivAt (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.1.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × ℝ × ℝ) (Fin n → ℝ))))
      ((φ, lam, t), K) :=
    hasFDerivAt_snd.comp _ (hasFDerivAt_snd.comp _ hasFDerivAt_fst)
  have h_lam : HasFDerivAt (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.1.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × ℝ × ℝ) (Fin n → ℝ))))
      ((φ, lam, t), K) :=
    hasFDerivAt_fst.comp _ (hasFDerivAt_snd.comp _ hasFDerivAt_fst)
  have h_φ : ∀ j : Fin n,
      HasFDerivAt (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.1.1 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
          ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (ℝ × ℝ)).comp
            (ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × ℝ × ℝ) (Fin n → ℝ))))
        ((φ, lam, t), K) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp
      ((φ, lam, t), K) h_fst1
  have h_K : ∀ i : Fin n,
      HasFDerivAt (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.2 i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × ℝ × ℝ) (Fin n → ℝ)))
        ((φ, lam, t), K) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp
      ((φ, lam, t), K) hasFDerivAt_snd
  have hf1 : ∀ i : Fin n, ∃ L₁ : (((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ,
      HasFDerivAt
        (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ (extHomotopy1D D β h z).1 i) L₁
        ((φ, lam, t), K) ∧
      ∀ d : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ),
        L₁ d = (((1 - t) • randomDiag1D K + D +
              (3 * t * β) • Matrix.diagonal (fun i ↦ φ i ^ 2) -
              lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ d.1.1 -
            d.1.2.1 • φ +
            d.1.2.2 • (β • vecCube φ - randomDiag1D K *ᵥ φ) +
            (1 - t) • (randomDiag1D φ *ᵥ d.2)) i := by
    intro i
    have hcoord : (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦
        (extHomotopy1D D β h z).1 i) =
        fun z ↦ (1 - z.1.2.2) * (z.2 i * z.1.1 i) +
          (∑ j : Fin n, D i j * z.1.1 j) +
          (z.1.2.2 * β) * (z.1.1 i * (z.1.1 i * z.1.1 i)) - z.1.2.1 * z.1.1 i := by
      ext z
      simp only [extHomotopy1D_def, homotopy1D_def, randomDiag1D_def, Matrix.mulVec_diagonal,
        vecCube_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [mulVec, dotProduct]
      ring
    rw [hcoord]
    have h1 := ((hasFDerivAt_const (1 : ℝ) _).sub h_t).mul ((h_K i).mul (h_φ i))
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (h_φ j).const_mul (D i j)
    have h3 := (h_t.mul_const β).mul ((h_φ i).mul ((h_φ i).mul (h_φ i)))
    have h4 := h_lam.mul (h_φ i)
    refine ⟨_, ((h1.add h2).add h3).sub h4, fun d ↦ ?_⟩
    simp only [sub_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
      randomDiag1D_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_diagonal, Matrix.one_mulVec, vecCube_apply, smul_eq_mul]
    simp only [mulVec, dotProduct]
    ring
  choose L₁ hL₁ hL₁_apply using hf1
  have hf2 : ∃ L₂ : (((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ,
      HasFDerivAt
        (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ (extHomotopy1D D β h z).2) L₂
        ((φ, lam, t), K) ∧
      ∀ d : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ), L₂ d = -dotProduct φ d.1.1 := by
    have hcoord2 : (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦
        (extHomotopy1D D β h z).2) =
        fun z ↦ (1 / 2 : ℝ) * (1 / h - ∑ i : Fin n, z.1.1 i * z.1.1 i) := by
      ext z
      simp [homotopy1D_def, dotProduct]
    rw [hcoord2]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (h_φ i).mul (h_φ i)
    refine ⟨_, ((hasFDerivAt_const (1 / h) _).sub hsum).const_mul (1 / 2 : ℝ), fun d ↦ ?_⟩
    simp only [smul_apply, sub_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', zero_apply, smul_eq_mul,
      dotProduct]
    simp only [zero_sub, mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨L₂, hL₂, hL₂_apply⟩ := hf2
  refine ⟨(ContinuousLinearMap.pi L₁).prod L₂, (hasFDerivAt_pi.mpr hL₁).prodMk hL₂, fun d ↦ ?_⟩
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, hL₁_apply]
  · simp only [ContinuousLinearMap.prod_apply, hL₂_apply]

/-- The extended 1D homotopy `extHomotopy1D D β h` is `C^⊤` on the entire ambient space. -/
theorem contDiff_extHomotopy1D {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (extHomotopy1D D β h) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hlam : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hφ : ∀ j : Fin n, ContDiff ℝ (⊤ : ℕ∞ω)
      (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.1.1 j) := fun j ↦
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp (contDiff_fst.comp contDiff_fst)
  have hK : ∀ i : Fin n, ContDiff ℝ (⊤ : ℕ∞ω)
      (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦ z.2 i) := fun i ↦
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_snd
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.mpr fun i ↦ ?_
    have hcoord : (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦
        ((1 - z.1.2.2) • randomDiag1D z.2 *ᵥ z.1.1 + D *ᵥ z.1.1 +
          (z.1.2.2 * β) • vecCube z.1.1 - z.1.2.1 • z.1.1) i) =
        fun z ↦ (1 - z.1.2.2) * (z.2 i * z.1.1 i) +
          (∑ j : Fin n, D i j * z.1.1 j) +
          (z.1.2.2 * β) * (z.1.1 i ^ 3) - z.1.2.1 * z.1.1 i := by
      ext z
      simp [mulVec, dotProduct, randomDiag1D_def, Matrix.diagonal_apply, vecCube_def]
    rw [hcoord]
    exact ((((contDiff_const.sub ht).mul ((hK i).mul (hφ i))).add
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (hφ j))).add
      ((ht.mul contDiff_const).mul ((hφ i).pow 3))).sub
      (hlam.mul (hφ i))
  · have hcoord2 : (fun z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) ↦
        (1 / 2 : ℝ) * (1 / h - dotProduct z.1.1 z.1.1)) =
        fun z ↦ (1 / 2 : ℝ) * (1 / h - ∑ i : Fin n, z.1.1 i * z.1.1 i) := by
      ext z
      simp [dotProduct]
    rw [hcoord2]
    exact contDiff_const.mul
      (contDiff_const.sub (ContDiff.sum fun i _ ↦ (hφ i).mul (hφ i)))

/-- **Submersion property of `extHomotopy1D` on `t < 1`**: for `1 ≤ n` and `h ≠ 0`, `0` is a
regular value of `extHomotopy1D (stiffness1D h v) β h` at every `((φ, lam, t), K)` with `t < 1`. -/
theorem isRegularValue_extHomotopy1D {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : h ≠ 0)
    (β : ℝ) (v : Fin n → ℝ)
    {z : ((Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)} (ht : z.1.2.2 < 1)
    (hz : extHomotopy1D (stiffness1D h v) β h z = 0) :
    Surjective (fderiv ℝ (extHomotopy1D (stiffness1D h v) β h) z) := by
  rcases z with ⟨⟨φ, lam, t⟩, K⟩
  dsimp only at ht hz
  obtain ⟨L, hL, hL_apply⟩ := exists_hasFDerivAt_extHomotopy1D (stiffness1D h v) β h φ lam t K
  rw [hL.fderiv]
  rw [extHomotopy1D_apply, homotopy1D_def, Prod.mk_eq_zero] at hz
  rcases hz with ⟨hz1, hz2⟩
  set D := stiffness1D h v
  set T : Matrix (Fin n) (Fin n) ℝ :=
    (1 - t) • randomDiag1D K + D + (t * β) • Matrix.diagonal (fun i ↦ φ i ^ 2) -
      lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hSymm : T.IsSymm :=
    ((((isSymm_diagonal K).smul (1 - t)).add (isSymm_stiffness1D h v)).add
      ((isSymm_diagonal _).smul (t * β))).sub (Matrix.isSymm_one.smul lam)
  have hT_eq : T = (1 - t) • randomDiag1D K + D +
      (t * β) • Matrix.diagonal (fun i ↦ φ i ^ 2) +
      (-lam) • Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    simp [T, sub_eq_add_neg, Matrix.diagonal_one]
  have hT_tri : IsTridiagonal T := by
    rw [hT_eq]
    exact (((isTridiagonal_diagonal K).smul (1 - t)).add (isTridiagonal_stiffness1D h v) |>.add
      ((isTridiagonal_diagonal _).smul (t * β))).add
      ((isTridiagonal_diagonal (fun _ ↦ (1 : ℝ))).smul (-lam))
  have hsup : ∀ (k : ℕ) (hk : k + 1 < n), T ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0 := by
    intro k hk
    have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]
    have hone0 : (1 : Matrix (Fin n) (Fin n) ℝ) ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 0 :=
      Matrix.one_apply_ne hne
    have hentry : T ⟨k, by omega⟩ ⟨k + 1, hk⟩ = D ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      simp [T, randomDiag1D_def, hone0]
    rw [hentry]
    exact (stiffness1D_adj_neg hh v _ _ (Or.inl rfl)).ne
  have hTφ : T *ᵥ φ = 0 := by
    have hTφ_mul : T *ᵥ φ = (1 - t) • (randomDiag1D K *ᵥ φ) + D *ᵥ φ +
        (t * β) • (Matrix.diagonal (fun i ↦ φ i ^ 2) *ᵥ φ) - lam • φ := by
      simp [T, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hTφ_mul]
    ext i
    have hi := congrFun hz1 i
    simp only [randomDiag1D_def, Matrix.mulVec_diagonal, vecCube_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith [show (t * β) * (φ i ^ 2 * φ i) = (t * β) * (φ i ^ 3) by ring]
  have hφ_norm : dotProduct φ φ ≠ 0 := by
    have hh2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hsub : 1 / h - dotProduct φ φ = 0 := (mul_eq_zero.mp hz2).resolve_left hh2
    have hdot_eq : dotProduct φ φ = 1 / h := sub_eq_zero.mp hsub |>.symm
    rw [hdot_eq]
    exact one_div_ne_zero hh
  intro ⟨w, r⟩
  obtain ⟨⟨u, α⟩, hb⟩ := bordered_tridiagonal_surjective hn hSymm hT_tri hsup hTφ hφ_norm (w, r)
  simp only [Prod.mk.injEq] at hb
  rcases hb with ⟨hbw, hbr⟩
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  let κ : Fin n → ℝ := fun i ↦ -(2 * t * β * φ i * u i) / (1 - t)
  refine ⟨((u, α, 0), κ), ?_⟩
  rw [hL_apply]
  refine Prod.ext ?_ hbr
  have hT_mul : (((1 - t) • randomDiag1D K + D +
      (3 * t * β) • Matrix.diagonal (fun i ↦ φ i ^ 2) -
      lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u) =
      T *ᵥ u + (2 * t * β) • (Matrix.diagonal (fun i ↦ φ i ^ 2) *ᵥ u) := by
    ext i
    simp only [T, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hT_mul]
  ext i
  have hwi := congrFun hbw i
  simp only [randomDiag1D_def, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, zero_smul, add_zero, κ] at hwi ⊢
  have hcancel : (1 - t) * (φ i * (-(2 * t * β * φ i * u i) / (1 - t))) =
      -(2 * t * β * φ i ^ 2 * u i) := by
    field_simp [ht1]
  rw [hcancel]
  linarith

/-- **Theorem 3.2 (i)**: for `1 ≤ n`, `0 < h`, `β : ℝ`, and `v : Fin n → ℝ`, for almost every
parameter vector `K : Fin n → ℝ` (with respect to Lebesgue measure on `Fin n → ℝ`), `0` is a
regular value of the 1D homotopy `homotopy1D (stiffness1D h v) β h K` on
`ℝ^n × ℝ × [0, 1)`. -/
theorem ae_isRegularValue_homotopy1D {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    (β : ℝ) (v : Fin n → ℝ) :
    volume {K : Fin n → ℝ | ¬ ∀ (φ : Fin n → ℝ) (lam t : ℝ), t ∈ Set.Ico 0 1 →
      homotopy1D (stiffness1D h v) β h K φ lam t = 0 →
      Surjective (fderiv ℝ (fun z : (Fin n → ℝ) × ℝ × ℝ ↦
        homotopy1D (stiffness1D h v) β h K z.1 z.2.1 z.2.2) (φ, lam, t))} = 0 := by
  let M : Set ((Fin n → ℝ) × ℝ × ℝ) := {z | z.2.2 < 1}
  have hM : IsOpen M := isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have hSard := parametrized_sard_ae hM isOpen_univ (f := extHomotopy1D (stiffness1D h v) β h)
    (k := (⊤ : ℕ∞ω)) (le_top) (contDiff_extHomotopy1D (stiffness1D h v) β h).contDiffOn
    (y := 0) (fun z hz h0 ↦ isRegularValue_extHomotopy1D hn hh.ne' β v hz.1 h0)
  refine measure_mono_null (fun K hK ↦ ?_) hSard
  refine ⟨trivial, fun hall ↦ hK fun φ lam t ht h0 ↦ ?_⟩
  exact hall (φ, lam, t) ht.2 h0

/-- For any vector `φ : Fin n → ℝ`, `∑ i, (φ i ^ 2) ^ 2 ≤ (dotProduct φ φ) ^ 2`. -/
private theorem sum_sq_sq_le_dotProduct_sq {n : ℕ} (φ : Fin n → ℝ) :
    ∑ i : Fin n, (φ i ^ 2) ^ 2 ≤ (dotProduct φ φ) ^ 2 := by
  simp only [dotProduct]
  have hnonneg : ∀ i : Fin n, 0 ≤ φ i * φ i := fun i ↦ mul_self_nonneg (φ i)
  have hsq_eq : ∀ i : Fin n, (φ i ^ 2) ^ 2 = (φ i * φ i) ^ 2 := fun i ↦ by ring
  simp_rw [hsq_eq]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ φ a * φ a := hnonneg a
    have hs0 : 0 ≤ ∑ i ∈ s, φ i * φ i := Finset.sum_nonneg fun i _ ↦ hnonneg i
    nlinarith

/-- **Theorem 3.2 (ii) (a priori norm bounds)**: for `1 ≤ n`, `0 < h`, `β : ℝ`, `v : Fin n → ℝ`,
and `K : Fin n → ℝ`, every `(φ, lam, t)` with `t ∈ [0, 1)` solving
`homotopy1D (stiffness1D h v) β h K φ lam t = 0` satisfies `φ ⬝ᵥ φ = 1 / h`,
`‖φ‖ ≤ 1 / √h`, and `|lam| ≤ ‖randomDiag1D K‖ + ‖stiffness1D h v‖ + |β| / h`. -/
theorem homotopy1D_solution_bounds {n : ℕ} {h : ℝ} (hh : 0 < h)
    (β : ℝ) (v : Fin n → ℝ) (K : Fin n → ℝ)
    {φ : Fin n → ℝ} {lam t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (h0 : homotopy1D (stiffness1D h v) β h K φ lam t = 0) :
    dotProduct φ φ = 1 / h ∧
      ‖φ‖ ≤ 1 / Real.sqrt h ∧
      |lam| ≤ ‖randomDiag1D K‖ + ‖stiffness1D h v‖ + |β| / h := by
  rw [homotopy1D_def, Prod.mk_eq_zero] at h0
  rcases h0 with ⟨h1, h2⟩
  have hh2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hdot : dotProduct φ φ = 1 / h :=
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hh2)).symm
  have hφ_norm : ‖φ‖ ≤ 1 / Real.sqrt h := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hsq_le : φ i ^ 2 ≤ dotProduct φ φ := by
      rw [dotProduct]
      have hterm : φ i ^ 2 = φ i * φ i := sq (φ i)
      rw [hterm]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (φ j)) (Finset.mem_univ i)
    rw [hdot] at hsq_le
    have habs : |φ i| ≤ Real.sqrt (1 / h) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at habs
  have hquad : ∀ M : Matrix (Fin n) (Fin n) ℝ, |dotProduct φ (M *ᵥ φ)| ≤ ‖M‖ * (1 / h) := by
    intro M
    let x : EuclideanSpace ℝ (Fin n) := toLp 2 φ
    have hx_norm : ‖x‖ ^ 2 = dotProduct φ φ := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, dotProduct, sq]
    have hinner : dotProduct φ (M *ᵥ φ) =
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x) := by
      simpa [x] using (Matrix.inner_toEuclideanCLM (n := Fin n) M x x).symm
    rw [hinner]
    calc |inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x)|
        ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x‖ := abs_real_inner_le_norm x _
      _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M‖ * ‖x‖) := by
          gcongr
          exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M).le_opNorm x
      _ = ‖M‖ * ‖x‖ ^ 2 := by
          rw [Matrix.cstar_norm_def]
          ring
      _ = ‖M‖ * (1 / h) := by rw [hx_norm, hdot]
  have hcub : |dotProduct φ (vecCube φ)| ≤ (1 / h) ^ 2 := by
    have hcub_eq : dotProduct φ (vecCube φ) = ∑ i : Fin n, (φ i ^ 2) ^ 2 := by
      simp only [dotProduct, vecCube_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcub_eq, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (φ i ^ 2))]
    calc ∑ i : Fin n, (φ i ^ 2) ^ 2
        ≤ (dotProduct φ φ) ^ 2 := sum_sq_sq_le_dotProduct_sq φ
      _ = (1 / h) ^ 2 := by rw [hdot]
  have hlam_eq : lam = h * ((1 - t) * dotProduct φ (randomDiag1D K *ᵥ φ) +
      dotProduct φ (stiffness1D h v *ᵥ φ) + (t * β) * dotProduct φ (vecCube φ)) := by
    have hdot1 : dotProduct φ ((1 - t) • (randomDiag1D K *ᵥ φ) +
        stiffness1D h v *ᵥ φ + (t * β) • vecCube φ - lam • φ) = 0 := by
      rw [h1, dotProduct_zero]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot] at hdot1
    have hmul : lam * (1 / h) = (1 - t) * dotProduct φ (randomDiag1D K *ᵥ φ) +
        dotProduct φ (stiffness1D h v *ᵥ φ) + (t * β) * dotProduct φ (vecCube φ) := by
      linarith
    calc lam = h * (lam * (1 / h)) := by field_simp [hh.ne']
      _ = _ := by rw [hmul]
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have ht1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hlam_bound : |lam| ≤ ‖randomDiag1D K‖ + ‖stiffness1D h v‖ + |β| / h := by
    rw [hlam_eq, abs_mul, abs_of_pos hh]
    have htri : |(1 - t) * dotProduct φ (randomDiag1D K *ᵥ φ) +
        dotProduct φ (stiffness1D h v *ᵥ φ) + (t * β) * dotProduct φ (vecCube φ)| ≤
        (1 - t) * |dotProduct φ (randomDiag1D K *ᵥ φ)| +
          |dotProduct φ (stiffness1D h v *ᵥ φ)| +
          (t * |β|) * |dotProduct φ (vecCube φ)| := by
      calc |(1 - t) * dotProduct φ (randomDiag1D K *ᵥ φ) +
            dotProduct φ (stiffness1D h v *ᵥ φ) + (t * β) * dotProduct φ (vecCube φ)|
          ≤ |(1 - t) * dotProduct φ (randomDiag1D K *ᵥ φ) +
              dotProduct φ (stiffness1D h v *ᵥ φ)| +
            |(t * β) * dotProduct φ (vecCube φ)| := abs_add_le _ _
        _ ≤ |(1 - t) * dotProduct φ (randomDiag1D K *ᵥ φ)| +
              |dotProduct φ (stiffness1D h v *ᵥ φ)| +
              |(t * β) * dotProduct φ (vecCube φ)| := by
            gcongr
            exact abs_add_le _ _
        _ = (1 - t) * |dotProduct φ (randomDiag1D K *ᵥ φ)| +
              |dotProduct φ (stiffness1D h v *ᵥ φ)| +
              (t * |β|) * |dotProduct φ (vecCube φ)| := by
            rw [abs_mul, abs_of_nonneg ht0, abs_mul, abs_mul, abs_of_nonneg ht.1]
    have hb1 : (1 - t) * |dotProduct φ (randomDiag1D K *ᵥ φ)| ≤
        (1 - t) * (‖randomDiag1D K‖ * (1 / h)) :=
      mul_le_mul_of_nonneg_left (hquad (randomDiag1D K)) ht0
    have hb2 : |dotProduct φ (stiffness1D h v *ᵥ φ)| ≤ ‖stiffness1D h v‖ * (1 / h) :=
      hquad (stiffness1D h v)
    have hb3 : (t * |β|) * |dotProduct φ (vecCube φ)| ≤ (t * |β|) * (1 / h) ^ 2 :=
      mul_le_mul_of_nonneg_left hcub (mul_nonneg ht.1 (abs_nonneg β))
    have hsum_b : |(1 - t) * dotProduct φ (randomDiag1D K *ᵥ φ) +
        dotProduct φ (stiffness1D h v *ᵥ φ) + (t * β) * dotProduct φ (vecCube φ)| ≤
        (1 - t) * (‖randomDiag1D K‖ * (1 / h)) +
          ‖stiffness1D h v‖ * (1 / h) + (t * |β|) * (1 / h) ^ 2 := by
      linarith
    have ht1_norm : (1 - t) * ‖randomDiag1D K‖ ≤ 1 * ‖randomDiag1D K‖ :=
      mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    have ht2_norm : t * |β| ≤ 1 * |β| :=
      mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg β)
    calc h * |(1 - t) * dotProduct φ (randomDiag1D K *ᵥ φ) +
          dotProduct φ (stiffness1D h v *ᵥ φ) + (t * β) * dotProduct φ (vecCube φ)|
        ≤ h * ((1 - t) * (‖randomDiag1D K‖ * (1 / h)) +
            ‖stiffness1D h v‖ * (1 / h) + (t * |β|) * (1 / h) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_b hh.le
      _ = (1 - t) * ‖randomDiag1D K‖ + ‖stiffness1D h v‖ + (t * |β|) / h := by
          field_simp [hh.ne']
      _ ≤ 1 * ‖randomDiag1D K‖ + ‖stiffness1D h v‖ + (1 * |β|) / h := by
          gcongr
      _ = ‖randomDiag1D K‖ + ‖stiffness1D h v‖ + |β| / h := by ring
  exact ⟨hdot, hφ_norm, hlam_bound⟩

/-- **Theorem 3.2 (ii) (boundedness of homotopy paths)**: for `0 < h`, `β : ℝ`, `v : Fin n → ℝ`,
and `K : Fin n → ℝ`, the zero set
`{(φ, λ, t) ∈ ℝ^n × ℝ × [0, 1) | H(φ, λ, t) = 0}` is bounded in `(Fin n → ℝ) × ℝ × ℝ`. -/
theorem homotopy1D_zeroSet_bounded {n : ℕ} {h : ℝ} (hh : 0 < h)
    (β : ℝ) (v : Fin n → ℝ) (K : Fin n → ℝ) :
    Bornology.IsBounded
      {z : (Fin n → ℝ) × ℝ × ℝ |
        z.2.2 ∈ Set.Ico 0 1 ∧ homotopy1D (stiffness1D h v) β h K z.1 z.2.1 z.2.2 = 0} := by
  let R : ℝ :=
    max (1 / Real.sqrt h) (max (‖randomDiag1D K‖ + ‖stiffness1D h v‖ + |β| / h) 1)
  refine (Metric.isBounded_iff_subset_closedBall (0 : (Fin n → ℝ) × ℝ × ℝ)).mpr ⟨R, ?_⟩
  rintro ⟨φ, lam, t⟩ ⟨ht, h0⟩
  obtain ⟨_, hφ, hlam⟩ := homotopy1D_solution_bounds hh β v K ht h0
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  refine max_le (hφ.trans (le_max_left _ _)) (max_le ?_ ?_)
  · exact (Real.norm_eq_abs lam ▸ hlam).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    exact (Real.norm_eq_abs t ▸ ht_abs).trans ((le_max_right _ _).trans (le_max_right _ _))

end Theorem32

end Papers.arxiv_2101_09043
