module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07460.ComplementedKernels
public import Papers.arxiv_2112_07460.TangentLinearized

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Functional Dependence under `CRC+` and the Abadie Tangent-Cone Theorem (`arXiv:2112.07460v5`)

This module formalizes Section 5 (`\label{section:CRCandfunctional}`) and the main Abadie
constraint-qualification theorem of Section 7 (`\label{section:main_result}`) of
Bednarczuk–Leśniewski–Rutkowski (`arXiv:2112.07460v5`) under standard Lean axioms:

1. **Banach Rank and Local Representation Exports (§5)**:
   `rank_theorem` (`\label{theorem:rank}`) and `local_representation_theorem`
   (`\label{theorem:local_representation}`).
2. **Nonlinear Functional Dependence under `CRC+` (§5)**:
   `proposition_functional_dependence` (`\label{proposition:functional_dependence}`,
   `\label{fun_dep}`) and its basis-coordinate specialization
   `proposition_functional_dependence_coordConstraint`, constructing global `C^1` maps
   `h_l : Y(J₂) → ℝ` (`l ∈ J₁ \ J₂`) representing redundant constraints locally as functions of the
   `J₂`-basis coordinates.
3. **Lyusternik Theorem and `CRC+` Derivative Surjectivity (§7)**:
   `ljusternik_theorem` (`\label{theorem:Ljusternik}`, `\label{lust1}`, `\label{lust2}`) and
   `surjective_fderiv_subsetCoeffSpace_of_holdsCRCPlus`.
4. **Feasible Tangent Curves and Abadie Equality under `RCRCQ+` and `(H1)` (§7)**:
   `exists_feasible_curve_of_holdsRCRCQPlus`, `theorem_tangent_cone`
   (`\label{theorem:tangent_cone}`), and `theorem_tangent_cone_of_union_eq_univ`.

## Main declarations

- `Papers.«arxiv-2112.07460».rank_theorem`,
  `Papers.«arxiv-2112.07460».local_representation_theorem`
- `Papers.«arxiv-2112.07460».proposition_functional_dependence`,
  `Papers.«arxiv-2112.07460».proposition_functional_dependence_coordConstraint`
- `Papers.«arxiv-2112.07460».ljusternik_theorem`,
  `Papers.«arxiv-2112.07460».surjective_fderiv_subsetCoeffSpace_of_holdsCRCPlus`
- `Papers.«arxiv-2112.07460».exists_feasible_curve_of_holdsRCRCQPlus`,
  `Papers.«arxiv-2112.07460».theorem_tangent_cone`,
  `Papers.«arxiv-2112.07460».theorem_tangent_cone_of_union_eq_univ`

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- `\label{theorem:rank}` (L1792–1806): `rank_theorem`.
- `\label{theorem:local_representation}` (L1811–1819): `local_representation_theorem`.
- `\label{proposition:functional_dependence}`, `\label{fun_dep}` (L1825–1921):
  `proposition_functional_dependence`, `proposition_functional_dependence_coordConstraint`.
- `\label{theorem:Ljusternik}`, `\label{lust1}`, `\label{lust2}` (L2126–2154):
  `ljusternik_theorem`.
- `\label{theorem:tangent_cone}` (L2229–2472):
  `surjective_fderiv_subsetCoeffSpace_of_holdsCRCPlus`,
  `exists_feasible_curve_of_holdsRCRCQPlus`, `theorem_tangent_cone`,
  `theorem_tangent_cone_of_union_eq_univ`.

## Formalization notes

Theorem 5.2 exports the standard Abraham–Marsden–Ratiu Theorem 2.5.14 with codomain `Y₂` and
basepoint shift `f x₀`.
-/

public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal NormedSpace.SeriesCoeffSpace Topology lp

/-! ### 1. Banach Rank and Local Representation Exports (§5) -/

section BanachRankExports

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Banach Constant Rank Theorem in product-chart form: for a `C^n` (`1 ≤ n`) map `f : E → Y` on an
open neighborhood `U` of `x₀` whose derivative `L := fderiv ℝ f x₀` has closed split kernel
`E = E₁ ⊕ ker L` and closed split range `Y = range L ⊕ Y₂`, if `Df(x)|_{E₁}` maps onto
`range Df(x)` near `x₀`, there exist `C^n` local diffeomorphisms `ψ` near `(0, 0) ↦ x₀` and `φ`
near `f x₀ ↦ (0, 0)` satisfying `φ (f (ψ (w, e))) = (w, 0)`. -/
theorem rank_theorem {n : WithTop ℕ∞} {f : E → Y} {U : Set E} {x₀ : E}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hn : 1 ≤ n)
    {E₁ : Submodule ℝ E} (hE : IsCompl E₁ (LinearMap.ker (fderiv ℝ f x₀).toLinearMap))
    (hE₁ : IsClosed (E₁ : Set E))
    {Y₂ : Submodule ℝ Y} (hY : IsCompl (LinearMap.range (fderiv ℝ f x₀).toLinearMap) Y₂)
    (hY₁ : IsClosed ((LinearMap.range (fderiv ℝ f x₀).toLinearMap) : Set Y))
    (hY₂ : IsClosed (Y₂ : Set Y))
    (hconst : ∀ᶠ x in 𝓝 x₀,
      LinearMap.range ((fderiv ℝ f x).comp E₁.subtypeL).toLinearMap =
        LinearMap.range (fderiv ℝ f x).toLinearMap) :
    let L := fderiv ℝ f x₀
    let Y₁ := LinearMap.range L.toLinearMap
    let E₂ := LinearMap.ker L.toLinearMap
    ∃ (ψ : OpenPartialHomeomorph (Y₁ × E₂) E) (φ : OpenPartialHomeomorph Y (Y₁ × Y₂)),
      ((0 : Y₁), (0 : E₂)) ∈ ψ.source ∧ ψ.target ⊆ U ∧ ψ (0, 0) = x₀ ∧
      ContDiffOn ℝ n ψ ψ.source ∧ ContDiffOn ℝ n ψ.symm ψ.target ∧
      f x₀ ∈ φ.source ∧ φ (f x₀) = (0, 0) ∧
      ContDiffOn ℝ n φ φ.source ∧ ContDiffOn ℝ n φ.symm φ.target ∧
      MapsTo f ψ.target φ.source ∧
      ∀ p ∈ ψ.source, φ (f (ψ p)) = (p.1, 0) := by
  intro L Y₁ E₂
  have hE₂ : IsClosed (E₂ : Set E) := L.isClosed_ker
  have hDf_cont : ContinuousAt (fderiv ℝ f) x₀ :=
    ((hf.of_le hn).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx₀)
  have hdisj : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ f x).toLinearMap ⊓ Y₂ = ⊥ := by
    have hiff := Calculus.eventually_disjoint_range_iff_bijective_restrict_of_continuousAt
      hDf_cont hE hE₁ hY hY₁ hY₂
    obtain ⟨T, -, -, -, hTL_eq, -, -, -, -⟩ :=
      Calculus.exists_pseudoInverse_of_isCompl L hE hE₁ hY hY₁ hY₂
    have : CompleteSpace E₁ := hE₁.completeSpace_coe
    let P_E : E →L[ℝ] E₁ := Calculus.complProjFst hE hE₁ hE₂
    let B : E → E₁ →L[ℝ] E₁ := fun x ↦ (P_E.comp T).comp ((fderiv ℝ f x).comp E₁.subtypeL)
    have hB_cont : ContinuousAt B x₀ :=
      ContinuousAt.clm_comp continuousAt_const
        (ContinuousAt.clm_comp hDf_cont continuousAt_const)
    have hB₀ : B x₀ = ((1 : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) := by
      ext ⟨e₁, he₁⟩
      change (P_E (T (L e₁)) : E) = e₁
      rw [hTL_eq e₁ he₁, Calculus.complProjFst_of_mem hE hE₁ hE₂ he₁]
    have hmem_unit : {g : E₁ →L[ℝ] E₁ | IsUnit g} ∈ 𝓝 (B x₀) := by
      rw [hB₀]; exact Units.nhds (1 : (E₁ →L[ℝ] E₁)ˣ)
    filter_upwards [hiff, hB_cont.preimage_mem_nhds hmem_unit, hconst] with x h1 ⟨u, hu⟩ h3
    refine h1.mpr ⟨fun a b hab ↦ ?_, h3⟩
    have hBa : B x a = B x b := by
      change P_E (T (((fderiv ℝ f x).comp E₁.subtypeL) a)) =
        P_E (T (((fderiv ℝ f x).comp E₁.subtypeL) b))
      rw [hab]
    rw [← hu] at hBa
    have ha := congrArg (fun g : E₁ →L[ℝ] E₁ ↦ g a) u.inv_mul
    have hb := congrArg (fun g : E₁ →L[ℝ] E₁ ↦ g b) u.inv_mul
    have h' := congrArg ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) hBa
    change ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁)
      (((u : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) a) = a at ha
    change ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁)
      (((u : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) b) = b at hb
    rw [← ha, ← hb, h']
  obtain ⟨ψ₀, φ₀, -, hψ₀_target, hx₀ψ₀, hψ₀_C, hψ₀symm_C, -, -, -, -, -, -, -,
    hfx₀φ₀, hmaps₀, hφ₀_C, hφ₀symm_C, hcomp₀, -, -⟩ :=
    Calculus.exists_rank_theorem_charts_of_range_disjoint hn hU hx₀ hf
      hE hE₁ hE₂ rfl hY hY₁ hY₂ rfl hdisj
  let p₀ : Y₁ × E₂ := ψ₀.symm x₀
  have hp₀_src : p₀ ∈ ψ₀.source := ψ₀.map_target hx₀ψ₀
  let ψ : OpenPartialHomeomorph (Y₁ × E₂) E :=
    { toFun := fun p ↦ ψ₀ (p₀ + p)
      invFun := fun x ↦ ψ₀.symm x - p₀
      source := (fun p ↦ p₀ + p) ⁻¹' ψ₀.source
      target := ψ₀.target
      map_source' := fun p hp ↦ ψ₀.map_source hp
      map_target' := fun x hx ↦ by
        change p₀ + (ψ₀.symm x - p₀) ∈ ψ₀.source
        rw [add_sub_cancel]
        exact ψ₀.map_target hx
      left_inv' := fun p hp ↦ by
        change ψ₀.symm (ψ₀ (p₀ + p)) - p₀ = p
        rw [ψ₀.left_inv hp, add_sub_cancel_left]
      right_inv' := fun x hx ↦ by
        change ψ₀ (p₀ + (ψ₀.symm x - p₀)) = x
        rw [add_sub_cancel]
        exact ψ₀.right_inv hx
      open_source := ψ₀.open_source.preimage (continuous_const.add continuous_id)
      open_target := ψ₀.open_target
      continuousOn_toFun :=
        ψ₀.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun _ hp ↦ hp
      continuousOn_invFun := ψ₀.continuousOn_symm.sub continuousOn_const }
  let q₀ : Y₁ × Y₂ := (p₀.1, 0)
  let φ : OpenPartialHomeomorph Y (Y₁ × Y₂) :=
    { toFun := fun y ↦ φ₀ y - q₀
      invFun := fun q ↦ φ₀.symm (q + q₀)
      source := φ₀.source
      target := (fun q ↦ q + q₀) ⁻¹' φ₀.target
      map_source' := fun y hy ↦ by
        change (φ₀ y - q₀) + q₀ ∈ φ₀.target
        rw [sub_add_cancel]
        exact φ₀.map_source hy
      map_target' := fun q hq ↦ φ₀.map_target hq
      left_inv' := fun y hy ↦ by
        change φ₀.symm ((φ₀ y - q₀) + q₀) = y
        rw [sub_add_cancel]
        exact φ₀.left_inv hy
      right_inv' := fun q hq ↦ by
        change φ₀ (φ₀.symm (q + q₀)) - q₀ = q
        rw [φ₀.right_inv hq, add_sub_cancel_right]
      open_source := φ₀.open_source
      open_target := φ₀.open_target.preimage (continuous_id.add continuous_const)
      continuousOn_toFun := φ₀.continuousOn.sub continuousOn_const
      continuousOn_invFun :=
        φ₀.continuousOn_symm.comp (continuous_id.add continuous_const).continuousOn fun _ hq ↦ hq }
  have hp₀_zero : p₀ + ((0 : Y₁), (0 : E₂)) = p₀ := by ext <;> simp
  refine ⟨ψ, φ, ?_, hψ₀_target, ?_, ?_, ?_, hfx₀φ₀, ?_, ?_, ?_, hmaps₀, ?_⟩
  · change p₀ + ((0 : Y₁), (0 : E₂)) ∈ ψ₀.source
    rwa [hp₀_zero]
  · change ψ₀ (p₀ + ((0 : Y₁), (0 : E₂))) = x₀
    rw [hp₀_zero]
    exact ψ₀.right_inv hx₀ψ₀
  · exact hψ₀_C.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hp ↦ hp
  · exact hψ₀symm_C.sub contDiffOn_const
  · change φ₀ (f x₀) - q₀ = (0, 0)
    have hfx₀ : φ₀ (f x₀) = q₀ := by
      have h := hcomp₀ p₀ hp₀_src
      rwa [ψ₀.right_inv hx₀ψ₀] at h
    rw [hfx₀, sub_self]
    rfl
  · exact hφ₀_C.sub contDiffOn_const
  · exact hφ₀symm_C.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hq ↦ hq
  · intro p hp
    have hp' : p₀ + p ∈ ψ₀.source := hp
    change φ₀ (f (ψ₀ (p₀ + p))) - q₀ = (p.1, 0)
    rw [hcomp₀ (p₀ + p) hp']
    ext <;> simp [q₀]

/-- Banach Local Representation Theorem: for a `C^n` (`1 ≤ n`) map `f : E → Y` on an open
neighborhood `U` of `x₀` whose derivative `L := fderiv ℝ f x₀` has closed split kernel
`E = E₁ ⊕ ker L` and closed split range `Y = range L ⊕ Y₂`, there exist a `C^n` local
diffeomorphism `ψ` near `(0, 0) ↦ x₀` and a `C^n` map `η : (range L × ker L) → Y₂` with
`η (0, 0) = 0` and `fderiv ℝ η (0, 0) = 0` such that `f (ψ (u, v)) - f x₀ = u + η (u, v)`. -/
theorem local_representation_theorem {n : WithTop ℕ∞} {f : E → Y} {U : Set E} {x₀ : E}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hn : 1 ≤ n)
    {E₁ : Submodule ℝ E} (hE : IsCompl E₁ (LinearMap.ker (fderiv ℝ f x₀).toLinearMap))
    (hE₁ : IsClosed (E₁ : Set E))
    {Y₂ : Submodule ℝ Y} (hY : IsCompl (LinearMap.range (fderiv ℝ f x₀).toLinearMap) Y₂)
    (hY₁ : IsClosed ((LinearMap.range (fderiv ℝ f x₀).toLinearMap) : Set Y))
    (hY₂ : IsClosed (Y₂ : Set Y)) :
    let L := fderiv ℝ f x₀
    let Y₁ := LinearMap.range L.toLinearMap
    let E₂ := LinearMap.ker L.toLinearMap
    ∃ (ψ : OpenPartialHomeomorph (Y₁ × E₂) E) (η : (Y₁ × E₂) → Y₂),
      ((0 : Y₁), (0 : E₂)) ∈ ψ.source ∧ ψ.target ⊆ U ∧ ψ (0, 0) = x₀ ∧
      ContDiffOn ℝ n ψ ψ.source ∧ ContDiffOn ℝ n ψ.symm ψ.target ∧
      ContDiffOn ℝ n η ψ.source ∧ η (0, 0) = 0 ∧ fderiv ℝ η (0, 0) = 0 ∧
      ∀ p ∈ ψ.source, f (ψ p) - f x₀ = (p.1 : Y) + (η p : Y) := by
  intro L Y₁ E₂
  have hE₂ : IsClosed (E₂ : Set E) := L.isClosed_ker
  obtain ⟨ψ₀, η₀, hψ₀_target, hx₀ψ₀, hψ₀_C, hψ₀symm_C, hη₀_C, hrep₀, -, -, -, hη₀_fd, -⟩ :=
    Calculus.exists_local_representation_of_split hn hU hx₀ hf
      hE hE₁ hE₂ rfl hY hY₁ hY₂ rfl
  let p₀ : Y₁ × E₂ := ψ₀.symm x₀
  have hp₀_src : p₀ ∈ ψ₀.source := ψ₀.map_target hx₀ψ₀
  let ψ : OpenPartialHomeomorph (Y₁ × E₂) E :=
    { toFun := fun p ↦ ψ₀ (p₀ + p)
      invFun := fun x ↦ ψ₀.symm x - p₀
      source := (fun p ↦ p₀ + p) ⁻¹' ψ₀.source
      target := ψ₀.target
      map_source' := fun p hp ↦ ψ₀.map_source hp
      map_target' := fun x hx ↦ by
        change p₀ + (ψ₀.symm x - p₀) ∈ ψ₀.source
        rw [add_sub_cancel]
        exact ψ₀.map_target hx
      left_inv' := fun p hp ↦ by
        change ψ₀.symm (ψ₀ (p₀ + p)) - p₀ = p
        rw [ψ₀.left_inv hp, add_sub_cancel_left]
      right_inv' := fun x hx ↦ by
        change ψ₀ (p₀ + (ψ₀.symm x - p₀)) = x
        rw [add_sub_cancel]
        exact ψ₀.right_inv hx
      open_source := ψ₀.open_source.preimage (continuous_const.add continuous_id)
      open_target := ψ₀.open_target
      continuousOn_toFun :=
        ψ₀.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun _ hp ↦ hp
      continuousOn_invFun := ψ₀.continuousOn_symm.sub continuousOn_const }
  let η : (Y₁ × E₂) → Y₂ := fun p ↦ η₀ (p₀ + p) - η₀ p₀
  have hp₀_zero : p₀ + ((0 : Y₁), (0 : E₂)) = p₀ := by ext <;> simp
  refine ⟨ψ, η, ?_, hψ₀_target, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change p₀ + ((0 : Y₁), (0 : E₂)) ∈ ψ₀.source
    rwa [hp₀_zero]
  · change ψ₀ (p₀ + ((0 : Y₁), (0 : E₂))) = x₀
    rw [hp₀_zero]
    exact ψ₀.right_inv hx₀ψ₀
  · exact hψ₀_C.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hp ↦ hp
  · exact hψ₀symm_C.sub contDiffOn_const
  · exact (hη₀_C.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hp ↦ hp).sub
      contDiffOn_const
  · change η₀ (p₀ + ((0 : Y₁), (0 : E₂))) - η₀ p₀ = 0
    rw [hp₀_zero, sub_self]
  · have hadd : HasFDerivAt (fun p : Y₁ × E₂ ↦ p₀ + p)
        (ContinuousLinearMap.id ℝ (Y₁ × E₂)) ((0 : Y₁), (0 : E₂)) :=
      (hasFDerivAt_id ((0 : Y₁), (0 : E₂))).const_add p₀
    have hη₀' : HasFDerivAt η₀ (0 : (Y₁ × E₂) →L[ℝ] Y₂) (p₀ + ((0 : Y₁), (0 : E₂))) := by
      rwa [hp₀_zero]
    have hcomp := (hη₀'.comp ((0 : Y₁), (0 : E₂)) hadd).sub_const (η₀ p₀)
    have hη_eq : (fun p : Y₁ × E₂ ↦ (η₀ ∘ (p₀ + ·)) p - η₀ p₀) = η := rfl
    rw [hη_eq] at hcomp
    simpa using hcomp.fderiv
  · intro p hp
    have hp' : p₀ + p ∈ ψ₀.source := hp
    have hfx₀ : f x₀ = (p₀.1 : Y) + (η₀ p₀ : Y) := by
      have h := hrep₀ p₀ hp₀_src
      rwa [ψ₀.right_inv hx₀ψ₀] at h
    have hfp : f (ψ p) = ((p₀ + p).1 : Y) + (η₀ (p₀ + p) : Y) := hrep₀ (p₀ + p) hp'
    rw [hfp, hfx₀]
    change (((p₀.1 : Y) + (p.1 : Y)) + (η₀ (p₀ + p) : Y)) - ((p₀.1 : Y) + (η₀ p₀ : Y)) =
      (p.1 : Y) + ((η₀ (p₀ + p) : Y) - (η₀ p₀ : Y))
    abel

end BanachRankExports

/-! ### 2. Nonlinear Functional Dependence under `CRC+` (§5) -/

private lemma exists_closed_complement_and_retraction_of_holdsCRCPlus
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {J₁ J₂ : Set ℕ} {V : Set E} {x₀ : E}
    {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁} (hf_diff : DifferentiableAt ℝ f x₀)
    {g : ℕ → E → ℝ} (hg_ev : ∀ i (hi : i ∈ J₁), g i =ᶠ[𝓝 x₀] fun x ↦ f x ⟨i, hi⟩)
    (hCRCPlus : HoldsCRCPlus b g J₁ x₀ V J₂)
    (hM₁_closed : IsClosed ((LinearMap.range (fderiv ℝ f x₀).toLinearMap) :
      Set (SubsetSeriesCoeffSpace (b : ℕ → F) J₁))) :
    let M₁ := LinearMap.range (fderiv ℝ f x₀).toLinearMap
    let π := SubsetSeriesCoeffSpace.restrictCLM hB hH hCRCPlus.1.2.1
    ∃ (S : SubsetSeriesCoeffSpace (b : ℕ → F) J₂ →L[ℝ] M₁)
      (Y₂_comp : Submodule ℝ (SubsetSeriesCoeffSpace (b : ℕ → F) J₁)),
      ∃ (hY₂_closed : IsClosed (Y₂_comp : Set (SubsetSeriesCoeffSpace (b : ℕ → F) J₁)))
        (hComplM₁ : IsCompl M₁ Y₂_comp),
        Calculus.complProjFst hComplM₁ hM₁_closed hY₂_closed = S.comp π := by
  intro M₁ π
  let Y₁ := SubsetSeriesCoeffSpace (b : ℕ → F) J₁
  let Y₂ := SubsetSeriesCoeffSpace (b : ℕ → F) J₂
  have hJ₂J₁ : J₂ ⊆ J₁ := hCRCPlus.1.2.1
  have hx₀V : x₀ ∈ V := mem_of_mem_nhds hCRCPlus.1.1
  let f₂ : E → Y₂ := fun x ↦ π (f x)
  have hf₂_diff : DifferentiableAt ℝ f₂ x₀ := π.differentiableAt.comp x₀ hf_diff
  have hf₂_fderiv : fderiv ℝ f₂ x₀ = π.comp (fderiv ℝ f x₀) :=
    (π.hasFDerivAt.comp x₀ hf_diff.hasFDerivAt).fderiv
  have hg₂_ev : ∀ j (hj : j ∈ J₂), g j =ᶠ[𝓝 x₀] fun z ↦ f₂ z ⟨j, hj⟩ := fun j hj ↦
    (hg_ev j (hJ₂J₁ hj)).mono fun z hz ↦ by
      rw [hz]; exact (SubsetSeriesCoeffSpace.restrictCLM_apply hB hH hJ₂J₁ (f z) ⟨j, hj⟩).symm
  have hker₁ := (ker_fderiv_subsetCoeffSpace_eq_jointKernel hf_diff hg_ev).1
  have hker₂ := (ker_fderiv_subsetCoeffSpace_eq_jointKernel hf₂_diff hg₂_ev).1
  rw [hf₂_fderiv] at hker₂
  have hker_eq : LinearMap.ker (fderiv ℝ f x₀).toLinearMap =
      LinearMap.ker (π.comp (fderiv ℝ f x₀)).toLinearMap :=
    hker₁.trans ((hCRCPlus.1.jointKernel_eq hx₀V).trans hker₂.symm)
  let Z₁ : Submodule ℝ Y₂ := LinearMap.range (π.comp (fderiv ℝ f x₀)).toLinearMap
  obtain ⟨hmem, hrange_closed⟩ := hCRCPlus.2.1
  have hZ₁_set : (Z₁ : Set Y₂) =
      range (fun e : E ↦ (⟨fun i : J₂ ↦ fderiv ℝ (g i.1) x₀ e, hmem e⟩ : Y₂)) := by
    ext y
    simp only [Z₁, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, mem_range]
    refine exists_congr fun e ↦ ?_
    have hfd : ∀ i : J₂,
        fderiv ℝ (g i.1) x₀ e = (fderiv ℝ f x₀ e) ⟨i.1, hJ₂J₁ i.2⟩ := fun i ↦ by
      have h1 := congrArg (· e) (fderiv_coord_of_subsetCoeffSpace hf_diff hg_ev ⟨i.1, hJ₂J₁ i.2⟩)
      simpa only [ContinuousLinearMap.comp_apply, SubsetSeriesCoeffSpace.evalCLM_apply] using h1
    refine ⟨fun h ↦ h ▸ ?_, fun h ↦ h ▸ ?_⟩
    · ext i; rw [SubsetSeriesCoeffSpace.restrictCLM_apply]; exact hfd i
    · ext i; rw [SubsetSeriesCoeffSpace.restrictCLM_apply]; exact (hfd i).symm
  have hZ₁_closed : IsClosed (Z₁ : Set Y₂) := hZ₁_set ▸ hrange_closed
  have : CompleteSpace M₁ := hM₁_closed.completeSpace_coe
  have : CompleteSpace Z₁ := hZ₁_closed.completeSpace_coe
  let πM : M₁ →L[ℝ] Z₁ :=
    (π.comp M₁.subtypeL).codRestrict Z₁ (by rintro ⟨_, e, rfl⟩; exact ⟨e, rfl⟩)
  have hπM_ker : LinearMap.ker πM.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨_, e, rfl⟩ h
    apply Subtype.ext
    have he : e ∈ LinearMap.ker (π.comp (fderiv ℝ f x₀)).toLinearMap :=
      congrArg Subtype.val h
    rw [← hker_eq] at he
    exact he
  have hπM_range : LinearMap.range πM.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, e, rfl⟩
    exact ⟨⟨fderiv ℝ f x₀ e, ⟨e, rfl⟩⟩, rfl⟩
  let τ : M₁ ≃L[ℝ] Z₁ := ContinuousLinearEquiv.ofBijective πM hπM_ker hπM_range
  let e₂ : Y₂ ≃L[ℝ] lp (fun _ : J₂ ↦ ℝ) 2 := SubsetSeriesCoeffSpace.equivLpTwo hB hH J₂
  let W_Z : Submodule ℝ (lp (fun _ : J₂ ↦ ℝ) 2) := Z₁.map e₂.toLinearMap
  have hWZ_set : (W_Z : Set (lp (fun _ : J₂ ↦ ℝ) 2)) = e₂.symm ⁻¹' (Z₁ : Set Y₂) := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨e₂.symm w, hw, e₂.apply_symm_apply w⟩⟩
    rintro ⟨z, hz, hw⟩
    have hzw : e₂ z = w := hw
    change e₂.symm w ∈ Z₁
    rwa [← hzw, e₂.symm_apply_apply]
  have hWZ_closed : IsClosed (W_Z : Set (lp (fun _ : J₂ ↦ ℝ) 2)) :=
    hWZ_set ▸ hZ₁_closed.preimage e₂.symm.continuous
  have : CompleteSpace W_Z := hWZ_closed.completeSpace_coe
  let backZ : W_Z →L[ℝ] Z₁ :=
    (e₂.symm.toContinuousLinearMap.comp W_Z.subtypeL).codRestrict Z₁ fun w ↦ by
      obtain ⟨z, hz, hw⟩ := w.2
      have hzw : e₂ z = (w : lp (fun _ : J₂ ↦ ℝ) 2) := hw
      change e₂.symm (w : lp (fun _ : J₂ ↦ ℝ) 2) ∈ Z₁
      rwa [← hzw, e₂.symm_apply_apply]
  let P_Z : Y₂ →L[ℝ] Z₁ :=
    backZ.comp (W_Z.orthogonalProjectionOnto.comp e₂.toContinuousLinearMap)
  have hPZ_id : ∀ z : Z₁, P_Z (z : Y₂) = z := fun z ↦ by
    have hmemW : e₂ (z : Y₂) ∈ W_Z := ⟨(z : Y₂), z.2, rfl⟩
    have horth : W_Z.orthogonalProjectionOnto (e₂ (z : Y₂)) = ⟨e₂ (z : Y₂), hmemW⟩ :=
      W_Z.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e₂ (z : Y₂), hmemW⟩
    apply Subtype.ext
    change e₂.symm (W_Z.orthogonalProjectionOnto (e₂ (z : Y₂)) : lp (fun _ : J₂ ↦ ℝ) 2) = (z : Y₂)
    rw [horth]
    exact e₂.symm_apply_apply (z : Y₂)
  let S : Y₂ →L[ℝ] M₁ := τ.symm.toContinuousLinearMap.comp P_Z
  let R : Y₁ →L[ℝ] M₁ := S.comp π
  have hR_id : ∀ m : M₁, R (m : Y₁) = m := fun m ↦ by
    have hπm : π (m : Y₁) = (τ m : Y₂) := rfl
    change τ.symm (P_Z (π (m : Y₁))) = m
    rw [hπm, hPZ_id (τ m), τ.symm_apply_apply]
  let Q₁ : Y₁ →L[ℝ] Y₁ := M₁.subtypeL.comp R
  have hQ₁_idem : ∀ y : Y₁, Q₁ (Q₁ y) = Q₁ y := fun y ↦
    congrArg Subtype.val (hR_id (R y))
  let Y₂_comp : Submodule ℝ Y₁ := LinearMap.ker Q₁.toLinearMap
  have hY₂_closed : IsClosed (Y₂_comp : Set Y₁) := Q₁.isClosed_ker
  have hComplM₁ : IsCompl M₁ Y₂_comp := by
    refine IsCompl.of_eq ?_ ?_
    · rw [Submodule.eq_bot_iff]
      rintro y ⟨hyM, hyK⟩
      have hQy : Q₁ y = y := congrArg Subtype.val (hR_id ⟨y, hyM⟩)
      exact hQy.symm.trans hyK
    · rw [eq_top_iff]
      intro y _
      refine Submodule.mem_sup.mpr ⟨Q₁ y, (R y).2, y - Q₁ y, ?_, add_sub_cancel _ _⟩
      change Q₁ (y - Q₁ y) = 0
      rw [map_sub, hQ₁_idem y, sub_self]
  refine ⟨S, Y₂_comp, hY₂_closed, hComplM₁, ContinuousLinearMap.ext fun y ↦ ?_⟩
  have hsub_mem : y - Q₁ y ∈ Y₂_comp := by
    change Q₁ (y - Q₁ y) = 0
    rw [map_sub, hQ₁_idem y, sub_self]
  have hdecomp : y = ((R y : Y₁) : Y₁) + (y - Q₁ y) := (add_sub_cancel (Q₁ y) y).symm
  calc Calculus.complProjFst hComplM₁ hM₁_closed hY₂_closed y
      = Calculus.complProjFst hComplM₁ hM₁_closed hY₂_closed ((R y : Y₁) + (y - Q₁ y)) := by
          rw [← hdecomp]
    _ = Calculus.complProjFst hComplM₁ hM₁_closed hY₂_closed (R y : Y₁) +
          Calculus.complProjFst hComplM₁ hM₁_closed hY₂_closed (y - Q₁ y) := map_add _ _ _
    _ = R y + 0 := by
          rw [Calculus.complProjFst_coe,
            Calculus.complProjFst_of_mem_snd hComplM₁ hM₁_closed hY₂_closed hsub_mem]
    _ = R y := add_zero _

private lemma exists_smooth_retraction_into_open
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian) {J₂ : Set ℕ}
    {W₂ : Set (SubsetSeriesCoeffSpace (b : ℕ → F) J₂)} (hW₂ : IsOpen W₂)
    {y₀ : SubsetSeriesCoeffSpace (b : ℕ → F) J₂} (hy₀ : y₀ ∈ W₂) :
    ∃ (B_small : Set (SubsetSeriesCoeffSpace (b : ℕ → F) J₂))
      (φ : SubsetSeriesCoeffSpace (b : ℕ → F) J₂ → SubsetSeriesCoeffSpace (b : ℕ → F) J₂),
      IsOpen B_small ∧ y₀ ∈ B_small ∧ ContDiff ℝ 1 φ ∧
      (∀ y, φ y ∈ W₂) ∧ (∀ y ∈ B_small, φ y = y) := by
  let Y₂ := SubsetSeriesCoeffSpace (b : ℕ → F) J₂
  let e₂ : Y₂ ≃L[ℝ] lp (fun _ : J₂ ↦ ℝ) 2 := SubsetSeriesCoeffSpace.equivLpTwo hB hH J₂
  have hopen_lp : IsOpen (e₂.symm ⁻¹' W₂) := hW₂.preimage e₂.symm.continuous
  have hmem_lp : e₂ y₀ ∈ e₂.symm ⁻¹' W₂ := by
    change e₂.symm (e₂ y₀) ∈ W₂
    rwa [e₂.symm_apply_apply]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_lp (e₂ y₀) hmem_lp
  let B : ContDiffBump (0 : ℝ) :=
    { rIn := (r / 3) ^ 2
      rOut := (2 * r / 3) ^ 2
      rIn_pos := by positivity
      rIn_lt_rOut := by nlinarith }
  let sqNorm : Y₂ → ℝ := fun y ↦ ‖e₂ (y - y₀)‖ ^ 2
  have hsq_diff : ContDiff ℝ 1 sqNorm :=
    (contDiff_norm_sq ℝ).comp (e₂.contDiff.comp (contDiff_id.sub contDiff_const))
  let cutoff : Y₂ → ℝ := fun y ↦ B (sqNorm y)
  have hcut_diff : ContDiff ℝ 1 cutoff := B.contDiff.comp hsq_diff
  let φ : Y₂ → Y₂ := fun y ↦ y₀ + cutoff y • (y - y₀)
  have hφ_diff : ContDiff ℝ 1 φ :=
    contDiff_const.add (hcut_diff.smul (contDiff_id.sub contDiff_const))
  let B_small : Set Y₂ := {y : Y₂ | ‖e₂ (y - y₀)‖ < r / 3}
  have hB_open : IsOpen B_small :=
    isOpen_lt (continuous_norm.comp (e₂.continuous.comp (continuous_id.sub continuous_const)))
      continuous_const
  have hy₀_B : y₀ ∈ B_small := by
    change ‖e₂ (y₀ - y₀)‖ < r / 3
    rw [sub_self, map_zero, norm_zero]
    linarith
  refine ⟨B_small, φ, hB_open, hy₀_B, hφ_diff, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hlt : ‖e₂ (y - y₀)‖ < 2 * r / 3
    · have hnn : 0 ≤ cutoff y := B.nonneg
      have hle1 : cutoff y ≤ 1 := B.le_one
      have hnorm_lt : ‖e₂ (φ y - y₀)‖ < r := by
        have hsub : φ y - y₀ = cutoff y • (y - y₀) := add_sub_cancel_left y₀ _
        rw [hsub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
        calc cutoff y * ‖e₂ (y - y₀)‖
            ≤ 1 * ‖e₂ (y - y₀)‖ :=
              mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
          _ = ‖e₂ (y - y₀)‖ := one_mul _
          _ < 2 * r / 3 := hlt
          _ < r := by linarith
      have hdist : e₂ (φ y) ∈ Metric.ball (e₂ y₀) r := by
        rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
        exact hnorm_lt
      have hmem := hball hdist
      change e₂.symm (e₂ (φ y)) ∈ W₂ at hmem
      rwa [e₂.symm_apply_apply] at hmem
    · have hge : 2 * r / 3 ≤ ‖e₂ (y - y₀)‖ := not_lt.mp hlt
      have hdist_ge : B.rOut ≤ dist (sqNorm y) 0 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (by positivity) hge 2
      have hcut0 : cutoff y = 0 := B.zero_of_le_dist hdist_ge
      change y₀ + cutoff y • (y - y₀) ∈ W₂
      rw [hcut0, zero_smul, add_zero]
      exact hy₀
  · have hmem_cb : sqNorm y ∈ Metric.closedBall (0 : ℝ) B.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hy) 2
    have hcut1 : cutoff y = 1 := B.one_of_mem_closedBall hmem_cb
    change y₀ + cutoff y • (y - y₀) = y
    rw [hcut1, one_smul, add_sub_cancel]

section FunctionalDependence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Nonlinear functional dependence under `CRC+`: if `b` is a Besselian and Hilbertian Schauder
basis of `F`, `f : E → SubsetSeriesCoeffSpace b J₁` is `C^1` on an open neighborhood `U` of `x₀`
with coordinate functions `g i x = f x ⟨i, hi⟩` (`i ∈ J₁`), and `HoldsCRCPlus b g J₁ x₀ V J₂`
holds, then there exist an open neighborhood `U' ⊆ U` of `x₀` and `C^1` functions
`h l : SubsetSeriesCoeffSpace b J₂ → ℝ` such that on `U'`, every redundant coordinate `g l x`
(`l ∈ J₁ \ J₂`) equals `h l` evaluated at the `J₂`-restriction of `f x`. -/
theorem proposition_functional_dependence
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {J₁ J₂ : Set ℕ} {U V : Set E} {x₀ : E}
    {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁} (hf : ContDiffOn ℝ 1 f U)
    (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    {g : ℕ → E → ℝ} (hg : ∀ i (hi : i ∈ J₁), ∀ x ∈ U, g i x = f x ⟨i, hi⟩)
    (hCRCPlus : HoldsCRCPlus b g J₁ x₀ V J₂) :
    ∃ (U' : Set E) (h : ℕ → SubsetSeriesCoeffSpace (b : ℕ → F) J₂ → ℝ),
      IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ l ∈ J₁ \ J₂, ContDiff ℝ 1 (h l)) ∧
      ∀ x ∈ U', ∀ l ∈ J₁ \ J₂,
        g l x = h l (SubsetSeriesCoeffSpace.restrictCLM hB hH hCRCPlus.1.2.1 (f x)) := by
  let π := SubsetSeriesCoeffSpace.restrictCLM hB hH hCRCPlus.1.2.1
  obtain ⟨E₁, U₀, hE₁_closed, hU₀_open, hx₀U₀, _, hSplit⟩ :=
    proposition_CRC_and_isomorphism hB hf hU hx₀U hg hCRCPlus
  obtain ⟨hComplE, -, hM₁_closed, -, -⟩ := hSplit x₀ hx₀U₀
  have hconst : ∀ᶠ x in 𝓝 x₀,
      LinearMap.range ((fderiv ℝ f x).comp E₁.subtypeL).toLinearMap =
        LinearMap.range (fderiv ℝ f x).toLinearMap :=
    eventually_of_mem (hU₀_open.mem_nhds hx₀U₀) fun x hx ↦ (hSplit x hx).2.1
  have hf_diff : DifferentiableAt ℝ f x₀ :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₀U)
  have hg_ev : ∀ i (hi : i ∈ J₁), g i =ᶠ[𝓝 x₀] fun x ↦ f x ⟨i, hi⟩ := fun i hi ↦
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx₀U) fun x hx ↦ hg i hi x hx
  obtain ⟨S, Y₂_comp, hY₂_closed, hComplM₁, hπY₁_eq⟩ :=
    exists_closed_complement_and_retraction_of_holdsCRCPlus hB hH hf_diff hg_ev hCRCPlus hM₁_closed
  obtain ⟨W₁, V₁, H_loc, hW₁_open, hx₀W₁, hV₁_open, hx₀V₁, hV₁_sub, -, hH_diff, hH_eq⟩ :=
    Calculus.exists_functional_dependence_of_constant_rank
      hf hU hx₀U le_rfl hComplE hE₁_closed hComplM₁ hM₁_closed hY₂_closed hconst
  have hx₀W₁' : S (π (f x₀)) ∈ W₁ := by
    have h := hx₀W₁
    rwa [hπY₁_eq] at h
  obtain ⟨B_small, φ, hB_open, hy₀_B, hφ_diff, hφ_mem, hφ_id⟩ :=
    exists_smooth_retraction_into_open hB hH (hW₁_open.preimage S.continuous) hx₀W₁'
  let U' : Set E := V₁ ∩ (fun x ↦ π (f x)) ⁻¹' B_small
  have hU'_open : IsOpen U' :=
    (π.continuous.comp_continuousOn (hf.continuousOn.mono hV₁_sub)).isOpen_inter_preimage
      hV₁_open hB_open
  have hx₀U' : x₀ ∈ U' := ⟨hx₀V₁, hy₀_B⟩
  have hU'_sub : U' ⊆ U := inter_subset_left.trans hV₁_sub
  classical
  let h : ℕ → SubsetSeriesCoeffSpace (b : ℕ → F) J₂ → ℝ := fun l ↦
    if hl : l ∈ J₁ then
      fun y ↦ SubsetSeriesCoeffSpace.evalCLM (b : ℕ → F) J₁ ⟨l, hl⟩ (H_loc (S (φ y)))
    else 0
  have hHφ_diff : ContDiff ℝ 1 (fun y ↦ H_loc (S (φ y))) :=
    hH_diff.comp_contDiff (S.contDiff.comp hφ_diff) hφ_mem
  refine ⟨U', h, hU'_open, hx₀U', hU'_sub, fun l hl ↦ ?_, fun x hx l hl ↦ ?_⟩
  · simp only [h, hl.1, ↓reduceDIte]
    exact (SubsetSeriesCoeffSpace.evalCLM (b : ℕ → F) J₁ ⟨l, hl.1⟩).contDiff.comp hHφ_diff
  · simp only [h, hl.1, ↓reduceDIte]
    rw [hφ_id (π (f x)) hx.2]
    have hfx := hH_eq x hx.1
    rw [hπY₁_eq, ContinuousLinearMap.comp_apply] at hfx
    rw [← hfx, SubsetSeriesCoeffSpace.evalCLM_apply]
    exact hg l hl.1 x (hV₁_sub hx.1)

/-- Coordinate-constraint specialization of `proposition_functional_dependence` for `G : E → F` of
class `C^1` on `U`: under `HoldsCRCPlus b (coordConstraint b G) J₁ x₀ V J₂`, every redundant
constraint `coordConstraint b G l x` (`l ∈ J₁ \ J₂`) is locally a `C^1` function of
`SubsetSeriesCoeffSpace.coordProjCLM hB hH J₂ (G x)`. -/
theorem proposition_functional_dependence_coordConstraint
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {J₁ J₂ : Set ℕ} {U V : Set E} {x₀ : E}
    {G : E → F} (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G) J₁ x₀ V J₂) :
    ∃ (U' : Set E) (h : ℕ → SubsetSeriesCoeffSpace (b : ℕ → F) J₂ → ℝ),
      IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ l ∈ J₁ \ J₂, ContDiff ℝ 1 (h l)) ∧
      ∀ x ∈ U', ∀ l ∈ J₁ \ J₂,
        coordConstraint b G l x = h l (SubsetSeriesCoeffSpace.coordProjCLM hB hH J₂ (G x)) := by
  let f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁ :=
    fun x ↦ SubsetSeriesCoeffSpace.coordProjCLM hB hH J₁ (G x)
  have hf : ContDiffOn ℝ 1 f U := SubsetSeriesCoeffSpace.contDiffOn_coordProjCLM_comp hB hH J₁ hG
  have hg : ∀ i (hi : i ∈ J₁), ∀ x ∈ U, coordConstraint b G i x = f x ⟨i, hi⟩ :=
    fun i hi x _ ↦ (SubsetSeriesCoeffSpace.coordProjCLM_apply hB hH J₁ (G x) ⟨i, hi⟩).symm
  obtain ⟨U', h, hU', hx₀U', hU'U, hh_diff, hh_eq⟩ :=
    proposition_functional_dependence hB hH hf hU hx₀U hg hCRCPlus
  refine ⟨U', h, hU', hx₀U', hU'U, hh_diff, fun x hx l hl ↦ ?_⟩
  have hres : SubsetSeriesCoeffSpace.restrictCLM hB hH hCRCPlus.1.2.1 (f x) =
      SubsetSeriesCoeffSpace.coordProjCLM hB hH J₂ (G x) := by
    ext j
    rw [SubsetSeriesCoeffSpace.restrictCLM_apply, SubsetSeriesCoeffSpace.coordProjCLM_apply,
      SubsetSeriesCoeffSpace.coordProjCLM_apply]
  rw [hh_eq x hx l hl, hres]

end FunctionalDependence

/-! ### 3. Lyusternik's Theorem (§7) -/

section LjusternikExport

/-- Lyusternik's Theorem (tangent-cone equality and generalized metric correction): if `f : X → Y`
between real Banach spaces is Fréchet differentiable on a neighborhood `U` of `x₀` with derivative
continuous at `x₀` and `Surjective (fderiv ℝ f x₀)`, then the positive Bouligand tangent cone to
`M = {x ∈ U | f x = f x₀}` at `x₀` equals `ker (fderiv ℝ f x₀)`, and there exist a neighborhood
`U' ⊆ U` of `x₀`, `K > 0`, and `xFun : X → X` satisfying `f (ξ + xFun ξ) = f x₀` and
`‖xFun ξ‖ ≤ K * ‖f ξ - f x₀‖` for all `ξ ∈ U'`. -/
theorem ljusternik_theorem {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {U : Set X} {x₀ : X} (hU : U ∈ 𝓝 x₀)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hcont : ContinuousAt (fderiv ℝ f) x₀)
    (hsurj : Surjective (fderiv ℝ f x₀)) :
    posTangentConeAt {x ∈ U | f x = f x₀} x₀ =
      (LinearMap.ker (fderiv ℝ f x₀).toLinearMap : Set X) ∧
    ∃ (U' : Set X) (K : ℝ) (xFun : X → X),
      U' ∈ 𝓝 x₀ ∧ U' ⊆ U ∧ 0 < K ∧
      ∀ ξ ∈ U', f (ξ + xFun ξ) = f x₀ ∧ ‖xFun ξ‖ ≤ K * ‖f ξ - f x₀‖ := by
  obtain ⟨U₀, hU₀U, hU₀_open, hx₀U₀⟩ := mem_nhds_iff.mp hU
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (eventually_of_mem hU fun x hx ↦ (hf x hx).hasFDerivAt) hcont
  obtain ⟨-, hcone_all, U', K, xFun, hU'_open, hx₀U', hU'U₀, hK, hcorr⟩ :=
    Calculus.lyusternik_tangent_and_distance_of_hasStrictFDerivAt hU₀_open hx₀U₀ hstrict hsurj
  refine ⟨?_, U', K, xFun, hU'_open.mem_nhds hx₀U', hU'U₀.trans hU₀U, hK, fun ξ hξ ↦
    ⟨(hcorr ξ hξ).2.1, (hcorr ξ hξ).2.2⟩⟩
  have heq : {x | f x = f x₀} ∩ U = {x ∈ U | f x = f x₀} := by
    ext x; exact ⟨fun hx ↦ ⟨hx.2, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1⟩⟩
  dsimp only [posTangentConeAt] at hcone_all ⊢
  rw [← tangentConeAt_inter_nhds hU, heq] at hcone_all
  exact hcone_all

end LjusternikExport

/-! ### 4. Surjectivity under `CRC+` and the Main Abadie Theorem (§7) -/

section MainTangentConeTheorem

/-- Surjectivity of the `Y(J₂)`-valued Fréchet derivative `fderiv ℝ f₂ x₀` under `CRC+`: if `b` is
Besselian and Hilbertian and `HoldsCRCPlus b g J₁ x₀ V J₂` holds, any differentiable map
`f₂ : E → SubsetSeriesCoeffSpace b J₂` whose coordinates agree near `x₀` with `(g j)_{j ∈ J₂}` has
surjective Fréchet derivative at `x₀`. -/
theorem surjective_fderiv_subsetCoeffSpace_of_holdsCRCPlus
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {g : ℕ → E → ℝ} {J₁ J₂ : Set ℕ} {x₀ : E} {V : Set E}
    (hCRCPlus : HoldsCRCPlus b g J₁ x₀ V J₂)
    {f₂ : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₂} (hf₂ : DifferentiableAt ℝ f₂ x₀)
    (hg₂ : ∀ j (hj : j ∈ J₂), g j =ᶠ[𝓝 x₀] fun x ↦ f₂ x ⟨j, hj⟩) :
    Surjective (fderiv ℝ f₂ x₀) := by
  intro y
  obtain ⟨-, -, ⟨hB₀, -, -, hBess⟩, ⟨ι, hι⟩⟩ := hCRCPlus
  let α : lp (fun _ : J₂ ↦ ℝ) 2 := SubsetSeriesCoeffSpace.equivLpTwo hB hH J₂ y
  let ψ := hBess.dualSynthesisCLM α
  refine ⟨ι ψ, ?_⟩
  ext j
  have hfd := congrArg (· (ι ψ)) (fderiv_coord_of_subsetCoeffSpace hf₂ hg₂ j)
  simp only [ContinuousLinearMap.comp_apply, SubsetSeriesCoeffSpace.evalCLM_apply] at hfd
  rw [← hfd]
  have hsect := hι ψ ⟨fderiv ℝ (g j.1) x₀, hB₀.mem_submodule j.2⟩
  change fderiv ℝ (g j.1) x₀ (ι ψ) = ψ ⟨fderiv ℝ (g j.1) x₀, hB₀.mem_submodule j.2⟩ at hsect
  rw [hsect, hBess.dualSynthesisCLM_apply_basis α j]
  exact SubsetSeriesCoeffSpace.equivLpTwo_apply hB hH J₂ y j

private lemma tendsto_curve_of_littleO_nhdsGT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ d : E} {r : ℝ → E}
    (hr : Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ x₀ + t • d + r t) (𝓝[>] 0) (𝓝 x₀) ∧
    Tendsto (fun t : ℝ ↦ t⁻¹ • (x₀ + t • d + r t - x₀)) (𝓝[>] 0) (𝓝 d) := by
  have hr_inv : Tendsto (fun t : ℝ ↦ t⁻¹ • r t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| hr.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_eq_div]
  have hsec : Tendsto (fun t : ℝ ↦ t⁻¹ • (x₀ + t • d + r t - x₀)) (𝓝[>] 0) (𝓝 d) := by
    have h1 : Tendsto (fun t : ℝ ↦ d + t⁻¹ • r t) (𝓝[>] (0 : ℝ)) (𝓝 (d + 0)) :=
      tendsto_const_nhds.add hr_inv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsub : x₀ + t • d + r t - x₀ = t • d + r t := by abel
    rw [hsub, smul_add, inv_smul_smul₀ ht.ne']
  have hr0 : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t • (t⁻¹ • r t)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • (0 : E))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).smul hr_inv
    rw [zero_smul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact smul_inv_smul₀ ht.ne' (r t)
  have hline : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ + (0 : ℝ) • d)) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const d)
  rw [zero_smul, add_zero] at hline
  have hcurve : Tendsto (fun t : ℝ ↦ x₀ + t • d + r t) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    simpa using hline.add hr0
  exact ⟨hcurve, hsec⟩

section CompleteDomainCodomain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Feasible tangent curve construction under `RCRCQ+` and `(H1)`: for every direction `d` in the
linearized cone `linearizedCone b I₀ I₁ G x₀`, setting
`Jd := I₀ ∪ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d`, there exist `ε > 0` and a
remainder `r : ℝ → E` (`r 0 = 0`, `‖r t‖ / t → 0` as `t → 0⁺`) such that for all `t ∈ (0, ε)`,
`x₀ + t • d + r t` annihilates all constraints in `Jd`, keeps all constraints in `I₁ \ Jd`
nonpositive, and lies in `feasibleSet b I₀ I₁ G`. -/
theorem exists_feasible_curve_of_holdsRCRCQPlus
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ I₁ : Set ℕ} {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hspan : ∀ x ∈ U, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hRCRCQ : HoldsRCRCQPlus b I₀ I₁ (coordConstraint b G) x₀ V)
    (hH1 : HoldsConditionH1 b I₀ I₁ G x₀)
    {d : E} (hd : d ∈ linearizedCone b I₀ I₁ G x₀) :
    let Jd := I₀ ∪ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d
    ∃ (ε : ℝ) (r : ℝ → E), 0 < ε ∧ r 0 = 0 ∧ Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Set.Ioo 0 ε, (∀ i ∈ Jd, coordConstraint b G i (x₀ + t • d + r t) = 0) ∧
        (∀ l ∈ I₁ \ Jd, coordConstraint b G l (x₀ + t • d + r t) ≤ 0) ∧
        x₀ + t • d + r t ∈ feasibleSet b I₀ I₁ G := by
  intro Jd
  have hJd_sub : Jd ⊆ I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀ :=
    union_subset_union_right I₀ fun _ hi ↦ hi.1
  obtain ⟨J₂, hCRCPlus⟩ := hRCRCQ.2 Jd subset_union_left hJd_sub
  have hJ₂Jd : J₂ ⊆ Jd := hCRCPlus.1.2.1
  have hG_diff : DifferentiableAt ℝ G x₀ :=
    (hG.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₀U)
  let f₂ : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₂ :=
    fun x ↦ SubsetSeriesCoeffSpace.coordProjCLM hB hH J₂ (G x)
  have hf₂_contDiff : ContDiffOn ℝ 1 f₂ U :=
    SubsetSeriesCoeffSpace.contDiffOn_coordProjCLM_comp hB hH J₂ hG
  have hf₂_diff : ∀ x ∈ U, DifferentiableAt ℝ f₂ x := fun x hx ↦
    (hf₂_contDiff.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hf₂_cont : ContinuousAt (fderiv ℝ f₂) x₀ :=
    (hf₂_contDiff.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx₀U)
  have hg₂_ev : ∀ j (hj : j ∈ J₂), coordConstraint b G j =ᶠ[𝓝 x₀] fun x ↦ f₂ x ⟨j, hj⟩ :=
    fun j hj ↦ Eventually.of_forall fun x ↦
      (SubsetSeriesCoeffSpace.coordProjCLM_apply hB hH J₂ (G x) ⟨j, hj⟩).symm
  have hsurj : Surjective (fderiv ℝ f₂ x₀) :=
    surjective_fderiv_subsetCoeffSpace_of_holdsCRCPlus hB hH hCRCPlus (hf₂_diff x₀ hx₀U) hg₂_ev
  have hJd_x₀ : ∀ i ∈ Jd, coordConstraint b G i x₀ = 0 := by
    rintro i (hi₀ | hi_sa)
    · exact (mem_basisCone_iff.mp (mem_feasibleSet_iff.mp hx₀)).2.1 i hi₀
    · exact hi_sa.1.2
  have hf₂_x₀ : f₂ x₀ = 0 := by
    ext j
    change SubsetSeriesCoeffSpace.coordProjCLM hB hH J₂ (G x₀) j = 0
    rw [SubsetSeriesCoeffSpace.coordProjCLM_apply]
    exact hJd_x₀ j.1 (hJ₂Jd j.2)
  have hd_ker : fderiv ℝ f₂ x₀ d = 0 := by
    ext j
    have hfd := congrArg (· d) (fderiv_coord_of_subsetCoeffSpace (hf₂_diff x₀ hx₀U) hg₂_ev j)
    simp only [ContinuousLinearMap.comp_apply, SubsetSeriesCoeffSpace.evalCLM_apply] at hfd
    rw [← hfd]
    rcases hJ₂Jd j.2 with hj₀ | hj_sa
    · exact (linearizedCone_subset hx₀ hG_diff hd).1 j.1 hj₀
    · exact hj_sa.2
  obtain ⟨ε₁, r, hε₁, hr0, hr_lim, hcurve⟩ :=
    Calculus.lyusternik_curve_of_mem_ker (hU.mem_nhds hx₀U) hf₂_diff hf₂_cont hsurj hd_ker
  obtain ⟨U', h, hU'_open, hx₀U', -, -, hh_eq⟩ :=
    proposition_functional_dependence_coordConstraint hB hH hG hU hx₀U hCRCPlus
  have hh0 : ∀ l ∈ Jd \ J₂, h l 0 = 0 := fun l hl ↦ by
    have h0 := hh_eq x₀ hx₀U' l hl
    change coordConstraint b G l x₀ = h l (f₂ x₀) at h0
    rw [hf₂_x₀, hJd_x₀ l hl.1] at h0
    exact h0.symm
  have hξ_U' : {t : ℝ | x₀ + t • d + r t ∈ U'} ∈ 𝓝[>] (0 : ℝ) :=
    (tendsto_curve_of_littleO_nhdsGT hr_lim).1.eventually (hU'_open.mem_nhds hx₀U')
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp hξ_U'
  obtain ⟨ε₀, hε₀, hH1_bound⟩ := holdsConditionH1_iff.mp hH1 d hd r hr_lim
  refine ⟨min (min ε₁ ε₂) ε₀, r, lt_min (lt_min hε₁ hε₂) hε₀, hr0, hr_lim, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht₁ : t ∈ Set.Ico 0 ε₁ :=
    ⟨ht_pos.le, ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have ht₂ : x₀ + t • d + r t ∈ U' := by
    refine hball₂ ⟨?_, ht_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht₀ : t ∈ Set.Ioo 0 ε₀ := ⟨ht_pos, ht.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hξU, hf₂_ξ⟩ := hcurve t ht₁
  rw [hf₂_x₀] at hf₂_ξ
  have hzero_Jd : ∀ i ∈ Jd, coordConstraint b G i (x₀ + t • d + r t) = 0 := fun i hi ↦ by
    by_cases hiJ₂ : i ∈ J₂
    · rw [coordConstraint_apply,
        ← SubsetSeriesCoeffSpace.coordProjCLM_apply hB hH J₂ (G (x₀ + t • d + r t)) ⟨i, hiJ₂⟩]
      change f₂ (x₀ + t • d + r t) ⟨i, hiJ₂⟩ = 0
      rw [hf₂_ξ]; rfl
    · have hdep := hh_eq (x₀ + t • d + r t) ht₂ i ⟨hi, hiJ₂⟩
      change coordConstraint b G i (x₀ + t • d + r t) = h i (f₂ (x₀ + t • d + r t)) at hdep
      rw [hdep, hf₂_ξ, hh0 i ⟨hi, hiJ₂⟩]
  have hnonpos_diff : ∀ l ∈ I₁ \ Jd, coordConstraint b G l (x₀ + t • d + r t) ≤ 0 :=
    fun l hl ↦ hH1_bound t ht₀ l ⟨hl.1, fun hs ↦ hl.2 (Or.inr hs)⟩
  refine ⟨hzero_Jd, hnonpos_diff, ?_⟩
  rw [mem_feasibleSet_iff, mem_basisCone_iff]
  refine ⟨hspan _ hξU, fun i hi ↦ hzero_Jd i (Or.inl hi), fun i hi ↦ ?_⟩
  by_cases hiJd : i ∈ Jd
  · exact (hzero_Jd i hiJd).le
  · exact hnonpos_diff i ⟨hi, hiJd⟩

/-- Abadie constraint qualification and feasible tangent curve theorem under `RCRCQ+` and `(H1)`:
if `E` and `F` are real Banach spaces, `b` is a Besselian and Hilbertian Schauder basis of `F`,
`G : E → F` is `C^1` on an open neighborhood `U` of a feasible point `x₀ ∈ feasibleSet b I₀ I₁ G`
with `G x ∈ closedBasisSpan b (I₀ ∪ I₁)` on `U`, and both `HoldsRCRCQPlus` and `HoldsConditionH1`
hold at `x₀`, then `HoldsAbadieCQ b I₀ I₁ G x₀` (`posTangentConeAt ℱ x₀ = linearizedCone ℱ x₀`)
holds and every tangent vector `d ∈ posTangentConeAt ℱ x₀` admits a feasible curve
`x₀ + t • d + r t` annihilating `I₀ ∪ I(x₀, d)` for small `t > 0`. -/
theorem theorem_tangent_cone
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ I₁ : Set ℕ} {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hspan : ∀ x ∈ U, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hRCRCQ : HoldsRCRCQPlus b I₀ I₁ (coordConstraint b G) x₀ V)
    (hH1 : HoldsConditionH1 b I₀ I₁ G x₀) :
    HoldsAbadieCQ b I₀ I₁ G x₀ ∧
    ∀ d ∈ posTangentConeAt (feasibleSet b I₀ I₁ G) x₀,
      let Jd := I₀ ∪ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d
      ∃ (ε : ℝ) (r : ℝ → E), 0 < ε ∧ r 0 = 0 ∧ Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0) ∧
        ∀ t ∈ Set.Ioo 0 ε, (∀ i ∈ Jd, coordConstraint b G i (x₀ + t • d + r t) = 0) ∧
          (∀ l ∈ I₁ \ Jd, coordConstraint b G l (x₀ + t • d + r t) ≤ 0) ∧
          x₀ + t • d + r t ∈ feasibleSet b I₀ I₁ G := by
  have hG_diff : DifferentiableAt ℝ G x₀ :=
    (hG.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₀U)
  have hAbadie : HoldsAbadieCQ b I₀ I₁ G x₀ := by
    rw [holdsAbadieCQ_iff]
    refine Subset.antisymm (posTangentConeAt_feasibleSet_subset_linearizedCone hG_diff)
      fun d hd ↦ ?_
    obtain ⟨ε, r, hε, -, hr_lim, hfeas⟩ :=
      exists_feasible_curve_of_holdsRCRCQPlus hB hH hG hU hx₀U hspan hx₀ hRCRCQ hH1 hd
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t : ℝ ↦ x₀ + t • d + r t) ?_ (tendsto_curve_of_littleO_nhdsGT hr_lim).2
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact (hfeas t ht).2.2
  refine ⟨hAbadie, fun d hd ↦ ?_⟩
  rw [holdsAbadieCQ_iff.mp hAbadie] at hd
  exact exists_feasible_curve_of_holdsRCRCQPlus hB hH hG hU hx₀U hspan hx₀ hRCRCQ hH1 hd

/-- Specialization of `theorem_tangent_cone` under the standing index partition
`I₀ ∪ I₁ = Set.univ`, where `closedBasisSpan b (I₀ ∪ I₁) = ⊤` holds automatically. -/
theorem theorem_tangent_cone_of_union_eq_univ
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ I₁ : Set ℕ} (hU_idx : I₀ ∪ I₁ = Set.univ) {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hRCRCQ : HoldsRCRCQPlus b I₀ I₁ (coordConstraint b G) x₀ V)
    (hH1 : HoldsConditionH1 b I₀ I₁ G x₀) :
    HoldsAbadieCQ b I₀ I₁ G x₀ ∧
    ∀ d ∈ posTangentConeAt (feasibleSet b I₀ I₁ G) x₀,
      let Jd := I₀ ∪ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d
      ∃ (ε : ℝ) (r : ℝ → E), 0 < ε ∧ r 0 = 0 ∧ Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0) ∧
        ∀ t ∈ Set.Ioo 0 ε, (∀ i ∈ Jd, coordConstraint b G i (x₀ + t • d + r t) = 0) ∧
          (∀ l ∈ I₁ \ Jd, coordConstraint b G l (x₀ + t • d + r t) ≤ 0) ∧
          x₀ + t • d + r t ∈ feasibleSet b I₀ I₁ G :=
  theorem_tangent_cone hB hH hG hU hx₀U (fun _ _ ↦ by simp [hU_idx]) hx₀ hRCRCQ hH1

end CompleteDomainCodomain

end MainTangentConeTheorem

end

end Papers.arxiv_2112_07460
