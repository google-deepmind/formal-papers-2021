module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Zhang, Jiani Wang, Hui Zhang, "New
   insights in smoothness and strong convexity with improved convergence of gradient descent",
   arXiv:2110.15470, https://arxiv.org/abs/2110.15470. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Papers.arxiv_2110_15470.Defs

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Fenchel Duality, Subdifferential Reciprocity, Convexity, and the Class `Γ(ℝ^d)`

This module formalizes the convex-analytic preliminaries from Section 3 of Lu Zhang, Jiani Wang,
and Hui Zhang, *New insights in smoothness and strong convexity with improved convergence of
gradient descent* (`arXiv:2110.15470`, 2021-10-28), directly on `EuclideanSpace ℝ (Fin d)`.

Built over `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, and
`VariationalAnalysis.IsStronglyConvexWith`, we establish conjugate strong-convexity duality for
`γ * φ₀ - f`, Fenchel–Young subgradient reciprocity and relational inversion `∂(f*)⁻¹ = ∂f`,
first-order characterizations of global convexity on `ℝ^d`, gradient inversion reciprocity on the
primal–dual differentiable class `InGammaClass` (`Γ(ℝ^d)`), and membership of strongly convex
quadratic perturbations `f + ε * φ₀` in `Γ(ℝ^d)`.

## Main declarations

- **Fenchel conjugate & subdifferential**:
  - `Papers.arxiv_2110_15470.conj`, `Papers.arxiv_2110_15470.conjReal`,
    `Papers.arxiv_2110_15470.subdiff`, `Papers.arxiv_2110_15470.subdiffEReal`,
    `Papers.arxiv_2110_15470.continuous_of_convexOn_univ`,
    `Papers.arxiv_2110_15470.fenchelConjugate_conj_eq_coe`,
    `Papers.arxiv_2110_15470.subdiff_eq_singleton_gradient`,
    `Papers.arxiv_2110_15470.conj_gradient_eq`,
    `Papers.arxiv_2110_15470.conj_gradient_ne_top`,
    `Papers.arxiv_2110_15470.conjReal_gradient_eq`.
- **Conjugate duality, Fenchel–Young reciprocity, and convexity equivalences**:
  - `Papers.arxiv_2110_15470.convexOn_sub_iff_isStronglyConvexWith_conj`,
    `Papers.arxiv_2110_15470.convexOn_sub_iff_strongConvexOn_conjReal`,
    `Papers.arxiv_2110_15470.convexOn_sub_iff_convexOn_conjReal_sub`.
  - `Papers.arxiv_2110_15470.fenchel_subdiff_tfae`,
    `Papers.arxiv_2110_15470.add_conj_eq_inner_iff_mem_subdiff`,
    `Papers.arxiv_2110_15470.mem_subdiff_iff_mem_subdiffEReal_conj`,
    `Papers.arxiv_2110_15470.add_conj_eq_inner_iff_mem_subdiffEReal_conj`,
    `Papers.arxiv_2110_15470.opInv_subdiff_conj_eq_subdiff`.
  - `Papers.arxiv_2110_15470.convexOn_univ_iff_comb`,
    `Papers.arxiv_2110_15470.convexOn_univ_iff_grad_mono`,
    `Papers.arxiv_2110_15470.convexOn_univ_iff_tangent`,
    `Papers.arxiv_2110_15470.convexOn_univ_tfae`.
- **Function class `Γ(ℝ^d)` and quadratic perturbations**:
  - `Papers.arxiv_2110_15470.InGammaClass`,
    `Papers.arxiv_2110_15470.InGammaClass.subdiffEReal_conj_eq_singleton_gradient`,
    `Papers.arxiv_2110_15470.InGammaClass.gradient_conjReal_gradient`,
    `Papers.arxiv_2110_15470.InGammaClass.gradient_gradient_conjReal`,
    `Papers.arxiv_2110_15470.InGammaClass.conjReal_add_apply_gradient_conjReal`,
    `Papers.arxiv_2110_15470.inGammaClass_add_quadPotential`,
    `Papers.arxiv_2110_15470.inGammaClass_quadPotential`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.15470`, Section 1 line 122,
Section 3 lines 206–246, and Section 3.1 line 280):

- Conjugate function (`main.tex` line 122): `conj`, `conjReal`.
- Lemma 3.1 (`main.tex:209–211`): `convexOn_sub_iff_isStronglyConvexWith_conj`,
  `convexOn_sub_iff_strongConvexOn_conjReal`, `convexOn_sub_iff_convexOn_conjReal_sub`.
- Lemma 3.2 (`main.tex:213–215`): `fenchel_subdiff_tfae`,
  `opInv_subdiff_conj_eq_subdiff`.
- Lemma 3.3, Eq. (15a)–(15c) (`main.tex:217–226`): `convexOn_univ_iff_comb`,
  `convexOn_univ_iff_grad_mono`, `convexOn_univ_iff_tangent`, `convexOn_univ_tfae`.
- Class `Γ(ℝ^d)` and strongly convex perturbation `f_ε = f + ε φ₀ ∈ Γ(ℝ^d)` (`main.tex:242–246`
  & `280`): `InGammaClass`, `inGammaClass_add_quadPotential`, `inGammaClass_quadPotential`.

## Formalization Notes

None.
-/

public section

open PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2110_15470

/-! ### 1. Fenchel conjugate and convex subdifferential on `ℝ^d` -/

section DualPreliminaries

variable {d : ℕ}

/-- The Legendre–Fenchel conjugate `f*(u) = ⨆ x, (⟪x, u⟫_ℝ - f x)` of `f : ℝ^d → ℝ` taking values
in `EReal`. -/
@[expose] noncomputable def conj (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun x ↦ (f x : EReal)) u

/-- Definitional unfolding of `conj`. -/
theorem conj_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    conj f u =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun x ↦ (f x : EReal)) u :=
  rfl

@[simp, grind =]
theorem conj_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    conj f u =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun x ↦ (f x : EReal)) u :=
  rfl

/-- `conj f` never takes the value `⊥`. -/
theorem conj_ne_bot (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    conj f u ≠ ⊥ :=
  TauCeti.fenchelConjugate_coe_ne_bot f u

/-- Real-valued projection `(conj f u).toReal` of the Legendre–Fenchel conjugate on `ℝ^d`. -/
@[expose] noncomputable def conjReal (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (conj f u).toReal

/-- Definitional unfolding of `conjReal`. -/
theorem conjReal_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    conjReal f u = (conj f u).toReal :=
  rfl

@[simp, grind =]
theorem conjReal_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    conjReal f u = (conj f u).toReal :=
  rfl

/-- Wherever `conj f u ≠ ⊤`, coercing `conjReal f u` back to `EReal` recovers `conj f u`. -/
theorem coe_conjReal {f : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : conj f u ≠ ⊤) :
    (conjReal f u : EReal) = conj f u :=
  TauCeti.coe_toReal_fenchelConjugate_coe hu

/-- Real-valued Fenchel–Young inequality at points where `conj f u ≠ ⊤`:
`⟪x, u⟫_ℝ ≤ f x + conjReal f u`. -/
theorem inner_le_add_conjReal {f : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : conj f u ≠ ⊤) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, u⟫_ℝ ≤ f x + conjReal f u :=
  TauCeti.inner_le_add_toReal_fenchelConjugate hu x

/-- The convex subdifferential `∂f(x)` of a real-valued function `f : ℝ^d → ℝ` at `x`. -/
@[expose] noncomputable def subdiff (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ (f z : EReal)) x

/-- Definitional unfolding of `subdiff`. -/
theorem subdiff_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    subdiff f x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ (f z : EReal)) x :=
  rfl

/-- Subgradient inequality characterization of `u ∈ subdiff f x` for `f : ℝ^d → ℝ`. -/
@[simp, grind =]
theorem mem_subdiff_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {x u : EuclideanSpace ℝ (Fin d)} :
    u ∈ subdiff f x ↔ ∀ z : EuclideanSpace ℝ (Fin d), f x + ⟪z - x, u⟫_ℝ ≤ f z := by
  rw [subdiff_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply]

/-- The convex subdifferential `∂g(u)` of an extended-real function `g : ℝ^d → EReal` at `u`. -/
@[expose] noncomputable def subdiffEReal (g : EuclideanSpace ℝ (Fin d) → EReal)
    (u : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g u

/-- Definitional unfolding of `subdiffEReal`. -/
theorem subdiffEReal_def (g : EuclideanSpace ℝ (Fin d) → EReal)
    (u : EuclideanSpace ℝ (Fin d)) :
    subdiffEReal g u = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g u :=
  rfl

/-- Characterization of membership in `subdiffEReal g u`. -/
theorem mem_subdiffEReal_iff {g : EuclideanSpace ℝ (Fin d) → EReal}
    {u x : EuclideanSpace ℝ (Fin d)} :
    x ∈ subdiffEReal g u ↔
      g u ≠ ⊥ ∧ g u ≠ ⊤ ∧
        ∀ u' : EuclideanSpace ℝ (Fin d), g u + (⟪u' - u, x⟫_ℝ : EReal) ≤ g u' := by
  rw [subdiffEReal_def, TauCeti.mem_subdifferential_iff]
  simp only [innerₗ_apply_apply]

/-- Every convex function `f : ℝ^d → ℝ` on `Set.univ` is automatically continuous on `ℝ^d`. -/
theorem continuous_of_convexOn_univ {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)

private lemma coe_regularity_of_convexOn_univ {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    VariationalAnalysis.IsProperPotential (fun x ↦ (f x : EReal)) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (f p.1 : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · have hepi := hf.convex_epigraph
    convert hepi using 1
    ext ⟨x, r⟩
    simp
  · exact (continuous_coe_real_ereal.comp (continuous_of_convexOn_univ hf)).lowerSemicontinuous

/-- **Fenchel–Moreau biconjugate identity** for any globally convex function `f : ℝ^d → ℝ`:
the conjugate of `conj f` recovers `x ↦ (f x : EReal)`. -/
theorem fenchelConjugate_conj_eq_coe {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (conj f) =
      fun x ↦ (f x : EReal) := by
  obtain ⟨hprop, hconv, hlsc⟩ := coe_regularity_of_convexOn_univ hf
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hprop.ne_bot

/-- For a convex differentiable function `f : ℝ^d → ℝ`, the subdifferential at `x` is the singleton
`{gradient f x}`. -/
theorem subdiff_eq_singleton_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    subdiff f x = {gradient f x} := by
  ext u
  rw [subdiff_def, Set.mem_singleton_iff]
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt)

/-- For a convex differentiable function `f : ℝ^d → ℝ`, `conj f (gradient f x)` equals
`((⟪x, gradient f x⟫_ℝ - f x : ℝ) : EReal)`. -/
theorem conj_gradient_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    conj f (gradient f x) = ((⟪x, gradient f x⟫_ℝ - f x : ℝ) : EReal) :=
  TauCeti.fenchelConjugate_coe_grad_eq hf_conv
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt)

/-- Every gradient value `gradient f x` of a convex differentiable function `f : ℝ^d → ℝ` lies in
the effective domain `{u | conj f u ≠ ⊤}`. -/
theorem conj_gradient_ne_top {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    conj f (gradient f x) ≠ ⊤ :=
  TauCeti.fenchelConjugate_coe_grad_ne_top hf_conv
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt)

/-- Real-valued Fenchel identity at a gradient: for convex differentiable `f : ℝ^d → ℝ`,
`conjReal f (gradient f x) = ⟪x, gradient f x⟫_ℝ - f x`. -/
theorem conjReal_gradient_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    conjReal f (gradient f x) = ⟪x, gradient f x⟫_ℝ - f x :=
  TauCeti.toReal_fenchelConjugate_coe_grad hf_conv
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt)

/-! ### 2. Conjugate duality for `γ * φ₀ - f` -/

/-- **Smoothness–strong-convexity conjugate duality** (extended-real form): for a convex
differentiable function `f : ℝ^d → ℝ` and `0 < γ`, `x ↦ γ * quadPotential x - f x` is convex on
`ℝ^d` if and only if `conj f` is `γ⁻¹`-strongly convex (`VariationalAnalysis.IsStronglyConvexWith`).
-/
theorem convexOn_sub_iff_isStronglyConvexWith_conj {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f) (hγ : 0 < γ) :
    ConvexOn ℝ Set.univ (fun x ↦ γ * quadPotential x - f x) ↔
      VariationalAnalysis.IsStronglyConvexWith γ⁻¹ (conj f) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf_diff x).continuousAt
  have hprop : VariationalAnalysis.IsProperPotential (fun x ↦ (f x : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (f p.1 : EReal) ≤ p.2} := by
    convert hf_conv.convex_epigraph using 1
    ext ⟨x, r⟩
    simp
  have hlsc : LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hreg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hprop hconv hlsc
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hprop.ne_bot
  have hdual := VariationalAnalysis.isStronglyConvexWith_iff_isStronglySmoothWith_fenchelConjugate
    hreg.1 hreg.2.1 hreg.2.2 (inv_pos.mpr hγ)
  rw [inv_inv, hbi] at hdual
  have hconj_eq : conj f =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun x ↦ (f x : EReal)) :=
    funext (conj_def f)
  rw [hconj_eq, hdual, VariationalAnalysis.isStronglySmoothWith_iff]
  simp only [EReal.toReal_coe]
  have hfun : (fun x ↦ γ * quadPotential x - f x) = fun x ↦ (γ / 2) * ‖x‖ ^ 2 - f x := by
    ext x; simp only [quadPotential_apply]; ring
  rw [hfun]
  exact ⟨fun h ↦ ⟨fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, h⟩, And.right⟩

/-- **Smoothness–strong-convexity conjugate duality** (`StrongConvexOn` form): for a convex
differentiable function `f : ℝ^d → ℝ` and `0 < γ`, `x ↦ γ * quadPotential x - f x` is convex on
`ℝ^d` if and only if `conjReal f` is `γ⁻¹`-strongly convex on `{u | conj f u ≠ ⊤}`. -/
theorem convexOn_sub_iff_strongConvexOn_conjReal {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f) (hγ : 0 < γ) :
    ConvexOn ℝ Set.univ (fun x ↦ γ * quadPotential x - f x) ↔
      StrongConvexOn {u | conj f u ≠ ⊤} γ⁻¹ (conjReal f) := by
  rw [convexOn_sub_iff_isStronglyConvexWith_conj hf_diff hf_conv hγ,
    VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn (conj_ne_bot f)]
  rfl

/-- **Smoothness–strong-convexity conjugate duality** (everywhere-finite conjugate form): when
`conj f` is finite everywhere on `ℝ^d`, `x ↦ γ * quadPotential x - f x` is convex if and only if
`u ↦ conjReal f u - γ⁻¹ * quadPotential u` is convex on `ℝ^d`. -/
theorem convexOn_sub_iff_convexOn_conjReal_sub {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f) (hγ : 0 < γ)
    (hfin : ∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) :
    ConvexOn ℝ Set.univ (fun x ↦ γ * quadPotential x - f x) ↔
      ConvexOn ℝ Set.univ (fun u ↦ conjReal f u - γ⁻¹ * quadPotential u) := by
  rw [convexOn_sub_iff_strongConvexOn_conjReal hf_diff hf_conv hγ]
  have hdom : {u : EuclideanSpace ℝ (Fin d) | conj f u ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall hfin
  rw [hdom, strongConvexOn_iff_convex]
  have hfun : (fun u ↦ conjReal f u - γ⁻¹ / 2 * ‖u‖ ^ 2) =
      fun u ↦ conjReal f u - γ⁻¹ * quadPotential u := by
    ext u; simp only [quadPotential_apply]; ring
  rw [hfun]

/-! ### 3. Fenchel–Young equality and subgradient inversion -/

/-- **Fenchel–Young equality and subgradient reciprocity** (`List.TFAE`): for any convex function
`f : ℝ^d → ℝ` and `u, uStar : ℝ^d`, `(f u : EReal) + conj f uStar = (⟪u, uStar⟫_ℝ : EReal)`,
`uStar ∈ subdiff f u`, and `u ∈ subdiffEReal (conj f) uStar` are equivalent. -/
theorem fenchel_subdiff_tfae {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (u uStar : EuclideanSpace ℝ (Fin d)) :
    List.TFAE [
      (f u : EReal) + conj f uStar = (⟪u, uStar⟫_ℝ : EReal),
      uStar ∈ subdiff f u,
      u ∈ subdiffEReal (conj f) uStar] := by
  have hbi := congrFun (fenchelConjugate_conj_eq_coe hf_conv) u
  have hconj_eq : conj f =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun x ↦ (f x : EReal)) :=
    funext (conj_def f)
  have h12 : ((f u : EReal) + conj f uStar = (⟪u, uStar⟫_ℝ : EReal)) ↔ uStar ∈ subdiff f u := by
    rw [subdiff_def, conj_def, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
      innerₗ_apply_apply]
  have h32 : u ∈ subdiffEReal (conj f) uStar ↔ uStar ∈ subdiff f u := by
    rw [subdiffEReal_def, subdiff_def, hconj_eq]
    rw [hconj_eq] at hbi
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ (EuclideanSpace ℝ (Fin d)))
        (x := u) (y := uStar) (by simpa only [flip_innerₗ] using hbi)
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h32.symm
  tfae_finish

/-- Equivalence between Fenchel–Young equality and membership in `subdiff f u`. -/
theorem add_conj_eq_inner_iff_mem_subdiff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u uStar : EuclideanSpace ℝ (Fin d)} :
    (f u : EReal) + conj f uStar = (⟪u, uStar⟫_ℝ : EReal) ↔ uStar ∈ subdiff f u := by
  rw [subdiff_def, conj_def, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    innerₗ_apply_apply]

/-- Conjugate-subgradient reciprocity for a convex function `f : ℝ^d → ℝ`:
`uStar ∈ subdiff f u ↔ u ∈ subdiffEReal (conj f) uStar`. -/
theorem mem_subdiff_iff_mem_subdiffEReal_conj {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {u uStar : EuclideanSpace ℝ (Fin d)} :
    uStar ∈ subdiff f u ↔ u ∈ subdiffEReal (conj f) uStar :=
  (fenchel_subdiff_tfae hf_conv u uStar).out 2 3

/-- Equivalence between Fenchel–Young equality and membership in `subdiffEReal (conj f) uStar` for
convex `f : ℝ^d → ℝ`. -/
theorem add_conj_eq_inner_iff_mem_subdiffEReal_conj {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {u uStar : EuclideanSpace ℝ (Fin d)} :
    (f u : EReal) + conj f uStar = (⟪u, uStar⟫_ℝ : EReal) ↔ u ∈ subdiffEReal (conj f) uStar :=
  (fenchel_subdiff_tfae hf_conv u uStar).out 1 3

/-- For any convex function `f : ℝ^d → ℝ`, the relational inverse of `∂(f*)` equals `∂f`. -/
theorem opInv_subdiff_conj_eq_subdiff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) :
    MonotoneOperator.opInv (subdiffEReal (conj f)) = subdiff f := by
  obtain ⟨hprop, hconv, hlsc⟩ := coe_regularity_of_convexOn_univ hf_conv
  exact VariationalAnalysis.opInv_subdifferential_fenchelConjugate hprop hconv hlsc

/-! ### 4. Equivalent definitions of convexity on `ℝ^d` -/

/-- Convexity of `f : ℝ^d → ℝ` on `Set.univ` expressed via `λ ∈ [0, 1]` convex combinations. -/
theorem convexOn_univ_iff_comb {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    ConvexOn ℝ Set.univ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (lam • x + (1 - lam) • y) ≤ lam * f x + (1 - lam) * f y := by
  constructor
  · intro hf x y lam hlam
    simpa only [smul_eq_mul] using
      hf.2 (mem_univ x) (mem_univ y) hlam.1 (sub_nonneg.mpr hlam.2) (add_sub_cancel lam 1)
  · intro hcomb
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    subst hb_eq
    simpa only [smul_eq_mul] using hcomb x y a ha_mem

/-- First-order gradient monotonicity characterization of convexity on `ℝ^d` for differentiable
`f`. -/
theorem convexOn_univ_iff_grad_mono {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) :
    ConvexOn ℝ Set.univ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ (hf x).hasGradientAt)]
  simp only [mem_univ, forall_const]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- First-order tangent hyperplane characterization of convexity on `ℝ^d` for differentiable `f`. -/
theorem convexOn_univ_iff_tangent {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) :
    ConvexOn ℝ Set.univ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun x _ ↦ (hf x).hasGradientAt)]
  simp only [mem_univ, forall_const]

/-- **Equivalent characterizations of convexity** (`List.TFAE`) for a differentiable function
`f : ℝ^d → ℝ`: `ConvexOn ℝ Set.univ f`, the `λ ∈ [0, 1]` chord inequality, monotonicity of
`gradient f`, and the tangent hyperplane inequality. -/
theorem convexOn_univ_tfae {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) :
    List.TFAE [
      ConvexOn ℝ Set.univ f,
      ∀ x y : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (lam • x + (1 - lam) • y) ≤ lam * f x + (1 - lam) * f y,
      ∀ x y : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ,
      ∀ x y : EuclideanSpace ℝ (Fin d), f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y] := by
  tfae_have 1 ↔ 2 := convexOn_univ_iff_comb
  tfae_have 1 ↔ 3 := convexOn_univ_iff_grad_mono hf
  tfae_have 1 ↔ 4 := convexOn_univ_iff_tangent hf
  tfae_finish

/-! ### 5. The function class `Γ(ℝ^d)` and strongly convex quadratic perturbations -/

/-- The class `Γ(ℝ^d)` of functions `f : ℝ^d → ℝ` that are convex and differentiable on `ℝ^d` and
whose Legendre–Fenchel conjugate `f*` is everywhere finite (`∀ u, conj f u ≠ ⊤`) and differentiable
on `ℝ^d`. -/
@[expose] def InGammaClass (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
    (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧ Differentiable ℝ (conjReal f)

/-- Definitional unfolding of `InGammaClass`. -/
theorem inGammaClass_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    InGammaClass f =
      (ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
        (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧ Differentiable ℝ (conjReal f)) :=
  rfl

theorem inGammaClass_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    InGammaClass f ↔
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
        (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧ Differentiable ℝ (conjReal f) :=
  Iff.rfl

namespace InGammaClass

/-- Every function in `InGammaClass` is convex on `ℝ^d`. -/
theorem convexOn {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f) :
    ConvexOn ℝ Set.univ f :=
  hf.1

/-- Every function in `InGammaClass` is Fréchet differentiable on `ℝ^d`. -/
theorem differentiable {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f) :
    Differentiable ℝ f :=
  hf.2.1

/-- The conjugate `conj f` of a function in `InGammaClass` is finite everywhere on `ℝ^d`. -/
theorem conj_ne_top {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f)
    (u : EuclideanSpace ℝ (Fin d)) : conj f u ≠ ⊤ :=
  hf.2.2.1 u

/-- The real-valued conjugate `conjReal f` of a function in `InGammaClass` is Fréchet
differentiable on `ℝ^d`. -/
theorem differentiable_conjReal {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f) :
    Differentiable ℝ (conjReal f) :=
  hf.2.2.2

/-- The real-valued conjugate `conjReal f` of a function in `InGammaClass` is convex on `ℝ^d`. -/
theorem convexOn_conjReal {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f) :
    ConvexOn ℝ Set.univ (conjReal f) := by
  have hdom : {u : EuclideanSpace ℝ (Fin d) | conj f u ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall hf.conj_ne_top
  have hconv := TauCeti.convexOn_toReal_fenchelConjugate_coe f
  change ConvexOn ℝ {u : EuclideanSpace ℝ (Fin d) | conj f u ≠ ⊤} (conjReal f) at hconv
  rwa [hdom] at hconv

/-- For `f ∈ Γ(ℝ^d)`, `conj f` coincides with the coercion `u ↦ (conjReal f u : EReal)`. -/
theorem conj_eq_coe_conjReal {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f) :
    conj f = fun u ↦ (conjReal f u : EReal) :=
  funext fun u ↦ (coe_conjReal (hf.conj_ne_top u)).symm

/-- For `f ∈ Γ(ℝ^d)`, the subdifferential `∂(f*)(u)` is the singleton `{gradient (conjReal f) u}`.
-/
theorem subdiffEReal_conj_eq_singleton_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InGammaClass f) (u : EuclideanSpace ℝ (Fin d)) :
    subdiffEReal (conj f) u = {gradient (conjReal f) u} := by
  rw [subdiffEReal_def, hf.conj_eq_coe_conjReal, ← subdiff_def]
  exact subdiff_eq_singleton_gradient hf.convexOn_conjReal hf.differentiable_conjReal u

/-- Left gradient inversion for `f ∈ Γ(ℝ^d)`: `∇f*(∇f(x)) = x` for every `x ∈ ℝ^d`. -/
theorem gradient_conjReal_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (conjReal f) (gradient f x) = x := by
  have hmem : gradient f x ∈ subdiff f x := by
    rw [subdiff_eq_singleton_gradient hf.convexOn hf.differentiable x]
    exact mem_singleton _
  have hrec := (mem_subdiff_iff_mem_subdiffEReal_conj hf.convexOn).mp hmem
  rw [hf.subdiffEReal_conj_eq_singleton_gradient (gradient f x), mem_singleton_iff] at hrec
  exact hrec.symm

/-- Right gradient inversion for `f ∈ Γ(ℝ^d)`: `∇f(∇f*(u)) = u` for every `u ∈ ℝ^d`. -/
theorem gradient_gradient_conjReal {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InGammaClass f)
    (u : EuclideanSpace ℝ (Fin d)) :
    gradient f (gradient (conjReal f) u) = u := by
  have hmem : gradient (conjReal f) u ∈ subdiffEReal (conj f) u := by
    rw [hf.subdiffEReal_conj_eq_singleton_gradient u]
    exact mem_singleton _
  have hrec := (mem_subdiff_iff_mem_subdiffEReal_conj hf.convexOn).mpr hmem
  rw [subdiff_eq_singleton_gradient hf.convexOn hf.differentiable, mem_singleton_iff] at hrec
  exact hrec.symm

/-- Fenchel–Young equality at `x = ∇f*(u)` for `f ∈ Γ(ℝ^d)`:
`conjReal f u + f (gradient (conjReal f) u) = ⟪u, gradient (conjReal f) u⟫_ℝ`. -/
theorem conjReal_add_apply_gradient_conjReal {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InGammaClass f) (u : EuclideanSpace ℝ (Fin d)) :
    conjReal f u + f (gradient (conjReal f) u) = ⟪u, gradient (conjReal f) u⟫_ℝ := by
  have hgrad := conjReal_gradient_eq hf.convexOn hf.differentiable (gradient (conjReal f) u)
  rw [hf.gradient_gradient_conjReal u, real_inner_comm] at hgrad
  linarith

end InGammaClass

/-- Adding a positive quadratic perturbation `ε * quadPotential` (`0 < ε`) to any convex
differentiable function `f : ℝ^d → ℝ` produces a function in `InGammaClass` (`Γ(ℝ^d)`). -/
theorem inGammaClass_add_quadPotential {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hε : 0 < ε) :
    InGammaClass (fun x ↦ f x + ε * quadPotential x) := by
  let fε : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x + ε * quadPotential x
  have hfε_diff : Differentiable ℝ fε :=
    hf_diff.add (differentiable_quadPotential.const_mul ε)
  have hfε_sc_on : StrongConvexOn Set.univ ε fε := by
    rw [strongConvexOn_iff_convex]
    have hfun : (fun x ↦ fε x - ε / 2 * ‖x‖ ^ 2) = f := by
      ext x; simp only [fε, quadPotential_apply]; ring
    rwa [hfun]
  have hfε_conv : ConvexOn ℝ Set.univ fε := strongConvexOn_zero.mp (hfε_sc_on.mono hε.le)
  obtain ⟨hprop, hconv, hlsc⟩ := coe_regularity_of_convexOn_univ hfε_conv
  have hstr : VariationalAnalysis.IsStronglyConvexWith ε (fun x ↦ (fε x : EReal)) :=
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hfε_sc_on
  obtain ⟨hfin, hgrad, -, -, -, -⟩ :=
    VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec hprop hconv hlsc hε hstr
  exact ⟨hfε_conv, hfε_diff, hfin, fun u ↦ (hgrad u).differentiableAt⟩

/-- The canonical quadratic generator `quadPotential` belongs to `InGammaClass` (`Γ(ℝ^d)`). -/
theorem inGammaClass_quadPotential :
    InGammaClass (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have h := inGammaClass_add_quadPotential (d := d) (f := fun _ ↦ (0 : ℝ))
    (convexOn_const (0 : ℝ) convex_univ) (differentiable_const (0 : ℝ)) zero_lt_one
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) + 1 * quadPotential x) =
      quadPotential := by ext x; ring
  rwa [hfun] at h

end DualPreliminaries

end Papers.arxiv_2110_15470
