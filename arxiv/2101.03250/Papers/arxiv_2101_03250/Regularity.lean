module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Positivity

/-!
# Regularity, Linear Growth, and Lipschitz Classes on `[0, ∞) × ℝ`

Bivariate partial differential operators, regularity classes `𝒞^{0,0}`, `𝒞^{1,1}`, `𝒞^{1,2}`,
linear growth, half-plane local Lipschitz continuity, and uniform second-entry Lipschitz
continuity on `[0, ∞) × ℝ`, together with algebraic and calculus closure lemmas.

## Main declarations

* `Papers.arxiv_2101_03250.partial1`, `partial2`, `partial22`: partial derivatives of
  `g : ℝ → ℝ → ℝ` with respect to its first and second entries.
* `Papers.arxiv_2101_03250.IsC00`, `IsC11`, `IsC12`: bivariate continuity and continuous partial
  differentiability classes, with closure under arithmetic, `ContDiff`, separable products, and
  first-entry translation.
* `Papers.arxiv_2101_03250.HasLinearGrowth`, `IsLocallyLipschitzHalfPlane`,
  `IsSecondEntryLipschitzWith`, `IsSecondEntryLipschitz`: growth and Lipschitz classes on
  `[0, ∞) × ℝ` and `exists_isSecondEntryLipschitz_not_hasLinearGrowth_not_isLocallyLipschitz`.

## Source correspondence

* `On_Wong_Zakai_approximations_for_MMSDE.tex`, Section 2 (lines 296--407).

## Formalization notes

* Section 2 (line 389 of `arXiv:2101.03250v2`) writes linear growth one-sidedly as
  `g(t, x) ≤ E(1 + t + |x|)` whereas the paper's proofs use `|g(t, x)| ≤ E(1 + t + |x|)`;
  `HasLinearGrowth` formalizes the standard two-sided magnitude bound.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2101_03250

/-! ### 1. Partial Derivatives and Regularity Classes on `ℝ × ℝ` -/

section Regularity

/-- Partial derivative `∂₁ g (t, x)` of `g : ℝ → ℝ → ℝ` with respect to its first entry. -/
@[expose] noncomputable def partial1 (g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s ↦ g s x) t
theorem partial1_def (g : ℝ → ℝ → ℝ) : partial1 g = fun t x ↦ deriv (fun s ↦ g s x) t := by rfl
@[simp, grind =]
theorem partial1_apply (g : ℝ → ℝ → ℝ) (t x : ℝ) : partial1 g t x = deriv (fun s ↦ g s x) t := by
  rfl

/-- Partial derivative `∂₂ g (t, x)` of `g : ℝ → ℝ → ℝ` with respect to its second entry. -/
@[expose] noncomputable def partial2 (g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun y ↦ g t y) x
theorem partial2_def (g : ℝ → ℝ → ℝ) : partial2 g = fun t x ↦ deriv (fun y ↦ g t y) x := by rfl
@[simp, grind =]
theorem partial2_apply (g : ℝ → ℝ → ℝ) (t x : ℝ) : partial2 g t x = deriv (fun y ↦ g t y) x := by
  rfl

/-- Iterated second spatial partial derivative `∂₂₂ g (t, x) = ∂₂ (∂₂ g) (t, x)`. -/
@[expose] noncomputable def partial22 (g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := partial2 (partial2 g) t x
theorem partial22_def (g : ℝ → ℝ → ℝ) : partial22 g = partial2 (partial2 g) := by rfl
theorem partial22_eq_partial2 (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial22 g t x = partial2 (partial2 g) t x := by rfl
@[simp, grind =]
theorem partial22_apply (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial22 g t x = deriv (fun y ↦ deriv (fun z ↦ g t z) y) x := by rfl

/-- Joint continuity class `𝒞^{0,0}` for functions `g : ℝ → ℝ → ℝ`. -/
@[expose] def IsC00 (g : ℝ → ℝ → ℝ) : Prop := Continuous (Function.uncurry g)
@[simp, grind =]
theorem isC00_iff (g : ℝ → ℝ → ℝ) : IsC00 g ↔ Continuous (Function.uncurry g) := Iff.rfl

theorem IsC00.continuous_uncurry {g : ℝ → ℝ → ℝ} (hg : IsC00 g) :
    Continuous (Function.uncurry g) := hg
theorem IsC00.const (c : ℝ) : IsC00 (fun _ _ ↦ c) := continuous_const
theorem IsC00.add {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC00 g₁) (h₂ : IsC00 g₂) :
    IsC00 (fun t x ↦ g₁ t x + g₂ t x) := Continuous.add h₁ h₂
theorem IsC00.neg {g : ℝ → ℝ → ℝ} (hg : IsC00 g) : IsC00 (fun t x ↦ -g t x) := Continuous.neg hg
theorem IsC00.sub {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC00 g₁) (h₂ : IsC00 g₂) :
    IsC00 (fun t x ↦ g₁ t x - g₂ t x) := Continuous.sub h₁ h₂
theorem IsC00.const_mul {g : ℝ → ℝ → ℝ} (hg : IsC00 g) (c : ℝ) :
    IsC00 (fun t x ↦ c * g t x) := continuous_const.mul hg
theorem IsC00.mul {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC00 g₁) (h₂ : IsC00 g₂) :
    IsC00 (fun t x ↦ g₁ t x * g₂ t x) := Continuous.mul h₁ h₂
theorem IsC00.shift_fst {g : ℝ → ℝ → ℝ} (hg : IsC00 g) (r : ℝ) :
    IsC00 (fun t x ↦ g (r + t) x) :=
  hg.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)

/-- Every `IsC00` function is bounded in magnitude on every compact subset `K ⊆ ℝ × ℝ`. -/
theorem IsC00.isCompact_exists_bound {g : ℝ → ℝ → ℝ} (hg : IsC00 g) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : ∃ B : ℝ, ∀ p ∈ K, |g p.1 p.2| ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨B, fun ⟨t, x⟩ hp ↦ by
    simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using hB (t, x) hp⟩

/-- Regularity class `𝒞^{1,1}` of jointly continuous functions `g : ℝ → ℝ → ℝ` differentiable in
each variable with jointly continuous partial derivatives `∂₁ g` and `∂₂ g`. -/
@[expose] def IsC11 (g : ℝ → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry g) ∧
    (∀ x, Differentiable ℝ (fun t ↦ g t x)) ∧ (∀ t, Differentiable ℝ (fun x ↦ g t x)) ∧
    Continuous (Function.uncurry (partial1 g)) ∧ Continuous (Function.uncurry (partial2 g))
@[grind =]
theorem isC11_iff (g : ℝ → ℝ → ℝ) :
    IsC11 g ↔ Continuous (Function.uncurry g) ∧
      (∀ x, Differentiable ℝ (fun t ↦ g t x)) ∧ (∀ t, Differentiable ℝ (fun x ↦ g t x)) ∧
      Continuous (Function.uncurry (partial1 g)) ∧ Continuous (Function.uncurry (partial2 g)) :=
  Iff.rfl

theorem IsC11.isC00 {g : ℝ → ℝ → ℝ} (hg : IsC11 g) : IsC00 g := hg.1
theorem IsC11.differentiable_fst {g : ℝ → ℝ → ℝ} (hg : IsC11 g) (x : ℝ) :
    Differentiable ℝ (fun t ↦ g t x) := hg.2.1 x
theorem IsC11.differentiable_snd {g : ℝ → ℝ → ℝ} (hg : IsC11 g) (t : ℝ) :
    Differentiable ℝ (fun x ↦ g t x) := hg.2.2.1 t
theorem IsC11.continuous_partial1 {g : ℝ → ℝ → ℝ} (hg : IsC11 g) :
    Continuous (Function.uncurry (partial1 g)) := hg.2.2.2.1
theorem IsC11.continuous_partial2 {g : ℝ → ℝ → ℝ} (hg : IsC11 g) :
    Continuous (Function.uncurry (partial2 g)) := hg.2.2.2.2

/-- Regularity class `𝒞^{1,2}` of `IsC11` functions whose spatial derivative `∂₂ g` is
differentiable in the spatial variable with jointly continuous second spatial derivative `∂₂₂ g`. -/
@[expose] def IsC12 (g : ℝ → ℝ → ℝ) : Prop :=
  IsC11 g ∧ (∀ t, Differentiable ℝ (fun x ↦ partial2 g t x)) ∧
    Continuous (Function.uncurry (partial22 g))
@[grind =]
theorem isC12_iff (g : ℝ → ℝ → ℝ) :
    IsC12 g ↔ IsC11 g ∧ (∀ t, Differentiable ℝ (fun x ↦ partial2 g t x)) ∧
      Continuous (Function.uncurry (partial22 g)) := Iff.rfl

theorem IsC12.isC11 {g : ℝ → ℝ → ℝ} (hg : IsC12 g) : IsC11 g := hg.1
theorem IsC12.isC00 {g : ℝ → ℝ → ℝ} (hg : IsC12 g) : IsC00 g := hg.1.1
theorem IsC12.differentiable_partial2 {g : ℝ → ℝ → ℝ} (hg : IsC12 g) (t : ℝ) :
    Differentiable ℝ (fun x ↦ partial2 g t x) := hg.2.1 t
theorem IsC12.continuous_partial22 {g : ℝ → ℝ → ℝ} (hg : IsC12 g) :
    Continuous (Function.uncurry (partial22 g)) := hg.2.2

/-- Half-plane time derivative `∂₁^+ g (t, x) = derivWithin (fun s ↦ g s x) [0, ∞) t`. -/
@[expose] noncomputable def partial1Within (g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun s ↦ g s x) (Set.Ici (0 : ℝ)) t

theorem partial1Within_def (g : ℝ → ℝ → ℝ) :
    partial1Within g = fun t x ↦ derivWithin (fun s ↦ g s x) (Set.Ici (0 : ℝ)) t := by rfl

@[simp, grind =]
theorem partial1Within_apply (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial1Within g t x = derivWithin (fun s ↦ g s x) (Set.Ici (0 : ℝ)) t := by rfl

theorem partial1Within_eq_partial1_of_pos (g : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    partial1Within g t x = partial1 g t x :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

theorem partial1Within_eq_partial1_of_differentiableAt {g : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hd : DifferentiableAt ℝ (fun s ↦ g s x) t) :
    partial1Within g t x = partial1 g t x :=
  hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Joint continuity class `𝒞^{0,0}([0, ∞) × ℝ)`. -/
@[expose] def IsC00HalfPlane (g : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry g) (Set.Ici (0 : ℝ) ×ˢ Set.univ)

@[simp, grind =]
theorem isC00HalfPlane_iff (g : ℝ → ℝ → ℝ) :
    IsC00HalfPlane g ↔ ContinuousOn (Function.uncurry g) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := Iff.rfl

theorem IsC00.isC00HalfPlane {g : ℝ → ℝ → ℝ} (hg : IsC00 g) : IsC00HalfPlane g := hg.continuousOn
theorem IsC00HalfPlane.const (c : ℝ) : IsC00HalfPlane (fun _ _ ↦ c) := continuousOn_const
theorem IsC00HalfPlane.add {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC00HalfPlane g₁) (h₂ : IsC00HalfPlane g₂) :
    IsC00HalfPlane (fun t x ↦ g₁ t x + g₂ t x) := ContinuousOn.add h₁ h₂
theorem IsC00HalfPlane.neg {g : ℝ → ℝ → ℝ} (hg : IsC00HalfPlane g) :
    IsC00HalfPlane (fun t x ↦ -g t x) := ContinuousOn.neg hg
theorem IsC00HalfPlane.sub {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC00HalfPlane g₁) (h₂ : IsC00HalfPlane g₂) :
    IsC00HalfPlane (fun t x ↦ g₁ t x - g₂ t x) := ContinuousOn.sub h₁ h₂
theorem IsC00HalfPlane.const_mul {g : ℝ → ℝ → ℝ} (hg : IsC00HalfPlane g) (c : ℝ) :
    IsC00HalfPlane (fun t x ↦ c * g t x) := continuousOn_const.mul hg
theorem IsC00HalfPlane.mul {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC00HalfPlane g₁) (h₂ : IsC00HalfPlane g₂) :
    IsC00HalfPlane (fun t x ↦ g₁ t x * g₂ t x) := ContinuousOn.mul h₁ h₂

/-- Regularity class `𝒞^{1,1}([0, ∞) × ℝ)` on `[0, ∞) × ℝ`. -/
@[expose] def IsC11HalfPlane (g : ℝ → ℝ → ℝ) : Prop :=
  IsC00HalfPlane g ∧
    (∀ x, DifferentiableOn ℝ (fun t ↦ g t x) (Set.Ici (0 : ℝ))) ∧
    (∀ t : ℝ, 0 ≤ t → Differentiable ℝ (fun x ↦ g t x)) ∧
    ContinuousOn (Function.uncurry (partial1Within g)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    ContinuousOn (Function.uncurry (partial2 g)) (Set.Ici (0 : ℝ) ×ˢ Set.univ)

theorem IsC11HalfPlane.isC00HalfPlane {g : ℝ → ℝ → ℝ} (hg : IsC11HalfPlane g) :
    IsC00HalfPlane g := hg.1
theorem IsC11HalfPlane.differentiableOn_fst {g : ℝ → ℝ → ℝ} (hg : IsC11HalfPlane g) (x : ℝ) :
    DifferentiableOn ℝ (fun t ↦ g t x) (Set.Ici (0 : ℝ)) := hg.2.1 x
theorem IsC11HalfPlane.differentiable_snd {g : ℝ → ℝ → ℝ} (hg : IsC11HalfPlane g)
    {t : ℝ} (ht : 0 ≤ t) : Differentiable ℝ (fun x ↦ g t x) := hg.2.2.1 t ht
theorem IsC11HalfPlane.continuousOn_partial1Within {g : ℝ → ℝ → ℝ} (hg : IsC11HalfPlane g) :
    ContinuousOn (Function.uncurry (partial1Within g)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := hg.2.2.2.1
theorem IsC11HalfPlane.continuousOn_partial2 {g : ℝ → ℝ → ℝ} (hg : IsC11HalfPlane g) :
    ContinuousOn (Function.uncurry (partial2 g)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := hg.2.2.2.2

theorem IsC11.isC11HalfPlane {g : ℝ → ℝ → ℝ} (hg : IsC11 g) : IsC11HalfPlane g :=
  ⟨hg.isC00.isC00HalfPlane, fun x ↦ (hg.differentiable_fst x).differentiableOn,
    fun t _ ↦ hg.differentiable_snd t,
    hg.continuous_partial1.continuousOn.congr fun p hp ↦
      partial1Within_eq_partial1_of_differentiableAt hp.1 (hg.differentiable_fst p.2 p.1),
    hg.continuous_partial2.continuousOn⟩

theorem IsC11HalfPlane.const (c : ℝ) : IsC11HalfPlane (fun _ _ ↦ c) :=
  ⟨IsC00HalfPlane.const c, fun _ ↦ differentiableOn_const c, fun _ _ ↦ differentiable_const c,
    (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by
      simp [Function.uncurry, partial1Within],
    (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by
      simp [Function.uncurry, partial2, deriv_const]⟩

/-- Regularity class `𝒞^{1,2}([0, ∞) × ℝ)` on `[0, ∞) × ℝ`. -/
@[expose] def IsC12HalfPlane (g : ℝ → ℝ → ℝ) : Prop :=
  IsC11HalfPlane g ∧
    (∀ t : ℝ, 0 ≤ t → Differentiable ℝ (fun x ↦ partial2 g t x)) ∧
    ContinuousOn (Function.uncurry (partial22 g)) (Set.Ici (0 : ℝ) ×ˢ Set.univ)

theorem IsC12HalfPlane.isC11HalfPlane {g : ℝ → ℝ → ℝ} (hg : IsC12HalfPlane g) :
    IsC11HalfPlane g := hg.1
theorem IsC12HalfPlane.differentiable_partial2 {g : ℝ → ℝ → ℝ} (hg : IsC12HalfPlane g)
    {t : ℝ} (ht : 0 ≤ t) : Differentiable ℝ (fun x ↦ partial2 g t x) := hg.2.1 t ht
theorem IsC12HalfPlane.continuousOn_partial22 {g : ℝ → ℝ → ℝ} (hg : IsC12HalfPlane g) :
    ContinuousOn (Function.uncurry (partial22 g)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := hg.2.2

theorem IsC12.isC12HalfPlane {g : ℝ → ℝ → ℝ} (hg : IsC12 g) : IsC12HalfPlane g :=
  ⟨hg.isC11.isC11HalfPlane, fun t _ ↦ hg.differentiable_partial2 t,
    hg.continuous_partial22.continuousOn⟩

/-- `C^1`-time reflection of `g : ℝ → ℝ → ℝ` across `t = 0`:
`halfPlaneReflect g t x = g t x` for `t ≥ 0` and `2 * g 0 x - g (-t) x` for `t < 0`. -/
noncomputable def halfPlaneReflect (g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if 0 ≤ t then g t x else 2 * g 0 x - g (-t) x

theorem halfPlaneReflect_of_nonneg (g : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    halfPlaneReflect g t x = g t x := by
  simp [halfPlaneReflect, ht]

theorem halfPlaneReflect_of_neg (g : ℝ → ℝ → ℝ) {t : ℝ} (ht : t < 0) (x : ℝ) :
    halfPlaneReflect g t x = 2 * g 0 x - g (-t) x := by
  simp [halfPlaneReflect, not_le.mpr ht]

private lemma continuous_uncurry_halfPlaneReflect {g : ℝ → ℝ → ℝ} (hg : IsC00HalfPlane g) :
    IsC00 (halfPlaneReflect g) := by
  let s1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1}
  let s2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ 0}
  have hsub1 : s1 ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ := fun p (hp : 0 ≤ p.1) ↦ ⟨hp, trivial⟩
  have hc1 : ContinuousOn (Function.uncurry (halfPlaneReflect g)) s1 := by
    refine (hg.mono hsub1).congr fun p (hp : 0 ≤ p.1) ↦ ?_
    exact halfPlaneReflect_of_nonneg g hp p.2
  have hc2 : ContinuousOn (Function.uncurry (halfPlaneReflect g)) s2 := by
    have h0 : ContinuousOn (fun p : ℝ × ℝ ↦ g 0 p.2) s2 :=
      hg.comp (continuousOn_const.prodMk continuousOn_snd) fun _ _ ↦ ⟨le_rfl, trivial⟩
    have hm : ContinuousOn (fun p : ℝ × ℝ ↦ g (-p.1) p.2) s2 :=
      hg.comp (continuousOn_fst.neg.prodMk continuousOn_snd)
        fun _ (hp : _ ≤ 0) ↦ ⟨neg_nonneg.mpr hp, trivial⟩
    refine (((continuousOn_const (c := (2 : ℝ))).mul h0).sub hm).congr fun p (hp : p.1 ≤ 0) ↦ ?_
    rcases eq_or_lt_of_le hp with hp0 | hlt
    · simp [Function.uncurry, halfPlaneReflect, hp0]; ring
    · exact halfPlaneReflect_of_neg g hlt p.2
  have hs1 : IsClosed s1 := isClosed_le continuous_const continuous_fst
  have hs2 : IsClosed s2 := isClosed_le continuous_fst continuous_const
  have hunion : s1 ∪ s2 = univ := by
    ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ le_total 0 p.1⟩
  have hcont : ContinuousOn (Function.uncurry (halfPlaneReflect g)) univ := by
    rw [← hunion]
    exact hc1.union_of_isClosed hc2 hs1 hs2
  rw [isC00_iff, ← continuousOn_univ]
  exact hcont

private lemma hasDerivAt_halfPlaneReflect_fst {g : ℝ → ℝ → ℝ} (hg : IsC11HalfPlane g)
    (t x : ℝ) :
    HasDerivAt (fun s ↦ halfPlaneReflect g s x) (partial1Within g |t| x) t := by
  have hd_pos : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ g u x) (partial1Within g s x) (Ici (0 : ℝ)) s := fun s hs ↦
    (hg.differentiableOn_fst x s hs).hasDerivWithinAt
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · rw [abs_of_pos ht]
    exact ((hd_pos t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ halfPlaneReflect_of_nonneg g hs.le x)
  · rw [abs_zero]
    have hR : HasDerivWithinAt (fun s ↦ halfPlaneReflect g s x) (partial1Within g 0 x)
        (Ici (0 : ℝ)) 0 :=
      (hd_pos 0 le_rfl).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
          halfPlaneReflect_of_nonneg g hs x)
        (halfPlaneReflect_of_nonneg g le_rfl x)
    have hL : HasDerivWithinAt (fun s ↦ halfPlaneReflect g s x) (partial1Within g 0 x)
        (Iic (0 : ℝ)) 0 := by
      have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Iic (0 : ℝ)) 0 :=
        hasDerivWithinAt_id (0 : ℝ) (Iic (0 : ℝ))
      have hneg : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Iic (0 : ℝ)) 0 :=
        HasDerivWithinAt.neg hid
      have hd0 : HasDerivWithinAt (fun u ↦ g u x) (partial1Within g 0 x)
          (Ici (0 : ℝ)) (-0) := by
        simpa only [neg_zero] using hd_pos 0 le_rfl
      have hcomp : HasDerivWithinAt (fun s : ℝ ↦ g (-s) x) (partial1Within g 0 x * -1)
          (Iic (0 : ℝ)) 0 :=
        HasDerivWithinAt.comp (0 : ℝ) hd0 hneg
          (fun s (hs : s ≤ 0) ↦ by change 0 ≤ -s; exact neg_nonneg.mpr hs)
      simp only [mul_neg_one] at hcomp
      have hsub := ((hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (2 * g 0 x)).sub hcomp)
      simp only [zero_sub, neg_neg] at hsub
      refine hsub.congr_of_eventuallyEq ?_ (by simp [halfPlaneReflect]; ring)
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ 0)
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp [halfPlaneReflect]; ring
      · exact halfPlaneReflect_of_neg g hlt x
    have hunion : HasDerivWithinAt (fun s ↦ halfPlaneReflect g s x) (partial1Within g 0 x)
        (Iic (0 : ℝ) ∪ Ici (0 : ℝ)) 0 := hL.union hR
    rw [Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · rw [abs_of_neg ht]
    have hpos : 0 < -t := neg_pos.mpr ht
    have hcomp := (((hd_pos (-t) hpos.le).hasDerivAt (Ici_mem_nhds hpos)).comp t
      (hasDerivAt_id t).neg)
    simp only [mul_neg_one] at hcomp
    have hsub := (hasDerivAt_const t (2 * g 0 x)).sub hcomp
    simp only [zero_sub, neg_neg] at hsub
    exact hsub.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun s hs ↦ halfPlaneReflect_of_neg g hs x)

theorem partial1_halfPlaneReflect {g : ℝ → ℝ → ℝ} (hg : IsC11HalfPlane g) (t x : ℝ) :
    partial1 (halfPlaneReflect g) t x = partial1Within g |t| x :=
  (hasDerivAt_halfPlaneReflect_fst hg t x).deriv

theorem IsC11HalfPlane.isC11_halfPlaneReflect {g : ℝ → ℝ → ℝ} (hg : IsC11HalfPlane g) :
    IsC11 (halfPlaneReflect g) := by
  have hp1 : partial1 (halfPlaneReflect g) = fun t x ↦ partial1Within g |t| x :=
    funext₂ (partial1_halfPlaneReflect hg)
  have hp2 : partial2 (halfPlaneReflect g) =
      fun t x ↦ if 0 ≤ t then partial2 g t x else 2 * partial2 g 0 x - partial2 g (-t) x := by
    ext t x; by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, partial2_apply]
      rw [show (fun y ↦ halfPlaneReflect g t y) = fun y ↦ g t y from
        funext fun y ↦ halfPlaneReflect_of_nonneg g ht y]
    · simp only [ht, ↓reduceIte, partial2_apply]
      rw [show (fun y ↦ halfPlaneReflect g t y) = fun y ↦ 2 * g 0 y - g (-t) y from
        funext fun y ↦ halfPlaneReflect_of_neg g (not_le.mp ht) y]
      have hd0 : DifferentiableAt ℝ (fun y ↦ g 0 y) x := (hg.differentiable_snd le_rfl) x
      have hdm : DifferentiableAt ℝ (fun y ↦ g (-t) y) x :=
        (hg.differentiable_snd (neg_nonneg.mpr (not_le.mp ht).le)) x
      exact (((hd0.hasDerivAt).const_mul 2).sub hdm.hasDerivAt).deriv
  refine ⟨continuous_uncurry_halfPlaneReflect hg.isC00HalfPlane,
    fun x t ↦ (hasDerivAt_halfPlaneReflect_fst hg t x).differentiableAt,
    fun t ↦ ?_, ?_, ?_⟩
  · by_cases ht : 0 ≤ t
    · exact (funext fun y ↦ halfPlaneReflect_of_nonneg g ht y) ▸ hg.differentiable_snd ht
    · rw [show (fun y ↦ halfPlaneReflect g t y) = fun y ↦ 2 * g 0 y - g (-t) y from
        funext fun y ↦ halfPlaneReflect_of_neg g (not_le.mp ht) y]
      exact ((hg.differentiable_snd le_rfl).const_mul 2).sub
        (hg.differentiable_snd (neg_nonneg.mpr (not_le.mp ht).le))
  · rw [hp1, ← continuousOn_univ]
    have hpair : Continuous (fun p : ℝ × ℝ ↦ (|p.1|, p.2)) :=
      (continuous_abs.comp continuous_fst).prodMk continuous_snd
    exact hg.continuousOn_partial1Within.comp hpair.continuousOn
      fun _ _ ↦ ⟨abs_nonneg _, trivial⟩
  · rw [hp2]; exact continuous_uncurry_halfPlaneReflect hg.continuousOn_partial2

theorem IsC12HalfPlane.isC12_halfPlaneReflect {g : ℝ → ℝ → ℝ} (hg : IsC12HalfPlane g) :
    IsC12 (halfPlaneReflect g) := by
  have hp2 : partial2 (halfPlaneReflect g) = halfPlaneReflect (partial2 g) := by
    ext t x; by_cases ht : 0 ≤ t
    · rw [halfPlaneReflect_of_nonneg _ ht, partial2_apply]
      rw [show (fun y ↦ halfPlaneReflect g t y) = fun y ↦ g t y from
        funext fun y ↦ halfPlaneReflect_of_nonneg g ht y]
      rfl
    · rw [halfPlaneReflect_of_neg _ (not_le.mp ht), partial2_apply]
      rw [show (fun y ↦ halfPlaneReflect g t y) = fun y ↦ 2 * g 0 y - g (-t) y from
        funext fun y ↦ halfPlaneReflect_of_neg g (not_le.mp ht) y]
      have hd0 := (hg.isC11HalfPlane.differentiable_snd le_rfl) x
      have hdm := (hg.isC11HalfPlane.differentiable_snd (neg_nonneg.mpr (not_le.mp ht).le)) x
      exact (((hd0.hasDerivAt).const_mul 2).sub hdm.hasDerivAt).deriv
  have hp2_diff : ∀ t : ℝ, Differentiable ℝ (fun x ↦ partial2 (halfPlaneReflect g) t x) := by
    intro t; rw [hp2]; by_cases ht : 0 ≤ t
    · exact (funext fun y ↦ halfPlaneReflect_of_nonneg (partial2 g) ht y) ▸
        hg.differentiable_partial2 ht
    · rw [show (fun y ↦ halfPlaneReflect (partial2 g) t y) =
          fun y ↦ 2 * partial2 g 0 y - partial2 g (-t) y from
        funext fun y ↦ halfPlaneReflect_of_neg (partial2 g) (not_le.mp ht) y]
      exact ((hg.differentiable_partial2 le_rfl).const_mul 2).sub
        (hg.differentiable_partial2 (neg_nonneg.mpr (not_le.mp ht).le))
  have hp22 : partial22 (halfPlaneReflect g) = halfPlaneReflect (partial22 g) := by
    ext t x; by_cases ht : 0 ≤ t
    · rw [halfPlaneReflect_of_nonneg _ ht, partial22_apply]
      rw [show (fun y ↦ deriv (fun z ↦ halfPlaneReflect g t z) y) =
        fun y ↦ partial2 g t y from funext fun y ↦ by
          rw [← partial2_apply, hp2, halfPlaneReflect_of_nonneg _ ht]]
      rfl
    · rw [halfPlaneReflect_of_neg _ (not_le.mp ht), partial22_apply]
      rw [show (fun y ↦ deriv (fun z ↦ halfPlaneReflect g t z) y) =
        fun y ↦ 2 * partial2 g 0 y - partial2 g (-t) y from funext fun y ↦ by
          rw [← partial2_apply, hp2, halfPlaneReflect_of_neg _ (not_le.mp ht)]]
      have hd0 := (hg.differentiable_partial2 le_rfl) x
      have hdm := (hg.differentiable_partial2 (neg_nonneg.mpr (not_le.mp ht).le)) x
      exact (((hd0.hasDerivAt).const_mul 2).sub hdm.hasDerivAt).deriv
  refine ⟨hg.isC11HalfPlane.isC11_halfPlaneReflect, hp2_diff, ?_⟩
  rw [hp22]; exact continuous_uncurry_halfPlaneReflect hg.continuousOn_partial22

end Regularity

/-! ### 2. Algebraic, Calculus, and Translation Closure for `IsC11` and `IsC12` -/

section CalculusClosure

theorem partial1_const (c t x : ℝ) : partial1 (fun _ _ ↦ c) t x = 0 := by simp
theorem partial2_const (c t x : ℝ) : partial2 (fun _ _ ↦ c) t x = 0 := by simp
theorem partial22_const (c t x : ℝ) : partial22 (fun _ _ ↦ c) t x = 0 := by simp

theorem partial1_add {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ} (h₁ : DifferentiableAt ℝ (fun s ↦ g₁ s x) t)
    (h₂ : DifferentiableAt ℝ (fun s ↦ g₂ s x) t) :
    partial1 (fun s y ↦ g₁ s y + g₂ s y) t x = partial1 g₁ t x + partial1 g₂ t x :=
  deriv_fun_add h₁ h₂
theorem partial2_add {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ} (h₁ : DifferentiableAt ℝ (fun y ↦ g₁ t y) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ g₂ t y) x) :
    partial2 (fun s y ↦ g₁ s y + g₂ s y) t x = partial2 g₁ t x + partial2 g₂ t x :=
  deriv_fun_add h₁ h₂
theorem partial22_add {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (h₁ : Differentiable ℝ (fun y ↦ g₁ t y)) (h₂ : Differentiable ℝ (fun y ↦ g₂ t y))
    (h₁' : DifferentiableAt ℝ (fun y ↦ partial2 g₁ t y) x)
    (h₂' : DifferentiableAt ℝ (fun y ↦ partial2 g₂ t y) x) :
    partial22 (fun s y ↦ g₁ s y + g₂ s y) t x = partial22 g₁ t x + partial22 g₂ t x := by
  have hf : (fun y ↦ partial2 (fun s z ↦ g₁ s z + g₂ s z) t y) =
      fun y ↦ partial2 g₁ t y + partial2 g₂ t y := funext fun y ↦ partial2_add (h₁ y) (h₂ y)
  rw [partial22_eq_partial2, partial2_apply, hf]; exact deriv_fun_add h₁' h₂'

theorem partial1_neg (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial1 (fun s y ↦ -g s y) t x = -partial1 g t x := deriv.fun_neg
theorem partial2_neg (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial2 (fun s y ↦ -g s y) t x = -partial2 g t x := deriv.fun_neg
theorem partial22_neg (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial22 (fun s y ↦ -g s y) t x = -partial22 g t x := by
  have hf : (fun y ↦ partial2 (fun s z ↦ -g s z) t y) = fun y ↦ -partial2 g t y :=
    funext fun y ↦ partial2_neg g t y
  rw [partial22_eq_partial2, partial2_apply, hf]; exact deriv.fun_neg

theorem partial1_sub {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ} (h₁ : DifferentiableAt ℝ (fun s ↦ g₁ s x) t)
    (h₂ : DifferentiableAt ℝ (fun s ↦ g₂ s x) t) :
    partial1 (fun s y ↦ g₁ s y - g₂ s y) t x = partial1 g₁ t x - partial1 g₂ t x :=
  deriv_fun_sub h₁ h₂
theorem partial2_sub {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ} (h₁ : DifferentiableAt ℝ (fun y ↦ g₁ t y) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ g₂ t y) x) :
    partial2 (fun s y ↦ g₁ s y - g₂ s y) t x = partial2 g₁ t x - partial2 g₂ t x :=
  deriv_fun_sub h₁ h₂
theorem partial22_sub {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (h₁ : Differentiable ℝ (fun y ↦ g₁ t y)) (h₂ : Differentiable ℝ (fun y ↦ g₂ t y))
    (h₁' : DifferentiableAt ℝ (fun y ↦ partial2 g₁ t y) x)
    (h₂' : DifferentiableAt ℝ (fun y ↦ partial2 g₂ t y) x) :
    partial22 (fun s y ↦ g₁ s y - g₂ s y) t x = partial22 g₁ t x - partial22 g₂ t x := by
  have hf : (fun y ↦ partial2 (fun s z ↦ g₁ s z - g₂ s z) t y) =
      fun y ↦ partial2 g₁ t y - partial2 g₂ t y := funext fun y ↦ partial2_sub (h₁ y) (h₂ y)
  rw [partial22_eq_partial2, partial2_apply, hf]; exact deriv_fun_sub h₁' h₂'

theorem partial1_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial1 (fun s y ↦ c * g s y) t x = c * partial1 g t x := deriv_const_mul_field c
theorem partial2_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial2 (fun s y ↦ c * g s y) t x = c * partial2 g t x := deriv_const_mul_field c
theorem partial22_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    partial22 (fun s y ↦ c * g s y) t x = c * partial22 g t x := by
  simp only [partial22_eq_partial2, partial2_apply, deriv_const_mul_field']

theorem partial1_mul {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ} (h₁ : DifferentiableAt ℝ (fun s ↦ g₁ s x) t)
    (h₂ : DifferentiableAt ℝ (fun s ↦ g₂ s x) t) :
    partial1 (fun s y ↦ g₁ s y * g₂ s y) t x =
      partial1 g₁ t x * g₂ t x + g₁ t x * partial1 g₂ t x := deriv_fun_mul h₁ h₂
theorem partial2_mul {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ} (h₁ : DifferentiableAt ℝ (fun y ↦ g₁ t y) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ g₂ t y) x) :
    partial2 (fun s y ↦ g₁ s y * g₂ s y) t x =
      partial2 g₁ t x * g₂ t x + g₁ t x * partial2 g₂ t x := deriv_fun_mul h₁ h₂
theorem partial22_mul {g₁ g₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (h₁ : Differentiable ℝ (fun y ↦ g₁ t y)) (h₂ : Differentiable ℝ (fun y ↦ g₂ t y))
    (h₁' : DifferentiableAt ℝ (fun y ↦ partial2 g₁ t y) x)
    (h₂' : DifferentiableAt ℝ (fun y ↦ partial2 g₂ t y) x) :
    partial22 (fun s y ↦ g₁ s y * g₂ s y) t x =
      partial22 g₁ t x * g₂ t x + 2 * (partial2 g₁ t x * partial2 g₂ t x) +
        g₁ t x * partial22 g₂ t x := by
  have hf : (fun y ↦ partial2 (fun s z ↦ g₁ s z * g₂ s z) t y) =
      fun y ↦ partial2 g₁ t y * g₂ t y + g₁ t y * partial2 g₂ t y :=
    funext fun y ↦ partial2_mul (h₁ y) (h₂ y)
  have hd : HasDerivAt (fun y ↦ partial2 g₁ t y * g₂ t y + g₁ t y * partial2 g₂ t y)
      ((partial22 g₁ t x * g₂ t x + partial2 g₁ t x * partial2 g₂ t x) +
        (partial2 g₁ t x * partial2 g₂ t x + g₁ t x * partial22 g₂ t x)) x :=
    (h₁'.hasDerivAt.mul (h₂ x).hasDerivAt).add ((h₁ x).hasDerivAt.mul h₂'.hasDerivAt)
  rw [partial22_eq_partial2, partial2_apply, hf, hd.deriv]; ring

theorem partial1_shift_fst (g : ℝ → ℝ → ℝ) (r t x : ℝ) :
    partial1 (fun s y ↦ g (r + s) y) t x = partial1 g (r + t) x :=
  deriv_comp_const_add (fun s ↦ g s x) r t
theorem partial2_shift_fst (g : ℝ → ℝ → ℝ) (r t x : ℝ) :
    partial2 (fun s y ↦ g (r + s) y) t x = partial2 g (r + t) x := by rfl
theorem partial22_shift_fst (g : ℝ → ℝ → ℝ) (r t x : ℝ) :
    partial22 (fun s y ↦ g (r + s) y) t x = partial22 g (r + t) x := by rfl

private lemma continuous_uncurry_eq {f : ℝ → ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (heq : ∀ t x, f t x = h (t, x)) (hc : Continuous h) : Continuous (Function.uncurry f) :=
  (funext fun ⟨t, x⟩ ↦ heq t x : Function.uncurry f = h) ▸ hc

private lemma differentiable_eq {f g : ℝ → ℝ} (heq : ∀ x, f x = g x) (hg : Differentiable ℝ g) :
    Differentiable ℝ f :=
  (funext heq : f = g) ▸ hg

theorem IsC11.const (c : ℝ) : IsC11 (fun _ _ ↦ c) :=
  ⟨continuous_const, fun _ ↦ differentiable_const _, fun _ ↦ differentiable_const _,
    continuous_uncurry_eq (partial1_const c) continuous_const,
    continuous_uncurry_eq (partial2_const c) continuous_const⟩

theorem IsC11.add {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC11 g₁) (h₂ : IsC11 g₂) :
    IsC11 (fun t x ↦ g₁ t x + g₂ t x) :=
  ⟨h₁.isC00.add h₂.isC00, fun x ↦ (h₁.differentiable_fst x).add (h₂.differentiable_fst x),
    fun t ↦ (h₁.differentiable_snd t).add (h₂.differentiable_snd t),
    continuous_uncurry_eq (fun t x ↦ partial1_add (h₁.differentiable_fst x t)
      (h₂.differentiable_fst x t)) (h₁.continuous_partial1.add h₂.continuous_partial1),
    continuous_uncurry_eq (fun t x ↦ partial2_add (h₁.differentiable_snd t x)
      (h₂.differentiable_snd t x)) (h₁.continuous_partial2.add h₂.continuous_partial2)⟩

theorem IsC11.neg {g : ℝ → ℝ → ℝ} (hg : IsC11 g) : IsC11 (fun t x ↦ -g t x) :=
  ⟨hg.isC00.neg, fun x ↦ (hg.differentiable_fst x).neg, fun t ↦ (hg.differentiable_snd t).neg,
    continuous_uncurry_eq (partial1_neg g) hg.continuous_partial1.neg,
    continuous_uncurry_eq (partial2_neg g) hg.continuous_partial2.neg⟩

theorem IsC11.sub {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC11 g₁) (h₂ : IsC11 g₂) :
    IsC11 (fun t x ↦ g₁ t x - g₂ t x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsC11.const_mul {g : ℝ → ℝ → ℝ} (hg : IsC11 g) (c : ℝ) : IsC11 (fun t x ↦ c * g t x) :=
  ⟨hg.isC00.const_mul c, fun x ↦ (hg.differentiable_fst x).const_mul c,
    fun t ↦ (hg.differentiable_snd t).const_mul c,
    continuous_uncurry_eq (partial1_const_mul c g) (continuous_const.mul hg.continuous_partial1),
    continuous_uncurry_eq (partial2_const_mul c g) (continuous_const.mul hg.continuous_partial2)⟩

theorem IsC11.mul {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC11 g₁) (h₂ : IsC11 g₂) :
    IsC11 (fun t x ↦ g₁ t x * g₂ t x) :=
  ⟨h₁.isC00.mul h₂.isC00, fun x ↦ (h₁.differentiable_fst x).mul (h₂.differentiable_fst x),
    fun t ↦ (h₁.differentiable_snd t).mul (h₂.differentiable_snd t),
    continuous_uncurry_eq
      (fun t x ↦ partial1_mul (h₁.differentiable_fst x t) (h₂.differentiable_fst x t))
      ((h₁.continuous_partial1.mul h₂.isC00).add (h₁.isC00.mul h₂.continuous_partial1)),
    continuous_uncurry_eq
      (fun t x ↦ partial2_mul (h₁.differentiable_snd t x) (h₂.differentiable_snd t x))
      ((h₁.continuous_partial2.mul h₂.isC00).add (h₁.isC00.mul h₂.continuous_partial2))⟩

theorem IsC11.shift_fst {g : ℝ → ℝ → ℝ} (hg : IsC11 g) (r : ℝ) :
    IsC11 (fun t x ↦ g (r + t) x) :=
  let hs : Continuous (fun p : ℝ × ℝ ↦ (r + p.1, p.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  ⟨hg.isC00.shift_fst r,
    fun x ↦ (hg.differentiable_fst x).comp ((differentiable_const r).add differentiable_id),
    fun t ↦ hg.differentiable_snd (r + t),
    continuous_uncurry_eq (partial1_shift_fst g r) (hg.continuous_partial1.comp hs),
    hg.continuous_partial2.comp hs⟩

private lemma contDiff_hasDerivAt_fst {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (t x : ℝ) :
    HasDerivAt (fun s ↦ g s x) (fderiv ℝ (Function.uncurry g) (t, x) (1, 0)) t := by
  have hd := (hg.differentiable one_ne_zero (t, x)).hasFDerivAt
  have hl : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  simpa [Function.comp_def] using (hd.comp t hl).hasDerivAt

private lemma contDiff_hasDerivAt_snd {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (t x : ℝ) :
    HasDerivAt (fun y ↦ g t y) (fderiv ℝ (Function.uncurry g) (t, x) (0, 1)) x := by
  have hd := (hg.differentiable one_ne_zero (t, x)).hasFDerivAt
  have hl : HasFDerivAt (fun y : ℝ ↦ (t, y))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  simpa [Function.comp_def] using (hd.comp x hl).hasDerivAt

/-- Every `ContDiff ℝ 1` function on `ℝ × ℝ` belongs to `IsC11`. -/
theorem IsC11.of_contDiff {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) : IsC11 g :=
  ⟨hg.continuous, fun x t ↦ (contDiff_hasDerivAt_fst hg t x).differentiableAt,
    fun t x ↦ (contDiff_hasDerivAt_snd hg t x).differentiableAt,
    continuous_uncurry_eq (h := fun p ↦ fderiv ℝ (Function.uncurry g) p (1, 0))
      (fun t x ↦ (contDiff_hasDerivAt_fst hg t x).deriv)
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const),
    continuous_uncurry_eq (h := fun p ↦ fderiv ℝ (Function.uncurry g) p (0, 1))
      (fun t x ↦ (contDiff_hasDerivAt_snd hg t x).deriv)
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)⟩

theorem IsC12.const (c : ℝ) : IsC12 (fun _ _ ↦ c) :=
  ⟨IsC11.const c, fun _ ↦ by simp [partial2_apply],
    continuous_uncurry_eq (partial22_const c) continuous_const⟩

theorem IsC12.add {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC12 g₁) (h₂ : IsC12 g₂) :
    IsC12 (fun t x ↦ g₁ t x + g₂ t x) :=
  ⟨h₁.isC11.add h₂.isC11,
    fun t ↦ differentiable_eq
      (fun x ↦ partial2_add (h₁.isC11.differentiable_snd t x) (h₂.isC11.differentiable_snd t x))
      ((h₁.differentiable_partial2 t).add (h₂.differentiable_partial2 t)),
    continuous_uncurry_eq (fun t x ↦ partial22_add (h₁.isC11.differentiable_snd t)
      (h₂.isC11.differentiable_snd t) (h₁.differentiable_partial2 t x)
      (h₂.differentiable_partial2 t x)) (h₁.continuous_partial22.add h₂.continuous_partial22)⟩

theorem IsC12.neg {g : ℝ → ℝ → ℝ} (hg : IsC12 g) : IsC12 (fun t x ↦ -g t x) :=
  ⟨hg.isC11.neg, fun t ↦ differentiable_eq (partial2_neg g t) (hg.differentiable_partial2 t).neg,
    continuous_uncurry_eq (partial22_neg g) hg.continuous_partial22.neg⟩

theorem IsC12.sub {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC12 g₁) (h₂ : IsC12 g₂) :
    IsC12 (fun t x ↦ g₁ t x - g₂ t x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsC12.const_mul {g : ℝ → ℝ → ℝ} (hg : IsC12 g) (c : ℝ) : IsC12 (fun t x ↦ c * g t x) :=
  ⟨hg.isC11.const_mul c,
    fun t ↦ differentiable_eq (partial2_const_mul c g t)
      ((hg.differentiable_partial2 t).const_mul c),
    continuous_uncurry_eq (partial22_const_mul c g) (continuous_const.mul hg.continuous_partial22)⟩

theorem IsC12.mul {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : IsC12 g₁) (h₂ : IsC12 g₂) :
    IsC12 (fun t x ↦ g₁ t x * g₂ t x) :=
  ⟨h₁.isC11.mul h₂.isC11,
    fun t ↦ differentiable_eq
      (fun x ↦ partial2_mul (h₁.isC11.differentiable_snd t x) (h₂.isC11.differentiable_snd t x))
      (((h₁.differentiable_partial2 t).mul (h₂.isC11.differentiable_snd t)).add
        ((h₁.isC11.differentiable_snd t).mul (h₂.differentiable_partial2 t))),
    continuous_uncurry_eq (fun t x ↦ partial22_mul (h₁.isC11.differentiable_snd t)
      (h₂.isC11.differentiable_snd t) (h₁.differentiable_partial2 t x)
      (h₂.differentiable_partial2 t x)) (((h₁.continuous_partial22.mul h₂.isC00).add
      (continuous_const.mul (h₁.isC11.continuous_partial2.mul h₂.isC11.continuous_partial2))).add
      (h₁.isC00.mul h₂.continuous_partial22))⟩

/-- Every `ContDiff ℝ 2` function on `ℝ × ℝ` belongs to `IsC12`. -/
theorem IsC12.of_contDiff {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g)) : IsC12 g := by
  have hg1 : ContDiff ℝ 1 (Function.uncurry g) := hg.of_le one_le_two
  have hp2_cd : ContDiff ℝ 1 (Function.uncurry (partial2 g)) := by
    rw [(funext fun ⟨t, x⟩ ↦ (contDiff_hasDerivAt_snd hg1 t x).deriv :
      Function.uncurry (partial2 g) = fun p ↦ fderiv ℝ (Function.uncurry g) p (0, 1))]
    exact (hg.contDiff_fderiv_apply (m := 1) le_rfl).comp (contDiff_id.prodMk contDiff_const)
  have hp2_c11 : IsC11 (partial2 g) := IsC11.of_contDiff hp2_cd
  exact ⟨IsC11.of_contDiff hg1, hp2_c11.differentiable_snd, hp2_c11.continuous_partial2⟩

/-- Multiplying an `IsC12` function by a separable `ContDiff ℝ 2` product `φ t * ψ x` preserves
`IsC12`. -/
theorem IsC12.sep_mul {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (hf : IsC12 f) :
    IsC12 (fun t x ↦ φ t * ψ x * f t x) := by
  have hsep : ContDiff ℝ 2 (Function.uncurry fun t x ↦ φ t * ψ x) :=
    (hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  exact (IsC12.of_contDiff hsep).mul hf

theorem IsC12.shift_fst {g : ℝ → ℝ → ℝ} (hg : IsC12 g) (r : ℝ) :
    IsC12 (fun t x ↦ g (r + t) x) :=
  ⟨hg.isC11.shift_fst r, fun t ↦ hg.differentiable_partial2 (r + t),
    hg.continuous_partial22.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)⟩

end CalculusClosure

/-! ### 3. Linear Growth, Half-Plane Local Lipschitz, and Second-Entry Lipschitz Classes -/

section GrowthAndLipschitz

/-- Linear growth of `g : ℝ → ℝ → ℝ` on `t ≥ 0, x ∈ ℝ`:
`∃ E > 0, ∀ t ≥ 0, ∀ x, |g t x| ≤ E * (1 + t + |x|)`. -/
@[expose] def HasLinearGrowth (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ E : ℝ, 0 < E ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |g t x| ≤ E * (1 + t + |x|)
@[grind =]
theorem hasLinearGrowth_iff (g : ℝ → ℝ → ℝ) :
    HasLinearGrowth g ↔
      ∃ E : ℝ, 0 < E ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |g t x| ≤ E * (1 + t + |x|) := Iff.rfl

theorem HasLinearGrowth.of_bounded {g : ℝ → ℝ → ℝ} {B : ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |g t x| ≤ B) : HasLinearGrowth g :=
  ⟨max B 0 + 1, by positivity, fun t ht x ↦
    ((hg t ht x).trans (by linarith [le_max_left B 0])).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg x]))⟩
theorem HasLinearGrowth.const (c : ℝ) : HasLinearGrowth (fun _ _ ↦ c) :=
  HasLinearGrowth.of_bounded (B := |c|) fun _ _ _ ↦ le_rfl
theorem HasLinearGrowth.add {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : HasLinearGrowth g₁) (h₂ : HasLinearGrowth g₂) :
    HasLinearGrowth (fun t x ↦ g₁ t x + g₂ t x) := by
  obtain ⟨E₁, hE₁, hg₁⟩ := h₁; obtain ⟨E₂, hE₂, hg₂⟩ := h₂
  exact ⟨E₁ + E₂, add_pos hE₁ hE₂, fun t ht x ↦
    (abs_add_le _ _).trans (by linarith [hg₁ t ht x, hg₂ t ht x])⟩
theorem HasLinearGrowth.neg {g : ℝ → ℝ → ℝ} (hg : HasLinearGrowth g) :
    HasLinearGrowth (fun t x ↦ -g t x) :=
  let ⟨E, hE, hb⟩ := hg; ⟨E, hE, fun t ht x ↦ by simpa only [abs_neg] using hb t ht x⟩
theorem HasLinearGrowth.sub {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : HasLinearGrowth g₁) (h₂ : HasLinearGrowth g₂) :
    HasLinearGrowth (fun t x ↦ g₁ t x - g₂ t x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem HasLinearGrowth.const_mul {g : ℝ → ℝ → ℝ} (hg : HasLinearGrowth g) (c : ℝ) :
    HasLinearGrowth (fun t x ↦ c * g t x) := by
  obtain ⟨E, hE, hb⟩ := hg
  refine ⟨(|c| + 1) * E, by positivity, fun t ht x ↦ ?_⟩
  have h1 : 0 ≤ 1 + t + |x| := by linarith [abs_nonneg x]
  rw [abs_mul]; nlinarith [hb t ht x, abs_nonneg c]
theorem HasLinearGrowth.mul_bounded {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : HasLinearGrowth g₁) {B : ℝ}
    (h₂ : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |g₂ t x| ≤ B) :
    HasLinearGrowth (fun t x ↦ g₁ t x * g₂ t x) := by
  obtain ⟨E, hE, hg₁⟩ := h₁
  refine ⟨E * (max B 0 + 1), by positivity, fun t ht x ↦ ?_⟩
  have hB : |g₂ t x| ≤ max B 0 + 1 := (h₂ t ht x).trans (by linarith [le_max_left B 0])
  have h1 : 0 ≤ 1 + t + |x| := by linarith [abs_nonneg x]
  rw [abs_mul]
  exact (mul_le_mul (hg₁ t ht x) hB (abs_nonneg _) (mul_nonneg hE.le h1)).trans_eq (by ring)
theorem HasLinearGrowth.bounded_mul {g₁ g₂ : ℝ → ℝ → ℝ} {B : ℝ}
    (h₁ : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |g₁ t x| ≤ B) (h₂ : HasLinearGrowth g₂) :
    HasLinearGrowth (fun t x ↦ g₁ t x * g₂ t x) := by
  simpa only [mul_comm] using h₂.mul_bounded h₁
theorem HasLinearGrowth.div_of_pos_bound {g f : ℝ → ℝ → ℝ} (hg : HasLinearGrowth g) {v : ℝ}
    (hv : 0 < v) (hf : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, v ≤ |f t x|) :
    HasLinearGrowth (fun t x ↦ g t x / f t x) := by
  simpa only [div_eq_mul_inv] using
    hg.mul_bounded (B := v⁻¹) fun t ht x ↦ by rw [abs_inv]; exact inv_anti₀ hv (hf t ht x)
theorem HasLinearGrowth.comp_snd {g f : ℝ → ℝ → ℝ}
    (hg : HasLinearGrowth g) (hf : HasLinearGrowth f) :
    HasLinearGrowth (fun t x ↦ g t (f t x)) := by
  obtain ⟨E₁, hE₁, hg₁⟩ := hg; obtain ⟨E₂, _, hf₂⟩ := hf
  refine ⟨E₁ * (1 + E₂), by positivity, fun t ht x ↦ ?_⟩
  have hx : 0 ≤ |x| := abs_nonneg x
  calc |g t (f t x)| ≤ E₁ * (1 + t + |f t x|) := hg₁ t ht (f t x)
    _ ≤ (E₁ * (1 + E₂)) * (1 + t + |x|) := by nlinarith [hf₂ t ht x]

/-- Local Lipschitz continuity of `g : ℝ → ℝ → ℝ` on compact subsets of `[0, ∞) × ℝ` with respect to
the `ℓ¹` product metric `|t₁ - t₂| + |x₁ - x₂|`. -/
@[expose] def IsLocallyLipschitzHalfPlane (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ →
    ∃ M : ℝ, 0 < M ∧ ∀ p₁ ∈ K, ∀ p₂ ∈ K,
      |g p₁.1 p₁.2 - g p₂.1 p₂.2| ≤ M * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|)
@[grind =]
theorem isLocallyLipschitzHalfPlane_iff (g : ℝ → ℝ → ℝ) :
    IsLocallyLipschitzHalfPlane g ↔
      ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ →
        ∃ M : ℝ, 0 < M ∧ ∀ p₁ ∈ K, ∀ p₂ ∈ K,
          |g p₁.1 p₁.2 - g p₂.1 p₂.2| ≤ M * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|) := Iff.rfl

theorem IsLocallyLipschitzHalfPlane.const (c : ℝ) : IsLocallyLipschitzHalfPlane (fun _ _ ↦ c) :=
  fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp only [sub_self, abs_zero, one_mul]; positivity⟩

theorem IsLocallyLipschitzHalfPlane.continuousOn {g : ℝ → ℝ → ℝ}
    (hg : IsLocallyLipschitzHalfPlane g) :
    ContinuousOn (Function.uncurry g) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  intro p hp
  let K : Set (ℝ × ℝ) := Set.Icc 0 (p.1 + 1) ×ˢ Set.Icc (p.2 - 1) (p.2 + 1)
  obtain ⟨M, hM, hLip⟩ := hg K (isCompact_Icc.prod isCompact_Icc) fun q hq ↦ ⟨hq.1.1, trivial⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (3 * M)), by positivity, fun q hq hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hq1 : |q.1 - p.1| < min 1 (ε / (3 * M)) := by
    simpa only [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hdist
  have hq2 : |q.2 - p.2| < min 1 (ε / (3 * M)) := by
    simpa only [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hdist
  have hqK : q ∈ K :=
    ⟨⟨hq.1, by linarith [(abs_le.mp (hq1.le.trans (min_le_left _ _))).2]⟩,
      ⟨by linarith [(abs_le.mp (hq2.le.trans (min_le_left _ _))).1],
        by linarith [(abs_le.mp (hq2.le.trans (min_le_left _ _))).2]⟩⟩
  have hsum : |q.1 - p.1| + |q.2 - p.2| < 2 * (ε / (3 * M)) := by
    linarith [lt_of_lt_of_le hq1 (min_le_right _ _), lt_of_lt_of_le hq2 (min_le_right _ _)]
  rw [Real.dist_eq]
  calc |g q.1 q.2 - g p.1 p.2| ≤ M * (|q.1 - p.1| + |q.2 - p.2|) :=
        hLip q hqK p ⟨⟨hp.1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    _ < M * (2 * (ε / (3 * M))) := mul_lt_mul_of_pos_left hsum hM
    _ < ε := by rw [show M * (2 * (ε / (3 * M))) = 2 / 3 * ε by field_simp]; linarith

theorem IsLocallyLipschitzHalfPlane.add {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : IsLocallyLipschitzHalfPlane g₁) (h₂ : IsLocallyLipschitzHalfPlane g₂) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ g₁ t x + g₂ t x) := by
  intro K hK hK_sub
  obtain ⟨M₁, hM₁, hg₁⟩ := h₁ K hK hK_sub; obtain ⟨M₂, hM₂, hg₂⟩ := h₂ K hK hK_sub
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [show (g₁ p₁.1 p₁.2 + g₂ p₁.1 p₁.2) - (g₁ p₂.1 p₂.2 + g₂ p₂.1 p₂.2) =
    (g₁ p₁.1 p₁.2 - g₁ p₂.1 p₂.2) + (g₂ p₁.1 p₁.2 - g₂ p₂.1 p₂.2) by ring]
  exact (abs_add_le _ _).trans (by linarith [hg₁ p₁ hp₁ p₂ hp₂, hg₂ p₁ hp₁ p₂ hp₂])
theorem IsLocallyLipschitzHalfPlane.neg {g : ℝ → ℝ → ℝ} (hg : IsLocallyLipschitzHalfPlane g) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ -g t x) := by
  intro K hK hK_sub; obtain ⟨M, hM, hLip⟩ := hg K hK hK_sub
  refine ⟨M, hM, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [show -g p₁.1 p₁.2 - -g p₂.1 p₂.2 = -(g p₁.1 p₁.2 - g p₂.1 p₂.2) by ring, abs_neg]
  exact hLip p₁ hp₁ p₂ hp₂
theorem IsLocallyLipschitzHalfPlane.sub {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : IsLocallyLipschitzHalfPlane g₁) (h₂ : IsLocallyLipschitzHalfPlane g₂) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ g₁ t x - g₂ t x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem IsLocallyLipschitzHalfPlane.const_mul {g : ℝ → ℝ → ℝ}
    (hg : IsLocallyLipschitzHalfPlane g) (c : ℝ) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ c * g t x) := by
  intro K hK hK_sub; obtain ⟨M, hM, hLip⟩ := hg K hK hK_sub
  refine ⟨(|c| + 1) * M, by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hd : 0 ≤ |p₁.1 - p₂.1| + |p₁.2 - p₂.2| := by positivity
  rw [← mul_sub, abs_mul]; nlinarith [hLip p₁ hp₁ p₂ hp₂, abs_nonneg c]

theorem IsLocallyLipschitzHalfPlane.mul {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : IsLocallyLipschitzHalfPlane g₁) (h₂ : IsLocallyLipschitzHalfPlane g₂) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ g₁ t x * g₂ t x) := by
  intro K hK hK_sub
  obtain ⟨M₁, _, hg₁⟩ := h₁ K hK hK_sub; obtain ⟨M₂, _, hg₂⟩ := h₂ K hK hK_sub
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (h₁.continuousOn.mono hK_sub)
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (h₂.continuousOn.mono hK_sub)
  let C₁ : ℝ := max B₁ 0 + 1; let C₂ : ℝ := max B₂ 0 + 1
  refine ⟨M₁ * C₂ + C₁ * M₂, by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hb₁ : |g₁ p₂.1 p₂.2| ≤ C₁ := by
    have h := hB₁ p₂ hp₂; rw [Real.norm_eq_abs] at h; change |g₁ p₂.1 p₂.2| ≤ B₁ at h
    linarith [le_max_left B₁ 0]
  have hb₂ : |g₂ p₁.1 p₁.2| ≤ C₂ := by
    have h := hB₂ p₁ hp₁; rw [Real.norm_eq_abs] at h; change |g₂ p₁.1 p₁.2| ≤ B₂ at h
    linarith [le_max_left B₂ 0]
  calc |g₁ p₁.1 p₁.2 * g₂ p₁.1 p₁.2 - g₁ p₂.1 p₂.2 * g₂ p₂.1 p₂.2|
      = |(g₁ p₁.1 p₁.2 - g₁ p₂.1 p₂.2) * g₂ p₁.1 p₁.2 +
          g₁ p₂.1 p₂.2 * (g₂ p₁.1 p₁.2 - g₂ p₂.1 p₂.2)| := by ring_nf
    _ ≤ |g₁ p₁.1 p₁.2 - g₁ p₂.1 p₂.2| * |g₂ p₁.1 p₁.2| +
          |g₁ p₂.1 p₂.2| * |g₂ p₁.1 p₁.2 - g₂ p₂.1 p₂.2| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ (M₁ * C₂ + C₁ * M₂) * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|) := by
      have d1 := mul_le_mul (hg₁ p₁ hp₁ p₂ hp₂) hb₂ (abs_nonneg _) (by positivity)
      have d2 := mul_le_mul hb₁ (hg₂ p₁ hp₁ p₂ hp₂) (abs_nonneg _) (by positivity)
      linarith

theorem IsLocallyLipschitzHalfPlane.inv_of_pos_bound {f : ℝ → ℝ → ℝ}
    (hf : IsLocallyLipschitzHalfPlane f) {v : ℝ} (hv : 0 < v)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, v ≤ |f t x|) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ (f t x)⁻¹) := by
  intro K hK hK_sub; obtain ⟨M, _, hLip⟩ := hf K hK hK_sub
  refine ⟨M / v ^ 2, by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hv₁ : v ≤ |f p₁.1 p₁.2| := hbound p₁.1 (hK_sub hp₁).1 p₁.2
  have hv₂ : v ≤ |f p₂.1 p₂.2| := hbound p₂.1 (hK_sub hp₂).1 p₂.2
  have hne₁ : f p₁.1 p₁.2 ≠ 0 := fun h ↦ by rw [h, abs_zero] at hv₁; linarith
  have hne₂ : f p₂.1 p₂.2 ≠ 0 := fun h ↦ by rw [h, abs_zero] at hv₂; linarith
  calc |(f p₁.1 p₁.2)⁻¹ - (f p₂.1 p₂.2)⁻¹|
      = |f p₁.1 p₁.2 - f p₂.1 p₂.2| / (|f p₁.1 p₁.2| * |f p₂.1 p₂.2|) := by
        rw [inv_sub_inv hne₁ hne₂, abs_div, abs_sub_comm, abs_mul]
    _ ≤ |f p₁.1 p₁.2 - f p₂.1 p₂.2| / v ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hv) (by nlinarith)
    _ ≤ (M / v ^ 2) * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|) :=
      (div_le_div_of_nonneg_right (hLip p₁ hp₁ p₂ hp₂) (sq_nonneg v)).trans_eq (by ring)

theorem IsLocallyLipschitzHalfPlane.div_of_pos_bound {g f : ℝ → ℝ → ℝ}
    (hg : IsLocallyLipschitzHalfPlane g) (hf : IsLocallyLipschitzHalfPlane f) {v : ℝ}
    (hv : 0 < v) (hbound : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, v ≤ |f t x|) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ g t x / f t x) := by
  simpa only [div_eq_mul_inv] using hg.mul (hf.inv_of_pos_bound hv hbound)

theorem IsLocallyLipschitzHalfPlane.comp_snd {g f : ℝ → ℝ → ℝ}
    (hg : IsLocallyLipschitzHalfPlane g) (hf : IsLocallyLipschitzHalfPlane f) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ g t (f t x)) := by
  intro K hK hK_sub; obtain ⟨Mf, _, hLip_f⟩ := hf K hK hK_sub
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, f p.1 p.2)
  have hK'_comp : IsCompact (φ '' K) :=
    hK.image_of_continuousOn (continuousOn_fst.prodMk (hf.continuousOn.mono hK_sub))
  have hK'_sub : φ '' K ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨(hK_sub hp).1, trivial⟩
  obtain ⟨Mg, hMg, hLip_g⟩ := hg (φ '' K) hK'_comp hK'_sub
  refine ⟨Mg * (1 + Mf), by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  calc |g p₁.1 (f p₁.1 p₁.2) - g p₂.1 (f p₂.1 p₂.2)|
      ≤ Mg * (|p₁.1 - p₂.1| + |f p₁.1 p₁.2 - f p₂.1 p₂.2|) :=
        hLip_g (φ p₁) ⟨p₁, hp₁, rfl⟩ (φ p₂) ⟨p₂, hp₂, rfl⟩
    _ ≤ (Mg * (1 + Mf)) * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|) := by
        nlinarith [hLip_f p₁ hp₁ p₂ hp₂, hMg.le, abs_nonneg (p₁.2 - p₂.2)]

/-- Uniform Lipschitz continuity of `g : ℝ → ℝ → ℝ` in its second entry with constant `M > 0`
across all `t ≥ 0`. -/
@[expose] def IsSecondEntryLipschitzWith (g : ℝ → ℝ → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ t : ℝ, 0 ≤ t → ∀ x₁ x₂ : ℝ, |g t x₁ - g t x₂| ≤ M * |x₁ - x₂|
@[grind =]
theorem isSecondEntryLipschitzWith_iff (g : ℝ → ℝ → ℝ) (M : ℝ) :
    IsSecondEntryLipschitzWith g M ↔
      0 < M ∧ ∀ t : ℝ, 0 ≤ t → ∀ x₁ x₂ : ℝ, |g t x₁ - g t x₂| ≤ M * |x₁ - x₂| := Iff.rfl

/-- Uniform Lipschitz continuity of `g : ℝ → ℝ → ℝ` in its second entry across `t ≥ 0`. -/
@[expose] def IsSecondEntryLipschitz (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, IsSecondEntryLipschitzWith g M
@[grind =]
theorem isSecondEntryLipschitz_iff (g : ℝ → ℝ → ℝ) :
    IsSecondEntryLipschitz g ↔ ∃ M : ℝ, IsSecondEntryLipschitzWith g M := Iff.rfl

theorem IsSecondEntryLipschitzWith.pos {g : ℝ → ℝ → ℝ} {M : ℝ}
    (hg : IsSecondEntryLipschitzWith g M) : 0 < M := hg.1
theorem IsSecondEntryLipschitzWith.isSecondEntryLipschitz {g : ℝ → ℝ → ℝ} {M : ℝ}
    (hg : IsSecondEntryLipschitzWith g M) : IsSecondEntryLipschitz g := ⟨M, hg⟩
theorem IsSecondEntryLipschitzWith.mono {g : ℝ → ℝ → ℝ} {M₁ M₂ : ℝ}
    (hg : IsSecondEntryLipschitzWith g M₁) (hM : M₁ ≤ M₂) :
    IsSecondEntryLipschitzWith g M₂ :=
  ⟨lt_of_lt_of_le hg.1 hM, fun t ht x₁ x₂ ↦
    (hg.2 t ht x₁ x₂).trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))⟩
theorem IsSecondEntryLipschitzWith.add {g₁ g₂ : ℝ → ℝ → ℝ} {M₁ M₂ : ℝ}
    (h₁ : IsSecondEntryLipschitzWith g₁ M₁) (h₂ : IsSecondEntryLipschitzWith g₂ M₂) :
    IsSecondEntryLipschitzWith (fun t x ↦ g₁ t x + g₂ t x) (M₁ + M₂) := by
  refine ⟨add_pos h₁.1 h₂.1, fun t ht x₁ x₂ ↦ ?_⟩
  rw [show (g₁ t x₁ + g₂ t x₁) - (g₁ t x₂ + g₂ t x₂) = (g₁ t x₁ - g₁ t x₂) + (g₂ t x₁ - g₂ t x₂)
    by ring]
  exact (abs_add_le _ _).trans (by linarith [h₁.2 t ht x₁ x₂, h₂.2 t ht x₁ x₂])
theorem IsSecondEntryLipschitzWith.neg {g : ℝ → ℝ → ℝ} {M : ℝ}
    (hg : IsSecondEntryLipschitzWith g M) : IsSecondEntryLipschitzWith (fun t x ↦ -g t x) M :=
  ⟨hg.1, fun t ht x₁ x₂ ↦ by
    rw [show -g t x₁ - -g t x₂ = -(g t x₁ - g t x₂) by ring, abs_neg]; exact hg.2 t ht x₁ x₂⟩
theorem IsSecondEntryLipschitzWith.sub {g₁ g₂ : ℝ → ℝ → ℝ} {M₁ M₂ : ℝ}
    (h₁ : IsSecondEntryLipschitzWith g₁ M₁) (h₂ : IsSecondEntryLipschitzWith g₂ M₂) :
    IsSecondEntryLipschitzWith (fun t x ↦ g₁ t x - g₂ t x) (M₁ + M₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem IsSecondEntryLipschitzWith.const_mul {g : ℝ → ℝ → ℝ} {M : ℝ}
    (hg : IsSecondEntryLipschitzWith g M) (c : ℝ) :
    IsSecondEntryLipschitzWith (fun t x ↦ c * g t x) ((|c| + 1) * M) := by
  refine ⟨mul_pos (by positivity) hg.1, fun t ht x₁ x₂ ↦ ?_⟩
  rw [← mul_sub, abs_mul]; nlinarith [hg.2 t ht x₁ x₂, hg.1.le, abs_nonneg c, abs_nonneg (x₁ - x₂)]
theorem IsSecondEntryLipschitzWith.const_mul_ne_zero {g : ℝ → ℝ → ℝ} {M c : ℝ}
    (hg : IsSecondEntryLipschitzWith g M) (hc : c ≠ 0) :
    IsSecondEntryLipschitzWith (fun t x ↦ c * g t x) (|c| * M) := by
  refine ⟨mul_pos (abs_pos.mpr hc) hg.1, fun t ht x₁ x₂ ↦ ?_⟩
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hg.2 t ht x₁ x₂) (abs_nonneg c)).trans_eq (by ring)
theorem IsSecondEntryLipschitzWith.comp_snd {g f : ℝ → ℝ → ℝ} {Mg Mf : ℝ}
    (hg : IsSecondEntryLipschitzWith g Mg) (hf : IsSecondEntryLipschitzWith f Mf) :
    IsSecondEntryLipschitzWith (fun t x ↦ g t (f t x)) (Mg * Mf) := by
  refine ⟨mul_pos hg.1 hf.1, fun t ht x₁ x₂ ↦ ?_⟩
  calc |g t (f t x₁) - g t (f t x₂)| ≤ Mg * |f t x₁ - f t x₂| := hg.2 t ht (f t x₁) (f t x₂)
    _ ≤ (Mg * Mf) * |x₁ - x₂| := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hf.2 t ht x₁ x₂) hg.1.le

theorem IsSecondEntryLipschitzWith.abs_partial2_le_of_differentiableAt {g : ℝ → ℝ → ℝ} {M : ℝ}
    (hg : IsSecondEntryLipschitzWith g M) {t x : ℝ} (ht : 0 ≤ t)
    (hd : DifferentiableAt ℝ (fun y ↦ g t y) x) : |partial2 g t x| ≤ M := by
  have hlip : LipschitzWith M.toNNReal (fun y ↦ g t y) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
    simpa only [Real.dist_eq, Real.coe_toNNReal M hg.1.le] using hg.2 t ht y₁ y₂
  simpa only [partial2_apply, Real.norm_eq_abs, Real.coe_toNNReal M hg.1.le] using
    hd.hasDerivAt.le_of_lipschitz hlip

theorem IsSecondEntryLipschitzWith.abs_partial2_le {g : ℝ → ℝ → ℝ} {M : ℝ}
    (hg : IsSecondEntryLipschitzWith g M) (hd : ∀ t, Differentiable ℝ (fun y ↦ g t y))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |partial2 g t x| ≤ M :=
  hg.abs_partial2_le_of_differentiableAt ht (hd t x)

theorem IsSecondEntryLipschitz.add {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSecondEntryLipschitz g₁) (h₂ : IsSecondEntryLipschitz g₂) :
    IsSecondEntryLipschitz (fun t x ↦ g₁ t x + g₂ t x) :=
  let ⟨_, hM₁⟩ := h₁; let ⟨_, hM₂⟩ := h₂; ⟨_, hM₁.add hM₂⟩
theorem IsSecondEntryLipschitz.neg {g : ℝ → ℝ → ℝ} (hg : IsSecondEntryLipschitz g) :
    IsSecondEntryLipschitz (fun t x ↦ -g t x) :=
  let ⟨_, hM⟩ := hg; ⟨_, hM.neg⟩
theorem IsSecondEntryLipschitz.sub {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSecondEntryLipschitz g₁) (h₂ : IsSecondEntryLipschitz g₂) :
    IsSecondEntryLipschitz (fun t x ↦ g₁ t x - g₂ t x) :=
  let ⟨_, hM₁⟩ := h₁; let ⟨_, hM₂⟩ := h₂; ⟨_, hM₁.sub hM₂⟩
theorem IsSecondEntryLipschitz.const_mul {g : ℝ → ℝ → ℝ} (hg : IsSecondEntryLipschitz g) (c : ℝ) :
    IsSecondEntryLipschitz (fun t x ↦ c * g t x) :=
  let ⟨_, hM⟩ := hg; ⟨_, hM.const_mul c⟩
theorem IsSecondEntryLipschitz.comp_snd {g f : ℝ → ℝ → ℝ}
    (hg : IsSecondEntryLipschitz g) (hf : IsSecondEntryLipschitz f) :
    IsSecondEntryLipschitz (fun t x ↦ g t (f t x)) :=
  let ⟨_, hMg⟩ := hg; let ⟨_, hMf⟩ := hf; ⟨_, hMg.comp_snd hMf⟩

/-- A second-entry Lipschitz function whose section `t ↦ g t 0` has linear growth satisfies
`HasLinearGrowth`. -/
theorem IsSecondEntryLipschitz.hasLinearGrowth_of_zero {g : ℝ → ℝ → ℝ}
    (hg : IsSecondEntryLipschitz g) (h0 : HasLinearGrowth (fun t _ ↦ g t 0)) :
    HasLinearGrowth g := by
  obtain ⟨M, hM, hLip⟩ := hg; obtain ⟨E, hE, hg0⟩ := h0
  refine ⟨E + M, add_pos hE hM, fun t ht x ↦ ?_⟩
  have hdiff : |g t x - g t 0| ≤ M * |x| := by simpa only [sub_zero] using hLip t ht x 0
  have hzero : |g t 0| ≤ E * (1 + t + 0) := by simpa only [abs_zero] using hg0 t ht 0
  rw [show g t x = (g t x - g t 0) + g t 0 by ring]
  exact (abs_add_le _ _).trans (by nlinarith [abs_nonneg x])

/-- Product `g₁ * ∂₂ g₂` has linear growth when `g₁` has linear growth and `g₂` is spatially
differentiable and second-entry Lipschitz. -/
theorem HasLinearGrowth.mul_partial2_of_sndLip {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : HasLinearGrowth g₁) (h₂ : IsSecondEntryLipschitz g₂)
    (hd : ∀ t, 0 ≤ t → Differentiable ℝ (fun x ↦ g₂ t x)) :
    HasLinearGrowth (fun t x ↦ g₁ t x * partial2 g₂ t x) :=
  let ⟨M, hM⟩ := h₂; h₁.mul_bounded (B := M) fun _ ht x ↦
    hM.abs_partial2_le_of_differentiableAt ht (hd _ ht x)

/-- The function `g(t, x) = √t + t²` is second-entry Lipschitz on `t ≥ 0` yet satisfies neither
`HasLinearGrowth` nor `IsLocallyLipschitzHalfPlane`. -/
theorem exists_isSecondEntryLipschitz_not_hasLinearGrowth_not_isLocallyLipschitz :
    ∃ g : ℝ → ℝ → ℝ, IsSecondEntryLipschitz g ∧
      ¬ HasLinearGrowth g ∧ ¬ IsLocallyLipschitzHalfPlane g := by
  refine ⟨fun t _ ↦ √t + t ^ 2, ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩, ?_, ?_⟩
  · rintro ⟨E, hE, hgrow⟩
    have hval := hgrow (2 * E + 1) (by positivity) 0
    simp only [abs_zero, add_zero] at hval
    have hge : (2 * E + 1) ^ 2 ≤ |√(2 * E + 1) + (2 * E + 1) ^ 2| :=
      (le_add_of_nonneg_left (Real.sqrt_nonneg (2 * E + 1))).trans (le_abs_self _)
    nlinarith [hge.trans hval]
  · intro hloc
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
    obtain ⟨M, hM, hLip⟩ := hloc K (isCompact_Icc.prod isCompact_singleton) fun p hp ↦
      ⟨hp.1.1, trivial⟩
    let t : ℝ := 1 / (4 * M ^ 2 + 1)
    have hden : 0 < 4 * M ^ 2 + 1 := by positivity
    have ht_pos : 0 < t := one_div_pos.mpr hden
    have hineq := hLip (t, 0) ⟨⟨ht_pos.le, div_le_one_of_le₀ (by nlinarith) hden.le⟩, rfl⟩
      (0, 0) ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
    simp only [Real.sqrt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sub_zero, abs_of_pos ht_pos, abs_zero] at hineq
    have hsqrt_le : √t ≤ M * t :=
      ((le_add_of_nonneg_right (sq_nonneg t)).trans (le_abs_self _)).trans hineq
    have hsq : t ≤ M ^ 2 * t ^ 2 := by
      calc t = √t * √t := (Real.mul_self_sqrt ht_pos.le).symm
        _ ≤ (M * t) * (M * t) := mul_le_mul hsqrt_le hsqrt_le (Real.sqrt_nonneg t) (by positivity)
        _ = M ^ 2 * t ^ 2 := by ring
    have h1 : 1 ≤ M ^ 2 * t := by nlinarith
    have h2 : (4 * M ^ 2 + 1) * t = 1 := by dsimp [t]; field_simp
    nlinarith

end GrowthAndLipschitz

end Papers.arxiv_2101_03250
