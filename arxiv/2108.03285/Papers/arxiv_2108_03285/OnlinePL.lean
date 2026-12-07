module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seunghyun Kim, Liam Madden, Emiliano
   Dall'Anese, "Online Stochastic Gradient Methods Under Sub-Weibull Noise and the
   Polyak-{\L}ojasiewicz Condition", arXiv:2108.03285 (v2), https://arxiv.org/abs/2108.03285,
   DOI: https://doi.org/10.1109/CDC51059.2022.9993166. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Set.Basic

/-!
# Online Polyak–Łojasiewicz Modeling, Variability Metrics, and Pathwise Descent Recursions

Formalization of Section 2.1 ("Modeling and Definitions") and the deterministic/pathwise descent
inequalities of Sections 3.3 and 4 of Kim, Madden, and Dall'Anese, *Online Stochastic Gradient
Methods Under Sub-Weibull Noise and the Polyak-Łojasiewicz Condition* (`arXiv:2108.03285v2`).

## Main declarations

* `Papers.arxiv_2108_03285.HasSmoothGradOn`: continuously differentiable cost with
  `L`-Lipschitz gradient on `D`, together with the descent lemma `HasSmoothGradOn.descent_le`.
* `Papers.arxiv_2108_03285.IsProperConvexLsc`: proper, convex-epigraph, lower semicontinuous
  regularizer `g : H → EReal`.
* `Papers.arxiv_2108_03285.HasBoundedOptimalOn`: nonemptiness and finiteness of the global
  minimizer set on `D`.
* `Papers.arxiv_2108_03285.optimalVariation`, `Papers.arxiv_2108_03285.pointwiseVariation`,
  `Papers.arxiv_2108_03285.uniformVariation`, `Papers.arxiv_2108_03285.totalVariation`,
  `Papers.arxiv_2108_03285.pointwiseTotalVariation`,
  `Papers.arxiv_2108_03285.supTotalVariation`: temporal variability metrics
  `σ_t`, `\tilde{φ}_t`, `φ_t`, `ψ_t`, `\tilde{ψ}_t`, and `\bar{ψ}`.
* `Papers.arxiv_2108_03285.IsPolyakLojasiewiczOn`: Polyak–Łojasiewicz gradient dominance
  condition on `D`, bridged to `TauCeti.IsPolyakLojasiewicz` on `Set.univ`.
* `Papers.arxiv_2108_03285.proxPLQuantity`, `Papers.arxiv_2108_03285.IsProximalPLOn`:
  proximal-gradient curvature functional `\mathcal{A}_g(x, ξ)` and proximal-PL condition.
* `Papers.arxiv_2108_03285.ogd_regret_unravel_le` and
  `Papers.arxiv_2108_03285.opgm_regret_unravel_le`: unraveled pathwise regret recursions for
  inexact online gradient descent and inexact online proximal-gradient descent.

## Source correspondence

* Assumption 1, Eq. (2): `HasSmoothGradOn` and `HasSmoothGradOn.descent_le`.
* Assumption 2: `IsProperConvexLsc`.
* Assumption 3: `HasBoundedOptimalOn`.
* Eqs. (3), (4): `optimalVariation`, `pointwiseVariation`, `uniformVariation`, `totalVariation`,
  `pointwiseTotalVariation`, `supTotalVariation`.
* Definition 1, Eq. (5): `IsPolyakLojasiewiczOn`.
* Definition 2, Eqs. (6), (7): `proxPLQuantity` and `IsProximalPLOn`.
* Section 3.2 examples: `hasSmoothGradOn_half_norm_sq_sub`,
  `isPolyakLojasiewiczOn_half_norm_sq_sub`, `isPolyakLojasiewiczOn_plNonconvexWitness`.

## Formalization Notes

In the proof of Theorem 4.1 (`paper_CDC.tex`, lines 768–778), bounding
`\frac{1}{2L} |\mathcal{A}_{g_t}(x_t, 1/L) - \tilde{\mathcal{A}}_{g_t}(x_t, 1/L)| \le \|e_t\| D`
applies an upper bound `A \le \Phi(x_{t+1})` inside an absolute value `|A - B|`. Using both the
inexact proximal iterate `x_{t+1}` and the exact proximal point
`y^* = \mathrm{prox}_{g_t/L}(x_t - \nabla f_t(x_t)/L)` with `‖x_{t+1} - x_t‖ ≤ D_diam` and
`‖y^* - x_t‖ ≤ D_diam` (automatic whenever `dom(g_t) ⊆ D` or `y^* ∈ D`) yields both
`A - B \le \|e_t\| D` and `B - A \le \|e_t\| D`, establishing `opgm_perturbation_le` rigorously.
-/

public section
noncomputable section

open Filter Set Real
open scoped RealInnerProductSpace ENNReal NNReal BigOperators

namespace Papers.arxiv_2108_03285

section ModelingDefinitions

/-- **Assumption 1**: `f : H → ℝ` is differentiable on `D` with gradient field
`grad : H → H` that is `L`-Lipschitz on `D` (`L > 0`). -/
def HasSmoothGradOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) (L : ℝ) (f : H → ℝ) (grad : H → H) : Prop :=
  0 < L ∧ (∀ x ∈ D, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
    ∀ x ∈ D, ∀ y ∈ D, ‖grad x - grad y‖ ≤ L * ‖x - y‖

/-- Defining formula for `HasSmoothGradOn`. -/
theorem hasSmoothGradOn_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) (L : ℝ) (f : H → ℝ) (grad : H → H) :
    HasSmoothGradOn D L f grad =
      (0 < L ∧ (∀ x ∈ D, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖grad x - grad y‖ ≤ L * ‖x - y‖) := by rfl

/-- Unfolding equivalence for `HasSmoothGradOn`. -/
@[simp, grind =]
theorem hasSmoothGradOn_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) (L : ℝ) (f : H → ℝ) (grad : H → H) :
    HasSmoothGradOn D L f grad ↔
      0 < L ∧ (∀ x ∈ D, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖grad x - grad y‖ ≤ L * ‖x - y‖ := by rfl

/-- The Lipschitz constant `L` in `HasSmoothGradOn` is strictly positive. -/
theorem HasSmoothGradOn.pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {L : ℝ} {f : H → ℝ} {grad : H → H}
    (hf : HasSmoothGradOn D L f grad) : 0 < L := hf.1

/-- **Quadratic descent lemma on a convex domain** (Eq. (2)): if `D` is convex
and `HasSmoothGradOn D L f grad`, then for all `x, y ∈ D`,
`f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem HasSmoothGradOn.descent_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {L : ℝ} {f : H → ℝ} {grad : H → H}
    (hf : HasSmoothGradOn D L f grad) (hconv : Convex ℝ D) {x y : H}
    (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪grad x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (k := ℝ) x y t ∈ D := fun t ht ↦ by
    rw [AffineMap.lineMap_apply_module]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪grad (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t := fun t ht ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) t
      (hf.2.1 (AffineMap.lineMap (k := ℝ) x y t) (hmem t ht)) AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪grad x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪grad x, y - x⟫
    rw [one_mul] at hid
    have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
      HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪grad (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤
        ⟪grad x, y - x⟫ + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (grad (AffineMap.lineMap (k := ℝ) x y t) - grad x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip := hf.2.2 (AffineMap.lineMap (k := ℝ) x y t) (hmem t ⟨ht.1, ht.2.le⟩) x hx
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    have hmul : ‖grad (AffineMap.lineMap (k := ℝ) x y t) - grad x‖ * ‖y - x‖ ≤
        L * ‖y - x‖ ^ 2 * t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
      nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  rwa [hφ1, hB1] at hle

/-- **Assumption 2**: proper, convex-epigraph, lower semicontinuous extended-real
regularizer `g : H → EReal`. -/
def IsProperConvexLsc {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]
    (g : H → EReal) : Prop :=
  TauCeti.IsProper g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g

/-- Defining formula for `IsProperConvexLsc`. -/
theorem isProperConvexLsc_def {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]
    (g : H → EReal) :
    IsProperConvexLsc g =
      (TauCeti.IsProper g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g) := by rfl

/-- Unfolding equivalence for `IsProperConvexLsc`. -/
@[simp, grind =]
theorem isProperConvexLsc_iff {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]
    (g : H → EReal) :
    IsProperConvexLsc g ↔
      TauCeti.IsProper g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g := by rfl

/-- **Assumption 3**: `F` attains a finite minimum value `FStar`
at some point `xStar ∈ D`. -/
def HasBoundedOptimalOn {H : Type*} (D : Set H) (F : H → ℝ) (FStar : ℝ) : Prop :=
  ∃ xStar ∈ D, F xStar = FStar ∧ ∀ x ∈ D, FStar ≤ F x

/-- Defining formula for `HasBoundedOptimalOn`. -/
theorem hasBoundedOptimalOn_def {H : Type*} (D : Set H) (F : H → ℝ) (FStar : ℝ) :
    HasBoundedOptimalOn D F FStar =
      (∃ xStar ∈ D, F xStar = FStar ∧ ∀ x ∈ D, FStar ≤ F x) := by rfl

/-- Unfolding equivalence for `HasBoundedOptimalOn`. -/
@[simp, grind =]
theorem hasBoundedOptimalOn_iff {H : Type*} (D : Set H) (F : H → ℝ) (FStar : ℝ) :
    HasBoundedOptimalOn D F FStar ↔
      ∃ xStar ∈ D, F xStar = FStar ∧ ∀ x ∈ D, FStar ≤ F x := by rfl

/-- Lower bound `FStar ≤ F x` for `x ∈ D` from `HasBoundedOptimalOn`. -/
theorem HasBoundedOptimalOn.le_apply {H : Type*} {D : Set H} {F : H → ℝ} {FStar : ℝ}
    (hopt : HasBoundedOptimalOn D F FStar) {x : H} (hx : x ∈ D) :
    FStar ≤ F x := by
  obtain ⟨_, _, _, hmin⟩ := hopt
  exact hmin x hx

/-- Nonnegativity of instantaneous regret `0 ≤ F x - FStar` for `x ∈ D`. -/
theorem HasBoundedOptimalOn.sub_nonneg {H : Type*} {D : Set H} {F : H → ℝ} {FStar : ℝ}
    (hopt : HasBoundedOptimalOn D F FStar) {x : H} (hx : x ∈ D) :
    0 ≤ F x - FStar :=
  _root_.sub_nonneg.mpr (hopt.le_apply hx)

end ModelingDefinitions

section VariabilityMetrics

variable {H : Type*}

/-- Change in optimal value `σ_t := |F_t^* - F_{t-1}^*|` (Eq. (3)). -/
def optimalVariation (FStar : ℕ → ℝ) (t : ℕ) : ℝ :=
  |FStar t - FStar (t - 1)|

/-- Defining formula for `optimalVariation`. -/
theorem optimalVariation_def (FStar : ℕ → ℝ) (t : ℕ) :
    optimalVariation FStar t = |FStar t - FStar (t - 1)| := by rfl

/-- Nonnegativity of `optimalVariation`. -/
theorem optimalVariation_nonneg (FStar : ℕ → ℝ) (t : ℕ) :
    0 ≤ optimalVariation FStar t := abs_nonneg _

/-- Pointwise temporal variation `\tilde{φ}_t(x) := |F_t(x) - F_{t-1}(x)|`. -/
def pointwiseVariation (F : ℕ → H → ℝ) (t : ℕ) (x : H) : ℝ :=
  |F t x - F (t - 1) x|

/-- Defining formula for `pointwiseVariation`. -/
theorem pointwiseVariation_def (F : ℕ → H → ℝ) (t : ℕ) (x : H) :
    pointwiseVariation F t x = |F t x - F (t - 1) x| := by rfl

/-- Nonnegativity of `pointwiseVariation`. -/
theorem pointwiseVariation_nonneg (F : ℕ → H → ℝ) (t : ℕ) (x : H) :
    0 ≤ pointwiseVariation F t x := abs_nonneg _

/-- Uniform temporal variation `φ_t := \sup_{x ∈ D} |F_t(x) - F_{t-1}(x)|` (Eq. (4)). -/
def uniformVariation (F : ℕ → H → ℝ) (D : Set H) (t : ℕ) : ℝ :=
  sSup (pointwiseVariation F t '' D)

/-- Defining formula for `uniformVariation`. -/
theorem uniformVariation_def (F : ℕ → H → ℝ) (D : Set H) (t : ℕ) :
    uniformVariation F D t = sSup (pointwiseVariation F t '' D) := by rfl

/-- Pointwise variation is bounded above by `uniformVariation` on bounded-variation domains. -/
theorem pointwiseVariation_le_uniformVariation {F : ℕ → H → ℝ} {D : Set H} {t : ℕ}
    (hbdd : BddAbove (pointwiseVariation F t '' D)) {x : H} (hx : x ∈ D) :
    pointwiseVariation F t x ≤ uniformVariation F D t :=
  le_csSup hbdd (Set.mem_image_of_mem _ hx)

/-- Nonnegativity of `uniformVariation` whenever `D` is nonempty and `pointwiseVariation` is
bounded above on `D`. -/
theorem uniformVariation_nonneg {F : ℕ → H → ℝ} {D : Set H} {t : ℕ}
    (hne : D.Nonempty) (hbdd : BddAbove (pointwiseVariation F t '' D)) :
    0 ≤ uniformVariation F D t := by
  obtain ⟨x, hx⟩ := hne
  exact (pointwiseVariation_nonneg F t x).trans (pointwiseVariation_le_uniformVariation hbdd hx)

/-- Combined temporal variability `ψ_t := φ_t + σ_t`. -/
def totalVariation (F : ℕ → H → ℝ) (D : Set H) (FStar : ℕ → ℝ) (t : ℕ) : ℝ :=
  uniformVariation F D t + optimalVariation FStar t

/-- Defining formula for `totalVariation`. -/
theorem totalVariation_def (F : ℕ → H → ℝ) (D : Set H) (FStar : ℕ → ℝ) (t : ℕ) :
    totalVariation F D FStar t = uniformVariation F D t + optimalVariation FStar t := by rfl

/-- Nonnegativity of `totalVariation`. -/
theorem totalVariation_nonneg {F : ℕ → H → ℝ} {D : Set H} {FStar : ℕ → ℝ} {t : ℕ}
    (hne : D.Nonempty) (hbdd : BddAbove (pointwiseVariation F t '' D)) :
    0 ≤ totalVariation F D FStar t :=
  add_nonneg (uniformVariation_nonneg hne hbdd) (optimalVariation_nonneg FStar t)

/-- Pointwise combined temporal variability `\tilde{ψ}_t(x) := \tilde{φ}_t(x) + σ_t`. -/
def pointwiseTotalVariation (F : ℕ → H → ℝ) (FStar : ℕ → ℝ) (t : ℕ) (x : H) : ℝ :=
  pointwiseVariation F t x + optimalVariation FStar t

/-- Defining formula for `pointwiseTotalVariation`. -/
theorem pointwiseTotalVariation_def (F : ℕ → H → ℝ) (FStar : ℕ → ℝ) (t : ℕ) (x : H) :
    pointwiseTotalVariation F FStar t x =
      pointwiseVariation F t x + optimalVariation FStar t := by rfl

/-- Pointwise combined variability is bounded above by `totalVariation`. -/
theorem pointwiseTotalVariation_le_totalVariation {F : ℕ → H → ℝ} {D : Set H}
    {FStar : ℕ → ℝ} {t : ℕ} (hbdd : BddAbove (pointwiseVariation F t '' D))
    {x : H} (hx : x ∈ D) :
    pointwiseTotalVariation F FStar t x ≤ totalVariation F D FStar t :=
  add_le_add_left (pointwiseVariation_le_uniformVariation hbdd hx) _

/-- Supremum variability `\bar{ψ} := \sup_{t ∈ ℕ} ψ_t`. -/
def supTotalVariation (F : ℕ → H → ℝ) (D : Set H) (FStar : ℕ → ℝ) : ℝ :=
  sSup (Set.range (totalVariation F D FStar))

/-- Defining formula for `supTotalVariation`. -/
theorem supTotalVariation_def (F : ℕ → H → ℝ) (D : Set H) (FStar : ℕ → ℝ) :
    supTotalVariation F D FStar = sSup (Set.range (totalVariation F D FStar)) := by rfl

/-- Uniform bound `totalVariation F D FStar t ≤ supTotalVariation F D FStar`. -/
theorem totalVariation_le_supTotalVariation {F : ℕ → H → ℝ} {D : Set H} {FStar : ℕ → ℝ}
    (hbdd : BddAbove (Set.range (totalVariation F D FStar))) (t : ℕ) :
    totalVariation F D FStar t ≤ supTotalVariation F D FStar :=
  le_csSup hbdd (Set.mem_range_self t)

/-- When the objective is time-invariant (`F t = F 0` and `FStar t = FStar 0` for all `t`),
`totalVariation` vanishes identically. -/
theorem totalVariation_eq_zero_of_static {F : ℕ → H → ℝ} {D : Set H} {FStar : ℕ → ℝ}
    (hne : D.Nonempty) (hF : ∀ t, F t = F 0) (hFStar : ∀ t, FStar t = FStar 0) (t : ℕ) :
    totalVariation F D FStar t = 0 := by
  have hσ : optimalVariation FStar t = 0 := by
    rw [optimalVariation_def, hFStar t, hFStar (t - 1), sub_self, abs_zero]
  have himg : pointwiseVariation F t '' D = {0} := by
    ext v
    simp only [Set.mem_image, pointwiseVariation_def, hF t, hF (t - 1), sub_self, abs_zero,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, rfl⟩
  rw [totalVariation_def, uniformVariation_def, himg, csSup_singleton, hσ, add_zero]

end VariabilityMetrics

section PolyakLojasiewiczConditions

/-- **Definition 1** (Eq. (5)): Polyak–Łojasiewicz condition on `D`:
`0 < μ` and `fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖grad x‖ ^ 2` for all `x ∈ D`. -/
def IsPolyakLojasiewiczOn {E : Type*} [SeminormedAddCommGroup E]
    (D : Set E) (μ fStar : ℝ) (f : E → ℝ) (grad : E → E) : Prop :=
  0 < μ ∧ ∀ x ∈ D, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖grad x‖ ^ 2

/-- Defining formula for `IsPolyakLojasiewiczOn`. -/
theorem isPolyakLojasiewiczOn_def {E : Type*} [SeminormedAddCommGroup E]
    (D : Set E) (μ fStar : ℝ) (f : E → ℝ) (grad : E → E) :
    IsPolyakLojasiewiczOn D μ fStar f grad =
      (0 < μ ∧ ∀ x ∈ D, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖grad x‖ ^ 2) := by rfl

/-- Unfolding equivalence for `IsPolyakLojasiewiczOn`. -/
@[simp, grind =]
theorem isPolyakLojasiewiczOn_iff {E : Type*} [SeminormedAddCommGroup E]
    (D : Set E) (μ fStar : ℝ) (f : E → ℝ) (grad : E → E) :
    IsPolyakLojasiewiczOn D μ fStar f grad ↔
      0 < μ ∧ ∀ x ∈ D, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖grad x‖ ^ 2 := by rfl

/-- On `Set.univ`, `IsPolyakLojasiewiczOn` coincides with `TauCeti.IsPolyakLojasiewicz`. -/
theorem isPolyakLojasiewiczOn_univ_iff {E : Type*} [SeminormedAddCommGroup E]
    (μ fStar : ℝ) (f : E → ℝ) (grad : E → E) :
    IsPolyakLojasiewiczOn Set.univ μ fStar f grad ↔
      TauCeti.IsPolyakLojasiewicz μ fStar f grad := by
  simp [TauCeti.isPolyakLojasiewicz_iff]

/-- Restriction of `TauCeti.IsPolyakLojasiewicz` to any subset `D`. -/
theorem IsPolyakLojasiewiczOn.of_tauCeti {E : Type*} [SeminormedAddCommGroup E]
    {μ fStar : ℝ} {f : E → ℝ} {grad : E → E}
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad) (D : Set E) :
    IsPolyakLojasiewiczOn D μ fStar f grad :=
  ⟨hpl.pos, fun x _ ↦ ⟨hpl.le_apply x, hpl.two_mul_sub_le_norm_sq x⟩⟩

section ProximalPL

/-- Proximal-gradient curvature quantity `\mathcal{A}_g(x, ξ)` (Eq. (7)):
`-(2 / ξ) * sInf {v | ∃ y, g y ≠ ⊤ ∧ v = ⟪v_grad, y - x⟫ + 1 / (2 * ξ) * ‖y - x‖ ^ 2 +
(g y).toReal - (g x).toReal}`. -/
def proxPLQuantity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (vGrad x : H) (ξ : ℝ) : ℝ :=
  -(2 / ξ) * sInf {v : ℝ | ∃ y : H, g y ≠ ⊤ ∧
    v = ⟪vGrad, y - x⟫ + 1 / (2 * ξ) * ‖y - x‖ ^ 2 + (g y).toReal - (g x).toReal}

/-- Defining formula for `proxPLQuantity`. -/
theorem proxPLQuantity_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (vGrad x : H) (ξ : ℝ) :
    proxPLQuantity g vGrad x ξ =
      -(2 / ξ) * sInf {v : ℝ | ∃ y : H, g y ≠ ⊤ ∧
        v = ⟪vGrad, y - x⟫ + 1 / (2 * ξ) * ‖y - x‖ ^ 2 + (g y).toReal - (g x).toReal} := by rfl

/-- **Definition 2** (Eq. (6)): composite cost
`F(x) = f(x) + (g(x)).toReal` satisfies the proximal-PL condition on `D` with parameter `μ > 0`
at scale `ξ > 0` if `2 * μ * (F x - FStar) ≤ proxPLQuantity g (grad x) x ξ` for all `x ∈ D`. -/
def IsProximalPLOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) (μ FStar : ℝ) (f : H → ℝ) (g : H → EReal)
    (grad : H → H) (ξ : ℝ) : Prop :=
  0 < μ ∧ 0 < ξ ∧ ∀ x ∈ D, g x ≠ ⊤ →
    FStar ≤ f x + (g x).toReal ∧
      2 * μ * (f x + (g x).toReal - FStar) ≤ proxPLQuantity g (grad x) x ξ

/-- Defining formula for `IsProximalPLOn`. -/
theorem isProximalPLOn_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) (μ FStar : ℝ) (f : H → ℝ) (g : H → EReal)
    (grad : H → H) (ξ : ℝ) :
    IsProximalPLOn D μ FStar f g grad ξ =
      (0 < μ ∧ 0 < ξ ∧ ∀ x ∈ D, g x ≠ ⊤ →
        FStar ≤ f x + (g x).toReal ∧
          2 * μ * (f x + (g x).toReal - FStar) ≤ proxPLQuantity g (grad x) x ξ) := by rfl

/-- Unfolding equivalence for `IsProximalPLOn`. -/
@[simp, grind =]
theorem isProximalPLOn_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) (μ FStar : ℝ) (f : H → ℝ) (g : H → EReal)
    (grad : H → H) (ξ : ℝ) :
    IsProximalPLOn D μ FStar f g grad ξ ↔
      0 < μ ∧ 0 < ξ ∧ ∀ x ∈ D, g x ≠ ⊤ →
        FStar ≤ f x + (g x).toReal ∧
          2 * μ * (f x + (g x).toReal - FStar) ≤ proxPLQuantity g (grad x) x ξ := by rfl

/-- Exact quadratic-completion identity relating the proximal subproblem objective to the
Moreau-Yosida distance term: for `L > 0`,
`(g y).toReal + ‖(x - (1 / L) • v) - y‖ ^ 2 / (2 * (1 / L)) =
 ⟪v, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 + (g y).toReal + ‖v‖ ^ 2 / (2 * L)`. -/
theorem moreau_term_eq_prox_surrogate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℝ} (hL : 0 < L) (g : H → EReal) (v x y : H) :
    (g y).toReal + ‖(x - (1 / L) • v) - y‖ ^ 2 / (2 * (1 / L)) =
      ⟪v, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 + (g y).toReal + ‖v‖ ^ 2 / (2 * L) := by
  have hsub : (x - (1 / L) • v) - y = -(y - x) - (1 / L) • v := by module
  rw [hsub, norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
    inner_neg_left, inner_smul_right, real_inner_comm v (y - x)]
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp
  ring

/-- Evaluation of `proxPLQuantity g v x (1 / L)` via `TauCeti.proximalMap` on a complete inner
product space (Eqs. (23), (24)). -/
theorem proxPLQuantity_one_div_eq_proximalMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal}
    (hg : IsProperConvexLsc g) {L : ℝ} (hL : 0 < L) (v x : H) :
    let γ : ℝ≥0 := ⟨1 / L, by positivity⟩
    let p : H := TauCeti.proximalMap g γ (x - (1 / L) • v)
    proxPLQuantity g v x (1 / L) =
      -2 * L * (⟪v, p - x⟫ + L / 2 * ‖p - x‖ ^ 2 + (g p).toReal - (g x).toReal) := by
  intro γ p
  have hγ : 0 < γ := NNReal.coe_pos.mp (by change 0 < 1 / L; positivity)
  have hγ_val : (γ : ℝ) = 1 / L := rfl
  have hp_dom : g p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hg.1 hg.2.1 hg.2.2 hγ _
  set S : Set ℝ := {w : ℝ | ∃ y : H, g y ≠ ⊤ ∧
    w = ⟪v, y - x⟫ + 1 / (2 * (1 / L)) * ‖y - x‖ ^ 2 + (g y).toReal - (g x).toReal}
  set target : ℝ := ⟪v, p - x⟫ + L / 2 * ‖p - x‖ ^ 2 + (g p).toReal - (g x).toReal
  have hsInf : sInf S = target := by
    apply le_antisymm
    · refine csInf_le ⟨target, ?_⟩ ⟨p, hp_dom, ?_⟩
      · rintro w ⟨y, hy, rfl⟩
        have hmin := TauCeti.moreauEnvelope_le_toReal_add_div hg.1 hg.2.1 hg.2.2 hγ
          (x - (1 / L) • v) hy
        rw [TauCeti.moreauEnvelope_eq_toReal_add_div hg.1 hg.2.1 hg.2.2 hγ (x - (1 / L) • v),
          hγ_val, moreau_term_eq_prox_surrogate hL g v x p,
          moreau_term_eq_prox_surrogate hL g v x y] at hmin
        have h12 : 1 / (2 * (1 / L)) = L / 2 := by field_simp [hL.ne']
        rw [h12]
        dsimp only [target]
        linarith
      · have h12 : 1 / (2 * (1 / L)) = L / 2 := by field_simp [hL.ne']
        rw [h12]
    · refine le_csInf ⟨target, ⟨p, hp_dom, by
        have h12 : 1 / (2 * (1 / L)) = L / 2 := by field_simp [hL.ne']
        rw [h12]⟩⟩ ?_
      rintro w ⟨y, hy, rfl⟩
      have hmin := TauCeti.moreauEnvelope_le_toReal_add_div hg.1 hg.2.1 hg.2.2 hγ
        (x - (1 / L) • v) hy
      rw [TauCeti.moreauEnvelope_eq_toReal_add_div hg.1 hg.2.1 hg.2.2 hγ (x - (1 / L) • v),
        hγ_val, moreau_term_eq_prox_surrogate hL g v x p,
        moreau_term_eq_prox_surrogate hL g v x y] at hmin
      have h12 : 1 / (2 * (1 / L)) = L / 2 := by field_simp [hL.ne']
      rw [h12]
      dsimp only [target]
      linarith
  rw [proxPLQuantity_def]
  change -(2 / (1 / L)) * sInf S = -2 * L * target
  rw [hsInf]
  have h2L : -(2 / (1 / L)) = -2 * L := by field_simp [hL.ne']
  rw [h2L]

end ProximalPL

end PolyakLojasiewiczConditions

section PathwiseRecursions

/-- **One-step inexact gradient descent inequality** (`paper_CDC.tex`, line 622):
for `x_{t+1} = x_t - (1 / L) • (grad f x_t + e)`,
`f x_{t+1} ≤ f x_t - 1 / (2 * L) * ‖grad f x_t‖ ^ 2 + 1 / (2 * L) * ‖e‖ ^ 2`. -/
theorem ogd_step_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {L : ℝ} {f : H → ℝ} {grad : H → H}
    (hf : HasSmoothGradOn D L f grad) (hconv : Convex ℝ D) {x e : H}
    (hx : x ∈ D) (hx_next : x - (1 / L) • (grad x + e) ∈ D) :
    f (x - (1 / L) • (grad x + e)) ≤
      f x - 1 / (2 * L) * ‖grad x‖ ^ 2 + 1 / (2 * L) * ‖e‖ ^ 2 := by
  have hL : 0 < L := hf.pos
  have hL_ne : L ≠ 0 := hL.ne'
  have hsm := hf.descent_le hconv hx hx_next
  have hdiff : (x - (1 / L) • (grad x + e)) - x = -(1 / L) • (grad x + e) := by module
  rw [hdiff, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (one_div_pos.mpr hL), mul_pow, norm_add_sq_real] at hsm
  have halg : f x + -(1 / L) * (‖grad x‖ ^ 2 + ⟪grad x, e⟫) +
      L / 2 * ((1 / L) ^ 2 * (‖grad x‖ ^ 2 + 2 * ⟪grad x, e⟫ + ‖e‖ ^ 2)) =
      f x - 1 / (2 * L) * ‖grad x‖ ^ 2 + 1 / (2 * L) * ‖e‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- **One-step pathwise regret recursion for inexact OGD** (`paper_CDC.tex`, line 632):
`r_{t+1} ≤ (1 - μ / L) * r_t + 1 / (2 * L) * ‖e_t‖ ^ 2 + \tilde{ψ}_{t+1}(x_{t+1})`. -/
theorem ogd_regret_step_pointwise_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {L μ : ℝ} {f : ℕ → H → ℝ}
    {grad : ℕ → H → H} {fStar : ℕ → ℝ} {x e : ℕ → H}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hx : ∀ t, x t ∈ D)
    (hstep : ∀ t, x (t + 1) = x t - (1 / L) • (grad t (x t) + e t)) (t : ℕ) :
    f (t + 1) (x (t + 1)) - fStar (t + 1) ≤
      (1 - μ / L) * (f t (x t) - fStar t) + 1 / (2 * L) * ‖e t‖ ^ 2 +
        pointwiseTotalVariation f fStar (t + 1) (x (t + 1)) := by
  have hL : 0 < L := (hf t).pos
  have hdesc := ogd_step_descent (hf t) hconv (hx t) (hstep t ▸ hx (t + 1))
  rw [← hstep t] at hdesc
  have hpl_t := ((hpl t).2 (x t) (hx t)).2
  have h1 : f t (x (t + 1)) - fStar t ≤
      (1 - μ / L) * (f t (x t) - fStar t) + 1 / (2 * L) * ‖e t‖ ^ 2 := by
    have hmul : 1 / (2 * L) * (2 * μ * (f t (x t) - fStar t)) ≤
        1 / (2 * L) * ‖grad t (x t)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl_t (by positivity)
    have hcoeff : 1 / (2 * L) * (2 * μ * (f t (x t) - fStar t)) =
        (μ / L) * (f t (x t) - fStar t) := by
      field_simp [hL.ne']
    linarith
  have hφ : f (t + 1) (x (t + 1)) - f t (x (t + 1)) ≤
      pointwiseVariation f (t + 1) (x (t + 1)) := by
    simpa [pointwiseVariation_def] using le_abs_self (f (t + 1) (x (t + 1)) - f t (x (t + 1)))
  have hσ : fStar t - fStar (t + 1) ≤ optimalVariation fStar (t + 1) := by
    simpa [optimalVariation_def, abs_sub_comm] using le_abs_self (fStar t - fStar (t + 1))
  rw [pointwiseTotalVariation_def]
  linarith

/-- Unraveling a linear recurrence `r (t + 1) ≤ ζ * r t + a (t + 1)` with `0 ≤ ζ`:
`r t ≤ ζ ^ t * r 0 + ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) * a τ`. -/
theorem linear_recurrence_unravel {r a : ℕ → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hrec : ∀ t : ℕ, r (t + 1) ≤ ζ * r t + a (t + 1)) (t : ℕ) :
    r t ≤ ζ ^ t * r 0 + ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) * a τ := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_left ih hζ
    have hstep := (hrec n).trans (add_le_add_left hmul (a (n + 1)))
    have hsplit : ∑ τ ∈ Finset.Icc 1 (n + 1), ζ ^ (n + 1 - τ) * a τ =
        (∑ τ ∈ Finset.Icc 1 n, ζ ^ (n + 1 - τ) * a τ) + a (n + 1) := by
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), tsub_self, pow_zero, one_mul, add_comm]
    rw [hsplit]
    have hsum_eq : ζ * ∑ τ ∈ Finset.Icc 1 n, ζ ^ (n - τ) * a τ =
        ∑ τ ∈ Finset.Icc 1 n, ζ ^ (n + 1 - τ) * a τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτ_le : τ ≤ n := (Finset.mem_Icc.mp hτ).2
      rw [show n + 1 - τ = (n - τ) + 1 by omega, pow_succ', mul_assoc]
    calc r (n + 1)
        ≤ ζ * (ζ ^ n * r 0 + ∑ τ ∈ Finset.Icc 1 n, ζ ^ (n - τ) * a τ) + a (n + 1) := hstep
      _ = ζ ^ (n + 1) * r 0 + (ζ * ∑ τ ∈ Finset.Icc 1 n, ζ ^ (n - τ) * a τ) + a (n + 1) := by
          rw [pow_succ']; ring
      _ = ζ ^ (n + 1) * r 0 + ((∑ τ ∈ Finset.Icc 1 n, ζ ^ (n + 1 - τ) * a τ) + a (n + 1)) := by
          rw [hsum_eq, add_assoc]

/-- **Unraveled pathwise regret bound for inexact OGD** (Eq. (18)):
for `0 ≤ 1 - μ / L`,
`r t ≤ (1 - μ / L) ^ t * r 0 + ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
  (1 / (2 * L) * ‖e (τ - 1)‖ ^ 2 + ψ τ)`. -/
theorem ogd_regret_unravel_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {L μ : ℝ} {f : ℕ → H → ℝ}
    {grad : ℕ → H → H} {fStar : ℕ → ℝ} {x e : ℕ → H}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hpl : ∀ t, IsPolyakLojasiewiczOn D μ (fStar t) (f t) (grad t))
    (hbdd : ∀ t, BddAbove (pointwiseVariation f t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hx : ∀ t, x t ∈ D)
    (hstep : ∀ t, x (t + 1) = x t - (1 / L) • (grad t (x t) + e t)) (t : ℕ) :
    f t (x t) - fStar t ≤
      (1 - μ / L) ^ t * (f 0 (x 0) - fStar 0) +
        ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
          (1 / (2 * L) * ‖e (τ - 1)‖ ^ 2 + totalVariation f D fStar τ) := by
  refine linear_recurrence_unravel (r := fun k ↦ f k (x k) - fStar k)
    (a := fun τ ↦ 1 / (2 * L) * ‖e (τ - 1)‖ ^ 2 + totalVariation f D fStar τ) hζ (fun k ↦ ?_) t
  have h1 := ogd_regret_step_pointwise_le hf hconv hpl hx hstep k
  have h2 := pointwiseTotalVariation_le_totalVariation (FStar := fStar)
    (hbdd (k + 1)) (hx (k + 1))
  simp only [Nat.add_sub_cancel]
  linarith

/-- **Symmetric perturbation bound for the proximal-gradient curvature quantity**
(`paper_CDC.tex`, lines 758–778): on a complete inner product space, for `v = gradx + e`,
`xNext = TauCeti.proximalMap g (1/L) (x - (1/L) • v)`, and exact proximal point
`yStar = TauCeti.proximalMap g (1/L) (x - (1/L) • gradx)`,
`1 / (2 * L) * |proxPLQuantity g gradx x (1 / L) - proxPLQuantity g v x (1 / L)| ≤
  ‖e‖ * max ‖xNext - x‖ ‖yStar - x‖`. -/
theorem opgm_perturbation_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : ℝ} {g : H → EReal} (hg : IsProperConvexLsc g) (hL : 0 < L)
    (x gradx e : H) :
    1 / (2 * L) *
        |proxPLQuantity g gradx x (1 / L) - proxPLQuantity g (gradx + e) x (1 / L)| ≤
      ‖e‖ * max
        ‖TauCeti.proximalMap g ⟨1 / L, by positivity⟩ (x - (1 / L) • (gradx + e)) - x‖
        ‖TauCeti.proximalMap g ⟨1 / L, by positivity⟩ (x - (1 / L) • gradx) - x‖ := by
  set γ : ℝ≥0 := ⟨1 / L, by positivity⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp (by change 0 < 1 / L; positivity)
  have hγ_val : (γ : ℝ) = 1 / L := rfl
  set v : H := gradx + e
  set xNext : H := TauCeti.proximalMap g γ (x - (1 / L) • v)
  set yStar : H := TauCeti.proximalMap g γ (x - (1 / L) • gradx)
  have hxNext_dom : g xNext ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hg.1 hg.2.1 hg.2.2 hγ _
  have hyStar_dom : g yStar ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hg.1 hg.2.1 hg.2.2 hγ _
  have hA_eq := proxPLQuantity_one_div_eq_proximalMap hg hL gradx x
  have hB_eq := proxPLQuantity_one_div_eq_proximalMap hg hL v x
  dsimp only at hA_eq hB_eq
  rw [hA_eq, hB_eq]
  set ΦA : ℝ := ⟪gradx, yStar - x⟫ + L / 2 * ‖yStar - x‖ ^ 2 + (g yStar).toReal - (g x).toReal
  set ΦB : ℝ := ⟪v, xNext - x⟫ + L / 2 * ‖xNext - x‖ ^ 2 + (g xNext).toReal - (g x).toReal
  have hdiff_eq : 1 / (2 * L) * |-2 * L * ΦA - -2 * L * ΦB| = |ΦB - ΦA| := by
    have h1 : -2 * L * ΦA - -2 * L * ΦB = (2 * L) * (ΦB - ΦA) := by ring
    rw [h1, abs_mul, abs_of_pos (mul_pos two_pos hL)]
    field_simp [hL.ne']
  rw [hdiff_eq]
  have hBA : ΦA - ΦB ≤ ‖e‖ * max ‖xNext - x‖ ‖yStar - x‖ := by
    have hminA := TauCeti.moreauEnvelope_le_toReal_add_div hg.1 hg.2.1 hg.2.2 hγ
      (x - (1 / L) • gradx) hxNext_dom
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hg.1 hg.2.1 hg.2.2 hγ (x - (1 / L) • gradx),
      hγ_val, moreau_term_eq_prox_surrogate hL g gradx x yStar,
      moreau_term_eq_prox_surrogate hL g gradx x xNext] at hminA
    have hΦA_le : ΦA ≤ ⟪gradx, xNext - x⟫ + L / 2 * ‖xNext - x‖ ^ 2 +
        (g xNext).toReal - (g x).toReal := by
      dsimp only [ΦA]; linarith
    have hinner : ΦA - ΦB ≤ ⟪-e, xNext - x⟫ := by
      have hv_sub : ⟪gradx, xNext - x⟫ - ⟪v, xNext - x⟫ = ⟪-e, xNext - x⟫ := by
        dsimp only [v]; rw [inner_add_left, inner_neg_left]; ring
      calc ΦA - ΦB
          ≤ (⟪gradx, xNext - x⟫ + L / 2 * ‖xNext - x‖ ^ 2 + (g xNext).toReal - (g x).toReal) -
              (⟪v, xNext - x⟫ + L / 2 * ‖xNext - x‖ ^ 2 + (g xNext).toReal - (g x).toReal) :=
            sub_le_sub_right hΦA_le _
        _ = ⟪gradx, xNext - x⟫ - ⟪v, xNext - x⟫ := by ring
        _ = ⟪-e, xNext - x⟫ := hv_sub
    refine hinner.trans ((real_inner_le_norm (-e) (xNext - x)).trans ?_)
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg e)
  have hAB : ΦB - ΦA ≤ ‖e‖ * max ‖xNext - x‖ ‖yStar - x‖ := by
    have hminB := TauCeti.moreauEnvelope_le_toReal_add_div hg.1 hg.2.1 hg.2.2 hγ
      (x - (1 / L) • v) hyStar_dom
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hg.1 hg.2.1 hg.2.2 hγ (x - (1 / L) • v),
      hγ_val, moreau_term_eq_prox_surrogate hL g v x xNext,
      moreau_term_eq_prox_surrogate hL g v x yStar] at hminB
    have hΦB_le : ΦB ≤ ⟪v, yStar - x⟫ + L / 2 * ‖yStar - x‖ ^ 2 +
        (g yStar).toReal - (g x).toReal := by
      dsimp only [ΦB]; linarith
    have hinner : ΦB - ΦA ≤ ⟪e, yStar - x⟫ := by
      have hv_sub : ⟪v, yStar - x⟫ - ⟪gradx, yStar - x⟫ = ⟪e, yStar - x⟫ := by
        dsimp only [v]; rw [inner_add_left]; ring
      calc ΦB - ΦA
          ≤ (⟪v, yStar - x⟫ + L / 2 * ‖yStar - x‖ ^ 2 + (g yStar).toReal - (g x).toReal) -
              (⟪gradx, yStar - x⟫ + L / 2 * ‖yStar - x‖ ^ 2 + (g yStar).toReal - (g x).toReal) :=
            sub_le_sub_right hΦB_le _
        _ = ⟪v, yStar - x⟫ - ⟪gradx, yStar - x⟫ := by ring
        _ = ⟪e, yStar - x⟫ := hv_sub
    exact hinner.trans ((real_inner_le_norm e (yStar - x)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg e)))
  exact abs_sub_le_iff.mpr ⟨hAB, hBA⟩

/-- **Unraveled pathwise regret bound for inexact OPGM** (Eq. (35)):
for `0 ≤ 1 - μ / L`,
`r t ≤ (1 - μ / L) ^ t * r 0 + ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
  (2 * D_diam * ‖e (τ - 1)‖ + ψ τ)`. -/
theorem opgm_regret_unravel_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D : Set H} {D_diam L μ : ℝ}
    {f : ℕ → H → ℝ} {g : ℕ → H → EReal} {grad : ℕ → H → H} {FStar : ℕ → ℝ}
    {x e : ℕ → H}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hg : ∀ t, IsProperConvexLsc (g t))
    (hpl : ∀ t, IsProximalPLOn D μ (FStar t) (f t) (g t) (grad t) (1 / L))
    (hdiam : ∀ y ∈ D, ∀ z ∈ D, ‖y - z‖ ≤ D_diam)
    (hbdd : ∀ t, BddAbove (pointwiseVariation (fun k z ↦ f k z + (g k z).toReal) t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hx : ∀ t, x t ∈ D) (hx_dom : ∀ t, g t (x t) ≠ ⊤)
    (hyStar : ∀ t,
      ‖TauCeti.proximalMap (g t) ⟨1 / L, div_nonneg zero_le_one (hf t).pos.le⟩
        (x t - (1 / L) • grad t (x t)) - x t‖ ≤ D_diam)
    (hstep : ∀ t, x (t + 1) =
      TauCeti.proximalMap (g t) ⟨1 / L, div_nonneg zero_le_one (hf t).pos.le⟩
        (x t - (1 / L) • (grad t (x t) + e t)))
    (t : ℕ) :
    (f t (x t) + (g t (x t)).toReal) - FStar t ≤
      (1 - μ / L) ^ t * ((f 0 (x 0) + (g 0 (x 0)).toReal) - FStar 0) +
        ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
          (2 * D_diam * ‖e (τ - 1)‖ +
            totalVariation (fun k z ↦ f k z + (g k z).toReal) D FStar τ) := by
  set F : ℕ → H → ℝ := fun k z ↦ f k z + (g k z).toReal
  refine linear_recurrence_unravel (r := fun k ↦ F k (x k) - FStar k)
    (a := fun τ ↦ 2 * D_diam * ‖e (τ - 1)‖ + totalVariation F D FStar τ) hζ (fun k ↦ ?_) t
  simp only [Nat.add_sub_cancel]
  have hL : 0 < L := (hf k).pos
  have hdesc := (hf k).descent_le hconv (hx k) (hx (k + 1))
  set v : H := grad k (x k) + e k
  have hB_eq := proxPLQuantity_one_div_eq_proximalMap (hg k) hL v (x k)
  dsimp only at hB_eq
  rw [← hstep k] at hB_eq
  have hinner_split : ⟪grad k (x k), x (k + 1) - x k⟫ =
      ⟪v, x (k + 1) - x k⟫ - ⟪e k, x (k + 1) - x k⟫ := by
    dsimp only [v]; rw [inner_add_left]; ring
  have hF_step : F k (x (k + 1)) ≤ F k (x k) -
      1 / (2 * L) * proxPLQuantity (g k) v (x k) (1 / L) - ⟪e k, x (k + 1) - x k⟫ := by
    dsimp only [F]
    have hB_term : 1 / (2 * L) * proxPLQuantity (g k) v (x k) (1 / L) =
        -(⟪v, x (k + 1) - x k⟫ + L / 2 * ‖x (k + 1) - x k‖ ^ 2 +
          (g k (x (k + 1))).toReal - (g k (x k)).toReal) := by
      rw [hB_eq]
      field_simp [hL.ne']
    linarith
  have hpert : 1 / (2 * L) *
      |proxPLQuantity (g k) (grad k (x k)) (x k) (1 / L) -
        proxPLQuantity (g k) v (x k) (1 / L)| ≤ ‖e k‖ * D_diam :=
    (opgm_perturbation_le (hg k) hL (x k) (grad k (x k)) (e k)).trans
      (mul_le_mul_of_nonneg_left
        (max_le (hstep k ▸ hdiam (x (k + 1)) (hx (k + 1)) (x k) (hx k)) (hyStar k))
        (norm_nonneg (e k)))
  have hA_minus_B : -proxPLQuantity (g k) v (x k) (1 / L) ≤
      -proxPLQuantity (g k) (grad k (x k)) (x k) (1 / L) +
        |proxPLQuantity (g k) (grad k (x k)) (x k) (1 / L) -
          proxPLQuantity (g k) v (x k) (1 / L)| := by
    have hle := le_abs_self (proxPLQuantity (g k) (grad k (x k)) (x k) (1 / L) -
      proxPLQuantity (g k) v (x k) (1 / L))
    linarith [hle]
  have hpl_k := ((hpl k).2.2 (x k) (hx k) (hx_dom k)).2
  have hcs : -⟪e k, x (k + 1) - x k⟫ ≤ ‖e k‖ * D_diam := by
    have h1 := real_inner_le_norm (-e k) (x (k + 1) - x k)
    rw [inner_neg_left, norm_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hdiam (x (k + 1)) (hx (k + 1)) (x k) (hx k))
      (norm_nonneg (e k)))
  have hFk_sub : F k (x (k + 1)) - FStar k ≤
      (1 - μ / L) * (F k (x k) - FStar k) + 2 * D_diam * ‖e k‖ := by
    dsimp only [F]
    have hmulA := mul_le_mul_of_nonneg_left hA_minus_B (by positivity : 0 ≤ 1 / (2 * L))
    have hmulPL := mul_le_mul_of_nonneg_left hpl_k (by positivity : 0 ≤ 1 / (2 * L))
    have hcoeff : 1 / (2 * L) * (2 * μ * (f k (x k) + (g k (x k)).toReal - FStar k)) =
        (μ / L) * (f k (x k) + (g k (x k)).toReal - FStar k) := by field_simp [hL.ne']
    linarith
  have hvar := pointwiseTotalVariation_le_totalVariation (FStar := FStar)
    (hbdd (k + 1)) (hx (k + 1))
  have hφ : F (k + 1) (x (k + 1)) - F k (x (k + 1)) ≤
      pointwiseVariation F (k + 1) (x (k + 1)) := by
    simpa [pointwiseVariation_def] using le_abs_self (F (k + 1) (x (k + 1)) - F k (x (k + 1)))
  have hσ : FStar k - FStar (k + 1) ≤ optimalVariation FStar (k + 1) := by
    simpa [optimalVariation_def, abs_sub_comm] using le_abs_self (FStar k - FStar (k + 1))
  rw [pointwiseTotalVariation_def] at hvar
  linarith

end PathwiseRecursions

section ExamplesAndWitnesses

/-- **Quadratic / least-squares smoothness witness** (Section 3.2, Example 1):
`f(x) = ‖x - xStar‖ ^ 2 / 2` has `1`-Lipschitz gradient `x ↦ x - xStar` on every set `D`. -/
theorem hasSmoothGradOn_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) (xStar : H) :
    HasSmoothGradOn D 1 (fun x ↦ ‖x - xStar‖ ^ 2 / 2) (fun x ↦ x - xStar) := by
  refine ⟨zero_lt_one, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · have h1 : HasFDerivAt (fun z : H ↦ z - xStar) (ContinuousLinearMap.id ℝ H) x :=
      (hasFDerivAt_id x).sub_const xStar
    have h2 : HasFDerivAt (fun z : H ↦ ‖z - xStar‖ ^ 2 / 2)
        (innerSL ℝ (x - xStar)) x := by
      have hn := ((h1.inner (𝕜 := ℝ) h1).const_mul ((2 : ℝ)⁻¹))
      convert hn using 1
      · ext z
        rw [real_inner_self_eq_norm_sq, div_eq_inv_mul]
      · ext v
        simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
          fderivInnerCLM_apply, innerSL_apply_apply, inner_sub_left, inner_sub_right, smul_eq_mul]
        rw [real_inner_comm v x, real_inner_comm v xStar]
        ring
    exact h2
  · rw [one_mul, sub_sub_sub_cancel_right]

/-- **Quadratic / least-squares PL witness** (Section 3.2, Example 1):
`f(x) = ‖x - xStar‖ ^ 2 / 2` satisfies the PL inequality with `μ = 1` and `fStar = 0` on every
set `D`. -/
theorem isPolyakLojasiewiczOn_half_norm_sq_sub {H : Type*} [SeminormedAddCommGroup H]
    (D : Set H) (xStar : H) :
    IsPolyakLojasiewiczOn D 1 0 (fun x ↦ ‖x - xStar‖ ^ 2 / 2) (fun x ↦ x - xStar) := by
  refine ⟨zero_lt_one, fun x _ ↦ ⟨by positivity, ?_⟩⟩
  simp only [sub_zero]
  linarith [sq_nonneg ‖x - xStar‖]

/-- **Nonconvex PL witness on an open ball** (`TauCeti.plNonconvexWitness` restricted to
`Metric.ball (0 : ℝ) r` for `r > 0`). -/
theorem isPolyakLojasiewiczOn_plNonconvexWitness (r : ℝ) :
    IsPolyakLojasiewiczOn (Metric.ball (0 : ℝ) r) (1 / 32) 0
      TauCeti.plNonconvexWitness (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) :=
  IsPolyakLojasiewiczOn.of_tauCeti TauCeti.isPolyakLojasiewicz_plNonconvexWitness _

end ExamplesAndWitnesses

end Papers.arxiv_2108_03285

end
