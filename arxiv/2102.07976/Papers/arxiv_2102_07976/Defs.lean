module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Pan Mu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A General Descent Aggregation Framework for Gradient-based
   Bi-level Optimization", arXiv:2102.07976 (v3), https://arxiv.org/abs/2102.07976. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Bi-level Descent Aggregation: Problem Formulation and Standing Assumptions

Optimistic bi-level optimization formulation (`eq:blp`, `eq:oblp`, `eq:simple-blp`), value
functions and solution mappings (`lowerSolSet`, `lowerOptVal`, `simpleBilevelSolSet`,
`optimisticVal`, `approxVal`), upper semi-continuity of the optimal lower-level value function
`f*(x)`, upper- and lower-level objective convergence properties (`ULObjConvergence`,
`LLObjConvergence`), uniform level-boundedness (`IsUniformlyLevelBounded`), and standing
smoothness/convexity assumptions (`Assumption1`, `Assumption2`).

## Main declarations

- `Papers.arxiv_2102_07976.lowerSolSet`, `Papers.arxiv_2102_07976.lowerOptVal`,
  `Papers.arxiv_2102_07976.upperSemicontinuousOn_lowerOptVal`
- `Papers.arxiv_2102_07976.simpleBilevelSolSet`, `Papers.arxiv_2102_07976.optimisticVal`,
  `Papers.arxiv_2102_07976.approxVal`
- `Papers.arxiv_2102_07976.ULObjConvergence`, `Papers.arxiv_2102_07976.LLObjConvergence`,
  `Papers.arxiv_2102_07976.IsUniformlyLevelBounded`
- `Papers.arxiv_2102_07976.Assumption1`, `Papers.arxiv_2102_07976.Assumption2`

## Source correspondence

- `bda_final.tex` (`arXiv:2102.07976v3`):
  - Section 1 (``, ``, lines 105–114): optimistic BLO formulation.
  - Section 3 (``, ``, lines 163–170): inner simple
    bi-level subproblem and single-level approximation `φ_K`.
  - Section 4 (``, lines 230–255): Assumption 1, UL/LL objective convergence
    properties, and upper semi-continuity of `f*(x)`.
  - Section 5.3 (line 951): uniform level-boundedness in `y`.
  - Section 6 (``, lines 1007–1009): Assumption 2.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream statement notes.
-/

public section

namespace Papers.arxiv_2102_07976

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Lower-level and optimistic bi-level solution sets and value functions -/

/-- Lower-level unconstrained global minimizer set
`S(x) := argmin_{y ∈ ℝ^m} f(x, y)` (`bda_final.tex`, Eq. (1)). -/
def lowerSolSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | IsMinOn (f x) Set.univ y}

theorem lowerSolSet_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lowerSolSet f x = {y | IsMinOn (f x) Set.univ y} := by rfl

@[simp]
theorem mem_lowerSolSet_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ lowerSolSet f x ↔ ∀ y', f x y ≤ f x y' := by
  simp [lowerSolSet, IsMinOn, IsMinFilter]

theorem mem_lowerSolSet_iff_isMinOn {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ lowerSolSet f x ↔ IsMinOn (f x) Set.univ y := by rfl

/-- `S(x)` is closed whenever `f(x, ·)` is continuous. -/
theorem isClosed_lowerSolSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : Continuous (f x)) :
    IsClosed (lowerSolSet f x) := by
  have h_eq : lowerSolSet f x = ⋂ y' : EuclideanSpace ℝ (Fin m), {y | f x y ≤ f x y'} := by
    ext y; simp
  rw [h_eq]
  exact isClosed_iInter fun y' ↦ isClosed_le hf continuous_const

/-- `S(x)` is convex whenever `f(x, ·)` is convex on `ℝ^m`. -/
theorem convex_lowerSolSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ConvexOn ℝ Set.univ (f x)) :
    Convex ℝ (lowerSolSet f x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_lowerSolSet_iff] at hy₁ hy₂ ⊢
  intro y'
  calc f x (a • y₁ + b • y₂)
      ≤ a * f x y₁ + b * f x y₂ := hf.2 trivial trivial ha hb hab
    _ ≤ a * f x y' + b * f x y' :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁ y') ha)
          (mul_le_mul_of_nonneg_left (hy₂ y') hb)
    _ = f x y' := by rw [← add_mul, hab, one_mul]

/-- First-order optimality characterization of `S(x)` for convex differentiable `f(x, ·)`. -/
theorem mem_lowerSolSet_iff_gradient_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hconv : ConvexOn ℝ Set.univ (f x)) (hdiff : DifferentiableAt ℝ (f x) y) :
    y ∈ lowerSolSet f x ↔ gradient (f x) y = 0 := by
  constructor
  · intro hy
    have hmin : IsLocalMin (f x) y :=
      Filter.eventually_of_mem univ_mem fun z _ ↦ (mem_lowerSolSet_iff.mp hy) z
    have hfderiv : fderiv ℝ (f x) y = 0 := IsLocalMin.fderiv_eq_zero hmin
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).injective
    rw [toDual_gradient, hfderiv, map_zero]
  · intro hgrad
    rw [mem_lowerSolSet_iff]
    intro y'
    have hfd := hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
    have hd : HasFDerivAt (f x) (innerSL ℝ (gradient (f x) y)) y := by
      convert hfd using 1
      ext v
      simp
    have hineq := ConvexOn.add_inner_le_of_hasFDerivAt hconv hd y'
    simpa [hgrad] using hineq

/-- Optimal lower-level objective value `f*(x) := inf_{y ∈ ℝ^m} f(x, y)` (`bda_final.tex`,
Section 4.1–4.2, line 255). -/
noncomputable def lowerOptVal {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ y : EuclideanSpace ℝ (Fin m), f x y

theorem lowerOptVal_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lowerOptVal f x = ⨅ y : EuclideanSpace ℝ (Fin m), f x y := by rfl

theorem lowerOptVal_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hbdd : BddBelow (Set.range (f x)))
    (y : EuclideanSpace ℝ (Fin m)) :
    lowerOptVal f x ≤ f x y := by
  rw [lowerOptVal_def]
  exact ciInf_le hbdd y

theorem le_lowerOptVal {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : ∀ y : EuclideanSpace ℝ (Fin m), c ≤ f x y) :
    c ≤ lowerOptVal f x := by
  rw [lowerOptVal_def]
  exact le_ciInf hc

theorem bddBelow_range_of_lowerSolSet_nonempty {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hne : (lowerSolSet f x).Nonempty) :
    BddBelow (Set.range (f x)) := by
  rcases hne with ⟨y₀, hy₀⟩
  refine ⟨f x y₀, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact mem_lowerSolSet_iff.mp hy₀ y

theorem eq_lowerOptVal_of_mem_lowerSolSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ lowerSolSet f x) :
    f x y = lowerOptVal f x := by
  have hbdd : BddBelow (Set.range (f x)) := bddBelow_range_of_lowerSolSet_nonempty ⟨y, hy⟩
  exact le_antisymm (le_lowerOptVal (mem_lowerSolSet_iff.mp hy)) (lowerOptVal_le hbdd y)

theorem mem_lowerSolSet_iff_eq_lowerOptVal {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hbdd : BddBelow (Set.range (f x)))
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ lowerSolSet f x ↔ f x y = lowerOptVal f x := by
  refine ⟨eq_lowerOptVal_of_mem_lowerSolSet, fun h ↦ ?_⟩
  rw [mem_lowerSolSet_iff]
  intro y'
  rw [h]
  exact lowerOptVal_le hbdd y'

/-- Upper semi-continuity of the optimal lower-level value function `f*(x)` on `X` when `f` is
jointly continuous on `X × ℝ^m` and bounded below in `y` (`bda_final.tex`, Section 4.2,
line 255). -/
theorem upperSemicontinuousOn_lowerOptVal {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hbdd : ∀ x ∈ X, BddBelow (Set.range (f x))) :
    UpperSemicontinuousOn (lowerOptVal f) X := by
  intro x₀ hx₀ c hc
  rw [lowerOptVal_def] at hc
  obtain ⟨y₀, hy₀⟩ := exists_lt_of_ciInf_lt hc
  have hcont : ContinuousOn (fun x ↦ f x y₀) X :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, trivial⟩
  have hev : ∀ᶠ x in 𝓝[X] x₀, f x y₀ < c := (hcont x₀ hx₀).eventually (gt_mem_nhds hy₀)
  filter_upwards [hev, self_mem_nhdsWithin] with x hfx hxX
  exact lt_of_le_of_lt (lowerOptVal_le (hbdd x hxX) y₀) hfx

/-- Optimistic upper-level value function
`φ(x) := inf_{y ∈ Y ∩ S(x)} F(x, y)` (`bda_final.tex`, Eq. (2)). -/
noncomputable def optimisticVal {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (F x '' (Y ∩ lowerSolSet f x))

theorem optimisticVal_def {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    optimisticVal Y F f x = sInf (F x '' (Y ∩ lowerSolSet f x)) := by rfl

/-- Optimal solution set `\hat{S}(x)` of the inner simple bi-level subproblem
`min_{y ∈ Y} F(x, y) s.t. y ∈ S(x)` (`bda_final.tex`, Eq. (7) and Section 5.1, line 455). -/
def simpleBilevelSolSet {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y ∈ Y ∩ lowerSolSet f x | IsMinOn (F x) (Y ∩ lowerSolSet f x) y}

theorem simpleBilevelSolSet_def {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    simpleBilevelSolSet Y F f x =
      {y ∈ Y ∩ lowerSolSet f x | IsMinOn (F x) (Y ∩ lowerSolSet f x) y} := by rfl

@[simp]
theorem mem_simpleBilevelSolSet_iff {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ simpleBilevelSolSet Y F f x ↔
      y ∈ Y ∧ y ∈ lowerSolSet f x ∧
        ∀ y' ∈ Y, y' ∈ lowerSolSet f x → F x y ≤ F x y' := by
  simp only [simpleBilevelSolSet, Set.mem_ofPred_eq, mem_inter_iff, IsMinOn, IsMinFilter,
    eventually_principal, and_assoc]
  exact ⟨fun ⟨hyY, hyS, h⟩ ↦ ⟨hyY, hyS, fun y' hy'Y hy'S ↦ h y' ⟨hy'Y, hy'S⟩⟩,
    fun ⟨hyY, hyS, h⟩ ↦ ⟨hyY, hyS, fun y' ⟨hy'Y, hy'S⟩ ↦ h y' hy'Y hy'S⟩⟩

theorem simpleBilevelSolSet_subset_Y {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    simpleBilevelSolSet Y F f x ⊆ Y :=
  fun _ hy ↦ (mem_simpleBilevelSolSet_iff.mp hy).1

theorem simpleBilevelSolSet_subset_lowerSolSet {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    simpleBilevelSolSet Y F f x ⊆ lowerSolSet f x :=
  fun _ hy ↦ (mem_simpleBilevelSolSet_iff.mp hy).2.1

theorem optimisticVal_le {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hbdd : BddBelow (F x '' (Y ∩ lowerSolSet f x)))
    {y : EuclideanSpace ℝ (Fin m)} (hyY : y ∈ Y) (hyS : y ∈ lowerSolSet f x) :
    optimisticVal Y F f x ≤ F x y := by
  rw [optimisticVal_def]
  exact csInf_le hbdd ⟨y, ⟨hyY, hyS⟩, rfl⟩

theorem le_optimisticVal {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hne : (Y ∩ lowerSolSet f x).Nonempty) {c : ℝ}
    (hc : ∀ y ∈ Y, y ∈ lowerSolSet f x → c ≤ F x y) :
    c ≤ optimisticVal Y F f x := by
  rw [optimisticVal_def]
  apply le_csInf (hne.image (F x))
  rintro _ ⟨y, ⟨hyY, hyS⟩, rfl⟩
  exact hc y hyY hyS

theorem eq_optimisticVal_of_mem_simpleBilevelSolSet {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ simpleBilevelSolSet Y F f x) :
    F x y = optimisticVal Y F f x := by
  obtain ⟨hyY, hyS, hmin⟩ := mem_simpleBilevelSolSet_iff.mp hy
  have hbdd : BddBelow (F x '' (Y ∩ lowerSolSet f x)) := by
    refine ⟨F x y, ?_⟩
    rintro _ ⟨y', ⟨hy'Y, hy'S⟩, rfl⟩
    exact hmin y' hy'Y hy'S
  exact le_antisymm (le_optimisticVal ⟨y, hyY, hyS⟩ hmin) (optimisticVal_le hbdd hyY hyS)

theorem mem_simpleBilevelSolSet_iff_eq_optimisticVal {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hbdd : BddBelow (F x '' (Y ∩ lowerSolSet f x)))
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ simpleBilevelSolSet Y F f x ↔
      y ∈ Y ∧ y ∈ lowerSolSet f x ∧ F x y = optimisticVal Y F f x := by
  refine ⟨fun hy ↦ ⟨(mem_simpleBilevelSolSet_iff.mp hy).1,
    (mem_simpleBilevelSolSet_iff.mp hy).2.1, eq_optimisticVal_of_mem_simpleBilevelSolSet hy⟩, ?_⟩
  rintro ⟨hyY, hyS, heq⟩
  rw [mem_simpleBilevelSolSet_iff]
  refine ⟨hyY, hyS, fun y' hy'Y hy'S ↦ ?_⟩
  rw [heq]
  exact optimisticVal_le hbdd hy'Y hy'S

theorem isClosed_simpleBilevelSolSet {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hY : IsClosed Y) (hF : Continuous (F x)) (hf : Continuous (f x)) :
    IsClosed (simpleBilevelSolSet Y F f x) := by
  have hYS : IsClosed (Y ∩ lowerSolSet f x) := hY.inter (isClosed_lowerSolSet hf)
  have h_eq : simpleBilevelSolSet Y F f x =
      (Y ∩ lowerSolSet f x) ∩
        ⋂ y' : ↥(Y ∩ lowerSolSet f x), {y | F x y ≤ F x y'.1} := by
    ext y
    simp only [mem_simpleBilevelSolSet_iff, mem_inter_iff, mem_iInter, Subtype.forall,
      Set.mem_ofPred_eq]
    tauto
  rw [h_eq]
  exact hYS.inter (isClosed_iInter fun _ ↦ isClosed_le hF continuous_const)

theorem convex_simpleBilevelSolSet {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hY : Convex ℝ Y) (hF : ConvexOn ℝ Set.univ (F x)) (hf : ConvexOn ℝ Set.univ (f x)) :
    Convex ℝ (simpleBilevelSolSet Y F f x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  obtain ⟨hy₁Y, hy₁S, h₁⟩ := mem_simpleBilevelSolSet_iff.mp hy₁
  obtain ⟨hy₂Y, hy₂S, h₂⟩ := mem_simpleBilevelSolSet_iff.mp hy₂
  rw [mem_simpleBilevelSolSet_iff]
  refine ⟨hY hy₁Y hy₂Y ha hb hab, convex_lowerSolSet hf hy₁S hy₂S ha hb hab, fun y' hy'Y hy'S ↦ ?_⟩
  calc F x (a • y₁ + b • y₂)
      ≤ a * F x y₁ + b * F x y₂ := hF.2 trivial trivial ha hb hab
    _ ≤ a * F x y' + b * F x y' :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ y' hy'Y hy'S) ha)
          (mul_le_mul_of_nonneg_left (h₂ y' hy'Y hy'S) hb)
    _ = F x y' := by rw [← add_mul, hab, one_mul]

theorem isCompact_simpleBilevelSolSet {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hY : IsCompact Y) (hF : Continuous (F x)) (hf : Continuous (f x)) :
    IsCompact (simpleBilevelSolSet Y F f x) :=
  hY.of_isClosed_subset (isClosed_simpleBilevelSolSet hY.isClosed hF hf)
    simpleBilevelSolSet_subset_Y

/-- Approximated single-level upper-level objective
`φ_K(x) := F(x, y_K(x))` (`bda_final.tex`, Section 2, line 146, and Eq. (6)). -/
def approxVal {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  F x (ySeq K x)

theorem approxVal_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    approxVal F ySeq K x = F x (ySeq K x) := by rfl

@[simp]
theorem approxVal_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    approxVal F ySeq K x = F x (ySeq K x) := by rfl

/-! ### Standing assumptions, convergence properties, and uniform level-boundedness -/

/-- **UL objective convergence property** (`bda_final.tex`, Section 4.1, item (1), line 238):
for every `x ∈ X`, `lim_{K → ∞} φ_K(x) = φ(x)`. -/
def ULObjConvergence {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x ∈ X, Tendsto (fun K ↦ approxVal F ySeq K x) atTop (𝓝 (optimisticVal Y F f x))

theorem ulObjConvergence_def {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    ULObjConvergence X Y F f ySeq =
      (∀ x ∈ X, Tendsto (fun K ↦ approxVal F ySeq K x) atTop (𝓝 (optimisticVal Y F f x))) := by
  rfl

@[simp]
theorem ulObjConvergence_iff {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    ULObjConvergence X Y F f ySeq ↔
      ∀ x ∈ X, Tendsto (fun K ↦ approxVal F ySeq K x) atTop (𝓝 (optimisticVal Y F f x)) := by
  rfl

/-- **LL objective convergence property** (`bda_final.tex`, Section 4.1, item (2), line 242):
`{y_K(x)}` is uniformly bounded on `X`, and for every `ε > 0`, eventually for large `K`,
`f(x, y_K(x)) - f*(x) ≤ ε` uniformly over all `x ∈ X`. -/
def LLObjConvergence {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∃ R : ℝ, ∀ K : ℕ, ∀ x ∈ X, ‖ySeq K x‖ ≤ R) ∧
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ < K → ∀ x ∈ X,
      f x (ySeq K x) - lowerOptVal f x ≤ ε

theorem llObjConvergence_def {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    LLObjConvergence X f ySeq =
      ((∃ R : ℝ, ∀ K : ℕ, ∀ x ∈ X, ‖ySeq K x‖ ≤ R) ∧
        ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ < K → ∀ x ∈ X,
          f x (ySeq K x) - lowerOptVal f x ≤ ε) := by rfl

@[simp]
theorem llObjConvergence_iff {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    LLObjConvergence X f ySeq ↔
      (∃ R : ℝ, ∀ K : ℕ, ∀ x ∈ X, ‖ySeq K x‖ ≤ R) ∧
        ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ < K → ∀ x ∈ X,
          f x (ySeq K x) - lowerOptVal f x ≤ ε := by rfl

/-- Uniform level-boundedness of `f(x, y)` in `y` uniformly in `x ∈ X`
(Rockafellar–Wets Definition 1.16; `bda_final.tex`, Theorem 6, line 951): for every level `α ∈ ℝ`,
the union over `x ∈ X` of sublevel sets `{y | f(x, y) ≤ α}` is bounded in `ℝ^m`. -/
def IsUniformlyLevelBounded {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ α : ℝ, Bornology.IsBounded {y : EuclideanSpace ℝ (Fin m) | ∃ x ∈ X, f x y ≤ α}

theorem isUniformlyLevelBounded_def {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsUniformlyLevelBounded X f =
      (∀ α : ℝ, Bornology.IsBounded {y : EuclideanSpace ℝ (Fin m) | ∃ x ∈ X, f x y ≤ α}) := by
  rfl

@[simp]
theorem isUniformlyLevelBounded_iff {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} :
    IsUniformlyLevelBounded X f ↔
      ∀ α : ℝ, Bornology.IsBounded {y : EuclideanSpace ℝ (Fin m) | ∃ x ∈ X, f x y ≤ α} := by
  rfl

theorem IsUniformlyLevelBounded.exists_norm_le {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hlb : IsUniformlyLevelBounded X f) (α : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin m), f x y ≤ α → ‖y‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isUniformlyLevelBounded_iff.mp hlb α).exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun x hx y hxy ↦
    (hR y ⟨x, hx, hxy⟩).trans (le_max_left _ _)⟩

/-- A continuous function `f` on `X × ℝ^m` with `X` compact that is level-bounded in `y`
uniformly in `x ∈ X` is uniformly bounded below on `X × ℝ^m` (`bda_final.tex`, line 969). -/
theorem IsUniformlyLevelBounded.exists_lower_bound {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hlb : IsUniformlyLevelBounded X f) (hX : IsCompact X)
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ)) :
    ∃ m₀ : ℝ, ∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin m), m₀ ≤ f x y := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  have hcont0 : ContinuousOn (fun x ↦ f x 0) X :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, trivial⟩
  obtain ⟨xMax, _, _⟩ := hX.exists_isMaxOn hXne hcont0
  set α₀ : ℝ := f xMax 0
  obtain ⟨R, hR0, hR⟩ := hlb.exists_norm_le α₀
  have hcomp_prod : IsCompact (X ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
    hX.prod (isCompact_closedBall 0 R)
  have hne_prod : (X ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R).Nonempty :=
    hXne.prod ⟨0, Metric.mem_closedBall_self hR0⟩
  have hf_sub : ContinuousOn (Function.uncurry f)
      (X ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
    hf.mono (Set.prod_mono Subset.rfl (subset_univ _))
  obtain ⟨pMin, _, hpMin⟩ := hcomp_prod.exists_isMinOn hne_prod hf_sub
  refine ⟨min α₀ (Function.uncurry f pMin), fun x hx y ↦ ?_⟩
  by_cases hle : f x y ≤ α₀
  · have hyB : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
      simpa [Metric.mem_closedBall] using hR x hx y hle
    exact (min_le_right _ _).trans (isMinOn_iff.mp hpMin (x, y) ⟨hx, hyB⟩)
  · exact (min_le_left _ _).trans (le_of_not_ge hle)

/-- **Assumption 1** (``, `bda_final.tex`, lines 230–232):
`F(x, y)`, `∇_y F(x, y)`, `f(x, y)`, and `∇_y f(x, y)` are continuous on `X × ℝ^m`; for every
`x ∈ X`, `F(x, ·)` is `L_F`-smooth, convex, and bounded below by `M₀`, and `f(x, ·)` is
`L_f`-smooth and convex. -/
def Assumption1 {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (L_F L_f M₀ : ℝ) : Prop :=
  ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
    gradient (F p.1) p.2) (X ×ˢ Set.univ) ∧
  ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
    gradient (f p.1) p.2) (X ×ˢ Set.univ) ∧
  (∀ x ∈ X, TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x))) ∧
  (∀ x ∈ X, ConvexOn ℝ Set.univ (F x)) ∧
  (∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin m), M₀ ≤ F x y) ∧
  (∀ x ∈ X, TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x))) ∧
  (∀ x ∈ X, ConvexOn ℝ Set.univ (f x))

theorem assumption1_def {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (L_F L_f M₀ : ℝ) :
    Assumption1 X F f L_F L_f M₀ =
      (ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        gradient (F p.1) p.2) (X ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        gradient (f p.1) p.2) (X ×ˢ Set.univ) ∧
      (∀ x ∈ X, TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x))) ∧
      (∀ x ∈ X, ConvexOn ℝ Set.univ (F x)) ∧
      (∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin m), M₀ ≤ F x y) ∧
      (∀ x ∈ X, TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x))) ∧
      (∀ x ∈ X, ConvexOn ℝ Set.univ (f x))) := by rfl

@[simp]
theorem assumption1_iff {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} :
    Assumption1 X F f L_F L_f M₀ ↔
      ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        gradient (F p.1) p.2) (X ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        gradient (f p.1) p.2) (X ×ˢ Set.univ) ∧
      (∀ x ∈ X, TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x))) ∧
      (∀ x ∈ X, ConvexOn ℝ Set.univ (F x)) ∧
      (∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin m), M₀ ≤ F x y) ∧
      (∀ x ∈ X, TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x))) ∧
      (∀ x ∈ X, ConvexOn ℝ Set.univ (f x)) := by rfl

theorem Assumption1.continuousOn_F {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀) :
    ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ) := by exact h.1

theorem Assumption1.continuousOn_gradF {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      gradient (F p.1) p.2) (X ×ˢ Set.univ) := by exact h.2.1

theorem Assumption1.continuousOn_f {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀) :
    ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ) := by exact h.2.2.1

theorem Assumption1.continuousOn_gradf {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      gradient (f p.1) p.2) (X ×ˢ Set.univ) := by exact h.2.2.2.1

theorem Assumption1.smooth_F {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)) := by exact h.2.2.2.2.1 x hx

theorem Assumption1.convex_F {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ConvexOn ℝ Set.univ (F x) := by exact h.2.2.2.2.2.1 x hx

theorem Assumption1.lower_bound_F {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (y : EuclideanSpace ℝ (Fin m)) :
    M₀ ≤ F x y := by exact h.2.2.2.2.2.2.1 x hx y

theorem Assumption1.smooth_f {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)) := by exact h.2.2.2.2.2.2.2.1 x hx

theorem Assumption1.convex_f {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ : ℝ} (h : Assumption1 X F f L_F L_f M₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ConvexOn ℝ Set.univ (f x) := by exact h.2.2.2.2.2.2.2.2 x hx

/-- **Assumption 2** (``, `bda_final.tex`, lines 1007–1009):
`F` and `f` are both twice continuously differentiable on `ℝ^n × ℝ^m`, and for every `x ∈ X`,
`f(x, ·) : ℝ^m → ℝ` is `σ`-strongly convex (`σ > 0`). -/
def Assumption2 {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : ℝ) : Prop :=
  0 < σ ∧
  ContDiff ℝ 2 (Function.uncurry F) ∧
  ContDiff ℝ 2 (Function.uncurry f) ∧
  ∀ x ∈ X, StrongConvexOn Set.univ σ (f x)

theorem assumption2_def {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : ℝ) :
    Assumption2 X F f σ =
      (0 < σ ∧
      ContDiff ℝ 2 (Function.uncurry F) ∧
      ContDiff ℝ 2 (Function.uncurry f) ∧
      ∀ x ∈ X, StrongConvexOn Set.univ σ (f x)) := by rfl

@[simp]
theorem assumption2_iff {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {σ : ℝ} :
    Assumption2 X F f σ ↔
      0 < σ ∧
      ContDiff ℝ 2 (Function.uncurry F) ∧
      ContDiff ℝ 2 (Function.uncurry f) ∧
      ∀ x ∈ X, StrongConvexOn Set.univ σ (f x) := by rfl

theorem Assumption2.sigma_pos {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {σ : ℝ} (h : Assumption2 X F f σ) : 0 < σ := by exact h.1

theorem Assumption2.contDiff_F {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {σ : ℝ} (h : Assumption2 X F f σ) : ContDiff ℝ 2 (Function.uncurry F) := by exact h.2.1

theorem Assumption2.contDiff_f {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {σ : ℝ} (h : Assumption2 X F f σ) : ContDiff ℝ 2 (Function.uncurry f) := by exact h.2.2.1

theorem Assumption2.strongConvex_f {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {σ : ℝ} (h : Assumption2 X F f σ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    StrongConvexOn Set.univ σ (f x) := by exact h.2.2.2 x hx

end Papers.arxiv_2102_07976
