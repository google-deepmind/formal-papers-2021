module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu
   Meng, Zhouchen Lin, "Investigating Bi-Level Optimization for Learning and Vision from a
   Unified Perspective: A Survey and Beyond", arXiv:2101.11517 (v3),
   https://arxiv.org/abs/2101.11517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.Compact

/-!
# Bi-Level Optimization Formulations, Best-Response Reformulations, and Hypergradient Calculus

Core definitions and foundational equivalences for parametric bi-level optimization (BLO) on
canonical topological, metric, and real Hilbert spaces, formalized under standard Lean axioms:

1. **Lower-level value function and solution mapping**: `llValueFn`, `llSolSet`, and
   `IsBilevelFeasible`, together with Weierstrass attainment on compact domains.
2. **Singleton, optimistic, and pessimistic BLO formulations**: `IsLLSingleton`,
   `optimisticISBSolSet`, `pessimisticISBSolSet`, `optimisticValueFn`, `pessimisticValueFn`,
   and `brValueFn`, proving the equivalence between nested two-level optimization and single-level
   value-function reformulations, as well as collapse of optimistic and pessimistic formulations
   under the lower-level singleton (LLS) condition.
3. **Direct, indirect, and total hypergradient decomposition**: `partialGradX`, `partialGradY`,
   `hessYY`, `hessYX`, `hessXY`, `directGradX`, `indirectGrad`, and `totalHypergrad`, proving the
   Hilbert-space chain-rule decomposition of the composite upper-level objective `F(x, y*(x))`.

## Main declarations

- `Papers.«arxiv-2101.11517».llValueFn`, `Papers.«arxiv-2101.11517».llSolSet`,
  `Papers.«arxiv-2101.11517».IsBilevelFeasible`
- `Papers.«arxiv-2101.11517».IsLLSingleton`, `Papers.«arxiv-2101.11517».optimisticISBSolSet`,
  `Papers.«arxiv-2101.11517».pessimisticISBSolSet`
- `Papers.«arxiv-2101.11517».optimisticValueFn`, `Papers.«arxiv-2101.11517».pessimisticValueFn`,
  `Papers.«arxiv-2101.11517».brValueFn`
- `Papers.«arxiv-2101.11517».brValueFn_eq_optimisticValueFn`,
  `Papers.«arxiv-2101.11517».brValueFn_eq_pessimisticValueFn`,
  `Papers.«arxiv-2101.11517».isMinOn_optimistic_bilevel_iff`,
  `Papers.«arxiv-2101.11517».isMinOn_pessimistic_bilevel_iff`,
  `Papers.«arxiv-2101.11517».optimisticValueFn_eq_pessimisticValueFn_of_singleton`
- `Papers.«arxiv-2101.11517».partialGradX`, `Papers.«arxiv-2101.11517».partialGradY`,
  `Papers.«arxiv-2101.11517».hessYY`, `Papers.«arxiv-2101.11517».hessYX`,
  `Papers.«arxiv-2101.11517».hessXY`
- `Papers.«arxiv-2101.11517».directGradX`, `Papers.«arxiv-2101.11517».indirectGrad`,
  `Papers.«arxiv-2101.11517».totalHypergrad`, `Papers.«arxiv-2101.11517».hasGradientAt_brValueFn`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section II (`Eqs. (1)–(2)`): `llValueFn`, `llSolSet`, `IsBilevelFeasible`.
- Sections IV-A–IV-B (`Eqs. (3)–(8)`): `IsLLSingleton`, `optimisticISBSolSet`,
  `pessimisticISBSolSet`, `optimisticValueFn`, `pessimisticValueFn`, `brValueFn`,
  `brValueFn_eq_optimisticValueFn`, `brValueFn_eq_pessimisticValueFn`,
  `isMinOn_optimistic_bilevel_iff`, `isMinOn_pessimistic_bilevel_iff`,
  `optimisticValueFn_eq_pessimisticValueFn_of_singleton`.
- Section IV-C (`Eqs. (9)–(10)`): `directGradX`, `indirectGrad`, `totalHypergrad`,
  `hasGradientAt_brValueFn`, `gradient_brValueFn_eq_totalHypergrad`.
-/

public section

namespace Papers.arxiv_2101_11517

open scoped RealInnerProductSpace Topology

/-! ### 1. Parametric Lower-Level Optimization and Bilevel Feasibility -/

section Formulations

variable {U V : Type*}

/-- Lower-level value function `ψ(x) = inf_{y ∈ Y} f(x, y)` of a parametric optimization problem. -/
noncomputable def llValueFn (f : U → V → ℝ) (Y : Set V) (x : U) : ℝ :=
  sInf ((f x) '' Y)

lemma llValueFn_def (f : U → V → ℝ) (Y : Set V) (x : U) :
    llValueFn f Y x = sInf ((f x) '' Y) := by rfl

/-- Solution set `S(x) = {y ∈ Y | f(x, y) ≤ ψ(x)}` of the lower-level subproblem at `x`. -/
def llSolSet (f : U → V → ℝ) (Y : Set V) (x : U) : Set V :=
  {y ∈ Y | f x y ≤ llValueFn f Y x}

lemma llSolSet_def (f : U → V → ℝ) (Y : Set V) (x : U) :
    llSolSet f Y x = {y ∈ Y | f x y ≤ llValueFn f Y x} := by rfl

@[simp]
lemma mem_llSolSet_iff {f : U → V → ℝ} {Y : Set V} {x : U} {y : V} :
    y ∈ llSolSet f Y x ↔ y ∈ Y ∧ f x y ≤ llValueFn f Y x := by rfl

lemma llSolSet_subset (f : U → V → ℝ) (Y : Set V) (x : U) :
    llSolSet f Y x ⊆ Y := fun _ hy ↦ (mem_llSolSet_iff.mp hy).1

/-- When `f(x, ·)` is bounded below on `Y`, lower-level optimality `y ∈ llSolSet f Y x` coincides
with `y ∈ Y ∧ IsMinOn (f x) Y y`. -/
theorem mem_llSolSet_iff_isMinOn {f : U → V → ℝ} {Y : Set V} {x : U} {y : V}
    (hbdd : BddBelow ((f x) '' Y)) :
    y ∈ llSolSet f Y x ↔ y ∈ Y ∧ IsMinOn (f x) Y y := by
  rw [mem_llSolSet_iff, llValueFn_def]
  constructor
  · rintro ⟨hyY, hle⟩
    refine ⟨hyY, fun y' hy' ↦ hle.trans ?_⟩
    exact csInf_le hbdd ⟨y', hy', rfl⟩
  · rintro ⟨hyY, hmin⟩
    refine ⟨hyY, le_csInf ⟨f x y, y, hyY, rfl⟩ ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact hmin hy'

/-- Every point `y ∈ llSolSet f Y x` satisfies the exact value identity `f(x, y) = ψ(x)` when
`f(x, ·)` is bounded below on `Y`. -/
theorem eval_eq_llValueFn_of_mem_llSolSet {f : U → V → ℝ} {Y : Set V} {x : U} {y : V}
    (hbdd : BddBelow ((f x) '' Y)) (hy : y ∈ llSolSet f Y x) :
    f x y = llValueFn f Y x := by
  rw [mem_llSolSet_iff] at hy
  exact le_antisymm hy.2 (by rw [llValueFn_def]; exact csInf_le hbdd ⟨y, hy.1, rfl⟩)

/-- Bilevel feasibility of a pair `(x, y)`: `x ∈ X` and `y ∈ S(x)`. -/
def IsBilevelFeasible (f : U → V → ℝ) (X : Set U) (Y : Set V) (x : U) (y : V) : Prop :=
  x ∈ X ∧ y ∈ llSolSet f Y x

lemma isBilevelFeasible_def (f : U → V → ℝ) (X : Set U) (Y : Set V) (x : U) (y : V) :
    IsBilevelFeasible f X Y x y = (x ∈ X ∧ y ∈ llSolSet f Y x) := by rfl

@[simp]
lemma isBilevelFeasible_iff {f : U → V → ℝ} {X : Set U} {Y : Set V} {x : U} {y : V} :
    IsBilevelFeasible f X Y x y ↔ x ∈ X ∧ y ∈ llSolSet f Y x := by rfl

/-- Lower-Level Singleton (LLS) property on `X`: for every `x ∈ X`, `S(x)` has a unique element. -/
def IsLLSingleton (f : U → V → ℝ) (X : Set U) (Y : Set V) : Prop :=
  ∀ x ∈ X, ∃ y, llSolSet f Y x = {y}

lemma isLLSingleton_def (f : U → V → ℝ) (X : Set U) (Y : Set V) :
    IsLLSingleton f X Y = (∀ x ∈ X, ∃ y, llSolSet f Y x = {y}) := by rfl

@[simp]
lemma isLLSingleton_iff {f : U → V → ℝ} {X : Set U} {Y : Set V} :
    IsLLSingleton f X Y ↔ ∀ x ∈ X, ∃ y, llSolSet f Y x = {y} := by rfl

/-- Optimistic Inner Simple Bi-level (ISB) solution set `S̃_opt(x) = argmin_{y ∈ S(x)} F(x, y)`. -/
def optimisticISBSolSet (F f : U → V → ℝ) (Y : Set V) (x : U) : Set V :=
  {y ∈ llSolSet f Y x | IsMinOn (F x) (llSolSet f Y x) y}

lemma optimisticISBSolSet_def (F f : U → V → ℝ) (Y : Set V) (x : U) :
    optimisticISBSolSet F f Y x = {y ∈ llSolSet f Y x | IsMinOn (F x) (llSolSet f Y x) y} := by
  rfl

@[simp]
lemma mem_optimisticISBSolSet_iff {F f : U → V → ℝ} {Y : Set V} {x : U} {y : V} :
    y ∈ optimisticISBSolSet F f Y x ↔ y ∈ llSolSet f Y x ∧ IsMinOn (F x) (llSolSet f Y x) y := by
  rfl

lemma optimisticISBSolSet_subset_llSolSet (F f : U → V → ℝ) (Y : Set V) (x : U) :
    optimisticISBSolSet F f Y x ⊆ llSolSet f Y x :=
  fun _ hy ↦ (mem_optimisticISBSolSet_iff.mp hy).1

/-- Pessimistic Inner Simple Bi-level (ISB) solution set `S̃_pes(x) = argmax_{y ∈ S(x)} F(x, y)`. -/
def pessimisticISBSolSet (F f : U → V → ℝ) (Y : Set V) (x : U) : Set V :=
  {y ∈ llSolSet f Y x | IsMaxOn (F x) (llSolSet f Y x) y}

lemma pessimisticISBSolSet_def (F f : U → V → ℝ) (Y : Set V) (x : U) :
    pessimisticISBSolSet F f Y x = {y ∈ llSolSet f Y x | IsMaxOn (F x) (llSolSet f Y x) y} := by
  rfl

@[simp]
lemma mem_pessimisticISBSolSet_iff {F f : U → V → ℝ} {Y : Set V} {x : U} {y : V} :
    y ∈ pessimisticISBSolSet F f Y x ↔ y ∈ llSolSet f Y x ∧ IsMaxOn (F x) (llSolSet f Y x) y := by
  rfl

/-- Optimistic upper-level value function `φ_opt(x) = inf_{y ∈ S(x)} F(x, y)`. -/
noncomputable def optimisticValueFn (F f : U → V → ℝ) (Y : Set V) (x : U) : ℝ :=
  sInf ((F x) '' llSolSet f Y x)

lemma optimisticValueFn_def (F f : U → V → ℝ) (Y : Set V) (x : U) :
    optimisticValueFn F f Y x = sInf ((F x) '' llSolSet f Y x) := by rfl

/-- Pessimistic upper-level value function `φ_pes(x) = sup_{y ∈ S(x)} F(x, y)`. -/
noncomputable def pessimisticValueFn (F f : U → V → ℝ) (Y : Set V) (x : U) : ℝ :=
  sSup ((F x) '' llSolSet f Y x)

lemma pessimisticValueFn_def (F f : U → V → ℝ) (Y : Set V) (x : U) :
    pessimisticValueFn F f Y x = sSup ((F x) '' llSolSet f Y x) := by rfl

/-- Composite single-level objective `φ(x) = F(x, y*(x))` induced by a best-response mapping
`y* : U → V`. -/
def brValueFn (F : U → V → ℝ) (yStar : U → V) (x : U) : ℝ :=
  F x (yStar x)

lemma brValueFn_def (F : U → V → ℝ) (yStar : U → V) (x : U) :
    brValueFn F yStar x = F x (yStar x) := by rfl

@[simp]
lemma brValueFn_apply (F : U → V → ℝ) (yStar : U → V) (x : U) :
    brValueFn F yStar x = F x (yStar x) := by rfl

/-- Any optimistic ISB solution `y ∈ S̃_opt(x)` attains the optimistic upper-level value
`F(x, y) = φ_opt(x)`. -/
theorem eval_eq_optimisticValueFn_of_mem {F f : U → V → ℝ} {Y : Set V} {x : U} {y : V}
    (hy : y ∈ optimisticISBSolSet F f Y x) :
    F x y = optimisticValueFn F f Y x := by
  rw [mem_optimisticISBSolSet_iff] at hy
  rw [optimisticValueFn_def]
  have hbdd : BddBelow ((F x) '' llSolSet f Y x) := by
    refine ⟨F x y, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact hy.2 hy'
  refine le_antisymm ?_ (csInf_le hbdd ⟨y, hy.1, rfl⟩)
  refine le_csInf ⟨F x y, y, hy.1, rfl⟩ ?_
  rintro _ ⟨y', hy', rfl⟩
  exact hy.2 hy'

/-- Any pessimistic ISB solution `y ∈ S̃_pes(x)` attains the pessimistic upper-level value
`F(x, y) = φ_pes(x)`. -/
theorem eval_eq_pessimisticValueFn_of_mem {F f : U → V → ℝ} {Y : Set V} {x : U} {y : V}
    (hy : y ∈ pessimisticISBSolSet F f Y x) :
    F x y = pessimisticValueFn F f Y x := by
  rw [mem_pessimisticISBSolSet_iff] at hy
  rw [pessimisticValueFn_def]
  have hbdd : BddAbove ((F x) '' llSolSet f Y x) := by
    refine ⟨F x y, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact hy.2 hy'
  refine le_antisymm (le_csSup hbdd ⟨y, hy.1, rfl⟩) ?_
  refine csSup_le ⟨F x y, y, hy.1, rfl⟩ ?_
  rintro _ ⟨y', hy', rfl⟩
  exact hy.2 hy'

/-- Best-response single-level reformulation in the optimistic setting: for any selector
`y*(x) ∈ S̃_opt(x)`, `brValueFn F y* x = optimisticValueFn F f Y x`. -/
theorem brValueFn_eq_optimisticValueFn {F f : U → V → ℝ} {Y : Set V} {yStar : U → V} {x : U}
    (hy : yStar x ∈ optimisticISBSolSet F f Y x) :
    brValueFn F yStar x = optimisticValueFn F f Y x := by
  rw [brValueFn_apply]
  exact eval_eq_optimisticValueFn_of_mem hy

/-- Best-response single-level reformulation in the pessimistic setting: for any selector
`y*(x) ∈ S̃_pes(x)`, `brValueFn F y* x = pessimisticValueFn F f Y x`. -/
theorem brValueFn_eq_pessimisticValueFn {F f : U → V → ℝ} {Y : Set V} {yStar : U → V} {x : U}
    (hy : yStar x ∈ pessimisticISBSolSet F f Y x) :
    brValueFn F yStar x = pessimisticValueFn F f Y x := by
  rw [brValueFn_apply]
  exact eval_eq_pessimisticValueFn_of_mem hy

/-- Equivalence of optimistic two-level minimization over bilevel-feasible pairs `(x, y)` and
single-level minimization of `optimisticValueFn F f Y` over `X` whenever `S̃_opt(x)` is nonempty
on `X`. -/
theorem isMinOn_optimistic_bilevel_iff {F f : U → V → ℝ} {X : Set U} {Y : Set V}
    (hisb : ∀ x ∈ X, (optimisticISBSolSet F f Y x).Nonempty) {x₀ : U} {y₀ : V} :
    (IsBilevelFeasible f X Y x₀ y₀ ∧
      ∀ x y, IsBilevelFeasible f X Y x y → F x₀ y₀ ≤ F x y) ↔
      (x₀ ∈ X ∧ y₀ ∈ optimisticISBSolSet F f Y x₀ ∧
        IsMinOn (optimisticValueFn F f Y) X x₀) := by
  constructor
  · rintro ⟨hfeas₀, hmin⟩
    rw [isBilevelFeasible_iff] at hfeas₀
    rcases hfeas₀ with ⟨hx₀, hy₀⟩
    have hy₀_isb : y₀ ∈ optimisticISBSolSet F f Y x₀ :=
      mem_optimisticISBSolSet_iff.mpr
        ⟨hy₀, fun y hy ↦ hmin x₀ y (isBilevelFeasible_iff.mpr ⟨hx₀, hy⟩)⟩
    refine ⟨hx₀, hy₀_isb, fun x hx ↦ ?_⟩
    change optimisticValueFn F f Y x₀ ≤ optimisticValueFn F f Y x
    obtain ⟨yx, hyx⟩ := hisb x hx
    rw [← eval_eq_optimisticValueFn_of_mem hy₀_isb, ← eval_eq_optimisticValueFn_of_mem hyx]
    exact hmin x yx (isBilevelFeasible_iff.mpr ⟨hx, (mem_optimisticISBSolSet_iff.mp hyx).1⟩)
  · rintro ⟨hx₀, hy₀_isb, hmin⟩
    refine ⟨isBilevelFeasible_iff.mpr ⟨hx₀, (mem_optimisticISBSolSet_iff.mp hy₀_isb).1⟩,
      fun x y hfeas ↦ ?_⟩
    rw [isBilevelFeasible_iff] at hfeas
    rcases hfeas with ⟨hx, hy⟩
    obtain ⟨yx, hyx⟩ := hisb x hx
    calc
      F x₀ y₀ = optimisticValueFn F f Y x₀ := eval_eq_optimisticValueFn_of_mem hy₀_isb
      _ ≤ optimisticValueFn F f Y x := hmin hx
      _ = F x yx := (eval_eq_optimisticValueFn_of_mem hyx).symm
      _ ≤ F x y := (mem_optimisticISBSolSet_iff.mp hyx).2 hy

/-- Equivalence of pessimistic min-max bilevel optimality and single-level minimization of
`pessimisticValueFn F f Y` over `X` whenever `S̃_pes(x)` is nonempty on `X`. -/
theorem isMinOn_pessimistic_bilevel_iff {F f : U → V → ℝ} {X : Set U} {Y : Set V}
    (hisb : ∀ x ∈ X, (pessimisticISBSolSet F f Y x).Nonempty) {x₀ : U} {y₀ : V} :
    (x₀ ∈ X ∧ y₀ ∈ pessimisticISBSolSet F f Y x₀ ∧
      ∀ x ∈ X, ∃ y ∈ llSolSet f Y x, F x₀ y₀ ≤ F x y) ↔
      (x₀ ∈ X ∧ y₀ ∈ pessimisticISBSolSet F f Y x₀ ∧
        IsMinOn (pessimisticValueFn F f Y) X x₀) := by
  constructor
  · rintro ⟨hx₀, hy₀_pes, hminmax⟩
    refine ⟨hx₀, hy₀_pes, fun x hx ↦ ?_⟩
    change pessimisticValueFn F f Y x₀ ≤ pessimisticValueFn F f Y x
    obtain ⟨y, hyS, hle⟩ := hminmax x hx
    obtain ⟨yx, hyx⟩ := hisb x hx
    calc
      pessimisticValueFn F f Y x₀ = F x₀ y₀ := (eval_eq_pessimisticValueFn_of_mem hy₀_pes).symm
      _ ≤ F x y := hle
      _ ≤ F x yx := (mem_pessimisticISBSolSet_iff.mp hyx).2 hyS
      _ = pessimisticValueFn F f Y x := eval_eq_pessimisticValueFn_of_mem hyx
  · rintro ⟨hx₀, hy₀_pes, hmin⟩
    refine ⟨hx₀, hy₀_pes, fun x hx ↦ ?_⟩
    obtain ⟨yx, hyx⟩ := hisb x hx
    refine ⟨yx, (mem_pessimisticISBSolSet_iff.mp hyx).1, ?_⟩
    calc
      F x₀ y₀ = pessimisticValueFn F f Y x₀ := eval_eq_pessimisticValueFn_of_mem hy₀_pes
      _ ≤ pessimisticValueFn F f Y x := hmin hx
      _ = F x yx := (eval_eq_pessimisticValueFn_of_mem hyx).symm

/-- Under the Lower-Level Singleton condition, both ISB solution sets equal `{y*(x)}` and the
optimistic, pessimistic, and best-response value functions coincide on `X`. -/
theorem optimisticValueFn_eq_pessimisticValueFn_of_singleton {F f : U → V → ℝ}
    {X : Set U} {Y : Set V} {yStar : U → V}
    (hlls : ∀ x ∈ X, llSolSet f Y x = {yStar x}) {x : U} (hx : x ∈ X) :
    optimisticISBSolSet F f Y x = {yStar x} ∧
      pessimisticISBSolSet F f Y x = {yStar x} ∧
      optimisticValueFn F f Y x = brValueFn F yStar x ∧
      pessimisticValueFn F f Y x = brValueFn F yStar x := by
  have hS := hlls x hx
  have hopt : optimisticISBSolSet F f Y x = {yStar x} := by
    ext y
    simp only [mem_optimisticISBSolSet_iff, hS, Set.mem_singleton_iff, IsMinOn, IsMinFilter,
      Filter.eventually_principal]
    exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun z hz ↦ by rw [hy, hz]⟩⟩
  have hpes : pessimisticISBSolSet F f Y x = {yStar x} := by
    ext y
    simp only [mem_pessimisticISBSolSet_iff, hS, Set.mem_singleton_iff, IsMaxOn, IsMaxFilter,
      Filter.eventually_principal]
    exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun z hz ↦ by rw [hy, hz]⟩⟩
  refine ⟨hopt, hpes, ?_, ?_⟩
  · exact (brValueFn_eq_optimisticValueFn (by rw [hopt]; exact Set.mem_singleton _)).symm
  · exact (brValueFn_eq_pessimisticValueFn (by rw [hpes]; exact Set.mem_singleton _)).symm

/-- On a nonempty compact lower-level feasible set `Y`, continuous `f(x, ·)` and `F(x, ·)`
guarantee nonemptiness of both `llSolSet f Y x` and `optimisticISBSolSet F f Y x`. -/
theorem nonempty_llSolSet_and_optimisticISBSolSet_of_isCompact [TopologicalSpace V]
    {F f : U → V → ℝ} {Y : Set V} {x : U}
    (hYne : Y.Nonempty) (hYcomp : IsCompact Y)
    (hf : ContinuousOn (f x) Y) (hF : ContinuousOn (F x) Y) :
    (llSolSet f Y x).Nonempty ∧ (optimisticISBSolSet F f Y x).Nonempty := by
  have hbdd : BddBelow ((f x) '' Y) := (hYcomp.image_of_continuousOn hf).bddBelow
  obtain ⟨y₀, hy₀Y, hy₀min⟩ := hYcomp.exists_isMinOn hYne hf
  have hy₀S : y₀ ∈ llSolSet f Y x := (mem_llSolSet_iff_isMinOn hbdd).2 ⟨hy₀Y, hy₀min⟩
  have hSne : (llSolSet f Y x).Nonempty := ⟨y₀, hy₀S⟩
  have hScomp : IsCompact (llSolSet f Y x) := by
    let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hYcomp
    have hcont : Continuous (Y.domRestrict (f x)) := continuousOn_iff_continuous_domRestrict.mp hf
    have hcl : IsClosed ((Y.domRestrict (f x)) ⁻¹' Set.Iic (llValueFn f Y x)) :=
      isClosed_Iic.preimage hcont
    have himg : IsCompact (Subtype.val '' ((Y.domRestrict (f x)) ⁻¹' Set.Iic (llValueFn f Y x))) :=
      hcl.isCompact.image continuous_subtype_val
    convert himg using 1
    ext y
    simp only [mem_llSolSet_iff, Set.mem_image, Set.mem_preimage, Set.mem_Iic, Subtype.exists]
    exact ⟨fun ⟨hyY, hle⟩ ↦ ⟨y, hyY, hle, rfl⟩, fun ⟨z, hzY, hle, hzy⟩ ↦ hzy ▸ ⟨hzY, hle⟩⟩
  obtain ⟨y₁, hy₁S, hy₁min⟩ :=
    hScomp.exists_isMinOn hSne (hF.mono (llSolSet_subset f Y x))
  exact ⟨hSne, ⟨y₁, mem_optimisticISBSolSet_iff.mpr ⟨hy₁S, hy₁min⟩⟩⟩

end Formulations

/-! ### 2. Partial Gradients, Second-Order Operators, and Hypergradient Decomposition -/

section PartialGradX

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Partial gradient `∂φ(x, y)/∂x ∈ U` with respect to the upper-level variable. -/
noncomputable def partialGradX (φ : U → V → ℝ) (x : U) (y : V) : U :=
  gradient (fun x' ↦ φ x' y) x

lemma partialGradX_def (φ : U → V → ℝ) (x : U) (y : V) :
    partialGradX φ x y = gradient (fun x' ↦ φ x' y) x := by rfl

/-- Direct upper-level gradient `∂F(x, y*(x))/∂x` evaluated along a best-response map `y*`. -/
noncomputable def directGradX (F : U → V → ℝ) (yStar : U → V) (x : U) : U :=
  partialGradX F x (yStar x)

lemma directGradX_def (F : U → V → ℝ) (yStar : U → V) (x : U) :
    directGradX F yStar x = partialGradX F x (yStar x) := by rfl

end PartialGradX

section PartialGradY

variable {U V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Partial gradient `∂φ(x, y)/∂y ∈ V` with respect to the lower-level variable. -/
noncomputable def partialGradY (φ : U → V → ℝ) (x : U) (y : V) : V :=
  gradient (fun y' ↦ φ x y') y

lemma partialGradY_def (φ : U → V → ℝ) (x : U) (y : V) :
    partialGradY φ x y = gradient (fun y' ↦ φ x y') y := by rfl

/-- Second-order partial operator `∂²f(x, y)/(∂y ∂y') : V →L[ℝ] V`, defined as the Fréchet
derivative of `y' ↦ partialGradY f x y'`. -/
noncomputable def hessYY (f : U → V → ℝ) (x : U) (y : V) : V →L[ℝ] V :=
  fderiv ℝ (fun y' ↦ partialGradY f x y') y

lemma hessYY_def (f : U → V → ℝ) (x : U) (y : V) :
    hessYY f x y = fderiv ℝ (fun y' ↦ partialGradY f x y') y := by rfl

end PartialGradY

section CrossHessianYX

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Cross second-order operator `∂²f(x, y)/(∂y ∂x') : U →L[ℝ] V`, defined as the Fréchet
derivative of `x' ↦ partialGradY f x' y`. -/
noncomputable def hessYX (f : U → V → ℝ) (x : U) (y : V) : U →L[ℝ] V :=
  fderiv ℝ (fun x' ↦ partialGradY f x' y) x

lemma hessYX_def (f : U → V → ℝ) (x : U) (y : V) :
    hessYX f x y = fderiv ℝ (fun x' ↦ partialGradY f x' y) x := by rfl

end CrossHessianYX

section CrossHessianXY

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cross second-order operator `∂²f(x, y)/(∂x ∂y') : V →L[ℝ] U`, defined as the Fréchet
derivative of `y' ↦ partialGradX f x y'`. -/
noncomputable def hessXY (f : U → V → ℝ) (x : U) (y : V) : V →L[ℝ] U :=
  fderiv ℝ (fun y' ↦ partialGradX f x y') y

lemma hessXY_def (f : U → V → ℝ) (x : U) (y : V) :
    hessXY f x y = fderiv ℝ (fun y' ↦ partialGradX f x y') y := by rfl

end CrossHessianXY

section TotalHypergradient

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Indirect upper-level gradient `G(x) = (∂y*(x)/∂x')' ∂F(x, y*(x))/∂y` induced by the Hilbert
adjoint of the best-response Fréchet derivative `fderiv ℝ yStar x`. -/
noncomputable def indirectGrad (F : U → V → ℝ) (yStar : U → V) (x : U) : U :=
  (fderiv ℝ yStar x).adjoint (partialGradY F x (yStar x))

lemma indirectGrad_def (F : U → V → ℝ) (yStar : U → V) (x : U) :
    indirectGrad F yStar x = (fderiv ℝ yStar x).adjoint (partialGradY F x (yStar x)) := by rfl

/-- Total upper-level hypergradient `∂φ(x)/∂x = directGradX F y* x + indirectGrad F y* x`. -/
noncomputable def totalHypergrad (F : U → V → ℝ) (yStar : U → V) (x : U) : U :=
  directGradX F yStar x + indirectGrad F yStar x

lemma totalHypergrad_def (F : U → V → ℝ) (yStar : U → V) (x : U) :
    totalHypergrad F yStar x = directGradX F yStar x + indirectGrad F yStar x := by rfl

/-- Joint Fréchet derivative decomposition of a bivariate scalar function into partial Hilbert
gradients. -/
theorem hasFDerivAt_uncurry_of_differentiableAt {φ : U → V → ℝ} {x : U} {y : V}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (x, y)) :
    HasFDerivAt (Function.uncurry φ)
      ((InnerProductSpace.toDual ℝ U (partialGradX φ x y)).comp (ContinuousLinearMap.fst ℝ U V) +
        (InnerProductSpace.toDual ℝ V (partialGradY φ x y)).comp (ContinuousLinearMap.snd ℝ U V))
      (x, y) := by
  have hx : HasFDerivAt (fun x' ↦ φ x' y)
      (InnerProductSpace.toDual ℝ U (partialGradX φ x y)) x := by
    have hd : DifferentiableAt ℝ ((Function.uncurry φ) ∘ fun x' ↦ (x', y)) x :=
      hφ.comp x (differentiableAt_id.prodMk (differentiableAt_const y))
    rw [partialGradX_def, toDual_gradient]
    exact hd.hasFDerivAt
  have hy : HasFDerivAt (fun y' ↦ φ x y')
      (InnerProductSpace.toDual ℝ V (partialGradY φ x y)) y := by
    have hd : DifferentiableAt ℝ ((Function.uncurry φ) ∘ fun y' ↦ (x, y')) y :=
      hφ.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
    rw [partialGradY_def, toDual_gradient]
    exact hd.hasFDerivAt
  have hfd := hφ.hasFDerivAt
  convert hfd using 1
  ext p
  · have hc := hfd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))
    have heq := hc.unique hx
    simpa using (DFunLike.congr_fun heq p).symm
  · have hc := hfd.comp y ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
    have heq := hc.unique hy
    simpa using (DFunLike.congr_fun heq p).symm

/-- Chain-rule decomposition of the composite best-response objective `φ(x) = F(x, y*(x))`:
when `F` is jointly differentiable at `(x, y*(x))` and `y*` has Fréchet derivative `J` at `x`,
`φ` has gradient `partialGradX F x (y*(x)) + J.adjoint (partialGradY F x (y*(x)))`. -/
theorem hasGradientAt_brValueFn_of_hasFDerivAt {F : U → V → ℝ} {yStar : U → V}
    {J : U →L[ℝ] V} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, yStar x))
    (hy : HasFDerivAt yStar J x) :
    HasGradientAt (brValueFn F yStar)
      (partialGradX F x (yStar x) + J.adjoint (partialGradY F x (yStar x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show brValueFn F yStar = (Function.uncurry F) ∘ (fun x' ↦ (x', yStar x')) from
      funext (brValueFn_apply F yStar)]
  have hpair : HasFDerivAt (fun x' ↦ (x', yStar x'))
      ((ContinuousLinearMap.id ℝ U).prod J) x :=
    (hasFDerivAt_id x).prodMk hy
  have hcomp := (hasFDerivAt_uncurry_of_differentiableAt hF).comp x hpair
  have heq_clm :
      InnerProductSpace.toDual ℝ U
          (partialGradX F x (yStar x) + J.adjoint (partialGradY F x (yStar x))) =
        (((InnerProductSpace.toDual ℝ U (partialGradX F x (yStar x))).comp
            (ContinuousLinearMap.fst ℝ U V) +
          (InnerProductSpace.toDual ℝ V (partialGradY F x (yStar x))).comp
            (ContinuousLinearMap.snd ℝ U V)).comp
          ((ContinuousLinearMap.id ℝ U).prod J)) := by
    ext dx
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [heq_clm]
  exact hcomp

/-- Total hypergradient decomposition for `brValueFn F yStar`: under joint differentiability of
`F` at `(x, y*(x))` and differentiability of `y*` at `x`,
`HasGradientAt (brValueFn F yStar) (totalHypergrad F yStar x) x`. -/
theorem hasGradientAt_brValueFn {F : U → V → ℝ} {yStar : U → V} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x) :
    HasGradientAt (brValueFn F yStar) (totalHypergrad F yStar x) x := by
  rw [totalHypergrad_def, directGradX_def, indirectGrad_def]
  exact hasGradientAt_brValueFn_of_hasFDerivAt hF hy.hasFDerivAt

/-- Identity `gradient (brValueFn F yStar) x = totalHypergrad F yStar x`. -/
theorem gradient_brValueFn_eq_totalHypergrad {F : U → V → ℝ} {yStar : U → V} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, yStar x))
    (hy : DifferentiableAt ℝ yStar x) :
    gradient (brValueFn F yStar) x = totalHypergrad F yStar x :=
  (hasGradientAt_brValueFn hF hy).gradient

end TotalHypergradient

end Papers.arxiv_2101_11517
