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

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2101_11517.Defs

import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Convergence Toward Global and Local Minima for Explicit Gradient Best-Response Schemes

Elementary approximation properties, the five-step convergence proof template, and global and local
optimality convergence theorems for dynamical best-response approximations `{y_T(x)}` of optimistic
bi-level optimization problems, formalized under standard Lean axioms:

1. **Elementary approximation properties**: `IsUniformlyBoundedIn`, `HasUniformLLValueApprox`,
   `HasUniformLLGradApprox`, `HasUniformLLApprox`, and `HasPointwiseISBApprox`.
2. **Five-step convergence proof template**: sequential upper semicontinuity and continuity of
   `llValueFn`, cluster-point lower-level optimality along subsequences, pointwise upper-level
   objective convergence to `optimisticValueFn`, lower-bound inequalities along convergent
   subsequences, and optimal-value upper bounds.
3. **Global and local optimality convergence**: `convergence_global_min_of_step2`,
   `convergence_global_min_of_valueApprox`, and `convergence_local_min_of_valueApprox`.

## Main declarations

- `Papers.«arxiv-2101.11517».IsUniformlyBoundedIn`,
  `Papers.«arxiv-2101.11517».HasUniformLLValueApprox`,
  `Papers.«arxiv-2101.11517».HasUniformLLGradApprox`,
  `Papers.«arxiv-2101.11517».HasUniformLLApprox`,
  `Papers.«arxiv-2101.11517».HasPointwiseISBApprox`
- `Papers.«arxiv-2101.11517».eventually_llValueFn_le_add_of_tendsto`,
  `Papers.«arxiv-2101.11517».limsup_llValueFn_le_of_tendsto`,
  `Papers.«arxiv-2101.11517».continuousOn_llValueFn_of_valueApprox`,
  `Papers.«arxiv-2101.11517».limsup_nhdsWithin_llValueFn_eq_of_valueApprox`
- `Papers.«arxiv-2101.11517».exists_subseq_mem_llSolSet_of_valueApprox`,
  `Papers.«arxiv-2101.11517».isClosed_llSolSet`,
  `Papers.«arxiv-2101.11517».isClosed_optimisticISBSolSet`,
  `Papers.«arxiv-2101.11517».tendsto_unrolled_eval_optimisticValueFn`
- `Papers.«arxiv-2101.11517».eventually_optimisticValueFn_le_eval_add`,
  `Papers.«arxiv-2101.11517».eventually_sInf_unrolled_le_add`,
  `Papers.«arxiv-2101.11517».limsup_sInf_unrolled_le`
- `Papers.«arxiv-2101.11517».convergence_global_min_of_step2`,
  `Papers.«arxiv-2101.11517».convergence_global_min_of_valueApprox`,
  `Papers.«arxiv-2101.11517».convergence_local_min_of_valueApprox`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section VIII-B, Elementary Properties (1)–(2) (`Clean.tex` lines 1555–1566):
  `IsUniformlyBoundedIn`, `HasUniformLLValueApprox`, `HasUniformLLGradApprox`,
  `HasUniformLLApprox`, `HasPointwiseISBApprox`.
- Section VIII-B, Theorem 1 (`Clean.tex` lines 1570–1598) and Steps 1–5:
  `limsup_nhdsWithin_llValueFn_eq_of_valueApprox`,
  `exists_subseq_mem_llSolSet_of_valueApprox`,
  `tendsto_unrolled_eval_optimisticValueFn`,
  `eventually_optimisticValueFn_le_eval_add`,
  `limsup_sInf_unrolled_le`,
  `convergence_global_min_of_valueApprox`,
  `convergence_local_min_of_valueApprox`.

Note: In Section VIII-B (`Clean.tex` lines 1556–1576), Property (1) states a disjunction between
uniform function-value suboptimality `sup_{x ∈ X} (f(x, y_T(x)) - ψ(x)) → 0` and uniform
partial-gradient decay `sup_{x ∈ X} ‖∂_y f(x, y_T(x))‖ → 0`. Theorem 1 holds unconditionally under
the value-suboptimality branch (`convergence_global_min_of_valueApprox`,
`convergence_local_min_of_valueApprox`). For the gradient-norm alternative on nonconvex
lower-level objectives, see `ConvergenceRepairs.lean`, `ConvergenceWitnesses.lean`, and
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_11517

open scoped RealInnerProductSpace Topology

/-! ### 1. Elementary Approximation Properties for Unrolled Best-Response Sequences -/

section ApproximationProperties

variable {U V : Type*}

/-- Uniform feasibility in `Y` and uniform norm boundedness on `X` of a sequence of approximate
lower-level mappings `ySeq : ℕ → U → V`. -/
def IsUniformlyBoundedIn [SeminormedAddCommGroup V] (ySeq : ℕ → U → V) (X : Set U) (Y : Set V) :
    Prop :=
  (∀ T, ∀ x ∈ X, ySeq T x ∈ Y) ∧ ∃ R : ℝ, ∀ T, ∀ x ∈ X, ‖ySeq T x‖ ≤ R

lemma isUniformlyBoundedIn_def [SeminormedAddCommGroup V] (ySeq : ℕ → U → V)
    (X : Set U) (Y : Set V) : IsUniformlyBoundedIn ySeq X Y =
      ((∀ T, ∀ x ∈ X, ySeq T x ∈ Y) ∧ ∃ R : ℝ, ∀ T, ∀ x ∈ X, ‖ySeq T x‖ ≤ R) := by rfl

@[simp] lemma isUniformlyBoundedIn_iff [SeminormedAddCommGroup V] {ySeq : ℕ → U → V}
    {X : Set U} {Y : Set V} : IsUniformlyBoundedIn ySeq X Y ↔
      (∀ T, ∀ x ∈ X, ySeq T x ∈ Y) ∧ ∃ R : ℝ, ∀ T, ∀ x ∈ X, ‖ySeq T x‖ ≤ R := by rfl

/-- Uniform lower-level function-value approximation on `X`: `{y_T(x)}` is uniformly bounded in
`Y` and `sup_{x ∈ X} (f(x, y_T(x)) - ψ(x)) → 0` as `T → ∞`. -/
def HasUniformLLValueApprox [SeminormedAddCommGroup V] (f : U → V → ℝ)
    (X : Set U) (Y : Set V) (ySeq : ℕ → U → V) : Prop :=
  IsUniformlyBoundedIn ySeq X Y ∧
    ∀ ε > 0, ∃ t₀ : ℕ, ∀ T > t₀, ∀ x ∈ X, f x (ySeq T x) - llValueFn f Y x ≤ ε

lemma hasUniformLLValueApprox_def [SeminormedAddCommGroup V] (f : U → V → ℝ)
    (X : Set U) (Y : Set V) (ySeq : ℕ → U → V) : HasUniformLLValueApprox f X Y ySeq =
      (IsUniformlyBoundedIn ySeq X Y ∧
        ∀ ε > 0, ∃ t₀ : ℕ, ∀ T > t₀, ∀ x ∈ X, f x (ySeq T x) - llValueFn f Y x ≤ ε) := by rfl

@[simp] lemma hasUniformLLValueApprox_iff [SeminormedAddCommGroup V] {f : U → V → ℝ}
    {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} : HasUniformLLValueApprox f X Y ySeq ↔
      IsUniformlyBoundedIn ySeq X Y ∧
        ∀ ε > 0, ∃ t₀ : ℕ, ∀ T > t₀, ∀ x ∈ X, f x (ySeq T x) - llValueFn f Y x ≤ ε := by rfl

/-- Uniform lower-level partial-gradient approximation on `X`: `{y_T(x)}` is uniformly bounded in
`Y` and `sup_{x ∈ X} ‖∂_y f(x, y_T(x))‖ → 0` as `T → ∞`. -/
def HasUniformLLGradApprox [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : U → V → ℝ) (X : Set U) (Y : Set V) (ySeq : ℕ → U → V) : Prop :=
  IsUniformlyBoundedIn ySeq X Y ∧
    ∀ ε > 0, ∃ t₀ : ℕ, ∀ T > t₀, ∀ x ∈ X, ‖partialGradY f x (ySeq T x)‖ ≤ ε

lemma hasUniformLLGradApprox_def [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : U → V → ℝ) (X : Set U) (Y : Set V) (ySeq : ℕ → U → V) :
    HasUniformLLGradApprox f X Y ySeq = (IsUniformlyBoundedIn ySeq X Y ∧
      ∀ ε > 0, ∃ t₀ : ℕ, ∀ T > t₀, ∀ x ∈ X, ‖partialGradY f x (ySeq T x)‖ ≤ ε) := by rfl

@[simp] lemma hasUniformLLGradApprox_iff [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} :
    HasUniformLLGradApprox f X Y ySeq ↔ IsUniformlyBoundedIn ySeq X Y ∧
      ∀ ε > 0, ∃ t₀ : ℕ, ∀ T > t₀, ∀ x ∈ X, ‖partialGradY f x (ySeq T x)‖ ≤ ε := by rfl

/-- Disjunctive uniform lower-level approximation property: either uniform value suboptimality
decay or uniform partial-gradient norm decay holds on `X`. -/
def HasUniformLLApprox [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : U → V → ℝ) (X : Set U) (Y : Set V) (ySeq : ℕ → U → V) : Prop :=
  HasUniformLLValueApprox f X Y ySeq ∨ HasUniformLLGradApprox f X Y ySeq

lemma hasUniformLLApprox_def [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : U → V → ℝ) (X : Set U) (Y : Set V) (ySeq : ℕ → U → V) : HasUniformLLApprox f X Y ySeq =
      (HasUniformLLValueApprox f X Y ySeq ∨ HasUniformLLGradApprox f X Y ySeq) := by rfl

@[simp] lemma hasUniformLLApprox_iff [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} :
    HasUniformLLApprox f X Y ySeq ↔
      HasUniformLLValueApprox f X Y ySeq ∨ HasUniformLLGradApprox f X Y ySeq := by rfl

/-- Pointwise approximation to the optimistic Inner Simple Bi-level (ISB) solution set on `X`:
for each `x ∈ X`, `optimisticISBSolSet F f Y x` is nonempty and the point-to-set distance from
`y_T(x)` to `optimisticISBSolSet F f Y x` converges to zero as `T → ∞`. -/
def HasPointwiseISBApprox [PseudoMetricSpace V] (F f : U → V → ℝ)
    (X : Set U) (Y : Set V) (ySeq : ℕ → U → V) : Prop :=
  ∀ x ∈ X, (optimisticISBSolSet F f Y x).Nonempty ∧
    Filter.Tendsto (fun T ↦ Metric.infDist (ySeq T x) (optimisticISBSolSet F f Y x))
      Filter.atTop (𝓝 0)

lemma hasPointwiseISBApprox_def [PseudoMetricSpace V] (F f : U → V → ℝ)
    (X : Set U) (Y : Set V) (ySeq : ℕ → U → V) : HasPointwiseISBApprox F f X Y ySeq =
      (∀ x ∈ X, (optimisticISBSolSet F f Y x).Nonempty ∧ Filter.Tendsto
        (fun T ↦ Metric.infDist (ySeq T x) (optimisticISBSolSet F f Y x)) Filter.atTop (𝓝 0)) := by
  rfl

@[simp] lemma hasPointwiseISBApprox_iff [PseudoMetricSpace V] {F f : U → V → ℝ}
    {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} : HasPointwiseISBApprox F f X Y ySeq ↔
      ∀ x ∈ X, (optimisticISBSolSet F f Y x).Nonempty ∧ Filter.Tendsto
        (fun T ↦ Metric.infDist (ySeq T x) (optimisticISBSolSet F f Y x)) Filter.atTop (𝓝 0) := by
  rfl

end ApproximationProperties

/-! ### 2. Five-Step Proof Template for Unrolled Bi-Level Convergence -/

section ProofSteps

variable {U V : Type*}

/-- Sequential upper semicontinuity of the lower-level value function in elementary `ε`-form:
along any sequence in `X` converging to `xBar ∈ X`, `ψ(x_m) ≤ ψ(xBar) + ε` holds eventually when
each section `x ↦ f(x, y)` is continuous on `X`. -/
theorem eventually_llValueFn_le_add_of_tendsto [TopologicalSpace U]
    {f : U → V → ℝ} {X : Set U} {Y : Set V} {xSeq : ℕ → U} {xBar : U}
    (hxSeq : ∀ m, xSeq m ∈ X) (hxBar : xBar ∈ X)
    (htend : Filter.Tendsto xSeq Filter.atTop (𝓝 xBar))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Y)) (hYne : Y.Nonempty)
    (hf : ∀ y ∈ Y, ContinuousOn (fun x ↦ f x y) X) :
    ∀ ε > 0, ∀ᶠ m in Filter.atTop, llValueFn f Y (xSeq m) ≤ llValueFn f Y xBar + ε := by
  intro ε hε
  have hlt : sInf (f xBar '' Y) < llValueFn f Y xBar + ε / 2 := by
    rw [← llValueFn_def]; linarith
  obtain ⟨_, ⟨y, hyY, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt (hYne.image (f xBar)) hlt
  have hnhds : Filter.Tendsto xSeq Filter.atTop (𝓝[X] xBar) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Filter.Eventually.of_forall hxSeq⟩
  have hcont : Filter.Tendsto (fun m ↦ f (xSeq m) y) Filter.atTop (𝓝 (f xBar y)) :=
    ((hf y hyY) xBar hxBar).tendsto.comp hnhds
  filter_upwards [hcont.eventually (gt_mem_nhds (by linarith : f xBar y < f xBar y + ε / 2))]
    with m hm
  have hle : llValueFn f Y (xSeq m) ≤ f (xSeq m) y := by
    rw [llValueFn_def]; exact csInf_le (hbdd (xSeq m) (hxSeq m)) ⟨y, hyY, rfl⟩
  linarith

/-- Sequential `limsup` upper semicontinuity of `llValueFn` along a sequence in `X` converging to
`xBar ∈ X` whenever the sequence of values is cobounded under `(· ≤ ·)`. -/
theorem limsup_llValueFn_le_of_tendsto [TopologicalSpace U]
    {f : U → V → ℝ} {X : Set U} {Y : Set V} {xSeq : ℕ → U} {xBar : U}
    (hxSeq : ∀ m, xSeq m ∈ X) (hxBar : xBar ∈ X)
    (htend : Filter.Tendsto xSeq Filter.atTop (𝓝 xBar))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Y)) (hYne : Y.Nonempty)
    (hf : ∀ y ∈ Y, ContinuousOn (fun x ↦ f x y) X)
    (hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun m ↦ llValueFn f Y (xSeq m))) :
    Filter.limsup (fun m ↦ llValueFn f Y (xSeq m)) Filter.atTop ≤ llValueFn f Y xBar := by
  have hev := eventually_llValueFn_le_add_of_tendsto hxSeq hxBar htend hbdd hYne hf
  exact le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hcobdd (hev ε hε)

/-- Continuity of `llValueFn f Y` on `X` under uniform lower-level value approximation on a
closed subset `Y` of a proper seminormed space. -/
theorem continuousOn_llValueFn_of_valueApprox [TopologicalSpace U]
    [SeminormedAddCommGroup V] [ProperSpace V]
    {f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V}
    (hY : IsClosed Y) (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Y))
    (hval : HasUniformLLValueApprox f X Y ySeq) :
    ContinuousOn (llValueFn f Y) X := by
  rcases hasUniformLLValueApprox_iff.mp hval with ⟨hbnd, hε_approx⟩
  rcases isUniformlyBoundedIn_iff.mp hbnd with ⟨hyY, R, hyR⟩
  let K : Set V := Y ∩ Metric.closedBall 0 R
  have hK : IsCompact K := (isCompact_closedBall (0 : V) R).inter_left hY
  have hyK : ∀ T, ∀ x ∈ X, ySeq T x ∈ K := fun T x hx ↦
    ⟨hyY T x hx, Metric.mem_closedBall.mpr (by simpa using hyR T x hx)⟩
  intro xBar hxBar
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hosc : ∀ᶠ x in 𝓝[X] xBar, ∀ z ∈ K, |f x z - f xBar z| < ε / 3 := by
    refine hK.induction_on
      (p := fun s ↦ ∀ᶠ x in 𝓝[X] xBar, ∀ z ∈ s, |f x z - f xBar z| < ε / 3)
      (Filter.Eventually.of_forall fun _ _ hz ↦ False.elim hz)
      (fun _ _ hst ht ↦ ht.mono fun x hx z hz ↦ hx z (hst hz))
      (fun _ _ hs ht ↦ (hs.and ht).mono fun x ⟨hxs, hxt⟩ z hz ↦ hz.elim (hxs z) (hxt z)) ?_
    intro z₀ hz₀
    have hcont := (Metric.continuousWithinAt_iff'.mp (hf (xBar, z₀) ⟨hxBar, hz₀.1⟩))
      (ε / 6) (by positivity)
    rw [nhdsWithin_prod_eq] at hcont
    rcases Filter.eventually_prod_iff.mp hcont with ⟨pA, hpA, pB, hpB, hpAB⟩
    have hxBarA : pA xBar := mem_of_mem_nhdsWithin hxBar hpA
    refine ⟨{z | pB z}, nhdsWithin_mono z₀ Set.inter_subset_left hpB, ?_⟩
    filter_upwards [hpA] with x hxA z hzB
    have h1 : |f x z - f xBar z₀| < ε / 6 := by simpa [Real.dist_eq] using hpAB hxA hzB
    have h2 : |f xBar z - f xBar z₀| < ε / 6 := by simpa [Real.dist_eq] using hpAB hxBarA hzB
    linarith [abs_sub_le (f x z) (f xBar z₀) (f xBar z), abs_sub_comm (f xBar z) (f xBar z₀)]
  obtain ⟨t₀, ht₀⟩ := hε_approx (ε / 3) (by positivity)
  let T := t₀ + 1
  have hT : T > t₀ := Nat.lt_succ_self t₀
  filter_upwards [hosc, self_mem_nhdsWithin] with x hx_osc hxX
  rw [Real.dist_eq, abs_lt]
  have hzx := abs_lt.mp (hx_osc (ySeq T x) (hyK T x hxX))
  have hzxBar := abs_lt.mp (hx_osc (ySeq T xBar) (hyK T xBar hxBar))
  have h_inf_xBar : llValueFn f Y xBar ≤ f xBar (ySeq T x) := by
    rw [llValueFn_def]; exact csInf_le (hbdd xBar hxBar) ⟨ySeq T x, hyY T x hxX, rfl⟩
  have h_inf_x : llValueFn f Y x ≤ f x (ySeq T xBar) := by
    rw [llValueFn_def]; exact csInf_le (hbdd x hxX) ⟨ySeq T xBar, hyY T xBar hxBar, rfl⟩
  constructor <;> linarith [ht₀ T hT x hxX, ht₀ T hT xBar hxBar]

/-- Exact neighborhood `limsup` identity `limsup_{x → xBar, x ∈ X} ψ(x) = ψ(xBar)` under uniform
lower-level value approximation. -/
theorem limsup_nhdsWithin_llValueFn_eq_of_valueApprox [TopologicalSpace U]
    [SeminormedAddCommGroup V] [ProperSpace V]
    {f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} {xBar : U}
    (hY : IsClosed Y) (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Y))
    (hval : HasUniformLLValueApprox f X Y ySeq) (hxBar : xBar ∈ X) :
    Filter.limsup (llValueFn f Y) (𝓝[X] xBar) = llValueFn f Y xBar := by
  have : (𝓝[X] xBar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hxBar)
  exact ((continuousOn_llValueFn_of_valueApprox hY hf hbdd hval) xBar hxBar).tendsto.limsup_eq

/-- Subsequential cluster-point optimality in the lower-level subproblem: for any cluster point
`xBar ∈ X` of `{x_T}`, there exist a strictly monotone index map `φ` and `yBar ∈ llSolSet f Y xBar`
such that `x_{φ(m)} → xBar` and `y_{φ(m)}(x_{φ(m)}) → yBar`. -/
theorem exists_subseq_mem_llSolSet_of_valueApprox [TopologicalSpace U] [FirstCountableTopology U]
    [SeminormedAddCommGroup V] [ProperSpace V]
    {f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} {xSeq : ℕ → U} {xBar : U}
    (hY : IsClosed Y) (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Y)) (hval : HasUniformLLValueApprox f X Y ySeq)
    (hxSeq : ∀ T, xSeq T ∈ X) (hxBar : xBar ∈ X) (hclus : MapClusterPt xBar Filter.atTop xSeq) :
    ∃ (φ : ℕ → ℕ) (yBar : V), StrictMono φ ∧ yBar ∈ llSolSet f Y xBar ∧
      Filter.Tendsto (xSeq ∘ φ) Filter.atTop (𝓝 xBar) ∧
      Filter.Tendsto (fun m ↦ ySeq (φ m) (xSeq (φ m))) Filter.atTop (𝓝 yBar) := by
  obtain ⟨φ₁, hφ₁_mono, hφ₁_tend⟩ := hclus.tendsto_subseq
  have hval' := hasUniformLLValueApprox_iff.mp hval
  rcases isUniformlyBoundedIn_iff.mp hval'.1 with ⟨hyY, R, hyR⟩
  have hK : IsCompact (Y ∩ Metric.closedBall 0 R) := (isCompact_closedBall (0 : V) R).inter_left hY
  have hyK : ∀ k, ySeq (φ₁ k) (xSeq (φ₁ k)) ∈ Y ∩ Metric.closedBall 0 R := fun k ↦
    ⟨hyY (φ₁ k) _ (hxSeq _), Metric.mem_closedBall.mpr (by simpa using hyR (φ₁ k) _ (hxSeq _))⟩
  obtain ⟨yBar, hyBarK, φ₂, hφ₂_mono, hφ₂_tend⟩ := hK.tendsto_subseq hyK
  let φ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hx_tend : Filter.Tendsto (xSeq ∘ φ) Filter.atTop (𝓝 xBar) :=
    hφ₁_tend.comp hφ₂_mono.tendsto_atTop
  refine ⟨φ, yBar, hφ_mono, mem_llSolSet_iff.mpr ⟨hyBarK.1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
    hx_tend, hφ₂_tend⟩
  have hf_tend := (hf (xBar, yBar) ⟨hxBar, hyBarK.1⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hx_tend.prodMk_nhds hφ₂_tend,
      Filter.Eventually.of_forall fun m ↦ ⟨hxSeq (φ m), hyY (φ m) _ (hxSeq (φ m))⟩⟩)
  have hψ_tend :=
    (continuousOn_llValueFn_of_valueApprox hY hf hbdd hval xBar hxBar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_tend, Filter.Eventually.of_forall fun m ↦ hxSeq (φ m)⟩)
  obtain ⟨t₀, ht₀⟩ := hval'.2 (ε / 3) (by positivity)
  have hev_T := hφ_mono.tendsto_atTop.eventually (Filter.eventually_gt_atTop t₀)
  have hev_f := hf_tend.eventually (lt_mem_nhds (by linarith : f xBar yBar - ε / 3 < f xBar yBar))
  have hev_ψ := hψ_tend.eventually
    (gt_mem_nhds (by linarith : llValueFn f Y xBar < llValueFn f Y xBar + ε / 3))
  obtain ⟨m, hmT, hmf, hmψ⟩ := (hev_T.and (hev_f.and hev_ψ)).exists
  dsimp [Function.comp_def, φ] at hmf hmψ
  linarith [ht₀ (φ₁ (φ₂ m)) hmT (xSeq (φ₁ (φ₂ m))) (hxSeq (φ₁ (φ₂ m)))]

/-- Closedness of the lower-level solution set `llSolSet f Y x` when `Y` is closed and `f(x, ·)`
is continuous on `Y`. -/
theorem isClosed_llSolSet [TopologicalSpace V] {f : U → V → ℝ} {Y : Set V} {x : U}
    (hY : IsClosed Y) (hf : ContinuousOn (f x) Y) :
    IsClosed (llSolSet f Y x) := by
  have heq : llSolSet f Y x = Y ∩ (f x) ⁻¹' Set.Iic (llValueFn f Y x) := by
    ext y; simp [mem_llSolSet_iff]
  rw [heq]; exact hf.preimage_isClosed_of_isClosed hY isClosed_Iic

/-- Closedness of the optimistic ISB solution set `optimisticISBSolSet F f Y x` when `Y` is
closed and both `f(x, ·)` and `F(x, ·)` are continuous on `Y`. -/
theorem isClosed_optimisticISBSolSet [TopologicalSpace V] {F f : U → V → ℝ}
    {Y : Set V} {x : U} (hY : IsClosed Y) (hf : ContinuousOn (f x) Y)
    (hF : ContinuousOn (F x) Y) :
    IsClosed (optimisticISBSolSet F f Y x) := by
  have hS : IsClosed (llSolSet f Y x) := isClosed_llSolSet hY hf
  have hFS : ContinuousOn (F x) (llSolSet f Y x) := hF.mono (llSolSet_subset f Y x)
  have heq : optimisticISBSolSet F f Y x =
      llSolSet f Y x ∩ ⋂ z ∈ llSolSet f Y x, (llSolSet f Y x ∩ (F x) ⁻¹' Set.Iic (F x z)) := by
    ext y
    simp only [mem_optimisticISBSolSet_iff, isMinOn_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨hy, hmin⟩ ↦ ⟨hy, fun z hz ↦ ⟨hy, hmin z hz⟩⟩,
      fun ⟨hy, hmin⟩ ↦ ⟨hy, fun z hz ↦ (hmin z hz).2⟩⟩
  rw [heq]
  exact hS.inter (isClosed_biInter fun z _ ↦ hFS.preimage_isClosed_of_isClosed hS isClosed_Iic)

/-- Pointwise convergence of the unrolled upper-level objective `F(x, y_T(x))` to the optimistic
value function `optimisticValueFn F f Y x` as `T → ∞`. -/
theorem tendsto_unrolled_eval_optimisticValueFn [SeminormedAddCommGroup V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} {x : U}
    (hY : IsClosed Y) (hbnd : IsUniformlyBoundedIn ySeq X Y)
    (hisb : HasPointwiseISBApprox F f X Y ySeq)
    (hf : ContinuousOn (f x) Y) (hF : ContinuousOn (F x) Y) (hx : x ∈ X) :
    Filter.Tendsto (fun T ↦ F x (ySeq T x)) Filter.atTop (𝓝 (optimisticValueFn F f Y x)) := by
  rcases isUniformlyBoundedIn_iff.mp hbnd with ⟨hyY, R, hyR⟩
  rcases (hasPointwiseISBApprox_iff.mp hisb) x hx with ⟨hne, hdist⟩
  have hK : IsCompact (Y ∩ Metric.closedBall 0 R) := (isCompact_closedBall (0 : V) R).inter_left hY
  have hcl : IsClosed (optimisticISBSolSet F f Y x) := isClosed_optimisticISBSolSet hY hf hF
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hyK : ∀ k, ySeq (ns k) x ∈ Y ∩ Metric.closedBall 0 R := fun k ↦
    ⟨hyY (ns k) x hx, Metric.mem_closedBall.mpr (by simpa using hyR (ns k) x hx)⟩
  obtain ⟨yTilde, hyTildeK, ms, hms_mono, hms_tend⟩ := hK.tendsto_subseq hyK
  have hzero : Metric.infDist yTilde (optimisticISBSolSet F f Y x) = 0 :=
    tendsto_nhds_unique ((Metric.continuous_infDist_pt _).continuousAt.tendsto.comp hms_tend)
      (hdist.comp (hns.comp hms_mono.tendsto_atTop))
  refine ⟨ms, ?_⟩
  rw [← eval_eq_optimisticValueFn_of_mem ((hcl.mem_iff_infDist_zero hne).mpr hzero)]
  exact (hF yTilde hyTildeK.1).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hms_tend, Filter.Eventually.of_forall fun k ↦ (hyK (ms k)).1⟩)

/-- Asymptotic lower-bound inequality along a convergent subsequence: if the diagonal pair
`(x_{φ(m)}, y_{φ(m)}(x_{φ(m)}))` converges in `X ×ˢ Y` to `(xBar, yBar)` with
`yBar ∈ llSolSet f Y xBar`, then eventually
`optimisticValueFn F f Y xBar ≤ F(x_{φ(m)}, y_{φ(m)}(x_{φ(m)})) + ε`. -/
theorem eventually_optimisticValueFn_le_eval_add [TopologicalSpace U] [TopologicalSpace V]
    {F f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} {xSeq : ℕ → U}
    {φ : ℕ → ℕ} {xBar : U} {yBar : V}
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Y))
    (hisb_ne : (optimisticISBSolSet F f Y xBar).Nonempty)
    (hxBar : xBar ∈ X) (hyBar : yBar ∈ llSolSet f Y xBar)
    (hxSeq : ∀ m, xSeq (φ m) ∈ X) (hySeq : ∀ m, ySeq (φ m) (xSeq (φ m)) ∈ Y)
    (hx_tend : Filter.Tendsto (xSeq ∘ φ) Filter.atTop (𝓝 xBar))
    (hy_tend : Filter.Tendsto (fun m ↦ ySeq (φ m) (xSeq (φ m))) Filter.atTop (𝓝 yBar)) :
    ∀ ε > 0, ∀ᶠ m in Filter.atTop,
      optimisticValueFn F f Y xBar ≤ F (xSeq (φ m)) (ySeq (φ m) (xSeq (φ m))) + ε := by
  intro ε hε
  obtain ⟨y₀, hy₀⟩ := hisb_ne
  have hle_bar : optimisticValueFn F f Y xBar ≤ F xBar yBar := by
    rw [← eval_eq_optimisticValueFn_of_mem hy₀]
    exact isMinOn_iff.mp (mem_optimisticISBSolSet_iff.mp hy₀).2 yBar hyBar
  have hpair := tendsto_nhdsWithin_iff.mpr ⟨hx_tend.prodMk_nhds hy_tend,
    Filter.Eventually.of_forall fun m ↦
      (Set.mem_prod.mpr ⟨hxSeq m, hySeq m⟩ : ((xSeq ∘ φ) m, ySeq (φ m) (xSeq (φ m))) ∈ X ×ˢ Y)⟩
  have hF_tend := (hF (xBar, yBar) ⟨hxBar, (mem_llSolSet_iff.mp hyBar).1⟩).tendsto.comp hpair
  filter_upwards [hF_tend.eventually (lt_mem_nhds (by linarith : F xBar yBar - ε < F xBar yBar))]
    with m hm
  dsimp [Function.comp_def] at hm; linarith

private lemma continuousOn_snd_of_uncurry [TopologicalSpace U] [TopologicalSpace V]
    {g : U → V → ℝ} {X : Set U} {Y : Set V}
    (hg : ContinuousOn (Function.uncurry g) (X ×ˢ Y)) {x : U} (hx : x ∈ X) :
    ContinuousOn (g x) Y :=
  hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩

private lemma exists_lowerBound_unrolled [TopologicalSpace U] [SeminormedAddCommGroup V]
    [ProperSpace V] {F : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V}
    (hXcomp : IsCompact X) (hY : IsClosed Y) (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Y))
    (hbnd : IsUniformlyBoundedIn ySeq X Y) :
    ∃ m : ℝ, ∀ T, ∀ x ∈ X, m ≤ F x (ySeq T x) := by
  rcases isUniformlyBoundedIn_iff.mp hbnd with ⟨hyY, R, hyR⟩
  have hXK : IsCompact (X ×ˢ (Y ∩ Metric.closedBall 0 R)) :=
    hXcomp.prod ((isCompact_closedBall (0 : V) R).inter_left hY)
  obtain ⟨m, hm⟩ := hXK.bddBelow_image (hF.mono (Set.prod_mono_right Set.inter_subset_left))
  exact ⟨m, fun T x hx ↦ hm ⟨(x, ySeq T x),
    ⟨hx, hyY T x hx, Metric.mem_closedBall.mpr (by simpa using hyR T x hx)⟩, rfl⟩⟩

/-- Asymptotic upper bound on the unrolled optimal value in elementary `ε`-form on a compact
nonempty upper-level domain `X`: eventually
`inf_{x ∈ X} F(x, y_T(x)) ≤ inf_{x ∈ X} optimisticValueFn F f Y x + ε`. -/
theorem eventually_sInf_unrolled_le_add [TopologicalSpace U]
    [SeminormedAddCommGroup V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V}
    (hXcomp : IsCompact X) (hXne : X.Nonempty) (hY : IsClosed Y)
    (hf : ∀ x ∈ X, ContinuousOn (f x) Y) (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Y))
    (hbnd : IsUniformlyBoundedIn ySeq X Y) (hisb : HasPointwiseISBApprox F f X Y ySeq) :
    ∀ ε > 0, ∀ᶠ T in Filter.atTop,
      sInf ((fun x ↦ F x (ySeq T x)) '' X) ≤ sInf (optimisticValueFn F f Y '' X) + ε := by
  obtain ⟨m, hm⟩ := exists_lowerBound_unrolled hXcomp hY hF hbnd
  intro ε hε
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ :=
    exists_lt_of_csInf_lt (hXne.image (optimisticValueFn F f Y))
      (by linarith : sInf (optimisticValueFn F f Y '' X) <
        sInf (optimisticValueFn F f Y '' X) + ε / 2)
  have htend := tendsto_unrolled_eval_optimisticValueFn hY hbnd hisb (hf x₁ hx₁)
    (continuousOn_snd_of_uncurry hF hx₁) hx₁
  filter_upwards [htend.eventually (gt_mem_nhds (by linarith :
      optimisticValueFn F f Y x₁ < optimisticValueFn F f Y x₁ + ε / 2))] with T hT
  have hbdd_T : BddBelow ((fun x ↦ F x (ySeq T x)) '' X) :=
    ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact hm T x hx⟩
  linarith [csInf_le hbdd_T ⟨x₁, hx₁, rfl⟩]

/-- Upper bound `limsup_{T → ∞} inf_{x ∈ X} F(x, y_T(x)) ≤ inf_{x ∈ X} optimisticValueFn F f Y x`
on a compact nonempty upper-level domain `X`. -/
theorem limsup_sInf_unrolled_le [TopologicalSpace U] [SeminormedAddCommGroup V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V}
    (hXcomp : IsCompact X) (hXne : X.Nonempty) (hY : IsClosed Y)
    (hf : ∀ x ∈ X, ContinuousOn (f x) Y) (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Y))
    (hbnd : IsUniformlyBoundedIn ySeq X Y) (hisb : HasPointwiseISBApprox F f X Y ySeq) :
    Filter.limsup (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) Filter.atTop ≤
      sInf (optimisticValueFn F f Y '' X) := by
  obtain ⟨m, hm⟩ := exists_lowerBound_unrolled hXcomp hY hF hbnd
  have hm_inf : ∀ T, m ≤ sInf ((fun x ↦ F x (ySeq T x)) '' X) := fun T ↦
    le_csInf (hXne.image _) fun _ ⟨x, hx, hxv⟩ ↦ hxv ▸ hm T x hx
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) :=
    Filter.IsBounded.isCobounded_le
      ⟨m, Filter.eventually_map.mpr (Filter.Eventually.of_forall hm_inf)⟩
  have hev := eventually_sInf_unrolled_le_add hXcomp hXne hY hf hF hbnd hisb
  exact le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hcobdd (hev ε hε)

end ProofSteps

/-! ### 3. Main Global and Local Optimality Convergence Theorems -/

section MainConvergence

variable {U V : Type*}

private lemma csInf_image_eq_of_isMinOn {g : U → ℝ} {X : Set U} {x₀ : U}
    (hx₀ : x₀ ∈ X) (hmin : IsMinOn g X x₀) :
    sInf (g '' X) = g x₀ := by
  have hmin' := isMinOn_iff.mp hmin
  have hbdd : BddBelow (g '' X) := ⟨g x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin' x hx⟩
  exact le_antisymm (csInf_le hbdd ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨g x₀, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸ hmin' x hx)

/-- Abstract global optimality and optimal-value convergence reduction: whenever every subsequence
of `{x_T}` with a cluster point `xBar ∈ X` admits a further diagonal subsequence whose lower-level
iterates converge into `llSolSet f Y xBar`, uniform boundedness and `HasPointwiseISBApprox` yield
cluster-point existence, global optimality of all cluster points, and optimal-value convergence. -/
theorem convergence_global_min_of_step2
    [TopologicalSpace U] [FirstCountableTopology U] [T2Space U]
    [SeminormedAddCommGroup V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} {xSeq : ℕ → U}
    (hXcomp : IsCompact X) (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Y))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hbnd : IsUniformlyBoundedIn ySeq X Y)
    (hisb : HasPointwiseISBApprox F f X Y ySeq)
    (hxSeq : ∀ T, xSeq T ∈ X ∧ IsMinOn (fun x ↦ F x (ySeq T x)) X (xSeq T))
    (hstep2 : ∀ (ns : ℕ → ℕ), Filter.Tendsto ns Filter.atTop Filter.atTop →
      ∀ xBar ∈ X, MapClusterPt xBar Filter.atTop (xSeq ∘ ns) →
      ∃ (ls : ℕ → ℕ) (yBar : V), StrictMono ls ∧ yBar ∈ llSolSet f Y xBar ∧
        Filter.Tendsto ((xSeq ∘ ns) ∘ ls) Filter.atTop (𝓝 xBar) ∧
        Filter.Tendsto (fun m ↦ ySeq (ns (ls m)) (xSeq (ns (ls m)))) Filter.atTop (𝓝 yBar)) :
    (∃ xBar ∈ X, MapClusterPt xBar Filter.atTop xSeq) ∧
      (∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
        xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Y) X xBar) ∧
      Filter.Tendsto (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) Filter.atTop
        (𝓝 (sInf (optimisticValueFn F f Y '' X))) := by
  have hyY : ∀ T, ∀ x ∈ X, ySeq T x ∈ Y := (isUniformlyBoundedIn_iff.mp hbnd).1
  have hf_y : ∀ x ∈ X, ContinuousOn (f x) Y := fun x hx ↦ continuousOn_snd_of_uncurry hf hx
  have hF_y : ∀ x ∈ X, ContinuousOn (F x) Y := fun x hx ↦ continuousOn_snd_of_uncurry hF hx
  obtain ⟨x₀, hx₀, _, hφ₀_mono, hφ₀_tend⟩ := hXcomp.tendsto_subseq fun T ↦ (hxSeq T).1
  have hclus₀ : MapClusterPt x₀ Filter.atTop xSeq :=
    MapClusterPt.of_comp hφ₀_mono.tendsto_atTop hφ₀_tend.mapClusterPt
  have hpart2 : ∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
      xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Y) X xBar := by
    intro xBar hclus
    obtain ⟨φ, _, hφ_tend⟩ := hclus.tendsto_subseq
    have hxBar : xBar ∈ X :=
      hXcomp.isClosed.mem_of_tendsto hφ_tend (Filter.Eventually.of_forall fun m ↦ (hxSeq (φ m)).1)
    obtain ⟨ψ, yBar, hψ_mono, hyBar, hx_sub, hy_sub⟩ :=
      hstep2 id Filter.tendsto_id xBar hxBar hclus
    refine ⟨hxBar, isMinOn_iff.mpr fun x hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hev_lo := eventually_optimisticValueFn_le_eval_add hF
      ((hasPointwiseISBApprox_iff.mp hisb xBar hxBar).1) hxBar hyBar
      (fun m ↦ (hxSeq (ψ m)).1) (fun m ↦ hyY (ψ m) _ (hxSeq (ψ m)).1) hx_sub hy_sub
      (ε / 2) (by positivity)
    have htend_hi : Filter.Tendsto (fun m ↦ F x (ySeq (ψ m) x)) Filter.atTop
        (𝓝 (optimisticValueFn F f Y x)) :=
      (tendsto_unrolled_eval_optimisticValueFn hY hbnd hisb (hf_y x hx) (hF_y x hx) hx).comp
        hψ_mono.tendsto_atTop
    have hev_hi := htend_hi.eventually (gt_mem_nhds
      (by linarith : optimisticValueFn F f Y x < optimisticValueFn F f Y x + ε / 2))
    obtain ⟨m, hlo, hhi⟩ := (hev_lo.and hev_hi).exists
    have hmin_m : F (xSeq (ψ m)) (ySeq (ψ m) (xSeq (ψ m))) ≤ F x (ySeq (ψ m) x) :=
      isMinOn_iff.mp (hxSeq (ψ m)).2 x hx
    linarith
  refine ⟨⟨x₀, hx₀, hclus₀⟩, hpart2, ?_⟩
  have hv_opt : sInf (optimisticValueFn F f Y '' X) = optimisticValueFn F f Y x₀ :=
    csInf_image_eq_of_isMinOn hx₀ (hpart2 x₀ hclus₀).2
  have hv_T : ∀ T, sInf ((fun x ↦ F x (ySeq T x)) '' X) = F (xSeq T) (ySeq T (xSeq T)) :=
    fun T ↦ csInf_image_eq_of_isMinOn (hxSeq T).1 (hxSeq T).2
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨xBar, hxBar, ms, hms_mono, hms_tend⟩ :=
    hXcomp.tendsto_subseq fun k ↦ (hxSeq (ns k)).1
  have hclus_sub : MapClusterPt xBar Filter.atTop (xSeq ∘ ns) :=
    MapClusterPt.of_comp hms_mono.tendsto_atTop hms_tend.mapClusterPt
  obtain ⟨ls, yBar, hls_mono, hyBar, hx_ls, hy_ls⟩ := hstep2 ns hns xBar hxBar hclus_sub
  refine ⟨ls, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hclus_orig : MapClusterPt xBar Filter.atTop xSeq :=
    MapClusterPt.of_comp (hns.comp hls_mono.tendsto_atTop) hx_ls.mapClusterPt
  have hv_opt_bar : sInf (optimisticValueFn F f Y '' X) = optimisticValueFn F f Y xBar :=
    csInf_image_eq_of_isMinOn hxBar (hpart2 xBar hclus_orig).2
  have hev_lo := eventually_optimisticValueFn_le_eval_add (xSeq := xSeq ∘ ns) (ySeq := ySeq ∘ ns)
    hF ((hasPointwiseISBApprox_iff.mp hisb xBar hxBar).1) hxBar hyBar
    (fun m ↦ (hxSeq (ns (ls m))).1) (fun m ↦ hyY (ns (ls m)) _ (hxSeq (ns (ls m))).1)
    hx_ls hy_ls (ε / 2) (by positivity)
  have htend_hi : Filter.Tendsto (fun m ↦ F x₀ (ySeq (ns (ls m)) x₀)) Filter.atTop
      (𝓝 (optimisticValueFn F f Y x₀)) :=
    (tendsto_unrolled_eval_optimisticValueFn hY hbnd hisb (hf_y x₀ hx₀) (hF_y x₀ hx₀) hx₀).comp
      (hns.comp hls_mono.tendsto_atTop)
  have hev_hi := htend_hi.eventually (gt_mem_nhds
    (by linarith : optimisticValueFn F f Y x₀ < optimisticValueFn F f Y x₀ + ε / 2))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hev_lo.and hev_hi)
  refine ⟨M₀, fun m hm ↦ ?_⟩
  rcases hM₀ m hm with ⟨hlo_m, hhi_m⟩
  have hmin_m : F (xSeq (ns (ls m))) (ySeq (ns (ls m)) (xSeq (ns (ls m)))) ≤
      F x₀ (ySeq (ns (ls m)) x₀) := isMinOn_iff.mp (hxSeq (ns (ls m))).2 x₀ hx₀
  dsimp [Function.comp_def] at hlo_m
  rw [Real.dist_eq, hv_T (ns (ls m)), abs_lt]
  constructor <;> linarith

/-- Global optimality and optimal-value convergence for unrolled bilevel minimization under
uniform lower-level value approximation and pointwise optimistic ISB approximation:
(1) the sequence `{x_T}` admits at least one cluster point in `X`;
(2) every cluster point `xBar` of `{x_T}` belongs to `X` and globally minimizes
    `optimisticValueFn F f Y` over `X`;
(3) the unrolled optimal values `inf_{x ∈ X} F(x, y_T(x))` converge to
    `inf_{x ∈ X} optimisticValueFn F f Y x`. -/
theorem convergence_global_min_of_valueApprox
    [TopologicalSpace U] [FirstCountableTopology U] [T2Space U]
    [SeminormedAddCommGroup V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} {xSeq : ℕ → U}
    (hXcomp : IsCompact X) (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Y))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Y))
    (hval : HasUniformLLValueApprox f X Y ySeq)
    (hisb : HasPointwiseISBApprox F f X Y ySeq)
    (hxSeq : ∀ T, xSeq T ∈ X ∧ IsMinOn (fun x ↦ F x (ySeq T x)) X (xSeq T)) :
    (∃ xBar ∈ X, MapClusterPt xBar Filter.atTop xSeq) ∧
      (∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
        xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Y) X xBar) ∧
      Filter.Tendsto (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) Filter.atTop
        (𝓝 (sInf (optimisticValueFn F f Y '' X))) := by
  refine convergence_global_min_of_step2 hXcomp hY hF hf (hasUniformLLValueApprox_iff.mp hval).1
    hisb hxSeq fun ns hns xBar hxBar hclus ↦ ?_
  have hval_ns : HasUniformLLValueApprox f X Y (ySeq ∘ ns) := by
    rcases hasUniformLLValueApprox_iff.mp hval with ⟨hbnd, hε_app⟩
    rcases isUniformlyBoundedIn_iff.mp hbnd with ⟨hyY, R, hR⟩
    refine hasUniformLLValueApprox_iff.mpr ⟨isUniformlyBoundedIn_iff.mpr
      ⟨fun k x hx ↦ hyY (ns k) x hx, ⟨R, fun k x hx ↦ hR (ns k) x hx⟩⟩, fun ε hε ↦ ?_⟩
    obtain ⟨t₀, ht₀⟩ := hε_app ε hε
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hns.eventually (Filter.eventually_gt_atTop t₀))
    exact ⟨k₀, fun k hk x hx ↦ ht₀ (ns k) (hk₀ k hk.le) x hx⟩
  exact exists_subseq_mem_llSolSet_of_valueApprox hY hf hbdd hval_ns
    (fun k ↦ (hxSeq (ns k)).1) hxBar hclus

/-- Local optimality convergence for unrolled bilevel minimization with uniform neighborhood
modulus `δ > 0`: if each `x_T ∈ X` minimizes `x ↦ F(x, y_T(x))` over `Metric.ball x_T δ ∩ X`,
then every cluster point `xBar` of `{x_T}` belongs to `X`, minimizes `optimisticValueFn F f Y`
over `Metric.ball xBar δ ∩ X`, and is a local minimizer of `optimisticValueFn F f Y` on `X`. -/
theorem convergence_local_min_of_valueApprox
    [MetricSpace U] [SeminormedAddCommGroup V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {Y : Set V} {ySeq : ℕ → U → V} {xSeq : ℕ → U} {δ : ℝ}
    (hXcomp : IsCompact X) (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Y))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Y))
    (hval : HasUniformLLValueApprox f X Y ySeq)
    (hisb : HasPointwiseISBApprox F f X Y ySeq)
    (hδ : 0 < δ)
    (hxSeq : ∀ T, xSeq T ∈ X ∧
      IsMinOn (fun x ↦ F x (ySeq T x)) (Metric.ball (xSeq T) δ ∩ X) (xSeq T)) :
    ∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
      xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Y) (Metric.ball xBar δ ∩ X) xBar ∧
        IsLocalMinOn (optimisticValueFn F f Y) X xBar := by
  have hbnd : IsUniformlyBoundedIn ySeq X Y := (hasUniformLLValueApprox_iff.mp hval).1
  have hyY : ∀ T, ∀ x ∈ X, ySeq T x ∈ Y := (isUniformlyBoundedIn_iff.mp hbnd).1
  intro xBar hclus
  obtain ⟨φ₀, _, hφ₀_tend⟩ := hclus.tendsto_subseq
  have hxBar : xBar ∈ X :=
    hXcomp.isClosed.mem_of_tendsto hφ₀_tend (Filter.Eventually.of_forall fun m ↦ (hxSeq (φ₀ m)).1)
  obtain ⟨φ, yBar, hφ_mono, hyBar, hx_sub, hy_sub⟩ :=
    exists_subseq_mem_llSolSet_of_valueApprox hY hf hbdd hval (fun T ↦ (hxSeq T).1) hxBar hclus
  have hmin_ball : IsMinOn (optimisticValueFn F f Y) (Metric.ball xBar δ ∩ X) xBar := by
    rw [isMinOn_iff]
    rintro x ⟨hx_ball, hxX⟩
    rw [Metric.mem_ball] at hx_ball
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_ball : ∀ᶠ m in Filter.atTop, dist (xSeq (φ m)) xBar < δ - dist x xBar :=
      (Metric.tendsto_nhds.mp hx_sub) (δ - dist x xBar) (sub_pos.mpr hx_ball)
    have hev_lo := eventually_optimisticValueFn_le_eval_add hF
      ((hasPointwiseISBApprox_iff.mp hisb xBar hxBar).1) hxBar hyBar
      (fun m ↦ (hxSeq (φ m)).1) (fun m ↦ hyY (φ m) _ (hxSeq (φ m)).1) hx_sub hy_sub
      (ε / 2) (by positivity)
    have htend_hi : Filter.Tendsto (fun m ↦ F x (ySeq (φ m) x)) Filter.atTop
        (𝓝 (optimisticValueFn F f Y x)) :=
      (tendsto_unrolled_eval_optimisticValueFn hY hbnd hisb
        (continuousOn_snd_of_uncurry hf hxX) (continuousOn_snd_of_uncurry hF hxX) hxX).comp
        hφ_mono.tendsto_atTop
    have hev_hi := htend_hi.eventually (gt_mem_nhds
      (by linarith : optimisticValueFn F f Y x < optimisticValueFn F f Y x + ε / 2))
    obtain ⟨m, hm_ball, hlo, hhi⟩ := (hev_ball.and (hev_lo.and hev_hi)).exists
    have hx_mem_m : x ∈ Metric.ball (xSeq (φ m)) δ ∩ X := by
      refine ⟨Metric.mem_ball.mpr ?_, hxX⟩
      have htri := dist_triangle x xBar (xSeq (φ m))
      rw [dist_comm xBar (xSeq (φ m))] at htri; linarith
    have hmin_m := isMinOn_iff.mp (hxSeq (φ m)).2 x hx_mem_m
    linarith
  have hloc : IsLocalMinOn (optimisticValueFn F f Y) X xBar :=
    Filter.eventually_of_mem (inter_mem_nhdsWithin X (Metric.ball_mem_nhds xBar hδ)) fun x hx ↦
      isMinOn_iff.mp hmin_ball x ⟨hx.2, hx.1⟩
  exact ⟨hxBar, hmin_ball, hloc⟩

end MainConvergence

end Papers.arxiv_2101_11517
