module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Aldeghi, Florian Häse, Riley J.
   Hickman, Isaac Tamblyn, and Alán Aspuru-Guzik, "Golem: An algorithm for robust experiment and
   process optimization", arXiv:2103.03716 (v2), https://arxiv.org/abs/2103.03716, DOI:
   https://doi.org/10.1039/D1SC01545A. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2103_03716.Defs
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Formalism of Golem: Robust Objectives, Regression Trees, and Analytical Expectations

This module formalizes the core mathematical framework of Aldeghi, Häse, Hickman, Tamblyn, and
Aspuru-Guzik, *Golem: An algorithm for robust experiment and process optimization*
(`arXiv:2103.03716v2`, Sections II–III and Supplementary Information Section S.1).

## Main declarations

All declarations reside inside `namespace Papers.arxiv_2103_03716`:

- **Deterministic and probabilistic robust objectives (`Background`, `Methods`, `SI S.1`)**:
  - `le_worstCaseObjective`, `worstCaseObjective_mono_set`, `le_worstCaseObjectiveWithScale`,
    `worstCaseObjectiveWithScale_mono_set`: worst-case robust counterpart bounds and monotonicity.
  - `probabilisticObjective_eq_integral_shift`: change-of-variables identity
    $\int f(\bm{x} + \bm{t})\,\mathrm{d}\mu(\bm{t})
    = \int f(\bm{y})\,\mathrm{d}(\mu.\mathrm{map}(\bm{x} + \cdot))(\bm{y})$,
    its Lebesgue-density specialization (`probabilisticObjective_eq_integral_density_sub`), and
    density-measure form (`probabilisticObjective_withDensity_eq_integral_sub`).
  - `probabilisticObjective_dirac_zero`: zero-uncertainty recovery $g(\bm{x}) = f(\bm{x})$
    when $\bm{\delta} \sim \delta_{\bm{0}}$.
  - `probabilisticObjective_le_worstCaseObjective`,
    `probabilisticObjective_le_worstCaseObjectiveWithScale`: average-case vs. worst-case dominance
    when the uncertainty law is supported inside $\mathcal{U}(\bm{x})$.
- **Regression trees (`SI S.1.A`, `SI S.1.E–S.1.F`)**:
  - `RegressionTree.eval_eq_of_mem_leaves`, `RegressionTree.pairwiseDisjoint_leaves`,
    `RegressionTree.iUnion_leaves_eq_univ`: leaf tiles form a finite measurable tessellation
    (`RegressionTree.toTessellation`) of $\mathbb{R}^D$ where the tree is constant.
  - `RegressionTree.integral_eval_eq_sum_tiles`: exact finite-series tile decomposition
    $\int f(\bm{x})\,\mathrm{d}\mu(\bm{x}) = \sum_m f_m \mu_{\mathbb{R}}(\mathcal{T}_m^D)$.
  - `RegressionTree.integral_eval_pi_eq_golemExpectation`,
    `RegressionTree.probabilisticObjective_eval_pi_eq_golemExpectation`,
    `RegressionTree.probabilisticObjective_eval_pi_kernel_eq_golemExpectation`: exact closed-form
    Golem formula $\mathbb{E}[f(\widetilde{\bm{x}})]
    = \sum_m f_m \prod_d (F_d(u_{m,d}) - F_d(l_{m,d}))$ for independent (and query-conditional)
    coordinate uncertainties.
  - `cdfDiff_dirac`, `prod_cdfDiff_dirac_subset`,
    `RegressionTree.golemExpectation_eq_sum_filter_dirac`: noiseless-coordinate reduction under
    Dirac point-mass marginals.
  - `RegressionTree.variance_eval_pi_eq_golem`: closed-form single-tree variance.
  - `RegressionTree.numLeaves_le_two_pow_depth`: exponential depth bound on tile count.
- **Non-vacuity witnesses**:
  - `witnessTree2D_integral_uniform`: concrete 2D regression tree evaluated under independent
    `Uniform(0, 1)` coordinate noise.

## Source correspondence

- `background.tex:8–43` (Eq. (3)): `le_worstCaseObjective`,
  `le_worstCaseObjectiveWithScale`, `probabilisticObjective_le_worstCaseObjective`,
  `probabilisticObjective_le_worstCaseObjectiveWithScale`, `probabilisticObjective_dirac_zero`.
- `methods.tex:15–36` (Eq. (4)): `probabilisticObjective_dirac_zero`,
  regression-tree surrogate tessellation.
- `results.tex:62`: `cdfDiff_dirac`, `prod_cdfDiff_dirac_subset`,
  `RegressionTree.golemExpectation_eq_sum_filter_dirac`.
- `supplementary.tex:11–110, 192–200` (Section S.1, Eqs. (6), (14), (18)–(20)):
  `probabilisticObjective_eq_integral_shift`, `probabilisticObjective_eq_integral_density_sub`,
  `probabilisticObjective_withDensity_eq_integral_sub`,
  `RegressionTree.integral_eval_eq_sum_tiles`,
  `RegressionTree.integral_eval_pi_eq_golemExpectation`.

-/

public section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2103_03716

/-! ### Deterministic and probabilistic robust counterparts -/

section Counterparts

variable {E Δ : Type*}

/-- If $f$ is bounded above on $\mathcal{U}(x)$, then every realization $z \in \mathcal{U}(x)$
satisfies $f(z) \le g_{\mathrm{det}}(x)$. -/
theorem le_worstCaseObjective {f : E → ℝ} {U : E → Set E} {x z : E}
    (hbdd : BddAbove (f '' U x)) (hz : z ∈ U x) :
    f z ≤ worstCaseObjective f U x := by
  rw [worstCaseObjective_def]
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- Monotonicity of the deterministic worst-case objective with respect to uncertainty sets. -/
theorem worstCaseObjective_mono_set {f : E → ℝ} {U V : E → Set E} {x : E}
    (hUV : U x ⊆ V x) (hne : (U x).Nonempty) (hbdd : BddAbove (f '' V x)) :
    worstCaseObjective f U x ≤ worstCaseObjective f V x := by
  rw [worstCaseObjective_def, worstCaseObjective_def]
  exact csSup_le_csSup hbdd (hne.image f) (image_mono hUV)

/-- If $f$ is bounded above on $\mathcal{U}(x, \delta)$, then every realization
$z \in \mathcal{U}(x, \delta)$ satisfies $f(z) \le g_{\mathrm{det}}(x; \delta)$. -/
theorem le_worstCaseObjectiveWithScale {f : E → ℝ} {U : E → Δ → Set E} {δ : Δ} {x z : E}
    (hbdd : BddAbove (f '' U x δ)) (hz : z ∈ U x δ) :
    f z ≤ worstCaseObjectiveWithScale f U δ x := by
  rw [worstCaseObjectiveWithScale_def]
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- Monotonicity of the parametric worst-case objective in the uncertainty set
$\mathcal{U}(x, \delta)$. -/
theorem worstCaseObjectiveWithScale_mono_set {f : E → ℝ} {U V : E → Δ → Set E}
    {δ : Δ} {x : E}
    (hUV : U x δ ⊆ V x δ) (hne : (U x δ).Nonempty) (hbdd : BddAbove (f '' V x δ)) :
    worstCaseObjectiveWithScale f U δ x ≤ worstCaseObjectiveWithScale f V δ x := by
  rw [worstCaseObjectiveWithScale_def, worstCaseObjectiveWithScale_def]
  exact csSup_le_csSup hbdd (hne.image f) (image_mono hUV)

/-- When the input noise distribution is the Dirac mass at $0$ (zero uncertainty), the
probabilistic robust objective recovers the original objective function $f(x)$. -/
@[simp]
theorem probabilisticObjective_dirac_zero [AddMonoid E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (f : E → ℝ) (x : E) :
    probabilisticObjective f (Measure.dirac 0) x = f x := by
  rw [probabilisticObjective_def, integral_dirac, add_zero]

/-- Change-of-variables identity: marginalizing over input noise $\bm{\delta} \sim \mu$ equals
integrating $f$ against the shifted input distribution $\mu.\mathrm{map}(\bm{x} + \cdot)$. -/
theorem probabilisticObjective_eq_integral_shift [Add E] [MeasurableSpace E]
    {f : E → ℝ} {μ : Measure E} {x : E}
    (hadd : Measurable fun t : E ↦ x + t) (hf : AEStronglyMeasurable f (μ.map (x + ·))) :
    probabilisticObjective f μ x = ∫ y, f y ∂(μ.map (x + ·)) := by
  rw [probabilisticObjective_def, integral_map hadd.aemeasurable hf]

/-- Lebesgue-density form of the change-of-variables identity on $\mathbb{R}^D$:
$\int_{\mathbb{R}^D} f(\bm{x} + \bm{t})\,p(\bm{t})\,\mathrm{d}\bm{t}
= \int_{\mathbb{R}^D} f(\bm{y})\,p(\bm{y} - \bm{x})\,\mathrm{d}\bm{y}$. -/
theorem probabilisticObjective_eq_integral_density_sub {D : ℕ}
    (f p : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    ∫ t, f (x + t) * p t = ∫ y, f y * p (y - x) := by
  have h := MeasureTheory.integral_add_left_eq_self (μ := volume) (fun y ↦ f y * p (y - x)) x
  simpa [add_sub_cancel_left] using h

/-- Density-measure form of the probabilistic objective: when the noise law is `volume.withDensity`
with nonnegative measurable density $p$, $g(\bm{x}) =
  \int f(\bm{y})\,p(\bm{y} - \bm{x})\,\mathrm{d}\bm{y}$. -/
theorem probabilisticObjective_withDensity_eq_integral_sub {D : ℕ}
    (f p : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ)
    (hp_meas : Measurable p) (hp_nonneg : ∀ t, 0 ≤ p t) :
    probabilisticObjective f (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) x =
      ∫ y, f y * p (y - x) := by
  rw [probabilisticObjective_def,
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun t ↦ (ENNReal.ofReal (p t)).toReal • f (x + t)) =
      fun t ↦ f (x + t) * p t := by
    ext t
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nonneg t), mul_comm]
  rw [hcongr, probabilisticObjective_eq_integral_density_sub]

/-- The average-case probabilistic robust counterpart is never worse (greater) than the
deterministic worst-case counterpart when the noise law is almost surely supported inside the
uncertainty set $\mathcal{U}(x)$. -/
theorem probabilisticObjective_le_worstCaseObjective [Add E] [MeasurableSpace E]
    {f : E → ℝ} {U : E → Set E} {μ : Measure E} [IsProbabilityMeasure μ] {x : E}
    (hsupp : ∀ᵐ δ ∂μ, x + δ ∈ U x) (hbdd : BddAbove (f '' U x))
    (hint : Integrable (fun δ ↦ f (x + δ)) μ) :
    probabilisticObjective f μ x ≤ worstCaseObjective f U x := by
  rw [probabilisticObjective_def]
  calc
    ∫ δ, f (x + δ) ∂μ ≤ ∫ _δ, worstCaseObjective f U x ∂μ := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [hsupp] with δ hδ
      exact le_worstCaseObjective hbdd hδ
    _ = worstCaseObjective f U x := by
      simp [integral_const, probReal_univ]

/-- Average-case vs. parametric worst-case dominance when the noise law is almost surely supported
inside $\mathcal{U}(x, \delta)$. -/
theorem probabilisticObjective_le_worstCaseObjectiveWithScale [Add E] [MeasurableSpace E]
    {f : E → ℝ} {U : E → Δ → Set E} {δ : Δ} {μ : Measure E} [IsProbabilityMeasure μ] {x : E}
    (hsupp : ∀ᵐ d ∂μ, x + d ∈ U x δ) (hbdd : BddAbove (f '' U x δ))
    (hint : Integrable (fun d ↦ f (x + d)) μ) :
    probabilisticObjective f μ x ≤ worstCaseObjectiveWithScale f U δ x := by
  rw [probabilisticObjective_def]
  calc
    ∫ d, f (x + d) ∂μ ≤ ∫ _d, worstCaseObjectiveWithScale f U δ x ∂μ := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [hsupp] with d hd
      exact le_worstCaseObjectiveWithScale hbdd hd
    _ = worstCaseObjectiveWithScale f U δ x := by
      simp [integral_const, probReal_univ]

/-- For a constant objective $f \equiv c$, the probabilistic robust counterpart under any
probability measure equals $c$. -/
@[simp]
theorem probabilisticObjective_const [Add E] [MeasurableSpace E]
    (c : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] (x : E) :
    probabilisticObjective (fun _ ↦ c) μ x = c := by
  simp [probabilisticObjective_def, integral_const, probReal_univ]

/-- Monotonicity of the probabilistic robust objective in the underlying objective function. -/
theorem probabilisticObjective_mono [Add E] [MeasurableSpace E]
    {f₁ f₂ : E → ℝ} {μ : Measure E} {x : E}
    (h : ∀ y, f₁ y ≤ f₂ y)
    (hf₁ : Integrable (fun δ ↦ f₁ (x + δ)) μ) (hf₂ : Integrable (fun δ ↦ f₂ (x + δ)) μ) :
    probabilisticObjective f₁ μ x ≤ probabilisticObjective f₂ μ x :=
  integral_mono hf₁ hf₂ fun δ ↦ h (x + δ)

end Counterparts

private lemma sum_getElem_eq_map_sum {α : Type*} (L : List α) (g : α → ℝ) :
    (∑ i : Fin L.length, g L[i]) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length + 1), g (a :: l)[i.val]) = g a + (l.map g).sum
    rw [Fin.sum_univ_succ, ← ih]
    rfl

/-- For a Dirac point mass $\delta_z$, `I.cdfDiff (Measure.dirac z)` is the indicator
$\mathbf{1}_{z \in I}$. -/
lemma cdfDiff_dirac (I : BoxInterval) (z : ℝ) [Decidable (z ∈ I.toSet)] :
    I.cdfDiff (Measure.dirac z) = if z ∈ I.toSet then 1 else 0 := by
  rw [← BoxInterval.measureReal_eq_cdfDiff, measureReal_def,
    Measure.dirac_apply' z I.measurableSet_toSet]
  by_cases hz : z ∈ I.toSet <;> simp [Set.indicator, hz]

/-- If coordinates outside `S` are noiseless (Dirac masses at `x d`), the product of coordinate
CDF differences vanishes unless `x d ∈ (B.coord d).toSet` for all `d ∉ S`, in which case it reduces
to the product over `S`. -/
lemma prod_cdfDiff_dirac_subset {D : ℕ} (B : AxisBox D) (S : Finset (Fin D))
    (ν : Fin D → Measure ℝ) (x : Fin D → ℝ)
    (hdirac : ∀ d, d ∉ S → ν d = Measure.dirac (x d))
    [Decidable (∀ d ∉ S, x d ∈ (B.coord d).toSet)] :
    (∏ d : Fin D, (B.coord d).cdfDiff (ν d)) =
      if ∀ d ∉ S, x d ∈ (B.coord d).toSet then
        ∏ d ∈ S, (B.coord d).cdfDiff (ν d)
      else 0 := by
  classical
  split_ifs with hx
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun d ↦ d ∈ S)]
    have hS : Finset.filter (fun d : Fin D ↦ d ∈ S) Finset.univ = S := by ext d; simp
    have hnotS : ∏ d ∈ Finset.filter (fun d : Fin D ↦ d ∉ S) Finset.univ,
        (B.coord d).cdfDiff (ν d) = 1 := by
      refine Finset.prod_eq_one fun d hd ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [hdirac d hd, cdfDiff_dirac, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hx d hd)))]
    rw [hS, hnotS, mul_one]
  · push Not at hx
    obtain ⟨d₀, hd₀, hnot⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ d₀) ?_
    rw [hdirac d₀ hd₀, cdfDiff_dirac, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]

/-! ### Regression trees: tessellations, moments, and depth scaling -/

namespace RegressionTree

/-- Every regression tree has at least one leaf ($M \ge 1$). -/
theorem numLeaves_pos {D : ℕ} (T : RegressionTree D) : 0 < T.numLeaves := by
  induction T with
  | leaf _ => exact Nat.zero_lt_one
  | node _ _ _ _ ihl ihr => exact Nat.add_pos_left ihl _

/-- A binary regression tree of depth $d$ has at most $2^d$ leaves (tiles). -/
theorem numLeaves_le_two_pow_depth {D : ℕ} (T : RegressionTree D) :
    T.numLeaves ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp
  | node _ _ l r ihl ihr =>
    simp only [numLeaves_node, depth_node]
    have hl : l.numLeaves ≤ 2 ^ max l.depth r.depth :=
      ihl.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have hr : r.numLeaves ≤ 2 ^ max l.depth r.depth :=
      ihr.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    calc
      l.numLeaves + r.numLeaves ≤ 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth :=
        Nat.add_le_add hl hr
      _ = 2 ^ (1 + max l.depth r.depth) := by rw [Nat.pow_add]; ring

private lemma length_leavesIn {D : ℕ} (T : RegressionTree D) (B : AxisBox D) :
    (T.leavesIn B).length = T.numLeaves := by
  induction T generalizing B with
  | leaf _ => rfl
  | node _ _ _ _ ihl ihr => simp [ihl, ihr]

@[simp]
lemma length_leaves {D : ℕ} (T : RegressionTree D) : T.leaves.length = T.numLeaves := by
  rw [leaves_def]
  exact T.length_leavesIn (AxisBox.univ D)

/-- Every leaf tile extracted inside `B` is contained in `B`. -/
private lemma leaf_subset_of_mem_leavesIn {D : ℕ} (T : RegressionTree D) {B : AxisBox D}
    {tile : AxisBox D × ℝ} (ht : tile ∈ T.leavesIn B) :
    tile.1.toSet ⊆ B.toSet := by
  induction T generalizing B with
  | leaf v =>
    simp only [leavesIn_leaf, List.mem_singleton] at ht
    subst ht
    exact Subset.rfl
  | node d t l r ihl ihr =>
    simp only [leavesIn_node, List.mem_append] at ht
    rcases ht with hl | hr
    · exact (ihl hl).trans (by rw [AxisBox.toSet_splitLeft]; exact inter_subset_left)
    · exact (ihr hr).trans (by rw [AxisBox.toSet_splitRight]; exact inter_subset_left)

/-- The tree evaluates to the leaf's constant value $f_m$ at every point in tile
$\mathcal{T}_m^D$. -/
theorem eval_eq_of_mem_leavesIn {D : ℕ} (T : RegressionTree D) {B : AxisBox D}
    {tile : AxisBox D × ℝ} (ht : tile ∈ T.leavesIn B) {x : Fin D → ℝ} (hx : x ∈ tile.1.toSet) :
    T.eval x = tile.2 := by
  induction T generalizing B with
  | leaf v =>
    simp only [leavesIn_leaf, List.mem_singleton] at ht
    subst ht
    rfl
  | node d t l r ihl ihr =>
    simp only [leavesIn_node, List.mem_append] at ht
    rcases ht with hl | hr
    · have hxL : x ∈ (B.splitLeft d t).toSet := l.leaf_subset_of_mem_leavesIn hl hx
      rw [AxisBox.toSet_splitLeft] at hxL
      have hle : x d ≤ t := hxL.2
      rw [eval_node, ite_eq_left hle]
      exact ihl hl
    · have hxR : x ∈ (B.splitRight d t).toSet := r.leaf_subset_of_mem_leavesIn hr hx
      rw [AxisBox.toSet_splitRight] at hxR
      have hgt : t < x d := hxR.2
      rw [eval_node, ite_eq_right (not_le.mpr hgt)]
      exact ihr hr

/-- On every leaf tile $(\mathcal{T}_m^D, f_m)$ of `T.leaves`, the tree takes the constant value
$f_m$. -/
theorem eval_eq_of_mem_leaves {D : ℕ} (T : RegressionTree D) {tile : AxisBox D × ℝ}
    (ht : tile ∈ T.leaves) {x : Fin D → ℝ} (hx : x ∈ tile.1.toSet) :
    T.eval x = tile.2 := by
  rw [leaves_def] at ht
  exact T.eval_eq_of_mem_leavesIn ht hx

/-- The leaf tiles in `T.leavesIn B` are pairwise disjoint as subsets of $\mathbb{R}^D$. -/
private lemma pairwise_disjoint_leavesIn {D : ℕ} (T : RegressionTree D) (B : AxisBox D) :
    (T.leavesIn B).Pairwise (fun a b ↦ Disjoint a.1.toSet b.1.toSet) := by
  induction T generalizing B with
  | leaf _ => simp
  | node d t l r ihl ihr =>
    rw [leavesIn_node, List.pairwise_append]
    refine ⟨ihl _, ihr _, fun a ha b hb ↦ ?_⟩
    have ha' : a.1.toSet ⊆ (B.splitLeft d t).toSet := l.leaf_subset_of_mem_leavesIn ha
    have hb' : b.1.toSet ⊆ (B.splitRight d t).toSet := r.leaf_subset_of_mem_leavesIn hb
    rw [AxisBox.toSet_splitLeft] at ha'
    rw [AxisBox.toSet_splitRight] at hb'
    refine Disjoint.mono ha' hb' (Set.disjoint_left.2 fun x hxL hxR ↦ ?_)
    have hle : x d ≤ t := hxL.2
    have hgt : t < x d := hxR.2
    exact not_lt_of_ge hle hgt

/-- The leaf tiles of `T` cover `B.toSet` exactly. -/
private lemma biUnion_leavesIn_eq {D : ℕ} (T : RegressionTree D) (B : AxisBox D) :
    (⋃ i : Fin (T.leavesIn B).length, ((T.leavesIn B)[i]).1.toSet) = B.toSet := by
  induction T generalizing B with
  | leaf _ => ext x; simp
  | node d t l r ihl ihr =>
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact (node d t l r).leaf_subset_of_mem_leavesIn (List.getElem_mem ..) hi
    · intro hxB
      by_cases hxd : x d ≤ t
      · have hxL : x ∈ (B.splitLeft d t).toSet := by
          rw [AxisBox.toSet_splitLeft]; exact ⟨hxB, hxd⟩
        rw [← ihl (B.splitLeft d t), mem_iUnion] at hxL
        obtain ⟨j, hj⟩ := hxL
        refine ⟨⟨j.val, by simp; omega⟩, ?_⟩
        simpa [List.getElem_append_left j.isLt] using hj
      · have hxR : x ∈ (B.splitRight d t).toSet := by
          rw [AxisBox.toSet_splitRight]; exact ⟨hxB, lt_of_not_ge hxd⟩
        rw [← ihr (B.splitRight d t), mem_iUnion] at hxR
        obtain ⟨j, hj⟩ := hxR
        refine ⟨⟨(l.leavesIn (B.splitLeft d t)).length + j.val, by simp⟩, ?_⟩
        simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hj

/-- The indexed leaf tiles of a regression tree are pairwise disjoint. -/
theorem pairwiseDisjoint_leaves {D : ℕ} (T : RegressionTree D) :
    Pairwise (Disjoint on fun i : Fin T.leaves.length ↦ (T.leaves[i]).1.toSet) := by
  have hp := List.pairwise_iff_getElem.mp (T.pairwise_disjoint_leavesIn (AxisBox.univ D))
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hp i.val j.val i.isLt j.isLt hlt
  · exact (hp j.val i.val j.isLt i.isLt hgt).symm

/-- The leaf tiles of a regression tree partition all of $\mathbb{R}^D$. -/
theorem iUnion_leaves_eq_univ {D : ℕ} (T : RegressionTree D) :
    (⋃ i : Fin T.leaves.length, (T.leaves[i]).1.toSet) = Set.univ := by
  have h := (T.biUnion_leavesIn_eq (AxisBox.univ D)).trans (AxisBox.toSet_univ D)
  exact h

/-- Canonical `FiniteTessellation (Fin D → ℝ)` induced by a regression tree. -/
@[expose] noncomputable def toTessellation {D : ℕ} (T : RegressionTree D) :
    FiniteTessellation (Fin D → ℝ) where
  numTiles := T.leaves.length
  tile i := (T.leaves[i]).1.toSet
  val i := (T.leaves[i]).2
  measurableSet_tile i := (T.leaves[i]).1.measurableSet_toSet
  pairwiseDisjoint := T.pairwiseDisjoint_leaves
  iUnion_eq_univ := T.iUnion_leaves_eq_univ

/-- Evaluating the tessellation induced by `T` agrees pointwise with `T.eval`. -/
theorem toTessellation_eval_eq {D : ℕ} (T : RegressionTree D) (x : Fin D → ℝ) :
    T.toTessellation.eval x = T.eval x := by
  have hx : x ∈ ⋃ i, T.toTessellation.tile i := by
    rw [T.toTessellation.iUnion_eq_univ]; trivial
  rw [mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  rw [T.toTessellation.eval_eq_of_mem hi]
  exact (T.eval_eq_of_mem_leaves (List.getElem_mem ..) hi).symm

/-- Every regression tree evaluation function is Borel measurable. -/
theorem measurable_eval {D : ℕ} (T : RegressionTree D) : Measurable T.eval := by
  have hcongr : T.eval = T.toTessellation.eval := funext fun x ↦ (T.toTessellation_eval_eq x).symm
  rw [hcongr]
  exact T.toTessellation.measurable_eval

/-- Every regression tree is globally bounded on $\mathbb{R}^D$. -/
theorem exists_bound_abs_eval {D : ℕ} (T : RegressionTree D) :
    ∃ C : ℝ, ∀ x : Fin D → ℝ, |T.eval x| ≤ C := by
  have hcongr : T.eval = T.toTessellation.eval := funext fun x ↦ (T.toTessellation_eval_eq x).symm
  rw [hcongr]
  exact T.toTessellation.exists_bound_abs_eval

/-- Every regression tree is integrable (and square-integrable, i.e., `MemLp _ 2`) with respect to
any finite measure on $\mathbb{R}^D$. -/
theorem memLp_eval {D : ℕ} (T : RegressionTree D) (μ : Measure (Fin D → ℝ)) [IsFiniteMeasure μ]
    (p : ℝ≥0∞) : MemLp T.eval p μ := by
  have hcongr : T.eval = T.toTessellation.eval := funext fun x ↦ (T.toTessellation_eval_eq x).symm
  rw [hcongr]
  exact T.toTessellation.memLp_eval μ p

/-- Every regression tree is integrable with respect to any finite measure on $\mathbb{R}^D$. -/
theorem integrable_eval {D : ℕ} (T : RegressionTree D) (μ : Measure (Fin D → ℝ))
    [IsFiniteMeasure μ] : Integrable T.eval μ :=
  memLp_one_iff_integrable.mp (T.memLp_eval μ 1)

/-- General tile-expectation identity for a regression tree: for every finite measure $\mu$ on
$\mathbb{R}^D$ and any real function $\varphi : \mathbb{R} \to \mathbb{R}$ (such as $\mathrm{id}$
for $\mathbb{E}[f]$ or $(\cdot)^2$ for $\mathbb{E}[f^2]$),
$$\int_{\mathbb{R}^D} \varphi(T(\bm{x}))\,\mathrm{d}\mu(\bm{x})
= \sum_{m} \varphi(f_m)\,\mu_{\mathbb{R}}(\mathcal{T}_m^D).$$ -/
theorem integral_comp_eval_eq_sum_tiles {D : ℕ} (T : RegressionTree D) (φ : ℝ → ℝ)
    (μ : Measure (Fin D → ℝ)) [IsFiniteMeasure μ] :
    ∫ x, φ (T.eval x) ∂μ =
      ∑ i : Fin T.leaves.length, φ (T.leaves[i]).2 * μ.real (T.leaves[i]).1.toSet := by
  have hcongr : T.eval = T.toTessellation.eval := funext fun x ↦ (T.toTessellation_eval_eq x).symm
  rw [hcongr]
  exact T.toTessellation.integral_comp_eval_eq_sum φ μ

/-- Tile-weighted expectation formula for a regression tree under any finite measure $\mu$ on
$\mathbb{R}^D$: $\mathbb{E}_{\mu}[T] = \sum_{m=1}^{M} f_m \cdot P_\mu(\mathcal{T}_m^D)$. -/
theorem integral_eval_eq_sum_tiles {D : ℕ} (T : RegressionTree D)
    (μ : Measure (Fin D → ℝ)) [IsFiniteMeasure μ] :
    ∫ x, T.eval x ∂μ =
      ∑ i : Fin T.leaves.length, (T.leaves[i]).2 * μ.real (T.leaves[i]).1.toSet :=
  T.integral_comp_eval_eq_sum_tiles id μ

private lemma list_map_sum_leavesIn_eq_golemExpectationIn {D : ℕ} (T : RegressionTree D)
    (B : AxisBox D) (ν : Fin D → Measure ℝ) :
    ((T.leavesIn B).map fun tile ↦
        tile.2 * ∏ d : Fin D, (tile.1.coord d).cdfDiff (ν d)).sum =
      T.golemExpectationIn B ν := by
  induction T generalizing B with
  | leaf v => simp
  | node d t l r ihl ihr =>
    simp [List.map_append, List.sum_append, ihl, ihr]

/-- Recursive evaluation identity: `T.golemExpectation ν` equals
`T.golemExpectationIn (AxisBox.univ D) ν`. -/
theorem golemExpectation_eq_golemExpectationIn {D : ℕ} (T : RegressionTree D)
    (ν : Fin D → Measure ℝ) :
    T.golemExpectation ν = T.golemExpectationIn (AxisBox.univ D) ν := by
  rw [golemExpectation_def,
    sum_getElem_eq_map_sum T.leaves
      (fun tile ↦ tile.2 * ∏ d : Fin D, (tile.1.coord d).cdfDiff (ν d)),
    leaves_def, list_map_sum_leavesIn_eq_golemExpectationIn]

/-- **Main Golem identity for a single regression tree**: under independent coordinate input laws
$\mu = \bigotimes_{d=1}^D \nu_d$, the true expectation $\mathbb{E}[T(\widetilde{\bm{x}})]$ equals
the closed-form finite CDF series `T.golemExpectation ν`. -/
theorem integral_eval_pi_eq_golemExpectation {D : ℕ} (T : RegressionTree D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, T.eval x ∂(Measure.pi ν) = T.golemExpectation ν := by
  rw [T.integral_eval_eq_sum_tiles (Measure.pi ν), golemExpectation_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AxisBox.measureReal_pi_eq_prod_cdfDiff]

/-- Shifted-noise form of the single-tree Golem identity: for query location $\bm{x}_k$ and
independent coordinate noise laws $\delta_d \sim \eta_d$, the probabilistic robust objective
$g(\bm{x}_k) = \mathbb{E}[T(\bm{x}_k + \bm{\delta})]$ equals `T.golemExpectation` evaluated at the
shifted coordinate laws $\eta_d.\mathrm{map}(x_{k,d} + \cdot)$. -/
theorem probabilisticObjective_eval_pi_eq_golemExpectation {D : ℕ} (T : RegressionTree D)
    (η : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (η d)] (x : Fin D → ℝ) :
    probabilisticObjective T.eval (Measure.pi η) x =
      T.golemExpectation (fun d ↦ (η d).map (x d + ·)) := by
  have hpi : (Measure.pi η).map (x + ·) = Measure.pi (fun d ↦ (η d).map (x d + ·)) :=
    MeasureTheory.Measure.pi_map_pi (μ := η) (f := fun (d : Fin D) (t : ℝ) ↦ x d + t)
      (fun d ↦ (measurable_const.add measurable_id).aemeasurable)
  have hadd : Measurable fun t : Fin D → ℝ ↦ x + t := measurable_const.add measurable_id
  rw [probabilisticObjective_eq_integral_shift hadd
        T.measurable_eval.aestronglyMeasurable, hpi]
  exact T.integral_eval_pi_eq_golemExpectation (fun d ↦ (η d).map (x d + ·))

/-- Query-conditional noise form of the single-tree Golem identity: when the coordinate noise law
$\eta(\bm{x})_d$ depends on the query location $\bm{x}$ (covering location-dependent uncertainties
$p(\widetilde{x}_d \mid \bm{x})$), the robust objective equals `T.golemExpectation` at the shifted
conditional coordinate distributions. -/
theorem probabilisticObjective_eval_pi_kernel_eq_golemExpectation {D : ℕ} (T : RegressionTree D)
    (η : (Fin D → ℝ) → Fin D → Measure ℝ) [∀ x d, IsProbabilityMeasure (η x d)]
    (x : Fin D → ℝ) :
    probabilisticObjective T.eval (Measure.pi (η x)) x =
      T.golemExpectation (fun d ↦ (η x d).map (x d + ·)) :=
  T.probabilisticObjective_eval_pi_eq_golemExpectation (η x) x

/-- Closed-form second moment for a single regression tree under independent coordinate laws. -/
theorem integral_sq_eval_pi_eq_golemSecondMoment {D : ℕ} (T : RegressionTree D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, (T.eval x) ^ 2 ∂(Measure.pi ν) = T.golemSecondMoment ν := by
  rw [T.integral_comp_eval_eq_sum_tiles (fun v ↦ v ^ 2) (Measure.pi ν), golemSecondMoment_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AxisBox.measureReal_pi_eq_prod_cdfDiff]

/-- Closed-form variance for a single regression tree under independent coordinate laws:
$\mathrm{Var}[T(\widetilde{\bm{x}})]
= \mathbb{E}[T(\widetilde{\bm{x}})^2] - \mathbb{E}[T(\widetilde{\bm{x}})]^2$. -/
theorem variance_eval_pi_eq_golem {D : ℕ} (T : RegressionTree D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    Var[T.eval; Measure.pi ν] =
      T.golemSecondMoment ν - (T.golemExpectation ν) ^ 2 := by
  rw [variance_eq_sub (T.memLp_eval (Measure.pi ν) 2),
    T.integral_eval_pi_eq_golemExpectation ν]
  change ∫ x, (T.eval x) ^ 2 ∂(Measure.pi ν) - (T.golemExpectation ν) ^ 2 = _
  rw [T.integral_sq_eval_pi_eq_golemSecondMoment ν]

/-- The tile probabilities of any regression tree sum to $1$ under every probability measure. -/
theorem sum_prob_leaves_eq_one {D : ℕ} (T : RegressionTree D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∑ i : Fin T.leaves.length, ∏ d : Fin D, ((T.leaves[i]).1.coord d).cdfDiff (ν d) = 1 := by
  have h := T.integral_comp_eval_eq_sum_tiles (fun _ ↦ (1 : ℝ)) (Measure.pi ν)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (AxisBox.measureReal_pi_eq_prod_cdfDiff _ _).symm

/-- Noiseless coordinate reduction (`results.tex`, `SI S.1.F`): when coordinates outside `S`
have Dirac distributions centered at `x d`, `T.golemExpectation ν` sums only over leaves whose
noiseless coordinates contain `x`, with coordinate products restricted to `S`. -/
theorem golemExpectation_eq_sum_filter_dirac {D : ℕ} (T : RegressionTree D)
    (S : Finset (Fin D)) (ν : Fin D → Measure ℝ) (x : Fin D → ℝ)
    (hdirac : ∀ d, d ∉ S → ν d = Measure.dirac (x d))
    [∀ (i : Fin T.leaves.length) (d : Fin D), Decidable (x d ∈ ((T.leaves[i]).1.coord d).toSet)] :
    T.golemExpectation ν =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T.leaves.length ↦
          ∀ d ∉ S, x d ∈ ((T.leaves[i]).1.coord d).toSet),
        (T.leaves[i]).2 * ∏ d ∈ S, ((T.leaves[i]).1.coord d).cdfDiff (ν d) := by
  rw [golemExpectation_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prod_cdfDiff_dirac_subset _ S ν x hdirac]
  split_ifs <;> simp

end RegressionTree

/-! ### Non-vacuity witnesses: concrete 2D trees with Uniform input noise -/

/-- A concrete two-dimensional regression tree with three leaves splitting on coordinate $0$ at $0$
and then on coordinate $1$ at $1/2$ in the right branch. -/
@[expose] noncomputable def witnessTree2D : RegressionTree 2 :=
  .node 0 0 (.leaf 2) (.node 1 (1 / 2) (.leaf 10) (.leaf 4))

/-- A second concrete two-dimensional regression tree splitting on coordinate $1$ at $1/2$. -/
@[expose] noncomputable def witnessTree2DAlt : RegressionTree 2 :=
  .node 1 (1 / 2) (.leaf 3) (.leaf 9)

/-- The concrete 2D witness tree has $3$ leaves. -/
theorem witnessTree2D_numLeaves : witnessTree2D.numLeaves = 3 := rfl

/-- Closed-form Golem expectation of `witnessTree2D` under independent `Uniform(0, 1)`
coordinate laws equals $7$. -/
lemma witnessTree2D_golemExpectation_uniform :
    witnessTree2D.golemExpectation (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) =
      7 := by
  have hcdf0 : cdf (TauCeti.Probability.uniformMeasure 0 1) 0 = 0 := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]; norm_num
  have hcdfHalf : cdf (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 1 / 2 := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]; norm_num
  rw [RegressionTree.golemExpectation_eq_golemExpectationIn, witnessTree2D]
  simp [Fin.prod_univ_two]
  norm_num [hcdf0, hcdfHalf]

/-- Closed-form Golem expectation of `witnessTree2DAlt` under independent `Uniform(0, 1)`
coordinate laws equals $6$. -/
lemma witnessTree2DAlt_golemExpectation_uniform :
    witnessTree2DAlt.golemExpectation
        (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 6 := by
  have hcdfHalf : cdf (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 1 / 2 := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]; norm_num
  rw [RegressionTree.golemExpectation_eq_golemExpectationIn, witnessTree2DAlt]
  simp [Fin.prod_univ_two]
  norm_num [hcdfHalf]

/-- Exact closed-form evaluation of `witnessTree2D` under independent `Uniform(0, 1)` ×
`Uniform(0, 1)` input uncertainty, demonstrating joint non-vacuity of the main Golem theorem on a
non-degenerate 2D tree with continuous probability measures. -/
theorem witnessTree2D_integral_uniform :
    ∫ x, witnessTree2D.eval x ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) =
      7 := by
  have : ∀ _ : Fin 2, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  rw [witnessTree2D.integral_eval_pi_eq_golemExpectation, witnessTree2D_golemExpectation_uniform]

end Papers.arxiv_2103_03716
