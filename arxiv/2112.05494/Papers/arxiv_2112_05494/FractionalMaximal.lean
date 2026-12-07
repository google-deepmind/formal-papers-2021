module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Ghosh, Ezequiel Rela, "Weighted
   Inequalities for Fractional maximal functions on the infinite rooted $k$-ary tree",
   arXiv:2112.05494v1, https://arxiv.org/abs/2112.05494v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2112_05494.TreeGeometry

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Fractional Maximal Operators and Weight Classes on $\mathcal{T}^k$

This module formalizes the fractional Hardy--Littlewood maximal operator $M_\alpha$, the spherical
fractional averages $A_{r,\alpha}$, the spherical fractional maximal operator $\mathcal{S}_\alpha$,
their unweighted pointwise and $L^p$ estimates, the weight classes
$\mathcal{Z}_{p,q}^{\epsilon,\alpha}$ and their two-weight analogue, the necessary condition
(`Nec`), and the non-self-adjointness counterexample and $2^{1-\alpha}$ approximate symmetry for
$A_{r,\alpha}$ on $\mathcal{T}^k$.

## Main declarations

* `Papers.arxiv_2112_05494.weightedMeasure`: weighted counting measure
  `Measure.count.withDensity (fun x ↦ (w x : ℝ≥0∞))` on `KaryTreeVertex k`.
* `Papers.arxiv_2112_05494.fracBallAvg`, `Papers.arxiv_2112_05494.fracMaximal`,
  `Papers.arxiv_2112_05494.hlMaximal`: fractional ball averages, $M_\alpha$, and $M = M_0$.
* `Papers.arxiv_2112_05494.sphericalFracAvg`,
  `Papers.arxiv_2112_05494.sphericalFracMaximal`: spherical fractional averages $A_{r,\alpha}$
  and spherical fractional maximal operator $\mathcal{S}_\alpha$.
* `Papers.arxiv_2112_05494.sphericalFracMaximal_mul_le_fracMaximal` and
  `Papers.arxiv_2112_05494.fracMaximal_le_mul_sphericalFracMaximal`: pointwise equivalence
  $2^{\alpha - 1} \mathcal{S}_\alpha f(x) \le M_\alpha f(x) \le c_\alpha \mathcal{S}_\alpha f(x)$.
* `Papers.arxiv_2112_05494.sphericalFracMaximal_le_l1_hlMaximal` and
  `Papers.arxiv_2112_05494.sphericalFracMaximal_le_eLpNorm_inv`: unweighted $L^1$--$M$
  interpolation and $L^{1/\alpha} \to L^\infty$ bounds.
* `Papers.arxiv_2112_05494.InWeightClass` and `Papers.arxiv_2112_05494.InTwoWeightClass`:
  the one-weight class $\mathcal{Z}_{p,q}^{\epsilon,\alpha}$ (`1 ≤ r`) and two-weight class
  (`0 ≤ r`).
* `Papers.arxiv_2112_05494.necessary_cond_of_bounded`: necessary condition (`Nec`) for
  $\mathcal{S}_\alpha : L^p(w) \to L^q(w)$.
* `Papers.arxiv_2112_05494.not_selfAdjoint_sphericalFracAvg` and
  `Papers.arxiv_2112_05494.sphericalFracAvg_pairing_le`: counterexample showing $A_{r,\alpha}$
  is not self-adjoint on $\mathcal{T}^k$ and the repaired $2^{1-\alpha}$ approximate symmetry.

## Source correspondence

* `main.tex`:
  - Definition 1.1 & Section 1 (`main.tex:158-172`): $M_\alpha$, $M$, $A_{r,\alpha}$,
    $\mathcal{S}_\alpha$, pointwise equivalence, and unweighted bounds.
  - Necessary condition (`main.tex:176-190`): `Nec`.
  - Definition 1.2 (`main.tex:191-197`): $\mathcal{Z}_{p,q}^{\epsilon,\alpha}$.
  - Remark (`main.tex:475-484`): two-weight condition.
-/

public section

namespace Papers.arxiv_2112_05494

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Weighted Counting Measure and $L^p$ Norm Helpers -/

/-- Weighted counting measure `w(A) = ∑_{x ∈ A} w(x)` on `KaryTreeVertex k`. -/
@[expose]
noncomputable def weightedMeasure (k : ℕ) [MeasurableSpace (KaryTreeVertex k)]
    (w : KaryTreeVertex k → ℝ≥0) : Measure (KaryTreeVertex k) :=
  Measure.count.withDensity (fun x ↦ (w x : ℝ≥0∞))

lemma weightedMeasure_def (k : ℕ) [MeasurableSpace (KaryTreeVertex k)]
    (w : KaryTreeVertex k → ℝ≥0) :
    weightedMeasure k w = Measure.count.withDensity (fun x ↦ (w x : ℝ≥0∞)) := rfl

lemma weightedMeasure_apply {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (w : KaryTreeVertex k → ℝ≥0)
    (E : Set (KaryTreeVertex k)) :
    weightedMeasure k w E = ∫⁻ x in E, (w x : ℝ≥0∞) ∂Measure.count := by
  rw [weightedMeasure_def, withDensity_apply _ .of_discrete]

lemma weightedMeasure_eq_tsum {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (w : KaryTreeVertex k → ℝ≥0)
    (E : Set (KaryTreeVertex k)) :
    weightedMeasure k w E = ∑' x : E, (w x : ℝ≥0∞) := by
  rw [weightedMeasure_apply, lintegral_countable _ E.to_countable]
  simp

lemma weightedMeasure_eq_tsum_indicator {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (w : KaryTreeVertex k → ℝ≥0)
    (E : Set (KaryTreeVertex k)) :
    weightedMeasure k w E = ∑' x : KaryTreeVertex k, E.indicator (fun y ↦ (w y : ℝ≥0∞)) x := by
  rw [weightedMeasure_apply, ← lintegral_indicator .of_discrete, lintegral_count]

lemma weightedMeasure_singleton {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (w : KaryTreeVertex k → ℝ≥0)
    (x : KaryTreeVertex k) :
    weightedMeasure k w {x} = (w x : ℝ≥0∞) := by
  rw [weightedMeasure_apply, lintegral_singleton]
  simp

lemma weightedMeasure_finite_eq_sum {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (w : KaryTreeVertex k → ℝ≥0)
    {E : Set (KaryTreeVertex k)} (hE : E.Finite) :
    weightedMeasure k w E = ∑ x ∈ hE.toFinset, (w x : ℝ≥0∞) := by
  rw [weightedMeasure_apply]
  conv_lhs => rw [← hE.coe_toFinset]
  rw [lintegral_finset]
  simp

lemma weightedMeasure_finite_lt_top {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (w : KaryTreeVertex k → ℝ≥0)
    {E : Set (KaryTreeVertex k)} (hE : E.Finite) :
    weightedMeasure k w E < ⊤ := by
  rw [weightedMeasure_finite_eq_sum w hE]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top

instance instSigmaFiniteWeightedMeasure {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (w : KaryTreeVertex k → ℝ≥0) :
    SigmaFinite (weightedMeasure k w) := by
  refine ⟨⟨{ set := fun n ↦ karyBall k (karyRoot k) n
             set_mem := fun _ ↦ trivial
             finite := fun n ↦ weightedMeasure_finite_lt_top w (finite_karyBall k (karyRoot k) n)
             spanning := Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨x.1.length, ?_⟩ }⟩⟩
  rw [mem_karyBall_iff, dist_root_eq_length]

/-- Extended $L^p$ seminorm `(∫⁻ x, g x ^ p ∂μ) ^ (1 / p)` for `ℝ≥0∞`-valued functions. -/
@[expose]
noncomputable def lpNorm {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ)
    (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, g x ^ p ∂μ) ^ (1 / p)

lemma lpNorm_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ) (g : α → ℝ≥0∞) :
    lpNorm μ p g = (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := rfl

lemma lpNorm_real_eq_eLpNorm {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (μ : Measure (KaryTreeVertex k))
    {p : ℝ} (hp : 0 < p) (f : KaryTreeVertex k → ℝ) :
    lpNorm μ p (fun x ↦ ‖f x‖ₑ) = eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (Measurable.of_discrete.aestronglyMeasurable), ENNReal.toReal_ofReal hp.le, one_div]

lemma lpNorm_toReal_le_lpNorm {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) {p : ℝ} (hp : 0 < p) (g : α → ℝ≥0∞) :
    eLpNorm (fun x ↦ (g x).toReal) (ENNReal.ofReal p) μ ≤ lpNorm μ p g := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (Measurable.of_discrete.aestronglyMeasurable), ENNReal.toReal_ofReal hp.le, lpNorm_def,
    one_div]
  gcongr with x
  simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
    ENNReal.ofReal_toReal_le

/-! ### 2. Fractional Maximal Operators on $\mathcal{T}^k$ -/

/-- The fractional ball average `|B(x, r)|^{-(1 - α)} ∑_{y ∈ B(x, r)} |f(y)|`. -/
@[expose]
noncomputable def fracBallAvg (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ)
    (x : KaryTreeVertex k) (r : ℕ) : ℝ :=
  (∑ y ∈ (finite_karyBall k x r).toFinset, |f y|) / ((karyBall k x r).ncard : ℝ) ^ (1 - α)

/-- The fractional Hardy--Littlewood maximal operator $M_\alpha$ on $\mathcal{T}^k$. -/
@[expose]
noncomputable def fracMaximal (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ)
    (x : KaryTreeVertex k) : ℝ≥0∞ :=
  ⨆ r : ℕ, ENNReal.ofReal (fracBallAvg k α f x r)

/-- The Hardy--Littlewood maximal operator $M = M_0$ on $\mathcal{T}^k$. -/
@[expose]
noncomputable def hlMaximal (k : ℕ) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) : ℝ≥0∞ :=
  fracMaximal k 0 f x

/-- The spherical fractional average
`A_{r,α} f(x) = |S(x, r)|^{-(1 - α)} ∑_{y ∈ S(x, r)} |f(y)|`. -/
@[expose]
noncomputable def sphericalFracAvg (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ)
    (x : KaryTreeVertex k) (r : ℕ) : ℝ :=
  (∑ y ∈ (finite_karySphere k x r).toFinset, |f y|) / ((karySphere k x r).ncard : ℝ) ^ (1 - α)

/-- The spherical fractional maximal operator $\mathcal{S}_\alpha$ on $\mathcal{T}^k$. -/
@[expose]
noncomputable def sphericalFracMaximal (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ)
    (x : KaryTreeVertex k) : ℝ≥0∞ :=
  ⨆ r : ℕ, ENNReal.ofReal (sphericalFracAvg k α f x r)

lemma fracBallAvg_def (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k)
    (r : ℕ) :
    fracBallAvg k α f x r =
      (∑ y ∈ (finite_karyBall k x r).toFinset, |f y|) /
        ((karyBall k x r).ncard : ℝ) ^ (1 - α) := rfl

lemma fracMaximal_def (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) :
    fracMaximal k α f x = ⨆ r : ℕ, ENNReal.ofReal (fracBallAvg k α f x r) := rfl

lemma hlMaximal_def (k : ℕ) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) :
    hlMaximal k f x = fracMaximal k 0 f x := rfl

lemma sphericalFracAvg_def (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k)
    (r : ℕ) :
    sphericalFracAvg k α f x r =
      (∑ y ∈ (finite_karySphere k x r).toFinset, |f y|) /
        ((karySphere k x r).ncard : ℝ) ^ (1 - α) := rfl

lemma sphericalFracMaximal_def (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ)
    (x : KaryTreeVertex k) :
    sphericalFracMaximal k α f x = ⨆ r : ℕ, ENNReal.ofReal (sphericalFracAvg k α f x r) := rfl

lemma fracBallAvg_nonneg (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k)
    (r : ℕ) : 0 ≤ fracBallAvg k α f x r := by
  rw [fracBallAvg_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma sphericalFracAvg_nonneg (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k)
    (r : ℕ) : 0 ≤ sphericalFracAvg k α f x r := by
  rw [sphericalFracAvg_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

@[simp]
lemma sphericalFracAvg_zero_radius (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ)
    (x : KaryTreeVertex k) : sphericalFracAvg k α f x 0 = |f x| := by
  rw [sphericalFracAvg_def]
  have hset : (finite_karySphere k x 0).toFinset = {x} := by
    ext y; simp [karySphere_zero]
  have hcard : (karySphere k x 0).ncard = 1 := by simp [karySphere_zero]
  rw [hset, hcard]
  simp

@[simp]
lemma sphericalFracAvg_abs (k : ℕ) (α : ℝ) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k)
    (r : ℕ) : sphericalFracAvg k α (fun y ↦ |f y|) x r = sphericalFracAvg k α f x r := by
  simp [sphericalFracAvg_def]

lemma sphericalFracAvg_smul (k : ℕ) (α c : ℝ) (hc : 0 ≤ c) (f : KaryTreeVertex k → ℝ)
    (x : KaryTreeVertex k) (r : ℕ) :
    sphericalFracAvg k α (fun y ↦ c * f y) x r = c * sphericalFracAvg k α f x r := by
  simp only [sphericalFracAvg_def, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_div_assoc]

lemma sphericalFracAvg_mono (k : ℕ) (α : ℝ) {f g : KaryTreeVertex k → ℝ}
    (hfg : ∀ y, |f y| ≤ |g y|) (x : KaryTreeVertex k) (r : ℕ) :
    sphericalFracAvg k α f x r ≤ sphericalFracAvg k α g x r := by
  rw [sphericalFracAvg_def, sphericalFracAvg_def]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact Finset.sum_le_sum fun y _ ↦ hfg y

lemma sphericalFracAvg_add_le (k : ℕ) (α : ℝ) (f g : KaryTreeVertex k → ℝ)
    (x : KaryTreeVertex k) (r : ℕ) :
    sphericalFracAvg k α (fun y ↦ f y + g y) x r ≤
      sphericalFracAvg k α f x r + sphericalFracAvg k α g x r := by
  rw [sphericalFracAvg_def, sphericalFracAvg_def, sphericalFracAvg_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc ∑ y ∈ (finite_karySphere k x r).toFinset, |f y + g y|
      ≤ ∑ y ∈ (finite_karySphere k x r).toFinset, (|f y| + |g y|) :=
        Finset.sum_le_sum fun y _ ↦ abs_add_le (f y) (g y)
    _ = _ := Finset.sum_add_distrib

lemma sphericalFracAvg_sum_le {ι : Type*} (s : Finset ι) (k : ℕ) (α : ℝ)
    (f : ι → KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) (r : ℕ) :
    sphericalFracAvg k α (fun y ↦ ∑ i ∈ s, f i y) x r ≤
      ∑ i ∈ s, sphericalFracAvg k α (f i) x r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphericalFracAvg_def]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (sphericalFracAvg_add_le k α (f a) (fun y ↦ ∑ i ∈ s, f i y) x r).trans
      (add_le_add_right ih _)

private lemma lintegral_enorm_finiteSet {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (f : KaryTreeVertex k → ℝ)
    {S : Set (KaryTreeVertex k)} (hS : S.Finite) :
    ∫⁻ y in S, ‖f y‖ₑ ∂Measure.count = ENNReal.ofReal (∑ y ∈ hS.toFinset, |f y|) := by
  conv_lhs => rw [← hS.coe_toFinset]
  rw [lintegral_finset, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.count_singleton, mul_one, Real.eNorm_eq_ofReal_abs]

lemma sphericalFracAvg_eq_lintegral_div {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 1 ≤ k) (α : ℝ)
    (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) (r : ℕ) :
    ENNReal.ofReal (sphericalFracAvg k α f x r) =
      (∫⁻ y in karySphere k x r, ‖f y‖ₑ ∂Measure.count) /
        ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) := by
  have hpos_nat : 0 < (karySphere k x r).ncard :=
    lt_of_lt_of_le (Nat.pow_pos hk) (pow_le_ncard_karySphere hk x r)
  have hpos_real : 0 < ((karySphere k x r).ncard : ℝ) := Nat.cast_pos.mpr hpos_nat
  have hden_pos : 0 < ((karySphere k x r).ncard : ℝ) ^ (1 - α) :=
    Real.rpow_pos_of_pos hpos_real _
  rw [sphericalFracAvg_def, ENNReal.ofReal_div_of_pos hden_pos,
    lintegral_enorm_finiteSet f (finite_karySphere k x r), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_pos hpos_real]

lemma fracBallAvg_eq_lintegral_div {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 1 ≤ k) (α : ℝ)
    (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) (r : ℕ) :
    ENNReal.ofReal (fracBallAvg k α f x r) =
      (∫⁻ y in karyBall k x r, ‖f y‖ₑ ∂Measure.count) /
        ((karyBall k x r).ncard : ℝ≥0∞) ^ (1 - α) := by
  have hpos_nat : 0 < (karyBall k x r).ncard := by
    refine lt_of_lt_of_le (lt_of_lt_of_le (Nat.pow_pos hk) (pow_le_ncard_karySphere hk x r)) ?_
    exact Set.ncard_le_ncard (karySphere_subset_karyBall k x r) (finite_karyBall k x r)
  have hpos_real : 0 < ((karyBall k x r).ncard : ℝ) := Nat.cast_pos.mpr hpos_nat
  have hden_pos : 0 < ((karyBall k x r).ncard : ℝ) ^ (1 - α) :=
    Real.rpow_pos_of_pos hpos_real _
  rw [fracBallAvg_def, ENNReal.ofReal_div_of_pos hden_pos,
    lintegral_enorm_finiteSet f (finite_karyBall k x r), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_pos hpos_real]

/-! ### 3. Pointwise Equivalence of $M_\alpha$ and $\mathcal{S}_\alpha$ (`main.tex:169`) -/

/-- Lower pointwise bound `2 ^ (α - 1) * S_α f x ≤ M_α f x` for `2 ≤ k` and `α < 1`. -/
theorem sphericalFracMaximal_mul_le_fracMaximal {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα1 : α < 1) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) :
    ENNReal.ofReal ((2 : ℝ) ^ (α - 1)) * sphericalFracMaximal k α f x ≤
      fracMaximal k α f x := by
  rw [sphericalFracMaximal_def, fracMaximal_def, ENNReal.mul_iSup]
  refine iSup_le fun r ↦ ?_
  refine le_trans ?_ (le_iSup (fun s ↦ ENNReal.ofReal (fracBallAvg k α f x s)) r)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk1 : 1 ≤ k := by omega
  have hs_pos : 0 < ((karySphere k x r).ncard : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos hk1) (pow_le_ncard_karySphere hk1 x r))
  have hb_pos : 0 < ((karyBall k x r).ncard : ℝ) := by
    have hle := Set.ncard_le_ncard (karySphere_subset_karyBall k x r) (finite_karyBall k x r)
    exact lt_of_lt_of_le hs_pos (by exact_mod_cast hle)
  have hb_le : ((karyBall k x r).ncard : ℝ) ≤ 2 * ((karySphere k x r).ncard : ℝ) := by
    exact_mod_cast ncard_karyBall_le_two_mul_ncard_karySphere hk x r
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrpow_le : ((karyBall k x r).ncard : ℝ) ^ (1 - α) ≤
      (2 : ℝ) ^ (1 - α) * ((karySphere k x r).ncard : ℝ) ^ (1 - α) := by
    calc ((karyBall k x r).ncard : ℝ) ^ (1 - α)
        ≤ (2 * ((karySphere k x r).ncard : ℝ)) ^ (1 - α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hb_le h1α.le
      _ = _ := Real.mul_rpow (by norm_num) hs_pos.le
  have hsum_le : ∑ y ∈ (finite_karySphere k x r).toFinset, |f y| ≤
      ∑ y ∈ (finite_karyBall k x r).toFinset, |f y| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
    intro y hy
    simp only [Set.Finite.mem_toFinset] at hy ⊢
    exact karySphere_subset_karyBall k x r hy
  rw [sphericalFracAvg_def, fracBallAvg_def]
  have h2pow : (2 : ℝ) ^ (α - 1) = ((2 : ℝ) ^ (1 - α))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num), neg_sub]
  have hs_pow_pos : 0 < ((karySphere k x r).ncard : ℝ) ^ (1 - α) :=
    Real.rpow_pos_of_pos hs_pos _
  have hb_pow_pos : 0 < ((karyBall k x r).ncard : ℝ) ^ (1 - α) :=
    Real.rpow_pos_of_pos hb_pos _
  have h2_pow_pos : 0 < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by norm_num) _
  rw [h2pow, inv_mul_eq_div, div_div, mul_comm (((karySphere k x r).ncard : ℝ) ^ (1 - α)),
    div_le_div_iff₀ (mul_pos h2_pow_pos hs_pow_pos) hb_pow_pos]
  calc (∑ y ∈ (finite_karySphere k x r).toFinset, |f y|) *
          ((karyBall k x r).ncard : ℝ) ^ (1 - α)
      ≤ (∑ y ∈ (finite_karyBall k x r).toFinset, |f y|) *
          ((2 : ℝ) ^ (1 - α) * ((karySphere k x r).ncard : ℝ) ^ (1 - α)) := by
        gcongr
        exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    _ = (∑ y ∈ (finite_karyBall k x r).toFinset, |f y|) *
          ((2 : ℝ) ^ (1 - α) * ((karySphere k x r).ncard : ℝ) ^ (1 - α)) := rfl

/-- Upper pointwise bound `M_α f x ≤ (2^(1 - α) / (1 - 2^(-(1 - α)))) * S_α f x`
for `2 ≤ k` and `α < 1`. -/
theorem fracMaximal_le_mul_sphericalFracMaximal {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα1 : α < 1) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) :
    fracMaximal k α f x ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - α) / (1 - (2 : ℝ) ^ (-(1 - α)))) *
        sphericalFracMaximal k α f x := by
  rw [fracMaximal_def]
  refine iSup_le fun r ↦ ?_
  have hk1 : 1 ≤ k := by omega
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr_pos : 0 < ((karyBall k x r).ncard : ℝ) := by
    have hs : 0 < (karySphere k x r).ncard :=
      lt_of_lt_of_le (Nat.pow_pos hk1) (pow_le_ncard_karySphere hk1 x r)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hs
      (Set.ncard_le_ncard (karySphere_subset_karyBall k x r) (finite_karyBall k x r)))
  have hball_sum : ∑ y ∈ (finite_karyBall k x r).toFinset, |f y| =
      ∑ s ∈ Finset.range (r + 1), ∑ y ∈ (finite_karySphere k x s).toFinset, |f y| := by
    let : MeasurableSpace (KaryTreeVertex k) := ⊤
    have hint : ∫⁻ y in karyBall k x r, ‖f y‖ₑ ∂Measure.count =
        ∑ s ∈ Finset.range (r + 1), ∫⁻ y in karySphere k x s, ‖f y‖ₑ ∂Measure.count := by
      rw [karyBall_eq_biUnion_karySphere, lintegral_biUnion_finset]
      · exact (pairwiseDisjoint_karySphere k x).subset (Set.subset_univ _)
      · exact fun _ _ ↦ .of_discrete
    rw [lintegral_enorm_finiteSet f (finite_karyBall k x r)] at hint
    have hR : ∑ s ∈ Finset.range (r + 1), ∫⁻ y in karySphere k x s, ‖f y‖ₑ ∂Measure.count =
        ENNReal.ofReal (∑ s ∈ Finset.range (r + 1),
          ∑ y ∈ (finite_karySphere k x s).toFinset, |f y|) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact Finset.sum_congr rfl fun s _ ↦ lintegral_enorm_finiteSet f (finite_karySphere k x s)
    rw [hR] at hint
    exact (ENNReal.ofReal_eq_ofReal_iff
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hint
  have hterm : ∀ s ∈ Finset.range (r + 1),
      ENNReal.ofReal ((∑ y ∈ (finite_karySphere k x s).toFinset, |f y|) /
        ((karyBall k x r).ncard : ℝ) ^ (1 - α)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (r - s)) *
        sphericalFracMaximal k α f x := by
    intro s hs
    have hs_le_r : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hs_pos : 0 < ((karySphere k x s).ncard : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos hk1) (pow_le_ncard_karySphere hk1 x s))
    have hratio : ((karySphere k x s).ncard : ℝ) / ((karyBall k x r).ncard : ℝ) ≤
        2 * ((2 : ℝ) ^ (r - s))⁻¹ := by
      have hnum : ((karySphere k x s).ncard : ℝ) ≤ 2 * (k : ℝ) ^ s := by
        exact_mod_cast ncard_karySphere_le hk1 x s
      have hden : (k : ℝ) ^ r ≤ ((karyBall k x r).ncard : ℝ) := by
        have := le_trans (pow_le_ncard_karySphere hk1 x r)
          (Set.ncard_le_ncard (karySphere_subset_karyBall k x r) (finite_karyBall k x r))
        exact_mod_cast this
      have hkr : (0 : ℝ) < (k : ℝ) ^ r := pow_pos (by positivity) r
      calc ((karySphere k x s).ncard : ℝ) / ((karyBall k x r).ncard : ℝ)
          ≤ (2 * (k : ℝ) ^ s) / (k : ℝ) ^ r := by gcongr
        _ = 2 * ((k : ℝ) ^ s / (k : ℝ) ^ (s + (r - s))) := by
            rw [Nat.add_sub_of_le hs_le_r, mul_div_assoc]
        _ = 2 * ((k : ℝ) ^ (r - s))⁻¹ := by
            rw [pow_add, div_mul_cancel_left₀ (pow_ne_zero _ (by positivity))]
        _ ≤ 2 * ((2 : ℝ) ^ (r - s))⁻¹ := by gcongr
    have hratio_rpow :
        (((karySphere k x s).ncard : ℝ) / ((karyBall k x r).ncard : ℝ)) ^ (1 - α) ≤
          (2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (r - s) := by
      have hnonneg : 0 ≤ 2 * ((2 : ℝ) ^ (r - s))⁻¹ := by positivity
      calc (((karySphere k x s).ncard : ℝ) / ((karyBall k x r).ncard : ℝ)) ^ (1 - α)
          ≤ (2 * ((2 : ℝ) ^ (r - s))⁻¹) ^ (1 - α) :=
            Real.rpow_le_rpow (div_nonneg hs_pos.le hr_pos.le) hratio h1α.le
        _ = (2 : ℝ) ^ (1 - α) * (((2 : ℝ) ^ (r - s))⁻¹) ^ (1 - α) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (r - s) := by
            congr 1
            rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (r - s),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - α))), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
            ring_nf
    have hprod_eq :
        (∑ y ∈ (finite_karySphere k x s).toFinset, |f y|) / ((karyBall k x r).ncard : ℝ) ^ (1 - α) =
          sphericalFracAvg k α f x s *
            (((karySphere k x s).ncard : ℝ) / ((karyBall k x r).ncard : ℝ)) ^ (1 - α) := by
      rw [sphericalFracAvg_def, Real.div_rpow hs_pos.le hr_pos.le]
      field_simp [(Real.rpow_pos_of_pos hs_pos (1 - α)).ne',
        (Real.rpow_pos_of_pos hr_pos (1 - α)).ne']
    rw [hprod_eq]
    have havg_nn : 0 ≤ sphericalFracAvg k α f x s := sphericalFracAvg_nonneg k α f x s
    have hmul_le : sphericalFracAvg k α f x s *
          (((karySphere k x s).ncard : ℝ) / ((karyBall k x r).ncard : ℝ)) ^ (1 - α) ≤
        ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (r - s)) *
          sphericalFracAvg k α f x s := by
      rw [mul_comm (sphericalFracAvg k α f x s)]
      exact mul_le_mul_of_nonneg_right hratio_rpow havg_nn
    refine (ENNReal.ofReal_le_ofReal hmul_le).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [sphericalFracMaximal_def]
    exact le_iSup (fun t ↦ ENNReal.ofReal (sphericalFracAvg k α f x t)) s
  have hgeom : ∑ s ∈ Finset.range (r + 1),
      (2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (r - s) ≤
      (2 : ℝ) ^ (1 - α) / (1 - (2 : ℝ) ^ (-(1 - α))) := by
    have hq_lt : (2 : ℝ) ^ (-(1 - α)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hq_nn : 0 ≤ (2 : ℝ) ^ (-(1 - α)) := by positivity
    have hrev : ∑ s ∈ Finset.range (r + 1), ((2 : ℝ) ^ (-(1 - α))) ^ (r - s) =
        ∑ t ∈ Finset.range (r + 1), ((2 : ℝ) ^ (-(1 - α))) ^ t := by
      refine Finset.sum_bij (fun s _ ↦ r - s) (fun s hs ↦ ?_) (fun a ha b hb h ↦ ?_)
        (fun t ht ↦ ⟨r - t, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_range] at hs ⊢; omega
      · simp only [Finset.mem_range] at ha hb; omega
      · simp only [Finset.mem_range] at ht ⊢; omega
      · simp only [Finset.mem_range] at ht; omega
    rw [← Finset.mul_sum, hrev, geom_sum_eq hq_lt.ne]
    have hneg_div : (((2 : ℝ) ^ (-(1 - α))) ^ (r + 1) - 1) / ((2 : ℝ) ^ (-(1 - α)) - 1) =
        (1 - ((2 : ℝ) ^ (-(1 - α))) ^ (r + 1)) / (1 - (2 : ℝ) ^ (-(1 - α))) := by
      have hne1 : (2 : ℝ) ^ (-(1 - α)) - 1 ≠ 0 := sub_ne_zero.mpr hq_lt.ne
      have hne2 : 1 - (2 : ℝ) ^ (-(1 - α)) ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
      field_simp [hne1, hne2]
      ring
    rw [hneg_div]
    have hpow_nn : 0 ≤ ((2 : ℝ) ^ (-(1 - α))) ^ (r + 1) := pow_nonneg hq_nn _
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(1 - α)) := sub_pos.mpr hq_lt
    calc (2 : ℝ) ^ (1 - α) * ((1 - ((2 : ℝ) ^ (-(1 - α))) ^ (r + 1)) / (1 - (2 : ℝ) ^ (-(1 - α))))
        ≤ (2 : ℝ) ^ (1 - α) * (1 / (1 - (2 : ℝ) ^ (-(1 - α)))) := by
          gcongr; linarith
      _ = (2 : ℝ) ^ (1 - α) / (1 - (2 : ℝ) ^ (-(1 - α))) := by ring
  calc ENNReal.ofReal (fracBallAvg k α f x r)
      = ENNReal.ofReal (∑ s ∈ Finset.range (r + 1),
          (∑ y ∈ (finite_karySphere k x s).toFinset, |f y|) /
            ((karyBall k x r).ncard : ℝ) ^ (1 - α)) := by
        rw [fracBallAvg_def, hball_sum, Finset.sum_div]
    _ = ∑ s ∈ Finset.range (r + 1),
          ENNReal.ofReal ((∑ y ∈ (finite_karySphere k x s).toFinset, |f y|) /
            ((karyBall k x r).ncard : ℝ) ^ (1 - α)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro s _
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ∑ s ∈ Finset.range (r + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (r - s)) *
            sphericalFracMaximal k α f x := Finset.sum_le_sum hterm
    _ = (∑ s ∈ Finset.range (r + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (r - s))) *
          sphericalFracMaximal k α f x := (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal (∑ s ∈ Finset.range (r + 1),
          (2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (r - s)) *
          sphericalFracMaximal k α f x := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 - α) / (1 - (2 : ℝ) ^ (-(1 - α)))) *
          sphericalFracMaximal k α f x := by
        gcongr

/-! ### 4. Unweighted Interpolation and Endpoint Bounds (`main.tex:172`) -/

/-- Unweighted interpolation bound for `2 ≤ k` and `0 ≤ α < 1`:
`S_α f x ≤ 2^(1 - α) * ‖f‖_{L^1(T^k)} ^ α * (M f x) ^ (1 - α)`. -/
theorem sphericalFracMaximal_le_l1_hlMaximal {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) :
    sphericalFracMaximal k α f x ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
        (∫⁻ y, ‖f y‖ₑ ∂Measure.count) ^ α * (hlMaximal k f x) ^ (1 - α) := by
  have hk1 : 1 ≤ k := by omega
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  rw [sphericalFracMaximal_def]
  refine iSup_le fun r ↦ ?_
  rw [sphericalFracAvg_eq_lintegral_div hk1]
  set I : ℝ≥0∞ := ∫⁻ y in karySphere k x r, ‖f y‖ₑ ∂Measure.count
  set L1 : ℝ≥0∞ := ∫⁻ y, ‖f y‖ₑ ∂Measure.count
  have hI_le : I ≤ L1 := setLIntegral_le_lintegral _ _
  have hS_pos : 0 < (karySphere k x r).ncard :=
    lt_of_lt_of_le (Nat.pow_pos hk1) (pow_le_ncard_karySphere hk1 x r)
  have hB_pos : 0 < (karyBall k x r).ncard :=
    lt_of_lt_of_le hS_pos (Set.ncard_le_ncard (karySphere_subset_karyBall k x r)
      (finite_karyBall k x r))
  have hI_split : I = I ^ α * I ^ (1 - α) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hα0 h1α, add_sub_cancel, ENNReal.rpow_one]
  have hdiv_eq : I / ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) =
      I ^ α * (I / ((karySphere k x r).ncard : ℝ≥0∞)) ^ (1 - α) := by
    rw [ENNReal.div_rpow_of_nonneg _ _ h1α, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc,
      ← hI_split]
  have havg_le : I / ((karySphere k x r).ncard : ℝ≥0∞) ≤ 2 * hlMaximal k f x := by
    have hball_int : I ≤ ∫⁻ y in karyBall k x r, ‖f y‖ₑ ∂Measure.count :=
      lintegral_mono_set (karySphere_subset_karyBall k x r)
    have hB_le : ((karyBall k x r).ncard : ℝ≥0∞) ≤ 2 * ((karySphere k x r).ncard : ℝ≥0∞) := by
      exact_mod_cast ncard_karyBall_le_two_mul_ncard_karySphere hk x r
    have hB_ne_zero : ((karyBall k x r).ncard : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB_pos.ne'
    have hB_ne_top : ((karyBall k x r).ncard : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hS_ne_zero : ((karySphere k x r).ncard : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS_pos.ne'
    have hS_ne_top : ((karySphere k x r).ncard : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hratio : ((karySphere k x r).ncard : ℝ≥0∞)⁻¹ ≤
        2 * ((karyBall k x r).ncard : ℝ≥0∞)⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hB_ne_zero) (Or.inl hB_ne_top),
        ← ENNReal.mul_le_mul_iff_right hS_ne_zero hS_ne_top,
        ← mul_assoc, ENNReal.mul_inv_cancel hS_ne_zero hS_ne_top, one_mul, mul_comm]
      exact hB_le
    calc I / ((karySphere k x r).ncard : ℝ≥0∞)
        = I * ((karySphere k x r).ncard : ℝ≥0∞)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (∫⁻ y in karyBall k x r, ‖f y‖ₑ ∂Measure.count) *
            (2 * ((karyBall k x r).ncard : ℝ≥0∞)⁻¹) := by gcongr
      _ = 2 * ((∫⁻ y in karyBall k x r, ‖f y‖ₑ ∂Measure.count) /
            ((karyBall k x r).ncard : ℝ≥0∞) ^ (1 - (0 : ℝ))) := by
          rw [sub_zero, ENNReal.rpow_one, div_eq_mul_inv]; ring
      _ = 2 * ENNReal.ofReal (fracBallAvg k 0 f x r) := by
          rw [fracBallAvg_eq_lintegral_div hk1 0 f x r]
      _ ≤ 2 * hlMaximal k f x := by
          gcongr
          rw [hlMaximal_def, fracMaximal_def]
          exact le_iSup (fun s ↦ ENNReal.ofReal (fracBallAvg k 0 f x s)) r
  calc I / ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α)
      = I ^ α * (I / ((karySphere k x r).ncard : ℝ≥0∞)) ^ (1 - α) := hdiv_eq
    _ ≤ L1 ^ α * (2 * hlMaximal k f x) ^ (1 - α) := by
        gcongr
    _ = L1 ^ α * ((2 : ℝ≥0∞) ^ (1 - α) * (hlMaximal k f x) ^ (1 - α)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1α]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * L1 ^ α * (hlMaximal k f x) ^ (1 - α) := by
        have h2 : (2 : ℝ≥0∞) ^ (1 - α) = ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) := by
          rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos (by norm_num)]
        rw [h2]; ring

/-- Endpoint $L^{1/\alpha} \to L^\infty$ bound for `1 ≤ k` and `0 < α < 1`:
`S_α f x ≤ ‖f‖_{L^{1/α}(T^k)}`. -/
theorem sphericalFracMaximal_le_eLpNorm_inv {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (f : KaryTreeVertex k → ℝ) (x : KaryTreeVertex k) :
    sphericalFracMaximal k α f x ≤
      eLpNorm f (ENNReal.ofReal (1 / α)) Measure.count := by
  have hpq : (1 / α).HolderConjugate (1 / (1 - α)) := by
    refine Real.holderConjugate_iff.mpr ⟨by rw [one_div]; exact one_lt_inv₀ hα0 |>.mpr hα1, ?_⟩
    simp [add_sub_cancel]
  rw [← lpNorm_real_eq_eLpNorm Measure.count (one_div_pos.mpr hα0) f, lpNorm_def,
    sphericalFracMaximal_def]
  simp only [one_div, inv_inv]
  refine iSup_le fun r ↦ ?_
  rw [sphericalFracAvg_eq_lintegral_div hk]
  have hS_pos : 0 < (karySphere k x r).ncard :=
    lt_of_lt_of_le (Nat.pow_pos hk) (pow_le_ncard_karySphere hk x r)
  have hS_ne_zero : ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) ≠ 0 := by
    refine (ENNReal.rpow_pos ?_ (ENNReal.natCast_ne_top _)).ne'
    exact_mod_cast hS_pos
  have hS_ne_top : ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hα1.le) (ENNReal.natCast_ne_top _)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (Measure.count.restrict (karySphere k x r)) hpq
    (Measurable.of_discrete.aemeasurable : AEMeasurable (fun y ↦ ‖f y‖ₑ) _)
    (aemeasurable_const : AEMeasurable (fun _ ↦ (1 : ℝ≥0∞)) _)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
    Measure.restrict_apply, Set.univ_inter] at hholder
  rw [Measure.count_apply_finite _ (finite_karySphere k x r),
    ← Set.ncard_eq_toFinset_card _ (finite_karySphere k x r), one_mul] at hholder
  simp only [one_div, inv_inv] at hholder
  rw [ENNReal.div_le_iff_le_mul (Or.inl hS_ne_zero) (Or.inl hS_ne_top)]
  refine hholder.trans ?_
  gcongr
  exact Measure.restrict_le_self

/-! ### 5. Weight Classes, Non-Self-Adjointness of $A_{r,\alpha}$, and Necessary Condition -/

/-- The two-weight class on $\mathcal{T}^k$: `0 < ε < 1` and there exists `C > 0` such that
`∑_{x ∈ E} u(F ∩ S(x, r)) ≤ C * k^{ε r (1 - α)} * v(E)^{1/p} * u(F)^{1 - 1/q}`
for all `r : ℕ` (`0 ≤ r`) and all sets `E, F ⊂ T^k`. -/
@[expose]
def InTwoWeightClass (k : ℕ) [MeasurableSpace (KaryTreeVertex k)]
    (p q ε α : ℝ) (u v : KaryTreeVertex k → ℝ≥0) : Prop :=
  0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (E F : Set (KaryTreeVertex k)),
    ∑' x : E, weightedMeasure k u (F ∩ karySphere k x r) ≤
      ENNReal.ofReal C * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
        weightedMeasure k v E ^ (1 / p) * weightedMeasure k u F ^ (1 - 1 / q)

/-- The one-weight class $\mathcal{Z}_{p,q}^{\epsilon,\alpha}$ on $\mathcal{T}^k$:
`0 < ε < 1` and there exists `C > 0` such that
`∑_{x ∈ E} w(F ∩ S(x, r)) ≤ C * k^{ε r (1 - α)} * w(E)^{1/p} * w(F)^{1 - 1/q}`
for all `r ≥ 1` and all sets `E, F ⊂ T^k`. -/
@[expose]
def InWeightClass (k : ℕ) [MeasurableSpace (KaryTreeVertex k)]
    (p q ε α : ℝ) (w : KaryTreeVertex k → ℝ≥0) : Prop :=
  0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), 1 ≤ r → ∀ (E F : Set (KaryTreeVertex k)),
    ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) ≤
      ENNReal.ofReal C * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
        weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / q)

lemma inTwoWeightClass_def (k : ℕ) [MeasurableSpace (KaryTreeVertex k)]
    (p q ε α : ℝ) (u v : KaryTreeVertex k → ℝ≥0) :
    InTwoWeightClass k p q ε α u v ↔
      0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (E F : Set (KaryTreeVertex k)),
        ∑' x : E, weightedMeasure k u (F ∩ karySphere k x r) ≤
          ENNReal.ofReal C * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
            weightedMeasure k v E ^ (1 / p) * weightedMeasure k u F ^ (1 - 1 / q) := Iff.rfl

lemma inWeightClass_def (k : ℕ) [MeasurableSpace (KaryTreeVertex k)]
    (p q ε α : ℝ) (w : KaryTreeVertex k → ℝ≥0) :
    InWeightClass k p q ε α w ↔
      0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), 1 ≤ r → ∀ (E F : Set (KaryTreeVertex k)),
        ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) ≤
          ENNReal.ofReal C * (k : ℝ≥0∞) ^ (ε * r * (1 - α)) *
            weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / q) := Iff.rfl

/-- Approximate symmetry of $A_{r,\alpha}$ for `2 ≤ k` and `α < 1` (`2^(1 - α)` comparison bound):
`∑_{x ∈ E} A_{r,α}(w χ_F)(x) ≤ 2^(1 - α) ∑_{y ∈ F} A_{r,α}(χ_E)(y) w(y)`. -/
theorem sphericalFracAvg_pairing_le {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {α : ℝ}
    (hα1 : α < 1) (w : KaryTreeVertex k → ℝ≥0)
    (E F : Set (KaryTreeVertex k)) (r : ℕ) :
    ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) /
        ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
        ∑' y : F, ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y r) * (w y : ℝ≥0∞) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hterm : ∀ x : KaryTreeVertex k,
      weightedMeasure k w (F ∩ karySphere k x r) /
          ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) =
        ∑' y : F, (if (y : KaryTreeVertex k) ∈ karySphere k x r then
          (w y : ℝ≥0∞) / ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) else 0) := by
    intro x
    rw [weightedMeasure_eq_tsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    have hsplit : ∑' z : ↑(F ∩ karySphere k x r),
        (w z : ℝ≥0∞) * (((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹ =
        ∑' y : F, (if (y : KaryTreeVertex k) ∈ karySphere k x r then
          (w y : ℝ≥0∞) / ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) else 0) := by
      let g : KaryTreeVertex k → ℝ≥0∞ := fun y ↦
        (w y : ℝ≥0∞) * (((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹
      calc ∑' z : ↑(F ∩ karySphere k x r), g z
          = ∑' y : KaryTreeVertex k, (F ∩ karySphere k x r).indicator g y := by
            rw [← tsum_subtype (F ∩ karySphere k x r) g]
        _ = ∑' y : KaryTreeVertex k, F.indicator
              (fun z ↦ if z ∈ karySphere k x r then g z else 0) y := by
            refine tsum_congr fun y ↦ ?_
            by_cases hyF : y ∈ F <;> by_cases hyS : y ∈ karySphere k x r <;>
              simp [Set.indicator, hyF, hyS]
        _ = ∑' y : F, (if (y : KaryTreeVertex k) ∈ karySphere k x r then g y else 0) :=
            (tsum_subtype F (fun z ↦ if z ∈ karySphere k x r then g z else 0)).symm
        _ = _ := by simp only [g, div_eq_mul_inv]
    exact hsplit
  simp_rw [hterm]
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y ↦ ?_
  have hS_y_eq : ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y r) * (w y : ℝ≥0∞) =
      (∑' x : E, if (y : KaryTreeVertex k) ∈ karySphere k x r then
        (w y : ℝ≥0∞) / ((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α) else 0) := by
    rw [sphericalFracAvg_eq_lintegral_div hk1]
    have hint :
        ∫⁻ x in karySphere k y r, ‖E.indicator (1 : KaryTreeVertex k → ℝ) x‖ₑ ∂Measure.count =
          ∑' x : E, if (y : KaryTreeVertex k) ∈ karySphere k x r then (1 : ℝ≥0∞) else 0 := by
      rw [lintegral_countable _ (karySphere k y r).to_countable]
      simp only [Measure.count_singleton, mul_one]
      calc ∑' x : ↑(karySphere k y r), ‖E.indicator (1 : KaryTreeVertex k → ℝ) x‖ₑ
          = ∑' x : KaryTreeVertex k,
              (karySphere k y r).indicator
                (fun z ↦ ‖E.indicator (1 : KaryTreeVertex k → ℝ) z‖ₑ) x := by
            rw [← tsum_subtype (karySphere k y r) _]
        _ = ∑' x : KaryTreeVertex k, E.indicator
              (fun z ↦ if (y : KaryTreeVertex k) ∈ karySphere k z r then 1 else 0) x := by
            refine tsum_congr fun z ↦ ?_
            by_cases hzE : z ∈ E <;> by_cases hzS : z ∈ karySphere k y r
            · have hzS' : (y : KaryTreeVertex k) ∈ karySphere k z r := mem_karySphere_comm.mp hzS
              simp [Set.indicator, hzE, hzS, hzS']
            · have hzS' : ¬((y : KaryTreeVertex k) ∈ karySphere k z r) :=
                fun h ↦ hzS (mem_karySphere_comm.mp h)
              simp [Set.indicator, hzE, hzS, hzS']
            · simp [Set.indicator, hzE, hzS]
            · simp [Set.indicator, hzE, hzS]
        _ = ∑' x : E, if (y : KaryTreeVertex k) ∈ karySphere k x r then (1 : ℝ≥0∞) else 0 :=
            (tsum_subtype E _).symm
    rw [hint, div_eq_mul_inv, mul_assoc, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    by_cases h : (y : KaryTreeVertex k) ∈ karySphere k x r <;> simp [h, div_eq_mul_inv, mul_comm]
  rw [hS_y_eq, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases h : (y : KaryTreeVertex k) ∈ karySphere k x r
  · simp only [h, ↓reduceIte]
    have hx_le : ((karySphere k y r).ncard : ℝ≥0∞) ≤
        2 * ((karySphere k x r).ncard : ℝ≥0∞) := by
      have h1 : (karySphere k y r).ncard ≤ 2 * k ^ r := ncard_karySphere_le hk1 y r
      have h2 : k ^ r ≤ (karySphere k x r).ncard := pow_le_ncard_karySphere hk1 x r
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)
    have hpow_le : ((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) := by
      have h2 : ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) = (2 : ℝ≥0∞) ^ (1 - α) := by
        rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos (by norm_num)]
      rw [h2, ← ENNReal.mul_rpow_of_nonneg _ _ h1α]
      exact ENNReal.rpow_le_rpow hx_le h1α
    have hS_x_pos : 0 < (karySphere k x r).ncard :=
      lt_of_lt_of_le (Nat.pow_pos hk1) (pow_le_ncard_karySphere hk1 x r)
    have hS_y_pos : 0 < (karySphere k y r).ncard :=
      lt_of_lt_of_le (Nat.pow_pos hk1) (pow_le_ncard_karySphere hk1 y r)
    have hdx0 : ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) ≠ 0 :=
      (ENNReal.rpow_pos (by exact_mod_cast hS_x_pos) (ENNReal.natCast_ne_top _)).ne'
    have hdx_top : ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg h1α (ENNReal.natCast_ne_top _)
    have hdy0 : ((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α) ≠ 0 :=
      (ENNReal.rpow_pos (by exact_mod_cast hS_y_pos) (ENNReal.natCast_ne_top _)).ne'
    have hdy_top : ((karySphere k y r).ncard : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hdy_rpow_top : ((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg h1α hdy_top
    have hinv : (((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
          (((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hdy0) (Or.inl hdy_rpow_top),
        ← ENNReal.mul_le_mul_iff_right hdx0 hdx_top,
        ← mul_assoc, ENNReal.mul_inv_cancel hdx0 hdx_top, one_mul, mul_comm]
      exact hpow_le
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc (w y : ℝ≥0∞) * (((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹
        ≤ (w y : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
            (((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
            ((w y : ℝ≥0∞) * (((karySphere k y r).ncard : ℝ≥0∞) ^ (1 - α))⁻¹) := by ring
  · simp [h]

/-- Disproof of exact self-adjointness of $A_{r,\alpha}$:
at `k = 2, α = 0, r = 1`, for `E = {root}` and `F = {[0]}`,
`∑_{x ∈ E} A_{1,0}(χ_F)(x) = 1 / 2 ≠ 1 / 3 = ∑_{y ∈ F} A_{1,0}(χ_E)(y)`. -/
theorem not_selfAdjoint_sphericalFracAvg :
    ∃ (x y : KaryTreeVertex 2),
      sphericalFracAvg 2 0 (Set.indicator ({y} : Set (KaryTreeVertex 2)) 1) x 1 ≠
        sphericalFracAvg 2 0 (Set.indicator ({x} : Set (KaryTreeVertex 2)) 1) y 1 := by
  let x : KaryTreeVertex 2 := karyRoot 2
  let y : KaryTreeVertex 2 := ⟨[0], fun i hi ↦ by
    simp only [List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp⟩
  refine ⟨x, y, ?_⟩
  have hxy_adj : (karyTree 2).Adj x y := by
    change (SimpleGraph.sphericallySymmetricTree (fun _ ↦ 2)).Adj x y
    rw [SimpleGraph.sphericallySymmetricTree_adj]
    exact Or.inl ⟨0, by decide, Subtype.ext rfl⟩
  have hyx_sph : y ∈ karySphere 2 x 1 := by
    rw [mem_karySphere_iff]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hxy_adj
  have hxy_sph : x ∈ karySphere 2 y 1 := mem_karySphere_comm.mp hyx_sph
  have hcard_x : (karySphere 2 x 1).ncard = 2 := by
    rw [ncard_karySphere_eq (by decide) x (by decide)]
    have hlen : x.1.length = 0 := rfl
    simp [hlen]
  have hcard_y : (karySphere 2 y 1).ncard = 3 := by
    rw [ncard_karySphere_eq (by decide) y (by decide)]
    have hlen : y.1.length = 1 := rfl
    simp [hlen]
  have hsum_x : ∑ z ∈ (finite_karySphere 2 x 1).toFinset,
      |Set.indicator ({y} : Set (KaryTreeVertex 2)) (1 : KaryTreeVertex 2 → ℝ) z| = 1 := by
    classical
    have hmem : y ∈ (finite_karySphere 2 x 1).toFinset :=
      (finite_karySphere 2 x 1).mem_toFinset.mpr hyx_sph
    rw [← Finset.add_sum_erase _ _ hmem]
    have h0 : ∑ z ∈ (finite_karySphere 2 x 1).toFinset.erase y,
        |Set.indicator ({y} : Set (KaryTreeVertex 2)) (1 : KaryTreeVertex 2 → ℝ) z| = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        simp [Set.indicator, hzy]
    rw [h0, add_zero]
    simp [Set.indicator]
  have hsum_y : ∑ z ∈ (finite_karySphere 2 y 1).toFinset,
      |Set.indicator ({x} : Set (KaryTreeVertex 2)) (1 : KaryTreeVertex 2 → ℝ) z| = 1 := by
    classical
    have hmem : x ∈ (finite_karySphere 2 y 1).toFinset :=
      (finite_karySphere 2 y 1).mem_toFinset.mpr hxy_sph
    rw [← Finset.add_sum_erase _ _ hmem]
    have h0 : ∑ z ∈ (finite_karySphere 2 y 1).toFinset.erase x,
        |Set.indicator ({x} : Set (KaryTreeVertex 2)) (1 : KaryTreeVertex 2 → ℝ) z| = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        simp [Set.indicator, hzx]
    rw [h0, add_zero]
    simp [Set.indicator]
  rw [sphericalFracAvg_def, sphericalFracAvg_def, hsum_x, hsum_y, hcard_x, hcard_y]
  norm_num

/-- Necessary condition for boundedness (`2 ≤ k`, `1 < p`, `1 < q`, `α < 1`): if
`S_α : L^p(w) → L^q(w)` with bound `C`, then
`∑_{x ∈ E} w(F ∩ S(x, r)) ≤ 4^(1 - α) * C * k^{r(1 - α)} * w(E)^{1/p} * w(F)^{1 - 1/q}`. -/
theorem necessary_cond_of_bounded {k : ℕ} [MeasurableSpace (KaryTreeVertex k)]
    [DiscreteMeasurableSpace (KaryTreeVertex k)] (hk : 2 ≤ k) {p q α C : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hα1 : α < 1)
    (w : KaryTreeVertex k → ℝ≥0)
    (hbound : ∀ f : KaryTreeVertex k → ℝ,
      lpNorm (weightedMeasure k w) q (sphericalFracMaximal k α f) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (weightedMeasure k w))
    (r : ℕ) (E F : Set (KaryTreeVertex k)) :
    ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (1 - α) * C) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α)) *
        weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / q) := by
  have hk1 : 1 ≤ k := by omega
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hpair := sphericalFracAvg_pairing_le hk hα1 w E F r
  have hS_ub : ∀ x : KaryTreeVertex k,
      ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α)) := by
    intro x
    have hle : ((karySphere k x r).ncard : ℝ≥0∞) ≤ 2 * (k : ℝ≥0∞) ^ r := by
      exact_mod_cast ncard_karySphere_le hk1 x r
    calc ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α)
        ≤ (2 * (k : ℝ≥0∞) ^ r) ^ (1 - α) := ENNReal.rpow_le_rpow hle h1α
      _ = (2 : ℝ≥0∞) ^ (1 - α) * ((k : ℝ≥0∞) ^ r) ^ (1 - α) :=
          ENNReal.mul_rpow_of_nonneg _ _ h1α
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α)) := by
          have h2 : (2 : ℝ≥0∞) ^ (1 - α) = ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) := by
            rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos (by norm_num)]
          have hkpow : ((k : ℝ≥0∞) ^ r) ^ (1 - α) = (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α)) := by
            rw [← ENNReal.rpow_natCast (k : ℝ≥0∞) r, ← ENNReal.rpow_mul]
          rw [h2, hkpow]
  have hS_pos : ∀ x : KaryTreeVertex k, 0 < (karySphere k x r).ncard :=
    fun x ↦ lt_of_lt_of_le (Nat.pow_pos hk1) (pow_le_ncard_karySphere hk1 x r)
  have hLHS_le : ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α))) *
        ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) /
          ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    have hdx0 : ((karySphere k x.1 r).ncard : ℝ≥0∞) ^ (1 - α) ≠ 0 :=
      (ENNReal.rpow_pos (by exact_mod_cast hS_pos x.1) (ENNReal.natCast_ne_top _)).ne'
    have hdx_top : ((karySphere k x.1 r).ncard : ℝ≥0∞) ^ (1 - α) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg h1α (ENNReal.natCast_ne_top _)
    calc weightedMeasure k w (F ∩ karySphere k x.1 r)
        = (weightedMeasure k w (F ∩ karySphere k x.1 r) /
              ((karySphere k x.1 r).ncard : ℝ≥0∞) ^ (1 - α)) *
            ((karySphere k x.1 r).ncard : ℝ≥0∞) ^ (1 - α) := by
          rw [ENNReal.div_mul_cancel hdx0 hdx_top]
      _ = ((karySphere k x.1 r).ncard : ℝ≥0∞) ^ (1 - α) *
            (weightedMeasure k w (F ∩ karySphere k x.1 r) /
              ((karySphere k x.1 r).ncard : ℝ≥0∞) ^ (1 - α)) := mul_comm _ _
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α))) *
            (weightedMeasure k w (F ∩ karySphere k x.1 r) /
              ((karySphere k x.1 r).ncard : ℝ≥0∞) ^ (1 - α)) := by
          gcongr; exact hS_ub x.1
  have hRHS_eq : ∑' y : F, ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y r) *
        (w y : ℝ≥0∞) =
      ∫⁻ y, ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y r) *
        F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂weightedMeasure k w := by
    classical
    rw [lintegral_countable' (μ := weightedMeasure k w)]
    have hsub : ∀ y : KaryTreeVertex k,
        ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y r) *
            F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * (weightedMeasure k w) {y} =
          F.indicator (fun z ↦ ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) z r) *
            (w z : ℝ≥0∞)) y := by
      intro y
      rw [weightedMeasure_singleton]
      by_cases hy : y ∈ F <;> simp [Set.indicator, hy]
    simp_rw [hsub]
    exact tsum_subtype F (fun z ↦
      ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) z r) * (w z : ℝ≥0∞))
  have hholder_conj : q.HolderConjugate q.conjExponent := .conjExponent hq
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (weightedMeasure k w) hholder_conj
    (Measurable.of_discrete.aemeasurable :
      AEMeasurable (fun y ↦ ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y r)) _)
    (Measurable.of_discrete.aemeasurable :
      AEMeasurable (fun y ↦ F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) _)
  have hLp_avg : (∫⁻ y, ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y r) ^ q
        ∂weightedMeasure k w) ^ (1 / q) ≤
      lpNorm (weightedMeasure k w) q (sphericalFracMaximal k α (E.indicator 1)) := by
    rw [lpNorm_def]
    gcongr with y
    rw [sphericalFracMaximal_def]
    exact le_iSup (fun s ↦ ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y s)) r
  have hLq_F : (∫⁻ y, (F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ q.conjExponent
        ∂weightedMeasure k w) ^ (1 / q.conjExponent) =
      weightedMeasure k w F ^ (1 - 1 / q) := by
    classical
    have hq_pos : 0 < q.conjExponent := hholder_conj.symm.pos
    have hpow : ∀ y, (F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ q.conjExponent =
        F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
      by_cases hy : y ∈ F <;> simp [Set.indicator, hy, hq_pos]
    have hconj_eq : 1 / q.conjExponent = 1 - 1 / q := by
      simp only [one_div]
      linarith [hholder_conj.inv_add_inv_eq_one]
    simp_rw [hpow, lintegral_indicator .of_discrete, setLIntegral_one, hconj_eq]
  have hE_norm : eLpNorm (E.indicator (1 : KaryTreeVertex k → ℝ)) (ENNReal.ofReal p)
        (weightedMeasure k w) =
      weightedMeasure k w E ^ (1 / p) := by
    classical
    rw [← lpNorm_real_eq_eLpNorm (weightedMeasure k w) (zero_lt_one.trans hp), lpNorm_def]
    have hpow : ∀ y, ‖E.indicator (1 : KaryTreeVertex k → ℝ) y‖ₑ ^ p =
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
      by_cases hy : y ∈ E
      · simp [Set.indicator, hy]
      · simp [Set.indicator, hy, (zero_lt_one.trans hp)]
    simp_rw [hpow, lintegral_indicator .of_discrete, setLIntegral_one]
  have h4 : (2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (1 - α) * C) = (4 : ℝ) ^ (1 - α) * C := by
    have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4eq, Real.mul_rpow (by norm_num) (by norm_num), mul_assoc]
  calc ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r)
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α))) *
          ∑' x : E, weightedMeasure k w (F ∩ karySphere k x r) /
            ((karySphere k x r).ncard : ℝ≥0∞) ^ (1 - α) := hLHS_le
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
            ∑' y : F, ENNReal.ofReal (sphericalFracAvg k α (E.indicator 1) y r) *
              (w y : ℝ≥0∞)) := by gcongr
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
            ((lpNorm (weightedMeasure k w) q (sphericalFracMaximal k α (E.indicator 1))) *
              weightedMeasure k w F ^ (1 - 1 / q))) := by
        gcongr
        rw [hRHS_eq]
        refine hholder.trans ?_
        rw [hLq_F]
        gcongr
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
            ((ENNReal.ofReal C * weightedMeasure k w E ^ (1 / p)) *
              weightedMeasure k w F ^ (1 - 1 / q))) := by
        gcongr
        have hb := hbound (E.indicator 1)
        rwa [hE_norm] at hb
    _ = ENNReal.ofReal ((4 : ℝ) ^ (1 - α) * C) * (k : ℝ≥0∞) ^ ((r : ℝ) * (1 - α)) *
          weightedMeasure k w E ^ (1 / p) * weightedMeasure k w F ^ (1 - 1 / q) := by
        rw [← h4, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

end Papers.arxiv_2112_05494
