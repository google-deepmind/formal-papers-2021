module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2110_09651.AucVariational
public import Papers.arxiv_2110_09651.RkhsConcentration

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two-Step AUC Lower Bounding Algorithm and Sorted Rank Empirical CDF

Formalization of Algorithm 1 (`\label{alg:lowerbound}`, `\label{eq.auc.maximizer}`) and the
Section 6.3 sorted-rank empirical CDF identity of Song Liu, *Estimating the Arc Length of the
Optimal ROC Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`):

* **Section 6.3 sorted-rank empirical CDF identity (`neurips_2022.tex` line 963)**:
  - Uses canonical `ProbabilityTheory.empiricalCdfOfFintype`, proving the `1 - empiricalTpr`
    relation (`empiricalCdfOfFintype_eq_one_sub_empiricalTpr`) and the sorted-rank identity
    `empiricalCdfOfFintype s (s k) = (k + 1) / n` (`empiricalCdfOfFintype_strictMono_fin`).
* **Algorithm 1 (`\label{alg:lowerbound}`, `\label{eq.auc.maximizer}`)**:
  - `weightedEmpiricalArcLoss`, `weightedRegArcObj`, `weightedEmpiricalArcEstimator`: convex
    weighted empirical RKHS solver, uniqueness, and `RKHS.sampleSubspace` representer.
  - `twoStepStep1Score`, `twoStepSampleWeight`, `twoStepAucEstimator`: Algorithm 1 two-step
    estimator with proved weight nonnegativity (`0 < lam₁`) and Step-2 optimality (`0 < lam₂`).
* **Concrete witness**: `twoStepAucEstimator_boolTwo_witness` on `EuclideanSpace ℝ (Fin 2)` over
  `Bool`.

## Main declarations

* `empiricalCdfOfFintype_eq_one_sub_empiricalTpr`, `empiricalCdfOfFintype_strictMono_fin`:
  sorted-rank empirical CDF identity and `empiricalTpr` relation.
* `weightedEmpiricalArcLoss`, `weightedRegArcObj`, `weightedEmpiricalArcEstimator`,
  `twoStepStep1Score`, `twoStepSampleWeight`, `twoStepAucEstimator`,
  `twoStepSampleWeight_nonneg`, `twoStepAucEstimator_spec`,
  `twoStepAucEstimator_kerFun_mem_sampleSubspace`: Algorithm 1 and weighted RKHS solver.
* `twoStepAucEstimator_boolTwo_witness`: concrete Algorithm 1 witness.

## Source correspondence

Anchored to `neurips_2022.tex` (`arXiv:2110.09651v3`):
* Algorithm 1 (`\label{alg:lowerbound}`, `\label{eq.auc.maximizer}`): lines 862–886.
* Section 6.3 sorted-rank formula: line 963.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2110_09651

/-! ### Algorithm 1 (`alg:lowerbound`, `eq.auc.maximizer`) and Section 6.3 Sorted Rank CDF -/

section TwoStepAlgorithm

/-- Complement identity relating canonical `ProbabilityTheory.empiricalCdfOfFintype` and
`ProbabilityTheory.empiricalTpr`: `empiricalCdfOfFintype s τ = 1 - empiricalTpr s τ`. -/
theorem empiricalCdfOfFintype_eq_one_sub_empiricalTpr {n : ℕ} [NeZero n] (s : Fin n → ℝ) (τ : ℝ) :
    empiricalCdfOfFintype s τ = 1 - empiricalTpr s τ := by
  rw [empiricalCdfOfFintype_apply, empiricalTpr_def, Fintype.card_fin]
  have hsum_le : (∑ i : Fin n, (Set.Iic τ).indicator (1 : ℝ → ℝ) (s i)) =
      ((Finset.univ.filter fun i : Fin n ↦ s i ≤ τ).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : s i ≤ τ <;> simp [hi]
  have hpart : (Finset.univ.filter fun i : Fin n ↦ s i ≤ τ).card +
      (Finset.univ.filter fun i : Fin n ↦ τ < s i).card = n := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ s i ≤ τ)
        (Finset.univ.filter fun i : Fin n ↦ τ < s i) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
    have hunion : (Finset.univ.filter fun i : Fin n ↦ s i ≤ τ) ∪
        (Finset.univ.filter fun i : Fin n ↦ τ < s i) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (le_or_gt (s i) τ)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpartR : ((Finset.univ.filter fun i : Fin n ↦ s i ≤ τ).card : ℝ) +
      ((Finset.univ.filter fun i : Fin n ↦ τ < s i).card : ℝ) = n := by exact_mod_cast hpart
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hsum_le]; field_simp [hn0]; linarith

/-- **Section 6.3 sorted-rank empirical CDF formula (`neurips_2022.tex` line 963)**:
for strictly increasing sorted scores `s : Fin n → ℝ`,
`empiricalCdfOfFintype s (s k) = ((k : ℝ) + 1) / (n : ℝ)`. -/
theorem empiricalCdfOfFintype_strictMono_fin {n : ℕ} [NeZero n] {s : Fin n → ℝ} (hs : StrictMono s)
    (k : Fin n) : empiricalCdfOfFintype s (s k) = ((k : ℝ) + 1) / (n : ℝ) := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hsum : (∑ j : Fin n, (Set.Iic (s k)).indicator (1 : ℝ → ℝ) (s j)) =
      ((Finset.univ.filter fun j : Fin n ↦ j ≤ k).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, hs.le_iff_le]
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j ≤ k).card = k.1 + 1 := by
    calc (Finset.univ.filter fun j : Fin n ↦ j ≤ k).card
        = (Finset.range (k.1 + 1)).card := by
          refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
          · intro m hm
            rw [Finset.mem_range, Nat.lt_succ_iff] at hm
            refine ⟨⟨m, hm.trans_lt k.2⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
            exact hm
      _ = k.1 + 1 := Finset.card_range _
  rw [hsum, hcard, inv_mul_eq_div]
  push_cast; rfl

section WeightedEmpiricalSolver

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weighted empirical arc-length loss used in Algorithm 1 Step 2 (`\label{eq.auc.maximizer}`). -/
noncomputable def weightedEmpiricalArcLoss {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) (v : H) : ℝ :=
  -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, wPos i * Real.sin ⟪v, φ (xPos i)⟫_ℝ) -
    ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, wNeg j * Real.cos ⟪v, φ (xNeg j)⟫_ℝ)

/-- Unfolding identity for `weightedEmpiricalArcLoss`. -/
theorem weightedEmpiricalArcLoss_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) :
    weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg = fun v ↦
      -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, wPos i * Real.sin ⟪v, φ (xPos i)⟫_ℝ) -
        ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, wNeg j * Real.cos ⟪v, φ (xNeg j)⟫_ℝ) := rfl

@[simp, grind =]
theorem weightedEmpiricalArcLoss_apply {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) (v : H) :
    weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg v =
      -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, wPos i * Real.sin ⟪v, φ (xPos i)⟫_ℝ) -
        ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, wNeg j * Real.cos ⟪v, φ (xNeg j)⟫_ℝ) := rfl

/-- When all weights equal `1`, `weightedEmpiricalArcLoss` reduces to `empiricalArcLoss`. -/
theorem weightedEmpiricalArcLoss_ones {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) :
    weightedEmpiricalArcLoss φ xPos xNeg (fun _ ↦ 1) (fun _ ↦ 1) v =
      empiricalArcLoss φ xPos xNeg v := by
  simp [weightedEmpiricalArcLoss_apply, empiricalArcLoss_apply]

/-- Regularized weighted empirical objective `weightedEmpiricalArcLoss + (lam / 2) * ‖v‖ ^ 2`. -/
noncomputable def weightedRegArcObj {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) (lam : ℝ) (v : H) : ℝ :=
  weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg v + (lam / 2) * ‖v‖ ^ 2

@[simp, grind =]
theorem weightedRegArcObj_apply {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) (lam : ℝ) (v : H) :
    weightedRegArcObj φ xPos xNeg wPos wNeg lam v =
      weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg v + (lam / 2) * ‖v‖ ^ 2 := rfl

private lemma convexOn_weighted_sum {ι : Type*} {s : Set H} (hs : Convex ℝ s) (u : Finset ι)
    {f : ι → H → ℝ} (hf : ∀ i ∈ u, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun v ↦ ∑ i ∈ u, f i v) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_comp_inner_weighted {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) g)
    {x : 𝒳} (hx : ∀ v ∈ arcFeasibleSet φ xPos xNeg, ⟪v, φ x⟫_ℝ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    ConvexOn ℝ (arcFeasibleSet φ xPos xNeg) (fun v ↦ g ⟪v, φ x⟫_ℝ) := by
  let L : H →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪v, φ x⟫_ℝ
      map_add' := fun u v ↦ inner_add_left u v (φ x)
      map_smul' := fun r v ↦ by simp [inner_smul_left] }
  exact (hg.comp_linearMap L).subset (fun v hv ↦ hx v hv) (convex_arcFeasibleSet φ xPos xNeg)

/-- Whenever `0 ≤ wPos i` and `0 ≤ wNeg j`, `weightedEmpiricalArcLoss` is convex on
`arcFeasibleSet`. -/
theorem convexOn_weightedEmpiricalArcLoss_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {wPos : Fin nPos → ℝ} {wNeg : Fin nNeg → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ j, 0 ≤ wNeg j) :
    ConvexOn ℝ (arcFeasibleSet φ xPos xNeg) (weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg) := by
  have hsin_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) (fun t ↦ -Real.sin t) :=
    (_root_.strictConcaveOn_sin_Icc.concaveOn.neg).subset
      (Set.Icc_subset_Icc_right (half_le_self Real.pi_pos.le)) (convex_Icc _ _)
  have hcos_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) (fun t ↦ -Real.cos t) :=
    (_root_.strictConcaveOn_cos_Icc.concaveOn.neg).subset
      (Set.Icc_subset_Icc_left (neg_nonpos.mpr Real.pi_div_two_pos.le)) (convex_Icc _ _)
  have hsum_pos := (convexOn_weighted_sum (convex_arcFeasibleSet φ xPos xNeg) Finset.univ fun i _ ↦
    (convexOn_comp_inner_weighted φ xPos xNeg hsin_conv fun v hv ↦ hv.1 i).smul (hwPos i)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg nPos))
  have hsum_neg := (convexOn_weighted_sum (convex_arcFeasibleSet φ xPos xNeg) Finset.univ fun j _ ↦
    (convexOn_comp_inner_weighted φ xPos xNeg hcos_conv fun v hv ↦ hv.2 j).smul (hwNeg j)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg nNeg))
  have heq : (fun v ↦ (nPos : ℝ)⁻¹ • ∑ i : Fin nPos, wPos i • (-Real.sin ⟪v, φ (xPos i)⟫_ℝ)) +
      (fun v ↦ (nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, wNeg j • (-Real.cos ⟪v, φ (xNeg j)⟫_ℝ)) =
      weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg := by
    ext v; simp [Finset.sum_neg_distrib, weightedEmpiricalArcLoss_apply]; ring
  exact heq ▸ hsum_pos.add hsum_neg

/-- `weightedRegArcObj` is `lam`-strongly convex on `arcFeasibleSet` for nonnegative weights. -/
theorem strongConvexOn_weightedRegArcObj_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {wPos : Fin nPos → ℝ} {wNeg : Fin nNeg → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ j, 0 ≤ wNeg j) (lam : ℝ) :
    StrongConvexOn (arcFeasibleSet φ xPos xNeg) lam
      (weightedRegArcObj φ xPos xNeg wPos wNeg lam) := by
  rw [strongConvexOn_iff_convex]
  convert convexOn_weightedEmpiricalArcLoss_arcFeasibleSet φ xPos xNeg hwPos hwNeg using 2 with v
  simp [weightedRegArcObj_apply]

/-- For `0 < lam` and nonnegative weights, `weightedRegArcObj` is strictly convex on
`arcFeasibleSet`. -/
theorem strictConvexOn_weightedRegArcObj_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {wPos : Fin nPos → ℝ} {wNeg : Fin nNeg → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ j, 0 ≤ wNeg j) {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ (arcFeasibleSet φ xPos xNeg)
      (weightedRegArcObj φ xPos xNeg wPos wNeg lam) :=
  (strongConvexOn_weightedRegArcObj_arcFeasibleSet φ xPos xNeg hwPos hwNeg lam).strictConvexOn hlam

private lemma abs_weightedEmpiricalArcLoss_le {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) (v : H) :
    |weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg v| ≤
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos, |wPos i| + (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, |wNeg j| := by
  rw [weightedEmpiricalArcLoss_apply, sub_eq_add_neg]
  have h1 : |-((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, wPos i * Real.sin ⟪v, φ (xPos i)⟫_ℝ)| ≤
      (nPos : ℝ)⁻¹ * ∑ i : Fin nPos, |wPos i| := by
    rw [abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : |-(nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, wNeg j * Real.cos ⟪v, φ (xNeg j)⟫_ℝ| ≤
      (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, |wNeg j| := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  exact (abs_add_le _ _).trans (add_le_add h1 (by simpa only [neg_mul] using h2))

private lemma starProjection_weighted_mem {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) (v : H)
    (hv : v ∈ arcFeasibleSet φ xPos xNeg) :
    let S := Submodule.span ℝ (Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j)))
    have : FiniteDimensional ℝ S :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
    have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
    S.starProjection v ∈ arcFeasibleSet φ xPos xNeg ∧
      weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg (S.starProjection v) =
        weightedEmpiricalArcLoss φ xPos xNeg wPos wNeg v := by
  intro S _ _
  have hpos (i : Fin nPos) : ⟪S.starProjection v, φ (xPos i)⟫_ℝ = ⟪v, φ (xPos i)⟫_ℝ := by
    have h := S.starProjection_inner_eq_zero v _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    rw [inner_sub_left, sub_eq_zero] at h; exact h.symm
  have hneg (j : Fin nNeg) : ⟪S.starProjection v, φ (xNeg j)⟫_ℝ = ⟪v, φ (xNeg j)⟫_ℝ := by
    have h := S.starProjection_inner_eq_zero v _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    rw [inner_sub_left, sub_eq_zero] at h; exact h.symm
  exact ⟨⟨fun i ↦ hpos i ▸ hv.1 i, fun j ↦ hneg j ▸ hv.2 j⟩,
    by simp only [weightedEmpiricalArcLoss_apply, hpos, hneg]⟩

/-- **Existence and uniqueness of the weighted empirical RKHS estimator**: for `0 < lam` and
nonnegative weights, `weightedRegArcObj` admits a unique minimizer on `arcFeasibleSet`. -/
theorem existsUnique_isMinOn_weightedRegArcObj {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {wPos : Fin nPos → ℝ} {wNeg : Fin nNeg → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ j, 0 ≤ wNeg j) {lam : ℝ} (hlam : 0 < lam) :
    ∃! v : H, v ∈ arcFeasibleSet φ xPos xNeg ∧
      IsMinOn (weightedRegArcObj φ xPos xNeg wPos wNeg lam) (arcFeasibleSet φ xPos xNeg) v := by
  let S : Submodule ℝ H :=
    Submodule.span ℝ (Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j)))
  have hfin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hcomp : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let C : ℝ := (nPos : ℝ)⁻¹ * ∑ i : Fin nPos, |wPos i| + (nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, |wNeg j|
  let R : ℝ := Real.sqrt (4 * C / lam)
  let K : Set S := {w : S | (w : H) ∈ arcFeasibleSet φ xPos xNeg ∧ ‖w‖ ≤ R}
  have hK_closed : IsClosed K := by
    have hball : {w : S | ‖w‖ ≤ R} = Metric.closedBall (0 : S) R := by
      ext w; simp [Metric.mem_closedBall, dist_zero_right]
    exact ((closed_arcFeasibleSet φ xPos xNeg).preimage continuous_subtype_val).inter
      (hball ▸ @Metric.isClosed_closedBall S _ 0 R)
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : S) R).of_isClosed_subset hK_closed
    fun w hw ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2
  have h0_K : (0 : S) ∈ K :=
    ⟨zero_mem_arcFeasibleSet φ xPos xNeg, by dsimp [R]; rw [norm_zero]; exact Real.sqrt_nonneg _⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0_K⟩
    (by simp only [Function.comp_def, weightedRegArcObj_apply, weightedEmpiricalArcLoss_apply]
        fun_prop :
      Continuous (weightedRegArcObj φ xPos xNeg wPos wNeg lam ∘ Subtype.val : S → ℝ)).continuousOn
  have h0_le_C : weightedRegArcObj φ xPos xNeg wPos wNeg lam (0 : H) ≤ C := by
    rw [weightedRegArcObj_apply, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact (le_abs_self _).trans (abs_weightedEmpiricalArcLoss_le φ xPos xNeg wPos wNeg 0)
  have hmin : IsMinOn (weightedRegArcObj φ xPos xNeg wPos wNeg lam)
      (arcFeasibleSet φ xPos xNeg) (w₀ : H) := by
    intro v hv
    have hv₀_le : weightedRegArcObj φ xPos xNeg wPos wNeg lam (w₀ : H) ≤ C :=
      (hw₀_min h0_K).trans h0_le_C
    by_cases hleC : weightedRegArcObj φ xPos xNeg wPos wNeg lam v ≤ C
    · obtain ⟨hvS_feas, hvS_loss⟩ :=
        starProjection_weighted_mem φ xPos xNeg wPos wNeg v hv
      have hvS_le : weightedRegArcObj φ xPos xNeg wPos wNeg lam (S.starProjection v) ≤
          weightedRegArcObj φ xPos xNeg wPos wNeg lam v := by
        rw [weightedRegArcObj_apply, weightedRegArcObj_apply, hvS_loss]
        have hnorm := S.norm_starProjection_apply_le v; gcongr
      have hvS_norm : ‖(⟨S.starProjection v, S.starProjection_apply_mem v⟩ : S)‖ ≤ R := by
        have hlow := neg_le_of_abs_le
          (abs_weightedEmpiricalArcLoss_le φ xPos xNeg wPos wNeg (S.starProjection v))
        have hreg := hvS_le.trans hleC; rw [weightedRegArcObj_apply] at hreg
        have hsq' : ‖S.starProjection v‖ ^ 2 ≤ 4 * C / lam := le_of_mul_le_mul_left
          (by calc (lam / 2) * ‖S.starProjection v‖ ^ 2 ≤ 2 * C := by linarith
            _ = (lam / 2) * (4 * C / lam) := by field_simp [hlam.ne']; ring) (half_pos hlam)
        simpa [R, AddSubgroupClass.coe_norm, Real.sqrt_sq (norm_nonneg _)] using
          Real.sqrt_le_sqrt hsq'
      exact (hw₀_min ⟨hvS_feas, hvS_norm⟩).trans hvS_le
    · push Not at hleC; exact hv₀_le.trans hleC.le
  have hsc : StrictConvexOn ℝ (arcFeasibleSet φ xPos xNeg)
      (weightedRegArcObj φ xPos xNeg wPos wNeg lam) :=
    strictConvexOn_weightedRegArcObj_arcFeasibleSet φ xPos xNeg hwPos hwNeg hlam
  exact ⟨(w₀ : H), ⟨hw₀_mem.1, hmin⟩, fun y ⟨hy, hminy⟩ ↦
    hsc.eq_of_isMinOn hminy hmin hy hw₀_mem.1⟩

/-- Unique weighted empirical RKHS estimator minimizing `weightedRegArcObj` on `arcFeasibleSet`
(defaulting to `0` if `lam ≤ 0` or any weight is negative). -/
noncomputable def weightedEmpiricalArcEstimator {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) (lam : ℝ) : H :=
  if h : (∀ i, 0 ≤ wPos i) ∧ (∀ j, 0 ≤ wNeg j) ∧ 0 < lam then
    (existsUnique_isMinOn_weightedRegArcObj φ xPos xNeg h.1 h.2.1 h.2.2).exists.choose else 0

/-- Unfolding identity for `weightedEmpiricalArcEstimator`. -/
theorem weightedEmpiricalArcEstimator_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (wPos : Fin nPos → ℝ) (wNeg : Fin nNeg → ℝ) (lam : ℝ) :
    weightedEmpiricalArcEstimator φ xPos xNeg wPos wNeg lam =
      if h : (∀ i, 0 ≤ wPos i) ∧ (∀ j, 0 ≤ wNeg j) ∧ 0 < lam then
        (existsUnique_isMinOn_weightedRegArcObj φ xPos xNeg h.1 h.2.1 h.2.2).exists.choose
      else 0 := rfl

/-- Characterization of `weightedEmpiricalArcEstimator` for nonnegative weights and `0 < lam`. -/
theorem weightedEmpiricalArcEstimator_spec {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {wPos : Fin nPos → ℝ} {wNeg : Fin nNeg → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ j, 0 ≤ wNeg j) {lam : ℝ} (hlam : 0 < lam) :
    weightedEmpiricalArcEstimator φ xPos xNeg wPos wNeg lam ∈ arcFeasibleSet φ xPos xNeg ∧
      IsMinOn (weightedRegArcObj φ xPos xNeg wPos wNeg lam) (arcFeasibleSet φ xPos xNeg)
        (weightedEmpiricalArcEstimator φ xPos xNeg wPos wNeg lam) := by
  rw [weightedEmpiricalArcEstimator_def]; split_ifs with h
  · exact (existsUnique_isMinOn_weightedRegArcObj φ xPos xNeg hwPos hwNeg hlam).exists.choose_spec
  · exact absurd ⟨hwPos, hwNeg, hlam⟩ h

/-- Representer property for `weightedEmpiricalArcEstimator`. -/
theorem weightedEmpiricalArcEstimator_mem_sampleSubspace {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {wPos : Fin nPos → ℝ} {wNeg : Fin nNeg → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ j, 0 ≤ wNeg j) {lam : ℝ} (hlam : 0 < lam) :
    weightedEmpiricalArcEstimator φ xPos xNeg wPos wNeg lam ∈
      Submodule.span ℝ (Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j))) := by
  let S : Submodule ℝ H :=
    Submodule.span ℝ (Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j)))
  have hfin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hcomp : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  set vhat := weightedEmpiricalArcEstimator φ xPos xNeg wPos wNeg lam
  have hspec := weightedEmpiricalArcEstimator_spec φ xPos xNeg hwPos hwNeg hlam
  by_contra hnot
  obtain ⟨hvS_feas, hvS_loss⟩ := starProjection_weighted_mem φ xPos xNeg wPos wNeg vhat hspec.1
  have hnorm_lt : ‖S.starProjection vhat‖ < ‖vhat‖ := lt_of_le_of_ne
    (S.norm_starProjection_apply_le vhat) fun heq ↦
      hnot ((S.mem_iff_norm_starProjection vhat).mpr heq)
  have hobj_lt : weightedRegArcObj φ xPos xNeg wPos wNeg lam (S.starProjection vhat) <
      weightedRegArcObj φ xPos xNeg wPos wNeg lam vhat := by
    rw [weightedRegArcObj_apply, weightedRegArcObj_apply, hvS_loss]
    linarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero)
      (half_pos hlam)]
  exact hobj_lt.not_ge (hspec.2 hvS_feas)

/-- Representer specialization for `weightedEmpiricalArcEstimator` in `RKHS ℝ H 𝒳 ℝ`. -/
theorem weightedEmpiricalArcEstimator_kerFun_mem_sampleSubspace [CompleteSpace H] [RKHS ℝ H 𝒳 ℝ]
    {nPos nNeg : ℕ} (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {wPos : Fin nPos → ℝ}
    {wNeg : Fin nNeg → ℝ} (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ j, 0 ≤ wNeg j)
    {lam : ℝ} (hlam : 0 < lam) :
    weightedEmpiricalArcEstimator (fun x ↦ RKHS.kerFun H x 1) xPos xNeg wPos wNeg lam ∈
      RKHS.sampleSubspace H (Sum.elim xPos xNeg) := by
  let φ : 𝒳 → H := fun x ↦ RKHS.kerFun H x 1
  have heq : Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j)) =
      Set.range (fun k ↦ RKHS.kerFun H (Sum.elim xPos xNeg k) 1) := by
    ext y; simp only [φ, Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  change weightedEmpiricalArcEstimator φ xPos xNeg wPos wNeg lam ∈
    RKHS.sampleSubspace H (Sum.elim xPos xNeg)
  rw [RKHS.sampleSubspace_def, ← heq]
  exact weightedEmpiricalArcEstimator_mem_sampleSubspace φ xPos xNeg hwPos hwNeg hlam

/-- Algorithm 1 Step 1 score `t̂(x) = ⟪v̂, φ x⟫` from `empiricalArcEstimator`. -/
noncomputable def twoStepStep1Score {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (lam₁ : ℝ) (x : 𝒳) : ℝ :=
  ⟪empiricalArcEstimator φ xPos xNeg lam₁, φ x⟫_ℝ

/-- Unfolding identity for `twoStepStep1Score`. -/
theorem twoStepStep1Score_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (lam₁ : ℝ) :
    twoStepStep1Score φ xPos xNeg lam₁ =
      fun x ↦ ⟪empiricalArcEstimator φ xPos xNeg lam₁, φ x⟫_ℝ := rfl

@[simp, grind =]
theorem twoStepStep1Score_apply {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (lam₁ : ℝ) (x : 𝒳) :
    twoStepStep1Score φ xPos xNeg lam₁ x =
      ⟪empiricalArcEstimator φ xPos xNeg lam₁, φ x⟫_ℝ := rfl

/-- Algorithm 1 Step 1 weight function
`ŵ(τ) = sin (τ + π / 4) * |F̂₊(τ) - F̂₋(τ)|`. -/
noncomputable def twoStepSampleWeight {nPos nNeg : ℕ} [NeZero nPos] [NeZero nNeg]
    (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (lam₁ : ℝ) (τ : ℝ) : ℝ :=
  let tHat := twoStepStep1Score φ xPos xNeg lam₁
  aucWeight (empiricalCdfOfFintype (tHat ∘ xPos)) (empiricalCdfOfFintype (tHat ∘ xNeg)) τ

/-- Unfolding identity for `twoStepSampleWeight`. -/
theorem twoStepSampleWeight_def {nPos nNeg : ℕ} [NeZero nPos] [NeZero nNeg]
    (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (lam₁ : ℝ) :
    twoStepSampleWeight φ xPos xNeg lam₁ =
      let tHat := twoStepStep1Score φ xPos xNeg lam₁
      aucWeight (empiricalCdfOfFintype (tHat ∘ xPos)) (empiricalCdfOfFintype (tHat ∘ xNeg)) := rfl

/-- **Algorithm 1 (`\label{alg:lowerbound}`, `\label{eq.auc.maximizer}`)**: two-step weighted RKHS
estimator `v̂̂` solving the weighted empirical objective (13) using Step-1 weights. -/
noncomputable def twoStepAucEstimator {nPos nNeg : ℕ} [NeZero nPos] [NeZero nNeg]
    (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (lam₁ lam₂ : ℝ) : H :=
  let tHat := twoStepStep1Score φ xPos xNeg lam₁
  let wHat := twoStepSampleWeight φ xPos xNeg lam₁
  weightedEmpiricalArcEstimator φ xPos xNeg (wHat ∘ tHat ∘ xPos) (wHat ∘ tHat ∘ xNeg) lam₂

/-- Unfolding identity for `twoStepAucEstimator`. -/
theorem twoStepAucEstimator_def {nPos nNeg : ℕ} [NeZero nPos] [NeZero nNeg]
    (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (lam₁ lam₂ : ℝ) :
    twoStepAucEstimator φ xPos xNeg lam₁ lam₂ =
      let tHat := twoStepStep1Score φ xPos xNeg lam₁
      let wHat := twoStepSampleWeight φ xPos xNeg lam₁
      weightedEmpiricalArcEstimator φ xPos xNeg
        (wHat ∘ tHat ∘ xPos) (wHat ∘ tHat ∘ xNeg) lam₂ := rfl

/-- For `0 < lam₁`, all Step-1 weights evaluated on `xPos` and `xNeg` are nonnegative because
`empiricalArcEstimator ∈ arcFeasibleSet`. -/
theorem twoStepSampleWeight_nonneg {nPos nNeg : ℕ} [NeZero nPos] [NeZero nNeg]
    (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) :
    (∀ i, 0 ≤ twoStepSampleWeight φ xPos xNeg lam₁ (twoStepStep1Score φ xPos xNeg lam₁ (xPos i))) ∧
      (∀ j, 0 ≤ twoStepSampleWeight φ xPos xNeg lam₁
        (twoStepStep1Score φ xPos xNeg lam₁ (xNeg j))) := by
  have hmem := empiricalArcEstimator_mem φ xPos xNeg hlam₁
  exact ⟨fun i ↦ aucWeight_nonneg (hmem.1 i), fun j ↦ aucWeight_nonneg (hmem.2 j)⟩

/-- Optimality and feasibility of Algorithm 1's two-step estimator `twoStepAucEstimator`. -/
theorem twoStepAucEstimator_spec {nPos nNeg : ℕ} [NeZero nPos] [NeZero nNeg]
    (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    let tHat := twoStepStep1Score φ xPos xNeg lam₁
    let wHat := twoStepSampleWeight φ xPos xNeg lam₁
    let vHat2 := twoStepAucEstimator φ xPos xNeg lam₁ lam₂
    vHat2 ∈ arcFeasibleSet φ xPos xNeg ∧
      IsMinOn (weightedRegArcObj φ xPos xNeg (wHat ∘ tHat ∘ xPos) (wHat ∘ tHat ∘ xNeg) lam₂)
        (arcFeasibleSet φ xPos xNeg) vHat2 := by
  have hw := twoStepSampleWeight_nonneg φ xPos xNeg hlam₁
  exact weightedEmpiricalArcEstimator_spec φ xPos xNeg hw.1 hw.2 hlam₂

/-- RKHS representer property for Algorithm 1's two-step estimator `twoStepAucEstimator`. -/
theorem twoStepAucEstimator_kerFun_mem_sampleSubspace [CompleteSpace H] [RKHS ℝ H 𝒳 ℝ]
    {nPos nNeg : ℕ} [NeZero nPos] [NeZero nNeg] (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    twoStepAucEstimator (fun x ↦ RKHS.kerFun H x 1) xPos xNeg lam₁ lam₂ ∈
      RKHS.sampleSubspace H (Sum.elim xPos xNeg) := by
  have hw := twoStepSampleWeight_nonneg (fun x ↦ RKHS.kerFun H x 1) xPos xNeg hlam₁
  exact weightedEmpiricalArcEstimator_kerFun_mem_sampleSubspace xPos xNeg hw.1 hw.2 hlam₂

end WeightedEmpiricalSolver

end TwoStepAlgorithm

/-! ### Concrete Algorithm 1 witness -/

section TwoStepWitness

/-- **Algorithm 1 witness on `EuclideanSpace ℝ (Fin 2)` over `Bool`**:
`twoStepAucEstimator` on `boolTwoFeature` with `xPos = ![true]`, `xNeg = ![false]`,
`lam₁ = 1`, `lam₂ = 1` produces nonnegative Step-1 weights and a unique feasible Step-2
minimizer. -/
theorem twoStepAucEstimator_boolTwo_witness :
    let xPos : Fin 1 → Bool := ![true]
    let xNeg : Fin 1 → Bool := ![false]
    let tHat := twoStepStep1Score boolTwoFeature xPos xNeg 1
    let wHat := twoStepSampleWeight boolTwoFeature xPos xNeg 1
    let vHat2 := twoStepAucEstimator boolTwoFeature xPos xNeg 1 1
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (0 ≤ wHat (tHat true) ∧ 0 ≤ wHat (tHat false)) ∧
      vHat2 ∈ arcFeasibleSet boolTwoFeature xPos xNeg ∧
      IsMinOn (weightedRegArcObj boolTwoFeature xPos xNeg (wHat ∘ tHat ∘ xPos)
        (wHat ∘ tHat ∘ xNeg) 1) (arcFeasibleSet boolTwoFeature xPos xNeg) vHat2 := by
  let xPos : Fin 1 → Bool := ![true]
  let xNeg : Fin 1 → Bool := ![false]
  have hw := twoStepSampleWeight_nonneg boolTwoFeature xPos xNeg zero_lt_one
  have hspec := twoStepAucEstimator_spec boolTwoFeature xPos xNeg zero_lt_one zero_lt_one
  exact ⟨inferInstance, ⟨hw.1 0, hw.2 0⟩, hspec.1, hspec.2⟩

end TwoStepWitness

end Papers.arxiv_2110_09651
