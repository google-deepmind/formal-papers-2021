module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A novel second-order
   nonstandard finite difference method for solving one-dimensional autonomous dynamical
   systems", arXiv:2105.15196, https://arxiv.org/abs/2105.15196, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106654. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Sign Decompositions of Right-Hand Side Functions on the Nonnegative Half-Line

This module formalizes the sign-cone and right-hand side representation results on the closed
nonnegative half-line $\mathbb{R}^+ = [0, \infty)$ for one-dimensional autonomous dynamical systems
from Subsection 3.1 of Manh Tuan Hoang, *A novel second-order nonstandard finite difference method
for solving one-dimensional autonomous dynamical systems*
(`TuanHM_ver2.tex`, `arXiv:2105.15196v3`).

Given a right-hand side function $f : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$, we formalize:
1. The nonnegative and nonpositive function cones `Papers.«arxiv-2105.15196».nonnegCone`
   ($\mathcal{F}^+$) and `Papers.«arxiv-2105.15196».nonposCone` ($\mathcal{F}^-$), the uniform
   lower-bound class `Papers.«arxiv-2105.15196».lowerBoundSet` ($\mathcal{B}^L$), and the eventual
   constant-sign class `Papers.«arxiv-2105.15196».eventuallyConstSignSet`, together with the
   intermediate-value theorem showing that any continuous function on $[0, \infty)$ with finitely
   many zeros has strict constant sign above some positive threshold.
2. The additive $C^k$ sign decomposition $f(y) = f^+(y) + f^-(y)$ for $k \ge 1$ when $f$ has
   finitely many zeros on $[0, \infty)$
   (`Papers.«arxiv-2105.15196».exists_contDiffOn_add_sign_decomp`), along with the explicit shift
   constructions using any $g \in \mathcal{B}^M \cap C^k([0, \infty))$.
3. The $C^1$ Hadamard quotient factorization $f(y) = f(0) + y r(y)$ on $[0, \infty)$ for any
   $f \in C^2([0, \infty))$
   (`Papers.«arxiv-2105.15196».exists_contDiffOn_one_eq_apply_zero_add_mul`), the
   multiplicative-negative representation predicate `Papers.«arxiv-2105.15196».IsPosMulNegDecomp`
   ($f(y) = f^+(y) + y f^-(y)$ with $f^+, f^- \in C^1([0, \infty))$, $f^+ \in \mathcal{F}^+$,
   $f^- \in \mathcal{F}^-$), necessity of $f(0) \ge 0$, and existence for every
   $f \in C^2([0, \infty))$ with finitely many zeros and $f(0) \ge 0$
   (`Papers.«arxiv-2105.15196».exists_pos_mul_neg_decomp`).
4. Explicit multiplicative-negative decompositions for $y - y^2$, $e^y - 1$, and $\sin y$,
   demonstrating non-uniqueness on $[0, \infty)$ and showing via the infinitely many zeros of
   $\sin y$ on $[0, \infty)$ that finiteness of zeros is sufficient rather than necessary.

## Main declarations

* `Papers.«arxiv-2105.15196».nonnegCone`, `Papers.«arxiv-2105.15196».nonposCone`,
  `Papers.«arxiv-2105.15196».lowerBoundSet`, `Papers.«arxiv-2105.15196».eventuallyConstSignSet`
* `Papers.«arxiv-2105.15196».exists_strict_sign_atTop_of_continuousOn_finite_zeros`,
  `Papers.«arxiv-2105.15196».mem_eventuallyConstSignSet_of_continuousOn_finite_zeros`
* `Papers.«arxiv-2105.15196».contDiffOn_add_sign_decomp_of_pos_gt`,
  `Papers.«arxiv-2105.15196».contDiffOn_add_sign_decomp_of_neg_gt`,
  `Papers.«arxiv-2105.15196».exists_contDiffOn_add_sign_decomp`
* `Papers.«arxiv-2105.15196».IsPosMulNegDecomp`,
  `Papers.«arxiv-2105.15196».apply_zero_nonneg_of_isPosMulNegDecomp`,
  `Papers.«arxiv-2105.15196».not_exists_isPosMulNegDecomp_of_apply_zero_neg`
* `Papers.«arxiv-2105.15196».exists_contDiffOn_one_eq_apply_zero_add_mul`,
  `Papers.«arxiv-2105.15196».contDiffOn_one_dslope_Ici_zero`,
  `Papers.«arxiv-2105.15196».exists_pos_mul_neg_decomp`,
  `Papers.«arxiv-2105.15196».exists_contDiffOn_one_pos_mul_neg_decomp`
* `Papers.«arxiv-2105.15196».isPosMulNegDecomp_logistic_std`,
  `Papers.«arxiv-2105.15196».isPosMulNegDecomp_logistic_quad`,
  `Papers.«arxiv-2105.15196».isPosMulNegDecomp_logistic_exp`,
  `Papers.«arxiv-2105.15196».exists_ne_isPosMulNegDecomp_logistic`,
  `Papers.«arxiv-2105.15196».isPosMulNegDecomp_exp_sub_one_linear`,
  `Papers.«arxiv-2105.15196».isPosMulNegDecomp_exp_sub_one_quad`,
  `Papers.«arxiv-2105.15196».isPosMulNegDecomp_sin_linear`,
  `Papers.«arxiv-2105.15196».isPosMulNegDecomp_sin_exp`,
  `Papers.«arxiv-2105.15196».infinite_zeros_sin_Ici_zero`,
  `Papers.«arxiv-2105.15196».finite_zeros_two_add_sin_and_infinite_level_set`

## Source correspondence

* `TuanHM_ver2.tex`, Section 3 (`\label{sec3}`), Subsection 3.1
  (lines 145–286):
  - Function classes $\mathcal{F}^+$, $\mathcal{F}^-$, $\mathcal{B}^L$ and nonemptiness witnesses
    (lines 148–155, 219): `Papers.«arxiv-2105.15196».nonnegCone`,
    `Papers.«arxiv-2105.15196».nonposCone`, `Papers.«arxiv-2105.15196».lowerBoundSet`,
    `Papers.«arxiv-2105.15196».const_mem_lowerBoundSet`,
    `Papers.«arxiv-2105.15196».sq_add_mem_lowerBoundSet`,
    `Papers.«arxiv-2105.15196».mul_exp_mem_lowerBoundSet`,
    `Papers.«arxiv-2105.15196».nonempty_lowerBoundSet_inter_contDiffOn`,
    `Papers.«arxiv-2105.15196».eventuallyConstSignSet`,
    `Papers.«arxiv-2105.15196».exists_strict_sign_atTop_of_continuousOn_finite_zeros`,
    `Papers.«arxiv-2105.15196».mem_eventuallyConstSignSet_of_continuousOn_finite_zeros`.
  - Lemma 2 (`\label{Lemma1}`, lines 157–197) and Remark 1 (`\label{remark1a}`, lines 201–220):
    `Papers.«arxiv-2105.15196».contDiffOn_add_sign_decomp_of_pos_gt`,
    `Papers.«arxiv-2105.15196».contDiffOn_add_sign_decomp_of_neg_gt`,
    `Papers.«arxiv-2105.15196».exists_contDiffOn_add_sign_decomp`.
  - Theorem 1 (`\label{theorem1}`, `\label{eq:01}`, lines 224–267) and Remark 3 (lines 284–286):
    `Papers.«arxiv-2105.15196».IsPosMulNegDecomp`,
    `Papers.«arxiv-2105.15196».apply_zero_nonneg_of_isPosMulNegDecomp`,
    `Papers.«arxiv-2105.15196».not_exists_isPosMulNegDecomp_of_apply_zero_neg`,
    `Papers.«arxiv-2105.15196».exists_contDiffOn_one_eq_apply_zero_add_mul`,
    `Papers.«arxiv-2105.15196».contDiffOn_one_dslope_Ici_zero`,
    `Papers.«arxiv-2105.15196».exists_pos_mul_neg_decomp`,
    `Papers.«arxiv-2105.15196».exists_contDiffOn_one_pos_mul_neg_decomp`.
  - Remark 2 (lines 270–282): `Papers.«arxiv-2105.15196».isPosMulNegDecomp_logistic_std`,
    `Papers.«arxiv-2105.15196».isPosMulNegDecomp_logistic_quad`,
    `Papers.«arxiv-2105.15196».isPosMulNegDecomp_logistic_exp`,
    `Papers.«arxiv-2105.15196».exists_ne_isPosMulNegDecomp_logistic`,
    `Papers.«arxiv-2105.15196».isPosMulNegDecomp_exp_sub_one_linear`,
    `Papers.«arxiv-2105.15196».isPosMulNegDecomp_exp_sub_one_quad`,
    `Papers.«arxiv-2105.15196».isPosMulNegDecomp_sin_linear`,
    `Papers.«arxiv-2105.15196».isPosMulNegDecomp_sin_exp`,
    `Papers.«arxiv-2105.15196».infinite_zeros_sin_Ici_zero`.

## Source discrepancies

* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 258–266), Step 2 of the proof of
  `\label{theorem1}` for $f(0) > 0$ sets $g(y) = f(y) - f(0)$ and applies Step 1 to $g$. Because
  Step 1 invokes `\label{Lemma1}`, which assumes finitely many zeros on $\mathbb{R}^+$, that
  intermediate step does not apply verbatim when $f(y) = f(0)$ has infinitely many solutions even
  though $f$ itself has finitely many zeros (for instance $f(y) = 2 + \sin y$, formalized in
  `Papers.«arxiv-2105.15196».finite_zeros_two_add_sin_and_infinite_level_set`). The statement of
  `\label{theorem1}` itself holds without modification and is proved in
  `Papers.«arxiv-2105.15196».exists_pos_mul_neg_decomp` directly from the Hadamard factorization
  $f(y) = f(0) + y r(y)$ and compact-interval bounds on $r$.
* Minor typographical slips in display formulas on line 152 (`for each M \ge 0` in the definition
  of $\mathcal{B}^L$, clarified on line 155 as `for any L \ge 0`) and lines 193–195
  (`f(y) - f(y)` for `f(y) - g(y)` and `f^-(y) \ge 0` for `f^-(y) \le 0`) do not affect any
  statement.
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open MeasureTheory Set
open scoped ContDiff Topology unitInterval

/-! ### 1. Function Cones, Uniform Lower-Bound Sets, and Eventual Constant Sign -/

/-- The convex cone of real-valued functions that are nonnegative at every point of `[0, ∞)`. -/
def nonnegCone : Set (ℝ → ℝ) :=
  {g | ∀ y ∈ Set.Ici 0, 0 ≤ g y}

theorem nonnegCone_def : nonnegCone = {g | ∀ y ∈ Set.Ici 0, 0 ≤ g y} := rfl

@[simp, grind =]
theorem mem_nonnegCone_iff {g : ℝ → ℝ} :
    g ∈ nonnegCone ↔ ∀ y ∈ Set.Ici 0, 0 ≤ g y := Iff.rfl

/-- The zero function belongs to `nonnegCone`. -/
theorem zero_mem_nonnegCone : (0 : ℝ → ℝ) ∈ nonnegCone :=
  fun _ _ ↦ le_rfl

/-- Any nonnegative constant function belongs to `nonnegCone`. -/
theorem const_mem_nonnegCone {c : ℝ} (hc : 0 ≤ c) : (fun _ ↦ c) ∈ nonnegCone :=
  fun _ _ ↦ hc

/-- The identity function belongs to `nonnegCone`. -/
theorem id_mem_nonnegCone : (fun y : ℝ ↦ y) ∈ nonnegCone :=
  fun _ hy ↦ hy

/-- `nonnegCone` is closed under pointwise addition. -/
theorem add_mem_nonnegCone {g₁ g₂ : ℝ → ℝ}
    (hg₁ : g₁ ∈ nonnegCone) (hg₂ : g₂ ∈ nonnegCone) :
    g₁ + g₂ ∈ nonnegCone :=
  fun y hy ↦ add_nonneg (hg₁ y hy) (hg₂ y hy)

/-- `nonnegCone` is closed under scaling by nonnegative real numbers. -/
theorem smul_mem_nonnegCone {c : ℝ} (hc : 0 ≤ c) {g : ℝ → ℝ} (hg : g ∈ nonnegCone) :
    c • g ∈ nonnegCone :=
  fun y hy ↦ mul_nonneg hc (hg y hy)

/-- `nonnegCone` is closed under pointwise multiplication. -/
theorem mul_mem_nonnegCone {g₁ g₂ : ℝ → ℝ}
    (hg₁ : g₁ ∈ nonnegCone) (hg₂ : g₂ ∈ nonnegCone) :
    g₁ * g₂ ∈ nonnegCone :=
  fun y hy ↦ mul_nonneg (hg₁ y hy) (hg₂ y hy)

/-- The convex cone of real-valued functions that are nonpositive at every point of `[0, ∞)`. -/
def nonposCone : Set (ℝ → ℝ) :=
  {g | ∀ y ∈ Set.Ici 0, g y ≤ 0}

theorem nonposCone_def : nonposCone = {g | ∀ y ∈ Set.Ici 0, g y ≤ 0} := rfl

@[simp, grind =]
theorem mem_nonposCone_iff {g : ℝ → ℝ} :
    g ∈ nonposCone ↔ ∀ y ∈ Set.Ici 0, g y ≤ 0 := Iff.rfl

/-- The zero function belongs to `nonposCone`. -/
theorem zero_mem_nonposCone : (0 : ℝ → ℝ) ∈ nonposCone :=
  fun _ _ ↦ le_rfl

/-- Any nonpositive constant function belongs to `nonposCone`. -/
theorem const_mem_nonposCone {c : ℝ} (hc : c ≤ 0) : (fun _ ↦ c) ∈ nonposCone :=
  fun _ _ ↦ hc

/-- `nonposCone` is closed under pointwise addition. -/
theorem add_mem_nonposCone {g₁ g₂ : ℝ → ℝ}
    (hg₁ : g₁ ∈ nonposCone) (hg₂ : g₂ ∈ nonposCone) :
    g₁ + g₂ ∈ nonposCone :=
  fun y hy ↦ add_nonpos (hg₁ y hy) (hg₂ y hy)

/-- `nonposCone` is closed under scaling by nonnegative real numbers. -/
theorem smul_mem_nonposCone {c : ℝ} (hc : 0 ≤ c) {g : ℝ → ℝ} (hg : g ∈ nonposCone) :
    c • g ∈ nonposCone :=
  fun y hy ↦ mul_nonpos_of_nonneg_of_nonpos hc (hg y hy)

/-- Pointwise negation swaps `nonposCone` and `nonnegCone`. -/
theorem neg_mem_nonposCone_iff {g : ℝ → ℝ} :
    -g ∈ nonposCone ↔ g ∈ nonnegCone := by
  simp [Pi.neg_apply]

/-- Pointwise negation swaps `nonnegCone` and `nonposCone`. -/
theorem neg_mem_nonnegCone_iff {g : ℝ → ℝ} :
    -g ∈ nonnegCone ↔ g ∈ nonposCone := by
  simp [Pi.neg_apply]

/-- The set of real-valued functions bounded below by `L` at every point of `[0, ∞)`. -/
def lowerBoundSet (L : ℝ) : Set (ℝ → ℝ) :=
  {g | ∀ y ∈ Set.Ici 0, L ≤ g y}

theorem lowerBoundSet_def (L : ℝ) :
    lowerBoundSet L = {g | ∀ y ∈ Set.Ici 0, L ≤ g y} := rfl

@[simp, grind =]
theorem mem_lowerBoundSet_iff {L : ℝ} {g : ℝ → ℝ} :
    g ∈ lowerBoundSet L ↔ ∀ y ∈ Set.Ici 0, L ≤ g y := Iff.rfl

/-- At `L = 0`, `lowerBoundSet 0` coincides with `nonnegCone`. -/
theorem lowerBoundSet_zero_eq_nonnegCone : lowerBoundSet 0 = nonnegCone := rfl

/-- The constant function `y ↦ L` belongs to `lowerBoundSet L`. -/
theorem const_mem_lowerBoundSet (L : ℝ) : (fun _ ↦ L) ∈ lowerBoundSet L :=
  fun _ _ ↦ le_rfl

/-- The quadratic shift `y ↦ y ^ 2 + L` belongs to `lowerBoundSet L`. -/
theorem sq_add_mem_lowerBoundSet (L : ℝ) : (fun y ↦ y ^ 2 + L) ∈ lowerBoundSet L :=
  fun y _ ↦ le_add_of_nonneg_left (sq_nonneg y)

/-- For `0 ≤ L`, the scaled exponential `y ↦ L * Real.exp y` belongs to `lowerBoundSet L`. -/
theorem mul_exp_mem_lowerBoundSet {L : ℝ} (hL : 0 ≤ L) :
    (fun y ↦ L * Real.exp y) ∈ lowerBoundSet L :=
  fun y (hy : 0 ≤ y) ↦ le_mul_of_one_le_right hL (Real.one_le_exp hy)

/-- For every `L : ℝ` and `k : ℕ`, there exists a `C^k` function on `[0, ∞)` bounded below by
`L`. -/
theorem nonempty_lowerBoundSet_inter_contDiffOn (L : ℝ) (k : ℕ) :
    (lowerBoundSet L ∩ {g | ContDiffOn ℝ k g (Set.Ici 0)}).Nonempty :=
  ⟨fun _ ↦ L, const_mem_lowerBoundSet L, contDiffOn_const⟩

/-- The set of real-valued functions that maintain a constant weak sign strictly above some
positive threshold `M > 0`. -/
def eventuallyConstSignSet : Set (ℝ → ℝ) :=
  {g | ∃ M > 0, (∀ y > M, 0 ≤ g y) ∨ (∀ y > M, g y ≤ 0)}

theorem eventuallyConstSignSet_def :
    eventuallyConstSignSet = {g | ∃ M > 0, (∀ y > M, 0 ≤ g y) ∨ (∀ y > M, g y ≤ 0)} := rfl

@[simp, grind =]
theorem mem_eventuallyConstSignSet_iff {g : ℝ → ℝ} :
    g ∈ eventuallyConstSignSet ↔ ∃ M > 0, (∀ y > M, 0 ≤ g y) ∨ (∀ y > M, g y ≤ 0) := Iff.rfl

/-- Every function in `nonnegCone` belongs to `eventuallyConstSignSet`. -/
theorem nonnegCone_subset_eventuallyConstSignSet :
    nonnegCone ⊆ eventuallyConstSignSet :=
  fun _ hg ↦ ⟨1, zero_lt_one, Or.inl fun y hy ↦ hg y (zero_le_one.trans hy.le)⟩

/-- Every function in `nonposCone` belongs to `eventuallyConstSignSet`. -/
theorem nonposCone_subset_eventuallyConstSignSet :
    nonposCone ⊆ eventuallyConstSignSet :=
  fun _ hg ↦ ⟨1, zero_lt_one, Or.inr fun y hy ↦ hg y (zero_le_one.trans hy.le)⟩

/-- Any function continuous on `[0, ∞)` with only finitely many zeros on `[0, ∞)` is either
strictly positive above some threshold `M > 0` or strictly negative above some threshold
`M > 0`. -/
theorem exists_strict_sign_atTop_of_continuousOn_finite_zeros {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hfin : {y ∈ Set.Ici 0 | f y = 0}.Finite) :
    ∃ M > 0, (∀ y > M, 0 < f y) ∨ (∀ y > M, f y < 0) := by
  classical
  let s : Finset ℝ := insert 1 hfin.toFinset
  let M : ℝ := s.max' (Finset.insert_nonempty 1 hfin.toFinset)
  have h1M : 1 ≤ M := Finset.le_max' s 1 (Finset.mem_insert_self 1 hfin.toFinset)
  have hM_pos : 0 < M := zero_lt_one.trans_le h1M
  have h_no_zero : ∀ y > M, f y ≠ 0 := by
    intro y hy hfy
    have hy0 : y ∈ Set.Ici (0 : ℝ) := hM_pos.le.trans hy.le
    have hmem : y ∈ s := Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨hy0, hfy⟩)
    exact hy.not_ge (Finset.le_max' s y hmem)
  have hcont_Ioi : ContinuousOn f (Set.Ioi M) :=
    hf.mono fun y (hy : M < y) ↦ hM_pos.le.trans hy.le
  have hy₀ : M + 1 ∈ Set.Ioi M := by
    simp only [Set.mem_Ioi]
    linarith
  refine ⟨M, hM_pos, ?_⟩
  rcases lt_or_gt_of_ne (h_no_zero (M + 1) hy₀) with hneg | hpos
  · refine Or.inr fun y hy ↦ ?_
    rcases lt_or_gt_of_ne (h_no_zero y hy) with hy_neg | hy_pos
    · exact hy_neg
    · obtain ⟨z, hz, hfz⟩ := isPreconnected_Ioi.intermediate_value hy₀ hy hcont_Ioi
        ⟨hneg.le, hy_pos.le⟩
      exact absurd hfz (h_no_zero z hz)
  · refine Or.inl fun y hy ↦ ?_
    rcases lt_or_gt_of_ne (h_no_zero y hy) with hy_neg | hy_pos
    · obtain ⟨z, hz, hfz⟩ := isPreconnected_Ioi.intermediate_value hy hy₀ hcont_Ioi
        ⟨hy_neg.le, hpos.le⟩
      exact absurd hfz (h_no_zero z hz)
    · exact hy_pos

/-- Every function continuous on `[0, ∞)` with only finitely many zeros on `[0, ∞)` belongs to
`eventuallyConstSignSet`. -/
theorem mem_eventuallyConstSignSet_of_continuousOn_finite_zeros {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hfin : {y ∈ Set.Ici 0 | f y = 0}.Finite) :
    f ∈ eventuallyConstSignSet := by
  obtain ⟨M, hM, hpos | hneg⟩ := exists_strict_sign_atTop_of_continuousOn_finite_zeros hf hfin
  · exact ⟨M, hM, Or.inl fun y hy ↦ (hpos y hy).le⟩
  · exact ⟨M, hM, Or.inr fun y hy ↦ (hneg y hy).le⟩

/-! ### 2. Additive $C^k$ Sign Decomposition on $[0, \infty)$ -/

/-- If `f` is `C^k` on `[0, ∞)`, strictly positive above `M ≥ 0`, and bounded below by `-B` on
`[0, M]`, then for any `C^k` function `g ∈ lowerBoundSet B` with `0 ≤ B`, the pair `(f + g, -g)`
gives a `C^k` additive decomposition of `f` into `nonnegCone` and `nonposCone`. -/
theorem contDiffOn_add_sign_decomp_of_pos_gt {k : ℕ} {f g : ℝ → ℝ} {M B : ℝ}
    (hf : ContDiffOn ℝ k f (Set.Ici 0)) (hg : ContDiffOn ℝ k g (Set.Ici 0))
    (hB0 : 0 ≤ B) (hgB : g ∈ lowerBoundSet B)
    (hlow : ∀ y ∈ Set.Icc 0 M, -B ≤ f y) (hpos : ∀ y > M, 0 < f y) :
    ContDiffOn ℝ k (f + g) (Set.Ici 0) ∧ ContDiffOn ℝ k (-g) (Set.Ici 0) ∧
      f + g ∈ nonnegCone ∧ -g ∈ nonposCone ∧
      ∀ y ∈ Set.Ici 0, f y = (f + g) y + (-g) y := by
  refine ⟨hf.add hg, hg.neg, ?_, ?_, fun y _ ↦ by simp⟩
  · intro y hy
    have hgy : B ≤ g y := hgB y hy
    rcases le_or_gt y M with hyM | hyM
    · have hfy : -B ≤ f y := hlow y ⟨hy, hyM⟩
      simp only [Pi.add_apply]
      linarith
    · have hfy : 0 < f y := hpos y hyM
      simp only [Pi.add_apply]
      linarith
  · rw [neg_mem_nonposCone_iff]
    exact fun y hy ↦ hB0.trans (hgB y hy)

/-- If `f` is `C^k` on `[0, ∞)`, strictly negative above `M ≥ 0`, and bounded above by `B` on
`[0, M]`, then for any `C^k` function `g ∈ lowerBoundSet B` with `0 ≤ B`, the pair `(g, f - g)`
gives a `C^k` additive decomposition of `f` into `nonnegCone` and `nonposCone`. -/
theorem contDiffOn_add_sign_decomp_of_neg_gt {k : ℕ} {f g : ℝ → ℝ} {M B : ℝ}
    (hf : ContDiffOn ℝ k f (Set.Ici 0)) (hg : ContDiffOn ℝ k g (Set.Ici 0))
    (hB0 : 0 ≤ B) (hgB : g ∈ lowerBoundSet B)
    (hhigh : ∀ y ∈ Set.Icc 0 M, f y ≤ B) (hneg : ∀ y > M, f y < 0) :
    ContDiffOn ℝ k g (Set.Ici 0) ∧ ContDiffOn ℝ k (f - g) (Set.Ici 0) ∧
      g ∈ nonnegCone ∧ f - g ∈ nonposCone ∧
      ∀ y ∈ Set.Ici 0, f y = g y + (f - g) y := by
  refine ⟨hg, hf.sub hg, fun y hy ↦ hB0.trans (hgB y hy), ?_, fun y _ ↦ by simp⟩
  intro y hy
  have hgy : B ≤ g y := hgB y hy
  rcases le_or_gt y M with hyM | hyM
  · have hfy : f y ≤ B := hhigh y ⟨hy, hyM⟩
    simp only [Pi.sub_apply]
    linarith
  · have hfy : f y < 0 := hneg y hyM
    simp only [Pi.sub_apply]
    linarith

/-- Every `C^k` function (`1 ≤ k`) on `[0, ∞)` with only finitely many zeros on `[0, ∞)` admits a
`C^k` additive decomposition `f(y) = fPos(y) + fNeg(y)` on `[0, ∞)` with `fPos ∈ nonnegCone` and
`fNeg ∈ nonposCone`. -/
theorem exists_contDiffOn_add_sign_decomp {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Ici 0)) (hfin : {y ∈ Set.Ici 0 | f y = 0}.Finite) :
    ∃ fPos fNeg : ℝ → ℝ,
      ContDiffOn ℝ k fPos (Set.Ici 0) ∧ ContDiffOn ℝ k fNeg (Set.Ici 0) ∧
      fPos ∈ nonnegCone ∧ fNeg ∈ nonposCone ∧
      ∀ y ∈ Set.Ici 0, f y = fPos y + fNeg y := by
  have hk_ne : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hcont : ContinuousOn f (Set.Ici 0) := (hf.differentiableOn hk_ne).continuousOn
  obtain ⟨M, hM, hsign⟩ := exists_strict_sign_atTop_of_continuousOn_finite_zeros hcont hfin
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono (Set.Icc_subset_Ici_self : Set.Icc 0 M ⊆ Set.Ici 0))
  let B : ℝ := max C 0
  have hB0 : 0 ≤ B := le_max_right C 0
  have habs : ∀ y ∈ Set.Icc 0 M, |f y| ≤ B := fun y hy ↦
    (Real.norm_eq_abs (f y) ▸ hC y hy).trans (le_max_left C 0)
  rcases hsign with hpos | hneg
  · exact ⟨f + fun _ ↦ B, -(fun _ ↦ B),
      contDiffOn_add_sign_decomp_of_pos_gt hf contDiffOn_const hB0 (const_mem_lowerBoundSet B)
        (fun y hy ↦ neg_le_of_abs_le (habs y hy)) hpos⟩
  · exact ⟨fun _ ↦ B, f - fun _ ↦ B,
      contDiffOn_add_sign_decomp_of_neg_gt hf contDiffOn_const hB0 (const_mem_lowerBoundSet B)
        (fun y hy ↦ le_of_abs_le (habs y hy)) hneg⟩

/-! ### 3. Hadamard Quotient Lemma and Multiplicative-Negative Representation on $[0, \infty)$ -/

/-- A `C¹` multiplicative-negative representation of `f` on `[0, ∞)` decomposes `f` as
`f(y) = fPos(y) + y * fNeg(y)` for all `y ∈ [0, ∞)` with `fPos, fNeg` continuously differentiable
on `[0, ∞)`, `fPos ∈ nonnegCone`, and `fNeg ∈ nonposCone`. -/
def IsPosMulNegDecomp (f fPos fNeg : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 fPos (Set.Ici 0) ∧ ContDiffOn ℝ 1 fNeg (Set.Ici 0) ∧
  fPos ∈ nonnegCone ∧ fNeg ∈ nonposCone ∧
  ∀ y ∈ Set.Ici 0, f y = fPos y + y * fNeg y

theorem isPosMulNegDecomp_def (f fPos fNeg : ℝ → ℝ) :
    IsPosMulNegDecomp f fPos fNeg =
      (ContDiffOn ℝ 1 fPos (Set.Ici 0) ∧ ContDiffOn ℝ 1 fNeg (Set.Ici 0) ∧
      fPos ∈ nonnegCone ∧ fNeg ∈ nonposCone ∧
      ∀ y ∈ Set.Ici 0, f y = fPos y + y * fNeg y) := rfl

@[simp, grind =]
theorem isPosMulNegDecomp_iff {f fPos fNeg : ℝ → ℝ} :
    IsPosMulNegDecomp f fPos fNeg ↔
      ContDiffOn ℝ 1 fPos (Set.Ici 0) ∧ ContDiffOn ℝ 1 fNeg (Set.Ici 0) ∧
      fPos ∈ nonnegCone ∧ fNeg ∈ nonposCone ∧
      ∀ y ∈ Set.Ici 0, f y = fPos y + y * fNeg y := Iff.rfl

/-- Projection to `C¹` regularity of the nonnegative part on `[0, ∞)`. -/
theorem IsPosMulNegDecomp.contDiffOn_pos {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) :
    ContDiffOn ℝ 1 fPos (Set.Ici 0) :=
  h.1

/-- Projection to `C¹` regularity of the nonpositive factor on `[0, ∞)`. -/
theorem IsPosMulNegDecomp.contDiffOn_neg {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) :
    ContDiffOn ℝ 1 fNeg (Set.Ici 0) :=
  h.2.1

/-- Projection to membership of `fPos` in `nonnegCone`. -/
theorem IsPosMulNegDecomp.pos_mem_nonnegCone {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) :
    fPos ∈ nonnegCone :=
  h.2.2.1

/-- Projection to membership of `fNeg` in `nonposCone`. -/
theorem IsPosMulNegDecomp.neg_mem_nonposCone {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) :
    fNeg ∈ nonposCone :=
  h.2.2.2.1

/-- Pointwise identity `f y = fPos y + y * fNeg y` on `[0, ∞)`. -/
theorem IsPosMulNegDecomp.eq_add_mul {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) {y : ℝ} (hy : y ∈ Set.Ici 0) :
    f y = fPos y + y * fNeg y :=
  h.2.2.2.2 y hy

/-- Nonnegativity of `fPos y` for `y ∈ [0, ∞)`. -/
theorem IsPosMulNegDecomp.pos_nonneg {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) {y : ℝ} (hy : y ∈ Set.Ici 0) :
    0 ≤ fPos y :=
  h.pos_mem_nonnegCone y hy

/-- Nonpositivity of `fNeg y` for `y ∈ [0, ∞)`. -/
theorem IsPosMulNegDecomp.neg_nonpos {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) {y : ℝ} (hy : y ∈ Set.Ici 0) :
    fNeg y ≤ 0 :=
  h.neg_mem_nonposCone y hy

/-- Any function admitting an `IsPosMulNegDecomp` representation is itself `C¹` on `[0, ∞)`. -/
theorem IsPosMulNegDecomp.contDiffOn {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) :
    ContDiffOn ℝ 1 f (Set.Ici 0) :=
  (h.contDiffOn_pos.add (contDiffOn_id.mul h.contDiffOn_neg)).congr fun _ hy ↦ h.eq_add_mul hy

/-- Any function admitting an `IsPosMulNegDecomp` representation satisfies `0 ≤ f 0`. -/
theorem apply_zero_nonneg_of_isPosMulNegDecomp {f fPos fNeg : ℝ → ℝ}
    (h : IsPosMulNegDecomp f fPos fNeg) :
    0 ≤ f 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  rw [h.eq_add_mul h0, zero_mul, add_zero]
  exact h.pos_nonneg h0

/-- No function with `f 0 < 0` admits an `IsPosMulNegDecomp` representation on `[0, ∞)`. -/
theorem not_exists_isPosMulNegDecomp_of_apply_zero_neg {f : ℝ → ℝ} (hf0 : f 0 < 0) :
    ¬ ∃ fPos fNeg, IsPosMulNegDecomp f fPos fNeg := by
  rintro ⟨fPos, fNeg, h⟩
  linarith [apply_zero_nonneg_of_isPosMulNegDecomp h]

/-- Hadamard quotient lemma on `[0, ∞)`: every `C²` function `f` on `[0, ∞)` factors as
`f(y) = f(0) + y * r(y)` on `[0, ∞)` for a `C¹` function `r` on `[0, ∞)` with
`r(0) = derivWithin f (Set.Ici 0) 0`. -/
private lemma exists_contDiffOn_one_eq_apply_zero_add_mul_aux {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) :
    ∃ r : ℝ → ℝ, ContDiffOn ℝ 1 r (Set.Ici 0) ∧
      r 0 = derivWithin f (Set.Ici 0) 0 ∧
      ∀ y ∈ Set.Ici 0, f y = f 0 + y * r y := by
  let f' : ℝ → ℝ := derivWithin f (Set.Ici 0)
  have hf' : ContDiffOn ℝ 1 f' (Set.Ici 0) :=
    hf.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
  let r : ℝ → ℝ := fun y ↦ ∫ t : I, f' (y * (t : ℝ))
  have hr_smul : ContDiffOn ℝ (1 : ℕ∞) (fun y : ℝ ↦ ∫ t : I, (1 : ℝ) • f' (y * (t : ℝ)))
      (Set.Ici 0) := by
    refine Convex.contDiffOn_integral_smul_of_contDiffOn
      (F := fun p : ℝ × ℝ ↦ f' (p.1 * p.2))
      (W := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (integrable_const (1 : ℝ)) continuous_subtype_val (convex_Ici 0) (uniqueDiffOn_Ici 0)
      ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0))
      (hf'.comp (contDiff_fst.mul contDiff_snd).contDiffOn fun p hp ↦ mul_nonneg hp.1 hp.2)
      fun x hx t ↦ ⟨hx, t.2.1⟩
  have hr : ContDiffOn ℝ 1 r (Set.Ici 0) :=
    (hr_smul.of_le (by norm_num)).congr fun _ _ ↦ by simp [r]
  have hr0 : r 0 = f' 0 := by
    simp [r]
  refine ⟨r, hr, hr0, fun y hy ↦ ?_⟩
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp
  · have h_unit : r y = ∫ t in (0 : ℝ)..1, f' (y * t) :=
      (TauCeti.intervalIntegral_eq_integral_unitInterval fun t ↦ f' (y * t)).symm
    have hcont_g : ContinuousOn (fun t : ℝ ↦ f (y * t)) (Set.Icc 0 1) :=
      hf.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun t ht ↦ mul_nonneg hy_pos.le ht.1
    have hcont_g' : ContinuousOn (fun t : ℝ ↦ y * f' (y * t)) (Set.Icc 0 1) :=
      continuousOn_const.mul <|
        hf'.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
          fun t ht ↦ mul_nonneg hy_pos.le ht.1
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (y * s)) (y * f' (y * t)) t := by
      intro t ht
      have hyt_pos : 0 < y * t := mul_pos hy_pos ht.1
      have hdiff_within : DifferentiableWithinAt ℝ f (Set.Ici 0) (y * t) :=
        hf.differentiableOn (by norm_num) (y * t) hyt_pos.le
      have hf_at : HasDerivAt f (f' (y * t)) (y * t) :=
        hdiff_within.hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hyt_pos)
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (y * s)) (f' (y * t) * (y * 1)) t :=
        hf_at.comp t ((hasDerivAt_id' t).const_mul y)
      rwa [mul_one, mul_comm] at hcomp
    have hftc : ∫ t in (0 : ℝ)..1, y * f' (y * t) = f (y * 1) - f (y * 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_g hderiv
        (hcont_g'.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_const_mul, mul_one, mul_zero, ← h_unit] at hftc
    linarith

/-- Every twice continuously differentiable function `f` on `[0, ∞)` factors as
`f(y) = f(0) + y * r(y)` on `[0, ∞)` for some continuously differentiable function `r` on
`[0, ∞)`. -/
theorem exists_contDiffOn_one_eq_apply_zero_add_mul {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) :
    ∃ r : ℝ → ℝ, ContDiffOn ℝ 1 r (Set.Ici 0) ∧
      ∀ y ∈ Set.Ici 0, f y = f 0 + y * r y := by
  obtain ⟨r, hr, -, hfr⟩ := exists_contDiffOn_one_eq_apply_zero_add_mul_aux hf
  exact ⟨r, hr, hfr⟩

/-- For every `C²` function `f` on `[0, ∞)`, the divided-difference quotient extending
`(f y - f 0) / y` by `derivWithin f (Set.Ici 0) 0` at `y = 0` is `C¹` on `[0, ∞)`. -/
theorem contDiffOn_one_dslope_Ici_zero {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) :
    ContDiffOn ℝ 1
      (fun y ↦ if y = 0 then derivWithin f (Set.Ici 0) 0 else (f y - f 0) / y) (Set.Ici 0) := by
  obtain ⟨r, hr, hr0, hfr⟩ := exists_contDiffOn_one_eq_apply_zero_add_mul_aux hf
  refine hr.congr fun y hy ↦ ?_
  by_cases hy0 : y = 0
  · simp [hy0, hr0]
  · simp only [ite_eq_right hy0]
    have hsub : f y - f 0 = y * r y := by linarith [hfr y hy]
    rw [hsub, mul_div_cancel_left₀ _ hy0]

/-- Every twice continuously differentiable function `f` on `[0, ∞)` with finitely many zeros on
`[0, ∞)` and `0 ≤ f 0` admits a `C¹` multiplicative-negative representation
`IsPosMulNegDecomp f fPos fNeg`. -/
theorem exists_pos_mul_neg_decomp {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hfin : {y ∈ Set.Ici 0 | f y = 0}.Finite)
    (hf0 : 0 ≤ f 0) :
    ∃ fPos fNeg : ℝ → ℝ, IsPosMulNegDecomp f fPos fNeg := by
  obtain ⟨r, hr, hfr⟩ := exists_contDiffOn_one_eq_apply_zero_add_mul hf
  obtain ⟨M, hM, hsign⟩ :=
    exists_strict_sign_atTop_of_continuousOn_finite_zeros hf.continuousOn hfin
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hr.continuousOn.mono (Set.Icc_subset_Ici_self : Set.Icc 0 M ⊆ Set.Ici 0))
  let K : ℝ := max C 0
  have hK0 : 0 ≤ K := le_max_right C 0
  have hr_abs : ∀ y ∈ Set.Icc 0 M, |r y| ≤ K := fun y hy ↦
    (Real.norm_eq_abs (r y) ▸ hC y hy).trans (le_max_left C 0)
  rcases hsign with hpos | hneg
  · refine ⟨fun y ↦ f y + K * y, fun _ ↦ -K,
      (hf.of_le (by norm_num)).add (contDiffOn_const.mul contDiffOn_id),
      contDiffOn_const, ?_, const_mem_nonposCone (neg_nonpos.mpr hK0),
      fun y _ ↦ by ring⟩
    intro y (hy : 0 ≤ y)
    dsimp only
    rcases le_or_gt y M with hyM | hyM
    · have hrK : 0 ≤ r y + K := by linarith [neg_le_of_abs_le (hr_abs y ⟨hy, hyM⟩)]
      have hrewrite : f y + K * y = f 0 + y * (r y + K) := by
        rw [hfr y hy]
        ring
      rw [hrewrite]
      exact add_nonneg hf0 (mul_nonneg hy hrK)
    · exact add_nonneg (hpos y hyM).le (mul_nonneg hK0 hy)
  · refine ⟨fun y ↦ f 0 + K * y, fun y ↦ r y - K,
      contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id),
      hr.sub contDiffOn_const,
      fun y (hy : 0 ≤ y) ↦ add_nonneg hf0 (mul_nonneg hK0 hy),
      ?_, fun y hy ↦ by linear_combination hfr y hy⟩
    intro y (hy : 0 ≤ y)
    rcases le_or_gt y M with hyM | hyM
    · linarith [le_of_abs_le (hr_abs y ⟨hy, hyM⟩)]
    · have hy_pos : 0 < y := hM.trans hyM
      have hfy_neg : f 0 + y * r y < 0 := hfr y hy ▸ hneg y hyM
      have hyr_neg : y * r y < 0 := by linarith
      have hr_neg : r y < 0 := by
        by_contra h_not
        push Not at h_not
        linarith [mul_nonneg hy_pos.le h_not]
      linarith

/-- Unbundled form of `exists_pos_mul_neg_decomp`: every `C²` function `f` on `[0, ∞)` with
finitely many zeros on `[0, ∞)` and `0 ≤ f 0` can be written on `[0, ∞)` as
`f(y) = fPos(y) + y * fNeg(y)` with `fPos, fNeg` continuously differentiable on `[0, ∞)`,
`fPos ∈ nonnegCone`, and `fNeg ∈ nonposCone`. -/
theorem exists_contDiffOn_one_pos_mul_neg_decomp {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hfin : {y ∈ Set.Ici 0 | f y = 0}.Finite)
    (hf0 : 0 ≤ f 0) :
    ∃ fPos fNeg : ℝ → ℝ,
      ContDiffOn ℝ 1 fPos (Set.Ici 0) ∧ ContDiffOn ℝ 1 fNeg (Set.Ici 0) ∧
      fPos ∈ nonnegCone ∧ fNeg ∈ nonposCone ∧
      ∀ y ∈ Set.Ici 0, f y = fPos y + y * fNeg y :=
  exists_pos_mul_neg_decomp hf hfin hf0

/-! ### 4. Concrete Representations, Non-Uniqueness, and Infinite-Zero Counterexamples -/

/-- Standard multiplicative-negative representation `y - y ^ 2 = y + y * (-y)` on `[0, ∞)`. -/
theorem isPosMulNegDecomp_logistic_std :
    IsPosMulNegDecomp (fun y ↦ y - y ^ 2) (fun y ↦ y) (fun y ↦ -y) :=
  ⟨contDiffOn_id, contDiffOn_id.neg, id_mem_nonnegCone,
    neg_mem_nonposCone_iff.mpr id_mem_nonnegCone, fun _ _ ↦ by ring⟩

/-- Quadratic multiplicative-negative representation `y - y ^ 2 = (y + y ^ 2) + y * (-2 * y)` on
`[0, ∞)`. -/
theorem isPosMulNegDecomp_logistic_quad :
    IsPosMulNegDecomp (fun y ↦ y - y ^ 2) (fun y ↦ y + y ^ 2) (fun y ↦ -2 * y) :=
  ⟨contDiffOn_id.add (contDiffOn_id.pow 2), contDiffOn_const.mul contDiffOn_id,
    fun y (hy : 0 ≤ y) ↦ by positivity,
    fun y (hy : 0 ≤ y) ↦ by linarith,
    fun _ _ ↦ by ring⟩

/-- Exponential multiplicative-negative representation
`y - y ^ 2 = (y + y * Real.exp y) + y * (-y - Real.exp y)` on `[0, ∞)`. -/
theorem isPosMulNegDecomp_logistic_exp :
    IsPosMulNegDecomp (fun y ↦ y - y ^ 2)
      (fun y ↦ y + y * Real.exp y) (fun y ↦ -y - Real.exp y) :=
  ⟨contDiffOn_id.add (contDiffOn_id.mul Real.contDiff_exp.contDiffOn),
    contDiffOn_id.neg.sub Real.contDiff_exp.contDiffOn,
    fun y (hy : 0 ≤ y) ↦ by positivity,
    fun y (hy : 0 ≤ y) ↦ by linarith [Real.exp_pos y],
    fun _ _ ↦ by ring⟩

/-- Multiplicative-negative representations are not unique on `[0, ∞)`: `y ↦ y - y ^ 2` admits two
representations whose nonnegative and nonpositive components both disagree on `[0, ∞)`. -/
theorem exists_ne_isPosMulNegDecomp_logistic :
    ∃ fPos₁ fNeg₁ fPos₂ fNeg₂ : ℝ → ℝ,
      IsPosMulNegDecomp (fun y ↦ y - y ^ 2) fPos₁ fNeg₁ ∧
      IsPosMulNegDecomp (fun y ↦ y - y ^ 2) fPos₂ fNeg₂ ∧
      ¬ Set.EqOn fPos₁ fPos₂ (Set.Ici 0) ∧ ¬ Set.EqOn fNeg₁ fNeg₂ (Set.Ici 0) := by
  refine ⟨fun y ↦ y, fun y ↦ -y, fun y ↦ y + y ^ 2, fun y ↦ -2 * y,
    isPosMulNegDecomp_logistic_std, isPosMulNegDecomp_logistic_quad, ?_, ?_⟩
  · intro h
    have h1 := h (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    norm_num at h1
  · intro h
    have h1 := h (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    norm_num at h1

/-- Linear multiplicative-negative representation
`Real.exp y - 1 = (Real.exp y + y - 1) + y * (-1)` on `[0, ∞)`. -/
theorem isPosMulNegDecomp_exp_sub_one_linear :
    IsPosMulNegDecomp (fun y ↦ Real.exp y - 1) (fun y ↦ Real.exp y + y - 1) (fun _ ↦ -1) :=
  ⟨(Real.contDiff_exp.contDiffOn.add contDiffOn_id).sub contDiffOn_const, contDiffOn_const,
    fun y (hy : 0 ≤ y) ↦ by linarith [Real.add_one_le_exp y],
    const_mem_nonposCone (by norm_num),
    fun _ _ ↦ by ring⟩

/-- Quadratic multiplicative-negative representation
`Real.exp y - 1 = (Real.exp y + y ^ 2 - 1) + y * (-y)` on `[0, ∞)`. -/
theorem isPosMulNegDecomp_exp_sub_one_quad :
    IsPosMulNegDecomp (fun y ↦ Real.exp y - 1) (fun y ↦ Real.exp y + y ^ 2 - 1) (fun y ↦ -y) :=
  ⟨(Real.contDiff_exp.contDiffOn.add (contDiffOn_id.pow 2)).sub contDiffOn_const,
    contDiffOn_id.neg,
    fun y (hy : 0 ≤ y) ↦ by nlinarith [Real.add_one_le_exp y, sq_nonneg y],
    neg_mem_nonposCone_iff.mpr id_mem_nonnegCone,
    fun _ _ ↦ by ring⟩

private lemma sin_add_self_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Real.sin y + y := by
  have habs : |Real.sin y| ≤ y := by simpa [abs_of_nonneg hy] using Real.abs_sin_le_abs (x := y)
  linarith [neg_abs_le (Real.sin y)]

/-- Linear multiplicative-negative representation `Real.sin y = (Real.sin y + y) + y * (-1)` on
`[0, ∞)`. -/
theorem isPosMulNegDecomp_sin_linear :
    IsPosMulNegDecomp Real.sin (fun y ↦ Real.sin y + y) (fun _ ↦ -1) :=
  ⟨Real.contDiff_sin.contDiffOn.add contDiffOn_id, contDiffOn_const,
    fun _ hy ↦ sin_add_self_nonneg_of_nonneg hy,
    const_mem_nonposCone (by norm_num),
    fun _ _ ↦ by ring⟩

/-- Exponential multiplicative-negative representation
`Real.sin y = (Real.sin y + y * Real.exp y) + y * (-Real.exp y)` on `[0, ∞)`. -/
theorem isPosMulNegDecomp_sin_exp :
    IsPosMulNegDecomp Real.sin (fun y ↦ Real.sin y + y * Real.exp y) (fun y ↦ -Real.exp y) :=
  ⟨Real.contDiff_sin.contDiffOn.add (contDiffOn_id.mul Real.contDiff_exp.contDiffOn),
    Real.contDiff_exp.contDiffOn.neg,
    fun y (hy : 0 ≤ y) ↦ by
      have hy_le : y ≤ y * Real.exp y := le_mul_of_one_le_right hy (Real.one_le_exp hy)
      linarith [sin_add_self_nonneg_of_nonneg hy],
    fun y _ ↦ neg_nonpos.mpr (Real.exp_pos y).le,
    fun _ _ ↦ by ring⟩

/-- `Real.sin` has infinitely many zeros on `[0, ∞)`, showing that finiteness of the zero set is
sufficient rather than necessary for the existence of an `IsPosMulNegDecomp` representation. -/
theorem infinite_zeros_sin_Ici_zero :
    {y ∈ Set.Ici 0 | Real.sin y = 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℝ) * Real.pi) ?_ ?_
  · intro m n hmn
    exact Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hmn)
  · intro n
    exact ⟨mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le, Real.sin_nat_mul_pi n⟩

/-- The `C²` function `y ↦ 2 + Real.sin y` satisfies `0 < f 0` and has zero set `∅` on `[0, ∞)`,
whereas `y ↦ f y - f 0` has infinitely many zeros on `[0, ∞)`. -/
theorem finite_zeros_two_add_sin_and_infinite_level_set :
    ContDiffOn ℝ 2 (fun y : ℝ ↦ 2 + Real.sin y) (Set.Ici 0) ∧
      0 < (fun y : ℝ ↦ 2 + Real.sin y) 0 ∧
      {y ∈ Set.Ici 0 | (fun z : ℝ ↦ 2 + Real.sin z) y = 0}.Finite ∧
      {y ∈ Set.Ici 0 |
        (fun z : ℝ ↦ 2 + Real.sin z) y - (fun z : ℝ ↦ 2 + Real.sin z) 0 = 0}.Infinite := by
  refine ⟨contDiffOn_const.add Real.contDiff_sin.contDiffOn, by simp, ?_, ?_⟩
  · have hemp : {y ∈ Set.Ici 0 | (fun z : ℝ ↦ 2 + Real.sin z) y = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by linarith [Real.neg_one_le_sin y, hy.2]
    exact hemp ▸ Set.finite_empty
  · simpa [Real.sin_zero] using infinite_zeros_sin_Ici_zero

end Papers.arxiv_2105_15196
