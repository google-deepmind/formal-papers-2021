module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2102_04746.Moments
public import Papers.arxiv_2102_04746.SpeciesModels

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multi-Scale Speciation Framework: Trait Density Regions and Heuristic Splitting

This module formalizes Sections 5.1–5.2 (trait space density regions and heuristic hyperplane
splitting) of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth,
*Modeling the process of speciation using a multi-scale framework including error estimates*
(`arXiv:2102.04746v2`), under standard Lean axioms. The discrete-time coupled micro–macro
PLM–SLM system, compression, and recombination of Section 5.3 are formalized in
`Papers/arxiv-2102.04746/MultiScaleCoupling.lean`.

## Main declarations

* `Papers.«arxiv-2102.04746».traitDensityRegion`,
  `Papers.«arxiv-2102.04746».traitDensityRegion_bounded`, and
  `Papers.«arxiv-2102.04746».covTraitDensityRegion`: hyper-rectangular trait space density regions
  $B_{i,\nu}^k \subseteq \Omega$, 2D diagonal specialization, measurability, and boundedness.
* `Papers.«arxiv-2102.04746».principalCovEigenvector`,
  `Papers.«arxiv-2102.04746».heuristicSubregionNeg`,
  `Papers.«arxiv-2102.04746».heuristicSubregionPos`,
  `Papers.«arxiv-2102.04746».heuristicChildSpecies1`,
  `Papers.«arxiv-2102.04746».heuristicChildSpecies2`,
  `Papers.«arxiv-2102.04746».covHeuristicChildSpecies_abundance_add`, and
  `Papers.«arxiv-2102.04746».exists_covHeuristicChildSpecies_split_witness`: heuristic hyperplane
  splitting of $B_{i,\nu}^k$, abundance conservation across splitting, and a non-trivial positive
  splitting witness.

## Source correspondence

* Section 5.1: trait space density regions $B_{i,\nu}^k$ and Figure 1 (`region.png`).
* Section 5.2 (`\label{fig1:bi}`): heuristic hyperplane splitting and child moment tuples.

## Formalization notes

* In `figures/region.png` (Figure 1a), the axis arrows are labeled $\nu \upsilon_{i,11}^k$ and
  $\nu \upsilon_{i,22}^k$, whereas Section 5.1 prose specifies half-lengths
  $\nu (\lambda_j^k)^{1/2}$.
-/

public section

namespace Papers.arxiv_2102_04746

open Function MeasureTheory Set
open scoped Matrix RealInnerProductSpace

/-! ### Section 5.1: Trait Space Density Regions -/

/-- Hyper-rectangular trait space density region
$B_{i,\nu}^k := \{x \in \mathbb{R}^d \mid \forall j \le d, |\langle x - x_i^k, q_j^k \rangle| \le
\nu \sqrt{\lambda_j^k}\}$ associated with species $i$ at time step $k$, centered at the species
mean trait $x_i^k$, aligned with orthonormal eigenvectors $q_1^k, \dots, q_d^k$ of the
positive-semidefinite trait covariance matrix $\upsilon_i^k$ with eigenvalues
$\lambda_j^k \ge 0$, and width multiplier $\nu \ge 1$. -/
noncomputable def traitDensityRegion {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    (q : Fin d → EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ)
    (_hlam : ∀ j : Fin d, 0 ≤ lam j) (ν : ℕ) (_hν : 0 < ν) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, |⟪x - x_i, q j⟫| ≤ (ν : ℝ) * Real.sqrt (lam j)}

/-- Definitional characterization of membership in `traitDensityRegion`. -/
theorem traitDensityRegion_def {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    (q : Fin d → EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ)
    (hlam : ∀ j : Fin d, 0 ≤ lam j) (ν : ℕ) (hν : 0 < ν) :
    traitDensityRegion x_i q lam hlam ν hν =
      {x | ∀ j : Fin d, |⟪x - x_i, q j⟫| ≤ (ν : ℝ) * Real.sqrt (lam j)} := by rfl

@[simp, grind =]
theorem mem_traitDensityRegion_iff {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    (q : Fin d → EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ)
    (hlam : ∀ j : Fin d, 0 ≤ lam j) (ν : ℕ) (hν : 0 < ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ traitDensityRegion x_i q lam hlam ν hν ↔
      ∀ j : Fin d, |⟪x - x_i, q j⟫| ≤ (ν : ℝ) * Real.sqrt (lam j) := by
  rw [traitDensityRegion_def]; rfl

/-- The species mean trait coordinate $x_i^k$ always belongs to its trait density region
$B_{i,\nu}^k$. -/
theorem center_mem_traitDensityRegion {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    (q : Fin d → EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ)
    (hlam : ∀ j : Fin d, 0 ≤ lam j) (ν : ℕ) (hν : 0 < ν) :
    x_i ∈ traitDensityRegion x_i q lam hlam ν hν := by
  rw [mem_traitDensityRegion_iff]
  intro j
  simp only [sub_self, inner_zero_left, abs_zero]
  exact mul_nonneg (Nat.cast_nonneg ν) (Real.sqrt_nonneg _)

/-- Monotonicity of the trait density region $B_{i,\nu}^k$ with respect to the width multiplier
$\nu$: if $\nu_1 \le \nu_2$, then $B_{i,\nu_1}^k \subseteq B_{i,\nu_2}^k$. -/
theorem traitDensityRegion_mono_nu {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    (q : Fin d → EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ)
    (hlam : ∀ j : Fin d, 0 ≤ lam j) {ν₁ ν₂ : ℕ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν : ν₁ ≤ ν₂) :
    traitDensityRegion x_i q lam hlam ν₁ hν₁ ⊆
      traitDensityRegion x_i q lam hlam ν₂ hν₂ := by
  intro x hx
  rw [mem_traitDensityRegion_iff] at hx ⊢
  intro j
  exact (hx j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hν) (Real.sqrt_nonneg _))

/-- Reflection symmetry of $B_{i,\nu}^k$ about its center $x_i^k$: if $x \in B_{i,\nu}^k$, then
$2 x_i^k - x \in B_{i,\nu}^k$. -/
theorem mem_traitDensityRegion_reflect {d : ℕ} {x_i : EuclideanSpace ℝ (Fin d)}
    {q : Fin d → EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ}
    {hlam : ∀ j : Fin d, 0 ≤ lam j} {ν : ℕ} {hν : 0 < ν}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ traitDensityRegion x_i q lam hlam ν hν) :
    ((2 : ℝ) • x_i - x) ∈ traitDensityRegion x_i q lam hlam ν hν := by
  rw [mem_traitDensityRegion_iff] at hx ⊢
  intro j
  have hsub : (2 : ℝ) • x_i - x - x_i = -(x - x_i) := by
    ext a; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  rw [hsub, inner_neg_left, abs_neg]
  exact hx j

/-- Every trait density region $B_{i,\nu}^k$ is a closed subset of $\mathbb{R}^d$. -/
theorem isClosed_traitDensityRegion {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    (q : Fin d → EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ)
    (hlam : ∀ j : Fin d, 0 ≤ lam j) (ν : ℕ) (hν : 0 < ν) :
    IsClosed (traitDensityRegion x_i q lam hlam ν hν) := by
  have h_eq :
      traitDensityRegion x_i q lam hlam ν hν =
        ⋂ j : Fin d, {x | |⟪x - x_i, q j⟫| ≤ (ν : ℝ) * Real.sqrt (lam j)} := by
    ext x; simp [mem_traitDensityRegion_iff]
  rw [h_eq]
  refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  exact continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const)

/-- Every trait density region $B_{i,\nu}^k$ is Borel measurable. -/
theorem measurableSet_traitDensityRegion {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    (q : Fin d → EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ)
    (hlam : ∀ j : Fin d, 0 ≤ lam j) (ν : ℕ) (hν : 0 < ν) :
    MeasurableSet (traitDensityRegion x_i q lam hlam ν hν) :=
  (isClosed_traitDensityRegion x_i q lam hlam ν hν).measurableSet

/-- Every trait density region $B_{i,\nu}^k$ aligned with an orthonormal frame
$q : \mathrm{Fin}\,d \to \mathbb{R}^d$ is a bounded subset of $\mathbb{R}^d$. -/
theorem traitDensityRegion_bounded {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    (q : Fin d → EuclideanSpace ℝ (Fin d)) (hq : Orthonormal ℝ q) (lam : Fin d → ℝ)
    (hlam : ∀ j : Fin d, 0 ≤ lam j) (ν : ℕ) (hν : 0 < ν) :
    Bornology.IsBounded (traitDensityRegion x_i q lam hlam ν hν) := by
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range q)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_span_eq_card hq.linearIndependent, finrank_euclideanSpace_fin, Fintype.card_fin]
  have htop : Submodule.span ℝ (Set.range q) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrank
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    OrthonormalBasis.mk hq htop.ge
  let R : ℝ := Real.sqrt (∑ j : Fin d, ((ν : ℝ) * Real.sqrt (lam j)) ^ 2)
  refine (Metric.isBounded_closedBall (x := x_i) (r := R)).subset fun x hx ↦ ?_
  rw [mem_traitDensityRegion_iff] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq_norm : ‖x - x_i‖ ^ 2 = ∑ j : Fin d, ⟪x - x_i, q j⟫ ^ 2 := by
    have hb := (b.sum_sq_inner_left (x - x_i)).symm
    simpa [b, OrthonormalBasis.coe_mk] using hb
  have hsq_le : ‖x - x_i‖ ^ 2 ≤ ∑ j : Fin d, ((ν : ℝ) * Real.sqrt (lam j)) ^ 2 := by
    rw [hsq_norm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sq_abs ⟪x - x_i, q j⟫]
    exact sq_le_sq'
      (by linarith [abs_nonneg ⟪x - x_i, q j⟫,
        mul_nonneg (Nat.cast_nonneg ν) (Real.sqrt_nonneg (lam j))])
      (hx j)
  rw [← Real.sqrt_sq (norm_nonneg (x - x_i))]
  exact Real.sqrt_le_sqrt hsq_le

/-- Two-dimensional diagonal specialization of the trait density region: when
$x_i^k = (0, 0)$, the eigenbasis is the canonical coordinate basis $e_1, e_2$, and
$\upsilon_i^k = \mathrm{diag}(\upsilon_{i,11}^k, \upsilon_{i,22}^k)$ with
$\upsilon_{i,11}^k, \upsilon_{i,22}^k \ge 0$, the region $B_{i,\nu}^k$ is the axis-aligned
rectangle $[-\nu\sqrt{\upsilon_{i,11}^k}, \nu\sqrt{\upsilon_{i,11}^k}] \times
[-\nu\sqrt{\upsilon_{i,22}^k}, \nu\sqrt{\upsilon_{i,22}^k}]$. -/
theorem mem_traitDensityRegion_two_diag_iff
    {υ₁₁ υ₂₂ : ℝ} (hυ₁₁ : 0 ≤ υ₁₁) (hυ₂₂ : 0 ≤ υ₂₂)
    (ν : ℕ) (hν : 0 < ν) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ traitDensityRegion 0 (fun j ↦ EuclideanSpace.single j 1) ![υ₁₁, υ₂₂]
        (fun j ↦ by fin_cases j <;> assumption) ν hν ↔
      x 0 ∈ Set.Icc (-(ν : ℝ) * Real.sqrt υ₁₁) ((ν : ℝ) * Real.sqrt υ₁₁) ∧
        x 1 ∈ Set.Icc (-(ν : ℝ) * Real.sqrt υ₂₂) ((ν : ℝ) * Real.sqrt υ₂₂) := by
  rw [mem_traitDensityRegion_iff, Fin.forall_fin_two]
  simp only [sub_zero, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, abs_le, Set.mem_Icc, neg_mul]

/-- Spectral density region $B_{i,\nu}^k$ associated with a species state $N_i$ having positive
semidefinite covariance matrix $\upsilon_i$ via `Matrix.IsHermitian.eigenvectorBasis` and
non-negative `eigenvalues`. -/
noncomputable def covTraitDensityRegion {d : ℕ} (N_i : SpeciesState d)
    (hυ : N_i.covariance.PosSemidef) (ν : ℕ) (hν : 0 < ν) : Set (EuclideanSpace ℝ (Fin d)) :=
  traitDensityRegion N_i.meanTrait (fun j ↦ hυ.isHermitian.eigenvectorBasis j)
    hυ.isHermitian.eigenvalues hυ.eigenvalues_nonneg ν hν

/-- Definitional formula for `covTraitDensityRegion`. -/
theorem covTraitDensityRegion_def {d : ℕ} (N_i : SpeciesState d)
    (hυ : N_i.covariance.PosSemidef) (ν : ℕ) (hν : 0 < ν) :
    covTraitDensityRegion N_i hυ ν hν =
      traitDensityRegion N_i.meanTrait (fun j ↦ hυ.isHermitian.eigenvectorBasis j)
        hυ.isHermitian.eigenvalues hυ.eigenvalues_nonneg ν hν := by rfl

/-- Measurability of the spectral density region `covTraitDensityRegion`. -/
theorem measurableSet_covTraitDensityRegion {d : ℕ} (N_i : SpeciesState d)
    (hυ : N_i.covariance.PosSemidef) (ν : ℕ) (hν : 0 < ν) :
    MeasurableSet (covTraitDensityRegion N_i hυ ν hν) := by
  rw [covTraitDensityRegion_def]
  exact measurableSet_traitDensityRegion _ _ _ _ _ _

/-- Boundedness of the spectral density region `covTraitDensityRegion`. -/
theorem covTraitDensityRegion_bounded {d : ℕ} (N_i : SpeciesState d)
    (hυ : N_i.covariance.PosSemidef) (ν : ℕ) (hν : 0 < ν) :
    Bornology.IsBounded (covTraitDensityRegion N_i hυ ν hν) := by
  rw [covTraitDensityRegion_def]
  exact traitDensityRegion_bounded _ _ hυ.isHermitian.eigenvectorBasis.orthonormal _ _ _ _

/-! ### Section 5.2: Heuristic Splitting Approach -/

/-- Index of the largest eigenvalue in `eigenvalues₀` for symmetric $d \times d$ matrices
($0 < d$). -/
noncomputable def principalEigenIdx {d : ℕ} (hd : 0 < d) : Fin d :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) ⟨0, by simpa using hd⟩

/-- Unit eigenvector corresponding to the largest eigenvalue of a symmetric covariance matrix
$\upsilon_i$ ($0 < d$). -/
noncomputable def principalCovEigenvector {d : ℕ} (hd : 0 < d) (N_i : SpeciesState d)
    (hυ : N_i.covariance.IsSymm) : EuclideanSpace ℝ (Fin d) :=
  (Matrix.isHermitian_iff_isSymm.mpr hυ).eigenvectorBasis (principalEigenIdx hd)

/-- Definitional formula for `principalCovEigenvector`. -/
theorem principalCovEigenvector_def {d : ℕ} (hd : 0 < d) (N_i : SpeciesState d)
    (hυ : N_i.covariance.IsSymm) :
    principalCovEigenvector hd N_i hυ =
      (Matrix.isHermitian_iff_isSymm.mpr hυ).eigenvectorBasis (principalEigenIdx hd) := by rfl

/-- The principal covariance eigenvector has unit norm and is therefore nonzero. -/
theorem principalCovEigenvector_ne_zero {d : ℕ} (hd : 0 < d) (N_i : SpeciesState d)
    (hυ : N_i.covariance.IsSymm) : principalCovEigenvector hd N_i hυ ≠ 0 := by
  rw [principalCovEigenvector_def]
  simpa [norm_ne_zero_iff] using
    (Matrix.isHermitian_iff_isSymm.mpr hυ).eigenvectorBasis.orthonormal.ne_zero
      (principalEigenIdx hd)

/-- Maximality of the eigenvalue at `principalEigenIdx hd`: every eigenvalue of $\upsilon_i$ is
bounded above by the eigenvalue at `principalEigenIdx hd`. -/
theorem cov_eigenvalue_le_principal {d : ℕ} (hd : 0 < d) (N_i : SpeciesState d)
    (hυ : N_i.covariance.IsSymm) (j : Fin d) :
    (Matrix.isHermitian_iff_isSymm.mpr hυ).eigenvalues j ≤
      (Matrix.isHermitian_iff_isSymm.mpr hυ).eigenvalues (principalEigenIdx hd) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hυ
  have h1 : (⟨0, by simpa using hd⟩ : Fin (Fintype.card (Fin d))) ≤
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm j :=
    Fin.mk_le_of_le_val (Nat.zero_le _)
  have h0 := hH.eigenvalues₀_antitone h1
  simpa only [Matrix.IsHermitian.eigenvalues, principalEigenIdx, Equiv.symm_apply_apply] using h0

/-- Negative half-space subregion $B_{i,\nu}^{k,1} := \{x \in B \mid \langle x - x_i^k, q_{\max}
\rangle \le 0\}$ obtained by dividing $B$ along the hyperplane through $x_i^k$ orthogonal to the
principal eigenvector $q_{\max}$ of $\upsilon_i^k$. -/
def heuristicSubregionNeg {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ B | ⟪x - x_i, q_max⟫ ≤ 0}

/-- Positive half-space subregion $B_{i,\nu}^{k,2} := \{x \in B \mid 0 \le \langle x - x_i^k,
q_{\max} \rangle\}$ obtained by dividing $B$ along the hyperplane through $x_i^k$ orthogonal to the
principal eigenvector $q_{\max}$ of $\upsilon_i^k$. -/
def heuristicSubregionPos {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ B | 0 ≤ ⟪x - x_i, q_max⟫}

@[simp, grind =]
theorem mem_heuristicSubregionNeg_iff {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max x : EuclideanSpace ℝ (Fin d)) :
    x ∈ heuristicSubregionNeg B x_i q_max ↔ x ∈ B ∧ ⟪x - x_i, q_max⟫ ≤ 0 := Iff.rfl

@[simp, grind =]
theorem mem_heuristicSubregionPos_iff {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max x : EuclideanSpace ℝ (Fin d)) :
    x ∈ heuristicSubregionPos B x_i q_max ↔ x ∈ B ∧ 0 ≤ ⟪x - x_i, q_max⟫ := Iff.rfl

theorem heuristicSubregionNeg_subset {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d)) :
    heuristicSubregionNeg B x_i q_max ⊆ B := fun _ hx ↦ hx.1

theorem heuristicSubregionPos_subset {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d)) :
    heuristicSubregionPos B x_i q_max ⊆ B := fun _ hx ↦ hx.1

theorem heuristicSubregionNeg_subset_domain {d : ℕ} {B Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : B ⊆ Ω) (x_i q_max : EuclideanSpace ℝ (Fin d)) :
    heuristicSubregionNeg B x_i q_max ⊆ Ω :=
  (heuristicSubregionNeg_subset B x_i q_max).trans hsub

theorem heuristicSubregionPos_subset_domain {d : ℕ} {B Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : B ⊆ Ω) (x_i q_max : EuclideanSpace ℝ (Fin d)) :
    heuristicSubregionPos B x_i q_max ⊆ Ω :=
  (heuristicSubregionPos_subset B x_i q_max).trans hsub

/-- The two heuristic subregions cover the parent density region:
$B_{i,\nu}^{k,1} \cup B_{i,\nu}^{k,2} = B_{i,\nu}^k$. -/
@[simp, grind =]
theorem heuristicSubregionNeg_union_pos {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d)) :
    heuristicSubregionNeg B x_i q_max ∪ heuristicSubregionPos B x_i q_max = B := by
  ext x
  simp only [Set.mem_union, mem_heuristicSubregionNeg_iff, mem_heuristicSubregionPos_iff]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases le_total ⟪x - x_i, q_max⟫ 0 with hle | hge
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr ⟨hx, hge⟩

/-- The intersection of the two heuristic subregions is the hyperplane slice
$\{x \in B \mid \langle x - x_i^k, q_{\max} \rangle = 0\}$. -/
theorem heuristicSubregionNeg_inter_pos {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d)) :
    heuristicSubregionNeg B x_i q_max ∩ heuristicSubregionPos B x_i q_max =
      {x ∈ B | ⟪x - x_i, q_max⟫ = 0} := by
  ext x
  simp only [Set.mem_inter_iff, mem_heuristicSubregionNeg_iff, mem_heuristicSubregionPos_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hx, hle⟩, ⟨_, hge⟩⟩ ↦ ⟨hx, le_antisymm hle hge⟩,
    fun ⟨hx, heq⟩ ↦ ⟨⟨hx, heq.le⟩, ⟨hx, heq.ge⟩⟩⟩

theorem measurableSet_heuristicSubregionNeg {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (x_i q_max : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (heuristicSubregionNeg B x_i q_max) := by
  rw [show heuristicSubregionNeg B x_i q_max =
      B ∩ {x : EuclideanSpace ℝ (Fin d) | ⟪x - x_i, q_max⟫ ≤ 0} from rfl]
  refine hB.inter (isClosed_le ?_ (continuous_const (y := (0 : ℝ)))).measurableSet
  exact (continuous_id.sub continuous_const).inner continuous_const

theorem measurableSet_heuristicSubregionPos {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (x_i q_max : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (heuristicSubregionPos B x_i q_max) := by
  rw [show heuristicSubregionPos B x_i q_max =
      B ∩ {x : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪x - x_i, q_max⟫} from rfl]
  refine hB.inter (isClosed_le (continuous_const (y := (0 : ℝ))) ?_).measurableSet
  exact (continuous_id.sub continuous_const).inner continuous_const

/-- For any nonzero splitting direction $q_{\max} \ne 0$, the splitting hyperplane
$\{x \in \mathbb{R}^d \mid \langle x - x_i^k, q_{\max} \rangle = 0\}$ has Lebesgue volume zero. -/
theorem volume_splittingHyperplane_eq_zero {d : ℕ} (x_i : EuclideanSpace ℝ (Fin d))
    {q_max : EuclideanSpace ℝ (Fin d)} (hq : q_max ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin d) | ⟪x - x_i, q_max⟫ = 0} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (innerSL ℝ q_max).toLinearMap
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hmem : q_max ∈ K := htop.symm ▸ Submodule.mem_top
    have hzero : ⟪q_max, q_max⟫ = 0 := by
      simpa [K, LinearMap.mem_ker, real_inner_comm] using hmem
    exact hq (inner_self_eq_zero.mp hzero)
  have hK_vol : volume (K : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume K hK_ne_top
  have hpre :
      {x : EuclideanSpace ℝ (Fin d) | ⟪x - x_i, q_max⟫ = 0} =
        (fun x ↦ x + -x_i) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x; simp [K, LinearMap.mem_ker, sub_eq_add_neg, real_inner_comm]
  rw [hpre, measure_preimage_add_right]
  exact hK_vol

/-- For any nonzero principal eigenvector $q_{\max} \ne 0$, the two heuristic subregions
$B_{i,\nu}^{k,1}$ and $B_{i,\nu}^{k,2}$ are almost everywhere disjoint with respect to Lebesgue
measure. -/
theorem aedisjoint_heuristicSubregions {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i : EuclideanSpace ℝ (Fin d)) {q_max : EuclideanSpace ℝ (Fin d)} (hq : q_max ≠ 0) :
    AEDisjoint volume (heuristicSubregionNeg B x_i q_max) (heuristicSubregionPos B x_i q_max) := by
  change volume (heuristicSubregionNeg B x_i q_max ∩ heuristicSubregionPos B x_i q_max) = 0
  refine measure_mono_null ?_ (volume_splittingHyperplane_eq_zero x_i hq)
  rw [heuristicSubregionNeg_inter_pos]
  exact fun _ hx ↦ hx.2

/-- Conservation of total abundance across heuristic splitting: for any measurable region $B$,
nonzero direction $q_{\max} \ne 0$, and integrable reconstructed density $\rho$ on $B$,
$\mu_{B_{i,\nu}^{k,1}}^0(\rho) + \mu_{B_{i,\nu}^{k,2}}^0(\rho) = \mu_B^0(\rho)$. -/
theorem zerothMoment_heuristicSubregion_add {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i : EuclideanSpace ℝ (Fin d)) {q_max : EuclideanSpace ℝ (Fin d)} (hq : q_max ≠ 0)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (hB : MeasurableSet B)
    (hρ : IntegrableOn ρ B volume) :
    zerothMoment (heuristicSubregionNeg B x_i q_max) ρ +
      zerothMoment (heuristicSubregionPos B x_i q_max) ρ =
      zerothMoment B ρ := by
  simp only [zerothMoment_def]
  rw [← setIntegral_union₀ (aedisjoint_heuristicSubregions B x_i hq)
    (measurableSet_heuristicSubregionPos hB x_i q_max).nullMeasurableSet
    (hρ.mono_set (heuristicSubregionNeg_subset B x_i q_max))
    (hρ.mono_set (heuristicSubregionPos_subset B x_i q_max)),
    heuristicSubregionNeg_union_pos]

/-- Conservation of total abundance across heuristic splitting of a trait density region
$B_{i,\nu}^k$. -/
theorem zerothMoment_traitDensityRegion_heuristic_add {d : ℕ}
    (x_i : EuclideanSpace ℝ (Fin d)) (q : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : Fin d → ℝ) (hlam : ∀ j : Fin d, 0 ≤ lam j) (ν : ℕ) (hν : 0 < ν)
    {q_max : EuclideanSpace ℝ (Fin d)} (hq : q_max ≠ 0)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : IntegrableOn ρ (traitDensityRegion x_i q lam hlam ν hν) volume) :
    zerothMoment (heuristicSubregionNeg (traitDensityRegion x_i q lam hlam ν hν) x_i q_max) ρ +
      zerothMoment (heuristicSubregionPos (traitDensityRegion x_i q lam hlam ν hν) x_i q_max) ρ =
      zerothMoment (traitDensityRegion x_i q lam hlam ν hν) ρ :=
  zerothMoment_heuristicSubregion_add (traitDensityRegion x_i q lam hlam ν hν) x_i hq ρ
    (measurableSet_traitDensityRegion x_i q lam hlam ν hν) hρ

/-- First child species state $N_{i,1}^k$ from heuristic splitting of parent species $N_i^k$,
guarded by strict positivity of the reconstructed zeroth moment on $B_{i,\nu}^{k,1}$. -/
noncomputable def heuristicChildSpecies1 {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (N_i : SpeciesState d)
    (hpos : 0 < zerothMoment (heuristicSubregionNeg B x_i q_max) (D N_i)) : SpeciesState d :=
  momentSpeciesState (heuristicSubregionNeg B x_i q_max) (D N_i) hpos

/-- Second child species state $N_{i,2}^k$ from heuristic splitting of parent species $N_i^k$,
guarded by strict positivity of the reconstructed zeroth moment on $B_{i,\nu}^{k,2}$. -/
noncomputable def heuristicChildSpecies2 {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (N_i : SpeciesState d)
    (hpos : 0 < zerothMoment (heuristicSubregionPos B x_i q_max) (D N_i)) : SpeciesState d :=
  momentSpeciesState (heuristicSubregionPos B x_i q_max) (D N_i) hpos

@[simp, grind =]
theorem heuristicChildSpecies1_abundance {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ) (N_i : SpeciesState d)
    (hpos : 0 < zerothMoment (heuristicSubregionNeg B x_i q_max) (D N_i)) :
    (heuristicChildSpecies1 B x_i q_max D N_i hpos).abundance =
      zerothMoment (heuristicSubregionNeg B x_i q_max) (D N_i) := by
  simp [heuristicChildSpecies1, momentSpeciesState_abundance]

@[simp, grind =]
theorem heuristicChildSpecies2_abundance {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x_i q_max : EuclideanSpace ℝ (Fin d))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ) (N_i : SpeciesState d)
    (hpos : 0 < zerothMoment (heuristicSubregionPos B x_i q_max) (D N_i)) :
    (heuristicChildSpecies2 B x_i q_max D N_i hpos).abundance =
      zerothMoment (heuristicSubregionPos B x_i q_max) (D N_i) := by
  simp [heuristicChildSpecies2, momentSpeciesState_abundance]

/-- Total abundance of the two child species initialized by heuristic splitting equals the total
reconstructed abundance $\mu_B^0(\mathcal{D}N_i^k)$ of the parent species on $B \subseteq
\Omega$. -/
theorem heuristicChildSpecies_abundance_add {d : ℕ} (B Ω : Set (EuclideanSpace ℝ (Fin d)))
    (_hsub : B ⊆ Ω) (x_i : EuclideanSpace ℝ (Fin d))
    {q_max : EuclideanSpace ℝ (Fin d)} (hq : q_max ≠ 0)
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ) (N_i : SpeciesState d)
    (hB : MeasurableSet B) (hD : IntegrableOn (D N_i) B volume)
    (hpos1 : 0 < zerothMoment (heuristicSubregionNeg B x_i q_max) (D N_i))
    (hpos2 : 0 < zerothMoment (heuristicSubregionPos B x_i q_max) (D N_i)) :
    (heuristicChildSpecies1 B x_i q_max D N_i hpos1).abundance +
      (heuristicChildSpecies2 B x_i q_max D N_i hpos2).abundance =
      zerothMoment B (D N_i) := by
  rw [heuristicChildSpecies1_abundance, heuristicChildSpecies2_abundance]
  exact zerothMoment_heuristicSubregion_add B x_i hq (D N_i) hB hD

/-- Abundance conservation across covariance-eigenvector splitting of `covTraitDensityRegion` for
a positive-definite covariance matrix $\upsilon_i$ and $\nu \ge 1$. -/
theorem covHeuristicChildSpecies_abundance_add {d : ℕ} (hd : 0 < d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (N_i : SpeciesState d)
    (hυ : N_i.covariance.PosDef) (ν : ℕ) (hν : 0 < ν)
    (hsub : covTraitDensityRegion N_i hυ.posSemidef ν hν ⊆ Ω)
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hD : IntegrableOn (D N_i) (covTraitDensityRegion N_i hυ.posSemidef ν hν) volume)
    (hpos1 :
      0 < zerothMoment (heuristicSubregionNeg (covTraitDensityRegion N_i hυ.posSemidef ν hν)
        N_i.meanTrait (principalCovEigenvector hd N_i
          (Matrix.isHermitian_iff_isSymm.mp hυ.isHermitian))) (D N_i))
    (hpos2 :
      0 < zerothMoment (heuristicSubregionPos (covTraitDensityRegion N_i hυ.posSemidef ν hν)
        N_i.meanTrait (principalCovEigenvector hd N_i
          (Matrix.isHermitian_iff_isSymm.mp hυ.isHermitian))) (D N_i)) :
    let B := covTraitDensityRegion N_i hυ.posSemidef ν hν
    let q := principalCovEigenvector hd N_i (Matrix.isHermitian_iff_isSymm.mp hυ.isHermitian)
    (heuristicChildSpecies1 B N_i.meanTrait q D N_i hpos1).abundance +
      (heuristicChildSpecies2 B N_i.meanTrait q D N_i hpos2).abundance =
      zerothMoment B (D N_i) :=
  heuristicChildSpecies_abundance_add _ Ω hsub N_i.meanTrait
    (principalCovEigenvector_ne_zero hd N_i (Matrix.isHermitian_iff_isSymm.mp hυ.isHermitian))
    D N_i (measurableSet_covTraitDensityRegion N_i hυ.posSemidef ν hν) hD hpos1 hpos2

/-- Non-trivial witness demonstrating joint satisfiability of
`covHeuristicChildSpecies_abundance_add` for $d = 2$, $N_i = (1, 0, I_2)$, $\nu = 1$, and constant
positive density $1$ on `covTraitDensityRegion`. -/
theorem exists_covHeuristicChildSpecies_split_witness :
    ∃ (N_i : SpeciesState 2) (hυ : N_i.covariance.PosDef)
      (hpos1 :
        0 < zerothMoment (heuristicSubregionNeg (covTraitDensityRegion N_i hυ.posSemidef 1
            Nat.one_pos) N_i.meanTrait (principalCovEigenvector (by norm_num) N_i
            (Matrix.isHermitian_iff_isSymm.mp hυ.isHermitian))) (fun _ ↦ (1 : ℝ)))
      (hpos2 :
        0 < zerothMoment (heuristicSubregionPos (covTraitDensityRegion N_i hυ.posSemidef 1
            Nat.one_pos) N_i.meanTrait (principalCovEigenvector (by norm_num) N_i
            (Matrix.isHermitian_iff_isSymm.mp hυ.isHermitian))) (fun _ ↦ (1 : ℝ))),
      let B := covTraitDensityRegion N_i hυ.posSemidef 1 Nat.one_pos
      let q := principalCovEigenvector (by norm_num) N_i
        (Matrix.isHermitian_iff_isSymm.mp hυ.isHermitian)
      0 < (heuristicChildSpecies1 B N_i.meanTrait q (fun _ _ ↦ (1 : ℝ)) N_i hpos1).abundance ∧
        0 < (heuristicChildSpecies2 B N_i.meanTrait q
          (fun _ _ ↦ (1 : ℝ)) N_i hpos2).abundance ∧
        (heuristicChildSpecies1 B N_i.meanTrait q (fun _ _ ↦ (1 : ℝ)) N_i hpos1).abundance +
          (heuristicChildSpecies2 B N_i.meanTrait q
            (fun _ _ ↦ (1 : ℝ)) N_i hpos2).abundance = zerothMoment B (fun _ ↦ (1 : ℝ)) := by
  let N_i : SpeciesState 2 := ⟨1, 0, 1⟩
  have hυ : N_i.covariance.PosDef := Matrix.PosDef.one
  let B : Set (EuclideanSpace ℝ (Fin 2)) := covTraitDensityRegion N_i hυ.posSemidef 1 Nat.one_pos
  let q : EuclideanSpace ℝ (Fin 2) :=
    principalCovEigenvector (by norm_num) N_i (Matrix.isHermitian_iff_isSymm.mp hυ.isHermitian)
  have hB_compact : IsCompact B :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_traitDensityRegion _ _ _ _ _ _)
      (covTraitDensityRegion_bounded N_i hυ.posSemidef 1 _)
  have hB_meas : MeasurableSet B := measurableSet_covTraitDensityRegion N_i hυ.posSemidef 1 _
  have hD_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) B volume :=
    continuousOn_const.integrableOn_compact hB_compact
  have h_eig_one : ∀ j : Fin 2, hυ.posSemidef.isHermitian.eigenvalues j = 1 := fun j ↦ by
    have hmat : N_i.covariance = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    have hev := hυ.posSemidef.isHermitian.eigenvalues_eq j
    have hnorm := hυ.posSemidef.isHermitian.eigenvectorBasis.orthonormal.1 j
    simp only [hmat, Matrix.one_mulVec, RCLike.re_to_real] at hev
    rw [hev, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hq_norm : ‖q‖ = 1 :=
    hυ.isHermitian.eigenvectorBasis.orthonormal.1 (principalEigenIdx (by norm_num))
  have hB_eq_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [B]
    rw [covTraitDensityRegion_def, mem_traitDensityRegion_iff]
    intro j
    simp only [N_i, sub_zero, h_eig_one j, Real.sqrt_one, Nat.cast_one, one_mul]
    have h1 := abs_real_inner_le_norm x (hυ.posSemidef.isHermitian.eigenvectorBasis j)
    have hnj : ‖hυ.posSemidef.isHermitian.eigenvectorBasis j‖ = 1 :=
      hυ.posSemidef.isHermitian.eigenvectorBasis.orthonormal.1 j
    rw [hnj, mul_one] at h1
    exact h1.trans hx
  have hball_open_neg :
      (Metric.ball (-(1 / 2 : ℝ) • q) (1 / 4 : ℝ)).Nonempty :=
    ⟨-(1 / 2 : ℝ) • q, Metric.mem_ball_self (by norm_num)⟩
  have hball_neg_sub :
      Metric.ball (-(1 / 2 : ℝ) • q) (1 / 4 : ℝ) ⊆ heuristicSubregionNeg B N_i.meanTrait q := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_norm : ‖x‖ ≤ 1 := by
      have htri : ‖x‖ ≤ ‖x - -(1 / 2 : ℝ) • q‖ + ‖-(1 / 2 : ℝ) • q‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - -(1 / 2 : ℝ) • q) (-(1 / 2 : ℝ) • q)
      have hsq : ‖-(1 / 2 : ℝ) • q‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num), hq_norm, mul_one]
      linarith
    have hxB : x ∈ B := hB_eq_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm)
    have hinner : ⟪x - N_i.meanTrait, q⟫ ≤ 0 := by
      have hcs : |⟪x + (1 / 2 : ℝ) • q, q⟫| ≤ 1 / 4 := by
        have h1 := abs_real_inner_le_norm (x - -(1 / 2 : ℝ) • q) q
        rw [hq_norm, mul_one] at h1
        rw [← sub_neg_eq_add x ((1 / 2 : ℝ) • q), ← neg_smul]
        exact h1.trans hx.le
      have hsplit : ⟪x + (1 / 2 : ℝ) • q, q⟫ = ⟪x, q⟫ + 1 / 2 := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hq_norm]
        ring
      have hle := (abs_le.mp hcs).2
      rw [hsplit] at hle
      simpa [N_i] using (by linarith : ⟪x, q⟫ ≤ 0)
    exact ⟨hxB, hinner⟩
  have hball_pos_sub :
      Metric.ball ((1 / 2 : ℝ) • q) (1 / 4 : ℝ) ⊆ heuristicSubregionPos B N_i.meanTrait q := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_norm : ‖x‖ ≤ 1 := by
      have htri : ‖x‖ ≤ ‖x - (1 / 2 : ℝ) • q‖ + ‖(1 / 2 : ℝ) • q‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - (1 / 2 : ℝ) • q) ((1 / 2 : ℝ) • q)
      have hsq : ‖(1 / 2 : ℝ) • q‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq_norm, mul_one]
      linarith
    have hxB : x ∈ B := hB_eq_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm)
    have hinner : 0 ≤ ⟪x - N_i.meanTrait, q⟫ := by
      have hcs : |⟪x - (1 / 2 : ℝ) • q, q⟫| ≤ 1 / 4 := by
        have h1 := abs_real_inner_le_norm (x - (1 / 2 : ℝ) • q) q
        rw [hq_norm, mul_one] at h1
        exact h1.trans hx.le
      have hsplit : ⟪x - (1 / 2 : ℝ) • q, q⟫ = ⟪x, q⟫ - 1 / 2 := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hq_norm]
        ring
      have hge := (abs_le.mp hcs).1
      rw [hsplit] at hge
      simpa [N_i] using (by linarith : 0 ≤ ⟪x, q⟫)
    exact ⟨hxB, hinner⟩
  have hpos1 : 0 < zerothMoment (heuristicSubregionNeg B N_i.meanTrait q) (fun _ ↦ (1 : ℝ)) := by
    rw [zerothMoment_def]
    have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        (heuristicSubregionNeg B N_i.meanTrait q) volume :=
      hD_int.mono_set (heuristicSubregionNeg_subset _ _ _)
    have hle := setIntegral_mono_set hint1 (ae_of_all _ fun _ ↦ zero_le_one)
      (Filter.Eventually.of_forall hball_neg_sub)
    have hball_pos : 0 < ∫ _x in Metric.ball (-(1 / 2 : ℝ) • q) (1 / 4 : ℝ), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos
        (Metric.measure_ball_pos volume _ (by norm_num)).ne'
        (measure_ball_lt_top).ne
    linarith
  have hpos2 : 0 < zerothMoment (heuristicSubregionPos B N_i.meanTrait q) (fun _ ↦ (1 : ℝ)) := by
    rw [zerothMoment_def]
    have hint2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        (heuristicSubregionPos B N_i.meanTrait q) volume :=
      hD_int.mono_set (heuristicSubregionPos_subset _ _ _)
    have hle := setIntegral_mono_set hint2 (ae_of_all _ fun _ ↦ zero_le_one)
      (Filter.Eventually.of_forall hball_pos_sub)
    have hball_pos : 0 < ∫ _x in Metric.ball ((1 / 2 : ℝ) • q) (1 / 4 : ℝ), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos
        (Metric.measure_ball_pos volume _ (by norm_num)).ne'
        (measure_ball_lt_top).ne
    linarith
  refine ⟨N_i, hυ, hpos1, hpos2, ?_, ?_, ?_⟩
  · simpa [heuristicChildSpecies1_abundance] using hpos1
  · simpa [heuristicChildSpecies2_abundance] using hpos2
  · exact covHeuristicChildSpecies_abundance_add (by norm_num) Set.univ N_i hυ 1 Nat.one_pos
      (Set.subset_univ _) (fun _ _ ↦ 1) hD_int hpos1 hpos2

end Papers.arxiv_2102_04746
