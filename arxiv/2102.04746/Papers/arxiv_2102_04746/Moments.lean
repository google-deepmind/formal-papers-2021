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
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2102_04746.SpeciesModels

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Statistical Moments Connecting PLM and SLM

This module formalizes Section 2.3 (guarded statistical moments connecting the Population Level
Model and Species Level Model) of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils
Christian Stenseth, *Modeling the process of speciation using a multi-scale framework including
error estimates* (`arXiv:2102.04746v2`), under standard Lean axioms. The Population Level Model
of Section 2.1 and Species Level Model of Section 2.2 are formalized in
`Papers/arxiv-2102.04746/Models.lean` and `Papers/arxiv-2102.04746/SpeciesModels.lean`.

## Main declarations

* `Papers.«arxiv-2102.04746».zerothMoment`, `Papers.«arxiv-2102.04746».firstMoment`,
  `Papers.«arxiv-2102.04746».secondMoment`, `Papers.«arxiv-2102.04746».momentSpeciesState`,
  `Papers.«arxiv-2102.04746».initEcosystemFromMoments`,
  `Papers.«arxiv-2102.04746».isSymm_secondMoment`,
  `Papers.«arxiv-2102.04746».secondMoment_posSemidef_quadForm`, and
  `Papers.«arxiv-2102.04746».posSemidef_secondMoment`: guarded statistical moments $\mu_B^0$,
  $\mu_B^1$, $\mu_B^2$ connecting PLM and SLM, together with symmetry and positive
  semidefiniteness.

## Source correspondence

* Section 2.3 (`\label{m0}`–`\label{m2}`): statistical moments of the population density on
  non-overlapping trait regions.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04746

open Function MeasureTheory Set
open scoped Matrix.Norms.Frobenius

/-! ### Section 2.3: Statistical Moments & Relationship Between PLM and SLM -/

/-- Zeroth statistical moment (local species abundance) $\mu_B^0(n) := \int_B n(x)\,\mathrm{d}x$ of
a population density $n$ over a trait region $B \subseteq \mathbb{R}^d$. -/
noncomputable def zerothMoment {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in B, n x

/-- Definitional formula for `zerothMoment`. -/
theorem zerothMoment_def {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) :
    zerothMoment B n = ∫ x in B, n x := by rfl

/-- First statistical moment (local mean trait coordinate)
$\mu_B^1(n) := \frac{1}{\mu_B^0(n)} \int_B n(x)\,x\,\mathrm{d}x$ of a population density $n$ over
a trait region $B \subseteq \mathbb{R}^d$ with nonzero zeroth moment $\mu_B^0(n) \ne 0$. -/
noncomputable def firstMoment {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (_h0 : zerothMoment B n ≠ 0) :
    EuclideanSpace ℝ (Fin d) :=
  (zerothMoment B n)⁻¹ • ∫ x in B, n x • x

/-- Definitional formula for `firstMoment`. -/
theorem firstMoment_def {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (h0 : zerothMoment B n ≠ 0) :
    firstMoment B n h0 = (zerothMoment B n)⁻¹ • ∫ x in B, n x • x := by rfl

private theorem dotProduct_mulVec_vecMulVec_self {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (ζ : Fin d → ℝ) :
    dotProduct ζ ((Matrix.vecMulVec v.ofLp v.ofLp).mulVec ζ) = (dotProduct ζ v.ofLp) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dotProduct_comm v.ofLp ζ, sq, mul_comm]

private theorem dotProduct_mulVec_vecMulVec_self_nonneg {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (ζ : Fin d → ℝ) :
    0 ≤ dotProduct ζ ((Matrix.vecMulVec v.ofLp v.ofLp).mulVec ζ) := by
  rw [dotProduct_mulVec_vecMulVec_self]
  exact sq_nonneg _

/-- Second central statistical moment (local trait covariance matrix)
$\mu_B^2(n) := \frac{1}{\mu_B^0(n)} \int_B n(x)\,(x - \mu_B^1(n)) \otimes (x - \mu_B^1(n))\,
\mathrm{d}x$ of a population density $n$ over a trait region $B \subseteq \mathbb{R}^d$ with
nonzero zeroth moment $\mu_B^0(n) \ne 0$. -/
noncomputable def secondMoment {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (h0 : zerothMoment B n ≠ 0) :
    Matrix (Fin d) (Fin d) ℝ :=
  (zerothMoment B n)⁻¹ •
    ∫ x in B, n x • Matrix.vecMulVec (x - firstMoment B n h0).ofLp
      (x - firstMoment B n h0).ofLp

/-- Definitional formula for `secondMoment`. -/
theorem secondMoment_def {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (h0 : zerothMoment B n ≠ 0) :
    secondMoment B n h0 =
      (zerothMoment B n)⁻¹ •
        ∫ x in B, n x • Matrix.vecMulVec (x - firstMoment B n h0).ofLp
          (x - firstMoment B n h0).ofLp := by rfl

/-- Species state tuple $(\mu_B^0(n), \mu_B^1(n), \mu_B^2(n))$ extracted from a population density
$n$ on a trait subregion $B \subseteq \Omega$ with strictly positive zeroth moment
$\mu_B^0(n) > 0$. -/
noncomputable def momentSpeciesState {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (hpos : 0 < zerothMoment B n) : SpeciesState d where
  abundance := zerothMoment B n
  meanTrait := firstMoment B n hpos.ne'
  covariance := secondMoment B n hpos.ne'

@[simp, grind =] theorem momentSpeciesState_abundance {d : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d))) (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpos : 0 < zerothMoment B n) :
    (momentSpeciesState B n hpos).abundance = zerothMoment B n := by rfl

@[simp, grind =] theorem momentSpeciesState_meanTrait {d : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d))) (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpos : 0 < zerothMoment B n) :
    (momentSpeciesState B n hpos).meanTrait = firstMoment B n hpos.ne' := by rfl

@[simp, grind =] theorem momentSpeciesState_covariance {d : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d))) (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpos : 0 < zerothMoment B n) :
    (momentSpeciesState B n hpos).covariance = secondMoment B n hpos.ne' := by rfl

/-- Initialization of an $s$-species SLM ecosystem state $N_0 = (\mu_{B_1}^0, \mu_{B_1}^1,
\mu_{B_1}^2, \dots, \mu_{B_s}^0, \mu_{B_s}^1, \mu_{B_s}^2)|_{t=t_0}$ from the PLM density
$n(\cdot, t_0)$ over a family of trait regions $\{B_i\}_{i=1}^s$ with strictly positive species
masses. -/
noncomputable def initEcosystemFromMoments {s d : ℕ}
    (B : Fin s → Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t₀ : ℝ)
    (hpos : ∀ i : Fin s, 0 < zerothMoment (B i) (fun x ↦ n x t₀)) : EcosystemState s d :=
  fun i ↦ momentSpeciesState (B i) (fun x ↦ n x t₀) (hpos i)

@[simp, grind =]
theorem initEcosystemFromMoments_apply {s d : ℕ}
    (B : Fin s → Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t₀ : ℝ)
    (hpos : ∀ i : Fin s, 0 < zerothMoment (B i) (fun x ↦ n x t₀)) (i : Fin s) :
    initEcosystemFromMoments B n t₀ hpos i =
      momentSpeciesState (B i) (fun x ↦ n x t₀) (hpos i) := by rfl

/-- Non-negativity of the zeroth moment $\mu_B^0(n) \ge 0$ when $n \ge 0$ on $B$. -/
theorem zerothMoment_nonneg {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : MeasurableSet B) (hn : ∀ x ∈ B, 0 ≤ n x) :
    0 ≤ zerothMoment B n :=
  setIntegral_nonneg hB hn

/-- Linearity of `zerothMoment` under scalar multiplication. -/
theorem zerothMoment_smul {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) (n : EuclideanSpace ℝ (Fin d) → ℝ) :
    zerothMoment B (fun x ↦ c * n x) = c * zerothMoment B n := by
  rw [zerothMoment_def, zerothMoment_def]
  exact integral_const_mul c n

/-- Scale invariance of the first moment $\mu_B^1(c n) = \mu_B^1(n)$ for any nonzero scaling
factor $c \ne 0$ when $\mu_B^0(n) > 0$. -/
theorem firstMoment_smul_inv {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    {c : ℝ} (hc : c ≠ 0) (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpos : 0 < zerothMoment B n) :
    firstMoment B (fun x ↦ c * n x)
      (by rw [zerothMoment_smul]; exact mul_ne_zero hc hpos.ne') =
      firstMoment B n hpos.ne' := by
  rw [firstMoment_def, firstMoment_def, zerothMoment_smul]
  have h1 : (∫ x in B, (c * n x) • x) = c • ∫ x in B, n x • x := by
    have h_eq : (fun x ↦ (c * n x) • x) = fun x ↦ c • (n x • x) := by
      ext x j; simp [mul_smul]
    rw [h_eq]
    exact integral_smul c (fun x ↦ n x • x)
  have hc' : (c * zerothMoment B n)⁻¹ * c = (zerothMoment B n)⁻¹ := by
    rw [mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [h1, smul_smul, hc']

/-- When a trait region $\Omega$ is partitioned into $s$ pairwise disjoint measurable subregions
$B_1, \dots, B_s$ on which $n$ is integrable, the sum of the species zeroth moments
$\sum_{i=1}^s \mu_{B_i}^0(n)$ equals the integral of $n$ over $\bigcup_{i=1}^s B_i$. -/
theorem sum_zerothMoment_eq_setIntegral_iUnion {s d : ℕ}
    (B : Fin s → Set (EuclideanSpace ℝ (Fin d))) (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : ∀ i : Fin s, MeasurableSet (B i)) (hdisj : Pairwise (Disjoint on B))
    (hn : ∀ i : Fin s, IntegrableOn n (B i) volume) :
    (∑ i : Fin s, zerothMoment (B i) n) = ∫ x in (⋃ i : Fin s, B i), n x := by
  simp only [zerothMoment_def]
  exact (integral_iUnion_fintype hB hdisj hn).symm

/-- Identification of $d \times d$ real matrices with functions on `Fin d × Fin d` as a continuous
linear equivalence. -/
private noncomputable def matrixToPiCLE (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ ≃L[ℝ] (Fin d × Fin d → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun f a b ↦ f (a, b)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem matrix_setIntegral_apply {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hφ : ∀ a b : Fin d, IntegrableOn (fun x ↦ φ x a b) B volume) (a b : Fin d) :
    (∫ x in B, φ x) a b = ∫ x in B, φ x a b := by
  have h1 : (∫ x in B, φ x) a b = (∫ x in B, matrixToPiCLE d (φ x)) (a, b) :=
    congr_fun ((matrixToPiCLE d).integral_comp_comm (μ := volume.restrict B) φ).symm (a, b)
  exact h1.trans
    (eval_integral (f := fun x ↦ matrixToPiCLE d (φ x)) (fun p ↦ hφ p.1 p.2) (a, b))

/-- The second statistical moment $\mu_B^2(n)$ is a symmetric matrix when $\mu_B^0(n) > 0$ and
the moment integrand is entrywise integrable on $B$: $(\mu_B^2(n))^\top = \mu_B^2(n)$. -/
theorem isSymm_secondMoment {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (hpos : 0 < zerothMoment B n)
    (hint : ∀ a b : Fin d,
      IntegrableOn
        (fun x ↦ n x * Matrix.vecMulVec (x - firstMoment B n hpos.ne').ofLp
          (x - firstMoment B n hpos.ne').ofLp a b)
        B volume) :
    (secondMoment B n hpos.ne').IsSymm := by
  rw [secondMoment_def]
  ext a b
  rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hint_smul : ∀ c e : Fin d,
      IntegrableOn
        (fun x ↦ (n x • Matrix.vecMulVec (x - firstMoment B n hpos.ne').ofLp
          (x - firstMoment B n hpos.ne').ofLp) c e)
        B volume := fun c e ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using hint c e
  rw [matrix_setIntegral_apply B _ hint_smul b a, matrix_setIntegral_apply B _ hint_smul a b]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_comm]

/-- Positive semidefiniteness quadratic form of the second central moment $\mu_B^2(n)$: when
$n \ge 0$ on a measurable trait region $B$, $\mu_B^0(n) > 0$, and the second moment integrand is
entrywise integrable on $B$, $\zeta^\top \mu_B^2(n) \zeta \ge 0$ for every
$\zeta \in \mathbb{R}^d$. -/
theorem secondMoment_posSemidef_quadForm {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (hB : MeasurableSet B) (hn : ∀ x ∈ B, 0 ≤ n x)
    (hpos : 0 < zerothMoment B n)
    (hint : ∀ a b : Fin d,
      IntegrableOn
        (fun x ↦ n x * Matrix.vecMulVec (x - firstMoment B n hpos.ne').ofLp
          (x - firstMoment B n hpos.ne').ofLp a b)
        B volume)
    (ζ : Fin d → ℝ) :
    0 ≤ dotProduct ζ ((secondMoment B n hpos.ne').mulVec ζ) := by
  rw [secondMoment_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr hpos.le) ?_
  have h_entry : ∀ a b : Fin d,
      (∫ x in B, n x • Matrix.vecMulVec (x - firstMoment B n hpos.ne').ofLp
        (x - firstMoment B n hpos.ne').ofLp) a b =
        ∫ x in B, n x * Matrix.vecMulVec (x - firstMoment B n hpos.ne').ofLp
          (x - firstMoment B n hpos.ne').ofLp a b :=
    fun a b ↦ matrix_setIntegral_apply B _ hint a b
  have h_quad :
      dotProduct ζ
          ((∫ x in B, n x • Matrix.vecMulVec (x - firstMoment B n hpos.ne').ofLp
            (x - firstMoment B n hpos.ne').ofLp).mulVec ζ) =
        ∫ x in B, dotProduct ζ
          ((n x • Matrix.vecMulVec (x - firstMoment B n hpos.ne').ofLp
            (x - firstMoment B n hpos.ne').ofLp).mulVec ζ) := by
    simp only [dotProduct, Matrix.mulVec, h_entry, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Matrix.vecMulVec_apply]
    have hint' : ∀ a b : Fin d,
        IntegrableOn
          (fun x ↦
            n x * ((x - firstMoment B n hpos.ne').ofLp a *
              (x - firstMoment B n hpos.ne').ofLp b))
          B volume := hint
    rw [integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ ((hint' a b).mul_const (ζ b)).const_mul (ζ a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ ((hint' a b).mul_const (ζ b)).const_mul (ζ a)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← integral_mul_const, ← integral_const_mul]
  rw [h_quad]
  refine setIntegral_nonneg hB fun x hx ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (hn x hx) (dotProduct_mulVec_vecMulVec_self_nonneg _ ζ)

/-- Positive semidefiniteness `Matrix.PosSemidef` of the second central moment $\mu_B^2(n)$. -/
theorem posSemidef_secondMoment {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (hB : MeasurableSet B) (hn : ∀ x ∈ B, 0 ≤ n x)
    (hpos : 0 < zerothMoment B n)
    (hint : ∀ a b : Fin d,
      IntegrableOn
        (fun x ↦ n x * Matrix.vecMulVec (x - firstMoment B n hpos.ne').ofLp
          (x - firstMoment B n hpos.ne').ofLp a b)
        B volume) :
    (secondMoment B n hpos.ne').PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_secondMoment B n hpos hint), fun ζ ↦ ?_⟩
  simpa using secondMoment_posSemidef_quadForm B n hB hn hpos hint ζ

end Papers.arxiv_2102_04746
