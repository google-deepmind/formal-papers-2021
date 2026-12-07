module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Andrzej Jarosz, "Cleaning
   large-dimensional covariance matrices for correlated samples", arXiv:2107.01352,
   https://arxiv.org/abs/2107.01352, DOI: https://doi.org/10.1103/PhysRevE.105.034136. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2107_01352.Estimators

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Separable Sandwich Model and Kac--Murdock--Szegő Autocorrelation Matrices

Formalization of Section III.C and the Wishart definition of Section III.D of Z. Burda and
A. Jarosz, *"Cleaning large-dimensional covariance matrices for correlated samples"*
(`arXiv:2107.01352`, DOI `10.1103/PhysRevE.105.034136`), under standard Lean axioms:
1. Standardized Wishart random matrix $W = \frac{1}{T} X X^{\top}$ and the separable sandwich
   observation model $Y = \sqrt{C} X \sqrt{A}$ with sample covariance
   $E = \frac{1}{T} \sqrt{C} X A X^{\top} \sqrt{C}$.
2. Isotropic centered white-noise matrices `IsIsotropicNoise`, canonical i.i.d. standard Gaussian
   product measure `stdGaussianMatrixMeasure`, exact separable two-point covariance
   $\mathbb{E}[Y_{it} Y_{js}] = C_{ij} A_{ts}$, entrywise unbiasedness under
   $\frac{1}{T}\mathrm{Tr}\,A = 1$, and uniqueness of the Kronecker covariance factorization.
3. Stationary symmetric Toeplitz autocorrelation matrices $A_{ts} = a(|t - s|)$ and the
   exponential-decay Kac--Murdock--Szegő (KMS) matrix $A_{ts} = e^{-|t - s| / \tau}$, including its
   exact lower-triangular Cholesky factorization and strict positive definiteness for $\tau > 0$.

## Main declarations

* `Papers.arxiv_2107_01352.wishartMatrix`, `Papers.arxiv_2107_01352.sandwichData`,
  `Papers.arxiv_2107_01352.sampleEstimator_sandwichData`,
  `Papers.arxiv_2107_01352.sampleEstimator_sandwichData_one_one`.
* `Papers.arxiv_2107_01352.IsIsotropicNoise`,
  `Papers.arxiv_2107_01352.stdGaussianMatrixMeasure`,
  `Papers.arxiv_2107_01352.isIsotropicNoise_stdGaussian`,
  `Papers.arxiv_2107_01352.integral_sandwichData_mul_sandwichData`,
  `Papers.arxiv_2107_01352.integral_sampleEstimator_sandwichData`,
  `Papers.arxiv_2107_01352.eq_and_eq_of_mul_eq_mul_of_trace_eq`.
* `Papers.arxiv_2107_01352.autocorrelationToeplitz`,
  `Papers.arxiv_2107_01352.expDecayAutocorr`,
  `Papers.arxiv_2107_01352.kmsMatrix`, `Papers.arxiv_2107_01352.posDef_kmsMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.01352`), lines 236–291:
* Eq. (37): `wishartMatrix`.
* Eq. (30), Eq. (31), Eq. (32),
  Eq. (35), Eq. (36): `sandwichData`, `sampleEstimator_sandwichData`,
  `IsIsotropicNoise`, `stdGaussianMatrixMeasure`, `isIsotropicNoise_stdGaussian`,
  `integral_sandwichData_one_mul_sandwichData_one`, `integral_sandwichData_mul_sandwichData`,
  `integral_sampleEstimator_sandwichData`, `eq_and_eq_of_mul_eq_mul_of_trace_eq`.
* Eq. (33), Eq. (34): `autocorrelationToeplitz`, `expDecayAutocorr`,
  `kmsMatrix`, `posDef_kmsMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2107_01352

/-! ### 1. Separable Sandwich Observation Model and Wishart Matrix -/

/-- Standardized Wishart random matrix $W = \frac{1}{T} X X^{\top}$. -/
def wishartMatrix {N T : ℕ} (X : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  sampleEstimator X

/-- Definitional unfolding of `wishartMatrix`. -/
theorem wishartMatrix_def {N T : ℕ} (X : Matrix (Fin N) (Fin T) ℝ) :
    wishartMatrix X = sampleEstimator X := by rw [wishartMatrix]

@[simp, grind =]
theorem wishartMatrix_apply {N T : ℕ} (X : Matrix (Fin N) (Fin T) ℝ) (i j : Fin N) :
    wishartMatrix X i j = (1 / (T : ℝ)) * ∑ t : Fin T, X i t * X j t := by
  rw [wishartMatrix_def, sampleEstimator_apply]

/-- `wishartMatrix X` is Hermitian. -/
theorem isHermitian_wishartMatrix {N T : ℕ} (X : Matrix (Fin N) (Fin T) ℝ) :
    (wishartMatrix X).IsHermitian := by
  rw [wishartMatrix_def]; exact isHermitian_sampleEstimator X

/-- `wishartMatrix X` is symmetric. -/
theorem isSymm_wishartMatrix {N T : ℕ} (X : Matrix (Fin N) (Fin T) ℝ) :
    (wishartMatrix X).IsSymm := by
  rw [wishartMatrix_def]; exact isSymm_sampleEstimator X

/-- `wishartMatrix X` is positive semidefinite. -/
theorem posSemidef_wishartMatrix {N T : ℕ} (X : Matrix (Fin N) (Fin T) ℝ) :
    (wishartMatrix X).PosSemidef := by
  rw [wishartMatrix_def]; exact posSemidef_sampleEstimator X

/-- Separable sandwich observation matrix $Y = \sqrt{C} X \sqrt{A}$. -/
def sandwichData {N T : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin T) (Fin T) ℝ)
    (X : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  CFC.sqrt C * X * CFC.sqrt A

/-- Definitional unfolding of `sandwichData`. -/
theorem sandwichData_def {N T : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin T) (Fin T) ℝ)
    (X : Matrix (Fin N) (Fin T) ℝ) : sandwichData C A X = CFC.sqrt C * X * CFC.sqrt A := by
  rw [sandwichData]

/-- Entrywise expansion of `sandwichData`. -/
theorem sandwichData_apply {N T : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin T) (Fin T) ℝ)
    (X : Matrix (Fin N) (Fin T) ℝ) (i : Fin N) (t : Fin T) : sandwichData C A X i t =
      ∑ k : Fin N, ∑ r : Fin T, CFC.sqrt C i k * X k r * CFC.sqrt A r t := by
  rw [sandwichData_def, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma cfc_sqrt_one {n : ℕ} : CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  CFC.sqrt_unique (one_mul _) Matrix.PosSemidef.one.nonneg

private lemma cfc_sqrt_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  have hH : (CFC.sqrt M).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).1
  simpa [conjTranspose_eq_transpose_of_trivial] using hH.eq

/-- At $C = \mathbb{I}_N$ and $A = \mathbb{I}_T$, `sandwichData 1 1 X = X`. -/
theorem sandwichData_one_one {N T : ℕ} (X : Matrix (Fin N) (Fin T) ℝ) :
    sandwichData (1 : Matrix (Fin N) (Fin N) ℝ) (1 : Matrix (Fin T) (Fin T) ℝ) X = X := by
  rw [sandwichData_def, cfc_sqrt_one, cfc_sqrt_one, Matrix.one_mul, Matrix.mul_one]

/-- Sample covariance of the separable sandwich model:
$E = \frac{1}{T} \sqrt{C} X A X^{\top} \sqrt{C}$. -/
theorem sampleEstimator_sandwichData {N T : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    {A : Matrix (Fin T) (Fin T) ℝ} (hA : A.PosSemidef) (X : Matrix (Fin N) (Fin T) ℝ) :
    sampleEstimator (sandwichData C A X) =
      (1 / (T : ℝ)) • (CFC.sqrt C * X * A * Xᵀ * CFC.sqrt C) := by
  rw [sampleEstimator_def, sandwichData_def, Matrix.transpose_mul, Matrix.transpose_mul,
    cfc_sqrt_transpose C, cfc_sqrt_transpose A]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Isotropic specialization `sampleEstimator (sandwichData 1 1 X) = wishartMatrix X`. -/
theorem sampleEstimator_sandwichData_one_one {N T : ℕ} (X : Matrix (Fin N) (Fin T) ℝ) :
    sampleEstimator
        (sandwichData (1 : Matrix (Fin N) (Fin N) ℝ) (1 : Matrix (Fin T) (Fin T) ℝ) X) =
      wishartMatrix X := by rw [sandwichData_one_one, wishartMatrix_def]

/-- Isotropic centered second-order white-noise condition on an $N \times T$ random matrix. -/
def IsIsotropicNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N T : ℕ}
    (X : Ω → Matrix (Fin N) (Fin T) ℝ) : Prop :=
  (∀ i t, MemLp (fun ω ↦ X ω i t) 2 μ) ∧ (∀ i t, ∫ ω, X ω i t ∂μ = 0) ∧
    ∀ i j t s,
      ∫ ω, X ω i t * X ω j s ∂μ = (if i = j then (1 : ℝ) else 0) * (if t = s then 1 else 0)

/-- Definitional unfolding of `IsIsotropicNoise`. -/
theorem isIsotropicNoise_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N T : ℕ}
    (X : Ω → Matrix (Fin N) (Fin T) ℝ) : IsIsotropicNoise μ X =
      ((∀ i t, MemLp (fun ω ↦ X ω i t) 2 μ) ∧ (∀ i t, ∫ ω, X ω i t ∂μ = 0) ∧
        ∀ i j t s, ∫ ω, X ω i t * X ω j s ∂μ =
          (if i = j then (1 : ℝ) else 0) * (if t = s then 1 else 0)) := by rw [IsIsotropicNoise]

@[simp, grind =]
theorem isIsotropicNoise_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N T : ℕ} (X : Ω → Matrix (Fin N) (Fin T) ℝ) : IsIsotropicNoise μ X ↔
      (∀ i t, MemLp (fun ω ↦ X ω i t) 2 μ) ∧ (∀ i t, ∫ ω, X ω i t ∂μ = 0) ∧
        ∀ i j t s, ∫ ω, X ω i t * X ω j s ∂μ =
          (if i = j then (1 : ℝ) else 0) * (if t = s then 1 else 0) := by rw [isIsotropicNoise_def]

/-- Canonical product probability measure of i.i.d. $\mathcal{N}(0, 1)$ entries. -/
def stdGaussianMatrixMeasure (N T : ℕ) : Measure (Fin N × Fin T → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- Definitional unfolding of `stdGaussianMatrixMeasure`. -/
theorem stdGaussianMatrixMeasure_def (N T : ℕ) :
    stdGaussianMatrixMeasure N T = Measure.pi fun _ ↦ gaussianReal 0 1 := by
  rw [stdGaussianMatrixMeasure]

/-- `stdGaussianMatrixMeasure N T` is a probability measure. -/
instance isProbabilityMeasure_stdGaussianMatrixMeasure (N T : ℕ) :
    IsProbabilityMeasure (stdGaussianMatrixMeasure N T) := by
  rw [stdGaussianMatrixMeasure_def]; infer_instance

/-- Independent standard Gaussian $\mathcal{N}(0, 1)$ entries satisfy `IsIsotropicNoise`. -/
theorem isIsotropicNoise_of_iIndepFun_stdGaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N T : ℕ} {X : Ω → Matrix (Fin N) (Fin T) ℝ}
    (hindep : iIndepFun (fun p : Fin N × Fin T ↦ fun ω ↦ X ω p.1 p.2) μ)
    (hlaw : ∀ i t, HasLaw (fun ω ↦ X ω i t) (gaussianReal 0 1) μ) : IsIsotropicNoise μ X := by
  rw [isIsotropicNoise_iff]
  refine ⟨fun i t ↦ (hlaw i t).memLp (memLp_id_gaussianReal' 2 (by simp)),
    fun i t ↦ by rw [(hlaw i t).integral_eq, integral_id_gaussianReal], fun i j t s ↦ ?_⟩
  by_cases hp : (i, t) = (j, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; simp only [↓reduceIte, ← sq]
    simpa [Function.comp_def] using
      ((hlaw i t).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
        (by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1)
  · have hmul := (hindep.indepFun hp).integral_mul_eq_mul_integral
      (hlaw i t).aemeasurable.aestronglyMeasurable (hlaw j s).aemeasurable.aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [hmul, (hlaw i t).integral_eq, integral_id_gaussianReal, zero_mul]
    by_cases hij : i = j
    · simp [hij, show t ≠ s from fun h ↦ hp (by subst hij h; rfl)]
    · simp [hij]

/-- Concrete Gaussian instantiation of `IsIsotropicNoise` on `stdGaussianMatrixMeasure N T`. -/
theorem isIsotropicNoise_stdGaussian (N T : ℕ) :
    IsIsotropicNoise (stdGaussianMatrixMeasure N T)
      (fun ω : Fin N × Fin T → ℝ ↦ Matrix.of fun i t ↦ ω (i, t)) := by
  rw [stdGaussianMatrixMeasure_def]
  refine isIsotropicNoise_of_iIndepFun_stdGaussian _ ?_ fun i t ↦ ?_
  · simpa using iIndepFun_pi (μ := fun _ : Fin N × Fin T ↦ gaussianReal 0 1)
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  · exact ⟨(measurable_pi_apply (i, t)).aemeasurable, by
      simpa using (measurePreserving_eval (fun _ : Fin N × Fin T ↦ gaussianReal 0 1) (i, t)).map_eq⟩

/-- Entrywise $L^2$ integrability of `sandwichData C A (X ω)`. -/
theorem memLp_sandwichData_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N T : ℕ}
    {X : Ω → Matrix (Fin N) (Fin T) ℝ} (hX : IsIsotropicNoise μ X)
    (C : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin T) (Fin T) ℝ) (i : Fin N) (t : Fin T) :
    MemLp (fun ω ↦ sandwichData C A (X ω) i t) 2 μ := by
  have hLp := ((isIsotropicNoise_iff μ X).mp hX).1; simp_rw [sandwichData_apply]
  exact memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun r _ ↦
    ((hLp k r).const_mul (CFC.sqrt C i k)).mul_const (CFC.sqrt A r t)

/-- Zero-mean property $\mathbb{E}[Y_{it}] = 0$ of `sandwichData C A (X ω)`. -/
theorem integral_sandwichData_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N T : ℕ} {X : Ω → Matrix (Fin N) (Fin T) ℝ}
    (hX : IsIsotropicNoise μ X) (C : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin T) (Fin T) ℝ)
    (i : Fin N) (t : Fin T) : ∫ ω, sandwichData C A (X ω) i t ∂μ = 0 := by
  obtain ⟨hLp, hmean, _⟩ := (isIsotropicNoise_iff μ X).mp hX
  have hint (k : Fin N) (r : Fin T) :
      Integrable (fun ω ↦ CFC.sqrt C i k * X ω k r * CFC.sqrt A r t) μ :=
    (((hLp k r).integrable one_le_two).const_mul _).mul_const _
  simp_rw [sandwichData_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun r _ ↦ hint k r]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint k r]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [integral_mul_const, integral_const_mul, hmean k r, mul_zero, zero_mul]

private lemma cfc_sqrt_sum_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (i j : Fin n) : ∑ k : Fin n, CFC.sqrt M i k * CFC.sqrt M j k = M i j := by
  have hsq := congrFun (congrFun (CFC.sqrt_mul_sqrt_self M hM.nonneg) i) j
  rw [Matrix.mul_apply] at hsq
  have hsym (k : Fin n) : CFC.sqrt M j k = CFC.sqrt M k j := by
    simpa using congrFun (congrFun (cfc_sqrt_transpose M) k) j
  simp_rw [← hsym] at hsq; exact hsq

/-- Exact separable two-point correlation $\mathbb{E}[Y_{it} Y_{js}] = C_{ij} A_{ts}$. -/
theorem integral_sandwichData_mul_sandwichData {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N T : ℕ} {X : Ω → Matrix (Fin N) (Fin T) ℝ} (hX : IsIsotropicNoise μ X)
    {C : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hC : C.PosSemidef) (hA : A.PosSemidef) (i j : Fin N) (t s : Fin T) :
    ∫ ω, sandwichData C A (X ω) i t * sandwichData C A (X ω) j s ∂μ = C i j * A t s := by
  obtain ⟨hLp, _, hcov⟩ := (isIsotropicNoise_iff μ X).mp hX
  let SC := CFC.sqrt C; let SA := CFC.sqrt A
  have hint (k₁ k₂ : Fin N) (r₁ r₂ : Fin T) : Integrable
      (fun ω ↦ (SC i k₁ * SA r₁ t * SC j k₂ * SA r₂ s) * (X ω k₁ r₁ * X ω k₂ r₂)) μ :=
    ((hLp k₁ r₁).integrable_mul (hLp k₂ r₂)).const_mul _
  simp_rw [fun ω : Ω ↦ show sandwichData C A (X ω) i t * sandwichData C A (X ω) j s =
      ∑ k₁ : Fin N, ∑ r₁ : Fin T, ∑ k₂ : Fin N, ∑ r₂ : Fin T,
        (SC i k₁ * SA r₁ t * SC j k₂ * SA r₂ s) * (X ω k₁ r₁ * X ω k₂ r₂) by
    rw [sandwichData_apply, sandwichData_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by dsimp [SC, SA]; ring]
  rw [integral_finsetSum Finset.univ fun k₁ _ ↦ integrable_finsetSum Finset.univ fun r₁ _ ↦
    integrable_finsetSum Finset.univ fun k₂ _ ↦
      integrable_finsetSum Finset.univ fun r₂ _ ↦ hint k₁ k₂ r₁ r₂]
  simp_rw [fun k₁ : Fin N ↦ show (∫ ω, ∑ r₁ : Fin T, ∑ k₂ : Fin N, ∑ r₂ : Fin T,
      (SC i k₁ * SA r₁ t * SC j k₂ * SA r₂ s) * (X ω k₁ r₁ * X ω k₂ r₂) ∂μ) =
      ∑ r₁ : Fin T, (SC i k₁ * SC j k₁) * (SA r₁ t * SA r₁ s) by
    rw [integral_finsetSum Finset.univ fun r₁ _ ↦ integrable_finsetSum Finset.univ fun k₂ _ ↦
      integrable_finsetSum Finset.univ fun r₂ _ ↦ hint k₁ k₂ r₁ r₂]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k₂ _ ↦
        integrable_finsetSum Finset.univ fun r₂ _ ↦ hint k₁ k₂ r₁ r₂,
      Finset.sum_eq_single k₁]
    · rw [integral_finsetSum Finset.univ fun r₂ _ ↦ hint k₁ k₁ r₁ r₂, Finset.sum_eq_single r₁]
      · rw [integral_const_mul, hcov k₁ k₁ r₁ r₁]; simp only [↓reduceIte]; ring
      · intro r₂ _ hr₂; rw [integral_const_mul, hcov k₁ k₁ r₁ r₂,
          ite_eq_right_iff.mpr fun h ↦ absurd h hr₂.symm]; ring
      · exact fun h ↦ absurd (Finset.mem_univ r₁) h
    · intro k₂ _ hk₂; rw [integral_finsetSum Finset.univ fun r₂ _ ↦ hint k₁ k₂ r₁ r₂]
      exact Finset.sum_eq_zero fun r₂ _ ↦ by
        rw [integral_const_mul, hcov k₁ k₂ r₁ r₂, ite_eq_right_iff.mpr fun h ↦ absurd h hk₂.symm]
        ring
    · exact fun h ↦ absurd (Finset.mem_univ k₁) h, ← Finset.mul_sum, ← Finset.sum_mul]
  have hSA : ∑ r₁ : Fin T, SA r₁ t * SA r₁ s = A t s := by
    have hsym (r₁ u : Fin T) : SA r₁ u = SA u r₁ := by
      simpa [SA] using (congrFun (congrFun (cfc_sqrt_transpose A) r₁) u).symm
    simp_rw [hsym _ t, hsym _ s]; exact cfc_sqrt_sum_sq hA t s
  dsimp [SC]; rw [cfc_sqrt_sum_sq hC i j, hSA]

/-- Temporally uncorrelated specialization ($A = \mathbb{I}_T$):
$\mathbb{E}[Y_{it} Y_{js}] = C_{ij} \delta_{ts}$. -/
theorem integral_sandwichData_one_mul_sandwichData_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N T : ℕ} {X : Ω → Matrix (Fin N) (Fin T) ℝ} (hX : IsIsotropicNoise μ X)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosSemidef) (i j : Fin N) (t s : Fin T) :
    ∫ ω, sandwichData C (1 : Matrix (Fin T) (Fin T) ℝ) (X ω) i t *
        sandwichData C (1 : Matrix (Fin T) (Fin T) ℝ) (X ω) j s ∂μ =
      C i j * (if t = s then 1 else 0) := by
  simpa [Matrix.one_apply] using
    integral_sandwichData_mul_sandwichData hX hC Matrix.PosSemidef.one i j t s

/-- Entrywise unbiasedness $\mathbb{E}[E_{ij}] = C_{ij}$ under $T^{-1} \mathrm{Tr}\,A = 1$. -/
theorem integral_sampleEstimator_sandwichData {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N T : ℕ} {X : Ω → Matrix (Fin N) (Fin T) ℝ} (hX : IsIsotropicNoise μ X)
    {C : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hC : C.PosSemidef) (hA : A.PosSemidef) (htr : (T : ℝ)⁻¹ * A.trace = 1) (i j : Fin N) :
    ∫ ω, sampleEstimator (sandwichData C A (X ω)) i j ∂μ = C i j := by
  have hint (t : Fin T) :
      Integrable (fun ω ↦ sandwichData C A (X ω) i t * sandwichData C A (X ω) j t) μ :=
    (memLp_sandwichData_apply hX C A i t).integrable_mul (memLp_sandwichData_apply hX C A j t)
  simp_rw [sampleEstimator_apply, one_div]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦ hint t]
  simp_rw [integral_sandwichData_mul_sandwichData hX hC hA i j, ← Finset.mul_sum]
  change (T : ℝ)⁻¹ * (C i j * A.trace) = C i j; rw [mul_left_comm, htr, mul_one]

/-- Uniqueness of the Kronecker decomposition $(C, A) \mapsto C_{ij} A_{ts}$ under normalized
trace. -/
theorem eq_and_eq_of_mul_eq_mul_of_trace_eq {N T : ℕ}
    {C₁ C₂ : Matrix (Fin N) (Fin N) ℝ} {A₁ A₂ : Matrix (Fin T) (Fin T) ℝ}
    (hC₁ : C₁ ≠ 0) (htr₁ : (T : ℝ)⁻¹ * A₁.trace = 1) (htr₂ : (T : ℝ)⁻¹ * A₂.trace = 1)
    (hmul : ∀ i j t s, C₁ i j * A₁ t s = C₂ i j * A₂ t s) : C₁ = C₂ ∧ A₁ = A₂ := by
  obtain ⟨i₀, j₀, hC₁_ne⟩ : ∃ i₀ j₀ : Fin N, C₁ i₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hC₁ (Matrix.ext fun i j ↦ h i j)
  have htr_eq : C₁ i₀ j₀ * A₁.trace = C₂ i₀ j₀ * A₂.trace := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ hmul i₀ j₀ t t
  have hC_eq0 : C₁ i₀ j₀ = C₂ i₀ j₀ := by
    have h := congrArg (fun x ↦ (T : ℝ)⁻¹ * x) htr_eq
    rw [show (T : ℝ)⁻¹ * (C₁ i₀ j₀ * A₁.trace) = C₁ i₀ j₀ * ((T : ℝ)⁻¹ * A₁.trace) by ring,
      show (T : ℝ)⁻¹ * (C₂ i₀ j₀ * A₂.trace) = C₂ i₀ j₀ * ((T : ℝ)⁻¹ * A₂.trace) by ring,
      htr₁, htr₂, mul_one, mul_one] at h; exact h
  have hA : A₁ = A₂ :=
    Matrix.ext fun t s ↦ mul_left_cancel₀ hC₁_ne (by simpa [← hC_eq0] using hmul i₀ j₀ t s)
  have hA_ne : A₁.trace ≠ 0 := fun hz ↦ by simp [hz] at htr₁
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin T, A₁ t₀ t₀ ≠ 0 := by
    by_contra h; push Not at h; exact hA_ne (Finset.sum_eq_zero fun t _ ↦ h t)
  exact ⟨Matrix.ext fun i j ↦ mul_right_cancel₀ ht₀ (by simpa [← hA] using hmul i j t₀ t₀), hA⟩

/-! ### 2. Stationary Toeplitz & Kac--Murdock--Szegő Autocorrelations -/

/-- Stationary autocorrelation Toeplitz matrix $A_{ts} = a(|t - s|)$ of order $T$. -/
def autocorrelationToeplitz (T : ℕ) (a : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.toeplitz T fun k ↦ a k.natAbs

/-- Definitional unfolding of `autocorrelationToeplitz`. -/
theorem autocorrelationToeplitz_def (T : ℕ) (a : ℕ → ℝ) :
    autocorrelationToeplitz T a = Matrix.toeplitz T fun k ↦ a k.natAbs := by
  rw [autocorrelationToeplitz]

@[simp, grind =]
theorem autocorrelationToeplitz_apply (T : ℕ) (a : ℕ → ℝ) (t s : Fin T) :
    autocorrelationToeplitz T a t s = a ((t : ℤ) - s).natAbs := by
  rw [autocorrelationToeplitz_def, Matrix.toeplitz_apply]

/-- `autocorrelationToeplitz T a` is a Toeplitz matrix. -/
theorem isToeplitz_autocorrelationToeplitz (T : ℕ) (a : ℕ → ℝ) :
    (autocorrelationToeplitz T a).IsToeplitz := by
  rw [autocorrelationToeplitz_def]; exact Matrix.isToeplitz_toeplitz T _

/-- `autocorrelationToeplitz T a` is symmetric. -/
theorem isSymm_autocorrelationToeplitz (T : ℕ) (a : ℕ → ℝ) :
    (autocorrelationToeplitz T a).IsSymm := by
  ext t s; simp only [Matrix.transpose_apply, autocorrelationToeplitz_apply]; congr 1; omega

/-- `autocorrelationToeplitz T a` is Hermitian. -/
theorem isHermitian_autocorrelationToeplitz (T : ℕ) (a : ℕ → ℝ) :
    (autocorrelationToeplitz T a).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_autocorrelationToeplitz T a)

/-- Trace formula `(autocorrelationToeplitz T a).trace = T * a 0`. -/
theorem trace_autocorrelationToeplitz (T : ℕ) (a : ℕ → ℝ) :
    (autocorrelationToeplitz T a).trace = (T : ℝ) * a 0 := by simp [Matrix.trace]

/-- Normalized trace identity `T⁻¹ * (autocorrelationToeplitz T a).trace = 1` when `a 0 = 1`. -/
theorem inv_mul_trace_autocorrelationToeplitz {T : ℕ} (hT : 1 ≤ T) {a : ℕ → ℝ} (ha : a 0 = 1) :
    (T : ℝ)⁻¹ * (autocorrelationToeplitz T a).trace = 1 := by
  rw [trace_autocorrelationToeplitz, ha, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Exponential-decay autocorrelation sequence $a(t) = e^{-t / \tau}$. -/
def expDecayAutocorr (τ : ℝ) (t : ℕ) : ℝ := Real.exp (-(t : ℝ) / τ)

/-- Definitional unfolding of `expDecayAutocorr`. -/
theorem expDecayAutocorr_def (τ : ℝ) (t : ℕ) :
    expDecayAutocorr τ t = Real.exp (-(t : ℝ) / τ) := by rw [expDecayAutocorr]

/-- At lag $0$, `expDecayAutocorr τ 0 = 1`. -/
@[simp, grind =]
theorem expDecayAutocorr_zero (τ : ℝ) : expDecayAutocorr τ 0 = 1 := by simp [expDecayAutocorr_def]

/-- Geometric power representation `expDecayAutocorr τ t = (Real.exp (-1 / τ)) ^ t`. -/
theorem expDecayAutocorr_eq_pow (τ : ℝ) (t : ℕ) :
    expDecayAutocorr τ t = (Real.exp (-1 / τ)) ^ t := by
  rw [expDecayAutocorr_def, ← Real.exp_nat_mul]; congr 1; ring

/-- Strict positivity of `expDecayAutocorr`. -/
theorem expDecayAutocorr_pos (τ : ℝ) (t : ℕ) : 0 < expDecayAutocorr τ t := by
  rw [expDecayAutocorr_def]; exact Real.exp_pos _

/-- Upper bound `expDecayAutocorr τ t ≤ 1` for `0 < τ`. -/
theorem expDecayAutocorr_le_one {τ : ℝ} (hτ : 0 < τ) (t : ℕ) : expDecayAutocorr τ t ≤ 1 := by
  rw [expDecayAutocorr_def]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg t)) hτ.le)

/-- For $\tau > 0$, the single-step autocorrelation $e^{-1 / \tau}$ lies strictly in $(0, 1)$. -/
theorem exp_neg_inv_mem_Ioo {τ : ℝ} (hτ : 0 < τ) :
    0 < Real.exp (-1 / τ) ∧ Real.exp (-1 / τ) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hτ)⟩

/-- Kac--Murdock--Szegő (KMS) Toeplitz matrix $A_{ts} = e^{-|t - s| / \tau}$. -/
def kmsMatrix (T : ℕ) (τ : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  autocorrelationToeplitz T (expDecayAutocorr τ)

/-- Definitional unfolding of `kmsMatrix`. -/
theorem kmsMatrix_def (T : ℕ) (τ : ℝ) :
    kmsMatrix T τ = autocorrelationToeplitz T (expDecayAutocorr τ) := by rw [kmsMatrix]

@[simp, grind =]
theorem kmsMatrix_apply (T : ℕ) (τ : ℝ) (t s : Fin T) :
    kmsMatrix T τ t s = Real.exp (-(((t : ℤ) - s).natAbs : ℝ) / τ) := by
  rw [kmsMatrix_def, autocorrelationToeplitz_apply, expDecayAutocorr_def]

/-- `kmsMatrix T τ` is Toeplitz. -/
theorem isToeplitz_kmsMatrix (T : ℕ) (τ : ℝ) : (kmsMatrix T τ).IsToeplitz := by
  rw [kmsMatrix_def]; exact isToeplitz_autocorrelationToeplitz T _

/-- `kmsMatrix T τ` is symmetric. -/
theorem isSymm_kmsMatrix (T : ℕ) (τ : ℝ) : (kmsMatrix T τ).IsSymm := by
  rw [kmsMatrix_def]; exact isSymm_autocorrelationToeplitz T _

/-- `kmsMatrix T τ` is Hermitian. -/
theorem isHermitian_kmsMatrix (T : ℕ) (τ : ℝ) : (kmsMatrix T τ).IsHermitian := by
  rw [kmsMatrix_def]; exact isHermitian_autocorrelationToeplitz T _

/-- Normalized trace identity `T⁻¹ * (kmsMatrix T τ).trace = 1` for `1 ≤ T`. -/
theorem inv_mul_trace_kmsMatrix {T : ℕ} (hT : 1 ≤ T) (τ : ℝ) :
    (T : ℝ)⁻¹ * (kmsMatrix T τ).trace = 1 := by
  rw [kmsMatrix_def]; exact inv_mul_trace_autocorrelationToeplitz hT (expDecayAutocorr_zero τ)

private def kmsCholesky (T : ℕ) (r : ℝ) : Matrix (Fin T) (Fin T) ℝ := Matrix.of fun t s ↦
  if s ≤ t then (if (s : ℕ) = 0 then 1 else Real.sqrt (1 - r ^ 2)) * r ^ ((t : ℕ) - (s : ℕ))
  else 0

private lemma sum_range_cholesky_geom (q : ℝ) :
    ∀ m : ℕ, ∑ s ∈ Finset.range (m + 1), (if s = 0 then (1 : ℝ) else 1 - q) * q ^ (m - s) = 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, show (∑ s ∈ Finset.range (m + 1),
        (if s = 0 then (1 : ℝ) else 1 - q) * q ^ (m + 1 - s)) =
        q * ∑ s ∈ Finset.range (m + 1), (if s = 0 then (1 : ℝ) else 1 - q) * q ^ (m - s) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [show m + 1 - s = (m - s) + 1 by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); omega, pow_succ]
      ring, sum_range_cholesky_geom q m]
    simp

private lemma kmsCholesky_mul_transpose (T : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    kmsCholesky T (Real.exp (-1 / τ)) * (kmsCholesky T (Real.exp (-1 / τ)))ᵀ = kmsMatrix T τ := by
  set r := Real.exp (-1 / τ); obtain ⟨hr_pos, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  ext t s; rw [Matrix.mul_apply, kmsMatrix_apply]
  simp_rw [Matrix.transpose_apply, kmsCholesky, Matrix.of_apply]
  let m : ℕ := min (t : ℕ) (s : ℕ)
  have hsum_fin : (∑ k : Fin T,
      (if k ≤ t then (if (k : ℕ) = 0 then 1 else Real.sqrt (1 - r ^ 2)) *
          r ^ ((t : ℕ) - (k : ℕ)) else 0) *
        (if k ≤ s then (if (k : ℕ) = 0 then 1 else Real.sqrt (1 - r ^ 2)) *
          r ^ ((s : ℕ) - (k : ℕ)) else 0)) =
      ∑ k ∈ Finset.range (m + 1),
        (if k = 0 then (1 : ℝ) else 1 - r ^ 2) * r ^ ((t : ℕ) - k) * r ^ ((s : ℕ) - k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin T))
      (fun k : Fin T ↦ (k : ℕ) ≤ m)]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin T ↦ ¬(k : ℕ) ≤ m),
        (if k ≤ t then (if (k : ℕ) = 0 then 1 else Real.sqrt (1 - r ^ 2)) *
            r ^ ((t : ℕ) - (k : ℕ)) else 0) *
          (if k ≤ s then (if (k : ℕ) = 0 then 1 else Real.sqrt (1 - r ^ 2)) *
            r ^ ((s : ℕ) - (k : ℕ)) else 0)) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hgt : m < (k : ℕ) := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
      rcases show ¬k ≤ t ∨ ¬k ≤ s by simp only [Fin.le_def]; dsimp [m] at hgt; omega with h | h <;>
        simp [h]
    rw [hzero, add_zero]; symm
    refine Finset.sum_bij (fun k hk ↦ ⟨k, lt_of_le_of_lt
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_left _ _)) t.isLt⟩)
      (fun k hk ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)])
      (fun _ _ _ _ hEq ↦ congrArg Fin.val hEq)
      (fun k hk ↦ ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2), rfl⟩)
      fun k hk ↦ ?_
    have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [show (⟨k, _⟩ : Fin T) ≤ t from hkm.trans (min_le_left _ _), ↓reduceIte,
      show (⟨k, _⟩ : Fin T) ≤ s from hkm.trans (min_le_right _ _)]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      calc (1 - r ^ 2) * r ^ ((t : ℕ) - k) * r ^ ((s : ℕ) - k)
          = (Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) * r ^ ((t : ℕ) - k) *
              r ^ ((s : ℕ) - k) := by rw [Real.mul_self_sqrt h1r.le]
        _ = _ := by ring
  rw [hsum_fin, show (∑ k ∈ Finset.range (m + 1),
      (if k = 0 then (1 : ℝ) else 1 - r ^ 2) * r ^ ((t : ℕ) - k) * r ^ ((s : ℕ) - k)) =
      r ^ ((t : ℤ) - s).natAbs * ∑ k ∈ Finset.range (m + 1),
        (if k = 0 then (1 : ℝ) else 1 - r ^ 2) * (r ^ 2) ^ (m - k) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkt : k ≤ (t : ℕ) := hkm.trans (min_le_left _ _)
    have hks : k ≤ (s : ℕ) := hkm.trans (min_le_right _ _)
    rw [mul_assoc _ (r ^ ((t : ℕ) - k)), ← pow_add,
      show ((t : ℕ) - k) + ((s : ℕ) - k) = ((t : ℤ) - s).natAbs + 2 * (m - k) by dsimp [m]; omega,
      pow_add, pow_mul]; ring, sum_range_cholesky_geom (r ^ 2) m, mul_one]
  exact (expDecayAutocorr_eq_pow τ ((t : ℤ) - s).natAbs).symm

/-- **Strict positive definiteness of the KMS matrix** for every order $T \in \mathbb{N}$ and
$\tau > 0$. -/
theorem posDef_kmsMatrix (T : ℕ) {τ : ℝ} (hτ : 0 < τ) : (kmsMatrix T τ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_kmsMatrix T τ) fun x hx ↦ ?_
  set r : ℝ := Real.exp (-1 / τ); obtain ⟨hr_pos, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  let L := kmsCholesky T r
  rw [show dotProduct (star x) (kmsMatrix T τ *ᵥ x) = dotProduct (Lᵀ *ᵥ x) (Lᵀ *ᵥ x) by
    simp only [star_trivial]; rw [← kmsCholesky_mul_transpose T hτ, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]]
  let S : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ x i ≠ 0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let k : Fin T := S.max' hS_ne
  have hxk : x k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hLx_k : (Lᵀ *ᵥ x) k = L k k * x k := by
    change ∑ j : Fin T, Lᵀ k j * x j = L k k * x k; rw [Finset.sum_eq_single k]
    · simp [Matrix.transpose_apply]
    · intro i _ hik; by_cases hki : k ≤ i
      · have hxi : x i = 0 := by
          by_contra hne; exact not_le_of_gt (lt_of_le_of_ne hki hik.symm)
            (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        simp [hxi]
      · simp [L, kmsCholesky, Matrix.transpose_apply, hki]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  have hLkk : 0 < L k k := by
    dsimp [L]; rw [kmsCholesky, Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      Nat.sub_self, pow_zero, mul_one]
    split_ifs
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr h1r
  exact Finset.sum_pos' (fun s _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ k, by
    rw [hLx_k]; exact mul_self_pos.mpr (mul_ne_zero hLkk.ne' hxk)⟩

/-- Positive semidefiniteness of `kmsMatrix T τ` for `0 < τ`. -/
theorem posSemidef_kmsMatrix (T : ℕ) {τ : ℝ} (hτ : 0 < τ) : (kmsMatrix T τ).PosSemidef :=
  (posDef_kmsMatrix T hτ).posSemidef

end Papers.arxiv_2107_01352
end
end
