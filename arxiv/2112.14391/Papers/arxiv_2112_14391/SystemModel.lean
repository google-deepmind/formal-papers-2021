module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Peilan Wang, S. H. Song, Khaled B.
   Letaief, "Perceptive Mobile Network with Distributed Target Monitoring Terminals: Leaking
   Communication Energy for Sensing", arXiv:2112.14391 (v2), https://arxiv.org/abs/2112.14391.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model for Perceptive Mobile Network with Distributed Target Monitoring Terminals

This module formalizes Section II and Section V.B of `arXiv:2112.14391v2`, covering polymorphic
Hermitian vector/matrix primitives, positive-definite Gram and covariance matrices via Mathlib's
`Matrix.PosDef`/`Matrix.PosSemidef`, the unified block precoder $\mathbf{F} = [\mathbf{F}_c,
\mathbf{F}_R]$, the Saleh-Valenzuela channel model, communication SINR, bistatic radar binary
hypotheses, hybrid analog-digital combining, radar SCNR, and beam pattern metrics under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2112_14391.vecInner`, `Papers.arxiv_2112_14391.vecNormSq`,
  `Papers.arxiv_2112_14391.frobNormSq`, `Papers.arxiv_2112_14391.precoderCol`,
  `Papers.arxiv_2112_14391.outerProd`, `Papers.arxiv_2112_14391.vecMat`,
  `Papers.arxiv_2112_14391.gramMatrix`, `Papers.arxiv_2112_14391.IsUnitSteering`:
  polymorphic Hermitian primitives, column-major vectorization, and `Matrix.PosDef` bridges.
* `Papers.arxiv_2112_14391.jointSymbol`, `Papers.arxiv_2112_14391.precoderMatrix`,
  `Papers.arxiv_2112_14391.commBlock`, `Papers.arxiv_2112_14391.radarBlock`,
  `Papers.arxiv_2112_14391.svChannel`:
  joint symbol vector, unified block precoder $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$, and
  Saleh-Valenzuela channel vector $\mathbf{h}_{c,k}$.
* `Papers.arxiv_2112_14391.commReceivedSignal`, `Papers.arxiv_2112_14391.desiredCommPower`,
  `Papers.arxiv_2112_14391.multiUserInterference`,
  `Papers.arxiv_2112_14391.sensingInterference`,
  `Papers.arxiv_2112_14391.commInterferencePlusNoise`, `Papers.arxiv_2112_14391.ueSINR`:
  downlink communication signal decomposition and user SINR $\gamma_k(\mathbf{F})$.
* `Papers.arxiv_2112_14391.targetBasebandSignal`, `Papers.arxiv_2112_14391.responseMatrix`,
  `Papers.arxiv_2112_14391.echoH0`, `Papers.arxiv_2112_14391.echoH1`,
  `Papers.arxiv_2112_14391.effectiveDigitalProcessor`,
  `Papers.arxiv_2112_14391.hybridReceiverOutput`,
  `Papers.arxiv_2112_14391.radarSignalPower`, `Papers.arxiv_2112_14391.radarClutterPower`,
  `Papers.arxiv_2112_14391.radarNoisePower`,
  `Papers.arxiv_2112_14391.radarClutterPlusNoisePower`, `Papers.arxiv_2112_14391.radarSCNR`,
  `Papers.arxiv_2112_14391.clutterNoiseCov`,
  `Papers.arxiv_2112_14391.clutterNoiseCov_posDef`:
  bistatic radar model, hybrid combiner output, clutter-plus-noise covariance $\mathbf{R}_{CN}$,
  and radar SCNR.
* `Papers.arxiv_2112_14391.streamBeamPattern`, `Papers.arxiv_2112_14391.overallBeamPattern`,
  `Papers.arxiv_2112_14391.receiveBeamPattern`,
  `Papers.arxiv_2112_14391.radarSignalPower_responseMatrix_eq`:
  transmit/receive beam patterns and rank-one factorization of $\mathcal{P}_S$.
* `Papers.arxiv_2112_14391.IsUncorrelatedCov`,
  `Papers.arxiv_2112_14391.integral_normSq_vecInner_eq_weighted`,
  `Papers.arxiv_2112_14391.exists_isUncorrelatedCov_probability_witness`,
  `Papers.arxiv_2112_14391.exists_isUncorrelatedCov_fin_two_witness`:
  second-moment uncorrelated-symbol expectation bridges and unconditional Rademacher probability
  witnesses.

## Source correspondence

* Section II.A, Eqs. (1)–(2), Section II.B, Eqs. (3)–(5), Section II.C, Eqs. (6)–(9), Section
  IV.B (`\mathbf{R}_{CN}`), and Section V.B (lines 897, 920, 966) of
  `ISAC_PMN_test2.tex` (`arXiv:2112.14391v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_14391

open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace

/-! ### Complex Vector, Matrix, and Hermitian Positive-Definiteness Primitives -/

/-- Hermitian inner product $\mathbf{u}^\mathrm{H}\mathbf{v} = \sum_i \overline{u_i} v_i$ on
$\mathbb{C}^\iota$, conjugate-linear in the first argument and linear in the second. -/
def vecInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ := star u ⬝ᵥ v

theorem vecInner_def {ι : Type*} [Fintype ι] (u v : ι → ℂ) : vecInner u v = star u ⬝ᵥ v := by rfl

theorem vecInner_apply {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecInner u v = ∑ i : ι, star (u i) * v i := by rfl

theorem vecInner_eq_inner_toLp {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecInner u v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, vecInner_def, dotProduct_comm]

@[simp] theorem vecInner_zero_left {ι : Type*} [Fintype ι] (v : ι → ℂ) : vecInner 0 v = 0 := by
  simp [vecInner]
@[simp] theorem vecInner_zero_right {ι : Type*} [Fintype ι] (u : ι → ℂ) : vecInner u 0 = 0 := by
  simp [vecInner]

theorem vecInner_add_left {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → ℂ) :
    vecInner (u₁ + u₂) v = vecInner u₁ v + vecInner u₂ v := by simp [vecInner, add_dotProduct]

theorem vecInner_add_right {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → ℂ) :
    vecInner u (v₁ + v₂) = vecInner u v₁ + vecInner u v₂ := by simp [vecInner, dotProduct_add]

@[simp] theorem vecInner_neg_left {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecInner (-u) v = -vecInner u v := by simp [vecInner]
@[simp] theorem vecInner_neg_right {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecInner u (-v) = -vecInner u v := by simp [vecInner]

theorem vecInner_sub_left {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → ℂ) :
    vecInner (u₁ - u₂) v = vecInner u₁ v - vecInner u₂ v := by simp [vecInner, sub_dotProduct]

theorem vecInner_sub_right {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → ℂ) :
    vecInner u (v₁ - v₂) = vecInner u v₁ - vecInner u v₂ := by simp [vecInner, dotProduct_sub]

theorem vecInner_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (u v : ι → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by simp [vecInner, star_smul, smul_dotProduct]

theorem vecInner_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (u v : ι → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by simp [vecInner, dotProduct_smul]

@[simp] theorem star_vecInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (vecInner u v) = vecInner v u := by
  simp [vecInner, dotProduct, mul_comm]

theorem vecInner_sum_left {ι α : Type*} [Fintype ι] (s : Finset α) (u : α → ι → ℂ) (v : ι → ℂ) :
    vecInner (∑ i ∈ s, u i) v = ∑ i ∈ s, vecInner (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, vecInner_add_left, ih, Finset.sum_insert ha]

theorem vecInner_sum_right {ι α : Type*} [Fintype ι] (u : ι → ℂ) (s : Finset α) (v : α → ι → ℂ) :
    vecInner u (∑ i ∈ s, v i) = ∑ i ∈ s, vecInner u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, vecInner_add_right, ih, Finset.sum_insert ha]

/-- Adjoint identity $\mathbf{u}^\mathrm{H}(\mathbf{A}\mathbf{v}) =
(\mathbf{A}^\mathrm{H}\mathbf{u})^\mathrm{H}\mathbf{v}$. -/
theorem vecInner_mulVec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (u : m → ℂ)
    (v : n → ℂ) : vecInner u (A *ᵥ v) = vecInner (Aᴴ *ᵥ u) v := by
  simp [vecInner, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- Dual adjoint identity $\mathbf{u}^\mathrm{H}(\mathbf{A}^\mathrm{H}\mathbf{v}) =
(\mathbf{A}\mathbf{u})^\mathrm{H}\mathbf{v}$. -/
theorem vecInner_conjTranspose_mulVec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (u : n → ℂ) (v : m → ℂ) : vecInner u (Aᴴ *ᵥ v) = vecInner (A *ᵥ u) v := by
  rw [vecInner_mulVec, Matrix.conjTranspose_conjTranspose]

/-- Squared Euclidean norm $\|\mathbf{v}\|^2 = \sum_i |v_i|^2$ on $\mathbb{C}^\iota$. -/
def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i : ι, Complex.normSq (v i)

theorem vecNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ∑ i : ι, Complex.normSq (v i) := by rfl

theorem vecNormSq_eq_norm_sq_toLp {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (Complex.sq_norm (v i)).symm

theorem vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)

@[simp] theorem vecNormSq_zero {ι : Type*} [Fintype ι] : vecNormSq (0 : ι → ℂ) = 0 := by
  simp [vecNormSq]
@[simp] theorem vecNormSq_neg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq (-v) = vecNormSq v := by simp [vecNormSq]

theorem vecNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) : vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (v i))]
  simp [funext_iff]

theorem vecNormSq_pos_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 < vecNormSq v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (vecNormSq_nonneg v), ne_comm, Ne, vecNormSq_eq_zero_iff]

theorem vecInner_self_eq_ofReal {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecInner v v = (vecNormSq v : ℂ) := by
  rw [vecInner_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

@[simp] theorem vecInner_self_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (vecInner v v).re = vecNormSq v := by rw [vecInner_self_eq_ofReal, Complex.ofReal_re]
@[simp] theorem vecInner_self_im {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (vecInner v v).im = 0 := by rw [vecInner_self_eq_ofReal, Complex.ofReal_im]

theorem vecNormSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]

theorem vecNormSq_real_smul {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℂ) :
    vecNormSq ((r : ℂ) • v) = r ^ 2 * vecNormSq v := by
  rw [vecNormSq_smul, Complex.normSq_ofReal, sq]

theorem vecNormSq_add {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecNormSq (u + v) = vecNormSq u + 2 * (vecInner u v).re + vecNormSq v := by
  have h1 : (vecInner (u + v) (u + v)).re = vecNormSq (u + v) := vecInner_self_re (u + v)
  rw [← h1, vecInner_add_left, vecInner_add_right, vecInner_add_right]
  have hsym : (vecInner v u).re = (vecInner u v).re := by
    rw [← star_vecInner u v, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, vecInner_self_re, hsym]; ring

theorem vecNormSq_sub {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecNormSq (u - v) = vecNormSq u - 2 * (vecInner u v).re + vecNormSq v := by
  rw [sub_eq_add_neg, vecNormSq_add, vecInner_neg_right, Complex.neg_re, vecNormSq_neg]; ring

theorem vecNormSq_add_of_vecInner_eq_zero {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (h : vecInner u v = 0) : vecNormSq (u + v) = vecNormSq u + vecNormSq v := by
  rw [vecNormSq_add, h, Complex.zero_re, mul_zero, add_zero]

/-- Cauchy-Schwarz inequality $|\mathbf{u}^\mathrm{H}\mathbf{v}|^2 \le
\|\mathbf{u}\|^2 \|\mathbf{v}\|^2$. -/
theorem normSq_vecInner_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Complex.normSq (vecInner u v) ≤ vecNormSq u * vecNormSq v := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hupos : 0 < vecNormSq u := (vecNormSq_pos_iff u).mpr hu
    have hnonneg : 0 ≤ vecNormSq ((vecNormSq u : ℂ) • v - (vecInner u v) • u) :=
      vecNormSq_nonneg _
    have hexp : vecNormSq ((vecNormSq u : ℂ) • v - (vecInner u v) • u) =
        vecNormSq u * (vecNormSq u * vecNormSq v - Complex.normSq (vecInner u v)) := by
      rw [vecNormSq_sub, vecNormSq_real_smul, vecNormSq_smul, vecInner_smul_left,
        vecInner_smul_right, Complex.star_def, Complex.conj_ofReal]
      have hmul : ((vecNormSq u : ℂ) * (vecInner u v * vecInner v u)).re =
          vecNormSq u * Complex.normSq (vecInner u v) := by
        rw [← star_vecInner u v, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hmul]; ring
    rw [hexp] at hnonneg
    linarith [nonneg_of_mul_nonneg_right hnonneg hupos]

/-- Squared Frobenius norm $\|\mathbf{A}\|_F^2 = \sum_{i,j} |A_{i,j}|^2$. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, Complex.normSq (A i j)

theorem frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNormSq A = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by rfl

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)

@[simp] theorem frobNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNormSq (0 : Matrix m n ℂ) = 0 := by simp [frobNormSq]
@[simp] theorem frobNormSq_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNormSq (-A) = frobNormSq A := by simp [frobNormSq]

theorem frobNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j))]
  simp only [Finset.mem_univ, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ Complex.normSq_nonneg _), Complex.normSq_eq_zero, true_implies]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

@[simp] theorem frobNormSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNormSq Aᴴ = frobNormSq A := by
  simp only [frobNormSq, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  exact Finset.sum_comm

theorem frobNormSq_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobNormSq A = (Matrix.trace (Aᴴ * A)).re := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

theorem frobNormSq_eq_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobNormSq A = (Matrix.trace (A * Aᴴ)).re := by
  simpa [frobNormSq_conjTranspose] using frobNormSq_eq_trace_conjTranspose_mul Aᴴ

theorem frobNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNormSq (c • A) = Complex.normSq c * frobNormSq A := by
  simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]

theorem frobNormSq_real_smul {m n : Type*} [Fintype m] [Fintype n] (r : ℝ) (A : Matrix m n ℂ) :
    frobNormSq ((r : ℂ) • A) = r ^ 2 * frobNormSq A := by
  rw [frobNormSq_smul, Complex.normSq_ofReal, sq]

/-- Column extraction $\mathbf{f}_j \in \mathbb{C}^m$ from a matrix $\mathbf{F}$. -/
def precoderCol {m n : Type*} (F : Matrix m n ℂ) (j : n) : m → ℂ := fun i ↦ F i j

theorem precoderCol_def {m n : Type*} (F : Matrix m n ℂ) (j : n) :
    precoderCol F j = fun i ↦ F i j := by rfl
@[simp] theorem precoderCol_apply {m n : Type*} (F : Matrix m n ℂ) (j : n) (i : m) :
    precoderCol F j i = F i j := by rfl

theorem conjTranspose_mulVec_apply {m n : Type*} [Fintype m] (F : Matrix m n ℂ) (v : m → ℂ)
    (j : n) : (Fᴴ *ᵥ v) j = vecInner (precoderCol F j) v := by rfl

theorem conjTranspose_mul_apply {m n p : Type*} [Fintype m] (A : Matrix m n ℂ) (B : Matrix m p ℂ)
    (i : n) (j : p) : (Aᴴ * B) i j = vecInner (precoderCol A i) (precoderCol B j) := by
  simp [Matrix.mul_apply, vecInner_apply]

theorem mulVec_eq_sum_smul_precoderCol {m n : Type*} [Fintype n] (F : Matrix m n ℂ) (s : n → ℂ) :
    F *ᵥ s = ∑ j : n, s j • precoderCol F j := by
  ext i; simp [Matrix.mulVec, dotProduct, precoderCol, mul_comm]

theorem frobNormSq_eq_sum_vecNormSq_col {m n : Type*} [Fintype m] [Fintype n] (F : Matrix m n ℂ) :
    frobNormSq F = ∑ j : n, vecNormSq (precoderCol F j) := by
  simp only [frobNormSq, vecNormSq, precoderCol]; exact Finset.sum_comm

theorem vecNormSq_conjTranspose_mulVec {m n : Type*} [Fintype m] [Fintype n] (F : Matrix m n ℂ)
    (v : m → ℂ) : vecNormSq (Fᴴ *ᵥ v) = ∑ j : n, Complex.normSq (vecInner v (precoderCol F j)) := by
  rw [vecNormSq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_mulVec_apply, ← star_vecInner v (precoderCol F j), Complex.star_def,
    Complex.normSq_conj]

/-- Submultiplicative Frobenius bound $\|\mathbf{A}\mathbf{v}\|^2 \le
\|\mathbf{A}\|_F^2 \|\mathbf{v}\|^2$. -/
theorem vecNormSq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    vecNormSq (A *ᵥ v) ≤ frobNormSq A * vecNormSq v := by
  rw [← frobNormSq_conjTranspose A, frobNormSq_eq_sum_vecNormSq_col, Finset.sum_mul, vecNormSq_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have happly : (A *ᵥ v) i = vecInner (precoderCol Aᴴ i) v := by
    rw [← conjTranspose_mulVec_apply, Matrix.conjTranspose_conjTranspose]
  rw [happly]
  exact normSq_vecInner_le (precoderCol Aᴴ i) v

/-- Rank-one outer product $\mathbf{u}\mathbf{v}^\mathrm{H}$ with $(i,j)$-entry
$u_i \overline{v_j}$. -/
def outerProd {m n : Type*} (u : m → ℂ) (v : n → ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

theorem outerProd_def {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    outerProd u v = Matrix.of fun i j ↦ u i * star (v j) := by rfl
@[simp] theorem outerProd_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (i : m) (j : n) :
    outerProd u v i j = u i * star (v j) := by rfl

theorem outerProd_eq_vecMulVec {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    outerProd u v = Matrix.vecMulVec u (star v) := by
  ext i j
  rfl
@[simp] theorem outerProd_conjTranspose {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    (outerProd u v)ᴴ = outerProd v u := by ext i j; simp [outerProd, mul_comm]

theorem outerProd_mulVec {m n : Type*} [Fintype n] (u : m → ℂ) (v x : n → ℂ) :
    outerProd u v *ᵥ x = (vecInner v x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outerProd_apply, Pi.smul_apply, smul_eq_mul,
    vecInner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem vecInner_outerProd_mulVec {m n : Type*} [Fintype m] [Fintype n] (w u : m → ℂ)
    (v x : n → ℂ) : vecInner w (outerProd u v *ᵥ x) = vecInner w u * vecInner v x := by
  rw [outerProd_mulVec, vecInner_smul_right, mul_comm]

theorem frobNormSq_outerProd {m n : Type*} [Fintype m] [Fintype n] (u : m → ℂ) (v : n → ℂ) :
    frobNormSq (outerProd u v) = vecNormSq u * vecNormSq v := by
  simp only [frobNormSq, outerProd_apply, map_mul, Complex.star_def, Complex.normSq_conj,
    ← Finset.mul_sum, ← Finset.sum_mul, vecNormSq]

theorem trace_outerProd {n : Type*} [Fintype n] (u v : n → ℂ) :
    Matrix.trace (outerProd u v) = vecInner v u := by
  simp only [Matrix.trace, Matrix.diag_apply, outerProd_apply, vecInner_apply, mul_comm]

/-- Column-major matrix vectorization $\mathrm{vec}(\mathbf{A}) \in \mathbb{C}^{n \times m}$
indexed by `(col, row)` so that $\mathrm{vec}(\mathbf{A})$ aligns with Mathlib's Kronecker
product `B ⊗ₖ C` on `(n × m)`. -/
def vecMat {m n : Type*} (A : Matrix m n ℂ) : n × m → ℂ := fun p ↦ A p.2 p.1

theorem vecMat_def {m n : Type*} (A : Matrix m n ℂ) : vecMat A = fun p ↦ A p.2 p.1 := by rfl
@[simp] theorem vecMat_apply {m n : Type*} (A : Matrix m n ℂ) (j : n) (i : m) :
    vecMat A (j, i) = A i j := by rfl

theorem vecInner_vecMat {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    vecInner (vecMat A) (vecMat B) = Matrix.trace (Aᴴ * B) := by
  simp only [vecInner_apply, Fintype.sum_prod_type, vecMat_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem vecNormSq_vecMat {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    vecNormSq (vecMat A) = frobNormSq A := by
  simp only [vecNormSq_def, Fintype.sum_prod_type, vecMat_apply, frobNormSq_def]
  exact Finset.sum_comm

/-- Hermitian quadratic form equals its real part coerced to $\mathbb{C}$. -/
theorem vecInner_hermitian_mulVec_eq_ofReal_re {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (v : n → ℂ) :
    vecInner v (M *ᵥ v) = ((vecInner v (M *ᵥ v)).re : ℂ) := by
  have hstar : star (vecInner v (M *ᵥ v)) = vecInner v (M *ᵥ v) := by
    rw [star_vecInner, vecInner_mulVec, hM.eq]
  have him : (vecInner v (M *ᵥ v)).im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  apply Complex.ext <;> simp [him]

/-- Canonical Mathlib `Matrix.PosDef` bridge: strict positivity of $\Re(\mathbf{x}^\mathrm{H}
\mathbf{M}\mathbf{x})$ for $\mathbf{x} \neq \mathbf{0}$. -/
theorem posDef_vecInner_re_pos {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : M.PosDef)
    {x : n → ℂ} (hx : x ≠ 0) : 0 < (vecInner x (M *ᵥ x)).re :=
  hM.re_dotProduct_pos hx

/-- Canonical Mathlib `Matrix.PosSemidef` bridge: nonnegativity of $\Re(\mathbf{x}^\mathrm{H}
\mathbf{M}\mathbf{x})$. -/
theorem posSemidef_vecInner_re_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (x : n → ℂ) : 0 ≤ (vecInner x (M *ᵥ x)).re :=
  hM.re_dotProduct_nonneg x

/-- A positive-definite matrix over $\mathbb{C}$ has a unit determinant. -/
theorem posDef_isUnit_det {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosDef) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

/-- Channel Gram matrix $\mathbf{H}^\mathrm{H}\mathbf{H}$. -/
def gramMatrix {m n : Type*} [Fintype m] (H : Matrix m n ℂ) : Matrix n n ℂ := Hᴴ * H

theorem gramMatrix_def {m n : Type*} [Fintype m] (H : Matrix m n ℂ) : gramMatrix H = Hᴴ * H := by
  rfl

@[simp] theorem gramMatrix_conjTranspose {m n : Type*} [Fintype m] (H : Matrix m n ℂ) :
    (gramMatrix H)ᴴ = gramMatrix H := by simp [gramMatrix, Matrix.conjTranspose_mul]

theorem gramMatrix_isHermitian {m n : Type*} [Fintype m] (H : Matrix m n ℂ) :
    (gramMatrix H).IsHermitian := gramMatrix_conjTranspose H

theorem gramMatrix_posSemidef {m n : Type*} [Fintype m] [Finite n] (H : Matrix m n ℂ) :
    (gramMatrix H).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self H

/-- An invertible Gram matrix $\mathbf{H}^\mathrm{H}\mathbf{H}$ is automatically positive
definite (`Matrix.PosDef`). -/
theorem gramMatrix_posDef_of_isUnit_det {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℂ} (hH : IsUnit (gramMatrix H).det) : (gramMatrix H).PosDef :=
  (gramMatrix_posSemidef H).posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hH)

/-- For any non-empty full-column-rank channel matrix $\mathbf{H}$,
$\Re(\mathrm{tr}((\mathbf{H}^\mathrm{H}\mathbf{H})^{-1})) > 0$. -/
theorem trace_gramMatrix_inv_re_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix m n ℂ} (hH : IsUnit (gramMatrix H).det) :
    0 < (Matrix.trace (gramMatrix H)⁻¹).re := by
  have hinv : (gramMatrix H)⁻¹.PosDef := (gramMatrix_posDef_of_isUnit_det hH).inv
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hdiag : (gramMatrix H)⁻¹.diag i =
      vecInner (Pi.single i (1 : ℂ)) ((gramMatrix H)⁻¹ *ᵥ Pi.single i (1 : ℂ)) := by
    simp [Matrix.diag, vecInner, Matrix.mulVec_single]
  rw [hdiag]
  exact hinv.re_dotProduct_pos (by
    intro h0
    have := congrFun h0 i
    simp at this)

/-- Unit-norm array steering vector condition $\|\mathbf{a}\|^2 = 1$. -/
def IsUnitSteering {n : Type*} [Fintype n] (a : n → ℂ) : Prop := vecNormSq a = 1

theorem isUnitSteering_iff {n : Type*} [Fintype n] {a : n → ℂ} :
    IsUnitSteering a ↔ vecNormSq a = 1 := by rfl
theorem IsUnitSteering.vecNormSq_eq_one {n : Type*} [Fintype n] {a : n → ℂ}
    (ha : IsUnitSteering a) : vecNormSq a = 1 := ha
theorem IsUnitSteering.vecInner_self {n : Type*} [Fintype n] {a : n → ℂ}
    (ha : IsUnitSteering a) : vecInner a a = 1 := by
  rw [vecInner_self_eq_ofReal, ha.vecNormSq_eq_one, Complex.ofReal_one]
theorem IsUnitSteering.ne_zero {n : Type*} [Fintype n] {a : n → ℂ} (ha : IsUnitSteering a) :
    a ≠ 0 := by rw [← vecNormSq_pos_iff, ha.vecNormSq_eq_one]; exact zero_lt_one

theorem isUnitSteering_iff_norm_toLp {n : Type*} [Fintype n] (a : n → ℂ) :
    IsUnitSteering a ↔ ‖WithLp.toLp 2 a‖ = 1 := by
  rw [isUnitSteering_iff, vecNormSq_eq_norm_sq_toLp]
  constructor
  · intro h
    have hnn : 0 ≤ ‖WithLp.toLp 2 a‖ := norm_nonneg _
    nlinarith
  · intro h
    rw [h, one_pow]

/-- Uniform linear array (ULA) steering vector
$\mathbf{a}(\theta) = \frac{1}{\sqrt{N}}[1, e^{j 2\pi \frac{d}{\lambda}\sin\theta}, \ldots,
e^{j 2\pi \frac{d}{\lambda}(N-1)\sin\theta}]^\mathrm{T}$. -/
noncomputable def ulaSteering (N : ℕ) (dOverLambda θ : ℝ) : Fin N → ℂ :=
  fun m ↦
    ((1 / Real.sqrt N : ℝ) : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * dOverLambda * (m : ℝ) * Real.sin θ))

theorem ulaSteering_def (N : ℕ) (dOverLambda θ : ℝ) :
    ulaSteering N dOverLambda θ =
      fun m : Fin N ↦
        ((1 / Real.sqrt N : ℝ) : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * dOverLambda * (m : ℝ) * Real.sin θ)) := by
  rfl

@[simp] theorem ulaSteering_apply (N : ℕ) (dOverLambda θ : ℝ) (m : Fin N) :
    ulaSteering N dOverLambda θ m =
      ((1 / Real.sqrt N : ℝ) : ℂ) *
        Complex.exp (Complex.I * (2 * Real.pi * dOverLambda * (m : ℝ) * Real.sin θ)) := by
  rfl

/-- Every ULA steering vector with $N > 0$ antennas has unit Euclidean norm. -/
theorem isUnitSteering_ulaSteering {N : ℕ} (hN : 0 < N) (dOverLambda θ : ℝ) :
    IsUnitSteering (ulaSteering N dOverLambda θ) := by
  rw [isUnitSteering_iff, vecNormSq_def]
  have hterm : ∀ m : Fin N, Complex.normSq (ulaSteering N dOverLambda θ m) = 1 / (N : ℝ) := by
    intro m
    rw [ulaSteering_apply, map_mul, Complex.normSq_ofReal]
    have hexp :
        Complex.normSq
            (Complex.exp (Complex.I * (2 * Real.pi * dOverLambda * (m : ℝ) * Real.sin θ))) = 1 := by
      have hcast :
          Complex.I * (2 * Real.pi * dOverLambda * (m : ℝ) * Real.sin θ) =
            ((2 * Real.pi * dOverLambda * (m : ℝ) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hcast, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [hexp, mul_one, one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hN0]

/-! ### Section II.A — Transmitted Symbol Vector, Unified Precoder, and SV Channel -/

/-- Joint transmitted symbol vector $\mathbf{s} = [\mathbf{s}_c^\mathrm{T},
\mathbf{s}_R^\mathrm{T}]^\mathrm{T}$ indexing $K$ communication streams and $N_{s,R} = N_s - K$
dedicated sensing streams over `Fin K ⊕ Fin NsR`. -/
def jointSymbol {K NsR : ℕ} (sc : Fin K → ℂ) (sR : Fin NsR → ℂ) : Fin K ⊕ Fin NsR → ℂ :=
  Sum.elim sc sR

theorem jointSymbol_def {K NsR : ℕ} (sc : Fin K → ℂ) (sR : Fin NsR → ℂ) :
    jointSymbol sc sR = Sum.elim sc sR := by rfl
@[simp] theorem jointSymbol_inl {K NsR : ℕ} (sc : Fin K → ℂ) (sR : Fin NsR → ℂ) (k : Fin K) :
    jointSymbol sc sR (Sum.inl k) = sc k := by rfl
@[simp] theorem jointSymbol_inr {K NsR : ℕ} (sc : Fin K → ℂ) (sR : Fin NsR → ℂ) (j : Fin NsR) :
    jointSymbol sc sR (Sum.inr j) = sR j := by rfl

/-- Unified transmit precoder $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R] \in
\mathbb{C}^{N_t \times (K + N_{s,R})}$ assembled from its communication and sensing blocks. -/
def precoderMatrix {Nt K NsR : ℕ} (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ :=
  Matrix.of fun m j ↦ match j with | Sum.inl k => Fc m k | Sum.inr r => FR m r

/-- Communication precoder block $\mathbf{F}_c \in \mathbb{C}^{N_t \times K}$ extracted from a
unified precoder $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$. -/
def commBlock {Nt K NsR : ℕ} (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) :
    Matrix (Fin Nt) (Fin K) ℂ :=
  Matrix.of fun m k ↦ F m (Sum.inl k)

/-- Dedicated sensing precoder block $\mathbf{F}_R \in \mathbb{C}^{N_t \times N_{s,R}}$ extracted
from a unified precoder $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$. -/
def radarBlock {Nt K NsR : ℕ} (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) :
    Matrix (Fin Nt) (Fin NsR) ℂ :=
  Matrix.of fun m r ↦ F m (Sum.inr r)

@[simp] theorem precoderMatrix_apply_inl {Nt K NsR : ℕ} (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (m : Fin Nt) (k : Fin K) :
    precoderMatrix Fc FR m (Sum.inl k) = Fc m k := by rfl
@[simp] theorem precoderMatrix_apply_inr {Nt K NsR : ℕ} (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (m : Fin Nt) (r : Fin NsR) :
    precoderMatrix Fc FR m (Sum.inr r) = FR m r := by rfl
@[simp] theorem commBlock_apply {Nt K NsR : ℕ} (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ)
    (m : Fin Nt) (k : Fin K) : commBlock F m k = F m (Sum.inl k) := by rfl
@[simp] theorem radarBlock_apply {Nt K NsR : ℕ} (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ)
    (m : Fin Nt) (r : Fin NsR) : radarBlock F m r = F m (Sum.inr r) := by rfl

@[simp] theorem commBlock_precoderMatrix {Nt K NsR : ℕ} (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) : commBlock (precoderMatrix Fc FR) = Fc := by
  ext m k; rfl
@[simp] theorem radarBlock_precoderMatrix {Nt K NsR : ℕ} (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) : radarBlock (precoderMatrix Fc FR) = FR := by
  ext m r; rfl
@[simp] theorem precoderMatrix_commBlock_radarBlock {Nt K NsR : ℕ}
    (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) :
    precoderMatrix (commBlock F) (radarBlock F) = F := by
  ext m (k | r) <;> rfl

/-- Squared Frobenius norm of $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$ splits additively as
$\|\mathbf{F}\|_F^2 = \|\mathbf{F}_c\|_F^2 + \|\mathbf{F}_R\|_F^2$. -/
theorem frobNormSq_eq_commBlock_add_radarBlock {Nt K NsR : ℕ}
    (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) :
    frobNormSq F = frobNormSq (commBlock F) + frobNormSq (radarBlock F) := by
  simp only [frobNormSq_def, Fintype.sum_sum_type, Finset.sum_add_distrib, commBlock_apply,
    radarBlock_apply]

theorem frobNormSq_precoderMatrix {Nt K NsR : ℕ} (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) :
    frobNormSq (precoderMatrix Fc FR) = frobNormSq Fc + frobNormSq FR := by
  simpa using frobNormSq_eq_commBlock_add_radarBlock (precoderMatrix Fc FR)

/-- Block matrix-vector product $\mathbf{F}\mathbf{s} = \mathbf{F}_c\mathbf{s}_c +
\mathbf{F}_R\mathbf{s}_R$ for $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$ and
$\mathbf{s} = [\mathbf{s}_c^\mathrm{T}, \mathbf{s}_R^\mathrm{T}]^\mathrm{T}$. -/
theorem mulVec_jointSymbol {Nt K NsR : ℕ} (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ)
    (sc : Fin K → ℂ) (sR : Fin NsR → ℂ) :
    F *ᵥ jointSymbol sc sR = commBlock F *ᵥ sc + radarBlock F *ᵥ sR := by
  ext m
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, jointSymbol, commBlock, radarBlock]

/-- Saleh-Valenzuela multi-path mmWave channel vector
$\mathbf{h}_{c,k} = \sqrt{N_t / N_p} \sum_{i=1}^{N_p} \beta_{k,i}^{(t)}
\mathbf{a}_T(\phi_{k,i}^{(t)})$. -/
noncomputable def svChannel {Nt Np : ℕ} (β : Fin Np → ℂ) (aT : Fin Np → Fin Nt → ℂ) :
    Fin Nt → ℂ :=
  fun m ↦ (Real.sqrt ((Nt : ℝ) / (Np : ℝ)) : ℂ) * ∑ i : Fin Np, β i * aT i m

theorem svChannel_def {Nt Np : ℕ} (β : Fin Np → ℂ) (aT : Fin Np → Fin Nt → ℂ) :
    svChannel β aT =
      fun m ↦ (Real.sqrt ((Nt : ℝ) / (Np : ℝ)) : ℂ) * ∑ i : Fin Np, β i * aT i m := by rfl
@[simp] theorem svChannel_apply {Nt Np : ℕ} (β : Fin Np → ℂ) (aT : Fin Np → Fin Nt → ℂ)
    (m : Fin Nt) :
    svChannel β aT m =
      (Real.sqrt ((Nt : ℝ) / (Np : ℝ)) : ℂ) * ∑ i : Fin Np, β i * aT i m := by rfl

theorem svChannel_eq_smul_sum {Nt Np : ℕ} (β : Fin Np → ℂ) (aT : Fin Np → Fin Nt → ℂ) :
    svChannel β aT = (Real.sqrt ((Nt : ℝ) / (Np : ℝ)) : ℂ) • ∑ i : Fin Np, β i • aT i := by
  ext m; simp [svChannel, Finset.sum_apply]

theorem vecInner_svChannel {Nt Np : ℕ} (β : Fin Np → ℂ) (aT : Fin Np → Fin Nt → ℂ)
    (f : Fin Nt → ℂ) :
    vecInner (svChannel β aT) f =
      (Real.sqrt ((Nt : ℝ) / (Np : ℝ)) : ℂ) * ∑ i : Fin Np, star (β i) * vecInner (aT i) f := by
  rw [svChannel_eq_smul_sum, vecInner_smul_left, Complex.star_def, Complex.conj_ofReal,
    vecInner_sum_left]
  refine congrArg ((Real.sqrt ((Nt : ℝ) / (Np : ℝ)) : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecInner_smul_left]; rfl

/-! ### Section II.B — Communication Signal Model and User SINR -/

/-- Downlink received baseband signal $y_{c,k} = \mathbf{h}_{c,k}^\mathrm{H}\mathbf{F}\mathbf{s} +
n_c$ at the $k$-th single-antenna UE, where $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$. -/
def commReceivedSignal {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (sc : Fin K → ℂ) (sR : Fin NsR → ℂ) (nc : ℂ) : ℂ :=
  vecInner hck (Fc *ᵥ sc + FR *ᵥ sR) + nc

theorem commReceivedSignal_def {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (sc : Fin K → ℂ) (sR : Fin NsR → ℂ) (nc : ℂ) :
    commReceivedSignal hck Fc FR sc sR nc = vecInner hck (Fc *ᵥ sc + FR *ᵥ sR) + nc := by rfl

/-- Equivalence $y_{c,k} = \mathbf{h}_{c,k}^\mathrm{H}(\mathbf{F}\mathbf{s}) + n_c$ on the unified
precoder $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$. -/
theorem commReceivedSignal_eq_precoderMatrix {Nt K NsR : ℕ} (hck : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) (sc : Fin K → ℂ) (sR : Fin NsR → ℂ) (nc : ℂ) :
    commReceivedSignal hck (commBlock F) (radarBlock F) sc sR nc =
      vecInner hck (F *ᵥ jointSymbol sc sR) + nc := by
  rw [commReceivedSignal_def, mulVec_jointSymbol]

/-- Decomposition of $y_{c,k}$ into desired signal, multi-user interference, sensing interference,
and noise. -/
theorem commReceivedSignal_decomp {Nt K NsR : ℕ} (hck : Fin Nt → ℂ)
    (Fc : Matrix (Fin Nt) (Fin K) ℂ) (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (sc : Fin K → ℂ)
    (sR : Fin NsR → ℂ) (nc : ℂ) (k : Fin K) :
    commReceivedSignal hck Fc FR sc sR nc =
      sc k * vecInner hck (precoderCol Fc k) +
        (∑ i ∈ Finset.univ.erase k, sc i * vecInner hck (precoderCol Fc i)) +
        vecInner hck (FR *ᵥ sR) + nc := by
  classical
  rw [commReceivedSignal_def, vecInner_add_right, mulVec_eq_sum_smul_precoderCol Fc sc,
    vecInner_sum_right]
  have hsum : (∑ i : Fin K, vecInner hck (sc i • precoderCol Fc i)) =
      sc k * vecInner hck (precoderCol Fc k) +
        ∑ i ∈ Finset.univ.erase k, sc i * vecInner hck (precoderCol Fc i) := by
    simp only [vecInner_smul_right]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ sc i * vecInner hck (precoderCol Fc i))
      (Finset.mem_univ k)]
  rw [hsum]

/-- Desired signal power $|\mathbf{h}_{c,k}^\mathrm{H}\mathbf{f}_{c,k}|^2$ at the $k$-th UE. -/
def desiredCommPower {Nt K : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    ℝ := Complex.normSq (vecInner hck (precoderCol Fc k))

theorem desiredCommPower_def {Nt K : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (k : Fin K) : desiredCommPower hck Fc k = Complex.normSq (vecInner hck (precoderCol Fc k)) := by
  rfl

theorem desiredCommPower_nonneg {Nt K : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (k : Fin K) : 0 ≤ desiredCommPower hck Fc k := Complex.normSq_nonneg _

/-- Multi-user interference power $\sum_{i \neq k} |\mathbf{h}_{c,k}^\mathrm{H}\mathbf{f}_{c,i}|^2$
at the $k$-th UE. -/
def multiUserInterference {Nt K : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (k : Fin K) : ℝ :=
  ∑ i ∈ Finset.univ.erase k, Complex.normSq (vecInner hck (precoderCol Fc i))

theorem multiUserInterference_def {Nt K : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (k : Fin K) :
    multiUserInterference hck Fc k =
      ∑ i ∈ Finset.univ.erase k, Complex.normSq (vecInner hck (precoderCol Fc i)) := by rfl

theorem multiUserInterference_nonneg {Nt K : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (k : Fin K) : 0 ≤ multiUserInterference hck Fc k :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Dedicated sensing interference power $\|\mathbf{h}_{c,k}^\mathrm{H}\mathbf{F}_R\|^2$ at the
$k$-th UE. -/
def sensingInterference {Nt NsR : ℕ} (hck : Fin Nt → ℂ) (FR : Matrix (Fin Nt) (Fin NsR) ℂ) : ℝ :=
  vecNormSq (FRᴴ *ᵥ hck)

theorem sensingInterference_def {Nt NsR : ℕ} (hck : Fin Nt → ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) : sensingInterference hck FR = vecNormSq (FRᴴ *ᵥ hck) := by
  rfl

theorem sensingInterference_nonneg {Nt NsR : ℕ} (hck : Fin Nt → ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) : 0 ≤ sensingInterference hck FR := vecNormSq_nonneg _

@[simp] theorem sensingInterference_zero {Nt NsR : ℕ} (hck : Fin Nt → ℂ) :
    sensingInterference hck (0 : Matrix (Fin Nt) (Fin NsR) ℂ) = 0 := by simp [sensingInterference]

theorem desiredCommPower_add_multiUserInterference {Nt K : ℕ} (hck : Fin Nt → ℂ)
    (Fc : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    desiredCommPower hck Fc k + multiUserInterference hck Fc k = vecNormSq (Fcᴴ *ᵥ hck) := by
  rw [desiredCommPower_def, multiUserInterference_def, vecNormSq_conjTranspose_mulVec]
  exact Finset.add_sum_erase Finset.univ
    (fun i ↦ Complex.normSq (vecInner hck (precoderCol Fc i))) (Finset.mem_univ k)

/-- Total interference-plus-noise power at the $k$-th UE. -/
def commInterferencePlusNoise {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (σcSq : ℝ) (k : Fin K) : ℝ :=
  multiUserInterference hck Fc k + sensingInterference hck FR + σcSq

theorem commInterferencePlusNoise_def {Nt K NsR : ℕ} (hck : Fin Nt → ℂ)
    (Fc : Matrix (Fin Nt) (Fin K) ℂ) (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (σcSq : ℝ) (k : Fin K) :
    commInterferencePlusNoise hck Fc FR σcSq k =
      multiUserInterference hck Fc k + sensingInterference hck FR + σcSq := by rfl

theorem commInterferencePlusNoise_nonneg {Nt K NsR : ℕ} (hck : Fin Nt → ℂ)
    (Fc : Matrix (Fin Nt) (Fin K) ℂ) (FR : Matrix (Fin Nt) (Fin NsR) ℂ) {σcSq : ℝ} (hσ : 0 ≤ σcSq)
    (k : Fin K) : 0 ≤ commInterferencePlusNoise hck Fc FR σcSq k := by
  have h1 := multiUserInterference_nonneg hck Fc k
  have h2 := sensingInterference_nonneg hck FR
  unfold commInterferencePlusNoise; linarith

theorem commInterferencePlusNoise_pos {Nt K NsR : ℕ} (hck : Fin Nt → ℂ)
    (Fc : Matrix (Fin Nt) (Fin K) ℂ) (FR : Matrix (Fin Nt) (Fin NsR) ℂ) {σcSq : ℝ} (hσ : 0 < σcSq)
    (k : Fin K) : 0 < commInterferencePlusNoise hck Fc FR σcSq k := by
  have h1 := multiUserInterference_nonneg hck Fc k
  have h2 := sensingInterference_nonneg hck FR
  unfold commInterferencePlusNoise; linarith

/-- Received signal-to-interference-plus-noise ratio $\gamma_k(\mathbf{F})$ at the $k$-th UE. -/
noncomputable def ueSINR {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (σcSq : ℝ) (k : Fin K) : ℝ :=
  desiredCommPower hck Fc k / commInterferencePlusNoise hck Fc FR σcSq k

theorem ueSINR_def {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (σcSq : ℝ) (k : Fin K) :
    ueSINR hck Fc FR σcSq k =
      desiredCommPower hck Fc k / commInterferencePlusNoise hck Fc FR σcSq k := by rfl

theorem ueSINR_nonneg {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (Fc : Matrix (Fin Nt) (Fin K) ℂ)
    (FR : Matrix (Fin Nt) (Fin NsR) ℂ) {σcSq : ℝ} (hσ : 0 ≤ σcSq) (k : Fin K) :
    0 ≤ ueSINR hck Fc FR σcSq k :=
  div_nonneg (desiredCommPower_nonneg hck Fc k) (commInterferencePlusNoise_nonneg hck Fc FR hσ k)

theorem ueSINR_of_zero_interference {Nt K NsR : ℕ} (hck : Fin Nt → ℂ)
    (Fc : Matrix (Fin Nt) (Fin K) ℂ) (FR : Matrix (Fin Nt) (Fin NsR) ℂ) (σcSq : ℝ) (k : Fin K)
    (hMUI : multiUserInterference hck Fc k = 0) (hSI : sensingInterference hck FR = 0) :
    ueSINR hck Fc FR σcSq k = Complex.normSq (vecInner hck (precoderCol Fc k)) / σcSq := by
  rw [ueSINR_def, desiredCommPower_def, commInterferencePlusNoise_def, hMUI, hSI, add_zero,
    zero_add]

/-! ### Section II.C — Radar Signal Model, Hybrid Receiver, Covariance, and SCNR -/

/-- Baseband probing signal $y_t = \mathbf{a}_T^\mathrm{H}(\phi_t)\mathbf{F}\mathbf{s}$ at the
sensing target. -/
def targetBasebandSignal {Nt : ℕ} {Ns : Type*} [Fintype Ns] (aTt : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (s : Ns → ℂ) : ℂ := vecInner aTt (F *ᵥ s)

theorem targetBasebandSignal_def {Nt : ℕ} {Ns : Type*} [Fintype Ns] (aTt : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (s : Ns → ℂ) :
    targetBasebandSignal aTt F s = vecInner aTt (F *ᵥ s) := by rfl

theorem targetBasebandSignal_eq_sum {Nt : ℕ} {Ns : Type*} [Fintype Ns] (aTt : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (s : Ns → ℂ) :
    targetBasebandSignal aTt F s = ∑ j : Ns, s j * vecInner aTt (precoderCol F j) := by
  rw [targetBasebandSignal_def, mulVec_eq_sum_smul_precoderCol, vecInner_sum_right]
  exact Finset.sum_congr rfl fun j _ ↦ vecInner_smul_right _ _ _

/-- Rank-one bistatic array response matrix $\mathbf{a}_R(\phi^{(r)})\mathbf{a}_T^\mathrm{H}(\phi)
\in \mathbb{C}^{N_r \times N_t}$. -/
def responseMatrix {Nr Nt : ℕ} (aR : Fin Nr → ℂ) (aT : Fin Nt → ℂ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  outerProd aR aT

theorem responseMatrix_def {Nr Nt : ℕ} (aR : Fin Nr → ℂ) (aT : Fin Nt → ℂ) :
    responseMatrix aR aT = outerProd aR aT := by rfl
@[simp] theorem responseMatrix_apply {Nr Nt : ℕ} (aR : Fin Nr → ℂ) (aT : Fin Nt → ℂ) (i : Fin Nr)
    (j : Fin Nt) : responseMatrix aR aT i j = aR i * star (aT j) := by rfl
@[simp] theorem responseMatrix_conjTranspose {Nr Nt : ℕ} (aR : Fin Nr → ℂ) (aT : Fin Nt → ℂ) :
    (responseMatrix aR aT)ᴴ = responseMatrix aT aR := outerProd_conjTranspose aR aT

theorem responseMatrix_mulVec {Nr Nt : ℕ} (aR : Fin Nr → ℂ) (aT x : Fin Nt → ℂ) :
    responseMatrix aR aT *ᵥ x = (vecInner aT x) • aR := outerProd_mulVec aR aT x

theorem responseMatrix_conjTranspose_mulVec {Nr Nt : ℕ} (aR : Fin Nr → ℂ) (aT : Fin Nt → ℂ)
    (y : Fin Nr → ℂ) : (responseMatrix aR aT)ᴴ *ᵥ y = (vecInner aR y) • aT := by
  rw [responseMatrix_conjTranspose, responseMatrix_mulVec]

theorem frobNormSq_responseMatrix {Nr Nt : ℕ} (aR : Fin Nr → ℂ) (aT : Fin Nt → ℂ) :
    frobNormSq (responseMatrix aR aT) = vecNormSq aR * vecNormSq aT := frobNormSq_outerProd aR aT

theorem frobNormSq_responseMatrix_of_unit {Nr Nt : ℕ} {aR : Fin Nr → ℂ} {aT : Fin Nt → ℂ}
    (haR : IsUnitSteering aR) (haT : IsUnitSteering aT) :
    frobNormSq (responseMatrix aR aT) = 1 := by
  rw [frobNormSq_responseMatrix, haR.vecNormSq_eq_one, haT.vecNormSq_eq_one, mul_one]

/-- Radar echo $\mathbf{y}_{R,0} = \sum_{l=1}^L \epsilon_{c,l}\mathbf{A}_{c,l}\mathbf{F}\mathbf{s}
+ \mathbf{n}_R$ under $\mathcal{H}_0$. -/
def echoH0 {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] (εc : Fin L → ℂ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (s : Ns → ℂ)
    (nR : Fin Nr → ℂ) : Fin Nr → ℂ :=
  (∑ l : Fin L, εc l • (Ac l *ᵥ (F *ᵥ s))) + nR

theorem echoH0_def {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] (εc : Fin L → ℂ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (s : Ns → ℂ)
    (nR : Fin Nr → ℂ) :
    echoH0 εc Ac F s nR = (∑ l : Fin L, εc l • (Ac l *ᵥ (F *ᵥ s))) + nR := by rfl

/-- Radar echo $\mathbf{y}_R = \epsilon_s \mathbf{A}_R \mathbf{F}\mathbf{s} + \mathbf{y}_{R,0}$
under $\mathcal{H}_1$. -/
def echoH1 {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] (εs : ℂ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ)
    (εc : Fin L → ℂ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (F : Matrix (Fin Nt) Ns ℂ)
    (s : Ns → ℂ) (nR : Fin Nr → ℂ) : Fin Nr → ℂ :=
  εs • (AR *ᵥ (F *ᵥ s)) + echoH0 εc Ac F s nR

theorem echoH1_def {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] (εs : ℂ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (εc : Fin L → ℂ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (s : Ns → ℂ) (nR : Fin Nr → ℂ) :
    echoH1 εs AR εc Ac F s nR = εs • (AR *ᵥ (F *ᵥ s)) + echoH0 εc Ac F s nR := by rfl

@[simp] theorem echoH1_sub_echoH0 {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] (εs : ℂ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (εc : Fin L → ℂ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (s : Ns → ℂ) (nR : Fin Nr → ℂ) :
    echoH1 εs AR εc Ac F s nR - echoH0 εc Ac F s nR = εs • (AR *ᵥ (F *ᵥ s)) :=
  add_sub_cancel_right _ _

@[simp] theorem echoH1_zero_target {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (εc : Fin L → ℂ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (s : Ns → ℂ) (nR : Fin Nr → ℂ) :
    echoH1 0 AR εc Ac F s nR = echoH0 εc Ac F s nR := by simp [echoH1]

/-- Effective digital baseband processor $\mathbf{w} = \mathbf{W}_{BB}\mathbf{w}_d$. -/
def effectiveDigitalProcessor {Nrf : ℕ} {Ns : Type*} [Fintype Ns] (WBB : Matrix (Fin Nrf) Ns ℂ)
    (wd : Ns → ℂ) : Fin Nrf → ℂ := WBB *ᵥ wd

theorem effectiveDigitalProcessor_def {Nrf : ℕ} {Ns : Type*} [Fintype Ns]
    (WBB : Matrix (Fin Nrf) Ns ℂ) (wd : Ns → ℂ) :
    effectiveDigitalProcessor WBB wd = WBB *ᵥ wd := by rfl

/-- Scalar output $x_o = \mathbf{w}_d^\mathrm{H}\mathbf{W}_{BB}^\mathrm{H}
\mathbf{W}_{RF}^\mathrm{H}\mathbf{y}_R$ of the TMT hybrid receiver. -/
def hybridReceiverOutput {Nr Nrf : ℕ} {Ns : Type*} [Fintype Ns] (wd : Ns → ℂ)
    (WBB : Matrix (Fin Nrf) Ns ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (yR : Fin Nr → ℂ) : ℂ :=
  vecInner wd (WBBᴴ *ᵥ (WRFᴴ *ᵥ yR))

theorem hybridReceiverOutput_def {Nr Nrf : ℕ} {Ns : Type*} [Fintype Ns] (wd : Ns → ℂ)
    (WBB : Matrix (Fin Nrf) Ns ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (yR : Fin Nr → ℂ) :
    hybridReceiverOutput wd WBB WRF yR = vecInner wd (WBBᴴ *ᵥ (WRFᴴ *ᵥ yR)) := by rfl

theorem hybridReceiverOutput_eq_effective {Nr Nrf : ℕ} {Ns : Type*} [Fintype Ns] (wd : Ns → ℂ)
    (WBB : Matrix (Fin Nrf) Ns ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (yR : Fin Nr → ℂ) :
    hybridReceiverOutput wd WBB WRF yR =
      vecInner (effectiveDigitalProcessor WBB wd) (WRFᴴ *ᵥ yR) := by
  rw [hybridReceiverOutput_def, vecInner_conjTranspose_mulVec, effectiveDigitalProcessor_def]

theorem hybridReceiverOutput_eq_vecInner_mulVec {Nr Nrf : ℕ} {Ns : Type*} [Fintype Ns]
    (wd : Ns → ℂ) (WBB : Matrix (Fin Nrf) Ns ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (yR : Fin Nr → ℂ) :
    hybridReceiverOutput wd WBB WRF yR =
      vecInner (WRF *ᵥ effectiveDigitalProcessor WBB wd) yR := by
  rw [hybridReceiverOutput_eq_effective, vecInner_conjTranspose_mulVec]

/-- Received target echo power $\mathcal{P}_S(\mathbf{w}, \mathbf{W}_{RF}, \mathbf{F}) =
\sigma_t^2 \|\mathbf{F}^\mathrm{H}\mathbf{A}_R^\mathrm{H}\mathbf{W}_{RF}\mathbf{w}\|^2$. -/
def radarSignalPower {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σtSq : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : ℝ :=
  σtSq * vecNormSq (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w)))

theorem radarSignalPower_def {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σtSq : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    radarSignalPower σtSq AR w WRF F = σtSq * vecNormSq (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w))) := by rfl

theorem radarSignalPower_quadratic_eq {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns]
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    (vecInner w (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w))))))).re =
      vecNormSq (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w))) := by
  rw [vecInner_conjTranspose_mulVec, vecInner_mulVec, vecInner_mulVec, vecInner_self_re]

theorem radarSignalPower_eq_quadratic {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σtSq : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    radarSignalPower σtSq AR w WRF F =
      σtSq * (vecInner w (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w))))))).re := by
  rw [radarSignalPower_def, radarSignalPower_quadratic_eq]

theorem radarSignalPower_nonneg {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] {σtSq : ℝ}
    (hσ : 0 ≤ σtSq) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    0 ≤ radarSignalPower σtSq AR w WRF F := mul_nonneg hσ (vecNormSq_nonneg _)

/-- Received clutter power $\sum_{l=1}^L \sigma_{c,l}^2 \|\mathbf{F}^\mathrm{H}
\mathbf{A}_{c,l}^\mathrm{H}\mathbf{W}_{RF}\mathbf{w}\|^2$. -/
def radarClutterPower {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σcSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : ℝ :=
  ∑ l : Fin L, σcSq l * vecNormSq (Fᴴ *ᵥ ((Ac l)ᴴ *ᵥ (WRF *ᵥ w)))

theorem radarClutterPower_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σcSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    radarClutterPower σcSq Ac w WRF F =
      ∑ l : Fin L, σcSq l * vecNormSq (Fᴴ *ᵥ ((Ac l)ᴴ *ᵥ (WRF *ᵥ w))) := by rfl

theorem radarClutterPower_nonneg {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] {σcSq : Fin L → ℝ}
    (hσ : ∀ l : Fin L, 0 ≤ σcSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    0 ≤ radarClutterPower σcSq Ac w WRF F :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (hσ l) (vecNormSq_nonneg _)

/-- Received thermal noise power $\sigma_n^2 \|\mathbf{W}_{RF}\mathbf{w}\|^2$. -/
def radarNoisePower {Nr Nrf : ℕ} (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) : ℝ := σnSq * vecNormSq (WRF *ᵥ w)

theorem radarNoisePower_def {Nr Nrf : ℕ} (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) :
    radarNoisePower σnSq w WRF = σnSq * vecNormSq (WRF *ᵥ w) := by rfl

theorem radarNoisePower_eq_quadratic {Nr Nrf : ℕ} (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) :
    radarNoisePower σnSq w WRF = σnSq * (vecInner w (WRFᴴ *ᵥ (WRF *ᵥ w))).re := by
  rw [radarNoisePower_def, vecInner_conjTranspose_mulVec, vecInner_self_re]

theorem radarNoisePower_nonneg {Nr Nrf : ℕ} {σnSq : ℝ} (hσ : 0 ≤ σnSq) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) : 0 ≤ radarNoisePower σnSq w WRF :=
  mul_nonneg hσ (vecNormSq_nonneg _)

/-- Total clutter-plus-noise power $\mathcal{P}_Q(\mathbf{w}, \mathbf{W}_{RF}, \mathbf{F})$. -/
def radarClutterPlusNoisePower {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σcSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) : ℝ :=
  radarClutterPower σcSq Ac w WRF F + radarNoisePower σnSq w WRF

theorem radarClutterPlusNoisePower_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (σcSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    radarClutterPlusNoisePower σcSq Ac σnSq w WRF F =
      radarClutterPower σcSq Ac w WRF F + radarNoisePower σnSq w WRF := by rfl

theorem radarClutterPlusNoisePower_nonneg {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    {σcSq : Fin L → ℝ} (hσc : ∀ l : Fin L, 0 ≤ σcSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    {σnSq : ℝ} (hσn : 0 ≤ σnSq) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : 0 ≤ radarClutterPlusNoisePower σcSq Ac σnSq w WRF F :=
  add_nonneg (radarClutterPower_nonneg hσc Ac w WRF F) (radarNoisePower_nonneg hσn w WRF)

theorem radarClutterPlusNoisePower_pos {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    {σcSq : Fin L → ℝ} (hσc : ∀ l : Fin L, 0 ≤ σcSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    {σnSq : ℝ} (hσn : 0 < σnSq) {w : Fin Nrf → ℂ} {WRF : Matrix (Fin Nr) (Fin Nrf) ℂ}
    (hw : WRF *ᵥ w ≠ 0) (F : Matrix (Fin Nt) Ns ℂ) :
    0 < radarClutterPlusNoisePower σcSq Ac σnSq w WRF F := by
  have h1 := radarClutterPower_nonneg hσc Ac w WRF F
  have h2 : 0 < radarNoisePower σnSq w WRF :=
    mul_pos hσn ((vecNormSq_pos_iff (WRF *ᵥ w)).mpr hw)
  unfold radarClutterPlusNoisePower; linarith

/-- Radar signal-to-clutter-and-noise ratio $\mathrm{SCNR}(\mathbf{w}, \mathbf{W}_{RF}, \mathbf{F})
= \mathcal{P}_S / \mathcal{P}_Q$. -/
noncomputable def radarSCNR {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σtSq : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σcSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    (σnSq : ℝ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : ℝ :=
  radarSignalPower σtSq AR w WRF F / radarClutterPlusNoisePower σcSq Ac σnSq w WRF F

theorem radarSCNR_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σtSq : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σcSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    (σnSq : ℝ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    radarSCNR σtSq AR σcSq Ac σnSq w WRF F =
      radarSignalPower σtSq AR w WRF F / radarClutterPlusNoisePower σcSq Ac σnSq w WRF F := by rfl

theorem radarSCNR_nonneg {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] {σtSq : ℝ} (hσt : 0 ≤ σtSq)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) {σcSq : Fin L → ℝ} (hσc : ∀ l : Fin L, 0 ≤ σcSq l)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) {σnSq : ℝ} (hσn : 0 ≤ σnSq) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    0 ≤ radarSCNR σtSq AR σcSq Ac σnSq w WRF F :=
  div_nonneg (radarSignalPower_nonneg hσt AR w WRF F)
    (radarClutterPlusNoisePower_nonneg hσc Ac hσn w WRF F)

/-- Clutter-plus-noise covariance matrix
$\mathbf{R}_{CN} = \sum_{l=1}^L \sigma_{c,l}^2 \mathbf{A}_{c,l}\mathbf{F}\mathbf{F}^\mathrm{H}
\mathbf{A}_{c,l}^\mathrm{H} + \sigma_n^2 \mathbf{I} \in \mathbb{C}^{N_r \times N_r}$. -/
def clutterNoiseCov {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (F : Matrix (Fin Nt) Ns ℂ) :
    Matrix (Fin Nr) (Fin Nr) ℂ :=
  (∑ l : Fin L, (σclSq l : ℂ) • (Ac l * F * Fᴴ * (Ac l)ᴴ)) + (σnSq : ℂ) • 1

theorem clutterNoiseCov_def {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (F : Matrix (Fin Nt) Ns ℂ) :
    clutterNoiseCov σclSq Ac σnSq F =
      (∑ l : Fin L, (σclSq l : ℂ) • (Ac l * F * Fᴴ * (Ac l)ᴴ)) + (σnSq : ℂ) • 1 := by rfl

@[simp] theorem clutterNoiseCov_conjTranspose {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    (clutterNoiseCov σclSq Ac σnSq F)ᴴ = clutterNoiseCov σclSq Ac σnSq F := by
  rw [clutterNoiseCov_def, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem clutterNoiseCov_isHermitian {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (F : Matrix (Fin Nt) Ns ℂ) :
    (clutterNoiseCov σclSq Ac σnSq F).IsHermitian := clutterNoiseCov_conjTranspose σclSq Ac σnSq F

theorem vecInner_clutterNoiseCov_mulVec_re {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ)
    (F : Matrix (Fin Nt) Ns ℂ) (weff : Fin Nr → ℂ) :
    (vecInner weff (clutterNoiseCov σclSq Ac σnSq F *ᵥ weff)).re =
      (∑ l : Fin L, σclSq l * vecNormSq (Fᴴ *ᵥ ((Ac l)ᴴ *ᵥ weff))) + σnSq * vecNormSq weff := by
  rw [clutterNoiseCov_def, Matrix.add_mulVec, vecInner_add_right, Complex.add_re]; congr 1
  · rw [Matrix.sum_mulVec, vecInner_sum_right, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (Ac l * F * Fᴴ * (Ac l)ᴴ) *ᵥ weff = (Ac l * F) *ᵥ (Fᴴ *ᵥ ((Ac l)ᴴ *ᵥ weff)) := by
      simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [Matrix.smul_mulVec, vecInner_smul_right, hmul, vecInner_mulVec, Matrix.conjTranspose_mul,
      ← Matrix.mulVec_mulVec, vecInner_self_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_smul_right, vecInner_self_eq_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]

theorem vecInner_clutterNoiseCov_eq_clutterPlusNoise {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    (vecInner (WRF *ᵥ w) (clutterNoiseCov σclSq Ac σnSq F *ᵥ (WRF *ᵥ w))).re =
      radarClutterPlusNoisePower σclSq Ac σnSq w WRF F := by
  rw [vecInner_clutterNoiseCov_mulVec_re, radarClutterPlusNoisePower_def, radarClutterPower_def,
    radarNoisePower_def]

/-- Whenever $\sigma_{c,l}^2 \ge 0$ and $\sigma_n^2 > 0$, the clutter-plus-noise covariance matrix
$\mathbf{R}_{CN}$ is positive definite (`Matrix.PosDef`). -/
theorem clutterNoiseCov_posDef {Nr Nt L : ℕ} {Ns : Type*} [Fintype Ns] {σclSq : Fin L → ℝ}
    (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) {σnSq : ℝ}
    (hσn : 0 < σnSq) (F : Matrix (Fin Nt) Ns ℂ) : (clutterNoiseCov σclSq Ac σnSq F).PosDef := by
  have hcl : (∑ l : Fin L, (σclSq l : ℂ) • (Ac l * F * Fᴴ * (Ac l)ᴴ)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun l _ ↦ ?_
    have hprod : Ac l * F * Fᴴ * (Ac l)ᴴ = (Ac l * F) * (Ac l * F)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod]
    have hpsd := Matrix.posSemidef_self_mul_conjTranspose (Ac l * F)
    exact hpsd.smul (Complex.zero_le_real.mpr (hσcl l))
  have hnoise : ((σnSq : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hσn)
  simpa [clutterNoiseCov, add_comm] using hnoise.posSemidef_add hcl

/-! ### Section V.B — Transmit and Receive Beam Patterns and Rank-One Factorization -/

/-- Transmit beam pattern $P_i(\phi) = |\mathbf{a}_T^\mathrm{H}(\phi)\mathbf{f}_i|^2$. -/
def streamBeamPattern {Nt : ℕ} (aT : Fin Nt → ℂ) (f : Fin Nt → ℂ) : ℝ :=
  Complex.normSq (vecInner aT f)

theorem streamBeamPattern_def {Nt : ℕ} (aT : Fin Nt → ℂ) (f : Fin Nt → ℂ) :
    streamBeamPattern aT f = Complex.normSq (vecInner aT f) := by rfl
theorem streamBeamPattern_nonneg {Nt : ℕ} (aT : Fin Nt → ℂ) (f : Fin Nt → ℂ) :
    0 ≤ streamBeamPattern aT f := Complex.normSq_nonneg _

/-- Overall transmit beam pattern $P(\phi) = \|\mathbf{a}_T^\mathrm{H}(\phi)\mathbf{F}\|^2$. -/
def overallBeamPattern {Nt : ℕ} {Ns : Type*} [Fintype Ns] (aT : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : ℝ := vecNormSq (Fᴴ *ᵥ aT)

theorem overallBeamPattern_def {Nt : ℕ} {Ns : Type*} [Fintype Ns] (aT : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : overallBeamPattern aT F = vecNormSq (Fᴴ *ᵥ aT) := by rfl
theorem overallBeamPattern_nonneg {Nt : ℕ} {Ns : Type*} [Fintype Ns] (aT : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : 0 ≤ overallBeamPattern aT F := vecNormSq_nonneg _

theorem overallBeamPattern_eq_sum_streamBeamPattern {Nt : ℕ} {Ns : Type*} [Fintype Ns]
    (aT : Fin Nt → ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    overallBeamPattern aT F = ∑ j : Ns, streamBeamPattern aT (precoderCol F j) :=
  vecNormSq_conjTranspose_mulVec F aT

/-- Receive beam pattern $P_{\mathrm{rx}}(\phi) =
|\mathbf{w}^\mathrm{H}\mathbf{W}_{RF}^\mathrm{H}\mathbf{a}_R(\phi)|^2$. -/
def receiveBeamPattern {Nr Nrf : ℕ} (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (aR : Fin Nr → ℂ) : ℝ := Complex.normSq (vecInner (WRF *ᵥ w) aR)

theorem receiveBeamPattern_def {Nr Nrf : ℕ} (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (aR : Fin Nr → ℂ) : receiveBeamPattern w WRF aR = Complex.normSq (vecInner (WRF *ᵥ w) aR) := by
  rfl
theorem receiveBeamPattern_nonneg {Nr Nrf : ℕ} (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (aR : Fin Nr → ℂ) : 0 ≤ receiveBeamPattern w WRF aR :=
  Complex.normSq_nonneg _

/-- Rank-one factorization $\mathcal{P}_S = \sigma_t^2 P_{\mathrm{rx}}(\phi_t^{(r)})
P(\phi_t)$ for $\mathbf{A}_R = \mathbf{a}_R(\phi_t^{(r)})\mathbf{a}_T^\mathrm{H}(\phi_t)$. -/
theorem radarSignalPower_responseMatrix_eq {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σtSq : ℝ)
    (aRt : Fin Nr → ℂ) (aTt : Fin Nt → ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    radarSignalPower σtSq (responseMatrix aRt aTt) w WRF F =
      σtSq * receiveBeamPattern w WRF aRt * overallBeamPattern aTt F := by
  rw [radarSignalPower_def, responseMatrix_conjTranspose_mulVec, Matrix.mulVec_smul,
    vecNormSq_smul, receiveBeamPattern_def, overallBeamPattern_def]
  have hnorm : Complex.normSq (vecInner aRt (WRF *ᵥ w)) =
      Complex.normSq (vecInner (WRF *ᵥ w) aRt) := by
    rw [← star_vecInner (WRF *ᵥ w) aRt, Complex.star_def, Complex.normSq_conj]
  rw [hnorm, mul_assoc]

/-! ### Probabilistic Second-Moment Expectation Bridges -/

/-- Uncorrelated second-moment covariance condition
$\mathbb{E}[\overline{z_a} z_b] = v_a \delta_{a,b}$ with respect to a measure $\mu$. -/
def IsUncorrelatedCov {Ω ι : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (v : ι → ℝ) (z : Ω → ι → ℂ) : Prop :=
  ∀ a b : ι,
    MeasureTheory.Integrable (fun ω ↦ star (z ω a) * z ω b) μ ∧
      (∫ ω, star (z ω a) * z ω b ∂μ = @ite ℂ (a = b) (Classical.propDecidable _) (v a : ℂ) 0)

theorem isUncorrelatedCov_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (v : ι → ℝ) (z : Ω → ι → ℂ) :
    IsUncorrelatedCov μ v z ↔
      ∀ a b : ι,
        MeasureTheory.Integrable (fun ω ↦ star (z ω a) * z ω b) μ ∧
          (∫ ω, star (z ω a) * z ω b ∂μ =
            @ite ℂ (a = b) (Classical.propDecidable _) (v a : ℂ) 0) := by
  rfl

private theorem integrable_finsetSum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

/-- Second-moment expectation of a linear combination of uncorrelated complex random variables:
$\mathbb{E}[|\mathbf{u}^\mathrm{H}\mathbf{z}|^2] = \sum_a v_a |u_a|^2$. -/
theorem integral_normSq_vecInner_eq_weighted {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} {v : ι → ℝ} {z : Ω → ι → ℂ}
    (hz : IsUncorrelatedCov μ v z) (u : ι → ℂ) :
    ∫ ω, Complex.normSq (vecInner u (z ω)) ∂μ = ∑ a : ι, v a * Complex.normSq (u a) := by
  classical
  have hpoint :
      ∀ ω : Ω,
        (Complex.normSq (vecInner u (z ω)) : ℂ) =
          ∑ a : ι, ∑ b : ι, (u a * star (u b)) * (star (z ω a) * z ω b) := by
    intro ω
    rw [← Complex.mul_conj, mul_comm, ← Complex.star_def, star_vecInner, vecInner_apply,
      vecInner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hint_inner :
      ∀ a : ι,
        MeasureTheory.Integrable
          (fun ω ↦ ∑ b : ι, (u a * star (u b)) * (star (z ω a) * z ω b)) μ := by
    intro a
    exact integrable_finsetSum_aux Finset.univ fun b _ ↦
      (hz a b).1.const_mul (u a * star (u b))
  have hint_sum :
      MeasureTheory.Integrable
        (fun ω ↦ ∑ a : ι, ∑ b : ι, (u a * star (u b)) * (star (z ω a) * z ω b)) μ :=
    integrable_finsetSum_aux Finset.univ fun a _ ↦ hint_inner a
  have hreal :
      ∫ ω, Complex.normSq (vecInner u (z ω)) ∂μ =
        (∫ ω, (Complex.normSq (vecInner u (z ω)) : ℂ) ∂μ).re := by
    have hint_cast :
        MeasureTheory.Integrable (fun ω ↦ (Complex.normSq (vecInner u (z ω)) : ℂ)) μ := by
      simpa [hpoint] using hint_sum
    have hre := integral_re hint_cast
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hre
  rw [hreal]
  have hcomplex :
      ∫ ω, (Complex.normSq (vecInner u (z ω)) : ℂ) ∂μ =
        ∑ a : ι, ((v a * Complex.normSq (u a) : ℝ) : ℂ) := by
    simp_rw [hpoint]
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun a _ ↦ hint_inner a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (fun b _ ↦ (hz a b).1.const_mul (u a * star (u b)))]
    have hterm :
        ∀ b : ι,
          ∫ ω, (u a * star (u b)) * (star (z ω a) * z ω b) ∂μ =
            if a = b then ((v a * Complex.normSq (u a) : ℝ) : ℂ) else 0 := by
      intro b
      rw [MeasureTheory.integral_const_mul, (hz a b).2]
      split_ifs with h
      · subst h
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_mul, mul_comm]
      · simp
    simp_rw [hterm]
    simp [Finset.sum_ite_eq]
  rw [hcomplex, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact Complex.ofReal_re _

/-- Unit-variance uncorrelated specialization:
$\mathbb{E}[|\mathbf{u}^\mathrm{H}\mathbf{s}|^2] = \|\mathbf{u}\|^2$. -/
theorem integral_normSq_vecInner_eq_vecNormSq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} {s : Ω → ι → ℂ}
    (hs : IsUncorrelatedCov μ (fun _ ↦ 1) s) (u : ι → ℂ) :
    ∫ ω, Complex.normSq (vecInner u (s ω)) ∂μ = vecNormSq u := by
  simpa [vecNormSq_def] using integral_normSq_vecInner_eq_weighted hs u

/-- Expected squared magnitude of the target baseband probing signal equals the overall transmit
beam pattern: $\mathbb{E}[|y_t|^2] = P(\phi_t)$. -/
theorem integral_normSq_targetBasebandSignal {Ω Ns : Type*} [MeasurableSpace Ω] [Fintype Ns]
    {Nt : ℕ} {μ : MeasureTheory.Measure Ω} {s : Ω → Ns → ℂ}
    (hs : IsUncorrelatedCov μ (fun _ ↦ 1) s) (aTt : Fin Nt → ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    ∫ ω, Complex.normSq (targetBasebandSignal aTt F (s ω)) ∂μ = overallBeamPattern aTt F := by
  have hpoint :
      ∀ ω : Ω, targetBasebandSignal aTt F (s ω) = vecInner (Fᴴ *ᵥ aTt) (s ω) := by
    intro ω
    rw [targetBasebandSignal_def, vecInner_mulVec]
  simp_rw [hpoint]
  rw [integral_normSq_vecInner_eq_vecNormSq hs (Fᴴ *ᵥ aTt), overallBeamPattern_def]

/-- Expected received target echo power:
$\mathbb{E}[|\mathbf{w}^\mathrm{H}\mathbf{W}_{RF}^\mathrm{H}\mathbf{A}_R\mathbf{F}\mathbf{z}|^2]
= \mathcal{P}_S(\mathbf{w}, \mathbf{W}_{RF}, \mathbf{F})$ for uncorrelated $\mathbf{z}$ of
coordinate variance $\sigma_t^2$. -/
theorem integral_radarSignalPower_eq {Ω Ns : Type*} [MeasurableSpace Ω] [Fintype Ns]
    {Nr Nrf Nt : ℕ} {μ : MeasureTheory.Measure Ω} {σtSq : ℝ} {z : Ω → Ns → ℂ}
    (hz : IsUncorrelatedCov μ (fun _ ↦ σtSq) z) (AR : Matrix (Fin Nr) (Fin Nt) ℂ)
    (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    ∫ ω, Complex.normSq (vecInner (WRF *ᵥ w) (AR *ᵥ (F *ᵥ z ω))) ∂μ =
      radarSignalPower σtSq AR w WRF F := by
  have hpoint :
      ∀ ω : Ω,
        vecInner (WRF *ᵥ w) (AR *ᵥ (F *ᵥ z ω)) =
          vecInner (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w))) (z ω) := by
    intro ω
    rw [vecInner_mulVec, vecInner_mulVec]
  simp_rw [hpoint]
  rw [integral_normSq_vecInner_eq_weighted hz (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w))), ← Finset.mul_sum,
    ← vecNormSq_def, radarSignalPower_def]

/-- Expected received clutter-plus-noise power:
$\mathbb{E}[|\mathbf{w}^\mathrm{H}\mathbf{W}_{RF}^\mathrm{H}(\sum_l \mathbf{A}_{c,l}\mathbf{F}
\mathbf{z}_{c,l} + \mathbf{z}_n)|^2] = \mathcal{P}_Q(\mathbf{w}, \mathbf{W}_{RF}, \mathbf{F})$. -/
theorem integral_radarClutterPlusNoisePower_eq {Ω Ns : Type*} [MeasurableSpace Ω] [Fintype Ns]
    {Nr Nrf Nt L : ℕ} {μ : MeasureTheory.Measure Ω} {σclSq : Fin L → ℝ} {σnSq : ℝ}
    {zc : Ω → Fin L × Ns → ℂ} {zn : Ω → Fin Nr → ℂ}
    (hcov :
      IsUncorrelatedCov μ
        (Sum.elim (fun p : Fin L × Ns ↦ σclSq p.1) (fun _ : Fin Nr ↦ σnSq))
        (fun ω ↦ Sum.elim (zc ω) (zn ω)))
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    ∫ ω,
        Complex.normSq
          (vecInner (WRF *ᵥ w)
            ((∑ l : Fin L, Ac l *ᵥ (F *ᵥ fun j ↦ zc ω (l, j))) + zn ω)) ∂μ =
      radarClutterPlusNoisePower σclSq Ac σnSq w WRF F := by
  let u : (Fin L × Ns) ⊕ Fin Nr → ℂ :=
    Sum.elim (fun p ↦ (Fᴴ *ᵥ ((Ac p.1)ᴴ *ᵥ (WRF *ᵥ w))) p.2) (WRF *ᵥ w)
  have hpoint :
      ∀ ω : Ω,
        vecInner (WRF *ᵥ w) ((∑ l : Fin L, Ac l *ᵥ (F *ᵥ fun j ↦ zc ω (l, j))) + zn ω) =
          vecInner u (Sum.elim (zc ω) (zn ω)) := by
    intro ω
    rw [vecInner_add_right, vecInner_sum_right]
    have hcl :
        (∑ l : Fin L, vecInner (WRF *ᵥ w) (Ac l *ᵥ (F *ᵥ fun j ↦ zc ω (l, j)))) =
          ∑ p : Fin L × Ns,
            star ((Fᴴ *ᵥ ((Ac p.1)ᴴ *ᵥ (WRF *ᵥ w))) p.2) * zc ω p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [vecInner_mulVec, vecInner_mulVec, vecInner_apply]
    rw [hcl, vecInner_apply, vecInner_apply, Fintype.sum_sum_type]
    rfl
  simp_rw [hpoint]
  rw [integral_normSq_vecInner_eq_weighted hcov u, Fintype.sum_sum_type]
  rw [radarClutterPlusNoisePower_def, radarClutterPower_def, radarNoisePower_def]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [u, Sum.elim_inl, ← Finset.mul_sum, vecNormSq_def]
  · simp only [u, Sum.elim_inr, ← Finset.mul_sum, vecNormSq_def]

/-- Unconditional non-degenerate probability-space witness for `IsUncorrelatedCov`: the uniform
probability measure on `ι → Bool` together with Rademacher signs `±1` satisfies
`IsUncorrelatedCov μ (fun _ ↦ 1) s` for every finite index type `ι`, establishing non-vacuity of
the second-moment expectation bridges on genuine probability spaces. -/
theorem exists_isUncorrelatedCov_probability_witness (ι : Type*) [Finite ι] :
    ∃ (μ : MeasureTheory.Measure (ι → Bool)) (s : (ι → Bool) → ι → ℂ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      IsUncorrelatedCov μ (fun _ ↦ 1) s := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Nonempty (ι → Bool) := ⟨fun _ ↦ false⟩
  let c : ENNReal := (MeasureTheory.Measure.count (Set.univ : Set (ι → Bool)))⁻¹
  let μ : MeasureTheory.Measure (ι → Bool) := c • MeasureTheory.Measure.count
  let s : (ι → Bool) → ι → ℂ := fun ω i ↦ if ω i then (1 : ℂ) else (-1 : ℂ)
  have hprob : MeasureTheory.IsProbabilityMeasure μ :=
    MeasureTheory.isProbabilityMeasureSMul
  refine ⟨μ, s, hprob, fun a b ↦ ?_⟩
  refine ⟨MeasureTheory.Integrable.of_finite, ?_⟩
  by_cases hab : a = b
  · subst hab
    have hconst : ∀ᵐ ω ∂μ, star (s ω a) * s ω a = (1 : ℂ) :=
      Filter.Eventually.of_forall fun ω ↦ by
        cases hω : ω a <;> simp [s, hω]
    rw [MeasureTheory.integral_eq_const hconst, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      Complex.ofReal_one]
  · have hflip : Function.Involutive (fun ω : ι → Bool ↦ Function.update ω a (!ω a)) := by
      intro ω
      ext i
      by_cases hi : i = a
      · subst hi
        simp
      · simp [Function.update_of_ne hi]
    let e : Equiv.Perm (ι → Bool) := Function.Involutive.toPerm _ hflip
    have he : ∀ ω : ι → Bool, star (s (e ω) a) * s (e ω) b = -(star (s ω a) * s ω b) := by
      intro ω
      have hba : b ≠ a := Ne.symm hab
      have hea : e ω a = !ω a := by simp [e]
      have heb : e ω b = ω b := by simp [e, Function.update_of_ne hba]
      cases hωa : ω a <;> cases hωb : ω b <;> simp [s, hea, heb, hωa, hωb]
    have hsum_neg :
        (∑ ω : ι → Bool, star (s (e ω) a) * s (e ω) b) =
          -∑ ω : ι → Bool, star (s ω a) * s ω b := by
      simp_rw [he, Finset.sum_neg_distrib]
    have hsum_comp :
        (∑ ω : ι → Bool, star (s (e ω) a) * s (e ω) b) =
          ∑ ω : ι → Bool, star (s ω a) * s ω b :=
      Equiv.sum_comp e (fun ω ↦ star (s ω a) * s ω b)
    have hsum_zero : (∑ ω : ι → Bool, star (s ω a) * s ω b) = 0 := by
      have hadd := eq_neg_iff_add_eq_zero.mp (hsum_comp.symm.trans hsum_neg)
      rw [← two_mul] at hadd
      exact (mul_eq_zero.mp hadd).resolve_left two_ne_zero
    rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_count, hsum_zero, smul_zero]

/-- Concrete non-degenerate `Fin 2` probability-space witness for `IsUncorrelatedCov` with unit
coordinate variance. -/
theorem exists_isUncorrelatedCov_fin_two_witness :
    ∃ (μ : MeasureTheory.Measure (Fin 2 → Bool)) (s : (Fin 2 → Bool) → Fin 2 → ℂ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      IsUncorrelatedCov μ (fun _ ↦ 1) s :=
  exists_isUncorrelatedCov_probability_witness (Fin 2)

end Papers.arxiv_2112_14391
