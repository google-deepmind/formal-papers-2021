module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.Matrix.SingularValues

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Definitions and Invariances of Discrepancy Values of Matrices

Core definitions, variational and compact trace representations, sharp feasibility bounds, and
group/scalar invariances for Sections 2--3 (and shared Section 1 / Section 4 carriers) of
*Introducing Discrepancy Values of Matrices and their Application to Bounding Norms of Commutators*
by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`).

## Main declarations

* Section 2 Preliminaries: `singularValuesVec`, `kyFanNorm`,
  `isGreatest_sum_norm_inner_orthonormal`, `Matrix.exchangeMatrix` (re-exported from
  `PaperLib.Analysis.SignRegularity.Basic`), `indicatorVec`, `IsMatrixIsometry`,
  `partialIsometryOrderSet`, `tracelessPartialIsometrySet`.
* Section 3 Discrepancy norms, values, compact trace forms, and invariances:
  `variationalDiscrepancyFrameSet`, `variationalDiscrepancyNorm`,
  `variationalDiscrepancyValues`, `partialIsometryDiscrepancyNorm`,
  `kyFanDualBall`, `tracelessKyFanDualBall`, `discrepancyNorm`,
  `discrepancyValues`.
* Shared carriers (Sections 1 and 4): `spectralSpread`, `discrepancyRank`,
  `pairDiscrepancyNorm`, `pairDiscrepancyValues`, `blockAvg`.

## Source correspondence

* `intro.tex`: eq. (1.1) -> `spectralSpread`
* `Preliminaries.tex`: `\label{eq:KF}` -> `kyFanNorm`,
  `isGreatest_sum_norm_inner_orthonormal`
* `definitions.tex`: `\label{Def:radii}`, `\label{compact_Discnorm}` ->
  `variationalDiscrepancyNorm`,
  `partialIsometryDiscrepancyNorm`, `isGreatest_re_trace_partialIsometryOrderSet`,
  `discrepancyNorm`, `discrepancyValues`, and Proposition 3.3 invariances
* `properties.tex`: `\label{cmp_Discnorm}` ->
  `kyFanDualBall`, `tracelessKyFanDualBall`, `discrepancyNorm`; eq. (4.6) ->
  `discrepancyRank`; eq. (4.9) -> `pairDiscrepancyNorm`,
  `pairDiscrepancyValues`; eq. (4.10) -> `blockAvg`

## Formalization notes

* Literal eq. (3.1) and $\mathcal{P}_k^0(n)$ are
  infeasible at $n = 1, k = 1$ (`variationalDiscrepancyFrameSet_one_one_eq_empty`,
  `tracelessPartialIsometrySet_one_one_eq_empty`); sharp nonemptiness is
  `k = 0 ∨ (2 ≤ n ∧ k ≤ n)`.
* At $n = 2, k = 2$ with $A = \mathrm{diag}(1, i)$, summing individual moduli under
  $\sum_j \langle x_j, y_j \rangle = 0$ gives $2$, whereas $\mathcal{P}_2^0(2)$ and
  `discrepancyNorm` give $\sqrt{2}$, refuting literal `\label{compact_Discnorm}`,
  `variationalDiscrepancyNorm ≤ discrepancyNorm`, and shift invariance for $k \ge 2$.
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

private def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  dsimp [unitPhase]; split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
private lemma conj_unitPhase_mul (z : ℂ) : starRingEnd ℂ (unitPhase z) * z = (‖z‖ : ℂ) := by
  dsimp [unitPhase]; split_ifs with hz
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; rw [sq, mul_div_cancel_right₀ _ hn]

/-! ### 1. Singular values vector and Ky Fan norms -/

section Preliminaries
variable {m n k : ℕ}

/-- Singular values vector $\boldsymbol{\sigma}(A) \in \mathbb{R}^n$ in nonincreasing order. -/
def singularValuesVec (A : Matrix (Fin m) (Fin n) ℂ) : Fin n → ℝ :=
  fun i ↦ (toEuclideanLin A).singularValues i

theorem singularValuesVec_def (A : Matrix (Fin m) (Fin n) ℂ) :
    singularValuesVec A = fun i : Fin n ↦ (toEuclideanLin A).singularValues i := by rfl
@[simp, grind =] theorem singularValuesVec_apply (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin n) :
    singularValuesVec A i = (toEuclideanLin A).singularValues i := by rfl
/-- `singularValuesVec A` is antitone. -/
theorem antitone_singularValuesVec (A : Matrix (Fin m) (Fin n) ℂ) :
    Antitone (singularValuesVec A) := fun _ _ hij ↦ (toEuclideanLin A).singularValues_antitone hij
/-- Every entry of `singularValuesVec A` is nonnegative. -/
theorem singularValuesVec_nonneg (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin n) :
    0 ≤ singularValuesVec A i := (toEuclideanLin A).singularValues_nonneg i
@[simp] theorem singularValuesVec_zero : singularValuesVec (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  ext i; simp
@[simp] theorem singularValuesVec_one : singularValuesVec (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i; simpa using singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (1 : Matrix (Fin n) (Fin n) ℂ) (fun _ ↦ 1) (fun _ ↦ zero_le_one) antitone_const 1 1 (by simp) i
@[simp] theorem singularValuesVec_smul (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    singularValuesVec (c • A) = ‖c‖ • singularValuesVec A := by
  ext i; simp [LinearMap.singularValues_smul]
@[simp] theorem singularValuesVec_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    singularValuesVec Aᴴ = singularValuesVec A := by
  ext i; simp [toEuclideanLin_conjTranspose_eq_adjoint]
@[simp] theorem singularValuesVec_unitary_mul (U : unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    singularValuesVec ((U : Matrix (Fin m) (Fin m) ℂ) * A) = singularValuesVec A := by
  ext i; rw [singularValuesVec_apply, singularValues_toEuclideanLin_unitary_mul,
    singularValuesVec_apply]
@[simp] theorem singularValuesVec_mul_unitary (A : Matrix (Fin m) (Fin n) ℂ)
    (V : unitaryGroup (Fin n) ℂ) :
    singularValuesVec (A * (V : Matrix (Fin n) (Fin n) ℂ)) = singularValuesVec A := by
  ext i; rw [singularValuesVec_apply, singularValues_toEuclideanLin_mul_unitary,
    singularValuesVec_apply]

/-- The Ky Fan $k$-norm $\|A\|_{(k)} = \sum_{i < k} \sigma_i(A)$ of $A \in M_{m,n}(\mathbb{C})$. -/
def kyFanNorm (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) : ℝ := (toEuclideanLin A).kyFanSum k

theorem kyFanNorm_def (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm A k = (toEuclideanLin A).kyFanSum k := by rfl
@[simp, grind =] theorem kyFanNorm_zero_right (A : Matrix (Fin m) (Fin n) ℂ) :
    kyFanNorm A 0 = 0 := by simp [kyFanNorm_def]
@[simp] theorem kyFanNorm_zero_left (k : ℕ) :
    kyFanNorm (0 : Matrix (Fin m) (Fin n) ℂ) k = 0 := by simp [kyFanNorm_def]
/-- One-step recurrence for the Ky Fan norm. -/
theorem kyFanNorm_succ (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm A (k + 1) = kyFanNorm A k + (toEuclideanLin A).singularValues k := by
  rw [kyFanNorm_def, kyFanNorm_def, LinearMap.kyFanSum_succ]
/-- Every Ky Fan norm equals the corresponding prefix sum of `singularValuesVec A`. -/
theorem kyFanNorm_eq_prefixSum_singularValuesVec (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm A k = TauCeti.prefixSum k (singularValuesVec A) := by
  rw [kyFanNorm_def, LinearMap.kyFanSum_def, singularValuesVec_def, TauCeti.prefixSum_eq_sum_range]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left k n)) ?_).symm
  intro i hik hi; simp only [Finset.mem_range, lt_min_iff, not_and, not_lt] at hik hi
  exact (toEuclideanLin A).singularValues_of_finrank_le (by simpa using hi hik)
/-- Beyond the column dimension `n`, the Ky Fan norm stabilizes at `kyFanNorm A n`. -/
theorem kyFanNorm_of_le (A : Matrix (Fin m) (Fin n) ℂ) (hk : n ≤ k) :
    kyFanNorm A k = kyFanNorm A n := by
  rw [kyFanNorm_eq_prefixSum_singularValuesVec, kyFanNorm_eq_prefixSum_singularValuesVec,
    TauCeti.prefixSum_of_le hk, TauCeti.prefixSum_of_le le_rfl]
/-- Every Ky Fan norm is nonnegative. -/
theorem kyFanNorm_nonneg (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    0 ≤ kyFanNorm A k := (toEuclideanLin A).kyFanSum_nonneg k
/-- `kyFanNorm A` is monotone. -/
theorem monotone_kyFanNorm (A : Matrix (Fin m) (Fin n) ℂ) :
    Monotone (kyFanNorm A) := fun _ _ h ↦ (toEuclideanLin A).kyFanSum_mono h
/-- Triangle inequality for the Ky Fan norm. -/
theorem kyFanNorm_add_le (A B : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm (A + B) k ≤ kyFanNorm A k + kyFanNorm B k := by
  simpa [kyFanNorm_def, map_add] using (toEuclideanLin A).kyFanSum_add_le (toEuclideanLin B) k
@[simp] theorem kyFanNorm_smul (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm (c • A) k = ‖c‖ * kyFanNorm A k := by simp [kyFanNorm_def, map_smul]
@[simp] theorem kyFanNorm_neg (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm (-A) k = kyFanNorm A k := by simpa using kyFanNorm_smul (-1 : ℂ) A k
@[simp] theorem kyFanNorm_conjTranspose (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm Aᴴ k = kyFanNorm A k := by
  rw [kyFanNorm_def, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.kyFanSum_adjoint,
    ← kyFanNorm_def]
@[simp] theorem kyFanNorm_unitary_mul (U : unitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin n) ℂ)
    (k : ℕ) : kyFanNorm ((U : Matrix (Fin m) (Fin m) ℂ) * A) k = kyFanNorm A k := by
  rw [kyFanNorm_def, kyFanNorm_def, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def,
    singularValues_toEuclideanLin_unitary_mul]
@[simp] theorem kyFanNorm_mul_unitary (A : Matrix (Fin m) (Fin n) ℂ) (V : unitaryGroup (Fin n) ℂ)
    (k : ℕ) : kyFanNorm (A * (V : Matrix (Fin n) (Fin n) ℂ)) k = kyFanNorm A k := by
  rw [kyFanNorm_def, kyFanNorm_def, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def,
    singularValues_toEuclideanLin_mul_unitary]
private lemma orthonormal_phase_smul {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : ι → E} (hu : Orthonormal ℂ u) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ = 1) :
    Orthonormal ℂ (fun i ↦ c i • u i) := by
  classical
  rw [orthonormal_iff_ite] at hu ⊢; intro i j; rw [inner_smul_left, inner_smul_right, hu i j]
  split_ifs with h
  · subst h; rw [mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc i]; simp
  · simp
private lemma sum_norm_inner_le_kyFanNorm (A : Matrix (Fin m) (Fin n) ℂ)
    {x : Fin k → EuclideanSpace ℂ (Fin n)} {y : Fin k → EuclideanSpace ℂ (Fin m)}
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ∑ i : Fin k, ‖inner ℂ (toEuclideanLin A (x i)) (y i)‖ ≤ kyFanNorm A k := by
  let z : Fin k → ℂ := fun i ↦ inner ℂ (y i) (toEuclideanLin A (x i))
  have hy' := orthonormal_phase_smul hy fun i ↦ norm_unitPhase (z i)
  have hsum : ∑ i : Fin k, inner ℂ (unitPhase (z i) • y i) (toEuclideanLin A (x i)) =
      ((∑ i : Fin k, ‖z i‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, conj_unitPhase_mul]
  have hbound := (toEuclideanLin A).norm_sum_inner_le_kyFanSum hy' hx
  rw [Fintype.card_fin, hsum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (z i))] at hbound
  simpa only [z, norm_inner_symm (toEuclideanLin A (x _)) (y _), kyFanNorm_def] using hbound
/-- Variational characterization of `kyFanNorm A k` over orthonormal $k$-frames. -/
theorem isGreatest_sum_norm_inner_orthonormal (A : Matrix (Fin m) (Fin n) ℂ) (hk : k ≤ min m n) :
    IsGreatest
      ((fun p : (Fin k → EuclideanSpace ℂ (Fin n)) × (Fin k → EuclideanSpace ℂ (Fin m)) ↦
        ∑ i : Fin k, ‖inner ℂ (toEuclideanLin A (p.1 i)) (p.2 i)‖) ''
        {p | Orthonormal ℂ p.1 ∧ Orthonormal ℂ p.2})
      (kyFanNorm A k) := by
  have hkn : k ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    simpa using hk.trans (min_le_right m n)
  have hkm : k ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) := by
    simpa using hk.trans (min_le_left m n)
  refine ⟨?_, fun _ ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ h ▸ sum_norm_inner_le_kyFanNorm A hx hy⟩
  obtain ⟨u, v, hu, hv, huv⟩ := (toEuclideanLin A).exists_orthonormal_sum_inner_eq_kyFanSum hkn hkm
  refine ⟨(v, u), ⟨hv, hu⟩, le_antisymm (sum_norm_inner_le_kyFanNorm A hv hu) ?_⟩
  calc kyFanNorm A k = ‖((toEuclideanLin A).kyFanSum k : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg ((toEuclideanLin A).kyFanSum_nonneg k),
          kyFanNorm_def]
    _ = ‖∑ i : Fin k, inner ℂ (u i) (toEuclideanLin A (v i))‖ := congrArg norm huv.symm
    _ ≤ ∑ i : Fin k, ‖inner ℂ (u i) (toEuclideanLin A (v i))‖ := norm_sum_le _ _
    _ = ∑ i : Fin k, ‖inner ℂ (toEuclideanLin A (v i)) (u i)‖ :=
        Finset.sum_congr rfl fun _ _ ↦ norm_inner_symm _ _

end Preliminaries

/-! ### 2. Exchange matrix, indicator vector, and partial isometries -/

@[scoped simp] theorem exchangeMatrix_conjTranspose (n : ℕ) (R : Type*) [Semiring R] [StarRing R] :
    (exchangeMatrix n R)ᴴ = exchangeMatrix n R := by
  ext i j; simp only [conjTranspose_apply, exchangeMatrix_apply]
  split_ifs with h₁ h₂ h₂
  · simp
  · exact absurd (Fin.rev_eq_iff.mp h₁.symm) h₂
  · exact absurd (Fin.rev_eq_iff.mpr h₂).symm h₁
  · simp
/-- `exchangeMatrix n R` is Hermitian. -/
theorem isHermitian_exchangeMatrix (n : ℕ) (R : Type*) [Semiring R] [StarRing R] :
    (exchangeMatrix n R).IsHermitian := exchangeMatrix_conjTranspose n R
/-- `exchangeMatrix n R` is an involution (`J_n * J_n = 1`). -/
theorem exchangeMatrix_mul_self (n : ℕ) (R : Type*) [NonAssocSemiring R] :
    exchangeMatrix n R * exchangeMatrix n R = 1 := exchangeMatrix_mul_exchangeMatrix n R
/-- `exchangeMatrix n R` belongs to the unitary group. -/
theorem exchangeMatrix_mem_unitaryGroup (n : ℕ) (R : Type*) [CommRing R] [StarRing R] :
    exchangeMatrix n R ∈ unitaryGroup (Fin n) R := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, exchangeMatrix_conjTranspose,
    exchangeMatrix_mul_exchangeMatrix]
/-- Conjugating a diagonal matrix by `exchangeMatrix n R` reverses its diagonal entries. -/
theorem exchangeMatrix_mul_diagonal_mul_exchangeMatrix {n : ℕ} {R : Type*} [Semiring R]
    (d : Fin n → R) :
    exchangeMatrix n R * diagonal d * exchangeMatrix n R = diagonal (fun i ↦ d i.rev) := by
  rw [exchangeMatrix_mul, mul_exchangeMatrix]; ext i j; simp [diagonal_apply, Fin.rev_inj]

/-- Indicator vector $\mathbf{1}_k \in \mathbb{R}^n$ with $k$ leading ones followed by zeros. -/
def indicatorVec (n k : ℕ) : Fin n → ℝ := fun i ↦ if (i : ℕ) < k then 1 else 0

theorem indicatorVec_def (n k : ℕ) :
    indicatorVec n k = fun i : Fin n ↦ if (i : ℕ) < k then 1 else 0 := by rfl
@[simp, grind =] theorem indicatorVec_apply (n k : ℕ) (i : Fin n) :
    indicatorVec n k i = if (i : ℕ) < k then 1 else 0 := by rfl
/-- `indicatorVec n k` is antitone. -/
theorem antitone_indicatorVec (n k : ℕ) : Antitone (indicatorVec n k) := by
  intro i j hij; simp only [indicatorVec_apply]
  by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;> simp only [hi, hj, ↓reduceIte]
  · exact le_rfl
  · exact zero_le_one
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
  · exact le_rfl
/-- Every coordinate of `indicatorVec n k` is nonnegative. -/
theorem indicatorVec_nonneg (n k : ℕ) (i : Fin n) : 0 ≤ indicatorVec n k i := by
  simp only [indicatorVec_apply]; split_ifs <;> norm_num
/-- Prefix sums of `indicatorVec n k`. -/
theorem prefixSum_indicatorVec (n k m : ℕ) :
    TauCeti.prefixSum m (indicatorVec n k) = (min m (min k n) : ℕ) := by
  rw [indicatorVec_def,
    TauCeti.prefixSum_eq_sum_range m (fun j : ℕ ↦ if j < k then (1 : ℝ) else 0),
    ← Finset.sum_filter]
  have hrange : (Finset.range (min m n)).filter (· < k) = Finset.range (min m (min k n)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hrange, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- An $n \times r$ complex matrix $U$ is an **isometry** if $U^* U = I_r$. -/
def IsMatrixIsometry {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℂ) : Prop := Uᴴ * U = 1
@[simp, grind =] theorem isMatrixIsometry_iff {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℂ) :
    IsMatrixIsometry U ↔ Uᴴ * U = 1 := Iff.rfl

/-- The set $\mathcal{P}_k(n)$ of $n \times n$ partial isometries of order $k$. -/
def partialIsometryOrderSet (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | ∃ U V : Matrix (Fin n) (Fin k) ℂ, IsMatrixIsometry U ∧ IsMatrixIsometry V ∧ X = V * Uᴴ}
@[simp, grind =] theorem mem_partialIsometryOrderSet_iff {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ partialIsometryOrderSet n k ↔
      ∃ U V : Matrix (Fin n) (Fin k) ℂ, IsMatrixIsometry U ∧ IsMatrixIsometry V ∧ X = V * Uᴴ :=
  Iff.rfl

/-- The set $\mathcal{P}_k^0(n)$ of traceless $n \times n$ partial isometries of order $k$. -/
def tracelessPartialIsometrySet (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X ∈ partialIsometryOrderSet n k | X.trace = 0}
@[simp, grind =] theorem mem_tracelessPartialIsometrySet_iff {n k : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ tracelessPartialIsometrySet n k ↔ X ∈ partialIsometryOrderSet n k ∧ X.trace = 0 := Iff.rfl

section Discrepancy
variable {n k : ℕ}

private def frameOfMatrix (U : Matrix (Fin n) (Fin k) ℂ) : Fin k → EuclideanSpace ℂ (Fin n) :=
  fun i ↦ WithLp.toLp 2 (fun r ↦ U r i)
private def matrixOfFrame (u : Fin k → EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin k) ℂ :=
  Matrix.of fun r i ↦ (u i).ofLp r
private lemma frameOfMatrix_matrixOfFrame (u : Fin k → EuclideanSpace ℂ (Fin n)) :
    frameOfMatrix (matrixOfFrame u) = u := by ext i r; rfl
private lemma conjTranspose_mul_apply_eq_inner (U V : Matrix (Fin n) (Fin k) ℂ) (i j : Fin k) :
    (Uᴴ * V) i j = inner ℂ (frameOfMatrix U i) (frameOfMatrix V j) := by
  simp [frameOfMatrix, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
private lemma isMatrixIsometry_iff_orthonormal (U : Matrix (Fin n) (Fin k) ℂ) :
    IsMatrixIsometry U ↔ Orthonormal ℂ (frameOfMatrix U) := by
  rw [isMatrixIsometry_iff, orthonormal_iff_ite, ← Matrix.ext_iff]
  exact forall₂_congr fun i j ↦ by rw [conjTranspose_mul_apply_eq_inner, Matrix.one_apply]
private lemma sum_inner_eq_zero_symm {x y : Fin k → EuclideanSpace ℂ (Fin n)}
    (h : ∑ i : Fin k, inner ℂ (x i) (y i) = 0) : ∑ i : Fin k, inner ℂ (y i) (x i) = 0 := by
  simpa only [map_sum, inner_conj_symm, map_zero] using congrArg (starRingEnd ℂ) h
private lemma trace_mul_conjTranspose_eq_sum_inner (U V : Matrix (Fin n) (Fin k) ℂ) :
    (V * Uᴴ).trace = ∑ i : Fin k, inner ℂ (frameOfMatrix U i) (frameOfMatrix V i) := by
  rw [trace_mul_comm]; simp only [trace, diag_apply, conjTranspose_mul_apply_eq_inner]
private lemma trace_mul_mul_conjTranspose_eq_sum_inner (A : Matrix (Fin n) (Fin n) ℂ)
    (U V : Matrix (Fin n) (Fin k) ℂ) : (A * (V * Uᴴ)).trace =
      ∑ i : Fin k, inner ℂ (frameOfMatrix U i) (toEuclideanLin A (frameOfMatrix V i)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [trace, diag_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.mul_apply, conjTranspose_apply, frameOfMatrix, toLpLin_apply,
      PiLp.inner_apply, RCLike.inner_apply, mulVec, dotProduct, RCLike.star_def, mul_comm]
private lemma isCompact_entrywiseClosedBall (R : ℝ) :
    IsCompact {U : Matrix (Fin n) (Fin k) ℂ | ∀ r i, ‖U r i‖ ≤ R} := by
  let S : Set (Fin n → Fin k → ℂ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) R
  have heq : {U : Matrix (Fin n) (Fin k) ℂ | ∀ r i, ‖U r i‖ ≤ R} =
      (Matrix.of : (Fin n → Fin k → ℂ) → Matrix (Fin n) (Fin k) ℂ) '' S := by
    ext U; simp [S, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R).image
    (continuous_matrix fun r i ↦ (continuous_apply i).comp (continuous_apply r))
private lemma isCompact_tracelessPartialIsometrySet (n k : ℕ) :
    IsCompact (tracelessPartialIsometrySet n k) := by
  have hI : IsCompact {U : Matrix (Fin n) (Fin k) ℂ | IsMatrixIsometry U} := by
    refine (isCompact_entrywiseClosedBall 1).of_isClosed_subset
      (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const)
      fun U hU r i ↦ ?_
    have hle : ‖(frameOfMatrix U i).ofLp r‖ ≤ ‖frameOfMatrix U i‖ :=
      PiLp.norm_apply_le (frameOfMatrix U i) r
    rwa [((isMatrixIsometry_iff_orthonormal U).mp hU).1 i] at hle
  have heq : partialIsometryOrderSet n k =
      (fun p : Matrix (Fin n) (Fin k) ℂ × Matrix (Fin n) (Fin k) ℂ ↦ p.2 * p.1ᴴ) ''
        ({U | IsMatrixIsometry U} ×ˢ {V | IsMatrixIsometry V}) := by
    ext X; simp only [mem_partialIsometryOrderSet_iff, Set.mem_image, Set.mem_prod,
      Set.mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨U, V, hU, hV, hX⟩ ↦ ⟨U, V, ⟨hU, hV⟩, hX.symm⟩,
      fun ⟨U, V, ⟨hU, hV⟩, hX⟩ ↦ ⟨U, V, hU, hV, hX.symm⟩⟩
  have hp : IsCompact (partialIsometryOrderSet n k) := by
    rw [heq]
    exact (hI.prod hI).image (continuous_snd.matrix_mul continuous_fst.matrix_conjTranspose)
  exact hp.inter_right (isClosed_eq continuous_id.matrix_trace continuous_const)

/-! ### 3. Variational and partial-isometry discrepancy norms, feasibility, and Proposition 3.2 -/

/-- Orthonormal $k$-frame pairs in $\mathbb{C}^n$ with $\sum_i \langle x_i, y_i \rangle = 0$. -/
def variationalDiscrepancyFrameSet (n k : ℕ) :
    Set ((Fin k → EuclideanSpace ℂ (Fin n)) × (Fin k → EuclideanSpace ℂ (Fin n))) :=
  {p | Orthonormal ℂ p.1 ∧ Orthonormal ℂ p.2 ∧ ∑ i : Fin k, inner ℂ (p.1 i) (p.2 i) = 0}
@[simp, grind =] theorem mem_variationalDiscrepancyFrameSet_iff
    {p : (Fin k → EuclideanSpace ℂ (Fin n)) × (Fin k → EuclideanSpace ℂ (Fin n))} :
    p ∈ variationalDiscrepancyFrameSet n k ↔
      Orthonormal ℂ p.1 ∧ Orthonormal ℂ p.2 ∧ ∑ i : Fin k, inner ℂ (p.1 i) (p.2 i) = 0 := Iff.rfl

/-- Variational $k$-th discrepancy pseudo-norm summing $|\langle A x_i, y_i \rangle|$ over
`variationalDiscrepancyFrameSet n k`. -/
def variationalDiscrepancyNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else sSup ((fun p ↦ ∑ i : Fin k, ‖inner ℂ (toEuclideanLin A (p.1 i)) (p.2 i)‖) ''
    variationalDiscrepancyFrameSet n k)
theorem variationalDiscrepancyNorm_def (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    variationalDiscrepancyNorm A k = if k = 0 then 0
      else sSup ((fun p ↦ ∑ i : Fin k, ‖inner ℂ (toEuclideanLin A (p.1 i)) (p.2 i)‖) ''
        variationalDiscrepancyFrameSet n k) := by rfl

/-- Consecutive differences of `variationalDiscrepancyNorm`. -/
def variationalDiscrepancyValues (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℝ :=
  fun k ↦ variationalDiscrepancyNorm A ((k : ℕ) + 1) - variationalDiscrepancyNorm A (k : ℕ)
theorem variationalDiscrepancyValues_def (A : Matrix (Fin n) (Fin n) ℂ) :
    variationalDiscrepancyValues A = fun k : Fin n ↦
      variationalDiscrepancyNorm A ((k : ℕ) + 1) - variationalDiscrepancyNorm A (k : ℕ) := by rfl
@[simp, grind =] theorem variationalDiscrepancyValues_apply (A : Matrix (Fin n) (Fin n) ℂ)
    (k : Fin n) : variationalDiscrepancyValues A k =
      variationalDiscrepancyNorm A ((k : ℕ) + 1) - variationalDiscrepancyNorm A (k : ℕ) := by rfl

/-- Traceless partial-isometry $k$-th discrepancy pseudo-norm maximizing
$\mathrm{Re}\,\mathrm{tr}(A M)$ over $\mathcal{P}_k^0(n)$. -/
def partialIsometryDiscrepancyNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else sSup ((fun M ↦ (A * M).trace.re) '' tracelessPartialIsometrySet n k)
theorem partialIsometryDiscrepancyNorm_def (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    partialIsometryDiscrepancyNorm A k =
      if k = 0 then 0 else sSup ((fun M ↦ (A * M).trace.re) '' tracelessPartialIsometrySet n k) :=
  by rfl
/-- Source note disproof: at $n = 1, k = 1$, `variationalDiscrepancyFrameSet 1 1` is empty. -/
theorem variationalDiscrepancyFrameSet_one_one_eq_empty :
    variationalDiscrepancyFrameSet 1 1 = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_variationalDiscrepancyFrameSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hy hsum
  rw [Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply] at hsum
  have hx1 := hx.1 0; have hy1 := hy.1 0; rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one] at hx1 hy1
  rcases mul_eq_zero.mp hsum with hy0 | hx0
  · rw [hy0] at hy1; norm_num at hy1
  · rw [(map_eq_zero (starRingEnd ℂ)).mp hx0] at hx1; norm_num at hx1
/-- Source note disproof: at $n = 1, k = 1$, `tracelessPartialIsometrySet 1 1` is empty. -/
theorem tracelessPartialIsometrySet_one_one_eq_empty : tracelessPartialIsometrySet 1 1 = ∅ := by
  ext X; simp only [mem_tracelessPartialIsometrySet_iff, mem_partialIsometryOrderSet_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨U, V, hU, hV, rfl⟩ htr; exact Set.notMem_empty (frameOfMatrix V, frameOfMatrix U)
    (variationalDiscrepancyFrameSet_one_one_eq_empty ▸
      ⟨(isMatrixIsometry_iff_orthonormal V).mp hV, (isMatrixIsometry_iff_orthonormal U).mp hU,
        sum_inner_eq_zero_symm (by rwa [← trace_mul_conjTranspose_eq_sum_inner])⟩)
private lemma exists_variationalDiscrepancyFrameSet (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (variationalDiscrepancyFrameSet n k).Nonempty := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · refine ⟨(fun _ ↦ b ⟨0, by omega⟩, fun _ ↦ b ⟨1, by omega⟩),
      b.orthonormal.comp _ (Function.injective_of_subsingleton _),
      b.orthonormal.comp _ (Function.injective_of_subsingleton _), ?_⟩
    rw [Fin.sum_univ_one]; exact b.orthonormal.2 (by simp [Fin.ext_iff])
  · let e : Fin k → EuclideanSpace ℂ (Fin n) := fun j ↦ b (Fin.castLE hkn j)
    have he : Orthonormal ℂ e := b.orthonormal.comp _ (Fin.castLE_injective hkn)
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
    have hω_norm (j : Fin k) : ‖ω ^ (j : ℕ)‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I / (k : ℂ) =
          ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      dsimp only [ω]; rw [norm_pow, harg, Complex.norm_exp_ofReal_mul_I, one_pow]
    refine ⟨(e, fun j ↦ (ω ^ (j : ℕ)) • e j), he, orthonormal_phase_smul he hω_norm, ?_⟩
    have hinner (j : Fin k) : inner ℂ (e j) ((ω ^ (j : ℕ)) • e j) = ω ^ (j : ℕ) := by
      rw [inner_smul_right, orthonormal_iff_ite.mp he j j]; simp
    simp_rw [hinner]; rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j), geom_sum_eq]
    · have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hωk : ω ^ k = 1 := by
        dsimp only [ω]; rw [← Complex.exp_nat_mul, show (k : ℂ) * (2 * Real.pi * Complex.I / k) =
          2 * Real.pi * Complex.I by field_simp [hk0], Complex.exp_two_pi_mul_I]
      simp [hωk]
    · intro hω1; dsimp only [ω] at hω1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hω1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm' : (1 : ℂ) = (m : ℂ) * (k : ℂ) := mul_right_cancel₀ h2pi <| by
        calc (1 : ℂ) * (2 * Real.pi * Complex.I)
            = (k : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) := by field_simp [hk0]
          _ = ((m : ℂ) * (k : ℂ)) * (2 * Real.pi * Complex.I) := by rw [hm]; ring
      have hint : (1 : ℤ) = m * (k : ℤ) := by exact_mod_cast hm'
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hint.symm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
/-- Sharp feasibility characterization for `variationalDiscrepancyFrameSet n k`. -/
theorem variationalDiscrepancyFrameSet_nonempty_iff :
    (variationalDiscrepancyFrameSet n k).Nonempty ↔ k = 0 ∨ (2 ≤ n ∧ k ≤ n) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [true_or, iff_true]
    refine ⟨(0, 0), ?_, ?_, by simp⟩ <;> (rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i)
  refine ⟨fun ⟨⟨x, y⟩, hx, hy, hsum⟩ ↦ ?_, fun h ↦ exists_variationalDiscrepancyFrameSet
    (h.resolve_left hk0).1 (Nat.pos_of_ne_zero hk0) (h.resolve_left hk0).2⟩
  have hkn : k ≤ n := by simpa using hx.linearIndependent.fintype_card_le_finrank
  refine Or.inr ⟨?_, hkn⟩; by_contra! hn2
  obtain ⟨rfl, rfl⟩ : n = 1 ∧ k = 1 := ⟨by omega, by omega⟩
  exact Set.notMem_empty (x, y) (variationalDiscrepancyFrameSet_one_one_eq_empty ▸ ⟨hx, hy, hsum⟩)
/-- Sharp feasibility characterization for `tracelessPartialIsometrySet n k`. -/
theorem tracelessPartialIsometrySet_nonempty_iff :
    (tracelessPartialIsometrySet n k).Nonempty ↔ k = 0 ∨ (2 ≤ n ∧ k ≤ n) := by
  rw [← variationalDiscrepancyFrameSet_nonempty_iff]; refine ⟨fun ⟨_, ⟨U, V, hU, hV, rfl⟩, htr⟩ ↦
    ⟨(frameOfMatrix V, frameOfMatrix U), (isMatrixIsometry_iff_orthonormal V).mp hV,
      (isMatrixIsometry_iff_orthonormal U).mp hU,
      sum_inner_eq_zero_symm (by rwa [← trace_mul_conjTranspose_eq_sum_inner])⟩, ?_⟩
  rintro ⟨⟨x, y⟩, hx, hy, hsum⟩
  refine ⟨matrixOfFrame x * (matrixOfFrame y)ᴴ, ⟨matrixOfFrame y, matrixOfFrame x, ?_, ?_, rfl⟩, ?_⟩
  · rwa [isMatrixIsometry_iff_orthonormal, frameOfMatrix_matrixOfFrame]
  · rwa [isMatrixIsometry_iff_orthonormal, frameOfMatrix_matrixOfFrame]
  · rw [trace_mul_conjTranspose_eq_sum_inner, frameOfMatrix_matrixOfFrame,
      frameOfMatrix_matrixOfFrame]; exact sum_inner_eq_zero_symm hsum
/-- Compact trace representation of the Ky Fan $k$-norm over $\mathcal{P}_k(n)$ when $k \le n$. -/
theorem isGreatest_re_trace_partialIsometryOrderSet (A : Matrix (Fin n) (Fin n) ℂ) (hk : k ≤ n) :
    IsGreatest ((fun M ↦ (A * M).trace.re) '' partialIsometryOrderSet n k) (kyFanNorm A k) := by
  have hkn : k ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by simpa using hk
  refine ⟨?_, ?_⟩
  · obtain ⟨u, v, hu, hv, huv⟩ := (toEuclideanLin A).exists_orthonormal_sum_inner_eq_kyFanSum
      hkn hkn
    refine ⟨matrixOfFrame v * (matrixOfFrame u)ᴴ,
      ⟨matrixOfFrame u, matrixOfFrame v, ?_, ?_, rfl⟩, ?_⟩
    · rwa [isMatrixIsometry_iff_orthonormal, frameOfMatrix_matrixOfFrame]
    · rwa [isMatrixIsometry_iff_orthonormal, frameOfMatrix_matrixOfFrame]
    · dsimp only; rw [trace_mul_mul_conjTranspose_eq_sum_inner, frameOfMatrix_matrixOfFrame,
        frameOfMatrix_matrixOfFrame]; simpa [kyFanNorm_def] using congrArg Complex.re huv
  · rintro _ ⟨M, ⟨U, V, hU, hV, rfl⟩, rfl⟩
    dsimp only; rw [trace_mul_mul_conjTranspose_eq_sum_inner, Complex.re_sum]
    simpa [kyFanNorm_def] using (toEuclideanLin A).sum_re_inner_apply_le_kyFanSum
      (frameOfMatrix U) (frameOfMatrix V) ((isMatrixIsometry_iff_orthonormal U).mp hU)
      ((isMatrixIsometry_iff_orthonormal V).mp hV)
/-- Supremum trace formula for the Ky Fan $k$-norm over $\mathcal{P}_k(n)$ when $k \le n$. -/
theorem kyFanNorm_eq_sSup_re_trace_partialIsometryOrderSet (A : Matrix (Fin n) (Fin n) ℂ)
    (hk : k ≤ n) :
    kyFanNorm A k = sSup ((fun M ↦ (A * M).trace.re) '' partialIsometryOrderSet n k) :=
  (isGreatest_re_trace_partialIsometryOrderSet A hk).csSup_eq.symm
/-- Attainment of `partialIsometryDiscrepancyNorm A k` over $\mathcal{P}_k^0(n)$ ($2 \le n$,
$1 \le k \le n$). -/
theorem isGreatest_re_trace_tracelessPartialIsometrySet (A : Matrix (Fin n) (Fin n) ℂ)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsGreatest ((fun M ↦ (A * M).trace.re) '' tracelessPartialIsometrySet n k)
      (partialIsometryDiscrepancyNorm A k) := by
  have hne := tracelessPartialIsometrySet_nonempty_iff.mpr (Or.inr ⟨hn, hkn⟩)
  have hcmp : IsCompact ((fun M ↦ (A * M).trace.re) '' tracelessPartialIsometrySet n k) :=
    (isCompact_tracelessPartialIsometrySet n k).image
      (Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace))
  have hk0 : k ≠ 0 := by omega
  rw [partialIsometryDiscrepancyNorm_def]; simp only [hk0, ↓reduceIte]
  exact hcmp.isGreatest_sSup (hne.image _)
/-- Supremum trace formula for `partialIsometryDiscrepancyNorm A k` over $\mathcal{P}_k^0(n)$
including $k = 0$. -/
theorem partialIsometryDiscrepancyNorm_eq_sSup_re_trace_tracelessPartialIsometrySet
    (A : Matrix (Fin n) (Fin n) ℂ) : partialIsometryDiscrepancyNorm A k =
      sSup ((fun M ↦ (A * M).trace.re) '' tracelessPartialIsometrySet n k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have h0 : tracelessPartialIsometrySet n 0 = {0} := by
      ext X; simp only [mem_tracelessPartialIsometrySet_iff, mem_partialIsometryOrderSet_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨U, V, _, _, hX⟩, _⟩ ↦ by
        rw [hX, Subsingleton.elim U 0, Subsingleton.elim V 0]; simp,
        fun h ↦ ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _, by simp [h]⟩, by simp [h]⟩⟩
    simp [partialIsometryDiscrepancyNorm_def, h0]
  · simp [partialIsometryDiscrepancyNorm_def, hk0]
/-- Common-phase variational characterization of `partialIsometryDiscrepancyNorm` ($2 \le n$,
$1 \le k \le n$). -/
theorem partialIsometryDiscrepancyNorm_eq_sSup_norm_sum_inner (A : Matrix (Fin n) (Fin n) ℂ)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) : partialIsometryDiscrepancyNorm A k =
      sSup ((fun p ↦ ‖∑ i : Fin k, inner ℂ (toEuclideanLin A (p.1 i)) (p.2 i)‖) ''
        variationalDiscrepancyFrameSet n k) := by
  have hgreat := isGreatest_re_trace_tracelessPartialIsometrySet A hn hk1 hkn
  have hne := exists_variationalDiscrepancyFrameSet hn hk1 hkn
  have hbdd : BddAbove ((fun p ↦ ‖∑ i : Fin k, inner ℂ (toEuclideanLin A (p.1 i)) (p.2 i)‖) ''
      variationalDiscrepancyFrameSet n k) :=
    ⟨kyFanNorm A k, fun _ ⟨⟨x, y⟩, ⟨hx, hy, _⟩, h⟩ ↦
      h ▸ (norm_sum_le _ _).trans (sum_norm_inner_le_kyFanNorm A hx hy)⟩
  refine le_antisymm ?_ (csSup_le (hne.image _) ?_)
  · obtain ⟨M, ⟨⟨U, V, hU, hV, rfl⟩, htr⟩, hM⟩ := hgreat.1
    have hp : (frameOfMatrix V, frameOfMatrix U) ∈ variationalDiscrepancyFrameSet n k :=
      ⟨(isMatrixIsometry_iff_orthonormal V).mp hV, (isMatrixIsometry_iff_orthonormal U).mp hU,
        sum_inner_eq_zero_symm (by rwa [← trace_mul_conjTranspose_eq_sum_inner])⟩
    calc partialIsometryDiscrepancyNorm A k = (A * (V * Uᴴ)).trace.re := hM.symm
      _ ≤ ‖(A * (V * Uᴴ)).trace‖ := Complex.re_le_norm _
      _ = ‖∑ i : Fin k, inner ℂ (toEuclideanLin A (frameOfMatrix V i)) (frameOfMatrix U i)‖ := by
          rw [trace_mul_mul_conjTranspose_eq_sum_inner, ← RCLike.norm_conj]; simp [map_sum]
      _ ≤ _ := le_csSup hbdd ⟨(frameOfMatrix V, frameOfMatrix U), hp, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hsum⟩, rfl⟩; dsimp only at hx hy hsum ⊢
    let z : ℂ := ∑ i : Fin k, inner ℂ (y i) (toEuclideanLin A (x i))
    let y' : Fin k → EuclideanSpace ℂ (Fin n) := fun i ↦ unitPhase z • y i
    let M : Matrix (Fin n) (Fin n) ℂ := matrixOfFrame x * (matrixOfFrame y')ᴴ
    have hMmem : M ∈ tracelessPartialIsometrySet n k :=
      ⟨⟨matrixOfFrame y', matrixOfFrame x,
        by rw [isMatrixIsometry_iff_orthonormal, frameOfMatrix_matrixOfFrame]
           exact orthonormal_phase_smul hy fun _ ↦ norm_unitPhase z,
        by rwa [isMatrixIsometry_iff_orthonormal, frameOfMatrix_matrixOfFrame], rfl⟩,
        by rw [trace_mul_conjTranspose_eq_sum_inner, frameOfMatrix_matrixOfFrame,
             frameOfMatrix_matrixOfFrame]
           exact sum_inner_eq_zero_symm
             (by simp_rw [y', inner_smul_right, ← Finset.mul_sum, hsum]; simp)⟩
    have htr : (A * M).trace = starRingEnd ℂ (unitPhase z) * z := by
      rw [trace_mul_mul_conjTranspose_eq_sum_inner, frameOfMatrix_matrixOfFrame,
        frameOfMatrix_matrixOfFrame]; simp_rw [y', inner_smul_left, ← Finset.mul_sum]; rfl
    have hconj : ∑ i : Fin k, inner ℂ (toEuclideanLin A (x i)) (y i) = starRingEnd ℂ z := by
      simp [z, map_sum]
    have hval : (A * M).trace.re = ‖∑ i : Fin k, inner ℂ (toEuclideanLin A (x i)) (y i)‖ := by
      rw [htr, conj_unitPhase_mul, Complex.ofReal_re, hconj, RCLike.norm_conj]
    exact hval ▸ hgreat.2 ⟨M, hMmem, rfl⟩
/-- At $k = 1$, `partialIsometryDiscrepancyNorm A 1 = variationalDiscrepancyNorm A 1`. -/
theorem partialIsometryDiscrepancyNorm_one_eq_variationalDiscrepancyNorm_one
    (A : Matrix (Fin n) (Fin n) ℂ) :
    partialIsometryDiscrepancyNorm A 1 = variationalDiscrepancyNorm A 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · have he1 : tracelessPartialIsometrySet n 1 = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (by rw [tracelessPartialIsometrySet_nonempty_iff]; omega)
    have he2 : variationalDiscrepancyFrameSet n 1 = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (by rw [variationalDiscrepancyFrameSet_nonempty_iff]; omega)
    simp [partialIsometryDiscrepancyNorm_def, variationalDiscrepancyNorm_def, he1, he2]
  · rw [partialIsometryDiscrepancyNorm_eq_sSup_norm_sum_inner A hn le_rfl (by omega),
      variationalDiscrepancyNorm_def]; simp
/-- When feasible, `partialIsometryDiscrepancyNorm A k ≤ variationalDiscrepancyNorm A k`. -/
theorem partialIsometryDiscrepancyNorm_le_variationalDiscrepancyNorm
    (A : Matrix (Fin n) (Fin n) ℂ) (hk : k = 0 ∨ (2 ≤ n ∧ k ≤ n)) :
    partialIsometryDiscrepancyNorm A k ≤ variationalDiscrepancyNorm A k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [partialIsometryDiscrepancyNorm_def, variationalDiscrepancyNorm_def]
  · obtain ⟨hn, hkn⟩ := hk.resolve_left hk0; have hk1 := Nat.pos_of_ne_zero hk0
    rw [partialIsometryDiscrepancyNorm_eq_sSup_norm_sum_inner A hn hk1 hkn,
      variationalDiscrepancyNorm_def]; simp only [hk0, ↓reduceIte]
    have hbdd : BddAbove ((fun p ↦ ∑ i : Fin k, ‖inner ℂ (toEuclideanLin A (p.1 i)) (p.2 i)‖) ''
        variationalDiscrepancyFrameSet n k) :=
      ⟨kyFanNorm A k, fun _ ⟨⟨x, y⟩, ⟨hx, hy, _⟩, h⟩ ↦ h ▸ sum_norm_inner_le_kyFanNorm A hx hy⟩
    refine csSup_le ((exists_variationalDiscrepancyFrameSet hn hk1 hkn).image _) ?_
    rintro _ ⟨p, hp, rfl⟩; exact (norm_sum_le _ _).trans (le_csSup hbdd ⟨p, hp, rfl⟩)

/-! ### 4. Dual-ball discrepancy norm and discrepancy values -/

/-- The Ky Fan dual convex body $\{X \in M_n(\mathbb{C}) : \|X\|_{(1)} \le 1,\;
\|X\|_{(n)} \le k\}$. -/
def kyFanDualBall (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | kyFanNorm X 1 ≤ 1 ∧ kyFanNorm X n ≤ k}
@[simp, grind =] theorem mem_kyFanDualBall_iff {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ kyFanDualBall n k ↔ kyFanNorm X 1 ≤ 1 ∧ kyFanNorm X n ≤ k := Iff.rfl
/-- The traceless Ky Fan dual convex body $\{X \in \mathrm{kyFanDualBall}\;n\;k :
\mathrm{tr}(X) = 0\}$. -/
def tracelessKyFanDualBall (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X ∈ kyFanDualBall n k | X.trace = 0}
@[simp, grind =] theorem mem_tracelessKyFanDualBall_iff {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ tracelessKyFanDualBall n k ↔ X ∈ kyFanDualBall n k ∧ X.trace = 0 := Iff.rfl
/-- Zero belongs to `kyFanDualBall n k`. -/
theorem zero_mem_kyFanDualBall (n k : ℕ) : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ kyFanDualBall n k := by
  simp [kyFanDualBall]
/-- Zero belongs to `tracelessKyFanDualBall n k`. -/
theorem zero_mem_tracelessKyFanDualBall (n k : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℂ) ∈ tracelessKyFanDualBall n k := by simp [tracelessKyFanDualBall]
/-- `kyFanDualBall n k` is convex. -/
theorem convex_kyFanDualBall (n k : ℕ) : Convex ℝ (kyFanDualBall n k) := by
  intro X hX Y hY a b ha hb hab
  have hsmul (t : ℝ) (ht : 0 ≤ t) (Z : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
      kyFanNorm (t • Z) m = t * kyFanNorm Z m := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), kyFanNorm_smul, RCLike.norm_ofReal, abs_of_nonneg ht]
  refine ⟨(kyFanNorm_add_le _ _ 1).trans ?_, (kyFanNorm_add_le _ _ n).trans ?_⟩
  · rw [hsmul a ha, hsmul b hb]; nlinarith [hX.1, hY.1]
  · rw [hsmul a ha, hsmul b hb]
    calc a * kyFanNorm X n + b * kyFanNorm Y n
        ≤ a * k + b * k := add_le_add (mul_le_mul_of_nonneg_left hX.2 ha)
          (mul_le_mul_of_nonneg_left hY.2 hb)
      _ = k := by rw [← add_mul, hab, one_mul]
/-- `tracelessKyFanDualBall n k` is convex. -/
theorem convex_tracelessKyFanDualBall (n k : ℕ) : Convex ℝ (tracelessKyFanDualBall n k) :=
  fun _ hX _ hY _ _ ha hb hab ↦ ⟨convex_kyFanDualBall n k hX.1 hY.1 ha hb hab, by
    rw [trace_add, trace_smul, trace_smul, hX.2, hY.2, smul_zero, smul_zero, add_zero]⟩
private lemma continuous_kyFanNorm_sq (k : ℕ) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ kyFanNorm A k) := by
  let E := EuclideanSpace ℂ (Fin n)
  let p : Seminorm ℂ (E →L[ℂ] E) :=
    (TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ E E k).toSeminorm.comp
      (ContinuousLinearMap.coeLM ℂ)
  have hp : Continuous p := p.continuous_of_finiteDimensional
  convert hp.comp (continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℂ)) using 1
  ext A; simp [p, kyFanNorm_def, coe_toEuclideanCLM_eq_toEuclideanLin]
/-- `kyFanDualBall n k` is compact. -/
theorem isCompact_kyFanDualBall (n k : ℕ) : IsCompact (kyFanDualBall n k) := by
  refine (isCompact_entrywiseClosedBall 1).of_isClosed_subset
    ((isClosed_le (continuous_kyFanNorm_sq 1) continuous_const).inter
      (isClosed_le (continuous_kyFanNorm_sq n) continuous_const)) fun X hX r s ↦ ?_
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let u : Fin 1 → EuclideanSpace ℂ (Fin n) := fun _ ↦ b r
  let v : Fin 1 → EuclideanSpace ℂ (Fin n) := fun _ ↦ b s
  have hu : Orthonormal ℂ u := b.orthonormal.comp _ (Function.injective_of_subsingleton _)
  have hv : Orthonormal ℂ v := b.orthonormal.comp _ (Function.injective_of_subsingleton _)
  have hle := (sum_norm_inner_le_kyFanNorm X hv hu).trans hX.1
  rw [Fin.sum_univ_one, norm_inner_symm] at hle
  rwa [show inner ℂ (u 0) (toEuclideanLin X (v 0)) = X r s by
    simp [u, v, b, EuclideanSpace.basisFun_apply, toLpLin_apply, PiLp.inner_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single]] at hle
/-- `tracelessKyFanDualBall n k` is compact. -/
theorem isCompact_tracelessKyFanDualBall (n k : ℕ) : IsCompact (tracelessKyFanDualBall n k) :=
  (isCompact_kyFanDualBall n k).inter_right
    (isClosed_eq continuous_id.matrix_trace continuous_const)

private def toEuclideanLinearIsometry {U : Matrix (Fin n) (Fin k) ℂ} (hU : IsMatrixIsometry U) :
    EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toLinearMap := toEuclideanLin U
  norm_map' y := by
    have h := inner_toEuclideanLin_toEuclideanLin U (1 : Matrix (Fin n) (Fin n) ℂ) y
    have h1 : toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) (toEuclideanLin U y) =
        toEuclideanLin U y := by simp
    have h2 : toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℂ) y = y := by simp
    rw [Matrix.mul_one, hU, h1, h2] at h
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h]
/-- Every partial isometry of order $k$ belongs to `kyFanDualBall n k`. -/
theorem partialIsometryOrderSet_subset_kyFanDualBall (n k : ℕ) :
    partialIsometryOrderSet n k ⊆ kyFanDualBall n k := by
  rintro X ⟨U, V, hU, hV, rfl⟩
  let fU := toEuclideanLinearIsometry hU; let fV := toEuclideanLinearIsometry hV
  have hcomp : toEuclideanLin (V * Uᴴ) =
      (fV.toLinearMap ∘ₗ toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℂ)) ∘ₗ
        LinearMap.adjoint fU.toLinearMap := by
    ext y r; dsimp only [fU, fV, toEuclideanLinearIsometry]
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      (toEuclideanLin_conjTranspose_eq_adjoint U).symm]; simp [Matrix.mulVec_mulVec]
  have hkf (m : ℕ) : kyFanNorm (V * Uᴴ) m = (min m k : ℕ) := by
    rw [kyFanNorm_def, LinearMap.kyFanSum_def, hcomp,
      LinearMap.singularValues_comp_adjoint_linearIsometry,
      LinearMap.singularValues_linearIsometry_comp, ← LinearMap.kyFanSum_def, ← kyFanNorm_def,
      kyFanNorm_eq_prefixSum_singularValuesVec, singularValuesVec_one, Pi.one_def,
      TauCeti.prefixSum_eq_sum_range m (fun _ : ℕ ↦ (1 : ℝ))]; simp
  refine ⟨?_, ?_⟩ <;> rw [hkf]
  · exact_mod_cast min_le_left 1 k
  · exact_mod_cast min_le_right n k
/-- Every traceless partial isometry of order $k$ belongs to `tracelessKyFanDualBall n k`. -/
theorem tracelessPartialIsometrySet_subset_tracelessKyFanDualBall (n k : ℕ) :
    tracelessPartialIsometrySet n k ⊆ tracelessKyFanDualBall n k :=
  fun _ ⟨hX, htr⟩ ↦ ⟨partialIsometryOrderSet_subset_kyFanDualBall n k hX, htr⟩
/-- Dual Hölder inequality: $\mathrm{Re}\,\mathrm{tr}(B M) \le \|B\|_{(k)}$ for
$M \in \mathrm{kyFanDualBall}\;n\;k$. -/
theorem re_trace_mul_le_kyFanNorm_of_mem_kyFanDualBall (B : Matrix (Fin n) (Fin n) ℂ)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ kyFanDualBall n k) :
    (B * M).trace.re ≤ kyFanNorm B k := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp [Subsingleton.elim B 0]
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary M
  let C : Matrix (Fin n) (Fin n) ℂ := V.1 * B * U.1
  let c : Fin n → ℝ := fun j ↦ (toEuclideanLin M).singularValues j
  have htr : (B * M).trace.re = ∑ j : Fin n, c j * (C j j).re := by
    have hmul : (B * M).trace = (C * diagonal (fun j : Fin n ↦ (c j : ℂ))).trace := by
      conv_lhs => rw [hSVD]
      rw [← Matrix.mul_assoc B, trace_mul_comm]; simp only [C, Matrix.mul_assoc]; rfl
    rw [hmul]; simp only [trace, diag_apply, mul_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have hdiag (j : Fin n) : RCLike.re (inner ℂ (b j) (toEuclideanLin C (b j))) = (C j j).re := by
    simp [b, EuclideanSpace.basisFun_apply, toLpLin_apply, PiLp.inner_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single]
  have hstep1 := (toEuclideanLin C).sum_antitone_mul_re_inner_le_sum_mul_singularValues
    b b b.orthonormal b.orthonormal (w := fun i ↦ (toEuclideanLin M).singularValues i)
    (fun i _ ↦ (toEuclideanLin M).singularValues_antitone (Nat.le_succ i))
    ((toEuclideanLin M).singularValues_nonneg _)
  simp_rw [hdiag] at hstep1
  have hc1 (j : Fin n) : c j ≤ 1 :=
    ((toEuclideanLin M).singularValues_antitone (Nat.zero_le j)).trans <| by
      simpa [kyFanNorm_def, LinearMap.kyFanSum_def] using hM.1
  have hck : ∑ j : Fin n, c j ≤ k := by
    have hsum : ∑ j : Fin n, c j = kyFanNorm M n := by
      rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl]; rfl
    exact hsum.trans_le hM.2
  let efin : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) ≃ Fin n :=
    finCongr finrank_euclideanSpace_fin
  have hstep2 := (toEuclideanLin C).sum_singularValues_mul_le_kyFanSum
    (k := k) (c := c ∘ efin) (fun j ↦ (toEuclideanLin M).singularValues_nonneg (efin j))
    (fun _ ↦ hc1 _) (by simpa [Equiv.sum_comp efin c] using hck)
  have hrew := Equiv.sum_comp efin (fun j : Fin n ↦ (toEuclideanLin C).singularValues j * c j)
  simp only [efin, finCongr_apply, Fin.val_cast, Function.comp_apply] at hrew hstep2
  rw [hrew] at hstep2
  have hstep2' : ∑ j : Fin n, c j * (toEuclideanLin C).singularValues j ≤ kyFanNorm B k := by
    have hU : kyFanNorm C k = kyFanNorm B k := by
      dsimp only [C]; rw [kyFanNorm_mul_unitary, kyFanNorm_unitary_mul]
    simpa only [c, mul_comm, ← kyFanNorm_def, hU] using hstep2
  linarith

/-- Dual-ball $k$-th **discrepancy norm** maximizing $\mathrm{Re}\,\mathrm{tr}(A M)$ over
`tracelessKyFanDualBall n k`. -/
def discrepancyNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ :=
  sSup ((fun M ↦ (A * M).trace.re) '' tracelessKyFanDualBall n k)
theorem discrepancyNorm_def (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm A k = sSup ((fun M ↦ (A * M).trace.re) '' tracelessKyFanDualBall n k) := by rfl
/-- `discrepancyNorm A k` is attained on `tracelessKyFanDualBall n k` for all `n` and `k`. -/
theorem isGreatest_re_trace_tracelessKyFanDualBall (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    IsGreatest ((fun M ↦ (A * M).trace.re) '' tracelessKyFanDualBall n k) (discrepancyNorm A k) :=
  ((isCompact_tracelessKyFanDualBall n k).image
    (Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)))
    |>.isGreatest_sSup ⟨0, ⟨0, zero_mem_tracelessKyFanDualBall n k, by simp⟩⟩
@[simp, grind =] theorem discrepancyNorm_zero_right (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyNorm A 0 = 0 := by
  have hgreat := isGreatest_re_trace_tracelessKyFanDualBall A 0
  refine le_antisymm ?_ (hgreat.2 ⟨0, zero_mem_tracelessKyFanDualBall n 0, by simp⟩)
  obtain ⟨M, ⟨hM, _⟩, hval⟩ := hgreat.1
  exact hval.symm.trans_le ((re_trace_mul_le_kyFanNorm_of_mem_kyFanDualBall A hM).trans_eq
    (kyFanNorm_zero_right A))
@[simp] theorem discrepancyNorm_zero_left (k : ℕ) :
    discrepancyNorm (0 : Matrix (Fin n) (Fin n) ℂ) k = 0 := by
  have hgreat := isGreatest_re_trace_tracelessKyFanDualBall (0 : Matrix (Fin n) (Fin n) ℂ) k
  refine le_antisymm ?_ (hgreat.2 ⟨0, zero_mem_tracelessKyFanDualBall n k, by simp⟩)
  obtain ⟨M, _, hval⟩ := hgreat.1; simpa using hval.symm.le
/-- `discrepancyNorm A k` is always nonnegative. -/
theorem discrepancyNorm_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : 0 ≤ discrepancyNorm A k :=
  (isGreatest_re_trace_tracelessKyFanDualBall A k).2
    ⟨0, zero_mem_tracelessKyFanDualBall n k, by simp⟩
/-- `partialIsometryDiscrepancyNorm A k` is bounded above by `discrepancyNorm A k`. -/
theorem partialIsometryDiscrepancyNorm_le_discrepancyNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    partialIsometryDiscrepancyNorm A k ≤ discrepancyNorm A k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp [partialIsometryDiscrepancyNorm_def]
  rw [partialIsometryDiscrepancyNorm_def]; simp only [hk0, ↓reduceIte]
  rcases (tracelessPartialIsometrySet n k).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]; exact discrepancyNorm_nonneg A k
  · exact csSup_le (hne.image _) fun _ ⟨M, hM, h⟩ ↦ h ▸
      (isGreatest_re_trace_tracelessKyFanDualBall A k).2
        ⟨M, tracelessPartialIsometrySet_subset_tracelessKyFanDualBall n k hM, rfl⟩
/-- Dual scalar-shift upper bound: $\|A\|_{(k)}^\delta \le \|A - \alpha I_n\|_{(k)}$. -/
theorem discrepancyNorm_le_kyFanNorm_sub_smul (A : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) (k : ℕ) :
    discrepancyNorm A k ≤ kyFanNorm (A - α • 1) k := by
  obtain ⟨M, ⟨hM, htr⟩, hval⟩ := (isGreatest_re_trace_tracelessKyFanDualBall A k).1
  have hshift : ((A - α • (1 : Matrix (Fin n) (Fin n) ℂ)) * M).trace = (A * M).trace := by
    rw [sub_mul, smul_mul, one_mul, trace_sub, trace_smul, htr, smul_zero, sub_zero]
  calc discrepancyNorm A k = (A * M).trace.re := hval.symm
    _ = ((A - α • 1) * M).trace.re := by rw [hshift]
    _ ≤ kyFanNorm (A - α • 1) k := re_trace_mul_le_kyFanNorm_of_mem_kyFanDualBall _ hM
/-- Every discrepancy norm is bounded above by the corresponding Ky Fan norm. -/
theorem discrepancyNorm_le_kyFanNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm A k ≤ kyFanNorm A k := by
  simpa using discrepancyNorm_le_kyFanNorm_sub_smul A 0 k
/-- Triangle inequality for `discrepancyNorm`. -/
theorem discrepancyNorm_add_le (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm (A + B) k ≤ discrepancyNorm A k + discrepancyNorm B k := by
  obtain ⟨M, hM, hval⟩ := (isGreatest_re_trace_tracelessKyFanDualBall (A + B) k).1
  have hA := (isGreatest_re_trace_tracelessKyFanDualBall A k).2 ⟨M, hM, rfl⟩
  have hB := (isGreatest_re_trace_tracelessKyFanDualBall B k).2 ⟨M, hM, rfl⟩
  dsimp only at hval hA hB; rw [add_mul, trace_add, Complex.add_re] at hval; linarith
@[simp] theorem discrepancyNorm_smul (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm (c • A) k = ‖c‖ * discrepancyNorm A k := by
  have hle (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
      discrepancyNorm (c • A) k ≤ ‖c‖ * discrepancyNorm A k := by
    rcases eq_or_ne c 0 with rfl | hc; · simp
    obtain ⟨M, ⟨hM, htr⟩, hval⟩ := (isGreatest_re_trace_tracelessKyFanDualBall (c • A) k).1
    let u : ℂ := unitPhase c; have hu : ‖u‖ = 1 := norm_unitPhase c
    have hcu : c = (‖c‖ : ℂ) * u := by
      simp only [u, unitPhase, hc, ↓reduceIte,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]
    have huM : u • M ∈ tracelessKyFanDualBall n k :=
      ⟨⟨by rw [kyFanNorm_smul, hu, one_mul]; exact hM.1,
        by rw [kyFanNorm_smul, hu, one_mul]; exact hM.2⟩, by rw [trace_smul, htr, smul_zero]⟩
    have hbound := (isGreatest_re_trace_tracelessKyFanDualBall A k).2 ⟨u • M, huM, rfl⟩
    dsimp only at hval hbound
    have hmat : (c • A) * M = (‖c‖ : ℂ) • (A * (u • M)) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← hcu]
    rw [← hval, show ((c • A) * M).trace.re = ‖c‖ * (A * (u • M)).trace.re by
      rw [hmat, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]]
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg c)
  rcases eq_or_ne c 0 with rfl | hc; · simp
  refine (hle c A).antisymm ?_
  have h := hle c⁻¹ (c • A)
  rwa [inv_smul_smul₀ hc, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr hc)] at h
/-- `discrepancyNorm A` is monotone. -/
theorem monotone_discrepancyNorm (A : Matrix (Fin n) (Fin n) ℂ) :
    Monotone (discrepancyNorm A) := fun _ _ hk ↦ by
  obtain ⟨M, ⟨⟨hM1, hMn⟩, htr⟩, hval⟩ := (isGreatest_re_trace_tracelessKyFanDualBall A _).1
  exact hval.symm.trans_le ((isGreatest_re_trace_tracelessKyFanDualBall A _).2
    ⟨M, ⟨⟨hM1, hMn.trans (Nat.cast_le.mpr hk)⟩, htr⟩, rfl⟩)
/-- Beyond `n`, `discrepancyNorm A k` stabilizes at `discrepancyNorm A n`. -/
theorem discrepancyNorm_of_le (A : Matrix (Fin n) (Fin n) ℂ) (hk : n ≤ k) :
    discrepancyNorm A k = discrepancyNorm A n := by
  have hball : tracelessKyFanDualBall n k = tracelessKyFanDualBall n n := by
    ext X; simp only [mem_tracelessKyFanDualBall_iff, mem_kyFanDualBall_iff]
    refine and_congr_left fun _ ↦ and_congr_right fun hX1 ↦ ?_
    have hXn : kyFanNorm X n ≤ n := by
      rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl]
      calc ∑ j : Fin n, singularValuesVec X j ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
            ((toEuclideanLin X).singularValues_antitone (Nat.zero_le j)).trans
              (by simpa [kyFanNorm_def, LinearMap.kyFanSum_def] using hX1)
        _ = n := by simp
    exact ⟨fun _ ↦ hXn, fun h ↦ h.trans (Nat.cast_le.mpr hk)⟩
  rw [discrepancyNorm_def, discrepancyNorm_def, hball]

/-- The vector $\boldsymbol{\delta}(A) \in \mathbb{R}^n$ of **discrepancy values** of $A$. -/
def discrepancyValues (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℝ :=
  fun k ↦ discrepancyNorm A ((k : ℕ) + 1) - discrepancyNorm A (k : ℕ)
theorem discrepancyValues_def (A : Matrix (Fin n) (Fin n) ℂ) : discrepancyValues A =
    fun k : Fin n ↦ discrepancyNorm A ((k : ℕ) + 1) - discrepancyNorm A (k : ℕ) := by rfl
@[simp, grind =] theorem discrepancyValues_apply (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    discrepancyValues A k = discrepancyNorm A ((k : ℕ) + 1) - discrepancyNorm A (k : ℕ) := by rfl
/-- Every discrepancy value is nonnegative. -/
theorem discrepancyValues_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    0 ≤ discrepancyValues A i := sub_nonneg.mpr (monotone_discrepancyNorm A (Nat.le_succ _))
/-- Prefix sums of `discrepancyValues A` telescope to `discrepancyNorm A k` for $k \le n$. -/
theorem prefixSum_discrepancyValues (A : Matrix (Fin n) (Fin n) ℂ) (hk : k ≤ n) :
    TauCeti.prefixSum k (discrepancyValues A) = discrepancyNorm A k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm := Nat.lt_of_succ_le hk
    rw [TauCeti.prefixSum_succ hm, ih hm.le, discrepancyValues_apply]; ring
@[simp] theorem discrepancyValues_zero :
    discrepancyValues (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by ext i; simp [discrepancyValues_apply]
@[simp] theorem discrepancyValues_smul (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues (c • A) = ‖c‖ • discrepancyValues A := by
  ext i; simp only [discrepancyValues_apply, discrepancyNorm_smul, Pi.smul_apply, smul_eq_mul]; ring

/-! ### 5. Invariances of discrepancy norms and values, and the $2 \times 2$ counterexample -/

private lemma conjTranspose_unitary_conj (U : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
      ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ = A := by
  have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose]
  calc U.1ᴴ * (U.1 * A * U.1ᴴ) * U.1 = (U.1ᴴ * U.1) * A * (U.1ᴴ * U.1) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [hU, one_mul, mul_one]
private lemma discrepancyNorm_unitary_conj_le (U : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) k ≤
      discrepancyNorm A k := by
  obtain ⟨M, ⟨⟨hM1, hMn⟩, htr⟩, hval⟩ :=
    (isGreatest_re_trace_tracelessKyFanDualBall (U.1 * A * U.1ᴴ) k).1
  let M' := ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * M * U.1
  have hU1 : U.1 * U.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hM' : M' ∈ tracelessKyFanDualBall n k :=
    ⟨⟨by dsimp only [M']; rwa [kyFanNorm_mul_unitary, kyFanNorm_unitary_mul],
      by dsimp only [M']; rwa [kyFanNorm_mul_unitary, kyFanNorm_unitary_mul]⟩,
      by simp only [M', Unitary.coe_star, star_eq_conjTranspose]; rw [trace_mul_cycle, hU1,
        one_mul, htr]⟩
  have htr_eq : ((U.1 * A * U.1ᴴ) * M).trace = (A * M').trace := by
    simp only [M', Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [← hval]; dsimp only; rw [htr_eq]
  exact (isGreatest_re_trace_tracelessKyFanDualBall A k).2 ⟨M', hM', rfl⟩
/-- Unitary similarity invariance of `discrepancyNorm`. -/
@[simp] theorem discrepancyNorm_unitary_conj (U : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) k =
      discrepancyNorm A k :=
  (discrepancyNorm_unitary_conj_le U A k).antisymm <| by
    have h := discrepancyNorm_unitary_conj_le (star U)
      ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) k
    rwa [conjTranspose_unitary_conj] at h
@[simp] theorem discrepancyNorm_unitary_mul_mul_star (U : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm ((U : Matrix (Fin n) (Fin n) ℂ) * A * (star U : Matrix (Fin n) (Fin n) ℂ)) k =
      discrepancyNorm A k := by simp [star_eq_conjTranspose]
/-- Unitary similarity invariance of `discrepancyValues`. -/
@[simp] theorem discrepancyValues_unitary_conj (U : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      discrepancyValues A := by ext i; simp [discrepancyValues_apply]
@[simp] theorem discrepancyValues_unitary_mul_mul_star (U : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues ((U : Matrix (Fin n) (Fin n) ℂ) * A * (star U : Matrix (Fin n) (Fin n) ℂ)) =
      discrepancyValues A := by simp [star_eq_conjTranspose]
/-- Conjugate-transpose invariance of `discrepancyNorm`. -/
@[simp] theorem discrepancyNorm_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm Aᴴ k = discrepancyNorm A k := by
  have hle (B : Matrix (Fin n) (Fin n) ℂ) : discrepancyNorm Bᴴ k ≤ discrepancyNorm B k := by
    obtain ⟨M, ⟨⟨hM1, hMn⟩, htr⟩, hval⟩ := (isGreatest_re_trace_tracelessKyFanDualBall Bᴴ k).1
    have hMh : Mᴴ ∈ tracelessKyFanDualBall n k :=
      ⟨⟨by simpa using hM1, by simpa using hMn⟩, by rw [trace_conjTranspose, htr, star_zero]⟩
    have hre : (Bᴴ * M).trace.re = (B * Mᴴ).trace.re := by
      rw [show (B * Mᴴ).trace = star ((Bᴴ * M).trace) by
        rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm],
        Complex.star_def, Complex.conj_re]
    rw [← hval]; dsimp only; rw [hre]
    exact (isGreatest_re_trace_tracelessKyFanDualBall B k).2 ⟨Mᴴ, hMh, rfl⟩
  exact (hle A).antisymm (by simpa using hle Aᴴ)
@[simp] theorem discrepancyValues_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues Aᴴ = discrepancyValues A := by ext i; simp [discrepancyValues_apply]
/-- Phase-rotation invariance of `discrepancyNorm`. -/
theorem discrepancyNorm_exp_I_mul_smul (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm (Complex.exp (Complex.I * (θ : ℂ)) • A) k = discrepancyNorm A k := by
  rw [discrepancyNorm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
/-- Phase-rotation invariance of `discrepancyValues`. -/
theorem discrepancyValues_exp_I_mul_smul (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues (Complex.exp (Complex.I * (θ : ℂ)) • A) = discrepancyValues A := by
  rw [discrepancyValues_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_smul]
/-- Scalar-shift invariance of `discrepancyNorm` and `discrepancyValues`. -/
@[simp] theorem discrepancyNorm_sub_smul_one (A : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) (k : ℕ) :
    discrepancyNorm (A - α • 1) k = discrepancyNorm A k := by
  rw [discrepancyNorm_def, discrepancyNorm_def]; congr 1; ext r; simp only [Set.mem_image]
  exact exists_congr fun M ↦ and_congr_right fun hM ↦ by
    rw [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, hM.2, smul_zero, sub_zero]
@[simp] theorem discrepancyNorm_add_smul_one (A : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) (k : ℕ) :
    discrepancyNorm (A + α • 1) k = discrepancyNorm A k := by
  simpa [sub_neg_eq_add] using discrepancyNorm_sub_smul_one A (-α) k
@[simp] theorem discrepancyNorm_one (k : ℕ) :
    discrepancyNorm (1 : Matrix (Fin n) (Fin n) ℂ) k = 0 := by
  simpa using discrepancyNorm_add_smul_one (0 : Matrix (Fin n) (Fin n) ℂ) 1 k
@[simp] theorem discrepancyValues_sub_smul_one (A : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) :
    discrepancyValues (A - α • 1) = discrepancyValues A := by ext i; simp [discrepancyValues_apply]
@[simp] theorem discrepancyValues_add_smul_one (A : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) :
    discrepancyValues (A + α • 1) = discrepancyValues A := by ext i; simp [discrepancyValues_apply]
@[simp] theorem discrepancyValues_one :
    discrepancyValues (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simpa using discrepancyValues_add_smul_one (0 : Matrix (Fin n) (Fin n) ℂ) 1
/-- Scalar multiples of the identity matrix have zero discrepancy values. -/
theorem discrepancyValues_smul_one (α : ℂ) :
    discrepancyValues (α • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  simp
/-- Unitary similarity invariance of `variationalDiscrepancyNorm`. -/
@[simp] theorem variationalDiscrepancyNorm_unitary_conj (U : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    variationalDiscrepancyNorm ((U : Matrix (Fin n) (Fin n) ℂ) * A *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) k = variationalDiscrepancyNorm A k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp [variationalDiscrepancyNorm_def]
  rw [variationalDiscrepancyNorm_def, variationalDiscrepancyNorm_def]
  simp only [hk0, ↓reduceIte]; congr 1
  let Q := UnitaryGroup.toLinearIsometryEquiv (star U)
  have hQapply (v : EuclideanSpace ℂ (Fin n)) :
      Q (toEuclideanLin (U.1 * A * U.1ᴴ) v) = toEuclideanLin A (Q v) := by
    have hU1 : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    ext r; simp only [Q, UnitaryGroup.toLinearIsometryEquiv_apply, Unitary.coe_star,
      star_eq_conjTranspose, toLpLin_apply, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc U.1 A, ← Matrix.mul_assoc U.1ᴴ U.1, hU1, one_mul]
  ext val; simp only [Set.mem_image, Prod.exists]
  refine ⟨fun ⟨x, y, ⟨hx, hy, hsum⟩, h⟩ ↦ ?_, fun ⟨x, y, ⟨hx, hy, hsum⟩, h⟩ ↦ ?_⟩
  · exact ⟨Q ∘ x, Q ∘ y, ⟨hx.comp_linearIsometryEquiv Q, hy.comp_linearIsometryEquiv Q,
      by simpa [Function.comp_apply, Q.inner_map_map] using hsum⟩, (Finset.sum_congr rfl fun i _ ↦
        by dsimp only [Function.comp_apply]; rw [← hQapply, Q.inner_map_map]).trans h⟩
  · exact ⟨Q.symm ∘ x, Q.symm ∘ y, ⟨hx.comp_linearIsometryEquiv Q.symm,
      hy.comp_linearIsometryEquiv Q.symm,
      by simpa [Function.comp_apply, Q.symm.inner_map_map] using hsum⟩,
      (Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [Function.comp_apply]
        rw [← Q.inner_map_map, hQapply, Q.apply_symm_apply, Q.apply_symm_apply]).trans h⟩
/-- Conjugate-transpose invariance of `variationalDiscrepancyNorm`. -/
@[simp] theorem variationalDiscrepancyNorm_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    variationalDiscrepancyNorm Aᴴ k = variationalDiscrepancyNorm A k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp [variationalDiscrepancyNorm_def]
  rw [variationalDiscrepancyNorm_def, variationalDiscrepancyNorm_def]
  simp only [hk0, ↓reduceIte]; congr 1; ext val; simp only [Set.mem_image, Prod.exists]
  have hterm (x y : EuclideanSpace ℂ (Fin n)) :
      ‖inner ℂ (toEuclideanLin Aᴴ y) x‖ = ‖inner ℂ (toEuclideanLin A x) y‖ := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, norm_inner_symm]
  exact ⟨fun ⟨x, y, ⟨hx, hy, hsum⟩, h⟩ ↦ ⟨y, x, ⟨hy, hx, sum_inner_eq_zero_symm hsum⟩,
    (Finset.sum_congr rfl fun i _ ↦ (hterm (y i) (x i)).symm).trans h⟩,
    fun ⟨x, y, ⟨hx, hy, hsum⟩, h⟩ ↦ ⟨y, x, ⟨hy, hx, sum_inner_eq_zero_symm hsum⟩,
      (Finset.sum_congr rfl fun i _ ↦ hterm (x i) (y i)).trans h⟩⟩
/-- Phase-rotation invariance of `variationalDiscrepancyNorm`. -/
@[simp] theorem variationalDiscrepancyNorm_exp_I_mul_smul (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) : variationalDiscrepancyNorm (Complex.exp (Complex.I * (θ : ℂ)) • A) k =
      variationalDiscrepancyNorm A k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp [variationalDiscrepancyNorm_def]
  rw [variationalDiscrepancyNorm_def, variationalDiscrepancyNorm_def]
  simp only [hk0, ↓reduceIte]; congr 1; ext val; simp only [Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    simp [map_smul, inner_smul_left, show ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]]
/-- Scalar-shift invariance of `partialIsometryDiscrepancyNorm` and $k=1$
`variationalDiscrepancyNorm`. -/
@[simp] theorem partialIsometryDiscrepancyNorm_sub_smul_one (A : Matrix (Fin n) (Fin n) ℂ)
    (α : ℂ) (k : ℕ) :
    partialIsometryDiscrepancyNorm (A - α • 1) k = partialIsometryDiscrepancyNorm A k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp [partialIsometryDiscrepancyNorm_def]
  rw [partialIsometryDiscrepancyNorm_def, partialIsometryDiscrepancyNorm_def]
  simp only [hk0, ↓reduceIte]; congr 1; ext r; simp only [Set.mem_image]
  exact exists_congr fun M ↦ and_congr_right fun hM ↦ by
    rw [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, hM.2, smul_zero, sub_zero]
@[simp] theorem variationalDiscrepancyNorm_sub_smul_one_one (A : Matrix (Fin n) (Fin n) ℂ)
    (α : ℂ) : variationalDiscrepancyNorm (A - α • 1) 1 = variationalDiscrepancyNorm A 1 := by
  rw [← partialIsometryDiscrepancyNorm_one_eq_variationalDiscrepancyNorm_one,
    partialIsometryDiscrepancyNorm_sub_smul_one,
    partialIsometryDiscrepancyNorm_one_eq_variationalDiscrepancyNorm_one]
private lemma variationalDiscrepancyNorm_le_kyFanNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    variationalDiscrepancyNorm A k ≤ kyFanNorm A k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp [variationalDiscrepancyNorm_def]
  rw [variationalDiscrepancyNorm_def]; simp only [hk0, ↓reduceIte]
  rcases (variationalDiscrepancyFrameSet n k).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]; exact kyFanNorm_nonneg A k
  · exact csSup_le (hne.image _) fun _ ⟨⟨x, y⟩, ⟨hx, hy, _⟩, h⟩ ↦
      h ▸ sum_norm_inner_le_kyFanNorm A hx hy

end Discrepancy

private lemma mem_unitaryGroup_diagonal_fin_two {a b : ℂ} (ha : star a * a = 1)
    (hb : star b * b = 1) : diagonal ![a, b] ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simpa
private lemma variationalDiscrepancyNorm_diagonal_one_I_two :
    variationalDiscrepancyNorm (diagonal ![1, Complex.I]) 2 = 2 := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]
  have hA₀U : A₀ ∈ unitaryGroup (Fin 2) ℂ :=
    mem_unitaryGroup_diagonal_fin_two (by simp) (by simp)
  have hKF : kyFanNorm A₀ 2 = 2 := by
    rw [show A₀ = (⟨A₀, hA₀U⟩ : unitaryGroup (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) by simp,
      kyFanNorm_unitary_mul, kyFanNorm_eq_prefixSum_singularValuesVec,
      TauCeti.prefixSum_of_le le_rfl, singularValuesVec_one]; norm_num
  refine le_antisymm ((variationalDiscrepancyNorm_le_kyFanNorm A₀ 2).trans_eq hKF) ?_
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let y : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ (if i = 0 then (1 : ℂ) else -1) • b i
  have hmem : ((b : Fin 2 → EuclideanSpace ℂ (Fin 2)), y) ∈ variationalDiscrepancyFrameSet 2 2 :=
    ⟨b.orthonormal, orthonormal_phase_smul b.orthonormal fun i ↦ by fin_cases i <;> simp,
      by rw [Fin.sum_univ_two]; simp [y]⟩
  have hval : ∑ i : Fin 2, ‖inner ℂ (toEuclideanLin A₀ (b i)) (y i)‖ = 2 := by
    rw [Fin.sum_univ_two]; simp [A₀, y, b, EuclideanSpace.basisFun_apply, toLpLin_apply,
      PiLp.inner_apply, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single]; norm_num
  have hbdd : BddAbove ((fun p ↦ ∑ i : Fin 2, ‖inner ℂ (toEuclideanLin A₀ (p.1 i)) (p.2 i)‖) ''
      variationalDiscrepancyFrameSet 2 2) :=
    ⟨kyFanNorm A₀ 2, fun _ ⟨⟨u, v⟩, ⟨hu, hv, _⟩, h⟩ ↦ h ▸ sum_norm_inner_le_kyFanNorm A₀ hu hv⟩
  rw [variationalDiscrepancyNorm_def]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  exact hval ▸ le_csSup hbdd ⟨(b, y), hmem, rfl⟩
private lemma kyFanNorm_diagonal_one_I_sub_half_smul_two :
    kyFanNorm (diagonal ![1, Complex.I] - ((1 + Complex.I) / 2 : ℂ) • 1) 2 = Real.sqrt 2 := by
  have hDU : diagonal ![1, (-1 : ℂ)] ∈ unitaryGroup (Fin 2) ℂ :=
    mem_unitaryGroup_diagonal_fin_two (by simp) (by simp)
  have hmat : (diagonal ![1, Complex.I] - ((1 + Complex.I) / 2 : ℂ) • 1) = ((1 - Complex.I) / 2) •
      ((⟨diagonal ![1, -1], hDU⟩ : unitaryGroup (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hnorm : ‖((1 - Complex.I) / 2 : ℂ)‖ * 2 = Real.sqrt 2 := by
    rw [norm_div, Complex.norm_ofNat, div_mul_cancel₀ _ two_ne_zero, Complex.norm_def]
    congr 1; simp [Complex.normSq_apply]; norm_num
  rw [hmat, kyFanNorm_smul, kyFanNorm_unitary_mul, kyFanNorm_eq_prefixSum_singularValuesVec,
    TauCeti.prefixSum_of_le le_rfl, singularValuesVec_one]; simpa using hnorm
/-- Source note disproof ($n = 2, k = 2$): `variationalDiscrepancyNorm` $\ne$
`partialIsometryDiscrepancyNorm` on $\mathrm{diag}(1, i)$. -/
theorem variationalDiscrepancyNorm_two_ne_partialIsometryDiscrepancyNorm_two :
    variationalDiscrepancyNorm (diagonal ![1, Complex.I]) 2 ≠
      partialIsometryDiscrepancyNorm (diagonal ![1, Complex.I]) 2 := by
  have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hle := (partialIsometryDiscrepancyNorm_le_discrepancyNorm (diagonal ![1, Complex.I]) 2).trans
    ((discrepancyNorm_le_kyFanNorm_sub_smul _ ((1 + Complex.I) / 2) 2).trans_eq
      kyFanNorm_diagonal_one_I_sub_half_smul_two)
  rw [variationalDiscrepancyNorm_diagonal_one_I_two]; linarith
/-- Source note disproof ($n = 2, k = 2$): `variationalDiscrepancyNorm` exceeds
`discrepancyNorm` on $\mathrm{diag}(1, i)$. -/
theorem not_variationalDiscrepancyNorm_two_le_discrepancyNorm_two :
    ¬ variationalDiscrepancyNorm (diagonal ![1, Complex.I]) 2 ≤
        discrepancyNorm (diagonal ![1, Complex.I]) 2 := by
  have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hle := (discrepancyNorm_le_kyFanNorm_sub_smul (diagonal ![1, Complex.I])
    ((1 + Complex.I) / 2) 2).trans_eq kyFanNorm_diagonal_one_I_sub_half_smul_two
  rw [variationalDiscrepancyNorm_diagonal_one_I_two]; linarith
/-- Source note disproof ($n = 2, k = 2$): `variationalDiscrepancyNorm` fails shift invariance
on $\mathrm{diag}(1, i)$. -/
theorem variationalDiscrepancyNorm_sub_smul_one_two_ne :
    variationalDiscrepancyNorm (diagonal ![1, Complex.I] - ((1 + Complex.I) / 2 : ℂ) • 1) 2 ≠
      variationalDiscrepancyNorm (diagonal ![1, Complex.I]) 2 := by
  have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hle := (variationalDiscrepancyNorm_le_kyFanNorm
    (diagonal ![1, Complex.I] - ((1 + Complex.I) / 2 : ℂ) • 1) 2).trans_eq
    kyFanNorm_diagonal_one_I_sub_half_smul_two
  rw [variationalDiscrepancyNorm_diagonal_one_I_two]; linarith

/-! ### 6. Spectral spread, discrepancy-rank, pair discrepancy values, and block averaging -/

section SharedCarriers
variable {n k : ℕ}

/-- Spectral spread $\mathrm{spr}^+(A)$ of a Hermitian matrix $A \in M_n(\mathbb{C})$. -/
def spectralSpread {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : Fin (n / 2) → ℝ :=
  fun i ↦ hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; omega⟩ -
    hA.eigenvalues₀ ⟨n - 1 - i, by rw [Fintype.card_fin]; omega⟩
theorem spectralSpread_def {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    spectralSpread hA = fun i : Fin (n / 2) ↦
      hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; omega⟩ -
        hA.eigenvalues₀ ⟨n - 1 - i, by rw [Fintype.card_fin]; omega⟩ := by rfl
@[simp, grind =] theorem spectralSpread_apply {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i : Fin (n / 2)) :
    spectralSpread hA i = hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; omega⟩ -
      hA.eigenvalues₀ ⟨n - 1 - i, by rw [Fintype.card_fin]; omega⟩ := by rfl
/-- `spectralSpread hA` is antitone. -/
theorem antitone_spectralSpread {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    Antitone (spectralSpread hA) := fun i j hij ↦
  sub_le_sub (hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij))
    (hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by have := Fin.le_def.mp hij; omega)))
/-- Every entry of `spectralSpread hA` is nonnegative. -/
theorem spectralSpread_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (i : Fin (n / 2)) : 0 ≤ spectralSpread hA i :=
  sub_nonneg.mpr (hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)))

/-- Discrepancy-rank $r^\delta(A)$: the number of nonzero entries of `discrepancyValues A`. -/
def discrepancyRank (A : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  Nat.card {i : Fin n // discrepancyValues A i ≠ 0}
theorem discrepancyRank_def (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyRank A = Nat.card {i : Fin n // discrepancyValues A i ≠ 0} := by rfl
/-- Equivalence of `discrepancyRank A` with `Fintype.card`. -/
theorem discrepancyRank_eq_card (A : Matrix (Fin n) (Fin n) ℂ)
    [DecidablePred fun i : Fin n ↦ discrepancyValues A i ≠ 0] :
    discrepancyRank A = Fintype.card {i : Fin n // discrepancyValues A i ≠ 0} :=
  Nat.card_eq_fintype_card
/-- `discrepancyRank A` is at most `n`. -/
theorem discrepancyRank_le (A : Matrix (Fin n) (Fin n) ℂ) : discrepancyRank A ≤ n := by
  classical
  rw [discrepancyRank_eq_card]; exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)

/-- Pair discrepancy $k$-norm $\min_{\alpha \in \mathbb{C}}
\frac{\|A - \alpha I_n\|_{(k)} + \|B - \alpha I_n\|_{(k)}}{2}$ of $A, B \in M_n(\mathbb{C})$. -/
def pairDiscrepancyNorm (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ :=
  sInf (Set.range fun α : ℂ ↦ (kyFanNorm (A - α • 1) k + kyFanNorm (B - α • 1) k) / 2)
theorem pairDiscrepancyNorm_def (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    pairDiscrepancyNorm A B k =
      sInf (Set.range fun α : ℂ ↦ (kyFanNorm (A - α • 1) k + kyFanNorm (B - α • 1) k) / 2) := by
  rfl

/-- Pair discrepancy values $\boldsymbol{\delta}(A, B) \in \mathbb{R}^n$. -/
def pairDiscrepancyValues (A B : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℝ :=
  fun k ↦ pairDiscrepancyNorm A B ((k : ℕ) + 1) - pairDiscrepancyNorm A B (k : ℕ)
theorem pairDiscrepancyValues_def (A B : Matrix (Fin n) (Fin n) ℂ) : pairDiscrepancyValues A B =
    fun k : Fin n ↦ pairDiscrepancyNorm A B ((k : ℕ) + 1) - pairDiscrepancyNorm A B (k : ℕ) := by
  rfl
@[simp, grind =] theorem pairDiscrepancyValues_apply (A B : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    pairDiscrepancyValues A B k =
      pairDiscrepancyNorm A B ((k : ℕ) + 1) - pairDiscrepancyNorm A B (k : ℕ) := by rfl
/-- `pairDiscrepancyNorm A B k` is attained at some optimal shift $\alpha \in \mathbb{C}$. -/
theorem isLeast_pairDiscrepancyNorm (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    IsLeast (Set.range fun α : ℂ ↦ (kyFanNorm (A - α • 1) k + kyFanNorm (B - α • 1) k) / 2)
      (pairDiscrepancyNorm A B k) := by
  let f : ℂ → ℝ := fun α ↦ (kyFanNorm (A - α • 1) k + kyFanNorm (B - α • 1) k) / 2
  suffices h : ∃ α₀ : ℂ, ∀ α : ℂ, f α₀ ≤ f α by
    obtain ⟨α₀, hα₀⟩ := h
    have hleast : IsLeast (Set.range f) (f α₀) := ⟨⟨α₀, rfl⟩, fun _ ⟨α, hα⟩ ↦ hα ▸ hα₀ α⟩
    rwa [pairDiscrepancyNorm_def, hleast.csInf_eq]
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, fun α ↦ by simp [f, Subsingleton.elim A 0, Subsingleton.elim B 0,
      Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℂ) 0]⟩
  rcases eq_or_ne k 0 with rfl | hk0; · exact ⟨0, fun α ↦ by simp [f]⟩
  have h1 : kyFanNorm (1 : Matrix (Fin n) (Fin n) ℂ) 1 = 1 := by
    rw [kyFanNorm_eq_prefixSum_singularValuesVec,
      TauCeti.prefixSum_succ (Nat.pos_of_ne_zero hn0), TauCeti.prefixSum_zero,
      singularValuesVec_one]; simp
  have hcoerc (M : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) :
      ‖α‖ - kyFanNorm M 1 ≤ kyFanNorm (M - α • 1) k := by
    have htri := kyFanNorm_add_le (α • (1 : Matrix (Fin n) (Fin n) ℂ) - M) M 1
    rw [sub_add_cancel, kyFanNorm_smul, h1, mul_one, ← neg_sub M, kyFanNorm_neg] at htri
    linarith [monotone_kyFanNorm (M - α • 1) (Nat.pos_of_ne_zero hk0)]
  let R : ℝ := f 0 + (kyFanNorm A 1 + kyFanNorm B 1) / 2
  have hR : 0 ≤ R := by
    have hf0 : 0 ≤ f 0 := div_nonneg (add_nonneg (kyFanNorm_nonneg _ k) (kyFanNorm_nonneg _ k))
      zero_le_two
    dsimp only [R]; linarith [kyFanNorm_nonneg A 1, kyFanNorm_nonneg B 1]
  have hshift (M : Matrix (Fin n) (Fin n) ℂ) : Continuous (fun α : ℂ ↦ M - α • 1) :=
    continuous_matrix fun r s ↦ continuous_const.sub (continuous_id.mul continuous_const)
  have hfcont : Continuous f := (((continuous_kyFanNorm_sq k).comp (hshift A)).add
    ((continuous_kyFanNorm_sq k).comp (hshift B))).div_const 2
  obtain ⟨α₀, _, hα₀_min⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ hfcont.continuousOn
  refine ⟨α₀, fun α ↦ ?_⟩
  by_cases hα : α ∈ Metric.closedBall (0 : ℂ) R; · exact hα₀_min hα
  have hgt : R < ‖α‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hα
  have hf0 : f α₀ ≤ f 0 := hα₀_min (Metric.mem_closedBall_self hR)
  have hlow : ‖α‖ - (kyFanNorm A 1 + kyFanNorm B 1) / 2 ≤ f α := by
    dsimp [f]; linarith [hcoerc A α, hcoerc B α]
  dsimp only [R] at hgt; linarith
/-- Symmetry of `pairDiscrepancyNorm` and `pairDiscrepancyValues` in $(A, B)$. -/
theorem pairDiscrepancyNorm_comm (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    pairDiscrepancyNorm A B k = pairDiscrepancyNorm B A k := by
  rw [pairDiscrepancyNorm_def, pairDiscrepancyNorm_def]; congr 1; ext x; simp only [Set.mem_range]
  exact exists_congr fun α ↦ by rw [add_comm]
theorem pairDiscrepancyValues_comm (A B : Matrix (Fin n) (Fin n) ℂ) :
    pairDiscrepancyValues A B = pairDiscrepancyValues B A := by
  ext i; simp [pairDiscrepancyValues_apply, pairDiscrepancyNorm_comm]
/-- Every entry of `pairDiscrepancyValues A B` is nonnegative. -/
theorem pairDiscrepancyValues_nonneg (A B : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    0 ≤ pairDiscrepancyValues A B i := by
  rw [pairDiscrepancyValues_apply, sub_nonneg]
  obtain ⟨⟨α, hα⟩, _⟩ := isLeast_pairDiscrepancyNorm A B ((i : ℕ) + 1)
  refine ((isLeast_pairDiscrepancyNorm A B i).2 ⟨α, rfl⟩).trans ?_
  rw [← hα]; dsimp only; linarith [monotone_kyFanNorm (A - α • 1) (Nat.le_succ (i : ℕ)),
    monotone_kyFanNorm (B - α • 1) (Nat.le_succ (i : ℕ))]
/-- `pairDiscrepancyValues A B` is antitone. -/
theorem antitone_pairDiscrepancyValues (A B : Matrix (Fin n) (Fin n) ℂ) :
    Antitone (pairDiscrepancyValues A B) := by
  have hstep (m : ℕ) : pairDiscrepancyNorm A B (m + 2) - pairDiscrepancyNorm A B (m + 1) ≤
      pairDiscrepancyNorm A B (m + 1) - pairDiscrepancyNorm A B m := by
    obtain ⟨⟨α, hα⟩, _⟩ := isLeast_pairDiscrepancyNorm A B (m + 1)
    have h2 := (isLeast_pairDiscrepancyNorm A B (m + 2)).2 ⟨α, rfl⟩
    have h0 := (isLeast_pairDiscrepancyNorm A B m).2 ⟨α, rfl⟩; dsimp only at hα h2 h0
    have hcA := (toEuclideanLin (A - α • 1)).singularValues_antitone (Nat.le_succ m)
    have hcB := (toEuclideanLin (B - α • 1)).singularValues_antitone (Nat.le_succ m)
    rw [kyFanNorm_succ, kyFanNorm_succ (A - α • 1) m,
      kyFanNorm_succ (B - α • 1) (m + 1), kyFanNorm_succ (B - α • 1) m] at *
    linarith
  have hnat : Antitone (fun m : ℕ ↦ pairDiscrepancyNorm A B (m + 1) - pairDiscrepancyNorm A B m) :=
    antitone_nat_of_succ_le hstep
  exact fun _ _ hij ↦ hnat hij
/-- Prefix sums of `pairDiscrepancyValues A B` telescope to `pairDiscrepancyNorm A B k`. -/
theorem prefixSum_pairDiscrepancyValues (A B : Matrix (Fin n) (Fin n) ℂ) (hk : k ≤ n) :
    TauCeti.prefixSum k (pairDiscrepancyValues A B) = pairDiscrepancyNorm A B k := by
  have h0 : pairDiscrepancyNorm A B 0 = 0 := by
    obtain ⟨⟨α, hα⟩, _⟩ := isLeast_pairDiscrepancyNorm A B 0; simpa using hα.symm
  induction k with
  | zero => simp [h0]
  | succ m ih =>
    have hm := Nat.lt_of_succ_le hk
    rw [TauCeti.prefixSum_succ hm, ih hm.le, pairDiscrepancyValues_apply]; ring

/-- Block-averaging operator $\mu_k(x) \in \mathbb{R}^n$ on $x \in \mathbb{R}^{kn}$. -/
def blockAvg (k n : ℕ) (x : Fin (k * n) → ℝ) : Fin n → ℝ :=
  fun i ↦ (∑ j : Fin k, x ⟨k * (i : ℕ) + (j : ℕ), by nlinarith [i.isLt, j.isLt]⟩) / (k : ℝ)
theorem blockAvg_def (k n : ℕ) (x : Fin (k * n) → ℝ) : blockAvg k n x = fun i : Fin n ↦
    (∑ j : Fin k, x ⟨k * (i : ℕ) + (j : ℕ), by nlinarith [i.isLt, j.isLt]⟩) / (k : ℝ) := by rfl
@[simp, grind =] theorem blockAvg_apply (k n : ℕ) (x : Fin (k * n) → ℝ) (i : Fin n) :
    blockAvg k n x i =
      (∑ j : Fin k, x ⟨k * (i : ℕ) + (j : ℕ), by nlinarith [i.isLt, j.isLt]⟩) / (k : ℝ) := by rfl
/-- When $0 < k$, `blockAvg k n` preserves antitonicity. -/
theorem antitone_blockAvg {x : Fin (k * n) → ℝ} (hk : 0 < k) (hx : Antitone x) :
    Antitone (blockAvg k n x) := fun _ _ hi ↦
  (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hk)).mpr <|
    Finset.sum_le_sum fun j _ ↦ hx <| Fin.mk_le_mk.mpr <|
      Nat.add_le_add_right (Nat.mul_le_mul_left k (Fin.le_def.mp hi)) j
/-- `blockAvg k n` preserves nonnegativity. -/
theorem blockAvg_nonneg {x : Fin (k * n) → ℝ} (hx : ∀ r, 0 ≤ x r) (i : Fin n) :
    0 ≤ blockAvg k n x i :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ hx _) (Nat.cast_nonneg k)

end SharedCarriers

end Papers.arxiv_2111_11855

