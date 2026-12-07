module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Royee Yosibash and Ram Zamir,
"Frame Codes For Distributed Coded Computation", arXiv:2102.03759 (v2),
https://arxiv.org/abs/2102.03759. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2102_03759.CodingModel

/-!
# Polynomial Codes Represented as Frames

This module formalizes cyclic harmonic frames and polynomial codes represented as frames from
Sections V-D and V-E (Definitions 1–4) of Royee Yosibash and Ram Zamir, *Frame Codes For
Distributed Coded Computation* (`arXiv:2102.03759v2`), under standard Lean axioms.

## Main declarations

* General polynomial codes (Def. 1): `polyCodeGeneratorTranspose`, `polyCodeFrame`,
  `polyCodeEncode`, `polyCodeEncode_eq_encodeBlocks`, `consecutivePowers`,
  `polyCodeGeneratorTranspose_consecutivePowers_eq_vandermonde`,
  `det_submatrix_polyCodeGeneratorTranspose_consecutivePowers_ne_zero`,
  `isUnit_det_subframeGramMatrix_polyCodeFrame_consecutivePowers`.
* USPC and harmonic polynomial frames (Defs. 2 & 4): `unitCircleRoot`, `uspcSample`,
  `uspcSample_injective`, `isPrimitiveRoot_unitCircleRoot`, `uspcGeneratorTranspose`, `uspcFrame`,
  `harmonicPolyGeneratorTranspose`, `harmonicPolyFrame`, `shiftedConsecutivePowers`,
  `uspcGeneratorTranspose_eq_sqrt_mul_conjTranspose_dftMatrix`.
* Cyclic shift invariance (Section V-D): `shiftPowers`, `shiftPowersMod`,
  `retainedSubframe_harmonicPolyFrame_shiftPowers_eq_mul_diagonal`,
  `subframeGramMatrix_retainedSubframe_harmonicPolyFrame_shiftPowersMod`,
  `noiseAmplification_retainedSubframe_harmonicPolyFrame_shiftPowersMod`.
* NUSPC and Def. 3 counterexamples: `nuspcSample`, `equallySpacedOffsets`,
  `ncard_range_nuspcSample_eq`, `range_nuspcSample_equallySpacedOffsets_eq_range_uspcSample`,
  `literalNuspcSample`, `literalNuspcSample_counterexample`, `nuspcSample_not_dvd_counterexample`.

## Source correspondence

* Section V-D (``, lines 310–313): `shiftPowers`, `shiftPowersMod`,
  `harmonicPolyFrame_shiftPowersMod_eq`, `harmonicPolyFrame_shiftPowers_apply`,
  `retainedSubframe_harmonicPolyFrame_shiftPowers_eq_mul_diagonal`,
  `subframeGramMatrix_retainedSubframe_harmonicPolyFrame_shiftPowersMod`,
  `noiseAmplification_retainedSubframe_harmonicPolyFrame_shiftPowersMod`,
  `harmonicPolyFrame_shiftPowers_gram_entry`, `norm_harmonicPolyFrame_shiftPowers_gram_entry`.
* Definition 1 (``, eq. ``, lines 318–348): `polyCodeGeneratorTranspose`,
  `polyCodeFrame`, `polyCodeEncode`, `polyCodeEncode_eq_encodeBlocks`,
  `polyCodeEncode_entry_eq_mulVec`, `consecutivePowers`,
  `polyCodeGeneratorTranspose_consecutivePowers_eq_vandermonde`,
  `submatrix_polyCodeGeneratorTranspose_consecutivePowers_eq_vandermonde`,
  `det_submatrix_polyCodeGeneratorTranspose_consecutivePowers_ne_zero`,
  `isUnit_det_subframeGramMatrix_polyCodeFrame_consecutivePowers`.
* Definition 2 (``, eqs. ``, ``, lines 362–386):
  `unitCircleRoot`, `uspcSample`, `uspcSample_injective`, `isPrimitiveRoot_unitCircleRoot`,
  `uspcGeneratorTranspose`, `uspcFrame`, `shiftedConsecutivePowers`,
  `harmonicPolyFrame_shiftedConsecutivePowers_apply`,
  `harmonicPolyFrame_shiftedConsecutivePowers_div_sample_pow`,
  `uspcGeneratorTranspose_eq_sqrt_mul_conjTranspose_dftMatrix`.
* Definition 3 (``, eq. ``, lines 389–399):
  `nuspcSample`, `equallySpacedOffsets`, `norm_nuspcSample`, `nuspcSample_equallySpacedOffsets`,
  `ncard_range_nuspcSample_eq`, `range_nuspcSample_equallySpacedOffsets_eq_range_uspcSample`,
  `literalNuspcSample`, `literalNuspcSample_counterexample`, `nuspcSample_not_dvd_counterexample`.
* Definition 4 (``, lines 403–408): `harmonicPolyGeneratorTranspose`,
  `harmonicPolyFrame`, `harmonicPolyFrame_transpose`, `harmonicPolyFrame_consecutivePowers`,
  `harmonicPolyGeneratorTranspose_eq_smul_polyCodeGeneratorTranspose`.

## Formalization notes

* Definition 3, equation `` (`main.tex:396`,
  `arXiv:2102.03759v2`), writes $\omega^{(y_j + r b \alpha)/(b n)}$ with
  $\omega = \exp(2\pi i / n)$ from eq. ``. Literally evaluated, this equals
  $\exp(2\pi i (y_j + r b \alpha)/(b n^2))$ (`literalNuspcSample`), producing $4 \neq 2$ distinct
  points for $n = 2, b = 1, r = 1, y = [0]$ (`literalNuspcSample_counterexample`). The intended
  exponent is $(y_j + r b \alpha)/b$, giving $\exp(2\pi i (y_j + r b \alpha)/(b n))$
  (`nuspcSample`).
* Definition 3 (`main.tex:399`, `arXiv:2102.03759v2`) states that $|\mathbf{y}| = r$ keeps the
  number of unique sample points equal to $n$. Even with `nuspcSample`, obtaining $n$ unique
  sample points additionally requires $r \mid n$ (`ncard_range_nuspcSample_eq`); for
  $n = 3, b = 2, r = 2$, $y = [0, 1]$ ($2 \nmid 3$), `nuspcSample` yields $6 \neq 3$ points
  (`nuspcSample_not_dvd_counterexample`).
-/

public section

namespace Papers.arxiv_2102_03759

open Matrix
open scoped BigOperators

/-! ### General Polynomial Codes -/

/-- The $n \times m$ polynomial code generator matrix transpose $\mathbf{F}_{PC}^T$ associated with
$n$ sample points $s : \mathrm{Fin}\, n \to F$ and $m$ polynomial powers
$z : \mathrm{Fin}\, m \to \mathbb{N}$, with $(i, j)$-entry $s_i^{z_j}$. -/
def polyCodeGeneratorTranspose {n m : ℕ} {F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦ (s i) ^ (z j)

theorem polyCodeGeneratorTranspose_def {n m : ℕ} {F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) :
    polyCodeGeneratorTranspose s z = Matrix.of fun i j ↦ (s i) ^ (z j) := by rfl

@[simp]
theorem polyCodeGeneratorTranspose_apply {n m : ℕ} {F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) (i : Fin n) (j : Fin m) :
    polyCodeGeneratorTranspose s z i j = (s i) ^ (z j) := by rfl

/-- The $m \times n$ polynomial code frame matrix $\mathbf{F}_{PC}$, defined as the transpose of
$\mathbf{F}_{PC}^T$, with $(j, i)$-entry $s_i^{z_j}$. -/
def polyCodeFrame {n m : ℕ} {F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) : Matrix (Fin m) (Fin n) F :=
  (polyCodeGeneratorTranspose s z).transpose

theorem polyCodeFrame_def {n m : ℕ} {F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) :
    polyCodeFrame s z = (polyCodeGeneratorTranspose s z).transpose := by rfl

@[simp]
theorem polyCodeFrame_apply {n m : ℕ} {F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) (j : Fin m) (i : Fin n) :
    polyCodeFrame s z j i = (s i) ^ (z j) := by rfl

@[simp]
theorem polyCodeFrame_transpose {n m : ℕ} {F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) :
    (polyCodeFrame s z).transpose = polyCodeGeneratorTranspose s z := by rfl

/-- Polynomial code encoding of $m$ input matrices into $n$ encoded matrices
$A'_i = \sum_{j=0}^{m-1} s_i^{z_j} A_j$. -/
def polyCodeEncode {n m : ℕ} {Row Col F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) (A : Fin m → Matrix Row Col F) (i : Fin n) :
    Matrix Row Col F :=
  ∑ j : Fin m, (s i) ^ (z j) • A j

theorem polyCodeEncode_def {n m : ℕ} {Row Col F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) (A : Fin m → Matrix Row Col F) (i : Fin n) :
    polyCodeEncode s z A i = ∑ j : Fin m, (s i) ^ (z j) • A j := by rfl

@[simp]
theorem polyCodeEncode_apply {n m : ℕ} {Row Col F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) (A : Fin m → Matrix Row Col F)
    (i : Fin n) (r : Row) (c : Col) :
    polyCodeEncode s z A i r c = ∑ j : Fin m, (s i) ^ (z j) * A j r c := by
  simp [polyCodeEncode_def, Matrix.sum_apply]

/-- Polynomial code encoding coincides with linear block encoding (`encodeBlocks`) using the
polynomial code frame $\mathbf{F}_{PC}$. -/
theorem polyCodeEncode_eq_encodeBlocks {n m : ℕ} {Row Col F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) (A : Fin m → Matrix Row Col F) (i : Fin n) :
    polyCodeEncode s z A i = encodeBlocks (polyCodeFrame s z) A i := by
  rw [polyCodeEncode_def, encodeBlocks_def]; rfl

/-- For each coordinate $(r, c)$, the vector of $(r, c)$-entries of the $n$ polynomial-coded
matrices equals $\mathbf{F}_{PC}^T$ applied to the vector of $(r, c)$-entries of the $m$ input
matrices. -/
theorem polyCodeEncode_entry_eq_mulVec {n m : ℕ} {Row Col F : Type*} [CommSemiring F]
    (s : Fin n → F) (z : Fin m → ℕ) (A : Fin m → Matrix Row Col F) (r : Row) (c : Col) :
    (fun i ↦ polyCodeEncode s z A i r c) =
      (polyCodeGeneratorTranspose s z).mulVec (fun j ↦ A j r c) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- The consecutive polynomial power sequence $z_j = j$ for $j \in \{0, \dots, m - 1\}$. -/
def consecutivePowers (m : ℕ) : Fin m → ℕ :=
  fun j ↦ (j : ℕ)

theorem consecutivePowers_def (m : ℕ) :
    consecutivePowers m = fun j : Fin m ↦ (j : ℕ) := by rfl

@[simp]
theorem consecutivePowers_apply (m : ℕ) (j : Fin m) :
    consecutivePowers m j = (j : ℕ) := by rfl

/-- When $n = m$ and the polynomial powers are consecutive ($z_j = j$ for $0 \le j < m$),
$\mathbf{F}_{PC}^T$ coincides with the Vandermonde matrix of $s$. -/
theorem polyCodeGeneratorTranspose_consecutivePowers_eq_vandermonde
    {m : ℕ} {F : Type*} [CommRing F] (s : Fin m → F) :
    polyCodeGeneratorTranspose s (consecutivePowers m) = Matrix.vandermonde s := by
  ext i j; simp [Matrix.vandermonde]

/-- Any $m \times m$ row submatrix of $\mathbf{F}_{PC}^T$ with consecutive powers selected by
$\kappa : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$ is the Vandermonde matrix of $s \circ \kappa$. -/
theorem submatrix_polyCodeGeneratorTranspose_consecutivePowers_eq_vandermonde
    {n m : ℕ} {F : Type*} [CommRing F] (s : Fin n → F) (κ : Fin m → Fin n) :
    (polyCodeGeneratorTranspose s (consecutivePowers m)).submatrix κ id =
      Matrix.vandermonde (s ∘ κ) := by
  ext i j; simp [Matrix.vandermonde]

/-- Over an integral domain, any $m \times m$ row submatrix of $\mathbf{F}_{PC}^T$ with consecutive
powers formed by $m$ distinct rows from $n$ distinct sample points has non-zero determinant. -/
theorem det_submatrix_polyCodeGeneratorTranspose_consecutivePowers_ne_zero
    {n m : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    {s : Fin n → F} (hs : Function.Injective s)
    {κ : Fin m → Fin n} (hκ : Function.Injective κ) :
    ((polyCodeGeneratorTranspose s (consecutivePowers m)).submatrix κ id).det ≠ 0 := by
  rw [submatrix_polyCodeGeneratorTranspose_consecutivePowers_eq_vandermonde, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  exact sub_ne_zero.mpr ((hs.comp hκ).ne hj.ne')

/-- For any $k \ge m$ distinct surviving workers from $n$ pairwise distinct complex sample points,
the decoding Gram matrix $(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$ of the
consecutive-power polynomial code frame is invertible, enabling exact least-squares decoding. -/
theorem isUnit_det_subframeGramMatrix_polyCodeFrame_consecutivePowers
    {n m k : ℕ} (hmk : m ≤ k) {s : Fin n → ℂ} (hs : Function.Injective s)
    {κ : Fin k → Fin n} (hκ : Function.Injective κ) :
    IsUnit (subframeGramMatrix
      (retainedSubframe (polyCodeFrame s (consecutivePowers m)) κ)).det := by
  refine Ne.isUnit fun hdet ↦ ?_
  set Fκ := retainedSubframe (polyCodeFrame s (consecutivePowers m)) κ
  set A : Matrix (Fin k) (Fin m) ℂ := Fκ.transpose
  rw [subframeGramMatrix_def] at hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A.mulVec v = 0 := by
    set w : Fin k → ℂ := A.mulVec v
    have hdot : dotProduct (star v) (A.conjTranspose.mulVec w) = 0 := by
      rw [Matrix.mulVec_mulVec, hv_zero, dotProduct_zero]
    have hsum : dotProduct (star v) (A.conjTranspose.mulVec w) =
        ∑ r : Fin k, star (w r) * w r := by
      have hLHS : dotProduct (star v) (A.conjTranspose.mulVec w) =
          ∑ r : Fin k, ∑ j : Fin m, star (v j) * (star (A r j) * w r) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
          Pi.star_apply]
        rw [Finset.sum_comm]
      rw [hLHS]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change ∑ j : Fin m, star (v j) * (star (A r j) * w r) =
        star (∑ j : Fin m, A r j * v j) * w r
      simp only [star_sum, star_mul', Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum] at hdot
    have hre : ∑ r : Fin k, ‖w r‖ ^ 2 = 0 := by
      have h0 : Complex.re (∑ r : Fin k, star (w r) * w r) = 0 := by rw [hdot, Complex.zero_re]
      rw [Complex.re_sum] at h0
      refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) h0
      have hmul : star (w r) * w r = (Complex.normSq (w r) : ℂ) := by
        rw [mul_comm]; simpa [Complex.star_def] using Complex.mul_conj (w r)
      rw [hmul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ext r
    have hnr : ‖w r‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hre r (Finset.mem_univ r)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnr)
  let ι : Fin m → Fin k := Fin.castLE hmk
  let B : Matrix (Fin m) (Fin m) ℂ :=
    (polyCodeGeneratorTranspose s (consecutivePowers m)).submatrix (κ ∘ ι) id
  have hBv : B.mulVec v = 0 := by
    ext r
    have hEq : B.mulVec v r = A.mulVec v (ι r) := by simp [B, A, Fκ, Matrix.mulVec, dotProduct]
    simp [hEq, hAv]
  have hBdet : B.det ≠ 0 :=
    det_submatrix_polyCodeGeneratorTranspose_consecutivePowers_ne_zero hs
      (hκ.comp (Fin.castLE_injective hmk))
  exact hBdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hBv⟩)

/-! ### Uniform Sampling of the Unit Circle (USPC) and Harmonic Polynomial Codes -/

/-- The primitive $n$-th root of unity $\omega_n = \exp(2\pi i / n) \in \mathbb{C}$. -/
noncomputable def unitCircleRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

theorem unitCircleRoot_def (n : ℕ) :
    unitCircleRoot n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by rfl

/-- The $j$-th uniform sample point $s_j = \omega_n^j = \exp(2\pi i j / n)$ on the complex unit
circle for $j \in \mathrm{Fin}\, n$ ($0$-indexed form of $s_j = \omega_n^{j-1}$). -/
noncomputable def uspcSample (n : ℕ) (j : Fin n) : ℂ :=
  (unitCircleRoot n) ^ (j : ℕ)

theorem uspcSample_def (n : ℕ) (j : Fin n) :
    uspcSample n j = (unitCircleRoot n) ^ (j : ℕ) := by rfl

/-- Raising `unitCircleRoot n` to a natural power $k$ yields $\exp(2\pi i k / n)$. -/
theorem unitCircleRoot_pow_eq_exp (n k : ℕ) :
    (unitCircleRoot n) ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  rw [unitCircleRoot_def, ← Complex.exp_nat_mul]; congr 1; ring

/-- The $j$-th USPC sample point equals $\exp(2\pi i j / n)$. -/
theorem uspcSample_eq_exp (n : ℕ) (j : Fin n) :
    uspcSample n j = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ)) :=
  unitCircleRoot_pow_eq_exp n (j : ℕ)

/-- The root of unity `unitCircleRoot n` lies on the complex unit circle. -/
@[simp]
theorem norm_unitCircleRoot (n : ℕ) : ‖unitCircleRoot n‖ = 1 := by
  rw [unitCircleRoot_def]
  have h : (2 * Real.pi * Complex.I / (n : ℂ)) =
      (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every USPC sample point has unit complex norm. -/
@[simp]
theorem norm_uspcSample (n : ℕ) (j : Fin n) : ‖uspcSample n j‖ = 1 := by
  rw [uspcSample_def, norm_pow, norm_unitCircleRoot, one_pow]

/-- The root of unity `unitCircleRoot n` is non-zero. -/
theorem unitCircleRoot_ne_zero (n : ℕ) : unitCircleRoot n ≠ 0 :=
  Complex.exp_ne_zero _

/-- Every USPC sample point is non-zero (`0 ∉ s`). -/
theorem uspcSample_ne_zero (n : ℕ) (j : Fin n) : uspcSample n j ≠ 0 :=
  pow_ne_zero _ (unitCircleRoot_ne_zero n)

/-- Complex conjugation inverts powers of `unitCircleRoot n`. -/
theorem star_unitCircleRoot_pow (n k : ℕ) :
    star ((unitCircleRoot n) ^ k) = (unitCircleRoot n)⁻¹ ^ k := by
  rw [star_pow]; congr 1
  rw [unitCircleRoot_def, ← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [map_div₀, neg_div, map_ofNat]

/-- For $n > 0$, `unitCircleRoot n` is an $n$-th root of unity: $\omega_n^n = 1$. -/
theorem unitCircleRoot_pow_self {n : ℕ} (hn : 0 < n) :
    (unitCircleRoot n) ^ n = 1 := by
  rw [unitCircleRoot_pow_eq_exp, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    Complex.exp_two_pi_mul_I]

/-- For $n > 0$, powers of `unitCircleRoot n` depend only on the exponent modulo $n$. -/
theorem unitCircleRoot_pow_mod {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (unitCircleRoot n) ^ (k % n) = (unitCircleRoot n) ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, unitCircleRoot_pow_self hn, one_pow, mul_one]

/-- The $n$ uniform unit-circle sample points $s_0, \dots, s_{n-1}$ are pairwise distinct. -/
theorem uspcSample_injective (n : ℕ) : Function.Injective (uspcSample n) := by
  intro j₁ j₂ h
  have hn : 0 < n := j₁.pos
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [uspcSample_eq_exp, uspcSample_eq_exp, Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have hk' : ((j₁ : ℕ) : ℂ) = ((j₂ : ℕ) : ℂ) + (k : ℂ) * (n : ℂ) := by
    apply mul_left_cancel₀ h2pi_ne
    have hk_mul := congr_arg (· * (n : ℂ)) hk
    change (2 * Real.pi * Complex.I * (j₁ : ℂ) / (n : ℂ)) * (n : ℂ) =
      (2 * Real.pi * Complex.I * (j₂ : ℂ) / (n : ℂ) +
        (k : ℂ) * (2 * Real.pi * Complex.I)) * (n : ℂ) at hk_mul
    rw [div_mul_cancel₀ _ hn_ne, add_mul, div_mul_cancel₀ _ hn_ne] at hk_mul
    linear_combination hk_mul
  have hk_int : (j₁ : ℤ) = (j₂ : ℤ) + k * (n : ℤ) := by exact_mod_cast hk'
  have hn_int : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  have hk_lt : k < 1 := lt_of_mul_lt_mul_right (by linarith [j₁.isLt, j₂.isLt] :
    k * (n : ℤ) < 1 * (n : ℤ)) hn_int.le
  have hk_gt : -1 < k := lt_of_mul_lt_mul_right (by linarith [j₁.isLt, j₂.isLt] :
    (-1 : ℤ) * (n : ℤ) < k * (n : ℤ)) hn_int.le
  have hk_zero : k = 0 := by omega
  rw [hk_zero, zero_mul, add_zero] at hk_int
  exact Fin.ext (Int.ofNat.inj hk_int)

private theorem unitCircleRoot_pow_eq_iff {N : ℕ} (hN : 0 < N) (a c : ℕ) :
    (unitCircleRoot N) ^ a = (unitCircleRoot N) ^ c ↔ a % N = c % N := by
  constructor
  · intro h
    rw [← unitCircleRoot_pow_mod hN a, ← unitCircleRoot_pow_mod hN c] at h
    exact congrArg Fin.val (uspcSample_injective N (show uspcSample N ⟨a % N, Nat.mod_lt a hN⟩ =
      uspcSample N ⟨c % N, Nat.mod_lt c hN⟩ from h))
  · intro h; rw [← unitCircleRoot_pow_mod hN a, ← unitCircleRoot_pow_mod hN c, h]

/-- For $n > 0$, `unitCircleRoot n` is a primitive $n$-th root of unity in $\mathbb{C}$. -/
theorem isPrimitiveRoot_unitCircleRoot {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (unitCircleRoot n) n := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨unitCircleRoot_pow_self hn, fun l hl ↦ ?_⟩
  have hmod : l % n = 0 % n := (unitCircleRoot_pow_eq_iff hn l 0).mp (by simpa using hl)
  exact Nat.dvd_of_mod_eq_zero (by simpa using hmod)

/-- The unit-norm USPC generator matrix transpose $\mathbf{F}_{USPC}^T \in \mathbb{C}^{n \times m}$,
with $(j, r)$-entry $\frac{1}{\sqrt{m}} \omega_n^{j r}$. -/
noncomputable def uspcGeneratorTranspose (n m : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun j r ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ ((j : ℕ) * (r : ℕ))

theorem uspcGeneratorTranspose_def (n m : ℕ) :
    uspcGeneratorTranspose n m = Matrix.of fun (j : Fin n) (r : Fin m) ↦
      (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ ((j : ℕ) * (r : ℕ)) := by rfl

@[simp]
theorem uspcGeneratorTranspose_apply (n m : ℕ) (j : Fin n) (r : Fin m) :
    uspcGeneratorTranspose n m j r =
      (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ ((j : ℕ) * (r : ℕ)) := by rfl

/-- The unit-norm USPC frame matrix $\mathbf{F}_{USPC} \in \mathbb{C}^{m \times n}$, defined as the
transpose of $\mathbf{F}_{USPC}^T$, with $(r, j)$-entry $\frac{1}{\sqrt{m}} \omega_n^{j r}$. -/
noncomputable def uspcFrame (n m : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  (uspcGeneratorTranspose n m).transpose

theorem uspcFrame_def (n m : ℕ) :
    uspcFrame n m = (uspcGeneratorTranspose n m).transpose := by rfl

@[simp]
theorem uspcFrame_apply (n m : ℕ) (r : Fin m) (j : Fin n) :
    uspcFrame n m r j =
      (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ ((j : ℕ) * (r : ℕ)) := by rfl

@[simp]
theorem uspcFrame_transpose (n m : ℕ) :
    (uspcFrame n m).transpose = uspcGeneratorTranspose n m := by rfl

/-- The unit-norm harmonic polynomial code generator matrix transpose in $\mathbb{C}^{n \times m}$
with uniform unit-circle sample points and general polynomial power sequence $z$, having
$(j, r)$-entry $\frac{1}{\sqrt{m}} \omega_n^{j z_r}$. -/
noncomputable def harmonicPolyGeneratorTranspose (n : ℕ) {m : ℕ} (z : Fin m → ℕ) :
    Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun j r ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ ((j : ℕ) * z r)

theorem harmonicPolyGeneratorTranspose_def (n : ℕ) {m : ℕ} (z : Fin m → ℕ) :
    harmonicPolyGeneratorTranspose n z = Matrix.of fun (j : Fin n) (r : Fin m) ↦
      (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ ((j : ℕ) * z r) := by rfl

@[simp]
theorem harmonicPolyGeneratorTranspose_apply (n : ℕ) {m : ℕ} (z : Fin m → ℕ)
    (j : Fin n) (r : Fin m) :
    harmonicPolyGeneratorTranspose n z j r =
      (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ ((j : ℕ) * z r) := by rfl

/-- The unit-norm harmonic polynomial code frame matrix in $\mathbb{C}^{m \times n}$ with uniform
unit-circle sample points and general polynomial power sequence $z$, having $(r, j)$-entry
$\frac{1}{\sqrt{m}} \omega_n^{z_r j}$. -/
noncomputable def harmonicPolyFrame (n : ℕ) {m : ℕ} (z : Fin m → ℕ) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun r j ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ (z r * (j : ℕ))

theorem harmonicPolyFrame_def (n : ℕ) {m : ℕ} (z : Fin m → ℕ) :
    harmonicPolyFrame n z = Matrix.of fun (r : Fin m) (j : Fin n) ↦
      (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ (z r * (j : ℕ)) := by rfl

@[simp]
theorem harmonicPolyFrame_apply (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (r : Fin m) (j : Fin n) :
    harmonicPolyFrame n z r j =
      (1 / Real.sqrt (m : ℝ) : ℂ) * (unitCircleRoot n) ^ (z r * (j : ℕ)) := by rfl

/-- The transpose of `harmonicPolyFrame n z` is `harmonicPolyGeneratorTranspose n z`. -/
@[simp]
theorem harmonicPolyFrame_transpose (n : ℕ) {m : ℕ} (z : Fin m → ℕ) :
    (harmonicPolyFrame n z).transpose = harmonicPolyGeneratorTranspose n z := by
  ext j r; simp [mul_comm]

/-- With consecutive polynomial powers $0, \dots, m - 1$, `harmonicPolyFrame` coincides with
`uspcFrame`. -/
@[simp]
theorem harmonicPolyFrame_consecutivePowers (n m : ℕ) :
    harmonicPolyFrame n (consecutivePowers m) = uspcFrame n m := by
  ext r j; simp [mul_comm]

/-- The harmonic polynomial code generator transpose equals $\frac{1}{\sqrt{m}}$ times the general
polynomial code generator transpose evaluated at `uspcSample n`. -/
theorem harmonicPolyGeneratorTranspose_eq_smul_polyCodeGeneratorTranspose
    (n : ℕ) {m : ℕ} (z : Fin m → ℕ) :
    harmonicPolyGeneratorTranspose n z =
      (1 / Real.sqrt (m : ℝ) : ℂ) • polyCodeGeneratorTranspose (uspcSample n) z := by
  ext j r; simp [uspcSample_def, pow_mul]

/-- The shifted consecutive polynomial power sequence $z_r = z_0 + r$ for $0 \le r < m$. -/
def shiftedConsecutivePowers (z₀ m : ℕ) : Fin m → ℕ :=
  fun r ↦ z₀ + (r : ℕ)

theorem shiftedConsecutivePowers_def (z₀ m : ℕ) :
    shiftedConsecutivePowers z₀ m = fun r : Fin m ↦ z₀ + (r : ℕ) := by rfl

@[simp]
theorem shiftedConsecutivePowers_apply (z₀ m : ℕ) (r : Fin m) :
    shiftedConsecutivePowers z₀ m r = z₀ + (r : ℕ) := by rfl

/-- For a consecutive power sequence starting at $z_0$, each column $j$ of the harmonic polynomial
frame equals the corresponding column of $\mathbf{F}_{USPC}$ multiplied by $s_j^{z_0}$. -/
theorem harmonicPolyFrame_shiftedConsecutivePowers_apply
    (n z₀ m : ℕ) (r : Fin m) (j : Fin n) :
    harmonicPolyFrame n (shiftedConsecutivePowers z₀ m) r j =
      (uspcSample n j) ^ z₀ * uspcFrame n m r j := by
  simp only [harmonicPolyFrame_apply, shiftedConsecutivePowers_apply, uspcSample_def,
    uspcFrame_apply]
  rw [add_mul, pow_add, ← pow_mul, mul_comm z₀ (j : ℕ), mul_comm (r : ℕ) (j : ℕ)]
  ring

/-- Dividing column $j$ of the harmonic polynomial frame with shifted consecutive powers
$z_r = z_0 + r$ by $s_j^{z_0}$ recovers the USPC frame $\mathbf{F}_{USPC}$. -/
theorem harmonicPolyFrame_shiftedConsecutivePowers_div_sample_pow
    (n z₀ m : ℕ) (r : Fin m) (j : Fin n) :
    harmonicPolyFrame n (shiftedConsecutivePowers z₀ m) r j / (uspcSample n j) ^ z₀ =
      uspcFrame n m r j := by
  rw [harmonicPolyFrame_shiftedConsecutivePowers_apply,
    mul_div_cancel_left₀ _ (pow_ne_zero z₀ (uspcSample_ne_zero n j))]

/-- For $0 < m \le n$, the USPC generator matrix transpose $\mathbf{F}_{USPC}^T$ equals the first
$m$ columns of the conjugate transpose of the canonical unitary DFT matrix `Matrix.dftMatrix n`
multiplied by $\sqrt{n / m}$. -/
theorem uspcGeneratorTranspose_eq_sqrt_mul_conjTranspose_dftMatrix
    {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (j : Fin n) (r : Fin m) :
    uspcGeneratorTranspose n m j r =
      (Real.sqrt ((n : ℝ) / (m : ℝ)) : ℂ) *
        (Matrix.dftMatrix n).conjTranspose j (Fin.castLE hmn r) := by
  simp only [uspcGeneratorTranspose_apply, Matrix.conjTranspose_apply, Matrix.dftMatrix_apply,
    Fin.val_castLE, star_mul', unitCircleRoot_pow_eq_exp]
  have hstar_sqrt : star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hstar_exp :
      star (Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) * (r : ℕ) : ℕ) : ℂ) / (n : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, Nat.cast_mul]
    ring
  rw [hstar_sqrt, hstar_exp, ← mul_assoc]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmn)
  have hsqrt_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have h_real : 1 / Real.sqrt (m : ℝ) =
      Real.sqrt ((n : ℝ) / (m : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_div hn_pos.le, div_mul_eq_mul_div, mul_inv_cancel₀ hsqrt_n]
  exact_mod_cast h_real

/-! ### Cyclic Harmonic Frames and Shift Invariance -/

/-- Shifting a polynomial power sequence $z : \mathrm{Fin}\, m \to \mathbb{N}$ by
$d \in \mathbb{N}$, giving $(z + d)_r = z_r + d$. -/
def shiftPowers {m : ℕ} (z : Fin m → ℕ) (d : ℕ) : Fin m → ℕ :=
  fun r ↦ z r + d

theorem shiftPowers_def {m : ℕ} (z : Fin m → ℕ) (d : ℕ) :
    shiftPowers z d = fun r ↦ z r + d := by rfl

@[simp]
theorem shiftPowers_apply {m : ℕ} (z : Fin m → ℕ) (d : ℕ) (r : Fin m) :
    shiftPowers z d r = z r + d := by rfl

/-- Cyclically shifting a polynomial power sequence $z : \mathrm{Fin}\, m \to \mathbb{N}$ by
$d \in \mathbb{N}$ modulo $n$, giving $((z + d) \bmod n)_r = (z_r + d) \bmod n$. -/
def shiftPowersMod (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (d : ℕ) : Fin m → ℕ :=
  fun r ↦ (z r + d) % n

theorem shiftPowersMod_def (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (d : ℕ) :
    shiftPowersMod n z d = fun r ↦ (z r + d) % n := by rfl

@[simp]
theorem shiftPowersMod_apply (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (d : ℕ) (r : Fin m) :
    shiftPowersMod n z d r = (z r + d) % n := by rfl

/-- Because $\omega_n^n = 1$ for $n > 0$, a cyclic shift of the polynomial powers modulo $n$
produces the exact same harmonic polynomial frame as an unreduced shift by $d$. -/
theorem harmonicPolyFrame_shiftPowersMod_eq
    {n m : ℕ} (hn : 0 < n) (z : Fin m → ℕ) (d : ℕ) :
    harmonicPolyFrame n (shiftPowersMod n z d) = harmonicPolyFrame n (shiftPowers z d) := by
  ext r j
  simp only [harmonicPolyFrame_apply, shiftPowersMod_apply, shiftPowers_apply]
  congr 1; rw [pow_mul, pow_mul, unitCircleRoot_pow_mod hn]

/-- Shifting the polynomial power sequence by $d$ multiplies the $j$-th column of the harmonic
polynomial frame by the root of unity factor $\omega_n^{d j}$. -/
theorem harmonicPolyFrame_shiftPowers_apply
    (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (d : ℕ) (r : Fin m) (j : Fin n) :
    harmonicPolyFrame n (shiftPowers z d) r j =
      (unitCircleRoot n) ^ (d * (j : ℕ)) * harmonicPolyFrame n z r j := by
  simp only [harmonicPolyFrame_apply, shiftPowers_apply]
  rw [add_mul, pow_add]; ring

/-- For any surviving worker selection $\kappa : \mathrm{Fin}\, k \to \mathrm{Fin}\, n$, shifting
the polynomial powers by $d$ right-multiplies the retained sub-frame by the unitary diagonal phase
matrix $\mathrm{diag}(\omega_n^{d \kappa(r)})$. -/
theorem retainedSubframe_harmonicPolyFrame_shiftPowers_eq_mul_diagonal
    {n m k : ℕ} (z : Fin m → ℕ) (d : ℕ) (κ : Fin k → Fin n) :
    retainedSubframe (harmonicPolyFrame n (shiftPowers z d)) κ =
      retainedSubframe (harmonicPolyFrame n z) κ *
        Matrix.diagonal (fun r ↦ (unitCircleRoot n) ^ (d * (κ r : ℕ))) := by
  ext i r
  rw [retainedSubframe_apply, harmonicPolyFrame_shiftPowers_apply, Matrix.mul_diagonal,
    retainedSubframe_apply, mul_comm]

/-- For $n > 0$, cyclically shifting the polynomial powers modulo $n$ preserves the decoding Gram
matrix $(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$ of every retained sub-frame
$\mathbf{F}_{\mathbf{k}}$. -/
theorem subframeGramMatrix_retainedSubframe_harmonicPolyFrame_shiftPowersMod
    {n m k : ℕ} (hn : 0 < n) (z : Fin m → ℕ) (d : ℕ) (κ : Fin k → Fin n) :
    subframeGramMatrix (retainedSubframe (harmonicPolyFrame n (shiftPowersMod n z d)) κ) =
      subframeGramMatrix (retainedSubframe (harmonicPolyFrame n z) κ) := by
  rw [harmonicPolyFrame_shiftPowersMod_eq hn,
    retainedSubframe_harmonicPolyFrame_shiftPowers_eq_mul_diagonal]
  exact subframeGramMatrix_mul_diagonal_unitary _ _ fun r ↦ by simp

/-- For $n > 0$, cyclically shifting the polynomial powers modulo $n$ preserves the least-squares
noise amplification of every retained sub-frame $\mathbf{F}_{\mathbf{k}}$. -/
theorem noiseAmplification_retainedSubframe_harmonicPolyFrame_shiftPowersMod
    {n m k : ℕ} (hn : 0 < n) (z : Fin m → ℕ) (d : ℕ) (κ : Fin k → Fin n) :
    noiseAmplification (retainedSubframe (harmonicPolyFrame n (shiftPowersMod n z d)) κ) =
      noiseAmplification (retainedSubframe (harmonicPolyFrame n z) κ) := by
  rw [noiseAmplification_def,
    subframeGramMatrix_retainedSubframe_harmonicPolyFrame_shiftPowersMod hn,
    ← noiseAmplification_def]

/-- The $(j_1, j_2)$-entry of the $n \times n$ Gram matrix $F^H F$ of a shifted harmonic polynomial
frame differs from that of the unshifted frame by the root of unity phase factor
$\overline{\omega_n^{d j_1}} \omega_n^{d j_2}$. -/
theorem harmonicPolyFrame_shiftPowers_gram_entry
    (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (d : ℕ) (j₁ j₂ : Fin n) :
    ((harmonicPolyFrame n (shiftPowers z d)).conjTranspose *
        harmonicPolyFrame n (shiftPowers z d)) j₁ j₂ =
      star ((unitCircleRoot n) ^ (d * (j₁ : ℕ))) * (unitCircleRoot n) ^ (d * (j₂ : ℕ)) *
        ((harmonicPolyFrame n z).conjTranspose * harmonicPolyFrame n z) j₁ j₂ := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, harmonicPolyFrame_shiftPowers_apply,
    star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Every entry of the Gram matrix $F^H F$ of a harmonic polynomial frame has invariant complex
modulus under cyclic shifts of the polynomial powers. -/
theorem norm_harmonicPolyFrame_shiftPowers_gram_entry
    (n : ℕ) {m : ℕ} (z : Fin m → ℕ) (d : ℕ) (j₁ j₂ : Fin n) :
    ‖((harmonicPolyFrame n (shiftPowers z d)).conjTranspose *
        harmonicPolyFrame n (shiftPowers z d)) j₁ j₂‖ =
      ‖((harmonicPolyFrame n z).conjTranspose * harmonicPolyFrame n z) j₁ j₂‖ := by
  rw [harmonicPolyFrame_shiftPowers_gram_entry]; simp [norm_pow]

/-! ### Non-Uniform Sampling of the Unit Circle (NUSPC) -/

/-- The non-uniform unit-circle sample point
$\omega_n^{(y_j + r b \alpha) / b} = \exp\left(\frac{2\pi i (y_j + r b \alpha)}{b n}\right)$
indexed by an offset $y_j$ ($j \in \mathrm{Fin}\, r$) and block index $\alpha \in \mathbb{N}$. -/
noncomputable def nuspcSample (n b r : ℕ) (y : Fin r → ℕ) (j : Fin r) (α : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((y j + r * b * α : ℕ) : ℂ) / ((b * n : ℕ) : ℂ))

theorem nuspcSample_def (n b r : ℕ) (y : Fin r → ℕ) (j : Fin r) (α : ℕ) :
    nuspcSample n b r y j α = Complex.exp
      (2 * Real.pi * Complex.I * ((y j + r * b * α : ℕ) : ℂ) / ((b * n : ℕ) : ℂ)) := by rfl

private theorem nuspcSample_eq_unitCircleRoot_pow
    (n b r : ℕ) (y : Fin r → ℕ) (j : Fin r) (α : ℕ) :
    nuspcSample n b r y j α = (unitCircleRoot (b * n)) ^ (y j + r * b * α) := by
  rw [nuspcSample_def, unitCircleRoot_pow_eq_exp]

/-- The equally spaced offset sequence $y_j = j b$ in $\{0, \dots, r b - 1\}$ for
$j \in \mathrm{Fin}\, r$. -/
def equallySpacedOffsets (r b : ℕ) : Fin r → ℕ :=
  fun j ↦ (j : ℕ) * b

theorem equallySpacedOffsets_def (r b : ℕ) :
    equallySpacedOffsets r b = fun j : Fin r ↦ (j : ℕ) * b := by rfl

@[simp]
theorem equallySpacedOffsets_apply (r b : ℕ) (j : Fin r) :
    equallySpacedOffsets r b j = (j : ℕ) * b := by rfl

/-- Every NUSPC sample point lies on the complex unit circle. -/
@[simp]
theorem norm_nuspcSample (n b r : ℕ) (y : Fin r → ℕ) (j : Fin r) (α : ℕ) :
    ‖nuspcSample n b r y j α‖ = 1 := by
  rw [nuspcSample_eq_unitCircleRoot_pow, norm_pow, norm_unitCircleRoot, one_pow]

/-- When the NUSPC offsets $y_j = j b$ are equally spaced with step $b > 0$, the NUSPC sample
points reduce to the uniform unit-circle sample powers $\omega_n^{j + r \alpha}$. -/
theorem nuspcSample_equallySpacedOffsets
    {n b r : ℕ} (hb : 0 < b) (j : Fin r) (α : ℕ) :
    nuspcSample n b r (equallySpacedOffsets r b) j α =
      (unitCircleRoot n) ^ ((j : ℕ) + r * α) := by
  rw [nuspcSample_def, equallySpacedOffsets_apply, unitCircleRoot_pow_eq_exp]
  congr 1
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast
  calc
    2 * Real.pi * Complex.I * ((j : ℂ) * (b : ℂ) + (r : ℂ) * (b : ℂ) * (α : ℂ)) /
        ((b : ℂ) * (n : ℂ))
        = (b : ℂ) * (2 * Real.pi * Complex.I * ((j : ℂ) + (r : ℂ) * (α : ℂ))) /
            ((b : ℂ) * (n : ℂ)) := by ring
    _ = 2 * Real.pi * Complex.I * ((j : ℂ) + (r : ℂ) * (α : ℂ)) / (n : ℂ) :=
        mul_div_mul_left _ _ hb_ne

/-- Under $r \mid n$, $n > 0$, $b > 0$, and $r$ distinct offsets $y_j \in \{0, \dots, r b - 1\}$,
the NUSPC construction produces exactly $n$ distinct sample points on the unit circle. -/
theorem ncard_range_nuspcSample_eq {n b r : ℕ} (hn : 0 < n) (hb : 0 < b) (hdvd : r ∣ n)
    {y : Fin r → ℕ} (hy_inj : Function.Injective y) (hy_lt : ∀ j : Fin r, y j < r * b) :
    (Set.range fun p : Fin r × ℕ ↦ nuspcSample n b r y p.1 p.2).ncard = n := by
  rcases hdvd with ⟨q, hq⟩
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq; omega
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq; omega
  have hbn_pos : 0 < b * n := Nat.mul_pos hb hn
  have hrb_pos : 0 < r * b := Nat.mul_pos hr_pos hb
  have hbn_eq : b * n = r * b * q := by rw [hq]; ring
  let f : Fin r × Fin q → ℂ := fun p ↦ nuspcSample n b r y p.1 p.2
  have hrange : (Set.range fun p : Fin r × ℕ ↦ nuspcSample n b r y p.1 p.2) = Set.range f := by
    ext z; constructor
    · rintro ⟨⟨j, α⟩, rfl⟩
      refine ⟨(j, ⟨α % q, Nat.mod_lt α hq_pos⟩), ?_⟩
      change nuspcSample n b r y j (α % q) = nuspcSample n b r y j α
      rw [nuspcSample_eq_unitCircleRoot_pow, nuspcSample_eq_unitCircleRoot_pow,
        unitCircleRoot_pow_eq_iff hbn_pos]
      have hdecomp : y j + r * b * α = (y j + r * b * (α % q)) + (b * n) * (α / q) := by
        calc y j + r * b * α = y j + r * b * (α % q + q * (α / q)) := by rw [Nat.mod_add_div]
          _ = (y j + r * b * (α % q)) + (r * b * q) * (α / q) := by ring
          _ = (y j + r * b * (α % q)) + (b * n) * (α / q) := by rw [hbn_eq]
      rw [hdecomp, Nat.add_mul_mod_self_left]
    · rintro ⟨⟨j, α⟩, rfl⟩; exact ⟨(j, (α : ℕ)), rfl⟩
  have hlt : ∀ (j : Fin r) (α : Fin q), y j + r * b * (α : ℕ) < b * n := fun j α ↦ by
    have h1 : y j + r * b * (α : ℕ) < r * b + r * b * (α : ℕ) :=
      Nat.add_lt_add_right (hy_lt j) _
    have h2 : r * b + r * b * (α : ℕ) = r * b * ((α : ℕ) + 1) := by ring
    have h3 : r * b * ((α : ℕ) + 1) ≤ r * b * q := Nat.mul_le_mul_left _ α.isLt
    omega
  have hf_inj : Function.Injective f := by
    rintro ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ h
    change nuspcSample n b r y j₁ α₁ = nuspcSample n b r y j₂ α₂ at h
    rw [nuspcSample_eq_unitCircleRoot_pow, nuspcSample_eq_unitCircleRoot_pow,
      unitCircleRoot_pow_eq_iff hbn_pos, Nat.mod_eq_of_lt (hlt j₁ α₁),
      Nat.mod_eq_of_lt (hlt j₂ α₂)] at h
    have hy_eq : y j₁ = y j₂ := by
      have hmod := congrArg (· % (r * b)) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hy_lt j₁), Nat.mod_eq_of_lt (hy_lt j₂)] at hmod
      exact hmod
    have hj : j₁ = j₂ := hy_inj hy_eq
    have hα : α₁ = α₂ := Fin.ext (Nat.eq_of_mul_eq_mul_left hrb_pos (by omega))
    exact Prod.ext hj hα
  rw [hrange, Set.ncard_range_of_injective hf_inj, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← hq]

/-- For equally spaced offsets $y_j = j b$ with $n > 0$, $b > 0$, and $r > 0$, the set of NUSPC
sample points coincides exactly with the set of USPC sample points. -/
theorem range_nuspcSample_equallySpacedOffsets_eq_range_uspcSample {n b r : ℕ}
    (hn : 0 < n) (hb : 0 < b) (hr : 0 < r) :
    (Set.range fun p : Fin r × ℕ ↦
        nuspcSample n b r (equallySpacedOffsets r b) p.1 p.2) =
      Set.range (uspcSample n) := by
  ext z; constructor
  · rintro ⟨⟨j, α⟩, rfl⟩
    refine ⟨⟨((j : ℕ) + r * α) % n, Nat.mod_lt _ hn⟩, ?_⟩
    dsimp only
    rw [nuspcSample_equallySpacedOffsets hb, uspcSample_def, unitCircleRoot_pow_mod hn]
  · rintro ⟨k, rfl⟩
    refine ⟨(⟨(k : ℕ) % r, Nat.mod_lt _ hr⟩, (k : ℕ) / r), ?_⟩
    dsimp only
    rw [nuspcSample_equallySpacedOffsets hb, uspcSample_def, Nat.mod_add_div]

/-! ### Counterexamples for Literal Definition 3 -/

/-- The literal NUSPC sample point expression $\omega_n^{(y_j + r b \alpha)/(b n)} =
\exp(2\pi i (y_j + r b \alpha)/(b n^2))$ arising from substituting $\omega_n = \exp(2\pi i / n)$
directly into the literal exponent $(y_j + r b \alpha)/(b n)$. -/
noncomputable def literalNuspcSample (n b r : ℕ) (y : Fin r → ℕ) (j : Fin r) (α : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((y j + r * b * α : ℕ) : ℂ) / ((b * n * n : ℕ) : ℂ))

theorem literalNuspcSample_def (n b r : ℕ) (y : Fin r → ℕ) (j : Fin r) (α : ℕ) :
    literalNuspcSample n b r y j α = Complex.exp
      (2 * Real.pi * Complex.I * ((y j + r * b * α : ℕ) : ℂ) / ((b * n * n : ℕ) : ℂ)) := by rfl

/-- Counterexample to the literal exponent formula in Definition 3: for $n = 2$, $b = 1$, $r = 1$,
and $y = [0]$, `literalNuspcSample` generates all $4$ fourth roots of unity rather than $n = 2$
distinct sample points. -/
theorem literalNuspcSample_counterexample :
    (Set.range fun p : Fin 1 × ℕ ↦ literalNuspcSample 2 1 1 ![0] p.1 p.2).ncard = 4 ∧ 4 ≠ 2 := by
  have hrange : (Set.range fun p : Fin 1 × ℕ ↦ literalNuspcSample 2 1 1 ![0] p.1 p.2) =
      Set.range (uspcSample 4) := by
    ext z; constructor
    · rintro ⟨⟨j, α⟩, rfl⟩
      fin_cases j
      refine ⟨⟨α % 4, Nat.mod_lt α (by decide)⟩, ?_⟩
      change uspcSample 4 ⟨α % 4, _⟩ = literalNuspcSample 2 1 1 ![0] 0 α
      rw [uspcSample_def, literalNuspcSample_def, ← unitCircleRoot_pow_eq_exp]
      simp [unitCircleRoot_pow_mod (by decide : 0 < 4)]
    · rintro ⟨k, rfl⟩
      refine ⟨(0, (k : ℕ)), ?_⟩
      change literalNuspcSample 2 1 1 ![0] 0 (k : ℕ) = uspcSample 4 k
      rw [literalNuspcSample_def, uspcSample_def, ← unitCircleRoot_pow_eq_exp]
      simp
  rw [hrange, Set.ncard_range_of_injective (uspcSample_injective 4), Nat.card_fin]
  exact ⟨rfl, by decide⟩

/-- Counterexample showing that $r \mid n$ is necessary in Definition 3: for $n = 3$, $b = 2$,
$r = 2$ ($2 \nmid 3$), and the injective offset vector $y = [0, 1]$ in $\{0, \dots, r b - 1\}$,
`nuspcSample` produces all $6$ sixth roots of unity rather than $n = 3$ distinct sample points. -/
theorem nuspcSample_not_dvd_counterexample :
    (Set.range fun p : Fin 2 × ℕ ↦ nuspcSample 3 2 2 ![0, 1] p.1 p.2).ncard = 6 ∧ 6 ≠ 3 := by
  have hrange : (Set.range fun p : Fin 2 × ℕ ↦ nuspcSample 3 2 2 ![0, 1] p.1 p.2) =
      Set.range (uspcSample 6) := by
    ext z; constructor
    · rintro ⟨⟨j, α⟩, rfl⟩
      refine ⟨⟨((![0, 1] j + 2 * 2 * α) % 6), Nat.mod_lt _ (by decide)⟩, ?_⟩
      dsimp only
      rw [uspcSample_def, nuspcSample_eq_unitCircleRoot_pow,
        unitCircleRoot_pow_mod (by decide : 0 < 6)]
    · rintro ⟨k, rfl⟩
      have hmk : ∀ (j : Fin 2) (α : ℕ), (![0, 1] j + 2 * 2 * α) % 6 = (k : ℕ) →
          ∃ p : Fin 2 × ℕ, nuspcSample 3 2 2 ![0, 1] p.1 p.2 = uspcSample 6 k := fun j α h ↦
        ⟨(j, α), by
          rw [nuspcSample_eq_unitCircleRoot_pow, uspcSample_def,
            unitCircleRoot_pow_eq_iff (by decide : 0 < 6), h, Nat.mod_eq_of_lt k.isLt]⟩
      fin_cases k
      · exact hmk 0 0 rfl
      · exact hmk 1 0 rfl
      · exact hmk 0 2 rfl
      · exact hmk 1 2 rfl
      · exact hmk 0 1 rfl
      · exact hmk 1 1 rfl
  rw [hrange, Set.ncard_range_of_injective (uspcSample_injective 6), Nat.card_fin]
  exact ⟨rfl, by decide⟩

end Papers.arxiv_2102_03759
