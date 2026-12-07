module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrong Guan, Qingqing Wu, and Rui Zhang,
   "Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided Multiuser
   Communication", arXiv:2102.10886 (v4), https://arxiv.org/abs/2102.10886. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10886.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Scheme 1 Phase I: Estimation of the Element-Wise BS-IRS Channel Gain Square

This module formalizes Section III-A (`Phase I: Estimation of H_{bs} ⊙ H_{bs}`) of Xinrong Guan,
Qingqing Wu, and Rui Zhang, *"Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface
Aided Multiuser Communication"* (`arXiv:2102.10886v4`).

## Main declarations

- `Papers.«arxiv-2102.10886».augReflectionVec`, `Papers.«arxiv-2102.10886».augBSChannel`,
  `Papers.«arxiv-2102.10886».augScalarChannel`, `Papers.«arxiv-2102.10886».augReflectionMatrix`:
  augmented reflection vector `\tilde{v}_i = [1, v_i^T]^T ∈ ℂ^{N+1}` and augmented channel matrices
  `\tilde{H}_{ba_1} = [h_{ba_1}, H_{bsa_1}]`, `\tilde{H}_{ba_2} = [h_{ba_2}, H_{bsa_2}]`, and
  `\tilde{h}_{a_1 a_2} = [h_{a_1 a_2}, h_{a_1 s a_2}]`.
- `Papers.«arxiv-2102.10886».lsRightInverse`, `Papers.«arxiv-2102.10886».lsRightEstimateMatrix`,
  `Papers.«arxiv-2102.10886».lsRightEstimateVec`: least-squares right-inverse estimator
  `\frac{1}{\sqrt{p}} Y V^H (V V^H)^{-1}` and noiseless recovery theorems.
- `Papers.«arxiv-2102.10886».dftRectMatrix`,
  `Papers.«arxiv-2102.10886».dftRectMatrix_mul_conjTranspose`,
  `Papers.«arxiv-2102.10886».dftRectMatrix_conjTranspose_mul`,
  `Papers.«arxiv-2102.10886».lsRightInverse_dftRectMatrix`: rectangular discrete Fourier transform
  (DFT) training pilot and reflection matrices together with orthogonality and closed-form
  pseudoinverse `\tilde{V}_1^H (\tilde{V}_1 \tilde{V}_1^H)^{-1} = \frac{1}{N+1} \tilde{V}_1^H`.
- `Papers.«arxiv-2102.10886».hadamardMul`, `Papers.«arxiv-2102.10886».hadamardSquareEst`,
  `Papers.«arxiv-2102.10886».principalSqrt`, `Papers.«arxiv-2102.10886».principalSqrtMatrix`,
  `Papers.«arxiv-2102.10886».bsToIRS_entry_sign_ambiguity`: element-wise Hadamard square recovery
  `G = \hat{H}_{bs} ⊙ \hat{H}_{bs}` and the resulting `\pm` entrywise sign ambiguity.

## Source correspondence

- Section III-A, Eqs. (1)--(8) (`manuscript_SingleColumn_arxiv.tex:196-228`):
  `augReflectionVec`, `augBSChannel`, `augScalarChannel`, `anchorA1BSReceived`,
  `anchorA1A2Received`, `lsRightEstimateMatrix_noiseless`, `lsRightEstimateVec_noiseless`.
- Section III-A, Eq. (9) (`manuscript_SingleColumn_arxiv.tex:233-245`):
  `dftRectMatrix`, `dftRectColReflection`, `dftRectMatrix_mul_conjTranspose`,
  `lsRightInverse_dftRectMatrix`.
- Section III-A, Eqs. (10)--(14) (`manuscript_SingleColumn_arxiv.tex:247-266`):
  `anchorA2BSReceived`, `hadamardSquareEst_exact`, `schemeOnePhaseOne_hadamardSquare_exact`.
- Section III-A, Eq. (15) (`manuscript_SingleColumn_arxiv.tex:267-285`):
  `principalSqrt`, `principalSqrtMatrix`, `principalSqrt_sq`, `bsToIRS_entry_sign_ambiguity`.

## Formalization notes

In `manuscript_SingleColumn_arxiv.tex:251-254` (Eq. (11)), the stacked reception vector from
anchor `A2` over time slots `i_2 = \tau_1 + 1, \dots, \tau_1 + \tau_2` is written with starting
index `\tau_1` instead of `\tau_1 + 1` (`\tau_2 + 1` columns instead of `\tau_2`). The formal
reception model `anchorA2BSReceived` indexes the `\tau_2` pilot slots via `Fin \tau_2`.
-/

public section

namespace Papers.arxiv_2102_10886

open scoped ComplexConjugate Matrix

/-! ### Augmented Reflection Vectors and Channel Matrices -/

/-- Augmented IRS reflection vector `\tilde{v} = [1, v^T]^T ∈ ℂ^{N + 1}` capturing both the direct
link (index `0`) and the `N` IRS-reflected links (indices `Fin.succ n`). -/
@[expose] def augReflectionVec {N : ℕ} (v : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  Fin.cases 1 v

/-- Definitional unfolding of `augReflectionVec`. -/
theorem augReflectionVec_def {N : ℕ} (v : Fin N → ℂ) :
    augReflectionVec v = Fin.cases 1 v :=
  rfl

@[simp, grind =]
theorem augReflectionVec_zero {N : ℕ} (v : Fin N → ℂ) : augReflectionVec v 0 = 1 :=
  rfl

@[simp, grind =]
theorem augReflectionVec_succ {N : ℕ} (v : Fin N → ℂ) (n : Fin N) :
    augReflectionVec v (Fin.succ n) = v n :=
  rfl

/-- Augmented BS-anchor channel matrix `\tilde{H}_{ba} = [h_{ba}, H_{bsa}] ∈ ℂ^{M × (N + 1)}`. -/
@[expose] def augBSChannel {M N : ℕ} (h : Fin M → ℂ) (H : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin (N + 1)) ℂ :=
  fun m ↦ Fin.cases (h m) (H m)

/-- Definitional unfolding of `augBSChannel`. -/
theorem augBSChannel_def {M N : ℕ} (h : Fin M → ℂ) (H : Matrix (Fin M) (Fin N) ℂ) :
    augBSChannel h H = fun m ↦ Fin.cases (h m) (H m) :=
  rfl

@[simp, grind =]
theorem augBSChannel_apply_zero {M N : ℕ} (h : Fin M → ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) : augBSChannel h H m 0 = h m :=
  rfl

@[simp, grind =]
theorem augBSChannel_apply_succ {M N : ℕ} (h : Fin M → ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) : augBSChannel h H m (Fin.succ n) = H m n :=
  rfl

/-- Augmented single-antenna channel row vector
`\tilde{h}_{a_1 a_2} = [h_{a_1 a_2}, h_{a_1 s a_2}] ∈ ℂ^{1 × (N + 1)}`. -/
@[expose] def augScalarChannel {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  Fin.cases h₀ h

/-- Definitional unfolding of `augScalarChannel`. -/
theorem augScalarChannel_def {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) :
    augScalarChannel h₀ h = Fin.cases h₀ h :=
  rfl

@[simp, grind =]
theorem augScalarChannel_zero {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) :
    augScalarChannel h₀ h 0 = h₀ :=
  rfl

@[simp, grind =]
theorem augScalarChannel_succ {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (n : Fin N) :
    augScalarChannel h₀ h (Fin.succ n) = h n :=
  rfl

/-- Extract the direct BS-anchor channel `h_{ba}` (column `0`) from an augmented matrix. -/
@[expose] def directPart {M N : ℕ} (Haug : Matrix (Fin M) (Fin (N + 1)) ℂ) : Fin M → ℂ :=
  fun m ↦ Haug m 0

/-- Extract the cascaded BS-IRS-anchor channel `H_{bsa}` (columns `1, ..., N`) from an augmented
matrix. -/
@[expose] def cascadedPart {M N : ℕ} (Haug : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ Haug m (Fin.succ n)

@[simp, grind =]
theorem directPart_augBSChannel {M N : ℕ} (h : Fin M → ℂ) (H : Matrix (Fin M) (Fin N) ℂ) :
    directPart (augBSChannel h H) = h :=
  rfl

@[simp, grind =]
theorem cascadedPart_augBSChannel {M N : ℕ} (h : Fin M → ℂ) (H : Matrix (Fin M) (Fin N) ℂ) :
    cascadedPart (augBSChannel h H) = H :=
  rfl

/-- Extract the direct scalar channel (entry `0`) from an augmented row vector. -/
@[expose] def scalarDirectPart {N : ℕ} (haug : Fin (N + 1) → ℂ) : ℂ :=
  haug 0

/-- Extract the cascaded IRS row channel (entries `1, ..., N`) from an augmented row vector. -/
@[expose] def scalarCascadedPart {N : ℕ} (haug : Fin (N + 1) → ℂ) : Fin N → ℂ :=
  fun n ↦ haug (Fin.succ n)

@[simp, grind =]
theorem scalarDirectPart_augScalarChannel {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) :
    scalarDirectPart (augScalarChannel h₀ h) = h₀ :=
  rfl

@[simp, grind =]
theorem scalarCascadedPart_augScalarChannel {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) :
    scalarCascadedPart (augScalarChannel h₀ h) = h :=
  rfl

/-- Augmented matrix-vector product identity:
`[h, H] [1, v^T]^T = h + H v`. -/
theorem augBSChannel_mulVec_augReflectionVec {M N : ℕ} (h : Fin M → ℂ)
    (H : Matrix (Fin M) (Fin N) ℂ) (v : Fin N → ℂ) :
    (augBSChannel h H).mulVec (augReflectionVec v) = h + H.mulVec v := by
  ext m
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, augBSChannel_apply_zero,
    augReflectionVec_zero, mul_one, augBSChannel_apply_succ, augReflectionVec_succ, Pi.add_apply]

/-- Augmented row-vector dot-product identity:
`[h_0, h] ⬝ᵥ [1, v^T]^T = h_0 + h ⬝ᵥ v`. -/
theorem augScalarChannel_dotProduct_augReflectionVec {N : ℕ} (h₀ : ℂ) (h v : Fin N → ℂ) :
    dotProduct (augScalarChannel h₀ h) (augReflectionVec v) = h₀ + dotProduct h v := by
  simp only [dotProduct, Fin.sum_univ_succ, augScalarChannel_zero, augReflectionVec_zero, mul_one,
    augScalarChannel_succ, augReflectionVec_succ]

/-- Stacked augmented IRS reflection matrix `\tilde{V} = [\tilde{v}_1, ..., \tilde{v}_τ]` of
size `(N + 1) × τ`. -/
@[expose] noncomputable def augReflectionMatrix {N τ : ℕ} (v : Fin τ → IRSReflection N) :
    Matrix (Fin (N + 1)) (Fin τ) ℂ :=
  Matrix.of fun i t ↦ augReflectionVec (v t).vec i

@[simp, grind =]
theorem augReflectionMatrix_apply {N τ : ℕ} (v : Fin τ → IRSReflection N)
    (i : Fin (N + 1)) (t : Fin τ) :
    augReflectionMatrix v i t = augReflectionVec (v t).vec i :=
  rfl

/-! ### Least-Squares Estimator and Phase I Anchor Reception Models -/

/-- Least-squares right pseudoinverse `V^H (V V^H)^{-1}` of a wide/square matrix
`V ∈ ℂ^{R × C}`. -/
@[expose] noncomputable def lsRightInverse {R C : ℕ} (V : Matrix (Fin R) (Fin C) ℂ) :
    Matrix (Fin C) (Fin R) ℂ :=
  Vᴴ * (V * Vᴴ)⁻¹

/-- Definitional unfolding of `lsRightInverse`. -/
theorem lsRightInverse_def {R C : ℕ} (V : Matrix (Fin R) (Fin C) ℂ) :
    lsRightInverse V = Vᴴ * (V * Vᴴ)⁻¹ :=
  rfl

/-- Right-inverse property `V * lsRightInverse V = I_R` whenever `V V^H` is nonsingular. -/
theorem mul_lsRightInverse {R C : ℕ} (V : Matrix (Fin R) (Fin C) ℂ)
    (hV : IsUnit (V * Vᴴ).det) :
    V * lsRightInverse V = 1 := by
  rw [lsRightInverse_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV]

/-- Least-squares matrix estimate `\frac{1}{\sqrt{p}} Y V^H (V V^H)^{-1}` for linear observation
`Y = \sqrt{p} H V + Z`. -/
@[expose] noncomputable def lsRightEstimateMatrix {M R C : ℕ} (p : ℝ) (Y : Matrix (Fin M) (Fin C) ℂ)
    (V : Matrix (Fin R) (Fin C) ℂ) : Matrix (Fin M) (Fin R) ℂ :=
  ((1 / Real.sqrt p : ℝ) : ℂ) • (Y * lsRightInverse V)

/-- Least-squares row-vector estimate `\frac{1}{\sqrt{p}} y V^H (V V^H)^{-1}` (represented as
a column vector `Fin R → ℂ`) for linear observation `y = \sqrt{p} h V + z`. -/
@[expose] noncomputable def lsRightEstimateVec {R C : ℕ} (p : ℝ) (y : Fin C → ℂ)
    (V : Matrix (Fin R) (Fin C) ℂ) : Fin R → ℂ :=
  ((1 / Real.sqrt p : ℝ) : ℂ) • ((lsRightInverse V).transpose.mulVec y)

/-- Noiseless exact recovery for `lsRightEstimateMatrix`: if `p > 0` and `V V^H` is nonsingular,
then `\frac{1}{\sqrt{p}} (\sqrt{p} H V) V^H (V V^H)^{-1} = H`. -/
theorem lsRightEstimateMatrix_noiseless {M R C : ℕ} {p : ℝ} (hp : 0 < p)
    (H : Matrix (Fin M) (Fin R) ℂ) (V : Matrix (Fin R) (Fin C) ℂ)
    (hV : IsUnit (V * Vᴴ).det) :
    lsRightEstimateMatrix p ((Real.sqrt p : ℂ) • (H * V)) V = H := by
  have hsqrt : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp)
  rw [lsRightEstimateMatrix, Matrix.smul_mul, Matrix.mul_assoc, mul_lsRightInverse V hV,
    Matrix.mul_one, smul_smul]
  simp only [one_div, Complex.ofReal_inv, inv_mul_cancel₀ hsqrt, one_smul]

/-- Noiseless exact recovery for `lsRightEstimateVec`: if `p > 0` and `V V^H` is nonsingular,
then `\frac{1}{\sqrt{p}} (\sqrt{p} V^T h) (V^H (V V^H)^{-1})^T = h`. -/
theorem lsRightEstimateVec_noiseless {R C : ℕ} {p : ℝ} (hp : 0 < p)
    (h : Fin R → ℂ) (V : Matrix (Fin R) (Fin C) ℂ) (hV : IsUnit (V * Vᴴ).det) :
    lsRightEstimateVec p ((Real.sqrt p : ℂ) • (V.transpose.mulVec h)) V = h := by
  have hsqrt : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp)
  rw [lsRightEstimateVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    mul_lsRightInverse V hV, Matrix.transpose_one, Matrix.one_mulVec, smul_smul]
  simp only [one_div, Complex.ofReal_inv, inv_mul_cancel₀ hsqrt, one_smul]

/-- Signal matrix `Y_{b,1} ∈ ℂ^{M × τ_1}` received at the BS during anchor `A1` pilot
transmission with transmit power `p_1`, reflection patterns `v`, pilot symbols `a_1`, and
additive noise `Z_{b,1}` (Section III-A, Eqs. (1), (3), (5)). -/
noncomputable def anchorA1BSReceived {M N K τ₁ : ℕ} (ch : AnchorIRSChannels M N K)
    (p₁ : ℝ) (v : Fin τ₁ → IRSReflection N) (a₁ : Fin τ₁ → ℂ)
    (Z : Matrix (Fin M) (Fin τ₁) ℂ) : Matrix (Fin M) (Fin τ₁) ℂ :=
  (Real.sqrt p₁ : ℂ) •
      (augBSChannel ch.bsToA1 ch.cascadedBSIRSA1 * augReflectionMatrix v * Matrix.diagonal a₁) +
    Z

/-- Column `t` of `anchorA1BSReceived` expands to the physical multipath received signal
`\sqrt{p_1} (h_{ba_1} + H_{bs} Φ_t h_{sa_1}) a_{1,t} + z_b^{(t)}` (Eq. (1)). -/
theorem anchorA1BSReceived_col_eq {M N K τ₁ : ℕ} (ch : AnchorIRSChannels M N K)
    (p₁ : ℝ) (v : Fin τ₁ → IRSReflection N) (a₁ : Fin τ₁ → ℂ)
    (Z : Matrix (Fin M) (Fin τ₁) ℂ) (t : Fin τ₁) :
    (fun m ↦ anchorA1BSReceived ch p₁ v a₁ Z m t) =
      (Real.sqrt p₁ : ℂ) •
          (a₁ t • (ch.bsToA1 + ch.bsToIRS.mulVec ((v t).matrix.mulVec ch.irsToA1))) +
        fun m ↦ Z m t := by
  ext m
  rw [ch.effectiveBSIRSA1_eq_cascaded_mulVec (v t)]
  have hcol := congr_fun
    (augBSChannel_mulVec_augReflectionVec ch.bsToA1 ch.cascadedBSIRSA1 (v t).vec) m
  simp only [anchorA1BSReceived, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, augReflectionMatrix_apply]
  change (Real.sqrt p₁ : ℂ) *
      ((augBSChannel ch.bsToA1 ch.cascadedBSIRSA1).mulVec (augReflectionVec (v t).vec) m * a₁ t) +
      Z m t =
    (Real.sqrt p₁ : ℂ) * (a₁ t * (ch.bsToA1 m + ch.cascadedBSIRSA1.mulVec (v t).vec m)) +
      Z m t
  rw [hcol]
  simp only [Pi.add_apply]
  ring

/-- Signal vector `y_2 ∈ ℂ^{τ_1}` received at anchor `A2` during anchor `A1` pilot transmission
(Section III-A, Eqs. (2), (4), (6)). -/
noncomputable def anchorA1A2Received {M N K τ₁ : ℕ} (ch : AnchorIRSChannels M N K)
    (p₁ : ℝ) (v : Fin τ₁ → IRSReflection N) (a₁ : Fin τ₁ → ℂ) (z : Fin τ₁ → ℂ) : Fin τ₁ → ℂ :=
  (Real.sqrt p₁ : ℂ) •
      ((augReflectionMatrix v * Matrix.diagonal a₁).transpose.mulVec
        (augScalarChannel ch.a1ToA2 ch.cascadedA1IRSA2)) +
    z

/-- Entry `t` of `anchorA1A2Received` expands to the physical multipath received signal
`\sqrt{p_1} (h_{a_1 a_2} + h_{sa_2}^T Φ_t h_{sa_1}) a_{1,t} + z_2^{(t)}` (Eq. (2)). -/
theorem anchorA1A2Received_apply {M N K τ₁ : ℕ} (ch : AnchorIRSChannels M N K)
    (p₁ : ℝ) (v : Fin τ₁ → IRSReflection N) (a₁ : Fin τ₁ → ℂ) (z : Fin τ₁ → ℂ) (t : Fin τ₁) :
    anchorA1A2Received ch p₁ v a₁ z t =
      (Real.sqrt p₁ : ℂ) *
          ((ch.a1ToA2 + dotProduct ch.irsToA2 ((v t).matrix.mulVec ch.irsToA1)) * a₁ t) +
        z t := by
  rw [ch.effectiveA1IRSA2_eq_cascaded_dotProduct (v t)]
  have hdot := augScalarChannel_dotProduct_augReflectionVec ch.a1ToA2 ch.cascadedA1IRSA2 (v t).vec
  simp only [anchorA1A2Received, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal, augReflectionMatrix_apply]
  have hsum :
      (∑ x : Fin (N + 1), augReflectionVec (v t).vec x * a₁ t *
        augScalarChannel ch.a1ToA2 ch.cascadedA1IRSA2 x) =
        dotProduct (augScalarChannel ch.a1ToA2 ch.cascadedA1IRSA2)
          (augReflectionVec (v t).vec) * a₁ t := by
    simp only [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, hdot]
  rfl

/-- Signal matrix `Y_{b,2} ∈ ℂ^{M × τ_2}` received at the BS during anchor `A2` pilot
transmission with transmit power `p_2`, reflection patterns `v`, pilot symbols `a_2`, and
additive noise `Z_{b,2}` (Section III-A, Eqs. (10)--(11)). -/
noncomputable def anchorA2BSReceived {M N K τ₂ : ℕ} (ch : AnchorIRSChannels M N K)
    (p₂ : ℝ) (v : Fin τ₂ → IRSReflection N) (a₂ : Fin τ₂ → ℂ)
    (Z : Matrix (Fin M) (Fin τ₂) ℂ) : Matrix (Fin M) (Fin τ₂) ℂ :=
  (Real.sqrt p₂ : ℂ) •
      (augBSChannel ch.bsToA2 ch.cascadedBSIRSA2 * augReflectionMatrix v * Matrix.diagonal a₂) +
    Z

/-- Noiseless recovery of `H_{bsa_1}` from anchor `A1` pilot transmission when `a_{1,t} = 1`
(Eq. (7)). -/
theorem schemeOnePhaseOneBSA1Est_exact {M N K τ₁ : ℕ} (ch : AnchorIRSChannels M N K)
    {p₁ : ℝ} (hp₁ : 0 < p₁) (v : Fin τ₁ → IRSReflection N)
    (hV : IsUnit (augReflectionMatrix v * (augReflectionMatrix v)ᴴ).det) :
    cascadedPart
        (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v (fun _ ↦ 1) 0)
          (augReflectionMatrix v)) =
      ch.cascadedBSIRSA1 := by
  have hdiag : (Matrix.diagonal (fun _ : Fin τ₁ ↦ (1 : ℂ))) = 1 := Matrix.diagonal_one
  simp only [anchorA1BSReceived, hdiag, Matrix.mul_one, add_zero]
  rw [lsRightEstimateMatrix_noiseless hp₁ _ _ hV, cascadedPart_augBSChannel]

/-- Noiseless recovery of `h_{a_1 s a_2}` at anchor `A2` during anchor `A1` pilot transmission
when `a_{1,t} = 1` (Eq. (8)). -/
theorem schemeOnePhaseOneA1A2Est_exact {M N K τ₁ : ℕ} (ch : AnchorIRSChannels M N K)
    {p₁ : ℝ} (hp₁ : 0 < p₁) (v : Fin τ₁ → IRSReflection N)
    (hV : IsUnit (augReflectionMatrix v * (augReflectionMatrix v)ᴴ).det) :
    scalarCascadedPart
        (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v (fun _ ↦ 1) 0)
          (augReflectionMatrix v)) =
      ch.cascadedA1IRSA2 := by
  have hdiag : (Matrix.diagonal (fun _ : Fin τ₁ ↦ (1 : ℂ))) = 1 := Matrix.diagonal_one
  simp only [anchorA1A2Received, hdiag, Matrix.mul_one, add_zero]
  rw [lsRightEstimateVec_noiseless hp₁ _ _ hV, scalarCascadedPart_augScalarChannel]

/-- Noiseless recovery of `H_{bsa_2}` from anchor `A2` pilot transmission when `a_{2,t} = 1`
(Eq. (12)). -/
theorem schemeOnePhaseOneBSA2Est_exact {M N K τ₂ : ℕ} (ch : AnchorIRSChannels M N K)
    {p₂ : ℝ} (hp₂ : 0 < p₂) (v : Fin τ₂ → IRSReflection N)
    (hV : IsUnit (augReflectionMatrix v * (augReflectionMatrix v)ᴴ).det) :
    cascadedPart
        (lsRightEstimateMatrix p₂ (anchorA2BSReceived ch p₂ v (fun _ ↦ 1) 0)
          (augReflectionMatrix v)) =
      ch.cascadedBSIRSA2 := by
  have hdiag : (Matrix.diagonal (fun _ : Fin τ₂ ↦ (1 : ℂ))) = 1 := Matrix.diagonal_one
  simp only [anchorA2BSReceived, hdiag, Matrix.mul_one, add_zero]
  rw [lsRightEstimateMatrix_noiseless hp₂ _ _ hV, cascadedPart_augBSChannel]

/-! ### Rectangular DFT Training Matrices and Closed-Form Pseudoinverse -/

/-- Rectangular DFT / Vandermonde phase matrix `W_{R × C}^{(L)}` with `(r, c)` entry
`\exp(-j \frac{2\pi}{L} r c)` (`0 ≤ r < R`, `0 ≤ c < C`). Used with `R = C = L = N + 1` in
Phase I (Eq. (9)) and Scheme 2 Phase II (Eq. (24)), and with `R = M, C = L = N` or
`R = N, C = N_1, L = N` in Scheme 1 Phase II Case 2 (Eqs. (19), (22)). -/
@[expose] noncomputable def dftRectMatrix (R C L : ℕ) : Matrix (Fin R) (Fin C) ℂ :=
  Matrix.of fun (r : Fin R) (c : Fin C) ↦
    Complex.exp ((-2 * Real.pi * ((r : ℕ) : ℝ) * ((c : ℕ) : ℝ) / (L : ℝ) : ℝ) * Complex.I)

/-- Definitional unfolding of `dftRectMatrix`. -/
theorem dftRectMatrix_def (R C L : ℕ) :
    dftRectMatrix R C L =
      Matrix.of fun (r : Fin R) (c : Fin C) ↦
        Complex.exp ((-2 * Real.pi * ((r : ℕ) : ℝ) * ((c : ℕ) : ℝ) / (L : ℝ) : ℝ) * Complex.I) :=
  rfl

@[simp, grind =]
theorem dftRectMatrix_apply (R C L : ℕ) (r : Fin R) (c : Fin C) :
    dftRectMatrix R C L r c =
      Complex.exp ((-2 * Real.pi * ((r : ℕ) : ℝ) * ((c : ℕ) : ℝ) / (L : ℝ) : ℝ) * Complex.I) :=
  rfl

/-- Every entry of `dftRectMatrix R C L` has unit modulus (`‖W(r, c)‖ = 1`). -/
theorem norm_dftRectMatrix_apply (R C L : ℕ) (r : Fin R) (c : Fin C) :
    ‖dftRectMatrix R C L r c‖ = 1 := by
  rw [dftRectMatrix_apply, Complex.norm_exp_ofReal_mul_I]

/-- Every entry of `dftRectMatrix R C L` is nonzero. -/
theorem dftRectMatrix_apply_ne_zero (R C L : ℕ) (r : Fin R) (c : Fin C) :
    dftRectMatrix R C L r c ≠ 0 := by
  rw [dftRectMatrix_apply]
  exact Complex.exp_ne_zero _

/-- Column `c` of `dftRectMatrix N C L` defines a valid all-on `IRSReflection N`. -/
@[expose] noncomputable def dftRectMatrix_colReflection (N C L : ℕ) (c : Fin C) : IRSReflection N :=
  IRSReflection.ofUnitComplex (fun n ↦ dftRectMatrix N C L n c)
    (fun n ↦ norm_dftRectMatrix_apply N C L n c)

@[simp, grind =]
theorem dftRectMatrix_colReflection_coeff (N C L : ℕ) (c : Fin C) (n : Fin N) :
    (dftRectMatrix_colReflection N C L c).coeff n = dftRectMatrix N C L n c := by
  rw [dftRectMatrix_colReflection, IRSReflection.coeff_ofUnitComplex]

theorem dftRectMatrix_colReflection_vec (N C L : ℕ) (c : Fin C) (n : Fin N) :
    (dftRectMatrix_colReflection N C L c).vec n = dftRectMatrix N C L n c :=
  dftRectMatrix_colReflection_coeff N C L c n

private lemma sum_exp_two_pi_int_div_eq_zero {L : ℕ} (hL : 0 < L) {d : ℤ}
    (hd0 : d ≠ 0) (hdL : |d| < L) :
    ∑ k : Fin L,
        (Complex.exp ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) * Complex.I)) ^ (k : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  set z : ℂ := Complex.exp ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) * Complex.I)
  have hz_ne : z ≠ 1 := by
    rw [Ne, Complex.exp_eq_one_iff]
    rintro ⟨k, hk⟩
    have hre : (2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) = k * (2 * Real.pi) := by
      simpa [mul_comm] using congr_arg Complex.im hk
    have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hint : d = (L : ℤ) * k := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      field_simp [hpi, hL0] at hre ⊢
      linarith
    have hlt1 : -(L : ℤ) < d := (abs_lt.mp hdL).1
    have hlt2 : d < (L : ℤ) := (abs_lt.mp hdL).2
    rw [hint] at hlt1 hlt2
    have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hint
    exact hd0 hint
  have hz_pow : z ^ L = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨d, ?_⟩
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    push_cast
    field_simp [hL0]
  have hgeom : (∑ k ∈ Finset.range L, z ^ k) * (z - 1) = z ^ L - 1 := geom_sum_mul z L
  rw [hz_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-- Row-orthogonality of `dftRectMatrix R L L` when `0 < L` and `R ≤ L`:
`W_{R × L}^{(L)} (W_{R × L}^{(L)})^H = L I_R` (including Eq. (9) for `R = L = N + 1` and Eq. (19)
for `R = M < N = L`). -/
theorem dftRectMatrix_mul_conjTranspose {R L : ℕ} (hL : 0 < L) (hRL : R ≤ L) :
    dftRectMatrix R L L * (dftRectMatrix R L L)ᴴ = (L : ℂ) • (1 : Matrix (Fin R) (Fin R) ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ k : Fin L,
      dftRectMatrix R L L i k * (dftRectMatrix R L L)ᴴ k j =
        (Complex.exp
          ((2 * Real.pi * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) / (L : ℝ) : ℝ) * Complex.I)) ^ (k : ℕ) := by
    intro k
    rw [Matrix.conjTranspose_apply, dftRectMatrix_apply, dftRectMatrix_apply,
      Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp
  · have hd0 : ((j : ℤ) - (i : ℤ)) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne hij).symm)
    have hdL : |((j : ℤ) - (i : ℤ))| < L := by
      have hi : (i : ℕ) < L := lt_of_lt_of_le i.isLt hRL
      have hj : (j : ℕ) < L := lt_of_lt_of_le j.isLt hRL
      rw [abs_lt]
      constructor <;> omega
    rw [ite_eq_right (fun h ↦ False.elim (hij h)), mul_zero,
      sum_exp_two_pi_int_div_eq_zero hL hd0 hdL]

/-- Column-orthogonality of `dftRectMatrix L C L` when `0 < L` and `C ≤ L`:
`(W_{L × C}^{(L)})^H W_{L × C}^{(L)} = L I_C`. -/
theorem dftRectMatrix_conjTranspose_mul {C L : ℕ} (hL : 0 < L) (hCL : C ≤ L) :
    (dftRectMatrix L C L)ᴴ * dftRectMatrix L C L = (L : ℂ) • (1 : Matrix (Fin C) (Fin C) ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ k : Fin L,
      (dftRectMatrix L C L)ᴴ i k * dftRectMatrix L C L k j =
        (Complex.exp
          ((2 * Real.pi * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) / (L : ℝ) : ℝ) * Complex.I)) ^ (k : ℕ) := by
    intro k
    rw [Matrix.conjTranspose_apply, dftRectMatrix_apply, dftRectMatrix_apply,
      Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp
  · have hd0 : ((i : ℤ) - (j : ℤ)) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
    have hdL : |((i : ℤ) - (j : ℤ))| < L := by
      have hi : (i : ℕ) < L := lt_of_lt_of_le i.isLt hCL
      have hj : (j : ℕ) < L := lt_of_lt_of_le j.isLt hCL
      rw [abs_lt]
      constructor <;> omega
    rw [ite_eq_right (fun h ↦ False.elim (hij h)), mul_zero,
      sum_exp_two_pi_int_div_eq_zero hL hd0 hdL]

/-- Nonsingularity of `W_{R × L}^{(L)} (W_{R × L}^{(L)})^H` when `0 < L` and `R ≤ L`. -/
theorem isUnit_det_dftRectMatrix_mul_conjTranspose {R L : ℕ} (hL : 0 < L) (hRL : R ≤ L) :
    IsUnit (dftRectMatrix R L L * (dftRectMatrix R L L)ᴴ).det := by
  rw [dftRectMatrix_mul_conjTranspose hL hRL, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin]
  exact IsUnit.pow _ (Ne.isUnit (Nat.cast_ne_zero.mpr hL.ne'))

/-- Closed-form pseudoinverse of the DFT training matrix
(Eq. (9) / line 245 of `arXiv:2102.10886v4`):
`W^H (W W^H)^{-1} = \frac{1}{L} W^H` whenever `0 < L` and `R ≤ L`. -/
theorem lsRightInverse_dftRectMatrix {R L : ℕ} (hL : 0 < L) (hRL : R ≤ L) :
    lsRightInverse (dftRectMatrix R L L) = ((1 : ℂ) / (L : ℂ)) • (dftRectMatrix R L L)ᴴ := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hinv : ((L : ℂ) • (1 : Matrix (Fin R) (Fin R) ℂ))⁻¹ = ((1 : ℂ) / (L : ℂ)) • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_one_div_cancel hL0, one_smul])
  rw [lsRightInverse_def, dftRectMatrix_mul_conjTranspose hL hRL, hinv,
    Matrix.mul_smul, Matrix.mul_one]

/-- Minimum-overhead (`τ_1 = N + 1`) DFT IRS reflection schedule realizing Eq. (9): slot `t`
assigns reflection coefficient `\exp(-j \frac{2\pi}{N+1} (n+1) t)` to element `n`. -/
@[expose] noncomputable def dftReflectionSeq (N : ℕ) : Fin (N + 1) → IRSReflection N :=
  fun t ↦ IRSReflection.ofUnitComplex
    (fun n ↦ dftRectMatrix (N + 1) (N + 1) (N + 1) (Fin.succ n) t)
    (fun n ↦ norm_dftRectMatrix_apply (N + 1) (N + 1) (N + 1) (Fin.succ n) t)

/-- The stacked augmented reflection matrix of `dftReflectionSeq N` equals the `(N+1) × (N+1)` DFT
matrix `\tilde{V}_1` in Eq. (9). -/
theorem augReflectionMatrix_dftReflectionSeq (N : ℕ) :
    augReflectionMatrix (dftReflectionSeq N) = dftRectMatrix (N + 1) (N + 1) (N + 1) := by
  ext i t
  rw [augReflectionMatrix_apply]
  refine Fin.cases ?_ ?_ i
  · simp [dftRectMatrix_apply]
  · intro n
    simp [dftReflectionSeq]

/-- Nonsingularity of `\tilde{V}_1 \tilde{V}_1^H` for the minimum-overhead DFT reflection
schedule `dftReflectionSeq N` (`τ_1 = N + 1`). -/
theorem isUnit_det_augReflectionMatrix_dftReflectionSeq (N : ℕ) :
    IsUnit
      (augReflectionMatrix (dftReflectionSeq N) *
        (augReflectionMatrix (dftReflectionSeq N))ᴴ).det := by
  rw [augReflectionMatrix_dftReflectionSeq]
  exact isUnit_det_dftRectMatrix_mul_conjTranspose (Nat.succ_pos N) le_rfl

/-! ### Hadamard Square Estimation and Element-Wise Sign Ambiguity -/

/-- Element-wise (Hadamard) matrix product `(A ⊙ B)(m, n) = A(m, n) B(m, n)`. -/
@[expose] def hadamardMul {R C : ℕ} (A B : Matrix (Fin R) (Fin C) ℂ) : Matrix (Fin R) (Fin C) ℂ :=
  Matrix.of fun r c ↦ A r c * B r c

/-- Definitional unfolding of `hadamardMul`. -/
theorem hadamardMul_def {R C : ℕ} (A B : Matrix (Fin R) (Fin C) ℂ) :
    hadamardMul A B = Matrix.of fun r c ↦ A r c * B r c :=
  rfl

@[simp, grind =]
theorem hadamardMul_apply {R C : ℕ} (A B : Matrix (Fin R) (Fin C) ℂ) (r : Fin R) (c : Fin C) :
    hadamardMul A B r c = A r c * B r c :=
  rfl

/-- BS estimator `G = \hat{H}_{bsa_1} ⊙ \hat{H}_{bsa_2} (\mathrm{diag}(\hat{h}_{a_1 s a_2}))^{-1}`
for `H_{bs} ⊙ H_{bs}` (Section III-A, Eqs. (13)--(14)). -/
@[expose] noncomputable def hadamardSquareEst {M N : ℕ} (H_bsa1 H_bsa2 : Matrix (Fin M) (Fin N) ℂ)
    (h_a1sa2 : Fin N → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ H_bsa1 m n * H_bsa2 m n * (h_a1sa2 n)⁻¹

/-- Definitional unfolding of `hadamardSquareEst`. -/
theorem hadamardSquareEst_def {M N : ℕ} (H_bsa1 H_bsa2 : Matrix (Fin M) (Fin N) ℂ)
    (h_a1sa2 : Fin N → ℂ) :
    hadamardSquareEst H_bsa1 H_bsa2 h_a1sa2 =
      Matrix.of fun m n ↦ H_bsa1 m n * H_bsa2 m n * (h_a1sa2 n)⁻¹ :=
  rfl

@[simp, grind =]
theorem hadamardSquareEst_apply {M N : ℕ} (H_bsa1 H_bsa2 : Matrix (Fin M) (Fin N) ℂ)
    (h_a1sa2 : Fin N → ℂ) (m : Fin M) (n : Fin N) :
    hadamardSquareEst H_bsa1 H_bsa2 h_a1sa2 m n = H_bsa1 m n * H_bsa2 m n * (h_a1sa2 n)⁻¹ :=
  rfl

/-- Exact Hadamard square identity from true cascaded channels:
`H_{bsa_1} ⊙ H_{bsa_2} (\mathrm{diag}(h_{a_1 s a_2}))^{-1} = H_{bs} ⊙ H_{bs}` whenever
`h_{a_1 s a_2}(n) \ne 0` for all `n` (Eq. (13)). -/
theorem hadamardSquareEst_exact {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0) :
    hadamardSquareEst ch.cascadedBSIRSA1 ch.cascadedBSIRSA2 ch.cascadedA1IRSA2 =
      hadamardMul ch.bsToIRS ch.bsToIRS := by
  ext m n
  simp only [hadamardSquareEst_apply, hadamardMul_apply]
  rw [ch.cascadedBSIRSA1_mul_cascadedBSIRSA2 m n, mul_assoc, mul_inv_cancel₀ (ha12 n), mul_one,
    sq]

/-- End-to-end Phase I noiseless recovery of `H_{bs} ⊙ H_{bs}` from anchor `A1` and `A2` pilot
transmissions (`a_{1,t} = 1`, `a_{2,t} = 1`) and `A2`-to-BS feedback of `h_{a_1 s a_2}`. -/
theorem schemeOnePhaseOne_hadamardSquare_exact {M N K τ₁ τ₂ : ℕ} (ch : AnchorIRSChannels M N K)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (v₁ : Fin τ₁ → IRSReflection N) (v₂ : Fin τ₂ → IRSReflection N)
    (hV₁ : IsUnit (augReflectionMatrix v₁ * (augReflectionMatrix v₁)ᴴ).det)
    (hV₂ : IsUnit (augReflectionMatrix v₂ * (augReflectionMatrix v₂)ᴴ).det)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0) :
    let H_bsa1_hat := cascadedPart
      (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v₁ (fun _ ↦ 1) 0)
        (augReflectionMatrix v₁))
    let h_a1sa2_hat := scalarCascadedPart
      (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v₁ (fun _ ↦ 1) 0)
        (augReflectionMatrix v₁))
    let H_bsa2_hat := cascadedPart
      (lsRightEstimateMatrix p₂ (anchorA2BSReceived ch p₂ v₂ (fun _ ↦ 1) 0)
        (augReflectionMatrix v₂))
    hadamardSquareEst H_bsa1_hat H_bsa2_hat h_a1sa2_hat = hadamardMul ch.bsToIRS ch.bsToIRS := by
  dsimp only
  rw [schemeOnePhaseOneBSA1Est_exact ch hp₁ v₁ hV₁,
    schemeOnePhaseOneA1A2Est_exact ch hp₁ v₁ hV₁,
    schemeOnePhaseOneBSA2Est_exact ch hp₂ v₂ hV₂]
  exact hadamardSquareEst_exact ch ha12

/-- Principal complex square root `g = \sqrt{|z|} \exp(j \angle z / 2)` used in Eq. (15). -/
@[expose] noncomputable def principalSqrt (z : ℂ) : ℂ :=
  (Real.sqrt ‖z‖ : ℂ) * Complex.exp ((Complex.arg z / 2 : ℝ) * Complex.I)

/-- Definitional unfolding of `principalSqrt`. -/
theorem principalSqrt_def (z : ℂ) :
    principalSqrt z = (Real.sqrt ‖z‖ : ℂ) * Complex.exp ((Complex.arg z / 2 : ℝ) * Complex.I) :=
  rfl

/-- Element-wise principal square root matrix `G^{1/2}` with entries
`g_{mn} = \sqrt{|G(m,n)|} \exp(j \angle G(m,n) / 2)`. -/
@[expose] noncomputable def principalSqrtMatrix {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ principalSqrt (G m n)

@[simp, grind =]
theorem principalSqrtMatrix_apply {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) :
    principalSqrtMatrix G m n = principalSqrt (G m n) :=
  rfl

/-- Squaring `principalSqrt z` recovers `z` for every `z : ℂ`. -/
theorem principalSqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz
    simp [principalSqrt_def]
  · rw [principalSqrt_def, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z),
      ← Complex.exp_nat_mul]
    have hexp : ((2 : ℕ) : ℂ) * ((Complex.arg z / 2 : ℝ) * Complex.I) =
        (Complex.arg z : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- Entrywise `\pm` sign ambiguity (Eq. (15)): if `w^2 = z`, then
`w = principalSqrt z ∨ w = -principalSqrt z`. -/
theorem eq_or_eq_neg_principalSqrt_of_sq_eq {w z : ℂ} (hw : w ^ 2 = z) :
    w = principalSqrt z ∨ w = -principalSqrt z := by
  rw [← principalSqrt_sq z] at hw
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hw

/-- Entrywise `\pm` sign ambiguity for `H_{bs}(m, n)` given `G = hadamardSquareEst ...`
(Eq. (15)). -/
theorem bsToIRS_entry_sign_ambiguity {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0) (m : Fin M) (n : Fin N) :
    let G := hadamardSquareEst ch.cascadedBSIRSA1 ch.cascadedBSIRSA2 ch.cascadedA1IRSA2
    ch.bsToIRS m n = principalSqrt (G m n) ∨ ch.bsToIRS m n = -principalSqrt (G m n) := by
  dsimp only
  apply eq_or_eq_neg_principalSqrt_of_sq_eq
  rw [hadamardSquareEst_exact ch ha12, hadamardMul_apply, sq]

end Papers.arxiv_2102_10886
