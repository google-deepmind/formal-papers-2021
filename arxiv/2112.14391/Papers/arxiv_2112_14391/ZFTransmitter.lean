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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2112_14391.SystemModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Forcing and ZF-ISAC Transmit Precoding

This module formalizes Section IV.A.1 (Eqs. 31–41, Lemma 1) and Appendix B (Eqs. 58–60) of
`arXiv:2112.14391v2`, covering Gram matrix inverse properties, the Zero-Forcing (ZF) precoder
$\mathbf{F}_{\mathrm{ZF}}$, geometric coefficients $C_b \in [0, 1]$ and $C_a$, the augmented ISAC
channel $\mathbf{H}_e(\lambda_a)$, the explicit Schur-complement block inverse equal to
$(\mathbf{H}_e^\mathrm{H}\mathbf{H}_e)^{-1}$, the non-circular ZF-ISAC scale $\mu_a(\lambda_a)$
and precoder $\mathbf{F}_{\mathrm{ZF\text{-}ISAC}}$, interference-free UE SINR, optimal weight
$\lambda_a^\star$, and target transmit power $P_{\mathrm{ZF,tgt}}$ under standard Lean axioms.

## Main declarations

* `conjTranspose_eq_self_of_mul_eq_one`, `gramMatrix_mul_inv`, `inv_mul_gramMatrix`,
  `gramMatrix_inv_conjTranspose`, `gramMatrix_inv_sq_conjTranspose`:
  Gram inverse identities reusing `SystemModel.gramMatrix`.
* `zfScale`, `zfPrecoder`, `conjTranspose_mul_zfPrecoder`, `vecInner_col_zfPrecoder`,
  `frobNormSq_zfPrecoder`, `zfPrecoder_mul_conjTranspose`:
  ZF power normalization $\mu$, precoder $\mathbf{F}_{\mathrm{ZF}}$, inter-user orthogonality,
  total power $P$, and outer product.
* `CbCoeff`, `CaCoeff`, `CbCoeff_nonneg`, `CbCoeff_le_one`, `vecInner_Hc_gramInv_Hc_eq_ofReal`,
  `vecInner_Hc_gramInvSq_Hc_eq_ofReal`:
  coefficients $C_b \in [0, 1]$ and $C_a$ with quadratic-form realness and nonnegativity.
* `isacChannel`, `isacGramInv`, `gramMatrix_isacChannel_mul_isacGramInv`,
  `isUnit_det_gramMatrix_isacChannel`, `gramMatrix_isacChannel_inv_eq`, `trace_isacGramInv_re`,
  `trace_gramMatrix_isacChannel_inv_re`:
  augmented channel $\mathbf{H}_e(\lambda_a)$, explicit block inverse equal to
  $(\mathbf{H}_e^\mathrm{H}\mathbf{H}_e)^{-1}$, and its trace identity.
* `zfIsacScale`, `zfIsacPrecoder`, `zfIsacScale_eq_simplified`, `frobNormSq_zfIsacPrecoder`,
  `conjTranspose_isacChannel_mul_zfIsacPrecoder`, `vecInner_col_zfIsacPrecoder_comm`,
  `vecInner_aTt_zfIsacPrecoder`, `ueSINR_zfIsac`, `zfOptimalLambda`, `zfTargetPower`,
  `zfIsacScale_optimalLambda_sq`, `ueSINR_zfIsac_optimalLambda`,
  `overallBeamPattern_zfIsac_optimalLambda_eq_zfTargetPower`:
  non-circular ZF-ISAC scale and precoder, Lemma 1 closed form, total transmit power $P$, zero
  communication-sensing interference, UE SINR, and target power $P_{\mathrm{ZF,tgt}}$.

## Source correspondence

* Section IV.A.1, Eqs. (31)–(41) and Appendix B,
  Eqs. (58)–(60) of
  `ISAC_PMN_test2.tex` (`arXiv:2112.14391v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_14391

open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Gram Matrix Inverse Helpers -/

/-- A right inverse of a Hermitian matrix is Hermitian. -/
theorem conjTranspose_eq_self_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (hM : Mᴴ = M) (hMN : M * N = 1) : Nᴴ = N := by
  have h1 : Nᴴ * M = 1 := by
    have h := congrArg Matrix.conjTranspose hMN
    rwa [Matrix.conjTranspose_mul, hM, Matrix.conjTranspose_one] at h
  calc Nᴴ = Nᴴ * (M * N) := by rw [hMN, Matrix.mul_one]
    _ = (Nᴴ * M) * N := (Matrix.mul_assoc Nᴴ M N).symm
    _ = N := by rw [h1, Matrix.one_mul]

/-- Right inverse identity $(\mathbf{H}^\mathrm{H}\mathbf{H})
(\mathbf{H}^\mathrm{H}\mathbf{H})^{-1} = \mathbf{I}$. -/
theorem gramMatrix_mul_inv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℂ} (hH : IsUnit (gramMatrix H).det) :
    gramMatrix H * (gramMatrix H)⁻¹ = 1 := Matrix.mul_nonsing_inv (gramMatrix H) hH

/-- Left inverse identity $(\mathbf{H}^\mathrm{H}\mathbf{H})^{-1}
(\mathbf{H}^\mathrm{H}\mathbf{H}) = \mathbf{I}$. -/
theorem inv_mul_gramMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℂ} (hH : IsUnit (gramMatrix H).det) :
    (gramMatrix H)⁻¹ * gramMatrix H = 1 := Matrix.nonsing_inv_mul (gramMatrix H) hH

/-- The inverse of a nonsingular Gram matrix is Hermitian. -/
theorem gramMatrix_inv_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℂ} (hH : IsUnit (gramMatrix H).det) :
    ((gramMatrix H)⁻¹)ᴴ = (gramMatrix H)⁻¹ :=
  conjTranspose_eq_self_of_mul_eq_one (gramMatrix_conjTranspose H) (gramMatrix_mul_inv hH)

/-- The square of the inverse of a nonsingular Gram matrix is Hermitian. -/
theorem gramMatrix_inv_sq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℂ} (hH : IsUnit (gramMatrix H).det) :
    ((gramMatrix H)⁻¹ * (gramMatrix H)⁻¹)ᴴ = (gramMatrix H)⁻¹ * (gramMatrix H)⁻¹ := by
  rw [Matrix.conjTranspose_mul, gramMatrix_inv_conjTranspose hH]

/-- The real part of the trace of a nonsingular Gram inverse is nonnegative. -/
theorem trace_gramMatrix_inv_re_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℂ} (hH : IsUnit (gramMatrix H).det) :
    0 ≤ (Matrix.trace (gramMatrix H)⁻¹).re := by
  have hinv := (gramMatrix_posDef_of_isUnit_det hH).inv.posSemidef
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hdiag : (gramMatrix H)⁻¹.diag i =
      vecInner (Pi.single i (1 : ℂ)) ((gramMatrix H)⁻¹ *ᵥ Pi.single i (1 : ℂ)) := by
    simp [Matrix.diag, vecInner_def, Matrix.mulVec_single]
  rw [hdiag]; exact posSemidef_vecInner_re_nonneg hinv _

/-- Gram matrix of the right pseudoinverse $\mathbf{H}(\mathbf{H}^\mathrm{H}\mathbf{H})^{-1}$. -/
theorem conjTranspose_mul_gramMatrix_inv_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix m n ℂ} (hH : IsUnit (gramMatrix H).det) :
    (H * (gramMatrix H)⁻¹)ᴴ * (H * (gramMatrix H)⁻¹) = (gramMatrix H)⁻¹ := by
  rw [Matrix.conjTranspose_mul, gramMatrix_inv_conjTranspose hH, Matrix.mul_assoc,
    ← Matrix.mul_assoc Hᴴ H, ← gramMatrix_def, gramMatrix_mul_inv hH, Matrix.mul_one]

/-! ### Zero-Forcing (ZF) Communication Transmitter -/

/-- Zero-forcing power normalization factor
$\mu = \sqrt{P / \Re(\mathrm{tr}((\mathbf{H}_c^\mathrm{H}\mathbf{H}_c)^{-1}))}$. -/
noncomputable def zfScale {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) : ℝ :=
  Real.sqrt (P / (Matrix.trace (gramMatrix Hc)⁻¹).re)

theorem zfScale_def {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) :
    zfScale P Hc = Real.sqrt (P / (Matrix.trace (gramMatrix Hc)⁻¹).re) := by rfl
theorem zfScale_nonneg {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) :
    0 ≤ zfScale P Hc := Real.sqrt_nonneg _
theorem zfScale_sq {Nt K : ℕ} {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (hP : 0 ≤ P) :
    zfScale P Hc ^ 2 = P / (Matrix.trace (gramMatrix Hc)⁻¹).re :=
  Real.sq_sqrt (div_nonneg hP (trace_gramMatrix_inv_re_nonneg hHc))
theorem zfScale_pos {Nt K : ℕ} [NeZero K] {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (hP : 0 < P) : 0 < zfScale P Hc :=
  Real.sqrt_pos.mpr (div_pos hP (trace_gramMatrix_inv_re_pos hHc))

/-- Zero-forcing communication precoder
$\mathbf{F}_{\mathrm{ZF}} = \mu \mathbf{H}_c(\mathbf{H}_c^\mathrm{H}\mathbf{H}_c)^{-1}$. -/
noncomputable def zfPrecoder {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) :
    Matrix (Fin Nt) (Fin K) ℂ := (zfScale P Hc : ℂ) • (Hc * (gramMatrix Hc)⁻¹)

theorem zfPrecoder_def {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) :
    zfPrecoder P Hc = (zfScale P Hc : ℂ) • (Hc * (gramMatrix Hc)⁻¹) := by rfl

/-- Zero-forcing identity $\mathbf{H}_c^\mathrm{H}\mathbf{F}_{\mathrm{ZF}} = \mu \mathbf{I}_K$. -/
theorem conjTranspose_mul_zfPrecoder {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) :
    Hcᴴ * zfPrecoder P Hc = (zfScale P Hc : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  rw [zfPrecoder_def, Matrix.mul_smul, ← Matrix.mul_assoc, ← gramMatrix_def,
    gramMatrix_mul_inv hHc]

/-- Inter-user orthogonality $\mathbf{h}_{c,i}^\mathrm{H}\mathbf{f}_{\mathrm{ZF},j} =
\mu \delta_{i,j}$. -/
theorem vecInner_col_zfPrecoder {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (i j : Fin K) :
    vecInner (precoderCol Hc i) (precoderCol (zfPrecoder P Hc) j) =
      if i = j then (zfScale P Hc : ℂ) else 0 := by
  rw [← conjTranspose_mul_apply, conjTranspose_mul_zfPrecoder P hHc]; simp [Matrix.one_apply]

/-- Total transmit power identity $\|\mathbf{F}_{\mathrm{ZF}}\|_F^2 = P$. -/
theorem frobNormSq_zfPrecoder {Nt K : ℕ} [NeZero K] {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (hP : 0 ≤ P) : frobNormSq (zfPrecoder P Hc) = P := by
  have htr : 0 < (Matrix.trace (gramMatrix Hc)⁻¹).re := trace_gramMatrix_inv_re_pos hHc
  rw [zfPrecoder_def, frobNormSq_real_smul, frobNormSq_eq_trace_conjTranspose_mul,
    conjTranspose_mul_gramMatrix_inv_self hHc, zfScale_sq hHc hP, div_mul_cancel₀ P (ne_of_gt htr)]

/-- Outer-product identity $\mathbf{F}_{\mathrm{ZF}}\mathbf{F}_{\mathrm{ZF}}^\mathrm{H} =
\mu^2 \mathbf{H}_c (\mathbf{H}_c^\mathrm{H}\mathbf{H}_c)^{-2} \mathbf{H}_c^\mathrm{H}$. -/
theorem zfPrecoder_mul_conjTranspose {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) :
    zfPrecoder P Hc * (zfPrecoder P Hc)ᴴ =
      ((zfScale P Hc ^ 2 : ℝ) : ℂ) • (Hc * ((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) * Hcᴴ) := by
  rw [zfPrecoder_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
    gramMatrix_inv_conjTranspose hHc, Complex.ofReal_pow, sq]
  simp only [Matrix.mul_assoc]

/-! ### Geometric Coefficients $C_b$ and $C_a$ -/

/-- Null-space projection energy coefficient $C_b$. -/
noncomputable def CbCoeff {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) : ℝ :=
  1 - (vecInner aTt (Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)))).re

theorem CbCoeff_def {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) :
    CbCoeff Hc aTt = 1 - (vecInner aTt (Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)))).re := by rfl

/-- Effective trace coefficient $C_a$ of the augmented ISAC Gram inverse. -/
noncomputable def CaCoeff {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) : ℝ :=
  (Matrix.trace (gramMatrix Hc)⁻¹).re +
    (vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re /
      CbCoeff Hc aTt

theorem CaCoeff_def {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) :
    CaCoeff Hc aTt = (Matrix.trace (gramMatrix Hc)⁻¹).re +
      (vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re /
        CbCoeff Hc aTt := by rfl

/-- Realness of the projection quadratic form. -/
theorem vecInner_Hc_gramInv_Hc_eq_ofReal {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) :
    vecInner aTt (Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt))) =
      ((vecInner aTt (Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)))).re : ℂ) := by
  rw [vecInner_mulVec]
  exact vecInner_hermitian_mulVec_eq_ofReal_re (gramMatrix_inv_conjTranspose hHc) (Hcᴴ *ᵥ aTt)

theorem vecInner_Hc_gramInv_Hc_eq_one_sub_Cb {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) :
    vecInner aTt (Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt))) = ((1 - CbCoeff Hc aTt : ℝ) : ℂ) := by
  rw [vecInner_Hc_gramInv_Hc_eq_ofReal hHc aTt, CbCoeff_def]; push_cast; ring

/-- Orthogonal-projection residual identity: $C_b$ equals the squared norm of
$\mathbf{a}_T - \mathbf{H}_c(\mathbf{H}_c^\mathrm{H}\mathbf{H}_c)^{-1}
\mathbf{H}_c^\mathrm{H}\mathbf{a}_T$. -/
theorem CbCoeff_eq_vecNormSq_residual {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) :
    CbCoeff Hc aTt = vecNormSq (aTt - Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt))) := by
  let p : Fin Nt → ℂ := Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt))
  have hp : vecNormSq p = (vecInner aTt p).re := by
    rw [← vecInner_self_re]
    have hinner : vecInner p p = vecInner aTt p := by
      dsimp only [p]
      rw [vecInner_mulVec, Matrix.mulVec_mulVec, ← gramMatrix_def, Matrix.mulVec_mulVec,
        gramMatrix_mul_inv hHc, Matrix.one_mulVec, ← vecInner_mulVec]
    rw [hinner]
  rw [vecNormSq_sub, ha.vecNormSq_eq_one, hp, CbCoeff_def]; ring

/-- Nonnegativity $0 \le C_b$ for any unit steering vector and full-column-rank channel. -/
theorem CbCoeff_nonneg {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) :
    0 ≤ CbCoeff Hc aTt := by
  rw [CbCoeff_eq_vecNormSq_residual hHc ha]; exact vecNormSq_nonneg _

/-- Upper bound $C_b \le 1$ for any full-column-rank channel. -/
theorem CbCoeff_le_one {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) : CbCoeff Hc aTt ≤ 1 := by
  have hnonneg : 0 ≤ (vecInner aTt (Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)))).re := by
    rw [vecInner_mulVec]
    exact posSemidef_vecInner_re_nonneg (gramMatrix_posDef_of_isUnit_det hHc).inv.posSemidef _
  rw [CbCoeff_def]; linarith

/-- The second-order Gram-inverse quadratic form equals the squared norm of
$(\mathbf{H}_c^\mathrm{H}\mathbf{H}_c)^{-1}\mathbf{H}_c^\mathrm{H}\mathbf{a}_T$. -/
theorem vecInner_Hc_gramInvSq_Hc_eq_vecNormSq {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) :
    vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt))) =
      (vecNormSq ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)) : ℂ) := by
  rw [vecInner_mulVec, ← Matrix.mulVec_mulVec, vecInner_mulVec,
    gramMatrix_inv_conjTranspose hHc, vecInner_self_eq_ofReal]

theorem vecInner_Hc_gramInvSq_Hc_eq_ofReal {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) :
    vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt))) =
      ((vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re :
        ℂ) := by rw [vecInner_Hc_gramInvSq_Hc_eq_vecNormSq hHc aTt, Complex.ofReal_re]

theorem vecNormSq_gramMatrix_inv_mulVec {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) :
    vecNormSq ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)) =
      (vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re := by
  rw [vecInner_Hc_gramInvSq_Hc_eq_vecNormSq hHc aTt, Complex.ofReal_re]

theorem vecInner_Hc_gramInvSq_Hc_re_nonneg {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) :
    0 ≤ (vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re := by
  rw [← vecNormSq_gramMatrix_inv_mulVec hHc aTt]; exact vecNormSq_nonneg _

/-- Target projection power $\|\mathbf{F}_{\mathrm{ZF}}^\mathrm{H}\mathbf{a}_T\|^2$. -/
theorem vecNormSq_zfPrecoder_conjTranspose_mulVec {Nt K : ℕ} (P : ℝ)
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) :
    vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) = zfScale P Hc ^ 2 *
      (vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re := by
  rw [zfPrecoder_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mulVec, vecNormSq_real_smul, Matrix.conjTranspose_mul,
    gramMatrix_inv_conjTranspose hHc, ← Matrix.mulVec_mulVec,
    vecNormSq_gramMatrix_inv_mulVec hHc]

theorem CaCoeff_eq_trace_add_normSq_zfPrecoder {Nt K : ℕ} {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) (hμ : zfScale P Hc ≠ 0) :
    CaCoeff Hc aTt = (Matrix.trace (gramMatrix Hc)⁻¹).re +
      vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) / (zfScale P Hc ^ 2 * CbCoeff Hc aTt) := by
  rw [CaCoeff_def, vecNormSq_zfPrecoder_conjTranspose_mulVec P hHc aTt,
    mul_div_mul_left _ _ (pow_ne_zero 2 hμ)]

theorem CaCoeff_pos {Nt K : ℕ} [NeZero K] {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (hCb : 0 < CbCoeff Hc aTt) :
    0 < CaCoeff Hc aTt := by
  rw [CaCoeff_def]
  exact add_pos_of_pos_of_nonneg (trace_gramMatrix_inv_re_pos hHc)
    (div_nonneg (vecInner_Hc_gramInvSq_Hc_re_nonneg hHc aTt) (le_of_lt hCb))

/-! ### Augmented ISAC Channel and Non-Circular Block Gram Inverse -/

/-- Augmented ISAC channel matrix
$\mathbf{H}_e(\lambda_a) = [\mathbf{H}_c, \lambda_a \mathbf{a}_T(\phi_t)]$. -/
def isacChannel {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) (la : ℝ) :
    Matrix (Fin Nt) (Fin K ⊕ Unit) ℂ :=
  Matrix.of fun m j ↦ match j with | Sum.inl k => Hc m k | Sum.inr _ => (la : ℂ) * aTt m

theorem isacChannel_def {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) (la : ℝ) :
    isacChannel Hc aTt la =
      Matrix.of fun m j ↦ match j with | Sum.inl k => Hc m k | Sum.inr _ => (la : ℂ) * aTt m := by
  rfl
@[simp] theorem isacChannel_apply_inl {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (la : ℝ) (m : Fin Nt) (k : Fin K) : isacChannel Hc aTt la m (Sum.inl k) = Hc m k := by rfl
@[simp] theorem isacChannel_apply_inr {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (la : ℝ) (m : Fin Nt) (u : Unit) :
    isacChannel Hc aTt la m (Sum.inr u) = (la : ℂ) * aTt m := by rfl

theorem gramMatrix_isacChannel_inl_inl {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) (i j : Fin K) :
    gramMatrix (isacChannel Hc aTt la) (Sum.inl i) (Sum.inl j) = gramMatrix Hc i j := by
  simp [gramMatrix_def, Matrix.mul_apply]

theorem gramMatrix_isacChannel_inl_inr {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) (i : Fin K) (u : Unit) :
    gramMatrix (isacChannel Hc aTt la) (Sum.inl i) (Sum.inr u) = (la : ℂ) * (Hcᴴ *ᵥ aTt) i := by
  simp only [gramMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply, isacChannel_apply_inl,
    isacChannel_apply_inr, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem gramMatrix_isacChannel_inr_inl {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) (u : Unit) (j : Fin K) :
    gramMatrix (isacChannel Hc aTt la) (Sum.inr u) (Sum.inl j) =
      (la : ℂ) * star ((Hcᴴ *ᵥ aTt) j) := by
  simp only [gramMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply, isacChannel_apply_inl,
    isacChannel_apply_inr, Matrix.mulVec, dotProduct, star_mul, star_sum, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem gramMatrix_isacChannel_inr_inr {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) (la : ℝ) (u₁ u₂ : Unit) :
    gramMatrix (isacChannel Hc aTt la) (Sum.inr u₁) (Sum.inr u₂) = ((la ^ 2 : ℝ) : ℂ) := by
  have h1 : gramMatrix (isacChannel Hc aTt la) (Sum.inr u₁) (Sum.inr u₂) =
      ((la : ℂ) ^ 2) * vecInner aTt aTt := by
    simp only [gramMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply, isacChannel_apply_inr,
      Complex.star_def, map_mul, Complex.conj_ofReal, vecInner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, ha.vecInner_self, mul_one]; push_cast; rfl

/-- Explicit Schur-complement block inverse of
$\mathbf{H}_e(\lambda_a)^\mathrm{H}\mathbf{H}_e(\lambda_a)$. -/
noncomputable def isacGramInv {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (la : ℝ) : Matrix (Fin K ⊕ Unit) (Fin K ⊕ Unit) ℂ :=
  let v : Fin K → ℂ := (gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)
  let Cb : ℝ := CbCoeff Hc aTt
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl k₁, Sum.inl k₂ =>
        (gramMatrix Hc)⁻¹ k₁ k₂ + ((1 / Cb : ℝ) : ℂ) * (v k₁ * star (v k₂))
    | Sum.inl k₁, Sum.inr _ => ((-1 / (la * Cb) : ℝ) : ℂ) * v k₁
    | Sum.inr _, Sum.inl k₂ => ((-1 / (la * Cb) : ℝ) : ℂ) * star (v k₂)
    | Sum.inr _, Sum.inr _ => ((1 / (la ^ 2 * Cb) : ℝ) : ℂ)

theorem isacGramInv_conjTranspose {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) (la : ℝ) :
    (isacGramInv Hc aTt la)ᴴ = isacGramInv Hc aTt la := by
  ext (k₁ | ⟨⟩) (k₂ | ⟨⟩)
  · have hinv := congrFun (congrFun (gramMatrix_inv_conjTranspose hHc) k₁) k₂
    simp only [Matrix.conjTranspose_apply] at hinv
    simp only [isacGramInv, Matrix.conjTranspose_apply, Matrix.of_apply, star_add, star_mul,
      star_star, hinv]
    rw [Complex.star_def, Complex.conj_ofReal]; ring
  · simp [isacGramInv]
  · simp [isacGramInv]
  · simp [isacGramInv]

/-- Right block matrix inversion identity
$(\mathbf{H}_e^\mathrm{H}\mathbf{H}_e) \cdot \mathrm{isacGramInv} = \mathbf{I}$. -/
theorem gramMatrix_isacChannel_mul_isacGramInv {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) :
    gramMatrix (isacChannel Hc aTt la) * isacGramInv Hc aTt la = 1 := by
  let G := gramMatrix Hc; let u := Hcᴴ *ᵥ aTt; let v := G⁻¹ *ᵥ u; let Cb := CbCoeff Hc aTt
  have hGv : G *ᵥ v = u := by
    change G *ᵥ (G⁻¹ *ᵥ u) = u; rw [Matrix.mulVec_mulVec, gramMatrix_mul_inv hHc, Matrix.one_mulVec]
  have huv : vecInner u v = ((1 - Cb : ℝ) : ℂ) := by
    rw [← vecInner_mulVec]; exact vecInner_Hc_gramInv_Hc_eq_one_sub_Cb hHc aTt
  have hlaC : (la : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hla
  have hCbC : (Cb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCb
  ext (i | ⟨⟩) (j | ⟨⟩)
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [gramMatrix_isacChannel_inl_inl, gramMatrix_isacChannel_inl_inr, isacGramInv,
      Matrix.of_apply, Matrix.one_apply, Sum.inl.injEq]
    change (∑ x : Fin K, G i x * (G⁻¹ x j + ((1 / Cb : ℝ) : ℂ) * (v x * star (v j)))) +
        (la : ℂ) * u i * (((-1 / (la * Cb) : ℝ) : ℂ) * star (v j)) = if i = j then 1 else 0
    have hsum : (∑ x : Fin K, G i x * (G⁻¹ x j + ((1 / Cb : ℝ) : ℂ) * (v x * star (v j)))) =
        (G * G⁻¹) i j + ((1 / Cb : ℝ) : ℂ) * (G *ᵥ v) i * star (v j) := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, gramMatrix_mul_inv hHc, hGv, Matrix.one_apply]
    push_cast; split_ifs <;> · field_simp; ring
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [gramMatrix_isacChannel_inl_inl, gramMatrix_isacChannel_inl_inr, isacGramInv,
      Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
    change (∑ x : Fin K, G i x * (((-1 / (la * Cb) : ℝ) : ℂ) * v x)) +
        (la : ℂ) * u i * ((1 / (la ^ 2 * Cb) : ℝ) : ℂ) = 0
    have hsum : (∑ x : Fin K, G i x * (((-1 / (la * Cb) : ℝ) : ℂ) * v x)) =
        ((-1 / (la * Cb) : ℝ) : ℂ) * (G *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hGv]; push_cast; field_simp; ring
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [gramMatrix_isacChannel_inr_inl, gramMatrix_isacChannel_inr_inr Hc ha la,
      isacGramInv, Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
    change (∑ x : Fin K,
        ((la : ℂ) * star (u x)) * (G⁻¹ x j + ((1 / Cb : ℝ) : ℂ) * (v x * star (v j)))) +
        ((la ^ 2 : ℝ) : ℂ) * (((-1 / (la * Cb) : ℝ) : ℂ) * star (v j)) = 0
    have hGinvu : (∑ x : Fin K, star (u x) * G⁻¹ x j) = star (v j) := by
      have hvj : star (v j) = ∑ x : Fin K, star (G⁻¹ j x) * star (u x) := by
        change star (∑ x : Fin K, G⁻¹ j x * u x) = _
        rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, mul_comm]
      rw [hvj]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsym := congrFun (congrFun (gramMatrix_inv_conjTranspose hHc) x) j
      simp only [Matrix.conjTranspose_apply] at hsym; rw [hsym, mul_comm]
    have hsum : (∑ x : Fin K,
        ((la : ℂ) * star (u x)) * (G⁻¹ x j + ((1 / Cb : ℝ) : ℂ) * (v x * star (v j)))) =
        (la : ℂ) * (∑ x : Fin K, star (u x) * G⁻¹ x j) +
        (la : ℂ) * ((1 / Cb : ℝ) : ℂ) * vecInner u v * star (v j) := by
      rw [vecInner_apply]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hGinvu, huv]; push_cast; field_simp; ring
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [gramMatrix_isacChannel_inr_inl, gramMatrix_isacChannel_inr_inr Hc ha la,
      isacGramInv, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
    change (∑ x : Fin K, ((la : ℂ) * star (u x)) * (((-1 / (la * Cb) : ℝ) : ℂ) * v x)) +
        ((la ^ 2 : ℝ) : ℂ) * ((1 / (la ^ 2 * Cb) : ℝ) : ℂ) = 1
    have hsum : (∑ x : Fin K, ((la : ℂ) * star (u x)) * (((-1 / (la * Cb) : ℝ) : ℂ) * v x)) =
        (la : ℂ) * ((-1 / (la * Cb) : ℝ) : ℂ) * vecInner u v := by
      rw [vecInner_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, huv]; push_cast; field_simp; ring

/-- Left block matrix inversion identity. -/
theorem isacGramInv_mul_gramMatrix_isacChannel {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) :
    isacGramInv Hc aTt la * gramMatrix (isacChannel Hc aTt la) = 1 := by
  have h := congrArg Matrix.conjTranspose (gramMatrix_isacChannel_mul_isacGramInv hHc ha hla hCb)
  rwa [Matrix.conjTranspose_mul, isacGramInv_conjTranspose hHc, gramMatrix_conjTranspose,
    Matrix.conjTranspose_one] at h

/-- Nonsingularity of $\mathbf{H}_e(\lambda_a)^\mathrm{H}\mathbf{H}_e(\lambda_a)$. -/
theorem isUnit_det_gramMatrix_isacChannel {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) :
    IsUnit (gramMatrix (isacChannel Hc aTt la)).det :=
  isUnit_iff_exists_inv.mpr ⟨(isacGramInv Hc aTt la).det, by
    rw [← Matrix.det_mul, gramMatrix_isacChannel_mul_isacGramInv hHc ha hla hCb, Matrix.det_one]⟩

/-- Identification of $(\mathbf{H}_e(\lambda_a)^\mathrm{H}\mathbf{H}_e(\lambda_a))^{-1}$ with the
explicit Schur-complement block inverse. -/
theorem gramMatrix_isacChannel_inv_eq {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) :
    (gramMatrix (isacChannel Hc aTt la))⁻¹ = isacGramInv Hc aTt la := by
  have hdet := isUnit_det_gramMatrix_isacChannel hHc ha hla hCb
  calc (gramMatrix (isacChannel Hc aTt la))⁻¹
      = (gramMatrix (isacChannel Hc aTt la))⁻¹ *
          (gramMatrix (isacChannel Hc aTt la) * isacGramInv Hc aTt la) := by
        rw [gramMatrix_isacChannel_mul_isacGramInv hHc ha hla hCb, Matrix.mul_one]
    _ = ((gramMatrix (isacChannel Hc aTt la))⁻¹ * gramMatrix (isacChannel Hc aTt la)) *
          isacGramInv Hc aTt la := (Matrix.mul_assoc _ _ _).symm
    _ = isacGramInv Hc aTt la := by rw [inv_mul_gramMatrix hdet, Matrix.one_mul]

/-- Trace real-part expansion of the explicit block inverse as $C_a + 1 / (\lambda_a^2 C_b)$. -/
theorem trace_isacGramInv_re {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) (la : ℝ) :
    (Matrix.trace (isacGramInv Hc aTt la)).re = CaCoeff Hc aTt + 1 / (la ^ 2 * CbCoeff Hc aTt) := by
  rw [Matrix.trace, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [Matrix.diag_apply, isacGramInv, Matrix.of_apply, Complex.add_re, Complex.re_sum,
    Complex.ofReal_re]
  have hsum :
      (∑ x : Fin K, (((gramMatrix Hc)⁻¹ x x).re +
        (((1 / CbCoeff Hc aTt : ℝ) : ℂ) *
          (((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)) x *
            star (((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)) x))).re)) =
        (Matrix.trace (gramMatrix Hc)⁻¹).re +
          vecNormSq ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)) / CbCoeff Hc aTt := by
    rw [Finset.sum_add_distrib]; congr 1
    · simp [Matrix.trace, Complex.re_sum]
    · conv_rhs => rw [vecNormSq_def, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, one_div]
  rw [hsum, vecNormSq_gramMatrix_inv_mulVec hHc, ← CaCoeff_def]

/-- Trace identity $\Re(\mathrm{tr}((\mathbf{H}_e(\lambda_a)^\mathrm{H}
\mathbf{H}_e(\lambda_a))^{-1})) = C_a + 1 / (\lambda_a^2 C_b)$. -/
theorem trace_gramMatrix_isacChannel_inv_re {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) :
    (Matrix.trace (gramMatrix (isacChannel Hc aTt la))⁻¹).re =
      CaCoeff Hc aTt + 1 / (la ^ 2 * CbCoeff Hc aTt) := by
  rw [gramMatrix_isacChannel_inv_eq hHc ha hla hCb, trace_isacGramInv_re hHc]

/-! ### Non-Circular ZF-ISAC Transmitter, UE SINR, and Target Power -/

/-- ZF-ISAC power normalization factor $\mu_a(\lambda_a)$. -/
noncomputable def zfIsacScale {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) : ℝ :=
  Real.sqrt (P / (Matrix.trace (gramMatrix (isacChannel Hc aTt la))⁻¹).re)

theorem zfIsacScale_def {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (la : ℝ) : zfIsacScale P Hc aTt la =
      Real.sqrt (P / (Matrix.trace (gramMatrix (isacChannel Hc aTt la))⁻¹).re) := by rfl
theorem zfIsacScale_nonneg {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (la : ℝ) : 0 ≤ zfIsacScale P Hc aTt la := Real.sqrt_nonneg _

/-- Closed-form simplification $\mu_a(\lambda_a) = \sqrt{P / (C_a + 1 / (\lambda_a^2 C_b))}$. -/
theorem zfIsacScale_eq_simplified {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) :
    zfIsacScale P Hc aTt la = Real.sqrt (P / (CaCoeff Hc aTt + 1 / (la ^ 2 * CbCoeff Hc aTt))) := by
  rw [zfIsacScale_def, trace_gramMatrix_isacChannel_inv_re hHc ha hla hCb]

theorem zfIsacScale_sq {Nt K : ℕ} {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) (hP : 0 ≤ P) :
    zfIsacScale P Hc aTt la ^ 2 = P / (Matrix.trace (gramMatrix (isacChannel Hc aTt la))⁻¹).re :=
  Real.sq_sqrt (div_nonneg hP (trace_gramMatrix_inv_re_nonneg
    (isUnit_det_gramMatrix_isacChannel hHc ha hla hCb)))

theorem zfIsacScale_sq_simplified {Nt K : ℕ} {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) (hP : 0 ≤ P) :
    zfIsacScale P Hc aTt la ^ 2 = P / (CaCoeff Hc aTt + 1 / (la ^ 2 * CbCoeff Hc aTt)) := by
  rw [zfIsacScale_sq hHc ha hla hCb hP, trace_gramMatrix_isacChannel_inv_re hHc ha hla hCb]

theorem zfIsacScale_pos {Nt K : ℕ} {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) (hP : 0 < P) : 0 < zfIsacScale P Hc aTt la :=
  Real.sqrt_pos.mpr
    (div_pos hP (trace_gramMatrix_inv_re_pos (isUnit_det_gramMatrix_isacChannel hHc ha hla hCb)))

/-- Full ZF-ISAC precoder $\mathbf{F}_{\mathrm{ZF\text{-}ISAC}} = \mu_a(\lambda_a)
\mathbf{H}_e(\lambda_a)(\mathbf{H}_e(\lambda_a)^\mathrm{H}\mathbf{H}_e(\lambda_a))^{-1}$. -/
noncomputable def zfIsacPrecoder {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) : Matrix (Fin Nt) (Fin K ⊕ Unit) ℂ :=
  (zfIsacScale P Hc aTt la : ℂ) •
    (isacChannel Hc aTt la * (gramMatrix (isacChannel Hc aTt la))⁻¹)

theorem zfIsacPrecoder_def {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (la : ℝ) : zfIsacPrecoder P Hc aTt la = (zfIsacScale P Hc aTt la : ℂ) •
      (isacChannel Hc aTt la * (gramMatrix (isacChannel Hc aTt la))⁻¹) := by rfl

/-- Communication precoder block $\mathbf{F}_{\mathrm{ZF\text{-}ISAC}, c}$ extracted from
`zfIsacPrecoder`. -/
noncomputable def zfIsacCommBlock {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) : Matrix (Fin Nt) (Fin K) ℂ :=
  Matrix.of fun m k ↦ zfIsacPrecoder P Hc aTt la m (Sum.inl k)

@[simp] theorem zfIsacCommBlock_apply {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) (m : Fin Nt) (k : Fin K) :
    zfIsacCommBlock P Hc aTt la m k = zfIsacPrecoder P Hc aTt la m (Sum.inl k) := by rfl

/-- Dedicated sensing column $\mathbf{F}_{\mathrm{ZF\text{-}ISAC}, R}$ extracted from
`zfIsacPrecoder`. -/
noncomputable def zfIsacRadarBlock {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) : Matrix (Fin Nt) (Fin 1) ℂ :=
  Matrix.of fun m _ ↦ zfIsacPrecoder P Hc aTt la m (Sum.inr ())

@[simp] theorem zfIsacRadarBlock_apply {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) (m : Fin Nt) (j : Fin 1) :
    zfIsacRadarBlock P Hc aTt la m j = zfIsacPrecoder P Hc aTt la m (Sum.inr ()) := by rfl

/-- Total transmit power identity $\|\mathbf{F}_{\mathrm{ZF\text{-}ISAC}}\|_F^2 = P$. -/
theorem frobNormSq_zfIsacPrecoder {Nt K : ℕ} {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) (hP : 0 ≤ P) :
    frobNormSq (zfIsacPrecoder P Hc aTt la) = P := by
  have hHe := isUnit_det_gramMatrix_isacChannel hHc ha hla hCb
  have htr := trace_gramMatrix_inv_re_pos hHe
  rw [zfIsacPrecoder_def, frobNormSq_real_smul, frobNormSq_eq_trace_conjTranspose_mul,
    conjTranspose_mul_gramMatrix_inv_self hHe, zfIsacScale_sq hHc ha hla hCb hP,
    div_mul_cancel₀ P (ne_of_gt htr)]

/-- Augmented zero-forcing identity $\mathbf{H}_e(\lambda_a)^\mathrm{H}
\mathbf{F}_{\mathrm{ZF\text{-}ISAC}} = \mu_a(\lambda_a)\mathbf{I}_{K+1}$. -/
theorem conjTranspose_isacChannel_mul_zfIsacPrecoder {Nt K : ℕ} (P : ℝ)
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) {la : ℝ} (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) :
    (isacChannel Hc aTt la)ᴴ * zfIsacPrecoder P Hc aTt la =
      (zfIsacScale P Hc aTt la : ℂ) • (1 : Matrix (Fin K ⊕ Unit) (Fin K ⊕ Unit) ℂ) := by
  have hHe := isUnit_det_gramMatrix_isacChannel hHc ha hla hCb
  rw [zfIsacPrecoder_def, Matrix.mul_smul, ← Matrix.mul_assoc, ← gramMatrix_def,
    gramMatrix_mul_inv hHe]

/-- Zero-interference relation $\mathbf{h}_{c,i}^\mathrm{H}\mathbf{f}_{\mathrm{ZF\text{-}ISAC}, j}
= \mu_a(\lambda_a)\delta_{i,j}$. -/
theorem vecInner_col_zfIsacPrecoder_comm {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) (i : Fin K) (j : Fin K ⊕ Unit) :
    vecInner (precoderCol Hc i) (precoderCol (zfIsacPrecoder P Hc aTt la) j) =
      if Sum.inl i = j then (zfIsacScale P Hc aTt la : ℂ) else 0 := by
  have h := congrFun (congrFun
    (conjTranspose_isacChannel_mul_zfIsacPrecoder P hHc ha hla hCb) (Sum.inl i)) j
  simpa [Matrix.mul_apply, vecInner_apply, precoderCol_apply, Matrix.one_apply] using h

/-- Target steering inner product $\mathbf{a}_T^\mathrm{H}(\phi_t)
\mathbf{f}_{\mathrm{ZF\text{-}ISAC}, j}$. -/
theorem vecInner_aTt_zfIsacPrecoder {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) (j : Fin K ⊕ Unit) :
    vecInner aTt (precoderCol (zfIsacPrecoder P Hc aTt la) j) =
      if j = Sum.inr () then ((zfIsacScale P Hc aTt la / la : ℝ) : ℂ) else 0 := by
  have h := congrFun (congrFun
    (conjTranspose_isacChannel_mul_zfIsacPrecoder P hHc ha hla hCb) (Sum.inr ())) j
  have hmul : (la : ℂ) * vecInner aTt (precoderCol (zfIsacPrecoder P Hc aTt la) j) =
      if Sum.inr () = j then (zfIsacScale P Hc aTt la : ℂ) else 0 := by
    rw [vecInner_apply, Finset.mul_sum]
    simpa [Matrix.mul_apply, precoderCol_apply, Matrix.one_apply, Complex.star_def,
      mul_assoc] using h
  have hlaC : (la : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hla
  cases j with
  | inl k =>
    simp only [reduceCtorEq, ↓reduceIte] at hmul ⊢
    exact (mul_eq_zero.mp hmul).resolve_left hlaC
  | inr u =>
    cases u; simp only [↓reduceIte] at hmul ⊢
    rw [Complex.ofReal_div, eq_div_iff hlaC, mul_comm, hmul]

/-- Equal UE SINR $\gamma_k = \mu_a(\lambda_a)^2 / \sigma_c^2$ under the ZF-ISAC precoder. -/
theorem ueSINR_zfIsac {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) (σcSq : ℝ) (k : Fin K) :
    ueSINR (precoderCol Hc k) (zfIsacCommBlock P Hc aTt la) (zfIsacRadarBlock P Hc aTt la) σcSq k =
      zfIsacScale P Hc aTt la ^ 2 / σcSq := by
  have hcolC : ∀ j : Fin K, precoderCol (zfIsacCommBlock P Hc aTt la) j =
      precoderCol (zfIsacPrecoder P Hc aTt la) (Sum.inl j) := fun j ↦ by ext m; simp
  have hcolR : ∀ j : Fin 1, precoderCol (zfIsacRadarBlock P Hc aTt la) j =
      precoderCol (zfIsacPrecoder P Hc aTt la) (Sum.inr ()) := fun j ↦ by ext m; simp
  have hMUI : multiUserInterference (precoderCol Hc k) (zfIsacCommBlock P Hc aTt la) k = 0 := by
    rw [multiUserInterference_def]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : k ≠ i := (Finset.ne_of_mem_erase hi).symm
    rw [hcolC, vecInner_col_zfIsacPrecoder_comm P hHc ha hla hCb k (Sum.inl i)]; simp [hik]
  have hSI : sensingInterference (precoderCol Hc k) (zfIsacRadarBlock P Hc aTt la) = 0 := by
    rw [sensingInterference_def, vecNormSq_conjTranspose_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hcolR, vecInner_col_zfIsacPrecoder_comm P hHc ha hla hCb k (Sum.inr ())]; simp
  rw [ueSINR_of_zero_interference _ _ _ _ _ hMUI hSI, hcolC,
    vecInner_col_zfIsacPrecoder_comm P hHc ha hla hCb k (Sum.inl k)]
  simp [Complex.normSq_ofReal, sq]

theorem overallBeamPattern_zfIsac_eq_blocks {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (la : ℝ) :
    overallBeamPattern aTt (zfIsacPrecoder P Hc aTt la) =
      overallBeamPattern aTt (zfIsacCommBlock P Hc aTt la) +
        overallBeamPattern aTt (zfIsacRadarBlock P Hc aTt la) := by
  rw [overallBeamPattern_eq_sum_streamBeamPattern, overallBeamPattern_eq_sum_streamBeamPattern,
    overallBeamPattern_eq_sum_streamBeamPattern, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), Fin.sum_univ_one]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg (streamBeamPattern aTt) (by ext m; simp)
  · exact congrArg (streamBeamPattern aTt) (by ext m; simp)

/-- Overall transmit beam pattern $\|\mathbf{a}_T^\mathrm{H}\mathbf{F}_{\mathrm{ZF\text{-}ISAC}}
\|^2 = \mu_a(\lambda_a)^2 / \lambda_a^2$ towards the sensing target. -/
theorem overallBeamPattern_zfIsac {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) {la : ℝ}
    (hla : la ≠ 0) (hCb : CbCoeff Hc aTt ≠ 0) :
    overallBeamPattern aTt (zfIsacPrecoder P Hc aTt la) = zfIsacScale P Hc aTt la ^ 2 / la ^ 2 := by
  rw [overallBeamPattern_eq_sum_streamBeamPattern, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  have hcomm :
      (∑ j : Fin K, streamBeamPattern aTt (precoderCol (zfIsacPrecoder P Hc aTt la) (Sum.inl j))) =
        0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [streamBeamPattern_def, vecInner_aTt_zfIsacPrecoder P hHc ha hla hCb (Sum.inl j)]; simp
  have hrad : streamBeamPattern aTt (precoderCol (zfIsacPrecoder P Hc aTt la) (Sum.inr ())) =
      zfIsacScale P Hc aTt la ^ 2 / la ^ 2 := by
    rw [streamBeamPattern_def, vecInner_aTt_zfIsacPrecoder P hHc ha hla hCb (Sum.inr ())]
    simp only [↓reduceIte, Complex.normSq_ofReal]; ring
  rw [hcomm, hrad, zero_add]

/-- Optimal balancing weight
$\lambda_a^\star = \sqrt{1 / (C_b (P / (\Gamma \sigma_c^2) - C_a))}$. -/
noncomputable def zfOptimalLambda {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : ℝ :=
  Real.sqrt (1 / (CbCoeff Hc aTt * (P / (Γ * σcSq) - CaCoeff Hc aTt)))

theorem zfOptimalLambda_def {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : zfOptimalLambda P Γ σcSq Hc aTt =
      Real.sqrt (1 / (CbCoeff Hc aTt * (P / (Γ * σcSq) - CaCoeff Hc aTt))) := by rfl

theorem zfOptimalLambda_pos {Nt K : ℕ} {P Γ σcSq : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    {aTt : Fin Nt → ℂ} (hΓ : 0 < Γ) (hσ : 0 < σcSq) (hCb : 0 < CbCoeff Hc aTt)
    (hbudget : Γ * σcSq * CaCoeff Hc aTt < P) : 0 < zfOptimalLambda P Γ σcSq Hc aTt := by
  have hdiff : 0 < P / (Γ * σcSq) - CaCoeff Hc aTt := by
    rw [sub_pos, lt_div_iff₀ (mul_pos hΓ hσ), mul_comm]; exact hbudget
  exact Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos hCb hdiff))

theorem zfOptimalLambda_sq {Nt K : ℕ} {P Γ σcSq : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    {aTt : Fin Nt → ℂ} (hΓ : 0 < Γ) (hσ : 0 < σcSq) (hCb : 0 < CbCoeff Hc aTt)
    (hbudget : Γ * σcSq * CaCoeff Hc aTt < P) :
    zfOptimalLambda P Γ σcSq Hc aTt ^ 2 =
      1 / (CbCoeff Hc aTt * (P / (Γ * σcSq) - CaCoeff Hc aTt)) := by
  have hdiff : 0 < P / (Γ * σcSq) - CaCoeff Hc aTt := by
    rw [sub_pos, lt_div_iff₀ (mul_pos hΓ hσ), mul_comm]; exact hbudget
  exact Real.sq_sqrt (le_of_lt (one_div_pos.mpr (mul_pos hCb hdiff)))

/-- Resultant ZF-ISAC transmit power towards the target,
$P_{\mathrm{ZF,tgt}} = (P - \Gamma \sigma_c^2 C_a) C_b$. -/
noncomputable def zfTargetPower {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : ℝ := (P - Γ * σcSq * CaCoeff Hc aTt) * CbCoeff Hc aTt

theorem zfTargetPower_def {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) :
    zfTargetPower P Γ σcSq Hc aTt = (P - Γ * σcSq * CaCoeff Hc aTt) * CbCoeff Hc aTt := by rfl

/-- At $\lambda_a = \lambda_a^\star$, $\mu_a(\lambda_a^\star)^2 = \Gamma \sigma_c^2$. -/
theorem zfIsacScale_optimalLambda_sq {Nt K : ℕ} {P Γ σcSq : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) (hP : 0 < P)
    (hΓ : 0 < Γ) (hσ : 0 < σcSq) (hCb : 0 < CbCoeff Hc aTt)
    (hbudget : Γ * σcSq * CaCoeff Hc aTt < P) :
    zfIsacScale P Hc aTt (zfOptimalLambda P Γ σcSq Hc aTt) ^ 2 = Γ * σcSq := by
  have hdiff : 0 < P / (Γ * σcSq) - CaCoeff Hc aTt := by
    rw [sub_pos, lt_div_iff₀ (mul_pos hΓ hσ), mul_comm]; exact hbudget
  have hlapos := zfOptimalLambda_pos hΓ hσ hCb hbudget
  have hterm : CaCoeff Hc aTt + 1 / (zfOptimalLambda P Γ σcSq Hc aTt ^ 2 * CbCoeff Hc aTt) =
      P / (Γ * σcSq) := by
    rw [zfOptimalLambda_sq hΓ hσ hCb hbudget]
    have hCbne : CbCoeff Hc aTt ≠ 0 := ne_of_gt hCb
    have hdiffne : P / (Γ * σcSq) - CaCoeff Hc aTt ≠ 0 := ne_of_gt hdiff
    field_simp; ring
  rw [zfIsacScale_sq_simplified hHc ha (ne_of_gt hlapos) (ne_of_gt hCb) (le_of_lt hP), hterm,
    div_div_cancel₀ (ne_of_gt hP)]

/-- At $\lambda_a = \lambda_a^\star$, every UE $k$ achieves the target SINR $\gamma_k = \Gamma$. -/
theorem ueSINR_zfIsac_optimalLambda {Nt K : ℕ} {P Γ σcSq : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) (hP : 0 < P)
    (hΓ : 0 < Γ) (hσ : 0 < σcSq) (hCb : 0 < CbCoeff Hc aTt)
    (hbudget : Γ * σcSq * CaCoeff Hc aTt < P) (k : Fin K) :
    ueSINR (precoderCol Hc k)
        (zfIsacCommBlock P Hc aTt (zfOptimalLambda P Γ σcSq Hc aTt))
        (zfIsacRadarBlock P Hc aTt (zfOptimalLambda P Γ σcSq Hc aTt)) σcSq k = Γ := by
  have hlapos := zfOptimalLambda_pos hΓ hσ hCb hbudget
  rw [ueSINR_zfIsac P hHc ha (ne_of_gt hlapos) (ne_of_gt hCb) σcSq k,
    zfIsacScale_optimalLambda_sq hHc ha hP hΓ hσ hCb hbudget,
    mul_div_cancel_right₀ Γ (ne_of_gt hσ)]

/-- At $\lambda_a = \lambda_a^\star$, the transmit power towards the target equals
$P_{\mathrm{ZF,tgt}} = \|\mathbf{a}_T^\mathrm{H}\mathbf{F}_{\mathrm{ZF\text{-}ISAC}}\|^2 =
(P - \Gamma \sigma_c^2 C_a) C_b$. -/
theorem overallBeamPattern_zfIsac_optimalLambda_eq_zfTargetPower {Nt K : ℕ} {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 < Γ) (hσ : 0 < σcSq)
    (hCb : 0 < CbCoeff Hc aTt) (hbudget : Γ * σcSq * CaCoeff Hc aTt < P) :
    overallBeamPattern aTt (zfIsacPrecoder P Hc aTt (zfOptimalLambda P Γ σcSq Hc aTt)) =
      zfTargetPower P Γ σcSq Hc aTt := by
  have hlapos := zfOptimalLambda_pos hΓ hσ hCb hbudget
  rw [overallBeamPattern_zfIsac P hHc ha (ne_of_gt hlapos) (ne_of_gt hCb),
    zfIsacScale_optimalLambda_sq hHc ha hP hΓ hσ hCb hbudget,
    zfOptimalLambda_sq hΓ hσ hCb hbudget, zfTargetPower_def]
  have hΓσne : Γ * σcSq ≠ 0 := ne_of_gt (mul_pos hΓ hσ)
  field_simp

end Papers.arxiv_2112_14391
