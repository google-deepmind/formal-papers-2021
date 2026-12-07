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

public import Papers.arxiv_2102_10886.SchemeOnePhaseOne
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Scheme 1 Phase II: Direct-Link Cancellation, Lemma 1, Sign Ambiguity, and Case 1

This module formalizes the first half of Section III-B (`Phase II: Estimation of h_{bu_k} and
H_{bsu_k}`) and the Appendix (`Proof of Proposition 1`) of Xinrong Guan, Qingqing Wu, and Rui Zhang,
*"Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided Multiuser
Communication"* (`arXiv:2102.10886v4`).

## Main declarations

- `Papers.«arxiv-2102.10886».directUserBSReceived`,
  `Papers.«arxiv-2102.10886».schemeOneDirectBSEst_exact`,
  `Papers.«arxiv-2102.10886».irsOnBSReceived`, `Papers.«arxiv-2102.10886».irsOnBSReduced`,
  `Papers.«arxiv-2102.10886».irsOnBSReduced_eq`: direct BS-user channel estimation with the IRS
  turned off (`IRSReflection.off N`) and IRS-on received signal reduction after direct-link
  cancellation.
- `Papers.«arxiv-2102.10886».colRatio`, `Papers.«arxiv-2102.10886».bsToIRS_eq_colRatio_mul`,
  `Papers.«arxiv-2102.10886».candidateBSIRS`, `Papers.«arxiv-2102.10886».SignVec`,
  `Papers.«arxiv-2102.10886».signCandidateBSIRS`,
  `Papers.«arxiv-2102.10886».exists_signVec_bsToIRS_eq_candidateBSIRS`,
  `Papers.«arxiv-2102.10886».hadamardSquare_signCandidateBSIRS`: column-ratio representation of
  `H_{bs}`, candidate BS-IRS matrix `\tilde{H}_{bs}` built from `H_{bs} \odot H_{bs}` and
  `H_{bsa_1}`, `2^N` sign-ambiguity vectors (`2^N - 1` non-all-ones vectors), and Hadamard-square
  invariance.
- `Papers.«arxiv-2102.10886».lsLeftInverse`, `Papers.«arxiv-2102.10886».lsLeftInverse_mul`,
  `Papers.«arxiv-2102.10886».caseOneIRSAntennaEst`,
  `Papers.«arxiv-2102.10886».caseOneIRSAntennaEst_noiseless_eq`,
  `Papers.«arxiv-2102.10886».proposition1_caseOne`,
  `Papers.«arxiv-2102.10886».schemeOneCaseOne_exact`: least-squares left pseudoinverse, Case 1
  (`M ≥ N`) sign-ambiguous IRS-user vector recovery
  `\tilde{h}_{su_k} = \mathrm{diag}(e) h_{su_k}`, and exact sign-invariant cascaded channel
  recovery `H_{bsu_k} = \tilde{H}_{bs} \mathrm{diag}(\tilde{h}_{su_k})`.

## Source correspondence

- Section III-B, direct BS-user estimation and IRS-on signal model
  (`manuscript_SingleColumn_arxiv.tex:299-311`, `\label{y_b_1}`, `\label{y_b_2}`):
  `directUserBSReceived`, `schemeOneDirectBSEst_exact`, `irsOnBSReceived`, `irsOnBSReduced`,
  `irsOnBSReduced_eq`.
- Section III-B, Lemma 1 and candidate matrix `\tilde{H}_{bs}`
  (`manuscript_SingleColumn_arxiv.tex:324-357`): `colRatio`, `bsToIRS_eq_colRatio_mul`,
  `candidateBSIRS`.
- Section III-B, Case 1 (`M ≥ N`), Proposition 1, and Appendix proof
  (`manuscript_SingleColumn_arxiv.tex:315-381, 806-863`, `\label{y_est}`, `\label{h_suk}`,
  `\label{H_bsuk_est}`, `\label{case_a}`, `\label{hat_h_suk}`, `\label{H_bs_bar}`, `\label{y_b_4}`,
  `\label{hat_h_suk_2}`): `SignVec`, `signCandidateBSIRS`,
  `exists_signVec_bsToIRS_eq_candidateBSIRS`, `hadamardSquare_signCandidateBSIRS`,
  `lsLeftInverse`, `lsLeftInverse_mul`, `caseOneIRSAntennaEst`,
  `caseOneIRSAntennaEst_noiseless_eq`, `proposition1_caseOne`, `schemeOneCaseOne_exact`.
-/

public section

namespace Papers.arxiv_2102_10886

open scoped ComplexConjugate Matrix Kronecker

/-! ### Direct BS-User Channel Estimation and IRS-On Reception -/

/-- Signal matrix `Y_{b,3} ∈ ℂ^{M × τ_3}` received at the BS during Phase II direct-channel
training with the IRS turned off (`IRSReflection.off N`), user pilot matrix
`X ∈ ℂ^{K × τ_3}`, transmit power `p`, and additive noise `Z ∈ ℂ^{M × τ_3}`
(`manuscript_SingleColumn_arxiv.tex:299-300`). -/
@[expose] noncomputable def directUserBSReceived {M N K τ₃ : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (X : Matrix (Fin K) (Fin τ₃) ℂ) (Z : Matrix (Fin M) (Fin τ₃) ℂ) :
    Matrix (Fin M) (Fin τ₃) ℂ :=
  (Real.sqrt p : ℂ) •
      ((Matrix.of fun m k ↦
          ch.bsToUser k m +
            ch.bsToIRS.mulVec ((IRSReflection.off N).matrix.mulVec (ch.irsToUser k)) m) * X) +
    Z

/-- Definitional unfolding of `directUserBSReceived`. -/
theorem directUserBSReceived_def {M N K τ₃ : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (X : Matrix (Fin K) (Fin τ₃) ℂ) (Z : Matrix (Fin M) (Fin τ₃) ℂ) :
    directUserBSReceived ch p X Z =
      (Real.sqrt p : ℂ) •
          ((Matrix.of fun m k ↦
              ch.bsToUser k m +
                ch.bsToIRS.mulVec ((IRSReflection.off N).matrix.mulVec (ch.irsToUser k)) m) *
            X) +
        Z :=
  rfl

/-- Because the IRS is turned off (`IRSReflection.off N`), all IRS-reflected links vanish and
`directUserBSReceived` isolates the direct BS-user channel matrix `H_{bu}`. -/
theorem directUserBSReceived_eq {M N K τ₃ : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (X : Matrix (Fin K) (Fin τ₃) ℂ) (Z : Matrix (Fin M) (Fin τ₃) ℂ) :
    directUserBSReceived ch p X Z =
      (Real.sqrt p : ℂ) • ((Matrix.of fun m k ↦ ch.bsToUser k m) * X) + Z := by
  rw [directUserBSReceived_def]
  have hmat :
      (Matrix.of fun m k ↦
          ch.bsToUser k m +
            ch.bsToIRS.mulVec ((IRSReflection.off N).matrix.mulVec (ch.irsToUser k)) m) =
        Matrix.of fun m k ↦ ch.bsToUser k m := by
    ext m k
    simp only [Matrix.of_apply]
    rw [ch.effectiveChannel_off_eq_zero k, Pi.zero_apply, add_zero]
  rw [hmat]

/-- Exact noiseless least-squares recovery of the direct BS-user channel matrix `H_{bu}` when
`p > 0` and `X X^H` is nonsingular (`τ_3 ≥ K`). -/
theorem schemeOneDirectBSEst_exact {M N K τ₃ : ℕ} (ch : AnchorIRSChannels M N K)
    {p : ℝ} (hp : 0 < p) (X : Matrix (Fin K) (Fin τ₃) ℂ)
    (hX : IsUnit (X * Xᴴ).det) :
    lsRightEstimateMatrix p (directUserBSReceived ch p X 0) X =
      Matrix.of fun m k ↦ ch.bsToUser k m := by
  rw [directUserBSReceived_eq, add_zero]
  exact lsRightEstimateMatrix_noiseless hp _ X hX

/-- Exact noiseless recovery of `H_{bu}` using `τ_3 ≥ K` DFT pilot sequences
(`X = W_{K × τ_3}^{(τ_3)}`, `manuscript_SingleColumn_arxiv.tex:299-300`). -/
theorem schemeOneDirectBSEst_dft_exact {M N K τ₃ : ℕ} (ch : AnchorIRSChannels M N K)
    {p : ℝ} (hp : 0 < p) (hτ₃ : 0 < τ₃) (hKτ₃ : K ≤ τ₃) :
    lsRightEstimateMatrix p (directUserBSReceived ch p (dftRectMatrix K τ₃ τ₃) 0)
        (dftRectMatrix K τ₃ τ₃) =
      Matrix.of fun m k ↦ ch.bsToUser k m :=
  schemeOneDirectBSEst_exact ch hp (dftRectMatrix K τ₃ τ₃)
    (isUnit_det_dftRectMatrix_mul_conjTranspose hτ₃ hKτ₃)

/-- Signal vector `y_b^{(t)} ∈ ℂ^M` received at the BS in an IRS-on training slot with IRS
reflection `v`, user pilot vector `x : Fin K → ℂ`, transmit power `p`, and additive noise
`z : Fin M → ℂ` (`manuscript_SingleColumn_arxiv.tex:302-304`, `\label{y_b_1}`). -/
@[expose] noncomputable def irsOnBSReceived {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (v : IRSReflection N) (x : Fin K → ℂ) (z : Fin M → ℂ) : Fin M → ℂ :=
  (Real.sqrt p : ℂ) •
      (∑ k : Fin K, x k • (ch.bsToUser k + ch.bsToIRS.mulVec (v.matrix.mulVec (ch.irsToUser k)))) +
    z

/-- Definitional unfolding of `irsOnBSReceived`. -/
theorem irsOnBSReceived_def {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (v : IRSReflection N) (x : Fin K → ℂ) (z : Fin M → ℂ) :
    irsOnBSReceived ch p v x z =
      (Real.sqrt p : ℂ) •
          (∑ k : Fin K,
            x k • (ch.bsToUser k + ch.bsToIRS.mulVec (v.matrix.mulVec (ch.irsToUser k)))) +
        z :=
  rfl

/-- Direct-link-cancelled BS received signal vector `\bar{y}_b^{(t)} ∈ ℂ^M` obtained by
subtracting the estimated direct-channel signal `\sqrt{p} \sum_k \hat{h}_{bu_k} x_k` from
`irsOnBSReceived` (`manuscript_SingleColumn_arxiv.tex:305-311`, `\label{y_b_2}`). -/
@[expose] noncomputable def irsOnBSReduced {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (v : IRSReflection N) (x : Fin K → ℂ) (z : Fin M → ℂ)
    (h_bu_hat : Fin K → Fin M → ℂ) : Fin M → ℂ :=
  irsOnBSReceived ch p v x z - (Real.sqrt p : ℂ) • (∑ k : Fin K, x k • h_bu_hat k)

/-- Definitional unfolding of `irsOnBSReduced`. -/
theorem irsOnBSReduced_def {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (v : IRSReflection N) (x : Fin K → ℂ) (z : Fin M → ℂ)
    (h_bu_hat : Fin K → Fin M → ℂ) :
    irsOnBSReduced ch p v x z h_bu_hat =
      irsOnBSReceived ch p v x z - (Real.sqrt p : ℂ) • (∑ k : Fin K, x k • h_bu_hat k) :=
  rfl

/-- Decomposition of `irsOnBSReduced` into the cascaded BS-IRS-user signal
`\sqrt{p} \sum_k H_{bsu_k} v x_k` and the effective noise
`\bar{z}_b = z + \sqrt{p} \sum_k (h_{bu_k} - \hat{h}_{bu_k}) x_k`
(`manuscript_SingleColumn_arxiv.tex:306-311`, `\label{y_b_2}`). -/
theorem irsOnBSReduced_eq {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (v : IRSReflection N) (x : Fin K → ℂ) (z : Fin M → ℂ)
    (h_bu_hat : Fin K → Fin M → ℂ) :
    irsOnBSReduced ch p v x z h_bu_hat =
      (Real.sqrt p : ℂ) • (∑ k : Fin K, x k • (ch.cascadedBSIRSUser k).mulVec v.vec) +
        (z + (Real.sqrt p : ℂ) • (∑ k : Fin K, x k • (ch.bsToUser k - h_bu_hat k))) := by
  ext m
  simp only [irsOnBSReduced_def, irsOnBSReceived_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, ch.effectiveReflectionChannel_eq_cascaded_mulVec v]
  simp only [mul_add, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

/-! ### Column-Ratio Factorization and Candidate BS-IRS Matrix -/

/-- Antenna column-ratio matrix `\alpha_{mn} = H_{bsa_1}(m, n) / H_{bsa_1}(m_0, n)` relative to a
reference BS antenna `m_0 : Fin M` (`manuscript_SingleColumn_arxiv.tex:324-330`). -/
@[expose] noncomputable def colRatio {M N : ℕ} (H_bsa1 : Matrix (Fin M) (Fin N) ℂ) (m₀ : Fin M) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ H_bsa1 m n / H_bsa1 m₀ n

/-- Definitional unfolding of `colRatio`. -/
theorem colRatio_def {M N : ℕ} (H_bsa1 : Matrix (Fin M) (Fin N) ℂ) (m₀ : Fin M) :
    colRatio H_bsa1 m₀ = Matrix.of fun m n ↦ H_bsa1 m n / H_bsa1 m₀ n :=
  rfl

@[simp, grind =]
theorem colRatio_apply {M N : ℕ} (H_bsa1 : Matrix (Fin M) (Fin N) ℂ) (m₀ m : Fin M) (n : Fin N) :
    colRatio H_bsa1 m₀ m n = H_bsa1 m n / H_bsa1 m₀ n :=
  rfl

/-- Column-ratio factorization of `H_{bs}` (`manuscript_SingleColumn_arxiv.tex:324-330`):
whenever `H_{bsa_1}(m_0, n) ≠ 0`, `H_{bs}(m, n) = \alpha_{mn} H_{bs}(m_0, n)`. -/
theorem bsToIRS_eq_colRatio_mul {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (m₀ m : Fin M) (n : Fin N) (hm₀ : ch.cascadedBSIRSA1 m₀ n ≠ 0) :
    ch.bsToIRS m n = colRatio ch.cascadedBSIRSA1 m₀ m n * ch.bsToIRS m₀ n := by
  have hprod : ch.bsToIRS m₀ n * ch.irsToA1 n ≠ 0 := by
    simpa [ch.cascadedBSIRSA1_apply] using hm₀
  have hbs0 : ch.bsToIRS m₀ n ≠ 0 := left_ne_zero_of_mul hprod
  have hsa1 : ch.irsToA1 n ≠ 0 := right_ne_zero_of_mul hprod
  rw [colRatio_apply, ch.cascadedBSIRSA1_apply, ch.cascadedBSIRSA1_apply]
  field_simp [hbs0, hsa1]

/-- Matrix form of the column-ratio factorization:
`H_{bs} = \alpha \mathrm{diag}(H_{bs}(m_0, \cdot))`. -/
theorem bsToIRS_eq_colRatio_mul_diagonal {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (m₀ : Fin M) (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0) :
    ch.bsToIRS = colRatio ch.cascadedBSIRSA1 m₀ * Matrix.diagonal (ch.bsToIRS m₀) := by
  ext m n
  rw [Matrix.mul_diagonal]
  exact bsToIRS_eq_colRatio_mul ch m₀ m n (hm₀ n)

/-- Candidate BS-IRS channel matrix `\tilde{H}_{bs}` constructed from the Hadamard square
estimate `G`, the cascaded BS-IRS-A1 estimate `H_{bsa_1}`, and reference BS antenna `m_0` via
`\tilde{H}_{bs}(m, n) = \alpha_{mn} \sqrt{|G(m_0, n)|} \exp(j \angle G(m_0, n) / 2)`
(`manuscript_SingleColumn_arxiv.tex:346-357, 527-529`). -/
@[expose] noncomputable def candidateBSIRS {M N : ℕ} (G H_bsa1 : Matrix (Fin M) (Fin N) ℂ)
    (m₀ : Fin M) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ colRatio H_bsa1 m₀ m n * principalSqrt (G m₀ n)

/-- Definitional unfolding of `candidateBSIRS`. -/
theorem candidateBSIRS_def {M N : ℕ} (G H_bsa1 : Matrix (Fin M) (Fin N) ℂ) (m₀ : Fin M) :
    candidateBSIRS G H_bsa1 m₀ =
      Matrix.of fun m n ↦ colRatio H_bsa1 m₀ m n * principalSqrt (G m₀ n) :=
  rfl

@[simp, grind =]
theorem candidateBSIRS_apply {M N : ℕ} (G H_bsa1 : Matrix (Fin M) (Fin N) ℂ)
    (m₀ m : Fin M) (n : Fin N) :
    candidateBSIRS G H_bsa1 m₀ m n = colRatio H_bsa1 m₀ m n * principalSqrt (G m₀ n) :=
  rfl

/-- Sign-ambiguity vector `e ∈ \{+1, -1\}^N` representing column-wise `\pm 1` sign choices across
the `N` IRS elements (`manuscript_SingleColumn_arxiv.tex:822-826`). -/
abbrev SignVec (N : ℕ) : Type :=
  Fin N → ℤˣ

/-- Total number of `N`-element sign vectors `e ∈ \{+1, -1\}^N` is `2^N`. -/
theorem card_signVec (N : ℕ) : Fintype.card (SignVec N) = 2 ^ N := by
  simp

/-- Total number of non-all-ones sign vectors `e ≠ 1` in `\{+1, -1\}^N` is `2^N - 1`
(`manuscript_SingleColumn_arxiv.tex:822-823`). -/
theorem card_nonAllOnesSignVec (N : ℕ) :
    Fintype.card {e : SignVec N // e ≠ 1} = 2 ^ N - 1 := by
  rw [Fintype.card_subtype_compl (· = (1 : SignVec N)), Fintype.card_subtype_eq (1 : SignVec N),
    card_signVec]

/-- Sign-adjusted candidate BS-IRS matrix `\bar{H}_{bs}^{(e)} = \tilde{H}_{bs} \mathrm{diag}(e)`
for `e : SignVec N` (`manuscript_SingleColumn_arxiv.tex:823-825`, `\label{H_bs_bar}`). -/
@[expose] def signCandidateBSIRS {M N : ℕ} (H_tilde : Matrix (Fin M) (Fin N) ℂ) (e : SignVec N) :
    Matrix (Fin M) (Fin N) ℂ :=
  H_tilde * Matrix.diagonal fun n ↦ ((e n : ℤ) : ℂ)

/-- Definitional unfolding of `signCandidateBSIRS`. -/
theorem signCandidateBSIRS_def {M N : ℕ} (H_tilde : Matrix (Fin M) (Fin N) ℂ) (e : SignVec N) :
    signCandidateBSIRS H_tilde e = H_tilde * Matrix.diagonal fun n ↦ ((e n : ℤ) : ℂ) :=
  rfl

@[simp, grind =]
theorem signCandidateBSIRS_apply {M N : ℕ} (H_tilde : Matrix (Fin M) (Fin N) ℂ)
    (e : SignVec N) (m : Fin M) (n : Fin N) :
    signCandidateBSIRS H_tilde e m n = H_tilde m n * ((e n : ℤ) : ℂ) := by
  rw [signCandidateBSIRS_def, Matrix.mul_diagonal]

/-- Evaluating `signCandidateBSIRS` at the all-ones vector `1` yields `H_tilde`. -/
theorem signCandidateBSIRS_one {M N : ℕ} (H_tilde : Matrix (Fin M) (Fin N) ℂ) :
    signCandidateBSIRS H_tilde 1 = H_tilde := by
  ext m n
  rw [signCandidateBSIRS_apply, Pi.one_apply, Units.val_one, Int.cast_one, mul_one]

private lemma units_int_cast_sq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Every sign-adjusted candidate `signCandidateBSIRS H_tilde e` has the exact same element-wise
Hadamard square as `H_tilde`. -/
theorem hadamardSquare_signCandidateBSIRS {M N : ℕ} (H_tilde : Matrix (Fin M) (Fin N) ℂ)
    (e : SignVec N) :
    hadamardMul (signCandidateBSIRS H_tilde e) (signCandidateBSIRS H_tilde e) =
      hadamardMul H_tilde H_tilde := by
  ext m n
  simp only [hadamardMul_apply, signCandidateBSIRS_apply]
  calc
    H_tilde m n * ((e n : ℤ) : ℂ) * (H_tilde m n * ((e n : ℤ) : ℂ)) =
        (H_tilde m n * H_tilde m n) * (((e n : ℤ) : ℂ) * ((e n : ℤ) : ℂ)) := by ring
    _ = H_tilde m n * H_tilde m n := by rw [units_int_cast_sq, mul_one]

/-- When `H_{bsa_1}(m_0, n) ≠ 0` for all `n`, the true BS-IRS channel `H_{bs}` equals
`signCandidateBSIRS (candidateBSIRS (H_{bs} \odot H_{bs}) H_{bsa_1} m_0) e` for some sign vector
`e : SignVec N` (`manuscript_SingleColumn_arxiv.tex:823-841`). -/
theorem exists_signVec_bsToIRS_eq_candidateBSIRS {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (m₀ : Fin M) (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0) :
    ∃ e : SignVec N,
      ch.bsToIRS =
        signCandidateBSIRS
          (candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀) e := by
  have hcol : ∀ n : Fin N, ∃ u : ℤˣ,
      ch.bsToIRS m₀ n =
        principalSqrt ((hadamardMul ch.bsToIRS ch.bsToIRS) m₀ n) * ((u : ℤ) : ℂ) := by
    intro n
    have hsq : ch.bsToIRS m₀ n ^ 2 = (hadamardMul ch.bsToIRS ch.bsToIRS) m₀ n := by
      rw [hadamardMul_apply, sq]
    rcases eq_or_eq_neg_principalSqrt_of_sq_eq hsq with hpos | hneg
    · exact ⟨1, by simp only [Units.val_one, Int.cast_one, mul_one, hpos]⟩
    · exact ⟨-1, by simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        mul_neg_one, hneg]⟩
  choose e he using hcol
  refine ⟨e, ?_⟩
  ext m n
  rw [signCandidateBSIRS_apply, candidateBSIRS_apply, bsToIRS_eq_colRatio_mul ch m₀ m n (hm₀ n),
    he n]
  ring

/-- The candidate BS-IRS matrix `\tilde{H}_{bs}` constructed from `H_{bs} \odot H_{bs}` and
`H_{bsa_1}` has Hadamard square equal to `H_{bs} \odot H_{bs}`. -/
theorem hadamardSquare_candidateBSIRS {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (m₀ : Fin M) (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0) :
    let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
    hadamardMul H_tilde H_tilde = hadamardMul ch.bsToIRS ch.bsToIRS := by
  dsimp only
  rcases exists_signVec_bsToIRS_eq_candidateBSIRS ch m₀ hm₀ with ⟨e, he⟩
  rw [← hadamardSquare_signCandidateBSIRS _ e, ← he]

/-- When `H_{bs} ≠ \tilde{H}_{bs}` (Appendix Case 2), `H_{bs}` equals
`signCandidateBSIRS \tilde{H}_{bs} e` for a non-all-ones sign vector `e ≠ 1`
(`manuscript_SingleColumn_arxiv.tex:822-841`). -/
theorem exists_nonAllOnesSignVec_bsToIRS_eq_signCandidateBSIRS {M N K : ℕ}
    (ch : AnchorIRSChannels M N K) (m₀ : Fin M)
    (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0)
    (hne :
      ch.bsToIRS ≠
        candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀) :
    ∃ e : {e : SignVec N // e ≠ 1},
      ch.bsToIRS =
        signCandidateBSIRS
          (candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀) e.1 := by
  rcases exists_signVec_bsToIRS_eq_candidateBSIRS ch m₀ hm₀ with ⟨e, he⟩
  refine ⟨⟨e, ?_⟩, he⟩
  rintro rfl
  rw [signCandidateBSIRS_one] at he
  exact hne he

/-! ### Case 1 (`M ≥ N`) and Proof of Proposition 1 -/

/-- Least-squares left pseudoinverse `(H^H H)^{-1} H^H` of a tall/square matrix
`H ∈ ℂ^{M × N}`. -/
@[expose] noncomputable def lsLeftInverse {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  (Hᴴ * H)⁻¹ * Hᴴ

/-- Definitional unfolding of `lsLeftInverse`. -/
theorem lsLeftInverse_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) :
    lsLeftInverse H = (Hᴴ * H)⁻¹ * Hᴴ :=
  rfl

/-- Left-inverse property `lsLeftInverse H * H = I_N` whenever `H^H H` is nonsingular. -/
theorem lsLeftInverse_mul {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (hH : IsUnit (Hᴴ * H).det) :
    lsLeftInverse H * H = 1 := by
  rw [lsLeftInverse_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH]

/-- Least-squares column-vector estimate `\frac{1}{\sqrt{p}} (H^H H)^{-1} H^H y` for linear
observation `y = \sqrt{p} H h + z`. -/
@[expose] noncomputable def lsLeftEstimateVec {M N : ℕ} (p : ℝ) (H : Matrix (Fin M) (Fin N) ℂ)
    (y : Fin M → ℂ) : Fin N → ℂ :=
  ((1 / Real.sqrt p : ℝ) : ℂ) • ((lsLeftInverse H).mulVec y)

/-- Definitional unfolding of `lsLeftEstimateVec`. -/
theorem lsLeftEstimateVec_def {M N : ℕ} (p : ℝ) (H : Matrix (Fin M) (Fin N) ℂ)
    (y : Fin M → ℂ) :
    lsLeftEstimateVec p H y = ((1 / Real.sqrt p : ℝ) : ℂ) • ((lsLeftInverse H).mulVec y) :=
  rfl

/-- Noiseless exact recovery for `lsLeftEstimateVec`: if `p > 0` and `H^H H` is nonsingular,
then `\frac{1}{\sqrt{p}} (H^H H)^{-1} H^H (\sqrt{p} H h) = h`. -/
theorem lsLeftEstimateVec_noiseless {M N : ℕ} {p : ℝ} (hp : 0 < p)
    (H : Matrix (Fin M) (Fin N) ℂ) (h : Fin N → ℂ) (hH : IsUnit (Hᴴ * H).det) :
    lsLeftEstimateVec p H ((Real.sqrt p : ℂ) • (H.mulVec h)) = h := by
  have hsqrt : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp)
  rw [lsLeftEstimateVec_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, lsLeftInverse_mul H hH,
    Matrix.one_mulVec, smul_smul]
  simp only [one_div, Complex.ofReal_inv, inv_mul_cancel₀ hsqrt, one_smul]

/-- Case 1 (`M ≥ N`) least-squares estimate `\tilde{h}_{su_k}` of user `k`'s IRS-to-user channel,
given by `\frac{1}{\sqrt{p}} (\tilde{H}_{bs}^H \tilde{H}_{bs})^{-1} \tilde{H}_{bs}^H \bar{y}_b`
(`manuscript_SingleColumn_arxiv.tex:359-361`, `\label{h_suk}`). -/
@[expose] noncomputable def caseOneIRSAntennaEst {M N : ℕ} (p : ℝ)
    (H_tilde : Matrix (Fin M) (Fin N) ℂ) (y_bar : Fin M → ℂ) : Fin N → ℂ :=
  lsLeftEstimateVec p H_tilde y_bar

/-- Definitional unfolding of `caseOneIRSAntennaEst`. -/
theorem caseOneIRSAntennaEst_def {M N : ℕ} (p : ℝ)
    (H_tilde : Matrix (Fin M) (Fin N) ℂ) (y_bar : Fin M → ℂ) :
    caseOneIRSAntennaEst p H_tilde y_bar =
      ((1 / Real.sqrt p : ℝ) : ℂ) • ((lsLeftInverse H_tilde).mulVec y_bar) :=
  rfl

/-- In Case 1 (`M ≥ N`), activating `IRSReflection.identity N` while only user `k` transmits `1`
(`Pi.single k 1`) reduces `irsOnBSReduced` to `\sqrt{p} H_{bs} h_{su_k} + \bar{z}_b`
(`manuscript_SingleColumn_arxiv.tex:316-321`, `\label{y_est}`). -/
theorem irsOnBSReduced_caseOne_eq {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (k : Fin K) (z : Fin M → ℂ) (h_bu_hat : Fin K → Fin M → ℂ) :
    irsOnBSReduced ch p (IRSReflection.identity N) (Pi.single k 1 : Fin K → ℂ) z h_bu_hat =
      (Real.sqrt p : ℂ) • (ch.bsToIRS.mulVec (ch.irsToUser k)) +
        (z + (Real.sqrt p : ℂ) • (ch.bsToUser k - h_bu_hat k)) := by
  rw [irsOnBSReduced_eq]
  have hsum1 :
      (∑ k₁ : Fin K,
        (Pi.single k 1 : Fin K → ℂ) k₁ •
          (ch.cascadedBSIRSUser k₁).mulVec (IRSReflection.identity N).vec) =
        ch.bsToIRS.mulVec (ch.irsToUser k) := by
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, one_smul, ch.cascadedBSIRSUser_def, IRSReflection.vec_identity,
        ← Matrix.mulVec_mulVec]
      congr 1
      ext n
      rw [Matrix.mulVec_diagonal, Pi.one_apply, mul_one]
    · intro k₁ _ hk₁
      simp [Pi.single_eq_of_ne hk₁]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hsum2 :
      (∑ k₁ : Fin K, (Pi.single k 1 : Fin K → ℂ) k₁ • (ch.bsToUser k₁ - h_bu_hat k₁)) =
        ch.bsToUser k - h_bu_hat k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro k₁ _ hk₁
      simp [Pi.single_eq_of_ne hk₁]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  rw [hsum1, hsum2]

/-- Gram determinant invariance under column sign flips:
`det ((\tilde{H}_{bs} \mathrm{diag}(e))^H (\tilde{H}_{bs} \mathrm{diag}(e)))` equals
`det (\tilde{H}_{bs}^H \tilde{H}_{bs})`. -/
theorem det_conjTranspose_mul_signCandidateBSIRS {M N : ℕ}
    (H_tilde : Matrix (Fin M) (Fin N) ℂ) (e : SignVec N) :
    ((signCandidateBSIRS H_tilde e)ᴴ * signCandidateBSIRS H_tilde e).det =
      (H_tildeᴴ * H_tilde).det := by
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun n ↦ ((e n : ℤ) : ℂ)
  have hD_conj : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hD_sq : D * D = 1 := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [units_int_cast_sq]
    · simp [hij]
  have hprod :
      (signCandidateBSIRS H_tilde e)ᴴ * signCandidateBSIRS H_tilde e =
        D * (H_tildeᴴ * H_tilde) * D := by
    rw [signCandidateBSIRS_def]
    change (H_tilde * D)ᴴ * (H_tilde * D) = D * (H_tildeᴴ * H_tilde) * D
    simp only [Matrix.conjTranspose_mul, hD_conj, Matrix.mul_assoc]
  rw [hprod, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hD_sq,
    Matrix.det_one, one_mul]

/-- Noiseless IRS-user channel estimate under sign ambiguity (Appendix Cases 1 and 2,
`manuscript_SingleColumn_arxiv.tex:810-856`, `\label{hat_h_suk_2}`): if
`H_{bs} = \tilde{H}_{bs} \mathrm{diag}(e)`, then
`\tilde{h}_{su_k} = \mathrm{diag}(e) h_{su_k}`. -/
theorem caseOneIRSAntennaEst_noiseless_eq {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    {p : ℝ} (hp : 0 < p) (H_tilde : Matrix (Fin M) (Fin N) ℂ) (e : SignVec N)
    (hbs : ch.bsToIRS = signCandidateBSIRS H_tilde e)
    (hH : IsUnit (H_tildeᴴ * H_tilde).det) (k : Fin K) :
    caseOneIRSAntennaEst p H_tilde
        (irsOnBSReduced ch p (IRSReflection.identity N) (Pi.single k 1) 0 ch.bsToUser) =
      (Matrix.diagonal fun n ↦ ((e n : ℤ) : ℂ)).mulVec (ch.irsToUser k) := by
  rw [irsOnBSReduced_caseOne_eq, sub_self, smul_zero, add_zero, add_zero, hbs,
    signCandidateBSIRS_def, ← Matrix.mulVec_mulVec]
  exact lsLeftEstimateVec_noiseless hp H_tilde _ hH

private lemma diagonal_mulVec_diagonal {N : ℕ} (u v : Fin N → ℂ) :
    Matrix.diagonal ((Matrix.diagonal u).mulVec v) = Matrix.diagonal u * Matrix.diagonal v := by
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.mul_diagonal, Matrix.mulVec, dotProduct, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with hij
  · subst hij; rfl
  · simp

/-- Proposition 1 (`manuscript_SingleColumn_arxiv.tex:365-371, 806-863`, `\label{H_bsuk_est}`):
regardless of the column sign ambiguity between `H_{bs}` and `\tilde{H}_{bs}`, the noiseless
Case 1 estimate satisfies `H_{bsu_k} = \tilde{H}_{bs} \mathrm{diag}(\tilde{h}_{su_k})`. -/
theorem proposition1_caseOne {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (m₀ : Fin M) (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0)
    {p : ℝ} (hp : 0 < p)
    (hH : IsUnit (ch.bsToIRSᴴ * ch.bsToIRS).det) (k : Fin K) :
    let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
    let h_su_tilde := caseOneIRSAntennaEst p H_tilde
      (irsOnBSReduced ch p (IRSReflection.identity N) (Pi.single k 1) 0 ch.bsToUser)
    H_tilde * Matrix.diagonal h_su_tilde = ch.cascadedBSIRSUser k := by
  dsimp only
  rcases exists_signVec_bsToIRS_eq_candidateBSIRS ch m₀ hm₀ with ⟨e, he⟩
  set H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
  have hH_tilde : IsUnit (H_tildeᴴ * H_tilde).det := by
    rwa [← det_conjTranspose_mul_signCandidateBSIRS H_tilde e, ← he]
  rw [caseOneIRSAntennaEst_noiseless_eq ch hp H_tilde e he hH_tilde k, diagonal_mulVec_diagonal,
    ← Matrix.mul_assoc, ← signCandidateBSIRS_def, ← he, ← ch.cascadedBSIRSUser_def]

/-- End-to-end noiseless recovery for Scheme 1 Case 1 (`M ≥ N`), chaining Phase I anchor
estimation, Phase II direct BS-user estimation, candidate matrix construction, and Proposition 1. -/
theorem schemeOneCaseOne_exact {M N K τ₁ τ₂ τ₃ : ℕ} (ch : AnchorIRSChannels M N K)
    (m₀ : Fin M) (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0)
    {p₁ p₂ p : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : 0 < p)
    (v₁ : Fin τ₁ → IRSReflection N) (v₂ : Fin τ₂ → IRSReflection N)
    (hV₁ : IsUnit (augReflectionMatrix v₁ * (augReflectionMatrix v₁)ᴴ).det)
    (hV₂ : IsUnit (augReflectionMatrix v₂ * (augReflectionMatrix v₂)ᴴ).det)
    (X_direct : Matrix (Fin K) (Fin τ₃) ℂ) (hX : IsUnit (X_direct * X_directᴴ).det)
    (hH : IsUnit (ch.bsToIRSᴴ * ch.bsToIRS).det) (k : Fin K) :
    let V₁ := augReflectionMatrix v₁
    let H_bsa1_hat := cascadedPart
      (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let h_a1sa2_hat := scalarCascadedPart
      (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let H_bsa2_hat := cascadedPart
      (lsRightEstimateMatrix p₂ (anchorA2BSReceived ch p₂ v₂ (fun _ ↦ 1) 0)
        (augReflectionMatrix v₂))
    let G_hat := hadamardSquareEst H_bsa1_hat H_bsa2_hat h_a1sa2_hat
    let H_tilde := candidateBSIRS G_hat H_bsa1_hat m₀
    let H_bu_hat := lsRightEstimateMatrix p (directUserBSReceived ch p X_direct 0) X_direct
    let h_bu_hat : Fin K → Fin M → ℂ := fun k₁ m ↦ H_bu_hat m k₁
    let h_su_tilde := caseOneIRSAntennaEst p H_tilde
      (irsOnBSReduced ch p (IRSReflection.identity N) (Pi.single k 1) 0 h_bu_hat)
    H_tilde * Matrix.diagonal h_su_tilde = ch.cascadedBSIRSUser k := by
  dsimp only
  have hG := schemeOnePhaseOne_hadamardSquare_exact ch hp₁ hp₂ v₁ v₂ hV₁ hV₂ ha12
  have hA1 := schemeOnePhaseOneBSA1Est_exact ch hp₁ v₁ hV₁
  have hbu :
      (fun k₁ m ↦ lsRightEstimateMatrix p (directUserBSReceived ch p X_direct 0) X_direct m k₁) =
        ch.bsToUser := by
    ext k₁ m; rw [schemeOneDirectBSEst_exact ch hp X_direct hX, Matrix.of_apply]
  rw [hG, hA1, hbu]
  exact proposition1_caseOne ch m₀ hm₀ hp hH k

end Papers.arxiv_2102_10886
