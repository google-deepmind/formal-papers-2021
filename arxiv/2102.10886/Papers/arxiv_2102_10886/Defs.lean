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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# System Model for Anchor-Assisted IRS Multiuser Channel Estimation

This module formalizes Section II (`System Model`) of Xinrong Guan, Qingqing Wu, and Rui Zhang,
*"Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided Multiuser
Communication"* (`arXiv:2102.10886v4`).

## Main declarations

- `Papers.«arxiv-2102.10886».IRSReflection`: passive intelligent reflecting surface (IRS) reflection
  pattern `v = [β_1 e^{j θ_1}, ..., β_N e^{j θ_N}]^T` with binary on/off amplitudes `β_n ∈ {0, 1}`
  and phase shifts `θ_n ∈ [0, 2π)`, together with its diagonal matrix `Φ = diag(v)`, off-state
  (`IRSReflection.off`), identity (`IRSReflection.identity`), and unit-modulus complex constructors
  (`IRSReflection.ofUnitComplex`).
- `Papers.«arxiv-2102.10886».AnchorIRSChannels`: complex baseband channel matrices and vectors for a
  multi-antenna base station (`M` antennas), passive IRS (`N` elements), `K` single-antenna users,
  and two single-antenna anchor nodes `A1` and `A2`.
- `Papers.«arxiv-2102.10886».cascadedBSIRSUser`, `Papers.«arxiv-2102.10886».cascadedBSIRSA1`,
  `Papers.«arxiv-2102.10886».cascadedBSIRSA2`, `Papers.«arxiv-2102.10886».cascadedA1IRSA2`, and
  `Papers.«arxiv-2102.10886».cascadedA2IRSUser`: cascaded channel matrices and vectors, together
  with the effective BS-IRS-user channel identity `H_bs Φ h_{su_k} = H_{bsu_k} v`, off-state
  vanishing, channel reciprocity, and algebraic factorization laws.

## Source correspondence

- Section II (`manuscript_SingleColumn_arxiv.tex:171-177`, Fig. 1): `IRSReflection`,
  `AnchorIRSChannels`, `effectiveChannel_eq_cascaded_mulVec`, `effectiveChannel_off_eq_zero`,
  `cascadedA1IRSA2_comm`, `cascadedBSIRSA1_mul_cascadedBSIRSA2`,
  `cascadedBSIRSA1_mul_cascadedA2IRSUser`.
-/

public section

namespace Papers.arxiv_2102_10886

open scoped ComplexConjugate

/-! ### IRS Reflection Configurations -/

/-- Passive intelligent reflecting surface (IRS) reflection pattern with `N` elements, where each
element `n` has binary on/off reflection amplitude `amp n ∈ {0, 1}` and phase shift
`phase n ∈ [0, 2π)`. -/
@[ext]
structure IRSReflection (N : ℕ) where
  /-- Binary on/off reflection amplitude `β_n ∈ {0, 1}` of element `n`. -/
  amp : Fin N → ℝ
  /-- Reflection phase shift `θ_n ∈ [0, 2π)` of element `n`. -/
  phase : Fin N → ℝ
  /-- Binary on/off amplitude constraint `β_n = 0 ∨ β_n = 1`. -/
  amp_binary : ∀ n : Fin N, amp n = 0 ∨ amp n = 1
  /-- Phase shift interval constraint `θ_n ∈ [0, 2π)`. -/
  phase_mem : ∀ n : Fin N, phase n ∈ Set.Ico 0 (2 * Real.pi)

namespace IRSReflection

/-- Complex reflection coefficient `v_n = β_n exp(j θ_n)` of the `n`-th IRS element. -/
@[expose] noncomputable def coeff {N : ℕ} (v : IRSReflection N) (n : Fin N) : ℂ :=
  (v.amp n : ℂ) * Complex.exp ((v.phase n : ℂ) * Complex.I)

/-- Definitional unfolding of `IRSReflection.coeff`. -/
theorem coeff_def {N : ℕ} (v : IRSReflection N) (n : Fin N) :
    v.coeff n = (v.amp n : ℂ) * Complex.exp ((v.phase n : ℂ) * Complex.I) :=
  rfl

/-- Complex reflection vector `v = [v_1, ..., v_N]^T ∈ ℂ^N`. -/
@[expose] noncomputable def vec {N : ℕ} (v : IRSReflection N) : Fin N → ℂ :=
  v.coeff

/-- Definitional unfolding of `IRSReflection.vec`. -/
theorem vec_def {N : ℕ} (v : IRSReflection N) : v.vec = v.coeff :=
  rfl

@[simp, grind =]
theorem vec_apply {N : ℕ} (v : IRSReflection N) (n : Fin N) : v.vec n = v.coeff n :=
  rfl

/-- Diagonal IRS phase-shift matrix `Φ = diag(v) ∈ ℂ^{N × N}`. -/
@[expose] noncomputable def matrix {N : ℕ} (v : IRSReflection N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal v.vec

/-- Definitional unfolding of `IRSReflection.matrix`. -/
theorem matrix_def {N : ℕ} (v : IRSReflection N) : v.matrix = Matrix.diagonal v.vec :=
  rfl

@[simp, grind =]
theorem matrix_apply {N : ℕ} (v : IRSReflection N) (i j : Fin N) :
    v.matrix i j = if i = j then v.coeff i else 0 :=
  Matrix.diagonal_apply v.vec i j

/-- When element `n` is turned on (`amp n = 1`), its reflection coefficient has unit modulus. -/
theorem norm_coeff_of_on {N : ℕ} (v : IRSReflection N) {n : Fin N} (hon : v.amp n = 1) :
    ‖v.coeff n‖ = 1 := by
  rw [coeff_def, hon, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

/-- Every reflection coefficient has modulus `0` or `1`. -/
theorem norm_coeff_eq_zero_or_one {N : ℕ} (v : IRSReflection N) (n : Fin N) :
    ‖v.coeff n‖ = 0 ∨ ‖v.coeff n‖ = 1 := by
  rcases v.amp_binary n with hoff | hon
  · left
    simp [coeff_def, hoff]
  · right
    exact v.norm_coeff_of_on hon

/-- Off-state IRS reflection configuration (`β_n = 0`, `θ_n = 0` for all `n`), used to isolate the
direct BS-user channels in Phase II. -/
@[expose] noncomputable def off (N : ℕ) : IRSReflection N where
  amp := fun _ ↦ 0
  phase := fun _ ↦ 0
  amp_binary := fun _ ↦ Or.inl rfl
  phase_mem := fun _ ↦ ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩

@[simp, grind =]
theorem coeff_off (N : ℕ) (n : Fin N) : (off N).coeff n = 0 := by
  simp [coeff_def, off]

@[simp, grind =]
theorem vec_off (N : ℕ) : (off N).vec = 0 := by
  ext n
  exact coeff_off N n

@[simp]
theorem matrix_off (N : ℕ) : (off N).matrix = 0 := by
  ext i j
  simp

/-- All-on identity IRS reflection configuration (`β_n = 1`, `θ_n = 0`, so `Φ = I_N`), used in
Scheme 1 Phase II when `M ≥ N`. -/
@[expose] noncomputable def identity (N : ℕ) : IRSReflection N where
  amp := fun _ ↦ 1
  phase := fun _ ↦ 0
  amp_binary := fun _ ↦ Or.inr rfl
  phase_mem := fun _ ↦ ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩

@[simp, grind =]
theorem coeff_identity (N : ℕ) (n : Fin N) : (identity N).coeff n = 1 := by
  simp [coeff_def, identity]

@[simp, grind =]
theorem vec_identity (N : ℕ) : (identity N).vec = 1 := by
  ext n
  exact coeff_identity N n

@[simp]
theorem matrix_identity (N : ℕ) : (identity N).matrix = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Construct an all-on IRS reflection configuration from prescribed phases `θ : Fin N → ℝ` in
`[0, 2π)`. -/
@[expose] noncomputable def ofPhase {N : ℕ} (θ : Fin N → ℝ)
    (hθ : ∀ n : Fin N, θ n ∈ Set.Ico 0 (2 * Real.pi)) : IRSReflection N where
  amp := fun _ ↦ 1
  phase := θ
  amp_binary := fun _ ↦ Or.inr rfl
  phase_mem := hθ

@[simp, grind =]
theorem coeff_ofPhase {N : ℕ} (θ : Fin N → ℝ)
    (hθ : ∀ n : Fin N, θ n ∈ Set.Ico 0 (2 * Real.pi)) (n : Fin N) :
    (ofPhase θ hθ).coeff n = Complex.exp ((θ n : ℂ) * Complex.I) := by
  simp [coeff_def, ofPhase]

private lemma exp_principalAngle (z : ℂ) (hz : ‖z‖ = 1) :
    Complex.exp
      (((if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi : ℝ) : ℂ) *
        Complex.I) = z := by
  have hnorm : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at h
  split_ifs with h
  · exact hnorm
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact hnorm

/-- Construct an all-on IRS reflection configuration realizing any vector `w : Fin N → ℂ` of
unit-modulus entries `‖w n‖ = 1`. -/
@[expose] noncomputable def ofUnitComplex {N : ℕ} (w : Fin N → ℂ) (_hw : ∀ n : Fin N, ‖w n‖ = 1) :
    IRSReflection N :=
  ofPhase
    (fun n ↦ if 0 ≤ Complex.arg (w n) then Complex.arg (w n)
      else Complex.arg (w n) + 2 * Real.pi)
    (fun n ↦ by
      have hmem := Complex.arg_mem_Ioc (w n)
      split_ifs with h
      · exact ⟨h, lt_of_le_of_lt hmem.2 (by linarith [Real.pi_pos])⟩
      · have hlt : Complex.arg (w n) < 0 := lt_of_not_ge h
        exact ⟨by linarith [hmem.1], by linarith⟩)

@[simp, grind =]
theorem coeff_ofUnitComplex {N : ℕ} (w : Fin N → ℂ) (hw : ∀ n : Fin N, ‖w n‖ = 1) (n : Fin N) :
    (ofUnitComplex w hw).coeff n = w n := by
  rw [ofUnitComplex, coeff_ofPhase]
  exact exp_principalAngle (w n) (hw n)

@[simp, grind =]
theorem vec_ofUnitComplex {N : ℕ} (w : Fin N → ℂ) (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    (ofUnitComplex w hw).vec = w := by
  ext n
  exact coeff_ofUnitComplex w hw n

end IRSReflection

/-! ### System Channel Model and Cascaded Channel Algebra -/

/-- Complex baseband channels in an anchor-assisted IRS-aided multiuser communication system with
`M` BS antennas, `N` IRS elements, `K` single-antenna users, and two single-antenna anchors
`A1` and `A2`. -/
@[ext]
structure AnchorIRSChannels (M N K : ℕ) where
  /-- Common BS-to-IRS channel matrix `H_bs ∈ ℂ^{M × N}`. -/
  bsToIRS : Matrix (Fin M) (Fin N) ℂ
  /-- Direct BS-to-user `k` channel vectors `h_{bu_k} ∈ ℂ^M`. -/
  bsToUser : Fin K → Fin M → ℂ
  /-- IRS-to-user `k` channel vectors `h_{su_k} ∈ ℂ^N`. -/
  irsToUser : Fin K → Fin N → ℂ
  /-- Direct BS-to-A1 channel vector `h_{ba_1} ∈ ℂ^M`. -/
  bsToA1 : Fin M → ℂ
  /-- Direct BS-to-A2 channel vector `h_{ba_2} ∈ ℂ^M`. -/
  bsToA2 : Fin M → ℂ
  /-- IRS-to-A1 channel vector `h_{sa_1} ∈ ℂ^N`. -/
  irsToA1 : Fin N → ℂ
  /-- IRS-to-A2 channel vector `h_{sa_2} ∈ ℂ^N`. -/
  irsToA2 : Fin N → ℂ
  /-- Direct A1-to-A2 scalar channel `h_{a_1 a_2} ∈ ℂ`. -/
  a1ToA2 : ℂ
  /-- Direct A2-to-user `k` scalar channels `h_{a_2 u_k} ∈ ℂ`. -/
  a2ToUser : Fin K → ℂ

namespace AnchorIRSChannels

variable {M N K : ℕ} (ch : AnchorIRSChannels M N K)

/-- Cascaded BS-IRS-user `k` channel matrix `H_{bsu_k} = H_{bs} diag(h_{su_k}) ∈ ℂ^{M × N}`. -/
@[expose] def cascadedBSIRSUser (k : Fin K) : Matrix (Fin M) (Fin N) ℂ :=
  ch.bsToIRS * Matrix.diagonal (ch.irsToUser k)

/-- Definitional unfolding of `cascadedBSIRSUser`. -/
theorem cascadedBSIRSUser_def (k : Fin K) :
    ch.cascadedBSIRSUser k = ch.bsToIRS * Matrix.diagonal (ch.irsToUser k) :=
  rfl

@[simp, grind =]
theorem cascadedBSIRSUser_apply (k : Fin K) (m : Fin M) (n : Fin N) :
    ch.cascadedBSIRSUser k m n = ch.bsToIRS m n * ch.irsToUser k n := by
  rw [cascadedBSIRSUser_def, Matrix.mul_diagonal]

/-- Cascaded BS-IRS-A1 channel matrix `H_{bsa_1} = H_{bs} diag(h_{sa_1}) ∈ ℂ^{M × N}`. -/
@[expose] def cascadedBSIRSA1 : Matrix (Fin M) (Fin N) ℂ :=
  ch.bsToIRS * Matrix.diagonal ch.irsToA1

/-- Definitional unfolding of `cascadedBSIRSA1`. -/
theorem cascadedBSIRSA1_def :
    ch.cascadedBSIRSA1 = ch.bsToIRS * Matrix.diagonal ch.irsToA1 :=
  rfl

@[simp, grind =]
theorem cascadedBSIRSA1_apply (m : Fin M) (n : Fin N) :
    ch.cascadedBSIRSA1 m n = ch.bsToIRS m n * ch.irsToA1 n := by
  rw [cascadedBSIRSA1_def, Matrix.mul_diagonal]

/-- Cascaded BS-IRS-A2 channel matrix `H_{bsa_2} = H_{bs} diag(h_{sa_2}) ∈ ℂ^{M × N}`. -/
@[expose] def cascadedBSIRSA2 : Matrix (Fin M) (Fin N) ℂ :=
  ch.bsToIRS * Matrix.diagonal ch.irsToA2

/-- Definitional unfolding of `cascadedBSIRSA2`. -/
theorem cascadedBSIRSA2_def :
    ch.cascadedBSIRSA2 = ch.bsToIRS * Matrix.diagonal ch.irsToA2 :=
  rfl

@[simp, grind =]
theorem cascadedBSIRSA2_apply (m : Fin M) (n : Fin N) :
    ch.cascadedBSIRSA2 m n = ch.bsToIRS m n * ch.irsToA2 n := by
  rw [cascadedBSIRSA2_def, Matrix.mul_diagonal]

/-- Cascaded A1-IRS-A2 channel row vector `h_{a_1 s a_2} = h_{sa_2}^T diag(h_{sa_1}) ∈ ℂ^{1 × N}`
represented as `Fin N → ℂ`. -/
@[expose] def cascadedA1IRSA2 : Fin N → ℂ :=
  fun n ↦ ch.irsToA2 n * ch.irsToA1 n

/-- Definitional unfolding of `cascadedA1IRSA2`. -/
theorem cascadedA1IRSA2_def :
    ch.cascadedA1IRSA2 = fun n ↦ ch.irsToA2 n * ch.irsToA1 n :=
  rfl

@[simp, grind =]
theorem cascadedA1IRSA2_apply (n : Fin N) :
    ch.cascadedA1IRSA2 n = ch.irsToA2 n * ch.irsToA1 n :=
  rfl

/-- Cascaded A2-IRS-user `k` channel row vector
`h_{a_2 s u_k} = h_{su_k}^T diag(h_{sa_2}) ∈ ℂ^{1 × N}` represented as `Fin N → ℂ`. -/
@[expose] def cascadedA2IRSUser (k : Fin K) : Fin N → ℂ :=
  fun n ↦ ch.irsToUser k n * ch.irsToA2 n

/-- Definitional unfolding of `cascadedA2IRSUser`. -/
theorem cascadedA2IRSUser_def (k : Fin K) :
    ch.cascadedA2IRSUser k = fun n ↦ ch.irsToUser k n * ch.irsToA2 n :=
  rfl

@[simp, grind =]
theorem cascadedA2IRSUser_apply (k : Fin K) (n : Fin N) :
    ch.cascadedA2IRSUser k n = ch.irsToUser k n * ch.irsToA2 n :=
  rfl

private lemma mulVec_diagonal_mulVec {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (v u : Fin N → ℂ) :
    A.mulVec ((Matrix.diagonal v).mulVec u) = (A * Matrix.diagonal u).mulVec v := by
  ext m
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma dotProduct_diagonal_mulVec {N : ℕ} (a v u : Fin N → ℂ) :
    dotProduct a ((Matrix.diagonal v).mulVec u) = dotProduct (fun n ↦ a n * u n) v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Fundamental cascaded channel factorization (Section II): for any IRS reflection vector `v` with
`Φ = diag(v)`, `H_{bs} Φ h_{su_k} = H_{bsu_k} v`. -/
theorem effectiveChannel_eq_cascaded_mulVec (v : Fin N → ℂ) (k : Fin K) :
    ch.bsToIRS.mulVec ((Matrix.diagonal v).mulVec (ch.irsToUser k)) =
      (ch.cascadedBSIRSUser k).mulVec v :=
  mulVec_diagonal_mulVec ch.bsToIRS v (ch.irsToUser k)

/-- Bundled-reflection specialization of `effectiveChannel_eq_cascaded_mulVec`. -/
theorem effectiveReflectionChannel_eq_cascaded_mulVec (v : IRSReflection N) (k : Fin K) :
    ch.bsToIRS.mulVec (v.matrix.mulVec (ch.irsToUser k)) =
      (ch.cascadedBSIRSUser k).mulVec v.vec := by
  rw [IRSReflection.matrix_def]
  exact ch.effectiveChannel_eq_cascaded_mulVec v.vec k

/-- When the IRS is turned off (`IRSReflection.off N`), the reflected BS-IRS-user link vanishes,
isolating the direct BS-user channel `h_{bu_k}`. -/
theorem effectiveChannel_off_eq_zero (k : Fin K) :
    ch.bsToIRS.mulVec ((IRSReflection.off N).matrix.mulVec (ch.irsToUser k)) = 0 := by
  simp [IRSReflection.matrix_off]

/-- TDD channel reciprocity for the A1-IRS-A2 link: `h_{a_1 s a_2} = h_{a_2 s a_1}`. -/
theorem cascadedA1IRSA2_comm (n : Fin N) :
    ch.cascadedA1IRSA2 n = ch.irsToA1 n * ch.irsToA2 n :=
  mul_comm _ _

/-- TDD channel reciprocity for the BS-IRS-A1 link: `H_{bsa_1}^T = diag(h_{sa_1}) H_{bs}^T`. -/
theorem cascadedBSIRSA1_transpose :
    Matrix.transpose ch.cascadedBSIRSA1 =
      Matrix.diagonal ch.irsToA1 * Matrix.transpose ch.bsToIRS := by
  rw [cascadedBSIRSA1_def, Matrix.transpose_mul, Matrix.diagonal_transpose]

/-- Algebraic identity underlying Scheme 1 Phase I:
`H_{bsa_1}(m, n) * H_{bsa_2}(m, n) = H_{bs}(m, n)^2 * h_{a_1 s a_2}(n)`. -/
theorem cascadedBSIRSA1_mul_cascadedBSIRSA2 (m : Fin M) (n : Fin N) :
    ch.cascadedBSIRSA1 m n * ch.cascadedBSIRSA2 m n =
      ch.bsToIRS m n ^ 2 * ch.cascadedA1IRSA2 n := by
  simp only [cascadedBSIRSA1_apply, cascadedBSIRSA2_apply, cascadedA1IRSA2_apply]
  ring

/-- Algebraic identity underlying Scheme 2 Phase II:
`H_{bsa_1}(m, n) * h_{a_2 s u_k}(n) = H_{bsu_k}(m, n) * h_{a_1 s a_2}(n)`. -/
theorem cascadedBSIRSA1_mul_cascadedA2IRSUser (k : Fin K) (m : Fin M) (n : Fin N) :
    ch.cascadedBSIRSA1 m n * ch.cascadedA2IRSUser k n =
      ch.cascadedBSIRSUser k m n * ch.cascadedA1IRSA2 n := by
  simp only [cascadedBSIRSA1_apply, cascadedA2IRSUser_apply, cascadedBSIRSUser_apply,
    cascadedA1IRSA2_apply]
  ring

/-- Effective BS-IRS-A1 channel identity: `H_{bs} Φ h_{sa_1} = H_{bsa_1} v`. -/
theorem effectiveBSIRSA1_eq_cascaded_mulVec (v : IRSReflection N) :
    ch.bsToIRS.mulVec (v.matrix.mulVec ch.irsToA1) = ch.cascadedBSIRSA1.mulVec v.vec :=
  mulVec_diagonal_mulVec ch.bsToIRS v.vec ch.irsToA1

/-- Effective BS-IRS-A2 channel identity: `H_{bs} Φ h_{sa_2} = H_{bsa_2} v`. -/
theorem effectiveBSIRSA2_eq_cascaded_mulVec (v : IRSReflection N) :
    ch.bsToIRS.mulVec (v.matrix.mulVec ch.irsToA2) = ch.cascadedBSIRSA2.mulVec v.vec :=
  mulVec_diagonal_mulVec ch.bsToIRS v.vec ch.irsToA2

/-- Effective A1-IRS-A2 channel identity: `h_{sa_2}^T Φ h_{sa_1} = h_{a_1 s a_2} ⬝ᵥ v`. -/
theorem effectiveA1IRSA2_eq_cascaded_dotProduct (v : IRSReflection N) :
    dotProduct ch.irsToA2 (v.matrix.mulVec ch.irsToA1) = dotProduct ch.cascadedA1IRSA2 v.vec :=
  dotProduct_diagonal_mulVec ch.irsToA2 v.vec ch.irsToA1

/-- Effective A2-IRS-user `k` channel identity: `h_{su_k}^T Φ h_{sa_2} = h_{a_2 s u_k} ⬝ᵥ v`. -/
theorem effectiveA2IRSUser_eq_cascaded_dotProduct (v : IRSReflection N) (k : Fin K) :
    dotProduct (ch.irsToUser k) (v.matrix.mulVec ch.irsToA2) =
      dotProduct (ch.cascadedA2IRSUser k) v.vec :=
  dotProduct_diagonal_mulVec (ch.irsToUser k) v.vec ch.irsToA2

end AnchorIRSChannels

end Papers.arxiv_2102_10886

