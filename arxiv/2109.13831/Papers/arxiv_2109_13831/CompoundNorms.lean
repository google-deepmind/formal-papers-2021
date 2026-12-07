module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.LogMajorization
public import Papers.arxiv_2109_13831.TProduct
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm

import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# T-Product Courant–Fischer Theorem, Compound Operators, Unitarily Invariant Tensor Norms, and
# Multivariate Gauge Inequalities

This module develops the variational, functional-analytic, and exterior-power machinery for
third-order T-product tensors in Sections 2.1–2.2 and Section 4.2 of *T-product Tensor Expander
Chernoff Bound* (`arXiv:2109.13831v1`):

1. **Frequency-domain Courant–Fischer theorem (Theorem 4)**: identifies the min–max and max–min
   variational characterizations of the frequency-threshold eigenvalue
   `tCourantVal hC k = inf_i freqEigenvalues hC i (k i)` via frequency-block subspaces
   `S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m))`.
2. **Tensor functional calculus, unitarily invariant norms, and Lemma 2**: closes
   `Matrix.IsBlockCirculant` under `cfc`, `CFC.rpow`, `CFC.abs`, `NormedSpace.exp`, and inversion,
   defines `tCfc`, `tAbs`, `tRpow`, `tLog`, `tExp`, `tInv`, `tCpow`, `tUnitarilyInvariantNorm`,
   `tKyFanNorm`, `tOpNorm`, and `tSchattenNorm`, and proves the multivariate Hölder inequality for
   symmetric gauge functions (`gauge_prod_rpow_le`).
3. **Compound tensors (Lemma 3)**: constructs the $k$-th exterior compound operator
   `tCompound k C := Matrix.compoundMatrix k (bcircFlat C)` and establishes all seven algebraic,
   analytic, spectral, and operator-norm identities (`tCompound_tTranspose`, `tCompound_tMul`,
   `continuous_tCompound`, `IsTPSD.tCompound_tRpow`, `tCompound_tAbs`,
   `IsTPD.tCompound_tCpow`, and `tCompound_l2_opNorm`).
4. **Ky Fan sum inequality for sums of tensors (Lemma 10)**: proves
   `‖|∑ i, C i|^s‖_{(k)} ≤ N^{s-1} ∑ i, ‖|C i|^s‖_{(k)}` for `s ≥ 1` and arbitrary tensors.

## Main declarations

- `Papers.arxiv_2109_13831.freqMatrix`, `freqEigenvalues`, `tCourantVal`,
  `courantFischer_max_min`, `courantFischer_min_max`.
- `Papers.arxiv_2109_13831.tCfc`, `tAbs`, `tRpow`, `tLog`, `tExp`, `tInv`, `tCpow`,
  `tUnitarilyInvariantNorm`, `tKyFanNorm`, `tOpNorm`, `tSchattenNorm`, `gauge_prod_rpow_le`.
- `Papers.arxiv_2109_13831.bcircFlat`, `tCompound`, `tCompound_tTranspose`, `tCompound_tMul`,
  `continuous_tCompound`, `IsTPSD.tCompound_tRpow`, `tCompound_tAbs`, `IsTPD.tCompound_tCpow`,
  `tCompound_l2_opNorm`.
- `Papers.arxiv_2109_13831.tKyFanNorm_sum_rpow_le`.

## Source correspondence

- `TProd_Major_Expander_v2.tex` (`arXiv:2109.13831v1`, Sections 2.1–2.2 and 4.2):
  - Eq. (450)–(475), Theorem 4:
    `tCourantVal`, `exists_freqIndex_eq_tCourantVal`, `exists_tEigenvalues_eq_tCourantVal`,
    `courantFischer_max_min`, `courantFischer_min_max`.
  - Eq. (528)–(545): `tUnitarilyInvariantNorm`, `tKyFanNorm`, `tOpNorm`, `tSchattenNorm`.
  - Eq. (551), Lemma 2:
    `gauge_prod_rpow_le`.
  - Eq. (606)–(633), Lemma 3:
    `tCompound`, items (1)–(7).
  - Eq. (1723), Lemma 10:
    `tKyFanNorm_sum_rpow_le`.

## Formalization Notes

- Theorem 4: Eq. (450) and Eq. (459)/(475) formulate the
  variational subspaces $\mathcal{S}, \mathcal{T}$ as real subspaces of $\mathbb{R}^{m \times 1
  \times p}$ with arbitrary independent frequency-mode dimensions $k_i + 1$ (resp. $m - k_i - 1$).
  For real tensors, the discrete Fourier transform forces conjugate symmetry $\hat{x}_{-i} =
  \overline{\hat{x}_i}$, which couples the mode dimensions at $i$ and $-i$. Formalizing
  `courantFischer_max_min` and `courantFischer_min_max` over complex frequency-mode subspaces
  `S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m))` (equivalently subspaces of
  `Tensor3 m 1 p ℂ`) preserves independent mode dimensions. Additionally, Eq. (450) prints
  `1 ≤ i ≤ m` instead of `1 ≤ i ≤ p`, and Eq. (475) prints `n - k_i` instead of `m - k_i`.
- Eq. (544): consistent with the `bcircTrace` vs `tTrace` convention noted in `TProduct.lean`, the
  Schatten `s`-norm `‖H‖_s = (bcircTrace (tRpow (tAbs H) s)) ^ (1 / s) = Matrix.schattenNorm s
  (bcirc H)` uses the block-circulant trace so that `s = 1` matches `tKyFanNorm (p * m) H`.
- Lemma 3: the `k`-th exterior power of an
  `(m * p)`-dimensional space has dimension `Nat.choose (p * m) k` (modeled directly by
  `Matrix.compoundMatrix k (bcircFlat C)` rather than a third-order tensor of fixed third
  dimension `p`), and item (6) holds for all `z : ℂ` (printed as `\mathbb{E}`).
- Lemma 10: uses `N` summands instead
  of `m` (avoiding collision with tensor size `m`); the Hermitian hypothesis is unneeded.
-/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

/-! ### 1. Frequency-Domain Courant–Fischer Theorem (Theorem 4) -/

section CourantFischer

/-- The `i`-th DFT frequency block matrix `(F_p ⊗ I_m) bcirc(C) (F_pᴴ ⊗ I_m)` for `C`. -/
def freqMatrix {m n p : ℕ} (C : Tensor3 m n p ℝ) (i : Fin p) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.blockCirculantFreq (tToComplex C) i
theorem freqMatrix_def {m n p : ℕ} (C : Tensor3 m n p ℝ) (i : Fin p) :
    freqMatrix C i = Matrix.blockCirculantFreq (tToComplex C) i := rfl
/-- Each DFT frequency block of a real T-symmetric tensor is Hermitian. -/
theorem isHermitian_freqMatrix {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) (i : Fin p) : (Matrix.blockCirculantFreq (tToComplex C) i).IsHermitian :=
  (isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq C).1.mp hC i
/-- Decreasingly sorted eigenvalues of the `i`-th DFT frequency block of a T-symmetric tensor. -/
def freqEigenvalues {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTSymm C) (i : Fin p) :
    Fin m → ℝ :=
  fun j ↦ (isHermitian_freqMatrix hC i).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)
theorem freqEigenvalues_antitone {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) (i : Fin p) : Antitone (freqEigenvalues hC i) := fun _ _ h ↦
  (isHermitian_freqMatrix hC i).eigenvalues₀_antitone h
/-- The Courant–Fischer threshold eigenvalue `λ_{\tilde{k}} = min_i λ_{i, k_i}` (Eq. 450). -/
def tCourantVal {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTSymm C)
    (k : Fin p → Fin m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ freqEigenvalues hC i (k i))
theorem tCourantVal_le {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTSymm C)
    (k : Fin p → Fin m) (i : Fin p) : tCourantVal hC k ≤ freqEigenvalues hC i (k i) :=
  Finset.inf'_le _ (Finset.mem_univ i)
/-- Some frequency index `i_tilde : Fin p` attains `tCourantVal hC k`. -/
theorem exists_freqIndex_eq_tCourantVal {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) (k : Fin p → Fin m) :
    ∃ i_tilde : Fin p, tCourantVal hC k = freqEigenvalues hC i_tilde (k i_tilde) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ freqEigenvalues hC i (k i)); exact ⟨i, hi⟩

/-- `tCourantVal hC k` is an actual T-eigenvalue of `C`. -/
theorem exists_tEigenvalues_eq_tCourantVal {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) (k : Fin p → Fin m) :
    ∃ k_tilde : Fin (Fintype.card (Fin p × Fin m)),
      tEigenvalues hC k_tilde = tCourantVal hC k := by
  obtain ⟨i_tilde, hi_tilde⟩ := exists_freqIndex_eq_tCourantVal hC k
  set lam := tCourantVal hC k
  have hFi := isHermitian_freqMatrix hC i_tilde
  have hlam_spec : lam ∈ spectrum ℝ (Matrix.blockCirculantFreq (tToComplex C) i_tilde) := by
    rw [hFi.spectrum_real_eq_range_eigenvalues]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    refine ⟨e (Fin.cast (Fintype.card_fin m).symm (k i_tilde)), ?_⟩
    rw [hi_tilde, freqEigenvalues]; exact hFi.eigenvalues_apply_equivOfCardEq _
  have hdet0_freq : ((lam : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
      Matrix.blockCirculantFreq (tToComplex C) i_tilde).det = 0 := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hlam_spec
    simpa [Algebra.algebraMap_eq_smul_one] using hlam_spec
  let D : Tensor3 m m p ℝ := lam • tOne m p ℝ - C
  have hfreq_D : Matrix.blockCirculantFreq (tToComplex D) i_tilde =
      (lam : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        Matrix.blockCirculantFreq (tToComplex C) i_tilde := by
    ext a b
    simp only [D, Matrix.blockCirculantFreq_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, tMap_apply, Pi.sub_apply, Pi.smul_apply,
      tOne_def, Pi.single_apply, Complex.ofReal_sub, Complex.ofReal_mul, mul_sub,
      Finset.sum_sub_distrib]
    congr 1; rw [Finset.sum_eq_single (0 : Fin p)]
    · by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    · intro d _ hd; simp [hd]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hdet_D : tDet D = 0 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_zero, tDet_eq_prod_freq_eigenvalues D]
    exact Finset.prod_eq_zero (Finset.mem_univ i_tilde) (by rw [hfreq_D, hdet0_freq])
  have hlam_bcirc : lam ∈ spectrum ℝ (bcirc C) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    simpa [D, tDet_def, bcirc_sub, bcirc_smul, bcirc_tOne, Algebra.algebraMap_eq_smul_one]
      using hdet_D
  have hH : (bcirc C).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm C).mp hC)
  rw [hH.spectrum_real_eq_range_eigenvalues] at hlam_bcirc; obtain ⟨j, hj⟩ := hlam_bcirc
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
  refine ⟨e.symm j, ?_⟩; rw [tEigenvalues_apply]
  simpa [e, ← hH.eigenvalues_apply_equivOfCardEq] using hj

/-- The `i`-th DFT frequency slice of `X : Tensor3 m 1 p ℂ` in `EuclideanSpace ℂ (Fin m)`. -/
def freqVec {m p : ℕ} (X : Tensor3 m 1 p ℂ) (i : Fin p) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun a : Fin m ↦ (dftKron p m *ᵥ fun q : Fin p × Fin m ↦ X q.1 q.2 0) (i, a)

theorem freqVec_apply {m p : ℕ} (X : Tensor3 m 1 p ℂ) (i : Fin p) (a : Fin m) :
    freqVec X i a = (dftKron p m *ᵥ fun q : Fin p × Fin m ↦ X q.1 q.2 0) (i, a) := rfl

/-- Inverse DFT reconstructing `Tensor3 m 1 p ℂ` from frequency vectors
`x : Fin p → EuclideanSpace ℂ (Fin m)`. -/
def invFreqVec {m p : ℕ} (x : Fin p → EuclideanSpace ℂ (Fin m)) : Tensor3 m 1 p ℂ :=
  fun d ↦ Matrix.of fun a _ ↦ ((dftKron p m)ᴴ *ᵥ fun q : Fin p × Fin m ↦ x q.1 q.2) (d, a)

theorem freqVec_invFreqVec {m p : ℕ} [NeZero p] (x : Fin p → EuclideanSpace ℂ (Fin m))
    (i : Fin p) : freqVec (invFreqVec x) i = x i := by
  have hU : dftKron p m * (dftKron p m)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self ⟨dftKron p m, dftKron_mem_unitaryGroup p m⟩
  apply WithLp.ofLp_injective 2; ext a
  have hfun : (fun q : Fin p × Fin m ↦ (invFreqVec x) q.1 q.2 0) =
      (dftKron p m)ᴴ *ᵥ fun q : Fin p × Fin m ↦ x q.1 q.2 := by ext ⟨d, b⟩; rfl
  simp only [freqVec, WithLp.ofLp_toLp, hfun, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

theorem invFreqVec_freqVec {m p : ℕ} [NeZero p] (X : Tensor3 m 1 p ℂ) :
    invFreqVec (freqVec X) = X := by
  have hU : (dftKron p m)ᴴ * dftKron p m = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (dftKron_mem_unitaryGroup p m)
  ext d a j; fin_cases j
  have hfun : (fun q : Fin p × Fin m ↦ freqVec X q.1 q.2) =
      dftKron p m *ᵥ fun q : Fin p × Fin m ↦ X q.1 q.2 0 := by ext ⟨i, b⟩; rfl
  simp [invFreqVec, Matrix.of_apply, hfun, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

theorem freqVec_ne_zero_iff {m p : ℕ} [NeZero p] (X : Tensor3 m 1 p ℂ) :
    X ≠ 0 ↔ ∃ i : Fin p, freqVec X i ≠ 0 := by
  refine ⟨fun hX ↦ ?_, fun ⟨i, hi⟩ h0 ↦ hi ?_⟩
  · by_contra h0; push Not at h0; apply hX; rw [← invFreqVec_freqVec X]; ext d a j; fin_cases j
    have hz : (fun q : Fin p × Fin m ↦ freqVec X q.1 q.2) = 0 := by ext ⟨k, b⟩; simp [h0 k]
    simp [invFreqVec, hz]
  · subst h0; apply WithLp.ofLp_injective 2; ext a; simp [freqVec, Matrix.mulVec]

private lemma tInner_self_eq_sum_norm_sq_complex {m p : ℕ} [NeZero p] (X : Tensor3 m 1 p ℂ) :
    tInner X X = ∑ i : Fin p, ((‖freqVec X i‖ ^ 2 : ℝ) : ℂ) := by
  let vecX : Fin p × Fin m → ℂ := fun q ↦ X q.1 q.2 0
  let y : Fin p × Fin m → ℂ := dftKron p m *ᵥ vecX
  have hU : (dftKron p m)ᴴ * dftKron p m = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (dftKron_mem_unitaryGroup p m)
  have hpars : star vecX ⬝ᵥ vecX = star y ⬝ᵥ y := by
    calc star vecX ⬝ᵥ vecX
        = star vecX ⬝ᵥ (((dftKron p m)ᴴ * dftKron p m) *ᵥ vecX) := by rw [hU, Matrix.one_mulVec]
      _ = (star vecX ᵥ* (dftKron p m)ᴴ) ⬝ᵥ y := by
            rw [← Matrix.mulVec_mulVec]; exact Matrix.dotProduct_mulVec _ _ _
      _ = star y ⬝ᵥ y := by rw [← Matrix.star_mulVec]
  calc tInner X X = star vecX ⬝ᵥ vecX := by
        simp [tInner_def, dotProduct, Fintype.sum_prod_type, vecX]
    _ = star y ⬝ᵥ y := hpars
    _ = ∑ i : Fin p, ⟪freqVec X i, freqVec X i⟫_ℂ := by
        simp only [dotProduct, Fintype.sum_prod_type, y, freqVec]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ by
            rw [RCLike.inner_apply']; rfl
    _ = ∑ i : Fin p, ((‖freqVec X i‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [inner_self_eq_norm_sq_to_K]; simp

theorem tInner_self_re_eq_sum_norm_sq {m p : ℕ} [NeZero p] (X : Tensor3 m 1 p ℂ) :
    (tInner X X).re = ∑ i : Fin p, ‖freqVec X i‖ ^ 2 := by
  rw [tInner_self_eq_sum_norm_sq_complex, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

theorem tInner_self_re_pos_of_ne_zero {m p : ℕ} [NeZero p] {X : Tensor3 m 1 p ℂ} (hX : X ≠ 0) :
    0 < (tInner X X).re := by
  obtain ⟨i, hi⟩ := (freqVec_ne_zero_iff X).mp hX; rw [tInner_self_re_eq_sum_norm_sq]
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

theorem tInner_tMul_self_re_eq_sum_re_inner_freq {m p : ℕ} [NeZero p]
    (C : Tensor3 m m p ℝ) (X : Tensor3 m 1 p ℂ) :
    (tInner X (tToComplex C ⋆ₜ X)).re =
      ∑ i : Fin p, RCLike.re ⟪freqVec X i,
        (Matrix.blockCirculantFreq (tToComplex C) i).toEuclideanLin (freqVec X i)⟫_ℂ := by
  let vecX : Fin p × Fin m → ℂ := fun q ↦ X q.1 q.2 0
  let y : Fin p × Fin m → ℂ := dftKron p m *ᵥ vecX
  have hU : (dftKron p m)ᴴ * dftKron p m = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (dftKron_mem_unitaryGroup p m)
  have hback : bcirc (tToComplex C) =
      (dftKron p m)ᴴ * Matrix.blockDiagRect (Matrix.blockCirculantFreq (tToComplex C)) *
        dftKron p m := by
    calc bcirc (tToComplex C)
        = (dftKron p m)ᴴ * dftKron p m * bcirc (tToComplex C) *
            ((dftKron p m)ᴴ * dftKron p m) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = (dftKron p m)ᴴ * (dftKron p m * bcirc (tToComplex C) * (dftKron p m)ᴴ) *
            dftKron p m := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [dftKron_mul_bcirc_mul_conjTranspose]
  have hinner : tInner X (tToComplex C ⋆ₜ X) = ∑ i : Fin p, ⟪freqVec X i,
      (Matrix.blockCirculantFreq (tToComplex C) i).toEuclideanLin (freqVec X i)⟫_ℂ := by
    have hdot : tInner X (tToComplex C ⋆ₜ X) = star vecX ⬝ᵥ (bcirc (tToComplex C) *ᵥ vecX) := by
      simp [tInner_def, tMul_def, fold_apply, Matrix.mul_apply, unfold_apply,
        bcirc_apply, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, vecX]
    rw [hdot, hback, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.inner_apply', Matrix.blockDiagRect_mulVec]; rfl
  rw [hinner, Complex.re_sum]; rfl

private lemma abs_tInner_tMul_self_re_le_opNorm {m p : ℕ}
    (C : Tensor3 m m p ℝ) (X : Tensor3 m 1 p ℂ) :
    |(tInner X (tToComplex C ⋆ₜ X)).re| ≤ ‖bcirc (tToComplex C)‖ * (tInner X X).re := by
  let v : EuclideanSpace ℂ (Fin p × Fin m) := WithLp.toLp 2 fun q ↦ X q.1 q.2 0
  have hnorm_sq : ‖v‖ ^ 2 = (tInner X X).re := by
    have hv : ⟪v, v⟫_ℂ = tInner X X := by
      simp only [PiLp.inner_apply, RCLike.inner_apply', tInner_def, Fin.sum_univ_one,
        Fintype.sum_prod_type, v]; rfl
    rw [inner_self_eq_norm_sq_to_K] at hv; simpa [← Complex.ofReal_pow] using congrArg Complex.re hv
  have hinner : tInner X (tToComplex C ⋆ₜ X) = ⟪v, (bcirc (tToComplex C)).toEuclideanLin v⟫_ℂ := by
    simp only [tInner_def, Fin.sum_univ_one, tMul_def, fold_apply, Matrix.mul_apply, unfold_apply,
      bcirc_apply, v, PiLp.inner_apply, RCLike.inner_apply', toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, RCLike.star_def]
  have hop := (norm_inner_le_norm (𝕜 := ℂ) v ((bcirc (tToComplex C)).toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (n := Fin p × Fin m) (𝕜 := ℂ)
      (bcirc (tToComplex C))).le_opNorm v) (norm_nonneg v))
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hop
  calc |(tInner X (tToComplex C ⋆ₜ X)).re|
      ≤ ‖⟪v, (bcirc (tToComplex C)).toEuclideanLin v⟫_ℂ‖ := by
        rw [hinner]; exact Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * (‖bcirc (tToComplex C)‖ * ‖v‖) := by simpa [Matrix.toEuclideanCLM_apply] using hop
    _ = ‖bcirc (tToComplex C)‖ * (tInner X X).re := by rw [← hnorm_sq]; ring

private lemma exists_submodule_finrank_eq {m : ℕ} {d : ℕ} (hd : d ≤ m) :
    ∃ S : Submodule ℂ (EuclideanSpace ℂ (Fin m)), Module.finrank ℂ S = d := by
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  refine ⟨b.spanIndices (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < d), ?_⟩
  rw [b.finrank_spanIndices, Fin.card_filter_val_lt, min_eq_right hd]

private lemma abs_tRayleigh_le_opNorm {m p : ℕ} [NeZero p]
    (C : Tensor3 m m p ℝ) {X : Tensor3 m 1 p ℂ} (hX : X ≠ 0) :
    |(tInner X (tToComplex C ⋆ₜ X)).re / (tInner X X).re| ≤ ‖bcirc (tToComplex C)‖ := by
  have hpos := tInner_self_re_pos_of_ne_zero hX
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact abs_tInner_tMul_self_re_le_opNorm C X

private lemma exists_mem_freqSubspace {m p : ℕ} [NeZero p]
    {S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m))} {i₀ : Fin p}
    (hpos : 0 < Module.finrank ℂ (S i₀)) :
    Nonempty {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ S i} := by
  have hbot : S i₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let x : Fin p → EuclideanSpace ℂ (Fin m) := fun i ↦ if i = i₀ then v else 0
  refine ⟨⟨invFreqVec x, ?_, fun i ↦ ?_⟩⟩
  · rw [freqVec_ne_zero_iff]; exact ⟨i₀, by simpa [x, freqVec_invFreqVec] using hv0⟩
  · rw [freqVec_invFreqVec]; by_cases hi : i = i₀ <;> simp [x, hi, hvS]

private lemma singleFreq_invFreqVec_rayleigh {m p : ℕ} [NeZero p]
    (C : Tensor3 m m p ℝ) (i₀ : Fin p) {v : EuclideanSpace ℂ (Fin m)} (hvnorm : ‖v‖ = 1) :
    let x : Fin p → EuclideanSpace ℂ (Fin m) := fun i ↦ if i = i₀ then v else 0
    invFreqVec x ≠ 0 ∧
      (tInner (invFreqVec x) (tToComplex C ⋆ₜ invFreqVec x)).re /
          (tInner (invFreqVec x) (invFreqVec x)).re =
        RCLike.re ⟪(Matrix.blockCirculantFreq (tToComplex C) i₀).toEuclideanLin v, v⟫_ℂ := by
  intro x
  have hX0 : invFreqVec x ≠ 0 := by
    rw [freqVec_ne_zero_iff]
    exact ⟨i₀, by simpa [x, freqVec_invFreqVec] using norm_ne_zero_iff.mp (by rw [hvnorm]; simp)⟩
  have hden : (tInner (invFreqVec x) (invFreqVec x)).re = 1 := by
    rw [tInner_self_re_eq_sum_norm_sq, Finset.sum_eq_single i₀]
    · simp [x, freqVec_invFreqVec, hvnorm]
    · intro j _ hj; simp [x, freqVec_invFreqVec, hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hnum : (tInner (invFreqVec x) (tToComplex C ⋆ₜ invFreqVec x)).re =
      RCLike.re ⟪(Matrix.blockCirculantFreq (tToComplex C) i₀).toEuclideanLin v, v⟫_ℂ := by
    rw [tInner_tMul_self_re_eq_sum_re_inner_freq, Finset.sum_eq_single i₀]
    · simp only [x, ↓reduceIte, freqVec_invFreqVec]
      change (⟪v, (Matrix.blockCirculantFreq (tToComplex C) i₀).toEuclideanLin v⟫_ℂ).re =
        (⟪(Matrix.blockCirculantFreq (tToComplex C) i₀).toEuclideanLin v, v⟫_ℂ).re
      rw [← Complex.conj_re, inner_conj_symm]
    · intro j _ hj; simp [x, freqVec_invFreqVec, hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  exact ⟨hX0, by rw [hden, div_one, hnum]⟩

/-- Max-min Courant–Fischer variational characterization for T-product tensors:
for a real T-symmetric tensor `C` (`[NeZero p]`) and frequency-block indices
`k : Fin p → Fin m`, `tCourantVal hC k` equals the max–min of the Rayleigh quotient over tuples
`S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m))` of mode dimensions `(k i : ℕ) + 1`. -/
theorem courantFischer_max_min {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) (k : Fin p → Fin m) :
    tCourantVal hC k =
      ⨆ S : {S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
          ∀ i, Module.finrank ℂ (S i) = (k i : ℕ) + 1},
        ⨅ X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ S.1 i},
          (tInner X.1 (tToComplex C ⋆ₜ X.1)).re / (tInner X.1 X.1).re := by
  set lam := tCourantVal hC k
  let T : Fin p → (EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) :=
    fun i ↦ (Matrix.blockCirculantFreq (tToComplex C) i).toEuclideanLin
  have hT : ∀ i, (T i).IsSymmetric :=
    fun i ↦ isSymmetric_toEuclideanLin_iff.mpr (isHermitian_freqMatrix hC i)
  let R : Tensor3 m 1 p ℂ → ℝ := fun X ↦ (tInner X (tToComplex C ⋆ₜ X)).re / (tInner X X).re
  have hne_X : ∀ S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)),
      (∀ i, Module.finrank ℂ (S i) = (k i : ℕ) + 1) →
      Nonempty {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ S i} := fun S hS ↦
    exists_mem_freqSubspace (by rw [hS 0]; exact Nat.succ_pos _)
  have hS_ne : Nonempty {S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
      ∀ i, Module.finrank ℂ (S i) = (k i : ℕ) + 1} := by
    choose S hS using fun i ↦ exists_submodule_finrank_eq (m := m) (d := (k i : ℕ) + 1) (k i).isLt
    exact ⟨⟨S, hS⟩⟩
  have hb_sub : ∀ S : {S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
      ∀ i, Module.finrank ℂ (S i) = (k i : ℕ) + 1},
      BddBelow (Set.range fun X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ S.1 i} ↦
        R X.1) := fun _ ↦
    ⟨-‖bcirc (tToComplex C)‖, fun _ ⟨X, hX⟩ ↦ hX ▸ (abs_le.mp (abs_tRayleigh_le_opNorm C X.2.1)).1⟩
  have hb_sup : BddAbove (Set.range fun S : {S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
      ∀ i, Module.finrank ℂ (S i) = (k i : ℕ) + 1} ↦
      ⨅ X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ S.1 i}, R X.1) := by
    refine ⟨‖bcirc (tToComplex C)‖, ?_⟩; rintro _ ⟨S, rfl⟩
    obtain ⟨X0⟩ := hne_X S.1 S.2
    exact (ciInf_le (hb_sub S) X0).trans (abs_le.mp (abs_tRayleigh_le_opNorm C X0.2.1)).2
  refine le_antisymm ?_ ?_
  · let b := fun i ↦ (hT i).eigenvectorBasis finrank_euclideanSpace
    let S0 : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) := fun i ↦
      (b i).spanIndices (Iic (Fin.cast (Fintype.card_fin m).symm (k i)))
    have hS0_dim : ∀ i, Module.finrank ℂ (S0 i) = (k i : ℕ) + 1 := fun i ↦ by
      rw [(b i).finrank_spanIndices, Fin.card_Iic]; simp
    have hle_iInf : lam ≤
        ⨅ X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ S0 i}, R X.1 := by
      have := hne_X S0 hS0_dim; refine le_ciInf fun X ↦ ?_
      have hpos := tInner_self_re_pos_of_ne_zero X.2.1
      rw [show R X.1 = (tInner X.1 (tToComplex C ⋆ₜ X.1)).re / (tInner X.1 X.1).re from rfl,
        le_div_iff₀ hpos, tInner_self_re_eq_sum_norm_sq, tInner_tMul_self_re_eq_sum_re_inner_freq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hge := (hT i).le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
        (s := Iic (Fin.cast (Fintype.card_fin m).symm (k i)))
        (c := freqEigenvalues hC i (k i))
        (fun j hj ↦ (isHermitian_freqMatrix hC i).eigenvalues₀_antitone (Finset.mem_Iic.mp hj))
        (X.2.2 i)
      have hsym : (⟪T i (freqVec X.1 i), freqVec X.1 i⟫_ℂ).re =
          (⟪freqVec X.1 i, T i (freqVec X.1 i)⟫_ℂ).re := by rw [← Complex.conj_re, inner_conj_symm]
      exact (mul_le_mul_of_nonneg_right (tCourantVal_le hC k i) (sq_nonneg _)).trans
        (hge.trans_eq hsym)
    exact hle_iInf.trans (le_ciSup hb_sup ⟨S0, hS0_dim⟩)
  · refine ciSup_le fun S ↦ ?_
    obtain ⟨i_tilde, hi_tilde⟩ := exists_freqIndex_eq_tCourantVal hC k
    obtain ⟨v, hvS, hvnorm, hv_le⟩ :=
      (hT i_tilde).exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin m).symm (k i_tilde)) (S.1 i_tilde) (by rw [S.2 i_tilde]; simp)
    let x : Fin p → EuclideanSpace ℂ (Fin m) := fun i ↦ if i = i_tilde then v else 0
    have ⟨hX0, hRay⟩ := singleFreq_invFreqVec_rayleigh C i_tilde hvnorm
    have hXS : ∀ i, freqVec (invFreqVec x) i ∈ S.1 i := fun i ↦ by
      rw [freqVec_invFreqVec]; by_cases hi : i = i_tilde <;> simp [x, hi, hvS]
    have hR_le : R (invFreqVec x) ≤ lam := by
      change (tInner (invFreqVec x) (tToComplex C ⋆ₜ invFreqVec x)).re /
          (tInner (invFreqVec x) (invFreqVec x)).re ≤ tCourantVal hC k
      rw [hRay, hi_tilde]; exact hv_le
    exact (ciInf_le (hb_sub S) ⟨invFreqVec x, hX0, hXS⟩).trans hR_le

/-- Min-max Courant–Fischer variational characterization for T-product tensors:
for a real T-symmetric tensor `C` (`[NeZero p]`), `k : Fin p → Fin m`, any
`i_tilde : Fin p` attaining `tCourantVal hC k = freqEigenvalues hC i_tilde (k i_tilde)`, and the
block threshold gap condition, `tCourantVal hC k` equals the min–max of the Rayleigh quotient over
tuples `T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m))` of mode dimensions `m - k_i` at
`i = i_tilde` and `m - k_i - 1` at `i ≠ i_tilde`. -/
theorem courantFischer_min_max {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) (k : Fin p → Fin m) (i_tilde : Fin p)
    (hi_tilde : tCourantVal hC k = freqEigenvalues hC i_tilde (k i_tilde))
    (hgap : ∀ (i : Fin p) (hk : (k i : ℕ) + 1 < m),
      freqEigenvalues hC i ⟨(k i : ℕ) + 1, hk⟩ ≤ tCourantVal hC k) :
    tCourantVal hC k =
      ⨅ T : {T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
          ∀ i, Module.finrank ℂ (T i) = if i = i_tilde then m - (k i : ℕ) else m - (k i : ℕ) - 1},
        ⨆ X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ T.1 i},
          (tInner X.1 (tToComplex C ⋆ₜ X.1)).re / (tInner X.1 X.1).re := by
  set lam := tCourantVal hC k
  let Top : Fin p → (EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) :=
    fun i ↦ (Matrix.blockCirculantFreq (tToComplex C) i).toEuclideanLin
  have hTop : ∀ i, (Top i).IsSymmetric :=
    fun i ↦ isSymmetric_toEuclideanLin_iff.mpr (isHermitian_freqMatrix hC i)
  let R : Tensor3 m 1 p ℂ → ℝ := fun X ↦ (tInner X (tToComplex C ⋆ₜ X)).re / (tInner X X).re
  have hne_X : ∀ T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)),
      (∀ i, Module.finrank ℂ (T i) =
        if i = i_tilde then m - (k i : ℕ) else m - (k i : ℕ) - 1) →
      Nonempty {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ T i} := fun T hT ↦
    exists_mem_freqSubspace (by
      rw [hT i_tilde, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      exact Nat.sub_pos_of_lt (k i_tilde).isLt)
  have hT_ne : Nonempty {T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
      ∀ i, Module.finrank ℂ (T i) =
        if i = i_tilde then m - (k i : ℕ) else m - (k i : ℕ) - 1} := by
    choose T hT using fun i ↦ exists_submodule_finrank_eq (m := m)
      (d := if i = i_tilde then m - (k i : ℕ) else m - (k i : ℕ) - 1) (by split_ifs <;> omega)
    exact ⟨⟨T, hT⟩⟩
  have hb_sup : ∀ T : {T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
      ∀ i, Module.finrank ℂ (T i) =
        if i = i_tilde then m - (k i : ℕ) else m - (k i : ℕ) - 1},
      BddAbove (Set.range fun X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ T.1 i} ↦
        R X.1) := fun _ ↦
    ⟨‖bcirc (tToComplex C)‖, fun _ ⟨X, hX⟩ ↦ hX ▸ (abs_le.mp (abs_tRayleigh_le_opNorm C X.2.1)).2⟩
  have hb_inf : BddBelow (Set.range fun T : {T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
      ∀ i, Module.finrank ℂ (T i) =
        if i = i_tilde then m - (k i : ℕ) else m - (k i : ℕ) - 1} ↦
      ⨆ X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ T.1 i}, R X.1) := by
    refine ⟨-‖bcirc (tToComplex C)‖, ?_⟩; rintro _ ⟨T, rfl⟩
    obtain ⟨X0⟩ := hne_X T.1 T.2
    exact (abs_le.mp (abs_tRayleigh_le_opNorm C X0.2.1)).1.trans (le_ciSup (hb_sup T) X0)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun T ↦ ?_
    have hdim : Module.finrank ℂ (T.1 i_tilde) = m - (k i_tilde : ℕ) := by rw [T.2 i_tilde]; simp
    let bi := (hTop i_tilde).eigenvectorBasis finrank_euclideanSpace
    let Vi := bi.spanIndices ↑(Iic (Fin.cast (Fintype.card_fin m).symm (k i_tilde)))
    have hVi_dim : Module.finrank ℂ Vi = (k i_tilde : ℕ) + 1 := by
      rw [bi.finrank_spanIndices, Fin.card_Iic]; simp
    have hinf : Vi ⊓ T.1 i_tilde ≠ ⊥ := by
      refine Submodule.inf_ne_bot_of_finrank_lt (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin m)) ?_
      rw [hVi_dim, hdim, finrank_euclideanSpace, Fintype.card_fin]
      have hk := (k i_tilde).isLt; omega
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    obtain ⟨hzV, hzT⟩ := Submodule.mem_inf.mp hz
    let v : EuclideanSpace ℂ (Fin m) := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hvnorm : ‖v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    have hv_ge : lam ≤ RCLike.re ⟪Top i_tilde v, v⟫_ℂ := by
      have heig_lam : (hTop i_tilde).eigenvalues finrank_euclideanSpace
          (Fin.cast (Fintype.card_fin m).symm (k i_tilde)) = lam := by rw [hi_tilde]; rfl
      have hge := (hTop i_tilde).le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
        (s := ↑(Iic (Fin.cast (Fintype.card_fin m).symm (k i_tilde)))) (c := lam)
        (fun j hj ↦ by
          rw [← heig_lam]
          exact (hTop i_tilde).eigenvalues_antitone finrank_euclideanSpace (by simpa using hj))
        (Vi.smul_mem ((‖z‖⁻¹ : ℝ) : ℂ) hzV)
      rwa [hvnorm, one_pow, mul_one] at hge
    let x : Fin p → EuclideanSpace ℂ (Fin m) := fun i ↦ if i = i_tilde then v else 0
    have ⟨hX0, hRay⟩ := singleFreq_invFreqVec_rayleigh C i_tilde hvnorm
    have hvT : v ∈ T.1 i_tilde := (T.1 i_tilde).smul_mem _ hzT
    have hXT : ∀ i, freqVec (invFreqVec x) i ∈ T.1 i := fun i ↦ by
      rw [freqVec_invFreqVec]; by_cases hi : i = i_tilde
      · subst hi; simpa [x] using hvT
      · simp [x, hi]
    have hle_R : lam ≤ R (invFreqVec x) := by
      change tCourantVal hC k ≤ (tInner (invFreqVec x) (tToComplex C ⋆ₜ invFreqVec x)).re /
        (tInner (invFreqVec x) (invFreqVec x)).re
      rw [hRay]; exact hv_ge
    exact hle_R.trans (le_ciSup (hb_sup T) ⟨invFreqVec x, hX0, hXT⟩)
  · let b := fun i ↦ (hTop i).eigenvectorBasis finrank_euclideanSpace
    let idxSet : Fin p → Finset (Fin (Fintype.card (Fin m))) := fun i ↦
      if i = i_tilde then Ici (Fin.cast (Fintype.card_fin m).symm (k i))
      else Ioi (Fin.cast (Fintype.card_fin m).symm (k i))
    let T0 : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) := fun i ↦ (b i).spanIndices (idxSet i)
    have hT0_dim : ∀ i, Module.finrank ℂ (T0 i) =
        if i = i_tilde then m - (k i : ℕ) else m - (k i : ℕ) - 1 := fun i ↦ by
      rw [(b i).finrank_spanIndices]
      by_cases hi : i = i_tilde
      · simp only [idxSet, hi, ↓reduceIte, Fin.card_Ici, Fintype.card_fin, Fin.val_cast]
      · simp only [idxSet, hi, ↓reduceIte, Fin.card_Ioi, Fintype.card_fin, Fin.val_cast]; omega
    have hsup_le :
        (⨆ X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ T0 i}, R X.1) ≤ lam := by
      have := hne_X T0 hT0_dim; refine ciSup_le fun X ↦ ?_
      have hpos := tInner_self_re_pos_of_ne_zero X.2.1
      rw [show R X.1 = (tInner X.1 (tToComplex C ⋆ₜ X.1)).re / (tInner X.1 X.1).re from rfl,
        div_le_iff₀ hpos, tInner_self_re_eq_sum_norm_sq, tInner_tMul_self_re_eq_sum_re_inner_freq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_freq := (hTop i).re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
        (s := ↑(idxSet i)) (c := lam) (fun j hj ↦ ?_) (X.2.2 i)
      · have hsym : (⟪Top i (freqVec X.1 i), freqVec X.1 i⟫_ℂ).re =
            (⟪freqVec X.1 i, Top i (freqVec X.1 i)⟫_ℂ).re := by
          rw [← Complex.conj_re, inner_conj_symm]
        exact hle_freq.trans_eq' (by simpa [Top] using hsym)
      · change (isHermitian_freqMatrix hC i).eigenvalues₀ j ≤ lam
        by_cases hi : i = i_tilde
        · subst hi; simp only [idxSet, ↓reduceIte, Finset.mem_coe, mem_Ici] at hj
          exact ((isHermitian_freqMatrix hC i).eigenvalues₀_antitone hj).trans_eq
            (by rw [hi_tilde]; rfl)
        · simp only [idxSet, hi, ↓reduceIte, Finset.mem_coe, mem_Ioi] at hj
          have hjlt : (k i : ℕ) < (j : ℕ) := by simpa [Fin.lt_def] using hj
          have hk1 : (k i : ℕ) + 1 < m := by
            have := j.isLt; simp only [Fintype.card_fin] at this; omega
          have hle1 : (isHermitian_freqMatrix hC i).eigenvalues₀ j ≤
              freqEigenvalues hC i ⟨(k i : ℕ) + 1, hk1⟩ := by
            simpa [freqEigenvalues] using (isHermitian_freqMatrix hC i).eigenvalues₀_antitone
              (Fin.le_def.mpr (by simp; omega))
          exact hle1.trans (hgap i hk1)
    exact (ciInf_le hb_inf ⟨T0, hT0_dim⟩).trans hsup_le

/-- Combined max-min and min-max Courant–Fischer theorem for T-product tensors. -/
theorem courantFischer_tProduct {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) (k : Fin p → Fin m) (i_tilde : Fin p)
    (hi_tilde : tCourantVal hC k = freqEigenvalues hC i_tilde (k i_tilde))
    (hgap : ∀ (i : Fin p) (hk : (k i : ℕ) + 1 < m),
      freqEigenvalues hC i ⟨(k i : ℕ) + 1, hk⟩ ≤ tCourantVal hC k) :
    tCourantVal hC k =
      (⨆ S : {S : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
          ∀ i, Module.finrank ℂ (S i) = (k i : ℕ) + 1},
        ⨅ X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ S.1 i},
          (tInner X.1 (tToComplex C ⋆ₜ X.1)).re / (tInner X.1 X.1).re) ∧
    tCourantVal hC k =
      ⨅ T : {T : Fin p → Submodule ℂ (EuclideanSpace ℂ (Fin m)) //
          ∀ i, Module.finrank ℂ (T i) = if i = i_tilde then m - (k i : ℕ) else m - (k i : ℕ) - 1},
        ⨆ X : {X : Tensor3 m 1 p ℂ // X ≠ 0 ∧ ∀ i, freqVec X i ∈ T.1 i},
          (tInner X.1 (tToComplex C ⋆ₜ X.1)).re / (tInner X.1 X.1).re :=
  ⟨courantFischer_max_min hC k, courantFischer_min_max hC k i_tilde hi_tilde hgap⟩

end CourantFischer

/-! ### 2. Tensor Functional Calculus, Unitarily Invariant Norms, and Lemma 2 -/

section TensorFunctionalCalculusAndNorms

section BlockCirculantClosure
private def shiftEquiv (p m : ℕ) [NeZero p] (k : Fin p) : Equiv.Perm (Fin p × Fin m) :=
  Equiv.prodCongr (Equiv.addRight k) (Equiv.refl (Fin m))
private def shiftPerm (p m : ℕ) [NeZero p] (k : Fin p) (R : Type*) [Zero R] [One R] :
    Matrix (Fin p × Fin m) (Fin p × Fin m) R := (shiftEquiv p m k).permMatrix R
private lemma isUnit_shiftPerm (p m : ℕ) [NeZero p] (k : Fin p) (R : Type*) [Semiring R] :
    IsUnit (shiftPerm p m k R) := by
  have hadd : ∀ k₁ k₂ : Fin p, shiftEquiv p m k₁ * shiftEquiv p m k₂ = shiftEquiv p m (k₁ + k₂) :=
    fun k₁ k₂ ↦ by
      ext ⟨i, a⟩
      · exact congrArg Fin.val (by simp [shiftEquiv, add_assoc, add_comm k₂ k₁])
      · simp [shiftEquiv]
  have h0 : shiftEquiv p m 0 = 1 := by ext ⟨i, a⟩ <;> simp [shiftEquiv]
  exact ⟨⟨shiftPerm p m k R, shiftPerm p m (-k) R,
    by rw [shiftPerm, shiftPerm, ← Matrix.permMatrix_mul, hadd, neg_add_cancel, h0,
      Matrix.permMatrix_one],
    by rw [shiftPerm, shiftPerm, ← Matrix.permMatrix_mul, hadd, add_neg_cancel, h0,
      Matrix.permMatrix_one]⟩, rfl⟩
private lemma shiftPerm_mul_apply {p m : ℕ} [NeZero p] {R : Type*} [Semiring R]
    (k : Fin p) (A : Matrix (Fin p × Fin m) (Fin p × Fin m) R) (i j : Fin p) (a c : Fin m) :
    (shiftPerm p m k R * A) (i, a) (j, c) = A (i + k, a) (j, c) := by
  simp only [shiftPerm, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, shiftEquiv, Equiv.prodCongr_apply, Equiv.coe_refl]
  rw [Finset.sum_eq_single (i + k, a)]
  · simp [Equiv.addRight]
  · intro ⟨r, b⟩ _ hne; dsimp [Prod.map, Equiv.addRight]
    simp only [Option.mem_def, Option.some.injEq, Prod.mk.injEq]
    split_ifs with h <;> [exact absurd (Prod.ext h.1.symm h.2.symm) hne; simp]
  · intro h0; exact absurd (Finset.mem_univ _) h0
private lemma mul_shiftPerm_apply {p m : ℕ} [NeZero p] {R : Type*} [Semiring R]
    (k : Fin p) (A : Matrix (Fin p × Fin m) (Fin p × Fin m) R) (i j : Fin p) (a c : Fin m) :
    (A * shiftPerm p m k R) (i, a) (j, c) = A (i, a) (j - k, c) := by
  simp only [shiftPerm, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, shiftEquiv, Equiv.prodCongr_apply, Equiv.coe_refl]
  rw [Finset.sum_eq_single (j - k, c)]
  · simp [Equiv.addRight]
  · intro ⟨r, b⟩ _ hne; dsimp [Prod.map, Equiv.addRight]
    simp only [Option.mem_def, Option.some.injEq, Prod.mk.injEq]
    split_ifs with h <;> [exact absurd (Prod.ext (eq_sub_of_add_eq h.1) h.2) hne; simp]
  · intro h0; exact absurd (Finset.mem_univ _) h0
private lemma isBlockCirculant_iff_commute_shiftPerm {p m : ℕ} [NeZero p] {R : Type*} [Semiring R]
    (A : Matrix (Fin p × Fin m) (Fin p × Fin m) R) :
    Matrix.IsBlockCirculant A ↔ ∀ k : Fin p, A * shiftPerm p m k R = shiftPerm p m k R * A := by
  constructor
  · intro hA k; ext ⟨i, a⟩ ⟨j, c⟩; rw [mul_shiftPerm_apply, shiftPerm_mul_apply]
    simpa [sub_add_cancel] using (hA i (j - k) k a c).symm
  · intro h i j k a c
    have h1 := congrArg (fun M : Matrix (Fin p × Fin m) (Fin p × Fin m) R ↦ M (i, a) (j + k, c))
      (h k)
    rw [mul_shiftPerm_apply, shiftPerm_mul_apply, add_sub_cancel_right] at h1; exact h1.symm
/-- Block circulant matrices are closed under `cfc`. -/
theorem isBlockCirculant_cfc {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hA : Matrix.IsBlockCirculant A)
    (f : ℝ → ℝ) : Matrix.IsBlockCirculant (cfc f A) := by
  by_cases hH : A.IsHermitian
  · rw [isBlockCirculant_iff_commute_shiftPerm] at hA ⊢
    exact fun k ↦ hH.cfc_mul_eq_mul_cfc hH (hA k) f
  · rw [cfc_apply_of_not_predicate A (fun hs ↦ hH (Matrix.isHermitian_iff_isSelfAdjoint.mpr hs))]
    exact Matrix.isBlockCirculant_zero
/-- Block circulant matrices are closed under `CFC.rpow`. -/
theorem isBlockCirculant_rpow {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hA : Matrix.IsBlockCirculant A)
    (s : ℝ) : Matrix.IsBlockCirculant (A ^ s) := by
  by_cases hnonneg : (0 : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) ≤ A
  · rw [CFC.rpow_eq_cfc_real hnonneg]; exact isBlockCirculant_cfc hA _
  · rw [CFC.rpow_def, cfc_apply_of_not_predicate A hnonneg]; exact Matrix.isBlockCirculant_zero
/-- Block circulant matrices are closed under `CFC.abs`. -/
theorem isBlockCirculant_abs {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hA : Matrix.IsBlockCirculant A) :
    Matrix.IsBlockCirculant (CFC.abs A) := by
  have habs : CFC.abs A = cfc Real.sqrt (Aᴴ * A) := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose,
      CFC.sqrt_eq_real_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg, cfcₙ_eq_cfc]
  rw [habs]; exact isBlockCirculant_cfc (hA.conjTranspose.mul hA) Real.sqrt
/-- Block circulant matrices are closed under `NormedSpace.exp`. -/
theorem isBlockCirculant_exp {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hA : Matrix.IsBlockCirculant A) :
    Matrix.IsBlockCirculant (NormedSpace.exp A) := by
  rw [isBlockCirculant_iff_commute_shiftPerm] at hA ⊢; intro k
  have hu := isUnit_shiftPerm p m k 𝕜
  have hdet_p := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hconj : shiftPerm p m k 𝕜 * A * (shiftPerm p m k 𝕜)⁻¹ = A := by
    rw [← hA k, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_p, Matrix.mul_one]
  have hexp := Matrix.exp_conj (shiftPerm p m k 𝕜) A hu; rw [hconj] at hexp
  calc NormedSpace.exp A * shiftPerm p m k 𝕜
      = (shiftPerm p m k 𝕜 * NormedSpace.exp A * (shiftPerm p m k 𝕜)⁻¹) * shiftPerm p m k 𝕜 := by
          rw [← hexp]
    _ = shiftPerm p m k 𝕜 * NormedSpace.exp A := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_p, Matrix.mul_one]
/-- Block circulant matrices are closed under `Matrix.inv` (`A⁻¹`). -/
theorem isBlockCirculant_inv {p m : ℕ} [NeZero p] {𝕜 : Type*} [CommRing 𝕜]
    {A : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜} (hA : Matrix.IsBlockCirculant A) :
    Matrix.IsBlockCirculant A⁻¹ := by
  by_cases hdet : IsUnit A.det
  · rw [isBlockCirculant_iff_commute_shiftPerm] at hA ⊢; intro k
    have hdet_p := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shiftPerm p m k 𝕜)
    have hcomm : (shiftPerm p m k 𝕜)⁻¹ * A = A * (shiftPerm p m k 𝕜)⁻¹ := by
      calc (shiftPerm p m k 𝕜)⁻¹ * A
          = (shiftPerm p m k 𝕜)⁻¹ * (A * shiftPerm p m k 𝕜 * (shiftPerm p m k 𝕜)⁻¹) := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_p, Matrix.mul_one]
        _ = ((shiftPerm p m k 𝕜)⁻¹ * (shiftPerm p m k 𝕜 * A)) * (shiftPerm p m k 𝕜)⁻¹ := by
              rw [hA k]; simp only [Matrix.mul_assoc]
        _ = A * (shiftPerm p m k 𝕜)⁻¹ := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_p, Matrix.one_mul]
    have hinv : shiftPerm p m k 𝕜 * A⁻¹ * (shiftPerm p m k 𝕜)⁻¹ = A⁻¹ :=
      (Matrix.inv_eq_left_inv (by
        rw [Matrix.mul_assoc _ _ A, hcomm, Matrix.mul_assoc (shiftPerm p m k 𝕜) A⁻¹ _,
          ← Matrix.mul_assoc A⁻¹ A _, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hdet_p])).symm
    calc A⁻¹ * shiftPerm p m k 𝕜
        = (shiftPerm p m k 𝕜 * A⁻¹ * (shiftPerm p m k 𝕜)⁻¹) * shiftPerm p m k 𝕜 := by rw [hinv]
      _ = shiftPerm p m k 𝕜 * A⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_p, Matrix.mul_one]
  · rw [Matrix.nonsing_inv_apply_not_isUnit A hdet]; exact Matrix.isBlockCirculant_zero
end BlockCirculantClosure

section TensorFunctions

/-- Continuous functional calculus lifted to square tensors `Tensor3 m m p 𝕜`. -/
def tCfc {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ) (C : Tensor3 m m p 𝕜) :
    Tensor3 m m p 𝕜 := bcircInv (cfc f (bcirc C))
/-- Matrix modulus lifted to square tensors: `tAbs C = bcircInv (CFC.abs (bcirc C))`. -/
def tAbs {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3 m m p 𝕜) :
    Tensor3 m m p 𝕜 := bcircInv (CFC.abs (bcirc C))
/-- Real power lifted to square tensors: `tRpow C s = bcircInv ((bcirc C) ^ s)`. -/
def tRpow {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3 m m p 𝕜) (s : ℝ) :
    Tensor3 m m p 𝕜 := bcircInv ((bcirc C) ^ s)
/-- Tensor logarithm: `tLog C = bcircInv (cfc Real.log (bcirc C))`. -/
def tLog {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3 m m p 𝕜) :
    Tensor3 m m p 𝕜 := bcircInv (cfc Real.log (bcirc C))
/-- Tensor exponential: `tExp C = bcircInv (NormedSpace.exp (bcirc C))`. -/
def tExp {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3 m m p 𝕜) :
    Tensor3 m m p 𝕜 := bcircInv (NormedSpace.exp (bcirc C))
/-- Tensor inverse: `tInv C = bcircInv ((bcirc C)⁻¹)`. -/
def tInv {m p : ℕ} [NeZero p] {𝕜 : Type*} [CommRing 𝕜] (C : Tensor3 m m p 𝕜) :
    Tensor3 m m p 𝕜 := bcircInv (bcirc C)⁻¹
/-- Complex power of a real TPD tensor:
`tCpow C z = bcircInv (exp (z • log (bcirc (tToComplex C))))`. -/
def tCpow {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℝ) (z : ℂ) : Tensor3 m m p ℂ :=
  bcircInv (NormedSpace.exp (z • cfc Real.log (bcirc (tToComplex C))))
/-- Complex power of a complex tensor: `tCpowC C z = bcircInv (exp (z • log (bcirc C)))`. -/
def tCpowC {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℂ) (z : ℂ) : Tensor3 m m p ℂ :=
  bcircInv (NormedSpace.exp (z • cfc Real.log (bcirc C)))

@[simp, grind =] theorem bcirc_tCfc {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    (C : Tensor3 m m p 𝕜) : bcirc (tCfc f C) = cfc f (bcirc C) :=
  bcirc_bcircInv_of_isBlockCirculant
    (isBlockCirculant_cfc (isBlockCirculant_blockCirculant C) f)
@[simp, grind =] theorem bcirc_tAbs {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3 m m p 𝕜) : bcirc (tAbs C) = CFC.abs (bcirc C) :=
  bcirc_bcircInv_of_isBlockCirculant
    (isBlockCirculant_abs (isBlockCirculant_blockCirculant C))
@[simp, grind =] theorem bcirc_tRpow {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3 m m p 𝕜) (s : ℝ) : bcirc (tRpow C s) = (bcirc C) ^ s :=
  bcirc_bcircInv_of_isBlockCirculant
    (isBlockCirculant_rpow (isBlockCirculant_blockCirculant C) s)
@[simp, grind =] theorem bcirc_tLog {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3 m m p 𝕜) : bcirc (tLog C) = cfc Real.log (bcirc C) :=
  bcirc_bcircInv_of_isBlockCirculant
    (isBlockCirculant_cfc (isBlockCirculant_blockCirculant C) Real.log)
@[simp, grind =] theorem bcirc_tExp {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3 m m p 𝕜) : bcirc (tExp C) = NormedSpace.exp (bcirc C) :=
  bcirc_bcircInv_of_isBlockCirculant
    (isBlockCirculant_exp (isBlockCirculant_blockCirculant C))
@[simp, grind =] theorem bcirc_tInv {m p : ℕ} [NeZero p] {𝕜 : Type*} [CommRing 𝕜]
    (C : Tensor3 m m p 𝕜) : bcirc (tInv C) = (bcirc C)⁻¹ :=
  bcirc_bcircInv_of_isBlockCirculant
    (isBlockCirculant_inv (isBlockCirculant_blockCirculant C))
@[simp, grind =] theorem bcirc_tCpow {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℝ) (z : ℂ) :
    bcirc (tCpow C z) = NormedSpace.exp (z • cfc Real.log (bcirc (tToComplex C))) :=
  bcirc_bcircInv_of_isBlockCirculant (isBlockCirculant_exp ((isBlockCirculant_cfc
    (isBlockCirculant_blockCirculant (tToComplex C)) Real.log).smul z))
@[simp, grind =] theorem bcirc_tCpowC {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℂ) (z : ℂ) :
    bcirc (tCpowC C z) = NormedSpace.exp (z • cfc Real.log (bcirc C)) :=
  bcirc_bcircInv_of_isBlockCirculant (isBlockCirculant_exp ((isBlockCirculant_cfc
    (isBlockCirculant_blockCirculant C) Real.log).smul z))
end TensorFunctions

section SingularValueComplexification

private lemma eigenvalues₀_gram_map_ofReal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix α β ℝ) :
    (Matrix.isHermitian_conjTranspose_mul_self (M.map Complex.ofReal)).eigenvalues₀ =
      (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ := by
  let P : Matrix β β ℝ := Mᴴ * M
  have hP : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  let PC : Matrix β β ℂ := (M.map Complex.ofReal)ᴴ * M.map Complex.ofReal
  have hPC : PC.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self (M.map Complex.ofReal)
  have hPC_eq : PC = P.map Complex.ofReal := by
    ext i j; simp [PC, P, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let U : Matrix β β ℝ := hP.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hP.eigenvectorUnitary.2
  have hspec : P = U * Matrix.diagonal hP.eigenvalues * Uᴴ := by
    have h0 := hP.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  let UC : Matrix β β ℂ := U.map Complex.ofReal
  have hUC_uu : UCᴴ * UC = 1 := by
    ext i j; have h1 := congrArg (fun N : Matrix β β ℝ ↦ (N i j : ℂ)) hUU
    by_cases hij : i = j
    · subst hij; simpa [UC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    · simpa [UC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hij] using h1
  have hspecC : PC = UC * Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) * UCᴴ := by
    rw [hPC_eq]; conv_lhs => rw [hspec]
    ext i j; simp only [UC, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]; push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_eq_single k]
    · simp [Complex.conj_ofReal]
    · intro l _ hl; simp [hl]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card β))
  have hchar : PC.charpoly =
      ∏ i : Fin (Fintype.card β), (Polynomial.X - Polynomial.C (hP.eigenvalues₀ i : ℂ)) := by
    rw [hspecC, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUC_uu, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    exact (Fintype.prod_equiv e _ _ fun i ↦ by rw [hP.eigenvalues_apply_equivOfCardEq i]).symm
  have hroots : PC.charpoly.roots.map RCLike.re =
      Multiset.map hP.eigenvalues₀ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective; rw [← hPC.sort_roots_charpoly_eq_eigenvalues₀]
  simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]; apply List.mergeSort_of_pairwise
  exact (List.sortedGE_iff_pairwise.mp hP.eigenvalues₀_antitone.sortedGE_ofFn).imp
    fun h ↦ decide_eq_true h

private lemma sq_singularValues_toEuclideanLin_eq_eigenvalues₀ {α β : Type*} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix α β 𝕜)
    {k : ℕ} (hk : k < Fintype.card β) :
    M.toEuclideanLin.singularValues k ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ ⟨k, hk⟩ := by
  classical
  have hcomp : M.toEuclideanLin.adjoint ∘ₗ M.toEuclideanLin = (Mᴴ * M).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simpa only [Matrix.toEuclideanLin] using (Matrix.toLpLin_mul_same (p := 2) Mᴴ M).symm
  have heig : ∀ (S T : EuclideanSpace 𝕜 β →ₗ[𝕜] EuclideanSpace 𝕜 β)
      (hS : S.IsSymmetric) (hT : T.IsSymmetric), S = T →
      hS.eigenvalues finrank_euclideanSpace ⟨k, hk⟩ =
        hT.eigenvalues finrank_euclideanSpace ⟨k, hk⟩ := by rintro S T hS hT rfl; rfl
  rw [M.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace hk]
  exact heig _ _ M.toEuclideanLin.isSymmetric_adjoint_comp_self
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_conjTranspose_mul_self M)) hcomp

/-- Singular values of a real matrix are invariant under `Matrix.map Complex.ofReal`. -/
theorem singularValues_toEuclideanLin_map_ofReal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix α β ℝ) (k : ℕ) :
    (M.map Complex.ofReal).toEuclideanLin.singularValues k =
      M.toEuclideanLin.singularValues k := by
  by_cases hk : k < Fintype.card β
  · refine (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _)
      (LinearMap.singularValues_nonneg _ _)).mp ?_
    rw [sq_singularValues_toEuclideanLin_eq_eigenvalues₀ (M.map Complex.ofReal) hk,
      sq_singularValues_toEuclideanLin_eq_eigenvalues₀ M hk, eigenvalues₀_gram_map_ofReal M]
  · have hk' : Fintype.card β ≤ k := le_of_not_gt hk
    rw [LinearMap.singularValues_of_finrank_le _ (by simpa [finrank_euclideanSpace] using hk'),
      LinearMap.singularValues_of_finrank_le _ (by simpa [finrank_euclideanSpace] using hk')]

end SingularValueComplexification

section TensorNorms

/-- Lift of a `TauCeti.UnitarilyInvariantSeminorm` to `Tensor3 m n p 𝕜` via `bcirc`. -/
noncomputable def tUnitarilyInvariantNorm {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜
      (EuclideanSpace 𝕜 (Fin p × Fin n)) (EuclideanSpace 𝕜 (Fin p × Fin m)))
    (C : Tensor3 m n p 𝕜) : ℝ :=
  N (bcirc C).toEuclideanLin

theorem tUnitarilyInvariantNorm_def {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜
      (EuclideanSpace 𝕜 (Fin p × Fin n)) (EuclideanSpace 𝕜 (Fin p × Fin m)))
    (C : Tensor3 m n p 𝕜) :
    tUnitarilyInvariantNorm N C = N (bcirc C).toEuclideanLin := rfl

/-- Tensor Ky Fan `k`-norm `‖C‖_{(k)} = ∑_{j < k} σ_j(bcirc C)`. -/
noncomputable def tKyFanNorm {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (C : Tensor3 m n p 𝕜) : ℝ := (bcirc C).toEuclideanLin.kyFanSum k
/-- Tensor spectral (operator) norm `‖C‖ = ‖bcirc C‖`. -/
noncomputable def tOpNorm {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3 m n p 𝕜) : ℝ :=
  ‖bcirc C‖

theorem tOpNorm_def {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3 m n p 𝕜) :
    tOpNorm C = ‖bcirc C‖ := rfl
/-- Tensor Schatten `s`-norm `‖C‖_{S_s} = Matrix.schattenNorm s (bcirc C)`. -/
noncomputable def tSchattenNorm {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (s : ℝ) (C : Tensor3 m n p 𝕜) : ℝ := Matrix.schattenNorm s (bcirc C)

theorem tKyFanNorm_eq_tUnitarilyInvariantNorm {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (C : Tensor3 m n p 𝕜) :
    tKyFanNorm k C =
      tUnitarilyInvariantNorm (TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 _ _ k) C := by
  rw [tKyFanNorm, tUnitarilyInvariantNorm_def, TauCeti.UnitarilyInvariantSeminorm.kyFan_apply]
theorem tOpNorm_eq_tUnitarilyInvariantNorm {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3 m n p 𝕜) :
    tOpNorm C = tUnitarilyInvariantNorm (TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 _ _) C := by
  rw [tOpNorm, tUnitarilyInvariantNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
    Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
theorem tSchattenNorm_eq_tUnitarilyInvariantNorm {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {s : ℝ} (hs : 1 ≤ s) (C : Tensor3 m m p 𝕜) :
    have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by simpa using ENNReal.ofReal_le_ofReal hs⟩
    tSchattenNorm s C = tUnitarilyInvariantNorm
      (TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ (ENNReal.ofReal s)) C := by
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by simpa using ENNReal.ofReal_le_ofReal hs⟩
  have h1 : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal (by linarith)
  have h0 := Matrix.schattenNorm_eq_tauCeti_schatten (p := ENNReal.ofReal s)
    ENNReal.ofReal_ne_top (bcirc C)
  rwa [h1] at h0
@[simp] theorem tKyFanNorm_tToComplex {m n p : ℕ} (k : ℕ) (C : Tensor3 m n p ℝ) :
    tKyFanNorm k (tToComplex C) = tKyFanNorm k C := by
  simp only [tKyFanNorm, LinearMap.kyFanSum_def, bcirc_tToComplex]
  exact Finset.sum_congr rfl fun j _ ↦ singularValues_toEuclideanLin_map_ofReal (bcirc C) j
@[simp] theorem tOpNorm_tToComplex {m n p : ℕ} (C : Tensor3 m n p ℝ) :
    tOpNorm (tToComplex C) = tOpNorm C := by
  rw [tOpNorm_eq_tUnitarilyInvariantNorm, tOpNorm_eq_tUnitarilyInvariantNorm,
    tUnitarilyInvariantNorm_def, tUnitarilyInvariantNorm_def,
    TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
    TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, bcirc_tToComplex]
  exact singularValues_toEuclideanLin_map_ofReal (bcirc C) 0

@[simp]
theorem tSchattenNorm_tToComplex {m p : ℕ} (s : ℝ) (C : Tensor3 m m p ℝ) :
    tSchattenNorm s (tToComplex C) = tSchattenNorm s C := by
  simp only [tSchattenNorm, Matrix.schattenNorm_def, bcirc_tToComplex]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [singularValues_toEuclideanLin_map_ofReal]

/-- Multivariate Hölder inequality for a symmetric gauge `g : Seminorm ℝ (Fin n → ℝ)`:
for positive `p : Fin N → ℝ` with `∑ i, (p i)⁻¹ = 1` and nonnegative `x : Fin N → Fin n → ℝ`,
`g (fun j ↦ ∏ i, x i j) ≤ ∏ i, (g (fun j ↦ x i j ^ p i)) ^ (p i)⁻¹`. -/
theorem gauge_prod_rpow_le {n N : ℕ} (g : Seminorm ℝ (Fin n → ℝ)) (hg : g.IsSymmetricGauge)
    (p : Fin N → ℝ) (hp : ∀ i, 0 < p i) (hp_sum : ∑ i, (p i)⁻¹ = 1)
    (x : Fin N → (Fin n → ℝ)) (hx : ∀ i j, 0 ≤ x i j) :
    g (fun j ↦ ∏ i, x i j) ≤ ∏ i, (g (fun j ↦ x i j ^ p i)) ^ (p i)⁻¹ := by
  have hsum_le : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℝ)),
      g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [map_zero]
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (map_add_le_add g _ _).trans (add_le_add le_rfl ih)
  let a : Fin N → ℝ := fun i ↦ g (fun j ↦ x i j ^ p i)
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ apply_nonneg g _
  have hrhs_nonneg : 0 ≤ ∏ i, a i ^ (p i)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha_nonneg i) _
  by_cases hbasis : ∃ j₀ : Fin n, g (Pi.single j₀ 1) = 0
  · obtain ⟨j₀, hj₀⟩ := hbasis
    have hzero_all : ∀ j : Fin n, g (Pi.single j 1) = 0 := fun j ↦ by
      have hperm : (Pi.single j₀ (1 : ℝ)) ∘ (Equiv.swap j₀ j) = Pi.single j 1 := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp
        · by_cases hkj0 : k = j₀
          · subst hkj0; simp [Equiv.swap_apply_left, hkj, Pi.single_eq_of_ne]
          · simp [Equiv.swap_apply_of_ne_of_ne hkj0 hkj, Pi.single_eq_of_ne hkj,
              Pi.single_eq_of_ne hkj0]
      rw [← hperm, hg.map_comp_perm (Equiv.swap j₀ j), hj₀]
    have hz : (fun j ↦ ∏ i, x i j) = ∑ j : Fin n, (∏ i, x i j) • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc g (fun j ↦ ∏ i, x i j)
        = g (∑ j : Fin n, (∏ i, x i j) • Pi.single j (1 : ℝ)) := congrArg g hz
      _ ≤ ∑ j : Fin n, g ((∏ i, x i j) • Pi.single j (1 : ℝ)) := hsum_le Finset.univ _
      _ = 0 := by simp [map_smul_eq_mul, hzero_all]
      _ ≤ ∏ i, a i ^ (p i)⁻¹ := hrhs_nonneg
  · push Not at hbasis
    have hbasis_pos : ∀ j : Fin n, 0 < g (Pi.single j 1) := fun j ↦
      lt_of_le_of_ne (apply_nonneg g _) (Ne.symm (hbasis j))
    by_cases ha0 : ∃ i₀ : Fin N, a i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := ha0
      have hx0 : ∀ j : Fin n, x i₀ j = 0 := fun j ↦ by
        have hle : |x i₀ j ^ p i₀ • Pi.single j (1 : ℝ)| ≤ |fun k ↦ x i₀ k ^ p i₀| := fun k ↦ by
          by_cases hkj : k = j <;> simp [hkj, Pi.single_eq_of_ne, abs_nonneg]
        have hle_g : x i₀ j ^ p i₀ * g (Pi.single j 1) ≤ a i₀ := by
          have h1 := hg.apply_le_of_abs_le hle
          rwa [map_smul_eq_mul, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (hx i₀ j) _)] at h1
        rw [hi₀] at hle_g
        exact (Real.rpow_eq_zero (hx i₀ j) (hp i₀).ne').mp
          (le_antisymm (by nlinarith [hbasis_pos j]) (Real.rpow_nonneg (hx i₀ j) _))
      have hprod0 : (fun j ↦ ∏ i, x i j) = 0 := by
        ext j; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hx0 j)
      rw [hprod0, map_zero]; exact hrhs_nonneg
    · push Not at ha0
      have ha_pos : ∀ i, 0 < a i := fun i ↦ lt_of_le_of_ne (ha_nonneg i) (Ne.symm (ha0 i))
      let M : ℝ := ∏ i, a i ^ (p i)⁻¹
      have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ha_pos i) _
      have hpt : ∀ j : Fin n, (∏ i, x i j) / M ≤ ∑ i, ((p i)⁻¹ / a i) * (x i j ^ p i) :=
        fun j ↦ by
          have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i ↦ (p i)⁻¹)
            (fun i ↦ x i j ^ p i / a i) (fun i _ ↦ inv_nonneg.mpr (hp i).le) hp_sum
            (fun i _ ↦ div_nonneg (Real.rpow_nonneg (hx i j) _) (ha_pos i).le)
          have hlhs : (∏ i : Fin N, (x i j ^ p i / a i) ^ (p i)⁻¹) = (∏ i, x i j) / M := by
            calc (∏ i : Fin N, (x i j ^ p i / a i) ^ (p i)⁻¹)
                = ∏ i : Fin N, x i j / a i ^ (p i)⁻¹ := Finset.prod_congr rfl fun i _ ↦ by
                    rw [Real.div_rpow (Real.rpow_nonneg (hx i j) _) (ha_pos i).le,
                      ← Real.rpow_mul (hx i j), mul_inv_cancel₀ (hp i).ne', Real.rpow_one]
              _ = (∏ i, x i j) / M :=
                  Finset.prod_div_distrib (f := fun i ↦ x i j) (g := fun i ↦ a i ^ (p i)⁻¹)
          rw [hlhs] at hamgm; exact hamgm.trans_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
      have hle_abs : |fun j ↦ (∏ i, x i j) / M| ≤
          |fun j ↦ ∑ i, ((p i)⁻¹ / a i) * (x i j ^ p i)| := fun j ↦ by
        rw [Pi.abs_apply, Pi.abs_apply,
          abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun i _ ↦ hx i j) hM_pos.le),
          abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg
            (div_nonneg (inv_nonneg.mpr (hp i).le) (ha_pos i).le) (Real.rpow_nonneg (hx i j) _))]
        exact hpt j
      have hdiv_le : M⁻¹ * g (fun j ↦ ∏ i, x i j) ≤ 1 := by
        calc M⁻¹ * g (fun j ↦ ∏ i, x i j)
            = ‖M⁻¹‖ * g (fun j ↦ ∏ i, x i j) := by
                rw [Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
          _ = g (fun j ↦ (∏ i, x i j) / M) := by
                rw [← map_smul_eq_mul]; congr 1; ext j
                rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
          _ ≤ g (fun j ↦ ∑ i, ((p i)⁻¹ / a i) * (x i j ^ p i)) := hg.apply_le_of_abs_le hle_abs
          _ = g (∑ i : Fin N, ((p i)⁻¹ / a i) • fun j ↦ x i j ^ p i) := by
                congr 1; ext j; simp [Finset.sum_apply]
          _ ≤ ∑ i : Fin N, g (((p i)⁻¹ / a i) • fun j ↦ x i j ^ p i) := hsum_le Finset.univ _
          _ = ∑ i : Fin N, ((p i)⁻¹ / a i) * a i := Finset.sum_congr rfl fun i _ ↦ by
                rw [map_smul_eq_mul, Real.norm_of_nonneg
                  (div_nonneg (inv_nonneg.mpr (hp i).le) (ha_pos i).le)]
          _ = 1 := by simp_rw [div_mul_cancel₀ _ (ha_pos _).ne']; exact hp_sum
      calc g (fun j ↦ ∏ i, x i j) = M * (M⁻¹ * g (fun j ↦ ∏ i, x i j)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hdiv_le hM_pos.le
        _ = M := mul_one M

end TensorNorms

end TensorFunctionalCalculusAndNorms

/-! ### 3. Compound Tensors (Lemma 3) -/

section CompoundTensors

/-- Block-circulant matrix reindexed to `Fin (p * m) × Fin (p * n)` via `finProdFinEquiv`. -/
def bcircFlat {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    Matrix (Fin (p * m)) (Fin (p * n)) 𝕜 :=
  (bcirc C).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
/-- The `k`-th compound matrix `C_k(bcircFlat C)` of a third-order tensor `C`. -/
def tCompound {m n p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (k : ℕ) (C : Tensor3 m n p 𝕜) :
    Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * n)) 𝕜 :=
  Matrix.of fun I J ↦ ((bcircFlat C).submatrix I J).det
private lemma tCompound_eq_compoundMatrix {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (k : ℕ)
    (C : Tensor3 m m p 𝕜) : tCompound k C = Matrix.compoundMatrix k (bcircFlat C) := by
  ext I J; rw [tCompound, Matrix.of_apply, Matrix.compoundMatrix_apply]
private lemma bcircFlat_tTranspose {m n p : ℕ} {𝕜 : Type*}
    (A : Tensor3 m n p 𝕜) : bcircFlat (tTranspose A) = (bcircFlat A)ᵀ := by
  ext i j; simp [bcircFlat, Matrix.transpose_apply]
private lemma bcircFlat_conjTranspose {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Tensor3 m n p 𝕜) : bcircFlat (tConjTranspose A) = (bcircFlat A)ᴴ := by
  ext i j; simp [bcircFlat, Matrix.conjTranspose_apply]
private lemma bcircFlat_tMul {m n l p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A : Tensor3 m n p 𝕜) (B : Tensor3 n l p 𝕜) :
    bcircFlat (A ⋆ₜ B) = bcircFlat A * bcircFlat B := by
  simp only [bcircFlat, bcirc_tMul]
  exact Matrix.submatrix_mul (bcirc A) (bcirc B) finProdFinEquiv.symm
    finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm.bijective
@[simp]
theorem tCompound_tOne {m p : ℕ} [NeZero p] {𝕜 : Type*} [CommRing 𝕜] (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * m))] :
    tCompound k (tOne m p 𝕜) = 1 := by
  ext I J
  have h1 : (bcircFlat (tOne m p 𝕜) : Matrix (Fin (p * m)) (Fin (p * m)) 𝕜) = 1 := by
    ext i j
    simp only [bcircFlat, Matrix.submatrix_apply, bcirc_tOne, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
  have hcmp := congrArg (fun M : Matrix (Fin k ↪o Fin (p * m)) _ 𝕜 ↦ M I J)
    (Matrix.compoundMatrix_one (R := 𝕜) (m := p * m) k)
  simpa only [tCompound, Matrix.of_apply, h1, Matrix.compoundMatrix_apply] using hcmp
/-- Transpose identity for compound tensors: `C_k(Aᵀ) = C_k(A)ᵀ`. -/
theorem tCompound_tTranspose {m n p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (k : ℕ)
    (A : Tensor3 m n p 𝕜) : tCompound k (tTranspose A) = (tCompound k A)ᵀ := by
  ext I J; simp only [tCompound, Matrix.of_apply, Matrix.transpose_apply, bcircFlat_tTranspose]
  rw [← Matrix.det_transpose]; rfl
private lemma compoundMatrix_rect_conjTranspose {m n : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (k : ℕ) (M : Matrix (Fin m) (Fin n) R) :
    (Matrix.of fun (I : Fin k ↪o Fin m) (J : Fin k ↪o Fin n) ↦ (M.submatrix I J).det)ᴴ =
      Matrix.of fun (J : Fin k ↪o Fin n) (I : Fin k ↪o Fin m) ↦ (Mᴴ.submatrix J I).det := by
  ext J I; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ← Matrix.det_conjTranspose]; rfl
/-- Multiplicativity of the compound tensor map under the T-product:
`C_k(A ⋆ₜ B) = C_k(A) * C_k(B)`. -/
theorem tCompound_tMul {m n l p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (k : ℕ)
    (A : Tensor3 m n p 𝕜) (B : Tensor3 n l p 𝕜) :
    tCompound k (A ⋆ₜ B) = tCompound k A * tCompound k B := by
  ext I J; rw [tCompound, Matrix.of_apply, Matrix.mul_apply, bcircFlat_tMul,
    Matrix.submatrix_mul (bcircFlat A) (bcircFlat B) I id J Function.bijective_id,
    Matrix.det_mul_eq_sum_fin_orderEmb]; rfl
/-- Continuity of the `k`-th compound tensor map `A ↦ C_k(A)`. -/
theorem continuous_tCompound {m n p : ℕ} {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] (k : ℕ) : Continuous (fun A : Tensor3 m n p 𝕜 ↦ tCompound k A) := by
  refine continuous_matrix fun I J ↦ ?_; simp only [tCompound, Matrix.of_apply]
  refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
  simp only [Matrix.submatrix_apply, bcircFlat]
  exact (continuous_apply (finProdFinEquiv.symm (J c)).2).comp
    ((continuous_apply (finProdFinEquiv.symm (I r)).2).comp (continuous_apply _))

private lemma submatrix_unitary_diag {α β 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α) {U₀ : Matrix α α 𝕜}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup α 𝕜) :
    let U := U₀.submatrix e e
    U ∈ Matrix.unitaryGroup β 𝕜 ∧
      ∀ (v : α → 𝕜), (U₀ * Matrix.diagonal v * U₀ᴴ).submatrix e e =
        U * Matrix.diagonal (v ∘ e) * Uᴴ := by
  intro U
  have hUU : U₀ * U₀ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₀
  have h1 : U * Uᴴ = 1 := by
    rw [show U * Uᴴ = (U₀ * U₀ᴴ).submatrix e e from
      (Matrix.submatrix_mul U₀ U₀ᴴ e e e e.bijective).symm, hUU]
    ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using h1),
    fun v ↦ ?_⟩
  rw [Matrix.submatrix_mul (U₀ * Matrix.diagonal v) U₀ᴴ e e e e.bijective,
    Matrix.submatrix_mul U₀ (Matrix.diagonal v) e e e e.bijective]
  congr 2; ext i j; simp [Matrix.diagonal_apply, e.injective.eq_iff]

private lemma compoundMatrix_rpow_of_posSemidef {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) [DecidableEq (Fin k ↪o Fin n)] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    Matrix.compoundMatrix k (A ^ s) = (Matrix.compoundMatrix k A) ^ s := by
  rcases eq_or_lt_of_le hs with rfl | _
  · rw [CFC.rpow_zero A hA.nonneg, Matrix.compoundMatrix_one,
      CFC.rpow_zero _ (hA.compoundMatrix_posSemidef k).nonneg]
  · let U : Matrix (Fin n) (Fin n) 𝕜 := hA.isHermitian.eigenvectorUnitary
    have hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜 := hA.isHermitian.eigenvectorUnitary.2
    let d : Fin n → ℝ := hA.isHermitian.eigenvalues
    have hd_nonneg : ∀ i, 0 ≤ d i := hA.eigenvalues_nonneg
    have hspec : A = U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
      have h0 := hA.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
    have hD : (Matrix.diagonal (fun i ↦ (d i : 𝕜))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hd_nonneg i, by simp⟩
    have hCD : (Matrix.diagonal (fun I : Fin k ↪o Fin n ↦
        ((∏ i : Fin k, d (I i) : ℝ) : 𝕜))).PosSemidef := Matrix.PosSemidef.diagonal fun I ↦
      RCLike.ofReal_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)
    have hAr : A ^ s = U * Matrix.diagonal (fun i ↦ ((d i ^ s : ℝ) : 𝕜)) * Uᴴ := by
      conv_lhs => rw [hspec]
      rw [hD.rpow_unitary_conj hU, Matrix.rpow_diagonal_ofReal hd_nonneg]
    have hdiag_spec : ∀ (μ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) 𝕜),
        M = U * Matrix.diagonal (fun i ↦ (μ i : 𝕜)) * Uᴴ → Matrix.compoundMatrix k M =
          Matrix.compoundMatrix k U * Matrix.diagonal (fun I : Fin k ↪o Fin n ↦
            ((∏ i : Fin k, μ (I i) : ℝ) : 𝕜)) * (Matrix.compoundMatrix k U)ᴴ := fun μ M hM ↦ by
      conv_lhs => rw [hM]
      rw [Matrix.compoundMatrix_mul, Matrix.compoundMatrix_mul,
        ← Matrix.compoundMatrix_conjTranspose, Matrix.compoundMatrix_diagonal]
      have hfn : (fun I : Fin k ↪o Fin n ↦ ∏ i : Fin k, (μ (I i) : 𝕜)) =
          fun I : Fin k ↪o Fin n ↦ ((∏ i : Fin k, μ (I i) : ℝ) : 𝕜) :=
        funext fun I ↦ (RCLike.ofReal_prod Finset.univ (fun i ↦ μ (I i))).symm
      rw [hfn]
    rw [hdiag_spec (fun i ↦ d i ^ s) (A ^ s) hAr, hdiag_spec d A hspec,
      hCD.rpow_unitary_conj (Matrix.compoundMatrix_mem_unitaryGroup k hU),
      Matrix.rpow_diagonal_ofReal (fun I ↦ Finset.prod_nonneg fun i _ ↦ hd_nonneg _)]
    have hfn : (fun I : Fin k ↪o Fin n ↦ ((∏ i : Fin k, d (I i) ^ s : ℝ) : 𝕜)) =
        fun I : Fin k ↪o Fin n ↦ (((∏ i : Fin k, d (I i)) ^ s : ℝ) : 𝕜) :=
      funext fun I ↦ by rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hd_nonneg _)]
    rw [hfn]

/-- For a TPSD tensor `E`, its `k`-th compound matrix `tCompound k E` is positive semidefinite
(Lemma 3(4)). -/
theorem IsTPSD.tCompound_posSemidef {m p : ℕ} [NeZero p] {E : Tensor3 m m p ℝ} (hE : IsTPSD E)
    (k : ℕ) : (tCompound k E).PosSemidef := by
  rw [tCompound_eq_compoundMatrix]
  exact (((isTPSD_iff_bcirc_posSemidef E).mp hE).submatrix _).compoundMatrix_posSemidef k

/-- For a TPSD tensor `E` and `s ≥ 0`, `C_k(E^s) = C_k(E)^s`. -/
theorem IsTPSD.tCompound_tRpow {m p : ℕ} [NeZero p] {E : Tensor3 m m p ℝ} (hE : IsTPSD E)
    (k : ℕ) [DecidableEq (Fin k ↪o Fin (p * m))] {s : ℝ} (hs : 0 ≤ s) :
    tCompound k (tRpow E s) = (tCompound k E) ^ s := by
  rw [tCompound_eq_compoundMatrix, tCompound_eq_compoundMatrix]
  have hbE : (bcirc E).PosSemidef := (isTPSD_iff_bcirc_posSemidef E).mp hE
  have hbEf : (bcircFlat E).PosSemidef := hbE.submatrix _
  let U₀ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ := hbE.isHermitian.eigenvectorUnitary
  let d₀ := hbE.isHermitian.eigenvalues
  have hspec₀ : bcirc E = U₀ * Matrix.diagonal d₀ * U₀ᴴ := by
    have h0 := hbE.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hpow₀ : (bcirc E) ^ s = U₀ * Matrix.diagonal (fun q ↦ d₀ q ^ s) * U₀ᴴ := by
    conv_lhs => rw [hspec₀]
    have hD : (Matrix.diagonal fun q ↦ (d₀ q : ℝ)).PosSemidef :=
      Matrix.PosSemidef.diagonal hbE.eigenvalues_nonneg
    rw [hD.rpow_unitary_conj hbE.isHermitian.eigenvectorUnitary.2]
    congr 1; congr 1
    exact Matrix.rpow_diagonal_ofReal hbE.eigenvalues_nonneg s
  obtain ⟨hU, hdiag⟩ := submatrix_unitary_diag finProdFinEquiv.symm
    hbE.isHermitian.eigenvectorUnitary.2
  have hd : ∀ i, 0 ≤ (d₀ ∘ finProdFinEquiv.symm) i := fun i ↦ hbE.eigenvalues_nonneg _
  have hbc : bcircFlat (tRpow E s) = (bcircFlat E) ^ s := by
    simp only [bcircFlat, bcirc_tRpow, hpow₀]; rw [hdiag]
    have hD : (Matrix.diagonal fun i ↦ ((d₀ ∘ finProdFinEquiv.symm) i : ℝ)).PosSemidef :=
      Matrix.PosSemidef.diagonal hd
    have hspec1 : (bcirc E).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
        U₀.submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
          Matrix.diagonal (d₀ ∘ finProdFinEquiv.symm) *
          (U₀.submatrix finProdFinEquiv.symm finProdFinEquiv.symm)ᴴ := by
      rw [hspec₀]; exact hdiag d₀
    conv_rhs => rw [hspec1, hD.rpow_unitary_conj hU]
    congr 1; congr 1; exact (Matrix.rpow_diagonal_ofReal hd s).symm
  rw [hbc, compoundMatrix_rpow_of_posSemidef k hbEf hs]

/-- Compound tensor commutes with the tensor modulus: `C_k(|A|) = |C_k(A)|`. -/
theorem tCompound_tAbs {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (A : Tensor3 m m p 𝕜) :
    let : DecidableEq (Fin k ↪o Fin (p * m)) := Classical.decEq _
    tCompound k (tAbs A) = CFC.abs (tCompound k A) := by
  classical
  rw [tCompound_eq_compoundMatrix, tCompound_eq_compoundMatrix]
  have hpsd_abs : (Matrix.compoundMatrix k (bcircFlat (tAbs A))).PosSemidef := by
    have h2 : (bcircFlat (tAbs A)).PosSemidef := by
      simpa only [bcircFlat, bcirc_tAbs] using (Matrix.posSemidef_abs (bcirc A)).submatrix _
    exact h2.compoundMatrix_posSemidef k
  have hsq : Matrix.compoundMatrix k (bcircFlat (tAbs A)) *
      Matrix.compoundMatrix k (bcircFlat (tAbs A)) =
      (Matrix.compoundMatrix k (bcircFlat A))ᴴ * Matrix.compoundMatrix k (bcircFlat A) := by
    have h1 : tAbs A ⋆ₜ tAbs A = tConjTranspose A ⋆ₜ A := bcirc_injective <| by
      rw [bcirc_tMul, bcirc_tMul, bcirc_tAbs, bcirc_tConjTranspose, Matrix.abs_mul_self]
    rw [← Matrix.compoundMatrix_mul, ← bcircFlat_tMul, h1, bcircFlat_tMul,
      Matrix.compoundMatrix_mul, bcircFlat_conjTranspose, Matrix.compoundMatrix_conjTranspose]
  change Matrix.compoundMatrix k (bcircFlat (tAbs A)) =
    CFC.sqrt (star (Matrix.compoundMatrix k (bcircFlat A)) * Matrix.compoundMatrix k (bcircFlat A))
  rw [Matrix.star_eq_conjTranspose, ← hsq, eq_comm]
  exact CFC.sqrt_mul_self _ hpsd_abs.nonneg

/-- For a TPD tensor `E` and `z : ℂ`, `C_k(E^z) = (C_k(E))^z`. -/
theorem IsTPD.tCompound_tCpow {m p : ℕ} [NeZero p] {E : Tensor3 m m p ℝ} (hE : IsTPD E)
    (k : ℕ) [DecidableEq (Fin k ↪o Fin (p * m))] (z : ℂ) :
    tCompound k (tCpow E z) = NormedSpace.exp (z • cfc Real.log (tCompound k (tToComplex E))) := by
  rw [tCompound_eq_compoundMatrix, tCompound_eq_compoundMatrix]
  have hB₀ : (bcirc (tToComplex E)).PosDef := (isTPD_iff_bcirc_toComplex_posDef E).mp hE
  let U₀ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := hB₀.isHermitian.eigenvectorUnitary
  let d₀ := hB₀.isHermitian.eigenvalues
  have hspec₀ : bcirc (tToComplex E) = U₀ * Matrix.diagonal (fun q ↦ (d₀ q : ℂ)) * U₀ᴴ := by
    have h0 := hB₀.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hlog₀ : cfc Real.log (bcirc (tToComplex E)) =
      U₀ * Matrix.diagonal (fun q ↦ (Real.log (d₀ q) : ℂ)) * U₀ᴴ := by
    rw [hB₀.isHermitian.cfc_eq Real.log, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hexp₀ : bcirc (tCpow E z) =
      U₀ * Matrix.diagonal (fun q ↦ Complex.exp (z * Real.log (d₀ q))) * U₀ᴴ := by
    rw [bcirc_tCpow, hlog₀, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    have hU₀_inv : U₀⁻¹ = U₀ᴴ := Matrix.inv_eq_right_inv (by
      simpa [U₀, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hB₀.isHermitian.eigenvectorUnitary.2)
    have hconj := Matrix.exp_conj U₀ (Matrix.diagonal (z • fun q ↦ (Real.log (d₀ q) : ℂ)))
      (Unitary.isUnit_coe (U := hB₀.isHermitian.eigenvectorUnitary))
    have hexp_d : NormedSpace.exp (z • fun q ↦ (Real.log (d₀ q) : ℂ)) =
        fun q ↦ Complex.exp (z * Real.log (d₀ q)) :=
      funext fun q ↦ by rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
    rw [hU₀_inv] at hconj; rw [hconj, Matrix.exp_diagonal, hexp_d]
  obtain ⟨hU, hdiag⟩ := submatrix_unitary_diag finProdFinEquiv.symm
    hB₀.isHermitian.eigenvectorUnitary.2
  let U := U₀.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  let d := d₀ ∘ finProdFinEquiv.symm
  have hd_pos : ∀ i, 0 < d i := fun i ↦ hB₀.eigenvalues_pos _
  have hdiag_spec : ∀ (μ : Fin (p * m) → ℂ) (M : Matrix (Fin (p * m)) (Fin (p * m)) ℂ),
      M = U * Matrix.diagonal μ * Uᴴ →
      Matrix.compoundMatrix k M = Matrix.compoundMatrix k U *
        Matrix.diagonal (fun I : Fin k ↪o Fin (p * m) ↦ ∏ i : Fin k, μ (I i)) *
        (Matrix.compoundMatrix k U)ᴴ := fun μ M hM ↦ by
    conv_lhs => rw [hM]; rw [Matrix.compoundMatrix_mul, Matrix.compoundMatrix_mul,
      ← Matrix.compoundMatrix_conjTranspose, Matrix.compoundMatrix_diagonal]
  have hCU : Matrix.compoundMatrix k U ∈ Matrix.unitaryGroup (Fin k ↪o Fin (p * m)) ℂ :=
    Matrix.compoundMatrix_mem_unitaryGroup k hU
  have hCUinv : (Matrix.compoundMatrix k U)⁻¹ = (Matrix.compoundMatrix k U)ᴴ :=
    Matrix.inv_eq_right_inv
      (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hCU)
  have hC_spec : Matrix.compoundMatrix k (bcircFlat (tToComplex E)) = Matrix.compoundMatrix k U *
      Matrix.diagonal (fun I : Fin k ↪o Fin (p * m) ↦ ((∏ i : Fin k, d (I i) : ℝ) : ℂ)) *
      (Matrix.compoundMatrix k U)ᴴ := by
    have h1 : bcircFlat (tToComplex E) = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
      simp only [bcircFlat, hspec₀]; exact hdiag (fun q ↦ (d₀ q : ℂ))
    simpa only [Complex.ofReal_prod] using hdiag_spec _ _ h1
  have hC_psd : (Matrix.compoundMatrix k (bcircFlat (tToComplex E))).PosSemidef :=
    (hB₀.posSemidef.submatrix _).compoundMatrix_posSemidef k
  have hlogC : cfc Real.log (Matrix.compoundMatrix k (bcircFlat (tToComplex E))) =
      Matrix.compoundMatrix k U * Matrix.diagonal (fun I : Fin k ↪o Fin (p * m) ↦
        (Real.log (∏ i : Fin k, d (I i)) : ℂ)) * (Matrix.compoundMatrix k U)ᴴ := by
    let Uk := Matrix.compoundMatrix k U
    let Dlog := Matrix.diagonal (fun I : Fin k ↪o Fin (p * m) ↦
      (Real.log (∏ i : Fin k, d (I i)) : ℂ))
    have hUk' : Ukᴴ * Uk = 1 :=
      by simpa [Uk, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hCU
    have hUU' : Uk * Ukᴴ = 1 :=
      by simpa [Uk, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hCU
    have hmul_eig : ∀ (μ : Fin k ↪o Fin (p * m) → ℂ) (I : Fin k ↪o Fin (p * m)),
        (Uk * Matrix.diagonal μ * Ukᴴ) *ᵥ (Uk *ᵥ Pi.single I 1) =
          μ I • (Uk *ᵥ Pi.single I 1) := fun μ I ↦ by
      have hsmul : Pi.single I (μ I * (1 : ℂ)) = μ I • Pi.single I (1 : ℂ) := by
        ext J; by_cases h : J = I <;> simp [h]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Uk * Matrix.diagonal μ) Ukᴴ Uk,
        hUk', Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, hsmul,
        Matrix.mulVec_smul]
    have hlog_eig : ∀ I : Fin k ↪o Fin (p * m),
        (cfc Real.log (Matrix.compoundMatrix k (bcircFlat (tToComplex E)))).toEuclideanLin
          ((EuclideanSpace.equiv _ ℂ).symm (Uk *ᵥ Pi.single I 1)) =
          (Uk * Dlog * Ukᴴ).toEuclideanLin
            ((EuclideanSpace.equiv _ ℂ).symm (Uk *ᵥ Pi.single I 1)) := fun I ↦ by
      have hCk : (Matrix.compoundMatrix k (bcircFlat (tToComplex E))).toEuclideanLin
            ((EuclideanSpace.equiv _ ℂ).symm (Uk *ᵥ Pi.single I 1)) =
          ((∏ i : Fin k, d (I i) : ℝ) : ℂ) •
            ((EuclideanSpace.equiv _ ℂ).symm (Uk *ᵥ Pi.single I 1)) := by
        have h1 := hmul_eig (fun I ↦ ((∏ i : Fin k, d (I i) : ℝ) : ℂ)) I
        dsimp only [Uk] at h1; rw [← hC_spec] at h1; exact congr_arg _ h1
      rw [hC_psd.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log hCk]
      have h2 := hmul_eig (fun I ↦ (Real.log (∏ i : Fin k, d (I i)) : ℂ)) I
      ext J; exact (congr_fun h2 J).symm
    apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
    have hx : x = ∑ I : Fin k ↪o Fin (p * m),
        ((Ukᴴ *ᵥ x.ofLp) I) • (EuclideanSpace.equiv _ ℂ).symm (Uk *ᵥ Pi.single I 1) := by
      have hvec : x.ofLp = ∑ I, (Ukᴴ *ᵥ x.ofLp) I • (Uk *ᵥ Pi.single I (1 : ℂ)) := by
        calc x.ofLp = (Uk * Ukᴴ) *ᵥ x.ofLp := by rw [hUU', Matrix.one_mulVec]
          _ = Uk *ᵥ (∑ I, (Ukᴴ *ᵥ x.ofLp) I • Pi.single I (1 : ℂ)) := by
              rw [← Matrix.mulVec_mulVec]; congr 1
              ext J; simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ I, (Ukᴴ *ᵥ x.ofLp) I • (Uk *ᵥ Pi.single I (1 : ℂ)) := by
              rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun I _ ↦ Matrix.mulVec_smul _ _ _
      ext J; simpa [Finset.sum_apply] using congr_fun hvec J
    conv_lhs => rw [hx]; simp only [map_sum, map_smul]
    conv_rhs => rw [hx]; simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun I _ ↦ congrArg _ (hlog_eig I)
  have hexpC : NormedSpace.exp
      (z • cfc Real.log (Matrix.compoundMatrix k (bcircFlat (tToComplex E)))) =
      Matrix.compoundMatrix k U * Matrix.diagonal (fun I : Fin k ↪o Fin (p * m) ↦
        Complex.exp (z * Real.log (∏ i : Fin k, d (I i)))) * (Matrix.compoundMatrix k U)ᴴ := by
    rw [hlogC, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    have hconj := Matrix.exp_conj (Matrix.compoundMatrix k U)
      (Matrix.diagonal (z • fun I ↦ (Real.log (∏ i : Fin k, d (I i)) : ℂ)))
      (Unitary.isUnit_coe (U := (⟨Matrix.compoundMatrix k U, hCU⟩ : Matrix.unitaryGroup _ ℂ)))
    have hexp_d : NormedSpace.exp (z • fun I : Fin k ↪o Fin (p * m) ↦
        (Real.log (∏ i : Fin k, d (I i)) : ℂ)) =
        fun I ↦ Complex.exp (z * Real.log (∏ i : Fin k, d (I i))) :=
      funext fun I ↦ by rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
    rw [hCUinv] at hconj; rw [hconj, Matrix.exp_diagonal, hexp_d]
  have hpow_flat : bcircFlat (tCpow E z) =
      U * Matrix.diagonal (fun i ↦ Complex.exp (z * Real.log (d i))) * Uᴴ := by
    simp only [bcircFlat, hexp₀]; exact hdiag (fun q ↦ Complex.exp (z * Real.log (d₀ q)))
  rw [hdiag_spec _ _ hpow_flat, hexpC]; congr 2; congr 1; ext I
  rw [Real.log_prod (fun i _ ↦ (hd_pos (I i)).ne'), Complex.ofReal_sum, Finset.mul_sum,
    Complex.exp_sum]

/-- Operator norm of `tCompound k A` equals `∏_{j < k} σ_j(bcirc A)` for `k ≤ p * n`. -/
theorem tCompound_l2_opNorm {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * n))] (hk_n : k ≤ p * n) (A : Tensor3 m n p 𝕜) :
    ‖tCompound k A‖ = ∏ j : Fin k, (bcirc A).toEuclideanLin.singularValues j := by
  classical
  have hsq : ‖tCompound k A‖ ^ 2 =
      (∏ j : Fin k, (bcirc A).toEuclideanLin.singularValues j) ^ 2 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self (tCompound k A)]
    have hconj : (tCompound k A)ᴴ = tCompound k (tConjTranspose A) := by
      rw [tCompound, tCompound, bcircFlat_conjTranspose]
      exact compoundMatrix_rect_conjTranspose k (bcircFlat A)
    have hgram_eq : (tCompound k A)ᴴ * tCompound k A =
        Matrix.compoundMatrix k ((bcircFlat A)ᴴ * bcircFlat A) := by
      rw [hconj, ← tCompound_tMul, tCompound_eq_compoundMatrix, bcircFlat_tMul,
        bcircFlat_conjTranspose]
    let G : Matrix (Fin (p * n)) (Fin (p * n)) 𝕜 := (bcircFlat A)ᴴ * bcircFlat A
    have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    rw [hgram_eq, hG.l2_opNorm_compoundMatrix (by simpa using hk_n), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (Matrix.isHermitian_conjTranspose_mul_self (bcircFlat A)).eigenvalues₀
      ⟨j.val, lt_of_lt_of_le j.isLt (by simpa using hk_n)⟩ = _
    rw [← sq_singularValues_toEuclideanLin_eq_eigenvalues₀]; congr 1
    let eM := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (finProdFinEquiv (m := p) (n := m))
    let eN := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (finProdFinEquiv (m := p) (n := n))
    have hlin : (bcircFlat A).toEuclideanLin =
        (eM : EuclideanSpace 𝕜 (Fin p × Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (p * m))) ∘ₗ
          (bcirc A).toEuclideanLin ∘ₗ
          (eN.symm : EuclideanSpace 𝕜 (Fin (p * n)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin p × Fin n)) := by
      ext x i
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, bcircFlat, Matrix.mulVec, dotProduct,
        eM, eN, LinearIsometryEquiv.piLpCongrLeft_symm, Matrix.submatrix_apply]
      exact (Fintype.sum_equiv (finProdFinEquiv (m := p) (n := n)) _ _ fun q ↦ by simp).symm
    rw [hlin, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  exact (sq_eq_sq₀ (norm_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ LinearMap.singularValues_nonneg _ _)).mp hsq

end CompoundTensors
/-! ### 4. Ky Fan Inequality for Sums of Tensors (Lemma 10) -/
section KyFanSumInequality
private lemma convexOn_univ_max_zero_rpow {s : ℝ} (hs : 1 ≤ s) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max 0 t) ^ s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmax : max 0 (a * x + b * y) ≤ a * max 0 x + b * max 0 y := max_le
    (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  calc (max 0 (a * x + b * y)) ^ s
      ≤ (a * max 0 x + b * max 0 y) ^ s := Real.rpow_le_rpow (le_max_left _ _) hmax (by linarith)
    _ ≤ a * (max 0 x) ^ s + b * (max 0 y) ^ s :=
        (convexOn_rpow hs).2 (le_max_left 0 x) (le_max_left 0 y) ha hb hab

/-- Matrix Ky Fan inequality for powers `s ≥ 1` of sums of matrices. -/
theorem kyFanSum_rpow_sum_le {α β 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    [DecidableEq β] {N : ℕ} (M : Fin N → Matrix α β 𝕜) (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ∑ j ∈ Finset.range k, ((∑ i, M i).toEuclideanLin.singularValues j) ^ s ≤
      (N : ℝ) ^ (s - 1) *
        ∑ i : Fin N, ∑ j ∈ Finset.range k, ((M i).toEuclideanLin.singularValues j) ^ s := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Real.zero_rpow (by linarith : s ≠ 0)]
  have hky : ∀ r : ℕ, ∑ j ∈ Finset.range r, (∑ i, M i).toEuclideanLin.singularValues j ≤
      ∑ j ∈ Finset.range r, ∑ i : Fin N, (M i).toEuclideanLin.singularValues j := fun r ↦ by
    rw [Finset.sum_comm]
    have hlin : (∑ i : Fin N, M i).toEuclideanLin = ∑ i : Fin N, (M i).toEuclideanLin := by
      simp [map_sum]
    rw [← LinearMap.kyFanSum_def, hlin]; clear hlin
    induction Finset.univ (α := Fin N) using Finset.induction_on with
    | empty => simp [LinearMap.kyFanSum_def]
    | @insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact ((M i).toEuclideanLin.kyFanSum_add_le _ r).trans
          (add_le_add (by simp [LinearMap.kyFanSum_def]) ih)
  let x : Fin k → ℝ := fun j ↦ (∑ i, M i).toEuclideanLin.singularValues j
  let y : Fin k → ℝ := fun j ↦ ∑ i : Fin N, (M i).toEuclideanLin.singularValues j
  have hsum_lt : ∀ (f : ℕ → ℝ) (r : ℕ),
      (∑ j : Fin k with j.val < r, f j.val) = ∑ j ∈ Finset.range (min r k), f j := fun f r ↦ by
    rcases le_or_gt r k with hrk | hrk
    · rw [min_eq_left hrk]; exact Finset.sum_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hrk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩) (fun _ _ ↦ rfl)
    · rw [min_eq_right hrk.le, Finset.filter_true_of_mem fun j _ ↦ lt_trans j.isLt hrk]
      exact Fin.sum_univ_eq_sum_range f k
  have hprefix : ∀ r, TauCeti.prefixSum r x ≤ TauCeti.prefixSum r y := fun r ↦ by
    simp only [TauCeti.prefixSum_def]
    change (∑ j : Fin k with j.val < r, (∑ i, M i).toEuclideanLin.singularValues j.val) ≤
      (∑ j : Fin k with j.val < r, ∑ i : Fin N, (M i).toEuclideanLin.singularValues j.val)
    rw [hsum_lt (fun j ↦ (∑ i, M i).toEuclideanLin.singularValues j) r,
      hsum_lt (fun j ↦ ∑ i : Fin N, (M i).toEuclideanLin.singularValues j) r]
    exact hky (min r k)
  let φ : ℝ → ℝ := fun t ↦ (max 0 t) ^ s
  have hstep1 := TauCeti.sum_map_le_of_prefixSum_le
    (fun a b hab ↦ (∑ i, M i).toEuclideanLin.singularValues_antitone hab) hprefix
    (convexOn_univ_max_zero_rpow hs)
    (fun a b hab ↦ Real.rpow_le_rpow (le_max_left 0 a) (max_le_max_left 0 hab) (by linarith))
  have hφx : ∑ j : Fin k, φ (x j) =
      ∑ j ∈ Finset.range k, ((∑ i, M i).toEuclideanLin.singularValues j) ^ s := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ((∑ i, M i).toEuclideanLin.singularValues j) ^ s) k]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [φ, x, max_eq_right (LinearMap.singularValues_nonneg _ _)]
  have hφy : ∑ j : Fin k, φ (y j) =
      ∑ j ∈ Finset.range k, (∑ i : Fin N, (M i).toEuclideanLin.singularValues j) ^ s := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j ↦ (∑ i : Fin N, (M i).toEuclideanLin.singularValues j) ^ s) k]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [φ, y, max_eq_right (Finset.sum_nonneg fun i _ ↦ LinearMap.singularValues_nonneg _ _)]
  rw [hφx, hφy] at hstep1; refine hstep1.trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hjens := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin N ↦ (N : ℝ)⁻¹)
    (fun i ↦ (M i).toEuclideanLin.singularValues j) (fun _ _ ↦ inv_nonneg.mpr hNpos.le)
    (by simp [hNpos.ne']) (fun i _ ↦ LinearMap.singularValues_nonneg _ _) hs
  have hlhs : (∑ i : Fin N, (N : ℝ)⁻¹ * (M i).toEuclideanLin.singularValues j) ^ s =
      (N : ℝ) ^ (-s) * (∑ i : Fin N, (M i).toEuclideanLin.singularValues j) ^ s := by
    rw [← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hNpos.le)
      (Finset.sum_nonneg fun i _ ↦ LinearMap.singularValues_nonneg _ _),
      Real.inv_rpow hNpos.le, Real.rpow_neg hNpos.le]
  rw [hlhs, ← Finset.mul_sum] at hjens
  calc (∑ i : Fin N, (M i).toEuclideanLin.singularValues j) ^ s
      = (N : ℝ) ^ s * ((N : ℝ) ^ (-s) * (∑ i : Fin N, (M i).toEuclideanLin.singularValues j) ^ s) :=
          by rw [← mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (N : ℝ) ^ s * ((N : ℝ)⁻¹ * ∑ i : Fin N, (M i).toEuclideanLin.singularValues j ^ s) :=
          mul_le_mul_of_nonneg_left hjens (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (s - 1) * ∑ i : Fin N, (M i).toEuclideanLin.singularValues j ^ s := by
          rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hNpos, sub_eq_add_neg]

private lemma tKyFanNorm_tRpow_tAbs {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3 m m p 𝕜) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    tKyFanNorm k (tRpow (tAbs C) s) =
      ∑ j ∈ Finset.range k, ((bcirc C).toEuclideanLin.singularValues j) ^ s := by
  rw [tKyFanNorm, LinearMap.kyFanSum_def, bcirc_tRpow, bcirc_tAbs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j < Fintype.card (Fin p × Fin m)
  · rw [Matrix.singularValues_toEuclideanLin_of_posSemidef
        (Matrix.posSemidef_rpow (CFC.abs (bcirc C)) s) ⟨j, hj⟩,
      (Matrix.posSemidef_abs (bcirc C)).eigenvalues₀_rpow hs]
    exact congrArg (· ^ s)
      (Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs (bcirc C) ⟨j, hj⟩).symm
  · have hj' : Fintype.card (Fin p × Fin m) ≤ j := le_of_not_gt hj
    rw [LinearMap.singularValues_of_finrank_le _ (by simpa [finrank_euclideanSpace] using hj'),
      LinearMap.singularValues_of_finrank_le _ (by simpa [finrank_euclideanSpace] using hj'),
      Real.zero_rpow hs.ne']
/-- Ky Fan norm inequality for `s ≥ 1` powers of sums of tensors:
`‖ |∑ i, C i|^s ‖_{(k)} ≤ N^{s - 1} ∑ i, ‖ |C i|^s ‖_{(k)}`. -/
theorem tKyFanNorm_sum_rpow_le {m p N : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Fin N → Tensor3 m m p 𝕜) (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    tKyFanNorm k (tRpow (tAbs (∑ i : Fin N, C i)) s) ≤
      (N : ℝ) ^ (s - 1) * ∑ i : Fin N, tKyFanNorm k (tRpow (tAbs (C i)) s) := by
  have hs_pos : 0 < s := by linarith
  rw [tKyFanNorm_tRpow_tAbs _ k hs_pos]; simp_rw [tKyFanNorm_tRpow_tAbs _ k hs_pos]
  have hbc : bcirc (∑ i : Fin N, C i) = ∑ i : Fin N, bcirc (C i) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [bcirc_apply, Matrix.sum_apply, Finset.sum_apply]
  rw [hbc]; exact kyFanSum_rpow_sum_le (fun i ↦ bcirc (C i)) k hs
end KyFanSumInequality
end Papers.arxiv_2109_13831
