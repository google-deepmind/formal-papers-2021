module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Chen, Thomas Trogdon, Shashanka
   Ubaru, "Analysis of stochastic Lanczos quadrature for spectrum approximation",
   arXiv:2105.06595 (v2), https://arxiv.org/abs/2105.06595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2105_06595.Defs

/-!
# Three-Term Lanczos Algorithm, Arnoldi Bridge, Ritz Values, and SLQ Estimator

Exact three-term Lanczos recurrence (`lanczosStep`, `lanczosVec`, `lanczosTilde`, `lanczosAlpha`,
`lanczosBeta`, `lanczosMatrix`), equivalence with Arnoldi (`lanczosVec_eq_arnoldiVec`,
`lanczosMatrix_eq_arnoldiH`), symmetry of the tridiagonal output (`isHermitian_lanczosMatrix`),
Ritz values/weights (`ritzValues`, `ritzWeights`), and the SLQ estimator (`slqEstimate`) for
`arXiv:2105.06595v2`, formalized under standard Lean axioms.

## Source correspondence

- `lanczos_spec_body.tex` Section 1.1 & Algorithm 1 (lines 85–106) and Section 2 & Algorithm 2
  (lines 219–263).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2105_06595

section LanczosAndSLQ

/-- Internal state `(q_{r-1}, q_r, β_{r-1})` of the three-term Lanczos recurrence. -/
structure LanczosStep {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) where
  /-- Previous Lanczos vector `q_{r-1}`. -/
  qPrev : EuclideanSpace ℝ I
  /-- Current Lanczos vector `q_r`. -/
  qCurr : EuclideanSpace ℝ I
  /-- Previous subdiagonal entry `β_{r-1}`. -/
  betaPrev : ℝ

/-- Recursive step generator for the three-term Lanczos recurrence. -/
noncomputable def lanczosStep {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) : ℕ → LanczosStep A v
  | 0 => ⟨0, (‖v‖ : ℝ)⁻¹ • v, 0⟩
  | r + 1 =>
    let s := lanczosStep A v r
    let w := A.toEuclideanLin s.qCurr - s.betaPrev • s.qPrev
    let alpha := inner ℝ w s.qCurr
    let tilde := w - alpha • s.qCurr
    let beta := ‖tilde‖
    ⟨s.qCurr, beta⁻¹ • tilde, beta⟩

/-- The $r$-th Lanczos vector $q_r$ ($0$-based indexing, with $q_0 = \|v\|^{-1} v$). -/
noncomputable def lanczosVec {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) : EuclideanSpace ℝ I :=
  (lanczosStep A v r).qCurr

/-- The unnormalized Lanczos vector $\tilde{q}_{r+1}$ produced at iteration $r$. -/
noncomputable def lanczosTilde {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) : EuclideanSpace ℝ I :=
  let s := lanczosStep A v r
  let w := A.toEuclideanLin s.qCurr - s.betaPrev • s.qPrev
  w - inner ℝ w s.qCurr • s.qCurr

/-- The $r$-th diagonal entry $\alpha_r$ produced at iteration $r$ of the Lanczos algorithm. -/
noncomputable def lanczosAlpha {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) : ℝ :=
  let s := lanczosStep A v r
  inner ℝ (A.toEuclideanLin s.qCurr - s.betaPrev • s.qPrev) s.qCurr

/-- The $r$-th off-diagonal entry $\beta_r = \|\tilde{q}_{r+1}\|$ produced at iteration $r$. -/
noncomputable def lanczosBeta {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) : ℝ :=
  ‖lanczosTilde A v r‖

/-- Initial Lanczos vector $q_0 = \|v\|^{-1} v$. -/
@[simp, grind =]
theorem lanczosVec_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    lanczosVec A v 0 = (‖v‖ : ℝ)⁻¹ • v := by
  rfl

/-- Stepwise Lanczos vector update $q_{r+1} = \beta_r^{-1} \tilde{q}_{r+1}$. -/
@[simp, grind =]
theorem lanczosVec_succ {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosVec A v (r + 1) = (lanczosBeta A v r)⁻¹ • lanczosTilde A v r := by
  rfl

/-- Stepwise Lanczos off-diagonal entry $\beta_r = \|\tilde{q}_{r+1}\|$. -/
theorem lanczosBeta_def {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosBeta A v r = ‖lanczosTilde A v r‖ := by
  rfl

/-- Initial diagonal entry $\alpha_0 = \langle A q_0, q_0 \rangle$. -/
@[simp]
theorem lanczosAlpha_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    lanczosAlpha A v 0 = inner ℝ (A.toEuclideanLin (lanczosVec A v 0)) (lanczosVec A v 0) := by
  simp [lanczosAlpha, lanczosStep, lanczosVec]

/-- Stepwise diagonal entry $\alpha_{r+1} = \langle A q_{r+1} - \beta_r q_r, q_{r+1} \rangle$. -/
@[simp]
theorem lanczosAlpha_succ {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosAlpha A v (r + 1) =
      inner ℝ (A.toEuclideanLin (lanczosVec A v (r + 1)) - lanczosBeta A v r • lanczosVec A v r)
        (lanczosVec A v (r + 1)) := by
  rfl

/-- Initial unnormalized residual $\tilde{q}_1 = A q_0 - \alpha_0 q_0$. -/
@[simp]
theorem lanczosTilde_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    lanczosTilde A v 0 =
      A.toEuclideanLin (lanczosVec A v 0) - lanczosAlpha A v 0 • lanczosVec A v 0 := by
  simp [lanczosTilde, lanczosAlpha, lanczosStep, lanczosVec]

/-- Stepwise unnormalized residual
$\tilde{q}_{r+2} = A q_{r+1} - \beta_r q_r - \alpha_{r+1} q_{r+1}$. -/
@[simp]
theorem lanczosTilde_succ {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosTilde A v (r + 1) =
      A.toEuclideanLin (lanczosVec A v (r + 1)) - lanczosBeta A v r • lanczosVec A v r -
        lanczosAlpha A v (r + 1) • lanczosVec A v (r + 1) := by
  rfl

/-- The $k \times k$ symmetric tridiagonal matrix $[\mathbf{T}]_{:k,:k}$ produced by $k$ steps
of the Lanczos algorithm on $(A, v)$. -/
noncomputable def lanczosMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j : Fin k ↦
    if (i : ℕ) = j then lanczosAlpha A v i
    else if (i : ℕ) + 1 = j then lanczosBeta A v i
    else if (j : ℕ) + 1 = i then lanczosBeta A v j
    else 0

/-- Definitional unfolding of `lanczosMatrix`. -/
theorem lanczosMatrix_def {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosMatrix A v k = Matrix.of fun i j : Fin k ↦
      if (i : ℕ) = j then lanczosAlpha A v i
      else if (i : ℕ) + 1 = j then lanczosBeta A v i
      else if (j : ℕ) + 1 = i then lanczosBeta A v j
      else 0 := by
  rfl

/-- Entrywise evaluation of `lanczosMatrix`. -/
@[simp, grind =]
theorem lanczosMatrix_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (k : ℕ) (i j : Fin k) :
    lanczosMatrix A v k i j =
      if (i : ℕ) = j then lanczosAlpha A v i
      else if (i : ℕ) + 1 = j then lanczosBeta A v i
      else if (j : ℕ) + 1 = i then lanczosBeta A v j
      else 0 := by
  rfl

private lemma mgsRes_zero_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (q : Fin j → E) (k : Fin (j + 1)) :
    InnerProductSpace.mgsRes ℝ q 0 k = 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [InnerProductSpace.mgsRes_succ, InnerProductSpace.mgsCoeff_def, ih, inner_zero_right,
      zero_smul, sub_zero]

private lemma arnoldiRes_eq_zero_of_arnoldiVec_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) {r : ℕ}
    (hr : Matrix.arnoldiVec A v r = 0) : Matrix.arnoldiRes A v r = 0 := by
  rw [Matrix.arnoldiRes_def, hr, map_zero, InnerProductSpace.mgsFinalRes_def]
  exact mgsRes_zero_right _ _

private lemma orthonormal_arnoldiVec_of_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    ∀ r : ℕ, Matrix.arnoldiVec A v r ≠ 0 →
      Orthonormal ℝ (fun s : Fin (r + 1) ↦ Matrix.arnoldiVec A v s)
  | 0, h0 => by
    have hv : v ≠ 0 := fun h ↦ h0 (by simp [h])
    refine ⟨fun s ↦ ?_, fun s t hst ↦ absurd (Fin.ext (by omega)) hst⟩
    fin_cases s; change ‖Matrix.arnoldiVec A v 0‖ = 1
    rw [Matrix.arnoldiVec_zero]; exact norm_smul_inv_norm hv
  | r + 1, hr1 => by
    have hres_ne : Matrix.arnoldiRes A v r ≠ 0 := fun h ↦
      hr1 (by rw [Matrix.arnoldiVec_succ, h, smul_zero])
    have hr_ne : Matrix.arnoldiVec A v r ≠ 0 := fun h ↦
      hres_ne (arnoldiRes_eq_zero_of_arnoldiVec_eq_zero A v h)
    have hq := orthonormal_arnoldiVec_of_ne_zero A v r hr_ne
    have hnorm : ‖Matrix.arnoldiVec A v (r + 1)‖ = 1 := by
      rw [Matrix.arnoldiVec_succ, Matrix.arnoldiSubdiag_def]; exact norm_smul_inv_norm hres_ne
    have horth : ∀ s : Fin (r + 1),
        inner ℝ (Matrix.arnoldiVec A v s) (Matrix.arnoldiVec A v (r + 1)) = 0 := fun s ↦ by
      rw [Matrix.arnoldiVec_succ, inner_smul_right, Matrix.arnoldiRes_def,
        InnerProductSpace.inner_mgsFinalRes_eq_zero hq _ s, mul_zero]
    refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_⟩
    · cases s using Fin.lastCases with
      | last => exact hnorm
      | cast s' => exact hq.1 s'
    · cases s using Fin.lastCases with
      | last =>
        cases t using Fin.lastCases with
        | last => exact absurd rfl hst
        | cast t' => rw [real_inner_comm]; exact horth t'
      | cast s' =>
        cases t using Fin.lastCases with
        | last => exact horth s'
        | cast t' => exact hq.2 (fun h ↦ hst (congrArg Fin.castSucc h))

private lemma pairwise_inner_arnoldiVec {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    Pairwise fun s t : ℕ ↦ inner ℝ (Matrix.arnoldiVec A v s) (Matrix.arnoldiVec A v t) = 0 := by
  intro s t hst
  by_cases hs : Matrix.arnoldiVec A v s = 0
  · simp [hs]
  · by_cases ht : Matrix.arnoldiVec A v t = 0
    · simp [ht]
    · rcases lt_or_gt_of_ne hst with h | h
      · exact (orthonormal_arnoldiVec_of_ne_zero A v t ht).2
          (show (⟨s, Nat.lt_succ_of_lt h⟩ : Fin (t + 1)) ≠ Fin.last t from Fin.ne_of_val_ne h.ne)
      · exact (orthonormal_arnoldiVec_of_ne_zero A v s hs).2
          (show Fin.last s ≠ (⟨t, Nat.lt_succ_of_lt h⟩ : Fin (s + 1)) from Fin.ne_of_val_ne h.ne')

private lemma arnoldiColCoeff_eq_inner {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (r : ℕ) (s : Fin (r + 1)) :
    Matrix.arnoldiColCoeff A v r s =
      inner ℝ (Matrix.arnoldiVec A v s) (A.toEuclideanLin (Matrix.arnoldiVec A v r)) := by
  rw [Matrix.arnoldiColCoeff_def]
  exact InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal
    (fun {a b} hab ↦ pairwise_inner_arnoldiVec A v (Fin.val_ne_of_ne hab)) _ s

private lemma inner_arnoldiVec_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) {s r : ℕ} (hsr : s < r) :
    inner ℝ (Matrix.arnoldiVec A v s) (A.toEuclideanLin (Matrix.arnoldiVec A v r)) =
      if s + 1 = r then Matrix.arnoldiSubdiag A v s else 0 := by
  have hsymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [← hsymm (Matrix.arnoldiVec A v s) (Matrix.arnoldiVec A v r),
    Matrix.toEuclideanLin_arnoldiVec_eq A v s, inner_add_left, sum_inner]
  have hsum0 : ∑ t : Fin (s + 1),
      inner ℝ (Matrix.arnoldiColCoeff A v s t • Matrix.arnoldiVec A v t)
        (Matrix.arnoldiVec A v r) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      rw [inner_smul_left, starRingEnd_apply, star_trivial,
        pairwise_inner_arnoldiVec A v (by omega : (t : ℕ) ≠ r), mul_zero]
  rw [hsum0, zero_add, inner_smul_left, starRingEnd_apply, star_trivial]
  split_ifs with h
  · subst h
    by_cases hq : Matrix.arnoldiVec A v (s + 1) = 0
    · have hsub0 : Matrix.arnoldiSubdiag A v s = 0 := by
        by_contra hne
        have hres0 : Matrix.arnoldiRes A v s = 0 := by
          by_contra hres
          have hnorm1 : ‖(Matrix.arnoldiSubdiag A v s : ℝ)⁻¹ • Matrix.arnoldiRes A v s‖ = 1 := by
            rw [Matrix.arnoldiSubdiag_def]; exact norm_smul_inv_norm hres
          have hvec0 : (Matrix.arnoldiSubdiag A v s : ℝ)⁻¹ • Matrix.arnoldiRes A v s = 0 := by
            simpa [Matrix.arnoldiVec_succ] using hq
          rw [hvec0, norm_zero] at hnorm1
          exact zero_ne_one hnorm1
        exact hne (by rw [Matrix.arnoldiSubdiag_def, hres0, norm_zero])
      rw [hq, hsub0, inner_zero_left, mul_zero]
    · have hnorm : ‖Matrix.arnoldiVec A v (s + 1)‖ = 1 :=
        (orthonormal_arnoldiVec_of_ne_zero A v (s + 1) hq).1 (Fin.last (s + 1))
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]; rfl
  · rw [pairwise_inner_arnoldiVec A v h, mul_zero]

private lemma arnoldiRes_zero_eq {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    Matrix.arnoldiRes A v 0 =
      A.toEuclideanLin (Matrix.arnoldiVec A v 0) -
        inner ℝ (A.toEuclideanLin (Matrix.arnoldiVec A v 0)) (Matrix.arnoldiVec A v 0) •
          Matrix.arnoldiVec A v 0 := by
  rw [Matrix.arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
  rw [← Matrix.arnoldiColCoeff_def, arnoldiColCoeff_eq_inner, real_inner_comm]
  rfl

private lemma arnoldiRes_succ_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (m : ℕ) :
    Matrix.arnoldiRes A v (m + 1) =
      A.toEuclideanLin (Matrix.arnoldiVec A v (m + 1)) -
        Matrix.arnoldiSubdiag A v m • Matrix.arnoldiVec A v m -
        inner ℝ (A.toEuclideanLin (Matrix.arnoldiVec A v (m + 1)) -
            Matrix.arnoldiSubdiag A v m • Matrix.arnoldiVec A v m)
          (Matrix.arnoldiVec A v (m + 1)) • Matrix.arnoldiVec A v (m + 1) := by
  have hinner_orth : inner ℝ (Matrix.arnoldiVec A v m) (Matrix.arnoldiVec A v (m + 1)) = 0 :=
    pairwise_inner_arnoldiVec A v (by omega)
  have halpha : inner ℝ (A.toEuclideanLin (Matrix.arnoldiVec A v (m + 1)) -
        Matrix.arnoldiSubdiag A v m • Matrix.arnoldiVec A v m)
      (Matrix.arnoldiVec A v (m + 1)) =
      Matrix.arnoldiColCoeff A v (m + 1) (Fin.last (m + 1)) := by
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hinner_orth, mul_zero,
      sub_zero, real_inner_comm, arnoldiColCoeff_eq_inner]
    rfl
  rw [halpha, Matrix.arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlow : ∑ s : Fin m,
      InnerProductSpace.mgsCoeff ℝ (fun t : Fin (m + 2) ↦ Matrix.arnoldiVec A v t)
        (A.toEuclideanLin (Matrix.arnoldiVec A v (m + 1))) s.castSucc.castSucc •
        Matrix.arnoldiVec A v s.castSucc.castSucc = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      rw [← Matrix.arnoldiColCoeff_def, arnoldiColCoeff_eq_inner,
        inner_arnoldiVec_toEuclideanLin hA v (by simp)]
      split_ifs with h
      · have hs := s.isLt; simp at h; omega
      · rw [zero_smul]
  have hmid : InnerProductSpace.mgsCoeff ℝ (fun t : Fin (m + 2) ↦ Matrix.arnoldiVec A v t)
      (A.toEuclideanLin (Matrix.arnoldiVec A v (m + 1))) (Fin.last m).castSucc =
      Matrix.arnoldiSubdiag A v m := by
    rw [← Matrix.arnoldiColCoeff_def, arnoldiColCoeff_eq_inner,
      inner_arnoldiVec_toEuclideanLin hA v (by simp)]
    simp
  rw [hlow, zero_add, hmid, ← Matrix.arnoldiColCoeff_def, sub_add_eq_sub_sub]
  rfl

private lemma lanczosVec_and_tilde_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosVec A v r = Matrix.arnoldiVec A v r ∧ lanczosTilde A v r = Matrix.arnoldiRes A v r := by
  induction r with
  | zero =>
    have h0 : lanczosVec A v 0 = Matrix.arnoldiVec A v 0 := by
      rw [lanczosVec_zero, Matrix.arnoldiVec_zero]; rfl
    refine ⟨h0, ?_⟩
    rw [lanczosTilde_zero, lanczosAlpha_zero, h0, arnoldiRes_zero_eq]
  | succ r ih =>
    have hbeta : lanczosBeta A v r = Matrix.arnoldiSubdiag A v r := by
      rw [lanczosBeta_def, Matrix.arnoldiSubdiag_def, ih.2]
    have hvec : lanczosVec A v (r + 1) = Matrix.arnoldiVec A v (r + 1) := by
      rw [lanczosVec_succ, Matrix.arnoldiVec_succ, hbeta, ih.2]; rfl
    refine ⟨hvec, ?_⟩
    rw [lanczosTilde_succ, lanczosAlpha_succ, hvec, hbeta, ih.1, ← arnoldiRes_succ_eq hA v r]

/-- For a real symmetric matrix `A`, `lanczosVec A v r = Matrix.arnoldiVec A v r` for all `r`. -/
theorem lanczosVec_eq_arnoldiVec {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosVec A v r = Matrix.arnoldiVec A v r :=
  (lanczosVec_and_tilde_eq hA v r).1

/-- For a real symmetric matrix `A`, `lanczosTilde A v r = Matrix.arnoldiRes A v r` for all `r`. -/
theorem lanczosTilde_eq_arnoldiRes {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosTilde A v r = Matrix.arnoldiRes A v r :=
  (lanczosVec_and_tilde_eq hA v r).2

/-- For a real symmetric matrix `A`, `lanczosBeta A v r = Matrix.arnoldiSubdiag A v r` for all
`r`. -/
theorem lanczosBeta_eq_arnoldiSubdiag {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosBeta A v r = Matrix.arnoldiSubdiag A v r := by
  rw [lanczosBeta_def, Matrix.arnoldiSubdiag_def, lanczosTilde_eq_arnoldiRes hA v r]

private lemma lanczosAlpha_eq_arnoldiColCoeff {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (r : ℕ) :
    lanczosAlpha A v r = Matrix.arnoldiColCoeff A v r (Fin.last r) := by
  rw [arnoldiColCoeff_eq_inner, real_inner_comm]
  cases r with
  | zero => rw [lanczosAlpha_zero, lanczosVec_eq_arnoldiVec hA v 0]; rfl
  | succ m =>
    rw [lanczosAlpha_succ, lanczosVec_eq_arnoldiVec hA v (m + 1),
      lanczosVec_eq_arnoldiVec hA v m, inner_sub_left, inner_smul_left, starRingEnd_apply,
      star_trivial, pairwise_inner_arnoldiVec A v (by omega), mul_zero, sub_zero]
    rfl

/-- For a real symmetric matrix `A`, `lanczosMatrix A v k = Matrix.arnoldiH A v k` for all `k`. -/
theorem lanczosMatrix_eq_arnoldiH {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosMatrix A v k = Matrix.arnoldiH A v k := by
  ext i j
  rw [lanczosMatrix_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · rw [ite_eq_right fun h ↦ absurd h hij.ne,
      Matrix.arnoldiH_apply_of_le A v (j := k) hij.le, arnoldiColCoeff_eq_inner,
      inner_arnoldiVec_toEuclideanLin hA v hij]
    by_cases h1 : (i : ℕ) + 1 = j
    · simp only [h1, ↓reduceIte, lanczosBeta_eq_arnoldiSubdiag hA v i]
    · simp only [h1, ↓reduceIte]
      exact ite_eq_right fun h ↦ by omega
  · obtain rfl := Fin.ext hij
    rw [Matrix.arnoldiH_apply_diag]
    simp only [↓reduceIte]
    exact lanczosAlpha_eq_arnoldiColCoeff hA v i
  · rw [ite_eq_right fun h ↦ absurd h hij.ne', ite_eq_right fun h ↦ by omega]
    by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · simp only [hsub.symm, ↓reduceIte, Matrix.arnoldiH_apply_subdiag A v (j := k) hsub,
        lanczosBeta_eq_arnoldiSubdiag hA v j]
      rfl
    · rw [Matrix.arnoldiH_apply_of_gt_succ A v (s := i) (c := j) (by omega)]
      exact ite_eq_right fun h ↦ absurd h.symm hsub

/-- The $k \times k$ Lanczos tridiagonal matrix `lanczosMatrix A v k` is symmetric
(`IsHermitian`). -/
theorem isHermitian_lanczosMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (_hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (k : ℕ) :
    (lanczosMatrix A v k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, lanczosMatrix_apply]
  split_ifs <;> first | omega | exact congrArg (lanczosAlpha A v) (by omega) | rfl

/-- First canonical unit vector $\hat{\mathbf{e}} = [1, 0, \dots, 0]^{\mathsf{T}} \in
\mathbb{R}^k$. -/
noncomputable def eHat (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k ↦ if (i : ℕ) = 0 then (1 : ℝ) else 0

/-- Definitional unfolding of `eHat`. -/
theorem eHat_def (k : ℕ) :
    eHat k = WithLp.toLp 2 (fun i : Fin k ↦ if (i : ℕ) = 0 then (1 : ℝ) else 0) := by rfl

/-- Coordinate evaluation of `eHat k`. -/
@[simp, grind =]
theorem eHat_apply (k : ℕ) (i : Fin k) :
    (eHat k).ofLp i = if (i : ℕ) = 0 then 1 else 0 := by rfl

/-- Inner product with `eHat k` extracts the first coordinate when `0 < k`. -/
theorem inner_eHat_eq {k : ℕ} (hk : 0 < k) (u : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (eHat k) u = u.ofLp ⟨0, hk⟩ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, eHat_apply]
  rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
  · simp
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi0]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) hmem

/-- For $k > 0$, `eHat k` has Euclidean norm `1`. -/
theorem norm_eHat {k : ℕ} (hk : 0 < k) : ‖eHat k‖ = 1 := by
  have hsq : ‖eHat k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eHat_eq hk, eHat_apply]; simp
  nlinarith [norm_nonneg (eHat k)]

/-- Index equivalence reversing the decreasing eigenvalue ordering on `Fin k` to
increasing order. -/
noncomputable def eigAscEquiv (k : ℕ) : Fin k ≃ Fin k :=
  (Fin.revPerm.trans (finCongr (Fintype.card_fin k).symm)).trans
    (Fintype.equivOfCardEq (by simp))

/-- Ritz values $\theta_1 \le \dots \le \theta_k$ of a real symmetric $k \times k$ matrix `T`,
ordered increasingly. -/
noncomputable def ritzValues {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : T.IsHermitian) : Fin k → ℝ :=
  fun j ↦ hT.eigenvalues (eigAscEquiv k j)

/-- Definitional unfolding of `ritzValues`. -/
theorem ritzValues_def {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsHermitian) :
    ritzValues hT = fun j ↦ hT.eigenvalues (eigAscEquiv k j) := by rfl

/-- Pointwise evaluation of `ritzValues`. -/
@[simp, grind =]
theorem ritzValues_apply {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsHermitian) (j : Fin k) :
    ritzValues hT j = hT.eigenvalues (eigAscEquiv k j) := by rfl

/-- Ritz weights $d_j = \langle \hat{\mathbf{e}}, \mathbf{u}_j \rangle^2$ associated with the
increasingly ordered Ritz values of a real symmetric $k \times k$ matrix `T`. -/
noncomputable def ritzWeights {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : T.IsHermitian) : Fin k → ℝ :=
  fun j ↦ (inner ℝ (eHat k) (hT.eigenvectorBasis (eigAscEquiv k j))) ^ 2

/-- Definitional unfolding of `ritzWeights`. -/
theorem ritzWeights_def {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsHermitian) :
    ritzWeights hT =
      fun j ↦ (inner ℝ (eHat k) (hT.eigenvectorBasis (eigAscEquiv k j))) ^ 2 := by
  rfl

/-- Pointwise evaluation of `ritzWeights`. -/
@[simp, grind =]
theorem ritzWeights_apply {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsHermitian)
    (j : Fin k) :
    ritzWeights hT j = (inner ℝ (eHat k) (hT.eigenvectorBasis (eigAscEquiv k j))) ^ 2 := by rfl

/-- Ritz values of a real symmetric $k \times k$ matrix are monotone nondecreasing. -/
theorem monotone_ritzValues {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsHermitian) :
    Monotone (ritzValues hT) := by
  intro i j hij
  simp only [ritzValues_apply, Matrix.IsHermitian.eigenvalues, eigAscEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Fin.revPerm_apply, finCongr_apply]
  exact hT.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every Ritz weight is nonnegative. -/
theorem ritzWeights_nonneg {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsHermitian)
    (j : Fin k) : 0 ≤ ritzWeights hT j :=
  sq_nonneg _

/-- For $k > 0$, the Ritz weights of `T` sum to `1`. -/
theorem sum_ritzWeights {k : ℕ} (hk : 0 < k) {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : T.IsHermitian) : ∑ j : Fin k, ritzWeights hT j = 1 := by
  simp_rw [ritzWeights_apply]
  rw [Fintype.sum_equiv (eigAscEquiv k) _
    (fun i ↦ (inner ℝ (eHat k) (hT.eigenvectorBasis i)) ^ 2) (fun _ ↦ rfl)]
  have hp := hT.eigenvectorBasis.sum_sq_norm_inner_right (eHat k)
  simp only [Real.norm_eq_abs, sq_abs, norm_eHat hk, one_pow] at hp
  simpa only [real_inner_comm (eHat k)] using hp

/-- The step CDF built from `(ritzValues hT, ritzWeights hT)` equals `weightedCesm hT (eHat k)`. -/
theorem stepCdf_ritzValues_ritzWeights {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : T.IsHermitian) (x : ℝ) :
    stepCdf (ritzValues hT) (ritzWeights hT) x = weightedCesm hT (eHat k) x := by
  simp_rw [stepCdf_apply, ritzValues_apply, ritzWeights_apply, weightedCesm_apply]
  exact Fintype.sum_equiv (eigAscEquiv k) _
    (fun i ↦ (inner ℝ (eHat k) (hT.eigenvectorBasis i)) ^ 2 *
      if hT.eigenvalues i ≤ x then 1 else 0)
    (fun _ ↦ rfl)

/-- Stochastic Lanczos quadrature (SLQ) estimator
$\langle [\Psi_i]_k^{\mathrm{gq}} \rangle(x) = n_{\mathrm{v}}^{-1} \sum_{i=1}^{n_{\mathrm{v}}}
\Psi[[\mathbf{T}_i]_{:k,:k}, \hat{\mathbf{e}}](x)$ for `A` over `nv` starting vectors `v`
and `k` Lanczos steps. -/
noncomputable def slqEstimate {n nv : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : Fin nv → EuclideanSpace ℝ (Fin n)) (k : ℕ) (x : ℝ) : ℝ :=
  sampleAvg fun i ↦ weightedCesm (isHermitian_lanczosMatrix hA (v i) k) (eHat k) x

/-- Definitional unfolding of `slqEstimate`. -/
theorem slqEstimate_def {n nv : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : Fin nv → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    slqEstimate hA v k =
      fun x ↦ sampleAvg fun i ↦ weightedCesm (isHermitian_lanczosMatrix hA (v i) k) (eHat k) x := by
  rfl

/-- Pointwise evaluation of `slqEstimate`. -/
@[simp, grind =]
theorem slqEstimate_apply {n nv : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : Fin nv → EuclideanSpace ℝ (Fin n)) (k : ℕ) (x : ℝ) :
    slqEstimate hA v k x =
      sampleAvg fun i ↦ weightedCesm (isHermitian_lanczosMatrix hA (v i) k) (eHat k) x := by
  rfl

/-- For `nv > 0` and `k > 0`, the SLQ estimator `slqEstimate hA v k` is a CDF. -/
theorem isCdf_slqEstimate {n nv k : ℕ} (hnv : 0 < nv) (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : Fin nv → EuclideanSpace ℝ (Fin n)) :
    IsCdf (slqEstimate hA v k) :=
  isCdf_sampleAvg hnv fun i ↦
    isCdf_weightedCesm (isHermitian_lanczosMatrix hA (v i) k) (norm_eHat hk)

end LanczosAndSLQ

end Papers.arxiv_2105_06595
