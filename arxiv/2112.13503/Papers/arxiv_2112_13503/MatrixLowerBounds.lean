module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Under-Approximate
   Reachability Analysis for a Class of Linear Systems with Inputs", arXiv:2112.13503 (v5),
   https://arxiv.org/abs/2112.13503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2112_13503.Preliminaries
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Matrix Lower Bounds, Set Norms, and Affine Unit Balls

This module formalizes matrix lower bounds (Lemma 3, `lem:MatrixLowerBounds`), set norms, the
family $\mathbb{A}_n$ of full-dimensional affine transformations of closed unit balls, and Lemma 14
(`lem:BoundingGwithOmega`) from Section II and the Appendix of Mohamed Serry and Jun Liu,
*"Under-Approximate Reachability Analysis for a Class of Linear Systems with Inputs"*
(`arXiv:2112.13503v5`), under standard Lean axioms.

## Main declarations

- `mul_pinv_eq_one_of_rank_eq_card`, `rank_mul_eq_of_isUnit_left`, `rank_smul_eq_of_ne_zero`:
  full-row-rank and Moore–Penrose pseudoinverse identities.
- `matrixLowerBound`, `smul_closedUnitBall_subset_image_mulVec`,
  `inv_inducedMatrixNorm_pinv_le_matrixLowerBound`, `matrixLowerBound_mul_le_matrixLowerBound_mul`:
  matrix lower bounds and Lemma 3 (`lem:MatrixLowerBounds`).
- `setNorm`, `AffineUnitBall`, `norm_center_le_setNorm`,
  `inducedMatrixNorm_gen_le_two_mul_setNorm`: set norms, $\mathbb{A}_n$, and Lemma 14
  (`lem:BoundingGwithOmega`).
-/

public section

namespace Papers.arxiv_2112_13503

open scoped Matrix Pointwise

noncomputable section

/-! ### Full-row-rank and Moore–Penrose pseudoinverse helpers -/

section MatrixLowerBound

/-- Right inverse identity $A A^\dagger = I$ for a matrix $A$ of full row rank. -/
theorem mul_pinv_eq_one_of_rank_eq_card {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : Matrix n m ℝ} (hA : A.rank = Fintype.card n) : A * A.pinv = 1 := by
  have hinj : Function.Injective A.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective A).mp hA
  have hunit : IsUnit (A * Aᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr hA
  have hdet : IsUnit (A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ hdet

/-- Left multiplication by an invertible matrix preserves matrix rank. -/
theorem rank_mul_eq_of_isUnit_left {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {P : Matrix n n ℝ} {G : Matrix n m ℝ} (hP : IsUnit P) : (P * G).rank = G.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right P G) ?_
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  calc G.rank = (P⁻¹ * (P * G)).rank := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ ≤ (P * G).rank := Matrix.rank_mul_le_right P⁻¹ (P * G)

/-- Nonzero scalar multiplication preserves matrix rank. -/
theorem rank_smul_eq_of_ne_zero {n m : Type*} [Fintype m] {c : ℝ} (hc : c ≠ 0)
    (G : Matrix n m ℝ) : (c • G).rank = G.rank := by
  classical
  have h2 : LinearMap.range (c • G).mulVecLin = LinearMap.range G.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, by simp [Matrix.mulVec_smul]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c⁻¹ • x, by simp [Matrix.mulVec_smul, smul_smul, hc]⟩
  rw [Matrix.rank, Matrix.rank, h2]

/-! ### Matrix lower bounds and Lemma 3 (`lem:MatrixLowerBounds`) -/

/-- Matrix lower bound $\|A\|_l = \max \{ r \in \mathbb{R} \mid \forall y \in \mathrm{col}(A),
\exists x, A x = y \land r \|x\| \le \|y\| \}$. -/
def matrixLowerBound {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) : ℝ :=
  sSup {r : ℝ | ∀ y ∈ Set.range A.mulVec, ∃ x : m → ℝ, A *ᵥ x = y ∧ r * νm x ≤ νn y}

/-- Definitional unfolding of `matrixLowerBound`. -/
theorem matrixLowerBound_def {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) :
    matrixLowerBound νn νm A =
      sSup {r : ℝ | ∀ y ∈ Set.range A.mulVec, ∃ x : m → ℝ, A *ᵥ x = y ∧ r * νm x ≤ νn y} := by
  rfl

private lemma le_inducedMatrixNorm_of_mem_matrixLowerBound_set {n m : Type*} [Finite n]
    [Fintype m] (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite)
    {A : Matrix n m ℝ} (hA : A ≠ 0) {r : ℝ}
    (hr : ∀ y ∈ Set.range A.mulVec, ∃ x : m → ℝ, A *ᵥ x = y ∧ r * νm x ≤ νn y) :
    r ≤ inducedMatrixNorm νn νm A := by
  classical
  have hex : ∃ x₀ : m → ℝ, A *ᵥ x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext fun i j ↦ by simpa using congrFun (h (Pi.single j 1)) i)
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨x, hx_eq, hr_le⟩ := hr (A *ᵥ x₀) ⟨x₀, rfl⟩
  have hx_ne : x ≠ 0 := by
    rintro rfl
    exact hx₀ (by simpa using hx_eq.symm)
  have hνmx : 0 < νm x := hνm.pos_of_ne_zero hx_ne
  have hνny : νn (A *ᵥ x₀) ≤ inducedMatrixNorm νn νm A * νm x := by
    rw [← hx_eq]
    exact apply_mulVec_le_inducedMatrixNorm νn hνm A x
  exact le_of_mul_le_mul_right (hr_le.trans hνny) hνmx

private lemma bddAbove_matrixLowerBound_set {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite)
    {A : Matrix n m ℝ} (hA : A ≠ 0) :
    BddAbove {r : ℝ | ∀ y ∈ Set.range A.mulVec, ∃ x : m → ℝ, A *ᵥ x = y ∧ r * νm x ≤ νn y} :=
  ⟨inducedMatrixNorm νn νm A, fun _ hr ↦
    le_inducedMatrixNorm_of_mem_matrixLowerBound_set νn hνm hA hr⟩

/-- Every matrix lower bound is bounded above by the induced matrix norm when $A \ne 0$. -/
theorem matrixLowerBound_le_inducedMatrixNorm {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite)
    {A : Matrix n m ℝ} (hA : A ≠ 0) :
    matrixLowerBound νn νm A ≤ inducedMatrixNorm νn νm A := by
  refine csSup_le ?_ (fun _ hr ↦ le_inducedMatrixNorm_of_mem_matrixLowerBound_set νn hνm hA hr)
  refine ⟨0, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x, rfl, by simp [apply_nonneg νn]⟩

/-- Every matrix lower bound is nonnegative. -/
theorem matrixLowerBound_nonneg {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) : 0 ≤ matrixLowerBound νn νm A := by
  by_cases hbdd : BddAbove
      {r : ℝ | ∀ y ∈ Set.range A.mulVec, ∃ x : m → ℝ, A *ᵥ x = y ∧ r * νm x ≤ νn y}
  · refine le_csSup hbdd fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl, by simp [apply_nonneg νn]⟩
  · rw [matrixLowerBound_def, Real.sSup_of_not_bddAbove hbdd]

/-- Attainment of the supremum in `matrixLowerBound`. -/
theorem exists_mulVec_eq_and_matrixLowerBound_mul_le {n m : Type*} [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite)
    (A : Matrix n m ℝ) {y : n → ℝ} (hy : y ∈ Set.range A.mulVec) :
    ∃ x : m → ℝ, A *ᵥ x = y ∧ matrixLowerBound νn νm A * νm x ≤ νn y := by
  rcases eq_or_lt_of_le (matrixLowerBound_nonneg νn νm A) with h0 | hpos
  · obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl, by rw [← h0, zero_mul]; exact apply_nonneg νn _⟩
  · let M := matrixLowerBound νn νm A
    have hM2 : 0 < M / 2 := half_pos hpos
    have hM2_lt : M / 2 < M := half_lt_self hpos
    obtain ⟨cm, _, hcm, _, hm_le⟩ :=
      Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (m → ℝ)) hνm
    let R : ℝ := νn y / (M / 2)
    let K : Set (m → ℝ) := {x : m → ℝ | A *ᵥ x = y ∧ νm x ≤ R}
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {x : m → ℝ | A *ᵥ x = y} :=
        isClosed_eq (continuous_pi fun i ↦ by
          change Continuous fun x : m → ℝ ↦ ∑ j : m, A i j * x j
          fun_prop) continuous_const
      have h2 : IsClosed {x : m → ℝ | νm x ≤ R} :=
        isClosed_le (continuous_seminorm νm) continuous_const
      exact h1.inter h2
    have hK_bdd : K ⊆ Metric.closedBall (0 : m → ℝ) (R / cm) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_div_iff₀' hcm).mpr ((hm_le x).1.trans hx.2)
    have hK_compact : IsCompact K :=
      (isCompact_closedBall 0 (R / cm)).of_isClosed_subset hK_closed hK_bdd
    let S := {r : ℝ | ∀ z ∈ Set.range A.mulVec, ∃ x : m → ℝ, A *ᵥ x = z ∧ r * νm x ≤ νn z}
    have hSne : S.Nonempty := ⟨0, fun z ⟨w, hw⟩ ↦ ⟨w, hw, by simp [apply_nonneg νn]⟩⟩
    have hnonempty : K.Nonempty := by
      obtain ⟨r, hr, hgt⟩ := exists_lt_of_lt_csSup hSne hM2_lt
      obtain ⟨x, hx_eq, hx_le⟩ := hr y hy
      refine ⟨x, hx_eq, ?_⟩
      exact (le_div_iff₀' hM2).mpr
        ((mul_le_mul_of_nonneg_right hgt.le (apply_nonneg νm x)).trans hx_le)
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      hK_compact.exists_isMinOn hnonempty (continuous_seminorm νm).continuousOn
    refine ⟨x₀, hx₀_mem.1, ?_⟩
    by_contra hlt
    push Not at hlt
    have hx₀_pos : 0 < νm x₀ := by
      by_contra hle
      push Not at hle
      have hx0 : νm x₀ = 0 := le_antisymm hle (apply_nonneg νm x₀)
      rw [hx0, mul_zero] at hlt
      exact absurd hlt (not_lt_of_ge (apply_nonneg νn y))
    have hr_lt : νn y / νm x₀ < M := (div_lt_iff₀ hx₀_pos).mpr (by linarith)
    let r' : ℝ := max (M / 2) ((νn y / νm x₀ + M) / 2)
    have hr'_lt : r' < M := max_lt (by linarith) (by linarith)
    obtain ⟨r, hr_set, hr_gt⟩ := exists_lt_of_lt_csSup hSne hr'_lt
    obtain ⟨x, hx_eq, hx_le⟩ := hr_set y hy
    have hrm2 : M / 2 < r := lt_of_le_of_lt (le_max_left _ _) hr_gt
    have hx_mem : x ∈ K := ⟨hx_eq, (le_div_iff₀' hM2).mpr
      ((mul_le_mul_of_nonneg_right hrm2.le (apply_nonneg νm x)).trans hx_le)⟩
    have hx_ge : νm x₀ ≤ νm x := hx₀_min hx_mem
    have hlt' : νn y / νm x₀ < r :=
      lt_of_lt_of_le (by linarith [le_max_right (M / 2) ((νn y / νm x₀ + M) / 2)]) hr_gt.le
    have hmul1 : νn y < r * νm x₀ := (div_lt_iff₀ hx₀_pos).mp hlt'
    have hmul2 : r * νm x₀ ≤ r * νm x := mul_le_mul_of_nonneg_left hx_ge (by linarith)
    linarith

/-- **Lemma 3(b) (`lem:MatrixLowerBounds`)**: if $A \in \mathbb{R}^{n \times m}$ has full row
rank, then $1 / \|A^\dagger\| \le \|A\|_l$ and both $\|A^\dagger\| > 0$ and $\|A\|_l > 0$. -/
theorem inv_inducedMatrixNorm_pinv_le_matrixLowerBound {n m : Type*} [Fintype n] [Fintype m]
    [Nonempty n] {νn : Seminorm ℝ (n → ℝ)} {νm : Seminorm ℝ (m → ℝ)}
    (hνn : νn.IsDefinite) (hνm : νm.IsDefinite) {A : Matrix n m ℝ}
    (hA : A.rank = Fintype.card n) :
    (inducedMatrixNorm νm νn A.pinv)⁻¹ ≤ matrixLowerBound νn νm A ∧
      0 < inducedMatrixNorm νm νn A.pinv ∧ 0 < matrixLowerBound νn νm A := by
  classical
  have hApinv : A * A.pinv = 1 := mul_pinv_eq_one_of_rank_eq_card hA
  have hAne : A ≠ 0 := by
    intro h0
    have h01 : (0 : Matrix n n ℝ) = 1 := by rw [← hApinv, h0, Matrix.zero_mul]
    exact zero_ne_one h01
  have hpinv_ne : A.pinv ≠ 0 := by
    intro h0
    have h01 : (0 : Matrix n n ℝ) = 1 := by rw [← hApinv, h0, Matrix.mul_zero]
    exact zero_ne_one h01
  have hpinv_pos : 0 < inducedMatrixNorm νm νn A.pinv :=
    inducedMatrixNorm_pos_of_ne_zero hνm hνn hpinv_ne
  have hmem : (inducedMatrixNorm νm νn A.pinv)⁻¹ ∈
      {r : ℝ | ∀ y ∈ Set.range A.mulVec, ∃ x : m → ℝ, A *ᵥ x = y ∧ r * νm x ≤ νn y} := by
    intro y _
    refine ⟨A.pinv *ᵥ y, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, hApinv, Matrix.one_mulVec]
    · rw [inv_mul_le_iff₀ hpinv_pos]
      exact apply_mulVec_le_inducedMatrixNorm νm hνn A.pinv y
  have hle : (inducedMatrixNorm νm νn A.pinv)⁻¹ ≤ matrixLowerBound νn νm A :=
    le_csSup (bddAbove_matrixLowerBound_set νn hνm hAne) hmem
  exact ⟨hle, hpinv_pos, lt_of_lt_of_le (inv_pos.mpr hpinv_pos) hle⟩

/-- **Lemma 3(a) (`lem:MatrixLowerBounds`)**: if $A \in \mathbb{R}^{n \times m}$ has full row
rank, then $\|A\|_l \mathbf{B}_n \subseteq A \mathbf{B}_m$. -/
theorem smul_closedUnitBall_subset_image_mulVec {n m : Type*} [Fintype n] [Fintype m]
    [Nonempty n] {νn : Seminorm ℝ (n → ℝ)} {νm : Seminorm ℝ (m → ℝ)}
    (hνn : νn.IsDefinite) (hνm : νm.IsDefinite) {A : Matrix n m ℝ}
    (hA : A.rank = Fintype.card n) :
    (matrixLowerBound νn νm A) • (νn.closedBall 0 1) ⊆ A.mulVec '' (νm.closedBall 0 1) := by
  classical
  have hApinv : A * A.pinv = 1 := mul_pinv_eq_one_of_rank_eq_card hA
  have hlb_pos : 0 < matrixLowerBound νn νm A :=
    (inv_inducedMatrixNorm_pinv_le_matrixLowerBound hνn hνm hA).2.2
  rintro _ ⟨z, hz, rfl⟩
  rw [Seminorm.mem_closedBall_zero] at hz
  have hy_range : (matrixLowerBound νn νm A • z) ∈ Set.range A.mulVec :=
    ⟨A.pinv *ᵥ (matrixLowerBound νn νm A • z), by
      rw [Matrix.mulVec_mulVec, hApinv, Matrix.one_mulVec]⟩
  obtain ⟨x, hx_eq, hx_le⟩ :=
    exists_mulVec_eq_and_matrixLowerBound_mul_le νn hνm A hy_range
  refine ⟨x, ?_, hx_eq⟩
  rw [Seminorm.mem_closedBall_zero]
  rw [map_smul_eq_mul, Real.norm_of_nonneg hlb_pos.le] at hx_le
  exact le_of_mul_le_mul_left (hx_le.trans (mul_le_mul_of_nonneg_left hz hlb_pos.le)) hlb_pos

/-- **Lemma 3(c) (`lem:MatrixLowerBounds`)**: if $A \in \mathbb{R}^{n \times m}$ and
$B \in \mathbb{R}^{m \times p}$ have full row rank, then $\|A\|_l \|B\|_l \le \|AB\|_l$. -/
theorem matrixLowerBound_mul_le_matrixLowerBound_mul {n m p : Type*} [Fintype n] [Fintype m]
    [Fintype p] [Nonempty n]
    {νn : Seminorm ℝ (n → ℝ)} {νm : Seminorm ℝ (m → ℝ)} {νp : Seminorm ℝ (p → ℝ)}
    (hνm : νm.IsDefinite) (hνp : νp.IsDefinite)
    {A : Matrix n m ℝ} {B : Matrix m p ℝ} (hA : A.rank = Fintype.card n)
    (hB : B.rank = Fintype.card m) :
    matrixLowerBound νn νm A * matrixLowerBound νm νp B ≤ matrixLowerBound νn νp (A * B) := by
  classical
  have hApinv : A * A.pinv = 1 := mul_pinv_eq_one_of_rank_eq_card hA
  have hBpinv : B * B.pinv = 1 := mul_pinv_eq_one_of_rank_eq_card hB
  have hABne : A * B ≠ 0 := by
    intro h0
    have h1 : (A * B) * (B.pinv * A.pinv) = 1 := by
      calc (A * B) * (B.pinv * A.pinv)
          = A * (B * B.pinv) * A.pinv := by simp only [Matrix.mul_assoc]
        _ = A * A.pinv := by rw [hBpinv, Matrix.mul_one]
        _ = 1 := hApinv
    have h01 : (0 : Matrix n n ℝ) = 1 := by rw [← h1, h0, Matrix.zero_mul]
    exact zero_ne_one h01
  refine le_csSup (bddAbove_matrixLowerBound_set νn hνp hABne) ?_
  intro y hy
  have hyA : y ∈ Set.range A.mulVec := by
    obtain ⟨w, rfl⟩ := hy
    exact ⟨B *ᵥ w, by simp [Matrix.mulVec_mulVec]⟩
  obtain ⟨z, hz_eq, hz_le⟩ := exists_mulVec_eq_and_matrixLowerBound_mul_le νn hνm A hyA
  have hzB : z ∈ Set.range B.mulVec :=
    ⟨B.pinv *ᵥ z, by rw [Matrix.mulVec_mulVec, hBpinv, Matrix.one_mulVec]⟩
  obtain ⟨x, hx_eq, hx_le⟩ := exists_mulVec_eq_and_matrixLowerBound_mul_le νm hνp B hzB
  refine ⟨x, ?_, ?_⟩
  · simp [← Matrix.mulVec_mulVec, hx_eq, hz_eq]
  · calc (matrixLowerBound νn νm A * matrixLowerBound νm νp B) * νp x
        = matrixLowerBound νn νm A * (matrixLowerBound νm νp B * νp x) := by ring
      _ ≤ matrixLowerBound νn νm A * νm z := by
          gcongr
          exact matrixLowerBound_nonneg νn νm A
      _ ≤ νn y := hz_le

end MatrixLowerBound

/-! ### Set norms, $\mathbb{A}_n$, and Lemma 14 (`lem:BoundingGwithOmega`) -/

section SetNormAndAffineBall

/-- The norm of a subset $M \subseteq \mathbb{R}^n$, defined by $\|M\| := \sup_{x \in M} \|x\|$. -/
def setNorm {n : Type*} (ν : Seminorm ℝ (n → ℝ)) (M : Set (n → ℝ)) : ℝ :=
  sSup (ν '' M)

/-- Definitional unfolding of `setNorm`. -/
theorem setNorm_def {n : Type*} (ν : Seminorm ℝ (n → ℝ)) (M : Set (n → ℝ)) :
    setNorm ν M = sSup (ν '' M) := by
  rfl

private lemma bddAbove_image_seminorm {n : Type*} [Finite n] {ν : Seminorm ℝ (n → ℝ)}
    {M : Set (n → ℝ)} (hM : Bornology.IsBounded M) : BddAbove (ν '' M) := by
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨C, hC, hbd⟩ := seminorm_le_const_mul_norm ν
  obtain ⟨R, hR⟩ := hM.subset_closedBall 0
  refine ⟨C * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ max R 0 := by
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left R 0)
  exact (hbd x).trans (mul_le_mul_of_nonneg_left hxR hC)

/-- Nonnegativity of `setNorm`. -/
theorem setNorm_nonneg {n : Type*} (ν : Seminorm ℝ (n → ℝ)) (M : Set (n → ℝ)) :
    0 ≤ setNorm ν M := by
  rcases Set.eq_empty_or_nonempty M with rfl | hne
  · simp [setNorm_def]
  · by_cases hbdd : BddAbove (ν '' M)
    · obtain ⟨x, hx⟩ := hne
      exact (apply_nonneg ν x).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
    · rw [setNorm_def, Real.sSup_of_not_bddAbove hbdd]

/-- Element bound $\|x\| \le \|M\|$ for $x \in M$ when $M$ is bounded. -/
theorem le_setNorm_of_mem {n : Type*} [Finite n] {ν : Seminorm ℝ (n → ℝ)} {M : Set (n → ℝ)}
    (hM : Bornology.IsBounded M) {x : n → ℝ} (hx : x ∈ M) :
    ν x ≤ setNorm ν M :=
  le_csSup (bddAbove_image_seminorm hM) ⟨x, hx, rfl⟩

/-- Monotonicity of `setNorm` for nonempty bounded sets. -/
theorem setNorm_mono {n : Type*} [Finite n] {ν : Seminorm ℝ (n → ℝ)} {s t : Set (n → ℝ)}
    (hs : s.Nonempty) (ht : Bornology.IsBounded t) (hst : s ⊆ t) :
    setNorm ν s ≤ setNorm ν t :=
  csSup_le_csSup (bddAbove_image_seminorm ht) (hs.image _) (Set.image_mono hst)

/-- The set norm of `{0}` is `0`. -/
@[simp]
theorem setNorm_singleton_zero {n : Type*} (ν : Seminorm ℝ (n → ℝ)) :
    setNorm ν ({0} : Set (n → ℝ)) = 0 := by
  simp [setNorm_def]

/-- Subadditivity of `setNorm` under Minkowski sum. -/
theorem setNorm_add_le {n : Type*} [Finite n] {ν : Seminorm ℝ (n → ℝ)} {s t : Set (n → ℝ)}
    (hs : s.Nonempty) (ht : t.Nonempty) (hs_bdd : Bornology.IsBounded s)
    (ht_bdd : Bornology.IsBounded t) :
    setNorm ν (s + t) ≤ setNorm ν s + setNorm ν t := by
  refine csSup_le ((hs.add ht).image _) ?_
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  exact (map_add_le_add ν x y).trans
    (add_le_add (le_setNorm_of_mem hs_bdd hx) (le_setNorm_of_mem ht_bdd hy))

/-- Image bound $\|A M\| \le \|A\| \|M\|$ under a linear map. -/
theorem setNorm_image_mulVec_le {n m : Type*} [Finite n] [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite) (A : Matrix n m ℝ) {M : Set (m → ℝ)}
    (hM : M.Nonempty) (hM_bdd : Bornology.IsBounded M) :
    setNorm νn (A.mulVec '' M) ≤ inducedMatrixNorm νn νm A * setNorm νm M := by
  refine csSup_le ((hM.image _).image _) ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact (apply_mulVec_le_inducedMatrixNorm νn hνm A x).trans
    (mul_le_mul_of_nonneg_left (le_setNorm_of_mem hM_bdd hx) (inducedMatrixNorm_nonneg νn νm A))

/-- Norm of the image of the closed unit ball equals the induced matrix norm. -/
theorem setNorm_image_mulVec_closedBall_one {n m : Type*} [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) :
    setNorm νn (A.mulVec '' νm.closedBall 0 1) = inducedMatrixNorm νn νm A := by
  have heq : νn '' (A.mulVec '' νm.closedBall 0 1) =
      {r : ℝ | ∃ x : m → ℝ, νm x ≤ 1 ∧ r = νn (A *ᵥ x)} := by
    ext r
    simp only [Set.mem_image, Seminorm.mem_closedBall_zero, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨A *ᵥ x, ⟨x, hx, rfl⟩, rfl⟩
  rw [setNorm_def, inducedMatrixNorm_def, heq]

/-- **$\mathbb{A}_n$**: an affine transformation of a closed unit ball $\Omega = c + G \mathbf{B}_p$
with full row rank $\mathrm{rank}(G) = n$ ($p \in \mathbb{N}$). -/
structure AffineUnitBall (n : Type*) [Fintype n] where
  /-- Dimension $p \in \mathbb{N}$ of the domain ball $\mathbf{B}_p$. -/
  dim : ℕ
  /-- Positivity $p \ge 1$ of the domain dimension. -/
  nonempty_dim : 0 < dim
  /-- Vector norm on the domain space $\mathbb{R}^p$. -/
  normDom : Seminorm ℝ (Fin dim → ℝ)
  /-- Definiteness of `normDom`. -/
  isDefinite_normDom : normDom.IsDefinite
  /-- Center vector $c \in \mathbb{R}^n$. -/
  center : n → ℝ
  /-- Generator matrix $G \in \mathbb{R}^{n \times p}$. -/
  gen : Matrix n (Fin dim) ℝ
  /-- Full row rank condition $\mathrm{rank}(G) = n$. -/
  fullRowRank : gen.rank = Fintype.card n

/-- The underlying subset $c + G \mathbf{B}_p \subseteq \mathbb{R}^n$ of an `AffineUnitBall`. -/
def AffineUnitBall.toSet {n : Type*} [Fintype n] (Ω : AffineUnitBall n) : Set (n → ℝ) :=
  Ω.center +ᵥ (Ω.gen.mulVec '' Ω.normDom.closedBall 0 1)

/-- Definitional unfolding of `AffineUnitBall.toSet`. -/
theorem AffineUnitBall.toSet_def {n : Type*} [Fintype n] (Ω : AffineUnitBall n) :
    Ω.toSet = Ω.center +ᵥ (Ω.gen.mulVec '' Ω.normDom.closedBall 0 1) := by
  rfl

/-- Membership characterization for `AffineUnitBall.toSet`. -/
@[simp]
theorem AffineUnitBall.mem_toSet_iff {n : Type*} [Fintype n] (Ω : AffineUnitBall n)
    (y : n → ℝ) :
    y ∈ Ω.toSet ↔ ∃ b : Fin Ω.dim → ℝ, Ω.normDom b ≤ 1 ∧ Ω.center + Ω.gen *ᵥ b = y := by
  rw [AffineUnitBall.toSet_def]
  simp [Set.mem_vadd_set, vadd_eq_add]

/-- The center belongs to `Ω.toSet`. -/
theorem AffineUnitBall.center_mem_toSet {n : Type*} [Fintype n] (Ω : AffineUnitBall n) :
    Ω.center ∈ Ω.toSet :=
  (Ω.mem_toSet_iff Ω.center).mpr ⟨0, by simp, by simp⟩

/-- Every `AffineUnitBall` has a nonempty underlying set. -/
theorem AffineUnitBall.nonempty_toSet {n : Type*} [Fintype n] (Ω : AffineUnitBall n) :
    Ω.toSet.Nonempty :=
  ⟨Ω.center, Ω.center_mem_toSet⟩

/-- Every `AffineUnitBall` has a compact underlying set. -/
theorem AffineUnitBall.isCompact_toSet {n : Type*} [Fintype n] (Ω : AffineUnitBall n) :
    IsCompact Ω.toSet := by
  obtain ⟨cm, _, hcm, _, hm_le⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (Fin Ω.dim → ℝ))
      Ω.isDefinite_normDom
  have hclosed : IsClosed (Ω.normDom.closedBall 0 1) := by
    simpa [Seminorm.closedBall_zero_eq] using
      isClosed_le (continuous_seminorm Ω.normDom) continuous_const
  have hbdd : Ω.normDom.closedBall 0 1 ⊆ Metric.closedBall 0 cm⁻¹ := by
    intro b hb
    rw [Seminorm.mem_closedBall_zero] at hb
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using (le_mul_inv_iff₀' hcm).mpr ((hm_le b).1.trans hb)
  have hcomp_ball : IsCompact (Ω.normDom.closedBall 0 1) :=
    (isCompact_closedBall 0 cm⁻¹).of_isClosed_subset hclosed hbdd
  have hcont : Continuous (fun b : Fin Ω.dim → ℝ ↦ Ω.center + Ω.gen *ᵥ b) := by
    refine continuous_const.add (continuous_pi fun i ↦ ?_)
    change Continuous fun b : Fin Ω.dim → ℝ ↦ ∑ j, Ω.gen i j * b j
    fun_prop
  have heq : Ω.toSet = (fun b ↦ Ω.center + Ω.gen *ᵥ b) '' Ω.normDom.closedBall 0 1 := by
    ext y
    simp [AffineUnitBall.mem_toSet_iff]
  rw [heq]
  exact hcomp_ball.image hcont

/-- Every `AffineUnitBall` has a bounded underlying set. -/
theorem AffineUnitBall.isBounded_toSet {n : Type*} [Fintype n] (Ω : AffineUnitBall n) :
    Bornology.IsBounded Ω.toSet :=
  Ω.isCompact_toSet.isBounded

private lemma isBounded_affineBallSet {n m : Type*} [Finite n] [Fintype m]
    {νp : Seminorm ℝ (m → ℝ)} (hνp : νp.IsDefinite) (c : n → ℝ) (G : Matrix n m ℝ) :
    Bornology.IsBounded (c +ᵥ (G.mulVec '' νp.closedBall 0 1)) := by
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨cm, _, hcm, _, hm_le⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (m → ℝ)) hνp
  have hclosed : IsClosed (νp.closedBall 0 1) := by
    simpa [Seminorm.closedBall_zero_eq] using isClosed_le (continuous_seminorm νp) continuous_const
  have hcont : Continuous (fun b : m → ℝ ↦ G *ᵥ b) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun b : m → ℝ ↦ ∑ j, G i j * b j
    fun_prop
  exact (((isCompact_closedBall 0 cm⁻¹).of_isClosed_subset hclosed (fun b hb ↦ by
    rw [Seminorm.mem_closedBall_zero] at hb
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using (le_mul_inv_iff₀' hcm).mpr ((hm_le b).1.trans hb))).image hcont).isBounded.vadd c

/-- **Lemma 14 (`lem:BoundingGwithOmega`, first bound)**: $\|c\| \le \|\Omega\|$ for
$\Omega = c + G \mathbf{B}_p$. -/
theorem norm_center_le_setNorm {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νp : Seminorm ℝ (m → ℝ)} (hνp : νp.IsDefinite)
    (c : n → ℝ) (G : Matrix n m ℝ) :
    νn c ≤ setNorm νn (c +ᵥ (G.mulVec '' νp.closedBall 0 1)) := by
  obtain ⟨_⟩ := nonempty_fintype n
  refine le_setNorm_of_mem (isBounded_affineBallSet hνp c G) ?_
  refine Set.mem_vadd_set.mpr ⟨0, ⟨0, by simp, by simp⟩, by simp⟩

/-- **Lemma 14 (`lem:BoundingGwithOmega`, second bound)**: $\|G\| = \|G \mathbf{B}_p\| \le
2 \|\Omega\|$ for $\Omega = c + G \mathbf{B}_p$. -/
theorem inducedMatrixNorm_gen_le_two_mul_setNorm {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νp : Seminorm ℝ (m → ℝ)} (hνp : νp.IsDefinite)
    (c : n → ℝ) (G : Matrix n m ℝ) :
    inducedMatrixNorm νn νp G ≤ 2 * setNorm νn (c +ᵥ (G.mulVec '' νp.closedBall 0 1)) := by
  obtain ⟨_⟩ := nonempty_fintype n
  have hcb : νn c ≤ setNorm νn (c +ᵥ (G.mulVec '' νp.closedBall 0 1)) :=
    norm_center_le_setNorm νn hνp c G
  have hbdd_set : Bornology.IsBounded (c +ᵥ (G.mulVec '' νp.closedBall 0 1)) :=
    isBounded_affineBallSet hνp c G
  rw [← setNorm_image_mulVec_closedBall_one νn νp G]
  refine csSup_le ⟨0, 0, ⟨0, by simp, by simp⟩, by simp⟩ ?_
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  have hmem : c + G *ᵥ b ∈ c +ᵥ (G.mulVec '' νp.closedBall 0 1) :=
    Set.mem_vadd_set.mpr ⟨G *ᵥ b, ⟨b, hb, rfl⟩, rfl⟩
  have hmem_le : νn (c + G *ᵥ b) ≤ setNorm νn (c +ᵥ (G.mulVec '' νp.closedBall 0 1)) :=
    le_setNorm_of_mem hbdd_set hmem
  have h1 : νn (G *ᵥ b) ≤ νn (c + G *ᵥ b) + νn c := by
    calc νn (G *ᵥ b) = νn ((c + G *ᵥ b) + (-c)) := by simp
      _ ≤ νn (c + G *ᵥ b) + νn (-c) := map_add_le_add νn _ _
      _ = νn (c + G *ᵥ b) + νn c := by rw [map_neg_eq_map]
  linarith [h1, hcb, hmem_le]

end SetNormAndAffineBall

end

end Papers.arxiv_2112_13503
