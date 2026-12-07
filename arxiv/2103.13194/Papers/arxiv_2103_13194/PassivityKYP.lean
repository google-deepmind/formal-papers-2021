module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13194.Defs
public import Papers.arxiv_2103_13194.MimoKYP

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Passivity, Port-Hamiltonian Equivalence, and Lur'e/ARE Equations

This module formalizes Sections 2.1–2.2 of Tobias Breiten and Benjamin Unger, *Passivity preserving
model reduction via spectral factorization* (`arXiv:2103.13194v3`):

1. **Co-energy / generalized state-space pH conversion (Remark 2.2)**, **pH-to-KYP identity**,
   and **explicit KYP-to-pH construction (Remark 2.4)**.
2. **Passivity implies positive realness** via periodic sinusoidal steady-state trajectories,
   completing the four-way equivalence **Theorem 2.3** (`IsPositiveReal` ↔ `IsPassive` ↔
   `IsPortHamiltonian` ↔ `∃ X > 0, W(X) ≥ 0`) for minimal Hurwitz-stable systems.
3. **Lur'e equations, Cholesky-like factorization, regular ARE, dual Lur'e, and dual ARE**
   equivalences (Section 2.2), including minimal-rank factorization and Schur complement reduction.

## Main declarations

* `isPHRepresentation_of_coenergy`: Remark 2.2 (`rem:pHdescriptor`).
* `kypMatrix_eq_of_isPHRepresentation`, `kypMatrix_posSemidef_of_isPHRepresentation`.
* `isPHRepresentation_of_kypMatrix_posSemidef`: Remark 2.4 (`rem:pHrepresentation`).
* `isPositiveReal_of_isPassive`, `tfae_positiveReal_passive_pH_kyp`: Theorem 2.3
  (`thm:equivalence`).
* `isLureSolution_iff_isSpectralFactor`, `kypMatrix_posSemidef_of_isLureSolution`,
  `exists_isLureSolution_iff_kypMatrix_posSemidef`,
  `exists_minRank_isLureSolution_of_kypMatrix_posSemidef`.
* `kypMatrix_posSemidef_iff_schur_posSemidef`, `isPositiveRealARE_iff_isLureSolution_sqrt`,
  `isLureSolution_iff_isDualLureSolution_inv`,
  `isPositiveRealARE_iff_isDualPositiveRealARE_inv`.

## Source correspondence

Corresponds to `BreU21.tex` (`arXiv:2103.13194v3`), Sections 2.1–2.2:
* `\label{rem:pHdescriptor}`: `isPHRepresentation_of_coenergy`.
* `\label{rem:pHrepresentation}`: `isPHRepresentation_of_kypMatrix_posSemidef`.
* `\label{thm:equivalence}`: `isPositiveReal_of_isPassive`, `tfae_positiveReal_passive_pH_kyp`.
* `\label{eqn:LureEquations}`, `\label{eqn:KYPchol}`, `\label{eqn:ARE}`,
  `\label{eqn:LureEquations_dual}`, `\label{eqn:positiveRealARE}`: Lur'e, Schur, ARE, and dual
  equivalences.

## Formalization Notes

Uses the sign-consistent Lur'e equation (2.10b) and dual ARE term (2.14b) defined in `Defs.lean`;
see `README.md` (`## Formalization Notes`) and `ErrataWitnesses.lean`.
-/

open Complex Filter Matrix MeasureTheory Set Topology
open scoped Matrix ComplexOrder

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### 1. Co-Energy pH Representation (Remark 2.2), pH-to-KYP, and KYP-to-pH (Remark 2.4) -/

section PHRepresentations

variable {n m : Type*}

/-- **Remark 2.2 (`rem:pHdescriptor`)**: A co-energy / generalized state-space port-Hamiltonian
system `E ẋ = (J - R) x + (G - P) u`, `y = (G + P)ᵀ x + (S + N) u` with `E > 0` yields a standard
pH representation `(J, R, E⁻¹, G, P, S, N)` in coordinates `z = E x`. -/
theorem isPHRepresentation_of_coenergy [Fintype n] [DecidableEq n]
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hE : E.PosDef)
    (hskew : (Matrix.fromBlocks (-J) (-G) Gᵀ N)ᵀ = -Matrix.fromBlocks (-J) (-G) Gᵀ N)
    (hdiss : (Matrix.fromBlocks R P Pᵀ S).PosSemidef) :
    IsPHRepresentation ((J - R) * E⁻¹) (G - P) ((G + P)ᵀ * E⁻¹) (S + N)
      J R E⁻¹ G P S N := by
  rw [isPHRepresentation_iff]
  exact ⟨hE.inv, rfl, rfl, rfl, rfl, hskew, hdiss⟩

/-- **Section 2.2 pH-to-KYP identity (`BreU21.tex:344-366`)**: For any port-Hamiltonian
representation `(J, R, Q, G, P, S, N)` of `(A, B, C, D)`,
`W(Q) = 2 • blockDiag(Q, I_m) * [R P; Pᵀ S] * blockDiag(Q, I_m)`. -/
theorem kypMatrix_eq_of_isPHRepresentation [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R Q : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hph : IsPHRepresentation A B C D J R Q G P S N) :
    kypMatrix A B C D Q =
      (2 : ℝ) • (Matrix.fromBlocks Q (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) (1 : Matrix m m ℝ) *
        Matrix.fromBlocks R P Pᵀ S *
        Matrix.fromBlocks Q (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) (1 : Matrix m m ℝ)) := by
  rcases isPHRepresentation_iff.mp hph with ⟨hQ, rfl, rfl, rfl, rfl, hskew, hdiss⟩
  have hQ_symm : Qᵀ = Q := hQ.isHermitian.isSymm.eq
  have hJ_skew : Jᵀ = -J := by
    ext i j
    have h := congrFun (congrFun hskew (Sum.inl i)) (Sum.inl j)
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁] at h ⊢; linarith
  have hN_skew : Nᵀ = -N := by
    ext i j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₂₂] using
      congrFun (congrFun hskew (Sum.inr i)) (Sum.inr j)
  have hR_symm : Rᵀ = R := by
    ext i j
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun hdiss.isHermitian.isSymm.eq (Sum.inl i)) (Sum.inl j)
  have hS_symm : Sᵀ = S := by
    ext i j
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun hdiss.isHermitian.isSymm.eq (Sum.inr i)) (Sum.inr j)
  rw [kypMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  ext (i | i) (j | j)
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
    have h1 : -((J - R) * Q)ᵀ * Q - Q * ((J - R) * Q) = (2 : ℝ) • (Q * R * Q) := by
      rw [Matrix.transpose_mul, Matrix.transpose_sub, hQ_symm, hJ_skew, hR_symm]
      ext a b
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]; ring
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h1 i) j
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
    have h2 : ((G + P)ᵀ * Q)ᵀ - Q * (G - P) = (2 : ℝ) • (Q * P) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hQ_symm, Matrix.mul_add, Matrix.mul_sub]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h2 i) j
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
    have h3 : (G + P)ᵀ * Q - (G - P)ᵀ * Q = (2 : ℝ) • (Pᵀ * Q) := by
      rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.add_mul, Matrix.sub_mul]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h3 i) j
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    have h4 : S + N + (S + N)ᵀ = (2 : ℝ) • S := by
      rw [Matrix.transpose_add, hS_symm, hN_skew]
      ext a b; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h4 i) j

/-- **pH implies KYP inequality**: If `(J, R, Q, G, P, S, N)` is a pH representation of
`(A, B, C, D)`, then `Q` solves the KYP inequality `W(Q) ≥ 0`. -/
theorem kypMatrix_posSemidef_of_isPHRepresentation [Fintype n] [Finite m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R Q : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hph : IsPHRepresentation A B C D J R Q G P S N) :
    (kypMatrix A B C D Q).PosSemidef := by
  classical
  cases nonempty_fintype m
  rw [kypMatrix_eq_of_isPHRepresentation hph]
  rcases isPHRepresentation_iff.mp hph with ⟨hQ, _, _, _, _, _, hdiss⟩
  set U : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks Q (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) (1 : Matrix m m ℝ)
  have hU_symm : Uᴴ = U := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      hQ.isHermitian.isSymm.eq, Matrix.transpose_zero, Matrix.transpose_zero, Matrix.transpose_one]
  have hcong : (U * Matrix.fromBlocks R P Pᵀ S * U).PosSemidef := by
    have h := hdiss.conjTranspose_mul_mul_same U
    rwa [hU_symm] at h
  exact hcong.smul (by norm_num : (0 : ℝ) ≤ 2)

/-- **Remark 2.4 (`rem:pHrepresentation`)**: Any positive definite solution `X > 0` of the KYP
inequality `W(X) ≥ 0` explicitly constructs a port-Hamiltonian representation of `(A, B, C, D)`
with Hamiltonian matrix `Q = X`. -/
theorem isPHRepresentation_of_kypMatrix_posSemidef [Fintype n] [DecidableEq n] [Finite m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosDef) (hkyp : (kypMatrix A B C D X).PosSemidef) :
    IsPHRepresentation A B C D
      ((1 / 2 : ℝ) • (A * X⁻¹ - X⁻¹ * Aᵀ))
      (-(1 / 2 : ℝ) • (A * X⁻¹ + X⁻¹ * Aᵀ))
      X
      ((1 / 2 : ℝ) • (X⁻¹ * Cᵀ + B))
      ((1 / 2 : ℝ) • (X⁻¹ * Cᵀ - B))
      (symPart D)
      (skewPart D) := by
  classical
  cases nonempty_fintype m
  have hX_det : IsUnit X.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  have hX_inv_mul : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX_det
  have hX_mul_inv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_det
  have hXi_symm : (X⁻¹)ᵀ = X⁻¹ := hX.inv.isHermitian.isSymm.eq
  set J : Matrix n n ℝ := (1 / 2 : ℝ) • (A * X⁻¹ - X⁻¹ * Aᵀ)
  set R : Matrix n n ℝ := -(1 / 2 : ℝ) • (A * X⁻¹ + X⁻¹ * Aᵀ)
  set G : Matrix n m ℝ := (1 / 2 : ℝ) • (X⁻¹ * Cᵀ + B)
  set P : Matrix n m ℝ := (1 / 2 : ℝ) • (X⁻¹ * Cᵀ - B)
  rw [isPHRepresentation_iff]
  refine ⟨hX, ?_, ?_, ?_, (symPart_add_skewPart D).symm, ?_, ?_⟩
  · have hJR : J - R = A * X⁻¹ := by
      ext i j; simp only [J, R, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]; ring
    rw [hJR, Matrix.mul_assoc, hX_inv_mul, Matrix.mul_one]
  · ext i j; simp only [G, P, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  · have hGP : G + P = X⁻¹ * Cᵀ := by
      ext i j; simp only [G, P, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hGP, Matrix.transpose_mul, Matrix.transpose_transpose, hXi_symm, Matrix.mul_assoc,
      hX_inv_mul, Matrix.mul_one]
  · have hJ_skew : (-J)ᵀ = J := by
      ext i j
      simp only [J, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_apply, smul_eq_mul]
      have h1 : (∑ k, A j k * X⁻¹ k i) = ∑ k, X⁻¹ i k * A j k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show X⁻¹ k i = X⁻¹ i k from congrFun (congrFun hXi_symm i) k, mul_comm]
      have h2 : (∑ k, X⁻¹ j k * A i k) = ∑ k, A i k * X⁻¹ k j :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show X⁻¹ j k = X⁻¹ k j from congrFun (congrFun hXi_symm k) j, mul_comm]
      linarith
    ext (i | i) (j | j)
    · simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hJ_skew i) j
    · simp
    · simp
    · simpa [Matrix.transpose_apply, Matrix.neg_apply] using
        congrFun (congrFun (transpose_skewPart D) i) j
  · set U : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
      Matrix.fromBlocks X⁻¹ (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) (1 : Matrix m m ℝ)
    have hU_symm : Uᴴ = U := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose, hXi_symm,
        Matrix.transpose_zero, Matrix.transpose_zero, Matrix.transpose_one]
    have hcong : (U * kypMatrix A B C D X * U).PosSemidef := by
      have h := hkyp.conjTranspose_mul_mul_same U
      rwa [hU_symm] at h
    have hmat_eq : Matrix.fromBlocks R P Pᵀ (symPart D) =
        (1 / 2 : ℝ) • (U * kypMatrix A B C D X * U) := by
      rw [kypMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_one]
      have h11 : X⁻¹ * (-Aᵀ * X - X * A) * X⁻¹ = -X⁻¹ * Aᵀ - A * X⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.mul_assoc X⁻¹ (Aᵀ * X) X⁻¹, Matrix.mul_assoc Aᵀ X X⁻¹, hX_mul_inv, Matrix.mul_one,
          ← Matrix.mul_assoc X⁻¹ X A, hX_inv_mul, Matrix.one_mul, Matrix.neg_mul]
      have h12 : X⁻¹ * (Cᵀ - X * B) = X⁻¹ * Cᵀ - B := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc X⁻¹ X B, hX_inv_mul, Matrix.one_mul]
      have h21 : (C - Bᵀ * X) * X⁻¹ = C * X⁻¹ - Bᵀ := by
        rw [Matrix.sub_mul, Matrix.mul_assoc Bᵀ X X⁻¹, hX_mul_inv, Matrix.mul_one]
      ext (i | i) (j | j)
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, h11]
        simp only [R, Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.neg_mul, smul_eq_mul]; ring
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, h12]
        simp only [P, Matrix.smul_apply, smul_eq_mul]
      · rw [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, h21]
        simp only [P, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.mul_apply, smul_eq_mul]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show X⁻¹ j k = X⁻¹ k j from congrFun (congrFun hXi_symm k) j, mul_comm]
      · simp only [Matrix.fromBlocks_apply₂₂, symPart_def, Matrix.smul_apply, smul_eq_mul]
    rw [hmat_eq]
    exact hcong.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

end PHRepresentations

/-! ### 2. Passivity Implies Positive Realness and Theorem 2.3 (Four-Way Equivalence) -/

section TheoremEquivalence

variable {n m : Type*}

private lemma integral_cos_mul_cos_period {ω : ℝ} (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi / |ω|), Real.cos (ω * t) * Real.cos (ω * t)) =
      Real.pi / |ω| := by
  set T : ℝ := 2 * Real.pi / |ω|
  have hsin_T : Real.sin (2 * ω * T) = 0 := by
    rcases le_or_gt 0 ω with h | h
    · have hmul : 2 * ω * T = (4 : ℕ) * Real.pi := by
        dsimp only [T]; rw [abs_of_nonneg h]; push_cast; field_simp [hω]; ring
      rw [hmul, Real.sin_nat_mul_pi]
    · have hmul : 2 * ω * T = -((4 : ℕ) * Real.pi) := by
        dsimp only [T]; rw [abs_of_neg h]; push_cast; field_simp [hω]; ring
      rw [hmul, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  have hF : ∀ t : ℝ, HasDerivAt (fun s ↦ s / 2 + Real.sin (2 * ω * s) / (4 * ω))
      (Real.cos (ω * t) * Real.cos (ω * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ω * s) / (4 * ω))
        (Real.cos (2 * ω * t) * (2 * ω) / (4 * ω)) t :=
      (((by simpa using (hasDerivAt_id t).const_mul (2 * ω) :
        HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t)).sin).div_const (4 * ω)
    refine (h1.add h2).congr_deriv ?_
    have hcos : Real.cos (2 * ω * t) = 2 * Real.cos (ω * t) ^ 2 - 1 := by
      rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
    rw [hcos]; field_simp [hω]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous fun t ↦ Real.cos (ω * t) * Real.cos (ω * t)).intervalIntegrable 0 T)]
  simp only [zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero, hsin_T]
  dsimp only [T]; ring

private lemma integral_sin_mul_sin_period {ω : ℝ} (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi / |ω|), Real.sin (ω * t) * Real.sin (ω * t)) =
      Real.pi / |ω| := by
  set T : ℝ := 2 * Real.pi / |ω|
  have h1 : (∫ t in (0 : ℝ)..T, (Real.cos (ω * t) * Real.cos (ω * t) +
      Real.sin (ω * t) * Real.sin (ω * t))) = T := by
    have heq : ∀ t : ℝ, Real.cos (ω * t) * Real.cos (ω * t) +
        Real.sin (ω * t) * Real.sin (ω * t) = 1 := fun t ↦ by
      simpa [sq] using Real.cos_sq_add_sin_sq (ω * t)
    simp_rw [heq]; simp
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t ↦ Real.cos (ω * t) * Real.cos (ω * t)).intervalIntegrable 0 T)
    ((by fun_prop : Continuous fun t ↦ Real.sin (ω * t) * Real.sin (ω * t)).intervalIntegrable 0 T),
    integral_cos_mul_cos_period hω] at h1
  dsimp only [T] at h1 ⊢
  have hT2 : 2 * Real.pi / |ω| = Real.pi / |ω| + Real.pi / |ω| := by ring
  linarith

private lemma integral_cos_mul_sin_period {ω : ℝ} (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi / |ω|), Real.cos (ω * t) * Real.sin (ω * t)) = 0 := by
  set T : ℝ := 2 * Real.pi / |ω|
  have hsin_T : Real.sin (ω * T) = 0 := by
    rcases le_or_gt 0 ω with h | h
    · have hmul : ω * T = (2 : ℕ) * Real.pi := by
        dsimp only [T]; rw [abs_of_nonneg h]; push_cast; field_simp [hω]
      rw [hmul, Real.sin_nat_mul_pi]
    · have hmul : ω * T = -((2 : ℕ) * Real.pi) := by
        dsimp only [T]; rw [abs_of_neg h]; push_cast; field_simp [hω]
      rw [hmul, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  have hF : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin (ω * s) ^ 2 / (2 * ω))
      (Real.cos (ω * t) * Real.sin (ω * t)) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    refine (((ha.sin).pow 2).div_const (2 * ω)).congr_deriv ?_
    field_simp [hω]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous fun t ↦ Real.cos (ω * t) * Real.sin (ω * t)).intervalIntegrable 0 T)]
  simp [hsin_T]

private lemma transferFun_neg_imag_transpose [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (ω : ℝ) :
    (transferFun A B C D (-(I * (ω : ℂ))))ᵀ = (transferFun A B C D (I * (ω : ℂ)))ᴴ := by
  rw [transferFun_eq, transferFun_eq, Matrix.transpose_add, Matrix.conjTranspose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv,
    Matrix.transpose_sub, Matrix.conjTranspose_sub, Matrix.transpose_smul,
    Matrix.conjTranspose_smul, Matrix.transpose_one, Matrix.conjTranspose_one]
  have hstar : star (I * (ω : ℂ)) = -(I * (ω : ℂ)) := by simp
  have hA : (A.map Complex.ofReal)ᴴ = (A.map Complex.ofReal)ᵀ := by ext i j; simp
  have hB : (B.map Complex.ofReal)ᴴ = (B.map Complex.ofReal)ᵀ := by ext i j; simp
  have hC : (C.map Complex.ofReal)ᴴ = (C.map Complex.ofReal)ᵀ := by ext i j; simp
  have hD : (D.map Complex.ofReal)ᴴ = (D.map Complex.ofReal)ᵀ := by ext i j; simp
  rw [hstar, hA, hB, hC, hD]

private lemma popovFun_imag_isHermitian [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (ω : ℝ) :
    (popovFun A B C D (I * (ω : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, popovFun_def, transferFun_neg_imag_transpose, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]

private lemma map_ofReal_mulVec_re {p q : Type*} [Fintype q]
    (K : Matrix p q ℝ) (c : q → ℂ) (i : p) :
    ((K.map Complex.ofReal *ᵥ c) i).re = (K *ᵥ fun j ↦ (c j).re) i := by
  simp [mulVec, dotProduct]

private lemma map_ofReal_mulVec_im {p q : Type*} [Fintype q]
    (K : Matrix p q ℝ) (c : q → ℂ) (i : p) :
    ((K.map Complex.ofReal *ᵥ c) i).im = (K *ᵥ fun j ↦ (c j).im) i := by
  simp [mulVec, dotProduct]

/-- **Passivity implies positive realness** (Theorem 2.3, `(2) → (1)`): If `A` is Hurwitz stable
and `(A, B, C, D)` is passive, then `Φ(iω) ≥ 0` for all `ω : ℝ`. Proved via periodic sinusoidal
steady-state trajectories `u(t) = Re(e^{iωt} w)`. -/
theorem isPositiveReal_of_isPassive [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    {D : Matrix m m ℝ} (hpass : IsPassive A B C D) :
    IsPositiveReal A B C D := by
  classical
  rcases isPassive_iff.mp hpass with ⟨H, _, hH_diss⟩
  rw [isPositiveReal_iff]
  intro ω
  have hΦ_herm := popovFun_imag_isHermitian A B C D ω
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hΦ_herm, fun w ↦ ?_⟩
  have hstar_im : (star w ⬝ᵥ (popovFun A B C D (I * (ω : ℂ)) *ᵥ w)).im = 0 := by
    have hconj : star (star w ⬝ᵥ (popovFun A B C D (I * (ω : ℂ)) *ᵥ w)) =
        star w ⬝ᵥ (popovFun A B C D (I * (ω : ℂ)) *ᵥ w) := by
      have h1 : star w ⬝ᵥ ((popovFun A B C D (I * (ω : ℂ)))ᴴ *ᵥ w) =
          star (star w ⬝ᵥ (popovFun A B C D (I * (ω : ℂ)) *ᵥ w)) := by
        simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
          star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← h1, hΦ_herm.eq]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
  rw [Complex.nonneg_iff]
  refine ⟨?_, hstar_im.symm⟩
  have hre_popov : (star w ⬝ᵥ (popovFun A B C D (I * (ω : ℂ)) *ᵥ w)).re =
      2 * (star w ⬝ᵥ (transferFun A B C D (I * (ω : ℂ)) *ᵥ w)).re := by
    rw [popovFun_def, transferFun_neg_imag_transpose, Matrix.add_mulVec, dotProduct_add]
    have h1 : star w ⬝ᵥ ((transferFun A B C D (I * (ω : ℂ)))ᴴ *ᵥ w) =
        star (star w ⬝ᵥ (transferFun A B C D (I * (ω : ℂ)) *ᵥ w)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
        star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  suffices hG_re : 0 ≤ (star w ⬝ᵥ (transferFun A B C D (I * (ω : ℂ)) *ᵥ w)).re by linarith
  set Mω : Matrix n n ℂ := (I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  have hMω_unit : IsUnit Mω := (isHurwitzPencil_of_isHurwitzStable hA).2 (I * (ω : ℂ)) (by simp)
  set z : n → ℂ := Mω⁻¹ *ᵥ (B.map Complex.ofReal *ᵥ w)
  have hMω_z : Mω *ᵥ z = B.map Complex.ofReal *ᵥ w := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Mω ((Matrix.isUnit_iff_isUnit_det Mω).mp hMω_unit),
      Matrix.one_mulVec]
  have hiωz : (I * (ω : ℂ)) • z = A.map Complex.ofReal *ᵥ z + B.map Complex.ofReal *ᵥ w := by
    have h := hMω_z
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h
    rw [h, add_comm]
  set Gw : m → ℂ := transferFun A B C D (I * (ω : ℂ)) *ᵥ w
  have hGw_eq : Gw = C.map Complex.ofReal *ᵥ z + D.map Complex.ofReal *ᵥ w := by
    dsimp only [Gw, z]
    rw [transferFun_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set u₀ : m → ℝ := fun j ↦ (w j).re
  set v₀ : m → ℝ := fun j ↦ (w j).im
  set x₀ : n → ℝ := fun i ↦ (z i).re
  set y₀ : n → ℝ := fun i ↦ (z i).im
  set p₀ : m → ℝ := fun j ↦ (Gw j).re
  set q₀ : m → ℝ := fun j ↦ (Gw j).im
  have hode_re : -(ω • y₀) = A *ᵥ x₀ + B *ᵥ u₀ := by
    ext i
    have h := congrArg Complex.re (congrFun hiωz i)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
      zero_sub, map_ofReal_mulVec_re] at h
    simpa [x₀, y₀, u₀] using h
  have hode_im : ω • x₀ = A *ᵥ y₀ + B *ᵥ v₀ := by
    ext i
    have h := congrArg Complex.im (congrFun hiωz i)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Complex.add_im, Complex.mul_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, map_ofReal_mulVec_im] at h
    simpa [x₀, y₀, v₀] using h
  have hout_re : p₀ = C *ᵥ x₀ + D *ᵥ u₀ := by
    ext j
    have h := congrArg Complex.re (congrFun hGw_eq j)
    simp only [Pi.add_apply, Complex.add_re, map_ofReal_mulVec_re] at h
    simpa [p₀, x₀, u₀] using h
  have hout_im : q₀ = C *ᵥ y₀ + D *ᵥ v₀ := by
    ext j
    have h := congrArg Complex.im (congrFun hGw_eq j)
    simp only [Pi.add_apply, Complex.add_im, map_ofReal_mulVec_im] at h
    simpa [q₀, y₀, v₀] using h
  have hre_dot : (star w ⬝ᵥ Gw).re = p₀ ⬝ᵥ u₀ + q₀ ⬝ᵥ v₀ := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, p₀, q₀, u₀, v₀]; ring
  rw [hre_dot]
  by_cases hω : ω = 0
  · subst hω
    simp only [zero_smul, neg_zero] at hode_re hode_im
    have hconst_nn : ∀ (xc : n → ℝ) (uc : m → ℝ),
        0 = A *ᵥ xc + B *ᵥ uc → 0 ≤ (C *ᵥ xc + D *ᵥ uc) ⬝ᵥ uc := fun xc uc h0 ↦ by
      have htraj : IsLTITrajectory A B C D (fun _ ↦ xc) (fun _ ↦ uc)
          (fun _ ↦ C *ᵥ xc + D *ᵥ uc) :=
        isLTITrajectory_iff.mpr ⟨continuous_const,
          fun t ↦ by simpa [← h0] using hasDerivAt_const t xc, fun _ ↦ rfl⟩
      have hd := hH_diss _ _ _ htraj 0 1 zero_le_one
      simp only [sub_self, intervalIntegral.integral_const, sub_zero, one_smul] at hd
      exact hd
    rw [hout_re, hout_im]
    exact add_nonneg (hconst_nn x₀ u₀ hode_re) (hconst_nn y₀ v₀ hode_im)
  · let u : ℝ → m → ℝ := fun t ↦ Real.cos (ω * t) • u₀ - Real.sin (ω * t) • v₀
    let x : ℝ → n → ℝ := fun t ↦ Real.cos (ω * t) • x₀ - Real.sin (ω * t) • y₀
    let y : ℝ → m → ℝ := fun t ↦ Real.cos (ω * t) • p₀ - Real.sin (ω * t) • q₀
    have hu_cont : Continuous u := continuous_pi fun j ↦ by dsimp only [u]; fun_prop
    have hx_deriv : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t := fun t ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have hpi : HasDerivAt x
          (fun i ↦ (-Real.sin (ω * t) * ω) * x₀ i - (Real.cos (ω * t) * ω) * y₀ i) t :=
        hasDerivAt_pi.mpr fun i ↦
          ((ha.cos).mul_const (x₀ i)).sub ((ha.sin).mul_const (y₀ i))
      refine hpi.congr_deriv ?_
      ext i
      have hre_i := congrFun hode_re i
      have him_i := congrFun hode_im i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hre_i him_i
      simp only [x, u, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      linear_combination Real.cos (ω * t) * hre_i - Real.sin (ω * t) * him_i
    have hy_eq : ∀ t : ℝ, y t = C *ᵥ x t + D *ᵥ u t := fun t ↦ by
      dsimp only [y, x, u]
      rw [hout_re, hout_im, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_add]
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have htraj : IsLTITrajectory A B C D x u y :=
      isLTITrajectory_iff.mpr ⟨hu_cont, hx_deriv, hy_eq⟩
    set T : ℝ := 2 * Real.pi / |ω|
    have hT_pos : 0 < T := div_pos (by positivity) (abs_pos.mpr hω)
    have hxT : x T = x 0 := by
      rcases le_or_gt 0 ω with h | h
      · have hωT : ω * T = 2 * Real.pi := by dsimp only [T]; rw [abs_of_nonneg h]; field_simp [hω]
        simp [x, hωT, Real.cos_two_pi, Real.sin_two_pi]
      · have hωT : ω * T = -(2 * Real.pi) := by dsimp only [T]; rw [abs_of_neg h]; field_simp [hω]
        simp [x, hωT, Real.cos_two_pi, Real.sin_two_pi]
    have hdiss := hH_diss x u y htraj 0 T hT_pos.le
    rw [hxT, sub_self] at hdiss
    have hyu_expand : ∀ t : ℝ, y t ⬝ᵥ u t =
        (p₀ ⬝ᵥ u₀) * (Real.cos (ω * t) * Real.cos (ω * t)) +
        (q₀ ⬝ᵥ v₀) * (Real.sin (ω * t) * Real.sin (ω * t)) -
        (p₀ ⬝ᵥ v₀ + q₀ ⬝ᵥ u₀) * (Real.cos (ω * t) * Real.sin (ω * t)) := fun t ↦ by
      simp only [y, u, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]; ring
    have hint_val : (∫ t in (0 : ℝ)..T, y t ⬝ᵥ u t) =
        (Real.pi / |ω|) * (p₀ ⬝ᵥ u₀ + q₀ ⬝ᵥ v₀) := by
      simp_rw [hyu_expand]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable 0 T)
        ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable 0 T),
        intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable 0 T)
        ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable 0 T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_cos_mul_cos_period hω, integral_sin_mul_sin_period hω,
        integral_cos_mul_sin_period hω]
      ring
    rw [hint_val] at hdiss
    exact nonneg_of_mul_nonneg_right hdiss (div_pos Real.pi_pos (abs_pos.mpr hω))

/-- **Theorem 2.3 (`thm:equivalence`)**: For a minimal, Hurwitz-stable square LTI system
`(A, B, C, D)`, positive realness, passivity, existence of a port-Hamiltonian representation, and
existence of a symmetric positive definite KYP solution `X > 0` with `W(X) ≥ 0` are equivalent. -/
theorem tfae_positiveReal_passive_pH_kyp [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) :
    List.TFAE [
      IsPositiveReal A B C D,
      IsPassive A B C D,
      IsPortHamiltonian A B C D,
      ∃ X : Matrix n n ℝ, X.PosDef ∧ (kypMatrix A B C D X).PosSemidef
    ] := by
  tfae_have 1 → 4 := exists_posDef_kypMatrix_posSemidef_of_isPositiveReal hA hmin D
  tfae_have 4 → 3 := fun ⟨X, hX, hkyp⟩ ↦
    isPortHamiltonian_iff.mpr ⟨_, _, X, _, _, _, _,
      isPHRepresentation_of_kypMatrix_posSemidef hX hkyp⟩
  tfae_have 3 → 4 := fun hph ↦ by
    rcases isPortHamiltonian_iff.mp hph with ⟨J, R, Q, G, P, S, N, hrep⟩
    exact ⟨Q, (isPHRepresentation_iff.mp hrep).1, kypMatrix_posSemidef_of_isPHRepresentation hrep⟩
  tfae_have 4 → 2 := fun ⟨X, hX, hkyp⟩ ↦
    isPassive_iff.mpr ⟨fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (X *ᵥ x)),
      fun x ↦ mul_nonneg (by norm_num) (by simpa [star_trivial] using
        hX.posSemidef.dotProduct_mulVec_nonneg x),
      fun _ _ _ htraj _ _ ht ↦
        kyp_dissipation_inequality hX.isHermitian.isSymm hkyp htraj ht⟩
  tfae_have 2 → 1 := isPositiveReal_of_isPassive hA
  tfae_finish

end TheoremEquivalence

/-! ### 3. Lur'e Equations, Cholesky-Like Factorization, Regular ARE, and Dual Systems -/

section LureAndARE

variable {n m k : Type*}

/-- **Lur'e–spectral-factor equivalence**: For `X > 0`, `(X, L, M)` solves the Lur'e equations
(2.10) if and only if `(X, L, M)` gives the Cholesky-like spectral factorization (2.11)
`W(X) = [L M]ᵀ [L M]`. -/
theorem isLureSolution_iff_isSpectralFactor [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ} (hX : X.PosDef) :
    IsLureSolution A B C D X L M ↔ IsSpectralFactor A B C D X L M := by
  rw [isLureSolution_iff, isSpectralFactor_iff]
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    refine ⟨hX.posSemidef, ?_⟩
    rw [kypMatrix_def, h1, h2, h3]
    congr 1
    have ht := congrArg Matrix.transpose h2
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_mul,
      hX.isHermitian.isSymm.eq, Matrix.transpose_mul, Matrix.transpose_transpose] at ht
    exact ht
  · rintro ⟨_, hfac⟩
    refine ⟨hX, ?_, ?_, ?_⟩
    · ext i j; simpa [kypMatrix_inl_inl] using congrFun (congrFun hfac (Sum.inl i)) (Sum.inl j)
    · ext i j; simpa [kypMatrix_inl_inr] using congrFun (congrFun hfac (Sum.inl i)) (Sum.inr j)
    · ext i j; simpa [kypMatrix_inr_inr] using congrFun (congrFun hfac (Sum.inr i)) (Sum.inr j)

/-- Any Lur'e solution `(X, L, M)` yields a KYP inequality solution `W(X) ≥ 0`. -/
theorem kypMatrix_posSemidef_of_isLureSolution [Fintype n] [Finite m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hlure : IsLureSolution A B C D X L M) :
    (kypMatrix A B C D X).PosSemidef := by
  cases nonempty_fintype m
  have hX := (isLureSolution_iff.mp hlure).1
  have hfac := (isSpectralFactor_iff.mp ((isLureSolution_iff_isSpectralFactor hX).mp hlure)).2
  set F : Matrix k (n ⊕ m) ℝ := Matrix.fromCols L M
  have hFF : Fᴴ * F = Matrix.fromBlocks (Lᵀ * L) (Lᵀ * M) (Mᵀ * L) (Mᵀ * M) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;> simp [F, Matrix.mul_apply]
  rw [hfac, ← hFF]
  exact Matrix.posSemidef_conjTranspose_mul_self F

/-- **Existence of Lur'e solutions with `k = n ⊕ m` (`BreU21.tex:378`)**: For `X > 0`, `W(X) ≥ 0`
if and only if there exist `L : Matrix (n ⊕ m) n ℝ` and `M : Matrix (n ⊕ m) m ℝ` solving the
Lur'e equations. -/
theorem exists_isLureSolution_iff_kypMatrix_posSemidef [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    (∃ (L : Matrix (n ⊕ m) n ℝ) (M : Matrix (n ⊕ m) m ℝ), IsLureSolution A B C D X L M) ↔
      (kypMatrix A B C D X).PosSemidef := by
  classical
  constructor
  · rintro ⟨L, M, hlure⟩; exact kypMatrix_posSemidef_of_isLureSolution hlure
  · intro hkyp
    obtain ⟨F, hF⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hkyp
    let L : Matrix (n ⊕ m) n ℝ := Matrix.of fun r i ↦ F r (Sum.inl i)
    let M : Matrix (n ⊕ m) m ℝ := Matrix.of fun r j ↦ F r (Sum.inr j)
    refine ⟨L, M, (isLureSolution_iff_isSpectralFactor hX).mpr
      (isSpectralFactor_iff.mpr ⟨hX.posSemidef, ?_⟩)⟩
    rw [hF, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;> simp [L, M, Matrix.mul_apply]

/-- **Minimal-rank Lur'e factorization (`BreU21.tex:376-389`)**: For any `X > 0` with `W(X) ≥ 0`,
there exists a Lur'e solution `(X, L, M)` with row dimension `p = (kypMatrix A B C D X).rank`. -/
theorem exists_minRank_isLureSolution_of_kypMatrix_posSemidef [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosDef) (hkyp : (kypMatrix A B C D X).PosSemidef) :
    ∃ (L : Matrix (Fin (kypMatrix A B C D X).rank) n ℝ)
      (M : Matrix (Fin (kypMatrix A B C D X).rank) m ℝ),
      IsLureSolution A B C D X L M := by
  classical
  obtain ⟨F, hF⟩ := hkyp.exists_eq_conjTranspose_mul_self_of_rank_le
    (m := Fin (kypMatrix A B C D X).rank) (by simp)
  let L : Matrix (Fin (kypMatrix A B C D X).rank) n ℝ := Matrix.of fun r i ↦ F r (Sum.inl i)
  let M : Matrix (Fin (kypMatrix A B C D X).rank) m ℝ := Matrix.of fun r j ↦ F r (Sum.inr j)
  refine ⟨L, M, (isLureSolution_iff_isSpectralFactor hX).mpr
    (isSpectralFactor_iff.mpr ⟨hX.posSemidef, ?_⟩)⟩
  calc kypMatrix A B C D X = Fᴴ * F := hF
    _ = Fᵀ * F := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = Matrix.fromBlocks (Lᵀ * L) (Lᵀ * M) (Mᵀ * L) (Mᵀ * M) := by
        ext (i | i) (j | j) <;> simp [L, M, Matrix.mul_apply]

/-- **Schur complement characterization of the KYP LMI (`BreU21.tex:394-398`)**: In the regular
case `(D + Dᵀ) > 0`, for symmetric `X`, `W(X) ≥ 0` if and only if the Riccati residual
`-Aᵀ X - X A - (Cᵀ - X B)(D + Dᵀ)⁻¹(C - Bᵀ X)` is positive semidefinite. -/
theorem kypMatrix_posSemidef_iff_schur_posSemidef [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.IsSymm) (hD : (D + Dᵀ).PosDef) :
    (kypMatrix A B C D X).PosSemidef ↔
      (-Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X)).PosSemidef := by
  let _ : Invertible (D + Dᵀ) := hD.isUnit.invertible
  have hB_ct : (Cᵀ - X * B)ᴴ = C - Bᵀ * X := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_transpose, Matrix.transpose_mul, hX.eq]
  rw [kypMatrix_def, ← hB_ct]
  exact Matrix.PosDef.fromBlocks₂₂ (-Aᵀ * X - X * A) (Cᵀ - X * B) hD

/-- **Regular ARE–Lur'e equivalence (`BreU21.tex:394-399`)**: When `(D + Dᵀ) > 0` and `X > 0`,
`X` solves the positive real ARE (2.12) if and only if `(X, L, M)` solves the Lur'e equations
with `M = (D + Dᵀ)^{1/2}` and `L = (D + Dᵀ)^{-1/2} (C - Bᵀ X)`. -/
theorem isPositiveRealARE_iff_isLureSolution_sqrt [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosDef) (hD : (D + Dᵀ).PosDef) :
    IsPositiveRealARE A B C D X ↔
      open scoped MatrixOrder in
      IsLureSolution A B C D X
        ((CFC.sqrt (D + Dᵀ))⁻¹ * (C - Bᵀ * X)) (CFC.sqrt (D + Dᵀ)) := by
  open scoped MatrixOrder in set M : Matrix m m ℝ := CFC.sqrt (D + Dᵀ)
  open scoped MatrixOrder in
  have hM_psd : M.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (D + Dᵀ))
  have hM_symm : Mᵀ = M := hM_psd.isHermitian.isSymm.eq
  have hMM : M * M = D + Dᵀ := by
    have h := hD.posSemidef.sqrt_mul_transpose_sqrt; rwa [hM_symm] at h
  have hM_det : IsUnit M.det := by
    have hdet : M.det * M.det = (D + Dᵀ).det := by rw [← Matrix.det_mul, hMM]
    rw [isUnit_iff_ne_zero]; intro h0; rw [h0, zero_mul] at hdet; exact hD.det_pos.ne hdet
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM_symm]
  have hMinv_sq : M⁻¹ * M⁻¹ = (D + Dᵀ)⁻¹ := by rw [← hMM, Matrix.mul_inv_rev]
  have hLt_eq : (M⁻¹ * (C - Bᵀ * X))ᵀ = (Cᵀ - X * B) * M⁻¹ := by
    rw [Matrix.transpose_mul, hMinv_symm, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX.isHermitian.isSymm.eq]
  rw [isPositiveRealARE_iff, isLureSolution_iff]
  constructor
  · rintro ⟨_, hare⟩
    refine ⟨hX, ?_, ?_, ?_⟩
    · rw [hLt_eq, Matrix.mul_assoc (Cᵀ - X * B), ← Matrix.mul_assoc M⁻¹ M⁻¹, hMinv_sq,
        ← Matrix.mul_assoc]
      exact sub_eq_zero.mp hare
    · rw [hLt_eq, Matrix.mul_assoc, hM_inv_mul, Matrix.mul_one]
    · rw [hM_symm, hMM]
  · rintro ⟨_, h1, _, _⟩
    refine ⟨hX.isHermitian.isSymm, ?_⟩
    rw [hLt_eq, Matrix.mul_assoc (Cᵀ - X * B), ← Matrix.mul_assoc M⁻¹ M⁻¹, hMinv_sq,
      ← Matrix.mul_assoc] at h1
    exact sub_eq_zero.mpr h1

/-- **Dual Lur'e equivalence (`BreU21.tex:442`)**: For `X > 0`, `(X, L, M)` solves the primal Lur'e
equations (2.10) if and only if `(X⁻¹, X⁻¹ Lᵀ, Mᵀ)` solves the dual Lur'e equations (2.13). -/
theorem isLureSolution_iff_isDualLureSolution_inv [Fintype n] [DecidableEq n] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ} (hX : X.PosDef) :
    IsLureSolution A B C D X L M ↔
      IsDualLureSolution A B C D X⁻¹ (X⁻¹ * Lᵀ) Mᵀ := by
  have hX_det : IsUnit X.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  have hX_inv_mul : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX_det
  have hX_mul_inv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_det
  have hXi_symm : (X⁻¹)ᵀ = X⁻¹ := hX.inv.isHermitian.isSymm.eq
  have hconj1 : X⁻¹ * (-Aᵀ * X - X * A) * X⁻¹ = -A * X⁻¹ - X⁻¹ * Aᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc X⁻¹ (Aᵀ * X) X⁻¹, Matrix.mul_assoc Aᵀ X X⁻¹, hX_mul_inv, Matrix.mul_one,
      ← Matrix.mul_assoc X⁻¹ X A, hX_inv_mul, Matrix.one_mul, Matrix.neg_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
  rw [isLureSolution_iff, isDualLureSolution_iff]
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    refine ⟨hX.inv, ?_, ?_, ?_⟩
    · have hc := congrArg (fun Z ↦ X⁻¹ * Z * X⁻¹) h1
      rw [hconj1] at hc
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hXi_symm, hc]
      simp only [Matrix.mul_assoc]
    · have hc := congrArg (X⁻¹ * ·) h2
      rw [Matrix.mul_sub, ← Matrix.mul_assoc X⁻¹ X B, hX_inv_mul, Matrix.one_mul,
        ← Matrix.mul_assoc] at hc
      rwa [Matrix.transpose_transpose]
    · rwa [Matrix.transpose_transpose]
  · rintro ⟨_, h1, h2, h3⟩
    refine ⟨hX, ?_, ?_, ?_⟩
    · have hc := congrArg (fun Z ↦ X * Z * X) h1
      have hlhs : X * (-A * X⁻¹ - X⁻¹ * Aᵀ) * X = -Aᵀ * X - X * A := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.mul_assoc X (A * X⁻¹) X, Matrix.mul_assoc A X⁻¹ X, hX_inv_mul, Matrix.mul_one,
          ← Matrix.mul_assoc X X⁻¹ Aᵀ, hX_mul_inv, Matrix.one_mul, Matrix.neg_mul]
        ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
      have hrhs : X * (X⁻¹ * Lᵀ * (X⁻¹ * Lᵀ)ᵀ) * X = Lᵀ * L := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hXi_symm]
        calc X * (X⁻¹ * Lᵀ * (L * X⁻¹)) * X
            = (X * X⁻¹) * (Lᵀ * L) * (X⁻¹ * X) := by simp only [Matrix.mul_assoc]
          _ = Lᵀ * L := by rw [hX_mul_inv, hX_inv_mul, Matrix.one_mul, Matrix.mul_one]
      rwa [hlhs, hrhs] at hc
    · have hc := congrArg (X * ·) h2
      rw [Matrix.mul_sub, ← Matrix.mul_assoc X X⁻¹ Cᵀ, hX_mul_inv, Matrix.one_mul,
        Matrix.transpose_transpose] at hc
      have hrhs : X * (X⁻¹ * Lᵀ * M) = Lᵀ * M := by
        calc X * (X⁻¹ * Lᵀ * M) = (X * X⁻¹) * (Lᵀ * M) := by simp only [Matrix.mul_assoc]
          _ = Lᵀ * M := by rw [hX_mul_inv, Matrix.one_mul]
      rwa [hrhs] at hc
    · rwa [Matrix.transpose_transpose] at h3

/-- **Dual ARE equivalence (`BreU21.tex:443-449`)**: For `X > 0`, `X` solves the primal positive
real ARE (2.12) if and only if `X⁻¹` solves the dual positive real ARE (2.14b). -/
theorem isPositiveRealARE_iff_isDualPositiveRealARE_inv [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    IsPositiveRealARE A B C D X ↔ IsDualPositiveRealARE A B C D X⁻¹ := by
  have hX_det : IsUnit X.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  have hX_inv_mul : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX_det
  have hX_mul_inv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_det
  have hconj : X⁻¹ * (-Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X)) * X⁻¹ =
      -(A * X⁻¹ + X⁻¹ * Aᵀ + (B - X⁻¹ * Cᵀ) * (D + Dᵀ)⁻¹ * (Bᵀ - C * X⁻¹)) := by
    have h1 : X⁻¹ * (-Aᵀ * X - X * A) * X⁻¹ = -(A * X⁻¹ + X⁻¹ * Aᵀ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc X⁻¹ (Aᵀ * X) X⁻¹, Matrix.mul_assoc Aᵀ X X⁻¹, hX_mul_inv, Matrix.mul_one,
        ← Matrix.mul_assoc X⁻¹ X A, hX_inv_mul, Matrix.one_mul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring
    have h2 : X⁻¹ * ((Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X)) * X⁻¹ =
        (B - X⁻¹ * Cᵀ) * (D + Dᵀ)⁻¹ * (Bᵀ - C * X⁻¹) := by
      have hL : X⁻¹ * (Cᵀ - X * B) = -(B - X⁻¹ * Cᵀ) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc X⁻¹ X B, hX_inv_mul, Matrix.one_mul, neg_sub]
      have hR : (C - Bᵀ * X) * X⁻¹ = -(Bᵀ - C * X⁻¹) := by
        rw [Matrix.sub_mul, Matrix.mul_assoc Bᵀ X X⁻¹, hX_mul_inv, Matrix.mul_one, neg_sub]
      calc X⁻¹ * ((Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X)) * X⁻¹
          = (X⁻¹ * (Cᵀ - X * B)) * (D + Dᵀ)⁻¹ * ((C - Bᵀ * X) * X⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = (-(B - X⁻¹ * Cᵀ)) * (D + Dᵀ)⁻¹ * (-(Bᵀ - C * X⁻¹)) := by rw [hL, hR]
        _ = (B - X⁻¹ * Cᵀ) * (D + Dᵀ)⁻¹ * (Bᵀ - C * X⁻¹) := by
            rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring
  rw [isPositiveRealARE_iff, isDualPositiveRealARE_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hX.inv.isHermitian.isSymm, ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨hX.isHermitian.isSymm, ?_⟩⟩
  · have hz := congrArg (fun Z ↦ X⁻¹ * Z * X⁻¹) h
    rw [hconj, Matrix.mul_zero, Matrix.zero_mul, neg_eq_zero] at hz; exact hz
  · have hz : X⁻¹ * (-Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X)) * X⁻¹ = 0 := by
      rw [hconj, h, neg_zero]
    have hm := congrArg (fun Z ↦ X * Z * X) hz
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hm
    calc -Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X)
        = (X * X⁻¹) * (-Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X)) *
            (X⁻¹ * X) := by rw [hX_mul_inv, hX_inv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = X * (X⁻¹ * (-Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X)) * X⁻¹) * X := by
          simp only [Matrix.mul_assoc]
      _ = 0 := hm

end LureAndARE

end Papers.arxiv_2103_13194
