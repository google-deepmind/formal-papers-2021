module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09043.Discretization
public import Papers.arxiv_2101_09043.Homotopy2DJacobian
public import Papers.arxiv_2101_09043.Homotopy2DFlags

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary `6 × 6` Counterexample Witness for Lemma 3.12(v) at `s = 3`

This auxiliary module constructs the explicit `6 × 6` normalized witness `(K, φ)` supporting
`exists_counterexample_colSupportOfRows_flagInteriorOdd_three` and
`not_forall_colSupportOfRows_flagInteriorOdd_eq` in `Homotopy2DFlagRank.lean`, verifying both
the `t = 0`, `λ = 2` homotopy equation with vanishing center diagonal `(0, 2)` and the standing
Section 3.2.1 simplicity condition `K ∉ multipleEigenvalueSet2D (stiffness2D 1 1 0)`.

## Main declarations

* `Papers.«arxiv-2101.09043».cexFlagOddVec`: normalized `6 × 6` eigenvector witness at `t = 0`.
* `Papers.«arxiv-2101.09043».cexFlagOddParam`: `6 × 6` tridiagonal parameter witness `K` with
  strictly negative off-diagonal entries.
* `Papers.«arxiv-2101.09043».cexFlagOddParam_not_mem_multipleEigenvalueSet2D`: proof that
  `cexFlagOddParam ∉ multipleEigenvalueSet2D (stiffness2D 1 1 0)` via separated Gershgorin
  disks and single-row elimination.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2101_09043

private def cexFlagOddVecZ (i j : ℕ) : ℤ :=
  if i = 0 then
    if j = 0 then 1
    else if j = 1 then 0
    else if j = 2 then 0
    else if j = 3 then 0
    else if j = 4 then 1
    else 64183349545191
  else if i = 1 then
    if j = 0 then 272
    else if j = 1 then -2
    else if j = 2 then 0
    else if j = 3 then -2
    else if j = 4 then 497335036934234
    else 141203368999421631
  else if i = 2 then
    if j = 0 then 959437
    else if j = 1 then 720810674
    else if j = 2 then 8
    else if j = 3 then 1542512898840105
    else if j = 4 then 871410547688581012
    else 225925390399074609600
  else if i = 3 then
    if j = 0 then 1820465560
    else if j = 1 then 2277761730955
    else if j = 2 then 2394693084525317
    else if j = 3 then 2020910377792694368
    else if j = 4 then 1046975361226210122644
    else 253036437246963562753036
  else if i = 4 then
    if j = 0 then 1415603577551
    else if j = 1 then 1861678085339191
    else if j = 2 then 2088593540799423152
    else if j = 3 then 1624524372686137392019
    else if j = 4 then 792176573426573426573426
    else 192307692307692307692307692
  else
    if j = 0 then 580078705078705
    else if j = 1 then 812110187110187110
    else if j = 2 then 844594594594594594594
    else if j = 3 then 625000000000000000000000
    else if j = 4 then 312500000000000000000000000
    else 100000000000000000000000000000

private def cexFlagOddVecQ (i j : ℕ) : ℚ := (cexFlagOddVecZ i j : ℚ)

private def cexDiagNumZ (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 2 then 0
  else if i = 0 ∧ j = 1 then -100
  else if i = 0 ∧ j = 3 then -200
  else if i = 1 ∧ j = 2 then -300
  else
    (if 0 < i then cexFlagOddVecZ (i - 1) j else 0) +
    (if i + 1 < 6 then cexFlagOddVecZ (i + 1) j else 0) +
    2 * (if 0 < j then cexFlagOddVecZ i (j - 1) else 0) +
    2 * (if j + 1 < 6 then cexFlagOddVecZ i (j + 1) else 0)

private def cexDiagDenZ (i j : ℕ) : ℤ :=
  if (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1
  else 2 * cexFlagOddVecZ i j

private def cexFlagOddDiagQ (i j : ℕ) : ℚ :=
  (cexDiagNumZ i j : ℚ) / (cexDiagDenZ i j : ℚ)

private def cexFlagOddParamQ (i c : ℕ) : ℚ :=
  if c % 2 = 1 then
    if i = 0 ∧ (c = 3 ∨ c = 5) then -20 else -1 / 2
  else cexFlagOddDiagQ i (c / 2)

private def cexFlagOddOuterNode (k : ℕ) : Fin 6 × Fin 6 :=
  if k = 0 then (1, 3)
  else if k = 1 then (1, 1)
  else if k = 2 then (1, 2)
  else if k = 3 then (0, 3)
  else if k = 4 then (0, 1)
  else if k = 5 then (0, 0)
  else if k = 6 then (4, 5)
  else if k = 7 then (5, 4)
  else if k = 8 then (3, 5)
  else if k = 9 then (4, 4)
  else if k = 10 then (5, 3)
  else if k = 11 then (2, 5)
  else if k = 12 then (3, 4)
  else if k = 13 then (4, 3)
  else if k = 14 then (5, 2)
  else if k = 15 then (1, 5)
  else if k = 16 then (2, 4)
  else if k = 17 then (3, 3)
  else if k = 18 then (4, 2)
  else if k = 19 then (5, 1)
  else if k = 20 then (0, 5)
  else if k = 21 then (1, 4)
  else if k = 22 then (2, 3)
  else if k = 23 then (3, 2)
  else if k = 24 then (4, 1)
  else if k = 25 then (5, 0)
  else if k = 26 then (3, 1)
  else if k = 27 then (4, 0)
  else if k = 28 then (2, 1)
  else if k = 29 then (3, 0)
  else if k = 30 then (2, 0)
  else if k = 31 then (1, 0)
  else if k = 32 then (0, 4)
  else (2, 2)

/-- Unnormalized `6 × 6` eigenvector witness for the `s = 3` Lemma 3.12(v) counterexample. -/
def cexFlagOddVec : Fin 6 × Fin 6 → ℝ :=
  fun p ↦ cexFlagOddVecQ p.1.1 p.2.1

/-- `6 × 6` tridiagonal parameter witness `K` for the `s = 3` Lemma 3.12(v) counterexample. -/
def cexFlagOddParam : TridiagParam2D 6 6 :=
  fun ic ↦ cexFlagOddParamQ ic.1.1 ic.2.1

private lemma cexDiagDenZ_ne_zero : ∀ i : Fin 6, ∀ j : Fin 6, cexDiagDenZ i.1 j.1 ≠ 0 := by
  decide

private lemma cexFlagOddVecZ_sol :
    ∀ i : Fin 6, ∀ j : Fin 6,
      ((if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 0 ∧ j.1 = 1) ∨
            (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 1 ∧ j.1 = 2)
          then 0 else cexDiagNumZ i.1 j.1) +
        (if j.1 + 1 < 6 then
          (if i.1 = 0 ∧ (2 * j.1 + 1 = 3 ∨ 2 * j.1 + 1 = 5) then -40 else -1) *
            cexFlagOddVecZ i.1 (j.1 + 1)
          else 0) +
        (if 0 < j.1 then
          (if i.1 = 0 ∧ (2 * (j.1 - 1) + 1 = 3 ∨ 2 * (j.1 - 1) + 1 = 5) then -40 else -1) *
            cexFlagOddVecZ i.1 (j.1 - 1)
          else 0)) -
      (((if i.1 + 1 < 6 then cexFlagOddVecZ (i.1 + 1) j.1 else 0) -
          2 * cexFlagOddVecZ i.1 j.1 +
          (if 0 < i.1 then cexFlagOddVecZ (i.1 - 1) j.1 else 0)) +
        ((if j.1 + 1 < 6 then cexFlagOddVecZ i.1 (j.1 + 1) else 0) -
          2 * cexFlagOddVecZ i.1 j.1 +
          (if 0 < j.1 then cexFlagOddVecZ i.1 (j.1 - 1) else 0))) -
      4 * cexFlagOddVecZ i.1 j.1 = 0 := by
  decide

private lemma cexFlagOddVecQ_zero_nodes :
    ∀ i : Fin 6, ∀ j : Fin 6,
      ((i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 0 ∧ j.1 = 1) ∨
        (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 1 ∧ j.1 = 2)) →
      cexFlagOddVecZ i.1 j.1 = 0 := by
  decide

private lemma cexFlagOddVecQ_sol :
    ∀ i : Fin 6, ∀ j : Fin 6,
      (cexFlagOddParamQ i.1 (2 * j.1) * cexFlagOddVecQ i.1 j.1 +
        (if j.1 + 1 < 6 then cexFlagOddParamQ i.1 (2 * j.1 + 1) * cexFlagOddVecQ i.1 (j.1 + 1)
          else 0) +
        (if 0 < j.1 then cexFlagOddParamQ i.1 (2 * (j.1 - 1) + 1) * cexFlagOddVecQ i.1 (j.1 - 1)
          else 0)) +
      ((1 / 2 : ℚ) * (-((if i.1 + 1 < 6 then cexFlagOddVecQ (i.1 + 1) j.1 else 0) -
          2 * cexFlagOddVecQ i.1 j.1 + (if 0 < i.1 then cexFlagOddVecQ (i.1 - 1) j.1 else 0)) /
          1 ^ 2 -
        ((if j.1 + 1 < 6 then cexFlagOddVecQ i.1 (j.1 + 1) else 0) -
          2 * cexFlagOddVecQ i.1 j.1 +
          (if 0 < j.1 then cexFlagOddVecQ i.1 (j.1 - 1) else 0)) / 1 ^ 2) +
        0 * cexFlagOddVecQ i.1 j.1) - 2 * cexFlagOddVecQ i.1 j.1 = 0 := by
  intro i j
  have hz := congrArg (Int.cast (R := ℚ)) (cexFlagOddVecZ_sol i j)
  have hden := cexDiagDenZ_ne_zero i j
  have hdiag : cexFlagOddParamQ i.1 (2 * j.1) * cexFlagOddVecQ i.1 j.1 =
      (1 / 2 : ℚ) * (if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 0 ∧ j.1 = 1) ∨
          (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 1 ∧ j.1 = 2)
        then (0 : ℚ) else (cexDiagNumZ i.1 j.1 : ℚ)) := by
    simp only [cexFlagOddParamQ, show (2 * j.1) % 2 ≠ 1 by omega, ↓reduceIte,
      show (2 * j.1) / 2 = j.1 by omega, cexFlagOddDiagQ, cexFlagOddVecQ]
    split_ifs with h0
    · rw [cexFlagOddVecQ_zero_nodes i j h0]; simp
    · simp only [cexDiagDenZ, h0, ↓reduceIte] at hden ⊢
      push_cast
      have hv0 : (cexFlagOddVecZ i.1 j.1 : ℚ) ≠ 0 := by
        intro hv; apply hden
        exact Int.cast_injective (by simp [hv] : ((2 * cexFlagOddVecZ i.1 j.1 : ℤ) : ℚ) = 0)
      field_simp [hv0]
  have hp1 : cexFlagOddParamQ i.1 (2 * j.1 + 1) =
      (1 / 2 : ℚ) * (if i.1 = 0 ∧ (2 * j.1 + 1 = 3 ∨ 2 * j.1 + 1 = 5) then -40 else -1) := by
    simp only [cexFlagOddParamQ, show (2 * j.1 + 1) % 2 = 1 by omega, ↓reduceIte]
    split_ifs <;> norm_num
  have hp2 : 0 < j.1 → cexFlagOddParamQ i.1 (2 * (j.1 - 1) + 1) =
      (1 / 2 : ℚ) *
        (if i.1 = 0 ∧ (2 * (j.1 - 1) + 1 = 3 ∨ 2 * (j.1 - 1) + 1 = 5) then -40 else -1) := by
    intro _
    simp only [cexFlagOddParamQ, show (2 * (j.1 - 1) + 1) % 2 = 1 by omega, ↓reduceIte]
    split_ifs <;> norm_num
  have hpull' : ∀ (P : Prop) [Decidable P] (x : ℚ),
      (if P then (1 / 2 : ℚ) * x else 0) = (1 / 2 : ℚ) * (if P then x else 0) :=
    fun _ _ _ ↦ by split_ifs <;> ring
  have hcast_ite : ∀ (P : Prop) [Decidable P] (a b : ℤ),
      ((if P then a else b : ℤ) : ℚ) = if P then (a : ℚ) else (b : ℚ) :=
    fun _ _ _ _ ↦ by split_ifs <;> simp
  have h40 : ((-40 : ℤ) : ℚ) = -40 := by norm_num
  have h1z : ((-1 : ℤ) : ℚ) = -1 := by norm_num
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_zero, Int.cast_ofNat,
    hcast_ite, h40, h1z] at hz
  rw [hdiag, hp1]
  by_cases hj0 : 0 < j.1
  · simp only [hj0, ↓reduceIte, hp2 hj0, cexFlagOddVecQ, one_pow, div_one, zero_mul, add_zero,
      mul_assoc, hpull'] at hz ⊢
    linarith
  · simp only [hj0, ↓reduceIte, cexFlagOddVecQ, one_pow, div_one, zero_mul, add_zero,
      mul_assoc, hpull'] at hz ⊢
    linarith

/-- The witness `(cexFlagOddParam, cexFlagOddVec)` satisfies `(A(K) + D - 2 I) φ = 0`. -/
theorem cexFlagOddVec_sol :
    randomBlockTridiag2D cexFlagOddParam *ᵥ cexFlagOddVec +
      stiffness2D 1 1 0 *ᵥ cexFlagOddVec - (2 : ℝ) • cexFlagOddVec = 0 := by
  ext ⟨i, j⟩
  rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    randomBlockTridiag2D_mulVec_apply, stiffness2D_mulVec_apply,
    NumericalAnalysis.dirichletLaplacian2DApply_def]
  have h := congrArg (Rat.cast (K := ℝ)) (cexFlagOddVecQ_sol i j)
  dsimp only [cexFlagOddVec, cexFlagOddParam, Pi.zero_apply]
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> exact h

/-- All tridiagonal off-diagonal entries of `cexFlagOddParam` are strictly negative. -/
theorem cexFlagOddParam_offDiag_neg :
    ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * 6 - 1),
      cexFlagOddParam (i, ⟨2 * j + 1, hj⟩) < 0 := by
  intro i j hj
  simp only [cexFlagOddParam, cexFlagOddParamQ, show (2 * j + 1) % 2 = 1 by omega, ↓reduceIte]
  split_ifs <;> norm_num

/-- The `(0, 2)` diagonal entry of `homotopyOp2D (stiffness2D 1 1 0) cexFlagOddParam 2 0` is `0`.
-/
theorem cexFlagOdd_diag0 :
    homotopyOp2D (stiffness2D 1 1 0) cexFlagOddParam 2 0
      ((0 : Fin 6), (2 : Fin 6)) ((0 : Fin 6), (2 : Fin 6)) = 0 := by
  rw [homotopyOp2D_stiffness2D_diag]
  simp only [cexFlagOddParam, cexFlagOddParamQ, cexFlagOddDiagQ, cexDiagNumZ, cexDiagDenZ,
    Pi.zero_apply]
  norm_num

/-- The vector `cexFlagOddVec` is strictly positive at `(0, 0)` and vanishes on `j = 1, 2, 3` of
column `0`, while staying nonzero at `(0, 4)`. -/
theorem cexFlagOddVec_col0_props :
    0 < cexFlagOddVec (0, 0) ∧
    cexFlagOddVec (0, 1) = 0 ∧ cexFlagOddVec (0, 2) = 0 ∧ cexFlagOddVec (0, 3) = 0 ∧
    cexFlagOddVec (0, 4) ≠ 0 := by
  simp only [cexFlagOddVec, cexFlagOddVecQ, cexFlagOddVecZ]
  norm_num

private lemma det_sign_of_strictlyDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| < |B i i|) :
    0 < B.det * (-1 : ℝ) ^ (Finset.univ.filter (fun i : ι ↦ B i i < 0)).card := by
  classical
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ B i i)
  let E : Matrix ι ι ℝ := B - D
  let C (u : ℝ) : Matrix ι ι ℝ := D + u • E
  have hC_diag : ∀ u i, C u i i = B i i := fun u i ↦ by simp [C, D, E]
  have hC_dom : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, |C u i j| < |C u i i| := by
    intro u hu i
    rw [hC_diag]
    refine lt_of_le_of_lt (Finset.sum_le_sum fun j hj ↦ ?_) (hdom i)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hij : i ≠ j := hji.symm
    have hCij : C u i j = u * B i j := by simp [C, D, E, hij]
    rw [hCij, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  have hC_det_ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, (C u).det ≠ 0 := by
    intro u hu hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|)
      ⟨k, Finset.mem_univ k⟩
    have hv_pos : 0 < |v i₀| := lt_of_lt_of_le (abs_pos.mpr hk) (hi₀ k (Finset.mem_univ k))
    have hrow := congrFun hv_mul i₀
    simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hrow
    have heq : C u i₀ i₀ * v i₀ = -∑ j ∈ Finset.univ.erase i₀, C u i₀ j * v j :=
      eq_neg_of_add_eq_zero_left hrow
    have hle : |C u i₀ i₀| * |v i₀| ≤ (∑ j ∈ Finset.univ.erase i₀, |C u i₀ j|) * |v i₀| := by
      calc |C u i₀ i₀| * |v i₀|
          = |C u i₀ i₀ * v i₀| := (abs_mul _ _).symm
        _ = |∑ j ∈ Finset.univ.erase i₀, C u i₀ j * v j| := by rw [heq, abs_neg]
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, |C u i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i₀, |C u i₀ j| * |v j| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, |C u i₀ j| * |v i₀| :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i₀, |C u i₀ j|) * |v i₀| := (Finset.sum_mul _ _ _).symm
    have hlt := mul_lt_mul_of_pos_right (hC_dom u hu i₀) hv_pos
    linarith
  let S : Finset ι := Finset.univ.filter (fun i : ι ↦ B i i < 0)
  let f : ℝ → ℝ := fun u ↦ (C u).det * (-1 : ℝ) ^ S.card
  have hf_cont : Continuous f := by
    have hC_det_cont : Continuous (fun u ↦ (C u).det) := by
      simp_rw [Matrix.det_apply]
      fun_prop
    exact hC_det_cont.mul continuous_const
  have hf0 : 0 < f 0 := by
    have hC0 : C 0 = D := by ext i j; simp [C]
    dsimp only [f]
    rw [hC0, Matrix.det_diagonal]
    have hterm : ∀ i : ι, 0 < B i i * (if B i i < 0 then (-1 : ℝ) else 1) := fun i ↦ by
      have hne : B i i ≠ 0 := by
        have hi := lt_of_le_of_lt
          (Finset.sum_nonneg fun j _ ↦ abs_nonneg (B i j)) (hdom i)
        exact abs_pos.mp hi
      split_ifs with hlt
      · linarith
      · have hpos : 0 < B i i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        linarith
    have hprod : 0 < ∏ i : ι, (B i i * (if B i i < 0 then (-1 : ℝ) else 1)) :=
      Finset.prod_pos fun i _ ↦ hterm i
    rw [Finset.prod_mul_distrib] at hprod
    have hsign : (∏ i : ι, (if B i i < 0 then (-1 : ℝ) else 1)) = (-1 : ℝ) ^ S.card := by
      simp [S, Finset.prod_ite]
    rwa [hsign] at hprod
  have hf1_ne : f 1 ≠ 0 :=
    mul_ne_zero (hC_det_ne 1 ⟨zero_le_one, le_rfl⟩) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hC1 : C 1 = B := by ext i j; simp [C, E]
  suffices h : 0 < f 1 by simpa [f, S, hC1] using h
  by_contra hf1_le
  have hf1_lt : f 1 < 0 := lt_of_le_of_ne (not_lt.mp hf1_le) hf1_ne
  obtain ⟨u, hu_mem, hu_zero⟩ := intermediate_value_Ioo' (zero_le_one : (0 : ℝ) ≤ 1)
    hf_cont.continuousOn ⟨hf1_lt, hf0⟩
  have hu_det : (C u).det = 0 :=
    (mul_eq_zero.mp hu_zero).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact hC_det_ne u ⟨hu_mem.1.le, hu_mem.2.le⟩ hu_det

private lemma separable_charpoly_of_distinct_real_roots_flag
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (r : Fin (Fintype.card ι) → ℝ) (hinj : Function.Injective r)
    (hroot : ∀ k, M.charpoly.IsRoot (r k)) :
    M.charpoly.Separable := by
  let p := M.charpoly
  have hp_ne : p ≠ 0 := M.charpoly_monic.ne_zero
  have hdeg : p.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  have hsub : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact hroot k
  have hcard1 : Fintype.card ι ≤ p.roots.toFinset.card := by
    calc Fintype.card ι = (Finset.univ.image r).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hcard2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hcard3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hroots_eq : p.roots.card = p.natDegree := by omega
  have hfinset_eq : p.roots.toFinset.card = p.roots.card := by omega
  have hsplits : p.Splits := Polynomial.splits_iff_card_roots.mpr hroots_eq
  have hnodup : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hfinset_eq
  exact (Polynomial.nodup_roots_iff_of_splits hp_ne hsplits).mp hnodup

private lemma cexM_entry_ne (p q : Fin 6 × Fin 6) (hpq : p ≠ q) :
    homotopyOp2D (stiffness2D 1 1 0) cexFlagOddParam 2 0 p q =
      if p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1) then
        (cexFlagOddParamQ p.1.1 (2 * min p.2.1 q.2.1 + 1) : ℝ) - 1 / 2
      else if p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) then -(1 / 2 : ℝ)
      else 0 := by
  rcases p with ⟨i₁, j₁⟩
  rcases q with ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂
  · subst hi
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hpq (congrArg (Prod.mk i₁) h)
    by_cases hsup : j₁.1 + 1 = j₂.1
    · have hmin : min j₁.1 j₂.1 = j₁.1 := Nat.min_eq_left (by omega)
      simp only [hsup, true_or, and_self, ↓reduceIte]
      rw [homotopyOp2D_stiffness2D_vert_super 1 1 0 cexFlagOddParam 2 0 i₁ j₁ j₂ hsup]
      simp [cexFlagOddParam, hmin]
    · by_cases hsub : j₂.1 + 1 = j₁.1
      · have hmin : min j₁.1 j₂.1 = j₂.1 := Nat.min_eq_right (by omega)
        simp only [hsub, or_true, and_self, ↓reduceIte]
        rw [homotopyOp2D_stiffness2D_vert_sub 1 1 0 cexFlagOddParam 2 0 i₁ j₁ j₂ hsub]
        simp [cexFlagOddParam, hmin]
      · have hnadj : ¬ GridAdj (i₁, j₁) (i₁, j₂) := by
          rw [gridAdj_iff_cases]; simp [hj_ne, hsup, hsub]
        simp only [hsup, hsub, or_self, and_false, hj_ne, false_and, ↓reduceIte]
        rw [homotopyOp2D_stiffness2D_of_not_adj 1 1 0 cexFlagOddParam 2 0 (i₁, j₁) (i₁, j₂) hpq
          hnadj]
  · simp only [hi, false_and, ↓reduceIte]
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hadj1 : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1
      · simp only [hadj1, and_self, ↓reduceIte]
        rw [homotopyOp2D_stiffness2D_horiz_adj 1 1 0 cexFlagOddParam 2 0 i₁ i₂ j₁ hadj1]
        norm_num
      · have hnadj : ¬ GridAdj (i₁, j₁) (i₂, j₁) := by
          rw [gridAdj_iff_cases]; simp [hi, hadj1]
        simp only [hadj1, and_false, ↓reduceIte]
        rw [homotopyOp2D_stiffness2D_of_not_adj 1 1 0 cexFlagOddParam 2 0 (i₁, j₁) (i₂, j₁) hpq
          hnadj]
    · have hnadj : ¬ GridAdj (i₁, j₁) (i₂, j₂) := by
        rw [gridAdj_iff_cases]; simp [hi, hj]
      simp only [hj, false_and, ↓reduceIte]
      rw [homotopyOp2D_stiffness2D_of_not_adj 1 1 0 cexFlagOddParam 2 0 (i₁, j₁) (i₂, j₂) hpq hnadj]

private def cexVTermQ (i j k : Fin 6) : ℚ :=
  if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then
    |cexFlagOddParamQ i.1 (2 * min j.1 k.1 + 1) - 1 / 2|
  else 0

private def cexHTermQ (i k : Fin 6) : ℚ :=
  if i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 then 1 / 2 else 0

private lemma cexVTermQ_nonneg (i j k : Fin 6) : 0 ≤ cexVTermQ i j k := by
  dsimp [cexVTermQ]; split_ifs <;> positivity

private lemma cexHTermQ_nonneg (i k : Fin 6) : 0 ≤ cexHTermQ i k := by
  dsimp [cexHTermQ]; split_ifs <;> positivity

private def cexVTerm2N (i j k : Fin 6) : ℕ :=
  if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then
    if i.1 = 0 ∧ (2 * min j.1 k.1 + 1 = 3 ∨ 2 * min j.1 k.1 + 1 = 5) then 41 else 2
  else 0

private def cexHTerm2N (i k : Fin 6) : ℕ :=
  if i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 then 1 else 0

private lemma cexRowBoundN_le :
    ∀ p : Fin 6 × Fin 6,
      (∑ k : Fin 6, cexVTerm2N p.1 p.2 k) + (∑ k : Fin 6, cexHTerm2N p.1 k) ≤
        if p = (0, 2) then 84 else if p = (5, 5) then 3 else 44 := by
  decide

private lemma cexRowBoundQ_le (p : Fin 6 × Fin 6) :
    (∑ k : Fin 6, cexVTermQ p.1 p.2 k) + (∑ k : Fin 6, cexHTermQ p.1 k) ≤
      if p = (0, 2) then 42 else if p = (5, 5) then 3 / 2 else 22 := by
  have hV : ∀ i j k : Fin 6, cexVTermQ i j k = (cexVTerm2N i j k : ℚ) / 2 := fun i j k ↦ by
    dsimp [cexVTermQ, cexVTerm2N, cexFlagOddParamQ]
    simp only [show (2 * min j.1 k.1 + 1) % 2 = 1 by omega, ↓reduceIte]
    split_ifs <;> norm_num
  have hH : ∀ i k : Fin 6, cexHTermQ i k = (cexHTerm2N i k : ℚ) / 2 := fun i k ↦ by
    dsimp [cexHTermQ, cexHTerm2N]
    split_ifs <;> norm_num
  simp_rw [hV, hH, ← Finset.sum_div]
  have hN := Nat.cast_le (α := ℚ).mpr (cexRowBoundN_le p)
  push_cast at hN
  split_ifs at hN ⊢ <;> linarith

private lemma cexM_offDiag_sum_le (p : Fin 6 × Fin 6) :
    ∑ q ∈ Finset.univ.erase p, |homotopyOp2D (stiffness2D 1 1 0) cexFlagOddParam 2 0 p q| ≤
      if p = (0, 2) then (42 : ℝ) else if p = (5, 5) then (3 / 2 : ℝ) else (22 : ℝ) := by
  let M := homotopyOp2D (stiffness2D 1 1 0) cexFlagOddParam 2 0
  have hle_pt : ∀ q ∈ Finset.univ.erase p, |M p q| ≤
      (if p.1 = q.1 then (cexVTermQ p.1 p.2 q.2 : ℝ) else 0) +
        (if p.2 = q.2 then (cexHTermQ p.1 q.1 : ℝ) else 0) := by
    intro q hq
    have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    dsimp only [M]
    rw [cexM_entry_ne p q hpq]
    by_cases h1 : p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)
    · have h2 : p.2 ≠ q.2 := by
        intro heq; rcases h1.2 with h | h <;> (have := congrArg Fin.val heq; omega)
      simp only [h1, h2, ↓reduceIte, add_zero]
      simp [cexVTermQ, h1.2]
    · by_cases h2 : p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)
      · have h1' : p.1 ≠ q.1 := by
          intro heq; rcases h2.2 with h | h <;> (have := congrArg Fin.val heq; omega)
        simp only [h2, h1', ↓reduceIte, zero_add]
        simp [cexHTermQ, h2.2]
      · simp only [h1, h2, ↓reduceIte, abs_zero]
        refine add_nonneg ?_ ?_
        · split_ifs
          · exact Rat.cast_nonneg.mpr (cexVTermQ_nonneg _ _ _)
          · exact le_rfl
        · split_ifs
          · exact Rat.cast_nonneg.mpr (cexHTermQ_nonneg _ _)
          · exact le_rfl
  have hsum_split : ∑ q ∈ Finset.univ.erase p, |M p q| ≤
      (∑ k : Fin 6, (cexVTermQ p.1 p.2 k : ℝ)) + (∑ k : Fin 6, (cexHTermQ p.1 k : ℝ)) := by
    calc ∑ q ∈ Finset.univ.erase p, |M p q|
        ≤ ∑ q ∈ Finset.univ.erase p,
            ((if p.1 = q.1 then (cexVTermQ p.1 p.2 q.2 : ℝ) else 0) +
              (if p.2 = q.2 then (cexHTermQ p.1 q.1 : ℝ) else 0)) := Finset.sum_le_sum hle_pt
      _ ≤ ∑ q : Fin 6 × Fin 6,
            ((if p.1 = q.1 then (cexVTermQ p.1 p.2 q.2 : ℝ) else 0) +
              (if p.2 = q.2 then (cexHTermQ p.1 q.1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun q _ _ ↦ ?_
          refine add_nonneg ?_ ?_
          · split_ifs
            · exact Rat.cast_nonneg.mpr (cexVTermQ_nonneg _ _ _)
            · exact le_rfl
          · split_ifs
            · exact Rat.cast_nonneg.mpr (cexHTermQ_nonneg _ _)
            · exact le_rfl
      _ = (∑ q : Fin 6 × Fin 6, if p.1 = q.1 then (cexVTermQ p.1 p.2 q.2 : ℝ) else 0) +
            (∑ q : Fin 6 × Fin 6, if p.2 = q.2 then (cexHTermQ p.1 q.1 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = (∑ k : Fin 6, (cexVTermQ p.1 p.2 k : ℝ)) + (∑ k : Fin 6, (cexHTermQ p.1 k : ℝ)) := by
          congr 1
          · rw [Fintype.sum_prod_type]
            have hinner : ∀ i : Fin 6,
                (∑ k : Fin 6, if p.1 = i then (cexVTermQ p.1 p.2 k : ℝ) else 0) =
                if i = p.1 then ∑ k : Fin 6, (cexVTermQ p.1 p.2 k : ℝ) else 0 := fun i ↦ by
              by_cases hi : i = p.1 <;> simp [hi, eq_comm]
            simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          · rw [Fintype.sum_prod_type_right]
            have hinner : ∀ j : Fin 6,
                (∑ k : Fin 6, if p.2 = j then (cexHTermQ p.1 k : ℝ) else 0) =
                if j = p.2 then ∑ k : Fin 6, (cexHTermQ p.1 k : ℝ) else 0 := fun j ↦ by
              by_cases hj : j = p.2 <;> simp [hj, eq_comm]
            simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcast : (∑ k : Fin 6, (cexVTermQ p.1 p.2 k : ℝ)) + (∑ k : Fin 6, (cexHTermQ p.1 k : ℝ)) ≤
      if p = (0, 2) then (42 : ℝ) else if p = (5, 5) then (3 / 2 : ℝ) else (22 : ℝ) := by
    have hqb := Rat.cast_le (K := ℝ).mpr (cexRowBoundQ_le p)
    simp only [Rat.cast_add, Rat.cast_sum] at hqb
    split_ifs at hqb ⊢ <;> norm_num at hqb <;> linarith
  exact hsum_split.trans hcast

private def cexDiagSNumZ (i j : ℕ) : ℤ :=
  if cexDiagDenZ i j < 0 then -cexDiagNumZ i j else cexDiagNumZ i j

private def cexDiagSDenZ (i j : ℕ) : ℤ :=
  |cexDiagDenZ i j|

private lemma cexDiagSDenZ_pos : ∀ i : Fin 6, ∀ j : Fin 6, 0 < cexDiagSDenZ i.1 j.1 := by
  decide

private lemma cexFlagOddDiagQ_eq_S (i j : Fin 6) :
    cexFlagOddDiagQ i.1 j.1 = (cexDiagSNumZ i.1 j.1 : ℚ) / (cexDiagSDenZ i.1 j.1 : ℚ) := by
  dsimp [cexFlagOddDiagQ, cexDiagSNumZ, cexDiagSDenZ]
  by_cases hneg : cexDiagDenZ i.1 j.1 < 0
  · simp only [hneg, ↓reduceIte, abs_of_neg hneg]
    push_cast; ring
  · simp only [hneg, ↓reduceIte, abs_of_nonneg (not_lt.mp hneg)]

private lemma cexOuter_gap_stepZ :
    ∀ k : Fin 33,
      cexDiagSNumZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 *
          cexDiagSDenZ (cexFlagOddOuterNode (k.1 + 1)).1.1
            (cexFlagOddOuterNode (k.1 + 1)).2.1 +
        50 * cexDiagSDenZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 *
          cexDiagSDenZ (cexFlagOddOuterNode (k.1 + 1)).1.1
            (cexFlagOddOuterNode (k.1 + 1)).2.1 ≤
        cexDiagSNumZ (cexFlagOddOuterNode (k.1 + 1)).1.1
            (cexFlagOddOuterNode (k.1 + 1)).2.1 *
          cexDiagSDenZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 := by
  decide

private lemma cexOuter_absZ :
    ∀ k : Fin 34,
      100 * cexDiagSDenZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 ≤
        |cexDiagSNumZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1| := by
  decide

private lemma cex55_absZ : 100 * |cexDiagSNumZ 5 5| < cexDiagSDenZ 5 5 := by
  decide

private lemma cexOuter_gap_stepQ (k : Fin 33) :
    cexFlagOddDiagQ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 + 50 ≤
      cexFlagOddDiagQ (cexFlagOddOuterNode (k.1 + 1)).1.1
        (cexFlagOddOuterNode (k.1 + 1)).2.1 := by
  rw [cexFlagOddDiagQ_eq_S, cexFlagOddDiagQ_eq_S]
  have hd1 : (0 : ℚ) < cexDiagSDenZ (cexFlagOddOuterNode k.1).1.1
      (cexFlagOddOuterNode k.1).2.1 := Int.cast_pos.mpr (cexDiagSDenZ_pos _ _)
  have hd2 : (0 : ℚ) < cexDiagSDenZ (cexFlagOddOuterNode (k.1 + 1)).1.1
      (cexFlagOddOuterNode (k.1 + 1)).2.1 := Int.cast_pos.mpr (cexDiagSDenZ_pos _ _)
  have hZ := Int.cast_le (R := ℚ).mpr (cexOuter_gap_stepZ k)
  push_cast at hZ
  have hadd : (cexDiagSNumZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 : ℚ) /
      (cexDiagSDenZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 : ℚ) + 50 =
      ((cexDiagSNumZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 : ℚ) +
        50 * (cexDiagSDenZ (cexFlagOddOuterNode k.1).1.1
          (cexFlagOddOuterNode k.1).2.1 : ℚ)) /
      (cexDiagSDenZ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1 : ℚ) := by
    field_simp [hd1.ne']
  rw [hadd, div_le_div_iff₀ hd1 hd2]
  linarith

private lemma cexOuter_absQ (k : Fin 34) :
    100 ≤ |cexFlagOddDiagQ (cexFlagOddOuterNode k.1).1.1 (cexFlagOddOuterNode k.1).2.1| := by
  rw [cexFlagOddDiagQ_eq_S, abs_div]
  have hd : (0 : ℚ) < cexDiagSDenZ (cexFlagOddOuterNode k.1).1.1
      (cexFlagOddOuterNode k.1).2.1 := Int.cast_pos.mpr (cexDiagSDenZ_pos _ _)
  rw [abs_of_pos hd, le_div_iff₀ hd]
  have hZ := Int.cast_le (R := ℚ).mpr (cexOuter_absZ k)
  push_cast at hZ
  exact hZ

private lemma cex55_absQ : |cexFlagOddDiagQ 5 5| < (1 / 100 : ℚ) := by
  change |cexFlagOddDiagQ (5 : Fin 6).1 (5 : Fin 6).1| < (1 / 100 : ℚ)
  rw [cexFlagOddDiagQ_eq_S, abs_div]
  have hd : (0 : ℚ) < cexDiagSDenZ (5 : Fin 6).1 (5 : Fin 6).1 :=
    Int.cast_pos.mpr (cexDiagSDenZ_pos 5 5)
  rw [abs_of_pos hd, div_lt_iff₀ hd]
  have hZ := Int.cast_lt (R := ℚ).mpr cex55_absZ
  push_cast at hZ
  change 100 * |(cexDiagSNumZ (5 : Fin 6).1 (5 : Fin 6).1 : ℚ)| <
    (cexDiagSDenZ (5 : Fin 6).1 (5 : Fin 6).1 : ℚ) at hZ
  linarith

private lemma cexM_diag_eq (p : Fin 6 × Fin 6) :
    homotopyOp2D (stiffness2D 1 1 0) cexFlagOddParam 2 0 p p =
      (cexFlagOddDiagQ p.1.1 p.2.1 : ℝ) := by
  rw [homotopyOp2D_stiffness2D_diag]
  simp only [cexFlagOddParam, cexFlagOddParamQ, Pi.zero_apply, sub_zero, one_pow,
    div_one, show (2 * p.2.1) % 2 = 0 by omega, show (2 * p.2.1) / 2 = p.2.1 by omega]
  norm_num

private lemma sum_erase_ite_zero_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : b ≠ a) (f : ι → ℝ) :
    ∑ q ∈ Finset.univ.erase a, (if q = b then (0 : ℝ) else f q) =
      ∑ q ∈ (Finset.univ.erase b).erase a, f q := by
  have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  have hswap : (Finset.univ.erase a).erase b = (Finset.univ.erase b).erase a := by
    ext x; simp only [Finset.mem_erase]; tauto
  rw [← Finset.add_sum_erase _ _ hmem]
  simp only [↓reduceIte, zero_add]
  rw [hswap]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqb : q ≠ b := (Finset.mem_erase.mp (hswap ▸ hq)).1
  simp only [hqb, ↓reduceIte]

private lemma cexM_two_sign_helper :
    let M : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ :=
      homotopyOp2D (stiffness2D 1 1 0) cexFlagOddParam 2 0
    let d : Fin 6 × Fin 6 → ℝ := fun p ↦ (cexFlagOddDiagQ p.1.1 p.2.1 : ℝ)
    0 < M.charpoly.eval 2 *
      (-1 : ℝ) ^ (insert ((0 : Fin 6), (2 : Fin 6))
        (Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ (50 : ℝ) < d p))).card := by
  intro M d
  let B : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ := Matrix.scalar (Fin 6 × Fin 6) 2 - M
  have hB_diag : ∀ p, B p p = 2 - d p := fun p ↦ by simp [B, M, d, cexM_diag_eq p]
  have hB_off : ∀ p q, p ≠ q → B p q = -M p q := fun p q hpq ↦ by
    simp only [B, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hpq, ↓reduceIte,
      zero_sub]
  let p₀ : Fin 6 × Fin 6 := (0, 2)
  let p₁ : Fin 6 × Fin 6 := (0, 1)
  let p₃ : Fin 6 × Fin 6 := (0, 3)
  let p₂ : Fin 6 × Fin 6 := (1, 2)
  let c : Fin 6 × Fin 6 → ℝ := fun q ↦
    if q = p₀ then 1
    else if q = p₁ then -(B p₀ p₁ / B p₁ p₁)
    else if q = p₃ then -(B p₀ p₃ / B p₃ p₃)
    else if q = p₂ then -(B p₀ p₂ / B p₂ p₂)
    else 0
  have hc_p0 : c p₀ = 1 := rfl
  let B' : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ := B.updateRow p₀ (∑ q, c q • B q)
  have hdet_eq : B'.det = B.det := by rw [Matrix.det_updateRow_sum, hc_p0, one_smul]
  have hB_ne_01 : B p₁ p₁ = 102 := by
    norm_num [hB_diag p₁, d, cexFlagOddDiagQ, cexDiagNumZ, cexDiagDenZ, p₁]
  have hB_ne_03 : B p₃ p₃ = 202 := by
    norm_num [hB_diag p₃, d, cexFlagOddDiagQ, cexDiagNumZ, cexDiagDenZ, p₃]
  have hB_ne_12 : B p₂ p₂ = 302 := by
    norm_num [hB_diag p₂, d, cexFlagOddDiagQ, cexDiagNumZ, cexDiagDenZ, p₂]
  have hB_off_01 : B p₀ p₁ = 41 / 2 := by
    rw [hB_off p₀ p₁ (by decide)]; dsimp only [M]
    rw [cexM_entry_ne p₀ p₁ (by decide)]; norm_num [cexFlagOddParamQ, p₀, p₁]
  have hB_off_03 : B p₀ p₃ = 41 / 2 := by
    rw [hB_off p₀ p₃ (by decide)]; dsimp only [M]
    rw [cexM_entry_ne p₀ p₃ (by decide)]; norm_num [cexFlagOddParamQ, p₀, p₃]
  have hB_off_12 : B p₀ p₂ = 1 / 2 := by
    rw [hB_off p₀ p₂ (by decide)]; dsimp only [M]
    rw [cexM_entry_ne p₀ p₂ (by decide)]; norm_num [cexFlagOddParamQ, p₀, p₂]
  have hrow_eq : ∀ q, B' p₀ q =
      B p₀ q - (41 / 204 : ℝ) * B p₁ q - (41 / 404 : ℝ) * B p₃ q -
        (1 / 604 : ℝ) * B p₂ q := fun q ↦ by
    simp only [B', Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum4 : ∀ r : Fin 6 × Fin 6, c r * B r q =
        (if r = p₀ then B p₀ q else 0) +
        (if r = p₁ then -(41 / 204 : ℝ) * B p₁ q else 0) +
        (if r = p₃ then -(41 / 404 : ℝ) * B p₃ q else 0) +
        (if r = p₂ then -(1 / 604 : ℝ) * B p₂ q else 0) := fun r ↦ by
      dsimp only [c]
      by_cases hr0 : r = p₀
      · subst hr0; simp [p₀, p₁, p₃, p₂]
      · by_cases hr1 : r = p₁
        · subst hr1
          simp only [hr0, ↓reduceIte, p₀, p₁, p₃, p₂]
          simp only [show ¬ ((0 : Fin 6), (1 : Fin 6)) = (0, 3) by decide,
            show ¬ ((0 : Fin 6), (1 : Fin 6)) = (1, 2) by decide, ↓reduceIte, zero_add, add_zero]
          rw [hB_off_01, hB_ne_01]; norm_num
        · by_cases hr3 : r = p₃
          · subst hr3
            simp only [hr0, hr1, ↓reduceIte, p₀, p₁, p₃, p₂]
            simp only [show ¬ ((0 : Fin 6), (3 : Fin 6)) = (1, 2) by decide, ↓reduceIte, add_zero]
            rw [hB_off_03, hB_ne_03]; norm_num
          · by_cases hr2 : r = p₂
            · subst hr2
              simp only [hr0, hr1, hr3, ↓reduceIte]
              rw [hB_off_12, hB_ne_12]; norm_num
            · simp only [hr0, hr1, hr3, hr2, ↓reduceIte]
              ring
    simp_rw [hsum4, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hB'_p0_diag : B' p₀ p₀ < -4 := by
    have h00 : B p₀ p₀ = 2 := by
      norm_num [hB_diag p₀, d, cexFlagOddDiagQ, cexDiagNumZ, cexDiagDenZ, p₀]
    have h10 : B p₁ p₀ = 41 / 2 := by
      rw [hB_off p₁ p₀ (by decide)]; dsimp only [M]
      rw [cexM_entry_ne p₁ p₀ (by decide)]; norm_num [cexFlagOddParamQ, p₀, p₁]
    have h30 : B p₃ p₀ = 41 / 2 := by
      rw [hB_off p₃ p₀ (by decide)]; dsimp only [M]
      rw [cexM_entry_ne p₃ p₀ (by decide)]; norm_num [cexFlagOddParamQ, p₀, p₃]
    have h20 : B p₂ p₀ = 1 / 2 := by
      rw [hB_off p₂ p₀ (by decide)]; dsimp only [M]
      rw [cexM_entry_ne p₂ p₀ (by decide)]; norm_num [cexFlagOddParamQ, p₀, p₂]
    rw [hrow_eq p₀, h00, h10, h30, h20]
    norm_num
  have hB'_p0_off : ∑ q ∈ Finset.univ.erase p₀, |B' p₀ q| < 1 := by
    have hq_split : ∀ q ∈ Finset.univ.erase p₀, |B' p₀ q| ≤
        (if q = p₁ ∨ q = p₃ ∨ q = p₂ then 0 else |B p₀ q|) +
        (41 / 204 : ℝ) * (if q = p₁ then 0 else |B p₁ q|) +
        (41 / 404 : ℝ) * (if q = p₃ then 0 else |B p₃ q|) +
        (1 / 604 : ℝ) * (if q = p₂ then 0 else |B p₂ q|) := by
      intro q hq
      rw [hrow_eq q]
      by_cases hqp1 : q = p₁
      · subst hqp1
        have hB31 : B p₃ p₁ = 0 := by
          rw [hB_off p₃ p₁ (by decide)]; dsimp only [M]
          rw [cexM_entry_ne p₃ p₁ (by decide)]; simp [p₃, p₁]
        have hB21 : B p₂ p₁ = 0 := by
          rw [hB_off p₂ p₁ (by decide)]; dsimp only [M]
          rw [cexM_entry_ne p₂ p₁ (by decide)]; simp [p₂, p₁]
        rw [hB_off_01, hB_ne_01, hB31, hB21]; simp [p₁, p₃, p₂]; norm_num
      · by_cases hqp3 : q = p₃
        · subst hqp3
          have hB13 : B p₁ p₃ = 0 := by
            rw [hB_off p₁ p₃ (by decide)]; dsimp only [M]
            rw [cexM_entry_ne p₁ p₃ (by decide)]; simp [p₁, p₃]
          have hB23 : B p₂ p₃ = 0 := by
            rw [hB_off p₂ p₃ (by decide)]; dsimp only [M]
            rw [cexM_entry_ne p₂ p₃ (by decide)]; simp [p₂, p₃]
          rw [hB_off_03, hB_ne_03, hB13, hB23]; simp [p₁, p₃, p₂]; norm_num
        · by_cases hqp2 : q = p₂
          · subst hqp2
            have hB12 : B p₁ p₂ = 0 := by
              rw [hB_off p₁ p₂ (by decide)]; dsimp only [M]
              rw [cexM_entry_ne p₁ p₂ (by decide)]; simp [p₁, p₂]
            have hB32 : B p₃ p₂ = 0 := by
              rw [hB_off p₃ p₂ (by decide)]; dsimp only [M]
              rw [cexM_entry_ne p₃ p₂ (by decide)]; simp [p₃, p₂]
            rw [hB_off_12, hB_ne_12, hB12, hB32]; simp [p₁, p₃, p₂]; norm_num
          · simp only [hqp1, hqp3, hqp2, or_self, ↓reduceIte]
            have ht1 : |B p₀ q - (41 / 204 : ℝ) * B p₁ q - (41 / 404 : ℝ) * B p₃ q -
                (1 / 604 : ℝ) * B p₂ q| ≤
                |B p₀ q| + |(41 / 204 : ℝ) * B p₁ q| + |(41 / 404 : ℝ) * B p₃ q| +
                  |(1 / 604 : ℝ) * B p₂ q| := by
              have ha := abs_sub (B p₀ q - (41 / 204 : ℝ) * B p₁ q - (41 / 404 : ℝ) * B p₃ q)
                ((1 / 604 : ℝ) * B p₂ q)
              have hb := abs_sub (B p₀ q - (41 / 204 : ℝ) * B p₁ q) ((41 / 404 : ℝ) * B p₃ q)
              have hc := abs_sub (B p₀ q) ((41 / 204 : ℝ) * B p₁ q)
              linarith
            refine ht1.trans_eq ?_
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 41 / 204),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 41 / 404),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 604)]
    have hB0_rem : ∑ q ∈ Finset.univ.erase p₀,
        (if q = p₁ ∨ q = p₃ ∨ q = p₂ then (0 : ℝ) else |B p₀ q|) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqp0 : q ≠ p₀ := (Finset.mem_erase.mp hq).1
      split_ifs with hmem
      · rfl
      · rw [hB_off p₀ q hqp0.symm]; dsimp only [M]
        rw [cexM_entry_ne p₀ q hqp0.symm]
        have hq_cases : ∀ q' : Fin 6 × Fin 6, ¬ (q' = (0, 1) ∨ q' = (0, 3) ∨ q' = (1, 2)) →
            ¬ ((0 : Fin 6) = q'.1 ∧ ((2 : Fin 6).1 + 1 = q'.2.1 ∨ q'.2.1 + 1 = (2 : Fin 6).1)) ∧
            ¬ ((2 : Fin 6) = q'.2 ∧ ((0 : Fin 6).1 + 1 = q'.1.1 ∨ q'.1.1 + 1 = (0 : Fin 6).1)) := by
          decide
        have hqc := hq_cases q hmem
        dsimp only [p₀]
        simp only [hqc.1, hqc.2, ↓reduceIte, neg_zero, abs_zero]
    have hB1_sum : ∑ q ∈ Finset.univ.erase p₀, (if q = p₁ then (0 : ℝ) else |B p₁ q|) ≤ 2 := by
      have hp1_le : ∑ q ∈ Finset.univ.erase p₁, |M p₁ q| ≤ 22 := by
        simpa [M, p₁] using cexM_offDiag_sum_le p₁
      have hB10 : |M p₁ p₀| = 41 / 2 := by
        dsimp only [M]; rw [cexM_entry_ne p₁ p₀ (by decide)]; norm_num [cexFlagOddParamQ, p₀, p₁]
      have hmem_p0 : p₀ ∈ Finset.univ.erase p₁ :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
      have hsub_eq : ∑ q ∈ Finset.univ.erase p₀, (if q = p₁ then (0 : ℝ) else |B p₁ q|) =
          ∑ q ∈ (Finset.univ.erase p₁).erase p₀, |M p₁ q| := by
        rw [sum_erase_ite_zero_eq p₀ p₁ (by decide)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp1 : q ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        rw [hB_off p₁ q hqp1.symm, abs_neg]
      have hadd := Finset.add_sum_erase (Finset.univ.erase p₁) (fun q ↦ |M p₁ q|) hmem_p0
      linarith
    have hB3_sum : ∑ q ∈ Finset.univ.erase p₀, (if q = p₃ then (0 : ℝ) else |B p₃ q|) ≤ 2 := by
      have hp3_le : ∑ q ∈ Finset.univ.erase p₃, |M p₃ q| ≤ 22 := by
        simpa [M, p₃] using cexM_offDiag_sum_le p₃
      have hB30 : |M p₃ p₀| = 41 / 2 := by
        dsimp only [M]; rw [cexM_entry_ne p₃ p₀ (by decide)]; norm_num [cexFlagOddParamQ, p₀, p₃]
      have hmem_p0 : p₀ ∈ Finset.univ.erase p₃ :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
      have hsub_eq : ∑ q ∈ Finset.univ.erase p₀, (if q = p₃ then (0 : ℝ) else |B p₃ q|) =
          ∑ q ∈ (Finset.univ.erase p₃).erase p₀, |M p₃ q| := by
        rw [sum_erase_ite_zero_eq p₀ p₃ (by decide)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp3 : q ≠ p₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        rw [hB_off p₃ q hqp3.symm, abs_neg]
      have hadd := Finset.add_sum_erase (Finset.univ.erase p₃) (fun q ↦ |M p₃ q|) hmem_p0
      linarith
    have hB2_sum : ∑ q ∈ Finset.univ.erase p₀, (if q = p₂ then (0 : ℝ) else |B p₂ q|) ≤ 22 := by
      have hp2_le : ∑ q ∈ Finset.univ.erase p₂, |M p₂ q| ≤ 22 := by
        simpa [M, p₂] using cexM_offDiag_sum_le p₂
      have hsub_le : ∑ q ∈ Finset.univ.erase p₀, (if q = p₂ then (0 : ℝ) else |B p₂ q|) ≤
          ∑ q ∈ Finset.univ.erase p₂, |M p₂ q| := by
        rw [sum_erase_ite_zero_eq p₀ p₂ (by decide)]
        calc ∑ q ∈ (Finset.univ.erase p₂).erase p₀, |B p₂ q|
            ≤ ∑ q ∈ Finset.univ.erase p₂, |B p₂ q| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
                abs_nonneg _
          _ = ∑ q ∈ Finset.univ.erase p₂, |M p₂ q| := by
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              rw [hB_off p₂ q (Finset.mem_erase.mp hq).1.symm, abs_neg]
      linarith
    calc ∑ q ∈ Finset.univ.erase p₀, |B' p₀ q|
        ≤ ∑ q ∈ Finset.univ.erase p₀,
            ((if q = p₁ ∨ q = p₃ ∨ q = p₂ then (0 : ℝ) else |B p₀ q|) +
            (41 / 204 : ℝ) * (if q = p₁ then 0 else |B p₁ q|) +
            (41 / 404 : ℝ) * (if q = p₃ then 0 else |B p₃ q|) +
            (1 / 604 : ℝ) * (if q = p₂ then 0 else |B p₂ q|)) := Finset.sum_le_sum hq_split
      _ = (∑ q ∈ Finset.univ.erase p₀,
              if q = p₁ ∨ q = p₃ ∨ q = p₂ then (0 : ℝ) else |B p₀ q|) +
            (41 / 204 : ℝ) *
              (∑ q ∈ Finset.univ.erase p₀, if q = p₁ then 0 else |B p₁ q|) +
            (41 / 404 : ℝ) *
              (∑ q ∈ Finset.univ.erase p₀, if q = p₃ then 0 else |B p₃ q|) +
            (1 / 604 : ℝ) *
              (∑ q ∈ Finset.univ.erase p₀, if q = p₂ then 0 else |B p₂ q|) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 0 + (41 / 204 : ℝ) * 2 + (41 / 404 : ℝ) * 2 + (1 / 604 : ℝ) * 22 := by
          rw [hB0_rem]; gcongr
      _ < 1 := by norm_num
  have h55_abs : |d (5, 5)| < 1 / 100 := by
    have hq : ((|cexFlagOddDiagQ 5 5| : ℚ) : ℝ) < ((1 / 100 : ℚ) : ℝ) := Rat.cast_lt.mpr cex55_absQ
    simpa [d] using hq
  have hOuter_mem : ∀ p : Fin 6 × Fin 6, p ≠ (0, 2) → p ≠ (5, 5) →
      ∃ k : Fin 34, cexFlagOddOuterNode k.1 = p := by decide
  have hOuter_abs : ∀ k : Fin 34, 100 ≤ |d (cexFlagOddOuterNode k.1)| := fun k ↦ by
    have hq : ((100 : ℚ) : ℝ) ≤
        ((|cexFlagOddDiagQ (cexFlagOddOuterNode k.1).1.1
          (cexFlagOddOuterNode k.1).2.1| : ℚ) : ℝ) := Rat.cast_le.mpr (cexOuter_absQ k)
    simpa [d] using hq
  have hB'_dom : ∀ p : Fin 6 × Fin 6, ∑ q ∈ Finset.univ.erase p, |B' p q| < |B' p p| := by
    intro p
    by_cases hp0 : p = p₀
    · subst hp0
      rw [abs_of_neg (by linarith : B' p₀ p₀ < 0)]
      linarith
    · have hrow_eq' : B' p = B p := Matrix.updateRow_ne hp0
      simp_rw [hrow_eq']
      rw [hB_diag p]
      have heq : ∑ q ∈ Finset.univ.erase p, |B p q| = ∑ q ∈ Finset.univ.erase p, |M p q| :=
        Finset.sum_congr rfl fun q hq ↦ by
          rw [hB_off p q (Finset.mem_erase.mp hq).1.symm, abs_neg]
      rw [heq]
      have hrad : ∑ q ∈ Finset.univ.erase p, |M p q| ≤
          if p = (0, 2) then (42 : ℝ) else if p = (5, 5) then (3 / 2 : ℝ) else (22 : ℝ) :=
        cexM_offDiag_sum_le p
      have hp0' : p ≠ (0, 2) := hp0
      by_cases hp55 : p = (5, 5)
      · subst hp55; simp only [hp0', ↓reduceIte] at hrad
        have h55 := abs_lt.mp h55_abs
        rw [abs_of_pos (by linarith)]; linarith
      · simp only [hp0', hp55, ↓reduceIte] at hrad
        obtain ⟨k, rfl⟩ := hOuter_mem p hp0' hp55
        have h100 := hOuter_abs k
        rcases le_abs.mp h100 with h1 | h1
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
  have hdet := det_sign_of_strictlyDiagDominant B' hB'_dom
  have hfilt : (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ B' p p < 0) =
      insert ((0 : Fin 6), (2 : Fin 6))
        (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ (50 : ℝ) < d p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hp0 : p = p₀
    · subst hp0; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by linarith⟩
    · have hpp : B' p p = 2 - d p := by
        dsimp only [B']
        rw [Matrix.updateRow_ne hp0, hB_diag p]
      rw [hpp]
      have hp0' : p ≠ (0, 2) := hp0
      constructor
      · intro hlt
        right
        by_cases hp55 : p = (5, 5)
        · subst hp55; have h55 := abs_lt.mp h55_abs; linarith
        · obtain ⟨k, rfl⟩ := hOuter_mem p hp0' hp55
          have h100 := hOuter_abs k
          rcases le_abs.mp h100 with h1 | h1 <;> linarith
      · rintro (rfl | h50)
        · exact (hp0 rfl).elim
        · linarith
  rw [hfilt, hdet_eq, ← Matrix.eval_charpoly] at hdet
  exact hdet

/-- The parameter witness `cexFlagOddParam` lies outside
`multipleEigenvalueSet2D (stiffness2D 1 1 0)`: `randomBlockTridiag2D cexFlagOddParam +
stiffness2D 1 1 0` has `36` distinct simple eigenvalues. -/
theorem cexFlagOddParam_not_mem_multipleEigenvalueSet2D :
    cexFlagOddParam ∉ multipleEigenvalueSet2D (stiffness2D 1 1 0) := by
  change ¬ ¬ HasSimpleEigenvalues (randomBlockTridiag2D cexFlagOddParam + stiffness2D 1 1 0)
  rw [not_not, hasSimpleEigenvalues_iff]
  let M : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ :=
    homotopyOp2D (stiffness2D 1 1 0) cexFlagOddParam 2 0
  let d : Fin 6 × Fin 6 → ℝ := fun p ↦ (cexFlagOddDiagQ p.1.1 p.2.1 : ℝ)
  have hM_diag : ∀ p : Fin 6 × Fin 6, M p p = d p := cexM_diag_eq
  let outer (k : Fin 34) : Fin 6 × Fin 6 := cexFlagOddOuterNode k.1
  have hOuter_gap_step : ∀ k : Fin 33,
      d (outer k.castSucc) + 50 ≤ d (outer k.succ) := fun k ↦ by
    have hq := Rat.cast_le (K := ℝ).mpr (cexOuter_gap_stepQ k)
    simpa [outer, d] using hq
  have hOuter_gap : ∀ {k₁ k₂ : Fin 34}, k₁ < k₂ →
      d (outer k₁) + 50 ≤ d (outer k₂) := by
    intro k₁ k₂ hlt
    have hstep : ∀ (a m : ℕ) (hm : a + m + 1 < 34),
        d (outer ⟨a, by omega⟩) + 50 ≤ d (outer ⟨a + m + 1, hm⟩) := by
      intro a m
      induction m with
      | zero =>
        intro hm
        have h := hOuter_gap_step ⟨a, by omega⟩
        simpa [Fin.castSucc, Fin.succ] using h
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hOuter_gap_step ⟨a + m + 1, by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at h2
        have houter_eq : outer ⟨a + (m + 1) + 1, hm⟩ =
            outer ⟨a + m + 1 + 1, lt_of_eq_of_lt (by ring) hm⟩ :=
          congrArg outer (Fin.ext (show a + (m + 1) + 1 = a + m + 1 + 1 by ring))
        rw [houter_eq]; linarith
    have hdiff : k₁.1 + (k₂.1 - k₁.1 - 1) + 1 = k₂.1 := by omega
    have hres := hstep k₁.1 (k₂.1 - k₁.1 - 1) (by omega)
    rw [show (⟨k₁.1, by omega⟩ : Fin 34) = k₁ from Fin.ext rfl,
      show (⟨k₁.1 + (k₂.1 - k₁.1 - 1) + 1, by omega⟩ : Fin 34) = k₂ from Fin.ext hdiff] at hres
    exact hres
  have hOuter_abs : ∀ k : Fin 34, 100 ≤ |d (outer k)| := fun k ↦ by
    have hq : ((100 : ℚ) : ℝ) ≤
        ((|cexFlagOddDiagQ (cexFlagOddOuterNode k.1).1.1
          (cexFlagOddOuterNode k.1).2.1| : ℚ) : ℝ) := Rat.cast_le.mpr (cexOuter_absQ k)
    simpa [outer, d] using hq
  have h55_abs : |d (5, 5)| < 1 / 100 := by
    have hq : ((|cexFlagOddDiagQ 5 5| : ℚ) : ℝ) < ((1 / 100 : ℚ) : ℝ) := Rat.cast_lt.mpr cex55_absQ
    simpa [d] using hq
  have h02_eq : d (0, 2) = 0 := by
    norm_num [d, cexFlagOddDiagQ, cexDiagNumZ, cexDiagDenZ]
  have hOuter_mem : ∀ p : Fin 6 × Fin 6, p ≠ (0, 2) → p ≠ (5, 5) → ∃ k : Fin 34, outer k = p := by
    decide
  have hchar_sign : ∀ x : ℝ,
      (∀ p : Fin 6 × Fin 6, ∑ q ∈ Finset.univ.erase p, |M p q| < |x - d p|) →
      0 < M.charpoly.eval x *
        (-1 : ℝ) ^ (Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ x < d p)).card := by
    intro x hdom
    let B : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ := Matrix.scalar (Fin 6 × Fin 6) x - M
    have hB_diag : ∀ p, B p p = x - d p := fun p ↦ by simp [B, hM_diag p]
    have hB_off : ∀ p q, p ≠ q → B p q = -M p q := fun p q hpq ↦ by
      simp only [B, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hpq, ↓reduceIte,
        zero_sub]
    have hB_dom : ∀ p, ∑ q ∈ Finset.univ.erase p, |B p q| < |B p p| := fun p ↦ by
      rw [hB_diag p]
      have heq : ∑ q ∈ Finset.univ.erase p, |B p q| = ∑ q ∈ Finset.univ.erase p, |M p q| :=
        Finset.sum_congr rfl fun q hq ↦ by
          rw [hB_off p q (Finset.mem_erase.mp hq).1.symm, abs_neg]
      rw [heq]
      exact hdom p
    have hdet := det_sign_of_strictlyDiagDominant B hB_dom
    have hfilt : (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ B p p < 0) =
        Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ x < d p := by
      ext p; simp [hB_diag p]
    rw [hfilt, ← Matrix.eval_charpoly] at hdet
    exact hdet
  have hOuter_dom : ∀ (k : Fin 34) (s : ℝ), s = d (outer k) - 23 ∨ s = d (outer k) + 23 →
      ∀ p : Fin 6 × Fin 6, ∑ q ∈ Finset.univ.erase p, |M p q| < |s - d p| := by
    intro k s hs p
    have hrad : ∑ q ∈ Finset.univ.erase p, |M p q| ≤
        if p = (0, 2) then (42 : ℝ) else if p = (5, 5) then (3 / 2 : ℝ) else (22 : ℝ) :=
      cexM_offDiag_sum_le p
    by_cases hp02 : p = (0, 2)
    · subst hp02
      simp only [↓reduceIte] at hrad
      rw [h02_eq, sub_zero]
      have hk_abs := hOuter_abs k
      have h77 : 77 ≤ |s| := by
        rcases hs with rfl | rfl <;> rcases le_abs.mp hk_abs with h1 | h1
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    · by_cases hp55 : p = (5, 5)
      · subst hp55
        simp only [hp02, ↓reduceIte] at hrad
        have hk_abs := hOuter_abs k
        have h55 := abs_lt.mp h55_abs
        have h77 : 77 ≤ |s| := by
          rcases hs with rfl | rfl <;> rcases le_abs.mp hk_abs with h1 | h1
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith)]; linarith
        have htri : |s| - |d (5, 5)| ≤ |s - d (5, 5)| := by
          linarith [abs_sub_abs_le_abs_sub s (d (5, 5))]
        linarith
      · simp only [hp02, hp55, ↓reduceIte] at hrad
        obtain ⟨k', rfl⟩ := hOuter_mem p hp02 hp55
        by_cases hkk' : k' = k
        · subst hkk'
          have h23 : |s - d (outer k')| = 23 := by
            rcases hs with rfl | rfl <;> norm_num
          linarith
        · have hgap50 : 50 ≤ |d (outer k) - d (outer k')| := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkk') with hlt | hgt
            · have h50 := hOuter_gap (hlt : k' < k)
              rw [abs_of_nonneg (by linarith)]; linarith
            · have h50 := hOuter_gap (hgt : k < k')
              rw [abs_of_nonpos (by linarith)]; linarith
          have h27 : 27 ≤ |s - d (outer k')| := by
            rcases hs with rfl | rfl
            · have htri : |d (outer k) - d (outer k')| ≤
                  |(d (outer k) - 23) - d (outer k')| + 23 := by
                calc |d (outer k) - d (outer k')|
                    = |((d (outer k) - 23) - d (outer k')) + 23| := by ring_nf
                  _ ≤ |(d (outer k) - 23) - d (outer k')| + |(23 : ℝ)| := abs_add_le _ _
                  _ = |(d (outer k) - 23) - d (outer k')| + 23 := by norm_num
              linarith
            · have htri : |d (outer k) - d (outer k')| ≤
                  |(d (outer k) + 23) - d (outer k')| + 23 := by
                calc |d (outer k) - d (outer k')|
                    = |((d (outer k) + 23) - d (outer k')) - 23| := by ring_nf
                  _ ≤ |(d (outer k) + 23) - d (outer k')| + |(23 : ℝ)| := abs_sub _ _
                  _ = |(d (outer k) + 23) - d (outer k')| + 23 := by norm_num
              linarith
          linarith
  have hOuter_roots : ∀ k : Fin 34,
      ∃ μ ∈ Set.Ioo (d (outer k) - 23) (d (outer k) + 23), M.charpoly.IsRoot μ := by
    intro k
    let S_hi := Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ d (outer k) + 23 < d p)
    let S_lo := Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ d (outer k) - 23 < d p)
    have hS_eq : S_lo = insert (outer k) S_hi := by
      ext p
      simp only [S_lo, S_hi, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hp_lt
        by_cases hpk : p = outer k
        · exact Or.inl hpk
        · refine Or.inr ?_
          by_cases hp02 : p = (0, 2)
          · subst hp02
            have hk_abs := hOuter_abs k
            rw [h02_eq] at hp_lt ⊢
            rcases le_abs.mp hk_abs with h1 | h1 <;> linarith
          · by_cases hp55 : p = (5, 5)
            · subst hp55
              have hk_abs := hOuter_abs k
              have h55 := abs_lt.mp h55_abs
              rcases le_abs.mp hk_abs with h1 | h1 <;> linarith
            · obtain ⟨k', rfl⟩ := hOuter_mem p hp02 hp55
              have hkk' : k' ≠ k := fun heq ↦ hpk (congrArg outer heq)
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkk') with hlt | hgt
              · have h50 := hOuter_gap (hlt : k' < k); linarith
              · have h50 := hOuter_gap (hgt : k < k'); linarith
      · rintro (rfl | hp_lt)
        · linarith
        · linarith
    have hk_not : outer k ∉ S_hi := by
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; linarith
    have hcard : S_lo.card = S_hi.card + 1 := by
      rw [hS_eq, Finset.card_insert_of_notMem hk_not]
    have hpos_lo := hchar_sign (d (outer k) - 23) (hOuter_dom k _ (Or.inl rfl))
    have hpos_hi := hchar_sign (d (outer k) + 23) (hOuter_dom k _ (Or.inr rfl))
    change 0 < M.charpoly.eval (d (outer k) - 23) * (-1 : ℝ) ^ S_lo.card at hpos_lo
    change 0 < M.charpoly.eval (d (outer k) + 23) * (-1 : ℝ) ^ S_hi.card at hpos_hi
    rw [hcard, pow_succ] at hpos_lo
    have hopp : M.charpoly.eval (d (outer k) - 23) * M.charpoly.eval (d (outer k) + 23) < 0 := by
      have hmul := mul_pos hpos_lo hpos_hi
      have hsq : ((-1 : ℝ) ^ S_hi.card) * ((-1 : ℝ) ^ S_hi.card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hval : (M.charpoly.eval (d (outer k) - 23) * ((-1 : ℝ) ^ S_hi.card * -1)) *
          (M.charpoly.eval (d (outer k) + 23) * (-1 : ℝ) ^ S_hi.card) =
          -(M.charpoly.eval (d (outer k) - 23) * M.charpoly.eval (d (outer k) + 23)) := by
        calc _ = (M.charpoly.eval (d (outer k) - 23) * M.charpoly.eval (d (outer k) + 23)) *
              (((-1 : ℝ) ^ S_hi.card * (-1 : ℝ) ^ S_hi.card) * -1) := by ring
          _ = _ := by rw [hsq]; ring
      linarith
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hopp.ne) with hneg | hpos
    · have hhi : 0 < M.charpoly.eval (d (outer k) + 23) := by nlinarith
      exact intermediate_value_Ioo (by linarith : d (outer k) - 23 ≤ d (outer k) + 23)
        M.charpoly.continuous.continuousOn ⟨hneg, hhi⟩
    · have hhi : M.charpoly.eval (d (outer k) + 23) < 0 := by nlinarith
      exact intermediate_value_Ioo' (by linarith : d (outer k) - 23 ≤ d (outer k) + 23)
        M.charpoly.continuous.continuousOn ⟨hhi, hpos⟩
  choose μ_outer hμ_outer_mem hμ_outer_root using hOuter_roots
  have h50_dom : ∀ p : Fin 6 × Fin 6, ∑ q ∈ Finset.univ.erase p, |M p q| < |(50 : ℝ) - d p| := by
    intro p
    have hrad : ∑ q ∈ Finset.univ.erase p, |M p q| ≤
        if p = (0, 2) then (42 : ℝ) else if p = (5, 5) then (3 / 2 : ℝ) else (22 : ℝ) :=
      cexM_offDiag_sum_le p
    by_cases hp02 : p = (0, 2)
    · subst hp02; simp only [↓reduceIte] at hrad; rw [h02_eq]; norm_num at hrad ⊢; linarith
    · by_cases hp55 : p = (5, 5)
      · subst hp55; simp only [hp02, ↓reduceIte] at hrad
        have h55 := abs_lt.mp h55_abs
        rw [abs_of_pos (by linarith)]; linarith
      · simp only [hp02, hp55, ↓reduceIte] at hrad
        obtain ⟨k, rfl⟩ := hOuter_mem p hp02 hp55
        have h100 := hOuter_abs k
        rcases le_abs.mp h100 with h1 | h1
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
  have h50_sign := hchar_sign 50 h50_dom
  have h2_sign := cexM_two_sign_helper
  have hM_root0 : M.charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨cexFlagOddVec, ?_, ?_⟩
    · intro h0
      have h00 := congrFun h0 (0, 0)
      norm_num [cexFlagOddVec, cexFlagOddVecQ, cexFlagOddVecZ] at h00
    · have heq : Matrix.scalar (Fin 6 × Fin 6) (0 : ℝ) - M = -M := by ext p q; simp
      rw [heq, Matrix.neg_mulVec, neg_eq_zero]
      dsimp only [M]
      simp only [homotopyOp2D_def, sub_zero, one_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      exact cexFlagOddVec_sol
  have hmid_root : ∃ μ ∈ Set.Ioo (2 : ℝ) 50, M.charpoly.IsRoot μ := by
    let S50 := Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ (50 : ℝ) < d p)
    have h02_not : ((0 : Fin 6), (2 : Fin 6)) ∉ S50 := by simp [S50, h02_eq]
    have hcard : (insert ((0 : Fin 6), (2 : Fin 6)) S50).card = S50.card + 1 :=
      Finset.card_insert_of_notMem h02_not
    change 0 < M.charpoly.eval 50 * (-1 : ℝ) ^ S50.card at h50_sign
    change 0 < M.charpoly.eval 2 *
      (-1 : ℝ) ^ (insert ((0 : Fin 6), (2 : Fin 6)) S50).card at h2_sign
    rw [hcard, pow_succ] at h2_sign
    have hopp : M.charpoly.eval 2 * M.charpoly.eval 50 < 0 := by
      have hmul := mul_pos h2_sign h50_sign
      have hsq : ((-1 : ℝ) ^ S50.card) * ((-1 : ℝ) ^ S50.card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hval : (M.charpoly.eval 2 * ((-1 : ℝ) ^ S50.card * -1)) *
          (M.charpoly.eval 50 * (-1 : ℝ) ^ S50.card) =
          -(M.charpoly.eval 2 * M.charpoly.eval 50) := by
        calc _ = (M.charpoly.eval 2 * M.charpoly.eval 50) *
              (((-1 : ℝ) ^ S50.card * (-1 : ℝ) ^ S50.card) * -1) := by ring
          _ = _ := by rw [hsq]; ring
      linarith
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hopp.ne) with hneg | hpos
    · have hhi : 0 < M.charpoly.eval 50 := by nlinarith
      exact intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 50)
        M.charpoly.continuous.continuousOn ⟨hneg, hhi⟩
    · have hhi : M.charpoly.eval 50 < 0 := by nlinarith
      exact intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 50)
        M.charpoly.continuous.continuousOn ⟨hhi, hpos⟩
  obtain ⟨μ_mid, hμ_mid_mem, hμ_mid_root⟩ := hmid_root
  have hcard36 : Fintype.card (Fin 6 × Fin 6) = 36 := by decide
  let r : Fin (Fintype.card (Fin 6 × Fin 6)) → ℝ := fun idx ↦
    let k := (finCongr hcard36 idx).1
    if hk : k < 34 then μ_outer ⟨k, hk⟩
    else if k = 34 then 0
    else μ_mid
  have hr_inj : Function.Injective r := by
    intro a b hab
    apply (finCongr hcard36).injective
    dsimp only [r] at hab
    set ka := (finCongr hcard36 a).1
    set kb := (finCongr hcard36 b).1
    by_cases hka : ka < 34 <;> by_cases hkb : kb < 34
    · simp only [hka, hkb, ↓reduceDIte] at hab
      by_contra hne
      have hne' : (⟨ka, hka⟩ : Fin 34) ≠ ⟨kb, hkb⟩ := fun h ↦
        hne (Fin.ext (by simpa [ka, kb] using congrArg Fin.val h))
      have hga := (hμ_outer_mem ⟨ka, hka⟩).1; have hgb := (hμ_outer_mem ⟨ka, hka⟩).2
      have hhc := (hμ_outer_mem ⟨kb, hkb⟩).1; have hhd := (hμ_outer_mem ⟨kb, hkb⟩).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
      · have h50 := hOuter_gap (hlt : (⟨ka, hka⟩ : Fin 34) < ⟨kb, hkb⟩); linarith
      · have h50 := hOuter_gap (hgt : (⟨kb, hkb⟩ : Fin 34) < ⟨ka, hka⟩); linarith
    · simp only [hka, hkb, ↓reduceDIte] at hab
      have h100 := hOuter_abs ⟨ka, hka⟩
      have hmem := hμ_outer_mem ⟨ka, hka⟩
      split_ifs at hab
      · rcases le_abs.mp h100 with h1 | h1 <;> linarith [hmem.1, hmem.2]
      · have hm1 := hμ_mid_mem.1; have hm2 := hμ_mid_mem.2
        rcases le_abs.mp h100 with h1 | h1 <;> linarith [hmem.1, hmem.2]
    · simp only [hka, hkb, ↓reduceDIte] at hab
      have h100 := hOuter_abs ⟨kb, hkb⟩
      have hmem := hμ_outer_mem ⟨kb, hkb⟩
      split_ifs at hab
      · rcases le_abs.mp h100 with h1 | h1 <;> linarith [hmem.1, hmem.2]
      · have hm1 := hμ_mid_mem.1; have hm2 := hμ_mid_mem.2
        rcases le_abs.mp h100 with h1 | h1 <;> linarith [hmem.1, hmem.2]
    · simp only [hka, hkb, ↓reduceDIte] at hab
      by_cases hka34 : ka = 34 <;> by_cases hkb34 : kb = 34
      · exact Fin.ext (by omega)
      · simp only [hka34, hkb34, ↓reduceIte] at hab; linarith [hμ_mid_mem.1]
      · simp only [hka34, hkb34, ↓reduceIte] at hab; linarith [hμ_mid_mem.1]
      · exact Fin.ext (by omega)
  have hr_root : ∀ idx, M.charpoly.IsRoot (r idx) := fun idx ↦ by
    dsimp only [r]
    split_ifs
    · exact hμ_outer_root _
    · exact hM_root0
    · exact hμ_mid_root
  refine separable_charpoly_of_distinct_real_roots_flag _ (fun idx ↦ r idx + 2)
    (fun a b hab ↦ hr_inj (by linarith)) fun idx ↦ ?_
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin 6 × Fin 6) (r idx + 2) -
      (randomBlockTridiag2D cexFlagOddParam + stiffness2D 1 1 0) =
      Matrix.scalar (Fin 6 × Fin 6) (r idx) - M := by
    ext p q
    simp only [M, homotopyOp2D_def, sub_zero, one_smul,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hmat, ← Matrix.eval_charpoly]
  exact hr_root idx

end Papers.arxiv_2101_09043
