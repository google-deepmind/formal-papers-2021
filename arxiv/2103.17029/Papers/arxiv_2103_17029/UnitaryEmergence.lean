/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2103_17029.DoubleUnitary
public import Papers.arxiv_2103_17029.UnitaryAggDefs
public import Papers.arxiv_2103_17029.UnitaryEstimates
public import Papers.arxiv_2103_17029.UnitaryRelativeEstimates

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# DUM Solution Splitting, Critical Thresholds & Section 4 Disproofs (`arXiv:2103.17029` §4)

Formalization of the Section 4.1 homogeneous co-moving solution-splitting reduction, the explicit
algebraic quantities and remarks in Sections 4.1–4.2 (`Eq. (4.7)`, Remark 4.1, `Eq. (4.15)`,
`Eq. (4.18)`, `Eq. (4.19)`), and public standard-Lean-axioms disproofs (paired with joint
standing-hypothesis non-vacuity witnesses) of the irreparably false unitary emergence claims
(`Theorem 4.1`, `Proposition 4.1`, and `Theorem 4.2(1),(3),(4)`), caused by the opposite-phase
`U(1)` gauge symmetry `(e^{iθ} U_j, e^{-iθ} V_j)` of `U_j ⊗ V_j` on `U(n) × U(m)`.

## Main declarations

- **Homogeneous solution splitting (`§4.1`)**: `isDUMSol_zeroFreq_of_homogeneous`.
- **Thresholds & remarks (`Eq. (4.7)`, Remark 4.1, `Eq. (4.15)`, `Eq. (4.18)`,
  `Eq. (4.19)`)**: `dumAlpha`, `card_gt_sixteen_of_gt_four_sqrt`, `dumAlpha_pos`,
  `dumAlpha_lt_half`, `dumCubicG`, `dumCritS`, `dumKappaC`, `IsLargestPosRootDumCubic`,
  `dumCritS_pos_and_dumCubicG_pos`, `existsUnique_largestPosRoot_dumCubic`.
- **Refutations & non-vacuity witnesses (`Theorem 4.1`, `Proposition 4.1`,
  `Theorem 4.2(1),(3),(4)`)**:
  `theorem4_1_disproof`, `theorem4_1_nonvacuous`,
  `prop4_1_disproof`, `prop4_1_nonvacuous`,
  `theorem4_2_part1_disproof`, `theorem4_2_part3_disproof`, `theorem4_2_part4_disproof`,
  `theorem4_2_nonvacuous`.

## Source correspondence

- `§4.1` solution splitting (`ll. 742–750`): `isDUMSol_zeroFreq_of_homogeneous`.
- `Eq. (4.7)` & Remark 4.1 (`ll. 791–827`): `dumAlpha`, `card_gt_sixteen_of_gt_four_sqrt`,
  `dumAlpha_pos`, `dumAlpha_lt_half`, `theorem4_1_disproof`, `theorem4_1_nonvacuous`.
- `Eq. (4.13)`–`Eq. (4.19)` & Remark 4.2 (`ll. 892–945`): `dumCubicG`, `dumCritS`,
  `dumKappaC`, `IsLargestPosRootDumCubic`, `existsUnique_largestPosRoot_dumCubic`,
  `prop4_1_disproof`, `prop4_1_nonvacuous`.
- `Theorem 4.2` (`ll. 963–993`): `theorem4_2_part1_disproof`, `theorem4_2_part3_disproof`,
  `theorem4_2_part4_disproof`, `theorem4_2_nonvacuous` (`Theorem 4.2(2)` omitted as strictly
  dependent on refuted `Theorem 4.2(1)`, while its underlying bound `Eq. (4.22)` is proved in
  `UnitaryRelativeEstimates.lean`).

## Formalization notes

- `Theorem 4.1` (`main.tex:791–804`), `Proposition 4.1` (`main.tex:892–903`), and
  `Theorem 4.2(1),(3),(4)` (`main.tex:963–993`) are false on `U(n) × U(m)` under all standing and
  local hypotheses due to opposite-phase `U(1)` gauge equilibria and decoupled counter-rotating
  modes; see `README.md` (`## Formalization Notes` and `## Refuted Key Results`).
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

/-! ### 1. Homogeneous Solution-Splitting Reduction (`§4.1`, `ll. 742–750`) -/

section SolutionSplitting

private lemma frobeniusCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.frobeniusNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))

attribute [local instance] frobeniusCompleteSpace in
private lemma exp_I_smul_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {K : Matrix α α ℂ} (hK : Kᴴ = K) (t : ℝ) :
    NormedSpace.exp (t • (Complex.I • K)) ∈ Matrix.unitaryGroup α ℂ := by
  have hskew : (t • (Complex.I • K))ᴴ = -(t • (Complex.I • K)) := by
    rw [Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I, hK, neg_smul, smul_neg]
  have hexp_conj : (NormedSpace.exp (t • (Complex.I • K)))ᴴ =
      NormedSpace.exp (-(t • (Complex.I • K))) := by
    rw [← Matrix.exp_conjTranspose, hskew]
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [Matrix.star_eq_conjTranspose, hexp_conj]
  exact Matrix.exp_neg_mul_exp _

attribute [local instance] frobeniusCompleteSpace in
/-- Co-moving solution-splitting reduction (`§4.1`, `ll. 742–750`): for any DUM trajectory `(U, V)`
with identical Hermitian natural frequencies `H_j ≡ H₀` and `G_j ≡ G₀`, left-multiplying by
`(e^{i t H₀}, e^{i t G₀})` yields a zero-frequency DUM solution preserving `D(U)`, `D(V)`, `S(U)`,
`S(V)`, and `L(U, V)` identically for all `t : ℝ`. -/
theorem isDUMSol_zeroFreq_of_homogeneous {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {H₀ : Matrix n n ℂ} {G₀ : Matrix m m ℂ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ H₀) (fun _ ↦ G₀) κ U V) :
    let Urot : ℝ → Fin N → Matrix n n ℂ :=
      fun t j ↦ NormedSpace.exp (t • (Complex.I • H₀)) * U t j
    let Vrot : ℝ → Fin N → Matrix m m ℂ :=
      fun t j ↦ NormedSpace.exp (t • (Complex.I • G₀)) * V t j
    IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ Urot Vrot ∧
      ∀ t : ℝ, dmDiam (Urot t) = dmDiam (U t) ∧ dmDiam (Vrot t) = dmDiam (V t) ∧
        dmSkew (Urot t) = dmSkew (U t) ∧ dmSkew (Vrot t) = dmSkew (V t) ∧
        dmTotalAgg (Urot t) (Vrot t) = dmTotalAgg (U t) (V t) := by
  intro Urot Vrot
  have hH₀ : H₀ᴴ = H₀ := hUV.1 0
  have hG₀ : G₀ᴴ = G₀ := hUV.2.1 0
  let EU : ℝ → Matrix n n ℂ := fun t ↦ NormedSpace.exp (t • (Complex.I • H₀))
  let EV : ℝ → Matrix m m ℂ := fun t ↦ NormedSpace.exp (t • (Complex.I • G₀))
  have hEU_mem : ∀ t, EU t ∈ Matrix.unitaryGroup n ℂ := exp_I_smul_mem_unitaryGroup hH₀
  have hEV_mem : ∀ t, EV t ∈ Matrix.unitaryGroup m ℂ := exp_I_smul_mem_unitaryGroup hG₀
  have hinnerU : ∀ t a b, ⟪Urot t a, Urot t b⟫_ℂ = ⟪U t a, U t b⟫_ℂ := fun t a b ↦ by
    have h1 : (EU t)ᴴ * EU t = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hEU_mem t)
    dsimp [Urot]
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc (U t a)ᴴ (EU t)ᴴ (EU t * U t b),
      ← Matrix.mul_assoc (EU t)ᴴ (EU t) (U t b), h1, Matrix.one_mul]
  have hinnerV : ∀ t a b, ⟪Vrot t a, Vrot t b⟫_ℂ = ⟪V t a, V t b⟫_ℂ := fun t a b ↦ by
    have h1 : (EV t)ᴴ * EV t = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hEV_mem t)
    dsimp [Vrot]
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc (V t a)ᴴ (EV t)ᴴ (EV t * V t b),
      ← Matrix.mul_assoc (EV t)ᴴ (EV t) (V t b), h1, Matrix.one_mul]
  constructor
  · rw [isDUMSol_iff]
    refine ⟨fun _ ↦ Matrix.conjTranspose_zero, fun _ ↦ Matrix.conjTranspose_zero,
      fun j ↦ by
        dsimp [Urot]; rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; exact hUV.2.2.1 j,
      fun j ↦ by
        dsimp [Vrot]; rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; exact hUV.2.2.2.1 j,
      fun t ht ↦ ⟨hasDerivWithinAt_pi.mpr fun j ↦ ?_, hasDerivWithinAt_pi.mpr fun j ↦ ?_⟩⟩
    · have hdE := (hasDerivAt_exp_smul_const (Complex.I • H₀) t).hasDerivWithinAt (s := Set.Ici 0)
      have hdU := hasDerivWithinAt_pi.mp (hUV.2.2.2.2 t ht).1 j
      refine (hdE.mul hdU).congr_deriv ?_
      rw [dumRhsU_def, dumRhsU_def, Matrix.zero_mul, smul_zero, neg_zero, zero_add,
        Matrix.mul_add, Matrix.mul_neg]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [add_neg_cancel_left, Matrix.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinnerV t j k, hinnerV t k j, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
      congr 2
      have hEU_l : (NormedSpace.exp (t • (Complex.I • H₀)))ᴴ *
          NormedSpace.exp (t • (Complex.I • H₀)) = 1 := by
        simpa [EU, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hEU_mem t)
      dsimp only [Urot]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (NormedSpace.exp (t • (Complex.I • H₀)))ᴴ, hEU_l, Matrix.one_mul]
      rfl
    · have hdE := (hasDerivAt_exp_smul_const (Complex.I • G₀) t).hasDerivWithinAt (s := Set.Ici 0)
      have hdV := hasDerivWithinAt_pi.mp (hUV.2.2.2.2 t ht).2 j
      refine (hdE.mul hdV).congr_deriv ?_
      rw [dumRhsV_def, dumRhsV_def, dumRhsU_def, dumRhsU_def,
        Matrix.zero_mul, smul_zero, neg_zero, zero_add,
        Matrix.mul_add, Matrix.mul_neg]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [add_neg_cancel_left, Matrix.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hinnerU t j k, hinnerU t k j, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
      congr 2
      have hEV_l : (NormedSpace.exp (t • (Complex.I • G₀)))ᴴ *
          NormedSpace.exp (t • (Complex.I • G₀)) = 1 := by
        simpa [EV, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hEV_mem t)
      dsimp only [Vrot]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (NormedSpace.exp (t • (Complex.I • G₀)))ᴴ, hEV_l, Matrix.one_mul]
      rfl
  · intro t
    have hdU : dmDiam (Urot t) = dmDiam (U t) := by
      rw [dmDiam_def, dmDiam_def]; congr 1; ext p
      dsimp [Urot]; rw [← Matrix.mul_sub]
      exact Matrix.frobenius_norm_unitary_mul ⟨EU t, hEU_mem t⟩ _
    have hdV : dmDiam (Vrot t) = dmDiam (V t) := by
      rw [dmDiam_def, dmDiam_def]; congr 1; ext p
      dsimp [Vrot]; rw [← Matrix.mul_sub]
      exact Matrix.frobenius_norm_unitary_mul ⟨EV t, hEV_mem t⟩ _
    have hsU : dmSkew (Urot t) = dmSkew (U t) := by
      rw [dmSkew_def, dmSkew_def]; congr 1; ext p; rw [hinnerU t p.1 p.2]
    have hsV : dmSkew (Vrot t) = dmSkew (V t) := by
      rw [dmSkew_def, dmSkew_def]; congr 1; ext p; rw [hinnerV t p.1 p.2]
    refine ⟨hdU, hdV, hsU, hsV, ?_⟩
    rw [dmTotalAgg_def, dmTotalAgg_def, hdU, hdV, hsU, hsV]

end SolutionSplitting

/-! ### 2. Thresholds & Remarks in §4.1–§4.2 (`Eq. (4.7)`, `Eq. (4.15)`–`Eq. (4.19)`) -/

/-- Threshold `α_{n, m}` printed in `Eq. (4.7)(ii)` (`main.tex` l. 796). -/
noncomputable def dumAlpha (n m : ℕ) : ℝ :=
  (-(12 * (n : ℝ) + 27) +
    Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 +
      48 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * (3 * (n : ℝ) + 4))) /
    (4 * (3 * (n : ℝ) + 4))

theorem dumAlpha_def (n m : ℕ) :
    dumAlpha n m =
      (-(12 * (n : ℝ) + 27) +
        Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 +
          48 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * (3 * (n : ℝ) + 4))) /
        (4 * (3 * (n : ℝ) + 4)) := by rfl

/-- Remark 4.1(i) (`main.tex` ll. 817–820): `n ≥ m > 4 √n` forces `n > 16` (`17 ≤ n`). -/
theorem card_gt_sixteen_of_gt_four_sqrt {n m : ℕ} (hmn : m ≤ n)
    (hm : 4 * Real.sqrt (n : ℝ) < (m : ℝ)) : 16 < n := by
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
  have hlt : 4 * Real.sqrt (n : ℝ) < (n : ℝ) := hm.trans_le hmn_r
  have hsq : (4 * Real.sqrt (n : ℝ)) ^ 2 < (n : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt hn_pos.le] at hsq
  have h16 : (16 : ℝ) < (n : ℝ) := by nlinarith
  exact_mod_cast h16

/-- Under `4 √n < m`, the threshold `dumAlpha n m` in `Eq. (4.7)(ii)` is strictly positive. -/
theorem dumAlpha_pos {n m : ℕ} (hm : 4 * Real.sqrt (n : ℝ) < (m : ℝ)) :
    0 < dumAlpha n m := by
  rw [dumAlpha_def]
  have hden : 0 < 4 * (3 * (n : ℝ) + 4) := by positivity
  refine div_pos ?_ hden
  have hrad : (12 * (n : ℝ) + 27) ^ 2 <
      (12 * (n : ℝ) + 27) ^ 2 + 48 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * (3 * (n : ℝ) + 4) := by
    have h1 : 0 < (m : ℝ) - 4 * Real.sqrt (n : ℝ) := sub_pos.mpr hm
    have h2 : 0 < 3 * (n : ℝ) + 4 := by positivity
    nlinarith
  have hsqrt : 12 * (n : ℝ) + 27 <
      Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 +
        48 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * (3 * (n : ℝ) + 4)) := by
    calc 12 * (n : ℝ) + 27 = Real.sqrt ((12 * (n : ℝ) + 27) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ < _ := Real.sqrt_lt_sqrt (by positivity) hrad
  linarith

/-- Remark 4.1(ii) (`main.tex` ll. 823–826): for all `m ≤ n`, `dumAlpha n m < 1 / 2`. -/
theorem dumAlpha_lt_half {n m : ℕ} (hmn : m ≤ n) :
    dumAlpha n m < 1 / 2 := by
  rw [dumAlpha_def, div_lt_iff₀ (by positivity)]
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrad : (12 * (n : ℝ) + 27) ^ 2 +
      48 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * (3 * (n : ℝ) + 4) <
      (18 * (n : ℝ) + 35) ^ 2 := by
    have h1 : (m : ℝ) - 4 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.sqrt_nonneg (n : ℝ)]
    have h2 : 48 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * (3 * (n : ℝ) + 4) ≤
        48 * (n : ℝ) * (3 * (n : ℝ) + 4) := by
      nlinarith
    nlinarith
  have hsqrt : Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 +
      48 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * (3 * (n : ℝ) + 4)) < 18 * (n : ℝ) + 35 := by
    rcases le_or_gt 0 ((12 * (n : ℝ) + 27) ^ 2 +
        48 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * (3 * (n : ℝ) + 4)) with h0 | hneg
    · calc _ < Real.sqrt ((18 * (n : ℝ) + 35) ^ 2) := Real.sqrt_lt_sqrt h0 hrad
        _ = 18 * (n : ℝ) + 35 := Real.sqrt_sq (by positivity)
    · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]; positivity
  linarith

/-- Auxiliary cubic polynomial `g(s)` from `Eq. (4.15)` (`main.tex` l. 912). -/
noncomputable def dumCubicG (n m : ℕ) (s : ℝ) : ℝ :=
  2 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * s -
    (4 * (n : ℝ) + 9) * s ^ 2 - (2 * (n : ℝ) + 8 / 3) * s ^ 3

theorem dumCubicG_def (n m : ℕ) (s : ℝ) :
    dumCubicG n m s = 2 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * s -
      (4 * (n : ℝ) + 9) * s ^ 2 - (2 * (n : ℝ) + 8 / 3) * s ^ 3 := by rfl

/-- Positive critical point `s_*` of `dumCubicG` from Remark 4.2 (`main.tex` l. 935). -/
noncomputable def dumCritS (n m : ℕ) : ℝ :=
  (-(4 * (n : ℝ) + 9) +
    Real.sqrt ((4 * (n : ℝ) + 9) ^ 2 +
      2 * (6 * (n : ℝ) + 8) * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)))) /
    (6 * (n : ℝ) + 8)

theorem dumCritS_def (n m : ℕ) :
    dumCritS n m =
      (-(4 * (n : ℝ) + 9) +
        Real.sqrt ((4 * (n : ℝ) + 9) ^ 2 +
          2 * (6 * (n : ℝ) + 8) * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)))) /
        (6 * (n : ℝ) + 8) := by rfl

/-- Critical coupling threshold `κ_c` from `Eq. (4.18)` (`main.tex` l. 939). -/
noncomputable def dumKappaC (n m : ℕ) (DH : ℝ) : ℝ :=
  2 * (1 + 3 * Real.sqrt (n : ℝ)) * DH / dumCubicG n m (dumCritS n m)

theorem dumKappaC_def (n m : ℕ) (DH : ℝ) :
    dumKappaC n m DH = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DH / dumCubicG n m (dumCritS n m) := by rfl

/-- Predicate characterizing `ν₂` in `Eq. (4.19)` (`main.tex` l. 943) as the largest positive
root of `dumCubicG n m s = 2 * (1 + 3 * √n) * DH / κ`. -/
def IsLargestPosRootDumCubic (n m : ℕ) (DH κ ν₂ : ℝ) : Prop :=
  0 < ν₂ ∧
    dumCubicG n m ν₂ = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DH / κ ∧
    ∀ s : ℝ, 0 < s → dumCubicG n m s = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DH / κ → s ≤ ν₂

theorem isLargestPosRootDumCubic_iff (n m : ℕ) (DH κ ν₂ : ℝ) :
    IsLargestPosRootDumCubic n m DH κ ν₂ ↔
      0 < ν₂ ∧
        dumCubicG n m ν₂ = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DH / κ ∧
        ∀ s : ℝ, 0 < s →
          dumCubicG n m s = 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DH / κ → s ≤ ν₂ := by rfl

private lemma dumCritS_quad_eq {n m : ℕ} (hm : 4 * Real.sqrt (n : ℝ) < (m : ℝ)) :
    (6 * (n : ℝ) + 8) * dumCritS n m ^ 2 + 2 * (4 * (n : ℝ) + 9) * dumCritS n m =
      2 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) := by
  set b := 4 * (n : ℝ) + 9
  set a := 6 * (n : ℝ) + 8
  set c := (m : ℝ) - 4 * Real.sqrt (n : ℝ)
  have ha : a ≠ 0 := by positivity
  have hc : 0 < c := sub_pos.mpr hm
  have hdisc : 0 ≤ b ^ 2 + 2 * a * c := by positivity
  have hs : a * dumCritS n m + b = Real.sqrt (b ^ 2 + 2 * a * c) := by
    rw [dumCritS_def]; change a * ((-b + Real.sqrt (b ^ 2 + 2 * a * c)) / a) + b = _
    rw [mul_div_cancel₀ _ ha]; ring
  have hsq := congrArg (· ^ 2) hs
  rw [Real.sq_sqrt hdisc] at hsq
  have hid : a * ((6 * (n : ℝ) + 8) * dumCritS n m ^ 2 +
      2 * (4 * (n : ℝ) + 9) * dumCritS n m - 2 * c) =
      (a * dumCritS n m + b) ^ 2 - (b ^ 2 + 2 * a * c) := by
    dsimp [a, b]; ring
  have h0 : a * ((6 * (n : ℝ) + 8) * dumCritS n m ^ 2 +
      2 * (4 * (n : ℝ) + 9) * dumCritS n m - 2 * c) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h ha
  · linarith

/-- Remark 4.2 (`Eq. (4.18)`): under `4 √n < m`, `dumCritS n m > 0`, `dumCubicG` attains its
strict global maximum over `(0, ∞)` at `dumCritS n m`, and `dumCubicG n m (dumCritS n m) > 0`. -/
theorem dumCritS_pos_and_dumCubicG_pos {n m : ℕ} (hm : 4 * Real.sqrt (n : ℝ) < (m : ℝ)) :
    0 < dumCritS n m ∧ 0 < dumCubicG n m (dumCritS n m) ∧
      (∀ s > 0, s ≠ dumCritS n m → dumCubicG n m s < dumCubicG n m (dumCritS n m)) := by
  have hc : 0 < (m : ℝ) - 4 * Real.sqrt (n : ℝ) := sub_pos.mpr hm
  have hs_pos : 0 < dumCritS n m := by
    rw [dumCritS_def]
    refine div_pos ?_ (by positivity)
    have h1 : (4 * (n : ℝ) + 9) ^ 2 <
        (4 * (n : ℝ) + 9) ^ 2 + 2 * (6 * (n : ℝ) + 8) * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) := by
      have ha : 0 < 6 * (n : ℝ) + 8 := by positivity
      nlinarith
    have h2 : 4 * (n : ℝ) + 9 <
        Real.sqrt ((4 * (n : ℝ) + 9) ^ 2 +
          2 * (6 * (n : ℝ) + 8) * ((m : ℝ) - 4 * Real.sqrt (n : ℝ))) := by
      calc 4 * (n : ℝ) + 9 = Real.sqrt ((4 * (n : ℝ) + 9) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ < _ := Real.sqrt_lt_sqrt (by positivity) h1
    linarith
  have hquad := dumCritS_quad_eq hm
  have hg_pos : 0 < dumCubicG n m (dumCritS n m) := by
    rw [dumCubicG_def]
    have hid : 2 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) * dumCritS n m -
        (4 * (n : ℝ) + 9) * dumCritS n m ^ 2 - (2 * (n : ℝ) + 8 / 3) * dumCritS n m ^ 3 =
        dumCritS n m * ((4 * (n : ℝ) + 9) * dumCritS n m +
          (4 * (n : ℝ) + 16 / 3) * dumCritS n m ^ 2) := by
      linear_combination dumCritS n m * hquad.symm
    rw [hid]
    have h1 : 0 < 4 * (n : ℝ) + 9 := by positivity
    have h2 : 0 < 4 * (n : ℝ) + 16 / 3 := by positivity
    positivity
  refine ⟨hs_pos, hg_pos, fun s hs hne ↦ ?_⟩
  have hdiff : dumCubicG n m (dumCritS n m) - dumCubicG n m s =
      (dumCritS n m - s) ^ 2 *
        ((4 * (n : ℝ) + 9) + (2 * (n : ℝ) + 8 / 3) * (2 * dumCritS n m + s)) := by
    rw [dumCubicG_def, dumCubicG_def]
    linear_combination (dumCritS n m - s) * hquad.symm
  have hsq_pos : 0 < (dumCritS n m - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  have hfac_pos : 0 < (4 * (n : ℝ) + 9) + (2 * (n : ℝ) + 8 / 3) * (2 * dumCritS n m + s) := by
    positivity
  linarith [mul_pos hsq_pos hfac_pos]

private lemma dumCubicG_dumAlpha_eq_zero {n m : ℕ} (hm : 4 * Real.sqrt (n : ℝ) < (m : ℝ)) :
    dumCubicG n m (dumAlpha n m) = 0 := by
  set B := 12 * (n : ℝ) + 27
  set A := 4 * (3 * (n : ℝ) + 4)
  set C := (m : ℝ) - 4 * Real.sqrt (n : ℝ)
  have hA : A ≠ 0 := by positivity
  have hC : 0 < C := sub_pos.mpr hm
  have hdisc : 0 ≤ B ^ 2 + 48 * C * (3 * (n : ℝ) + 4) := by positivity
  have hs : A * dumAlpha n m + B = Real.sqrt (B ^ 2 + 48 * C * (3 * (n : ℝ) + 4)) := by
    rw [dumAlpha_def]
    change A * ((-B + Real.sqrt (B ^ 2 + 48 * C * (3 * (n : ℝ) + 4))) / A) + B = _
    rw [mul_div_cancel₀ _ hA]; ring
  have hsq := congrArg (· ^ 2) hs
  rw [Real.sq_sqrt hdisc] at hsq
  have hq : (2 * (n : ℝ) + 8 / 3) * dumAlpha n m ^ 2 + (4 * (n : ℝ) + 9) * dumAlpha n m -
      2 * C = 0 := by
    have hid : 24 * (3 * (n : ℝ) + 4) *
        ((2 * (n : ℝ) + 8 / 3) * dumAlpha n m ^ 2 + (4 * (n : ℝ) + 9) * dumAlpha n m - 2 * C) =
        (A * dumAlpha n m + B) ^ 2 - (B ^ 2 + 48 * C * (3 * (n : ℝ) + 4)) := by
      dsimp [A, B]; ring
    have h0 : 24 * (3 * (n : ℝ) + 4) *
        ((2 * (n : ℝ) + 8 / 3) * dumAlpha n m ^ 2 + (4 * (n : ℝ) + 9) * dumAlpha n m - 2 * C) =
        0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · linarith [show (0 : ℝ) < 24 * (3 * (n : ℝ) + 4) by positivity]
    · exact h
  rw [dumCubicG_def]
  linear_combination -dumAlpha n m * hq

/-- Remark 4.2 (`Eq. (4.19)`, `main.tex` ll. 938–944): when `4 √n < m`, `0 ≤ DH`, `0 < κ`, and
`dumKappaC n m DH < κ`, there exists a unique largest positive root `ν₂` of
`dumCubicG n m s = 2(1 + 3√n) DH / κ`, satisfying `dumCritS n m < ν₂ ≤ dumAlpha n m`. -/
theorem existsUnique_largestPosRoot_dumCubic {n m : ℕ}
    (hm : 4 * Real.sqrt (n : ℝ) < (m : ℝ)) {DH κ : ℝ}
    (hDH : 0 ≤ DH) (hκ : 0 < κ) (hκc : dumKappaC n m DH < κ) :
    ∃! ν₂ : ℝ, IsLargestPosRootDumCubic n m DH κ ν₂ := by
  obtain ⟨hs_pos, hg_pos, _⟩ := dumCritS_pos_and_dumCubicG_pos hm
  have hquad := dumCritS_quad_eq hm
  set rhs := 2 * (1 + 3 * Real.sqrt (n : ℝ)) * DH / κ
  have hrhs_nn : 0 ≤ rhs := by positivity
  have hrhs_lt : rhs < dumCubicG n m (dumCritS n m) := by
    rw [dumKappaC_def, div_lt_iff₀ hg_pos] at hκc
    dsimp [rhs]; rw [div_lt_iff₀ hκ]; linarith
  have hα_pos : 0 < dumAlpha n m := dumAlpha_pos hm
  have hg_α : dumCubicG n m (dumAlpha n m) = 0 := dumCubicG_dumAlpha_eq_zero hm
  have hanti : ∀ ⦃x y : ℝ⦄, dumCritS n m ≤ x → x < y → dumCubicG n m y < dumCubicG n m x := by
    intro x y hx hxy
    have hy_pos : 0 < y := hs_pos.trans_le (hx.trans hxy.le)
    have hx_pos : 0 < x := hs_pos.trans_le hx
    have hdiff : dumCubicG n m x - dumCubicG n m y =
        (y - x) * ((4 * (n : ℝ) + 9) * (x + y - 2 * dumCritS n m) +
          (2 * (n : ℝ) + 8 / 3) * (x ^ 2 + x * y + y ^ 2 - 3 * dumCritS n m ^ 2)) := by
      rw [dumCubicG_def, dumCubicG_def]
      linear_combination (x - y) * hquad.symm
    have hxy_sub : 0 < y - x := sub_pos.mpr hxy
    have h1 : 0 < x + y - 2 * dumCritS n m := by linarith
    have h2 : 0 < x ^ 2 + x * y + y ^ 2 - 3 * dumCritS n m ^ 2 := by nlinarith
    have hfac : 0 < (4 * (n : ℝ) + 9) * (x + y - 2 * dumCritS n m) +
        (2 * (n : ℝ) + 8 / 3) * (x ^ 2 + x * y + y ^ 2 - 3 * dumCritS n m ^ 2) := by positivity
    linarith [mul_pos hxy_sub hfac]
  have hs_lt_α : dumCritS n m < dumAlpha n m := by
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hg_α; linarith
    · have hpos_le : ∀ s ∈ Set.Ioo 0 (dumCritS n m), 0 < dumCubicG n m s := fun s hs ↦ by
        have h1 : 2 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) -
            (4 * (n : ℝ) + 9) * s - (2 * (n : ℝ) + 8 / 3) * s ^ 2 > 0 := by
          have hs1 := hs.1; have hs2 := hs.2
          have hsub : 2 * ((m : ℝ) - 4 * Real.sqrt (n : ℝ)) -
              (4 * (n : ℝ) + 9) * s - (2 * (n : ℝ) + 8 / 3) * s ^ 2 =
              (4 * (n : ℝ) + 9) * (2 * dumCritS n m - s) +
                (2 * (n : ℝ) + 8 / 3) * (3 * dumCritS n m ^ 2 - s ^ 2) := by
            linear_combination hquad.symm
          rw [hsub]
          have hsq_lt : s ^ 2 < 3 * dumCritS n m ^ 2 := by nlinarith
          have ha : 0 < 4 * (n : ℝ) + 9 := by positivity
          have hb : 0 < 2 * (n : ℝ) + 8 / 3 := by positivity
          nlinarith
        have hmul := mul_pos hs.1 h1
        rw [dumCubicG_def]; nlinarith
      linarith [hpos_le (dumAlpha n m) ⟨hα_pos, hlt⟩]
  have hcont : Continuous (dumCubicG n m) := by
    rw [funext (dumCubicG_def n m)]; fun_prop
  have hivt : rhs ∈ Set.Icc (dumCubicG n m (dumAlpha n m)) (dumCubicG n m (dumCritS n m)) := by
    rw [hg_α]; exact ⟨hrhs_nn, hrhs_lt.le⟩
  obtain ⟨ν₂, hν_mem, hν_eq⟩ := intermediate_value_Icc' hs_lt_α.le hcont.continuousOn hivt
  have hν_gt : dumCritS n m < ν₂ := by
    rcases hν_mem.1.eq_or_lt with heq | hlt
    · rw [← heq] at hν_eq; linarith
    · exact hlt
  have hν_root : IsLargestPosRootDumCubic n m DH κ ν₂ := by
    refine ⟨hs_pos.trans hν_gt, hν_eq, fun s _ hs_eq ↦ ?_⟩
    by_contra! hgt
    have hlt := hanti hν_gt.le hgt
    linarith
  refine ⟨ν₂, hν_root, fun y hy ↦ ?_⟩
  exact le_antisymm (hν_root.2.2 y hy.1 hy.2.1) (hy.2.2 ν₂ hν_root.1 hν_root.2.1)

/-! ### 3. Opposite-Phase Counterexample Family & Refutations of Section 4 Claims -/

section Disproofs

private noncomputable def dumPhaseU (n : Type u) [DecidableEq n]
    (ω θ t : ℝ) : Fin 2 → Matrix n n ℂ :=
  ![1, Complex.exp (((θ - ω * t : ℝ) : ℂ) * Complex.I) • 1]

private noncomputable def dumPhaseV (m : Type u) [DecidableEq m]
    (ω θ t : ℝ) : Fin 2 → Matrix m m ℂ :=
  ![1, Complex.exp (((ω * t - θ : ℝ) : ℂ) * Complex.I) • 1]

private lemma exp_phase_unit (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  have h0 : (φ : ℂ) * Complex.I + ((-φ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero]

private lemma star_exp_phase (φ : ℝ) :
    star (Complex.exp ((φ : ℂ) * Complex.I)) = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma dumPhase_mem_unitary {α : Type u} [Fintype α] [DecidableEq α] (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) • (1 : Matrix α α ℂ) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, star_exp_phase]
  rw [mul_comm, exp_phase_unit, one_smul]

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 :=
  (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j

private lemma hasDerivAt_exp_phase_smul_one {α : Type u} [Finite α] [DecidableEq α]
    (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (((a + b * s : ℝ) : ℂ) * Complex.I) • (1 : Matrix α α ℂ))
      (((b : ℂ) * Complex.I * Complex.exp (((a + b * t : ℝ) : ℂ) * Complex.I)) •
        (1 : Matrix α α ℂ)) t := by
  cases nonempty_fintype α
  have hlin : HasDerivAt (fun s : ℝ ↦ ((a + b * s : ℝ) : ℂ) * Complex.I)
      ((b : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ a + b * s) b t := by
      simpa using ((hasDerivAt_id t).const_mul b).const_add a
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    simpa [Complex.ofRealCLM_apply] using h2.mul_const Complex.I
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (((a + b * s : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((a + b * t : ℝ) : ℂ) * Complex.I) * ((b : ℂ) * Complex.I)) t :=
    (Complex.hasDerivAt_exp _).comp t hlin
  have hsmul := hexp.smul_const (1 : Matrix α α ℂ)
  refine hsmul.congr_deriv ?_
  congr 1; ring

private lemma dumPhase_coupling_eq_zero {α β : Type u}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (φ : ℝ) (j : Fin 2) :
    ∑ k : Fin 2,
      (⟪(![1, Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) • (1 : Matrix β β ℂ)] :
            Fin 2 → Matrix β β ℂ) j,
          (![1, Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) • (1 : Matrix β β ℂ)] :
            Fin 2 → Matrix β β ℂ) k⟫_ℂ •
        (![1, Complex.exp ((φ : ℂ) * Complex.I) • (1 : Matrix α α ℂ)] :
          Fin 2 → Matrix α α ℂ) k -
      ⟪(![1, Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) • (1 : Matrix β β ℂ)] :
            Fin 2 → Matrix β β ℂ) k,
          (![1, Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) • (1 : Matrix β β ℂ)] :
            Fin 2 → Matrix β β ℂ) j⟫_ℂ •
        ((![1, Complex.exp ((φ : ℂ) * Complex.I) • (1 : Matrix α α ℂ)] :
            Fin 2 → Matrix α α ℂ) j *
          ((![1, Complex.exp ((φ : ℂ) * Complex.I) • (1 : Matrix α α ℂ)] :
            Fin 2 → Matrix α α ℂ) k)ᴴ *
          (![1, Complex.exp ((φ : ℂ) * Complex.I) • (1 : Matrix α α ℂ)] :
            Fin 2 → Matrix α α ℂ) j)) = 0 := by
  have hunit1 : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = 1 :=
    exp_phase_unit φ
  have hunit2 : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) = 1 :=
    by rw [mul_comm]; exact hunit1
  have hstar_neg : star (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    simpa using star_exp_phase (-φ)
  rw [Fin.sum_univ_two]
  rcases fin2_cases j with rfl | rfl
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.mul_one, Matrix.one_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.trace_smul,
      Matrix.trace_one, star_exp_phase, hstar_neg, smul_eq_mul, smul_smul, sub_self, zero_add]
    have hmul : (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Fintype.card β : ℂ)) *
        Complex.exp ((φ : ℂ) * Complex.I) =
        (Complex.exp ((φ : ℂ) * Complex.I) * (Fintype.card β : ℂ)) *
          Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
      calc (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Fintype.card β : ℂ)) *
            Complex.exp ((φ : ℂ) * Complex.I)
          = (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I)) *
              (Fintype.card β : ℂ) := by ring
        _ = (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)) *
              (Fintype.card β : ℂ) := by rw [hunit2, hunit1]
        _ = _ := by ring
    rw [hmul, sub_self]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.mul_smul, smul_smul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.trace_smul, Matrix.trace_one,
      star_exp_phase, hstar_neg, hunit2, mul_one, smul_eq_mul, sub_self, add_zero]
    rw [← sub_smul]
    have hz : Complex.exp ((φ : ℂ) * Complex.I) * (Fintype.card β : ℂ) -
        (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Fintype.card β : ℂ)) *
          (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I)) =
        (1 - Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I)) *
          (Complex.exp ((φ : ℂ) * Complex.I) * (Fintype.card β : ℂ)) := by ring
    rw [hz, hunit2, sub_self, zero_mul, zero_smul]

private lemma isDUMSol_dumPhase {n m : Type u}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] (ω θ κ : ℝ) :
    IsDUMSol (![0, (ω : ℂ) • (1 : Matrix n n ℂ)]) (![0, ((-ω : ℝ) : ℂ) • (1 : Matrix m m ℂ)]) κ
      (dumPhaseU n ω θ) (dumPhaseV m ω θ) := by
  rw [isDUMSol_iff]
  refine ⟨fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · exact Matrix.conjTranspose_zero
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, RCLike.star_def, Complex.conj_ofReal],
    fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · exact Matrix.conjTranspose_zero
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, RCLike.star_def, Complex.conj_ofReal],
    fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · dsimp only [dumPhaseU, Matrix.cons_val_zero]; exact one_mem (Matrix.unitaryGroup n ℂ)
      · dsimp only [dumPhaseU, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [mul_zero, sub_zero]
        exact dumPhase_mem_unitary θ,
    fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · dsimp only [dumPhaseV, Matrix.cons_val_zero]; exact one_mem (Matrix.unitaryGroup m ℂ)
      · dsimp only [dumPhaseV, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [mul_zero, zero_sub]
        exact dumPhase_mem_unitary (-θ),
    fun t _ ↦ ⟨hasDerivWithinAt_pi.mpr fun j ↦ ?_, hasDerivWithinAt_pi.mpr fun j ↦ ?_⟩⟩
  · have hcoup : dumRhsU (![0, (ω : ℂ) • (1 : Matrix n n ℂ)]) κ
        (dumPhaseU n ω θ t) (dumPhaseV m ω θ t) j =
        -(Complex.I • ((![0, (ω : ℂ) • (1 : Matrix n n ℂ)] : Fin 2 → Matrix n n ℂ) j *
          dumPhaseU n ω θ t j)) := by
      rw [dumRhsU_def]
      have h0 := dumPhase_coupling_eq_zero (α := n) (β := m) (θ - ω * t) j
      have hv : dumPhaseV m ω θ t =
          ![1, Complex.exp (((-(θ - ω * t) : ℝ) : ℂ) * Complex.I) • (1 : Matrix m m ℂ)] := by
        ext k a b; fin_cases k <;> simp [dumPhaseV, neg_sub]
      rw [hv]; dsimp [dumPhaseU]
      rw [h0, smul_zero, smul_zero, add_zero]
    rw [hcoup]
    rcases fin2_cases j with rfl | rfl
    · simpa [dumPhaseU] using hasDerivWithinAt_const t (Set.Ici 0) (1 : Matrix n n ℂ)
    · have hd := (hasDerivAt_exp_phase_smul_one (α := n) θ (-ω) t).hasDerivWithinAt (s := Set.Ici 0)
      have hfun : (fun s : ℝ ↦ dumPhaseU n ω θ s 1) =
          fun s : ℝ ↦ Complex.exp (((θ + -ω * s : ℝ) : ℂ) * Complex.I) • (1 : Matrix n n ℂ) := by
        ext s a b; simp [dumPhaseU, sub_eq_add_neg]
      rw [hfun]; refine hd.congr_deriv ?_
      simp only [dumPhaseU, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, ← neg_smul, sub_eq_add_neg, neg_mul]
      congr 1; push_cast; ring
  · have hcoup : dumRhsV (![0, ((-ω : ℝ) : ℂ) • (1 : Matrix m m ℂ)]) κ
        (dumPhaseU n ω θ t) (dumPhaseV m ω θ t) j =
        -(Complex.I • ((![0, ((-ω : ℝ) : ℂ) • (1 : Matrix m m ℂ)] : Fin 2 → Matrix m m ℂ) j *
          dumPhaseV m ω θ t j)) := by
      rw [dumRhsV_def, dumRhsU_def]
      have h0 := dumPhase_coupling_eq_zero (α := m) (β := n) (ω * t - θ) j
      have hu : dumPhaseU n ω θ t =
          ![1, Complex.exp (((-(ω * t - θ) : ℝ) : ℂ) * Complex.I) • (1 : Matrix n n ℂ)] := by
        ext k a b; fin_cases k <;> simp [dumPhaseU, neg_sub]
      rw [hu]; dsimp [dumPhaseV]
      rw [h0, smul_zero, smul_zero, add_zero]
    rw [hcoup]
    rcases fin2_cases j with rfl | rfl
    · simpa [dumPhaseV] using hasDerivWithinAt_const t (Set.Ici 0) (1 : Matrix m m ℂ)
    · have hd := (hasDerivAt_exp_phase_smul_one (α := m) (-θ) ω t).hasDerivWithinAt (s := Set.Ici 0)
      have hfun : (fun s : ℝ ↦ dumPhaseV m ω θ s 1) =
          fun s : ℝ ↦ Complex.exp (((-θ + ω * s : ℝ) : ℂ) * Complex.I) • (1 : Matrix m m ℂ) := by
        ext s a b; simp [dumPhaseV, sub_eq_neg_add]
      rw [hfun]; refine hd.congr_deriv ?_
      simp only [dumPhaseV, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, ← neg_smul, sub_eq_neg_add]
      congr 1; push_cast; ring

private lemma continuous_dmTotalAgg_dumPhase_zero {n m : Type u}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] (ω : ℝ) :
    Continuous (fun θ : ℝ ↦ dmTotalAgg (dumPhaseU n ω θ 0) (dumPhaseV m ω θ 0)) ∧
      dmTotalAgg (dumPhaseU n ω 0 0) (dumPhaseV m ω 0 0) = 0 := by
  have hcU : Continuous (fun θ : ℝ ↦ dumPhaseU n ω θ 0) := by
    refine continuous_pi fun j ↦ ?_
    rcases fin2_cases j with rfl | rfl
    · simpa [dumPhaseU] using continuous_const
    · have h1 : Continuous (fun θ : ℝ ↦ Complex.exp (((θ - ω * 0 : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      dsimp only [dumPhaseU, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact h1.smul continuous_const
  have hcV : Continuous (fun θ : ℝ ↦ dumPhaseV m ω θ 0) := by
    refine continuous_pi fun j ↦ ?_
    rcases fin2_cases j with rfl | rfl
    · simpa [dumPhaseV] using continuous_const
    · have h1 : Continuous (fun θ : ℝ ↦ Complex.exp (((ω * 0 - θ : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      dsimp only [dumPhaseV, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact h1.smul continuous_const
  have hcDU : Continuous (fun θ : ℝ ↦ dmDiam (dumPhaseU n ω θ 0)) := by
    simp only [dmDiam_def]
    exact Continuous.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
      ((continuous_apply p.1).comp hcU |>.sub ((continuous_apply p.2).comp hcU)).norm
  have hcDV : Continuous (fun θ : ℝ ↦ dmDiam (dumPhaseV m ω θ 0)) := by
    simp only [dmDiam_def]
    exact Continuous.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
      ((continuous_apply p.1).comp hcV |>.sub ((continuous_apply p.2).comp hcV)).norm
  have hcSU : Continuous (fun θ : ℝ ↦ dmSkew (dumPhaseU n ω θ 0)) := by
    simp only [dmSkew_def]
    exact Continuous.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
      (continuous_const.sub
        (((continuous_apply p.1).comp hcU).inner ((continuous_apply p.2).comp hcU))).norm
  have hcSV : Continuous (fun θ : ℝ ↦ dmSkew (dumPhaseV m ω θ 0)) := by
    simp only [dmSkew_def]
    exact Continuous.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
      (continuous_const.sub
        (((continuous_apply p.1).comp hcV).inner ((continuous_apply p.2).comp hcV))).norm
  have hcont : Continuous (fun θ : ℝ ↦ dmTotalAgg (dumPhaseU n ω θ 0) (dumPhaseV m ω θ 0)) := by
    simp only [dmTotalAgg_def]; exact ((hcDU.add hcDV).add hcSU).add hcSV
  refine ⟨hcont, ?_⟩
  have hU0 : dumPhaseU n ω 0 0 = fun _ ↦ 1 := by
    ext j a b; fin_cases j <;> simp [dumPhaseU]
  have hV0 : dumPhaseV m ω 0 0 = fun _ ↦ 1 := by
    ext j a b; fin_cases j <;> simp [dumPhaseV]
  have h1U : ⟪(1 : Matrix n n ℂ), (1 : Matrix n n ℂ)⟫_ℂ = (Fintype.card n : ℂ) := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.trace_one]
  have h1V : ⟪(1 : Matrix m m ℂ), (1 : Matrix m m ℂ)⟫_ℂ = (Fintype.card m : ℂ) := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.trace_one]
  rw [hU0, hV0, dmTotalAgg_def, dmDiam_def, dmDiam_def, dmSkew_def, dmSkew_def]
  simp only [h1U, h1V, sub_self, norm_zero, add_zero, Finset.sup'_const]

private lemma exists_small_phase {n m : Type u}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ω : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 ∧
      dmTotalAgg (dumPhaseU n ω θ 0) (dumPhaseV m ω θ 0) < ε := by
  obtain ⟨hcont, h0⟩ := continuous_dmTotalAgg_dumPhase_zero (n := n) (m := m) ω
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  let θ := min (δ / 2) 1
  have hθ_pos : 0 < θ := lt_min (half_pos hδ) one_pos
  have hθ_lt_δ : dist θ 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hθ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hθ_lt_pi : θ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have hlt_ε : dmTotalAgg (dumPhaseU n ω θ 0) (dumPhaseV m ω θ 0) < ε := by
    have hd := hball hθ_lt_δ
    rw [h0, Real.dist_0_eq_abs] at hd
    exact (le_abs_self _).trans_lt hd
  have hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := by
    intro heq
    have him := congrArg Complex.im heq
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne' him
  exact ⟨θ, hθ_pos, hθ_lt_pi, hne, hlt_ε⟩

/-- Disproof of `Theorem 4.1` (`main.tex:791–804`, `arXiv:2103.17029v1`): on `N = 2`,
`n = m = Fin 17` (`17 ≥ 17 > 4 √17`), for every `κ > 0` there exists a stationary solution
`(U, V)` of `Eq. (4.4)` satisfying `U 0 0 ≠ U 0 1` and `0 < L(0) < dumAlpha 17 17` for which
`L(t) = L(0) > 0` for all `t ≥ 0`, so neither `L(t) → 0` nor `ExhibitsCompleteAggregation U V`
holds. -/
theorem theorem4_1_disproof :
    ∀ {κ : ℝ}, 0 < κ →
      Fintype.card (Fin 17) ≤ Fintype.card (Fin 17) ∧
      4 * Real.sqrt (Fintype.card (Fin 17) : ℝ) < (Fintype.card (Fin 17) : ℝ) ∧
      ∃ (U : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ)
        (V : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
        IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V ∧
        U 0 0 ≠ U 0 1 ∧
        0 < dmTotalAgg (U 0) (V 0) ∧
        dmTotalAgg (U 0) (V 0) <
          dumAlpha (Fintype.card (Fin 17)) (Fintype.card (Fin 17)) ∧
        ¬ Tendsto (fun t ↦ dmTotalAgg (U t) (V t)) atTop (nhds 0) ∧
        ¬ ExhibitsCompleteAggregation U V := by
  intro κ _hκ
  have hgt : 4 * Real.sqrt (17 : ℝ) < (17 : ℝ) := by
    have hsq : (4 * Real.sqrt (17 : ℝ)) ^ 2 < (17 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_nonneg (17 : ℝ)]
  have hα_pos : 0 < dumAlpha 17 17 := dumAlpha_pos hgt
  obtain ⟨θ, _, _, hne, hlt_α⟩ := exists_small_phase (n := Fin 17) (m := Fin 17) 0 hα_pos
  let U := dumPhaseU (Fin 17) 0 θ
  let V := dumPhaseV (Fin 17) 0 θ
  have hsol0 := isDUMSol_dumPhase (n := Fin 17) (m := Fin 17) 0 θ κ
  have hH0 : (![0, ((0 : ℝ) : ℂ) • (1 : Matrix (Fin 17) (Fin 17) ℂ)] :
      Fin 2 → Matrix (Fin 17) (Fin 17) ℂ) = fun _ ↦ 0 := by
    ext j a b; fin_cases j <;> simp
  simp only [neg_zero] at hsol0; rw [hH0] at hsol0
  have hconstU : ∀ t, U t = U 0 := fun t ↦ by ext j a b; fin_cases j <;> simp [U, dumPhaseU]
  have hconstV : ∀ t, V t = V 0 := fun t ↦ by ext j a b; fin_cases j <;> simp [V, dumPhaseV]
  have hU_ne : U 0 0 ≠ U 0 1 := by
    intro heq
    have h00 := congrFun (congrFun heq.symm 0) 0
    simp only [U, dumPhaseU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_zero, sub_zero] at h00
    exact hne h00
  have hdiam_pos : 0 < ‖U 0 1 - U 0 0‖ := by
    rw [norm_pos_iff, sub_ne_zero]; exact hU_ne.symm
  have hDU_pos : 0 < dmDiam (U 0) := by
    refine hdiam_pos.trans_le ?_
    rw [dmDiam_def]
    exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖U 0 p.1 - U 0 p.2‖)
      (Finset.mem_univ (1, 0))
  have hL0_pos : 0 < dmTotalAgg (U 0) (V 0) := by
    have hDV : 0 ≤ dmDiam (V 0) := by
      rw [dmDiam_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
    have hSU : 0 ≤ dmSkew (U 0) := by
      rw [dmSkew_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
    have hSV : 0 ≤ dmSkew (V 0) := by
      rw [dmSkew_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
    rw [dmTotalAgg_def]; linarith
  have hnot_L : ¬ Tendsto (fun t ↦ dmTotalAgg (U t) (V t)) atTop (nhds 0) := by
    have hfn : (fun t ↦ dmTotalAgg (U t) (V t)) = fun _ ↦ dmTotalAgg (U 0) (V 0) :=
      funext fun t ↦ by rw [hconstU t, hconstV t]
    rw [hfn]
    intro htend
    exact hL0_pos.ne' (tendsto_nhds_unique tendsto_const_nhds htend)
  have hnot_agg : ¬ ExhibitsCompleteAggregation U V := by
    rw [exhibitsCompleteAggregation_iff]
    let c0 := Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
      ‖U 0 p.1 - U 0 p.2‖ + ‖V 0 p.1 - V 0 p.2‖
    have hc0_pos : 0 < c0 := by
      have hle : ‖U 0 1 - U 0 0‖ + ‖V 0 1 - V 0 0‖ ≤ c0 :=
        Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖U 0 p.1 - U 0 p.2‖ + ‖V 0 p.1 - V 0 p.2‖)
          (Finset.mem_univ (1, 0))
      linarith [norm_nonneg (V 0 1 - V 0 0)]
    have hfn : (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
        ‖U t p.1 - U t p.2‖ + ‖V t p.1 - V t p.2‖) = fun _ ↦ c0 :=
      funext fun t ↦ by rw [hconstU t, hconstV t]
    rw [hfn]
    intro htend
    exact hc0_pos.ne' (tendsto_nhds_unique tendsto_const_nhds htend)
  refine ⟨le_rfl, ?_, U, V, hsol0, hU_ne, hL0_pos, ?_, hnot_L, hnot_agg⟩
  · simpa [Fintype.card_fin] using hgt
  · simpa [Fintype.card_fin] using hlt_α

/-- Standing-hypothesis non-vacuity witness for `Theorem 4.1`: all hypotheses of `Eq. (4.7)`
are jointly satisfied by a non-trivial (`U 0 0 ≠ U 0 1`) global solution on `U(17) × U(17)`. -/
theorem theorem4_1_nonvacuous :
    Fintype.card (Fin 17) ≤ Fintype.card (Fin 17) ∧
      4 * Real.sqrt (Fintype.card (Fin 17) : ℝ) < (Fintype.card (Fin 17) : ℝ) ∧
      ∃ (U : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ)
        (V : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
        IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V ∧
        U 0 0 ≠ U 0 1 ∧
        dmTotalAgg (U 0) (V 0) <
          dumAlpha (Fintype.card (Fin 17)) (Fintype.card (Fin 17)) := by
  obtain ⟨hle, hgt, U, V, hsol, hne, _, hlt, _, _⟩ := theorem4_1_disproof one_pos
  exact ⟨hle, hgt, U, V, hsol, hne, hlt⟩

private noncomputable def counterH18 : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ :=
  ![0, ((1 : ℝ) : ℂ) • 1]

private noncomputable def counterG17 : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ :=
  ![0, ((-1 : ℝ) : ℂ) • 1]

private lemma card_18_17_gt_four_sqrt :
    Fintype.card (Fin 17) ≤ Fintype.card (Fin 18) ∧
      4 * Real.sqrt (Fintype.card (Fin 18) : ℝ) < (Fintype.card (Fin 17) : ℝ) := by
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  refine ⟨by norm_num, ?_⟩
  have hsq : (4 * Real.sqrt (18 : ℝ)) ^ 2 < (17 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  nlinarith [Real.sqrt_nonneg (18 : ℝ)]

private lemma dmFreqDiam_counterH18_G17 :
    dmFreqDiam counterH18 = Real.sqrt 18 ∧ dmFreqDiam counterG17 = Real.sqrt 17 ∧
      0 < dmFreqDiam counterG17 ∧ dmFreqDiam counterG17 ≤ dmFreqDiam counterH18 := by
  have hH : dmFreqDiam counterH18 = Real.sqrt 18 := by
    rw [dmFreqDiam_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      rintro ⟨i, j⟩ _
      fin_cases i <;> fin_cases j <;>
        simp [counterH18, Matrix.frobenius_norm_one, Fintype.card_fin]
    · have hle := Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦ ‖counterH18 q.1 - counterH18 q.2‖)
        (Finset.mem_univ (1, 0))
      have heq : ‖counterH18 1 - counterH18 0‖ = Real.sqrt 18 := by
        dsimp only [counterH18, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [sub_zero, Complex.ofReal_one, one_smul, Matrix.frobenius_norm_one, Fintype.card_fin,
          Nat.cast_ofNat]
      exact heq ▸ hle
  have hG : dmFreqDiam counterG17 = Real.sqrt 17 := by
    rw [dmFreqDiam_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      rintro ⟨i, j⟩ _
      fin_cases i <;> fin_cases j <;>
        simp [counterG17, Matrix.frobenius_norm_one, Fintype.card_fin]
    · have hle := Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦ ‖counterG17 q.1 - counterG17 q.2‖)
        (Finset.mem_univ (1, 0))
      have heq : ‖counterG17 1 - counterG17 0‖ = Real.sqrt 17 := by
        dsimp only [counterG17, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [sub_zero, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, norm_neg,
          Matrix.frobenius_norm_one, Fintype.card_fin, Nat.cast_ofNat]
      exact heq ▸ hle
  refine ⟨hH, hG, ?_, ?_⟩
  · rw [hG]; exact Real.sqrt_pos.mpr (by norm_num)
  · rw [hG, hH]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma exp_odd_pi_mul_I (k : ℕ) :
    Complex.exp (((-(Real.pi + (k : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = -1 ∧
    Complex.exp (((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = -1 := by
  have hpos : Complex.exp (((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [Complex.exp_ofReal_mul_I]
    have hc : Real.cos (Real.pi + (k : ℝ) * (2 * Real.pi)) = -1 := by
      rw [Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hs : Real.sin (Real.pi + (k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    rw [hc, hs]; simp
  refine ⟨?_, hpos⟩
  have hconj := star_exp_phase (Real.pi + (k : ℝ) * (2 * Real.pi))
  rw [hpos] at hconj
  simpa using hconj.symm

private lemma dumPhase_zero_ge_seventy_at_odd_pi (k : ℕ) :
    let t := Real.pi + (k : ℝ) * (2 * Real.pi)
    70 ≤ dmTotalAgg (dumPhaseU (Fin 18) 1 0 t) (dumPhaseV (Fin 17) 1 0 t) := by
  intro t
  obtain ⟨hneg, hpos⟩ := exp_odd_pi_mul_I k
  have hUt : dumPhaseU (Fin 18) 1 0 t = ![1, -1] := by
    ext j a b; rcases fin2_cases j with rfl | rfl
    · simp [dumPhaseU]
    · simp only [dumPhaseU, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, one_mul]
      rw [hneg, neg_one_smul]
  have hVt : dumPhaseV (Fin 17) 1 0 t = ![1, -1] := by
    ext j a b; rcases fin2_cases j with rfl | rfl
    · simp [dumPhaseV]
    · simp only [dumPhaseV, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, one_mul]
      rw [hpos, neg_one_smul]
  have hSU : (36 : ℝ) ≤ dmSkew (dumPhaseU (Fin 18) 1 0 t) := by
    rw [hUt, dmSkew_def]
    have hle := Finset.le_sup'
      (fun p : Fin 2 × Fin 2 ↦
        ‖(Fintype.card (Fin 18) : ℂ) - ⟪(![1, -1] : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ) p.1,
          (![1, -1] : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ) p.2⟫_ℂ‖)
      (Finset.mem_univ (0, 1))
    have hval : ‖(Fintype.card (Fin 18) : ℂ) -
        ⟪(1 : Matrix (Fin 18) (Fin 18) ℂ), -(1 : Matrix (Fin 18) (Fin 18) ℂ)⟫_ℂ‖ = 36 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin, sub_neg_eq_add]
      norm_num
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    rwa [hval] at hle
  have hSV : (34 : ℝ) ≤ dmSkew (dumPhaseV (Fin 17) 1 0 t) := by
    rw [hVt, dmSkew_def]
    have hle := Finset.le_sup'
      (fun p : Fin 2 × Fin 2 ↦
        ‖(Fintype.card (Fin 17) : ℂ) - ⟪(![1, -1] : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ) p.1,
          (![1, -1] : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ) p.2⟫_ℂ‖)
      (Finset.mem_univ (0, 1))
    have hval : ‖(Fintype.card (Fin 17) : ℂ) -
        ⟪(1 : Matrix (Fin 17) (Fin 17) ℂ), -(1 : Matrix (Fin 17) (Fin 17) ℂ)⟫_ℂ‖ = 34 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin, sub_neg_eq_add]
      norm_num
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    rwa [hval] at hle
  have hDU : 0 ≤ dmDiam (dumPhaseU (Fin 18) 1 0 t) := by
    rw [dmDiam_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
  have hDV : 0 ≤ dmDiam (dumPhaseV (Fin 17) 1 0 t) := by
    rw [dmDiam_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
  rw [dmTotalAgg_def]; linarith

/-- Disproof of `Proposition 4.1` (`main.tex:892–903`, `arXiv:2103.17029v1`): on `N = 2`,
`n = Fin 18`, `m = Fin 17` (`18 ≥ 17 > 4 √18`), there exist Hermitian natural frequencies `(H, G)`
with `0 < D_F(G) ≤ D_F(H)` such that for every `DH ≥ 0`, every `κ > dumKappaC 18 17 DH`, and
the largest positive root `ν₂` of `Eq. (4.19)`, there exists a global solution `(U_κ, V_κ)` of
`Eq. (4.1)` starting at synchronized initial data `L(0) = 0 < ν₂` whose total aggregation
functional `L(t)` is bounded above on `[0, ∞)` yet satisfies `70 ≤ limsup_{t → ∞} L(t)` for every
`κ`, so `limsup_{t → ∞} L(t)` does not converge to `0` as `κ → ∞`. -/
theorem prop4_1_disproof :
    ∃ (H : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ) (G : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
      (∀ j, (H j)ᴴ = H j) ∧ (∀ j, (G j)ᴴ = G j) ∧
      Fintype.card (Fin 17) ≤ Fintype.card (Fin 18) ∧
      4 * Real.sqrt (Fintype.card (Fin 18) : ℝ) < (Fintype.card (Fin 17) : ℝ) ∧
      0 < dmFreqDiam G ∧ dmFreqDiam G ≤ dmFreqDiam H ∧
      ∃ (U : ℝ → ℝ → Fin 2 → Matrix (Fin 18) (Fin 18) ℂ)
        (V : ℝ → ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
        (∀ κ : ℝ, IsDUMSol H G κ (U κ) (V κ) ∧
          dmTotalAgg (U κ 0) (V κ 0) = 0 ∧
          IsBoundedUnder (· ≤ ·) atTop (fun t ↦ dmTotalAgg (U κ t) (V κ t)) ∧
          70 ≤ Filter.limsup (fun t ↦ dmTotalAgg (U κ t) (V κ t)) atTop) ∧
        (∀ {DH κ ν₂ : ℝ}, 0 ≤ DH → 0 < κ → dumKappaC 18 17 DH < κ →
          IsLargestPosRootDumCubic 18 17 DH κ ν₂ →
            dmTotalAgg (U κ 0) (V κ 0) < ν₂) ∧
        ¬ Tendsto (fun κ : ℝ ↦ Filter.limsup (fun t ↦ dmTotalAgg (U κ t) (V κ t)) atTop)
            atTop (nhds 0) := by
  obtain ⟨hcard_le, hcard_gt⟩ := card_18_17_gt_four_sqrt
  obtain ⟨_, _, hDG_pos, hDG_le⟩ := dmFreqDiam_counterH18_G17
  let U : ℝ → ℝ → Fin 2 → Matrix (Fin 18) (Fin 18) ℂ := fun _ ↦ dumPhaseU (Fin 18) 1 0
  let V : ℝ → ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ := fun _ ↦ dumPhaseV (Fin 17) 1 0
  have hsol_all : ∀ κ : ℝ, IsDUMSol counterH18 counterG17 κ (U κ) (V κ) := fun κ ↦
    isDUMSol_dumPhase (n := Fin 18) (m := Fin 17) 1 0 κ
  have hL0 : dmTotalAgg (dumPhaseU (Fin 18) 1 0 0) (dumPhaseV (Fin 17) 1 0 0) = 0 :=
    (continuous_dmTotalAgg_dumPhase_zero (n := Fin 18) (m := Fin 17) 1).2
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun t ↦ dmTotalAgg (dumPhaseU (Fin 18) 1 0 t) (dumPhaseV (Fin 17) 1 0 t)) := by
    refine ⟨2 * Real.sqrt 18 + 2 * Real.sqrt 17 + 70,
      Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩⟩
    have hmem := fun j ↦ mem_unitaryGroup_of_isDUMSol (hsol_all 1) ht j
    have hdU := dmDiam_le_two_sqrt_card (fun j ↦ (hmem j).1)
    have hdV := dmDiam_le_two_sqrt_card (fun j ↦ (hmem j).2)
    have hsU := dmSkew_le_two_card (fun j ↦ (hmem j).1)
    have hsV := dmSkew_le_two_card (fun j ↦ (hmem j).2)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hdU hdV hsU hsV
    dsimp only [U, V] at hdU hdV hsU hsV
    change dmTotalAgg (dumPhaseU (Fin 18) 1 0 t) (dumPhaseV (Fin 17) 1 0 t) ≤
      2 * Real.sqrt 18 + 2 * Real.sqrt 17 + 70
    rw [dmTotalAgg_def]; linarith
  have hfreq : ∃ᶠ t in atTop,
      (70 : ℝ) ≤ dmTotalAgg (dumPhaseU (Fin 18) 1 0 t) (dumPhaseV (Fin 17) 1 0 t) := by
    rw [Filter.frequently_atTop]
    intro T
    let k := Nat.ceil (max 0 T)
    refine ⟨Real.pi + (k : ℝ) * (2 * Real.pi), ?_, dumPhase_zero_ge_seventy_at_odd_pi k⟩
    have hk : T ≤ (k : ℝ) := (le_max_right 0 T).trans (Nat.le_ceil _)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [Real.two_le_pi]
  have hlimsup : 70 ≤ Filter.limsup
      (fun t ↦ dmTotalAgg (dumPhaseU (Fin 18) 1 0 t) (dumPhaseV (Fin 17) 1 0 t)) atTop :=
    Filter.le_limsup_of_frequently_le hfreq hbdd
  refine ⟨counterH18, counterG17, (hsol_all 1).1, (hsol_all 1).2.1,
    hcard_le, hcard_gt, hDG_pos, hDG_le, U, V,
    fun κ ↦ ⟨hsol_all κ, hL0, hbdd, hlimsup⟩,
    fun {_ κ _} _ _ _ hν ↦ by rw [show dmTotalAgg (U κ 0) (V κ 0) = 0 from hL0]; exact hν.1,
    ?_⟩
  intro htend
  have h0 := tendsto_nhds_unique htend
    (tendsto_const_nhds (x := Filter.limsup
      (fun t ↦ dmTotalAgg (dumPhaseU (Fin 18) 1 0 t) (dumPhaseV (Fin 17) 1 0 t)) atTop))
  linarith

/-- Standing-hypothesis non-vacuity witness for `Proposition 4.1`: all hypotheses of `Eq. (4.13)`,
`Eq. (4.18)`, and `Eq. (4.19)` are jointly inhabited on `U(18) × U(17)`. -/
theorem prop4_1_nonvacuous :
    ∃ (H : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ) (G : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ)
      (κ ν₂ : ℝ) (U : ℝ → Fin 2 → Matrix (Fin 18) (Fin 18) ℂ)
      (V : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
      Fintype.card (Fin 17) ≤ Fintype.card (Fin 18) ∧
      4 * Real.sqrt (Fintype.card (Fin 18) : ℝ) < (Fintype.card (Fin 17) : ℝ) ∧
      0 < dmFreqDiam G ∧ dmFreqDiam G ≤ dmFreqDiam H ∧
      0 < dumKappaC 18 17 (dmFreqDiam H) ∧
      dumKappaC 18 17 (dmFreqDiam H) < κ ∧
      IsLargestPosRootDumCubic 18 17 (dmFreqDiam H) κ ν₂ ∧
      IsDUMSol H G κ U V ∧
      dmTotalAgg (U 0) (V 0) < ν₂ := by
  obtain ⟨H, G, _, _, hle, hgt, hDG_pos, hDG_le, U, V, hUV, _, _⟩ := prop4_1_disproof
  have hgt' : 4 * Real.sqrt (18 : ℝ) < (17 : ℝ) := by simpa [Fintype.card_fin] using hgt
  have hDH_pos : 0 < dmFreqDiam H := hDG_pos.trans_le hDG_le
  have hg_pos : 0 < dumCubicG 18 17 (dumCritS 18 17) := (dumCritS_pos_and_dumCubicG_pos hgt').2.1
  have hκc_pos : 0 < dumKappaC 18 17 (dmFreqDiam H) := by
    rw [dumKappaC_def]; positivity
  let κ := dumKappaC 18 17 (dmFreqDiam H) + 1
  have hκ_gt : dumKappaC 18 17 (dmFreqDiam H) < κ := by dsimp [κ]; linarith
  obtain ⟨ν₂, hν₂, _⟩ := existsUnique_largestPosRoot_dumCubic hgt' hDH_pos.le
    (hκc_pos.trans hκ_gt) hκ_gt
  refine ⟨H, G, κ, ν₂, U κ, V κ, hle, hgt, hDG_pos, hDG_le, hκc_pos, hκ_gt, hν₂,
    (hUV κ).1, ?_⟩
  rw [(hUV κ).2.1]
  exact hν₂.1

/-- Disproof of `Theorem 4.2(1)` (`main.tex:963–973`, `arXiv:2103.17029v1`): on `N = 2`,
`n = Fin 18`, `m = Fin 17` (`18 ≥ 17 > 4 √18`), for `(H, G)` with `0 < D_F(G) ≤ D_F(H)` and for
every `DH ≥ 0`, every threshold `κ_p > dumKappaC 18 17 DH`, every coupling `κ > κ_p`, and the root
`ν₂` of `Eq. (4.19)`, there exist two solutions `(U, V)` and `(Ũ, Ṽ)` of `Eq. (4.1)` with
`max(L(0), L̃(0)) < ν₂` whose relative functional `F(t)` stays bounded below by a positive constant
for all `t ≥ 0` (`F(t) ↛ 0`). -/
theorem theorem4_2_part1_disproof :
    ∃ (H : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ) (G : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
      Fintype.card (Fin 17) ≤ Fintype.card (Fin 18) ∧
      4 * Real.sqrt (Fintype.card (Fin 18) : ℝ) < (Fintype.card (Fin 17) : ℝ) ∧
      0 < dmFreqDiam G ∧ dmFreqDiam G ≤ dmFreqDiam H ∧
      ∀ {DH κp κ ν₂ : ℝ}, 0 ≤ DH → dumKappaC 18 17 DH < κp → κp < κ → 0 < κ →
        IsLargestPosRootDumCubic 18 17 DH κ ν₂ →
        ∃ (U Utilde : ℝ → Fin 2 → Matrix (Fin 18) (Fin 18) ℂ)
          (V Vtilde : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
          IsDUMSol H G κ U V ∧ IsDUMSol H G κ Utilde Vtilde ∧
          U 0 ≠ Utilde 0 ∧
          max (dmTotalAgg (U 0) (V 0)) (dmTotalAgg (Utilde 0) (Vtilde 0)) < ν₂ ∧
          ¬ Tendsto (fun t ↦ dmRelAgg (U t) (Utilde t) (V t) (Vtilde t)) atTop (nhds 0) := by
  obtain ⟨hcard_le, hcard_gt⟩ := card_18_17_gt_four_sqrt
  obtain ⟨_, _, hDG_pos, hDG_le⟩ := dmFreqDiam_counterH18_G17
  refine ⟨counterH18, counterG17, hcard_le, hcard_gt, hDG_pos, hDG_le,
    fun {_ _ _ ν₂} _ _ _ _ hν₂ ↦ ?_⟩
  obtain ⟨θ, _, _, hne, hlt_ν⟩ := exists_small_phase (n := Fin 18) (m := Fin 17) 1 hν₂.1
  let U := dumPhaseU (Fin 18) 1 0
  let V := dumPhaseV (Fin 17) 1 0
  let Utilde := dumPhaseU (Fin 18) 1 θ
  let Vtilde := dumPhaseV (Fin 17) 1 θ
  have hUne : U 0 ≠ Utilde 0 := by
    intro heq
    have h00 := congrFun (congrFun (congrFun heq.symm 1) 0) 0
    simp only [U, Utilde, dumPhaseU, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_zero, sub_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h00
    exact hne h00
  have hL0 : dmTotalAgg (U 0) (V 0) = 0 :=
    (continuous_dmTotalAgg_dumPhase_zero (n := Fin 18) (m := Fin 17) 1).2
  have hmax : max (dmTotalAgg (U 0) (V 0)) (dmTotalAgg (Utilde 0) (Vtilde 0)) < ν₂ :=
    max_lt (hL0.trans_lt hν₂.1) hlt_ν
  let c0 : ℝ := 18 * ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖
  have hc0_pos : 0 < c0 := by
    dsimp [c0]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hF_ge : ∀ t : ℝ, c0 ≤ dmRelAgg (U t) (Utilde t) (V t) (Vtilde t) := fun t ↦ by
    have hinner0 : ⟪U t 0, U t 1⟫_ℂ =
        (18 : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
      simp only [U, dumPhaseU, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_one, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, zero_sub, one_mul, Nat.cast_ofNat]
      ring
    have hinnerθ : ⟪Utilde t 0, Utilde t 1⟫_ℂ =
        (18 : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) := by
      have hadd : ((θ - 1 * t : ℝ) : ℂ) * Complex.I =
          ((-t : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by push_cast; ring
      simp only [Utilde, dumPhaseU, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, hadd, Complex.exp_add, Nat.cast_ofNat]
      ring
    have hnorm_diff : ‖⟪U t 0, U t 1⟫_ℂ - ⟪Utilde t 0, Utilde t 1⟫_ℂ‖ = c0 := by
      rw [hinner0, hinnerθ]
      have hfac : (18 : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) -
          (18 : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((θ : ℂ) * Complex.I) =
          (18 : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) *
            (1 - Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsU_ge : c0 ≤ dmSkewDiff (U t) (Utilde t) := by
      rw [← hnorm_diff, dmSkewDiff_def]
      exact Finset.le_sup'
        (fun q : Fin 2 × Fin 2 ↦ ‖⟪U t q.1, U t q.2⟫_ℂ - ⟪Utilde t q.1, Utilde t q.2⟫_ℂ‖)
        (Finset.mem_univ (0, 1))
    have hdU : 0 ≤ dmDiff (U t) (Utilde t) := by
      rw [dmDiff_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
    have hdV : 0 ≤ dmDiff (V t) (Vtilde t) := by
      rw [dmDiff_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
    have hsV : 0 ≤ dmSkewDiff (V t) (Vtilde t) := by
      rw [dmSkewDiff_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 2), 0)) (norm_nonneg _)
    rw [dmRelAgg_def]; linarith
  refine ⟨U, Utilde, V, Vtilde, isDUMSol_dumPhase 1 0 _, isDUMSol_dumPhase 1 θ _, hUne, hmax, ?_⟩
  intro htend
  have hle0 := ge_of_tendsto' htend hF_ge
  linarith

/-- Disproof of `Theorem 4.2(3)` (`main.tex:978–982`, `arXiv:2103.17029v1`): under all
standing and local hypotheses on `U(18) × U(17)`, there exist two solutions `(U, V)` and
`(Ũ, Ṽ)` with `max(L(0), L̃(0)) < ν₂` such that no index-independent matrix `Xinf` satisfies
`lim_{t → ∞} U_i(t)ᴴ Ũ_i(t) = Xinf` for all `i`. -/
theorem theorem4_2_part3_disproof :
    ∃ (H : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ) (G : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
      Fintype.card (Fin 17) ≤ Fintype.card (Fin 18) ∧
      4 * Real.sqrt (Fintype.card (Fin 18) : ℝ) < (Fintype.card (Fin 17) : ℝ) ∧
      0 < dmFreqDiam G ∧ dmFreqDiam G ≤ dmFreqDiam H ∧
      ∀ {DH κp κ ν₂ : ℝ}, 0 ≤ DH → dumKappaC 18 17 DH < κp → κp < κ → 0 < κ →
        IsLargestPosRootDumCubic 18 17 DH κ ν₂ →
        ∃ (U Utilde : ℝ → Fin 2 → Matrix (Fin 18) (Fin 18) ℂ)
          (V Vtilde : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
          IsDUMSol H G κ U V ∧ IsDUMSol H G κ Utilde Vtilde ∧
          max (dmTotalAgg (U 0) (V 0)) (dmTotalAgg (Utilde 0) (Vtilde 0)) < ν₂ ∧
          ¬ ∃ Xinf : Matrix (Fin 18) (Fin 18) ℂ,
              ∀ i : Fin 2, Tendsto (fun t ↦ (U t i)ᴴ * Utilde t i) atTop (nhds Xinf) := by
  obtain ⟨hcard_le, hcard_gt⟩ := card_18_17_gt_four_sqrt
  obtain ⟨_, _, hDG_pos, hDG_le⟩ := dmFreqDiam_counterH18_G17
  refine ⟨counterH18, counterG17, hcard_le, hcard_gt, hDG_pos, hDG_le,
    fun {_ _ _ ν₂} _ _ _ _ hν₂ ↦ ?_⟩
  obtain ⟨θ, _, _, hne, hlt_ν⟩ := exists_small_phase (n := Fin 18) (m := Fin 17) 1 hν₂.1
  let U := dumPhaseU (Fin 18) 1 0
  let V := dumPhaseV (Fin 17) 1 0
  let Utilde := dumPhaseU (Fin 18) 1 θ
  let Vtilde := dumPhaseV (Fin 17) 1 θ
  have hL0 : dmTotalAgg (U 0) (V 0) = 0 :=
    (continuous_dmTotalAgg_dumPhase_zero (n := Fin 18) (m := Fin 17) 1).2
  have hmax : max (dmTotalAgg (U 0) (V 0)) (dmTotalAgg (Utilde 0) (Vtilde 0)) < ν₂ :=
    max_lt (hL0.trans_lt hν₂.1) hlt_ν
  refine ⟨U, Utilde, V, Vtilde, isDUMSol_dumPhase 1 0 _, isDUMSol_dumPhase 1 θ _, hmax, ?_⟩
  rintro ⟨Xinf, hX⟩
  have h0_fn : (fun t ↦ (U t 0)ᴴ * Utilde t 0) = fun _ ↦ (1 : Matrix (Fin 18) (Fin 18) ℂ) := by
    ext t a b; simp [U, Utilde, dumPhaseU]
  have h1_fn : (fun t ↦ (U t 1)ᴴ * Utilde t 1) =
      fun _ ↦ Complex.exp ((θ : ℂ) * Complex.I) • (1 : Matrix (Fin 18) (Fin 18) ℂ) := by
    ext t
    simp only [U, Utilde, dumPhaseU, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_exp_phase, neg_neg, zero_sub, one_mul]
    rw [← Complex.exp_add]
    have hadd : ((θ - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
      push_cast; ring
    rw [hadd]
  have hX0 := hX 0; rw [h0_fn] at hX0
  have hX1 := hX 1; rw [h1_fn] at hX1
  have heq := (tendsto_nhds_unique hX1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique hX0 tendsto_const_nhds)
  have h00 := congrFun (congrFun heq 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact hne h00

/-- Disproof of `Theorem 4.2(4)` (`main.tex:984–991`, `arXiv:2103.17029v1`): under all
standing and local hypotheses on `U(18) × U(17)`, there exists a solution `(U, V)` with
`L(0) = 0 < ν₂` such that `U_1(t) U_0(t)ᴴ = e^{-i t} • 1` fails to converge as `t → ∞`
(`¬ TendsToPhaseLockedState U V`). -/
theorem theorem4_2_part4_disproof :
    ∃ (H : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ) (G : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
      Fintype.card (Fin 17) ≤ Fintype.card (Fin 18) ∧
      4 * Real.sqrt (Fintype.card (Fin 18) : ℝ) < (Fintype.card (Fin 17) : ℝ) ∧
      0 < dmFreqDiam G ∧ dmFreqDiam G ≤ dmFreqDiam H ∧
      ∀ {DH κp κ ν₂ : ℝ}, 0 ≤ DH → dumKappaC 18 17 DH < κp → κp < κ → 0 < κ →
        IsLargestPosRootDumCubic 18 17 DH κ ν₂ →
        ∃ (U : ℝ → Fin 2 → Matrix (Fin 18) (Fin 18) ℂ)
          (V : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
          IsDUMSol H G κ U V ∧
          dmTotalAgg (U 0) (V 0) < ν₂ ∧
          ¬ TendsToPhaseLockedState U V := by
  obtain ⟨hcard_le, hcard_gt⟩ := card_18_17_gt_four_sqrt
  obtain ⟨_, _, hDG_pos, hDG_le⟩ := dmFreqDiam_counterH18_G17
  refine ⟨counterH18, counterG17, hcard_le, hcard_gt, hDG_pos, hDG_le,
    fun {_ _ _ ν₂} _ _ _ _ hν₂ ↦ ?_⟩
  let U := dumPhaseU (Fin 18) 1 0
  let V := dumPhaseV (Fin 17) 1 0
  have hL0 : dmTotalAgg (U 0) (V 0) = 0 :=
    (continuous_dmTotalAgg_dumPhase_zero (n := Fin 18) (m := Fin 17) 1).2
  refine ⟨U, V, isDUMSol_dumPhase 1 0 _, hL0.trans_lt hν₂.1, ?_⟩
  rw [tendsToPhaseLockedState_iff]
  intro hpl
  obtain ⟨Uinf, hUinf⟩ := (hpl 1 0).1
  let tEven : ℕ → ℝ := fun k ↦ (k : ℝ) * (2 * Real.pi)
  let tOdd : ℕ → ℝ := fun k ↦ Real.pi + (k : ℝ) * (2 * Real.pi)
  have htEven : Tendsto tEven atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have htOdd : Tendsto tOdd atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have heven_eq : (fun k : ℕ ↦ U (tEven k) 1 * (U (tEven k) 0)ᴴ) =
      fun _ ↦ (1 : Matrix (Fin 18) (Fin 18) ℂ) := by
    ext k a b
    simp only [U, dumPhaseU, tEven, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.conjTranspose_one, Matrix.mul_one, zero_sub, one_mul]
    have hexp : Complex.exp (((-((k : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      have hc : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by simp
      have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
        have h0 := Real.sin_add_nat_mul_two_pi 0 k
        rwa [zero_add, Real.sin_zero] at h0
      rw [hc, hs]; simp
    rw [hexp, one_smul]
  have hodd_eq : (fun k : ℕ ↦ U (tOdd k) 1 * (U (tOdd k) 0)ᴴ) =
      fun _ ↦ -(1 : Matrix (Fin 18) (Fin 18) ℂ) := by
    ext k a b
    simp only [U, dumPhaseU, tOdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.conjTranspose_one, Matrix.mul_one, zero_sub, one_mul]
    rw [(exp_odd_pi_mul_I k).1, neg_one_smul]
  have h1 : Tendsto (fun k ↦ U (tEven k) 1 * (U (tEven k) 0)ᴴ) atTop (nhds Uinf) :=
    hUinf.comp htEven
  rw [heven_eq] at h1
  have h2 : Tendsto (fun k ↦ U (tOdd k) 1 * (U (tOdd k) 0)ᴴ) atTop (nhds Uinf) :=
    hUinf.comp htOdd
  rw [hodd_eq] at h2
  have heq := (tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h2 tendsto_const_nhds)
  have h00 := congrFun (congrFun heq 0) 0
  norm_num at h00

/-- Standing-hypothesis non-vacuity witness for `Theorem 4.2`: all hypotheses of `Theorem 4.2`
(`n ≥ m > 4 √n`, `0 < D_F(G) ≤ D_F(H)`, `κ > κ_p > κ_c`, `max(L^0, L̃^0) ≤ ν₂`, with `(U, V) ≠
(Ũ, Ṽ)`) are jointly inhabited on `U(18) × U(17)`. -/
theorem theorem4_2_nonvacuous :
    ∃ (H : Fin 2 → Matrix (Fin 18) (Fin 18) ℂ) (G : Fin 2 → Matrix (Fin 17) (Fin 17) ℂ)
      (κp κ ν₂ : ℝ) (U Utilde : ℝ → Fin 2 → Matrix (Fin 18) (Fin 18) ℂ)
      (V Vtilde : ℝ → Fin 2 → Matrix (Fin 17) (Fin 17) ℂ),
      Fintype.card (Fin 17) ≤ Fintype.card (Fin 18) ∧
      4 * Real.sqrt (Fintype.card (Fin 18) : ℝ) < (Fintype.card (Fin 17) : ℝ) ∧
      0 < dmFreqDiam G ∧ dmFreqDiam G ≤ dmFreqDiam H ∧
      dumKappaC 18 17 (dmFreqDiam H) < κp ∧ κp < κ ∧ 0 < κ ∧
      IsLargestPosRootDumCubic 18 17 (dmFreqDiam H) κ ν₂ ∧
      IsDUMSol H G κ U V ∧ IsDUMSol H G κ Utilde Vtilde ∧
      U 0 ≠ Utilde 0 ∧
      max (dmTotalAgg (U 0) (V 0)) (dmTotalAgg (Utilde 0) (Vtilde 0)) ≤ ν₂ := by
  obtain ⟨H, G, hle, hgt, hDG_pos, hDG_le, hcex⟩ := theorem4_2_part1_disproof
  have hgt' : 4 * Real.sqrt (18 : ℝ) < (17 : ℝ) := by simpa [Fintype.card_fin] using hgt
  have hDH_pos : 0 < dmFreqDiam H := hDG_pos.trans_le hDG_le
  have hg_pos : 0 < dumCubicG 18 17 (dumCritS 18 17) := (dumCritS_pos_and_dumCubicG_pos hgt').2.1
  have hκc_pos : 0 < dumKappaC 18 17 (dmFreqDiam H) := by rw [dumKappaC_def]; positivity
  let κp := dumKappaC 18 17 (dmFreqDiam H) + 1
  let κ := κp + 1
  have hκp_gt : dumKappaC 18 17 (dmFreqDiam H) < κp := by dsimp [κp]; linarith
  have hκ_gt_p : κp < κ := by dsimp [κ]; linarith
  have hκ_pos : 0 < κ := hκc_pos.trans (hκp_gt.trans hκ_gt_p)
  have hκ_gt_c : dumKappaC 18 17 (dmFreqDiam H) < κ := hκp_gt.trans hκ_gt_p
  obtain ⟨ν₂, hν₂, _⟩ := existsUnique_largestPosRoot_dumCubic hgt' hDH_pos.le hκ_pos hκ_gt_c
  obtain ⟨U, Utilde, V, Vtilde, hUV, hUVt, hUne, hmax_lt, _⟩ :=
    hcex hDH_pos.le hκp_gt hκ_gt_p hκ_pos hν₂
  exact ⟨H, G, κp, κ, ν₂, U, Utilde, V, Vtilde, hle, hgt, hDG_pos, hDG_le,
    hκp_gt, hκ_gt_p, hκ_pos, hν₂, hUV, hUVt, hUne, hmax_lt.le⟩

end Disproofs

end Papers.arxiv_2103_17029
