module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Levin, "Climbing LP Algorithms",
   arXiv:2101.00101 (v2), https://arxiv.org/abs/2101.00101, DOI:
   https://doi.org/10.1145/3406325.3457137. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00101.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-One Update Algebra and Gain Factor Bound for Levin's Dual Matrix Algorithm

This module formalizes the rank-one transition algebra and single-step volume-gain lower bound of
Leonid A. Levin's Dual Matrix Algorithm (DMA):

- Factorization $C' = \sigma C$ for the updated dual matrix $C' = B' A$ with
  $\sigma = \mathbf{I} + \frac{1}{t d_j} \overline{e}_j (a_i V)$.
- Determinant identity $\det \sigma = 1 + \frac{1}{s^2 - 1} = \frac{s^2}{s^2 - 1}$ and
  invertibility of $\sigma$ and $C'$ when $|s| > 1$.
- Sherman–Morrison rank-one inverse update $V' = V - \frac{v_j a_i V}{(a_i \cdot v_j) s^2}$ and
  transition relations $V = V' \sigma$ and $d = d' \sigma$.
- Coordinate weight ratios $\delta_j = \frac{s^2 - 1}{s^2} = 1 - \frac{1}{s^2} = (\det \sigma)^{-1}$
  and $\delta_k = 1 - \frac{a_i \cdot v_k}{s^2 (a_i \cdot v_j)}$.
- Pivot monotonicity $\delta_k \ge \delta_j > 0$, row-sum lower bound
  $\sum_k \delta_k = n - \frac{a_i \cdot \mathbf{v}}{s^2 (a_i \cdot v_j)} \ge n$, and the
  closed-form gain factor bound
  $\lambda = \prod_{k \ne j} \delta_k \ge (1 - 1/s^2)^{n - 1} (1 + n / (s^2 - 1))$.

## Main declarations

- `Papers.«arxiv-2101.00101».dualMatrix_step_eq_rankOneFactor_mul`: $C' = \sigma C$.
- `Papers.«arxiv-2101.00101».det_rankOneFactor`,
  `Papers.«arxiv-2101.00101».det_rankOneFactor_eq_div`: $\det \sigma = 1 + 1/(s^2 - 1)$.
- `Papers.«arxiv-2101.00101».isUnit_rankOneFactor`,
  `Papers.«arxiv-2101.00101».isUnit_dualMatrix_step`: invertibility of $\sigma$ and $C'$.
- `Papers.«arxiv-2101.00101».invDualMatrix_mul_rankOneFactor`,
  `Papers.«arxiv-2101.00101».dualWeights_step_mul_rankOneFactor`:
  $V = V' \sigma$ and $d = d' \sigma$.
- `Papers.«arxiv-2101.00101».invDualMatrix_step_shermanMorrison`:
  $V' = V - \frac{v_j a_i V}{(a_i \cdot v_j) s^2}$.
- `Papers.«arxiv-2101.00101».weightRatio_pivot_eq`,
  `Papers.«arxiv-2101.00101».weightRatio_eq`: exact formulas for $\delta_j$ and $\delta_k$.
- `Papers.«arxiv-2101.00101».weightRatio_ge_pivot`,
  `Papers.«arxiv-2101.00101».weightRatio_pos`,
  `Papers.«arxiv-2101.00101».sum_weightRatio_eq`,
  `Papers.«arxiv-2101.00101».sum_weightRatio_ge`: pivot inequalities and sum bound.
- `Papers.«arxiv-2101.00101».gainFactor_eq_prod_ne`,
  `Papers.«arxiv-2101.00101».gainFactor_ge_closed_form`:
  $\lambda = \prod_{k \ne j} \delta_k \ge (1 - 1/s^2)^{n - 1}(1 + n / (s^2 - 1))$.

## Source correspondence

- `main.tex`, Section 2 (`Main Algorithm and Analysis`,
  lines 136–153) and Section 3 (`Some Improvements`, paragraph `Inverting matrices`,
  lines 162–165).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Private Algebraic Helpers -/

private lemma dualMatrix_mul_invDualMatrix {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A)) :
    dualMatrix B A * invDualMatrix B A = 1 := by
  rw [invDualMatrix_def]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)

private lemma invDualMatrix_mul_dualMatrix {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A)) :
    invDualMatrix B A * dualMatrix B A = 1 := by
  rw [invDualMatrix_def]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)

private lemma row_vecMul_invDualMatrix_dotProduct_single {m n : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} (i : Fin m) {k : Fin n}
    (hdk : dualWeights B A k ≠ 0) :
    (A i ᵥ* invDualMatrix B A) ⬝ᵥ Pi.single k (1 : ℝ) =
      dualWeights B A k * (A i ⬝ᵥ simplexVertex B A k) := by
  have hsingle : (A i ᵥ* invDualMatrix B A) ⬝ᵥ Pi.single k (1 : ℝ) =
      (A i ᵥ* invDualMatrix B A) k := by
    rw [dotProduct_single, mul_one]
  rw [hsingle, simplexVertex_def, dotProduct_smul, smul_eq_mul]
  have hdot : A i ⬝ᵥ (invDualMatrix B A).col k = (A i ᵥ* invDualMatrix B A) k := by
    simp [Matrix.vecMul, dotProduct, Matrix.col_apply]
  rw [hdot, ← mul_assoc, mul_inv_cancel₀ hdk, one_mul]

private lemma rankOne_scalar_mul_dot {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n} {s : ℝ}
    (hdj : dualWeights B A j ≠ 0) (hs : s ^ 2 - 1 ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    (stepScale B A i j s * dualWeights B A j)⁻¹ *
      ((A i ᵥ* invDualMatrix B A) ⬝ᵥ Pi.single j (1 : ℝ)) = (s ^ 2 - 1)⁻¹ := by
  rw [row_vecMul_invDualMatrix_dotProduct_single i hdj, stepScale_def]
  field_simp [hdj, hs, hav]

private lemma one_add_rankOne_scalar_mul_dot {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n} {s : ℝ}
    (hdj : dualWeights B A j ≠ 0) (hs : s ^ 2 - 1 ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    1 + (stepScale B A i j s * dualWeights B A j)⁻¹ *
      ((A i ᵥ* invDualMatrix B A) ⬝ᵥ Pi.single j (1 : ℝ)) = s ^ 2 / (s ^ 2 - 1) := by
  rw [rankOne_scalar_mul_dot hdj hs hav]
  field_simp [hs]
  ring

private lemma one_lt_sq_of_one_lt_abs {s : ℝ} (hs : 1 < |s|) : 1 < s ^ 2 := by
  have h1 : (1 : ℝ) ^ 2 < |s| ^ 2 := by nlinarith [abs_nonneg s]
  simpa [sq_abs] using h1

private lemma prod_ge_min_pow_sum {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) {f : ι → ℝ} (hf : ∀ k ∈ S, δ₀ ≤ f k) :
    δ₀ ^ (S.card - 1) * (δ₀ + ∑ k ∈ S, (f k - δ₀)) ≤ ∏ k ∈ S, f k := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp
  | cons a T ha hT ih =>
    have hfT : ∀ k ∈ T, δ₀ ≤ f k := fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)
    have hfa : δ₀ ≤ f a := hf a (Finset.mem_cons_self a T)
    have hfa_nonneg : 0 ≤ f a := le_trans hδ₀ hfa
    have hsum_nonneg : 0 ≤ ∑ k ∈ T, (f k - δ₀) :=
      Finset.sum_nonneg fun k hk ↦ sub_nonneg.mpr (hfT k hk)
    set Y : ℝ := δ₀ + ∑ k ∈ T, (f k - δ₀)
    have hY : δ₀ ≤ Y := by linarith
    have hpow_nonneg : 0 ≤ δ₀ ^ (T.card - 1) := pow_nonneg hδ₀ _
    have h1 : δ₀ ^ (T.card - 1) * (f a * Y) ≤ f a * ∏ k ∈ T, f k := by
      have hmul := mul_le_mul_of_nonneg_left (ih hfT) hfa_nonneg
      linarith [show f a * (δ₀ ^ (T.card - 1) * Y) = δ₀ ^ (T.card - 1) * (f a * Y) by ring]
    have h2 : δ₀ * (f a + Y - δ₀) ≤ f a * Y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hfa) (sub_nonneg.mpr hY)]
    have hcard_pos : 1 ≤ T.card := Finset.one_le_card.mpr hT
    have hpow_succ : δ₀ ^ (T.card - 1) * δ₀ = δ₀ ^ ((Finset.cons a T ha).card - 1) := by
      rw [Finset.card_cons, Nat.add_sub_cancel, ← pow_succ]
      congr 1
      omega
    rw [Finset.prod_cons, Finset.sum_cons]
    calc
      δ₀ ^ ((Finset.cons a T ha).card - 1) * (δ₀ + (f a - δ₀ + ∑ k ∈ T, (f k - δ₀)))
          = (δ₀ ^ (T.card - 1) * δ₀) * (f a + Y - δ₀) := by
              rw [hpow_succ]
              ring
      _ = δ₀ ^ (T.card - 1) * (δ₀ * (f a + Y - δ₀)) := by ring
      _ ≤ δ₀ ^ (T.card - 1) * (f a * Y) := mul_le_mul_of_nonneg_left h2 hpow_nonneg
      _ ≤ f a * ∏ k ∈ T, f k := h1

/-! ### Rank-One Factorization and Determinant of $\sigma$ -/

/-- When $C = B A$ is invertible, the updated dual matrix $C' = B' A$ factors as
$C' = \sigma C$. -/
theorem dualMatrix_step_eq_rankOneFactor_mul {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (i : Fin m) (j : Fin n) (s : ℝ) :
    dualMatrix (stepMatrix B A i j s) A = rankOneFactor B A i j s * dualMatrix B A := by
  have hVC : invDualMatrix B A * (B * A) = 1 := by
    have h := invDualMatrix_mul_dualMatrix hC
    rw [dualMatrix_def] at h
    exact h
  have hmat : Matrix.single j i (1 : ℝ) * A =
      Matrix.vecMulVec (Pi.single j (1 : ℝ)) (A i ᵥ* invDualMatrix B A) * (B * A) := by
    ext r q
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.vecMulVec_apply]
    rw [Finset.sum_eq_single i]
    · have hrow : (A i ᵥ* invDualMatrix B A ᵥ* (B * A)) q = A i q := by
        rw [Matrix.vecMul_vecMul, hVC, Matrix.vecMul_one]
      have hsum : ∑ p : Fin n, ((Pi.single j (1 : ℝ) : Fin n → ℝ) r *
          (A i ᵥ* invDualMatrix B A) p) * ∑ l : Fin m, B p l * A l q =
          (Pi.single j (1 : ℝ) : Fin n → ℝ) r * (A i ᵥ* invDualMatrix B A ᵥ* (B * A)) q := by
        simp_rw [← Matrix.mul_apply, mul_assoc]
        rw [← Finset.mul_sum]
        rfl
      rw [hsum, hrow]
      simp only [Pi.single_apply]
      by_cases hrj : r = j
      · simp [hrj]
      · simp [hrj, Ne.symm hrj]
    · intro p _ hpi
      simp [Ne.symm hpi]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [dualMatrix_def, stepMatrix_def, rankOneFactor_def, dualMatrix_def,
    Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, hmat]

private theorem det_one_add_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun r _ ↦ u r
  let V : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ c ↦ v c
  have hmul : Matrix.vecMulVec u v = U * V := by
    ext r c
    simp [U, V, Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hmul, Matrix.det_one_add_mul_comm]
  simp [U, V, Matrix.mul_apply, dotProduct]

private theorem inv_one_add_smul_vecMulVec {n : ℕ} (c : ℝ) (u v : Fin n → ℝ)
    (hd : 1 + c * (v ⬝ᵥ u) ≠ 0) :
    (1 + c • Matrix.vecMulVec u v)⁻¹ =
      1 - (c / (1 + c * (v ⬝ᵥ u))) • Matrix.vecMulVec u v := by
  apply Matrix.inv_eq_right_inv
  have hvv : Matrix.vecMulVec u v * Matrix.vecMulVec u v =
      (v ⬝ᵥ u) • Matrix.vecMulVec u v := by
    ext r q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, hvv, smul_smul, smul_smul]
  have hcoeff : c - c / (1 + c * (v ⬝ᵥ u)) -
      c * (c / (1 + c * (v ⬝ᵥ u)) * (v ⬝ᵥ u)) = 0 := by
    field_simp [hd]
    ring
  ext r q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h0 := congrArg (· * Matrix.vecMulVec u v r q) hcoeff
  linarith

/-- Determinant identity $\det(\sigma) = 1 + \frac{1}{s^2 - 1}$ for the rank-one transition
factor $\sigma$. -/
theorem det_rankOneFactor {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n} {s : ℝ}
    (hdj : dualWeights B A j ≠ 0) (hs : s ^ 2 - 1 ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    (rankOneFactor B A i j s).det = 1 + 1 / (s ^ 2 - 1) := by
  rw [rankOneFactor_def]
  have hsmul : (stepScale B A i j s * dualWeights B A j)⁻¹ •
      Matrix.vecMulVec (Pi.single j (1 : ℝ)) (A i ᵥ* invDualMatrix B A) =
      Matrix.vecMulVec ((stepScale B A i j s * dualWeights B A j)⁻¹ • Pi.single j (1 : ℝ))
        (A i ᵥ* invDualMatrix B A) := by
    ext r q
    simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hsmul, det_one_add_vecMulVec]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [rankOne_scalar_mul_dot hdj hs hav, one_div]

/-- Rational form $\det(\sigma) = \frac{s^2}{s^2 - 1}$ of the rank-one transition determinant. -/
theorem det_rankOneFactor_eq_div {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n} {s : ℝ}
    (hdj : dualWeights B A j ≠ 0) (hs : s ^ 2 - 1 ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    (rankOneFactor B A i j s).det = s ^ 2 / (s ^ 2 - 1) := by
  rw [det_rankOneFactor hdj hs hav]
  field_simp [hs]
  ring

/-- For $|s| > 1$, the determinant $\det(\sigma)$ is strictly positive. -/
theorem det_rankOneFactor_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    0 < (rankOneFactor B A i j s).det := by
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs hs
  rw [det_rankOneFactor_eq_div hdj (by linarith) hav]
  exact div_pos (by linarith) (by linarith)

/-- For $|s| > 1$, the rank-one transition factor $\sigma$ is invertible. -/
theorem isUnit_rankOneFactor {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    IsUnit (rankOneFactor B A i j s) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.mk0 _ (ne_of_gt (det_rankOneFactor_pos hs hdj hav)))

/-- When $C = B A$ is invertible and $|s| > 1$, the updated dual matrix $C' = B' A$ is
invertible. -/
theorem isUnit_dualMatrix_step {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    IsUnit (dualMatrix (stepMatrix B A i j s) A) := by
  rw [dualMatrix_step_eq_rankOneFactor_mul hC]
  exact (isUnit_rankOneFactor hs hdj hav).mul hC

/-! ### Transition Relations and Sherman–Morrison Inverse Update -/

/-- Matrix transition relation $V = V' \sigma$ between the inverse dual matrices before and
after a rank-one update. -/
theorem invDualMatrix_mul_rankOneFactor {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    invDualMatrix B A = invDualMatrix (stepMatrix B A i j s) A * rankOneFactor B A i j s := by
  have hC' : IsUnit (dualMatrix (stepMatrix B A i j s) A) :=
    isUnit_dualMatrix_step hC hs hdj hav
  calc
    invDualMatrix B A
        = 1 * invDualMatrix B A := (Matrix.one_mul _).symm
    _ = (invDualMatrix (stepMatrix B A i j s) A * dualMatrix (stepMatrix B A i j s) A) *
          invDualMatrix B A := by rw [invDualMatrix_mul_dualMatrix hC']
    _ = invDualMatrix (stepMatrix B A i j s) A *
          (rankOneFactor B A i j s * (dualMatrix B A * invDualMatrix B A)) := by
            rw [dualMatrix_step_eq_rankOneFactor_mul hC, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = invDualMatrix (stepMatrix B A i j s) A * rankOneFactor B A i j s := by
            rw [dualMatrix_mul_invDualMatrix hC, Matrix.mul_one]

/-- Row-weight transition relation $d = d' \sigma$ between the dual weight vectors before and
after a rank-one update. -/
theorem dualWeights_step_mul_rankOneFactor {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    dualWeights B A = dualWeights (stepMatrix B A i j s) A ᵥ* rankOneFactor B A i j s := by
  rw [dualWeights_def, invDualMatrix_mul_rankOneFactor hC hs hdj hav, ← Matrix.vecMul_vecMul,
    ← dualWeights_def]

/-- Sherman–Morrison rank-one update formula $V' = V - \frac{v_j a_i V}{(a_i \cdot v_j) s^2}$ for
the inverse dual matrix $V' = (C')^{-1}$. -/
theorem invDualMatrix_step_shermanMorrison {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    invDualMatrix (stepMatrix B A i j s) A =
      invDualMatrix B A -
        ((A i ⬝ᵥ simplexVertex B A j) * s ^ 2)⁻¹ •
          Matrix.vecMulVec (simplexVertex B A j) (A i ᵥ* invDualMatrix B A) := by
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs hs
  have hs_ne : s ^ 2 - 1 ≠ 0 := by linarith
  have hs_sq_ne : s ^ 2 ≠ 0 := by linarith
  have hden : 1 + (stepScale B A i j s * dualWeights B A j)⁻¹ *
      ((A i ᵥ* invDualMatrix B A) ⬝ᵥ Pi.single j (1 : ℝ)) ≠ 0 := by
    rw [one_add_rankOne_scalar_mul_dot hdj hs_ne hav]
    exact div_ne_zero hs_sq_ne hs_ne
  have hσ_inv : (rankOneFactor B A i j s)⁻¹ =
      1 - ((stepScale B A i j s * dualWeights B A j)⁻¹ / (s ^ 2 / (s ^ 2 - 1))) •
        Matrix.vecMulVec (Pi.single j (1 : ℝ)) (A i ᵥ* invDualMatrix B A) := by
    rw [rankOneFactor_def, inv_one_add_smul_vecMulVec _ _ _ hden,
      one_add_rankOne_scalar_mul_dot hdj hs_ne hav]
  have hσσ : rankOneFactor B A i j s * (rankOneFactor B A i j s)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rankOneFactor hs hdj hav))
  have hV'_eq : invDualMatrix (stepMatrix B A i j s) A =
      invDualMatrix B A * (rankOneFactor B A i j s)⁻¹ := by
    calc
      invDualMatrix (stepMatrix B A i j s) A
          = invDualMatrix (stepMatrix B A i j s) A * 1 := (Matrix.mul_one _).symm
      _ = invDualMatrix (stepMatrix B A i j s) A *
            (rankOneFactor B A i j s * (rankOneFactor B A i j s)⁻¹) := by rw [hσσ]
      _ = (invDualMatrix (stepMatrix B A i j s) A * rankOneFactor B A i j s) *
            (rankOneFactor B A i j s)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = invDualMatrix B A * (rankOneFactor B A i j s)⁻¹ := by
            rw [← invDualMatrix_mul_rankOneFactor hC hs hdj hav]
  rw [hV'_eq, hσ_inv, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  congr 1
  ext r q
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.single_apply, simplexVertex_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, stepScale_def]
    field_simp [hdj, hs_ne, hs_sq_ne, hav]
  · intro p _ hpj
    simp [hpj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-! ### Weight Ratios $\delta_k$ and Pivot Inequalities -/

private lemma dualWeights_eq_dualWeights_step_add {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) {k : Fin n} (hdk : dualWeights B A k ≠ 0) :
    dualWeights B A k =
      dualWeights (stepMatrix B A i j s) A k +
        (stepScale B A i j s * dualWeights B A j)⁻¹ *
          dualWeights (stepMatrix B A i j s) A j *
          (dualWeights B A k * (A i ⬝ᵥ simplexVertex B A k)) := by
  have hd_eq := congr_fun (dualWeights_step_mul_rankOneFactor hC hs hdj hav) k
  have hrow : (dualWeights (stepMatrix B A i j s) A ᵥ*
      Matrix.vecMulVec (Pi.single j (1 : ℝ)) (A i ᵥ* invDualMatrix B A)) k =
      dualWeights (stepMatrix B A i j s) A j * (A i ᵥ* invDualMatrix B A) k := by
    simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hrj
      simp [hrj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hdot : (A i ᵥ* invDualMatrix B A) k =
      dualWeights B A k * (A i ⬝ᵥ simplexVertex B A k) := by
    have hsingle : (A i ᵥ* invDualMatrix B A) k =
        (A i ᵥ* invDualMatrix B A) ⬝ᵥ Pi.single k (1 : ℝ) := by
      rw [dotProduct_single, mul_one]
    rw [hsingle, row_vecMul_invDualMatrix_dotProduct_single i hdk]
  calc
    dualWeights B A k
        = (dualWeights (stepMatrix B A i j s) A ᵥ* rankOneFactor B A i j s) k := hd_eq
    _ = dualWeights (stepMatrix B A i j s) A k +
          (stepScale B A i j s * dualWeights B A j)⁻¹ *
            (dualWeights (stepMatrix B A i j s) A ᵥ*
              Matrix.vecMulVec (Pi.single j (1 : ℝ)) (A i ᵥ* invDualMatrix B A)) k := by
          rw [rankOneFactor_def, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    _ = dualWeights (stepMatrix B A i j s) A k +
          (stepScale B A i j s * dualWeights B A j)⁻¹ *
            dualWeights (stepMatrix B A i j s) A j *
            (dualWeights B A k * (A i ⬝ᵥ simplexVertex B A k)) := by
          rw [hrow, hdot]
          ring

private lemma one_eq_weightRatio_add {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) {k : Fin n} (hdk : dualWeights B A k ≠ 0) :
    1 = weightRatio B A i j s k +
      weightRatio B A i j s j * ((A i ⬝ᵥ simplexVertex B A k) /
        ((s ^ 2 - 1) * (A i ⬝ᵥ simplexVertex B A j))) := by
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs hs
  have hs_ne : s ^ 2 - 1 ≠ 0 := by linarith
  have hcoord := dualWeights_eq_dualWeights_step_add hC hs hdj hav hdk
  rw [weightRatio_def, weightRatio_def]
  calc
    (1 : ℝ) = dualWeights B A k / dualWeights B A k := (div_self hdk).symm
    _ = (dualWeights (stepMatrix B A i j s) A k +
          (stepScale B A i j s * dualWeights B A j)⁻¹ *
            dualWeights (stepMatrix B A i j s) A j *
            (dualWeights B A k * (A i ⬝ᵥ simplexVertex B A k))) / dualWeights B A k := by
          rw [← hcoord]
    _ = dualWeights (stepMatrix B A i j s) A k / dualWeights B A k +
          (dualWeights (stepMatrix B A i j s) A j / dualWeights B A j) *
            ((A i ⬝ᵥ simplexVertex B A k) /
              ((s ^ 2 - 1) * (A i ⬝ᵥ simplexVertex B A j))) := by
          rw [stepScale_def]
          field_simp [hdj, hdk, hs_ne, hav]

/-- Pivot coordinate weight ratio $\delta_j = \frac{s^2 - 1}{s^2}$. -/
theorem weightRatio_pivot_eq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    weightRatio B A i j s j = (s ^ 2 - 1) / s ^ 2 := by
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs hs
  have hs_ne : s ^ 2 - 1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs2
    linarith
  have h1 := one_eq_weightRatio_add hC hs hdj hav hdj
  have h2 : weightRatio B A i j s j * (s ^ 2 / (s ^ 2 - 1)) = 1 := by
    calc
      weightRatio B A i j s j * (s ^ 2 / (s ^ 2 - 1))
          = weightRatio B A i j s j +
              weightRatio B A i j s j * ((A i ⬝ᵥ simplexVertex B A j) /
                ((s ^ 2 - 1) * (A i ⬝ᵥ simplexVertex B A j))) := by
              field_simp [hs_ne, hav]
              ring
      _ = 1 := h1.symm
  calc
    weightRatio B A i j s j
        = (weightRatio B A i j s j * (s ^ 2 / (s ^ 2 - 1))) * ((s ^ 2 - 1) / s ^ 2) := by
            field_simp [hs_ne, hs0]
    _ = 1 * ((s ^ 2 - 1) / s ^ 2) := by rw [h2]
    _ = (s ^ 2 - 1) / s ^ 2 := one_mul _

/-- Pivot coordinate weight ratio $\delta_j = 1 - \frac{1}{s^2}$. -/
theorem weightRatio_pivot_eq_one_sub {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    weightRatio B A i j s j = 1 - 1 / s ^ 2 := by
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs2
    linarith
  rw [weightRatio_pivot_eq hC hs hdj hav]
  field_simp [hs0]

/-- Pivot coordinate weight ratio $\delta_j = (\det \sigma)^{-1}$. -/
theorem weightRatio_pivot_eq_det_inv {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    weightRatio B A i j s j = ((rankOneFactor B A i j s).det)⁻¹ := by
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs hs
  rw [weightRatio_pivot_eq hC hs hdj hav, det_rankOneFactor_eq_div hdj (by linarith) hav,
    inv_div]

/-- General coordinate weight ratio formula
$\delta_k = 1 - \frac{a_i \cdot v_k}{s^2 (a_i \cdot v_j)}$. -/
theorem weightRatio_eq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) {k : Fin n} (hdk : dualWeights B A k ≠ 0) :
    weightRatio B A i j s k =
      1 - (A i ⬝ᵥ simplexVertex B A k) / (s ^ 2 * (A i ⬝ᵥ simplexVertex B A j)) := by
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs hs
  have hs_ne : s ^ 2 - 1 ≠ 0 := by linarith
  have hs_sq_ne : s ^ 2 ≠ 0 := by linarith
  have h1 := one_eq_weightRatio_add hC hs hdj hav hdk
  rw [weightRatio_pivot_eq hC hs hdj hav] at h1
  have hprod : ((s ^ 2 - 1) / s ^ 2) * ((A i ⬝ᵥ simplexVertex B A k) /
      ((s ^ 2 - 1) * (A i ⬝ᵥ simplexVertex B A j))) =
      (A i ⬝ᵥ simplexVertex B A k) / (s ^ 2 * (A i ⬝ᵥ simplexVertex B A j)) := by
    field_simp [hs_ne, hs_sq_ne, hav]
  linarith

/-- When $v_j$ maximizes $a_i \cdot v_k$ with $a_i \cdot v_j > 0$ and $s > 1$, every weight
ratio satisfies $\delta_j \le \delta_k$. -/
theorem weightRatio_ge_pivot {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < s) (hdj : dualWeights B A j ≠ 0)
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    {k : Fin n} (hdk : dualWeights B A k ≠ 0)
    (hav_le : A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j) :
    weightRatio B A i j s j ≤ weightRatio B A i j s k := by
  have habs : 1 < |s| := lt_of_lt_of_le hs (le_abs_self s)
  have hav : A i ⬝ᵥ simplexVertex B A j ≠ 0 := ne_of_gt hav_pos
  rw [weightRatio_eq hC habs hdj hav hdj, weightRatio_eq hC habs hdj hav hdk]
  have hs_pos : 0 < s ^ 2 := sq_pos_of_pos (by linarith)
  have hden_pos : 0 < s ^ 2 * (A i ⬝ᵥ simplexVertex B A j) := mul_pos hs_pos hav_pos
  have hdiv : (A i ⬝ᵥ simplexVertex B A k) / (s ^ 2 * (A i ⬝ᵥ simplexVertex B A j)) ≤
      (A i ⬝ᵥ simplexVertex B A j) / (s ^ 2 * (A i ⬝ᵥ simplexVertex B A j)) :=
    div_le_div_of_nonneg_right hav_le (le_of_lt hden_pos)
  linarith

/-- Under the pivot conditions ($s > 1$, $a_i \cdot v_j > 0$, $a_i \cdot v_k \le a_i \cdot v_j$),
every weight ratio $\delta_k$ is strictly positive. -/
theorem weightRatio_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < s) (hdj : dualWeights B A j ≠ 0)
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    {k : Fin n} (hdk : dualWeights B A k ≠ 0)
    (hav_le : A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j) :
    0 < weightRatio B A i j s k := by
  have habs : 1 < |s| := lt_of_lt_of_le hs (le_abs_self s)
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs habs
  have hpiv : 0 < weightRatio B A i j s j := by
    rw [weightRatio_pivot_eq hC habs hdj (ne_of_gt hav_pos)]
    exact div_pos (by linarith) (by linarith)
  exact lt_of_lt_of_le hpiv (weightRatio_ge_pivot hC hs hdj hav_pos hdk hav_le)

/-- Strict positivity $d'_k > 0$ of updated dual weights under the pivot conditions. -/
theorem dualWeights_step_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < s) (hdj : dualWeights B A j ≠ 0)
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    {k : Fin n} (hdk_pos : 0 < dualWeights B A k)
    (hav_le : A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j) :
    0 < dualWeights (stepMatrix B A i j s) A k := by
  have hrat : 0 < weightRatio B A i j s k :=
    weightRatio_pos hC hs hdj hav_pos (ne_of_gt hdk_pos) hav_le
  have hmul : dualWeights (stepMatrix B A i j s) A k =
      weightRatio B A i j s k * dualWeights B A k := by
    rw [weightRatio_def, div_mul_cancel₀ _ (ne_of_gt hdk_pos)]
  rw [hmul]
  exact mul_pos hrat hdk_pos

/-- Entrywise nonnegativity $B' \ge 0$ of the updated selector matrix when $B \ge 0$, $s > 1$,
$a_i \cdot v_j > 0$, and $d_j > 0$. -/
theorem stepMatrix_nonneg {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hB : ∀ r c, 0 ≤ B r c) {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < s) (hdj_pos : 0 < dualWeights B A j)
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j) (r : Fin n) (c : Fin m) :
    0 ≤ stepMatrix B A i j s r c := by
  have habs : 1 < |s| := lt_of_lt_of_le hs (le_abs_self s)
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs habs
  have ht_pos : 0 < stepScale B A i j s := by
    rw [stepScale_def]
    exact mul_pos (by linarith) hav_pos
  have hcoeff : 0 ≤ (stepScale B A i j s * dualWeights B A j)⁻¹ :=
    le_of_lt (inv_pos.mpr (mul_pos ht_pos hdj_pos))
  rw [stepMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  refine add_nonneg (hB r c) (mul_nonneg hcoeff ?_)
  split_ifs
  · norm_num
  · norm_num

/-! ### Sum of Weight Ratios and Closed-Form Gain Factor Bound -/

/-- Sum identity $\sum_k \delta_k = n - \frac{a_i \cdot \mathbf{v}}{s^2 (a_i \cdot v_j)}$. -/
theorem sum_weightRatio_eq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    ∑ k : Fin n, weightRatio B A i j s k =
      (n : ℝ) - (A i ⬝ᵥ simplexVertexSum B A) / (s ^ 2 * (A i ⬝ᵥ simplexVertex B A j)) := by
  have hterm : ∀ k : Fin n, weightRatio B A i j s k =
      1 - (A i ⬝ᵥ simplexVertex B A k) / (s ^ 2 * (A i ⬝ᵥ simplexVertex B A j)) :=
    fun k ↦ weightRatio_eq hC hs (hd j) hav (hd k)
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, div_eq_mul_inv, ← Finset.sum_mul, ← dotProduct_sum,
    ← simplexVertexSum_def]

/-- When $a_i \cdot \mathbf{v} \le 0$ and $a_i \cdot v_j > 0$, the weight ratios satisfy
$\sum_k \delta_k \ge n$. -/
theorem sum_weightRatio_ge {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    (n : ℝ) ≤ ∑ k : Fin n, weightRatio B A i j s k := by
  have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs hs
  have hden_pos : 0 < s ^ 2 * (A i ⬝ᵥ simplexVertex B A j) := mul_pos (by linarith) hav_pos
  rw [sum_weightRatio_eq hC hs (ne_of_gt hav_pos) hd]
  have hnonpos : (A i ⬝ᵥ simplexVertexSum B A) / (s ^ 2 * (A i ⬝ᵥ simplexVertex B A j)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hav_sum (le_of_lt hden_pos)
  linarith

/-- Product identity $\lambda = \prod_{k \ne j} \delta_k$ for the single-step gain factor. -/
theorem gainFactor_eq_prod_ne {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < |s|) (hdj : dualWeights B A j ≠ 0)
    (hav : A i ⬝ᵥ simplexVertex B A j ≠ 0) :
    gainFactor B A i j s = ∏ k ∈ Finset.univ.erase j, weightRatio B A i j s k := by
  rw [gainFactor_def, dualMatrix_step_eq_rankOneFactor_mul hC, Matrix.det_mul]
  have hdetC : (dualMatrix B A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have hdetσ : (rankOneFactor B A i j s).det ≠ 0 :=
    ne_of_gt (det_rankOneFactor_pos hs hdj hav)
  rw [mul_div_cancel_right₀ _ hdetC,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    weightRatio_pivot_eq_det_inv hC hs hdj hav]
  field_simp [hdetσ]

/-- Intermediate lower bound $\lambda \ge \delta_j^{n - 2} (\delta_j + n (1 - \delta_j))$ for
$n \ge 2$ under the pivot conditions. -/
theorem gainFactor_ge_pivot_pow {m n : ℕ} (hn : 2 ≤ n) {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < s) (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    weightRatio B A i j s j ^ (n - 2) *
      (weightRatio B A i j s j + (n : ℝ) * (1 - weightRatio B A i j s j)) ≤
      gainFactor B A i j s := by
  have habs : 1 < |s| := lt_of_lt_of_le hs (le_abs_self s)
  have hav : A i ⬝ᵥ simplexVertex B A j ≠ 0 := ne_of_gt hav_pos
  set S : Finset (Fin n) := Finset.univ.erase j
  have hScard : S.card = n - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hδj_nonneg : 0 ≤ weightRatio B A i j s j :=
    le_of_lt (weightRatio_pos hC hs (hd j) hav_pos (hd j) (le_refl _))
  have hge : ∀ k ∈ S, weightRatio B A i j s j ≤ weightRatio B A i j s k :=
    fun k _ ↦ weightRatio_ge_pivot hC hs (hd j) hav_pos (hd k) (hav_max k)
  have hprod := prod_ge_min_pow_sum hS hδj_nonneg hge
  have hsum_ge : (n : ℝ) ≤ ∑ k : Fin n, weightRatio B A i j s k :=
    sum_weightRatio_ge hC habs hav_pos hav_sum hd
  have hsum_split : ∑ k : Fin n, weightRatio B A i j s k =
      weightRatio B A i j s j + ∑ k ∈ S, weightRatio B A i j s k :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
  have hsum_sub : ∑ k ∈ S, (weightRatio B A i j s k - weightRatio B A i j s j) =
      (∑ k ∈ S, weightRatio B A i j s k) - ((n - 1 : ℕ) : ℝ) * weightRatio B A i j s j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (by omega : 1 ≤ n)
  have hlin : weightRatio B A i j s j + (n : ℝ) * (1 - weightRatio B A i j s j) ≤
      weightRatio B A i j s j +
        ∑ k ∈ S, (weightRatio B A i j s k - weightRatio B A i j s j) := by
    rw [hsum_sub, hcast]
    linarith
  have hpow_idx : S.card - 1 = n - 2 := by omega
  rw [gainFactor_eq_prod_ne hC habs (hd j) hav]
  refine le_trans ?_ hprod
  rw [hpow_idx]
  exact mul_le_mul_of_nonneg_left hlin (pow_nonneg hδj_nonneg _)

/-- Closed-form single-step gain factor lower bound
$\lambda \ge \left(1 - \frac{1}{s^2}\right)^{n - 1} \left(1 + \frac{n}{s^2 - 1}\right)$
under the pivot selection $a_i \cdot \mathbf{v} \le 0$ and
$a_i \cdot v_j = \max_k a_i \cdot v_k > 0$. -/
theorem gainFactor_ge_closed_form {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < s) (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    (1 - 1 / s ^ 2) ^ (n - 1) * (1 + (n : ℝ) / (s ^ 2 - 1)) ≤ gainFactor B A i j s := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn0' : n = 0 := by omega
    subst hn0'
    exact Fin.elim0 j
  · exfalso
    have hsum1 : simplexVertexSum B A = simplexVertex B A j := by
      rw [simplexVertexSum_def]
      exact Finset.sum_eq_single j (fun k _ hkj ↦ False.elim (hkj (Subsingleton.elim k j)))
        (fun hj ↦ False.elim (hj (Finset.mem_univ j)))
    rw [hsum1] at hav_sum
    linarith
  · have hn : 2 ≤ n := hn2
    have habs : 1 < |s| := lt_of_lt_of_le hs (le_abs_self s)
    have hs2 : 1 < s ^ 2 := one_lt_sq_of_one_lt_abs habs
    have hs_ne : s ^ 2 - 1 ≠ 0 := by linarith
    have hs_sq_ne : s ^ 2 ≠ 0 := by linarith
    have hδj : weightRatio B A i j s j = 1 - 1 / s ^ 2 :=
      weightRatio_pivot_eq_one_sub hC habs (hd j) (ne_of_gt hav_pos)
    have hid : weightRatio B A i j s j + (n : ℝ) * (1 - weightRatio B A i j s j) =
        (1 - 1 / s ^ 2) * (1 + (n : ℝ) / (s ^ 2 - 1)) := by
      rw [hδj]
      field_simp [hs_ne, hs_sq_ne]
      ring
    have hpow : (1 - 1 / s ^ 2) ^ (n - 2) * (1 - 1 / s ^ 2) = (1 - 1 / s ^ 2) ^ (n - 1) := by
      rw [← pow_succ]
      congr 1
      omega
    have hbound := gainFactor_ge_pivot_pow hn hC hs hav_pos hav_sum hav_max hd
    rw [hid, hδj] at hbound
    calc
      (1 - 1 / s ^ 2) ^ (n - 1) * (1 + (n : ℝ) / (s ^ 2 - 1))
          = ((1 - 1 / s ^ 2) ^ (n - 2) * (1 - 1 / s ^ 2)) * (1 + (n : ℝ) / (s ^ 2 - 1)) := by
              rw [hpow]
      _ = (1 - 1 / s ^ 2) ^ (n - 2) * ((1 - 1 / s ^ 2) * (1 + (n : ℝ) / (s ^ 2 - 1))) := by ring
      _ ≤ gainFactor B A i j s := hbound

end Papers.arxiv_2101_00101
