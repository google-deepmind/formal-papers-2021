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

public import Papers.arxiv_2101_00101.Inconsistency
public import Papers.arxiv_2101_00101.LogProgress

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Rounding of `D B`, Rational Feasibility, and End-to-End DMA Termination

This module establishes the precision-$O(L)$ matrix-rounding stability, rational feasibility
equivalence, unconditional multiplier positivity, and complete algorithmic termination of
Leonid A. Levin's Dual Matrix Algorithm (DMA) for strict linear inequality systems
$A x > \mathbf{0}$ (`arXiv:2101.00101v2`):

1. **Precision-$O(L)$ rounding of `D B` (`norm_simplexVertex_pos`,
   `log_norm_simplexVertex_lt_iff`, `log_abs_scaledDualDet_roundDB_error_le`,
   `log_abs_scaledDualDet_roundDB_error_le_of_log_lt`,
   `log_abs_scaledDualDet_roundDB_entrywise_le`)**: whenever all vertices satisfy
   $\max_k \ln \|v_k\|_2 < 4 L$ (i.e., $\|v_k\|_2 < \exp(4 L)$), rounding $D B$ to $O(L)$ digits
   perturbs $\ln|\det(D C)|$ by at most $\frac{1}{2304 n^3}$. Combining this with the $O(l)$-digit
   step-scale rounding bound of `log_gainFactor_rounded_stepScale_gt` preserves the strict
   $> \frac{1}{2 n^2}$ gain (`log_abs_scaledDualDet_rounded_step_after_gt`,
   `log_abs_scaledDualDet_rounded_step_before_gt`).
2. **Rational vs real feasibility (`exists_rat_mulVec_pos_iff_real`, `simplexCenterRat`,
   `simplexCenterRat_cast_eq`)**: equivalence of rational and real strict feasibility for integer
   systems $A x > \mathbf{0}$, and rational-coordinate preservation of `simplexCenter` on rational
   matrices $B$.
3. **Automatic positivity and end-to-end termination (`primalMultiplier_sum_pos`,
   `dma_terminates`)**: unconditional positivity $b \cdot \mathbf{1} > 0$, plus full $O(n^3 L)$
   algorithmic termination yielding either a feasible barycenter (and rational solution) or an exact
   dual inconsistency certificate $b \ge \mathbf{0}$, $b \ne \mathbf{0}$, $b A = \mathbf{0}$.

## Main declarations

- `Papers.«arxiv-2101.00101».norm_simplexVertex_pos`,
  `Papers.«arxiv-2101.00101».log_norm_simplexVertex_lt_iff`:
  equivalence between $\ln \|v_k\|_2 < 4 L$ and $\|v_k\|_2 < \exp(4 L)$.
- `Papers.«arxiv-2101.00101».log_abs_scaledDualDet_roundDB_error_le`,
  `Papers.«arxiv-2101.00101».log_abs_scaledDualDet_roundDB_error_le_of_log_lt`,
  `Papers.«arxiv-2101.00101».log_abs_scaledDualDet_roundDB_entrywise_le`:
  $O(L)$-digit rounding stability of $D B$ when $\max_k \ln \|v_k\|_2 < 4 L$.
- `Papers.«arxiv-2101.00101».log_abs_scaledDualDet_rounded_step_after_gt`,
  `Papers.«arxiv-2101.00101».log_abs_scaledDualDet_rounded_step_before_gt`:
  preservation of strict $> 1 / (2 n^2)$ logarithmic gain under simultaneous $O(l)$ rounding of
  $t$ and $O(L)$ rounding of $D B$.
- `Papers.«arxiv-2101.00101».exists_rat_mulVec_pos_iff_real`,
  `Papers.«arxiv-2101.00101».simplexCenterRat`,
  `Papers.«arxiv-2101.00101».simplexCenterRat_cast_eq`: rational feasibility and rational centers.
- `Papers.«arxiv-2101.00101».primalMultiplier_sum_pos`,
  `Papers.«arxiv-2101.00101».dma_terminates`: unconditional dual multiplier positivity and
  end-to-end $O(n^3 L)$ DMA termination.

## Source correspondence

- `main.tex`, Section 2 (`Main Algorithm and Analysis`, lines
  157–158) and Section 3 (`Digits.`, lines 169–171).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Private Matrix Perturbation and Bit-Bound Helpers -/

private lemma isUnit_of_mulVec_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hker : ∀ v : Fin n → ℝ, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  have hinj : Function.Injective M.mulVec := fun u v h ↦
    sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub, h, sub_self]))
  exact Matrix.linearIndependent_col_iff_isUnit.mp (Matrix.mulVec_injective_iff.mp hinj)

private lemma one_add_perturbation_bounds {n : ℕ} (hn : 1 ≤ n)
    {E : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4)
    (hE : ∀ r k : Fin n, |E r k| ≤ θ / (n : ℝ)) :
    IsUnit (1 + E) ∧
    (∀ r k : Fin n, |((1 + E)⁻¹ - 1) r k| ≤ θ / ((n : ℝ) * (1 - θ))) ∧
    ((1 + 2 * θ) ^ n)⁻¹ ≤ |(1 + E).det| ∧ |(1 + E).det| ≤ (1 + 2 * θ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1θ_pos : 0 < 1 - θ := by linarith
  have h1E : IsUnit (1 + E) := by
    refine isUnit_of_mulVec_eq_zero fun v hv ↦ ?_
    by_contra hv0
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun r ↦ |v r|) huniv
    have hv_r₀_pos : 0 < |v r₀| := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
      exact lt_of_lt_of_le (abs_pos.mpr hj) (hr₀ j (Finset.mem_univ j))
    have hrow : v r₀ = -(E *ᵥ v) r₀ := by
      have h0 := congrFun hv r₀
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at h0
      linarith
    have hle : |v r₀| ≤ θ * |v r₀| := by
      calc
        |v r₀| = |-(E *ᵥ v) r₀| := by rw [hrow]
        _ = |(E *ᵥ v) r₀| := abs_neg _
        _ = |∑ j : Fin n, E r₀ j * v j| := rfl
        _ ≤ ∑ j : Fin n, |E r₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |E r₀ j| * |v j| := by
              refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ _j : Fin n, (θ / (n : ℝ)) * |v r₀| := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              exact mul_le_mul (hE r₀ j) (hr₀ j hj) (abs_nonneg _) (by positivity)
        _ = θ * |v r₀| := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_ne]
    nlinarith
  let Z : Matrix (Fin n) (Fin n) ℝ := (1 + E)⁻¹ - 1
  have h1E_inv : (1 + E) * (1 + E)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1E)
  have hEZ : (1 + E) * Z = -E := by
    dsimp [Z]
    rw [Matrix.mul_sub, h1E_inv, mul_one]
    abel
  have hZ_bound : ∀ r k : Fin n, |Z r k| ≤ θ / ((n : ℝ) * (1 - θ)) := by
    intro r k
    let z : Fin n → ℝ := fun j ↦ Z j k
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun j ↦ |z j|) huniv
    have hz_eq : z r₀ = -E r₀ k - (E *ᵥ z) r₀ := by
      have hmul : ((1 + E) *ᵥ z) r₀ = ((1 + E) * Z) r₀ k := by
        simp [z, Matrix.mulVec, Matrix.mul_apply, dotProduct]
      rw [hEZ, Matrix.neg_apply, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at hmul
      linarith
    have hle : |z r₀| ≤ θ / (n : ℝ) + θ * |z r₀| := by
      calc
        |z r₀| = |-E r₀ k - (E *ᵥ z) r₀| := by rw [hz_eq]
        _ ≤ |-E r₀ k| + |(E *ᵥ z) r₀| := abs_sub _ _
        _ = |E r₀ k| + |∑ j : Fin n, E r₀ j * z j| := by
              rw [abs_neg]
              rfl
        _ ≤ θ / (n : ℝ) + ∑ j : Fin n, |E r₀ j * z j| :=
              add_le_add (hE r₀ k) (Finset.abs_sum_le_sum_abs _ _)
        _ = θ / (n : ℝ) + ∑ j : Fin n, |E r₀ j| * |z j| := by
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ θ / (n : ℝ) + ∑ _j : Fin n, (θ / (n : ℝ)) * |z r₀| := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
              exact mul_le_mul (hE r₀ j) (hr₀ j hj) (abs_nonneg _) (by positivity)
        _ = θ / (n : ℝ) + θ * |z r₀| := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_ne]
    have hr₀_le : |z r₀| ≤ θ / ((n : ℝ) * (1 - θ)) := by
      rw [le_div_iff₀ (mul_pos hn_pos h1θ_pos)]
      have h1 : (1 - θ) * |z r₀| ≤ θ / (n : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      rw [mul_div_cancel₀ _ hn_ne] at h2
      linarith
    exact (hr₀ r (Finset.mem_univ r)).trans hr₀_le
  have hθ_ratio : θ / (1 - θ) ≤ 2 * θ := by
    rw [div_le_iff₀ h1θ_pos]
    nlinarith
  have hdet_hi : |(1 + E).det| ≤ (1 + 2 * θ) ^ n := by
    refine (Matrix.abs_det_le_prod_sum_abs (1 + E)).trans ?_
    have hrow : ∀ r : Fin n, ∑ k : Fin n, |(1 + E) r k| ≤ 1 + 2 * θ := fun r ↦ by
      have htri : ∀ k : Fin n, |(1 + E) r k| ≤ (if r = k then (1 : ℝ) else 0) + |E r k| := by
        intro k
        rw [Matrix.add_apply, Matrix.one_apply]
        refine (abs_add_le _ _).trans_eq ?_
        split_ifs
        · simp
        · simp
      refine (Finset.sum_le_sum fun k _ ↦ htri k).trans ?_
      rw [Finset.sum_add_distrib]
      have hdiag : ∑ k : Fin n, (if r = k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hrk
          simp [hrk.symm]
        · intro hr
          exact False.elim (hr (Finset.mem_univ r))
      have hE_row : ∑ _k : Fin n, |E r _k| ≤ θ := by
        refine (Finset.sum_le_sum fun k _ ↦ hE r k).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]
        exact le_rfl
      linarith
    refine (Finset.prod_le_prod₀ (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
      (fun r _ ↦ hrow r)).trans ?_
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hinv_det_hi : |((1 + E)⁻¹).det| ≤ (1 + 2 * θ) ^ n := by
    refine (Matrix.abs_det_le_prod_sum_abs ((1 + E)⁻¹)).trans ?_
    have hrow : ∀ r : Fin n, ∑ k : Fin n, |((1 + E)⁻¹) r k| ≤ 1 + 2 * θ := fun r ↦ by
      have hinv_eq : (1 + E)⁻¹ = 1 + Z := by
        dsimp [Z]
        abel
      have htri : ∀ k : Fin n, |((1 + E)⁻¹) r k| ≤
          (if r = k then (1 : ℝ) else 0) + |Z r k| := by
        intro k
        rw [hinv_eq, Matrix.add_apply, Matrix.one_apply]
        refine (abs_add_le _ _).trans_eq ?_
        split_ifs
        · simp
        · simp
      refine (Finset.sum_le_sum fun k _ ↦ htri k).trans ?_
      rw [Finset.sum_add_distrib]
      have hdiag : ∑ k : Fin n, (if r = k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hrk
          simp [hrk.symm]
        · intro hr
          exact False.elim (hr (Finset.mem_univ r))
      have hZ_row : ∑ k : Fin n, |Z r k| ≤ θ / (1 - θ) := by
        refine (Finset.sum_le_sum fun k _ ↦ hZ_bound r k).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hmul : (n : ℝ) * (θ / ((n : ℝ) * (1 - θ))) = θ / (1 - θ) := by
          field_simp [hn_ne, h1θ_pos.ne']
        exact le_of_eq hmul
      linarith
    refine (Finset.prod_le_prod₀ (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
      (fun r _ ↦ hrow r)).trans ?_
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet_mul : |(1 + E).det| * |((1 + E)⁻¹).det| = 1 := by
    rw [← abs_mul, ← Matrix.det_mul, h1E_inv, Matrix.det_one, abs_one]
  have hdet_pos : 0 < |(1 + E).det| :=
    abs_pos.mpr (((Matrix.isUnit_iff_isUnit_det _).mp h1E).ne_zero)
  have hdet_lo : ((1 + 2 * θ) ^ n)⁻¹ ≤ |(1 + E).det| := by
    have hinv_eq : ((1 + E).det)⁻¹ * (1 + E).det = 1 :=
      inv_mul_cancel₀ (((Matrix.isUnit_iff_isUnit_det _).mp h1E).ne_zero)
    have hlo : |((1 + E)⁻¹).det|⁻¹ ≤ |(1 + E).det| := by
      have h1 : |((1 + E)⁻¹).det|⁻¹ = |(1 + E).det| := by
        rw [inv_eq_iff_eq_inv]
        exact eq_inv_of_mul_eq_one_right hdet_mul
      exact le_of_eq h1
    have hinv_pos : 0 < |((1 + E)⁻¹).det| := by
      by_contra h0
      have hzero : |((1 + E)⁻¹).det| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
      rw [hzero, mul_zero] at hdet_mul
      norm_num at hdet_mul
    exact le_trans (inv_anti₀ hinv_pos hinv_det_hi) hlo
  exact ⟨h1E, hZ_bound, hdet_lo, hdet_hi⟩

private lemma nine_pow_bit_bound {n l : ℕ} (hn : 3 ≤ n) (hnl : n < 2 ^ l) :
    (9216 : ℝ) * (n : ℝ) ^ 6 * (2 : ℝ) ^ l * (4 : ℝ) ^ (n * l) *
      Real.exp (4 * ((n * l : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (16 * (n * l)) := by
  have hl2 : 2 ≤ l := by
    by_contra hl1
    have : l ≤ 1 := by omega
    have hpow : 2 ^ l ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hexp4 : Real.exp 4 < (2 : ℝ) ^ 6 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4]
    have hpow : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ 4 < (2 : ℝ) ^ 6 := by norm_num
    exact lt_trans hpow hnum
  have hexpL : Real.exp (4 * ((n * l : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (6 * (n * l)) := by
    have hmul : 4 * ((n * l : ℕ) : ℝ) = ((n * l : ℕ) : ℝ) * 4 := mul_comm _ _
    rw [hmul, Real.exp_nat_mul]
    have hpow : (Real.exp 4) ^ (n * l) ≤ ((2 : ℝ) ^ 6) ^ (n * l) :=
      pow_le_pow_left₀ (Real.exp_pos 4).le hexp4.le (n * l)
    exact hpow.trans_eq (by rw [← pow_mul])
  have h4L : (4 : ℝ) ^ (n * l) = (2 : ℝ) ^ (2 * (n * l)) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_mul]
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ l := by exact_mod_cast hnl
  have hn6_le : (n : ℝ) ^ 6 * (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (3 * (n * l)) := by
    have h1 : (n : ℝ) ^ 6 ≤ ((2 : ℝ) ^ l) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_lt.le 6
    have h2 : (n : ℝ) ^ 6 * (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (7 * l) := by
      calc
        (n : ℝ) ^ 6 * (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ l) ^ 6 * (2 : ℝ) ^ l := by gcongr
        _ = (2 : ℝ) ^ (7 * l) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
    have h3 : (2 : ℝ) ^ (7 * l) ≤ (2 : ℝ) ^ (3 * (n * l)) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact h2.trans h3
  have h9216 : (9216 : ℝ) ≤ (2 : ℝ) ^ (3 * (n * l)) := by
    have h1 : (9216 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
    have h2 : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ (3 * (n * l)) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact h1.trans h2
  calc
    (9216 : ℝ) * (n : ℝ) ^ 6 * (2 : ℝ) ^ l * (4 : ℝ) ^ (n * l) *
        Real.exp (4 * ((n * l : ℕ) : ℝ))
      = 9216 * ((n : ℝ) ^ 6 * (2 : ℝ) ^ l) * (4 : ℝ) ^ (n * l) *
          Real.exp (4 * ((n * l : ℕ) : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ (3 * (n * l)) * (2 : ℝ) ^ (3 * (n * l)) * (2 : ℝ) ^ (2 * (n * l)) *
          (2 : ℝ) ^ (6 * (n * l)) := by
          rw [h4L]
          gcongr
    _ = (2 : ℝ) ^ (14 * (n * l)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1
          ring
    _ ≤ (2 : ℝ) ^ (16 * (n * l)) := pow_le_pow_right₀ (by norm_num) (by omega)

/-! ### Precision-$O(L)$ Rounding of `D B` When $\max_k \ln \|v_k\|_2 < 4 L$ -/

/-- Precision-$O(L)$ rounding stability of $D B$: when $n \ge 3$, $n < 2^l$, $|A_{r,c}| < 2^l$,
$C = B A$ is invertible with $d > \mathbf{0}$, and all simplex vertices satisfy
$\|v_k\|_2 < \exp(4 L)$ ($L = n l$), any matrix $\tilde{B}$ satisfying
$\sum_c |\tilde{B}_{r,c} - d_r B_{r,c}| \le 2^{-16 L} \cdot 4^L$ for every row $r$ preserves
invertibility of $\tilde{C} = \tilde{B} A$ and positivity $\tilde{d} > \mathbf{0}$, and perturbs
$\ln|\det(D C)|$ by at most $\frac{1}{2304 n^3}$. -/
theorem log_abs_scaledDualDet_roundDB_error_le {m n l : ℕ} (hn : 3 ≤ n) (hnl : n < 2 ^ l)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    {B B_tilde : Matrix (Fin n) (Fin m) ℝ}
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k)
    (hv : ∀ k : Fin n,
      ‖WithLp.toLp 2 (simplexVertex B (intToRealMatrix A) k)‖ <
        Real.exp (4 * ((n * l : ℕ) : ℝ)))
    (hB_tilde : ∀ r : Fin n,
      ∑ c : Fin m, |B_tilde r c - dualWeights B (intToRealMatrix A) r * B r c| ≤
        ((2 : ℝ) ^ (16 * (n * l)))⁻¹ * (4 : ℝ) ^ (n * l)) :
    IsUnit (dualMatrix B_tilde (intToRealMatrix A)) ∧
    (∀ k : Fin n, 0 < dualWeights B_tilde (intToRealMatrix A) k) ∧
    abs (Real.log |scaledDualDet B_tilde (intToRealMatrix A)| -
        Real.log |scaledDualDet B (intToRealMatrix A)|) ≤
      1 / (2304 * (n : ℝ) ^ 3) := by
  set AR : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  set d : Fin n → ℝ := dualWeights B AR
  set W : Matrix (Fin n) (Fin m) ℝ := Matrix.diagonal d * B
  let V_D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ simplexVertex B AR k j
  have hW_mul_VD : (W * AR) * V_D = 1 := by
    ext r k
    rw [Matrix.mul_apply]
    have hrow : ∀ j : Fin n, (W * AR) r j = d r * dualMatrix B AR r j := fun j ↦ by
      simp [W, Matrix.mul_apply, Matrix.diagonal_apply, dualMatrix_apply, Finset.mul_sum, mul_assoc]
    simp_rw [hrow, V_D, Matrix.of_apply]
    have hsum : ∑ j : Fin n, d r * dualMatrix B AR r j * simplexVertex B AR k j =
        d r * (dualMatrix B AR *ᵥ simplexVertex B AR k) r := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, dualMatrix_mulVec_simplexVertex hC k r, Matrix.one_apply]
    split_ifs with hrk
    · subst hrk
      exact mul_inv_cancel₀ (hd r).ne'
    · exact mul_zero _
  have hW_det_unit : IsUnit (W * AR).det := by
    have hdet_eq : (W * AR).det * V_D.det = 1 := by
      rw [← Matrix.det_mul, hW_mul_VD, Matrix.det_one]
    have hdet_ne : (W * AR).det ≠ 0 := fun hz ↦ by
      rw [hz, zero_mul] at hdet_eq
      norm_num at hdet_eq
    exact Ne.isUnit hdet_ne
  have hW_unit : IsUnit (W * AR) := (Matrix.isUnit_iff_isUnit_det _).mpr hW_det_unit
  have hVD_mul_W : V_D * (W * AR) = 1 := by
    have hinv_eq : (W * AR)⁻¹ = V_D := Matrix.inv_eq_right_inv hW_mul_VD
    rw [← hinv_eq]
    exact Matrix.nonsing_inv_mul _ hW_det_unit
  let E : Matrix (Fin n) (Fin n) ℝ := (B_tilde - W) * (AR * V_D)
  have hBtilde_eq : dualMatrix B_tilde AR = (1 + E) * (W * AR) := by
    rw [dualMatrix_def, Matrix.add_mul, Matrix.one_mul]
    have hE_mul : E * (W * AR) = (B_tilde - W) * AR := by
      dsimp [E]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hVD_mul_W, Matrix.mul_one]
    rw [hE_mul, Matrix.sub_mul]
    abel
  have hE_entry : ∀ r k : Fin n,
      E r k = ∑ c : Fin m, (B_tilde r c - d r * B r c) * (AR c ⬝ᵥ simplexVertex B AR k) := by
    intro r k
    dsimp [E]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hW_rc : (B_tilde - W) r c = B_tilde r c - d r * B r c := by
      simp [W, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    have hAV_ck : (AR * V_D) c k = AR c ⬝ᵥ simplexVertex B AR k := by
      simp [V_D, Matrix.mul_apply, dotProduct]
    rw [hW_rc, hAV_ck]
  have hAV_bound : ∀ (c : Fin m) (k : Fin n),
      |AR c ⬝ᵥ simplexVertex B AR k| ≤
        (n : ℝ) * (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ)) := fun c k ↦ by
    calc
      |AR c ⬝ᵥ simplexVertex B AR k|
          = |∑ j : Fin n, AR c j * simplexVertex B AR k j| := rfl
      _ ≤ ∑ j : Fin n, |AR c j * simplexVertex B AR k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |AR c j| * |simplexVertex B AR k j| :=
            Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ _j : Fin n, (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hvj : |simplexVertex B AR k j| ≤ Real.exp (4 * ((n * l : ℕ) : ℝ)) := by
              have hcoord : ‖(WithLp.toLp 2 (simplexVertex B AR k)).ofLp j‖ ≤
                  ‖WithLp.toLp 2 (simplexVertex B AR k)‖ :=
                PiLp.norm_apply_le (WithLp.toLp 2 (simplexVertex B AR k)) j
              rw [Real.norm_eq_abs] at hcoord
              exact hcoord.trans (hv k).le
            have hAcj : |AR c j| ≤ (2 : ℝ) ^ l := by
              simpa [AR, intToRealMatrix_apply] using (hA c j).le
            exact mul_le_mul hAcj hvj (abs_nonneg _) (by positivity)
      _ = (n : ℝ) * (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  set θ : ℝ := (9216 * (n : ℝ) ^ 4)⁻¹
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 4 := by
    have hn2 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn4 : (81 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith
    have hden : (4 : ℝ) ≤ 9216 * (n : ℝ) ^ 4 := by linarith
    dsimp [θ]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hE_bound : ∀ r k : Fin n, |E r k| ≤ θ / (n : ℝ) := fun r k ↦ by
    rw [hE_entry r k]
    have h1 : |∑ c : Fin m, (B_tilde r c - d r * B r c) * (AR c ⬝ᵥ simplexVertex B AR k)| ≤
        ∑ c : Fin m, |B_tilde r c - d r * B r c| * |AR c ⬝ᵥ simplexVertex B AR k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun c _ ↦ (abs_mul _ _).le
    have h2 : ∑ c : Fin m, |B_tilde r c - d r * B r c| * |AR c ⬝ᵥ simplexVertex B AR k| ≤
        (∑ c : Fin m, |B_tilde r c - d r * B r c|) *
          ((n : ℝ) * (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hAV_bound c k) (abs_nonneg _)
    have h3 : (∑ c : Fin m, |B_tilde r c - d r * B r c|) *
          ((n : ℝ) * (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ))) ≤
        (((2 : ℝ) ^ (16 * (n * l)))⁻¹ * (4 : ℝ) ^ (n * l)) *
          ((n : ℝ) * (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right (hB_tilde r) (by positivity)
    have h4 : (((2 : ℝ) ^ (16 * (n * l)))⁻¹ * (4 : ℝ) ^ (n * l)) *
          ((n : ℝ) * (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ))) ≤ θ / (n : ℝ) := by
      have hθ_eq : θ / (n : ℝ) = (9216 * (n : ℝ) ^ 5)⁻¹ := by
        dsimp [θ]
        field_simp [show (n : ℝ) ≠ 0 by linarith]
      rw [hθ_eq]
      have hprod_le := nine_pow_bit_bound hn hnl
      have hlhs : ((4 : ℝ) ^ (n * l) *
            ((n : ℝ) * (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ)))) *
            (9216 * (n : ℝ) ^ 5) =
          9216 * (n : ℝ) ^ 6 * (2 : ℝ) ^ l * (4 : ℝ) ^ (n * l) *
            Real.exp (4 * ((n * l : ℕ) : ℝ)) := by ring
      have hdiv : ((4 : ℝ) ^ (n * l) *
            ((n : ℝ) * (2 : ℝ) ^ l * Real.exp (4 * ((n * l : ℕ) : ℝ)))) /
            (2 : ℝ) ^ (16 * (n * l)) ≤
          1 / (9216 * (n : ℝ) ^ 5) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        linarith [hprod_le]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
    exact h1.trans (h2.trans (h3.trans h4))
  obtain ⟨h1E, hZ_bound, hdet_lo, hdet_hi⟩ :=
    one_add_perturbation_bounds (by omega) hθ_pos hθ_le hE_bound
  have hCtilde : IsUnit (dualMatrix B_tilde AR) := by
    rw [hBtilde_eq]
    exact h1E.mul hW_unit
  have hd_tilde_eq : ∀ k : Fin n,
      dualWeights B_tilde AR k = ∑ r : Fin n, ((1 + E)⁻¹) r k := fun k ↦ by
    have hinv_eq : invDualMatrix B_tilde AR = V_D * (1 + E)⁻¹ := by
      rw [invDualMatrix_def]
      refine Matrix.inv_eq_right_inv ?_
      rw [hBtilde_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (W * AR) V_D, hW_mul_VD, Matrix.one_mul]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1E)
    rw [dualWeights_def, hinv_eq, ← Matrix.vecMul_vecMul]
    have hu_VD : leadingRowSum AR ᵥ* V_D = fun _ : Fin n ↦ (1 : ℝ) := by
      ext j
      simp only [Matrix.vecMul, dotProduct, V_D, Matrix.of_apply]
      exact leadingRowSum_dotProduct_simplexVertex (hd j).ne'
    rw [hu_VD]
    simp [Matrix.vecMul, dotProduct]
  have hθ_ratio : θ / (1 - θ) ≤ 2 * θ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hd_tilde_bounds : ∀ k : Fin n,
      (1 + 2 * θ)⁻¹ ≤ dualWeights B_tilde AR k ∧ dualWeights B_tilde AR k ≤ 1 + 2 * θ := by
    intro k
    have hdiff : dualWeights B_tilde AR k - 1 = ∑ r : Fin n, ((1 + E)⁻¹ - 1) r k := by
      rw [hd_tilde_eq k]
      have h1sum : ∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) r k = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hrk
          simp [hrk]
        · intro hk
          exact False.elim (hk (Finset.mem_univ k))
      rw [← h1sum, ← Finset.sum_sub_distrib]
      rfl
    have habs_diff : |dualWeights B_tilde AR k - 1| ≤ θ / (1 - θ) := by
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun r _ ↦ hZ_bound r k).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul : (n : ℝ) * (θ / ((n : ℝ) * (1 - θ))) = θ / (1 - θ) := by
        field_simp [show (n : ℝ) ≠ 0 by linarith, show 1 - θ ≠ 0 by linarith]
      exact le_of_eq hmul
    have hlo1 : 1 - θ / (1 - θ) ≤ dualWeights B_tilde AR k := by
      linarith [(abs_le.mp habs_diff).1]
    have hhi1 : dualWeights B_tilde AR k ≤ 1 + 2 * θ := by
      linarith [(abs_le.mp habs_diff).2, hθ_ratio]
    have hinv_le : (1 + 2 * θ)⁻¹ ≤ 1 - θ / (1 - θ) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hid : (1 - θ / (1 - θ)) * (1 + 2 * θ) - 1 =
          θ * (1 - 4 * θ) / (1 - θ) := by
        field_simp [show 1 - θ ≠ 0 by linarith]
        ring
      have hnonneg : 0 ≤ θ * (1 - 4 * θ) / (1 - θ) :=
        div_nonneg (mul_nonneg hθ_pos.le (by linarith)) (by linarith)
      linarith
    exact ⟨hinv_le.trans hlo1, hhi1⟩
  have hd_tilde_pos : ∀ k : Fin n, 0 < dualWeights B_tilde AR k := fun k ↦
    lt_of_lt_of_le (by positivity) (hd_tilde_bounds k).1
  have hdet_W_eq : (W * AR).det = scaledDualDet B AR := by
    rw [scaledDualDet_def, Matrix.mul_assoc, dualMatrix_def]
  have hscaled_tilde : |scaledDualDet B_tilde AR| =
      ((∏ k : Fin n, dualWeights B_tilde AR k) * |(1 + E).det|) * |scaledDualDet B AR| := by
    rw [scaledDualDet_def, hBtilde_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      hdet_W_eq, abs_mul, abs_mul, abs_of_pos (Finset.prod_pos fun k _ ↦ hd_tilde_pos k)]
    ring
  set S : ℝ := (∏ k : Fin n, dualWeights B_tilde AR k) * |(1 + E).det|
  have hS_pos : 0 < S := by
    refine mul_pos (Finset.prod_pos fun k _ ↦ hd_tilde_pos k) ?_
    exact abs_pos.mpr (((Matrix.isUnit_iff_isUnit_det _).mp h1E).ne_zero)
  have hS_hi : S ≤ (1 + 2 * θ) ^ (2 * n) := by
    have hprod_hi : ∏ k : Fin n, dualWeights B_tilde AR k ≤ (1 + 2 * θ) ^ n := by
      refine (Finset.prod_le_prod₀ (fun k _ ↦ (hd_tilde_pos k).le)
        (fun k _ ↦ (hd_tilde_bounds k).2)).trans ?_
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      S ≤ (1 + 2 * θ) ^ n * (1 + 2 * θ) ^ n := mul_le_mul hprod_hi hdet_hi (abs_nonneg _)
            (pow_nonneg (by positivity) n)
      _ = (1 + 2 * θ) ^ (2 * n) := by rw [← pow_add, ← two_mul]
  have hS_lo : ((1 + 2 * θ) ^ (2 * n))⁻¹ ≤ S := by
    have hprod_lo : ((1 + 2 * θ) ^ n)⁻¹ ≤ ∏ k : Fin n, dualWeights B_tilde AR k := by
      have h1 : ∏ _k : Fin n, (1 + 2 * θ)⁻¹ ≤ ∏ k : Fin n, dualWeights B_tilde AR k :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun k _ ↦ (hd_tilde_bounds k).1)
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow] using h1
    have hmul := mul_le_mul hprod_lo hdet_lo (by positivity) (Finset.prod_nonneg fun k _ ↦
      (hd_tilde_pos k).le)
    calc
      ((1 + 2 * θ) ^ (2 * n))⁻¹ = ((1 + 2 * θ) ^ n)⁻¹ * ((1 + 2 * θ) ^ n)⁻¹ := by
          rw [two_mul n, pow_add, mul_inv]
      _ ≤ S := hmul
  have hdetB_pos : 0 < |scaledDualDet B AR| := by
    rw [abs_pos, scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd k).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have hlog_eq : Real.log |scaledDualDet B_tilde AR| - Real.log |scaledDualDet B AR| =
      Real.log S := by
    rw [hscaled_tilde, Real.log_mul hS_pos.ne' hdetB_pos.ne']
    ring
  have hlog_S_abs : |Real.log S| ≤ 1 / (2304 * (n : ℝ) ^ 3) := by
    have hlog_pow_le : Real.log ((1 + 2 * θ) ^ (2 * n)) ≤ 1 / (2304 * (n : ℝ) ^ 3) := by
      rw [Real.log_pow]
      have hlog1 : Real.log (1 + 2 * θ) ≤ 2 * θ := by
        simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * θ)
      have hmul : ((2 * n : ℕ) : ℝ) * Real.log (1 + 2 * θ) ≤ ((2 * n : ℕ) : ℝ) * (2 * θ) :=
        mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)
      have hval : ((2 * n : ℕ) : ℝ) * (2 * θ) = 1 / (2304 * (n : ℝ) ^ 3) := by
        dsimp [θ]
        push_cast
        field_simp [show (n : ℝ) ≠ 0 by linarith]
        ring
      exact hmul.trans_eq hval
    rw [abs_le]
    refine ⟨?_, (Real.log_le_log hS_pos hS_hi).trans hlog_pow_le⟩
    have hlo_log : -Real.log ((1 + 2 * θ) ^ (2 * n)) ≤ Real.log S := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by positivity) hS_lo
    linarith
  exact ⟨hCtilde, hd_tilde_pos, hlog_eq ▸ hlog_S_abs⟩

/-- Entrywise $O(L)$-digit rounding of $D B$: under the same hypotheses as
`log_abs_scaledDualDet_roundDB_error_le` together with $B \ge \mathbf{0}$ and
$b \cdot \mathbf{1} \le 4^L$, any entrywise relative approximation $\tilde{B}$ of $D B$ with
$|\tilde{B}_{r,c} - d_r B_{r,c}| \le 2^{-16 L} (d_r B_{r,c})$ preserves nonnegativity
$\tilde{B} \ge \mathbf{0}$, invertibility, positive dual weights, and the
$\le \frac{1}{2304 n^3}$ potential bound. -/
theorem log_abs_scaledDualDet_roundDB_entrywise_le {m n l : ℕ} (hn : 3 ≤ n) (hnl : n < 2 ^ l)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    {B B_tilde : Matrix (Fin n) (Fin m) ℝ} (hB : ∀ r c, 0 ≤ B r c)
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k)
    (hv : ∀ k : Fin n,
      ‖WithLp.toLp 2 (simplexVertex B (intToRealMatrix A) k)‖ <
        Real.exp (4 * ((n * l : ℕ) : ℝ)))
    (hb_le : ∑ c : Fin m, primalMultiplier B (intToRealMatrix A) c ≤ (4 : ℝ) ^ (n * l))
    (h_entry : ∀ r c,
      |B_tilde r c - dualWeights B (intToRealMatrix A) r * B r c| ≤
        ((2 : ℝ) ^ (16 * (n * l)))⁻¹ * (dualWeights B (intToRealMatrix A) r * B r c)) :
    (∀ r c, 0 ≤ B_tilde r c) ∧
    IsUnit (dualMatrix B_tilde (intToRealMatrix A)) ∧
    (∀ k : Fin n, 0 < dualWeights B_tilde (intToRealMatrix A) k) ∧
    abs (Real.log |scaledDualDet B_tilde (intToRealMatrix A)| -
        Real.log |scaledDualDet B (intToRealMatrix A)|) ≤
      1 / (2304 * (n : ℝ) ^ 3) := by
  have heps_le : ((2 : ℝ) ^ (16 * (n * l)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hB_tilde_nn : ∀ r c, 0 ≤ B_tilde r c := fun r c ↦ by
    have hnn : 0 ≤ dualWeights B (intToRealMatrix A) r * B r c :=
      mul_nonneg (hd r).le (hB r c)
    have hlo : (1 - ((2 : ℝ) ^ (16 * (n * l)))⁻¹) *
        (dualWeights B (intToRealMatrix A) r * B r c) ≤ B_tilde r c := by
      linarith [(abs_le.mp (h_entry r c)).1]
    exact le_trans (mul_nonneg (sub_nonneg.mpr heps_le) hnn) hlo
  have hrow_sum : ∀ r : Fin n,
      ∑ c : Fin m, |B_tilde r c - dualWeights B (intToRealMatrix A) r * B r c| ≤
        ((2 : ℝ) ^ (16 * (n * l)))⁻¹ * (4 : ℝ) ^ (n * l) := fun r ↦ by
    have h1 : ∑ c : Fin m, |B_tilde r c - dualWeights B (intToRealMatrix A) r * B r c| ≤
        ((2 : ℝ) ^ (16 * (n * l)))⁻¹ *
          ∑ c : Fin m, dualWeights B (intToRealMatrix A) r * B r c := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ ↦ h_entry r c
    have h2 : ∑ c : Fin m, dualWeights B (intToRealMatrix A) r * B r c ≤
        ∑ c : Fin m, primalMultiplier B (intToRealMatrix A) c := by
      have hcomm : ∑ c : Fin m, primalMultiplier B (intToRealMatrix A) c =
          ∑ r' : Fin n, ∑ c : Fin m, dualWeights B (intToRealMatrix A) r' * B r' c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ by
          simp [primalMultiplier_def, Matrix.vecMul, dotProduct]
      rw [hcomm]
      exact Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun c _ ↦
        mul_nonneg (hd r').le (hB r' c)) (Finset.mem_univ r)
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hb_le) (by positivity))
  obtain ⟨hC', hd', herr⟩ :=
    log_abs_scaledDualDet_roundDB_error_le hn hnl A hA hC hd hv hrow_sum
  exact ⟨hB_tilde_nn, hC', hd', herr⟩

/-- Every simplex vertex $v_k$ has strictly positive Euclidean norm whenever $d_k \ne 0$, since
$u \cdot v_k = 1$. -/
theorem norm_simplexVertex_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {k : Fin n} (hd : dualWeights B A k ≠ 0) :
    0 < ‖WithLp.toLp 2 (simplexVertex B A k)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hv0 : simplexVertex B A k = 0 := by
    ext j
    have hj := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) h0
    simpa using hj
  have h1 := leadingRowSum_dotProduct_simplexVertex hd
  rw [hv0, dotProduct_zero] at h1
  norm_num at h1

/-- Exact equivalence between $\ln \|v_k\|_2 < r$ and $\|v_k\|_2 < \exp(r)$ whenever $d_k \ne 0$. -/
theorem log_norm_simplexVertex_lt_iff {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {k : Fin n} (hd : dualWeights B A k ≠ 0) (r : ℝ) :
    Real.log ‖WithLp.toLp 2 (simplexVertex B A k)‖ < r ↔
      ‖WithLp.toLp 2 (simplexVertex B A k)‖ < Real.exp r :=
  Real.log_lt_iff_lt_exp (norm_simplexVertex_pos hd)

/-- Logarithmic-vertex formulation of `log_abs_scaledDualDet_roundDB_error_le` matching the
hypothesis $\max_k \ln \|v_k\|_2 < 4 L$ (`arXiv:2101.00101v2`, Section 3). -/
theorem log_abs_scaledDualDet_roundDB_error_le_of_log_lt {m n l : ℕ} (hn : 3 ≤ n)
    (hnl : n < 2 ^ l) (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l) {B B_tilde : Matrix (Fin n) (Fin m) ℝ}
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k)
    (hv_log : ∀ k : Fin n,
      Real.log ‖WithLp.toLp 2 (simplexVertex B (intToRealMatrix A) k)‖ <
        4 * ((n * l : ℕ) : ℝ))
    (hB_tilde : ∀ r : Fin n,
      ∑ c : Fin m, |B_tilde r c - dualWeights B (intToRealMatrix A) r * B r c| ≤
        ((2 : ℝ) ^ (16 * (n * l)))⁻¹ * (4 : ℝ) ^ (n * l)) :
    IsUnit (dualMatrix B_tilde (intToRealMatrix A)) ∧
    (∀ k : Fin n, 0 < dualWeights B_tilde (intToRealMatrix A) k) ∧
    abs (Real.log |scaledDualDet B_tilde (intToRealMatrix A)| -
        Real.log |scaledDualDet B (intToRealMatrix A)|) ≤
      1 / (2304 * (n : ℝ) ^ 3) :=
  log_abs_scaledDualDet_roundDB_error_le hn hnl A hA hC hd
    (fun k ↦ (log_norm_simplexVertex_lt_iff (hd k).ne' _).mp (hv_log k)) hB_tilde

/-- Simultaneous $O(l)$-digit rounding of $t$ and $O(L)$-digit post-step rounding of $D' B'$:
when the intermediate matrix $B_1 = \mathrm{stepMatrix}(B, A, i, j, \tilde{s})$ satisfies
$\|v_k(B_1)\|_2 < \exp(4 L)$ and $\sum b(B_1) \le 4^L$, rounding $t$ within relative error
$1 / (64 n^3)$ and then rounding $D_1 B_1$ within relative error $2^{-16 L}$ preserves
$\ln|\det(\tilde{D}\tilde{C})| - \ln|\det(D C)| > \frac{1}{2 n^2} + \frac{1}{2304 n^3}$. -/
theorem log_abs_scaledDualDet_rounded_step_after_gt {m n l : ℕ} (hn : 3 ≤ n) (hnl : n < 2 ^ l)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    {B B_tilde : Matrix (Fin n) (Fin m) ℝ} (hB : ∀ r c, 0 ≤ B r c)
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k)
    {i : Fin m} {j : Fin n} {t_tilde : ℝ}
    (hav_pos : 0 < (intToRealMatrix A) i ⬝ᵥ simplexVertex B (intToRealMatrix A) j)
    (hav_sum : (intToRealMatrix A) i ⬝ᵥ simplexVertexSum B (intToRealMatrix A) ≤ 0)
    (hav_max : ∀ k : Fin n,
      (intToRealMatrix A) i ⬝ᵥ simplexVertex B (intToRealMatrix A) k ≤
        (intToRealMatrix A) i ⬝ᵥ simplexVertex B (intToRealMatrix A) j)
    (ht : |t_tilde - stepScale B (intToRealMatrix A) i j ((n : ℝ) - 1)| ≤
      stepScale B (intToRealMatrix A) i j ((n : ℝ) - 1) / (64 * (n : ℝ) ^ 3))
    (hv1 : ∀ k : Fin n,
      let s_tilde := Real.sqrt (1 + t_tilde /
        ((intToRealMatrix A) i ⬝ᵥ simplexVertex B (intToRealMatrix A) j))
      ‖WithLp.toLp 2 (simplexVertex (stepMatrix B (intToRealMatrix A) i j s_tilde)
        (intToRealMatrix A) k)‖ < Real.exp (4 * ((n * l : ℕ) : ℝ)))
    (hb1_le : let s_tilde := Real.sqrt (1 + t_tilde /
        ((intToRealMatrix A) i ⬝ᵥ simplexVertex B (intToRealMatrix A) j))
      ∑ c : Fin m, primalMultiplier (stepMatrix B (intToRealMatrix A) i j s_tilde)
        (intToRealMatrix A) c ≤ (4 : ℝ) ^ (n * l))
    (h_entry : let s_tilde := Real.sqrt (1 + t_tilde /
        ((intToRealMatrix A) i ⬝ᵥ simplexVertex B (intToRealMatrix A) j))
      let B1 := stepMatrix B (intToRealMatrix A) i j s_tilde
      ∀ r c, |B_tilde r c - dualWeights B1 (intToRealMatrix A) r * B1 r c| ≤
        ((2 : ℝ) ^ (16 * (n * l)))⁻¹ * (dualWeights B1 (intToRealMatrix A) r * B1 r c)) :
    (∀ r c, 0 ≤ B_tilde r c) ∧
    IsUnit (dualMatrix B_tilde (intToRealMatrix A)) ∧
    (∀ k : Fin n, 0 < dualWeights B_tilde (intToRealMatrix A) k) ∧
    Real.log |scaledDualDet B (intToRealMatrix A)| + 1 / (2 * (n : ℝ) ^ 2) +
        1 / (2304 * (n : ℝ) ^ 3) <
      Real.log |scaledDualDet B_tilde (intToRealMatrix A)| := by
  set AR : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  set s_tilde : ℝ := Real.sqrt (1 + t_tilde / (AR i ⬝ᵥ simplexVertex B AR j))
  set B1 : Matrix (Fin n) (Fin m) ℝ := stepMatrix B AR i j s_tilde
  have hstep := log_gainFactor_rounded_stepScale_gt hn hC hav_pos hav_sum hav_max
    (fun k ↦ (hd k).ne') ht
  rcases hstep with ⟨_, _, hs_abs, hgain⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h64 : (576 : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith
  have hinv : 1 / (64 * (n : ℝ) ^ 2) ≤ 1 / 576 :=
    one_div_le_one_div_of_le (by norm_num) h64
  have hs_lo : 1 < s_tilde := by linarith [(abs_le.mp hs_abs).1]
  have habs : 1 < |s_tilde| := lt_of_lt_of_le hs_lo (le_abs_self _)
  have hB1 : ∀ r c, 0 ≤ B1 r c := fun r c ↦ stepMatrix_nonneg hB hs_lo (hd j) hav_pos r c
  have hC1 : IsUnit (dualMatrix B1 AR) :=
    isUnit_dualMatrix_step hC habs (hd j).ne' hav_pos.ne'
  have hd1 : ∀ k : Fin n, 0 < dualWeights B1 AR k := fun k ↦
    dualWeights_step_pos hC hs_lo (hd j).ne' hav_pos (hd k) (hav_max k)
  have hlam_pos : 0 < gainFactor B AR i j s_tilde :=
    gainFactor_pos hC hs_lo hav_pos hav_sum hav_max (fun k ↦ (hd k).ne')
  have hdetB_pos : 0 < |scaledDualDet B AR| := by
    rw [abs_pos, scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd k).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have hstep_det : Real.log |scaledDualDet B AR| + 1 / (2 * (n : ℝ) ^ 2) +
      1 / (1152 * (n : ℝ) ^ 3) < Real.log |scaledDualDet B1 AR| := by
    rw [abs_scaledDualDet_step_eq hC hlam_pos (fun k ↦ (hd k).ne'),
      Real.log_mul hlam_pos.ne' hdetB_pos.ne']
    linarith
  obtain ⟨hBt_nn, hCt, hdt, herr⟩ :=
    log_abs_scaledDualDet_roundDB_entrywise_le hn hnl A hA hB1 hC1 hd1 hv1 hb1_le h_entry
  refine ⟨hBt_nn, hCt, hdt, ?_⟩
  have hlo : -(1 / (2304 * (n : ℝ) ^ 3)) ≤
      Real.log |scaledDualDet B_tilde AR| - Real.log |scaledDualDet B1 AR| :=
    (abs_le.mp herr).1
  have h1152 : (1 : ℝ) / (1152 * (n : ℝ) ^ 3) - 1 / (2304 * (n : ℝ) ^ 3) =
      1 / (2304 * (n : ℝ) ^ 3) := by ring
  linarith

/-- Pre-step $O(L)$-digit rounding of $D B$ followed by an $O(l)$-digit rounded step: when
$\max_k \|v_k(B)\|_2 < \exp(4 L)$ and $\sum b(B) \le 4^L$, rounding $D B \mapsto \tilde{B}$ to
relative precision $2^{-16 L}$ and then executing one $O(l)$-rounded DMA step $\tilde{B} \mapsto B'$
preserves $\ln|\det(D' C')| - \ln|\det(D C)| > \frac{1}{2 n^2} + \frac{1}{2304 n^3}$. -/
theorem log_abs_scaledDualDet_rounded_step_before_gt {m n l : ℕ} (hn : 3 ≤ n) (hnl : n < 2 ^ l)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    {B B_tilde : Matrix (Fin n) (Fin m) ℝ} (hB : ∀ r c, 0 ≤ B r c)
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k)
    (hv : ∀ k : Fin n,
      ‖WithLp.toLp 2 (simplexVertex B (intToRealMatrix A) k)‖ <
        Real.exp (4 * ((n * l : ℕ) : ℝ)))
    (hb_le : ∑ c : Fin m, primalMultiplier B (intToRealMatrix A) c ≤ (4 : ℝ) ^ (n * l))
    (h_entry : ∀ r c,
      |B_tilde r c - dualWeights B (intToRealMatrix A) r * B r c| ≤
        ((2 : ℝ) ^ (16 * (n * l)))⁻¹ * (dualWeights B (intToRealMatrix A) r * B r c))
    {i : Fin m} {j : Fin n} {t_tilde : ℝ}
    (hav_pos : 0 < (intToRealMatrix A) i ⬝ᵥ simplexVertex B_tilde (intToRealMatrix A) j)
    (hav_sum : (intToRealMatrix A) i ⬝ᵥ simplexVertexSum B_tilde (intToRealMatrix A) ≤ 0)
    (hav_max : ∀ k : Fin n,
      (intToRealMatrix A) i ⬝ᵥ simplexVertex B_tilde (intToRealMatrix A) k ≤
        (intToRealMatrix A) i ⬝ᵥ simplexVertex B_tilde (intToRealMatrix A) j)
    (ht : |t_tilde - stepScale B_tilde (intToRealMatrix A) i j ((n : ℝ) - 1)| ≤
      stepScale B_tilde (intToRealMatrix A) i j ((n : ℝ) - 1) / (64 * (n : ℝ) ^ 3)) :
    let s_tilde := Real.sqrt (1 + t_tilde /
      ((intToRealMatrix A) i ⬝ᵥ simplexVertex B_tilde (intToRealMatrix A) j))
    let B' := stepMatrix B_tilde (intToRealMatrix A) i j s_tilde
    (∀ r c, 0 ≤ B' r c) ∧
    IsUnit (dualMatrix B' (intToRealMatrix A)) ∧
    (∀ k : Fin n, 0 < dualWeights B' (intToRealMatrix A) k) ∧
    Real.log |scaledDualDet B (intToRealMatrix A)| + 1 / (2 * (n : ℝ) ^ 2) +
        1 / (2304 * (n : ℝ) ^ 3) <
      Real.log |scaledDualDet B' (intToRealMatrix A)| := by
  intro s_tilde B'
  set AR : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  obtain ⟨hBt_nn, hCt, hdt, herr⟩ :=
    log_abs_scaledDualDet_roundDB_entrywise_le hn hnl A hA hB hC hd hv hb_le h_entry
  obtain ⟨_, _, hs_abs, hgain⟩ := log_gainFactor_rounded_stepScale_gt hn hCt hav_pos hav_sum hav_max
    (fun k ↦ (hdt k).ne') ht
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h64 : (576 : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith
  have hinv : 1 / (64 * (n : ℝ) ^ 2) ≤ 1 / 576 :=
    one_div_le_one_div_of_le (by norm_num) h64
  have hs_lo : 1 < s_tilde := by linarith [(abs_le.mp hs_abs).1]
  have habs : 1 < |s_tilde| := lt_of_lt_of_le hs_lo (le_abs_self _)
  have hB' : ∀ r c, 0 ≤ B' r c := fun r c ↦ stepMatrix_nonneg hBt_nn hs_lo (hdt j) hav_pos r c
  have hC' : IsUnit (dualMatrix B' AR) :=
    isUnit_dualMatrix_step hCt habs (hdt j).ne' hav_pos.ne'
  have hd' : ∀ k : Fin n, 0 < dualWeights B' AR k := fun k ↦
    dualWeights_step_pos hCt hs_lo (hdt j).ne' hav_pos (hdt k) (hav_max k)
  have hlam_pos : 0 < gainFactor B_tilde AR i j s_tilde :=
    gainFactor_pos hCt hs_lo hav_pos hav_sum hav_max (fun k ↦ (hdt k).ne')
  have hdetBt_pos : 0 < |scaledDualDet B_tilde AR| := by
    rw [abs_pos, scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hdt k).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp hCt).ne_zero
  have hstep_det : Real.log |scaledDualDet B_tilde AR| + 1 / (2 * (n : ℝ) ^ 2) +
      1 / (1152 * (n : ℝ) ^ 3) < Real.log |scaledDualDet B' AR| := by
    rw [show scaledDualDet B' AR = gainFactor B_tilde AR i j s_tilde * scaledDualDet B_tilde AR
      from scaledDualDet_step_eq hCt i j s_tilde (fun k ↦ (hdt k).ne'),
      abs_mul, abs_of_pos hlam_pos, Real.log_mul hlam_pos.ne' hdetBt_pos.ne']
    linarith
  have hlo : -(1 / (2304 * (n : ℝ) ^ 3)) ≤
      Real.log |scaledDualDet B_tilde AR| - Real.log |scaledDualDet B AR| :=
    (abs_le.mp herr).1
  have h1152 : (1 : ℝ) / (1152 * (n : ℝ) ^ 3) - 1 / (2304 * (n : ℝ) ^ 3) =
      1 / (2304 * (n : ℝ) ^ 3) := by ring
  refine ⟨hB', hC', hd', ?_⟩
  linarith

/-! ### Rational vs Real Feasibility and Rational Simplex Center -/

/-- Exact equivalence between rational and real strict feasibility for any integer constraint
matrix $A \in \mathbb{Z}^{m \times n}$. -/
theorem exists_rat_mulVec_pos_iff_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (∃ x : Fin n → ℚ, ∀ i : Fin m, 0 < ((A.map Int.cast : Matrix (Fin m) (Fin n) ℚ) *ᵥ x) i) ↔
      (∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (intToRealMatrix A *ᵥ x) i) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ (x j : ℝ), fun i ↦ ?_⟩
    have hcast : (intToRealMatrix A *ᵥ (fun j ↦ (x j : ℝ))) i =
        ((((A.map Int.cast : Matrix (Fin m) (Fin n) ℚ) *ᵥ x) i : ℚ) : ℝ) := by
      simp [intToRealMatrix_apply, Matrix.mulVec, dotProduct]
    rw [hcast]
    exact_mod_cast hx i
  · rintro ⟨x, hx⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
      let δ : ℝ := Finset.univ.inf' hne fun i : Fin m ↦ (intToRealMatrix A *ᵥ x) i
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hx i
      let M_A : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin n, |(A i j : ℝ)|
      have hM_pos : 0 < M_A := by
        have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, |(A i j : ℝ)| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      let eps : ℝ := δ / (2 * M_A)
      have heps_pos : 0 < eps := by positivity
      have hex_q : ∀ j : Fin n, ∃ q : ℚ, |((q : ℝ) - x j)| < eps := fun j ↦ by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x j - eps < x j + eps by linarith)
        refine ⟨q, abs_lt.mpr ⟨?_, ?_⟩⟩
        · linarith
        · linarith
      choose q hq using hex_q
      refine ⟨q, fun i ↦ ?_⟩
      have hdiff : |(intToRealMatrix A *ᵥ (fun j ↦ (q j : ℝ))) i -
          (intToRealMatrix A *ᵥ x) i| < δ := by
        have hid : (intToRealMatrix A *ᵥ (fun j ↦ (q j : ℝ))) i -
            (intToRealMatrix A *ᵥ x) i =
            ∑ j : Fin n, (A i j : ℝ) * ((q j : ℝ) - x j) := by
          simp [Matrix.mulVec, dotProduct, intToRealMatrix_apply, ← Finset.sum_sub_distrib,
            ← mul_sub]
        have htri : |∑ j : Fin n, (A i j : ℝ) * ((q j : ℝ) - x j)| ≤
            (∑ j : Fin n, |(A i j : ℝ)|) * eps := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hq j).le (abs_nonneg _)
        have hrow_lt : (∑ j : Fin n, |(A i j : ℝ)|) * eps < δ := by
          have hrow_le : ∑ j : Fin n, |(A i j : ℝ)| ≤ ∑ r : Fin m, ∑ j : Fin n, |(A r j : ℝ)| :=
            Finset.single_le_sum (f := fun r : Fin m ↦ ∑ j : Fin n, |(A r j : ℝ)|)
              (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          have hrow_lt_M : ∑ j : Fin n, |(A i j : ℝ)| < M_A := by
            dsimp [M_A]
            linarith
          calc
            (∑ j : Fin n, |(A i j : ℝ)|) * eps ≤ M_A * (δ / (2 * M_A)) :=
              mul_le_mul_of_nonneg_right hrow_lt_M.le heps_pos.le
            _ = δ / 2 := by field_simp [hM_pos.ne']
            _ < δ := by linarith
        rw [hid]
        exact htri.trans_lt hrow_lt
      have hδ_le : δ ≤ (intToRealMatrix A *ᵥ x) i := Finset.inf'_le _ (Finset.mem_univ i)
      have hreal_pos : 0 < (intToRealMatrix A *ᵥ (fun j ↦ (q j : ℝ))) i := by
        linarith [(abs_lt.mp hdiff).1]
      have hcast : (intToRealMatrix A *ᵥ (fun j ↦ (q j : ℝ))) i =
          ((((A.map Int.cast : Matrix (Fin m) (Fin n) ℚ) *ᵥ q) i : ℚ) : ℝ) := by
        simp [intToRealMatrix_apply, Matrix.mulVec, dotProduct]
      rw [hcast] at hreal_pos
      exact_mod_cast hreal_pos

/-- Exact rational barycenter corresponding to a rational selector matrix `B_q : Matrix _ _ ℚ`. -/
noncomputable def simplexCenterRat {m n : ℕ} (B_q : Matrix (Fin n) (Fin m) ℚ)
    (A : Matrix (Fin m) (Fin n) ℤ) : Fin n → ℚ :=
  let A_q : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
  let B₀_q : Matrix (Fin n) (Fin m) ℚ :=
    Matrix.of fun k i ↦ if (k : ℕ) = (i : ℕ) then 1 else 0
  let u_q : Fin n → ℚ := (fun _ : Fin n ↦ 1) ᵥ* (B₀_q * A_q)
  let V_q : Matrix (Fin n) (Fin n) ℚ := (B_q * A_q)⁻¹
  let d_q : Fin n → ℚ := u_q ᵥ* V_q
  ((n + 1 : ℚ))⁻¹ • ∑ k : Fin n, (d_q k)⁻¹ • V_q.col k

theorem simplexCenterRat_def {m n : ℕ} (B_q : Matrix (Fin n) (Fin m) ℚ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    simplexCenterRat B_q A =
      let A_q : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
      let B₀_q : Matrix (Fin n) (Fin m) ℚ :=
        Matrix.of fun k i ↦ if (k : ℕ) = (i : ℕ) then 1 else 0
      let u_q : Fin n → ℚ := (fun _ : Fin n ↦ 1) ᵥ* (B₀_q * A_q)
      let V_q : Matrix (Fin n) (Fin n) ℚ := (B_q * A_q)⁻¹
      let d_q : Fin n → ℚ := u_q ᵥ* V_q
      ((n + 1 : ℚ))⁻¹ • ∑ k : Fin n, (d_q k)⁻¹ • V_q.col k := by rfl

/-- When `B_q` is a rational matrix with nonsingular `dualMatrix (B_q.map Rat.cast) A`, casting
`simplexCenterRat B_q A` to `ℝ` equals `simplexCenter (B_q.map Rat.cast) (intToRealMatrix A)`. -/
theorem simplexCenterRat_cast_eq {m n : ℕ} (B_q : Matrix (Fin n) (Fin m) ℚ)
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hC : IsUnit (dualMatrix (B_q.map Rat.cast) (intToRealMatrix A))) :
    (fun j ↦ (simplexCenterRat B_q A j : ℝ)) =
      simplexCenter (B_q.map Rat.cast) (intToRealMatrix A) := by
  let A_q : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
  let B₀_q : Matrix (Fin n) (Fin m) ℚ := Matrix.of fun k i ↦ if (k : ℕ) = (i : ℕ) then 1 else 0
  let C_q : Matrix (Fin n) (Fin n) ℚ := B_q * A_q
  have hC_map : C_q.map Rat.cast = dualMatrix (B_q.map Rat.cast) (intToRealMatrix A) := by
    ext r c
    simp [C_q, A_q, dualMatrix_apply, Matrix.mul_apply, intToRealMatrix_apply]
  have hC_q_det : C_q.det ≠ 0 := by
    intro hz
    apply ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
    have hdet_eq : (C_q.det : ℝ) = (C_q.map Rat.cast).det := by
      simpa [RingHom.mapMatrix_apply] using (Rat.castHom ℝ).map_det C_q
    rw [← hC_map, ← hdet_eq, hz]
    simp
  have hC_q_unit : IsUnit C_q := (Matrix.isUnit_iff_isUnit_det C_q).mpr (Ne.isUnit hC_q_det)
  have hinv_map : (C_q⁻¹).map (Rat.cast : ℚ → ℝ) =
      invDualMatrix (B_q.map Rat.cast) (intToRealMatrix A) := by
    rw [invDualMatrix_def]
    symm
    refine Matrix.inv_eq_right_inv ?_
    have hmul_map : C_q.map (Rat.cast : ℚ → ℝ) * (C_q⁻¹).map (Rat.cast : ℚ → ℝ) =
        (C_q * C_q⁻¹).map (Rat.cast : ℚ → ℝ) := by
      ext r c
      simp [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]
    rw [← hC_map, hmul_map,
      Matrix.mul_nonsing_inv C_q ((Matrix.isUnit_iff_isUnit_det _).mp hC_q_unit)]
    ext r c
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · simp
    · simp
  have hu_map : (fun j ↦ (((fun _ : Fin n ↦ (1 : ℚ)) ᵥ* (B₀_q * A_q)) j : ℝ)) =
      leadingRowSum (intToRealMatrix A) := by
    ext j
    rw [leadingRowSum_def, Matrix.vecMul, dotProduct, Rat.cast_sum]
    rw [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Rat.cast_mul, Rat.cast_one, one_mul, one_mul]
    simp only [B₀_q, A_q, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
      initialSelector_apply, intToRealMatrix_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp
    · simp
  have hd_map : (fun k ↦ ((((fun _ : Fin n ↦ (1 : ℚ)) ᵥ* (B₀_q * A_q)) ᵥ* C_q⁻¹) k : ℝ)) =
      dualWeights (B_q.map Rat.cast) (intToRealMatrix A) := by
    ext k
    rw [Matrix.vecMul, dotProduct, Rat.cast_sum]
    rw [dualWeights_def, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Rat.cast_mul]
    have hu_r : ((((fun _ : Fin n ↦ (1 : ℚ)) ᵥ* (B₀_q * A_q)) r : ℚ) : ℝ) =
        leadingRowSum (intToRealMatrix A) r := congrFun hu_map r
    have hinv_rk : ((C_q⁻¹ r k : ℚ) : ℝ) =
        invDualMatrix (B_q.map Rat.cast) (intToRealMatrix A) r k := by
      rw [← hinv_map]
      rfl
    rw [hu_r, hinv_rk]
  dsimp only [A_q, B₀_q, C_q] at hd_map hinv_map
  ext j
  rw [simplexCenterRat_def, simplexCenter_def, simplexVertexSum_def]
  dsimp only
  simp only [simplexVertex_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Matrix.col_apply, Rat.cast_mul, Rat.cast_inv, Rat.cast_sum, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd_k : ((((fun _ : Fin n ↦ (1 : ℚ)) ᵥ*
        ((Matrix.of fun (k : Fin n) (i : Fin m) ↦
          if (k : ℕ) = (i : ℕ) then (1 : ℚ) else 0) * A.map (Int.cast : ℤ → ℚ))) ᵥ*
        (B_q * A.map (Int.cast : ℤ → ℚ))⁻¹) k : ℝ) =
      dualWeights (B_q.map Rat.cast) (intToRealMatrix A) k := congrFun hd_map k
  have hinv_jk : (((B_q * A.map (Int.cast : ℤ → ℚ))⁻¹ j k : ℚ) : ℝ) =
      invDualMatrix (B_q.map Rat.cast) (intToRealMatrix A) j k := by
    rw [← hinv_map]
    rfl
  rw [hd_k, hinv_jk]

/-! ### Unconditional Dual Multiplier Positivity and End-to-End DMA Termination -/

/-- Whenever `1 ≤ n` and both $B^o A$ and $C = B A$ are invertible with $B \ge \mathbf{0}$ and
$d > \mathbf{0}$, the multiplier sum $b \cdot \mathbf{1} = \sum_i (d B)_i$ is strictly positive. -/
theorem primalMultiplier_sum_pos {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hC₀ : IsUnit (dualMatrix (initialSelector n m) A))
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : ∀ r c, 0 ≤ B r c)
    (hC : IsUnit (dualMatrix B A)) (hd : ∀ k : Fin n, 0 < dualWeights B A k) :
    0 < ∑ i : Fin m, primalMultiplier B A i := by
  have hb_nonneg : ∀ i : Fin m, 0 ≤ primalMultiplier B A i := fun i ↦ by
    rw [primalMultiplier_def, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd k).le (hB k i)
  have hb_ne : primalMultiplier B A ≠ 0 := by
    intro hb0
    have hu0 : leadingRowSum A = 0 := by
      rw [← primalMultiplier_vecMul_eq hC, hb0, Matrix.zero_vecMul]
    have hdet₀ : IsUnit (dualMatrix (initialSelector n m) A).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hC₀
    have hone0 : (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
      calc
        (fun _ : Fin n ↦ (1 : ℝ))
            = ((fun _ : Fin n ↦ (1 : ℝ)) ᵥ* dualMatrix (initialSelector n m) A) ᵥ*
                (dualMatrix (initialSelector n m) A)⁻¹ := by
              rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet₀, Matrix.vecMul_one]
        _ = leadingRowSum A ᵥ* (dualMatrix (initialSelector n m) A)⁻¹ := by
              rw [leadingRowSum_def, dualMatrix_def]
        _ = 0 := by rw [hu0, Matrix.zero_vecMul]
    have h0 := congrFun hone0 ⟨0, hn⟩
    norm_num at h0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb_ne
  have hi₀_pos : 0 < primalMultiplier B A i₀ := lt_of_le_of_ne (hb_nonneg i₀) (Ne.symm hi₀)
  exact Finset.sum_pos' (fun i _ ↦ hb_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩

/-- **End-to-end DMA termination ($O(n^3 L)$ steps).** For any $m \times n$ integer matrix $A$ with
$3 \le n < 2^l$, $n \le m$, $|A_{r,c}| < 2^l$, $L = n l$, and linearly independent leading $n$ rows,
iterating standard DMA steps from $B^o$ terminates within $T \le 2 n^2 (2 n + 3) L$ steps with
either a feasible barycenter (and rational solution to $A x > \mathbf{0}$) or a terminal
inconsistency state—either $b_T \cdot \mathbf{1} > 4^L$ or a constraint cutting off every vertex
of $\triangleleft^{B_T}$ with no valid DMA step from $B_T$—together with an exact dual certificate
$b \ge \mathbf{0}$, $b \ne \mathbf{0}$, $b A = \mathbf{0}$ proving rational inconsistency. -/
theorem dma_terminates {m n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    (hC₀ : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A))) :
    ∃ (T : ℕ) (Bseq : ℕ → Matrix (Fin n) (Fin m) ℝ),
      T ≤ 2 * n ^ 2 * (2 * n + 3) * (n * l) ∧
      IsDmaRun (intToRealMatrix A) T Bseq ∧
      (((∀ i : Fin m, 0 < (intToRealMatrix A *ᵥ simplexCenter (Bseq T) (intToRealMatrix A)) i) ∧
        (∃ x : Fin n → ℚ, ∀ i : Fin m,
          0 < ((A.map Int.cast : Matrix (Fin m) (Fin n) ℚ) *ᵥ x) i)) ∨
       (((4 : ℝ) ^ (n * l) < ∑ r : Fin m, primalMultiplier (Bseq T) (intToRealMatrix A) r ∨
         ((∃ i : Fin m, ∀ k : Fin n,
             intToRealMatrix A i ⬝ᵥ simplexVertex (Bseq T) (intToRealMatrix A) k ≤ 0) ∧
          ¬ ∃ B', IsDmaStep (intToRealMatrix A) (Bseq T) B')) ∧
        (∃ b : Fin m → ℝ, (∀ i : Fin m, 0 ≤ b i) ∧ b ≠ 0 ∧ b ᵥ* intToRealMatrix A = 0) ∧
        (¬ ∃ x : Fin n → ℚ, ∀ i : Fin m,
          0 < ((A.map Int.cast : Matrix (Fin m) (Fin n) ℚ) *ᵥ x) i))) := by
  classical
  set AR : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  let dmaNext : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ := fun B ↦
    if (∀ r c, 0 ≤ B r c) ∧ IsUnit (dualMatrix B AR) ∧
        (∀ k : Fin n, 0 < dualWeights B AR k) ∧
        ¬ ∀ i : Fin m, 0 < (AR *ᵥ simplexCenter B AR) i then
      if hp : ∃ (i : Fin m) (j : Fin n),
          AR i ⬝ᵥ simplexVertexSum B AR ≤ 0 ∧
          (∀ k : Fin n, AR i ⬝ᵥ simplexVertex B AR k ≤ AR i ⬝ᵥ simplexVertex B AR j) ∧
          0 < AR i ⬝ᵥ simplexVertex B AR j then
        stepMatrix B AR hp.choose hp.choose_spec.choose ((n : ℝ) - 1)
      else B
    else B
  let Bseq : ℕ → Matrix (Fin n) (Fin m) ℝ :=
    Nat.rec (initialSelector n m) (fun _ B ↦ dmaNext B)
  let Pivotable : Matrix (Fin n) (Fin m) ℝ → Prop := fun B ↦
    ∃ (i : Fin m) (j : Fin n),
      AR i ⬝ᵥ simplexVertexSum B AR ≤ 0 ∧
      (∀ k : Fin n, AR i ⬝ᵥ simplexVertex B AR k ≤ AR i ⬝ᵥ simplexVertex B AR j) ∧
      0 < AR i ⬝ᵥ simplexVertex B AR j
  let Stopped : ℕ → Prop := fun t ↦
    (∀ i : Fin m, 0 < (AR *ᵥ simplexCenter (Bseq t) AR) i) ∨
    ¬ Pivotable (Bseq t) ∨
    (4 : ℝ) ^ (n * l) < ∑ r : Fin m, primalMultiplier (Bseq t) AR r
  have hvalid : ∀ t : ℕ, (∀ s < t, ¬ Stopped s) → IsDmaRun AR t Bseq := by
    intro t
    induction t with
    | zero =>
      intro _
      exact isDmaRun_iff.mpr ⟨rfl, fun s hs ↦ absurd hs (Nat.not_lt_zero s)⟩
    | succ t ih =>
      intro ht
      have hrun_t : IsDmaRun AR t Bseq := ih fun s hs ↦ ht s (Nat.lt_succ_of_lt hs)
      refine isDmaRun_iff.mpr ⟨rfl, fun s hs ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs_lt | rfl
      · exact (isDmaRun_iff.mp hrun_t).2 s hs_lt
      · obtain ⟨hCs, hds, hBs⟩ := isDmaRun_invariants hC₀ hrun_t s (le_refl s)
        have hns : ¬ Stopped s := ht s (Nat.lt_succ_self s)
        have hnot_center : ¬ ∀ i : Fin m, 0 < (AR *ᵥ simplexCenter (Bseq s) AR) i :=
          fun hc ↦ hns (Or.inl hc)
        have hpiv : Pivotable (Bseq s) := by
          by_contra hnp
          exact hns (Or.inr (Or.inl hnp))
        have hcond : (∀ r c, 0 ≤ Bseq s r c) ∧ IsUnit (dualMatrix (Bseq s) AR) ∧
            (∀ k : Fin n, 0 < dualWeights (Bseq s) AR k) ∧
            ¬ ∀ i : Fin m, 0 < (AR *ᵥ simplexCenter (Bseq s) AR) i :=
          ⟨hBs, hCs, hds, hnot_center⟩
        have hstep_eq : Bseq (s + 1) =
            stepMatrix (Bseq s) AR hpiv.choose hpiv.choose_spec.choose ((n : ℝ) - 1) := by
          change dmaNext (Bseq s) = _
          dsimp only [dmaNext]
          rw [ite_eq_left hcond, dite_eq_left hpiv]
        obtain ⟨hav_sum, hav_max, hav_pos⟩ := hpiv.choose_spec.choose_spec
        have hs_gt : (1 : ℝ) < (n : ℝ) - 1 := by
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        refine isDmaStep_iff.mpr ⟨hpiv.choose, hpiv.choose_spec.choose, (n : ℝ) - 1,
          hs_gt, le_rfl, ?_, hav_pos, hav_sum, hav_max, hstep_eq⟩
        have hnonneg : 0 ≤ 1 / (8 * (n : ℝ) ^ 2) := by positivity
        linarith
  have hA_int : ∀ (r : Fin m) (c : Fin n), |A r c| < (2 : ℤ) ^ l := fun r c ↦ by
    have hlt : ((|A r c| : ℤ) : ℝ) < (((2 : ℤ) ^ l : ℤ) : ℝ) := by
      push_cast
      exact hA r c
    exact_mod_cast hlt
  let T_max : ℕ := 2 * n ^ 2 * (2 * n + 3) * (n * l)
  have hstop_le : ∃ t ≤ T_max, Stopped t := by
    by_contra hnone
    push Not at hnone
    have hrun_max : IsDmaRun AR T_max Bseq := hvalid T_max fun s hs ↦ hnone s hs.le
    have hnot_max : ¬ Stopped T_max := hnone T_max (le_refl T_max)
    have hb_le : ∑ r : Fin m, primalMultiplier (Bseq T_max) AR r ≤ (4 : ℝ) ^ (n * l) := by
      by_contra hgt
      push Not at hgt
      exact hnot_max (Or.inr (Or.inr hgt))
    obtain ⟨hCT, hdT, hBT⟩ := isDmaRun_invariants hC₀ hrun_max T_max (le_refl T_max)
    have hb_pos : 0 < ∑ r : Fin m, primalMultiplier (Bseq T_max) AR r :=
      primalMultiplier_sum_pos (by omega) hC₀ hBT hCT hdT
    have hlt := dma_steps_bound_of_primalMultiplier_le hn hl hnl hA_int hC₀ hrun_max hb_pos hb_le
    have heq : (T_max : ℝ) = 2 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 3) * ((n * l : ℕ) : ℝ) := by
      dsimp [T_max]
      push_cast
      ring
    linarith
  have hex_stop : ∃ t : ℕ, Stopped t := by
    rcases hstop_le with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  let T : ℕ := Nat.find hex_stop
  have hT_le : T ≤ T_max := by
    rcases hstop_le with ⟨t, ht_le, ht⟩
    exact (Nat.find_min' hex_stop ht).trans ht_le
  have hrun_T : IsDmaRun AR T Bseq := hvalid T fun s hs ↦ Nat.find_min hex_stop hs
  have hstop_T : Stopped T := Nat.find_spec hex_stop
  obtain ⟨hCT, hdT, hBT⟩ := isDmaRun_invariants hC₀ hrun_T T (le_refl T)
  refine ⟨T, Bseq, hT_le, hrun_T, ?_⟩
  rcases hstop_T with hcenter | hnpiv | hb_gt
  · exact Or.inl ⟨hcenter,
      (exists_rat_mulVec_pos_iff_real A).mpr ⟨simplexCenter (Bseq T) AR, hcenter⟩⟩
  · by_cases hcenter : ∀ i : Fin m, 0 < (AR *ᵥ simplexCenter (Bseq T) AR) i
    · exact Or.inl ⟨hcenter,
        (exists_rat_mulVec_pos_iff_real A).mpr ⟨simplexCenter (Bseq T) AR, hcenter⟩⟩
    · have hdual : ∃ b : Fin m → ℝ, (∀ i : Fin m, 0 ≤ b i) ∧ b ≠ 0 ∧ b ᵥ* AR = 0 := by
        rcases exists_pivot_or_inconsistent_of_center_not_feasible hBT hCT hdT hcenter with
          hpiv | hdual
        · exact False.elim (hnpiv hpiv)
        · exact hdual
      have hsep : ∃ i : Fin m, ∀ k : Fin n,
          AR i ⬝ᵥ simplexVertex (Bseq T) AR k ≤ 0 := by
        push Not at hcenter
        obtain ⟨i, hi_le⟩ := hcenter
        have hsum_le : AR i ⬝ᵥ simplexVertexSum (Bseq T) AR ≤ 0 := by
          rw [simplexCenter_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hi_le
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          exact nonpos_of_mul_nonpos_right hi_le (inv_pos.mpr hn1)
        have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
        obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
          (fun k : Fin n ↦ AR i ⬝ᵥ simplexVertex (Bseq T) AR k) huniv
        have hj_nonpos : AR i ⬝ᵥ simplexVertex (Bseq T) AR j ≤ 0 := by
          by_contra hj_pos
          push Not at hj_pos
          exact hnpiv ⟨i, j, hsum_le, fun k ↦ hj_max k (Finset.mem_univ k), hj_pos⟩
        exact ⟨i, fun k ↦ (hj_max k (Finset.mem_univ k)).trans hj_nonpos⟩
      have hnostep : ¬ ∃ B', IsDmaStep AR (Bseq T) B' := by
        rintro ⟨B', hstep⟩
        rcases isDmaStep_iff.mp hstep with ⟨i, j, s, _, _, _, hav_pos, hav_sum, hav_max, _⟩
        exact hnpiv ⟨i, j, hav_sum, hav_max, hav_pos⟩
      refine Or.inr ⟨Or.inr ⟨hsep, hnostep⟩, hdual, ?_⟩
      intro hrat
      exact ((inconsistent_iff_exists_nonneg_dual AR).mpr hdual)
        ((exists_rat_mulVec_pos_iff_real A).mp hrat)
  · have hb_nonneg : ∀ i : Fin m, 0 ≤ primalMultiplier (Bseq T) AR i := fun i ↦ by
      rw [primalMultiplier_def, Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hdT k).le (hBT k i)
    have hincons : ¬ ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (AR *ᵥ x) i :=
      inconsistent_of_primalMultiplier_gt A hA (by omega) hnl hnm hC₀ hCT hb_nonneg hb_gt
    refine Or.inr ⟨Or.inl hb_gt, (inconsistent_iff_exists_nonneg_dual AR).mp hincons, ?_⟩
    intro hrat
    exact hincons ((exists_rat_mulVec_pos_iff_real A).mp hrat)

end Papers.arxiv_2101_00101
