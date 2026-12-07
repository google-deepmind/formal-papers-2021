module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.CrudeModel
public import Papers.arxiv_2109_10611.ExogConvolution
public import Papers.arxiv_2109_10611.GoodModel
import Papers.arxiv_2109_10611.EstimatorControl
import Papers.arxiv_2109_10611.Setup

/-!
# Section IV: Good/Bad Timeline Predicate and Short-Horizon Crude Bounds

This module formalizes the good-set/bad-set decomposition `isGoodPoint` (line 1559), the bad-set
norm bound `norm_regressorVec_le_of_not_isGoodPoint`, finite-step crude-model
iteration bounds for `regressorVec` and `augRegressorVec`, and the augmented-to-regressor norm
lifting inequality used at the boundary layers of $S_{\mathrm{good}}$ intervals in Theorem 1 of
Shahab and Miller (`arXiv:2109.10611v2`).

## Main declarations

- `Papers.arxiv_2109_10611.isGoodPoint`: good-set membership predicate
  $\phi(j) \ne 0 \land |\overline{w}(j)|^2 < \mathfrak{v} \|\phi(j)\|^2$ from line 1559.
- `Papers.arxiv_2109_10611.norm_regressorVec_le_of_not_isGoodPoint`: bad-set norm bound
  $\|\phi(j)\| \le \frac{1}{\sqrt{\mathfrak{v}}} |\overline{w}(j)|$.
- `Papers.arxiv_2109_10611.crude_regressorVec_step`,
  `Papers.arxiv_2109_10611.crude_regressorVec_short_bound`,
  `Papers.arxiv_2109_10611.crude_augRegressorVec_short_bound`: finite-horizon crude-model
  bounds on $\|\phi(s + K)\|$ and $\|\overline{\phi}(s + K)\|$.
- `Papers.arxiv_2109_10611.norm_augRegressorVec_le_sum_future`: augmented-to-regressor norm
  bound $\|\overline{\phi}(k)\| \le (1 + \sqrt{n'(d+1)}) \sum_{q=0}^{d+1} \|\phi(k+q)\| +
  \sqrt{n'(d+1)} C_y (1/\lambda)^{d+1} \mathrm{exogConvSum}(r, w, t_0, k + d + 1, \lambda)$.

## Source correspondence

- Section IV, Proof of Theorem 1 (lines 1550–1671, 1766–1835):
  `Papers.arxiv_2109_10611.isGoodPoint`,
  `Papers.arxiv_2109_10611.norm_regressorVec_le_of_not_isGoodPoint`,
  `Papers.arxiv_2109_10611.crude_regressorVec_step`,
  `Papers.arxiv_2109_10611.crude_regressorVec_short_bound`,
  `Papers.arxiv_2109_10611.crude_augRegressorVec_short_bound`,
  `Papers.arxiv_2109_10611.norm_augRegressorVec_le_sum_future`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

/-! ### Part 1: Good-Set Run Predicate and Bad-Point Bound -/

/-- Good-set membership predicate $j \in S_{\mathrm{good}}$ from line 1559:
$\phi(j) \ne 0$ and $|\overline{w}(j)|^2 < \mathfrak{v} \|\phi(j)\|^2$. -/
@[expose] def isGoodPoint {n m d n' : ℕ} (ref : RefModelParams n' d) (θ : PlantParams n m)
    (y u w : ℤ → ℝ) (v : ℝ) (j : ℤ) : Prop :=
  regressorVec n m d y u j ≠ 0 ∧
    filteredDisturbance θ ref w j ^ 2 < v * ‖regressorVec n m d y u j‖ ^ 2

/-- On the complement $S_{\mathrm{bad}}$ (`¬ isGoodPoint`), $\|\phi(j)\| \le
\frac{1}{\sqrt{\mathfrak{v}}} |\overline{w}(j)|$. -/
theorem norm_regressorVec_le_of_not_isGoodPoint {n m d n' : ℕ} (ref : RefModelParams n' d)
    (θ : PlantParams n m) (y u w : ℤ → ℝ) {v : ℝ} (hv : 0 < v) (j : ℤ)
    (hbad : ¬isGoodPoint (n := n) (m := m) (d := d) ref θ y u w v j) :
    ‖regressorVec n m d y u j‖ ≤ (1 / Real.sqrt v) * |filteredDisturbance θ ref w j| := by
  by_cases hφ : regressorVec n m d y u j = 0
  · simp only [hφ, norm_zero]
    positivity
  · have hge : v * ‖regressorVec n m d y u j‖ ^ 2 ≤ filteredDisturbance θ ref w j ^ 2 := by
      by_contra hlt
      push Not at hlt
      exact hbad ⟨hφ, hlt⟩
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have hsq : (Real.sqrt v * ‖regressorVec n m d y u j‖) ^ 2 ≤
        (|filteredDisturbance θ ref w j|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv.le, sq_abs]
      exact hge
    have hlin : Real.sqrt v * ‖regressorVec n m d y u j‖ ≤ |filteredDisturbance θ ref w j| := by
      nlinarith [norm_nonneg (regressorVec n m d y u j), abs_nonneg (filteredDisturbance θ ref w j)]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hsqrt_pos]
    linarith

/-! ### Part 2: Finite-Horizon Crude-Model Iteration and Augmented State Lifting -/

/-- One-step crude-model norm bound for the regressor $\phi(t + 1)$. -/
theorem crude_regressorVec_step {n m d n' : ℕ} (hd : 1 ≤ d)
    (θ : PlantParams n m) (ref : RefModelParams n' d)
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (c₁ : ℝ) {t : ℤ}
    (hβ0 : beta0Coord hd (θHat (t + 1)) ≠ 0)
    (hplant : SatisfiesPlant d θ y u w (t + 1))
    (href : SatisfiesRefModel ref yStar r (t + d + 1))
    (hctrl : u (t + 1) = mracControlLaw hd ref y u r (θHat (t + 1)) (t + 1))
    (hA1 : matOpNorm (crudeMatA1 hd θ (θHat (t + 1))) ≤ c₁)
    (hB1 : ‖crudeMatB1 hd (θHat (t + 1))‖ ≤ c₁)
    (hB2 : ‖crudeMatB2 hd θ (θHat (t + 1))‖ ≤ c₁) :
    ‖regressorVec n m d y u (t + 1)‖ ≤
      c₁ * ‖regressorVec n m d y u t‖ +
        c₁ * (|weightedOutput ref yStar (t + d + 1)| + |w (t + 1)|) := by
  rw [regressorVec_add_one_crude hd ref hβ0 hplant href hctrl]
  set vA := matMulVec (crudeMatA1 hd θ (θHat (t + 1))) (regressorVec n m d y u t)
  set vB1 := weightedOutput ref yStar (t + d + 1) • crudeMatB1 hd (θHat (t + 1))
  set vB2 := w (t + 1) • crudeMatB2 hd θ (θHat (t + 1))
  have h1 : ‖vA + vB1 + vB2‖ ≤ ‖vA‖ + ‖vB1‖ + ‖vB2‖ :=
    (norm_add_le (vA + vB1) vB2).trans (add_le_add (norm_add_le vA vB1) le_rfl)
  have hmA : ‖vA‖ ≤ c₁ * ‖regressorVec n m d y u t‖ :=
    (norm_matMulVec_le (crudeMatA1 hd θ (θHat (t + 1))) (regressorVec n m d y u t)).trans
      (mul_le_mul_of_nonneg_right hA1 (norm_nonneg _))
  have hmB1 : ‖vB1‖ ≤ c₁ * |weightedOutput ref yStar (t + d + 1)| := by
    dsimp [vB1]
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hB1 (abs_nonneg _)
  have hmB2 : ‖vB2‖ ≤ c₁ * |w (t + 1)| := by
    dsimp [vB2]
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hB2 (abs_nonneg _)
  linarith

private lemma crude_regressorVec_iter_bound {n m d n' : ℕ}
    (ref : RefModelParams n' d)
    {y yStar u w : ℤ → ℝ}
    {c₁ : ℝ} (hc₁ : 1 ≤ c₁) {t₀ t : ℤ} (ht : t₀ ≤ t)
    (hstep : ∀ s ≥ t₀,
      ‖regressorVec n m d y u (s + 1)‖ ≤
        c₁ * ‖regressorVec n m d y u s‖ +
          c₁ * (|weightedOutput ref yStar (s + d + 1)| + |w (s + 1)|))
    (K : ℕ) :
    ‖regressorVec n m d y u (t + K)‖ ≤
      c₁ ^ K * ‖regressorVec n m d y u t‖ +
        ∑ j ∈ Finset.range K,
          c₁ ^ (K - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)|) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have harg : t + ((K + 1 : ℕ) : ℤ) = (t + (K : ℤ)) + 1 := by push_cast; ring
    rw [harg]
    have hs := hstep (t + (K : ℤ)) (by omega)
    have hexp_shift :
        ∑ j ∈ Finset.range (K + 1),
          c₁ ^ (K + 1 - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)|) =
        c₁ * (∑ j ∈ Finset.range K,
            c₁ ^ (K - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)|)) +
          c₁ * (|weightedOutput ref yStar (t + K + d + 1)| + |w (t + K + 1)|) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < K := Finset.mem_range.mp hj
        have hsub : K + 1 - j = (K - j) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      · rw [Nat.add_sub_cancel_left, pow_one]
    rw [hexp_shift]
    calc
      ‖regressorVec n m d y u (t + K + 1)‖
        ≤ c₁ * ‖regressorVec n m d y u (t + K)‖ +
            c₁ * (|weightedOutput ref yStar (t + K + d + 1)| + |w (t + K + 1)|) := hs
      _ ≤ c₁ * (c₁ ^ K * ‖regressorVec n m d y u t‖ +
            ∑ j ∈ Finset.range K,
              c₁ ^ (K - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)|)) +
            c₁ * (|weightedOutput ref yStar (t + K + d + 1)| + |w (t + K + 1)|) :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) le_rfl
      _ = c₁ ^ (K + 1) * ‖regressorVec n m d y u t‖ +
            (c₁ * ∑ j ∈ Finset.range K,
              c₁ ^ (K - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)|) +
            c₁ * (|weightedOutput ref yStar (t + K + d + 1)| + |w (t + K + 1)|)) := by
          rw [pow_succ']
          ring

private lemma crude_augRegressorVec_iter_bound {n m d n' : ℕ}
    (θ : PlantParams n m) (ref : RefModelParams n' d)
    {y yStar u w : ℤ → ℝ}
    {c₁ : ℝ} (hc₁ : 1 ≤ c₁) {t₀ t : ℤ} (ht : t₀ ≤ t)
    (hstep : ∀ s ≥ t₀,
      ‖augRegressorVec n m d n' y yStar u (s + 1)‖ ≤
        c₁ * ‖augRegressorVec n m d n' y yStar u s‖ +
          c₁ * (|weightedOutput ref yStar (s + d + 1)| + |w (s + 1)| +
            |weightedOutput ref yStar (s + d + 2)| + |w (s + 2)| +
            |filteredDisturbance θ ref w (s + 2)|))
    (K : ℕ) :
    ‖augRegressorVec n m d n' y yStar u (t + K)‖ ≤
      c₁ ^ K * ‖augRegressorVec n m d n' y yStar u t‖ +
        ∑ j ∈ Finset.range K,
          c₁ ^ (K - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)| +
            |weightedOutput ref yStar (t + j + d + 2)| + |w (t + j + 2)| +
            |filteredDisturbance θ ref w (t + j + 2)|) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have harg : t + ((K + 1 : ℕ) : ℤ) = (t + (K : ℤ)) + 1 := by push_cast; ring
    rw [harg]
    have hs := hstep (t + (K : ℤ)) (by omega)
    have hexp_shift :
        ∑ j ∈ Finset.range (K + 1),
          c₁ ^ (K + 1 - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)| +
            |weightedOutput ref yStar (t + j + d + 2)| + |w (t + j + 2)| +
            |filteredDisturbance θ ref w (t + j + 2)|) =
        c₁ * (∑ j ∈ Finset.range K,
            c₁ ^ (K - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)| +
              |weightedOutput ref yStar (t + j + d + 2)| + |w (t + j + 2)| +
              |filteredDisturbance θ ref w (t + j + 2)|)) +
          c₁ * (|weightedOutput ref yStar (t + K + d + 1)| + |w (t + K + 1)| +
            |weightedOutput ref yStar (t + K + d + 2)| + |w (t + K + 2)| +
            |filteredDisturbance θ ref w (t + K + 2)|) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < K := Finset.mem_range.mp hj
        have hsub : K + 1 - j = (K - j) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      · rw [Nat.add_sub_cancel_left, pow_one]
    rw [hexp_shift]
    calc
      ‖augRegressorVec n m d n' y yStar u (t + K + 1)‖
        ≤ c₁ * ‖augRegressorVec n m d n' y yStar u (t + K)‖ +
            c₁ * (|weightedOutput ref yStar (t + K + d + 1)| + |w (t + K + 1)| +
              |weightedOutput ref yStar (t + K + d + 2)| + |w (t + K + 2)| +
              |filteredDisturbance θ ref w (t + K + 2)|) := hs
      _ ≤ c₁ * (c₁ ^ K * ‖augRegressorVec n m d n' y yStar u t‖ +
            ∑ j ∈ Finset.range K,
              c₁ ^ (K - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)| +
                |weightedOutput ref yStar (t + j + d + 2)| + |w (t + j + 2)| +
                |filteredDisturbance θ ref w (t + j + 2)|)) +
            c₁ * (|weightedOutput ref yStar (t + K + d + 1)| + |w (t + K + 1)| +
              |weightedOutput ref yStar (t + K + d + 2)| + |w (t + K + 2)| +
              |filteredDisturbance θ ref w (t + K + 2)|) :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) le_rfl
      _ = c₁ ^ (K + 1) * ‖augRegressorVec n m d n' y yStar u t‖ +
            (c₁ * ∑ j ∈ Finset.range K,
              c₁ ^ (K - j) * (|weightedOutput ref yStar (t + j + d + 1)| + |w (t + j + 1)| +
                |weightedOutput ref yStar (t + j + d + 2)| + |w (t + j + 2)| +
                |filteredDisturbance θ ref w (t + j + 2)|) +
            c₁ * (|weightedOutput ref yStar (t + K + d + 1)| + |w (t + K + 1)| +
              |weightedOutput ref yStar (t + K + d + 2)| + |w (t + K + 2)| +
              |filteredDisturbance θ ref w (t + K + 2)|)) := by
          rw [pow_succ']
          ring

/-- Bound on $\|\overline{\phi}(k)\|$ in terms of future regressor norms
$\sum_{q=0}^{d+1} \|\phi(k + q)\|$ and discounted reference convolution. -/
theorem norm_augRegressorVec_le_sum_future {n m d n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hn'n : n' ≤ n) (y yStar u : ℤ → ℝ) (k : ℤ)
    {C_y : ℝ} (hCy : 0 ≤ C_y) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {r w : ℤ → ℝ} {t₀ : ℤ}
    (hy_conv : ∀ s : ℤ, |yStar s| ≤ C_y * exogConvSum r w t₀ s lam) :
    ‖augRegressorVec n m d n' y yStar u k‖ ≤
      (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) *
        (∑ q ∈ Finset.range (d + 2), ‖regressorVec n m d y u (k + q)‖) +
        Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_y * (1 / lam) ^ (d + n') *
          exogConvSum r w t₀ (k + d + 1) lam := by
  let M_φ : ℝ := ∑ q ∈ Finset.range (d + 2), ‖regressorVec n m d y u (k + q)‖
  let M_y : ℝ := C_y * (1 / lam) ^ (d + n') * exogConvSum r w t₀ (k + d + 1) lam
  have hMφ : 0 ≤ M_φ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hMy : 0 ≤ M_y := mul_nonneg (mul_nonneg hCy (by positivity))
    (exogConvSum_nonneg r w t₀ (k + d + 1) hlam0.le)
  have hcoord : ∀ idx : Fin (n' * (d + 1)),
      |(liftedErrorStateVec n' d y yStar k).ofLp idx| ≤ M_φ + M_y := by
    intro idx
    rw [liftedErrorStateVec_apply, trackingError_def]
    set s : ℤ := k + ↑(d + 1 - idx.1 / n') - ↑(idx.1 % n')
    have hdiv_le : idx.1 / n' ≤ d := by
      have : idx.1 < (d + 1) * n' := by linarith [idx.2, Nat.mul_comm n' (d + 1)]
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr this)
    have hmod_lt : idx.1 % n' < n' := Nat.mod_lt idx.1 (by omega)
    have hrem_ge : (1 : ℤ) ≤ ((d + 1 - idx.1 / n' : ℕ) : ℤ) := by
      exact_mod_cast (show 1 ≤ d + 1 - idx.1 / n' by omega)
    have hrem_le : ((d + 1 - idx.1 / n' : ℕ) : ℤ) ≤ (d : ℤ) + 1 := by
      have h1 : d + 1 - idx.1 / n' ≤ d + 1 := Nat.sub_le _ _
      exact_mod_cast h1
    have hmod_nn : (0 : ℤ) ≤ ↑(idx.1 % n') := Int.natCast_nonneg _
    have hmod_lt_z : ((idx.1 % n' : ℕ) : ℤ) + 1 ≤ (n' : ℤ) := by exact_mod_cast hmod_lt
    have hs_eq : s = k + ↑(d + 1 - idx.1 / n') - ↑(idx.1 % n') := rfl
    have hs_lo : k - (n' : ℤ) + 2 ≤ s := by linarith
    have hs_hi : s ≤ k + (d : ℤ) + 1 := by linarith
    have hy_s : |y s| ≤ M_φ := by
      by_cases hsk : s ≤ k
      · have hlag : (k - s).toNat < n := Int.toNat_lt (by linarith) |>.mpr (by linarith)
        have hmem0 : (0 : ℕ) ∈ Finset.range (d + 2) := Finset.mem_range.mpr (by omega)
        have hφ0 := abs_ofLp_le_norm (regressorVec n m d y u k) ⟨(k - s).toNat, by omega⟩
        simp only [regressorVec_apply, hlag, ↓reduceIte] at hφ0
        have harg : k - ((k - s).toNat : ℤ) = s := by
          rw [Int.toNat_of_nonneg (by linarith)]
          ring
        rw [harg] at hφ0
        have hsing := Finset.single_le_sum (f := fun q : ℕ ↦ ‖regressorVec n m d y u (k + q)‖)
          (fun _ _ ↦ norm_nonneg _) hmem0
        rw [Nat.cast_zero, add_zero] at hsing
        exact hφ0.trans hsing
      · push Not at hsk
        let q : ℕ := (s - k).toNat
        have hq_lt : q < d + 2 := (Int.toNat_lt (by linarith)).mpr (by push_cast; linarith)
        have hq_mem : q ∈ Finset.range (d + 2) := Finset.mem_range.mpr hq_lt
        have hφq := abs_ofLp_le_norm (regressorVec n m d y u (k + q)) ⟨0, by omega⟩
        simp only [regressorVec_apply, show 0 < n by omega, ↓reduceIte, Nat.cast_zero,
          sub_zero] at hφq
        have harg : k + (q : ℤ) = s := by
          dsimp [q]
          rw [Int.toNat_of_nonneg (by linarith)]
          ring
        have hsing := Finset.single_le_sum (f := fun x : ℕ ↦ ‖regressorVec n m d y u (k + x)‖)
          (fun _ _ ↦ norm_nonneg _) hq_mem
        rw [harg] at hφq hsing
        exact hφq.trans hsing
    have hyStar_s : |yStar s| ≤ M_y := by
      have h1 := hy_conv s
      have hmono := exogConvSum_mono_right r w t₀ hs_hi hlam0
      have hdiff_le : (k + (d : ℤ) + 1 - s).toNat ≤ d + n' :=
        Int.toNat_le.mpr (by push_cast; linarith)
      have hpow : (1 / lam) ^ (k + (d : ℤ) + 1 - s).toNat ≤ (1 / lam) ^ (d + n') :=
        pow_le_pow_right₀ (one_le_one_div hlam0 hlam1) hdiff_le
      calc
        |yStar s| ≤ C_y * exogConvSum r w t₀ s lam := h1
        _ ≤ C_y * ((1 / lam) ^ (k + (d : ℤ) + 1 - s).toNat *
              exogConvSum r w t₀ (k + d + 1) lam) :=
            mul_le_mul_of_nonneg_left hmono hCy
        _ ≤ C_y * ((1 / lam) ^ (d + n') * exogConvSum r w t₀ (k + d + 1) lam) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (exogConvSum_nonneg _ _ _ _ hlam0.le)) hCy
        _ = M_y := by dsimp [M_y]; ring
    exact (abs_sub (y s) (yStar s)).trans (add_le_add hy_s hyStar_s)
  have hlift_sq : ‖liftedErrorStateVec n' d y yStar k‖ ^ 2 ≤
      ((n' * (d + 1) : ℕ) : ℝ) * (M_φ + M_y) ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    have hterm : ∑ idx : Fin (n' * (d + 1)),
        ((liftedErrorStateVec n' d y yStar k).ofLp idx) ^ 2 ≤
        ∑ _idx : Fin (n' * (d + 1)), (M_φ + M_y) ^ 2 := by
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord idx) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hterm
    exact hterm
  have hlift_norm : ‖liftedErrorStateVec n' d y yStar k‖ ≤
      Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * (M_φ + M_y) := by
    have hsq2 : ‖liftedErrorStateVec n' d y yStar k‖ ^ 2 ≤
        (Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * (M_φ + M_y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hlift_sq
    have h1 := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  have haug_sq : ‖augRegressorVec n m d n' y yStar u k‖ ^ 2 ≤
      (‖regressorVec n m d y u k‖ + ‖liftedErrorStateVec n' d y yStar k‖) ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    have hsplit : ∑ idx : Fin (augDim n m d n'),
        ((augRegressorVec n m d n' y yStar u k).ofLp idx) ^ 2 =
        ‖regressorVec n m d y u k‖ ^ 2 + ‖liftedErrorStateVec n' d y yStar k‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
      have h1 := Fin.sum_univ_eq_sum_range (fun j ↦
        if hj : j < augDim n m d n' then
          ((augRegressorVec n m d n' y yStar u k).ofLp ⟨j, hj⟩) ^ 2
        else 0) (augDim n m d n')
      have h1' : ∑ idx : Fin (augDim n m d n'),
          ((augRegressorVec n m d n' y yStar u k).ofLp idx) ^ 2 =
          ∑ j ∈ Finset.range (augDim n m d n'),
            if hj : j < augDim n m d n' then
              ((augRegressorVec n m d n' y yStar u k).ofLp ⟨j, hj⟩) ^ 2
            else 0 := by
        simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using h1
      rw [h1', show Finset.range (augDim n m d n') = Finset.range ((n + m + d) + n' * (d + 1)) by
        rw [augDim_def], Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range]
      congr 1
      · refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hi : idx.1 < augDim n m d n' := by rw [augDim_def]; omega
        simp [hi]
      · refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hi : n + m + d + idx.1 < augDim n m d n' := by rw [augDim_def]; omega
        simp [hi]
    rw [hsplit]
    have ha := norm_nonneg (regressorVec n m d y u k)
    have hb := norm_nonneg (liftedErrorStateVec n' d y yStar k)
    nlinarith
  have haug_norm : ‖augRegressorVec n m d n' y yStar u k‖ ≤
      ‖regressorVec n m d y u k‖ + ‖liftedErrorStateVec n' d y yStar k‖ := by
    have h1 := Real.sqrt_le_sqrt haug_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  have hφk_le_Mφ : ‖regressorVec n m d y u k‖ ≤ M_φ := by
    have hmem0 : (0 : ℕ) ∈ Finset.range (d + 2) := Finset.mem_range.mpr (by omega)
    have hsing := Finset.single_le_sum (f := fun q : ℕ ↦ ‖regressorVec n m d y u (k + q)‖)
      (fun _ _ ↦ norm_nonneg _) hmem0
    rw [Nat.cast_zero, add_zero] at hsing
    exact hsing
  calc
    ‖augRegressorVec n m d n' y yStar u k‖
      ≤ ‖regressorVec n m d y u k‖ + ‖liftedErrorStateVec n' d y yStar k‖ := haug_norm
    _ ≤ M_φ + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * (M_φ + M_y) := add_le_add hφk_le_Mφ hlift_norm
    _ = (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) *
          (∑ q ∈ Finset.range (d + 2), ‖regressorVec n m d y u (k + q)‖) +
          Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_y * (1 / lam) ^ (d + n') *
            exogConvSum r w t₀ (k + d + 1) lam := by
        dsimp only [M_φ, M_y]
        ring

/-- Short-horizon ($K \le 2d + 3$) crude-model bound on $\|\phi(s + K)\|$ in terms of
$\lambda^K \|\phi(s)\|$ and the discounted exogenous convolution. -/
theorem crude_regressorVec_short_bound {n m d n' : ℕ}
    (ref : RefModelParams n' d) {c₁ lam C_env : ℝ} (hc₁ : 1 ≤ c₁)
    (hlam_pos : 0 < lam) (hlam_le1 : lam ≤ 1) (hCenv_ge1 : 1 ≤ C_env)
    {r w y yStar u : ℤ → ℝ} {t₀ : ℤ}
    (hwy_c : ∀ s : ℤ, |weightedOutput ref yStar s| ≤ C_env * exogConvSum r w t₀ s lam)
    (hφ_step : ∀ s ≥ t₀,
      ‖regressorVec n m d y u (s + 1)‖ ≤
        c₁ * ‖regressorVec n m d y u s‖ +
          c₁ * (|weightedOutput ref yStar (s + d + 1)| + |w (s + 1)|))
    (s : ℤ) (K : ℕ) (hs : t₀ ≤ s) (hK : K ≤ 2 * d + 3) :
    let D := max 3 (d + 1)
    let C_short := (c₁ / lam) ^ (2 * d + 3) *
      (1 + 2 * (2 * d + 3 : ℝ) * C_env * (1 / lam) ^ (3 * d + 2 + D))
    ‖regressorVec n m d y u (s + K)‖ ≤
      C_short * lam ^ K * ‖regressorVec n m d y u s‖ +
        C_short * exogConvSum r w t₀ (s + K + d + D) lam := by
  intro D C_short
  have hD_ge3 : 3 ≤ D := le_max_left 3 (d + 1)
  have hD_ge_d1 : d + 1 ≤ D := le_max_right 3 (d + 1)
  have hCenv_pos : 0 < C_env := lt_of_lt_of_le zero_lt_one hCenv_ge1
  have h1_le_inv_lam : (1 : ℝ) ≤ 1 / lam := one_le_one_div hlam_pos hlam_le1
  have h1_le_c1_div : (1 : ℝ) ≤ c₁ / lam := by
    rw [one_le_div hlam_pos]
    linarith
  have hit := crude_regressorVec_iter_bound ref hc₁ hs hφ_step K
  have hc1_pow : c₁ ^ K ≤ (c₁ / lam) ^ (2 * d + 3) * lam ^ K := by
    have hpow_eq : c₁ ^ K = (c₁ / lam) ^ K * lam ^ K := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero K hlam_pos.ne')]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_c1_div hK) (pow_nonneg hlam_pos.le K)
  have hsum_le :
      ∑ j ∈ Finset.range K,
        c₁ ^ (K - j) * (|weightedOutput ref yStar (s + j + d + 1)| + |w (s + j + 1)|) ≤
      ((c₁ / lam) ^ (2 * d + 3) *
        (2 * (2 * d + 3 : ℝ) * C_env * (1 / lam) ^ (3 * d + 2 + D))) *
        exogConvSum r w t₀ (s + K + d + D) lam := by
    have hterm : ∀ j ∈ Finset.range K,
        c₁ ^ (K - j) * (|weightedOutput ref yStar (s + j + d + 1)| + |w (s + j + 1)|) ≤
        (c₁ / lam) ^ (2 * d + 3) * (2 * C_env * (1 / lam) ^ (3 * d + 2 + D) *
          exogConvSum r w t₀ (s + K + d + D) lam) := by
      intro j hj
      have hj_lt : j < K := Finset.mem_range.mp hj
      have hc_j : c₁ ^ (K - j) ≤ (c₁ / lam) ^ (2 * d + 3) := by
        have : c₁ ≤ c₁ / lam := le_div_self (by linarith) hlam_pos hlam_le1
        exact (pow_le_pow_left₀ (by linarith) this (K - j)).trans
          (pow_le_pow_right₀ h1_le_c1_div (by omega))
      have hdiff1 : (s + (K : ℤ) + (d : ℤ) + (D : ℤ) - (s + (j : ℤ) + (d : ℤ) + 1)).toNat ≤
          3 * d + 2 + D := by omega
      have hwy_j : |weightedOutput ref yStar (s + j + d + 1)| ≤
          C_env * ((1 / lam) ^ (3 * d + 2 + D) * exogConvSum r w t₀ (s + K + d + D) lam) :=
        (hwy_c (s + j + d + 1)).trans
          (mul_le_mul_of_nonneg_left ((exogConvSum_mono_right r w t₀ (by omega) hlam_pos).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_inv_lam hdiff1)
              (exogConvSum_nonneg _ _ _ _ hlam_pos.le))) hCenv_pos.le)
      have hw_j : |w (s + j + 1)| ≤
          C_env * ((1 / lam) ^ (3 * d + 2 + D) * exogConvSum r w t₀ (s + K + d + D) lam) := by
        have hmem_j : s + (j : ℤ) + 1 ∈ Finset.Icc t₀ (s + j + 1) :=
          Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        have hsing := single_le_exogConvSum r w hmem_j hlam_pos.le
        simp only [sub_self, Int.toNat_zero, pow_zero, one_mul] at hsing
        have h1 : |w (s + j + 1)| ≤ C_env * exogConvSum r w t₀ (s + j + 1) lam := by
          have hw_le1 : |w (s + j + 1)| ≤ exogConvSum r w t₀ (s + j + 1) lam := by
            linarith [abs_nonneg (r (s + j + 1))]
          nlinarith [exogConvSum_nonneg r w t₀ (s + j + 1) hlam_pos.le, hCenv_ge1]
        have hdiff2 : (s + (K : ℤ) + (d : ℤ) + (D : ℤ) - (s + (j : ℤ) + 1)).toNat ≤
            3 * d + 2 + D := by omega
        refine h1.trans (mul_le_mul_of_nonneg_left
          ((exogConvSum_mono_right r w t₀ (by omega) hlam_pos).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_inv_lam hdiff2)
              (exogConvSum_nonneg _ _ _ _ hlam_pos.le))) hCenv_pos.le)
      have hsum2 : |weightedOutput ref yStar (s + j + d + 1)| + |w (s + j + 1)| ≤
          2 * C_env * (1 / lam) ^ (3 * d + 2 + D) * exogConvSum r w t₀ (s + K + d + D) lam := by
        linarith
      exact mul_le_mul hc_j hsum2 (by positivity) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK_real : (K : ℝ) ≤ (2 * d + 3 : ℝ) := by exact_mod_cast hK
    have hinner_nn : 0 ≤ (c₁ / lam) ^ (2 * d + 3) * (2 * C_env * (1 / lam) ^ (3 * d + 2 + D) *
        exogConvSum r w t₀ (s + K + d + D) lam) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (exogConvSum_nonneg _ _ _ _ hlam_pos.le))
    calc
      (K : ℝ) * ((c₁ / lam) ^ (2 * d + 3) * (2 * C_env * (1 / lam) ^ (3 * d + 2 + D) *
          exogConvSum r w t₀ (s + K + d + D) lam))
        ≤ (2 * d + 3 : ℝ) * ((c₁ / lam) ^ (2 * d + 3) *
            (2 * C_env * (1 / lam) ^ (3 * d + 2 + D) *
              exogConvSum r w t₀ (s + K + d + D) lam)) :=
          mul_le_mul_of_nonneg_right hK_real hinner_nn
      _ = ((c₁ / lam) ^ (2 * d + 3) *
            (2 * (2 * d + 3 : ℝ) * C_env * (1 / lam) ^ (3 * d + 2 + D))) *
            exogConvSum r w t₀ (s + K + d + D) lam := by ring
  have hCshort_1 : (c₁ / lam) ^ (2 * d + 3) ≤ C_short := by
    dsimp [C_short]
    have hpos1 : 0 < (c₁ / lam) ^ (2 * d + 3) := pow_pos (by positivity) (2 * d + 3)
    have hnn2 : 0 ≤ 2 * (2 * d + 3 : ℝ) * C_env * (1 / lam) ^ (3 * d + 2 + D) := by positivity
    nlinarith
  have hCshort_2 :
      (c₁ / lam) ^ (2 * d + 3) * (2 * (2 * d + 3 : ℝ) * C_env * (1 / lam) ^ (3 * d + 2 + D)) ≤
      C_short := by
    dsimp [C_short]
    have hpos1 : 0 < (c₁ / lam) ^ (2 * d + 3) := pow_pos (by positivity) (2 * d + 3)
    nlinarith
  exact hit.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hc1_pow.trans (mul_le_mul_of_nonneg_right hCshort_1
      (pow_nonneg hlam_pos.le K))) (norm_nonneg _))
    (hsum_le.trans (mul_le_mul_of_nonneg_right hCshort_2
      (exogConvSum_nonneg _ _ _ _ hlam_pos.le))))

/-- Short-horizon ($K \le d + 2$) crude-model bound on $\|\overline{\phi}(s + K)\|$ in terms of
$\lambda^K \|\overline{\phi}(s)\|$ and the discounted exogenous convolution. -/
theorem crude_augRegressorVec_short_bound {n m d n' : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) {c₁ lam C_env : ℝ} (hc₁ : 1 ≤ c₁)
    (hlam_pos : 0 < lam) (hlam_le1 : lam ≤ 1) (hCenv_ge1 : 1 ≤ C_env)
    {r w y yStar u : ℤ → ℝ} {t₀ : ℤ}
    (hwy_c : ∀ s : ℤ, |weightedOutput ref yStar s| ≤ C_env * exogConvSum r w t₀ s lam)
    (hfw_c : ∀ s : ℤ, t₀ - 1 ≤ s →
      |filteredDisturbance θ ref w s| ≤ C_env * exogConvSum r w t₀ (s + d) lam)
    (haug_step : ∀ s ≥ t₀,
      ‖augRegressorVec n m d n' y yStar u (s + 1)‖ ≤
        c₁ * ‖augRegressorVec n m d n' y yStar u s‖ +
          c₁ * (|weightedOutput ref yStar (s + d + 1)| + |w (s + 1)| +
            |weightedOutput ref yStar (s + d + 2)| + |w (s + 2)| +
            |filteredDisturbance θ ref w (s + 2)|))
    (s : ℤ) (K : ℕ) (hs : t₀ ≤ s) (hK : K ≤ d + 2) :
    let D := max 3 (d + 1)
    let C_crude_step := (c₁ / lam) ^ (d + 2) *
      (1 + 5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D))
    ‖augRegressorVec n m d n' y yStar u (s + K)‖ ≤
      C_crude_step * lam ^ K * ‖augRegressorVec n m d n' y yStar u s‖ +
        C_crude_step * exogConvSum r w t₀ (s + K + d + D) lam := by
  intro D C_crude_step
  have hD_ge3 : 3 ≤ D := le_max_left 3 (d + 1)
  have hD_ge_d1 : d + 1 ≤ D := le_max_right 3 (d + 1)
  have hCenv_pos : 0 < C_env := lt_of_lt_of_le zero_lt_one hCenv_ge1
  have h1_le_inv_lam : (1 : ℝ) ≤ 1 / lam := one_le_one_div hlam_pos hlam_le1
  have h1_le_c1_div : (1 : ℝ) ≤ c₁ / lam := by
    rw [one_le_div hlam_pos]
    linarith
  have hit := crude_augRegressorVec_iter_bound θ ref hc₁ hs haug_step K
  have hc1_pow : c₁ ^ K ≤ (c₁ / lam) ^ (d + 2) * lam ^ K := by
    have hpow_eq : c₁ ^ K = (c₁ / lam) ^ K * lam ^ K := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero K hlam_pos.ne')]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_c1_div hK) (pow_nonneg hlam_pos.le K)
  have hsum_le :
      ∑ j ∈ Finset.range K,
        c₁ ^ (K - j) * (|weightedOutput ref yStar (s + j + d + 1)| + |w (s + j + 1)| +
          |weightedOutput ref yStar (s + j + d + 2)| + |w (s + j + 2)| +
          |filteredDisturbance θ ref w (s + j + 2)|) ≤
      ((c₁ / lam) ^ (d + 2) *
        (5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D))) *
        exogConvSum r w t₀ (s + K + d + D) lam := by
    have hterm : ∀ j ∈ Finset.range K,
        c₁ ^ (K - j) * (|weightedOutput ref yStar (s + j + d + 1)| + |w (s + j + 1)| +
          |weightedOutput ref yStar (s + j + d + 2)| + |w (s + j + 2)| +
          |filteredDisturbance θ ref w (s + j + 2)|) ≤
        (c₁ / lam) ^ (d + 2) * (5 * C_env * (1 / lam) ^ (2 * d + 1 + D) *
          exogConvSum r w t₀ (s + K + d + D) lam) := by
      intro j hj
      have hj_lt : j < K := Finset.mem_range.mp hj
      have hc_j : c₁ ^ (K - j) ≤ (c₁ / lam) ^ (d + 2) := by
        have : c₁ ≤ c₁ / lam := le_div_self (by linarith) hlam_pos hlam_le1
        exact (pow_le_pow_left₀ (by linarith) this (K - j)).trans
          (pow_le_pow_right₀ h1_le_c1_div (by omega))
      have hdiff_d1 : (s + (K : ℤ) + (d : ℤ) + (D : ℤ) - (s + (j : ℤ) + (d : ℤ) + 1)).toNat ≤
          2 * d + 1 + D := by omega
      have hdiff_d2a : (s + (K : ℤ) + (d : ℤ) + (D : ℤ) - (s + (j : ℤ) + (d : ℤ) + 2)).toNat ≤
          2 * d + 1 + D := by omega
      have hdiff_d2b : (s + (K : ℤ) + (d : ℤ) + (D : ℤ) - (s + (j : ℤ) + 2 + (d : ℤ))).toNat ≤
          2 * d + 1 + D := by omega
      have hwy1 : |weightedOutput ref yStar (s + j + d + 1)| ≤
          C_env * ((1 / lam) ^ (2 * d + 1 + D) * exogConvSum r w t₀ (s + K + d + D) lam) :=
        (hwy_c _).trans
          (mul_le_mul_of_nonneg_left ((exogConvSum_mono_right r w t₀ (by omega) hlam_pos).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_inv_lam hdiff_d1)
              (exogConvSum_nonneg _ _ _ _ hlam_pos.le))) hCenv_pos.le)
      have hwy2 : |weightedOutput ref yStar (s + j + d + 2)| ≤
          C_env * ((1 / lam) ^ (2 * d + 1 + D) * exogConvSum r w t₀ (s + K + d + D) lam) :=
        (hwy_c _).trans
          (mul_le_mul_of_nonneg_left ((exogConvSum_mono_right r w t₀ (by omega) hlam_pos).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_inv_lam hdiff_d2a)
              (exogConvSum_nonneg _ _ _ _ hlam_pos.le))) hCenv_pos.le)
      have hfw2 : |filteredDisturbance θ ref w (s + j + 2)| ≤
          C_env * ((1 / lam) ^ (2 * d + 1 + D) * exogConvSum r w t₀ (s + K + d + D) lam) :=
        (hfw_c _ (by omega)).trans
          (mul_le_mul_of_nonneg_left ((exogConvSum_mono_right r w t₀ (by omega) hlam_pos).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_inv_lam hdiff_d2b)
              (exogConvSum_nonneg _ _ _ _ hlam_pos.le))) hCenv_pos.le)
      have hw_pt : ∀ m : ℤ, s + 1 ≤ m → m ≤ s + K + 1 →
          |w m| ≤
            C_env * ((1 / lam) ^ (2 * d + 1 + D) * exogConvSum r w t₀ (s + K + d + D) lam) := by
        intro m hm_lo hm_hi
        have hmem_m : m ∈ Finset.Icc t₀ m := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        have hsing := single_le_exogConvSum r w hmem_m hlam_pos.le
        simp only [sub_self, Int.toNat_zero, pow_zero, one_mul] at hsing
        have h1 : |w m| ≤ C_env * exogConvSum r w t₀ m lam := by
          have hw_le1 : |w m| ≤ exogConvSum r w t₀ m lam := by
            linarith [abs_nonneg (r m)]
          nlinarith [exogConvSum_nonneg r w t₀ m hlam_pos.le, hCenv_ge1]
        have hdiff_m : (s + (K : ℤ) + (d : ℤ) + (D : ℤ) - m).toNat ≤
            2 * d + 1 + D := by omega
        refine h1.trans (mul_le_mul_of_nonneg_left
          ((exogConvSum_mono_right r w t₀ (by omega) hlam_pos).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_inv_lam hdiff_m)
              (exogConvSum_nonneg _ _ _ _ hlam_pos.le))) hCenv_pos.le)
      have hw1 := hw_pt (s + j + 1) (by omega) (by omega)
      have hw2 := hw_pt (s + j + 2) (by omega) (by omega)
      have hsum5 : |weightedOutput ref yStar (s + j + d + 1)| + |w (s + j + 1)| +
          |weightedOutput ref yStar (s + j + d + 2)| + |w (s + j + 2)| +
          |filteredDisturbance θ ref w (s + j + 2)| ≤
          5 * C_env * (1 / lam) ^ (2 * d + 1 + D) * exogConvSum r w t₀ (s + K + d + D) lam := by
        linarith
      exact mul_le_mul hc_j hsum5 (by positivity) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK_real : (K : ℝ) ≤ (d + 2 : ℝ) := by exact_mod_cast hK
    have hinner_nn : 0 ≤ (c₁ / lam) ^ (d + 2) * (5 * C_env * (1 / lam) ^ (2 * d + 1 + D) *
        exogConvSum r w t₀ (s + K + d + D) lam) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (exogConvSum_nonneg _ _ _ _ hlam_pos.le))
    calc
      (K : ℝ) * ((c₁ / lam) ^ (d + 2) * (5 * C_env * (1 / lam) ^ (2 * d + 1 + D) *
          exogConvSum r w t₀ (s + K + d + D) lam))
        ≤ (d + 2 : ℝ) * ((c₁ / lam) ^ (d + 2) * (5 * C_env * (1 / lam) ^ (2 * d + 1 + D) *
            exogConvSum r w t₀ (s + K + d + D) lam)) :=
          mul_le_mul_of_nonneg_right hK_real hinner_nn
      _ = ((c₁ / lam) ^ (d + 2) *
            (5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D))) *
            exogConvSum r w t₀ (s + K + d + D) lam := by ring
  have hCc1 : (c₁ / lam) ^ (d + 2) ≤ C_crude_step := by
    dsimp [C_crude_step]
    have hpos1 : 0 < (c₁ / lam) ^ (d + 2) := pow_pos (by positivity) (d + 2)
    have hnn2 : 0 ≤ 5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D) := by positivity
    nlinarith
  have hCc2 :
      (c₁ / lam) ^ (d + 2) * (5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D)) ≤
      C_crude_step := by
    dsimp [C_crude_step]
    have hpos1 : 0 < (c₁ / lam) ^ (d + 2) := pow_pos (by positivity) (d + 2)
    nlinarith
  exact hit.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hc1_pow.trans (mul_le_mul_of_nonneg_right hCc1
      (pow_nonneg hlam_pos.le K))) (norm_nonneg _))
    (hsum_le.trans (mul_le_mul_of_nonneg_right hCc2
      (exogConvSum_nonneg _ _ _ _ hlam_pos.le))))

end Papers.arxiv_2109_10611
