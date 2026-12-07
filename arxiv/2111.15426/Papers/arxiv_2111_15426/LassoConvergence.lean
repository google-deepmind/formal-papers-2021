module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Darbon, Gabriel P. Langlois,
   "Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual
   hybrid gradient algorithms", arXiv:2111.15426, https://arxiv.org/abs/2111.15426. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_15426.ExplicitAlgorithm
public import Papers.arxiv_2111_15426.Problem
public import Papers.arxiv_2111_15426.SaddlePoint

import Papers.arxiv_2111_15426.Convergence

/-!
# Adaptive Lasso $O(1 / k^2)$ Ergodic Saddle-Gap Convergence

Formalizes the adaptive step-size invariants, linear weight growth $w_k$, Lyapunov potential,
and $O(1 / k^2)$ primal–dual ergodic saddle-gap rate for the adaptive Lasso nonlinear PDHG
algorithm (Eq. (13), Eq. (14) repaired).

## Main declarations

- `Papers.arxiv_2111_15426.lassoSigma0`, `Papers.arxiv_2111_15426.lassoWeight`:
  repaired initial dual step-size $\sigma^{(0)} = 2 / (m \tau^{(0)} \|A\|_{\mathrm{op}}^2)$ and
  adaptive ergodic weights $w_k = \tau^{(k)} / \tau^{(0)}$.
- `Papers.arxiv_2111_15426.lassoWeight_ge_linear`,
  `Papers.arxiv_2111_15426.sum_lassoWeight_ge`:
  exact linear weight growth $w_k \ge 1 + (\sqrt{1 + \sigma^{(0)}} - 1) k$ and quadratic
  denominator lower bound $\sum_{j=0}^{N-1} w_j \ge N + \frac{\sqrt{1 + \sigma^{(0)}} - 1}{2}
  N(N - 1)$.
- `Papers.arxiv_2111_15426.lassoLyapunov`,
  `Papers.arxiv_2111_15426.lasso_ergodic_gap_le`,
  `Papers.arxiv_2111_15426.lasso_sublinear_rate_bound`:
  adaptive Lyapunov potential and repaired $O(1 / k^2)$ ergodic saddle-gap bound for
  Eq. (14) whenever $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 \le 4 / m$.

## Source correspondence

- `2_methodology.tex`, Section 3:
  Lasso adaptive step-size recurrence Eq. (13) & Eq. (14) and
  repaired $O(1/k^2)$ ergodic rate (`lasso_ergodic_gap_le`, `lasso_sublinear_rate_bound`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2111_15426/Counterexamples.lean`
for the formal counterexamples establishing why the $4/m$ Pinsker factor, the $2/m$ step-size
scaling in Eq. (14), and the repaired Lasso rate expression are required.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section LassoConvergence

/-! ### 1. Adaptive Lasso step-size invariants and quadratic weight growth -/

/-- Repaired initial dual step-size $\sigma^{(0)} = \frac{2}{m \tau^{(0)} \|A\|_{\mathrm{op}}^2}$
for the Lasso nonlinear PDHG algorithm (`2_methodology.tex`, line 115 repaired). -/
@[expose] noncomputable def lassoSigma0 (m : ℕ) (opA τ0 : ℝ) : ℝ :=
  2 / ((m : ℝ) * τ0 * opA ^ 2)

lemma lassoSigma0_def (m : ℕ) (opA τ0 : ℝ) :
    lassoSigma0 m opA τ0 = 2 / ((m : ℝ) * τ0 * opA ^ 2) := rfl

/-- Telescoping weight sequence $w_k$ for the adaptive Lasso scheme:
$w_0 = 1$, $w_{k+1} = w_k / \rho^{(k+1)}$. -/
@[expose] noncomputable def lassoWeight (ρ0 σ0 τ0 : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let (ρk, _, _) := lassoStepParams ρ0 σ0 τ0 (k + 1)
    lassoWeight ρ0 σ0 τ0 k / ρk

@[simp, grind =]
lemma lassoWeight_zero (ρ0 σ0 τ0 : ℝ) : lassoWeight ρ0 σ0 τ0 0 = 1 := rfl

@[simp, grind =]
lemma lassoWeight_succ (ρ0 σ0 τ0 : ℝ) (k : ℕ) :
    lassoWeight ρ0 σ0 τ0 (k + 1) =
      let (ρk, _, _) := lassoStepParams ρ0 σ0 τ0 (k + 1)
      lassoWeight ρ0 σ0 τ0 k / ρk := rfl

lemma lassoStepParams_pos {ρ0 σ0 τ0 : ℝ} (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (k : ℕ) :
    0 < (lassoStepParams ρ0 σ0 τ0 k).1 ∧
      0 < (lassoStepParams ρ0 σ0 τ0 k).2.1 ∧
      0 < (lassoStepParams ρ0 σ0 τ0 k).2.2 := by
  induction k with
  | zero => exact ⟨hρ0, hσ0, hτ0⟩
  | succ k ih =>
    rw [lassoStepParams_succ]
    dsimp only
    have hsqrt : 0 < Real.sqrt (1 + (lassoStepParams ρ0 σ0 τ0 k).2.1) :=
      Real.sqrt_pos.mpr (by linarith [ih.2.1])
    have hρNext : 0 < (Real.sqrt (1 + (lassoStepParams ρ0 σ0 τ0 k).2.1))⁻¹ :=
      inv_pos.mpr hsqrt
    exact ⟨hρNext, mul_pos hρNext ih.2.1, div_pos ih.2.2 hρNext⟩

lemma lassoStepParams_rho_lt_one {ρ0 σ0 τ0 : ℝ} (hσ0 : 0 < σ0) (k : ℕ) :
    (lassoStepParams ρ0 σ0 τ0 (k + 1)).1 < 1 := by
  rw [lassoStepParams_succ]
  dsimp only
  have hσk : 0 < (lassoStepParams ρ0 σ0 τ0 k).2.1 := by
    induction k with
    | zero => rw [lassoStepParams_zero]; exact hσ0
    | succ j ih =>
      rw [lassoStepParams_succ]
      dsimp only
      exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) ih
  have h1 : 1 < Real.sqrt (1 + (lassoStepParams ρ0 σ0 τ0 k).2.1) := by
    rw [Real.lt_sqrt (by positivity)]
    linarith
  exact inv_lt_one_of_one_lt₀ h1

lemma lassoStepParams_invariants {ρ0 σ0 τ0 : ℝ} (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0)
    (hτ0 : 0 < τ0) (k : ℕ) :
    let (_, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
    let (ρNext, σNext, τNext) := lassoStepParams ρ0 σ0 τ0 (k + 1)
    let wk := lassoWeight ρ0 σ0 τ0 k
    let wNext := lassoWeight ρ0 σ0 τ0 (k + 1)
    τk = wk * τ0 ∧
      σk = σ0 / wk ∧
      τk / σk = wk ^ 2 * (τ0 / σ0) ∧
      ρNext ^ 2 * (1 + σk) = 1 ∧
      wNext * (1 / τNext) = wk * (1 / τk) ∧
      wNext * (1 / σNext) = wk * ((1 + σk) / σk) := by
  have hinv_k : ∀ j,
      (lassoStepParams ρ0 σ0 τ0 j).2.2 = lassoWeight ρ0 σ0 τ0 j * τ0 ∧
      (lassoStepParams ρ0 σ0 τ0 j).2.1 = σ0 / lassoWeight ρ0 σ0 τ0 j := by
    intro j
    induction j with
    | zero => simp [lassoStepParams_zero, lassoWeight_zero]
    | succ j ih =>
      have hpos := lassoStepParams_pos hρ0 hσ0 hτ0 (j + 1)
      have hρ_ne : (lassoStepParams ρ0 σ0 τ0 (j + 1)).1 ≠ 0 := hpos.1.ne'
      rw [lassoWeight_succ, lassoStepParams_succ]
      dsimp only at hρ_ne ih ⊢
      constructor
      · rw [ih.1, div_eq_mul_inv]; ring
      · rw [ih.2]; field_simp [hρ_ne]
  dsimp only
  set σk := (lassoStepParams ρ0 σ0 τ0 k).2.1
  set τk := (lassoStepParams ρ0 σ0 τ0 k).2.2
  set ρNext := (lassoStepParams ρ0 σ0 τ0 (k + 1)).1
  set σNext := (lassoStepParams ρ0 σ0 τ0 (k + 1)).2.1
  set τNext := (lassoStepParams ρ0 σ0 τ0 (k + 1)).2.2
  set wk := lassoWeight ρ0 σ0 τ0 k
  set wNext := lassoWeight ρ0 σ0 τ0 (k + 1)
  obtain ⟨hτk, hσk⟩ := hinv_k k
  have hpos_k := lassoStepParams_pos hρ0 hσ0 hτ0 k
  have hpos_N := lassoStepParams_pos hρ0 hσ0 hτ0 (k + 1)
  have hw_pos : 0 < wk := by
    have : τk = wk * τ0 := hτk
    nlinarith [hpos_k.2.2, hτ0]
  have hρN_def : ρNext = (Real.sqrt (1 + σk))⁻¹ := rfl
  have hσN_def : σNext = ρNext * σk := rfl
  have hτN_def : τNext = τk / ρNext := rfl
  have hρ_sq : ρNext ^ 2 * (1 + σk) = 1 := by
    rw [hρN_def, inv_pow, Real.sq_sqrt (by linarith [hpos_k.2.1])]
    field_simp [(by linarith [hpos_k.2.1] : 1 + σk ≠ 0)]
  refine ⟨hτk, hσk, ?_, hρ_sq, ?_, ?_⟩
  · have hτk' : τk = wk * τ0 := hτk
    have hσk' : σk = σ0 / wk := hσk
    rw [hτk', hσk']; field_simp [hw_pos.ne', hσ0.ne']
  · have heq_w : wNext = wk / ρNext := rfl
    have heq_τ : τNext = τk / ρNext := rfl
    rw [heq_w, heq_τ]
    have hρ_ne : ρNext ≠ 0 := hpos_N.1.ne'
    have hτ_ne : τk ≠ 0 := hpos_k.2.2.ne'
    field_simp [hρ_ne, hτ_ne]
  · have heq_w : wNext = wk / ρNext := rfl
    have heq_σ : σNext = ρNext * σk := rfl
    rw [heq_w, heq_σ]
    have heq : (ρNext ^ 2)⁻¹ = 1 + σk := by
      have hρ_ne : ρNext ≠ 0 := hpos_N.1.ne'
      calc
        (ρNext ^ 2)⁻¹ = (ρNext ^ 2)⁻¹ * (ρNext ^ 2 * (1 + σk)) := by rw [hρ_sq, mul_one]
        _ = 1 + σk := by field_simp [hρ_ne]
    calc
      (wk / ρNext) * (1 / (ρNext * σk)) = wk * (((ρNext ^ 2)⁻¹) / σk) := by ring
      _ = wk * ((1 + σk) / σk) := by rw [heq]

/-- Linear growth lower bound on the adaptive Lasso weights:
$w_k \ge 1 + (\sqrt{1 + \sigma^{(0)}} - 1) k$ for all $k \ge 0$. -/
lemma lassoWeight_ge_linear {ρ0 σ0 τ0 : ℝ} (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (k : ℕ) :
    1 + (Real.sqrt (1 + σ0) - 1) * (k : ℝ) ≤ lassoWeight ρ0 σ0 τ0 k := by
  set a : ℝ := Real.sqrt (1 + σ0) - 1
  have ha_pos : 0 < a := sub_pos.mpr (by rw [Real.lt_sqrt (by positivity)]; linarith)
  have ha_sq : 2 * a + a ^ 2 = σ0 := by
    have hsqrt_sq : Real.sqrt (1 + σ0) ^ 2 = 1 + σ0 := Real.sq_sqrt (by positivity)
    dsimp only [a]
    linarith
  induction k with
  | zero => simp [lassoWeight_zero]
  | succ k ih =>
    have hpos := lassoStepParams_pos hρ0 hσ0 hτ0 k
    have hpos_N := lassoStepParams_pos hρ0 hσ0 hτ0 (k + 1)
    have hinv := lassoStepParams_invariants hρ0 hσ0 hτ0 k
    dsimp only at hinv
    set wk := lassoWeight ρ0 σ0 τ0 k
    set wNext := lassoWeight ρ0 σ0 τ0 (k + 1)
    have hwk_pos : 0 < wk := by
      have : (lassoStepParams ρ0 σ0 τ0 k).2.2 = wk * τ0 := hinv.1
      nlinarith [hpos.2.2, hτ0]
    have hwN_pos : 0 < wNext := div_pos hwk_pos hpos_N.1
    have hsq_rec : wNext ^ 2 = wk ^ 2 + σ0 * wk := by
      have hσk : (lassoStepParams ρ0 σ0 τ0 k).2.1 = σ0 / wk := hinv.2.1
      have hρ_sq := hinv.2.2.2.1
      have h_inv_sq : ((lassoStepParams ρ0 σ0 τ0 (k + 1)).1 ^ 2)⁻¹ = 1 + σ0 / wk := by
        rw [hσk] at hρ_sq
        have hρ_ne : (lassoStepParams ρ0 σ0 τ0 (k + 1)).1 ≠ 0 := hpos_N.1.ne'
        calc
          ((lassoStepParams ρ0 σ0 τ0 (k + 1)).1 ^ 2)⁻¹
              = ((lassoStepParams ρ0 σ0 τ0 (k + 1)).1 ^ 2)⁻¹ *
                  ((lassoStepParams ρ0 σ0 τ0 (k + 1)).1 ^ 2 * (1 + σ0 / wk)) := by
                    rw [hρ_sq, mul_one]
          _ = 1 + σ0 / wk := by field_simp [hρ_ne]
      calc
        wNext ^ 2 = (wk / (lassoStepParams ρ0 σ0 τ0 (k + 1)).1) ^ 2 := rfl
        _ = wk ^ 2 * ((lassoStepParams ρ0 σ0 τ0 (k + 1)).1 ^ 2)⁻¹ := by ring
        _ = wk ^ 2 * (1 + σ0 / wk) := by rw [h_inv_sq]
        _ = wk ^ 2 + σ0 * wk := by field_simp [hwk_pos.ne']
    have hrhs_pos : 0 ≤ 1 + a * ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← sq_le_sq₀ hrhs_pos hwN_pos.le, hsq_rec]
    have h1 : (1 + a * (k : ℝ)) ^ 2 ≤ wk ^ 2 := by
      have hk_nn : 0 ≤ 1 + a * (k : ℝ) := by positivity
      exact sq_le_sq' (by linarith) ih
    have h2 : (1 + a * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
        (1 + a * (k : ℝ)) ^ 2 + σ0 * (1 + a * (k : ℝ)) := by
      push_cast
      have hk_ge1 : 1 ≤ 1 + a * (k : ℝ) := by linarith [mul_nonneg ha_pos.le (Nat.cast_nonneg k)]
      nlinarith [ha_sq, sq_nonneg a]
    have h3 : σ0 * (1 + a * (k : ℝ)) ≤ σ0 * wk := mul_le_mul_of_nonneg_left ih hσ0.le
    linarith

/-- Quadratic lower bound on the accumulated ergodic weight $\sum_{k=0}^{N-1} w_k$. -/
lemma sum_lassoWeight_ge {ρ0 σ0 τ0 : ℝ} (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (N : ℕ) :
    (N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)) ≤
      ∑ k ∈ Finset.range N, lassoWeight ρ0 σ0 τ0 k := by
  set a : ℝ := Real.sqrt (1 + σ0) - 1
  have hsum_k : (∑ k ∈ Finset.range N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    (N : ℝ) + (a / 2) * ((N : ℝ) * ((N : ℝ) - 1))
        = ∑ k ∈ Finset.range N, (1 + a * (k : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, ← Finset.mul_sum, hsum_k]
          ring
    _ ≤ ∑ k ∈ Finset.range N, lassoWeight ρ0 σ0 τ0 k :=
          Finset.sum_le_sum fun k _ ↦ lassoWeight_ge_linear hρ0 hσ0 hτ0 k

lemma lassoWeight_pos {ρ0 σ0 τ0 : ℝ} (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (k : ℕ) : 0 < lassoWeight ρ0 σ0 τ0 k := by
  have hinv := lassoStepParams_invariants hρ0 hσ0 hτ0 k
  have hpos := lassoStepParams_pos hρ0 hσ0 hτ0 k
  dsimp only at hinv
  have hτk : (lassoStepParams ρ0 σ0 τ0 k).2.2 = lassoWeight ρ0 σ0 τ0 k * τ0 := hinv.1
  nlinarith [hpos.2.2, hτ0]

lemma lassoWeight_ge_one {ρ0 σ0 τ0 : ℝ} (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (k : ℕ) : 1 ≤ lassoWeight ρ0 σ0 τ0 k := by
  have h := lassoWeight_ge_linear hρ0 hσ0 hτ0 k
  have ha : 0 ≤ Real.sqrt (1 + σ0) - 1 := sub_nonneg.mpr
    (by rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith)
  nlinarith [mul_nonneg ha (Nat.cast_nonneg k)]

/-! ### 2. Adaptive Lasso Lyapunov potential and ergodic $O(1 / k^2)$ saddle-gap bound -/

/-- Adaptive Lyapunov potential for the Lasso nonlinear PDHG sequence Eq. (14) at
step $M$ relative to reference point $(\theta, s) \in \mathbb{R}^n \times [0, 1]^m$:
$$V_M(\theta, s) = \frac{1}{2\tau^{(0)}}\|\theta - \theta^{(M)}\|_2^2 +
\frac{w_M}{\sigma^{(M)}} D_H(s, s^{(M)}) +
\frac{1}{2\tau^{(0)}}\|\theta^{(M)} - \theta^{(M-1)}\|_2^2 +
\mathbf{1}_{M \ge 1}\, w_{M-1}\langle s^{(M)} - s, A(\theta^{(M)} - \theta^{(M-1)})\rangle.$$ -/
@[expose] noncomputable def lassoLyapunov (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ0 σ0 τ0 : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m))
    (seq : ℕ → PDHGState m n) (M : ℕ) : ℝ :=
  let w := lassoWeight ρ0 σ0 τ0
  let σM := (lassoStepParams ρ0 σ0 τ0 M).2.1
  (2 * τ0)⁻¹ * ‖θ - (seq M).θCurr‖ ^ 2 +
    w M * σM⁻¹ * klBregmanDivReal m s (seq M).sCurr +
    (2 * τ0)⁻¹ * ‖(seq M).θCurr - (seq M).θPrev‖ ^ 2 +
    if M = 0 then 0 else
      w (M - 1) * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq M).sCurr - s)
        (A.toEuclideanLin ((seq M).θCurr - (seq M).θPrev))

lemma lassoLyapunov_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ0 σ0 τ0 : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m))
    (seq : ℕ → PDHGState m n) (M : ℕ) :
    lassoLyapunov m n A ρ0 σ0 τ0 θ s seq M =
      (2 * τ0)⁻¹ * ‖θ - (seq M).θCurr‖ ^ 2 +
        lassoWeight ρ0 σ0 τ0 M * (lassoStepParams ρ0 σ0 τ0 M).2.1⁻¹ *
          klBregmanDivReal m s (seq M).sCurr +
        (2 * τ0)⁻¹ * ‖(seq M).θCurr - (seq M).θPrev‖ ^ 2 +
        if M = 0 then 0 else
          lassoWeight ρ0 σ0 τ0 (M - 1) * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
            ((seq M).sCurr - s) (A.toEuclideanLin ((seq M).θCurr - (seq M).θPrev)) := rfl

lemma lassoLyapunov_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 ρ0 σ0 τ0 : ℝ)
    (θ0 θ : EuclideanSpace ℝ (Fin n)) (s0 s : EuclideanSpace ℝ (Fin m)) :
    lassoLyapunov m n A ρ0 σ0 τ0 θ s (lassoSeq m n A y lam1 ρ0 σ0 τ0 θ0 s0) 0 =
      (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
  simp [lassoLyapunov_def, lassoStepParams_zero, lassoWeight_zero, lassoSeq_zero]

lemma lassoLyapunov_sub_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ0 σ0 τ0 : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m))
    (seq : ℕ → PDHGState m n) (M : ℕ) :
    lassoLyapunov m n A ρ0 σ0 τ0 θ₁ s seq M - lassoLyapunov m n A ρ0 σ0 τ0 θ₂ s seq M =
      (2 * τ0)⁻¹ * (‖θ₁ - (seq M).θCurr‖ ^ 2 - ‖θ₂ - (seq M).θCurr‖ ^ 2) := by
  simp only [lassoLyapunov_def]
  ring

private lemma matOpNorm_sq_le_of_step {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) {σ0 τ0 β : ℝ} (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ β ^ 2 * (4 / (m : ℝ))) :
    matOpNorm A ^ 2 ≤ β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : 0 < (m : ℝ) * τ0 * σ0 := mul_pos (mul_pos hm_pos hτ0) hσ0
  rw [show β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0)) = (β ^ 2 * 4) / ((m : ℝ) * τ0 * σ0) by ring,
    le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hstep hm_pos.le
  have heq_r : (m : ℝ) * (β ^ 2 * (4 / (m : ℝ))) = β ^ 2 * 4 := by
    field_simp [hm_pos.ne']
  nlinarith [hmul, heq_r, show matOpNorm A ^ 2 * ((m : ℝ) * τ0 * σ0) =
    (m : ℝ) * (τ0 * σ0 * matOpNorm A ^ 2) by ring]

/-- One-step descent for `lassoLyapunov` with relaxation parameter $\beta \in (0, 1]$ satisfying
$\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 \le \beta^2 \cdot \frac{4}{m}$. -/
lemma lasso_oneStep_lyapunov {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 β : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0) (hβ_pos : 0 < β)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ β ^ 2 * (4 / (m : ℝ)))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    (θ : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    let σk := (lassoStepParams ρ0 σ0 τ0 k).2.1
    (m : ℝ) * w k * (saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s -
        saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr) +
      lassoLyapunov m n A ρ0 σ0 τ0 θ s seq (k + 1) +
      (1 - β) * ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
        w k * σk⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) ≤
      lassoLyapunov m n A ρ0 σ0 τ0 θ s seq k := by
  intro seq w σk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos_k := lassoStepParams_pos hρ0_pos hσ0 hτ0 k
  have hinv_k := lassoStepParams_invariants hρ0_pos hσ0 hτ0 k
  have hw_pos : ∀ j : ℕ, 0 < w j := lassoWeight_pos hρ0_pos hσ0 hτ0
  dsimp only at hinv_k
  have hsCurr := lassoSeq_sCurr_mem_Ioo A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 hs0 k
  have h1 := oneStep_saddle_gap_le hm A y (ρ := (lassoStepParams ρ0 σ0 τ0 k).1)
    hlam zero_le_one le_rfl hpos_k.2.1 hpos_k.2.2 (seq k) hsCurr θ hs
  have hstNext_eq :
      pdhgStep m n A y ((m : ℝ) * lam * 1) ((m : ℝ) * lam * (1 - 1))
        (lassoStepParams ρ0 σ0 τ0 k).1 (lassoStepParams ρ0 σ0 τ0 k).2.1
        (lassoStepParams ρ0 σ0 τ0 k).2.2 (seq k) = seq (k + 1) := by
    dsimp only [seq]
    rw [lassoSeq_succ]
    simp only [mul_one, sub_self, mul_zero]
  dsimp only at h1
  rw [hstNext_eq] at h1
  simp only [sub_self, mul_zero, zero_mul, add_zero, one_div] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (hw_pos k).le
  have hw_τ : w k * (2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹ = (2 * τ0)⁻¹ := by
    have hτk : (lassoStepParams ρ0 σ0 τ0 k).2.2 = w k * τ0 := hinv_k.1
    rw [hτk]
    field_simp [(hw_pos k).ne', hτ0.ne']
  have hw_σN : w k * ((1 + σk) / σk) =
      w (k + 1) * (lassoStepParams ρ0 σ0 τ0 (k + 1)).2.1⁻¹ := by
    simpa only [one_div, σk] using hinv_k.2.2.2.2.2.symm
  have hinner_split :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - s)
          (A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr -
            (lassoStepParams ρ0 σ0 τ0 k).1 • ((seq k).θCurr - (seq k).θPrev))) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - s)
            (A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)) -
          (lassoStepParams ρ0 σ0 τ0 k).1 *
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - s)
              (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) -
          (lassoStepParams ρ0 σ0 τ0 k).1 *
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - (seq k).sCurr)
              (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) := by
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    have hsp : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - s)
          (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - s)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - (seq k).sCurr)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) := by
      rw [← inner_add_left]; congr 1; abel
    rw [hsp]; ring
  rw [hinner_split] at hmul
  simp only [mul_add, mul_sub] at hmul
  change w k * ((m : ℝ) * saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s) -
        w k * ((m : ℝ) * saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr) +
      w k * ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹ * ‖θ - (seq (k + 1)).θCurr‖ ^ 2) +
      w k * (((1 + σk) / σk) * klBregmanDivReal m s (seq (k + 1)).sCurr) ≤
    w k * ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹ * ‖θ - (seq k).θCurr‖ ^ 2) +
      w k * (σk⁻¹ * klBregmanDivReal m s (seq k).sCurr) -
      w k * ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹ * ‖(seq (k + 1)).θCurr - (seq k).θCurr‖ ^ 2) -
      w k * (σk⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) -
      (w k * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - s)
          (A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)) -
        w k * ((lassoStepParams ρ0 σ0 τ0 k).1 *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - s)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))) -
        w k * ((lassoStepParams ρ0 σ0 τ0 k).1 *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - (seq k).sCurr)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)))) at hmul
  rw [← mul_assoc (w k) (m : ℝ), mul_comm (w k) (m : ℝ),
    ← mul_assoc (w k) (m : ℝ), mul_comm (w k) (m : ℝ),
    ← mul_assoc (w k) ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹),
    ← mul_assoc (w k) ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹),
    ← mul_assoc (w k) ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹),
    ← mul_assoc (w k) ((1 + σk) / σk),
    ← mul_assoc (w k) σk⁻¹,
    ← mul_assoc (w k) σk⁻¹,
    ← mul_assoc (w k) (lassoStepParams ρ0 σ0 τ0 k).1,
    ← mul_assoc (w k) (lassoStepParams ρ0 σ0 τ0 k).1,
    hw_τ, hw_σN, ← mul_sub ((m : ℝ) * w k)] at hmul
  have hcross_k :
      w k * (lassoStepParams ρ0 σ0 τ0 k).1 *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - (seq k).sCurr)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) ≤
        β * ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
          w k * σk⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) := by
    cases k with
    | zero =>
      have h0 : (seq 0).θCurr - (seq 0).θPrev = 0 := by simp [seq]
      have hkl_nn : 0 ≤ β * (w 0 * σk⁻¹ * klBregmanDivReal m (seq 1).sCurr (seq 0).sCurr) :=
        mul_nonneg hβ_pos.le (mul_nonneg (mul_nonneg (hw_pos 0).le
          (inv_nonneg.mpr hpos_k.2.1.le)) (klBregmanDivReal_nonneg m _ _))
      rw [h0, map_zero, inner_zero_right, mul_zero, norm_zero, sq, mul_zero, mul_zero, zero_add]
      exact hkl_nn
    | succ j =>
      have hρ_lt : (lassoStepParams ρ0 σ0 τ0 (j + 1)).1 < 1 := lassoStepParams_rho_lt_one hσ0 j
      have hsNext := lassoSeq_sCurr_mem_Ioo A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 hs0 (j + 2)
      have hfin : klBregmanDiv m (seq (j + 2)).sCurr (seq (j + 1)).sCurr ≠ ⊤ :=
        klBregmanDiv_ne_top_of_mem_Ioo (fun i ↦ Set.Ioo_subset_Icc_self (hsNext i)) hsCurr
      have hkl_pinsker :
          (2 / (m : ℝ)) * l1Norm ((seq (j + 2)).sCurr - (seq (j + 1)).sCurr) ^ 2 ≤
            klBregmanDivReal m (seq (j + 2)).sCurr (seq (j + 1)).sCurr :=
        two_div_m_mul_l1Norm_sq_le_klBregmanDivReal hm
          (fun i ↦ Set.Ioo_subset_Icc_self (hsNext i))
          (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
      have habs :
          |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (j + 2)).sCurr - (seq (j + 1)).sCurr)
            (A.toEuclideanLin ((seq (j + 1)).θCurr - (seq (j + 1)).θPrev))| ≤
          matOpNorm A * l1Norm ((seq (j + 2)).sCurr - (seq (j + 1)).sCurr) *
            ‖(seq (j + 1)).θCurr - (seq (j + 1)).θPrev‖ :=
        inner_le_matOpNorm A _ _
      set u : ℝ := l1Norm ((seq (j + 2)).sCurr - (seq (j + 1)).sCurr)
      set v : ℝ := ‖(seq (j + 1)).θCurr - (seq (j + 1)).θPrev‖
      set rk := (lassoStepParams ρ0 σ0 τ0 (j + 1)).1
      set wk := w (j + 1)
      have h_wk_pos : 0 < wk := hw_pos (j + 1)
      have hcoef : (wk * rk * matOpNorm A) ^ 2 ≤
          4 * (β * (wk * σk⁻¹ * (2 / (m : ℝ)))) * (β * (2 * τ0)⁻¹) := by
        have hσk : σk = σ0 / wk := hinv_k.2.1
        have heq_rhs : 4 * (β * (wk * σk⁻¹ * (2 / (m : ℝ)))) * (β * (2 * τ0)⁻¹) =
            wk ^ 2 * (β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0))) := by
          rw [hσk]
          field_simp [hm_pos.ne', hτ0.ne', hσ0.ne', h_wk_pos.ne']
        rw [heq_rhs]
        have hrk_sq : rk ^ 2 ≤ 1 := by nlinarith [hpos_k.1, hρ_lt]
        have hA_le := matOpNorm_sq_le_of_step hm A hσ0 hτ0 hstep
        have h1 : (wk * rk * matOpNorm A) ^ 2 = wk ^ 2 * (rk ^ 2 * matOpNorm A ^ 2) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hrk_sq
          (sq_nonneg _)).trans (by simpa using hA_le)) (sq_nonneg _)
      have hc2_pos : 0 < β * (wk * σk⁻¹ * (2 / (m : ℝ))) :=
        mul_pos hβ_pos (mul_pos (mul_pos h_wk_pos (inv_pos.mpr hpos_k.2.1))
          (div_pos two_pos hm_pos))
      have hyoung := young_mul_le_of_sq_le hc2_pos hcoef (u := u) (v := v)
      have hkl_mul := mul_le_mul_of_nonneg_left hkl_pinsker
        (mul_nonneg hβ_pos.le (mul_nonneg h_wk_pos.le (inv_nonneg.mpr hpos_k.2.1.le)))
      have hle_pos := le_abs_self (@inner ℝ (EuclideanSpace ℝ (Fin m)) _
        ((seq (j + 2)).sCurr - (seq (j + 1)).sCurr)
        (A.toEuclideanLin ((seq (j + 1)).θCurr - (seq (j + 1)).θPrev)))
      have hmul_wk :
          wk * rk * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
              ((seq (j + 2)).sCurr - (seq (j + 1)).sCurr)
              (A.toEuclideanLin ((seq (j + 1)).θCurr - (seq (j + 1)).θPrev)) ≤
            wk * rk * matOpNorm A * u * v := by
        have h := mul_le_mul_of_nonneg_left (hle_pos.trans habs)
          (mul_nonneg h_wk_pos.le hpos_k.1.le)
        linarith
      linarith [hmul_wk, hyoung, hkl_mul]
  have htel_link :
      (if k = 0 then (0 : ℝ) else w (k - 1) *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - s)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))) =
        w k * (lassoStepParams ρ0 σ0 τ0 k).1 *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - s)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) := by
    cases k with
    | zero => simp [seq]
    | succ k' =>
      have hpos := lassoStepParams_pos hρ0_pos hσ0 hτ0 (k' + 1)
      have hw_rel : w (k' + 1) * (lassoStepParams ρ0 σ0 τ0 (k' + 1)).1 = w k' := by
        dsimp only [w]
        rw [lassoWeight_succ]
        dsimp only
        rw [div_mul_cancel₀ _ hpos.1.ne']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, hw_rel]
  have hprev_eq : (seq (k + 1)).θPrev = (seq k).θCurr := rfl
  rw [lassoLyapunov_def, lassoLyapunov_def]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
  rw [hprev_eq]
  linarith [hmul, hcross_k, htel_link]

/-- Coercive lower bound for `lassoLyapunov` with relaxation $\beta > 0$ satisfying
$\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 \le \beta^2 \cdot \frac{4}{m}$:
$$\frac{1}{2\tau^{(0)}}\|\theta - \theta^{(M)}\|_2^2 +
(1 - \beta)\Bigl(\frac{w_M^2}{\sigma^{(0)}} D_H(s, s^{(M)}) +
\frac{1}{2\tau^{(0)}}\|\theta^{(M)} - \theta^{(M-1)}\|_2^2\Bigr) \le V_M(\theta, s).$$ -/
lemma lassoLyapunov_coercive_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 β : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0) (hβ_pos : 0 < β)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ β ^ 2 * (4 / (m : ℝ)))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    (θ : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) (M : ℕ) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    (2 * τ0)⁻¹ * ‖θ - (seq M).θCurr‖ ^ 2 +
      (1 - β) * (w M ^ 2 * σ0⁻¹ * klBregmanDivReal m s (seq M).sCurr +
        (2 * τ0)⁻¹ * ‖(seq M).θCurr - (seq M).θPrev‖ ^ 2) ≤
      lassoLyapunov m n A ρ0 σ0 τ0 θ s seq M := by
  intro seq w
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos_M := lassoStepParams_pos hρ0_pos hσ0 hτ0 M
  have hinv_M := lassoStepParams_invariants hρ0_pos hσ0 hτ0 M
  dsimp only at hinv_M
  have hw_pos : ∀ j : ℕ, 0 < w j := lassoWeight_pos hρ0_pos hσ0 hτ0
  have hwσ_eq : w M * (lassoStepParams ρ0 σ0 τ0 M).2.1⁻¹ = w M ^ 2 * σ0⁻¹ := by
    have hσM : (lassoStepParams ρ0 σ0 τ0 M).2.1 = σ0 / w M := hinv_M.2.1
    rw [hσM]
    field_simp [(hw_pos M).ne', hσ0.ne']
  rw [lassoLyapunov_def]
  cases M with
  | zero =>
    simp only [↓reduceIte, add_zero]
    have hprev0 : (seq 0).θCurr - (seq 0).θPrev = 0 := by simp [seq]
    rw [hprev0, norm_zero, zero_pow two_ne_zero, mul_zero, hwσ_eq]
    simp only [add_zero]
    have hkl_nn : 0 ≤ w 0 ^ 2 * σ0⁻¹ * klBregmanDivReal m s (seq 0).sCurr :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le)) (klBregmanDivReal_nonneg m _ _)
    have h1β : 1 - β ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_right h1β hkl_nn]
  | succ N =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    have hN1 : N + 1 = N + 1 := rfl
    have hw_le : w N ≤ w (N + 1) := by
      have hρ_lt : (lassoStepParams ρ0 σ0 τ0 (N + 1)).1 < 1 := lassoStepParams_rho_lt_one hσ0 N
      have hpos_N1 := lassoStepParams_pos hρ0_pos hσ0 hτ0 (N + 1)
      dsimp only [w, lassoWeight]
      exact (le_div_iff₀ hpos_N1.1).mpr (mul_le_of_le_one_right (hw_pos N).le hρ_lt.le)
    have hsCurr := lassoSeq_sCurr_mem_Ioo A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 hs0 (N + 1)
    have hfin : klBregmanDiv m s (seq (N + 1)).sCurr ≠ ⊤ :=
      klBregmanDiv_ne_top_of_mem_Ioo hs hsCurr
    have hkl_pinsker :
        (2 / (m : ℝ)) * l1Norm ((seq (N + 1)).sCurr - s) ^ 2 ≤
          klBregmanDivReal m s (seq (N + 1)).sCurr := by
      have hsym : l1Norm ((seq (N + 1)).sCurr - s) = l1Norm (s - (seq (N + 1)).sCurr) := by
        rw [← neg_sub s (seq (N + 1)).sCurr, l1Norm_neg]
      rw [hsym]
      exact two_div_m_mul_l1Norm_sq_le_klBregmanDivReal hm hs
        (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
    have habs :
        |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (N + 1)).sCurr - s)
          (A.toEuclideanLin ((seq (N + 1)).θCurr - (seq (N + 1)).θPrev))| ≤
        matOpNorm A * l1Norm ((seq (N + 1)).sCurr - s) *
          ‖(seq (N + 1)).θCurr - (seq (N + 1)).θPrev‖ :=
      inner_le_matOpNorm A _ _
    set u : ℝ := l1Norm ((seq (N + 1)).sCurr - s)
    set v : ℝ := ‖(seq (N + 1)).θCurr - (seq (N + 1)).θPrev‖
    set σN1 := (lassoStepParams ρ0 σ0 τ0 (N + 1)).2.1
    have h_wN1_pos : 0 < w (N + 1) := hw_pos (N + 1)
    have h_σN1_pos : 0 < σN1 := hpos_M.2.1
    have hcoef : (w N * matOpNorm A) ^ 2 ≤
        4 * (β * (w (N + 1) * σN1⁻¹ * (2 / (m : ℝ)))) * (β * (2 * τ0)⁻¹) := by
      have hσN1 : σN1 = σ0 / w (N + 1) := hinv_M.2.1
      have heq_rhs : 4 * (β * (w (N + 1) * σN1⁻¹ * (2 / (m : ℝ)))) * (β * (2 * τ0)⁻¹) =
          w (N + 1) ^ 2 * (β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0))) := by
        rw [hσN1]
        field_simp [hm_pos.ne', hτ0.ne', hσ0.ne', h_wN1_pos.ne']
      rw [heq_rhs]
      have hw_sq : w N ^ 2 ≤ w (N + 1) ^ 2 :=
        sq_le_sq' (by linarith [hw_pos N, hw_pos (N + 1)]) hw_le
      have hA_le := matOpNorm_sq_le_of_step hm A hσ0 hτ0 hstep
      calc
        (w N * matOpNorm A) ^ 2 = w N ^ 2 * matOpNorm A ^ 2 := by ring
        _ ≤ w (N + 1) ^ 2 * (β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0))) :=
            mul_le_mul hw_sq hA_le (sq_nonneg _) (sq_nonneg _)
    have hyoung := young_mul_le_of_sq_le
      (by positivity : 0 < β * (w (N + 1) * σN1⁻¹ * (2 / (m : ℝ)))) hcoef (u := u) (v := v)
    have hkl_mul := mul_le_mul_of_nonneg_left hkl_pinsker
      (mul_nonneg hβ_pos.le (mul_nonneg h_wN1_pos.le (inv_nonneg.mpr h_σN1_pos.le)))
    have hle_neg := neg_le_abs (@inner ℝ (EuclideanSpace ℝ (Fin m)) _
      ((seq (N + 1)).sCurr - s) (A.toEuclideanLin ((seq (N + 1)).θCurr - (seq (N + 1)).θPrev)))
    have hmul_wk :
        -(w N * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (N + 1)).sCurr - s)
            (A.toEuclideanLin ((seq (N + 1)).θCurr - (seq (N + 1)).θPrev))) ≤
          w N * matOpNorm A * u * v := by
      have h := mul_le_mul_of_nonneg_left (hle_neg.trans habs) (hw_pos N).le
      linarith
    have hfinal_cross :
        -(w N * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (N + 1)).sCurr - s)
            (A.toEuclideanLin ((seq (N + 1)).θCurr - (seq (N + 1)).θPrev))) ≤
          β * ((2 * τ0)⁻¹ * ‖(seq (N + 1)).θCurr - (seq (N + 1)).θPrev‖ ^ 2 +
            w (N + 1) * σN1⁻¹ * klBregmanDivReal m s (seq (N + 1)).sCurr) := by
      linarith [hmul_wk, hyoung, hkl_mul]
    rw [← hwσ_eq]
    linarith [hfinal_cross]

/-- **Weighted ergodic saddle-gap bound** for the adaptive Lasso PDHG algorithm
(Eq. (13), Eq. (14) repaired):
whenever $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 \le \frac{4}{m}$ (in particular for
$\sigma^{(0)} = \frac{2}{m \tau^{(0)} \|A\|_{\mathrm{op}}^2}$), for every $N \ge 1$ and
reference $(\theta, s) \in \mathbb{R}^n \times [0, 1]^m$,
$$m W_N \bigl(L(\bar{\theta}^{(N)}, s) - L(\theta, \bar{s}^{(N)})\bigr) \le
\frac{1}{2\tau^{(0)}}\|\theta - \theta^{(0)}\|_2^2 + \frac{1}{\sigma^{(0)}} D_H(s, s^{(0)}).$$ -/
theorem lasso_ergodic_gap_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ 4 / (m : ℝ))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    (θ : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) (hN : 0 < N) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    let W := ∑ k ∈ Finset.range N, w k
    let θBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).θCurr
    let sBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).sCurr
    (m : ℝ) * W * (saddleLagrangian m n A y 1 lam θBar s -
        saddleLagrangian m n A y 1 lam θ sBar) ≤
      (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
  intro seq w W θBar sBar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw_pos : ∀ k : ℕ, 0 < w k := lassoWeight_pos hρ0_pos hσ0 hτ0
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hw_pos k) ⟨0, Finset.mem_range.mpr hN⟩
  have hstep1 : τ0 * σ0 * matOpNorm A ^ 2 ≤ (1 : ℝ) ^ 2 * (4 / (m : ℝ)) := by simpa using hstep
  have htel : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (m : ℝ) * w k *
          (saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s -
            saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr) +
        lassoLyapunov m n A ρ0 σ0 τ0 θ s seq M ≤
      (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact le_of_eq (lassoLyapunov_zero A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 θ s0 s)
    | succ M ih =>
      have hk := lasso_oneStep_lyapunov hm A y hlam hρ0_pos hσ0 hτ0 zero_lt_one hstep1
        θ0 hs0 θ hs M
      dsimp only at hk
      rw [sub_self, zero_mul, add_zero] at hk
      rw [Finset.sum_range_succ]
      linarith [ih, hk]
  have hcoerc := lassoLyapunov_coercive_le hm A y (lam := lam) hρ0_pos hσ0 hτ0 zero_lt_one
    hstep1 θ0 hs0 θ hs N
  dsimp only at hcoerc
  rw [sub_self, zero_mul, add_zero] at hcoerc
  have hsum_le :
      ∑ k ∈ Finset.range N, (m : ℝ) * w k *
          (saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s -
            saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr) ≤
        (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
    have hθ_nn : 0 ≤ (2 * τ0)⁻¹ * ‖θ - (seq N).θCurr‖ ^ 2 := by positivity
    linarith [htel N, hcoerc]
  have hconv_primal :
      saddleLagrangian m n A y 1 lam θBar s ≤
        W⁻¹ * ∑ k ∈ Finset.range N, w k *
          saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s := by
    have hconv : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin n) ↦ saddleLagrangian m n A y 1 lam z s) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ saddleLagrangian m n A y 1 lam z s) =
          fun z ↦ -((m : ℝ)⁻¹ * psiFunReal m s) +
            (-((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin z)) +
              lam * l1Norm z) := by
        ext z; rw [saddleLagrangian_def, elasticNetPenalty_def]; ring
      rw [heq]
      refine (convexOn_const _ convex_univ).add ?_
      have hlin_conv : ConvexOn ℝ Set.univ
          (fun z : EuclideanSpace ℝ (Fin n) ↦
            -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin z))) := by
        refine ⟨convex_univ, fun x _ z _ a b _ _ _ ↦ ?_⟩
        simp only [smul_eq_mul, map_add, map_smul, inner_add_right, real_inner_smul_right]
        exact le_of_eq (by ring)
      exact hlin_conv.add ((convexOn_l1Norm n).smul hlam)
    have hj := hconv.map_sum_le (t := Finset.range N) (w := fun k ↦ W⁻¹ * w k)
      (p := fun k ↦ (seq (k + 1)).θCurr)
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_pos k).le)
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne')
      (fun k _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hj
    have heq_bar : θBar = ∑ k ∈ Finset.range N, (W⁻¹ * w k) • (seq (k + 1)).θCurr := by
      dsimp only [θBar]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    have heq_rhs : (∑ k ∈ Finset.range N, (W⁻¹ * w k) *
          saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s) =
        W⁻¹ * ∑ k ∈ Finset.range N, w k *
          saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← heq_bar, heq_rhs] at hj
    exact hj
  have hconc_dual :
      W⁻¹ * ∑ k ∈ Finset.range N, w k *
          saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr ≤
        saddleLagrangian m n A y 1 lam θ sBar := by
    have hconc : ConcaveOn ℝ {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1}
        (fun z : EuclideanSpace ℝ (Fin m) ↦ saddleLagrangian m n A y 1 lam θ z) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ saddleLagrangian m n A y 1 lam θ z) =
          fun z ↦ -((m : ℝ)⁻¹ * psiFunReal m z) +
            (-((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - z) (A.toEuclideanLin θ)) +
              elasticNetPenalty 1 lam θ) := by
        ext z; rw [saddleLagrangian_def]; ring
      rw [heq]
      have hψ_conc : ConcaveOn ℝ {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1}
          (fun z ↦ -((m : ℝ)⁻¹ * psiFunReal m z)) := by
        have hc := ((convexOn_psiFunReal m).smul (inv_nonneg.mpr hm_pos.le)).neg
        simpa [Pi.neg_def, Pi.smul_def, smul_eq_mul] using hc
      have haff_conc : ConcaveOn ℝ {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1}
          (fun z ↦ -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - z)
            (A.toEuclideanLin θ)) + elasticNetPenalty 1 lam θ) := by
        refine ⟨(convexOn_psiFunReal m).1, fun x _ z _ a b _ _ hab ↦ ?_⟩
        simp only [smul_eq_mul, inner_sub_left, inner_add_left, real_inner_smul_left]
        have heq_y : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) =
            (a + b) * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) := by
          rw [hab, one_mul]
        have heq_e : elasticNetPenalty 1 lam θ = (a + b) * elasticNetPenalty 1 lam θ := by
          rw [hab, one_mul]
        conv_rhs => rw [heq_y, heq_e]
        exact le_of_eq (by ring)
      exact hψ_conc.add haff_conc
    have hj := hconc.le_map_sum (t := Finset.range N) (w := fun k ↦ W⁻¹ * w k)
      (p := fun k ↦ (seq (k + 1)).sCurr)
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_pos k).le)
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne')
      (fun k _ i ↦ Set.Ioo_subset_Icc_self
        (lassoSeq_sCurr_mem_Ioo A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 hs0 (k + 1) i))
    simp only [smul_eq_mul] at hj
    have heq_bar : sBar = ∑ k ∈ Finset.range N, (W⁻¹ * w k) • (seq (k + 1)).sCurr := by
      dsimp only [sBar]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    have heq_lhs : (∑ k ∈ Finset.range N, (W⁻¹ * w k) *
          saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr) =
        W⁻¹ * ∑ k ∈ Finset.range N, w k *
          saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← heq_bar, heq_lhs] at hj
    exact hj
  have hdiff_le :
      (m : ℝ) * W * (saddleLagrangian m n A y 1 lam θBar s -
          saddleLagrangian m n A y 1 lam θ sBar) ≤
        ∑ k ∈ Finset.range N, (m : ℝ) * w k *
          (saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s -
            saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr) := by
    have h1 := sub_le_sub hconv_primal hconc_dual
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm_pos.le hW_pos.le)
    have heq_lhs : (m : ℝ) * W * (W⁻¹ * ∑ k ∈ Finset.range N, w k *
          saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s -
        W⁻¹ * ∑ k ∈ Finset.range N, w k *
          saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr) =
        ∑ k ∈ Finset.range N, (m : ℝ) * w k *
          (saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr s -
            saddleLagrangian m n A y 1 lam θ (seq (k + 1)).sCurr) := by
      rw [← mul_sub, ← mul_assoc, mul_assoc (m : ℝ) W W⁻¹, mul_inv_cancel₀ hW_pos.ne', mul_one,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact hmul.trans_eq heq_lhs
  exact hdiff_le.trans hsum_le

/-- **Lasso $O(1 / k^2)$ ergodic saddle-gap bound** (Eq. (14) repaired):
$$L(\bar{\theta}^{(N)}, s) - L(\theta, \bar{s}^{(N)}) \le
\frac{\frac{1}{2\tau^{(0)}}\|\theta - \theta^{(0)}\|_2^2 + \frac{1}{\sigma^{(0)}} D_H(s, s^{(0)})}
{m \left(N + \frac{\sqrt{1 + \sigma^{(0)}} - 1}{2} N(N - 1)\right)}.$$ -/
theorem lasso_sublinear_rate_bound {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ 4 / (m : ℝ))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    (θ : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) (hN : 0 < N) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    let W := ∑ k ∈ Finset.range N, w k
    let θBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).θCurr
    let sBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).sCurr
    ((m : ℝ) * ((N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)))) *
        (saddleLagrangian m n A y 1 lam θBar s -
          saddleLagrangian m n A y 1 lam θ sBar) ≤
      (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
  intro seq w W θBar sBar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgap := lasso_ergodic_gap_le hm A y hlam hρ0_pos hσ0 hτ0 hstep θ0 hs0 θ hs N hN
  dsimp only at hgap
  have hW_ge := sum_lassoWeight_ge hρ0_pos hσ0 hτ0 N
  have hden_pos : 0 < (N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have ha_nn : 0 ≤ (Real.sqrt (1 + σ0) - 1) / 2 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (1 + σ0) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        linarith
      linarith
    have hprod_nn : 0 ≤ ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)) :=
      mul_nonneg ha_nn (mul_nonneg hN_pos.le hN1)
    linarith
  by_cases hsign : 0 ≤ saddleLagrangian m n A y 1 lam θBar s -
      saddleLagrangian m n A y 1 lam θ sBar
  · have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_ge hm_pos.le) hsign
    have heq_rhs : (m : ℝ) * W * (saddleLagrangian m n A y 1 lam θBar s -
          saddleLagrangian m n A y 1 lam θ sBar) =
        ((m : ℝ) * ∑ k ∈ Finset.range N, lassoWeight ρ0 σ0 τ0 k) *
          (saddleLagrangian m n A y 1 lam θBar s -
            saddleLagrangian m n A y 1 lam θ sBar) := rfl
    rw [heq_rhs] at hgap
    exact hmul.trans hgap
  · push Not at hsign
    have hlhs_neg : ((m : ℝ) * ((N : ℝ) +
          ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)))) *
        (saddleLagrangian m n A y 1 lam θBar s -
          saddleLagrangian m n A y 1 lam θ sBar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hm_pos hden_pos).le hsign.le
    have hrhs_nn : 0 ≤ (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 :=
      add_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hσ0.le)
        (klBregmanDivReal_nonneg m s s0))
    exact hlhs_neg.trans hrhs_nn

end LassoConvergence

end Papers.arxiv_2111_15426
