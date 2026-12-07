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
public import Papers.arxiv_2111_15426.Convergence
public import Papers.arxiv_2111_15426.ExplicitAlgorithm
public import Papers.arxiv_2111_15426.LassoConvergence
public import Papers.arxiv_2111_15426.Problem
public import Papers.arxiv_2111_15426.SaddlePoint

import PaperLib.Optimization.FirstOrder.GroupSparse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Adaptive Lasso Dual Rate, Residual Limit, Iterate Convergence, and Non-Vacuity

Formalizes the $O(1 / k^2)$ dual KL divergence rate, dual iterate convergence $s^{(k)} \to s^*$,
primal–dual residual criterion $\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$,
and full primal–dual iterate convergence $(\theta^{(k)}, s^{(k)}) \to (\theta^\infty, s^*)$ to a
saddle point for the adaptive Lasso nonlinear PDHG algorithm (Eq. (13),
Eq. (14) repaired), together with the concrete $m = 6, n = 2$ joint intended-domain
non-vacuity witness.

## Main declarations

- `Papers.arxiv_2111_15426.lasso_dual_kl_rate_le`,
  `Papers.arxiv_2111_15426.lasso_tendsto_dual`,
  `Papers.arxiv_2111_15426.lasso_tendsto_diff_zero`,
  `Papers.arxiv_2111_15426.lasso_tendsto_residual_zero`,
  `Papers.arxiv_2111_15426.lasso_tendsto_saddlePoint`,
  `Papers.arxiv_2111_15426.lasso_tendsto_saddlePoint_canonical`:
  $O(1 / k^2)$ dual KL divergence rate, dual convergence $s^{(k)} \to s^*$, residual criterion
  $\|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 \to 0$, and full primal–dual iterate convergence to
  a saddle point under $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < 4 / m$ (and canonically for
  $\sigma^{(0)} = 2 / (m \tau^{(0)} \|A\|_{\mathrm{op}}^2)$).
- `Papers.arxiv_2111_15426.nonVacuity_witness_elasticNet_and_lasso`:
  joint intended-domain non-vacuity witness on a genuine $m = 6, n = 2$ dataset.

## Source correspondence

- `2_methodology.tex`, Section 3:
  convergence criterion $\lim_{k \to \infty} \|u^{(k)} - v^{(k)}\|_2 = 0$ and iterate
  convergence $\{(\theta^{(k)}, s^{(k)})\} \to (\theta^*, s^*)$: `lasso_dual_kl_rate_le`,
  `lasso_tendsto_dual`, `lasso_tendsto_residual_zero`, `lasso_tendsto_saddlePoint`,
  `lasso_tendsto_saddlePoint_canonical`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2111_15426/Counterexamples.lean`
for the formal counterexamples establishing why the $4/m$ Pinsker factor and $2/m$ step-size
scaling in Eq. (14) are required.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section LassoIterateConvergence

/-! ### 3. Dual $O(1 / k^2)$ rate, residual criterion, and full iterate convergence -/

private lemma lasso_beta_params {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {σ0 τ0 : ℝ} (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ)) :
    let r := (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4
    let β := (r + 1) / 2
    0 < β ∧ β < 1 ∧ 0 < 1 - β ∧
      1 - β = (1 - (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4) / 2 ∧
      τ0 * σ0 * matOpNorm A ^ 2 ≤ β ^ 2 * (4 / (m : ℝ)) := by
  intro r β
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r]
    have hmul := mul_lt_mul_of_pos_left hstep_lt hm_pos
    rw [mul_div_cancel₀ 4 hm_pos.ne'] at hmul
    linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt : β < 1 := by dsimp only [β]; linarith
  have h1β_eq : 1 - β = (1 - (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4) / 2 := by
    dsimp only [β, r]; ring
  have hr_le : r ≤ β ^ 2 := by
    have hsq : 0 ≤ (r - 1) ^ 2 / 4 := by positivity
    have hid : β ^ 2 - r = (r - 1) ^ 2 / 4 := by dsimp only [β]; ring
    linarith
  have hstep_β : τ0 * σ0 * matOpNorm A ^ 2 ≤ β ^ 2 * (4 / (m : ℝ)) := by
    have heq : τ0 * σ0 * matOpNorm A ^ 2 = r * (4 / (m : ℝ)) := by
      dsimp only [r]; field_simp [hm_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hr_le (by positivity)
  exact ⟨hβ_pos, hβ_lt, sub_pos.mpr hβ_lt, h1β_eq, hstep_β⟩

private lemma lasso_lyapunov_descent_of_saddlePoint {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    {θ' : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y 1 lam θ' sStar) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    let β := ((m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4 + 1) / 2
    (∀ k : ℕ,
      lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq (k + 1) +
        (1 - β) * ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
          w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) ≤
        lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq k) ∧
    (∀ M : ℕ,
      (2 * τ0)⁻¹ * ‖θ' - (seq M).θCurr‖ ^ 2 +
        (1 - β) * (w M ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq M).sCurr +
          (2 * τ0)⁻¹ * ‖(seq M).θCurr - (seq M).θPrev‖ ^ 2) ≤
        lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq M) ∧
    (∃ L : ℝ, Tendsto (lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq) atTop (𝓝 L)) := by
  intro seq w β
  obtain ⟨hβ_pos, hβ_lt, h1β_pos, _, hstep_β⟩ := lasso_beta_params hm A hσ0 hτ0 hstep_lt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw_pos : ∀ k : ℕ, 0 < w k := lassoWeight_pos hρ0_pos hσ0 hτ0
  have hstep_k : ∀ k : ℕ,
      lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq (k + 1) +
        (1 - β) * ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
          w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) ≤
        lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq k := by
    intro k
    have h1 := lasso_oneStep_lyapunov hm A y hlam hρ0_pos hσ0 hτ0 hβ_pos hstep_β
      θ0 hs0 θ' hsp.1 k
    dsimp only at h1
    have hsNext_cc : ∀ i : Fin m, (seq (k + 1)).sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (lassoSeq_sCurr_mem_Ioo A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 hs0 (k + 1) i)
    have hgap_nn : 0 ≤ (m : ℝ) * w k *
        (saddleLagrangian m n A y 1 lam (seq (k + 1)).θCurr sStar -
          saddleLagrangian m n A y 1 lam θ' (seq (k + 1)).sCurr) := by
      have hL1 := hsp.2.1 (seq (k + 1)).sCurr hsNext_cc
      have hL2 := hsp.2.2 (seq (k + 1)).θCurr
      exact mul_nonneg (mul_nonneg hm_pos.le (hw_pos k).le) (sub_nonneg.mpr (hL1.trans hL2))
    have hinv_k := lassoStepParams_invariants hρ0_pos hσ0 hτ0 k
    dsimp only at hinv_k
    have hwσ : lassoWeight ρ0 σ0 τ0 k * (lassoStepParams ρ0 σ0 τ0 k).2.1⁻¹ =
        lassoWeight ρ0 σ0 τ0 k ^ 2 * σ0⁻¹ := by
      rw [hinv_k.2.1]
      field_simp [(hw_pos k).ne', hσ0.ne']
    rw [hwσ] at h1
    dsimp only [seq, w, β] at hgap_nn ⊢
    linarith
  have hcoerc : ∀ M : ℕ,
      (2 * τ0)⁻¹ * ‖θ' - (seq M).θCurr‖ ^ 2 +
        (1 - β) * (w M ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq M).sCurr +
          (2 * τ0)⁻¹ * ‖(seq M).θCurr - (seq M).θPrev‖ ^ 2) ≤
        lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq M := fun M ↦
    lassoLyapunov_coercive_le hm A y hρ0_pos hσ0 hτ0 hβ_pos hstep_β θ0 hs0 θ' hsp.1 M
  have hanti : Antitone (lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk := hstep_k k
    have hrem_nn : 0 ≤ (1 - β) * ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
        w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) :=
      mul_nonneg h1β_pos.le (add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le))
          (klBregmanDivReal_nonneg m _ _)))
    linarith
  have hnonneg : ∀ M : ℕ, 0 ≤ lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq M := fun M ↦ by
    have hc := hcoerc M
    have hnn1 : 0 ≤ (2 * τ0)⁻¹ * ‖θ' - (seq M).θCurr‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 - β) * (w M ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq M).sCurr +
        (2 * τ0)⁻¹ * ‖(seq M).θCurr - (seq M).θPrev‖ ^ 2) :=
      mul_nonneg h1β_pos.le (add_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le))
          (klBregmanDivReal_nonneg m _ _))
        (by positivity))
    linarith
  have hbdd : BddBelow (Set.range (lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq)) :=
    ⟨0, by rintro _ ⟨M, rfl⟩; exact hnonneg M⟩
  exact ⟨hstep_k, hcoerc, ⟨_, tendsto_atTop_ciInf hanti hbdd⟩⟩

/-- **$O(1 / k^2)$ dual KL divergence convergence rate** for adaptive Lasso nonlinear PDHG
(Eq. (13), Eq. (14) repaired): whenever
$\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < \frac{4}{m}$ and $(\theta^*, s^*)$ is a saddle
point, letting $c = \frac{1}{2}(1 - \frac{m \tau^{(0)}\sigma^{(0)}\|A\|_{\mathrm{op}}^2}{4}) > 0$,
$$\frac{c}{\sigma^{(0)}}\bigl(1 + (\sqrt{1 + \sigma^{(0)}} - 1) N\bigr)^2 D_H(s^*, s^{(N)}) \le
\frac{1}{2\tau^{(0)}}\|\theta^* - \theta^{(0)}\|_2^2 + \frac{1}{\sigma^{(0)}} D_H(s^*, s^{(0)}).$$
-/
theorem lasso_dual_kl_rate_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y 1 lam θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let c := (1 - (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4) / 2
    c * σ0⁻¹ * (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 *
        klBregmanDivReal m sStar (seq N).sCurr ≤
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 := by
  intro seq c
  obtain ⟨_, _, hc_pos, hc_eq, _⟩ := lasso_beta_params hm A hσ0 hτ0 hstep_lt
  obtain ⟨hstep_k, hcoerc, _⟩ := lasso_lyapunov_descent_of_saddlePoint hm A y hlam hρ0_pos hσ0 hτ0
    hstep_lt θ0 hs0 hsp
  have hV_le : lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N ≤
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 := by
    rw [← lassoLyapunov_zero A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 θStar s0 sStar]
    induction N with
    | zero => exact le_rfl
    | succ k ih =>
      have hk := hstep_k k
      have hrem_nn : 0 ≤ (1 - ((m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4 + 1) / 2) *
          ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
            lassoWeight ρ0 σ0 τ0 k ^ 2 * σ0⁻¹ *
              klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) :=
        mul_nonneg hc_pos.le (add_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le))
            (klBregmanDivReal_nonneg m _ _)))
      linarith
  have hw_lin := lassoWeight_ge_linear hρ0_pos hσ0 hτ0 N
  have hlin_nn : 0 ≤ 1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ) := by
    have hsqrt1 : 0 ≤ Real.sqrt (1 + σ0) - 1 := sub_nonneg.mpr
      (by rw [Real.le_sqrt (by positivity) (by positivity)]; linarith)
    positivity
  have hw_sq : (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 ≤ lassoWeight ρ0 σ0 τ0 N ^ 2 :=
    pow_le_pow_left₀ hlin_nn hw_lin 2
  have hc_pos' : 0 < c := by dsimp only [c]; rw [← hc_eq]; exact hc_pos
  have hkl_nn : 0 ≤ c * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr :=
    mul_nonneg (mul_nonneg hc_pos'.le (inv_nonneg.mpr hσ0.le))
      (klBregmanDivReal_nonneg m _ _)
  have hlin_le : c * σ0⁻¹ * (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 *
      klBregmanDivReal m sStar (seq N).sCurr ≤
      c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) := by
    have heq1 : c * σ0⁻¹ * (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 *
        klBregmanDivReal m sStar (seq N).sCurr =
        (c * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) *
          (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 := by ring
    have heq2 : c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ *
        klBregmanDivReal m sStar (seq N).sCurr) =
        (c * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) *
          lassoWeight ρ0 σ0 τ0 N ^ 2 := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hw_sq hkl_nn
  have hco := hcoerc N
  rw [hc_eq] at hco
  have hco' : (2 * τ0)⁻¹ * ‖θStar - (seq N).θCurr‖ ^ 2 +
      c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) +
      c * ((2 * τ0)⁻¹ * ‖(seq N).θCurr - (seq N).θPrev‖ ^ 2) ≤
      lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N := by
    have hsplit : c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr +
        (2 * τ0)⁻¹ * ‖(seq N).θCurr - (seq N).θPrev‖ ^ 2) =
        c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) +
        c * ((2 * τ0)⁻¹ * ‖(seq N).θCurr - (seq N).θPrev‖ ^ 2) := by ring
    dsimp only [seq, c] at hsplit ⊢
    rw [add_assoc, ← hsplit]
    exact hco
  have hnn1 : 0 ≤ (2 * τ0)⁻¹ * ‖θStar - (seq N).θCurr‖ ^ 2 := by positivity
  have hnn2 : 0 ≤ c * ((2 * τ0)⁻¹ * ‖(seq N).θCurr - (seq N).θPrev‖ ^ 2) :=
    mul_nonneg hc_pos'.le (by positivity)
  have hmid : c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ *
      klBregmanDivReal m sStar (seq N).sCurr) ≤
      lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N := by
    dsimp only [seq, c] at hco' hnn1 hnn2 ⊢
    linarith [hco', hnn1, hnn2]
  exact hlin_le.trans (hmid.trans hV_le)

/-- **Dual iterate convergence** $s^{(k)} \to s^*$ for adaptive Lasso nonlinear PDHG under
$\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < \frac{4}{m}$. -/
theorem lasso_tendsto_dual {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y 1 lam θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) := by
  intro seq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c : ℝ := (1 - (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4) / 2
  set C0 : ℝ := (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0
  set a : ℝ := Real.sqrt (1 + σ0) - 1
  have hb := lasso_beta_params hm A hσ0 hτ0 hstep_lt
  dsimp only at hb
  have hc_pos : 0 < c := by dsimp only [c]; linarith [hb.2.2.1, hb.2.2.2.1]
  have ha_pos : 0 < a := sub_pos.mpr (by rw [Real.lt_sqrt (by positivity)]; linarith)
  have hden_lim : Tendsto (fun k : ℕ ↦
      Real.sqrt (C0 / (2 * c * σ0⁻¹)) / (1 + a * (k : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ 1 + a * (k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (Tendsto.const_mul_atTop ha_pos tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hdiv.inv_tendsto_atTop
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hden_lim
  have hrate := lasso_dual_kl_rate_le hm A y hlam hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0 k
  dsimp only at hrate
  have hsCurr := lassoSeq_sCurr_mem_Ioo A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 hs0 k
  have hfin : klBregmanDiv m sStar (seq k).sCurr ≠ ⊤ :=
    klBregmanDiv_ne_top_of_mem_Ioo hsp.1 hsCurr
  have hpinsk := two_mul_norm_sq_le_klBregmanDivReal hsp.1
    (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
  have hlin_pos : 0 < 1 + a * (k : ℝ) := by positivity
  have hcoef_pos : 0 < 2 * c * σ0⁻¹ := by positivity
  have hsq : ‖(seq k).sCurr - sStar‖ ^ 2 ≤
      (C0 / (2 * c * σ0⁻¹)) / (1 + a * (k : ℝ)) ^ 2 := by
    rw [norm_sub_rev, le_div_iff₀ (sq_pos_of_pos hlin_pos), le_div_iff₀ hcoef_pos]
    have hmul : (2 * c * σ0⁻¹) * (1 + a * (k : ℝ)) ^ 2 * ‖sStar - (seq k).sCurr‖ ^ 2 ≤
        c * σ0⁻¹ * (1 + a * (k : ℝ)) ^ 2 * klBregmanDivReal m sStar (seq k).sCurr := by
      have heq : (2 * c * σ0⁻¹) * (1 + a * (k : ℝ)) ^ 2 * ‖sStar - (seq k).sCurr‖ ^ 2 =
          (c * σ0⁻¹ * (1 + a * (k : ℝ)) ^ 2) * (2 * ‖sStar - (seq k).sCurr‖ ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpinsk (by positivity)
    dsimp only [c, a, C0, seq] at hmul ⊢
    linarith [hmul, hrate]
  rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hlin_pos.le, ?_⟩
  rw [div_pow, Real.sq_sqrt (div_nonneg (by
    have hkl := klBregmanDivReal_nonneg m sStar s0
    exact add_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hσ0.le) hkl)) hcoef_pos.le)]
  exact hsq

/-- Successive iterate differences vanish in norm:
$\|\theta^{(k+1)} - \theta^{(k)}\|_2 \to 0$ and $w_k \|s^{(k+1)} - s^{(k)}\|_2 \to 0$. -/
theorem lasso_tendsto_diff_zero {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y 1 lam θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    Tendsto (fun k ↦ (seq (k + 1)).θCurr - (seq k).θCurr) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) atTop (𝓝 0) := by
  intro seq w
  obtain ⟨_, _, hc_pos, hc_eq, _⟩ := lasso_beta_params hm A hσ0 hτ0 hstep_lt
  obtain ⟨hstep_k, hcoerc, _⟩ := lasso_lyapunov_descent_of_saddlePoint hm A y hlam hρ0_pos hσ0 hτ0
    hstep_lt θ0 hs0 hsp
  set c : ℝ := (1 - (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4) / 2
  set V0 : ℝ := lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq 0
  have hc_pos' : 0 < c := hc_eq ▸ hc_pos
  have hsum_bd : ∀ N : ℕ,
      c * ∑ k ∈ Finset.range N, ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
        w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) ≤ V0 := by
    intro N
    have htel : ∑ k ∈ Finset.range N, c * ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
          w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) +
        lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N ≤ V0 := by
      induction N with
      | zero => simp [V0]
      | succ k ih =>
        have hk := hstep_k k
        rw [hc_eq] at hk
        rw [Finset.sum_range_succ]
        dsimp only [seq, w, c] at ih hk ⊢
        linarith
    have hVN : 0 ≤ lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N := by
      have hco := hcoerc N
      rw [hc_eq] at hco
      have h1 : 0 ≤ (2 * τ0)⁻¹ * ‖θStar - (seq N).θCurr‖ ^ 2 := by positivity
      have h2 : 0 ≤ c * (w N ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr +
          (2 * τ0)⁻¹ * ‖(seq N).θCurr - (seq N).θPrev‖ ^ 2) :=
        mul_nonneg hc_pos'.le (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
          (inv_nonneg.mpr hσ0.le)) (klBregmanDivReal_nonneg m _ _)) (by positivity))
      dsimp only [seq, w, c] at h1 h2 hco ⊢
      linarith
    rw [Finset.mul_sum]
    linarith
  have hsumm_all : Summable (fun k : ℕ ↦ (2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
      w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) := by
    refine summable_of_sum_range_le (c := V0 / c) (fun k ↦ add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le))
        (klBregmanDivReal_nonneg m _ _))) (fun N ↦ ?_)
    rw [le_div_iff₀ hc_pos']
    linarith [hsum_bd N]
  have hθ_sq_zero : Tendsto (fun k : ℕ ↦ ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2) atTop (𝓝 0) := by
    have h0 := hsumm_all.tendsto_atTop_zero
    have hsq0 : Tendsto (fun k : ℕ ↦ (2 * τ0) *
        ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2)) atTop (𝓝 (2 * τ0 * 0)) := by
      refine tendsto_const_nhds.mul (squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) h0)
      have hkl_nn : 0 ≤ w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le))
          (klBregmanDivReal_nonneg m _ _)
      linarith
    have h0_eq : (fun k : ℕ ↦ 2 * τ0 * ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2)) =
        fun k ↦ ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 := by
      ext k; field_simp [hτ0.ne']
    rw [h0_eq, mul_zero] at hsq0
    exact hsq0
  have hθ_diff : Tendsto (fun k ↦ (seq (k + 1)).θCurr - (seq k).θCurr) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖(seq k).θCurr - (seq k).θPrev‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hθ_sq_zero.sqrt
    have hsqrt' : Tendsto (fun k ↦ ‖(seq k).θCurr - (seq k).θPrev‖) atTop (𝓝 0) :=
      hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    rw [← tendsto_add_atTop_iff_nat 1] at hsqrt'
    refine hsqrt'.congr fun k ↦ ?_
    simp only [sub_zero]
    rfl
  have hs_sq_zero : Tendsto (fun k ↦
      (w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2) atTop (𝓝 0) := by
    have h0 := hsumm_all.tendsto_atTop_zero
    have hkl0 : Tendsto (fun k : ℕ ↦ w k ^ 2 * σ0⁻¹ *
        klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
        (inv_nonneg.mpr hσ0.le)) (klBregmanDivReal_nonneg m _ _)) (fun k ↦ ?_) h0
      have hnn : 0 ≤ (2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 := by positivity
      linarith
    have hscaled : Tendsto (fun k ↦ (σ0 / 2) * (w k ^ 2 * σ0⁻¹ *
        klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr)) atTop (𝓝 ((σ0 / 2) * 0)) :=
      tendsto_const_nhds.mul hkl0
    rw [mul_zero] at hscaled
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hscaled
    have hsCurr := lassoSeq_sCurr_mem_Ioo A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 hs0 k
    have hsNext := lassoSeq_sCurr_mem_Ioo A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 hs0 (k + 1)
    have hfin : klBregmanDiv m (seq (k + 1)).sCurr (seq k).sCurr ≠ ⊤ :=
      klBregmanDiv_ne_top_of_mem_Ioo (fun i ↦ Set.Ioo_subset_Icc_self (hsNext i)) hsCurr
    have hpinsk := two_mul_norm_sq_le_klBregmanDivReal
      (fun i ↦ Set.Ioo_subset_Icc_self (hsNext i))
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
    have hmul := mul_le_mul_of_nonneg_left hpinsk (by positivity : 0 ≤ w k ^ 2 / 2)
    have heq_l : (w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 =
        (w k ^ 2 / 2) * (2 * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ ^ 2) := by ring
    have heq_r : (σ0 / 2) * (w k ^ 2 * σ0⁻¹ *
        klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) =
        (w k ^ 2 / 2) * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr := by
      field_simp [hσ0.ne']
    rw [heq_l, heq_r]
    exact hmul
  have hs_diff : Tendsto (fun k ↦ w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦
        Real.sqrt ((w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hs_sq_zero.sqrt
    have hw_nn : ∀ k, 0 ≤ w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ := fun k ↦
      mul_nonneg (lassoWeight_pos hρ0_pos hσ0 hτ0 k).le (norm_nonneg _)
    refine hsqrt.congr fun k ↦ Real.sqrt_sq (hw_nn k)
  exact ⟨hθ_diff, hs_diff⟩

private lemma log_div_one_sub_lip {δ : ℝ} (hδ : 0 < δ) {a b : ℝ}
    (ha : a ∈ Set.Icc δ (1 - δ)) (hb : b ∈ Set.Icc δ (1 - δ)) :
    |Real.log (a / (1 - a)) - Real.log (b / (1 - b))| ≤ (2 / δ) * |a - b| := by
  have hderiv : ∀ t ∈ Set.Icc δ (1 - δ),
      HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) (t * (1 - t))⁻¹ t := by
    intro t ht
    have ht_pos : 0 < t := hδ.trans_le ht.1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 (sub_lt_self 1 hδ))
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - t) ^ 2) t := by
      have h1sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      convert (hasDerivAt_id t).div h1sub h1t_pos.ne' using 1
      · ext x; simp [div_eq_mul_inv]
      · simp [id]
    have hlog := hdiv.log (div_pos ht_pos h1t_pos).ne'
    convert hlog using 1
    field_simp [ht_pos.ne', h1t_pos.ne']
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 2 / δ)
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t ht ↦ by
      rw [(hderiv t ht).deriv, Real.norm_eq_abs]
      have ht_pos : 0 < t := hδ.trans_le ht.1
      have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 (sub_lt_self 1 hδ))
      have hprod_ge : δ / 2 ≤ t * (1 - t) := by
        by_cases hhalf : t ≤ 1 / 2
        · nlinarith [ht.1]
        · have h1t_ge : δ ≤ 1 - t := by linarith [ht.2]
          nlinarith
      rw [abs_of_pos (inv_pos.mpr (mul_pos ht_pos h1t_pos)), inv_le_iff_one_le_mul₀
        (mul_pos ht_pos h1t_pos)]
      calc
        (1 : ℝ) = (2 / δ) * (δ / 2) := by field_simp [hδ.ne']
        _ ≤ (2 / δ) * (t * (1 - t)) := mul_le_mul_of_nonneg_left hprod_ge (by positivity))
    (convex_Icc δ (1 - δ)) hb ha
  simpa [Real.norm_eq_abs] using hbound

/-- **Primal–dual residual convergence criterion** (`2_methodology.tex`, line 130):
under $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < \frac{4}{m}$,
$\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$. -/
theorem lasso_tendsto_residual_zero {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y 1 lam θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
      atTop (𝓝 0) := by
  intro seq
  have hs_tendsto := lasso_tendsto_dual hm A y hlam hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  obtain ⟨hθ_diff, hs_diff⟩ := lasso_tendsto_diff_zero hm A y hlam hρ0_pos hσ0 hτ0 hstep_lt
    hsp θ0 hs0
  dsimp only at hs_tendsto hθ_diff hs_diff
  have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have hcond := (isSaddlePoint_iff_optCond hm A y hlam zero_le_one le_rfl θStar sStar).mp hsp
    rw [hcond.2 i]
    exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  let δ : Fin m → ℝ := fun i ↦ min (sStar i / 2) ((1 - sStar i) / 2)
  have hδ_pos : ∀ i : Fin m, 0 < δ i := fun i ↦
    lt_min (half_pos (hsStar_oo i).1) (half_pos (sub_pos.mpr (hsStar_oo i).2))
  have hev_coord : ∀ i : Fin m, ∀ᶠ k in atTop,
      (seq k).sCurr i ∈ Set.Icc (δ i) (1 - δ i) ∧
        (seq (k + 1)).sCurr i ∈ Set.Icc (δ i) (1 - δ i) := by
    intro i
    have hcoord_lim : Tendsto (fun k ↦ (seq k).sCurr i) atTop (𝓝 (sStar i)) :=
      ((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).continuousAt.tendsto.comp hs_tendsto
    have hIoo : Set.Ioo (δ i) (1 - δ i) ∈ 𝓝 (sStar i) := by
      refine IsOpen.mem_nhds isOpen_Ioo ⟨?_, ?_⟩
      · have h1 : δ i ≤ sStar i / 2 := min_le_left _ _
        linarith [(hsStar_oo i).1]
      · have h2 : δ i ≤ (1 - sStar i) / 2 := min_le_right _ _
        linarith [(hsStar_oo i).2]
    have hev1 : ∀ᶠ k in atTop, (seq k).sCurr i ∈ Set.Icc (δ i) (1 - δ i) :=
      (hcoord_lim.eventually hIoo).mono fun _ hk ↦ Set.Ioo_subset_Icc_self hk
    have hev2 : ∀ᶠ k in atTop, (seq (k + 1)).sCurr i ∈ Set.Icc (δ i) (1 - δ i) := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev1
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩
    exact hev1.and hev2
  have hev_all : ∀ᶠ k in atTop, ∀ i : Fin m,
      (seq k).sCurr i ∈ Set.Icc (δ i) (1 - δ i) ∧
        (seq (k + 1)).sCurr i ∈ Set.Icc (δ i) (1 - δ i) :=
    Filter.eventually_all.mpr hev_coord
  let Lψ : ℝ := ∑ i : Fin m, (2 / δ i)
  have hLψ_nn : 0 ≤ Lψ := Finset.sum_nonneg fun i _ ↦ by positivity [hδ_pos i]
  have h_wgrad_zero : Tendsto (fun k ↦
      lassoWeight ρ0 σ0 τ0 k * ‖gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr‖)
      atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun k ↦
        (Real.sqrt (m : ℝ) * Lψ) *
          (lassoWeight ρ0 σ0 τ0 k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖)) atTop (𝓝 0) := by
      simpa [seq] using
        (tendsto_const_nhds : Tendsto (fun _ ↦ Real.sqrt (m : ℝ) * Lψ) atTop _).mul hs_diff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
      (Eventually.of_forall fun k ↦
        mul_nonneg (lassoWeight_pos hρ0_pos hσ0 hτ0 k).le (norm_nonneg _))
      (hev_all.mono fun k hk ↦ ?_)
    have hcoord_le : ∀ i : Fin m,
        |(gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) i| ≤
          Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ := by
      intro i
      rw [PiLp.sub_apply, gradPsi_apply, gradPsi_apply]
      have hlip := log_div_one_sub_lip (hδ_pos i) (hk i).1 (hk i).2
      have hle_sum : 2 / δ i ≤ Lψ := by
        dsimp only [Lψ]
        exact Finset.single_le_sum (f := fun j : Fin m ↦ 2 / δ j)
          (fun j _ ↦ (div_pos two_pos (hδ_pos j)).le) (Finset.mem_univ i)
      have habs_le : |(seq k).sCurr i - (seq (k + 1)).sCurr i| ≤
          ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ := by
        rw [abs_sub_comm]
        simpa [PiLp.sub_apply] using
          PiLp.norm_apply_le (p := 2) ((seq (k + 1)).sCurr - (seq k).sCurr) i
      calc
        |Real.log ((seq k).sCurr i / (1 - (seq k).sCurr i)) -
            Real.log ((seq (k + 1)).sCurr i / (1 - (seq (k + 1)).sCurr i))|
            ≤ (2 / δ i) * |(seq k).sCurr i - (seq (k + 1)).sCurr i| := hlip
        _ ≤ Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ :=
            mul_le_mul hle_sum habs_le (abs_nonneg _) hLψ_nn
    have hnorm_le : ‖gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr‖ ≤
        Real.sqrt (m : ℝ) * Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      have hsq : ∑ i : Fin m, ((gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) i) ^ 2 ≤
          (Real.sqrt (m : ℝ) * Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 := by
        calc
          ∑ i : Fin m, ((gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) i) ^ 2
              ≤ ∑ _i : Fin m, (Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ by
                  rw [← sq_abs ((gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) i)]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le i) 2
          _ = (m : ℝ) * (Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 := by simp
          _ = (Real.sqrt (m : ℝ) * Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 := by
                conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
                ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hwk := mul_le_mul_of_nonneg_left hnorm_le (lassoWeight_pos hρ0_pos hσ0 hτ0 k).le
    linarith [hwk]
  have hshift : Tendsto (fun k ↦ ‖A.toEuclideanLin (seq (k + 1)).θCurr -
      gradPsi m (seq (k + 1)).sCurr‖) atTop (𝓝 0) := by
    have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m)) := A.toEuclideanLin.continuous_of_finiteDimensional
    have hA_diff : Tendsto (fun k ↦ ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)‖)
        atTop (𝓝 0) := by
      simpa [seq] using (hA_cont.continuousAt.tendsto.comp hθ_diff).norm
    have hA_prev : Tendsto (fun k ↦ ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)‖)
        atTop (𝓝 0) := hA_diff
    have hA_prev' : Tendsto (fun k ↦ ‖A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖)
        atTop (𝓝 0) := by
      have h : ∀ k, (seq (k + 1)).θCurr - (seq (k + 1)).θPrev =
          (seq (k + 1)).θCurr - (seq k).θCurr := fun _ ↦ rfl
      rw [← tendsto_add_atTop_iff_nat 1]
      exact hA_diff
    have hsplit : ∀ k : ℕ, 1 ≤ k →
        ‖A.toEuclideanLin (seq (k + 1)).θCurr - gradPsi m (seq (k + 1)).sCurr‖ ≤
          ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)‖ +
            σ0⁻¹ * (lassoWeight ρ0 σ0 τ0 k *
              ‖gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr‖) +
            ‖A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖ := by
      intro k hk1
      set ρk := (lassoStepParams ρ0 σ0 τ0 k).1
      set σk := (lassoStepParams ρ0 σ0 τ0 k).2.1
      have hpos_k := lassoStepParams_pos hρ0_pos hσ0 hτ0 k
      have hinv_k := lassoStepParams_invariants hρ0_pos hσ0 hτ0 k
      dsimp only at hinv_k
      have hsNext_eq : (seq (k + 1)).sCurr = explicitDualNext m n A σk (seq k).sCurr
          ((seq k).θCurr + ρk • ((seq k).θCurr - (seq k).θPrev)) := rfl
      have hgrad_id : gradPsi m (seq (k + 1)).sCurr =
          (1 + σk)⁻¹ • (σk • A.toEuclideanLin (seq k).θCurr +
            (σk * ρk) • A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev) +
            gradPsi m (seq k).sCurr) := by
        rw [hsNext_eq, gradPsi_explicitDualNext, explicitDualLogit_eq_aux, map_sub]
      have h1σ_ne : (1 + σk) ≠ 0 := by linarith [hpos_k.2.1]
      have hσ_ne : σk ≠ 0 := hpos_k.2.1.ne'
      have hgrad_diff : A.toEuclideanLin (seq k).θCurr - gradPsi m (seq (k + 1)).sCurr =
          σk⁻¹ • (gradPsi m (seq (k + 1)).sCurr - gradPsi m (seq k).sCurr) -
            ρk • A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev) := by
        have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ (1 + σk) • v) hgrad_id
        rw [smul_inv_smul₀ h1σ_ne] at hmul
        have hstep1 : σk • (gradPsi m (seq (k + 1)).sCurr - A.toEuclideanLin (seq k).θCurr) =
            (gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) +
              (σk * ρk) • A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev) := by
          rw [smul_sub]
          have hsub : (1 + σk) • gradPsi m (seq (k + 1)).sCurr -
              gradPsi m (seq (k + 1)).sCurr = σk • gradPsi m (seq (k + 1)).sCurr := by
            rw [add_smul, one_smul]; abel
          rw [← hsub, hmul]
          module
        have hmul2 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ σk⁻¹ • v) hstep1
        rw [inv_smul_smul₀ hσ_ne, smul_add, smul_smul, inv_mul_cancel_left₀ hσ_ne] at hmul2
        rw [show A.toEuclideanLin (seq k).θCurr - gradPsi m (seq (k + 1)).sCurr =
            -(gradPsi m (seq (k + 1)).sCurr - A.toEuclideanLin (seq k).θCurr) by abel, hmul2]
        rw [show gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr =
            -(gradPsi m (seq (k + 1)).sCurr - gradPsi m (seq k).sCurr) by abel]
        module
      have heq_vec : A.toEuclideanLin (seq (k + 1)).θCurr - gradPsi m (seq (k + 1)).sCurr =
          A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr) +
            (σk⁻¹ • (gradPsi m (seq (k + 1)).sCurr - gradPsi m (seq k).sCurr) -
              ρk • A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) := by
        rw [← hgrad_diff, map_sub]; abel
      have hρ_lt : ρk < 1 := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact lassoStepParams_rho_lt_one hσ0 k'
      have hσk_inv : σk⁻¹ = σ0⁻¹ * lassoWeight ρ0 σ0 τ0 k := by
        dsimp only [σk]
        rw [hinv_k.2.1]
        field_simp [hσ0.ne', (lassoWeight_pos hρ0_pos hσ0 hτ0 k).ne']
      rw [heq_vec]
      calc
        ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr) +
              (σk⁻¹ • (gradPsi m (seq (k + 1)).sCurr - gradPsi m (seq k).sCurr) -
                ρk • A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))‖
            ≤ ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)‖ +
                (‖σk⁻¹ • (gradPsi m (seq (k + 1)).sCurr - gradPsi m (seq k).sCurr)‖ +
                  ‖ρk • A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖) :=
              (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)‖ +
              σ0⁻¹ * (lassoWeight ρ0 σ0 τ0 k *
                ‖gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr‖) +
              ‖A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos_k.2.1.le),
              Real.norm_of_nonneg hpos_k.1.le, hσk_inv, mul_assoc,
              norm_sub_rev (gradPsi m (seq (k + 1)).sCurr) (gradPsi m (seq k).sCurr)]
            have hρ_le : ρk * ‖A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖ ≤
                ‖A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖ :=
              mul_le_of_le_one_left (norm_nonneg _) hρ_lt.le
            linarith
    have hsum_lim : Tendsto (fun k ↦ ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)‖ +
        σ0⁻¹ * (lassoWeight ρ0 σ0 τ0 k *
          ‖gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr‖) +
        ‖A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖) atTop (𝓝 0) := by
      simpa using (hA_prev.add (tendsto_const_nhds.mul h_wgrad_zero)).add hA_prev'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_ge_atTop 1 |>.mono hsplit)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Full primal–dual iterate convergence** (`2_methodology.tex`, line 132):
whenever $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < \frac{4}{m}$ and a saddle point
$(\theta^*, s^*)$ exists, the entire sequence $(\theta^{(k)}, s^{(k)})$ converges to a saddle
point $(\theta^\infty, s^*)$ of Eq. (12) with
$\|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 \to 0$. -/
theorem lasso_tendsto_saddlePoint {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y 1 lam θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    ∃ θInf : EuclideanSpace ℝ (Fin n),
      IsSaddlePoint m n A y 1 lam θInf sStar ∧
        Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θInf) ∧
        Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
        Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
          atTop (𝓝 0) := by
  intro seq
  have hs_tendsto := lasso_tendsto_dual hm A y hlam hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  obtain ⟨hθ_diff, _⟩ := lasso_tendsto_diff_zero hm A y hlam hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  have hres := lasso_tendsto_residual_zero hm A y hlam hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  dsimp only at hs_tendsto hθ_diff hres
  obtain ⟨hstep_k, hcoerc, _⟩ := lasso_lyapunov_descent_of_saddlePoint hm A y hlam hρ0_pos hσ0 hτ0
    hstep_lt θ0 hs0 hsp
  set V0 : ℝ := lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq 0
  set R : ℝ := Real.sqrt (2 * τ0 * V0)
  have hV0_nn : 0 ≤ V0 := by
    have h0 := hcoerc 0
    have hnn1 : 0 ≤ (2 * τ0)⁻¹ * ‖θStar - (seq 0).θCurr‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 - ((m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4 + 1) / 2) *
        (lassoWeight ρ0 σ0 τ0 0 ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq 0).sCurr +
          (2 * τ0)⁻¹ * ‖(seq 0).θCurr - (seq 0).θPrev‖ ^ 2) := by
      have hc := (lasso_beta_params hm A hσ0 hτ0 hstep_lt).2.2.1
      exact mul_nonneg hc.le (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (inv_nonneg.mpr hσ0.le)) (klBregmanDivReal_nonneg m _ _)) (by positivity))
    linarith
  have hball : ∀ k : ℕ, (seq k).θCurr ∈ Metric.closedBall θStar R := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hVk : lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq k ≤ V0 := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hk := hstep_k k
        have hc := (lasso_beta_params hm A hσ0 hτ0 hstep_lt).2.2.1
        have hrem_nn : 0 ≤ (1 - ((m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4 + 1) / 2) *
            ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
              lassoWeight ρ0 σ0 τ0 k ^ 2 * σ0⁻¹ *
                klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) :=
          mul_nonneg hc.le (add_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le))
              (klBregmanDivReal_nonneg m _ _)))
        linarith
    have hco := hcoerc k
    have hc := (lasso_beta_params hm A hσ0 hτ0 hstep_lt).2.2.1
    have hrem_nn : 0 ≤ (1 - ((m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4 + 1) / 2) *
        (lassoWeight ρ0 σ0 τ0 k ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq k).sCurr +
          (2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2) :=
      mul_nonneg hc.le (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (inv_nonneg.mpr hσ0.le)) (klBregmanDivReal_nonneg m _ _)) (by positivity))
    have hsq : ‖θStar - (seq k).θCurr‖ ^ 2 ≤ 2 * τ0 * V0 := by
      have h1 : (2 * τ0)⁻¹ * ‖θStar - (seq k).θCurr‖ ^ 2 ≤ V0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * τ0)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * τ0 ≠ 0), one_mul] at hmul
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hcluster_sp : ∀ {φ : ℕ → ℕ} {θ' : EuclideanSpace ℝ (Fin n)},
      Tendsto φ atTop atTop → Tendsto (fun j ↦ (seq (φ j)).θCurr) atTop (𝓝 θ') →
      IsSaddlePoint m n A y 1 lam θ' sStar := by
    intro φ θ' hφ_top hφ_lim
    have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m)) := A.toEuclideanLin.continuous_of_finiteDimensional
    have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := by
      intro i
      have hcond := (isSaddlePoint_iff_optCond hm A y hlam zero_le_one le_rfl θStar sStar).mp hsp
      rw [hcond.2 i]
      exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    have hgrad_cont : ContinuousAt (gradPsi m) sStar := by
      have hfun : gradPsi m = (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
          (fun s : EuclideanSpace ℝ (Fin m) ↦ fun i : Fin m ↦ Real.log (s i / (1 - s i))) := by
        ext s i; rfl
      rw [hfun]
      refine ContinuousAt.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt) ?_
      rw [continuousAt_pi]
      intro i
      have hcomp_s : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ s i) sStar :=
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).continuousAt
      exact (hcomp_s.div (continuousAt_const.sub hcomp_s)
        (sub_pos.mpr (hsStar_oo i).2).ne').log
        (div_pos (hsStar_oo i).1 (sub_pos.mpr (hsStar_oo i).2)).ne'
    have hres_sub : Tendsto (fun j ↦
        ‖A.toEuclideanLin (seq (φ j)).θCurr - gradPsi m (seq (φ j)).sCurr‖) atTop (𝓝 0) :=
      hres.comp hφ_top
    have hdiff_lim : Tendsto (fun j ↦
        A.toEuclideanLin (seq (φ j)).θCurr - gradPsi m (seq (φ j)).sCurr) atTop
        (𝓝 (A.toEuclideanLin θ' - gradPsi m sStar)) :=
      (hA_cont.continuousAt.tendsto.comp hφ_lim).sub
        (hgrad_cont.tendsto.comp (hs_tendsto.comp hφ_top))
    have hres_eq : A.toEuclideanLin θ' - gradPsi m sStar = 0 := by
      have hnorm0 : ‖A.toEuclideanLin θ' - gradPsi m sStar‖ = 0 :=
        tendsto_nhds_unique hdiff_lim.norm hres_sub
      exact norm_eq_zero.mp hnorm0
    have hsig : ∀ i : Fin m, sStar i = Real.sigmoid (A.toEuclideanLin θ' i) := by
      intro i
      have hi : A.toEuclideanLin θ' i = gradPsi m sStar i := by
        have h0 := congrFun (congrArg WithLp.ofLp hres_eq) i
        simp only [PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero] at h0
        exact h0
      have hs01 := hsStar_oo i
      have hexp : Real.exp (-(A.toEuclideanLin θ' i)) = (1 - sStar i) / sStar i := by
        rw [hi, gradPsi_apply, Real.exp_neg, Real.exp_log (div_pos hs01.1 (sub_pos.mpr hs01.2)),
          inv_div]
      rw [Real.sigmoid_def, hexp]
      field_simp [hs01.1.ne']
      ring
    have hdiff_φ : Tendsto (fun j ↦ (seq (φ j + 1)).θCurr - (seq (φ j)).θCurr)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, seq] using hθ_diff.comp hφ_top
    have hnext_lim : Tendsto (fun j ↦ (seq (φ j + 1)).θCurr) atTop (𝓝 θ') := by
      have heq : (fun j ↦ (seq (φ j + 1)).θCurr) =
          fun j ↦ (seq (φ j)).θCurr + ((seq (φ j + 1)).θCurr - (seq (φ j)).θCurr) := by
        funext j; rw [add_comm ((seq (φ j)).θCurr), sub_add_cancel]
      rw [heq]
      simpa only [add_zero] using hφ_lim.add hdiff_φ
    have hs_next_lim : Tendsto (fun j ↦ (seq (φ j + 1)).sCurr) atTop (𝓝 sStar) := by
      have h1 : Tendsto (fun k ↦ (seq (k + 1)).sCurr) atTop (𝓝 sStar) :=
        (tendsto_add_atTop_iff_nat 1).mpr hs_tendsto
      exact h1.comp hφ_top
    have hprimal : ∀ θ : EuclideanSpace ℝ (Fin n),
        saddleLagrangian m n A y 1 lam θ' sStar ≤ saddleLagrangian m n A y 1 lam θ sStar := by
      intro θ
      have hineq : ∀ j : ℕ,
          (m : ℝ) * lam * l1Norm (seq (φ j + 1)).θCurr +
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (φ j + 1)).sCurr - y)
              (A.toEuclideanLin ((seq (φ j + 1)).θCurr - θ)) +
            (lassoStepParams ρ0 σ0 τ0 (φ j)).2.2⁻¹ *
              @inner ℝ (EuclideanSpace ℝ (Fin n)) _
                ((seq (φ j + 1)).θCurr - (seq (φ j)).θCurr)
                ((seq (φ j + 1)).θCurr - θ) ≤
          (m : ℝ) * lam * l1Norm θ := by
        intro j
        set k := φ j
        set τk := (lassoStepParams ρ0 σ0 τ0 k).2.2
        have hpos_k := lassoStepParams_pos hρ0_pos hσ0 hτ0 k
        have hpr := primalStep_variational A y (lam1 := (m : ℝ) * lam) (lam2 := 0) (τ := τk)
          (mul_nonneg (Nat.cast_nonneg m) hlam) le_rfl hpos_k.2.2 (seq k).θCurr
          (seq (k + 1)).sCurr θ
        have hθNext_eq : explicitPrimalNext m n A y ((m : ℝ) * lam) 0 τk
            (seq k).θCurr (seq (k + 1)).sCurr = (seq (k + 1)).θCurr := rfl
        dsimp only at hpr
        rw [hθNext_eq] at hpr
        simp only [zero_div, zero_mul, add_zero, one_div] at hpr
        have hsq_id : (2 * τk)⁻¹ * ‖θ - (seq (k + 1)).θCurr‖ ^ 2 -
            (2 * τk)⁻¹ * ‖θ - (seq k).θCurr‖ ^ 2 +
            (2 * τk)⁻¹ * ‖(seq (k + 1)).θCurr - (seq k).θCurr‖ ^ 2 =
            τk⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
              ((seq (k + 1)).θCurr - (seq k).θCurr) ((seq (k + 1)).θCurr - θ) := by
          have hnorm : ‖θ - (seq k).θCurr‖ ^ 2 =
              ‖θ - (seq (k + 1)).θCurr‖ ^ 2 +
                2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
                  (θ - (seq (k + 1)).θCurr) ((seq (k + 1)).θCurr - (seq k).θCurr) +
                ‖(seq (k + 1)).θCurr - (seq k).θCurr‖ ^ 2 := by
            rw [show θ - (seq k).θCurr = (θ - (seq (k + 1)).θCurr) +
              ((seq (k + 1)).θCurr - (seq k).θCurr) by abel, norm_add_sq_real]
          have hin : @inner ℝ (EuclideanSpace ℝ (Fin n)) _
              (θ - (seq (k + 1)).θCurr) ((seq (k + 1)).θCurr - (seq k).θCurr) =
              -@inner ℝ (EuclideanSpace ℝ (Fin n)) _
                ((seq (k + 1)).θCurr - (seq k).θCurr) ((seq (k + 1)).θCurr - θ) := by
            rw [real_inner_comm, ← neg_sub ((seq (k + 1)).θCurr) θ, inner_neg_right]
          rw [hnorm, hin]
          field_simp [hpos_k.2.2.ne']
          ring
        linarith [hpr, hsq_id]
      have hl1_cont : Continuous (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [show (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) = Optimization.weightedL1 1 from
          funext l1Norm_eq_weightedL1]
        exact Optimization.continuous_weightedL1 1
      have hterm3_zero : Tendsto (fun j ↦ (lassoStepParams ρ0 σ0 τ0 (φ j)).2.2⁻¹ *
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _
            ((seq (φ j + 1)).θCurr - (seq (φ j)).θCurr)
            ((seq (φ j + 1)).θCurr - θ)) atTop (𝓝 0) := by
        have hbd_lim : Tendsto (fun j ↦ τ0⁻¹ * (‖(seq (φ j + 1)).θCurr - (seq (φ j)).θCurr‖ *
            ‖(seq (φ j + 1)).θCurr - θ‖)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun j ↦ ‖(seq (φ j + 1)).θCurr - (seq (φ j)).θCurr‖) atTop (𝓝 0) :=
            by simpa only [norm_zero] using hdiff_φ.norm
          have h2 : Tendsto (fun j ↦ ‖(seq (φ j + 1)).θCurr - θ‖) atTop (𝓝 ‖θ' - θ‖) :=
            (hnext_lim.sub tendsto_const_nhds).norm
          simpa using tendsto_const_nhds.mul (h1.mul h2)
        have hbound : ∀ j : ℕ,
            |(lassoStepParams ρ0 σ0 τ0 (φ j)).2.2⁻¹ *
                @inner ℝ (EuclideanSpace ℝ (Fin n)) _
                  ((seq (φ j + 1)).θCurr - (seq (φ j)).θCurr)
                  ((seq (φ j + 1)).θCurr - θ)| ≤
              τ0⁻¹ * (‖(seq (φ j + 1)).θCurr - (seq (φ j)).θCurr‖ *
                ‖(seq (φ j + 1)).θCurr - θ‖) := by
          intro j
          have hinv_le : (lassoStepParams ρ0 σ0 τ0 (φ j)).2.2⁻¹ ≤ τ0⁻¹ := by
            have hinv := (lassoStepParams_invariants hρ0_pos hσ0 hτ0 (φ j)).1
            have hw1 := lassoWeight_ge_one hρ0_pos hσ0 hτ0 (φ j)
            rw [hinv]
            exact inv_anti₀ hτ0 (le_mul_of_one_le_left hτ0.le hw1)
          have hpos_k := lassoStepParams_pos hρ0_pos hσ0 hτ0 (φ j)
          rw [abs_mul, abs_of_pos (inv_pos.mpr hpos_k.2.2)]
          exact mul_le_mul hinv_le (abs_real_inner_le_norm _ _) (abs_nonneg _)
            (inv_nonneg.mpr hτ0.le)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [neg_zero] using hbd_lim.neg) hbd_lim
          (fun j ↦ (abs_le.mp (hbound j)).1) (fun j ↦ (abs_le.mp (hbound j)).2)
      have hlhs_lim : Tendsto (fun j ↦ (m : ℝ) * lam * l1Norm (seq (φ j + 1)).θCurr +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (φ j + 1)).sCurr - y)
            (A.toEuclideanLin ((seq (φ j + 1)).θCurr - θ)) +
          (lassoStepParams ρ0 σ0 τ0 (φ j)).2.2⁻¹ *
            @inner ℝ (EuclideanSpace ℝ (Fin n)) _
              ((seq (φ j + 1)).θCurr - (seq (φ j)).θCurr)
              ((seq (φ j + 1)).θCurr - θ))
          atTop (𝓝 ((m : ℝ) * lam * l1Norm θ' +
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sStar - y) (A.toEuclideanLin (θ' - θ)) + 0)) :=
        ((tendsto_const_nhds.mul (hl1_cont.continuousAt.tendsto.comp hnext_lim)).add
          ((hs_next_lim.sub tendsto_const_nhds).inner
            (hA_cont.continuousAt.tendsto.comp (hnext_lim.sub tendsto_const_nhds)))).add hterm3_zero
      have hlim_le := le_of_tendsto hlhs_lim (Eventually.of_forall hineq)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hin_diff :
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin θ) -
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin θ') =
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sStar - y) (A.toEuclideanLin (θ' - θ)) := by
        rw [← inner_sub_right, ← map_sub, ← neg_sub sStar y, inner_neg_left, ← neg_sub θ' θ,
          map_neg, inner_neg_right, neg_neg]
      have hmul_le : (m : ℝ) * (saddleLagrangian m n A y 1 lam θ' sStar) ≤
          (m : ℝ) * (saddleLagrangian m n A y 1 lam θ sStar) := by
        have hm_inv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
        have heq_m : ∀ z : EuclideanSpace ℝ (Fin n),
            (m : ℝ) * saddleLagrangian m n A y 1 lam z sStar =
              -psiFunReal m sStar -
                @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin z) +
                (m : ℝ) * lam * l1Norm z := fun z ↦ by
          rw [saddleLagrangian_def, elasticNetPenalty_def]
          have h1 : (m : ℝ) * (-(m : ℝ)⁻¹ * psiFunReal m sStar) = -psiFunReal m sStar := by
            calc
              (m : ℝ) * (-(m : ℝ)⁻¹ * psiFunReal m sStar)
                  = -((m : ℝ) * (m : ℝ)⁻¹) * psiFunReal m sStar := by ring
              _ = -psiFunReal m sStar := by rw [hm_inv]; ring
          have h2 : (m : ℝ) * ((m : ℝ)⁻¹ *
              @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin z)) =
              @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin z) := by
            calc
              (m : ℝ) * ((m : ℝ)⁻¹ *
                  @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin z))
                  = ((m : ℝ) * (m : ℝ)⁻¹) *
                    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin z) := by
                      ring
              _ = @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin z) := by
                    rw [hm_inv, one_mul]
          rw [mul_add, mul_sub, h1, h2]
          ring
        rw [heq_m θ', heq_m θ]
        linarith [hin_diff, hlim_le]
      exact le_of_mul_le_mul_left hmul_le hm_pos
    have hdual : ∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        saddleLagrangian m n A y 1 lam θ' s ≤ saddleLagrangian m n A y 1 lam θ' sStar := by
      intro s hs
      have hsub : ∀ i : Fin m, (s i - sStar i) * A.toEuclideanLin θ' i ≤
          binaryNegEntropy1D (s i) - binaryNegEntropy1D (sStar i) := by
        intro i
        rw [hsig i]
        have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
          (fun x : ℝ ↦ (logisticLoss1D x : EReal)) (A.toEuclideanLin θ' i) (s i)
        rw [fenchelConjugate_logisticLoss1D, ite_eq_left (hs i), innerₗ_apply_apply,
          RCLike.inner_apply, conj_trivial] at hfy
        simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
        have hsig_val := binaryNegEntropy1D_sigmoid_sub (A.toEuclideanLin θ' i)
        linarith
      have hsum : ∑ i : Fin m, (s i - sStar i) * A.toEuclideanLin θ' i ≤
          psiFunReal m s - psiFunReal m sStar := by
        rw [psiFunReal_def, psiFunReal_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ ↦ hsub i
      rw [saddleLagrangian_def, saddleLagrangian_def]
      have hdiff_in :
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin θ') -
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θ') =
          ∑ i : Fin m, (s i - sStar i) * A.toEuclideanLin θ' i := by
        rw [← inner_sub_left, show (y - sStar) - (y - s) = s - sStar by abel, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [RCLike.inner_apply, conj_trivial, mul_comm]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
      nlinarith
    exact ⟨hsp.1, hdual, hprimal⟩
  obtain ⟨θInf, _, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    (isCompact_closedBall θStar R).tendsto_subseq hball
  have hspInf : IsSaddlePoint m n A y 1 lam θInf sStar :=
    hcluster_sp hφ₀_mono.tendsto_atTop hφ₀_lim
  refine ⟨θInf, hspInf, ?_, hs_tendsto, hres⟩
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨θ₂, _, ms, hms_mono, hms_lim⟩ :=
    (isCompact_closedBall θStar R).tendsto_subseq (fun j ↦ hball (ns j))
  have hcomp_top : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms_mono.tendsto_atTop
  have hsp₂ : IsSaddlePoint m n A y 1 lam θ₂ sStar := hcluster_sp hcomp_top hms_lim
  obtain ⟨_, _, L1, hL1⟩ := lasso_lyapunov_descent_of_saddlePoint hm A y hlam hρ0_pos hσ0 hτ0
    hstep_lt θ0 hs0 hspInf
  obtain ⟨_, _, L2, hL2⟩ := lasso_lyapunov_descent_of_saddlePoint hm A y hlam hρ0_pos hσ0 hτ0
    hstep_lt θ0 hs0 hsp₂
  have hdiff_lim : Tendsto (fun k ↦ (2 * τ0)⁻¹ *
      (‖θInf - (seq k).θCurr‖ ^ 2 - ‖θ₂ - (seq k).θCurr‖ ^ 2)) atTop (𝓝 (L1 - L2)) := by
    have heq : (fun k ↦ (2 * τ0)⁻¹ * (‖θInf - (seq k).θCurr‖ ^ 2 - ‖θ₂ - (seq k).θCurr‖ ^ 2)) =
        fun k ↦ lassoLyapunov m n A ρ0 σ0 τ0 θInf sStar seq k -
          lassoLyapunov m n A ρ0 σ0 τ0 θ₂ sStar seq k := by
      ext k; exact (lassoLyapunov_sub_eq A ρ0 σ0 τ0 θInf θ₂ sStar seq k).symm
    rw [heq]
    exact hL1.sub hL2
  have hlim_sub1 : Tendsto (fun j ↦ (2 * τ0)⁻¹ *
      (‖θInf - (seq (φ₀ j)).θCurr‖ ^ 2 - ‖θ₂ - (seq (φ₀ j)).θCurr‖ ^ 2))
      atTop (𝓝 ((2 * τ0)⁻¹ * (0 ^ 2 - ‖θ₂ - θInf‖ ^ 2))) := by
    refine tendsto_const_nhds.mul (Tendsto.sub ?_ ?_)
    · have h0 := ((tendsto_const_nhds (x := θInf)).sub hφ₀_lim).norm.pow 2
      simpa only [Function.comp_apply, sub_self, norm_zero] using h0
    · exact ((tendsto_const_nhds (x := θ₂)).sub hφ₀_lim).norm.pow 2
  have hlim_sub2 : Tendsto (fun j ↦ (2 * τ0)⁻¹ *
      (‖θInf - (seq ((ns ∘ ms) j)).θCurr‖ ^ 2 - ‖θ₂ - (seq ((ns ∘ ms) j)).θCurr‖ ^ 2))
      atTop (𝓝 ((2 * τ0)⁻¹ * (‖θInf - θ₂‖ ^ 2 - 0 ^ 2))) := by
    refine tendsto_const_nhds.mul (Tendsto.sub ?_ ?_)
    · exact ((tendsto_const_nhds (x := θInf)).sub hms_lim).norm.pow 2
    · have h0 := ((tendsto_const_nhds (x := θ₂)).sub hms_lim).norm.pow 2
      simpa only [Function.comp_apply, sub_self, norm_zero] using h0
  have hL_le : L1 - L2 = (2 * τ0)⁻¹ * (0 ^ 2 - ‖θ₂ - θInf‖ ^ 2) :=
    tendsto_nhds_unique (hdiff_lim.comp hφ₀_mono.tendsto_atTop) hlim_sub1
  have hL_ge : L1 - L2 = (2 * τ0)⁻¹ * (‖θInf - θ₂‖ ^ 2 - 0 ^ 2) :=
    tendsto_nhds_unique (hdiff_lim.comp hcomp_top) hlim_sub2
  have hnorm0 : ‖θ₂ - θInf‖ = 0 := by
    have hsq0 : (2 * τ0)⁻¹ * ‖θ₂ - θInf‖ ^ 2 ≤ 0 := by
      have heq_norm : ‖θInf - θ₂‖ = ‖θ₂ - θInf‖ := norm_sub_rev θInf θ₂
      rw [heq_norm] at hL_ge
      nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hsq0 (by positivity))
      (sq_nonneg _))
  have hθ_eq : θ₂ = θInf := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  rw [hθ_eq] at hms_lim
  exact ⟨ms, hms_lim⟩

/-- **Canonical full iterate convergence** for the repaired adaptive Lasso nonlinear PDHG
algorithm (Eq. (14) repaired with
$\sigma^{(0)} = \frac{2}{m \tau^{(0)} \|A\|_{\mathrm{op}}^2}$
whenever $A \ne 0$, $\lambda > 0$, $y \in \{0, 1\}^m$, $\rho^{(0)} > 0$, and $\tau^{(0)} > 0$). -/
theorem lasso_tendsto_saddlePoint_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {lam ρ0 τ0 : ℝ} (hlam : 0 < lam) (hρ0_pos : 0 < ρ0) (hτ0 : 0 < τ0)
    (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let σ0 := lassoSigma0 m (matOpNorm A) τ0
    let seq := lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    ∃ (θInf : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)),
      IsSaddlePoint m n A y 1 lam θInf sStar ∧
        Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θInf) ∧
        Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
        Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
          atTop (𝓝 0) := by
  intro σ0 seq
  have hopA : 0 < matOpNorm A := lt_of_le_of_ne (matOpNorm_nonneg A)
    (fun h0 ↦ hA ((matOpNorm_eq_zero_iff A).mp h0.symm))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ0 : 0 < σ0 := by dsimp only [σ0]; rw [lassoSigma0_def]; positivity
  have hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ) := by
    have heq : τ0 * σ0 * matOpNorm A ^ 2 = 2 / (m : ℝ) := by
      dsimp only [σ0]
      rw [lassoSigma0_def]
      field_simp [hm_pos.ne', hτ0.ne', hopA.ne']
    rw [heq]
    exact div_lt_div_of_pos_right (by norm_num) hm_pos
  obtain ⟨θStar, sStar, hsp⟩ := exists_isSaddlePoint_lasso m n hm A y hlam hy
  obtain ⟨θInf, hspInf, hθ, hs, hres⟩ := lasso_tendsto_saddlePoint hm A y hlam.le hρ0_pos hσ0 hτ0
    hstep_lt hsp θ0 hs0
  exact ⟨θInf, sStar, hspInf, hθ, hs, hres⟩

/-! ### 4. Joint intended-domain non-vacuity witness ($m = 6, n = 2$) -/

/-- Explicit non-degenerate $6 \times 2$ design matrix for joint non-vacuity verification. -/
@[expose] noncomputable def witnessMatrix : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 2, 1 => 1
    | 3, 1 => -1
    | 4, _ => 1
    | 5, _ => -1
    | _, _ => 0

/-- Explicit balanced binary label vector $y = (1, 0, 1, 0, 1, 0) \in \{0, 1\}^6$. -/
@[expose] noncomputable def witnessLabels : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, 0, 1, 0, 1, 0]

/-- Joint intended-domain non-vacuity witness for the formalization:
for the genuine non-degenerate $m = 6, n = 2$ dataset `witnessMatrix`, `witnessLabels`,
$\alpha = 1/2$, $\lambda = 1$, all elastic-net and Lasso hypotheses are jointly satisfiable. -/
theorem nonVacuity_witness_elasticNet_and_lasso :
    witnessMatrix ≠ 0 ∧
      0 < matOpNorm witnessMatrix ∧
      (∃! p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 6),
        IsSaddlePoint 6 2 witnessMatrix witnessLabels (1 / 2) 1 p.1 p.2) ∧
      (∃ (θStar : EuclideanSpace ℝ (Fin 2)) (sStar : EuclideanSpace ℝ (Fin 6)),
        IsSaddlePoint 6 2 witnessMatrix witnessLabels (1 / 2) 1 θStar sStar ∧
        let lam1 : ℝ := (6 : ℝ) * 1 * (1 / 2)
        let lam2 : ℝ := (6 : ℝ) * 1 * (1 - 1 / 2)
        let ρ := elasticNetContractRho 6 (matOpNorm witnessMatrix) lam2
        let σ := elasticNetSigma ρ
        let τ := elasticNetTau lam2 ρ
        let s0 : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
        (ρ ∈ Set.Ioo (0 : ℝ) 1) ∧
          (∀ k : ℕ, (1 / 2 : ℝ) * ‖θStar - (elasticNetSeq 6 2 witnessMatrix witnessLabels
              lam1 lam2 ρ σ τ 0 s0 k).θCurr‖ ^ 2 ≤
            ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - 0‖ ^ 2 +
              lam2⁻¹ * klBregmanDivReal 6 sStar s0))) ∧
      (∃ (θL : EuclideanSpace ℝ (Fin 2)) (sL : EuclideanSpace ℝ (Fin 6)),
        IsSaddlePoint 6 2 witnessMatrix witnessLabels 1 1 θL sL ∧
        let τ0 : ℝ := (2 * matOpNorm witnessMatrix ^ 2)⁻¹
        let σ0 : ℝ := lassoSigma0 6 (matOpNorm witnessMatrix) τ0
        let seq := lassoSeq 6 2 witnessMatrix witnessLabels 6 (1 / 2) σ0 τ0 0
          (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)))
        let w := lassoWeight (1 / 2) σ0 τ0
        ∀ N : ℕ, 0 < N →
          let W := ∑ k ∈ Finset.range N, w k
          let θBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).θCurr
          let sBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).sCurr
          ((6 : ℝ) * ((N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) *
              ((N : ℝ) * ((N : ℝ) - 1)))) *
            (saddleLagrangian 6 2 witnessMatrix witnessLabels 1 1 θBar sL -
              saddleLagrangian 6 2 witnessMatrix witnessLabels 1 1 θL sBar) ≤
          (2 * τ0)⁻¹ * ‖θL - 0‖ ^ 2 +
            σ0⁻¹ * klBregmanDivReal 6 sL (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)))) := by
  have hA_ne : witnessMatrix ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [witnessMatrix] at h00
  have hopA : 0 < matOpNorm witnessMatrix := by
    refine lt_of_le_of_ne (matOpNorm_nonneg witnessMatrix) ?_
    intro h0
    exact hA_ne ((matOpNorm_eq_zero_iff witnessMatrix).mp h0.symm)
  have hy : ∀ i : Fin 6, witnessLabels i = 0 ∨ witnessLabels i = 1 := by
    intro i
    fin_cases i <;> simp [witnessLabels]
  have hs0 : ∀ i : Fin 6, (WithLp.toLp 2 (fun _ : Fin 6 ↦ (1 / 2 : ℝ))) i ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have huniq := existsUnique_isSaddlePoint_elasticNet 6 2 (by norm_num) witnessMatrix witnessLabels
    (α := (1 / 2 : ℝ)) (lam := (1 : ℝ)) zero_lt_one (by norm_num) (by norm_num) hy
  obtain ⟨⟨θStar, sStar⟩, hsp, huniq_all⟩ := huniq
  dsimp only at hsp
  have huniq' : ∃! p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 6),
      IsSaddlePoint 6 2 witnessMatrix witnessLabels (1 / 2) 1 p.1 p.2 :=
    ⟨(θStar, sStar), hsp, huniq_all⟩
  have hlam2 : 0 < (6 : ℝ) * 1 * (1 - 1 / 2) := by norm_num
  have hρ_mem := elasticNetContractRho_mem_Ioo (m := 6) (by norm_num) hopA hlam2
  have hel_conv := fun k : ℕ ↦
    elasticNet_linear_convergence_canonical (by norm_num) hA_ne witnessLabels
      (α := (1 / 2 : ℝ)) (lam := (1 : ℝ)) zero_lt_one (by norm_num) (by norm_num) hsp 0 hs0 k
  obtain ⟨θL, sL, hspL⟩ := exists_isSaddlePoint_lasso 6 2 (by norm_num) witnessMatrix witnessLabels
    (lam := (1 : ℝ)) zero_lt_one hy
  let τ0 : ℝ := (2 * matOpNorm witnessMatrix ^ 2)⁻¹
  let σ0 : ℝ := lassoSigma0 6 (matOpNorm witnessMatrix) τ0
  have hτ0 : 0 < τ0 := by positivity
  have hσ0 : 0 < σ0 := by dsimp [σ0]; rw [lassoSigma0_def]; positivity
  have hstepL : τ0 * σ0 * matOpNorm witnessMatrix ^ 2 ≤ 4 / (6 : ℝ) := by
    dsimp [σ0]
    rw [lassoSigma0_def]
    field_simp [hτ0.ne', hopA.ne']
    norm_num
  have hlasso := fun (N : ℕ) (hN : 0 < N) ↦
    lasso_sublinear_rate_bound (by norm_num) witnessMatrix witnessLabels
      (lam := (1 : ℝ)) (ρ0 := (1 / 2 : ℝ)) zero_le_one
      (by norm_num) hσ0 hτ0 hstepL 0 hs0 θL hspL.1 N hN
  refine ⟨hA_ne, hopA, huniq', ⟨θStar, sStar, hsp, hρ_mem, hel_conv⟩, ⟨θL, sL, hspL, ?_⟩⟩
  dsimp only
  intro N hN
  have hL := hlasso N hN
  dsimp only at hL
  simpa only [Nat.cast_ofNat, mul_one] using hL

end LassoIterateConvergence

end Papers.arxiv_2111_15426
