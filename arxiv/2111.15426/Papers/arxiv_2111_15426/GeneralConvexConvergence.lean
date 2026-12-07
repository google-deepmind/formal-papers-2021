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

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_15426.ExplicitAlgorithm
public import Papers.arxiv_2111_15426.GeneralConvexPenalty
public import Papers.arxiv_2111_15426.LassoConvergence
public import Papers.arxiv_2111_15426.Problem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2111_15426.Convergence
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Convergence of Adaptive Nonlinear PDHG for General Proper, LSC, Convex Penalties

Formalizes the convergence analysis for Section 3 (`2_methodology.tex`, line 138) when logistic
regression is regularized by an arbitrary proper, lower semicontinuous, convex extended-real
penalty $R : \mathbb{R}^n \to \overline{\mathbb{R}}$ for which a primal solution exists.

## Main declarations

- `Papers.arxiv_2111_15426.genConvex_ergodic_gap_le`,
  `Papers.arxiv_2111_15426.genConvex_sublinear_rate_bound`:
  $O(1 / k^2)$ weighted ergodic saddle-gap bound whenever
  $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 \le 4 / m$.
- `Papers.arxiv_2111_15426.genConvex_dual_kl_rate_le`,
  `Papers.arxiv_2111_15426.genConvex_tendsto_dual`,
  `Papers.arxiv_2111_15426.genConvex_tendsto_diff_zero`,
  `Papers.arxiv_2111_15426.genConvex_tendsto_residual_zero`:
  $O(1 / k^2)$ dual KL divergence rate, dual iterate convergence $s^{(k)} \to s^*$, vanishing
  step differences, and residual criterion
  $\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$ under
  $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < 4 / m$.
- `Papers.arxiv_2111_15426.genConvex_tendsto_saddlePoint`,
  `Papers.arxiv_2111_15426.genConvex_tendsto_saddlePoint_of_exists_isMinOn`:
  full primal–dual iterate convergence $(\theta^{(k)}, s^{(k)}) \to (\theta^\infty, s^*)$
  to a saddle point (and global primal minimizer) from existence of a primal minimizer, using
  the canonical choice $\sigma^{(0)} = 2 / (m \tau^{(0)} \|A\|_{\mathrm{op}}^2)$.

## Source correspondence

- `2_methodology.tex`, Section 3 (lines 128–138):
  repaired $O(1 / k^2)$ convergence, residual criterion, and iterate convergence to a saddle
  point for general proper, lower semicontinuous, convex penalties.

## Formalization Notes

Uses the repaired $4/m$ Pinsker modulus and
$\sigma^{(0)} = 2 / (m \tau^{(0)} \|A\|_{\mathrm{op}}^2)$ initial dual step size; see
`README.md#formalization-notes`.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section GeneralConvexConvergence

private lemma inner_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ u (A.toEuclideanLin v) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin u) v := by
  have hadj_eq : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    have h0 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h0.symm
  have h2 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (A.toEuclideanLin v) u =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ v (LinearMap.adjoint A.toEuclideanLin u) :=
    (LinearMap.adjoint_inner_right A.toEuclideanLin v u).symm
  rw [real_inner_comm, h2, hadj_eq, real_inner_comm]

private lemma genConvex_lassoLyapunov_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ0 σ0 τ0 : ℝ) (θ0 θ : EuclideanSpace ℝ (Fin n)) (s0 s : EuclideanSpace ℝ (Fin m)) :
    lassoLyapunov m n A ρ0 σ0 τ0 θ s (genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0) 0 =
      (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
  simp [lassoLyapunov_def, lassoStepParams_zero, lassoWeight_zero, genConvexSeq_zero]

private lemma gen_matOpNorm_sq_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {σ0 τ0 β : ℝ} (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ β ^ 2 * (4 / (m : ℝ))) :
    matOpNorm A ^ 2 ≤ β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : 0 < (m : ℝ) * τ0 * σ0 := mul_pos (mul_pos hm_pos hτ0) hσ0
  rw [show β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0)) = (β ^ 2 * 4) / ((m : ℝ) * τ0 * σ0) by ring,
    le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hstep hm_pos.le
  have heq_r : (m : ℝ) * (β ^ 2 * (4 / (m : ℝ))) = β ^ 2 * 4 := by field_simp [hm_pos.ne']
  nlinarith [hmul, heq_r, show matOpNorm A ^ 2 * ((m : ℝ) * τ0 * σ0) =
    (m : ℝ) * (τ0 * σ0 * matOpNorm A ^ 2) by ring]

private lemma gen_cross_kl_bound {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {c_kl c_θ c_w : ℝ} (hc_kl : 0 < c_kl)
    (hcoef : c_w ^ 2 * matOpNorm A ^ 2 ≤ 4 * (c_kl * (2 / (m : ℝ))) * c_θ)
    {s₁ s₂ : EuclideanSpace ℝ (Fin m)}
    (hs₁ : ∀ i : Fin m, s₁ i ∈ Set.Icc (0 : ℝ) 1)
    (hs₂ : ∀ i : Fin m, s₂ i ∈ Set.Ioo (0 : ℝ) 1)
    (hw_nn : 0 ≤ c_w) (hkl_nn : 0 ≤ c_kl)
    (v : EuclideanSpace ℝ (Fin n)) (sgn : ℝ) (hsgn : |sgn| = 1) :
    sgn * c_w * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (s₁ - s₂) (A.toEuclideanLin v) ≤
      c_θ * ‖v‖ ^ 2 + c_kl * klBregmanDivReal m s₁ s₂ := by
  have hfin : klBregmanDiv m s₁ s₂ ≠ ⊤ := klBregmanDiv_ne_top_of_mem_Ioo hs₁ hs₂
  have hkl_pinsker : (2 / (m : ℝ)) * l1Norm (s₁ - s₂) ^ 2 ≤ klBregmanDivReal m s₁ s₂ :=
    two_div_m_mul_l1Norm_sq_le_klBregmanDivReal hm hs₁
      (fun i ↦ Set.Ioo_subset_Icc_self (hs₂ i)) hfin
  have habs := inner_le_matOpNorm A (s₁ - s₂) v
  have hsgn_le : sgn * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (s₁ - s₂) (A.toEuclideanLin v) ≤
      |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (s₁ - s₂) (A.toEuclideanLin v)| := by
    have h1 := le_abs_self (sgn * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (s₁ - s₂)
      (A.toEuclideanLin v))
    rwa [abs_mul, hsgn, one_mul] at h1
  have hmul : sgn * c_w * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (s₁ - s₂) (A.toEuclideanLin v) ≤
      c_w * matOpNorm A * l1Norm (s₁ - s₂) * ‖v‖ := by
    have h := mul_le_mul_of_nonneg_left (hsgn_le.trans habs) hw_nn
    linarith
  have hcoef' : (c_w * matOpNorm A) ^ 2 ≤ 4 * (c_kl * (2 / (m : ℝ))) * c_θ := by
    rwa [mul_pow]
  have hyoung := young_mul_le_of_sq_le (by positivity : 0 < c_kl * (2 / (m : ℝ))) hcoef'
    (u := l1Norm (s₁ - s₂)) (v := ‖v‖)
  have hkl_mul := mul_le_mul_of_nonneg_left hkl_pinsker hkl_nn
  linarith

private lemma genConvex_oneStep_lyapunov {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 β : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0) (hβ_pos : 0 < β)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ β ^ 2 * (4 / (m : ℝ)))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ_top : R θ ≠ ⊤)
    {s : EuclideanSpace ℝ (Fin m)} (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    let σk := (lassoStepParams ρ0 σ0 τ0 k).2.1
    (m : ℝ) * w k * (genLagrangianReal m n A y R (seq (k + 1)).θCurr s -
        genLagrangianReal m n A y R θ (seq (k + 1)).sCurr) +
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
  have hsCurr := genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 k
  have h1 := oneStep_genConvex_saddle_gap_le hm A y hR_prop hR_conv hR_lsc
    (ρ := (lassoStepParams ρ0 σ0 τ0 k).1) hpos_k.2.1 hpos_k.2.2 (seq k) hsCurr hθ_top hs
  have hstNext_eq :
      genConvexStep m n A y R (lassoStepParams ρ0 σ0 τ0 k).1 (lassoStepParams ρ0 σ0 τ0 k).2.1
        (lassoStepParams ρ0 σ0 τ0 k).2.2 (seq k) = seq (k + 1) :=
    (genConvexSeq_succ m n A y R ρ0 σ0 τ0 θ0 s0 k).symm
  dsimp only at h1
  rw [hstNext_eq] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (hw_pos k).le
  have hw_τ : w k * (2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹ = (2 * τ0)⁻¹ := by
    have hτk : (lassoStepParams ρ0 σ0 τ0 k).2.2 = w k * τ0 := hinv_k.1
    rw [hτk]; field_simp [(hw_pos k).ne', hτ0.ne']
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
  rw [← mul_assoc (w k) (m : ℝ), mul_comm (w k) (m : ℝ),
    ← mul_assoc (w k) (m : ℝ), mul_comm (w k) (m : ℝ),
    ← mul_assoc (w k) ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹),
    ← mul_assoc (w k) ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹),
    ← mul_assoc (w k) ((2 * (lassoStepParams ρ0 σ0 τ0 k).2.2)⁻¹),
    ← mul_assoc (w k) ((1 + σk) / σk),
    ← mul_assoc (w k) σk⁻¹, ← mul_assoc (w k) σk⁻¹,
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
      have h0 : (seq 0).θCurr - (seq 0).θPrev = 0 := by
        simp only [seq, genConvexSeq_zero, sub_self]
      have hkl_nn : 0 ≤ β * (w 0 * σk⁻¹ * klBregmanDivReal m (seq 1).sCurr (seq 0).sCurr) :=
        mul_nonneg hβ_pos.le (mul_nonneg (mul_nonneg (hw_pos 0).le
          (inv_nonneg.mpr hpos_k.2.1.le)) (klBregmanDivReal_nonneg m _ _))
      rw [h0, map_zero, inner_zero_right, mul_zero, norm_zero, sq, mul_zero, mul_zero, zero_add]
      exact hkl_nn
    | succ j =>
      have hρ_lt : (lassoStepParams ρ0 σ0 τ0 (j + 1)).1 < 1 := lassoStepParams_rho_lt_one hσ0 j
      have hsNext := genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 (j + 2)
      set rk := (lassoStepParams ρ0 σ0 τ0 (j + 1)).1
      set wk := w (j + 1)
      have h_wk_pos : 0 < wk := hw_pos (j + 1)
      have hcoef : (wk * rk) ^ 2 * matOpNorm A ^ 2 ≤
          4 * (β * (wk * σk⁻¹) * (2 / (m : ℝ))) * (β * (2 * τ0)⁻¹) := by
        have hσk : σk = σ0 / wk := hinv_k.2.1
        have heq_rhs : 4 * (β * (wk * σk⁻¹) * (2 / (m : ℝ))) * (β * (2 * τ0)⁻¹) =
            wk ^ 2 * (β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0))) := by
          rw [hσk]; field_simp [hm_pos.ne', hτ0.ne', hσ0.ne', h_wk_pos.ne']
        rw [heq_rhs]
        have hrk_sq : rk ^ 2 ≤ 1 := by nlinarith [hpos_k.1, hρ_lt]
        have hA_le := gen_matOpNorm_sq_le hm A hσ0 hτ0 hstep
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right hrk_sq
          (sq_nonneg _)).trans_eq (one_mul _)).trans hA_le) (sq_nonneg wk)
      have hb := gen_cross_kl_bound hm A
        (mul_pos hβ_pos (mul_pos h_wk_pos (inv_pos.mpr hpos_k.2.1))) hcoef
        (fun i ↦ Set.Ioo_subset_Icc_self (hsNext i)) hsCurr
        (mul_nonneg h_wk_pos.le hpos_k.1.le)
        (mul_nonneg hβ_pos.le (mul_nonneg h_wk_pos.le (inv_nonneg.mpr hpos_k.2.1.le)))
        ((seq (j + 1)).θCurr - (seq (j + 1)).θPrev) 1 (by norm_num)
      linarith
  have htel_link :
      (if k = 0 then (0 : ℝ) else w (k - 1) *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - s)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))) =
        w k * (lassoStepParams ρ0 σ0 τ0 k).1 *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - s)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)) := by
    cases k with
    | zero =>
      simp only [↓reduceIte, seq, genConvexSeq_zero, sub_self, map_zero, inner_zero_right, mul_zero]
    | succ k' =>
      have hpos := lassoStepParams_pos hρ0_pos hσ0 hτ0 (k' + 1)
      have hw_rel : w (k' + 1) * (lassoStepParams ρ0 σ0 τ0 (k' + 1)).1 = w k' := by
        dsimp only [w]; rw [lassoWeight_succ]; dsimp only; rw [div_mul_cancel₀ _ hpos.1.ne']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, hw_rel]
  have hprev_eq : (seq (k + 1)).θPrev = (seq k).θCurr := by
    simp only [seq, genConvexSeq_succ, genConvexStep_θPrev]
  rw [lassoLyapunov_def, lassoLyapunov_def]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
  rw [hprev_eq]
  linarith [hmul, hcross_k, htel_link]

private lemma genConvex_lyapunov_coercive_le {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin n) → EReal) {ρ0 σ0 τ0 β : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0) (hβ_pos : 0 < β)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ β ^ 2 * (4 / (m : ℝ)))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    (θ : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) (M : ℕ) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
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
    rw [hσM]; field_simp [(hw_pos M).ne', hσ0.ne']
  rw [lassoLyapunov_def]
  cases M with
  | zero =>
    simp only [↓reduceIte, add_zero]
    have hprev0 : (seq 0).θCurr - (seq 0).θPrev = 0 := by
      simp only [seq, genConvexSeq_zero, sub_self]
    rw [hprev0, norm_zero, zero_pow two_ne_zero, mul_zero, hwσ_eq, add_zero]
    have hkl_nn : 0 ≤ w 0 ^ 2 * σ0⁻¹ * klBregmanDivReal m s (seq 0).sCurr :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le)) (klBregmanDivReal_nonneg m _ _)
    have h1β : 1 - β ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_right h1β hkl_nn]
  | succ N =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    have hw_le : w N ≤ w (N + 1) := by
      have hρ_lt : (lassoStepParams ρ0 σ0 τ0 (N + 1)).1 < 1 := lassoStepParams_rho_lt_one hσ0 N
      have hpos_N1 := lassoStepParams_pos hρ0_pos hσ0 hτ0 (N + 1)
      change lassoWeight ρ0 σ0 τ0 N ≤ lassoWeight ρ0 σ0 τ0 (N + 1)
      rw [lassoWeight_succ]
      dsimp only
      exact (le_div_iff₀ hpos_N1.1).mpr (mul_le_of_le_one_right (hw_pos N).le hρ_lt.le)
    have hsCurr := genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 (N + 1)
    set σN1 := (lassoStepParams ρ0 σ0 τ0 (N + 1)).2.1
    have h_wN1_pos : 0 < w (N + 1) := hw_pos (N + 1)
    have h_σN1_pos : 0 < σN1 := hpos_M.2.1
    have hcoef : w N ^ 2 * matOpNorm A ^ 2 ≤
        4 * (β * (w (N + 1) * σN1⁻¹) * (2 / (m : ℝ))) * (β * (2 * τ0)⁻¹) := by
      have hσN1 : σN1 = σ0 / w (N + 1) := hinv_M.2.1
      have heq_rhs : 4 * (β * (w (N + 1) * σN1⁻¹) * (2 / (m : ℝ))) * (β * (2 * τ0)⁻¹) =
          w (N + 1) ^ 2 * (β ^ 2 * (4 / ((m : ℝ) * τ0 * σ0))) := by
        rw [hσN1]; field_simp [hm_pos.ne', hτ0.ne', hσ0.ne', h_wN1_pos.ne']
      rw [heq_rhs]
      have hw_sq : w N ^ 2 ≤ w (N + 1) ^ 2 :=
        sq_le_sq' (by linarith [hw_pos N, hw_pos (N + 1)]) hw_le
      exact mul_le_mul hw_sq (gen_matOpNorm_sq_le hm A hσ0 hτ0 hstep) (sq_nonneg _) (sq_nonneg _)
    have hb := gen_cross_kl_bound hm A (by positivity : 0 < β * (w (N + 1) * σN1⁻¹))
      hcoef hs hsCurr (hw_pos N).le (by positivity)
      ((seq (N + 1)).θCurr - (seq (N + 1)).θPrev) (1 : ℝ) (by norm_num)
    have hsym : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (s - (seq (N + 1)).sCurr)
          (A.toEuclideanLin ((seq (N + 1)).θCurr - (seq (N + 1)).θPrev)) =
        -@inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (N + 1)).sCurr - s)
          (A.toEuclideanLin ((seq (N + 1)).θCurr - (seq (N + 1)).θPrev)) := by
      rw [← neg_sub ((seq (N + 1)).sCurr) s, inner_neg_left]
    rw [hsym] at hb
    simp only [one_mul, mul_neg] at hb
    rw [← hwσ_eq, sub_mul, one_mul, mul_add β, ← mul_assoc β (w (N + 1) * σN1⁻¹),
      ← mul_assoc β (2 * τ0)⁻¹]
    dsimp only [w, seq] at hb ⊢
    linarith [hb]

/-- **Weighted ergodic saddle-gap bound** for adaptive general convex PDHG (`2_methodology.tex`,
line 138): whenever $\tau^{(0)}\sigma^{(0)}\|A\|_{\mathrm{op}}^2 \le \frac{4}{m}$ and
$\theta \in \mathrm{dom}\,R$, the ergodic average $\bar{\theta}^{(N)}$ lies in $\mathrm{dom}\,R$
and satisfies the weighted saddle-gap bound. -/
theorem genConvex_ergodic_gap_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ 4 / (m : ℝ))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ_top : R θ ≠ ⊤)
    {s : EuclideanSpace ℝ (Fin m)} (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1)
    (N : ℕ) (hN : 0 < N) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    let W := ∑ k ∈ Finset.range N, w k
    let θBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).θCurr
    let sBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).sCurr
    (R θBar ≠ ⊥ ∧ R θBar ≠ ⊤) ∧
      (m : ℝ) * W * (genLagrangianReal m n A y R θBar s -
          genLagrangianReal m n A y R θ sBar) ≤
        (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
  intro seq w W θBar sBar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw_pos : ∀ k : ℕ, 0 < w k := lassoWeight_pos hρ0_pos hσ0 hτ0
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hw_pos k) ⟨0, Finset.mem_range.mpr hN⟩
  have hstep1 : τ0 * σ0 * matOpNorm A ^ 2 ≤ (1 : ℝ) ^ 2 * (4 / (m : ℝ)) := by simpa using hstep
  have htel : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (m : ℝ) * w k *
          (genLagrangianReal m n A y R (seq (k + 1)).θCurr s -
            genLagrangianReal m n A y R θ (seq (k + 1)).sCurr) +
        lassoLyapunov m n A ρ0 σ0 τ0 θ s seq M ≤
      (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact le_of_eq (genConvex_lassoLyapunov_zero A y R ρ0 σ0 τ0 θ0 θ s0 s)
    | succ M ih =>
      have hk := genConvex_oneStep_lyapunov hm A y hR_prop hR_conv hR_lsc
        hρ0_pos hσ0 hτ0 zero_lt_one hstep1 θ0 hs0 hθ_top hs M
      dsimp only at hk
      rw [sub_self, zero_mul, add_zero] at hk
      rw [Finset.sum_range_succ]
      linarith [ih, hk]
  have hcoerc := genConvex_lyapunov_coercive_le hm A y R hρ0_pos hσ0 hτ0 zero_lt_one
    hstep1 θ0 hs0 θ hs N
  dsimp only at hcoerc
  rw [sub_self, zero_mul, add_zero] at hcoerc
  have hsum_le :
      ∑ k ∈ Finset.range N, (m : ℝ) * w k *
          (genLagrangianReal m n A y R (seq (k + 1)).θCurr s -
            genLagrangianReal m n A y R θ (seq (k + 1)).sCurr) ≤
        (2 * τ0)⁻¹ * ‖θ - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m s s0 := by
    have hθ_nn : 0 ≤ (2 * τ0)⁻¹ * ‖θ - (seq N).θCurr‖ ^ 2 := by positivity
    linarith [htel N, hcoerc]
  have hdom_conv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | R z ≠ ⊤} :=
    TauCeti.convex_setOf_ne_top hR_conv
  have hθBar_dom : R θBar ≠ ⊤ := by
    have hmem := hdom_conv.sum_mem (t := Finset.range N) (w := fun k ↦ W⁻¹ * w k)
      (z := fun k ↦ (seq (k + 1)).θCurr)
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_pos k).le)
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne')
      (fun k _ ↦ (genConvexSeq_succ_θCurr_mem_dom hm A y hR_prop hR_conv hR_lsc
        hρ0_pos hσ0 hτ0 θ0 s0 k).2)
    have heq_bar : θBar = ∑ k ∈ Finset.range N, (W⁻¹ * w k) • (seq (k + 1)).θCurr := by
      dsimp only [θBar]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_smul ..
    rwa [heq_bar]
  have hR_toReal_conv : ConvexOn ℝ {z : EuclideanSpace ℝ (Fin n) | R z ≠ ⊤}
      (fun z ↦ (R z).toReal) :=
    TauCeti.convexOn_toReal hR_conv hR_prop.ne_bot
  have hconv_primal :
      genLagrangianReal m n A y R θBar s ≤
        W⁻¹ * ∑ k ∈ Finset.range N, w k *
          genLagrangianReal m n A y R (seq (k + 1)).θCurr s := by
    have hconv : ConvexOn ℝ {z : EuclideanSpace ℝ (Fin n) | R z ≠ ⊤}
        (fun z : EuclideanSpace ℝ (Fin n) ↦ genLagrangianReal m n A y R z s) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ genLagrangianReal m n A y R z s) =
          fun z ↦ -((m : ℝ)⁻¹ * psiFunReal m s) +
            (-((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin z)) +
              (R z).toReal) := by
        ext z; rw [genLagrangianReal_def]; ring
      rw [heq]
      refine (convexOn_const _ hdom_conv).add ?_
      have hlin_conv : ConvexOn ℝ {z : EuclideanSpace ℝ (Fin n) | R z ≠ ⊤}
          (fun z : EuclideanSpace ℝ (Fin n) ↦
            -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin z))) := by
        refine ⟨hdom_conv, fun x _ z _ a b _ _ _ ↦ ?_⟩
        simp only [smul_eq_mul, map_add, map_smul, inner_add_right, real_inner_smul_right]
        exact le_of_eq (by ring)
      exact hlin_conv.add hR_toReal_conv
    have hj := hconv.map_sum_le (t := Finset.range N) (w := fun k ↦ W⁻¹ * w k)
      (p := fun k ↦ (seq (k + 1)).θCurr)
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_pos k).le)
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne')
      (fun k _ ↦ (genConvexSeq_succ_θCurr_mem_dom hm A y hR_prop hR_conv hR_lsc
        hρ0_pos hσ0 hτ0 θ0 s0 k).2)
    simp only [smul_eq_mul] at hj
    have heq_bar : θBar = ∑ k ∈ Finset.range N, (W⁻¹ * w k) • (seq (k + 1)).θCurr := by
      dsimp only [θBar]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_smul ..
    have heq_rhs : (∑ k ∈ Finset.range N, (W⁻¹ * w k) *
          genLagrangianReal m n A y R (seq (k + 1)).θCurr s) =
        W⁻¹ * ∑ k ∈ Finset.range N, w k *
          genLagrangianReal m n A y R (seq (k + 1)).θCurr s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [← heq_bar, heq_rhs] at hj
  have hconc_dual :
      W⁻¹ * ∑ k ∈ Finset.range N, w k *
          genLagrangianReal m n A y R θ (seq (k + 1)).sCurr ≤
        genLagrangianReal m n A y R θ sBar := by
    have hconc : ConcaveOn ℝ {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1}
        (fun z : EuclideanSpace ℝ (Fin m) ↦ genLagrangianReal m n A y R θ z) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ genLagrangianReal m n A y R θ z) =
          fun z ↦ -((m : ℝ)⁻¹ * psiFunReal m z) +
            (-((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - z) (A.toEuclideanLin θ)) +
              (R θ).toReal) := by
        ext z; rw [genLagrangianReal_def]; ring
      rw [heq]
      have hψ_conc : ConcaveOn ℝ {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1}
          (fun z ↦ -((m : ℝ)⁻¹ * psiFunReal m z)) := by
        have hc := ((convexOn_psiFunReal m).smul (inv_nonneg.mpr hm_pos.le)).neg
        simpa [Pi.neg_def, Pi.smul_def, smul_eq_mul] using hc
      have haff_conc : ConcaveOn ℝ {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1}
          (fun z ↦ -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - z)
            (A.toEuclideanLin θ)) + (R θ).toReal) := by
        refine ⟨(convexOn_psiFunReal m).1, fun x _ z _ a b _ _ hab ↦ ?_⟩
        simp only [smul_eq_mul, inner_sub_left, inner_add_left, real_inner_smul_left]
        have heq_y : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) =
            (a + b) * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) := by
          rw [hab, one_mul]
        have heq_e : (R θ).toReal = (a + b) * (R θ).toReal := by rw [hab, one_mul]
        conv_rhs => rw [heq_y, heq_e]
        exact le_of_eq (by ring)
      exact hψ_conc.add haff_conc
    have hj := hconc.le_map_sum (t := Finset.range N) (w := fun k ↦ W⁻¹ * w k)
      (p := fun k ↦ (seq (k + 1)).sCurr)
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_pos k).le)
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne')
      (fun k _ i ↦ Set.Ioo_subset_Icc_self
        (genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 (k + 1) i))
    simp only [smul_eq_mul] at hj
    have heq_bar : sBar = ∑ k ∈ Finset.range N, (W⁻¹ * w k) • (seq (k + 1)).sCurr := by
      dsimp only [sBar]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_smul ..
    have heq_lhs : (∑ k ∈ Finset.range N, (W⁻¹ * w k) *
          genLagrangianReal m n A y R θ (seq (k + 1)).sCurr) =
        W⁻¹ * ∑ k ∈ Finset.range N, w k *
          genLagrangianReal m n A y R θ (seq (k + 1)).sCurr := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [← heq_bar, heq_lhs] at hj
  have hdiff_le :
      (m : ℝ) * W * (genLagrangianReal m n A y R θBar s -
          genLagrangianReal m n A y R θ sBar) ≤
        ∑ k ∈ Finset.range N, (m : ℝ) * w k *
          (genLagrangianReal m n A y R (seq (k + 1)).θCurr s -
            genLagrangianReal m n A y R θ (seq (k + 1)).sCurr) := by
    have h1 := sub_le_sub hconv_primal hconc_dual
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm_pos.le hW_pos.le)
    have heq_lhs : (m : ℝ) * W * (W⁻¹ * ∑ k ∈ Finset.range N, w k *
          genLagrangianReal m n A y R (seq (k + 1)).θCurr s -
        W⁻¹ * ∑ k ∈ Finset.range N, w k *
          genLagrangianReal m n A y R θ (seq (k + 1)).sCurr) =
        ∑ k ∈ Finset.range N, (m : ℝ) * w k *
          (genLagrangianReal m n A y R (seq (k + 1)).θCurr s -
            genLagrangianReal m n A y R θ (seq (k + 1)).sCurr) := by
      rw [← mul_sub, ← mul_assoc, mul_assoc (m : ℝ) W W⁻¹, mul_inv_cancel₀ hW_pos.ne', mul_one,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact hmul.trans_eq heq_lhs
  exact ⟨⟨hR_prop.ne_bot θBar, hθBar_dom⟩, hdiff_le.trans hsum_le⟩

/-- **Explicit $O(1 / k^2)$ ergodic saddle-gap convergence rate** for adaptive general convex
PDHG (`2_methodology.tex`, line 138): when $(\theta^*, s^*)$ is a saddle point and
$\tau^{(0)}\sigma^{(0)}\|A\|_{\mathrm{op}}^2 \le \frac{4}{m}$,
$$m\left(N + \frac{\sqrt{1 + \sigma^{(0)}} - 1}{2} N(N - 1)\right)
\bigl(L(\bar{\theta}^{(N)}, s^*) - L(\theta^*, \bar{s}^{(N)})\bigr) \le
\frac{1}{2\tau^{(0)}}\|\theta^* - \theta^{(0)}\|_2^2 + \frac{1}{\sigma^{(0)}}D_H(s^*, s^{(0)}).$$ -/
theorem genConvex_sublinear_rate_bound {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ 4 / (m : ℝ))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar) (N : ℕ) (hN : 0 < N) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    let W := ∑ k ∈ Finset.range N, w k
    let θBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).θCurr
    let sBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).sCurr
    ((m : ℝ) * ((N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)))) *
        (genLagrangianReal m n A y R θBar sStar - genLagrangianReal m n A y R θStar sBar) ≤
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 := by
  intro seq w W θBar sBar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have herg := genConvex_ergodic_gap_le hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep θ0 hs0 hsp.1.2 hsp.2.1 N hN
  have hW_ge := sum_lassoWeight_ge hρ0_pos hσ0 hτ0 N
  have hW_nn : 0 ≤ (N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)) := by
    have h1 : 0 ≤ Real.sqrt (1 + σ0) - 1 := sub_nonneg.mpr
      (by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith)
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
    positivity
  have hsBar_cc : ∀ i : Fin m, sBar i ∈ Set.Icc (0 : ℝ) 1 := by
    have hw_pos : ∀ k : ℕ, 0 < w k := lassoWeight_pos hρ0_pos hσ0 hτ0
    have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hw_pos k) ⟨0, Finset.mem_range.mpr hN⟩
    have hj := (convexOn_psiFunReal m).1.sum_mem (t := Finset.range N) (w := fun k ↦ W⁻¹ * w k)
      (z := fun k ↦ (seq (k + 1)).sCurr)
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_pos k).le)
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne')
      (fun k _ i ↦ Set.Ioo_subset_Icc_self
        (genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 (k + 1) i))
    have heq_bar : sBar = ∑ k ∈ Finset.range N, (W⁻¹ * w k) • (seq (k + 1)).sCurr := by
      dsimp only [sBar]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_smul ..
    rwa [← heq_bar] at hj
  have hgap_nn : 0 ≤ genLagrangianReal m n A y R θBar sStar -
      genLagrangianReal m n A y R θStar sBar := by
    have hL1 : genLagrangianReal m n A y R θStar sBar ≤
        genLagrangianReal m n A y R θStar sStar := by
      have h := hsp.2.2.1 sBar hsBar_cc
      rwa [genLagrangian_eq_coe_genLagrangianReal A y hsp.1.1 hsp.1.2 sBar,
        genLagrangian_eq_coe_genLagrangianReal A y hsp.1.1 hsp.1.2 sStar,
        EReal.coe_le_coe_iff] at h
    have hL2 : genLagrangianReal m n A y R θStar sStar ≤
        genLagrangianReal m n A y R θBar sStar := by
      have h := hsp.2.2.2 θBar
      rwa [genLagrangian_eq_coe_genLagrangianReal A y hsp.1.1 hsp.1.2 sStar,
        genLagrangian_eq_coe_genLagrangianReal A y herg.1.1 herg.1.2 sStar,
        EReal.coe_le_coe_iff] at h
    exact sub_nonneg.mpr (hL1.trans hL2)
  have hmono :
      ((m : ℝ) * ((N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)))) *
          (genLagrangianReal m n A y R θBar sStar - genLagrangianReal m n A y R θStar sBar) ≤
        (m : ℝ) * W *
          (genLagrangianReal m n A y R θBar sStar - genLagrangianReal m n A y R θStar sBar) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_ge hm_pos.le) hgap_nn
  exact hmono.trans herg.2

private lemma gen_beta_params {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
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
    rw [mul_div_cancel₀ 4 hm_pos.ne'] at hmul; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt : β < 1 := by dsimp only [β]; linarith
  have hr_le : r ≤ β ^ 2 := by
    have hsq : 0 ≤ (r - 1) ^ 2 / 4 := by positivity
    have hid : β ^ 2 - r = (r - 1) ^ 2 / 4 := by dsimp only [β]; ring
    linarith
  refine ⟨hβ_pos, hβ_lt, sub_pos.mpr hβ_lt, by dsimp only [β, r]; ring, ?_⟩
  have heq : τ0 * σ0 * matOpNorm A ^ 2 = r * (4 / (m : ℝ)) := by
    dsimp only [r]; field_simp [hm_pos.ne']
  rw [heq]; exact mul_le_mul_of_nonneg_right hr_le (by positivity)

private lemma genConvex_lyapunov_descent {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    {θ' : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θ' sStar) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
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
  obtain ⟨hβ_pos, _, h1β_pos, _, hstep_β⟩ := gen_beta_params hm A hσ0 hτ0 hstep_lt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw_pos : ∀ k : ℕ, 0 < w k := lassoWeight_pos hρ0_pos hσ0 hτ0
  have hstep_k : ∀ k : ℕ,
      lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq (k + 1) +
        (1 - β) * ((2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
          w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) ≤
        lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq k := fun k ↦ by
    have h1 := genConvex_oneStep_lyapunov hm A y hR_prop hR_conv hR_lsc
      hρ0_pos hσ0 hτ0 hβ_pos hstep_β θ0 hs0 hsp.1.2 hsp.2.1 k
    dsimp only at h1
    have hsNext_cc : ∀ i : Fin m, (seq (k + 1)).sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 (k + 1) i)
    have hθNext_dom := genConvexSeq_succ_θCurr_mem_dom hm A y hR_prop hR_conv hR_lsc
      hρ0_pos hσ0 hτ0 θ0 s0 k
    have hgap_nn : 0 ≤ (m : ℝ) * w k *
        (genLagrangianReal m n A y R (seq (k + 1)).θCurr sStar -
          genLagrangianReal m n A y R θ' (seq (k + 1)).sCurr) := by
      have hL1 : genLagrangianReal m n A y R θ' (seq (k + 1)).sCurr ≤
          genLagrangianReal m n A y R θ' sStar := by
        have h := hsp.2.2.1 (seq (k + 1)).sCurr hsNext_cc
        rwa [genLagrangian_eq_coe_genLagrangianReal A y hsp.1.1 hsp.1.2 _,
          genLagrangian_eq_coe_genLagrangianReal A y hsp.1.1 hsp.1.2 sStar,
          EReal.coe_le_coe_iff] at h
      have hL2 : genLagrangianReal m n A y R θ' sStar ≤
          genLagrangianReal m n A y R (seq (k + 1)).θCurr sStar := by
        have h := hsp.2.2.2 (seq (k + 1)).θCurr
        rwa [genLagrangian_eq_coe_genLagrangianReal A y hsp.1.1 hsp.1.2 sStar,
          genLagrangian_eq_coe_genLagrangianReal A y hθNext_dom.1 hθNext_dom.2 sStar,
          EReal.coe_le_coe_iff] at h
      exact mul_nonneg (mul_nonneg hm_pos.le (hw_pos k).le) (sub_nonneg.mpr (hL1.trans hL2))
    have hinv_k := lassoStepParams_invariants hρ0_pos hσ0 hτ0 k
    dsimp only at hinv_k
    have hwσ : lassoWeight ρ0 σ0 τ0 k * (lassoStepParams ρ0 σ0 τ0 k).2.1⁻¹ =
        lassoWeight ρ0 σ0 τ0 k ^ 2 * σ0⁻¹ := by
      rw [hinv_k.2.1]; field_simp [(hw_pos k).ne', hσ0.ne']
    rw [hwσ] at h1
    dsimp only [seq, w, β] at hgap_nn ⊢
    linarith
  have hcoerc : ∀ M : ℕ,
      (2 * τ0)⁻¹ * ‖θ' - (seq M).θCurr‖ ^ 2 +
        (1 - β) * (w M ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq M).sCurr +
          (2 * τ0)⁻¹ * ‖(seq M).θCurr - (seq M).θPrev‖ ^ 2) ≤
        lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq M := fun M ↦
    genConvex_lyapunov_coercive_le hm A y R hρ0_pos hσ0 hτ0 hβ_pos hstep_β θ0 hs0 θ' hsp.2.1 M
  have hanti : Antitone (lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq) :=
    antitone_nat_of_succ_le fun k ↦ by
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
          (klBregmanDivReal_nonneg m _ _)) (by positivity))
    linarith
  have hbdd : BddBelow (Set.range (lassoLyapunov m n A ρ0 σ0 τ0 θ' sStar seq)) :=
    ⟨0, by rintro _ ⟨M, rfl⟩; exact hnonneg M⟩
  exact ⟨hstep_k, hcoerc, ⟨_, tendsto_atTop_ciInf hanti hbdd⟩⟩

/-- **$O(1 / k^2)$ dual KL divergence convergence rate** for adaptive general convex PDHG. -/
theorem genConvex_dual_kl_rate_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    let c := (1 - (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4) / 2
    c * σ0⁻¹ * (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 *
        klBregmanDivReal m sStar (seq N).sCurr ≤
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 := by
  intro seq c
  obtain ⟨_, _, hc_pos, hc_eq, _⟩ := gen_beta_params hm A hσ0 hτ0 hstep_lt
  obtain ⟨hstep_k, hcoerc, _⟩ := genConvex_lyapunov_descent hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt θ0 hs0 hsp
  have hV_le : lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N ≤
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 := by
    rw [← genConvex_lassoLyapunov_zero A y R ρ0 σ0 τ0 θ0 θStar s0 sStar]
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
    rw [show c * σ0⁻¹ * (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 *
        klBregmanDivReal m sStar (seq N).sCurr =
        (c * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) *
          (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 by ring,
      show c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) =
        (c * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) *
          lassoWeight ρ0 σ0 τ0 N ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hw_sq hkl_nn
  have hco := hcoerc N
  rw [hc_eq] at hco
  have hco' : (2 * τ0)⁻¹ * ‖θStar - (seq N).θCurr‖ ^ 2 +
      c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr) +
      c * ((2 * τ0)⁻¹ * ‖(seq N).θCurr - (seq N).θPrev‖ ^ 2) ≤
      lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N := by
    dsimp only [seq, c] at hco ⊢; linarith
  have hnn1 : 0 ≤ (2 * τ0)⁻¹ * ‖θStar - (seq N).θCurr‖ ^ 2 := by positivity
  have hnn2 : 0 ≤ c * ((2 * τ0)⁻¹ * ‖(seq N).θCurr - (seq N).θPrev‖ ^ 2) :=
    mul_nonneg hc_pos'.le (by positivity)
  have hmid : c * (lassoWeight ρ0 σ0 τ0 N ^ 2 * σ0⁻¹ *
      klBregmanDivReal m sStar (seq N).sCurr) ≤
      lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N := by
    dsimp only [seq, c] at hco' hnn1 hnn2 ⊢; linarith [hco', hnn1, hnn2]
  exact hlin_le.trans (hmid.trans hV_le)

/-- **Dual iterate convergence** $s^{(k)} \to s^*$ for adaptive general convex PDHG under
$\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < \frac{4}{m}$. -/
theorem genConvex_tendsto_dual {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) := by
  intro seq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c : ℝ := (1 - (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4) / 2
  set C0 : ℝ := (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0
  set a : ℝ := Real.sqrt (1 + σ0) - 1
  have hb := gen_beta_params hm A hσ0 hτ0 hstep_lt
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
  have hrate := genConvex_dual_kl_rate_le hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0 k
  dsimp only at hrate
  have hsCurr := genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 k
  have hpinsk := two_mul_norm_sq_le_klBregmanDivReal hsp.2.1
    (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i))
    (klBregmanDiv_ne_top_of_mem_Ioo hsp.2.1 hsCurr)
  have hlin_pos : 0 < 1 + a * (k : ℝ) := by positivity
  have hcoef_pos : 0 < 2 * c * σ0⁻¹ := by positivity
  have hsq : ‖(seq k).sCurr - sStar‖ ^ 2 ≤
      (C0 / (2 * c * σ0⁻¹)) / (1 + a * (k : ℝ)) ^ 2 := by
    rw [norm_sub_rev, le_div_iff₀ (sq_pos_of_pos hlin_pos), le_div_iff₀ hcoef_pos]
    have hmul : (2 * c * σ0⁻¹) * (1 + a * (k : ℝ)) ^ 2 * ‖sStar - (seq k).sCurr‖ ^ 2 ≤
        c * σ0⁻¹ * (1 + a * (k : ℝ)) ^ 2 * klBregmanDivReal m sStar (seq k).sCurr := by
      have heq : (2 * c * σ0⁻¹) * (1 + a * (k : ℝ)) ^ 2 * ‖sStar - (seq k).sCurr‖ ^ 2 =
          (c * σ0⁻¹ * (1 + a * (k : ℝ)) ^ 2) * (2 * ‖sStar - (seq k).sCurr‖ ^ 2) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hpinsk (by positivity)
    dsimp only [c, a, C0, seq] at hmul ⊢; linarith [hmul, hrate]
  rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hlin_pos.le, ?_⟩
  rw [div_pow, Real.sq_sqrt (div_nonneg (add_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.mpr hσ0.le) (klBregmanDivReal_nonneg m _ _))) hcoef_pos.le)]
  exact hsq

/-- Successive iterate differences vanish in norm for adaptive general convex PDHG. -/
theorem genConvex_tendsto_diff_zero {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    Tendsto (fun k ↦ (seq (k + 1)).θCurr - (seq k).θCurr) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) atTop (𝓝 0) := by
  intro seq w
  obtain ⟨_, _, hc_pos, hc_eq, _⟩ := gen_beta_params hm A hσ0 hτ0 hstep_lt
  obtain ⟨hstep_k, hcoerc, _⟩ := genConvex_lyapunov_descent hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt θ0 hs0 hsp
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
        dsimp only [seq, w, c] at ih hk ⊢; linarith
    have hVN : 0 ≤ lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq N := by
      have hco := hcoerc N
      rw [hc_eq] at hco
      have h1 : 0 ≤ (2 * τ0)⁻¹ * ‖θStar - (seq N).θCurr‖ ^ 2 := by positivity
      have h2 : 0 ≤ c * (w N ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq N).sCurr +
          (2 * τ0)⁻¹ * ‖(seq N).θCurr - (seq N).θPrev‖ ^ 2) :=
        mul_nonneg hc_pos'.le (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
          (inv_nonneg.mpr hσ0.le)) (klBregmanDivReal_nonneg m _ _)) (by positivity))
      dsimp only [seq, w, c] at h1 h2 hco ⊢; linarith
    rw [Finset.mul_sum]; linarith
  have hsumm_all : Summable (fun k : ℕ ↦ (2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2 +
      w k ^ 2 * σ0⁻¹ * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) := by
    refine summable_of_sum_range_le (c := V0 / c) (fun k ↦ add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hσ0.le))
        (klBregmanDivReal_nonneg m _ _))) (fun N ↦ ?_)
    rw [le_div_iff₀ hc_pos']; linarith [hsum_bd N]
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
    rwa [h0_eq, mul_zero] at hsq0
  have hθ_diff : Tendsto (fun k ↦ (seq (k + 1)).θCurr - (seq k).θCurr) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ Real.sqrt (‖(seq k).θCurr - (seq k).θPrev‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hθ_sq_zero.sqrt
    have hsqrt : Tendsto (fun k ↦ ‖(seq k).θCurr - (seq k).θPrev‖) atTop (𝓝 0) :=
      hsq.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    rw [← tendsto_add_atTop_iff_nat 1] at hsqrt
    exact hsqrt.congr fun k ↦ by
      simp only [sub_zero]
      dsimp only [seq]
      rw [genConvexSeq_succ, genConvexStep_θPrev]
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
    have hsCurr := genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 k
    have hsNext := genConvexSeq_sCurr_mem_Ioo A y R ρ0 σ0 τ0 θ0 hs0 (k + 1)
    have hpinsk := two_mul_norm_sq_le_klBregmanDivReal
      (fun i ↦ Set.Ioo_subset_Icc_self (hsNext i))
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i))
      (klBregmanDiv_ne_top_of_mem_Ioo (fun i ↦ Set.Ioo_subset_Icc_self (hsNext i)) hsCurr)
    have hmul := mul_le_mul_of_nonneg_left hpinsk (by positivity : 0 ≤ w k ^ 2 / 2)
    have heq_l : (w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 =
        (w k ^ 2 / 2) * (2 * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ ^ 2) := by ring
    have heq_r : (σ0 / 2) * (w k ^ 2 * σ0⁻¹ *
        klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr) =
        (w k ^ 2 / 2) * klBregmanDivReal m (seq (k + 1)).sCurr (seq k).sCurr := by
      field_simp [hσ0.ne']
    rwa [heq_l, heq_r]
  have hs_diff : Tendsto (fun k ↦ w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ Real.sqrt ((w k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2))
        atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hs_sq_zero.sqrt
    exact hsq.congr fun k ↦
      Real.sqrt_sq (mul_nonneg (lassoWeight_pos hρ0_pos hσ0 hτ0 k).le (norm_nonneg _))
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
    convert (hdiv.log (div_pos ht_pos h1t_pos).ne') using 1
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
      calc (1 : ℝ) = (2 / δ) * (δ / 2) := by field_simp [hδ.ne']
        _ ≤ (2 / δ) * (t * (1 - t)) := mul_le_mul_of_nonneg_left hprod_ge (by positivity))
    (convex_Icc δ (1 - δ)) hb ha
  simpa [Real.norm_eq_abs] using hbound

/-- **Primal–dual residual convergence criterion** (`2_methodology.tex`, line 130):
$\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$ for adaptive general convex
PDHG under $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < \frac{4}{m}$. -/
theorem genConvex_tendsto_residual_zero {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
      atTop (𝓝 0) := by
  intro seq
  have hs_tendsto := genConvex_tendsto_dual hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  obtain ⟨hθ_diff, hs_diff⟩ := genConvex_tendsto_diff_zero hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  dsimp only at hs_tendsto hθ_diff hs_diff
  have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hcond := (isGenSaddlePoint_iff_optCond hm A y R θStar sStar).mp hsp
    rw [hcond.2 i]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  let δ : Fin m → ℝ := fun i ↦ min (sStar i / 2) ((1 - sStar i) / 2)
  have hδ_pos : ∀ i : Fin m, 0 < δ i := fun i ↦
    lt_min (half_pos (hsStar_oo i).1) (half_pos (sub_pos.mpr (hsStar_oo i).2))
  have hev_all : ∀ᶠ k in atTop, ∀ i : Fin m,
      (seq k).sCurr i ∈ Set.Icc (δ i) (1 - δ i) ∧
        (seq (k + 1)).sCurr i ∈ Set.Icc (δ i) (1 - δ i) := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hcoord_lim : Tendsto (fun k ↦ (seq k).sCurr i) atTop (𝓝 (sStar i)) :=
      ((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).continuousAt.tendsto.comp hs_tendsto
    have hIoo : Set.Ioo (δ i) (1 - δ i) ∈ 𝓝 (sStar i) := by
      refine IsOpen.mem_nhds isOpen_Ioo ⟨?_, ?_⟩
      · have h1 : δ i ≤ sStar i / 2 := min_le_left _ _; linarith [(hsStar_oo i).1]
      · have h2 : δ i ≤ (1 - sStar i) / 2 := min_le_right _ _; linarith [(hsStar_oo i).2]
    have hev1 : ∀ᶠ k in atTop, (seq k).sCurr i ∈ Set.Icc (δ i) (1 - δ i) :=
      (hcoord_lim.eventually hIoo).mono fun _ hk ↦ Set.Ioo_subset_Icc_self hk
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev1
    exact hev1.and (eventually_atTop.mpr ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩)
  let Lψ : ℝ := ∑ i : Fin m, (2 / δ i)
  have hLψ_nn : 0 ≤ Lψ := Finset.sum_nonneg fun i _ ↦ by positivity [hδ_pos i]
  have h_wgrad_zero : Tendsto (fun k ↦
      lassoWeight ρ0 σ0 τ0 k * ‖gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr‖)
      atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun k ↦
        (Real.sqrt (m : ℝ) * Lψ) *
          (lassoWeight ρ0 σ0 τ0 k * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ ↦ Real.sqrt (m : ℝ) * Lψ) atTop
          (𝓝 (Real.sqrt (m : ℝ) * Lψ))).mul hs_diff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
      (Eventually.of_forall fun k ↦
        mul_nonneg (lassoWeight_pos hρ0_pos hσ0 hτ0 k).le (norm_nonneg _))
      (hev_all.mono fun k hk ↦ ?_)
    have hcoord_le : ∀ i : Fin m,
        |(gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) i| ≤
          Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ := fun i ↦ by
      rw [PiLp.sub_apply, gradPsi_apply, gradPsi_apply]
      have hlip := log_div_one_sub_lip (hδ_pos i) (hk i).1 (hk i).2
      have hle_sum : 2 / δ i ≤ Lψ :=
        Finset.single_le_sum (f := fun j : Fin m ↦ 2 / δ j)
          (fun j _ ↦ (div_pos two_pos (hδ_pos j)).le) (Finset.mem_univ i)
      have habs_le : |(seq k).sCurr i - (seq (k + 1)).sCurr i| ≤
          ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ := by
        rw [abs_sub_comm]
        simpa [PiLp.sub_apply] using
          PiLp.norm_apply_le (p := 2) ((seq (k + 1)).sCurr - (seq k).sCurr) i
      exact hlip.trans (mul_le_mul hle_sum habs_le (abs_nonneg _) hLψ_nn)
    have hnorm_le : ‖gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr‖ ≤
        Real.sqrt (m : ℝ) * Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      have hsq : ∑ i : Fin m, ((gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) i) ^ 2 ≤
          (Real.sqrt (m : ℝ) * Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 := by
        calc ∑ i : Fin m, ((gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) i) ^ 2
            ≤ ∑ _i : Fin m, (Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [← sq_abs ((gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr) i)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le i) 2
          _ = (m : ℝ) * (Lψ * ‖(seq (k + 1)).sCurr - (seq k).sCurr‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = _ := by
            conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            rw [mul_pow]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hwk := mul_le_mul_of_nonneg_left hnorm_le (lassoWeight_pos hρ0_pos hσ0 hτ0 k).le
    linarith [hwk]
  have hshift : Tendsto (fun k ↦ ‖A.toEuclideanLin (seq (k + 1)).θCurr -
      gradPsi m (seq (k + 1)).sCurr‖) atTop (𝓝 0) := by
    have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m)) := A.toEuclideanLin.continuous_of_finiteDimensional
    have hA_diff : Tendsto (fun k ↦ ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)‖)
        atTop (𝓝 0) := by
      dsimp only [seq] at hθ_diff ⊢
      simpa only [Function.comp_def, map_zero, norm_zero] using
        (hA_cont.continuousAt.tendsto.comp hθ_diff).norm
    have hA_prev' : Tendsto (fun k ↦ ‖A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖)
        atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]; exact hA_diff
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
          ((seq k).θCurr + ρk • ((seq k).θCurr - (seq k).θPrev)) := by
        dsimp only [seq, ρk, σk]; rw [genConvexSeq_succ, genConvexStep_sCurr]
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
          rw [← hsub, hmul]; module
        have hmul2 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ σk⁻¹ • v) hstep1
        rw [inv_smul_smul₀ hσ_ne, smul_add, smul_smul, inv_mul_cancel_left₀ hσ_ne] at hmul2
        rw [show A.toEuclideanLin (seq k).θCurr - gradPsi m (seq (k + 1)).sCurr =
            -(gradPsi m (seq (k + 1)).sCurr - A.toEuclideanLin (seq k).θCurr) by abel, hmul2,
          show gradPsi m (seq k).sCurr - gradPsi m (seq (k + 1)).sCurr =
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
      calc ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr) +
              (σk⁻¹ • (gradPsi m (seq (k + 1)).sCurr - gradPsi m (seq k).sCurr) -
                ρk • A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))‖
          ≤ ‖A.toEuclideanLin ((seq (k + 1)).θCurr - (seq k).θCurr)‖ +
              (‖σk⁻¹ • (gradPsi m (seq (k + 1)).sCurr - gradPsi m (seq k).sCurr)‖ +
                ‖ρk • A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev)‖) :=
            (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ _ := by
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
      simpa using (hA_diff.add (tendsto_const_nhds.mul h_wgrad_zero)).add hA_prev'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_ge_atTop 1 |>.mono hsplit)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Full primal–dual iterate convergence** (`2_methodology.tex`, line 138):
for any proper, lower semicontinuous, convex penalty $R : \mathbb{R}^n \to \overline{\mathbb{R}}$,
whenever $\tau^{(0)}\sigma^{(0)}\|A\|_{\mathrm{op}}^2 < \frac{4}{m}$ and a saddle point
$(\theta^*, s^*)$ exists, the entire sequence $(\theta^{(k)}, s^{(k)})$ converges to a saddle
point $(\theta^\infty, s^*)$ of `genLagrangian` with $\|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2
\to 0$. -/
theorem genConvex_tendsto_saddlePoint {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0_pos : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    ∃ θInf : EuclideanSpace ℝ (Fin n),
      IsGenSaddlePoint m n A y R θInf sStar ∧
        Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θInf) ∧
        Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
        Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
          atTop (𝓝 0) := by
  intro seq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_tendsto := genConvex_tendsto_dual hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  obtain ⟨hθ_diff, _⟩ := genConvex_tendsto_diff_zero hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  have hres := genConvex_tendsto_residual_zero hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  dsimp only at hs_tendsto hθ_diff hres
  obtain ⟨hstep_k, hcoerc, _⟩ := genConvex_lyapunov_descent hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt θ0 hs0 hsp
  set V0 : ℝ := lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq 0
  set rad : ℝ := Real.sqrt (2 * τ0 * V0)
  have hc_pos := (gen_beta_params hm A hσ0 hτ0 hstep_lt).2.2.1
  have hball : ∀ k : ℕ, (seq k).θCurr ∈ Metric.closedBall θStar rad := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hVk : lassoLyapunov m n A ρ0 σ0 τ0 θStar sStar seq k ≤ V0 := by
      induction k with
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
    have hco := hcoerc k
    have hrem_nn : 0 ≤ (1 - ((m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4 + 1) / 2) *
        (lassoWeight ρ0 σ0 τ0 k ^ 2 * σ0⁻¹ * klBregmanDivReal m sStar (seq k).sCurr +
          (2 * τ0)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2) :=
      mul_nonneg hc_pos.le (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (inv_nonneg.mpr hσ0.le)) (klBregmanDivReal_nonneg m _ _)) (by positivity))
    have hsq : ‖θStar - (seq k).θCurr‖ ^ 2 ≤ 2 * τ0 * V0 := by
      have h1 : (2 * τ0)⁻¹ * ‖θStar - (seq k).θCurr‖ ^ 2 ≤ V0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * τ0)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * τ0 ≠ 0), one_mul] at hmul
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hcluster_sp : ∀ {φ : ℕ → ℕ} {θ' : EuclideanSpace ℝ (Fin n)},
      Tendsto φ atTop atTop → Tendsto (fun j ↦ (seq (φ j)).θCurr) atTop (𝓝 θ') →
      IsGenSaddlePoint m n A y R θ' sStar := by
    intro φ θ' hφ_top hφ_lim
    have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m)) := A.toEuclideanLin.continuous_of_finiteDimensional
    have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
      have hcond := (isGenSaddlePoint_iff_optCond hm A y R θStar sStar).mp hsp
      rw [hcond.2 i]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    have hgrad_cont : ContinuousAt (gradPsi m) sStar := by
      have hfun : gradPsi m = (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
          (fun s : EuclideanSpace ℝ (Fin m) ↦ fun i : Fin m ↦ Real.log (s i / (1 - s i))) := by
        ext s i; exact gradPsi_apply m s i
      rw [hfun]
      refine ContinuousAt.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt) ?_
      rw [continuousAt_pi]; intro i
      have hcomp_s : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ s i) sStar :=
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).continuousAt
      exact (hcomp_s.div (continuousAt_const.sub hcomp_s)
        (sub_pos.mpr (hsStar_oo i).2).ne').log
        (div_pos (hsStar_oo i).1 (sub_pos.mpr (hsStar_oo i).2)).ne'
    have hres_eq : A.toEuclideanLin θ' - gradPsi m sStar = 0 := by
      have hdiff_lim : Tendsto (fun j ↦
          A.toEuclideanLin (seq (φ j)).θCurr - gradPsi m (seq (φ j)).sCurr) atTop
          (𝓝 (A.toEuclideanLin θ' - gradPsi m sStar)) :=
        (hA_cont.continuousAt.tendsto.comp hφ_lim).sub
          (hgrad_cont.tendsto.comp (hs_tendsto.comp hφ_top))
      exact norm_eq_zero.mp (tendsto_nhds_unique hdiff_lim.norm (hres.comp hφ_top))
    have hsig : ∀ i : Fin m, sStar i = Real.sigmoid (A.toEuclideanLin θ' i) := fun i ↦ by
      have hi : A.toEuclideanLin θ' i = gradPsi m sStar i := by
        have h0 := congrFun (congrArg WithLp.ofLp hres_eq) i
        simp only [PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero] at h0; exact h0
      have hs01 := hsStar_oo i
      have hexp : Real.exp (-(A.toEuclideanLin θ' i)) = (1 - sStar i) / sStar i := by
        rw [hi, gradPsi_apply, Real.exp_neg, Real.exp_log (div_pos hs01.1 (sub_pos.mpr hs01.2)),
          inv_div]
      rw [Real.sigmoid_def, hexp]; field_simp [hs01.1.ne']; ring
    have hdiff_φ : Tendsto (fun j ↦ (seq (φ j + 1)).θCurr - (seq (φ j)).θCurr)
        atTop (𝓝 0) := by
      dsimp only [seq]
      exact hθ_diff.comp hφ_top
    have hnext_lim : Tendsto (fun j ↦ (seq (φ j + 1)).θCurr) atTop (𝓝 θ') := by
      have heq : (fun j ↦ (seq (φ j + 1)).θCurr) =
          fun j ↦ (seq (φ j)).θCurr + ((seq (φ j + 1)).θCurr - (seq (φ j)).θCurr) := by
        funext j; rw [add_comm ((seq (φ j)).θCurr), sub_add_cancel]
      rw [heq]; simpa only [add_zero] using hφ_lim.add hdiff_φ
    have hs_next_lim : Tendsto (fun j ↦ (seq (φ j + 1)).sCurr) atTop (𝓝 sStar) :=
      ((tendsto_add_atTop_iff_nat 1).mpr hs_tendsto).comp hφ_top
    have hR_le_lim : ∀ (θ : EuclideanSpace ℝ (Fin n)), R θ ≠ ⊤ →
        R θ' ≤ (((R θ).toReal - (m : ℝ)⁻¹ *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sStar - y)
            (A.toEuclideanLin (θ' - θ)) : ℝ) : EReal) := by
      intro θ hθ_top
      let rhs : ℕ → ℝ := fun j ↦ (R θ).toReal -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (φ j + 1)).sCurr - y)
          (A.toEuclideanLin ((seq (φ j + 1)).θCurr - θ)) -
        (m : ℝ)⁻¹ * ((lassoStepParams ρ0 σ0 τ0 (φ j)).2.2⁻¹ *
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _
            ((seq (φ j + 1)).θCurr - (seq (φ j)).θCurr) ((seq (φ j + 1)).θCurr - θ))
      let rhs_lim : ℝ := (R θ).toReal - (m : ℝ)⁻¹ *
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sStar - y) (A.toEuclideanLin (θ' - θ))
      have hineq : ∀ j : ℕ, (R (seq (φ j + 1)).θCurr).toReal ≤ rhs j := fun j ↦ by
        set k := φ j
        set τk := (lassoStepParams ρ0 σ0 τ0 k).2.2
        have hpos_k := lassoStepParams_pos hρ0_pos hσ0 hτ0 k
        have hpr := genConvexPrimalStep_variational_real hm A y hR_prop hR_conv hR_lsc
          hpos_k.2.2 (seq k).θCurr (seq (k + 1)).sCurr hθ_top
        have hθNext_eq : genConvexPrimalNext m n A y R τk (seq k).θCurr
            (seq (k + 1)).sCurr = (seq (k + 1)).θCurr := by
          have hst : seq (k + 1) = genConvexStep m n A y R (lassoStepParams ρ0 σ0 τ0 k).1
              (lassoStepParams ρ0 σ0 τ0 k).2.1 τk (seq k) :=
            genConvexSeq_succ m n A y R ρ0 σ0 τ0 θ0 s0 k
          conv_rhs => rw [hst, genConvexStep_θCurr, ← hst]
        dsimp only at hpr; rw [hθNext_eq] at hpr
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
          rw [hnorm, hin]; field_simp [hpos_k.2.2.ne']; ring
        have hm_le : (m : ℝ) * (R (seq (k + 1)).θCurr).toReal ≤ (m : ℝ) * rhs j := by
          have : (m : ℝ) * rhs j = (m : ℝ) * (R θ).toReal -
              @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq (k + 1)).sCurr - y)
                (A.toEuclideanLin ((seq (k + 1)).θCurr - θ)) -
              τk⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
                ((seq (k + 1)).θCurr - (seq k).θCurr) ((seq (k + 1)).θCurr - θ) := by
            dsimp only [rhs, k, τk]; field_simp [hm_pos.ne']
          linarith [hpr, hsq_id, this]
        exact le_of_mul_le_mul_left hm_le hm_pos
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
                ‖(seq (φ j + 1)).θCurr - θ‖) := fun j ↦ by
          have hinv_le : (lassoStepParams ρ0 σ0 τ0 (φ j)).2.2⁻¹ ≤ τ0⁻¹ := by
            have hinv := (lassoStepParams_invariants hρ0_pos hσ0 hτ0 (φ j)).1
            have hw1 := lassoWeight_ge_one hρ0_pos hσ0 hτ0 (φ j)
            rw [hinv]; exact inv_anti₀ hτ0 (le_mul_of_one_le_left hτ0.le hw1)
          have hpos_k := lassoStepParams_pos hρ0_pos hσ0 hτ0 (φ j)
          rw [abs_mul, abs_of_pos (inv_pos.mpr hpos_k.2.2)]
          exact mul_le_mul hinv_le (abs_real_inner_le_norm _ _) (abs_nonneg _)
            (inv_nonneg.mpr hτ0.le)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [neg_zero] using hbd_lim.neg) hbd_lim
          (fun j ↦ (abs_le.mp (hbound j)).1) (fun j ↦ (abs_le.mp (hbound j)).2)
      have hrhs_tend : Tendsto rhs atTop (𝓝 rhs_lim) := by
        have h2 := ((hs_next_lim.sub (tendsto_const_nhds (x := y))).inner (𝕜 := ℝ)
          (hA_cont.continuousAt.tendsto.comp
            (hnext_lim.sub (tendsto_const_nhds (x := θ)))))
        have hlim := ((tendsto_const_nhds (x := (R θ).toReal)).sub
          ((tendsto_const_nhds (x := (m : ℝ)⁻¹)).mul h2)).sub
          ((tendsto_const_nhds (x := (m : ℝ)⁻¹)).mul hterm3_zero)
        simpa [rhs, rhs_lim] using hlim
      by_contra! hgt
      obtain ⟨q, hq_lo, hq_hi⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
      have hq_lo' : rhs_lim < q := EReal.coe_lt_coe_iff.mp hq_lo
      have hev1 : ∀ᶠ j in atTop, (q : EReal) < R (seq (φ j + 1)).θCurr :=
        hnext_lim.eventually ((hR_lsc.isOpen_preimage (q : EReal)).mem_nhds hq_hi)
      have hev2 : ∀ᶠ j in atTop, rhs j < q := hrhs_tend.eventually (gt_mem_nhds hq_lo')
      obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
      have hdom := genConvexSeq_succ_θCurr_mem_dom hm A y hR_prop hR_conv hR_lsc
        hρ0_pos hσ0 hτ0 θ0 s0 (φ j)
      rw [← EReal.coe_toReal hdom.2 hdom.1, EReal.coe_lt_coe_iff] at hj1
      linarith [hineq j]
    have hθ'_top : R θ' ≠ ⊤ := by
      have h := hR_le_lim θStar hsp.1.2
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
    have hopt_primal : (m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) R θ' := by
      refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
        (innerₗ (EuclideanSpace ℝ (Fin n))) hR_prop.ne_bot hθ'_top).mpr fun θ hθ_top ↦ ?_
      have hle := hR_le_lim θ hθ_top
      rw [← EReal.coe_toReal hθ'_top (hR_prop.ne_bot θ'), EReal.coe_le_coe_iff] at hle
      rw [innerₗ_apply_apply, real_inner_comm _ _, real_inner_smul_left,
        ← inner_toEuclideanLin A (y - sStar) (θ - θ')]
      have hs_neg : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar)
            (A.toEuclideanLin (θ - θ')) =
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sStar - y) (A.toEuclideanLin (θ' - θ)) := by
        rw [← neg_sub sStar y, ← neg_sub θ' θ, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      rw [hs_neg]; linarith
    exact (isGenSaddlePoint_iff_optCond hm A y R θ' sStar).mpr ⟨hopt_primal, hsig⟩
  obtain ⟨θInf, _, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    (isCompact_closedBall θStar rad).tendsto_subseq hball
  have hspInf : IsGenSaddlePoint m n A y R θInf sStar :=
    hcluster_sp hφ₀_mono.tendsto_atTop hφ₀_lim
  refine ⟨θInf, hspInf, ?_, hs_tendsto, hres⟩
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨θ₂, _, ms, hms_mono, hms_lim⟩ :=
    (isCompact_closedBall θStar rad).tendsto_subseq (fun j ↦ hball (ns j))
  have hcomp_top : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms_mono.tendsto_atTop
  have hsp₂ : IsGenSaddlePoint m n A y R θ₂ sStar := hcluster_sp hcomp_top hms_lim
  obtain ⟨_, _, L1, hL1⟩ := genConvex_lyapunov_descent hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt θ0 hs0 hspInf
  obtain ⟨_, _, L2, hL2⟩ := genConvex_lyapunov_descent hm A y hR_prop hR_conv hR_lsc
    hρ0_pos hσ0 hτ0 hstep_lt θ0 hs0 hsp₂
  have hdiff_lim : Tendsto (fun k ↦ (2 * τ0)⁻¹ *
      (‖θInf - (seq k).θCurr‖ ^ 2 - ‖θ₂ - (seq k).θCurr‖ ^ 2)) atTop (𝓝 (L1 - L2)) := by
    have heq : (fun k ↦ (2 * τ0)⁻¹ * (‖θInf - (seq k).θCurr‖ ^ 2 - ‖θ₂ - (seq k).θCurr‖ ^ 2)) =
        fun k ↦ lassoLyapunov m n A ρ0 σ0 τ0 θInf sStar seq k -
          lassoLyapunov m n A ρ0 σ0 τ0 θ₂ sStar seq k := by
      ext k; exact (lassoLyapunov_sub_eq A ρ0 σ0 τ0 θInf θ₂ sStar seq k).symm
    rw [heq]; exact hL1.sub hL2
  have hlim_sub1 : Tendsto (fun j ↦ (2 * τ0)⁻¹ *
      (‖θInf - (seq (φ₀ j)).θCurr‖ ^ 2 - ‖θ₂ - (seq (φ₀ j)).θCurr‖ ^ 2))
      atTop (𝓝 ((2 * τ0)⁻¹ * (0 ^ 2 - ‖θ₂ - θInf‖ ^ 2))) :=
    tendsto_const_nhds.mul (Tendsto.sub
      (by simpa using ((tendsto_const_nhds (x := θInf)).sub hφ₀_lim).norm.pow 2)
      (((tendsto_const_nhds (x := θ₂)).sub hφ₀_lim).norm.pow 2))
  have hlim_sub2 : Tendsto (fun j ↦ (2 * τ0)⁻¹ *
      (‖θInf - (seq ((ns ∘ ms) j)).θCurr‖ ^ 2 - ‖θ₂ - (seq ((ns ∘ ms) j)).θCurr‖ ^ 2))
      atTop (𝓝 ((2 * τ0)⁻¹ * (‖θInf - θ₂‖ ^ 2 - 0 ^ 2))) :=
    tendsto_const_nhds.mul (Tendsto.sub
      (((tendsto_const_nhds (x := θInf)).sub hms_lim).norm.pow 2)
      (by simpa using ((tendsto_const_nhds (x := θ₂)).sub hms_lim).norm.pow 2))
  have hL_le := tendsto_nhds_unique (hdiff_lim.comp hφ₀_mono.tendsto_atTop) hlim_sub1
  have hL_ge := tendsto_nhds_unique (hdiff_lim.comp hcomp_top) hlim_sub2
  have hnorm0 : ‖θ₂ - θInf‖ = 0 := by
    have hsq0 : (2 * τ0)⁻¹ * ‖θ₂ - θInf‖ ^ 2 ≤ 0 := by
      rw [norm_sub_rev] at hL_ge; nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hsq0 (by positivity))
      (sq_nonneg _))
  rw [sub_eq_zero.mp (norm_eq_zero.mp hnorm0)] at hms_lim
  exact ⟨ms, hms_lim⟩

/-- **Canonical full iterate convergence from solution existence** (`2_methodology.tex`, line 138):
for any proper, lower semicontinuous, convex penalty $R : \mathbb{R}^n \to \overline{\mathbb{R}}$
for which `genObjective m n A y R` admits a global minimizer, using
$\sigma^{(0)} = \frac{2}{m \tau^{(0)} \|A\|_{\mathrm{op}}^2}$ produces a saddle point
$(\theta^\infty, s^*)$ with $\theta^{(k)} \to \theta^\infty$, $s^{(k)} \to s^*$, and
$\|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 \to 0$. -/
theorem genConvex_tendsto_saddlePoint_of_exists_isMinOn {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R)
    (hex : ∃ θStar : EuclideanSpace ℝ (Fin n), IsMinOn (genObjective m n A y R) Set.univ θStar)
    {ρ0 τ0 : ℝ} (hρ0_pos : 0 < ρ0) (hτ0 : 0 < τ0)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let σ0 := lassoSigma0 m (matOpNorm A) τ0
    let seq := genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0
    ∃ (θInf : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)),
      IsGenSaddlePoint m n A y R θInf sStar ∧
        IsMinOn (genObjective m n A y R) Set.univ θInf ∧
        Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θInf) ∧
        Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
        Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
          atTop (𝓝 0) := by
  intro σ0 seq
  obtain ⟨θStar, hmin⟩ := hex
  have hsp := isGenSaddlePoint_of_isMinOn_genObjective hm A y hR_prop hR_conv hmin
  have hopA : 0 < matOpNorm A := lt_of_le_of_ne (matOpNorm_nonneg A)
    (fun h0 ↦ hA ((matOpNorm_eq_zero_iff A).mp h0.symm))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ0 : 0 < σ0 := by dsimp only [σ0]; rw [lassoSigma0_def]; positivity
  have hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ) := by
    have heq : τ0 * σ0 * matOpNorm A ^ 2 = 2 / (m : ℝ) := by
      dsimp only [σ0]; rw [lassoSigma0_def]; field_simp [hm_pos.ne', hτ0.ne', hopA.ne']
    rw [heq]; exact div_lt_div_of_pos_right (by norm_num) hm_pos
  obtain ⟨θInf, hspInf, hθ, hs, hres⟩ := genConvex_tendsto_saddlePoint hm A y hR_prop hR_conv
    hR_lsc hρ0_pos hσ0 hτ0 hstep_lt hsp θ0 hs0
  exact ⟨θInf, _, hspInf, isMinOn_genObjective_of_isGenSaddlePoint hm A y hR_prop.ne_bot hspInf,
    hθ, hs, hres⟩

end GeneralConvexConvergence

end Papers.arxiv_2111_15426
