module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian A. Nugroho, Suyash C. Vishnoi,
   Ahmad F. Taha, Christian G. Claudel, and Taposh Banerjee, "Where Should Traffic Sensors Be
   Placed on Highways?", arXiv:2110.00912 (v1), https://arxiv.org/abs/2110.00912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2110_00912.ObserverError

import Mathlib.Algebra.Order.Star.Real

/-!
# Robust Luenberger Observer Synthesis via Bilinear Matrix Inequalities

This module formalizes the bilinear matrix inequality (BMI) synthesis, S-procedure and Schur
complement derivations, disturbance-free exponential convergence, semidefinite-programming (SDP)
convexification for fixed bilinear scalars, and multidimensional strict feasibility for the
discrete-time robust $\mathcal{L}_{\infty}$ Luenberger state observer from Section IV and
Appendix D of Nugroho, Vishnoi, Taha, Claudel, and Banerjee,
*Where Should Traffic Sensors Be Placed on Highways?* (`arXiv:2110.00912v4`).

## Main declarations

- **Loewner negative semidefiniteness and block BMI matrices**:
  `IsLoewnerNegSemidef`, `isLoewnerNegSemidef_iff`, `observerBmiMatrix1`,
  `observerBmiMatrix1_def`, `observerBmiMatrix2`, `observerBmiMatrix2_def`.
- **Schur-complement and S-procedure implications**:
  `alpha_le_one_of_observerBmiMatrix1`, `lyapunov_dissipation_of_observerBmiMatrix1`,
  `perf_sq_le_of_observerBmiMatrix2`, `perf_bound_of_observerBmiMatrix2`.
- **Robust $\mathcal{L}_{\infty}$ observer synthesis and exponential convergence**:
  `lInfty_observer_of_bmi`, `lInfty_observer_of_bmi_global`,
  `lInfty_observer_tendsto_zero_of_bmi`, `lInfty_observer_tendsto_zero_of_bmi_global`.
- **Semidefinite-programming convexification and multidimensional feasibility**:
  `convex_observerSdpSet_fixed_alpha_mu1`, `convex_observerSdpSet_fixed_alpha_mu0`,
  `exists_strict_observerBmi_feasible`.

## Source correspondence

- `` and `\eqref{eq:l_inf_theorem2}`
  (`\eqref{eq:l_inf_theorem2_0}`–`\eqref{eq:l_inf_theorem2_2}`):
  `observerBmiMatrix1`, `observerBmiMatrix2`, `alpha_le_one_of_observerBmiMatrix1`,
  `lyapunov_dissipation_of_observerBmiMatrix1`, `perf_sq_le_of_observerBmiMatrix2`,
  `perf_bound_of_observerBmiMatrix2`, `lInfty_observer_of_bmi`,
  `lInfty_observer_of_bmi_global`, `lInfty_observer_tendsto_zero_of_bmi`,
  `lInfty_observer_tendsto_zero_of_bmi_global`.
- Section IV semidefinite-programming convexification remark following ``:
  `convex_observerSdpSet_fixed_alpha_mu1`, `convex_observerSdpSet_fixed_alpha_mu0`.

## Formalization Notes

- In Appendix D (line 1492), the Schur-complement step for `\eqref{eq:l_inf_theorem2_2}` notes
  `μ₁ > 0`, whereas the statement of `` permits `μ₁ ≥ 0`. Both cases
  `μ₁ = 0` and `μ₁ > 0` are valid without strengthening the theorem hypotheses: when `μ₁ = 0`,
  negative semidefiniteness of `\eqref{eq:l_inf_theorem2_2}` forces
  $\boldsymbol{Z}\boldsymbol{e} = 0$, as proved unconditionally for all `0 ≤ μ₁` in
  `perf_sq_le_of_observerBmiMatrix2` and `perf_bound_of_observerBmiMatrix2`.
-/

public section

namespace Papers.arxiv_2110_00912

open Matrix Filter

/-! ### Bilinear matrix inequalities, Schur complement, and observer synthesis -/

section BmiSynthesis

/-- Loewner negative semidefiniteness $M \preceq 0$ of a real square matrix $M$, defined by
positive semidefiniteness of $-M$. -/
@[expose]
def IsLoewnerNegSemidef {ι : Type*} (M : Matrix ι ι ℝ) : Prop := (-M).PosSemidef

@[grind =]
theorem isLoewnerNegSemidef_iff {ι : Type*} {M : Matrix ι ι ℝ} :
    IsLoewnerNegSemidef M ↔ (-M).PosSemidef := by rfl

@[simp]
theorem isLoewnerNegSemidef_zero {ι : Type*} : IsLoewnerNegSemidef (0 : Matrix ι ι ℝ) := by
  simpa [IsLoewnerNegSemidef] using Matrix.PosSemidef.zero

/-- Symmetric $4 \times 4$ block bilinear matrix on `((n ⊕ g) ⊕ q) ⊕ n` governing one-step
quadratic Lyapunov dissipation with S-procedure multiplier `ε`, decay rate `α`, and disturbance
gain `μ₀`, under the change of variables $Y = P L$. -/
noncomputable def observerBmiMatrix1 {n g p q : Type*}
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq g] [DecidableEq q]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bw : Matrix n q ℝ)
    (Ctilde : Matrix p n ℝ) (Dw : Matrix p q ℝ) (γl : ℝ)
    (P : Matrix n n ℝ) (Y : Matrix n p ℝ) (ε α μ₀ : ℝ) :
    Matrix (((n ⊕ g) ⊕ q) ⊕ n) (((n ⊕ g) ⊕ q) ⊕ n) ℝ :=
  let Ψ : Matrix n ((n ⊕ g) ⊕ q) ℝ :=
    Matrix.fromCols (Matrix.fromCols (P * A - Y * Ctilde) (P * G)) (P * Bw - Y * Dw)
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.fromBlocks ((α - 1) • P + (ε * γl ^ 2) • (1 : Matrix n n ℝ)) 0
        0 (-ε • (1 : Matrix g g ℝ)))
      0 0 (-(α * μ₀) • (1 : Matrix q q ℝ)))
    Ψᵀ Ψ (-P)

theorem observerBmiMatrix1_def {n g p q : Type*}
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq g] [DecidableEq q]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bw : Matrix n q ℝ)
    (Ctilde : Matrix p n ℝ) (Dw : Matrix p q ℝ) (γl : ℝ)
    (P : Matrix n n ℝ) (Y : Matrix n p ℝ) (ε α μ₀ : ℝ) :
    observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀ =
      let Ψ : Matrix n ((n ⊕ g) ⊕ q) ℝ :=
        Matrix.fromCols (Matrix.fromCols (P * A - Y * Ctilde) (P * G)) (P * Bw - Y * Dw)
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.fromBlocks ((α - 1) • P + (ε * γl ^ 2) • (1 : Matrix n n ℝ)) 0
            0 (-ε • (1 : Matrix g g ℝ)))
          0 0 (-(α * μ₀) • (1 : Matrix q q ℝ)))
        Ψᵀ Ψ (-P) := by rfl

/-- Symmetric $3 \times 3$ block linear matrix on `(n ⊕ q) ⊕ z` governing domination of the
squared performance output $\|Z e\|_2^2$ by $\mu_1 e^\top P e + \mu_2 \|w\|_2^2$. -/
noncomputable def observerBmiMatrix2 (q : Type*) {n z : Type*} [DecidableEq q] [DecidableEq z]
    (Z : Matrix z n ℝ) (P : Matrix n n ℝ) (μ₁ μ₂ : ℝ) :
    Matrix ((n ⊕ q) ⊕ z) ((n ⊕ q) ⊕ z) ℝ :=
  let Z0 : Matrix z (n ⊕ q) ℝ := Matrix.fromCols Z 0
  Matrix.fromBlocks (Matrix.fromBlocks (-P) 0 0 (-μ₂ • (1 : Matrix q q ℝ))) Z0ᵀ Z0
    (-μ₁ • (1 : Matrix z z ℝ))

theorem observerBmiMatrix2_def (q : Type*) {n z : Type*} [DecidableEq q] [DecidableEq z]
    (Z : Matrix z n ℝ) (P : Matrix n n ℝ) (μ₁ μ₂ : ℝ) :
    observerBmiMatrix2 q Z P μ₁ μ₂ =
      let Z0 : Matrix z (n ⊕ q) ℝ := Matrix.fromCols Z 0
      Matrix.fromBlocks (Matrix.fromBlocks (-P) 0 0 (-μ₂ • (1 : Matrix q q ℝ))) Z0ᵀ Z0
        (-μ₁ • (1 : Matrix z z ℝ)) := by rfl

/-- On any nonempty state index type `n`, feasibility of `observerBmiMatrix1 ≼ 0` with `P.PosDef`
and `0 ≤ ε` automatically forces `α ≤ 1` from nonpositivity of the `(1, 1)` diagonal entries. -/
theorem alpha_le_one_of_observerBmiMatrix1 {n g p q : Type*}
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq g] [DecidableEq q] [Nonempty n]
    {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bw : Matrix n q ℝ}
    {Ctilde : Matrix p n ℝ} {Dw : Matrix p q ℝ} {γl : ℝ}
    {P : Matrix n n ℝ} {Y : Matrix n p ℝ} {ε α μ₀ : ℝ} (hP : P.PosDef) (hε : 0 ≤ ε)
    (hbmi : IsLoewnerNegSemidef (observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀)) :
    α ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hdiag := hbmi.diag_nonneg (i := Sum.inl (Sum.inl (Sum.inl i₀)))
  simp only [observerBmiMatrix1, Matrix.neg_apply, fromBlocks_apply₁₁, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
  nlinarith [hP.diag_pos (i := i₀), mul_nonneg hε (sq_nonneg γl)]

private lemma euclidean_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

/-- Schur-complement and S-procedure implication for `observerBmiMatrix1`:
when `P.PosDef`, `0 ≤ ε`, `observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀ ≼ 0`, and
`‖Δf‖ ≤ γl * ‖e‖`, the next-step estimation error under observer gain $L = P^{-1} Y$ satisfies
$V(e^+) - (1 - \alpha) V(e) - \alpha \mu_0 \|w\|_2^2 \le 0$. -/
theorem lyapunov_dissipation_of_observerBmiMatrix1 {n g p q : Type*}
    [Fintype n] [Fintype g] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq g] [DecidableEq q]
    {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bw : Matrix n q ℝ}
    {Ctilde : Matrix p n ℝ} {Dw : Matrix p q ℝ} {γl : ℝ}
    {P : Matrix n n ℝ} {Y : Matrix n p ℝ} {ε α μ₀ : ℝ}
    {e eNext : EuclideanSpace ℝ n} {Δf : EuclideanSpace ℝ g} {w : EuclideanSpace ℝ q}
    (hP : P.PosDef) (hε : 0 ≤ ε)
    (hbmi : IsLoewnerNegSemidef (observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀))
    (hLip : ‖Δf‖ ≤ γl * ‖e‖)
    (heNext : eNext.ofLp = (A - (P⁻¹ * Y) * Ctilde) *ᵥ e.ofLp + G *ᵥ Δf.ofLp +
      (Bw - (P⁻¹ * Y) * Dw) *ᵥ w.ofLp) :
    quadraticLyapunov P eNext - (1 - α) * quadraticLyapunov P e - α * μ₀ * ‖w‖ ^ 2 ≤ 0 := by
  let _ : Invertible P := hP.isUnit.invertible
  have hdet : IsUnit P.det := isUnit_iff_isUnit_det _ |>.mp hP.isUnit
  set Ψ : Matrix n ((n ⊕ g) ⊕ q) ℝ :=
    Matrix.fromCols (Matrix.fromCols (P * A - Y * Ctilde) (P * G)) (P * Bw - Y * Dw)
  set Ω : Matrix ((n ⊕ g) ⊕ q) ((n ⊕ g) ⊕ q) ℝ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks ((α - 1) • P + (ε * γl ^ 2) • (1 : Matrix n n ℝ)) 0
        0 (-ε • (1 : Matrix g g ℝ)))
      0 0 (-(α * μ₀) • (1 : Matrix q q ℝ))
  have hB : (-(Ψᵀ))ᴴ = -Ψ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_transpose]
  have hneg : -observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀ =
      Matrix.fromBlocks (-Ω) (-(Ψᵀ)) (-(Ψᵀ))ᴴ P := by
    rw [hB]
    change -(Matrix.fromBlocks Ω Ψᵀ Ψ (-P)) = _
    rw [Matrix.fromBlocks_neg, neg_neg]
  have hschur : (-Ω - (-(Ψᵀ)) * P⁻¹ * (-(Ψᵀ))ᴴ).PosSemidef :=
    (hP.fromBlocks₂₂ (-Ω) (-(Ψᵀ))).mp (hneg ▸ hbmi)
  have hschur' : (-Ω - Ψᵀ * P⁻¹ * Ψ).PosSemidef := by
    rw [hB, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at hschur; exact hschur
  let ξ : (n ⊕ g) ⊕ q → ℝ := Sum.elim (Sum.elim e.ofLp Δf.ofLp) w.ofLp
  have hquad := hschur'.dotProduct_mulVec_nonneg ξ
  simp only [star_trivial] at hquad
  have hΨξ : Ψ *ᵥ ξ = P *ᵥ eNext.ofLp := by
    simp only [Ψ, ξ, fromCols_mulVec_sumElim, heNext, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.one_mul]
  have hterm2 : ξ ⬝ᵥ ((Ψᵀ * P⁻¹ * Ψ) *ᵥ ξ) = quadraticLyapunov P eNext := by
    rw [quadraticLyapunov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hΨξ, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hΨξ, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec, dotProduct_comm]
  have hterm1 : ξ ⬝ᵥ ((-Ω) *ᵥ ξ) = (1 - α) * quadraticLyapunov P e - ε * γl ^ 2 * ‖e‖ ^ 2 +
      ε * ‖Δf‖ ^ 2 + α * μ₀ * ‖w‖ ^ 2 := by
    rw [quadraticLyapunov_def]
    simp only [Ω, ξ, fromBlocks_neg, fromBlocks_mulVec, neg_zero, Matrix.zero_mulVec, add_zero,
      zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_block, Matrix.neg_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct_add,
      dotProduct_smul, smul_eq_mul, euclidean_norm_sq_eq_dotProduct]
    ring
  rw [Matrix.sub_mulVec, dotProduct_sub, hterm1, hterm2] at hquad
  have hLip_sq : ‖Δf‖ ^ 2 ≤ γl ^ 2 * ‖e‖ ^ 2 := by
    have h0 : 0 ≤ ‖Δf‖ := norm_nonneg Δf
    linarith [(sq_le_sq₀ h0 (h0.trans hLip)).mpr hLip, mul_pow γl ‖e‖ 2]
  linarith [mul_nonpos_of_nonneg_of_nonpos hε (sub_nonpos.mpr hLip_sq)]

/-- Exact domination of the squared performance output `‖WithLp.toLp 2 (Z *ᵥ e.ofLp)‖ ^ 2` by
`μ₁ * quadraticLyapunov P e` from `observerBmiMatrix2 q Z P μ₁ μ₂ ≼ 0` for all `0 ≤ μ₁`
(covering both `μ₁ > 0` and the boundary case `μ₁ = 0`). -/
theorem perf_sq_le_of_observerBmiMatrix2 {n q z : Type*}
    [Fintype n] [Fintype z] [DecidableEq q] [DecidableEq z]
    {Z : Matrix z n ℝ} {P : Matrix n n ℝ} {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁)
    (hbmi : IsLoewnerNegSemidef (observerBmiMatrix2 q Z P μ₁ μ₂)) (e : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (Z *ᵥ e.ofLp)‖ ^ 2 ≤ μ₁ * quadraticLyapunov P e := by
  let emb : n ⊕ z → (n ⊕ q) ⊕ z := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hsub : ((-observerBmiMatrix2 q Z P μ₁ μ₂).submatrix emb emb).PosSemidef :=
    hbmi.submatrix emb
  have hsub_eq : (-observerBmiMatrix2 q Z P μ₁ μ₂).submatrix emb emb =
      Matrix.fromBlocks P (-Zᵀ) (-Z) (μ₁ • (1 : Matrix z z ℝ)) := by
    ext (i | i) (j | j) <;> simp [observerBmiMatrix2, emb]
  rw [hsub_eq] at hsub
  set Q := quadraticLyapunov P e
  set v : z → ℝ := Z *ᵥ e.ofLp
  set S := ‖WithLp.toLp 2 v‖ ^ 2
  have hS_eq : v ⬝ᵥ v = S := (euclidean_norm_sq_eq_dotProduct (WithLp.toLp 2 v)).symm
  have heZ : e.ofLp ⬝ᵥ (Zᵀ *ᵥ v) = S := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hS_eq]
  have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * Q - 2 * t * S + μ₁ * S := by
    intro t
    have hq := hsub.dotProduct_mulVec_nonneg (Sum.elim (t • e.ofLp) v)
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      dotProduct_block, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.one_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, heZ, hS_eq] at hq
    have hQ : e.ofLp ⬝ᵥ (P *ᵥ e.ofLp) = Q := (quadraticLyapunov_def P e).symm
    have hvZ : v ⬝ᵥ (Z *ᵥ e.ofLp) = S := hS_eq
    rw [hQ, hvZ] at hq
    linarith [show t * (t * Q) = t ^ 2 * Q by ring]
  have hQ_nonneg : 0 ≤ Q := by
    have hq0 := hsub.dotProduct_mulVec_nonneg (Sum.elim e.ofLp 0)
    simpa [star_trivial, fromBlocks_mulVec, dotProduct_block, Q, quadraticLyapunov_def] using hq0
  have hS_nonneg : 0 ≤ S := sq_nonneg _
  rcases eq_or_lt_of_le hμ₁ with rfl | hμ₁_pos
  · have ht := hpoly (S / (Q + 1))
    have hQ1_pos : 0 < Q + 1 := by linarith
    have hmul := mul_nonneg ht (sq_nonneg (Q + 1))
    have hident : (S / (Q + 1)) ^ 2 * Q * (Q + 1) ^ 2 - 2 * (S / (Q + 1)) * S * (Q + 1) ^ 2 =
        -S ^ 2 * (Q + 2) := by field_simp [hQ1_pos.ne']; ring
    have hS0 : S = 0 := by nlinarith
    simp [hS0]
  · nlinarith [hpoly μ₁]

/-- Full output-domination inequality `‖WithLp.toLp 2 (Z *ᵥ e.ofLp)‖ ^ 2 ≤ μ₁ * V(e) + μ₂ * ‖w‖ ^ 2`
from `observerBmiMatrix2 q Z P μ₁ μ₂ ≼ 0` for all `0 ≤ μ₁` and `0 ≤ μ₂`. -/
theorem perf_bound_of_observerBmiMatrix2 {n q z : Type*}
    [Fintype n] [Fintype q] [Fintype z] [DecidableEq q] [DecidableEq z]
    {Z : Matrix z n ℝ} {P : Matrix n n ℝ} {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hbmi : IsLoewnerNegSemidef (observerBmiMatrix2 q Z P μ₁ μ₂))
    (e : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ q) :
    ‖WithLp.toLp 2 (Z *ᵥ e.ofLp)‖ ^ 2 ≤ μ₁ * quadraticLyapunov P e + μ₂ * ‖w‖ ^ 2 := by
  linarith [perf_sq_le_of_observerBmiMatrix2 hμ₁ hbmi e, mul_nonneg hμ₂ (sq_nonneg ‖w‖)]

/-- Robust $\mathcal{L}_{\infty}$ Luenberger observer synthesis via bilinear matrix inequalities:
if `f` is uniformly state-Lipschitz on `Xset × Uset` with constant `γl`, `w` is a bounded
disturbance, `P` is positive definite, `0 ≤ ε, μ₀, μ₁, μ₂`, `0 < α`, and both block matrix
inequalities `observerBmiMatrix1 ≼ 0` and `observerBmiMatrix2 ≼ 0` hold, then for every plant and
observer trajectory pair remaining in `Xset` under inputs in `Uset` with observer gain
$L = P^{-1} Y$, the estimation error dynamics satisfy the $\mathcal{L}_{\infty}$ performance bound
with level $\mu = \sqrt{\mu_0 \mu_1 + \mu_2}$. -/
theorem lInfty_observer_of_bmi {n m g p q z : Type*}
    [Fintype n] [Fintype m] [Fintype g] [Fintype p] [Fintype q] [Fintype z]
    [DecidableEq n] [DecidableEq g] [DecidableEq q] [DecidableEq z]
    {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bu : Matrix n m ℝ} {Bw : Matrix n q ℝ}
    {Ctilde : Matrix p n ℝ} {Dw : Matrix p q ℝ} {Z : Matrix z n ℝ}
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} {γl : ℝ}
    {P : Matrix n n ℝ} {Y : Matrix n p ℝ} {ε α μ₀ μ₁ μ₂ : ℝ}
    {x₀ xHat₀ : EuclideanSpace ℝ n} {u : ℕ → EuclideanSpace ℝ m} {w : ℕ → EuclideanSpace ℝ q}
    (hf : IsUniformStateLipschitzOn f Xset Uset γl) (hw : IsBoundedDisturbance w)
    (hP : P.PosDef) (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hα : 0 < α)
    (hbmi1 : IsLoewnerNegSemidef (observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀))
    (hbmi2 : IsLoewnerNegSemidef (observerBmiMatrix2 q Z P μ₁ μ₂))
    (hx : ∀ k, disturbedPlantRollout A G Bu Bw f x₀ u w k ∈ Xset)
    (hxHat : ∀ k, discreteLuenbergerRollout A G Bu Ctilde (P⁻¹ * Y) f xHat₀ u
      (fun j ↦ disturbedPlantOutput Ctilde Dw
        (disturbedPlantRollout A G Bu Bw f x₀ u w j) (w j)) k ∈ Xset)
    (hu : ∀ k, u k ∈ Uset) :
    let x := disturbedPlantRollout A G Bu Bw f x₀ u w
    let y := fun k ↦ disturbedPlantOutput Ctilde Dw (x k) (w k)
    let xHat := discreteLuenbergerRollout A G Bu Ctilde (P⁻¹ * Y) f xHat₀ u y
    let e := observerEstError x xHat
    IsDiscreteLInftyPerfBound e (observerPerfOutput Z e) w (Real.sqrt (μ₀ * μ₁ + μ₂)) := by
  intro x y xHat e
  by_cases hn : Nonempty n
  · have hα_le : α ≤ 1 := alpha_le_one_of_observerBmiMatrix1 hP hε hbmi1
    have hdiss : ∀ k, quadraticLyapunov P (e (k + 1)) - (1 - α) * quadraticLyapunov P (e k) -
        α * μ₀ * ‖w k‖ ^ 2 ≤ 0 := fun k ↦ by
      have hLip : ‖f (x k) (u k) - f (xHat k) (u k)‖ ≤ γl * ‖e k‖ := by
        dsimp only [e]; rw [observerEstError_def]; exact hf.norm_sub_le (hx k) (hxHat k) (hu k)
      exact lyapunov_dissipation_of_observerBmiMatrix1 hP hε hbmi1 hLip
        (observerEstError_rollout_succ A G Bu Bw Ctilde Dw (P⁻¹ * Y) f x₀ xHat₀ u w k)
    have hperf : ∀ k,
        ‖observerPerfOutput Z e k‖ ^ 2 ≤ μ₁ * quadraticLyapunov P (e k) + μ₂ * ‖w k‖ ^ 2 :=
      fun k ↦ by
        rw [observerPerfOutput_def]
        exact perf_bound_of_observerBmiMatrix2 hμ₁ hμ₂ hbmi2 (e k) (w k)
    exact (lInfty_bound_of_lyapunov_dissipation hP hα hα_le hμ₀ hμ₁ hμ₂ hw hdiss hperf).2.2.1
  · have hn' : IsEmpty n := not_nonempty_iff.mp hn
    have hz0 : ∀ k, observerPerfOutput Z e k = 0 := fun k ↦ by
      have he0 : (e k).ofLp = 0 := funext fun i ↦ hn'.elim i
      rw [observerPerfOutput_def]
      ext j; simp [he0]
    have hμW : 0 ≤ Real.sqrt (μ₀ * μ₁ + μ₂) * lInftyDisturbanceNorm w :=
      mul_nonneg (Real.sqrt_nonneg _) (lInftyDisturbanceNorm_nonneg w)
    rw [isDiscreteLInftyPerfBound_iff]
    refine ⟨fun _ k ↦ by simp [hz0 k, hμW], fun ε' hε' ↦ ⟨0, fun k _ ↦ ?_⟩⟩
    rw [hz0 k, norm_zero]; linarith

/-- Global-Lipschitz specialization of `lInfty_observer_of_bmi` for nonlinearities satisfying
`IsUniformStateLipschitz f γl` across all states and inputs. -/
theorem lInfty_observer_of_bmi_global {n m g p q z : Type*}
    [Fintype n] [Fintype m] [Fintype g] [Fintype p] [Fintype q] [Fintype z]
    [DecidableEq n] [DecidableEq g] [DecidableEq q] [DecidableEq z]
    {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bu : Matrix n m ℝ} {Bw : Matrix n q ℝ}
    {Ctilde : Matrix p n ℝ} {Dw : Matrix p q ℝ} {Z : Matrix z n ℝ}
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g} {γl : ℝ}
    {P : Matrix n n ℝ} {Y : Matrix n p ℝ} {ε α μ₀ μ₁ μ₂ : ℝ}
    {x₀ xHat₀ : EuclideanSpace ℝ n} {u : ℕ → EuclideanSpace ℝ m} {w : ℕ → EuclideanSpace ℝ q}
    (hf : IsUniformStateLipschitz f γl) (hw : IsBoundedDisturbance w)
    (hP : P.PosDef) (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hα : 0 < α)
    (hbmi1 : IsLoewnerNegSemidef (observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀))
    (hbmi2 : IsLoewnerNegSemidef (observerBmiMatrix2 q Z P μ₁ μ₂)) :
    let x := disturbedPlantRollout A G Bu Bw f x₀ u w
    let y := fun k ↦ disturbedPlantOutput Ctilde Dw (x k) (w k)
    let xHat := discreteLuenbergerRollout A G Bu Ctilde (P⁻¹ * Y) f xHat₀ u y
    let e := observerEstError x xHat
    IsDiscreteLInftyPerfBound e (observerPerfOutput Z e) w (Real.sqrt (μ₀ * μ₁ + μ₂)) :=
  lInfty_observer_of_bmi hf.isUniformStateLipschitzOn hw hP hε hμ₀ hμ₁ hμ₂ hα hbmi1 hbmi2
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)

/-- Disturbance-free (`w = 0`) exponential convergence of the Luenberger observer synthesized from
`observerBmiMatrix1 ≼ 0` with gain $L = P^{-1} Y$: the state estimation error satisfies a geometric
Euclidean norm bound with factor $\sqrt{1 - \alpha}$ and converges to $0$ as $k \to \infty$. -/
theorem lInfty_observer_tendsto_zero_of_bmi {n m g p q : Type*}
    [Fintype n] [Fintype m] [Fintype g] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq g] [DecidableEq q]
    {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bu : Matrix n m ℝ} {Bw : Matrix n q ℝ}
    {Ctilde : Matrix p n ℝ} {Dw : Matrix p q ℝ}
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} {γl : ℝ}
    {P : Matrix n n ℝ} {Y : Matrix n p ℝ} {ε α μ₀ : ℝ}
    {x₀ xHat₀ : EuclideanSpace ℝ n} {u : ℕ → EuclideanSpace ℝ m}
    (hf : IsUniformStateLipschitzOn f Xset Uset γl)
    (hP : P.PosDef) (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ₀) (hα : 0 < α)
    (hbmi1 : IsLoewnerNegSemidef (observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀))
    (hx : ∀ k, disturbedPlantRollout A G Bu Bw f x₀ u 0 k ∈ Xset)
    (hxHat : ∀ k, discreteLuenbergerRollout A G Bu Ctilde (P⁻¹ * Y) f xHat₀ u
      (fun j ↦ disturbedPlantOutput Ctilde Dw
        (disturbedPlantRollout A G Bu Bw f x₀ u 0 j) 0) k ∈ Xset)
    (hu : ∀ k, u k ∈ Uset) :
    let x := disturbedPlantRollout A G Bu Bw f x₀ u 0
    let y := fun k ↦ disturbedPlantOutput Ctilde Dw (x k) 0
    let xHat := discreteLuenbergerRollout A G Bu Ctilde (P⁻¹ * Y) f xHat₀ u y
    let e := observerEstError x xHat
    (∃ C ≥ 0, ∀ k, ‖e k‖ ≤ C * (Real.sqrt (1 - α)) ^ k) ∧ Tendsto e atTop (nhds 0) := by
  intro x y xHat e
  by_cases hn : Nonempty n
  · have hα_le : α ≤ 1 := alpha_le_one_of_observerBmiMatrix1 hP hε hbmi1
    have hdiss : ∀ k, quadraticLyapunov P (e (k + 1)) - (1 - α) * quadraticLyapunov P (e k) -
        α * μ₀ * ‖(0 : ℕ → EuclideanSpace ℝ q) k‖ ^ 2 ≤ 0 := fun k ↦ by
      have hLip : ‖f (x k) (u k) - f (xHat k) (u k)‖ ≤ γl * ‖e k‖ := by
        dsimp only [e]; rw [observerEstError_def]; exact hf.norm_sub_le (hx k) (hxHat k) (hu k)
      exact lyapunov_dissipation_of_observerBmiMatrix1 hP hε hbmi1 hLip
        (observerEstError_rollout_succ A G Bu Bw Ctilde Dw (P⁻¹ * Y) f x₀ xHat₀ u 0 k)
    have hV := quadraticLyapunov_le_of_dissipation hα hα_le hμ₀ isBoundedDisturbance_zero hdiss
    have hV0 : ∀ k, quadraticLyapunov P (e k) ≤ (1 - α) ^ k * quadraticLyapunov P (e 0) := by
      intro k; have hVk := hV k; rw [lInftyDisturbanceNorm_zero] at hVk; linarith
    have hperf0 : ∀ k, ‖(0 : ℕ → EuclideanSpace ℝ Unit) k‖ ^ 2 ≤
        (0 : ℝ) * quadraticLyapunov P (e k) + (0 : ℝ) * ‖(0 : ℕ → EuclideanSpace ℝ q) k‖ ^ 2 :=
      fun _ ↦ by simp
    have htend := (lInfty_bound_of_lyapunov_dissipation hP hα hα_le hμ₀ le_rfl le_rfl
      isBoundedDisturbance_zero hdiss hperf0).2.2.2 rfl
    exact ⟨norm_error_le_geom_of_zero_disturbance hP hα_le hV0, htend⟩
  · have hn' : IsEmpty n := not_nonempty_iff.mp hn
    have he_zero : e = 0 := by
      ext k i
      exact hn'.elim i
    exact ⟨⟨0, le_rfl, fun k ↦ by simp [he_zero]⟩, he_zero ▸ tendsto_const_nhds⟩

/-- Global-Lipschitz specialization of `lInfty_observer_tendsto_zero_of_bmi`: when `f` satisfies
`IsUniformStateLipschitz f γl` across all states and inputs and `observerBmiMatrix1 ≼ 0` holds
with `P.PosDef`, `0 ≤ ε, μ₀`, and `0 < α`, the disturbance-free (`w = 0`) Luenberger observer
with gain $L = P^{-1} Y$ satisfies a geometric Euclidean error bound with factor $\sqrt{1 - \alpha}$
and converges to $0$ as $k \to \infty$ from arbitrary initial conditions. -/
theorem lInfty_observer_tendsto_zero_of_bmi_global {n m g p q : Type*}
    [Fintype n] [Fintype m] [Fintype g] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq g] [DecidableEq q]
    {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bu : Matrix n m ℝ} {Bw : Matrix n q ℝ}
    {Ctilde : Matrix p n ℝ} {Dw : Matrix p q ℝ}
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g} {γl : ℝ}
    {P : Matrix n n ℝ} {Y : Matrix n p ℝ} {ε α μ₀ : ℝ}
    {x₀ xHat₀ : EuclideanSpace ℝ n} {u : ℕ → EuclideanSpace ℝ m}
    (hf : IsUniformStateLipschitz f γl)
    (hP : P.PosDef) (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ₀) (hα : 0 < α)
    (hbmi1 : IsLoewnerNegSemidef (observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀)) :
    let x := disturbedPlantRollout A G Bu Bw f x₀ u 0
    let y := fun k ↦ disturbedPlantOutput Ctilde Dw (x k) 0
    let xHat := discreteLuenbergerRollout A G Bu Ctilde (P⁻¹ * Y) f xHat₀ u y
    let e := observerEstError x xHat
    (∃ C ≥ 0, ∀ k, ‖e k‖ ≤ C * (Real.sqrt (1 - α)) ^ k) ∧ Tendsto e atTop (nhds 0) :=
  lInfty_observer_tendsto_zero_of_bmi hf.isUniformStateLipschitzOn hP hε hμ₀ hα hbmi1
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)

/-! ### Semidefinite-programming convexification for fixed bilinear scalars -/

private lemma isLoewnerNegSemidef_combo {ι : Type*} {M₁ M₂ : Matrix ι ι ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : IsLoewnerNegSemidef M₁) (h₂ : IsLoewnerNegSemidef M₂) :
    IsLoewnerNegSemidef (a • M₁ + b • M₂) := by
  have hneg : -(a • M₁ + b • M₂) = a • (-M₁) + b • (-M₂) := by ext i j; simp; ring
  rw [isLoewnerNegSemidef_iff, hneg]
  exact (h₁.smul ha).add (h₂.smul hb)

private lemma observerBmiMatrix1_linear_fixed_alpha {n g p q : Type*}
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq g] [DecidableEq q]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bw : Matrix n q ℝ)
    (Ctilde : Matrix p n ℝ) (Dw : Matrix p q ℝ) (γl α a b : ℝ)
    (P₁ P₂ : Matrix n n ℝ) (Y₁ Y₂ : Matrix n p ℝ) (ε₁ ε₂ μ₀₁ μ₀₂ : ℝ) :
    observerBmiMatrix1 A G Bw Ctilde Dw γl
        (a • P₁ + b • P₂) (a • Y₁ + b • Y₂) (a * ε₁ + b * ε₂) α (a * μ₀₁ + b * μ₀₂) =
      a • observerBmiMatrix1 A G Bw Ctilde Dw γl P₁ Y₁ ε₁ α μ₀₁ +
        b • observerBmiMatrix1 A G Bw Ctilde Dw γl P₂ Y₂ ε₂ α μ₀₂ := by
  ext (((i | i) | i) | i) (((j | j) | j) | j) <;>
    simp [observerBmiMatrix1, Matrix.add_mul, Matrix.smul_mul] <;> ring

private lemma observerBmiMatrix2_affine_combo (q : Type*) {n z : Type*}
    [DecidableEq q] [DecidableEq z]
    (Z : Matrix z n ℝ) (P₁ P₂ : Matrix n n ℝ) (μ₁₁ μ₁₂ μ₂₁ μ₂₂ a b : ℝ) (hab : a + b = 1) :
    observerBmiMatrix2 q Z (a • P₁ + b • P₂) (a * μ₁₁ + b * μ₁₂) (a * μ₂₁ + b * μ₂₂) =
      a • observerBmiMatrix2 q Z P₁ μ₁₁ μ₂₁ + b • observerBmiMatrix2 q Z P₂ μ₁₂ μ₂₂ := by
  ext ((i | i) | i) ((j | j) | j) <;> simp [observerBmiMatrix2]
  · ring
  · linear_combination -Z j i * hab
  · ring
  · linear_combination -Z i j * hab
  · ring

/-- Convexity of the SDP decision set of `(P, Y, ε, μ₀, μ₂)` for fixed `α` and `μ₁`:
fixing `(α, μ₁)` eliminates all bilinear products `(α - 1) • P`, `α * μ₀`, and `μ₀ * μ₁`, turning
the observer synthesis constraints into a convex semidefinite program. -/
theorem convex_observerSdpSet_fixed_alpha_mu1 {n g p q z : Type*}
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq g] [DecidableEq q] [DecidableEq z]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bw : Matrix n q ℝ)
    (Ctilde : Matrix p n ℝ) (Dw : Matrix p q ℝ) (Z : Matrix z n ℝ) (γl α μ₁ : ℝ) :
    Convex ℝ
      {v : Matrix n n ℝ × Matrix n p ℝ × ℝ × ℝ × ℝ |
        v.1.PosSemidef ∧ 0 ≤ v.2.2.1 ∧ 0 ≤ v.2.2.2.1 ∧ 0 ≤ v.2.2.2.2 ∧
          IsLoewnerNegSemidef
            (observerBmiMatrix1 A G Bw Ctilde Dw γl v.1 v.2.1 v.2.2.1 α v.2.2.2.1) ∧
          IsLoewnerNegSemidef (observerBmiMatrix2 q Z v.1 μ₁ v.2.2.2.2)} := by
  rintro ⟨P₁, Y₁, ε₁, μ₀₁, μ₂₁⟩ h₁ ⟨P₂, Y₂, ε₂, μ₀₂, μ₂₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at h₁ h₂ ⊢
  rcases h₁ with ⟨hP₁, hε₁, hμ₀₁, hμ₂₁, hbmi1₁, hbmi2₁⟩
  rcases h₂ with ⟨hP₂, hε₂, hμ₀₂, hμ₂₂, hbmi1₂, hbmi2₂⟩
  refine ⟨(hP₁.smul ha).add (hP₂.smul hb), by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [observerBmiMatrix1_linear_fixed_alpha]
    exact isLoewnerNegSemidef_combo ha hb hbmi1₁ hbmi1₂
  · have hmat : observerBmiMatrix2 q Z (a • P₁ + b • P₂) μ₁ (a * μ₂₁ + b * μ₂₂) =
        a • observerBmiMatrix2 q Z P₁ μ₁ μ₂₁ + b • observerBmiMatrix2 q Z P₂ μ₁ μ₂₂ := by
      have hμ₁_eq : μ₁ = a * μ₁ + b * μ₁ := by linear_combination -μ₁ * hab
      nth_rw 1 [hμ₁_eq]
      exact observerBmiMatrix2_affine_combo q Z P₁ P₂ μ₁ μ₁ μ₂₁ μ₂₂ a b hab
    rw [hmat]
    exact isLoewnerNegSemidef_combo ha hb hbmi2₁ hbmi2₂

/-- Companion SDP convexification when `(α, μ₀)` are fixed instead of `(α, μ₁)`:
the feasible set of `(P, Y, ε, μ₁, μ₂)` is likewise `Convex ℝ`. -/
theorem convex_observerSdpSet_fixed_alpha_mu0 {n g p q z : Type*}
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq g] [DecidableEq q] [DecidableEq z]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bw : Matrix n q ℝ)
    (Ctilde : Matrix p n ℝ) (Dw : Matrix p q ℝ) (Z : Matrix z n ℝ) (γl α μ₀ : ℝ) :
    Convex ℝ
      {v : Matrix n n ℝ × Matrix n p ℝ × ℝ × ℝ × ℝ |
        v.1.PosSemidef ∧ 0 ≤ v.2.2.1 ∧ 0 ≤ v.2.2.2.1 ∧ 0 ≤ v.2.2.2.2 ∧
          IsLoewnerNegSemidef (observerBmiMatrix1 A G Bw Ctilde Dw γl v.1 v.2.1 v.2.2.1 α μ₀) ∧
          IsLoewnerNegSemidef (observerBmiMatrix2 q Z v.1 v.2.2.2.1 v.2.2.2.2)} := by
  rintro ⟨P₁, Y₁, ε₁, μ₁₁, μ₂₁⟩ h₁ ⟨P₂, Y₂, ε₂, μ₁₂, μ₂₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at h₁ h₂ ⊢
  rcases h₁ with ⟨hP₁, hε₁, hμ₁₁, hμ₂₁, hbmi1₁, hbmi2₁⟩
  rcases h₂ with ⟨hP₂, hε₂, hμ₁₂, hμ₂₂, hbmi1₂, hbmi2₂⟩
  refine ⟨(hP₁.smul ha).add (hP₂.smul hb), by positivity, by positivity, by positivity, ?_, ?_⟩
  · have hmat : observerBmiMatrix1 A G Bw Ctilde Dw γl
        (a • P₁ + b • P₂) (a • Y₁ + b • Y₂) (a * ε₁ + b * ε₂) α μ₀ =
        a • observerBmiMatrix1 A G Bw Ctilde Dw γl P₁ Y₁ ε₁ α μ₀ +
          b • observerBmiMatrix1 A G Bw Ctilde Dw γl P₂ Y₂ ε₂ α μ₀ := by
      have hμ₀_eq : μ₀ = a * μ₀ + b * μ₀ := by linear_combination -μ₀ * hab
      nth_rw 1 [hμ₀_eq]
      exact observerBmiMatrix1_linear_fixed_alpha A G Bw Ctilde Dw γl α a b P₁ P₂ Y₁ Y₂
        ε₁ ε₂ μ₀ μ₀
    rw [hmat]
    exact isLoewnerNegSemidef_combo ha hb hbmi1₁ hbmi1₂
  · rw [observerBmiMatrix2_affine_combo q Z P₁ P₂ μ₁₁ μ₁₂ μ₂₁ μ₂₂ a b hab]
    exact isLoewnerNegSemidef_combo ha hb hbmi2₁ hbmi2₂

/-- Concrete two-dimensional (`Fin 2`) non-vacuity check verifying that all hypotheses of
`lInfty_observer_of_bmi` (`P.PosDef`, `0 < α`, `0 ≤ ε, μ₀, μ₁, μ₂`, nonzero Lipschitz
nonlinearity, nonzero bounded disturbance, and both matrix inequalities) are jointly satisfiable
on a nontrivial multidimensional system. -/
theorem exists_strict_observerBmi_feasible :
    ∃ (A G Bu Bw Ctilde Dw Z P Y : Matrix (Fin 2) (Fin 2) ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w : ℕ → EuclideanSpace ℝ (Fin 2)) (γl ε α μ₀ μ₁ μ₂ : ℝ),
      A ≠ 0 ∧ G ≠ 0 ∧ Bu ≠ 0 ∧ Bw ≠ 0 ∧ Z ≠ 0 ∧
      0 < γl ∧ 0 < ε ∧ 0 < α ∧ 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
      IsUniformStateLipschitz f γl ∧ IsBoundedDisturbance w ∧ P.PosDef ∧
      IsLoewnerNegSemidef (observerBmiMatrix1 A G Bw Ctilde Dw γl P Y ε α μ₀) ∧
      IsLoewnerNegSemidef (observerBmiMatrix2 (Fin 2) Z P μ₁ μ₂) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let Bu : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Bw : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let Ctilde : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Dw : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ (1 / 2 : ℝ) • x
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨A, G, Bu, Bw, Ctilde, Dw, Z, P, Y, f, w, 1 / 2, 1, 1 / 2, 1, 2, 1,
    ?_, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, Matrix.PosDef.one, ?_, ?_⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [A] at h0
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [G] at h0
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [Bu] at h0
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [Bw] at h0
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [Z] at h0
  · rw [isUniformStateLipschitz_iff]
    refine ⟨by norm_num, fun x xHat _ ↦ ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  · rw [isBoundedDisturbance_iff]
    exact ⟨‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext (((i | i) | i) | i) (((j | j) | j) | j) <;>
        simp [observerBmiMatrix1, A, G, Bw, Ctilde, Dw, P, Y, Matrix.one_apply, eq_comm]
    · intro x
      simp only [star_trivial]
      let e : Fin 2 → ℝ := fun i ↦ x (Sum.inl (Sum.inl (Sum.inl i)))
      let df : Fin 2 → ℝ := fun i ↦ x (Sum.inl (Sum.inl (Sum.inr i)))
      let ww : Fin 2 → ℝ := fun i ↦ x (Sum.inl (Sum.inr i))
      let s : Fin 2 → ℝ := fun i ↦ x (Sum.inr i)
      have hquad : x ⬝ᵥ ((-observerBmiMatrix1 A G Bw Ctilde Dw (1 / 2) P Y 1 (1 / 2) 1) *ᵥ x) =
          ∑ i : Fin 2,
            ((1 / 4 : ℝ) * (e i) ^ 2 + (7 / 8 : ℝ) * (df i) ^ 2 + (3 / 8 : ℝ) * (ww i) ^ 2 +
              (s i - (1 / 4 : ℝ) * df i - (1 / 4 : ℝ) * ww i) ^ 2 +
              (1 / 16 : ℝ) * (df i - ww i) ^ 2) := by
        simp only [observerBmiMatrix1, A, G, Bw, Ctilde, Dw, P, Y, e, df, ww, s,
          Fintype.sum_sum_type, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.neg_apply,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          fromCols_apply_inl, fromCols_apply_inr, transpose_apply, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
          Matrix.zero_apply, smul_eq_mul]
        norm_num
        ring
      rw [hquad]
      exact Finset.sum_nonneg fun i _ ↦ by positivity
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext ((i | i) | i) ((j | j) | j) <;>
        simp [observerBmiMatrix2, Z, P, Matrix.one_apply, eq_comm]
    · intro x
      simp only [star_trivial]
      let e : Fin 2 → ℝ := fun i ↦ x (Sum.inl (Sum.inl i))
      let ww : Fin 2 → ℝ := fun i ↦ x (Sum.inl (Sum.inr i))
      let v : Fin 2 → ℝ := fun i ↦ x (Sum.inr i)
      have hquad : x ⬝ᵥ ((-observerBmiMatrix2 (Fin 2) Z P 2 1) *ᵥ x) =
          ∑ i : Fin 2, ((e i - v i) ^ 2 + (v i) ^ 2 + (ww i) ^ 2) := by
        simp only [observerBmiMatrix2, Z, P, e, ww, v, Fintype.sum_sum_type, Fin.sum_univ_two,
          dotProduct, Matrix.mulVec, Matrix.neg_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr,
          transpose_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
        norm_num
        ring
      rw [hquad]
      exact Finset.sum_nonneg fun i _ ↦ by positivity

end BmiSynthesis

end Papers.arxiv_2110_00912
