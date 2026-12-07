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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Elastic-Net Linear Convergence, Complexity Bounds, and Residual Limit

Formalizes the linear convergence guarantee (Eq. (9) repaired), iteration complexity
$O(\log(1 / \varepsilon))$, and primal–dual residual limit
$\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$ for the elastic-net
nonlinear PDHG algorithm (Eq. (10)).

## Main declarations

- `Papers.arxiv_2111_15426.elasticNetContractRho`,
  `Papers.arxiv_2111_15426.elasticNetSigma`,
  `Papers.arxiv_2111_15426.elasticNetTau`:
  repaired step-size formulas for elastic-net nonlinear PDHG.
- `Papers.arxiv_2111_15426.elasticNet_linear_convergence`,
  `Papers.arxiv_2111_15426.elasticNet_linear_convergence_canonical`:
  repaired Eq. (9) linear convergence theorem
  $\frac{1}{2}\|\theta^* - \theta^{(k)}\|_2^2 \le \rho^k \bigl(\frac{1}{2}\|\theta^* -
  \theta^{(0)}\|_2^2 + \frac{1}{\lambda_2} D_H(s^*, s^{(0)})\bigr)$.
- `Papers.arxiv_2111_15426.elasticNet_complexity_log`,
  `Papers.arxiv_2111_15426.logisticObjective_sub_le_of_norm_sub_le`,
  `Papers.arxiv_2111_15426.elasticNet_objective_complexity_log`,
  `Papers.arxiv_2111_15426.elasticNet_objective_complexity_log_canonical`,
  `Papers.arxiv_2111_15426.elasticNet_tendsto_residual_zero`:
  $O(\log(1/\varepsilon))$ iterate and objective-suboptimality complexity bounds, primal–dual
  iterate convergence $(\theta^{(k)}, s^{(k)}) \to (\theta^*, s^*)$, and convergence criterion
  $\|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 \to 0$.

## Source correspondence

- `1_introduction.tex`, Section 2:
  objective $\varepsilon$-optimality complexity (`1_introduction.tex`, lines 44–47):
  `elasticNet_objective_complexity_log`, `elasticNet_objective_complexity_log_canonical`.
- `2_methodology.tex`, Section 3:
  - Elastic-net parameter formula & Eq. (9):
    `elasticNetContractRho`, `elasticNet_linear_convergence`, `elasticNet_complexity_log`,
    `elasticNet_objective_complexity_log_canonical`.
  - Convergence criterion $\lim_{k \to \infty} \|u^{(k)} - v^{(k)}\|_2 = 0$:
    `elasticNet_tendsto_residual_zero`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2111_15426/Counterexamples.lean`
for the formal counterexamples establishing why the $4/m$ Pinsker factor and $m/4$ step-size
scaling are required.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section ElasticNetConvergence

/-- Helper: Young's inequality bound for inner product cross terms with Pinsker factor:
if $(c_1)^2 \le 4 c_2 c_3$ with $c_2 > 0$, $c_3 \ge 0$, and $u, v \ge 0$, then
$c_1 u v \le c_2 u^2 + c_3 v^2$. -/
lemma young_mul_le_of_sq_le {c1 c2 c3 u v : ℝ} (hc2 : 0 < c2)
    (hcoef : c1 ^ 2 ≤ 4 * c2 * c3) :
    c1 * u * v ≤ c2 * u ^ 2 + c3 * v ^ 2 := by
  have hdisc : 0 ≤ (2 * c2 * u - c1 * v) ^ 2 + (4 * c2 * c3 - c1 ^ 2) * v ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg v))
  have hcalc : 4 * c2 * (c2 * u ^ 2 + c3 * v ^ 2 - c1 * u * v) =
      (2 * c2 * u - c1 * v) ^ 2 + (4 * c2 * c3 - c1 ^ 2) * v ^ 2 := by ring
  have hmul : 0 ≤ 4 * c2 * (c2 * u ^ 2 + c3 * v ^ 2 - c1 * u * v) := by
    rw [hcalc]; exact hdisc
  have hsub := nonneg_of_mul_nonneg_right hmul (by positivity : 0 < 4 * c2)
  linarith

/-- Repaired contraction factor $\rho$ for the elastic-net nonlinear PDHG algorithm using the
sharp effective Lipschitz constant $L_{\mathrm{eff}}^2 = \frac{m}{4} \|A\|_{\mathrm{op}}^2$:
$\rho = 1 - \frac{\lambda_2}{2 L_{\mathrm{eff}}^2}\left(\sqrt{1 + \frac{4 L_{\mathrm{eff}}^2}
{\lambda_2}} - 1\right)$. -/
@[expose] noncomputable def elasticNetContractRho (m : ℕ) (opA lam2 : ℝ) : ℝ :=
  let LeffSq := ((m : ℝ) / 4) * opA ^ 2
  1 - (lam2 / (2 * LeffSq)) * (Real.sqrt (1 + 4 * LeffSq / lam2) - 1)

lemma elasticNetContractRho_def (m : ℕ) (opA lam2 : ℝ) :
    elasticNetContractRho m opA lam2 =
      1 - (lam2 / (2 * (((m : ℝ) / 4) * opA ^ 2))) *
        (Real.sqrt (1 + 4 * (((m : ℝ) / 4) * opA ^ 2) / lam2) - 1) := rfl

/-- Step-size $\sigma = (1 - \rho) / \rho$ (`2_methodology.tex`, line 61). -/
@[expose] noncomputable def elasticNetSigma (ρ : ℝ) : ℝ := (1 - ρ) / ρ

lemma elasticNetSigma_def (ρ : ℝ) : elasticNetSigma ρ = (1 - ρ) / ρ := rfl

/-- Step-size $\tau = (1 - \rho) / (\lambda_2 \rho)$ (`2_methodology.tex`, line 61). -/
@[expose] noncomputable def elasticNetTau (lam2 ρ : ℝ) : ℝ := (1 - ρ) / (lam2 * ρ)

lemma elasticNetTau_def (lam2 ρ : ℝ) : elasticNetTau lam2 ρ = (1 - ρ) / (lam2 * ρ) := rfl

lemma elasticNetContractRho_mem_Ioo {m : ℕ} (hm : 0 < m) {opA lam2 : ℝ}
    (hopA : 0 < opA) (hlam2 : 0 < lam2) :
    elasticNetContractRho m opA lam2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [elasticNetContractRho_def]
  set L : ℝ := ((m : ℝ) / 4) * opA ^ 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL : 0 < L := by positivity
  set r : ℝ := 4 * L / lam2
  have hr : 0 < r := by positivity
  have hsqrt_gt1 : 1 < Real.sqrt (1 + r) := by
    rw [Real.lt_sqrt (by positivity)]
    linarith
  have hsqrt_lt : Real.sqrt (1 + r) < 1 + r / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [sq_pos_of_pos hr]
  have hcoeff : (lam2 / (2 * L)) * (Real.sqrt (1 + r) - 1) < 1 := by
    have h1 : Real.sqrt (1 + r) - 1 < r / 2 := by linarith
    have h2 : (lam2 / (2 * L)) * (r / 2) = 1 := by
      dsimp only [r]
      field_simp [hL.ne', hlam2.ne']
      norm_num
    nlinarith [mul_lt_mul_of_pos_left h1 (div_pos hlam2 (mul_pos zero_lt_two hL))]
  have hpos_term : 0 < (lam2 / (2 * L)) * (Real.sqrt (1 + r) - 1) :=
    mul_pos (div_pos hlam2 (mul_pos zero_lt_two hL)) (sub_pos.mpr hsqrt_gt1)
  exact ⟨by linarith, by linarith⟩

/-- Key quadratic identity satisfied by
$\rho = \mathrm{elasticNetContractRho}(m, \|A\|_{\mathrm{op}}, \lambda_2)$:
$(1 - \rho)^2 L_{\mathrm{eff}}^2 = \lambda_2 \rho$. -/
lemma elasticNetContractRho_eq_quad {m : ℕ} (hm : 0 < m) {opA lam2 : ℝ}
    (hopA : 0 < opA) (hlam2 : 0 < lam2) :
    let ρ := elasticNetContractRho m opA lam2
    let L := ((m : ℝ) / 4) * opA ^ 2
    (1 - ρ) ^ 2 * L = lam2 * ρ := by
  intro ρ L
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL : 0 < L := by positivity
  have h1ρ : 1 - ρ = (lam2 / (2 * L)) * (Real.sqrt (1 + 4 * L / lam2) - 1) := by
    dsimp only [ρ, elasticNetContractRho_def, L]
    ring
  have hsq_eq : (Real.sqrt (1 + 4 * L / lam2) - 1) ^ 2 =
      2 + 4 * L / lam2 - 2 * Real.sqrt (1 + 4 * L / lam2) := by
    have hsqrt_sq : Real.sqrt (1 + 4 * L / lam2) ^ 2 = 1 + 4 * L / lam2 :=
      Real.sq_sqrt (by positivity)
    linarith [show (Real.sqrt (1 + 4 * L / lam2) - 1) ^ 2 =
      Real.sqrt (1 + 4 * L / lam2) ^ 2 - 2 * Real.sqrt (1 + 4 * L / lam2) + 1 by ring]
  have hρ_eq : ρ = 1 - (lam2 / (2 * L)) * (Real.sqrt (1 + 4 * L / lam2) - 1) := rfl
  rw [h1ρ, hρ_eq]
  have h1 : ((lam2 / (2 * L)) * (Real.sqrt (1 + 4 * L / lam2) - 1)) ^ 2 * L =
      (lam2 ^ 2 / (4 * L)) * (2 + 4 * L / lam2 - 2 * Real.sqrt (1 + 4 * L / lam2)) := by
    calc
      ((lam2 / (2 * L)) * (Real.sqrt (1 + 4 * L / lam2) - 1)) ^ 2 * L
          = (lam2 ^ 2 / (4 * L)) * (Real.sqrt (1 + 4 * L / lam2) - 1) ^ 2 := by
            field_simp [hL.ne']; ring
      _ = _ := by rw [hsq_eq]
  rw [h1]
  field_simp [hL.ne', hlam2.ne']
  ring

/-- Primary PDHG energy functional:
$E_k = \frac{1}{2\tau}\|\theta^* - \theta^{(k)}\|_2^2 + \frac{1}{\sigma} D_H(s^*, s^{(k)})$. -/
@[expose] noncomputable def elasticNetEnergy (m n : ℕ) (τ σ : ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m))
    (st : PDHGState m n) : ℝ :=
  (2 * τ)⁻¹ * ‖θStar - st.θCurr‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar st.sCurr

lemma elasticNetEnergy_def (m n : ℕ) (τ σ : ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m))
    (st : PDHGState m n) :
    elasticNetEnergy m n τ σ θStar sStar st =
      (2 * τ)⁻¹ * ‖θStar - st.θCurr‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar st.sCurr := rfl

/-- Modified Lyapunov potential for the elastic-net PDHG contraction:
$V_k = E_k + \frac{\rho}{2\tau}\|\theta^{(k)} - \theta^{(k-1)}\|_2^2 +
\rho \langle s^{(k)} - s^*, A(\theta^{(k)} - \theta^{(k-1)})\rangle$. -/
@[expose] noncomputable def elasticNetLyapunov (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ τ σ : ℝ) (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m))
    (st : PDHGState m n) : ℝ :=
  elasticNetEnergy m n τ σ θStar sStar st +
    ρ * ((2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 +
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
        (A.toEuclideanLin (st.θCurr - st.θPrev)))

lemma elasticNetLyapunov_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ τ σ : ℝ) (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m))
    (st : PDHGState m n) :
    elasticNetLyapunov m n A ρ τ σ θStar sStar st =
      elasticNetEnergy m n τ σ θStar sStar st +
        ρ * ((2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev))) := rfl

/-- At initialization $\theta^{(-1)} = \theta^{(0)}$, `elasticNetLyapunov` equals
`elasticNetEnergy`. -/
lemma elasticNetLyapunov_init {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ τ σ : ℝ) (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m))
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) :
    elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ =
      elasticNetEnergy m n τ σ θStar sStar ⟨θ0, θ0, s0⟩ := by
  simp [elasticNetLyapunov_def]

/-- Coercive lower bound on `elasticNetLyapunov`. -/
lemma half_tau_inv_norm_sq_le_elasticNetLyapunov {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) {lam2 ρ : ℝ}
    (hlam2 : 0 < lam2) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ lam2 * ρ)
    (θStar : EuclideanSpace ℝ (Fin n)) {sStar : EuclideanSpace ℝ (Fin m)}
    (hsStar : ∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1)
    (st : PDHGState m n) (hsCurr : ∀ i : Fin m, st.sCurr i ∈ Set.Ioo (0 : ℝ) 1) :
    let σ := (1 - ρ) / ρ
    let τ := (1 - ρ) / (lam2 * ρ)
    (2 * τ)⁻¹ * ‖θStar - st.θCurr‖ ^ 2 ≤ elasticNetLyapunov m n A ρ τ σ θStar sStar st := by
  intro σ τ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ : 0 < σ := div_pos (sub_pos.mpr hρ1) hρ0
  have hτ : 0 < τ := div_pos (sub_pos.mpr hρ1) (mul_pos hlam2 hρ0)
  have hkl_pinsker :
      (2 / (m : ℝ)) * l1Norm (st.sCurr - sStar) ^ 2 ≤ klBregmanDivReal m sStar st.sCurr := by
    have hfin : klBregmanDiv m sStar st.sCurr ≠ ⊤ :=
      klBregmanDiv_ne_top_of_mem_Ioo hsStar hsCurr
    have hsym : l1Norm (st.sCurr - sStar) = l1Norm (sStar - st.sCurr) := by
      rw [← neg_sub sStar st.sCurr, l1Norm_neg]
    rw [hsym]
    exact two_div_m_mul_l1Norm_sq_le_klBregmanDivReal hm hsStar
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
  have habs : |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
      (A.toEuclideanLin (st.θCurr - st.θPrev))| ≤
      matOpNorm A * l1Norm (st.sCurr - sStar) * ‖st.θCurr - st.θPrev‖ :=
    inner_le_matOpNorm A (st.sCurr - sStar) (st.θCurr - st.θPrev)
  have hle1 : -(ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
        (A.toEuclideanLin (st.θCurr - st.θPrev))) ≤
      ρ * matOpNorm A * l1Norm (st.sCurr - sStar) * ‖st.θCurr - st.θPrev‖ := by
    have h := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans habs) hρ0.le
    linarith
  have hprod_step : ρ * matOpNorm A ^ 2 ≤ (8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹) := by
    have heq_rhs : (8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹) =
        (4 * lam2 * ρ ^ 2) / ((m : ℝ) * (1 - ρ) ^ 2) := by
      dsimp only [σ, τ]
      field_simp [hm_pos.ne', hρ0.ne', hlam2.ne', (sub_pos.mpr hρ1).ne']
      ring
    rw [heq_rhs, le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos (sub_pos.mpr hρ1)))]
    have hmul_ρ := mul_le_mul_of_nonneg_right hstep hρ0.le
    have hlhs : ρ * matOpNorm A ^ 2 * ((m : ℝ) * (1 - ρ) ^ 2) =
        4 * ((1 - ρ) ^ 2 * ((m : ℝ) / 4 * matOpNorm A ^ 2) * ρ) := by ring
    nlinarith [hlhs, hmul_ρ]
  have hcoef : (ρ * matOpNorm A) ^ 2 ≤ 4 * (σ⁻¹ * (2 / (m : ℝ))) * (ρ * (2 * τ)⁻¹) := by
    calc
      (ρ * matOpNorm A) ^ 2 = ρ * (ρ * matOpNorm A ^ 2) := by ring
      _ ≤ ρ * ((8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hprod_step hρ0.le
      _ = 4 * (σ⁻¹ * (2 / (m : ℝ))) * (ρ * (2 * τ)⁻¹) := by ring
  have hyoung := young_mul_le_of_sq_le (by positivity : 0 < σ⁻¹ * (2 / (m : ℝ))) hcoef
    (u := l1Norm (st.sCurr - sStar)) (v := ‖st.θCurr - st.θPrev‖)
  have hkl_mul := mul_le_mul_of_nonneg_left hkl_pinsker (inv_nonneg.mpr hσ.le)
  rw [elasticNetLyapunov_def, elasticNetEnergy_def]
  linarith [hle1]

/-- One-step geometric contraction of `elasticNetLyapunov` with factor $\rho$. -/
theorem elasticNet_oneStep_lyapunov {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam ρ : ℝ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y α lam θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * lam * (1 - α) * ρ)
    (st : PDHGState m n) (hsCurr : ∀ i : Fin m, st.sCurr i ∈ Set.Ioo (0 : ℝ) 1) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let σ := (1 - ρ) / ρ
    let τ := (1 - ρ) / (lam2 * ρ)
    let stNext := pdhgStep m n A y lam1 lam2 ρ σ τ st
    elasticNetLyapunov m n A ρ τ σ θStar sStar stNext ≤
      ρ * elasticNetLyapunov m n A ρ τ σ θStar sStar st := by
  intro lam1 lam2 σ τ stNext
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos (mul_pos hm_pos hlam) (sub_pos.mpr hα1)
  have hσ : 0 < σ := div_pos (sub_pos.mpr hρ1) hρ0
  have hτ : 0 < τ := div_pos (sub_pos.mpr hρ1) (mul_pos hlam2 hρ0)
  have h1 := oneStep_saddle_gap_le hm A y (ρ := ρ) hlam.le hα0 hα1.le hσ hτ st hsCurr θStar hsp.1
  dsimp only at h1
  have hsaddle_nn :
      0 ≤ (m : ℝ) * (saddleLagrangian m n A y α lam stNext.θCurr sStar -
        saddleLagrangian m n A y α lam θStar stNext.sCurr) := by
    have hsNext_cc : ∀ i : Fin m, stNext.sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (explicitDualNext_mem_Ioo m n A σ st.sCurr _ i)
    have hL1 : saddleLagrangian m n A y α lam θStar stNext.sCurr ≤
        saddleLagrangian m n A y α lam θStar sStar := hsp.2.1 stNext.sCurr hsNext_cc
    have hL2 : saddleLagrangian m n A y α lam θStar sStar ≤
        saddleLagrangian m n A y α lam stNext.θCurr sStar := hsp.2.2 stNext.θCurr
    exact mul_nonneg hm_pos.le (sub_nonneg.mpr (hL1.trans hL2))
  have hco_1 : (1 + lam2 * τ) / (2 * τ) = ρ⁻¹ * (2 * τ)⁻¹ := by
    dsimp only [τ]
    field_simp [hρ0.ne', hlam2.ne', (sub_pos.mpr hρ1).ne']
    ring
  have hco_2 : (1 + σ) / σ = ρ⁻¹ * σ⁻¹ := by
    dsimp only [σ]
    field_simp [hρ0.ne', (sub_pos.mpr hρ1).ne']
    ring
  have hinner_split :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
            (A.toEuclideanLin (stNext.θCurr - st.θCurr)) -
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) -
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    have hsplit : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
      rw [← inner_add_left]
      congr 1
      abel
    rw [hsplit]
    ring
  have hkl_pinsker :
      (2 / (m : ℝ)) * l1Norm (stNext.sCurr - st.sCurr) ^ 2 ≤
        klBregmanDivReal m stNext.sCurr st.sCurr := by
    have hsNext_cc : ∀ i : Fin m, stNext.sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (explicitDualNext_mem_Ioo m n A σ st.sCurr _ i)
    have hfin : klBregmanDiv m stNext.sCurr st.sCurr ≠ ⊤ :=
      klBregmanDiv_ne_top_of_mem_Ioo hsNext_cc hsCurr
    exact two_div_m_mul_l1Norm_sq_le_klBregmanDivReal hm hsNext_cc
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
  have hcs_cross :
      ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) ≤
        σ⁻¹ * ((2 / (m : ℝ)) * l1Norm (stNext.sCurr - st.sCurr) ^ 2) +
          ρ * (2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 := by
    have habs : |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
        (A.toEuclideanLin (st.θCurr - st.θPrev))| ≤
        matOpNorm A * l1Norm (stNext.sCurr - st.sCurr) * ‖st.θCurr - st.θPrev‖ :=
      inner_le_matOpNorm A (stNext.sCurr - st.sCurr) (st.θCurr - st.θPrev)
    have hle1 : ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) ≤
        ρ * matOpNorm A * l1Norm (stNext.sCurr - st.sCurr) * ‖st.θCurr - st.θPrev‖ := by
      have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) hρ0.le
      linarith
    have hprod_step : ρ * matOpNorm A ^ 2 ≤ (8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹) := by
      have heq_rhs : (8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹) =
          (4 * lam2 * ρ ^ 2) / ((m : ℝ) * (1 - ρ) ^ 2) := by
        dsimp only [σ, τ]
        field_simp [hm_pos.ne', hρ0.ne', hlam2.ne', (sub_pos.mpr hρ1).ne']
        ring
      rw [heq_rhs, le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos (sub_pos.mpr hρ1)))]
      have hmul_ρ := mul_le_mul_of_nonneg_right hstep hρ0.le
      have hlhs : ρ * matOpNorm A ^ 2 * ((m : ℝ) * (1 - ρ) ^ 2) =
          4 * ((1 - ρ) ^ 2 * ((m : ℝ) / 4 * matOpNorm A ^ 2) * ρ) := by ring
      nlinarith [hlhs, hmul_ρ]
    have hcoef : (ρ * matOpNorm A) ^ 2 ≤ 4 * (σ⁻¹ * (2 / (m : ℝ))) * (ρ * (2 * τ)⁻¹) := by
      calc
        (ρ * matOpNorm A) ^ 2 = ρ * (ρ * matOpNorm A ^ 2) := by ring
        _ ≤ ρ * ((8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hprod_step hρ0.le
        _ = 4 * (σ⁻¹ * (2 / (m : ℝ))) * (ρ * (2 * τ)⁻¹) := by ring
    have hyoung := young_mul_le_of_sq_le (by positivity : 0 < σ⁻¹ * (2 / (m : ℝ))) hcoef
      (u := l1Norm (stNext.sCurr - st.sCurr)) (v := ‖st.θCurr - st.θPrev‖)
    linarith [hle1]
  have hcross_kl :
      ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) ≤
        σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr +
          ρ * (2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hkl_pinsker (inv_nonneg.mpr hσ.le)
    linarith [hcs_cross]
  have hmain :
      ρ⁻¹ * elasticNetEnergy m n τ σ θStar sStar stNext +
          (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
            (A.toEuclideanLin (stNext.θCurr - st.θCurr)) ≤
        elasticNetEnergy m n τ σ θStar sStar st +
          ρ * (2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 +
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
    rw [elasticNetEnergy_def, elasticNetEnergy_def, mul_add]
    rw [hco_1, hco_2, hinner_split] at h1
    change
        (m : ℝ) * (saddleLagrangian m n A y α lam stNext.θCurr sStar -
            saddleLagrangian m n A y α lam θStar stNext.sCurr) +
          ρ⁻¹ * (2 * τ)⁻¹ * ‖θStar - stNext.θCurr‖ ^ 2 +
          ρ⁻¹ * σ⁻¹ * klBregmanDivReal m sStar stNext.sCurr ≤
          (2 * τ)⁻¹ * ‖θStar - st.θCurr‖ ^ 2 +
          σ⁻¹ * klBregmanDivReal m sStar st.sCurr -
          (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 -
          σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr -
          (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
              (A.toEuclideanLin (stNext.θCurr - st.θCurr)) -
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
              (A.toEuclideanLin (st.θCurr - st.θPrev)) -
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
              (A.toEuclideanLin (st.θCurr - st.θPrev))) at h1
    rw [mul_assoc ρ⁻¹ (2 * τ)⁻¹, mul_assoc ρ⁻¹ σ⁻¹,
      add_assoc ((m : ℝ) * (saddleLagrangian m n A y α lam stNext.θCurr sStar -
        saddleLagrangian m n A y α lam θStar stNext.sCurr))] at h1
    have h2 :
        ρ⁻¹ * ((2 * τ)⁻¹ * ‖θStar - stNext.θCurr‖ ^ 2) +
          ρ⁻¹ * (σ⁻¹ * klBregmanDivReal m sStar stNext.sCurr) ≤
          (2 * τ)⁻¹ * ‖θStar - st.θCurr‖ ^ 2 +
          σ⁻¹ * klBregmanDivReal m sStar st.sCurr -
          (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 -
          σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr -
          (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
              (A.toEuclideanLin (stNext.θCurr - st.θCurr)) -
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
              (A.toEuclideanLin (st.θCurr - st.θPrev)) -
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
              (A.toEuclideanLin (st.θCurr - st.θPrev))) := by linarith [hsaddle_nn, h1]
    linarith [h2, hcross_kl]
  have hmul_ρ := mul_le_mul_of_nonneg_left hmain hρ0.le
  have hρ_inv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0.ne'
  rw [elasticNetLyapunov_def, elasticNetLyapunov_def]
  calc
    elasticNetEnergy m n τ σ θStar sStar stNext +
          ρ * ((2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
              (A.toEuclideanLin (stNext.θCurr - st.θCurr)))
        = (ρ * ρ⁻¹) * elasticNetEnergy m n τ σ θStar sStar stNext +
            ρ * ((2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
              @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
                (A.toEuclideanLin (stNext.θCurr - st.θCurr))) := by
          rw [hρ_inv, one_mul]
    _ = ρ * (ρ⁻¹ * elasticNetEnergy m n τ σ θStar sStar stNext +
            (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
              (A.toEuclideanLin (stNext.θCurr - st.θCurr))) := by ring
    _ ≤ ρ * (elasticNetEnergy m n τ σ θStar sStar st +
            ρ * (2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 +
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
              (A.toEuclideanLin (st.θCurr - st.θPrev))) := hmul_ρ
    _ = _ := by ring

/-- **Repaired Elastic-Net Linear Convergence Theorem (Eq. (9) repaired)**:
$$\frac{1}{2} \|\theta^* - \theta^{(k)}\|_2^2 \le \rho^k \left(\frac{1}{2} \|\theta^* -
\theta^{(0)}\|_2^2 + \frac{1}{\lambda_2} D_H(s^*, s^{(0)})\right).$$ -/
theorem elasticNet_linear_convergence {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam ρ : ℝ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y α lam θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * lam * (1 - α) * ρ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let σ := (1 - ρ) / ρ
    let τ := (1 - ρ) / (lam2 * ρ)
    let seq := elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤
      ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 +
        lam2⁻¹ * klBregmanDivReal m sStar s0) := by
  intro lam1 lam2 σ τ seq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos (mul_pos hm_pos hlam) (sub_pos.mpr hα1)
  have hσ : 0 < σ := div_pos (sub_pos.mpr hρ1) hρ0
  have hτ : 0 < τ := div_pos (sub_pos.mpr hρ1) (mul_pos hlam2 hρ0)
  have hV_ind : ∀ j : ℕ,
      elasticNetLyapunov m n A ρ τ σ θStar sStar (seq j) ≤
        ρ ^ j * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ := by
    intro j
    induction j with
    | zero => simp [seq, elasticNetSeq_zero]
    | succ j ih =>
      have hsCurr : ∀ i : Fin m, (seq j).sCurr i ∈ Set.Ioo (0 : ℝ) 1 :=
        elasticNetSeq_sCurr_mem_Ioo A y lam1 lam2 ρ σ τ θ0 hs0 j
      have hstep_j := elasticNet_oneStep_lyapunov hm A y hlam hα0 hα1 hρ0 hρ1 hsp hstep
        (seq j) hsCurr
      have hmul := mul_le_mul_of_nonneg_left ih hρ0.le
      calc
        elasticNetLyapunov m n A ρ τ σ θStar sStar (seq (j + 1))
            ≤ ρ * elasticNetLyapunov m n A ρ τ σ θStar sStar (seq j) := hstep_j
        _ ≤ ρ * (ρ ^ j * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩) := hmul
        _ = ρ ^ (j + 1) * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ := by ring
  have hcoer := half_tau_inv_norm_sq_le_elasticNetLyapunov hm A hlam2 hρ0 hρ1 hstep
    θStar hsp.1 (seq k) (elasticNetSeq_sCurr_mem_Ioo A y lam1 lam2 ρ σ τ θ0 hs0 k)
  have hV0 : elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ =
      (2 * τ)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar s0 := by
    rw [elasticNetLyapunov_init, elasticNetEnergy_def]
  have hVk := (hcoer.trans (hV_ind k)).trans_eq (by rw [hV0])
  have hmul := mul_le_mul_of_nonneg_left hVk hτ.le
  have hσ_eq : τ * σ⁻¹ = lam2⁻¹ := by
    dsimp only [τ, σ]
    field_simp [hlam2.ne', hρ0.ne', (sub_pos.mpr hρ1).ne']
  have hτ_eq : τ * (2 * τ)⁻¹ = (1 / 2 : ℝ) := by
    field_simp [hτ.ne']
  calc
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2
        = τ * ((2 * τ)⁻¹ * ‖θStar - (seq k).θCurr‖ ^ 2) := by
          rw [← mul_assoc, hτ_eq]
    _ ≤ τ * (ρ ^ k * ((2 * τ)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar s0)) :=
          hmul
    _ = ρ ^ k * ((τ * (2 * τ)⁻¹) * ‖θStar - θ0‖ ^ 2 +
          (τ * σ⁻¹) * klBregmanDivReal m sStar s0) := by ring
    _ = _ := by rw [hτ_eq, hσ_eq]

/-- Corollary of `elasticNet_linear_convergence` using the canonical formula
$\rho = \mathrm{elasticNetContractRho}(m, \|A\|_{\mathrm{op}}, \lambda_2)$ when $A \ne 0$. -/
theorem elasticNet_linear_convergence_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {α lam : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y α lam θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    let seq := elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤
      ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 +
        lam2⁻¹ * klBregmanDivReal m sStar s0) := by
  intro lam1 lam2 ρ σ τ seq
  have hopA_pos : 0 < matOpNorm A := by
    refine lt_of_le_of_ne (matOpNorm_nonneg A) ?_
    intro h0
    exact hA ((matOpNorm_eq_zero_iff A).mp h0.symm)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos (mul_pos hm_pos hlam) (sub_pos.mpr hα1)
  have hρ_mem := elasticNetContractRho_mem_Ioo hm hopA_pos hlam2
  have hquad := elasticNetContractRho_eq_quad hm hopA_pos hlam2
  exact elasticNet_linear_convergence hm A y hlam hα0 hα1 hρ_mem.1 hρ_mem.2 hsp hquad.le
    θ0 hs0 k

/-- **$O(\log(1 / \varepsilon))$ iteration complexity** for elastic-net nonlinear PDHG
(`2_methodology.tex`, lines 63–67 & 89). -/
theorem elasticNet_complexity_log {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam ρ : ℝ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y α lam θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * lam * (1 - α) * ρ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    let seq := elasticNetSeq m n A y lam1 lam2 ρ ((1 - ρ) / ρ) ((1 - ρ) / (lam2 * ρ)) θ0 s0
    ∀ k : ℕ, Real.log ((C0 + 1) / ε) / (-Real.log ρ) ≤ (k : ℝ) →
      (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 < ε := by
  intro lam1 lam2 C0 seq k hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos (mul_pos hm_pos hlam) (sub_pos.mpr hα1)
  have hkl_nn : 0 ≤ klBregmanDivReal m sStar s0 := klBregmanDivReal_nonneg m _ _
  have hC0_nn : 0 ≤ C0 :=
    add_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hlam2.le) hkl_nn)
  have hC0_pos : 0 < C0 + 1 := by linarith
  have hneg_log : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hk_mul : Real.log ((C0 + 1) / ε) ≤ (k : ℝ) * (-Real.log ρ) :=
    (div_le_iff₀ hneg_log).mp hk
  have hpow : ρ ^ k ≤ ε / (C0 + 1) := by
    rw [← Real.log_le_log_iff (pow_pos hρ0 k) (div_pos hε hC0_pos), Real.log_pow,
      Real.log_div hε.ne' hC0_pos.ne']
    rw [Real.log_div hC0_pos.ne' hε.ne'] at hk_mul
    linarith
  have hlin := elasticNet_linear_convergence hm A y hlam hα0 hα1 hρ0 hρ1 hsp hstep θ0 hs0 k
  have hbound : ρ ^ k * C0 ≤ (ε / (C0 + 1)) * C0 := mul_le_mul_of_nonneg_right hpow hC0_nn
  have hlt : (ε / (C0 + 1)) * C0 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hC0_pos]
    linarith
  exact (hlin.trans hbound).trans_lt hlt

/-- **Local Lipschitz bound for `logisticObjective`** around any point $\theta^*$ on a ball of
radius $R$: for $\|\theta - \theta^*\|_2 \le R$,
$f(\theta; \alpha, \lambda) - f(\theta^*; \alpha, \lambda) \le L_f \|\theta - \theta^*\|_2$, where
$L_f = \|A\|_{\mathrm{op}} + \frac{1}{m}\|y\|_1 \|A\|_{\mathrm{op}} + \lambda\alpha\sqrt{n} +
\lambda(1-\alpha)(R/2 + \|\theta^*\|_2)$. -/
lemma logisticObjective_sub_le_of_norm_sub_le {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {α lam R : ℝ}
    (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (θStar θ : EuclideanSpace ℝ (Fin n)) (hR : ‖θ - θStar‖ ≤ R) :
    logisticObjective m n A y α lam θ - logisticObjective m n A y α lam θStar ≤
      (matOpNorm A + (m : ℝ)⁻¹ * l1Norm y * matOpNorm A +
        lam * α * Real.sqrt (n : ℝ) + lam * (1 - α) * (R / 2 + ‖θStar‖)) *
        ‖θ - θStar‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrow_diff : ∀ i : Fin m,
      |A.toEuclideanLin θ i - A.toEuclideanLin θStar i| ≤ matOpNorm A * ‖θ - θStar‖ := by
    intro i
    have hinner_eq : A.toEuclideanLin θ i - A.toEuclideanLin θStar i =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _
          (WithLp.toLp 2 (A i)) (θ - θStar) := by
      rw [← PiLp.sub_apply, ← map_sub, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner_eq]
    calc
      |@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 (A i)) (θ - θStar)|
          ≤ ‖WithLp.toLp 2 (A i)‖ * ‖θ - θStar‖ := abs_real_inner_le_norm _ _
      _ ≤ matOpNorm A * ‖θ - θStar‖ :=
          mul_le_mul_of_nonneg_right (row_norm_le_matOpNorm A i) (norm_nonneg _)
  have hlog_lip : ∀ u v : ℝ, |logisticLoss1D u - logisticLoss1D v| ≤ |u - v| := by
    intro u v
    have hbound := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hasDerivAt_logisticLoss1D x).differentiableAt)
      (fun x _ ↦ by
        rw [(hasDerivAt_logisticLoss1D x).deriv, Real.norm_eq_abs,
          abs_of_nonneg (Real.sigmoid_nonneg x)]
        exact Real.sigmoid_le_one x)
      convex_univ (Set.mem_univ v) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using hbound
  have hloss_diff :
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θStar i) ≤
        matOpNorm A * ‖θ - θStar‖ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin m,
        (logisticLoss1D (A.toEuclideanLin θ i) - logisticLoss1D (A.toEuclideanLin θStar i)) ≤
        (m : ℝ) * (matOpNorm A * ‖θ - θStar‖) := by
      calc
        ∑ i : Fin m,
            (logisticLoss1D (A.toEuclideanLin θ i) - logisticLoss1D (A.toEuclideanLin θStar i))
            ≤ ∑ _i : Fin m, matOpNorm A * ‖θ - θStar‖ :=
              Finset.sum_le_sum fun i _ ↦
                (le_abs_self _).trans ((hlog_lip _ _).trans (hrow_diff i))
        _ = (m : ℝ) * (matOpNorm A * ‖θ - θStar‖) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at hmul
  have hlin_diff :
      -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ)) -
          (-((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θStar))) ≤
        (m : ℝ)⁻¹ * l1Norm y * matOpNorm A * ‖θ - θStar‖ := by
    have heq : -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ)) -
        (-((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θStar))) =
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y
          (A.toEuclideanLin (θStar - θ)) := by
      rw [map_sub, inner_sub_right]; ring
    rw [heq]
    have habs := inner_le_matOpNorm A y (θStar - θ)
    rw [norm_sub_rev] at habs
    have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs)
      (inv_nonneg.mpr hm_pos.le)
    linarith
  have hl1_diff : lam * α * (l1Norm θ - l1Norm θStar) ≤
      lam * α * Real.sqrt (n : ℝ) * ‖θ - θStar‖ := by
    have htri : l1Norm θ - l1Norm θStar ≤ l1Norm (θ - θStar) := by
      rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [PiLp.sub_apply]
        linarith [abs_sub_abs_le_abs_sub (θ j) (θStar j)]
    have hcs : l1Norm (θ - θStar) ≤ Real.sqrt (n : ℝ) * ‖θ - θStar‖ := by
      have hsq := l1Norm_sq_le_card_mul_norm_sq (θ - θStar)
      rw [Fintype.card_fin] at hsq
      rw [← Real.sqrt_sq (l1Norm_nonneg (θ - θStar))]
      calc
        Real.sqrt (l1Norm (θ - θStar) ^ 2)
            ≤ Real.sqrt ((n : ℝ) * ‖θ - θStar‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (n : ℝ) * Real.sqrt (‖θ - θStar‖ ^ 2) :=
              Real.sqrt_mul (Nat.cast_nonneg n) _
        _ = Real.sqrt (n : ℝ) * ‖θ - θStar‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left (htri.trans hcs) (mul_nonneg hlam hα0)
    linarith
  have hsq_diff : lam * ((1 - α) / 2) * (‖θ‖ ^ 2 - ‖θStar‖ ^ 2) ≤
      lam * (1 - α) * (R / 2 + ‖θStar‖) * ‖θ - θStar‖ := by
    have hdiff_id : ‖θ‖ ^ 2 - ‖θStar‖ ^ 2 = (‖θ‖ - ‖θStar‖) * (‖θ‖ + ‖θStar‖) := by ring
    have h1 : ‖θ‖ - ‖θStar‖ ≤ ‖θ - θStar‖ := norm_sub_norm_le θ θStar
    have h2 : ‖θ‖ + ‖θStar‖ ≤ R + 2 * ‖θStar‖ := by
      have htri : ‖θ‖ ≤ ‖θ - θStar‖ + ‖θStar‖ := by
        simpa [sub_add_cancel] using norm_add_le (θ - θStar) θStar
      linarith
    have h2_nn : 0 ≤ ‖θ‖ + ‖θStar‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hprod : (‖θ‖ - ‖θStar‖) * (‖θ‖ + ‖θStar‖) ≤ ‖θ - θStar‖ * (R + 2 * ‖θStar‖) := by
      by_cases hneg : ‖θ‖ - ‖θStar‖ ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg h2_nn).trans
          (mul_nonneg (norm_nonneg _) (by linarith [norm_nonneg (θ - θStar), norm_nonneg θStar]))
      · push Not at hneg
        exact mul_le_mul h1 h2 h2_nn (norm_nonneg _)
    rw [hdiff_id]
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ lam * ((1 - α) / 2))
    linarith
  rw [logisticObjective_def, logisticObjective_def, elasticNetPenalty_def, elasticNetPenalty_def]
  linarith

/-- **$O(\log(1 / \varepsilon))$ objective-suboptimality complexity** (`1_introduction.tex`,
lines 44–47; `2_methodology.tex`, line 89):
computes an $\varepsilon$-approximate solution $\theta^{(k)}$ satisfying
$f(\theta^{(k)}; \alpha, \lambda) - f(\theta^*; \alpha, \lambda) < \varepsilon$ within
$O(\log(1 / \varepsilon))$ iterations. -/
theorem elasticNet_objective_complexity_log {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam ρ : ℝ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y α lam θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * lam * (1 - α) * ρ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    let R := Real.sqrt (2 * C0)
    let Lf := matOpNorm A + (m : ℝ)⁻¹ * l1Norm y * matOpNorm A +
      lam * α * Real.sqrt (n : ℝ) + lam * (1 - α) * (R / 2 + ‖θStar‖)
    let seq := elasticNetSeq m n A y lam1 lam2 ρ ((1 - ρ) / ρ) ((1 - ρ) / (lam2 * ρ)) θ0 s0
    ∀ k : ℕ, 2 * Real.log ((Lf * R + 1) / ε) / (-Real.log ρ) ≤ (k : ℝ) →
      logisticObjective m n A y α lam (seq k).θCurr -
        logisticObjective m n A y α lam θStar < ε := by
  intro lam1 lam2 C0 R Lf seq k hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos (mul_pos hm_pos hlam) (sub_pos.mpr hα1)
  have hC0_nn : 0 ≤ C0 := add_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.mpr hlam2.le) (klBregmanDivReal_nonneg m _ _))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hLf_nn : 0 ≤ Lf := by
    have hm1 : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
    have hy_nn : 0 ≤ l1Norm y := l1Norm_nonneg y
    have hA_nn : 0 ≤ matOpNorm A := matOpNorm_nonneg A
    positivity
  have hden_pos : 0 < Lf * R + 1 := by nlinarith [mul_nonneg hLf_nn hR_nn]
  have hneg_log : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hk_mul : 2 * Real.log ((Lf * R + 1) / ε) ≤ (k : ℝ) * (-Real.log ρ) :=
    (div_le_iff₀ hneg_log).mp hk
  have hpow : ρ ^ k ≤ (ε / (Lf * R + 1)) ^ 2 := by
    rw [← Real.log_le_log_iff (pow_pos hρ0 k) (sq_pos_of_pos (div_pos hε hden_pos)),
      Real.log_pow, Real.log_pow, Real.log_div hε.ne' hden_pos.ne']
    rw [Real.log_div hden_pos.ne' hε.ne'] at hk_mul
    push_cast
    linarith
  have hlin := elasticNet_linear_convergence hm A y hlam hα0 hα1 hρ0 hρ1 hsp hstep θ0 hs0 k
  change (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤ ρ ^ k * C0 at hlin
  have hnorm_le_R : ‖(seq k).θCurr - θStar‖ ≤ R := by
    rw [norm_sub_rev]
    have hρk_le1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hsq : ‖θStar - (seq k).θCurr‖ ^ 2 ≤ 2 * C0 := by
      have h1 : ρ ^ k * C0 ≤ 1 * C0 := mul_le_mul_of_nonneg_right hρk_le1 hC0_nn
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hnorm_le_rate : ‖(seq k).θCurr - θStar‖ ≤ R * (ε / (Lf * R + 1)) := by
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
    have hsq : ‖θStar - (seq k).θCurr‖ ^ 2 ≤ (R * (ε / (Lf * R + 1))) ^ 2 := by
      have hR_sq : R ^ 2 = 2 * C0 := Real.sq_sqrt (by positivity)
      calc
        ‖θStar - (seq k).θCurr‖ ^ 2 ≤ 2 * (ρ ^ k * C0) := by linarith
        _ = (2 * C0) * ρ ^ k := by ring
        _ = R ^ 2 * ρ ^ k := by rw [hR_sq]
        _ ≤ R ^ 2 * (ε / (Lf * R + 1)) ^ 2 := mul_le_mul_of_nonneg_left hpow (sq_nonneg R)
        _ = (R * (ε / (Lf * R + 1))) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg hR_nn (div_nonneg hε.le hden_pos.le)))
  have hobj := logisticObjective_sub_le_of_norm_sub_le hm A y hlam.le hα0 hα1.le θStar
    (seq k).θCurr hnorm_le_R
  have hmul_Lf := mul_le_mul_of_nonneg_left hnorm_le_rate hLf_nn
  have hlt : Lf * (R * (ε / (Lf * R + 1))) < ε := by
    have heq : Lf * (R * (ε / (Lf * R + 1))) = ((Lf * R) / (Lf * R + 1)) * ε := by ring
    rw [heq]
    have hlt1 : (Lf * R) / (Lf * R + 1) < 1 := (div_lt_one hden_pos).mpr (by linarith)
    nlinarith
  exact (hobj.trans hmul_Lf).trans_lt hlt

/-- Canonical $O(\log(1 / \varepsilon))$ objective-suboptimality bound using
$\rho = \mathrm{elasticNetContractRho}(m, \|A\|_{\mathrm{op}}, \lambda_2)$. -/
theorem elasticNet_objective_complexity_log_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {α lam : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y α lam θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    let R := Real.sqrt (2 * C0)
    let Lf := matOpNorm A + (m : ℝ)⁻¹ * l1Norm y * matOpNorm A +
      lam * α * Real.sqrt (n : ℝ) + lam * (1 - α) * (R / 2 + ‖θStar‖)
    let seq := elasticNetSeq m n A y lam1 lam2 ρ (elasticNetSigma ρ) (elasticNetTau lam2 ρ) θ0 s0
    ∀ k : ℕ, 2 * Real.log ((Lf * R + 1) / ε) / (-Real.log ρ) ≤ (k : ℝ) →
      logisticObjective m n A y α lam (seq k).θCurr -
        logisticObjective m n A y α lam θStar < ε := by
  have hopA_pos : 0 < matOpNorm A := lt_of_le_of_ne (matOpNorm_nonneg A)
    (fun h0 ↦ hA ((matOpNorm_eq_zero_iff A).mp h0.symm))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < (m : ℝ) * lam * (1 - α) := mul_pos (mul_pos hm_pos hlam) (sub_pos.mpr hα1)
  have hρ_mem := elasticNetContractRho_mem_Ioo hm hopA_pos hlam2
  have hquad := elasticNetContractRho_eq_quad hm hopA_pos hlam2
  exact elasticNet_objective_complexity_log hm A y hlam hα0 hα1 hρ_mem.1 hρ_mem.2 hsp hquad.le
    θ0 hs0 hε

/-- **Convergence of iterates and residual criterion** (`2_methodology.tex`, line 81):
$\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$, together with
$\theta^{(k)} \to \theta^*$ and $s^{(k)} \to s^*$. -/
theorem elasticNet_tendsto_residual_zero {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam ρ : ℝ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y α lam θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * lam * (1 - α) * ρ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let σ := (1 - ρ) / ρ
    let τ := (1 - ρ) / (lam2 * ρ)
    let seq := elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0
    Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θStar) ∧
      Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
      Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
        atTop (𝓝 0) := by
  intro lam1 lam2 σ τ seq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos (mul_pos hm_pos hlam) (sub_pos.mpr hα1)
  have hσ : 0 < σ := div_pos (sub_pos.mpr hρ1) hρ0
  have hτ : 0 < τ := div_pos (sub_pos.mpr hρ1) (mul_pos hlam2 hρ0)
  have hθ_tendsto : Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    have hpow_zero : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * (ρ ^ k * C0))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 2 * (ρ ^ k * C0)) atTop (𝓝 (2 * (0 * C0))) :=
        tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const C0)
      simpa using h0.sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow_zero
    have hlin := elasticNet_linear_convergence hm A y hlam hα0 hα1 hρ0 hρ1 hsp hstep θ0 hs0 k
    change (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤ ρ ^ k * C0 at hlin
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (θStar - (seq k).θCurr))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_tendsto : Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) := by
    have hV_nonneg : ∀ k : ℕ, 0 ≤ elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) := by
      intro k
      have hco := half_tau_inv_norm_sq_le_elasticNetLyapunov hm A hlam2 hρ0 hρ1 hstep
        θStar hsp.1 (seq k) (elasticNetSeq_sCurr_mem_Ioo A y lam1 lam2 ρ σ τ θ0 hs0 k)
      exact (mul_nonneg (by positivity) (sq_nonneg _)).trans hco
    have hV_zero : Tendsto (fun k ↦ elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k))
        atTop (𝓝 0) := by
      let V0 := elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩
      have hpow0 : Tendsto (fun k : ℕ ↦ ρ ^ k * V0) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const V0
      refine squeeze_zero hV_nonneg (fun k ↦ ?_) hpow0
      induction k with
      | zero => simp [seq, elasticNetSeq_zero, V0]
      | succ k ih =>
        have hstep_k := elasticNet_oneStep_lyapunov hm A y hlam hα0 hα1 hρ0 hρ1 hsp hstep
          (seq k) (elasticNetSeq_sCurr_mem_Ioo A y lam1 lam2 ρ σ τ θ0 hs0 k)
        exact hstep_k.trans ((mul_le_mul_of_nonneg_left ih hρ0.le).trans_eq (by ring))
    have hΔθ_zero : Tendsto (fun k ↦ ‖(seq k).θCurr - (seq k).θPrev‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      have hprev_t : Tendsto (fun k ↦ (seq k).θPrev) atTop (𝓝 θStar) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        exact hθ_tendsto
      simpa using hθ_tendsto.sub hprev_t
    have hkl_zero : Tendsto (fun k ↦ klBregmanDivReal m sStar (seq k).sCurr) atTop (𝓝 0) := by
      have hbound : ∀ k, klBregmanDivReal m sStar (seq k).sCurr ≤
          σ * (elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
            ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖)) := by
        intro k
        have hsCurr := elasticNetSeq_sCurr_mem_Ioo A y lam1 lam2 ρ σ τ θ0 hs0 k
        have hl1_le : l1Norm ((seq k).sCurr - sStar) ≤ (m : ℝ) := by
          rw [l1Norm_def]
          calc
            ∑ i : Fin m, |(seq k).sCurr i - sStar i|
                ≤ ∑ _i : Fin m, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have h1 : (seq k).sCurr i ∈ Set.Icc (0 : ℝ) 1 :=
                    Set.Ioo_subset_Icc_self (hsCurr i)
                  have h2 : sStar i ∈ Set.Icc (0 : ℝ) 1 := hsp.1 i
                  rw [abs_le]
                  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
            _ = (m : ℝ) := by simp
        have habs : |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - sStar)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))| ≤
            matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖ := by
          refine (inner_le_matOpNorm A ((seq k).sCurr - sStar) _).trans ?_
          gcongr
          exact matOpNorm_nonneg A
        have hVk := elasticNetLyapunov_def m n A ρ τ σ θStar sStar (seq k)
        have hE := elasticNetEnergy_def m n τ σ θStar sStar (seq k)
        have h1 : σ⁻¹ * klBregmanDivReal m sStar (seq k).sCurr ≤
            elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
              ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖) := by
          have hnn1 : 0 ≤ (2 * τ)⁻¹ * ‖θStar - (seq k).θCurr‖ ^ 2 := by positivity
          have hnn2 : 0 ≤ ρ * ((2 * τ)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2) := by positivity
          have hle_abs : -(ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
              ((seq k).sCurr - sStar) (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))) ≤
              ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖) := by
            have h := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans habs) hρ0.le
            linarith
          nlinarith [hle_abs]
        have hmul := mul_le_mul_of_nonneg_left h1 hσ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at hmul
      refine squeeze_zero (fun k ↦ klBregmanDivReal_nonneg m _ _) hbound ?_
      have h1 : Tendsto (fun k ↦ σ * (elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
          ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖))) atTop
          (𝓝 (σ * (0 + ρ * (matOpNorm A * (m : ℝ) * 0)))) :=
        tendsto_const_nhds.mul
          (hV_zero.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hΔθ_zero)))
      simpa using h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt_zero : Tendsto (fun k ↦ Real.sqrt (2⁻¹ * klBregmanDivReal m sStar (seq k).sCurr))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ 2⁻¹ * klBregmanDivReal m sStar (seq k).sCurr)
          atTop (𝓝 (2⁻¹ * 0)) :=
        tendsto_const_nhds.mul hkl_zero
      simpa using h0.sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt_zero
    have hsCurr : ∀ i : Fin m, (seq k).sCurr i ∈ Set.Ioo (0 : ℝ) 1 :=
      elasticNetSeq_sCurr_mem_Ioo A y lam1 lam2 ρ σ τ θ0 hs0 k
    have hfin : klBregmanDiv m sStar (seq k).sCurr ≠ ⊤ :=
      klBregmanDiv_ne_top_of_mem_Ioo hsp.1 hsCurr
    have hp := two_mul_norm_sq_le_klBregmanDivReal hsp.1
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (sStar - (seq k).sCurr))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have hcond := (isSaddlePoint_iff_optCond hm A y hlam.le hα0 hα1.le θStar sStar).mp hsp
    rw [hcond.2 i]
    exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  have hgrad_eq : A.toEuclideanLin θStar - gradPsi m sStar = 0 := by
    have hcond := (isSaddlePoint_iff_optCond hm A y hlam.le hα0 hα1.le θStar sStar).mp hsp
    ext i
    simp only [PiLp.sub_apply, PiLp.zero_apply, gradPsi_apply, hcond.2 i,
      Real.log_sigmoid_div_one_sub, sub_self]
  have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m)) := A.toEuclideanLin.continuous_of_finiteDimensional
  have hcont_at : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ gradPsi m s) sStar := by
    have hfun : (fun s : EuclideanSpace ℝ (Fin m) ↦ gradPsi m s) =
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
          (fun s : EuclideanSpace ℝ (Fin m) ↦ fun i : Fin m ↦ Real.log (s i / (1 - s i))) := by
      ext s i; rfl
    rw [hfun]
    refine ContinuousAt.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt) ?_
    rw [continuousAt_pi]
    intro i
    have h1s_pos : 1 - sStar i ≠ 0 := (sub_pos.mpr (hsStar_oo i).2).ne'
    have hcomp_s : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ s i) sStar :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).continuousAt
    have hdiv : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ s i / (1 - s i)) sStar :=
      hcomp_s.div (continuousAt_const.sub hcomp_s) h1s_pos
    exact hdiv.log (div_pos (hsStar_oo i).1 (sub_pos.mpr (hsStar_oo i).2)).ne'
  have hres_tendsto : Tendsto (fun k ↦ A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr)
      atTop (𝓝 0) := by
    rw [← hgrad_eq]
    exact (hA_cont.continuousAt.tendsto.comp hθ_tendsto).sub (hcont_at.tendsto.comp hs_tendsto)
  exact ⟨hθ_tendsto, hs_tendsto, by simpa using hres_tendsto.norm⟩

end ElasticNetConvergence

end Papers.arxiv_2111_15426
