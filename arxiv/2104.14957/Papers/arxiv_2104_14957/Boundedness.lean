module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Upper Boundedness, Spectral Coercivity, and Unpenalized Unboundedness

Formalizes the boundedness theory of the Wishart- and Dirichlet-penalized reformulated Gaussian
mixture model log-likelihood $\hat{\mathcal{L}}_{\mathrm{pen}}$ and the unboundedness of the
unpenalized reformulated log-likelihood $\hat{\mathcal{L}}$ under standard Lean axioms.

## Main declarations

- **Wishart prior positivity & matrix AM–GM**: `posDef_wishartPsi`, `det_rpow_le_trace_div`,
  `trace_mul_inv_ge_det_rpow`.
- **Penalty bounds & Theorem 2 (upper boundedness)**: `weightPenalty_le_neg_mul_log`,
  `weightPenalty_le_zero`, `penalizedLogLik_le_upperBound`, `bddAbove_penalizedLogLik`.
- **Spectral coercivity**: `tendsto_matrixPenalty_atBot_of_det_tendsto_zero`,
  `tendsto_penalizedLogLik_atBot_of_det_tendsto_zero`,
  `tendsto_penalizedLogLik_atBot_of_minEigenvalue_tendsto_zero`.
- **Theorem 7 (unpenalized unboundedness)**: `not_bddAbove_reformulatedLogLik_of_two_le`,
  `not_bddAbove_reformulatedLogLik_of_not_span`.

## Source correspondence

- `Chapters/RiemSetting_GMM.tex` (`\label{Prop: Boundedness}`,
  lines 142–221): `posDef_wishartPsi`, `det_rpow_le_trace_div`, `trace_mul_inv_ge_det_rpow`,
  `weightPenalty_le_zero`, `penalizedLogLik_le_upperBound`, `bddAbove_penalizedLogLik`,
  `tendsto_matrixPenalty_atBot_of_det_tendsto_zero`,
  `tendsto_penalizedLogLik_atBot_of_det_tendsto_zero`,
  `tendsto_penalizedLogLik_atBot_of_minEigenvalue_tendsto_zero`.
- `Chapters/Appendix/Unboundedness.tex` (lines 1–23):
  `not_bddAbove_reformulatedLogLik_of_two_le`, `not_bddAbove_reformulatedLogLik_of_not_span`.

## Formalization Notes

- In `Appendix/Unboundedness.tex` (lines 5–23), the $K = 1$ unboundedness proof requires at
  least one augmented observation $y_i = (x_i, 1)^T$ to lie in a proper subspace of
  $\mathbb{R}^{d+1}$ (whereas for $K = 1$ with full-span observations, $\hat{\mathcal{L}}(S)$ is
  bounded above); `not_bddAbove_reformulatedLogLik_of_two_le` establishes unconditional
  unboundedness for $K \ge 2$ and `not_bddAbove_reformulatedLogLik_of_not_span` formalizes the
  orthogonal-complement hypothesis for general $K \ge 1$.
-/

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open scoped MatrixOrder

namespace Papers.arxiv_2104_14957

section LocalUnfoldAPI

private lemma wishartPsi_def {d : ℕ} (lam : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (γ β κ : ℝ) :
    wishartPsi lam Λ γ β κ =
      Matrix.of (Fin.lastCases (Fin.lastCases κ (fun j ↦ κ * lam.ofLp j))
        fun i ↦ Fin.lastCases (κ * lam.ofLp i)
          fun j ↦ (γ / β) * Λ i j + κ * lam.ofLp i * lam.ofLp j) := rfl

end LocalUnfoldAPI

/-! ### Wishart Scale Matrix Positivity and Matrix AM–GM Inequalities -/

section MatrixInequalities

private lemma wishartPsi_dotProduct_mulVec {d : ℕ} (lam : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (γ β κ : ℝ) (v : Fin (d + 1) → ℝ) :
    v ⬝ᵥ (wishartPsi lam Λ γ β κ *ᵥ v) =
      (γ / β) * ((fun i ↦ v (Fin.castSucc i)) ⬝ᵥ (Λ *ᵥ (fun i ↦ v (Fin.castSucc i)))) +
        κ * ((fun i ↦ v (Fin.castSucc i)) ⬝ᵥ lam.ofLp + v (Fin.last d)) ^ 2 := by
  set u : Fin d → ℝ := fun i ↦ v (Fin.castSucc i)
  set t : ℝ := v (Fin.last d)
  have h1 : ∑ i : Fin d, u i *
      (∑ j : Fin d, ((γ / β) * Λ i j + κ * lam.ofLp i * lam.ofLp j) * u j +
        κ * lam.ofLp i * t) =
      (γ / β) * (∑ i : Fin d, ∑ j : Fin d, u i * (Λ i j * u j)) +
        κ * (∑ i : Fin d, ∑ j : Fin d, (u i * lam.ofLp i) * (u j * lam.ofLp j)) +
        κ * ((∑ i : Fin d, u i * lam.ofLp i) * t) := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : t * (∑ j : Fin d, κ * lam.ofLp j * u j + κ * t) =
      κ * ((∑ j : Fin d, u j * lam.ofLp j) * t) + κ * t ^ 2 := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  have hsq : (∑ i : Fin d, u i * lam.ofLp i + t) ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, (u i * lam.ofLp i) * (u j * lam.ofLp j)) +
        2 * ((∑ i : Fin d, u i * lam.ofLp i) * t) + t ^ 2 := by
    rw [sq, add_mul, mul_add, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    ring
  have hdot_u : u ⬝ᵥ (Λ *ᵥ u) = ∑ i : Fin d, ∑ j : Fin d, u i * (Λ i j * u j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have hdot_lam : u ⬝ᵥ lam.ofLp = ∑ i : Fin d, u i * lam.ofLp i := rfl
  simp only [dotProduct, mulVec, wishartPsi_def, of_apply, Fin.sum_univ_castSucc,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  change ∑ i : Fin d, u i *
      (∑ j : Fin d, ((γ / β) * Λ i j + κ * lam.ofLp i * lam.ofLp j) * u j +
        κ * lam.ofLp i * t) +
      t * (∑ j : Fin d, κ * lam.ofLp j * u j + κ * t) =
    (γ / β) * (u ⬝ᵥ (Λ *ᵥ u)) + κ * (u ⬝ᵥ lam.ofLp + t) ^ 2
  rw [h1, h2, hdot_u, hdot_lam, hsq]
  ring

/-- Positivity of the augmented Wishart scale matrix $\Psi$ when $\gamma, \beta, \kappa > 0$
and $\Lambda \succ 0$. -/
theorem posDef_wishartPsi {d : ℕ} (lam : EuclideanSpace ℝ (Fin d))
    {Λ : Matrix (Fin d) (Fin d) ℝ} {γ β κ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hκ : 0 < κ) (hΛ : Λ.PosDef) :
    (wishartPsi lam Λ γ β κ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, wishartPsi_def, of_apply]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rfl
    · simp
    · simp
    · have hsym : Λ j' i' = Λ i' j' := by
        simpa [IsHermitian, conjTranspose_apply] using
          (congrFun (congrFun hΛ.isHermitian j') i').symm
      simp only [Fin.lastCases_castSucc, hsym]
      ring
  · intro v hv
    simp only [star_trivial, wishartPsi_dotProduct_mulVec]
    set u : Fin d → ℝ := fun i ↦ v (Fin.castSucc i)
    set t : ℝ := v (Fin.last d)
    by_cases hu : u = 0
    · have ht : t ≠ 0 := by
        intro ht0
        apply hv
        ext i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · exact ht0
        · exact congrFun hu i'
      have h1 : (γ / β) * (u ⬝ᵥ (Λ *ᵥ u)) = 0 := by simp [hu]
      have h2 : 0 < κ * (u ⬝ᵥ lam.ofLp + t) ^ 2 := by
        rw [hu, zero_dotProduct, zero_add]
        exact mul_pos hκ (sq_pos_of_ne_zero ht)
      linarith
    · have hu_pos : 0 < u ⬝ᵥ (Λ *ᵥ u) := by
        simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hΛ).2 hu
      have h1 : 0 < (γ / β) * (u ⬝ᵥ (Λ *ᵥ u)) := mul_pos (div_pos hγ hβ) hu_pos
      have h2 : 0 ≤ κ * (u ⬝ᵥ lam.ofLp + t) ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
      linarith

private lemma posDef_eigenvalues_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (i : Fin n) :
    0 < hA.isHermitian.eigenvalues i := by
  rw [hA.isHermitian.eigenvalues_eq i]
  simp only [RCLike.re_to_real, star_trivial]
  have hne : (⇑(hA.isHermitian.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero i)
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hne

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Determinant–trace AM–GM inequality $\det(A)^{1/(d+1)} \le \frac{1}{d+1}\mathrm{tr}(A)$
for a positive definite matrix $A \in \mathbb{P}^{d+1}$. -/
theorem det_rpow_le_trace_div {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : A.PosDef) :
    (A.det) ^ ((1 : ℝ) / (d + 1)) ≤ A.trace / (d + 1) := by
  set hH := hA.isHermitian
  set ev : Fin (d + 1) → ℝ := hH.eigenvalues
  have hev_pos : ∀ i : Fin (d + 1), 0 < ev i := posDef_eigenvalues_pos hA
  have hdet : A.det = ∏ i : Fin (d + 1), ev i := by
    simpa using hH.det_eq_prod_eigenvalues
  have htrace : A.trace = ∑ i : Fin (d + 1), ev i := by
    simpa using hH.trace_eq_sum_eigenvalues
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin (d + 1))), (1 : ℝ) / (d + 1) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel hd_pos.ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin (d + 1) ↦ (1 : ℝ) / (d + 1)) ev
    (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ (hev_pos i).le)
  rw [hdet, htrace, finset_prod_rpow_nonneg Finset.univ ev (fun i _ ↦ (hev_pos i).le)]
  rw [← Finset.mul_sum] at hamgm
  calc ∏ i : Fin (d + 1), ev i ^ ((1 : ℝ) / (d + 1))
      ≤ (1 : ℝ) / (d + 1) * ∑ i : Fin (d + 1), ev i := hamgm
    _ = (∑ i : Fin (d + 1), ev i) / (d + 1) := by ring

/-- Lower bound $(d+1)(\det(\Psi)/\det(S))^{1/(d+1)} \le \mathrm{tr}(\Psi S^{-1})$ for
positive definite matrices $\Psi, S \in \mathbb{P}^{d+1}$. -/
theorem trace_mul_inv_ge_det_rpow {d : ℕ}
    {Ψ S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΨ : Ψ.PosDef) (hS : S.PosDef) :
    ((d + 1 : ℝ)) * (Ψ.det / S.det) ^ ((1 : ℝ) / (d + 1)) ≤ (Ψ * S⁻¹).trace := by
  set R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := CFC.sqrt Ψ
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := R * S⁻¹ * R
  have hR_det : R.det = Real.sqrt Ψ.det := by
    simpa [R] using hΨ.posSemidef.det_sqrt
  have hR_unit : IsUnit R :=
    (Matrix.isUnit_iff_isUnit_det R).mpr
      (Ne.isUnit (by rw [hR_det]; exact (Real.sqrt_pos.mpr hΨ.det_pos).ne'))
  have hR_star : star R = R := (CFC.sqrt_nonneg Ψ).isSelfAdjoint.star_eq
  have hM_pd : M.PosDef := by
    have hconj : (R * S⁻¹ * star R).PosDef :=
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hR_unit).mpr hS.inv
    simpa [M, hR_star] using hconj
  have hM_det : M.det = Ψ.det / S.det := by
    calc M.det = R.det * S⁻¹.det * R.det := by simp [M, Matrix.det_mul]
      _ = Real.sqrt Ψ.det * (S.det)⁻¹ * Real.sqrt Ψ.det := by
          rw [hR_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      _ = (Real.sqrt Ψ.det * Real.sqrt Ψ.det) * (S.det)⁻¹ := by ring
      _ = Ψ.det / S.det := by rw [Real.mul_self_sqrt hΨ.det_pos.le, div_eq_mul_inv]
  have hR_sq : R * R = Ψ := CFC.sqrt_mul_sqrt_self Ψ hΨ.posSemidef.nonneg
  have hM_trace : M.trace = (Ψ * S⁻¹).trace := by
    calc M.trace = ((R * S⁻¹) * R).trace := rfl
      _ = (R * (R * S⁻¹)).trace := Matrix.trace_mul_comm (R * S⁻¹) R
      _ = ((R * R) * S⁻¹).trace := by rw [Matrix.mul_assoc]
      _ = (Ψ * S⁻¹).trace := by rw [hR_sq]
  have hamgm := det_rpow_le_trace_div hM_pd
  rw [hM_det, hM_trace] at hamgm
  have hd_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  calc ((d + 1 : ℝ)) * (Ψ.det / S.det) ^ ((1 : ℝ) / (d + 1))
      ≤ ((d + 1 : ℝ)) * ((Ψ * S⁻¹).trace / (d + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hamgm hd_pos.le
    _ = (Ψ * S⁻¹).trace := mul_div_cancel₀ _ hd_pos.ne'

end MatrixInequalities

/-! ### Penalty Bounds and Theorem 2 (Upper Boundedness) -/

section BoundednessTheorem

/-- Dirichlet weight penalty bound $\varphi(\eta, \zeta) \le -K \zeta \log K$ for $K \ge 1$ and
$\zeta \ge 0$. -/
theorem weightPenalty_le_neg_mul_log {K : ℕ} (hK : 1 ≤ K)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (η : Fin (K - 1) → ℝ) :
    weightPenalty ζ η ≤ -(K : ℝ) * ζ * Real.log K := by
  have : NeZero K := ⟨by omega⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_pos : 0 < ∑ k : Fin K, Real.exp (fullEta η k) := sum_exp_fullEta_pos η
  have hlog_sum :
      ∑ j : Fin K, Real.log (softmaxWeight η j) =
      ∑ j : Fin K, fullEta η j - (K : ℝ) * Real.log (∑ k : Fin K, Real.exp (fullEta η k)) := by
    have hterm : ∀ j : Fin K,
        Real.log (softmaxWeight η j) =
          fullEta η j - Real.log (∑ k : Fin K, Real.exp (fullEta η k)) := fun j ↦ by
      rw [softmaxWeight_def, Real.log_div (Real.exp_ne_zero _) hsum_pos.ne', Real.log_exp]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) / K = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hK_pos.ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin K ↦ (1 : ℝ) / K) (softmaxWeight η)
    (fun _ _ ↦ by positivity) hw_sum (fun j _ ↦ (softmaxWeight_pos η j).le)
  rw [← Finset.mul_sum, sum_softmaxWeight_eq_one, mul_one] at hamgm
  have hprod_pos : 0 < ∏ j : Fin K, (softmaxWeight η j) ^ ((1 : ℝ) / K) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (softmaxWeight_pos η j) _
  have hlog_le := Real.log_le_log hprod_pos hamgm
  rw [Real.log_prod (fun j _ ↦ (Real.rpow_pos_of_pos (softmaxWeight_pos η j) _).ne')] at hlog_le
  simp_rw [Real.log_rpow (softmaxWeight_pos η _)] at hlog_le
  rw [← Finset.mul_sum, one_div, Real.log_inv] at hlog_le
  have hinner : ∑ j : Fin K, Real.log (softmaxWeight η j) ≤ -(K : ℝ) * Real.log K := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hK_pos.le
    have hlhs : (K : ℝ) * ((K : ℝ)⁻¹ * ∑ j : Fin K, Real.log (softmaxWeight η j)) =
        ∑ j : Fin K, Real.log (softmaxWeight η j) := by
      rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
    linarith
  rw [weightPenalty_def, ← hlog_sum]
  calc ζ * ∑ j : Fin K, Real.log (softmaxWeight η j)
      ≤ ζ * (-(K : ℝ) * Real.log K) := mul_le_mul_of_nonneg_left hinner hζ
    _ = -(K : ℝ) * ζ * Real.log K := by ring

/-- Nonpositivity $\varphi(\eta, \zeta) \le 0$ of the Dirichlet weight penalty for $K \ge 1$ and
$\zeta \ge 0$. -/
theorem weightPenalty_le_zero {K : ℕ} (hK : 1 ≤ K)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (η : Fin (K - 1) → ℝ) :
    weightPenalty ζ η ≤ 0 := by
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hK)
  have hnonneg : 0 ≤ (K : ℝ) * ζ * Real.log K := by positivity
  linarith [weightPenalty_le_neg_mul_log hK hζ η]

private lemma neg_mul_log_sub_mul_rpow_le {t α c p : ℝ}
    (ht : 0 < t) (hα : 0 < α) (hc : 0 < c) (hp : 0 < p) :
    -α * Real.log t - c * t ^ (-p) ≤ -(α / p) * Real.log ((c * p) / α) - α / p := by
  set k : ℝ := (c * p) / α
  have hk : 0 < k := by positivity
  have hrp : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht (-p)
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hk hrp)
  rw [Real.log_mul hk.ne' hrp.ne', Real.log_rpow ht] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hα hp).le
  have hk_eq : (α / p) * (k * t ^ (-p)) = c * t ^ (-p) := by
    simp only [k]
    field_simp
  have hα_eq : (α / p) * (-p * Real.log t) = -α * Real.log t := by
    field_simp
  linarith

private lemma qGaussian_le_const_mul_det_rpow {d : ℕ} (y : Fin (d + 1) → ℝ)
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    qGaussian y S ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (1 / 2 : ℝ) * (S.det) ^ (-(1 : ℝ) / 2) := by
  rw [qGaussian_def]
  have hquad : 0 ≤ y ⬝ᵥ (S⁻¹ *ᵥ y) := by
    simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg y
  have hexp : Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (S⁻¹ *ᵥ y))) ≤ Real.exp (1 / 2 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcoef : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (S.det) ^ (-(1 : ℝ) / 2) := by
    have h1 : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (S.det) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
    positivity
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * (S.det) ^ (-(1 : ℝ) / 2) *
        Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ (S⁻¹ *ᵥ y)))
      ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (S.det) ^ (-(1 : ℝ) / 2) * Real.exp (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp hcoef
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (1 / 2 : ℝ) * (S.det) ^ (-(1 : ℝ) / 2) := by
        ring

private lemma matrixPenalty_le_det_bound {d : ℕ}
    {Ψ S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΨ : Ψ.PosDef) (hS : S.PosDef) {ρ β : ℝ} (hβ : 0 < β) :
    matrixPenalty ρ β Ψ S ≤
      -(ρ / 2) * Real.log S.det -
        ((β / 2) * (d + 1 : ℝ) * (Ψ.det) ^ ((1 : ℝ) / (d + 1))) *
          (S.det) ^ (-((1 : ℝ) / (d + 1))) := by
  rw [matrixPenalty_def]
  have htr := trace_mul_inv_ge_det_rpow hΨ hS
  have hrpow : (Ψ.det / S.det) ^ ((1 : ℝ) / (d + 1)) =
      (Ψ.det) ^ ((1 : ℝ) / (d + 1)) * (S.det) ^ (-((1 : ℝ) / (d + 1))) := by
    rw [div_eq_mul_inv, Real.mul_rpow hΨ.det_pos.le (inv_nonneg.mpr hS.det_pos.le),
      Real.inv_rpow hS.det_pos.le, ← Real.rpow_neg hS.det_pos.le]
  rw [hrpow] at htr
  have hmul := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ β / 2)
  linarith

private def stdPenaltyBound (d : ℕ) (ρ β detΨ : ℝ) : ℝ :=
  let p : ℝ := (1 : ℝ) / (d + 1)
  let c : ℝ := ((β / 2) * (d + 1 : ℝ) * detΨ ^ p) / 2
  (-((ρ / 4) / p) * Real.log ((c * p) / (ρ / 4)) - (ρ / 4) / p)

private lemma half_matrixPenalty_le_std {d : ℕ}
    {Ψ S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΨ : Ψ.PosDef) (hS : S.PosDef) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    (1 / 2 : ℝ) * matrixPenalty ρ β Ψ S ≤ stdPenaltyBound d ρ β Ψ.det := by
  set p : ℝ := (1 : ℝ) / (d + 1)
  have hp : 0 < p := by positivity
  set c : ℝ := ((β / 2) * (d + 1 : ℝ) * (Ψ.det) ^ p) / 2
  have hc : 0 < c := by
    have hdet_p : 0 < (Ψ.det) ^ p := Real.rpow_pos_of_pos hΨ.det_pos p
    positivity
  have h1 : (1 / 2 : ℝ) * matrixPenalty ρ β Ψ S ≤
      (1 / 2 : ℝ) * (-(ρ / 2) * Real.log S.det -
        ((β / 2) * (d + 1 : ℝ) * (Ψ.det) ^ ((1 : ℝ) / (d + 1))) *
          (S.det) ^ (-((1 : ℝ) / (d + 1)))) :=
    mul_le_mul_of_nonneg_left (matrixPenalty_le_det_bound hΨ hS hβ) (by positivity)
  have heq : (1 / 2 : ℝ) * (-(ρ / 2) * Real.log S.det -
      ((β / 2) * (d + 1 : ℝ) * (Ψ.det) ^ ((1 : ℝ) / (d + 1))) *
        (S.det) ^ (-((1 : ℝ) / (d + 1)))) =
      -(ρ / 4) * Real.log S.det - c * (S.det) ^ (-p) := by
    simp only [c, p]
    ring
  have hρ4 : 0 < ρ / 4 := by linarith
  have h2 := neg_mul_log_sub_mul_rpow_le hS.det_pos hρ4 hc hp
  rw [stdPenaltyBound]
  simp only [c, p] at h2
  linarith

private lemma sum_erase_half_matrixPenalty_le {d K : ℕ}
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (j₀ : Fin K) :
    ∑ j ∈ Finset.univ.erase j₀, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) ≤
      (K : ℝ) * max (stdPenaltyBound d ρ β Ψ.det) 0 := by
  set bStd : ℝ := stdPenaltyBound d ρ β Ψ.det
  calc ∑ j ∈ Finset.univ.erase j₀, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j)
      ≤ ∑ _j ∈ Finset.univ.erase j₀, max bStd 0 :=
        Finset.sum_le_sum fun j _ ↦ le_trans (half_matrixPenalty_le_std hΨ (hS j) hρ hβ)
          (le_max_left bStd 0)
    _ ≤ ∑ _j : Fin K, max bStd 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ ↦ le_max_right bStd 0)
    _ = (K : ℝ) * max bStd 0 := by simp

private lemma reformulatedLogLik_add_half_penalty_le {d K m : ℕ} (hK : 1 ≤ K)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ B₁ : ℝ, ∀ (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (η : Fin (K - 1) → ℝ), IsReformulatedParam S →
      reformulatedLogLik x S η + ∑ j : Fin K, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) ≤ B₁ := by
  have : NeZero K := ⟨by omega⟩
  set p : ℝ := (1 : ℝ) / (d + 1)
  have hp : 0 < p := by positivity
  set c : ℝ := ((β / 2) * (d + 1 : ℝ) * (Ψ.det) ^ p) / 2
  have hc : 0 < c := by
    have hdet_p : 0 < (Ψ.det) ^ p := Real.rpow_pos_of_pos hΨ.det_pos p
    positivity
  set bStd : ℝ := stdPenaltyBound d ρ β Ψ.det
  have hρ4 : 0 < ρ / 4 := by linarith
  set αStar : ℝ := ρ / 4 + (m : ℝ) / 2
  have hαStar : 0 < αStar := by positivity
  set bStar : ℝ := -(αStar / p) * Real.log ((c * p) / αStar) - αStar / p
  set C₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (1 / 2 : ℝ)
  have hC₀ : 0 < C₀ := by
    have h1 : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine ⟨(m : ℝ) * (Real.log C₀ + Real.log K) + bStar + (K : ℝ) * max bStd 0, ?_⟩
  intro S η hS
  set u : Fin K → ℝ := fun j ↦ (S j).det ^ (-(1 : ℝ) / 2)
  have hu_pos : ∀ j : Fin K, 0 < u j := fun j ↦ Real.rpow_pos_of_pos (hS j).det_pos _
  obtain ⟨jStar, _, hjStar_max⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hsum_u_le : ∑ j : Fin K, u j ≤ (K : ℝ) * u jStar := by
    calc ∑ j : Fin K, u j ≤ ∑ _j : Fin K, u jStar :=
          Finset.sum_le_sum fun j _ ↦ hjStar_max j (Finset.mem_univ j)
      _ = (K : ℝ) * u jStar := by simp
  have hlik_le : reformulatedLogLik x S η ≤
      (m : ℝ) * (Real.log C₀ + Real.log K) - ((m : ℝ) / 2) * Real.log ((S jStar).det) := by
    rw [reformulatedLogLik_def]
    have hi_le : ∀ i : Fin m,
        Real.log (∑ j : Fin K, compDensity x S η i j) ≤
          Real.log C₀ + Real.log K - (1 / 2 : ℝ) * Real.log ((S jStar).det) := by
      intro i
      have hpos_i : 0 < ∑ j : Fin K, compDensity x S η i j :=
        Finset.sum_pos (fun j _ ↦ compDensity_pos x hS η i j) Finset.univ_nonempty
      have hle_i : ∑ j : Fin K, compDensity x S η i j ≤ C₀ * ((K : ℝ) * u jStar) := by
        calc ∑ j : Fin K, compDensity x S η i j
            = ∑ j : Fin K, softmaxWeight η j * qGaussian (augObs (x i)) (S j) := rfl
          _ ≤ ∑ j : Fin K, softmaxWeight η j * (C₀ * u j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (qGaussian_le_const_mul_det_rpow _ (hS j))
                (softmaxWeight_pos η j).le
          _ ≤ ∑ j : Fin K, 1 * (C₀ * u j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hw1 : softmaxWeight η j ≤ 1 := by
                rw [← sum_softmaxWeight_eq_one η]
                exact Finset.single_le_sum (fun k _ ↦ (softmaxWeight_pos η k).le)
                  (Finset.mem_univ j)
              exact mul_le_mul_of_nonneg_right hw1 (mul_pos hC₀ (hu_pos j)).le
          _ = C₀ * ∑ j : Fin K, u j := by simp [Finset.mul_sum]
          _ ≤ C₀ * ((K : ℝ) * u jStar) := mul_le_mul_of_nonneg_left hsum_u_le hC₀.le
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      calc Real.log (∑ j : Fin K, compDensity x S η i j)
          ≤ Real.log (C₀ * ((K : ℝ) * u jStar)) := Real.log_le_log hpos_i hle_i
        _ = Real.log C₀ + Real.log K + Real.log (u jStar) := by
            rw [Real.log_mul hC₀.ne' (mul_pos hK_pos (hu_pos jStar)).ne',
              Real.log_mul hK_pos.ne' (hu_pos jStar).ne', add_assoc]
        _ = Real.log C₀ + Real.log K - (1 / 2 : ℝ) * Real.log ((S jStar).det) := by
            simp only [u, Real.log_rpow (hS jStar).det_pos]
            ring
    calc ∑ i : Fin m, Real.log (∑ j : Fin K, compDensity x S η i j)
        ≤ ∑ _i : Fin m, (Real.log C₀ + Real.log K - (1 / 2 : ℝ) * Real.log ((S jStar).det)) :=
          Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = (m : ℝ) * (Real.log C₀ + Real.log K) - ((m : ℝ) / 2) * Real.log ((S jStar).det) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hpen_j : ∀ j : Fin K,
      (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) ≤
        -(ρ / 4) * Real.log ((S j).det) - c * ((S j).det) ^ (-p) := fun j ↦ by
    have h1 : (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) ≤
        (1 / 2 : ℝ) * (-(ρ / 2) * Real.log (S j).det -
          ((β / 2) * (d + 1 : ℝ) * (Ψ.det) ^ ((1 : ℝ) / (d + 1))) *
            (S j).det ^ (-((1 : ℝ) / (d + 1)))) :=
      mul_le_mul_of_nonneg_left (matrixPenalty_le_det_bound hΨ (hS j) hβ) (by positivity)
    have heq : (1 / 2 : ℝ) * (-(ρ / 2) * Real.log (S j).det -
        ((β / 2) * (d + 1 : ℝ) * (Ψ.det) ^ ((1 : ℝ) / (d + 1))) *
          (S j).det ^ (-((1 : ℝ) / (d + 1)))) =
        -(ρ / 4) * Real.log ((S j).det) - c * ((S j).det) ^ (-p) := by
      simp only [c, p]
      ring
    linarith
  have hpen_split :
      ∑ j : Fin K, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) =
        (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S jStar) +
          ∑ j ∈ Finset.univ.erase jStar, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jStar)).symm
  have hstar_bound :
      -((m : ℝ) / 2) * Real.log ((S jStar).det) + (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S jStar) ≤
        bStar := by
    have h1 := hpen_j jStar
    have h2 := neg_mul_log_sub_mul_rpow_le (hS jStar).det_pos hαStar hc hp
    have heq : -αStar * Real.log ((S jStar).det) - c * ((S jStar).det) ^ (-p) =
        -((m : ℝ) / 2) * Real.log ((S jStar).det) +
          (-(ρ / 4) * Real.log ((S jStar).det) - c * ((S jStar).det) ^ (-p)) := by
      simp only [αStar]
      ring
    dsimp only [bStar]
    linarith
  rw [hpen_split]
  linarith [sum_erase_half_matrixPenalty_le hΨ hρ hβ hS jStar]

/-- Theorem 2 (explicit upper bound): for $K \ge 1$, $\Psi \succ 0$, $\rho, \beta > 0$, and
$\zeta \ge 0$, there exists $B \in \mathbb{R}$ bounding $\hat{\mathcal{L}}_{\mathrm{pen}}(S, \eta)$
uniformly over $(S, \eta) \in (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$. -/
theorem penalizedLogLik_le_upperBound {d K m : ℕ} (hK : 1 ≤ K)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {ρ β ζ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 ≤ ζ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ B : ℝ, ∀ (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (η : Fin (K - 1) → ℝ), IsReformulatedParam S →
      penalizedLogLik ρ β ζ Ψ x S η ≤ B := by
  obtain ⟨B₁, hB₁⟩ := reformulatedLogLik_add_half_penalty_le hK hΨ hρ hβ x
  set bStd : ℝ := stdPenaltyBound d ρ β Ψ.det
  refine ⟨B₁ + (K : ℝ) * max bStd 0, fun S η hS ↦ ?_⟩
  have hhalf : ∑ j : Fin K, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) ≤ (K : ℝ) * max bStd 0 := by
    calc ∑ j : Fin K, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j)
        ≤ ∑ _j : Fin K, max bStd 0 :=
          Finset.sum_le_sum fun j _ ↦ le_trans (half_matrixPenalty_le_std hΨ (hS j) hρ hβ)
            (le_max_left bStd 0)
      _ = (K : ℝ) * max bStd 0 := by simp
  have hsplit : penalizedLogLik ρ β ζ Ψ x S η =
      (reformulatedLogLik x S η + ∑ j : Fin K, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j)) +
        ∑ j : Fin K, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) + weightPenalty ζ η := by
    rw [penalizedLogLik_def, totalPenalty_def, ← add_assoc]
    have hsum : ∑ j : Fin K, ((1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j) +
        (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (S j)) = ∑ j : Fin K, matrixPenalty ρ β Ψ (S j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← hsum, Finset.sum_add_distrib, ← add_assoc]
  rw [hsplit]
  linarith [hB₁ S η hS, hhalf, weightPenalty_le_zero hK hζ η]

/-- Theorem 2 (`BddAbove` formulation): the image of $\hat{\mathcal{L}}_{\mathrm{pen}}$ on
$(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$ is bounded above. -/
theorem bddAbove_penalizedLogLik {d K m : ℕ} (hK : 1 ≤ K)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {ρ β ζ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 ≤ ζ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    BddAbove {v : ℝ | ∃ (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (η : Fin (K - 1) → ℝ), IsReformulatedParam S ∧
      v = penalizedLogLik ρ β ζ Ψ x S η} := by
  obtain ⟨B, hB⟩ := penalizedLogLik_le_upperBound hK hΨ hρ hβ hζ x
  refine ⟨B, ?_⟩
  rintro v ⟨S, η, hS, rfl⟩
  exact hB S η hS

end BoundednessTheorem

/-! ### Spectral Coercivity Toward the Boundary of $\mathbb{P}^{d+1}$ -/

section SpectralCoercivity

private lemma tendsto_neg_mul_log_sub_mul_rpow_atBot {f : ℕ → ℝ}
    (hpos : ∀ n, 0 < f n) (hf : Tendsto f atTop (𝓝[>] 0))
    {α c p : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 0 < p) :
    Tendsto (fun n ↦ -α * Real.log (f n) - c * (f n) ^ (-p)) atTop atBot := by
  set B₀ : ℝ := -(α / p) * Real.log (((c / 2) * p) / α) - α / p
  have hle : ∀ n, -α * Real.log (f n) - c * (f n) ^ (-p) ≤ B₀ - (c / 2) * (f n) ^ (-p) := by
    intro n
    have h1 := neg_mul_log_sub_mul_rpow_le (hpos n) hα (by positivity : 0 < c / 2) hp
    dsimp only [B₀]
    linarith
  have hinv : Tendsto (fun n ↦ (f n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hf
  have hrpow_top : Tendsto (fun n ↦ (f n) ^ (-p)) atTop atTop := by
    have hcomp := (tendsto_rpow_atTop hp).comp hinv
    refine hcomp.congr fun n ↦ ?_
    simp [Function.comp_apply, Real.rpow_neg (hpos n).le, Real.inv_rpow (hpos n).le]
  have hmul_top : Tendsto (fun n ↦ (c / 2) * (f n) ^ (-p)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity : 0 < c / 2) hrpow_top
  have hbot : Tendsto (fun n ↦ B₀ - (c / 2) * (f n) ^ (-p)) atTop atBot := by
    simpa [sub_eq_add_neg] using
      (_root_.tendsto_const_nhds (x := B₀)).add_atBot (Filter.tendsto_neg_atTop_atBot.comp hmul_top)
  exact tendsto_atBot_mono hle hbot

/-- Coercivity of the Wishart matrix penalty $\psi(S_n, \Psi) \to -\infty$ when
$\det(S_n) \to 0^+$. -/
theorem tendsto_matrixPenalty_atBot_of_det_tendsto_zero {d : ℕ}
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    {SSeq : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : ∀ n, (SSeq n).PosDef)
    (hdet : Tendsto (fun n ↦ (SSeq n).det) atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ matrixPenalty ρ β Ψ (SSeq n)) atTop atBot := by
  set p : ℝ := (1 : ℝ) / (d + 1)
  have hp : 0 < p := by positivity
  set c : ℝ := (β / 2) * (d + 1 : ℝ) * (Ψ.det) ^ p
  have hc : 0 < c := by
    have hdet_p : 0 < (Ψ.det) ^ p := Real.rpow_pos_of_pos hΨ.det_pos p
    positivity
  have hle : ∀ n, matrixPenalty ρ β Ψ (SSeq n) ≤
      -(ρ / 2) * Real.log (SSeq n).det - c * (SSeq n).det ^ (-p) :=
    fun n ↦ matrixPenalty_le_det_bound hΨ (hS n) hβ
  exact tendsto_atBot_mono hle
    (tendsto_neg_mul_log_sub_mul_rpow_atBot (fun n ↦ (hS n).det_pos) hdet
      (by positivity) hc hp)

/-- Coercivity $\hat{\mathcal{L}}_{\mathrm{pen}}(S^{(n)}, \eta^{(n)}) \to -\infty$ when at least
one component determinant satisfies $\det(S_{j_0}^{(n)}) \to 0^+$. -/
theorem tendsto_penalizedLogLik_atBot_of_det_tendsto_zero {d K m : ℕ} (hK : 1 ≤ K)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {ρ β ζ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 ≤ ζ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (ηSeq : ℕ → Fin (K - 1) → ℝ)
    (hS : ∀ n, IsReformulatedParam (SSeq n))
    (hdet : ∃ j₀ : Fin K, Tendsto (fun n ↦ (SSeq n j₀).det) atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ penalizedLogLik ρ β ζ Ψ x (SSeq n) (ηSeq n)) atTop atBot := by
  obtain ⟨j₀, hj₀⟩ := hdet
  obtain ⟨B₁, hB₁⟩ := reformulatedLogLik_add_half_penalty_le hK hΨ hρ hβ x
  set bStd : ℝ := stdPenaltyBound d ρ β Ψ.det
  have hle : ∀ n, penalizedLogLik ρ β ζ Ψ x (SSeq n) (ηSeq n) ≤
      (B₁ + (K : ℝ) * max bStd 0) + (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j₀) := by
    intro n
    have hsplit : penalizedLogLik ρ β ζ Ψ x (SSeq n) (ηSeq n) =
        (reformulatedLogLik x (SSeq n) (ηSeq n) +
          ∑ j : Fin K, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j)) +
          (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j₀) +
          ∑ j ∈ Finset.univ.erase j₀, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j) +
          weightPenalty ζ (ηSeq n) := by
      rw [penalizedLogLik_def, totalPenalty_def, ← add_assoc]
      have hsum1 : ∑ j : Fin K, ((1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j) +
          (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j)) =
          ∑ j : Fin K, matrixPenalty ρ β Ψ (SSeq n j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum2 := (Finset.add_sum_erase Finset.univ
        (fun j ↦ (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j)) (Finset.mem_univ j₀)).symm
      rw [← hsum1, Finset.sum_add_distrib, hsum2]
      ring
    rw [hsplit]
    linarith [hB₁ (SSeq n) (ηSeq n) (hS n),
      sum_erase_half_matrixPenalty_le hΨ hρ hβ (hS n) j₀,
      weightPenalty_le_zero hK hζ (ηSeq n)]
  have hpen_bot := Filter.Tendsto.const_mul_atBot (by positivity : 0 < (1 / 2 : ℝ))
    (tendsto_matrixPenalty_atBot_of_det_tendsto_zero hΨ hρ hβ (fun n ↦ hS n j₀) hj₀)
  exact tendsto_atBot_mono hle
    ((_root_.tendsto_const_nhds (x := B₁ + (K : ℝ) * max bStd 0)).add_atBot hpen_bot)

private lemma dotProduct_mulVec_eq_transpose_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v y : Fin n → ℝ) :
    v ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ v) ⬝ᵥ y := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma trace_mul_inv_ge_minEigenvalue_mul_sum_inv {d : ℕ}
    {Ψ S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΨ : Ψ.PosDef) (hS : S.PosDef) :
    (Finset.univ.inf' Finset.univ_nonempty hΨ.isHermitian.eigenvalues) *
      ∑ i : Fin (d + 1), (hS.isHermitian.eigenvalues i)⁻¹ ≤ (Ψ * S⁻¹).trace := by
  set c : ℝ := Finset.univ.inf' Finset.univ_nonempty hΨ.isHermitian.eigenvalues
  set U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    (hΨ.isHermitian.eigenvectorUnitary : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
  set evΨ : Fin (d + 1) → ℝ := hΨ.isHermitian.eigenvalues
  set V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
  set evS : Fin (d + 1) → ℝ := hS.isHermitian.eigenvalues
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self _
  have hV_star_mul : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV_mul_star : V * star V = 1 := Unitary.coe_mul_star_self _
  have hU_tr : Uᵀ = star U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hPsi_sub : (Ψ - c • 1).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      have hsym : Ψ j i = Ψ i j := by
        simpa [IsHermitian, conjTranspose_apply] using
          (congrFun (congrFun hΨ.isHermitian j) i).symm
      simp [conjTranspose_apply, Matrix.one_apply, eq_comm, hsym]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      set w : Fin (d + 1) → ℝ := star U *ᵥ v
      have hvΨ : v ⬝ᵥ (Ψ *ᵥ v) = ∑ i : Fin (d + 1), evΨ i * (w i) ^ 2 := by
        have hspec : Ψ = (U * diagonal evΨ) * star U := by
          simpa [U, evΨ, Unitary.conjStarAlgAut_apply] using hΨ.isHermitian.spectral_theorem
        calc v ⬝ᵥ (Ψ *ᵥ v)
            = v ⬝ᵥ (((U * diagonal evΨ) * star U) *ᵥ v) := by rw [hspec]
          _ = v ⬝ᵥ ((U * diagonal evΨ) *ᵥ w) := by rw [← mulVec_mulVec]
          _ = v ⬝ᵥ (U *ᵥ (diagonal evΨ *ᵥ w)) := by rw [← mulVec_mulVec]
          _ = (Uᵀ *ᵥ v) ⬝ᵥ (diagonal evΨ *ᵥ w) :=
              dotProduct_mulVec_eq_transpose_mulVec U v _
          _ = w ⬝ᵥ (diagonal evΨ *ᵥ w) := by rw [hU_tr]
          _ = ∑ i : Fin (d + 1), evΨ i * (w i) ^ 2 := by
              simp only [dotProduct, mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hvv : v ⬝ᵥ v = ∑ i : Fin (d + 1), (w i) ^ 2 := by
        calc v ⬝ᵥ v = ((U * star U) *ᵥ v) ⬝ᵥ v := by rw [hU_mul_star, one_mulVec]
          _ = (U *ᵥ w) ⬝ᵥ v := by rw [← mulVec_mulVec]
          _ = v ⬝ᵥ (U *ᵥ w) := dotProduct_comm _ _
          _ = (Uᵀ *ᵥ v) ⬝ᵥ w := dotProduct_mulVec_eq_transpose_mulVec U v w
          _ = w ⬝ᵥ w := by rw [hU_tr]
          _ = ∑ i : Fin (d + 1), (w i) ^ 2 := by
              simp only [dotProduct]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hvΨ, hvv, Finset.mul_sum]
      have hsum_le : ∑ i : Fin (d + 1), c * (w i) ^ 2 ≤ ∑ i : Fin (d + 1), evΨ i * (w i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
      linarith
  have htr_nonneg : 0 ≤ ((Ψ - c • 1) * S⁻¹).trace := by
    set R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := CFC.sqrt S⁻¹
    have hR_star : star R = R := (CFC.sqrt_nonneg S⁻¹).isSelfAdjoint.star_eq
    have hR_sq : R * R = S⁻¹ := CFC.sqrt_mul_sqrt_self S⁻¹ hS.inv.posSemidef.nonneg
    have hconj_psd : (R * (Ψ - c • 1) * star R).PosSemidef :=
      hPsi_sub.mul_mul_conjTranspose_same R
    have htr_eq : ((Ψ - c • 1) * S⁻¹).trace = (R * (Ψ - c • 1) * star R).trace := by
      calc ((Ψ - c • 1) * S⁻¹).trace
          = ((Ψ - c • 1) * (R * R)).trace := by rw [hR_sq]
        _ = (((Ψ - c • 1) * R) * R).trace := by rw [Matrix.mul_assoc]
        _ = (R * ((Ψ - c • 1) * R)).trace := Matrix.trace_mul_comm _ R
        _ = (R * (Ψ - c • 1) * star R).trace := by rw [hR_star, Matrix.mul_assoc]
    rw [htr_eq]
    exact hconj_psd.trace_nonneg
  have hS_inv_trace : (S⁻¹).trace = ∑ i : Fin (d + 1), (evS i)⁻¹ := by
    have hspec : S = (V * diagonal evS) * star V := by
      simpa [V, evS, Unitary.conjStarAlgAut_apply] using hS.isHermitian.spectral_theorem
    have hinv : S⁻¹ = (V * diagonal (fun i ↦ (evS i)⁻¹)) * star V := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hspec]
      have hdiag_id : diagonal evS * diagonal (fun i ↦ (evS i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        simp only [diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · subst hij
          exact mul_inv_cancel₀ (posDef_eigenvalues_pos hS i).ne'
        · rfl
      calc ((V * diagonal evS) * star V) * ((V * diagonal (fun i ↦ (evS i)⁻¹)) * star V)
          = V * (diagonal evS * (star V * V) * diagonal (fun i ↦ (evS i)⁻¹)) * star V := by
            simp only [Matrix.mul_assoc]
        _ = V * (diagonal evS * diagonal (fun i ↦ (evS i)⁻¹)) * star V := by
            rw [hV_star_mul, Matrix.mul_one]
        _ = 1 := by rw [hdiag_id, Matrix.mul_one, hV_mul_star]
    calc (S⁻¹).trace = ((V * diagonal (fun i ↦ (evS i)⁻¹)) * star V).trace := by rw [hinv]
      _ = (star V * (V * diagonal (fun i ↦ (evS i)⁻¹))).trace := Matrix.trace_mul_comm _ _
      _ = ((star V * V) * diagonal (fun i ↦ (evS i)⁻¹)).trace := by rw [Matrix.mul_assoc]
      _ = (diagonal (fun i ↦ (evS i)⁻¹)).trace := by rw [hV_star_mul, Matrix.one_mul]
      _ = ∑ i : Fin (d + 1), (evS i)⁻¹ := Matrix.trace_diagonal _
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hS_inv_trace] at htr_nonneg
  linarith

/-- Coercivity $\hat{\mathcal{L}}_{\mathrm{pen}}(S^{(n)}, \eta^{(n)}) \to -\infty$ when the
minimal eigenvalue of at least one component $S_{j_0}^{(n)}$ converges to $0$. -/
theorem tendsto_penalizedLogLik_atBot_of_minEigenvalue_tendsto_zero {d K m : ℕ} (hK : 1 ≤ K)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.PosDef)
    {ρ β ζ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 ≤ ζ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (ηSeq : ℕ → Fin (K - 1) → ℝ)
    (hS : ∀ n, IsReformulatedParam (SSeq n))
    (heig : ∃ j₀ : Fin K, Tendsto
      (fun n ↦ Finset.univ.inf' Finset.univ_nonempty
        (hS n j₀).isHermitian.eigenvalues) atTop (𝓝 0)) :
    Tendsto (fun n ↦ penalizedLogLik ρ β ζ Ψ x (SSeq n) (ηSeq n)) atTop atBot := by
  obtain ⟨j₀, hj₀⟩ := heig
  obtain ⟨B₁, hB₁⟩ := reformulatedLogLik_add_half_penalty_le hK hΨ hρ hβ x
  have hρ4 : 0 < ρ / 4 := by linarith
  set bStd : ℝ := stdPenaltyBound d ρ β Ψ.det
  set cΨ : ℝ := Finset.univ.inf' Finset.univ_nonempty hΨ.isHermitian.eigenvalues
  have hcΨ : 0 < cΨ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ posDef_eigenvalues_pos hΨ i
  set cEig : ℝ := (β / 4) * cΨ
  have hcEig : 0 < cEig := by positivity
  set bEig : ℝ := -(ρ / 4) * Real.log (cEig / (ρ / 4)) - ρ / 4
  set minEig : ℕ → ℝ := fun n ↦
    Finset.univ.inf' Finset.univ_nonempty (hS n j₀).isHermitian.eigenvalues
  have hminEig_pos : ∀ n, 0 < minEig n := fun n ↦
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ posDef_eigenvalues_pos (hS n j₀) i
  have hminEig_gt : Tendsto minEig atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hj₀, Filter.Eventually.of_forall hminEig_pos⟩
  have hpen_j₀ : ∀ n, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j₀) ≤
      (d + 1 : ℝ) * max bEig 0 +
        (-(ρ / 4) * Real.log (minEig n) - cEig * (minEig n) ^ (-(1 : ℝ))) := by
    intro n
    set ev := (hS n j₀).isHermitian.eigenvalues
    have hev_pos : ∀ i : Fin (d + 1), 0 < ev i := posDef_eigenvalues_pos (hS n j₀)
    have hlog_det : Real.log (SSeq n j₀).det = ∑ i : Fin (d + 1), Real.log (ev i) := by
      have hdet : (SSeq n j₀).det = ∏ i : Fin (d + 1), ev i := by
        simpa [ev] using (hS n j₀).isHermitian.det_eq_prod_eigenvalues
      rw [hdet, Real.log_prod (fun i _ ↦ (hev_pos i).ne')]
    have htr := trace_mul_inv_ge_minEigenvalue_mul_sum_inv hΨ (hS n j₀)
    have hpen_sum : (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j₀) ≤
        ∑ i : Fin (d + 1), (-(ρ / 4) * Real.log (ev i) - cEig * (ev i)⁻¹) := by
      rw [matrixPenalty_def, hlog_det]
      have htr_scaled : (β / 4) * (cΨ * ∑ i : Fin (d + 1), (ev i)⁻¹) ≤
          (β / 4) * (Ψ * (SSeq n j₀)⁻¹).trace :=
        mul_le_mul_of_nonneg_left htr (by positivity)
      have hsum_eq : ∑ i : Fin (d + 1), (-(ρ / 4) * Real.log (ev i) - cEig * (ev i)⁻¹) =
          -(ρ / 4) * ∑ i : Fin (d + 1), Real.log (ev i) -
            (β / 4) * (cΨ * ∑ i : Fin (d + 1), (ev i)⁻¹) := by
        simp only [cEig, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    obtain ⟨iMin, _, hiMin_le⟩ := Finset.exists_min_image Finset.univ ev Finset.univ_nonempty
    have hminEig_eq : minEig n = ev iMin :=
      le_antisymm (Finset.inf'_le ev (Finset.mem_univ iMin))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hiMin_le i (Finset.mem_univ i))
    have hsplit_eig :
        ∑ i : Fin (d + 1), (-(ρ / 4) * Real.log (ev i) - cEig * (ev i)⁻¹) =
          (-(ρ / 4) * Real.log (ev iMin) - cEig * (ev iMin)⁻¹) +
            ∑ i ∈ Finset.univ.erase iMin, (-(ρ / 4) * Real.log (ev i) - cEig * (ev i)⁻¹) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMin)).symm
    have herase_le :
        ∑ i ∈ Finset.univ.erase iMin, (-(ρ / 4) * Real.log (ev i) - cEig * (ev i)⁻¹) ≤
          (d + 1 : ℝ) * max bEig 0 := by
      calc ∑ i ∈ Finset.univ.erase iMin, (-(ρ / 4) * Real.log (ev i) - cEig * (ev i)⁻¹)
          ≤ ∑ _i ∈ Finset.univ.erase iMin, max bEig 0 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := neg_mul_log_sub_mul_rpow_le (hev_pos i) hρ4 hcEig zero_lt_one
            rw [Real.rpow_neg_one, div_one, mul_one] at h1
            exact le_trans h1 (le_max_left bEig 0)
        _ ≤ ∑ _i : Fin (d + 1), max bEig 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ ↦ le_max_right bEig 0)
        _ = (d + 1 : ℝ) * max bEig 0 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rfl
    have hmin_eq : -(ρ / 4) * Real.log (ev iMin) - cEig * (ev iMin)⁻¹ =
        -(ρ / 4) * Real.log (minEig n) - cEig * (minEig n) ^ (-(1 : ℝ)) := by
      rw [hminEig_eq, Real.rpow_neg_one]
    linarith
  have hle : ∀ n, penalizedLogLik ρ β ζ Ψ x (SSeq n) (ηSeq n) ≤
      (B₁ + (K : ℝ) * max bStd 0 + (d + 1 : ℝ) * max bEig 0) +
        (-(ρ / 4) * Real.log (minEig n) - cEig * (minEig n) ^ (-(1 : ℝ))) := by
    intro n
    have hsplit : penalizedLogLik ρ β ζ Ψ x (SSeq n) (ηSeq n) =
        (reformulatedLogLik x (SSeq n) (ηSeq n) +
          ∑ j : Fin K, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j)) +
          (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j₀) +
          ∑ j ∈ Finset.univ.erase j₀, (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j) +
          weightPenalty ζ (ηSeq n) := by
      rw [penalizedLogLik_def, totalPenalty_def, ← add_assoc]
      have hsum1 : ∑ j : Fin K, ((1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j) +
          (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j)) =
          ∑ j : Fin K, matrixPenalty ρ β Ψ (SSeq n j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum2 := (Finset.add_sum_erase Finset.univ
        (fun j ↦ (1 / 2 : ℝ) * matrixPenalty ρ β Ψ (SSeq n j)) (Finset.mem_univ j₀)).symm
      rw [← hsum1, Finset.sum_add_distrib, hsum2]
      ring
    rw [hsplit]
    linarith [hB₁ (SSeq n) (ηSeq n) (hS n), hpen_j₀ n,
      sum_erase_half_matrixPenalty_le hΨ hρ hβ (hS n) j₀,
      weightPenalty_le_zero hK hζ (ηSeq n)]
  have hbot := tendsto_neg_mul_log_sub_mul_rpow_atBot hminEig_pos hminEig_gt hρ4 hcEig zero_lt_one
  exact tendsto_atBot_mono hle
    ((_root_.tendsto_const_nhds
      (x := B₁ + (K : ℝ) * max bStd 0 + (d + 1 : ℝ) * max bEig 0)).add_atBot hbot)

end SpectralCoercivity

/-! ### Theorem 7: Unboundedness of the Unpenalized Objective -/

section UnboundednessTheorem

private lemma vecMulVec_mulVec {n : ℕ} (u v x : Fin n → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private def rankOneShrink {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - t • Matrix.vecMulVec w w

private lemma rankOneShrink_posDef {n : ℕ} {w : Fin n → ℝ} (hw : w ⬝ᵥ w = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (rankOneShrink w t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [rankOneShrink, conjTranspose_apply, Matrix.one_apply, eq_comm, vecMulVec_apply, mul_comm]
  · intro z hz
    simp only [star_trivial, rankOneShrink, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec]
    have hcs : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ w) * (z ⬝ᵥ z) := by
      simp only [dotProduct, ← sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w z
    rw [hw, one_mul] at hcs
    have hzz : 0 < z ⬝ᵥ z := by
      simp only [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (z i)) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hquad : z ⬝ᵥ z - t * (w ⬝ᵥ z * (z ⬝ᵥ w)) = z ⬝ᵥ z - t * (w ⬝ᵥ z) ^ 2 := by
      rw [dotProduct_comm z w]
      ring
    rw [hquad]
    nlinarith

private lemma rankOneShrink_inv {n : ℕ} {w : Fin n → ℝ} (hw : w ⬝ᵥ w = 1)
    {t : ℝ} (ht1 : t < 1) :
    (rankOneShrink w t)⁻¹ = 1 + (t / (1 - t)) • Matrix.vecMulVec w w := by
  have h1t : (1 - t) ≠ 0 := sub_ne_zero.mpr ht1.ne'
  refine Matrix.inv_eq_right_inv ?_
  have hww : Matrix.vecMulVec w w * Matrix.vecMulVec w w = Matrix.vecMulVec w w := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
  calc rankOneShrink w t * (1 + (t / (1 - t)) • Matrix.vecMulVec w w)
      = (1 - t • Matrix.vecMulVec w w) * (1 + (t / (1 - t)) • Matrix.vecMulVec w w) := rfl
    _ = 1 + (t / (1 - t) - t - t * (t / (1 - t))) • Matrix.vecMulVec w w := by
        rw [sub_mul, mul_add, mul_add]
        simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hww]
        module
    _ = 1 := by
        have hcoef : t / (1 - t) - t - t * (t / (1 - t)) = 0 := by
          field_simp
          ring
        rw [hcoef, zero_smul, add_zero]

private lemma rankOneShrink_det {n : ℕ} {w : Fin n → ℝ} (hw : w ⬝ᵥ w = 1) (t : ℝ) :
    (rankOneShrink w t).det = 1 - t := by
  have heq : rankOneShrink w t =
      1 + Matrix.replicateCol (Fin 1) ((-t) • w) * Matrix.replicateRow (Fin 1) w := by
    ext i j
    simp [rankOneShrink, sub_eq_add_neg, Matrix.mul_apply, vecMulVec_apply]
    ring
  rw [heq, Matrix.det_one_add_mul_comm]
  have h11 : (1 + Matrix.replicateRow (Fin 1) w * Matrix.replicateCol (Fin 1) ((-t) • w)).det =
      1 + (-t) * (w ⬝ᵥ w) := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h11, hw]
  ring

private lemma qGaussian_rankOneShrink_of_orth {d : ℕ} {w y : Fin (d + 1) → ℝ}
    (hw : w ⬝ᵥ w = 1) (horth : w ⬝ᵥ y = 0) {t : ℝ} (ht1 : t < 1) :
    qGaussian y (rankOneShrink w t) =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ y))) *
        (1 - t) ^ (-(1 : ℝ) / 2) := by
  rw [qGaussian_def, rankOneShrink_det hw t, rankOneShrink_inv hw ht1]
  have hquad : y ⬝ᵥ ((1 + (t / (1 - t)) • Matrix.vecMulVec w w) *ᵥ y) = y ⬝ᵥ y := by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, vecMulVec_mulVec, horth, zero_smul, dotProduct_zero,
      mul_zero, add_zero]
  rw [hquad]
  ring

private lemma tendsto_qGaussian_rankOneShrink_atTop {d : ℕ} {w y : Fin (d + 1) → ℝ}
    (hw : w ⬝ᵥ w = 1) (horth : w ⬝ᵥ y = 0) :
    Tendsto (fun n : ℕ ↦ qGaussian y (rankOneShrink w (1 - 1 / ((n : ℝ) + 1)))) atTop atTop := by
  set C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (1 - y ⬝ᵥ y))
  have hC : 0 < C := by
    have h1 : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have heq : (fun n : ℕ ↦ qGaussian y (rankOneShrink w (1 - 1 / ((n : ℝ) + 1)))) =
      fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    ext n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ht1 : 1 - 1 / ((n : ℝ) + 1) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn
      linarith
    rw [qGaussian_rankOneShrink_of_orth hw horth ht1]
    have h1t : 1 - (1 - 1 / ((n : ℝ) + 1)) = ((n : ℝ) + 1)⁻¹ := by ring
    rw [h1t, Real.inv_rpow hn.le, ← Real.rpow_neg hn.le]
    have hexp : -(-(1 : ℝ) / 2) = (1 / 2 : ℝ) := by ring
    rw [hexp]
  rw [heq]
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add _root_.tendsto_const_nhds
  exact Filter.Tendsto.const_mul_atTop hC ((tendsto_rpow_atTop (by positivity)).comp hbase)

/-- Theorem 7 (first part): for $K \ge 2$, $d \ge 1$, and $m \ge 1$, the unpenalized
reformulated log-likelihood $\hat{\mathcal{L}}$ is unbounded from above. -/
theorem not_bddAbove_reformulatedLogLik_of_two_le {d K m : ℕ}
    (hK : 2 ≤ K) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ¬ BddAbove {v : ℝ | ∃ (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (η : Fin (K - 1) → ℝ), IsReformulatedParam S ∧
      v = reformulatedLogLik x S η} := by
  have : NeZero K := ⟨by omega⟩
  set i₀ : Fin m := ⟨0, by omega⟩
  set j₀ : Fin K := ⟨0, by omega⟩
  set j₁ : Fin K := ⟨1, by omega⟩
  have hj₀₁ : j₁ ≠ j₀ := by
    intro h
    have : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  set d₀ : Fin d := ⟨0, by omega⟩
  set a : ℝ := (x i₀).ofLp d₀
  set u : Fin (d + 1) → ℝ := Fin.snoc (Pi.single d₀ 1) (-a)
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 : u (Fin.castSucc d₀) = 0 := congrFun h (Fin.castSucc d₀)
    simp [u] at h0
  have hu_normSq : 0 < u ⬝ᵥ u := by
    simp only [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i)) ?_
    exact ⟨Fin.castSucc d₀, Finset.mem_univ _, mul_self_pos.mpr (by simp [u])⟩
  set r : ℝ := Real.sqrt (u ⬝ᵥ u)
  have hr : 0 < r := Real.sqrt_pos.mpr hu_normSq
  set w : Fin (d + 1) → ℝ := r⁻¹ • u
  have hw : w ⬝ᵥ w = 1 := by
    calc w ⬝ᵥ w = r⁻¹ * (r⁻¹ * (u ⬝ᵥ u)) := by
          simp only [w, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      _ = (r * r)⁻¹ * (u ⬝ᵥ u) := by rw [mul_inv, mul_assoc]
      _ = (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ u) := by rw [Real.mul_self_sqrt hu_normSq.le]
      _ = 1 := inv_mul_cancel₀ hu_normSq.ne'
  have horth : w ⬝ᵥ augObs (x i₀) = 0 := by
    have hu_orth : u ⬝ᵥ augObs (x i₀) = 0 := by
      simp only [u, augObs_def, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      rw [Finset.sum_eq_single d₀]
      · simp [a]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_univ d₀) hmem
    simp only [w, smul_dotProduct, smul_eq_mul, hu_orth, mul_zero]
  set tSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  have htSeq0 : ∀ n : ℕ, 0 ≤ tSeq n := fun n ↦ by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
    simp only [tSeq]
    linarith
  have htSeq1 : ∀ n : ℕ, tSeq n < 1 := fun n ↦ by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simp only [tSeq]
    linarith
  set SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun n j ↦ if j = j₀ then rankOneShrink w (tSeq n) else 1
  have hSSeq : ∀ n : ℕ, IsReformulatedParam (SSeq n) := by
    intro n j
    simp only [SSeq]
    split_ifs
    · exact rankOneShrink_posDef hw (htSeq0 n) (htSeq1 n)
    · exact Matrix.PosDef.one
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsoft0 : ∀ j : Fin K, softmaxWeight (0 : Fin (K - 1) → ℝ) j = 1 / (K : ℝ) := by
    intro j
    have hfull : ∀ k : Fin K, fullEta (0 : Fin (K - 1) → ℝ) k = 0 := fun k ↦ by
      simp [fullEta_def]
    simp [softmaxWeight_def, hfull]
  set cRest : ℝ :=
    ∑ i ∈ Finset.univ.erase i₀, Real.log ((1 / (K : ℝ)) * qGaussian (augObs (x i)) 1)
  have hlow : ∀ n : ℕ,
      Real.log ((1 / (K : ℝ)) * qGaussian (augObs (x i₀)) (rankOneShrink w (tSeq n))) + cRest ≤
        reformulatedLogLik x (SSeq n) 0 := by
    intro n
    rw [reformulatedLogLik_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    refine add_le_add ?_ ?_
    · have hpos : 0 < (1 / (K : ℝ)) * qGaussian (augObs (x i₀)) (rankOneShrink w (tSeq n)) :=
        mul_pos (by positivity) (qGaussian_pos _ (rankOneShrink_posDef hw (htSeq0 n) (htSeq1 n)))
      have hterm : (1 / (K : ℝ)) * qGaussian (augObs (x i₀)) (rankOneShrink w (tSeq n)) ≤
          ∑ j : Fin K, compDensity x (SSeq n) 0 i₀ j := by
        have hcomp : compDensity x (SSeq n) 0 i₀ j₀ =
            (1 / (K : ℝ)) * qGaussian (augObs (x i₀)) (rankOneShrink w (tSeq n)) := by
          simp [compDensity_def, hsoft0, SSeq]
        rw [← hcomp]
        exact Finset.single_le_sum (fun j _ ↦ (compDensity_pos x (hSSeq n) 0 i₀ j).le)
          (Finset.mem_univ j₀)
      exact Real.log_le_log hpos hterm
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos : 0 < (1 / (K : ℝ)) * qGaussian (augObs (x i)) 1 :=
        mul_pos (by positivity) (qGaussian_pos _ Matrix.PosDef.one)
      have hterm : (1 / (K : ℝ)) * qGaussian (augObs (x i)) 1 ≤
          ∑ j : Fin K, compDensity x (SSeq n) 0 i j := by
        have hcomp : compDensity x (SSeq n) 0 i j₁ =
            (1 / (K : ℝ)) * qGaussian (augObs (x i)) 1 := by
          simp [compDensity_def, hsoft0, SSeq, hj₀₁]
        rw [← hcomp]
        exact Finset.single_le_sum (fun j _ ↦ (compDensity_pos x (hSSeq n) 0 i j).le)
          (Finset.mem_univ j₁)
      exact Real.log_le_log hpos hterm
  have hq_top := tendsto_qGaussian_rankOneShrink_atTop hw horth
  have hmul_top :
      Tendsto (fun n : ℕ ↦ (1 / (K : ℝ)) * qGaussian (augObs (x i₀)) (rankOneShrink w (tSeq n)))
        atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hq_top
  have hlog_top :
      Tendsto (fun n : ℕ ↦
        Real.log ((1 / (K : ℝ)) * qGaussian (augObs (x i₀)) (rankOneShrink w (tSeq n))))
        atTop atTop :=
    Real.tendsto_log_atTop.comp hmul_top
  have hlhs_top :
      Tendsto (fun n : ℕ ↦
        Real.log ((1 / (K : ℝ)) * qGaussian (augObs (x i₀)) (rankOneShrink w (tSeq n))) + cRest)
        atTop atTop :=
    hlog_top.atTop_add _root_.tendsto_const_nhds
  have hlik_top : Tendsto (fun n : ℕ ↦ reformulatedLogLik x (SSeq n) 0) atTop atTop :=
    tendsto_atTop_mono hlow hlhs_top
  intro hbdd
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hlik_top (B + 1)).exists
  have hmem : reformulatedLogLik x (SSeq n) 0 ∈
      {v : ℝ | ∃ (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
        (η : Fin (K - 1) → ℝ), IsReformulatedParam S ∧ v = reformulatedLogLik x S η} :=
    ⟨SSeq n, 0, hSSeq n, rfl⟩
  linarith [hB hmem]

/-- Theorem 7 (general $K \ge 1$ under proper-subspace observations): if the augmented
observations $(x_i, 1)^T$ lie in a proper hyperplane $\{y \in \mathbb{R}^{d+1} : u^T y = 0\}$
with $u \neq 0$, then $\hat{\mathcal{L}}$ is unbounded from above. -/
theorem not_bddAbove_reformulatedLogLik_of_not_span {d K m : ℕ}
    (hK : 1 ≤ K) (hm : 1 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hspan : ∃ u : Fin (d + 1) → ℝ, u ≠ 0 ∧ ∀ i : Fin m, u ⬝ᵥ augObs (x i) = 0) :
    ¬ BddAbove {v : ℝ | ∃ (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (η : Fin (K - 1) → ℝ), IsReformulatedParam S ∧
      v = reformulatedLogLik x S η} := by
  have : NeZero K := ⟨by omega⟩
  obtain ⟨u, hu_ne, hu_orth⟩ := hspan
  have hu_normSq : 0 < u ⬝ᵥ u := by
    simp only [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i)) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  set r : ℝ := Real.sqrt (u ⬝ᵥ u)
  have hr : 0 < r := Real.sqrt_pos.mpr hu_normSq
  set w : Fin (d + 1) → ℝ := r⁻¹ • u
  have hw : w ⬝ᵥ w = 1 := by
    calc w ⬝ᵥ w = r⁻¹ * (r⁻¹ * (u ⬝ᵥ u)) := by
          simp only [w, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      _ = (r * r)⁻¹ * (u ⬝ᵥ u) := by rw [mul_inv, mul_assoc]
      _ = (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ u) := by rw [Real.mul_self_sqrt hu_normSq.le]
      _ = 1 := inv_mul_cancel₀ hu_normSq.ne'
  have horth : ∀ i : Fin m, w ⬝ᵥ augObs (x i) = 0 := fun i ↦ by
    simp only [w, smul_dotProduct, smul_eq_mul, hu_orth i, mul_zero]
  set tSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  have htSeq0 : ∀ n : ℕ, 0 ≤ tSeq n := fun n ↦ by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
    simp only [tSeq]
    linarith
  have htSeq1 : ∀ n : ℕ, tSeq n < 1 := fun n ↦ by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simp only [tSeq]
    linarith
  set SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun n _ ↦ rankOneShrink w (tSeq n)
  have hSSeq : ∀ n : ℕ, IsReformulatedParam (SSeq n) :=
    fun n _ ↦ rankOneShrink_posDef hw (htSeq0 n) (htSeq1 n)
  have heq_lik : ∀ n : ℕ,
      reformulatedLogLik x (SSeq n) 0 =
        ∑ i : Fin m, Real.log (qGaussian (augObs (x i)) (rankOneShrink w (tSeq n))) := by
    intro n
    rw [reformulatedLogLik_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∑ j : Fin K, compDensity x (SSeq n) 0 i j =
        qGaussian (augObs (x i)) (rankOneShrink w (tSeq n)) := by
      simp only [compDensity_def, SSeq, ← Finset.sum_mul, sum_softmaxWeight_eq_one, one_mul]
    rw [hsum]
  set i₀ : Fin m := ⟨0, by omega⟩
  have hterm_top : ∀ i : Fin m, Tendsto
      (fun n : ℕ ↦ Real.log (qGaussian (augObs (x i)) (rankOneShrink w (tSeq n))))
      atTop atTop := fun i ↦
    Real.tendsto_log_atTop.comp (tendsto_qGaussian_rankOneShrink_atTop hw (horth i))
  have hrest_nonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ ∑ i ∈ Finset.univ.erase i₀,
        Real.log (qGaussian (augObs (x i)) (rankOneShrink w (tSeq n))) := by
    have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.univ.erase i₀,
        0 ≤ Real.log (qGaussian (augObs (x i)) (rankOneShrink w (tSeq n))) := by
      rw [Filter.eventually_all_finset]
      intro i _
      exact Filter.tendsto_atTop.mp (hterm_top i) 0
    exact hall.mono fun n hn ↦ Finset.sum_nonneg hn
  have hlik_top : Tendsto (fun n : ℕ ↦ reformulatedLogLik x (SSeq n) 0) atTop atTop := by
    simp_rw [heq_lik, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    refine tendsto_atTop_mono' atTop ?_ (hterm_top i₀)
    exact hrest_nonneg.mono fun n hn ↦ le_add_of_nonneg_right hn
  intro hbdd
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hlik_top (B + 1)).exists
  have hmem : reformulatedLogLik x (SSeq n) 0 ∈
      {v : ℝ | ∃ (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
        (η : Fin (K - 1) → ℝ), IsReformulatedParam S ∧ v = reformulatedLogLik x S η} :=
    ⟨SSeq n, 0, hSSeq n, rfl⟩
  linarith [hB hmem]

end UnboundednessTheorem

end Papers.arxiv_2104_14957
