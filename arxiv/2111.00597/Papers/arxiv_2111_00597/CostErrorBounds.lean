module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00597.ErrorBounds

/-!
# Optimal State, Adjoint, and Dual-Weighted Residual Cost Error Bounds

Formalizes Section 2.2.2 (`Cost Functional Error Bound`, lines 753–814 of `rb_mpc_arxiv.tex`) of
Saskia Dietze and Martin A. Grepl, *"Reduced Order Model Predictive Control for Parametrized
Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`, updated `2022-10-25`), under
standard Lean axioms:

- Optimal state error bound (`lem:OptStateErrBound0`) and repaired optimal adjoint error bound
  (`lem:OptAdjointErrBound`, using terminal observation weight `σ₂²` in place of `σ₂² / 2`).
- Dual-weighted residual (DWR) cost functional error bounds (`prop:OptCostInitErrBound`,
  `eq:OptCostInitErrBound_C` and `eq:OptCostInitErrBound_UC`) and specializations to
  `optimalValue` and `reducedOptimalValue`.
- Zero-initial-error sharpenings for `y₀ ∈ Y_N` (Remark 2.8 at lines 811–813 of
  `rb_mpc_arxiv.tex`).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

namespace ParabolicOcp

section Helpers

private lemma abs_tau_sum_strongDual_le {Y : Type*} {K : ℕ} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {τ : ℝ} (hτ : 0 ≤ τ) (f : Fin K → StrongDual ℝ Y) (v : Fin K → Y) :
    |τ * ∑ k : Fin K, f k (v k)| ≤
      Real.sqrt (τ * ∑ k : Fin K, ‖f k‖ ^ 2) * Real.sqrt (τ * ∑ k : Fin K, ‖v k‖ ^ 2) := by
  rw [abs_mul, abs_of_nonneg hτ]
  have hcs : |∑ k : Fin K, f k (v k)| ≤
      Real.sqrt (∑ k : Fin K, ‖f k‖ ^ 2) * Real.sqrt (∑ k : Fin K, ‖v k‖ ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ ↦
      (f k).le_opNorm (v k)).trans <| Real.sum_mul_le_sqrt_mul_sqrt _ (fun k ↦ ‖f k‖) (‖v ·‖)
  calc τ * |∑ k : Fin K, f k (v k)|
      ≤ (Real.sqrt τ * Real.sqrt τ) *
          (Real.sqrt (∑ k : Fin K, ‖f k‖ ^ 2) * Real.sqrt (∑ k : Fin K, ‖v k‖ ^ 2)) := by
        rw [Real.mul_self_sqrt hτ]; exact mul_le_mul_of_nonneg_left hcs hτ
    _ = (Real.sqrt τ * Real.sqrt (∑ k : Fin K, ‖f k‖ ^ 2)) *
          (Real.sqrt τ * Real.sqrt (∑ k : Fin K, ‖v k‖ ^ 2)) := by ring
    _ = _ := by rw [← Real.sqrt_mul hτ, ← Real.sqrt_mul hτ]

private lemma abs_tau_sum_le_delta_mul {Y : Type*} {K : ℕ} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {τ α B : ℝ} (hτ : 0 ≤ τ) (f : Fin K → StrongDual ℝ Y)
    (v : Fin K → Y) (hv : Real.sqrt (τ * ∑ k : Fin K, ‖v k‖ ^ 2) ≤ B / Real.sqrt α) :
    |τ * ∑ k : Fin K, f k (v k)| ≤ Real.sqrt ((τ / α) * ∑ k : Fin K, ‖f k‖ ^ 2) * B := by
  have hnn : 0 ≤ τ * ∑ k : Fin K, ‖f k‖ ^ 2 :=
    mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc |τ * ∑ k : Fin K, f k (v k)|
      ≤ Real.sqrt (τ * ∑ k : Fin K, ‖f k‖ ^ 2) * (B / Real.sqrt α) :=
        (abs_tau_sum_strongDual_le hτ f v).trans (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
    _ = (Real.sqrt (τ * ∑ k : Fin K, ‖f k‖ ^ 2) / Real.sqrt α) * B := by ring
    _ = Real.sqrt ((τ / α) * ∑ k : Fin K, ‖f k‖ ^ 2) * B := by
        rw [← Real.sqrt_div hnn α, div_mul_eq_mul_div, mul_div_right_comm]

private lemma filter_zero_le {K : ℕ} (hK : 0 < K) :
    Finset.univ.filter (fun j : Fin K ↦ (⟨0, hK⟩ : Fin K) ≤ j) = Finset.univ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
  exact Nat.zero_le _

private lemma sum_filter_ite_last {K : ℕ} (hK : 0 < K) (k : Fin K) (c : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
      (if j.val + 1 < K then (0 : ℝ) else c) = c := by
  rw [Finset.sum_eq_single ⟨K - 1, Nat.sub_lt hK one_pos⟩]
  · simp [show ¬ K - 1 + 1 < K by omega]
  · intro j _ hj; have := Fin.val_ne_of_ne hj; dsimp at this; simp [show j.val + 1 < K by omega]
  · intro hm; exact absurd (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt)⟩) hm

end Helpers

variable {Y H H_D : Type*} {m K : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ParabolicOcp Y H H_D m)

private lemma tau_sum_norm_sq_le_of_sum_a (v : Fin K → Y) {B : ℝ}
    (hB : S.τ * ∑ k : Fin K, S.a (v k) (v k) ≤ B) : S.τ * ∑ k : Fin K, ‖v k‖ ^ 2 ≤ B / S.αLB := by
  have ha : S.τ * (S.αLB * ∑ k : Fin K, ‖v k‖ ^ 2) ≤ S.τ * ∑ k : Fin K, S.a (v k) (v k) :=
    mul_le_mul_of_nonneg_left
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ S.ha_coercive (v k)) S.hτ_pos.le
  rw [le_div_iff₀ S.hαLB_pos]; linarith

private lemma sqrt_tau_sum_norm_sq_le_of_sq (v : Fin K → Y) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : S.τ * ∑ k : Fin K, S.a (v k) (v k) ≤ B ^ 2) :
    Real.sqrt (S.τ * ∑ k : Fin K, ‖v k‖ ^ 2) ≤ B / Real.sqrt S.αLB := by
  have hrt := Real.sqrt_le_sqrt (S.tau_sum_norm_sq_le_of_sum_a v hB)
  rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hB_nn] at hrt

private lemma norm_embed_le_adjointEnergyNorm (hK : 0 < K) (v : Fin K → Y) :
    ‖S.embed (v ⟨0, hK⟩)‖ ≤ S.adjointEnergyNorm v ⟨0, hK⟩ := by
  rw [adjointEnergyNorm_def, S.adjointEnergyNormSq_zero hK,
    ← Real.sqrt_sq (norm_nonneg (S.embed (v ⟨0, hK⟩))), ← S.mass_self]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (mul_nonneg S.hτ_pos.le (Finset.sum_nonneg fun j _ ↦ S.isCoercive_a.apply_self_nonneg _)))

/-! ### 1. Optimal State & Repaired Adjoint Bounds (`lem:OptStateErrBound0/OptAdjointErrBound`) -/

/-- A posteriori optimal state energy error bound `Δ_N^{y,*,k}(μ)` (`lem:OptStateErrBound0`). -/
def deltaOptState (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) : ℝ :=
  Real.sqrt ((2 * S.τ / S.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖S.stateResidual y_N u_N j‖ ^ 2 +
    (2 / S.αLB) * S.controlDualNormSq * S.deltaControl y₀ y_d y_N p_N u_N ^ 2 +
    S.initErrorNorm y₀ y_N ^ 2)

theorem deltaOptState_def (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    S.deltaOptState y₀ y_d y_N p_N u_N k = Real.sqrt ((2 * S.τ / S.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖S.stateResidual y_N u_N j‖ ^ 2 +
      (2 / S.αLB) * S.controlDualNormSq * S.deltaControl y₀ y_d y_N p_N u_N ^ 2 +
      S.initErrorNorm y₀ y_N ^ 2) := by rfl

theorem deltaOptState_nonneg (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    0 ≤ S.deltaOptState y₀ y_d y_N p_N u_N k := Real.sqrt_nonneg _

/-- **Optimal state energy error bound** (`lem:OptStateErrBound0`). -/
theorem stateEnergyNorm_error_le_deltaOptState (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) (k : Fin K) :
    S.stateEnergyNorm (y - y_N) k ≤ S.deltaOptState y₀ y_d y_N p_N u_N k := by
  have he := S.stateEnergyNormSq_error_le (y_N := y_N) (u_N := u_N) ht.1 k
  have hctrl_sq : controlNormSq S.τ (u - u_N) ≤ S.deltaControl y₀ y_d y_N p_N u_N ^ 2 := by
    rw [← controlNorm_sq S.hτ_pos.le (u - u_N)]
    exact pow_le_pow_left₀ (controlNorm_nonneg _ _) (S.controlError_le_deltaControl hK ht hu_N) 2
  have hmul := mul_le_mul_of_nonneg_left hctrl_sq
    (mul_nonneg (div_nonneg zero_le_two S.hαLB_pos.le) S.controlDualNormSq_nonneg)
  have hm : S.mass (y₀ - y_N 0) (y₀ - y_N 0) = S.initErrorNorm y₀ y_N ^ 2 := by
    rw [S.mass_self, initErrorNorm_def]
  rw [stateEnergyNorm_def, deltaOptState_def]; exact Real.sqrt_le_sqrt (by linarith)

/-- Time-integrated `Y`-norm optimal state error bound:
`√(τ ∑_{k=1}^K ‖e_y^k‖_Y²) ≤ Δ_N^{y,*,K}(μ) / √α_LB`. -/
theorem sqrt_sum_norm_sq_state_error_le_deltaOptState (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) :
    Real.sqrt (S.τ * ∑ k : Fin K, ‖y k.succ - y_N k.succ‖ ^ 2) ≤
      S.deltaOptState y₀ y_d y_N p_N u_N (lastStep hK) / Real.sqrt S.αLB := by
  have hsq : S.stateEnergyNormSq (y - y_N) (lastStep hK) ≤
      S.deltaOptState y₀ y_d y_N p_N u_N (lastStep hK) ^ 2 := by
    rw [← stateEnergyNorm_sq]; exact pow_le_pow_left₀ (S.stateEnergyNorm_nonneg _ _)
      (S.stateEnergyNorm_error_le_deltaOptState hK ht hu_N (lastStep hK)) 2
  rw [S.stateEnergyNormSq_last hK] at hsq
  exact S.sqrt_tau_sum_norm_sq_le_of_sq (fun k : Fin K ↦ y k.succ - y_N k.succ)
    (S.deltaOptState_nonneg _ _ _ _ _ _) ((le_add_of_nonneg_left (S.mass_self_nonneg _)).trans hsq)

/-- Repaired a posteriori optimal adjoint error bound `Δ_N^{p,*,k}(μ)` (`lem:OptAdjointErrBound`),
using the repaired terminal observation weight `+ σ₂²` (replacing `σ₂² / 2`). -/
def deltaOptAdjoint (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) : ℝ :=
  let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  Real.sqrt ((2 * S.τ / S.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
    (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2 + S.σ₂ ^ 2) *
      S.deltaOptState y₀ y_d y_N p_N u_N (lastStep hK) ^ 2)

theorem deltaOptAdjoint_def (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    S.deltaOptAdjoint y₀ y_d y_N p_N u_N k =
      let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      Real.sqrt ((2 * S.τ / S.αLB) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
            ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2 + S.σ₂ ^ 2) *
          S.deltaOptState y₀ y_d y_N p_N u_N (lastStep hK) ^ 2) := by rfl

theorem deltaOptAdjoint_nonneg (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    0 ≤ S.deltaOptAdjoint y₀ y_d y_N p_N u_N k := Real.sqrt_nonneg _

private lemma adjointEnergyNorm_error_le_of_stateBound (hK : 0 < K)
    {y_d : Fin K → Y} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y} (hp : S.IsAdjointSolution hK y_d y p)
    {B : ℝ} (hB_nn : 0 ≤ B) (hstate : S.stateEnergyNorm (y - y_N) (lastStep hK) ≤ B) (k : Fin K) :
    S.adjointEnergyNorm (p - p_N) k ≤ Real.sqrt ((2 * S.τ / S.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
      (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2 + S.σ₂ ^ 2) * B ^ 2) := by
  have hα := S.hαLB_pos; have hCD := S.hC_D_nonneg; have hσ₁ := S.hσ₁_nonneg
  have hadj := S.adjointEnergyNormSq_error_le hK (y_N := y_N) (p_N := p_N) hp k
  have hstate_sq : S.stateEnergyNormSq (y - y_N) (lastStep hK) ≤ B ^ 2 := by
    rw [← stateEnergyNorm_sq]; exact pow_le_pow_left₀ (S.stateEnergyNorm_nonneg _ _) hstate 2
  have hsqrt_y : Real.sqrt (S.τ * ∑ j : Fin K, ‖y j.succ - y_N j.succ‖ ^ 2) ≤
      B / Real.sqrt S.αLB := by
    rw [S.stateEnergyNormSq_last hK] at hstate_sq
    exact S.sqrt_tau_sum_norm_sq_le_of_sq (fun j : Fin K ↦ y j.succ - y_N j.succ) hB_nn
      ((le_add_of_nonneg_left (S.mass_self_nonneg _)).trans hstate_sq)
  have hobs_sum : S.τ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
        S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) ≤
      (S.cD ^ 2 / S.αLB) * B ^ 2 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j : Fin K ↦ k ≤ j) Finset.univ)
      fun (j : Fin K) _ _ ↦ S.obsInner_self_nonneg (y j.succ - y_N j.succ)
    have hle_cd : ∑ j : Fin K, S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) ≤
        S.cD ^ 2 * ∑ j : Fin K, ‖y j.succ - y_N j.succ‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ S.obsInner_self_le_C_D_sq _
    have hsq_y := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_y 2
    rw [Real.sq_sqrt (mul_nonneg S.hτ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      div_pow, Real.sq_sqrt hα.le] at hsq_y
    calc S.τ * ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ)
        ≤ S.cD ^ 2 * (S.τ * ∑ j : Fin K, ‖y j.succ - y_N j.succ‖ ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left (hsub.trans hle_cd) S.hτ_pos.le]
      _ ≤ (S.cD ^ 2 / S.αLB) * B ^ 2 :=
          (mul_le_mul_of_nonneg_left hsq_y (sq_nonneg _)).trans_eq (by ring)
  have hobs_K : S.obsInner (y (Fin.last K) - y_N (Fin.last K))
      (y (Fin.last K) - y_N (Fin.last K)) ≤ B ^ 2 := by
    have ha_sum : 0 ≤ S.τ * ∑ j : Fin K, S.a ((y - y_N) j.succ) ((y - y_N) j.succ) :=
      mul_nonneg S.hτ_pos.le (Finset.sum_nonneg fun j _ ↦ S.isCoercive_a.apply_self_nonneg _)
    rw [S.stateEnergyNormSq_last hK] at hstate_sq; simp only [Pi.sub_apply] at hstate_sq ha_sum
    exact (S.obsInner_self_le_mass _).trans (by linarith)
  have hterm1 : (2 * S.cD ^ 2 * S.σ₁ ^ 2 * S.τ / S.αLB) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          S.obsInner (y j.succ - y_N j.succ) (y j.succ - y_N j.succ) ≤
      (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2) * B ^ 2 :=
    ((mul_le_mul_of_nonneg_left hobs_sum (by positivity : 0 ≤ 2 * S.cD ^ 2 * S.σ₁ ^ 2 / S.αLB)
      ).trans_eq' (by ring)).trans_eq (by ring)
  have hterm2 := mul_le_mul_of_nonneg_left hobs_K (sq_nonneg S.σ₂)
  rw [adjointEnergyNorm_def]; exact Real.sqrt_le_sqrt (by linarith)

/-- **Repaired optimal adjoint energy error bound** (`lem:OptAdjointErrBound`) at `k : Fin K`. -/
theorem adjointEnergyNorm_error_le_deltaOptAdjoint (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) (k : Fin K) :
    S.adjointEnergyNorm (p - p_N) k ≤ S.deltaOptAdjoint y₀ y_d y_N p_N u_N k := by
  rw [deltaOptAdjoint_def]
  exact S.adjointEnergyNorm_error_le_of_stateBound hK ht.2.1 (S.deltaOptState_nonneg _ _ _ _ _ _)
    (S.stateEnergyNorm_error_le_deltaOptState hK ht hu_N (lastStep hK)) k

/-- Time-integrated `Y`-norm optimal adjoint error bound:
`√(τ ∑_{k=1}^K ‖e_p^k‖_Y²) ≤ Δ_N^{p,*,1}(μ) / √α_LB`. -/
theorem sqrt_sum_norm_sq_adjoint_error_le_deltaOptAdjoint (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) :
    Real.sqrt (S.τ * ∑ k : Fin K, ‖p k - p_N k‖ ^ 2) ≤
      S.deltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ / Real.sqrt S.αLB := by
  have hsq : S.adjointEnergyNormSq (p - p_N) ⟨0, hK⟩ ≤
      S.deltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ ^ 2 := by
    rw [← adjointEnergyNorm_sq]; exact pow_le_pow_left₀ (S.adjointEnergyNorm_nonneg _ _)
      (S.adjointEnergyNorm_error_le_deltaOptAdjoint hK ht hu_N ⟨0, hK⟩) 2
  rw [S.adjointEnergyNormSq_zero hK] at hsq
  exact S.sqrt_tau_sum_norm_sq_le_of_sq (p - p_N) (S.deltaOptAdjoint_nonneg _ _ _ _ _ _)
    ((le_add_of_nonneg_left (S.mass_self_nonneg _)).trans hsq)

/-! ### 2. Dual-Weighted Residual Cost Error Bounds (`prop:OptCostInitErrBound`) -/

/-- Exact algebraic dual-weighted residual (DWR) identity for twice the cost difference
`2 * (J(y, u) - J(y_N, u_N))`. -/
theorem two_mul_costFunctional_sub_eq_dwr (hK : 0 < K)
    {y₀ : Y} {y_d : Fin K → Y} (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    {y : Fin (K + 1) → Y} {p : Fin K → Y} {u : Fin K → EuclideanSpace ℝ (Fin m)}
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (hy : S.IsStateSolution y₀ u y) (hp : S.IsAdjointSolution hK y_d y p) :
    2 * (S.costFunctional hK y_d u_d y u - S.costFunctional hK y_d u_d y_N u_N) =
      controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (u - u_N) +
        controlInner S.τ (S.controlResidualCoeff u_d p_N u_N) (u - u_N) -
        S.mass (y 0 - y_N 0) ((p ⟨0, hK⟩ - p_N ⟨0, hK⟩) + (2 : ℝ) • p_N ⟨0, hK⟩) -
        S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k ((p k - p_N k) + (2 : ℝ) • p_N k) -
        S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) := by
  have hp2 : ∀ k : Fin K, (p k - p_N k) + (2 : ℝ) • p_N k = p k + p_N k := fun k ↦ by
    rw [two_smul]; abel
  simp_rw [hp2]
  have hobs_diff : ∀ a b d : Y,
      S.obsInner (a - d) (a - d) - S.obsInner (b - d) (b - d) =
        -S.obsInner ((d - a) + (d - b)) (a - b) := by
    intro a b d
    simp only [obsInner_def, map_add, map_sub, inner_add_left, inner_sub_left, inner_sub_right]
    rw [real_inner_comm (S.obs b) (S.obs a), real_inner_comm (S.obs a) (S.obs d),
      real_inner_comm (S.obs b) (S.obs d)]; ring
  have hctrl_rhs :
      controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (u - u_N) +
        controlInner S.τ (S.controlResidualCoeff u_d p_N u_N) (u - u_N) =
      S.lam * (controlNormSq S.τ (u - u_d) - controlNormSq S.τ (u_N - u_d)) -
        S.τ * ∑ k : Fin K, S.controlForm (u k - u_N k) (p k + p_N k) := by
    have hcd : controlNormSq S.τ (u - u_d) - controlNormSq S.τ (u_N - u_d) =
        controlInner S.τ (u - u_d) (u - u_N) + controlInner S.τ (u_N - u_d) (u - u_N) := by
      rw [← controlInner_self, ← controlInner_self]
      simp only [show u - u_d = (u - u_N) + (u_N - u_d) by abel, controlInner_add_left,
        controlInner_add_right, controlInner_comm S.τ (u_N - u_d)]; ring
    have hcf : ∑ k : Fin K, S.controlForm (u k - u_N k) (p k + p_N k) =
        ∑ k : Fin K, S.controlForm (u k - u_N k) (p k) +
          ∑ k : Fin K, S.controlForm (u k - u_N k) (p_N k) := by
      simp_rw [S.controlForm_add_right, Finset.sum_add_distrib]
    rw [controlResidualCoeff_def, controlInner_sub_left, controlInner_sub_left,
      controlInner_smul_left, controlInner_smul_left, hcd, S.controlInner_controlAdjoint,
      S.controlInner_controlAdjoint, hcf]
    simp only [Pi.sub_apply]; ring
  have hterm : ∀ k : Fin K,
      ((if hk : k.val + 1 < K then
          S.mass (y k.succ - y_N k.succ) ((p k + p_N k) - (p ⟨k.val + 1, hk⟩ + p_N ⟨k.val + 1, hk⟩))
        else S.mass (y k.succ - y_N k.succ) (p k + p_N k)) -
          S.mass ((y k.succ - y_N k.succ) - (y k.castSucc - y_N k.castSucc)) (p k + p_N k)) +
        S.τ * S.controlForm (u k - u_N k) (p k + p_N k) +
        S.τ * S.stateResidual y_N u_N k (p k + p_N k) +
        S.τ * S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) =
        -(S.τ * S.σ₁ * (S.obsInner (y k.succ - y_d k) (y k.succ - y_d k) -
            S.obsInner (y_N k.succ - y_d k) (y_N k.succ - y_d k)) +
          if k.val + 1 < K then 0
          else S.σ₂ * (S.obsInner (y (Fin.last K) - y_d (lastStep hK))
              (y (Fin.last K) - y_d (lastStep hK)) -
            S.obsInner (y_N (Fin.last K) - y_d (lastStep hK))
              (y_N (Fin.last K) - y_d (lastStep hK)))) := by
    intro k
    have hs := S.stateResidual_error_eq (y_N := y_N) (u_N := u_N) hy k (p k + p_N k)
    rw [map_add (S.a _)] at hs
    have hτne := S.hτ_pos.ne'
    by_cases hk : k.val + 1 < K
    · have hp_k := hp.1 k hk (y k.succ - y_N k.succ)
      have hτ_adj : S.τ * S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) =
          S.τ * S.σ₁ * S.obsInner (y_d k - y_N k.succ) (y k.succ - y_N k.succ) -
            S.τ * S.a (y k.succ - y_N k.succ) (p_N k) -
            S.mass (y k.succ - y_N k.succ) (p_N k - p_N ⟨k.val + 1, hk⟩) := by
        rw [S.adjointResidual_apply_of_lt _ _ _ hk]; field_simp [hτne]
      have hps : (p k + p_N k) - (p ⟨k.val + 1, hk⟩ + p_N ⟨k.val + 1, hk⟩) =
          (p k - p ⟨k.val + 1, hk⟩) + (p_N k - p_N ⟨k.val + 1, hk⟩) := by abel
      simp only [hk, ↓reduceDIte, ↓reduceIte, add_zero]
      rw [hps, S.mass_add_right, hobs_diff, S.obsInner_add_left]; linarith
    · have hk_eq : k = lastStep hK := by ext; rw [lastStep_val]; omega
      subst hk_eq; have hp_k := hp.2 (y (Fin.last K) - y_N (Fin.last K))
      have hτ_adj : S.τ * S.adjointResidual y_d y_N p_N (lastStep hK)
            (y (Fin.last K) - y_N (Fin.last K)) =
          (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y_N (Fin.last K))
              (y (Fin.last K) - y_N (Fin.last K)) -
            S.τ * S.a (y (Fin.last K) - y_N (Fin.last K)) (p_N (lastStep hK)) -
            S.mass (y (Fin.last K) - y_N (Fin.last K)) (p_N (lastStep hK)) := by
        rw [S.adjointResidual_apply_last hK]; field_simp [hτne]
      simp only [not_lastStep_add_lt hK, ↓reduceDIte, ↓reduceIte, lastStep_succ]
      rw [S.mass_add_right, hobs_diff, S.obsInner_add_left]
      rw [lastStep_succ hK] at hs; linarith
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have htel : ∑ k : Fin K, ((if hk : k.val + 1 < K then
      S.mass (y k.succ - y_N k.succ) ((p k + p_N k) - (p ⟨k.val + 1, hk⟩ + p_N ⟨k.val + 1, hk⟩))
      else S.mass (y k.succ - y_N k.succ) (p k + p_N k)) -
      S.mass ((y k.succ - y_N k.succ) - (y k.castSucc - y_N k.castSucc)) (p k + p_N k)) =
      S.mass (y 0 - y_N 0) (p ⟨0, hK⟩ + p_N ⟨0, hK⟩) := by
    have hsbp := S.sum_mass_diff_eq hK (y - y_N) (fun k ↦ p k + p_N k)
    simp only [Pi.sub_apply] at hsbp; rw [Finset.sum_sub_distrib]; linarith
  have hlast := sum_filter_ite_last hK ⟨0, hK⟩ (S.σ₂ *
    (S.obsInner (y (Fin.last K) - y_d (lastStep hK)) (y (Fin.last K) - y_d (lastStep hK)) -
      S.obsInner (y_N (Fin.last K) - y_d (lastStep hK)) (y_N (Fin.last K) - y_d (lastStep hK))))
  rw [filter_zero_le hK] at hlast
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htel,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, hlast, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have h2_cost : 2 * (S.costFunctional hK y_d u_d y u - S.costFunctional hK y_d u_d y_N u_N) =
      S.τ * S.σ₁ * (∑ k : Fin K, S.obsInner (y k.succ - y_d k) (y k.succ - y_d k) -
          ∑ k : Fin K, S.obsInner (y_N k.succ - y_d k) (y_N k.succ - y_d k)) +
        S.σ₂ * (S.obsInner (y (Fin.last K) - y_d (lastStep hK))
            (y (Fin.last K) - y_d (lastStep hK)) -
          S.obsInner (y_N (Fin.last K) - y_d (lastStep hK))
            (y_N (Fin.last K) - y_d (lastStep hK))) +
        S.lam * (controlNormSq S.τ (u - u_d) - controlNormSq S.τ (u_N - u_d)) := by
    rw [costFunctional_def, costFunctional_def]; ring
  rw [h2_cost, neg_eq_iff_eq_neg.mp hsum.symm, hctrl_rhs]; ring

/-- Galerkin orthogonality eliminates the `(2 : ℝ) • p_N` terms in
`two_mul_costFunctional_sub_eq_dwr`. -/
theorem two_mul_costFunctional_sub_eq_dwr_of_reduced {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {y₀ : Y} {y_d : Fin K → Y} (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    {y : Fin (K + 1) → Y} {p : Fin K → Y} {u : Fin K → EuclideanSpace ℝ (Fin m)}
    {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y} {u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    (hy : S.IsStateSolution y₀ u y) (hp : S.IsAdjointSolution hK y_d y p)
    (hy_N : S.IsReducedStateSolution Y_N y₀ u_N y_N) (hp_N_mem : ∀ k : Fin K, p_N k ∈ Y_N) :
    2 * (S.costFunctional hK y_d u_d y u - S.costFunctional hK y_d u_d y_N u_N) =
      controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (u - u_N) +
        controlInner S.τ (S.controlResidualCoeff u_d p_N u_N) (u - u_N) -
        S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) -
        S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k) -
        S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ) := by
  have hdwr := S.two_mul_costFunctional_sub_eq_dwr hK u_d y_N p_N u_N hy hp
  have h0 : S.mass (y₀ - y_N 0) (p_N ⟨0, hK⟩) = 0 := by
    rw [S.mass_sub_left, hy_N.2.1 _ (hp_N_mem ⟨0, hK⟩), sub_self]
  have hm0 : S.mass (y 0 - y_N 0) ((p ⟨0, hK⟩ - p_N ⟨0, hK⟩) + (2 : ℝ) • p_N ⟨0, hK⟩) =
      S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) := by
    rw [hy.1, S.mass_add_right, S.mass_smul_right, h0, mul_zero, add_zero]
  have hres : ∑ k : Fin K, S.stateResidual y_N u_N k ((p k - p_N k) + (2 : ℝ) • p_N k) =
      ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [map_add, S.stateResidual_eq_zero_of_mem hy_N k (Y_N.smul_mem 2 (hp_N_mem k)), add_zero]
  rwa [hm0, hres] at hdwr

/-- Repaired unconstrained DWR cost functional error bound `Δ_N^{J,*,uc}(y₀; μ)`
(`eq:OptCostInitErrBound_UC`, using repaired `deltaOptAdjoint`). -/
def deltaOptCostUnconstrained (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * ((S.initErrorNorm y₀ y_N + S.deltaState y_N u_N (lastStep hK)) *
      S.deltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
    S.deltaAdjoint y_d y_N p_N ⟨0, hK⟩ * S.deltaOptState y₀ y_d y_N p_N u_N (lastStep hK))

theorem deltaOptCostUnconstrained_def (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.deltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N =
      (1 / 2) * ((S.initErrorNorm y₀ y_N + S.deltaState y_N u_N (lastStep hK)) *
          S.deltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
        S.deltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
          S.deltaOptState y₀ y_d y_N p_N u_N (lastStep hK)) := by rfl

theorem deltaOptCostUnconstrained_nonneg (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ S.deltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N := by
  have := S.initErrorNorm_nonneg y₀ y_N; have := S.deltaState_nonneg y_N u_N (lastStep hK)
  have := S.deltaOptAdjoint_nonneg y₀ y_d y_N p_N u_N ⟨0, hK⟩
  have := S.deltaAdjoint_nonneg y_d y_N p_N ⟨0, hK⟩
  have := S.deltaOptState_nonneg y₀ y_d y_N p_N u_N (lastStep hK)
  rw [deltaOptCostUnconstrained_def]; positivity

/-- Repaired control-constrained DWR cost functional error bound `Δ_N^{J,*,c}(y₀; μ)`
(`eq:OptCostInitErrBound_C`, using repaired `deltaOptAdjoint`). -/
def deltaOptCostConstrained (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * ((S.initErrorNorm y₀ y_N + S.deltaState y_N u_N (lastStep hK)) *
      S.deltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
    S.deltaAdjoint y_d y_N p_N ⟨0, hK⟩ * S.deltaOptState y₀ y_d y_N p_N u_N (lastStep hK) +
    controlNorm S.τ (S.controlResidualCoeff u_d p_N u_N) * S.deltaControl y₀ y_d y_N p_N u_N)

theorem deltaOptCostConstrained_def (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.deltaOptCostConstrained hK y₀ y_d u_d y_N p_N u_N = (1 / 2) *
      ((S.initErrorNorm y₀ y_N + S.deltaState y_N u_N (lastStep hK)) *
          S.deltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
        S.deltaAdjoint y_d y_N p_N ⟨0, hK⟩ * S.deltaOptState y₀ y_d y_N p_N u_N (lastStep hK) +
        controlNorm S.τ (S.controlResidualCoeff u_d p_N u_N) *
          S.deltaControl y₀ y_d y_N p_N u_N) := by rfl

theorem deltaOptCostConstrained_eq_unconstrained_add (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.deltaOptCostConstrained hK y₀ y_d u_d y_N p_N u_N =
      S.deltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N +
        (1 / 2) * controlNorm S.τ (S.controlResidualCoeff u_d p_N u_N) *
          S.deltaControl y₀ y_d y_N p_N u_N := by
  rw [deltaOptCostConstrained_def, deltaOptCostUnconstrained_def]; ring

theorem deltaOptCostConstrained_nonneg (hK : 0 < K) (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ S.deltaOptCostConstrained hK y₀ y_d u_d y_N p_N u_N := by
  have := S.deltaOptCostUnconstrained_nonneg hK y₀ y_d y_N p_N u_N
  have := controlNorm_nonneg S.τ (S.controlResidualCoeff u_d p_N u_N)
  have := S.deltaControl_nonneg y₀ y_d y_N p_N u_N
  rw [deltaOptCostConstrained_eq_unconstrained_add]; positivity

private lemma dwr_residual_abs_le (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) :
    |S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩)| +
      |S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k)| +
      |S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ)| ≤
      2 * S.deltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N := by
  have hτ := S.hτ_pos.le
  have h1 : |S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩)| ≤
      S.initErrorNorm y₀ y_N * S.deltaOptAdjoint y₀ y_d y_N p_N u_N ⟨0, hK⟩ := by
    rw [initErrorNorm_def]
    exact (S.abs_mass_le _ _).trans (mul_le_mul_of_nonneg_left
      ((S.norm_embed_le_adjointEnergyNorm hK (p - p_N)).trans
        (S.adjointEnergyNorm_error_le_deltaOptAdjoint hK ht hu_N ⟨0, hK⟩)) (norm_nonneg _))
  have h2 := abs_tau_sum_le_delta_mul hτ (S.stateResidual y_N u_N) (p - p_N)
    (S.sqrt_sum_norm_sq_adjoint_error_le_deltaOptAdjoint hK (y_N := y_N) ht hu_N)
  simp only [Pi.sub_apply] at h2
  have h3 := abs_tau_sum_le_delta_mul hτ (S.adjointResidual y_d y_N p_N)
    (fun k ↦ y k.succ - y_N k.succ)
    (S.sqrt_sum_norm_sq_state_error_le_deltaOptState hK (y_N := y_N) ht hu_N)
  rw [← S.deltaState_last hK] at h2; rw [← S.deltaAdjoint_zero hK] at h3
  rw [deltaOptCostUnconstrained_def]; linarith

/-- **Control-constrained cost functional error bound** (`prop:OptCostInitErrBound`,
`eq:OptCostInitErrBound_C`): `J* - J_N* ≤ Δ_N^{J,*,c}(y₀; μ)`. -/
theorem costFunctional_sub_le_deltaOptCostConstrained {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (ht_N : S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) :
    S.costFunctional hK y_d u_d y u - S.costFunctional hK y_d u_d y_N u_N ≤
      S.deltaOptCostConstrained hK y₀ y_d u_d y_N p_N u_N := by
  have hdwr := S.two_mul_costFunctional_sub_eq_dwr_of_reduced hK u_d ht.1 ht.2.1 ht_N.1 ht_N.2.1.1
  have hvi : controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (u - u_N) ≤ 0 := by
    have h := ht.2.2.2 u_N ht_N.2.2.1
    rw [show u_N - u = -(u - u_N) by abel, controlInner_neg_right] at h; linarith
  have hctrl : controlInner S.τ (S.controlResidualCoeff u_d p_N u_N) (u - u_N) ≤
      controlNorm S.τ (S.controlResidualCoeff u_d p_N u_N) * S.deltaControl y₀ y_d y_N p_N u_N :=
    (controlInner_le_mul_controlNorm S.hτ_pos.le _ _).trans
      (mul_le_mul_of_nonneg_left (S.controlError_le_deltaControl hK ht ht_N.2.2)
        (controlNorm_nonneg _ _))
  have hres := S.dwr_residual_abs_le hK y_N p_N u_N ht ht_N.2.2
  rw [deltaOptCostConstrained_eq_unconstrained_add]
  linarith [neg_le_abs (S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩)),
    neg_le_abs (S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k)),
    neg_le_abs (S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ))]

private lemma controlInner_eq_zero_of_univ {u_d : Fin K → EuclideanSpace ℝ (Fin m)}
    {p' : Fin K → Y} {u' : Fin K → EuclideanSpace ℝ (Fin m)}
    (hu' : S.IsControlOptimal Set.univ u_d p' u') (v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner S.τ (S.lam • (u' - u_d) - S.controlAdjoint p') v = 0 := by
  have h1 := hu'.2 (v + u') (Set.mem_univ _); have h2 := hu'.2 (-v + u') (Set.mem_univ _)
  rw [add_sub_cancel_right] at h1; rw [add_sub_cancel_right, controlInner_neg_right] at h2
  linarith

/-- **Unconstrained cost functional error bound** (`prop:OptCostInitErrBound`,
`eq:OptCostInitErrBound_UC`): `|J* - J_N*| ≤ Δ_N^{J,*,uc}(y₀; μ)` when `U_ad = Set.univ`. -/
theorem abs_costFunctional_sub_le_deltaOptCostUnconstrained {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {y₀ : Y} {y_d : Fin K → Y} {u_d : Fin K → EuclideanSpace ℝ (Fin m)}
    {y : Fin (K + 1) → Y} {p : Fin K → Y} {u : Fin K → EuclideanSpace ℝ (Fin m)}
    {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y} {u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    (ht : S.IsOptimalityTriple hK Set.univ y₀ y_d u_d y p u)
    (ht_N : S.IsReducedOptimalityTriple Y_N hK Set.univ y₀ y_d u_d y_N p_N u_N) :
    |S.costFunctional hK y_d u_d y u - S.costFunctional hK y_d u_d y_N u_N| ≤
      S.deltaOptCostUnconstrained hK y₀ y_d y_N p_N u_N := by
  have hdwr := S.two_mul_costFunctional_sub_eq_dwr_of_reduced hK u_d ht.1 ht.2.1 ht_N.1 ht_N.2.1.1
  rw [controlResidualCoeff_def, S.controlInner_eq_zero_of_univ ht.2.2 (u - u_N),
    S.controlInner_eq_zero_of_univ ht_N.2.2 (u - u_N), zero_add, zero_sub] at hdwr
  have hres := S.dwr_residual_abs_le hK y_N p_N u_N ht ht_N.2.2
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [le_abs_self (S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩)),
      le_abs_self (S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k)),
      le_abs_self (S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ))]
  · linarith [neg_le_abs (S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩)),
      neg_le_abs (S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k)),
      neg_le_abs (S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ))]

/-- Specialization of `costFunctional_sub_le_deltaOptCostConstrained` to `optimalValue` and
`reducedOptimalValue`. -/
theorem optimalValue_sub_reducedOptimalValue_le (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL)) (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t_N := S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
    S.optimalValue hK hne hclosed hconv y₀ y_d u_d -
        S.reducedOptimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d ≤
      S.deltaOptCostConstrained hK y₀ y_d u_d t_N.1 t_N.2.1 t_N.2.2 := by
  rw [optimalValue_def, reducedOptimalValue_def]
  exact S.costFunctional_sub_le_deltaOptCostConstrained hK
    (S.optimalTriple_spec hK hne hclosed hconv y₀ y_d u_d)
    (S.reducedOptimalTriple_spec Y_N hm hK hne hclosed hconv y₀ y_d u_d)

/-- Specialization of `abs_costFunctional_sub_le_deltaOptCostUnconstrained` to `optimalValue` and
`reducedOptimalValue` over `U_ad = Set.univ`. -/
theorem abs_optimalValue_sub_reducedOptimalValue_le_univ (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL)) (hK : 0 < K)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t_N := S.reducedOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
      y₀ y_d u_d
    |S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d -
        S.reducedOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d| ≤
      S.deltaOptCostUnconstrained hK y₀ y_d t_N.1 t_N.2.1 t_N.2.2 := by
  rw [optimalValue_def, reducedOptimalValue_def]
  exact S.abs_costFunctional_sub_le_deltaOptCostUnconstrained hK
    (S.optimalTriple_spec hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d)
    (S.reducedOptimalTriple_spec Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d)

/-! ### 3. Zero-Initial-Error Sharpenings (Remark at lines 811–813) -/

/-- Sharpened optimal state error bound when `y₀ ∈ Y_N` (`R_0 = 0`, Remark at lines 811–813). -/
def deltaOptStateZeroInit (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) : ℝ :=
  Real.sqrt ((2 * S.τ / S.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖S.stateResidual y_N u_N j‖ ^ 2 +
    (2 / S.αLB) * S.controlDualNormSq * S.deltaControlZeroInit y_d y_N p_N u_N ^ 2)

theorem deltaOptStateZeroInit_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    S.deltaOptStateZeroInit y_d y_N p_N u_N k = Real.sqrt ((2 * S.τ / S.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ‖S.stateResidual y_N u_N j‖ ^ 2 +
      (2 / S.αLB) * S.controlDualNormSq * S.deltaControlZeroInit y_d y_N p_N u_N ^ 2) := by rfl

theorem deltaOptStateZeroInit_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    0 ≤ S.deltaOptStateZeroInit y_d y_N p_N u_N k := Real.sqrt_nonneg _

/-- Optimal state energy error bound when `S.embed (y₀ - y_N 0) = 0`. -/
theorem stateEnergyNorm_error_le_deltaOptStateZeroInit (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) (hinit : S.embed (y₀ - y_N 0) = 0) (k : Fin K) :
    S.stateEnergyNorm (y - y_N) k ≤ S.deltaOptStateZeroInit y_d y_N p_N u_N k := by
  have he := S.stateEnergyNormSq_error_le (y_N := y_N) (u_N := u_N) ht.1 k
  have hctrl_sq : controlNormSq S.τ (u - u_N) ≤ S.deltaControlZeroInit y_d y_N p_N u_N ^ 2 := by
    rw [← controlNorm_sq S.hτ_pos.le (u - u_N)]
    exact pow_le_pow_left₀ (controlNorm_nonneg _ _)
      (S.controlError_le_deltaControlZeroInit hK ht hu_N hinit) 2
  have hmul := mul_le_mul_of_nonneg_left hctrl_sq
    (mul_nonneg (div_nonneg zero_le_two S.hαLB_pos.le) S.controlDualNormSq_nonneg)
  have hm : S.mass (y₀ - y_N 0) (y₀ - y_N 0) = 0 := by rw [S.mass_self, hinit, norm_zero, sq]; ring
  rw [stateEnergyNorm_def, deltaOptStateZeroInit_def]; exact Real.sqrt_le_sqrt (by linarith)

/-- Sharpened optimal adjoint error bound when `y₀ ∈ Y_N` (Remark at lines 811–813). -/
def deltaOptAdjointZeroInit (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) : ℝ :=
  let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  Real.sqrt ((2 * S.τ / S.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
    (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2 + S.σ₂ ^ 2) *
      S.deltaOptStateZeroInit y_d y_N p_N u_N (lastStep hK) ^ 2)

theorem deltaOptAdjointZeroInit_def (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    S.deltaOptAdjointZeroInit y_d y_N p_N u_N k =
      let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      Real.sqrt ((2 * S.τ / S.αLB) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
            ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
        (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2 + S.σ₂ ^ 2) *
          S.deltaOptStateZeroInit y_d y_N p_N u_N (lastStep hK) ^ 2) := by rfl

theorem deltaOptAdjointZeroInit_nonneg (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    0 ≤ S.deltaOptAdjointZeroInit y_d y_N p_N u_N k := Real.sqrt_nonneg _

/-- Repaired optimal adjoint energy error bound when `S.embed (y₀ - y_N 0) = 0`. -/
theorem adjointEnergyNorm_error_le_deltaOptAdjointZeroInit (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) (hinit : S.embed (y₀ - y_N 0) = 0) (k : Fin K) :
    S.adjointEnergyNorm (p - p_N) k ≤ S.deltaOptAdjointZeroInit y_d y_N p_N u_N k := by
  rw [deltaOptAdjointZeroInit_def]
  exact S.adjointEnergyNorm_error_le_of_stateBound hK ht.2.1
    (S.deltaOptStateZeroInit_nonneg _ _ _ _ _)
    (S.stateEnergyNorm_error_le_deltaOptStateZeroInit hK ht hu_N hinit (lastStep hK)) k

/-- Sharpened unconstrained DWR cost functional bound when `y₀ ∈ Y_N` (Remark lines 811–813). -/
def deltaOptCostUnconstrainedZeroInit (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * (S.deltaState y_N u_N (lastStep hK) *
      S.deltaOptAdjointZeroInit y_d y_N p_N u_N ⟨0, hK⟩ +
    S.deltaAdjoint y_d y_N p_N ⟨0, hK⟩ * S.deltaOptStateZeroInit y_d y_N p_N u_N (lastStep hK))

theorem deltaOptCostUnconstrainedZeroInit_def (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.deltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N =
      (1 / 2) * (S.deltaState y_N u_N (lastStep hK) *
          S.deltaOptAdjointZeroInit y_d y_N p_N u_N ⟨0, hK⟩ +
        S.deltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
          S.deltaOptStateZeroInit y_d y_N p_N u_N (lastStep hK)) := by rfl

theorem deltaOptCostUnconstrainedZeroInit_nonneg (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ S.deltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N := by
  have := S.deltaState_nonneg y_N u_N (lastStep hK)
  have := S.deltaOptAdjointZeroInit_nonneg y_d y_N p_N u_N ⟨0, hK⟩
  have := S.deltaAdjoint_nonneg y_d y_N p_N ⟨0, hK⟩
  have := S.deltaOptStateZeroInit_nonneg y_d y_N p_N u_N (lastStep hK)
  rw [deltaOptCostUnconstrainedZeroInit_def]; positivity

/-- Sharpened constrained DWR cost functional bound when `y₀ ∈ Y_N` (Remark lines 811–813). -/
def deltaOptCostConstrainedZeroInit (hK : 0 < K) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  S.deltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N +
    (1 / 2) * controlNorm S.τ (S.controlResidualCoeff u_d p_N u_N) *
      S.deltaControlZeroInit y_d y_N p_N u_N

theorem deltaOptCostConstrainedZeroInit_def (hK : 0 < K) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.deltaOptCostConstrainedZeroInit hK y_d u_d y_N p_N u_N =
      S.deltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N +
        (1 / 2) * controlNorm S.τ (S.controlResidualCoeff u_d p_N u_N) *
          S.deltaControlZeroInit y_d y_N p_N u_N := by rfl

theorem deltaOptCostConstrainedZeroInit_nonneg (hK : 0 < K) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ S.deltaOptCostConstrainedZeroInit hK y_d u_d y_N p_N u_N := by
  have := S.deltaOptCostUnconstrainedZeroInit_nonneg hK y_d y_N p_N u_N
  have := controlNorm_nonneg S.τ (S.controlResidualCoeff u_d p_N u_N)
  have := S.deltaControlZeroInit_nonneg y_d y_N p_N u_N
  rw [deltaOptCostConstrainedZeroInit_def]; positivity

private lemma dwr_residual_abs_le_zeroInit (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (hu_N : S.IsControlOptimal U_ad u_d p_N u_N) (hinit : S.embed (y₀ - y_N 0) = 0) :
    |S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k)| +
      |S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ)| ≤
      2 * S.deltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N := by
  have hsq_p : S.adjointEnergyNormSq (p - p_N) ⟨0, hK⟩ ≤
      S.deltaOptAdjointZeroInit y_d y_N p_N u_N ⟨0, hK⟩ ^ 2 := by
    rw [← adjointEnergyNorm_sq]; exact pow_le_pow_left₀ (S.adjointEnergyNorm_nonneg _ _)
      (S.adjointEnergyNorm_error_le_deltaOptAdjointZeroInit hK ht hu_N hinit ⟨0, hK⟩) 2
  rw [S.adjointEnergyNormSq_zero hK] at hsq_p
  have hsq_y : S.stateEnergyNormSq (y - y_N) (lastStep hK) ≤
      S.deltaOptStateZeroInit y_d y_N p_N u_N (lastStep hK) ^ 2 := by
    rw [← stateEnergyNorm_sq]; exact pow_le_pow_left₀ (S.stateEnergyNorm_nonneg _ _)
      (S.stateEnergyNorm_error_le_deltaOptStateZeroInit hK ht hu_N hinit (lastStep hK)) 2
  rw [S.stateEnergyNormSq_last hK] at hsq_y
  have h2 := abs_tau_sum_le_delta_mul S.hτ_pos.le (S.stateResidual y_N u_N) (p - p_N)
    (S.sqrt_tau_sum_norm_sq_le_of_sq (p - p_N) (S.deltaOptAdjointZeroInit_nonneg _ _ _ _ _)
      ((le_add_of_nonneg_left (S.mass_self_nonneg _)).trans hsq_p))
  simp only [Pi.sub_apply] at h2
  have h3 := abs_tau_sum_le_delta_mul S.hτ_pos.le (S.adjointResidual y_d y_N p_N)
    (fun k ↦ y k.succ - y_N k.succ)
    (S.sqrt_tau_sum_norm_sq_le_of_sq (fun k ↦ y k.succ - y_N k.succ)
      (S.deltaOptStateZeroInit_nonneg _ _ _ _ _)
      ((le_add_of_nonneg_left (S.mass_self_nonneg _)).trans hsq_y))
  rw [← S.deltaState_last hK] at h2; rw [← S.deltaAdjoint_zero hK] at h3
  rw [deltaOptCostUnconstrainedZeroInit_def]; linarith

/-- Sharpened constrained cost error bound when `y₀ ∈ Y_N` (Remark lines 811–813). -/
theorem costFunctional_sub_le_deltaOptCostConstrainedZeroInit {Y_N : Submodule ℝ Y} (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} {y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y : Fin (K + 1) → Y} {p : Fin K → Y}
    {u : Fin K → EuclideanSpace ℝ (Fin m)} {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y}
    {u_N : Fin K → EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y_N)
    (ht : S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u)
    (ht_N : S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N) :
    S.costFunctional hK y_d u_d y u - S.costFunctional hK y_d u_d y_N u_N ≤
      S.deltaOptCostConstrainedZeroInit hK y_d u_d y_N p_N u_N := by
  have hinit : S.embed (y₀ - y_N 0) = 0 :=
    norm_eq_zero.mp ((S.initErrorNorm_def y₀ y_N).symm.trans
      (S.initErrorNorm_eq_zero_of_mem hy₀ ht_N.1))
  have hm0 : S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) = 0 := by
    rw [mass_def, hinit, inner_zero_left]
  have hdwr := S.two_mul_costFunctional_sub_eq_dwr_of_reduced hK u_d ht.1 ht.2.1 ht_N.1 ht_N.2.1.1
  rw [hm0, sub_zero] at hdwr
  have hvi : controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (u - u_N) ≤ 0 := by
    have h := ht.2.2.2 u_N ht_N.2.2.1
    rw [show u_N - u = -(u - u_N) by abel, controlInner_neg_right] at h; linarith
  have hctrl : controlInner S.τ (S.controlResidualCoeff u_d p_N u_N) (u - u_N) ≤
      controlNorm S.τ (S.controlResidualCoeff u_d p_N u_N) *
        S.deltaControlZeroInit y_d y_N p_N u_N :=
    (controlInner_le_mul_controlNorm S.hτ_pos.le _ _).trans
      (mul_le_mul_of_nonneg_left (S.controlError_le_deltaControlZeroInit_of_mem hK hy₀ ht ht_N)
        (controlNorm_nonneg _ _))
  have hres := S.dwr_residual_abs_le_zeroInit hK y_N p_N u_N ht ht_N.2.2 hinit
  rw [deltaOptCostConstrainedZeroInit_def]
  linarith [neg_le_abs (S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k)),
    neg_le_abs (S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ))]

/-- Sharpened unconstrained cost error bound when `y₀ ∈ Y_N` (Remark lines 811–813). -/
theorem abs_costFunctional_sub_le_deltaOptCostUnconstrainedZeroInit {Y_N : Submodule ℝ Y}
    (hK : 0 < K) {y₀ : Y} {y_d : Fin K → Y} {u_d : Fin K → EuclideanSpace ℝ (Fin m)}
    {y : Fin (K + 1) → Y} {p : Fin K → Y} {u : Fin K → EuclideanSpace ℝ (Fin m)}
    {y_N : Fin (K + 1) → Y} {p_N : Fin K → Y} {u_N : Fin K → EuclideanSpace ℝ (Fin m)}
    (hy₀ : y₀ ∈ Y_N) (ht : S.IsOptimalityTriple hK Set.univ y₀ y_d u_d y p u)
    (ht_N : S.IsReducedOptimalityTriple Y_N hK Set.univ y₀ y_d u_d y_N p_N u_N) :
    |S.costFunctional hK y_d u_d y u - S.costFunctional hK y_d u_d y_N u_N| ≤
      S.deltaOptCostUnconstrainedZeroInit hK y_d y_N p_N u_N := by
  have hinit : S.embed (y₀ - y_N 0) = 0 :=
    norm_eq_zero.mp ((S.initErrorNorm_def y₀ y_N).symm.trans
      (S.initErrorNorm_eq_zero_of_mem hy₀ ht_N.1))
  have hm0 : S.mass (y₀ - y_N 0) (p ⟨0, hK⟩ - p_N ⟨0, hK⟩) = 0 := by
    rw [mass_def, hinit, inner_zero_left]
  have hdwr := S.two_mul_costFunctional_sub_eq_dwr_of_reduced hK u_d ht.1 ht.2.1 ht_N.1 ht_N.2.1.1
  rw [controlResidualCoeff_def, S.controlInner_eq_zero_of_univ ht.2.2 (u - u_N),
    S.controlInner_eq_zero_of_univ ht_N.2.2 (u - u_N), zero_add, zero_sub, hm0] at hdwr
  have hres := S.dwr_residual_abs_le_zeroInit hK y_N p_N u_N ht ht_N.2.2 hinit
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [le_abs_self (S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k)),
      le_abs_self (S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ))]
  · linarith [neg_le_abs (S.τ * ∑ k : Fin K, S.stateResidual y_N u_N k (p k - p_N k)),
      neg_le_abs (S.τ * ∑ k : Fin K, S.adjointResidual y_d y_N p_N k (y k.succ - y_N k.succ))]

end ParabolicOcp

end Papers.arxiv_2111_00597
